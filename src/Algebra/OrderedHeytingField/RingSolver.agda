------------------------------------------------------------------------
-- Fast Sparse Ring Solver for any CommutativeRing / OrderedHeytingField
--
-- Instantiates agda-stdlib's sparse Tactic.RingSolver polynomial engine
-- using ℤ as the decidable coefficient ring, so polynomial identities
-- over an abstract OrderedHeytingField (even without decidable equality)
-- normalize quickly in sparse form.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (CommutativeRing)

module Algebra.OrderedHeytingField.RingSolver
  {c ℓ} (CR : CommutativeRing c ℓ) where

open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<ᵇ_)
open import Data.Sign.Base as Sign using (Sign)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Maybe.Base using (nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec)
open import Data.Vec.N-ary using (N-ary; curryⁿ; Eq; Eqʰ)
open import Function.Base using (_⟨_⟩_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open CommutativeRing CR
open import Algebra.Properties.Ring ring
  using (-0#≈0#; -‿distribˡ-*; -‿distribʳ-*; -‿anti-homo-+; -‿involutive)
open import Tactic.RingSolver.Core.AlmostCommutativeRing
  using (AlmostCommutativeRing; _-Raw-AlmostCommutative⟶_; fromCommutativeRing)
open import Tactic.RingSolver.Core.Polynomial.Parameters
open import Tactic.RingSolver.Core.Expression public

private
  R : AlmostCommutativeRing c ℓ
  R = fromCommutativeRing CR (λ _ → nothing)

  ℤ-rawRing = CommutativeRing.rawRing ℤP.+-*-commutativeRing

  isZeroℤ : ℤ → Bool
  isZeroℤ (+ zero) = true
  isZeroℤ _        = false

  fromℕ : ℕ → Carrier
  fromℕ zero          = 0#
  fromℕ (suc zero)    = 1#
  fromℕ (suc (suc n)) = 1# + fromℕ (suc n)

  fromℕ-suc : ∀ n → fromℕ (suc n) ≈ 1# + fromℕ n
  fromℕ-suc zero    = sym (+-identityʳ 1#)
  fromℕ-suc (suc n) = refl

  fromℕ-+-homo : ∀ m n → fromℕ (m ℕ.+ n) ≈ fromℕ m + fromℕ n
  fromℕ-+-homo zero    n = sym (+-identityˡ (fromℕ n))
  fromℕ-+-homo (suc m) n = begin
    fromℕ (suc (m ℕ.+ n))     ≈⟨ fromℕ-suc (m ℕ.+ n) ⟩
    1# + fromℕ (m ℕ.+ n)      ≈⟨ +-congˡ (fromℕ-+-homo m n) ⟩
    1# + (fromℕ m + fromℕ n)  ≈⟨ sym (+-assoc 1# (fromℕ m) (fromℕ n)) ⟩
    (1# + fromℕ m) + fromℕ n  ≈⟨ +-congʳ (sym (fromℕ-suc m)) ⟩
    fromℕ (suc m) + fromℕ n   ∎
    where open ≈-Reasoning setoid

  fromℕ-*-homo : ∀ m n → fromℕ (m ℕ.* n) ≈ fromℕ m * fromℕ n
  fromℕ-*-homo zero    n = sym (zeroˡ (fromℕ n))
  fromℕ-*-homo (suc m) n = begin
    fromℕ (n ℕ.+ m ℕ.* n)            ≈⟨ fromℕ-+-homo n (m ℕ.* n) ⟩
    fromℕ n + fromℕ (m ℕ.* n)        ≈⟨ +-cong (sym (*-identityˡ (fromℕ n))) (fromℕ-*-homo m n) ⟩
    1# * fromℕ n + fromℕ m * fromℕ n ≈⟨ sym (distribʳ (fromℕ n) 1# (fromℕ m)) ⟩
    (1# + fromℕ m) * fromℕ n         ≈⟨ *-congʳ (sym (fromℕ-suc m)) ⟩
    fromℕ (suc m) * fromℕ n          ∎
    where open ≈-Reasoning setoid

  fromℤ : ℤ → Carrier
  fromℤ (+ n)      = fromℕ n
  fromℤ (-[1+ n ]) = - fromℕ (suc n)

  fromℤ-cong : ∀ {x y} → x ≡ y → fromℤ x ≈ fromℤ y
  fromℤ-cong ≡.refl = refl

  fromℤ--‿homo : ∀ x → fromℤ (ℤ.- x) ≈ - fromℤ x
  fromℤ--‿homo (+ zero)   = sym -0#≈0#
  fromℤ--‿homo (+ suc n)  = refl
  fromℤ--‿homo (-[1+ n ]) = sym (-‿involutive (fromℕ (suc n)))

  ⊖-suc : ∀ m n → suc m ℤ.⊖ suc n ≡ m ℤ.⊖ n
  ⊖-suc m n with m ℕ.<ᵇ n
  ... | true  = ≡.refl
  ... | false = ≡.refl

  fromℤ-⊖ : ∀ m n → fromℤ (m ℤ.⊖ n) ≈ fromℕ m - fromℕ n
  fromℤ-⊖ zero    zero    = sym (trans (+-congˡ -0#≈0#) (+-identityʳ 0#))
  fromℤ-⊖ zero    (suc n) = sym (+-identityˡ (- fromℕ (suc n)))
  fromℤ-⊖ (suc m) zero    = sym (trans (+-congˡ -0#≈0#) (+-identityʳ (fromℕ (suc m))))
  fromℤ-⊖ (suc m) (suc n) = begin
    fromℤ (suc m ℤ.⊖ suc n)
      ≈⟨ fromℤ-cong (⊖-suc m n) ⟩
    fromℤ (m ℤ.⊖ n)
      ≈⟨ fromℤ-⊖ m n ⟩
    fromℕ m - fromℕ n
      ≈⟨ sym (+-identityˡ (fromℕ m - fromℕ n)) ⟩
    0# + (fromℕ m + - fromℕ n)
      ≈⟨ +-congʳ (sym (-‿inverseʳ 1#)) ⟩
    (1# + - 1#) + (fromℕ m + - fromℕ n)
      ≈⟨ +-assoc 1# (- 1#) (fromℕ m + - fromℕ n) ⟩
    1# + (- 1# + (fromℕ m + - fromℕ n))
      ≈⟨ +-congˡ (sym (+-assoc (- 1#) (fromℕ m) (- fromℕ n))) ⟩
    1# + ((- 1# + fromℕ m) + - fromℕ n)
      ≈⟨ +-congˡ (+-congʳ (+-comm (- 1#) (fromℕ m))) ⟩
    1# + ((fromℕ m + - 1#) + - fromℕ n)
      ≈⟨ +-congˡ (+-assoc (fromℕ m) (- 1#) (- fromℕ n)) ⟩
    1# + (fromℕ m + (- 1# + - fromℕ n))
      ≈⟨ sym (+-assoc 1# (fromℕ m) (- 1# + - fromℕ n)) ⟩
    (1# + fromℕ m) + (- 1# + - fromℕ n)
      ≈⟨ +-congˡ (trans (+-comm (- 1#) (- fromℕ n)) (sym (-‿anti-homo-+ 1# (fromℕ n)))) ⟩
    (1# + fromℕ m) - (1# + fromℕ n)
      ≈⟨ +-cong (sym (fromℕ-suc m)) (-‿cong (sym (fromℕ-suc n))) ⟩
    fromℕ (suc m) - fromℕ (suc n)
      ∎
    where open ≈-Reasoning setoid

  fromℤ-+-homo : ∀ x y → fromℤ (x ℤ.+ y) ≈ fromℤ x + fromℤ y
  fromℤ-+-homo (+ m)      (+ n)      = fromℕ-+-homo m n
  fromℤ-+-homo (+ m)      (-[1+ n ]) = fromℤ-⊖ m (suc n)
  fromℤ-+-homo (-[1+ m ]) (+ n)      = trans (fromℤ-⊖ n (suc m)) (+-comm (fromℕ n) (- fromℕ (suc m)))
  fromℤ-+-homo (-[1+ m ]) (-[1+ n ]) = begin
    - fromℕ (suc (suc (m ℕ.+ n)))
      ≈⟨ -‿cong (fromℕ-suc (suc (m ℕ.+ n))) ⟩
    - (1# + fromℕ (suc (m ℕ.+ n)))
      ≈⟨ -‿cong (+-congˡ (fromℕ-+-homo (suc m) n)) ⟩
    - (1# + (fromℕ (suc m) + fromℕ n))
      ≈⟨ -‿cong (+-comm 1# (fromℕ (suc m) + fromℕ n)) ⟩
    - ((fromℕ (suc m) + fromℕ n) + 1#)
      ≈⟨ -‿cong (+-assoc (fromℕ (suc m)) (fromℕ n) 1#) ⟩
    - (fromℕ (suc m) + (fromℕ n + 1#))
      ≈⟨ -‿cong (+-congˡ (trans (+-comm (fromℕ n) 1#) (sym (fromℕ-suc n)))) ⟩
    - (fromℕ (suc m) + fromℕ (suc n))
      ≈⟨ -‿anti-homo-+ (fromℕ (suc m)) (fromℕ (suc n)) ⟩
    - fromℕ (suc n) + - fromℕ (suc m)
      ≈⟨ +-comm (- fromℕ (suc n)) (- fromℕ (suc m)) ⟩
    - fromℕ (suc m) + - fromℕ (suc n)
      ∎
    where open ≈-Reasoning setoid

  fromℤ-+◃ : ∀ n → fromℤ (Sign.+ ℤ.◃ n) ≈ fromℕ n
  fromℤ-+◃ zero    = refl
  fromℤ-+◃ (suc n) = refl

  fromℤ--◃ : ∀ n → fromℤ (Sign.- ℤ.◃ n) ≈ - fromℕ n
  fromℤ--◃ zero    = sym -0#≈0#
  fromℤ--◃ (suc n) = refl

  fromℤ-*-homo : ∀ x y → fromℤ (x ℤ.* y) ≈ fromℤ x * fromℤ y
  fromℤ-*-homo (+ m) (+ n) = trans (fromℤ-+◃ (m ℕ.* n)) (fromℕ-*-homo m n)
  fromℤ-*-homo (+ m) (-[1+ n ]) = begin
    fromℤ (Sign.- ℤ.◃ (m ℕ.* suc n))
      ≈⟨ fromℤ--◃ (m ℕ.* suc n) ⟩
    - fromℕ (m ℕ.* suc n)
      ≈⟨ -‿cong (fromℕ-*-homo m (suc n)) ⟩
    - (fromℕ m * fromℕ (suc n))
      ≈⟨ -‿distribʳ-* (fromℕ m) (fromℕ (suc n)) ⟩
    fromℕ m * (- fromℕ (suc n))
      ∎
    where open ≈-Reasoning setoid
  fromℤ-*-homo (-[1+ m ]) (+ n) = begin
    fromℤ (Sign.- ℤ.◃ (suc m ℕ.* n))
      ≈⟨ fromℤ--◃ (suc m ℕ.* n) ⟩
    - fromℕ (suc m ℕ.* n)
      ≈⟨ -‿cong (fromℕ-*-homo (suc m) n) ⟩
    - (fromℕ (suc m) * fromℕ n)
      ≈⟨ -‿distribˡ-* (fromℕ (suc m)) (fromℕ n) ⟩
    (- fromℕ (suc m)) * fromℕ n
      ∎
    where open ≈-Reasoning setoid
  fromℤ-*-homo (-[1+ m ]) (-[1+ n ]) = begin
    fromℤ (Sign.+ ℤ.◃ (suc m ℕ.* suc n))
      ≈⟨ fromℤ-+◃ (suc m ℕ.* suc n) ⟩
    fromℕ (suc m ℕ.* suc n)
      ≈⟨ fromℕ-*-homo (suc m) (suc n) ⟩
    fromℕ (suc m) * fromℕ (suc n)
      ≈⟨ sym (-‿involutive (fromℕ (suc m) * fromℕ (suc n))) ⟩
    - (- (fromℕ (suc m) * fromℕ (suc n)))
      ≈⟨ -‿cong (-‿distribʳ-* (fromℕ (suc m)) (fromℕ (suc n))) ⟩
    - (fromℕ (suc m) * (- fromℕ (suc n)))
      ≈⟨ -‿distribˡ-* (fromℕ (suc m)) (- fromℕ (suc n)) ⟩
    (- fromℕ (suc m)) * (- fromℕ (suc n))
      ∎
    where open ≈-Reasoning setoid

  ℤ⟶R : ℤ-rawRing -Raw-AlmostCommutative⟶ R
  ℤ⟶R = record
    { ⟦_⟧    = fromℤ
    ; +-homo = fromℤ-+-homo
    ; *-homo = fromℤ-*-homo
    ; -‿homo = fromℤ--‿homo
    ; 0-homo = refl
    ; 1-homo = refl
    }

  zero-homo : ∀ x → T (isZeroℤ x) → 0# ≈ fromℤ x
  zero-homo (+ zero) _ = refl

  homo : Homomorphism _ _ c ℓ
  homo = record
    { from = record
      { rawRing = ℤ-rawRing
      ; isZero  = isZeroℤ
      }
    ; to            = R
    ; morphism      = ℤ⟶R
    ; Zero-C⟶Zero-R = zero-homo
    }

module Ops where
  open Eval (AlmostCommutativeRing.rawRing R) fromℤ public
  open import Tactic.RingSolver.Core.Polynomial.Base (Homomorphism.from homo)
  open import Algebra.Properties.Semiring.Exp.TCOptimised (AlmostCommutativeRing.semiring R)

  norm : ∀ {n} → Expr ℤ n → Poly n
  norm (Κ x)   = κ x
  norm (Ι x)   = ι x
  norm (x ⊕ y) = norm x ⊞ norm y
  norm (x ⊗ y) = norm x ⊠ norm y
  norm (⊝ x)   = ⊟ norm x
  norm (x ⊛ i) = norm x ⊡ i

  ⟦_⇓⟧ : ∀ {n} → Expr ℤ n → Vec Carrier n → Carrier
  ⟦ expr ⇓⟧ = ⟦ norm expr ⟧ₚ
    where
    open import Tactic.RingSolver.Core.Polynomial.Semantics homo
      renaming (⟦_⟧ to ⟦_⟧ₚ)

  correct : ∀ {n} (expr : Expr ℤ n) ρ → ⟦ expr ⇓⟧ ρ ≈ ⟦ expr ⟧ ρ
  correct = go
    where
    open import Tactic.RingSolver.Core.Polynomial.Homomorphism homo

    go : ∀ {n} (expr : Expr ℤ n) ρ → ⟦ expr ⇓⟧ ρ ≈ ⟦ expr ⟧ ρ
    go (Κ x)   ρ = κ-hom x ρ
    go (Ι x)   ρ = ι-hom x ρ
    go (x ⊕ y) ρ = ⊞-hom (norm x) (norm y) ρ ⟨ trans ⟩ (go x ρ ⟨ +-cong ⟩ go y ρ)
    go (x ⊗ y) ρ = ⊠-hom (norm x) (norm y) ρ ⟨ trans ⟩ (go x ρ ⟨ *-cong ⟩ go y ρ)
    go (⊝ x)   ρ = ⊟-hom (norm x) ρ   ⟨ trans ⟩ -‿cong (go x ρ)
    go (x ⊛ i) ρ = ⊡-hom (norm x) i ρ ⟨ trans ⟩ ^-congˡ i (go x ρ)

  open import Relation.Binary.Reflection setoid Ι ⟦_⟧ ⟦_⇓⟧ correct public

------------------------------------------------------------------------
-- Public solver API (compatible with Algebra.Solver.Ring combinators)
------------------------------------------------------------------------

con : ∀ {n} → ℤ → Expr ℤ n
con = Κ

infix  9 :-_
infixl 8 _:*_
infixl 7 _:+_ _:-_
infix  4 _:=_

:-_ : ∀ {n} → Expr ℤ n → Expr ℤ n
:-_ = ⊝_

_:+_ : ∀ {n} → Expr ℤ n → Expr ℤ n → Expr ℤ n
_:+_ = _⊕_

_:-_ : ∀ {n} → Expr ℤ n → Expr ℤ n → Expr ℤ n
x :- y = x ⊕ (⊝ y)

_:*_ : ∀ {n} → Expr ℤ n → Expr ℤ n → Expr ℤ n
_:*_ = _⊗_

_:=_ : ∀ {n} → Expr ℤ n → Expr ℤ n → Expr ℤ n × Expr ℤ n
_:=_ = _,_

solve : ∀ (n : ℕ) →
        (f : N-ary n (Expr ℤ n) (Expr ℤ n × Expr ℤ n)) →
        Eqʰ n _≈_ (curryⁿ (Ops.⟦_⇓⟧ (proj₁ (Ops.close n f)))) (curryⁿ (Ops.⟦_⇓⟧ (proj₂ (Ops.close n f)))) →
        Eq  n _≈_ (curryⁿ (Ops.⟦_⟧  (proj₁ (Ops.close n f)))) (curryⁿ (Ops.⟦_⟧  (proj₂ (Ops.close n f))))
solve = Ops.solve
{-# INLINE solve #-}
