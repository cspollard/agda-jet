------------------------------------------------------------------------
-- Automatic CommutativeRing Solver over ℤ Coefficients
--
-- Uses agda-stdlib's sparse Horner-normal-form polynomial engine
-- (`Tactic.RingSolver.Core.Polynomial.*`) with ℤ as the decidable
-- coefficient ring, so polynomial identities (including additive
-- cancellation `x - x ≈ 0#`) are solved over any abstract
-- `CommutativeRing` without requiring decidable equality on the carrier.
--
-- Key design:
--   1. `norm : Expr ℤ n → Poly n` is completely independent of `CR`.
--   2. `Soundness.solve-by-norm` proves `⟦ le ⟧ ρ ≈ ⟦ re ⟧ ρ` from
--      `norm le ≡ norm re` (`≡.refl`), so Agda only reduces pure ℤ
--      polynomials and never compares evaluated neutral `Carrier` terms.
--   3. `solve-ring` / `solve-ring-for` automatically reflects both
--      quantified (`∀ x y → lhs ≈ rhs`) and unquantified (`lhs ≈ rhs`)
--      equations, collecting unrecognized subterms as atoms.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

module Tactic.CommutativeRingSolver where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Integer.Base using () renaming (+_ to posℤ)
import Data.Integer.Properties as ℤP
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Maybe.Base as Maybe using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Reflection using (toTerm)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Sign.Base as Sign using (Sign)
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤)
open import Data.Vec.Base using (Vec)
import Data.Vec.Reflection as VecRefl
open import Function.Base using (_⟨_⟩_; _$_; case_of_)
open import Reflection renaming (con to rcon)
open import Reflection.AST.AlphaEquality using (_=α=_)
open import Reflection.AST.Argument using (Args; _⟨∷⟩_; _⟅∷⟆_)
open import Reflection.AST.DeBruijn using (weaken)
open import Reflection.AST.Term using (stripPis; prependVLams; _⋯⟅∷⟆_)
open import Reflection.TCM.Syntax
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open import Tactic.RingSolver.Core.AlmostCommutativeRing
  using (AlmostCommutativeRing; _-Raw-AlmostCommutative⟶_; fromCommutativeRing)
open import Tactic.RingSolver.Core.Expression public
open import Tactic.RingSolver.Core.Polynomial.Parameters
  using (RawCoeff; Homomorphism)

------------------------------------------------------------------------
-- 1. Pure ℤ-polynomial normalizer (independent of any CommutativeRing)
------------------------------------------------------------------------

ℤ-isZero : ℤ → Bool
ℤ-isZero (+ zero) = true
ℤ-isZero _        = false

ℤ-rawCoeff : RawCoeff _ _
ℤ-rawCoeff = record
  { rawRing = CommutativeRing.rawRing ℤP.+-*-commutativeRing
  ; isZero  = ℤ-isZero
  }

open import Tactic.RingSolver.Core.Polynomial.Base ℤ-rawCoeff public
  using (Poly; κ; ι; _⊞_; _⊠_; ⊟_; _⊡_)

norm : ∀ {n} → Expr ℤ n → Poly n
norm (Κ x)   = κ x
norm (Ι x)   = ι x
norm (x ⊕ y) = norm x ⊞ norm y
norm (x ⊗ y) = norm x ⊠ norm y
norm (⊝ x)   = ⊟ norm x
norm (x ⊛ i) = norm x ⊡ i

------------------------------------------------------------------------
-- 2. Soundness over any abstract CommutativeRing
------------------------------------------------------------------------

module Soundness {c ℓ} (CR : CommutativeRing c ℓ) where
  open CommutativeRing CR
  open import Algebra.Properties.Ring ring
    using (-0#≈0#; -‿distribˡ-*; -‿distribʳ-*; -‿anti-homo-+; -‿involutive)

  private
    R : AlmostCommutativeRing c ℓ
    R = fromCommutativeRing CR (λ _ → nothing)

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

    ℤ⟶R : RawCoeff.rawRing ℤ-rawCoeff -Raw-AlmostCommutative⟶ R
    ℤ⟶R = record
      { ⟦_⟧    = fromℤ
      ; +-homo = fromℤ-+-homo
      ; *-homo = fromℤ-*-homo
      ; -‿homo = fromℤ--‿homo
      ; 0-homo = refl
      ; 1-homo = refl
      }

    zero-homo : ∀ x → T (ℤ-isZero x) → 0# ≈ fromℤ x
    zero-homo (+ zero) _ = refl

    homo : Homomorphism _ _ c ℓ
    homo = record
      { from          = ℤ-rawCoeff
      ; to            = R
      ; morphism      = ℤ⟶R
      ; Zero-C⟶Zero-R = zero-homo
      }

    open import Tactic.RingSolver.Core.Polynomial.Semantics homo
      renaming (⟦_⟧ to ⟦_⟧ₚ)
    open import Tactic.RingSolver.Core.Polynomial.Homomorphism homo
    open import Algebra.Properties.Semiring.Exp.TCOptimised
      (AlmostCommutativeRing.semiring R)

  open Eval (AlmostCommutativeRing.rawRing R) fromℤ public

  correct : ∀ {n} (e : Expr ℤ n) ρ → ⟦ norm e ⟧ₚ ρ ≈ ⟦ e ⟧ ρ
  correct (Κ x)   ρ = κ-hom x ρ
  correct (Ι x)   ρ = ι-hom x ρ
  correct (x ⊕ y) ρ = ⊞-hom (norm x) (norm y) ρ ⟨ trans ⟩ (correct x ρ ⟨ +-cong ⟩ correct y ρ)
  correct (x ⊗ y) ρ = ⊠-hom (norm x) (norm y) ρ ⟨ trans ⟩ (correct x ρ ⟨ *-cong ⟩ correct y ρ)
  correct (⊝ x)   ρ = ⊟-hom (norm x) ρ          ⟨ trans ⟩ -‿cong (correct x ρ)
  correct (x ⊛ i) ρ = ⊡-hom (norm x) i ρ        ⟨ trans ⟩ ^-congˡ i (correct x ρ)

  solve-by-norm : ∀ {n} (le re : Expr ℤ n) (ρ : Vec Carrier n) →
                  norm le ≡ norm re → ⟦ le ⟧ ρ ≈ ⟦ re ⟧ ρ
  solve-by-norm le re ρ eq =
    trans (sym (correct le ρ))
      (trans (≡.subst (λ p → ⟦ norm le ⟧ₚ ρ ≈ ⟦ p ⟧ₚ ρ) eq refl) (correct re ρ))

------------------------------------------------------------------------
-- 3. Automatic Reflection Macro
------------------------------------------------------------------------

private
  data RawExpr : Set where
    rCon : ℤ → RawExpr
    rVar : ℕ → RawExpr
    rAdd : RawExpr → RawExpr → RawExpr
    rMul : RawExpr → RawExpr → RawExpr
    rNeg : RawExpr → RawExpr

  getVis : Arg Term → Maybe Term
  getVis (arg (arg-info visible _) x) = just x
  getVis _                            = nothing

  last2Vis : Args Term → Maybe (Term × Term)
  last2Vis args = go (List.mapMaybe getVis args)
    where
    go : List Term → Maybe (Term × Term)
    go (x ∷ y ∷ []) = just (x , y)
    go (_ ∷ xs)     = go xs
    go []           = nothing

  hasVis : Args Term → Bool
  hasVis []                              = false
  hasVis (arg (arg-info visible _) _ ∷ _) = true
  hasVis (_ ∷ xs)                        = hasVis xs

  atMost1Vis : Args Term → Bool
  atMost1Vis []                                = true
  atMost1Vis (arg (arg-info visible _) _ ∷ xs) = noVis xs
    where
    noVis : Args Term → Bool
    noVis []                              = true
    noVis (arg (arg-info visible _) _ ∷ _) = false
    noVis (_ ∷ ys)                        = noVis ys
  atMost1Vis (_ ∷ xs)                          = atMost1Vis xs

  lookupAtom : Term → List Term → ℕ → Maybe ℕ
  lookupAtom t []       _ = nothing
  lookupAtom t (a ∷ as) i = if (t =α= a) then just i else lookupAtom t as (suc i)

  internAtom : Term → List Term → ℕ × List Term
  internAtom t atoms with lookupAtom t atoms 0
  ... | just i  = i , atoms
  ... | nothing = List.length atoms , List._++_ atoms (t ∷ [])

  toFinTerm : ℕ → Term
  toFinTerm zero    = rcon (quote Fin.zero) []
  toFinTerm (suc n) = rcon (quote Fin.suc) (toFinTerm n ⟨∷⟩ [])

  toℤTerm : ℤ → Term
  toℤTerm (+ n)      = rcon (quote posℤ) (toTerm n ⟨∷⟩ [])
  toℤTerm (-[1+ n ]) = rcon (quote ℤ.-[1+_]) (toTerm n ⟨∷⟩ [])

  record RingOps : Set where
    field
      opAdd opMul opNeg opSub op0 op1 op2 : Term

  parseTerm : RingOps → List Term → Term → TC (RawExpr × List Term)
  parseTerm ops atoms t = go atoms t
    where
    open RingOps ops

    mutual
      go : List Term → Term → TC (RawExpr × List Term)
      go as (def nm xs) = goDef as nm xs
      go as other       = let i , as' = internAtom other as in pure (rVar i , as')

      tryBin : List Term → Name → Args Term → Args Term → TC (Maybe (RawExpr × List Term))
      tryBin as nm acc (x ⟨∷⟩ y ⟨∷⟩ []) =
        if hasVis acc then (do
          ht ← normalise (def nm (List.reverse acc))
          if (ht =α= opAdd)
            then (do ex , as₁ ← go as x; ey , as₂ ← go as₁ y; pure (just (rAdd ex ey , as₂)))
            else if (ht =α= opMul)
            then (do ex , as₁ ← go as x; ey , as₂ ← go as₁ y; pure (just (rMul ex ey , as₂)))
            else if (ht =α= opSub)
            then (do ex , as₁ ← go as x; ey , as₂ ← go as₁ y; pure (just (rAdd ex (rNeg ey) , as₂)))
            else pure nothing)
        else pure nothing
      tryBin as nm acc (a ∷ rest) = tryBin as nm (a ∷ acc) rest
      tryBin _  _  _   []         = pure nothing

      tryUn : List Term → Name → Args Term → Args Term → TC (Maybe (RawExpr × List Term))
      tryUn as nm acc (x ⟨∷⟩ []) =
        if hasVis acc then (do
          ht ← normalise (def nm (List.reverse acc))
          if (ht =α= opNeg)
            then (do ex , as₁ ← go as x; pure (just (rNeg ex , as₁)))
            else pure nothing)
        else pure nothing
      tryUn as nm acc (a ∷ rest) = tryUn as nm (a ∷ acc) rest
      tryUn _  _  _   []         = pure nothing

      isAddOf1s : Term → TC Bool
      isAddOf1s (def nm xs) = check2 [] xs
        where
        check2 : Args Term → Args Term → TC Bool
        check2 acc (x ⟨∷⟩ y ⟨∷⟩ []) =
          if hasVis acc then (do
            ht ← normalise (def nm (List.reverse acc))
            if (ht =α= opAdd)
              then (do x' ← reduce x; y' ← reduce y; pure (if (x' =α= op1) then (y' =α= op1) else false))
              else pure false)
          else pure false
        check2 acc (a ∷ rest) = check2 (a ∷ acc) rest
        check2 _   []         = pure false
      isAddOf1s _ = pure false

      goDef : List Term → Name → Args Term → TC (RawExpr × List Term)
      goDef as nm xs = do
        nothing ← tryBin as nm [] xs
          where just res → pure res
        nothing ← tryUn as nm [] xs
          where just res → pure res
        if atMost1Vis xs
          then (do
            ft ← reduce (def nm xs)
            if (ft =α= op0) then pure (rCon (+ 0) , as)
              else if (ft =α= op1) then pure (rCon (+ 1) , as)
              else do
                is2 ← isAddOf1s ft
                if is2 then pure (rCon (+ 2) , as)
                  else let i , as' = internAtom (def nm xs) as in pure (rVar i , as'))
          else let i , as' = internAtom (def nm xs) as in pure (rVar i , as')

  rawToExprTerm : Term → RawExpr → Term
  rawToExprTerm `n (rCon z)   = rcon (quote Κ)   (1 ⋯⟅∷⟆ quoteTerm ℤ ⟅∷⟆ `n ⟅∷⟆ toℤTerm z ⟨∷⟩ [])
  rawToExprTerm `n (rVar i)   = rcon (quote Ι)   (1 ⋯⟅∷⟆ quoteTerm ℤ ⟅∷⟆ `n ⟅∷⟆ toFinTerm i ⟨∷⟩ [])
  rawToExprTerm `n (rAdd x y) = rcon (quote _⊕_) (1 ⋯⟅∷⟆ quoteTerm ℤ ⟅∷⟆ `n ⟅∷⟆ rawToExprTerm `n x ⟨∷⟩ rawToExprTerm `n y ⟨∷⟩ [])
  rawToExprTerm `n (rMul x y) = rcon (quote _⊗_) (1 ⋯⟅∷⟆ quoteTerm ℤ ⟅∷⟆ `n ⟅∷⟆ rawToExprTerm `n x ⟨∷⟩ rawToExprTerm `n y ⟨∷⟩ [])
  rawToExprTerm `n (rNeg x)   = rcon (quote ⊝_)  (1 ⋯⟅∷⟆ quoteTerm ℤ ⟅∷⟆ `n ⟅∷⟆ rawToExprTerm `n x ⟨∷⟩ [])

  atomsToVecTerm : List Term → Term
  atomsToVecTerm []       = VecRefl.`[]
  atomsToVecTerm (t ∷ ts) = t VecRefl.`∷ atomsToVecTerm ts

  extendCtx : List (String × Arg Type) → ∀ {a} {A : Set a} → TC A → TC A
  extendCtx []              m = m
  extendCtx ((s , ty) ∷ xs) m = extendContext s ty (extendCtx xs m)

solve-ring-for : Term → Term → TC ⊤
solve-ring-for `CR₀ hole = do
  `CR ← checkType `CR₀ (def (quote CommutativeRing) (unknown ⟨∷⟩ unknown ⟨∷⟩ []))
  commitTC
  `CRTy ← inferType `CR >>= reduce
  let `lvlArgs = case `CRTy of λ where
        (def _ (`c ⟨∷⟩ `ℓ ⟨∷⟩ [])) → `c ⟅∷⟆ `ℓ ⟅∷⟆ []
        _                          → 2 ⋯⟅∷⟆ []
  let crApp = λ nm extra → def nm (List._++_ `lvlArgs (`CR ⟨∷⟩ extra))
  opAdd ← normalise (crApp (quote CommutativeRing._+_)  [])
  opMul ← normalise (crApp (quote CommutativeRing._*_)  [])
  opNeg ← normalise (crApp (quote (CommutativeRing.-_)) [])
  opSub ← normalise (crApp (quote CommutativeRing._-_)  [])
  op0   ← reduce    (crApp (quote CommutativeRing.0#)   [])
  op1   ← reduce    (crApp (quote CommutativeRing.1#)   [])
  op2   ← normalise (crApp (quote CommutativeRing._+_)  (op1 ⟨∷⟩ op1 ⟨∷⟩ []))
  goal ← inferType hole >>= reduce
  let varsAndTypes , eqTerm = stripPis goal
  let varNames = List.map proj₁ varsAndTypes
  let k = List.length varNames
  let `CR' = weaken k `CR
  let ops = record
        { opAdd = weaken k opAdd
        ; opMul = weaken k opMul
        ; opNeg = weaken k opNeg
        ; opSub = weaken k opSub
        ; op0   = weaken k op0
        ; op1   = weaken k op1
        ; op2   = weaken k op2
        }
  just (lhs , rhs) ← pure (case eqTerm of λ where
    (def _ args) → last2Vis args
    _            → nothing)
    where nothing → typeError (strErr "solve-ring: expected equation LHS ≈ RHS, got: " ∷ termErr eqTerm ∷ [])
  (lhsRaw , rhsRaw , atoms) ← extendCtx varsAndTypes (do
    lhsRaw , atoms₁ ← parseTerm ops [] lhs
    rhsRaw , atoms₂ ← parseTerm ops atoms₁ rhs
    pure (lhsRaw , rhsRaw , atoms₂))
  let `n     = toTerm (List.length atoms)
  let `le    = rawToExprTerm `n lhsRaw
  let `re    = rawToExprTerm `n rhsRaw
  let `ρ     = atomsToVecTerm atoms
  let `refl≡ = rcon (quote ≡.refl) []
  let `lvlArgs' = List.map (λ { (arg i t) → arg i (weaken k t) }) `lvlArgs
  let `proof = def (quote Soundness.solve-by-norm) (List._++_ `lvlArgs' (`CR' ⟨∷⟩ `n ⟅∷⟆ `le ⟨∷⟩ `re ⟨∷⟩ `ρ ⟨∷⟩ `refl≡ ⟨∷⟩ []))
  unify hole (prependVLams varNames `proof)

macro
  solve-ring : Name → Term → TC ⊤
  solve-ring cr = solve-ring-for (def cr [])
