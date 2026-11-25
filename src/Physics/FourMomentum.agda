------------------------------------------------------------------------
-- Four-Momenta over an Ordered Heyting Field
--
-- Defines 4-momenta (E, px, py, pz), setoid equality, 4-vector addition
-- (E-scheme), scalar multiplication, transverse momentum squared pt²,
-- Minkowski inner product, physicality predicates, Cauchy-Schwarz
-- non-negativity of p · q, and componentwise proximity Near₄.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)

module Physics.FourMomentum
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄} (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open OrderedHeytingField OHF
open import Algebra.Apartness.Bundles using (HeytingCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open HeytingCommutativeRing heytingCommutativeRing using (commutativeRing)
open CommutativeRing commutativeRing using (ring)
open import Algebra.Properties.Ring ring
  using (-0#≈0#; -‿distribˡ-*; -‿distribʳ-*; -‿anti-homo-+; -‿involutive)
open import Algebra.OrderedHeytingField.Properties OHF
open import Algebra.OrderedHeytingField.Continuity OHF

------------------------------------------------------------------------
-- 4-Momentum record and setoid
------------------------------------------------------------------------

record P4 : Set c where
  constructor mkP4
  field
    E  : Carrier
    px : Carrier
    py : Carrier
    pz : Carrier

open P4 public

0₄ : P4
0₄ = mkP4 0# 0# 0# 0#

infix 4 _≈₄_

record _≈₄_ (p q : P4) : Set ℓ₁ where
  constructor mk≈₄
  field
    E≈  : E  p ≈ E  q
    px≈ : px p ≈ px q
    py≈ : py p ≈ py q
    pz≈ : pz p ≈ pz q

open _≈₄_ public

≈₄-refl : ∀ {p} → p ≈₄ p
≈₄-refl = mk≈₄ refl refl refl refl

≈₄-sym : ∀ {p q} → p ≈₄ q → q ≈₄ p
≈₄-sym (mk≈₄ e x y z) = mk≈₄ (sym e) (sym x) (sym y) (sym z)

≈₄-trans : ∀ {p q r} → p ≈₄ q → q ≈₄ r → p ≈₄ r
≈₄-trans (mk≈₄ e₁ x₁ y₁ z₁) (mk≈₄ e₂ x₂ y₂ z₂) =
  mk≈₄ (trans e₁ e₂) (trans x₁ x₂) (trans y₁ y₂) (trans z₁ z₂)

≈₄-isEquivalence : IsEquivalence _≈₄_
≈₄-isEquivalence = record
  { refl  = ≈₄-refl
  ; sym   = ≈₄-sym
  ; trans = ≈₄-trans
  }

P4-setoid : Setoid c ℓ₁
P4-setoid = record
  { Carrier       = P4
  ; _≈_           = _≈₄_
  ; isEquivalence = ≈₄-isEquivalence
  }

------------------------------------------------------------------------
-- 4-Vector addition (E-scheme) and scalar multiplication
------------------------------------------------------------------------

infixl 6 _+₄_
infixr 7 _·₄_

_+₄_ : P4 → P4 → P4
p +₄ q = mkP4 (E p + E q) (px p + px q) (py p + py q) (pz p + pz q)

_·₄_ : Carrier → P4 → P4
a ·₄ p = mkP4 (a * E p) (a * px p) (a * py p) (a * pz p)

+₄-cong : ∀ {p₁ p₂ q₁ q₂} → p₁ ≈₄ p₂ → q₁ ≈₄ q₂ → (p₁ +₄ q₁) ≈₄ (p₂ +₄ q₂)
+₄-cong (mk≈₄ e₁ x₁ y₁ z₁) (mk≈₄ e₂ x₂ y₂ z₂) =
  mk≈₄ (+-cong e₁ e₂) (+-cong x₁ x₂) (+-cong y₁ y₂) (+-cong z₁ z₂)

+₄-comm : ∀ p q → (p +₄ q) ≈₄ (q +₄ p)
+₄-comm p q = mk≈₄ (+-comm (E p) (E q)) (+-comm (px p) (px q))
                   (+-comm (py p) (py q)) (+-comm (pz p) (pz q))

+₄-assoc : ∀ p q r → ((p +₄ q) +₄ r) ≈₄ (p +₄ (q +₄ r))
+₄-assoc p q r = mk≈₄ (+-assoc (E p) (E q) (E r)) (+-assoc (px p) (px q) (px r))
                      (+-assoc (py p) (py q) (py r)) (+-assoc (pz p) (pz q) (pz r))

+₄-identityˡ : ∀ p → (0₄ +₄ p) ≈₄ p
+₄-identityˡ p = mk≈₄ (+-identityˡ (E p)) (+-identityˡ (px p))
                      (+-identityˡ (py p)) (+-identityˡ (pz p))

+₄-identityʳ : ∀ p → (p +₄ 0₄) ≈₄ p
+₄-identityʳ p = mk≈₄ (+-identityʳ (E p)) (+-identityʳ (px p))
                      (+-identityʳ (py p)) (+-identityʳ (pz p))

·₄-cong : ∀ {a b p q} → a ≈ b → p ≈₄ q → (a ·₄ p) ≈₄ (b ·₄ q)
·₄-cong a≈b (mk≈₄ e x y z) =
  mk≈₄ (*-cong a≈b e) (*-cong a≈b x) (*-cong a≈b y) (*-cong a≈b z)

·₄-distribʳ-+ : ∀ a b p → ((a + b) ·₄ p) ≈₄ ((a ·₄ p) +₄ (b ·₄ p))
·₄-distribʳ-+ a b p =
  mk≈₄ (distribʳ (E p) a b) (distribʳ (px p) a b)
       (distribʳ (py p) a b) (distribʳ (pz p) a b)

1·₄-id : ∀ p → (1# ·₄ p) ≈₄ p
1·₄-id p = mk≈₄ (*-identityˡ (E p)) (*-identityˡ (px p))
                (*-identityˡ (py p)) (*-identityˡ (pz p))

------------------------------------------------------------------------
-- Transverse momentum squared, spatial norm squared, Minkowski product
------------------------------------------------------------------------

pt² : P4 → Carrier
pt² p = px p * px p + py p * py p

pt²-cong : ∀ {p q} → p ≈₄ q → pt² p ≈ pt² q
pt²-cong (mk≈₄ _ x y _) = +-cong (*-cong x x) (*-cong y y)

0≤pt² : ∀ p → 0# ≤ pt² p
0≤pt² p = ≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤ (0≤x² (px p)) (0≤x² (py p)))

_∙₃_ : P4 → P4 → Carrier
p ∙₃ q = px p * px q + py p * py q + pz p * pz q

∙₃-cong : ∀ {p₁ p₂ q₁ q₂} → p₁ ≈₄ p₂ → q₁ ≈₄ q₂ → (p₁ ∙₃ q₁) ≈ (p₂ ∙₃ q₂)
∙₃-cong (mk≈₄ _ x₁ y₁ z₁) (mk≈₄ _ x₂ y₂ z₂) =
  +-cong (+-cong (*-cong x₁ x₂) (*-cong y₁ y₂)) (*-cong z₁ z₂)

∙₃-sym : ∀ p q → (p ∙₃ q) ≈ (q ∙₃ p)
∙₃-sym p q = +-cong (+-cong (*-comm (px p) (px q)) (*-comm (py p) (py q)))
                    (*-comm (pz p) (pz q))

∣p∣² : P4 → Carrier
∣p∣² p = p ∙₃ p

0≤∣p∣² : ∀ p → 0# ≤ ∣p∣² p
0≤∣p∣² p = ≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤ (0≤pt² p) (0≤x² (pz p)))

infix 7 _∙₄_

_∙₄_ : P4 → P4 → Carrier
p ∙₄ q = E p * E q - (p ∙₃ q)

∙₄-cong : ∀ {p₁ p₂ q₁ q₂} → p₁ ≈₄ p₂ → q₁ ≈₄ q₂ → (p₁ ∙₄ q₁) ≈ (p₂ ∙₄ q₂)
∙₄-cong p≈@(mk≈₄ e₁ _ _ _) q≈@(mk≈₄ e₂ _ _ _) =
  +-cong (*-cong e₁ e₂) (-‿cong (∙₃-cong p≈ q≈))

∙₄-sym : ∀ p q → (p ∙₄ q) ≈ (q ∙₄ p)
∙₄-sym p q = +-cong (*-comm (E p) (E q)) (-‿cong (∙₃-sym p q))

∙₄-scaleˡ : ∀ a p q → ((a ·₄ p) ∙₄ q) ≈ a * (p ∙₄ q)
∙₄-scaleˡ a p q = begin
  (a * E p) * E q + - ((a * px p) * px q + (a * py p) * py q + (a * pz p) * pz q)
    ≈⟨ +-cong (*-assoc a (E p) (E q)) (-‿cong 3-factor) ⟩
  a * (E p * E q) + - (a * (p ∙₃ q))
    ≈⟨ +-congˡ (-‿distribʳ-* a (p ∙₃ q)) ⟩
  a * (E p * E q) + a * (- (p ∙₃ q))
    ≈⟨ sym (distribˡ a (E p * E q) (- (p ∙₃ q))) ⟩
  a * (E p * E q + - (p ∙₃ q))
    ∎
  where
  open ≈-Reasoning setoid
  3-factor : (a * px p) * px q + (a * py p) * py q + (a * pz p) * pz q ≈ a * (p ∙₃ q)
  3-factor = begin
    (a * px p) * px q + (a * py p) * py q + (a * pz p) * pz q
      ≈⟨ +-cong (+-cong (*-assoc a (px p) (px q)) (*-assoc a (py p) (py q)))
                (*-assoc a (pz p) (pz q)) ⟩
    (a * (px p * px q) + a * (py p * py q)) + a * (pz p * pz q)
      ≈⟨ +-congʳ (sym (distribˡ a (px p * px q) (py p * py q))) ⟩
    a * (px p * px q + py p * py q) + a * (pz p * pz q)
      ≈⟨ sym (distribˡ a (px p * px q + py p * py q) (pz p * pz q)) ⟩
    a * (p ∙₃ q)
      ∎

∙₄-scaleʳ : ∀ a p q → (p ∙₄ (a ·₄ q)) ≈ a * (p ∙₄ q)
∙₄-scaleʳ a p q =
  trans (∙₄-sym p (a ·₄ q)) (trans (∙₄-scaleˡ a q p) (*-congˡ (∙₄-sym q p)))

m² : P4 → Carrier
m² p = p ∙₄ p

------------------------------------------------------------------------
-- Physicality predicates
------------------------------------------------------------------------

IsPhysical : P4 → Set (ℓ₃ ⊔ ℓ₄)
IsPhysical p = (0# < E p) × (0# ≤ m² p)

IsMassless : P4 → Set (ℓ₁ ⊔ ℓ₃)
IsMassless p = (0# < E p) × (m² p ≈ 0#)

HasPosPt : P4 → Set ℓ₃
HasPosPt p = 0# < pt² p

massless⇒physical : ∀ {p} → IsMassless p → IsPhysical p
massless⇒physical (0<E , m²≈0) = 0<E , ≤-reflexive (sym m²≈0)

------------------------------------------------------------------------
-- Componentwise proximity (Near₄)
------------------------------------------------------------------------

record Near₄ (ε : Carrier) (p q : P4) : Set ℓ₃ where
  constructor mkNear₄
  field
    nearE  : Near ε (E  p) (E  q)
    nearPx : Near ε (px p) (px q)
    nearPy : Near ε (py p) (py q)
    nearPz : Near ε (pz p) (pz q)

open Near₄ public

Near₄-refl : ∀ {ε p} → 0# < ε → Near₄ ε p p
Near₄-refl 0<ε = mkNear₄ (Near-refl 0<ε) (Near-refl 0<ε) (Near-refl 0<ε) (Near-refl 0<ε)

Near₄-sym : ∀ {ε p q} → Near₄ ε p q → Near₄ ε q p
Near₄-sym (mkNear₄ e x y z) = mkNear₄ (Near-sym e) (Near-sym x) (Near-sym y) (Near-sym z)

Near₄-trans : ∀ {ε₁ ε₂ p q r} → Near₄ ε₁ p q → Near₄ ε₂ q r → Near₄ (ε₁ + ε₂) p r
Near₄-trans (mkNear₄ e₁ x₁ y₁ z₁) (mkNear₄ e₂ x₂ y₂ z₂) =
  mkNear₄ (Near-trans e₁ e₂) (Near-trans x₁ x₂) (Near-trans y₁ y₂) (Near-trans z₁ z₂)

Near₄-mono : ∀ {ε₁ ε₂ p q} → ε₁ ≤ ε₂ → Near₄ ε₁ p q → Near₄ ε₂ p q
Near₄-mono le (mkNear₄ e x y z) =
  mkNear₄ (Near-mono le e) (Near-mono le x) (Near-mono le y) (Near-mono le z)

Near₄-resp-≈ : ∀ {ε p₁ p₂ q₁ q₂} → p₁ ≈₄ p₂ → q₁ ≈₄ q₂ → Near₄ ε p₁ q₁ → Near₄ ε p₂ q₂
Near₄-resp-≈ (mk≈₄ e₁ x₁ y₁ z₁) (mk≈₄ e₂ x₂ y₂ z₂) (mkNear₄ e x y z) =
  mkNear₄ (Near-resp-≈ e₁ e₂ e) (Near-resp-≈ x₁ x₂ x)
          (Near-resp-≈ y₁ y₂ y) (Near-resp-≈ z₁ z₂ z)

Near₄-+₄ : ∀ {ε₁ ε₂ p₁ p₂ q₁ q₂} →
           Near₄ ε₁ p₁ q₁ → Near₄ ε₂ p₂ q₂ → Near₄ (ε₁ + ε₂) (p₁ +₄ p₂) (q₁ +₄ q₂)
Near₄-+₄ (mkNear₄ e₁ x₁ y₁ z₁) (mkNear₄ e₂ x₂ y₂ z₂) =
  mkNear₄ (Near-+ e₁ e₂) (Near-+ x₁ x₂) (Near-+ y₁ y₂) (Near-+ z₁ z₂)

-- Soft absorption: adding a soft 4-momentum s within δ of 0₄ perturbs p by at most δ
Near₄-soft-absorb : ∀ {δ p s} → Near₄ δ s 0₄ → Near₄ δ (p +₄ s) p
Near₄-soft-absorb {δ} {p} {s} (mkNear₄ e x y z) =
  mkNear₄ (shift (E p) (E s) e) (shift (px p) (px s) x)
          (shift (py p) (py s) y) (shift (pz p) (pz s) z)
  where
  open ≈-Reasoning setoid
  shift : ∀ a b → Near δ b 0# → Near δ (a + b) a
  shift a b (-δ<b-0 , b-0<δ) =
    <-respʳ-≈ eq -δ<b-0 , <-respˡ-≈ eq b-0<δ
    where
    eq : b - 0# ≈ (a + b) - a
    eq = begin
      b + - 0#        ≈⟨ +-congˡ -0#≈0# ⟩
      b + 0#          ≈⟨ +-identityʳ b ⟩
      b               ≈⟨ sym (+-identityˡ b) ⟩
      0# + b          ≈⟨ +-congʳ (sym (-‿inverseʳ a)) ⟩
      (a + - a) + b   ≈⟨ +-assoc a (- a) b ⟩
      a + (- a + b)   ≈⟨ +-congˡ (+-comm (- a) b) ⟩
      a + (b + - a)   ≈⟨ sym (+-assoc a b (- a)) ⟩
      (a + b) + - a   ∎

------------------------------------------------------------------------
-- Cauchy-Schwarz, physicality closure, and continuity
------------------------------------------------------------------------

cauchy-schwarz-3 : ∀ p q → (p ∙₃ q) * (p ∙₃ q) ≤ ∣p∣² p * ∣p∣² q
cauchy-schwarz-3 p q = solve-≤ (eq (px p) (py p) (pz p) (px q) (py q) (pz q)) 0≤rhs
  where
  d₁ = px p * py q - py p * px q
  d₂ = px p * pz q - pz p * px q
  d₃ = py p * pz q - pz p * py q
  eq : ∀ x₁ y₁ z₁ x₂ y₂ z₂ →
       ((x₁ * x₁ + y₁ * y₁) + z₁ * z₁) * ((x₂ * x₂ + y₂ * y₂) + z₂ * z₂)
       - ((x₁ * x₂ + y₁ * y₂) + z₁ * z₂) * ((x₁ * x₂ + y₁ * y₂) + z₁ * z₂)
       ≈ ((x₁ * y₂ - y₁ * x₂) * (x₁ * y₂ - y₁ * x₂)
        + (x₁ * z₂ - z₁ * x₂) * (x₁ * z₂ - z₁ * x₂))
        + (y₁ * z₂ - z₁ * y₂) * (y₁ * z₂ - z₁ * y₂)
  eq = ring-solve
  0≤rhs : 0# ≤ (d₁ * d₁ + d₂ * d₂) + d₃ * d₃
  0≤rhs = ≤-respˡ-≈ (+-identityˡ 0#)
            (+-mono-≤ (≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤ (0≤x² d₁) (0≤x² d₂))) (0≤x² d₃))

0≤∙₄ : ∀ {p q} → IsPhysical p → IsPhysical q → 0# ≤ p ∙₄ q
0≤∙₄ {p} {q} (0<Ep , 0≤mp) (0<Eq , 0≤mq) =
  ≤-respˡ-≈ (-‿inverseʳ (p ∙₃ q)) (+-monoʳ-≤ (- (p ∙₃ q)) pq≤EE)
  where
  ∣p∣²≤Ep² : ∣p∣² p ≤ E p * E p
  ∣p∣²≤Ep² = solve-≤ refl 0≤mp
  ∣q∣²≤Eq² : ∣p∣² q ≤ E q * E q
  ∣q∣²≤Eq² = solve-≤ refl 0≤mq
  pq²≤EE² : (p ∙₃ q) * (p ∙₃ q) ≤ (E p * E q) * (E p * E q)
  pq²≤EE² =
    ≤-trans (cauchy-schwarz-3 p q)
      (≤-respʳ-≈ eq-sq
        (≤-trans (*-monoʳ-≤-nonNeg (0≤∣p∣² q) ∣p∣²≤Ep²)
                 (*-monoˡ-≤-nonNeg (0≤x² (E p)) ∣q∣²≤Eq²)))
    where
    eq-sq : (E p * E p) * (E q * E q) ≈ (E p * E q) * (E p * E q)
    eq-sq = ring-solve
  0<EE : 0# < E p * E q
  0<EE = *-pos-< 0<Ep 0<Eq
  pq≤EE : p ∙₃ q ≤ E p * E q
  pq≤EE = ≯⇒≤ λ EE<pq →
    let 0<pq = <-trans 0<EE EE<pq
        EE²<pq² = <-trans (*-monoˡ-<-pos 0<EE EE<pq) (*-monoʳ-<-pos 0<pq EE<pq)
    in ≤⇒≯ pq²≤EE² EE²<pq²

IsPhysical-resp-≈ : ∀ {p q} → p ≈₄ q → IsPhysical p → IsPhysical q
IsPhysical-resp-≈ p≈q (0<Ep , 0≤mp) =
  <-respʳ-≈ (E≈ p≈q) 0<Ep , ≤-respʳ-≈ (∙₄-cong p≈q p≈q) 0≤mp

IsPhysical-scale : ∀ {a p} → 0# < a → IsPhysical p → IsPhysical (a ·₄ p)
IsPhysical-scale {a} {p} 0<a (0<Ep , 0≤mp) =
  *-pos-< 0<a 0<Ep , ≤-respʳ-≈ (sym eq) (*-nonNeg (0≤x² a) 0≤mp)
  where
  eq : m² (a ·₄ p) ≈ (a * a) * m² p
  eq = trans (∙₄-scaleˡ a p (a ·₄ p))
             (trans (*-congˡ (∙₄-scaleʳ a p p)) (sym (*-assoc a a (m² p))))

IsPhysical-+₄ : ∀ {p q} → IsPhysical p → IsPhysical q → IsPhysical (p +₄ q)
IsPhysical-+₄ {p} {q} physP@(0<Ep , 0≤mp) physQ@(0<Eq , 0≤mq) =
  <-respˡ-≈ (+-identityˡ 0#) (+-mono-< 0<Ep 0<Eq) ,
  ≤-respʳ-≈ (eq (E p) (px p) (py p) (pz p) (E q) (px q) (py q) (pz q)) 0≤sum
  where
  eq : ∀ e₁ x₁ y₁ z₁ e₂ x₂ y₂ z₂ →
       ((e₁ * e₁ - ((x₁ * x₁ + y₁ * y₁) + z₁ * z₁))
        + (e₂ * e₂ - ((x₂ * x₂ + y₂ * y₂) + z₂ * z₂)))
       + 2# * (e₁ * e₂ - ((x₁ * x₂ + y₁ * y₂) + z₁ * z₂))
       ≈ (e₁ + e₂) * (e₁ + e₂)
         - (((x₁ + x₂) * (x₁ + x₂) + (y₁ + y₂) * (y₁ + y₂)) + (z₁ + z₂) * (z₁ + z₂))
  eq = ring-solve
  0≤sum : 0# ≤ (m² p + m² q) + 2# * (p ∙₄ q)
  0≤sum = ≤-respˡ-≈ (+-identityˡ 0#)
            (+-mono-≤ (≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤ 0≤mp 0≤mq))
                      (*-nonNeg (<⇒≤ 0<2) (0≤∙₄ physP physQ)))

HasPosPt-resp-≈ : ∀ {p q} → p ≈₄ q → HasPosPt p → HasPosPt q
HasPosPt-resp-≈ p≈q posP = <-respʳ-≈ (pt²-cong p≈q) posP

HasPosPt-scale : ∀ {a p} → 0# < a → HasPosPt p → HasPosPt (a ·₄ p)
HasPosPt-scale {a} {p} 0<a posP =
  <-respʳ-≈ (eq a (px p) (py p)) (*-pos-< (*-pos-< 0<a 0<a) posP)
  where
  eq : ∀ s x y → (s * s) * (x * x + y * y) ≈ (s * x) * (s * x) + (s * y) * (s * y)
  eq = ring-solve

Near₄-pt²-cont : ∀ p {ε} → 0# < ε →
                 Σ Carrier λ δ →
                   (0# < δ) ×
                   (∀ q → Near₄ δ q p → Near ε (pt² q) (pt² p))
Near₄-pt²-cont p {ε} 0<ε =
  let (δx , 0<δx , fx) = Near-sq-cont (px p) (0<half 0<ε)
      (δy , 0<δy , fy) = Near-sq-cont (py p) (0<half 0<ε)
      (δ , 0<δ , δ<δx , δ<δy) = both< 0<δx 0<δy
  in δ , 0<δ , λ q nq →
    Near-mono (≤-reflexive (half+half≈id ε))
      (Near-+ (fx (Near-mono (<⇒≤ δ<δx) (nearPx nq)))
              (fy (Near-mono (<⇒≤ δ<δy) (nearPy nq))))

Near₄-∙₄-cont : ∀ p q {ε} → 0# < ε →
                Σ Carrier λ δ →
                  (0# < δ) ×
                  (∀ p' q' → Near₄ δ p' p → Near₄ δ q' q → Near ε (p' ∙₄ q') (p ∙₄ q))
Near₄-∙₄-cont p q {ε} 0<ε =
  let e4 = half (half ε)
      0<e4 = 0<half (0<half 0<ε)
      (δE , 0<δE , fE) = Near-*-cont (E  p) (E  q) 0<e4
      (δx , 0<δx , fx) = Near-*-cont (px p) (px q) 0<e4
      (δy , 0<δy , fy) = Near-*-cont (py p) (py q) 0<e4
      (δz , 0<δz , fz) = Near-*-cont (pz p) (pz q) 0<e4
      (δ₁ , 0<δ₁ , δ₁<δE , δ₁<δx) = both< 0<δE 0<δx
      (δ₂ , 0<δ₂ , δ₂<δy , δ₂<δz) = both< 0<δy 0<δz
      (δ  , 0<δ  , δ<δ₁  , δ<δ₂)  = both< 0<δ₁ 0<δ₂
      eq4 : e4 + ((e4 + e4) + e4) ≈ (e4 + e4) + (e4 + e4)
      eq4 = ring-solve
      4e4≈ε : e4 + ((e4 + e4) + e4) ≈ ε
      4e4≈ε = trans eq4 (trans (+-cong (half+half≈id (half ε)) (half+half≈id (half ε))) (half+half≈id ε))
  in δ , 0<δ , λ p' q' np nq →
    Near-mono (≤-reflexive 4e4≈ε)
      (Near--
        (fE (Near-mono (<⇒≤ (<-trans δ<δ₁ δ₁<δE)) (nearE np))
            (Near-mono (<⇒≤ (<-trans δ<δ₁ δ₁<δE)) (nearE nq)))
        (Near-+
          (Near-+
            (fx (Near-mono (<⇒≤ (<-trans δ<δ₁ δ₁<δx)) (nearPx np))
                (Near-mono (<⇒≤ (<-trans δ<δ₁ δ₁<δx)) (nearPx nq)))
            (fy (Near-mono (<⇒≤ (<-trans δ<δ₂ δ₂<δy)) (nearPy np))
                (Near-mono (<⇒≤ (<-trans δ<δ₂ δ₂<δy)) (nearPy nq))))
          (fz (Near-mono (<⇒≤ (<-trans δ<δ₂ δ₂<δz)) (nearPz np))
              (Near-mono (<⇒≤ (<-trans δ<δ₂ δ₂<δz)) (nearPz nq)))))
