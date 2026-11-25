------------------------------------------------------------------------
-- e+e- Kinematic Space (Purely Algebraic)
--
-- Instantiates KinematicSpace over IsPhysical 4-momenta with angular
-- separation Δ²(p, q) = (p ∙₄ q) / (E p * E q), which equals
-- 1 - cos θ for massless particles and requires zero transcendental
-- axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)

module Physics.Kinematics.EE
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄} (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open import Algebra.OrderedHeytingField.Continuity OHF
open import Physics.FourMomentum OHF
open import Physics.Kinematics OHF

private
  inv⁺-cong : ∀ {x y} → x ≈ y → (0<x : 0# < x) (0<y : 0# < y) → inv⁺ x 0<x ≈ inv⁺ y 0<y
  inv⁺-cong {x} {y} x≈y 0<x 0<y = begin
    inv⁺ x 0<x                        ≈⟨ sym (*-identityʳ _) ⟩
    inv⁺ x 0<x * 1#                   ≈⟨ *-congˡ (sym (inv⁺-inverseʳ y 0<y)) ⟩
    inv⁺ x 0<x * (y * inv⁺ y 0<y)     ≈⟨ sym (*-assoc _ y _) ⟩
    (inv⁺ x 0<x * y) * inv⁺ y 0<y     ≈⟨ *-congʳ (*-congˡ (sym x≈y)) ⟩
    (inv⁺ x 0<x * x) * inv⁺ y 0<y     ≈⟨ *-congʳ (inv⁺-inverseˡ x 0<x) ⟩
    1# * inv⁺ y 0<y                   ≈⟨ *-identityˡ _ ⟩
    inv⁺ y 0<y                        ∎
    where open ≈-Reasoning setoid

  inv⁺-mul : ∀ {x y} (0<x : 0# < x) (0<y : 0# < y) →
             inv⁺ (x * y) (*-pos-< 0<x 0<y) ≈ inv⁺ x 0<x * inv⁺ y 0<y
  inv⁺-mul {x} {y} 0<x 0<y = begin
    ixy                             ≈⟨ sym (*-identityʳ ixy) ⟩
    ixy * 1#                        ≈⟨ *-congˡ (sym xy*ixiy) ⟩
    ixy * ((x * y) * (ix * iy))     ≈⟨ sym (*-assoc ixy (x * y) (ix * iy)) ⟩
    (ixy * (x * y)) * (ix * iy)     ≈⟨ *-congʳ (inv⁺-inverseˡ (x * y) (*-pos-< 0<x 0<y)) ⟩
    1# * (ix * iy)                  ≈⟨ *-identityˡ (ix * iy) ⟩
    ix * iy                         ∎
    where
    open ≈-Reasoning setoid
    ix  = inv⁺ x 0<x
    iy  = inv⁺ y 0<y
    ixy = inv⁺ (x * y) (*-pos-< 0<x 0<y)
    xy*ixiy : (x * y) * (ix * iy) ≈ 1#
    xy*ixiy = begin
      (x * y) * (ix * iy)    ≈⟨ ring-solve ⟩
      (x * ix) * (y * iy)    ≈⟨ *-cong (inv⁺-inverseʳ x 0<x) (inv⁺-inverseʳ y 0<y) ⟩
      1# * 1#                ≈⟨ *-identityˡ 1# ⟩
      1#                     ∎

EE-Particle : Set (c ⊔ ℓ₃ ⊔ ℓ₄)
EE-Particle = Σ P4 IsPhysical

EE-Δ² : EE-Particle → EE-Particle → Carrier
EE-Δ² (p , 0<Ep , _) (q , 0<Eq , _) =
  (p ∙₄ q) * inv⁺ (E p * E q) (*-pos-< 0<Ep 0<Eq)

EE-Δ²-cong : ∀ {p₁ p₂ q₁ q₂ : EE-Particle} →
             proj₁ p₁ ≈₄ proj₁ p₂ → proj₁ q₁ ≈₄ proj₁ q₂ →
             EE-Δ² p₁ q₁ ≈ EE-Δ² p₂ q₂
EE-Δ²-cong {p₁ , 0<Ep₁ , _} {p₂ , 0<Ep₂ , _} {q₁ , 0<Eq₁ , _} {q₂ , 0<Eq₂ , _} p≈ q≈ =
  *-cong (∙₄-cong p≈ q≈)
         (inv⁺-cong (*-cong (E≈ p≈) (E≈ q≈)) (*-pos-< 0<Ep₁ 0<Eq₁) (*-pos-< 0<Ep₂ 0<Eq₂))

EE-0≤Δ² : ∀ (p q : EE-Particle) → 0# ≤ EE-Δ² p q
EE-0≤Δ² (p , physP@(0<Ep , _)) (q , physQ@(0<Eq , _)) =
  *-nonNeg (0≤∙₄ physP physQ) (<⇒≤ (0<inv⁺ (E p * E q) (*-pos-< 0<Ep 0<Eq)))

EE-Δ²-sym : ∀ (p q : EE-Particle) → EE-Δ² p q ≈ EE-Δ² q p
EE-Δ²-sym (p , 0<Ep , _) (q , 0<Eq , _) =
  *-cong (∙₄-sym p q)
         (inv⁺-cong (*-comm (E p) (E q)) (*-pos-< 0<Ep 0<Eq) (*-pos-< 0<Eq 0<Ep))

EE-Δ²-collinear : ∀ (p : EE-Particle) → IsMassless (proj₁ p) →
                  {a : Carrier} (0<a : 0# < a) →
                  EE-Δ² p (a ·₄ proj₁ p , IsPhysical-scale 0<a (proj₂ p)) ≈ 0#
EE-Δ²-collinear (p , 0<Ep , _) (_ , m²≈0) {a} 0<a = begin
  (p ∙₄ (a ·₄ p)) * invE   ≈⟨ *-congʳ (∙₄-scaleʳ a p p) ⟩
  (a * m² p) * invE        ≈⟨ *-congʳ (*-congˡ m²≈0) ⟩
  (a * 0#) * invE          ≈⟨ *-congʳ (zeroʳ a) ⟩
  0# * invE                ≈⟨ zeroˡ invE ⟩
  0#                       ∎
  where
  open ≈-Reasoning setoid
  invE = inv⁺ (E p * (a * E p)) (*-pos-< 0<Ep (*-pos-< 0<a 0<Ep))

EE-Δ²-scaleˡ : ∀ {a : Carrier} (0<a : 0# < a) (p q : EE-Particle) →
               EE-Δ² (a ·₄ proj₁ p , IsPhysical-scale 0<a (proj₂ p)) q ≈ EE-Δ² p q
EE-Δ²-scaleˡ {a} 0<a (p , 0<Ep , _) (q , 0<Eq , _) = begin
  ((a ·₄ p) ∙₄ q) * inv⁺ ((a * E p) * E q) 0<aEpEq
    ≈⟨ *-cong (∙₄-scaleˡ a p q) inv-eq ⟩
  (a * (p ∙₄ q)) * (inv⁺ a 0<a * inv⁺ (E p * E q) 0<EpEq)
    ≈⟨ ring-solve ⟩
  (a * inv⁺ a 0<a) * ((p ∙₄ q) * inv⁺ (E p * E q) 0<EpEq)
    ≈⟨ *-congʳ (inv⁺-inverseʳ a 0<a) ⟩
  1# * ((p ∙₄ q) * inv⁺ (E p * E q) 0<EpEq)
    ≈⟨ *-identityˡ _ ⟩
  (p ∙₄ q) * inv⁺ (E p * E q) 0<EpEq
    ∎
  where
  open ≈-Reasoning setoid
  0<EpEq  = *-pos-< 0<Ep 0<Eq
  0<aEpEq = *-pos-< (*-pos-< 0<a 0<Ep) 0<Eq
  inv-eq : inv⁺ ((a * E p) * E q) 0<aEpEq ≈ inv⁺ a 0<a * inv⁺ (E p * E q) 0<EpEq
  inv-eq = trans (inv⁺-cong (*-assoc a (E p) (E q)) 0<aEpEq (*-pos-< 0<a 0<EpEq))
                 (inv⁺-mul 0<a 0<EpEq)

EE-Δ²-cont : ∀ (p q : EE-Particle) {ε : Carrier} → 0# < ε →
             Σ Carrier λ δ →
               (0# < δ) ×
               (∀ (p' q' : EE-Particle) →
                 Near₄ δ (proj₁ p') (proj₁ p) → Near₄ δ (proj₁ q') (proj₁ q) →
                 Near ε (EE-Δ² p' q') (EE-Δ² p q))
EE-Δ²-cont (p , 0<Ep , _) (q , 0<Eq , _) {ε} 0<ε =
  let 0<EpEq = *-pos-< 0<Ep 0<Eq
      (δm   , 0<δm   , fm)   = Near-*-cont (p ∙₄ q) (inv⁺ (E p * E q) 0<EpEq) 0<ε
      (δ₁   , 0<δ₁   , f₁)   = Near₄-∙₄-cont p q 0<δm
      (δinv , 0<δinv , finv) = Near-inv⁺-cont (E p * E q) 0<EpEq 0<δm
      (δ₂   , 0<δ₂   , f₂)   = Near-*-cont (E p) (E q) 0<δinv
      (δ    , 0<δ    , δ<δ₁ , δ<δ₂) = both< 0<δ₁ 0<δ₂
  in δ , 0<δ , λ { (p' , 0<Ep' , _) (q' , 0<Eq' , _) np nq →
    fm (f₁ p' q' (Near₄-mono (<⇒≤ δ<δ₁) np) (Near₄-mono (<⇒≤ δ<δ₁) nq))
       (finv (*-pos-< 0<Ep' 0<Eq')
         (f₂ (Near-mono (<⇒≤ δ<δ₂) (nearE np)) (Near-mono (<⇒≤ δ<δ₂) (nearE nq)))) }

EE-KinematicSpace : KinematicSpace (ℓ₃ ⊔ ℓ₄)
EE-KinematicSpace = record
  { Valid        = IsPhysical
  ; Valid-resp-≈ = IsPhysical-resp-≈
  ; Valid-scale  = IsPhysical-scale
  ; Δ²           = EE-Δ²
  ; Δ²-cong      = λ {p₁} {p₂} {q₁} {q₂} p≈ q≈ → EE-Δ²-cong {p₁} {p₂} {q₁} {q₂} p≈ q≈
  ; 0≤Δ²         = EE-0≤Δ²
  ; Δ²-sym       = EE-Δ²-sym
  ; Δ²-collinear = EE-Δ²-collinear
  ; Δ²-scaleˡ    = EE-Δ²-scaleˡ
  ; Δ²-cont      = EE-Δ²-cont
  }
