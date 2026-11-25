------------------------------------------------------------------------
-- e+e- Kinematic Space (Purely Algebraic)
--
-- Instantiates KinematicSpace over IsPhysical 4-momenta with angular
-- separation Δ²(p, q) = (p ∙₄ q) / (E p * E q), which equals
-- 1 - cos θ for massless particles and requires zero transcendental
-- axioms.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)

module Physics.Kinematics.EE
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄} (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open import Physics.FourMomentum OHF
open import Physics.Kinematics OHF

EE-Particle : Set (c ⊔ ℓ₃ ⊔ ℓ₄)
EE-Particle = Σ P4 IsPhysical

EE-Δ² : EE-Particle → EE-Particle → Carrier
EE-Δ² (p , 0<Ep , _) (q , 0<Eq , _) =
  (p ∙₄ q) * inv⁺ (E p * E q) (*-pos-< 0<Ep 0<Eq)

EE-Δ²-cong : ∀ {p₁ p₂ q₁ q₂ : EE-Particle} →
             proj₁ p₁ ≈₄ proj₁ p₂ → proj₁ q₁ ≈₄ proj₁ q₂ →
             EE-Δ² p₁ q₁ ≈ EE-Δ² p₂ q₂
EE-Δ²-cong p≈ q≈ = ?

EE-0≤Δ² : ∀ (p q : EE-Particle) → 0# ≤ EE-Δ² p q
EE-0≤Δ² p q = ?

EE-Δ²-sym : ∀ (p q : EE-Particle) → EE-Δ² p q ≈ EE-Δ² q p
EE-Δ²-sym p q = ?

EE-Δ²-collinear : ∀ (p : EE-Particle) → IsMassless (proj₁ p) →
                  {a : Carrier} (0<a : 0# < a) →
                  EE-Δ² p (a ·₄ proj₁ p , IsPhysical-scale 0<a (proj₂ p)) ≈ 0#
EE-Δ²-collinear p massless 0<a = ?

EE-Δ²-scaleˡ : ∀ {a : Carrier} (0<a : 0# < a) (p q : EE-Particle) →
               EE-Δ² (a ·₄ proj₁ p , IsPhysical-scale 0<a (proj₂ p)) q ≈ EE-Δ² p q
EE-Δ²-scaleˡ 0<a p q = ?

EE-Δ²-cont : ∀ (p q : EE-Particle) {ε : Carrier} → 0# < ε →
             Σ Carrier λ δ →
               (0# < δ) ×
               (∀ (p' q' : EE-Particle) →
                 Near₄ δ (proj₁ p') (proj₁ p) → Near₄ δ (proj₁ q') (proj₁ q) →
                 Near ε (EE-Δ² p' q') (EE-Δ² p q))
EE-Δ²-cont p q 0<ε = ?

EE-KinematicSpace : KinematicSpace (ℓ₃ ⊔ ℓ₄)
EE-KinematicSpace = record
  { Valid        = IsPhysical
  ; Valid-resp-≈ = IsPhysical-resp-≈
  ; Valid-scale  = IsPhysical-scale
  ; Δ²           = EE-Δ²
  ; Δ²-cong      = EE-Δ²-cong
  ; 0≤Δ²         = EE-0≤Δ²
  ; Δ²-sym       = EE-Δ²-sym
  ; Δ²-collinear = EE-Δ²-collinear
  ; Δ²-scaleˡ    = EE-Δ²-scaleˡ
  ; Δ²-cont      = EE-Δ²-cont
  }
