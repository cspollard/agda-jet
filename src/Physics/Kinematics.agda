------------------------------------------------------------------------
-- Abstract Kinematic Space
--
-- Decouples angular/geometric separation Δ² from transcendental
-- functions (ln, atan2, cos), parameterizing jet algorithms and
-- IRC-safety proofs over the minimal axioms required on Δ².
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)

module Physics.Kinematics
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄} (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄) where

open import Level using (Level; _⊔_; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.Bundles using (Setoid)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open import Physics.FourMomentum OHF

record KinematicSpace (pℓ : Level) : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃ ⊔ ℓ₄ ⊔ pℓ)) where
  field
    Valid        : P4 → Set pℓ
    Valid-resp-≈ : ∀ {p q} → p ≈₄ q → Valid p → Valid q
    Valid-scale  : ∀ {a p} → 0# < a → Valid p → Valid (a ·₄ p)

  Particle : Set (c ⊔ pℓ)
  Particle = Σ P4 Valid

  mom : Particle → P4
  mom = proj₁

  valid : (p : Particle) → Valid (mom p)
  valid = proj₂

  scale : (a : Carrier) → 0# < a → Particle → Particle
  scale a 0<a p = (a ·₄ mom p) , Valid-scale 0<a (valid p)

  infix 4 _≈ₚ_

  _≈ₚ_ : Rel Particle ℓ₁
  p ≈ₚ q = mom p ≈₄ mom q

  ≈ₚ-isEquivalence : IsEquivalence _≈ₚ_
  ≈ₚ-isEquivalence = record
    { refl  = ≈₄-refl
    ; sym   = ≈₄-sym
    ; trans = ≈₄-trans
    }

  Particle-setoid : Setoid (c ⊔ pℓ) ℓ₁
  Particle-setoid = record
    { Carrier       = Particle
    ; _≈_           = _≈ₚ_
    ; isEquivalence = ≈ₚ-isEquivalence
    }

  Nearₚ : Carrier → Rel Particle ℓ₃
  Nearₚ ε p q = Near₄ ε (mom p) (mom q)

  field
    Δ²           : Particle → Particle → Carrier
    Δ²-cong      : ∀ {p₁ p₂ q₁ q₂} → p₁ ≈ₚ p₂ → q₁ ≈ₚ q₂ → Δ² p₁ q₁ ≈ Δ² p₂ q₂
    0≤Δ²         : ∀ p q → 0# ≤ Δ² p q
    Δ²-sym       : ∀ p q → Δ² p q ≈ Δ² q p
    Δ²-collinear : ∀ (p : Particle) → IsMassless (mom p) → {a : Carrier} (0<a : 0# < a) →
                   Δ² p (scale a 0<a p) ≈ 0#
    Δ²-scaleˡ    : ∀ {a : Carrier} (0<a : 0# < a) (p q : Particle) →
                   Δ² (scale a 0<a p) q ≈ Δ² p q
    Δ²-cont      : ∀ (p q : Particle) {ε : Carrier} → 0# < ε →
                   Σ Carrier λ δ →
                     (0# < δ) ×
                     (∀ (p' q' : Particle) →
                       Nearₚ δ p' p → Nearₚ δ q' q →
                       Near ε (Δ² p' q') (Δ² p q))

  Δ²-scaleʳ : ∀ {a : Carrier} (0<a : 0# < a) (p q : Particle) →
              Δ² p (scale a 0<a q) ≈ Δ² p q
  Δ²-scaleʳ {a} 0<a p q =
    trans (Δ²-sym p (scale a 0<a q))
          (trans (Δ²-scaleˡ 0<a q p) (Δ²-sym q p))
