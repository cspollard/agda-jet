------------------------------------------------------------------------
-- e+e- kt (Durham) Jet Algorithm (Salam Eq. 4)
--
-- Instantiates DistanceMeasure for e+e- kt with:
--   d_ij = 2 * min(E_i^2, E_j^2) * Δ²(i, j) / Q^2
--   d_iB = y_cut
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Algebra.OrderedHeytingField.Min as MinMod using ()

module Jet.Algorithms.EE.Kt
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄}
  (OHF  : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (M    : MinMod.HasMin OHF) where

open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open MinMod.HasMin M
open import Physics.FourMomentum OHF
open import Physics.Kinematics OHF
open import Physics.Kinematics.EE OHF
open import Jet.Recombination OHF
open import Jet.SequentialRecombination OHF EE-KinematicSpace EE-EScheme

module WithParams
  (Q²    : Carrier) (0<Q²   : 0# < Q²)
  (y-cut : Carrier) (0<ycut : 0# < y-cut) where

  open KinematicSpace EE-KinematicSpace

  ee-dᵢⱼ : Particle → Particle → Carrier
  ee-dᵢⱼ p q =
    (2# * min (E (mom p) * E (mom p)) (E (mom q) * E (mom q))) *
    (EE-Δ² p q * inv⁺ Q² 0<Q²)

  ee-dᵢB : Particle → Carrier
  ee-dᵢB _ = y-cut

  EE-Kt-dᵢⱼ-cong : ∀ {p₁ p₂ q₁ q₂} → p₁ ≈ₚ p₂ → q₁ ≈ₚ q₂ → ee-dᵢⱼ p₁ q₁ ≈ ee-dᵢⱼ p₂ q₂
  EE-Kt-dᵢⱼ-cong p≈ q≈ = ?

  EE-Kt-dᵢⱼ-sym : ∀ p q → ee-dᵢⱼ p q ≈ ee-dᵢⱼ q p
  EE-Kt-dᵢⱼ-sym p q = ?

  EE-Kt-0≤dᵢⱼ : ∀ p q → 0# ≤ ee-dᵢⱼ p q
  EE-Kt-0≤dᵢⱼ p q = ?

  EE-Kt-dᵢⱼ-cont : ∀ p q {ε} → 0# < ε →
                   Σ Carrier λ δ →
                     (0# < δ) ×
                     (∀ p' q' → Nearₚ δ p' p → Nearₚ δ q' q → Near ε (ee-dᵢⱼ p' q') (ee-dᵢⱼ p q))
  EE-Kt-dᵢⱼ-cont p q 0<ε = ?

  EE-Kt-DistanceMeasure : DistanceMeasure
  EE-Kt-DistanceMeasure = record
    { dᵢⱼ         = ee-dᵢⱼ
    ; dᵢⱼ-cong    = EE-Kt-dᵢⱼ-cong
    ; dᵢⱼ-sym     = EE-Kt-dᵢⱼ-sym
    ; 0≤dᵢⱼ       = EE-Kt-0≤dᵢⱼ
    ; dᵢⱼ-cont    = EE-Kt-dᵢⱼ-cont
    ; dᵢB         = ee-dᵢB
    ; dᵢB-cong    = λ _ → refl
    ; 0≤dᵢB       = λ _ → <⇒≤ 0<ycut
    ; dᵢB-cont    = λ _ 0<ε → 1# , 0<1 , λ _ _ → Near-refl 0<ε
    ; merge-valid = λ _ _ _ _ → tt
    }
