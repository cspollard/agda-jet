------------------------------------------------------------------------
-- Hadron Collider Generalized kt Family (Salam Eq. 10)
--
-- Instantiates DistanceMeasure for inclusive longitudinally invariant
-- generalized kt across all three standard exponents:
--   p = +1 (kt), p = 0 (Cambridge/Aachen), p = -1 (anti-kt):
--     d_ij = min(pt_i^{2p}, pt_j^{2p}) * ΔR_ij^2 / R^2
--     d_iB = pt_i^{2p}
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Algebra.OrderedHeytingField.Min as MinMod using ()
open import Physics.Kinematics.Hadron as HadMod using ()

module Jet.Algorithms.Hadron.GenKt
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (M   : MinMod.HasMin OHF)
  (EO  : HadMod.ElementaryOps OHF) where

open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open MinMod.HasMin M
open import Physics.FourMomentum OHF
open import Physics.Kinematics OHF
open HadMod OHF
open WithElementaryOps EO
open import Jet.Recombination OHF
open HadronEScheme EO
open import Jet.SequentialRecombination OHF Hadron-KinematicSpace Hadron-EScheme

data Exp : Set where
  kt      : Exp   -- p = +1
  ca      : Exp   -- p =  0
  anti-kt : Exp   -- p = -1

module WithParams
  (R      : Carrier)
  (0<R    : 0# < R)
  (R²<max : R * R < ElementaryOps.Rmax² EO) where

  open KinematicSpace Hadron-KinematicSpace

  R² : Carrier
  R² = R * R

  0<R² : 0# < R²
  0<R² = *-pos-< 0<R 0<R

  ptPow : Exp → Particle → Carrier
  ptPow kt      p = pt² (mom p)
  ptPow ca      p = 1#
  ptPow anti-kt p = inv⁺ (pt² (mom p)) (proj₂ (valid p))

  ptPow-cong : ∀ exp {p q} → p ≈ₚ q → ptPow exp p ≈ ptPow exp q
  ptPow-cong exp p≈q = ?

  0<ptPow : ∀ exp p → 0# < ptPow exp p
  0<ptPow exp p = ?

  ptPow-cont : ∀ exp p {ε} → 0# < ε →
               Σ Carrier λ δ →
                 (0# < δ) ×
                 (∀ p' → Nearₚ δ p' p → Near ε (ptPow exp p') (ptPow exp p))
  ptPow-cont exp p 0<ε = ?

  genKt-dᵢⱼ : Exp → Particle → Particle → Carrier
  genKt-dᵢⱼ exp p q =
    min (ptPow exp p) (ptPow exp q) * (Hadron-Δ² p q * inv⁺ R² 0<R²)

  genKt-dᵢB : Exp → Particle → Carrier
  genKt-dᵢB = ptPow

  GenKt-dᵢⱼ-cong : ∀ exp {p₁ p₂ q₁ q₂} → p₁ ≈ₚ p₂ → q₁ ≈ₚ q₂ →
                   genKt-dᵢⱼ exp p₁ q₁ ≈ genKt-dᵢⱼ exp p₂ q₂
  GenKt-dᵢⱼ-cong exp p≈ q≈ = ?

  GenKt-dᵢⱼ-sym : ∀ exp p q → genKt-dᵢⱼ exp p q ≈ genKt-dᵢⱼ exp q p
  GenKt-dᵢⱼ-sym exp p q = ?

  GenKt-0≤dᵢⱼ : ∀ exp p q → 0# ≤ genKt-dᵢⱼ exp p q
  GenKt-0≤dᵢⱼ exp p q = ?

  GenKt-dᵢⱼ-cont : ∀ exp p q {ε} → 0# < ε →
                   Σ Carrier λ δ →
                     (0# < δ) ×
                     (∀ p' q' → Nearₚ δ p' p → Nearₚ δ q' q →
                       Near ε (genKt-dᵢⱼ exp p' q') (genKt-dᵢⱼ exp p q))
  GenKt-dᵢⱼ-cont exp p q 0<ε = ?

  GenKt-merge-valid : ∀ exp p q →
                      genKt-dᵢⱼ exp p q ≤ genKt-dᵢB exp p →
                      genKt-dᵢⱼ exp p q ≤ genKt-dᵢB exp q →
                      HasPosPt (mom p +₄ mom q)
  GenKt-merge-valid exp p q d≤p d≤q = ?

  GenKt-DistanceMeasure : Exp → DistanceMeasure
  GenKt-DistanceMeasure exp = record
    { dᵢⱼ         = genKt-dᵢⱼ exp
    ; dᵢⱼ-cong    = GenKt-dᵢⱼ-cong exp
    ; dᵢⱼ-sym     = GenKt-dᵢⱼ-sym exp
    ; 0≤dᵢⱼ       = GenKt-0≤dᵢⱼ exp
    ; dᵢⱼ-cont    = GenKt-dᵢⱼ-cont exp
    ; dᵢB         = genKt-dᵢB exp
    ; dᵢB-cong    = ptPow-cong exp
    ; 0≤dᵢB       = λ p → <⇒≤ (0<ptPow exp p)
    ; dᵢB-cont    = ptPow-cont exp
    ; merge-valid = GenKt-merge-valid exp
    }
