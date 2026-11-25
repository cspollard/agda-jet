------------------------------------------------------------------------
-- Hadron Collider (pp) Cylindrical Kinematic Space
--
-- Instantiates KinematicSpace for hadron colliders over physical
-- particles with strictly positive transverse momentum (IsPhysical ×
-- HasPosPt), parameterized over an abstract ElementaryOps record
-- providing rapidity y and azimuthal separation Δφ.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)

module Physics.Kinematics.Hadron
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄} (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄) where

open import Level using (Level; _⊔_; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open import Physics.FourMomentum OHF
open import Physics.Kinematics OHF

IsHadronPhysical : P4 → Set (ℓ₃ ⊔ ℓ₄)
IsHadronPhysical p = IsPhysical p × HasPosPt p

Hadron-Particle : Set (c ⊔ ℓ₃ ⊔ ℓ₄)
Hadron-Particle = Σ P4 IsHadronPhysical

Hadron-Valid-resp-≈ : ∀ {p q} → p ≈₄ q → IsHadronPhysical p → IsHadronPhysical q
Hadron-Valid-resp-≈ p≈q h = ?

Hadron-Valid-scale : ∀ {a p} → 0# < a → IsHadronPhysical p → IsHadronPhysical (a ·₄ p)
Hadron-Valid-scale 0<a h = ?

------------------------------------------------------------------------
-- Abstract transcendental operations for (y, φ)
------------------------------------------------------------------------

record ElementaryOps : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄)) where
  field
    rap       : Hadron-Particle → Carrier
    rap-cong  : ∀ {p q} → proj₁ p ≈₄ proj₁ q → rap p ≈ rap q
    rap-scale : ∀ {a} (0<a : 0# < a) (p : Hadron-Particle) →
                rap (a ·₄ proj₁ p , Hadron-Valid-scale 0<a (proj₂ p)) ≈ rap p
    rap-cont  : ∀ (p : Hadron-Particle) {ε} → 0# < ε →
                Σ Carrier λ δ →
                  (0# < δ) ×
                  (∀ (p' : Hadron-Particle) → Near₄ δ (proj₁ p') (proj₁ p) →
                    Near ε (rap p') (rap p))

    Δφ       : Hadron-Particle → Hadron-Particle → Carrier
    Δφ-cong  : ∀ {p₁ p₂ q₁ q₂} → proj₁ p₁ ≈₄ proj₁ p₂ → proj₁ q₁ ≈₄ proj₁ q₂ →
               Δφ p₁ q₁ ≈ Δφ p₂ q₂
    Δφ-sym   : ∀ p q → Δφ p q ≈ Δφ q p
    Δφ-refl  : ∀ p → Δφ p p ≈ 0#
    Δφ-scaleˡ : ∀ {a} (0<a : 0# < a) (p q : Hadron-Particle) →
                Δφ (a ·₄ proj₁ p , Hadron-Valid-scale 0<a (proj₂ p)) q ≈ Δφ p q
    Δφ-cont  : ∀ (p q : Hadron-Particle) {ε} → 0# < ε →
               Σ Carrier λ δ →
                 (0# < δ) ×
                 (∀ (p' q' : Hadron-Particle) →
                   Near₄ δ (proj₁ p') (proj₁ p) → Near₄ δ (proj₁ q') (proj₁ q) →
                   Near ε (Δφ p' q') (Δφ p q))

    -- Geometry bound: if ΔR²(p, q) ≤ R² < π² (encoded via a max radius Rmax),
    -- then p and q are not exact back-to-back, so p +₄ q has strictly positive pt².
    Rmax²             : Carrier
    0<Rmax²           : 0# < Rmax²
    ΔR²<Rmax²⇒posPt-+ : ∀ (p q : Hadron-Particle) →
                        (rap p - rap q) * (rap p - rap q) + Δφ p q * Δφ p q < Rmax² →
                        HasPosPt (proj₁ p +₄ proj₁ q)

module WithElementaryOps (EO : ElementaryOps) where
  open ElementaryOps EO

  Hadron-Δ² : Hadron-Particle → Hadron-Particle → Carrier
  Hadron-Δ² p q =
    (rap p - rap q) * (rap p - rap q) + Δφ p q * Δφ p q

  Hadron-Δ²-cong : ∀ {p₁ p₂ q₁ q₂ : Hadron-Particle} →
                   proj₁ p₁ ≈₄ proj₁ p₂ → proj₁ q₁ ≈₄ proj₁ q₂ →
                   Hadron-Δ² p₁ q₁ ≈ Hadron-Δ² p₂ q₂
  Hadron-Δ²-cong p≈ q≈ = ?

  Hadron-0≤Δ² : ∀ (p q : Hadron-Particle) → 0# ≤ Hadron-Δ² p q
  Hadron-0≤Δ² p q = ?

  Hadron-Δ²-sym : ∀ (p q : Hadron-Particle) → Hadron-Δ² p q ≈ Hadron-Δ² q p
  Hadron-Δ²-sym p q = ?

  Hadron-Δ²-collinear : ∀ (p : Hadron-Particle) → IsMassless (proj₁ p) →
                        {a : Carrier} (0<a : 0# < a) →
                        Hadron-Δ² p (a ·₄ proj₁ p , Hadron-Valid-scale 0<a (proj₂ p)) ≈ 0#
  Hadron-Δ²-collinear p _ 0<a = ?

  Hadron-Δ²-scaleˡ : ∀ {a : Carrier} (0<a : 0# < a) (p q : Hadron-Particle) →
                     Hadron-Δ² (a ·₄ proj₁ p , Hadron-Valid-scale 0<a (proj₂ p)) q ≈ Hadron-Δ² p q
  Hadron-Δ²-scaleˡ 0<a p q = ?

  Hadron-Δ²-cont : ∀ (p q : Hadron-Particle) {ε : Carrier} → 0# < ε →
                   Σ Carrier λ δ →
                     (0# < δ) ×
                     (∀ (p' q' : Hadron-Particle) →
                       Near₄ δ (proj₁ p') (proj₁ p) → Near₄ δ (proj₁ q') (proj₁ q) →
                       Near ε (Hadron-Δ² p' q') (Hadron-Δ² p q))
  Hadron-Δ²-cont p q 0<ε = ?

  Hadron-KinematicSpace : KinematicSpace (ℓ₃ ⊔ ℓ₄)
  Hadron-KinematicSpace = record
    { Valid        = IsHadronPhysical
    ; Valid-resp-≈ = Hadron-Valid-resp-≈
    ; Valid-scale  = Hadron-Valid-scale
    ; Δ²           = Hadron-Δ²
    ; Δ²-cong      = Hadron-Δ²-cong
    ; 0≤Δ²         = Hadron-0≤Δ²
    ; Δ²-sym       = Hadron-Δ²-sym
    ; Δ²-collinear = Hadron-Δ²-collinear
    ; Δ²-scaleˡ    = Hadron-Δ²-scaleˡ
    ; Δ²-cont      = Hadron-Δ²-cont
    }
