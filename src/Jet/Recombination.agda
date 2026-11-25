------------------------------------------------------------------------
-- Recombination Schemes (Salam Sect. 2.4)
--
-- Defines the abstract RecombinationScheme interface (with optional
-- domain guard CanCombine, e.g., HasPosPt (p + q) for hadron colliders)
-- and instantiates the E-scheme (4-vector addition) for e+e- and pp.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)

module Jet.Recombination
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄} (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄) where

open import Level using (Level; _⊔_; suc; 0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open import Physics.FourMomentum OHF
open import Physics.Kinematics OHF
open import Physics.Kinematics.EE OHF
open import Physics.Kinematics.Hadron OHF

module Abstract {pℓ} (KS : KinematicSpace pℓ) where
  open KinematicSpace KS

  record RecombinationScheme (rℓ : Level) : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₃ ⊔ pℓ ⊔ rℓ)) where
    field
      CanCombine        : Particle → Particle → Set rℓ
      CanCombine-resp-≈ : ∀ {p₁ p₂ q₁ q₂} → p₁ ≈ₚ p₂ → q₁ ≈ₚ q₂ →
                          CanCombine p₁ q₁ → CanCombine p₂ q₂
      CanCombine-sym    : ∀ {p q} → CanCombine p q → CanCombine q p

      combine      : (p q : Particle) → CanCombine p q → Particle
      combine-cong : ∀ {p₁ p₂ q₁ q₂} (c₁ : CanCombine p₁ q₁) (c₂ : CanCombine p₂ q₂) →
                     p₁ ≈ₚ p₂ → q₁ ≈ₚ q₂ → combine p₁ q₁ c₁ ≈ₚ combine p₂ q₂ c₂
      combine-comm : ∀ p q (c₁ : CanCombine p q) (c₂ : CanCombine q p) →
                     combine p q c₁ ≈ₚ combine q p c₂
      combine-mom  : ∀ p q (can : CanCombine p q) →
                     mom (combine p q can) ≈₄ (mom p +₄ mom q)
      combine-near : ∀ {ε₁ ε₂ p₁ p₂ q₁ q₂}
                     (c₁ : CanCombine p₁ q₁) (c₂ : CanCombine p₂ q₂) →
                     Nearₚ ε₁ p₁ p₂ → Nearₚ ε₂ q₁ q₂ →
                     Nearₚ (ε₁ + ε₂) (combine p₁ q₁ c₁) (combine p₂ q₂ c₂)
      combine-soft : ∀ {δ p s} (can : CanCombine p s) →
                     Near₄ δ (mom s) 0₄ → Nearₚ δ (combine p s can) p

------------------------------------------------------------------------
-- E-Scheme (4-vector addition) for e+e- (total: CanCombine = ⊤)
------------------------------------------------------------------------

EE-EScheme : Abstract.RecombinationScheme EE-KinematicSpace 0ℓ
EE-EScheme = record
  { CanCombine        = λ _ _ → ⊤
  ; CanCombine-resp-≈ = λ _ _ _ → tt
  ; CanCombine-sym    = λ _ → tt
  ; combine           = λ p q _ → (proj₁ p +₄ proj₁ q) , IsPhysical-+₄ (proj₂ p) (proj₂ q)
  ; combine-cong      = λ _ _ → +₄-cong
  ; combine-comm      = λ p q _ _ → +₄-comm (proj₁ p) (proj₁ q)
  ; combine-mom       = λ p q _ → ≈₄-refl
  ; combine-near      = λ _ _ → Near₄-+₄
  ; combine-soft      = λ _ → Near₄-soft-absorb
  }

------------------------------------------------------------------------
-- E-Scheme (4-vector addition) for Hadron (CanCombine = HasPosPt (p + q))
------------------------------------------------------------------------

module HadronEScheme (EO : ElementaryOps) where
  open WithElementaryOps EO

  Hadron-EScheme : Abstract.RecombinationScheme Hadron-KinematicSpace ℓ₃
  Hadron-EScheme = record
    { CanCombine        = λ p q → HasPosPt (proj₁ p +₄ proj₁ q)
    ; CanCombine-resp-≈ = λ p≈ q≈ → HasPosPt-resp-≈ (+₄-cong p≈ q≈)
    ; CanCombine-sym    = λ {p} {q} → HasPosPt-resp-≈ (+₄-comm (proj₁ p) (proj₁ q))
    ; combine           = λ p q pos →
        (proj₁ p +₄ proj₁ q) , (IsPhysical-+₄ (proj₁ (proj₂ p)) (proj₁ (proj₂ q)) , pos)
    ; combine-cong      = λ _ _ → +₄-cong
    ; combine-comm      = λ p q _ _ → +₄-comm (proj₁ p) (proj₁ q)
    ; combine-mom       = λ p q _ → ≈₄-refl
    ; combine-near      = λ _ _ → Near₄-+₄
    ; combine-soft      = λ _ → Near₄-soft-absorb
    }
