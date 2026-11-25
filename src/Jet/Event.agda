------------------------------------------------------------------------
-- Events, Jet Sets, Proximity, and Hard-Jet Selection
--
-- Defines events and jet sets as lists of particles modulo setoid
-- permutation, elementwise proximity ListNear, jet-set ε-equivalence
-- JetSetsNear, soft-radiation bounds, and hard-jet filtering.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Physics.Kinematics using (KinematicSpace)

module Jet.Event
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄ pℓ}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (KS  : KinematicSpace OHF pℓ) where

open import Level using (Level; _⊔_; suc)
open import Data.List.Base using (List; []; _∷_; _++_; length; foldr)
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
import Data.List.Relation.Binary.Permutation.Setoid as PermSetoid
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open import Physics.FourMomentum OHF
open KinematicSpace KS

open PermSetoid Particle-setoid public
  using (_↭_; ↭-refl; ↭-sym; ↭-trans; ↭-isEquivalence; prep; swap)

Event : Set (c ⊔ pℓ)
Event = List Particle

JetSet : Set (c ⊔ pℓ)
JetSet = List Particle

------------------------------------------------------------------------
-- Elementwise proximity and jet-set ε-equivalence
------------------------------------------------------------------------

ListNear : Carrier → List Particle → List Particle → Set (c ⊔ pℓ ⊔ ℓ₃)
ListNear ε = Pointwise (Nearₚ ε)

ListNear-refl : ∀ {ε} → 0# < ε → ∀ xs → ListNear ε xs xs
ListNear-refl 0<ε xs = ?

ListNear-sym : ∀ {ε xs ys} → ListNear ε xs ys → ListNear ε ys xs
ListNear-sym ln = ?

ListNear-trans : ∀ {ε₁ ε₂ xs ys zs} →
                 ListNear ε₁ xs ys → ListNear ε₂ ys zs → ListNear (ε₁ + ε₂) xs zs
ListNear-trans l₁ l₂ = ?

ListNear-mono : ∀ {ε₁ ε₂ xs ys} → ε₁ ≤ ε₂ → ListNear ε₁ xs ys → ListNear ε₂ xs ys
ListNear-mono le ln = ?

ListNear-++ : ∀ {ε xs₁ xs₂ ys₁ ys₂} →
              ListNear ε xs₁ ys₁ → ListNear ε xs₂ ys₂ →
              ListNear ε (xs₁ ++ xs₂) (ys₁ ++ ys₂)
ListNear-++ l₁ l₂ = ?

JetSetsNear : Carrier → JetSet → JetSet → Set (c ⊔ pℓ ⊔ ℓ₁ ⊔ ℓ₃)
JetSetsNear ε J₁ J₂ = Σ JetSet λ J₂' → (J₂ ↭ J₂') × ListNear ε J₁ J₂'

JetSetsNear-refl : ∀ {ε} → 0# < ε → ∀ J → JetSetsNear ε J J
JetSetsNear-refl 0<ε J = ?

JetSetsNear-sym : ∀ {ε J₁ J₂} → JetSetsNear ε J₁ J₂ → JetSetsNear ε J₂ J₁
JetSetsNear-sym jn = ?

JetSetsNear-trans : ∀ {ε₁ ε₂ J₁ J₂ J₃} →
                    JetSetsNear ε₁ J₁ J₂ → JetSetsNear ε₂ J₂ J₃ →
                    JetSetsNear (ε₁ + ε₂) J₁ J₃
JetSetsNear-trans j₁ j₂ = ?

JetSetsNear-mono : ∀ {ε₁ ε₂ J₁ J₂} → ε₁ ≤ ε₂ → JetSetsNear ε₁ J₁ J₂ → JetSetsNear ε₂ J₁ J₂
JetSetsNear-mono le jn = ?

JetSetsNear-resp-↭ : ∀ {ε J₁ J₁' J₂ J₂'} →
                     J₁ ↭ J₁' → J₂ ↭ J₂' → JetSetsNear ε J₁ J₂ → JetSetsNear ε J₁' J₂'
JetSetsNear-resp-↭ p₁ p₂ jn = ?

------------------------------------------------------------------------
-- Total energy and soft radiation predicates
------------------------------------------------------------------------

sumEnergy : List Particle → Carrier
sumEnergy = foldr (λ p acc → E (mom p) + acc) 0#

IsSoftList : Carrier → List Particle → Set (c ⊔ pℓ ⊔ ℓ₃)
IsSoftList δ S = (sumEnergy S < δ) × All (λ s → Near₄ δ (mom s) 0₄) S

------------------------------------------------------------------------
-- Hard-jet selection (abstract cut on E or pt²)
------------------------------------------------------------------------

record HardCut : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄ ⊔ pℓ)) where
  field
    scaleVal      : Particle → Carrier
    scaleVal-cong : ∀ {p q} → p ≈ₚ q → scaleVal p ≈ scaleVal q
    scaleVal-cont : ∀ p {ε} → 0# < ε →
                    Σ Carrier λ δ →
                      (0# < δ) ×
                      (∀ q → Nearₚ δ q p → Near ε (scaleVal q) (scaleVal p))
    cut           : Carrier
    0<cut         : 0# < cut

  IsHard : Particle → Set ℓ₄
  IsHard p = cut ≤ scaleVal p

  IsSoft : Particle → Set ℓ₃
  IsSoft p = scaleVal p < cut

  -- Margin γ away from the hard-jet cut
  AwayFromCut : Carrier → Particle → Set ℓ₄
  AwayFromCut γ p = (cut + γ ≤ scaleVal p) ⊎ (scaleVal p + γ ≤ cut)

  -- Relational hard-jet filter: H is the sublist of hard jets in J
  data HardFilter : JetSet → JetSet → Set (c ⊔ pℓ ⊔ ℓ₃ ⊔ ℓ₄) where
    []   : HardFilter [] []
    keep : ∀ {p J H} → IsHard p → HardFilter J H → HardFilter (p ∷ J) (p ∷ H)
    drop : ∀ {p J H} → IsSoft p → HardFilter J H → HardFilter (p ∷ J) H

  HardFilter-unique : ∀ {J H₁ H₂} → HardFilter J H₁ → HardFilter J H₂ → H₁ ↭ H₂
  HardFilter-unique hf₁ hf₂ = ?

  HardFilter-stable :
    ∀ {γ} → 0# < γ → ∀ J → All (AwayFromCut γ) J →
    ∀ {ε} → 0# < ε →
    Σ Carrier λ δ →
      (0# < δ) ×
      (∀ {J' H H'} → JetSetsNear δ J J' → HardFilter J H → HardFilter J' H' →
       JetSetsNear ε H H')
  HardFilter-stable 0<γ J away 0<ε = ?
