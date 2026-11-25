------------------------------------------------------------------------
-- Lattice Minimum Operation over an Ordered Heyting Field
--
-- Constructive reals admit a continuous `min` operation without
-- decidable total order. This module packages `HasMin`, constructs it
-- from any `DecOrderedHeytingField`, and states algebraic, order, and
-- continuity properties of `min`.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField
  using (OrderedHeytingField; DecOrderedHeytingField)

module Algebra.OrderedHeytingField.Min
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄} (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄) where

open import Level using (_⊔_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.Definitions using (Trichotomous; tri<; tri≈; tri>)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF

record HasMin : Set (c ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄) where
  field
    min       : Carrier → Carrier → Carrier
    min-cong  : ∀ {x₁ x₂ y₁ y₂} → x₁ ≈ x₂ → y₁ ≈ y₂ → min x₁ y₁ ≈ min x₂ y₂
    min≤ˡ     : ∀ x y → min x y ≤ x
    min≤ʳ     : ∀ x y → min x y ≤ y
    min-glb   : ∀ {z x y} → z ≤ x → z ≤ y → z ≤ min x y
    min-<-glb : ∀ {z x y} → z < x → z < y → z < min x y

  min-comm : ∀ x y → min x y ≈ min y x
  min-comm x y = ?

  min-idem : ∀ x → min x x ≈ x
  min-idem x = ?

  min-mono-≤ : ∀ {x₁ x₂ y₁ y₂} → x₁ ≤ x₂ → y₁ ≤ y₂ → min x₁ y₁ ≤ min x₂ y₂
  min-mono-≤ x₁≤x₂ y₁≤y₂ = ?

  min-mono-< : ∀ {x₁ x₂ y₁ y₂} → x₁ < x₂ → y₁ < y₂ → min x₁ y₁ < min x₂ y₂
  min-mono-< x₁<x₂ y₁<y₂ = ?

  min-+-distribʳ : ∀ x y z → min x y + z ≈ min (x + z) (y + z)
  min-+-distribʳ x y z = ?

  min-pos : ∀ {x y} → 0# < x → 0# < y → 0# < min x y
  min-pos 0<x 0<y = ?

  min-nonNeg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ min x y
  min-nonNeg 0≤x 0≤y = ?

  Near-min : ∀ {ε x a y b} → Near ε x a → Near ε y b → Near ε (min x y) (min a b)
  Near-min nx ny = ?

module FromTri (<-tri : Trichotomous _≈_ _<_) where

  decMin : Carrier → Carrier → Carrier
  decMin x y with <-tri x y
  ... | tri< _ _ _ = x
  ... | tri≈ _ _ _ = x
  ... | tri> _ _ _ = y

  fromTri : HasMin
  fromTri = record
    { min       = decMin
    ; min-cong  = ?
    ; min≤ˡ     = ?
    ; min≤ʳ     = ?
    ; min-glb   = ?
    ; min-<-glb = ?
    }
