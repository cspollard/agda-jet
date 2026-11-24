------------------------------------------------------------------------
-- Ordered Heyting Fields
--
-- Constructive ordered fields built atop agda-stdlib's HeytingField,
-- plus a decidably/totally ordered extension for executable algorithms.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

module Algebra.OrderedHeytingField where

open import Level using (Level; _⊔_; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions
  using (Cotransitive; Total; Trichotomous; Decidable; tri<; tri≈; tri>)
open import Relation.Binary.Structures
  using (IsPartialOrder; IsStrictPartialOrder; IsTotalOrder; IsDecTotalOrder
        ; IsStrictTotalOrder)
open import Relation.Binary.Bundles
  using (Poset; StrictPartialOrder; TotalOrder; DecTotalOrder; StrictTotalOrder)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Algebra.Core using (Op₁; Op₂)
open import Algebra.Apartness.Bundles using (HeytingField)

------------------------------------------------------------------------
-- Structure: IsOrderedHeytingField
------------------------------------------------------------------------

record IsOrderedHeytingField
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄ : Level}
  (HF : HeytingField c ℓ₁ ℓ₂)
  (_<_ : Rel (HeytingField.Carrier HF) ℓ₃)
  (_≤_ : Rel (HeytingField.Carrier HF) ℓ₄)
  : Set (c ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃ ⊔ ℓ₄) where

  open HeytingField HF

  field
    isStrictPartialOrder : IsStrictPartialOrder _≈_ _<_
    isPartialOrder       : IsPartialOrder _≈_ _≤_
    <-cotrans            : Cotransitive _<_
    #⇒<⊎>                : ∀ {x y} → x # y → (x < y) ⊎ (y < x)
    <⊎>⇒#                : ∀ {x y} → (x < y) ⊎ (y < x) → x # y
    ≤⇒≯                  : ∀ {x y} → x ≤ y → ¬ (y < x)
    ≯⇒≤                  : ∀ {x y} → ¬ (y < x) → x ≤ y
    +-monoˡ-<            : ∀ z {x y} → x < y → (z + x) < (z + y)
    *-pos-<              : ∀ {x y} → 0# < x → 0# < y → 0# < (x * y)

  open IsStrictPartialOrder isStrictPartialOrder public
    using (<-resp-≈; <-respˡ-≈; <-respʳ-≈)
    renaming
      ( irrefl to <-irrefl
      ; trans  to <-trans
      ; asym   to <-asym
      )

  open IsPartialOrder isPartialOrder public
    using (≤-resp-≈; ≤-respˡ-≈; ≤-respʳ-≈)
    renaming
      ( refl      to ≤-refl
      ; reflexive to ≤-reflexive
      ; trans     to ≤-trans
      ; antisym   to ≤-antisym
      )

------------------------------------------------------------------------
-- Bundle: OrderedHeytingField
------------------------------------------------------------------------

record OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃ ⊔ ℓ₄)) where
  infix 4 _<_ _≤_ _>_ _≥_

  field
    heytingField          : HeytingField c ℓ₁ ℓ₂
    _<_                   : Rel (HeytingField.Carrier heytingField) ℓ₃
    _≤_                   : Rel (HeytingField.Carrier heytingField) ℓ₄
    isOrderedHeytingField : IsOrderedHeytingField heytingField _<_ _≤_

  open HeytingField heytingField public
  open IsOrderedHeytingField isOrderedHeytingField public

  _>_ : Rel Carrier ℓ₃
  x > y = y < x

  _≥_ : Rel Carrier ℓ₄
  x ≥ y = y ≤ x

  poset : Poset c ℓ₁ ℓ₄
  poset = record { isPartialOrder = isPartialOrder }

  strictPartialOrder : StrictPartialOrder c ℓ₁ ℓ₃
  strictPartialOrder = record { isStrictPartialOrder = isStrictPartialOrder }

------------------------------------------------------------------------
-- Bundle: DecOrderedHeytingField (with trichotomy / total order)
------------------------------------------------------------------------

record DecOrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃ ⊔ ℓ₄)) where
  field
    orderedHeytingField : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄

  open OrderedHeytingField orderedHeytingField public

  field
    <-tri : Trichotomous _≈_ _<_

  isStrictTotalOrder : IsStrictTotalOrder _≈_ _<_
  isStrictTotalOrder = record
    { isStrictPartialOrder = isStrictPartialOrder
    ; compare              = <-tri
    }

  strictTotalOrder : StrictTotalOrder c ℓ₁ ℓ₃
  strictTotalOrder = record { isStrictTotalOrder = isStrictTotalOrder }

  open StrictTotalOrder strictTotalOrder public
    using (_≟_; _<?_; compare)

  ≤-total : Total _≤_
  ≤-total x y with <-tri x y
  ... | tri< x<y _ _ = inj₁ (≯⇒≤ (<-asym x<y))
  ... | tri≈ _ x≈y _ = inj₁ (≤-reflexive x≈y)
  ... | tri> _ _ y<x = inj₂ (≯⇒≤ (<-asym y<x))

  _≤?_ : Decidable _≤_
  x ≤? y with <-tri x y
  ... | tri< x<y _ _ = yes (≯⇒≤ (<-asym x<y))
  ... | tri≈ _ x≈y _ = yes (≤-reflexive x≈y)
  ... | tri> _ _ y<x = no (λ x≤y → ≤⇒≯ x≤y y<x)

  isTotalOrder : IsTotalOrder _≈_ _≤_
  isTotalOrder = record
    { isPartialOrder = isPartialOrder
    ; total          = ≤-total
    }

  totalOrder : TotalOrder c ℓ₁ ℓ₄
  totalOrder = record { isTotalOrder = isTotalOrder }

  isDecTotalOrder : IsDecTotalOrder _≈_ _≤_
  isDecTotalOrder = record
    { isTotalOrder = isTotalOrder
    ; _≟_          = _≟_
    ; _≤?_         = _≤?_
    }

  decTotalOrder : DecTotalOrder c ℓ₁ ℓ₄
  decTotalOrder = record { isDecTotalOrder = isDecTotalOrder }
