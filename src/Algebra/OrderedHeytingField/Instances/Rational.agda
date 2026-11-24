------------------------------------------------------------------------
-- Concrete instance: ℚ as a DecOrderedHeytingField
--
-- Instantiates OrderedHeytingField and DecOrderedHeytingField over the
-- rational numbers using agda-stdlib's Data.Rational.Properties.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

module Algebra.OrderedHeytingField.Instances.Rational where

open import Level using (0ℓ)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_; _≤_; _+_; _*_; positive)
import Data.Rational.Properties as ℚP
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Algebra.OrderedHeytingField
  using (IsOrderedHeytingField; OrderedHeytingField; DecOrderedHeytingField)

private
  <-cotrans : ∀ {x y} → x < y → ∀ z → (x < z) ⊎ (z < y)
  <-cotrans {x} {y} x<y z with ℚP.<-cmp x z
  ... | tri< x<z _ _  = inj₁ x<z
  ... | tri≈ _ refl _ = inj₂ x<y
  ... | tri> _ _ z<x  = inj₂ (ℚP.<-trans z<x x<y)

  #⇒<⊎> : ∀ {x y} → x ≢ y → (x < y) ⊎ (y < x)
  #⇒<⊎> {x} {y} x≢y with ℚP.<-cmp x y
  ... | tri< x<y _ _ = inj₁ x<y
  ... | tri≈ _ x≡y _ = ⊥-elim (x≢y x≡y)
  ... | tri> _ _ y<x = inj₂ y<x

  <⊎>⇒# : ∀ {x y} → (x < y) ⊎ (y < x) → x ≢ y
  <⊎>⇒# (inj₁ x<y) x≡y = ℚP.<-irrefl x≡y x<y
  <⊎>⇒# (inj₂ y<x) x≡y = ℚP.<-irrefl (sym x≡y) y<x

  ≤⇒≯ : ∀ {x y} → x ≤ y → ¬ (y < x)
  ≤⇒≯ x≤y y<x = ℚP.<-irrefl refl (ℚP.<-≤-trans y<x x≤y)

  ≯⇒≤ : ∀ {x y} → ¬ (y < x) → x ≤ y
  ≯⇒≤ {x} {y} y≮x with ℚP.<-cmp x y
  ... | tri< x<y _ _ = ℚP.<⇒≤ x<y
  ... | tri≈ _ x≡y _ = ℚP.≤-reflexive x≡y
  ... | tri> _ _ y<x = ⊥-elim (y≮x y<x)

  *-pos-< : ∀ {x y} → 0ℚ < x → 0ℚ < y → 0ℚ < (x * y)
  *-pos-< {x} {y} 0<x 0<y =
    subst (_< x * y) (ℚP.*-zeroʳ x) (ℚP.*-monoʳ-<-pos x {{positive 0<x}} 0<y)

isOrderedHeytingField : IsOrderedHeytingField ℚP.heytingField _<_ _≤_
isOrderedHeytingField = record
  { isStrictPartialOrder = ℚP.<-isStrictPartialOrder
  ; isPartialOrder       = ℚP.≤-isPartialOrder
  ; <-cotrans            = <-cotrans
  ; #⇒<⊎>                = #⇒<⊎>
  ; <⊎>⇒#                = <⊎>⇒#
  ; ≤⇒≯                  = ≤⇒≯
  ; ≯⇒≤                  = ≯⇒≤
  ; +-monoˡ-<            = ℚP.+-monoʳ-<
  ; *-pos-<              = *-pos-<
  }

ℚ-orderedHeytingField : OrderedHeytingField 0ℓ 0ℓ 0ℓ 0ℓ 0ℓ
ℚ-orderedHeytingField = record
  { heytingField          = ℚP.heytingField
  ; _<_                   = _<_
  ; _≤_                   = _≤_
  ; isOrderedHeytingField = isOrderedHeytingField
  }

ℚ-decOrderedHeytingField : DecOrderedHeytingField 0ℓ 0ℓ 0ℓ 0ℓ 0ℓ
ℚ-decOrderedHeytingField = record
  { orderedHeytingField = ℚ-orderedHeytingField
  ; <-tri               = ℚP.<-cmp
  }
