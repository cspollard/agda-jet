------------------------------------------------------------------------
-- Lattice Minimum Operation over an Ordered Heyting Field
--
-- Constructive reals admit a continuous `min` operation without
-- decidable total order. This module packages `HasMin`, constructs it
-- from any `DecOrderedHeytingField`, and proves algebraic, order, and
-- continuity properties of `min`.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField
  using (OrderedHeytingField; DecOrderedHeytingField)

module Algebra.OrderedHeytingField.Min
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄} (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄) where

open import Level using (_⊔_)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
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
  min-comm x y =
    ≤-antisym (min-glb (min≤ʳ x y) (min≤ˡ x y))
              (min-glb (min≤ʳ y x) (min≤ˡ y x))

  min-idem : ∀ x → min x x ≈ x
  min-idem x = ≤-antisym (min≤ˡ x x) (min-glb ≤-refl ≤-refl)

  min-mono-≤ : ∀ {x₁ x₂ y₁ y₂} → x₁ ≤ x₂ → y₁ ≤ y₂ → min x₁ y₁ ≤ min x₂ y₂
  min-mono-≤ {x₁} {x₂} {y₁} {y₂} x₁≤x₂ y₁≤y₂ =
    min-glb (≤-trans (min≤ˡ x₁ y₁) x₁≤x₂) (≤-trans (min≤ʳ x₁ y₁) y₁≤y₂)

  min-mono-< : ∀ {x₁ x₂ y₁ y₂} → x₁ < x₂ → y₁ < y₂ → min x₁ y₁ < min x₂ y₂
  min-mono-< {x₁} {x₂} {y₁} {y₂} x₁<x₂ y₁<y₂ =
    min-<-glb (≤-<-trans (min≤ˡ x₁ y₁) x₁<x₂) (≤-<-trans (min≤ʳ x₁ y₁) y₁<y₂)

  min-+-distribʳ : ∀ x y z → min x y + z ≈ min (x + z) (y + z)
  min-+-distribʳ x y z =
    ≤-antisym
      (min-glb (+-monoʳ-≤ z (min≤ˡ x y)) (+-monoʳ-≤ z (min≤ʳ x y)))
      (≤-respˡ-≈ eqm (+-monoʳ-≤ z step))
    where
    eqx : (x + z) - z ≈ x
    eqx = ring-solve
    eqy : (y + z) - z ≈ y
    eqy = ring-solve
    eqm : (min (x + z) (y + z) - z) + z ≈ min (x + z) (y + z)
    eqm = ring-solve
    step : min (x + z) (y + z) - z ≤ min x y
    step = min-glb (≤-respʳ-≈ eqx (+-monoʳ-≤ (- z) (min≤ˡ (x + z) (y + z))))
                   (≤-respʳ-≈ eqy (+-monoʳ-≤ (- z) (min≤ʳ (x + z) (y + z))))

  min-pos : ∀ {x y} → 0# < x → 0# < y → 0# < min x y
  min-pos = min-<-glb

  min-nonNeg : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ min x y
  min-nonNeg = min-glb

  private
    min-diff-< : ∀ {ε x a y b} → x - a < ε → y - b < ε → min x y - min a b < ε
    min-diff-< {ε} {x} {a} {y} {b} xa<ε yb<ε =
      solve-< eq-u (x<y⇒0<y-x m<)
      where
      eqx : (a + ε) - x ≈ ε - (x - a)
      eqx = ring-solve
      eqy : (b + ε) - y ≈ ε - (y - b)
      eqy = ring-solve
      x<a+ε : x < a + ε
      x<a+ε = solve-< eqx (x<y⇒0<y-x xa<ε)
      y<b+ε : y < b + ε
      y<b+ε = solve-< eqy (x<y⇒0<y-x yb<ε)
      m< : min x y < min a b + ε
      m< = <-respʳ-≈ (sym (min-+-distribʳ a b ε)) (min-mono-< x<a+ε y<b+ε)
      eq-u : ε - (min x y - min a b) ≈ (min a b + ε) - min x y
      eq-u = ring-solve

  Near-min : ∀ {ε x a y b} → Near ε x a → Near ε y b → Near ε (min x y) (min a b)
  Near-min {ε} {x} {a} {y} {b} nx ny =
    solve-< eq-l (x<y⇒0<y-x (min-diff-< (proj₂ (Near-sym nx)) (proj₂ (Near-sym ny)))) ,
    min-diff-< (proj₂ nx) (proj₂ ny)
    where
    eq-l : (min x y - min a b) - (- ε) ≈ ε - (min a b - min x y)
    eq-l = ring-solve

module FromTri (<-tri : Trichotomous _≈_ _<_) where

  decMin : Carrier → Carrier → Carrier
  decMin x y with <-tri x y
  ... | tri< _ _ _ = x
  ... | tri≈ _ _ _ = x
  ... | tri> _ _ _ = y

  fromTri : HasMin
  fromTri = record
    { min       = decMin
    ; min-cong  = min-cong′
    ; min≤ˡ     = min≤ˡ′
    ; min≤ʳ     = min≤ʳ′
    ; min-glb   = min-glb′
    ; min-<-glb = min-<-glb′
    }
    where
    min-cong′ : ∀ {x₁ x₂ y₁ y₂} → x₁ ≈ x₂ → y₁ ≈ y₂ → decMin x₁ y₁ ≈ decMin x₂ y₂
    min-cong′ {x₁} {x₂} {y₁} {y₂} x≈ y≈ with <-tri x₁ y₁ | <-tri x₂ y₂
    ... | tri< _   _ _   | tri< _   _ _   = x≈
    ... | tri< _   _ _   | tri≈ _   _ _   = x≈
    ... | tri< x<y _ _   | tri> _   _ y<x = ⊥-elim (<-asym (<-resp₂ x≈ y≈ x<y) y<x)
    ... | tri≈ _   _ _   | tri< _   _ _   = x≈
    ... | tri≈ _   _ _   | tri≈ _   _ _   = x≈
    ... | tri≈ _   e _   | tri> _   _ y<x = ⊥-elim (<-irrefl (trans (sym y≈) (trans (sym e) x≈)) y<x)
    ... | tri> _   _ y<x | tri< x<y _ _   = ⊥-elim (<-asym x<y (<-resp₂ y≈ x≈ y<x))
    ... | tri> _   _ y<x | tri≈ _   e _   = ⊥-elim (<-irrefl (sym e) (<-resp₂ y≈ x≈ y<x))
    ... | tri> _   _ _   | tri> _   _ _   = y≈

    min≤ˡ′ : ∀ x y → decMin x y ≤ x
    min≤ˡ′ x y with <-tri x y
    ... | tri< _ _ _   = ≤-refl
    ... | tri≈ _ _ _   = ≤-refl
    ... | tri> _ _ y<x = <⇒≤ y<x

    min≤ʳ′ : ∀ x y → decMin x y ≤ y
    min≤ʳ′ x y with <-tri x y
    ... | tri< x<y _ _ = <⇒≤ x<y
    ... | tri≈ _ x≈y _ = ≤-reflexive x≈y
    ... | tri> _ _ _   = ≤-refl

    min-glb′ : ∀ {z x y} → z ≤ x → z ≤ y → z ≤ decMin x y
    min-glb′ {x = x} {y = y} z≤x z≤y with <-tri x y
    ... | tri< _ _ _ = z≤x
    ... | tri≈ _ _ _ = z≤x
    ... | tri> _ _ _ = z≤y

    min-<-glb′ : ∀ {z x y} → z < x → z < y → z < decMin x y
    min-<-glb′ {x = x} {y = y} z<x z<y with <-tri x y
    ... | tri< _ _ _ = z<x
    ... | tri≈ _ _ _ = z<x
    ... | tri> _ _ _ = z<y
