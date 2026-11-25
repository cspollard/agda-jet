------------------------------------------------------------------------
-- Properties of Ordered Heyting Fields
--
-- Derived order, arithmetic, inversion, density, and proximity (Near)
-- lemmas proved constructively over any OrderedHeytingField.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)

module Algebra.OrderedHeytingField.Properties
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄} (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄) where

open import Level using (_⊔_)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤)
open import Reflection using (TC; Term; quoteTC)
open import Reflection.TCM.Syntax
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary.Negation.Core using (¬_)
open import Tactic.CommutativeRingSolver using (solve-ring-for)

open OrderedHeytingField OHF
open import Algebra.Apartness.Bundles using (HeytingCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open HeytingCommutativeRing heytingCommutativeRing using (commutativeRing)
open CommutativeRing commutativeRing using (ring)
open import Algebra.Properties.Ring ring
  using (-0#≈0#; -‿distribˡ-*; -‿distribʳ-*; -‿anti-homo-+; -‿involutive)
open import Algebra.Apartness.Properties.HeytingCommutativeRing heytingCommutativeRing
  using (1#0; x-0≈x; invertibleˡ⇒#; #-congʳ; #-congˡ)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

private variable
  x y z u v ε ε₁ ε₂ : Carrier

------------------------------------------------------------------------
-- Basic order and apartness lemmas
------------------------------------------------------------------------

<-resp₂ : x ≈ u → y ≈ v → x < y → u < v
<-resp₂ x≈u y≈v x<y = <-respʳ-≈ y≈v (<-respˡ-≈ x≈u x<y)

≤-resp₂ : x ≈ u → y ≈ v → x ≤ y → u ≤ v
≤-resp₂ x≈u y≈v x≤y = ≤-respʳ-≈ y≈v (≤-respˡ-≈ x≈u x≤y)

<⇒≤ : x < y → x ≤ y
<⇒≤ x<y = ≯⇒≤ (<-asym x<y)

<⇒# : x < y → x # y
<⇒# x<y = <⊎>⇒# (inj₁ x<y)

>⇒# : y < x → x # y
>⇒# y<x = <⊎>⇒# (inj₂ y<x)

<-≤-trans : x < y → y ≤ z → x < z
<-≤-trans {z = z} x<y y≤z with <-cotrans x<y z
... | inj₁ x<z = x<z
... | inj₂ z<y = ⊥-elim (≤⇒≯ y≤z z<y)

≤-<-trans : x ≤ y → y < z → x < z
≤-<-trans {x = x} x≤y y<z with <-cotrans y<z x
... | inj₁ y<x = ⊥-elim (≤⇒≯ x≤y y<x)
... | inj₂ x<z = x<z

------------------------------------------------------------------------
-- Additive monotonicity, cancellation, and negation
------------------------------------------------------------------------

+-monoʳ-< : ∀ z {x y} → x < y → x + z < y + z
+-monoʳ-< z {x} {y} x<y =
  <-resp₂ (+-comm z x) (+-comm z y) (+-monoˡ-< z x<y)

+-mono-< : x < y → u < v → x + u < y + v
+-mono-< {x} {y} {u} {v} x<y u<v =
  <-trans (+-monoʳ-< u x<y) (+-monoˡ-< y u<v)

+-monoˡ-≤ : ∀ z {x y} → x ≤ y → z + x ≤ z + y
+-monoˡ-≤ z {x} {y} x≤y = ≯⇒≤ λ z+y<z+x →
  let y<x = <-resp₂ (cancel z y) (cancel z x) (+-monoˡ-< (- z) z+y<z+x)
  in ≤⇒≯ x≤y y<x
  where
  cancel : ∀ a b → - a + (a + b) ≈ b
  cancel a b = begin
    - a + (a + b) ≈⟨ sym (+-assoc (- a) a b) ⟩
    (- a + a) + b ≈⟨ +-congʳ (-‿inverseˡ a) ⟩
    0# + b        ≈⟨ +-identityˡ b ⟩
    b             ∎
    where open ≈-Reasoning setoid

+-mono-<-≤ : x < y → u ≤ v → x + u < y + v
+-mono-<-≤ {x} {y} {u} {v} x<y u≤v =
  <-≤-trans (+-monoʳ-< u x<y) (+-monoˡ-≤ y u≤v)

+-monoʳ-≤ : ∀ z {x y} → x ≤ y → x + z ≤ y + z
+-monoʳ-≤ z {x} {y} x≤y =
  ≤-resp₂ (+-comm z x) (+-comm z y) (+-monoˡ-≤ z x≤y)

+-mono-≤-< : x ≤ y → u < v → x + u < y + v
+-mono-≤-< {x} {y} {u} {v} x≤y u<v =
  ≤-<-trans (+-monoʳ-≤ u x≤y) (+-monoˡ-< y u<v)

+-mono-≤ : x ≤ y → u ≤ v → x + u ≤ y + v
+-mono-≤ {x} {y} {u} {v} x≤y u≤v =
  ≤-trans (+-monoʳ-≤ u x≤y) (+-monoˡ-≤ y u≤v)

+-cancelˡ-< : ∀ z {x y} → z + x < z + y → x < y
+-cancelˡ-< z {x} {y} z+x<z+y =
  <-resp₂ (cancel z x) (cancel z y) (+-monoˡ-< (- z) z+x<z+y)
  where
  cancel : ∀ a b → - a + (a + b) ≈ b
  cancel a b = begin
    - a + (a + b) ≈⟨ sym (+-assoc (- a) a b) ⟩
    (- a + a) + b ≈⟨ +-congʳ (-‿inverseˡ a) ⟩
    0# + b        ≈⟨ +-identityˡ b ⟩
    b             ∎
    where open ≈-Reasoning setoid

+-cancelʳ-< : ∀ z {x y} → x + z < y + z → x < y
+-cancelʳ-< z {x} {y} x+z<y+z =
  +-cancelˡ-< z (<-resp₂ (+-comm x z) (+-comm y z) x+z<y+z)

x<y⇒0<y-x : x < y → 0# < y - x
x<y⇒0<y-x {x} {y} x<y =
  <-respˡ-≈ (-‿inverseʳ x) (+-monoʳ-< (- x) x<y)

0<y-x⇒x<y : ∀ {x y} → 0# < y - x → x < y
0<y-x⇒x<y {x} {y} 0<y-x =
  <-resp₂ (+-identityˡ x) eq (+-monoʳ-< x 0<y-x)
  where
  open ≈-Reasoning setoid
  eq : (y - x) + x ≈ y
  eq = begin
    (y + - x) + x ≈⟨ +-assoc y (- x) x ⟩
    y + (- x + x) ≈⟨ +-congˡ (-‿inverseˡ x) ⟩
    y + 0#        ≈⟨ +-identityʳ y ⟩
    y             ∎

-‿antimono-< : x < y → - y < - x
-‿antimono-< {x} {y} x<y =
  <-resp₂ eq₁ eq₂ (+-monoˡ-< (- y) (+-monoʳ-< (- x) x<y))
  where
  open ≈-Reasoning setoid
  eq₁ : - y + (x - x) ≈ - y
  eq₁ = begin
    - y + (x - x) ≈⟨ +-congˡ (-‿inverseʳ x) ⟩
    - y + 0#      ≈⟨ +-identityʳ (- y) ⟩
    - y           ∎
  eq₂ : - y + (y - x) ≈ - x
  eq₂ = begin
    - y + (y + - x) ≈⟨ sym (+-assoc (- y) y (- x)) ⟩
    (- y + y) + - x ≈⟨ +-congʳ (-‿inverseˡ y) ⟩
    0# + - x        ≈⟨ +-identityˡ (- x) ⟩
    - x             ∎

-‿antimono-≤ : x ≤ y → - y ≤ - x
-‿antimono-≤ x≤y = ≯⇒≤ λ -x<-y →
  ≤⇒≯ x≤y (<-resp₂ (-‿involutive _) (-‿involutive _) (-‿antimono-< -x<-y))

0<x⇒-x<0 : 0# < x → - x < 0#
0<x⇒-x<0 0<x = <-respʳ-≈ -0#≈0# (-‿antimono-< 0<x)

x<0⇒0<-x : x < 0# → 0# < - x
x<0⇒0<-x x<0 = <-respˡ-≈ -0#≈0# (-‿antimono-< x<0)

------------------------------------------------------------------------
-- Positivity of 1#, 2#, squares, and multiplicative monotonicity
------------------------------------------------------------------------

0<1 : 0# < 1#
0<1 with #⇒<⊎> 1#0
... | inj₂ 0<1 = 0<1
... | inj₁ 1<0 = ⊥-elim (<-asym 1<0 0<1')
  where
  open ≈-Reasoning setoid
  0<-1 : 0# < - 1#
  0<-1 = x<0⇒0<-x 1<0
  -1*-1≈1 : (- 1#) * (- 1#) ≈ 1#
  -1*-1≈1 = begin
    (- 1#) * (- 1#) ≈⟨ sym (-‿distribˡ-* 1# (- 1#)) ⟩
    - (1# * (- 1#)) ≈⟨ -‿cong (*-identityˡ (- 1#)) ⟩
    - (- 1#)        ≈⟨ -‿involutive 1# ⟩
    1#              ∎
  0<1' : 0# < 1#
  0<1' = <-respʳ-≈ -1*-1≈1 (*-pos-< 0<-1 0<-1)

2# : Carrier
2# = 1# + 1#

0<2 : 0# < 2#
0<2 = <-respˡ-≈ (+-identityˡ 0#) (+-mono-< 0<1 0<1)

*-monoˡ-<-pos : 0# < z → x < y → z * x < z * y
*-monoˡ-<-pos {z} {x} {y} 0<z x<y = 0<y-x⇒x<y (<-respʳ-≈ eq (*-pos-< 0<z (x<y⇒0<y-x x<y)))
  where
  open ≈-Reasoning setoid
  eq : z * (y - x) ≈ z * y - z * x
  eq = begin
    z * (y + - x)      ≈⟨ distribˡ z y (- x) ⟩
    z * y + z * (- x)  ≈⟨ +-congˡ (sym (-‿distribʳ-* z x)) ⟩
    z * y + - (z * x)  ∎

*-monoʳ-<-pos : 0# < z → x < y → x * z < y * z
*-monoʳ-<-pos {z} {x} {y} 0<z x<y =
  <-resp₂ (*-comm z x) (*-comm z y) (*-monoˡ-<-pos 0<z x<y)

*-#0-factorˡ : x * y # 0# → x # 0#
*-#0-factorˡ {x} {y} xy#0 with #⇒invertible xy#0
... | (w , w*xy-0≈1 , _) = invertibleˡ⇒# (w * y , proof)
  where
  open ≈-Reasoning setoid
  proof : (w * y) * (x - 0#) ≈ 1#
  proof = begin
    (w * y) * (x - 0#) ≈⟨ *-congˡ (x-0≈x x) ⟩
    (w * y) * x        ≈⟨ *-assoc w y x ⟩
    w * (y * x)        ≈⟨ *-congˡ (*-comm y x) ⟩
    w * (x * y)        ≈⟨ *-congˡ (sym (x-0≈x (x * y))) ⟩
    w * (x * y - 0#)   ≈⟨ w*xy-0≈1 ⟩
    1#                 ∎

*-#0-factorʳ : x * y # 0# → y # 0#
*-#0-factorʳ {x} {y} xy#0 = *-#0-factorˡ (#-congʳ (*-comm x y) xy#0)

*-nonNeg : 0# ≤ x → 0# ≤ y → 0# ≤ x * y
*-nonNeg {x} {y} 0≤x 0≤y = ≯⇒≤ λ xy<0 →
  let xy#0 = <⇒# xy<0
      x#0  = *-#0-factorˡ xy#0
      y#0  = *-#0-factorʳ xy#0
      0<x  = pos-from-# x#0 0≤x
      0<y  = pos-from-# y#0 0≤y
  in <-asym xy<0 (*-pos-< 0<x 0<y)
  where
  pos-from-# : ∀ {a} → a # 0# → 0# ≤ a → 0# < a
  pos-from-# a#0 0≤a with #⇒<⊎> a#0
  ... | inj₁ a<0 = ⊥-elim (≤⇒≯ 0≤a a<0)
  ... | inj₂ 0<a = 0<a

*-monoˡ-≤-nonNeg : 0# ≤ z → x ≤ y → z * x ≤ z * y
*-monoˡ-≤-nonNeg {z} {x} {y} 0≤z x≤y =
  ≤-resp₂ (+-identityˡ (z * x)) eq₂ (+-monoʳ-≤ (z * x) 0≤zy-zx)
  where
  open ≈-Reasoning setoid
  0≤y-x : 0# ≤ y - x
  0≤y-x = ≤-respˡ-≈ (-‿inverseʳ x) (+-monoʳ-≤ (- x) x≤y)
  eq₁ : z * (y - x) ≈ z * y - z * x
  eq₁ = begin
    z * (y + - x)     ≈⟨ distribˡ z y (- x) ⟩
    z * y + z * (- x) ≈⟨ +-congˡ (sym (-‿distribʳ-* z x)) ⟩
    z * y + - (z * x) ∎
  0≤zy-zx : 0# ≤ z * y - z * x
  0≤zy-zx = ≤-respʳ-≈ eq₁ (*-nonNeg 0≤z 0≤y-x)
  eq₂ : (z * y - z * x) + z * x ≈ z * y
  eq₂ = begin
    (z * y + - (z * x)) + z * x ≈⟨ +-assoc (z * y) (- (z * x)) (z * x) ⟩
    z * y + (- (z * x) + z * x) ≈⟨ +-congˡ (-‿inverseˡ (z * x)) ⟩
    z * y + 0#                  ≈⟨ +-identityʳ (z * y) ⟩
    z * y                       ∎

*-monoʳ-≤-nonNeg : 0# ≤ z → x ≤ y → x * z ≤ y * z
*-monoʳ-≤-nonNeg {z} {x} {y} 0≤z x≤y =
  ≤-resp₂ (*-comm z x) (*-comm z y) (*-monoˡ-≤-nonNeg 0≤z x≤y)

x#0⇒0<x² : x # 0# → 0# < x * x
x#0⇒0<x² {x} x#0 with #⇒<⊎> x#0
... | inj₂ 0<x = *-pos-< 0<x 0<x
... | inj₁ x<0 = <-respʳ-≈ eq (*-pos-< (x<0⇒0<-x x<0) (x<0⇒0<-x x<0))
  where
  open ≈-Reasoning setoid
  eq : (- x) * (- x) ≈ x * x
  eq = begin
    (- x) * (- x) ≈⟨ sym (-‿distribˡ-* x (- x)) ⟩
    - (x * (- x)) ≈⟨ -‿cong (sym (-‿distribʳ-* x x)) ⟩
    - (- (x * x)) ≈⟨ -‿involutive (x * x) ⟩
    x * x         ∎

0≤x² : ∀ x → 0# ≤ x * x
0≤x² x = ≯⇒≤ λ x²<0 →
  let x#0 = *-#0-factorˡ (<⇒# x²<0)
  in <-asym x²<0 (x#0⇒0<x² x#0)

------------------------------------------------------------------------
-- Multiplicative inverses and positive division
------------------------------------------------------------------------

inv : (x : Carrier) → x # 0# → Carrier
inv x x#0 = proj₁ (#⇒invertible x#0)

inv-inverseˡ : (x : Carrier) (x#0 : x # 0#) → inv x x#0 * x ≈ 1#
inv-inverseˡ x x#0 = begin
  inv x x#0 * x        ≈⟨ *-congˡ (sym (x-0≈x x)) ⟩
  inv x x#0 * (x - 0#) ≈⟨ proj₁ (proj₂ (#⇒invertible x#0)) ⟩
  1#                   ∎
  where open ≈-Reasoning setoid

inv-inverseʳ : (x : Carrier) (x#0 : x # 0#) → x * inv x x#0 ≈ 1#
inv-inverseʳ x x#0 = trans (*-comm x (inv x x#0)) (inv-inverseˡ x x#0)

inv⁺ : (x : Carrier) → 0# < x → Carrier
inv⁺ x 0<x = inv x (>⇒# 0<x)

inv⁺-inverseˡ : (x : Carrier) (0<x : 0# < x) → inv⁺ x 0<x * x ≈ 1#
inv⁺-inverseˡ x 0<x = inv-inverseˡ x (>⇒# 0<x)

inv⁺-inverseʳ : (x : Carrier) (0<x : 0# < x) → x * inv⁺ x 0<x ≈ 1#
inv⁺-inverseʳ x 0<x = inv-inverseʳ x (>⇒# 0<x)

0<inv⁺ : (x : Carrier) (0<x : 0# < x) → 0# < inv⁺ x 0<x
0<inv⁺ x 0<x with #⇒<⊎> inv#0
  where
  inv#0 : inv⁺ x 0<x # 0#
  inv#0 = *-#0-factorˡ (#-congʳ (sym (inv⁺-inverseˡ x 0<x)) 1#0)
... | inj₂ 0<inv = 0<inv
... | inj₁ inv<0 = ⊥-elim (<-asym 0<1 1<0)
  where
  open ≈-Reasoning setoid
  0<-inv*x : 0# < (- inv⁺ x 0<x) * x
  0<-inv*x = *-pos-< (x<0⇒0<-x inv<0) 0<x
  -inv*x≈-1 : (- inv⁺ x 0<x) * x ≈ - 1#
  -inv*x≈-1 = begin
    (- inv⁺ x 0<x) * x ≈⟨ sym (-‿distribˡ-* (inv⁺ x 0<x) x) ⟩
    - (inv⁺ x 0<x * x) ≈⟨ -‿cong (inv⁺-inverseˡ x 0<x) ⟩
    - 1#               ∎
  1<0 : 1# < 0#
  1<0 = <-resp₂ (-‿involutive 1#) -0#≈0# (-‿antimono-< (<-respʳ-≈ -inv*x≈-1 0<-inv*x))

inv⁺-antimono-< : (0<x : 0# < x) (0<y : 0# < y) → x < y → inv⁺ y 0<y < inv⁺ x 0<x
inv⁺-antimono-< {x} {y} 0<x 0<y x<y =
  <-resp₂ eq₁ eq₂ (*-monoˡ-<-pos (*-pos-< (0<inv⁺ x 0<x) (0<inv⁺ y 0<y)) x<y)
  where
  open ≈-Reasoning setoid
  ix = inv⁺ x 0<x
  iy = inv⁺ y 0<y
  eq₁ : (ix * iy) * x ≈ iy
  eq₁ = begin
    (ix * iy) * x ≈⟨ *-congʳ (*-comm ix iy) ⟩
    (iy * ix) * x ≈⟨ *-assoc iy ix x ⟩
    iy * (ix * x) ≈⟨ *-congˡ (inv⁺-inverseˡ x 0<x) ⟩
    iy * 1#       ≈⟨ *-identityʳ iy ⟩
    iy            ∎
  eq₂ : (ix * iy) * y ≈ ix
  eq₂ = begin
    (ix * iy) * y ≈⟨ *-assoc ix iy y ⟩
    ix * (iy * y) ≈⟨ *-congˡ (inv⁺-inverseˡ y 0<y) ⟩
    ix * 1#       ≈⟨ *-identityʳ ix ⟩
    ix            ∎

------------------------------------------------------------------------
-- Halving and density
------------------------------------------------------------------------

2⁻¹ : Carrier
2⁻¹ = inv⁺ 2# 0<2

0<2⁻¹ : 0# < 2⁻¹
0<2⁻¹ = 0<inv⁺ 2# 0<2

half : Carrier → Carrier
half x = x * 2⁻¹

half+half≈id : ∀ x → half x + half x ≈ x
half+half≈id x = begin
  x * 2⁻¹ + x * 2⁻¹ ≈⟨ sym (distribˡ x 2⁻¹ 2⁻¹) ⟩
  x * (2⁻¹ + 2⁻¹)   ≈⟨ *-congˡ (sym eq) ⟩
  x * (2# * 2⁻¹)    ≈⟨ *-congˡ (inv⁺-inverseʳ 2# 0<2) ⟩
  x * 1#            ≈⟨ *-identityʳ x ⟩
  x                 ∎
  where
  open ≈-Reasoning setoid
  eq : 2# * 2⁻¹ ≈ 2⁻¹ + 2⁻¹
  eq = begin
    (1# + 1#) * 2⁻¹       ≈⟨ distribʳ 2⁻¹ 1# 1# ⟩
    1# * 2⁻¹ + 1# * 2⁻¹   ≈⟨ +-cong (*-identityˡ 2⁻¹) (*-identityˡ 2⁻¹) ⟩
    2⁻¹ + 2⁻¹             ∎

0<half : 0# < ε → 0# < half ε
0<half 0<ε = *-pos-< 0<ε 0<2⁻¹

half<id : 0# < ε → half ε < ε
half<id {ε} 0<ε =
  <-resp₂ (+-identityʳ (half ε)) (half+half≈id ε) (+-monoˡ-< (half ε) (0<half 0<ε))

------------------------------------------------------------------------
-- Constructive proximity predicate (Near)
------------------------------------------------------------------------

Near : Carrier → Rel Carrier ℓ₃
Near ε x y = (- ε < x - y) × (x - y < ε)

Near-refl : 0# < ε → Near ε x x
Near-refl {ε} {x} 0<ε =
  <-respʳ-≈ (sym (-‿inverseʳ x)) (0<x⇒-x<0 0<ε) ,
  <-respˡ-≈ (sym (-‿inverseʳ x)) 0<ε

Near-sym : Near ε x y → Near ε y x
Near-sym {ε} {x} {y} (-ε<x-y , x-y<ε) =
  <-respʳ-≈ eq (-‿antimono-< x-y<ε) ,
  <-resp₂ eq (-‿involutive ε) (-‿antimono-< -ε<x-y)
  where
  open ≈-Reasoning setoid
  eq : - (x - y) ≈ y - x
  eq = begin
    - (x + - y)      ≈⟨ -‿anti-homo-+ x (- y) ⟩
    - (- y) + - x    ≈⟨ +-congʳ (-‿involutive y) ⟩
    y + - x          ∎

Near-trans : Near ε₁ x y → Near ε₂ y z → Near (ε₁ + ε₂) x z
Near-trans {ε₁} {x} {y} {ε₂} {z} (-ε₁<x-y , x-y<ε₁) (-ε₂<y-z , y-z<ε₂) =
  <-resp₂ eq-neg eq-diff (+-mono-< -ε₁<x-y -ε₂<y-z) ,
  <-respˡ-≈ eq-diff (+-mono-< x-y<ε₁ y-z<ε₂)
  where
  open ≈-Reasoning setoid
  eq-neg : - ε₁ + - ε₂ ≈ - (ε₁ + ε₂)
  eq-neg = begin
    - ε₁ + - ε₂   ≈⟨ +-comm (- ε₁) (- ε₂) ⟩
    - ε₂ + - ε₁   ≈⟨ sym (-‿anti-homo-+ ε₁ ε₂) ⟩
    - (ε₁ + ε₂)   ∎
  eq-diff : (x - y) + (y - z) ≈ x - z
  eq-diff = begin
    (x + - y) + (y + - z)   ≈⟨ +-assoc x (- y) (y + - z) ⟩
    x + (- y + (y + - z))   ≈⟨ +-congˡ (sym (+-assoc (- y) y (- z))) ⟩
    x + ((- y + y) + - z)   ≈⟨ +-congˡ (+-congʳ (-‿inverseˡ y)) ⟩
    x + (0# + - z)          ≈⟨ +-congˡ (+-identityˡ (- z)) ⟩
    x + - z                 ∎

Near-mono : ε₁ ≤ ε₂ → Near ε₁ x y → Near ε₂ x y
Near-mono ε₁≤ε₂ (-ε₁<x-y , x-y<ε₁) =
  ≤-<-trans (-‿antimono-≤ ε₁≤ε₂) -ε₁<x-y ,
  <-≤-trans x-y<ε₁ ε₁≤ε₂

Near-resp-≈ : x ≈ u → y ≈ v → Near ε x y → Near ε u v
Near-resp-≈ x≈u y≈v (-ε<x-y , x-y<ε) =
  <-respʳ-≈ (+-cong x≈u (-‿cong y≈v)) -ε<x-y ,
  <-respˡ-≈ (+-cong x≈u (-‿cong y≈v)) x-y<ε

Near-+ : Near ε₁ x u → Near ε₂ y v → Near (ε₁ + ε₂) (x + y) (u + v)
Near-+ {ε₁} {x} {u} {ε₂} {y} {v} (-ε₁<x-u , x-u<ε₁) (-ε₂<y-v , y-v<ε₂) =
  <-resp₂ eq-neg eq-diff (+-mono-< -ε₁<x-u -ε₂<y-v) ,
  <-respˡ-≈ eq-diff (+-mono-< x-u<ε₁ y-v<ε₂)
  where
  open ≈-Reasoning setoid
  eq-neg : - ε₁ + - ε₂ ≈ - (ε₁ + ε₂)
  eq-neg = trans (+-comm (- ε₁) (- ε₂)) (sym (-‿anti-homo-+ ε₁ ε₂))
  eq-diff : (x - u) + (y - v) ≈ (x + y) - (u + v)
  eq-diff = begin
    (x + - u) + (y + - v)   ≈⟨ +-assoc x (- u) (y + - v) ⟩
    x + (- u + (y + - v))   ≈⟨ +-congˡ (sym (+-assoc (- u) y (- v))) ⟩
    x + ((- u + y) + - v)   ≈⟨ +-congˡ (+-congʳ (+-comm (- u) y)) ⟩
    x + ((y + - u) + - v)   ≈⟨ +-congˡ (+-assoc y (- u) (- v)) ⟩
    x + (y + (- u + - v))   ≈⟨ sym (+-assoc x y (- u + - v)) ⟩
    (x + y) + (- u + - v)   ≈⟨ +-congˡ (trans (+-comm (- u) (- v)) (sym (-‿anti-homo-+ u v))) ⟩
    (x + y) + - (u + v)     ∎

------------------------------------------------------------------------
-- Constructive bounds (without abs/min/max) and ε-δ continuity helpers
------------------------------------------------------------------------

-- Strict upper bound on |x| without decidability: |x| < x² + 1
bound : Carrier → Carrier
bound x = x * x + 1#

0<bound : ∀ x → 0# < bound x
0<bound x = <-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-< (0≤x² x) 0<1)

x<bound : ∀ x → x < bound x
x<bound x = 0<y-x⇒x<y (<-respʳ-≈ cancel2 (*-pos-< 0<2⁻¹ 0<2*[b-x]))
  where
  open ≈-Reasoning setoid
  0<rhs : 0# < ((x - 1#) * (x - 1#) + x * x) + 1#
  0<rhs = <-respˡ-≈ (+-identityˡ 0#)
            (+-mono-≤-< (≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤ (0≤x² (x - 1#)) (0≤x² x))) 0<1)
  -1*x≈-x : (- 1#) * x ≈ - x
  -1*x≈-x = trans (sym (-‿distribˡ-* 1# x)) (-‿cong (*-identityˡ x))
  x*-1≈-x : x * (- 1#) ≈ - x
  x*-1≈-x = trans (sym (-‿distribʳ-* x 1#)) (-‿cong (*-identityʳ x))
  -1*-1≈1 : (- 1#) * (- 1#) ≈ 1#
  -1*-1≈1 = trans (sym (-‿distribˡ-* 1# (- 1#))) (trans (-‿cong (*-identityˡ (- 1#))) (-‿involutive 1#))
  eq : ((x - 1#) * (x - 1#) + x * x) + 1# ≈ 2# * (bound x - x)
  eq = begin
    ((x - 1#) * (x - 1#) + x * x) + 1#
      ≈⟨ +-congʳ (+-congʳ (distribˡ (x - 1#) x (- 1#))) ⟩
    (((x - 1#) * x + (x - 1#) * (- 1#)) + x * x) + 1#
      ≈⟨ +-congʳ (+-congʳ (+-cong (distribʳ x x (- 1#)) (distribʳ (- 1#) x (- 1#)))) ⟩
    (((x * x + (- 1#) * x) + (x * (- 1#) + (- 1#) * (- 1#))) + x * x) + 1#
      ≈⟨ +-congʳ (+-congʳ (+-cong (+-congˡ -1*x≈-x) (+-cong x*-1≈-x -1*-1≈1))) ⟩
    (((x * x + - x) + (- x + 1#)) + x * x) + 1#
      ≈⟨ +-congʳ (+-assoc (x * x + - x) (- x + 1#) (x * x)) ⟩
    ((x * x + - x) + ((- x + 1#) + x * x)) + 1#
      ≈⟨ +-assoc (x * x + - x) ((- x + 1#) + x * x) 1# ⟩
    (x * x + - x) + (((- x + 1#) + x * x) + 1#)
      ≈⟨ +-congˡ (+-congʳ (+-comm (- x + 1#) (x * x))) ⟩
    (x * x + - x) + ((x * x + (- x + 1#)) + 1#)
      ≈⟨ +-congˡ (+-congʳ (sym (+-assoc (x * x) (- x) 1#))) ⟩
    (x * x + - x) + (((x * x + - x) + 1#) + 1#)
      ≈⟨ +-congˡ (+-congʳ (+-comm (x * x + - x) 1#)) ⟩
    (x * x + - x) + ((1# + (x * x + - x)) + 1#)
      ≈⟨ +-congˡ (+-assoc 1# (x * x + - x) 1#) ⟩
    (x * x + - x) + (1# + ((x * x + - x) + 1#))
      ≈⟨ sym (+-assoc (x * x + - x) 1# ((x * x + - x) + 1#)) ⟩
    ((x * x + - x) + 1#) + ((x * x + - x) + 1#)
      ≈⟨ +-cong swap-mid swap-mid ⟩
    (bound x - x) + (bound x - x)
      ≈⟨ +-cong (sym (*-identityˡ (bound x - x))) (sym (*-identityˡ (bound x - x))) ⟩
    1# * (bound x - x) + 1# * (bound x - x)
      ≈⟨ sym (distribʳ (bound x - x) 1# 1#) ⟩
    2# * (bound x - x)
      ∎
    where
    swap-mid : (x * x + - x) + 1# ≈ bound x - x
    swap-mid = begin
      (x * x + - x) + 1# ≈⟨ +-assoc (x * x) (- x) 1# ⟩
      x * x + (- x + 1#) ≈⟨ +-congˡ (+-comm (- x) 1#) ⟩
      x * x + (1# + - x) ≈⟨ sym (+-assoc (x * x) 1# (- x)) ⟩
      (x * x + 1#) + - x ∎
  0<2*[b-x] : 0# < 2# * (bound x - x)
  0<2*[b-x] = <-respʳ-≈ eq 0<rhs
  cancel2 : 2⁻¹ * (2# * (bound x - x)) ≈ bound x - x
  cancel2 = begin
    2⁻¹ * (2# * (bound x - x)) ≈⟨ sym (*-assoc 2⁻¹ 2# (bound x - x)) ⟩
    (2⁻¹ * 2#) * (bound x - x) ≈⟨ *-congʳ (inv⁺-inverseˡ 2# 0<2) ⟩
    1# * (bound x - x)         ≈⟨ *-identityˡ (bound x - x) ⟩
    bound x - x                ∎

-bound<x : ∀ x → - bound x < x
-bound<x x = <-resp₂ (-‿cong bound-neg) (-‿involutive x) (-‿antimono-< (x<bound (- x)))
  where
  open ≈-Reasoning setoid
  bound-neg : bound (- x) ≈ bound x
  bound-neg = +-congʳ (begin
    (- x) * (- x) ≈⟨ sym (-‿distribˡ-* x (- x)) ⟩
    - (x * (- x)) ≈⟨ -‿cong (sym (-‿distribʳ-* x x)) ⟩
    - (- (x * x)) ≈⟨ -‿involutive (x * x) ⟩
    x * x         ∎)

-- Strictly positive lower bound of two positive elements without min:
-- both< d₁ d₂ = (d₁⁻¹ + d₂⁻¹)⁻¹
both< : ∀ {d₁ d₂} → 0# < d₁ → 0# < d₂ →
        Σ Carrier λ d → (0# < d) × (d < d₁) × (d < d₂)
both< {d₁} {d₂} 0<d₁ 0<d₂ = d , 0<d , d<d₁ , d<d₂
  where
  inv1 = inv⁺ d₁ 0<d₁
  inv2 = inv⁺ d₂ 0<d₂
  0<inv1 = 0<inv⁺ d₁ 0<d₁
  0<inv2 = 0<inv⁺ d₂ 0<d₂
  s = inv1 + inv2
  0<s : 0# < s
  0<s = <-respˡ-≈ (+-identityˡ 0#) (+-mono-< 0<inv1 0<inv2)
  d = inv⁺ s 0<s
  0<d = 0<inv⁺ s 0<s
  inv1<s : inv1 < s
  inv1<s = <-respˡ-≈ (+-identityʳ inv1) (+-monoˡ-< inv1 0<inv2)
  inv2<s : inv2 < s
  inv2<s = <-respˡ-≈ (+-identityˡ inv2) (+-monoʳ-< inv2 0<inv1)
  inv⁺-inv : ∀ {a} (0<a : 0# < a) → inv⁺ (inv⁺ a 0<a) (0<inv⁺ a 0<a) ≈ a
  inv⁺-inv {a} 0<a = begin
    inv⁺ (inv⁺ a 0<a) (0<inv⁺ a 0<a)
      ≈⟨ sym (*-identityʳ _) ⟩
    inv⁺ (inv⁺ a 0<a) (0<inv⁺ a 0<a) * 1#
      ≈⟨ *-congˡ (sym (inv⁺-inverseˡ a 0<a)) ⟩
    inv⁺ (inv⁺ a 0<a) (0<inv⁺ a 0<a) * (inv⁺ a 0<a * a)
      ≈⟨ sym (*-assoc _ (inv⁺ a 0<a) a) ⟩
    (inv⁺ (inv⁺ a 0<a) (0<inv⁺ a 0<a) * inv⁺ a 0<a) * a
      ≈⟨ *-congʳ (inv⁺-inverseˡ (inv⁺ a 0<a) (0<inv⁺ a 0<a)) ⟩
    1# * a
      ≈⟨ *-identityˡ a ⟩
    a
      ∎
    where open ≈-Reasoning setoid
  d<d₁ : d < d₁
  d<d₁ = <-respʳ-≈ (inv⁺-inv 0<d₁) (inv⁺-antimono-< 0<inv1 0<s inv1<s)
  d<d₂ : d < d₂
  d<d₂ = <-respʳ-≈ (inv⁺-inv 0<d₂) (inv⁺-antimono-< 0<inv2 0<s inv2<s)

------------------------------------------------------------------------
-- Ring-identity macro and order/proximity bridges
------------------------------------------------------------------------

private
  ring-solve-macro : Term → TC ⊤
  ring-solve-macro hole = do
    `CR ← quoteTC commutativeRing
    solve-ring-for `CR hole

macro
  ring-solve : Term → TC ⊤
  ring-solve = ring-solve-macro

solve-< : ∀ {a b r : Carrier} → b - a ≈ r → 0# < r → a < b
solve-< eq 0<r = 0<y-x⇒x<y (<-respʳ-≈ (sym eq) 0<r)

solve-≤ : ∀ {a b r : Carrier} → b - a ≈ r → 0# ≤ r → a ≤ b
solve-≤ {a} {b} eq 0≤r =
  ≤-resp₂ (+-identityˡ a) eq2 (+-monoʳ-≤ a (≤-respʳ-≈ (sym eq) 0≤r))
  where
  eq2 : (b - a) + a ≈ b
  eq2 = ring-solve

solve-Near : ∀ {ε x y r : Carrier} →
             x - y ≈ r → (- ε < r) × (r < ε) → Near ε x y
solve-Near eq (l , u) = <-respʳ-≈ (sym eq) l , <-respˡ-≈ (sym eq) u
