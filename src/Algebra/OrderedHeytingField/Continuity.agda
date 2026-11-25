------------------------------------------------------------------------
-- Constructive ε-δ Continuity over an Ordered Heyting Field
--
-- Proves local continuity of multiplication, squaring, and positive
-- inversion with respect to Near, using RingSolver for ring identities.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)

module Algebra.OrderedHeytingField.Continuity
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄} (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄) where

open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open OrderedHeytingField OHF
open import Algebra.Apartness.Bundles using (HeytingCommutativeRing)
open HeytingCommutativeRing heytingCommutativeRing using (commutativeRing)
open import Algebra.Apartness.Properties.HeytingCommutativeRing heytingCommutativeRing
  using (x-0≈x)
open import Algebra.OrderedHeytingField.Properties OHF
open import Algebra.OrderedHeytingField.MulBound OHF public

private
  Near-diff-cong : ∀ {ε x y u v} → x - y ≈ u - v → Near ε x y → Near ε u v
  Near-diff-cong eq (-ε< , <ε) = <-respʳ-≈ eq -ε< , <-respˡ-≈ eq <ε

  bound⇒Near0 : ∀ {B z} → (- B < z) × (z < B) → Near B z 0#
  bound⇒Near0 (l , u) = <-respʳ-≈ (sym (x-0≈x _)) l , <-respˡ-≈ (sym (x-0≈x _)) u

  xy-ab-eq : ∀ x a y b →
             (((x - a) * (y - b) + (x - a) * b) + a * (y - b)) - ((0# + 0#) + 0#) ≈ x * y - a * b
  xy-ab-eq x a y b = begin
    (((x - a) * (y - b) + (x - a) * b) + a * (y - b)) - ((0# + 0#) + 0#)
      ≈⟨ +-congˡ (-‿cong (trans (+-congʳ (+-identityˡ 0#)) (+-identityˡ 0#))) ⟩
    (((x - a) * (y - b) + (x - a) * b) + a * (y - b)) - 0#
      ≈⟨ x-0≈x _ ⟩
    ((x - a) * (y - b) + (x - a) * b) + a * (y - b)
      ≈⟨ main ⟩
    x * y - a * b
      ∎
    where
    open ≈-Reasoning setoid
    main : ((x - a) * (y - b) + (x - a) * b) + a * (y - b) ≈ x * y - a * b
    main = ring-solve

Near-*-cont : ∀ a b {ε} → 0# < ε →
              Σ Carrier λ δ →
                (0# < δ) ×
                (∀ {x y} → Near δ x a → Near δ y b → Near ε (x * y) (a * b))
Near-*-cont a b {ε} 0<ε = go (both< 0<e4/M 0<1)
  where
  M : Carrier
  M = (bound a + bound b) + 1#
  0<M : 0# < M
  0<M = <-respˡ-≈ (+-identityˡ 0#)
          (+-mono-< (<-respˡ-≈ (+-identityˡ 0#) (+-mono-< (0<bound a) (0<bound b))) 0<1)
  e4 : Carrier
  e4 = half (half ε)
  0<e4 : 0# < e4
  0<e4 = 0<half (0<half 0<ε)
  e4/M : Carrier
  e4/M = e4 * inv⁺ M 0<M
  0<e4/M : 0# < e4/M
  0<e4/M = *-pos-< 0<e4 (0<inv⁺ M 0<M)

  1<M : 1# < M
  1<M = <-respˡ-≈ (+-identityˡ 1#)
          (+-monoʳ-< 1# (<-respˡ-≈ (+-identityˡ 0#) (+-mono-< (0<bound a) (0<bound b))))

  a<M : (- M < a) × (a < M)
  a<M = <-trans (-‿antimono-< ba<M) (-bound<x a) , <-trans (x<bound a) ba<M
    where
    ba<M : bound a < M
    ba<M = <-trans (<-respˡ-≈ (+-identityʳ (bound a)) (+-monoˡ-< (bound a) (0<bound b)))
                   (<-respˡ-≈ (+-identityʳ (bound a + bound b)) (+-monoˡ-< (bound a + bound b) 0<1))

  b<M : (- M < b) × (b < M)
  b<M = <-trans (-‿antimono-< bb<M) (-bound<x b) , <-trans (x<bound b) bb<M
    where
    bb<M : bound b < M
    bb<M = <-trans (<-respˡ-≈ (+-identityˡ (bound b)) (+-monoʳ-< (bound b) (0<bound a)))
                   (<-respˡ-≈ (+-identityʳ (bound a + bound b)) (+-monoˡ-< (bound a + bound b) 0<1))

  go : Σ Carrier (λ δ → (0# < δ) × (δ < e4/M) × (δ < 1#)) →
       Σ Carrier λ δ →
         (0# < δ) ×
         (∀ {x y} → Near δ x a → Near δ y b → Near ε (x * y) (a * b))
  go (δ , 0<δ , δ<e4/M , δ<1) = δ , 0<δ , proof
    where
    δ*M<e4 : δ * M < e4
    δ*M<e4 = <-respʳ-≈ eq (*-monoʳ-<-pos 0<M δ<e4/M)
      where
      eq : (e4 * inv⁺ M 0<M) * M ≈ e4
      eq = trans (*-assoc e4 (inv⁺ M 0<M) M) (trans (*-congˡ (inv⁺-inverseˡ M 0<M)) (*-identityʳ e4))

    proof : ∀ {x y} → Near δ x a → Near δ y b → Near ε (x * y) (a * b)
    proof {x} {y} nx ny =
      Near-diff-cong (xy-ab-eq x a y b) (Near-mono 3e4≤ε (Near-+ (Near-+ t1 t2) t3))
      where
      t1 : Near e4 ((x - a) * (y - b)) 0#
      t1 = Near-mono (<⇒≤ (<-trans (*-monoˡ-<-pos 0<δ δ<1)
                           (<-trans (*-monoˡ-<-pos 0<δ 1<M) δ*M<e4)))
             (bound⇒Near0 (mul-bound nx ny))
      t2 : Near e4 ((x - a) * b) 0#
      t2 = Near-mono (<⇒≤ δ*M<e4) (bound⇒Near0 (mul-bound nx b<M))
      t3 : Near e4 (a * (y - b)) 0#
      t3 = Near-mono (<⇒≤ (<-respˡ-≈ (*-comm δ M) δ*M<e4)) (bound⇒Near0 (mul-bound a<M ny))

      3e4≤ε : (e4 + e4) + e4 ≤ ε
      3e4≤ε = <⇒≤ (<-respʳ-≈ (half+half≈id ε)
                (+-mono-≤-< (≤-reflexive (half+half≈id (half ε))) (half<id (0<half 0<ε))))

Near-sq-cont : ∀ a {ε} → 0# < ε →
               Σ Carrier λ δ →
                 (0# < δ) ×
                 (∀ {x} → Near δ x a → Near ε (x * x) (a * a))
Near-sq-cont a 0<ε =
  let (δ , 0<δ , f) = Near-*-cont a a 0<ε
  in δ , 0<δ , λ nx → f nx nx

Near-inv⁺-cont : ∀ a (0<a : 0# < a) {ε} → 0# < ε →
                 Σ Carrier λ δ →
                   (0# < δ) ×
                   (∀ {x} (0<x : 0# < x) → Near δ x a → Near ε (inv⁺ x 0<x) (inv⁺ a 0<a))
Near-inv⁺-cont a 0<a {ε} 0<ε = go (both< 0<ha 0<ε/C)
  where
  ha : Carrier
  ha = half a
  0<ha : 0# < ha
  0<ha = 0<half 0<a

  C : Carrier
  C = inv⁺ ha 0<ha * inv⁺ a 0<a
  0<C : 0# < C
  0<C = *-pos-< (0<inv⁺ ha 0<ha) (0<inv⁺ a 0<a)

  ε/C : Carrier
  ε/C = ε * inv⁺ C 0<C
  0<ε/C : 0# < ε/C
  0<ε/C = *-pos-< 0<ε (0<inv⁺ C 0<C)

  go : Σ Carrier (λ δ → (0# < δ) × (δ < ha) × (δ < ε/C)) →
       Σ Carrier λ δ →
         (0# < δ) ×
         (∀ {x} (0<x : 0# < x) → Near δ x a → Near ε (inv⁺ x 0<x) (inv⁺ a 0<a))
  go (δ , 0<δ , δ<ha , δ<ε/C) = δ , 0<δ , proof
    where
    δ*C<ε : δ * C < ε
    δ*C<ε = <-respʳ-≈ eq (*-monoʳ-<-pos 0<C δ<ε/C)
      where
      eq : (ε * inv⁺ C 0<C) * C ≈ ε
      eq = trans (*-assoc ε (inv⁺ C 0<C) C) (trans (*-congˡ (inv⁺-inverseˡ C 0<C)) (*-identityʳ ε))

    proof : ∀ {x} (0<x : 0# < x) → Near δ x a → Near ε (inv⁺ x 0<x) (inv⁺ a 0<a)
    proof {x} 0<x nx = Near-mono (<⇒≤ δ*C<ε) (<-respʳ-≈ diff-eq l , <-respˡ-≈ diff-eq u)
      where
      open ≈-Reasoning setoid
      ix = inv⁺ x 0<x
      ia = inv⁺ a 0<a

      ha<x : ha < x
      ha<x = 0<y-x⇒x<y (<-respʳ-≈ eq-sub (x<y⇒0<y-x (<-trans (proj₂ (Near-sym nx)) δ<ha)))
        where
        eq-sub : ha - (a - x) ≈ x - ha
        eq-sub = begin
          ha - (a - x)          ≈⟨ +-congˡ (-‿cong (+-congʳ (sym (half+half≈id a)))) ⟩
          ha - ((ha + ha) - x)  ≈⟨ ring-solve ⟩
          x - ha                ∎
      ix*ia-bnd : (- C < ix * ia) × (ix * ia < C)
      ix*ia-bnd =
        <-trans (0<x⇒-x<0 0<C) (*-pos-< (0<inv⁺ x 0<x) (0<inv⁺ a 0<a)) ,
        *-monoʳ-<-pos (0<inv⁺ a 0<a) (inv⁺-antimono-< 0<ha 0<x ha<x)

      prod-bnd = mul-bound (Near-sym nx) ix*ia-bnd
      l = proj₁ prod-bnd
      u = proj₂ prod-bnd

      diff-eq : (a - x) * (ix * ia) ≈ ix - ia
      diff-eq = begin
        (a - x) * (ix * ia)            ≈⟨ ring-solve ⟩
        ix * (ia * a) - ia * (ix * x)  ≈⟨ +-cong (*-congˡ (inv⁺-inverseˡ a 0<a)) (-‿cong (*-congˡ (inv⁺-inverseˡ x 0<x))) ⟩
        ix * 1# - ia * 1#              ≈⟨ ring-solve ⟩
        ix - ia                        ∎
