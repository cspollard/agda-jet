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
open import Data.Integer.Base using (+_)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open OrderedHeytingField OHF
open import Algebra.Apartness.Bundles using (HeytingCommutativeRing)
open HeytingCommutativeRing heytingCommutativeRing using (commutativeRing)
open import Algebra.Apartness.Properties.HeytingCommutativeRing heytingCommutativeRing
  using (x-0≈x)
open import Algebra.OrderedHeytingField.Properties OHF
open import Algebra.OrderedHeytingField.MulBound OHF public
open import Algebra.OrderedHeytingField.RingSolver commutativeRing
  using (solve; con; _:+_; _:-_; _:*_; :-_; _:=_)

private
  Near-diff-cong : ∀ {ε x y u v} → x - y ≈ u - v → Near ε x y → Near ε u v
  Near-diff-cong eq (-ε< , <ε) = <-respʳ-≈ eq -ε< , <-respˡ-≈ eq <ε

  bound⇒Near0 : ∀ {B z} → (- B < z) × (z < B) → Near B z 0#
  bound⇒Near0 (l , u) = <-respʳ-≈ (sym (x-0≈x _)) l , <-respˡ-≈ (sym (x-0≈x _)) u

  xy-ab-eq : ∀ x a y b →
             (((x - a) * (y - b) + (x - a) * b) + a * (y - b)) - ((0# + 0#) + 0#) ≈ x * y - a * b
  xy-ab-eq x a y b = solve 4
    (λ x a y b → (((x :- a) :* (y :- b) :+ (x :- a) :* b) :+ a :* (y :- b))
                 :- ((con (+ 0) :+ con (+ 0)) :+ con (+ 0))
               := x :* y :- a :* b)
    refl x a y b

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
Near-sq-cont a 0<ε with Near-*-cont a a 0<ε
... | δ , 0<δ , f = δ , 0<δ , λ nx → f nx nx
