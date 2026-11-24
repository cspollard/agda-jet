------------------------------------------------------------------------
-- Constructive Product Bounds over an Ordered Heyting Field
--
-- Proves |a| < A ∧ |b| < B → |a * b| < A * B and Near-- without
-- assuming decidable order, abs, min, or max.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)

module Algebra.OrderedHeytingField.MulBound
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄} (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄) where

open import Data.Product.Base using (_×_; _,_)
open import Data.Integer.Base using (+_)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open OrderedHeytingField OHF
open import Algebra.Apartness.Bundles using (HeytingCommutativeRing)
open HeytingCommutativeRing heytingCommutativeRing using (commutativeRing)
open import Algebra.OrderedHeytingField.Properties OHF
open import Algebra.OrderedHeytingField.RingSolver commutativeRing
  using (solve; con; _:+_; _:-_; _:*_; :-_; _:=_)

private
  cancel2 : ∀ z → 2⁻¹ * (2# * z) ≈ z
  cancel2 z = begin
    2⁻¹ * (2# * z) ≈⟨ sym (*-assoc 2⁻¹ 2# z) ⟩
    (2⁻¹ * 2#) * z ≈⟨ *-congʳ (inv⁺-inverseˡ 2# 0<2) ⟩
    1# * z         ≈⟨ *-identityˡ z ⟩
    z              ∎
    where open ≈-Reasoning setoid

mul-bound : ∀ {a b A B} →
            (- A < a) × (a < A) →
            (- B < b) × (b < B) →
            (- (A * B) < a * b) × (a * b < A * B)
mul-bound {a} {b} {A} {B} (-A<a , a<A) (-B<b , b<B) =
  lower , upper
  where
  0<A-a : 0# < A - a
  0<A-a = x<y⇒0<y-x a<A
  0<B-b : 0# < B - b
  0<B-b = x<y⇒0<y-x b<B
  0<A+a : 0# < A + a
  0<A+a = <-respʳ-≈ (solve 2 (λ A a → a :- (:- A) := A :+ a) refl A a) (x<y⇒0<y-x -A<a)
  0<B+b : 0# < B + b
  0<B+b = <-respʳ-≈ (solve 2 (λ B b → b :- (:- B) := B :+ b) refl B b) (x<y⇒0<y-x -B<b)

  eq-upper : (A - a) * (B + b) + (A + a) * (B - b) ≈ 2# * (A * B - a * b)
  eq-upper = solve 4
    (λ A a B b → (A :- a) :* (B :+ b) :+ (A :+ a) :* (B :- b)
               := (con (+ 1) :+ con (+ 1)) :* (A :* B :- a :* b))
    refl A a B b

  eq-lower : (A + a) * (B + b) + (A - a) * (B - b) ≈ 2# * (A * B + a * b)
  eq-lower = solve 4
    (λ A a B b → (A :+ a) :* (B :+ b) :+ (A :- a) :* (B :- b)
               := (con (+ 1) :+ con (+ 1)) :* (A :* B :+ a :* b))
    refl A a B b

  0<AB-ab : 0# < A * B - a * b
  0<AB-ab = <-respʳ-≈ (cancel2 (A * B - a * b))
              (*-pos-< 0<2⁻¹ (<-respʳ-≈ eq-upper
                (<-respˡ-≈ (+-identityˡ 0#)
                  (+-mono-< (*-pos-< 0<A-a 0<B+b) (*-pos-< 0<A+a 0<B-b)))))

  0<AB+ab : 0# < A * B + a * b
  0<AB+ab = <-respʳ-≈ (cancel2 (A * B + a * b))
              (*-pos-< 0<2⁻¹ (<-respʳ-≈ eq-lower
                (<-respˡ-≈ (+-identityˡ 0#)
                  (+-mono-< (*-pos-< 0<A+a 0<B+b) (*-pos-< 0<A-a 0<B-b)))))

  upper : a * b < A * B
  upper = 0<y-x⇒x<y 0<AB-ab

  lower : - (A * B) < a * b
  lower = 0<y-x⇒x<y (<-respʳ-≈ (solve 2 (λ p q → p :+ q := q :- (:- p)) refl (A * B) (a * b)) 0<AB+ab)

Near-- : ∀ {ε₁ ε₂ x u y v} →
         Near ε₁ x u → Near ε₂ y v → Near (ε₁ + ε₂) (x - y) (u - v)
Near-- {x = x} {u = u} {y = y} {v = v} nx ny =
  Near-+ nx (<-respʳ-≈ eq (proj₁ (Near-sym ny)) , <-respˡ-≈ eq (proj₂ (Near-sym ny)))
  where
  open import Data.Product.Base using (proj₁; proj₂)
  eq : v - y ≈ - y - (- v)
  eq = solve 2 (λ y v → v :- y := (:- y) :- (:- v)) refl y v
