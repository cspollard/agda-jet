------------------------------------------------------------------------
-- Hadron Collider Generalized kt Family (Salam Eq. 10)
--
-- Instantiates DistanceMeasure for inclusive longitudinally invariant
-- generalized kt across all three standard exponents:
--   p = +1 (kt), p = 0 (Cambridge/Aachen), p = -1 (anti-kt):
--     d_ij = min(pt_i^{2p}, pt_j^{2p}) * ΔR_ij^2 / R^2
--     d_iB = pt_i^{2p}
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Algebra.OrderedHeytingField.Min as MinMod using ()
open import Physics.Kinematics.Hadron as HadMod using ()

module Jet.Algorithms.Hadron.GenKt
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (M   : MinMod.HasMin OHF)
  (EO  : HadMod.ElementaryOps OHF) where

open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Base using (case_of_)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open import Algebra.OrderedHeytingField.Continuity OHF
open MinMod.HasMin M
open import Physics.FourMomentum OHF
open import Physics.Kinematics OHF
open HadMod OHF
open WithElementaryOps EO
open import Jet.Recombination OHF
open HadronEScheme EO
open import Jet.SequentialRecombination OHF Hadron-KinematicSpace Hadron-EScheme

data Exp : Set where
  kt      : Exp   -- p = +1
  ca      : Exp   -- p =  0
  anti-kt : Exp   -- p = -1

private
  inv⁺-cong : ∀ {x y} → x ≈ y → (0<x : 0# < x) (0<y : 0# < y) → inv⁺ x 0<x ≈ inv⁺ y 0<y
  inv⁺-cong {x} {y} x≈y 0<x 0<y = begin
    inv⁺ x 0<x                    ≈⟨ sym (*-identityʳ _) ⟩
    inv⁺ x 0<x * 1#               ≈⟨ *-congˡ (sym (inv⁺-inverseʳ y 0<y)) ⟩
    inv⁺ x 0<x * (y * inv⁺ y 0<y) ≈⟨ sym (*-assoc _ y _) ⟩
    (inv⁺ x 0<x * y) * inv⁺ y 0<y ≈⟨ *-congʳ (*-congˡ (sym x≈y)) ⟩
    (inv⁺ x 0<x * x) * inv⁺ y 0<y ≈⟨ *-congʳ (inv⁺-inverseˡ x 0<x) ⟩
    1# * inv⁺ y 0<y               ≈⟨ *-identityˡ _ ⟩
    inv⁺ y 0<y                    ∎
    where open ≈-Reasoning setoid

module WithParams
  (R      : Carrier)
  (0<R    : 0# < R)
  (R²<max : R * R < ElementaryOps.Rmax² EO) where

  open KinematicSpace Hadron-KinematicSpace

  R² : Carrier
  R² = R * R

  0<R² : 0# < R²
  0<R² = *-pos-< 0<R 0<R

  ptPow : Exp → Particle → Carrier
  ptPow kt      p = pt² (mom p)
  ptPow ca      p = 1#
  ptPow anti-kt p = inv⁺ (pt² (mom p)) (proj₂ (valid p))

  ptPow-cong : ∀ exp {p q} → p ≈ₚ q → ptPow exp p ≈ ptPow exp q
  ptPow-cong kt      p≈q = pt²-cong p≈q
  ptPow-cong ca      _   = refl
  ptPow-cong anti-kt {p} {q} p≈q = inv⁺-cong (pt²-cong p≈q) (proj₂ (valid p)) (proj₂ (valid q))

  0<ptPow : ∀ exp p → 0# < ptPow exp p
  0<ptPow kt      p = proj₂ (valid p)
  0<ptPow ca      _ = 0<1
  0<ptPow anti-kt p = 0<inv⁺ (pt² (mom p)) (proj₂ (valid p))

  opaque
    ptPow-cont : ∀ exp p {ε} → 0# < ε →
                 Σ Carrier λ δ →
                   (0# < δ) ×
                   (∀ p' → Nearₚ δ p' p → Near ε (ptPow exp p') (ptPow exp p))
    ptPow-cont kt p {ε} 0<ε = go (Near₄-pt²-cont (mom p) 0<ε)
      where
      go : (Σ Carrier λ δ → (0# < δ) × (∀ q → Near₄ δ q (mom p) → Near ε (pt² q) (pt² (mom p)))) →
           Σ Carrier λ δ → (0# < δ) × (∀ p' → Nearₚ δ p' p → Near ε (pt² (mom p')) (pt² (mom p)))
      go (δ , 0<δ , f) = δ , 0<δ , λ p' np → f (mom p') np
    ptPow-cont ca _ 0<ε = 1# , 0<1 , λ _ _ → Near-refl 0<ε
    ptPow-cont anti-kt p {ε} 0<ε = go₁ (Near-inv⁺-cont (pt² (mom p)) (proj₂ (valid p)) 0<ε)
      where
      go₁ : (Σ Carrier λ δi → (0# < δi) × (∀ {x} (0<x : 0# < x) → Near δi x (pt² (mom p)) → Near ε (inv⁺ x 0<x) (inv⁺ (pt² (mom p)) (proj₂ (valid p))))) →
            Σ Carrier λ δ → (0# < δ) × (∀ p' → Nearₚ δ p' p → Near ε (ptPow anti-kt p') (ptPow anti-kt p))
      go₁ (δi , 0<δi , fi) = go₂ (Near₄-pt²-cont (mom p) 0<δi)
        where
        go₂ : (Σ Carrier λ δ → (0# < δ) × (∀ q → Near₄ δ q (mom p) → Near δi (pt² q) (pt² (mom p)))) →
              Σ Carrier λ δ → (0# < δ) × (∀ p' → Nearₚ δ p' p → Near ε (ptPow anti-kt p') (ptPow anti-kt p))
        go₂ (δ , 0<δ , fp) = δ , 0<δ , λ p' np → fi (proj₂ (valid p')) (fp (mom p') np)

  genKt-dᵢⱼ : Exp → Particle → Particle → Carrier
  genKt-dᵢⱼ exp p q =
    min (ptPow exp p) (ptPow exp q) * (Hadron-Δ² p q * inv⁺ R² 0<R²)

  genKt-dᵢB : Exp → Particle → Carrier
  genKt-dᵢB = ptPow

  GenKt-dᵢⱼ-cong : ∀ exp {p₁ p₂ q₁ q₂} → p₁ ≈ₚ p₂ → q₁ ≈ₚ q₂ →
                   genKt-dᵢⱼ exp p₁ q₁ ≈ genKt-dᵢⱼ exp p₂ q₂
  GenKt-dᵢⱼ-cong exp {p₁} {p₂} {q₁} {q₂} p≈ q≈ =
    *-cong (min-cong (ptPow-cong exp {p₁} {p₂} p≈) (ptPow-cong exp {q₁} {q₂} q≈))
           (*-congʳ (Hadron-Δ²-cong {p₁} {p₂} {q₁} {q₂} p≈ q≈))

  GenKt-dᵢⱼ-sym : ∀ exp p q → genKt-dᵢⱼ exp p q ≈ genKt-dᵢⱼ exp q p
  GenKt-dᵢⱼ-sym exp p q =
    *-cong (min-comm (ptPow exp p) (ptPow exp q))
           (*-congʳ (Hadron-Δ²-sym p q))

  GenKt-0≤dᵢⱼ : ∀ exp p q → 0# ≤ genKt-dᵢⱼ exp p q
  GenKt-0≤dᵢⱼ exp p q =
    *-nonNeg
      (<⇒≤ (min-pos (0<ptPow exp p) (0<ptPow exp q)))
      (*-nonNeg (Hadron-0≤Δ² p q) (<⇒≤ (0<inv⁺ R² 0<R²)))

  private
    -- Local continuity of a pair function f : Particle → Particle → Carrier
    Cont2 : (Particle → Particle → Carrier) → Particle → Particle → Carrier → Set _
    Cont2 f p q ε =
      Σ Carrier λ δ → (0# < δ) ×
        (∀ p' q' → Nearₚ δ p' p → Nearₚ δ q' q → Near ε (f p' q') (f p q))

    min-ptPow-cont : ∀ exp p q {ε} → 0# < ε →
                     Cont2 (λ u v → min (ptPow exp u) (ptPow exp v)) p q ε
    min-ptPow-cont exp p q {ε} 0<ε = go₁ (ptPow-cont exp p 0<ε) (ptPow-cont exp q 0<ε)
      where
      go₁ : (Σ Carrier λ δ → (0# < δ) × (∀ p' → Nearₚ δ p' p → Near ε (ptPow exp p') (ptPow exp p))) →
            (Σ Carrier λ δ → (0# < δ) × (∀ q' → Nearₚ δ q' q → Near ε (ptPow exp q') (ptPow exp q))) →
            Cont2 (λ u v → min (ptPow exp u) (ptPow exp v)) p q ε
      go₁ (δp , 0<δp , fp) (δq , 0<δq , fq) = go₂ (both< 0<δp 0<δq)
        where
        go₂ : Σ Carrier (λ δ → (0# < δ) × (δ < δp) × (δ < δq)) →
              Cont2 (λ u v → min (ptPow exp u) (ptPow exp v)) p q ε
        go₂ (δ , 0<δ , δ<δp , δ<δq) = δ , 0<δ , λ p' q' np nq →
          Near-min (fp p' (Near₄-mono (<⇒≤ δ<δp) np))
                   (fq q' (Near₄-mono (<⇒≤ δ<δq) nq))

    Δ²/R²-cont : ∀ p q {ε} → 0# < ε →
                 Cont2 (λ u v → Hadron-Δ² u v * inv⁺ R² 0<R²) p q ε
    Δ²/R²-cont p q {ε} 0<ε = go₁ (Near-*-cont (Hadron-Δ² p q) (inv⁺ R² 0<R²) 0<ε)
      where
      go₁ : (Σ Carrier λ δ → (0# < δ) × (∀ {x y} → Near δ x (Hadron-Δ² p q) → Near δ y (inv⁺ R² 0<R²) → Near ε (x * y) (Hadron-Δ² p q * inv⁺ R² 0<R²))) →
            Cont2 (λ u v → Hadron-Δ² u v * inv⁺ R² 0<R²) p q ε
      go₁ (δdR , 0<δdR , fdR) = go₂ (Hadron-Δ²-cont p q 0<δdR)
        where
        go₂ : Cont2 Hadron-Δ² p q δdR → Cont2 (λ u v → Hadron-Δ² u v * inv⁺ R² 0<R²) p q ε
        go₂ (δΔ , 0<δΔ , fΔ) = δΔ , 0<δΔ , λ p' q' np nq → fdR (fΔ p' q' np nq) (Near-refl 0<δdR)

    *-Cont2 : ∀ {f g p q ε} →
              (∀ {η} → 0# < η → Cont2 f p q η) →
              (∀ {η} → 0# < η → Cont2 g p q η) →
              0# < ε →
              Cont2 (λ u v → f u v * g u v) p q ε
    *-Cont2 {f} {g} {p} {q} {ε} cf cg 0<ε = go₁ (Near-*-cont (f p q) (g p q) 0<ε)
      where
      go₁ : (Σ Carrier λ δm → (0# < δm) × (∀ {x y} → Near δm x (f p q) → Near δm y (g p q) → Near ε (x * y) (f p q * g p q))) →
            Cont2 (λ u v → f u v * g u v) p q ε
      go₁ (δm , 0<δm , fm) = go₂ (cf 0<δm) (cg 0<δm)
        where
        go₂ : Cont2 f p q δm → Cont2 g p q δm → Cont2 (λ u v → f u v * g u v) p q ε
        go₂ (δ₁ , 0<δ₁ , f₁) (δ₂ , 0<δ₂ , f₂) = go₃ (both< 0<δ₁ 0<δ₂)
          where
          go₃ : Σ Carrier (λ δ → (0# < δ) × (δ < δ₁) × (δ < δ₂)) → Cont2 (λ u v → f u v * g u v) p q ε
          go₃ (δ , 0<δ , δ<δ₁ , δ<δ₂) = δ , 0<δ , λ p' q' np nq →
            fm (f₁ p' q' (Near₄-mono (<⇒≤ δ<δ₁) np) (Near₄-mono (<⇒≤ δ<δ₁) nq))
               (f₂ p' q' (Near₄-mono (<⇒≤ δ<δ₂) np) (Near₄-mono (<⇒≤ δ<δ₂) nq))

  opaque
    GenKt-dᵢⱼ-cont : ∀ exp p q {ε} → 0# < ε →
                     Σ Carrier λ δ →
                       (0# < δ) ×
                       (∀ p' q' → Nearₚ δ p' p → Nearₚ δ q' q →
                         Near ε (genKt-dᵢⱼ exp p' q') (genKt-dᵢⱼ exp p q))
    GenKt-dᵢⱼ-cont exp p q 0<ε =
      *-Cont2 (min-ptPow-cont exp p q) (Δ²/R²-cont p q) 0<ε

    GenKt-merge-valid : ∀ exp p q →
                        genKt-dᵢⱼ exp p q ≤ genKt-dᵢB exp p →
                        genKt-dᵢⱼ exp p q ≤ genKt-dᵢB exp q →
                        HasPosPt (mom p +₄ mom q)
    GenKt-merge-valid exp p q d≤p d≤q =
      let open ≈-Reasoning setoid
          m = min (ptPow exp p) (ptPow exp q)
          0<m = min-pos (0<ptPow exp p) (0<ptPow exp q)
          d≤m : m * (Hadron-Δ² p q * inv⁺ R² 0<R²) ≤ m
          d≤m = min-glb d≤p d≤q
          eqL : inv⁺ m 0<m * (m * (Hadron-Δ² p q * inv⁺ R² 0<R²)) ≈ Hadron-Δ² p q * inv⁺ R² 0<R²
          eqL = begin
            inv⁺ m 0<m * (m * (Hadron-Δ² p q * inv⁺ R² 0<R²))
              ≈⟨ sym (*-assoc (inv⁺ m 0<m) m _) ⟩
            (inv⁺ m 0<m * m) * (Hadron-Δ² p q * inv⁺ R² 0<R²)
              ≈⟨ *-congʳ (inv⁺-inverseˡ m 0<m) ⟩
            1# * (Hadron-Δ² p q * inv⁺ R² 0<R²)
              ≈⟨ *-identityˡ _ ⟩
            Hadron-Δ² p q * inv⁺ R² 0<R²
              ∎
          Δ²/R²≤1 : Hadron-Δ² p q * inv⁺ R² 0<R² ≤ 1#
          Δ²/R²≤1 = ≤-resp₂ eqL (inv⁺-inverseˡ m 0<m) (*-monoˡ-≤-nonNeg (<⇒≤ (0<inv⁺ m 0<m)) d≤m)
          eqR : (Hadron-Δ² p q * inv⁺ R² 0<R²) * R² ≈ Hadron-Δ² p q
          eqR = begin
            (Hadron-Δ² p q * inv⁺ R² 0<R²) * R²
              ≈⟨ *-assoc (Hadron-Δ² p q) (inv⁺ R² 0<R²) R² ⟩
            Hadron-Δ² p q * (inv⁺ R² 0<R² * R²)
              ≈⟨ *-congˡ (inv⁺-inverseˡ R² 0<R²) ⟩
            Hadron-Δ² p q * 1#
              ≈⟨ *-identityʳ _ ⟩
            Hadron-Δ² p q
              ∎
          Δ²≤R² : Hadron-Δ² p q ≤ R²
          Δ²≤R² = ≤-resp₂ eqR (*-identityˡ R²) (*-monoʳ-≤-nonNeg (<⇒≤ 0<R²) Δ²/R²≤1)
      in ElementaryOps.ΔR²<Rmax²⇒posPt-+ EO p q (≤-<-trans Δ²≤R² R²<max)

  GenKt-DistanceMeasure : Exp → DistanceMeasure
  GenKt-DistanceMeasure exp = record
    { dᵢⱼ         = genKt-dᵢⱼ exp
    ; dᵢⱼ-cong    = λ {p₁} {p₂} {q₁} {q₂} p≈ q≈ → GenKt-dᵢⱼ-cong exp {p₁} {p₂} {q₁} {q₂} p≈ q≈
    ; dᵢⱼ-sym     = GenKt-dᵢⱼ-sym exp
    ; 0≤dᵢⱼ       = GenKt-0≤dᵢⱼ exp
    ; dᵢⱼ-cont    = GenKt-dᵢⱼ-cont exp
    ; dᵢB         = genKt-dᵢB exp
    ; dᵢB-cong    = ptPow-cong exp
    ; 0≤dᵢB       = λ p → <⇒≤ (0<ptPow exp p)
    ; dᵢB-cont    = ptPow-cont exp
    ; merge-valid = GenKt-merge-valid exp
    }
