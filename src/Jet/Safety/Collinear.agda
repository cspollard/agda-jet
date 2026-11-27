------------------------------------------------------------------------
-- Collinear Safety (Exact & ε-δ) for e+e- kt and Hadron GenKt
--
-- Proves the abstract forced-first-merge lemma and generic collinear
-- safety theorem, then instantiates both exact and ε-δ collinear
-- safety for e+e- kt (Salam Eq. 4) and hadron generalized kt across
-- all three exponents p ∈ {+1, 0, -1} (Eq. 10).
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Algebra.OrderedHeytingField.Min as MinMod using ()
open import Physics.Kinematics using (KinematicSpace)
open import Physics.Kinematics.Hadron as HadMod using ()
open import Jet.Recombination as Rec using ()
open import Jet.Event as EvMod using ()
open import Jet.SequentialRecombination as SRMod using ()

module Jet.Safety.Collinear
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (M   : MinMod.HasMin OHF) where

open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Binary.Pointwise.Base using ([]; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; suc; _<ᵇ_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open MinMod.HasMin M
open import Physics.FourMomentum OHF
open import Physics.Kinematics.EE OHF
open Rec OHF
open import Jet.Algorithms.EE.Kt OHF M as EEKt
import Jet.Algorithms.Hadron.GenKt as GenKt
import Jet.Safety.Definitions as DefMod
import Jet.Safety.Continuity as ContMod

------------------------------------------------------------------------
-- Abstract forced-first-merge lemma
------------------------------------------------------------------------

module ForcedMerge
  {pℓ rℓ}
  (KS : KinematicSpace OHF pℓ)
  (RS : Rec.Abstract.RecombinationScheme OHF KS rℓ)
  (DM : SRMod.DistanceMeasure OHF KS RS) where

  open KinematicSpace KS
  open Rec.Abstract.RecombinationScheme RS
  open EvMod OHF KS
  open SRMod OHF KS RS
  open DistanceMeasure DM
  open Relational DM

  -- Dummy HardCut-free SamePick2 helpers imported via a local dummy or directly
  private
    -- We reuse SamePick2? / SamePick2-eq via an inline trivial HardCut
    trivialHC : HardCut
    trivialHC = record
      { scaleVal       = λ _ → 0#
      ; scaleVal-cong  = λ _ → refl
      ; scaleVal-cont  = λ _ 0<ε → 1# , 0<1 , λ _ _ → Near-refl 0<ε
      ; cut            = 1#
      ; 0<cut          = 0<1
      ; soft-below-cut = 1# , 0<1 , λ _ _ → 0<1
      }
    open DefMod OHF KS RS DM trivialHC using (SamePick2?; SamePick2-eq)

  forced-first-merge :
    ∀ {a b rest F J} (can : CanCombine a b) →
    (∀ {u v r} (q2 : Pick2 u v (a ∷ b ∷ rest) r) →
      let p2 = pick2 here here
      in ¬ (SamePick2 p2 q2) → dᵢⱼ a b < dᵢⱼ u v) →
    (∀ {u r} → Pick1 u (a ∷ b ∷ rest) r → dᵢⱼ a b < dᵢB u) →
    ClusterTrace (a ∷ b ∷ rest , F) ([] , J) →
    Σ JetSet λ J' → (J ↭ J') × ClusterTrace (combine a b can ∷ rest , F) ([] , J')
  forced-first-merge can pair-lt beam-lt (step (beam q1 (m-pair , _)) _) =
    ⊥-elim (≤⇒≯ (m-pair (pick2 here here)) (beam-lt q1))
  forced-first-merge {a} {b} can pair-lt _ (step (merge q2 (m-pair , _) can') tr)
    with SamePick2? (pick2 here here) q2
  ... | no ¬same =
        ⊥-elim (≤⇒≯ (m-pair (pick2 here here)) (pair-lt q2 ¬same))
  ... | yes same with SamePick2-eq (pick2 here here) q2 same
  ...   | inj₁ (≡.refl , ≡.refl) , ≡.refl =
          ClusterTrace-perm-state (prep (combine-cong can' can ≈₄-refl ≈₄-refl) ↭-refl) ↭-refl tr
  ...   | inj₂ (≡.refl , ≡.refl) , ≡.refl =
          ClusterTrace-perm-state (prep (combine-comm b a can' can) ↭-refl) ↭-refl tr

------------------------------------------------------------------------
-- Generic Collinear Safety Engine (shared by e+e- kt and Hadron GenKt)
------------------------------------------------------------------------

module GenericCollinear
  {pℓ rℓ}
  (KS : KinematicSpace OHF pℓ)
  (RS : Rec.Abstract.RecombinationScheme OHF KS rℓ)
  (DM : SRMod.DistanceMeasure OHF KS RS)
  (HC : EvMod.HardCut OHF KS)
  (0<dᵢB         : ∀ u → 0# < SRMod.DistanceMeasure.dᵢB DM u)
  (dᵢⱼ-vanish    : ∀ u v → KinematicSpace.Δ² KS u v ≈ 0# → SRMod.DistanceMeasure.dᵢⱼ DM u v ≈ 0#)
  (dᵢⱼ-scale-pos : ∀ {a} (0<a : 0# < a) (a<1 : a < 1#) p q →
                   0# < SRMod.DistanceMeasure.dᵢⱼ DM p q →
                   0# < SRMod.DistanceMeasure.dᵢⱼ DM (KinematicSpace.scale KS a 0<a p) q)
  (dᵢⱼ-Δ²-bound  : ∀ p₁ p₂ →
                   Σ Carrier λ C → (0# < C) ×
                   Σ Carrier λ δ₀ → (0# < δ₀) ×
                   (∀ pa pb → KinematicSpace.Nearₚ KS δ₀ pa p₁ → KinematicSpace.Nearₚ KS δ₀ pb p₂ →
                    SRMod.DistanceMeasure.dᵢⱼ DM pa pb ≤ C * KinematicSpace.Δ² KS pa pb)) where

  open KinematicSpace KS
  open Rec.Abstract.RecombinationScheme RS
  open EvMod OHF KS
  open HardCut HC
  open SRMod OHF KS RS
  open DistanceMeasure DM
  open Relational DM
  open DefMod OHF KS RS DM HC
  open ContMod OHF KS RS DM HC
  open ForcedMerge KS RS DM

  private
    Pick1⇒↭ : ∀ {x xs rest} → Pick1 x xs rest → x ∷ rest ↭ xs
    Pick1⇒↭ here      = ↭-refl
    Pick1⇒↭ (there p) = ↭-trans (↭-swap _ _ ↭-refl) (↭-prep _ (Pick1⇒↭ p))

    scale-sum-mom : ∀ {α} (0<α : 0# < α) (α<1 : α < 1#) (p : Particle) →
                    (mom (scale α 0<α p) +₄ mom (scale (1# - α) (x<y⇒0<y-x α<1) p)) ≈₄ mom p
    scale-sum-mom {α} 0<α α<1 p =
      ≈₄-trans (≈₄-sym (·₄-distribʳ-+ α (1# - α) (mom p)))
               (≈₄-trans (·₄-cong eq1 ≈₄-refl) (1·₄-id (mom p)))
      where
      eq1 : α + (1# - α) ≈ 1#
      eq1 = ring-solve

    -- Lift a Pick1 from rest to E via Pick1 p E rest
    Pick1-in-rest : ∀ {p E rest q r} → Pick1 p E rest → Pick1 q rest r →
                    Σ (List Particle) (Pick2 p q E)
    Pick1-in-rest p1 q1 = _ , pick2 p1 q1

    -- Lift a Pick2 from rest to E via Pick1 p E rest
    Pick2-in-rest : ∀ {p E rest u v r} → Pick1 p E rest → Pick2 u v rest r →
                    Σ (List Particle) (Pick2 u v E)
    Pick2-in-rest here (pick2 q1 q2) = _ , pick2 (there q1) (there q2)
    Pick2-in-rest (there p1) (pick2 here q2) = _ , pick2 here (proj₂ (Pick1-lift p1 q2))
    Pick2-in-rest (there p1) (pick2 (there q1) here) =
      let (_ , p1') = Pick1-lift p1 q1
      in _ , pick2 (there p1') here
    Pick2-in-rest (there p1) (pick2 (there q1) (there q2)) with Pick2-in-rest p1 (pick2 q1 q2)
    ... | _ , pick2 a b = _ , pick2 (there a) (there b)

    -- Every pair ≠ (p₁, p₂) in (p₁ ∷ p₂ ∷ rest) has strictly positive distance
    other-pair-pos :
      ∀ {γ E J p rest} (ge : GenericEvent γ E J) (pE : Pick1 p E rest)
        {α} (0<α : 0# < α) (α<1 : α < 1#) →
      let p₁ = scale α 0<α p
          p₂ = scale (1# - α) (x<y⇒0<y-x α<1) p
      in ∀ {u v r} (q2 : Pick2 u v (p₁ ∷ p₂ ∷ rest) r) →
         ¬ SamePick2 (pick2 here here) q2 →
         0# < dᵢⱼ u v
    other-pair-pos ge pE 0<α α<1 (pick2 here here) ¬s = ⊥-elim (¬s (inj₁ (≡.refl , ≡.refl)))
    other-pair-pos ge pE 0<α α<1 (pick2 here (there q2)) _ =
      dᵢⱼ-scale-pos 0<α α<1 _ _
        (<-≤-trans (GenericEvent.0<γ ge) (GenericEvent.allPos ge (pick2 pE q2)))
    other-pair-pos ge pE 0<α α<1 (pick2 (there here) here) ¬s = ⊥-elim (¬s (inj₂ (≡.refl , ≡.refl)))
    other-pair-pos ge pE {α} 0<α α<1 (pick2 (there here) (there q2)) _ =
      dᵢⱼ-scale-pos (x<y⇒0<y-x α<1) 1-α<1 _ _
        (<-≤-trans (GenericEvent.0<γ ge) (GenericEvent.allPos ge (pick2 pE q2)))
      where
      1-α<1 : 1# - α < 1#
      1-α<1 = solve-< eq 0<α
        where eq : 1# - (1# - α) ≈ α; eq = ring-solve
    other-pair-pos ge pE 0<α α<1 (pick2 (there (there q1)) here) _ =
      <-respʳ-≈ (dᵢⱼ-sym _ _)
        (dᵢⱼ-scale-pos 0<α α<1 _ _
          (<-≤-trans (GenericEvent.0<γ ge) (GenericEvent.allPos ge (pick2 pE q1))))
    other-pair-pos ge pE {α} 0<α α<1 (pick2 (there (there q1)) (there here)) _ =
      <-respʳ-≈ (dᵢⱼ-sym _ _)
        (dᵢⱼ-scale-pos (x<y⇒0<y-x α<1) 1-α<1 _ _
          (<-≤-trans (GenericEvent.0<γ ge) (GenericEvent.allPos ge (pick2 pE q1))))
      where
      1-α<1 : 1# - α < 1#
      1-α<1 = solve-< eq 0<α
        where eq : 1# - (1# - α) ≈ α; eq = ring-solve
    other-pair-pos ge pE 0<α α<1 (pick2 (there (there q1)) (there (there q2))) _ =
      <-≤-trans (GenericEvent.0<γ ge)
        (GenericEvent.allPos ge (proj₂ (Pick2-in-rest pE (pick2 q1 q2))))

    -- Uniform positive lower bound on all beams and all non-(p₁, p₂) pairs in (p₁ ∷ p₂ ∷ rest)
    min-beam : ∀ xs → Σ Carrier λ m → (0# < m) × (∀ {u r} → Pick1 u xs r → m < dᵢB u)
    min-beam [] = 1# , 0<1 , λ ()
    min-beam (x ∷ xs) = go₁ (min-beam xs)
      where
      go₁ : (Σ Carrier λ m → (0# < m) × (∀ {u r} → Pick1 u xs r → m < dᵢB u)) →
            Σ Carrier λ m → (0# < m) × (∀ {u r} → Pick1 u (x ∷ xs) r → m < dᵢB u)
      go₁ (m₁ , 0<m₁ , fm) = go₂ (both< (0<dᵢB x) 0<m₁)
        where
        go₂ : Σ Carrier (λ m → (0# < m) × (m < dᵢB x) × (m < m₁)) →
              Σ Carrier λ m → (0# < m) × (∀ {u r} → Pick1 u (x ∷ xs) r → m < dᵢB u)
        go₂ (m , 0<m , m<x , m<m₁) = m , 0<m , λ where
          here      → m<x
          (there p) → <-trans m<m₁ (fm p)

    min-pairWith : ∀ x xs → (∀ {y r} → Pick1 y xs r → 0# < dᵢⱼ x y) →
                   Σ Carrier λ m → (0# < m) × (∀ {y r} → Pick1 y xs r → m < dᵢⱼ x y)
    min-pairWith x [] _ = 1# , 0<1 , λ ()
    min-pairWith x (y ∷ ys) pos = go₁ (min-pairWith x ys (λ p → pos (there p)))
      where
      go₁ : (Σ Carrier λ m₁ → (0# < m₁) × (∀ {v r} → Pick1 v ys r → m₁ < dᵢⱼ x v)) →
            Σ Carrier λ m → (0# < m) × (∀ {v r} → Pick1 v (y ∷ ys) r → m < dᵢⱼ x v)
      go₁ (m₁ , 0<m₁ , fm) = go₂ (both< (pos here) 0<m₁)
        where
        go₂ : Σ Carrier (λ m → (0# < m) × (m < dᵢⱼ x y) × (m < m₁)) →
              Σ Carrier λ m → (0# < m) × (∀ {v r} → Pick1 v (y ∷ ys) r → m < dᵢⱼ x v)
        go₂ (m , 0<m , m<xy , m<m₁) = m , 0<m , λ where
          here      → m<xy
          (there p) → <-trans m<m₁ (fm p)

    min-pairs : ∀ xs → (∀ {u v r} → Pick2 u v xs r → 0# < dᵢⱼ u v) →
                Σ Carrier λ m → (0# < m) × (∀ {u v r} → Pick2 u v xs r → m < dᵢⱼ u v)
    min-pairs [] _ = 1# , 0<1 , λ { (pick2 () _) }
    min-pairs (x ∷ xs) pos =
      go₁ (min-pairWith x xs (λ p → pos (pick2 here p)))
          (min-pairs xs (λ { (pick2 p q) → pos (pick2 (there p) (there q)) }))
      where
      go₁ : (Σ Carrier λ m₁ → (0# < m₁) × (∀ {v r} → Pick1 v xs r → m₁ < dᵢⱼ x v)) →
            (Σ Carrier λ m₂ → (0# < m₂) × (∀ {u v r} → Pick2 u v xs r → m₂ < dᵢⱼ u v)) →
            Σ Carrier λ m → (0# < m) × (∀ {u v r} → Pick2 u v (x ∷ xs) r → m < dᵢⱼ u v)
      go₁ (m₁ , 0<m₁ , fm₁) (m₂ , 0<m₂ , fm₂) = go₂ (both< 0<m₁ 0<m₂)
        where
        go₂ : Σ Carrier (λ m → (0# < m) × (m < m₁) × (m < m₂)) →
              Σ Carrier λ m → (0# < m) × (∀ {u v r} → Pick2 u v (x ∷ xs) r → m < dᵢⱼ u v)
        go₂ (m , 0<m , m<m₁ , m<m₂) = m , 0<m , λ where
          (pick2 here p2)               → <-trans m<m₁ (fm₁ p2)
          (pick2 (there p1) here)       → <-respʳ-≈ (dᵢⱼ-sym x _) (<-trans m<m₁ (fm₁ p1))
          (pick2 (there p1) (there p2)) → <-trans m<m₂ (fm₂ (pick2 p1 p2))

    0≢liftPos-suc : ∀ i k → ℕ.zero ≡ liftPos (suc i) (suc k) → ⊥
    0≢liftPos-suc i k eq with k <ᵇ i
    ... | true  = aux eq where aux : ∀ {n} → ℕ.zero ≡ suc n → ⊥; aux ()
    ... | false = aux eq where aux : ∀ {n} → ℕ.zero ≡ suc n → ⊥; aux ()

    min-other :
      ∀ p₁ p₂ rest →
      (∀ {u v r} (q2 : Pick2 u v (p₁ ∷ p₂ ∷ rest) r) → ¬ SamePick2 (pick2 here here) q2 → 0# < dᵢⱼ u v) →
      Σ Carrier λ m → (0# < m) ×
        (∀ {u v r} (q2 : Pick2 u v (p₁ ∷ p₂ ∷ rest) r) → ¬ SamePick2 (pick2 here here) q2 → m < dᵢⱼ u v) ×
        (∀ {u r} → Pick1 u (p₁ ∷ p₂ ∷ rest) r → m < dᵢB u)
    min-other p₁ p₂ rest pos =
      go₁ (min-beam (p₁ ∷ p₂ ∷ rest))
          (min-pairWith p₁ rest (λ q → pos (pick2 here (there q)) (λ { (inj₁ (_ , ())) ; (inj₂ (() , _)) })))
          (min-pairWith p₂ rest (λ q → pos (pick2 (there here) (there q)) (λ { (inj₁ (() , _)) ; (inj₂ (() , _)) })))
          (min-pairs rest (λ { (pick2 q1 q2) → pos (pick2 (there (there q1)) (there (there q2))) (λ { (inj₁ (() , _)) ; (inj₂ (e , _)) → 0≢liftPos-suc (suc (pos1 q1)) (suc (pos1 q2)) e }) }))
      where
      go₁ : (Σ Carrier λ mB → (0# < mB) × (∀ {u r} → Pick1 u (p₁ ∷ p₂ ∷ rest) r → mB < dᵢB u)) →
            (Σ Carrier λ m1 → (0# < m1) × (∀ {v r} → Pick1 v rest r → m1 < dᵢⱼ p₁ v)) →
            (Σ Carrier λ m2 → (0# < m2) × (∀ {v r} → Pick1 v rest r → m2 < dᵢⱼ p₂ v)) →
            (Σ Carrier λ mR → (0# < mR) × (∀ {u v r} → Pick2 u v rest r → mR < dᵢⱼ u v)) →
            Σ Carrier λ m → (0# < m) ×
              (∀ {u v r} (q2 : Pick2 u v (p₁ ∷ p₂ ∷ rest) r) → ¬ SamePick2 (pick2 here here) q2 → m < dᵢⱼ u v) ×
              (∀ {u r} → Pick1 u (p₁ ∷ p₂ ∷ rest) r → m < dᵢB u)
      go₁ (mB , 0<mB , fB) (m1 , 0<m1 , f1) (m2 , 0<m2 , f2) (mR , 0<mR , fR) =
        go₂ (both< 0<mB 0<m1) (both< 0<m2 0<mR)
        where
        go₂ : Σ Carrier (λ ma → (0# < ma) × (ma < mB) × (ma < m1)) →
              Σ Carrier (λ mb → (0# < mb) × (mb < m2) × (mb < mR)) →
              Σ Carrier λ m → (0# < m) ×
                (∀ {u v r} (q2 : Pick2 u v (p₁ ∷ p₂ ∷ rest) r) → ¬ SamePick2 (pick2 here here) q2 → m < dᵢⱼ u v) ×
                (∀ {u r} → Pick1 u (p₁ ∷ p₂ ∷ rest) r → m < dᵢB u)
        go₂ (ma , 0<ma , ma<mB , ma<m1) (mb , 0<mb , mb<m2 , mb<mR) = go₃ (both< 0<ma 0<mb)
          where
          go₃ : Σ Carrier (λ m → (0# < m) × (m < ma) × (m < mb)) →
                Σ Carrier λ m → (0# < m) ×
                  (∀ {u v r} (q2 : Pick2 u v (p₁ ∷ p₂ ∷ rest) r) → ¬ SamePick2 (pick2 here here) q2 → m < dᵢⱼ u v) ×
                  (∀ {u r} → Pick1 u (p₁ ∷ p₂ ∷ rest) r → m < dᵢB u)
          go₃ (m , 0<m , m<ma , m<mb) = m , 0<m , pairB , λ q1 → <-trans m<ma (<-trans ma<mB (fB q1))
            where
            pairB : ∀ {u v r} (q2 : Pick2 u v (p₁ ∷ p₂ ∷ rest) r) → ¬ SamePick2 (pick2 here here) q2 → m < dᵢⱼ u v
            pairB (pick2 here here) ¬s = ⊥-elim (¬s (inj₁ (≡.refl , ≡.refl)))
            pairB (pick2 here (there q)) _ = <-trans m<ma (<-trans ma<m1 (f1 q))
            pairB (pick2 (there here) here) ¬s = ⊥-elim (¬s (inj₂ (≡.refl , ≡.refl)))
            pairB (pick2 (there here) (there q)) _ = <-trans m<mb (<-trans mb<m2 (f2 q))
            pairB (pick2 (there (there q)) here) _ =
              <-respʳ-≈ (dᵢⱼ-sym p₁ _) (<-trans m<ma (<-trans ma<m1 (f1 q)))
            pairB (pick2 (there (there q)) (there here)) _ =
              <-respʳ-≈ (dᵢⱼ-sym p₂ _) (<-trans m<mb (<-trans mb<m2 (f2 q)))
            pairB (pick2 (there (there q1)) (there (there q2))) _ =
              <-trans m<mb (<-trans mb<mR (fR (pick2 q1 q2)))

    -- If d > m and Near (half m) d' d, then half m < d'
    near-gt-half : ∀ {m d d'} → m < d → Near (half m) d' d → half m < d'
    near-gt-half {m} {d} {d'} m<d (-hm<d'-d , _) =
      0<y-x⇒x<y (<-respʳ-≈ eq (<-respˡ-≈ (+-identityˡ 0#) (+-mono-< (x<y⇒0<y-x m<d) (x<y⇒0<y-x -hm<d'-d))))
      where
      hm = half m
      eq1 : (d - (hm + hm)) + ((d' - d) - (- hm)) ≈ d' - hm
      eq1 = ring-solve
      eq : (d - m) + ((d' - d) - (- hm)) ≈ d' - hm
      eq = trans (+-congʳ (+-congˡ (-‿cong (sym (half+half≈id m))))) eq1

  generic-exactCollinearSafe : ExactCollinearSafe
  generic-exactCollinearSafe {γ} {E} {J} {H} {p} {rest} ge hf pE massless α 0<α α<1 {J'} {H'} tr' hf' =
    let p₁ = scale α 0<α p
        p₂ = scale (1# - α) (x<y⇒0<y-x α<1) p
        d₁₂≈0 : dᵢⱼ p₁ p₂ ≈ 0#
        d₁₂≈0 = dᵢⱼ-vanish p₁ p₂ (trans (Δ²-scaleˡ 0<α p p₂) (Δ²-collinear p massless (x<y⇒0<y-x α<1)))
        pair-lt : ∀ {u v r} (q2 : Pick2 u v (p₁ ∷ p₂ ∷ rest) r) → ¬ SamePick2 (pick2 here here) q2 → dᵢⱼ p₁ p₂ < dᵢⱼ u v
        pair-lt q2 ¬s = <-respˡ-≈ (sym d₁₂≈0) (other-pair-pos ge pE 0<α α<1 q2 ¬s)
        beam-lt : ∀ {u r} → Pick1 u (p₁ ∷ p₂ ∷ rest) r → dᵢⱼ p₁ p₂ < dᵢB u
        beam-lt {u} _ = <-respˡ-≈ (sym d₁₂≈0) (0<dᵢB u)
        can : CanCombine p₁ p₂
        can = merge-valid p₁ p₂ (<⇒≤ (beam-lt here)) (<⇒≤ (beam-lt (there here)))
        (J₁ , J'↭J₁ , tr₁) = forced-first-merge can pair-lt beam-lt tr'
        comb≈p : combine p₁ p₂ can ≈ₚ p
        comb≈p = ≈₄-trans (combine-mom p₁ p₂ can) (scale-sum-mom 0<α α<1 p)
        E'-perm : combine p₁ p₂ can ∷ rest ↭ E
        E'-perm = ↭-trans (prep comb≈p ↭-refl) (Pick1⇒↭ pE)
        (J₂ , J₁↭J₂ , tr₂) = ClusterTrace-perm E'-perm tr₁
        J↭J₂ : J ↭ J₂
        J↭J₂ = GenericTrace-unique (GenericEvent.0<γ ge) (GenericEvent.trace ge) tr₂
        (H₂ , H'↭H₂ , hf₂) = HardFilter-perm (↭-trans J'↭J₁ J₁↭J₂) hf'
        (H₃ , H↭H₃ , hf₃) = HardFilter-perm J↭J₂ hf
    in ↭-trans H↭H₃ (↭-trans (HardFilter-unique hf₃ hf₂) (↭-sym H'↭H₂))

  generic-collinearSafe : CollinearSafe
  generic-collinearSafe {γ} {E} {J} {H} {p} {rest} ge hf pE massless α 0<α α<1 {ε} 0<ε =
    let p₁ = scale α 0<α p
        p₂ = scale (1# - α) (x<y⇒0<y-x α<1) p
    in go₁ (min-other p₁ p₂ rest (other-pair-pos ge pE 0<α α<1))
           (dᵢⱼ-Δ²-bound p₁ p₂)
           (GenericEvent-cont ge hf 0<ε)
    where
    p₁ = scale α 0<α p
    p₂ = scale (1# - α) (x<y⇒0<y-x α<1) p

    -- Transport GenericEvent-cont from E to (p ∷ rest) via Pick1⇒↭
    go₁ : (Σ Carrier λ m → (0# < m) ×
            (∀ {u v r} (q2 : Pick2 u v (p₁ ∷ p₂ ∷ rest) r) → ¬ SamePick2 (pick2 here here) q2 → m < dᵢⱼ u v) ×
            (∀ {u r} → Pick1 u (p₁ ∷ p₂ ∷ rest) r → m < dᵢB u)) →
          (Σ Carrier λ C → (0# < C) × Σ Carrier λ δ₀ → (0# < δ₀) ×
            (∀ pa pb → Nearₚ δ₀ pa p₁ → Nearₚ δ₀ pb p₂ → dᵢⱼ pa pb ≤ C * Δ² pa pb)) →
          (Σ Carrier λ δE → (0# < δE) ×
            (∀ {E' J' H'} → ListNear δE E' E → ClustersTo E' J' → HardFilter J' H' → JetSetsNear ε H H')) →
          Σ Carrier λ δ → (0# < δ) ×
            (∀ (pa pb : Particle) (can : CanCombine pa pb) →
              Nearₚ δ pa p₁ → Nearₚ δ pb p₂ → Nearₚ δ (combine pa pb can) p → Δ² pa pb < δ →
              ∀ {J' H'} → ClustersTo (pa ∷ pb ∷ rest) J' → HardFilter J' H' → JetSetsNear ε H H')
    go₁ (m , 0<m , m<pair , m<beam) (C , 0<C , δ₀ , 0<δ₀ , d≤CΔ) (δE , 0<δE , fE) =
      go₂ (allDist-cont (p₁ ∷ p₂ ∷ rest) (0<half 0<m))
      where
      go₂ : (Σ Carrier λ δd → (0# < δd) × (∀ {A'} → ListNear δd A' (p₁ ∷ p₂ ∷ rest) → AllDistNear (half m) A' (p₁ ∷ p₂ ∷ rest))) → _
      go₂ (δd , 0<δd , fd) =
        let hm/C = half m * inv⁺ C 0<C
            0<hm/C = *-pos-< (0<half 0<m) (0<inv⁺ C 0<C)
        in go₃ (both< 0<δ₀ 0<δd) (both< 0<δE 0<hm/C)
        where
        go₃ : Σ Carrier (λ δa → (0# < δa) × (δa < δ₀) × (δa < δd)) →
              Σ Carrier (λ δb → (0# < δb) × (δb < δE) × (δb < half m * inv⁺ C 0<C)) → _
        go₃ (δa , 0<δa , δa<δ₀ , δa<δd) (δb , 0<δb , δb<δE , δb<hm/C) = go₄ (both< 0<δa 0<δb)
          where
          go₄ : Σ Carrier (λ δ → (0# < δ) × (δ < δa) × (δ < δb)) → _
          go₄ (δ , 0<δ , δ<δa , δ<δb) = δ , 0<δ , proof
            where
            proof : ∀ (pa pb : Particle) (can : CanCombine pa pb) →
                    Nearₚ δ pa p₁ → Nearₚ δ pb p₂ → Nearₚ δ (combine pa pb can) p → Δ² pa pb < δ →
                    ∀ {J' H'} → ClustersTo (pa ∷ pb ∷ rest) J' → HardFilter J' H' → JetSetsNear ε H H'
            proof pa pb can npa npb ncomb Δ<δ tr' hf' =
              let δ<δ₀   = <-trans δ<δa δa<δ₀
                  δ<δd   = <-trans δ<δa δa<δd
                  δ<δE   = <-trans δ<δb δb<δE
                  δ<hm/C = <-trans δ<δb δb<hm/C
                  lnA : ListNear δd (pa ∷ pb ∷ rest) (p₁ ∷ p₂ ∷ rest)
                  lnA = Near₄-mono (<⇒≤ δ<δd) npa ∷ Near₄-mono (<⇒≤ δ<δd) npb ∷ ListNear-refl 0<δd rest
                  (adp , adb) = fd lnA
                  eq1 : C * (half m * inv⁺ C 0<C) ≈ (C * inv⁺ C 0<C) * half m
                  eq1 = ring-solve
                  eqC : C * (half m * inv⁺ C 0<C) ≈ half m
                  eqC = trans eq1 (trans (*-congʳ (inv⁺-inverseʳ C 0<C)) (*-identityˡ (half m)))
                  CΔ<hm : C * Δ² pa pb < half m
                  CΔ<hm = <-respʳ-≈ eqC (*-monoˡ-<-pos 0<C (<-trans Δ<δ δ<hm/C))
                  dab<hm : dᵢⱼ pa pb < half m
                  dab<hm = ≤-<-trans (d≤CΔ pa pb (Near₄-mono (<⇒≤ δ<δ₀) npa) (Near₄-mono (<⇒≤ δ<δ₀) npb)) CΔ<hm
                  pair-lt : ∀ {u v r} (q2' : Pick2 u v (pa ∷ pb ∷ rest) r) →
                            ¬ SamePick2 (pick2 here here) q2' → dᵢⱼ pa pb < dᵢⱼ u v
                  pair-lt q2' ¬s =
                    let (u₀ , v₀ , _ , q2 , eqq , _ , _ , _) = Pick2-Near lnA q2'
                        ¬s₀ : ¬ SamePick2 (pick2 here here) q2
                        ¬s₀ s₀ = ¬s (≡.subst (λ { (i₂ , j₂) → (ℕ.zero ≡ i₂ × suc ℕ.zero ≡ j₂) ⊎ (ℕ.zero ≡ j₂ × suc ℕ.zero ≡ i₂) }) (≡.sym eqq) s₀)
                    in <-trans dab<hm (near-gt-half (m<pair q2 ¬s₀) (adp q2' q2 eqq))
                  beam-lt : ∀ {u r} → Pick1 u (pa ∷ pb ∷ rest) r → dᵢⱼ pa pb < dᵢB u
                  beam-lt q1' =
                    let (u₀ , _ , q1 , eqq , _ , _) = Pick1-Near lnA q1'
                    in <-trans dab<hm (near-gt-half (m<beam q1) (adb q1' q1 eqq))
                  (J₁ , J'↭J₁ , tr₁) = forced-first-merge can pair-lt beam-lt tr'
                  lnC : ListNear δE (combine pa pb can ∷ rest) (p ∷ rest)
                  lnC = Near₄-mono (<⇒≤ δ<δE) ncomb ∷ ListNear-refl 0<δE rest
                  -- Transport lnC across (p ∷ rest ↭ E)
                  (E' , E'-perm , lnE) = perm-ListNear (Pick1⇒↭ pE) lnC
                  (J₂ , J₁↭J₂ , tr₂) = ClusterTrace-perm E'-perm tr₁
                  (H₂ , H'↭H₂ , hf₂) = HardFilter-perm (↭-trans J'↭J₁ J₁↭J₂) hf'
              in JetSetsNear-resp-↭ ↭-refl (↭-sym H'↭H₂) (fE lnE tr₂ hf₂)
              where
              -- Local helper: transport ListNear δ A' A across A ↭ B
              perm-ListNear : ∀ {δ A' A B} → A ↭ B → ListNear δ A' A →
                              Σ Event λ B' → (A' ↭ B') × ListNear δ B' B
              perm-ListNear perm ln =
                let (B' , perm' , ln') = JetSetsNear-resp-↭ perm ↭-refl (_ , ↭-refl , ListNear-sym ln)
                in B' , perm' , ListNear-sym ln'

------------------------------------------------------------------------
-- Headline Collinear Safety Theorems for e+e- kt
------------------------------------------------------------------------

module EEKtCollinear
  (Q²    : Carrier) (0<Q²   : 0# < Q²)
  (y-cut : Carrier) (0<ycut : 0# < y-cut)
  (HC    : EvMod.HardCut OHF EE-KinematicSpace) where

  open EEKt.WithParams Q² 0<Q² y-cut 0<ycut
  open KinematicSpace EE-KinematicSpace
  open import Jet.Safety.Definitions OHF EE-KinematicSpace EE-EScheme EE-Kt-DistanceMeasure HC

  private
    ee-0<dᵢB : ∀ u → 0# < ee-dᵢB u
    ee-0<dᵢB _ = 0<ycut

    ee-dᵢⱼ-vanish : ∀ u v → EE-Δ² u v ≈ 0# → ee-dᵢⱼ u v ≈ 0#
    ee-dᵢⱼ-vanish u v Δ≈0 = begin
      (2# * min (E (mom u) * E (mom u)) (E (mom v) * E (mom v))) * (EE-Δ² u v * inv⁺ Q² 0<Q²)
        ≈⟨ *-congˡ (trans (*-congʳ Δ≈0) (zeroˡ _)) ⟩
      (2# * min (E (mom u) * E (mom u)) (E (mom v) * E (mom v))) * 0#
        ≈⟨ zeroʳ _ ⟩
      0#
        ∎
      where open ≈-Reasoning setoid

    ee-scale-pos : ∀ {a} (0<a : 0# < a) (a<1 : a < 1#) p q →
                   0# < ee-dᵢⱼ p q → 0# < ee-dᵢⱼ (scale a 0<a p) q
    ee-scale-pos {a} 0<a a<1 p q 0<dpq =
      <-respʳ-≈ (*-congˡ (*-congʳ (sym (EE-Δ²-scaleˡ 0<a p q))))
        (<-≤-trans (*-pos-< (*-pos-< 0<a 0<a) 0<dpq)
          (≤-respˡ-≈ eq (*-monoʳ-≤-nonNeg 0≤rhs min-le)))
      where
      ep² = E (mom p) * E (mom p)
      eq² = E (mom q) * E (mom q)
      a²  = a * a
      0<a² : 0# < a²
      0<a² = *-pos-< 0<a 0<a
      a²<1 : a² < 1#
      a²<1 = <-trans (*-monoˡ-<-pos 0<a a<1) (<-respˡ-≈ (sym (*-identityʳ a)) a<1)
      rhs = EE-Δ² p q * inv⁺ Q² 0<Q²
      0≤rhs : 0# ≤ rhs
      0≤rhs = *-nonNeg (EE-0≤Δ² p q) (<⇒≤ (0<inv⁺ Q² 0<Q²))
      eq-aep : (a * a) * (E (mom p) * E (mom p)) ≈ (a * E (mom p)) * (a * E (mom p))
      eq-aep = ring-solve
      min-le : a² * (2# * min ep² eq²) ≤ 2# * min ((a * E (mom p)) * (a * E (mom p))) eq²
      min-le = ≤-respˡ-≈ eq2 (*-monoˡ-≤-nonNeg (<⇒≤ 0<2)
                 (min-glb (≤-respʳ-≈ eq-aep (*-monoˡ-≤-nonNeg (<⇒≤ 0<a²) (min≤ˡ ep² eq²)))
                          (≤-trans (*-monoˡ-≤-nonNeg (<⇒≤ 0<a²) (min≤ʳ ep² eq²))
                                   (≤-respʳ-≈ (*-identityˡ eq²) (*-monoʳ-≤-nonNeg (0≤x² (E (mom q))) (<⇒≤ a²<1))))))
        where
        eq2 : 2# * (a² * min ep² eq²) ≈ a² * (2# * min ep² eq²)
        eq2 = ring-solve
      eq : (a² * (2# * min ep² eq²)) * rhs ≈ a² * ((2# * min ep² eq²) * rhs)
      eq = ring-solve

    ee-Δ²-bound : ∀ p₁ p₂ →
                  Σ Carrier λ C → (0# < C) × Σ Carrier λ δ₀ → (0# < δ₀) ×
                  (∀ pa pb → Nearₚ δ₀ pa p₁ → Nearₚ δ₀ pb p₂ → ee-dᵢⱼ pa pb ≤ C * EE-Δ² pa pb)
    ee-Δ²-bound p₁ p₂ =
      let B = E (mom p₁) + 1#
          0<B = <-respˡ-≈ (+-identityˡ 0#) (+-mono-< (proj₁ (valid p₁)) 0<1)
          C = (2# * (B * B)) * inv⁺ Q² 0<Q²
          0<C = *-pos-< (*-pos-< 0<2 (*-pos-< 0<B 0<B)) (0<inv⁺ Q² 0<Q²)
      in C , 0<C , 1# , 0<1 , λ pa pb npa _ →
        let eqB : (E (mom p₁) + 1#) - E (mom pa) ≈ 1# - (E (mom pa) - E (mom p₁))
            eqB = ring-solve
            Epa<B : E (mom pa) < B
            Epa<B = solve-< eqB (x<y⇒0<y-x (proj₂ (nearE npa)))
            Epa²≤B² : E (mom pa) * E (mom pa) ≤ B * B
            Epa²≤B² = <⇒≤ (<-trans (*-monoˡ-<-pos (proj₁ (valid pa)) Epa<B) (*-monoʳ-<-pos 0<B Epa<B))
            min≤B² : min (E (mom pa) * E (mom pa)) (E (mom pb) * E (mom pb)) ≤ B * B
            min≤B² = ≤-trans (min≤ˡ _ _) Epa²≤B²
            eqC : (2# * (B * B)) * (EE-Δ² pa pb * inv⁺ Q² 0<Q²) ≈ ((2# * (B * B)) * inv⁺ Q² 0<Q²) * EE-Δ² pa pb
            eqC = ring-solve
        in ≤-respʳ-≈ eqC
             (*-monoʳ-≤-nonNeg (*-nonNeg (EE-0≤Δ² pa pb) (<⇒≤ (0<inv⁺ Q² 0<Q²)))
               (*-monoˡ-≤-nonNeg (<⇒≤ 0<2) min≤B²))

    open GenericCollinear EE-KinematicSpace EE-EScheme EE-Kt-DistanceMeasure HC
           ee-0<dᵢB ee-dᵢⱼ-vanish ee-scale-pos ee-Δ²-bound

  EE-Kt-exactCollinearSafe : ExactCollinearSafe
  EE-Kt-exactCollinearSafe = generic-exactCollinearSafe

  EE-Kt-collinearSafe : CollinearSafe
  EE-Kt-collinearSafe = generic-collinearSafe

------------------------------------------------------------------------
-- Headline Collinear Safety Theorems for Hadron GenKt (p ∈ {1, 0, -1})
------------------------------------------------------------------------

module GenKtCollinear
  (EO     : HadMod.ElementaryOps OHF)
  (R      : Carrier)
  (0<R    : 0# < R)
  (R²<max : R * R < HadMod.ElementaryOps.Rmax² EO)
  (HC     : EvMod.HardCut OHF (HadMod.WithElementaryOps.Hadron-KinematicSpace OHF EO)) where

  open HadMod.WithElementaryOps OHF EO
  open HadronEScheme EO
  private module GK = GenKt OHF M EO
  open GK using (Exp; kt; ca; anti-kt)
  open GK.WithParams R 0<R R²<max
  open KinematicSpace Hadron-KinematicSpace

  module ForExp (exp : Exp) where
    open import Jet.Safety.Definitions
      OHF Hadron-KinematicSpace Hadron-EScheme (GenKt-DistanceMeasure exp) HC

    private
      gk-dᵢⱼ-vanish : ∀ u v → Hadron-Δ² u v ≈ 0# → genKt-dᵢⱼ exp u v ≈ 0#
      gk-dᵢⱼ-vanish u v Δ≈0 = begin
        min (ptPow exp u) (ptPow exp v) * (Hadron-Δ² u v * inv⁺ R² 0<R²)
          ≈⟨ *-congˡ (trans (*-congʳ Δ≈0) (zeroˡ _)) ⟩
        min (ptPow exp u) (ptPow exp v) * 0#
          ≈⟨ zeroʳ _ ⟩
        0#
          ∎
        where open ≈-Reasoning setoid

      gk-scale-pos : ∀ {a} (0<a : 0# < a) (a<1 : a < 1#) p q →
                     0# < genKt-dᵢⱼ exp p q → 0# < genKt-dᵢⱼ exp (scale a 0<a p) q
      gk-scale-pos {a} 0<a a<1 p q 0<dpq =
        <-respʳ-≈ (*-congˡ (*-congʳ (sym (Hadron-Δ²-scaleˡ 0<a p q))))
          (go-exp exp 0<dpq)
        where
        a² = a * a
        0<a² = *-pos-< 0<a 0<a
        a²<1 : a² < 1#
        a²<1 = <-trans (*-monoˡ-<-pos 0<a a<1) (<-respˡ-≈ (sym (*-identityʳ a)) a<1)
        rhs = Hadron-Δ² p q * inv⁺ R² 0<R²
        0≤rhs = *-nonNeg (Hadron-0≤Δ² p q) (<⇒≤ (0<inv⁺ R² 0<R²))

        pt-scale-eq : (a * px (mom p)) * (a * px (mom p)) + (a * py (mom p)) * (a * py (mom p))
                    ≈ (a * a) * (px (mom p) * px (mom p) + py (mom p) * py (mom p))
        pt-scale-eq = ring-solve

        go-exp : (e : Exp) → 0# < min (ptPow e p) (ptPow e q) * rhs →
                 0# < min (ptPow e (scale a 0<a p)) (ptPow e q) * rhs
        go-exp kt 0<d =
          <-≤-trans (*-pos-< 0<a² 0<d)
            (≤-respˡ-≈ eq (*-monoʳ-≤-nonNeg 0≤rhs min-le))
          where
          min-le : a² * min (pt² (mom p)) (pt² (mom q)) ≤ min (pt² (a ·₄ mom p)) (pt² (mom q))
          min-le = min-glb
            (≤-respʳ-≈ (sym pt-scale-eq) (*-monoˡ-≤-nonNeg (<⇒≤ 0<a²) (min≤ˡ _ _)))
            (≤-trans (*-monoˡ-≤-nonNeg (<⇒≤ 0<a²) (min≤ʳ _ _))
                     (≤-respʳ-≈ (*-identityˡ (pt² (mom q))) (*-monoʳ-≤-nonNeg (0≤pt² (mom q)) (<⇒≤ a²<1))))
          eq : (a² * min (pt² (mom p)) (pt² (mom q))) * rhs ≈ a² * (min (pt² (mom p)) (pt² (mom q)) * rhs)
          eq = ring-solve
        go-exp ca 0<d = 0<d
        go-exp anti-kt 0<d =
          <-≤-trans 0<d (*-monoʳ-≤-nonNeg 0≤rhs (min-mono-≤ inv-le ≤-refl))
          where
          pt-le : pt² (a ·₄ mom p) ≤ pt² (mom p)
          pt-le = ≤-respˡ-≈ (sym pt-scale-eq)
                    (≤-respʳ-≈ (*-identityˡ (pt² (mom p)))
                      (*-monoʳ-≤-nonNeg (0≤pt² (mom p)) (<⇒≤ a²<1)))
          inv-le : inv⁺ (pt² (mom p)) (proj₂ (valid p)) ≤ inv⁺ (pt² (a ·₄ mom p)) (proj₂ (valid (scale a 0<a p)))
          inv-le = ≯⇒≤ λ lt →
            ≤⇒≯ pt-le (0<y-x⇒x<y (<-respʳ-≈ eq-diff
              (*-pos-< (*-pos-< (proj₂ (valid p)) (proj₂ (valid (scale a 0<a p)))) (x<y⇒0<y-x lt))))
            where
            open ≈-Reasoning setoid
            ip = inv⁺ (pt² (mom p)) (proj₂ (valid p))
            iap = inv⁺ (pt² (a ·₄ mom p)) (proj₂ (valid (scale a 0<a p)))
            -- Wait: if iap < ip, then pt²(p) < pt²(a·p), contradicting pt-le!
            eq-diff-1 : ∀ x y ix iy → (x * y) * (ix - iy) ≈ y * (ix * x) - x * (iy * y)
            eq-diff-1 x y ix iy = ring-solve
            eq-diff-2 : ∀ x y → y * 1# - x * 1# ≈ y - x
            eq-diff-2 x y = ring-solve
            eq-diff : (pt² (mom p) * pt² (a ·₄ mom p)) * (ip - iap) ≈ pt² (a ·₄ mom p) - pt² (mom p)
            eq-diff = begin
              (pt² (mom p) * pt² (a ·₄ mom p)) * (ip - iap)
                ≈⟨ eq-diff-1 (pt² (mom p)) (pt² (a ·₄ mom p)) ip iap ⟩
              pt² (a ·₄ mom p) * (ip * pt² (mom p)) - pt² (mom p) * (iap * pt² (a ·₄ mom p))
                ≈⟨ +-cong (*-congˡ (inv⁺-inverseˡ _ _)) (-‿cong (*-congˡ (inv⁺-inverseˡ _ _))) ⟩
              pt² (a ·₄ mom p) * 1# - pt² (mom p) * 1#
                ≈⟨ eq-diff-2 (pt² (mom p)) (pt² (a ·₄ mom p)) ⟩
              pt² (a ·₄ mom p) - pt² (mom p)
                ∎

      gk-Δ²-bound : ∀ p₁ p₂ →
                    Σ Carrier λ C → (0# < C) × Σ Carrier λ δ₀ → (0# < δ₀) ×
                    (∀ pa pb → Nearₚ δ₀ pa p₁ → Nearₚ δ₀ pb p₂ → genKt-dᵢⱼ exp pa pb ≤ C * Hadron-Δ² pa pb)
      gk-Δ²-bound p₁ p₂ = go₁ (ptPow-cont exp p₁ 0<1)
        where
        go₁ : (Σ Carrier λ δ₀ → (0# < δ₀) × (∀ pa → Nearₚ δ₀ pa p₁ → Near 1# (ptPow exp pa) (ptPow exp p₁))) →
              Σ Carrier λ C → (0# < C) × Σ Carrier λ δ₀ → (0# < δ₀) ×
              (∀ pa pb → Nearₚ δ₀ pa p₁ → Nearₚ δ₀ pb p₂ → genKt-dᵢⱼ exp pa pb ≤ C * Hadron-Δ² pa pb)
        go₁ (δ₀ , 0<δ₀ , fpt) =
          let B = ptPow exp p₁ + 1#
              0<B = <-respˡ-≈ (+-identityˡ 0#) (+-mono-< (0<ptPow exp p₁) 0<1)
              C = B * inv⁺ R² 0<R²
              0<C = *-pos-< 0<B (0<inv⁺ R² 0<R²)
          in C , 0<C , δ₀ , 0<δ₀ , λ pa pb npa _ →
            let eqB : (ptPow exp p₁ + 1#) - ptPow exp pa ≈ 1# - (ptPow exp pa - ptPow exp p₁)
                eqB = ring-solve
                pta<B : ptPow exp pa < B
                pta<B = solve-< eqB (x<y⇒0<y-x (proj₂ (fpt pa npa)))
                min≤B : min (ptPow exp pa) (ptPow exp pb) ≤ B
                min≤B = ≤-trans (min≤ˡ _ _) (<⇒≤ pta<B)
                eqC : B * (Hadron-Δ² pa pb * inv⁺ R² 0<R²) ≈ (B * inv⁺ R² 0<R²) * Hadron-Δ² pa pb
                eqC = ring-solve
            in ≤-respʳ-≈ eqC
                 (*-monoʳ-≤-nonNeg (*-nonNeg (Hadron-0≤Δ² pa pb) (<⇒≤ (0<inv⁺ R² 0<R²))) min≤B)

      open GenericCollinear Hadron-KinematicSpace Hadron-EScheme (GenKt-DistanceMeasure exp) HC
             (0<ptPow exp) gk-dᵢⱼ-vanish gk-scale-pos gk-Δ²-bound

    GenKt-exactCollinearSafe : ExactCollinearSafe
    GenKt-exactCollinearSafe = generic-exactCollinearSafe

    GenKt-collinearSafe : CollinearSafe
    GenKt-collinearSafe = generic-collinearSafe
