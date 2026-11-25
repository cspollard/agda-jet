------------------------------------------------------------------------
-- Sequential Recombination Engine
--
-- Defines DistanceMeasure, Pick1/Pick2 selection witnesses, relational
-- ClusterStep and ClusterTrace (over OrderedHeytingField), and the
-- executable clustering algorithm + soundness proof (over
-- DecOrderedHeytingField).
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField
  using (OrderedHeytingField; DecOrderedHeytingField)
open import Physics.Kinematics using (KinematicSpace)
open import Jet.Recombination as Rec using ()

module Jet.SequentialRecombination
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄ pℓ rℓ}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (KS  : KinematicSpace OHF pℓ)
  (RS  : Rec.Abstract.RecombinationScheme OHF KS rℓ) where

open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base as ℕ using (ℕ; suc; _<ᵇ_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Relation.Nullary.Negation.Core using (¬_)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open KinematicSpace KS
open Rec.Abstract.RecombinationScheme RS
open import Jet.Event OHF KS

------------------------------------------------------------------------
-- Element selection witnesses (Pick1 and Pick2)
------------------------------------------------------------------------

data Pick1 {a} {A : Set a} : A → List A → List A → Set a where
  here  : ∀ {x xs} → Pick1 x (x ∷ xs) xs
  there : ∀ {x y xs ys} → Pick1 x xs ys → Pick1 x (y ∷ xs) (y ∷ ys)

data Pick2 {a} {A : Set a} : A → A → List A → List A → Set a where
  pick2 : ∀ {x y xs ys zs} → Pick1 x xs ys → Pick1 y ys zs → Pick2 x y xs zs

pos1 : ∀ {a} {A : Set a} {x xs rest} → Pick1 {a} {A} x xs rest → ℕ
pos1 here      = ℕ.zero
pos1 (there p) = suc (pos1 p)

liftPos : ℕ → ℕ → ℕ
liftPos i k = if k <ᵇ i then k else suc k

pos2 : ∀ {a} {A : Set a} {x y xs rest} → Pick2 {a} {A} x y xs rest → ℕ × ℕ
pos2 (pick2 p₁ p₂) = pos1 p₁ , liftPos (pos1 p₁) (pos1 p₂)

SamePick1 : ∀ {a} {A : Set a} {x y xs r₁ r₂} →
            Pick1 {a} {A} x xs r₁ → Pick1 {a} {A} y xs r₂ → Set
SamePick1 p₁ p₂ = pos1 p₁ ≡ pos1 p₂

SamePick2 : ∀ {a} {A : Set a} {x₁ y₁ x₂ y₂ xs r₁ r₂} →
            Pick2 {a} {A} x₁ y₁ xs r₁ → Pick2 {a} {A} x₂ y₂ xs r₂ → Set
SamePick2 p q =
  let (i₁ , j₁) = pos2 p
      (i₂ , j₂) = pos2 q
  in (i₁ ≡ i₂ × j₁ ≡ j₂) ⊎ (i₁ ≡ j₂ × j₁ ≡ i₂)

------------------------------------------------------------------------
-- Abstract Distance Measure
------------------------------------------------------------------------

record DistanceMeasure : Set (lsuc (c ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄ ⊔ pℓ ⊔ rℓ)) where
  field
    dᵢⱼ      : Particle → Particle → Carrier
    dᵢⱼ-cong : ∀ {p₁ p₂ q₁ q₂} → p₁ ≈ₚ p₂ → q₁ ≈ₚ q₂ → dᵢⱼ p₁ q₁ ≈ dᵢⱼ p₂ q₂
    dᵢⱼ-sym  : ∀ p q → dᵢⱼ p q ≈ dᵢⱼ q p
    0≤dᵢⱼ    : ∀ p q → 0# ≤ dᵢⱼ p q
    dᵢⱼ-cont : ∀ p q {ε} → 0# < ε →
               Σ Carrier λ δ →
                 (0# < δ) ×
                 (∀ p' q' → Nearₚ δ p' p → Nearₚ δ q' q → Near ε (dᵢⱼ p' q') (dᵢⱼ p q))

    dᵢB      : Particle → Carrier
    dᵢB-cong : ∀ {p q} → p ≈ₚ q → dᵢB p ≈ dᵢB q
    0≤dᵢB    : ∀ p → 0# ≤ dᵢB p
    dᵢB-cont : ∀ p {ε} → 0# < ε →
               Σ Carrier λ δ →
                 (0# < δ) ×
                 (∀ p' → Nearₚ δ p' p → Near ε (dᵢB p') (dᵢB p))

    merge-valid : ∀ p q → dᵢⱼ p q ≤ dᵢB p → dᵢⱼ p q ≤ dᵢB q → CanCombine p q

------------------------------------------------------------------------
-- Relational Clustering Semantics
------------------------------------------------------------------------

ClusterState : Set (c ⊔ pℓ)
ClusterState = List Particle × List Particle

module Relational (DM : DistanceMeasure) where
  open DistanceMeasure DM

  IsMinDist : Carrier → List Particle → Set (c ⊔ pℓ ⊔ ℓ₄)
  IsMinDist d active =
    (∀ {u v rest} → Pick2 u v active rest → d ≤ dᵢⱼ u v) ×
    (∀ {u rest}   → Pick1 u active rest   → d ≤ dᵢB u)

  data ClusterStep : ClusterState → ClusterState → Set (c ⊔ pℓ ⊔ rℓ ⊔ ℓ₄) where
    merge : ∀ {p q active rest finished}
            (p2     : Pick2 p q active rest)
            (min-ok : IsMinDist (dᵢⱼ p q) active)
            (can    : CanCombine p q) →
            ClusterStep (active , finished) (combine p q can ∷ rest , finished)
    beam  : ∀ {p active rest finished}
            (p1     : Pick1 p active rest)
            (min-ok : IsMinDist (dᵢB p) active) →
            ClusterStep (active , finished) (rest , p ∷ finished)

  data ClusterTrace : ClusterState → ClusterState → Set (c ⊔ pℓ ⊔ rℓ ⊔ ℓ₄) where
    done : ∀ {s} → ClusterTrace s s
    step : ∀ {s₁ s₂ s₃} → ClusterStep s₁ s₂ → ClusterTrace s₂ s₃ → ClusterTrace s₁ s₃

  ClustersTo : Event → JetSet → Set (c ⊔ pℓ ⊔ rℓ ⊔ ℓ₄)
  ClustersTo E J = ClusterTrace (E , []) ([] , J)

  ClusterStep-length : ∀ {A F A' F'} →
                       ClusterStep (A , F) (A' , F') →
                       suc (length A') ≡ length A
  ClusterStep-length st = ?

  ClusterTrace-perm : ∀ {E₁ E₂ J₁} →
                      E₁ ↭ E₂ → ClustersTo E₁ J₁ →
                      Σ JetSet λ J₂ → (J₁ ↭ J₂) × ClustersTo E₂ J₂
  ClusterTrace-perm perm tr = ?

------------------------------------------------------------------------
-- Executable Clustering over DecOrderedHeytingField
------------------------------------------------------------------------

module Executable
  (DOHF : DecOrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (eqOHF : DecOrderedHeytingField.orderedHeytingField DOHF ≡ OHF)
  (DM : DistanceMeasure) where

  open Relational DM

  cluster : Event → JetSet
  cluster E = ?

  cluster-sound : ∀ E → ClustersTo E (cluster E)
  cluster-sound E = ?
