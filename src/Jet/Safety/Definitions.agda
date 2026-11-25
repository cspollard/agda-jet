------------------------------------------------------------------------
-- IRC Safety Definitions & Genericity (Salam Sect. 2.1.4 & 2.2)
--
-- Defines GenericStep, GenericTrace, GenericEvent (explicit margin γ),
-- ExactCollinearSafe, ε-δ CollinearSafe, ε-δ InfraredSafe, and IRCSafe,
-- plus uniqueness of clustering outcomes for generic traces.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Physics.Kinematics using (KinematicSpace)
open import Jet.Recombination as Rec using ()
open import Jet.Event as EvMod using ()
open import Jet.SequentialRecombination as SRMod using ()

module Jet.Safety.Definitions
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄ pℓ rℓ}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (KS  : KinematicSpace OHF pℓ)
  (RS  : Rec.Abstract.RecombinationScheme OHF KS rℓ)
  (DM  : SRMod.DistanceMeasure OHF KS RS)
  (HC  : EvMod.HardCut OHF KS) where

open import Level using (_⊔_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Negation.Core using (¬_)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open import Physics.FourMomentum OHF
open KinematicSpace KS
open Rec.Abstract.RecombinationScheme RS
open EvMod OHF KS
open HardCut HC
open SRMod OHF KS RS
open DistanceMeasure DM
open Relational DM

------------------------------------------------------------------------
-- Genericity (strictly unique minimum with margin γ > 0)
------------------------------------------------------------------------

IsStrictMinPair : Carrier → ∀ {p q active rest} →
                  Pick2 p q active rest → Set (c ⊔ pℓ ⊔ ℓ₄)
IsStrictMinPair γ {p} {q} {active} p2 =
  (∀ {u v r} (q2 : Pick2 u v active r) → ¬ SamePick2 p2 q2 → dᵢⱼ p q + γ ≤ dᵢⱼ u v) ×
  (∀ {u r} → Pick1 u active r → dᵢⱼ p q + γ ≤ dᵢB u)

IsStrictMinBeam : Carrier → ∀ {p active rest} →
                  Pick1 p active rest → Set (c ⊔ pℓ ⊔ ℓ₄)
IsStrictMinBeam γ {p} {active} p1 =
  (∀ {u v r} → Pick2 u v active r → dᵢB p + γ ≤ dᵢⱼ u v) ×
  (∀ {u r} (q1 : Pick1 u active r) → ¬ SamePick1 p1 q1 → dᵢB p + γ ≤ dᵢB u)

data GenericStep (γ : Carrier) : ClusterState → ClusterState → Set (c ⊔ pℓ ⊔ rℓ ⊔ ℓ₄) where
  g-merge : ∀ {p q active rest finished}
            (p2      : Pick2 p q active rest)
            (min-ok  : IsMinDist (dᵢⱼ p q) active)
            (strict  : IsStrictMinPair γ p2)
            (can     : CanCombine p q) →
            GenericStep γ (active , finished) (combine p q can ∷ rest , finished)
  g-beam  : ∀ {p active rest finished}
            (p1      : Pick1 p active rest)
            (min-ok  : IsMinDist (dᵢB p) active)
            (strict  : IsStrictMinBeam γ p1) →
            GenericStep γ (active , finished) (rest , p ∷ finished)

data GenericTrace (γ : Carrier) : ClusterState → ClusterState → Set (c ⊔ pℓ ⊔ rℓ ⊔ ℓ₄) where
  g-done : ∀ {s} → GenericTrace γ s s
  g-step : ∀ {s₁ s₂ s₃} → GenericStep γ s₁ s₂ → GenericTrace γ s₂ s₃ → GenericTrace γ s₁ s₃

record GenericEvent (γ : Carrier) (E : Event) (J : JetSet) : Set (c ⊔ pℓ ⊔ rℓ ⊔ ℓ₃ ⊔ ℓ₄) where
  field
    0<γ      : 0# < γ
    trace    : GenericTrace γ (E , []) ([] , J)
    awayCut  : All (AwayFromCut γ) J

GenericTrace-forget : ∀ {γ s₁ s₂} → GenericTrace γ s₁ s₂ → ClusterTrace s₁ s₂
GenericTrace-forget g-done = done
GenericTrace-forget (g-step (g-merge p2 m _ can) tr) =
  step (merge p2 m can) (GenericTrace-forget tr)
GenericTrace-forget (g-step (g-beam p1 m _) tr) =
  step (beam p1 m) (GenericTrace-forget tr)

-- Headline: any generic trace has a unique outcome up to permutation
GenericTrace-unique : ∀ {γ A F J₁ J₂} →
                      0# < γ →
                      GenericTrace γ (A , F) ([] , J₁) →
                      ClusterTrace (A , F) ([] , J₂) →
                      J₁ ↭ J₂
GenericTrace-unique 0<γ gtr tr = ?

------------------------------------------------------------------------
-- Exact and ε-δ Collinear Safety
------------------------------------------------------------------------

-- Exact collinear safety: splitting a massless particle p into α p and (1 - α) p
ExactCollinearSafe : Set (c ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄ ⊔ pℓ ⊔ rℓ)
ExactCollinearSafe =
  ∀ {γ E J H p rest} →
  GenericEvent γ E J →
  HardFilter J H →
  Pick1 p E rest →
  IsMassless (mom p) →
  ∀ (α : Carrier) (0<α : 0# < α) (α<1 : α < 1#) →
  let p₁ = scale α 0<α p
      p₂ = scale (1# - α) (x<y⇒0<y-x α<1) p
  in ∀ {J' H'} →
     ClustersTo (p₁ ∷ p₂ ∷ rest) J' →
     HardFilter J' H' →
     H ↭ H'

-- ε-δ collinear safety: splitting a massless particle p into (pa, pb) with
-- pa + pb near p and Δ²(pa, pb) < δ
CollinearSafe : Set (c ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄ ⊔ pℓ ⊔ rℓ)
CollinearSafe =
  ∀ {γ E J H p rest} →
  GenericEvent γ E J →
  HardFilter J H →
  Pick1 p E rest →
  IsMassless (mom p) →
  ∀ (α : Carrier) (0<α : 0# < α) (α<1 : α < 1#) →
  ∀ {ε} → 0# < ε →
  Σ Carrier λ δ →
    (0# < δ) ×
    (∀ (pa pb : Particle) (can : CanCombine pa pb) →
      Nearₚ δ pa (scale α 0<α p) →
      Nearₚ δ pb (scale (1# - α) (x<y⇒0<y-x α<1) p) →
      Nearₚ δ (combine pa pb can) p →
      Δ² pa pb < δ →
      ∀ {J' H'} →
      ClustersTo (pa ∷ pb ∷ rest) J' →
      HardFilter J' H' →
      JetSetsNear ε H H')

------------------------------------------------------------------------
-- ε-δ Multi-Emission Infrared Safety & Combined IRC Safety
------------------------------------------------------------------------

InfraredSafe : Set (c ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄ ⊔ pℓ ⊔ rℓ)
InfraredSafe =
  ∀ {γ E J H} →
  GenericEvent γ E J →
  HardFilter J H →
  ∀ {ε} → 0# < ε →
  Σ Carrier λ δ →
    (0# < δ) ×
    (∀ (S : List Particle) →
      IsSoftList δ S →
      ∀ {J' H'} →
      ClustersTo (E ++ S) J' →
      HardFilter J' H' →
      JetSetsNear ε H H')

IRCSafe : Set (c ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄ ⊔ pℓ ⊔ rℓ)
IRCSafe = CollinearSafe × InfraredSafe
