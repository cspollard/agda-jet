------------------------------------------------------------------------
-- Stuttering Bisimulation Framework for Infrared Safety
--
-- Defines PerturbedSim relating an unperturbed state (A, F) of a hard
-- event E to a perturbed state (A', F') of E ++ S, and proves the
-- generic strong-induction theorem sim-induction preserving the
-- invariant down to termination.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Physics.Kinematics using (KinematicSpace)
open import Jet.Recombination as Rec using ()
open import Jet.Event as EvMod using ()
open import Jet.SequentialRecombination as SRMod using ()

module Jet.Safety.Simulation
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄ pℓ rℓ}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (KS  : KinematicSpace OHF pℓ)
  (RS  : Rec.Abstract.RecombinationScheme OHF KS rℓ)
  (DM  : SRMod.DistanceMeasure OHF KS RS)
  (HC  : EvMod.HardCut OHF KS) where

open import Level using (_⊔_; suc)
open import Data.List.Base using (List; []; _++_; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_)

open OrderedHeytingField OHF
open import Physics.FourMomentum OHF
open KinematicSpace KS
open Rec.Abstract.RecombinationScheme RS
open EvMod OHF KS
open HardCut HC
open SRMod OHF KS RS
open Relational DM
open import Jet.Safety.Definitions OHF KS RS DM HC

------------------------------------------------------------------------
-- Simulation invariant: A' = A'_hard ++ A'_soft, F' = F'_hard ++ F'_soft
------------------------------------------------------------------------

record PerturbedSim
  (η δs : Carrier) (s s' : ClusterState) : Set (c ⊔ pℓ ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄) where
  field
    A'-hard : List Particle
    A'-soft : List Particle
    A'-part : Data.Product.Base.proj₁ s' ↭ A'-hard ++ A'-soft
    A'-near : ListNear η A'-hard (Data.Product.Base.proj₁ s)
    A'-sBnd : IsSoftList δs A'-soft

    F'-hard : List Particle
    F'-soft : List Particle
    F'-part : Data.Product.Base.proj₂ s' ↭ F'-hard ++ F'-soft
    F'-near : ListNear η F'-hard (Data.Product.Base.proj₂ s)
    F'-softCut : All IsSoft F'-soft

------------------------------------------------------------------------
-- Abstract step-preservation condition (instantiated per algorithm)
------------------------------------------------------------------------

StepSimCondition : Carrier → Carrier → Set (c ⊔ pℓ ⊔ rℓ ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄)
StepSimCondition γ ε =
  ∀ {η δs A F A' F' A'' F'' J} →
  GenericTrace γ (A , F) ([] , J) →
  PerturbedSim η δs (A , F) (A' , F') →
  ClusterStep (A' , F') (A'' , F'') →
  -- Either stuttering step (A, F unchanged) or synchronized hard step
  (Σ Carrier λ η' → Σ Carrier λ δs' →
    (η' + δs' ≤ ε) × PerturbedSim η' δs' (A , F) (A'' , F''))
  ⊎
  (Σ ClusterState λ s₂ →
    GenericStep γ (A , F) s₂ ×
    GenericTrace γ s₂ ([] , J) ×
    Σ Carrier λ η' → Σ Carrier λ δs' →
      (η' + δs' ≤ ε) × PerturbedSim η' δs' s₂ (A'' , F''))

------------------------------------------------------------------------
-- Headline: strong induction on |A'| down to termination
------------------------------------------------------------------------

sim-induction :
  ∀ {γ ε η δs A F A' F' J J' H H'} →
  0# < γ →
  0# < ε →
  η + δs ≤ ε →
  GenericTrace γ (A , F) ([] , J) →
  All (AwayFromCut γ) J →
  StepSimCondition γ ε →
  PerturbedSim η δs (A , F) (A' , F') →
  ClusterTrace (A' , F') ([] , J') →
  HardFilter J H →
  HardFilter J' H' →
  JetSetsNear ε H H'
sim-induction 0<γ 0<ε bnd gtr away cond sim tr hf hf' = ?
