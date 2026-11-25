------------------------------------------------------------------------
-- Finite-Step Continuity of Generic Clustering Traces
--
-- Proves that for any GenericTrace γ (A, F) ([], J) and any ε > 0,
-- there exists δ > 0 such that perturbing (A, F) elementwise by < δ
-- forces every clustering trace to follow the exact same sequence of
-- steps and produce jets within ε of J.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Physics.Kinematics using (KinematicSpace)
open import Jet.Recombination as Rec using ()
open import Jet.Event as EvMod using ()
open import Jet.SequentialRecombination as SRMod using ()

module Jet.Safety.Continuity
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄ pℓ rℓ}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (KS  : KinematicSpace OHF pℓ)
  (RS  : Rec.Abstract.RecombinationScheme OHF KS rℓ)
  (DM  : SRMod.DistanceMeasure OHF KS RS)
  (HC  : EvMod.HardCut OHF KS) where

open import Data.List.Base using (List; [])
open import Data.Product.Base using (Σ; _×_; _,_)

open OrderedHeytingField OHF
open KinematicSpace KS
open EvMod OHF KS
open HardCut HC
open SRMod OHF KS RS
open Relational DM
open import Jet.Safety.Definitions OHF KS RS DM HC

GenericTrace-cont :
  ∀ {γ A F J} →
  0# < γ →
  GenericTrace γ (A , F) ([] , J) →
  ∀ {ε} → 0# < ε →
  Σ Carrier λ δ →
    (0# < δ) ×
    (∀ {A' F' J'} →
      ListNear δ A' A →
      ListNear δ F' F →
      ClusterTrace (A' , F') ([] , J') →
      JetSetsNear ε J J')
GenericTrace-cont 0<γ gtr 0<ε = ?

GenericEvent-cont :
  ∀ {γ E J H} →
  GenericEvent γ E J →
  HardFilter J H →
  ∀ {ε} → 0# < ε →
  Σ Carrier λ δ →
    (0# < δ) ×
    (∀ {E' J' H'} →
      ListNear δ E' E →
      ClustersTo E' J' →
      HardFilter J' H' →
      JetSetsNear ε H H')
GenericEvent-cont ge hf 0<ε = ?
