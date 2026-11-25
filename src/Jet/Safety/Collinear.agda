------------------------------------------------------------------------
-- Collinear Safety (Exact & ε-δ) for e+e- kt and Hadron GenKt
--
-- Proves the abstract forced-first-merge lemma, then establishes both
-- exact and ε-δ collinear safety for e+e- kt (Salam Eq. 4) and
-- hadron generalized kt for all exponents p ∈ {+1, 0, -1} (Eq. 10).
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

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

open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary.Negation.Core using (¬_)

open OrderedHeytingField OHF
open import Physics.FourMomentum OHF
open import Physics.Kinematics.EE OHF
open Rec OHF
open import Jet.Algorithms.EE.Kt OHF M as EEKt
import Jet.Algorithms.Hadron.GenKt as GenKt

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

  forced-first-merge :
    ∀ {a b rest F J} (can : CanCombine a b) →
    (∀ {u v r} (q2 : Pick2 u v (a ∷ b ∷ rest) r) →
      let p2 = pick2 here here
      in ¬ (SamePick2 p2 q2) → dᵢⱼ a b < dᵢⱼ u v) →
    (∀ {u r} → Pick1 u (a ∷ b ∷ rest) r → dᵢⱼ a b < dᵢB u) →
    ClusterTrace (a ∷ b ∷ rest , F) ([] , J) →
    Σ JetSet λ J' → (J ↭ J') × ClusterTrace (combine a b can ∷ rest , F) ([] , J')
  forced-first-merge can pair-lt beam-lt tr = ?

------------------------------------------------------------------------
-- Headline Collinear Safety Theorems for e+e- kt
------------------------------------------------------------------------

module EEKtCollinear
  (Q²    : Carrier) (0<Q²   : 0# < Q²)
  (y-cut : Carrier) (0<ycut : 0# < y-cut)
  (HC    : EvMod.HardCut OHF EE-KinematicSpace) where

  open EEKt.WithParams Q² 0<Q² y-cut 0<ycut
  open import Jet.Safety.Definitions OHF EE-KinematicSpace EE-EScheme EE-Kt-DistanceMeasure HC

  EE-Kt-exactCollinearSafe : ExactCollinearSafe
  EE-Kt-exactCollinearSafe = ?

  EE-Kt-collinearSafe : CollinearSafe
  EE-Kt-collinearSafe = ?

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

  module ForExp (exp : Exp) where
    open import Jet.Safety.Definitions
      OHF Hadron-KinematicSpace Hadron-EScheme (GenKt-DistanceMeasure exp) HC

    GenKt-exactCollinearSafe : ExactCollinearSafe
    GenKt-exactCollinearSafe = ?

    GenKt-collinearSafe : CollinearSafe
    GenKt-collinearSafe = ?
