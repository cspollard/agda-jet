------------------------------------------------------------------------
-- Top-Level IRC Safety Theorems
--
-- Combines collinear and multi-emission infrared safety into the
-- headline IRCSafe theorems for e+e- kt (Durham) and hadron collider
-- generalized kt across all three exponents (kt, C/A, anti-kt).
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Algebra.OrderedHeytingField.Min as MinMod using ()
open import Physics.Kinematics.Hadron as HadMod using ()
open import Jet.Event as EvMod using ()

module Jet.Theorems
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (M   : MinMod.HasMin OHF) where

open import Data.Product.Base using (_,_)

open OrderedHeytingField OHF
open import Physics.Kinematics.EE OHF
open import Jet.Recombination OHF
open import Jet.Algorithms.EE.Kt OHF M as EEKt
import Jet.Algorithms.Hadron.GenKt as GenKt
open import Jet.Safety.Collinear OHF M as Coll
open import Jet.Safety.Infrared OHF M as IR

module EEKtTheorems
  (Q²    : Carrier) (0<Q²   : 0# < Q²)
  (y-cut : Carrier) (0<ycut : 0# < y-cut)
  (HC    : EvMod.HardCut OHF EE-KinematicSpace) where

  open EEKt.WithParams Q² 0<Q² y-cut 0<ycut
  open import Jet.Safety.Definitions OHF EE-KinematicSpace EE-EScheme EE-Kt-DistanceMeasure HC
  open Coll.EEKtCollinear Q² 0<Q² y-cut 0<ycut HC
  open IR.EEKtInfrared Q² 0<Q² y-cut 0<ycut HC

  EE-Kt-isIRCSafe : IRCSafe
  EE-Kt-isIRCSafe = EE-Kt-collinearSafe , EE-Kt-infraredSafe

module GenKtTheorems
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
  open Coll.GenKtCollinear EO R 0<R R²<max HC
  open IR.GenKtInfrared EO R 0<R R²<max HC

  GenKt-isIRCSafe : (exp : Exp) → IR.GenKtInfrared.ForExp.IRCSafe EO R 0<R R²<max HC exp
  GenKt-isIRCSafe exp =
    Coll.GenKtCollinear.ForExp.GenKt-collinearSafe EO R 0<R R²<max HC exp ,
    GenKt-infraredSafe exp
