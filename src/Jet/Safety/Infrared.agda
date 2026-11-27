------------------------------------------------------------------------
-- Multi-Emission Infrared Safety for e+e- kt and Hadron GenKt
--
-- Proves ε-δ multi-emission infrared safety using the PerturbedSim
-- stuttering-bisimulation framework for:
--   1. e+e- kt (Durham)
--   2. Hadron inclusive kt (p = +1)
--   3. Hadron Cambridge/Aachen (p = 0)
--   4. Hadron anti-kt (p = -1)
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Algebra.OrderedHeytingField.Min as MinMod using ()
open import Physics.Kinematics.Hadron as HadMod using ()
open import Jet.Event as EvMod using ()

module Jet.Safety.Infrared
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (M   : MinMod.HasMin OHF) where

open import Data.Product.Base using (proj₁)

open OrderedHeytingField OHF
open import Physics.Kinematics OHF
open import Physics.Kinematics.EE OHF
open import Jet.Recombination OHF
open import Jet.Algorithms.EE.Kt OHF M as EEKt
import Jet.Algorithms.Hadron.GenKt as GenKt
import Jet.Safety.Simulation as SimMod

------------------------------------------------------------------------
-- e+e- kt Infrared Safety
------------------------------------------------------------------------

module EEKtInfrared
  (Q²    : Carrier) (0<Q²   : 0# < Q²)
  (y-cut : Carrier) (0<ycut : 0# < y-cut)
  (HC    : EvMod.HardCut OHF EE-KinematicSpace) where

  open EEKt.WithParams Q² 0<Q² y-cut 0<ycut
  open import Jet.Safety.Definitions OHF EE-KinematicSpace EE-EScheme EE-Kt-DistanceMeasure HC

  EE-Kt-infraredSafe : InfraredSafe
  EE-Kt-infraredSafe =
    SimMod.WithPhysical.generic-infraredSafe
      OHF EE-KinematicSpace EE-EScheme EE-Kt-DistanceMeasure HC
      (KinematicSpace.valid EE-KinematicSpace)

------------------------------------------------------------------------
-- Hadron Generalized kt Infrared Safety (p = +1, 0, -1)
------------------------------------------------------------------------

module GenKtInfrared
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
      OHF Hadron-KinematicSpace Hadron-EScheme (GenKt-DistanceMeasure exp) HC public

    opaque
      GenKt-exp-infraredSafe : InfraredSafe
      GenKt-exp-infraredSafe =
        SimMod.WithPhysical.generic-infraredSafe
          OHF Hadron-KinematicSpace Hadron-EScheme (GenKt-DistanceMeasure exp) HC
          (λ p → proj₁ (KinematicSpace.valid Hadron-KinematicSpace p))

  GenKt-kt-infraredSafe : ForExp.InfraredSafe kt
  GenKt-kt-infraredSafe = ForExp.GenKt-exp-infraredSafe kt

  GenKt-ca-infraredSafe : ForExp.InfraredSafe ca
  GenKt-ca-infraredSafe = ForExp.GenKt-exp-infraredSafe ca

  GenKt-anti-kt-infraredSafe : ForExp.InfraredSafe anti-kt
  GenKt-anti-kt-infraredSafe = ForExp.GenKt-exp-infraredSafe anti-kt

  GenKt-infraredSafe : (exp : Exp) → ForExp.InfraredSafe exp
  GenKt-infraredSafe kt      = GenKt-kt-infraredSafe
  GenKt-infraredSafe ca      = GenKt-ca-infraredSafe
  GenKt-infraredSafe anti-kt = GenKt-anti-kt-infraredSafe
