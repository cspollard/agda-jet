------------------------------------------------------------------------
-- Executable Rational Demo (ℚ)
--
-- Concrete test events clustered with executable e+e- kt over ℚ using
-- ℚ-decOrderedHeytingField and cluster-sound.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

module Examples.RationalDemo where

open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; *≤*)
open import Data.Integer.Base using (+_; -_)
open import Data.Integer.Properties using (≤-refl)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import Algebra.OrderedHeytingField using (DecOrderedHeytingField)
open import Algebra.OrderedHeytingField.Instances.Rational
  using (ℚ-orderedHeytingField; ℚ-decOrderedHeytingField)
open import Algebra.OrderedHeytingField.Properties ℚ-orderedHeytingField
  using (0<1)
open import Algebra.OrderedHeytingField.Min ℚ-orderedHeytingField
  using (module FromTri)
open import Physics.FourMomentum ℚ-orderedHeytingField
open import Physics.Kinematics.EE ℚ-orderedHeytingField
open import Jet.Recombination ℚ-orderedHeytingField
open import Jet.SequentialRecombination
  ℚ-orderedHeytingField EE-KinematicSpace EE-EScheme
open import Jet.Algorithms.EE.Kt ℚ-orderedHeytingField
  (FromTri.fromTri (DecOrderedHeytingField.<-tri ℚ-decOrderedHeytingField))

open WithParams 1ℚ 0<1 1ℚ 0<1

open Executable ℚ-decOrderedHeytingField refl EE-Kt-DistanceMeasure

-- Example massless 4-momentum (1, 1, 0, 0)
p₁ : EE-Particle
p₁ = mkP4 1ℚ 1ℚ 0ℚ 0ℚ , (0<1 , *≤* ≤-refl)

-- Example massless 4-momentum (1, -1, 0, 0)
p₂ : EE-Particle
p₂ = mkP4 1ℚ (Data.Rational.Base.- 1ℚ) 0ℚ 0ℚ , (0<1 , *≤* ≤-refl)

demo-event : List EE-Particle
demo-event = p₁ ∷ p₂ ∷ []

demo-jets : List EE-Particle
demo-jets = cluster demo-event

demo-sound : Relational.ClustersTo EE-Kt-DistanceMeasure demo-event demo-jets
demo-sound = cluster-sound demo-event
