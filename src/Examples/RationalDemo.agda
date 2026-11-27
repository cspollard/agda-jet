------------------------------------------------------------------------
-- Executable Rational Demo (ℚ)
--
-- Concrete test events clustered with executable e+e- kt over ℚ using
-- ℚ-decOrderedHeytingField and cluster-sound, plus a 2-jet GenericEvent
-- witness demonstrating non-vacuity of EE-Kt-isIRCSafe on multi-jet events.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

module Examples.RationalDemo where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Sum.Base using (inj₁)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; *≤*; _<_; *<*)
open import Data.Integer.Base using (+_; -_; +≤+)
open import Data.Integer.Properties using (≤-refl)
open import Data.Nat.Base as ℕ using (z≤n; s≤s)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import Algebra.OrderedHeytingField using (DecOrderedHeytingField)
open import Algebra.OrderedHeytingField.Instances.Rational
  using (ℚ-orderedHeytingField; ℚ-decOrderedHeytingField)
open import Algebra.OrderedHeytingField.Properties ℚ-orderedHeytingField
  using (0<1; half; 0<half; Near-refl; Near-mono)
open import Algebra.OrderedHeytingField.Min ℚ-orderedHeytingField
  using (module FromTri)
open import Physics.FourMomentum ℚ-orderedHeytingField
open import Physics.Kinematics.EE ℚ-orderedHeytingField
open import Jet.Recombination ℚ-orderedHeytingField
open import Jet.Event ℚ-orderedHeytingField EE-KinematicSpace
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

------------------------------------------------------------------------
-- Concrete 2-jet HardCut and GenericEvent witness (non-vacuity check)
------------------------------------------------------------------------

private
  ½ℚ : ℚ
  ½ℚ = half 1ℚ

  0<½ : 0ℚ < ½ℚ
  0<½ = 0<half 0<1

demo-HardCut : HardCut
demo-HardCut = record
  { scaleVal       = λ p → E (proj₁ p)
  ; scaleVal-cong  = E≈
  ; scaleVal-cont  = λ p 0<ε → _ , 0<ε , λ q nq → nearE nq
  ; cut            = ½ℚ
  ; 0<cut          = 0<½
  ; soft-below-cut = ½ℚ , 0<½ , λ p np →
      Data.Rational.Properties.<-respˡ-≡ (Data.Rational.Properties.+-identityʳ (E (proj₁ p)))
        (Data.Product.Base.proj₂ (nearE np))
  }
  where
  import Data.Rational.Properties
  import Data.Product.Base

open import Jet.Safety.Definitions
  ℚ-orderedHeytingField EE-KinematicSpace EE-EScheme EE-Kt-DistanceMeasure demo-HardCut
open import Jet.Theorems ℚ-orderedHeytingField
  (FromTri.fromTri (DecOrderedHeytingField.<-tri ℚ-decOrderedHeytingField))
open EEKtTheorems 1ℚ 0<1 1ℚ 0<1 demo-HardCut

-- For demo-event = [p₁, p₂]:
--   dᵢⱼ(p₁, p₂) = 2 * min(1, 1) * ((1 - (-1)) / 1) / 1 = 4
--   dᵢB(_)      = y-cut = 1
--   So with margin γ = ½, dᵢB + ½ = 3/2 ≤ 4 = dᵢⱼ(p₁, p₂),
--   E(p₁) = E(p₂) = 1 ≥ ½ + ½ = cut + γ, and dᵢⱼ ≥ ½.
demo-generic : GenericEvent ½ℚ demo-event demo-event
demo-generic = record
  { 0<γ     = 0<½
  ; trace   = g-finish abw
  ; awayCut = inj₁ (*≤* (+≤+ (s≤s z≤n)))
            ∷ inj₁ (*≤* (+≤+ (s≤s z≤n)))
            ∷ []
  ; allPos  = all-pos
  }
  where
  abw : AllBeamsWin ½ℚ demo-event
  abw _ (pick2 here here)               = *≤* (+≤+ (s≤s (s≤s (s≤s z≤n))))
  abw _ (pick2 (there here) here)       = *≤* (+≤+ (s≤s (s≤s (s≤s z≤n))))
  abw _ (pick2 here (there ()))
  abw _ (pick2 (there here) (there ()))
  abw _ (pick2 (there (there ())) _)

  all-pos : ∀ {u v r} → Pick2 u v demo-event r → ½ℚ ≤ ee-dᵢⱼ u v
  all-pos (pick2 here here)               = *≤* (+≤+ (s≤s z≤n))
  all-pos (pick2 (there here) here)       = *≤* (+≤+ (s≤s z≤n))
  all-pos (pick2 here (there ()))
  all-pos (pick2 (there here) (there ()))
  all-pos (pick2 (there (there ())) _)

demo-hardFilter : HardCut.HardFilter demo-HardCut demo-event demo-event
demo-hardFilter =
  HardCut.keep (*≤* (+≤+ (s≤s z≤n)))
    (HardCut.keep (*≤* (+≤+ (s≤s z≤n))) HardCut.[])

-- Directly instantiate EE-Kt-isIRCSafe on the 2-jet event demo-event (ε = ½)
demo-2jet-IR-δ : _
demo-2jet-IR-δ = Data.Product.Base.proj₂ EE-Kt-isIRCSafe demo-generic demo-hardFilter 0<½
  where import Data.Product.Base
