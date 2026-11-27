------------------------------------------------------------------------
-- IRC Safety Definitions & Genericity (Salam Sect. 2.1.4 & 2.2)
--
-- Defines GenericStep, GenericTrace, GenericEvent (explicit margin γ),
-- ExactCollinearSafe, ε-δ CollinearSafe, ε-δ InfraredSafe, and IRCSafe,
-- plus uniqueness of clustering outcomes for generic traces.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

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
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base as ℕ using (ℕ; suc; _<ᵇ_)
open import Data.Nat.Properties as ℕP using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; _×-dec_; _⊎-dec_)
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
-- Pick1 / Pick2 position-equality helpers
------------------------------------------------------------------------

SamePick1? : ∀ {a} {A : Set a} {x y xs r₁ r₂}
             (p₁ : Pick1 {a} {A} x xs r₁) (p₂ : Pick1 {a} {A} y xs r₂) →
             Dec (SamePick1 p₁ p₂)
SamePick1? p₁ p₂ = pos1 p₁ ≟ pos1 p₂

SamePick2? : ∀ {a} {A : Set a} {x₁ y₁ x₂ y₂ xs r₁ r₂}
             (p : Pick2 {a} {A} x₁ y₁ xs r₁) (q : Pick2 {a} {A} x₂ y₂ xs r₂) →
             Dec (SamePick2 p q)
SamePick2? p q =
  let (i₁ , j₁) = pos2 p
      (i₂ , j₂) = pos2 q
  in ((i₁ ≟ i₂) ×-dec (j₁ ≟ j₂)) ⊎-dec ((i₁ ≟ j₂) ×-dec (j₁ ≟ i₂))

private
  suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-inj ≡.refl = ≡.refl

  liftPos-suc : ∀ i k → liftPos (suc i) (suc k) ≡ suc (liftPos i k)
  liftPos-suc i k with k <ᵇ i
  ... | true  = ≡.refl
  ... | false = ≡.refl

SamePick1-eq : ∀ {a} {A : Set a} {x y xs r₁ r₂}
               (p₁ : Pick1 {a} {A} x xs r₁) (p₂ : Pick1 {a} {A} y xs r₂) →
               SamePick1 p₁ p₂ → (x ≡ y) × (r₁ ≡ r₂)
SamePick1-eq here       here       _  = ≡.refl , ≡.refl
SamePick1-eq here       (there _)  ()
SamePick1-eq (there _)  here       ()
SamePick1-eq (there p₁) (there p₂) eq =
  let (xy , rr) = SamePick1-eq p₁ p₂ (suc-inj eq)
  in xy , cong (_ ∷_) rr

SamePick2-eq : ∀ {a} {A : Set a} {x₁ y₁ x₂ y₂ xs r₁ r₂}
               (p : Pick2 {a} {A} x₁ y₁ xs r₁) (q : Pick2 {a} {A} x₂ y₂ xs r₂) →
               SamePick2 p q →
               ((x₁ ≡ x₂ × y₁ ≡ y₂) ⊎ (x₁ ≡ y₂ × y₁ ≡ x₂)) × (r₁ ≡ r₂)
SamePick2-eq (pick2 here p₂) (pick2 here q₂) (inj₁ (_ , j≡)) =
  let (yy , rr) = SamePick1-eq p₂ q₂ (suc-inj j≡)
  in inj₁ (≡.refl , yy) , rr
SamePick2-eq (pick2 here _) (pick2 here _) (inj₂ (() , _))
SamePick2-eq (pick2 here _) (pick2 (there _) here) (inj₁ (() , _))
SamePick2-eq (pick2 here p₂) (pick2 (there q₁) here) (inj₂ (_ , j≡)) =
  let (yx , rr) = SamePick1-eq p₂ q₁ (suc-inj j≡)
  in inj₂ (≡.refl , yx) , rr
SamePick2-eq (pick2 here _) (pick2 (there _) (there _)) (inj₁ (() , _))
SamePick2-eq (pick2 here _) (pick2 (there q₁) (there q₂)) (inj₂ (eq , _))
  rewrite liftPos-suc (pos1 q₁) (pos1 q₂) = ⊥-elim (aux eq)
  where aux : ∀ {n} → ℕ.zero ≡ suc n → _
        aux ()
SamePick2-eq (pick2 (there _) here) (pick2 here _) (inj₁ (() , _))
SamePick2-eq (pick2 (there p₁) here) (pick2 here q₂) (inj₂ (i≡ , _)) =
  let (xy , rr) = SamePick1-eq p₁ q₂ (suc-inj i≡)
  in inj₂ (xy , ≡.refl) , rr
SamePick2-eq (pick2 (there p₁) here) (pick2 (there q₁) here) (inj₁ (i≡ , _)) =
  let (xx , rr) = SamePick1-eq p₁ q₁ (suc-inj i≡)
  in inj₁ (xx , ≡.refl) , rr
SamePick2-eq (pick2 (there _) here) (pick2 (there _) here) (inj₂ (() , _))
SamePick2-eq (pick2 (there _) here) (pick2 (there q₁) (there q₂)) (inj₁ (_ , eq))
  rewrite liftPos-suc (pos1 q₁) (pos1 q₂) = ⊥-elim (aux eq)
  where aux : ∀ {n} → ℕ.zero ≡ suc n → _
        aux ()
SamePick2-eq (pick2 (there _) here) (pick2 (there _) (there _)) (inj₂ (_ , ()))
SamePick2-eq (pick2 (there _) (there _)) (pick2 here _) (inj₁ (() , _))
SamePick2-eq (pick2 (there p₁) (there p₂)) (pick2 here _) (inj₂ (_ , eq))
  rewrite liftPos-suc (pos1 p₁) (pos1 p₂) = ⊥-elim (aux eq)
  where aux : ∀ {n} → suc n ≡ ℕ.zero → _
        aux ()
SamePick2-eq (pick2 (there p₁) (there p₂)) (pick2 (there _) here) (inj₁ (_ , eq))
  rewrite liftPos-suc (pos1 p₁) (pos1 p₂) = ⊥-elim (aux eq)
  where aux : ∀ {n} → suc n ≡ ℕ.zero → _
        aux ()
SamePick2-eq (pick2 (there _) (there _)) (pick2 (there _) here) (inj₂ (() , _))
SamePick2-eq (pick2 (there p₁) (there p₂)) (pick2 (there q₁) (there q₂)) eq
  rewrite liftPos-suc (pos1 p₁) (pos1 p₂) | liftPos-suc (pos1 q₁) (pos1 q₂) =
  let eq' : SamePick2 (pick2 p₁ p₂) (pick2 q₁ q₂)
      eq' = case-sum eq
      (xy , rr) = SamePick2-eq (pick2 p₁ p₂) (pick2 q₁ q₂) eq'
  in xy , cong (_ ∷_) rr
  where
  case-sum : ∀ {a b c d} →
             (suc a ≡ suc c × suc b ≡ suc d) ⊎ (suc a ≡ suc d × suc b ≡ suc c) →
             (a ≡ c × b ≡ d) ⊎ (a ≡ d × b ≡ c)
  case-sum (inj₁ (p , q)) = inj₁ (suc-inj p , suc-inj q)
  case-sum (inj₂ (p , q)) = inj₂ (suc-inj p , suc-inj q)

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

-- Every active particle's beam distance is at least γ below every active pair distance.
-- Used for order-independent final beam promotion (essential for constant-dᵢB algorithms
-- such as e+e- kt and Hadron Cambridge/Aachen on multi-jet events).
AllBeamsWin : Carrier → List Particle → Set (c ⊔ pℓ ⊔ ℓ₄)
AllBeamsWin γ active =
  ∀ {p r₁ u v r₂} → Pick1 p active r₁ → Pick2 u v active r₂ → dᵢB p + γ ≤ dᵢⱼ u v

Pick1-lift-sub : ∀ {a} {A : Set a} {x u xs ys zs} →
                 Pick1 {a} {A} x xs ys → Pick1 {a} {A} u ys zs →
                 Σ (List A) λ zs' → Pick1 u xs zs' × Pick1 x zs' zs
Pick1-lift-sub here       p         = _ , there p , here
Pick1-lift-sub (there q)  here      = _ , here , q
Pick1-lift-sub (there q)  (there p) =
  let (zs' , p' , q') = Pick1-lift-sub q p
  in _ , there p' , there q'

Pick2-lift : ∀ {a} {A : Set a} {x u v xs ys zs} →
             Pick1 {a} {A} x xs ys → Pick2 {a} {A} u v ys zs →
             Σ (List A) (Pick2 u v xs)
Pick2-lift q1 (pick2 p1 p2) =
  let (_ , p1' , q1') = Pick1-lift-sub q1 p1
      (r' , p2')      = Pick1-lift q1' p2
  in r' , pick2 p1' p2'

AllBeamsWin-step : ∀ {γ x active rest} →
                   Pick1 x active rest → AllBeamsWin γ active → AllBeamsWin γ rest
AllBeamsWin-step q1 abw p1 p2 =
  abw (proj₂ (Pick1-lift q1 p1)) (proj₂ (Pick2-lift q1 p2))

cons-++-↭ : ∀ (xs : List Particle) (y : Particle) (ys : List Particle) →
            (y ∷ (xs ++ ys)) ↭ (xs ++ (y ∷ ys))
cons-++-↭ []       y ys = ↭-refl
cons-++-↭ (x ∷ xs) y ys = ↭-trans (↭-swap y x ↭-refl) (↭-prep x (cons-++-↭ xs y ys))

Pick1-++-↭ : ∀ {x active rest} (F : List Particle) →
             Pick1 x active rest → (active ++ F) ↭ (rest ++ (x ∷ F))
Pick1-++-↭ F here      = cons-++-↭ _ _ F
Pick1-++-↭ F (there p) = ↭-prep _ (Pick1-++-↭ F p)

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
  g-done   : ∀ {s} → GenericTrace γ s s
  g-finish : ∀ {active finished} → AllBeamsWin γ active →
             GenericTrace γ (active , finished) ([] , active ++ finished)
  g-step   : ∀ {s₁ s₂ s₃} → GenericStep γ s₁ s₂ → GenericTrace γ s₂ s₃ → GenericTrace γ s₁ s₃

record GenericEvent (γ : Carrier) (E : Event) (J : JetSet) : Set (c ⊔ pℓ ⊔ rℓ ⊔ ℓ₃ ⊔ ℓ₄) where
  field
    0<γ      : 0# < γ
    trace    : GenericTrace γ (E , []) ([] , J)
    awayCut  : All (AwayFromCut γ) J
    allPos   : ∀ {u v r} → Pick2 u v E r → γ ≤ dᵢⱼ u v

private
  contra-gap : ∀ {γ x y} → 0# < γ → x + γ ≤ y → y ≤ x → ∀ {a} {A : Set a} → A
  contra-gap {γ} {x} 0<γ x+γ≤y y≤x =
    ⊥-elim (≤⇒≯ (≤-trans x+γ≤y y≤x) (<-respˡ-≈ (+-identityʳ x) (+-monoˡ-< x 0<γ)))

  finish-unique : ∀ {γ A F J₂} →
                  0# < γ →
                  AllBeamsWin γ A →
                  ClusterTrace (A , F) ([] , J₂) →
                  (A ++ F) ↭ J₂
  finish-unique _   _   done = ↭-refl
  finish-unique 0<γ abw (step (merge q2@(pick2 p1 _) (_ , mq-beam) _) _) =
    contra-gap 0<γ (abw p1 q2) (mq-beam p1)
  finish-unique 0<γ abw (step (beam q1 _) tr) =
    ↭-trans (Pick1-++-↭ _ q1) (finish-unique 0<γ (AllBeamsWin-step q1 abw) tr)

-- Any generic trace has a unique outcome up to permutation
GenericTrace-unique : ∀ {γ A F J₁ J₂} →
                      0# < γ →
                      GenericTrace γ (A , F) ([] , J₁) →
                      ClusterTrace (A , F) ([] , J₂) →
                      J₁ ↭ J₂
GenericTrace-unique _ g-done done = ↭-refl
GenericTrace-unique _ g-done (step (merge (pick2 () _) _ _) _)
GenericTrace-unique _ g-done (step (beam () _) _)
GenericTrace-unique 0<γ (g-finish abw) tr = finish-unique 0<γ abw tr
GenericTrace-unique _ (g-step (g-merge (pick2 () _) _ _ _) _) done
GenericTrace-unique _ (g-step (g-beam () _ _) _) done
GenericTrace-unique 0<γ (g-step (g-merge p2 _ (sp-pair , sp-beam) can) gtr)
                        (step (merge q2 (mq-pair , _) can') tr)
  with SamePick2? p2 q2
... | no ¬same = contra-gap 0<γ (sp-pair q2 ¬same) (mq-pair p2)
... | yes same with SamePick2-eq p2 q2 same
...   | inj₁ (≡.refl , ≡.refl) , ≡.refl =
        let comb-perm = prep (combine-cong can' can ≈₄-refl ≈₄-refl) ↭-refl
            (J₂' , J-perm , tr') = ClusterTrace-perm-state comb-perm ↭-refl tr
        in ↭-trans (GenericTrace-unique 0<γ gtr tr') (↭-sym J-perm)
...   | inj₂ (≡.refl , ≡.refl) , ≡.refl =
        let comb-perm = prep (combine-comm _ _ can' can) ↭-refl
            (J₂' , J-perm , tr') = ClusterTrace-perm-state comb-perm ↭-refl tr
        in ↭-trans (GenericTrace-unique 0<γ gtr tr') (↭-sym J-perm)
GenericTrace-unique 0<γ (g-step (g-merge p2 _ (_ , sp-beam) _) _)
                        (step (beam q1 (mq-pair , _)) _) =
  contra-gap 0<γ (sp-beam q1) (mq-pair p2)
GenericTrace-unique 0<γ (g-step (g-beam p1 _ (sb-pair , _)) _)
                        (step (merge q2 (_ , mq-beam) _) _) =
  contra-gap 0<γ (sb-pair q2) (mq-beam p1)
GenericTrace-unique 0<γ (g-step (g-beam p1 _ (_ , sb-beam)) gtr)
                        (step (beam q1 (_ , mq-beam)) tr)
  with SamePick1? p1 q1
... | no ¬same = contra-gap 0<γ (sb-beam q1 ¬same) (mq-beam p1)
... | yes same with SamePick1-eq p1 q1 same
...   | ≡.refl , ≡.refl = GenericTrace-unique 0<γ gtr tr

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
