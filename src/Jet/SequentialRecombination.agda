------------------------------------------------------------------------
-- Sequential Recombination Engine
--
-- Defines DistanceMeasure, Pick1/Pick2 selection witnesses, relational
-- ClusterStep and ClusterTrace (over OrderedHeytingField), and the
-- executable clustering algorithm + soundness proof (over
-- DecOrderedHeytingField).
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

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
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; concatMap)
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<ᵇ_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; cong; subst)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open import Physics.FourMomentum OHF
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

Pick1-length : ∀ {a} {A : Set a} {x xs rest} →
               Pick1 {a} {A} x xs rest → suc (length rest) ≡ length xs
Pick1-length here      = ≡.refl
Pick1-length (there p) = cong suc (Pick1-length p)

-- Lift a Pick1 from the remainder back to the original list
Pick1-lift : ∀ {a} {A : Set a} {x y xs ys zs} →
             Pick1 {a} {A} x xs ys → Pick1 {a} {A} y ys zs →
             Σ (List A) (Pick1 y xs)
Pick1-lift here      p₂        = _ , there p₂
Pick1-lift (there p₁) here     = _ , here
Pick1-lift (there p₁) (there p₂) =
  let (rest , p') = Pick1-lift p₁ p₂
  in _ , there p'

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
  ClusterStep-length (merge (pick2 p₁ p₂) _ _) =
    ≡.trans (cong suc (Pick1-length p₂)) (Pick1-length p₁)
  ClusterStep-length (beam p₁ _) = Pick1-length p₁

  private
    Pick1-resp-pw : ∀ {x A₁ A₂ R₁} →
                    Pointwise _≈ₚ_ A₁ A₂ → Pick1 x A₁ R₁ →
                    Σ Particle λ y → Σ (List Particle) λ R₂ →
                      (x ≈ₚ y) × (R₁ ↭ R₂) × Pick1 y A₂ R₂
    Pick1-resp-pw (x≈y ∷ pws) here      = _ , _ , x≈y , ↭-pw pws , here
    Pick1-resp-pw (z≈w ∷ pws) (there p) =
      let (y , R₂ , x≈y , rperm , p') = Pick1-resp-pw pws p
      in y , _ , x≈y , prep z≈w rperm , there p'

    Pick1-resp-↭ : ∀ {x A₁ A₂ R₁} →
                   A₁ ↭ A₂ → Pick1 x A₁ R₁ →
                   Σ Particle λ y → Σ (List Particle) λ R₂ →
                     (x ≈ₚ y) × (R₁ ↭ R₂) × Pick1 y A₂ R₂
    Pick1-resp-↭ (↭-pw pw) p = Pick1-resp-pw pw p
    Pick1-resp-↭ (prep x≈y perm) here = _ , _ , x≈y , perm , here
    Pick1-resp-↭ (prep z≈w perm) (there p) =
      let (y , R₂ , x≈y , rperm , p') = Pick1-resp-↭ perm p
      in y , _ , x≈y , prep z≈w rperm , there p'
    Pick1-resp-↭ (swap x≈x' y≈y' perm) here =
      _ , _ , x≈x' , prep y≈y' perm , there here
    Pick1-resp-↭ (swap x≈x' y≈y' perm) (there here) =
      _ , _ , y≈y' , prep x≈x' perm , here
    Pick1-resp-↭ (swap x≈x' y≈y' perm) (there (there p)) =
      let (u , R₂ , u≈ , rperm , p') = Pick1-resp-↭ perm p
      in u , _ , u≈ , swap x≈x' y≈y' rperm , there (there p')
    Pick1-resp-↭ (↭-step-trans perm₁ perm₂) p =
      let (y , R₂ , x≈y , rperm₁ , p₁) = Pick1-resp-↭ perm₁ p
          (z , R₃ , y≈z , rperm₂ , p₂) = Pick1-resp-↭ perm₂ p₁
      in z , R₃ , ≈₄-trans x≈y y≈z , ↭-trans rperm₁ rperm₂ , p₂

    Pick2-resp-↭ : ∀ {x y A₁ A₂ R₁} →
                   A₁ ↭ A₂ → Pick2 x y A₁ R₁ →
                   Σ Particle λ x' → Σ Particle λ y' → Σ (List Particle) λ R₂ →
                     (x ≈ₚ x') × (y ≈ₚ y') × (R₁ ↭ R₂) × Pick2 x' y' A₂ R₂
    Pick2-resp-↭ perm (pick2 p₁ p₂) =
      let (x' , M₂ , x≈x' , mperm , p₁') = Pick1-resp-↭ perm p₁
          (y' , R₂ , y≈y' , rperm , p₂') = Pick1-resp-↭ mperm p₂
      in x' , y' , R₂ , x≈x' , y≈y' , rperm , pick2 p₁' p₂'

    IsMinDist-resp-↭ : ∀ {d₁ d₂ A₁ A₂} →
                       d₁ ≈ d₂ → A₁ ↭ A₂ → IsMinDist d₁ A₁ → IsMinDist d₂ A₂
    IsMinDist-resp-↭ d₁≈d₂ perm (min-pair , min-beam) =
      (λ p2 →
        let (u' , v' , _ , u≈u' , v≈v' , _ , p2') = Pick2-resp-↭ (↭-sym perm) p2
        in ≤-resp₂ d₁≈d₂ (dᵢⱼ-cong (≈₄-sym u≈u') (≈₄-sym v≈v')) (min-pair p2')) ,
      (λ p1 →
        let (u' , _ , u≈u' , _ , p1') = Pick1-resp-↭ (↭-sym perm) p1
        in ≤-resp₂ d₁≈d₂ (dᵢB-cong (≈₄-sym u≈u')) (min-beam p1'))

    ↭-[]-inv : ∀ {xs} → [] ↭ xs → xs ≡ []
    ↭-[]-inv (↭-pw []) = ≡.refl
    ↭-[]-inv (↭-step-trans p₁ p₂) with ↭-[]-inv p₁
    ... | ≡.refl = ↭-[]-inv p₂

    ClusterTrace-perm-state :
      ∀ {A₁ A₂ F₁ F₂ J₁} →
      A₁ ↭ A₂ → F₁ ↭ F₂ → ClusterTrace (A₁ , F₁) ([] , J₁) →
      Σ JetSet λ J₂ → (J₁ ↭ J₂) × ClusterTrace (A₂ , F₂) ([] , J₂)
    ClusterTrace-perm-state A-perm F-perm done with ↭-[]-inv A-perm
    ... | ≡.refl = _ , F-perm , done
    ClusterTrace-perm-state A-perm F-perm (step (merge p2 min-ok can) tr) =
      let (p' , q' , R₂ , p≈p' , q≈q' , R-perm , p2') = Pick2-resp-↭ A-perm p2
          can'    = CanCombine-resp-≈ p≈p' q≈q' can
          min-ok' = IsMinDist-resp-↭ (dᵢⱼ-cong p≈p' q≈q') A-perm min-ok
          comb-perm = prep (combine-cong can can' p≈p' q≈q') R-perm
          (J₂ , J-perm , tr') = ClusterTrace-perm-state comb-perm F-perm tr
      in J₂ , J-perm , step (merge p2' min-ok' can') tr'
    ClusterTrace-perm-state A-perm F-perm (step (beam p1 min-ok) tr) =
      let (p' , R₂ , p≈p' , R-perm , p1') = Pick1-resp-↭ A-perm p1
          min-ok' = IsMinDist-resp-↭ (dᵢB-cong p≈p') A-perm min-ok
          (J₂ , J-perm , tr') = ClusterTrace-perm-state R-perm (prep p≈p' F-perm) tr
      in J₂ , J-perm , step (beam p1' min-ok') tr'

  ClusterTrace-perm : ∀ {E₁ E₂ J₁} →
                      E₁ ↭ E₂ → ClustersTo E₁ J₁ →
                      Σ JetSet λ J₂ → (J₁ ↭ J₂) × ClustersTo E₂ J₂
  ClusterTrace-perm perm tr = ClusterTrace-perm-state perm ↭-refl tr

------------------------------------------------------------------------
-- Executable Clustering over DecOrderedHeytingField
------------------------------------------------------------------------

module Executable
  (DOHF : DecOrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (eqOHF : DecOrderedHeytingField.orderedHeytingField DOHF ≡ OHF)
  (DM : DistanceMeasure) where

  open DistanceMeasure DM
  open Relational DM

  private
    ≤-dec : ∀ x y → (x ≤ y) ⊎ (y ≤ x)
    ≤-dec = subst (λ F → ∀ x y → OrderedHeytingField._≤_ F x y ⊎ OrderedHeytingField._≤_ F y x)
                  eqOHF (DecOrderedHeytingField.≤-total DOHF)

    -- A candidate next step on active list A
    data Cand (A : List Particle) : Set (c ⊔ pℓ) where
      c-beam  : ∀ {p rest} → Pick1 p A rest → Cand A
      c-merge : ∀ {p q rest} → Pick2 p q A rest → Cand A

    candDist : ∀ {A} → Cand A → Carrier
    candDist (c-beam  {p}     _) = dᵢB p
    candDist (c-merge {p} {q} _) = dᵢⱼ p q

    -- Pick the minimum candidate between two, preserving all upper bounds
    min2 : ∀ {A} (c₁ c₂ : Cand A) →
           Σ (Cand A) λ m → (candDist m ≤ candDist c₁) × (candDist m ≤ candDist c₂)
    min2 c₁ c₂ with ≤-dec (candDist c₁) (candDist c₂)
    ... | inj₁ le = c₁ , ≤-refl , le
    ... | inj₂ le = c₂ , le , ≤-refl

    -- Minimum candidate over all Pick1 witnesses of xs
    minOverPick1 : ∀ {A} (xs : List Particle)
                   (f : ∀ {u r} → Pick1 u xs r → Cand A)
                   (cur : Cand A) →
                   Σ (Cand A) λ m →
                     (candDist m ≤ candDist cur) ×
                     (∀ {u r} (p : Pick1 u xs r) → candDist m ≤ candDist (f p))
    minOverPick1 [] f cur = cur , ≤-refl , λ ()
    minOverPick1 (y ∷ ys) f cur =
      let (c₁ , c₁≤cur , c₁≤y) = min2 cur (f here)
          (m  , m≤c₁   , m≤ys) = minOverPick1 ys (λ p → f (there p)) c₁
      in m , ≤-trans m≤c₁ c₁≤cur , λ where
        here      → ≤-trans m≤c₁ c₁≤y
        (there p) → m≤ys p

    -- Minimum pair candidate over all Pick2 witnesses of xs
    minOverPick2 : ∀ {A} (xs : List Particle)
                   (lift2 : ∀ {u v r} → Pick2 u v xs r → Σ (List Particle) (Pick2 u v A))
                   (cur : Cand A) →
                   Σ (Cand A) λ m →
                     (candDist m ≤ candDist cur) ×
                     (∀ {u v r} → Pick2 u v xs r → candDist m ≤ dᵢⱼ u v)
    minOverPick2 [] _ cur = cur , ≤-refl , λ { (pick2 () _) }
    minOverPick2 (y ∷ ys) lift2 cur =
      let (c₁ , c₁≤cur , c₁≤here) =
            minOverPick1 ys (λ p2 → c-merge (proj₂ (lift2 (pick2 here p2)))) cur
          (m  , m≤c₁   , m≤ys)    =
            minOverPick2 ys (λ { (pick2 p1 p2) → lift2 (pick2 (there p1) (there p2)) }) c₁
      in m , ≤-trans m≤c₁ c₁≤cur , λ where
        (pick2 here p2)               → ≤-trans m≤c₁ (c₁≤here p2)
        (pick2 (there p1) here)       → ≤-respʳ-≈ (dᵢⱼ-sym y _) (≤-trans m≤c₁ (c₁≤here p1))
        (pick2 (there p1) (there p2)) → m≤ys (pick2 p1 p2)

    findMinStep : ∀ (x : Particle) (xs : List Particle) (F : List Particle) →
                  Σ ClusterState λ s' →
                    (suc (length (proj₁ s')) ≡ length (x ∷ xs)) ×
                    ClusterStep (x ∷ xs , F) s'
    findMinStep x xs F =
      let A = x ∷ xs
          (m₁   , _      , beam-ok) = minOverPick1 A c-beam (c-beam here)
          (best , b≤m₁   , pair-ok) = minOverPick2 A (λ p → _ , p) m₁
          min-ok : IsMinDist (candDist best) A
          min-ok = pair-ok , λ p1 → ≤-trans b≤m₁ (beam-ok p1)
      in go best min-ok
      where
      go : (k : Cand (x ∷ xs)) → IsMinDist (candDist k) (x ∷ xs) →
           Σ ClusterState λ s' →
             (suc (length (proj₁ s')) ≡ length (x ∷ xs)) ×
             ClusterStep (x ∷ xs , F) s'
      go (c-beam p1) min-ok =
        (_ , _ ∷ F) , Pick1-length p1 , beam p1 min-ok
      go (c-merge p2@(pick2 {p} {q} p₁ p₂)) min-ok =
        let d≤p = proj₂ min-ok p₁
            d≤q = proj₂ min-ok (proj₂ (Pick1-lift p₁ p₂))
            can = merge-valid p q d≤p d≤q
            st  = merge p2 min-ok can
        in (_ , F) , ClusterStep-length st , st

    suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
    suc-inj ≡.refl = ≡.refl

    clusterFuel : ∀ (n : ℕ) (A F : List Particle) → length A ≡ n →
                  Σ JetSet λ J → ClusterTrace (A , F) ([] , J)
    clusterFuel zero [] F _ = F , done
    clusterFuel zero (_ ∷ _) _ ()
    clusterFuel (suc n) [] _ ()
    clusterFuel (suc n) (x ∷ xs) F len≡ =
      let ((A' , F') , len' , st) = findMinStep x xs F
          (J , tr) = clusterFuel n A' F' (suc-inj (≡.trans len' len≡))
      in J , step st tr

  cluster : Event → JetSet
  cluster E = proj₁ (clusterFuel (length E) E [] ≡.refl)

  cluster-sound : ∀ E → ClustersTo E (cluster E)
  cluster-sound E = proj₂ (clusterFuel (length E) E [] ≡.refl)
