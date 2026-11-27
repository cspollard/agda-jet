------------------------------------------------------------------------
-- Finite-Step Continuity of Generic Clustering Traces
--
-- Proves that for any GenericTrace γ (A, F) ([], J) and any ε > 0,
-- there exists δ > 0 such that perturbing (A, F) elementwise by < δ
-- forces every clustering trace to follow the exact same sequence of
-- steps and produce jets within ε of J.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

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

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Binary.Pointwise.Base using ([]; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; suc; _<ᵇ_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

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
open import Jet.Safety.Definitions OHF KS RS DM HC

------------------------------------------------------------------------
-- Transporting Pick1 / Pick2 across ListNear
------------------------------------------------------------------------

private
  suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-inj ≡.refl = ≡.refl

  liftPos-suc : ∀ i k → liftPos (suc i) (suc k) ≡ suc (liftPos i k)
  liftPos-suc i k with k <ᵇ i
  ... | true  = ≡.refl
  ... | false = ≡.refl

  pair-inj : ∀ {a b c d : ℕ} → (a , b) ≡ (c , d) → (a ≡ c) × (b ≡ d)
  pair-inj ≡.refl = ≡.refl , ≡.refl

Pick1-Near : ∀ {δ A' A u' r'} →
             ListNear δ A' A → (p1' : Pick1 u' A' r') →
             Σ Particle λ u → Σ (List Particle) λ r →
               Σ (Pick1 u A r) λ p1 →
                 (pos1 p1' ≡ pos1 p1) × Nearₚ δ u' u × ListNear δ r' r
Pick1-Near (n ∷ ln) here = _ , _ , here , ≡.refl , n , ln
Pick1-Near (n ∷ ln) (there p1') =
  let (u , r , p1 , eq , nu , lnr) = Pick1-Near ln p1'
  in u , _ , there p1 , cong suc eq , nu , n ∷ lnr

Pick1-Near-rev : ∀ {δ A' A u r} →
                 ListNear δ A' A → (p1 : Pick1 u A r) →
                 Σ Particle λ u' → Σ (List Particle) λ r' →
                   Σ (Pick1 u' A' r') λ p1' →
                     (pos1 p1' ≡ pos1 p1) × Nearₚ δ u' u × ListNear δ r' r
Pick1-Near-rev (n ∷ ln) here = _ , _ , here , ≡.refl , n , ln
Pick1-Near-rev (n ∷ ln) (there p1) =
  let (u' , r' , p1' , eq , nu , lnr) = Pick1-Near-rev ln p1
  in u' , _ , there p1' , cong suc eq , nu , n ∷ lnr

Pick2-Near : ∀ {δ A' A u' v' r'} →
             ListNear δ A' A → (p2' : Pick2 u' v' A' r') →
             Σ Particle λ u → Σ Particle λ v → Σ (List Particle) λ r →
               Σ (Pick2 u v A r) λ p2 →
                 (pos2 p2' ≡ pos2 p2) × Nearₚ δ u' u × Nearₚ δ v' v × ListNear δ r' r
Pick2-Near ln (pick2 p1' p2') =
  let (u , m , p1 , eq1 , nu , lnm) = Pick1-Near ln p1'
      (v , r , p2 , eq2 , nv , lnr) = Pick1-Near lnm p2'
  in u , v , r , pick2 p1 p2 ,
     ≡.cong₂ (λ a b → a , liftPos a b) eq1 eq2 , nu , nv , lnr

Pick2-Near-rev : ∀ {δ A' A u v r} →
                 ListNear δ A' A → (p2 : Pick2 u v A r) →
                 Σ Particle λ u' → Σ Particle λ v' → Σ (List Particle) λ r' →
                   Σ (Pick2 u' v' A' r') λ p2' →
                     (pos2 p2' ≡ pos2 p2) × Nearₚ δ u' u × Nearₚ δ v' v × ListNear δ r' r
Pick2-Near-rev ln (pick2 p1 p2) =
  let (u' , m' , p1' , eq1 , nu , lnm) = Pick1-Near-rev ln p1
      (v' , r' , p2' , eq2 , nv , lnr) = Pick1-Near-rev lnm p2
  in u' , v' , r' , pick2 p1' p2' ,
     ≡.cong₂ (λ a b → a , liftPos a b) eq1 eq2 , nu , nv , lnr

------------------------------------------------------------------------
-- Simultaneous continuity of all active pair and beam distances
------------------------------------------------------------------------

AllDistNear : Carrier → List Particle → List Particle → Set _
AllDistNear η A' A =
  (∀ {u' v' r' u v r} (p' : Pick2 u' v' A' r') (p : Pick2 u v A r) →
     pos2 p' ≡ pos2 p → Near η (dᵢⱼ u' v') (dᵢⱼ u v)) ×
  (∀ {u' r' u r} (p' : Pick1 u' A' r') (p : Pick1 u A r) →
     pos1 p' ≡ pos1 p → Near η (dᵢB u') (dᵢB u))

private
  dropPos : ℕ → ℕ → ℕ
  dropPos ℕ.zero  _       = ℕ.zero
  dropPos (suc i) ℕ.zero  = i
  dropPos (suc i) (suc k) = suc (dropPos i k)

  liftPos-inj : ∀ i {a b} → liftPos i a ≡ liftPos i b → a ≡ b
  liftPos-inj ℕ.zero  {a}     {b}     eq = suc-inj eq
  liftPos-inj (suc i) {ℕ.zero} {ℕ.zero} _ = ≡.refl
  liftPos-inj (suc i) {ℕ.zero} {suc b} eq rewrite liftPos-suc i b = ⊥-elim (aux eq)
    where aux : ∀ {n} → ℕ.zero ≡ suc n → ⊥; aux ()
  liftPos-inj (suc i) {suc a} {ℕ.zero} eq rewrite liftPos-suc i a = ⊥-elim (aux eq)
    where aux : ∀ {n} → suc n ≡ ℕ.zero → ⊥; aux ()
  liftPos-inj (suc i) {suc a} {suc b} eq rewrite liftPos-suc i a | liftPos-suc i b =
    cong suc (liftPos-inj i (suc-inj eq))

  pos1-Pick1-lift : ∀ {a} {A : Set a} {x y xs ys zs}
                    (p₁ : Pick1 {a} {A} x xs ys) (p₂ : Pick1 {a} {A} y ys zs) →
                    pos1 (proj₂ (Pick1-lift p₁ p₂)) ≡ liftPos (pos1 p₁) (pos1 p₂)
  pos1-Pick1-lift here       p₂        = ≡.refl
  pos1-Pick1-lift (there p₁) here      = ≡.refl
  pos1-Pick1-lift (there p₁) (there p₂) =
    ≡.trans (cong suc (pos1-Pick1-lift p₁ p₂)) (≡.sym (liftPos-suc (pos1 p₁) (pos1 p₂)))

  pos1-Pick1-lift-sub :
    ∀ {a} {A : Set a} {x u xs ys zs}
    (q : Pick1 {a} {A} x xs ys) (p : Pick1 {a} {A} u ys zs) →
    (pos1 (proj₁ (proj₂ (Pick1-lift-sub q p))) ≡ liftPos (pos1 q) (pos1 p)) ×
    (pos1 (proj₂ (proj₂ (Pick1-lift-sub q p))) ≡ dropPos (pos1 q) (pos1 p))
  pos1-Pick1-lift-sub here      p         = ≡.refl , ≡.refl
  pos1-Pick1-lift-sub (there q) here      = ≡.refl , ≡.refl
  pos1-Pick1-lift-sub (there q) (there p) =
    let (e1 , e2) = pos1-Pick1-lift-sub q p
    in ≡.trans (cong suc e1) (≡.sym (liftPos-suc (pos1 q) (pos1 p))) , cong suc e2

  pos2-Pick2-lift :
    ∀ {a} {A : Set a} {x u v xs ys ms zs}
    (q : Pick1 {a} {A} x xs ys) (p₁ : Pick1 {a} {A} u ys ms) (p₂ : Pick1 {a} {A} v ms zs) →
    let i = pos1 q ; j = pos1 p₁ ; k = pos1 p₂
    in pos2 (proj₂ (Pick2-lift q (pick2 p₁ p₂))) ≡
       (liftPos i j , liftPos (liftPos i j) (liftPos (dropPos i j) k))
  pos2-Pick2-lift q p₁ p₂ =
    let (e1 , e2) = pos1-Pick1-lift-sub q p₁
        (_ , p₁' , q') = Pick1-lift-sub q p₁
        e3 = pos1-Pick1-lift q' p₂
        e4 = ≡.trans e3 (≡.cong₂ liftPos e2 ≡.refl)
    in ≡.cong₂ (λ a b → a , liftPos a b) e1 e4

  reinsert-Near :
    ∀ {δ x A r r'} → 0# < δ →
    (q : Pick1 x A r) → ListNear δ r' r →
    Σ (List Particle) λ A' → Σ (Pick1 x A' r') λ q' →
      (pos1 q' ≡ pos1 q) × ListNear δ A' A
  reinsert-Near 0<δ here      lnr       = _ , here , ≡.refl , Near₄-refl 0<δ ∷ lnr
  reinsert-Near 0<δ (there q) (n ∷ lnr) =
    let (A' , q' , eq , lnA) = reinsert-Near 0<δ q lnr
    in _ , there q' , cong suc eq , n ∷ lnA

AllDistNear-step :
  ∀ {η x' x A' A r' r} →
  (q' : Pick1 x' A' r') → (q : Pick1 x A r) → pos1 q' ≡ pos1 q →
  AllDistNear η A' A → AllDistNear η r' r
AllDistNear-step q' q eqq (adp , adb) = pair-step , beam-step
  where
  beam-step : ∀ {u' r₁' u r₁} (p' : Pick1 u' _ r₁') (p : Pick1 u _ r₁) →
              pos1 p' ≡ pos1 p → Near _ (dᵢB u') (dᵢB u)
  beam-step p' p eqp =
    adb (proj₂ (Pick1-lift q' p')) (proj₂ (Pick1-lift q p))
        (≡.trans (pos1-Pick1-lift q' p')
          (≡.trans (≡.cong₂ liftPos eqq eqp) (≡.sym (pos1-Pick1-lift q p))))

  pair-step : ∀ {u' v' r₁' u v r₁} (p' : Pick2 u' v' _ r₁') (p : Pick2 u v _ r₁) →
              pos2 p' ≡ pos2 p → Near _ (dᵢⱼ u' v') (dᵢⱼ u v)
  pair-step p'@(pick2 p₁' p₂') p@(pick2 p₁ p₂) eqp =
    let (e1 , e2) = pair-inj eqp
        e2' = liftPos-inj (pos1 p₁) (≡.trans (≡.cong₂ liftPos (≡.sym e1) ≡.refl) e2)
        eq-lifted =
          ≡.trans (pos2-Pick2-lift q' p₁' p₂')
            (≡.trans (≡.cong₂ (λ a b → a , liftPos a b)
                        (≡.cong₂ liftPos eqq e1)
                        (≡.cong₂ liftPos (≡.cong₂ dropPos eqq e1) e2'))
                     (≡.sym (pos2-Pick2-lift q p₁ p₂)))
    in adp (proj₂ (Pick2-lift q' p')) (proj₂ (Pick2-lift q p)) eq-lifted

allDist-cont-step :
  ∀ {δ η x A r} → 0# < δ →
  (q : Pick1 x A r) →
  (∀ {A'} → ListNear δ A' A → AllDistNear η A' A) →
  (∀ {r'} → ListNear δ r' r → AllDistNear η r' r)
allDist-cont-step 0<δ q fA lnr =
  let (_ , q' , eq , lnA) = reinsert-Near 0<δ q lnr
  in AllDistNear-step q' q eq (fA lnA)

private
  pairWith-cont : ∀ (x : Particle) (xs : List Particle) {η} → 0# < η →
                  Σ Carrier λ δ → (0# < δ) ×
                    (∀ {x' xs'} → Nearₚ δ x' x → ListNear δ xs' xs →
                      ∀ {y' r' y r} (p' : Pick1 y' xs' r') (p : Pick1 y xs r) →
                      pos1 p' ≡ pos1 p → Near η (dᵢⱼ x' y') (dᵢⱼ x y))
  pairWith-cont x [] {η} 0<η = 1# , 0<1 , λ { _ [] () _ _ }
  pairWith-cont x (y ∷ ys) {η} 0<η = go₁ (dᵢⱼ-cont x y 0<η) (pairWith-cont x ys 0<η)
    where
    go₁ : (Σ Carrier λ δ₁ → (0# < δ₁) × (∀ p' q' → Nearₚ δ₁ p' x → Nearₚ δ₁ q' y → Near η (dᵢⱼ p' q') (dᵢⱼ x y))) →
          (Σ Carrier λ δ₂ → (0# < δ₂) × (∀ {x' ys'} → Nearₚ δ₂ x' x → ListNear δ₂ ys' ys →
            ∀ {v' r' v r} (p' : Pick1 v' ys' r') (p : Pick1 v ys r) → pos1 p' ≡ pos1 p → Near η (dᵢⱼ x' v') (dᵢⱼ x v))) →
          Σ Carrier λ δ → (0# < δ) ×
            (∀ {x' xs'} → Nearₚ δ x' x → ListNear δ xs' (y ∷ ys) →
              ∀ {v' r' v r} (p' : Pick1 v' xs' r') (p : Pick1 v (y ∷ ys) r) →
              pos1 p' ≡ pos1 p → Near η (dᵢⱼ x' v') (dᵢⱼ x v))
    go₁ (δ₁ , 0<δ₁ , f₁) (δ₂ , 0<δ₂ , f₂) = go₂ (both< 0<δ₁ 0<δ₂)
      where
      go₂ : Σ Carrier (λ δ → (0# < δ) × (δ < δ₁) × (δ < δ₂)) → _
      go₂ (δ , 0<δ , δ<δ₁ , δ<δ₂) = δ , 0<δ , λ where
        nx (ny ∷ nys) here       here      _  →
          f₁ _ _ (Near₄-mono (<⇒≤ δ<δ₁) nx) (Near₄-mono (<⇒≤ δ<δ₁) ny)
        nx (ny ∷ nys) here       (there _) ()
        nx (ny ∷ nys) (there _)  here      ()
        nx (ny ∷ nys) (there p') (there p) eq →
          f₂ (Near₄-mono (<⇒≤ δ<δ₂) nx) (ListNear-mono (<⇒≤ δ<δ₂) nys) p' p (suc-inj eq)

allDist-cont : ∀ (A : List Particle) {η} → 0# < η →
               Σ Carrier λ δ → (0# < δ) ×
                 (∀ {A'} → ListNear δ A' A → AllDistNear η A' A)
allDist-cont [] {η} 0<η = 1# , 0<1 , λ { [] → (λ { (pick2 () _) _ _ }) , (λ { () _ _ }) }
allDist-cont (x ∷ xs) {η} 0<η =
  go₁ (dᵢB-cont x 0<η) (pairWith-cont x xs 0<η) (allDist-cont xs 0<η)
  where
  go₁ : (Σ Carrier λ δB → (0# < δB) × (∀ p' → Nearₚ δB p' x → Near η (dᵢB p') (dᵢB x))) →
        (Σ Carrier λ δP → (0# < δP) × (∀ {x' xs'} → Nearₚ δP x' x → ListNear δP xs' xs →
          ∀ {y' r' y r} (p' : Pick1 y' xs' r') (p : Pick1 y xs r) → pos1 p' ≡ pos1 p → Near η (dᵢⱼ x' y') (dᵢⱼ x y))) →
        (Σ Carrier λ δS → (0# < δS) × (∀ {xs'} → ListNear δS xs' xs → AllDistNear η xs' xs)) →
        Σ Carrier λ δ → (0# < δ) × (∀ {A'} → ListNear δ A' (x ∷ xs) → AllDistNear η A' (x ∷ xs))
  go₁ (δB , 0<δB , fB) (δP , 0<δP , fP) (δS , 0<δS , fS) = go₂ (both< 0<δB 0<δP)
    where
    go₂ : Σ Carrier (λ δ₁ → (0# < δ₁) × (δ₁ < δB) × (δ₁ < δP)) →
          Σ Carrier λ δ → (0# < δ) × (∀ {A'} → ListNear δ A' (x ∷ xs) → AllDistNear η A' (x ∷ xs))
    go₂ (δ₁ , 0<δ₁ , δ₁<δB , δ₁<δP) = go₃ (both< 0<δ₁ 0<δS)
      where
      go₃ : Σ Carrier (λ δ → (0# < δ) × (δ < δ₁) × (δ < δS)) →
            Σ Carrier λ δ → (0# < δ) × (∀ {A'} → ListNear δ A' (x ∷ xs) → AllDistNear η A' (x ∷ xs))
      go₃ (δ , 0<δ , δ<δ₁ , δ<δS) = δ , 0<δ , stepA
        where
        stepA : ∀ {A'} → ListNear δ A' (x ∷ xs) → AllDistNear η A' (x ∷ xs)
        stepA (nx ∷ nxs) = pairH , beamH
          where
          fSp = proj₁ (fS (ListNear-mono (<⇒≤ δ<δS) nxs))
          fSb = proj₂ (fS (ListNear-mono (<⇒≤ δ<δS) nxs))
          nxP  = Near₄-mono (<⇒≤ (<-trans δ<δ₁ δ₁<δP)) nx
          nxsP = ListNear-mono (<⇒≤ (<-trans δ<δ₁ δ₁<δP)) nxs

          beamH : ∀ {u' r' u r} (p' : Pick1 u' _ r') (p : Pick1 u (x ∷ xs) r) →
                  pos1 p' ≡ pos1 p → Near η (dᵢB u') (dᵢB u)
          beamH here       here      _  = fB _ (Near₄-mono (<⇒≤ (<-trans δ<δ₁ δ₁<δB)) nx)
          beamH here       (there _) ()
          beamH (there _)  here      ()
          beamH (there p') (there p) eq = fSb p' p (suc-inj eq)

          z≢s : ∀ {n} → ℕ.zero ≡ suc n → ∀ {a} {B : Set a} → B
          z≢s ()
          s≢z : ∀ {n} → suc n ≡ ℕ.zero → ∀ {a} {B : Set a} → B
          s≢z ()

          pairH : ∀ {u' v' r' u v r} (p' : Pick2 u' v' _ r') (p : Pick2 u v (x ∷ xs) r) →
                  pos2 p' ≡ pos2 p → Near η (dᵢⱼ u' v') (dᵢⱼ u v)
          pairH (pick2 here p2') (pick2 here p2) eq =
            fP nxP nxsP p2' p2 (suc-inj (proj₂ (pair-inj eq)))
          pairH (pick2 here _) (pick2 (there _) here) eq =
            z≢s (proj₁ (pair-inj eq))
          pairH (pick2 here _) (pick2 (there _) (there _)) eq =
            z≢s (proj₁ (pair-inj eq))
          pairH (pick2 (there _) here) (pick2 here _) eq =
            s≢z (proj₁ (pair-inj eq))
          pairH (pick2 (there p1') here) (pick2 (there p1) here) eq =
            Near-resp-≈ (dᵢⱼ-sym _ _) (dᵢⱼ-sym _ _)
              (fP nxP nxsP p1' p1 (suc-inj (proj₁ (pair-inj eq))))
          pairH (pick2 (there _) here) (pick2 (there q1) (there q2)) eq
            rewrite liftPos-suc (pos1 q1) (pos1 q2) =
            z≢s (proj₂ (pair-inj eq))
          pairH (pick2 (there _) (there _)) (pick2 here _) eq =
            s≢z (proj₁ (pair-inj eq))
          pairH (pick2 (there p1') (there p2')) (pick2 (there _) here) eq
            rewrite liftPos-suc (pos1 p1') (pos1 p2') =
            s≢z (proj₂ (pair-inj eq))
          pairH (pick2 (there p1') (there p2')) (pick2 (there p1) (there p2)) eq
            rewrite liftPos-suc (pos1 p1') (pos1 p2') | liftPos-suc (pos1 p1) (pos1 p2) =
            let (e1 , e2) = pair-inj eq
            in fSp (pick2 p1' p2') (pick2 p1 p2) (≡.cong₂ _,_ (suc-inj e1) (suc-inj e2))

private
  -- If d₁ + γ ≤ d₂ and |d₁' - d₁| < γ/2 and |d₂' - d₂| < γ/2, then d₂' ≤ d₁' is impossible
  contra-half : ∀ {γ d₁ d₂ d₁' d₂'} →
                0# < γ → d₁ + γ ≤ d₂ →
                Near (half γ) d₁' d₁ → Near (half γ) d₂' d₂ →
                d₂' ≤ d₁' → ∀ {a} {A : Set a} → A
  contra-half {γ} {d₁} {d₂} {d₁'} {d₂'} 0<γ d₁+γ≤d₂ (_ , d₁'-d₁<h) (-h<d₂'-d₂ , _) d₂'≤d₁' =
    ⊥-elim (≤⇒≯ d₂'≤d₁' (0<y-x⇒x<y (<-respʳ-≈ eq 0<rhs)))
    where
    h = half γ
    0≤gap : 0# ≤ d₂ - (d₁ + γ)
    0≤gap = ≤-respˡ-≈ (-‿inverseʳ (d₁ + γ)) (+-monoʳ-≤ (- (d₁ + γ)) d₁+γ≤d₂)
    0<t₁ : 0# < h - (d₁' - d₁)
    0<t₁ = x<y⇒0<y-x d₁'-d₁<h
    0<t₂ : 0# < (d₂' - d₂) - (- h)
    0<t₂ = x<y⇒0<y-x -h<d₂'-d₂
    0<rhs : 0# < (d₂ - (d₁ + γ)) + ((h - (d₁' - d₁)) + ((d₂' - d₂) - (- h)))
    0<rhs = <-respˡ-≈ (+-identityˡ 0#)
              (+-mono-≤-< 0≤gap (<-respˡ-≈ (+-identityˡ 0#) (+-mono-< 0<t₁ 0<t₂)))
    eq1 : (d₂ - (d₁ + (h + h))) + ((h - (d₁' - d₁)) + ((d₂' - d₂) - (- h))) ≈ d₂' - d₁'
    eq1 = ring-solve
    eq : (d₂ - (d₁ + γ)) + ((h - (d₁' - d₁)) + ((d₂' - d₂) - (- h))) ≈ d₂' - d₁'
    eq = trans (+-congʳ (+-congˡ (-‿cong (+-congˡ (sym (half+half≈id γ)))))) eq1

------------------------------------------------------------------------
-- Main Continuity Theorems
------------------------------------------------------------------------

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
GenericTrace-cont 0<γ g-done {ε} 0<ε =
  ε , 0<ε , λ where
    [] lnF done → _ , ↭-refl , ListNear-sym lnF
    [] _ (step (merge (pick2 () _) _ _) _)
    [] _ (step (beam () _) _)
GenericTrace-cont {γ} {A} {F} 0<γ (g-finish abw) {ε} 0<ε =
  go₁ (allDist-cont A (0<half 0<γ))
  where
  go₁ : (Σ Carrier λ δd → (0# < δd) × (∀ {A'} → ListNear δd A' A → AllDistNear (half γ) A' A)) →
        Σ Carrier λ δ → (0# < δ) ×
          (∀ {A' F' J'} → ListNear δ A' A → ListNear δ F' F →
            ClusterTrace (A' , F') ([] , J') → JetSetsNear ε (A ++ F) J')
  go₁ (δd , 0<δd , fd) = go₂ (both< 0<δd 0<ε)
    where
    go₂ : Σ Carrier (λ δ → (0# < δ) × (δ < δd) × (δ < ε)) →
          Σ Carrier λ δ → (0# < δ) ×
            (∀ {A' F' J'} → ListNear δ A' A → ListNear δ F' F →
              ClusterTrace (A' , F') ([] , J') → JetSetsNear ε (A ++ F) J')
    go₂ (δ , 0<δ , δ<δd , δ<ε) = δ , 0<δ , λ lnA lnF tr →
      run abw (fd (ListNear-mono (<⇒≤ δ<δd) lnA)) lnA lnF tr
      where
      run : ∀ {B B' G G' J'} →
            AllBeamsWin γ B →
            AllDistNear (half γ) B' B →
            ListNear δ B' B →
            ListNear δ G' G →
            ClusterTrace (B' , G') ([] , J') →
            JetSetsNear ε (B ++ G) J'
      run _ _ [] lnG done =
        _ , ↭-refl , ListNear-mono (<⇒≤ δ<ε) (ListNear-sym lnG)
      run abw' (adp , adb) lnB _ (step (merge q2'@(pick2 p1' _) (_ , mq-beam) _) _) =
        let (_ , _ , _ , q2 , eqq , _ , _ , _) = Pick2-Near lnB q2'
            (_ , _ , p1 , eqp , _ , _)         = Pick1-Near lnB p1'
        in contra-half 0<γ (abw' p1 q2) (adb p1' p1 eqp) (adp q2' q2 eqq) (mq-beam p1')
      run abw' ad lnB lnG (step (beam q1' _) tr') =
        let (u , r , q1 , eqq , nu , lnr) = Pick1-Near lnB q1'
            jsn = run (AllBeamsWin-step q1 abw') (AllDistNear-step q1' q1 eqq ad) lnr (nu ∷ lnG) tr'
        in JetSetsNear-resp-↭ (↭-sym (Pick1-++-↭ _ q1)) ↭-refl jsn
GenericTrace-cont {γ} {A} {F} {J} 0<γ
  (g-step (g-merge {p} {q} {rest = rest} p2 _ (sp-pair , sp-beam) can) gtr) {ε} 0<ε =
  go₁ (GenericTrace-cont 0<γ gtr 0<ε) (allDist-cont A (0<half 0<γ))
  where
  go₁ : (Σ Carrier λ δn → (0# < δn) ×
          (∀ {A' F' J'} → ListNear δn A' (combine p q can ∷ rest) → ListNear δn F' F →
            ClusterTrace (A' , F') ([] , J') → JetSetsNear ε J J')) →
        (Σ Carrier λ δd → (0# < δd) × (∀ {A'} → ListNear δd A' A → AllDistNear (half γ) A' A)) →
        Σ Carrier λ δ → (0# < δ) ×
          (∀ {A' F' J'} → ListNear δ A' A → ListNear δ F' F →
            ClusterTrace (A' , F') ([] , J') → JetSetsNear ε J J')
  go₁ (δn , 0<δn , fn) (δd , 0<δd , fd) = go₂ (both< (0<half 0<δn) 0<δd)
    where
    go₂ : Σ Carrier (λ δ → (0# < δ) × (δ < half δn) × (δ < δd)) →
          Σ Carrier λ δ → (0# < δ) ×
            (∀ {A' F' J'} → ListNear δ A' A → ListNear δ F' F →
              ClusterTrace (A' , F') ([] , J') → JetSetsNear ε J J')
    go₂ (δ , 0<δ , δ<hδn , δ<δd) = δ , 0<δ , proof
      where
      δ<δn : δ < δn
      δ<δn = <-trans δ<hδn (half<id 0<δn)

      proof : ∀ {A' F' J'} → ListNear δ A' A → ListNear δ F' F →
              ClusterTrace (A' , F') ([] , J') → JetSetsNear ε J J'
      proof lnA lnF done with Pick2-Near-rev lnA p2
      ... | _ , _ , _ , pick2 () _ , _
      proof lnA lnF (step (beam q1' (m'-pair , _)) _) =
        let (p' , q' , _ , p2' , eqp , _ , _ , _) = Pick2-Near-rev lnA p2
            (u  , _  , q1 , eqq , _ , _)          = Pick1-Near lnA q1'
            (adp , adb) = fd (ListNear-mono (<⇒≤ δ<δd) lnA)
        in contra-half 0<γ (sp-beam q1) (adp p2' p2 eqp) (adb q1' q1 eqq) (m'-pair p2')
      proof lnA lnF (step (merge {u'} {v'} {rest = r'} q2' (m'-pair , _) can') tr) =
        let (p' , q' , _  , p2' , eqp , _   , _   , _)    = Pick2-Near-rev lnA p2
            (u  , v  , r  , q2  , eqq , nu' , nv' , lnr') = Pick2-Near lnA q2'
            (adp , _) = fd (ListNear-mono (<⇒≤ δ<δd) lnA)
        in handle p2' eqp q2 eqq (SamePick2? p2 q2) nu' nv' lnr' adp
        where
        handle : ∀ {p' q' u v r r₁'} →
                 (p2' : Pick2 p' q' _ r₁') → pos2 p2' ≡ pos2 p2 →
                 (q2 : Pick2 u v A r) → pos2 q2' ≡ pos2 q2 →
                 Dec (SamePick2 p2 q2) →
                 Nearₚ δ u' u → Nearₚ δ v' v → ListNear δ r' r →
                 (∀ {a' b' c' a b c} (x' : Pick2 a' b' _ c') (x : Pick2 a b A c) → pos2 x' ≡ pos2 x → Near (half γ) (dᵢⱼ a' b') (dᵢⱼ a b)) →
                 JetSetsNear ε J _
        handle p2' eqp q2 eqq (no ¬same) _ _ _ adp =
          contra-half 0<γ (sp-pair q2 ¬same) (adp p2' p2 eqp) (adp q2' q2 eqq) (m'-pair p2')
        handle _ _ q2 _ (yes same) nu' nv' lnr' _ with SamePick2-eq p2 q2 same
        ... | inj₁ (≡.refl , ≡.refl) , ≡.refl =
              let cnear : Nearₚ δn (combine u' v' can') (combine p q can)
                  cnear = Near₄-mono (≤-reflexive (half+half≈id δn))
                            (combine-near can' can (Near₄-mono (<⇒≤ δ<hδn) nu') (Near₄-mono (<⇒≤ δ<hδn) nv'))
              in fn (cnear ∷ ListNear-mono (<⇒≤ δ<δn) lnr') (ListNear-mono (<⇒≤ δ<δn) lnF) tr
        ... | inj₂ (≡.refl , ≡.refl) , ≡.refl =
              let cnear : Nearₚ δn (combine u' v' can') (combine p q can)
                  cnear = Near₄-resp-≈ ≈₄-refl (combine-comm q p (CanCombine-sym can) can)
                            (Near₄-mono (≤-reflexive (half+half≈id δn))
                              (combine-near can' (CanCombine-sym can) (Near₄-mono (<⇒≤ δ<hδn) nu') (Near₄-mono (<⇒≤ δ<hδn) nv')))
              in fn (cnear ∷ ListNear-mono (<⇒≤ δ<δn) lnr') (ListNear-mono (<⇒≤ δ<δn) lnF) tr

GenericTrace-cont {γ} {A} {F} {J} 0<γ
  (g-step (g-beam {p} {rest = rest} p1 _ (sb-pair , sb-beam)) gtr) {ε} 0<ε =
  go₁ (GenericTrace-cont 0<γ gtr 0<ε) (allDist-cont A (0<half 0<γ))
  where
  go₁ : (Σ Carrier λ δn → (0# < δn) ×
          (∀ {A' F' J'} → ListNear δn A' rest → ListNear δn F' (p ∷ F) →
            ClusterTrace (A' , F') ([] , J') → JetSetsNear ε J J')) →
        (Σ Carrier λ δd → (0# < δd) × (∀ {A'} → ListNear δd A' A → AllDistNear (half γ) A' A)) →
        Σ Carrier λ δ → (0# < δ) ×
          (∀ {A' F' J'} → ListNear δ A' A → ListNear δ F' F →
            ClusterTrace (A' , F') ([] , J') → JetSetsNear ε J J')
  go₁ (δn , 0<δn , fn) (δd , 0<δd , fd) = go₂ (both< 0<δn 0<δd)
    where
    go₂ : Σ Carrier (λ δ → (0# < δ) × (δ < δn) × (δ < δd)) →
          Σ Carrier λ δ → (0# < δ) ×
            (∀ {A' F' J'} → ListNear δ A' A → ListNear δ F' F →
              ClusterTrace (A' , F') ([] , J') → JetSetsNear ε J J')
    go₂ (δ , 0<δ , δ<δn , δ<δd) = δ , 0<δ , proof
      where
      proof : ∀ {A' F' J'} → ListNear δ A' A → ListNear δ F' F →
              ClusterTrace (A' , F') ([] , J') → JetSetsNear ε J J'
      proof lnA lnF done with Pick1-Near-rev lnA p1
      ... | _ , _ , () , _
      proof lnA lnF (step (merge q2' (_ , m'-beam) _) _) =
        let (p' , _ , p1' , eqp , _ , _)          = Pick1-Near-rev lnA p1
            (u  , v , _ , q2 , eqq , _ , _ , _)   = Pick2-Near lnA q2'
            (adp , adb) = fd (ListNear-mono (<⇒≤ δ<δd) lnA)
        in contra-half 0<γ (sb-pair q2) (adb p1' p1 eqp) (adp q2' q2 eqq) (m'-beam p1')
      proof lnA lnF (step (beam {u'} {rest = r'} q1' (_ , m'-beam)) tr) =
        let (p' , _ , p1' , eqp , _ , _)   = Pick1-Near-rev lnA p1
            (u  , r , q1  , eqq , nu' , lnr') = Pick1-Near lnA q1'
            (_ , adb) = fd (ListNear-mono (<⇒≤ δ<δd) lnA)
        in handle p1' eqp q1 eqq (SamePick1? p1 q1) nu' lnr' adb
        where
        handle : ∀ {p' r₁' u r} →
                 (p1' : Pick1 p' _ r₁') → pos1 p1' ≡ pos1 p1 →
                 (q1 : Pick1 u A r) → pos1 q1' ≡ pos1 q1 →
                 Dec (SamePick1 p1 q1) →
                 Nearₚ δ u' u → ListNear δ r' r →
                 (∀ {a' c' a c} (x' : Pick1 a' _ c') (x : Pick1 a A c) → pos1 x' ≡ pos1 x → Near (half γ) (dᵢB a') (dᵢB a)) →
                 JetSetsNear ε J _
        handle p1' eqp q1 eqq (no ¬same) _ _ adb =
          contra-half 0<γ (sb-beam q1 ¬same) (adb p1' p1 eqp) (adb q1' q1 eqq) (m'-beam p1')
        handle _ _ q1 _ (yes same) nu' lnr' _ with SamePick1-eq p1 q1 same
        ... | ≡.refl , ≡.refl =
              fn (ListNear-mono (<⇒≤ δ<δn) lnr')
                 (Near₄-mono (<⇒≤ δ<δn) nu' ∷ ListNear-mono (<⇒≤ δ<δn) lnF)
                 tr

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
GenericEvent-cont {γ} {E} {J} {H} ge hf {ε} 0<ε =
  go₁ (HardFilter-stable (GenericEvent.0<γ ge) J (GenericEvent.awayCut ge) 0<ε)
  where
  go₁ : (Σ Carrier λ δ₁ → (0# < δ₁) ×
          (∀ {J' H₁ H'} → JetSetsNear δ₁ J J' → HardFilter J H₁ → HardFilter J' H' → JetSetsNear ε H₁ H')) →
        Σ Carrier λ δ → (0# < δ) ×
          (∀ {E' J' H'} → ListNear δ E' E → ClustersTo E' J' → HardFilter J' H' → JetSetsNear ε H H')
  go₁ (δ₁ , 0<δ₁ , fhf) = go₂ (GenericTrace-cont (GenericEvent.0<γ ge) (GenericEvent.trace ge) 0<δ₁)
    where
    go₂ : (Σ Carrier λ δ → (0# < δ) ×
            (∀ {E' F' J'} → ListNear δ E' E → ListNear δ F' [] → ClusterTrace (E' , F') ([] , J') → JetSetsNear δ₁ J J')) →
          Σ Carrier λ δ → (0# < δ) ×
            (∀ {E' J' H'} → ListNear δ E' E → ClustersTo E' J' → HardFilter J' H' → JetSetsNear ε H H')
    go₂ (δ , 0<δ , ftr) = δ , 0<δ , λ ln tr' hf' → fhf (ftr ln [] tr') hf hf'
