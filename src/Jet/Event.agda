------------------------------------------------------------------------
-- Events, Jet Sets, Proximity, and Hard-Jet Selection
--
-- Defines events and jet sets as lists of particles modulo setoid
-- permutation, elementwise proximity ListNear, jet-set ε-equivalence
-- JetSetsNear, soft-radiation bounds, and hard-jet filtering.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Physics.Kinematics using (KinematicSpace)

module Jet.Event
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄ pℓ}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (KS  : KinematicSpace OHF pℓ) where

open import Level using (Level; _⊔_; suc)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length; foldr)
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
import Data.List.Relation.Binary.Permutation.Setoid as PermSetoid
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; subst)

open OrderedHeytingField OHF
open import Algebra.OrderedHeytingField.Properties OHF
open import Physics.FourMomentum OHF
open KinematicSpace KS

open PermSetoid Particle-setoid public
  using (_↭_; ↭-refl; ↭-sym; ↭-trans; ↭-isEquivalence; prep; swap; ↭-prep; ↭-swap)
  renaming (refl to ↭-pw; trans to ↭-step-trans)

Event : Set (c ⊔ pℓ)
Event = List Particle

JetSet : Set (c ⊔ pℓ)
JetSet = List Particle

------------------------------------------------------------------------
-- Elementwise proximity and jet-set ε-equivalence
------------------------------------------------------------------------

ListNear : Carrier → List Particle → List Particle → Set (c ⊔ pℓ ⊔ ℓ₃)
ListNear ε = Pointwise (Nearₚ ε)

ListNear-refl : ∀ {ε} → 0# < ε → ∀ xs → ListNear ε xs xs
ListNear-refl 0<ε []       = []
ListNear-refl 0<ε (x ∷ xs) = Near₄-refl 0<ε ∷ ListNear-refl 0<ε xs

ListNear-sym : ∀ {ε xs ys} → ListNear ε xs ys → ListNear ε ys xs
ListNear-sym []       = []
ListNear-sym (n ∷ ns) = Near₄-sym n ∷ ListNear-sym ns

ListNear-trans : ∀ {ε₁ ε₂ xs ys zs} →
                 ListNear ε₁ xs ys → ListNear ε₂ ys zs → ListNear (ε₁ + ε₂) xs zs
ListNear-trans []        []        = []
ListNear-trans (n₁ ∷ l₁) (n₂ ∷ l₂) = Near₄-trans n₁ n₂ ∷ ListNear-trans l₁ l₂

ListNear-mono : ∀ {ε₁ ε₂ xs ys} → ε₁ ≤ ε₂ → ListNear ε₁ xs ys → ListNear ε₂ xs ys
ListNear-mono le []       = []
ListNear-mono le (n ∷ ln) = Near₄-mono le n ∷ ListNear-mono le ln

ListNear-++ : ∀ {ε xs₁ xs₂ ys₁ ys₂} →
              ListNear ε xs₁ ys₁ → ListNear ε xs₂ ys₂ →
              ListNear ε (xs₁ ++ xs₂) (ys₁ ++ ys₂)
ListNear-++ []       l₂ = l₂
ListNear-++ (n ∷ l₁) l₂ = n ∷ ListNear-++ l₁ l₂

private
  ListNear-resp-pw : ∀ {ε xs xs' ys} →
                     Pointwise _≈ₚ_ xs xs' → ListNear ε xs ys → ListNear ε xs' ys
  ListNear-resp-pw []         []       = []
  ListNear-resp-pw (p≈ ∷ pws) (n ∷ ln) = Near₄-resp-≈ p≈ ≈₄-refl n ∷ ListNear-resp-pw pws ln

  ListNear-resp-↭ : ∀ {ε xs xs' ys} →
                    xs ↭ xs' → ListNear ε xs ys →
                    Σ JetSet λ ys' → (ys ↭ ys') × ListNear ε xs' ys'
  ListNear-resp-↭ (↭-pw pw) ln = _ , ↭-refl , ListNear-resp-pw pw ln
  ListNear-resp-↭ (prep x≈ perm) (n ∷ ln) =
    let (ys' , yperm , ln') = ListNear-resp-↭ perm ln
    in _ , ↭-prep _ yperm , Near₄-resp-≈ x≈ ≈₄-refl n ∷ ln'
  ListNear-resp-↭ (swap x≈ y≈ perm) (n₁ ∷ n₂ ∷ ln) =
    let (ys' , yperm , ln') = ListNear-resp-↭ perm ln
    in _ , ↭-swap _ _ yperm ,
       Near₄-resp-≈ y≈ ≈₄-refl n₂ ∷ Near₄-resp-≈ x≈ ≈₄-refl n₁ ∷ ln'
  ListNear-resp-↭ (↭-step-trans p₁ p₂) ln =
    let (ys₁ , yperm₁ , ln₁) = ListNear-resp-↭ p₁ ln
        (ys₂ , yperm₂ , ln₂) = ListNear-resp-↭ p₂ ln₁
    in ys₂ , ↭-trans yperm₁ yperm₂ , ln₂

JetSetsNear : Carrier → JetSet → JetSet → Set (c ⊔ pℓ ⊔ ℓ₁ ⊔ ℓ₃)
JetSetsNear ε J₁ J₂ = Σ JetSet λ J₂' → (J₂ ↭ J₂') × ListNear ε J₁ J₂'

JetSetsNear-refl : ∀ {ε} → 0# < ε → ∀ J → JetSetsNear ε J J
JetSetsNear-refl 0<ε J = J , ↭-refl , ListNear-refl 0<ε J

JetSetsNear-sym : ∀ {ε J₁ J₂} → JetSetsNear ε J₁ J₂ → JetSetsNear ε J₂ J₁
JetSetsNear-sym (J₂' , perm , ln) =
  let (J₁' , perm' , ln') = ListNear-resp-↭ (↭-sym perm) (ListNear-sym ln)
  in J₁' , perm' , ln'

JetSetsNear-trans : ∀ {ε₁ ε₂ J₁ J₂ J₃} →
                    JetSetsNear ε₁ J₁ J₂ → JetSetsNear ε₂ J₂ J₃ →
                    JetSetsNear (ε₁ + ε₂) J₁ J₃
JetSetsNear-trans (J₂' , perm₁ , ln₁) (J₃' , perm₂ , ln₂) =
  let (J₃'' , perm₃ , ln₂') = ListNear-resp-↭ perm₁ ln₂
  in J₃'' , ↭-trans perm₂ perm₃ , ListNear-trans ln₁ ln₂'

JetSetsNear-mono : ∀ {ε₁ ε₂ J₁ J₂} → ε₁ ≤ ε₂ → JetSetsNear ε₁ J₁ J₂ → JetSetsNear ε₂ J₁ J₂
JetSetsNear-mono le (J₂' , perm , ln) = J₂' , perm , ListNear-mono le ln

JetSetsNear-resp-↭ : ∀ {ε J₁ J₁' J₂ J₂'} →
                     J₁ ↭ J₁' → J₂ ↭ J₂' → JetSetsNear ε J₁ J₂ → JetSetsNear ε J₁' J₂'
JetSetsNear-resp-↭ p₁ p₂ (J₂'' , perm , ln) =
  let (J₂''' , perm' , ln') = ListNear-resp-↭ p₁ ln
  in J₂''' , ↭-trans (↭-sym p₂) (↭-trans perm perm') , ln'

------------------------------------------------------------------------
-- Total energy and soft radiation predicates
------------------------------------------------------------------------

sumEnergy : List Particle → Carrier
sumEnergy = foldr (λ p acc → E (mom p) + acc) 0#

IsSoftList : Carrier → List Particle → Set (c ⊔ pℓ ⊔ ℓ₃)
IsSoftList δ S = (sumEnergy S < δ) × All (λ s → Near₄ δ (mom s) 0₄) S

------------------------------------------------------------------------
-- Hard-jet selection (abstract cut on E or pt²)
------------------------------------------------------------------------

record HardCut : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄ ⊔ pℓ)) where
  field
    scaleVal      : Particle → Carrier
    scaleVal-cong : ∀ {p q} → p ≈ₚ q → scaleVal p ≈ scaleVal q
    scaleVal-cont : ∀ p {ε} → 0# < ε →
                    Σ Carrier λ δ →
                      (0# < δ) ×
                      (∀ q → Nearₚ δ q p → Near ε (scaleVal q) (scaleVal p))
    cut            : Carrier
    0<cut          : 0# < cut
    soft-below-cut : Σ Carrier λ δ →
                       (0# < δ) ×
                       (∀ p → Near₄ δ (mom p) 0₄ → scaleVal p < cut)

  IsHard : Particle → Set ℓ₄
  IsHard p = cut ≤ scaleVal p

  IsSoft : Particle → Set ℓ₃
  IsSoft p = scaleVal p < cut

  -- Margin γ away from the hard-jet cut
  AwayFromCut : Carrier → Particle → Set ℓ₄
  AwayFromCut γ p = (cut + γ ≤ scaleVal p) ⊎ (scaleVal p + γ ≤ cut)

  -- Relational hard-jet filter: H is the sublist of hard jets in J
  data HardFilter : JetSet → JetSet → Set (c ⊔ pℓ ⊔ ℓ₃ ⊔ ℓ₄) where
    []   : HardFilter [] []
    keep : ∀ {p J H} → IsHard p → HardFilter J H → HardFilter (p ∷ J) (p ∷ H)
    drop : ∀ {p J H} → IsSoft p → HardFilter J H → HardFilter (p ∷ J) H

  HardFilter-unique : ∀ {J H₁ H₂} → HardFilter J H₁ → HardFilter J H₂ → H₁ ↭ H₂
  HardFilter-unique []            []            = ↭-refl
  HardFilter-unique (keep _ hf₁)  (keep _ hf₂)  = ↭-prep _ (HardFilter-unique hf₁ hf₂)
  HardFilter-unique (keep h₁ _)   (drop s₂ _)   = ⊥-elim (≤⇒≯ h₁ s₂)
  HardFilter-unique (drop s₁ _)   (keep h₂ _)   = ⊥-elim (≤⇒≯ h₂ s₁)
  HardFilter-unique (drop _ hf₁)  (drop _ hf₂)  = HardFilter-unique hf₁ hf₂

  private
    IsHard-resp-≈ : ∀ {p q} → p ≈ₚ q → IsHard p → IsHard q
    IsHard-resp-≈ p≈q h = ≤-respʳ-≈ (scaleVal-cong p≈q) h

    IsSoft-resp-≈ : ∀ {p q} → p ≈ₚ q → IsSoft p → IsSoft q
    IsSoft-resp-≈ p≈q s = <-respˡ-≈ (scaleVal-cong p≈q) s

    HardFilter-pw : ∀ {J₁ J₂ H₁} → Pointwise _≈ₚ_ J₁ J₂ → HardFilter J₁ H₁ →
                    Σ JetSet λ H₂ → (H₁ ↭ H₂) × HardFilter J₂ H₂
    HardFilter-pw []         []           = [] , ↭-refl , []
    HardFilter-pw (p≈ ∷ pws) (keep h hf)  =
      let (H₂ , perm , hf₂) = HardFilter-pw pws hf
      in _ , prep p≈ perm , keep (IsHard-resp-≈ p≈ h) hf₂
    HardFilter-pw (p≈ ∷ pws) (drop s hf)  =
      let (H₂ , perm , hf₂) = HardFilter-pw pws hf
      in H₂ , perm , drop (IsSoft-resp-≈ p≈ s) hf₂

  HardFilter-perm : ∀ {J₁ J₂ H₁} → J₁ ↭ J₂ → HardFilter J₁ H₁ →
                    Σ JetSet λ H₂ → (H₁ ↭ H₂) × HardFilter J₂ H₂
  HardFilter-perm (↭-pw pw) hf = HardFilter-pw pw hf
  HardFilter-perm (prep p≈ perm) (keep h hf) =
    let (H₂ , hperm , hf₂) = HardFilter-perm perm hf
    in _ , prep p≈ hperm , keep (IsHard-resp-≈ p≈ h) hf₂
  HardFilter-perm (prep p≈ perm) (drop s hf) =
    let (H₂ , hperm , hf₂) = HardFilter-perm perm hf
    in H₂ , hperm , drop (IsSoft-resp-≈ p≈ s) hf₂
  HardFilter-perm (swap x≈ y≈ perm) (keep hx (keep hy hf)) =
    let (H₂ , hperm , hf₂) = HardFilter-perm perm hf
    in _ , swap x≈ y≈ hperm , keep (IsHard-resp-≈ y≈ hy) (keep (IsHard-resp-≈ x≈ hx) hf₂)
  HardFilter-perm (swap x≈ y≈ perm) (keep hx (drop sy hf)) =
    let (H₂ , hperm , hf₂) = HardFilter-perm perm hf
    in _ , prep x≈ hperm , drop (IsSoft-resp-≈ y≈ sy) (keep (IsHard-resp-≈ x≈ hx) hf₂)
  HardFilter-perm (swap x≈ y≈ perm) (drop sx (keep hy hf)) =
    let (H₂ , hperm , hf₂) = HardFilter-perm perm hf
    in _ , prep y≈ hperm , keep (IsHard-resp-≈ y≈ hy) (drop (IsSoft-resp-≈ x≈ sx) hf₂)
  HardFilter-perm (swap x≈ y≈ perm) (drop sx (drop sy hf)) =
    let (H₂ , hperm , hf₂) = HardFilter-perm perm hf
    in H₂ , hperm , drop (IsSoft-resp-≈ y≈ sy) (drop (IsSoft-resp-≈ x≈ sx) hf₂)
  HardFilter-perm (↭-step-trans p₁ p₂) hf =
    let (H₂ , hperm₁ , hf₂) = HardFilter-perm p₁ hf
        (H₃ , hperm₂ , hf₃) = HardFilter-perm p₂ hf₂
    in H₃ , ↭-trans hperm₁ hperm₂ , hf₃

  private

    HardFilter-ListNear-stable :
      ∀ {γ} → 0# < γ → ∀ J → All (AwayFromCut γ) J →
      ∀ {ε} → 0# < ε →
      Σ Carrier λ δ →
        (0# < δ) ×
        (∀ {J'' H H''} → ListNear δ J J'' → HardFilter J H → HardFilter J'' H'' →
         ListNear ε H H'')
    HardFilter-ListNear-stable 0<γ [] [] {ε} 0<ε =
      ε , 0<ε , λ { [] [] [] → [] }
    HardFilter-ListNear-stable {γ} 0<γ (p ∷ ps) (away-p ∷ away-ps) {ε} 0<ε =
      let (δp , 0<δp , fp) = scaleVal-cont p 0<γ
          (δs , 0<δs , fs) = HardFilter-ListNear-stable 0<γ ps away-ps 0<ε
          (δ₁ , 0<δ₁ , δ₁<δp , δ₁<δs) = both< 0<δp 0<δs
          (δ  , 0<δ  , δ<δ₁  , δ<ε)   = both< 0<δ₁ 0<ε
      in δ , 0<δ , λ { {p' ∷ ps'} (np ∷ nps) hf hf' →
        let near-sv : Near γ (scaleVal p') (scaleVal p)
            near-sv = fp p' (Near₄-mono (<⇒≤ (<-trans δ<δ₁ δ₁<δp)) (Near₄-sym np))
            rest-ln : ∀ {H₁ H₂} → HardFilter ps H₁ → HardFilter ps' H₂ → ListNear ε H₁ H₂
            rest-ln hf₁ hf₂ = fs (ListNear-mono (<⇒≤ (<-trans δ<δ₁ δ₁<δs)) nps) hf₁ hf₂
        in step away-p near-sv (Near₄-mono (<⇒≤ δ<ε) np) hf hf' rest-ln }
      where
      step : ∀ {p' ps' H H''} →
             AwayFromCut γ p → Near γ (scaleVal p') (scaleVal p) → Nearₚ ε p p' →
             HardFilter (p ∷ ps) H → HardFilter (p' ∷ ps') H'' →
             (∀ {H₁ H₂} → HardFilter ps H₁ → HardFilter ps' H₂ → ListNear ε H₁ H₂) →
             ListNear ε H H''
      step {p'} (inj₁ cut+γ≤sv) (-γ< , _) np′ (keep _ hf₁) (keep _ hf₂) rest =
        np′ ∷ rest hf₁ hf₂
      step {p'} (inj₁ cut+γ≤sv) (-γ< , _) _ (keep _ _) (drop sv'<cut _) _ =
        let eq : scaleVal p' - cut ≈ (scaleVal p - (cut + γ)) + ((scaleVal p' - scaleVal p) - (- γ))
            eq = ring-solve
            0<sv'-cut : 0# < scaleVal p' - cut
            0<sv'-cut = <-respʳ-≈ (sym eq)
                          (<-respˡ-≈ (+-identityˡ 0#)
                            (+-mono-≤-< (≤-respˡ-≈ (-‿inverseʳ (cut + γ)) (+-monoʳ-≤ (- (cut + γ)) cut+γ≤sv))
                                        (x<y⇒0<y-x -γ<)))
        in ⊥-elim (<-asym (0<y-x⇒x<y 0<sv'-cut) sv'<cut)
      step (inj₁ cut+γ≤sv) _ _ (drop sv<cut _) _ _ =
        let cut<sv : cut < scaleVal p
            cut<sv = <-≤-trans (<-respˡ-≈ (+-identityʳ cut) (+-monoˡ-< cut 0<γ)) cut+γ≤sv
        in ⊥-elim (<-asym cut<sv sv<cut)
      step (inj₂ sv+γ≤cut) _ _ (keep cut≤sv _) _ _ =
        let sv<cut : scaleVal p < cut
            sv<cut = <-≤-trans (<-respˡ-≈ (+-identityʳ (scaleVal p)) (+-monoˡ-< (scaleVal p) 0<γ)) sv+γ≤cut
        in ⊥-elim (≤⇒≯ cut≤sv sv<cut)
      step {p'} (inj₂ sv+γ≤cut) (_ , <γ) _ (drop _ _) (keep cut≤sv' _) _ =
        let eq : cut - scaleVal p' ≈ (cut - (scaleVal p + γ)) + (γ - (scaleVal p' - scaleVal p))
            eq = ring-solve
            0<cut-sv' : 0# < cut - scaleVal p'
            0<cut-sv' = <-respʳ-≈ (sym eq)
                          (<-respˡ-≈ (+-identityˡ 0#)
                            (+-mono-≤-< (≤-respˡ-≈ (-‿inverseʳ (scaleVal p + γ)) (+-monoʳ-≤ (- (scaleVal p + γ)) sv+γ≤cut))
                                        (x<y⇒0<y-x <γ)))
        in ⊥-elim (≤⇒≯ cut≤sv' (0<y-x⇒x<y 0<cut-sv'))
      step (inj₂ _) _ _ (drop _ hf₁) (drop _ hf₂) rest = rest hf₁ hf₂

  HardFilter-++-soft : ∀ {X S H} → All IsSoft S → HardFilter (X ++ S) H → HardFilter X H
  HardFilter-++-soft {[]}     softs hf          = subst (HardFilter []) (all-soft-empty softs hf) []
    where
    all-soft-empty : ∀ {S H} → All IsSoft S → HardFilter S H → [] ≡ H
    all-soft-empty []       []          = ≡.refl
    all-soft-empty (s ∷ _)  (keep h _)  = ⊥-elim (≤⇒≯ h s)
    all-soft-empty (_ ∷ ss) (drop _ hf) = all-soft-empty ss hf
  HardFilter-++-soft {x ∷ xs} softs (keep h hf) = keep h (HardFilter-++-soft softs hf)
  HardFilter-++-soft {x ∷ xs} softs (drop s hf) = drop s (HardFilter-++-soft softs hf)

  HardFilter-stable :
    ∀ {γ} → 0# < γ → ∀ J → All (AwayFromCut γ) J →
    ∀ {ε} → 0# < ε →
    Σ Carrier λ δ →
      (0# < δ) ×
      (∀ {J' H H'} → JetSetsNear δ J J' → HardFilter J H → HardFilter J' H' →
       JetSetsNear ε H H')
  HardFilter-stable 0<γ J away 0<ε =
    let (δ , 0<δ , f) = HardFilter-ListNear-stable 0<γ J away 0<ε
    in δ , 0<δ , λ { (J'' , perm , ln) hf hf' →
      let (H'' , hperm , hf'') = HardFilter-perm perm hf'
      in H'' , hperm , f ln hf hf'' }
