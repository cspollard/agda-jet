------------------------------------------------------------------------
-- Stuttering Bisimulation Framework for Multi-Emission Infrared Safety
--
-- Defines PerturbedSim relating an unperturbed state (A, F) of a hard
-- event E to a perturbed state (A', F') of E ++ S, and proves the
-- generic multi-emission infrared safety theorem for any sequential
-- recombination algorithm with E-scheme recombination, continuous
-- distances, physical particles, and a HardCut satisfying soft-below-cut.
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.OrderedHeytingField using (OrderedHeytingField)
open import Physics.Kinematics using (KinematicSpace)
open import Jet.Recombination as Rec using ()
open import Jet.Event as EvMod using ()
open import Jet.SequentialRecombination as SRMod using ()

module Jet.Safety.Simulation
  {c ℓ₁ ℓ₂ ℓ₃ ℓ₄ pℓ rℓ}
  (OHF : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₄)
  (KS  : KinematicSpace OHF pℓ)
  (RS  : Rec.Abstract.RecombinationScheme OHF KS rℓ)
  (DM  : SRMod.DistanceMeasure OHF KS RS)
  (HC  : EvMod.HardCut OHF KS) where

open import Level using (_⊔_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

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
open import Jet.Safety.Continuity OHF KS RS DM HC

------------------------------------------------------------------------
-- Simulation invariant: A' = A'_hard ++ A'_soft, F' = F'_hard ++ F'_soft
------------------------------------------------------------------------

record PerturbedSim
  (η δs : Carrier) (s s' : ClusterState) : Set (c ⊔ pℓ ⊔ ℓ₁ ⊔ ℓ₃ ⊔ ℓ₄) where
  field
    A'-hard    : List Particle
    A'-soft    : List Particle
    A'-part    : proj₁ s' ↭ A'-hard ++ A'-soft
    A'-near    : ListNear η A'-hard (proj₁ s)
    A'-sBnd    : IsSoftList δs A'-soft

    F'-hard    : List Particle
    F'-soft    : List Particle
    F'-part    : proj₂ s' ↭ F'-hard ++ F'-soft
    F'-near    : ListNear η F'-hard (proj₂ s)
    F'-softCut : All IsSoft F'-soft

------------------------------------------------------------------------
-- Private helpers: list/permutation/Pick splitting & physical bounds
------------------------------------------------------------------------

private
  suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-inj ≡.refl = ≡.refl

  pw-length : ∀ {xs ys} → Pointwise _≈ₚ_ xs ys → length xs ≡ length ys
  pw-length []        = ≡.refl
  pw-length (_ ∷ pws) = cong suc (pw-length pws)

  ↭-length : ∀ {xs ys} → xs ↭ ys → length xs ≡ length ys
  ↭-length (↭-pw pw)            = pw-length pw
  ↭-length (prep _ p)           = cong suc (↭-length p)
  ↭-length (swap _ _ p)         = cong (λ n → suc (suc n)) (↭-length p)
  ↭-length (↭-step-trans p₁ p₂) = ≡.trans (↭-length p₁) (↭-length p₂)

  ++-permˡ : ∀ {xs₁ xs₂} (ys : List Particle) → xs₁ ↭ xs₂ → (xs₁ ++ ys) ↭ (xs₂ ++ ys)
  ++-permˡ ys (↭-pw [])            = ↭-refl
  ++-permˡ ys (↭-pw (p≈ ∷ pws))    = prep p≈ (++-permˡ ys (↭-pw pws))
  ++-permˡ ys (prep p≈ perm)       = prep p≈ (++-permˡ ys perm)
  ++-permˡ ys (swap x≈ y≈ perm)    = swap x≈ y≈ (++-permˡ ys perm)
  ++-permˡ ys (↭-step-trans p₁ p₂) = ↭-trans (++-permˡ ys p₁) (++-permˡ ys p₂)

  cons-++ : ∀ (xs : List Particle) (y : Particle) (ys : List Particle) →
            (y ∷ (xs ++ ys)) ↭ (xs ++ (y ∷ ys))
  cons-++ []       y ys = ↭-refl
  cons-++ (x ∷ xs) y ys = ↭-trans (↭-swap y x ↭-refl) (↭-prep x (cons-++ xs y ys))

  Pick1-++ˡ : ∀ {x H R} (S : List Particle) → Pick1 x H R → Pick1 x (H ++ S) (R ++ S)
  Pick1-++ˡ S here      = here
  Pick1-++ˡ S (there p) = there (Pick1-++ˡ S p)

  Pick2-++ˡ : ∀ {x y H R} (S : List Particle) → Pick2 x y H R → Pick2 x y (H ++ S) (R ++ S)
  Pick2-++ˡ S (pick2 p₁ p₂) = pick2 (Pick1-++ˡ S p₁) (Pick1-++ˡ S p₂)

  IsMinDist-++ˡ : ∀ {d H S} → IsMinDist d (H ++ S) → IsMinDist d H
  IsMinDist-++ˡ {S = S} (mp , mb) = (λ p2 → mp (Pick2-++ˡ S p2)) , (λ p1 → mb (Pick1-++ˡ S p1))

  Split1 : Particle → List Particle → List Particle → List Particle → Set _
  Split1 x H S R =
    (Σ (List Particle) λ Rₕ → Pick1 x H Rₕ × (R ≡ Rₕ ++ S))
    ⊎
    (Σ (List Particle) λ Rₛ → Pick1 x S Rₛ × (R ≡ H ++ Rₛ))

  map-split1 : ∀ {x h hs S R} → Split1 x hs S R → Split1 x (h ∷ hs) S (h ∷ R)
  map-split1 {h = h} (inj₁ (Rₕ , pₕ , eq)) = inj₁ (h ∷ Rₕ , there pₕ , cong (h ∷_) eq)
  map-split1 {h = h} (inj₂ (Rₛ , pₛ , eq)) = inj₂ (Rₛ , pₛ , cong (h ∷_) eq)

  Pick1-split-++ : ∀ {x R} (H S : List Particle) → Pick1 x (H ++ S) R → Split1 x H S R
  Pick1-split-++ []       S p         = inj₂ (_ , p , ≡.refl)
  Pick1-split-++ (h ∷ hs) S here      = inj₁ (hs , here , ≡.refl)
  Pick1-split-++ (h ∷ hs) S (there p) = map-split1 (Pick1-split-++ hs S p)

  insertAt : ∀ {x xs r} → Pick1 x xs r → Particle → List Particle
  insertAt {r = r} here           y = y ∷ r
  insertAt {xs = z ∷ _} (there p) y = z ∷ insertAt p y

  insertAt-↭ : ∀ {x xs r} (p : Pick1 x xs r) (y : Particle) → (y ∷ r) ↭ insertAt p y
  insertAt-↭ here           y = ↭-refl
  insertAt-↭ {xs = z ∷ _} (there p) y =
    ↭-trans (↭-swap y z ↭-refl) (↭-prep z (insertAt-↭ p y))

  insertAt-Near :
    ∀ {η' x xs r h A R} (p : Pick1 x xs r) (q : Pick1 h A R) →
    pos1 p ≡ pos1 q → ∀ {y} → Nearₚ η' y h → ListNear η' r R →
    ListNear η' (insertAt p y) A
  insertAt-Near here      here      _  ny lnr       = ny ∷ lnr
  insertAt-Near here      (there _) () _  _
  insertAt-Near (there _) here      () _  _
  insertAt-Near (there p) (there q) eq ny (n ∷ lnr) = n ∷ insertAt-Near p q (suc-inj eq) ny lnr

  ----------------------------------------------------------------------
  -- Physical 4-momentum component bounds
  ----------------------------------------------------------------------

  sq≤e²⇒bounds : ∀ {x e} → 0# < e → x * x ≤ e * e → (- e ≤ x) × (x ≤ e)
  sq≤e²⇒bounds {x} {e} 0<e x²≤e² = lo , hi
    where
    hi : x ≤ e
    hi = ≯⇒≤ λ e<x →
      let 0<x = <-trans 0<e e<x
          e²<x² = <-trans (*-monoˡ-<-pos 0<e e<x) (*-monoʳ-<-pos 0<x e<x)
      in ≤⇒≯ x²≤e² e²<x²
    lo : - e ≤ x
    lo = ≯⇒≤ λ x<-e →
      let eq : (- x) - e ≈ (- e) - x
          eq = ring-solve
          e<-x : e < - x
          e<-x = solve-< eq (x<y⇒0<y-x x<-e)
          0<-x = <-trans 0<e e<-x
          e²<nx² = <-trans (*-monoˡ-<-pos 0<e e<-x) (*-monoʳ-<-pos 0<-x e<-x)
          eq-sq : (- x) * (- x) ≈ x * x
          eq-sq = ring-solve
      in ≤⇒≯ x²≤e² (<-respʳ-≈ eq-sq e²<nx²)

  phys-comp-bounds : ∀ {p} → IsPhysical p →
                     (- E p ≤ px p × px p ≤ E p) ×
                     (- E p ≤ py p × py p ≤ E p) ×
                     (- E p ≤ pz p × pz p ≤ E p)
  phys-comp-bounds {p} (0<E , 0≤m²) =
    sq≤e²⇒bounds 0<E px²≤E² , sq≤e²⇒bounds 0<E py²≤E² , sq≤e²⇒bounds 0<E pz²≤E²
    where
    ∣p∣²≤E² : ∣p∣² p ≤ E p * E p
    ∣p∣²≤E² = solve-≤ refl 0≤m²
    px²≤E² : px p * px p ≤ E p * E p
    px²≤E² = ≤-trans (≤-respˡ-≈ (+-identityʳ _) (+-monoˡ-≤ (px p * px p) (0≤x² (py p))))
               (≤-trans (≤-respˡ-≈ (+-identityʳ _) (+-monoˡ-≤ (px p * px p + py p * py p) (0≤x² (pz p)))) ∣p∣²≤E²)
    py²≤E² : py p * py p ≤ E p * E p
    py²≤E² = ≤-trans (≤-respˡ-≈ (+-identityˡ _) (+-monoʳ-≤ (py p * py p) (0≤x² (px p))))
               (≤-trans (≤-respˡ-≈ (+-identityʳ _) (+-monoˡ-≤ (px p * px p + py p * py p) (0≤x² (pz p)))) ∣p∣²≤E²)
    pz²≤E² : pz p * pz p ≤ E p * E p
    pz²≤E² = ≤-trans (≤-respˡ-≈ (+-identityˡ _) (+-monoʳ-≤ (pz p * pz p)
                        (≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤ (0≤x² (px p)) (0≤x² (py p))))))
                     ∣p∣²≤E²

  phys-near-0₄ : ∀ {δ p} → IsPhysical p → E p < δ → Near₄ δ p 0₄
  phys-near-0₄ {δ} {p} phys@(0<E , _) E<δ =
    let (loX , hiX) , (loY , hiY) , (loZ , hiZ) = phys-comp-bounds phys
        loE : - E p ≤ E p
        loE = <⇒≤ (<-trans (<-resp₂ (+-identityˡ (- E p)) (-‿inverseʳ (E p)) (+-monoʳ-< (- (E p)) 0<E)) 0<E)
    in mkNear₄ (mk loE ≤-refl) (mk loX hiX) (mk loY hiY) (mk loZ hiZ)
    where
    mk : ∀ {x} → - E p ≤ x → x ≤ E p → Near δ x 0#
    mk {x} lo hi =
      <-respʳ-≈ eq (<-≤-trans (solve-< eq-neg (x<y⇒0<y-x E<δ)) lo) ,
      <-respˡ-≈ eq (≤-<-trans hi E<δ)
      where
      eq : x ≈ x - 0#
      eq = ring-solve
      eq-neg : (- E p) - (- δ) ≈ δ - E p
      eq-neg = ring-solve

  phys-absorb : ∀ {η h' h s} → Near₄ η h' h → IsPhysical s →
                Near₄ (η + E s) (h' +₄ s) h
  phys-absorb {η} {h'} {h} {s} (mkNear₄ nE nX nY nZ) phys@(0<E , _) =
    let (loX , hiX) , (loY , hiY) , (loZ , hiZ) = phys-comp-bounds phys
        loE : - E s ≤ E s
        loE = <⇒≤ (<-trans (<-resp₂ (+-identityˡ (- E s)) (-‿inverseʳ (E s)) (+-monoʳ-< (- (E s)) 0<E)) 0<E)
    in mkNear₄ (add-comp nE loE ≤-refl) (add-comp nX loX hiX) (add-comp nY loY hiY) (add-comp nZ loZ hiZ)
    where
    add-comp : ∀ {a b c} → Near η a b → - E s ≤ c → c ≤ E s → Near (η + E s) (a + c) b
    add-comp {a} {b} {c} (-η<a-b , a-b<η) lo hi =
      <-resp₂ eqL eqR (+-mono-<-≤ -η<a-b lo) ,
      <-respˡ-≈ eqR (+-mono-<-≤ a-b<η hi)
      where
      eqL : (- η) + (- E s) ≈ - (η + E s)
      eqL = ring-solve
      eqR : (a - b) + c ≈ (a + c) - b
      eqR = ring-solve

  ----------------------------------------------------------------------
  -- Distance comparison contradiction under AllDistNear (half γ)
  ----------------------------------------------------------------------

  half-contra : ∀ {γ x y x' y'} →
                0# < γ → x + γ ≤ y →
                Near (half γ) x' x → Near (half γ) y' y →
                y' ≤ x' → ∀ {a} {A : Set a} → A
  half-contra {γ} {x} {y} {x'} {y'} 0<γ x+γ≤y (_ , x'-x<h) (-h<y'-y , _) y'≤x' =
    ⊥-elim (≤⇒≯ y'≤x' (0<y-x⇒x<y (<-respʳ-≈ eq 0<rhs)))
    where
    open ≈-Reasoning setoid
    0≤y-x-γ : 0# ≤ y - (x + γ)
    0≤y-x-γ = ≤-respˡ-≈ (-‿inverseʳ (x + γ)) (+-monoʳ-≤ (- (x + γ)) x+γ≤y)
    0<t1 : 0# < half γ - (x' - x)
    0<t1 = x<y⇒0<y-x x'-x<h
    0<t2 : 0# < (y' - y) - (- half γ)
    0<t2 = x<y⇒0<y-x -h<y'-y
    0<rhs : 0# < (y - (x + γ)) + ((half γ - (x' - x)) + ((y' - y) - (- half γ)))
    0<rhs = <-respˡ-≈ (+-identityˡ 0#)
              (+-mono-≤-< 0≤y-x-γ (<-respˡ-≈ (+-identityˡ 0#) (+-mono-< 0<t1 0<t2)))
    eq1 : (y - (x + γ)) + ((half γ - (x' - x)) + ((y' - y) - (- half γ)))
        ≈ (y' - x') + ((half γ + half γ) - γ)
    eq1 = ring-solve
    eq : (y - (x + γ)) + ((half γ - (x' - x)) + ((y' - y) - (- half γ))) ≈ y' - x'
    eq = begin
      (y - (x + γ)) + ((half γ - (x' - x)) + ((y' - y) - (- half γ)))
        ≈⟨ eq1 ⟩
      (y' - x') + ((half γ + half γ) - γ)
        ≈⟨ +-congˡ (+-congʳ (half+half≈id γ)) ⟩
      (y' - x') + (γ - γ)
        ≈⟨ +-congˡ (-‿inverseʳ γ) ⟩
      (y' - x') + 0#
        ≈⟨ +-identityʳ (y' - x') ⟩
      y' - x'
        ∎

------------------------------------------------------------------------
-- Core Stuttering Bisimulation Engine (parameterized by valid⇒phys)
------------------------------------------------------------------------

module WithPhysical (valid⇒phys : ∀ p → IsPhysical (mom p)) where

  private
    Result : Carrier → JetSet → JetSet → Set _
    Result ε J J' =
      Σ JetSet λ J'-hard → Σ JetSet λ J'-soft →
        (J' ↭ J'-hard ++ J'-soft) ×
        ListNear ε J'-hard J ×
        All IsSoft J'-soft

    SimCont : ClusterState → JetSet → Carrier → Set _
    SimCont s J ε =
      Σ Carrier λ δ → (0# < δ) ×
        (∀ {η δs A' F' J'} →
          0# < η → η + δs ≤ δ →
          PerturbedSim η δs s (A' , F') →
          ClusterTrace (A' , F') ([] , J') →
          Result ε J J')

    0≤sumEnergy : ∀ S → 0# ≤ sumEnergy S
    0≤sumEnergy []       = ≤-refl
    0≤sumEnergy (s ∷ ss) =
      ≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤ (<⇒≤ (proj₁ (valid⇒phys s))) (0≤sumEnergy ss))

    sumEnergy-pick : ∀ {s S R} → Pick1 s S R → sumEnergy S ≈ E (mom s) + sumEnergy R
    sumEnergy-pick here = refl
    sumEnergy-pick {s} (there {y = y} {ys = ys} p) =
      trans (+-congˡ (sumEnergy-pick p)) eq
      where
      eq : E (mom y) + (E (mom s) + sumEnergy ys) ≈ E (mom s) + (E (mom y) + sumEnergy ys)
      eq = ring-solve

    sumEnergy-pick2 : ∀ {s₁ s₂ S R} → Pick2 s₁ s₂ S R →
                      sumEnergy S ≈ E (mom s₁) + (E (mom s₂) + sumEnergy R)
    sumEnergy-pick2 (pick2 p₁ p₂) =
      trans (sumEnergy-pick p₁) (+-congˡ (sumEnergy-pick p₂))

    sumEnergy-all-soft : ∀ {δ} S → sumEnergy S < δ → All (λ s → Near₄ δ (mom s) 0₄) S
    sumEnergy-all-soft []       _    = []
    sumEnergy-all-soft {δ} (s ∷ ss) sum< =
      let Es<δ : E (mom s) < δ
          Es<δ = ≤-<-trans (≤-respˡ-≈ (+-identityʳ _) (+-monoˡ-≤ (E (mom s)) (0≤sumEnergy ss))) sum<
          ss<δ : sumEnergy ss < δ
          ss<δ = ≤-<-trans (≤-respˡ-≈ (+-identityˡ _) (+-monoʳ-≤ (sumEnergy ss) (<⇒≤ (proj₁ (valid⇒phys s))))) sum<
      in phys-near-0₄ (valid⇒phys s) Es<δ ∷ sumEnergy-all-soft ss ss<δ

    mkSoftList : ∀ {δ} S → sumEnergy S < δ → IsSoftList δ S
    mkSoftList S sum< = sum< , sumEnergy-all-soft S sum<

    --------------------------------------------------------------------
    -- Flat step-preservation lemmas (no deep nested closures!)
    --------------------------------------------------------------------

    -- Stuttering Case 1: soft-soft merge preserves PerturbedSim
    sim-soft-soft :
      ∀ {η δs A F Aₕ Aₛ Fₕ Fₛ s₁ s₂ Rₛ} →
      ListNear η Aₕ A → IsSoftList δs Aₛ →
      ListNear η Fₕ F → All IsSoft Fₛ →
      (p2ₛ : Pick2 s₁ s₂ Aₛ Rₛ) → (can' : CanCombine s₁ s₂) →
      PerturbedSim η δs (A , F) (combine s₁ s₂ can' ∷ (Aₕ ++ Rₛ) , Fₕ ++ Fₛ)
    sim-soft-soft {Aₕ = Aₕ} {Aₛ} {Fₕ} {Fₛ} {s₁} {s₂} {Rₛ} Anear sBnd Fnear Fsc p2ₛ can' =
      let y = combine s₁ s₂ can'
          eqE : E (mom y) + sumEnergy Rₛ ≈ sumEnergy Aₛ
          eqE = trans (+-congʳ (E≈ (combine-mom s₁ s₂ can')))
                      (trans (+-assoc _ _ _) (sym (sumEnergy-pick2 p2ₛ)))
          sum'<δs : sumEnergy (y ∷ Rₛ) < _
          sum'<δs = <-respˡ-≈ (sym eqE) (proj₁ sBnd)
      in record
        { A'-hard = Aₕ ; A'-soft = y ∷ Rₛ ; A'-part = cons-++ Aₕ y Rₛ
        ; A'-near = Anear ; A'-sBnd = mkSoftList (y ∷ Rₛ) sum'<δs
        ; F'-hard = Fₕ ; F'-soft = Fₛ ; F'-part = ↭-refl
        ; F'-near = Fnear ; F'-softCut = Fsc
        }

    -- Stuttering Case 2: soft-hard merge conserves η + δs
    sim-soft-hard :
      ∀ {η δs δ A F Aₕ Aₛ Fₕ Fₛ h' s Rₕ Rₛ} →
      0# < η → η + δs ≤ δ →
      ListNear η Aₕ A → IsSoftList δs Aₛ →
      ListNear η Fₕ F → All IsSoft Fₛ →
      (p1ₕ : Pick1 h' Aₕ Rₕ) → (p1ₛ : Pick1 s Aₛ Rₛ) →
      (y : Particle) → mom y ≈₄ (mom h' +₄ mom s) →
      Σ Carrier λ η' → Σ Carrier λ δs' →
        (0# < η') × (η' + δs' ≤ δ) ×
        PerturbedSim η' δs' (A , F) (y ∷ (Rₕ ++ Rₛ) , Fₕ ++ Fₛ)
    sim-soft-hard {η} {δs} {δ} {A} {F} {Aₕ} {Aₛ} {Fₕ} {Fₛ} {h'} {s} {Rₕ} {Rₛ}
                  0<η bnd Anear sBnd Fnear Fsc p1ₕ p1ₛ y y≈ =
      let (h , R , p1A , eq1 , nh , lnR) = Pick1-Near Anear p1ₕ
          Es = E (mom s)
          0<Es = proj₁ (valid⇒phys s)
          η' = η + Es
          δs' = δs - Es
          0<η' = <-respˡ-≈ (+-identityˡ 0#) (+-mono-< 0<η 0<Es)
          η≤η' : η ≤ η'
          η≤η' = ≤-respˡ-≈ (+-identityʳ η) (+-monoˡ-≤ η (<⇒≤ 0<Es))
          eq-sum : (η + Es) + (δs - Es) ≈ η + δs
          eq-sum = ring-solve
          bnd' : η' + δs' ≤ δ
          bnd' = ≤-respˡ-≈ (sym eq-sum) bnd
          eq2' : δs - (Es + sumEnergy Rₛ) ≈ (δs - Es) - sumEnergy Rₛ
          eq2' = ring-solve
          eq-neg : δs - sumEnergy Aₛ ≈ (δs - Es) - sumEnergy Rₛ
          eq-neg = trans (+-congˡ (-‿cong (sumEnergy-pick p1ₛ))) eq2'
          sumR<δs' : sumEnergy Rₛ < δs'
          sumR<δs' = 0<y-x⇒x<y (<-respʳ-≈ eq-neg (x<y⇒0<y-x (proj₁ sBnd)))
          ny : Nearₚ η' y h
          ny = Near₄-resp-≈ (≈₄-sym y≈) ≈₄-refl (phys-absorb nh (valid⇒phys s))
      in η' , δs' , 0<η' , bnd' , record
        { A'-hard = insertAt p1ₕ y ; A'-soft = Rₛ ; A'-part = ++-permˡ Rₛ (insertAt-↭ p1ₕ y)
        ; A'-near = insertAt-Near p1ₕ p1A eq1 ny (ListNear-mono η≤η' lnR)
        ; A'-sBnd = mkSoftList Rₛ sumR<δs'
        ; F'-hard = Fₕ ; F'-soft = Fₛ ; F'-part = ↭-refl
        ; F'-near = ListNear-mono η≤η' Fnear ; F'-softCut = Fsc
        }

    -- Stuttering Case 3: soft-beam promotion drops s into F'-soft
    sim-soft-beam :
      ∀ {η δs δ δsoft A F Aₕ Aₛ Fₕ Fₛ s Rₛ} →
      0# < η → η + δs ≤ δ → δ < δsoft →
      (∀ p → Near₄ δsoft (mom p) 0₄ → scaleVal p < cut) →
      ListNear η Aₕ A → IsSoftList δs Aₛ →
      ListNear η Fₕ F → All IsSoft Fₛ →
      (p1ₛ : Pick1 s Aₛ Rₛ) →
      PerturbedSim η δs (A , F) (Aₕ ++ Rₛ , s ∷ (Fₕ ++ Fₛ))
    sim-soft-beam {η} {δs} {δ} {δsoft} {Aₕ = Aₕ} {Aₛ} {Fₕ} {Fₛ} {s} {Rₛ}
                  0<η bnd δ<δsoft fsoft Anear sBnd Fnear Fsc p1ₛ =
      let sum'<δs : sumEnergy Rₛ < δs
          sum'<δs = ≤-<-trans (≤-respʳ-≈ (sym (sumEnergy-pick p1ₛ))
                      (≤-respˡ-≈ (+-identityˡ _) (+-monoʳ-≤ _ (<⇒≤ (proj₁ (valid⇒phys s))))))
                      (proj₁ sBnd)
          δs<δsoft : δs < δsoft
          δs<δsoft = <-≤-trans (<-≤-trans (<-respˡ-≈ (+-identityˡ δs) (+-monoʳ-< δs 0<η)) bnd) (<⇒≤ δ<δsoft)
          Es<δs : E (mom s) < δs
          Es<δs = ≤-<-trans (≤-respʳ-≈ (sym (sumEnergy-pick p1ₛ))
                    (≤-respˡ-≈ (+-identityʳ _) (+-monoˡ-≤ (E (mom s)) (0≤sumEnergy Rₛ))))
                    (proj₁ sBnd)
          soft-s : IsSoft s
          soft-s = fsoft s (phys-near-0₄ (valid⇒phys s) (<-trans Es<δs δs<δsoft))
      in record
        { A'-hard = Aₕ ; A'-soft = Rₛ ; A'-part = ↭-refl
        ; A'-near = Anear ; A'-sBnd = mkSoftList Rₛ sum'<δs
        ; F'-hard = Fₕ ; F'-soft = s ∷ Fₛ ; F'-part = cons-++ Fₕ s Fₛ
        ; F'-near = Fnear ; F'-softCut = soft-s ∷ Fsc
        }

    -- Synchronized Case 4: hard-hard merge matches GenericStep
    sim-hard-hard :
      ∀ {γ η δs δ δ₂ A F s₂ Aₕ Aₛ Fₕ Fₛ h₁' h₂' Rₕ} →
      0# < γ → 0# < η → η + δs ≤ δ → δ + δ < δ₂ →
      GenericStep γ (A , F) s₂ →
      AllDistNear (half γ) Aₕ A →
      ListNear η Aₕ A → IsSoftList δs Aₛ →
      ListNear η Fₕ F → All IsSoft Fₛ →
      (q2' : Pick2 h₁' h₂' Aₕ Rₕ) →
      IsMinDist (dᵢⱼ h₁' h₂') Aₕ →
      (can' : CanCombine h₁' h₂') →
      (0# < η + η) × ((η + η) + δs ≤ δ₂) ×
      PerturbedSim (η + η) δs s₂ (combine h₁' h₂' can' ∷ (Rₕ ++ Aₛ) , Fₕ ++ Fₛ)
    sim-hard-hard {γ} {η} {δs} {δ} {δ₂} {A} {F} {Aₕ = Aₕ} {Aₛ} {Fₕ} {Fₛ} {h₁'} {h₂'} {Rₕ}
                  0<γ 0<η bnd 2δ<δ₂ (g-beam p1 _ (sb-pair , _)) (adp , adb) Anear _ _ _ q2' (_ , mq-beam) _ =
      let (_ , _ , _ , q2 , eqq , _ , _ , _) = Pick2-Near Anear q2'
          (_ , _ , p1' , eqp , _ , _) = Pick1-Near-rev Anear p1
      in half-contra 0<γ (sb-pair q2) (adb p1' p1 eqp) (adp q2' q2 eqq) (mq-beam p1')
    sim-hard-hard {γ} {η} {δs} {δ} {δ₂} {A} {F} {Aₕ = Aₕ} {Aₛ} {Fₕ} {Fₛ} {h₁'} {h₂'} {Rₕ}
                  0<γ 0<η bnd 2δ<δ₂ (g-merge p2 _ (sp-pair , _) can) (adp , _) Anear sBnd Fnear Fsc q2' (mq-pair , _) can' =
      let (u , v , r₀ , q2 , eqq , nh₁ , nh₂ , lnr) = Pick2-Near Anear q2'
      in check-same q2 (SamePick2? p2 q2) eqq nh₁ nh₂ lnr
      where
      0<2η = <-respˡ-≈ (+-identityˡ 0#) (+-mono-< 0<η 0<η)
      η≤2η = ≤-respˡ-≈ (+-identityʳ η) (+-monoˡ-≤ η (<⇒≤ 0<η))
      0≤δs = ≤-trans (0≤sumEnergy Aₛ) (<⇒≤ (proj₁ sBnd))
      eq2 : (η + η) + (δs + δs) ≈ (η + δs) + (η + δs)
      eq2 = ring-solve
      bnd2 : (η + η) + δs ≤ δ₂
      bnd2 = ≤-trans (≤-respʳ-≈ eq2 (+-monoˡ-≤ (η + η) (≤-respˡ-≈ (+-identityʳ δs) (+-monoˡ-≤ δs 0≤δs))))
                     (≤-trans (+-mono-≤ bnd bnd) (<⇒≤ 2δ<δ₂))

      mkSim : Nearₚ (η + η) (combine h₁' h₂' can') (combine _ _ can) →
              ListNear (η + η) Rₕ _ →
              (0# < η + η) × ((η + η) + δs ≤ δ₂) ×
              PerturbedSim (η + η) δs (combine _ _ can ∷ _ , F)
                (combine h₁' h₂' can' ∷ (Rₕ ++ Aₛ) , Fₕ ++ Fₛ)
      mkSim ncomb lnr' = 0<2η , bnd2 , record
        { A'-hard = combine h₁' h₂' can' ∷ Rₕ ; A'-soft = Aₛ ; A'-part = ↭-refl
        ; A'-near = ncomb ∷ lnr' ; A'-sBnd = sBnd
        ; F'-hard = Fₕ ; F'-soft = Fₛ ; F'-part = ↭-refl
        ; F'-near = ListNear-mono η≤2η Fnear ; F'-softCut = Fsc
        }

      check-same : ∀ {u v r₀} (q2 : Pick2 u v A r₀) → Dec (SamePick2 p2 q2) →
                   pos2 q2' ≡ pos2 q2 → Nearₚ η h₁' u → Nearₚ η h₂' v → ListNear η Rₕ r₀ → _
      check-same q2 (no ¬same) eqq _ _ _ =
        let (_ , _ , _ , p2' , eqp , _ , _ , _) = Pick2-Near-rev Anear p2
        in half-contra 0<γ (sp-pair q2 ¬same) (adp p2' p2 eqp) (adp q2' q2 eqq) (mq-pair p2')
      check-same q2 (yes same) _ nh₁ nh₂ lnr = handle (SamePick2-eq p2 q2 same)
        where
        handle : ((_ ≡ _ × _ ≡ _) ⊎ (_ ≡ _ × _ ≡ _)) × (_ ≡ _) → _
        handle (inj₁ (≡.refl , ≡.refl) , ≡.refl) =
          mkSim (combine-near can' can nh₁ nh₂) (ListNear-mono η≤2η lnr)
        handle (inj₂ (≡.refl , ≡.refl) , ≡.refl) =
          mkSim (Near₄-resp-≈ (combine-comm h₂' h₁' (CanCombine-sym can') can') ≈₄-refl
                   (combine-near (CanCombine-sym can') can nh₂ nh₁))
                (ListNear-mono η≤2η lnr)

    -- Synchronized Case 5: hard-beam promotion matches GenericStep
    sim-hard-beam :
      ∀ {γ η δs δ δ₂ A F s₂ Aₕ Aₛ Fₕ Fₛ h' Rₕ} →
      0# < γ → η + δs ≤ δ → δ < δ₂ →
      GenericStep γ (A , F) s₂ →
      AllDistNear (half γ) Aₕ A →
      ListNear η Aₕ A → IsSoftList δs Aₛ →
      ListNear η Fₕ F → All IsSoft Fₛ →
      (q1' : Pick1 h' Aₕ Rₕ) →
      IsMinDist (dᵢB h') Aₕ →
      (η + δs ≤ δ₂) ×
      PerturbedSim η δs s₂ (Rₕ ++ Aₛ , h' ∷ (Fₕ ++ Fₛ))
    sim-hard-beam {γ} {Aₕ = Aₕ} 0<γ _ _ (g-merge p2 _ (_ , sp-beam) _) (adp , adb) Anear _ _ _ q1' (mq-pair , _) =
      let (_ , _ , q1 , eqq , _ , _) = Pick1-Near Anear q1'
          (_ , _ , _ , p2' , eqp , _ , _ , _) = Pick2-Near-rev Anear p2
      in half-contra 0<γ (sp-beam q1) (adp p2' p2 eqp) (adb q1' q1 eqq) (mq-pair p2')
    sim-hard-beam {γ} {η} {δs} {δ} {δ₂} {A} {F} {Aₕ = Aₕ} {Aₛ} {Fₕ} {Fₛ} {h'} {Rₕ}
                  0<γ bnd δ<δ₂ (g-beam p1 _ (_ , sb-beam)) (_ , adb) Anear sBnd Fnear Fsc q1' (_ , mq-beam) =
      let (u , r₀ , q1 , eqq , nh , lnr) = Pick1-Near Anear q1'
      in check-same q1 (SamePick1? p1 q1) eqq nh lnr
      where
      check-same : ∀ {u r₀} (q1 : Pick1 u A r₀) → Dec (SamePick1 p1 q1) →
                   pos1 q1' ≡ pos1 q1 → Nearₚ η h' u → ListNear η Rₕ r₀ →
                   (η + δs ≤ δ₂) × PerturbedSim η δs (_ , _ ∷ F) (Rₕ ++ Aₛ , h' ∷ (Fₕ ++ Fₛ))
      check-same q1 (no ¬same) eqq _ _ =
        let (_ , _ , p1' , eqp , _ , _) = Pick1-Near-rev Anear p1
        in half-contra 0<γ (sb-beam q1 ¬same) (adb p1' p1 eqp) (adb q1' q1 eqq) (mq-beam p1')
      check-same q1 (yes same) _ nh lnr = handle (SamePick1-eq p1 q1 same)
        where
        handle : (_ ≡ _) × (_ ≡ _) →
                 (η + δs ≤ δ₂) × PerturbedSim η δs (_ , _ ∷ F) (Rₕ ++ Aₛ , h' ∷ (Fₕ ++ Fₛ))
        handle (≡.refl , ≡.refl) =
          ≤-trans bnd (<⇒≤ δ<δ₂) , record
            { A'-hard = Rₕ ; A'-soft = Aₛ ; A'-part = ↭-refl
            ; A'-near = lnr ; A'-sBnd = sBnd
            ; F'-hard = h' ∷ Fₕ ; F'-soft = Fₛ ; F'-part = ↭-refl
            ; F'-near = nh ∷ Fnear ; F'-softCut = Fsc
            }

    contra-empty : ∀ {γ A F s₂ η} (Aₕ Aₛ : List Particle) →
                   [] ↭ Aₕ ++ Aₛ → ListNear η Aₕ A →
                   GenericStep γ (A , F) s₂ → ∀ {a} {X : Set a} → X
    contra-empty []      _ _ [] (g-merge (pick2 () _) _ _ _)
    contra-empty []      _ _ [] (g-beam () _ _)
    contra-empty (_ ∷ _) _ p _  _ with ↭-length p
    ... | ()

    --------------------------------------------------------------------
    -- Main backward induction on GenericTrace + structural induction on ℕ
    --------------------------------------------------------------------

    sim-cont :
      ∀ {γ A F J} → 0# < γ →
      GenericTrace γ (A , F) ([] , J) →
      ∀ {ε} → 0# < ε →
      SimCont (A , F) J ε

    -- Base case: A = [], F = J
    sim-cont {γ} {[]} {J} {.J} 0<γ g-done {ε} 0<ε =
      go₁ soft-below-cut
      where
      go₁ : (Σ Carrier λ δsoft → (0# < δsoft) × (∀ p → Near₄ δsoft (mom p) 0₄ → scaleVal p < cut)) →
            SimCont ([] , J) J ε
      go₁ (δsoft , 0<δsoft , fsoft) = go₂ (both< 0<ε 0<δsoft)
        where
        go₂ : Σ Carrier (λ δ → (0# < δ) × (δ < ε) × (δ < δsoft)) → SimCont ([] , J) J ε
        go₂ (δ , 0<δ , δ<ε , δ<δsoft) = δ , 0<δ , λ {_} {_} {A'} 0<η bnd sim tr →
          run (length A') ≡.refl 0<η bnd sim tr
          where
          run : ∀ (n : ℕ) {η δs A' F' J'} →
                length A' ≡ n →
                0# < η → η + δs ≤ δ →
                PerturbedSim η δs ([] , J) (A' , F') →
                ClusterTrace (A' , F') ([] , J') →
                Result ε J J'
          run zero {η} {δs} len≡0 0<η bnd sim done =
            let open PerturbedSim sim
                0≤δs = ≤-trans (0≤sumEnergy A'-soft) (<⇒≤ (proj₁ A'-sBnd))
                η≤ε = ≤-trans (≤-respˡ-≈ (+-identityʳ η) (+-monoˡ-≤ η 0≤δs)) (≤-trans bnd (<⇒≤ δ<ε))
            in F'-hard , F'-soft , F'-part , ListNear-mono η≤ε F'-near , F'-softCut
          run zero len≡0 _ _ _ (step st _) with ≡.trans (ClusterStep-length st) len≡0
          ... | ()
          run (suc k) {η} {δs} len≡sk 0<η bnd sim tr =
            let open PerturbedSim sim
                (J₁ , J'↭J₁ , tr₁) = ClusterTrace-perm-state A'-part F'-part tr
                len₁ = ≡.trans (≡.sym (↭-length A'-part)) len≡sk
            in stepEmpty A'-hard A'-near A'-soft A'-sBnd F'-hard F'-soft F'-near F'-softCut len₁ tr₁ J'↭J₁
            where
            stepEmpty : ∀ {J' J₁} (Aₕ : List Particle) → ListNear η Aₕ [] →
                        (Aₛ : List Particle) → IsSoftList δs Aₛ →
                        (Fₕ Fₛ : List Particle) → ListNear η Fₕ J → All IsSoft Fₛ →
                        length (Aₕ ++ Aₛ) ≡ suc k →
                        ClusterTrace (Aₕ ++ Aₛ , Fₕ ++ Fₛ) ([] , J₁) →
                        J' ↭ J₁ → Result ε J J'
            stepEmpty [] [] Aₛ _ _ _ _ _ len₁ done _ with len₁
            ... | ()
            stepEmpty [] [] Aₛ sBnd Fₕ Fₛ Fnear Fsc len₁ (step st@(merge p2 _ can) tr') J'↭J₁ =
              let sim' = sim-soft-soft [] sBnd Fnear Fsc p2 can
                  (Jh , Js , perm , ln , sc) = run k (suc-inj (≡.trans (ClusterStep-length st) len₁)) 0<η bnd sim' tr'
              in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc
            stepEmpty [] [] Aₛ sBnd Fₕ Fₛ Fnear Fsc len₁ (step st@(beam p1 _) tr') J'↭J₁ =
              let sim' = sim-soft-beam 0<η bnd δ<δsoft fsoft [] sBnd Fnear Fsc p1
                  (Jh , Js , perm , ln , sc) = run k (suc-inj (≡.trans (ClusterStep-length st) len₁)) 0<η bnd sim' tr'
              in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc

    -- Base case 2: gtr = g-finish abw (all active beams beat all active pairs by γ)
    sim-cont {γ} {A} {F} 0<γ (g-finish abw) {ε} 0<ε =
      go₁ (allDist-cont A (0<half 0<γ)) soft-below-cut
      where
      go₁ : (Σ Carrier λ δd → (0# < δd) × (∀ {A'} → ListNear δd A' A → AllDistNear (half γ) A' A)) →
            (Σ Carrier λ δsoft → (0# < δsoft) × (∀ p → Near₄ δsoft (mom p) 0₄ → scaleVal p < cut)) →
            SimCont (A , F) (A ++ F) ε
      go₁ (δd , 0<δd , fd) (δsoft , 0<δsoft , fsoft) = go₂ (both< 0<ε 0<δd)
        where
        go₂ : Σ Carrier (λ δ₁ → (0# < δ₁) × (δ₁ < ε) × (δ₁ < δd)) → SimCont (A , F) (A ++ F) ε
        go₂ (δ₁ , 0<δ₁ , δ₁<ε , δ₁<δd) = go₃ (both< 0<δ₁ 0<δsoft)
          where
          go₃ : Σ Carrier (λ δ → (0# < δ) × (δ < δ₁) × (δ < δsoft)) → SimCont (A , F) (A ++ F) ε
          go₃ (δ , 0<δ , δ<δ₁ , δ<δsoft) = δ , 0<δ , λ {_} {_} {A'} 0<η bnd sim tr →
            run (length A') ≡.refl abw fd 0<η bnd sim tr
            where
            δ<ε  = <-trans δ<δ₁ δ₁<ε
            δ<δd = <-trans δ<δ₁ δ₁<δd

            run : ∀ (n : ℕ) {B G η δs A' F' J'} →
                  length A' ≡ n →
                  AllBeamsWin γ B →
                  (∀ {B'} → ListNear δd B' B → AllDistNear (half γ) B' B) →
                  0# < η → η + δs ≤ δ →
                  PerturbedSim η δs (B , G) (A' , F') →
                  ClusterTrace (A' , F') ([] , J') →
                  Result ε (B ++ G) J'
            run zero {B} {G} {η} {δs} _ _ _ 0<η bnd sim done =
              let open PerturbedSim sim
              in done-fin B A'-hard A'-soft A'-part A'-near A'-sBnd F'-hard F'-soft F'-part F'-near F'-softCut
              where
              done-fin : ∀ B Aₕ Aₛ → [] ↭ Aₕ ++ Aₛ → ListNear η Aₕ B →
                         IsSoftList δs Aₛ →
                         (Fₕ Fₛ : List Particle) → _ ↭ Fₕ ++ Fₛ → ListNear η Fₕ G → All IsSoft Fₛ →
                         Result ε (B ++ G) _
              done-fin [] [] Aₛ _ [] sBnd Fₕ Fₛ Fpart Fnear Fsc =
                let 0≤δs = ≤-trans (0≤sumEnergy Aₛ) (<⇒≤ (proj₁ sBnd))
                    η≤ε = ≤-trans (≤-respˡ-≈ (+-identityʳ η) (+-monoˡ-≤ η 0≤δs)) (≤-trans bnd (<⇒≤ δ<ε))
                in Fₕ , Fₛ , Fpart , ListNear-mono η≤ε Fnear , Fsc
              done-fin _ (_ ∷ _) _ p _ _ _ _ _ _ _ with ↭-length p
              ... | ()
            run zero len≡0 _ _ _ _ _ (step st _) with ≡.trans (ClusterStep-length st) len≡0
            ... | ()
            run (suc k) {B} {G} {η} {δs} len≡sk abwB fdB 0<η bnd sim tr =
              let open PerturbedSim sim
                  (J₁ , J'↭J₁ , tr₁) = ClusterTrace-perm-state A'-part F'-part tr
                  len₁ = ≡.trans (≡.sym (↭-length A'-part)) len≡sk
              in dispatchF A'-hard A'-soft A'-near A'-sBnd F'-hard F'-soft F'-near F'-softCut (A'-hard ++ A'-soft) ≡.refl len₁ tr₁ J'↭J₁
              where
              dispatchF :
                ∀ {J' J₁} (Aₕ Aₛ : List Particle) → ListNear η Aₕ B → IsSoftList δs Aₛ →
                (Fₕ Fₛ : List Particle) → ListNear η Fₕ G → All IsSoft Fₛ →
                (A₁ : List Particle) → A₁ ≡ Aₕ ++ Aₛ →
                length A₁ ≡ suc k →
                ClusterTrace (A₁ , Fₕ ++ Fₛ) ([] , J₁) →
                J' ↭ J₁ → Result ε (B ++ G) J'
              dispatchF _ _ _ _ _ _ _ _ .[] _ () done _
              dispatchF Aₕ Aₛ Anear sBnd Fₕ Fₛ Fnear Fsc .(Aₕ ++ Aₛ) ≡.refl len₁ (step st@(beam p1 min-ok) tr') J'↭J₁ =
                handle-beam (Pick1-split-++ Aₕ Aₛ p1)
                where
                len' = suc-inj (≡.trans (ClusterStep-length st) len₁)
                handle-beam : Split1 _ Aₕ Aₛ _ → Result ε (B ++ G) _
                handle-beam (inj₁ (Rₕ , p1ₕ , ≡.refl)) =
                  let (u , r , q1 , _ , nu , lnr) = Pick1-Near Anear p1ₕ
                      sim' : PerturbedSim η δs (r , u ∷ G) (Rₕ ++ Aₛ , _ ∷ (Fₕ ++ Fₛ))
                      sim' = record
                        { A'-hard = Rₕ ; A'-soft = Aₛ ; A'-part = ↭-refl
                        ; A'-near = lnr ; A'-sBnd = sBnd
                        ; F'-hard = _ ∷ Fₕ ; F'-soft = Fₛ ; F'-part = ↭-refl
                        ; F'-near = nu ∷ Fnear ; F'-softCut = Fsc
                        }
                      (Jh , Js , perm , ln , sc) =
                        run k len' (AllBeamsWin-step q1 abwB) (allDist-cont-step 0<δd q1 fdB) 0<η bnd sim' tr'
                      (Jh' , Jh↭Jh' , ln') =
                        JetSetsNear-resp-↭ (↭-sym (Pick1-++-↭ G q1)) ↭-refl (Jh , ↭-refl , ListNear-sym ln)
                  in Jh' , Js , ↭-trans J'↭J₁ (↭-trans perm (++-permˡ Js Jh↭Jh')) , ListNear-sym ln' , sc
                handle-beam (inj₂ (Rₛ , p1ₛ , ≡.refl)) =
                  let sim' = sim-soft-beam 0<η bnd δ<δsoft fsoft Anear sBnd Fnear Fsc p1ₛ
                      (Jh , Js , perm , ln , sc) = run k len' abwB fdB 0<η bnd sim' tr'
                  in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc
              dispatchF Aₕ Aₛ Anear sBnd Fₕ Fₛ Fnear Fsc .(Aₕ ++ Aₛ) ≡.refl len₁ (step st@(merge (pick2 p₁ p₂) min-ok can') tr') J'↭J₁ =
                handle-m1 (Pick1-split-++ Aₕ Aₛ p₁)
                where
                0≤δs = ≤-trans (0≤sumEnergy Aₛ) (<⇒≤ (proj₁ sBnd))
                η≤δd = ≤-trans (≤-respˡ-≈ (+-identityʳ η) (+-monoˡ-≤ η 0≤δs)) (≤-trans bnd (<⇒≤ δ<δd))
                len' = suc-inj (≡.trans (ClusterStep-length st) len₁)
                handle-m1 : Split1 _ Aₕ Aₛ _ → Result ε (B ++ G) _
                handle-m1 (inj₁ (Rₕ₁ , p1ₕ , ≡.refl)) = handle-m1h (Pick1-split-++ Rₕ₁ Aₛ p₂)
                  where
                  handle-m1h : Split1 _ Rₕ₁ Aₛ _ → Result ε (B ++ G) _
                  handle-m1h (inj₁ (Rₕ₂ , p2ₕ , ≡.refl)) =
                    let q2' = pick2 p1ₕ p2ₕ
                        (adp , adb) = fdB (ListNear-mono η≤δd Anear)
                        (_ , _ , _ , q2 , eqq , _ , _ , _) = Pick2-Near Anear q2'
                        (_ , _ , p1 , eqp , _ , _)         = Pick1-Near Anear p1ₕ
                        (_ , mq-beam) = IsMinDist-++ˡ min-ok
                    in half-contra 0<γ (abwB p1 q2) (adb p1ₕ p1 eqp) (adp q2' q2 eqq) (mq-beam p1ₕ)
                  handle-m1h (inj₂ (Rₛ , p2ₛ , ≡.refl)) =
                    let (η' , δs' , 0<η' , bnd' , sim') =
                          sim-soft-hard 0<η bnd Anear sBnd Fnear Fsc p1ₕ p2ₛ (combine _ _ can') (combine-mom _ _ can')
                        (Jh , Js , perm , ln , sc) = run k len' abwB fdB 0<η' bnd' sim' tr'
                    in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc
                handle-m1 (inj₂ (Rₛ₁ , p1ₛ , ≡.refl)) = handle-m1s (Pick1-split-++ Aₕ Rₛ₁ p₂)
                  where
                  handle-m1s : Split1 _ Aₕ Rₛ₁ _ → Result ε (B ++ G) _
                  handle-m1s (inj₁ (Rₕ , p2ₕ , ≡.refl)) =
                    let (η' , δs' , 0<η' , bnd' , sim') =
                          sim-soft-hard 0<η bnd Anear sBnd Fnear Fsc p2ₕ p1ₛ (combine _ _ can')
                                        (≈₄-trans (combine-mom _ _ can') (+₄-comm _ _))
                        (Jh , Js , perm , ln , sc) = run k len' abwB fdB 0<η' bnd' sim' tr'
                    in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc
                  handle-m1s (inj₂ (Rₛ₂ , p2ₛ , ≡.refl)) =
                    let sim' = sim-soft-soft Anear sBnd Fnear Fsc (pick2 p1ₛ p2ₛ) can'
                        (Jh , Js , perm , ln , sc) = run k len' abwB fdB 0<η bnd sim' tr'
                    in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc

    -- Inductive case: gtr = g-step gstep gtr₂
    sim-cont {γ} {A} {F} {J} 0<γ (g-step gstep gtr₂) {ε} 0<ε =
      go₁ (sim-cont 0<γ gtr₂ 0<ε) (allDist-cont A (0<half 0<γ)) soft-below-cut gstep
      where
      go₁ : ∀ {s₂} → SimCont s₂ J ε →
            (Σ Carrier λ δd → (0# < δd) × (∀ {A'} → ListNear δd A' A → AllDistNear (half γ) A' A)) →
            (Σ Carrier λ δsoft → (0# < δsoft) × (∀ p → Near₄ δsoft (mom p) 0₄ → scaleVal p < cut)) →
            GenericStep γ (A , F) s₂ →
            SimCont (A , F) J ε
      go₁ (δ₂ , 0<δ₂ , f₂) (δd , 0<δd , fd) (δsoft , 0<δsoft , fsoft) gs =
        go₂ (both< (0<half 0<δ₂) 0<δd)
        where
        go₂ : Σ Carrier (λ δ₁ → (0# < δ₁) × (δ₁ < half δ₂) × (δ₁ < δd)) → SimCont (A , F) J ε
        go₂ (δ₁ , 0<δ₁ , δ₁<hδ₂ , δ₁<δd) = go₃ (both< 0<δ₁ 0<δsoft)
          where
          go₃ : Σ Carrier (λ δ → (0# < δ) × (δ < δ₁) × (δ < δsoft)) → SimCont (A , F) J ε
          go₃ (δ , 0<δ , δ<δ₁ , δ<δsoft) = δ , 0<δ , λ {_} {_} {A'} 0<η bnd sim tr →
            run (length A') ≡.refl 0<η bnd sim tr
            where
            δ<hδ₂ = <-trans δ<δ₁ δ₁<hδ₂
            δ<δd  = <-trans δ<δ₁ δ₁<δd
            δ<δ₂  = <-trans δ<hδ₂ (half<id 0<δ₂)
            2δ<δ₂ : δ + δ < δ₂
            2δ<δ₂ = <-respʳ-≈ (half+half≈id δ₂) (+-mono-< δ<hδ₂ δ<hδ₂)

            run : ∀ (n : ℕ) {η δs A' F' J'} →
                  length A' ≡ n →
                  0# < η → η + δs ≤ δ →
                  PerturbedSim η δs (A , F) (A' , F') →
                  ClusterTrace (A' , F') ([] , J') →
                  Result ε J J'
            run zero _ _ _ sim done =
              let open PerturbedSim sim in contra-empty A'-hard A'-soft A'-part A'-near gs
            run zero len≡0 _ _ _ (step st _) with ≡.trans (ClusterStep-length st) len≡0
            ... | ()
            run (suc k) {η} {δs} len≡sk 0<η bnd sim tr =
              let open PerturbedSim sim
                  (J₁ , J'↭J₁ , tr₁) = ClusterTrace-perm-state A'-part F'-part tr
                  len₁ = ≡.trans (≡.sym (↭-length A'-part)) len≡sk
              in dispatch A'-hard A'-soft A'-near A'-sBnd F'-hard F'-soft F'-near F'-softCut (A'-hard ++ A'-soft) ≡.refl len₁ tr₁ J'↭J₁
              where
              dispatch :
                ∀ {J' J₁} (Aₕ Aₛ : List Particle) → ListNear η Aₕ A → IsSoftList δs Aₛ →
                (Fₕ Fₛ : List Particle) → ListNear η Fₕ F → All IsSoft Fₛ →
                (A₁ : List Particle) → A₁ ≡ Aₕ ++ Aₛ →
                length A₁ ≡ suc k →
                ClusterTrace (A₁ , Fₕ ++ Fₛ) ([] , J₁) →
                J' ↭ J₁ → Result ε J J'
              dispatch _ _ _ _ _ _ _ _ .[] _ () done _
              dispatch Aₕ Aₛ Anear sBnd Fₕ Fₛ Fnear Fsc .(Aₕ ++ Aₛ) ≡.refl len₁ (step st@(beam p1 min-ok) tr') J'↭J₁ =
                handle-beam (Pick1-split-++ Aₕ Aₛ p1)
                where
                0≤δs = ≤-trans (0≤sumEnergy Aₛ) (<⇒≤ (proj₁ sBnd))
                η≤δd = ≤-trans (≤-respˡ-≈ (+-identityʳ η) (+-monoˡ-≤ η 0≤δs)) (≤-trans bnd (<⇒≤ δ<δd))
                handle-beam : Split1 _ Aₕ Aₛ _ → Result _ J _
                handle-beam (inj₁ (Rₕ , p1ₕ , ≡.refl)) =
                  let (bnd2 , sim') = sim-hard-beam 0<γ bnd δ<δ₂ gs (fd (ListNear-mono η≤δd Anear))
                                                    Anear sBnd Fnear Fsc p1ₕ (IsMinDist-++ˡ min-ok)
                      (Jh , Js , perm , ln , sc) = f₂ 0<η bnd2 sim' tr'
                  in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc
                handle-beam (inj₂ (Rₛ , p1ₛ , ≡.refl)) =
                  let sim' = sim-soft-beam 0<η bnd δ<δsoft fsoft Anear sBnd Fnear Fsc p1ₛ
                      (Jh , Js , perm , ln , sc) = run k (suc-inj (≡.trans (ClusterStep-length st) len₁)) 0<η bnd sim' tr'
                  in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc
              dispatch Aₕ Aₛ Anear sBnd Fₕ Fₛ Fnear Fsc .(Aₕ ++ Aₛ) ≡.refl len₁ (step st@(merge (pick2 p₁ p₂) min-ok can') tr') J'↭J₁ =
                handle-m1 (Pick1-split-++ Aₕ Aₛ p₁)
                where
                0≤δs = ≤-trans (0≤sumEnergy Aₛ) (<⇒≤ (proj₁ sBnd))
                η≤δd = ≤-trans (≤-respˡ-≈ (+-identityʳ η) (+-monoˡ-≤ η 0≤δs)) (≤-trans bnd (<⇒≤ δ<δd))
                len' = suc-inj (≡.trans (ClusterStep-length st) len₁)

                handle-m1 : Split1 _ Aₕ Aₛ _ → Result _ J _
                handle-m1 (inj₁ (Rₕ₁ , p1ₕ , ≡.refl)) = handle-m1h (Pick1-split-++ Rₕ₁ Aₛ p₂)
                  where
                  handle-m1h : Split1 _ Rₕ₁ Aₛ _ → Result _ J _
                  handle-m1h (inj₁ (Rₕ₂ , p2ₕ , ≡.refl)) =
                    let (0<2η , bnd2 , sim') =
                          sim-hard-hard 0<γ 0<η bnd 2δ<δ₂ gs (fd (ListNear-mono η≤δd Anear))
                                        Anear sBnd Fnear Fsc (pick2 p1ₕ p2ₕ) (IsMinDist-++ˡ min-ok) can'
                        (Jh , Js , perm , ln , sc) = f₂ 0<2η bnd2 sim' tr'
                    in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc
                  handle-m1h (inj₂ (Rₛ , p2ₛ , ≡.refl)) =
                    let (η' , δs' , 0<η' , bnd' , sim') =
                          sim-soft-hard 0<η bnd Anear sBnd Fnear Fsc p1ₕ p2ₛ (combine _ _ can') (combine-mom _ _ can')
                        (Jh , Js , perm , ln , sc) = run k len' 0<η' bnd' sim' tr'
                    in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc
                handle-m1 (inj₂ (Rₛ₁ , p1ₛ , ≡.refl)) = handle-m1s (Pick1-split-++ Aₕ Rₛ₁ p₂)
                  where
                  handle-m1s : Split1 _ Aₕ Rₛ₁ _ → Result _ J _
                  handle-m1s (inj₁ (Rₕ , p2ₕ , ≡.refl)) =
                    let (η' , δs' , 0<η' , bnd' , sim') =
                          sim-soft-hard 0<η bnd Anear sBnd Fnear Fsc p2ₕ p1ₛ (combine _ _ can')
                                        (≈₄-trans (combine-mom _ _ can') (+₄-comm _ _))
                        (Jh , Js , perm , ln , sc) = run k len' 0<η' bnd' sim' tr'
                    in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc
                  handle-m1s (inj₂ (Rₛ₂ , p2ₛ , ≡.refl)) =
                    let sim' = sim-soft-soft Anear sBnd Fnear Fsc (pick2 p1ₛ p2ₛ) can'
                        (Jh , Js , perm , ln , sc) = run k len' 0<η bnd sim' tr'
                    in Jh , Js , ↭-trans J'↭J₁ perm , ln , sc

  ----------------------------------------------------------------------
  -- Headline Theorem: Generic Multi-Emission Infrared Safety
  ----------------------------------------------------------------------

  opaque
    generic-infraredSafe : InfraredSafe
    generic-infraredSafe {γ} {E} {J} {H} ge hf {ε} 0<ε =
      go₁ (HardFilter-stable 0<γ J awayCut 0<ε)
      where
      open GenericEvent ge

      go₁ : (Σ Carrier λ δc → (0# < δc) ×
              (∀ {J' H₁ H₂} → JetSetsNear δc J J' → HardFilter J H₁ → HardFilter J' H₂ →
                JetSetsNear ε H₁ H₂)) →
            Σ Carrier λ δ → (0# < δ) ×
              (∀ (S : List Particle) → IsSoftList δ S →
                ∀ {J' H'} → ClustersTo (E ++ S) J' → HardFilter J' H' → JetSetsNear ε H H')
      go₁ (δc , 0<δc , fcut) = go₂ (sim-cont 0<γ trace 0<δc)
        where
        go₂ : SimCont (E , []) J δc →
              Σ Carrier λ δ → (0# < δ) ×
                (∀ (S : List Particle) → IsSoftList δ S →
                  ∀ {J' H'} → ClustersTo (E ++ S) J' → HardFilter J' H' → JetSetsNear ε H H')
        go₂ (δsim , 0<δsim , fsim) =
          let h = half δsim
              0<h = 0<half 0<δsim
          in h , 0<h , λ S sBnd tr' hf' →
            let sim₀ : PerturbedSim h h (E , []) (E ++ S , [])
                sim₀ = record
                  { A'-hard = E ; A'-soft = S ; A'-part = ↭-refl
                  ; A'-near = ListNear-refl 0<h E ; A'-sBnd = sBnd
                  ; F'-hard = [] ; F'-soft = [] ; F'-part = ↭-refl
                  ; F'-near = [] ; F'-softCut = []
                  }
                (Jh , Js , J'↭ , ln , sc) = fsim 0<h (≤-reflexive (half+half≈id δsim)) sim₀ tr'
                (H'' , H'↭H'' , hf'') = HardFilter-perm J'↭ hf'
                hf-hard : HardFilter Jh H''
                hf-hard = HardFilter-++-soft sc hf''
                jsn : JetSetsNear δc J Jh
                jsn = Jh , ↭-refl , ListNear-sym ln
            in JetSetsNear-resp-↭ ↭-refl (↭-sym H'↭H'') (fcut jsn hf hf-hard)
