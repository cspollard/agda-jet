# Plan: Formalizing Jet Reconstruction Algorithms and IRC Safety in Agda

This document lays out the architecture, mathematical design, module structure, and implementation roadmap for formalizing sequential recombination ($k_t$-style) jet algorithms and proving their **Infrared and Collinear (IRC) safety** in Agda (`--safe --cubical-compatible`), based on Gavin P. Salam, *"Towards Jetography"* ([arXiv:0906.1833](https://arxiv.org/abs/0906.1833), Eur. Phys. J. C **67**, 637–686 (2010); local copy in [lit/TowardsJetography.pdf](lit/TowardsJetography.pdf)).

---

## 1. Goals & Scope

1. **Primary Goal**: Formally specify the generalized $k_t$ family of sequential recombination jet algorithms (Salam Sect. 2.2) and prove that they are **IRC safe** (Salam Sect. 2.1.4, 2.2.2–2.2.5):
   - **$e^+e^-$ $k_t$ (Durham)** (Eq. 4) as a beam-free warm-up.
   - **Hadron collider ($pp$) inclusive longitudinally invariant generalized $k_t$** (Eq. 10) for all three standard exponents:
     - $p = 1$: **inclusive $k_t$** (Eq. 9)
     - $p = 0$: **Cambridge/Aachen (C/A)** (Sect. 2.2.4, fn. 11)
     - $p = -1$: **anti-$k_t$** (Sect. 2.2.5)
   - (Optional extensions: exclusive $k_t$ Eq. 8, JADE Eq. 3, Snowmass $E_t$-weighted recombination Eq. 16.)
2. **Parametricity**: Because Agda and `agda-stdlib` (v2.3) do not provide a canonical real-numbers object $\mathbb{R}$, **every module is parameterized over an abstract scalar field** built atop `Algebra.Apartness.Bundles.HeytingField`. Every algebraic, order, or analytic property used in a definition or proof is explicitly stated in the module's record parameters — **no global `postulate`s**.
3. **Constructive & Executable**:
   - All modules compile with `{-# OPTIONS --safe --cubical-compatible #-}`.
   - Provide a concrete instantiation over $\mathbb{Q}$ (reusing `Data.Rational.Properties.heytingField` and `Data.Rational.Properties.≤-totalOrder`) so the executable algorithms can be evaluated on test events.
4. **Agda MCP First**: All development and proof construction uses the `agda` MCP server (`agda_search_library`, `agda_get_module_summary`, `agda_load_and_goals`, `agda_hole_action`, `agda_unify_with_hole`, `agda_check_modules`) to reuse `agda-stdlib` v2.3 definitions and develop proofs interactively via holes.

---

## 2. Algebraic & Analytic Parameterization Strategy

A central design principle is **minimal parameterization**: each layer requests only the field structure it actually needs.

### Layer 1: `HeytingField` (`agda-stdlib` v2.3)
- Imported from `Algebra.Apartness.Bundles` (with structures in `Algebra.Apartness.Structures` and lemmas in `Algebra.Apartness.Properties.HeytingCommutativeRing`).
- Provides carrier $F$, setoid equivalence `_≈_`, tight apartness `_#_`, ring operations `_+_`, `_*_`, `-_`, `0#`, `1#`, and multiplicative inverses for every $x$ with $x \# 0\#$ (via `#⇒invertible`).
- Because equality is a setoid `_≈_` rather than propositional `_≡_`, all downstream types (4-momenta, distances, events, jets) carry explicit setoid structures and respect `_≈_`.

### Layer 2: `OrderedHeytingField` (Core Proof Parameter)
Extends `HeytingField c ℓ₁ ℓ₂` with a strict order `_<_` and non-strict order `_≤_` compatible with the field operations:
- `IsStrictPartialOrder _≈_ _<_` and `IsPartialOrder _≈_ _≤_` (from `Relation.Binary.Structures`).
- Compatibility between `_<_`, `_≤_`, and `_#_`:
  - $x \# y \leftrightarrow (x < y) \uplus (y < x)$ (apartness is induced by strict order).
  - $x \le y \leftrightarrow \neg (y < x)$ (standard constructive non-strict order).
- Order-ring axioms:
  - $x < y \to x + z < y + z$
  - $0\# < x \to 0\# < y \to 0\# < x * y$
- Derived lemmas (proved once in `Algebra.OrderedHeytingField.Properties`):
  - $0\# < 1\#$, hence $0\# < 2\#$ and $2\# \# 0\#$, giving $2^{-1} > 0\#$ and **density** ($\forall \varepsilon > 0,\, 0 < \varepsilon/2 < \varepsilon$).
  - Positive invertibility: $0\# < x \to x \# 0\#$ and $0\# < x^{-1}$, order-reversing inversion $0\# < x < y \to y^{-1} < x^{-1}$ (essential for anti-$k_t$, $p = -1$).
  - Absolute value / norm bounds and triangle-inequality helpers (when `Total _≤_` is present, or via supremum/bound predicates `|x| < ε` defined purely as `-ε < x × x < ε`, which requires **no** decidability!).
  - Note: $\varepsilon$-$\delta$ limits and continuity work over *any* `OrderedHeytingField` without needing Dedekind completeness or the Archimedean property.

### Layer 3: `DecOrderedHeytingField` (Executable Clustering Parameter)
Extends `OrderedHeytingField` with `Total _≤_` (yielding `Relation.Binary.Bundles.TotalOrder` and `DecTotalOrder`).
- **Why separate Layer 2 and Layer 3?**
  - Constructively, `Total _≤_` ($x \le y \uplus y \le x$) fails for Cauchy/Dedekind reals $\mathbb{R}$, whereas it holds for $\mathbb{Q}$ and classical $\mathbb{R}$.
  - Separating them allows the **relational clustering specification** and **IRC-safety theorems** to be stated and proved over `OrderedHeytingField` (valid for constructive reals, classical reals, and $\mathbb{Q}$ alike), while the **executable `argmin` implementation** (reusing `Data.List.Extrema`) uses `DecOrderedHeytingField` and is proved to refine the relational specification.

### Layer 4: Abstract `KinematicSpace` (Decoupling Transcendentals)
In Salam (2010), the distance measures are:
- **$e^+e^-$ $k_t$** (Eq. 4): $y_{ij} = \frac{2\min(E_i^2, E_j^2)(1 - \cos\theta_{ij})}{Q^2}$.
  - For massless 4-momenta ($E_i = |\mathbf{p}_i|$), $1 - \cos\theta_{ij} = \frac{p_i \cdot p_j}{E_i E_j}$ (Minkowski dot product) — **purely rational**, requiring only `OrderedHeytingField`!
- **Hadron generalized $k_t$** (Eq. 10): $d_{ij} = \min(p_{ti}^{2p}, p_{tj}^{2p}) \frac{\Delta R_{ij}^2}{R^2}$, $d_{iB} = p_{ti}^{2p}$.
  - For $p \in \{1, 0, -1\}$, $p_{ti}^{2p}$ is purely rational ($p_{ti}^2$, $1$, $(p_{ti}^2)^{-1}$ where $p_{ti}^2 = p_{xi}^2 + p_{yi}^2$).
  - Only $\Delta R_{ij}^2 = (y_i - y_j)^2 + (\phi_i - \phi_j)^2$ involves transcendental functions ($\ln$, $\operatorname{atan2}$) when computed from Cartesian 4-momenta $(E, p_x, p_y, p_z)$.

To avoid baking transcendental axioms into the core algorithm and IRC-safety proofs, we parameterize the angular/geometric distance via a `KinematicSpace` record over `OrderedHeytingField`:
- `Δ² : Particle → Particle → F` (squared angular separation: $1 - \cos\theta_{ij}$ for $e^+e^-$, or $\Delta R_{ij}^2$ for $pp$).
- Axioms on `Δ²`:
  1. **Congruence** with particle setoid equality `_≈ₚ_`.
  2. **Non-negativity** ($0\# \le \Delta^2(p, q)$) and **symmetry** ($\Delta^2(p, q) \approx \Delta^2(q, p)$).
  3. **Collinear vanishing**: $\Delta^2(p, \lambda p) \approx 0\#$ for $\lambda > 0$, and positive-scale invariance $\Delta^2(\lambda p, q) \approx \Delta^2(p, q)$.
  4. **Local continuity**: For any hard particles $p, q$ and $\varepsilon > 0$, there exists $\delta > 0$ such that perturbing $p, q$ by $< \delta$ in 4-momentum changes $\Delta^2(p, q)$ by $< \varepsilon$.

This lets us prove IRC safety **once** against `KinematicSpace`, and then instantiate `KinematicSpace` for:
1. **Massless $e^+e^-$** (100% algebraic, zero extra field axioms, executable over $\mathbb{Q}$).
2. **Hadron $(y, \phi)$** (parameterized over an `ElementaryOps` extension providing `y`, `φ` and their continuity/boost-invariance properties, or directly in $(p_t, y, \phi)$ coordinates for $E_t$-scheme).

---

## 3. Formalizing Jet Reconstruction (Salam Sect. 2.2 & 2.4)

### 3.1 Particles, 4-Momenta, and Events
- **4-Momentum** (`P4 F`): Record with components `(E, px, py, pz : F)`, setoid equality `_≈₄_`, componentwise addition `_+₄_`, scalar multiplication `_·₄_`, transverse momentum squared $p_t^2 = p_x^2 + p_y^2$, and Minkowski inner product $p \cdot q = E_p E_q - (p_{xp} p_{xq} + p_{yp} p_{yq} + p_{zp} p_{zq})$.
- **Physicality Predicate**: A valid `Particle` is a `P4 F` together with physicality proofs:
  - $e^+e^-$: $0\# < E$ (and $0\# \le p \cdot p$, or $p \cdot p \approx 0\#$ for massless).
  - Hadron ($pp$): $0\# < p_t^2$ (strictly positive transverse momentum, ensuring $p_{ti}^{-2}$ is well-defined for anti-$k_t$ and $(y_i, \phi_i)$ are well-defined) and $0\# < E$ with $p_t^2 + p_z^2 \le E^2$.
- **Norm / Proximity**: Componentwise $L_\infty$ proximity `Near ε p q` defined as $|E_p - E_q| < \varepsilon \times |p_{xp} - p_{xq}| < \varepsilon \times \dots$ (using `-ε < a - b < ε`, avoiding square roots).
- **Events & Jet Sets**: Represented as `List Particle` modulo setoid permutation `_↭_` from `Data.List.Relation.Binary.Permutation.Setoid`.
  - **Hard-jet selection** (Salam Sect. 2.1.1, 2.2.3): Filter final jets by $p_{t,\min}^2 \le p_t^2$ (or $E_{\min} \le E$ for $e^+e^-$).
  - **$\varepsilon$-equivalence of jet sets** (`JetSetsNear ε J₁ J₂`): Existence of a permutation matching `J₁` and `J₂` elementwise under `Near ε`.

### 3.2 Recombination Schemes (Salam Sect. 2.4)
- Abstract `RecombinationScheme` record:
  - `combine : Particle → Particle → Particle`
  - Congruence, commutativity (`combine p q ≈ combine q p`), associativity, preservation of physicality, and **soft-absorption bound** (`Near δ 0₄ s → Near (c · δ) (combine p s) p`).
- **Primary Instance — $E$-scheme** (Salam Sect. 2.4): 4-vector addition $p_{(ij)}^\mu = p_i^\mu + p_j^\mu$. Automatically commutative, associative, 4-momentum conserving, Lorentz-invariant, and preserves $p_t^2 > 0$ (except exact back-to-back equal-$p_t$ cancellation, which is ruled out by genericity or handled by a side condition).
- **Secondary Instance (Optional) — Snowmass $E_t$-weighted scheme** (Eq. 16).

### 3.3 Sequential Recombination: Relational Spec + Executable Algorithm
A key subtlety not discussed in Salam (2010) is **tie-breaking** when two distances are equal ($d_{ij} \approx d_{kl}$ or $d_{ij} \approx d_{kB}$), as well as list-order independence. We handle this cleanly with a two-level design:

1. **Abstract `DistanceMeasure` Record**:
   - Pair distance `dᵢⱼ : Particle → Particle → F` (symmetric, congruent).
   - Optional beam distance `dᵢB : Particle → F` (congruent) and stopping threshold (`y_cut` / `d_cut` for exclusive, or exhaustive until empty for inclusive).
   - Concrete instances:
     - `EE.Kt` (Eq. 4, exclusive with $y_{\text{cut}}$)
     - `Hadron.GenKt` parameterized by `p ∈ { +1, 0, -1 }` and radius $R > 0$ (Eq. 10, inclusive; plus Eq. 8 exclusive):
       $$d_{ij} = \min(p_{ti}^{2p}, p_{tj}^{2p}) \frac{\Delta R_{ij}^2}{R^2}, \qquad d_{iB} = p_{ti}^{2p}$$
       where `p` is an inductive 3-constructor tag `data Exp : Set where kt ca anti-kt` so that $p_{ti}^{2p}$ evaluates to $p_{ti}^2$, $1\#$, and $(p_{ti}^2)^{-1}$ without needing general real exponentiation!

2. **Relational Semantics (`ClusterStep` & `ClusterTrace`)** (over `OrderedHeytingField`):
   - State: `(active : List Particle) × (finished : List Particle)`.
   - `ClusterStep s s'` has two constructors:
     - `merge i j`: picks two distinct active particles `i, j` whose `dᵢⱼ` is $\le$ all other active pair and beam distances, replaces them with `combine i j`.
     - `beam i`: picks an active particle `i` whose `dᵢB` is $\le$ all active pair and beam distances, moves `i` to `finished`.
   - `ClusterTrace` is the reflexive-transitive closure terminating at `active ≡ []`.
   - **Advantages**:
     - Every step strictly decreases `length active` by 1, so termination is trivial (at most `length E` steps).
     - Naturally permutation-invariant (`E₁ ↭ E₂` induces a bisimilar trace with `J₁ ↭ J₂`).
     - Requires no `Total _≤_` and no arbitrary tie-breaking bias.

3. **Executable Implementation (`cluster`)** (over `DecOrderedHeytingField`):
   - Uses `Data.List.Extrema.argmin` over all active pairs and active beams.
   - Termination proved via structural recursion on `length active` (or `Induction.WellFounded` on `<` over `ℕ`).
   - **Soundness theorem**: `cluster-sound : ClusterTrace (E , []) ([] , cluster E)`.

---

## 4. Formalizing IRC Safety & Proof Strategy

### 4.1 Genericity (Non-Degeneracy) Hypothesis
In perturbative QCD, IRC safety holds on **generic** hard events (away from measure-zero phase-space boundaries where a tie occurs, e.g., $d_{ij} \approx d_{kl}$, $\Delta R_{ij} \approx R$, or $p_{t,\text{jet}} \approx p_{t,\min}$). On an exact tie, an arbitrarily small $\delta > 0$ perturbation can flip the inequality and alter the final hard jets.

We capture genericity constructively via an explicit **margin** $\gamma > 0$:
- `GenericTrace γ E J`: A clustering trace from `(E, [])` to `([], J)` in which:
  1. At every step, the chosen minimum distance $d^*$ satisfies $d^* + \gamma \le d'$ for every other candidate distance $d'$ (strictly unique minimum with gap $\gamma$).
  2. Every final jet $j \in J$ is bounded away from the hard-jet cut: either $p_t(j)^2 \ge p_{t,\min}^2 + \gamma$ (hard) or $p_t(j)^2 + \gamma \le p_{t,\min}^2$ (soft).
  3. (For anti-$k_t$ / C/A): No active hard pseudojet sits on the exact $R$-boundary with any other hard pseudojet.
- Note: On a `GenericTrace`, the clustering outcome is **unique up to permutation** regardless of tie-breaking!

### 4.2 Two Milestones for IRC Safety

#### Milestone 1: Exact (Algebraic) IRC Safety (Warm-up & Structural Validation)
- **Exact Collinear Safety** (all $p \in \{1, 0, -1\}$ and $e^+e^-$ $k_t$): Replacing $p_k \in E$ by $\alpha p_k$ and $(1-\alpha) p_k$ ($0 < \alpha < 1$) gives $\Delta^2(\alpha p_k, (1-\alpha) p_k) \approx 0\#$, so $d_{ab} \approx 0\#$. Since all other distances in a generic event are strictly positive ($> 0\#$), $(a, b)$ must recombine first into $\alpha p_k + (1-\alpha) p_k \approx p_k$, immediately yielding the identical event $E$.
- **Exact Zero-Energy IR Safety** ($e^+e^-$ $k_t$ and $pp$ $k_t$ ($p=1$) with $E_s = 0$ / $p_{ts} = 0$, on a relaxed physicality predicate allowing $0\# \le p_t^2$): Zero-momentum particles have $d_{sB} = d_{sj} = 0$ and recombine/finish without altering any hard 4-momentum.

#### Milestone 2: Full $\varepsilon$-$\delta$ IRC Safety (Main Theorem)
This covers **all** $p \in \{1, 0, -1\}$ (including **anti-$k_t$**, where $p_{ts} > 0$ is mandatory because of $p_{ts}^{-2}$) and **multiple simultaneous soft emissions** (Salam Fig. 5 & Sect. 4.4.1):

1. **$\varepsilon$-$\delta$ Collinear Safety (`CollinearSafe`)**:
   > For every generic event $E$ with hard jets $J_{\text{hard}}$, every $p_k \in E$, splitting fraction $\alpha \in (0, 1)$, and $\varepsilon > 0$, there exists $\delta > 0$ such that replacing $p_k$ by any physical pair $(p_a, p_b)$ with `Near δ (p_a + p_b) p_k` and $\Delta^2(p_a, p_b) < \delta$ yields hard jets `JetSetsNear ε J_hard J'_hard`.
   - **Proof Idea**:
     1. Show that for sufficiently small $\delta$, $d_{ab} = \min(p_{ta}^{2p}, p_{tb}^{2p}) \Delta^2(p_a, p_b) / R^2$ is strictly smaller than every other $d_{ij}$ and $d_{iB}$ in the perturbed event (for all $p \in \{1, 0, -1\}$ — note that for anti-$k_t$, $\min(p_{ta}^{-2}, p_{tb}^{-2})$ is bounded above by $p_{tk}^{-2} / \max(\alpha, 1-\alpha)^2$, so $\Delta^2(p_a, p_b) \to 0$ still forces $d_{ab} \to 0$, exactly as Salam Sect. 2.2.5 explains!).
     2. Therefore $(p_a, p_b)$ is forced to be the **first** clustering step, producing $p_a + p_b$ within $\delta$ of $p_k$.
     3. Apply the **Finite-Step Continuity Lemma**: for any `GenericTrace γ E J`, there exists $\delta_0 > 0$ such that any event $E'$ elementwise within $\delta_0$ of $E$ follows the exact same sequence of merges/beam steps and outputs jets within $\varepsilon$ of $J$.

2. **$\varepsilon$-$\delta$ Multi-Emission Infrared Safety (`InfraredSafe`)**:
   > For every generic event $E$ with hard jets $J_{\text{hard}}$ and every $\varepsilon > 0$, there exists $\delta > 0$ such that for any finite list of soft particles $S$ with $\sum_{s \in S} E_s < \delta$ (and $\sum_{s \in S} p_{ts} < \delta$), any clustering trace of $E \mathbin{+\!+} S$ produces hard jets `JetSetsNear ε J_hard J'_hard`.
   - **Unified Proof Architecture — Stuttering Bisimulation (`PerturbedSim`)**:
     - Define an invariant `PerturbedSim η δ_s (A, F) (A', F')` relating an unperturbed state `(A, F)` of `E` to a perturbed state `(A', F')` of `E ++ S`:
       - `A'` partitions (up to `_↭_`) into `A'_hard ++ A'_soft`, where `A'_hard` is in bijection with `A` with each matched particle within `η` of its unperturbed counterpart, and `sumEnergy A'_soft < δ_s`.
       - `F'` partitions into `F'_hard ++ F'_soft`, where `F'_hard` is in bijection with `F` within `η`, and every particle in `F'_soft` has $p_t^2 < p_{t,\min}^2$ (so it is discarded by the hard-jet filter).
     - **Step-Preservation Lemma** (proved by case analysis on the chosen minimum step of `A'`, with exponent-specific distance bounds for $p \in \{1, 0, -1\}$):
       - **Stuttering steps** (reduce $|A'|$ by 1, leave `(A, F)` unchanged):
         - *Soft–Soft merge*: merges two elements of `A'_soft`; preserves total soft energy `< δ_s`.
         - *Soft–Beam promotion*: moves a soft particle to `F'_soft`; since its $p_t < \delta_s < p_{t,\min}$, it will be filtered out.
         - *Soft–Hard merge*: absorbs a soft particle $s$ into a hard pseudojet $h' \in A'_{\text{hard}}$; increases the perturbation of $h'$ by at most $E_s$, so total cumulative perturbation across all soft absorptions stays bounded by $\sum_{s \in S} E_s < \delta$!
       - **Synchronized hard steps** (reduce both $|A|$ and $|A'|$ by 1):
         - *Hard–Hard merge* or *Hard–Beam promotion*: by choosing $\delta$ small enough that all hard distance perturbations stay strictly below $\gamma / 2$, the only hard–hard or hard–beam step that can win in `A'` is the **unique** winning step of `A`!
     - **Special check for anti-$k_t$ ($p = -1$)**:
       - Because $d_{sB} = p_{ts}^{-2}$ and $d_{ss'} = \min(p_{ts}^{-2}, p_{ts'}^{-2}) \Delta R_{ss'}^2 / R^2$ are *large* when $p_{ts}$ is small, soft particles never preempt hard–hard merges except by being absorbed into a hard particle ($d_{hs} = p_{th}^{-2} \Delta R_{hs}^2 / R^2$, a stuttering soft–hard step!) or waiting until all hard particles have finished (when $A = \emptyset$, all remaining soft particles cluster among themselves and finish with $p_t < \sum p_{ts} < \delta < p_{t,\min}$).
       - The exact same `PerturbedSim` invariant handles $p = 1$, $p = 0$, and $p = -1$ uniformly!
     - By strong induction on `length A'`, when `A'` reaches `[]`, `A` must also be `[]` (since `A'_hard` is in bijection with `A`), and filtering `F'` by $p_{t,\min}$ removes `F'_soft` and leaves `F'_hard`, which is `JetSetsNear ε J_hard`!

---

## 5. Proposed Module & Directory Structure

```text
JetAlg-agda/
├── JetAlg.agda-lib                         # depends on: standard-library (v2.3)
├── Plan.md                                 # this document
├── lit/
│   └── TowardsJetography.pdf               # arXiv:0906.1833
└── src/
    ├── Algebra/
    │   ├── OrderedHeytingField.agda        # OrderedHeytingField & DecOrderedHeytingField bundles
    │   ├── OrderedHeytingField/
    │   │   ├── Properties.agda             # 0<1, 2⁻¹, density, inversion, Near/abs bounds
    │   │   └── Instances/
    │   │       └── Rational.agda           # ℚ instance via Data.Rational.Properties.heytingField
    ├── Physics/
    │   ├── FourMomentum.agda               # P4 F, setoid, E-scheme addition, Minkowski dot, pt²
    │   ├── Kinematics.agda                 # Abstract KinematicSpace (Δ² + axioms)
    │   └── Kinematics/
    │       ├── EE.agda                     # Exact algebraic massless e+e- (1 - cos θ = p·q / E_i E_j)
    │       └── Hadron.agda                 # Cylindrical (y, φ) ΔR² parameterized over ElementaryOps
    ├── Jet/
    │   ├── Recombination.agda              # Abstract RecombinationScheme + EScheme (+ optional EtScheme)
    │   ├── Event.agda                      # Events modulo _↭_, hard-jet filter, JetSetsNear
    │   ├── SequentialRecombination.agda    # DistanceMeasure, ClusterStep, ClusterTrace, executable cluster + soundness
    │   ├── Algorithms/
    │   │   ├── EE/
    │   │   │   ├── Kt.agda                 # e+e- kt / Durham (Salam Eq. 4)
    │   │   │   └── Jade.agda               # Optional: JADE (Salam Eq. 3)
    │   │   └── Hadron/
    │   │       └── GenKt.agda              # Generalized kt for p ∈ {kt, ca, anti-kt} (Salam Eq. 10)
    │   ├── Safety/
    │   │   ├── Definitions.agda            # GenericTrace, Exact & ε-δ CollinearSafe, InfraredSafe, IRCSafe
    │   │   ├── Continuity.agda             # Finite-step stability of GenericTrace under δ-perturbations
    │   │   ├── Collinear.agda              # Exact & ε-δ collinear safety for e+e- kt and GenKt (p = 1, 0, -1)
    │   │   ├── Simulation.agda             # PerturbedSim stuttering-bisimulation framework
    │   │   └── Infrared.agda               # Exact & ε-δ multi-emission IR safety for e+e- kt and GenKt (p = 1, 0, -1)
    │   └── Theorems.agda                   # Top-level summary exporting GenKt.isIRCSafe & EE.Kt.isIRCSafe
    └── Examples/
        └── RationalDemo.agda               # Concrete executable clustering tests over ℚ
```

---

## 6. Phased Implementation Roadmap

### Phase 0: Project Scaffolding & Field Foundations
- Create `JetAlg.agda-lib` referencing `standard-library`.
- Implement `Algebra.OrderedHeytingField`, `Algebra.OrderedHeytingField.Properties`, and `Algebra.OrderedHeytingField.Instances.Rational`.
- **Verification**: All files typecheck cleanly via `agda_load_and_goals` with `--safe --cubical-compatible` and zero holes; `ℚ` instantiates `DecOrderedHeytingField`.

### Phase 1: Kinematics, 4-Momenta, and Recombination
- Implement `Physics.FourMomentum` (with `Algebra.Solver.Ring` where helpful for algebraic identities), `Physics.Kinematics`, `Physics.Kinematics.EE`, `Physics.Kinematics.Hadron`, and `Jet.Recombination` (`EScheme`).
- Implement `Jet.Event` (events modulo `Data.List.Relation.Binary.Permutation.Setoid`, hard-jet filtering, `JetSetsNear`).
- **Verification**: Prove $E$-scheme commutativity, associativity, and soft-absorption bounds; prove massless $e^+e^-$ `KinematicSpace` axioms purely algebraically.

### Phase 2: Sequential Recombination Engine & Algorithms
- Implement `Jet.SequentialRecombination`:
  - `DistanceMeasure` record.
  - Relational `ClusterStep` and `ClusterTrace` (with permutation invariance and termination bound `steps ≤ length E`).
  - Executable `cluster` using `Data.List.Extrema.argmin` over `DecOrderedHeytingField`, plus `cluster-sound`.
- Instantiate `Jet.Algorithms.EE.Kt` and `Jet.Algorithms.Hadron.GenKt` (`kt`, `ca`, `anti-kt`).
- Add `Examples.RationalDemo` to test clustering small 2–4 particle events over $\mathbb{Q}$.
- **Verification**: `cluster-sound` proved with zero holes; concrete $\mathbb{Q}$ examples normalize as expected.

### Phase 3: Genericity, Continuity, and Exact IRC Safety (Milestone 1)
- Implement `Jet.Safety.Definitions` (`GenericTrace`, exact and $\varepsilon$-$\delta$ IRC safety).
- Implement `Jet.Safety.Continuity` (finite-step continuity of `GenericTrace` under $\delta$-perturbations of hard particles).
- Prove **exact collinear safety** for `EE.Kt` and `Hadron.GenKt` ($p \in \{1, 0, -1\}$) in `Jet.Safety.Collinear`.
- **Verification**: Exact collinear safety theorems check cleanly with no holes.

### Phase 4: Full $\varepsilon$-$\delta$ Collinear Safety
- Extend `Jet.Safety.Collinear` to prove full $\varepsilon$-$\delta$ collinear safety for `EE.Kt` and `Hadron.GenKt` ($p \in \{1, 0, -1\}$) by combining the forced-first-merge lemma with `Jet.Safety.Continuity`.
- **Verification**: `EE.Kt.collinearSafe` and `Hadron.GenKt.collinearSafe` check cleanly for all three exponents.

### Phase 5: Stuttering Bisimulation & Full $\varepsilon$-$\delta$ Infrared Safety (Milestone 2)
- Implement `Jet.Safety.Simulation` (`PerturbedSim` and the generic step-induction theorem).
- Prove `Jet.Safety.Infrared` in increasing order of subtlety:
  1. `EE.Kt` (no beam distance).
  2. `Hadron.GenKt` for $p = 1$ ($k_t$).
  3. `Hadron.GenKt` for $p = 0$ (Cambridge/Aachen).
  4. `Hadron.GenKt` for $p = -1$ (anti-$k_t$).
- Combine collinear and infrared safety into `Jet.Theorems` (`genKt-isIRCSafe`).
- **Verification**: Full dependency graph passes `agda_check_modules` with zero warnings, zero errors, and zero open holes.

### Phase 6 (Optional Extensions)
- Formalize **JADE** (Eq. 3) and verify collinear/IR safety (and optionally contrast its lack of angular reach / rIRC safety).
- Formalize **exclusive $k_t$** (Eq. 8) and prove equivalence of its clustering sequence to inclusive $k_t$.
- Formalize the **Snowmass $E_t$-weighted recombination scheme** (Eq. 16).
- Formalize the **FastJet asymmetric distance equivalence** (Salam Sect. 3.1.1, Eqs. 17–19: $\min_{i,j} d_{ij} = \min_i (p_{ti}^2 \min_j \Delta R_{ij}^2)$).

---

## 7. Key Risks, Subtleties & Design Trade-offs

| Issue | Challenge | Planned Resolution |
|---|---|---|
| **Setoid boilerplate** | `_≈_` instead of `_≡_` causes congruence proof overhead across lists and permutations. | Use `Relation.Binary.Reasoning.Setoid`, `Data.List.Relation.Binary.Permutation.Setoid`, and bundle congruence proofs into record fields early. |
| **Ties & boundary degeneracies** | Equal distances ($d_{ij} \approx d_{kl}$ or $\Delta R_{ij} \approx R$) break naive $\varepsilon$-$\delta$ stability. | Require `GenericTrace γ` (strict minimum gap $\gamma > 0$ at each step and away from $p_{t,\min}$), matching the physical "away from measure-zero boundaries" condition. |
| **Anti-$k_t$ at $p_t = 0$** | $p_{ts}^{-2}$ is undefined at exact $p_{ts} = 0$. | Restrict physical particles to $p_t^2 > 0$ and prove IR safety in the $\varepsilon$-$\delta$ limit ($0 < \sum p_{ts} < \delta$), where all inverses exist constructively via `HeytingField.#⇒invertible`. |
| **Transcendental functions ($\ln, \operatorname{atan2}$)** | Agda has no built-in real analysis library for rapidity $y$ and azimuth $\phi$. | Abstract angular distance via `KinematicSpace` (axiomatizing only non-negativity, symmetry, collinear vanishing, scale invariance, and local continuity). Provide an axiom-free algebraic instance for massless $e^+e^-$ and a modular `ElementaryOps`-parameterized instance for hadron $(y, \phi)$. |
| **Constructive vs. decidable order** | `argmin` needs `Total _≤_`, which fails constructively for $\mathbb{R}$. | Separate `OrderedHeytingField` (used for relational `ClusterTrace` and all IRC proofs) from `DecOrderedHeytingField` (used for executable `cluster` + `cluster-sound`). |

---

## 8. Agda MCP & Development Guidelines

Every implementation phase will follow these development guidelines:
1. **Headline proofs with holes across the whole project**: Before filling in proof bodies, define all core data/record types and declare every module's "headline" theorems with exact type signatures and `?` holes. Verify that the entire dependency graph typechecks cleanly (only open holes, zero type errors) and commit this skeleton.
2. **Sequential subagent proof discharge**: Assign Hydrogen (`flash`) subagents one module at a time in dependency order to discharge the open holes using the Agda MCP loop (`agda_load_and_goals`, `agda_unify_with_hole`, `agda_hole_action`), verifying zero holes and zero regressions after each module.
3. **Solver discipline**: Use stdlib's sparse `Tactic.RingSolver.Core.*` engine via `Tactic.CommutativeRingSolver` (and **no other** `RingSolver` from `agda-stdlib`), exposed as `ring-solve` (alongside small `solve-<`, `solve-≤`, `solve-Near` lemmas) in `Algebra.OrderedHeytingField.Properties` to discharge polynomial identities automatically.
4. **One file at a time & resource limits**: Check files one at a time so slow files are immediately identified. **Every module must compile in under 3 minutes and under 8 GB RAM** (`+RTS -M8G -RTS` whenever invoking `agda` on the CLI); if any module exceeds this, stop and diagnose why (e.g., avoid `with` on `Σ`-returning continuity/existence lemmas — use `let (δ , ...) = ... in ...` instead to prevent `with`-abstraction blowup).
5. **Discover before defining**: Query `agda_search_library` and `agda_get_module_summary` to reuse existing `agda-stdlib` v2.3 lemmas (`Algebra.Apartness.*`, `Algebra.Properties.Ring`, `Relation.Binary.*`, `Data.List.Extrema`, `Data.List.Relation.Binary.Permutation.Setoid`, `Induction.WellFounded`).
6. **Incremental hole-driven proofs**: Drive proofs via `agda_load_and_goals`, `agda_unify_with_hole`, and `agda_hole_action` (`GOAL`, `CASE_SPLIT`, `REFINE`, `GIVE`, `HELPER`).
7. **Regression checking**: After modifying any shared module (especially `OrderedHeytingField` or `FourMomentum`), check dependent modules one at a time to verify zero errors, warnings, or remaining holes.

### Headline Proofs by Module

We use stdlib's sparse `Tactic.RingSolver.Core.*` engine via `Tactic.CommutativeRingSolver` (and no other `RingSolver` from `agda-stdlib`), exposed as `ring-solve` in `Algebra.OrderedHeytingField.Properties`.

| Module | Headline Declarations (initially `?` holes) |
|---|---|
| `Tactic.CommutativeRingSolver` | `norm`, `Soundness.solve-by-norm`, `solve-ring` (built atop `Tactic.RingSolver.Core.*` over `ℤ` coefficients) |
| `Algebra.OrderedHeytingField.Min` | `fromDec`, `min-comm`, `min-idem`, `min-mono-≤`, `min-mono-<`, `min-+-distribʳ`, `min-pos`, `min-nonNeg`, `Near-min` |
| `Algebra.OrderedHeytingField.Continuity` | `Near-inv⁺-cont` |
| `Physics.FourMomentum` | `cauchy-schwarz-3`, `0≤∙₄`, `IsPhysical-+₄`, `IsPhysical-scale`, `IsPhysical-resp-≈`, `HasPosPt-scale`, `HasPosPt-resp-≈`, `Near₄-pt²-cont`, `Near₄-∙₄-cont` |
| `Physics.Kinematics.EE` | `EE-Δ²-cong`, `EE-0≤Δ²`, `EE-Δ²-sym`, `EE-Δ²-collinear`, `EE-Δ²-scaleˡ`, `EE-Δ²-cont`, `EE-KinematicSpace` |
| `Physics.Kinematics.Hadron` | `Hadron-Valid-resp-≈`, `Hadron-Valid-scale`, `Hadron-Δ²-cong`, `Hadron-0≤Δ²`, `Hadron-Δ²-sym`, `Hadron-Δ²-collinear`, `Hadron-Δ²-scaleˡ`, `Hadron-Δ²-cont`, `Hadron-KinematicSpace` |
| `Jet.Recombination` | `EScheme`, `EE-EScheme`, `Hadron-EScheme` (congruence, commutativity, soft absorption, continuity) |
| `Jet.Event` | `ListNear-*`, `JetSetsNear-*`, `HardFilter-unique`, `HardFilter-stable` |
| `Jet.SequentialRecombination` | `ClusterStep-length`, `ClusterTrace-perm`, `cluster`, `cluster-sound` |
| `Jet.Algorithms.EE.Kt` | `EE-Kt-DistanceMeasure` (congruence, symmetry, non-negativity, continuity) |
| `Jet.Algorithms.Hadron.GenKt` | `ptPow-cong`, `0<ptPow`, `ptPow-cont`, `GenKt-merge-valid`, `GenKt-DistanceMeasure` |
| `Jet.Safety.Definitions` | `GenericTrace-unique` |
| `Jet.Safety.Continuity` | `GenericTrace-cont`, `GenericEvent-cont` |
| `Jet.Safety.Collinear` | `forced-first-merge`, `EE-Kt-exactCollinearSafe`, `GenKt-exactCollinearSafe`, `EE-Kt-collinearSafe`, `GenKt-collinearSafe` |
| `Jet.Safety.Simulation` | `sim-induction` |
| `Jet.Safety.Infrared` | `EE-Kt-infraredSafe`, `GenKt-kt-infraredSafe`, `GenKt-ca-infraredSafe`, `GenKt-anti-kt-infraredSafe`, `GenKt-infraredSafe` |
| `Jet.Theorems` | `EE-Kt-isIRCSafe`, `GenKt-isIRCSafe` |
| `Examples.RationalDemo` | Executable `ℚ` clustering demos using `EE.Kt` |

---

## 9. Current Status & Remaining Work

### Completed (`--safe --cubical-compatible`, zero errors, zero holes, all < 3 min & < 8 GB RAM)

All modules through **Phase 4** are complete, verified with `agda +RTS -M8G -RTS`, and committed on `main`:

- **Phase 0 (Algebra & Ring Solver)**:
  - `Tactic.CommutativeRingSolver` (1.3s) — sparse `ℤ`-polynomial normalizer + reflection macro (`solve-ring`) built on `agda-stdlib` v2.3 `Tactic.RingSolver.Core.*`.
  - `Algebra.OrderedHeytingField`, `Instances.Rational`, `Properties` (exposes `ring-solve`, `solve-<`, `solve-≤`, `solve-Near`), `MulBound` (1.1s), `Continuity` (1.1s), `Min` (5.8s).
- **Phase 1 (Physics & Events)**:
  - `Physics.FourMomentum` (9.0s), `Physics.Kinematics` (5.2s), `Physics.Kinematics.EE` (6.0s), `Physics.Kinematics.Hadron` (8.9s), `Jet.Recombination` (5.2s), `Jet.Event` (7.3s).
- **Phase 2 (Sequential Recombination & Algorithms)**:
  - `Jet.SequentialRecombination` (`ClusterStep-length`, `ClusterTrace-perm`, `ClusterTrace-perm-state`, executable `cluster` + `cluster-sound`).
  - `Jet.Algorithms.EE.Kt` (8.2s), `Jet.Algorithms.Hadron.GenKt` (6.1s), `Examples.RationalDemo` (6.6s).
- **Phase 3 (Genericity & Continuity)**:
  - `Jet.Safety.Definitions` (`GenericTrace-unique`, `GenericEvent` with `allPos` margin).
  - `Jet.Safety.Continuity` (43.9s; `Pick1-Near`, `Pick2-Near`, `AllDistNear`, `allDist-cont`, `GenericTrace-cont`, `GenericEvent-cont`).
- **Phase 4 (Collinear Safety — Exact & $\varepsilon$-$\delta$)**:
  - `Jet.Safety.Collinear` (81.8s; `forced-first-merge`, unified `GenericCollinear`, `EE-Kt-exactCollinearSafe`, `EE-Kt-collinearSafe`, `GenKt-exactCollinearSafe`, `GenKt-collinearSafe` for all $p \in \{+1, 0, -1\}$).

### Remaining Work (Phase 5 — Infrared Safety & Finalization)

1. **`src/Jet/Event.agda` (`HardCut` axiom)**:
   - Add `soft-below-cut : Σ Carrier λ δ → (0# < δ) × (∀ p → Near₄ δ (mom p) 0₄ → scaleVal p < cut)` to `HardCut` (required for infrared safety, e.g. when $E = []$ and $S = [s]$ produces a soft beam jet that must be dropped by `HardFilter`).
2. **`src/Jet/Safety/Simulation.agda`** (currently 1 hole: `sim-induction`):
   - Switch to `{-# OPTIONS --safe --cubical-compatible #-}` and complete the stuttering-bisimulation framework.
   - Use backward structural induction on `GenericTrace γ (A , F) ([] , J)` combined with inner structural induction on `ClusterTrace (A' , F') ([] , J')` to handle all 5 step cases uniformly (soft–soft merge, soft–hard merge conserving $\eta + \delta_s$, soft–beam drop via `soft-below-cut`, synchronized hard–hard merge doubling $\eta$, and synchronized hard–beam step) and conclude `JetSetsNear ε H H'` via `HardFilter-stable`.
3. **`src/Jet/Safety/Infrared.agda`** (currently 4 holes):
   - Switch to `{-# OPTIONS --safe --cubical-compatible #-}` and instantiate the generic infrared safety theorem for `EE-Kt-infraredSafe`, `GenKt-kt-infraredSafe`, `GenKt-ca-infraredSafe`, and `GenKt-anti-kt-infraredSafe` (all 4 follow directly from E-scheme recombination, `DistanceMeasure` continuity, `IsPhysical`, and `HardCut.soft-below-cut`).
4. **`src/Jet/Theorems.agda`** (0 holes):
   - Switch from `--allow-unsolved-metas` to `{-# OPTIONS --safe --cubical-compatible #-}` and verify the full dependency graph compiles with zero errors, zero holes, and every module under 3 minutes and 8 GB RAM.
5. **Phase 6 (Optional)**: JADE, exclusive $k_t$, Snowmass $E_t$-weighted scheme, FastJet asymmetric distance equivalence.
