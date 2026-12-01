# Formalizing Jet Reconstruction & IRC Safety in Agda

This repository contains a machine-checked, constructive formalization of sequential recombination jet algorithms and their **Infrared and Collinear (IRC) safety** in Agda (`{-# OPTIONS --safe --cubical-compatible #-}`, with zero `postulate`s and zero open holes), following Gavin P. Salam's *"Towards Jetography"* ([arXiv:0906.1833](https://arxiv.org/abs/0906.1833), Eur. Phys. J. C **67**, 637–686 (2010); local copy in [lit/TowardsJetography.pdf](lit/TowardsJetography.pdf)).

---

## 1. What Is Proved?

The headline results live in [src/Jet/Theorems.agda](src/Jet/Theorems.agda):

- **`EE-Kt-isIRCSafe`** — **$e^+e^-$ $k_t$ (Durham)** algorithm (Salam Eq. 4):
  $$d_{ij} = \frac{2 \min(E_i^2, E_j^2)\, \Delta^2(i, j)}{Q^2}, \qquad d_{iB} = y_{\text{cut}}$$
- **`GenKt-isIRCSafe`** — **Hadron collider ($pp$) inclusive longitudinally invariant generalized $k_t$** (Salam Eq. 10) for all three standard exponents:
  $$d_{ij} = \min(p_{ti}^{2p}, p_{tj}^{2p}) \frac{\Delta R_{ij}^2}{R^2}, \qquad d_{iB} = p_{ti}^{2p}$$
  - $p = +1$ (`kt`): inclusive $k_t$ (Eq. 9)
  - $p = 0$ (`ca`): Cambridge/Aachen
  - $p = -1$ (`anti-kt`): anti-$k_t$

For each algorithm, `IRCSafe` (defined in [src/Jet/Safety/Definitions.agda](src/Jet/Safety/Definitions.agda)) is the pair `CollinearSafe × InfraredSafe`:

1. **$\varepsilon$-$\delta$ Collinear Safety (`CollinearSafe`)** (plus exact algebraic splitting `ExactCollinearSafe`):
   Given any generic hard event $E$ with hard jets $H$, any massless particle $p \in E$, any splitting fraction $\alpha \in (0, 1)$, and any tolerance $\varepsilon > 0$, there exists $\delta > 0$ such that replacing $p$ with any pair $(p_a, p_b)$ near $(\alpha p, (1-\alpha)p)$ with angular separation $\Delta^2(p_a, p_b) < \delta$ produces hard jets $H'$ within $\varepsilon$ of $H$ up to permutation (`JetSetsNear ε H H'`).
2. **$\varepsilon$-$\delta$ Multi-Emission Infrared Safety (`InfraredSafe`)**:
   Given any generic hard event $E$ with hard jets $H$ and any tolerance $\varepsilon > 0$, there exists $\delta > 0$ (independent of the number of soft emissions) such that for **any finite list** $S$ of soft physical particles with $\sum_{s \in S} E_s < \delta$, clustering $E \mathbin{+\!+} S$ produces hard jets $H'$ satisfying `JetSetsNear ε H H'`.

---

## 2. A Guided Tour of the Code

### A. Where to Start Reading

| If you want to see… | Look at | Key declarations |
|---|---|---|
| Top-level IRC safety theorems | [src/Jet/Theorems.agda](src/Jet/Theorems.agda) | `EE-Kt-isIRCSafe`, `GenKt-isIRCSafe` |
| Exact definitions of IRC safety & genericity | [src/Jet/Safety/Definitions.agda](src/Jet/Safety/Definitions.agda) | `GenericEvent`, `GenericTrace`, `CollinearSafe`, `InfraredSafe`, `IRCSafe` |
| How clustering works (spec + executable) | [src/Jet/SequentialRecombination.agda](src/Jet/SequentialRecombination.agda) | `DistanceMeasure`, `ClusterStep`, `ClusterTrace`, `Executable.cluster`, `cluster-sound` |
| Concrete $\mathbb{Q}$ demo & 2-jet witness | [src/Examples/RationalDemo.agda](src/Examples/RationalDemo.agda) | `demo-event`, `demo-jets`, `demo-sound`, `demo-generic`, `demo-2jet-IR-δ` |

---

### B. Algebraic & Analytic Foundations (`src/Algebra/`, `src/Tactic/`)

Because Agda's standard library (`agda-stdlib` v2.3) has no built-in real-numbers object $\mathbb{R}$, all physics and jet modules are parameterized over an abstract ordered field rather than assuming classical $\mathbb{R}$ or global axioms:

- **[src/Algebra/OrderedHeytingField.agda](src/Algebra/OrderedHeytingField.agda)**:
  - `OrderedHeytingField` extends `agda-stdlib`'s `HeytingField` with compatible `<` and `≤`. This is all that is needed for $\varepsilon$-$\delta$ continuity, positive inverses (`inv⁺`), and all IRC safety proofs.
  - `DecOrderedHeytingField` adds trichotomy (`<-tri`), yielding a decidable total order (`≤-total`) used only for the executable `cluster` function.
- **[src/Algebra/OrderedHeytingField/Properties.agda](src/Algebra/OrderedHeytingField/Properties.agda)**, **[Continuity.agda](src/Algebra/OrderedHeytingField/Continuity.agda)**, **[Min.agda](src/Algebra/OrderedHeytingField/Min.agda)**, **[MulBound.agda](src/Algebra/OrderedHeytingField/MulBound.agda)**:
  - Constructive density (`half`, `both<`), `Near ε x y` (defined as `-ε < x - y × x - y < ε`, avoiding square roots and decidability), `Near-inv⁺-cont` (continuity of $x \mapsto x^{-1}$ for $x > 0$, essential for anti-$k_t$), and `HasMin` (`min` without requiring `Total _≤_`).
- **[src/Algebra/OrderedHeytingField/Instances/Rational.agda](src/Algebra/OrderedHeytingField/Instances/Rational.agda)**:
  - Concrete `DecOrderedHeytingField` instance over $\mathbb{Q}$.
- **[src/Tactic/CommutativeRingSolver.agda](src/Tactic/CommutativeRingSolver.agda)**:
  - Reflection-based polynomial identity solver (`solve-ring`, exposed as `ring-solve` in `Properties.agda`) built atop `agda-stdlib`'s sparse `Tactic.RingSolver.Core.*` over `ℤ` coefficients.

---

### C. 4-Momenta, Kinematics & Recombination (`src/Physics/`, `src/Jet/`)

- **[src/Physics/FourMomentum.agda](src/Physics/FourMomentum.agda)**:
  - `P4` $(E, p_x, p_y, p_z)$ with setoid equality `_≈₄_`, E-scheme addition `_+₄_`, scalar multiplication `_·₄_`, $p_t^2 = p_x^2 + p_y^2$, Minkowski product `_∙₄_`, `IsPhysical` ($0 < E$ and $0 \le m^2$), `IsMassless` ($0 < E$ and $m^2 \approx 0$), `HasPosPt` ($0 < p_t^2$), Cauchy–Schwarz (`cauchy-schwarz-3`), non-negativity of $p \cdot q$ for physical momenta (`0≤∙₄`), and `Near₄` continuity.
- **[src/Physics/Kinematics.agda](src/Physics/Kinematics.agda)**:
  - Abstract `KinematicSpace` interface decoupling the angular metric `Δ²` (non-negativity, symmetry, collinear vanishing, scale invariance, local continuity) from transcendental functions.
  - **[src/Physics/Kinematics/EE.agda](src/Physics/Kinematics/EE.agda)**: Purely algebraic $e^+e^-$ instantiation with $\Delta^2(p, q) = (p \cdot q) / (E_p E_q)$ (equals $1 - \cos\theta_{pq}$ on massless particles).
  - **[src/Physics/Kinematics/Hadron.agda](src/Physics/Kinematics/Hadron.agda)**: Hadron $(y, \phi)$ instantiation $\Delta R^2 = (y_p - y_q)^2 + (\Delta\phi_{pq})^2$ parameterized over an `ElementaryOps` record (providing rapidity `rap`, azimuthal difference `Δφ`, their continuity/scale-invariance, and the $R < \pi$ radius bound `ΔR²<Rmax²⇒posPt-+`).
- **[src/Jet/Recombination.agda](src/Jet/Recombination.agda)**:
  - Abstract `RecombinationScheme` (supporting a domain guard `CanCombine`, needed because $E$-scheme recombination in hadron colliders requires $p_t^2(p + q) > 0$) and instances `EE-EScheme` (`CanCombine = ⊤`) and `Hadron-EScheme` (`CanCombine = HasPosPt (p + q)`).
- **[src/Jet/Event.agda](src/Jet/Event.agda)**:
  - `Event` and `JetSet` modulo setoid permutation `_↭_`, `ListNear` / `JetSetsNear` ($\varepsilon$-proximity up to permutation), `IsSoftList` ($\sum E_s < \delta$), and `HardCut` (`HardFilter`, `HardFilter-stable`, `soft-below-cut`).

---

### D. Sequential Recombination & Jet Algorithms

- **[src/Jet/SequentialRecombination.agda](src/Jet/SequentialRecombination.agda)**:
  - `DistanceMeasure` (`dᵢⱼ`, `dᵢB`, symmetry, congruence, continuity, and `merge-valid`).
  - **Relational semantics** (`ClusterStep`, `ClusterTrace`, `ClustersTo`): non-deterministic over ties, strictly decreasing active list length (`ClusterStep-length`), and permutation-invariant (`ClusterTrace-perm`).
  - **Executable algorithm** (`Executable.cluster` + `cluster-sound`): picks the minimum pair or beam step over `DecOrderedHeytingField` and proves it refines `ClustersTo`.
- **[src/Jet/Algorithms/EE/Kt.agda](src/Jet/Algorithms/EE/Kt.agda)** & **[src/Jet/Algorithms/Hadron/GenKt.agda](src/Jet/Algorithms/Hadron/GenKt.agda)**:
  - Instantiate `DistanceMeasure` for $e^+e^-$ $k_t$ (`EE-Kt-DistanceMeasure`) and Hadron generalized $k_t$ (`GenKt-DistanceMeasure exp` for `exp ∈ {kt, ca, anti-kt}`).
  - In `GenKt.agda`, `GenKt-merge-valid` proves algebraically that if $d_{ij} \le d_{iB}, d_{jB}$ and $R^2 < R_{\max}^2$, then $\Delta R_{ij}^2 < R_{\max}^2$, so $p_t^2(p_i + p_j) > 0$ and merging is always valid.

---

### E. How the IRC Safety Proofs Work (`src/Jet/Safety/`)

1. **Genericity (`GenericEvent`, [Definitions.agda](src/Jet/Safety/Definitions.agda))**:
   - Perturbative IRC safety holds away from measure-zero ties and cut boundaries. `GenericEvent γ E J` records an explicit margin $\gamma > 0$:
     - Every merge/beam step in `GenericTrace` beats all competing steps by at least $\gamma$ (`IsStrictMinPair`, `IsStrictMinBeam`), with an order-independent terminal phase `g-finish` (`AllBeamsWin`) so constant-$d_{iB}$ algorithms ($e^+e^-$ $k_t$, Hadron C/A) apply to arbitrary $N$-jet events.
     - Final jets stay $\gamma$ away from the hard-jet cut (`AwayFromCut γ`), and initial pairs have `γ ≤ dᵢⱼ u v` (`allPos`).
     - Any `GenericTrace` has a unique clustering outcome up to permutation (`GenericTrace-unique`).
2. **Finite-Step Trace Continuity ([Continuity.agda](src/Jet/Safety/Continuity.agda))**:
   - `GenericTrace-cont` / `GenericEvent-cont`: perturbing all input particles by less than $\delta$ keeps every distance within $\gamma/2$, forcing any perturbed clustering trace to follow the exact same sequence of merges and beam promotions and end within $\varepsilon$ of $J$.
3. **Collinear Safety ([Collinear.agda](src/Jet/Safety/Collinear.agda))**:
   - `ForcedMerge.forced-first-merge` shows that if `dᵢⱼ pa pb` is strictly smaller than every other pair and beam distance, `(pa, pb)` must merge first.
   - `GenericCollinear` proves that for $\Delta^2(p_a, p_b) < \delta$ and $(p_a, p_b)$ near $(\alpha p, (1-\alpha)p)$, `dᵢⱼ pa pb` drops below half of every other distance (for all $p \in \{+1, 0, -1\}$ and $e^+e^-$ $k_t$), forcing the first merge and then invoking `GenericEvent-cont`.
4. **Multi-Emission Infrared Safety ([Simulation.agda](src/Jet/Safety/Simulation.agda) & [Infrared.agda](src/Jet/Safety/Infrared.agda))**:
   - `PerturbedSim η δs (A, F) (A', F')` tracks a partition of the active/finished particles into hard particles (elementwise within $\eta$ of the unperturbed trace) and soft particles (with total energy $< \delta_s$ in active, and `IsSoft` in finished), maintaining $\eta + \delta_s \le \delta$.
   - Backward induction on `GenericTrace` and structural induction on $|A'|$ handle all five cases uniformly (`sim-soft-soft`, `sim-soft-hard` conserving $\eta + \delta_s$, `sim-soft-beam` via `soft-below-cut`, `sim-hard-hard` doubling $\eta$, and `sim-hard-beam`) — covering $k_t$, C/A, anti-$k_t$, and $e^+e^-$ $k_t$ in one generic theorem (`generic-infraredSafe`).

---

## 3. Scope & Assumptions to Keep in Mind

- **Separate C and IR limits**: `CollinearSafe` handles a single $1 \to 2$ collinear splitting and `InfraredSafe` handles an arbitrary finite list of soft emissions, matching Salam Sect. 2.1.4.
- **Genericity**: Holds for `GenericEvent γ E J` (away from exact ties and cut boundaries).
- **Hadron $(y, \phi)$**: Parameterized over `ElementaryOps` rather than implementing $\ln$ and $\operatorname{atan2}$ in Agda.
- **$e^+e^-$ angular metric**: Uses $(p \cdot q) / (E_p E_q)$, which equals $1 - \cos\theta_{pq}$ on massless particles and $1 - \beta_p \beta_q \cos\theta_{pq}$ on massive intermediate pseudojets.

---

## 4. Typechecking & Running the Demo

Requires Agda (tested with Agda 2.7.0.1) and `agda-stdlib` v2.3 (configured in [JetAlg.agda-lib](JetAlg.agda-lib)). Every module compiles with `--safe --cubical-compatible` under 4 GB RAM and under 2 minutes:

```bash
# Typecheck the top-level IRC safety theorems
agda +RTS -M4G -RTS src/Jet/Theorems.agda

# Typecheck the concrete ℚ clustering demo & 2-jet non-vacuity witness
agda +RTS -M4G -RTS src/Examples/RationalDemo.agda
```
