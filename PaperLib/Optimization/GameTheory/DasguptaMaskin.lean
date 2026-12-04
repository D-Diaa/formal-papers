module

public import PaperLib.Optimization.GameTheory.DiscontinuousGame
public import PaperLib.Optimization.GameTheory.Kakutani
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.SemicontinuousPayoff
public import PaperLib.Optimization.GameTheory.SymmetricGame

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Dasgupta–Maskin Existence Theorems for Discontinuous and Symmetric Games

This module formalizes the mixed-strategy Nash equilibrium existence theory of Dasgupta and Maskin
(1986) for discontinuous strategic-form games over compact metric linear-order strategy spaces,
together with Nash's (1950) symmetric equilibrium theorem for finite games via Kakutani's
fixed-point theorem, under standard Lean axioms.

## Main definitions

- `PaperLib.GameTheory.IsWeaklyLowerSemicontinuousAt`,
  `PaperLib.GameTheory.IsWeaklyLowerSemicontinuous`: Dasgupta–Maskin weak lower semicontinuity
  (Definition 6) bounding $u_i(z, x_{-i})$ uniformly in $x_{-i}$ by a single convex combination of
  left and right unilateral limit inferiors at $z$.
- `PaperLib.GameTheory.IsStrictlyWeaklyLowerSemicontinuousOnDiag`: strict weak lower
  semicontinuity along diagonal discontinuity profiles $(z, \dots, z) \in D_i$ using the same
  weight $\lambda \in [0, 1]$ as weak lower semicontinuity.
- `PaperLib.GameTheory.stdSimplexToProbabilityMeasure`: embedding of a finite standard simplex
  $\Delta(G)$ into Borel probability measures $\mathcal{P}(S)$ supported on $G$.

## Main results

- `PaperLib.GameTheory.exists_discretized_isNashEquilibrium`,
  `PaperLib.GameTheory.exists_symmetric_isMixedNashEquilibrium`,
  `PaperLib.GameTheory.exists_symmetric_discretized_isNashEquilibrium`: discretized finite-grid
  equilibria and symmetric finite-game mixed Nash equilibria via Kakutani's fixed-point theorem.
- `PaperLib.GameTheory.dasguptaMaskin_lemma2`,
  `PaperLib.GameTheory.countable_slice_of_finite_injective_graphs`,
  `PaperLib.GameTheory.dasguptaMaskin_lemma3`: Dasgupta–Maskin Lemmas 2 and 3 showing that
  strictly improving deviations from a weak limit of discretized equilibria require positive
  opponent-slice discontinuity mass, together with the finite union-of-graphs criterion.
- `PaperLib.GameTheory.dasguptaMaskin_lemma4`: Dasgupta–Maskin Lemma 4 eliminating profitable
  pure deviations by sequential Fatou approximation outside the countable exception set and
  establishing payoff convergence via upper semicontinuity of the payoff sum.
- `PaperLib.GameTheory.exists_isNashEquilibrium_mixedExtension_of_dasguptaMaskin`: Dasgupta and
  Maskin's mixed-strategy Nash equilibrium existence theorem (Theorem 5).
- Symmetric atomless equilibrium (Theorem 6*):
  `PaperLib.GameTheory.exists_symmetric_atomless_isNashEquilibrium_mixedExtension_of_dasguptaMaskin`
  guarantees a symmetric Nash equilibrium placing zero mass on diagonal discontinuities.

## References

- P. Dasgupta and E. Maskin (1986), "The Existence of Equilibrium in Discontinuous Economic Games,
  I: Theory", *The Review of Economic Studies* 53(1), 1–26.
- J. F. Nash (1950), "Equilibrium points in $n$-person games", *Proc. Natl. Acad. Sci. U.S.A.*
  36(1), 48–49, `doi:10.1073/pnas.36.1.48`.
- I. L. Glicksberg (1952), "A further generalization of the Kakutani fixed point theorem, with
  application to Nash equilibrium points", *Proc. Amer. Math. Soc.* 3(1), 170–174.
-/

public section

namespace PaperLib

open GameTheory Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace GameTheory

section WeakLowerSemicontinuity

/-- **Weak lower semicontinuity at a point** (Dasgupta & Maskin 1986, Definition 6): at strategy
$z \in S_i$, there exists a weight $\lambda \in [0, 1]$ (with one-sided filter non-emptiness guards
when $\lambda \ne 0$ or $\lambda \ne 1$) such that for every opponent profile $x_{-i}$,
$u_i(z, x_{-i}) \le \lambda \liminf_{y \to z^-} u_i(y, x_{-i}) +
(1 - \lambda) \liminf_{y \to z^+} u_i(y, x_{-i})$. -/
def IsWeaklyLowerSemicontinuousAt {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)]
    (u : ι → (∀ j, S j) → ℝ) (i : ι) (z : S i) : Prop :=
  ∃ lam : ℝ, lam ∈ Set.Icc 0 1 ∧
    (lam ≠ 0 → (𝓝[<] z).NeBot) ∧ (lam ≠ 1 → (𝓝[>] z).NeBot) ∧
    ∀ x_neg : opponentSpace S i,
      u i (combineStrategy i z x_neg) ≤
        lam * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[<] z) +
        (1 - lam) * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[>] z)

/-- Equivalence unfolding `IsWeaklyLowerSemicontinuousAt`. -/
theorem isWeaklyLowerSemicontinuousAt_iff {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {z : S i} :
    IsWeaklyLowerSemicontinuousAt u i z ↔
      ∃ lam : ℝ, lam ∈ Set.Icc 0 1 ∧
        (lam ≠ 0 → (𝓝[<] z).NeBot) ∧ (lam ≠ 1 → (𝓝[>] z).NeBot) ∧
        ∀ x_neg : opponentSpace S i,
          u i (combineStrategy i z x_neg) ≤
            lam * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[<] z) +
            (1 - lam) * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[>] z) :=
  Iff.rfl

/-- Chosen convex-combination weight $\lambda \in [0, 1]$ witnessing
`IsWeaklyLowerSemicontinuousAt u i z`. -/
noncomputable def IsWeaklyLowerSemicontinuousAt.lam {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {z : S i}
    (h : IsWeaklyLowerSemicontinuousAt u i z) : ℝ :=
  Classical.choose h

/-- The chosen weight `h.lam` lies in $[0, 1]$. -/
theorem IsWeaklyLowerSemicontinuousAt.lam_mem_Icc {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {z : S i}
    (h : IsWeaklyLowerSemicontinuousAt u i z) : h.lam ∈ Set.Icc 0 1 :=
  (Classical.choose_spec h).1

/-- When `h.lam ≠ 0`, the left punctured neighborhood filter `𝓝[<] z` is `NeBot`. -/
theorem IsWeaklyLowerSemicontinuousAt.neBot_nhdsLT {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {z : S i}
    (h : IsWeaklyLowerSemicontinuousAt u i z) (hne : h.lam ≠ 0) : (𝓝[<] z).NeBot :=
  (Classical.choose_spec h).2.1 hne

/-- When `h.lam ≠ 1`, the right punctured neighborhood filter `𝓝[>] z` is `NeBot`. -/
theorem IsWeaklyLowerSemicontinuousAt.neBot_nhdsGT {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {z : S i}
    (h : IsWeaklyLowerSemicontinuousAt u i z) (hne : h.lam ≠ 1) : (𝓝[>] z).NeBot :=
  (Classical.choose_spec h).2.2.1 hne

/-- Uniform weak lower semicontinuity inequality for `h.lam` across all opponent profiles
$x_{-i}$. -/
theorem IsWeaklyLowerSemicontinuousAt.le_liminf {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {z : S i}
    (h : IsWeaklyLowerSemicontinuousAt u i z) (x_neg : opponentSpace S i) :
    u i (combineStrategy i z x_neg) ≤
      h.lam * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[<] z) +
      (1 - h.lam) * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[>] z) :=
  (Classical.choose_spec h).2.2.2 x_neg

/-- **Weak lower semicontinuity** (Dasgupta & Maskin 1986, Definition 6): `u` is weakly lower
semicontinuous at every $(i, z)$. -/
def IsWeaklyLowerSemicontinuous {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)]
    (u : ι → (∀ j, S j) → ℝ) : Prop :=
  ∀ (i : ι) (z : S i), IsWeaklyLowerSemicontinuousAt u i z

/-- Equivalence unfolding `IsWeaklyLowerSemicontinuous`. -/
theorem isWeaklyLowerSemicontinuous_iff {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)]
    {u : ι → (∀ j, S j) → ℝ} :
    IsWeaklyLowerSemicontinuous u ↔ ∀ (i : ι) (z : S i), IsWeaklyLowerSemicontinuousAt u i z :=
  Iff.rfl

/-- Specialization of `IsWeaklyLowerSemicontinuous` to a player $i$ and strategy $z \in S_i$. -/
theorem IsWeaklyLowerSemicontinuous.at {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)]
    {u : ι → (∀ j, S j) → ℝ} (hu : IsWeaklyLowerSemicontinuous u) (i : ι) (z : S i) :
    IsWeaklyLowerSemicontinuousAt u i z :=
  hu i z

/-- **Strict weak lower semicontinuity on diagonal discontinuities** (Dasgupta & Maskin 1986): for
every $(i, z)$, a single weight $\lambda \in [0, 1]$ witnesses weak lower semicontinuity across all
opponent profiles and satisfies the strict one-sided limit inequality whenever the diagonal profile
$(z, \dots, z)$ lies in $D_i$. -/
def IsStrictlyWeaklyLowerSemicontinuousOnDiag {ι : Type*} [DecidableEq ι] {S : Type*}
    [TopologicalSpace S] [Preorder S]
    (u : ι → (ι → S) → ℝ) (D : ι → Set (ι → S)) : Prop :=
  ∀ (i : ι) (z : S),
    ∃ lam : ℝ, lam ∈ Set.Icc 0 1 ∧
      (lam ≠ 0 → (𝓝[<] z).NeBot) ∧ (lam ≠ 1 → (𝓝[>] z).NeBot) ∧
      (∀ x_neg : opponentSpace (fun _ : ι ↦ S) i,
        u i (combineStrategy i z x_neg) ≤
          lam * Filter.liminf (fun y : S ↦ u i (combineStrategy i y x_neg)) (𝓝[<] z) +
          (1 - lam) * Filter.liminf (fun y : S ↦ u i (combineStrategy i y x_neg)) (𝓝[>] z)) ∧
      ((fun _ : ι ↦ z) ∈ D i →
        u i (fun _ ↦ z) <
          lam * Filter.liminf (fun y : S ↦ u i (Function.update (fun _ : ι ↦ z) i y)) (𝓝[<] z) +
          (1 - lam) * Filter.liminf
            (fun y : S ↦ u i (Function.update (fun _ : ι ↦ z) i y)) (𝓝[>] z))

/-- Equivalence unfolding `IsStrictlyWeaklyLowerSemicontinuousOnDiag`. -/
theorem isStrictlyWeaklyLowerSemicontinuousOnDiag_iff {ι : Type*} [DecidableEq ι] {S : Type*}
    [TopologicalSpace S] [Preorder S] {u : ι → (ι → S) → ℝ} {D : ι → Set (ι → S)} :
    IsStrictlyWeaklyLowerSemicontinuousOnDiag u D ↔
      ∀ (i : ι) (z : S),
        ∃ lam : ℝ, lam ∈ Set.Icc 0 1 ∧
          (lam ≠ 0 → (𝓝[<] z).NeBot) ∧ (lam ≠ 1 → (𝓝[>] z).NeBot) ∧
          (∀ x_neg : opponentSpace (fun _ : ι ↦ S) i,
            u i (combineStrategy i z x_neg) ≤
              lam * Filter.liminf (fun y : S ↦ u i (combineStrategy i y x_neg)) (𝓝[<] z) +
              (1 - lam) * Filter.liminf (fun y : S ↦ u i (combineStrategy i y x_neg)) (𝓝[>] z)) ∧
          ((fun _ : ι ↦ z) ∈ D i →
            u i (fun _ ↦ z) <
              lam * Filter.liminf
                (fun y : S ↦ u i (Function.update (fun _ : ι ↦ z) i y)) (𝓝[<] z) +
              (1 - lam) * Filter.liminf
                (fun y : S ↦ u i (Function.update (fun _ : ι ↦ z) i y)) (𝓝[>] z)) :=
  Iff.rfl

/-- Strict weak lower semicontinuity on the diagonal implies weak lower semicontinuity. -/
theorem IsStrictlyWeaklyLowerSemicontinuousOnDiag.isWeaklyLowerSemicontinuous
    {ι : Type*} [DecidableEq ι] {S : Type*} [TopologicalSpace S] [Preorder S]
    {u : ι → (ι → S) → ℝ} {D : ι → Set (ι → S)}
    (h : IsStrictlyWeaklyLowerSemicontinuousOnDiag u D) : IsWeaklyLowerSemicontinuous u :=
  fun i z ↦ let ⟨lam, hmem, hL, hR, hle, _⟩ := h i z; ⟨lam, hmem, hL, hR, hle⟩

/-- Chosen weight $\lambda \in [0, 1]$ witnessing `IsStrictlyWeaklyLowerSemicontinuousOnDiag` at
$(i, z)$. -/
noncomputable def IsStrictlyWeaklyLowerSemicontinuousOnDiag.lam
    {ι : Type*} [DecidableEq ι] {S : Type*} [TopologicalSpace S] [Preorder S]
    {u : ι → (ι → S) → ℝ} {D : ι → Set (ι → S)}
    (h : IsStrictlyWeaklyLowerSemicontinuousOnDiag u D) (i : ι) (z : S) : ℝ :=
  Classical.choose (h i z)

/-- The chosen weight `h.lam i z` lies in $[0, 1]$. -/
theorem IsStrictlyWeaklyLowerSemicontinuousOnDiag.lam_mem_Icc
    {ι : Type*} [DecidableEq ι] {S : Type*} [TopologicalSpace S] [Preorder S]
    {u : ι → (ι → S) → ℝ} {D : ι → Set (ι → S)}
    (h : IsStrictlyWeaklyLowerSemicontinuousOnDiag u D) (i : ι) (z : S) :
    h.lam i z ∈ Set.Icc 0 1 :=
  (Classical.choose_spec (h i z)).1

/-- When `h.lam i z ≠ 0`, `𝓝[<] z` is `NeBot`. -/
theorem IsStrictlyWeaklyLowerSemicontinuousOnDiag.neBot_nhdsLT
    {ι : Type*} [DecidableEq ι] {S : Type*} [TopologicalSpace S] [Preorder S]
    {u : ι → (ι → S) → ℝ} {D : ι → Set (ι → S)}
    (h : IsStrictlyWeaklyLowerSemicontinuousOnDiag u D) {i : ι} {z : S}
    (hne : h.lam i z ≠ 0) : (𝓝[<] z).NeBot :=
  (Classical.choose_spec (h i z)).2.1 hne

/-- When `h.lam i z ≠ 1`, `𝓝[>] z` is `NeBot`. -/
theorem IsStrictlyWeaklyLowerSemicontinuousOnDiag.neBot_nhdsGT
    {ι : Type*} [DecidableEq ι] {S : Type*} [TopologicalSpace S] [Preorder S]
    {u : ι → (ι → S) → ℝ} {D : ι → Set (ι → S)}
    (h : IsStrictlyWeaklyLowerSemicontinuousOnDiag u D) {i : ι} {z : S}
    (hne : h.lam i z ≠ 1) : (𝓝[>] z).NeBot :=
  (Classical.choose_spec (h i z)).2.2.1 hne

/-- Uniform weak lower semicontinuity inequality for `h.lam i z`. -/
theorem IsStrictlyWeaklyLowerSemicontinuousOnDiag.le_liminf
    {ι : Type*} [DecidableEq ι] {S : Type*} [TopologicalSpace S] [Preorder S]
    {u : ι → (ι → S) → ℝ} {D : ι → Set (ι → S)}
    (h : IsStrictlyWeaklyLowerSemicontinuousOnDiag u D) (i : ι) (z : S)
    (x_neg : opponentSpace (fun _ : ι ↦ S) i) :
    u i (combineStrategy i z x_neg) ≤
      h.lam i z * Filter.liminf (fun y : S ↦ u i (combineStrategy i y x_neg)) (𝓝[<] z) +
      (1 - h.lam i z) * Filter.liminf (fun y : S ↦ u i (combineStrategy i y x_neg)) (𝓝[>] z) :=
  (Classical.choose_spec (h i z)).2.2.2.1 x_neg

/-- Strict diagonal inequality for `h.lam i z` when $(z, \dots, z) \in D_i$. -/
theorem IsStrictlyWeaklyLowerSemicontinuousOnDiag.lt_liminf_diag
    {ι : Type*} [DecidableEq ι] {S : Type*} [TopologicalSpace S] [Preorder S]
    {u : ι → (ι → S) → ℝ} {D : ι → Set (ι → S)}
    (h : IsStrictlyWeaklyLowerSemicontinuousOnDiag u D) {i : ι} {z : S}
    (hz : (fun _ : ι ↦ z) ∈ D i) :
    u i (fun _ ↦ z) <
      h.lam i z * Filter.liminf (fun y : S ↦ u i (Function.update (fun _ : ι ↦ z) i y)) (𝓝[<] z) +
      (1 - h.lam i z) * Filter.liminf
        (fun y : S ↦ u i (Function.update (fun _ : ι ↦ z) i y)) (𝓝[>] z) :=
  (Classical.choose_spec (h i z)).2.2.2.2 hz

/-- Coordinatewise continuity at $z \in S_i$ implies weak lower semicontinuity at $(i, z)$ whenever
at least one one-sided punctured neighborhood filter at $z$ is nontrivial. -/
theorem isWeaklyLowerSemicontinuousAt_of_continuous_coord {ι : Type*} [DecidableEq ι]
    {S : ι → Type*} [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {z : S i}
    (hne : (𝓝[<] z).NeBot ∨ (𝓝[>] z).NeBot)
    (hcont : ∀ x_neg : opponentSpace S i,
      ContinuousAt (fun y : S i ↦ u i (combineStrategy i y x_neg)) z) :
    IsWeaklyLowerSemicontinuousAt u i z := by
  rcases hne with hL | hR
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ ↦ hL, fun h1 ↦ (h1 rfl).elim, fun x_neg ↦ ?_⟩
    have hlim :
        Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[<] z) =
          u i (combineStrategy i z x_neg) :=
      ((hcont x_neg).tendsto.mono_left nhdsWithin_le_nhds).liminf_eq
    rw [hlim, sub_self, one_mul, zero_mul, add_zero]
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun h0 ↦ (h0 rfl).elim, fun _ ↦ hR, fun x_neg ↦ ?_⟩
    have hlim :
        Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[>] z) =
          u i (combineStrategy i z x_neg) :=
      ((hcont x_neg).tendsto.mono_left nhdsWithin_le_nhds).liminf_eq
    rw [hlim, zero_mul, sub_zero, one_mul, zero_add]

/-- Every game with continuous payoff functions on spaces with nontrivial one-sided neighborhoods
is weakly lower semicontinuous. -/
theorem isWeaklyLowerSemicontinuous_of_continuous {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, Preorder (S j)] {u : ι → (∀ j, S j) → ℝ}
    (hne : ∀ (i : ι) (z : S i), (𝓝[<] z).NeBot ∨ (𝓝[>] z).NeBot)
    (hcont : ∀ i, Continuous (u i)) :
    IsWeaklyLowerSemicontinuous u :=
  fun i z ↦ isWeaklyLowerSemicontinuousAt_of_continuous_coord (hne i z) fun x_neg ↦
    ((hcont i).comp (continuous_combineStrategy_left i x_neg)).continuousAt

end WeakLowerSemicontinuity

section DiscretizedAndSymmetricEquilibria

/-- Canonical embedding of a finitely supported probability vector $\sigma \in \Delta(G)$ on a
finite subset $G \subseteq S$ into `ProbabilityMeasure S` via convex combinations of Dirac point
masses. -/
noncomputable def stdSimplexToProbabilityMeasure {S : Type*} [MeasurableSpace S]
    {G : Finset S} (σ : Convexity.StdSimplex ℝ G) : ProbabilityMeasure S :=
  probConvexComb σ (fun a : ↥G ↦ diracProba a.1)

/-- Mapping a vertex simplex `.single a` under `stdSimplexToProbabilityMeasure` yields the Dirac
probability measure at `a.1`. -/
@[simp]
theorem stdSimplexToProbabilityMeasure_single {S : Type*} [MeasurableSpace S]
    {G : Finset S} (a : ↥G) :
    stdSimplexToProbabilityMeasure (Convexity.StdSimplex.single a) = diracProba a.1 :=
  probConvexComb_single a (fun b : ↥G ↦ diracProba b.1)

/-- The measure `stdSimplexToProbabilityMeasure σ` assigns zero mass to `(G : Set S)ᶜ`. -/
theorem toMeasure_stdSimplexToProbabilityMeasure_compl_eq_zero {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {G : Finset S} (σ : Convexity.StdSimplex ℝ G) :
    (stdSimplexToProbabilityMeasure σ : Measure S) ((G : Set S)ᶜ) = 0 := by
  rw [stdSimplexToProbabilityMeasure, toMeasure_probConvexComb, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, diracProba, ProbabilityMeasure.coe_mk, Measure.dirac_apply,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr a.2), mul_zero]

/-- The measure `stdSimplexToProbabilityMeasure σ` assigns full mass `1` to `(G : Set S)`. -/
theorem toMeasure_stdSimplexToProbabilityMeasure_apply_self {S : Type*} [MeasurableSpace S]
    {G : Finset S} (σ : Convexity.StdSimplex ℝ G) :
    (stdSimplexToProbabilityMeasure σ : Measure S) (G : Set S) = 1 := by
  rw [stdSimplexToProbabilityMeasure, toMeasure_probConvexComb, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, smul_eq_mul, diracProba, ProbabilityMeasure.coe_mk]
  have hterm : ∀ a : ↥G,
      ENNReal.ofReal (σ.weights a) * Measure.dirac a.1 (G : Set S) =
        ENNReal.ofReal (σ.weights a) := fun a ↦ by
    rw [Measure.dirac_apply_of_mem a.2, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ σ.weights_nonneg a), σ.total_of_fintype,
    ENNReal.ofReal_one]

/-- Exact equality between the measure-theoretic `mixedExtension` on embedded finite simplices
and the finite-game `mixedPayoff` restricted to the finite grids $G_j$. -/
theorem mixedExtension_stdSimplexToProbabilityMeasure {ι : Type*} [Fintype ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] {G : ∀ j, Finset (S j)}
    {u : ι → (∀ j, S j) → ℝ} {i : ι} (hmeas : Measurable (u i))
    (σ : ∀ j, Convexity.StdSimplex ℝ (G j)) :
    mixedExtension u i (fun j ↦ stdSimplexToProbabilityMeasure (σ j)) =
      mixedPayoff (fun k (a : ∀ j, ↥(G j)) ↦ u k (fun j ↦ (a j).1)) i σ := by
  classical
  have hpi :
      (ProbabilityMeasure.pi (fun j ↦ stdSimplexToProbabilityMeasure (σ j)) :
        Measure (∀ j, S j)) =
        ∑ a : (∀ j, ↥(G j)), ENNReal.ofReal (∏ j, (σ j).weights (a j)) •
          Measure.dirac (fun j ↦ (a j).1) := by
    have hcomp := toMeasure_pi_probConvexComb σ (fun j (a : ↥(G j)) ↦ diracProba a.1)
    have hdir : ∀ a : (∀ j, ↥(G j)),
        (ProbabilityMeasure.pi (fun j ↦ diracProba (a j).1) : Measure (∀ j, S j)) =
          Measure.dirac (fun j ↦ (a j).1) := fun a ↦ by
      rw [← diracProfile_def (fun j ↦ (a j).1), toMeasure_pi_diracProfile]
    simp_rw [hdir] at hcomp
    exact hcomp
  have hint : ∀ a ∈ (Finset.univ : Finset (∀ j, ↥(G j))),
      Integrable (u i)
        (ENNReal.ofReal (∏ j, (σ j).weights (a j)) • Measure.dirac (fun j ↦ (a j).1)) := by
    intro a _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_dirac' _ hmeas.eNorm]
    exact eNorm_lt_top
  rw [mixedExtension_apply, hpi, integral_finsetSum_measure hint, mixedPayoff_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (σ j).weights_nonneg (a j)),
    integral_dirac' _ _ hmeas.stronglyMeasurable]

/-- **Existence of discretized finite-grid equilibria**: for any finite collection of nonempty
finite strategy grids $G_i \subseteq S_i$ and measurable payoffs $u_i$, there exists a mixed
strategy profile $\mu$ supported on $G$ such that no pure deviation inside $G_i$ strictly improves
player $i$'s payoff. -/
theorem exists_discretized_isNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] [∀ j, MeasurableSingletonClass (S j)]
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ i, Measurable (u i))
    (G : ∀ i, Finset (S i)) (hne : ∀ i, (G i).Nonempty) :
    ∃ μ : ∀ i, ProbabilityMeasure (S i),
      (∀ i, (μ i : Measure (S i)) ((G i : Set (S i))ᶜ) = 0) ∧
      ∀ i, ∀ y ∈ G i,
        mixedExtension u i (Function.update μ i (diracProba y)) ≤ mixedExtension u i μ := by
  have : ∀ i, Nonempty ↥(G i) := fun i ↦ ⟨⟨(hne i).choose, (hne i).choose_spec⟩⟩
  let uG : ι → (∀ j, ↥(G j)) → ℝ := fun i a ↦ u i (fun j ↦ (a j).1)
  obtain ⟨σ, hσ⟩ := exists_isMixedNashEquilibrium uG
  let μ : ∀ j, ProbabilityMeasure (S j) := fun j ↦ stdSimplexToProbabilityMeasure (σ j)
  refine ⟨μ, fun i ↦ toMeasure_stdSimplexToProbabilityMeasure_compl_eq_zero (σ i), fun i y hy ↦ ?_⟩
  have hupd : Function.update μ i (diracProba y) =
      fun j ↦ stdSimplexToProbabilityMeasure (Function.update σ i (.single ⟨y, hy⟩) j) := by
    funext j
    rcases eq_or_ne j i with rfl | hji
    · simp [μ]
    · simp [μ, hji]
  rw [hupd, mixedExtension_stdSimplexToProbabilityMeasure (hmeas i),
    mixedExtension_stdSimplexToProbabilityMeasure (hmeas i)]
  exact isMixedNashEquilibrium_iff_pure.mp hσ i ⟨y, hy⟩

/-- The finite-game `mixedPayoff` preserves player-permutation invariance. -/
theorem isPermInvariant_mixedPayoff {ι A : Type*} [Fintype ι] [Fintype A]
    {u : ι → (ι → A) → ℝ} (hu : IsPermInvariant u) : IsPermInvariant (mixedPayoff u) := by
  classical
  intro π i σ
  rw [mixedPayoff_apply, mixedPayoff_apply]
  symm
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun _ : ι ↦ A) π).symm _ _ fun a ↦ ?_
  have hperm : ((Equiv.piCongrLeft (fun _ : ι ↦ A) π).symm a) = permuteProfile π a :=
    funext fun _ ↦ rfl
  rw [hperm, hu π i a]
  congr 1
  exact (Equiv.prod_comp π (fun j ↦ (σ j).weights (a j))).symm

/-- **Nash's symmetric equilibrium theorem** (Nash 1950): every permutation-invariant finite game
with nonempty finite player and action sets admits a symmetric mixed-strategy Nash equilibrium
`(fun _ ↦ σ)`. -/
theorem exists_symmetric_isMixedNashEquilibrium {ι A : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Fintype A] [Nonempty A] {u : ι → (ι → A) → ℝ} (hu : IsPermInvariant u) :
    ∃ σ : Convexity.StdSimplex ℝ A, IsMixedNashEquilibrium u (fun _ ↦ σ) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let K : Set (A → ℝ) := Set.range fun s : Convexity.StdSimplex ℝ A ↦ (⇑s.weights : A → ℝ)
  have hK_ne : K.Nonempty := Set.range_nonempty _
  have hK_comp : IsCompact K :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous
  have hK_conv : Convex ℝ K := Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ A
  let f (x y : A → ℝ) : ℝ := multilinearPayoff u i₀ (Function.update (fun _ : ι ↦ x) i₀ y)
  have hf_cont : ContinuousOn (Function.uncurry f) (K ×ˢ K) := by
    have hupd : Continuous (fun p : (A → ℝ) × (A → ℝ) ↦ Function.update (fun _ : ι ↦ p.1) i₀ p.2) :=
      continuous_pi fun j ↦ by
        rcases eq_or_ne j i₀ with rfl | hji
        · simpa only [Function.update_self] using continuous_snd
        · simp_rw [Function.update_of_ne hji]
          exact continuous_fst
    exact ((continuous_multilinearPayoff u i₀).comp hupd).continuousOn
  have hqc (x : A → ℝ) : QuasiconcaveOn ℝ K (f x) := by
    let L : (A → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦
          ∑ b : A, v b * multilinearPayoff u i₀
            (Function.update (fun _ : ι ↦ x) i₀ (Pi.single b 1))
        map_add' := fun v₁ v₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by simp [mul_assoc, Finset.mul_sum] }
    rw [show f x = ⇑L from funext fun v ↦ multilinearPayoff_update_eq_sum u i₀ (fun _ ↦ x) v]
    exact (L.concaveOn hK_conv).quasiconcaveOn
  obtain ⟨x, hxK, hxB⟩ := kakutani_fixed_point hK_ne hK_comp hK_conv
    (fun _ _ ↦ argmaxOn_subset)
    (fun x hx ↦ nonempty_argmaxOn hK_ne hK_comp
      (hf_cont.comp (Continuous.prodMk_right x).continuousOn fun _ hy ↦ ⟨hx, hy⟩))
    (fun x _ ↦ convex_argmaxOn (hqc x)) (hasClosedGraphOn_argmaxOn hf_cont)
  obtain ⟨σ, rfl⟩ := hxK
  refine ⟨σ, isMixedNashEquilibrium_iff_isNashEquilibrium.mpr ?_⟩
  rw [isNashEquilibrium_const_iff_of_isPermInvariant (isPermInvariant_mixedPayoff hu) i₀ σ]
  intro τ
  have hmax := (mem_argmaxOn_iff.mp hxB).2 (⇑τ.weights) ⟨τ, rfl⟩
  have hupd : Function.update (fun _ : ι ↦ (⇑σ.weights : A → ℝ)) i₀ ⇑τ.weights =
      fun j ↦ ⇑(Function.update (fun _ : ι ↦ σ) i₀ τ j).weights := by
    ext j b
    rcases eq_or_ne j i₀ with rfl | hji <;> simp [*]
  have hconst : (fun _ : ι ↦ (⇑σ.weights : A → ℝ)) = fun j ↦ ⇑((fun _ : ι ↦ σ) j).weights := rfl
  have hself : Function.update (fun _ : ι ↦ (⇑σ.weights : A → ℝ)) i₀ ⇑σ.weights =
      fun _ : ι ↦ ⇑σ.weights := Function.update_eq_self _ _
  change multilinearPayoff u i₀ (Function.update (fun _ : ι ↦ (⇑σ.weights : A → ℝ)) i₀ ⇑τ.weights) ≤
    multilinearPayoff u i₀ (Function.update (fun _ : ι ↦ (⇑σ.weights : A → ℝ)) i₀ ⇑σ.weights)
    at hmax
  rwa [hself, hconst, hupd, ← mixedPayoff_eq_multilinearPayoff,
    ← mixedPayoff_eq_multilinearPayoff] at hmax

/-- **Symmetric discretized finite-grid equilibria**: for a permutation-invariant game and a single
nonempty finite grid $G \subseteq S$, there exists a common mixed strategy $\nu \in \mathcal{P}(S)$
supported on $G$ such that `(fun _ ↦ ν)` is a Nash equilibrium against deviations in $G$. -/
theorem exists_symmetric_discretized_isNashEquilibrium {ι S : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace S] [MeasurableSingletonClass S]
    {u : ι → (ι → S) → ℝ} (hmeas : ∀ i, Measurable (u i))
    (hu : IsPermInvariant u) (G : Finset S) (hne : G.Nonempty) :
    ∃ ν : ProbabilityMeasure S,
      (ν : Measure S) ((G : Set S)ᶜ) = 0 ∧
      ∀ i, ∀ y ∈ G,
        mixedExtension u i (Function.update (fun _ ↦ ν) i (diracProba y)) ≤
          mixedExtension u i (fun _ ↦ ν) := by
  have : Nonempty ↥G := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let uG : ι → (ι → ↥G) → ℝ := fun i a ↦ u i (fun j ↦ (a j).1)
  have huG : IsPermInvariant uG := fun π i a ↦ hu π i (fun j ↦ (a j).1)
  obtain ⟨σ, hσ⟩ := exists_symmetric_isMixedNashEquilibrium huG
  let ν : ProbabilityMeasure S := stdSimplexToProbabilityMeasure σ
  refine ⟨ν, toMeasure_stdSimplexToProbabilityMeasure_compl_eq_zero σ, fun i y hy ↦ ?_⟩
  have hupd : Function.update (fun _ : ι ↦ ν) i (diracProba y) =
      fun j ↦ stdSimplexToProbabilityMeasure (Function.update (fun _ : ι ↦ σ) i (.single ⟨y,
        hy⟩) j) := by
    funext j
    rcases eq_or_ne j i with rfl | hji <;> simp [ν, *]
  rw [hupd, mixedExtension_stdSimplexToProbabilityMeasure (hmeas i),
    mixedExtension_stdSimplexToProbabilityMeasure (hmeas i)]
  exact isMixedNashEquilibrium_iff_pure.mp hσ i ⟨y, hy⟩

end DiscretizedAndSymmetricEquilibria

section LemmasTwoAndThree

private lemma integral_lscRegularization_le_of_tendsto {α : Type*}
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {g : α → ℝ} {M : ℝ} (hg : LowerSemicontinuous g) (hbdd : ∀ x, |g x| ≤ M)
    {ρn : ℕ → ProbabilityMeasure α} {ρstar : ProbabilityMeasure α}
    (hρ : Tendsto ρn atTop (𝓝 ρstar)) {an : ℕ → ℝ} {L : ℝ}
    (hL : Tendsto an atTop (𝓝 L))
    (hle : ∀ n, ∫ x, g x ∂(ρn n : Measure α) ≤ an n) :
    ∫ x, g x ∂(ρstar : Measure α) ≤ L := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hlsc := lowerSemicontinuous_integral_of_lowerSemicontinuous hg hbdd ρstar c hc
  have hev : ∀ᶠ n in atTop, c < an n :=
    (hρ.eventually hlsc).mp (Eventually.of_forall fun n hn ↦ hn.trans_le (hle n))
  exact ge_of_tendsto hL (hev.mono fun _ hn ↦ hn.le)

/-- **Dasgupta–Maskin Lemma 2** (1986): if discretized equilibrium profiles $\mu_n$ on grids $G_n$
converge weakly coordinatewise to $\mu^*$ with payoffs $U_i(\mu_n) \to L_i$, and if a strategy
$y \in S_i$ approximated by $y_n \in G_{n,i}$ achieves $U_i(y, \mu^*_{-i}) > L_i$, then the
opponent-slice discontinuity set $\{x_{-i} \mid (y, x_{-i}) \in D_i\}$ has strictly positive
$\mu^*_{-i}$-measure. -/
theorem dasguptaMaskin_lemma2 {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.PseudoMetrizableSpace (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {M : ℝ} (hmeas : Measurable (u i))
    (hbdd : ∀ x, |u i x| ≤ M) {D : ι → Set (∀ k, S k)}
    (hcont : ∀ x ∉ D i, ContinuousAt (u i) x) {G : ℕ → ∀ j, Finset (S j)}
    {μn : ℕ → ∀ j, ProbabilityMeasure (S j)} {μstar : ∀ j, ProbabilityMeasure (S j)}
    {L : ι → ℝ} (heq : ∀ n, ∀ z ∈ G n i,
      mixedExtension u i (Function.update (μn n) i (diracProba z)) ≤ mixedExtension u i (μn n))
    (hμ : ∀ j, Tendsto (fun n ↦ μn n j) atTop (𝓝 (μstar j)))
    (hL : Tendsto (fun n ↦ mixedExtension u i (μn n)) atTop (𝓝 (L i)))
    {y : S i} (happrox : ∃ y_n : ℕ → S i, (∀ n, y_n n ∈ G n i) ∧ Tendsto y_n atTop (𝓝 y))
    (hlt : L i < mixedExtension u i (Function.update μstar i (diracProba y))) :
    0 < (opponentMixedMeasure i μstar : Measure (opponentSpace S i))
      {x_neg | combineStrategy i y x_neg ∈ D i} := by
  obtain ⟨y_n, hy_mem, hy_tend⟩ := happrox
  let g : (∀ j, S j) → ℝ := lscRegularization (u i)
  have hg_lsc : LowerSemicontinuous g :=
    lowerSemicontinuous_lscRegularization ⟨-M, fun x ↦ neg_le_of_abs_le (hbdd x)⟩
  have hg_bdd : ∀ x, |g x| ≤ M := abs_lscRegularization_le hbdd
  have hg_le : ∀ x, g x ≤ u i x :=
    lscRegularization_le_self ⟨-M, fun x ↦ neg_le_of_abs_le (hbdd x)⟩
  let νn : ℕ → ProbabilityMeasure (∀ j, S j) :=
    fun n ↦ ProbabilityMeasure.pi (Function.update (μn n) i (diracProba (y_n n)))
  let νstar : ProbabilityMeasure (∀ j, S j) :=
    ProbabilityMeasure.pi (Function.update μstar i (diracProba y))
  have hν_tend : Tendsto νn atTop (𝓝 νstar) := by
    refine ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self]
      exact continuous_diracProba.continuousAt.tendsto.comp hy_tend
    · simp only [Function.update_of_ne hji]
      exact hμ j
  have hint_g : ∀ n, Integrable g (νn n : Measure (∀ j, S j)) := fun n ↦
    Integrable.of_bound hg_lsc.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hg_bdd x)
  have hle_an : ∀ n, ∫ x, g x ∂(νn n : Measure (∀ j, S j)) ≤ mixedExtension u i (μn n) := fun n ↦ by
    have h1 : ∫ x, g x ∂(νn n : Measure (∀ j, S j)) ≤
        mixedExtension u i (Function.update (μn n) i (diracProba (y_n n))) := by
      rw [mixedExtension_apply]
      exact integral_mono (hint_g n) (integrable_of_bound_mixedExtension hmeas hbdd _) hg_le
    exact h1.trans (heq n (y_n n) (hy_mem n))
  have hlim_le : ∫ x, g x ∂(νstar : Measure (∀ j, S j)) ≤ L i :=
    integral_lscRegularization_le_of_tendsto hg_lsc hg_bdd hν_tend hL hle_an
  by_contra hpos
  have hzero : (opponentMixedMeasure i μstar : Measure (opponentSpace S i))
      {x_neg | combineStrategy i y x_neg ∈ D i} = 0 :=
    le_antisymm (not_lt.mp hpos) bot_le
  have hae_notD : ∀ᵐ x_neg ∂(opponentMixedMeasure i μstar : Measure (opponentSpace S i)),
      combineStrategy i y x_neg ∉ D i := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not] using hzero
  have hae : ∀ᵐ x_neg ∂(opponentMixedMeasure i μstar : Measure (opponentSpace S i)),
      g (combineStrategy i y x_neg) = u i (combineStrategy i y x_neg) :=
    hae_notD.mono fun _ hx ↦ lscRegularization_eq_self_of_continuousAt (hcont _ hx)
  have hint_eq : ∫ x, g x ∂(νstar : Measure (∀ j, S j)) =
      mixedExtension u i (Function.update μstar i (diracProba y)) := by
    have h1 := mixedExtension_update_diracProba_eq_integral (u := fun _ ↦ g) (i := i)
      hg_lsc.measurable μstar y
    have h2 := mixedExtension_update_diracProba_eq_integral (u := u) (i := i) hmeas μstar y
    change mixedExtension (fun _ ↦ g) i (Function.update μstar i (diracProba y)) = _ at h1
    rw [mixedExtension_apply] at h1
    rw [h1, integral_congr_ae hae, ← h2]
  linarith

/-- **Finite union-of-injective-graphs criterion for countable opponent slices**: if $D_i$ is
covered by finitely many graphs $x_{\mathrm{tgt}(k)} = f_k(x_i)$ with $\mathrm{tgt}(k) \ne i$ and
$f_k$ injective, then at any opponent product measure $\mu_{-i}$ only countably many strategies
$z \in S_i$ give positive $\mu_{-i}$-measure to the $z$-slice of $D_i$. -/
theorem countable_slice_of_finite_injective_graphs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] [∀ j, MeasurableSingletonClass (S j)]
    {κ : Type*} (K : Finset κ) (i : ι) (D : Set (∀ j, S j)) (tgt : κ → ι)
    (htgt : ∀ k ∈ K, tgt k ≠ i) (f : ∀ k, S i → S (tgt k))
    (hf : ∀ k ∈ K, Function.Injective (f k))
    (hD : D ⊆ ⋃ k ∈ K, {x : ∀ j, S j | x (tgt k) = f k (x i)})
    (μ : ∀ j, ProbabilityMeasure (S j)) :
    {z : S i | 0 < (opponentMixedMeasure i μ : Measure (opponentSpace S i))
      {x_neg | combineStrategy i z x_neg ∈ D}}.Countable := by
  classical
  let ρ : Measure (opponentSpace S i) :=
    (opponentMixedMeasure i μ : Measure (opponentSpace S i))
  have hsingle_countable (k : ↥K) :
      {w : S (tgt k.1) | 0 < ρ {x_neg | x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = w}}.Countable := by
    have hlevel (n : ℕ) :
        {w : S (tgt k.1) | (1 : ℝ≥0∞) / (n + 1) ≤
          ρ {x_neg | x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = w}}.Finite := by
      by_contra hinf
      obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
      have hmeas_w (w : S (tgt k.1)) :
          MeasurableSet {x_neg : opponentSpace S i | x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = w} :=
        (measurableSet_singleton w).preimage
          (measurable_pi_apply (⟨tgt k.1, htgt k.1 k.2⟩ : {j : ι // j ≠ i}))
      have hdisj : (F : Set (S (tgt k.1))).PairwiseDisjoint
          fun w ↦ {x_neg : opponentSpace S i | x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = w} :=
        fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
      have hsum : ∑ w ∈ F, ρ {x_neg | x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = w} ≤ 1 := by
        rw [← measure_biUnion_finset hdisj (fun w _ ↦ hmeas_w w)]
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have hlower : ((n : ℝ≥0∞) + 2) * ((1 : ℝ≥0∞) / (n + 1)) ≤
          ∑ w ∈ F, ρ {x_neg | x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = w} := by
        have hconst : ((n : ℝ≥0∞) + 2) * ((1 : ℝ≥0∞) / (n + 1)) =
            ∑ _w ∈ F, ((1 : ℝ≥0∞) / (n + 1)) := by
          rw [Finset.sum_const, hF_card, nsmul_eq_mul]; push_cast; rfl
        exact hconst.trans_le (Finset.sum_le_sum fun w hw ↦ hF_sub hw)
      have hlt1 : (1 : ℝ≥0∞) < ((n : ℝ≥0∞) + 2) * ((1 : ℝ≥0∞) / (n + 1)) := by
        rw [one_div, mul_comm ((n : ℝ≥0∞) + 2), ← ENNReal.div_eq_inv_mul,
          ENNReal.lt_div_iff_mul_lt (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
        exact ENNReal.add_lt_add_left (ENNReal.natCast_ne_top n) (by norm_num)
      exact not_lt_of_ge (hlower.trans hsum) hlt1
    have hunion : {w : S (tgt k.1) | 0 < ρ {x_neg | x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = w}} =
        ⋃ n : ℕ, {w : S (tgt k.1) | (1 : ℝ≥0∞) / (n + 1) ≤
          ρ {x_neg | x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = w}} := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun hpos ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
      · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
        refine ⟨n, ?_⟩
        calc
          (1 : ℝ≥0∞) / (n + 1) = ((n : ℝ≥0∞) + 1)⁻¹ := one_div _
          _ ≤ (n : ℝ≥0∞)⁻¹ := by gcongr; exact le_self_add
          _ ≤ ρ {x_neg | x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = w} := hn.le
      · exact (by rw [one_div]; exact ENNReal.inv_pos.mpr (by simp) :
          (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (n + 1)).trans_le hn
    rw [hunion]
    exact Set.countable_iUnion fun n ↦ (hlevel n).countable
  have hsub : {z : S i | 0 < ρ {x_neg | combineStrategy i z x_neg ∈ D}} ⊆
      ⋃ k : ↥K, (f k.1) ⁻¹'
        {w : S (tgt k.1) | 0 < ρ {x_neg | x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = w}} := by
    intro z hz
    have hcov : {x_neg | combineStrategy i z x_neg ∈ D} ⊆
        ⋃ k ∈ K.attach, {x_neg : opponentSpace S i |
          x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = f k.1 z} := by
      intro x_neg hx
      rcases Set.mem_iUnion₂.mp (hD hx) with ⟨k, hk, hfx⟩
      refine Set.mem_iUnion₂.mpr ⟨⟨k, hk⟩, Finset.mem_attach K ⟨k, hk⟩, ?_⟩
      simp only [Set.mem_ofPred_eq] at hfx ⊢
      simpa only [combineStrategy_of_ne (htgt k hk), combineStrategy_self] using hfx
    have hsum_pos : 0 < ∑ k ∈ K.attach,
        ρ {x_neg : opponentSpace S i | x_neg ⟨tgt k.1, htgt k.1 k.2⟩ = f k.1 z} :=
      hz.trans_le ((measure_mono hcov).trans (measure_biUnion_finset_le K.attach _))
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists] at hnot
    exact hsum_pos.ne' (Finset.sum_eq_zero fun k _ ↦
      le_antisymm (not_lt.mp (hnot k)) bot_le)
  exact (Set.countable_iUnion fun k : ↥K ↦ (hsingle_countable k).preimage (hf k.1 k.2)).mono hsub

/-- **Dasgupta–Maskin Lemma 3** (1986): under the hypotheses of Lemma 2 with full grid
approximation and the countable-slice condition at $(\mu^*, D_i)$, the set of pure deviations
$z \in S_i$ exceeding $L_i$ is countable. -/
theorem dasguptaMaskin_lemma3 {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.PseudoMetrizableSpace (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {M : ℝ} (hmeas : Measurable (u i))
    (hbdd : ∀ x, |u i x| ≤ M) {D : ι → Set (∀ k, S k)}
    (hcont : ∀ x ∉ D i, ContinuousAt (u i) x) {G : ℕ → ∀ j, Finset (S j)}
    {μn : ℕ → ∀ j, ProbabilityMeasure (S j)} {μstar : ∀ j, ProbabilityMeasure (S j)}
    {L : ι → ℝ} (heq : ∀ n, ∀ z ∈ G n i,
      mixedExtension u i (Function.update (μn n) i (diracProba z)) ≤ mixedExtension u i (μn n))
    (hμ : ∀ j, Tendsto (fun n ↦ μn n j) atTop (𝓝 (μstar j)))
    (hL : Tendsto (fun n ↦ mixedExtension u i (μn n)) atTop (𝓝 (L i)))
    (happrox : ∀ y : S i, ∃ y_n : ℕ → S i, (∀ n, y_n n ∈ G n i) ∧ Tendsto y_n atTop (𝓝 y))
    (hslice : {z : S i | 0 < (opponentMixedMeasure i μstar : Measure (opponentSpace S i))
      {x_neg | combineStrategy i z x_neg ∈ D i}}.Countable) :
    {z : S i | L i < mixedExtension u i (Function.update μstar i (diracProba z))}.Countable :=
  hslice.mono fun z hz ↦
    dasguptaMaskin_lemma2 hmeas hbdd hcont heq hμ hL (happrox z) hz

end LemmasTwoAndThree

section LemmaFourAndExistence

private lemma exists_seq_notMem_tendsto_nhdsWithin {α : Type*}
    [TopologicalSpace α] [LinearOrder α] [OrderTopology α]
    [TopologicalSpace.PseudoMetrizableSpace α]
    (hIoo : ∀ a b : α, a < b → ¬ (Set.Ioo a b).Countable)
    {z : α} {C : Set α} (hC : C.Countable) :
    ((𝓝[<] z).NeBot →
      ∃ y : ℕ → α, (∀ k, y k < z) ∧ (∀ k, y k ∉ C) ∧ Tendsto y atTop (𝓝[<] z)) ∧
    ((𝓝[>] z).NeBot →
      ∃ y : ℕ → α, (∀ k, z < y k) ∧ (∀ k, y k ∉ C) ∧ Tendsto y atTop (𝓝[>] z)) := by
  have : FirstCountableTopology α := inferInstance
  obtain ⟨U, hU⟩ := exists_antitone_basis (𝓝 z)
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨l₀, hl₀⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin : Set.Iio z ∈ 𝓝[<] z)
    have hex (k : ℕ) : ∃ y : α, y < z ∧ y ∉ C ∧ y ∈ U k := by
      obtain ⟨a, ha, haU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hl₀).mp
        (nhdsWithin_le_nhds (hU.mem k))
      have hne : (Set.Ioo a z \ C).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hIoo a z ha (hC.mono hemp)
      obtain ⟨y, hyIoo, hyC⟩ := hne
      exact ⟨y, hyIoo.2, hyC, haU hyIoo⟩
    choose y hy_lt hy_nC hy_U using hex
    refine ⟨y, hy_lt, hy_nC, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hy_lt⟩⟩
    exact hU.toHasBasis.tendsto_right_iff.mpr fun k _ ↦
      eventually_atTop.mpr ⟨k, fun m hm ↦ hU.antitone hm (hy_U m)⟩
  · obtain ⟨u₀, hu₀⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin : Set.Ioi z ∈ 𝓝[>] z)
    have hex (k : ℕ) : ∃ y : α, z < y ∧ y ∉ C ∧ y ∈ U k := by
      obtain ⟨b, hb, hbU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hu₀).mp
        (nhdsWithin_le_nhds (hU.mem k))
      have hne : (Set.Ioo z b \ C).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hIoo z b hb (hC.mono hemp)
      obtain ⟨y, hyIoo, hyC⟩ := hne
      exact ⟨y, hyIoo.1, hyC, hbU hyIoo⟩
    choose y hy_gt hy_nC hy_U using hex
    refine ⟨y, hy_gt, hy_nC, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hy_gt⟩⟩
    exact hU.toHasBasis.tendsto_right_iff.mpr fun k _ ↦
      eventually_atTop.mpr ⟨k, fun m hm ↦ hU.antitone hm (hy_U m)⟩

private lemma liminf_le_liminf_comp_of_bdd {α : Type*} {f : α → ℝ} {M : ℝ}
    (hbdd : ∀ x, |f x| ≤ M) {F : Filter α} {y : ℕ → α} (hy : Tendsto y atTop F) :
    Filter.liminf f F ≤ Filter.liminf (fun k ↦ f (y k)) atTop := by
  have hcob := Filter.isCoboundedUnder_ge_of_le atTop (fun k ↦ (abs_le.mp (hbdd (y k))).2)
  have hlo : Filter.IsBoundedUnder (· ≥ ·) F f :=
    Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall fun x ↦ (abs_le.mp (hbdd x)).1)
  refine le_of_forall_lt_imp_le_of_dense fun _ ha ↦
    Filter.le_liminf_of_le hcob
      ((hy.eventually (Filter.eventually_lt_of_lt_liminf ha hlo)).mono fun _ h ↦ h.le)

private lemma liminf_bdd_bounds {α : Type*} {f : α → ℝ} {M : ℝ}
    (hbdd : ∀ x, |f x| ≤ M) {F : Filter α} [F.NeBot] :
    -M ≤ Filter.liminf f F ∧ Filter.liminf f F ≤ M := by
  have hcob := Filter.isCoboundedUnder_ge_of_le F (fun x ↦ (abs_le.mp (hbdd x)).2)
  have hlo : Filter.IsBoundedUnder (· ≥ ·) F f :=
    Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall fun x ↦ (abs_le.mp (hbdd x)).1)
  refine ⟨Filter.le_liminf_of_le hcob (Eventually.of_forall fun x ↦ (abs_le.mp (hbdd x)).1),
    Filter.liminf_le_of_le hlo fun _ hb ↦ ?_⟩
  obtain ⟨x, hx⟩ := hb.exists
  exact hx.trans (abs_le.mp (hbdd x)).2

private lemma ofReal_liminf_add_le_liminf_ofReal {f : ℕ → ℝ} {M : ℝ}
    (hbdd : ∀ k, |f k| ≤ M) :
    ENNReal.ofReal (Filter.liminf f atTop + M) ≤
      Filter.liminf (fun k ↦ ENNReal.ofReal (f k + M)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  obtain ⟨t, _, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ r = ENNReal.ofReal t :=
    ⟨r.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (hr.trans_le le_top).ne).symm⟩
  have ht_lt : t < Filter.liminf f atTop + M := by
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hge) hr
  have hlo : Filter.IsBoundedUnder (· ≥ ·) atTop f :=
    Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k ↦ (abs_le.mp (hbdd k)).1)
  exact Filter.le_liminf_of_le (by isBoundedDefault)
    ((Filter.eventually_lt_of_lt_liminf (sub_lt_iff_lt_add.mpr ht_lt) hlo).mono fun _ hk ↦
      ENNReal.ofReal_le_ofReal (by linarith))

private lemma seq_liminf_integral_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, SecondCountableTopology (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {M : ℝ} (hmeas : Measurable (u i)) (hbdd : ∀ x, |u i x| ≤ M)
    {μstar : ∀ j, ProbabilityMeasure (S j)} {L_i : ℝ}
    {y : ℕ → S i} (hle : ∀ k, mixedExtension u i (Function.update μstar i (diracProba (y k))) ≤
      L_i) :
    let φ : opponentSpace S i → ℝ :=
      fun x_neg ↦ Filter.liminf (fun k ↦ u i (combineStrategy i (y k) x_neg)) atTop
    Integrable φ (opponentMixedMeasure i μstar : Measure (opponentSpace S i)) ∧
      ∫ x_neg, φ x_neg ∂(opponentMixedMeasure i μstar : Measure (opponentSpace S i)) ≤ L_i := by
  intro φ
  let ρ : Measure (opponentSpace S i) :=
    (opponentMixedMeasure i μstar : Measure (opponentSpace S i))
  have hρ_univ : ρ.real Set.univ = 1 := by
    change ((opponentMixedMeasure i μstar : Measure (opponentSpace S i)) Set.univ).toReal = 1
    rw [measure_univ, ENNReal.toReal_one]
  have hmeas_k (k : ℕ) : Measurable (fun x_neg ↦ u i (combineStrategy i (y k) x_neg)) :=
    hmeas.comp (continuous_combineStrategy_right i (y k)).measurable
  have hbdd_φ (x_neg : opponentSpace S i) : |φ x_neg| ≤ M :=
    abs_le.mpr (liminf_bdd_bounds (fun k ↦ hbdd (combineStrategy i (y k) x_neg)))
  have hint_φ : Integrable φ ρ := Integrable.of_bound
    (Measurable.liminf hmeas_k).aestronglyMeasurable M
    (Eventually.of_forall fun x_neg ↦ by simpa only [Real.norm_eq_abs] using hbdd_φ x_neg)
  refine ⟨hint_φ, ?_⟩
  have hnonneg_φ : 0 ≤ᵐ[ρ] (fun x_neg ↦ φ x_neg + M) := Eventually.of_forall fun x_neg ↦
    show (0 : ℝ) ≤ φ x_neg + M by linarith [(abs_le.mp (hbdd_φ x_neg)).1]
  have hfatou := MeasureTheory.lintegral_liminf_le (μ := ρ) (u := atTop)
    (f := fun k x_neg ↦ ENNReal.ofReal (u i (combineStrategy i (y k) x_neg) + M))
    (fun k ↦ ((hmeas_k k).add_const M).ennreal_ofReal)
  have hle_k (k : ℕ) :
      ∫⁻ x_neg, ENNReal.ofReal (u i (combineStrategy i (y k) x_neg) + M) ∂ρ ≤
        ENNReal.ofReal (L_i + M) := by
    have hint_k0 : Integrable (fun x_neg ↦ u i (combineStrategy i (y k) x_neg)) ρ :=
      Integrable.of_bound (hmeas_k k).aestronglyMeasurable M (Eventually.of_forall fun x_neg ↦ by
        simpa only [Real.norm_eq_abs] using hbdd (combineStrategy i (y k) x_neg))
    have hint_k : Integrable (fun x_neg ↦ u i (combineStrategy i (y k) x_neg) + M) ρ :=
      hint_k0.add (integrable_const M)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_k
      (Eventually.of_forall fun x_neg ↦ show (0 : ℝ) ≤ u i (combineStrategy i (y k) x_neg) + M by
        linarith [(abs_le.mp (hbdd (combineStrategy i (y k) x_neg))).1])]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add hint_k0 (integrable_const M), integral_const, smul_eq_mul, hρ_univ, one_mul,
      ← mixedExtension_update_diracProba_eq_integral hmeas μstar (y k)]
    linarith [hle k]
  have hint_φM : Integrable (fun x_neg ↦ φ x_neg + M) ρ := hint_φ.add (integrable_const M)
  have hmain : ENNReal.ofReal (∫ x_neg, (φ x_neg + M) ∂ρ) ≤ ENNReal.ofReal (L_i + M) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_φM hnonneg_φ]
    exact (lintegral_mono fun x_neg ↦ ofReal_liminf_add_le_liminf_ofReal
      (fun k ↦ hbdd (combineStrategy i (y k) x_neg))).trans
      (hfatou.trans (Filter.liminf_le_of_le (by isBoundedDefault) fun _ hb ↦
        let ⟨k, hk⟩ := hb.exists; hk.trans (hle_k k)))
  have hL_nonneg : 0 ≤ L_i + M := by
    have h0 :=
      (abs_le.mp (abs_mixedExtension_le hbdd (Function.update μstar i (diracProba (y 0))))).1
    linarith [hle 0]
  have hreal := (ENNReal.ofReal_le_ofReal_iff hL_nonneg).mp hmain
  rw [integral_add hint_φ (integrable_const M), integral_const, smul_eq_mul, hρ_univ,
    one_mul] at hreal
  linarith

private lemma measurable_combineStrategy_uncurry {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, MeasurableSpace (S j)] (i : ι) :
    Measurable (fun p : S i × opponentSpace S i ↦ combineStrategy i p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hji
  · rw [show (fun p : S j × opponentSpace S j ↦ combineStrategy j p.1 p.2 j) = Prod.fst from
      funext fun p ↦ combineStrategy_self j p.1 p.2]
    exact measurable_fst
  · rw [show (fun p : S i × opponentSpace S i ↦ combineStrategy i p.1 p.2 j) =
        (fun x_neg : opponentSpace S i ↦ x_neg ⟨j, hji⟩) ∘ Prod.snd from
      funext fun p ↦ combineStrategy_of_ne hji p.1 p.2]
    exact (measurable_pi_apply (⟨j, hji⟩ : {k : ι // k ≠ i})).comp measurable_snd

private lemma integrable_combineStrategy_payoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {i : ι} {M : ℝ}
    (hmeas : Measurable (u i)) (hbdd : ∀ x, |u i x| ≤ M)
    (μ : ∀ j, ProbabilityMeasure (S j)) (z : S i) :
    Integrable (fun x_neg ↦ u i (combineStrategy i z x_neg))
      (opponentMixedMeasure i μ : Measure (opponentSpace S i)) :=
  Integrable.of_bound
    (hmeas.comp ((measurable_combineStrategy_uncurry i).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable M
    (Eventually.of_forall fun x_neg ↦ by
      simpa only [Real.norm_eq_abs] using hbdd (combineStrategy i z x_neg))

private lemma integrable_mixedExtension_update_diracProba {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {i : ι} {M : ℝ}
    (hmeas : Measurable (u i)) (hbdd : ∀ x, |u i x| ≤ M)
    (μ : ∀ j, ProbabilityMeasure (S j)) (ν : ProbabilityMeasure (S i)) :
    Integrable (fun z : S i ↦ mixedExtension u i (Function.update μ i (diracProba z)))
      (ν : Measure (S i)) := by
  have hsm : StronglyMeasurable
      (fun z : S i ↦ mixedExtension u i (Function.update μ i (diracProba z))) := by
    simp_rw [mixedExtension_update_diracProba_eq_integral hmeas μ]
    exact MeasureTheory.StronglyMeasurable.integral_prod_right'
      (hmeas.stronglyMeasurable.comp_measurable (measurable_combineStrategy_uncurry i))
  exact Integrable.of_bound hsm.aestronglyMeasurable M
    (Eventually.of_forall fun _ ↦ by
      simpa only [Real.norm_eq_abs] using abs_mixedExtension_le hbdd _)

private lemma integral_lt_integral_of_pos_measure_singleton {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {ρ : Measure α} [IsFiniteMeasure ρ] {f g : α → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ) (hle : ∀ x, f x ≤ g x)
    {x₀ : α} (hlt : f x₀ < g x₀) (hpos : 0 < ρ {x₀}) :
    ∫ x, f x ∂ρ < ∫ x, g x ∂ρ := by
  have hset_le : ∫ _ in {x₀}, (g x₀ - f x₀) ∂ρ ≤ ∫ x in {x₀}, (g x - f x) ∂ρ :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ρ _)) (hg.sub hf).integrableOn
      (measurableSet_singleton x₀) fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]
  have hset_all : ∫ x in {x₀}, (g x - f x) ∂ρ ≤ ∫ x, (g x - f x) ∂ρ :=
    setIntegral_le_integral (hg.sub hf) (Eventually.of_forall fun x ↦ sub_nonneg.mpr (hle x))
  have hconst_pos : 0 < ∫ _ in {x₀}, (g x₀ - f x₀) ∂ρ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]
    exact mul_pos (ENNReal.toReal_pos hpos.ne' (measure_ne_top ρ _)) (sub_pos.mpr hlt)
  have hsub_pos : 0 < ∫ x, g x ∂ρ - ∫ x, f x ∂ρ := by
    rw [← integral_sub hg hf]; exact hconst_pos.trans_le (hset_le.trans hset_all)
  linarith

private lemma upperSemicontinuous_integral_ge_of_tendsto {α : Type*}
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {g : α → ℝ} {M : ℝ} (hg : UpperSemicontinuous g) (hbdd : ∀ x, |g x| ≤ M)
    {ρn : ℕ → ProbabilityMeasure α} {ρstar : ProbabilityMeasure α}
    (hρ : Tendsto ρn atTop (𝓝 ρstar)) {an : ℕ → ℝ} {L : ℝ}
    (hL : Tendsto an atTop (𝓝 L)) (hge : ∀ n, an n ≤ ∫ x, g x ∂(ρn n : Measure α)) :
    L ≤ ∫ x, g x ∂(ρstar : Measure α) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hev : ∀ᶠ n in atTop, an n < c :=
    (hρ.eventually (upperSemicontinuous_integral_of_upperSemicontinuous hg hbdd ρstar c hc)).mp
      (Eventually.of_forall fun n hn ↦ (hge n).trans_lt hn)
  exact le_of_tendsto hL (hev.mono fun _ hn ↦ hn.le)

private lemma exists_approx_grid_of_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [Nonempty α] :
    ∃ G : ℕ → Finset α, (∀ n, (G n).Nonempty) ∧
      ∀ y : α, ∃ y_n : ℕ → α, (∀ n, y_n n ∈ G n) ∧ Tendsto y_n atTop (𝓝 y) := by
  let _ : PseudoMetricSpace α := TopologicalSpace.pseudoMetrizableSpacePseudoMetric α
  have hcov (n : ℕ) : ∃ G : Finset α, G.Nonempty ∧
      ∀ y : α, ∃ x ∈ G, dist x y < 1 / ((n : ℝ) + 1) := by
    obtain ⟨G, hG⟩ := isCompact_univ.elim_finite_subcover
      (fun x : α ↦ Metric.ball x (1 / ((n : ℝ) + 1))) (fun _ ↦ Metric.isOpen_ball)
      fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self Nat.one_div_pos_of_nat⟩
    obtain ⟨y₀⟩ := ‹Nonempty α›
    obtain ⟨x₀, hx₀G, _⟩ := Set.mem_iUnion₂.mp (hG (Set.mem_univ y₀))
    refine ⟨G, ⟨x₀, hx₀G⟩, fun y ↦ ?_⟩
    obtain ⟨x, hxG, hyx⟩ := Set.mem_iUnion₂.mp (hG (Set.mem_univ y))
    exact ⟨x, hxG, by simpa only [Metric.mem_ball, dist_comm] using hyx⟩
  choose G hG_ne hG_cov using hcov
  refine ⟨G, hG_ne, fun y ↦ ?_⟩
  choose y_n hy_mem hy_dist using fun n ↦ hG_cov n y
  exact ⟨y_n, hy_mem, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (hy_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

private lemma exists_integrable_wlsc_majorant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, TopologicalSpace (S j)] [∀ j, LinearOrder (S j)]
    [∀ j, OrderTopology (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.PseudoMetrizableSpace (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    (hIoo : ∀ j (a b : S j), a < b → ¬ (Set.Ioo a b).Countable)
    {u : ι → (∀ j, S j) → ℝ} {i : ι} {M : ℝ} (hmeas : Measurable (u i))
    (hbdd : ∀ x, |u i x| ≤ M) (μstar : ∀ j, ProbabilityMeasure (S j)) (L_i : ℝ)
    {C : Set (S i)} (hC : C.Countable)
    (hC_le : ∀ w ∉ C, mixedExtension u i (Function.update μstar i (diracProba w)) ≤ L_i)
    {z : S i} {lam : ℝ} (hlam_mem : lam ∈ Set.Icc 0 1)
    (hL_neBot : lam ≠ 0 → (𝓝[<] z).NeBot) (hR_neBot : lam ≠ 1 → (𝓝[>] z).NeBot)
    (hle_all : ∀ x_neg : opponentSpace S i, u i (combineStrategy i z x_neg) ≤
      lam * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[<] z) +
      (1 - lam) * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[>] z)) :
    ∃ g : opponentSpace S i → ℝ,
      Integrable g (opponentMixedMeasure i μstar : Measure (opponentSpace S i)) ∧
      (∫ x_neg, g x_neg ∂(opponentMixedMeasure i μstar : Measure (opponentSpace S i)) ≤ L_i) ∧
      (∀ x_neg, u i (combineStrategy i z x_neg) ≤ g x_neg) ∧
      (∀ x₀,
        u i (combineStrategy i z x₀) <
          lam * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x₀)) (𝓝[<] z) +
          (1 - lam) * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x₀)) (𝓝[>] z) →
        u i (combineStrategy i z x₀) < g x₀) := by
  let ρ : Measure (opponentSpace S i) :=
    (opponentMixedMeasure i μstar : Measure (opponentSpace S i))
  have hseq := exists_seq_notMem_tendsto_nhdsWithin (hIoo i) (z := z) hC
  by_cases hlam0 : lam = 0
  · obtain ⟨y_R, _, hyR_nC, hyR_tend⟩ := hseq.2 (hR_neBot (by simp [hlam0]))
    have hR := seq_liminf_integral_le hmeas hbdd (μstar := μstar) (L_i := L_i)
      fun k ↦ hC_le (y_R k) (hyR_nC k)
    refine ⟨fun x_neg ↦ Filter.liminf (fun k ↦ u i (combineStrategy i (y_R k) x_neg)) atTop,
      hR.1, hR.2, fun x_neg ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
    · have h0 := hle_all x_neg; simp only [hlam0, zero_mul, sub_zero, one_mul, zero_add] at h0
      exact h0.trans (liminf_le_liminf_comp_of_bdd
        (fun w ↦ hbdd (combineStrategy i w x_neg)) hyR_tend)
    · simp only [hlam0, zero_mul, sub_zero, one_mul, zero_add] at hx₀
      exact hx₀.trans_le (liminf_le_liminf_comp_of_bdd
        (fun w ↦ hbdd (combineStrategy i w x₀)) hyR_tend)
  · by_cases hlam1 : lam = 1
    · obtain ⟨y_L, _, hyL_nC, hyL_tend⟩ := hseq.1 (hL_neBot hlam0)
      have hL := seq_liminf_integral_le hmeas hbdd (μstar := μstar) (L_i := L_i)
        fun k ↦ hC_le (y_L k) (hyL_nC k)
      refine ⟨fun x_neg ↦ Filter.liminf (fun k ↦ u i (combineStrategy i (y_L k) x_neg)) atTop,
        hL.1, hL.2, fun x_neg ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
      · have h1 := hle_all x_neg; simp only [hlam1, one_mul, sub_self, zero_mul, add_zero] at h1
        exact h1.trans (liminf_le_liminf_comp_of_bdd
          (fun w ↦ hbdd (combineStrategy i w x_neg)) hyL_tend)
      · simp only [hlam1, one_mul, sub_self, zero_mul, add_zero] at hx₀
        exact hx₀.trans_le (liminf_le_liminf_comp_of_bdd
          (fun w ↦ hbdd (combineStrategy i w x₀)) hyL_tend)
    · obtain ⟨y_L, _, hyL_nC, hyL_tend⟩ := hseq.1 (hL_neBot hlam0)
      obtain ⟨y_R, _, hyR_nC, hyR_tend⟩ := hseq.2 (hR_neBot hlam1)
      have hL := seq_liminf_integral_le hmeas hbdd (μstar := μstar) (L_i := L_i)
        fun k ↦ hC_le (y_L k) (hyL_nC k)
      have hR := seq_liminf_integral_le hmeas hbdd (μstar := μstar) (L_i := L_i)
        fun k ↦ hC_le (y_R k) (hyR_nC k)
      let φ_L : opponentSpace S i → ℝ :=
        fun x_neg ↦ Filter.liminf (fun k ↦ u i (combineStrategy i (y_L k) x_neg)) atTop
      let φ_R : opponentSpace S i → ℝ :=
        fun x_neg ↦ Filter.liminf (fun k ↦ u i (combineStrategy i (y_R k) x_neg)) atTop
      let g : opponentSpace S i → ℝ := fun x_neg ↦ lam * φ_L x_neg + (1 - lam) * φ_R x_neg
      have hmono (x_neg : opponentSpace S i) :
          lam * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[<] z) +
            (1 - lam) * Filter.liminf (fun y : S i ↦ u i (combineStrategy i y x_neg)) (𝓝[>] z) ≤
            g x_neg := add_le_add
        (mul_le_mul_of_nonneg_left (liminf_le_liminf_comp_of_bdd
          (fun w ↦ hbdd (combineStrategy i w x_neg)) hyL_tend) hlam_mem.1)
        (mul_le_mul_of_nonneg_left (liminf_le_liminf_comp_of_bdd
          (fun w ↦ hbdd (combineStrategy i w x_neg)) hyR_tend) (sub_nonneg.mpr hlam_mem.2))
      have hint_le : ∫ x_neg, g x_neg ∂ρ ≤ L_i := by
        rw [integral_add (hL.1.const_mul _) (hR.1.const_mul _), integral_const_mul,
          integral_const_mul]
        have h1 := add_le_add (mul_le_mul_of_nonneg_left hL.2 hlam_mem.1)
          (mul_le_mul_of_nonneg_left hR.2 (sub_nonneg.mpr hlam_mem.2))
        linarith
      exact ⟨g, (hL.1.const_mul _).add (hR.1.const_mul _), hint_le,
        fun x_neg ↦ (hle_all x_neg).trans (hmono x_neg), fun x₀ hx₀ ↦ hx₀.trans_le (hmono x₀)⟩

/-- **Dasgupta–Maskin Lemma 4** (1986): under the hypotheses of Lemma 3 together with weak lower
semicontinuity of $u$, upper semicontinuity of $\sum_i u_i$, and uncountable open intervals in each
strategy space, (1) no pure deviation $z \in S_i$ yields more than $L_i$ against $\mu^*_{-i}$, and
(2) every player's limit payoff satisfies $U_i(\mu^*) = L_i$ (so $\mu^*$ is a mixed-strategy Nash
equilibrium of $u$). -/
theorem dasguptaMaskin_lemma4 {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, LinearOrder (S j)] [∀ j, OrderTopology (S j)]
    [∀ j, CompactSpace (S j)] [∀ j, TopologicalSpace.PseudoMetrizableSpace (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    (hIoo : ∀ j (a b : S j), a < b → ¬ (Set.Ioo a b).Countable)
    {u : ι → (∀ j, S j) → ℝ} {M : ℝ} (hmeas : ∀ i, Measurable (u i))
    (hbdd : ∀ i x, |u i x| ≤ M) {D : ι → Set (∀ j, S j)}
    (hcont : ∀ i, ∀ x ∉ D i, ContinuousAt (u i) x)
    (hwlsc : IsWeaklyLowerSemicontinuous u)
    (husc : UpperSemicontinuous fun x ↦ ∑ i, u i x)
    {G : ℕ → ∀ j, Finset (S j)}
    (happrox : ∀ i (y : S i), ∃ y_n : ℕ → S i, (∀ n, y_n n ∈ G n i) ∧ Tendsto y_n atTop (𝓝 y))
    {μn : ℕ → ∀ j, ProbabilityMeasure (S j)}
    (heq : ∀ n i, ∀ z ∈ G n i,
      mixedExtension u i (Function.update (μn n) i (diracProba z)) ≤ mixedExtension u i (μn n))
    {μstar : ∀ j, ProbabilityMeasure (S j)}
    (hμ : ∀ j, Tendsto (fun n ↦ μn n j) atTop (𝓝 (μstar j)))
    {L : ι → ℝ} (hL : ∀ i, Tendsto (fun n ↦ mixedExtension u i (μn n)) atTop (𝓝 (L i)))
    (hslice : ∀ i, {z : S i | 0 < (opponentMixedMeasure i μstar : Measure (opponentSpace S i))
      {x_neg | combineStrategy i z x_neg ∈ D i}}.Countable) :
    (∀ i (z : S i), mixedExtension u i (Function.update μstar i (diracProba z)) ≤ L i) ∧
      (∀ i, mixedExtension u i μstar = L i) := by
  have hpart1 (i : ι) (z : S i) :
      mixedExtension u i (Function.update μstar i (diracProba z)) ≤ L i := by
    let C : Set (S i) :=
      {w : S i | L i < mixedExtension u i (Function.update μstar i (diracProba w))}
    have hC : C.Countable := dasguptaMaskin_lemma3 (hmeas i) (hbdd i) (hcont i)
      (fun n ↦ heq n i) hμ (hL i) (happrox i) (hslice i)
    have hw := hwlsc.at i z
    obtain ⟨g, hg_int, hg_le, hle_all, _⟩ := exists_integrable_wlsc_majorant hIoo (hmeas i)
      (hbdd i) μstar (L i) hC (fun _ hwC ↦ not_lt.mp hwC) hw.lam_mem_Icc
      hw.neBot_nhdsLT hw.neBot_nhdsGT hw.le_liminf
    rw [mixedExtension_update_diracProba_eq_integral (hmeas i) μstar z]
    exact (integral_mono (integrable_combineStrategy_payoff (hmeas i) (hbdd i) μstar z)
      hg_int hle_all).trans hg_le
  refine ⟨hpart1, fun i ↦ ?_⟩
  have hle_i (j : ι) : mixedExtension u j μstar ≤ L j := by
    have heq_int : mixedExtension u j μstar =
        ∫ z, mixedExtension u j (Function.update μstar j (diracProba z))
          ∂(μstar j : Measure (S j)) := by
      conv_lhs => rw [← Function.update_eq_self j μstar]
      exact mixedExtension_update_eq_integral (hmeas j) μstar (μstar j)
        (integrable_of_bound_mixedExtension (hmeas j) (hbdd j) _)
    rw [heq_int]
    exact (integral_mono (integrable_mixedExtension_update_diracProba (hmeas j) (hbdd j) μstar
      (μstar j)) (integrable_const (L j)) (hpart1 j)).trans_eq (by simp [integral_const])
  let v : (∀ j, S j) → ℝ := fun x ↦ ∑ j, u j x
  have hv_bdd (x : ∀ j, S j) : |v x| ≤ (Fintype.card ι : ℝ) * max M 0 := by
    calc
      |∑ j, u j x| ≤ ∑ j, |u j x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, max M 0 := Finset.sum_le_sum fun j _ ↦ (hbdd j x).trans (le_max_left M 0)
      _ = (Fintype.card ι : ℝ) * max M 0 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpi_tend : Tendsto (fun n ↦ ProbabilityMeasure.pi (μn n)) atTop
      (𝓝 (ProbabilityMeasure.pi μstar)) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hμ)
  have hsum_eq (μ : ∀ j, ProbabilityMeasure (S j)) :
      ∑ j, mixedExtension u j μ = ∫ x, v x ∂(ProbabilityMeasure.pi μ : Measure (∀ j, S j)) := by
    simp only [mixedExtension_apply]
    exact (integral_finsetSum Finset.univ fun j _ ↦
      integrable_of_bound_mixedExtension (hmeas j) (hbdd j) μ).symm
  have hsum_ge : ∑ j, L j ≤ ∑ j, mixedExtension u j μstar := by
    rw [hsum_eq μstar]
    exact upperSemicontinuous_integral_ge_of_tendsto husc hv_bdd hpi_tend
      (tendsto_finsetSum Finset.univ fun j _ ↦ hL j) fun n ↦ (hsum_eq (μn n)).le
  by_contra hne
  exact not_lt_of_ge hsum_ge (Finset.sum_lt_sum (fun j _ ↦ hle_i j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle_i i) hne⟩)

/-- **Dasgupta–Maskin existence theorem** (1986, Theorem 5): let $\iota$ be a finite player set and
let $S_j$ be nonempty compact metrizable linear-order strategy spaces with uncountable open
intervals. If $u$ is bounded, Borel measurable, continuous outside discontinuity sets $D_i$
satisfying the countable-slice condition at every mixed profile, weakly lower semicontinuous, and
has an upper semicontinuous payoff sum $\sum_i u_i$, then `mixedExtension u` admits a
mixed-strategy Nash equilibrium. -/
theorem exists_isNashEquilibrium_mixedExtension_of_dasguptaMaskin {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type*} [∀ j, TopologicalSpace (S j)] [∀ j, LinearOrder (S j)]
    [∀ j, OrderTopology (S j)] [∀ j, CompactSpace (S j)]
    [∀ j, TopologicalSpace.PseudoMetrizableSpace (S j)]
    [∀ j, Nonempty (S j)] [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    (hIoo : ∀ j (a b : S j), a < b → ¬ (Set.Ioo a b).Countable)
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ i, Measurable (u i))
    (hbdd : ∃ M : ℝ, ∀ i x, |u i x| ≤ M) {D : ι → Set (∀ j, S j)}
    (hcont : ∀ i, ∀ x ∉ D i, ContinuousAt (u i) x)
    (hslice : ∀ (μ : ∀ j, ProbabilityMeasure (S j)) (i : ι),
      {z : S i | 0 < (opponentMixedMeasure i μ : Measure (opponentSpace S i))
        {x_neg | combineStrategy i z x_neg ∈ D i}}.Countable)
    (hwlsc : IsWeaklyLowerSemicontinuous u)
    (husc : UpperSemicontinuous fun x ↦ ∑ i, u i x) :
    ∃ μstar : ∀ i, ProbabilityMeasure (S i), IsNashEquilibrium (mixedExtension u) μstar := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ i x, |u i x| ≤ M := fun i x ↦ (hM₀ i x).trans (le_max_left _ _)
  choose G₀ hG₀_ne hG₀_approx using fun j ↦ exists_approx_grid_of_compact (α := S j)
  let G : ℕ → ∀ j, Finset (S j) := fun n j ↦ G₀ j n
  choose μn _ hμn_eq using fun n ↦
    exists_discretized_isNashEquilibrium hmeas (G n) (fun j ↦ hG₀_ne j n)
  let C_prod : Set ((∀ j, ProbabilityMeasure (S j)) × (ι → ℝ)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-M) M)
  have hC_comp : IsCompact C_prod :=
    isCompact_univ.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨⟨μstar, L⟩, _, φ, hφ_mono, hlim⟩ := hC_comp.tendsto_subseq fun n ↦
    (⟨trivial, fun i _ ↦ abs_le.mp (abs_mixedExtension_le (hM i) _)⟩ :
      (μn n, fun i ↦ mixedExtension u i (μn n)) ∈ C_prod)
  have happrox_sub (i : ι) (y : S i) :
      ∃ y_k : ℕ → S i, (∀ k, y_k k ∈ G (φ k) i) ∧ Tendsto y_k atTop (𝓝 y) := by
    obtain ⟨y_n, hy_mem, hy_tend⟩ := hG₀_approx i y
    exact ⟨fun k ↦ y_n (φ k), fun k ↦ hy_mem (φ k), hy_tend.comp hφ_mono.tendsto_atTop⟩
  obtain ⟨hle, heq⟩ := dasguptaMaskin_lemma4 hIoo hmeas hM hcont hwlsc husc happrox_sub
    (fun k i z hz ↦ hμn_eq (φ k) i z hz)
    (fun j ↦ ((continuous_apply j).comp continuous_fst).continuousAt.tendsto.comp hlim)
    (fun i ↦ ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hlim)
    (fun i ↦ hslice μstar i)
  exact ⟨μstar, (isNashEquilibrium_mixedExtension_iff_forall_pure hmeas hM).mpr fun i z ↦
    (hle i z).trans_eq (heq i).symm⟩

/-- **Dasgupta–Maskin existence theorem under finite injective discontinuity graphs**:
specialization of `exists_isNashEquilibrium_mixedExtension_of_dasguptaMaskin` when each $D_i$ is
contained in a finite union of injective graphs $x_{\mathrm{tgt}(k)} = f_k(x_i)$. -/
theorem exists_isNashEquilibrium_mixedExtension_of_finite_injective_graphs
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, LinearOrder (S j)] [∀ j, OrderTopology (S j)]
    [∀ j, CompactSpace (S j)] [∀ j, TopologicalSpace.PseudoMetrizableSpace (S j)]
    [∀ j, Nonempty (S j)] [∀ j, MeasurableSpace (S j)] [∀ j, BorelSpace (S j)]
    (hIoo : ∀ j (a b : S j), a < b → ¬ (Set.Ioo a b).Countable)
    {u : ι → (∀ j, S j) → ℝ} (hmeas : ∀ i, Measurable (u i))
    (hbdd : ∃ M : ℝ, ∀ i x, |u i x| ≤ M) {D : ι → Set (∀ j, S j)}
    (hcont : ∀ i, ∀ x ∉ D i, ContinuousAt (u i) x)
    {κ : ι → Type*} (K : ∀ i, Finset (κ i)) (tgt : ∀ i, κ i → ι)
    (htgt : ∀ i, ∀ k ∈ K i, tgt i k ≠ i)
    (f : ∀ i (k : κ i), S i → S (tgt i k))
    (hf : ∀ i, ∀ k ∈ K i, Function.Injective (f i k))
    (hD : ∀ i, D i ⊆ ⋃ k ∈ K i, {x : ∀ j, S j | x (tgt i k) = f i k (x i)})
    (hwlsc : IsWeaklyLowerSemicontinuous u)
    (husc : UpperSemicontinuous fun x ↦ ∑ i, u i x) :
    ∃ μstar : ∀ i, ProbabilityMeasure (S i), IsNashEquilibrium (mixedExtension u) μstar :=
  exists_isNashEquilibrium_mixedExtension_of_dasguptaMaskin hIoo hmeas hbdd hcont
    (fun μ i ↦ countable_slice_of_finite_injective_graphs (K i) i (D i) (tgt i) (htgt i)
      (f i) (hf i) (hD i) μ)
    hwlsc husc

/-- **Dasgupta–Maskin symmetric atomless equilibrium theorem** (1986, Theorem 6*): in a
permutation-invariant game on a common compact metrizable linear-order space $S$ with uncountable
open intervals, if $u$ satisfies strict weak lower semicontinuity on diagonal discontinuity points
$D_i$ together with the remaining hypotheses of Theorem 5, then there exists a symmetric
mixed-strategy Nash equilibrium `(fun _ ↦ νstar)` placing zero probability mass on every $z$
whose diagonal profile $(z, \dots, z)$ lies in some $D_i$. -/
theorem exists_symmetric_atomless_isNashEquilibrium_mixedExtension_of_dasguptaMaskin
    {ι : Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι] {S : Type*}
    [TopologicalSpace S] [LinearOrder S] [OrderTopology S] [CompactSpace S]
    [TopologicalSpace.PseudoMetrizableSpace S] [Nonempty S]
    [MeasurableSpace S] [BorelSpace S]
    (hIoo : ∀ a b : S, a < b → ¬ (Set.Ioo a b).Countable)
    {u : ι → (ι → S) → ℝ} (hmeas : ∀ i, Measurable (u i))
    (hbdd : ∃ M : ℝ, ∀ i x, |u i x| ≤ M) (hu : IsPermInvariant u)
    {D : ι → Set (ι → S)} (hcont : ∀ i, ∀ x ∉ D i, ContinuousAt (u i) x)
    (hslice : ∀ (μ : ι → ProbabilityMeasure S) (i : ι),
      {z : S | 0 < (opponentMixedMeasure i μ : Measure (opponentSpace (fun _ : ι ↦ S) i))
        {x_neg | combineStrategy i z x_neg ∈ D i}}.Countable)
    (hswlsc : IsStrictlyWeaklyLowerSemicontinuousOnDiag u D)
    (husc : UpperSemicontinuous fun x ↦ ∑ i, u i x) :
    ∃ νstar : ProbabilityMeasure S,
      IsNashEquilibrium (mixedExtension u) (fun _ ↦ νstar) ∧
      ∀ i z, (fun _ : ι ↦ z) ∈ D i → (νstar : Measure S) {z} = 0 := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ i x, |u i x| ≤ M := fun i x ↦ (hM₀ i x).trans (le_max_left _ _)
  obtain ⟨G, hG_ne, hG_approx⟩ := exists_approx_grid_of_compact (α := S)
  choose νn _ hνn_eq using fun n ↦
    exists_symmetric_discretized_isNashEquilibrium hmeas hu (G n) (hG_ne n)
  let C_prod : Set (ProbabilityMeasure S × (ι → ℝ)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-M) M)
  have hC_comp : IsCompact C_prod :=
    isCompact_univ.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨⟨νstar, L⟩, _, φ, hφ_mono, hlim⟩ := hC_comp.tendsto_subseq fun n ↦
    (⟨trivial, fun i _ ↦ abs_le.mp (abs_mixedExtension_le (hM i) _)⟩ :
      (νn n, fun i ↦ mixedExtension u i (fun _ ↦ νn n)) ∈ C_prod)
  have hν_tend : Tendsto (fun k ↦ νn (φ k)) atTop (𝓝 νstar) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hL_tend (i : ι) :
      Tendsto (fun k ↦ mixedExtension u i (fun _ ↦ νn (φ k))) atTop (𝓝 (L i)) :=
    ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hlim
  have happrox_sub (_ : ι) (y : S) :
      ∃ y_k : ℕ → S, (∀ k, y_k k ∈ G (φ k)) ∧ Tendsto y_k atTop (𝓝 y) := by
    obtain ⟨y_n, hy_mem, hy_tend⟩ := hG_approx y
    exact ⟨fun k ↦ y_n (φ k), fun k ↦ hy_mem (φ k), hy_tend.comp hφ_mono.tendsto_atTop⟩
  obtain ⟨hle, heq⟩ := dasguptaMaskin_lemma4 (fun _ ↦ hIoo) hmeas hM hcont
    hswlsc.isWeaklyLowerSemicontinuous husc happrox_sub
    (fun k i z hz ↦ hνn_eq (φ k) i z hz) (fun _ ↦ hν_tend) hL_tend
    (fun i ↦ hslice (fun _ ↦ νstar) i)
  refine ⟨νstar, (isNashEquilibrium_mixedExtension_iff_forall_pure hmeas hM).mpr fun i z ↦
    (hle i z).trans_eq (heq i).symm, fun i z hzD ↦ ?_⟩
  by_contra hpos_ne
  have hpos_ν : 0 < (νstar : Measure S) {z} := pos_iff_ne_zero.mpr hpos_ne
  let ρ : Measure (opponentSpace (fun _ : ι ↦ S) i) :=
    (opponentMixedMeasure i (fun _ ↦ νstar) : Measure (opponentSpace (fun _ : ι ↦ S) i))
  let C_i : Set S :=
    {w : S | L i < mixedExtension u i (Function.update (fun _ ↦ νstar) i (diracProba w))}
  have hC_i : C_i.Countable := dasguptaMaskin_lemma3 (hmeas i) (hM i) (hcont i)
    (G := fun k _ ↦ G (φ k)) (μn := fun k _ ↦ νn (φ k)) (fun k ↦ hνn_eq (φ k) i)
    (fun _ ↦ hν_tend) (hL_tend i) (happrox_sub i) (hslice (fun _ ↦ νstar) i)
  let x_diag : opponentSpace (fun _ : ι ↦ S) i := fun _ ↦ z
  have hdiag_comb : combineStrategy i z x_diag = fun _ ↦ z := funext fun j ↦ by
    dsimp only [x_diag]
    rcases eq_or_ne j i with rfl | hji <;> simp [combineStrategy_self, combineStrategy_of_ne, *]
  have hdiag_upd (y : S) : combineStrategy i y x_diag = Function.update (fun _ : ι ↦ z) i y :=
    funext fun j ↦ by
      dsimp only [x_diag]
      rcases eq_or_ne j i with rfl | hji <;>
        simp [combineStrategy_self, combineStrategy_of_ne, *]
  have hpos_diag : 0 < ρ {x_diag} := by
    have hset : ({x_diag} : Set (opponentSpace (fun _ : ι ↦ S) i)) =
        Set.univ.pi (fun _ : {j : ι // j ≠ i} ↦ {z}) := by
      ext x_neg; simp only [Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff, x_diag]
    have hρ_eq : ρ = Measure.pi (fun _ : {j : ι // j ≠ i} ↦ (νstar : Measure S)) := by
      simp only [ρ, opponentMixedMeasure_def, ProbabilityMeasure.toMeasure_pi]
    rw [hρ_eq, hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ]
    exact ENNReal.pow_pos hpos_ν _
  obtain ⟨g, hg_int, hg_le, hle_all, hlt_of_strict⟩ := exists_integrable_wlsc_majorant
    (fun _ ↦ hIoo) (hmeas i) (hM i) (fun _ ↦ νstar) (L i) hC_i (fun _ hw ↦ not_lt.mp hw)
    (hswlsc.lam_mem_Icc i z) (hswlsc.neBot_nhdsLT) (hswlsc.neBot_nhdsGT) (hswlsc.le_liminf i z)
  have hstrict_diag : u i (combineStrategy i z x_diag) < g x_diag := by
    refine hlt_of_strict x_diag ?_
    have hlt_x := hswlsc.lt_liminf_diag hzD
    rw [hdiag_comb]; simp_rw [hdiag_upd]; exact hlt_x
  have hstrict_z : mixedExtension u i (Function.update (fun _ ↦ νstar) i (diracProba z)) < L i := by
    rw [mixedExtension_update_diracProba_eq_integral (hmeas i) (fun _ ↦ νstar) z]
    exact (integral_lt_integral_of_pos_measure_singleton
      (integrable_combineStrategy_payoff (hmeas i) (hM i) (fun _ ↦ νstar) z)
      hg_int hle_all hstrict_diag hpos_diag).trans_le hg_le
  have hself_int : L i =
      ∫ w, mixedExtension u i (Function.update (fun _ ↦ νstar) i (diracProba w))
        ∂(νstar : Measure S) := by
    rw [← heq i]; conv_lhs => rw [← Function.update_eq_self i (fun _ ↦ νstar)]
    exact mixedExtension_update_eq_integral (hmeas i) (fun _ ↦ νstar) νstar
      (integrable_of_bound_mixedExtension (hmeas i) (hM i) _)
  have hlt_L := integral_lt_integral_of_pos_measure_singleton
    (integrable_mixedExtension_update_diracProba (hmeas i) (hM i) (fun _ ↦ νstar) νstar)
    (integrable_const (L i)) (hle i) hstrict_z hpos_ν
  rw [← hself_int, integral_const, smul_eq_mul] at hlt_L
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hlt_L
  exact lt_irrefl _ hlt_L

end LemmaFourAndExistence

section PrivateNonVacuityWitness

private noncomputable def bertrandPayoff (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  let _ := Classical.propDecidable
  if (x i : ℝ) < (x (1 - i) : ℝ) then (x i : ℝ)
  else if (x i : ℝ) = (x (1 - i) : ℝ) then (x i : ℝ) / 2
  else 0

private lemma measurable_bertrandPayoff (i : Fin 2) : Measurable (bertrandPayoff i) := by
  classical
  have h0 : Measurable (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (x i : ℝ)) :=
    (continuous_subtype_val.comp (continuous_apply i)).measurable
  have h1 : Measurable (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (x (1 - i) : ℝ)) :=
    (continuous_subtype_val.comp (continuous_apply (1 - i))).measurable
  exact Measurable.ite (measurableSet_lt h0 h1) h0
    (Measurable.ite (measurableSet_eq_fun h0 h1) (h0.div_const 2) measurable_const)

private lemma abs_bertrandPayoff_le (i : Fin 2) (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    |bertrandPayoff i x| ≤ 1 := by
  classical
  dsimp only [bertrandPayoff]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [(x i).2.1, (x i).2.2]

private lemma isPermInvariant_bertrandPayoff : IsPermInvariant bertrandPayoff := by
  classical
  intro π i x
  have hswap (j : Fin 2) : π (1 - j) = 1 - π j := by
    have hne : π (1 - j) ≠ π j := fun h ↦ by
      have hinj := π.injective h; fin_cases j <;> simp at hinj
    have h0 : π j = 0 ∨ π j = 1 := by omega
    have h1 : π (1 - j) = 0 ∨ π (1 - j) = 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all
  simp only [bertrandPayoff, permuteProfile_apply, hswap i]

private lemma sum_bertrandPayoff_eq_min (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin 2, bertrandPayoff i x = min (x 0 : ℝ) (x 1 : ℝ) := by
  classical
  rw [Fin.sum_univ_two]
  dsimp only [bertrandPayoff]
  have h10 : (1 - 0 : Fin 2) = 1 := by decide
  have h11 : (1 - 1 : Fin 2) = 0 := by decide
  rw [h10, h11]
  rcases lt_trichotomy (x 0 : ℝ) (x 1 : ℝ) with hlt | heq | hgt
  · simp [hlt, hlt.ne.symm, not_lt.mpr hlt.le, min_eq_left hlt.le]
  · simp [heq]
  · simp [hgt, hgt.ne.symm, not_lt.mpr hgt.le, min_eq_right hgt.le]

private lemma continuousAt_bertrandPayoff (i : Fin 2)
    {x : Fin 2 → Set.Icc (0 : ℝ) 1}
    (hx : x ∉ {x : Fin 2 → Set.Icc (0 : ℝ) 1 | x 0 = x 1 ∧ 0 < (x 0 : ℝ)}) :
    ContinuousAt (bertrandPayoff i) x := by
  classical
  have hci : Continuous (fun y : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (y i : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply i)
  by_cases heq : x 0 = x 1
  · have hx0 : (x 0 : ℝ) = 0 := le_antisymm (not_lt.mp fun h ↦ hx ⟨heq, h⟩) (x 0).2.1
    have hxi0 : (x i : ℝ) = 0 := by
      fin_cases i <;> [exact hx0; exact (congrArg Subtype.val heq).symm.trans hx0]
    have hval0 : bertrandPayoff i x = 0 := by
      simp only [bertrandPayoff, hxi0]; split_ifs <;> norm_num
    rw [ContinuousAt, hval0, Metric.tendsto_nhds]
    intro ε hε
    have hball := hci.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (x i : ℝ) hε)
    rw [hxi0] at hball
    refine hball.mono fun y hy ↦ ?_
    simp only [Real.dist_eq, sub_zero] at hy ⊢
    have hy0 : 0 ≤ bertrandPayoff i y := by
      dsimp only [bertrandPayoff]; split_ifs <;> linarith [(y i).2.1]
    have hy_le : bertrandPayoff i y ≤ (y i : ℝ) := by
      dsimp only [bertrandPayoff]; split_ifs <;> linarith [(y i).2.1]
    rw [abs_of_nonneg hy0]
    exact hy_le.trans_lt (lt_of_le_of_lt (le_abs_self _) hy)
  · have hne : (x i : ℝ) ≠ (x (1 - i) : ℝ) := fun h ↦ heq <| by
      ext; fin_cases i <;> [exact h; exact h.symm]
    have hcj : Continuous (fun y : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (y (1 - i) : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply (1 - i))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine hci.continuousAt.congr ?_
      filter_upwards [(isOpen_lt hci hcj).mem_nhds hlt] with y hy
      simp only [bertrandPayoff, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt hcj hci).mem_nhds hgt] with y hy
      simp only [bertrandPayoff]; split_ifs <;> linarith

private lemma nhdsGT_neBot_of_Icc_lt_one {z : Set.Icc (0 : ℝ) 1} (hz : (z : ℝ) < 1) :
    (𝓝[>] z).NeBot := by
  refine Filter.neBot_iff.mpr fun hbot ↦ ?_
  have hem : (∅ : Set (Set.Icc (0 : ℝ) 1)) ∈ 𝓝[>] z := by rw [hbot]; trivial
  obtain ⟨u, hu, hu_sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset'
    (show z < ⟨1, zero_le_one, le_rfl⟩ from hz)).mp hem
  let mid : Set.Icc (0 : ℝ) 1 :=
    ⟨((z : ℝ) + (u : ℝ)) / 2, by linarith [z.2.1, u.2.1], by linarith [z.2.2, u.2.2]⟩
  have hmem : mid ∈ Set.Ioo z u :=
    ⟨show (z : ℝ) < mid.1 by dsimp [mid]; linarith [show (z : ℝ) < u from hu],
      show mid.1 < (u : ℝ) by dsimp [mid]; linarith [show (z : ℝ) < u from hu]⟩
  exact hu_sub hmem

private lemma nhdsLT_neBot_of_Icc_pos {z : Set.Icc (0 : ℝ) 1} (hz : 0 < (z : ℝ)) :
    (𝓝[<] z).NeBot := by
  refine Filter.neBot_iff.mpr fun hbot ↦ ?_
  have hem : (∅ : Set (Set.Icc (0 : ℝ) 1)) ∈ 𝓝[<] z := by rw [hbot]; trivial
  obtain ⟨u, hu, hu_sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset'
    (show (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) < z from hz)).mp hem
  let mid : Set.Icc (0 : ℝ) 1 :=
    ⟨((u : ℝ) + (z : ℝ)) / 2, by linarith [u.2.1, z.2.1], by linarith [u.2.2, z.2.2]⟩
  have hmem : mid ∈ Set.Ioo u z :=
    ⟨show (u : ℝ) < mid.1 by dsimp [mid]; linarith [show (u : ℝ) < z from hu],
      show mid.1 < (z : ℝ) by dsimp [mid]; linarith [show (u : ℝ) < z from hu]⟩
  exact hu_sub hmem

private lemma bertrandPayoff_strict_wlsc :
    IsStrictlyWeaklyLowerSemicontinuousOnDiag bertrandPayoff
      (fun _ : Fin 2 ↦ {x : Fin 2 → Set.Icc (0 : ℝ) 1 | x 0 = x 1 ∧ 0 < (x 0 : ℝ)}) := by
  classical
  intro i z
  have h1i : 1 - i ≠ i := by fin_cases i <;> decide
  by_cases hz0 : (z : ℝ) = 0
  · have hR : (𝓝[>] z).NeBot := nhdsGT_neBot_of_Icc_lt_one (by rw [hz0]; norm_num)
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun h ↦ (h rfl).elim, fun _ ↦ hR,
      fun x_neg ↦ ?_, fun hzD ↦ ?_⟩
    · have hval : bertrandPayoff i (combineStrategy i z x_neg) = 0 := by
        simp only [bertrandPayoff, combineStrategy_self, hz0]; split_ifs <;> norm_num
      have hnonneg (y : Set.Icc (0 : ℝ) 1) :
          0 ≤ bertrandPayoff i (combineStrategy i y x_neg) := by
        dsimp only [bertrandPayoff]; simp only [combineStrategy_self]
        split_ifs <;> linarith [y.2.1]
      have hcob := Filter.isCoboundedUnder_ge_of_le (𝓝[>] z)
        (fun y ↦ (abs_le.mp (abs_bertrandPayoff_le i (combineStrategy i y x_neg))).2)
      rw [hval, zero_mul, sub_zero, one_mul, zero_add]
      exact Filter.le_liminf_of_le hcob (Eventually.of_forall hnonneg)
    · exfalso; have hpos : 0 < (z : ℝ) := hzD.2; linarith
  · have hL : (𝓝[<] z).NeBot := nhdsLT_neBot_of_Icc_pos (lt_of_le_of_ne z.2.1 (Ne.symm hz0))
    have hlim_eq_z (x_neg : opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) i)
        (hx_eq : x_neg ⟨1 - i, h1i⟩ = z) :
        Filter.liminf (fun y : Set.Icc (0 : ℝ) 1 ↦ bertrandPayoff i (combineStrategy i y x_neg))
          (𝓝[<] z) = (z : ℝ) := by
      have htend : Tendsto (fun y : Set.Icc (0 : ℝ) 1 ↦ (y : ℝ)) (𝓝[<] z) (𝓝 (z : ℝ)) :=
        continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine (htend.congr' ?_).liminf_eq
      filter_upwards [self_mem_nhdsWithin] with (y : Set.Icc (0 : ℝ) 1) hy
      simp only [bertrandPayoff, combineStrategy_self, combineStrategy_of_ne h1i, hx_eq]
      exact (ite_eq_left_iff.mpr fun hn ↦ absurd (hy : (y : ℝ) < (z : ℝ)) hn).symm
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ ↦ hL, fun h1 ↦ (h1 rfl).elim,
      fun x_neg ↦ ?_, fun hzD ↦ ?_⟩
    · by_cases hx_eq : x_neg ⟨1 - i, h1i⟩ = z
      · rw [hlim_eq_z x_neg hx_eq, sub_self, one_mul, zero_mul, add_zero]
        have htie : bertrandPayoff i (combineStrategy i z x_neg) = (z : ℝ) / 2 := by
          simp [bertrandPayoff, combineStrategy_self, combineStrategy_of_ne h1i, hx_eq]
        rw [htie]; linarith [z.2.1]
      · have hnotD : combineStrategy i z x_neg ∉
            {x : Fin 2 → Set.Icc (0 : ℝ) 1 | x 0 = x 1 ∧ 0 < (x 0 : ℝ)} := fun hmem ↦ hx_eq <| by
          have h01 : combineStrategy i z x_neg (1 - i) = combineStrategy i z x_neg i := by
            fin_cases i <;> [exact hmem.1.symm; exact hmem.1]
          simpa only [combineStrategy_of_ne h1i, combineStrategy_self] using h01
        have hcont_y : ContinuousAt
            (fun y : Set.Icc (0 : ℝ) 1 ↦ bertrandPayoff i (combineStrategy i y x_neg)) z :=
          (continuousAt_bertrandPayoff i hnotD).tendsto.comp
            (continuous_combineStrategy_left i x_neg).continuousAt.tendsto
        rw [(hcont_y.tendsto.mono_left nhdsWithin_le_nhds).liminf_eq, sub_self, one_mul, zero_mul,
          add_zero]
    · let x_diag : opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) i := fun _ ↦ z
      have hupd_eq : (fun y : Set.Icc (0 : ℝ) 1 ↦
          bertrandPayoff i (Function.update (fun _ : Fin 2 ↦ z) i y)) =
          fun y ↦ bertrandPayoff i (combineStrategy i y x_diag) := funext fun y ↦ congrArg _ <|
        funext fun j ↦ by
          dsimp only [x_diag]
          rcases eq_or_ne j i with rfl | hji <;>
            simp [combineStrategy_self, combineStrategy_of_ne, *]
      rw [hupd_eq, hlim_eq_z x_diag rfl, sub_self, one_mul, zero_mul, add_zero]
      have hdiag_val : bertrandPayoff i (fun _ ↦ z) = (z : ℝ) / 2 := by
        simp [bertrandPayoff]
      have hz_pos : 0 < (z : ℝ) := hzD.2
      rw [hdiag_val]; linarith

private lemma not_countable_Ioo_Icc (a b : Set.Icc (0 : ℝ) 1) (hab : a < b) :
    ¬ (Set.Ioo a b).Countable := by
  intro hc
  have hsub : Set.Ioo (a : ℝ) (b : ℝ) ⊆ Subtype.val '' Set.Ioo a b := fun r ⟨har, hrb⟩ ↦
    ⟨⟨r, a.2.1.trans har.le, hrb.le.trans b.2.2⟩, ⟨har, hrb⟩, rfl⟩
  have hreal := (hc.image Subtype.val).mono hsub
  rw [Cardinal.Real.Ioo_countable_iff] at hreal
  exact not_le_of_gt (show (a : ℝ) < (b : ℝ) from hab) hreal

private lemma bertrandPayoff_slice (μ : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (i : Fin 2) :
    {z : Set.Icc (0 : ℝ) 1 | 0 < (opponentMixedMeasure i μ :
      Measure (opponentSpace (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) i))
      {x_neg | combineStrategy i z x_neg ∈
        {x : Fin 2 → Set.Icc (0 : ℝ) 1 | x 0 = x 1 ∧ 0 < (x 0 : ℝ)}}}.Countable := by
  refine countable_slice_of_finite_injective_graphs ({()} : Finset Unit) i _
    (fun _ ↦ 1 - i) (fun _ _ ↦ by fin_cases i <;> decide) (fun _ ↦ id)
    (fun _ _ ↦ Function.injective_id) (fun x hx ↦ ?_) μ
  refine Set.mem_iUnion₂.mpr ⟨(), Finset.mem_singleton_self (), ?_⟩
  fin_cases i <;> [exact hx.1.symm; exact hx.1]

private lemma upperSemicontinuous_sum_bertrandPayoff :
    UpperSemicontinuous fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ ∑ i : Fin 2, bertrandPayoff i x := by
  rw [show (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ ∑ i : Fin 2, bertrandPayoff i x) =
      fun x ↦ min (x 0 : ℝ) (x 1 : ℝ) from funext sum_bertrandPayoff_eq_min]
  exact ((continuous_subtype_val.comp (continuous_apply 0)).min
    (continuous_subtype_val.comp (continuous_apply 1))).upperSemicontinuous

example :
    ∃ μstar : Fin 2 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      IsNashEquilibrium (mixedExtension bertrandPayoff) μstar :=
  exists_isNashEquilibrium_mixedExtension_of_dasguptaMaskin
    (fun _ ↦ not_countable_Ioo_Icc) measurable_bertrandPayoff ⟨1, abs_bertrandPayoff_le⟩
    (fun i _ hx ↦ continuousAt_bertrandPayoff i hx) bertrandPayoff_slice
    bertrandPayoff_strict_wlsc.isWeaklyLowerSemicontinuous upperSemicontinuous_sum_bertrandPayoff

example :
    ∃ νstar : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      IsNashEquilibrium (mixedExtension bertrandPayoff) (fun _ ↦ νstar) ∧
      ∀ (_i : Fin 2) (z : Set.Icc (0 : ℝ) 1),
        (fun _ ↦ z) ∈ {x : Fin 2 → Set.Icc (0 : ℝ) 1 | x 0 = x 1 ∧ 0 < (x 0 : ℝ)} →
        (νstar : Measure (Set.Icc (0 : ℝ) 1)) {z} = 0 :=
  exists_symmetric_atomless_isNashEquilibrium_mixedExtension_of_dasguptaMaskin
    not_countable_Ioo_Icc measurable_bertrandPayoff ⟨1, abs_bertrandPayoff_le⟩
    isPermInvariant_bertrandPayoff (fun i _ hx ↦ continuousAt_bertrandPayoff i hx)
    bertrandPayoff_slice bertrandPayoff_strict_wlsc upperSemicontinuous_sum_bertrandPayoff

end PrivateNonVacuityWitness

end GameTheory

end PaperLib
