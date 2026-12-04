/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Algebra.Order.Chebyshev
import PaperLib.Meta.Megatheorem
import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.LaaksoVicsekRealization
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.CayleyHeisenberg
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.Defs
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.GreenBounds
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.Lattice
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.SierpinskiCarpet

/-!
# Analytic Stability and Sub-Gaussian Heat Kernel Pillars on Weighted Graphs

Canonical `megatheorem` pillars, `@[megatheorem_corollary]` consequences, and unmarked cutoff
Sobolev, base, and sharpness results (under standard Lean axioms) for discrete-time sub-Gaussian
heat kernel estimates `SatisfiesHK` and `SatisfiesHKAlphaBeta` on standard weighted graphs:

* **Discrete cutoff Sobolev inequality `HasCutoffSobolev` (standard Lean axioms)**:
  scale-invariant discrete cutoff Sobolev inequality $\mathrm{CS}(\beta)$ on metric annuli
  `metricAnnulus`, finite-sum characterization `hasCutoffSobolev_iff_finset`, comparable-weight
  invariance `hasCutoffSobolev_of_hasComparableWeights`, unconditional $\mathrm{CS}(2)$ via the
  $1$-Lipschitz distance cutoff `hasCutoffSobolev_two_of_isStandardWeightedGraph`, and exponent
  monotonicity `hasPoincareInequality_of_le` for $\mathrm{PI}(\beta)$.
* **Barlow–Bass and Andres–Barlow characterization of `HK(β)`**
  (`barlowBass_satisfiesHK_iff_doubling_poincare_cutoffSobolev`, Barlow & Bass 2004, Theorem 1.5;
  Barlow, Bass & Kumagai 2006, Theorem 2.16; Andres & Barlow 2015, Theorem 1.2): for every standard
  weighted graph `(V, μ)` and every `β ≥ 2`, `SatisfiesHK μ β` holds if and only if
  `HasVolumeDoubling μ`, `HasPoincareInequality μ β`, and `HasCutoffSobolev μ β` hold.
  Combined with the standard-axiom infrastructure above and in `GreenBounds`, `Lattice`,
  `CayleyHeisenberg`, and `LaaksoVicsekRealization`, this yields `@[megatheorem_corollary]` proofs
  of:
  - Barlow–Bass comparable-weight stability `barlowBass_satisfiesHK_of_hasComparableWeights`,
    `barlowBass_satisfiesHK_iff_of_hasComparableWeights`, and
    `barlowBass_satisfiesHKAlphaBeta_of_hasComparableWeights`;
  - Delmotte's Gaussian characterization `delmotte_satisfiesHK_two_of_doubling_poincare`
    (Delmotte 1999, Theorem 1.7);
  - Hebisch–Saloff-Coste's Gaussian theorem `hebischSaloffCoste_cayleyWeight_satisfiesHKAlphaBeta`
    on lazy Cayley graphs of polynomial volume growth;
  - `HK(d, 2)` on $(\mathbb{Z}^d, \mu_{\mathrm{lat}, d})$ and comparable symmetric weights for
    $d \ge 1$;
  - `HK(4, 2)` and transience on the discrete Heisenberg group
    $(\mathrm{HeisenbergGroup}(\mathbb{Z}), \mu_{\mathbb{H}})$;
  - Barlow's realization theorem `barlow_realization_satisfiesHKAlphaBeta` (Barlow 2004,
    Theorem 2): every exponent pair $(\alpha, \beta)$ with $1 \le \alpha$ and
    $2 \le \beta \le \alpha + 1$ is realized by a standard weighted graph on $\mathbb{N}$ via the
    Laakso–Vicsek construction, yielding prescribed transient $\mathrm{HK}(\alpha, \beta)$ graphs
    whenever $2 \le \beta < \alpha$.
* **Barlow–Bass sub-Gaussian carpet theorem** (`barlowBass_carpet_satisfiesHKAlphaBeta`, Barlow &
  Bass 1999, Theorems 1.1 and 1.5): for every dimension $d \ge 2$, the $d$-dimensional graphical
  Sierpiński carpet admits a walk dimension $\beta_{\mathrm{SC}}(d) > 2$ realizing
  $\mathrm{HK}(\log(3^d - 1)/\log 3, \beta_{\mathrm{SC}}(d))$ uniformly across all initial ternary
  scales $k_0 \in \mathbb{N}$, with transience when $d \ge 3$ and recurrence when $d = 2$.
* **Base and sharpness theorems (standard Lean axioms)**: strict carpet volume-dimension bounds at
  $d = 2$ and $d \ge 3$, necessity of $\alpha \ge 1$ and $\beta \ge 2$ for
  `SatisfiesHKAlphaBeta`, failure of `HasCutoffSobolev (latticeWeight 1) β` for every $\beta > 2$
  despite `HasVolumeDoubling` and `HasPoincareInequality (latticeWeight 1) β`, and a concrete
  self-loop-perturbed lattice satisfying `IsStandardWeightedGraph`, comparability to
  `latticeWeight d`, volume doubling, $\mathrm{PI}(2)$, and $V(d)$.

## Main definitions

* `PaperLib.ProbabilityTheory.WeightedGraphWalk.metricAnnulus`
* `PaperLib.ProbabilityTheory.WeightedGraphWalk.HasCutoffSobolev`

## Main results

* **Cutoff Sobolev API (standard Lean axioms; in
  `PaperLib.ProbabilityTheory.WeightedGraphWalk`)**:
  `hasCutoffSobolev_iff_finset`,
  `hasCutoffSobolev_of_hasComparableWeights`,
  `hasCutoffSobolev_iff_of_hasComparableWeights`,
  `hasCutoffSobolev_two_of_connected_hasControlledWeights`,
  `hasCutoffSobolev_two_of_isStandardWeightedGraph`,
  `hasPoincareInequality_of_le`.
* **Canonical `megatheorem` pillars** (in `PaperLib.ProbabilityTheory.WeightedGraphWalk`):
  `barlowBass_satisfiesHK_iff_doubling_poincare_cutoffSobolev`,
  `barlowBass_carpet_satisfiesHKAlphaBeta`.
* **Derived `@[megatheorem_corollary]` results**
  (in `PaperLib.ProbabilityTheory.WeightedGraphWalk`):
  `barlowBass_satisfiesHK_of_hasComparableWeights`,
  `barlowBass_satisfiesHK_iff_of_hasComparableWeights`,
  `barlowBass_satisfiesHKAlphaBeta_of_hasComparableWeights`,
  `delmotte_satisfiesHK_two_of_doubling_poincare`,
  `hebischSaloffCoste_cayleyWeight_satisfiesHKAlphaBeta`,
  `latticeWeight_satisfiesHKAlphaBeta`,
  `satisfiesHKAlphaBeta_of_hasComparableWeights_latticeWeight`,
  `heisenbergWeight_satisfiesHKAlphaBeta`,
  `isTransient_heisenbergWeight`,
  `exists_beta_carpetWeightAt_satisfiesHKAlphaBeta_transient`,
  `exists_beta_carpetWeight_satisfiesHKAlphaBeta_transient`,
  `not_isTransient_carpetWeightAt_two`,
  `not_isTransient_carpetWeight_two`,
  `barlow_realization_satisfiesHKAlphaBeta`,
  `barlow_exists_transient_satisfiesHKAlphaBeta`.
* **Base and sharpness theorems (standard Lean axioms; in
  `PaperLib.ProbabilityTheory.WeightedGraphWalk`)**:
  `carpetHausdorffDim_lt_two_at_two`,
  `two_lt_carpetHausdorffDim`,
  `one_le_alpha_of_isStandardWeightedGraph_of_hasVolumeGrowth`,
  `not_satisfiesHKAlphaBeta_of_alpha_lt_one`,
  `not_satisfiesHKAlphaBeta_of_beta_lt_two`,
  `hasPoincareInequality_latticeWeight_of_two_le`,
  `not_hasCutoffSobolev_latticeWeight_one_of_two_lt`,
  `latticeSelfLoopPerturbed_satisfies_delmotte_and_comparable`.

## References

* S. Andres and M. T. Barlow, *Energy inequalities for cutoff functions and some applications*,
  J. Reine Angew. Math. **699** (2015), 183–215, Definition 1.1 and Theorem 1.2,
  `doi:10.1515/crelle-2013-0009`.
* M. T. Barlow, *Which values of the volume growth and escape time exponent are possible for a
  graph?*, Rev. Mat. Iberoam. **20** (2004), no. 1, 1–31, Theorem 2, `doi:10.4171/RMI/378`.
* M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, London Math. Soc. Lecture Note Ser.
  **438**, Cambridge Univ. Press, Cambridge, 2017, `doi:10.1017/9781107415690`.
* M. T. Barlow and R. F. Bass, *Random walks on graphical Sierpinski carpets*, in *Random Walks
  and Discrete Potential Theory* (Cortona, 1997), eds. M. Picardello and W. Woess, Symposia
  Mathematica **XXXIX**, Cambridge Univ. Press, Cambridge, 1999, pp. 26–55, Theorems 1.1 and 1.5,
  ISBN 978-0-521-77312-6 (see also M. T. Barlow and R. F. Bass, *Brownian motion and harmonic
  analysis on Sierpinski carpets*, Canad. J. Math. **51** (1999), no. 4, 673–744,
  `doi:10.4153/CJM-1999-031-4`).
* M. T. Barlow and R. F. Bass, *Stability of parabolic Harnack inequalities*, Trans. Amer. Math.
  Soc. **356** (2004), no. 4, 1501–1533, Theorems 1.5 and 3.1,
  `doi:10.1090/S0002-9947-03-03414-7` (see also M. T. Barlow, R. F. Bass, and T. Kumagai,
  *Stability of parabolic Harnack inequalities on metric measure spaces*, J. Math. Soc. Japan
  **58** (2006), no. 2, 485–519, Theorem 2.16, `doi:10.2969/jmsj/1149166785`).
* T. Delmotte, *Parabolic Harnack inequality and estimates of Markov chains on graphs*, Rev. Mat.
  Iberoam. **15** (1999), no. 1, 181–232, Theorem 1.7, `doi:10.4171/RMI/254`.
* W. Hebisch and L. Saloff-Coste, *Gaussian estimates for Markov chains and random walks on
  groups*, Ann. Probab. **21** (1993), no. 2, 673–709, Theorem 5.1,
  `doi:10.1214/aop/1176989263`.

## Tags

weighted graph, random walk, heat kernel, sub-Gaussian estimate, parabolic Harnack inequality,
cutoff Sobolev inequality, Sierpiński carpet, Cayley graph, Heisenberg group
-/

public section

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: Discrete Cutoff Sobolev Inequality and `HK(β)` Characterization -/

section CutoffSobolevAPI

variable {V : Type*}

/-- Closed discrete metric annulus
$A_\mu(x_0, R, r) = \{z \in V : R - 1 \le d_\mu(x_0, z) \le R + r + 1\}$ enclosing both endpoints
of every edge crossing the shell $B_\mu(x_0, R + r) \setminus B_\mu(x_0, R)$. -/
def metricAnnulus (μ : V → V → ℝ) (x₀ : V) (R r : ℝ) : Set V :=
  {z : V | R - 1 ≤ (graphDist μ x₀ z : ℝ) ∧ (graphDist μ x₀ z : ℝ) ≤ R + r + 1}

lemma metricAnnulus_def (μ : V → V → ℝ) (x₀ : V) (R r : ℝ) :
    metricAnnulus μ x₀ R r =
      {z : V | R - 1 ≤ (graphDist μ x₀ z : ℝ) ∧ (graphDist μ x₀ z : ℝ) ≤ R + r + 1} := by rfl

@[grind =]
lemma mem_metricAnnulus_iff (μ : V → V → ℝ) (x₀ : V) (R r : ℝ) (z : V) :
    z ∈ metricAnnulus μ x₀ R r ↔
      R - 1 ≤ (graphDist μ x₀ z : ℝ) ∧ (graphDist μ x₀ z : ℝ) ≤ R + r + 1 := Iff.rfl

/-- Every discrete metric annulus `metricAnnulus μ x₀ R r` is contained in the closed ball
`closedBall μ x₀ (R + r + 1)`. -/
theorem metricAnnulus_subset_closedBall (μ : V → V → ℝ) (x₀ : V) (R r : ℝ) :
    metricAnnulus μ x₀ R r ⊆ closedBall μ x₀ (R + r + 1) :=
  fun _ hz ↦ (mem_closedBall_iff _ _ _ _).mpr hz.2

/-- On a connected weighted graph with controlled weights, every discrete metric annulus
`metricAnnulus μ x₀ R r` is finite. -/
theorem finite_metricAnnulus {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (hconn : (graphAdj μ).Connected)
    (x₀ : V) (R r : ℝ) : (metricAnnulus μ x₀ R r).Finite :=
  (finite_closedBall hμ hcw hconn x₀ (R + r + 1)).subset
    (metricAnnulus_subset_closedBall μ x₀ R r)

/-- Comparable edge weights induce identical discrete metric annuli. -/
theorem HasComparableWeights.metricAnnulus_eq {μ ν : V → V → ℝ}
    (h : HasComparableWeights μ ν) (x₀ : V) (R r : ℝ) :
    metricAnnulus μ x₀ R r = metricAnnulus ν x₀ R r := by
  ext z
  simp [mem_metricAnnulus_iff, h.graphDist_eq]

private lemma tsum_indicator_metricAnnulus_eq_sum_finset {μ : V → V → ℝ} (g : V → ℝ)
    {x₀ : V} {R r : ℝ} (hfin : (metricAnnulus μ x₀ R r).Finite) :
    ∑' x : V, Set.indicator (metricAnnulus μ x₀ R r) g x = ∑ x ∈ hfin.toFinset, g x := by
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · exact Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (hfin.mem_toFinset.mp hx) _
  · exact fun x hx ↦ Set.indicator_of_notMem (by rwa [← hfin.mem_toFinset]) _

/-- Scale-invariant discrete cutoff Sobolev inequality $\mathrm{CS}(\beta)$ (Barlow–Bass 2004,
Definition 1.2; Andres–Barlow 2015, Definition 1.1) on discrete metric annuli
`metricAnnulus μ x₀ R r`. -/
@[expose] def HasCutoffSobolev (μ : V → V → ℝ) (β : ℝ) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (x₀ : V) (R r : ℝ), 0 < R → 0 < r →
      ∃ φ : V → ℝ,
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∀ x ∈ closedBall μ x₀ R, φ x = 1) ∧
        (∀ x, x ∉ closedBall μ x₀ (R + r) → φ x = 0) ∧
        ∀ f : V → ℝ,
          ∑' x : V, Set.indicator (metricAnnulus μ x₀ R r)
            (fun x ↦ ∑' y : V, Set.indicator (metricAnnulus μ x₀ R r)
              (fun y ↦ f x ^ 2 * (φ x - φ y) ^ 2 * μ x y) y) x ≤
          C₁ * ∑' x : V, Set.indicator (metricAnnulus μ x₀ R r)
            (fun x ↦ ∑' y : V, Set.indicator (metricAnnulus μ x₀ R r)
              (fun y ↦ (f x - f y) ^ 2 * μ x y) y) x +
          (C₂ / r ^ β) * ∑' x : V, Set.indicator (metricAnnulus μ x₀ R r)
            (fun x ↦ f x ^ 2 * vertexWeight μ x) x

lemma hasCutoffSobolev_def (μ : V → V → ℝ) (β : ℝ) :
    HasCutoffSobolev μ β =
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        ∀ (x₀ : V) (R r : ℝ), 0 < R → 0 < r →
          ∃ φ : V → ℝ,
            (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
            (∀ x ∈ closedBall μ x₀ R, φ x = 1) ∧
            (∀ x, x ∉ closedBall μ x₀ (R + r) → φ x = 0) ∧
            ∀ f : V → ℝ,
              ∑' x : V, Set.indicator (metricAnnulus μ x₀ R r)
                (fun x ↦ ∑' y : V, Set.indicator (metricAnnulus μ x₀ R r)
                  (fun y ↦ f x ^ 2 * (φ x - φ y) ^ 2 * μ x y) y) x ≤
              C₁ * ∑' x : V, Set.indicator (metricAnnulus μ x₀ R r)
                (fun x ↦ ∑' y : V, Set.indicator (metricAnnulus μ x₀ R r)
                  (fun y ↦ (f x - f y) ^ 2 * μ x y) y) x +
              (C₂ / r ^ β) * ∑' x : V, Set.indicator (metricAnnulus μ x₀ R r)
                (fun x ↦ f x ^ 2 * vertexWeight μ x) x) := rfl

lemma hasCutoffSobolev_iff (μ : V → V → ℝ) (β : ℝ) :
    HasCutoffSobolev μ β ↔
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        ∀ (x₀ : V) (R r : ℝ), 0 < R → 0 < r →
          ∃ φ : V → ℝ,
            (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
            (∀ x ∈ closedBall μ x₀ R, φ x = 1) ∧
            (∀ x, x ∉ closedBall μ x₀ (R + r) → φ x = 0) ∧
            ∀ f : V → ℝ,
              ∑' x : V, Set.indicator (metricAnnulus μ x₀ R r)
                (fun x ↦ ∑' y : V, Set.indicator (metricAnnulus μ x₀ R r)
                  (fun y ↦ f x ^ 2 * (φ x - φ y) ^ 2 * μ x y) y) x ≤
              C₁ * ∑' x : V, Set.indicator (metricAnnulus μ x₀ R r)
                (fun x ↦ ∑' y : V, Set.indicator (metricAnnulus μ x₀ R r)
                  (fun y ↦ (f x - f y) ^ 2 * μ x y) y) x +
              (C₂ / r ^ β) * ∑' x : V, Set.indicator (metricAnnulus μ x₀ R r)
                (fun x ↦ f x ^ 2 * vertexWeight μ x) x := Iff.rfl

/-- Finite-sum characterization of `HasCutoffSobolev` on any connected weighted graph with
controlled weights. -/
theorem hasCutoffSobolev_iff_finset {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (hconn : (graphAdj μ).Connected) (β : ℝ) :
    HasCutoffSobolev μ β ↔
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        ∀ (x₀ : V) (R r : ℝ), 0 < R → 0 < r →
          ∃ φ : V → ℝ,
            (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
            (∀ x ∈ closedBall μ x₀ R, φ x = 1) ∧
            (∀ x, x ∉ closedBall μ x₀ (R + r) → φ x = 0) ∧
            ∀ f : V → ℝ,
              ∑ x ∈ (finite_metricAnnulus hμ hcw hconn x₀ R r).toFinset,
                ∑ y ∈ (finite_metricAnnulus hμ hcw hconn x₀ R r).toFinset,
                  f x ^ 2 * (φ x - φ y) ^ 2 * μ x y ≤
              C₁ * ∑ x ∈ (finite_metricAnnulus hμ hcw hconn x₀ R r).toFinset,
                ∑ y ∈ (finite_metricAnnulus hμ hcw hconn x₀ R r).toFinset,
                  (f x - f y) ^ 2 * μ x y +
              (C₂ / r ^ β) * ∑ x ∈ (finite_metricAnnulus hμ hcw hconn x₀ R r).toFinset,
                f x ^ 2 * vertexWeight μ x := by
  rw [hasCutoffSobolev_iff]
  refine exists_congr fun C₁ ↦ exists_congr fun C₂ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun x₀ ↦ forall_congr' fun R ↦
    forall_congr' fun r ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    exists_congr fun φ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  have hfin := finite_metricAnnulus hμ hcw hconn x₀ R r
  rw [tsum_indicator_metricAnnulus_eq_sum_finset _ hfin,
    tsum_indicator_metricAnnulus_eq_sum_finset _ hfin,
    tsum_indicator_metricAnnulus_eq_sum_finset _ hfin]
  simp_rw [tsum_indicator_metricAnnulus_eq_sum_finset _ hfin]

/-- The discrete cutoff Sobolev inequality $\mathrm{CS}(\beta)$ transfers across comparable
symmetric edge weights on a standard weighted graph. -/
theorem hasCutoffSobolev_of_hasComparableWeights {μ ν : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) (hν_symm : ∀ x y, ν x y = ν y x)
    (hcomp : HasComparableWeights μ ν) {β : ℝ} (hcs : HasCutoffSobolev μ β) :
    HasCutoffSobolev ν β := by
  have hstdν := isStandardWeightedGraph_of_hasComparableWeights hstd hν_symm hcomp
  have hμ := hstd.isWeightedGraph
  have hν := hstdν.isWeightedGraph
  rw [hasCutoffSobolev_iff_finset hμ hstd.hasControlledWeights hstd.connected] at hcs
  rw [hasCutoffSobolev_iff_finset hν hstdν.hasControlledWeights hstdν.connected]
  rcases hcomp with ⟨K, hK, hle⟩
  rcases hcs with ⟨C₁, C₂, hC₁, hC₂, hbound⟩
  refine ⟨K ^ 2 * C₁, K ^ 2 * C₂, by positivity, by positivity, fun x₀ R r hR hr ↦ ?_⟩
  obtain ⟨φ, hφ01, hφ1, hφ0, hineq⟩ := hbound x₀ R r hR hr
  have hballR := HasComparableWeights.closedBall_eq ⟨K, hK, hle⟩ x₀ R
  have hballRr := HasComparableWeights.closedBall_eq ⟨K, hK, hle⟩ x₀ (R + r)
  refine ⟨φ, hφ01, fun x hx ↦ hφ1 x (hballR ▸ hx), fun x hx ↦ hφ0 x (hballRr ▸ hx), fun f ↦ ?_⟩
  let hfinμ := finite_metricAnnulus hμ hstd.hasControlledWeights hstd.connected x₀ R r
  let hfinν := finite_metricAnnulus hν hstdν.hasControlledWeights hstdν.connected x₀ R r
  have hset : hfinν.toFinset = hfinμ.toFinset := by
    ext x
    simp [HasComparableWeights.metricAnnulus_eq ⟨K, hK, hle⟩ x₀ R r]
  have hedge_le : ∀ x y : V, μ x y ≤ K * ν x y := fun x y ↦ by
    have h := mul_le_mul_of_nonneg_left (hle x y).1 hK.le
    rwa [mul_inv_cancel_left₀ hK.ne'] at h
  have hvw_le : ∀ x : V, vertexWeight μ x ≤ K * vertexWeight ν x := fun x ↦ by
    have h := mul_le_mul_of_nonneg_left
      (HasComparableWeights.vertexWeight_le hμ hν hle x).1 hK.le
    rwa [mul_inv_cancel_left₀ hK.ne'] at h
  have hlhs : ∑ x ∈ hfinν.toFinset, ∑ y ∈ hfinν.toFinset, f x ^ 2 * (φ x - φ y) ^ 2 * ν x y ≤
      K * ∑ x ∈ hfinμ.toFinset, ∑ y ∈ hfinμ.toFinset, f x ^ 2 * (φ x - φ y) ^ 2 * μ x y := by
    rw [hset, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hnn : 0 ≤ f x ^ 2 * (φ x - φ y) ^ 2 := by positivity
    calc f x ^ 2 * (φ x - φ y) ^ 2 * ν x y
        ≤ f x ^ 2 * (φ x - φ y) ^ 2 * (K * μ x y) :=
          mul_le_mul_of_nonneg_left (hle x y).2 hnn
      _ = K * (f x ^ 2 * (φ x - φ y) ^ 2 * μ x y) := by ring
  have hdir : ∑ x ∈ hfinμ.toFinset, ∑ y ∈ hfinμ.toFinset, (f x - f y) ^ 2 * μ x y ≤
      K * ∑ x ∈ hfinν.toFinset, ∑ y ∈ hfinν.toFinset, (f x - f y) ^ 2 * ν x y := by
    rw [hset, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    calc (f x - f y) ^ 2 * μ x y
        ≤ (f x - f y) ^ 2 * (K * ν x y) :=
          mul_le_mul_of_nonneg_left (hedge_le x y) (sq_nonneg _)
      _ = K * ((f x - f y) ^ 2 * ν x y) := by ring
  have hl2 : ∑ x ∈ hfinμ.toFinset, f x ^ 2 * vertexWeight μ x ≤
      K * ∑ x ∈ hfinν.toFinset, f x ^ 2 * vertexWeight ν x := by
    rw [hset, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    calc f x ^ 2 * vertexWeight μ x
        ≤ f x ^ 2 * (K * vertexWeight ν x) :=
          mul_le_mul_of_nonneg_left (hvw_le x) (sq_nonneg _)
      _ = K * (f x ^ 2 * vertexWeight ν x) := by ring
  have hrβ_pos : 0 < r ^ β := Real.rpow_pos_of_pos hr β
  calc ∑ x ∈ hfinν.toFinset, ∑ y ∈ hfinν.toFinset, f x ^ 2 * (φ x - φ y) ^ 2 * ν x y
      ≤ K * ∑ x ∈ hfinμ.toFinset, ∑ y ∈ hfinμ.toFinset, f x ^ 2 * (φ x - φ y) ^ 2 * μ x y := hlhs
    _ ≤ K * (C₁ * ∑ x ∈ hfinμ.toFinset, ∑ y ∈ hfinμ.toFinset, (f x - f y) ^ 2 * μ x y +
          (C₂ / r ^ β) * ∑ x ∈ hfinμ.toFinset, f x ^ 2 * vertexWeight μ x) :=
        mul_le_mul_of_nonneg_left (hineq f) hK.le
    _ ≤ K * (C₁ * (K * ∑ x ∈ hfinν.toFinset, ∑ y ∈ hfinν.toFinset, (f x - f y) ^ 2 * ν x y) +
          (C₂ / r ^ β) * (K * ∑ x ∈ hfinν.toFinset, f x ^ 2 * vertexWeight ν x)) := by
        gcongr
    _ = K ^ 2 * C₁ * ∑ x ∈ hfinν.toFinset, ∑ y ∈ hfinν.toFinset, (f x - f y) ^ 2 * ν x y +
          (K ^ 2 * C₂ / r ^ β) * ∑ x ∈ hfinν.toFinset, f x ^ 2 * vertexWeight ν x := by ring

/-- Equivalence of the discrete cutoff Sobolev inequality $\mathrm{CS}(\beta)$ under comparable
symmetric edge weights on a standard weighted graph. -/
theorem hasCutoffSobolev_iff_of_hasComparableWeights {μ ν : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) (hν_symm : ∀ x y, ν x y = ν y x)
    (hcomp : HasComparableWeights μ ν) (β : ℝ) :
    HasCutoffSobolev μ β ↔ HasCutoffSobolev ν β :=
  ⟨hasCutoffSobolev_of_hasComparableWeights hstd hν_symm hcomp,
    hasCutoffSobolev_of_hasComparableWeights
      (isStandardWeightedGraph_of_hasComparableWeights hstd hν_symm hcomp)
      hstd.isWeightedGraph.symm hcomp.symm⟩

private lemma abs_clamp01_sub_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have hneg : ∀ x : ℝ, max (-x) (-1) = -min 1 x := fun x ↦ by
    rcases le_total 1 x with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
    · rw [min_eq_right h, max_eq_left (by linarith)]
  have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
    have h := abs_max_sub_max_le_abs (-a) (-b) (-1)
    rw [hneg a, hneg b, show -min 1 a - -min 1 b = -(min 1 a - min 1 b) by ring, abs_neg,
      show -a - -b = -(a - b) by ring, abs_neg] at h
    exact h
  rw [max_comm 0 (min 1 a), max_comm 0 (min 1 b)]
  exact (abs_max_sub_max_le_abs (min 1 a) (min 1 b) 0).trans hmin

/-- Every connected weighted graph with controlled weights unconditionally satisfies the
Gaussian-order cutoff Sobolev inequality $\mathrm{CS}(2)$, witnessed by the $1$-Lipschitz linear
distance cutoff $\phi(x) = \max(0, \min(1, (R + r - d_\mu(x_0, x)) / r))$. -/
theorem hasCutoffSobolev_two_of_connected_hasControlledWeights {μ : V → V → ℝ}
    (hμ : IsWeightedGraph μ) (hcw : HasControlledWeights μ) (hconn : (graphAdj μ).Connected) :
    HasCutoffSobolev μ 2 := by
  rw [hasCutoffSobolev_iff_finset hμ hcw hconn]
  refine ⟨1, 1, one_pos, one_pos, fun x₀ R r _ hr ↦ ?_⟩
  let φ : V → ℝ := fun x ↦ max 0 (min 1 ((R + r - (graphDist μ x₀ x : ℝ)) / r))
  refine ⟨φ, fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun f ↦ ?_⟩
  · have hge : 1 ≤ (R + r - (graphDist μ x₀ x : ℝ)) / r := by
      rw [le_div_iff₀ hr]; linarith [(mem_closedBall_iff μ x₀ x R).mp hx]
    simp [φ, min_eq_left hge]
  · have hle : (R + r - (graphDist μ x₀ x : ℝ)) / r ≤ 0 := by
      rw [div_le_iff₀ hr]; have := mt (mem_closedBall_iff μ x₀ x (R + r)).mpr hx; linarith
    simp [φ, max_eq_left (le_trans (min_le_right _ _) hle)]
  · let A := (finite_metricAnnulus hμ hcw hconn x₀ R r).toFinset
    have hdir_nn : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, (f x - f y) ^ 2 * μ x y :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (sq_nonneg _) (hμ.nonneg x y)
    have hlip : ∀ x y : V, 0 < μ x y → (φ x - φ y) ^ 2 ≤ 1 / r ^ (2 : ℝ) := by
      intro x y hpos
      by_cases hxy : x = y
      · subst hxy; rw [sub_self, zero_pow two_ne_zero]; positivity
      · have hadj : (graphAdj μ).Adj x y := (hμ.graphAdj_adj_iff x y).mpr ⟨hxy, hpos⟩
        have h1 : graphDist μ x₀ x ≤ graphDist μ x₀ y + 1 := by
          have := graphDist_triangle hconn x₀ y x
          rwa [graphDist_comm μ y x, (graphDist_eq_one_iff μ x y).mpr hadj] at this
        have h2 : graphDist μ x₀ y ≤ graphDist μ x₀ x + 1 := by
          have := graphDist_triangle hconn x₀ x y
          rwa [(graphDist_eq_one_iff μ x y).mpr hadj] at this
        have h1r : (graphDist μ x₀ x : ℝ) ≤ (graphDist μ x₀ y : ℝ) + 1 := by exact_mod_cast h1
        have h2r : (graphDist μ x₀ y : ℝ) ≤ (graphDist μ x₀ x : ℝ) + 1 := by exact_mod_cast h2
        have hdiff_abs : |(R + r - (graphDist μ x₀ x : ℝ)) / r -
            (R + r - (graphDist μ x₀ y : ℝ)) / r| ≤ 1 / r := by
          have hsub : (R + r - (graphDist μ x₀ x : ℝ)) / r -
              (R + r - (graphDist μ x₀ y : ℝ)) / r =
              ((graphDist μ x₀ y : ℝ) - (graphDist μ x₀ x : ℝ)) / r := by ring
          rw [hsub, abs_div, abs_of_pos hr]
          gcongr
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hφ_abs : |φ x - φ y| ≤ 1 / r :=
          (abs_clamp01_sub_le _ _).trans hdiff_abs
        have hsq : (φ x - φ y) ^ 2 ≤ (1 / r) ^ 2 := by
          rw [← sq_abs (φ x - φ y)]
          exact sq_le_sq' (by linarith [abs_nonneg (φ x - φ y), div_pos one_pos hr]) hφ_abs
        have hr2 : (1 / r) ^ 2 = 1 / r ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        rwa [hr2] at hsq
    have hmain : ∑ x ∈ A, ∑ y ∈ A, f x ^ 2 * (φ x - φ y) ^ 2 * μ x y ≤
        (1 / r ^ (2 : ℝ)) * ∑ x ∈ A, f x ^ 2 * vertexWeight μ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      calc ∑ y ∈ A, f x ^ 2 * (φ x - φ y) ^ 2 * μ x y
          ≤ ∑ y ∈ A, f x ^ 2 * (1 / r ^ (2 : ℝ)) * μ x y := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            rcases eq_or_lt_of_le (hμ.nonneg x y) with h0 | hpos
            · rw [← h0]; simp
            · gcongr; exact hlip x y hpos
        _ = (1 / r ^ (2 : ℝ)) * f x ^ 2 * ∑ y ∈ A, μ x y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ ≤ (1 / r ^ (2 : ℝ)) * f x ^ 2 * vertexWeight μ x := by
            gcongr
            rw [vertexWeight_def]
            exact (hμ.summable x).sum_le_tsum A fun y _ ↦ hμ.nonneg x y
        _ = (1 / r ^ (2 : ℝ)) * (f x ^ 2 * vertexWeight μ x) := by ring
    linarith

/-- Every standard weighted graph unconditionally satisfies $\mathrm{CS}(2)$. -/
theorem hasCutoffSobolev_two_of_isStandardWeightedGraph {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) : HasCutoffSobolev μ 2 :=
  hasCutoffSobolev_two_of_connected_hasControlledWeights hstd.isWeightedGraph
    hstd.hasControlledWeights hstd.connected

/-- Exponent monotonicity of the discrete $L^2$ Poincaré inequality: on a connected weighted graph
with controlled weights, `HasPoincareInequality μ β₁` implies `HasPoincareInequality μ β₂`
whenever `β₁ ≤ β₂`. -/
theorem hasPoincareInequality_of_le {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (hconn : (graphAdj μ).Connected)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (hpi : HasPoincareInequality μ β₁) :
    HasPoincareInequality μ β₂ := by
  rw [hasPoincareInequality_iff_finset hμ hcw hconn] at hpi ⊢
  rcases hpi with ⟨C_P, C', hCP, hC', hbound⟩
  refine ⟨C_P, C', hCP, hC', fun f x₀ r hr ↦ ?_⟩
  by_cases hr1 : 1 ≤ r
  · calc ∑ x ∈ (finite_closedBall hμ hcw hconn x₀ r).toFinset,
            (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x
        ≤ C_P * r ^ β₁ *
            ∑ x ∈ (finite_closedBall hμ hcw hconn x₀ (C' * r)).toFinset,
              ∑ y ∈ (finite_closedBall hμ hcw hconn x₀ (C' * r)).toFinset,
                (f x - f y) ^ 2 * μ x y := hbound f x₀ r hr
      _ ≤ C_P * r ^ β₂ *
            ∑ x ∈ (finite_closedBall hμ hcw hconn x₀ (C' * r)).toFinset,
              ∑ y ∈ (finite_closedBall hμ hcw hconn x₀ (C' * r)).toFinset,
                (f x - f y) ^ 2 * μ x y := by
          have hdir_nn : 0 ≤ ∑ x ∈ (finite_closedBall hμ hcw hconn x₀ (C' * r)).toFinset,
              ∑ y ∈ (finite_closedBall hμ hcw hconn x₀ (C' * r)).toFinset,
                (f x - f y) ^ 2 * μ x y :=
            Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
              mul_nonneg (sq_nonneg _) (hμ.nonneg x y)
          gcongr
  · push Not at hr1
    have hfin := finite_closedBall hμ hcw hconn x₀ r
    have hball_eq : hfin.toFinset = {x₀} := by
      ext x
      rw [Set.Finite.mem_toFinset, mem_closedBall_iff, Finset.mem_singleton]
      constructor
      · intro hle
        have h0 : graphDist μ x₀ x = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ (graphDist μ x₀ x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          linarith
        exact ((graphDist_eq_zero_iff hconn).mp h0).symm
      · rintro rfl; simpa using hr.le
    have havg : ballAvg μ f x₀ r = f x₀ := by
      rw [ballAvg_eq_sum_finset f hfin, volumeBall_eq_sum_finset hfin, hball_eq,
        Finset.sum_singleton, Finset.sum_singleton, mul_left_comm,
        inv_mul_cancel₀ (hμ.vertexWeight_ne_zero x₀), mul_one]
    have hlhs0 : ∑ x ∈ hfin.toFinset, (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x = 0 := by
      rw [hball_eq, Finset.sum_singleton, havg, sub_self]; ring
    rw [hlhs0]
    have hdir_nn : 0 ≤ ∑ x ∈ (finite_closedBall hμ hcw hconn x₀ (C' * r)).toFinset,
        ∑ y ∈ (finite_closedBall hμ hcw hconn x₀ (C' * r)).toFinset,
          (f x - f y) ^ 2 * μ x y :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (sq_nonneg _) (hμ.nonneg x y)
    have hrpow_pos : 0 < r ^ β₂ := Real.rpow_pos_of_pos hr β₂
    exact mul_nonneg (by positivity) hdir_nn

/-- **Barlow–Bass and Andres–Barlow characterization of sub-Gaussian heat kernel bounds `HK(β)`**
(M. T. Barlow and R. F. Bass, *Stability of parabolic Harnack inequalities*, Trans. Amer. Math.
Soc. **356** (2004), no. 4, 1501–1533, Theorem 1.5, `doi:10.1090/S0002-9947-03-03414-7`;
M. T. Barlow, R. F. Bass, and T. Kumagai, *Stability of parabolic Harnack inequalities on metric
measure spaces*, J. Math. Soc. Japan **58** (2006), no. 2, 485–519, Theorem 2.16,
`doi:10.2969/jmsj/1149166785`; S. Andres and M. T. Barlow, *Energy inequalities for cutoff
functions and some applications*, J. Reine Angew. Math. **699** (2015), 183–215, Definition 1.1
and Theorem 1.2, `doi:10.1515/crelle-2013-0009`; M. T. Barlow, *Random Walks and Heat Kernels on
Graphs*, LMS Lecture Note Ser. **438**, Cambridge Univ. Press, 2017,
`doi:10.1017/9781107415690`): for every standard weighted graph `(V, μ)` and every real exponent
`β ≥ 2`, two-sided sub-Gaussian heat kernel bounds `SatisfiesHK μ β` hold if and only if `(V, μ)`
satisfies metric volume doubling `HasVolumeDoubling μ`, the scale-invariant discrete $L^2$
Poincaré inequality `HasPoincareInequality μ β`, and the discrete cutoff Sobolev inequality
`HasCutoffSobolev μ β`. -/
megatheorem barlowBass_satisfiesHK_iff_doubling_poincare_cutoffSobolev
    {V : Type*} {μ : V → V → ℝ} {β : ℝ}
    (hstd : IsStandardWeightedGraph μ) (hβ : 2 ≤ β) :
    SatisfiesHK μ β ↔
      HasVolumeDoubling μ ∧ HasPoincareInequality μ β ∧ HasCutoffSobolev μ β

end CutoffSobolevAPI

/-! ### Section 2: Barlow–Bass Stability and Delmotte's Theorem as Corollaries -/

section StabilityPillar

/-- **Barlow–Bass stability of `HK(β)` under comparable edge weights** (M. T. Barlow and
R. F. Bass, *Stability of parabolic Harnack inequalities*, Trans. Amer. Math. Soc. **356** (2004),
no. 4, 1501–1533, `doi:10.1090/S0002-9947-03-03414-7`, Theorems 1.5 and 3.1; see also M. T. Barlow,
R. F. Bass, and T. Kumagai, *J. Math. Soc. Japan* **58** (2006), no. 2, 485–519,
`doi:10.2969/jmsj/1149166785`), derived from
`barlowBass_satisfiesHK_iff_doubling_poincare_cutoffSobolev` and comparable-weight invariance of
volume doubling, `PI(β)`, and `CS(β)`: if `(V, μ)` and `(V, ν)` are standard weighted graphs with
comparable edge weights `HasComparableWeights μ ν`, then two-sided sub-Gaussian heat kernel
estimates `SatisfiesHK μ β` imply `SatisfiesHK ν β`. -/
@[megatheorem_corollary]
theorem barlowBass_satisfiesHK_of_hasComparableWeights
    {V : Type*} {μ ν : V → V → ℝ} {β : ℝ}
    (hstdμ : IsStandardWeightedGraph μ) (hstdν : IsStandardWeightedGraph ν)
    (hcomp : HasComparableWeights μ ν) (hhk : SatisfiesHK μ β) :
    SatisfiesHK ν β := by
  have hβ : 2 ≤ β := hhk.1
  obtain ⟨hvd, hpi, hcs⟩ :=
    (barlowBass_satisfiesHK_iff_doubling_poincare_cutoffSobolev hstdμ hβ).mp hhk
  have hν_symm := hstdν.isWeightedGraph.symm
  exact (barlowBass_satisfiesHK_iff_doubling_poincare_cutoffSobolev hstdν hβ).mpr
    ⟨hasVolumeDoubling_of_hasComparableWeights hstdμ hν_symm hcomp hvd,
     hasPoincareInequality_of_hasComparableWeights hstdμ hν_symm hcomp hpi,
     hasCutoffSobolev_of_hasComparableWeights hstdμ hν_symm hcomp hcs⟩

/-- Equivalence of `SatisfiesHK` under comparable symmetric edge weights on a standard weighted
graph. -/
@[megatheorem_corollary]
theorem barlowBass_satisfiesHK_iff_of_hasComparableWeights
    {V : Type*} {μ ν : V → V → ℝ} (hstd : IsStandardWeightedGraph μ)
    (hν_symm : ∀ x y, ν x y = ν y x) (hcomp : HasComparableWeights μ ν) (β : ℝ) :
    SatisfiesHK μ β ↔ SatisfiesHK ν β :=
  have hstdν : IsStandardWeightedGraph ν :=
    isStandardWeightedGraph_of_hasComparableWeights hstd hν_symm hcomp
  ⟨fun h ↦ barlowBass_satisfiesHK_of_hasComparableWeights hstd hstdν hcomp h,
   fun h ↦ barlowBass_satisfiesHK_of_hasComparableWeights hstdν hstd hcomp.symm h⟩

/-- Comparable-weight transfer of combined `HK(α, β)` estimates from a standard weighted graph
`(V, μ)` to any comparable symmetric weight `ν`. -/
@[megatheorem_corollary]
theorem barlowBass_satisfiesHKAlphaBeta_of_hasComparableWeights
    {V : Type*} {μ ν : V → V → ℝ} (hstd : IsStandardWeightedGraph μ)
    (hν_symm : ∀ x y, ν x y = ν y x) (hcomp : HasComparableWeights μ ν)
    {α β : ℝ} (hhk : SatisfiesHKAlphaBeta μ α β) :
    SatisfiesHKAlphaBeta ν α β :=
  ⟨(barlowBass_satisfiesHK_iff_of_hasComparableWeights hstd hν_symm hcomp β).mp hhk.1,
    hasVolumeGrowth_of_hasComparableWeights hstd hν_symm hcomp hhk.2⟩

end StabilityPillar

section DelmottePillar

/-- **Delmotte's parabolic characterization of Gaussian bounds `HK(2)`** (T. Delmotte, *Parabolic
Harnack inequality and estimates of Markov chains on graphs*, Rev. Mat. Iberoam. **15** (1999),
no. 1, 181–232, Theorem 1.7, `doi:10.4171/RMI/254`), derived from
`barlowBass_satisfiesHK_iff_doubling_poincare_cutoffSobolev` and unconditional `CS(2)`: every
standard weighted graph satisfying metric volume doubling `HasVolumeDoubling μ` and the
scale-invariant discrete $L^2$ Poincaré inequality `HasPoincareInequality μ 2` satisfies
`SatisfiesHK μ 2`. -/
@[megatheorem_corollary]
theorem delmotte_satisfiesHK_two_of_doubling_poincare
    {V : Type*} {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ)
    (hvd : HasVolumeDoubling μ)
    (hpi : HasPoincareInequality μ 2) :
    SatisfiesHK μ 2 :=
  (barlowBass_satisfiesHK_iff_doubling_poincare_cutoffSobolev hstd le_rfl).mpr
    ⟨hvd, hpi, hasCutoffSobolev_two_of_isStandardWeightedGraph hstd⟩

/-- **Hebisch–Saloff-Coste Gaussian heat kernel theorem** (W. Hebisch and L. Saloff-Coste,
*Gaussian estimates for Markov chains and random walks on groups*, Ann. Probab. **21** (1993),
no. 2, 673–709, Theorem 5.1, `doi:10.1214/aop/1176989263`), derived from Delmotte's theorem and
the Cayley Poincaré inequality proved under standard Lean axioms: every lazy Cayley graph
`(G, cayleyWeight S)` of an infinite group with finite symmetric generating set `S ∌ 1` satisfying
polynomial volume growth `HasVolumeGrowth (cayleyWeight S) α` satisfies `HK(α, 2)`. -/
@[megatheorem_corollary]
theorem hebischSaloffCoste_cayleyWeight_satisfiesHKAlphaBeta
    {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) {α : ℝ}
    (hvg : HasVolumeGrowth (cayleyWeight S) α) :
    SatisfiesHKAlphaBeta (cayleyWeight S) α 2 :=
  have hstd := isStandardWeightedGraph_cayleyWeight hs_fin h1 hs_symm hgen
  have hvd := hasVolumeDoubling_of_hasVolumeGrowth hstd hvg
  have hpi := hasPoincareInequality_cayleyWeight_of_hasVolumeDoubling hs_fin h1 hs_symm hgen hvd
  ⟨delmotte_satisfiesHK_two_of_doubling_poincare hstd hvd hpi, hvg⟩

/-- For every dimension `d ≥ 1`, the lazy integer lattice `(ℤ^d, latticeWeight d)` satisfies
`HK(d, 2)`. -/
@[megatheorem_corollary]
theorem latticeWeight_satisfiesHKAlphaBeta {d : ℕ} (hd : 1 ≤ d) :
    SatisfiesHKAlphaBeta (latticeWeight d) (d : ℝ) 2 :=
  ⟨delmotte_satisfiesHK_two_of_doubling_poincare
      (isStandardWeightedGraph_latticeWeight hd)
      (hasVolumeDoubling_latticeWeight hd)
      (hasPoincareInequality_latticeWeight hd),
    hasVolumeGrowth_latticeWeight hd⟩

/-- For every dimension `d ≥ 1` and symmetric weight `ν` on `ℤ^d` comparable to `latticeWeight d`,
`(ℤ^d, ν)` satisfies `HK(d, 2)`. -/
@[megatheorem_corollary]
theorem satisfiesHKAlphaBeta_of_hasComparableWeights_latticeWeight {d : ℕ} (hd : 1 ≤ d)
    {ν : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hν_symm : ∀ x y, ν x y = ν y x)
    (hcomp : HasComparableWeights (latticeWeight d) ν) :
    SatisfiesHKAlphaBeta ν (d : ℝ) 2 :=
  have hstd := isStandardWeightedGraph_latticeWeight hd
  have hstdν := isStandardWeightedGraph_of_hasComparableWeights hstd hν_symm hcomp
  have hvd := hasVolumeDoubling_of_hasComparableWeights hstd hν_symm hcomp
    (hasVolumeDoubling_latticeWeight hd)
  have hpi := hasPoincareInequality_of_hasComparableWeights hstd hν_symm hcomp
    (hasPoincareInequality_latticeWeight hd)
  ⟨delmotte_satisfiesHK_two_of_doubling_poincare hstdν hvd hpi,
    hasVolumeGrowth_of_hasComparableWeights hstd hν_symm hcomp (hasVolumeGrowth_latticeWeight hd)⟩

/-- The discrete Heisenberg group `(HeisenbergGroup ℤ, heisenbergWeight)` satisfies `HK(4, 2)`. -/
@[megatheorem_corollary]
theorem heisenbergWeight_satisfiesHKAlphaBeta :
    SatisfiesHKAlphaBeta heisenbergWeight 4 2 :=
  ⟨delmotte_satisfiesHK_two_of_doubling_poincare
      isStandardWeightedGraph_heisenbergWeight
      hasVolumeDoubling_heisenbergWeight
      hasPoincareInequality_heisenbergWeight,
    hasVolumeGrowth_heisenbergWeight⟩

/-- The lazy Cayley walk on `(HeisenbergGroup ℤ, heisenbergWeight)` is transient (since `2 < 4`). -/
@[megatheorem_corollary]
theorem isTransient_heisenbergWeight : IsTransient heisenbergWeight :=
  isTransient_of_hkAlphaBeta isStandardWeightedGraph_heisenbergWeight (by norm_num)
    heisenbergWeight_satisfiesHKAlphaBeta

end DelmottePillar

/-! ### Section 3: Graphical Sierpiński Carpets and Barlow's Realization Theorem -/

section CarpetAndRealizationPillars

/-- **Barlow–Bass sub-Gaussian heat kernel theorem on graphical Sierpiński carpets** (M. T. Barlow
and R. F. Bass, *Random walks on graphical Sierpinski carpets*, in *Random Walks and Discrete
Potential Theory* (Cortona, 1997), Symposia Mathematica **XXXIX**, Cambridge Univ. Press, 1999,
pp. 26–55, Theorems 1.1 and 1.5, ISBN 978-0-521-77312-6; see also *Canad. J. Math.* **51** (1999),
no. 4, 673–744, `doi:10.4153/CJM-1999-031-4`): for every dimension `d ≥ 2`, there exists a walk
dimension `β > 2` such that `(SierpinskiCarpetAt d k₀, carpetWeightAt d k₀)` satisfies
`HK(log(3^d - 1) / log 3, β)` for every initial scale `k₀ : ℕ`, with
`β < log(3^d - 1) / log 3` (transience) whenever `d ≥ 3` and `log(3^d - 1) / log 3 < 2`
(recurrence) when `d = 2`. -/
megatheorem barlowBass_carpet_satisfiesHKAlphaBeta {d : ℕ} (hd : 2 ≤ d) :
    ∃ β : ℝ, 2 < β ∧
      (∀ k₀ : ℕ, SatisfiesHKAlphaBeta (carpetWeightAt d k₀)
        (Real.log ((3 : ℝ) ^ d - 1) / Real.log 3) β) ∧
      (3 ≤ d → β < Real.log ((3 : ℝ) ^ d - 1) / Real.log 3) ∧
      (d = 2 → Real.log ((3 : ℝ) ^ d - 1) / Real.log 3 < 2)

/-- For every dimension `d ≥ 3` and every initial scale `k₀ : ℕ`, the graphical Sierpiński carpet
`(SierpinskiCarpetAt d k₀, carpetWeightAt d k₀)` is transient and satisfies
`HK(log(3^d - 1) / log 3, β)` for some walk exponent `β > 2` with `β < log(3^d - 1) / log 3`. -/
@[megatheorem_corollary]
theorem exists_beta_carpetWeightAt_satisfiesHKAlphaBeta_transient {d : ℕ} (hd : 3 ≤ d) (k₀ : ℕ) :
    ∃ β : ℝ, 2 < β ∧ β < Real.log ((3 : ℝ) ^ d - 1) / Real.log 3 ∧
      IsTransient (carpetWeightAt d k₀) ∧
      SatisfiesHKAlphaBeta (carpetWeightAt d k₀)
        (Real.log ((3 : ℝ) ^ d - 1) / Real.log 3) β := by
  obtain ⟨β, hβ2, hhk, htr, _⟩ := barlowBass_carpet_satisfiesHKAlphaBeta (d := d) (by omega)
  have hβα := htr hd
  exact ⟨β, hβ2, hβα,
    isTransient_of_hkAlphaBeta (isStandardWeightedGraph_carpetWeightAt (by omega) k₀) hβα (hhk k₀),
    hhk k₀⟩

/-- For every dimension `d ≥ 3`, the standard graphical Sierpiński carpet
`(SierpinskiCarpet d, carpetWeight d)` is transient and satisfies `HK(log(3^d - 1) / log 3, β)`
for some walk exponent `β > 2` with `β < log(3^d - 1) / log 3`. -/
@[megatheorem_corollary]
theorem exists_beta_carpetWeight_satisfiesHKAlphaBeta_transient {d : ℕ} (hd : 3 ≤ d) :
    ∃ β : ℝ, 2 < β ∧ β < Real.log ((3 : ℝ) ^ d - 1) / Real.log 3 ∧
      IsTransient (carpetWeight d) ∧
      SatisfiesHKAlphaBeta (carpetWeight d)
        (Real.log ((3 : ℝ) ^ d - 1) / Real.log 3) β :=
  exists_beta_carpetWeightAt_satisfiesHKAlphaBeta_transient hd 1

/-- At dimension `d = 2`, the graphical Sierpiński carpet
`(SierpinskiCarpetAt 2 k₀, carpetWeightAt 2 k₀)` is recurrent (not transient) for every initial
scale `k₀ : ℕ`. -/
@[megatheorem_corollary]
theorem not_isTransient_carpetWeightAt_two (k₀ : ℕ) : ¬ IsTransient (carpetWeightAt 2 k₀) := by
  obtain ⟨β, hβ2, hhk, _, hrec⟩ := barlowBass_carpet_satisfiesHKAlphaBeta (d := 2) le_rfl
  intro htrans
  have hgt := alpha_gt_beta_of_transient_hkAlphaBeta
    (isStandardWeightedGraph_carpetWeightAt le_rfl k₀) htrans (hhk k₀)
  linarith [hrec rfl]

/-- At dimension `d = 2`, the standard planar graphical Sierpiński carpet
`(SierpinskiCarpet 2, carpetWeight 2)` is recurrent (not transient). -/
@[megatheorem_corollary]
theorem not_isTransient_carpetWeight_two : ¬ IsTransient (carpetWeight 2) :=
  not_isTransient_carpetWeightAt_two 1

/-- **Barlow's realization theorem for prescribed growth and walk exponents** (M. T. Barlow,
*Which values of the volume growth and escape time exponent are possible for a graph?*, Rev. Mat.
Iberoam. **20** (2004), no. 1, 1–31, Theorem 2, `doi:10.4171/RMI/378`): for all real exponents
`1 ≤ α`, `2 ≤ β`, and `β ≤ α + 1`, there exists an edge weight kernel `μ : ℕ → ℕ → ℝ` making
`(ℕ, μ)` a standard weighted graph satisfying `HK(α, β)`. Proved from the Laakso–Vicsek
realization `exists_laaksoVicsek_realization` together with
`barlowBass_satisfiesHK_iff_doubling_poincare_cutoffSobolev`. -/
@[megatheorem_corollary]
theorem barlow_realization_satisfiesHKAlphaBeta {α β : ℝ}
    (hα : 1 ≤ α) (hβ : 2 ≤ β) (hβα : β ≤ α + 1) :
    ∃ μ : ℕ → ℕ → ℝ, IsStandardWeightedGraph μ ∧ SatisfiesHKAlphaBeta μ α β := by
  obtain ⟨μ, hstd, hvg, hpi, hcs⟩ := exists_laaksoVicsek_realization hα hβ hβα
  have hvd := hasVolumeDoubling_of_hasVolumeGrowth hstd hvg
  have hcs' : HasCutoffSobolev μ β := by
    rw [hasCutoffSobolev_iff]
    simpa only [metricAnnulus_def] using hcs
  have hhk : SatisfiesHK μ β :=
    (barlowBass_satisfiesHK_iff_doubling_poincare_cutoffSobolev hstd hβ).mpr ⟨hvd, hpi, hcs'⟩
  exact ⟨μ, hstd, hhk, hvg⟩

/-- Whenever `2 ≤ β < α`, there exists a transient standard weighted graph `(ℕ, μ)` satisfying
`HK(α, β)`. -/
@[megatheorem_corollary]
theorem barlow_exists_transient_satisfiesHKAlphaBeta {α β : ℝ} (hβ : 2 ≤ β) (hβα : β < α) :
    ∃ μ : ℕ → ℕ → ℝ, IsStandardWeightedGraph μ ∧ IsTransient μ ∧ SatisfiesHKAlphaBeta μ α β := by
  obtain ⟨μ, hstd, hhk⟩ := barlow_realization_satisfiesHKAlphaBeta
    (α := α) (β := β) (by linarith) hβ (by linarith)
  exact ⟨μ, hstd, isTransient_of_hkAlphaBeta hstd hβα hhk, hhk⟩

end CarpetAndRealizationPillars

/-! ### Section 4: Unmarked Base Cases and Sharpness Results -/

section BaseAndSharpnessPillars

/-- At dimension `d = 2`, the planar Sierpiński carpet volume-growth exponent
$\log(3^2 - 1) / \log 3 = \log 8 / \log 3$ is strictly less than `2`. -/
theorem carpetHausdorffDim_lt_two_at_two :
    Real.log ((3 : ℝ) ^ 2 - 1) / Real.log 3 < 2 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog3]
  calc Real.log ((3 : ℝ) ^ 2 - 1)
      = Real.log 8 := by norm_num
    _ < Real.log ((3 : ℝ) ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
    _ = 2 * Real.log 3 := by rw [Real.log_pow]; norm_num

/-- For every dimension `d ≥ 3`, the Sierpiński carpet volume-growth exponent
$\log(3^d - 1) / \log 3$ is strictly greater than `2`. -/
theorem two_lt_carpetHausdorffDim {d : ℕ} (hd : 3 ≤ d) :
    2 < Real.log ((3 : ℝ) ^ d - 1) / Real.log 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog3]
  have h3pow : (27 : ℝ) ≤ (3 : ℝ) ^ d := by
    calc (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
      _ ≤ (3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  calc 2 * Real.log 3
      = Real.log ((3 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
    _ < Real.log ((3 : ℝ) ^ d - 1) := Real.log_lt_log (by norm_num) (by linarith)

/-- On any standard weighted graph `(V, μ)`, polynomial volume growth `HasVolumeGrowth μ α`
forces `1 ≤ α`. -/
theorem one_le_alpha_of_isStandardWeightedGraph_of_hasVolumeGrowth {V : Type*} {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) {α : ℝ} (hvg : HasVolumeGrowth μ α) :
    1 ≤ α := by
  have := hstd.infinite
  obtain ⟨C, hC, hball1⟩ := volumeBall_one_le_of_hasControlledWeights hstd
  rcases (hasVolumeGrowth_iff μ α).mp hvg with ⟨_, C₁, _, hC₁, _, hvol⟩
  have hvw_lower : ∀ x : V, C₁ / C ≤ vertexWeight μ x := fun x ↦ by
    have h1 : C₁ ≤ volumeBall μ x 1 := by simpa using (hvol x 1 le_rfl).1
    exact (div_le_iff₀' hC).mpr (le_trans h1 (hball1 x))
  exact one_le_alpha_of_hasVolumeGrowth_of_vertexWeight_lower hstd.connected
    hstd.isWeightedGraph (div_pos hC₁ hC) hvw_lower hvg

/-- No standard weighted graph can satisfy `SatisfiesHKAlphaBeta μ α β` with `α < 1`. -/
theorem not_satisfiesHKAlphaBeta_of_alpha_lt_one {V : Type*} {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) {α β : ℝ} (hα : α < 1) :
    ¬ SatisfiesHKAlphaBeta μ α β := fun hhk ↦
  not_le_of_gt hα (one_le_alpha_of_isStandardWeightedGraph_of_hasVolumeGrowth hstd hhk.2)

/-- No weighted graph can satisfy `SatisfiesHKAlphaBeta μ α β` with `β < 2`. -/
theorem not_satisfiesHKAlphaBeta_of_beta_lt_two {V : Type*} {μ : V → V → ℝ}
    {α β : ℝ} (hβ : β < 2) :
    ¬ SatisfiesHKAlphaBeta μ α β := fun hhk ↦
  not_le_of_gt hβ hhk.1.1

/-- For every dimension `d ≥ 1` and every `β ≥ 2`, the lazy integer lattice `(ℤ^d, latticeWeight d)`
satisfies the discrete $L^2$ Poincaré inequality `HasPoincareInequality (latticeWeight d) β`. -/
theorem hasPoincareInequality_latticeWeight_of_two_le {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 2 ≤ β) :
    HasPoincareInequality (latticeWeight d) β :=
  have hstd := isStandardWeightedGraph_latticeWeight hd
  hasPoincareInequality_of_le hstd.isWeightedGraph hstd.hasControlledWeights hstd.connected hβ
    (hasPoincareInequality_latticeWeight hd)

/-- **Sharpness of `HasCutoffSobolev` in
`barlowBass_satisfiesHK_iff_doubling_poincare_cutoffSobolev`**:
for every `β > 2`, the one-dimensional lazy integer lattice `(ℤ^1, latticeWeight 1)` fails
`HasCutoffSobolev (latticeWeight 1) β`, even though it satisfies `IsStandardWeightedGraph`,
`HasVolumeDoubling`, and `HasPoincareInequality (latticeWeight 1) β`. Hence `HasCutoffSobolev`
cannot be dropped from the characterization when `β > 2`. -/
theorem not_hasCutoffSobolev_latticeWeight_one_of_two_lt {β : ℝ} (hβ : 2 < β) :
    ¬ HasCutoffSobolev (latticeWeight 1) β := by
  intro hcs
  have hstd := isStandardWeightedGraph_latticeWeight (d := 1) le_rfl
  have hμ := hstd.isWeightedGraph
  rw [hasCutoffSobolev_iff_finset hμ hstd.hasControlledWeights hstd.connected] at hcs
  rcases hcs with ⟨C₁, C₂, _, hC₂, hbound⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max (5 : ℝ) ((18 * C₂) ^ (β - 2)⁻¹))
  have hM5 : 5 ≤ M := by
    have : (5 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
    exact_mod_cast this.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_gt : 18 * C₂ < (M : ℝ) ^ (β - 2) := by
    have hlt : (18 * C₂) ^ (β - 2)⁻¹ < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
    have hpow := Real.rpow_lt_rpow (by positivity) hlt (by linarith : 0 < β - 2)
    rwa [Real.rpow_inv_rpow (by positivity) (by linarith : β - 2 ≠ 0)] at hpow
  obtain ⟨φ, _, hφ1, hφ0, hineq⟩ := hbound 0 1 (M : ℝ) zero_lt_one hM_pos
  let A := (finite_metricAnnulus hμ hstd.hasControlledWeights hstd.connected 0 1 (M : ℝ)).toFinset
  have hdist : ∀ z : Fin 1 → ℤ, graphDist (latticeWeight 1) 0 z = (z 0).natAbs := fun z ↦ by
    rw [graphDist_latticeWeight]
    simp
  have hcard : A.card ≤ 2 * M + 5 := by
    have hle : A.card ≤ (Finset.Icc (-(M + 2 : ℤ)) (M + 2 : ℤ)).card := by
      refine Finset.card_le_card_of_injOn (fun z : Fin 1 → ℤ ↦ z 0) (fun z hz ↦ ?_)
        (fun x _ y _ hxy ↦ by ext i; fin_cases i; exact hxy)
      have hmem : z ∈ metricAnnulus (latticeWeight 1) 0 1 (M : ℝ) := by
        simpa [A] using hz
      have hnat_le : (z 0).natAbs ≤ M + 2 := by
        have hr : ((z 0).natAbs : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by
          have := hmem.2
          rw [hdist z] at this
          push_cast
          linarith
        exact_mod_cast hr
      dsimp only
      rw [Finset.mem_coe, Finset.mem_Icc]
      omega
    have hIcc : (Finset.Icc (-(M + 2 : ℤ)) (M + 2 : ℤ)).card = 2 * M + 5 := by
      rw [Int.card_Icc]
      omega
    omega
  let pt : ℕ → (Fin 1 → ℤ) := fun k _ ↦ (k : ℤ)
  have hpt_dist : ∀ k : ℕ, graphDist (latticeWeight 1) 0 (pt k) = k := fun k ↦ by
    rw [hdist]; simp [pt]
  have hpt_mem : ∀ k ∈ Finset.range (M + 1), pt (k + 1) ∈ A ∧ pt (k + 2) ∈ A := by
    intro k hk
    have hk_lt : k < M + 1 := Finset.mem_range.mp hk
    constructor <;> rw [Set.Finite.mem_toFinset, mem_metricAnnulus_iff, hpt_dist]
    · exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)],
        by push_cast; exact_mod_cast (by omega : k + 1 ≤ 1 + M + 1)⟩
    · exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (k + 2)],
        by push_cast; exact_mod_cast (by omega : k + 2 ≤ 1 + M + 1)⟩
  have hpt_wt : ∀ k : ℕ, latticeWeight 1 (pt (k + 1)) (pt (k + 2)) = 1 := fun k ↦ by
    rw [latticeWeight_def]
    have hsq : latticeSqDist 1 (pt (k + 1)) (pt (k + 2)) = 1 := by
      rw [latticeSqDist_def]
      simp [pt]
    rw [hsq]
    exact ite_eq_left (by norm_num)
  have hφ_start : φ (pt 1) = 1 := hφ1 (pt 1) (by rw [mem_closedBall_iff, hpt_dist]; norm_num)
  have hφ_end : φ (pt (M + 2)) = 0 := hφ0 (pt (M + 2)) (by
    rw [mem_closedBall_iff, hpt_dist]
    push_cast
    linarith)
  have htelesc : ∑ k ∈ Finset.range (M + 1), (φ (pt (k + 1)) - φ (pt (k + 2))) = 1 := by
    have h := Finset.sum_range_sub' (fun k ↦ φ (pt (k + 1))) (M + 1)
    simpa [hφ_start, hφ_end, add_assoc] using h
  have hcs_path : (1 : ℝ) ≤
      (M + 1 : ℝ) * ∑ k ∈ Finset.range (M + 1), (φ (pt (k + 1)) - φ (pt (k + 2))) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (M + 1))
      (f := fun k ↦ φ (pt (k + 1)) - φ (pt (k + 2)))
    rw [htelesc, one_pow, Finset.card_range] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hpath_le_lhs :
      ∑ k ∈ Finset.range (M + 1), (φ (pt (k + 1)) - φ (pt (k + 2))) ^ 2 ≤
        ∑ x ∈ A, ∑ y ∈ A, (1 : ℝ) ^ 2 * (φ x - φ y) ^ 2 * latticeWeight 1 x y := by
    have hinner : ∀ k ∈ Finset.range (M + 1),
        (φ (pt (k + 1)) - φ (pt (k + 2))) ^ 2 ≤
          ∑ y ∈ A, (1 : ℝ) ^ 2 * (φ (pt (k + 1)) - φ y) ^ 2 *
            latticeWeight 1 (pt (k + 1)) y := fun k hk ↦ by
      have hterm : (φ (pt (k + 1)) - φ (pt (k + 2))) ^ 2 =
          (1 : ℝ) ^ 2 * (φ (pt (k + 1)) - φ (pt (k + 2))) ^ 2 *
            latticeWeight 1 (pt (k + 1)) (pt (k + 2)) := by
        rw [hpt_wt k]; ring
      rw [hterm]
      exact Finset.single_le_sum (f := fun y ↦ (1 : ℝ) ^ 2 * (φ (pt (k + 1)) - φ y) ^ 2 *
        latticeWeight 1 (pt (k + 1)) y)
        (fun y _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hμ.nonneg _ _))
        (hpt_mem k hk).2
    calc ∑ k ∈ Finset.range (M + 1), (φ (pt (k + 1)) - φ (pt (k + 2))) ^ 2
        ≤ ∑ k ∈ Finset.range (M + 1), ∑ y ∈ A,
            (1 : ℝ) ^ 2 * (φ (pt (k + 1)) - φ y) ^ 2 *
              latticeWeight 1 (pt (k + 1)) y := Finset.sum_le_sum hinner
      _ = ∑ x ∈ (Finset.range (M + 1)).image (fun k ↦ pt (k + 1)), ∑ y ∈ A,
            (1 : ℝ) ^ 2 * (φ x - φ y) ^ 2 * latticeWeight 1 x y := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          have h0 : (pt (a + 1)) 0 = (pt (b + 1)) 0 := congrArg (fun f ↦ f 0) hab
          simp only [pt] at h0
          omega
      _ ≤ ∑ x ∈ A, ∑ y ∈ A, (1 : ℝ) ^ 2 * (φ x - φ y) ^ 2 * latticeWeight 1 x y := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun x _ _ ↦ ?_)
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
            exact (hpt_mem k hk).1
          · exact Finset.sum_nonneg fun y _ ↦
              mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hμ.nonneg _ _)
  have hineq1 := hineq (fun _ ↦ 1)
  have hdir0 : ∑ x ∈ A, ∑ y ∈ A, ((1 : ℝ) - 1) ^ 2 * latticeWeight 1 x y = 0 := by simp
  have hl2_eq : ∑ x ∈ A, (1 : ℝ) ^ 2 * vertexWeight (latticeWeight 1) x = 3 * (A.card : ℝ) := by
    have hvw : ∀ x : Fin 1 → ℤ, vertexWeight (latticeWeight 1) x = 3 := fun x ↦ by
      rw [vertexWeight_latticeWeight 1 x]; norm_num
    simp_rw [one_pow, one_mul, hvw, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard_le_3M : (A.card : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast (by omega : A.card ≤ 3 * M)
  have hM1_le_2M : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 2 * M)
  have hrβ_pos : 0 < (M : ℝ) ^ β := Real.rpow_pos_of_pos hM_pos β
  have hlhs_le : ∑ x ∈ A, ∑ y ∈ A, (1 : ℝ) ^ 2 * (φ x - φ y) ^ 2 * latticeWeight 1 x y ≤
      (C₂ / (M : ℝ) ^ β) * (9 * (M : ℝ)) := by
    rw [hdir0, mul_zero, zero_add, hl2_eq] at hineq1
    calc ∑ x ∈ A, ∑ y ∈ A, (1 : ℝ) ^ 2 * (φ x - φ y) ^ 2 * latticeWeight 1 x y
        ≤ (C₂ / (M : ℝ) ^ β) * (3 * (A.card : ℝ)) := hineq1
      _ ≤ (C₂ / (M : ℝ) ^ β) * (3 * (3 * (M : ℝ))) := by gcongr
      _ = (C₂ / (M : ℝ) ^ β) * (9 * (M : ℝ)) := by ring
  have h1_le : (1 : ℝ) ≤ 18 * C₂ * (M : ℝ) ^ 2 / (M : ℝ) ^ β := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (M + 1), (φ (pt (k + 1)) - φ (pt (k + 2))) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    calc (1 : ℝ)
        ≤ (M + 1 : ℝ) * ∑ k ∈ Finset.range (M + 1), (φ (pt (k + 1)) - φ (pt (k + 2))) ^ 2 :=
          hcs_path
      _ ≤ (2 * (M : ℝ)) * ∑ k ∈ Finset.range (M + 1), (φ (pt (k + 1)) - φ (pt (k + 2))) ^ 2 := by
          gcongr
      _ ≤ (2 * (M : ℝ)) * ((C₂ / (M : ℝ) ^ β) * (9 * (M : ℝ))) := by
          gcongr; exact hpath_le_lhs.trans hlhs_le
      _ = 18 * C₂ * (M : ℝ) ^ 2 / (M : ℝ) ^ β := by ring
  have hMβ_le : (M : ℝ) ^ β ≤ 18 * C₂ * (M : ℝ) ^ 2 := by
    rwa [le_div_iff₀ hrβ_pos, one_mul] at h1_le
  have hM2_pos : 0 < (M : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hM_pos 2
  have hM2_eq : (M : ℝ) ^ (2 : ℝ) = (M : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsub_le : (M : ℝ) ^ (β - 2) ≤ 18 * C₂ := by
    rw [Real.rpow_sub hM_pos, div_le_iff₀ hM2_pos, hM2_eq]
    exact hMβ_le
  linarith

/-- For every dimension `d ≥ 1`, doubling the diagonal self-loop weight of `latticeWeight d` yields
a symmetric edge weight `ν` on `ℤ^d` that is a standard weighted graph comparable to
`latticeWeight d` and satisfies all standard-axiom hypotheses of Delmotte's theorem together with
polynomial volume growth `V(d)`. -/
theorem latticeSelfLoopPerturbed_satisfies_delmotte_and_comparable {d : ℕ} (hd : 1 ≤ d) :
    let ν : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun x y ↦ if x = y then 2 else latticeWeight d x y
    IsStandardWeightedGraph (latticeWeight d) ∧
      IsStandardWeightedGraph ν ∧
      HasComparableWeights (latticeWeight d) ν ∧
      HasVolumeDoubling (latticeWeight d) ∧
      HasPoincareInequality (latticeWeight d) 2 ∧
      HasVolumeDoubling ν ∧
      HasPoincareInequality ν 2 ∧
      HasVolumeGrowth ν (d : ℝ) := by
  intro ν
  have hstd := isStandardWeightedGraph_latticeWeight hd
  have hμ := hstd.isWeightedGraph
  have hν_symm : ∀ x y : Fin d → ℤ, ν x y = ν y x := fun x y ↦ by
    dsimp only [ν]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy, ite_eq_right_iff.mpr fun h ↦ absurd h hyx,
        latticeWeight_symm]
  have hcomp : HasComparableWeights (latticeWeight d) ν := by
    refine (hasComparableWeights_iff _ _).mpr ⟨2, by norm_num, fun x y ↦ ?_⟩
    dsimp only [ν]
    by_cases hxy : x = y
    · subst hxy; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, latticeWeight_self]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
      have hnn := hμ.nonneg x y
      exact ⟨by linarith, by linarith⟩
  have hstdν := isStandardWeightedGraph_of_hasComparableWeights hstd hν_symm hcomp
  have hvd := hasVolumeDoubling_latticeWeight hd
  have hpi := hasPoincareInequality_latticeWeight hd
  exact ⟨hstd, hstdν, hcomp, hvd, hpi,
    hasVolumeDoubling_of_hasComparableWeights hstd hν_symm hcomp hvd,
    hasPoincareInequality_of_hasComparableWeights hstd hν_symm hcomp hpi,
    hasVolumeGrowth_of_hasComparableWeights hstd hν_symm hcomp (hasVolumeGrowth_latticeWeight hd)⟩

private example (μ : Empty → Empty → ℝ) : ¬ IsStandardWeightedGraph μ := fun h ↦ by
  have := h.infinite
  exact not_finite Empty

private example (μ : PUnit → PUnit → ℝ) : ¬ IsStandardWeightedGraph μ := fun h ↦ by
  have := h.infinite
  exact not_finite PUnit

private example (μ : Fin 1 → Fin 1 → ℝ) : ¬ IsStandardWeightedGraph μ := fun h ↦ by
  have := h.infinite
  exact not_finite (Fin 1)

private example : ¬ IsStandardWeightedGraph (fun _ _ : ℤ ↦ (0 : ℝ)) :=
  not_isStandardWeightedGraph_zero_int

end BaseAndSharpnessPillars

end PaperLib.ProbabilityTheory.WeightedGraphWalk
