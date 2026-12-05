/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Reversible Random Walks, Markov Kernels, and Green Functions on Weighted Graphs

Foundational analytic and combinatorial theory of discrete-time reversible random walks on
weighted graphs $(V, \mu)$: vertex weights, simple adjacency graphs, shortest-path combinatorial
metrics, closed metric balls, exterior vertex boundaries, ball volumes, comparable edge weights,
reversible Markov kernels $P_\mu$, iterated $n$-step transition probabilities $P_\mu^n$
(Chapman–Kolmogorov, row stochasticity, detailed balance, positivity inside the light cone, and
finite propagation speed), discrete-time reversible heat kernels $p_\mu(x, y, n)$, discrete
Laplacians $\Delta_\mu$, Green functions $G_\mu(x, y)$, transience, and Japanese brackets.

## Main declarations

* **Weighted graph geometry & comparability**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.vertexWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.IsWeightedGraph`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.graphAdj`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.graphDist`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.closedBall`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.extBoundary`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.IsConnectedSubset`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.volumeBall`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.HasComparableWeights`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.HasBoundedRatio`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.japaneseBracket`.
* **Markov kernel & standing graph regularity**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovKernel`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovOp`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.HasControlledWeights`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.IsUniformlyLazy`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.IsStandardWeightedGraph`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.finite_closedBall`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.volumeBall_pos`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.countable_of_connected_hasControlledWeights`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isStandardWeightedGraph_of_hasComparableWeights`.
* **Iterated kernels, heat kernels, Laplacian & Green function**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovKernelPow`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovKernelPow_add`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovKernelPow_detailed_balance`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovKernelPow_pos_of_dist_le`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovKernelPow_tsum_eq_one`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.markovKernelPow_eq_zero_of_lt_graphDist`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heatKernel`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heatKernel_symm`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heatKernel_pos_of_dist_le`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heatKernel_eq_zero_of_lt_graphDist`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.laplacian`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.laplacian_heatKernel`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.greenFunction`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.IsTransient`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isTransient_iff_exists`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.laplacian_greenFunction`.

## References

* M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, Cambridge University Press (2017),
  doi:10.1017/9781107415690.
* M. T. Barlow and R. F. Bass, *Stability of parabolic Harnack inequalities*,
  Trans. Amer. Math. Soc. 356 (2004), 1501–1533, doi:10.1090/S0002-9947-03-03414-7.
* T. Delmotte, *Parabolic Harnack inequality and estimates of Markov chains on graphs*,
  Rev. Mat. Iberoam. 15 (1999), 181–232, doi:10.4171/RMI/254.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge University Press (2000),
  doi:10.1017/cbo9780511470967.
-/

public section

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: Weighted Graphs, Adjacency, Distance, Balls, and Comparability -/

section BasicGraph
variable {V : Type*}

private lemma tsum_eq_toFinset_sum {f : V → ℝ} (hf : {x : V | f x ≠ 0}.Finite) :
    ∑' x : V, f x = ∑ x ∈ hf.toFinset, f x :=
  tsum_eq_sum fun x hx ↦ by by_contra hne; exact hx (hf.mem_toFinset.mpr hne)

/-- Vertex weight $\mu(x) = \sum_{y \in V} \mu(x, y)$ of an edge-weight kernel. -/
noncomputable def vertexWeight (μ : V → V → ℝ) (x : V) : ℝ := ∑' y : V, μ x y

lemma vertexWeight_def (μ : V → V → ℝ) (x : V) : vertexWeight μ x = ∑' y : V, μ x y := by rfl

/-- The vertex weight $\mu(x)$ is nonnegative whenever all edge weights are nonnegative. -/
theorem vertexWeight_nonneg {μ : V → V → ℝ} (hμ : ∀ x y, 0 ≤ μ x y) (x : V) :
    0 ≤ vertexWeight μ x := tsum_nonneg fun y ↦ hμ x y

/-- Symmetric nonnegative edge weights with summable rows and strictly positive vertex weights. -/
@[expose] def IsWeightedGraph (μ : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ μ x y) ∧ (∀ x y, μ x y = μ y x) ∧
    (∀ x, Summable (μ x)) ∧ (∀ x, 0 < vertexWeight μ x)

lemma isWeightedGraph_def (μ : V → V → ℝ) :
    IsWeightedGraph μ = ((∀ x y, 0 ≤ μ x y) ∧ (∀ x y, μ x y = μ y x) ∧
      (∀ x, Summable (μ x)) ∧ (∀ x, 0 < vertexWeight μ x)) := rfl

lemma isWeightedGraph_iff (μ : V → V → ℝ) :
    IsWeightedGraph μ ↔ (∀ x y, 0 ≤ μ x y) ∧ (∀ x y, μ x y = μ y x) ∧
      (∀ x, Summable (μ x)) ∧ (∀ x, 0 < vertexWeight μ x) := Iff.rfl

/-- Edge weights of a weighted graph are nonnegative. -/
theorem IsWeightedGraph.nonneg {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x y : V) :
    0 ≤ μ x y := hμ.1 x y

/-- Edge weights of a weighted graph are symmetric. -/
theorem IsWeightedGraph.symm {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x y : V) :
    μ x y = μ y x := hμ.2.1 x y

/-- Each row of a weighted graph is summable. -/
theorem IsWeightedGraph.summable {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x : V) :
    Summable (μ x) := hμ.2.2.1 x

/-- Every vertex weight of a weighted graph is strictly positive. -/
theorem IsWeightedGraph.vertexWeight_pos {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x : V) :
    0 < vertexWeight μ x := hμ.2.2.2 x

/-- Every vertex weight of a weighted graph is nonzero. -/
theorem IsWeightedGraph.vertexWeight_ne_zero {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (x : V) : vertexWeight μ x ≠ 0 := (hμ.vertexWeight_pos x).ne'

/-- Each individual edge weight is bounded above by its source vertex weight. -/
theorem IsWeightedGraph.le_vertexWeight {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x y : V) :
    μ x y ≤ vertexWeight μ x := (hμ.summable x).le_tsum y fun z _ ↦ hμ.nonneg x z

/-- Underlying simple graph of $\mu$: distinct vertices $x \neq y$ with $\mu(x, y) > 0$ and
$\mu(y, x) > 0$. -/
def graphAdj (μ : V → V → ℝ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ 0 < μ x y ∧ 0 < μ y x
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma graphAdj_adj_iff (μ : V → V → ℝ) (x y : V) :
    (graphAdj μ).Adj x y ↔ x ≠ y ∧ 0 < μ x y ∧ 0 < μ y x := by rfl

/-- For symmetric $\mu$, adjacency reduces to $x \neq y \wedge 0 < \mu(x, y)$. -/
theorem graphAdj_adj_iff_of_symm {μ : V → V → ℝ} (hsymm : ∀ x y, μ x y = μ y x)
    (x y : V) : (graphAdj μ).Adj x y ↔ x ≠ y ∧ 0 < μ x y := by
  simp [graphAdj_adj_iff, hsymm y x]

/-- For a weighted graph $\mu$, adjacency reduces to $x \neq y \wedge 0 < \mu(x, y)$. -/
theorem IsWeightedGraph.graphAdj_adj_iff {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (x y : V) : (graphAdj μ).Adj x y ↔ x ≠ y ∧ 0 < μ x y :=
  graphAdj_adj_iff_of_symm hμ.symm x y

/-- Combinatorial shortest-path graph distance $d_\mu(x, y)$ on `graphAdj μ`. -/
noncomputable def graphDist (μ : V → V → ℝ) (x y : V) : ℕ := (graphAdj μ).dist x y

lemma graphDist_def (μ : V → V → ℝ) (x y : V) :
    graphDist μ x y = (graphAdj μ).dist x y := by rfl

@[simp, grind =] lemma graphDist_self (μ : V → V → ℝ) (x : V) :
    graphDist μ x x = 0 := SimpleGraph.dist_self

/-- Combinatorial graph distance is symmetric. -/
theorem graphDist_comm (μ : V → V → ℝ) (x y : V) : graphDist μ x y = graphDist μ y x :=
  SimpleGraph.dist_comm

/-- Triangle inequality for combinatorial graph distance on a connected graph. -/
theorem graphDist_triangle {μ : V → V → ℝ} (hconn : (graphAdj μ).Connected) (x y z : V) :
    graphDist μ x z ≤ graphDist μ x y + graphDist μ y z := hconn.dist_triangle

/-- Two vertices lie at graph distance $1$ if and only if they are adjacent in `graphAdj μ`. -/
@[simp] theorem graphDist_eq_one_iff (μ : V → V → ℝ) (x y : V) :
    graphDist μ x y = 1 ↔ (graphAdj μ).Adj x y := SimpleGraph.dist_eq_one_iff_adj

/-- On a connected graph, distinct vertices have strictly positive graph distance. -/
theorem graphDist_pos_of_ne {μ : V → V → ℝ} (hconn : (graphAdj μ).Connected) {x y : V}
    (hne : x ≠ y) : 0 < graphDist μ x y := hconn.pos_dist_of_ne hne

/-- On a connected graph, graph distance vanishes if and only if the two vertices coincide. -/
theorem graphDist_eq_zero_iff {μ : V → V → ℝ} (hconn : (graphAdj μ).Connected) {x y : V} :
    graphDist μ x y = 0 ↔ x = y := hconn.dist_eq_zero_iff

/-- Closed metric ball $B_\mu(x, r) = \{y \in V : d_\mu(x, y) \le r\}$. -/
def closedBall (μ : V → V → ℝ) (x : V) (r : ℝ) : Set V :=
  {y : V | (graphDist μ x y : ℝ) ≤ r}

lemma closedBall_def (μ : V → V → ℝ) (x : V) (r : ℝ) :
    closedBall μ x r = {y : V | (graphDist μ x y : ℝ) ≤ r} := by rfl

@[simp, grind =] lemma mem_closedBall_iff (μ : V → V → ℝ) (x y : V) (r : ℝ) :
    y ∈ closedBall μ x r ↔ (graphDist μ x y : ℝ) ≤ r := by rfl

/-- The center $x$ belongs to $B_\mu(x, r)$ whenever $r \ge 0$. -/
theorem self_mem_closedBall (μ : V → V → ℝ) (x : V) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedBall μ x r := by simpa [closedBall] using hr

/-- Closed metric balls are monotone with respect to radius. -/
theorem closedBall_mono (μ : V → V → ℝ) (x : V) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    closedBall μ x r₁ ⊆ closedBall μ x r₂ := fun _ hy ↦ le_trans hy hr

/-- Exterior vertex boundary $\partial_{\mathrm{ext}} \Omega =
\{x \notin \Omega : \exists y \in \Omega, x \sim_\mu y\}$. -/
def extBoundary (μ : V → V → ℝ) (Ω : Set V) : Set V :=
  {x : V | x ∉ Ω ∧ ∃ y ∈ Ω, (graphAdj μ).Adj x y}

lemma extBoundary_def (μ : V → V → ℝ) (Ω : Set V) :
    extBoundary μ Ω = {x : V | x ∉ Ω ∧ ∃ y ∈ Ω, (graphAdj μ).Adj x y} := by rfl

@[grind =] lemma mem_extBoundary_iff (μ : V → V → ℝ) (Ω : Set V) (x : V) :
    x ∈ extBoundary μ Ω ↔ x ∉ Ω ∧ ∃ y ∈ Ω, (graphAdj μ).Adj x y := by rfl

/-- A subset $\Omega \subseteq V$ is graph-connected if every pair in $\Omega$ is joined by a
simple-graph walk whose support stays inside $\Omega$. -/
@[expose] def IsConnectedSubset (μ : V → V → ℝ) (Ω : Set V) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, ∃ p : (graphAdj μ).Walk x y, ∀ v ∈ p.support, v ∈ Ω

lemma isConnectedSubset_def (μ : V → V → ℝ) (Ω : Set V) :
    IsConnectedSubset μ Ω =
      (∀ x ∈ Ω, ∀ y ∈ Ω, ∃ p : (graphAdj μ).Walk x y, ∀ v ∈ p.support, v ∈ Ω) := rfl

lemma isConnectedSubset_iff (μ : V → V → ℝ) (Ω : Set V) :
    IsConnectedSubset μ Ω ↔
      ∀ x ∈ Ω, ∀ y ∈ Ω, ∃ p : (graphAdj μ).Walk x y, ∀ v ∈ p.support, v ∈ Ω := Iff.rfl

/-- Volume $V_\mu(x, r) = \sum_{y \in B_\mu(x, r)} \mu(y)$ of the closed metric ball
$B_\mu(x, r)$. -/
noncomputable def volumeBall (μ : V → V → ℝ) (x : V) (r : ℝ) : ℝ :=
  ∑' y : V, Set.indicator (closedBall μ x r) (vertexWeight μ) y

lemma volumeBall_def (μ : V → V → ℝ) (x : V) (r : ℝ) :
    volumeBall μ x r = ∑' y : V, Set.indicator (closedBall μ x r) (vertexWeight μ) y := by rfl

/-- Ball volume is nonnegative whenever edge weights are nonnegative. -/
theorem volumeBall_nonneg {μ : V → V → ℝ} (hμ : ∀ x y, 0 ≤ μ x y) (x : V) (r : ℝ) :
    0 ≤ volumeBall μ x r := tsum_nonneg fun y ↦ by
  by_cases hy : y ∈ closedBall μ x r
  · rw [Set.indicator_of_mem hy]; exact vertexWeight_nonneg hμ y
  · rw [Set.indicator_of_notMem hy]

/-- When $B_\mu(x, r)$ is finite, $V_\mu(x, r)$ equals the finite sum over its `Finset`. -/
theorem volumeBall_eq_sum_finset {μ : V → V → ℝ} {x : V} {r : ℝ}
    (hfin : (closedBall μ x r).Finite) :
    volumeBall μ x r = ∑ y ∈ hfin.toFinset, vertexWeight μ y := by
  rw [volumeBall_def, tsum_eq_sum (s := hfin.toFinset)]
  · exact Finset.sum_congr rfl fun y hy ↦ Set.indicator_of_mem (hfin.mem_toFinset.mp hy) _
  · exact fun y hy ↦ Set.indicator_of_notMem (by rwa [← hfin.mem_toFinset]) _

/-- When $B_\mu(x, r_2)$ is finite and $r_1 \le r_2$, $V_\mu(x, r_1) \le V_\mu(x, r_2)$. -/
theorem volumeBall_mono {μ : V → V → ℝ} (hμ : ∀ x y, 0 ≤ μ x y) {x : V} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (hfin : (closedBall μ x r₂).Finite) :
    volumeBall μ x r₁ ≤ volumeBall μ x r₂ := by
  have hfin₁ : (closedBall μ x r₁).Finite := hfin.subset (closedBall_mono μ x hr)
  rw [volumeBall_eq_sum_finset hfin₁, volumeBall_eq_sum_finset hfin]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun y hy ↦ hfin.mem_toFinset.mpr (closedBall_mono μ x hr (hfin₁.mem_toFinset.mp hy)))
    fun y _ _ ↦ vertexWeight_nonneg hμ y

/-- When $B_\mu(x, r)$ is finite and $r \ge 0$, its volume is strictly positive. -/
theorem volumeBall_pos_of_finite {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) {x : V} {r : ℝ}
    (hr : 0 ≤ r) (hfin : (closedBall μ x r).Finite) : 0 < volumeBall μ x r := by
  rw [volumeBall_eq_sum_finset hfin]
  exact lt_of_lt_of_le (hμ.vertexWeight_pos x) (Finset.single_le_sum
    (fun y _ ↦ vertexWeight_nonneg hμ.nonneg y)
    (hfin.mem_toFinset.mpr (self_mem_closedBall μ x hr)))

/-- Comparability $\mu \asymp \nu$ of edge weights via a positive two-sided constant $C > 0$. -/
@[expose] def HasComparableWeights (μ ν : V → V → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x y, C⁻¹ * μ x y ≤ ν x y ∧ ν x y ≤ C * μ x y

lemma hasComparableWeights_def (μ ν : V → V → ℝ) :
    HasComparableWeights μ ν =
      ∃ C : ℝ, 0 < C ∧ ∀ x y, C⁻¹ * μ x y ≤ ν x y ∧ ν x y ≤ C * μ x y := rfl

lemma hasComparableWeights_iff (μ ν : V → V → ℝ) :
    HasComparableWeights μ ν ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x y, C⁻¹ * μ x y ≤ ν x y ∧ ν x y ≤ C * μ x y := Iff.rfl

/-- Weight comparability is reflexive. -/
theorem HasComparableWeights.refl (μ : V → V → ℝ) : HasComparableWeights μ μ :=
  ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Weight comparability is symmetric. -/
theorem HasComparableWeights.symm {μ ν : V → V → ℝ} (h : HasComparableWeights μ ν) :
    HasComparableWeights ν μ := by
  rcases h with ⟨C, hC, hle⟩; refine ⟨C, hC, fun x y ↦ ?_⟩
  rcases hle x y with ⟨h₁, h₂⟩
  exact ⟨by simpa [inv_mul_cancel_left₀ hC.ne'] using
      mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hC.le),
    by simpa [mul_inv_cancel_left₀ hC.ne'] using mul_le_mul_of_nonneg_left h₁ hC.le⟩

/-- Weight comparability is transitive. -/
theorem HasComparableWeights.trans {μ ν ρ : V → V → ℝ}
    (h₁ : HasComparableWeights μ ν) (h₂ : HasComparableWeights ν ρ) :
    HasComparableWeights μ ρ := by
  rcases h₁ with ⟨C₁, hC₁, hle₁⟩; rcases h₂ with ⟨C₂, hC₂, hle₂⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun x y ↦ ?_⟩
  rcases hle₁ x y with ⟨a₁, b₁⟩; rcases hle₂ x y with ⟨a₂, b₂⟩
  exact ⟨le_trans (le_trans (by rw [mul_inv, mul_comm C₁⁻¹, mul_assoc])
      (mul_le_mul_of_nonneg_left a₁ (inv_nonneg.mpr hC₂.le))) a₂,
    le_trans b₂ (le_trans (mul_le_mul_of_nonneg_left b₁ hC₂.le) (by ring_nf; rfl))⟩

/-- Comparable edge weights induce the exact same simple adjacency graph. -/
theorem HasComparableWeights.graphAdj_eq {μ ν : V → V → ℝ}
    (h : HasComparableWeights μ ν) : graphAdj μ = graphAdj ν := by
  rcases h with ⟨C, hC, hle⟩; ext x y; simp only [graphAdj_adj_iff]
  have hpos : ∀ a b, 0 < μ a b ↔ 0 < ν a b := fun a b ↦ by
    rcases hle a b with ⟨h₁, h₂⟩
    refine ⟨fun ha ↦ lt_of_lt_of_le (mul_pos (inv_pos.mpr hC) ha) h₁, fun hb ↦ ?_⟩
    by_contra hle0
    exact not_lt.mpr (le_trans h₂ (mul_nonpos_of_nonneg_of_nonpos hC.le (not_lt.mp hle0))) hb
  simp [hpos]

/-- Comparable edge weights induce identical combinatorial graph distances. -/
theorem HasComparableWeights.graphDist_eq {μ ν : V → V → ℝ}
    (h : HasComparableWeights μ ν) (x y : V) : graphDist μ x y = graphDist ν x y := by
  rw [graphDist_def, graphDist_def, h.graphAdj_eq]

/-- Comparable edge weights induce identical closed metric balls. -/
theorem HasComparableWeights.closedBall_eq {μ ν : V → V → ℝ}
    (h : HasComparableWeights μ ν) (x : V) (r : ℝ) :
    closedBall μ x r = closedBall ν x r := by ext y; simp [closedBall, h.graphDist_eq]

/-- Comparable edge weights yield comparable vertex weights with the same constant. -/
theorem HasComparableWeights.vertexWeight_le {μ ν : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hν : IsWeightedGraph ν) {C : ℝ}
    (hle : ∀ x y, C⁻¹ * μ x y ≤ ν x y ∧ ν x y ≤ C * μ x y) (x : V) :
    C⁻¹ * vertexWeight μ x ≤ vertexWeight ν x ∧
      vertexWeight ν x ≤ C * vertexWeight μ x := by
  refine ⟨?_, ?_⟩ <;> rw [vertexWeight_def, vertexWeight_def, ← tsum_mul_left]
  · exact ((hμ.summable x).mul_left C⁻¹).tsum_le_tsum (fun y ↦ (hle x y).1) (hν.summable x)
  · exact (hν.summable x).tsum_le_tsum (fun y ↦ (hle x y).2) ((hμ.summable x).mul_left C)

/-- Comparable edge weights yield comparable finite ball volumes with the same constant. -/
theorem HasComparableWeights.volumeBall_le {μ ν : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hν : IsWeightedGraph ν) {C : ℝ} (hC : 0 < C)
    (hle : ∀ x y, C⁻¹ * μ x y ≤ ν x y ∧ ν x y ≤ C * μ x y) {x : V} {r : ℝ}
    (hfin : (closedBall μ x r).Finite) :
    C⁻¹ * volumeBall μ x r ≤ volumeBall ν x r ∧
      volumeBall ν x r ≤ C * volumeBall μ x r := by
  have hball := HasComparableWeights.closedBall_eq ⟨C, hC, hle⟩ x r
  have hfinν : (closedBall ν x r).Finite := hball ▸ hfin
  have hset : hfin.toFinset = hfinν.toFinset := by ext y; simp [hball]
  rw [volumeBall_eq_sum_finset hfin, volumeBall_eq_sum_finset hfinν, ← hset,
    Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun y _ ↦ (HasComparableWeights.vertexWeight_le hμ hν hle y).1,
    Finset.sum_le_sum fun y _ ↦ (HasComparableWeights.vertexWeight_le hμ hν hle y).2⟩

/-- Uniform two-sided positive boundedness ($h \asymp 1$) of $h : V \to \mathbb{R}$. -/
@[expose] def HasBoundedRatio (h : V → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x, c₁ ≤ h x ∧ h x ≤ c₂

lemma hasBoundedRatio_def (h : V → ℝ) :
    HasBoundedRatio h = (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x, c₁ ≤ h x ∧ h x ≤ c₂) := rfl

lemma hasBoundedRatio_iff (h : V → ℝ) :
    HasBoundedRatio h ↔ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x, c₁ ≤ h x ∧ h x ≤ c₂ := Iff.rfl

/-- Every positive constant function satisfies `HasBoundedRatio`. -/
theorem hasBoundedRatio_const {c : ℝ} (hc : 0 < c) : HasBoundedRatio (fun _ : V ↦ c) :=
  ⟨c, c, hc, hc, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Every function satisfying `HasBoundedRatio` is everywhere strictly positive. -/
theorem HasBoundedRatio.pos {h : V → ℝ} (hh : HasBoundedRatio h) (x : V) : 0 < h x := by
  rcases hh with ⟨c₁, _, hc₁, _, hle⟩; exact lt_of_lt_of_le hc₁ (hle x).1

/-- Product of two functions satisfying `HasBoundedRatio` satisfies `HasBoundedRatio`. -/
theorem HasBoundedRatio.mul {h₁ h₂ : V → ℝ} (hh₁ : HasBoundedRatio h₁)
    (hh₂ : HasBoundedRatio h₂) : HasBoundedRatio (fun x ↦ h₁ x * h₂ x) := by
  rcases hh₁ with ⟨a₁, b₁, ha₁, hb₁, hle₁⟩; rcases hh₂ with ⟨a₂, b₂, ha₂, hb₂, hle₂⟩
  exact ⟨a₁ * a₂, b₁ * b₂, mul_pos ha₁ ha₂, mul_pos hb₁ hb₂, fun x ↦
    ⟨mul_le_mul (hle₁ x).1 (hle₂ x).1 ha₂.le (le_trans ha₁.le (hle₁ x).1),
      mul_le_mul (hle₁ x).2 (hle₂ x).2 (le_trans ha₂.le (hle₂ x).1) hb₁.le⟩⟩

/-- Pointwise reciprocal of a function satisfying `HasBoundedRatio` satisfies
`HasBoundedRatio`. -/
theorem HasBoundedRatio.inv {h : V → ℝ} (hh : HasBoundedRatio h) :
    HasBoundedRatio (fun x ↦ (h x)⁻¹) := by
  rcases hh with ⟨c₁, c₂, hc₁, hc₂, hle⟩
  refine ⟨c₂⁻¹, c₁⁻¹, inv_pos.mpr hc₂, inv_pos.mpr hc₁, fun x ↦ ?_⟩
  have hx : 0 < h x := lt_of_lt_of_le hc₁ (hle x).1
  exact ⟨(inv_le_inv₀ hc₂ hx).mpr (hle x).2, (inv_le_inv₀ hx hc₁).mpr (hle x).1⟩

/-- Pointwise square of a function satisfying `HasBoundedRatio` satisfies `HasBoundedRatio`. -/
theorem HasBoundedRatio.sq {h : V → ℝ} (hh : HasBoundedRatio h) :
    HasBoundedRatio (fun x ↦ (h x) ^ 2) := by
  have heq : (fun x ↦ (h x) ^ 2) = (fun x ↦ h x * h x) := funext fun x ↦ _root_.sq (h x)
  rw [heq]; exact hh.mul hh

/-- Japanese bracket $\langle x \rangle_o = 1 + d_\mu(o, x)$ relative to a basepoint $o \in V$. -/
noncomputable def japaneseBracket (μ : V → V → ℝ) (o x : V) : ℝ :=
  1 + (graphDist μ o x : ℝ)

lemma japaneseBracket_def (μ : V → V → ℝ) (o x : V) :
    japaneseBracket μ o x = 1 + (graphDist μ o x : ℝ) := by rfl

@[simp, grind =] lemma japaneseBracket_self (μ : V → V → ℝ) (o : V) :
    japaneseBracket μ o o = 1 := by simp [japaneseBracket_def]

/-- Lower bound $1 \le \langle x \rangle_o$ for the Japanese bracket. -/
theorem one_le_japaneseBracket (μ : V → V → ℝ) (o x : V) : 1 ≤ japaneseBracket μ o x := by
  rw [japaneseBracket_def]; linarith [Nat.cast_nonneg (α := ℝ) (graphDist μ o x)]

/-- Strict positivity $0 < \langle x \rangle_o$ of the Japanese bracket. -/
theorem japaneseBracket_pos (μ : V → V → ℝ) (o x : V) : 0 < japaneseBracket μ o x :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket μ o x)

end BasicGraph

/-! ### Section 2: Markov Kernel, Controlled Weights, Uniform Laziness, and Standing Hypotheses -/

section MarkovAndControlled
variable {V : Type*}

/-- One-step reversible Markov transition kernel $P_\mu(x, y) = \mu(x, y) / \mu(x)$. -/
noncomputable def markovKernel (μ : V → V → ℝ) (x y : V) : ℝ := μ x y / vertexWeight μ x

lemma markovKernel_def (μ : V → V → ℝ) (x y : V) :
    markovKernel μ x y = μ x y / vertexWeight μ x := by rfl

/-- Markov averaging operator $(P_\mu f)(x) = \sum_{y \in V} P_\mu(x, y) f(y)$. -/
noncomputable def markovOp (μ : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑' y : V, markovKernel μ x y * f y

lemma markovOp_def (μ : V → V → ℝ) (f : V → ℝ) (x : V) :
    markovOp μ f x = ∑' y : V, markovKernel μ x y * f y := by rfl

/-- Nonnegativity of $P_\mu(x, y)$ on any weighted graph. -/
theorem markovKernel_nonneg {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x y : V) :
    0 ≤ markovKernel μ x y := div_nonneg (hμ.nonneg x y) (hμ.vertexWeight_pos x).le

/-- Upper bound $P_\mu(x, y) \le 1$ on any weighted graph. -/
theorem markovKernel_le_one {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x y : V) :
    markovKernel μ x y ≤ 1 := (div_le_one (hμ.vertexWeight_pos x)).mpr (hμ.le_vertexWeight x y)

/-- Detailed balance identity $\mu(x) P_\mu(x, y) = \mu(y) P_\mu(y, x)$. -/
theorem markovKernel_detailed_balance {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x y : V) :
    vertexWeight μ x * markovKernel μ x y = vertexWeight μ y * markovKernel μ y x := by
  rw [markovKernel_def, markovKernel_def, mul_div_cancel₀ _ (hμ.vertexWeight_ne_zero x),
    mul_div_cancel₀ _ (hμ.vertexWeight_ne_zero y), hμ.symm x y]

/-- Each row of the Markov kernel is summable on a weighted graph. -/
theorem summable_markovKernel {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x : V) :
    Summable (markovKernel μ x) :=
  ((hμ.summable x).mul_right (vertexWeight μ x)⁻¹).congr fun _ ↦ by
    simp [markovKernel_def, div_eq_mul_inv]

/-- Row stochasticity of the Markov kernel: $\sum_{y \in V} P_\mu(x, y) = 1$. -/
theorem tsum_markovKernel_eq_one {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x : V) :
    ∑' y : V, markovKernel μ x y = 1 := by
  simp only [markovKernel_def, div_eq_mul_inv, tsum_mul_right]
  rw [← vertexWeight_def, mul_inv_cancel₀ (hμ.vertexWeight_ne_zero x)]

/-- The Markov averaging operator fixes constant functions: $(P_\mu c)(x) = c$. -/
theorem markovOp_const {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (c : ℝ) (x : V) :
    markovOp μ (fun _ ↦ c) x = c := by
  rw [markovOp_def, tsum_mul_right, tsum_markovKernel_eq_one hμ x, one_mul]

/-- Controlled weights ($p_0$-condition): there exists $C > 1$ such that
$P_\mu(x, y) \ge 1 / C$ for all adjacent vertices $x \sim_\mu y$. -/
@[expose] def HasControlledWeights (μ : V → V → ℝ) : Prop :=
  ∃ C : ℝ, 1 < C ∧ ∀ x y, (graphAdj μ).Adj x y → (1 / C) ≤ markovKernel μ x y

lemma hasControlledWeights_def (μ : V → V → ℝ) :
    HasControlledWeights μ =
      (∃ C : ℝ, 1 < C ∧ ∀ x y, (graphAdj μ).Adj x y → (1 / C) ≤ markovKernel μ x y) := rfl

lemma hasControlledWeights_iff (μ : V → V → ℝ) :
    HasControlledWeights μ ↔
      ∃ C : ℝ, 1 < C ∧ ∀ x y, (graphAdj μ).Adj x y → (1 / C) ≤ markovKernel μ x y := Iff.rfl

/-- Under controlled weights, every vertex has a finite neighborhood in `graphAdj μ`. -/
theorem finite_neighborSet_of_hasControlledWeights {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (x : V) : ((graphAdj μ).neighborSet x).Finite := by
  rcases hcw with ⟨C, hC, hbound⟩; by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ :=
    (Set.not_finite.mp hinf).exists_subset_card_eq (Nat.floor C + 1)
  have hle : ∑ y ∈ s, markovKernel μ x y ≤ 1 := by
    rw [← tsum_markovKernel_eq_one hμ x]
    exact (summable_markovKernel hμ x).sum_le_tsum s fun y _ ↦ markovKernel_nonneg hμ x y
  have hge : (s.card : ℝ) * (1 / C) ≤ ∑ y ∈ s, markovKernel μ x y := by
    simpa using Finset.sum_le_sum fun y hy ↦ hbound x y (hs_sub hy)
  have h1 : 1 < (s.card : ℝ) * (1 / C) := by
    rw [mul_one_div, one_lt_div (lt_trans zero_lt_one hC), hs_card, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one C
  linarith

/-- Under controlled weights, $\{y \in V : \mu(x, y) \neq 0\}$ is finite for every $x \in V$. -/
theorem finite_support_row_of_hasControlledWeights {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (x : V) : {y : V | μ x y ≠ 0}.Finite := by
  refine ((finite_neighborSet_of_hasControlledWeights hμ hcw x).insert x).subset fun y hy ↦ ?_
  by_cases hxy : x = y
  · rw [← hxy]; exact Set.mem_insert x _
  · exact Set.mem_insert_of_mem x <|
      (hμ.graphAdj_adj_iff x y).mpr ⟨hxy, lt_of_le_of_ne (hμ.nonneg x y) (Ne.symm hy)⟩

/-- Under controlled weights, $\{y \in V : P_\mu(x, y) \neq 0\}$ is finite for every $x \in V$. -/
theorem finite_support_markovKernel_of_hasControlledWeights {μ : V → V → ℝ}
    (hμ : IsWeightedGraph μ) (hcw : HasControlledWeights μ) (x : V) :
    {y : V | markovKernel μ x y ≠ 0}.Finite :=
  (finite_support_row_of_hasControlledWeights hμ hcw x).subset fun _ hy h0 ↦
    hy (by simp [markovKernel_def, h0])

/-- Under controlled weights, $y \mapsto P_\mu(x, y) f(y)$ is summable for every
$f : V \to \mathbb{R}$. -/
theorem summable_markovKernel_mul {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (f : V → ℝ) (x : V) :
    Summable (fun y : V ↦ markovKernel μ x y * f y) :=
  summable_of_hasFiniteSupport <|
    (finite_support_markovKernel_of_hasControlledWeights hμ hcw x).subset
      fun _ hy ↦ left_ne_zero_of_mul hy

private lemma finite_dist_le_nat {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (hconn : (graphAdj μ).Connected) (x : V) :
    ∀ n : ℕ, {y : V | graphDist μ x y ≤ n}.Finite
  | 0 => (Set.finite_singleton x).subset fun _ hy ↦
      ((graphDist_eq_zero_iff hconn).mp (Nat.le_zero.mp hy)).symm
  | n + 1 => by
    have ih := finite_dist_le_nat hμ hcw hconn x n
    refine (ih.union (ih.biUnion fun z _ ↦
      finite_neighborSet_of_hasControlledWeights hμ hcw z)).subset fun y hy ↦ ?_
    simp only [Set.mem_ofPred_eq] at hy
    by_cases hle : graphDist μ x y ≤ n
    · exact Set.mem_union_left _ hle
    · right
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
      have hp_rev : p.reverse.length = n + 1 := by
        rw [SimpleGraph.Walk.length_reverse, hp, ← graphDist_def]; omega
      cases hq : p.reverse with
      | nil => rw [hq] at hp_rev; simp at hp_rev
      | @cons _ z _ hadj q =>
        refine Set.mem_biUnion ?_ hadj.symm
        change graphDist μ x z ≤ n
        have hq_len : q.length = n := by rw [hq, SimpleGraph.Walk.length_cons] at hp_rev; omega
        have hd : graphDist μ z x ≤ q.length := SimpleGraph.dist_le q
        rw [graphDist_comm] at hd; omega

/-- On a connected weighted graph with controlled weights, every closed metric ball $B_\mu(x, r)$
is finite. -/
theorem finite_closedBall {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (hconn : (graphAdj μ).Connected) (x : V) (r : ℝ) :
    (closedBall μ x r).Finite :=
  (finite_dist_le_nat hμ hcw hconn x (Nat.floor (max r 0))).subset fun _ hy ↦
    Nat.le_floor (le_trans hy (le_max_left r 0))

/-- Strict positivity $V_\mu(x, r) > 0$ for $r \ge 0$ on any connected weighted graph with
controlled weights. -/
theorem volumeBall_pos {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (hconn : (graphAdj μ).Connected) (x : V) {r : ℝ}
    (hr : 0 ≤ r) : 0 < volumeBall μ x r :=
  volumeBall_pos_of_finite hμ hr (finite_closedBall hμ hcw hconn x r)

/-- Under controlled weights, the exterior boundary of any finite vertex subset is finite. -/
theorem finite_extBoundary_of_finite {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) {Ω : Set V} (hΩ : Ω.Finite) : (extBoundary μ Ω).Finite :=
  (hΩ.biUnion fun z _ ↦ finite_neighborSet_of_hasControlledWeights hμ hcw z).subset
    fun _ ⟨_, _, hy, hadj⟩ ↦ Set.mem_biUnion hy hadj.symm

/-- Every connected weighted graph with controlled weights has a countable vertex set. -/
theorem countable_of_connected_hasControlledWeights {μ : V → V → ℝ}
    (hμ : IsWeightedGraph μ) (hcw : HasControlledWeights μ) (hconn : (graphAdj μ).Connected) :
    Countable V := by
  obtain ⟨x₀⟩ := hconn.nonempty
  have huniv : (Set.univ : Set V) = ⋃ n : ℕ, {y : V | graphDist μ x₀ y ≤ n} := by
    ext y; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨graphDist μ x₀ y, le_rfl⟩
  rw [← Set.countable_univ_iff, huniv]
  exact Set.countable_iUnion fun n ↦ (finite_dist_le_nat hμ hcw hconn x₀ n).countable

/-- Uniform laziness: there exists $c > 0$ such that $P_\mu(x, x) \ge c$ for all $x \in V$. -/
@[expose] def IsUniformlyLazy (μ : V → V → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ markovKernel μ x x

lemma isUniformlyLazy_def (μ : V → V → ℝ) :
    IsUniformlyLazy μ = ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ markovKernel μ x x := rfl

lemma isUniformlyLazy_iff (μ : V → V → ℝ) :
    IsUniformlyLazy μ ↔ ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ markovKernel μ x x := Iff.rfl

/-- Standard weighted graph: weighted graph on an infinite vertex set whose simple adjacency
graph is connected and whose kernel has controlled weights and uniform laziness. -/
@[expose] def IsStandardWeightedGraph (μ : V → V → ℝ) : Prop :=
  IsWeightedGraph μ ∧ Infinite V ∧ (graphAdj μ).Connected ∧
    HasControlledWeights μ ∧ IsUniformlyLazy μ

lemma isStandardWeightedGraph_def (μ : V → V → ℝ) :
    IsStandardWeightedGraph μ = (IsWeightedGraph μ ∧ Infinite V ∧
      (graphAdj μ).Connected ∧ HasControlledWeights μ ∧ IsUniformlyLazy μ) := rfl

lemma isStandardWeightedGraph_iff (μ : V → V → ℝ) :
    IsStandardWeightedGraph μ ↔ IsWeightedGraph μ ∧ Infinite V ∧
      (graphAdj μ).Connected ∧ HasControlledWeights μ ∧ IsUniformlyLazy μ := Iff.rfl

/-- Projection from `IsStandardWeightedGraph` to `IsWeightedGraph`. -/
theorem IsStandardWeightedGraph.isWeightedGraph {μ : V → V → ℝ}
    (h : IsStandardWeightedGraph μ) : IsWeightedGraph μ := h.1

/-- Projection from `IsStandardWeightedGraph` to `Infinite V`. -/
theorem IsStandardWeightedGraph.infinite {μ : V → V → ℝ}
    (h : IsStandardWeightedGraph μ) : Infinite V := h.2.1

/-- Projection from `IsStandardWeightedGraph` to `(graphAdj μ).Connected`. -/
theorem IsStandardWeightedGraph.connected {μ : V → V → ℝ}
    (h : IsStandardWeightedGraph μ) : (graphAdj μ).Connected := h.2.2.1

/-- Projection from `IsStandardWeightedGraph` to `HasControlledWeights`. -/
theorem IsStandardWeightedGraph.hasControlledWeights {μ : V → V → ℝ}
    (h : IsStandardWeightedGraph μ) : HasControlledWeights μ := h.2.2.2.1

/-- Projection from `IsStandardWeightedGraph` to `IsUniformlyLazy`. -/
theorem IsStandardWeightedGraph.isUniformlyLazy {μ : V → V → ℝ}
    (h : IsStandardWeightedGraph μ) : IsUniformlyLazy μ := h.2.2.2.2

/-- Nonemptiness of the vertex type on a standard weighted graph. -/
theorem IsStandardWeightedGraph.nonempty {μ : V → V → ℝ}
    (h : IsStandardWeightedGraph μ) : Nonempty V := h.connected.nonempty

/-- Countability of the vertex type on a standard weighted graph. -/
theorem IsStandardWeightedGraph.countable {μ : V → V → ℝ}
    (h : IsStandardWeightedGraph μ) : Countable V :=
  countable_of_connected_hasControlledWeights h.isWeightedGraph h.hasControlledWeights h.connected

/-- Finiteness of closed metric balls on a standard weighted graph. -/
theorem IsStandardWeightedGraph.finite_closedBall {μ : V → V → ℝ}
    (h : IsStandardWeightedGraph μ) (x : V) (r : ℝ) : (closedBall μ x r).Finite :=
  WeightedGraphWalk.finite_closedBall h.isWeightedGraph h.hasControlledWeights h.connected x r

/-- Finite row support on a standard weighted graph. -/
theorem IsStandardWeightedGraph.finite_support_row {μ : V → V → ℝ}
    (h : IsStandardWeightedGraph μ) (x : V) : {y : V | μ x y ≠ 0}.Finite :=
  finite_support_row_of_hasControlledWeights h.isWeightedGraph h.hasControlledWeights x

/-- Markov kernel rows sum to $1$ on a standard weighted graph. -/
theorem IsStandardWeightedGraph.tsum_markovKernel_eq_one {μ : V → V → ℝ}
    (h : IsStandardWeightedGraph μ) (x : V) : ∑' y : V, markovKernel μ x y = 1 :=
  WeightedGraphWalk.tsum_markovKernel_eq_one h.isWeightedGraph x

/-- On any standard weighted graph, $V_\mu(x, r) > 0$ for all $r \ge 0$. -/
theorem IsStandardWeightedGraph.volumeBall_pos {μ : V → V → ℝ}
    (h : IsStandardWeightedGraph μ) (x : V) {r : ℝ} (hr : 0 ≤ r) : 0 < volumeBall μ x r :=
  volumeBall_pos_of_finite h.isWeightedGraph hr (h.finite_closedBall x r)

/-- Any symmetric edge weight $\nu$ comparable to a standard weighted graph weight $\mu$ also
defines a standard weighted graph. -/
theorem isStandardWeightedGraph_of_hasComparableWeights {μ ν : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) (hν_symm : ∀ x y, ν x y = ν y x)
    (hcomp : HasComparableWeights μ ν) : IsStandardWeightedGraph ν := by
  have hμ := hstd.isWeightedGraph
  rcases hcomp with ⟨C, hC, hle⟩
  have hν_nonneg : ∀ x y, 0 ≤ ν x y := fun x y ↦
    le_trans (mul_nonneg (inv_nonneg.mpr hC.le) (hμ.nonneg x y)) (hle x y).1
  have hν_summ : ∀ x, Summable (ν x) := fun x ↦
    Summable.of_nonneg_of_le (hν_nonneg x) (fun y ↦ (hle x y).2) ((hμ.summable x).mul_left C)
  have hν_pos : ∀ x, 0 < ∑' y, ν x y := fun x ↦ by
    have h1 : C⁻¹ * vertexWeight μ x ≤ ∑' y, ν x y := by
      rw [vertexWeight_def, ← tsum_mul_left]
      exact ((hμ.summable x).mul_left C⁻¹).tsum_le_tsum (fun y ↦ (hle x y).1) (hν_summ x)
    exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hC) (hμ.vertexWeight_pos x)) h1
  have hν : IsWeightedGraph ν := ⟨hν_nonneg, hν_symm, hν_summ, hν_pos⟩
  have hvw_le : ∀ x, vertexWeight ν x ≤ C * vertexWeight μ x := fun x ↦
    (HasComparableWeights.vertexWeight_le hμ hν hle x).2
  have hmk_ge : ∀ x y, (C ^ 2)⁻¹ * markovKernel μ x y ≤ markovKernel ν x y := fun x y ↦ by
    rw [markovKernel_def, markovKernel_def]
    have hμpos := hμ.vertexWeight_pos x; have hνpos := hν.vertexWeight_pos x
    calc (C ^ 2)⁻¹ * (μ x y / vertexWeight μ x)
        = (C⁻¹ * μ x y) / (C * vertexWeight μ x) := by field_simp [hC.ne', hμpos.ne']
      _ ≤ ν x y / (C * vertexWeight μ x) :=
          div_le_div_of_nonneg_right (hle x y).1 (mul_nonneg hC.le hμpos.le)
      _ ≤ ν x y / vertexWeight ν x :=
          div_le_div_of_nonneg_left (hν_nonneg x y) hνpos (hvw_le x)
  have hadj : graphAdj μ = graphAdj ν := HasComparableWeights.graphAdj_eq ⟨C, hC, hle⟩
  refine ⟨hν, hstd.infinite, hadj ▸ hstd.connected, ?_, ?_⟩
  · rcases hstd.hasControlledWeights with ⟨C₀, hC₀, hcw⟩
    have hC₀pos : 0 < C₀ := lt_trans zero_lt_one hC₀
    refine ⟨max (C₀ * C ^ 2) 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun x y hxy ↦ ?_⟩
    calc 1 / max (C₀ * C ^ 2) 2
        ≤ 1 / (C₀ * C ^ 2) := one_div_le_one_div_of_le (by positivity) (le_max_left _ _)
      _ = (C ^ 2)⁻¹ * (1 / C₀) := by field_simp [hC.ne', hC₀pos.ne']
      _ ≤ (C ^ 2)⁻¹ * markovKernel μ x y :=
          mul_le_mul_of_nonneg_left (hcw x y (hadj ▸ hxy)) (by positivity)
      _ ≤ markovKernel ν x y := hmk_ge x y
  · rcases hstd.isUniformlyLazy with ⟨c, hc, hlazy⟩
    refine ⟨(C ^ 2)⁻¹ * c, by positivity, fun x ↦ ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_left (hlazy x) (by positivity)) (hmk_ge x x)

end MarkovAndControlled

/-! ### Section 3: Iterated Markov Kernels, Reversible Heat Kernel, and Discrete Laplacian -/

section IteratedKernelsAndLaplacian
variable {V : Type*}

/-- $n$-step Markov transition probability $P_\mu^n(x, y)$, defined recursively by
$P_\mu^0(x, y) = \mathbf{1}_{\{x = y\}}$ and
$P_\mu^{n+1}(x, y) = \sum_{z \in V} P_\mu^n(x, z) P_\mu(z, y)$. -/
noncomputable def markovKernelPow (μ : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, y => by classical exact if x = y then 1 else 0
  | n + 1, x, y => ∑' z : V, markovKernelPow μ n x z * markovKernel μ z y

lemma markovKernelPow_zero (μ : V → V → ℝ) (x y : V) :
    markovKernelPow μ 0 x y = (by classical exact if x = y then 1 else 0) := by rfl

lemma markovKernelPow_succ (μ : V → V → ℝ) (n : ℕ) (x y : V) :
    markovKernelPow μ (n + 1) x y =
      ∑' z : V, markovKernelPow μ n x z * markovKernel μ z y := by rfl

@[simp, grind =] lemma markovKernelPow_zero_self (μ : V → V → ℝ) (x : V) :
    markovKernelPow μ 0 x x = 1 := by classical simp [markovKernelPow_zero]

/-- Zero-step transition probability vanishes off the diagonal. -/
theorem markovKernelPow_zero_of_ne (μ : V → V → ℝ) {x y : V} (h : x ≠ y) :
    markovKernelPow μ 0 x y = 0 := by classical simp [markovKernelPow_zero, h]

@[simp, grind =] lemma markovKernelPow_one (μ : V → V → ℝ) (x y : V) :
    markovKernelPow μ 1 x y = markovKernel μ x y := by
  classical
  have hterm : (fun z : V ↦ markovKernelPow μ 0 x z * markovKernel μ z y) =
      fun z : V ↦ if x = z then markovKernel μ z y else 0 := by
    ext z; by_cases h : x = z <;> simp [h, markovKernelPow_zero_of_ne]
  rw [markovKernelPow_succ, hterm, tsum_ite_eq']

/-- Nonnegativity of $P_\mu^n(x, y)$ on any weighted graph. -/
theorem markovKernelPow_nonneg {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (n : ℕ) (x y : V) :
    0 ≤ markovKernelPow μ n x y := by
  induction n generalizing x y with
  | zero => by_cases h : x = y; · subst h; simp
            · rw [markovKernelPow_zero_of_ne μ h]
  | succ n ih => exact tsum_nonneg fun z ↦ mul_nonneg (ih x z) (markovKernel_nonneg hμ z y)

/-- Under controlled weights, each row of $P_\mu^n$ has finite support. -/
theorem finite_support_markovKernelPow {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (n : ℕ) (x : V) :
    {y : V | markovKernelPow μ n x y ≠ 0}.Finite := by
  induction n generalizing x with
  | zero =>
    exact (Set.finite_singleton x).subset fun _ hy ↦ by
      by_contra hne; exact hy (markovKernelPow_zero_of_ne μ (Ne.symm hne))
  | succ n ih =>
    refine ((ih x).biUnion fun z _ ↦
      finite_support_markovKernel_of_hasControlledWeights hμ hcw z).subset fun y hy ↦ ?_
    simp only [Set.mem_ofPred_eq, markovKernelPow_succ] at hy
    by_contra hnot; refine hy ?_
    have hzero : ∀ z : V, markovKernelPow μ n x z * markovKernel μ z y = 0 := fun z ↦ by
      by_cases hz : markovKernelPow μ n x z = 0
      · simp [hz]
      · exact mul_eq_zero_of_right _ (by by_contra hne; exact hnot (Set.mem_biUnion hz hne))
    simp [hzero]

/-- Under controlled weights, $z \mapsto P_\mu^n(x, z) g(z)$ is summable for every
$g : V \to \mathbb{R}$. -/
theorem summable_markovKernelPow_mul {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (n : ℕ) (x : V) (g : V → ℝ) :
    Summable (fun z : V ↦ markovKernelPow μ n x z * g z) :=
  summable_of_hasFiniteSupport <|
    (finite_support_markovKernelPow hμ hcw n x).subset fun _ hz ↦ left_ne_zero_of_mul hz

/-- Chapman–Kolmogorov identity:
$P_\mu^{m+n}(x, y) = \sum_{z \in V} P_\mu^m(x, z) P_\mu^n(z, y)$. -/
theorem markovKernelPow_add {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (m n : ℕ) (x y : V) :
    markovKernelPow μ (m + n) x y =
      ∑' z : V, markovKernelPow μ m x z * markovKernelPow μ n z y := by
  induction n generalizing x y with
  | zero =>
    classical
    have hterm : (fun z : V ↦ markovKernelPow μ m x z * markovKernelPow μ 0 z y) =
        fun z : V ↦ if z = y then markovKernelPow μ m x z else 0 := by
      ext z; by_cases h : z = y <;> simp [h, markovKernelPow_zero_of_ne]
    rw [Nat.add_zero, hterm, tsum_ite_eq]
  | succ n ih =>
    rw [← Nat.add_assoc, markovKernelPow_succ]; simp_rw [ih x]
    have hS_fin := finite_support_markovKernelPow hμ hcw m x
    let S := hS_fin.toFinset
    have hT_fin : (⋃ z ∈ S, {w : V | markovKernelPow μ n z w ≠ 0}).Finite :=
      S.finite_toSet.biUnion fun z _ ↦ finite_support_markovKernelPow hμ hcw n z
    let T := hT_fin.toFinset
    have hS0 : ∀ z ∉ S, markovKernelPow μ m x z = 0 := fun z hz ↦ by
      by_contra hne; exact hz (hS_fin.mem_toFinset.mpr hne)
    have hT0 : ∀ z ∈ S, ∀ w ∉ T, markovKernelPow μ n z w = 0 := fun z hz w hw ↦ by
      by_contra hne; exact hw (hT_fin.mem_toFinset.mpr (Set.mem_biUnion hz hne))
    have h_inner : ∀ w,
        (∑' z : V, markovKernelPow μ m x z * markovKernelPow μ n z w) * markovKernel μ w y =
          ∑ z ∈ S, markovKernelPow μ m x z *
            (markovKernelPow μ n z w * markovKernel μ w y) := fun w ↦ by
      rw [tsum_eq_sum (s := S) (fun z hz ↦ by simp [hS0 z hz]), Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    simp_rw [h_inner]
    rw [tsum_eq_sum (s := T) (fun w hw ↦ Finset.sum_eq_zero fun z hz ↦ by simp [hT0 z hz w hw]),
      Finset.sum_comm, tsum_eq_sum (s := S) (fun z hz ↦ by simp [hS0 z hz])]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [← Finset.mul_sum, markovKernelPow_succ,
      tsum_eq_sum (s := T) (fun w hw ↦ by simp [hT0 z hz w hw])]

/-- Left-step recursion $P_\mu^{n+1}(x, y) = \sum_{z \in V} P_\mu(x, z) P_\mu^n(z, y)$. -/
theorem markovKernelPow_succ_left {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (n : ℕ) (x y : V) :
    markovKernelPow μ (n + 1) x y =
      ∑' z : V, markovKernel μ x z * markovKernelPow μ n z y := by
  have h := markovKernelPow_add hμ hcw 1 n x y
  rw [Nat.add_comm 1 n] at h; simpa only [markovKernelPow_one] using h

/-- Detailed balance for the $n$-step transition kernel:
$\mu(x) P_\mu^n(x, y) = \mu(y) P_\mu^n(y, x)$. -/
theorem markovKernelPow_detailed_balance {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (n : ℕ) (x y : V) :
    vertexWeight μ x * markovKernelPow μ n x y =
      vertexWeight μ y * markovKernelPow μ n y x := by
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [markovKernelPow_zero_of_ne μ hxy, markovKernelPow_zero_of_ne μ (Ne.symm hxy)]; simp
  | succ n ih =>
    rw [markovKernelPow_succ, markovKernelPow_succ_left hμ hcw n y x,
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun z ↦ ?_
    calc vertexWeight μ x * (markovKernelPow μ n x z * markovKernel μ z y)
        = (vertexWeight μ x * markovKernelPow μ n x z) * markovKernel μ z y := by ring
      _ = (vertexWeight μ z * markovKernel μ z y) * markovKernelPow μ n z x := by
          rw [ih x z]; ring
      _ = vertexWeight μ y * (markovKernel μ y z * markovKernelPow μ n z x) := by
          rw [markovKernel_detailed_balance hμ z y]; ring

private lemma markovKernelPow_pos_of_walk {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) :
    ∀ {x y : V} (p : (graphAdj μ).Walk x y), 0 < markovKernelPow μ p.length x y
  | _, _, .nil => by simp
  | x, y, .cons (v := z) hadj q => by
    rw [SimpleGraph.Walk.length_cons, markovKernelPow_succ_left hμ hcw q.length x y]
    have hxz : 0 < markovKernel μ x z :=
      div_pos ((hμ.graphAdj_adj_iff x z).mp hadj).2 (hμ.vertexWeight_pos x)
    exact lt_of_lt_of_le (mul_pos hxz (markovKernelPow_pos_of_walk hμ hcw q))
      ((summable_markovKernel_mul hμ hcw _ x).le_tsum z fun w _ ↦
        mul_nonneg (markovKernel_nonneg hμ x w) (markovKernelPow_nonneg hμ q.length w y))

private lemma markovKernelPow_pos_self {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (hlazy : IsUniformlyLazy μ) (x : V) :
    ∀ k : ℕ, 0 < markovKernelPow μ k x x
  | 0 => by simp
  | k + 1 => by
    rcases hlazy with ⟨c, hc, hbound⟩; rw [markovKernelPow_succ]
    exact lt_of_lt_of_le (mul_pos (markovKernelPow_pos_self hμ hcw ⟨c, hc, hbound⟩ x k)
        (lt_of_lt_of_le hc (hbound x)))
      ((summable_markovKernelPow_mul hμ hcw k x _).le_tsum x fun z _ ↦
        mul_nonneg (markovKernelPow_nonneg hμ k x z) (markovKernel_nonneg hμ z x))

/-- Strict positivity of $P_\mu^n(x, y)$ inside the light cone $d_\mu(x, y) \le n$ on any
connected uniformly lazy weighted graph with controlled weights. -/
theorem markovKernelPow_pos_of_dist_le {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (hconn : (graphAdj μ).Connected)
    (hlazy : IsUniformlyLazy μ) {x y : V} {n : ℕ} (hn : graphDist μ x y ≤ n) :
    0 < markovKernelPow μ n x y := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  rw [← graphDist_def] at hp
  have hsplit : n = p.length + (n - p.length) := by omega
  rw [hsplit, markovKernelPow_add hμ hcw p.length (n - p.length) x y]
  exact lt_of_lt_of_le (mul_pos (markovKernelPow_pos_of_walk hμ hcw p)
      (markovKernelPow_pos_self hμ hcw hlazy y (n - p.length)))
    ((summable_markovKernelPow_mul hμ hcw p.length x _).le_tsum y fun z _ ↦
      mul_nonneg (markovKernelPow_nonneg hμ p.length x z)
        (markovKernelPow_nonneg hμ (n - p.length) z y))

/-- Row stochasticity of the $n$-step transition kernel: $\sum_{y \in V} P_\mu^n(x, y) = 1$. -/
theorem markovKernelPow_tsum_eq_one {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (n : ℕ) (x : V) :
    ∑' y : V, markovKernelPow μ n x y = 1 := by
  induction n with
  | zero =>
    classical
    have hterm : (fun y : V ↦ markovKernelPow μ 0 x y) =
        fun y : V ↦ if x = y then 1 else 0 := by
      ext y; by_cases h : x = y <;> simp [h, markovKernelPow_zero_of_ne]
    rw [hterm, tsum_ite_eq']
  | succ n ih =>
    have hS_fin := finite_support_markovKernelPow hμ hcw n x
    let S := hS_fin.toFinset
    have hT_fin : (⋃ z ∈ S, {y : V | markovKernel μ z y ≠ 0}).Finite :=
      S.finite_toSet.biUnion fun z _ ↦
        finite_support_markovKernel_of_hasControlledWeights hμ hcw z
    let T := hT_fin.toFinset
    have hS0 : ∀ z ∉ S, markovKernelPow μ n x z = 0 := fun z hz ↦ by
      by_contra hne; exact hz (hS_fin.mem_toFinset.mpr hne)
    have hT0 : ∀ z ∈ S, ∀ y ∉ T, markovKernel μ z y = 0 := fun z hz y hy ↦ by
      by_contra hne; exact hy (hT_fin.mem_toFinset.mpr (Set.mem_biUnion hz hne))
    have h_row : ∀ y, markovKernelPow μ (n + 1) x y =
        ∑ z ∈ S, markovKernelPow μ n x z * markovKernel μ z y := fun y ↦ by
      rw [markovKernelPow_succ, tsum_eq_sum (s := S) (fun z hz ↦ by simp [hS0 z hz])]
    simp_rw [h_row]
    rw [tsum_eq_sum (s := T) (fun y hy ↦ Finset.sum_eq_zero fun z hz ↦ by simp [hT0 z hz y hy]),
      Finset.sum_comm]
    have hinner : ∀ z ∈ S, ∑ y ∈ T, markovKernelPow μ n x z * markovKernel μ z y =
        markovKernelPow μ n x z := fun z hz ↦ by
      have hT_sum : ∑ y ∈ T, markovKernel μ z y = ∑' y : V, markovKernel μ z y :=
        (tsum_eq_sum (s := T) (fun y hy ↦ hT0 z hz y hy)).symm
      rw [← Finset.mul_sum, hT_sum, tsum_markovKernel_eq_one hμ z, mul_one]
    rw [Finset.sum_congr rfl hinner, ← tsum_eq_toFinset_sum hS_fin, ih]

/-- Finite propagation speed of the $n$-step Markov kernel: if $n < d_\mu(x, y)$, then
$P_\mu^n(x, y) = 0$. -/
theorem markovKernelPow_eq_zero_of_lt_graphDist {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hconn : (graphAdj μ).Connected) (n : ℕ) (x y : V) (hlt : n < graphDist μ x y) :
    markovKernelPow μ n x y = 0 := by
  induction n generalizing x y with
  | zero => exact markovKernelPow_zero_of_ne μ (by rintro rfl; simp at hlt)
  | succ n ih =>
    rw [markovKernelPow_succ]
    have hzero : ∀ z : V, markovKernelPow μ n x z * markovKernel μ z y = 0 := fun z ↦ by
      by_cases hzy : z = y
      · subst hzy; rw [ih x z (by omega), zero_mul]
      · by_cases hadj : (graphAdj μ).Adj z y
        · have htri := graphDist_triangle hconn x z y
          have hdzy : graphDist μ z y = 1 := (graphDist_eq_one_iff μ z y).mpr hadj
          rw [ih x z (by omega), zero_mul]
        · have hμ0 : μ z y = 0 := by
            by_contra hne
            exact hadj ((hμ.graphAdj_adj_iff z y).mpr
              ⟨hzy, lt_of_le_of_ne (hμ.nonneg z y) (Ne.symm hne)⟩)
          rw [markovKernel_def, hμ0, zero_div, mul_zero]
    simp [hzero]

/-- Reversible discrete-time heat kernel $p_\mu(x, y, n) = P_\mu^n(x, y) / \mu(y)$. -/
noncomputable def heatKernel (μ : V → V → ℝ) (x y : V) (n : ℕ) : ℝ :=
  markovKernelPow μ n x y / vertexWeight μ y

lemma heatKernel_def (μ : V → V → ℝ) (x y : V) (n : ℕ) :
    heatKernel μ x y n = markovKernelPow μ n x y / vertexWeight μ y := by rfl

/-- Nonnegativity of the heat kernel $p_\mu(x, y, n)$ on any weighted graph. -/
theorem heatKernel_nonneg {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x y : V) (n : ℕ) :
    0 ≤ heatKernel μ x y n :=
  div_nonneg (markovKernelPow_nonneg hμ n x y) (hμ.vertexWeight_pos y).le

/-- Symmetry of the reversible heat kernel: $p_\mu(x, y, n) = p_\mu(y, x, n)$. -/
theorem heatKernel_symm {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (x y : V) (n : ℕ) :
    heatKernel μ x y n = heatKernel μ y x n := by
  rw [heatKernel_def, heatKernel_def,
    div_eq_div_iff (hμ.vertexWeight_ne_zero y) (hμ.vertexWeight_ne_zero x),
    mul_comm (markovKernelPow μ n x y), mul_comm (markovKernelPow μ n y x)]
  exact markovKernelPow_detailed_balance hμ hcw n x y

@[simp, grind =] lemma heatKernel_zero_self (μ : V → V → ℝ) (x : V) :
    heatKernel μ x x 0 = (vertexWeight μ x)⁻¹ := by simp [heatKernel_def, one_div]

/-- Off-diagonal initial heat kernel $p_\mu(x, y, 0) = 0$ for $x \neq y$. -/
theorem heatKernel_zero_of_ne (μ : V → V → ℝ) {x y : V} (h : x ≠ y) :
    heatKernel μ x y 0 = 0 := by simp [heatKernel_def, markovKernelPow_zero_of_ne μ h]

/-- Strict positivity of $p_\mu(x, y, n)$ inside the light cone $d_\mu(x, y) \le n$ on any
connected uniformly lazy weighted graph with controlled weights. -/
theorem heatKernel_pos_of_dist_le {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (hconn : (graphAdj μ).Connected)
    (hlazy : IsUniformlyLazy μ) {x y : V} {n : ℕ} (hn : graphDist μ x y ≤ n) :
    0 < heatKernel μ x y n :=
  div_pos (markovKernelPow_pos_of_dist_le hμ hcw hconn hlazy hn) (hμ.vertexWeight_pos y)

/-- Finite propagation speed of the heat kernel: if $n < d_\mu(x, y)$, then
$p_\mu(x, y, n) = 0$. -/
theorem heatKernel_eq_zero_of_lt_graphDist {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hconn : (graphAdj μ).Connected) (x y : V) {n : ℕ} (hlt : n < graphDist μ x y) :
    heatKernel μ x y n = 0 := by
  rw [heatKernel_def, markovKernelPow_eq_zero_of_lt_graphDist hμ hconn n x y hlt, zero_div]

/-- Discrete Laplacian $(\Delta_\mu f)(x) = f(x) - (P_\mu f)(x)$ (nonnegative-definite
convention $I - P_\mu$). -/
noncomputable def laplacian (μ : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  f x - markovOp μ f x

lemma laplacian_def (μ : V → V → ℝ) (f : V → ℝ) (x : V) :
    laplacian μ f x = f x - markovOp μ f x := by rfl

/-- The discrete Laplacian annihilates constant functions: $(\Delta_\mu c)(x) = 0$. -/
theorem laplacian_const {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (c : ℝ) (x : V) :
    laplacian μ (fun _ ↦ c) x = 0 := by
  rw [laplacian_def, markovOp_const hμ c x, sub_self]

/-- Additivity of the discrete Laplacian under controlled weights. -/
theorem laplacian_add {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (f g : V → ℝ) (x : V) :
    laplacian μ (fun y ↦ f y + g y) x = laplacian μ f x + laplacian μ g x := by
  simp only [laplacian_def, markovOp_def, mul_add]
  rw [(summable_markovKernel_mul hμ hcw f x).tsum_add (summable_markovKernel_mul hμ hcw g x)]
  ring

/-- Scalar homogeneity of the discrete Laplacian under controlled weights. -/
theorem laplacian_smul {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (c : ℝ) (f : V → ℝ) (x : V) :
    laplacian μ (fun y ↦ c * f y) x = c * laplacian μ f x := by
  have hsumm := summable_markovKernel_mul hμ hcw f x
  simp only [laplacian_def, markovOp_def]
  have hmul : (fun y : V ↦ markovKernel μ x y * (c * f y)) =
      fun y : V ↦ c * (markovKernel μ x y * f y) := by ext y; ring
  rw [hmul, hsumm.tsum_mul_left]; ring

/-- Subtraction linearity of the discrete Laplacian under controlled weights. -/
theorem laplacian_sub {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (f g : V → ℝ) (x : V) :
    laplacian μ (fun y ↦ f y - g y) x = laplacian μ f x - laplacian μ g x := by
  have heq : (fun y ↦ f y - g y) = fun y ↦ f y + (-1) * g y := by ext y; ring
  rw [heq, laplacian_add hμ hcw, laplacian_smul hμ hcw]; ring

/-- Discrete heat equation for $p_\mu$:
$(\Delta_\mu p_\mu(\cdot, y, n))(x) = p_\mu(x, y, n) - p_\mu(x, y, n + 1)$. -/
theorem laplacian_heatKernel {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (x y : V) (n : ℕ) :
    laplacian μ (fun z ↦ heatKernel μ z y n) x =
      heatKernel μ x y n - heatKernel μ x y (n + 1) := by
  rw [laplacian_def, markovOp_def]; congr 1
  simp only [heatKernel_def, div_eq_mul_inv]
  have hmul : (fun z : V ↦ markovKernel μ x z *
      (markovKernelPow μ n z y * (vertexWeight μ y)⁻¹)) =
      fun z : V ↦ (markovKernel μ x z * markovKernelPow μ n z y) *
        (vertexWeight μ y)⁻¹ := by ext z; ring
  rw [hmul, tsum_mul_right, ← markovKernelPow_succ_left hμ hcw n x y]

end IteratedKernelsAndLaplacian

/-! ### Section 4: Green Functions and Transience -/

section GreenAndTransience
variable {V : Type*}

/-- Green function $G_\mu(x, y) = \sum_{n = 0}^\infty p_\mu(x, y, n)$ of the reversible random
walk. -/
noncomputable def greenFunction (μ : V → V → ℝ) (x y : V) : ℝ :=
  ∑' n : ℕ, heatKernel μ x y n

lemma greenFunction_def (μ : V → V → ℝ) (x y : V) :
    greenFunction μ x y = ∑' n : ℕ, heatKernel μ x y n := by rfl

/-- Transience of $(V, \mu)$: the heat kernel series $\sum_{n = 0}^\infty p_\mu(x, y, n)$ is
summable for all pairs of vertices $x, y \in V$. -/
@[expose] def IsTransient (μ : V → V → ℝ) : Prop :=
  ∀ x y : V, Summable (fun n : ℕ ↦ heatKernel μ x y n)

lemma isTransient_def (μ : V → V → ℝ) :
    IsTransient μ = ∀ x y : V, Summable (fun n : ℕ ↦ heatKernel μ x y n) := rfl

lemma isTransient_iff (μ : V → V → ℝ) :
    IsTransient μ ↔ ∀ x y : V, Summable (fun n : ℕ ↦ heatKernel μ x y n) := Iff.rfl

private lemma markovKernelPow_mul_le_add {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (x y z : V) (m n : ℕ) :
    markovKernelPow μ m x z * markovKernelPow μ n z y ≤
      markovKernelPow μ (m + n) x y := by
  rw [markovKernelPow_add hμ hcw m n x y]
  exact (summable_markovKernelPow_mul hμ hcw m x _).le_tsum z fun w _ ↦
    mul_nonneg (markovKernelPow_nonneg hμ m x w) (markovKernelPow_nonneg hμ n w y)

/-- On a standard weighted graph, summability of $n \mapsto p_\mu(x_0, y_0, n)$ at a single pair
of vertices is equivalent to transience across all pairs. -/
theorem isTransient_iff_exists {μ : V → V → ℝ} (hstd : IsStandardWeightedGraph μ) :
    (∃ x y : V, Summable (fun n : ℕ ↦ heatKernel μ x y n)) ↔ IsTransient μ := by
  refine ⟨fun ⟨x₀, y₀, hsumm₀⟩ x y ↦ ?_,
    fun htrans ↦ ⟨hstd.nonempty.some, hstd.nonempty.some, htrans _ _⟩⟩
  have hμ := hstd.isWeightedGraph; have hcw := hstd.hasControlledWeights
  let d₁ := graphDist μ x₀ x; let d₂ := graphDist μ y y₀
  let C := markovKernelPow μ d₁ x₀ x * markovKernelPow μ d₂ y y₀ * vertexWeight μ y
  have hC : 0 < C := mul_pos
    (mul_pos (markovKernelPow_pos_of_dist_le hμ hcw hstd.connected hstd.isUniformlyLazy le_rfl)
      (markovKernelPow_pos_of_dist_le hμ hcw hstd.connected hstd.isUniformlyLazy le_rfl))
    (hμ.vertexWeight_pos y)
  have hshift : Summable (fun n : ℕ ↦
      C⁻¹ * (vertexWeight μ y₀ * heatKernel μ x₀ y₀ (n + (d₁ + d₂)))) :=
    (((summable_nat_add_iff (d₁ + d₂)).mpr hsumm₀).mul_left (vertexWeight μ y₀)).mul_left C⁻¹
  refine Summable.of_nonneg_of_le (fun n ↦ heatKernel_nonneg hμ x y n) (fun n ↦ ?_) hshift
  have h2 := markovKernelPow_mul_le_add hμ hcw x₀ y₀ y (d₁ + n) d₂
  rw [show d₁ + n + d₂ = n + (d₁ + d₂) by omega] at h2
  have hchain := le_trans (mul_le_mul_of_nonneg_right
    (markovKernelPow_mul_le_add hμ hcw x₀ y x d₁ n) (markovKernelPow_nonneg hμ d₂ y y₀)) h2
  rw [heatKernel_def μ x₀ y₀, mul_div_cancel₀ _ (hμ.vertexWeight_ne_zero y₀), le_inv_mul_iff₀ hC]
  have hmul : C * heatKernel μ x y n =
      markovKernelPow μ d₁ x₀ x * markovKernelPow μ n x y * markovKernelPow μ d₂ y y₀ := by
    simp only [C, heatKernel_def]; field_simp [hμ.vertexWeight_ne_zero y]
  linarith

/-- Nonnegativity of the Green function $G_\mu(x, y)$ on any weighted graph. -/
theorem greenFunction_nonneg {μ : V → V → ℝ} (hμ : IsWeightedGraph μ) (x y : V) :
    0 ≤ greenFunction μ x y := tsum_nonneg fun n ↦ heatKernel_nonneg hμ x y n

/-- Symmetry of the Green function: $G_\mu(x, y) = G_\mu(y, x)$. -/
theorem greenFunction_symm {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (x y : V) :
    greenFunction μ x y = greenFunction μ y x :=
  tsum_congr fun n ↦ heatKernel_symm hμ hcw x y n

/-- Strict positivity of $G_\mu(x, y)$ on a transient standard weighted graph. -/
theorem greenFunction_pos {μ : V → V → ℝ} (hstd : IsStandardWeightedGraph μ)
    (htrans : IsTransient μ) (x y : V) : 0 < greenFunction μ x y :=
  lt_of_lt_of_le (heatKernel_pos_of_dist_le hstd.isWeightedGraph hstd.hasControlledWeights
      hstd.connected hstd.isUniformlyLazy le_rfl)
    ((htrans x y).le_tsum (graphDist μ x y) fun n _ ↦
      heatKernel_nonneg hstd.isWeightedGraph x y n)

/-- Fundamental solution identity for the Green function:
$(\Delta_\mu G_\mu(\cdot, y))(x) = \mathbf{1}_{\{y\}}(x) / \mu(y)$. -/
theorem laplacian_greenFunction {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (htrans : IsTransient μ) (x y : V) :
    laplacian μ (fun z ↦ greenFunction μ z y) x =
      (by classical exact if x = y then 1 else 0) / vertexWeight μ y := by
  classical
  rw [laplacian_def, markovOp_def]
  have hS_fin := finite_support_markovKernel_of_hasControlledWeights hμ hcw x
  let S := hS_fin.toFinset
  have hS0 : ∀ z ∉ S, markovKernel μ x z = 0 := fun z hz ↦ by
    by_contra hne; exact hz (hS_fin.mem_toFinset.mpr hne)
  have hsum_K : ∑' z : V, markovKernel μ x z * greenFunction μ z y =
      ∑' n : ℕ, heatKernel μ x y (n + 1) := by
    rw [tsum_eq_sum (s := S) (fun z hz ↦ by simp [hS0 z hz])]
    have hterm : ∀ z ∈ S, markovKernel μ x z * greenFunction μ z y =
        ∑' n : ℕ, markovKernel μ x z * heatKernel μ z y n := fun z _ ↦ by
      rw [greenFunction_def, tsum_mul_left]
    rw [Finset.sum_congr rfl hterm,
      ← Summable.tsum_finsetSum (fun z _ ↦ (htrans z y).mul_left (markovKernel μ x z))]
    refine tsum_congr fun n ↦ ?_
    rw [heatKernel_def, markovKernelPow_succ_left hμ hcw n x y,
      div_eq_mul_inv, ← tsum_mul_right, tsum_eq_sum (s := S) (fun z hz ↦ by simp [hS0 z hz])]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [heatKernel_def, div_eq_mul_inv, mul_assoc]
  rw [hsum_K, greenFunction_def, (htrans x y).tsum_eq_zero_add, add_sub_cancel_right]
  by_cases hxy : x = y
  · subst hxy; simp [one_div]
  · simp [heatKernel_zero_of_ne μ hxy, hxy]

end GreenAndTransience

end PaperLib.ProbabilityTheory.WeightedGraphWalk
