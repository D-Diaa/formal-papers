/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.WeightedGraph.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Discrete Weighted Calculus, Boundaries, Open Metric Balls, and Graph $L^p$ Spaces

Reusable infrastructure for strictly positive vertex weights, exterior vertex boundaries and
closures, open combinatorial metric balls, the weighted graph Laplacian $\Delta_{\mu,\omega}$,
discrete gradient $\nabla_{\mu,\omega}$ on `EuclideanSpace ℝ (G.neighborFinset x)`, discrete
Green's identities, weighted vertex counting measures $\nu_\mu$, and weighted graph Lebesgue
spaces `PaperLib.MeasureTheory.GraphLp V μ hμ p` ($1 \le p \le \infty$).

## Main definitions

- `PaperLib.SimpleGraph.IsPosVertexWeight`, `PaperLib.SimpleGraph.vertexExtBoundary`,
  `PaperLib.SimpleGraph.vertexClosure`, `PaperLib.SimpleGraph.openMetricBall`: vertex weights,
  exterior boundaries, vertex closures, and open combinatorial metric balls.
- `PaperLib.SimpleGraph.weightedGraphLaplacian`, `PaperLib.SimpleGraph.weightedGradInner`,
  `PaperLib.SimpleGraph.weightedGradNormSq`, `PaperLib.SimpleGraph.weightedGraphGrad`: weighted
  graph Laplacian and discrete gradient operators.
- `PaperLib.MeasureTheory.vertexWeightMeasure`, `PaperLib.MeasureTheory.GraphLp`,
  `PaperLib.MeasureTheory.graphLpEquivlp`, `PaperLib.MeasureTheory.graphLpEquivLp`: weighted
  vertex counting measures and weighted discrete $L^p_\mu(V)$ spaces.

## Main results

- `PaperLib.SimpleGraph.vertexExtBoundary_openMetricBall_eq_metricSphere`,
  `PaperLib.SimpleGraph.vertexClosure_openMetricBall_eq_metricBall`,
  `PaperLib.SimpleGraph.Connected.exists_subset_openMetricBall`: metric ball boundaries and
  exhaustion on connected graphs.
- `PaperLib.SimpleGraph.weightedGraphLaplacian_eq_neg_formalWeightedLaplacian`,
  `PaperLib.SimpleGraph.tsum_weighted_mul_weightedGradInner_eq_neg`,
  `PaperLib.SimpleGraph.sum_vertexClosure_weightedGradInner_eq_neg_sum`: sign comparison and
  global/finite-domain discrete Green's identities.
- `PaperLib.MeasureTheory.integrable_vertexWeightMeasure_iff`,
  `PaperLib.MeasureTheory.integral_vertexWeightMeasure`,
  `PaperLib.MeasureTheory.graphLp_norm_rpow_eq_tsum`,
  `PaperLib.MeasureTheory.graphLp_inner_eq_tsum`: integration and norm/inner-product formulas.

## References

- A. Grigor'yan, *Introduction to Analysis on Graphs*, University Lecture Series 71, AMS, 2018,
  doi:10.1090/ulect/071.
- M. I. Ostrovskii, *Sobolev spaces on graphs*, Quaestiones Mathematicae 28 (2005), 501–523,
  doi:10.2989/16073600509486144.
- F. R. K. Chung, S.-T. Yau, *Eigenvalues of graphs and Sobolev inequalities*, Combinatorics,
  Probability and Computing 4 (1995), 11–25, doi:10.1017/s0963548300001449.
-/

public section

open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section WeightsBoundaryBalls

variable {V : Type*}

/-- A vertex weight `μ : V → ℝ` is strictly positive if `0 < μ x` for every vertex `x : V`. -/
def IsPosVertexWeight (μ : V → ℝ) : Prop := ∀ x : V, 0 < μ x

lemma isPosVertexWeight_def (μ : V → ℝ) :
    IsPosVertexWeight μ = ∀ x : V, 0 < μ x := by rfl

@[grind =]
lemma isPosVertexWeight_iff (μ : V → ℝ) :
    IsPosVertexWeight μ ↔ ∀ x : V, 0 < μ x := Iff.rfl

lemma IsPosVertexWeight.pos {μ : V → ℝ} (hμ : IsPosVertexWeight μ) (x : V) : 0 < μ x := hμ x

lemma IsPosVertexWeight.ne_zero {μ : V → ℝ} (hμ : IsPosVertexWeight μ) (x : V) : μ x ≠ 0 :=
  (hμ x).ne'

lemma IsPosVertexWeight.nonneg {μ : V → ℝ} (hμ : IsPosVertexWeight μ) (x : V) : 0 ≤ μ x :=
  (hμ x).le

/-- Any strictly positive constant gives a strictly positive vertex weight. -/
theorem isPosVertexWeight_const {c : ℝ} (hc : 0 < c) : IsPosVertexWeight (fun _ : V ↦ c) :=
  fun _ ↦ hc

/-- The exterior vertex boundary of `Ω ⊆ V` in `G`:
`{y : V | y ∉ Ω ∧ ∃ x ∈ Ω, G.Adj x y}`. -/
def vertexExtBoundary (G : SimpleGraph V) (Ω : Set V) : Set V :=
  {y : V | y ∉ Ω ∧ ∃ x ∈ Ω, G.Adj x y}

lemma vertexExtBoundary_def (G : SimpleGraph V) (Ω : Set V) :
    vertexExtBoundary G Ω = {y : V | y ∉ Ω ∧ ∃ x ∈ Ω, G.Adj x y} := by rfl

@[grind =]
lemma mem_vertexExtBoundary_iff {G : SimpleGraph V} {Ω : Set V} {y : V} :
    y ∈ vertexExtBoundary G Ω ↔ y ∉ Ω ∧ ∃ x ∈ Ω, G.Adj x y := Iff.rfl

/-- The exterior boundary of `Ω` is disjoint from `Ω`. -/
lemma vertexExtBoundary_disjoint (G : SimpleGraph V) (Ω : Set V) :
    Disjoint (vertexExtBoundary G Ω) Ω :=
  Set.disjoint_left.mpr fun _ hy ↦ hy.1

/-- The vertex closure of `Ω ⊆ V` in `G`: `Ω ∪ vertexExtBoundary G Ω`. -/
def vertexClosure (G : SimpleGraph V) (Ω : Set V) : Set V :=
  Ω ∪ vertexExtBoundary G Ω

lemma vertexClosure_def (G : SimpleGraph V) (Ω : Set V) :
    vertexClosure G Ω = Ω ∪ vertexExtBoundary G Ω := by rfl

@[simp, grind =]
lemma mem_vertexClosure_iff {G : SimpleGraph V} {Ω : Set V} {y : V} :
    y ∈ vertexClosure G Ω ↔ y ∈ Ω ∨ y ∈ vertexExtBoundary G Ω := Iff.rfl

lemma subset_vertexClosure (G : SimpleGraph V) (Ω : Set V) : Ω ⊆ vertexClosure G Ω :=
  Set.subset_union_left

lemma vertexExtBoundary_subset_vertexClosure (G : SimpleGraph V) (Ω : Set V) :
    vertexExtBoundary G Ω ⊆ vertexClosure G Ω :=
  Set.subset_union_right

/-- In a locally finite graph, the exterior vertex boundary of any finite set is finite. -/
theorem finite_vertexExtBoundary {G : SimpleGraph V} [G.LocallyFinite] {Ω : Set V}
    (hΩ : Ω.Finite) : (vertexExtBoundary G Ω).Finite := by
  refine (hΩ.biUnion (t := fun x ↦ G.neighborSet x) fun x _ ↦ ?_).subset fun y hy ↦ ?_
  · simpa only [← _root_.SimpleGraph.coe_neighborFinset] using (G.neighborFinset x).finite_toSet
  · rcases hy with ⟨_, x, hx, hxy⟩
    exact Set.mem_biUnion hx hxy

/-- In a locally finite graph, the vertex closure of any finite set is finite. -/
theorem finite_vertexClosure {G : SimpleGraph V} [G.LocallyFinite] {Ω : Set V}
    (hΩ : Ω.Finite) : (vertexClosure G Ω).Finite :=
  hΩ.union (finite_vertexExtBoundary hΩ)

/-- The open combinatorial metric ball of radius `k : ℕ` around `O` in `G`:
`{x : V | G.edist O x < k}`. -/
def openMetricBall (G : SimpleGraph V) (O : V) (k : ℕ) : Set V :=
  {x : V | G.edist O x < k}

lemma openMetricBall_def (G : SimpleGraph V) (O : V) (k : ℕ) :
    openMetricBall G O k = {x : V | G.edist O x < k} := by rfl

@[simp, grind =]
lemma mem_openMetricBall_iff {G : SimpleGraph V} {O x : V} {k : ℕ} :
    x ∈ openMetricBall G O k ↔ G.edist O x < k := Iff.rfl

@[simp]
lemma openMetricBall_zero (G : SimpleGraph V) (O : V) : openMetricBall G O 0 = ∅ := by
  ext x; simp [openMetricBall]

lemma openMetricBall_one (G : SimpleGraph V) (O : V) : openMetricBall G O 1 = {O} := by
  ext x
  simp only [mem_openMetricBall_iff, Nat.cast_one, Set.mem_singleton_iff]
  constructor
  · intro hx
    have h0 : G.edist O x = 0 := Order.lt_one_iff.mp hx
    exact (edist_eq_zero_iff.mp h0).symm
  · rintro rfl
    simp

/-- Open metric balls are monotone in the radius. -/
lemma openMetricBall_mono {G : SimpleGraph V} {O : V} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    openMetricBall G O k₁ ⊆ openMetricBall G O k₂ :=
  fun _ hx ↦ mem_openMetricBall_iff.mpr
    (lt_of_lt_of_le (mem_openMetricBall_iff.mp hx) (Nat.cast_le.mpr h))

/-- Every open metric ball of radius `k` is contained in the closed metric ball of radius `k`. -/
lemma openMetricBall_subset_metricBall (G : SimpleGraph V) (O : V) (k : ℕ) :
    openMetricBall G O k ⊆ G.metricBall O k :=
  fun _ hx ↦ mem_metricBall_iff.mpr (mem_openMetricBall_iff.mp hx).le

/-- The open metric ball of radius `k + 1` equals the closed metric ball of radius `k`. -/
@[simp]
lemma openMetricBall_succ (G : SimpleGraph V) (O : V) (k : ℕ) :
    openMetricBall G O (k + 1) = G.metricBall O k := by
  ext x
  simp only [mem_openMetricBall_iff, mem_metricBall_iff, Nat.cast_add, Nat.cast_one]
  exact ENat.lt_add_one_iff (ENat.natCast_ne_top k)

/-- In a locally finite graph, every open metric ball is finite. -/
theorem finite_openMetricBall (G : SimpleGraph V) [G.LocallyFinite] (O : V) (k : ℕ) :
    (openMetricBall G O k).Finite :=
  (G.finite_metricBall O k).subset (openMetricBall_subset_metricBall G O k)

/-- For every radius `k ≥ 1`, the exterior boundary of the open metric ball `B_k(O)` coincides
with the metric sphere `S_k(O) = {y | G.edist O y = k}`. -/
theorem vertexExtBoundary_openMetricBall_eq_metricSphere (G : SimpleGraph V) (O : V)
    {k : ℕ} (hk : 0 < k) :
    vertexExtBoundary G (openMetricBall G O k) = G.metricSphere O k := by
  ext y
  simp only [mem_vertexExtBoundary_iff, mem_openMetricBall_iff, mem_metricSphere_iff, not_lt]
  constructor
  · rintro ⟨hge, x, hxk, hxy⟩
    have hne : G.edist O x ≠ ⊤ := ne_top_of_lt hxk
    have hx_le : G.edist O x + 1 ≤ k := (ENat.add_one_le_iff hne).mpr hxk
    have hxy_le : G.edist x y ≤ 1 := by rw [edist_eq_one_iff_adj.mpr hxy]
    have hle : G.edist O y ≤ k :=
      (G.edist_triangle.trans (add_le_add_right hxy_le _)).trans hx_le
    exact le_antisymm hle hge
  · intro hy
    refine ⟨hy.ge, ?_⟩
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hy
    have hnp : ¬ p.Nil := by
      intro hnil
      rw [Walk.Nil.length_eq_zero hnil] at hp
      omega
    refine ⟨p.penultimate, ?_, p.adj_penultimate hnp⟩
    have hlen : p.dropLast.length < k := by
      rw [Walk.length_dropLast, hp]
      omega
    exact (p.dropLast.edist_le).trans_lt (Nat.cast_lt.mpr hlen)

/-- For every radius `k ≥ 1`, the vertex closure of `B_k(O)` is the closed ball `metricBall O k`. -/
theorem vertexClosure_openMetricBall_eq_metricBall (G : SimpleGraph V) (O : V)
    {k : ℕ} (hk : 0 < k) :
    vertexClosure G (openMetricBall G O k) = G.metricBall O k := by
  rw [vertexClosure_def, vertexExtBoundary_openMetricBall_eq_metricSphere G O hk]
  ext x
  simp only [Set.mem_union, mem_openMetricBall_iff, mem_metricSphere_iff, mem_metricBall_iff]
  exact le_iff_lt_or_eq.symm

/-- In a connected graph, every finite subset `A ⊆ V` is contained in some open metric ball
`openMetricBall G O k` with `0 < k`. -/
theorem Connected.exists_subset_openMetricBall {G : SimpleGraph V} (hG : G.Connected)
    {A : Set V} (hA : A.Finite) (O : V) :
    ∃ k : ℕ, 0 < k ∧ A ⊆ openMetricBall G O k := by
  classical
  let s : Finset V := hA.toFinset
  have hd (x : V) : ∃ d : ℕ, G.edist O x = d := by
    obtain ⟨p⟩ := hG O x
    exact ⟨_, (ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top p.length)
      p.edist_le)).choose_spec.symm⟩
  choose d hd using hd
  let k : ℕ := s.sup d + 1
  refine ⟨k, Nat.succ_pos _, fun x hx ↦ ?_⟩
  have hxs : x ∈ s := hA.mem_toFinset.mpr hx
  have hdx : d x ≤ s.sup d := Finset.le_sup hxs
  rw [mem_openMetricBall_iff, hd x]
  exact Nat.cast_lt.mpr (Nat.lt_succ_of_le hdx)

end WeightsBoundaryBalls

section LaplacianAndGradient

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The weighted graph Laplacian
`(Δ_{μ,ω} u)(x) = (1 / μ x) * ∑ y ∈ G.neighborFinset x, ω x y * (u y - u x)`. -/
noncomputable def weightedGraphLaplacian (μ : V → ℝ) (ω : V → V → ℝ) (u : V → ℝ) (x : V) : ℝ :=
  (1 / μ x) * ∑ y ∈ G.neighborFinset x, ω x y * (u y - u x)

lemma weightedGraphLaplacian_def (μ : V → ℝ) (ω : V → V → ℝ) (u : V → ℝ) (x : V) :
    weightedGraphLaplacian G μ ω u x =
      (1 / μ x) * ∑ y ∈ G.neighborFinset x, ω x y * (u y - u x) := by rfl

@[simp, grind =]
lemma weightedGraphLaplacian_zero (μ : V → ℝ) (ω : V → V → ℝ) (x : V) :
    weightedGraphLaplacian G μ ω 0 x = 0 := by
  simp [weightedGraphLaplacian_def]

lemma weightedGraphLaplacian_add (μ : V → ℝ) (ω : V → V → ℝ) (u v : V → ℝ) (x : V) :
    weightedGraphLaplacian G μ ω (u + v) x =
      weightedGraphLaplacian G μ ω u x + weightedGraphLaplacian G μ ω v x := by
  simp only [weightedGraphLaplacian_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma weightedGraphLaplacian_smul (μ : V → ℝ) (ω : V → V → ℝ) (r : ℝ) (u : V → ℝ) (x : V) :
    weightedGraphLaplacian G μ ω (r • u) x = r * weightedGraphLaplacian G μ ω u x := by
  simp only [weightedGraphLaplacian_def, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma weightedGraphLaplacian_neg (μ : V → ℝ) (ω : V → V → ℝ) (u : V → ℝ) (x : V) :
    weightedGraphLaplacian G μ ω (-u) x = -weightedGraphLaplacian G μ ω u x := by
  have h := weightedGraphLaplacian_smul G μ ω (-1) u x
  simpa using h

lemma weightedGraphLaplacian_sub (μ : V → ℝ) (ω : V → V → ℝ) (u v : V → ℝ) (x : V) :
    weightedGraphLaplacian G μ ω (u - v) x =
      weightedGraphLaplacian G μ ω u x - weightedGraphLaplacian G μ ω v x := by
  rw [sub_eq_add_neg, weightedGraphLaplacian_add, weightedGraphLaplacian_neg, sub_eq_add_neg]

lemma weightedGraphLaplacian_const (μ : V → ℝ) (ω : V → V → ℝ) (r : ℝ) (x : V) :
    weightedGraphLaplacian G μ ω (fun _ ↦ r) x = 0 := by
  simp [weightedGraphLaplacian_def]

/-- Sign comparison between `PaperLib.SimpleGraph.weightedGraphLaplacian` and the
positive-semidefinite `SimpleGraph.formalWeightedLaplacian` with vertex weight `√(μ x)`. -/
theorem weightedGraphLaplacian_eq_neg_formalWeightedLaplacian {μ : V → ℝ}
    (hμ : IsPosVertexWeight μ) (ω : V → V → ℝ) (u : V → ℝ) (x : V) :
    weightedGraphLaplacian G μ ω u x =
      -G.formalWeightedLaplacian (fun y ↦ Real.sqrt (μ y)) ω u x := by
  rw [weightedGraphLaplacian_def, formalWeightedLaplacian_def,
    Real.sq_sqrt (hμ.nonneg x), ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The discrete gradient inner product at `x : V`:
`(1 / (2 * μ x)) * ∑ y ∈ G.neighborFinset x, ω x y * (u y - u x) * (v y - v x)`. -/
noncomputable def weightedGradInner (μ : V → ℝ) (ω : V → V → ℝ) (u v : V → ℝ) (x : V) : ℝ :=
  (1 / (2 * μ x)) * ∑ y ∈ G.neighborFinset x, ω x y * (u y - u x) * (v y - v x)

lemma weightedGradInner_def (μ : V → ℝ) (ω : V → V → ℝ) (u v : V → ℝ) (x : V) :
    weightedGradInner G μ ω u v x =
      (1 / (2 * μ x)) * ∑ y ∈ G.neighborFinset x, ω x y * (u y - u x) * (v y - v x) := by rfl

lemma weightedGradInner_symm (μ : V → ℝ) (ω : V → V → ℝ) (u v : V → ℝ) (x : V) :
    weightedGradInner G μ ω u v x = weightedGradInner G μ ω v u x := by
  simp only [weightedGradInner_def]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
lemma weightedGradInner_zero_left (μ : V → ℝ) (ω : V → V → ℝ) (v : V → ℝ) (x : V) :
    weightedGradInner G μ ω 0 v x = 0 := by
  simp [weightedGradInner_def]

@[simp, grind =]
lemma weightedGradInner_zero_right (μ : V → ℝ) (ω : V → V → ℝ) (u : V → ℝ) (x : V) :
    weightedGradInner G μ ω u 0 x = 0 := by
  simp [weightedGradInner_def]

lemma weightedGradInner_add_left (μ : V → ℝ) (ω : V → V → ℝ) (u₁ u₂ v : V → ℝ) (x : V) :
    weightedGradInner G μ ω (u₁ + u₂) v x =
      weightedGradInner G μ ω u₁ v x + weightedGradInner G μ ω u₂ v x := by
  simp only [weightedGradInner_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma weightedGradInner_add_right (μ : V → ℝ) (ω : V → V → ℝ) (u v₁ v₂ : V → ℝ) (x : V) :
    weightedGradInner G μ ω u (v₁ + v₂) x =
      weightedGradInner G μ ω u v₁ x + weightedGradInner G μ ω u v₂ x := by
  rw [weightedGradInner_symm, weightedGradInner_add_left]
  simp only [weightedGradInner_symm]

lemma weightedGradInner_smul_left (μ : V → ℝ) (ω : V → V → ℝ) (r : ℝ) (u v : V → ℝ) (x : V) :
    weightedGradInner G μ ω (r • u) v x = r * weightedGradInner G μ ω u v x := by
  simp only [weightedGradInner_def, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma weightedGradInner_smul_right (μ : V → ℝ) (ω : V → V → ℝ) (r : ℝ) (u v : V → ℝ) (x : V) :
    weightedGradInner G μ ω u (r • v) x = r * weightedGradInner G μ ω u v x := by
  rw [weightedGradInner_symm, weightedGradInner_smul_left, weightedGradInner_symm]

lemma weightedGradInner_neg_left (μ : V → ℝ) (ω : V → V → ℝ) (u v : V → ℝ) (x : V) :
    weightedGradInner G μ ω (-u) v x = -weightedGradInner G μ ω u v x := by
  have h := weightedGradInner_smul_left G μ ω (-1) u v x
  simpa using h

lemma weightedGradInner_neg_right (μ : V → ℝ) (ω : V → V → ℝ) (u v : V → ℝ) (x : V) :
    weightedGradInner G μ ω u (-v) x = -weightedGradInner G μ ω u v x := by
  rw [weightedGradInner_symm, weightedGradInner_neg_left, weightedGradInner_symm]

lemma weightedGradInner_const_left (μ : V → ℝ) (ω : V → V → ℝ) (r : ℝ) (v : V → ℝ) (x : V) :
    weightedGradInner G μ ω (fun _ ↦ r) v x = 0 := by
  simp [weightedGradInner_def]

/-- If `v` vanishes outside `Ω`, then `weightedGradInner G μ ω u v x = 0` outside
`vertexClosure G Ω`. -/
theorem weightedGradInner_eq_zero_of_eq_zero_outside {μ : V → ℝ} {ω : V → V → ℝ}
    {Ω : Set V} {u v : V → ℝ} (hv : ∀ z ∉ Ω, v z = 0)
    {x : V} (hx : x ∉ vertexClosure G Ω) :
    weightedGradInner G μ ω u v x = 0 := by
  have hxΩ : x ∉ Ω := fun h ↦ hx (subset_vertexClosure G Ω h)
  have hxyΩ : ∀ y ∈ G.neighborFinset x, y ∉ Ω := fun y hy hyΩ ↦
    hx (vertexExtBoundary_subset_vertexClosure G Ω
      ⟨hxΩ, y, hyΩ, ((G.mem_neighborFinset x y).mp hy).symm⟩)
  rw [weightedGradInner_def, Finset.sum_eq_zero, mul_zero]
  intro y hy
  rw [hv y (hxyΩ y hy), hv x hxΩ, sub_self, mul_zero]

/-- The squared discrete gradient length `|∇u(x)|² = ⟨∇u, ∇u⟩(x)`. -/
noncomputable def weightedGradNormSq (μ : V → ℝ) (ω : V → V → ℝ) (u : V → ℝ) (x : V) : ℝ :=
  weightedGradInner G μ ω u u x

lemma weightedGradNormSq_def (μ : V → ℝ) (ω : V → V → ℝ) (u : V → ℝ) (x : V) :
    weightedGradNormSq G μ ω u x = weightedGradInner G μ ω u u x := by rfl

@[simp, grind =]
lemma weightedGradNormSq_zero (μ : V → ℝ) (ω : V → V → ℝ) (x : V) :
    weightedGradNormSq G μ ω 0 x = 0 := by
  simp [weightedGradNormSq_def]

lemma weightedGradNormSq_neg (μ : V → ℝ) (ω : V → V → ℝ) (u : V → ℝ) (x : V) :
    weightedGradNormSq G μ ω (-u) x = weightedGradNormSq G μ ω u x := by
  rw [weightedGradNormSq_def, weightedGradInner_neg_left, weightedGradInner_neg_right, neg_neg,
    weightedGradNormSq_def]

lemma weightedGradNormSq_smul (μ : V → ℝ) (ω : V → V → ℝ) (r : ℝ) (u : V → ℝ) (x : V) :
    weightedGradNormSq G μ ω (r • u) x = r ^ 2 * weightedGradNormSq G μ ω u x := by
  rw [weightedGradNormSq_def, weightedGradInner_smul_left, weightedGradInner_smul_right,
    ← mul_assoc, ← sq, ← weightedGradNormSq_def]

/-- Nonnegativity of `weightedGradNormSq` when `0 < μ x` and `ω x y ≥ 0` on neighbors of `x`. -/
theorem weightedGradNormSq_nonneg {μ : V → ℝ} {ω : V → V → ℝ} {x : V}
    (hμ : 0 < μ x) (hω : ∀ y ∈ G.neighborFinset x, 0 ≤ ω x y) (u : V → ℝ) :
    0 ≤ weightedGradNormSq G μ ω u x := by
  rw [weightedGradNormSq_def, weightedGradInner_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y hy ↦ ?_)
  rw [mul_assoc, ← sq]
  exact mul_nonneg (hω y hy) (sq_nonneg _)

/-- If `u` vanishes outside `Ω`, then `weightedGradNormSq G μ ω u x = 0` outside
`vertexClosure G Ω`. -/
theorem weightedGradNormSq_eq_zero_of_eq_zero_outside {μ : V → ℝ} {ω : V → V → ℝ}
    {Ω : Set V} {u : V → ℝ} (hu : ∀ z ∉ Ω, u z = 0)
    {x : V} (hx : x ∉ vertexClosure G Ω) :
    weightedGradNormSq G μ ω u x = 0 :=
  weightedGradInner_eq_zero_of_eq_zero_outside G hu hx

/-- The discrete gradient vector `∇_{μ,ω} u(x) ∈ EuclideanSpace ℝ (G.neighborFinset x)`. -/
noncomputable def weightedGraphGrad (μ : V → ℝ) (ω : V → V → ℝ) (u : V → ℝ) (x : V) :
    EuclideanSpace ℝ (G.neighborFinset x) :=
  WithLp.toLp 2 fun y ↦ Real.sqrt (ω x y.1 / (2 * μ x)) * (u y.1 - u x)

lemma weightedGraphGrad_def (μ : V → ℝ) (ω : V → V → ℝ) (u : V → ℝ) (x : V) :
    weightedGraphGrad G μ ω u x =
      WithLp.toLp 2 fun y ↦ Real.sqrt (ω x y.1 / (2 * μ x)) * (u y.1 - u x) := by rfl

@[simp, grind =]
lemma weightedGraphGrad_apply (μ : V → ℝ) (ω : V → V → ℝ) (u : V → ℝ) (x : V)
    (y : G.neighborFinset x) :
    weightedGraphGrad G μ ω u x y =
      Real.sqrt (ω x y.1 / (2 * μ x)) * (u y.1 - u x) := by rfl

/-- The Euclidean inner product of `weightedGraphGrad G` coincides with `weightedGradInner G`. -/
theorem inner_weightedGraphGrad_eq_weightedGradInner {μ : V → ℝ} {ω : V → V → ℝ} {x : V}
    (hμ : 0 < μ x) (hω : ∀ y ∈ G.neighborFinset x, 0 ≤ ω x y) (u v : V → ℝ) :
    ⟪weightedGraphGrad G μ ω u x, weightedGraphGrad G μ ω v x⟫_ℝ =
      weightedGradInner G μ ω u v x := by
  rw [PiLp.inner_apply, weightedGradInner_def, Finset.mul_sum,
    ← Finset.sum_coe_sort (G.neighborFinset x) fun y ↦
      1 / (2 * μ x) * (ω x y * (u y - u x) * (v y - v x))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, weightedGraphGrad_apply, weightedGraphGrad_apply]
  have hnonneg : 0 ≤ ω x y.1 / (2 * μ x) := div_nonneg (hω y.1 y.2) (by positivity)
  calc Real.sqrt (ω x y.1 / (2 * μ x)) * (v y.1 - v x) *
        (Real.sqrt (ω x y.1 / (2 * μ x)) * (u y.1 - u x))
      = (Real.sqrt (ω x y.1 / (2 * μ x))) ^ 2 * ((u y.1 - u x) * (v y.1 - v x)) := by ring
    _ = (ω x y.1 / (2 * μ x)) * ((u y.1 - u x) * (v y.1 - v x)) := by
        rw [Real.sq_sqrt hnonneg]
    _ = 1 / (2 * μ x) * (ω x y.1 * (u y.1 - u x) * (v y.1 - v x)) := by ring

/-- The squared Euclidean norm of `weightedGraphGrad G` equals `weightedGradNormSq G`. -/
theorem norm_sq_weightedGraphGrad_eq_weightedGradNormSq {μ : V → ℝ} {ω : V → V → ℝ} {x : V}
    (hμ : 0 < μ x) (hω : ∀ y ∈ G.neighborFinset x, 0 ≤ ω x y) (u : V → ℝ) :
    ‖weightedGraphGrad G μ ω u x‖ ^ 2 = weightedGradNormSq G μ ω u x := by
  rw [← real_inner_self_eq_norm_sq, inner_weightedGraphGrad_eq_weightedGradInner G hμ hω u u,
    weightedGradNormSq_def]

/-- **Global discrete Green's identity**: for any `u : V → ℝ` and finitely supported test
function `v : V →₀ ℝ`, `∑' x, μ x * weightedGradInner G μ ω u v x` equals
`-∑' x, μ x * weightedGraphLaplacian G μ ω u x * v x`. -/
theorem tsum_weighted_mul_weightedGradInner_eq_neg {μ : V → ℝ} (hμ : IsPosVertexWeight μ)
    {ω : V → V → ℝ} (hω_symm : ∀ x y : V, ω x y = ω y x) (u : V → ℝ) (v : V →₀ ℝ) :
    ∑' x : V, μ x * weightedGradInner G μ ω u v x =
      -∑' x : V, μ x * weightedGraphLaplacian G μ ω u x * v x := by
  let w : V → ℝ := fun y ↦ Real.sqrt (μ y)
  have hw : ∀ y : V, 0 < w y := fun y ↦ Real.sqrt_pos.mpr (hμ y)
  have hwsq (y : V) : (w y) ^ 2 = μ y := Real.sq_sqrt (hμ.nonneg y)
  have hgreen := G.tsum_weighted_mul_formalWeightedLaplacian_eq_half_sum hw hω_symm v u
  have hsymm := G.tsum_weighted_mul_formalWeightedLaplacian_eq_symm hw hω_symm v u
  have hL : (fun x : V ↦ μ x * weightedGradInner G μ ω u v x) =
      fun x : V ↦ (1 / 2) * ∑ y ∈ G.neighborFinset x, ω x y * (v x - v y) * (u x - u y) := by
    ext x
    rw [weightedGradInner_def, ← mul_assoc]
    have hne : μ x ≠ 0 := hμ.ne_zero x
    have hmul : μ x * (1 / (2 * μ x)) = 1 / 2 := by field_simp [hne]
    rw [hmul]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hR : (fun x : V ↦ -(μ x * weightedGraphLaplacian G μ ω u x * v x)) =
      fun x : V ↦ (w x) ^ 2 * v x * G.formalWeightedLaplacian w ω u x := by
    ext x
    rw [weightedGraphLaplacian_eq_neg_formalWeightedLaplacian G hμ ω u x, hwsq x]
    ring
  rw [hL, tsum_mul_left, ← hgreen, hsymm, ← hR, tsum_neg]

/-- **Discrete Green's symmetry identity** for `PaperLib.SimpleGraph.weightedGraphLaplacian`. -/
theorem tsum_weighted_mul_weightedGraphLaplacian_eq_symm {μ : V → ℝ} (hμ : IsPosVertexWeight μ)
    {ω : V → V → ℝ} (hω_symm : ∀ x y : V, ω x y = ω y x) (φ : V →₀ ℝ) (g : V → ℝ) :
    ∑' x : V, μ x * weightedGraphLaplacian G μ ω φ x * g x =
      ∑' x : V, μ x * φ x * weightedGraphLaplacian G μ ω g x := by
  let w : V → ℝ := fun y ↦ Real.sqrt (μ y)
  have hw : ∀ y : V, 0 < w y := fun y ↦ Real.sqrt_pos.mpr (hμ y)
  have hwsq (y : V) : (w y) ^ 2 = μ y := Real.sq_sqrt (hμ.nonneg y)
  have hsymm := G.tsum_weighted_mul_formalWeightedLaplacian_eq_symm hw hω_symm φ g
  have hL : (fun x : V ↦ μ x * weightedGraphLaplacian G μ ω φ x * g x) =
      fun x : V ↦ -((w x) ^ 2 * G.formalWeightedLaplacian w ω φ x * g x) := funext fun x ↦ by
    rw [weightedGraphLaplacian_eq_neg_formalWeightedLaplacian G hμ ω φ x, hwsq x]; ring
  have hR : (fun x : V ↦ μ x * φ x * weightedGraphLaplacian G μ ω g x) =
      fun x : V ↦ -((w x) ^ 2 * φ x * G.formalWeightedLaplacian w ω g x) := funext fun x ↦ by
    rw [weightedGraphLaplacian_eq_neg_formalWeightedLaplacian G hμ ω g x, hwsq x]; ring
  rw [hL, hR, tsum_neg, tsum_neg, hsymm]

/-- **Finite-domain discrete Green's identity**: for any finite subset `Ω ⊆ V`, any `u : V → ℝ`,
and any `v : V → ℝ` vanishing outside `Ω`,
`∑ x ∈ (finite_vertexClosure (G := G) hΩ).toFinset, μ x * weightedGradInner G μ ω u v x =
  -∑ x ∈ hΩ.toFinset, μ x * weightedGraphLaplacian G μ ω u x * v x`. -/
theorem sum_vertexClosure_weightedGradInner_eq_neg_sum {μ : V → ℝ} (hμ : IsPosVertexWeight μ)
    {ω : V → V → ℝ} (hω_symm : ∀ x y : V, ω x y = ω y x)
    {Ω : Set V} (hΩ : Ω.Finite) (u v : V → ℝ) (hv : ∀ x ∉ Ω, v x = 0) :
    ∑ x ∈ (finite_vertexClosure (G := G) hΩ).toFinset, μ x * weightedGradInner G μ ω u v x =
      -∑ x ∈ hΩ.toFinset, μ x * weightedGraphLaplacian G μ ω u x * v x := by
  let v₀ : V →₀ ℝ := Finsupp.onFinset hΩ.toFinset v fun x hx ↦
    hΩ.mem_toFinset.mpr (by_contra fun hnot ↦ hx (hv x hnot))
  have hv₀ : (v₀ : V → ℝ) = v := rfl
  have hgreen := tsum_weighted_mul_weightedGradInner_eq_neg G hμ hω_symm u v₀
  rw [hv₀] at hgreen
  have hL : ∑' x : V, μ x * weightedGradInner G μ ω u v x =
      ∑ x ∈ (finite_vertexClosure (G := G) hΩ).toFinset, μ x * weightedGradInner G μ ω u v x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    have hx' : x ∉ vertexClosure G Ω := fun hmem ↦
      hx ((finite_vertexClosure (G := G) hΩ).mem_toFinset.mpr hmem)
    rw [weightedGradInner_eq_zero_of_eq_zero_outside G hv hx', mul_zero]
  have hR : ∑' x : V, μ x * weightedGraphLaplacian G μ ω u x * v x =
      ∑ x ∈ hΩ.toFinset, μ x * weightedGraphLaplacian G μ ω u x * v x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    have hx' : x ∉ Ω := fun hmem ↦ hx (hΩ.mem_toFinset.mpr hmem)
    rw [hv x hx', mul_zero]
  rw [← hL, ← hR, hgreen]

end LaplacianAndGradient

end PaperLib.SimpleGraph

open MeasureTheory

namespace PaperLib.MeasureTheory

section CountingMeasure

/-- The weighted counting measure `ν_μ = ∑ x : V, μ(x) δ_x` on `V`. -/
noncomputable def vertexWeightMeasure {V : Type*} [MeasurableSpace V] (μ : V → ℝ) : Measure V :=
  Measure.sum fun x : V ↦ ENNReal.ofReal (μ x) • Measure.dirac x

lemma vertexWeightMeasure_def {V : Type*} [MeasurableSpace V] (μ : V → ℝ) :
    vertexWeightMeasure μ = Measure.sum fun x : V ↦ ENNReal.ofReal (μ x) • Measure.dirac x := by
  rfl

/-- On a countable discrete vertex type, the singleton `{y}` has measure `ENNReal.ofReal (μ y)`. -/
@[simp]
theorem vertexWeightMeasure_singleton {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (μ : V → ℝ) (y : V) :
    vertexWeightMeasure μ {y} = ENNReal.ofReal (μ y) := by
  rw [vertexWeightMeasure_def, Measure.sum_apply _ (MeasurableSet.singleton y)]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton y)]
  rw [tsum_eq_single y]
  · simp [Set.indicator]
  · intro x hxy
    simp [Set.indicator, hxy]

/-- Every singleton vertex has strictly positive `vertexWeightMeasure` when `∀ x, 0 < μ x`. -/
theorem vertexWeightMeasure_singleton_ne_zero {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {μ : V → ℝ} (hμ : ∀ x : V, 0 < μ x) (y : V) :
    vertexWeightMeasure μ {y} ≠ 0 := by
  rw [vertexWeightMeasure_singleton]
  exact ENNReal.ofReal_ne_zero_iff.mpr (hμ y)

/-- A function `f : V → E` on a countable vertex set is `vertexWeightMeasure μ`-integrable iff
`∑' x, μ x * ‖f x‖` is summable (when `0 ≤ μ x` everywhere). -/
theorem integrable_vertexWeightMeasure_iff {V E : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [NormedAddCommGroup E] {μ : V → ℝ} (hμ : ∀ x : V, 0 ≤ μ x)
    (f : V → E) :
    Integrable f (vertexWeightMeasure μ) ↔ Summable (fun x : V ↦ μ x * ‖f x‖) := by
  have hc : ∀ x : V, ENNReal.ofReal (μ x) ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  rw [vertexWeightMeasure_def, integrable_sum_dirac_iff hc]
  refine summable_congr fun x ↦ ?_
  rw [ENNReal.toReal_ofReal (hμ x)]

/-- Integral formula against `vertexWeightMeasure μ` for integrable functions on countable `V`. -/
theorem integral_vertexWeightMeasure {V E : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : V → ℝ} (hμ : ∀ x : V, 0 ≤ μ x) {f : V → E}
    (hf : Summable (fun x : V ↦ μ x * ‖f x‖)) :
    ∫ x : V, f x ∂(vertexWeightMeasure μ) = ∑' x : V, μ x • f x := by
  have hc : ∀ x : V, ENNReal.ofReal (μ x) ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hf' : Summable (fun x : V ↦ (ENNReal.ofReal (μ x)).toReal * ‖f x‖) :=
    hf.congr fun x ↦ by rw [ENNReal.toReal_ofReal (hμ x)]
  rw [vertexWeightMeasure_def, integral_sum_dirac_eq_tsum hc hf']
  exact tsum_congr fun x ↦ by rw [ENNReal.toReal_ofReal (hμ x)]

end CountingMeasure

section GraphLpSpace

/-- The weighted discrete Lebesgue space `L^p_μ(V; ℝ)` (`1 ≤ p ≤ ∞`) of functions `f : V → ℝ`
whose rescaling `x ↦ μ(x)^(1/p) * f(x)` lies in `ℓ^p(V; ℝ)` (with `1/∞ = 0`, `μ(x)^0 = 1`). -/
structure GraphLp (V : Type*) (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (p : ℝ≥0∞) where
  /-- The underlying `lp (fun _ : V ↦ ℝ) p` sequence `x ↦ μ(x) ^ (1 / p.toReal) * f(x)`. -/
  toLp : lp (fun _ : V ↦ ℝ) p

variable {V : Type*} {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x} {p : ℝ≥0∞}

/-- Pointwise evaluation `f x = f.toLp x / (μ x) ^ (1 / p.toReal)`. -/
noncomputable instance instFunLikeGraphLp : FunLike (GraphLp V μ hμ p) V ℝ where
  coe f x := f.toLp x / (μ x) ^ (1 / p.toReal)
  coe_injective f g h := by
    cases f; cases g
    congr 1
    ext x
    have hpow : (μ x) ^ (1 / p.toReal) ≠ 0 := (Real.rpow_pos_of_pos (hμ x) _).ne'
    exact (div_left_inj₀ hpow).mp (congrFun h x)

lemma graphLp_toLp_apply (f : GraphLp V μ hμ p) (x : V) :
    f.toLp x = (μ x) ^ (1 / p.toReal) * f x :=
  (mul_div_cancel₀ (f.toLp x) (Real.rpow_pos_of_pos (hμ x) _).ne').symm

/-- Two elements of `GraphLp V μ hμ p` coincide iff they agree pointwise on all vertices. -/
@[ext]
theorem graphLp_ext {f g : GraphLp V μ hμ p} (h : ∀ x : V, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Scalar multiplication on `GraphLp V μ hμ p`, inherited from `lp (fun _ : V ↦ ℝ) p`. -/
noncomputable instance instSMulGraphLp : SMul ℝ (GraphLp V μ hμ p) where
  smul c f := ⟨c • f.toLp⟩

/-- Real inner product on `GraphLp V μ hμ 2`, inherited from `lp (fun _ : V ↦ ℝ) 2`. -/
noncomputable instance instInnerGraphLp : Inner ℝ (GraphLp V μ hμ 2) where
  inner f g := ⟪f.toLp, g.toLp⟫_ℝ

/-- Normed additive commutative group structure on `GraphLp V μ hμ p`. -/
noncomputable instance instNormedAddCommGroupGraphLp [Fact (1 ≤ p)] :
    NormedAddCommGroup (GraphLp V μ hμ p) where
  zero := ⟨0⟩
  add f g := ⟨f.toLp + g.toLp⟩
  neg f := ⟨-f.toLp⟩
  sub f g := ⟨f.toLp - g.toLp⟩
  nsmul n f := ⟨n • f.toLp⟩
  zsmul n f := ⟨n • f.toLp⟩
  add_assoc f g h := by cases f; cases g; cases h; exact congrArg GraphLp.mk (add_assoc _ _ _)
  zero_add f := by cases f; exact congrArg GraphLp.mk (zero_add _)
  add_zero f := by cases f; exact congrArg GraphLp.mk (add_zero _)
  nsmul_zero f := by cases f; exact congrArg GraphLp.mk (zero_nsmul _)
  nsmul_succ n f := by cases f; exact congrArg GraphLp.mk (succ_nsmul _ _)
  zsmul_zero' f := by cases f; exact congrArg GraphLp.mk (zero_zsmul _)
  zsmul_succ' n f := by
    cases f
    refine congrArg GraphLp.mk ?_
    change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    push_cast
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n f := by
    cases f
    refine congrArg GraphLp.mk ?_
    change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [negSucc_zsmul, natCast_zsmul]
  add_comm f g := by cases f; cases g; exact congrArg GraphLp.mk (add_comm _ _)
  sub_eq_add_neg f g := by cases f; cases g; exact congrArg GraphLp.mk (sub_eq_add_neg _ _)
  neg_add_cancel f := by cases f; exact congrArg GraphLp.mk (neg_add_cancel _)
  norm f := ‖f.toLp‖
  dist f g := dist f.toLp g.toLp
  edist f g := edist f.toLp g.toLp
  dist_self f := dist_self f.toLp
  dist_comm f g := dist_comm f.toLp g.toLp
  dist_triangle f g h := dist_triangle f.toLp g.toLp h.toLp
  edist_dist f g := edist_dist f.toLp g.toLp
  dist_eq f g := by
    change dist f.toLp g.toLp = ‖-f.toLp + g.toLp‖
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add, add_comm]
  eq_of_dist_eq_zero {f g} h := by
    cases f; cases g
    exact congrArg GraphLp.mk (eq_of_dist_eq_zero h)

/-- Normed `ℝ`-vector space structure on `GraphLp V μ hμ p`. -/
noncomputable instance instNormedSpaceGraphLp [Fact (1 ≤ p)] :
    NormedSpace ℝ (GraphLp V μ hμ p) where
  one_smul f := by cases f; exact congrArg GraphLp.mk (one_smul ℝ _)
  mul_smul a b f := by cases f; exact congrArg GraphLp.mk (mul_smul a b _)
  smul_zero a := congrArg GraphLp.mk (smul_zero a)
  smul_add a f g := by cases f; cases g; exact congrArg GraphLp.mk (smul_add a _ _)
  add_smul a b f := by cases f; exact congrArg GraphLp.mk (add_smul a b _)
  zero_smul f := by cases f; exact congrArg GraphLp.mk (zero_smul ℝ _)
  norm_smul_le a f := norm_smul_le a f.toLp

/-- Real inner product space structure on `GraphLp V μ hμ 2`. -/
noncomputable instance instInnerProductSpaceGraphLp :
    InnerProductSpace ℝ (GraphLp V μ hμ 2) where
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner (𝕜 := ℝ) f.toLp
  conj_inner_symm f g := inner_conj_symm (𝕜 := ℝ) f.toLp g.toLp
  add_left f₁ f₂ g := inner_add_left f₁.toLp f₂.toLp g.toLp
  smul_left f g c := inner_smul_left f.toLp g.toLp c

@[simp, grind =]
lemma graphLp_apply_zero [Fact (1 ≤ p)] (x : V) : (0 : GraphLp V μ hμ p) x = 0 := by
  change (0 : lp (fun _ : V ↦ ℝ) p) x / (μ x) ^ (1 / p.toReal) = 0
  simp

@[simp, grind =]
lemma graphLp_apply_add [Fact (1 ≤ p)] (f g : GraphLp V μ hμ p) (x : V) :
    (f + g) x = f x + g x := by
  change (f.toLp + g.toLp) x / (μ x) ^ (1 / p.toReal) = _
  rw [lp.coeFn_add, Pi.add_apply, add_div]
  rfl

@[simp, grind =]
lemma graphLp_apply_neg [Fact (1 ≤ p)] (f : GraphLp V μ hμ p) (x : V) : (-f) x = -f x := by
  change (-f.toLp) x / (μ x) ^ (1 / p.toReal) = _
  rw [lp.coeFn_neg, Pi.neg_apply, neg_div]
  rfl

@[simp, grind =]
lemma graphLp_apply_sub [Fact (1 ≤ p)] (f g : GraphLp V μ hμ p) (x : V) :
    (f - g) x = f x - g x := by
  change (f.toLp - g.toLp) x / (μ x) ^ (1 / p.toReal) = _
  rw [lp.coeFn_sub, Pi.sub_apply, sub_div]
  rfl

@[simp, grind =]
lemma graphLp_apply_smul (c : ℝ) (f : GraphLp V μ hμ p) (x : V) :
    (c • f) x = c * f x := by
  change (c • f.toLp) x / (μ x) ^ (1 / p.toReal) = _
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  rfl

/-- Canonical linear isometry `GraphLp V μ hμ p ≃ₗᵢ[ℝ] lp (fun _ : V ↦ ℝ) p`. -/
noncomputable def graphLpEquivlp (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    GraphLp V μ hμ p ≃ₗᵢ[ℝ] lp (fun _ : V ↦ ℝ) p where
  toFun := GraphLp.toLp
  invFun := GraphLp.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

lemma graphLpEquivlp_def (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : GraphLp V μ hμ p) :
    graphLpEquivlp μ hμ p f = f.toLp := by rfl

@[simp, grind =]
lemma graphLpEquivlp_apply (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : GraphLp V μ hμ p) (x : V) :
    graphLpEquivlp μ hμ p f x = (μ x) ^ (1 / p.toReal) * f x :=
  graphLp_toLp_apply f x

@[simp, grind =]
lemma graphLpEquivlp_symm_apply (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : lp (fun _ : V ↦ ℝ) p) (x : V) :
    (graphLpEquivlp μ hμ p).symm u x = u x / (μ x) ^ (1 / p.toReal) := by rfl

/-- Completeness of `GraphLp V μ hμ p`, transferred from `lp (fun _ : V ↦ ℝ) p`. -/
noncomputable instance instCompleteSpaceGraphLp [Fact (1 ≤ p)] :
    CompleteSpace (GraphLp V μ hμ p) := by
  let e : GraphLp V μ hμ p ≃ᵤ lp (fun _ : V ↦ ℝ) p :=
    { toEquiv := (graphLpEquivlp μ hμ p).toEquiv
      uniformContinuous_toFun := (graphLpEquivlp μ hμ p).isometry.uniformContinuous
      uniformContinuous_invFun := (graphLpEquivlp μ hμ p).symm.isometry.uniformContinuous }
  exact e.completeSpace_iff.mpr inferInstance

@[simp]
lemma graphLp_infty_toLp_apply (f : GraphLp V μ hμ ⊤) (x : V) : f.toLp x = f x := by
  rw [graphLp_toLp_apply]
  simp

/-- For finite `p ≥ 1`, `‖f‖ ^ p.toReal = ∑' x : V, μ x * |f x| ^ p.toReal`. -/
theorem graphLp_norm_rpow_eq_tsum [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : GraphLp V μ hμ p) :
    ‖f‖ ^ p.toReal = ∑' x : V, μ x * |f x| ^ p.toReal := by
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  change ‖f.toLp‖ ^ p.toReal = _
  rw [lp.norm_rpow_eq_tsum hp₀ f.toLp]
  refine tsum_congr fun x ↦ ?_
  rw [Real.norm_eq_abs, graphLp_toLp_apply, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (hμ x) _),
    Real.mul_rpow (Real.rpow_nonneg (hμ x).le _) (abs_nonneg _),
    ← Real.rpow_mul (hμ x).le, one_div_mul_cancel hp₀.ne', Real.rpow_one]

/-- For finite `p ≥ 1`, `x ↦ μ x * |f x| ^ p.toReal` is summable. -/
theorem graphLp_summable_rpow [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : GraphLp V μ hμ p) :
    Summable (fun x : V ↦ μ x * |f x| ^ p.toReal) := by
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  refine ((lp.memℓp f.toLp).summable hp₀).congr fun x ↦ ?_
  rw [Real.norm_eq_abs, graphLp_toLp_apply, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (hμ x) _),
    Real.mul_rpow (Real.rpow_nonneg (hμ x).le _) (abs_nonneg _),
    ← Real.rpow_mul (hμ x).le, one_div_mul_cancel hp₀.ne', Real.rpow_one]

/-- For `p = ⊤`, `‖f‖ = ⨆ x : V, |f x|`. -/
theorem graphLp_norm_eq_ciSup (f : GraphLp V μ hμ ⊤) :
    ‖f‖ = ⨆ x : V, |f x| := by
  change ‖f.toLp‖ = _
  rw [lp.norm_eq_ciSup]
  congr 1
  ext x
  rw [Real.norm_eq_abs, graphLp_infty_toLp_apply]

/-- Pointwise bound `|f x| ≤ ‖f‖` in `GraphLp V μ hμ ⊤`. -/
theorem abs_apply_le_norm_graphLp_infty (f : GraphLp V μ hμ ⊤) (x : V) :
    |f x| ≤ ‖f‖ := by
  rw [← graphLp_infty_toLp_apply f x, ← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero f.toLp x

/-- Pointwise bound in `GraphLp V μ hμ p` when `1 ≤ p`. -/
theorem abs_apply_le_norm_graphLp [Fact (1 ≤ p)] (f : GraphLp V μ hμ p) (x : V) :
    (μ x) ^ (1 / p.toReal) * |f x| ≤ ‖f‖ := by
  have hle := lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' f.toLp x
  rw [Real.norm_eq_abs, graphLp_toLp_apply, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (hμ x) _)] at hle
  exact hle

/-- Inner product formula on `GraphLp V μ hμ 2`: `⟪f, g⟫_ℝ = ∑' x, μ x * f x * g x`. -/
theorem graphLp_inner_eq_tsum (f g : GraphLp V μ hμ 2) :
    ⟪f, g⟫_ℝ = ∑' x : V, μ x * f x * g x := by
  change ⟪f.toLp, g.toLp⟫_ℝ = _
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, graphLp_toLp_apply f x, graphLp_toLp_apply g x]
  have hsq : μ x ^ (1 / (2 : ℝ≥0∞).toReal) * μ x ^ (1 / (2 : ℝ≥0∞).toReal) = μ x := by
    rw [← Real.rpow_add (hμ x)]
    norm_num
  calc μ x ^ (1 / (2 : ℝ≥0∞).toReal) * g x * (μ x ^ (1 / (2 : ℝ≥0∞).toReal) * f x)
      = (μ x ^ (1 / (2 : ℝ≥0∞).toReal) * μ x ^ (1 / (2 : ℝ≥0∞).toReal)) * f x * g x := by ring
    _ = μ x * f x * g x := by rw [hsq]

/-- Squared norm formula on `GraphLp V μ hμ 2`: `‖f‖ ^ 2 = ∑' x, μ x * (f x) ^ 2`. -/
theorem graphLp_norm_sq_eq_tsum (f : GraphLp V μ hμ 2) :
    ‖f‖ ^ 2 = ∑' x : V, μ x * (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, graphLp_inner_eq_tsum]
  exact tsum_congr fun _ ↦ by ring

/-- Construct an element of `GraphLp V μ hμ p` (`1 ≤ p < ∞`) from `f : V → ℝ` with summable
`μ x * |f x| ^ p.toReal`. -/
noncomputable def graphLpOfFun (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (f : V → ℝ) (hf : Summable (fun x : V ↦ μ x * |f x| ^ p.toReal)) :
    GraphLp V μ hμ p :=
  ⟨⟨fun x : V ↦ (μ x) ^ (1 / p.toReal) * f x, by
    have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    change Memℓp (fun x : V ↦ (μ x) ^ (1 / p.toReal) * f x) p
    rw [memℓp_gen_iff hp₀]
    refine hf.congr fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hμ x) _),
      Real.mul_rpow (Real.rpow_nonneg (hμ x).le _) (abs_nonneg _),
      ← Real.rpow_mul (hμ x).le, one_div_mul_cancel hp₀.ne', Real.rpow_one]⟩⟩

@[simp, grind =]
lemma graphLpOfFun_apply (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (f : V → ℝ) (hf : Summable (fun x : V ↦ μ x * |f x| ^ p.toReal)) (x : V) :
    graphLpOfFun μ hμ p hp f hf x = f x :=
  mul_div_cancel_left₀ (f x) (Real.rpow_pos_of_pos (hμ x) _).ne'

/-- Construct an element of `GraphLp V μ hμ ⊤` from a bounded function `f : V → ℝ`. -/
noncomputable def graphLpInftyOfFun (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (f : V → ℝ)
    (hf : BddAbove (Set.range (fun x : V ↦ |f x|))) : GraphLp V μ hμ ⊤ :=
  ⟨⟨f, memℓp_infty hf⟩⟩

@[simp, grind =]
lemma graphLpInftyOfFun_apply (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (f : V → ℝ)
    (hf : BddAbove (Set.range (fun x : V ↦ |f x|))) (x : V) :
    graphLpInftyOfFun μ hμ f hf x = f x := by
  change f x / (μ x) ^ (1 / (⊤ : ℝ≥0∞).toReal) = f x
  simp

/-- Canonical embedding of finitely supported functions into `GraphLp V μ hμ p`. -/
noncomputable def graphLpOfFinsupp (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (p : ℝ≥0∞)
    (φ : V →₀ ℝ) : GraphLp V μ hμ p :=
  ⟨⟨fun x : V ↦ (μ x) ^ (1 / p.toReal) * φ x, by
    refine (Memℓp.of_exponent_ge ?_ zero_le)
    rw [memℓp_zero_iff]
    refine φ.support.finite_toSet.subset fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq] at hx
    exact Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by simp [h0]))⟩⟩

@[simp, grind =]
lemma graphLpOfFinsupp_apply (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (p : ℝ≥0∞) (φ : V →₀ ℝ)
    (x : V) :
    graphLpOfFinsupp μ hμ p φ x = φ x :=
  mul_div_cancel_left₀ (φ x) (Real.rpow_pos_of_pos (hμ x) _).ne'

end GraphLpSpace

section MeasureEquiv

variable {V : Type*}

private lemma lintegral_vertexWeightMeasure [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (μ : V → ℝ) (f : V → ℝ≥0∞) :
    ∫⁻ x : V, f x ∂(vertexWeightMeasure μ) = ∑' x : V, ENNReal.ofReal (μ x) * f x := by
  rw [vertexWeightMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun x ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul]

private lemma ofReal_mul_enorm_rpow {a b q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    ENNReal.ofReal a * ‖b‖ₑ ^ q = ENNReal.ofReal (a * |b| ^ q) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg b) hq,
    ← ENNReal.ofReal_mul ha]

private lemma ae_eq_iff_forall_eq_of_pos [MeasurableSpace V]
    [MeasurableSingletonClass V] {μ : V → ℝ} (hμ : ∀ x : V, 0 < μ x) {f g : V → ℝ} :
    f =ᵐ[vertexWeightMeasure μ] g ↔ ∀ x : V, f x = g x := by
  constructor
  · intro h x
    by_contra hne
    have h0 : vertexWeightMeasure μ {y : V | f y ≠ g y} = 0 := ae_iff.mp h
    have hle : vertexWeightMeasure μ {x} ≤ vertexWeightMeasure μ {y : V | f y ≠ g y} :=
      measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [h0, le_zero_iff] at hle
    exact vertexWeightMeasure_singleton_ne_zero hμ x hle
  · intro h
    exact ae_of_all _ h

private lemma memLp_graphLp [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : GraphLp V μ hμ p) :
    MemLp (f : V → ℝ) p (vertexWeightMeasure μ) := by
  rw [_root_.MeasureTheory.MemLp]
  have hae : AEStronglyMeasurable (f : V → ℝ) (vertexWeightMeasure μ) :=
    Measurable.of_discrete.aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [eLpNorm_exponent_top hae,
      eLpNormEssSup_eq_iSup (vertexWeightMeasure_singleton_ne_zero hμ)]
    obtain ⟨C, hC⟩ := (lp.memℓp f.toLp).bddAbove
    have hle : (⨆ x : V, ‖f x‖ₑ) ≤ ENNReal.ofReal C := by
      refine iSup_le fun x ↦ ?_
      have hx : |f x| ≤ C := by
        simpa [graphLp_infty_toLp_apply, Real.norm_eq_abs] using hC (Set.mem_range_self x)
      simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hx
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne_zero hp hae,
      lintegral_vertexWeightMeasure]
    have heq : (fun x : V ↦ ENNReal.ofReal (μ x) * ‖f x‖ₑ ^ p.toReal) =
        fun x : V ↦ ENNReal.ofReal (μ x * |f x| ^ p.toReal) :=
      funext fun x ↦ ofReal_mul_enorm_rpow (hμ x).le hp_pos.le
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (hμ x).le (by positivity))
      (graphLp_summable_rpow hp f)]
    exact ENNReal.ofReal_lt_top

private lemma eLpNorm_graphLp [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : GraphLp V μ hμ p) :
    (eLpNorm (f : V → ℝ) p (vertexWeightMeasure μ)).toReal = ‖f‖ := by
  have hae : AEStronglyMeasurable (f : V → ℝ) (vertexWeightMeasure μ) :=
    Measurable.of_discrete.aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [eLpNorm_exponent_top hae,
      eLpNormEssSup_eq_iSup (vertexWeightMeasure_singleton_ne_zero hμ), graphLp_norm_eq_ciSup]
    have hne_top : ∀ x : V, ENNReal.ofReal |f x| ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
    have heq : (fun x : V ↦ ‖f x‖ₑ) = fun x : V ↦ ENNReal.ofReal |f x| := by
      ext x; rw [Real.eNorm_eq_ofReal_abs]
    rw [heq, ENNReal.toReal_iSup hne_top]
    simp_rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  · have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp
    rw [eLpNorm_eq_eLpNorm' hp_ne_zero hp hae,
      eLpNorm'_eq_lintegral_eNorm, lintegral_vertexWeightMeasure]
    have heq : (fun x : V ↦ ENNReal.ofReal (μ x) * ‖f x‖ₑ ^ p.toReal) =
        fun x : V ↦ ENNReal.ofReal (μ x * |f x| ^ p.toReal) :=
      funext fun x ↦ ofReal_mul_enorm_rpow (hμ x).le hp_pos.le
    have hnn : 0 ≤ ∑' x : V, μ x * |f x| ^ p.toReal :=
      tsum_nonneg fun x ↦ mul_nonneg (hμ x).le (by positivity)
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (hμ x).le (by positivity))
      (graphLp_summable_rpow hp f),
      ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← graphLp_norm_rpow_eq_tsum hp f,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

private lemma memℓp_of_lp [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {μ : V → ℝ} (hμ : ∀ x : V, 0 < μ x) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Lp ℝ p (vertexWeightMeasure μ)) :
    Memℓp (fun x : V ↦ (μ x) ^ (1 / p.toReal) * g x) p := by
  have hae : AEStronglyMeasurable (g : V → ℝ) (vertexWeightMeasure μ) :=
    Measurable.of_discrete.aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hp
  · have hlt : eLpNorm (g : V → ℝ) ⊤ (vertexWeightMeasure μ) < ⊤ := g.prop
    rw [eLpNorm_exponent_top hae,
      eLpNormEssSup_eq_iSup (vertexWeightMeasure_singleton_ne_zero hμ)] at hlt
    have heq : (fun x : V ↦ (μ x) ^ (1 / (⊤ : ℝ≥0∞).toReal) * g x) = (g : V → ℝ) := by
      ext x; simp
    rw [heq]
    refine memℓp_infty ⟨(⨆ x : V, ‖g x‖ₑ).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, ← ENNReal.toReal_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    exact ENNReal.toReal_mono hlt.ne (le_iSup (fun y : V ↦ ‖g y‖ₑ) x)
  · have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp
    rw [memℓp_gen_iff hp_pos]
    have hlt : eLpNorm (g : V → ℝ) p (vertexWeightMeasure μ) < ⊤ := g.prop
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne_zero hp hae,
      lintegral_vertexWeightMeasure] at hlt
    have hsum : Summable (fun x : V ↦ (ENNReal.ofReal (μ x) * ‖g x‖ₑ ^ p.toReal).toReal) :=
      ENNReal.summable_toReal hlt.ne
    refine hsum.congr fun x ↦ ?_
    rw [ofReal_mul_enorm_rpow (hμ x).le hp_pos.le,
      ENNReal.toReal_ofReal (mul_nonneg (hμ x).le (by positivity)), Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (hμ x) _),
      Real.mul_rpow (Real.rpow_nonneg (hμ x).le _) (abs_nonneg _),
      ← Real.rpow_mul (hμ x).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- On a countable vertex type with discrete σ-algebra, `GraphLp V μ hμ p` is canonically
isometrically isomorphic to `MeasureTheory.Lp ℝ p (vertexWeightMeasure μ)`. -/
noncomputable def graphLpEquivLp [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    GraphLp V μ hμ p ≃ₗᵢ[ℝ] Lp ℝ p (vertexWeightMeasure μ) where
  toFun f := (memLp_graphLp f).toLp f
  invFun g := ⟨⟨fun x ↦ (μ x) ^ (1 / p.toReal) * g x, memℓp_of_lp hμ g⟩⟩
  left_inv f := by
    apply graphLp_ext
    intro x
    change (μ x) ^ (1 / p.toReal) * ((memLp_graphLp f).toLp f) x / (μ x) ^ (1 / p.toReal) = f x
    rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hμ x) _).ne']
    exact (ae_eq_iff_forall_eq_of_pos hμ).mp (MemLp.coeFn_toLp (memLp_graphLp f)) x
  right_inv g := by
    apply Lp.ext
    refine ((MemLp.coeFn_toLp _).trans ?_)
    exact (ae_eq_iff_forall_eq_of_pos hμ).mpr fun x ↦
      mul_div_cancel_left₀ (g x) (Real.rpow_pos_of_pos (hμ x) _).ne'
  map_add' f₁ f₂ := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    refine ((ae_eq_iff_forall_eq_of_pos hμ).mpr fun x ↦ graphLp_apply_add f₁ f₂ x).trans ?_
    exact (((MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm).trans
      (Lp.coeFn_add _ _).symm)
  map_smul' c f := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    refine ((ae_eq_iff_forall_eq_of_pos hμ).mpr fun x ↦ graphLp_apply_smul c f x).trans ?_
    exact (((MemLp.coeFn_toLp _).symm.const_smul c).trans
      (Lp.coeFn_smul c _).symm)
  norm_map' f := by
    change (eLpNorm (((memLp_graphLp f).toLp f : V → ℝ)) p (vertexWeightMeasure μ)).toReal = ‖f‖
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_graphLp f)), eLpNorm_graphLp f]

@[simp, grind =]
lemma graphLpEquivLp_apply_ae [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : GraphLp V μ hμ p) :
    ((graphLpEquivLp μ hμ p f : Lp ℝ p (vertexWeightMeasure μ)) : V → ℝ) =
      (f : V → ℝ) := by
  ext x
  exact (ae_eq_iff_forall_eq_of_pos hμ).mp (MemLp.coeFn_toLp (memLp_graphLp f)) x

end MeasureEquiv

end PaperLib.MeasureTheory
