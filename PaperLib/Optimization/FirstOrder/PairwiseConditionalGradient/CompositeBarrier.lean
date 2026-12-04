/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.PairwiseConditionalGradient.SelfConcordant
public import PaperLib.Optimization.FirstOrder.PairwiseConditionalGradient.Smooth

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian

/-!
# Composite Barrier Objectives on Compact Polyhedra

Compact sublevel geometry, global attainment, uniform local `L`-smoothness, Hoffman polyhedral
quadratic growth, and global linear convergence of Blended Pairwise Conditional Gradient (BPCG) for
composite logarithmically homogeneous self-concordant barrier objectives
`f(x) = h(A x) + ⟪b, x⟫_ℝ` over compact convex polyhedra `P` under standard Lean axioms:

1. **Composite barrier objective and sublevels**: `PaperLib.Optimization.compositeBarrierObj` and
   `PaperLib.Optimization.compositeBarrierSublevel`, nonemptiness, convexity, self-concordance on
   `A ⁻¹' interior K`, strict boundary separation `Disjoint S₀ (A ⁻¹' frontier K)`, closedness in
   `E`, compactness under `Bornology.IsBounded P`, positive uniform distance to `frontier K`, and
   global minimizer attainment on `P ∩ A ⁻¹' interior K`.
2. **Uniform local `L`-smoothness on `S₀`**: explicit Fréchet derivative and gradient
   `gradient f x = A.adjoint (gradient h (A x)) + b` on `A ⁻¹' interior K`, and uniform Lipschitz
   continuity of `gradient f` and quadratic upper bounds on `S₀`.
3. **Hoffman polyhedral quadratic growth on `S₀`**: exact characterization of the optimal set
   `PaperLib.Optimization.compositeBarrierOptSet` via constancy of `A x = A x*` and
   `⟪b, x⟫_ℝ = ⟪b, x*⟫_ℝ` when `h` has strictly positive-definite Hessian, plus uniform quadratic
   growth `μ * (Metric.infDist x S₀*) ^ 2 ≤ f x - f x*` for all `x ∈ S₀`.
4. **Concrete `Fin 2` non-vacuity witness**: rank-deficient linear mapping `A(x₀, x₁) = x₀ + x₁`
   from the 2D box `[1/4, 1] × [1/4, 1]` into `EuclideanSpace ℝ (Fin 1)` with
   `weightedLogBarrier ![1]` and `b = (1, 1)`, exhibiting a non-singleton optimal segment
   `x₀ + x₁ = 1` with compact `S₀` and positive Hoffman quadratic growth.
5. **Global linear convergence of BPCG**:
   `PaperLib.Optimization.exists_bpcg_linear_convergence_compositeBarrierObj` and
   `PaperLib.Optimization.exists_bpcg_linear_convergence_weightedLogBarrier`, establishing global
   minimizer attainment, existence of exact-line-search BPCG trajectories on `A ⁻¹' interior K`,
   interior feasibility invariance, and global `O(exp (-c * t))` linear convergence from any
   strictly feasible initial vertex decomposition.

## Main definitions

* `PaperLib.Optimization.compositeBarrierObj`,
  `PaperLib.Optimization.compositeBarrierSublevel`,
  `PaperLib.Optimization.compositeBarrierOptSet`: composite barrier objective
  `f(x) = h(A x) + ⟪b, x⟫_ℝ`, initial interior sublevel set `S₀`, and interior minimizer set.

## Main results

* `PaperLib.Optimization.nonempty_compositeBarrierSublevel`,
  `PaperLib.Optimization.convex_compositeBarrierSublevel`,
  `PaperLib.Optimization.disjoint_compositeBarrierSublevel_preimage_frontier`,
  `PaperLib.Optimization.isClosed_compositeBarrierSublevel`,
  `PaperLib.Optimization.isCompact_compositeBarrierSublevel`,
  `PaperLib.Optimization.exists_pos_infDist_compositeBarrierSublevel_frontier`,
  `PaperLib.Optimization.exists_isMinOn_compositeBarrierObj`: sublevel convexity, boundary
  separation, closedness, compactness, and global minimizer attainment.
* `PaperLib.Optimization.hasFDerivAt_compositeBarrierObj`,
  `PaperLib.Optimization.hasGradientAt_compositeBarrierObj`,
  `PaperLib.Optimization.gradient_compositeBarrierObj`,
  `PaperLib.Optimization.exists_lipschitz_gradient_compositeBarrierObj`: Fréchet derivative,
  adjoint gradient identity, and uniform local `L`-smoothness on `S₀`.
* `PaperLib.Optimization.compositeBarrierOptSet_eq_affine_slice`,
  `PaperLib.Optimization.exists_quadratic_growth_compositeBarrierObj`,
  `PaperLib.Optimization.exists_hasQuadraticGrowthOn_compositeBarrierObj`: affine-slice
  characterization of minimizers and Hoffman polyhedral quadratic growth on `S₀`.
* `PaperLib.Optimization.exists_bpcg_linear_convergence_compositeBarrierObj`,
  `PaperLib.Optimization.exists_bpcg_linear_convergence_weightedLogBarrier`: global linear
  convergence of exact-line-search BPCG on composite self-concordant barriers and weighted
  logarithmic orthant barriers.

## References

* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boyd_vandenberghe2004] (2004),
  Cambridge University Press, DOI `10.1017/cbo9780511804441`.
* [A. Beck, *First-Order Methods in Optimization*][beck2017] (2017), MOS-SIAM Series on
  Optimization, Society for Industrial and Applied Mathematics, DOI `10.1137/1.9781611974997`.
* [Y. Nesterov, *Lectures on Convex Optimization*][nesterov2018] (2018), Springer Optimization
  and Its Applications, Springer, DOI `10.1007/978-3-319-91578-4`.
* [Y. E. Nesterov and M. J. Todd, *On the Riemannian geometry defined by self-concordant barriers
  and interior-point methods*][nesterov_todd2002], Found. Comput. Math. **2** (2002), no. 4,
  333–361, DOI `10.1007/s102080010032`.
* [F. Bach, *Self-concordant analysis for logistic regression*][bach2010], Electron. J. Stat.
  **4** (2010), 384–414, DOI `10.1214/09-ejs521`.
* [M. Frank and P. Wolfe, *An algorithm for quadratic programming*][frank_wolfe1956], Naval
  Research Logistics Quarterly **3** (1956), no. 1–2, 95–110, DOI `10.1002/nav.3800030109`.
-/

public section

noncomputable section

open Filter InnerProductSpace Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### 1. Composite Barrier Objective, Closedness, Compactness, and Attainment -/

section CompositeSublevel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Composite barrier objective `f(x) = h (A x) + ⟪b, x⟫_ℝ` for a barrier `h : F → ℝ`, continuous
linear operator `A : E →L[ℝ] F`, and linear cost vector `b : E`. -/
def compositeBarrierObj (h : F → ℝ) (A : E →L[ℝ] F) (b : E) (x : E) : ℝ :=
  h (A x) + ⟪b, x⟫_ℝ

/-- Definitional unfolding of `PaperLib.Optimization.compositeBarrierObj`. -/
theorem compositeBarrierObj_def (h : F → ℝ) (A : E →L[ℝ] F) (b : E) (x : E) :
    compositeBarrierObj h A b x = h (A x) + ⟪b, x⟫_ℝ := by rfl

/-- Evaluation formula for `PaperLib.Optimization.compositeBarrierObj`. -/
@[simp, grind =]
theorem compositeBarrierObj_apply (h : F → ℝ) (A : E →L[ℝ] F) (b : E) (x : E) :
    compositeBarrierObj h A b x = h (A x) + ⟪b, x⟫_ℝ := by rfl

/-- Initial interior sublevel set `{x ∈ P ∩ A ⁻¹' interior K | f x ≤ f x₀}` of
`compositeBarrierObj h A b`. -/
def compositeBarrierSublevel (h : F → ℝ) (K : ProperCone ℝ F) (A : E →L[ℝ] F) (b : E)
    (P : Set E) (x₀ : E) : Set E :=
  {x ∈ P ∩ A ⁻¹' interior (K : Set F) |
    compositeBarrierObj h A b x ≤ compositeBarrierObj h A b x₀}

/-- Definitional unfolding of `PaperLib.Optimization.compositeBarrierSublevel`. -/
theorem compositeBarrierSublevel_def (h : F → ℝ) (K : ProperCone ℝ F) (A : E →L[ℝ] F) (b : E)
    (P : Set E) (x₀ : E) :
    compositeBarrierSublevel h K A b P x₀ =
      {x ∈ P ∩ A ⁻¹' interior (K : Set F) |
        compositeBarrierObj h A b x ≤ compositeBarrierObj h A b x₀} := by rfl

/-- Membership characterization for `PaperLib.Optimization.compositeBarrierSublevel`. -/
@[simp, grind =]
theorem mem_compositeBarrierSublevel_iff {h : F → ℝ} {K : ProperCone ℝ F} {A : E →L[ℝ] F}
    {b : E} {P : Set E} {x₀ x : E} :
    x ∈ compositeBarrierSublevel h K A b P x₀ ↔
      (x ∈ P ∧ A x ∈ interior (K : Set F)) ∧
        compositeBarrierObj h A b x ≤ compositeBarrierObj h A b x₀ := .rfl

/-- `compositeBarrierObj h A b` is `M`-self-concordant on `A ⁻¹' interior (K : Set F)` whenever `h`
is a `(θ, M)`-logarithmically homogeneous barrier on `K`. -/
theorem IsParamLogHomogeneousBarrier.isSelfConcordantOn_compositeBarrierObj {h : F → ℝ}
    {K : ProperCone ℝ F} {θ M : ℝ} (hh : IsParamLogHomogeneousBarrier h K θ M)
    (A : E →L[ℝ] F) (b : E) :
    IsSelfConcordantOn (compositeBarrierObj h A b) (A ⁻¹' interior (K : Set F)) M :=
  hh.isSelfConcordantOn.comp_continuousLinearMap_add_inner A b

/-- The anchor point `x₀` belongs to `compositeBarrierSublevel` whenever `x₀ ∈ P` and
`A x₀ ∈ interior (K : Set F)`. -/
theorem mem_compositeBarrierSublevel_self {h : F → ℝ} {K : ProperCone ℝ F} {A : E →L[ℝ] F}
    {b : E} {P : Set E} {x₀ : E} (hx₀P : x₀ ∈ P) (hx₀K : A x₀ ∈ interior (K : Set F)) :
    x₀ ∈ compositeBarrierSublevel h K A b P x₀ :=
  ⟨⟨hx₀P, hx₀K⟩, le_rfl⟩

/-- Nonemptiness of `compositeBarrierSublevel` for any feasible interior anchor `x₀`. -/
theorem nonempty_compositeBarrierSublevel {h : F → ℝ} {K : ProperCone ℝ F} {A : E →L[ℝ] F}
    {b : E} {P : Set E} {x₀ : E} (hx₀P : x₀ ∈ P) (hx₀K : A x₀ ∈ interior (K : Set F)) :
    (compositeBarrierSublevel h K A b P x₀).Nonempty :=
  ⟨x₀, mem_compositeBarrierSublevel_self hx₀P hx₀K⟩

/-- Inclusion `compositeBarrierSublevel h K A b P x₀ ⊆ P`. -/
theorem compositeBarrierSublevel_subset_polyhedron {h : F → ℝ} {K : ProperCone ℝ F}
    {A : E →L[ℝ] F} {b : E} {P : Set E} {x₀ : E} :
    compositeBarrierSublevel h K A b P x₀ ⊆ P := fun _ hx ↦ hx.1.1

/-- Inclusion `compositeBarrierSublevel h K A b P x₀ ⊆ A ⁻¹' interior (K : Set F)`. -/
theorem compositeBarrierSublevel_subset_preimage_interior {h : F → ℝ} {K : ProperCone ℝ F}
    {A : E →L[ℝ] F} {b : E} {P : Set E} {x₀ : E} :
    compositeBarrierSublevel h K A b P x₀ ⊆ A ⁻¹' interior (K : Set F) := fun _ hx ↦ hx.1.2

/-- Disjointness of `compositeBarrierSublevel` from `A ⁻¹' frontier (K : Set F)`. -/
theorem disjoint_compositeBarrierSublevel_preimage_frontier {h : F → ℝ} {K : ProperCone ℝ F}
    {A : E →L[ℝ] F} {b : E} {P : Set E} {x₀ : E} :
    Disjoint (compositeBarrierSublevel h K A b P x₀) (A ⁻¹' frontier (K : Set F)) := by
  rw [Set.disjoint_left]
  intro x hx hfr
  exact (mem_frontier_properCone_iff.mp hfr).2 hx.1.2

/-- Convexity of `compositeBarrierSublevel` whenever `P` is convex and `h` is convex on
`interior (K : Set F)`. -/
theorem convex_compositeBarrierSublevel {h : F → ℝ} {K : ProperCone ℝ F} {A : E →L[ℝ] F}
    {b : E} {P : Set E} {x₀ : E} (hP : Convex ℝ P)
    (hh_conv : ConvexOn ℝ (interior (K : Set F)) h) :
    Convex ℝ (compositeBarrierSublevel h K A b P x₀) := by
  have hdom_conv : Convex ℝ (P ∩ A ⁻¹' interior (K : Set F)) :=
    hP.inter (K.convex.interior.linear_preimage A.toLinearMap)
  have hf_conv : ConvexOn ℝ (P ∩ A ⁻¹' interior (K : Set F)) (compositeBarrierObj h A b) := by
    have h1 : ConvexOn ℝ (A ⁻¹' interior (K : Set F)) (fun x ↦ h (A x)) :=
      hh_conv.comp_linearMap A.toLinearMap
    have h2 : ConvexOn ℝ (P ∩ A ⁻¹' interior (K : Set F)) (fun x ↦ h (A x)) :=
      h1.subset Set.inter_subset_right hdom_conv
    have h3 : ConvexOn ℝ (P ∩ A ⁻¹' interior (K : Set F)) (innerSL ℝ b) :=
      LinearMap.convexOn (innerSL ℝ b).toLinearMap hdom_conv
    exact h2.add h3
  intro x hx y hy u v hu hv huv
  refine ⟨hdom_conv hx.1 hy.1 hu hv huv, ?_⟩
  calc compositeBarrierObj h A b (u • x + v • y)
      ≤ u * compositeBarrierObj h A b x + v * compositeBarrierObj h A b y := by
        simpa only [smul_eq_mul] using hf_conv.2 hx.1 hy.1 hu hv huv
    _ ≤ u * compositeBarrierObj h A b x₀ + v * compositeBarrierObj h A b x₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 hu) (mul_le_mul_of_nonneg_left hy.2 hv)
    _ = (u + v) * compositeBarrierObj h A b x₀ := by ring
    _ = compositeBarrierObj h A b x₀ := by rw [huv, one_mul]

/-- Closedness of `compositeBarrierSublevel h K A b P x₀` in `E` whenever `P` is closed and `h` is
a `(θ, M)`-logarithmically homogeneous barrier on `K`: barrier blow-up prevents any sequence in
`S₀` from converging to `A ⁻¹' frontier K`. -/
theorem isClosed_compositeBarrierSublevel {h : F → ℝ} {K : ProperCone ℝ F} {θ M : ℝ}
    (hh : IsParamLogHomogeneousBarrier h K θ M) {A : E →L[ℝ] F} {b : E} {P : Set E}
    (hP_closed : IsClosed P) (x₀ : E) :
    IsClosed (compositeBarrierSublevel h K A b P x₀) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq xBar hseq hlim
  have hxBarP : xBar ∈ P :=
    hP_closed.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ (hseq k).1.1)
  have hAx_seq : ∀ k, A (seq k) ∈ interior (K : Set F) := fun k ↦ (hseq k).1.2
  have hAx_lim : Tendsto (fun k ↦ A (seq k)) atTop (𝓝 (A xBar)) :=
    (A.continuous.tendsto xBar).comp hlim
  have hAxBar_memK : A xBar ∈ (K : Set F) :=
    K.isClosed.mem_of_tendsto hAx_lim (Eventually.of_forall fun k ↦ interior_subset (hAx_seq k))
  have hAxBar_int : A xBar ∈ interior (K : Set F) := by
    by_contra hnot_int
    have hfr : A xBar ∈ frontier (K : Set F) :=
      mem_frontier_properCone_iff.mpr ⟨hAxBar_memK, hnot_int⟩
    have hblow : Tendsto (fun k ↦ h (A (seq k))) atTop atTop :=
      hh.tendsto_atTop_of_mem_frontier hfr hAx_seq hAx_lim
    have hb_lim : Tendsto (fun k ↦ ⟪b, seq k⟫_ℝ) atTop (𝓝 ⟪b, xBar⟫_ℝ) :=
      ((innerSL ℝ b).continuous.tendsto xBar).comp hlim
    have hf_top : Tendsto (fun k ↦ compositeBarrierObj h A b (seq k)) atTop atTop :=
      hblow.atTop_add hb_lim
    have hev_gt : ∀ᶠ k in atTop, compositeBarrierObj h A b x₀ <
        compositeBarrierObj h A b (seq k) :=
      (tendsto_atTop.mp hf_top (compositeBarrierObj h A b x₀ + 1)).mono fun _ hk ↦ by linarith
    obtain ⟨k, hk⟩ := (hev_gt.and (Eventually.of_forall fun n ↦ (hseq n).2)).exists
    exact hk.1.not_ge hk.2
  have hh_cont : ContinuousAt h (A xBar) :=
    hh.isSelfConcordantOn.contDiffOn.continuousOn.continuousAt
      (isOpen_interior.mem_nhds hAxBar_int)
  have hf_lim : Tendsto (fun k ↦ compositeBarrierObj h A b (seq k)) atTop
      (𝓝 (compositeBarrierObj h A b xBar)) :=
    (hh_cont.tendsto.comp hAx_lim).add (((innerSL ℝ b).continuous.tendsto xBar).comp hlim)
  exact ⟨⟨hxBarP, hAxBar_int⟩,
    le_of_tendsto hf_lim (Eventually.of_forall fun k ↦ (hseq k).2)⟩

/-- Closure of `S₀` is strictly disjoint from `A ⁻¹' frontier (K : Set F)`. -/
theorem closure_compositeBarrierSublevel_disjoint_frontier {h : F → ℝ} {K : ProperCone ℝ F}
    {θ M : ℝ} (hh : IsParamLogHomogeneousBarrier h K θ M) {A : E →L[ℝ] F} {b : E} {P : Set E}
    (hP_closed : IsClosed P) (x₀ : E) :
    Disjoint (closure (compositeBarrierSublevel h K A b P x₀))
      (A ⁻¹' frontier (K : Set F)) := by
  rw [(isClosed_compositeBarrierSublevel hh hP_closed x₀).closure_eq]
  exact disjoint_compositeBarrierSublevel_preimage_frontier

/-- In a finite-dimensional real Hilbert space, if `P` is closed and bounded (for example a bounded
convex polyhedron), then `compositeBarrierSublevel h K A b P x₀` is compact. -/
theorem isCompact_compositeBarrierSublevel [FiniteDimensional ℝ E] {h : F → ℝ}
    {K : ProperCone ℝ F} {θ M : ℝ} (hh : IsParamLogHomogeneousBarrier h K θ M) {A : E →L[ℝ] F}
    {b : E} {P : Set E} (hP_closed : IsClosed P) (hP_bdd : Bornology.IsBounded P) (x₀ : E) :
    IsCompact (compositeBarrierSublevel h K A b P x₀) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_compositeBarrierSublevel hh hP_closed x₀)
    (hP_bdd.subset compositeBarrierSublevel_subset_polyhedron)

/-- When `P` is a bounded `TauCeti.IsConvexPolyhedron` in finite dimensions, `S₀` is compact. -/
theorem isCompact_compositeBarrierSublevel_of_polyhedron [FiniteDimensional ℝ E] {h : F → ℝ}
    {K : ProperCone ℝ F} {θ M : ℝ} (hh : IsParamLogHomogeneousBarrier h K θ M) {A : E →L[ℝ] F}
    {b : E} {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hP_bdd : Bornology.IsBounded P)
    (x₀ : E) : IsCompact (compositeBarrierSublevel h K A b P x₀) :=
  isCompact_compositeBarrierSublevel hh hP.isClosed hP_bdd x₀

/-- Strict positive uniform distance from `A '' S₀` to `frontier (K : Set F)` whenever
`(frontier (K : Set F)).Nonempty` and `x₀` is strictly feasible. -/
theorem exists_pos_infDist_compositeBarrierSublevel_frontier [FiniteDimensional ℝ E] {h : F → ℝ}
    {K : ProperCone ℝ F} {θ M : ℝ} (hh : IsParamLogHomogeneousBarrier h K θ M) {A : E →L[ℝ] F}
    {b : E} {P : Set E} (hP_closed : IsClosed P) (hP_bdd : Bornology.IsBounded P) {x₀ : E}
    (hx₀P : x₀ ∈ P) (hx₀K : A x₀ ∈ interior (K : Set F))
    (hfr_ne : (frontier (K : Set F)).Nonempty) :
    ∃ δ > 0, ∀ x ∈ compositeBarrierSublevel h K A b P x₀,
      δ ≤ Metric.infDist (A x) (frontier (K : Set F)) := by
  let S₀ := compositeBarrierSublevel h K A b P x₀
  have hS₀_comp : IsCompact S₀ := isCompact_compositeBarrierSublevel hh hP_closed hP_bdd x₀
  have hS₀_ne : S₀.Nonempty := nonempty_compositeBarrierSublevel hx₀P hx₀K
  let φ : E → ℝ := fun x ↦ Metric.infDist (A x) (frontier (K : Set F))
  have hφ_cont : ContinuousOn φ S₀ :=
    ((Metric.continuous_infDist_pt (frontier (K : Set F))).comp A.continuous).continuousOn
  obtain ⟨xMin, hxMin, hmin⟩ := hS₀_comp.exists_isMinOn hS₀_ne hφ_cont
  have hpos : 0 < φ xMin := by
    rw [← isClosed_frontier.notMem_iff_infDist_pos hfr_ne]
    intro hmem
    exact (mem_frontier_properCone_iff.mp hmem).2 hxMin.1.2
  exact ⟨φ xMin, hpos, fun x hx ↦ hmin hx⟩

/-- **Global minimizer attainment**: for a bounded closed feasible set `P` (such as a compact
polyhedron) with a strictly feasible point `x₀ ∈ P ∩ A ⁻¹' interior K`, `compositeBarrierObj h A b`
attains its global minimum over `P ∩ A ⁻¹' interior (K : Set F)` at a point `xStar ∈ S₀`. -/
theorem exists_isMinOn_compositeBarrierObj [FiniteDimensional ℝ E] {h : F → ℝ}
    {K : ProperCone ℝ F} {θ M : ℝ} (hh : IsParamLogHomogeneousBarrier h K θ M) {A : E →L[ℝ] F}
    {b : E} {P : Set E} (hP_closed : IsClosed P) (hP_bdd : Bornology.IsBounded P) {x₀ : E}
    (hx₀P : x₀ ∈ P) (hx₀K : A x₀ ∈ interior (K : Set F)) :
    ∃ xStar ∈ compositeBarrierSublevel h K A b P x₀,
      IsMinOn (compositeBarrierObj h A b) (P ∩ A ⁻¹' interior (K : Set F)) xStar := by
  let S₀ := compositeBarrierSublevel h K A b P x₀
  have hS₀_comp : IsCompact S₀ := isCompact_compositeBarrierSublevel hh hP_closed hP_bdd x₀
  have hS₀_ne : S₀.Nonempty := nonempty_compositeBarrierSublevel hx₀P hx₀K
  have hf_cont : ContinuousOn (compositeBarrierObj h A b) S₀ := by
    intro x hx
    have hh_cont : ContinuousAt h (A x) :=
      hh.isSelfConcordantOn.contDiffOn.continuousOn.continuousAt (isOpen_interior.mem_nhds hx.1.2)
    exact ((hh_cont.comp A.continuous.continuousAt).add
      (innerSL ℝ b).continuous.continuousAt).continuousWithinAt
  obtain ⟨xStar, hxStar_S₀, hmin_S₀⟩ := hS₀_comp.exists_isMinOn hS₀_ne hf_cont
  refine ⟨xStar, hxStar_S₀, fun x hx ↦ ?_⟩
  by_cases hle : compositeBarrierObj h A b x ≤ compositeBarrierObj h A b x₀
  · exact hmin_S₀ ⟨hx, hle⟩
  · push Not at hle
    exact (hmin_S₀ (mem_compositeBarrierSublevel_self hx₀P hx₀K)).trans hle.le

end CompositeSublevel

/-! ### 2. Uniform Local `L`-Smoothness on `S₀` -/

section LocalSmoothness

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Fréchet derivative of `compositeBarrierObj h A b` at `x ∈ A ⁻¹' U` when `h` is `C¹` on open
`U`. -/
theorem hasFDerivAt_compositeBarrierObj {h : F → ℝ} {U : Set F} (hU : IsOpen U)
    (hh : ContDiffOn ℝ 1 h U) (A : E →L[ℝ] F) (b : E) {x : E} (hx : A x ∈ U) :
    HasFDerivAt (compositeBarrierObj h A b)
      ((fderiv ℝ h (A x)).comp A + innerSL ℝ b) x := by
  have hh_diff : DifferentiableAt ℝ h (A x) :=
    (hh.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  exact (hh_diff.hasFDerivAt.comp x A.hasFDerivAt).add (innerSL ℝ b).hasFDerivAt

/-- Gradient formula
`HasGradientAt (compositeBarrierObj h A b) (A.adjoint (gradient h (A x)) + b) x`
for complete Hilbert spaces `E, F`. -/
theorem hasGradientAt_compositeBarrierObj [CompleteSpace E] [CompleteSpace F] {h : F → ℝ}
    {U : Set F} (hU : IsOpen U) (hh : ContDiffOn ℝ 1 h U) (A : E →L[ℝ] F) (b : E) {x : E}
    (hx : A x ∈ U) :
    HasGradientAt (compositeBarrierObj h A b) (A.adjoint (gradient h (A x)) + b) x := by
  have hh_diff : DifferentiableAt ℝ h (A x) :=
    (hh.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hg_h : HasGradientAt h (gradient h (A x)) (A x) := hh_diff.hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hg_h ⊢
  refine (hasFDerivAt_compositeBarrierObj hU hh A b hx).congr_fderiv ?_
  rw [hg_h.fderiv]
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply,
    innerSL_apply_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left]

/-- Explicit gradient identity
`gradient (compositeBarrierObj h A b) x = A.adjoint (gradient h (A x)) + b` for `A x ∈ U`. -/
theorem gradient_compositeBarrierObj [CompleteSpace E] [CompleteSpace F] {h : F → ℝ}
    {U : Set F} (hU : IsOpen U) (hh : ContDiffOn ℝ 1 h U) (A : E →L[ℝ] F) (b : E) {x : E}
    (hx : A x ∈ U) :
    gradient (compositeBarrierObj h A b) x = A.adjoint (gradient h (A x)) + b :=
  (hasGradientAt_compositeBarrierObj hU hh A b hx).gradient

/-- **Uniform local `L`-smoothness of `compositeBarrierObj` on `S₀`**: when `E` is
finite-dimensional, `P` is convex, closed, and bounded with a
strictly feasible anchor `x₀`, and `h` is a `(θ, M)`-LHSCB on `K`, there exists `L > 0` giving
uniform `L`-Lipschitz gradients and quadratic upper bounds on `S₀`. -/
theorem exists_lipschitz_gradient_compositeBarrierObj [FiniteDimensional ℝ E]
    {h : F → ℝ} {K : ProperCone ℝ F} {θ M : ℝ} (hh : IsParamLogHomogeneousBarrier h K θ M)
    {A : E →L[ℝ] F} {b : E} {P : Set E} (hP_conv : Convex ℝ P) (hP_closed : IsClosed P)
    (hP_bdd : Bornology.IsBounded P) {x₀ : E} (hx₀P : x₀ ∈ P)
    (hx₀K : A x₀ ∈ interior (K : Set F)) :
    ∃ L > 0,
      (∀ x ∈ compositeBarrierSublevel h K A b P x₀,
        ∀ y ∈ compositeBarrierSublevel h K A b P x₀,
          ‖gradient (compositeBarrierObj h A b) x -
            gradient (compositeBarrierObj h A b) y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ compositeBarrierSublevel h K A b P x₀,
        ∀ y ∈ compositeBarrierSublevel h K A b P x₀,
          compositeBarrierObj h A b y ≤
            compositeBarrierObj h A b x +
              ⟪gradient (compositeBarrierObj h A b) x, y - x⟫_ℝ +
              (L / 2) * ‖y - x‖ ^ 2) := by
  let S₀ := compositeBarrierSublevel h K A b P x₀
  let f := compositeBarrierObj h A b
  let U : Set E := A ⁻¹' interior (K : Set F)
  have hf_sc : IsSelfConcordantOn f U M := hh.isSelfConcordantOn_compositeBarrierObj A b
  have hU_open : IsOpen U := hf_sc.isOpen
  have hS₀_comp : IsCompact S₀ := isCompact_compositeBarrierSublevel hh hP_closed hP_bdd x₀
  have hS₀_conv : Convex ℝ S₀ :=
    convex_compositeBarrierSublevel hP_conv hh.isSelfConcordantOn.convexOn
  have hS₀_sub : S₀ ⊆ U := compositeBarrierSublevel_subset_preimage_interior
  have hf2 : ContDiffOn ℝ 2 f U := hf_sc.contDiffOn.of_le (by norm_num)
  have hfd_cd1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf2.fderiv_of_isOpen hU_open (by norm_num)
  have hfderiv2_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ f) z‖) S₀ := by
    intro z hz
    have hc := (hfd_cd1.continuousOn_fderiv_of_isOpen hU_open (by norm_num)).continuousWithinAt
      (hS₀_sub hz)
    exact hc.norm.mono hS₀_sub
  have hS₀_ne : S₀.Nonempty := nonempty_compositeBarrierSublevel hx₀P hx₀K
  obtain ⟨zMax, _, hmax⟩ := hS₀_comp.exists_isMaxOn hS₀_ne hfderiv2_cont
  let L : ℝ := max 1 ‖fderiv ℝ (fderiv ℝ f) zMax‖
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_d2 : ∀ z ∈ S₀, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L := fun z hz ↦
    (hmax hz).trans (le_max_right _ _)
  have hlip : ∀ x ∈ S₀, ∀ y ∈ S₀, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    have hdiff_fd : ∀ z ∈ S₀, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz ↦
      (hfd_cd1.contDiffAt (hU_open.mem_nhds (hS₀_sub hz))).differentiableAt one_ne_zero
    have hfd_lip := hS₀_conv.norm_image_sub_le_of_norm_fderiv_le hdiff_fd hnorm_d2 hy hx
    have hgx : fderiv ℝ f x = InnerProductSpace.toDual ℝ E (gradient f x) :=
      ((hf2.contDiffAt (hU_open.mem_nhds (hS₀_sub hx))).differentiableAt
        (by norm_num)).hasGradientAt.hasFDerivAt.fderiv
    have hgy : fderiv ℝ f y = InnerProductSpace.toDual ℝ E (gradient f y) :=
      ((hf2.contDiffAt (hU_open.mem_nhds (hS₀_sub hy))).differentiableAt
        (by norm_num)).hasGradientAt.hasFDerivAt.fderiv
    rw [hgx, hgy, ← map_sub, LinearIsometryEquiv.norm_map] at hfd_lip
    exact hfd_lip
  refine ⟨L, hL_pos, hlip, fun x hx y hy ↦ ?_⟩
  have hrem := Convex.norm_taylorRemainder_le_of_convex hU_open hf2 hS₀_conv hS₀_sub hnorm_d2 hy hx
  have hd_x : DifferentiableAt ℝ f x :=
    (hf2.contDiffAt (hU_open.mem_nhds (hS₀_sub hx))).differentiableAt (by norm_num)
  have htr : Convex.taylorRemainder f y x = f y - f x - ⟪gradient f x, y - x⟫_ℝ := by
    rw [hd_x.hasGradientAt.hasFDerivAt.taylorRemainder_eq, toDual_apply_apply]
  rw [htr, Real.norm_eq_abs] at hrem
  linarith [le_abs_self (f y - f x - ⟪gradient f x, y - x⟫_ℝ)]

end LocalSmoothness

/-! ### 3. Hoffman Polyhedral Quadratic Growth on `S₀` -/

section PolyhedralQuadraticGrowth

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Set of global minimizers of `compositeBarrierObj h A b` over
`P ∩ A ⁻¹' interior (K : Set F)`. -/
def compositeBarrierOptSet (h : F → ℝ) (K : ProperCone ℝ F) (A : E →L[ℝ] F) (b : E)
    (P : Set E) : Set E :=
  {x ∈ P ∩ A ⁻¹' interior (K : Set F) |
    IsMinOn (compositeBarrierObj h A b) (P ∩ A ⁻¹' interior (K : Set F)) x}

/-- Definitional unfolding of `PaperLib.Optimization.compositeBarrierOptSet`. -/
theorem compositeBarrierOptSet_def (h : F → ℝ) (K : ProperCone ℝ F) (A : E →L[ℝ] F) (b : E)
    (P : Set E) :
    compositeBarrierOptSet h K A b P =
      {x ∈ P ∩ A ⁻¹' interior (K : Set F) |
        IsMinOn (compositeBarrierObj h A b) (P ∩ A ⁻¹' interior (K : Set F)) x} := by rfl

/-- When `h` has strictly positive-definite Hessian on `interior (K : Set F)` and `P` is convex,
`A x` and `⟪b, x⟫_ℝ` are constant across all minimizers: for any fixed minimizer
`xStar ∈ compositeBarrierOptSet h K A b P`,
`compositeBarrierOptSet h K A b P = {x ∈ P | A x = A xStar ∧ ⟪b, x⟫_ℝ = ⟪b, xStar⟫_ℝ}`. -/
theorem compositeBarrierOptSet_eq_affine_slice {h : F → ℝ} {K : ProperCone ℝ F} {θ M : ℝ}
    (hh : IsParamLogHomogeneousBarrier h K θ M)
    (hpos : ∀ z ∈ interior (K : Set F), ∀ v : F, v ≠ 0 → 0 < iteratedFDeriv ℝ 2 h z ![v, v])
    {A : E →L[ℝ] F} {b : E} {P : Set E} (hP_conv : Convex ℝ P) {xStar : E}
    (hxStar : xStar ∈ compositeBarrierOptSet h K A b P) :
    compositeBarrierOptSet h K A b P =
      {x ∈ P | A x = A xStar ∧ ⟪b, x⟫_ℝ = ⟪b, xStar⟫_ℝ} := by
  have hh_strict : StrictConvexOn ℝ (interior (K : Set F)) h := by
    refine Convex.strictConvexOn_of_hessian_pos isOpen_interior K.convex.interior
      (hh.isSelfConcordantOn.contDiffOn.of_le (by norm_num)) fun z hz v hv ↦ ?_
    rw [← iteratedFDeriv_two_eq_fderiv_fderiv]
    exact hpos z hz v hv
  ext x
  refine ⟨fun hx ↦ ⟨hx.1.1, ?_⟩, fun ⟨hxP, hAx, hbx⟩ ↦ ?_⟩
  · have hval_eq : compositeBarrierObj h A b x = compositeBarrierObj h A b xStar :=
      le_antisymm (hx.2 hxStar.1) (hxStar.2 hx.1)
    have hval_raw : h (A x) + ⟪b, x⟫_ℝ = h (A xStar) + ⟪b, xStar⟫_ℝ := hval_eq
    have hAx_eq : A x = A xStar := by
      by_contra hne
      let mid : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar
      have hmid_P : mid ∈ P := hP_conv hx.1.1 hxStar.1.1 (by norm_num) (by norm_num) (by norm_num)
      have hmid_K : A mid ∈ interior (K : Set F) := by
        rw [map_add, map_smul, map_smul]
        exact K.convex.interior hx.1.2 hxStar.1.2 (by norm_num) (by norm_num) (by norm_num)
      have hstrict := hh_strict.2 hx.1.2 hxStar.1.2 hne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hmid_lt : compositeBarrierObj h A b mid < compositeBarrierObj h A b xStar := by
        simp only [compositeBarrierObj_apply, mid, map_add, map_smul, inner_add_right,
          inner_smul_right, smul_eq_mul] at hstrict ⊢
        linarith [hval_raw]
      exact hmid_lt.not_ge (hxStar.2 ⟨hmid_P, hmid_K⟩)
    refine ⟨hAx_eq, ?_⟩
    rw [hAx_eq] at hval_raw
    linarith
  · have hx_int : A x ∈ interior (K : Set F) := by rw [hAx]; exact hxStar.1.2
    have hval : compositeBarrierObj h A b x = compositeBarrierObj h A b xStar := by
      simp [compositeBarrierObj_apply, hAx, hbx]
    refine ⟨⟨hxP, hx_int⟩, fun y hy ↦ ?_⟩
    rw [hval]
    exact hxStar.2 hy

/-- Under `xStar ∈ S₀` with `IsMinOn f (P ∩ A ⁻¹' interior K) xStar`, every optimal point in
`compositeBarrierOptSet h K A b P` automatically lies in `S₀`. -/
theorem compositeBarrierOptSet_subset_sublevel {h : F → ℝ} {K : ProperCone ℝ F}
    {A : E →L[ℝ] F} {b : E} {P : Set E} {x₀ xStar : E}
    (hxStar_S₀ : xStar ∈ compositeBarrierSublevel h K A b P x₀)
    (hmin : IsMinOn (compositeBarrierObj h A b) (P ∩ A ⁻¹' interior (K : Set F)) xStar) :
    compositeBarrierOptSet h K A b P ⊆ compositeBarrierSublevel h K A b P x₀ := by
  intro x hx
  exact ⟨hx.1, (le_antisymm (hx.2 hxStar_S₀.1) (hmin hx.1)).trans_le hxStar_S₀.2⟩

/-- **Hoffman polyhedral quadratic growth on `S₀`**: let `E, F` be finite-dimensional real Hilbert
spaces, `P ⊆ E` a bounded `TauCeti.IsConvexPolyhedron`, `h : F → ℝ` a `(θ, M)`-LHSCB on `K` whose
Hessian is strictly positive definite on `interior (K : Set F)`, and `x₀ ∈ P` with
`A x₀ ∈ interior (K : Set F)`. Then `compositeBarrierOptSet h K A b P` is nonempty, closed, and
contained in `S₀`, and there exists `μ > 0` such that
`μ * (Metric.infDist x (compositeBarrierOptSet h K A b P)) ^ 2 ≤
  compositeBarrierObj h A b x - compositeBarrierObj h A b xStar`
for all `xStar ∈ compositeBarrierOptSet h K A b P` and
`x ∈ compositeBarrierSublevel h K A b P x₀`. -/
theorem exists_quadratic_growth_compositeBarrierObj [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {h : F → ℝ} {K : ProperCone ℝ F} {θ M : ℝ}
    (hh : IsParamLogHomogeneousBarrier h K θ M)
    (hpos : ∀ z ∈ interior (K : Set F), ∀ v : F, v ≠ 0 → 0 < iteratedFDeriv ℝ 2 h z ![v, v])
    {A : E →L[ℝ] F} {b : E} {P : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    (hP_bdd : Bornology.IsBounded P) {x₀ : E} (hx₀P : x₀ ∈ P)
    (hx₀K : A x₀ ∈ interior (K : Set F)) :
    (compositeBarrierOptSet h K A b P).Nonempty ∧
      IsClosed (compositeBarrierOptSet h K A b P) ∧
      compositeBarrierOptSet h K A b P ⊆ compositeBarrierSublevel h K A b P x₀ ∧
      ∃ μ > 0, ∀ xStar ∈ compositeBarrierOptSet h K A b P,
        ∀ x ∈ compositeBarrierSublevel h K A b P x₀,
          μ * (Metric.infDist x (compositeBarrierOptSet h K A b P)) ^ 2 ≤
            compositeBarrierObj h A b x - compositeBarrierObj h A b xStar := by
  let S₀ := compositeBarrierSublevel h K A b P x₀
  let Sopt := compositeBarrierOptSet h K A b P
  let f := compositeBarrierObj h A b
  obtain ⟨xStar₀, hxStar₀_S₀, hxStar₀_min⟩ :=
    exists_isMinOn_compositeBarrierObj hh hP.isClosed hP_bdd hx₀P hx₀K
  have hxStar₀_opt : xStar₀ ∈ Sopt := ⟨hxStar₀_S₀.1, hxStar₀_min⟩
  have hSopt_ne : Sopt.Nonempty := ⟨xStar₀, hxStar₀_opt⟩
  have hSopt_sub : Sopt ⊆ S₀ := compositeBarrierOptSet_subset_sublevel hxStar₀_S₀ hxStar₀_min
  let T : E →L[ℝ] WithLp 2 (F × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ F ℝ).symm.toContinuousLinearMap.comp
      (A.prod (innerSL ℝ b))
  have hSopt_slice : Sopt = {x ∈ P | T x = T xStar₀} := by
    change compositeBarrierOptSet h K A b P = _
    rw [compositeBarrierOptSet_eq_affine_slice hh hpos hP.convex hxStar₀_opt]
    ext x
    simp only [Set.mem_sep_iff, T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
      innerSL_apply_apply]
  have hSopt_poly : TauCeti.IsConvexPolyhedron Sopt := by
    rw [hSopt_slice]
    exact TauCeti.isConvexPolyhedron_inter_affine hP T (T xStar₀)
  have hSopt_closed : IsClosed Sopt := hSopt_poly.isClosed
  have hS₀_comp : IsCompact S₀ := isCompact_compositeBarrierSublevel hh hP.isClosed hP_bdd x₀
  have hS₀_conv : Convex ℝ S₀ :=
    convex_compositeBarrierSublevel hP.convex hh.isSelfConcordantOn.convexOn
  let K_img : Set F := A '' S₀
  have hK_img_comp : IsCompact K_img := hS₀_comp.image A.continuous
  have hK_img_conv : Convex ℝ K_img := hS₀_conv.linear_image A.toLinearMap
  have hK_img_sub : K_img ⊆ interior (K : Set F) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1.2
  have hh2 : ContDiffOn ℝ 2 h (interior (K : Set F)) :=
    hh.isSelfConcordantOn.contDiffOn.of_le (by norm_num)
  have hpos_fd : ∀ z ∈ interior (K : Set F), ∀ v : F, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ h) z v v := fun z hz v hv ↦ by
    rw [← iteratedFDeriv_two_eq_fderiv_fderiv]
    exact hpos z hz v hv
  obtain ⟨c_h, hc_h_pos, hc_h_coerc⟩ :=
    Convex.exists_hessian_coercive_on_compact isOpen_interior hh2 hpos_fd hK_img_comp hK_img_sub
  have hbreg_lower : ∀ x ∈ S₀,
      (c_h / 2) * ‖A x - A xStar₀‖ ^ 2 ≤
        h (A x) - h (A xStar₀) - fderiv ℝ h (A xStar₀) (A x - A xStar₀) := fun x hx ↦ by
    have htr := Convex.quadratic_le_taylorRemainder_of_convex isOpen_interior hh2 hK_img_conv
      hK_img_sub hc_h_coerc ⟨x, hx, rfl⟩ ⟨xStar₀, hxStar₀_S₀, rfl⟩
    rwa [Convex.taylorRemainder_def] at htr
  have hf_diff_star : HasFDerivAt f ((fderiv ℝ h (A xStar₀)).comp A + innerSL ℝ b) xStar₀ :=
    hasFDerivAt_compositeBarrierObj isOpen_interior (hh2.of_le (by norm_num)) A b hxStar₀_S₀.1.2
  have hfirst_order : ∀ y ∈ P,
      0 ≤ fderiv ℝ h (A xStar₀) (A (y - xStar₀)) + ⟪b, y - xStar₀⟫_ℝ := by
    intro y hyP
    let γ : ℝ → E := fun t ↦ xStar₀ + t • (y - xStar₀)
    have hγ0_eq : γ 0 = xStar₀ := by simp [γ]
    have hγ0 : A (γ 0) ∈ interior (K : Set F) := by simpa [hγ0_eq] using hxStar₀_S₀.1.2
    have hopen_t : IsOpen (γ ⁻¹' (A ⁻¹' interior (K : Set F))) :=
      (isOpen_interior.preimage A.continuous).preimage (by fun_prop)
    have hev_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ P ∩ A ⁻¹' interior (K : Set F) := by
      filter_upwards [nhdsWithin_le_nhds (hopen_t.mem_nhds hγ0),
        Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t htK ht01
      refine ⟨?_, htK⟩
      have hconv_pt : (1 - t) • xStar₀ + t • y ∈ P :=
        hP.convex hxStar₀_S₀.1.1 hyP (sub_nonneg.mpr ht01.2.le) ht01.1.le (sub_add_cancel 1 t)
      convert hconv_pt using 1
      module
    have hd_ray : HasDerivAt (f ∘ γ)
        (fderiv ℝ h (A xStar₀) (A (y - xStar₀)) + ⟪b, y - xStar₀⟫_ℝ) 0 := by
      have hγd : HasDerivAt γ (y - xStar₀) 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xStar₀)).const_add xStar₀
      have hf_at_γ0 : HasFDerivAt f ((fderiv ℝ h (A xStar₀)).comp A + innerSL ℝ b) (γ 0) := by
        rwa [hγ0_eq]
      have hc := hf_at_γ0.comp_hasDerivAt (0 : ℝ) hγd
      simpa only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply] using hc
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • ((f ∘ γ) (0 + t) - (f ∘ γ) 0) := by
      filter_upwards [hev_mem, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
      rw [zero_add, Function.comp_apply, Function.comp_apply, hγ0_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr htpos.le) (sub_nonneg.mpr (hxStar₀_min ht))
    exact ge_of_tendsto hd_ray.tendsto_slope_zero_right hslope
  let r : E → ℝ := fun x ↦ fderiv ℝ h (A xStar₀) (A (x - xStar₀)) + ⟪b, x - xStar₀⟫_ℝ
  have hr_nonneg : ∀ x ∈ P, 0 ≤ r x := hfirst_order
  have hf_decomp : ∀ x : E,
      f x - f xStar₀ =
        (h (A x) - h (A xStar₀) - fderiv ℝ h (A xStar₀) (A x - A xStar₀)) + r x := fun x ↦ by
    simp only [f, compositeBarrierObj_apply, r, map_sub, inner_sub_right]
    ring
  let D : ℝ := max 1 (Metric.diam S₀)
  have hdist_S₀ : ∀ x ∈ S₀, ‖x - xStar₀‖ ≤ D := fun x hx ↦ by
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hS₀_comp.isBounded hx hxStar₀_S₀).trans (le_max_right _ _)
  let gStar : StrongDual ℝ E := (fderiv ℝ h (A xStar₀)).comp A + innerSL ℝ b
  let G : ℝ := max 1 (‖gStar‖ * D)
  have hr_upper : ∀ x ∈ S₀, r x ≤ G := fun x hx ↦ by
    calc r x = gStar (x - xStar₀) := rfl
      _ ≤ ‖gStar (x - xStar₀)‖ := le_abs_self _
      _ ≤ ‖gStar‖ * ‖x - xStar₀‖ := gStar.le_opNorm _
      _ ≤ ‖gStar‖ * D := mul_le_mul_of_nonneg_left (hdist_S₀ x hx) (norm_nonneg gStar)
      _ ≤ G := le_max_right _ _
  have hr_sq_le : ∀ x ∈ S₀, (r x) ^ 2 ≤ G * r x := fun x hx ↦ by
    have h0 : 0 ≤ r x := hr_nonneg x hx.1.1
    nlinarith [hr_upper x hx]
  let M_dh : ℝ := ‖fderiv ℝ h (A xStar₀)‖
  have hT_sq_le : ∀ x ∈ S₀,
      ‖T x - T xStar₀‖ ^ 2 ≤
        (1 + 2 * M_dh ^ 2) * ‖A x - A xStar₀‖ ^ 2 + 2 * G * r x := fun x hx ↦ by
    have hnorm_T : ‖T x - T xStar₀‖ ^ 2 = ‖A x - A xStar₀‖ ^ 2 + (⟪b, x - xStar₀⟫_ℝ) ^ 2 := by
      have hdiff : T x - T xStar₀ =
          WithLp.toLp 2 (A x - A xStar₀, ⟪b, x - xStar₀⟫_ℝ) := by
        apply (WithLp.ofLp_injective 2)
        ext <;> simp [T, inner_sub_right]
      rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    have hb_eq : ⟪b, x - xStar₀⟫_ℝ = r x - fderiv ℝ h (A xStar₀) (A x - A xStar₀) := by
      simp [r, map_sub]
    have hdh_le : |fderiv ℝ h (A xStar₀) (A x - A xStar₀)| ≤ M_dh * ‖A x - A xStar₀‖ :=
      (fderiv ℝ h (A xStar₀)).le_opNorm (A x - A xStar₀)
    have hdh_sq : (fderiv ℝ h (A xStar₀) (A x - A xStar₀)) ^ 2 ≤
        M_dh ^ 2 * ‖A x - A xStar₀‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hdh_le 2
      rwa [sq_abs, mul_pow] at h1
    have hb_sq : (⟪b, x - xStar₀⟫_ℝ) ^ 2 ≤
        2 * (r x) ^ 2 + 2 * M_dh ^ 2 * ‖A x - A xStar₀‖ ^ 2 := by
      rw [hb_eq]
      have hsub_sq : (r x - fderiv ℝ h (A xStar₀) (A x - A xStar₀)) ^ 2 ≤
          2 * (r x) ^ 2 + 2 * (fderiv ℝ h (A xStar₀) (A x - A xStar₀)) ^ 2 := by
        nlinarith [sq_nonneg (r x + fderiv ℝ h (A xStar₀) (A x - A xStar₀))]
      nlinarith [hdh_sq]
    linarith [hnorm_T, hb_sq, hr_sq_le x hx]
  have hne_slice : ({x ∈ P | T x = T xStar₀}).Nonempty := by rwa [← hSopt_slice]
  obtain ⟨c_H, hc_H_pos, hc_H⟩ :=
    TauCeti.exists_hoffman_bound_inter_affine hP T (T xStar₀) hne_slice
  have hinfDist_le : ∀ x ∈ P, Metric.infDist x Sopt ≤ c_H * ‖T x - T xStar₀‖ := fun x hxP ↦ by
    let p := GameTheory.hilbertProjection {x ∈ P | T x = T xStar₀} hne_slice
      (TauCeti.isConvexPolyhedron_inter_affine hP T (T xStar₀)).isClosed.isComplete
      (TauCeti.isConvexPolyhedron_inter_affine hP T (T xStar₀)).convex x
    have hp_mem : p ∈ Sopt := by
      rw [hSopt_slice]
      exact GameTheory.hilbertProjection_mem {x ∈ P | T x = T xStar₀} hne_slice
        (TauCeti.isConvexPolyhedron_inter_affine hP T (T xStar₀)).isClosed.isComplete
        (TauCeti.isConvexPolyhedron_inter_affine hP T (T xStar₀)).convex x
    calc Metric.infDist x Sopt
        ≤ dist x p := Metric.infDist_le_dist_of_mem hp_mem
      _ = ‖x - p‖ := dist_eq_norm x p
      _ ≤ c_H * ‖T x - T xStar₀‖ := hc_H x hxP
  let C₁ : ℝ := (1 + 2 * M_dh ^ 2) / (c_h / 2)
  let C₂ : ℝ := 2 * G
  let C_tot : ℝ := max C₁ C₂
  have hC₁_pos : 0 < C₁ := div_pos (by positivity) (half_pos hc_h_pos)
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  let μ : ℝ := 1 / (c_H ^ 2 * C_tot)
  have hμ_pos : 0 < μ := div_pos zero_lt_one (mul_pos (sq_pos_of_pos hc_H_pos) hC_tot_pos)
  refine ⟨hSopt_ne, hSopt_closed, hSopt_sub, μ, hμ_pos, fun xStar hxStar x hx ↦ ?_⟩
  have hf_star_eq : compositeBarrierObj h A b xStar = f xStar₀ :=
    le_antisymm (hxStar.2 hxStar₀_opt.1) (hxStar₀_opt.2 hxStar.1)
  rw [hf_star_eq]
  change μ * (Metric.infDist x Sopt) ^ 2 ≤ f x - f xStar₀
  have hinf_sq : (Metric.infDist x Sopt) ^ 2 ≤ c_H ^ 2 * ‖T x - T xStar₀‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ Metric.infDist_nonneg (hinfDist_le x hx.1.1) 2
    rwa [mul_pow] at h1
  let D_A : ℝ := h (A x) - h (A xStar₀) - fderiv ℝ h (A xStar₀) (A x - A xStar₀)
  have hDA_nonneg : 0 ≤ D_A :=
    (mul_nonneg (half_pos hc_h_pos).le (sq_nonneg _)).trans (hbreg_lower x hx)
  have hA_le_DA : (1 + 2 * M_dh ^ 2) * ‖A x - A xStar₀‖ ^ 2 ≤ C_tot * D_A := by
    have h1 : ‖A x - A xStar₀‖ ^ 2 ≤ D_A / (c_h / 2) :=
      (le_div_iff₀' (half_pos hc_h_pos)).mpr (hbreg_lower x hx)
    calc (1 + 2 * M_dh ^ 2) * ‖A x - A xStar₀‖ ^ 2
        ≤ (1 + 2 * M_dh ^ 2) * (D_A / (c_h / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C₁ * D_A := by dsimp [C₁]; ring
      _ ≤ C_tot * D_A := mul_le_mul_of_nonneg_right (le_max_left _ _) hDA_nonneg
  have hr_le_Ctot : 2 * G * r x ≤ C_tot * r x :=
    mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (hr_nonneg x hx.1.1)
  have hT_le_f : ‖T x - T xStar₀‖ ^ 2 ≤ C_tot * (f x - f xStar₀) := by
    calc ‖T x - T xStar₀‖ ^ 2
        ≤ (1 + 2 * M_dh ^ 2) * ‖A x - A xStar₀‖ ^ 2 + 2 * G * r x := hT_sq_le x hx
      _ ≤ C_tot * D_A + C_tot * r x := add_le_add hA_le_DA hr_le_Ctot
      _ = C_tot * (D_A + r x) := by ring
      _ = C_tot * (f x - f xStar₀) := by rw [hf_decomp x]
  have hcomb : (Metric.infDist x Sopt) ^ 2 ≤ (c_H ^ 2 * C_tot) * (f x - f xStar₀) := by
    calc (Metric.infDist x Sopt) ^ 2
        ≤ c_H ^ 2 * ‖T x - T xStar₀‖ ^ 2 := hinf_sq
      _ ≤ c_H ^ 2 * (C_tot * (f x - f xStar₀)) :=
          mul_le_mul_of_nonneg_left hT_le_f (sq_nonneg c_H)
      _ = (c_H ^ 2 * C_tot) * (f x - f xStar₀) := by ring
  have hdenom_pos : 0 < c_H ^ 2 * C_tot := mul_pos (sq_pos_of_pos hc_H_pos) hC_tot_pos
  calc μ * (Metric.infDist x Sopt) ^ 2
      ≤ μ * ((c_H ^ 2 * C_tot) * (f x - f xStar₀)) :=
        mul_le_mul_of_nonneg_left hcomb hμ_pos.le
    _ = f x - f xStar₀ := by
        dsimp [μ]
        field_simp [hdenom_pos.ne']

/-- Bridge to `Optimization.HasQuadraticGrowthOn`: under the hypotheses of
`exists_quadratic_growth_compositeBarrierObj`, `compositeBarrierObj h A b` satisfies
`HasQuadraticGrowthOn` on `compositeBarrierSublevel h K A b P x₀` with modulus `μ₀ > 0`. -/
theorem exists_hasQuadraticGrowthOn_compositeBarrierObj [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {h : F → ℝ} {K : ProperCone ℝ F} {θ M : ℝ}
    (hh : IsParamLogHomogeneousBarrier h K θ M)
    (hpos : ∀ z ∈ interior (K : Set F), ∀ v : F, v ≠ 0 → 0 < iteratedFDeriv ℝ 2 h z ![v, v])
    {A : E →L[ℝ] F} {b : E} {P : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    (hP_bdd : Bornology.IsBounded P) {x₀ : E} (hx₀P : x₀ ∈ P)
    (hx₀K : A x₀ ∈ interior (K : Set F)) :
    ∃ μ₀ > 0, HasQuadraticGrowthOn (compositeBarrierObj h A b)
      (compositeBarrierSublevel h K A b P x₀) μ₀ := by
  obtain ⟨hSopt_ne, hSopt_closed, hSopt_sub, μ, hμ_pos, hμ⟩ :=
    exists_quadratic_growth_compositeBarrierObj hh hpos hP hP_bdd hx₀P hx₀K
  have hSopt_comp : IsCompact (compositeBarrierOptSet h K A b P) :=
    Metric.isCompact_of_isClosed_isBounded hSopt_closed
      ((isCompact_compositeBarrierSublevel hh hP.isClosed hP_bdd x₀).isBounded.subset hSopt_sub)
  refine ⟨2 * μ, mul_pos zero_lt_two hμ_pos, mul_pos zero_lt_two hμ_pos, hSopt_ne.mono hSopt_sub,
    convex_compositeBarrierSublevel hP.convex hh.isSelfConcordantOn.convexOn,
    isClosed_compositeBarrierSublevel hh hP.isClosed x₀, fun x hx ↦ ?_⟩
  obtain ⟨xBar, hxBar_opt, hdist_eq⟩ := hSopt_comp.exists_infDist_eq_dist hSopt_ne x
  refine ⟨xBar, hSopt_sub hxBar_opt, fun y hy ↦ hxBar_opt.2 hy.1, ?_⟩
  have h1 := hμ xBar hxBar_opt x hx
  rw [hdist_eq, dist_eq_norm] at h1
  linarith

end PolyhedralQuadraticGrowth

/-! ### 4. Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete `Fin 2` non-vacuity witness with a rank-deficient linear map `A` (`ker A ≠ {0}`) on
the compact box `P = [1/4, 1] × [1/4, 1] ⊆ EuclideanSpace ℝ (Fin 2)`: with
`A(x₀, x₁) = (x₀ + x₁) • e₀ : EuclideanSpace ℝ (Fin 1)`, `h = weightedLogBarrier ![1]`,
`b = (1, 1)`, and `x₀ = (3/4, 3/4)`, the objective `f(x) = -log(x₀ + x₁) + (x₀ + x₁)` is minimized
along the non-singleton affine slice `x₀ + x₁ = 1` inside `P` (containing both `(1/4, 3/4)` and
`(3/4, 1/4)`), with compact `S₀` and positive Hoffman quadratic growth. -/
private theorem exists_compositeBarrier_fin_two_nonunique_opt_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b x₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
      (P : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.IsConvexPolyhedron P ∧ Bornology.IsBounded P ∧
      x₀ ∈ P ∧ A x₀ ∈ interior (ProperCone.nonnegOrthant (Fin 1) : Set _) ∧
      p₁ ≠ p₂ ∧
      p₁ ∈ compositeBarrierOptSet (weightedLogBarrier ![1]) (ProperCone.nonnegOrthant (Fin 1))
        A b P ∧
      p₂ ∈ compositeBarrierOptSet (weightedLogBarrier ![1]) (ProperCone.nonnegOrthant (Fin 1))
        A b P ∧
      IsCompact (compositeBarrierSublevel (weightedLogBarrier ![1])
        (ProperCone.nonnegOrthant (Fin 1)) A b P x₀) ∧
      (∃ μ > 0, ∀ xStar ∈ compositeBarrierOptSet (weightedLogBarrier ![1])
          (ProperCone.nonnegOrthant (Fin 1)) A b P,
        ∀ x ∈ compositeBarrierSublevel (weightedLogBarrier ![1])
            (ProperCone.nonnegOrthant (Fin 1)) A b P x₀,
          μ * (Metric.infDist x (compositeBarrierOptSet (weightedLogBarrier ![1])
            (ProperCone.nonnegOrthant (Fin 1)) A b P)) ^ 2 ≤
            compositeBarrierObj (weightedLogBarrier ![1]) A b x -
              compositeBarrierObj (weightedLogBarrier ![1]) A b xStar) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight u₀
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let aVec : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, e₁, -e₁]
  let bVec : Fin 4 → ℝ := ![1, -(1 / 4 : ℝ), 1, -(1 / 4 : ℝ)]
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 4, ⟪aVec i, x⟫_ℝ ≤ bVec i}
  have hP_poly : TauCeti.IsConvexPolyhedron P :=
    TauCeti.isConvexPolyhedron_halfspaceInter aVec bVec
  have hP_mem_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ P ↔ (1 / 4 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1) ∧ (1 / 4 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1) := by
    intro x
    have he0 : ⟪e₀, x⟫_ℝ = x.ofLp 0 := by simp [e₀, EuclideanSpace.inner_single_left]
    have he1 : ⟪e₁, x⟫_ℝ = x.ofLp 1 := by simp [e₁, EuclideanSpace.inner_single_left]
    constructor
    · intro hx
      have h0 : x.ofLp 0 ≤ 1 := by simpa [aVec, bVec, he0] using hx 0
      have h1 : -x.ofLp 0 ≤ -(1 / 4 : ℝ) := by simpa [aVec, bVec, inner_neg_left, he0] using hx 1
      have h2 : x.ofLp 1 ≤ 1 := by simpa [aVec, bVec, he1] using hx 2
      have h3 : -x.ofLp 1 ≤ -(1 / 4 : ℝ) := by simpa [aVec, bVec, inner_neg_left, he1] using hx 3
      exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h2⟩⟩
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ i
      fin_cases i
      · simpa [aVec, bVec, he0] using h0b
      · have : -x.ofLp 0 ≤ -(1 / 4 : ℝ) := by linarith
        simpa [aVec, bVec, inner_neg_left, he0] using this
      · simpa [aVec, bVec, he1] using h1b
      · have : -x.ofLp 1 ≤ -(1 / 4 : ℝ) := by linarith
        simpa [aVec, bVec, inner_neg_left, he1] using this
  have hP_bdd : Bornology.IsBounded P := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ := (hP_mem_iff x).mp hx
    have hnsq : ‖x‖ * ‖x‖ ≤ 2 * 2 := by
      have h1 : ‖x‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        nlinarith
      linarith [sq ‖x‖]
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) hnsq
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 3 / 4]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 3 / 4]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
  have hx₀P : x₀ ∈ P := by rw [hP_mem_iff]; simp [x₀]; norm_num
  have hp₁P : p₁ ∈ P := by rw [hP_mem_iff]; simp [p₁]; norm_num
  have hp₂P : p₂ ∈ P := by rw [hP_mem_iff]; simp [p₂]; norm_num
  have hA_eval : ∀ x : EuclideanSpace ℝ (Fin 2), (A x).ofLp 0 = x.ofLp 0 + x.ofLp 1 := fun x ↦ by
    simp [A, u₀, PiLp.proj_apply]
  have hx₀K : A x₀ ∈ interior (ProperCone.nonnegOrthant (Fin 1) : Set _) := by
    rw [ProperCone.mem_interior_nonnegOrthant_iff]
    intro i; rw [Subsingleton.elim i 0, hA_eval]; simp [x₀]
  have hp₁K : A p₁ ∈ interior (ProperCone.nonnegOrthant (Fin 1) : Set _) := by
    rw [ProperCone.mem_interior_nonnegOrthant_iff]
    intro i; rw [Subsingleton.elim i 0, hA_eval]; simp [p₁]; norm_num
  have hp₂K : A p₂ ∈ interior (ProperCone.nonnegOrthant (Fin 1) : Set _) := by
    rw [ProperCone.mem_interior_nonnegOrthant_iff]
    intro i; rw [Subsingleton.elim i 0, hA_eval]; simp [p₂]; norm_num
  have hp_ne : p₁ ≠ p₂ := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp [p₁, p₂] at h0
    norm_num at h0
  have hf_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      compositeBarrierObj (weightedLogBarrier ![1]) A b x =
        -Real.log (x.ofLp 0 + x.ofLp 1) + (x.ofLp 0 + x.ofLp 1) := fun x ↦ by
    have hinner : ⟪b, x⟫_ℝ = x.ofLp 0 + x.ofLp 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [b]
    simp [compositeBarrierObj_apply, hA_eval, hinner]
  have hp₁_opt : p₁ ∈ compositeBarrierOptSet (weightedLogBarrier ![1])
      (ProperCone.nonnegOrthant (Fin 1)) A b P := by
    refine ⟨⟨hp₁P, hp₁K⟩, fun y hy ↦ ?_⟩
    change compositeBarrierObj (weightedLogBarrier ![1]) A b p₁ ≤
      compositeBarrierObj (weightedLogBarrier ![1]) A b y
    rw [hf_eval p₁, hf_eval y]
    have hp₁_sum : p₁.ofLp 0 + p₁.ofLp 1 = 1 := by simp [p₁]; norm_num
    rw [hp₁_sum, Real.log_one, neg_zero, zero_add]
    have hy_pos : 0 < y.ofLp 0 + y.ofLp 1 := by
      have h0 := ProperCone.mem_interior_nonnegOrthant_iff.mp hy.2 0
      rwa [hA_eval] at h0
    have hlog_le := Real.log_le_sub_one_of_pos hy_pos
    linarith
  have hp₂_opt : p₂ ∈ compositeBarrierOptSet (weightedLogBarrier ![1])
      (ProperCone.nonnegOrthant (Fin 1)) A b P := by
    refine ⟨⟨hp₂P, hp₂K⟩, fun y hy ↦ ?_⟩
    change compositeBarrierObj (weightedLogBarrier ![1]) A b p₂ ≤
      compositeBarrierObj (weightedLogBarrier ![1]) A b y
    rw [hf_eval p₂, hf_eval y]
    have hp₂_sum : p₂.ofLp 0 + p₂.ofLp 1 = 1 := by simp [p₂]; norm_num
    rw [hp₂_sum, Real.log_one, neg_zero, zero_add]
    have hy_pos : 0 < y.ofLp 0 + y.ofLp 1 := by
      have h0 := ProperCone.mem_interior_nonnegOrthant_iff.mp hy.2 0
      rwa [hA_eval] at h0
    have hlog_le := Real.log_le_sub_one_of_pos hy_pos
    linarith
  have hh_lhscb : IsParamLogHomogeneousBarrier (weightedLogBarrier ![1])
      (ProperCone.nonnegOrthant (Fin 1)) (∑ i : Fin 1, (![1] : Fin 1 → ℝ) i) 1 :=
    isLogHomogeneousBarrier_iff.mp
      (isLogHomogeneousBarrier_weightedLogBarrier fun i ↦ by fin_cases i; norm_num)
  have hh_pos : ∀ z ∈ interior (ProperCone.nonnegOrthant (Fin 1) : Set _),
      ∀ v : EuclideanSpace ℝ (Fin 1), v ≠ 0 →
        0 < iteratedFDeriv ℝ 2 (weightedLogBarrier ![1]) z ![v, v] :=
    fun _ hz _ hv ↦
      iteratedFDeriv_two_weightedLogBarrier_pos (fun i ↦ by fin_cases i; norm_num) hz hv
  obtain ⟨_, _, _, μ, hμ_pos, hμ⟩ :=
    exists_quadratic_growth_compositeBarrierObj hh_lhscb hh_pos hP_poly hP_bdd hx₀P hx₀K
  exact ⟨A, b, x₀, p₁, p₂, P, hP_poly, hP_bdd, hx₀P, hx₀K, hp_ne, hp₁_opt, hp₂_opt,
    isCompact_compositeBarrierSublevel hh_lhscb hP_poly.isClosed hP_bdd x₀,
    ⟨μ, hμ_pos, hμ⟩⟩

end Witness

/-! ### 5. Global Linear Convergence of BPCG for Composite Self-Concordant Barriers -/

section GlobalLinearConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Global linear convergence of exact-line-search BPCG for composite self-concordant barriers.**
For finite-dimensional real inner product spaces `E, F`, finite vertex set `V : Finset E`, proper
cone `K : ProperCone ℝ F`, `(θ, M)`-LHSCB `h : F → ℝ` with strictly positive-definite Hessian on
`interior K`, `A : E →L[ℝ] F`, `b : E`, and any initial vertex decomposition
`d₀ : VertexDecomposition V` with `A d₀.point ∈ interior K`:
1. `compositeBarrierObj h A b` attains a global minimum `xStar` over
   `convexHull ℝ (V : Set E) ∩ A ⁻¹' interior K`, and there exists at least one exact-line-search
   BPCG trajectory on `A ⁻¹' interior K` initialized at `d₀`;
2. there exists `c > 0` such that every exact-line-search BPCG trajectory on `A ⁻¹' interior K`
   initialized at `d₀` remains strictly feasible (`A (d t).point ∈ interior K`) and satisfies
   `f (d t).point - f xStar ≤ exp (c * (d₀.support.card - 1)) * (f d₀.point - f xStar) *
   exp (-c * t)`. -/
theorem exists_bpcg_linear_convergence_compositeBarrierObj [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {V : Finset E} {h : F → ℝ} {K : ProperCone ℝ F} {θ M : ℝ}
    (hh : IsParamLogHomogeneousBarrier h K θ M)
    (hpos : ∀ z ∈ interior (K : Set F), ∀ v : F, v ≠ 0 → 0 < iteratedFDeriv ℝ 2 h z ![v, v])
    (A : E →L[ℝ] F) (b : E) (d₀ : VertexDecomposition V)
    (hd₀ : A d₀.point ∈ interior (K : Set F)) :
    ∃ xStar ∈ convexHull ℝ (V : Set E) ∩ A ⁻¹' interior (K : Set F),
      IsMinOn (compositeBarrierObj h A b)
        (convexHull ℝ (V : Set E) ∩ A ⁻¹' interior (K : Set F)) xStar ∧
      (∃ d : ℕ → VertexDecomposition V, d 0 = d₀ ∧
        ∀ k, IsBPCGStepOn (A ⁻¹' interior (K : Set F)) (compositeBarrierObj h A b)
          (fun x ↦ A.adjoint (gradient h (A x)) + b) (d k) (d (k + 1))) ∧
      ∃ c > 0, ∀ d : ℕ → VertexDecomposition V, d 0 = d₀ →
        (∀ k, IsBPCGStepOn (A ⁻¹' interior (K : Set F)) (compositeBarrierObj h A b)
          (fun x ↦ A.adjoint (gradient h (A x)) + b) (d k) (d (k + 1))) →
        ∀ t : ℕ, A (d t).point ∈ interior (K : Set F) ∧
          compositeBarrierObj h A b (d t).point - compositeBarrierObj h A b xStar ≤
            Real.exp (c * ((d₀.support.card : ℝ) - 1)) *
              (compositeBarrierObj h A b d₀.point - compositeBarrierObj h A b xStar) *
              Real.exp (-c * (t : ℝ)) := by
  let P : Set E := convexHull ℝ (V : Set E)
  let U : Set E := A ⁻¹' interior (K : Set F)
  let f : E → ℝ := compositeBarrierObj h A b
  let grad : E → E := fun x ↦ A.adjoint (gradient h (A x)) + b
  let x₀ : E := d₀.point
  let C₀ : Set E := {z : E | z ∈ P ∧ z ∈ U ∧ f z ≤ f x₀}
  have hC₀_eq : C₀ = compositeBarrierSublevel h K A b P x₀ := by
    ext z
    exact and_assoc.symm
  have hP_poly : TauCeti.IsConvexPolyhedron P := isConvexPolyhedron_convexHull_finset V
  have hP_comp : IsCompact P := V.finite_toSet.isCompact_convexHull ℝ
  have hP_closed : IsClosed P := hP_comp.isClosed
  have hP_bdd : Bornology.IsBounded P := hP_comp.isBounded
  have hP_conv : Convex ℝ P := convex_convexHull ℝ (V : Set E)
  have hx₀P : x₀ ∈ P := d₀.point_mem_convexHull
  have hU_open : IsOpen U := isOpen_interior.preimage A.continuous
  have hC_closed : IsClosed C₀ := by
    rw [hC₀_eq]
    exact isClosed_compositeBarrierSublevel hh hP_closed x₀
  have hC_conv : Convex ℝ C₀ := by
    rw [hC₀_eq]
    exact convex_compositeBarrierSublevel hP_conv hh.isSelfConcordantOn.convexOn
  have hf_conv : ConvexOn ℝ C₀ f :=
    (hh.isSelfConcordantOn_compositeBarrierObj A b).convexOn.subset (fun _ hz ↦ hz.2.1) hC_conv
  have hh1 : ContDiffOn ℝ 1 h (interior (K : Set F)) :=
    hh.isSelfConcordantOn.contDiffOn.of_le (by norm_num)
  obtain ⟨L, hL_pos, hlip_grad, _⟩ :=
    exists_lipschitz_gradient_compositeBarrierObj (b := b) hh hP_conv hP_closed hP_bdd hx₀P hd₀
  have hgrad_eq : ∀ z ∈ C₀, gradient f z = grad z := fun z hz ↦
    gradient_compositeBarrierObj isOpen_interior hh1 A b hz.2.1
  have hsmooth : HasLipschitzGradOn L f grad C₀ := by
    rw [hasLipschitzGradOn_def]
    refine ⟨hL_pos.le, fun z hz ↦ ?_, fun x hx y hy ↦ ?_⟩
    · have hg := hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_compositeBarrierObj isOpen_interior hh1 A b hz.2.1)
      refine hg.congr_fderiv ?_
      ext v
      simp only [toDual_apply_apply, innerSL_apply_apply]
      rfl
    · rw [← hgrad_eq x hx, ← hgrad_eq y hy]
      rw [hC₀_eq] at hx hy
      exact hlip_grad x hx y hy
  have hf_cont : ContinuousOn f C₀ := fun _ hz ↦
    (hsmooth.hasFDerivAt hz).continuousAt.continuousWithinAt
  obtain ⟨μ₀, _, hqg_S₀⟩ :=
    exists_hasQuadraticGrowthOn_compositeBarrierObj (b := b) hh hpos hP_poly hP_bdd hx₀P hd₀
  have hqg : HasQuadraticGrowthOn f C₀ μ₀ := by
    rwa [hC₀_eq]
  obtain ⟨xStar, hxStar_S₀, hxStar_min⟩ :=
    exists_isMinOn_compositeBarrierObj (b := b) hh hP_closed hP_bdd hx₀P hd₀
  have hxStar_C₀ : xStar ∈ C₀ := by
    rwa [hC₀_eq]
  have hd₀_C₀ : d₀.point ∈ C₀ := ⟨hx₀P, hd₀, le_rfl⟩
  have hstep_ex : ∀ s : {d : VertexDecomposition V // d.point ∈ C₀},
      ∃ d' : VertexDecomposition V, IsBPCGStepOn U f grad s.1 d' ∧ d'.point ∈ C₀ :=
    fun s ↦ exists_isBPCGStepOn_of_isClosed_sublevel (D := U) (f := f) (M := f x₀)
      grad hC_closed hf_cont s.1 s.2
  choose next hnext using hstep_ex
  let seq : ℕ → {d : VertexDecomposition V // d.point ∈ C₀} :=
    Nat.rec ⟨d₀, hd₀_C₀⟩ fun _ cur ↦ ⟨next cur, (hnext cur).2⟩
  obtain ⟨c, hc_pos, hrate⟩ :=
    exists_bpcg_linear_convergence_of_sublevel (U := U) (f := f) (M := f x₀)
      hU_open hC_closed hf_conv hsmooth hqg
  refine ⟨xStar, hxStar_S₀.1, hxStar_min, ⟨fun k ↦ (seq k).1, rfl, fun k ↦ (hnext (seq k)).1⟩,
    c, hc_pos, fun d hd0 hstep t ↦ ?_⟩
  have hd0_mem : (d 0).point ∈ C₀ := hd0 ▸ hd₀_C₀
  obtain ⟨hdt_C₀, hbound⟩ :=
    hrate d hd0_mem hstep hxStar_C₀ (fun y hy ↦ hxStar_min ⟨hy.1, hy.2.1⟩) t
  refine ⟨hdt_C₀.2.1, ?_⟩
  rw [hd0] at hbound
  exact hbound

/-- **Global linear convergence of exact-line-search BPCG for weighted logarithmic orthant
barriers.** Specialization of `exists_bpcg_linear_convergence_compositeBarrierObj` to
`h = weightedLogBarrier w` (`∀ i, 0 < w i`) on `K = ProperCone.nonnegOrthant ι`. -/
theorem exists_bpcg_linear_convergence_weightedLogBarrier [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {V : Finset E} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (A : E →L[ℝ] EuclideanSpace ℝ ι) (b : E) (d₀ : VertexDecomposition V)
    (hd₀ : A d₀.point ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) :
    ∃ xStar ∈ convexHull ℝ (V : Set E) ∩
        A ⁻¹' interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)),
      IsMinOn (compositeBarrierObj (weightedLogBarrier w) A b)
        (convexHull ℝ (V : Set E) ∩
          A ⁻¹' interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) xStar ∧
      (∃ d : ℕ → VertexDecomposition V, d 0 = d₀ ∧
        ∀ k, IsBPCGStepOn
          (A ⁻¹' interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
          (compositeBarrierObj (weightedLogBarrier w) A b)
          (fun x ↦ A.adjoint (gradient (weightedLogBarrier w) (A x)) + b)
          (d k) (d (k + 1))) ∧
      ∃ c > 0, ∀ d : ℕ → VertexDecomposition V, d 0 = d₀ →
        (∀ k, IsBPCGStepOn
          (A ⁻¹' interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
          (compositeBarrierObj (weightedLogBarrier w) A b)
          (fun x ↦ A.adjoint (gradient (weightedLogBarrier w) (A x)) + b)
          (d k) (d (k + 1))) →
        ∀ t : ℕ,
          A (d t).point ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) ∧
          compositeBarrierObj (weightedLogBarrier w) A b (d t).point -
              compositeBarrierObj (weightedLogBarrier w) A b xStar ≤
            Real.exp (c * ((d₀.support.card : ℝ) - 1)) *
              (compositeBarrierObj (weightedLogBarrier w) A b d₀.point -
                compositeBarrierObj (weightedLogBarrier w) A b xStar) *
              Real.exp (-c * (t : ℝ)) := by
  have hpos : ∀ z ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)),
      ∀ v : EuclideanSpace ℝ ι, v ≠ 0 →
        0 < iteratedFDeriv ℝ 2 (weightedLogBarrier w) z ![v, v] :=
    fun _ hz _ hv ↦ iteratedFDeriv_two_weightedLogBarrier_pos hw hz hv
  by_cases hι : Nonempty ι
  · exact exists_bpcg_linear_convergence_compositeBarrierObj
      (isParamLogHomogeneousBarrier_weightedLogBarrier hw) hpos A b d₀ hd₀
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hι
    exact exists_bpcg_linear_convergence_compositeBarrierObj
      (isLogHomogeneousBarrier_iff.mp
        (isLogHomogeneousBarrier_weightedLogBarrier fun i ↦ hEmpty.elim i)) hpos A b d₀ hd₀

end GlobalLinearConvergence

end PaperLib.Optimization
