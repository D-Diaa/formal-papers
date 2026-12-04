/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.RelativeInteriorSum
public import PaperLib.Optimization.Nonconvex.DCProgramming.Basic
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Quadratic Distance Penalization and DC Critical-Point Convergence

Exact DC decomposition of squared distance functions, quadratic penalty convergence for constrained
minimization on metric and $\ell^2$-product spaces, finite-intersection normal-cone sum calculus
under relative-interior qualification, and subsequential convergence of critical points for
distance-penalized DC programs.

## Main declarations

- **Squared-distance conjugate & DC decomposition**: `PaperLib.Optimization.sqDistConj`,
  `PaperLib.Optimization.sqDistConj_def`, `PaperLib.Optimization.sqDistConj_singleton`,
  `PaperLib.Optimization.sqDistConj_empty`,
  `PaperLib.Optimization.sqDistConj_eq_norm_sq_sub_infDist_sq`,
  `PaperLib.Optimization.infDist_sq_eq_norm_sq_sub_sqDistConj`,
  `PaperLib.Optimization.sqDistConj_eq_norm_sq_sub_two_mul_halfInfDistSq`,
  `PaperLib.Optimization.convexOn_sqDistConj`, `PaperLib.Optimization.continuous_sqDistConj`,
  `PaperLib.Optimization.hasGradientAt_sqDistConj_of_isClosed_convex`,
  `PaperLib.Optimization.gradient_sqDistConj_of_isClosed_convex`,
  `PaperLib.Optimization.subdifferential_sqDistConj_of_isClosed_convex`.
- **Quadratic distance-penalty convergence**: `PaperLib.Optimization.distPenaltyObj`,
  `PaperLib.Optimization.distPenaltyObj_def`, `PaperLib.Optimization.distPenaltyObj_zero`,
  `PaperLib.Optimization.distPenaltyObj_empty`, `PaperLib.Optimization.distPenaltyObj_of_mem`,
  `PaperLib.Optimization.le_distPenaltyObj_of_nonneg`,
  `PaperLib.Optimization.isMinOn_of_tendsto_isMinOn_distPenaltyObj`,
  `PaperLib.Optimization.isMinOn_of_tendsto_subseq_isMinOn_distPenaltyObj`,
  `PaperLib.Optimization.infDist_productSet_sq`, `PaperLib.Optimization.productSet_biInter`,
  `PaperLib.Optimization.distPenaltyObj_prod`,
  `PaperLib.Optimization.isMinOn_prod_of_tendsto_isMinOn_distPenaltyObj`,
  `PaperLib.Optimization.isMinOn_prod_of_tendsto_subseq_isMinOn_distPenaltyObj`.
- **Normal-cone finite-intersection sum rule**:
  `PaperLib.Optimization.erealIndicator_biInter_eq_sum`,
  `PaperLib.Optimization.normalCone_biInter_eq_sum`,
  `PaperLib.Optimization.normalCone_inter_eq_add`.
- **Penalized DC criticality & convergence**: `PaperLib.Optimization.penalizedDCLeft`,
  `PaperLib.Optimization.penalizedDCLeft_def`, `PaperLib.Optimization.penalizedDCLeft_zero`,
  `PaperLib.Optimization.penalizedDCLeft_empty`, `PaperLib.Optimization.penalizedDCRight`,
  `PaperLib.Optimization.penalizedDCRight_def`, `PaperLib.Optimization.penalizedDCRight_zero`,
  `PaperLib.Optimization.penalizedDCRight_empty`,
  `PaperLib.Optimization.penalizedDCLeft_sub_penalizedDCRight`,
  `PaperLib.Optimization.convexOn_penalizedDCLeft`,
  `PaperLib.Optimization.convexOn_penalizedDCRight`,
  `PaperLib.Optimization.IsPenalizedDCCritical`,
  `PaperLib.Optimization.isPenalizedDCCritical_def`,
  `PaperLib.Optimization.isPenalizedDCCritical_iff`,
  `PaperLib.Optimization.isConstrainedDCCritical_iff`,
  `PaperLib.Optimization.isConstrainedDCCritical_of_tendsto_penalizedCritical`.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017. DOI: 10.1007/978-3-319-48311-5.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998.
  DOI: 10.1007/978-3-642-02431-3.
- H. A. Le Thi and T. Pham Dinh, "DC programming and DCA: thirty years of developments",
  *Mathematical Programming* 169 (2018), 5–68. DOI: 10.1007/s10107-018-1235-y.
- C. Lemaréchal and C. A. Sagastizábal, "Practical aspects of the Moreau–Yosida regularization:
  theoretical preliminaries", *SIAM J. Optim.* 7 (1997), 367–385.
  DOI: 10.1137/S1052623494267127.
-/

public section

open Filter Metric Set Topology
open _root_.Optimization (metricProj eq_metricProj_iff metricProj_mem inner_sub_metricProj_le_zero
  continuous_metricProj erealIndicator erealIndicator_ne_bot erealSubdifferential
  erealSubdifferential_def erealSubdifferential_erealIndicator_eq_normalCone normalCone productSet
  mem_productSet_iff nonempty_productSet_iff isClosed_productSet)
open TauCeti (subdifferential)
open scoped BigOperators InnerProductSpace Pointwise

namespace PaperLib.Optimization

/-! ### Private Convexity, Subdifferential, and Projection Helpers -/

private lemma convex_epigraph_coe_real {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
  classical
  simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := f)).1 hf

private lemma convex_epigraph_indicator {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) : Convex ℝ {p : E × ℝ | erealIndicator S p.1 ≤ p.2} := by
  classical
  have heq : {p : E × ℝ | erealIndicator S p.1 ≤ p.2} =
      {p : E × ℝ | (if p.1 ∈ S then ((0 : ℝ) : EReal) else ⊤) ≤ p.2} := by
    ext p; by_cases hp : p.1 ∈ S <;> simp [hp]
  rw [heq]
  exact (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := S) (u := fun _ ↦ (0 : ℝ))).1
    (convexOn_const 0 hS)

private lemma subdifferential_innerₗ_add_coe_of_cont {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f g : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hg : ConvexOn ℝ Set.univ g) {x : H} (hg_cont : ContinuousAt g x) :
    subdifferential (innerₗ H) (fun z ↦ ((f z + g z : ℝ) : EReal)) x =
      subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x +
        subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x := by
  have hsum : (fun z ↦ ((f z + g z : ℝ) : EReal)) =
      (fun z ↦ (f z : EReal)) + (fun z ↦ (g z : EReal)) := funext fun z ↦ EReal.coe_add (f z) (g z)
  have hqual : ∃ z₀ : H, (f z₀ : EReal) ≠ ⊤ ∧ (g z₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (g w : EReal) ≤ M :=
    ⟨x, EReal.coe_ne_top (f x), EReal.coe_ne_top (g x), g x + 1,
      (hg_cont.eventually (isOpen_Iio.mem_nhds (lt_add_one (g x)))).mono fun _ hw ↦
        EReal.coe_le_coe_iff.2 hw.le⟩
  rw [hsum]
  exact TauCeti.subdifferential_innerₗ_add_eq (convex_epigraph_coe_real hf)
    (convex_epigraph_coe_real hg) (fun _ ↦ EReal.coe_ne_bot _)
    (fun _ ↦ EReal.coe_ne_bot _) hqual x

private lemma convexOn_norm_sq_univ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ConvexOn ℝ Set.univ (fun z : H ↦ ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [h1, norm_sub_sq_real]
    linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
  linarith

private lemma hasGradientAt_norm_sq_univ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    HasGradientAt (fun z : H ↦ ‖z‖ ^ 2) (2 • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
  ext v
  simp [two_smul]

private lemma metricProj_eq_nearestPointProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} (hΩ_ne : Ω.Nonempty)
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (x : H) :
    Metric.nearestPointProj Ω x = metricProj Ω x :=
  (eq_metricProj_iff hΩ_ne hΩ_cl hΩ_conv).mpr
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hΩ_ne hΩ_cl hΩ_conv x)

private lemma exists_nhds_subdifferential_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (xbar : H) :
    ∃ U ∈ 𝓝 xbar, ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ U, ∀ u ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x, ‖u‖ ≤ K := by
  obtain ⟨K, V, hV, hlip⟩ := hf.locallyLipschitz xbar
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨Metric.ball xbar (r / 2), Metric.ball_mem_nhds xbar (by positivity), (K : ℝ), K.2, ?_⟩
  intro x hx u hu
  by_cases hu0 : u = 0
  · rw [hu0, norm_zero]; exact K.2
  · have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
    set t : ℝ := r / (3 * ‖u‖)
    have ht : 0 < t := by positivity
    set y : H := x + t • u
    have hyx : dist y x = r / 3 := by
      rw [dist_eq_norm, show y - x = t • u by simp [y], norm_smul, Real.norm_of_nonneg ht.le]
      dsimp only [t]; field_simp
    have hxV : x ∈ V := hrV (Metric.ball_subset_ball (by linarith) hx)
    have hyV : y ∈ V := hrV <| by
      rw [Metric.mem_ball] at hx ⊢
      linarith [dist_triangle y x xbar]
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).1 hu y
    rw [show y - x = t • u by simp [y], innerₗ_apply_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hsub
    have hlip_xy : f y - f x ≤ (K : ℝ) * (t * ‖u‖) := by
      have hd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top y x))
        (hlip hyV hxV)
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← dist_edist, ← dist_edist, dist_eq_norm y x,
        show y - x = t • u by simp [y], norm_smul, Real.norm_of_nonneg ht.le] at hd
      exact (le_abs_self _).trans hd
    have hmul : t * ‖u‖ * ‖u‖ ≤ t * ‖u‖ * (K : ℝ) := by nlinarith
    exact le_of_mul_le_mul_left hmul (mul_pos ht hun)

/-! ### 1. Squared-Distance Conjugate and DC Decomposition -/

section SqDistConj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Conjugate-type convex component in the DC decomposition of the squared distance to `Ω`:
`sqDistConj Ω x = sSup ((fun w : H ↦ ⟪2 • x, w⟫_ℝ - ‖w‖ ^ 2) '' Ω)`. -/
@[expose] noncomputable def sqDistConj (Ω : Set H) (x : H) : ℝ :=
  sSup ((fun w : H ↦ ⟪2 • x, w⟫_ℝ - ‖w‖ ^ 2) '' Ω)

/-- Definitional unfolding of `PaperLib.Optimization.sqDistConj`. -/
theorem sqDistConj_def (Ω : Set H) (x : H) :
    sqDistConj Ω x = sSup ((fun w : H ↦ ⟪2 • x, w⟫_ℝ - ‖w‖ ^ 2) '' Ω) := rfl

/-- On a singleton `{w}`, `sqDistConj {w} x = ⟪2 • x, w⟫_ℝ - ‖w‖ ^ 2`. -/
@[simp, grind =] theorem sqDistConj_singleton (w x : H) :
    sqDistConj ({w} : Set H) x = ⟪2 • x, w⟫_ℝ - ‖w‖ ^ 2 := by
  rw [sqDistConj_def, Set.image_singleton, csSup_singleton]

/-- On the empty set, `sqDistConj ∅ x = 0`. -/
@[simp, grind =] theorem sqDistConj_empty (x : H) : sqDistConj (∅ : Set H) x = 0 := by
  simp [sqDistConj_def]

private lemma inner_two_smul_sub_norm_sq (x w : H) :
    ⟪2 • x, w⟫_ℝ - ‖w‖ ^ 2 = ‖x‖ ^ 2 - ‖x - w‖ ^ 2 := by
  rw [norm_sub_sq_real, two_smul, inner_add_left, real_inner_comm]
  ring

private lemma bddAbove_sqDistConj_image (Ω : Set H) (x : H) :
    BddAbove ((fun w : H ↦ ⟪2 • x, w⟫_ℝ - ‖w‖ ^ 2) '' Ω) := by
  refine ⟨‖x‖ ^ 2, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  dsimp only
  rw [inner_two_smul_sub_norm_sq]
  linarith [sq_nonneg ‖x - w‖]

/-- **Squared-distance DC identity**: for any nonempty set `Ω : Set H`,
`sqDistConj Ω x = ‖x‖ ^ 2 - Metric.infDist x Ω ^ 2`. -/
theorem sqDistConj_eq_norm_sq_sub_infDist_sq {Ω : Set H} (hΩ : Ω.Nonempty) (x : H) :
    sqDistConj Ω x = ‖x‖ ^ 2 - Metric.infDist x Ω ^ 2 := by
  rw [sqDistConj_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hΩ.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [inner_two_smul_sub_norm_sq]
    have hle : Metric.infDist x Ω ≤ ‖x - w‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hw
    have hsq : Metric.infDist x Ω ^ 2 ≤ ‖x - w‖ ^ 2 :=
      sq_le_sq' (by linarith [Metric.infDist_nonneg (x := x) (s := Ω)]) hle
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set d := Metric.infDist x Ω
    have hd0 : 0 ≤ d := Metric.infDist_nonneg
    set δ : ℝ := min 1 (ε / (2 * d + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    obtain ⟨w, hw, hdw⟩ := (Metric.infDist_lt_iff hΩ).1 (lt_add_of_pos_right d hδ)
    have hδ_le : δ * (2 * d + δ) ≤ ε := by
      have h1 : δ ≤ 1 := min_le_left _ _
      have h2 : δ * (2 * d + 2) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith
    have hxw_sq : ‖x - w‖ ^ 2 ≤ d ^ 2 + ε := by
      rw [← dist_eq_norm]
      have hsq : dist x w ^ 2 ≤ (d + δ) ^ 2 := by nlinarith [dist_nonneg (x := x) (y := w)]
      linarith
    have hle_sup : ⟪2 • x, w⟫_ℝ - ‖w‖ ^ 2 ≤
        sSup ((fun z : H ↦ ⟪2 • x, z⟫_ℝ - ‖z‖ ^ 2) '' Ω) :=
      le_csSup (bddAbove_sqDistConj_image Ω x) ⟨w, hw, rfl⟩
    rw [inner_two_smul_sub_norm_sq] at hle_sup
    linarith

/-- **DC decomposition of squared distance**: for any nonempty `Ω : Set H`,
`Metric.infDist x Ω ^ 2 = ‖x‖ ^ 2 - sqDistConj Ω x`. -/
theorem infDist_sq_eq_norm_sq_sub_sqDistConj {Ω : Set H} (hΩ : Ω.Nonempty) (x : H) :
    Metric.infDist x Ω ^ 2 = ‖x‖ ^ 2 - sqDistConj Ω x := by
  linarith [sqDistConj_eq_norm_sq_sub_infDist_sq hΩ x]

/-- Relation between `sqDistConj Ω` and `VariationalAnalysis.halfInfDistSq Ω`. -/
theorem sqDistConj_eq_norm_sq_sub_two_mul_halfInfDistSq {Ω : Set H} (hΩ : Ω.Nonempty) (x : H) :
    sqDistConj Ω x = ‖x‖ ^ 2 - 2 * VariationalAnalysis.halfInfDistSq Ω x := by
  rw [sqDistConj_eq_norm_sq_sub_infDist_sq hΩ, VariationalAnalysis.halfInfDistSq_def]
  ring

/-- For any nonempty set `Ω : Set H` (not necessarily convex or closed), `sqDistConj Ω` is convex
on `Set.univ`. -/
theorem convexOn_sqDistConj {Ω : Set H} (hΩ : Ω.Nonempty) :
    ConvexOn ℝ Set.univ (sqDistConj Ω) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [sqDistConj_def]
  refine csSup_le (hΩ.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  have hlin : ⟪2 • (a • x + b • y), w⟫_ℝ - ‖w‖ ^ 2 =
      a * (⟪2 • x, w⟫_ℝ - ‖w‖ ^ 2) + b * (⟪2 • y, w⟫_ℝ - ‖w‖ ^ 2) := by
    rw [smul_add, smul_comm 2 a x, smul_comm 2 b y, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    linear_combination (-(‖w‖ ^ 2)) * hab.symm
  have hx_le : ⟪2 • x, w⟫_ℝ - ‖w‖ ^ 2 ≤ sqDistConj Ω x :=
    le_csSup (bddAbove_sqDistConj_image Ω x) ⟨w, hw, rfl⟩
  have hy_le : ⟪2 • y, w⟫_ℝ - ‖w‖ ^ 2 ≤ sqDistConj Ω y :=
    le_csSup (bddAbove_sqDistConj_image Ω y) ⟨w, hw, rfl⟩
  rw [hlin]
  nlinarith

/-- For any nonempty `Ω : Set H`, `sqDistConj Ω` is globally continuous. -/
theorem continuous_sqDistConj {Ω : Set H} (hΩ : Ω.Nonempty) : Continuous (sqDistConj Ω) := by
  have heq : sqDistConj Ω = fun x ↦ ‖x‖ ^ 2 - Metric.infDist x Ω ^ 2 :=
    funext (sqDistConj_eq_norm_sq_sub_infDist_sq hΩ)
  rw [heq]
  exact (continuous_norm.pow 2).sub ((Metric.continuous_infDist_pt Ω).pow 2)

section Complete

variable [CompleteSpace H]

/-- **Gradient formula for `sqDistConj`**: when `Ω` is nonempty, closed, and convex in a Hilbert
space `H`, `sqDistConj Ω` is Fréchet differentiable everywhere with gradient `2 • metricProj Ω x`.
-/
theorem hasGradientAt_sqDistConj_of_isClosed_convex {Ω : Set H} (hΩ_ne : Ω.Nonempty)
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (x : H) :
    HasGradientAt (sqDistConj Ω) (2 • metricProj Ω x) x := by
  have heq : sqDistConj Ω = fun z ↦ ‖z‖ ^ 2 - 2 * VariationalAnalysis.halfInfDistSq Ω z :=
    funext (sqDistConj_eq_norm_sq_sub_two_mul_halfInfDistSq hΩ_ne)
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasGradientAt_norm_sq_univ x).hasFDerivAt
  have h2 := (VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex
    hΩ_ne hΩ_cl hΩ_conv x).hasFDerivAt.const_mul (2 : ℝ)
  convert h1.sub h2 using 1
  ext v
  simp only [sub_apply, add_apply, InnerProductSpace.toDual_apply_apply,
    metricProj_eq_nearestPointProj hΩ_ne hΩ_cl hΩ_conv x, two_smul, inner_add_left,
    inner_sub_left]
  ring

/-- Pointwise `gradient` form of `hasGradientAt_sqDistConj_of_isClosed_convex`. -/
theorem gradient_sqDistConj_of_isClosed_convex {Ω : Set H} (hΩ_ne : Ω.Nonempty)
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (x : H) :
    gradient (sqDistConj Ω) x = 2 • metricProj Ω x :=
  (hasGradientAt_sqDistConj_of_isClosed_convex hΩ_ne hΩ_cl hΩ_conv x).gradient

/-- For nonempty closed convex `Ω`, `∂(sqDistConj Ω)(x) = {2 • metricProj Ω x}`. -/
theorem subdifferential_sqDistConj_of_isClosed_convex {Ω : Set H} (hΩ_ne : Ω.Nonempty)
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (x : H) :
    subdifferential (innerₗ H) (fun z ↦ (sqDistConj Ω z : EReal)) x = {2 • metricProj Ω x} := by
  have hgrad : HasGradientAt (fun z ↦ ((sqDistConj Ω z : EReal)).toReal)
      (2 • metricProj Ω x) x := by
    simpa only [EReal.toReal_coe] using
      hasGradientAt_sqDistConj_of_isClosed_convex hΩ_ne hΩ_cl hΩ_conv x
  exact subdifferential_innerₗ_eq_singleton_of_hasGradientAt
    (convex_epigraph_coe_real (convexOn_sqDistConj hΩ_ne))
    (fun z ↦ EReal.coe_ne_bot _) isOpen_univ (mem_univ x)
    (fun z _ ↦ EReal.coe_ne_top _) hgrad

end Complete

end SqDistConj

/-! ### 2. Quadratic Distance-Penalty Convergence -/

section DistancePenaltyConvergence

/-- Quadratic distance-penalty objective
`distPenaltyObj f s Ω lam x = f x + (lam / 2) * ∑ i ∈ s, Metric.infDist x (Ω i) ^ 2`. -/
@[expose] noncomputable def distPenaltyObj {H ι : Type*} [PseudoMetricSpace H] (f : H → ℝ)
    (s : Finset ι) (Ω : ι → Set H) (lam : ℝ) (x : H) : ℝ :=
  f x + (lam / 2) * ∑ i ∈ s, Metric.infDist x (Ω i) ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.distPenaltyObj`. -/
theorem distPenaltyObj_def {H ι : Type*} [PseudoMetricSpace H] (f : H → ℝ) (s : Finset ι)
    (Ω : ι → Set H) (lam : ℝ) (x : H) :
    distPenaltyObj f s Ω lam x = f x + (lam / 2) * ∑ i ∈ s, Metric.infDist x (Ω i) ^ 2 := rfl

/-- Zero penalty weight recovers `f`. -/
@[simp, grind =] theorem distPenaltyObj_zero {H ι : Type*} [PseudoMetricSpace H] (f : H → ℝ)
    (s : Finset ι) (Ω : ι → Set H) (x : H) : distPenaltyObj f s Ω 0 x = f x := by
  simp [distPenaltyObj_def]

/-- Empty constraint index finset recovers `f`. -/
@[simp, grind =] theorem distPenaltyObj_empty {H ι : Type*} [PseudoMetricSpace H] (f : H → ℝ)
    (Ω : ι → Set H) (lam : ℝ) (x : H) : distPenaltyObj f ∅ Ω lam x = f x := by
  simp [distPenaltyObj_def]

/-- On feasible points `x ∈ ⋂ i ∈ s, Ω i`, the distance-penalty objective equals `f x`. -/
theorem distPenaltyObj_of_mem {H ι : Type*} [PseudoMetricSpace H] (f : H → ℝ) {s : Finset ι}
    {Ω : ι → Set H} (lam : ℝ) {x : H} (hx : x ∈ ⋂ i ∈ s, Ω i) :
    distPenaltyObj f s Ω lam x = f x := by
  rw [distPenaltyObj_def]
  have hsum : ∑ i ∈ s, Metric.infDist x (Ω i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Metric.infDist_zero_of_mem (Set.mem_iInter₂.1 hx i hi), zero_pow two_ne_zero]
  rw [hsum, mul_zero, add_zero]

/-- For `0 ≤ lam`, `f x ≤ distPenaltyObj f s Ω lam x`. -/
theorem le_distPenaltyObj_of_nonneg {H ι : Type*} [PseudoMetricSpace H] (f : H → ℝ)
    (s : Finset ι) (Ω : ι → Set H) {lam : ℝ} (hlam : 0 ≤ lam) (x : H) :
    f x ≤ distPenaltyObj f s Ω lam x := by
  rw [distPenaltyObj_def]
  have hnn : 0 ≤ (lam / 2) * ∑ i ∈ s, Metric.infDist x (Ω i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- **Quadratic distance-penalty convergence (filter-general form)**: if `f` is lower
semicontinuous, each `Ω i` (`i ∈ s`) is closed, `x_opt` minimizes `f` on `⋂ i ∈ s, Ω i`,
`lam a → +∞`, `x a` globally minimizes `distPenaltyObj f s Ω (lam a)` eventually along a
nontrivial filter `l`, and `x a → xbar`, then `xbar ∈ ⋂ i ∈ s, Ω i` and `xbar` minimizes `f` on
`⋂ i ∈ s, Ω i`. -/
theorem isMinOn_of_tendsto_isMinOn_distPenaltyObj {H ι α : Type*} [PseudoMetricSpace H]
    {l : Filter α} [l.NeBot] {f : H → ℝ} (hf : LowerSemicontinuous f) {s : Finset ι}
    {Ω : ι → Set H} (hclosed : ∀ i ∈ s, IsClosed (Ω i)) {x_opt : H}
    (hx_opt : x_opt ∈ ⋂ i ∈ s, Ω i) (hopt : IsMinOn f (⋂ i ∈ s, Ω i) x_opt)
    {lam : α → ℝ} (hlam : Tendsto lam l atTop)
    {x : α → H} (hmin : ∀ᶠ a in l, IsMinOn (distPenaltyObj f s Ω (lam a)) Set.univ (x a))
    {xbar : H} (hx_lim : Tendsto x l (𝓝 xbar)) :
    xbar ∈ (⋂ i ∈ s, Ω i) ∧ IsMinOn f (⋂ i ∈ s, Ω i) xbar := by
  have hf_xbar : LowerSemicontinuousAt f xbar := hf xbar
  have hfx_ev : ∀ᶠ a in l, f xbar - 1 < f (x a) :=
    hx_lim.eventually (hf_xbar (f xbar - 1) (sub_lt_self _ zero_lt_one))
  have hlam_pos : ∀ᶠ a in l, 1 ≤ lam a := hlam.eventually (eventually_ge_atTop 1)
  have hpen_le : ∀ᶠ a in l, distPenaltyObj f s Ω (lam a) (x a) ≤ f x_opt := by
    filter_upwards [hmin] with a ha
    have hle : distPenaltyObj f s Ω (lam a) (x a) ≤ distPenaltyObj f s Ω (lam a) x_opt :=
      ha (mem_univ x_opt)
    rwa [distPenaltyObj_of_mem f (lam a) hx_opt] at hle
  have hsum_le : ∀ᶠ a in l,
      ∑ i ∈ s, Metric.infDist (x a) (Ω i) ^ 2 ≤ 2 * (f x_opt - (f xbar - 1)) / lam a := by
    filter_upwards [hfx_ev, hlam_pos, hpen_le] with a hfxa hlama hpena
    rw [distPenaltyObj_def] at hpena
    have hlam0 : 0 < lam a := lt_of_lt_of_le zero_lt_one hlama
    rw [le_div_iff₀ hlam0]
    nlinarith
  have hdiv_lim : Tendsto (fun a ↦ 2 * (f x_opt - (f xbar - 1)) / lam a) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlam)
  have hsum_zero : Tendsto (fun a ↦ ∑ i ∈ s, Metric.infDist (x a) (Ω i) ^ 2) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_lim
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le
  have hcont_sum : Continuous (fun z : H ↦ ∑ i ∈ s, Metric.infDist z (Ω i) ^ 2) :=
    continuous_finsetSum s fun i _ ↦ (Metric.continuous_infDist_pt (Ω i)).pow 2
  have hsum_xbar : ∑ i ∈ s, Metric.infDist xbar (Ω i) ^ 2 = 0 :=
    tendsto_nhds_unique ((hcont_sum.tendsto xbar).comp hx_lim) hsum_zero
  have hmem_xbar : xbar ∈ ⋂ i ∈ s, Ω i := by
    rw [Set.mem_iInter₂]
    intro i hi
    have hsq0 : Metric.infDist xbar (Ω i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (Metric.infDist xbar (Ω j))).1
        hsum_xbar i hi
    have hne : (Ω i).Nonempty := ⟨x_opt, Set.mem_iInter₂.1 hx_opt i hi⟩
    exact (hclosed i hi).mem_iff_infDist_zero hne |>.2 (sq_eq_zero_iff.1 hsq0)
  refine ⟨hmem_xbar, fun y hy ↦ ?_⟩
  have hfy_ge : f x_opt ≤ f y := hopt hy
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hf_eps : ∀ᶠ a in l, f xbar - ε < f (x a) :=
    hx_lim.eventually (hf_xbar (f xbar - ε) (sub_lt_self _ hε))
  have hle_y : ∀ᶠ a in l, f (x a) ≤ f y := by
    filter_upwards [hlam_pos, hpen_le] with a hlama hpena
    exact (le_distPenaltyObj_of_nonneg f s Ω (by linarith) (x a)).trans (hpena.trans hfy_ge)
  obtain ⟨a, hfa, hfb⟩ := (hf_eps.and hle_y).exists
  linarith

/-- **Quadratic distance-penalty convergence (subsequence form)**: if `f` is lower semicontinuous,
each `Ω i` (`i ∈ s`) is closed, `x_opt` minimizes `f` on `⋂ i ∈ s, Ω i`, `lam n → +∞`, `x n`
globally minimizes `distPenaltyObj f s Ω (lam n)` for all `n`, and `x ∘ φ → xbar` along a strictly
monotone `φ : ℕ → ℕ`, then `xbar ∈ ⋂ i ∈ s, Ω i` and `xbar` minimizes `f` on `⋂ i ∈ s, Ω i`. -/
theorem isMinOn_of_tendsto_subseq_isMinOn_distPenaltyObj {H ι : Type*} [PseudoMetricSpace H]
    {f : H → ℝ} (hf : LowerSemicontinuous f) {s : Finset ι} {Ω : ι → Set H}
    (hclosed : ∀ i ∈ s, IsClosed (Ω i)) {x_opt : H} (hx_opt : x_opt ∈ ⋂ i ∈ s, Ω i)
    (hopt : IsMinOn f (⋂ i ∈ s, Ω i) x_opt) {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    {x : ℕ → H} (hmin : ∀ n, IsMinOn (distPenaltyObj f s Ω (lam n)) Set.univ (x n))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xbar : H} (hx_lim : Tendsto (x ∘ φ) atTop (𝓝 xbar)) :
    xbar ∈ (⋂ i ∈ s, Ω i) ∧ IsMinOn f (⋂ i ∈ s, Ω i) xbar :=
  isMinOn_of_tendsto_isMinOn_distPenaltyObj hf hclosed hx_opt hopt (hlam.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun k ↦ hmin (φ k)) hx_lim

/-- On `PiLp 2 (fun _ : k ↦ H)` with finite `k`, the squared distance to a nonempty product set
`productSet S` splits as `∑ ℓ : k, Metric.infDist (X ℓ) (S ℓ) ^ 2`. -/
theorem infDist_productSet_sq {k H : Type*} [Fintype k] [SeminormedAddCommGroup H] {S : k → Set H}
    (hS : ∀ ℓ, (S ℓ).Nonempty) (X : PiLp 2 fun _ : k ↦ H) :
    Metric.infDist X (productSet S) ^ 2 = ∑ ℓ : k, Metric.infDist (X ℓ) (S ℓ) ^ 2 := by
  have hprod_ne : (productSet S).Nonempty := nonempty_productSet_iff.2 hS
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let c : ℝ := (Fintype.card k : ℝ) + 1
    have hc : 0 < c := by positivity
    have hchoose : ∀ ℓ : k, ∃ y ∈ S ℓ, dist (X ℓ) y ^ 2 ≤ Metric.infDist (X ℓ) (S ℓ) ^ 2 + ε / c :=
      fun ℓ ↦ by
        set dℓ := Metric.infDist (X ℓ) (S ℓ)
        have hd0 : 0 ≤ dℓ := Metric.infDist_nonneg
        set δ : ℝ := min 1 ((ε / c) / (2 * dℓ + 2))
        have hδ : 0 < δ := lt_min zero_lt_one (div_pos (div_pos hε hc) (by positivity))
        obtain ⟨y, hy, hdy⟩ := (Metric.infDist_lt_iff (hS ℓ)).1 (lt_add_of_pos_right dℓ hδ)
        refine ⟨y, hy, ?_⟩
        have h1 : δ ≤ 1 := min_le_left _ _
        have h2 : δ * (2 * dℓ + 2) ≤ ε / c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
        have hsq : dist (X ℓ) y ^ 2 ≤ (dℓ + δ) ^ 2 := by nlinarith [dist_nonneg (x := X ℓ) (y := y)]
        nlinarith
    choose y hy_mem hy_sq using hchoose
    let Y : PiLp 2 fun _ : k ↦ H := WithLp.toLp 2 y
    have hY_mem : Y ∈ productSet S := fun ℓ ↦ hy_mem ℓ
    have hdist_le : Metric.infDist X (productSet S) ≤ dist X Y :=
      Metric.infDist_le_dist_of_mem hY_mem
    have hsq_le : Metric.infDist X (productSet S) ^ 2 ≤ dist X Y ^ 2 :=
      sq_le_sq' (by linarith [Metric.infDist_nonneg (x := X) (s := productSet S)]) hdist_le
    rw [PiLp.dist_sq_eq_of_L2 X Y] at hsq_le
    have hsum_le : ∑ ℓ : k, dist (X ℓ) (Y ℓ) ^ 2 ≤
        ∑ ℓ : k, (Metric.infDist (X ℓ) (S ℓ) ^ 2 + ε / c) :=
      Finset.sum_le_sum fun ℓ _ ↦ hy_sq ℓ
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
    have hcard_le : (Fintype.card k : ℝ) * (ε / c) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith
    linarith
  · have hsqrt : Real.sqrt (∑ ℓ : k, Metric.infDist (X ℓ) (S ℓ) ^ 2) ≤
        Metric.infDist X (productSet S) := by
      refine (Metric.le_infDist hprod_ne).2 fun Y hY ↦ Real.sqrt_le_iff.2 ⟨dist_nonneg, ?_⟩
      rw [PiLp.dist_sq_eq_of_L2 X Y]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have hle : Metric.infDist (X ℓ) (S ℓ) ≤ dist (X ℓ) (Y ℓ) :=
        Metric.infDist_le_dist_of_mem (hY ℓ)
      exact sq_le_sq' (by linarith [Metric.infDist_nonneg (x := X ℓ) (s := S ℓ)]) hle
    have hsum_nn : 0 ≤ ∑ ℓ : k, Metric.infDist (X ℓ) (S ℓ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∑ ℓ : k, Metric.infDist (X ℓ) (S ℓ) ^ 2
        = Real.sqrt (∑ ℓ : k, Metric.infDist (X ℓ) (S ℓ) ^ 2) ^ 2 :=
          (Real.sq_sqrt hsum_nn).symm
      _ ≤ Metric.infDist X (productSet S) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ ℓ : k, Metric.infDist (X ℓ) (S ℓ) ^ 2)]) hsqrt

/-- Finite intersections of `productSet` families commute with coordinate intersections. -/
theorem productSet_biInter {k H ι : Type*} (s : Finset ι) (Ω : k → ι → Set H) :
    (⋂ i ∈ s, productSet (fun ℓ ↦ Ω ℓ i)) = productSet (fun ℓ ↦ ⋂ i ∈ s, Ω ℓ i) := by
  ext X
  simp only [Set.mem_iInter, mem_productSet_iff]
  exact ⟨fun h ℓ i hi ↦ h i hi ℓ, fun h i hi ℓ ↦ h ℓ i hi⟩

/-- **Product-space distance-penalty identity**: on `PiLp 2 (fun _ : k ↦ H)`, penalizing the
rowwise product sets `productSet (fun ℓ ↦ Ω ℓ i)` agrees with the double sum of squared coordinate
distances `∑ ℓ : k, ∑ i ∈ s, Metric.infDist (X ℓ) (Ω ℓ i) ^ 2`. -/
theorem distPenaltyObj_prod {k H ι : Type*} [Fintype k] [SeminormedAddCommGroup H]
    (F : (PiLp 2 fun _ : k ↦ H) → ℝ) (s : Finset ι) (Ω : k → ι → Set H)
    (hΩ : ∀ ℓ, ∀ i ∈ s, (Ω ℓ i).Nonempty) (lam : ℝ) (X : PiLp 2 fun _ : k ↦ H) :
    distPenaltyObj F s (fun i ↦ productSet (fun ℓ ↦ Ω ℓ i)) lam X =
      F X + (lam / 2) * ∑ ℓ : k, ∑ i ∈ s, Metric.infDist (X ℓ) (Ω ℓ i) ^ 2 := by
  rw [distPenaltyObj_def]
  have hsum : ∑ i ∈ s, Metric.infDist X (productSet fun ℓ ↦ Ω ℓ i) ^ 2 =
      ∑ ℓ : k, ∑ i ∈ s, Metric.infDist (X ℓ) (Ω ℓ i) ^ 2 := by
    calc ∑ i ∈ s, Metric.infDist X (productSet fun ℓ ↦ Ω ℓ i) ^ 2
        = ∑ i ∈ s, ∑ ℓ : k, Metric.infDist (X ℓ) (Ω ℓ i) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ infDist_productSet_sq (fun ℓ ↦ hΩ ℓ i hi) X
      _ = ∑ ℓ : k, ∑ i ∈ s, Metric.infDist (X ℓ) (Ω ℓ i) ^ 2 := Finset.sum_comm
  rw [hsum]

/-- **Product / matrix distance-penalty convergence (filter-general form)** on
`PiLp 2 (fun _ : k ↦ H)`. Taking `H = EuclideanSpace ℝ (Fin d)` recovers the Frobenius-normed
matrix space $\mathbb{R}^{k \times d}$. -/
theorem isMinOn_prod_of_tendsto_isMinOn_distPenaltyObj {k H ι α : Type*} [Fintype k]
    [SeminormedAddCommGroup H] {l : Filter α} [l.NeBot] {F : (PiLp 2 fun _ : k ↦ H) → ℝ}
    (hF : LowerSemicontinuous F) {s : Finset ι} {Ω : k → ι → Set H}
    (hclosed : ∀ ℓ, ∀ i ∈ s, IsClosed (Ω ℓ i))
    {X_opt : PiLp 2 fun _ : k ↦ H} (hX_opt : X_opt ∈ productSet (fun ℓ ↦ ⋂ i ∈ s, Ω ℓ i))
    (hopt : IsMinOn F (productSet (fun ℓ ↦ ⋂ i ∈ s, Ω ℓ i)) X_opt)
    {lam : α → ℝ} (hlam : Tendsto lam l atTop) {X : α → PiLp 2 fun _ : k ↦ H}
    (hmin : ∀ᶠ a in l, IsMinOn
      (fun Y ↦ F Y + (lam a / 2) * ∑ ℓ : k, ∑ i ∈ s, Metric.infDist (Y ℓ) (Ω ℓ i) ^ 2)
      Set.univ (X a))
    {Xbar : PiLp 2 fun _ : k ↦ H} (hX_lim : Tendsto X l (𝓝 Xbar)) :
    Xbar ∈ productSet (fun ℓ ↦ ⋂ i ∈ s, Ω ℓ i) ∧
      IsMinOn F (productSet (fun ℓ ↦ ⋂ i ∈ s, Ω ℓ i)) Xbar := by
  have hΩ_ne : ∀ ℓ, ∀ i ∈ s, (Ω ℓ i).Nonempty := fun ℓ i hi ↦
    ⟨X_opt ℓ, Set.mem_iInter₂.1 (hX_opt ℓ) i hi⟩
  have hcl_prod : ∀ i ∈ s, IsClosed (productSet fun ℓ ↦ Ω ℓ i) := fun i hi ↦
    isClosed_productSet fun ℓ ↦ hclosed ℓ i hi
  have hmin_pen : ∀ᶠ a in l,
      IsMinOn (distPenaltyObj F s (fun i ↦ productSet fun ℓ ↦ Ω ℓ i) (lam a)) Set.univ (X a) := by
    filter_upwards [hmin] with a ha
    have heq_fn : distPenaltyObj F s (fun i ↦ productSet fun ℓ ↦ Ω ℓ i) (lam a) =
        fun Y ↦ F Y + (lam a / 2) * ∑ ℓ : k, ∑ i ∈ s, Metric.infDist (Y ℓ) (Ω ℓ i) ^ 2 :=
      funext fun Y ↦ distPenaltyObj_prod F s Ω hΩ_ne (lam a) Y
    rwa [heq_fn]
  rw [← productSet_biInter] at hX_opt hopt ⊢
  exact isMinOn_of_tendsto_isMinOn_distPenaltyObj hF hcl_prod hX_opt hopt hlam hmin_pen hX_lim

/-- **Product / matrix distance-penalty convergence (subsequence form)** on
`PiLp 2 (fun _ : k ↦ H)`. -/
theorem isMinOn_prod_of_tendsto_subseq_isMinOn_distPenaltyObj {k H ι : Type*} [Fintype k]
    [SeminormedAddCommGroup H] {F : (PiLp 2 fun _ : k ↦ H) → ℝ} (hF : LowerSemicontinuous F)
    {s : Finset ι} {Ω : k → ι → Set H} (hclosed : ∀ ℓ, ∀ i ∈ s, IsClosed (Ω ℓ i))
    {X_opt : PiLp 2 fun _ : k ↦ H} (hX_opt : X_opt ∈ productSet (fun ℓ ↦ ⋂ i ∈ s, Ω ℓ i))
    (hopt : IsMinOn F (productSet (fun ℓ ↦ ⋂ i ∈ s, Ω ℓ i)) X_opt)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {X : ℕ → PiLp 2 fun _ : k ↦ H}
    (hmin : ∀ n, IsMinOn
      (fun Y ↦ F Y + (lam n / 2) * ∑ ℓ : k, ∑ i ∈ s, Metric.infDist (Y ℓ) (Ω ℓ i) ^ 2)
      Set.univ (X n))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Xbar : PiLp 2 fun _ : k ↦ H}
    (hX_lim : Tendsto (X ∘ φ) atTop (𝓝 Xbar)) :
    Xbar ∈ productSet (fun ℓ ↦ ⋂ i ∈ s, Ω ℓ i) ∧
      IsMinOn F (productSet (fun ℓ ↦ ⋂ i ∈ s, Ω ℓ i)) Xbar :=
  isMinOn_prod_of_tendsto_isMinOn_distPenaltyObj hF hclosed hX_opt hopt
    (hlam.comp hφ.tendsto_atTop) (Eventually.of_forall fun k ↦ hmin (φ k)) hX_lim

end DistancePenaltyConvergence

/-! ### 3. Normal Cone Finite-Intersection Sum Rule -/

section NormalConeIntersection

/-- The extended-real indicator of a finite intersection equals the sum of the indicators. -/
theorem erealIndicator_biInter_eq_sum {X ι : Type*} (s : Finset ι) (Ω : ι → Set X) :
    erealIndicator (⋂ i ∈ s, Ω i) = ∑ i ∈ s, erealIndicator (Ω i) := by
  classical
  funext z
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_apply, Finset.sum_insert hat, ← Finset.sum_apply, ← ih]
    by_cases hza : z ∈ Ω a <;> by_cases hzt : z ∈ ⋂ i ∈ t, Ω i
    · simp [hza, hzt]
    · simp [hza, hzt]
    · simp [hza, EReal.top_add_of_ne_bot (erealIndicator_ne_bot _ _)]
    · simp [hza, hzt]

/-- **Normal-cone finite-intersection sum rule**: in a finite-dimensional real inner product space,
if each `Ω i` (`i ∈ s`) is convex and `⋂ i ∈ s, intrinsicInterior ℝ (Ω i)` is nonempty, then
`normalCone (⋂ i ∈ s, Ω i) x = ∑ i ∈ s, normalCone (Ω i) x` at every `x : H`. -/
theorem normalCone_biInter_eq_sum {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (s : Finset ι) (Ω : ι → Set H) (hΩ : ∀ i ∈ s, Convex ℝ (Ω i))
    (hri : (⋂ i ∈ s, intrinsicInterior ℝ (Ω i)).Nonempty) (x : H) :
    normalCone (⋂ i ∈ s, Ω i) x = ∑ i ∈ s, normalCone (Ω i) x := by
  have hsub := ConvexAnalysis.subdifferential_innerₗ_finset_sum_eq_of_iInter_intrinsicInterior s
    (fun i ↦ erealIndicator (Ω i)) (fun i hi ↦ convex_epigraph_indicator (hΩ i hi))
    (fun i _ z ↦ erealIndicator_ne_bot (Ω i) z) ?_ x
  · rw [← erealIndicator_biInter_eq_sum s Ω] at hsub
    change erealSubdifferential (erealIndicator (⋂ i ∈ s, Ω i)) x =
        ∑ i ∈ s, erealSubdifferential (erealIndicator (Ω i)) x at hsub
    simpa only [erealSubdifferential_erealIndicator_eq_normalCone] using hsub
  · convert hri using 2 with i
    ext z
    simp

/-- Two-set specialization of `normalCone_biInter_eq_sum`: if `Ω₁, Ω₂` are convex with
intersecting relative interiors, then `normalCone (Ω₁ ∩ Ω₂) x = normalCone Ω₁ x + normalCone Ω₂ x`
for every `x : H`. -/
theorem normalCone_inter_eq_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {Ω₁ Ω₂ : Set H} (hΩ₁ : Convex ℝ Ω₁) (hΩ₂ : Convex ℝ Ω₂)
    (hri : (intrinsicInterior ℝ Ω₁ ∩ intrinsicInterior ℝ Ω₂).Nonempty) (x : H) :
    normalCone (Ω₁ ∩ Ω₂) x = normalCone Ω₁ x + normalCone Ω₂ x := by
  let Ω : Bool → Set H := fun b ↦ if b then Ω₁ else Ω₂
  have hconv : ∀ b ∈ (Finset.univ : Finset Bool), Convex ℝ (Ω b) := fun b _ ↦ by
    cases b
    · simpa [Ω] using hΩ₂
    · simpa [Ω] using hΩ₁
  have hri_b : (⋂ b ∈ (Finset.univ : Finset Bool), intrinsicInterior ℝ (Ω b)).Nonempty := by
    obtain ⟨z, hz₁, hz₂⟩ := hri
    refine ⟨z, Set.mem_iInter₂.2 fun b _ ↦ ?_⟩
    cases b
    · exact hz₂
    · exact hz₁
  have hsum := normalCone_biInter_eq_sum Finset.univ Ω hconv hri_b x
  have hinter : (⋂ b ∈ (Finset.univ : Finset Bool), Ω b) = Ω₁ ∩ Ω₂ := by
    ext z; simp [Ω, Bool.forall_bool, and_comm]
  have hadd : (∑ b ∈ (Finset.univ : Finset Bool), normalCone (Ω b) x) =
      normalCone Ω₁ x + normalCone Ω₂ x := by
    rw [Fintype.sum_bool]
    simp [Ω]
  rw [hinter, hadd] at hsum
  exact hsum

end NormalConeIntersection

/-! ### 4. Penalized DC Criticality and Convergence -/

section PenalizedDCCriticality

section PenalizedDefs

variable {H ι : Type*} [NormedAddCommGroup H]

/-- Left convex component `g x + (lam / 2) * (s.card : ℝ) * ‖x‖ ^ 2` of the distance-penalized
DC decomposition. -/
@[expose] noncomputable def penalizedDCLeft (g : H → ℝ) (s : Finset ι) (lam : ℝ)
    (x : H) : ℝ :=
  g x + (lam / 2) * (s.card : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.penalizedDCLeft`. -/
theorem penalizedDCLeft_def (g : H → ℝ) (s : Finset ι) (lam : ℝ) (x : H) :
    penalizedDCLeft g s lam x = g x + (lam / 2) * (s.card : ℝ) * ‖x‖ ^ 2 := rfl

/-- Zero penalty weight reduces `penalizedDCLeft` to `g`. -/
@[simp, grind =] theorem penalizedDCLeft_zero (g : H → ℝ) (s : Finset ι) (x : H) :
    penalizedDCLeft g s 0 x = g x := by simp [penalizedDCLeft_def]

/-- Empty constraint finset reduces `penalizedDCLeft` to `g`. -/
@[simp, grind =] theorem penalizedDCLeft_empty (g : H → ℝ) (lam : ℝ) (x : H) :
    penalizedDCLeft g (∅ : Finset ι) lam x = g x := by simp [penalizedDCLeft_def]

end PenalizedDefs

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Right convex component `h x + (lam / 2) * ∑ i ∈ s, sqDistConj (Ω i) x` of the
distance-penalized DC decomposition. -/
@[expose] noncomputable def penalizedDCRight (h : H → ℝ) (s : Finset ι) (Ω : ι → Set H)
    (lam : ℝ) (x : H) : ℝ :=
  h x + (lam / 2) * ∑ i ∈ s, sqDistConj (Ω i) x

/-- Definitional unfolding of `PaperLib.Optimization.penalizedDCRight`. -/
theorem penalizedDCRight_def (h : H → ℝ) (s : Finset ι) (Ω : ι → Set H) (lam : ℝ) (x : H) :
    penalizedDCRight h s Ω lam x = h x + (lam / 2) * ∑ i ∈ s, sqDistConj (Ω i) x := rfl

/-- Zero penalty weight reduces `penalizedDCRight` to `h`. -/
@[simp, grind =] theorem penalizedDCRight_zero (h : H → ℝ) (s : Finset ι) (Ω : ι → Set H)
    (x : H) : penalizedDCRight h s Ω 0 x = h x := by simp [penalizedDCRight_def]

/-- Empty constraint finset reduces `penalizedDCRight` to `h`. -/
@[simp, grind =] theorem penalizedDCRight_empty (h : H → ℝ) (Ω : ι → Set H) (lam : ℝ) (x : H) :
    penalizedDCRight h (∅ : Finset ι) Ω lam x = h x := by simp [penalizedDCRight_def]

/-- Exact objective equivalence between the penalized DC difference and `distPenaltyObj`. -/
theorem penalizedDCLeft_sub_penalizedDCRight (g h : H → ℝ) {s : Finset ι} {Ω : ι → Set H}
    (hΩ : ∀ i ∈ s, (Ω i).Nonempty) (lam : ℝ) (x : H) :
    penalizedDCLeft g s lam x - penalizedDCRight h s Ω lam x =
      distPenaltyObj (fun z ↦ g z - h z) s Ω lam x := by
  rw [penalizedDCLeft_def, penalizedDCRight_def, distPenaltyObj_def]
  have hsum : ∑ i ∈ s, Metric.infDist x (Ω i) ^ 2 =
      (s.card : ℝ) * ‖x‖ ^ 2 - ∑ i ∈ s, sqDistConj (Ω i) x := by
    calc ∑ i ∈ s, Metric.infDist x (Ω i) ^ 2
        = ∑ i ∈ s, (‖x‖ ^ 2 - sqDistConj (Ω i) x) :=
          Finset.sum_congr rfl fun i hi ↦ infDist_sq_eq_norm_sq_sub_sqDistConj (hΩ i hi) x
      _ = ∑ _ ∈ s, ‖x‖ ^ 2 - ∑ i ∈ s, sqDistConj (Ω i) x :=
          Finset.sum_sub_distrib (f := fun _ ↦ ‖x‖ ^ 2) (g := fun i ↦ sqDistConj (Ω i) x)
      _ = (s.card : ℝ) * ‖x‖ ^ 2 - ∑ i ∈ s, sqDistConj (Ω i) x := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  ring

/-- Convexity of `penalizedDCLeft g s lam` when `g` is convex and `0 ≤ lam`. -/
theorem convexOn_penalizedDCLeft {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) (s : Finset ι)
    {lam : ℝ} (hlam : 0 ≤ lam) : ConvexOn ℝ Set.univ (penalizedDCLeft g s lam) := by
  have hq : ConvexOn ℝ Set.univ (fun z : H ↦ (lam / 2) * (s.card : ℝ) * ‖z‖ ^ 2) := by
    simpa only [smul_eq_mul, mul_assoc] using
      (convexOn_norm_sq_univ H).smul (by positivity : 0 ≤ (lam / 2) * (s.card : ℝ))
  exact hg.add hq

/-- Convexity of `penalizedDCRight h s Ω lam` when `h` is convex, each `Ω i` is nonempty, and
`0 ≤ lam`. -/
theorem convexOn_penalizedDCRight {h : H → ℝ} (hh : ConvexOn ℝ Set.univ h) {s : Finset ι}
    {Ω : ι → Set H} (hΩ : ∀ i ∈ s, (Ω i).Nonempty) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (penalizedDCRight h s Ω lam) := by
  have hsum : ConvexOn ℝ Set.univ (fun z : H ↦ ∑ i ∈ s, sqDistConj (Ω i) z) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ (convexOn_sqDistConj (hΩ i hi)).2
      (mem_univ x) (mem_univ y) ha hb hab
  have hsmul : ConvexOn ℝ Set.univ (fun z : H ↦ (lam / 2) * ∑ i ∈ s, sqDistConj (Ω i) z) := by
    simpa only [smul_eq_mul] using hsum.smul (by positivity : 0 ≤ lam / 2)
  exact hh.add hsmul

/-- A point `x : H` is a **penalized DC critical point** of `(g, h)` with quadratic distance
penalties over `Ω` (`i ∈ s`) and parameter `lam` if it is DC critical for
`(penalizedDCLeft g s lam, penalizedDCRight h s Ω lam)`. -/
@[expose] def IsPenalizedDCCritical (g h : H → ℝ) (s : Finset ι) (Ω : ι → Set H)
    (lam : ℝ) (x : H) : Prop :=
  IsDCCritical (fun z ↦ (penalizedDCLeft g s lam z : EReal))
    (fun z ↦ (penalizedDCRight h s Ω lam z : EReal)) x

/-- Definitional unfolding of `PaperLib.Optimization.IsPenalizedDCCritical`. -/
theorem isPenalizedDCCritical_def (g h : H → ℝ) (s : Finset ι) (Ω : ι → Set H) (lam : ℝ)
    (x : H) :
    IsPenalizedDCCritical g h s Ω lam x =
      IsDCCritical (fun z ↦ (penalizedDCLeft g s lam z : EReal))
        (fun z ↦ (penalizedDCRight h s Ω lam z : EReal)) x := rfl

/-- **KKT characterization of penalized DC criticality**: in a Hilbert space, for convex `g, h`,
nonempty closed convex `Ω i` (`i ∈ s`), and `0 ≤ lam`, `IsPenalizedDCCritical g h s Ω lam x` holds
iff `∃ u ∈ ∂g(x), ∃ v ∈ ∂h(x), u + ∑ i ∈ s, lam • (x - metricProj (Ω i) x) = v`. -/
theorem isPenalizedDCCritical_iff [CompleteSpace H] {g h : H → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hh : ConvexOn ℝ Set.univ h) {s : Finset ι} {Ω : ι → Set H}
    (hΩ : ∀ i ∈ s, (Ω i).Nonempty ∧ IsClosed (Ω i) ∧ Convex ℝ (Ω i)) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : H) :
    IsPenalizedDCCritical g h s Ω lam x ↔
      ∃ u ∈ subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x,
        ∃ v ∈ subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x,
          u + ∑ i ∈ s, lam • (x - metricProj (Ω i) x) = v := by
  let q : H → ℝ := fun z ↦ (lam / 2) * (s.card : ℝ) * ‖z‖ ^ 2
  let r : H → ℝ := fun z ↦ (lam / 2) * ∑ i ∈ s, sqDistConj (Ω i) z
  have hq_conv : ConvexOn ℝ Set.univ q := by
    simpa only [q, smul_eq_mul, mul_assoc] using
      (convexOn_norm_sq_univ H).smul (by positivity : 0 ≤ (lam / 2) * (s.card : ℝ))
  have hq_grad : HasGradientAt q ((lam * (s.card : ℝ)) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hg1 := (hasGradientAt_norm_sq_univ x).hasFDerivAt.const_mul ((lam / 2) * (s.card : ℝ))
    convert hg1 using 1
    ext v; simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, two_smul, inner_add_left]; ring
  have hr_conv : ConvexOn ℝ Set.univ r := by
    have hsum : ConvexOn ℝ Set.univ (fun z : H ↦ ∑ i ∈ s, sqDistConj (Ω i) z) := by
      refine ⟨convex_univ, fun a _ b _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i hi ↦ (convexOn_sqDistConj (hΩ i hi).1).2
        (mem_univ a) (mem_univ b) ht₁ ht₂ ht
    simpa only [r, smul_eq_mul] using hsum.smul (by positivity : 0 ≤ lam / 2)
  have hr_grad : HasGradientAt r (∑ i ∈ s, lam • metricProj (Ω i) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum_fd : HasFDerivAt (fun z ↦ ∑ i ∈ s, sqDistConj (Ω i) z)
        (∑ i ∈ s, InnerProductSpace.toDual ℝ H (2 • metricProj (Ω i) x)) x := by
      convert HasFDerivAt.sum fun i hi ↦
        (hasGradientAt_sqDistConj_of_isClosed_convex
          (hΩ i hi).1 (hΩ i hi).2.1 (hΩ i hi).2.2 x).hasFDerivAt using 1
      ext z; simp only [Finset.sum_apply]
    convert hsum_fd.const_mul (lam / 2) using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, sum_apply, smul_eq_mul,
      sum_inner, real_inner_smul_left, two_smul, inner_add_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsub_L : subdifferential (innerₗ H) (fun z ↦ (penalizedDCLeft g s lam z : EReal)) x =
      subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x + {(lam * (s.card : ℝ)) • x} := by
    have h1 := subdifferential_innerₗ_add_coe_of_cont hg hq_conv hq_grad.continuousAt
    have h2 : subdifferential (innerₗ H) (fun z ↦ (q z : EReal)) x =
        {(lam * (s.card : ℝ)) • x} :=
      subdifferential_innerₗ_eq_singleton_of_hasGradientAt (convex_epigraph_coe_real hq_conv)
        (fun _ ↦ EReal.coe_ne_bot _) isOpen_univ (mem_univ x) (fun _ _ ↦ EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hq_grad)
    simpa only [penalizedDCLeft_def, q, h2] using h1
  have hsub_R : subdifferential (innerₗ H) (fun z ↦ (penalizedDCRight h s Ω lam z : EReal)) x =
      subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x +
        {∑ i ∈ s, lam • metricProj (Ω i) x} := by
    have h1 := subdifferential_innerₗ_add_coe_of_cont hh hr_conv hr_grad.continuousAt
    have h2 : subdifferential (innerₗ H) (fun z ↦ (r z : EReal)) x =
        {∑ i ∈ s, lam • metricProj (Ω i) x} :=
      subdifferential_innerₗ_eq_singleton_of_hasGradientAt (convex_epigraph_coe_real hr_conv)
        (fun _ ↦ EReal.coe_ne_bot _) isOpen_univ (mem_univ x) (fun _ _ ↦ EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hr_grad)
    simpa only [penalizedDCRight_def, r, h2] using h1
  have hsum_proj : ∑ i ∈ s, lam • (x - metricProj (Ω i) x) =
      (lam * (s.card : ℝ)) • x - ∑ i ∈ s, lam • metricProj (Ω i) x := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_const, mul_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_comm]
  rw [isPenalizedDCCritical_def, isDCCritical_iff, hsub_L, hsub_R]
  constructor
  · rintro ⟨w, ⟨u, hu, _, hwL, rfl⟩, ⟨v, hv, _, hwR, heq⟩⟩
    rw [Set.mem_singleton_iff] at hwL hwR
    subst hwL hwR
    refine ⟨u, hu, v, hv, ?_⟩
    rw [hsum_proj]
    dsimp only at heq
    have hv_eq : v = u + (lam * (s.card : ℝ)) • x - ∑ i ∈ s, lam • metricProj (Ω i) x :=
      eq_sub_of_add_eq heq
    rw [hv_eq]
    abel_nf
  · rintro ⟨u, hu, v, hv, heq⟩
    rw [hsum_proj] at heq
    refine ⟨u + (lam * (s.card : ℝ)) • x,
      ⟨u, hu, (lam * (s.card : ℝ)) • x, Set.mem_singleton _, rfl⟩,
      ⟨v, hv, ∑ i ∈ s, lam • metricProj (Ω i) x, Set.mem_singleton _, ?_⟩⟩
    rw [← heq]
    abel_nf

/-- Equivalence between indicator-constrained DC criticality and normal-cone KKT criticality in a
Hilbert space when `g` is globally continuous. -/
theorem isConstrainedDCCritical_iff [CompleteSpace H] {g h : H → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hg_cont : Continuous g) {S : Set H} (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S) (x : H) :
    IsDCCritical (fun z ↦ (g z : EReal) + erealIndicator S z) (fun z ↦ (h z : EReal)) x ↔
      ∃ u ∈ subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x,
        ∃ v ∈ subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x,
          ∃ w ∈ normalCone S x, u + w = v := by
  obtain ⟨z₀, hz₀⟩ := hS_ne
  have hqual : ∃ y₀ : H, erealIndicator S y₀ ≠ ⊤ ∧ (g y₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ z in 𝓝 y₀, (g z : EReal) ≤ M :=
    ⟨z₀, by simp [hz₀], EReal.coe_ne_top _, g z₀ + 1,
      (hg_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (g z₀)))).mono
        fun _ hz ↦ EReal.coe_le_coe_iff.2 hz.le⟩
  have hsum_eq : subdifferential (innerₗ H) (fun z ↦ (g z : EReal) + erealIndicator S z) x =
      subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x + normalCone S x := by
    have hcomm : (fun z ↦ (g z : EReal) + erealIndicator S z) =
        erealIndicator S + (fun z ↦ (g z : EReal)) := funext fun z ↦ add_comm _ _
    have hmr := TauCeti.subdifferential_innerₗ_add_eq (convex_epigraph_indicator hS_conv)
      (convex_epigraph_coe_real hg) (erealIndicator_ne_bot S) (fun _ ↦ EReal.coe_ne_bot _)
      hqual x
    rw [hcomm, hmr]
    change subdifferential (innerₗ H) (erealIndicator S) x +
        subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x = _
    rw [← erealSubdifferential_def, erealSubdifferential_erealIndicator_eq_normalCone, add_comm]
  rw [isDCCritical_iff, hsum_eq]
  constructor
  · rintro ⟨_, ⟨u, hu, w, hw, rfl⟩, hv⟩
    exact ⟨u, hu, u + w, hv, w, hw, rfl⟩
  · rintro ⟨u, hu, v, hv, w, hw, rfl⟩
    exact ⟨u + w, ⟨u, hu, w, hw, rfl⟩, hv⟩

/-- **Subsequential convergence of penalized DC critical points**: in a
finite-dimensional real inner product space, if `g, h : H → ℝ` are convex, each `Ω i` (`i ∈ s`) is
nonempty, closed, and convex, `⋂ i ∈ s, intrinsicInterior ℝ (Ω i)` is nonempty, `lam n → +∞`, each
`x n` is a penalized DC critical point at parameter `lam n`, and `x ∘ φ → xbar` along a strictly
monotone `φ : ℕ → ℕ`, then `xbar ∈ ⋂ i ∈ s, Ω i` and `xbar` is a constrained DC critical point
satisfying both indicator criticality and the decomposed normal-cone inclusion
`0 ∈ ∂g(xbar) + ∑ i ∈ s, N_{Ω i}(xbar) - ∂h(xbar)`. -/
theorem isConstrainedDCCritical_of_tendsto_penalizedCritical [FiniteDimensional ℝ H]
    {g h : H → ℝ} (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ h) {s : Finset ι}
    {Ω : ι → Set H} (hΩ : ∀ i ∈ s, (Ω i).Nonempty ∧ IsClosed (Ω i) ∧ Convex ℝ (Ω i))
    (hri : (⋂ i ∈ s, intrinsicInterior ℝ (Ω i)).Nonempty) {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop) {x : ℕ → H}
    (hcrit : ∀ n, IsPenalizedDCCritical g h s Ω (lam n) (x n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {xbar : H} (hx_lim : Tendsto (x ∘ φ) atTop (𝓝 xbar)) :
    xbar ∈ (⋂ i ∈ s, Ω i) ∧
      IsDCCritical (fun z ↦ (g z : EReal) + erealIndicator (⋂ i ∈ s, Ω i) z)
        (fun z ↦ (h z : EReal)) xbar ∧
      (∃ u ∈ subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) xbar,
        ∃ v ∈ subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) xbar,
          ∃ w ∈ normalCone (⋂ i ∈ s, Ω i) xbar, u + w = v) ∧
      (∃ u ∈ subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) xbar,
        ∃ v ∈ subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) xbar,
          ∃ w ∈ ∑ i ∈ s, normalCone (Ω i) xbar, u + w = v) := by
  obtain ⟨Ug, hUg, Kg, _, hbd_g⟩ := exists_nhds_subdifferential_norm_le hg xbar
  obtain ⟨Uh, hUh, Kh, _, hbd_h⟩ := exists_nhds_subdifferential_norm_le hh xbar
  have hev_all : ∀ᶠ k in atTop,
      1 ≤ lam (φ k) ∧ x (φ k) ∈ Ug ∧ x (φ k) ∈ Uh := by
    have hlam_ev : ∀ᶠ k in atTop, 1 ≤ lam (φ k) :=
      (hlam.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 1)
    exact hlam_ev.and ((hx_lim.eventually hUg).and (hx_lim.eventually hUh))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hev_all
  let y : ℕ → H := fun k ↦ x (φ (k + K₀))
  let μ : ℕ → ℝ := fun k ↦ lam (φ (k + K₀))
  have hy_lim : Tendsto y atTop (𝓝 xbar) :=
    hx_lim.comp (tendsto_add_atTop_nat K₀)
  have hμ_lim : Tendsto μ atTop atTop :=
    (hlam.comp hφ.tendsto_atTop).comp (tendsto_add_atTop_nat K₀)
  have hμ_ge : ∀ k, 1 ≤ μ k := fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1
  have hk_eq : ∀ k : ℕ, ∃ u ∈ subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) (y k),
      ∃ v ∈ subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) (y k),
        u + ∑ i ∈ s, μ k • (y k - metricProj (Ω i) (y k)) = v := fun k ↦
    (isPenalizedDCCritical_iff hg hh hΩ (by linarith [hμ_ge k]) (y k)).1 (hcrit (φ (k + K₀)))
  choose uk huk vk hvk heq_uv using hk_eq
  have huk_bd : ∀ k, uk k ∈ Metric.closedBall (0 : H) Kg := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbd_g (y k) (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.1 (uk k) (huk k)
  have hvk_bd : ∀ k, vk k ∈ Metric.closedBall (0 : H) Kh := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbd_h (y k) (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.2 (vk k) (hvk k)
  let w : ℕ → H := fun k ↦ ∑ i ∈ s, μ k • (y k - metricProj (Ω i) (y k))
  have hw_eq : ∀ k, w k = vk k - uk k := fun k ↦ eq_sub_iff_add_eq'.2 (heq_uv k)
  have hw_norm : ∀ k, ‖w k‖ ≤ Kh + Kg := fun k ↦ by
    rw [hw_eq k]
    have hg_le : ‖uk k‖ ≤ Kg := by simpa [Metric.mem_closedBall, dist_zero_right] using huk_bd k
    have hh_le : ‖vk k‖ ≤ Kh := by simpa [Metric.mem_closedBall, dist_zero_right] using hvk_bd k
    exact (norm_sub_le (vk k) (uk k)).trans (add_le_add hh_le hg_le)
  have hri_copy : (⋂ i ∈ s, intrinsicInterior ℝ (Ω i)).Nonempty := hri
  obtain ⟨x₀, hx₀⟩ := hri_copy
  have hx₀_inter : x₀ ∈ ⋂ i ∈ s, Ω i := Set.mem_iInter₂.2 fun i hi ↦
    intrinsicInterior_subset (Set.mem_iInter₂.1 hx₀ i hi)
  have hproj_sum_le : ∀ k, μ k * ∑ i ∈ s, ‖y k - metricProj (Ω i) (y k)‖ ^ 2 ≤
      (Kh + Kg) * ‖y k - x₀‖ := fun k ↦ by
    have hterm : ∀ i ∈ s,
        ‖y k - metricProj (Ω i) (y k)‖ ^ 2 ≤ ⟪y k - metricProj (Ω i) (y k), y k - x₀⟫_ℝ :=
      fun i hi ↦ by
        have hvi := inner_sub_metricProj_le_zero (hΩ i hi).1 (hΩ i hi).2.1 (hΩ i hi).2.2 (y k)
          (Set.mem_iInter₂.1 hx₀_inter i hi)
        rw [show y k - x₀ = (y k - metricProj (Ω i) (y k)) - (x₀ - metricProj (Ω i) (y k)) by
          abel, inner_sub_right, real_inner_self_eq_norm_sq]
        linarith
    have hμ0 : 0 ≤ μ k := by linarith [hμ_ge k]
    calc μ k * ∑ i ∈ s, ‖y k - metricProj (Ω i) (y k)‖ ^ 2
        ≤ μ k * ∑ i ∈ s, ⟪y k - metricProj (Ω i) (y k), y k - x₀⟫_ℝ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hμ0
      _ = ⟪w k, y k - x₀⟫_ℝ := by
          rw [Finset.mul_sum, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_left]
      _ ≤ ‖w k‖ * ‖y k - x₀‖ := real_inner_le_norm _ _
      _ ≤ (Kh + Kg) * ‖y k - x₀‖ := mul_le_mul_of_nonneg_right (hw_norm k) (norm_nonneg _)
  have hdiv_lim : Tendsto (fun k ↦ (Kh + Kg) * ‖y k - x₀‖ / μ k) atTop (𝓝 0) := by
    have hnum : Tendsto (fun k ↦ (Kh + Kg) * ‖y k - x₀‖) atTop
        (𝓝 ((Kh + Kg) * ‖xbar - x₀‖)) :=
      tendsto_const_nhds.mul (hy_lim.sub tendsto_const_nhds).norm
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      hnum.mul (tendsto_inv_atTop_zero.comp hμ_lim)
  have hproj_zero : Tendsto (fun k ↦ ∑ i ∈ s, ‖y k - metricProj (Ω i) (y k)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_lim
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Eventually.of_forall fun k ↦
        (le_div_iff₀ (by linarith [hμ_ge k])).2 (by rw [mul_comm]; exact hproj_sum_le k))
  have hproj_cont : Tendsto (fun k ↦ ∑ i ∈ s, ‖y k - metricProj (Ω i) (y k)‖ ^ 2) atTop
      (𝓝 (∑ i ∈ s, ‖xbar - metricProj (Ω i) xbar‖ ^ 2)) :=
    tendsto_finsetSum s fun i _ ↦
      ((hy_lim.sub ((continuous_metricProj (Ω i)).tendsto xbar |>.comp hy_lim)).norm.pow 2)
  have hproj_eq0 : ∑ i ∈ s, ‖xbar - metricProj (Ω i) xbar‖ ^ 2 = 0 :=
    tendsto_nhds_unique hproj_cont hproj_zero
  have hxbar_mem : xbar ∈ ⋂ i ∈ s, Ω i := by
    rw [Set.mem_iInter₂]
    intro i hi
    have hsq0 : ‖xbar - metricProj (Ω i) xbar‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 hproj_eq0 i hi
    have heq_p : xbar = metricProj (Ω i) xbar :=
      sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
    rw [heq_p]
    exact metricProj_mem (hΩ i hi).1 (hΩ i hi).2.1 (hΩ i hi).2.2 xbar
  have hpair_bd :
      ∀ k, (uk k, vk k) ∈ Metric.closedBall (0 : H) Kg ×ˢ Metric.closedBall (0 : H) Kh :=
    fun k ↦ ⟨huk_bd k, hvk_bd k⟩
  obtain ⟨⟨ubar, vbar⟩, _, ψ, hψ_mono, hψ_lim⟩ :=
    ((isCompact_closedBall (0 : H) Kg).prod (isCompact_closedBall (0 : H) Kh)).tendsto_subseq
      hpair_bd
  have hy_sub : Tendsto (fun j ↦ y (ψ j)) atTop (𝓝 xbar) :=
    hy_lim.comp hψ_mono.tendsto_atTop
  have huk_lim : Tendsto (fun j ↦ uk (ψ j)) atTop (𝓝 ubar) :=
    (continuous_fst.tendsto _).comp hψ_lim
  have hvk_lim : Tendsto (fun j ↦ vk (ψ j)) atTop (𝓝 vbar) :=
    (continuous_snd.tendsto _).comp hψ_lim
  have hw_lim : Tendsto (fun j ↦ w (ψ j)) atTop (𝓝 (vbar - ubar)) := by
    have hsub_lim := hvk_lim.sub huk_lim
    simpa only [hw_eq] using hsub_lim
  have hg_cont : Continuous g := hg.locallyLipschitz.continuous
  have hh_cont : Continuous h := hh.locallyLipschitz.continuous
  have hubar : ubar ∈ subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) xbar := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    have hle : ∀ j, g (y (ψ j)) + ⟪uk (ψ j), z - y (ψ j)⟫_ℝ ≤ g z := fun j ↦ by
      have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) g).1 (huk (ψ j)) z
      rw [innerₗ_apply_apply, real_inner_comm] at hsub
      exact hsub
    have hlim := le_of_tendsto_of_tendsto
      ((hg_cont.tendsto xbar |>.comp hy_sub).add
        (huk_lim.inner (tendsto_const_nhds.sub hy_sub)))
      tendsto_const_nhds (Eventually.of_forall hle)
    rw [innerₗ_apply_apply, real_inner_comm]
    exact hlim
  have hvbar : vbar ∈ subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) xbar := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    have hle : ∀ j, h (y (ψ j)) + ⟪vk (ψ j), z - y (ψ j)⟫_ℝ ≤ h z := fun j ↦ by
      have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) h).1 (hvk (ψ j)) z
      rw [innerₗ_apply_apply, real_inner_comm] at hsub
      exact hsub
    have hlim := le_of_tendsto_of_tendsto
      ((hh_cont.tendsto xbar |>.comp hy_sub).add
        (hvk_lim.inner (tendsto_const_nhds.sub hy_sub)))
      tendsto_const_nhds (Eventually.of_forall hle)
    rw [innerₗ_apply_apply, real_inner_comm]
    exact hlim
  have hwbar_nc : vbar - ubar ∈ normalCone (⋂ i ∈ s, Ω i) xbar := by
    refine ⟨hxbar_mem, fun z hz ↦ ?_⟩
    have hle : ∀ j, ⟪w (ψ j), z - y (ψ j)⟫_ℝ ≤ 0 := fun j ↦ by
      rw [sum_inner]
      refine Finset.sum_nonpos fun i hi ↦ ?_
      rw [real_inner_smul_left]
      refine mul_nonpos_of_nonneg_of_nonpos (by linarith [hμ_ge (ψ j)]) ?_
      have hvi := inner_sub_metricProj_le_zero (hΩ i hi).1 (hΩ i hi).2.1 (hΩ i hi).2.2
        (y (ψ j)) (Set.mem_iInter₂.1 hz i hi)
      rw [show z - y (ψ j) = (z - metricProj (Ω i) (y (ψ j))) -
          (y (ψ j) - metricProj (Ω i) (y (ψ j))) by abel,
        inner_sub_right, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖y (ψ j) - metricProj (Ω i) (y (ψ j))‖]
    exact le_of_tendsto (hw_lim.inner (tendsto_const_nhds.sub hy_sub)) (Eventually.of_forall hle)
  have hS_conv : Convex ℝ (⋂ i ∈ s, Ω i) := convex_iInter fun i ↦ convex_iInter fun hi ↦
    (hΩ i hi).2.2
  have hcrit_ind : IsDCCritical (fun z ↦ (g z : EReal) + erealIndicator (⋂ i ∈ s, Ω i) z)
      (fun z ↦ (h z : EReal)) xbar :=
    (isConstrainedDCCritical_iff hg hg_cont ⟨xbar, hxbar_mem⟩ hS_conv xbar).2
      ⟨ubar, hubar, vbar, hvbar, vbar - ubar, hwbar_nc, by abel⟩
  have hwbar_sum : vbar - ubar ∈ ∑ i ∈ s, normalCone (Ω i) xbar := by
    rwa [← normalCone_biInter_eq_sum s Ω (fun i hi ↦ (hΩ i hi).2.2) hri xbar]
  exact ⟨hxbar_mem, hcrit_ind,
    ⟨ubar, hubar, vbar, hvbar, vbar - ubar, hwbar_nc, by abel⟩,
    ⟨ubar, hubar, vbar, hvbar, vbar - ubar, hwbar_sum, by abel⟩⟩

end PenalizedDCCriticality

/-! ### 5. Non-Degenerate Intersecting-Disks Witness on $\mathbb{R}^2$ -/

section Witnesses

private lemma eucl2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply]

private lemma eucl2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma metricProj_closedBall_one_of_norm_ge_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c x : H) (hx : 1 ≤ ‖x - c‖) :
    metricProj (Metric.closedBall c 1) x = c + (‖x - c‖)⁻¹ • (x - c) := by
  have hxpos : 0 < ‖x - c‖ := lt_of_lt_of_le zero_lt_one hx
  set p : H := c + (‖x - c‖)⁻¹ • (x - c)
  symm
  rw [eq_metricProj_iff (Metric.nonempty_closedBall.2 zero_le_one) Metric.isClosed_closedBall
    (convex_closedBall c 1)]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, show p - c = (‖x - c‖)⁻¹ • (x - c) by simp [p],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']
  · rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hxp : x - p = (1 - (‖x - c‖)⁻¹) • (x - c) := by
      dsimp only [p]; rw [sub_smul, one_smul]; abel
    have hyp : y - p = (y - c) - (‖x - c‖)⁻¹ • (x - c) := by
      dsimp only [p]; abel
    rw [hxp, hyp, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hcoef : 0 ≤ 1 - (‖x - c‖)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hx)
    have hcs : ⟪x - c, y - c⟫_ℝ - (‖x - c‖)⁻¹ * ‖x - c‖ ^ 2 ≤ 0 := by
      have h1 := real_inner_le_norm (x - c) (y - c)
      have h2 : ‖x - c‖ * ‖y - c‖ ≤ ‖x - c‖ * 1 := mul_le_mul_of_nonneg_left hy hxpos.le
      have h3 : (‖x - c‖)⁻¹ * ‖x - c‖ ^ 2 = ‖x - c‖ := by field_simp [hxpos.ne']
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hcoef hcs

/-- Closed unit disk centered at `(0, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def witnessDisk₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1

/-- Closed unit disk centered at `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def witnessDisk₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (WithLp.toLp 2 ![(1 : ℝ), 0]) 1

/-- The intrinsic interiors of `witnessDisk₀` and `witnessDisk₁` intersect at `(1/2, 0)`. -/
private theorem witnessDisks_intrinsicInterior_inter_nonempty :
    (intrinsicInterior ℝ witnessDisk₀ ∩ intrinsicInterior ℝ witnessDisk₁).Nonempty := by
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hm₀ : m ∈ interior witnessDisk₀ :=
    interior_mono Metric.ball_subset_closedBall <| by
      rw [isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right]
      have hsq : ‖m‖ ^ 2 = (1 / 4 : ℝ) := by rw [eucl2_norm_sq]; simp [m]; norm_num
      nlinarith [norm_nonneg m]
  have hm₁ : m ∈ interior witnessDisk₁ :=
    interior_mono Metric.ball_subset_closedBall <| by
      rw [isOpen_ball.interior_eq, Metric.mem_ball, dist_eq_norm]
      have hsq : ‖m - WithLp.toLp 2 ![(1 : ℝ), 0]‖ ^ 2 = (1 / 4 : ℝ) := by
        rw [eucl2_norm_sq]; simp [m]; norm_num
      nlinarith [norm_nonneg (m - WithLp.toLp 2 ![(1 : ℝ), 0])]
  exact ⟨m, interior_subset_intrinsicInterior hm₀, interior_subset_intrinsicInterior hm₁⟩

/-- Verification of `sqDistConj`, its exact gradient, and `infDist` on `witnessDisk₀` at `(2, 0)`.
-/
private theorem witnessDisk₀_sqDistConj_grad :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
    HasGradientAt (sqDistConj witnessDisk₀) (2 • e₀) z₀ ∧
      Metric.infDist z₀ witnessDisk₀ = 1 ∧ sqDistConj witnessDisk₀ z₀ = 3 := by
  intro e₀ z₀
  have hne : witnessDisk₀.Nonempty := Metric.nonempty_closedBall.2 zero_le_one
  have hcl : IsClosed witnessDisk₀ := Metric.isClosed_closedBall
  have hconv : Convex ℝ witnessDisk₀ := convex_closedBall 0 1
  have hz₀_norm : ‖z₀‖ = 2 := by
    have hsq : ‖z₀‖ ^ 2 = 4 := by rw [eucl2_norm_sq]; simp [z₀]; norm_num
    nlinarith [norm_nonneg z₀]
  have hproj : metricProj witnessDisk₀ z₀ = e₀ := by
    rw [witnessDisk₀, metricProj_closedBall_one_of_norm_ge_one 0 z₀ (by rw [sub_zero]; linarith),
      zero_add, sub_zero, hz₀_norm]
    ext i; fin_cases i <;> simp [e₀, z₀]
  have hgrad : HasGradientAt (sqDistConj witnessDisk₀) (2 • e₀) z₀ := by
    simpa only [hproj] using hasGradientAt_sqDistConj_of_isClosed_convex hne hcl hconv z₀
  have hinf : Metric.infDist z₀ witnessDisk₀ = 1 := by
    refine le_antisymm ?_ ((Metric.le_infDist hne).2 fun y hy ↦ ?_)
    · have he0_mem : e₀ ∈ witnessDisk₀ := by
        rw [witnessDisk₀, Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖e₀‖ ^ 2 = 1 := by rw [eucl2_norm_sq]; simp [e₀]
        nlinarith [norm_nonneg e₀]
      calc Metric.infDist z₀ witnessDisk₀ ≤ dist z₀ e₀ := Metric.infDist_le_dist_of_mem he0_mem
        _ = 1 := by
          have hsq : ‖z₀ - e₀‖ ^ 2 = 1 := by rw [eucl2_norm_sq]; simp [z₀, e₀]; norm_num
          rw [dist_eq_norm]; nlinarith [norm_nonneg (z₀ - e₀)]
    · rw [witnessDisk₀, Metric.mem_closedBall, dist_zero_right] at hy
      rw [dist_eq_norm]
      have htri := norm_sub_norm_le z₀ y
      linarith
  have hconj : sqDistConj witnessDisk₀ z₀ = 3 := by
    rw [sqDistConj_eq_norm_sq_sub_infDist_sq hne z₀, hinf, hz₀_norm]
    norm_num
  exact ⟨hgrad, hinf, hconj⟩

/-- Normal-cone finite-intersection sum witness at the boundary corner
`x* = (1/2, √3/2) ∈ witnessDisk₀ ∩ witnessDisk₁`, showing `normalCone_biInter_eq_sum` realizes
`(0, √3)` as the sum of active normals `x*` and `x* - e₀`. -/
private theorem witnessDisks_normalCone_inter_corner :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let xstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), Real.sqrt 3 / 2]
    xstar ∈ witnessDisk₀ ∩ witnessDisk₁ ∧
      normalCone (witnessDisk₀ ∩ witnessDisk₁) xstar =
        normalCone witnessDisk₀ xstar + normalCone witnessDisk₁ xstar ∧
      xstar ∈ normalCone witnessDisk₀ xstar ∧
      xstar - e₀ ∈ normalCone witnessDisk₁ xstar ∧
      xstar + (xstar - e₀) ∈ normalCone (witnessDisk₀ ∩ witnessDisk₁) xstar := by
  intro e₀ xstar
  have hx_norm : ‖xstar‖ = 1 := by
    have hsq : ‖xstar‖ ^ 2 = 1 := by
      rw [eucl2_norm_sq]; simp only [xstar, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [norm_nonneg xstar]
  have hxe_norm : ‖xstar - e₀‖ = 1 := by
    have hsq : ‖xstar - e₀‖ ^ 2 = 1 := by
      rw [eucl2_norm_sq]; simp only [xstar, e₀, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [norm_nonneg (xstar - e₀)]
  have hx₀ : xstar ∈ witnessDisk₀ := by
    rw [witnessDisk₀, Metric.mem_closedBall, dist_zero_right, hx_norm]
  have hx₁ : xstar ∈ witnessDisk₁ := by
    rw [witnessDisk₁, Metric.mem_closedBall, dist_eq_norm, hxe_norm]
  have hn₀ : xstar ∈ normalCone witnessDisk₀ xstar := ⟨hx₀, fun y hy ↦ by
    rw [witnessDisk₀, Metric.mem_closedBall, dist_zero_right] at hy
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hx_norm]
    have hcs := real_inner_le_norm xstar y
    rw [hx_norm, one_mul] at hcs
    linarith⟩
  have hn₁ : xstar - e₀ ∈ normalCone witnessDisk₁ xstar := ⟨hx₁, fun y hy ↦ by
    rw [witnessDisk₁, Metric.mem_closedBall, dist_eq_norm] at hy
    rw [show y - xstar = (y - e₀) - (xstar - e₀) by abel, inner_sub_right,
      real_inner_self_eq_norm_sq, hxe_norm]
    have hcs := real_inner_le_norm (xstar - e₀) (y - e₀)
    rw [hxe_norm, one_mul] at hcs
    linarith⟩
  have hnc_eq := normalCone_inter_eq_add (convex_closedBall 0 1) (convex_closedBall e₀ 1)
    witnessDisks_intrinsicInterior_inter_nonempty xstar
  change normalCone (witnessDisk₀ ∩ witnessDisk₁) xstar =
      normalCone witnessDisk₀ xstar + normalCone witnessDisk₁ xstar at hnc_eq
  have hsum_mem : xstar + (xstar - e₀) ∈ normalCone (witnessDisk₀ ∩ witnessDisk₁) xstar := by
    rw [hnc_eq]; exact Set.add_mem_add hn₀ hn₁
  exact ⟨⟨hx₀, hx₁⟩, hnc_eq, hn₀, hn₁, hsum_mem⟩

/-- Explicit penalized DC critical-point convergence witness on `witnessDisk₀ ∩ witnessDisk₁`
converging to the non-smooth boundary corner `x* = (1/2, √3/2)`. -/
private theorem witnessDisks_penalizedCritical_tendsto :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ ‖z‖ ^ 2 - (1 / 2 : ℝ) * z 0 + (Real.sqrt 3 / 2) * z 1
    let Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ if i = 0 then witnessDisk₀ else witnessDisk₁
    let lam : ℕ → ℝ := fun n ↦ (n : ℝ) + 20
    let xstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), Real.sqrt 3 / 2]
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ n, IsPenalizedDCCritical g h Finset.univ Ω (lam n) (x n)) ∧
      Tendsto x atTop (𝓝 xstar) ∧
      xstar ∈ (⋂ i ∈ (Finset.univ : Finset (Fin 2)), Ω i) ∧
      IsDCCritical
        (fun z ↦ (g z : EReal) + erealIndicator (⋂ i ∈ (Finset.univ : Finset (Fin 2)), Ω i) z)
        (fun z ↦ (h z : EReal)) xstar := by
  intro g h Ω lam xstar
  let s0 : ℝ := Real.sqrt 3 / 2
  have hs0_sq : s0 ^ 2 = 3 / 4 := by
    dsimp only [s0]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0_pos : 0 < s0 := by dsimp only [s0]; positivity
  let F : ℕ → ℝ → ℝ := fun n t ↦
    2 * lam n * t * (1 - (Real.sqrt (1 / 4 + t ^ 2))⁻¹) - (t + s0)
  have hF_root : ∀ n : ℕ, ∃ t ∈ Set.Icc s0 (s0 + 10 / lam n), F n t = 0 := fun n ↦ by
    set δ := 10 / lam n
    have hlam_ge : 20 ≤ lam n := by dsimp only [lam]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 2 := by dsimp only [δ]; rw [div_le_iff₀ (by linarith)]; linarith
    have hcont : ContinuousOn (F n) (Set.Icc s0 (s0 + δ)) := by
      refine Continuous.continuousOn ?_
      refine ((continuous_const.mul continuous_id).mul (continuous_const.sub ?_)).sub
        (continuous_id.add continuous_const)
      refine (Continuous.sqrt (continuous_const.add (continuous_pow 2))).inv₀ fun t ↦ ?_
      dsimp only [Pi.add_apply]
      exact ne_of_gt (Real.sqrt_pos.2 (by nlinarith [sq_nonneg t]))
    have hF_lo : F n s0 ≤ 0 := by
      dsimp only [F]
      rw [show (1 / 4 : ℝ) + s0 ^ 2 = 1 by linarith, Real.sqrt_one, inv_one, sub_self, mul_zero,
        zero_sub]
      linarith
    have hF_hi : 0 ≤ F n (s0 + δ) := by
      set u : ℝ := 1 / 4 + (s0 + δ) ^ 2
      have hu_eq : u = 1 + 2 * s0 * δ + δ ^ 2 := by dsimp only [u]; linarith
      have hs0_lt : s0 < 1 := by
        dsimp only [s0]
        have hs3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
        linarith
      have hu_lt4 : u < 4 := by nlinarith
      have hu_gt1 : 1 < u := by nlinarith
      have hsq_u : Real.sqrt u < 2 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
      have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 (by positivity)
      have hdiff_sq : 1 - (Real.sqrt u)⁻¹ = (u - 1) / (Real.sqrt u * (Real.sqrt u + 1)) := by
        have h1 : (Real.sqrt u - 1) * (Real.sqrt u + 1) = u - 1 := by
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ u)]
        rw [inv_eq_one_div, one_sub_div hsq_pos.ne']
        field_simp
        linarith
      have hden_le : Real.sqrt u * (Real.sqrt u + 1) ≤ 6 := by nlinarith
      have hfrac_ge : (2 * s0 * δ) / 6 ≤ 1 - (Real.sqrt u)⁻¹ := by
        rw [hdiff_sq]
        have hnum : 2 * s0 * δ ≤ u - 1 := by rw [hu_eq]; nlinarith
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        calc 2 * s0 * δ * (Real.sqrt u * (Real.sqrt u + 1))
            ≤ 2 * s0 * δ * 6 := by gcongr
          _ ≤ (u - 1) * 6 := by gcongr
      have hlam_δ : lam n * δ = 10 := by dsimp only [δ]; field_simp
      have hmain : 5 ≤ 2 * lam n * (s0 + δ) * (1 - (Real.sqrt u)⁻¹) := by
        have h1 : 2 * lam n * (s0 + δ) * ((2 * s0 * δ) / 6) ≤
            2 * lam n * (s0 + δ) * (1 - (Real.sqrt u)⁻¹) :=
          mul_le_mul_of_nonneg_left hfrac_ge (by positivity)
        have h2 : 2 * lam n * (s0 + δ) * ((2 * s0 * δ) / 6) =
            (2 / 3) * (lam n * δ) * (s0 ^ 2 + s0 * δ) := by ring
        rw [h2, hlam_δ, hs0_sq] at h1
        nlinarith
      dsimp only [F]
      change 0 ≤ 2 * lam n * (s0 + δ) * (1 - (Real.sqrt u)⁻¹) - ((s0 + δ) + s0)
      linarith
    exact intermediate_value_Icc (by linarith) hcont ⟨hF_lo, hF_hi⟩
  choose t ht_mem ht_root using hF_root
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![(1 / 2 : ℝ), t n]
  have hx_norm_ge : ∀ n, 1 ≤ ‖x n‖ ∧ ‖x n - WithLp.toLp 2 ![(1 : ℝ), 0]‖ = ‖x n‖ ∧
      ‖x n‖ = Real.sqrt (1 / 4 + t n ^ 2) := fun n ↦ by
    have hsq1 : ‖x n‖ ^ 2 = 1 / 4 + t n ^ 2 := by
      rw [eucl2_norm_sq]; simp [x]; ring
    have hsq2 : ‖x n - WithLp.toLp 2 ![(1 : ℝ), 0]‖ ^ 2 = 1 / 4 + t n ^ 2 := by
      rw [eucl2_norm_sq]; simp [x]; ring
    have hge1 : 1 ≤ 1 / 4 + t n ^ 2 := by nlinarith [(ht_mem n).1]
    have hn1 : 1 ≤ ‖x n‖ := by nlinarith [norm_nonneg (x n)]
    have hn2 : ‖x n - WithLp.toLp 2 ![(1 : ℝ), 0]‖ = ‖x n‖ := by
      nlinarith [norm_nonneg (x n), norm_nonneg (x n - WithLp.toLp 2 ![(1 : ℝ), 0])]
    have hn3 : ‖x n‖ = Real.sqrt (1 / 4 + t n ^ 2) := by
      rw [← hsq1, Real.sqrt_sq (norm_nonneg _)]
    exact ⟨hn1, hn2, hn3⟩
  have hg_conv : ConvexOn ℝ Set.univ g :=
    (convexOn_norm_sq_univ _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let cvec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2]
  have hh_eq : h = fun z ↦ ‖z‖ ^ 2 + ⟪cvec, z⟫_ℝ := funext fun z ↦ by
    dsimp only [h]; rw [eucl2_inner]; simp [cvec]; ring
  have hh_conv : ConvexOn ℝ Set.univ h := by
    rw [hh_eq]
    exact (convexOn_norm_sq_univ _).add ((innerSL ℝ cvec).toLinearMap.convexOn convex_univ)
  have hΩ_props : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      (Ω i).Nonempty ∧ IsClosed (Ω i) ∧ Convex ℝ (Ω i) := fun i _ ↦ by
    fin_cases i
    · exact ⟨Metric.nonempty_closedBall.2 zero_le_one, Metric.isClosed_closedBall,
        convex_closedBall _ 1⟩
    · exact ⟨Metric.nonempty_closedBall.2 zero_le_one, Metric.isClosed_closedBall,
        convex_closedBall _ 1⟩
  have hcrit : ∀ n, IsPenalizedDCCritical g h Finset.univ Ω (lam n) (x n) := fun n ↦ by
    have hlam_nn : 0 ≤ lam n := by dsimp only [lam]; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [isPenalizedDCCritical_iff hg_conv hh_conv hΩ_props hlam_nn (x n)]
    have hg_grad : HasGradientAt (fun z ↦ (g z : EReal).toReal) (x n) (x n) := by
      simp only [EReal.toReal_coe]
      rw [hasGradientAt_iff_hasFDerivAt]
      have hg1 := (hasGradientAt_norm_sq_univ (x n)).hasFDerivAt.const_mul (1 / 2 : ℝ)
      convert hg1 using 1
      ext v; simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        two_smul, inner_add_left]; ring
    have hh_grad : HasGradientAt (fun z ↦ (h z : EReal).toReal) (2 • x n + cvec) (x n) := by
      simp only [EReal.toReal_coe]
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      have hfd1 := (hasGradientAt_norm_sq_univ (x n)).hasFDerivAt
      have hfd2 : HasFDerivAt (fun z ↦ ⟪cvec, z⟫_ℝ)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) cvec) (x n) :=
        (innerSL ℝ cvec).hasFDerivAt
      rw [hh_eq]
      exact hfd1.add hfd2
    have hu_mem : x n ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (g z : EReal)) (x n) := by
      rw [subdifferential_innerₗ_eq_singleton_of_hasGradientAt
        (convex_epigraph_coe_real hg_conv) (fun _ ↦ EReal.coe_ne_bot _) isOpen_univ
        (mem_univ _) (fun _ _ ↦ EReal.coe_ne_top _) hg_grad]
      exact mem_singleton _
    have hv_mem : 2 • x n + cvec ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (h z : EReal)) (x n) := by
      rw [subdifferential_innerₗ_eq_singleton_of_hasGradientAt
        (convex_epigraph_coe_real hh_conv) (fun _ ↦ EReal.coe_ne_bot _) isOpen_univ
        (mem_univ _) (fun _ _ ↦ EReal.coe_ne_top _) hh_grad]
      exact mem_singleton _
    refine ⟨x n, hu_mem, 2 • x n + cvec, hv_mem, ?_⟩
    obtain ⟨hn1, hn2, hn3⟩ := hx_norm_ge n
    have hp0 : metricProj witnessDisk₀ (x n) = (‖x n‖)⁻¹ • x n := by
      rw [witnessDisk₀, metricProj_closedBall_one_of_norm_ge_one 0 (x n) (by simpa using hn1),
        zero_add, sub_zero]
    have hp1 : metricProj witnessDisk₁ (x n) =
        WithLp.toLp 2 ![(1 : ℝ), 0] + (‖x n‖)⁻¹ • (x n - WithLp.toLp 2 ![(1 : ℝ), 0]) := by
      rw [witnessDisk₁, metricProj_closedBall_one_of_norm_ge_one _ (x n) (by rw [hn2]; exact hn1),
        hn2]
    rw [Fin.sum_univ_two]
    simp only [Ω, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, hp0, hp1]
    have hrn : 1 - (‖x n‖)⁻¹ = 1 - (Real.sqrt (1 / 4 + t n ^ 2))⁻¹ := by rw [hn3]
    have hsum_res :
        lam n • (x n - (‖x n‖)⁻¹ • x n) +
          lam n • (x n - (WithLp.toLp 2 ![(1 : ℝ), 0] +
            (‖x n‖)⁻¹ • (x n - WithLp.toLp 2 ![(1 : ℝ), 0]))) =
          (lam n * (1 - (Real.sqrt (1 / 4 + t n ^ 2))⁻¹)) •
            (2 • x n - WithLp.toLp 2 ![(1 : ℝ), 0]) := by
      rw [← smul_add, mul_smul, ← hrn]
      congr 1
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, two_smul]
      ring
    rw [hsum_res]
    ext i
    fin_cases i
    · simp [x, cvec, two_smul]
      norm_num
    · have hrt := ht_root n
      dsimp only [F, s0] at hrt
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
        two_smul, x, cvec, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at *
      linarith
  have ht_lim : Tendsto t atTop (𝓝 s0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 10 / lam n) atTop (𝓝 0) := by
      have hlam_top : Tendsto lam atTop atTop :=
        tendsto_atTop_add_const_right atTop 20 tendsto_natCast_atTop_atTop
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlam_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add h0)
      (Eventually.of_forall fun n ↦ (ht_mem n).1) (Eventually.of_forall fun n ↦ (ht_mem n).2)
  have hx_lim : Tendsto x atTop (𝓝 xstar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heq_norm : (fun n ↦ ‖x n - xstar‖) = fun n ↦ |t n - s0| := funext fun n ↦ by
      have hsq : ‖x n - xstar‖ ^ 2 = (t n - s0) ^ 2 := by
        rw [eucl2_norm_sq]; simp [x, xstar, s0]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
    rw [heq_norm]
    have habs : Tendsto (fun n ↦ |t n - s0|) atTop (𝓝 |s0 - s0|) :=
      (ht_lim.sub tendsto_const_nhds).abs
    simpa only [sub_self, abs_zero] using habs
  have hlam_top : Tendsto lam atTop atTop :=
    tendsto_atTop_add_const_right atTop 20 tendsto_natCast_atTop_atTop
  have hri : (⋂ i ∈ (Finset.univ : Finset (Fin 2)), intrinsicInterior ℝ (Ω i)).Nonempty := by
    obtain ⟨m, hm₀, hm₁⟩ := witnessDisks_intrinsicInterior_inter_nonempty
    refine ⟨m, Set.mem_iInter₂.2 fun i _ ↦ ?_⟩
    fin_cases i
    · exact hm₀
    · exact hm₁
  obtain ⟨hxstar_mem, hcrit_xstar, _⟩ := isConstrainedDCCritical_of_tendsto_penalizedCritical
    hg_conv hh_conv hΩ_props hri hlam_top hcrit strictMono_id hx_lim
  exact ⟨x, hcrit, hx_lim, hxstar_mem, hcrit_xstar⟩

end Witnesses

end PaperLib.Optimization
