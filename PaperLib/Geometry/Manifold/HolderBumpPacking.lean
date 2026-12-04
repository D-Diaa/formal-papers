module

public import PaperLib.Analysis.Holder.EuclideanClass
public import PaperLib.Geometry.Manifold.RegularEmbedded
public import PaperLib.Geometry.Manifold.ReachChartVolume
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Geometric Hölder Bump Packings on Regular Embedded Submanifolds

This module constructs uniform packings of pairwise disjointly supported smooth bump functions
on compact regular embedded submanifolds $M \subseteq E$ of a finite-dimensional real inner product
space $E$, with uniform manifold $C^\alpha$-Hölder control over all binary sign patterns and
two-sided $L^2(\mathcal{H}^d|_M)$ energy bounds (all proved under standard Lean axioms).

## Main declarations

* `Manifold.exists_holder_bump_packing`: for every dimension cap $d_{\max} \ge 1$, Hölder range
  $0 < \alpha_{\min} \le \alpha_{\max}$, regularity cap $\beta_{\max} \ge 2$, and curvature scale
  $L_M \ge 1$, there exist uniform positive constants $(a_{\mathrm{geo}}, c_{\mathrm{pack}},
  C_{\mathrm{pack}}, c_{L^2}, C_{L^2})$ such that every compact $(d, \beta, L_M, \tau)$-regular
  embedded submanifold $M \subseteq E$ with $\lceil \alpha \rceil + 1 \le \beta$ and every scale
  $h \in (0, a_{\mathrm{geo}} \min(\tau, 1)]$ admits a packing of $m \ge c_{\mathrm{pack}}
  \mathcal{H}^d(M) h^{-d}$ pairwise disjointly supported measurable bumps
  $\varphi_1, \dots, \varphi_m : E \to [0, 1]$ with $\mathrm{supp}(\varphi_j) \subseteq
  B(x_j, h)$, uniform manifold $C^\alpha$-Hölder ball membership of
  $\sum_j \theta_j h^\alpha \varphi_j$ for all $\theta \in \{0, 1\}^m$, and two-sided $L^2$
  energy $c_{L^2} h^d \le \int_M \varphi_j^2 \, d\mathcal{H}^d \le C_{L^2} h^d$.
* `Manifold.exists_holder_bump_packing_unitCircle`: positive witness instantiating
  `Manifold.exists_holder_bump_packing` on the unit circle $S^1 \subseteq \mathbb{R}^2$.
* `Manifold.not_isHolderOnManifold_unitCircle_oscillating`: negative witness showing that on the
  unit circle $S^1 \subseteq \mathbb{R}^2$, bounded smooth functions of amplitude $1$ without the
  $h^\alpha$ scaling fail to lie in any prescribed manifold $C^1$-Hölder ball.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

namespace Manifold

/-! ### 1. Smooth Radial Bump on Arbitrary Real Inner Product Spaces -/

section RadialBump

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def radialUnitBump (v : V) : ℝ :=
  _root_.expNegInvGlue (1 / 16 - ‖v‖ ^ 2)

omit [InnerProductSpace ℝ V] in
private lemma radialUnitBump_nonneg (v : V) : 0 ≤ radialUnitBump v :=
  expNegInvGlue.nonneg _

omit [InnerProductSpace ℝ V] in
private lemma radialUnitBump_le_one (v : V) : radialUnitBump v ≤ 1 := by
  unfold radialUnitBump _root_.expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · have hpos : 0 < 1 / 16 - ‖v‖ ^ 2 := lt_of_not_ge h
    exact Real.exp_le_one_iff.mpr (by linarith [inv_nonneg.mpr hpos.le])

omit [InnerProductSpace ℝ V] in
private lemma radialUnitBump_eq_zero_iff (v : V) :
    radialUnitBump v = 0 ↔ (1 / 4 : ℝ) ≤ ‖v‖ := by
  unfold radialUnitBump
  rw [expNegInvGlue.zero_iff_nonpos]
  constructor <;> (intro h; nlinarith [norm_nonneg v])

omit [InnerProductSpace ℝ V] in
private lemma radialUnitBump_ge_of_norm_lt {v : V} (hv : ‖v‖ < 1 / 8) :
    Real.exp (-64 / 3) ≤ radialUnitBump v := by
  have harg : (3 / 64 : ℝ) < 1 / 16 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  unfold radialUnitBump _root_.expNegInvGlue
  split_ifs with h
  · exfalso; linarith
  · refine Real.exp_le_exp.mpr ?_
    have hinv : (1 / 16 - ‖v‖ ^ 2)⁻¹ ≤ (3 / 64 : ℝ)⁻¹ := inv_anti₀ (by norm_num) harg.le
    linarith [show (3 / 64 : ℝ)⁻¹ = 64 / 3 by norm_num]

private lemma contDiff_radialUnitBump :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (radialUnitBump (V := V)) :=
  (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private lemma norm_iteratedFDeriv_sub_norm_sq_le {v : V} (hv : ‖v‖ ≤ 1 / 2) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun w : V ↦ (1 / 16 : ℝ) - ‖w‖ ^ 2) v‖ ≤ (2 : ℝ) ^ i := by
  let q : V → ℝ := fun w ↦ (1 / 16 : ℝ) - ‖w‖ ^ 2
  let L₂ : V →L[ℝ] (V →L[ℝ] ℝ) := (-2 : ℝ) • innerSL ℝ
  have hfq : fderiv ℝ q = fun w : V ↦ L₂ w := by
    funext w
    have h2 : HasFDerivAt q (0 - (2 : ℕ) • innerSL ℝ w) w :=
      (hasFDerivAt_const (1 / 16 : ℝ) w).sub (hasFDerivAt_id w).norm_sq
    rw [h2.fderiv]
    ext u
    change (0 - ((2 : ℕ) • innerSL ℝ w)) u = ((-2 : ℝ) • innerSL ℝ) w u
    simp only [sub_apply, zero_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    change 0 - 2 * ⟪w, u⟫ = -2 * ⟪w, u⟫
    ring
  have hL₂_norm : ‖L₂‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    simp only [L₂, smul_apply, norm_smul, Real.norm_eq_abs]
    have h2 : |(-2 : ℝ)| = 2 := by norm_num
    rw [h2]
    calc 2 * |⟪w, u⟫| ≤ 2 * (‖w‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w u) (by norm_num)
      _ = 2 * ‖w‖ * ‖u‖ := by ring
  cases i with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      change ‖iteratedFDeriv ℝ 1 q v‖ ≤ (2 : ℝ) ^ 1
      rw [norm_iteratedFDeriv_one, hfq]
      calc ‖L₂ v‖ ≤ ‖L₂‖ * ‖v‖ := L₂.le_opNorm v
        _ ≤ 2 * (1 / 2) := mul_le_mul hL₂_norm hv (norm_nonneg v) (by norm_num)
        _ ≤ (2 : ℝ) ^ 1 := by norm_num
    | succ m =>
      cases m with
      | zero =>
        change ‖iteratedFDeriv ℝ 2 q v‖ ≤ (2 : ℝ) ^ 2
        rw [← norm_iteratedFDeriv_fderiv, hfq, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
        exact hL₂_norm.trans (by norm_num)
      | succ p =>
        change ‖iteratedFDeriv ℝ (p + 3) q v‖ ≤ (2 : ℝ) ^ (p + 3)
        rw [← norm_iteratedFDeriv_fderiv, hfq, ← norm_iteratedFDeriv_fderiv]
        have hconst : fderiv ℝ (fun w : V ↦ L₂ w) = fun _ : V ↦ L₂ := funext fun _ ↦ L₂.fderiv
        rw [hconst, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero p), Pi.zero_apply, norm_zero]
        positivity

private lemma exists_expNegInvGlue_deriv_bound (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ N, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖iteratedFDeriv ℝ i _root_.expNegInvGlue t‖ ≤ M := by
  have hsingle : ∀ i : ℕ, ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖iteratedFDeriv ℝ i _root_.expNegInvGlue t‖ ≤ M_i := fun i ↦ by
    have hcont : Continuous (fun t : ℝ ↦ ‖iteratedFDeriv ℝ i _root_.expNegInvGlue t‖) :=
      ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (m := i)
        (by exact_mod_cast le_top)).norm
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (show (-1 : ℝ) ≤ 1 by norm_num)) hcont.continuousOn
    exact ⟨‖iteratedFDeriv ℝ i _root_.expNegInvGlue t₀‖, norm_nonneg _, fun t ht ↦ ht₀ ht⟩
  choose M_fn hM_nn hM_le using hsingle
  refine ⟨(Finset.range (N + 1)).sup' Finset.nonempty_range_add_one M_fn,
    (hM_nn 0).trans (Finset.le_sup' M_fn (Finset.mem_range.mpr (Nat.zero_lt_succ N))),
    fun i hi t ht ↦ (hM_le i t ht).trans
      (Finset.le_sup' M_fn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))⟩

private lemma exists_radialUnitBump_deriv_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i : ℕ),
        i ≤ N → ∀ v : W, ‖iteratedFDeriv ℝ i (radialUnitBump (V := W)) v‖ ≤ C := by
  obtain ⟨M, hM_nn, hM_le⟩ := exists_expNegInvGlue_deriv_bound N
  refine ⟨(Nat.factorial N : ℝ) * M * (2 : ℝ) ^ N, by positivity, fun {W} _ _ i hi v ↦ ?_⟩
  by_cases hv : ‖v‖ ≤ 1 / 2
  · have hq_mem : (1 / 16 : ℝ) - ‖v‖ ^ 2 ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [norm_nonneg v]
    have hcomp := norm_iteratedFDeriv_comp_le
      (g := _root_.expNegInvGlue) (f := fun w : W ↦ (1 / 16 : ℝ) - ‖w‖ ^ 2)
      (n := i) (N := ((⊤ : ℕ∞) : ℕ∞ω))
      (expNegInvGlue.contDiff (n := (⊤ : ℕ∞)))
      (contDiff_const.sub (contDiff_norm_sq ℝ))
      (by exact_mod_cast le_top) v (C := M) (D := 2)
      (fun j hj ↦ hM_le j (hj.trans hi) _ hq_mem)
      (fun j hj1 _ ↦ norm_iteratedFDeriv_sub_norm_sq_le hv hj1)
    have hfac : (Nat.factorial i : ℝ) ≤ (Nat.factorial N : ℝ) := by
      exact_mod_cast Nat.factorial_le hi
    have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hi
    exact hcomp.trans (by gcongr)
  · push Not at hv
    have hev : radialUnitBump (V := W) =ᶠ[𝓝 v] (fun _ : W ↦ (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with w hw
      exact (radialUnitBump_eq_zero_iff w).mpr (by linarith)
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev i).eq_of_nhds]
    by_cases hi0 : i = 0
    · subst hi0; simp only [norm_iteratedFDeriv_zero, norm_zero]; positivity
    · rw [iteratedFDeriv_const_of_ne hi0, Pi.zero_apply, norm_zero]; positivity

end RadialBump

/-! ### 2. Chart-Localized Manifold Bumps and $L^2$ Energy Bounds -/

section ManifoldBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def manifoldBump (M : Set E) (x₀ : E) (h : ℝ) (y : E) : ℝ :=
  if dist y x₀ < h then radialUnitBump (h⁻¹ • tangentOrthProj M x₀ (y - x₀)) else 0

private lemma manifoldBump_nonneg (M : Set E) (x₀ : E) (h : ℝ) (y : E) :
    0 ≤ manifoldBump M x₀ h y := by
  unfold manifoldBump; split_ifs; exacts [radialUnitBump_nonneg _, le_rfl]

private lemma manifoldBump_le_one (M : Set E) (x₀ : E) (h : ℝ) (y : E) :
    manifoldBump M x₀ h y ≤ 1 := by
  unfold manifoldBump; split_ifs; exacts [radialUnitBump_le_one _, zero_le_one]

private lemma support_manifoldBump_subset (M : Set E) (x₀ : E) (h : ℝ) :
    Function.support (manifoldBump M x₀ h) ⊆ Metric.ball x₀ h := by
  intro y hy
  rw [Function.mem_support] at hy; rw [Metric.mem_ball]
  by_contra hge; exact hy (by simp [manifoldBump, hge])

private lemma measurable_manifoldBump [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (x₀ : E) (h : ℝ) : Measurable (manifoldBump M x₀ h) := by
  have hcont : Continuous (fun y : E ↦
      radialUnitBump (h⁻¹ • tangentOrthProj M x₀ (y - x₀))) :=
    contDiff_radialUnitBump.continuous.comp
      (continuous_const.smul ((tangentOrthProj M x₀).continuous.comp
        (continuous_id.sub continuous_const)))
  exact Measurable.ite
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet
    hcont.measurable measurable_const

private lemma manifoldBump_ge_of_dist_lt {M : Set E} {x₀ y : E} {h : ℝ} (hh : 0 < h)
    (hy : dist y x₀ < h / 8) : Real.exp (-64 / 3) ≤ manifoldBump M x₀ h y := by
  unfold manifoldBump
  split_ifs with hyh
  · refine radialUnitBump_ge_of_norm_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    calc h⁻¹ * ‖tangentOrthProj M x₀ (y - x₀)‖
      _ ≤ h⁻¹ * ‖y - x₀‖ :=
        mul_le_mul_of_nonneg_left (norm_tangentOrthProj_apply_le M x₀ (y - x₀)) (by positivity)
      _ = h⁻¹ * dist y x₀ := by rw [dist_eq_norm]
      _ < h⁻¹ * (h / 8) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hh)
      _ = 1 / 8 := by field_simp [hh.ne']
  · exfalso; linarith

private lemma manifoldBump_eq_zero_of_half_lt_dist {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) (hL : 0 < L) (hτ : 0 < τ)
    {x₀ y : E} (hx₀ : x₀ ∈ M) (hy : y ∈ M) {h : ℝ} (hh : 0 < h)
    (hh_le : h ≤ (1 / 4 : ℝ) * min τ (regularChartRadius L))
    (hdist : (1 / 2 : ℝ) * h < dist y x₀) : manifoldBump M x₀ h y = 0 := by
  unfold manifoldBump
  split_ifs with hlt
  · rw [radialUnitBump_eq_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    obtain ⟨c⟩ := hM.exists_chart hx₀
    have hlt' : dist y x₀ < (1 / 4 : ℝ) * min τ (regularChartRadius L) := hlt.trans_le hh_le
    let u : ambientTangentSubspace M x₀ :=
      ⟨tangentOrthProj M x₀ (y - x₀), tangentOrthProj_apply_mem_tangent M x₀ (y - x₀)⟩
    have hcy : c.chartMap u = y :=
      eq_chartMap_tangentOrthProj_of_mem_inter_ball hM hβ hL hτ hx₀ hy hlt' c
    have huB : u ∈ Metric.ball (0 : ambientTangentSubspace M x₀) (regularChartRadius L) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hmin : (1 / 4 : ℝ) * min τ (regularChartRadius L) ≤ regularChartRadius L := by
        linarith [min_le_right τ (regularChartRadius L), regularChartRadius_pos hL]
      calc ‖u‖ ≤ ‖y - x₀‖ := norm_tangentOrthProj_apply_le M x₀ (y - x₀)
        _ = dist y x₀ := (dist_eq_norm y x₀).symm
        _ < regularChartRadius L := hlt'.trans_le hmin
    have hupper : dist y x₀ ≤ (5 / 4 : ℝ) * ‖u‖ := by
      rw [dist_eq_norm, ← hcy]; exact c.norm_chartMap_sub_le hβ hL huB
    have hu_ge : (1 / 4 : ℝ) * h ≤ ‖tangentOrthProj M x₀ (y - x₀)‖ := by
      change (1 / 4 : ℝ) * h ≤ ‖u‖; linarith
    have hmul := mul_le_mul_of_nonneg_left hu_ge (inv_nonneg.mpr hh.le)
    have hcancel : h⁻¹ * ((1 / 4 : ℝ) * h) = 1 / 4 := by field_simp [hh.ne']
    linarith
  · rfl

private lemma manifoldBump_sq_integral_bounds [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hd : 1 ≤ d) (hβ : 2 ≤ β)
    (hL : 0 < L) (hτ : 0 < τ) {x₀ : E} (hx₀ : x₀ ∈ M) {h : ℝ} (hh : 0 < h)
    (hh_le : h ≤ (1 / 4 : ℝ) * min τ (regularChartRadius L)) :
    (Real.exp (-64 / 3)) ^ 2 * (1 / 16 : ℝ) ^ d * unitBallEuclideanVolume d * h ^ d ≤
        ∫ y in M, (manifoldBump M x₀ h y) ^ 2 ∂(Measure.euclideanHausdorffMeasure d) ∧
      ∫ y in M, (manifoldBump M x₀ h y) ^ 2 ∂(Measure.euclideanHausdorffMeasure d) ≤
        (17 / 16 : ℝ) ^ ((d : ℝ) / 2) * unitBallEuclideanVolume d * h ^ d := by
  let μ : Measure E := Measure.euclideanHausdorffMeasure d
  let ν : Measure E := μ.restrict M
  have hh8_pos : 0 < h / 8 := by linarith
  have hh8_le : h / 8 ≤ (1 / 4 : ℝ) * min τ (regularChartRadius L) := by linarith
  have hfin_h : ν (Metric.ball x₀ h) < ⊤ := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm]
    exact euclideanHausdorffMeasure_inter_ball_lt_top hM hd hβ hL hτ le_rfl hx₀ hh hh_le
  have hfin_h8 : ν (Metric.ball x₀ (h / 8)) < ⊤ := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm]
    exact euclideanHausdorffMeasure_inter_ball_lt_top hM hd hβ hL hτ le_rfl hx₀ hh8_pos hh8_le
  have hint_top : Integrable ((Metric.ball x₀ h).indicator (fun _ : E ↦ (1 : ℝ))) ν :=
    (integrableOn_const hfin_h.ne).integrable_indicator Metric.isOpen_ball.measurableSet
  have hint_bot : Integrable
      ((Metric.ball x₀ (h / 8)).indicator (fun _ : E ↦ (Real.exp (-64 / 3)) ^ 2)) ν :=
    (integrableOn_const hfin_h8.ne).integrable_indicator Metric.isOpen_ball.measurableSet
  have hle_top : ∀ y : E,
      (manifoldBump M x₀ h y) ^ 2 ≤ (Metric.ball x₀ h).indicator (fun _ : E ↦ (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ Metric.ball x₀ h
    · rw [Set.indicator_of_mem hy]
      nlinarith [manifoldBump_nonneg M x₀ h y, manifoldBump_le_one M x₀ h y]
    · rw [Set.indicator_of_notMem hy]
      have h0 : manifoldBump M x₀ h y = 0 :=
        by_contra fun hne ↦ hy (support_manifoldBump_subset M x₀ h hne)
      rw [h0]; norm_num
  have hbot_le : ∀ y : E,
      (Metric.ball x₀ (h / 8)).indicator (fun _ : E ↦ (Real.exp (-64 / 3)) ^ 2) y ≤
        (manifoldBump M x₀ h y) ^ 2 := by
    intro y
    by_cases hy : y ∈ Metric.ball x₀ (h / 8)
    · rw [Set.indicator_of_mem hy]
      nlinarith [manifoldBump_ge_of_dist_lt (M := M) hh (Metric.mem_ball.mp hy),
        Real.exp_pos (-64 / 3)]
    · rw [Set.indicator_of_notMem hy]; exact sq_nonneg _
  have hint_sq : Integrable (fun y : E ↦ (manifoldBump M x₀ h y) ^ 2) ν :=
    hint_top.mono' ((measurable_manifoldBump M x₀ h).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle_top y)
  constructor
  · have hmono := integral_mono hint_bot hint_sq hbot_le
    rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, Measure.real,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm] at hmono
    have hvol := le_euclideanHausdorffMeasure_inter_ball hM hd hβ hL hτ le_rfl hx₀ hh8_pos hh8_le
    have hpow : (1 / 2 : ℝ) ^ d * unitBallEuclideanVolume d * (h / 8) ^ d =
        (1 / 16 : ℝ) ^ d * unitBallEuclideanVolume d * h ^ d := by
      have hdiv : (h / 8) ^ d = (1 / 8 : ℝ) ^ d * h ^ d := by
        rw [div_eq_mul_inv, mul_pow, one_div]; ring
      rw [hdiv]
      calc (1 / 2 : ℝ) ^ d * unitBallEuclideanVolume d * ((1 / 8 : ℝ) ^ d * h ^ d)
        _ = ((1 / 2 : ℝ) * (1 / 8 : ℝ)) ^ d * unitBallEuclideanVolume d * h ^ d := by
          rw [mul_pow]; ring
        _ = (1 / 16 : ℝ) ^ d * unitBallEuclideanVolume d * h ^ d := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hvol (sq_nonneg (Real.exp (-64 / 3)))
    rw [hpow] at hmul
    linarith
  · have hmono := integral_mono hint_sq hint_top hle_top
    rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm]
      at hmono
    exact hmono.trans
      (euclideanHausdorffMeasure_inter_ball_le hM hd hβ hL hτ le_rfl hx₀ hh hh_le)

end ManifoldBump

/-! ### 3. Chart Pullback Derivatives and Manifold Hölder Bounds -/

section ChartPullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma holderOrder_succ_eq_ceil {α : ℝ} (hα : 0 < α) :
    Real.holderOrder α + 1 = Nat.ceil α := by
  have h1 : Nat.ceil α ≤ Real.holderOrder α + 1 :=
    Nat.ceil_le.mpr (by exact_mod_cast Real.le_holderOrder_add_one hα)
  have h2 : Real.holderOrder α < Nat.ceil α := by
    exact_mod_cast (Real.holderOrder_lt hα).trans_le (Nat.le_ceil α)
  omega

private lemma holderOrder_succ_le_of_ceil_add_one {α β : ℝ} (hα : 0 < α)
    (hαβ : (Nat.ceil α : ℝ) + 1 ≤ β) :
    Real.holderOrder α + 1 ≤ Real.holderOrder β := by
  have hβ_ord : Real.holderOrder ((Nat.ceil α + 1 : ℕ) : ℝ) = Nat.ceil α := by
    rw [Real.holderOrder_natCast]; omega
  rw [holderOrder_succ_eq_ceil hα, ← hβ_ord]
  exact Real.holderOrder_mono (by simpa [Nat.cast_add, Nat.cast_one] using hαβ)

omit [FiniteDimensional ℝ E] in
private lemma contDiffOn_chartMap {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) {k : ℕ} (hk : k ≤ Real.holderOrder β) :
    ContDiffOn ℝ k c.chartMap (Metric.ball 0 (regularChartRadius L)) := by
  have hfun : c.chartMap = fun v : ambientTangentSubspace M x ↦
      x + (ambientTangentSubspace M x).subtypeL v +
        (ambientTangentSubspace M x)ᗮ.subtypeL (c.normalMap v) := by
    ext v; exact c.chartMap_apply v
  rw [hfun]
  exact ((contDiff_const.add (ambientTangentSubspace M x).subtypeL.contDiff).contDiffOn.of_le
      le_top).add
    (((ambientTangentSubspace M x)ᗮ.subtypeL.contDiff.of_le le_top).comp_contDiffOn
      (c.contDiffOn.of_le (by exact_mod_cast hk)))

omit [FiniteDimensional ℝ E] in
private lemma norm_iteratedFDerivWithin_chartMap_le {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (hβ : 2 ≤ β) (hL : 1 ≤ L)
    {i : ℕ} (hi1 : 1 ≤ i) (hi_le : i ≤ Real.holderOrder β)
    {v : ambientTangentSubspace M x} (hv : v ∈ Metric.ball 0 (regularChartRadius L)) :
    ‖iteratedFDerivWithin ℝ i c.chartMap (Metric.ball 0 (regularChartRadius L)) v‖ ≤ 2 * L := by
  let B : Set (ambientTangentSubspace M x) := Metric.ball 0 (regularChartRadius L)
  have hL_pos : 0 < L := by linarith
  have hfun : c.chartMap =
      (fun w : ambientTangentSubspace M x ↦ x + (ambientTangentSubspace M x).subtypeL w) +
      ((ambientTangentSubspace M x)ᗮ.subtypeL ∘ c.normalMap) := by
    ext w; simp
  have haff_cd : ContDiffWithinAt ℝ i
      (fun w : ambientTangentSubspace M x ↦ x + (ambientTangentSubspace M x).subtypeL w) B v :=
    ((contDiff_const.add (ambientTangentSubspace M x).subtypeL.contDiff).contDiffAt.of_le
      le_top).contDiffWithinAt
  have hnorm_cd : ContDiffWithinAt ℝ i
      ((ambientTangentSubspace M x)ᗮ.subtypeL ∘ c.normalMap) B v :=
    (((ambientTangentSubspace M x)ᗮ.subtypeL.contDiff.of_le le_top).comp_contDiffOn
      (c.contDiffOn.of_le (by exact_mod_cast hi_le))) v hv
  rw [hfun, iteratedFDerivWithin_add_apply haff_cd hnorm_cd Metric.isOpen_ball.uniqueDiffOn hv]
  have hnorm_comp :
      ‖iteratedFDerivWithin ℝ i ((ambientTangentSubspace M x)ᗮ.subtypeL ∘ c.normalMap) B v‖ ≤
        ‖iteratedFDerivWithin ℝ i c.normalMap B v‖ :=
    ((ambientTangentSubspace M x)ᗮ.subtypeL.norm_iteratedFDerivWithin_comp_left
      ((c.contDiffOn.of_le (by exact_mod_cast hi_le)) v hv)
      Metric.isOpen_ball.uniqueDiffOn hv le_rfl).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Submodule.norm_subtypeL_le _))
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · have haff1 :
        ‖iteratedFDerivWithin ℝ 1
          (fun w : ambientTangentSubspace M x ↦ x + (ambientTangentSubspace M x).subtypeL w) B v‖ ≤
          1 := by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
        (contDiff_const.add (ambientTangentSubspace M x).subtypeL.contDiff).contDiffAt hv,
        norm_iteratedFDeriv_one,
        ((ambientTangentSubspace M x).subtypeL.hasFDerivAt.const_add x).fderiv]
      exact Submodule.norm_subtypeL_le _
    have hnorm1 : ‖iteratedFDerivWithin ℝ 1 c.normalMap B v‖ ≤ 1 / 4 := by
      rw [norm_iteratedFDerivWithin_one c.normalMap (Metric.isOpen_ball.uniqueDiffWithinAt hv)]
      exact c.norm_fderiv_le_quarter hβ hL_pos hv
    calc ‖iteratedFDerivWithin ℝ 1
            (fun w ↦ x + (ambientTangentSubspace M x).subtypeL w) B v +
          iteratedFDerivWithin ℝ 1 ((ambientTangentSubspace M x)ᗮ.subtypeL ∘ c.normalMap) B v‖
      _ ≤ ‖iteratedFDerivWithin ℝ 1
            (fun w ↦ x + (ambientTangentSubspace M x).subtypeL w) B v‖ +
          ‖iteratedFDerivWithin ℝ 1 ((ambientTangentSubspace M x)ᗮ.subtypeL ∘ c.normalMap) B v‖ :=
        norm_add_le _ _
      _ ≤ 1 + 1 / 4 := add_le_add haff1 (hnorm_comp.trans hnorm1)
      _ ≤ 2 * L := by linarith
  · have haff0 :
        iteratedFDerivWithin ℝ i
          (fun w : ambientTangentSubspace M x ↦ x + (ambientTangentSubspace M x).subtypeL w) B v =
          0 := by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
        (contDiff_const.add (ambientTangentSubspace M x).subtypeL.contDiff).contDiffAt hv]
      have hfd : fderiv ℝ (fun w : ambientTangentSubspace M x ↦
          x + (ambientTangentSubspace M x).subtypeL w) =
          fun _ ↦ (ambientTangentSubspace M x).subtypeL := funext fun _ ↦
        ((ambientTangentSubspace M x).subtypeL.hasFDerivAt.const_add x).fderiv
      rcases Nat.exists_eq_add_of_le hi2 with ⟨k, rfl⟩
      apply norm_eq_zero.mp
      rw [show 2 + k = (k + 1) + 1 by omega, ← norm_iteratedFDeriv_fderiv, hfd,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
    rw [haff0, zero_add]
    exact hnorm_comp.trans ((c.deriv_bound i hi2 hi_le v hv).trans (by linarith))

private lemma norm_iteratedFDerivWithin_bumpPullback_le {M : Set E} {x x₀ : E} {β L h : ℝ}
    (c : TangentNormalChart M x β L) (hβ : 2 ≤ β) (hL : 1 ≤ L) (hh : 0 < h) (hh1 : h ≤ 1)
    {N r : ℕ} {C_bump : ℝ} (hC_nn : 0 ≤ C_bump)
    (hC_bump : ∀ j ≤ N, ∀ w : E, ‖iteratedFDeriv ℝ j (radialUnitBump (V := E)) w‖ ≤ C_bump)
    (hrN : r ≤ N) (hrβ : r ≤ Real.holderOrder β)
    {v : ambientTangentSubspace M x} (hv : v ∈ Metric.ball 0 (regularChartRadius L)) :
    ‖iteratedFDerivWithin ℝ r
      (fun w : ambientTangentSubspace M x ↦
        radialUnitBump (h⁻¹ • tangentOrthProj M x₀ (c.chartMap w - x₀)))
      (Metric.ball 0 (regularChartRadius L)) v‖ ≤
      (Nat.factorial N : ℝ) * C_bump * (2 * L) ^ N * h ^ (-(r : ℝ)) := by
  let B : Set (ambientTangentSubspace M x) := Metric.ball 0 (regularChartRadius L)
  let T : E →L[ℝ] E := h⁻¹ • tangentOrthProj M x₀
  let Φ : ambientTangentSubspace M x → E := fun w ↦ T (c.chartMap w) - T x₀
  have hΦ_eq : (fun w : ambientTangentSubspace M x ↦
      radialUnitBump (h⁻¹ • tangentOrthProj M x₀ (c.chartMap w - x₀))) =
      radialUnitBump ∘ Φ := by ext w; simp [Φ, T, map_sub, smul_sub]
  rw [hΦ_eq]
  have hΦ_cd : ContDiffOn ℝ r Φ B :=
    ((T.contDiff.of_le le_top).comp_contDiffOn (contDiffOn_chartMap c hrβ)).sub contDiffOn_const
  have hT_norm : ‖T‖ ≤ h⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    exact mul_le_of_le_one_right (by positivity) (norm_tangentOrthProj_le_one M x₀)
  have hD_ge1 : (1 : ℝ) ≤ (2 * L) * h⁻¹ := by nlinarith [(one_le_inv₀ hh).mpr hh1]
  have hD_bound : ∀ i, 1 ≤ i → i ≤ r →
      ‖iteratedFDerivWithin ℝ i Φ B v‖ ≤ ((2 * L) * h⁻¹) ^ i := by
    intro i hi1 hir
    have hcd1 : ContDiffWithinAt ℝ i (T ∘ c.chartMap) B v :=
      ((T.contDiff.of_le le_top).comp_contDiffOn (contDiffOn_chartMap c (hir.trans hrβ))) v hv
    have hsub_eq : iteratedFDerivWithin ℝ i Φ B v =
        iteratedFDerivWithin ℝ i (T ∘ c.chartMap) B v := by
      change iteratedFDerivWithin ℝ i
        ((T ∘ c.chartMap) - (fun _ : ambientTangentSubspace M x ↦ T x₀)) B v = _
      rw [iteratedFDerivWithin_sub_apply hcd1 contDiffWithinAt_const
        Metric.isOpen_ball.uniqueDiffOn hv,
        iteratedFDerivWithin_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, sub_zero]
    rw [hsub_eq]
    calc ‖iteratedFDerivWithin ℝ i (T ∘ c.chartMap) B v‖
      _ ≤ ‖T‖ * ‖iteratedFDerivWithin ℝ i c.chartMap B v‖ :=
        T.norm_iteratedFDerivWithin_comp_left ((contDiffOn_chartMap c (hir.trans hrβ)) v hv)
          Metric.isOpen_ball.uniqueDiffOn hv le_rfl
      _ ≤ h⁻¹ * (2 * L) := mul_le_mul hT_norm
        (norm_iteratedFDerivWithin_chartMap_le c hβ hL hi1 (hir.trans hrβ) hv)
        (norm_nonneg _) (by positivity)
      _ = ((2 * L) * h⁻¹) ^ 1 := by ring
      _ ≤ ((2 * L) * h⁻¹) ^ i := pow_le_pow_right₀ hD_ge1 hi1
  have hcomp := norm_iteratedFDerivWithin_comp_le
    (g := radialUnitBump (V := E)) (f := Φ) (n := r) (N := (r : ℕ∞ω))
    (s := B) (t := Set.univ) (x := v)
    (contDiff_radialUnitBump.contDiffOn.of_le (by exact_mod_cast le_top))
    hΦ_cd le_rfl uniqueDiffOn_univ Metric.isOpen_ball.uniqueDiffOn (Set.mapsTo_univ _ _) hv
    (C := C_bump) (D := (2 * L) * h⁻¹)
    (fun i hir ↦ by rw [iteratedFDerivWithin_univ]; exact hC_bump i (hir.trans hrN) _) hD_bound
  have hfac : (Nat.factorial r : ℝ) ≤ (Nat.factorial N : ℝ) := by
    exact_mod_cast Nat.factorial_le hrN
  have hLpow : (2 * L) ^ r ≤ (2 * L) ^ N := pow_le_pow_right₀ (by linarith) hrN
  have hhpow : (h⁻¹) ^ r = h ^ (-(r : ℝ)) := by
    rw [Real.rpow_neg hh.le, Real.rpow_natCast, inv_pow]
  calc ‖iteratedFDerivWithin ℝ r (radialUnitBump ∘ Φ) B v‖
    _ ≤ (Nat.factorial r : ℝ) * C_bump * ((2 * L) * h⁻¹) ^ r := hcomp
    _ = ((Nat.factorial r : ℝ) * C_bump * (2 * L) ^ r) * h ^ (-(r : ℝ)) := by
      rw [mul_pow, hhpow]; ring
    _ ≤ ((Nat.factorial N : ℝ) * C_bump * (2 * L) ^ N) * h ^ (-(r : ℝ)) := by gcongr
    _ = (Nat.factorial N : ℝ) * C_bump * (2 * L) ^ N * h ^ (-(r : ℝ)) := by ring

private lemma isHolderBallOn_of_iteratedFDerivWithin_bounds
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {α h M₀ : ℝ} (hα : 0 < α) (hh : 0 < h) (hh1 : h ≤ 1) (hM₀ : 0 ≤ M₀)
    {g : V → ℝ}
    (hg_cd : ContDiffOn ℝ (Real.holderOrder α + 1 : ℕ) g U)
    (hg_bd : ∀ r ≤ Real.holderOrder α + 1, ∀ v ∈ U,
      ‖iteratedFDerivWithin ℝ r g U v‖ ≤ M₀ * h ^ (α - (r : ℝ))) :
    HolderClass.IsHolderBallOn α (3 * M₀) U g := by
  set s := Real.holderOrder α
  set γ := Real.holderFrac α
  have hγ_pos : 0 < γ := Real.holderFrac_pos hα
  have hγ_le1 : γ ≤ 1 := Real.holderFrac_le_one hα
  have hsγ : (s : ℝ) + γ = α := Real.holderOrder_add_holderFrac α
  have hderiv_le : ∀ j ≤ s, ∀ v ∈ U, ‖iteratedFDerivWithin ℝ j g U v‖ ≤ M₀ := fun j hj v hv ↦ by
    have hj' : (j : ℝ) ≤ (s : ℝ) := by exact_mod_cast hj
    calc ‖iteratedFDerivWithin ℝ j g U v‖
      _ ≤ M₀ * h ^ (α - (j : ℝ)) := hg_bd j (Nat.le_succ_of_le hj) v hv
      _ ≤ M₀ * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hh.le hh1 (by linarith)) hM₀
      _ = M₀ := mul_one _
  have hdiff_s : DifferentiableOn ℝ (iteratedFDerivWithin ℝ s g U) U :=
    hg_cd.differentiableOn_iteratedFDerivWithin (Nat.cast_lt.2 s.lt_succ_self) hU_open.uniqueDiffOn
  have hlip_s : ∀ u ∈ U, ∀ v ∈ U,
      ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ ≤
        2 * M₀ * ‖u - v‖ ^ γ := by
    intro u hu v hv
    by_cases huv : h ≤ ‖u - v‖
    · have hpow : h ^ γ ≤ ‖u - v‖ ^ γ := Real.rpow_le_rpow hh.le huv hγ_pos.le
      have hexp : α - (s : ℝ) = γ := by linarith
      calc ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖
        _ ≤ ‖iteratedFDerivWithin ℝ s g U u‖ + ‖iteratedFDerivWithin ℝ s g U v‖ :=
          norm_sub_le _ _
        _ ≤ M₀ * h ^ γ + M₀ * h ^ γ := add_le_add
          (by simpa [hexp] using hg_bd s (Nat.le_succ s) u hu)
          (by simpa [hexp] using hg_bd s (Nat.le_succ s) v hv)
        _ = 2 * M₀ * h ^ γ := by ring
        _ ≤ 2 * M₀ * ‖u - v‖ ^ γ := by gcongr
    · push Not at huv
      by_cases heq : u = v
      · subst heq; rw [sub_self, norm_zero]; positivity
      · have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        have hfderiv_bd : ∀ w ∈ U,
            ‖fderivWithin ℝ (iteratedFDerivWithin ℝ s g U) U w‖ ≤
              M₀ * h ^ (α - ((s + 1 : ℕ) : ℝ)) := fun w hw ↦ by
          rw [norm_fderivWithin_iteratedFDerivWithin]; exact hg_bd (s + 1) le_rfl w hw
        have hmvt := hU_conv.norm_image_sub_le_of_norm_fderivWithin_le hdiff_s hfderiv_bd hv hu
        have hexp : α - ((s + 1 : ℕ) : ℝ) = γ - 1 := by push_cast; linarith
        rw [hexp] at hmvt
        have hpow_le : h ^ (γ - 1) ≤ ‖u - v‖ ^ (γ - 1) :=
          Real.rpow_le_rpow_of_nonpos huv_pos huv.le (by linarith)
        have hcombine : ‖u - v‖ ^ (γ - 1) * ‖u - v‖ = ‖u - v‖ ^ γ := by
          calc ‖u - v‖ ^ (γ - 1) * ‖u - v‖
            _ = ‖u - v‖ ^ (γ - 1) * ‖u - v‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ‖u - v‖ ^ ((γ - 1) + 1) := (Real.rpow_add huv_pos _ _).symm
            _ = ‖u - v‖ ^ γ := by ring_nf
        calc ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖
          _ ≤ M₀ * h ^ (γ - 1) * ‖u - v‖ := hmvt
          _ ≤ M₀ * ‖u - v‖ ^ (γ - 1) * ‖u - v‖ := by gcongr
          _ = M₀ * ‖u - v‖ ^ γ := by rw [mul_assoc, hcombine]
          _ ≤ 2 * M₀ * ‖u - v‖ ^ γ := by linarith [show 0 ≤ M₀ * ‖u - v‖ ^ γ by positivity]
  have hHolder : HolderClass.IsHolderOn α U g := by
    rw [HolderClass.isHolderOn_iff, HolderClass.isCsGammaOn_iff]
    refine ⟨hg_cd.of_le (by exact_mod_cast Nat.le_succ s),
      fun j hj ↦ ⟨M₀, by rintro _ ⟨v, hv, rfl⟩; exact hderiv_le j hj v hv⟩,
      ⟨2 * M₀, by
        rintro _ ⟨u, hu, v, hv, huv, rfl⟩
        exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) γ)).mpr
          (hlip_s u hu v hv)⟩⟩
  refine HolderClass.isHolderBallOn_iff.mpr ⟨hHolder, ?_⟩
  rw [HolderClass.holderNormOn_def, HolderClass.csGammaNormOn_def]
  have hsup : (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ HolderClass.derivSupOn j U g) ≤ M₀ :=
    Finset.sup'_le _ _ fun j hj ↦
      HolderClass.derivSupOn_le hM₀ (hderiv_le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  linarith [HolderClass.seminormOn_le_of_mul (by linarith) hlip_s]

private lemma isHolderOnManifold_bumpSum {d m : ℕ} {α β L τ h : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hα : 0 < α) (hβ : 2 ≤ β)
    (hαβ : (Nat.ceil α : ℝ) + 1 ≤ β) (hL : 1 ≤ L) (hτ : 0 < τ)
    (hh : 0 < h) (hh1 : h ≤ 1) (hh_le : h ≤ (1 / 4 : ℝ) * min τ (regularChartRadius L))
    {N : ℕ} {C_bump : ℝ} (hC_nn : 0 ≤ C_bump) (hN : Real.holderOrder α + 1 ≤ N)
    (hC_bump : ∀ j ≤ N, ∀ w : E, ‖iteratedFDeriv ℝ j (radialUnitBump (V := E)) w‖ ≤ C_bump)
    {pts : Fin m → E} (hpts_mem : ∀ j, pts j ∈ M)
    (hpts_sep : ∀ i j, i ≠ j → 4 * h ≤ dist (pts i) (pts j))
    (θ : Fin m → Bool) :
    IsHolderOnManifold α (3 * ((Nat.factorial N : ℝ) * C_bump * (2 * L) ^ N)) β L M
      (fun y ↦ ∑ j : Fin m, if θ j then h ^ α * manifoldBump M (pts j) h y else 0) := by
  set M₀ := (Nat.factorial N : ℝ) * C_bump * (2 * L) ^ N
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hL_pos : 0 < L := by linarith
  have hs_le_β : Real.holderOrder α + 1 ≤ Real.holderOrder β :=
    holderOrder_succ_le_of_ceil_add_one hα hαβ
  rw [isHolderOnManifold_iff]
  intro x _ c
  let B : Set (ambientTangentSubspace M x) := Metric.ball 0 (regularChartRadius L)
  let F : E → ℝ := fun y ↦ ∑ j : Fin m, if θ j then h ^ α * manifoldBump M (pts j) h y else 0
  have hcm_cd : ContDiffOn ℝ (Real.holderOrder α + 1 : ℕ) c.chartMap B :=
    contDiffOn_chartMap c hs_le_β
  have hlocal : ∀ v ∈ B,
      ContDiffAt ℝ (Real.holderOrder α + 1 : ℕ) (F ∘ c.chartMap) v ∧
      ∀ r ≤ Real.holderOrder α + 1,
        ‖iteratedFDerivWithin ℝ r (F ∘ c.chartMap) B v‖ ≤ M₀ * h ^ (α - (r : ℝ)) := by
    intro v hv
    have hcm_contAt : ContinuousAt c.chartMap v :=
      hcm_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hv)
    by_cases hex : ∃ j₀ : Fin m, dist (c.chartMap v) (pts j₀) < h
    · obtain ⟨j₀, hj₀⟩ := hex
      let f₀ : ambientTangentSubspace M x → ℝ := fun w ↦
        radialUnitBump (h⁻¹ • tangentOrthProj M (pts j₀) (c.chartMap w - pts j₀))
      let g₀ : ambientTangentSubspace M x → ℝ := fun w ↦ if θ j₀ then h ^ α * f₀ w else 0
      have hf₀_cd : ContDiffOn ℝ (Real.holderOrder α + 1 : ℕ) f₀ B :=
        (contDiff_radialUnitBump.of_le (by exact_mod_cast le_top)).comp_contDiffOn
          (contDiffOn_const.smul
            (((tangentOrthProj M (pts j₀)).contDiff.of_le le_top).comp_contDiffOn
              (hcm_cd.sub contDiffOn_const)))
      have hev : (F ∘ c.chartMap) =ᶠ[𝓝 v] g₀ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv,
          hcm_contAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hj₀))] with w _ hw
        have hw_dist : dist (c.chartMap w) (pts j₀) < h := Metric.mem_ball.mp hw
        change (∑ j : Fin m, if θ j then h ^ α * manifoldBump M (pts j) h (c.chartMap w) else 0) =
          g₀ w
        rw [Finset.sum_eq_single j₀]
        · dsimp only [g₀, f₀, manifoldBump]
          rw [ite_eq_left_iff.mpr fun h' ↦ absurd hw_dist h']
        · intro j _ hj_ne
          have htri := dist_triangle (pts j₀) (c.chartMap w) (pts j)
          rw [dist_comm (pts j₀) (c.chartMap w)] at htri
          have hge : ¬ dist (c.chartMap w) (pts j) < h := by linarith [hpts_sep j₀ j hj_ne.symm]
          dsimp only [manifoldBump]
          rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hge, mul_zero, ite_self]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      have hg₀_cd : ContDiffOn ℝ (Real.holderOrder α + 1 : ℕ) g₀ B := by
        by_cases hθ : θ j₀ = true
        · simpa [g₀, hθ] using contDiffOn_const.mul hf₀_cd
        · simpa [g₀, hθ] using (contDiffOn_const : ContDiffOn ℝ (Real.holderOrder α + 1 : ℕ)
            (fun _ : ambientTangentSubspace M x ↦ (0 : ℝ)) B)
      refine ⟨(hg₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).congr_of_eventuallyEq hev, ?_⟩
      intro r hr
      have hcd_g_r : ContDiffAt ℝ r g₀ v :=
        (hg₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).of_le (by exact_mod_cast hr)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
          (hcd_g_r.congr_of_eventuallyEq hev) hv,
        (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev r).eq_of_nhds,
        ← iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn hcd_g_r hv]
      by_cases hθ : θ j₀ = true
      · simp only [g₀, hθ, ite_true]
        have hsmul : (fun w : ambientTangentSubspace M x ↦ h ^ α * f₀ w) = h ^ α • f₀ := rfl
        rw [hsmul, iteratedFDerivWithin_const_smul_apply
            ((hf₀_cd.of_le (by exact_mod_cast hr)) v hv) Metric.isOpen_ball.uniqueDiffOn hv,
          norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hh.le α)]
        have hpb := norm_iteratedFDerivWithin_bumpPullback_le (x₀ := pts j₀) c hβ hL hh hh1
          hC_nn hC_bump (hr.trans hN) (hr.trans hs_le_β) hv
        calc h ^ α * ‖iteratedFDerivWithin ℝ r f₀ B v‖
          _ ≤ h ^ α * (M₀ * h ^ (-(r : ℝ))) :=
            mul_le_mul_of_nonneg_left hpb (Real.rpow_nonneg hh.le α)
          _ = M₀ * (h ^ α * h ^ (-(r : ℝ))) := by ring
          _ = M₀ * h ^ (α - (r : ℝ)) := by rw [← Real.rpow_add hh, sub_eq_add_neg]
      · simp only [g₀, hθ, Bool.false_eq_true, ite_false]
        by_cases hr0 : r = 0
        · subst hr0; simp only [norm_iteratedFDerivWithin_zero, norm_zero]; positivity
        · rw [iteratedFDerivWithin_const_of_ne hr0, Pi.zero_apply, norm_zero]; positivity
    · push Not at hex
      have hall : ∀ᶠ w in 𝓝 v,
          w ∈ B ∧ ∀ j : Fin m, (1 / 2 : ℝ) * h < dist (c.chartMap w) (pts j) :=
        Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hv)
          (Filter.eventually_all.mpr fun j ↦
            (hcm_contAt.dist continuousAt_const).eventually (Ioi_mem_nhds (by linarith [hex j])))
      have hev : (F ∘ c.chartMap) =ᶠ[𝓝 v] (fun _ : ambientTangentSubspace M x ↦ (0 : ℝ)) := by
        filter_upwards [hall] with w ⟨hwB, hw_dist⟩
        change (∑ j : Fin m, if θ j then h ^ α * manifoldBump M (pts j) h (c.chartMap w) else 0) = 0
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hzero := manifoldBump_eq_zero_of_half_lt_dist hM hβ hL_pos hτ
          (hpts_mem j) (c.chartMap_mem hwB) hh hh_le (hw_dist j)
        rw [hzero, mul_zero, ite_self]
      refine ⟨(contDiffAt_const (n := (Real.holderOrder α + 1 : ℕ))).congr_of_eventuallyEq hev, ?_⟩
      intro r hr
      have hcd_r : ContDiffAt ℝ r (F ∘ c.chartMap) v :=
        ((contDiffAt_const (n := (Real.holderOrder α + 1 : ℕ))).congr_of_eventuallyEq hev).of_le
          (by exact_mod_cast hr)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn hcd_r hv,
        (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev r).eq_of_nhds]
      by_cases hr0 : r = 0
      · subst hr0; simp only [norm_iteratedFDeriv_zero, norm_zero]; positivity
      · rw [iteratedFDeriv_const_of_ne hr0, Pi.zero_apply, norm_zero]; positivity
  exact isHolderBallOn_of_iteratedFDerivWithin_bounds Metric.isOpen_ball (convex_ball _ _)
    hα hh hh1 hM₀_nn (fun v hv ↦ (hlocal v hv).1.contDiffWithinAt)
    (fun r hr v hv ↦ (hlocal v hv).2 r hr)

end ChartPullback

/-! ### 4. Maximal Separated Packing and Main Theorem -/

section Packing

variable {E : Type*} [NormedAddCommGroup E]

private lemma exists_maximal_separated_finset {M : Set E} (hK : IsCompact M) (hM_ne : M.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset E,
      (s : Set E) ⊆ M ∧
      s.Nonempty ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) ∧
      (∀ z ∈ M, ∃ x ∈ s, dist z x < r) := by
  classical
  have hcov : M ⊆ ⋃ z ∈ M, Metric.ball z (r / 2) := fun z hz ↦
    Set.mem_biUnion hz (Metric.mem_ball_self (by linarith))
  obtain ⟨t₀, _, ht₀_fin, ht₀_cov⟩ := hK.elim_finite_subcover_image
    (fun z _ ↦ Metric.isOpen_ball (x := z) (ε := r / 2)) hcov
  let t : Finset E := ht₀_fin.toFinset
  have hcard_le : ∀ s : Finset E, (s : Set E) ⊆ M →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) → s.card ≤ t.card := by
    intro s hsM hsep
    have hchoose : ∀ x : s, ∃ z ∈ t, x.1 ∈ Metric.ball z (r / 2) := fun x ↦ by
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (ht₀_cov (hsM x.2))
      exact ⟨z, ht₀_fin.mem_toFinset.mpr hz, hxz⟩
    choose f hft hfx using hchoose
    have hg_inj : Function.Injective (fun x : s ↦ (⟨f x, hft x⟩ : t)) := by
      intro x y hxy
      by_contra hne
      have hf_eq : f x = f y := congr_arg Subtype.val hxy
      have hdist_x : dist x.1 (f x) < r / 2 := Metric.mem_ball.mp (hfx x)
      have hdist_y : dist y.1 (f x) < r / 2 := by rw [hf_eq]; exact Metric.mem_ball.mp (hfx y)
      have htri := dist_triangle x.1 (f x) y.1
      rw [dist_comm (f x) y.1] at htri
      linarith [hsep x.1 x.2 y.1 y.2 (fun h ↦ hne (Subtype.ext h))]
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hg_inj
  let P : ℕ → Prop := fun n ↦
    ∃ s : Finset E, (s : Set E) ⊆ M ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) ∧ s.card = n
  let N := Nat.findGreatest P t.card
  obtain ⟨s, hsM, hsep, hcard⟩ :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le t.card) ⟨∅, by simp, by simp, rfl⟩
  have hmax : ∀ z ∈ M, ∃ x ∈ s, dist z x < r := by
    intro z hz
    by_contra hall
    push Not at hall
    have hz_not : z ∉ s := fun hzs ↦ by linarith [hall z hzs, dist_self z]
    let s' := insert z s
    have hs'M : (s' : Set E) ⊆ M := fun w hw ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hws
      exacts [hz, hsM hws]
    have hs'sep : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → r ≤ dist x y := by
      intro x hx y hy hne
      rcases Finset.mem_insert.mp hx with rfl | hxs <;>
        rcases Finset.mem_insert.mp hy with rfl | hys
      · exact absurd rfl hne
      · exact hall y hys
      · rw [dist_comm]; exact hall x hxs
      · exact hsep x hxs y hys hne
    have hs'card : s'.card = N + 1 := by rw [Finset.card_insert_of_notMem hz_not, hcard]
    have hle := Nat.le_findGreatest (P := P) (hs'card ▸ hcard_le s' hs'M hs'sep)
      ⟨s', hs'M, hs'sep, hs'card⟩
    omega
  obtain ⟨z₀, hz₀⟩ := hM_ne
  obtain ⟨x₀, hx₀, _⟩ := hmax z₀ hz₀
  exact ⟨s, hsM, ⟨x₀, hx₀⟩, hsep, hmax⟩

end Packing

/-- Geometric Hölder bump packing on compact regular embedded submanifolds: uniformly over all
finite-dimensional real inner product spaces `E`, dimensions `1 ≤ d ≤ dMax`, Hölder exponents
`α ∈ [αMin, αMax]`, regularity `β ∈ [2, βMax]` with `⌈α⌉ + 1 ≤ β`, curvature scale `L_M ≥ 1`,
reach `τ > 0`, and scale `h ∈ (0, a_geo * min τ 1]`, any compact `(d, β, L_M, τ)`-regular
embedded submanifold `M ⊆ E` admits `m ≥ c_pack * H^d(M) * h^(-d)` pairwise disjointly supported
measurable bumps `φ_j : E → [0, 1]` localized in `B(x_j, h)` whose `h^α`-scaled binary sums lie
uniformly in the manifold Hölder ball `C^α(M, C_pack)` and whose `L^2(H^d|_M)` energies are
uniformly comparable to `h^d`. -/
theorem exists_holder_bump_packing
    (dMax : ℕ) (αMin αMax βMax L_M : ℝ)
    (hdMax : 1 ≤ dMax) (hαMin : 0 < αMin) (_hα_le : αMin ≤ αMax)
    (_hβMax : 2 ≤ βMax) (hLM : 1 ≤ L_M) :
    ∃ a_geo c_pack C_pack c_l2 C_l2 : ℝ,
      0 < a_geo ∧ 0 < c_pack ∧ 0 < C_pack ∧ 0 < c_l2 ∧ 0 < C_l2 ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E]
        {d : ℕ} {α β τ : ℝ} {M : Set E},
        IsCompact M →
        IsRegularEmbeddedManifold d β L_M τ M →
        1 ≤ d → d ≤ dMax →
        αMin ≤ α → α ≤ αMax →
        2 ≤ β → β ≤ βMax →
        (Nat.ceil α : ℝ) + 1 ≤ β →
        0 < τ →
        ∀ {h : ℝ}, 0 < h → h ≤ a_geo * min τ 1 →
        ∃ m : ℕ, ∃ pts : Fin m → E, ∃ φ : Fin m → E → ℝ,
          1 ≤ m ∧
          (∀ j, pts j ∈ M) ∧
          c_pack * (Measure.euclideanHausdorffMeasure d M).toReal * h ^ (-(d : ℝ)) ≤ (m : ℝ) ∧
          (∀ j, Measurable (φ j) ∧ (∀ y, 0 ≤ φ j y) ∧ (∀ y, φ j y ≤ 1) ∧
            Function.support (φ j) ⊆ Metric.ball (pts j) h) ∧
          Pairwise (fun i j ↦ Disjoint (Function.support (φ i)) (Function.support (φ j))) ∧
          (∀ θ : Fin m → Bool,
            IsHolderOnManifold α C_pack β L_M M
              (fun y ↦ ∑ j : Fin m, if θ j then h ^ α * φ j y else 0)) ∧
          (∀ j,
            c_l2 * h ^ d ≤
                ∫ y in M, (φ j y) ^ 2 ∂(Measure.euclideanHausdorffMeasure d) ∧
              ∫ y in M, (φ j y) ^ 2 ∂(Measure.euclideanHausdorffMeasure d) ≤ C_l2 * h ^ d) := by
  have hLM_pos : 0 < L_M := by linarith
  let N : ℕ := Nat.ceil αMax
  obtain ⟨C_bump, hC_bump_nn, hC_bump⟩ := exists_radialUnitBump_deriv_bound N
  obtain ⟨c_vol, C_vol, hc_vol_pos, hc_le_C, hvol_bounds⟩ :=
    exists_uniform_localVolume_bounds dMax
  have hC_vol_pos : 0 < C_vol := lt_of_lt_of_le hc_vol_pos hc_le_C
  have hIcc_ne : (Finset.Icc 1 dMax).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hdMax⟩⟩
  let a_geo : ℝ := regularChartRadius L_M / 16
  let c_pack : ℝ := (C_vol * (4 : ℝ) ^ dMax)⁻¹
  let C_pack : ℝ := max 1 (3 * ((Nat.factorial N : ℝ) * C_bump * (2 * L_M) ^ N))
  let c_l2 : ℝ := (Finset.Icc 1 dMax).inf' hIcc_ne fun d ↦
    (Real.exp (-64 / 3)) ^ 2 * (1 / 16 : ℝ) ^ d * unitBallEuclideanVolume d
  let C_l2 : ℝ := (Finset.Icc 1 dMax).sup' hIcc_ne fun d ↦
    (17 / 16 : ℝ) ^ ((d : ℝ) / 2) * unitBallEuclideanVolume d
  refine ⟨a_geo, c_pack, C_pack, c_l2, C_l2,
    div_pos (regularChartRadius_pos hLM_pos) (by norm_num),
    inv_pos.mpr (mul_pos hC_vol_pos (by positivity)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    (Finset.lt_inf'_iff _).mpr fun d _ ↦
      mul_pos (mul_pos (sq_pos_of_pos (Real.exp_pos _)) (by positivity))
        (unitBallEuclideanVolume_pos d),
    lt_of_lt_of_le
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (unitBallEuclideanVolume_pos 1))
      (Finset.le_sup' (f := fun d : ℕ ↦ (17 / 16 : ℝ) ^ ((d : ℝ) / 2) *
        unitBallEuclideanVolume d) (Finset.mem_Icc.mpr ⟨le_rfl, hdMax⟩)), ?_⟩
  intro E _ _ _ _ _ d α β τ M hK hM hd1 hd_le hα_ge hα_le' hβ2 _hβ_le hαβ hτ h hh_pos hh_le
  have hα_pos : 0 < α := lt_of_lt_of_le hαMin hα_ge
  have hrL_le1 : regularChartRadius L_M ≤ 1 := by
    rw [regularChartRadius_def]; exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hrL_min : regularChartRadius L_M * min τ 1 ≤ min τ (regularChartRadius L_M) :=
    le_min
      ((mul_le_mul hrL_le1 (min_le_left τ 1) (le_min hτ.le zero_le_one) zero_le_one).trans
        (one_mul τ).le)
      ((mul_le_mul_of_nonneg_left (min_le_right τ 1) (regularChartRadius_pos hLM_pos).le).trans
        (mul_one _).le)
  have hh1 : h ≤ 1 := hh_le.trans ((mul_le_mul (show a_geo ≤ 1 / 16 by dsimp [a_geo]; linarith)
    (min_le_right τ 1) (le_min hτ.le zero_le_one) (by norm_num)).trans (by norm_num))
  have h4h_le : 4 * h ≤ (1 / 4 : ℝ) * min τ (regularChartRadius L_M) := by
    calc 4 * h ≤ 4 * (a_geo * min τ 1) := mul_le_mul_of_nonneg_left hh_le (by norm_num)
      _ = (1 / 4 : ℝ) * (regularChartRadius L_M * min τ 1) := by dsimp [a_geo]; ring
      _ ≤ (1 / 4 : ℝ) * min τ (regularChartRadius L_M) :=
        mul_le_mul_of_nonneg_left hrL_min (by norm_num)
  have hh_scaled : h ≤ (1 / 4 : ℝ) * min τ (regularChartRadius L_M) := by linarith
  obtain ⟨s, hsM, hs_ne, hs_sep, hs_max⟩ :=
    exists_maximal_separated_finset hK hM.nonempty (show (0 : ℝ) < 4 * h by linarith)
  let m : ℕ := s.card
  let e := s.equivFin
  let pts : Fin m → E := fun j ↦ (e.symm j : E)
  let φ : Fin m → E → ℝ := fun j ↦ manifoldBump M (pts j) h
  have hpts_mem : ∀ j : Fin m, pts j ∈ M := fun j ↦ hsM (e.symm j).2
  have hpts_sep : ∀ i j : Fin m, i ≠ j → 4 * h ≤ dist (pts i) (pts j) := fun i j hij ↦
    hs_sep (pts i) (e.symm i).2 (pts j) (e.symm j).2
      fun heq ↦ hij (e.symm.injective (Subtype.ext heq))
  have hcov_M : M ⊆ ⋃ j : Fin m, M ∩ Metric.ball (pts j) (4 * h) := fun z hz ↦ by
    obtain ⟨x, hxs, hzx⟩ := hs_max z hz
    exact Set.mem_iUnion.mpr ⟨e ⟨x, hxs⟩, hz, by simpa [pts, Metric.mem_ball] using hzx⟩
  have hpack_bound :
      c_pack * (Measure.euclideanHausdorffMeasure d M).toReal * h ^ (-(d : ℝ)) ≤ (m : ℝ) := by
    let μ : Measure E := Measure.euclideanHausdorffMeasure d
    have hterm_lt : ∀ j : Fin m, μ (M ∩ Metric.ball (pts j) (4 * h)) < ⊤ := fun j ↦
      euclideanHausdorffMeasure_inter_ball_lt_top hM hd1 hβ2 hLM_pos hτ le_rfl
        (hpts_mem j) (by linarith) h4h_le
    have htoReal : (μ M).toReal ≤
        ∑ j : Fin m, (μ (M ∩ Metric.ball (pts j) (4 * h))).toReal := by
      calc (μ M).toReal
        _ ≤ (∑ j : Fin m, μ (M ∩ Metric.ball (pts j) (4 * h))).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun j _ ↦ hterm_lt j).ne
            ((measure_mono hcov_M).trans (measure_iUnion_fintype_le μ _))
        _ = ∑ j : Fin m, (μ (M ∩ Metric.ball (pts j) (4 * h))).toReal :=
          ENNReal.toReal_sum fun j _ ↦ (hterm_lt j).ne
    have hvol_M : (μ M).toReal ≤ (m : ℝ) * (C_vol * (4 : ℝ) ^ dMax * h ^ d) := by
      have hterm_bd : ∀ j : Fin m,
          (μ (M ∩ Metric.ball (pts j) (4 * h))).toReal ≤ C_vol * (4 : ℝ) ^ dMax * h ^ d := by
        intro j
        have hb := (hvol_bounds hd1 hd_le hM hβ2 hLM_pos hτ le_rfl (hpts_mem j)
          (by linarith) h4h_le).2
        have h4pow : (4 : ℝ) ^ d ≤ (4 : ℝ) ^ dMax := pow_le_pow_right₀ (by norm_num) hd_le
        calc (μ (M ∩ Metric.ball (pts j) (4 * h))).toReal
          _ ≤ C_vol * (4 * h) ^ d := hb
          _ = C_vol * (4 : ℝ) ^ d * h ^ d := by rw [mul_pow]; ring
          _ ≤ C_vol * (4 : ℝ) ^ dMax * h ^ d := by gcongr
      calc (μ M).toReal
        _ ≤ ∑ _j : Fin m, (C_vol * (4 : ℝ) ^ dMax * h ^ d) :=
          htoReal.trans (Finset.sum_le_sum fun j _ ↦ hterm_bd j)
        _ = (m : ℝ) * (C_vol * (4 : ℝ) ^ dMax * h ^ d) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have hcancel : (C_vol * (4 : ℝ) ^ dMax)⁻¹ *
        ((m : ℝ) * (C_vol * (4 : ℝ) ^ dMax * h ^ d)) * h ^ (-(d : ℝ)) = (m : ℝ) := by
      have hpos1 : C_vol * (4 : ℝ) ^ dMax ≠ 0 := (mul_pos hC_vol_pos (by positivity)).ne'
      have hh_cancel : h ^ d * h ^ (-(d : ℝ)) = 1 := by
        rw [← Real.rpow_natCast h d, ← Real.rpow_add hh_pos, add_neg_cancel, Real.rpow_zero]
      calc (C_vol * (4 : ℝ) ^ dMax)⁻¹ * ((m : ℝ) * (C_vol * (4 : ℝ) ^ dMax * h ^ d)) *
            h ^ (-(d : ℝ))
        _ = (m : ℝ) * ((C_vol * (4 : ℝ) ^ dMax)⁻¹ * (C_vol * (4 : ℝ) ^ dMax)) *
            (h ^ d * h ^ (-(d : ℝ))) := by ring
        _ = (m : ℝ) := by rw [inv_mul_cancel₀ hpos1, hh_cancel]; ring
    calc c_pack * (μ M).toReal * h ^ (-(d : ℝ))
      _ ≤ c_pack * ((m : ℝ) * (C_vol * (4 : ℝ) ^ dMax * h ^ d)) * h ^ (-(d : ℝ)) := by gcongr
      _ = (m : ℝ) := hcancel
  have hdisj : Pairwise (fun i j : Fin m ↦
      Disjoint (Function.support (φ i)) (Function.support (φ j))) := fun i j hij ↦
    Set.disjoint_left.mpr fun y hyi hyj ↦ by
      have hi := Metric.mem_ball.mp (support_manifoldBump_subset M (pts i) h hyi)
      have hj := Metric.mem_ball.mp (support_manifoldBump_subset M (pts j) h hyj)
      have htri := dist_triangle (pts i) y (pts j)
      rw [dist_comm (pts i) y] at htri
      linarith [hpts_sep i j hij]
  have hs_le_N : Real.holderOrder α + 1 ≤ N :=
    (holderOrder_succ_eq_ceil hα_pos).symm ▸ Nat.ceil_mono hα_le'
  refine ⟨m, pts, φ, Finset.card_pos.mpr hs_ne, hpts_mem, hpack_bound,
    fun j ↦ ⟨measurable_manifoldBump M (pts j) h, manifoldBump_nonneg M (pts j) h,
      manifoldBump_le_one M (pts j) h, support_manifoldBump_subset M (pts j) h⟩,
    hdisj,
    fun θ ↦ (isHolderOnManifold_bumpSum hM hα_pos hβ2 hαβ hLM hτ hh_pos hh1 hh_scaled
      hC_bump_nn hs_le_N (fun j hj w ↦ hC_bump j hj w) hpts_mem hpts_sep θ).mono_bound
      (le_max_right _ _),
    fun j ↦ ?_⟩
  have hbd := manifoldBump_sq_integral_bounds hM hd1 hβ2 hLM_pos hτ (hpts_mem j) hh_pos hh_scaled
  have hd_mem : d ∈ Finset.Icc 1 dMax := Finset.mem_Icc.mpr ⟨hd1, hd_le⟩
  exact ⟨(mul_le_mul_of_nonneg_right (Finset.inf'_le _ hd_mem) (by positivity)).trans hbd.1,
    hbd.2.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' (f := fun k : ℕ ↦
      (17 / 16 : ℝ) ^ ((k : ℝ) / 2) * unitBallEuclideanVolume k) hd_mem) (by positivity))⟩

/-! ### 5. Positive and Negative Witnesses on the Unit Circle -/

section Witnesses

/-- Positive witness: the unit circle `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` admits a nontrivial
Hölder bump packing at exponent `α = 1`, regularity `β = 2`, and curvature scale `L_M = 2`. -/
theorem exists_holder_bump_packing_unitCircle :
    ∃ a_geo c_pack C_pack c_l2 C_l2 : ℝ,
      0 < a_geo ∧ 0 < c_pack ∧ 0 < C_pack ∧ 0 < c_l2 ∧ 0 < C_l2 ∧
      ∀ {h : ℝ}, 0 < h → h ≤ a_geo →
        ∃ m : ℕ, ∃ pts : Fin m → EuclideanSpace ℝ (Fin 2),
          ∃ φ : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ,
          1 ≤ m ∧
          (∀ j, pts j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
          c_pack * (Measure.euclideanHausdorffMeasure 1
              (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal * h ^ (-(1 : ℝ)) ≤
            (m : ℝ) ∧
          (∀ j, Measurable (φ j) ∧ (∀ y, 0 ≤ φ j y) ∧ (∀ y, φ j y ≤ 1) ∧
            Function.support (φ j) ⊆ Metric.ball (pts j) h) ∧
          Pairwise (fun i j ↦ Disjoint (Function.support (φ i)) (Function.support (φ j))) ∧
          (∀ θ : Fin m → Bool,
            IsHolderOnManifold 1 C_pack 2 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
              (fun y ↦ ∑ j : Fin m, if θ j then h ^ (1 : ℝ) * φ j y else 0)) ∧
          (∀ j,
            c_l2 * h ^ (1 : ℕ) ≤
                ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
                  (φ j y) ^ 2 ∂(Measure.euclideanHausdorffMeasure 1) ∧
              ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
                (φ j y) ^ 2 ∂(Measure.euclideanHausdorffMeasure 1) ≤ C_l2 * h ^ (1 : ℕ)) := by
  obtain ⟨a_geo, c_pack, C_pack, c_l2, C_l2, ha, hc, hC, hcl2, hCl2, hpack⟩ :=
    exists_holder_bump_packing 1 1 1 2 2 le_rfl zero_lt_one le_rfl le_rfl (by norm_num)
  refine ⟨a_geo, c_pack, C_pack, c_l2, C_l2, ha, hc, hC, hcl2, hCl2, fun hh_pos hh_le ↦ ?_⟩
  simpa [Nat.cast_one] using hpack (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    isRegularEmbeddedManifold_unitCircle le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (by norm_num) zero_lt_one hh_pos (by simpa [min_self] using hh_le)

/-- Negative witness: on the unit circle `S¹ ⊆ EuclideanSpace ℝ (Fin 2)`, for every prescribed
Hölder ball radius `L_F : ℝ`, there exists a bounded function `f : EuclideanSpace ℝ (Fin 2) → ℝ`
with `∀ y, |f y| ≤ 1` that does not belong to `IsHolderOnManifold 1 L_F 2 2 S¹`, demonstrating
that the `h^α` amplitude scaling is essential for uniform manifold Hölder regularity. -/
theorem not_isHolderOnManifold_unitCircle_oscillating (L_F : ℝ) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y, |f y| ≤ 1) ∧
      ¬ IsHolderOnManifold 1 L_F 2 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) f := by
  let S1 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  have hM : IsRegularEmbeddedManifold 1 2 2 1 S1 := isRegularEmbeddedManifold_unitCircle
  obtain ⟨x₀, hx₀⟩ := hM.nonempty
  obtain ⟨c⟩ := hM.exists_chart hx₀
  have hfin : Module.finrank ℝ (ambientTangentSubspace S1 x₀) = 1 :=
    hM.finrank_tangent le_rfl hx₀
  have hne0 : ∃ v : ambientTangentSubspace S1 x₀, v ≠ 0 := by
    by_contra hall; push Not at hall
    have : Subsingleton (ambientTangentSubspace S1 x₀) := ⟨fun a b ↦ by rw [hall a, hall b]⟩
    have h0 := Module.finrank_zero_of_subsingleton (R := ℝ) (M := ambientTangentSubspace S1 x₀)
    omega
  obtain ⟨v₀, hv₀⟩ := hne0
  let u : ambientTangentSubspace S1 x₀ := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    have hv0_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0_pos.le), inv_mul_cancel₀ hv0_pos.ne']
  let k : ℝ := max (8 * Real.pi) (Real.pi * (max L_F 0 + 1))
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ Real.sin (k * ⟪y - x₀, (u : EuclideanSpace ℝ (Fin 2))⟫)
  refine ⟨f, fun y ↦ Real.abs_sin_le_one _, fun hf ↦ ?_⟩
  rw [isHolderOnManifold_iff] at hf
  have hball := hf x₀ hx₀ c
  rw [HolderClass.isHolderBallOn_iff] at hball
  let t : ℝ := Real.pi / (2 * k)
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < regularChartRadius 2 := by
    rw [regularChartRadius_def]
    have h1 : Real.pi / (2 * k) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [le_max_left (8 * Real.pi)
        (Real.pi * (max L_F 0 + 1))]
    linarith
  let w : ambientTangentSubspace S1 x₀ := t • u
  have hwB : w ∈ Metric.ball (0 : ambientTangentSubspace S1 x₀) (regularChartRadius 2) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm,
      mul_one]
    exact ht_lt
  have h0B : (0 : ambientTangentSubspace S1 x₀) ∈
      Metric.ball (0 : ambientTangentSubspace S1 x₀) (regularChartRadius 2) :=
    Metric.mem_ball_self (regularChartRadius_pos (by norm_num))
  have hdiff := HolderClass.norm_iteratedFDerivWithin_sub_le_holderNormOn hball.1 hwB h0B
  rw [Real.holderOrder_of_le_one le_rfl, Real.holderFrac_of_le_one le_rfl, sub_zero,
    Real.rpow_one] at hdiff
  have hnorm_diff :
      |f (c.chartMap w) - f (c.chartMap 0)| ≤
      ‖iteratedFDerivWithin ℝ 0 (f ∘ c.chartMap) (Metric.ball 0 (regularChartRadius 2)) w -
        iteratedFDerivWithin ℝ 0 (f ∘ c.chartMap) (Metric.ball 0 (regularChartRadius 2)) 0‖ := by
    have h0 : ‖(iteratedFDerivWithin ℝ 0 (f ∘ c.chartMap)
          (Metric.ball 0 (regularChartRadius 2)) w -
        iteratedFDerivWithin ℝ 0 (f ∘ c.chartMap)
          (Metric.ball 0 (regularChartRadius 2)) 0) Fin.elim0‖ =
        |f (c.chartMap w) - f (c.chartMap 0)| := by
      simp [iteratedFDerivWithin_zero_apply, Real.norm_eq_abs]
    calc |f (c.chartMap w) - f (c.chartMap 0)|
      _ = ‖(iteratedFDerivWithin ℝ 0 (f ∘ c.chartMap)
            (Metric.ball 0 (regularChartRadius 2)) w -
          iteratedFDerivWithin ℝ 0 (f ∘ c.chartMap)
            (Metric.ball 0 (regularChartRadius 2)) 0) Fin.elim0‖ := h0.symm
      _ ≤ ‖iteratedFDerivWithin ℝ 0 (f ∘ c.chartMap) (Metric.ball 0 (regularChartRadius 2)) w -
          iteratedFDerivWithin ℝ 0 (f ∘ c.chartMap) (Metric.ball 0 (regularChartRadius 2)) 0‖ *
          ∏ i : Fin 0, ‖(Fin.elim0 : Fin 0 → ambientTangentSubspace S1 x₀) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = _ := by simp
  have hfw : f (c.chartMap w) = 1 := by
    have hsub : c.chartMap w - x₀ = (w : EuclideanSpace ℝ (Fin 2)) +
        (c.normalMap w : EuclideanSpace ℝ (Fin 2)) := by rw [c.chartMap_apply]; abel
    have horth : ⟪(c.normalMap w : EuclideanSpace ℝ (Fin 2)),
        (u : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
      rw [real_inner_comm]
      exact (ambientTangentSubspace S1 x₀).inner_right_of_mem_orthogonal u.2 (c.normalMap w).2
    have hinner : ⟪c.chartMap w - x₀, (u : EuclideanSpace ℝ (Fin 2))⟫ = t := by
      rw [hsub, inner_add_left, horth, add_zero]
      change ⟪t • (u : EuclideanSpace ℝ (Fin 2)), (u : EuclideanSpace ℝ (Fin 2))⟫ = t
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      change t * ‖u‖ ^ 2 = t; rw [hu_norm]; ring
    have hkt : k * t = Real.pi / 2 := by dsimp [t]; field_simp [hk_pos.ne']
    dsimp only [f]
    rw [hinner, hkt, Real.sin_pi_div_two]
  have hw_norm : ‖w‖ = t := by simp [w, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm]
  have h1_le : 1 ≤ L_F * t := by
    have hstep := hnorm_diff.trans hdiff
    rw [c.chartMap_zero, show f x₀ = 0 by simp [f], hfw, sub_zero, abs_one, hw_norm] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right hball.2 ht_pos.le)
  have h3 : (max L_F 0 + 1) * t ≤ 1 / 2 := by
    dsimp [t]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [le_max_right (8 * Real.pi) (Real.pi * (max L_F 0 + 1))]
  have h1 : L_F * t ≤ max L_F 0 * t :=
    mul_le_mul_of_nonneg_right (le_max_left L_F 0) ht_pos.le
  nlinarith

end Witnesses

end Manifold
