module

public import PaperLib.Analysis.Sobolev.WeightedPoincare.Basic
public import PaperLib.Analysis.Sobolev.WeightedPoincare.EuclideanLocalization
public import PaperLib.Analysis.Sobolev.WeightedPoincare.LogConcaveLocalization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Global Log-Concave Four-Function Inequality and Bobkov's Poincaré Inequality

This module extends the closed-ball Euclidean four-function inequality to full Euclidean space
`EuclideanSpace ℝ (Fin d)` for general measurable log-concave probability densities via exhaustion
and product-Laplace convolution regularization, and deduces Bobkov's dimension-free weighted
Poincaré inequality under standard Lean axioms.

## Main declarations

* `PaperLib.MeasureTheory.logConcave_four_function_euclidean`: `d`-dimensional four-function
  inequality on `EuclideanSpace ℝ (Fin d)` for `C¹` nonnegative bounded functions with bounded
  gradient and continuous cutoffs against measurable log-concave probability densities.
* `PaperLib.MeasureTheory.bobkov_logConcave_supportsWeightedPoincare`: explicit Bobkov Poincaré
  bound `SupportsWeightedPoincare w w (8192 * ∫ x, ‖x - x₀‖ ^ 2 * w x)` for log-concave
  probability densities `w` around any basepoint `x₀`.
* `PaperLib.MeasureTheory.bobkov_logConcave_poincare_constant_le`: dimension-free universal
  constant bound on `weightedPoincareConstant w w` in terms of the second moment about the
  barycenter.
* `PaperLib.MeasureTheory.weightedPoincareConstant_ne_top_of_logConcave`: finiteness of
  `weightedPoincareConstant w w` for every integrable nonnegative log-concave density with
  `0 < ∫ x, w x`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Section 1: Exhaustion and median-cutoff Bobkov bound for continuous densities -/

private lemma tendsto_setIntegral_closedBall_nat {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    Tendsto (fun n : ℕ ↦ ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ), f x)
      atTop (𝓝 (∫ x, f x)) := by
  have heq (n : ℕ) :
      (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ), f x) =
        ∫ x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator f x :=
    (integral_indicator measurableSet_closedBall).symm
  simp_rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
    (Eventually.of_forall fun n ↦
      (hf.indicator measurableSet_closedBall).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) <;> simp [hx])
    hf.norm (Eventually.of_forall fun x ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop N] with n hn
  have hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hN.le.trans (Nat.cast_le.2 hn)
  simp [hx]

private lemma integrable_norm_sub_mul_of_logConcave {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1) (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖x - x₀‖ * w x) volume ∧
      Integrable (fun x ↦ ‖x - x₀‖ ^ 2 * w x) volume := by
  have hsq0 := integrable_sq_norm_mul_of_logConcave hw_meas hw_nn hw_int hw_prob hw_lc
  have hsq : Integrable (fun x ↦ ‖x - x₀‖ ^ 2 * w x) volume := by
    refine ((hsq0.const_mul 2).add (hw_int.const_mul (2 * ‖x₀‖ ^ 2))).mono'
      (((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable.mul
        hw_meas.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
    have htri : ‖x - x₀‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖x₀‖ ^ 2 := by
      have h1 := norm_sub_le x x₀
      nlinarith [sq_nonneg (‖x‖ - ‖x₀‖), norm_nonneg (x - x₀)]
    nlinarith [hw_nn x]
  refine ⟨?_, hsq⟩
  refine (hw_int.add hsq).mono'
    (((continuous_id.sub continuous_const).norm).aestronglyMeasurable.mul
      hw_meas.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw_nn x))]
  nlinarith [sq_nonneg (‖x - x₀‖ - 1), hw_nn x]

private lemma logConcave_four_function_cont {d : ℕ}
    {v φ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 1 v) (hv_nn : ∀ x, 0 ≤ v x) (hv_bdd : ∃ M, ∀ x, v x ≤ M)
    (hdv_bdd : ∃ M', ∀ x, ‖fderiv ℝ v x‖ ≤ M')
    (hφ_cont : Continuous φ) (hφ_le : ∀ x, φ x ≤ 1)
    (hsupp : ∀ x, φ x ≠ 0 → v x = 0)
    (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1)
    (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∫ x, v x * w x) * (∫ x, max (φ x) 0 * w x) ≤
      16 * (∫ x, ‖fderiv ℝ v x‖ * w x) * (∫ x, ‖x - x₀‖ * w x) := by
  let φp : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (φ x) 0
  have hφp_cont : Continuous φp := hφ_cont.max continuous_const
  obtain ⟨Mv, hMv⟩ := hv_bdd
  obtain ⟨Mdv, hMdv⟩ := hdv_bdd
  have hv_int : Integrable (fun x ↦ v x * w x) volume :=
    (hw_int.const_mul (max Mv 0)).mono'
      (hv.continuous.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hv_nn x) (hw_nn x))]
        exact mul_le_mul_of_nonneg_right ((hMv x).trans (le_max_left _ _)) (hw_nn x))
  have hφp_int : Integrable (fun x ↦ φp x * w x) volume :=
    hw_int.mono' (hφp_cont.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hw_nn x))]
        exact mul_le_of_le_one_left (hw_nn x) (max_le (hφ_le x) zero_le_one))
  have hdv_int : Integrable (fun x ↦ ‖fderiv ℝ v x‖ * w x) volume :=
    (hw_int.const_mul (max Mdv 0)).mono'
      ((hv.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable.mul
        hw_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw_nn x))]
        exact mul_le_mul_of_nonneg_right ((hMdv x).trans (le_max_left _ _)) (hw_nn x))
  have hmom_int :=
    (integrable_norm_sub_mul_of_logConcave hw_cont.measurable hw_nn hw_int hw_prob hw_lc x₀).1
  have hL := (tendsto_setIntegral_closedBall_nat hv_int).mul
    (tendsto_setIntegral_closedBall_nat hφp_int)
  have hR := ((tendsto_setIntegral_closedBall_nat hdv_int).const_mul 16).mul
    (tendsto_setIntegral_closedBall_nat hmom_int)
  refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ ?_)
  exact logConcave_four_function_closedBall (Nat.cast_nonneg n) hv hv_nn hφp_cont
    (fun x ↦ max_le (hφ_le x) zero_le_one)
    (fun x hx ↦ hsupp x fun h0 ↦ hx (by simp [φp, h0]))
    hw_cont hw_nn hw_lc x₀

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max s 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ max s 0 ^ 2) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds ht] with s hs
      simp [max_eq_right hs.le]
    rw [max_eq_right ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have ht0 : Tendsto (fun s : ℝ ↦ ‖s‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_id : Continuous (id : ℝ → ℝ)).norm.tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun s : ℝ ↦ ?_) ht0
    simp only [zero_add, smul_eq_mul]
    rcases le_or_gt s 0 with hs | hs
    · simp [max_eq_right hs]
    · rw [max_self, zero_pow two_ne_zero, sub_zero, max_eq_left hs.le, sq, ← mul_assoc,
        inv_mul_cancel₀ hs.ne', one_mul]
  · have hev : (fun s : ℝ ↦ max s 0 ^ 2) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [max_eq_left hs.le]
    rw [max_eq_left ht.le]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_one_max_zero_sq : ContDiff ℝ 1 (fun s : ℝ ↦ max s 0 ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_max_zero_sq t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ ↦ max s 0 ^ 2) = fun t ↦ 2 * max t 0 :=
    funext fun t ↦ (hasDerivAt_max_zero_sq t).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_id.max continuous_const)

private lemma exists_median_bounded_of_prob {d : ℕ}
    {u w : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u)
    {B : ℝ} (hu_bdd : ∀ x, |u x| ≤ B)
    (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume) (hw_prob : ∫ x, w x = 1) :
    ∃ m : ℝ, (1 / 2 : ℝ) ≤ (∫ x in {x | u x ≤ m}, w x) ∧
      (1 / 2 : ℝ) ≤ (∫ x in {x | m ≤ u x}, w x) := by
  let S : Set ℝ := {t | (1 / 2 : ℝ) ≤ ∫ x in {x | u x ≤ t}, w x}
  have hB_mem : B ∈ S := by
    have heq : {x | u x ≤ B} = univ := eq_univ_iff_forall.2 fun x ↦ (abs_le.1 (hu_bdd x)).2
    change (1 / 2 : ℝ) ≤ ∫ x in {x | u x ≤ B}, w x
    rw [heq, Measure.restrict_univ, hw_prob]
    norm_num
  have hS_bdd : BddBelow S := by
    refine ⟨-B - 1, fun t ht ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hempty : {x | u x ≤ t} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hux
      have := (abs_le.1 (hu_bdd x)).1
      linarith
    have hmem : (1 / 2 : ℝ) ≤ ∫ x in {x | u x ≤ t}, w x := ht
    rw [hempty, setIntegral_empty] at hmem
    norm_num at hmem
  let m := sInf S
  refine ⟨m, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ ↦ ∫ x in {x | u x ≤ m + 1 / ((n : ℝ) + 1)}, w x)
        atTop (𝓝 (∫ x in {x | u x ≤ m}, w x)) := by
      simp_rw [← integral_indicator (measurableSet_le hu_meas measurable_const)]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖w x‖)
        (Eventually.of_forall fun n ↦
          (hw_int.indicator (measurableSet_le hu_meas measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun x ↦
          norm_indicator_le_norm_self w x)
        hw_int.norm (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : u x ≤ m
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        dsimp only
        have hxn : x ∈ {y | u y ≤ m + 1 / ((n : ℝ) + 1)} :=
          hx.trans (le_add_of_nonneg_right (by positivity))
        rw [indicator_of_mem hxn, indicator_of_mem (show x ∈ {y | u y ≤ m} from hx)]
      · push Not at hx
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.Ici_mem_atTop N] with n hn
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        have hxn : x ∉ {y | u y ≤ m + 1 / ((n : ℝ) + 1)} := fun h ↦ by
          have h' : u x ≤ m + 1 / ((n : ℝ) + 1) := h
          linarith
        rw [indicator_of_notMem hxn, indicator_of_notMem (show x ∉ {y | u y ≤ m} from hx.not_ge)]
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hgt : m < m + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right m (by positivity)
    obtain ⟨t, htS, htm⟩ := exists_lt_of_csInf_lt ⟨B, hB_mem⟩ hgt
    have ht_le : (1 / 2 : ℝ) ≤ ∫ x in {x | u x ≤ t}, w x := htS
    exact ht_le.trans (setIntegral_mono_set hw_int.integrableOn (Eventually.of_forall hw_nn)
      (Eventually.of_forall fun x (hx : u x ≤ t) ↦ hx.trans htm.le))
  · have hlim : Tendsto (fun n : ℕ ↦ ∫ x in {x | m - 1 / ((n : ℝ) + 1) < u x}, w x)
        atTop (𝓝 (∫ x in {x | m ≤ u x}, w x)) := by
      simp_rw [← integral_indicator (measurableSet_lt measurable_const hu_meas),
        ← integral_indicator (measurableSet_le measurable_const hu_meas)]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖w x‖)
        (Eventually.of_forall fun n ↦
          (hw_int.indicator (measurableSet_lt measurable_const hu_meas)).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun x ↦
          norm_indicator_le_norm_self w x)
        hw_int.norm (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : m ≤ u x
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        dsimp only
        have hxn : x ∈ {y | m - 1 / ((n : ℝ) + 1) < u y} := by
          change m - 1 / ((n : ℝ) + 1) < u x
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        rw [indicator_of_mem hxn, indicator_of_mem (show x ∈ {y | m ≤ u y} from hx)]
      · push Not at hx
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.Ici_mem_atTop N] with n hn
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        have hxn : x ∉ {y | m - 1 / ((n : ℝ) + 1) < u y} := fun h ↦ by
          have h' : m - 1 / ((n : ℝ) + 1) < u x := h
          linarith
        rw [indicator_of_notMem hxn, indicator_of_notMem (show x ∉ {y | m ≤ u y} from hx.not_ge)]
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    let t := m - 1 / ((n : ℝ) + 1)
    have htm : t < m := sub_lt_self m (by positivity)
    have ht_not : t ∉ S := fun htS ↦ not_le.2 htm (csInf_le hS_bdd htS)
    have hlt_half : (∫ x in {x | u x ≤ t}, w x) < 1 / 2 := not_le.1 ht_not
    have hdisj : Disjoint {x | u x ≤ t} {x | t < u x} :=
      disjoint_left.2 fun x (hx1 : u x ≤ t) (hx2 : t < u x) ↦ hx1.not_gt hx2
    have hunion : {x | u x ≤ t} ∪ {x | t < u x} = univ := by
      ext x; simp [le_or_gt]
    have hsum : (∫ x in {x | u x ≤ t}, w x) + (∫ x in {x | t < u x}, w x) = 1 := by
      rw [← setIntegral_union hdisj (measurableSet_lt measurable_const hu_meas)
        hw_int.integrableOn hw_int.integrableOn, hunion, Measure.restrict_univ, hw_prob]
    linarith

private lemma bobkov_pos_part_sq_le_cont {d : ℕ}
    {g w : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsBoundedSmooth g)
    (hmed : (1 / 2 : ℝ) ≤ ∫ x in {x | g x ≤ 0}, w x)
    (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1)
    (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∫ x, max (g x) 0 ^ 2 * w x) ≤
      4096 * (∫ x, ‖x - x₀‖ ^ 2 * w x) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 * w x := by
  obtain ⟨Bg, hBg⟩ := hg.bounded
  obtain ⟨Bdg, hBdg⟩ := hg.bounded_fderiv
  have hBg_nn : 0 ≤ Bg := (norm_nonneg (g 0)).trans (hBg 0)
  let gp : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (g x) 0
  have hgp_cont : Continuous gp := hg.contDiff.continuous.max continuous_const
  have hgp_le (x : EuclideanSpace ℝ (Fin d)) : gp x ≤ Bg :=
    max_le ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBg x)) hBg_nn
  have hstep1 :
      (∫ x, gp x ^ 2 * w x) ≤
        64 * (∫ x, gp x * ‖fderiv ℝ g x‖ * w x) * (∫ x, ‖x - x₀‖ * w x) := by
    let v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun n x ↦ max (g x - 1 / ((n : ℝ) + 1)) 0 ^ 2
    let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun n x ↦ min 1 (max 0 (1 - ((n : ℝ) + 1) * g x))
    have hlim : Tendsto (fun n : ℕ ↦ ∫ x, v n x * w x) atTop (𝓝 (∫ x, gp x ^ 2 * w x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ Bg ^ 2 * w x)
        (Eventually.of_forall fun n ↦
          (((hg.contDiff.continuous.sub continuous_const).max continuous_const |>.pow 2).mul
            hw_cont).aestronglyMeasurable)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
          have hle : max (g x - 1 / ((n : ℝ) + 1)) 0 ≤ gp x :=
            max_le_max (sub_le_self _ (by positivity)) le_rfl
          exact mul_le_mul_of_nonneg_right
            ((pow_le_pow_left₀ (le_max_right _ _) hle 2).trans
              (pow_le_pow_left₀ (le_max_right _ _) (hgp_le x) 2))
            (hw_nn x))
        (hw_int.const_mul (Bg ^ 2)) (Eventually.of_forall fun x ↦ ?_)
      have ht1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ht2 : Tendsto (fun n : ℕ ↦ max (g x - 1 / ((n : ℝ) + 1)) 0 ^ 2 * w x) atTop
          (𝓝 (max (g x - 0) 0 ^ 2 * w x)) :=
        ((((tendsto_const_nhds.sub ht1).max tendsto_const_nhds).pow 2).mul tendsto_const_nhds)
      simpa [v, gp] using ht2
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hv_cd : ContDiff ℝ 1 (v n) :=
      contDiff_one_max_zero_sq.comp ((hg.contDiff.of_le (by simp)).sub contDiff_const)
    have hv_deriv_le (x : EuclideanSpace ℝ (Fin d)) :
        ‖fderiv ℝ (v n) x‖ ≤ 2 * gp x * ‖fderiv ℝ g x‖ := by
      have hd1 : HasFDerivAt (fun y ↦ g y - 1 / ((n : ℝ) + 1)) (fderiv ℝ g x) x :=
        ((hg.contDiff.differentiable (by simp) x).hasFDerivAt).sub_const _
      have hd2 : HasDerivAt (fun s : ℝ ↦ max s 0 ^ 2)
          (2 * max (g x - 1 / ((n : ℝ) + 1)) 0) (g x - 1 / ((n : ℝ) + 1)) :=
        hasDerivAt_max_zero_sq _
      have hdf : fderiv ℝ (v n) x =
          (2 * max (g x - 1 / ((n : ℝ) + 1)) 0) • fderiv ℝ g x := by
        change fderiv ℝ ((fun s : ℝ ↦ max s 0 ^ 2) ∘ fun y ↦ g y - 1 / ((n : ℝ) + 1)) x = _
        exact (hd2.comp_hasFDerivAt x hd1).fderiv
      rw [hdf, norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two (le_max_right _ _))]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (max_le_max (sub_le_self _ (by positivity)) le_rfl) zero_le_two
    have hφ_cont : Continuous (φ n) :=
      continuous_const.min (continuous_const.max
        (continuous_const.sub (continuous_const.mul hg.contDiff.continuous)))
    have hφ_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ φ n x :=
      le_min zero_le_one (le_max_left _ _)
    have hφ_le (x : EuclideanSpace ℝ (Fin d)) : φ n x ≤ 1 := min_le_left _ _
    have hsupp (x : EuclideanSpace ℝ (Fin d)) (hx : φ n x ≠ 0) : v n x = 0 := by
      have hpos : 0 < φ n x := lt_of_le_of_ne (hφ_nn x) hx.symm
      have hlt1 : 0 < 1 - ((n : ℝ) + 1) * g x := by
        dsimp only [φ] at hpos
        have := lt_of_lt_of_le hpos (min_le_right _ _)
        rcases le_or_gt (1 - ((n : ℝ) + 1) * g x) 0 with hle | hgt
        · rw [max_eq_left hle] at this; exact False.elim (lt_irrefl 0 this)
        · exact hgt
      have hgx : g x < 1 / ((n : ℝ) + 1) :=
        (lt_div_iff₀ (by positivity)).2 (by linarith)
      dsimp only [v]
      rw [max_eq_right (by linarith)]
      ring
    have h4 := logConcave_four_function_cont hv_cd (fun x ↦ sq_nonneg _)
      ⟨Bg ^ 2, fun x ↦ (pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (sub_le_self _ (by positivity)) le_rfl) 2).trans
        (pow_le_pow_left₀ (le_max_right _ _) (hgp_le x) 2)⟩
      ⟨2 * Bg * Bdg, fun x ↦ (hv_deriv_le x).trans (by
        have h1 : 2 * gp x ≤ 2 * Bg := by linarith [hgp_le x]
        exact mul_le_mul h1 (hBdg x) (norm_nonneg _) (by positivity))⟩
      hφ_cont hφ_le hsupp hw_cont hw_nn hw_int hw_prob hw_lc x₀
    have hφ_half : (1 / 2 : ℝ) ≤ ∫ x, max (φ n x) 0 * w x := by
      have hφ_int : Integrable (fun x ↦ max (φ n x) 0 * w x) volume :=
        hw_int.mono'
          ((hφ_cont.max continuous_const).aestronglyMeasurable.mul hw_cont.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hw_nn x))]
            exact mul_le_of_le_one_left (hw_nn x) (max_le (hφ_le x) zero_le_one))
      calc (1 / 2 : ℝ) ≤ ∫ x in {x | g x ≤ 0}, w x := hmed
        _ = ∫ x in {x | g x ≤ 0}, max (φ n x) 0 * w x :=
            setIntegral_congr_fun (measurableSet_le hg.contDiff.continuous.measurable
              measurable_const) fun x (hx : g x ≤ 0) ↦ by
              have h1 : 1 ≤ 1 - ((n : ℝ) + 1) * g x := by
                have : ((n : ℝ) + 1) * g x ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
                linarith
              have hφ1 : φ n x = 1 := by
                dsimp only [φ]
                rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]
              rw [hφ1, max_eq_left zero_le_one, one_mul]
        _ ≤ ∫ x, max (φ n x) 0 * w x :=
            setIntegral_le_integral hφ_int
              (Eventually.of_forall fun x ↦ mul_nonneg (le_max_right _ _) (hw_nn x))
    have hv_int_nn : 0 ≤ ∫ x, v n x * w x :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x)
    have hmom_nn : 0 ≤ ∫ x, ‖x - x₀‖ * w x :=
      integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (hw_nn x)
    have hdv_vn_int : Integrable (fun x ↦ ‖fderiv ℝ (v n) x‖ * w x) volume :=
      (hw_int.const_mul (2 * Bg * Bdg)).mono'
        ((hv_cd.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable.mul
          hw_cont.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw_nn x))]
          refine mul_le_mul_of_nonneg_right ((hv_deriv_le x).trans ?_) (hw_nn x)
          exact mul_le_mul (by linarith [hgp_le x]) (hBdg x) (norm_nonneg _) (by positivity))
    have hgp_dg_int : Integrable (fun x ↦ 2 * gp x * ‖fderiv ℝ g x‖ * w x) volume :=
      (hw_int.const_mul (2 * Bg * Bdg)).mono'
        (((continuous_const.mul hgp_cont).mul
          (hg.contDiff.continuous_fderiv (by simp)).norm).aestronglyMeasurable.mul
          hw_cont.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg
            (mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (norm_nonneg _)) (hw_nn x))]
          refine mul_le_mul_of_nonneg_right ?_ (hw_nn x)
          exact mul_le_mul (by linarith [hgp_le x]) (hBdg x) (norm_nonneg _) (by positivity))
    have hdv_le : (∫ x, ‖fderiv ℝ (v n) x‖ * w x) ≤
        2 * ∫ x, gp x * ‖fderiv ℝ g x‖ * w x := by
      calc (∫ x, ‖fderiv ℝ (v n) x‖ * w x)
          ≤ ∫ x, 2 * gp x * ‖fderiv ℝ g x‖ * w x :=
            integral_mono hdv_vn_int hgp_dg_int fun x ↦
              mul_le_mul_of_nonneg_right (hv_deriv_le x) (hw_nn x)
        _ = 2 * ∫ x, gp x * ‖fderiv ℝ g x‖ * w x := by
            rw [← integral_const_mul]
            congr 1 with x; ring
    have hhalf_mul : (1 / 2 : ℝ) * ∫ x, v n x * w x ≤
        16 * (2 * ∫ x, gp x * ‖fderiv ℝ g x‖ * w x) * (∫ x, ‖x - x₀‖ * w x) := by
      calc (1 / 2 : ℝ) * ∫ x, v n x * w x
          ≤ (∫ x, v n x * w x) * (∫ x, max (φ n x) 0 * w x) := by
            have := mul_le_mul_of_nonneg_left hφ_half hv_int_nn; linarith
        _ ≤ 16 * (∫ x, ‖fderiv ℝ (v n) x‖ * w x) * (∫ x, ‖x - x₀‖ * w x) := h4
        _ ≤ 16 * (2 * ∫ x, gp x * ‖fderiv ℝ g x‖ * w x) * (∫ x, ‖x - x₀‖ * w x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdv_le (by positivity)) hmom_nn
    linarith
  have ⟨hmom1_int, hmom2_int⟩ :=
    integrable_norm_sub_mul_of_logConcave hw_cont.measurable hw_nn hw_int hw_prob hw_lc x₀
  let M₁ := ∫ x, ‖x - x₀‖ * w x
  let σ := 64 * M₁
  have hgp2_int : Integrable (fun x ↦ gp x ^ 2 * w x) volume :=
    (hw_int.const_mul (Bg ^ 2)).mono'
      ((hgp_cont.pow 2).aestronglyMeasurable.mul hw_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (le_max_right _ _) (hgp_le x) 2) (hw_nn x))
  have hdg2_int : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2 * w x) volume :=
    (hw_int.const_mul (Bdg ^ 2)).mono'
      (((hg.contDiff.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable.mul
        hw_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hBdg x) 2) (hw_nn x))
  have hcross_int : Integrable (fun x ↦ σ * (gp x * ‖fderiv ℝ g x‖ * w x)) volume := by
    refine ((hw_int.const_mul (Bg * Bdg)).const_mul |σ|).mono'
      ((continuous_const.mul ((hgp_cont.mul
        (hg.contDiff.continuous_fderiv (by simp)).norm).mul hw_cont)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _)) (hw_nn x))]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hw_nn x)) (abs_nonneg σ)
    exact mul_le_mul (hgp_le x) (hBdg x) (norm_nonneg _) hBg_nn
  have hquad1 :
      σ * ∫ x, gp x * ‖fderiv ℝ g x‖ * w x ≤
        (1 / 2 : ℝ) * (∫ x, gp x ^ 2 * w x) +
          (σ ^ 2 / 2) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 * w x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hgp2_int.const_mul _) (hdg2_int.const_mul _)]
    refine integral_mono hcross_int ((hgp2_int.const_mul _).add (hdg2_int.const_mul _)) fun x ↦ ?_
    nlinarith [sq_nonneg (gp x - σ * ‖fderiv ℝ g x‖), hw_nn x]
  have hA_le : (∫ x, gp x ^ 2 * w x) ≤ 4096 * M₁ ^ 2 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 * w x := by
    have hrew : 64 * (∫ x, gp x * ‖fderiv ℝ g x‖ * w x) * M₁ =
        σ * ∫ x, gp x * ‖fderiv ℝ g x‖ * w x := by dsimp only [σ]; ring
    have hσ2 : σ ^ 2 = 4096 * M₁ ^ 2 := by dsimp only [σ]; ring
    linarith
  have hM₁_sq : M₁ ^ 2 ≤ ∫ x, ‖x - x₀‖ ^ 2 * w x := by
    have h0 : 0 ≤ ∫ x, (‖x - x₀‖ - M₁) ^ 2 * w x :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x)
    have hexp : (fun x ↦ (‖x - x₀‖ - M₁) ^ 2 * w x) =
        fun x ↦ (‖x - x₀‖ ^ 2 * w x - 2 * M₁ * (‖x - x₀‖ * w x)) + M₁ ^ 2 * w x := by
      funext x; ring
    have hdiff_int : Integrable
        (fun x ↦ ‖x - x₀‖ ^ 2 * w x - 2 * M₁ * (‖x - x₀‖ * w x)) volume :=
      hmom2_int.sub (hmom1_int.const_mul _)
    rw [hexp, integral_add hdiff_int (hw_int.const_mul _),
      integral_sub hmom2_int (hmom1_int.const_mul _), integral_const_mul, integral_const_mul,
      hw_prob] at h0
    dsimp only [M₁] at h0 ⊢
    linarith
  have hdg_nn : 0 ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 * w x :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x)
  exact hA_le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM₁_sq (by positivity)) hdg_nn)

private lemma bobkov_poincare_cont {d : ℕ}
    {u w : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedSmooth u)
    (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1)
    (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∫ x, (u x - ∫ y, u y * w y) ^ 2 * w x) ≤
      8192 * (∫ x, ‖x - x₀‖ ^ 2 * w x) * ∫ x, euclidGradNormSq u x * w x := by
  obtain ⟨Bu, hBu⟩ := hu.bounded
  have hBu_nn : 0 ≤ Bu := (norm_nonneg (u 0)).trans (hBu 0)
  have hu_abs (x : EuclideanSpace ℝ (Fin d)) : |u x| ≤ Bu := by
    simpa [Real.norm_eq_abs] using hBu x
  obtain ⟨m, hm_le, hm_ge⟩ :=
    exists_median_bounded_of_prob hu.contDiff.continuous.measurable hu_abs hw_nn hw_int hw_prob
  let gpos : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x - m
  let gneg : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m - u x
  have hgpos_bs : IsBoundedSmooth gpos := hu.sub (IsBoundedSmooth.const m)
  have hgneg_bs : IsBoundedSmooth gneg := (IsBoundedSmooth.const m).sub hu
  have hb_pos := bobkov_pos_part_sq_le_cont hgpos_bs
    (by simpa [gpos, sub_nonpos] using hm_le) hw_cont hw_nn hw_int hw_prob hw_lc x₀
  have hb_neg := bobkov_pos_part_sq_le_cont hgneg_bs
    (by simpa [gneg, sub_nonpos] using hm_ge) hw_cont hw_nn hw_int hw_prob hw_lc x₀
  have hfderiv_pos (x : EuclideanSpace ℝ (Fin d)) :
      ‖fderiv ℝ gpos x‖ ^ 2 = euclidGradNormSq u x := by
    have hd : fderiv ℝ gpos x = fderiv ℝ u x :=
      (((hu.contDiff.differentiable (by simp) x).hasFDerivAt).sub_const m).fderiv
    rw [hd, euclidGradNormSq_real_eq_norm_fderiv_sq]
  have hfderiv_neg (x : EuclideanSpace ℝ (Fin d)) :
      ‖fderiv ℝ gneg x‖ ^ 2 = euclidGradNormSq u x := by
    have hd : fderiv ℝ gneg x = -fderiv ℝ u x := by
      have h1 := ((hasFDerivAt_const m x).sub
        ((hu.contDiff.differentiable (by simp) x).hasFDerivAt)).fderiv
      change fderiv ℝ ((fun _ ↦ m) - u) x = -fderiv ℝ u x
      simpa only [zero_sub] using h1
    rw [hd, norm_neg, euclidGradNormSq_real_eq_norm_fderiv_sq]
  simp_rw [hfderiv_pos] at hb_pos
  simp_rw [hfderiv_neg] at hb_neg
  have hsplit_sq (x : EuclideanSpace ℝ (Fin d)) :
      (u x - m) ^ 2 = max (gpos x) 0 ^ 2 + max (gneg x) 0 ^ 2 := by
    dsimp only [gpos, gneg]
    rcases le_or_gt m (u x) with h | h
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
    · rw [max_eq_right (sub_nonpos.2 h.le), max_eq_left (sub_nonneg.2 h.le)]; ring
  have hint_pos : Integrable (fun x ↦ max (gpos x) 0 ^ 2 * w x) volume :=
    (hw_int.const_mul ((Bu + |m|) ^ 2)).mono'
      ((((hu.contDiff.continuous.sub continuous_const).max continuous_const).pow
        2).aestronglyMeasurable.mul hw_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
        dsimp only [gpos]
        have hle : max (u x - m) 0 ≤ Bu + |m| :=
          max_le (by linarith [(abs_le.1 (hu_abs x)).2, neg_abs_le m]) (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hle 2) (hw_nn x))
  have hint_neg : Integrable (fun x ↦ max (gneg x) 0 ^ 2 * w x) volume :=
    (hw_int.const_mul ((Bu + |m|) ^ 2)).mono'
      ((((continuous_const.sub hu.contDiff.continuous).max continuous_const).pow
        2).aestronglyMeasurable.mul hw_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
        dsimp only [gneg]
        have hle : max (m - u x) 0 ≤ Bu + |m| :=
          max_le (by linarith [(abs_le.1 (hu_abs x)).1, le_abs_self m]) (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hle 2) (hw_nn x))
  have hmed_sq : (∫ x, (u x - m) ^ 2 * w x) ≤
      8192 * (∫ x, ‖x - x₀‖ ^ 2 * w x) * ∫ x, euclidGradNormSq u x * w x := by
    have hfun : (fun x ↦ (u x - m) ^ 2 * w x) =
        fun x ↦ max (gpos x) 0 ^ 2 * w x + max (gneg x) 0 ^ 2 * w x := by
      funext x; rw [hsplit_sq x, add_mul]
    rw [hfun, integral_add hint_pos hint_neg]
    linarith
  let μ := ∫ y, u y * w y
  have hu_int : Integrable (fun x ↦ u x * w x) volume :=
    (hw_int.const_mul Bu).mono'
      (hu.contDiff.continuous.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hw_nn x)]
        exact mul_le_mul_of_nonneg_right (hBu x) (hw_nn x))
  have hu2_int : Integrable (fun x ↦ (u x - μ) ^ 2 * w x) volume :=
    (hw_int.const_mul ((Bu + |μ|) ^ 2)).mono'
      ((((hu.contDiff.continuous.sub continuous_const).pow 2)).aestronglyMeasurable.mul
        hw_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
        have hle : |u x - μ| ≤ Bu + |μ| :=
          (abs_sub _ _).trans (add_le_add (hu_abs x) le_rfl)
        rw [← sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle 2) (hw_nn x))
  have hmean_le : (∫ x, (u x - μ) ^ 2 * w x) ≤ ∫ x, (u x - m) ^ 2 * w x := by
    have hexp : (fun x ↦ (u x - m) ^ 2 * w x) =
        fun x ↦ ((u x - μ) ^ 2 * w x + 2 * (μ - m) * ((u x - μ) * w x)) + (μ - m) ^ 2 * w x := by
      funext x; ring
    have hlin_int : Integrable (fun x ↦ (u x - μ) * w x) volume := by
      have hf : (fun x ↦ (u x - μ) * w x) = fun x ↦ u x * w x - μ * w x := by funext x; ring
      rw [hf]; exact hu_int.sub (hw_int.const_mul μ)
    have hlin_zero : (∫ x, (u x - μ) * w x) = 0 := by
      have hf : (fun x ↦ (u x - μ) * w x) = fun x ↦ u x * w x - μ * w x := by funext x; ring
      rw [hf, integral_sub hu_int (hw_int.const_mul μ), integral_const_mul, hw_prob]
      dsimp only [μ]; ring
    have hsum_int : Integrable
        (fun x ↦ (u x - μ) ^ 2 * w x + 2 * (μ - m) * ((u x - μ) * w x)) volume :=
      hu2_int.add (hlin_int.const_mul _)
    rw [hexp, integral_add hsum_int (hw_int.const_mul _),
      integral_add hu2_int (hlin_int.const_mul _), integral_const_mul, integral_const_mul,
      hlin_zero, hw_prob]
    nlinarith [sq_nonneg (μ - m)]
  exact hmean_le.trans hmed_sq

/-! ### Section 2: Convolution regularization and Bobkov's Poincaré inequality -/

private lemma exists_smooth_logConcave_kernel (d : ℕ) :
    ∃ K₁ : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous K₁ ∧ (∀ z, 0 < K₁ z) ∧ (∃ M > 0, ∀ z, K₁ z ≤ M) ∧
        Integrable K₁ volume ∧ (∫ z, K₁ z = 1) ∧
        TauCeti.LogConcave (fun z ↦ ENNReal.ofReal (K₁ z)) ∧
        Integrable (fun z ↦ ‖z‖ ^ 2 * K₁ z) volume := by
  let G₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Real.exp (-∑ i : Fin d, |z i|)
  have hG₀_cont : Continuous G₀ := by
    unfold G₀
    refine Real.continuous_exp.comp (Continuous.neg ?_)
    have hsum_cont : ∀ s : Finset (Fin d),
        Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, |z i|) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (PiLp.continuous_apply 2 _ i).abs.add ih
    exact hsum_cont Finset.univ
  have hG₀_pos (z : EuclideanSpace ℝ (Fin d)) : 0 < G₀ z := Real.exp_pos _
  have hG₀_le1 (z : EuclideanSpace ℝ (Fin d)) : G₀ z ≤ 1 := by
    dsimp only [G₀]
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i)
  have hG₀_int : Integrable G₀ volume := by
    by_cases hd : d = 0
    · subst hd
      exact hG₀_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1d : Integrable (fun t : ℝ ↦ Real.exp (-|t|)) volume := by
      have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Iic 0) volume :=
        (integrableOn_exp_mul_Iic (a := 1) zero_lt_one 0).congr_fun
          (fun t ht ↦ by rw [abs_of_nonpos (mem_Iic.1 ht)]; ring_nf) measurableSet_Iic
      have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr_fun
          (fun t ht ↦ by rw [abs_of_pos (mem_Ioi.1 ht)]; ring_nf) measurableSet_Ioi
      have hunion : (Iic (0 : ℝ) ∪ Ioi 0 : Set ℝ) = univ := by ext t; simp
      rw [← integrableOn_univ, ← hunion]
      exact h1.union h2
    have hpi : Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-|y i|)) volume :=
      Integrable.fintype_prod fun _ ↦ h1d
    have heuc : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, Real.exp (-|z i|)) volume := by
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
      exact (hmp.integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).2 hpi
    refine heuc.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [G₀]
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hG₀_lc : TauCeti.LogConcave (fun z ↦ ENNReal.ofReal (G₀ z)) := by
    refine TauCeti.logConcave_def.2 fun x y a b ha hb hab ↦ ?_
    rw [ENNReal.ofReal_rpow_of_pos (hG₀_pos x), ENNReal.ofReal_rpow_of_pos (hG₀_pos y),
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hG₀_pos x) a).le]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [G₀]
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsum : ∑ i : Fin d, |(a • x + b • y) i| ≤
        a * (∑ i : Fin d, |x i|) + b * (∑ i : Fin d, |y i|) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  let Z := ∫ z, G₀ z
  have hZ_pos : 0 < Z := by
    let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    have hpos_ball : 0 < volume.real B₁ :=
      ENNReal.toReal_pos
        ((Metric.isOpen_ball.measure_pos volume
          (Metric.nonempty_ball.2 zero_lt_one)).trans_le
          (measure_mono Metric.ball_subset_closedBall)).ne'
        measure_closedBall_lt_top.ne
    have hlow : ∀ z ∈ B₁, Real.exp (-(d : ℝ)) ≤ G₀ z := by
      intro z hz
      have hzn : ‖z‖ ≤ 1 := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hz
      dsimp only [G₀]
      refine Real.exp_le_exp.2 ?_
      have hsum : ∑ i : Fin d, |z i| ≤ (d : ℝ) := calc
        ∑ i : Fin d, |z i| ≤ ∑ _ : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦
              (show |z i| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i).trans hzn
        _ = (d : ℝ) := by simp
      linarith
    calc 0 < Real.exp (-(d : ℝ)) * volume.real B₁ := by positivity
      _ = ∫ _ in B₁, Real.exp (-(d : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in B₁, G₀ z :=
            setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
              hG₀_int.integrableOn measurableSet_closedBall hlow
      _ ≤ Z := setIntegral_le_integral hG₀_int (Eventually.of_forall fun z ↦ (hG₀_pos z).le)
  let K₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Z⁻¹ * G₀ z
  have hK₁_cont : Continuous K₁ := continuous_const.mul hG₀_cont
  have hK₁_pos (z : EuclideanSpace ℝ (Fin d)) : 0 < K₁ z :=
    mul_pos (inv_pos.2 hZ_pos) (hG₀_pos z)
  have hK₁_int : Integrable K₁ volume := hG₀_int.const_mul Z⁻¹
  have hK₁_prob : ∫ z, K₁ z = 1 := by
    dsimp only [K₁, Z]; rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']
  have hK₁_lc : TauCeti.LogConcave (fun z ↦ ENNReal.ofReal (K₁ z)) :=
    logConcave_mul_const hG₀_lc (inv_nonneg.2 hZ_pos.le)
  refine ⟨K₁, hK₁_cont, hK₁_pos,
    ⟨Z⁻¹, inv_pos.2 hZ_pos, fun z ↦ mul_le_of_le_one_right (inv_nonneg.2 hZ_pos.le) (hG₀_le1 z)⟩,
    hK₁_int, hK₁_prob, hK₁_lc,
    integrable_sq_norm_mul_of_logConcave hK₁_cont.measurable (fun z ↦ (hK₁_pos z).le)
      hK₁_int hK₁_prob hK₁_lc⟩

private def approxScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def approxDensity {d : ℕ} (K₁ w : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, w (x - approxScale n • z) * K₁ z

private lemma approxDensity_props {d : ℕ}
    {K₁ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁_cont : Continuous K₁) (hK₁_pos : ∀ z, 0 < K₁ z)
    {MK : ℝ} (hK₁_bdd : ∀ z, K₁ z ≤ MK)
    (hK₁_int : Integrable K₁ volume) (hK₁_prob : ∫ z, K₁ z = 1)
    (hK₁_lc : TauCeti.LogConcave (fun z ↦ ENNReal.ofReal (K₁ z)))
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1) (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x)))
    (n : ℕ) :
    Continuous (approxDensity K₁ w n) ∧
    (∀ x, 0 ≤ approxDensity K₁ w n x) ∧
    Integrable (approxDensity K₁ w n) volume ∧
    (∫ x, approxDensity K₁ w n x = 1) ∧
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (approxDensity K₁ w n x)) ∧
    (∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable g →
      Integrable (fun z ↦ (∫ y, |g (y + approxScale n • z)| * w y) * K₁ z) volume →
      (∀ z, Integrable (fun y ↦ g (y + approxScale n • z) * w y) volume) →
      (∫ x, g x * approxDensity K₁ w n x) =
        ∫ z, (∫ y, g (y + approxScale n • z) * w y) * K₁ z) := by
  let ε := approxScale n
  have hε_pos : 0 < ε := by dsimp only [ε, approxScale]; positivity
  have hεn : ε ≠ 0 := hε_pos.ne'
  let Kε : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ (ε ^ d)⁻¹ * K₁ (ε⁻¹ • u)
  have hKε_cont : Continuous Kε :=
    continuous_const.mul (hK₁_cont.comp (continuous_id.const_smul ε⁻¹))
  have hwn_conv_eq (x : EuclideanSpace ℝ (Fin d)) :
      approxDensity K₁ w n x = ∫ y, w y * Kε (x - y) := by
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ w (x - u) * K₁ (ε⁻¹ • u)
    have hsmul : (∫ z, F (ε • z)) = (ε ^ d)⁻¹ * ∫ u, F u := by
      have hmap := (Homeomorph.smul (Units.mk0 ε hεn) :
        EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)).toMeasurableEquiv.measurableEmbedding
      have h1 := hmap.integral_map F (μ := volume)
      change (∫ u, F u ∂Measure.map (ε • ·) volume) = ∫ z, F (ε • z) at h1
      rw [Measure.map_addHaar_smul volume hεn, finrank_euclideanSpace_fin,
        integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos (inv_pos.2 (pow_pos hε_pos d)), smul_eq_mul] at h1
      exact h1.symm
    have hF_z (z : EuclideanSpace ℝ (Fin d)) : F (ε • z) = w (x - ε • z) * K₁ z := by
      dsimp only [F]; rw [inv_smul_smul₀ hεn]
    simp_rw [hF_z] at hsmul
    dsimp only [approxDensity, Kε, ε]
    rw [hsmul, ← integral_sub_left_eq_self F volume x, ← integral_const_mul]
    congr 1 with y
    dsimp only [F]; rw [sub_sub_cancel]; ring
  have hwn_cont : Continuous (approxDensity K₁ w n) := by
    rw [show approxDensity K₁ w n = fun x ↦ ∫ y, w y * Kε (x - y) from funext hwn_conv_eq]
    refine continuous_of_dominated
      (fun x ↦ hw_meas.aestronglyMeasurable.mul
        (hKε_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun y ↦ ?_)
      (hw_int.const_mul ((ε ^ d)⁻¹ * MK))
      (Eventually.of_forall fun y ↦ ?_)
    · dsimp only [Kε]
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn y)
        (mul_nonneg (inv_nonneg.2 (pow_nonneg hε_pos.le d)) (hK₁_pos _).le))]
      calc w y * ((ε ^ d)⁻¹ * K₁ (ε⁻¹ • (x - y)))
          ≤ w y * ((ε ^ d)⁻¹ * MK) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hK₁_bdd _) (inv_nonneg.2 (pow_nonneg hε_pos.le d)))
              (hw_nn y)
        _ = (ε ^ d)⁻¹ * MK * w y := by ring
    · exact continuous_const.mul (hKε_cont.comp (continuous_id.sub continuous_const))
  have hwn_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ approxDensity K₁ w n x :=
    integral_nonneg fun z ↦ mul_nonneg (hw_nn _) (hK₁_pos z).le
  have hfubini {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g)
      (hB : Integrable (fun z ↦ (∫ y, |g (y + ε • z)| * w y) * K₁ z) volume)
      (hy_int : ∀ z, Integrable (fun y ↦ g (y + ε • z) * w y) volume) :
      Integrable (fun x ↦ g x * approxDensity K₁ w n x) volume ∧
        (∫ x, g x * approxDensity K₁ w n x) = ∫ z, (∫ y, g (y + ε • z) * w y) * K₁ z := by
    have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g p.1 * (w (p.1 - ε • p.2) * K₁ p.2)) :=
      (hg_meas.comp measurable_fst).mul
        ((hw_meas.comp (measurable_fst.sub (continuous_snd.const_smul ε).measurable)).mul
          (hK₁_cont.measurable.comp measurable_snd))
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g p.1 * (w (p.1 - ε • p.2) * K₁ p.2)) (volume.prod volume) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm.aemeasurable]
      refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) hB.hasFiniteIntegral
      have hx_shift : (∫⁻ x, ‖g x * (w (x - ε • z) * K₁ z)‖ₑ) =
          (∫⁻ y, ‖g (y + ε • z) * w y‖ₑ) * ‖K₁ z‖ₑ := by
        have h1 : (∫⁻ x, ‖g x * (w (x - ε • z) * K₁ z)‖ₑ) =
            ∫⁻ x, ‖g ((x - ε • z) + ε • z) * (w (x - ε • z) * K₁ z)‖ₑ :=
          lintegral_congr fun x ↦ by rw [sub_add_cancel]
        have hm_yw : Measurable (fun y ↦ ‖g (y + ε • z) * w y‖ₑ) :=
          ((hg_meas.comp (measurable_id.add measurable_const)).mul hw_meas).eNorm
        rw [h1, lintegral_sub_right_eq_self (fun y ↦ ‖g (y + ε • z) * (w y * K₁ z)‖ₑ) (ε • z),
          ← lintegral_mul_const ‖K₁ z‖ₑ hm_yw]
        exact lintegral_congr fun y ↦ by simp only [← eNorm_mul, mul_assoc]
      rw [hx_shift]
      have hy_norm : (∫⁻ y, ‖g (y + ε • z) * w y‖ₑ) =
          ENNReal.ofReal (∫ y, |g (y + ε • z)| * w y) := by
        have habs_int : Integrable (fun y ↦ |g (y + ε • z)| * w y) volume :=
          (hy_int z).abs.congr (Eventually.of_forall fun y ↦ by
            simp [abs_mul, abs_of_nonneg (hw_nn y)])
        rw [ofReal_integral_eq_lintegral_ofReal habs_int
          (Eventually.of_forall fun y ↦ mul_nonneg (abs_nonneg _) (hw_nn y))]
        refine lintegral_congr fun y ↦ ?_
        simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw_nn y)]
      rw [hy_norm, Real.eNorm_eq_ofReal (hK₁_pos z).le,
        ← ENNReal.ofReal_mul (integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (hw_nn y)),
        Real.eNorm_eq_ofReal (mul_nonneg
          (integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (hw_nn y)) (hK₁_pos z).le)]
    have hinner_eq (x : EuclideanSpace ℝ (Fin d)) :
        g x * approxDensity K₁ w n x = ∫ z, g x * (w (x - ε • z) * K₁ z) := by
      dsimp only [approxDensity, ε]; rw [← integral_const_mul]
    refine ⟨(hprod_int.integral_prod_left).congr
      (Eventually.of_forall fun x ↦ (hinner_eq x).symm), ?_⟩
    simp_rw [hinner_eq]
    rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
    congr 1 with z
    have h1 : (∫ x, g x * (w (x - ε • z) * K₁ z)) =
        (∫ x, g x * w (x - ε • z)) * K₁ z := by
      rw [← integral_mul_const]; congr 1 with x; ring
    rw [h1, ← integral_add_right_eq_self (fun y ↦ g (y + ε • z) * w y) (-(ε • z))]
    congr 2 with x
    simp [sub_eq_add_neg]
  have h1_B : Integrable (fun z ↦ (∫ y, |(1 : ℝ)| * w y) * K₁ z) volume := by
    simpa [hw_prob] using hK₁_int
  have h1_y : ∀ z : EuclideanSpace ℝ (Fin d), Integrable (fun y ↦ (1 : ℝ) * w y) volume :=
    fun _ ↦ by simpa using hw_int
  obtain ⟨hint1, heq1⟩ := hfubini (g := fun _ ↦ (1 : ℝ)) measurable_const h1_B h1_y
  have hwn_int : Integrable (approxDensity K₁ w n) volume := by simpa using hint1
  have hwn_prob : ∫ x, approxDensity K₁ w n x = 1 := by
    simpa [hw_prob, hK₁_prob] using heq1
  have hwn_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (approxDensity K₁ w n x)) := by
    rw [show (fun x ↦ ENNReal.ofReal (approxDensity K₁ w n x)) =
      fun x ↦ ENNReal.ofReal (∫ y, w y * Kε (x - y)) from
        funext fun x ↦ congrArg ENNReal.ofReal (hwn_conv_eq x)]
    have hKε_lc : TauCeti.LogConcave (fun u ↦ ENNReal.ofReal (Kε u)) := by
      let lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
        { toFun := fun u ↦ ε⁻¹ • u
          map_add' := fun x y ↦ smul_add _ x y
          map_smul' := fun c x ↦ smul_comm _ c x }
      have h1 : TauCeti.LogConcave (fun u ↦ ENNReal.ofReal (K₁ (lin u))) := by
        simpa using logConcave_comp_affine hK₁_lc 0 lin
      exact logConcave_mul_const h1 (inv_nonneg.2 (pow_nonneg hε_pos.le d))
    refine logConcave_convolution_mul hw_meas hKε_cont.measurable
      hw_nn (fun u ↦ mul_nonneg (inv_nonneg.2 (pow_nonneg hε_pos.le d)) (hK₁_pos _).le)
      hw_lc hKε_lc fun x ↦ ?_
    refine (hw_int.const_mul ((ε ^ d)⁻¹ * MK)).mono'
      (hw_meas.aestronglyMeasurable.mul
        (hKε_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Kε]
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn y)
      (mul_nonneg (inv_nonneg.2 (pow_nonneg hε_pos.le d)) (hK₁_pos _).le))]
    calc w y * ((ε ^ d)⁻¹ * K₁ (ε⁻¹ • (x - y)))
        ≤ w y * ((ε ^ d)⁻¹ * MK) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hK₁_bdd _) (inv_nonneg.2 (pow_nonneg hε_pos.le d)))
            (hw_nn y)
      _ = (ε ^ d)⁻¹ * MK * w y := by ring
  exact ⟨hwn_cont, hwn_nn, hwn_int, hwn_prob, hwn_lc,
    fun hg hB hy ↦ (hfubini hg hB hy).2⟩

private lemma approxDensity_tendsto_bdd {d : ℕ}
    {K₁ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁_cont : Continuous K₁) (hK₁_pos : ∀ z, 0 < K₁ z)
    (hK₁_int : Integrable K₁ volume) (hK₁_prob : ∫ z, K₁ z = 1)
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1)
    (hfub : ∀ (n : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable g →
      Integrable (fun z ↦ (∫ y, |g (y + approxScale n • z)| * w y) * K₁ z) volume →
      (∀ z, Integrable (fun y ↦ g (y + approxScale n • z) * w y) volume) →
      (∫ x, g x * approxDensity K₁ w n x) = ∫ z, (∫ y, g (y + approxScale n • z) * w y) * K₁ z)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ x, |g x| ≤ M) :
    Tendsto (fun n ↦ ∫ x, g x * approxDensity K₁ w n x) atTop (𝓝 (∫ x, g x * w x)) := by
  obtain ⟨Mg, hMg⟩ := hg_bdd
  have hε_lim : Tendsto approxScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hy_int (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun y ↦ g (y + approxScale n • z) * w y) volume :=
    (hw_int.const_mul Mg).mono'
      ((hg_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul
        hw_meas.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hw_nn y)]
        exact mul_le_mul_of_nonneg_right (hMg _) (hw_nn y))
  have hB_int (n : ℕ) :
      Integrable (fun z ↦ (∫ y, |g (y + approxScale n • z)| * w y) * K₁ z) volume := by
    have hm_inner : Measurable (fun z ↦ ∫ y, |g (y + approxScale n • z)| * w y) :=
      (((hg_cont.abs.comp (continuous_snd.add
        (continuous_fst.const_smul (approxScale n)))).measurable.mul
        (hw_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
    refine (hK₁_int.const_mul Mg).mono'
      (hm_inner.aestronglyMeasurable.mul hK₁_cont.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg
      (integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (hw_nn y)) (hK₁_pos z).le)]
    refine mul_le_mul_of_nonneg_right ?_ (hK₁_pos z).le
    have habs_int : Integrable (fun y ↦ |g (y + approxScale n • z)| * w y) volume :=
      (hy_int n z).abs.congr (Eventually.of_forall fun y ↦ by
        simp [abs_mul, abs_of_nonneg (hw_nn y)])
    calc (∫ y, |g (y + approxScale n • z)| * w y)
        ≤ ∫ y, Mg * w y :=
          integral_mono habs_int (hw_int.const_mul Mg)
            fun y ↦ mul_le_mul_of_nonneg_right (hMg _) (hw_nn y)
      _ = Mg := by rw [integral_const_mul, hw_prob, mul_one]
  have hrew (n : ℕ) :
      (∫ x, g x * approxDensity K₁ w n x) = ∫ z, (∫ y, g (y + approxScale n • z) * w y) * K₁ z :=
    hfub n hg_cont.measurable (hB_int n) (hy_int n)
  simp_rw [hrew]
  have hgoal : ∫ x, g x * w x = ∫ z, (∫ y, g y * w y) * K₁ z := by
    rw [integral_const_mul, hK₁_prob, mul_one]
  rw [hgoal]
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ Mg * K₁ z)
    (Eventually.of_forall fun n ↦ by
      have hm_in : Measurable (fun z ↦ ∫ y, g (y + approxScale n • z) * w y) :=
        (((hg_cont.comp (continuous_snd.add
          (continuous_fst.const_smul (approxScale n)))).measurable.mul
          (hw_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
      exact hm_in.aestronglyMeasurable.mul hK₁_cont.aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hK₁_pos z).le]
      refine mul_le_mul_of_nonneg_right ?_ (hK₁_pos z).le
      calc ‖∫ y, g (y + approxScale n • z) * w y‖
          ≤ ∫ y, ‖g (y + approxScale n • z) * w y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, Mg * w y :=
            integral_mono (hy_int n z).norm (hw_int.const_mul Mg) fun y ↦ by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hw_nn y)]
              exact mul_le_mul_of_nonneg_right (hMg _) (hw_nn y)
        _ = Mg := by rw [integral_const_mul, hw_prob, mul_one])
    (hK₁_int.const_mul Mg) (Eventually.of_forall fun z ↦ ?_)
  refine Tendsto.mul ?_ tendsto_const_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ Mg * w y)
    (Eventually.of_forall fun n ↦ (hy_int n z).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hw_nn y)]
      exact mul_le_mul_of_nonneg_right (hMg _) (hw_nn y))
    (hw_int.const_mul Mg) (Eventually.of_forall fun y ↦ ?_)
  have ht : Tendsto (fun n ↦ y + approxScale n • z) atTop (𝓝 y) := by
    simpa using tendsto_const_nhds.add (hε_lim.smul_const z)
  exact (hg_cont.continuousAt.tendsto.comp ht).mul tendsto_const_nhds

private lemma approxDensity_tendsto_mom1 {d : ℕ}
    {K₁ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁_cont : Continuous K₁) (hK₁_pos : ∀ z, 0 < K₁ z)
    (hK₁_int : Integrable K₁ volume) (hK₁_prob : ∫ z, K₁ z = 1)
    (hK₁_mom1 : Integrable (fun z ↦ ‖z‖ * K₁ z) volume)
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1) (x₀ : EuclideanSpace ℝ (Fin d))
    (hmom1_w : Integrable (fun x ↦ ‖x - x₀‖ * w x) volume)
    (hfub : ∀ (n : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable g →
      Integrable (fun z ↦ (∫ y, |g (y + approxScale n • z)| * w y) * K₁ z) volume →
      (∀ z, Integrable (fun y ↦ g (y + approxScale n • z) * w y) volume) →
      (∫ x, g x * approxDensity K₁ w n x) = ∫ z, (∫ y, g (y + approxScale n • z) * w y) * K₁ z) :
    Tendsto (fun n ↦ ∫ x, ‖x - x₀‖ * approxDensity K₁ w n x) atTop (𝓝 (∫ x, ‖x - x₀‖ * w x)) := by
  let Mw1 := ∫ y, ‖y - x₀‖ * w y
  have hε_pos (n : ℕ) : 0 < approxScale n := by dsimp only [approxScale]; positivity
  have hε_le1 (n : ℕ) : approxScale n ≤ 1 := by
    dsimp only [approxScale]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hε_lim : Tendsto approxScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hy1 (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun y ↦ ‖y + approxScale n • z - x₀‖ * w y) volume := by
    refine (hmom1_w.add (hw_int.const_mul ‖z‖)).mono'
      (((continuous_id.add continuous_const).sub continuous_const).norm.aestronglyMeasurable.mul
        hw_meas.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw_nn y))]
    have htri : ‖y + approxScale n • z - x₀‖ ≤ ‖y - x₀‖ + ‖z‖ := by
      calc ‖y + approxScale n • z - x₀‖ = ‖(y - x₀) + approxScale n • z‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖approxScale n • z‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + approxScale n * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg (hε_pos n).le]
        _ ≤ ‖y - x₀‖ + 1 * ‖z‖ := by gcongr; exact hε_le1 n
        _ = ‖y - x₀‖ + ‖z‖ := by ring
    nlinarith [hw_nn y]
  have hle_in1 (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
      (∫ y, ‖y + approxScale n • z - x₀‖ * w y) ≤ Mw1 + ‖z‖ := by
    calc (∫ y, ‖y + approxScale n • z - x₀‖ * w y)
        ≤ ∫ y, (‖y - x₀‖ * w y + ‖z‖ * w y) :=
          integral_mono (hy1 n z) (hmom1_w.add (hw_int.const_mul ‖z‖)) fun y ↦ by
            rw [← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ (hw_nn y)
            calc ‖y + approxScale n • z - x₀‖ = ‖(y - x₀) + approxScale n • z‖ := by congr 1; abel
              _ ≤ ‖y - x₀‖ + approxScale n * ‖z‖ :=
                  (norm_add_le _ _).trans_eq
                    (by rw [norm_smul, Real.norm_of_nonneg (hε_pos n).le])
              _ ≤ ‖y - x₀‖ + 1 * ‖z‖ := by gcongr; exact hε_le1 n
              _ = ‖y - x₀‖ + ‖z‖ := by ring
      _ = Mw1 + ‖z‖ := by
          rw [integral_add hmom1_w (hw_int.const_mul ‖z‖), integral_const_mul, hw_prob, mul_one]
  have hB1 (n : ℕ) :
      Integrable (fun z ↦ (∫ y, |‖y + approxScale n • z - x₀‖| * w y) * K₁ z) volume := by
    have hm_in : Measurable (fun z ↦ ∫ y, |‖y + approxScale n • z - x₀‖| * w y) :=
      ((((continuous_snd.add (continuous_fst.const_smul (approxScale n))).sub
        continuous_const).norm.abs.measurable.mul
        (hw_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
    refine ((hK₁_int.const_mul Mw1).add hK₁_mom1).mono'
      (hm_in.aestronglyMeasurable.mul hK₁_cont.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply]
    simp_rw [abs_of_nonneg (norm_nonneg _)]
    rw [Real.norm_of_nonneg (mul_nonneg
      (integral_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (hw_nn y)) (hK₁_pos z).le)]
    calc (∫ y, ‖y + approxScale n • z - x₀‖ * w y) * K₁ z
        ≤ (Mw1 + ‖z‖) * K₁ z := mul_le_mul_of_nonneg_right (hle_in1 n z) (hK₁_pos z).le
      _ = Mw1 * K₁ z + ‖z‖ * K₁ z := by ring
  have hrew (n : ℕ) :
      (∫ x, ‖x - x₀‖ * approxDensity K₁ w n x) =
        ∫ z, (∫ y, ‖y + approxScale n • z - x₀‖ * w y) * K₁ z :=
    hfub n (continuous_id.sub continuous_const).norm.measurable (hB1 n) (hy1 n)
  simp_rw [hrew]
  have hgoal : Mw1 = ∫ z, Mw1 * K₁ z := by rw [integral_const_mul, hK₁_prob, mul_one]
  change Tendsto _ atTop (𝓝 Mw1)
  rw [hgoal]
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ Mw1 * K₁ z + ‖z‖ * K₁ z)
    (Eventually.of_forall fun n ↦ by
      have hm_in : Measurable (fun z ↦ ∫ y, ‖y + approxScale n • z - x₀‖ * w y) :=
        ((((continuous_snd.add (continuous_fst.const_smul (approxScale n))).sub
          continuous_const).norm.measurable.mul
          (hw_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
      exact hm_in.aestronglyMeasurable.mul hK₁_cont.aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg
        (integral_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (hw_nn y)) (hK₁_pos z).le)]
      calc (∫ y, ‖y + approxScale n • z - x₀‖ * w y) * K₁ z
          ≤ (Mw1 + ‖z‖) * K₁ z := mul_le_mul_of_nonneg_right (hle_in1 n z) (hK₁_pos z).le
        _ = Mw1 * K₁ z + ‖z‖ * K₁ z := by ring)
    ((hK₁_int.const_mul Mw1).add hK₁_mom1) (Eventually.of_forall fun z ↦ ?_)
  refine Tendsto.mul ?_ tendsto_const_nhds
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ ‖y - x₀‖ * w y + ‖z‖ * w y)
    (Eventually.of_forall fun n ↦ (hy1 n z).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw_nn y)), ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hw_nn y)
      calc ‖y + approxScale n • z - x₀‖ = ‖(y - x₀) + approxScale n • z‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + approxScale n * ‖z‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (hε_pos n).le])
        _ ≤ ‖y - x₀‖ + 1 * ‖z‖ := by gcongr; exact hε_le1 n
        _ = ‖y - x₀‖ + ‖z‖ := by ring)
    (hmom1_w.add (hw_int.const_mul ‖z‖)) (Eventually.of_forall fun y ↦ ?_)
  have ht : Tendsto (fun n ↦ ‖y + approxScale n • z - x₀‖) atTop (𝓝 ‖y - x₀‖) := by
    have h1 : Tendsto (fun n ↦ y + approxScale n • z - x₀) atTop (𝓝 (y - x₀)) := by
      simpa using (tendsto_const_nhds.add (hε_lim.smul_const z)).sub tendsto_const_nhds
    exact continuous_norm.continuousAt.tendsto.comp h1
  exact ht.mul tendsto_const_nhds

private lemma approxDensity_tendsto_mom2 {d : ℕ}
    {K₁ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₁_cont : Continuous K₁) (hK₁_pos : ∀ z, 0 < K₁ z)
    (hK₁_int : Integrable K₁ volume) (hK₁_prob : ∫ z, K₁ z = 1)
    (hK₁_sq : Integrable (fun z ↦ ‖z‖ ^ 2 * K₁ z) volume)
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1) (x₀ : EuclideanSpace ℝ (Fin d))
    (hmom2_w : Integrable (fun x ↦ ‖x - x₀‖ ^ 2 * w x) volume)
    (hfub : ∀ (n : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable g →
      Integrable (fun z ↦ (∫ y, |g (y + approxScale n • z)| * w y) * K₁ z) volume →
      (∀ z, Integrable (fun y ↦ g (y + approxScale n • z) * w y) volume) →
      (∫ x, g x * approxDensity K₁ w n x) = ∫ z, (∫ y, g (y + approxScale n • z) * w y) * K₁ z) :
    Tendsto (fun n ↦ ∫ x, ‖x - x₀‖ ^ 2 * approxDensity K₁ w n x) atTop
      (𝓝 (∫ x, ‖x - x₀‖ ^ 2 * w x)) := by
  let Mw2 := ∫ y, ‖y - x₀‖ ^ 2 * w y
  have hε_pos (n : ℕ) : 0 < approxScale n := by dsimp only [approxScale]; positivity
  have hε_le1 (n : ℕ) : approxScale n ≤ 1 := by
    dsimp only [approxScale]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hε_lim : Tendsto approxScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htri2 (n : ℕ) (y z : EuclideanSpace ℝ (Fin d)) :
      ‖y + approxScale n • z - x₀‖ ^ 2 ≤ 2 * ‖y - x₀‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
    have h1 : ‖y + approxScale n • z - x₀‖ ≤ ‖y - x₀‖ + ‖z‖ := by
      calc ‖y + approxScale n • z - x₀‖ = ‖(y - x₀) + approxScale n • z‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + approxScale n * ‖z‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (hε_pos n).le])
        _ ≤ ‖y - x₀‖ + 1 * ‖z‖ := by gcongr; exact hε_le1 n
        _ = ‖y - x₀‖ + ‖z‖ := by ring
    nlinarith [sq_nonneg (‖y - x₀‖ - ‖z‖), norm_nonneg (y + approxScale n • z - x₀)]
  have hy2 (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun y ↦ ‖y + approxScale n • z - x₀‖ ^ 2 * w y) volume := by
    refine ((hmom2_w.const_mul 2).add (hw_int.const_mul (2 * ‖z‖ ^ 2))).mono'
      ((((continuous_id.add continuous_const).sub
        continuous_const).norm.pow 2).aestronglyMeasurable.mul hw_meas.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn y))]
    nlinarith [htri2 n y z, hw_nn y]
  have hle_in2 (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
      (∫ y, ‖y + approxScale n • z - x₀‖ ^ 2 * w y) ≤ 2 * Mw2 + 2 * ‖z‖ ^ 2 := by
    calc (∫ y, ‖y + approxScale n • z - x₀‖ ^ 2 * w y)
        ≤ ∫ y, (2 * (‖y - x₀‖ ^ 2 * w y) + 2 * ‖z‖ ^ 2 * w y) :=
          integral_mono (hy2 n z)
            ((hmom2_w.const_mul 2).add (hw_int.const_mul (2 * ‖z‖ ^ 2)))
            fun y ↦ by nlinarith [htri2 n y z, hw_nn y]
      _ = 2 * Mw2 + 2 * ‖z‖ ^ 2 := by
          rw [integral_add (hmom2_w.const_mul 2) (hw_int.const_mul (2 * ‖z‖ ^ 2)),
            integral_const_mul, integral_const_mul, hw_prob, mul_one]
  have hB2 (n : ℕ) :
      Integrable (fun z ↦ (∫ y, |‖y + approxScale n • z - x₀‖ ^ 2| * w y) * K₁ z) volume := by
    have hm_in : Measurable (fun z ↦ ∫ y, |‖y + approxScale n • z - x₀‖ ^ 2| * w y) :=
      (((((continuous_snd.add (continuous_fst.const_smul (approxScale n))).sub
        continuous_const).norm.pow 2).abs.measurable.mul
        (hw_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
    refine ((hK₁_int.const_mul (2 * Mw2)).add (hK₁_sq.const_mul 2)).mono'
      (hm_in.aestronglyMeasurable.mul hK₁_cont.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply]
    have habs_eq : (∫ y, |‖y + approxScale n • z - x₀‖ ^ 2| * w y) =
        ∫ y, ‖y + approxScale n • z - x₀‖ ^ 2 * w y :=
      integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [abs_of_nonneg (sq_nonneg _)])
    rw [habs_eq, Real.norm_of_nonneg (mul_nonneg
      (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hw_nn y)) (hK₁_pos z).le)]
    calc (∫ y, ‖y + approxScale n • z - x₀‖ ^ 2 * w y) * K₁ z
        ≤ (2 * Mw2 + 2 * ‖z‖ ^ 2) * K₁ z :=
          mul_le_mul_of_nonneg_right (hle_in2 n z) (hK₁_pos z).le
      _ = 2 * Mw2 * K₁ z + 2 * (‖z‖ ^ 2 * K₁ z) := by ring
  have hrew (n : ℕ) :
      (∫ x, ‖x - x₀‖ ^ 2 * approxDensity K₁ w n x) =
        ∫ z, (∫ y, ‖y + approxScale n • z - x₀‖ ^ 2 * w y) * K₁ z :=
    hfub n ((continuous_id.sub continuous_const).norm.pow 2).measurable (hB2 n) (hy2 n)
  simp_rw [hrew]
  have hgoal : Mw2 = ∫ z, Mw2 * K₁ z := by rw [integral_const_mul, hK₁_prob, mul_one]
  change Tendsto _ atTop (𝓝 Mw2)
  rw [hgoal]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ 2 * Mw2 * K₁ z + 2 * (‖z‖ ^ 2 * K₁ z))
    (Eventually.of_forall fun n ↦ by
      have hm_in : Measurable (fun z ↦ ∫ y, ‖y + approxScale n • z - x₀‖ ^ 2 * w y) :=
        (((((continuous_snd.add (continuous_fst.const_smul (approxScale n))).sub
          continuous_const).norm.pow 2).measurable.mul
          (hw_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
      exact hm_in.aestronglyMeasurable.mul hK₁_cont.aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg
        (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hw_nn y)) (hK₁_pos z).le)]
      calc (∫ y, ‖y + approxScale n • z - x₀‖ ^ 2 * w y) * K₁ z
          ≤ (2 * Mw2 + 2 * ‖z‖ ^ 2) * K₁ z :=
            mul_le_mul_of_nonneg_right (hle_in2 n z) (hK₁_pos z).le
        _ = 2 * Mw2 * K₁ z + 2 * (‖z‖ ^ 2 * K₁ z) := by ring)
    ((hK₁_int.const_mul (2 * Mw2)).add (hK₁_sq.const_mul 2)) (Eventually.of_forall fun z ↦ ?_)
  refine Tendsto.mul ?_ tendsto_const_nhds
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ 2 * (‖y - x₀‖ ^ 2 * w y) + 2 * ‖z‖ ^ 2 * w y)
    (Eventually.of_forall fun n ↦ (hy2 n z).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn y))]
      nlinarith [htri2 n y z, hw_nn y])
    ((hmom2_w.const_mul 2).add (hw_int.const_mul (2 * ‖z‖ ^ 2)))
    (Eventually.of_forall fun y ↦ ?_)
  have ht : Tendsto (fun n ↦ ‖y + approxScale n • z - x₀‖ ^ 2) atTop (𝓝 (‖y - x₀‖ ^ 2)) := by
    have h1 : Tendsto (fun n ↦ y + approxScale n • z - x₀) atTop (𝓝 (y - x₀)) := by
      simpa using (tendsto_const_nhds.add (hε_lim.smul_const z)).sub tendsto_const_nhds
    exact (continuous_norm.pow 2).continuousAt.tendsto.comp h1
  exact ht.mul tendsto_const_nhds

private lemma exists_logConcave_approx_seq {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1) (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ wn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, Continuous (wn n)) ∧
      (∀ n x, 0 ≤ wn n x) ∧
      (∀ n, Integrable (wn n) volume) ∧
      (∀ n, ∫ x, wn n x = 1) ∧
      (∀ n, TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (wn n x))) ∧
      (∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∃ M, ∀ x, |g x| ≤ M) →
        Tendsto (fun n ↦ ∫ x, g x * wn n x) atTop (𝓝 (∫ x, g x * w x))) ∧
      Tendsto (fun n ↦ ∫ x, ‖x - x₀‖ * wn n x) atTop (𝓝 (∫ x, ‖x - x₀‖ * w x)) ∧
      Tendsto (fun n ↦ ∫ x, ‖x - x₀‖ ^ 2 * wn n x) atTop (𝓝 (∫ x, ‖x - x₀‖ ^ 2 * w x)) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨fun _ ↦ w, fun _ ↦ continuous_of_discreteTopology, fun _ ↦ hw_nn, fun _ ↦ hw_int,
      fun _ ↦ hw_prob, fun _ ↦ hw_lc, fun _ _ _ ↦ tendsto_const_nhds,
      tendsto_const_nhds, tendsto_const_nhds⟩
  obtain ⟨K₁, hK₁_cont, hK₁_pos, ⟨MK, _, hK₁_bdd⟩, hK₁_int, hK₁_prob, hK₁_lc, hK₁_sq⟩ :=
    exists_smooth_logConcave_kernel d
  have hprops (n : ℕ) :=
    approxDensity_props hK₁_cont hK₁_pos hK₁_bdd hK₁_int hK₁_prob hK₁_lc
      hw_meas hw_nn hw_int hw_prob hw_lc n
  have ⟨hmom1_w, hmom2_w⟩ :=
    integrable_norm_sub_mul_of_logConcave hw_meas hw_nn hw_int hw_prob hw_lc x₀
  have hK₁_mom1 : Integrable (fun z ↦ ‖z‖ * K₁ z) volume :=
    (integrable_norm_sub_mul_of_logConcave hK₁_cont.measurable (fun z ↦ (hK₁_pos z).le)
      hK₁_int hK₁_prob hK₁_lc 0).1.congr (Eventually.of_forall fun z ↦ by simp)
  refine ⟨approxDensity K₁ w, fun n ↦ (hprops n).1, fun n ↦ (hprops n).2.1,
    fun n ↦ (hprops n).2.2.1, fun n ↦ (hprops n).2.2.2.1, fun n ↦ (hprops n).2.2.2.2.1,
    fun g hg_c hg_b ↦ approxDensity_tendsto_bdd hK₁_cont hK₁_pos hK₁_int hK₁_prob
      hw_meas hw_nn hw_int hw_prob (fun n ↦ (hprops n).2.2.2.2.2) hg_c hg_b,
    approxDensity_tendsto_mom1 hK₁_cont hK₁_pos hK₁_int hK₁_prob hK₁_mom1
      hw_meas hw_nn hw_int hw_prob x₀ hmom1_w (fun n ↦ (hprops n).2.2.2.2.2),
    approxDensity_tendsto_mom2 hK₁_cont hK₁_pos hK₁_int hK₁_prob hK₁_sq
      hw_meas hw_nn hw_int hw_prob x₀ hmom2_w (fun n ↦ (hprops n).2.2.2.2.2)⟩

/-- Euclidean `d`-dimensional four-function inequality for measurable integrable log-concave
probability densities `w` on `EuclideanSpace ℝ (Fin d)`. -/
theorem logConcave_four_function_euclidean {d : ℕ}
    {v φ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 1 v) (hv_nn : ∀ x, 0 ≤ v x) (hv_bdd : ∃ M, ∀ x, v x ≤ M)
    (hdv_bdd : ∃ M', ∀ x, ‖fderiv ℝ v x‖ ≤ M')
    (hφ_cont : Continuous φ) (hφ_le : ∀ x, φ x ≤ 1)
    (hsupp : ∀ x, φ x ≠ 0 → v x = 0)
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1)
    (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∫ x, v x * w x) * (∫ x, φ x * w x) ≤
      16 * (∫ x, ‖fderiv ℝ v x‖ * w x) * (∫ x, ‖x - x₀‖ * w x) := by
  let φp : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (φ x) 0
  obtain ⟨Mv, hMv⟩ := hv_bdd
  obtain ⟨Mdv, hMdv⟩ := hdv_bdd
  obtain ⟨wn, hwn_cont, hwn_nn, hwn_int, hwn_prob, hwn_lc, hconv_bdd, hmom1_conv, _⟩ :=
    exists_logConcave_approx_seq hw_meas hw_nn hw_int hw_prob hw_lc x₀
  have hv_lim := hconv_bdd v hv.continuous
    ⟨max Mv 0, fun x ↦ by rw [abs_of_nonneg (hv_nn x)]; exact (hMv x).trans (le_max_left _ _)⟩
  have hφp_lim := hconv_bdd φp (hφ_cont.max continuous_const)
    ⟨1, fun x ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (hφ_le x) zero_le_one⟩
  have hdv_lim := hconv_bdd (fun x ↦ ‖fderiv ℝ v x‖) (hv.continuous_fderiv one_ne_zero).norm
    ⟨max Mdv 0, fun x ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]; exact (hMdv x).trans (le_max_left _ _)⟩
  have hφp_ineq :
      (∫ x, v x * w x) * (∫ x, φp x * w x) ≤
        16 * (∫ x, ‖fderiv ℝ v x‖ * w x) * (∫ x, ‖x - x₀‖ * w x) :=
    le_of_tendsto_of_tendsto (hv_lim.mul hφp_lim) ((hdv_lim.const_mul 16).mul hmom1_conv)
      (Eventually.of_forall fun n ↦
        logConcave_four_function_cont hv hv_nn ⟨Mv, hMv⟩ ⟨Mdv, hMdv⟩ hφ_cont hφ_le hsupp
          (hwn_cont n) (hwn_nn n) (hwn_int n) (hwn_prob n) (hwn_lc n) x₀)
  by_cases hφ_int : Integrable (fun x ↦ φ x * w x) volume
  · have hφp_int : Integrable (fun x ↦ φp x * w x) volume :=
      hw_int.mono'
        ((hφ_cont.max continuous_const).aestronglyMeasurable.mul hw_meas.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hw_nn x))]
          exact mul_le_of_le_one_left (hw_nn x) (max_le (hφ_le x) zero_le_one))
    have hle : (∫ x, φ x * w x) ≤ ∫ x, φp x * w x :=
      integral_mono hφ_int hφp_int fun x ↦
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hw_nn x)
    exact (mul_le_mul_of_nonneg_left hle
      (integral_nonneg fun x ↦ mul_nonneg (hv_nn x) (hw_nn x))).trans hφp_ineq
  · rw [integral_undef hφ_int, mul_zero]
    have h1 : 0 ≤ ∫ x, ‖fderiv ℝ v x‖ * w x :=
      integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (hw_nn x)
    have h2 : 0 ≤ ∫ x, ‖x - x₀‖ * w x :=
      integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (hw_nn x)
    positivity

/-- Bobkov's Poincaré inequality for log-concave probability densities `w` on
`EuclideanSpace ℝ (Fin d)` around any basepoint `x₀`: `(w, w)` supports a weighted Poincaré
inequality with dimension-free constant `8192 * ∫ x, ‖x - x₀‖ ^ 2 * w x`. -/
theorem bobkov_logConcave_supportsWeightedPoincare {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1)
    (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    SupportsWeightedPoincare w w (8192 * ∫ x, ‖x - x₀‖ ^ 2 * w x) := by
  have hC_nn : 0 ≤ 8192 * ∫ x, ‖x - x₀‖ ^ 2 * w x :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x))
  rw [supportsWeightedPoincare_iff_real hw_meas]
  refine ⟨hC_nn, fun u hu ↦ ?_⟩
  obtain ⟨Bu, hBu⟩ := hu.bounded
  obtain ⟨Bg, hBg⟩ := hu.bounded_euclidGradNormSq
  obtain ⟨wn, hwn_cont, hwn_nn, hwn_int, hwn_prob, hwn_lc, hconv_bdd, _, hmom2_conv⟩ :=
    exists_logConcave_approx_seq hw_meas hw_nn hw_int hw_prob hw_lc x₀
  let μ := ∫ y, u y * w y
  let μn : ℕ → ℝ := fun n ↦ ∫ y, u y * wn n y
  have hu_lim : Tendsto μn atTop (𝓝 μ) :=
    hconv_bdd u hu.contDiff.continuous ⟨Bu, fun x ↦ by simpa [Real.norm_eq_abs] using hBu x⟩
  have hu2_lim := hconv_bdd (fun x ↦ u x ^ 2) (hu.contDiff.continuous.pow 2)
    ⟨Bu ^ 2, fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hBu x) 2⟩
  have hgrad_lim := hconv_bdd (euclidGradNormSq u) hu.continuous_euclidGradNormSq
    ⟨Bg, fun x ↦ by rw [abs_of_nonneg (euclidGradNormSq_nonneg u x)]; exact hBg x⟩
  have hvar_eq (w' : EuclideanSpace ℝ (Fin d) → ℝ) (hw'_m : Measurable w')
      (hw'_nn : ∀ x, 0 ≤ w' x) (hw'_int : Integrable w' volume) (hw'_prob : ∫ x, w' x = 1) :
      (∫ x, (u x - ∫ y, u y * w' y) ^ 2 * w' x) =
        (∫ x, u x ^ 2 * w' x) - (∫ y, u y * w' y) ^ 2 := by
    let m' := ∫ y, u y * w' y
    have h1 : Integrable (fun x ↦ u x * w' x) volume :=
      (hw'_int.const_mul Bu).mono'
        (hu.contDiff.continuous.aestronglyMeasurable.mul hw'_m.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hw'_nn x)]
          exact mul_le_mul_of_nonneg_right (hBu x) (hw'_nn x))
    have h2 : Integrable (fun x ↦ u x ^ 2 * w' x) volume :=
      (hw'_int.const_mul (Bu ^ 2)).mono'
        ((hu.contDiff.continuous.pow 2).aestronglyMeasurable.mul hw'_m.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw'_nn x))]
          have habs : |u x| ≤ Bu := by simpa [Real.norm_eq_abs] using hBu x
          rw [← sq_abs]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs 2) (hw'_nn x))
    have hexp : (fun x ↦ (u x - m') ^ 2 * w' x) =
        fun x ↦ (u x ^ 2 * w' x - 2 * m' * (u x * w' x)) + m' ^ 2 * w' x := by
      funext x; ring
    have hdiff_int : Integrable (fun x ↦ u x ^ 2 * w' x - 2 * m' * (u x * w' x)) volume :=
      h2.sub (h1.const_mul _)
    change (∫ x, (u x - m') ^ 2 * w' x) = (∫ x, u x ^ 2 * w' x) - m' ^ 2
    rw [hexp, integral_add hdiff_int (hw'_int.const_mul _),
      integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const_mul, hw'_prob]
    dsimp only [m']; ring
  have hvar_lim : Tendsto (fun n ↦ ∫ x, (u x - μn n) ^ 2 * wn n x) atTop
      (𝓝 (∫ x, (u x - μ) ^ 2 * w x)) := by
    have heq_n : (fun n ↦ ∫ x, (u x - μn n) ^ 2 * wn n x) =
        fun n ↦ (∫ x, u x ^ 2 * wn n x) - μn n ^ 2 :=
      funext fun n ↦ hvar_eq (wn n) (hwn_cont n).measurable (hwn_nn n) (hwn_int n) (hwn_prob n)
    rw [heq_n, hvar_eq w hw_meas hw_nn hw_int hw_prob]
    exact hu2_lim.sub (hu_lim.pow 2)
  have hreal_ineq :
      (∫ x, (u x - μ) ^ 2 * w x) ≤
        (8192 * ∫ x, ‖x - x₀‖ ^ 2 * w x) * ∫ x, euclidGradNormSq u x * w x :=
    le_of_tendsto_of_tendsto hvar_lim ((hmom2_conv.const_mul 8192).mul hgrad_lim)
      (Eventually.of_forall fun n ↦
        bobkov_poincare_cont hu (hwn_cont n) (hwn_nn n) (hwn_int n) (hwn_prob n) (hwn_lc n) x₀)
  have hlhs_int : Integrable (fun x ↦ ‖u x - μ‖ ^ 2 * w x) volume :=
    (hw_int.const_mul ((Bu + |μ|) ^ 2)).mono'
      ((((hu.contDiff.continuous.sub continuous_const).norm.pow 2)).aestronglyMeasurable.mul
        hw_meas.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x)), Real.norm_eq_abs, sq_abs]
        have habs : |u x - μ| ≤ Bu + |μ| :=
          (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using hBu x) le_rfl)
        rw [← sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs 2) (hw_nn x))
  have hrhs_int : Integrable (fun x ↦ euclidGradNormSq u x * w x) volume :=
    (hw_int.const_mul Bg).mono'
      (hu.continuous_euclidGradNormSq.aestronglyMeasurable.mul hw_meas.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (euclidGradNormSq_nonneg u x) (hw_nn x))]
        exact mul_le_mul_of_nonneg_right (hBg x) (hw_nn x))
  refine (iInf_le _ μ).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int
        (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x)),
    ← ofReal_integral_eq_lintegral_ofReal hrhs_int
        (Eventually.of_forall fun x ↦ mul_nonneg (euclidGradNormSq_nonneg u x) (hw_nn x)),
    ← ENNReal.ofReal_mul hC_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa [Real.norm_eq_abs, sq_abs] using hreal_ineq

/-- Dimension-free Bobkov bound on `weightedPoincareConstant w w` for a log-concave probability
density `w` in terms of its second moment about the barycenter `∫ y, w y • y`. -/
theorem bobkov_logConcave_poincare_constant_le {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1)
    (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x))) :
    weightedPoincareConstant w w ≤
      ENNReal.ofReal (8192 * ∫ x, ‖x - ∫ y, w y • y‖ ^ 2 * w x) :=
  (bobkov_logConcave_supportsWeightedPoincare hw_meas hw_nn hw_int hw_prob hw_lc
    (∫ y, w y • y)).weightedPoincareConstant_le

/-- Every integrable nonnegative log-concave density `w` on `EuclideanSpace ℝ (Fin d)` with
strictly positive total mass `0 < ∫ x, w x` has finite symmetric weighted Poincaré constant
`weightedPoincareConstant w w ≠ ⊤`. -/
theorem weightedPoincareConstant_ne_top_of_logConcave {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_pos : 0 < ∫ x, w x)
    (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x))) :
    weightedPoincareConstant w w ≠ ⊤ := by
  let Z := ∫ x, w x
  let w₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Z⁻¹ * w x
  have hw₁_meas : Measurable w₁ := hw_meas.const_mul Z⁻¹
  have hw₁_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ w₁ x :=
    mul_nonneg (inv_nonneg.2 hw_pos.le) (hw_nn x)
  have hw₁_int : Integrable w₁ volume := hw_int.const_mul Z⁻¹
  have hw₁_prob : ∫ x, w₁ x = 1 := by
    dsimp only [w₁, Z]; rw [integral_const_mul, inv_mul_cancel₀ hw_pos.ne']
  have hw₁_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w₁ x)) :=
    logConcave_mul_const hw_lc (inv_nonneg.2 hw_pos.le)
  have h1 : weightedPoincareConstant w₁ w₁ ≠ ⊤ :=
    ne_of_lt ((bobkov_logConcave_poincare_constant_le hw₁_meas hw₁_nn hw₁_int hw₁_prob
      hw₁_lc).trans_lt ENNReal.ofReal_lt_top)
  have hw_eq : w = fun x ↦ Z * w₁ x := by
    funext x; dsimp only [w₁]; rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
  rw [hw_eq, weightedPoincareConstant_const_mul hw_pos]
  exact h1

end PaperLib.MeasureTheory
