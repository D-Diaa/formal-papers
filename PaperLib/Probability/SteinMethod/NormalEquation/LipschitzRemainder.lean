module

public import PaperLib.Probability.SteinMethod.NormalEquation.Indicator

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kink-Taylor Remainder and Smooth Corner Mollification for Normal Stein Indicators

This module regularizes the derivative jump at `w = z` in Charles Stein's canonical normal
indicator solution `ProbabilityTheory.steinIndicatorSol z` via two mechanisms:

1. **Monotone upper-tail Stein factor (`ProbabilityTheory.steinUpperFactor`)**: adding
   `(Set.Ioi z).indicator 1` to `w ↦ w * steinIndicatorSol z w` yields a globally strictly
   increasing majorant across `ℝ` (including the `+1` jump at `z`), bridged to
   `ProbabilityTheory.steinIndicatorFactor` for `0 ≤ z` and to
   `w ↦ w * steinIndicatorSol z w - (Set.Iic z).indicator 1 w` via exact increment invariance.
2. **Global Kink-Taylor first-order remainder bound**: for all `z, u, v : ℝ`,
   `|steinIndicatorSol z u - steinIndicatorSol z v - steinIndicatorDeriv z v * (u - v)| ≤
     (steinUpperFactor z u - steinUpperFactor z v) * (u - v) =
     |steinUpperFactor z u - steinUpperFactor z v| * |u - v|`.
3. **Smooth `C¹` corner mollification (`ProbabilityTheory.steinIndicatorSmoothApprox`)**: affine
   interpolation of `steinIndicatorDeriv z` across `[z - ε, z + ε]` yields a `C¹` approximation
   with derivative bounded by `1`, `C⁰` error at most `2 * ε` (hence `4 * ε`), and exact
   derivative agreement outside `[z - ε, z + ε]`.
4. **Sharpness and non-vacuity**: omitting `(Set.Ioi z).indicator 1` falsifies the first-order
   Taylor bound at `z = 0, v = 0, u = 1 / 10`, and the unit jump is asymptotically sharp as
   `u → z⁺` for every `z : ℝ`. All declarations hold under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.steinUpperFactor`, `ProbabilityTheory.measurable_steinUpperFactor`,
  `ProbabilityTheory.abs_steinUpperFactor_le_two`,
  `ProbabilityTheory.steinUpperFactor_eq_steinIndicatorFactor_of_nonneg`,
  `ProbabilityTheory.steinUpperFactor_sub_eq_sub_indicator_Iic`,
  `ProbabilityTheory.strictMono_mul_steinIndicatorSol`,
  `ProbabilityTheory.strictMono_steinUpperFactor`, `ProbabilityTheory.monotone_steinUpperFactor`,
  `ProbabilityTheory.steinUpperFactor_sub_mul_sub_eq_abs_mul_abs`.
* `ProbabilityTheory.intervalIntegral_steinIndicatorDeriv`,
  `ProbabilityTheory.abs_steinIndicatorSol_sub_steinIndicatorDeriv_mul_le`,
  `ProbabilityTheory.abs_steinIndicatorSol_sub_steinIndicatorDeriv_mul_le_abs`,
  `ProbabilityTheory.abs_steinIndicatorSol_add_sub_steinIndicatorDeriv_mul_le`.
* `ProbabilityTheory.steinIndicatorSmoothDeriv`, `ProbabilityTheory.steinIndicatorSmoothApprox`,
  `ProbabilityTheory.contDiff_steinIndicatorSmoothApprox`,
  `ProbabilityTheory.deriv_steinIndicatorSmoothApprox`,
  `ProbabilityTheory.abs_deriv_steinIndicatorSmoothApprox_le_one`,
  `ProbabilityTheory.abs_steinIndicatorSmoothApprox_sub_le`,
  `ProbabilityTheory.deriv_steinIndicatorSmoothApprox_eq_of_lt_abs_sub`,
  `ProbabilityTheory.tendsto_deriv_steinIndicatorSmoothApprox_of_ne`.
* `ProbabilityTheory.lt_abs_steinIndicatorSol_sub_without_jump`,
  `ProbabilityTheory.not_forall_abs_steinIndicatorSol_sub_le_without_jump`,
  `ProbabilityTheory.tendsto_abs_steinIndicatorSol_sub_div_nhdsWithin_Ioi`.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Monotone Upper-Tail Stein Factor `steinUpperFactor` -/

section UpperFactor

/-- The monotone upper-tail Stein factor `w * f_z(w) + 1_{(z, ∞)}(w)` controlling the first-order
Taylor remainder of `steinIndicatorSol z` across the kink at `w = z`. -/
def steinUpperFactor (z w : ℝ) : ℝ :=
  w * steinIndicatorSol z w + (Set.Ioi z).indicator (1 : ℝ → ℝ) w

/-- Definitional expansion of `ProbabilityTheory.steinUpperFactor`. -/
theorem steinUpperFactor_def (z : ℝ) :
    steinUpperFactor z =
      fun w ↦ w * steinIndicatorSol z w + (Set.Ioi z).indicator (1 : ℝ → ℝ) w := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.steinUpperFactor`. -/
@[simp, grind =]
theorem steinUpperFactor_apply (z w : ℝ) :
    steinUpperFactor z w = w * steinIndicatorSol z w + (Set.Ioi z).indicator (1 : ℝ → ℝ) w := by
  rfl

/-- Evaluation of `steinUpperFactor z w` for `w ≤ z`. -/
theorem steinUpperFactor_of_le {z w : ℝ} (hw : w ≤ z) :
    steinUpperFactor z w = w * steinIndicatorSol z w := by
  rw [steinUpperFactor_apply, indicator_of_notMem (not_lt.mpr hw), add_zero]

/-- Evaluation of `steinUpperFactor z w` for `z < w`. -/
theorem steinUpperFactor_of_gt {z w : ℝ} (hw : z < w) :
    steinUpperFactor z w = w * steinIndicatorSol z w + 1 := by
  rw [steinUpperFactor_apply, indicator_of_mem (mem_Ioi.mpr hw), Pi.one_apply]

/-- `steinUpperFactor z` is measurable for every `z : ℝ`. -/
@[fun_prop]
theorem measurable_steinUpperFactor (z : ℝ) : Measurable (steinUpperFactor z) := by
  rw [steinUpperFactor_def]
  exact (measurable_id.mul (measurable_steinIndicatorSol z)).add
    (measurable_const.indicator measurableSet_Ioi)

/-- Uniform bound `|steinUpperFactor z w| ≤ 2` for all `z, w : ℝ`. -/
theorem abs_steinUpperFactor_le_two (z w : ℝ) : |steinUpperFactor z w| ≤ 2 := by
  rcases le_or_gt w z with hw | hw
  · rw [steinUpperFactor_of_le hw]
    exact (abs_mul_steinIndicatorSol_le_one z w).trans (by norm_num)
  · rw [steinUpperFactor_of_gt hw]
    have h1 : |(1 : ℝ)| = 1 := abs_one
    exact (abs_add_le _ _).trans (by linarith [abs_mul_steinIndicatorSol_le_one z w])

/-- Partition of unity `(Set.Ioi z).indicator 1 w + (Set.Iic z).indicator 1 w = 1` on `ℝ`. -/
theorem indicator_Ioi_add_indicator_Iic_one (z w : ℝ) :
    (Set.Ioi z).indicator (1 : ℝ → ℝ) w + (Set.Iic z).indicator (1 : ℝ → ℝ) w = 1 := by
  rcases le_or_gt w z with hw | hw
  · rw [indicator_of_notMem (not_lt.mpr hw), indicator_of_mem (mem_Iic.mpr hw), Pi.one_apply,
      zero_add]
  · rw [indicator_of_mem (mem_Ioi.mpr hw), indicator_of_notMem (not_le.mpr hw), Pi.one_apply,
      add_zero]

/-- For `0 ≤ z`, `steinUpperFactor z` coincides with `steinIndicatorFactor z`. -/
theorem steinUpperFactor_eq_steinIndicatorFactor_of_nonneg {z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    steinUpperFactor z w = steinIndicatorFactor z w := by
  rw [steinUpperFactor_apply, steinIndicatorFactor_of_nonneg hz]

/-- Representation of `steinUpperFactor z w` in terms of `(Set.Iic z).indicator 1 w`. -/
theorem steinUpperFactor_eq_sub_indicator_Iic (z w : ℝ) :
    steinUpperFactor z w =
      w * steinIndicatorSol z w + 1 - (Set.Iic z).indicator (1 : ℝ → ℝ) w := by
  linarith [steinUpperFactor_apply z w, indicator_Ioi_add_indicator_Iic_one z w]

/-- Exact increment identity rewriting differences of `steinUpperFactor z` as differences of
`w ↦ w * steinIndicatorSol z w - (Set.Iic z).indicator 1 w`. -/
theorem steinUpperFactor_sub_eq_sub_indicator_Iic (z u v : ℝ) :
    steinUpperFactor z u - steinUpperFactor z v =
      (u * steinIndicatorSol z u - (Set.Iic z).indicator (1 : ℝ → ℝ) u) -
        (v * steinIndicatorSol z v - (Set.Iic z).indicator (1 : ℝ → ℝ) v) := by
  rw [steinUpperFactor_eq_sub_indicator_Iic z u, steinUpperFactor_eq_sub_indicator_Iic z v]; ring

/-- Derivative of `t ↦ t * steinIndicatorSol z t` on `(-∞, z)`. -/
theorem hasDerivAt_mul_steinIndicatorSol_of_lt {z w : ℝ} (hw : w < z) :
    HasDerivAt (fun t ↦ t * steinIndicatorSol z t)
      (steinIndicatorSol z w + w * steinIndicatorDeriv z w) w := by
  have h := ((hasDerivAt_id w).mul (hasDerivAt_steinIndicatorSol_of_lt hw)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  rwa [one_mul] at h

/-- Derivative of `t ↦ t * steinIndicatorSol z t` on `(z, ∞)`. -/
theorem hasDerivAt_mul_steinIndicatorSol_of_gt {z w : ℝ} (hw : z < w) :
    HasDerivAt (fun t ↦ t * steinIndicatorSol z t)
      (steinIndicatorSol z w + w * steinIndicatorDeriv z w) w := by
  have h := ((hasDerivAt_id w).mul (hasDerivAt_steinIndicatorSol_of_gt hw)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  rwa [one_mul] at h

/-- Derivative of `t ↦ t * steinIndicatorSol z t` at every `w ≠ z`. -/
theorem hasDerivAt_mul_steinIndicatorSol_of_ne {z w : ℝ} (hw : w ≠ z) :
    HasDerivAt (fun t ↦ t * steinIndicatorSol z t)
      (steinIndicatorSol z w + w * steinIndicatorDeriv z w) w :=
  (lt_or_gt_of_ne hw).elim hasDerivAt_mul_steinIndicatorSol_of_lt
    hasDerivAt_mul_steinIndicatorSol_of_gt

/-- Strict positivity `0 < steinIndicatorSol z w + w * steinIndicatorDeriv z w` for all `z, w`,
derived from Gordon's rational lower bound `x / (x ^ 2 + 1) < millsRatio x`. -/
theorem steinIndicatorSol_add_mul_steinIndicatorDeriv_pos (z w : ℝ) :
    0 < steinIndicatorSol z w + w * steinIndicatorDeriv z w := by
  rcases le_or_gt w z with hw | hw
  · rw [steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hw, steinIndicatorDeriv_of_le hw]
    have hcdf := sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z)
    have hmr := (div_lt_iff₀ (by positivity : (0 : ℝ) < (-w) ^ 2 + 1)).mp
      (div_add_one_lt_millsRatio (-w))
    rw [show (1 - cdf (gaussianReal 0 1) z) * millsRatio (-w) +
        w * ((1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))) =
        (1 - cdf (gaussianReal 0 1) z) * ((1 + w ^ 2) * millsRatio (-w) + w) by ring]
    exact mul_pos hcdf (by linarith)
  · rw [steinIndicatorSol_eq_cdf_mul_millsRatio hw.le, steinIndicatorDeriv_of_gt hw]
    have hcdf := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
    have hmr := (div_lt_iff₀ (by positivity : (0 : ℝ) < w ^ 2 + 1)).mp
      (div_add_one_lt_millsRatio w)
    rw [show cdf (gaussianReal 0 1) z * millsRatio w +
        w * (cdf (gaussianReal 0 1) z * (w * millsRatio w - 1)) =
        cdf (gaussianReal 0 1) z * ((1 + w ^ 2) * millsRatio w - w) by ring]
    exact mul_pos hcdf (by linarith)

/-- The continuous function `w ↦ w * steinIndicatorSol z w` is strictly increasing on `ℝ`. -/
theorem strictMono_mul_steinIndicatorSol (z : ℝ) :
    StrictMono (fun w ↦ w * steinIndicatorSol z w) := by
  have hcont := continuous_id.mul (continuous_steinIndicatorSol z)
  have hL : StrictMonoOn (fun w ↦ w * steinIndicatorSol z w) (Iic z) :=
    strictMonoOn_of_deriv_pos (convex_Iic z) hcont.continuousOn fun w hw ↦ by
      rw [interior_Iic] at hw; rw [(hasDerivAt_mul_steinIndicatorSol_of_lt hw).deriv]
      exact steinIndicatorSol_add_mul_steinIndicatorDeriv_pos z w
  have hR : StrictMonoOn (fun w ↦ w * steinIndicatorSol z w) (Ici z) :=
    strictMonoOn_of_deriv_pos (convex_Ici z) hcont.continuousOn fun w hw ↦ by
      rw [interior_Ici] at hw; rw [(hasDerivAt_mul_steinIndicatorSol_of_gt hw).deriv]
      exact steinIndicatorSol_add_mul_steinIndicatorDeriv_pos z w
  intro a b hab
  rcases le_or_gt b z with hbz | hbz
  · exact hL (hab.le.trans hbz) hbz hab
  · exact (le_or_gt z a).elim (fun haz ↦ hR haz hbz.le hab) fun haz ↦
      (hL haz.le le_rfl haz).trans (hR le_rfl hbz.le hbz)

/-- `w ↦ w * steinIndicatorSol z w` is monotone on `ℝ`. -/
theorem monotone_mul_steinIndicatorSol (z : ℝ) :
    Monotone (fun w ↦ w * steinIndicatorSol z w) := (strictMono_mul_steinIndicatorSol z).monotone

private lemma monotone_indicator_Ioi_one (z : ℝ) :
    Monotone ((Set.Ioi z).indicator (1 : ℝ → ℝ)) := fun a b hab ↦ by
  by_cases ha : z < a
  · rw [indicator_of_mem (mem_Ioi.mpr ha), indicator_of_mem (mem_Ioi.mpr (ha.trans_le hab)),
      Pi.one_apply, Pi.one_apply]
  · rw [indicator_of_notMem ha]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) b

/-- `steinUpperFactor z` is strictly increasing across all of `ℝ` (including the `+1` jump at
`w = z`). -/
theorem strictMono_steinUpperFactor (z : ℝ) : StrictMono (steinUpperFactor z) := by
  rw [steinUpperFactor_def]
  exact (strictMono_mul_steinIndicatorSol z).add_monotone (monotone_indicator_Ioi_one z)

/-- `steinUpperFactor z` is monotone across all of `ℝ`. -/
theorem monotone_steinUpperFactor (z : ℝ) : Monotone (steinUpperFactor z) :=
  (strictMono_steinUpperFactor z).monotone

/-- Across the kink `v ≤ z < u`, `steinUpperFactor z` jumps by strictly more than `1`. -/
theorem one_lt_steinUpperFactor_sub_of_le_of_lt {z v u : ℝ} (hv : v ≤ z) (hu : z < u) :
    1 < steinUpperFactor z u - steinUpperFactor z v := by
  rw [steinUpperFactor_of_gt hu, steinUpperFactor_of_le hv]
  linarith [strictMono_mul_steinIndicatorSol z (hv.trans_lt hu)]

/-- Because `steinUpperFactor z` is monotone, `(steinUpperFactor z u - steinUpperFactor z v) *
(u - v)` coincides with `|steinUpperFactor z u - steinUpperFactor z v| * |u - v|`. -/
theorem steinUpperFactor_sub_mul_sub_eq_abs_mul_abs (z u v : ℝ) :
    (steinUpperFactor z u - steinUpperFactor z v) * (u - v) =
      |steinUpperFactor z u - steinUpperFactor z v| * |u - v| := by
  rw [← abs_mul]; symm; refine abs_of_nonneg ?_
  rcases le_or_gt v u with hvu | huv
  · exact mul_nonneg (sub_nonneg.mpr (monotone_steinUpperFactor z hvu)) (sub_nonneg.mpr hvu)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (monotone_steinUpperFactor z huv.le)) (sub_nonpos.mpr huv.le)

/-- Nonnegativity of `(steinUpperFactor z u - steinUpperFactor z v) * (u - v)`. -/
theorem steinUpperFactor_sub_mul_sub_nonneg (z u v : ℝ) :
    0 ≤ (steinUpperFactor z u - steinUpperFactor z v) * (u - v) := by
  rw [steinUpperFactor_sub_mul_sub_eq_abs_mul_abs]; positivity

end UpperFactor

/-! ### 2. Fundamental Kink-Taylor Remainder Inequality -/

section KinkTaylor

/-- `steinIndicatorDeriv z` is interval-integrable on every real interval `a..b`. -/
theorem intervalIntegrable_steinIndicatorDeriv (z a b : ℝ) :
    IntervalIntegrable (steinIndicatorDeriv z) volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (measurable_steinIndicatorDeriv z).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      simpa [Real.norm_eq_abs] using abs_steinIndicatorDeriv_le_one z t)

private lemma intervalIntegrable_indicator_Iic (z a b : ℝ) :
    IntervalIntegrable ((Set.Iic z).indicator (1 : ℝ → ℝ)) volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    ((measurable_const (a := (1 : ℝ))).indicator measurableSet_Iic).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [Real.norm_eq_abs]
      exact (abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) t)).trans_le
        (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) t))

private lemma intervalIntegral_steinIndicatorDeriv_of_le {z a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, steinIndicatorDeriv z t = steinIndicatorSol z b - steinIndicatorSol z a := by
  have hL (p q) (hpq : p ≤ q) (hqz : q ≤ z) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
      (continuous_steinIndicatorSol z).continuousOn
      (fun _ ht ↦ hasDerivAt_steinIndicatorSol_of_lt (ht.2.trans_le hqz))
      (intervalIntegrable_steinIndicatorDeriv z p q)
  have hR (p q) (hzp : z ≤ p) (hpq : p ≤ q) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
      (continuous_steinIndicatorSol z).continuousOn
      (fun _ ht ↦ hasDerivAt_steinIndicatorSol_of_gt (hzp.trans_lt ht.1))
      (intervalIntegrable_steinIndicatorDeriv z p q)
  rcases le_or_gt b z with hbz | hbz
  · exact hL a b hab hbz
  · rcases le_or_gt z a with hza | hza
    · exact hR a b hza hab
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_steinIndicatorDeriv z a z)
        (intervalIntegrable_steinIndicatorDeriv z z b),
        hL a z hza.le le_rfl, hR z b le_rfl hbz.le]; ring

/-- Fundamental theorem of calculus for `(steinIndicatorSol z, steinIndicatorDeriv z)` across any
pair of endpoints `a, b : ℝ` (including intervals straddling the kink `z`). -/
theorem intervalIntegral_steinIndicatorDeriv (z a b : ℝ) :
    ∫ t in a..b, steinIndicatorDeriv z t = steinIndicatorSol z b - steinIndicatorSol z a :=
  (le_or_gt a b).elim intervalIntegral_steinIndicatorDeriv_of_le fun hab ↦ by
    rw [intervalIntegral.integral_symm, intervalIntegral_steinIndicatorDeriv_of_le hab.le]; ring

private lemma steinIndicatorSol_remainder_eq_add_integral (z u v : ℝ) :
    steinIndicatorSol z u - steinIndicatorSol z v - steinIndicatorDeriv z v * (u - v) =
      (∫ t in v..u, (t * steinIndicatorSol z t - v * steinIndicatorSol z v)) +
        ∫ t in v..u, ((Set.Iic z).indicator (1 : ℝ → ℝ) t -
          (Set.Iic z).indicator (1 : ℝ → ℝ) v) := by
  have hi1 : IntervalIntegrable
      (fun t ↦ t * steinIndicatorSol z t - v * steinIndicatorSol z v) volume v u :=
    ((continuous_id.mul (continuous_steinIndicatorSol z)).sub continuous_const).intervalIntegrable
      v u
  have hi2 : IntervalIntegrable
      (fun t ↦ (Set.Iic z).indicator (1 : ℝ → ℝ) t - (Set.Iic z).indicator (1 : ℝ → ℝ) v)
      volume v u := (intervalIntegrable_indicator_Iic z v u).sub intervalIntegrable_const
  rw [← intervalIntegral.integral_add hi1 hi2,
    ← intervalIntegral_steinIndicatorDeriv z v u, mul_comm _ (u - v), ← smul_eq_mul,
    ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
      (intervalIntegrable_steinIndicatorDeriv z v u) intervalIntegrable_const]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    linarith [steinIndicatorDeriv_sub_mul_steinIndicatorSol z t,
      steinIndicatorDeriv_sub_mul_steinIndicatorSol z v]

private lemma intervalIntegral_mul_steinIndicatorSol_sub_bounds (z u v : ℝ) :
    (0 ≤ ∫ t in v..u, (t * steinIndicatorSol z t - v * steinIndicatorSol z v)) ∧
      (∫ t in v..u, (t * steinIndicatorSol z t - v * steinIndicatorSol z v)) ≤
        (u * steinIndicatorSol z u - v * steinIndicatorSol z v) * (u - v) := by
  rcases le_or_gt v u with hvu | huv
  · have hint : IntervalIntegrable
        (fun t ↦ t * steinIndicatorSol z t - v * steinIndicatorSol z v) volume v u :=
      ((continuous_id.mul (continuous_steinIndicatorSol z)).sub
        continuous_const).intervalIntegrable v u
    refine ⟨intervalIntegral.integral_nonneg hvu fun t ht ↦
        sub_nonneg.mpr (monotone_mul_steinIndicatorSol z ht.1), ?_⟩
    exact (intervalIntegral.integral_mono_on hvu hint intervalIntegrable_const fun t ht ↦
      sub_le_sub_right (monotone_mul_steinIndicatorSol z ht.2) _).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  · have hint : IntervalIntegrable
        (fun t ↦ v * steinIndicatorSol z v - t * steinIndicatorSol z t) volume u v :=
      (continuous_const.sub
        (continuous_id.mul (continuous_steinIndicatorSol z))).intervalIntegrable u v
    have hsymm : ∫ t in v..u, (t * steinIndicatorSol z t - v * steinIndicatorSol z v) =
        ∫ t in u..v, (v * steinIndicatorSol z v - t * steinIndicatorSol z t) := by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsymm]
    refine ⟨intervalIntegral.integral_nonneg huv.le fun t ht ↦
        sub_nonneg.mpr (monotone_mul_steinIndicatorSol z ht.2), ?_⟩
    exact (intervalIntegral.integral_mono_on huv.le hint intervalIntegrable_const fun t ht ↦
      sub_le_sub_left (monotone_mul_steinIndicatorSol z ht.1) _).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)

private lemma intervalIntegral_indicator_Iic_of_straddle {z a b : ℝ} (ha : a ≤ z) (hb : z < b) :
    ∫ t in a..b, (Set.Iic z).indicator (1 : ℝ → ℝ) t = z - a := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_indicator_Iic z a z) (intervalIntegrable_indicator_Iic z z b)]
  have h1 : ∫ t in a..z, (Set.Iic z).indicator (1 : ℝ → ℝ) t = ∫ _ in a..z, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le ha] at ht; rw [indicator_of_mem (mem_Iic.mpr ht.2), Pi.one_apply]
  have h2 : ∫ t in z..b, (Set.Iic z).indicator (1 : ℝ → ℝ) t = ∫ _ in z..b, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hb.le] at ht; rw [indicator_of_notMem (not_le.mpr ht.1)]
  rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_zero, smul_eq_mul]; ring

/-- **Fundamental Kink-Taylor Remainder Inequality** for the normal Stein indicator solution:
for all `z, u, v : ℝ`, the first-order remainder of `steinIndicatorSol z` expanded at `v` using
`steinIndicatorDeriv z v` is globally bounded by `(steinUpperFactor z u - steinUpperFactor z v) *
(u - v)`. -/
theorem abs_steinIndicatorSol_sub_steinIndicatorDeriv_mul_le (z u v : ℝ) :
    |steinIndicatorSol z u - steinIndicatorSol z v - steinIndicatorDeriv z v * (u - v)| ≤
      (steinUpperFactor z u - steinUpperFactor z v) * (u - v) := by
  rw [steinIndicatorSol_remainder_eq_add_integral]
  obtain ⟨h0, hle⟩ := intervalIntegral_mul_steinIndicatorSol_sub_bounds z u v
  rcases le_or_gt u z with huz | huz <;> rcases le_or_gt v z with hvz | hvz
  · rw [steinUpperFactor_of_le huz, steinUpperFactor_of_le hvz]
    have hind : ∫ t in v..u, ((Set.Iic z).indicator (1 : ℝ → ℝ) t -
        (Set.Iic z).indicator (1 : ℝ → ℝ) v) = ∫ _ in v..u, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [indicator_of_mem (mem_Iic.mpr (ht.2.trans (max_le hvz huz))),
          indicator_of_mem (mem_Iic.mpr hvz), Pi.one_apply, Pi.one_apply, sub_self]
    rw [hind, intervalIntegral.integral_zero, add_zero, abs_of_nonneg h0]; exact hle
  · rw [steinUpperFactor_of_le huz, steinUpperFactor_of_gt hvz]
    have hind : ∫ t in v..u, ((Set.Iic z).indicator (1 : ℝ → ℝ) t -
        (Set.Iic z).indicator (1 : ℝ → ℝ) v) = -(z - u) := by
      rw [show ∫ t in v..u, ((Set.Iic z).indicator (1 : ℝ → ℝ) t -
          (Set.Iic z).indicator (1 : ℝ → ℝ) v) =
          ∫ t in v..u, (Set.Iic z).indicator (1 : ℝ → ℝ) t from
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [indicator_of_notMem (a := v) (not_le.mpr hvz), sub_zero],
        intervalIntegral.integral_symm, intervalIntegral_indicator_Iic_of_straddle huz hvz]
    rw [hind]
    have hδ := sub_nonneg.mpr (monotone_mul_steinIndicatorSol z (huz.trans hvz.le))
    rw [abs_le]; constructor <;> nlinarith
  · rw [steinUpperFactor_of_gt huz, steinUpperFactor_of_le hvz]
    have hcongr : ∫ t in v..u, ((Set.Iic z).indicator (1 : ℝ → ℝ) t -
        (Set.Iic z).indicator (1 : ℝ → ℝ) v) =
        ∫ t in v..u, ((Set.Iic z).indicator (1 : ℝ → ℝ) t - 1) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [indicator_of_mem (mem_Iic.mpr hvz), Pi.one_apply]
    rw [hcongr, intervalIntegral.integral_sub (intervalIntegrable_indicator_Iic z v u)
      intervalIntegrable_const, intervalIntegral_indicator_Iic_of_straddle hvz huz,
      intervalIntegral.integral_const, smul_eq_mul]
    have hδ := sub_nonneg.mpr (monotone_mul_steinIndicatorSol z (hvz.trans huz.le))
    rw [abs_le]; constructor <;> nlinarith
  · rw [steinUpperFactor_of_gt huz, steinUpperFactor_of_gt hvz]
    have hind : ∫ t in v..u, ((Set.Iic z).indicator (1 : ℝ → ℝ) t -
        (Set.Iic z).indicator (1 : ℝ → ℝ) v) = ∫ _ in v..u, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [indicator_of_notMem (not_le.mpr ((lt_min hvz huz).trans_le ht.1)),
          indicator_of_notMem (not_le.mpr hvz), sub_self]
    rw [hind, intervalIntegral.integral_zero, add_zero, abs_of_nonneg h0]; linarith

/-- Absolute-value formulation of the Kink-Taylor remainder inequality:
`|steinIndicatorSol z u - steinIndicatorSol z v - steinIndicatorDeriv z v * (u - v)| ≤
  |steinUpperFactor z u - steinUpperFactor z v| * |u - v|`. -/
theorem abs_steinIndicatorSol_sub_steinIndicatorDeriv_mul_le_abs (z u v : ℝ) :
    |steinIndicatorSol z u - steinIndicatorSol z v - steinIndicatorDeriv z v * (u - v)| ≤
      |steinUpperFactor z u - steinUpperFactor z v| * |u - v| := by
  rw [← steinUpperFactor_sub_mul_sub_eq_abs_mul_abs]
  exact abs_steinIndicatorSol_sub_steinIndicatorDeriv_mul_le z u v

/-- Increment formulation of the Kink-Taylor remainder inequality at `(v + d, v)`. -/
theorem abs_steinIndicatorSol_add_sub_steinIndicatorDeriv_mul_le (z v d : ℝ) :
    |steinIndicatorSol z (v + d) - steinIndicatorSol z v - steinIndicatorDeriv z v * d| ≤
      |steinUpperFactor z (v + d) - steinUpperFactor z v| * |d| := by
  simpa [add_sub_cancel_left] using
    abs_steinIndicatorSol_sub_steinIndicatorDeriv_mul_le_abs z (v + d) v

end KinkTaylor

/-! ### 3. Smooth `C¹` Corner Mollification `steinIndicatorSmoothApprox` -/

section SmoothApprox

/-- Continuous piecewise-linear corner regularization of `steinIndicatorDeriv z` across
`[z - ε, z + ε]`: agrees with `steinIndicatorDeriv z t` outside `(z - ε, z + ε)` and interpolates
linearly between `steinIndicatorDeriv z (z - ε)` and `steinIndicatorDeriv z (z + ε)` inside. -/
def steinIndicatorSmoothDeriv (z ε t : ℝ) : ℝ :=
  if t ≤ z - ε then steinIndicatorDeriv z t
  else if z + ε ≤ t then steinIndicatorDeriv z t
  else
    ((z + ε - t) / (2 * ε)) * steinIndicatorDeriv z (z - ε) +
      ((t - (z - ε)) / (2 * ε)) * steinIndicatorDeriv z (z + ε)

/-- Definitional expansion of `ProbabilityTheory.steinIndicatorSmoothDeriv`. -/
theorem steinIndicatorSmoothDeriv_def (z ε : ℝ) :
    steinIndicatorSmoothDeriv z ε = fun t ↦
      if t ≤ z - ε then steinIndicatorDeriv z t
      else if z + ε ≤ t then steinIndicatorDeriv z t
      else
        ((z + ε - t) / (2 * ε)) * steinIndicatorDeriv z (z - ε) +
          ((t - (z - ε)) / (2 * ε)) * steinIndicatorDeriv z (z + ε) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.steinIndicatorSmoothDeriv`. -/
@[simp, grind =]
theorem steinIndicatorSmoothDeriv_apply (z ε t : ℝ) :
    steinIndicatorSmoothDeriv z ε t =
      if t ≤ z - ε then steinIndicatorDeriv z t
      else if z + ε ≤ t then steinIndicatorDeriv z t
      else
        ((z + ε - t) / (2 * ε)) * steinIndicatorDeriv z (z - ε) +
          ((t - (z - ε)) / (2 * ε)) * steinIndicatorDeriv z (z + ε) := by rfl

/-- For `t ≤ z - ε`, `steinIndicatorSmoothDeriv z ε t = steinIndicatorDeriv z t`. -/
theorem steinIndicatorSmoothDeriv_of_le {z ε t : ℝ} (ht : t ≤ z - ε) :
    steinIndicatorSmoothDeriv z ε t = steinIndicatorDeriv z t := by
  simp [steinIndicatorSmoothDeriv, ht]

/-- For `0 < ε` and `z + ε ≤ t`, `steinIndicatorSmoothDeriv z ε t = steinIndicatorDeriv z t`. -/
theorem steinIndicatorSmoothDeriv_of_ge {z ε t : ℝ} (hε : 0 < ε) (ht : z + ε ≤ t) :
    steinIndicatorSmoothDeriv z ε t = steinIndicatorDeriv z t := by
  simp [steinIndicatorSmoothDeriv, show ¬ t ≤ z - ε by linarith, ht]

/-- Outside `[z - ε, z + ε]` (`ε < |w - z|`), `steinIndicatorSmoothDeriv z ε w` equals
`steinIndicatorDeriv z w`. -/
theorem steinIndicatorSmoothDeriv_eq_of_lt_abs_sub {z ε w : ℝ} (hw : ε < |w - z|) :
    steinIndicatorSmoothDeriv z ε w = steinIndicatorDeriv z w := by
  by_cases hle : w ≤ z - ε
  · exact steinIndicatorSmoothDeriv_of_le hle
  · rcases lt_abs.mp hw with hgt | hlt
    · simp [steinIndicatorSmoothDeriv, hle, show z + ε ≤ w by linarith]
    · exact absurd (by linarith : w ≤ z - ε) hle

/-- On `[z - ε, z + ε]` with `0 < ε`, `steinIndicatorSmoothDeriv z ε` agrees with its affine
interpolant (including at both endpoints `z - ε` and `z + ε`). -/
theorem steinIndicatorSmoothDeriv_of_mem_Icc {z ε t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Icc (z - ε) (z + ε)) :
    steinIndicatorSmoothDeriv z ε t =
      ((z + ε - t) / (2 * ε)) * steinIndicatorDeriv z (z - ε) +
        ((t - (z - ε)) / (2 * ε)) * steinIndicatorDeriv z (z + ε) := by
  have h2ε : (2 * ε : ℝ) ≠ 0 := by positivity
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [steinIndicatorSmoothDeriv_of_le le_rfl]; field_simp [h2ε]; ring
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [steinIndicatorSmoothDeriv_of_ge hε le_rfl]; field_simp [h2ε]; ring
    · simp [steinIndicatorSmoothDeriv, not_le.mpr hgt, not_le.mpr hlt]

/-- For `0 < ε`, `steinIndicatorSmoothDeriv z ε` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_steinIndicatorSmoothDeriv (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (steinIndicatorSmoothDeriv z ε) := by
  have hcL : ContinuousOn (steinIndicatorSmoothDeriv z ε) (Iic (z - ε)) := by
    have hc0 : Continuous (fun t ↦ (1 - cdf (gaussianReal 0 1) z) * (1 + t * millsRatio (-t))) :=
      continuous_const.mul (continuous_const.add
        (continuous_id.mul (continuous_millsRatio.comp continuous_neg)))
    refine hc0.continuousOn.congr fun t ht ↦ ?_
    rw [steinIndicatorSmoothDeriv_of_le ht,
      steinIndicatorDeriv_of_le (by linarith [mem_Iic.mp ht])]
  have hcM : ContinuousOn (steinIndicatorSmoothDeriv z ε) (Icc (z - ε) (z + ε)) := by
    have hc0 : Continuous (fun t ↦
        ((z + ε - t) / (2 * ε)) * steinIndicatorDeriv z (z - ε) +
          ((t - (z - ε)) / (2 * ε)) * steinIndicatorDeriv z (z + ε)) := by fun_prop
    exact hc0.continuousOn.congr fun t ht ↦ steinIndicatorSmoothDeriv_of_mem_Icc hε ht
  have hcR : ContinuousOn (steinIndicatorSmoothDeriv z ε) (Ici (z + ε)) := by
    have hc0 : Continuous (fun t ↦ cdf (gaussianReal 0 1) z * (t * millsRatio t - 1)) :=
      continuous_const.mul ((continuous_id.mul continuous_millsRatio).sub continuous_const)
    refine hc0.continuousOn.congr fun t ht ↦ ?_
    rw [steinIndicatorSmoothDeriv_of_ge hε ht,
      steinIndicatorDeriv_of_gt (by linarith [mem_Ici.mp ht])]
  have hLM : ContinuousOn (steinIndicatorSmoothDeriv z ε) (Iic (z + ε)) := by
    have hun : Iic (z - ε) ∪ Icc (z - ε) (z + ε) = Iic (z + ε) := by
      ext t; simp only [mem_union, mem_Iic, mem_Icc]; constructor <;> intro h <;> grind
    rw [← hun]; exact hcL.union_of_isClosed hcM isClosed_Iic isClosed_Icc
  have huniv : Iic (z + ε) ∪ Ici (z + ε) = univ := by ext t; simp
  rw [← continuousOn_univ, ← huniv]; exact hLM.union_of_isClosed hcR isClosed_Iic isClosed_Ici

/-- Uniform bound `|steinIndicatorSmoothDeriv z ε w| ≤ 1` for `0 < ε` and all `w : ℝ`. -/
theorem abs_steinIndicatorSmoothDeriv_le_one (z : ℝ) {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    |steinIndicatorSmoothDeriv z ε w| ≤ 1 := by
  by_cases hw1 : w ≤ z - ε
  · rw [steinIndicatorSmoothDeriv_of_le hw1]; exact abs_steinIndicatorDeriv_le_one z w
  · by_cases hw2 : z + ε ≤ w
    · rw [steinIndicatorSmoothDeriv_of_ge hε hw2]; exact abs_steinIndicatorDeriv_le_one z w
    · rw [steinIndicatorSmoothDeriv_of_mem_Icc hε ⟨le_of_not_ge hw1, le_of_not_ge hw2⟩]
      have hα : 0 ≤ (z + ε - w) / (2 * ε) := div_nonneg (by linarith) (by positivity)
      have hβ : 0 ≤ (w - (z - ε)) / (2 * ε) := div_nonneg (by linarith) (by positivity)
      have hsum : (z + ε - w) / (2 * ε) + (w - (z - ε)) / (2 * ε) = 1 := by
        field_simp [show (2 * ε : ℝ) ≠ 0 by positivity]; ring
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      nlinarith [abs_steinIndicatorDeriv_le_one z (z - ε),
        abs_steinIndicatorDeriv_le_one z (z + ε)]

/-- Smooth `C¹` corner mollification of `steinIndicatorSol z`, anchored at `w = z` by integrating
`steinIndicatorSmoothDeriv z ε`. -/
def steinIndicatorSmoothApprox (z ε w : ℝ) : ℝ :=
  steinIndicatorSol z z + ∫ t in z..w, steinIndicatorSmoothDeriv z ε t

/-- Definitional expansion of `ProbabilityTheory.steinIndicatorSmoothApprox`. -/
theorem steinIndicatorSmoothApprox_def (z ε : ℝ) :
    steinIndicatorSmoothApprox z ε =
      fun w ↦ steinIndicatorSol z z + ∫ t in z..w, steinIndicatorSmoothDeriv z ε t := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.steinIndicatorSmoothApprox`. -/
@[simp, grind =]
theorem steinIndicatorSmoothApprox_apply (z ε w : ℝ) :
    steinIndicatorSmoothApprox z ε w =
      steinIndicatorSol z z + ∫ t in z..w, steinIndicatorSmoothDeriv z ε t := by rfl

/-- At `w = z`, `steinIndicatorSmoothApprox z ε z = steinIndicatorSol z z`. -/
theorem steinIndicatorSmoothApprox_self (z ε : ℝ) :
    steinIndicatorSmoothApprox z ε z = steinIndicatorSol z z := by
  simp [steinIndicatorSmoothApprox]

/-- For `0 < ε`, `steinIndicatorSmoothApprox z ε` has derivative `steinIndicatorSmoothDeriv z ε w`
at every `w : ℝ`. -/
theorem hasDerivAt_steinIndicatorSmoothApprox (z : ℝ) {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    HasDerivAt (steinIndicatorSmoothApprox z ε) (steinIndicatorSmoothDeriv z ε w) w := by
  have hc := continuous_steinIndicatorSmoothDeriv z hε
  rw [steinIndicatorSmoothApprox_def]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable z w)
    (hc.stronglyMeasurableAtFilter volume (nhds w)) hc.continuousAt).const_add _

/-- For `0 < ε`, `deriv (steinIndicatorSmoothApprox z ε) w = steinIndicatorSmoothDeriv z ε w`. -/
theorem deriv_steinIndicatorSmoothApprox (z : ℝ) {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    deriv (steinIndicatorSmoothApprox z ε) w = steinIndicatorSmoothDeriv z ε w :=
  (hasDerivAt_steinIndicatorSmoothApprox z hε w).deriv

/-- For `0 < ε`, `steinIndicatorSmoothApprox z ε` is everywhere differentiable on `ℝ`. -/
theorem differentiable_steinIndicatorSmoothApprox (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Differentiable ℝ (steinIndicatorSmoothApprox z ε) :=
  fun w ↦ (hasDerivAt_steinIndicatorSmoothApprox z hε w).differentiableAt

/-- For `0 < ε`, `steinIndicatorSmoothApprox z ε` is `C¹` on `ℝ`. -/
theorem contDiff_steinIndicatorSmoothApprox (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (steinIndicatorSmoothApprox z ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_steinIndicatorSmoothApprox z hε, ?_⟩
  rw [show deriv (steinIndicatorSmoothApprox z ε) = steinIndicatorSmoothDeriv z ε from
    funext (deriv_steinIndicatorSmoothApprox z hε)]
  exact continuous_steinIndicatorSmoothDeriv z hε

/-- For `0 < ε`, `|deriv (steinIndicatorSmoothApprox z ε) w| ≤ 1` for all `w : ℝ`. -/
theorem abs_deriv_steinIndicatorSmoothApprox_le_one (z : ℝ) {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    |deriv (steinIndicatorSmoothApprox z ε) w| ≤ 1 := by
  rw [deriv_steinIndicatorSmoothApprox z hε w]; exact abs_steinIndicatorSmoothDeriv_le_one z hε w

/-- Sharp uniform `C⁰` error bound `|steinIndicatorSmoothApprox z ε w - steinIndicatorSol z w| ≤
2 * ε` for `0 < ε` and all `w : ℝ`. -/
theorem abs_steinIndicatorSmoothApprox_sub_le_two_mul (z : ℝ) {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    |steinIndicatorSmoothApprox z ε w - steinIndicatorSol z w| ≤ 2 * ε := by
  let diff : ℝ → ℝ := fun t ↦ steinIndicatorSmoothDeriv z ε t - steinIndicatorDeriv z t
  have hdiff_int (a b) : IntervalIntegrable diff volume a b :=
    ((continuous_steinIndicatorSmoothDeriv z hε).intervalIntegrable a b).sub
      (intervalIntegrable_steinIndicatorDeriv z a b)
  have hdiff_le (t) : ‖diff t‖ ≤ 2 := (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans
    (by linarith [abs_steinIndicatorSmoothDeriv_le_one z hε t,
      abs_steinIndicatorDeriv_le_one z t]))
  have hsol : steinIndicatorSol z w =
      steinIndicatorSol z z + ∫ t in z..w, steinIndicatorDeriv z t := by
    linarith [intervalIntegral_steinIndicatorDeriv z z w]
  rw [steinIndicatorSmoothApprox_apply, hsol, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub
      ((continuous_steinIndicatorSmoothDeriv z hε).intervalIntegrable z w)
      (intervalIntegrable_steinIndicatorDeriv z z w)]
  have hshort (y) (hy : |y - z| ≤ ε) : |∫ t in z..y, diff t| ≤ 2 * ε := by
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hdiff_le t).trans
      (by linarith)
  rcases le_or_gt |w - z| ε with hw | hw
  · exact hshort w hw
  · rcases lt_abs.mp hw with hgt | hlt
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hdiff_int z (z + ε)) (hdiff_int (z + ε) w),
        show ∫ t in (z + ε)..w, diff t = ∫ _ in (z + ε)..w, (0 : ℝ) from
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le (by linarith)] at ht; dsimp only [diff]
            rw [steinIndicatorSmoothDeriv_of_ge hε ht.1, sub_self],
        intervalIntegral.integral_zero, add_zero]
      exact hshort (z + ε) (by rw [add_sub_cancel_left, abs_of_pos hε])
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hdiff_int z (z - ε)) (hdiff_int (z - ε) w),
        show ∫ t in (z - ε)..w, diff t = ∫ _ in (z - ε)..w, (0 : ℝ) from
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_ge (by linarith)] at ht; dsimp only [diff]
            rw [steinIndicatorSmoothDeriv_of_le ht.2, sub_self],
        intervalIntegral.integral_zero, add_zero]
      exact hshort (z - ε) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε])

/-- Uniform `C⁰` approximation bound `|steinIndicatorSmoothApprox z ε w - steinIndicatorSol z w| ≤
4 * ε` for `0 < ε` and all `w : ℝ`. -/
theorem abs_steinIndicatorSmoothApprox_sub_le (z : ℝ) {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    |steinIndicatorSmoothApprox z ε w - steinIndicatorSol z w| ≤ 4 * ε :=
  (abs_steinIndicatorSmoothApprox_sub_le_two_mul z hε w).trans (by linarith)

/-- Whenever `0 < ε` and `ε < |w - z|`, `deriv (steinIndicatorSmoothApprox z ε) w` equals
`steinIndicatorDeriv z w`. -/
theorem deriv_steinIndicatorSmoothApprox_eq_of_lt_abs_sub {z ε w : ℝ} (hε : 0 < ε)
    (hw : ε < |w - z|) : deriv (steinIndicatorSmoothApprox z ε) w = steinIndicatorDeriv z w := by
  rw [deriv_steinIndicatorSmoothApprox z hε w, steinIndicatorSmoothDeriv_eq_of_lt_abs_sub hw]

/-- Pointwise convergence of `steinIndicatorSmoothApprox z (1 / (n + 1)) w` to
`steinIndicatorSol z w` as `n → ∞`. -/
theorem tendsto_steinIndicatorSmoothApprox (z w : ℝ) :
    Tendsto (fun n : ℕ ↦ steinIndicatorSmoothApprox z (1 / (n + 1 : ℝ)) w)
      atTop (nhds (steinIndicatorSol z w)) := by
  rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine ⟨N, fun n hn ↦ (Real.dist_eq _ _).trans_lt
    ((abs_steinIndicatorSmoothApprox_sub_le_two_mul z (by positivity) w).trans_lt ?_)⟩
  rw [mul_one_div, div_lt_iff₀ (by positivity)]
  exact ((div_lt_iff₀ hδ).mp
    (hN.trans_le (by exact_mod_cast le_trans hn (Nat.le_succ n)))).trans_eq (mul_comm _ _)

/-- Away from the kink (`w ≠ z`), `deriv (steinIndicatorSmoothApprox z (1 / (n + 1))) w` is
eventually constant and hence converges to `steinIndicatorDeriv z w` as `n → ∞`. -/
theorem tendsto_deriv_steinIndicatorSmoothApprox_of_ne {z w : ℝ} (hw : w ≠ z) :
    Tendsto (fun n : ℕ ↦ deriv (steinIndicatorSmoothApprox z (1 / (n + 1 : ℝ))) w)
      atTop (nhds (steinIndicatorDeriv z w)) := by
  have hpos : 0 < |w - z| := abs_pos.mpr (sub_ne_zero.mpr hw)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / |w - z|)
  refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
  refine (deriv_steinIndicatorSmoothApprox_eq_of_lt_abs_sub (by positivity) ?_).symm
  rw [div_lt_iff₀ (by positivity)]
  exact ((div_lt_iff₀ hpos).mp
    (hN.trans_le (by exact_mod_cast le_trans hn (Nat.le_succ n)))).trans_eq (mul_comm _ _)

end SmoothApprox

/-! ### 4. Sharpness of the Unit Indicator Jump and Non-Vacuity Witnesses -/

section Sharpness

/-- Concrete witness at `z = 0, v = 0, u = 1 / 10` showing that omitting the `+1` indicator jump
in `steinUpperFactor` makes the first-order Kink-Taylor remainder bound false. -/
theorem lt_abs_steinIndicatorSol_sub_without_jump :
    |((1 / 10 : ℝ) * steinIndicatorSol 0 (1 / 10) - 0 * steinIndicatorSol 0 0)| *
        |(1 / 10 : ℝ) - 0| <
      |steinIndicatorSol 0 (1 / 10) - steinIndicatorSol 0 0 -
        steinIndicatorDeriv 0 0 * ((1 / 10 : ℝ) - 0)| := by
  have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    have hq := gaussianQ_eq_one_sub_cdf 0; rw [gaussianQ_zero] at hq; linarith
  have hd0 : steinIndicatorDeriv 0 0 = 1 / 2 := by
    rw [steinIndicatorDeriv_of_le le_rfl, hcdf0]; ring
  have hdiff_le : steinIndicatorSol 0 (1 / 10) ≤ steinIndicatorSol 0 0 := by
    rw [steinIndicatorSol_eq_cdf_mul_millsRatio (by norm_num : (0 : ℝ) ≤ 1 / 10),
      steinIndicatorSol_eq_cdf_mul_millsRatio le_rfl]
    exact mul_le_mul_of_nonneg_left (antitone_millsRatio (by norm_num)) (by linarith)
  have hrhs : (1 / 20 : ℝ) ≤ |steinIndicatorSol 0 (1 / 10) - steinIndicatorSol 0 0 -
      steinIndicatorDeriv 0 0 * ((1 / 10 : ℝ) - 0)| :=
    (by linarith : (1 / 20 : ℝ) ≤ -(steinIndicatorSol 0 (1 / 10) - steinIndicatorSol 0 0 -
      steinIndicatorDeriv 0 0 * ((1 / 10 : ℝ) - 0))).trans (neg_le_abs _)
  have hsol_lt : steinIndicatorSol 0 (1 / 10) < 2 :=
    (steinIndicatorSol_le_sqrt_pi_div_two 0 (1 / 10)).trans_lt
      ((sqrt_lt' (by norm_num)).mpr (by linarith [pi_lt_four]))
  have hnn : 0 ≤ steinIndicatorSol 0 (1 / 10) := steinIndicatorSol_nonneg 0 (1 / 10)
  rw [zero_mul, sub_zero, sub_zero, abs_of_nonneg (by positivity),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]; linarith

/-- Replacing `steinUpperFactor z` by the continuous drift factor `w ↦ w * steinIndicatorSol z w`
falsifies the global Kink-Taylor remainder bound. -/
theorem not_forall_abs_steinIndicatorSol_sub_le_without_jump :
    ¬ ∀ z u v : ℝ,
      |steinIndicatorSol z u - steinIndicatorSol z v - steinIndicatorDeriv z v * (u - v)| ≤
        |u * steinIndicatorSol z u - v * steinIndicatorSol z v| * |u - v| := fun hall ↦
  (lt_abs_steinIndicatorSol_sub_without_jump.trans_le (hall 0 (1 / 10) 0)).false

/-- Right-hand limit of `steinUpperFactor z u - steinUpperFactor z z` at the kink `z` is `1`. -/
theorem tendsto_steinUpperFactor_sub_nhdsWithin_Ioi (z : ℝ) :
    Tendsto (fun u ↦ steinUpperFactor z u - steinUpperFactor z z)
      (nhdsWithin z (Ioi z)) (nhds 1) := by
  have hcont : Continuous (fun u ↦ u * steinIndicatorSol z u - z * steinIndicatorSol z z + 1) :=
    ((continuous_id.mul (continuous_steinIndicatorSol z)).sub
      continuous_const).add continuous_const
  have ht0 := (hcont.continuousAt (x := z)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi z))
  rw [sub_self, zero_add] at ht0; refine ht0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [steinUpperFactor_of_gt hu, steinUpperFactor_of_le le_rfl]; ring

/-- Asymptotic sharpness of the `+1` kink jump: for every `z : ℝ`, the normalized first-order
Taylor remainder `|f_z(u) - f_z(z) - f_z'(z)(u - z)| / (u - z)` converges to `1` as `u → z⁺`. -/
theorem tendsto_abs_steinIndicatorSol_sub_div_nhdsWithin_Ioi (z : ℝ) :
    Tendsto (fun u ↦ |steinIndicatorSol z u - steinIndicatorSol z z -
      steinIndicatorDeriv z z * (u - z)| / (u - z)) (nhdsWithin z (Ioi z)) (nhds 1) := by
  have hrem (u) (hu : z < u) : steinIndicatorSol z u - steinIndicatorSol z z -
      steinIndicatorDeriv z z * (u - z) =
      (∫ t in z..u, (t * steinIndicatorSol z t - z * steinIndicatorSol z z)) - (u - z) := by
    rw [steinIndicatorSol_remainder_eq_add_integral,
      show ∫ t in z..u, ((Set.Iic z).indicator (1 : ℝ → ℝ) t -
        (Set.Iic z).indicator (1 : ℝ → ℝ) z) =
        ∫ t in z..u, ((Set.Iic z).indicator (1 : ℝ → ℝ) t - 1) from
          intervalIntegral.integral_congr fun t _ ↦ by
            rw [indicator_of_mem (mem_Iic.mpr le_rfl), Pi.one_apply],
      intervalIntegral.integral_sub (intervalIntegrable_indicator_Iic z z u)
        intervalIntegrable_const, intervalIntegral_indicator_Iic_of_straddle le_rfl hu,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hc : Continuous (fun u ↦ u * steinIndicatorSol z u - z * steinIndicatorSol z z - 1) :=
    ((continuous_id.mul (continuous_steinIndicatorSol z)).sub continuous_const).sub
      continuous_const
  have hupper := (hc.continuousAt (x := z)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi z))
  rw [sub_self, zero_sub] at hupper
  have hquot : Tendsto (fun u ↦ (steinIndicatorSol z u - steinIndicatorSol z z -
      steinIndicatorDeriv z z * (u - z)) / (u - z)) (nhdsWithin z (Ioi z)) (nhds (-1)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (by filter_upwards [self_mem_nhdsWithin] with u (hu : z < u)
          rw [le_div_iff₀ (sub_pos.mpr hu), hrem u hu]
          linarith [(intervalIntegral_mul_steinIndicatorSol_sub_bounds z u z).1])
      (by filter_upwards [self_mem_nhdsWithin] with u (hu : z < u)
          rw [div_le_iff₀ (sub_pos.mpr hu), hrem u hu]
          linarith [(intervalIntegral_mul_steinIndicatorSol_sub_bounds z u z).2])
  have habs := hquot.abs; rw [show |(-1 : ℝ)| = 1 by norm_num] at habs
  refine habs.congr' ?_; filter_upwards [self_mem_nhdsWithin] with u (hu : z < u)
  rw [abs_div, abs_of_pos (sub_pos.mpr hu)]

end Sharpness

end ProbabilityTheory
