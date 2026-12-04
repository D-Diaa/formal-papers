module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Iterated Symmetric Boxcar/Tent Bump Functions on the Unit Circle

Reusable Fourier-analytic construction of compactly supported, continuous, even, nonnegative,
unit-mass bump functions on `ℝ` and `UnitAddCircle` (`AddCircle (1 : ℝ)`) obtained by convolving
symmetric tent kernels (self-convolved boxcars), together with exact `sinc^2`-product Fourier
coefficients, super-polynomial `J`-dependent coefficient decay, absolute Fourier summability,
and pointwise Fourier inversion under standard Lean axioms.

## Main declarations

- Definition, parity, and support: `AddCircle.iteratedBoxcarBump`,
  `AddCircle.iteratedBoxcarBump_of_not_valid`, `AddCircle.iteratedBoxcarBump_nonneg`,
  `AddCircle.iteratedBoxcarBump_even`, `AddCircle.iteratedBoxcarBump_eq_zero_of_distInt_ge`,
  `AddCircle.iteratedBoxcarBump_eq_zero_of_distInt_gt`, `AddCircle.iteratedBoxcarBump_support_Ioo`,
  `AddCircle.iteratedBoxcarBump_support`.
- Fourier coefficients and decay: `AddCircle.fourierCoeff_iteratedBoxcarBump`,
  `AddCircle.fourierCoeff_iteratedBoxcarBump_zero`, `AddCircle.integral_iteratedBoxcarBump`,
  `AddCircle.fourierCoeff_iteratedBoxcarBump_nonneg_real`,
  `AddCircle.fourierCoeff_iteratedBoxcarBump_le_one`,
  `AddCircle.fourierCoeff_iteratedBoxcarBump_decay`.
- Summability, inversion, and peak bounds: `AddCircle.summable_fourierCoeff_iteratedBoxcarBump`,
  `AddCircle.hasSum_fourier_series_iteratedBoxcarBump`,
  `AddCircle.hasSum_fourierCoeff_iteratedBoxcarBump`,
  `AddCircle.summable_fourierCoeff_re_iteratedBoxcarBump`,
  `AddCircle.tsum_fourierCoeff_re_iteratedBoxcarBump`, `AddCircle.iteratedBoxcarBump_zero_le`,
  `AddCircle.one_le_iteratedBoxcarBump_zero`.
- Existential summary and concrete witnesses: `AddCircle.exists_iteratedBoxcarBump`,
  `AddCircle.iteratedBoxcarBump_one_zero`, `AddCircle.iteratedBoxcarBump_one_quarter_delta`,
  `AddCircle.fourierCoeff_iteratedBoxcarBump_half_one_one`,
  `AddCircle.iteratedBoxcarBump_half_two_witness`.
-/

public section

open MeasureTheory Set Filter
open scoped Convolution Real

namespace AddCircle

noncomputable section

/-! ### Part 1: Symmetric Tent Kernels on `ℝ` -/

/-- Symmetric unit-mass tent kernel of half-width `w > 0` on `ℝ`, guarded to `0` when `w ≤ 0`.
For `0 < w`, `tentReal w x = w⁻¹ * max 0 (1 - |x| / w)` is the self-convolution of the
normalized boxcar `w⁻¹ • 1_{[-w/2, w/2]}`. -/
private def tentReal (w x : ℝ) : ℝ :=
  if 0 < w then w⁻¹ * max 0 (1 - |x| / w) else 0

/-- Definitional characterization of `tentReal`. -/
private theorem tentReal_def (w x : ℝ) :
    tentReal w x = if 0 < w then w⁻¹ * max 0 (1 - |x| / w) else 0 := by rfl

/-- Explicit formula for `tentReal` when `0 < w`. -/
private theorem tentReal_of_pos {w : ℝ} (hw : 0 < w) (x : ℝ) :
    tentReal w x = w⁻¹ * max 0 (1 - |x| / w) := by
  rw [tentReal_def, ite_eq_left_iff.mpr fun h ↦ absurd hw h]

/-- `tentReal` vanishes when `w ≤ 0`. -/
private theorem tentReal_of_nonpos {w : ℝ} (hw : w ≤ 0) (x : ℝ) : tentReal w x = 0 := by
  rw [tentReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hw)]

/-- `tentReal` is everywhere nonnegative. -/
private theorem tentReal_nonneg (w x : ℝ) : 0 ≤ tentReal w x := by
  by_cases hw : 0 < w
  · rw [tentReal_of_pos hw]; exact mul_nonneg (inv_nonneg.mpr hw.le) (le_max_left _ _)
  · simp [tentReal_of_nonpos (not_lt.mp hw)]

/-- `tentReal` is an even function of `x`. -/
private theorem tentReal_neg (w x : ℝ) : tentReal w (-x) = tentReal w x := by
  simp only [tentReal_def, abs_neg]

/-- At `x = 0`, `tentReal w 0 = w⁻¹` for `0 < w`. -/
private theorem tentReal_zero {w : ℝ} (hw : 0 < w) : tentReal w 0 = w⁻¹ := by
  simp [tentReal_of_pos hw]

/-- `tentReal w x ≤ w⁻¹` for `0 < w` and all `x : ℝ`. -/
private theorem tentReal_le_inv {w : ℝ} (hw : 0 < w) (x : ℝ) : tentReal w x ≤ w⁻¹ := by
  rw [tentReal_of_pos hw]
  have hmax : max 0 (1 - |x| / w) ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg (abs_nonneg x) hw.le])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr hw.le)

/-- `tentReal w x = 0` whenever `w ≤ |x|` (for `0 < w`). -/
private theorem tentReal_eq_zero_of_le {w x : ℝ} (hw : 0 < w) (hx : w ≤ |x|) :
    tentReal w x = 0 := by
  rw [tentReal_of_pos hw, max_eq_left (sub_nonpos.mpr ((one_le_div hw).mpr hx)), mul_zero]

/-- For `0 < w`, the support of `tentReal w` lies in the open interval `(-w, w)`. -/
private theorem support_tentReal_subset_Ioo {w : ℝ} (hw : 0 < w) :
    Function.support (tentReal w) ⊆ Set.Ioo (-w) w := fun x hx ↦ by
  by_contra hnot; apply hx; apply tentReal_eq_zero_of_le hw
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
  rcases hnot with hle | hge
  · exact (neg_le_abs x).trans' (by linarith)
  · exact hge.trans (le_abs_self x)

/-- For `0 < w`, the support of `tentReal w` lies in `[-w, w]`. -/
private theorem support_tentReal_subset {w : ℝ} (hw : 0 < w) :
    Function.support (tentReal w) ⊆ Set.Icc (-w) w :=
  (support_tentReal_subset_Ioo hw).trans Set.Ioo_subset_Icc_self

/-- `tentReal w` is continuous on `ℝ`. -/
private theorem continuous_tentReal (w : ℝ) : Continuous (tentReal w) := by
  by_cases hw : 0 < w
  · rw [show tentReal w = fun x ↦ w⁻¹ * max 0 (1 - |x| / w) from funext (tentReal_of_pos hw)]
    fun_prop
  · rw [show tentReal w = 0 from funext (tentReal_of_nonpos (not_lt.mp hw))]
    exact continuous_zero

/-- `tentReal w` has compact support on `ℝ`. -/
private theorem hasCompactSupport_tentReal (w : ℝ) : HasCompactSupport (tentReal w) := by
  by_cases hw : 0 < w
  · exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_tentReal_subset hw)
  · rw [show tentReal w = 0 from funext (tentReal_of_nonpos (not_lt.mp hw))]; exact .zero

/-- `tentReal w` is Lebesgue integrable on `ℝ`. -/
private theorem integrable_tentReal (w : ℝ) : Integrable (tentReal w) :=
  (continuous_tentReal w).integrable_of_hasCompactSupport (hasCompactSupport_tentReal w)

private lemma tentReal_eqOn_Icc_nonneg {w : ℝ} (hw : 0 < w) :
    Set.EqOn (tentReal w) (fun x ↦ w⁻¹ * (1 - x / w)) (Set.Icc 0 w) := fun x hx ↦ by
  rw [tentReal_of_pos hw, abs_of_nonneg hx.1,
    max_eq_right (sub_nonneg.mpr ((div_le_one hw).mpr hx.2))]

/-- `tentReal w` has total integral `1` on `ℝ` for `0 < w`. -/
private theorem integral_tentReal {w : ℝ} (hw : 0 < w) : ∫ x : ℝ, tentReal w x = 1 := by
  have hcompl : ∀ x : ℝ, x ∉ Set.Ioc (-w) w → tentReal w x = 0 := fun x hx ↦ by_contra fun hne ↦
    hx (Set.Ioo_subset_Ioc_self (support_tentReal_subset_Ioo hw hne))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by linarith : -w ≤ w),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (integrable_tentReal w).intervalIntegrable (integrable_tentReal w).intervalIntegrable]
  have hleft : ∫ x in (-w)..0, tentReal w x = ∫ x in 0..w, tentReal w x := by
    rw [intervalIntegral.integral_congr fun x _ ↦ (tentReal_neg w x).symm,
      intervalIntegral.integral_comp_neg]; simp only [neg_zero, neg_neg]
  have hright : ∫ x in 0..w, tentReal w x = ∫ x in 0..w, w⁻¹ * (1 - x / w) :=
    intervalIntegral.integral_congr fun x hx ↦
      tentReal_eqOn_Icc_nonneg hw (Set.uIcc_of_le hw.le ▸ hx)
  rw [hleft, ← two_mul, hright]
  let F : ℝ → ℝ := fun x ↦ w⁻¹ * (x - x ^ 2 / (2 * w))
  have hderiv : ∀ x ∈ Set.uIcc 0 w, HasDerivAt F (w⁻¹ * (1 - x / w)) x := fun x _ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * w)) (2 * x / (2 * w)) x := by
      simpa using (hasDerivAt_pow 2 x).div_const (2 * w)
    exact (((hasDerivAt_id x).sub hsq).const_mul w⁻¹).congr_deriv (by field_simp [hw.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 w)]
  simp only [F]; field_simp [hw.ne']; ring

private lemma integrable_ofReal_mul_fourier {f g : ℝ → ℝ} (hf : Integrable f) (hg : Continuous g)
    (k : ℤ) :
    Integrable (fun x : ℝ ↦ (f x : ℂ) * fourier (-k) ((g x : ℝ) : UnitAddCircle)) := by
  have hfC : Integrable (fun x : ℝ ↦ (f x : ℂ)) := hf.ofReal
  have he : AEStronglyMeasurable (fun x : ℝ ↦ fourier (-k) ((g x : ℝ) : UnitAddCircle)) :=
    ((fourier (-k)).continuous.comp ((AddCircle.continuous_mk' 1).comp hg)).aestronglyMeasurable
  simpa only [mul_comm] using hfC.bdd_mul he (ae_of_all _ fun x ↦ by
    change ‖fourier (-k) ((g x : ℝ) : UnitAddCircle)‖ ≤ (1 : ℝ)
    rw [fourier_apply, Circle.norm_coe])

private lemma fourier_neg_add_fourier_self (k : ℤ) (x : ℝ) :
    fourier (-k) (x : UnitAddCircle) + fourier (-k) ((-x : ℝ) : UnitAddCircle) =
      ((2 * Real.cos (2 * Real.pi * k * x) : ℝ) : ℂ) := by
  rw [fourier_coe_apply, fourier_coe_apply,
    show (2 : ℂ) * Real.pi * Complex.I * (-k : ℤ) * x / (1 : ℝ) =
      ((-(2 * Real.pi * k * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (2 : ℂ) * Real.pi * Complex.I * (-k : ℤ) * (-x : ℝ) / (1 : ℝ) =
      ((2 * Real.pi * k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  push_cast; ring

private lemma fourierTransform_tentReal_ne_zero {w : ℝ} (hw : 0 < w) {k : ℤ} (hk : k ≠ 0) :
    ∫ x : ℝ, (tentReal w x : ℂ) * fourier (-k) (x : UnitAddCircle) =
      ((Real.sinc (Real.pi * w * k) ^ 2 : ℝ) : ℂ) := by
  have hcompl : ∀ x : ℝ, x ∉ Set.Ioc (-w) w →
      (tentReal w x : ℂ) * fourier (-k) (x : UnitAddCircle) = 0 := fun x hx ↦ by
    have h0 : tentReal w x = 0 := by_contra fun hne ↦
      hx (Set.Ioo_subset_Ioc_self (support_tentReal_subset_Ioo hw hne))
    simp [h0]
  have hcid : Continuous (fun x : ℝ ↦ x) := continuous_id
  have hint_c := integrable_ofReal_mul_fourier (integrable_tentReal w) hcid k
  have hint_cn := integrable_ofReal_mul_fourier (integrable_tentReal w) continuous_neg k
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by linarith : -w ≤ w),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      hint_c.intervalIntegrable hint_c.intervalIntegrable]
  have hleft :
      ∫ x in (-w)..0, (tentReal w x : ℂ) * fourier (-k) (x : UnitAddCircle) =
        ∫ x in 0..w, (tentReal w x : ℂ) * fourier (-k) ((-x : ℝ) : UnitAddCircle) := by
    rw [intervalIntegral.integral_congr (g := fun x ↦
          (tentReal w (-x) : ℂ) * fourier (-k) ((-(-x) : ℝ) : UnitAddCircle))
          (fun x _ ↦ by dsimp only; rw [tentReal_neg, neg_neg]),
        intervalIntegral.integral_comp_neg
          (fun x : ℝ ↦ (tentReal w x : ℂ) * fourier (-k) ((-x : ℝ) : UnitAddCircle))]
    simp only [neg_zero, neg_neg]
  rw [hleft, ← intervalIntegral.integral_add hint_cn.intervalIntegrable hint_c.intervalIntegrable,
    intervalIntegral.integral_congr (g := fun x ↦
        ((tentReal w x * (2 * Real.cos (2 * Real.pi * k * x)) : ℝ) : ℂ)) (fun x _ ↦ by
      dsimp only; rw [← mul_add, add_comm (fourier (-k) _), fourier_neg_add_fourier_self]
      push_cast; rfl),
    intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_congr
      (g := fun x ↦ 2 * w⁻¹ * ((1 - x / w) * Real.cos (2 * Real.pi * k * x))) (fun x hx ↦ by
        dsimp only; rw [tentReal_eqOn_Icc_nonneg hw (Set.uIcc_of_le hw.le ▸ hx)]; ring),
    intervalIntegral.integral_const_mul]
  let α : ℝ := 2 * Real.pi * k
  have hα : α ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
  let G : ℝ → ℝ := fun x ↦
    (1 - x / w) * Real.sin (α * x) / α - Real.cos (α * x) / (w * α ^ 2)
  have hderiv :
      ∀ x ∈ Set.uIcc 0 w, HasDerivAt G ((1 - x / w) * Real.cos (α * x)) x := fun x _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (α * t)) (Real.cos (α * x) * α) x :=
      (Real.hasDerivAt_sin (α * x)).comp x hmul
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (α * t)) (-Real.sin (α * x) * α) x :=
      (Real.hasDerivAt_cos (α * x)).comp x hmul
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t / w) (-w⁻¹) x := by
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / w) (1 / w) x := by
        simpa using (hasDerivAt_id x).div_const w
      convert (hasDerivAt_const x (1 : ℝ)).sub hdiv using 1; ring
    exact (((hlin.mul hsin).div_const α).sub (hcos.div_const (w * α ^ 2))).congr_deriv
      (by field_simp [hw.ne', hα]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 w)]
  simp only [G, mul_zero, Real.sin_zero, Real.cos_zero, zero_div, sub_zero]
  rw [Real.sinc_of_ne_zero
    (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hw.ne') (Int.cast_ne_zero.mpr hk))]
  have hcos2 : 1 - Real.cos (α * w) = 2 * Real.sin (Real.pi * w * k) ^ 2 := by
    rw [show α * w = 2 * (Real.pi * w * k) by dsimp only [α]; ring, Real.sin_sq_eq_half_sub]; ring
  rw [show ((1 - w / w) * Real.sin (α * w) / α - Real.cos (α * w) / (w * α ^ 2)) -
        (0 - 1 / (w * α ^ 2)) = (1 - Real.cos (α * w)) / (w * α ^ 2) by
      rw [div_self hw.ne']; ring,
    hcos2]; dsimp only [α]; field_simp [hw.ne', Real.pi_ne_zero, Int.cast_ne_zero.mpr hk]

/-- Exact Fourier transform of `tentReal w` for `0 < w` and any `k : ℤ`. -/
private theorem fourierTransform_tentReal {w : ℝ} (hw : 0 < w) (k : ℤ) :
    ∫ x : ℝ, (tentReal w x : ℂ) * fourier (-k) (x : UnitAddCircle) =
      ((Real.sinc (Real.pi * w * k) ^ 2 : ℝ) : ℂ) := by
  by_cases hk : k = 0
  · subst hk
    simp only [neg_zero, fourier_zero, mul_one, Int.cast_zero, mul_zero, Real.sinc_zero, one_pow,
      Complex.ofReal_one, integral_complex_ofReal, integral_tentReal hw]
  · exact fourierTransform_tentReal_ne_zero hw hk

/-! ### Part 2: Iterated Convolution of Tent Kernels on `ℝ` -/

/-- Iterated convolution of symmetric tent kernels `tentReal w` along a list `ws : List ℝ`
(guarded to `0` on `[]`). -/
private def iteratedTentReal : List ℝ → ℝ → ℝ
  | [] => fun _ ↦ 0
  | [w] => tentReal w
  | w :: w' :: ws =>
      MeasureTheory.convolution (tentReal w) (iteratedTentReal (w' :: ws))
        (ContinuousLinearMap.mul ℝ ℝ) volume

/-- `iteratedTentReal []` is identically zero. -/
private theorem iteratedTentReal_nil (x : ℝ) : iteratedTentReal [] x = 0 := by rfl

/-- `iteratedTentReal [w]` equals `tentReal w`. -/
private theorem iteratedTentReal_singleton (w x : ℝ) :
    iteratedTentReal [w] x = tentReal w x := by rfl

/-- Definitional convolution equation for `iteratedTentReal` on lists of length at least `2`. -/
private theorem iteratedTentReal_cons_cons (w w' : ℝ) (ws : List ℝ) :
    iteratedTentReal (w :: w' :: ws) =
      MeasureTheory.convolution (tentReal w) (iteratedTentReal (w' :: ws))
        (ContinuousLinearMap.mul ℝ ℝ) volume := by rfl

/-- Convolution characterization for `iteratedTentReal (w :: ws)` when `ws ≠ []`. -/
private theorem iteratedTentReal_cons_eq_convolution {w : ℝ} {ws : List ℝ} (hws : ws ≠ []) :
    iteratedTentReal (w :: ws) =
      MeasureTheory.convolution (tentReal w) (iteratedTentReal ws)
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
  cases ws with
  | nil => exact (hws rfl).elim
  | cons w' rest => exact iteratedTentReal_cons_cons w w' rest

/-- `iteratedTentReal ws` has compact support on `ℝ` for every `ws : List ℝ`. -/
private theorem hasCompactSupport_iteratedTentReal (ws : List ℝ) :
    HasCompactSupport (iteratedTentReal ws) := by
  match ws with
  | [] => rw [show iteratedTentReal [] = 0 from funext iteratedTentReal_nil]; exact .zero
  | [w] =>
      rw [show iteratedTentReal [w] = tentReal w from funext (iteratedTentReal_singleton w)]
      exact hasCompactSupport_tentReal w
  | w :: w' :: rest =>
      rw [iteratedTentReal_cons_cons]
      exact (hasCompactSupport_tentReal w).convolution (ContinuousLinearMap.mul ℝ ℝ)
        (hasCompactSupport_iteratedTentReal (w' :: rest))

/-- `iteratedTentReal ws` is continuous on `ℝ` for every `ws : List ℝ`. -/
private theorem continuous_iteratedTentReal (ws : List ℝ) : Continuous (iteratedTentReal ws) := by
  match ws with
  | [] =>
      rw [show iteratedTentReal [] = 0 from funext iteratedTentReal_nil]; exact continuous_zero
  | [w] =>
      rw [show iteratedTentReal [w] = tentReal w from funext (iteratedTentReal_singleton w)]
      exact continuous_tentReal w
  | w :: w' :: rest =>
      rw [iteratedTentReal_cons_cons]
      exact (hasCompactSupport_tentReal w).continuous_convolution_left
        (ContinuousLinearMap.mul ℝ ℝ) (continuous_tentReal w)
        (continuous_iteratedTentReal (w' :: rest)).locallyIntegrable

/-- `iteratedTentReal ws` is Lebesgue integrable on `ℝ`. -/
private theorem integrable_iteratedTentReal (ws : List ℝ) : Integrable (iteratedTentReal ws) :=
  (continuous_iteratedTentReal ws).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedTentReal ws)

/-- `iteratedTentReal ws` is everywhere nonnegative. -/
private theorem iteratedTentReal_nonneg (ws : List ℝ) (x : ℝ) : 0 ≤ iteratedTentReal ws x := by
  match ws with
  | [] => rw [iteratedTentReal_nil]
  | [w] => exact tentReal_nonneg w x
  | w :: w' :: rest =>
      rw [iteratedTentReal_cons_cons, convolution_def]
      refine integral_nonneg fun t ↦ ?_
      simp only [ContinuousLinearMap.mul_apply']
      exact mul_nonneg (tentReal_nonneg w t) (iteratedTentReal_nonneg (w' :: rest) (x - t))

/-- `iteratedTentReal ws` is an even function on `ℝ`. -/
private theorem iteratedTentReal_neg (ws : List ℝ) (x : ℝ) :
    iteratedTentReal ws (-x) = iteratedTentReal ws x := by
  match ws with
  | [] => simp [iteratedTentReal_nil]
  | [w] => exact tentReal_neg w x
  | w :: w' :: rest =>
      rw [iteratedTentReal_cons_cons]
      exact MeasureTheory.convolution_neg_of_neg_eq (ContinuousLinearMap.mul ℝ ℝ)
        (Eventually.of_forall (tentReal_neg w))
        (Eventually.of_forall (iteratedTentReal_neg (w' :: rest)))

/-- When all radii in `ws` are positive, `support (iteratedTentReal ws)` lies in
`(-ws.sum, ws.sum)`. -/
private theorem support_iteratedTentReal_subset_Ioo {ws : List ℝ} (hws : ∀ w ∈ ws, 0 < w) :
    Function.support (iteratedTentReal ws) ⊆ Set.Ioo (-ws.sum) ws.sum := by
  match ws with
  | [] => intro x hx; simp [iteratedTentReal_nil] at hx
  | [w] =>
      rw [show iteratedTentReal [w] = tentReal w from funext (iteratedTentReal_singleton w)]
      simpa [List.sum_singleton] using support_tentReal_subset_Ioo (hws w (by simp))
  | w :: w' :: rest =>
      rw [iteratedTentReal_cons_cons]
      refine (MeasureTheory.support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans ?_
      rintro x ⟨a, ha, b, hb, rfl⟩
      have ha' := support_tentReal_subset_Ioo (hws w (by simp)) ha
      have hb' := support_iteratedTentReal_subset_Ioo (fun u hu ↦ hws u (by simp [hu])) hb
      simp only [List.sum_cons, Set.mem_Ioo] at ha' hb' ⊢
      exact ⟨by linarith, by linarith⟩

/-- When all radii in `ws` are positive and `ws.sum ≤ R`, `support (iteratedTentReal ws)` lies
in `[-R, R]`. -/
private theorem support_iteratedTentReal_subset {ws : List ℝ} (hws : ∀ w ∈ ws, 0 < w) {R : ℝ}
    (hR : ws.sum ≤ R) : Function.support (iteratedTentReal ws) ⊆ Set.Icc (-R) R :=
  (support_iteratedTentReal_subset_Ioo hws).trans fun _ hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- When all radii in `ws` are positive and `ws.sum ≤ R`, `iteratedTentReal ws x = 0` whenever
`R ≤ |x|`. -/
private theorem iteratedTentReal_eq_zero_of_le {ws : List ℝ} (hws : ∀ w ∈ ws, 0 < w) {R x : ℝ}
    (hR : ws.sum ≤ R) (hx : R ≤ |x|) : iteratedTentReal ws x = 0 := by
  by_contra hne; have hmem := support_iteratedTentReal_subset_Ioo hws hne
  rw [Set.mem_Ioo] at hmem; rcases le_abs.mp hx with hx' | hx' <;> linarith [hmem.1, hmem.2]

/-- Total mass of `iteratedTentReal ws` is `1` for any nonempty list `ws` of positive radii. -/
private theorem integral_iteratedTentReal {ws : List ℝ} (hws : ws ≠ [])
    (hws_pos : ∀ w ∈ ws, 0 < w) : ∫ x : ℝ, iteratedTentReal ws x = 1 := by
  match ws with
  | [] => exact (hws rfl).elim
  | [w] => simpa only [iteratedTentReal_singleton] using integral_tentReal (hws_pos w (by simp))
  | w :: w' :: rest =>
      rw [iteratedTentReal_cons_cons,
        MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
          (integrable_tentReal w) (integrable_iteratedTentReal (w' :: rest))]
      simp only [ContinuousLinearMap.mul_apply']
      rw [integral_tentReal (hws_pos w (by simp)),
        integral_iteratedTentReal (List.cons_ne_nil w' rest) fun u hu ↦ hws_pos u (by simp [hu]),
        mul_one]

private lemma fourier_coe_add (n : ℤ) (a b : ℝ) :
    fourier n ((a + b : ℝ) : UnitAddCircle) =
      fourier n (a : UnitAddCircle) * fourier n (b : UnitAddCircle) := by
  simp_rw [fourier_coe_apply, Complex.ofReal_add, mul_add, add_div, Complex.exp_add]

/-- Exact Fourier transform of `iteratedTentReal ws` as a product of `sinc^2` factors. -/
private theorem fourierTransform_iteratedTentReal {ws : List ℝ} (hws : ws ≠ [])
    (hws_pos : ∀ w ∈ ws, 0 < w) (k : ℤ) :
    ∫ x : ℝ, (iteratedTentReal ws x : ℂ) * fourier (-k) (x : UnitAddCircle) =
      (((ws.map fun w ↦ Real.sinc (Real.pi * w * k) ^ 2).prod : ℝ) : ℂ) := by
  match ws with
  | [] => exact (hws rfl).elim
  | [w] =>
      simp only [List.map_singleton, List.prod_singleton, iteratedTentReal_singleton]
      exact fourierTransform_tentReal (hws_pos w (by simp)) k
  | w :: w' :: rest =>
      have hw : 0 < w := hws_pos w (by simp)
      have htail : ∀ u ∈ w' :: rest, 0 < u := fun u hu ↦ hws_pos u (by simp [hu])
      let e : ℝ → ℂ := fun x ↦ fourier (-k) (x : UnitAddCircle)
      let fc : ℝ → ℂ := fun t ↦ (tentReal w t : ℂ) * e t
      let gc : ℝ → ℂ := fun u ↦ (iteratedTentReal (w' :: rest) u : ℂ) * e u
      have hcid : Continuous (fun x : ℝ ↦ x) := continuous_id
      have hfc : Integrable fc := integrable_ofReal_mul_fourier (integrable_tentReal w) hcid k
      have hgc : Integrable gc :=
        integrable_ofReal_mul_fourier (integrable_iteratedTentReal (w' :: rest)) hcid k
      have hpt : ∀ x : ℝ, (iteratedTentReal (w :: w' :: rest) x : ℂ) * e x =
          (fc ⋆[ContinuousLinearMap.mul ℂ ℂ] gc) x := fun x ↦ by
        rw [iteratedTentReal_cons_cons, convolution_def, convolution_def]
        simp only [ContinuousLinearMap.mul_apply']
        rw [← integral_complex_ofReal, ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        have headd : e x = e t * e (x - t) := by
          dsimp only [e]; rw [← fourier_coe_add (-k) t (x - t), add_sub_cancel]
        rw [headd]; push_cast; dsimp only [fc, gc]; ring
      have hconv := MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hfc hgc
      simp only [ContinuousLinearMap.mul_apply'] at hconv
      rw [integral_congr_ae (ae_of_all _ hpt), hconv, fourierTransform_tentReal hw k,
        fourierTransform_iteratedTentReal (List.cons_ne_nil w' rest) htail k]
      simp only [List.map_cons, List.prod_cons, Complex.ofReal_mul]

/-- Pointwise bound `iteratedTentReal (w :: ws) x ≤ w⁻¹` when all entries are positive. -/
private theorem iteratedTentReal_le_head_inv {w : ℝ} {ws : List ℝ} (hw : 0 < w)
    (hws : ∀ u ∈ ws, 0 < u) (x : ℝ) : iteratedTentReal (w :: ws) x ≤ w⁻¹ := by
  cases ws with
  | nil => exact tentReal_le_inv hw x
  | cons w' rest =>
      rw [iteratedTentReal_cons_cons, convolution_def]; simp only [ContinuousLinearMap.mul_apply']
      have hex : Integrable (fun t ↦ tentReal w t * iteratedTentReal (w' :: rest) (x - t)) :=
        (hasCompactSupport_tentReal w).convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
          (continuous_tentReal w) (continuous_iteratedTentReal (w' :: rest)).locallyIntegrable x
      have hint_r : Integrable (fun t ↦ w⁻¹ * iteratedTentReal (w' :: rest) (x - t)) :=
        ((integrable_iteratedTentReal (w' :: rest)).comp_sub_left x).const_mul w⁻¹
      refine (integral_mono hex hint_r fun t ↦ mul_le_mul_of_nonneg_right (tentReal_le_inv hw t)
        (iteratedTentReal_nonneg (w' :: rest) (x - t))).trans_eq ?_
      rw [integral_const_mul, integral_sub_left_eq_self,
        integral_iteratedTentReal (List.cons_ne_nil w' rest) hws, mul_one]

/-- Value bound at `0` for `iteratedTentReal ws` when `ws ≠ []` has positive entries. -/
private theorem iteratedTentReal_zero_le {ws : List ℝ} (hws : ws ≠ [])
    (hws_pos : ∀ w ∈ ws, 0 < w) : iteratedTentReal ws 0 ≤ (ws.head hws)⁻¹ := by
  cases ws with
  | nil => exact (hws rfl).elim
  | cons w _ =>
      exact iteratedTentReal_le_head_inv (hws_pos w (by simp))
        (fun u hu ↦ hws_pos u (by simp [hu])) 0

/-! ### Part 3: Radii, Lifted Unit-Circle Bump, Decay, and Fourier Series -/

/-- Radius schedule for the `J`-fold iterated boxcar/tent bump: `1 / 2` for `J ≤ 1` and
`1 / (4 * (j + 1)^2)` for `J ≥ 2`. -/
private def boxcarRadius (J j : ℕ) : ℝ :=
  if J ≤ 1 then 1 / 2 else 1 / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)

/-- Definitional characterization of `boxcarRadius`. -/
private theorem boxcarRadius_def (J j : ℕ) :
    boxcarRadius J j = if J ≤ 1 then 1 / 2 else 1 / (4 * ((j + 1 : ℕ) : ℝ) ^ 2) := by rfl

/-- `boxcarRadius J j` is strictly positive for all `J, j : ℕ`. -/
private theorem boxcarRadius_pos (J j : ℕ) : 0 < boxcarRadius J j := by
  rw [boxcarRadius_def]; split_ifs <;> positivity

/-- For `J = 1`, `boxcarRadius 1 j = 1 / 2`. -/
private theorem boxcarRadius_one (j : ℕ) : boxcarRadius 1 j = 1 / 2 := by
  rw [boxcarRadius_def, ite_eq_left_iff.mpr (by omega)]

/-- For `2 ≤ J`, `boxcarRadius J j = 1 / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)`. -/
private theorem boxcarRadius_of_two_le {J : ℕ} (hJ : 2 ≤ J) (j : ℕ) :
    boxcarRadius J j = 1 / (4 * ((j + 1 : ℕ) : ℝ) ^ 2) := by
  rw [boxcarRadius_def, ite_eq_right_iff.mpr (by omega)]

/-- The initial radius satisfies `1 / 4 ≤ boxcarRadius J 0` for every `J : ℕ`. -/
private theorem boxcarRadius_zero_ge (J : ℕ) : 1 / 4 ≤ boxcarRadius J 0 := by
  rw [boxcarRadius_def]; split_ifs <;> norm_num

/-- The sum of the first `J` boxcar radii is at most `1 / 2`. -/
private theorem sum_boxcarRadius_le (J : ℕ) : ∑ j ∈ Finset.range J, boxcarRadius J j ≤ 1 / 2 := by
  rcases le_or_gt J 1 with hJ | hJ
  · interval_cases J <;> simp [boxcarRadius_one]
  · obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := ⟨J - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have h0 : boxcarRadius (m + 1) 0 = 1 / 4 := by rw [boxcarRadius_of_two_le hJ 0]; norm_num
    have htail : ∑ j ∈ Finset.range m, boxcarRadius (m + 1) (j + 1) ≤ (1 / 4 : ℝ) *
        ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [boxcarRadius_of_two_le hJ (j + 1),
        show ((j + 1 + 1 : ℕ) : ℝ) = (j : ℝ) + 2 by push_cast; ring,
        show (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 by push_cast; ring]
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      rw [show 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) = 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) by
          field_simp [hj1.ne', hj2.ne']; ring,
        show 1 / (4 * ((j : ℝ) + 2) ^ 2) = (1 / 4) * (1 / ((j : ℝ) + 2) ^ 2) by field_simp]
      gcongr; nlinarith
    have htel :
        ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1)) ≤ 1 := by
      rw [Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) m]
      simp only [CharP.cast_eq_zero, zero_add, div_one, sub_le_self_iff]; positivity
    linarith [htail.trans (by nlinarith : (1 / 4 : ℝ) * _ ≤ 1 / 4)]

private def bumpList (δ : ℝ) (J : ℕ) : List ℝ := List.ofFn fun j : Fin J ↦ δ * boxcarRadius J j

private lemma bumpList_ne_nil {δ : ℝ} {J : ℕ} (hJ : 1 ≤ J) : bumpList δ J ≠ [] := by
  cases J with | zero => omega | succ n => simp [bumpList]

private lemma bumpList_pos {δ : ℝ} (hδ0 : 0 < δ) {J : ℕ} : ∀ w ∈ bumpList δ J, 0 < w := by
  intro w hw; simp only [bumpList, List.mem_ofFn] at hw
  obtain ⟨j, rfl⟩ := hw; exact mul_pos hδ0 (boxcarRadius_pos J j)

private lemma bumpList_sum_le {δ : ℝ} (hδ0 : 0 < δ) (J : ℕ) : (bumpList δ J).sum ≤ δ / 2 := by
  dsimp only [bumpList]; rw [List.sum_ofFn, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  nlinarith [sum_boxcarRadius_le J]

private lemma bumpList_head_inv {δ : ℝ} (hδ0 : 0 < δ) {J : ℕ} (hJ : 1 ≤ J) :
    ((bumpList δ J).head (bumpList_ne_nil hJ))⁻¹ ≤ 4 / δ := by
  have hhead : (bumpList δ J).head (bumpList_ne_nil hJ) = δ * boxcarRadius J 0 := by
    cases J with | zero => omega | succ n => simp [bumpList]
  rw [hhead]
  have hlow : δ / 4 ≤ δ * boxcarRadius J 0 := by nlinarith [boxcarRadius_zero_ge J]
  simpa [div_eq_mul_inv, mul_comm] using inv_anti₀ (div_pos hδ0 (by norm_num)) hlow

private lemma iteratedTentReal_bumpList_half_eq_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (J : ℕ) {x : ℝ} (hx : |x| = 1 / 2) : iteratedTentReal (bumpList δ J) x = 0 :=
  iteratedTentReal_eq_zero_of_le (bumpList_pos hδ0) (bumpList_sum_le hδ0 J) (by linarith)

private lemma liftIco_continuous_bump {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (J : ℕ) :
    Continuous (AddCircle.liftIco (1 : ℝ) (-1 / 2) (iteratedTentReal (bumpList δ J))) := by
  refine AddCircle.liftIco_continuous ?_ (continuous_iteratedTentReal _).continuousOn
  rw [iteratedTentReal_bumpList_half_eq_zero hδ0 hδ1 J (by norm_num),
    iteratedTentReal_bumpList_half_eq_zero hδ0 hδ1 J (by norm_num)]

/-- Continuous unit-circle bump function of width parameter `δ ∈ (0, 1)` and order `J ≥ 1`,
obtained by wrapping the `J`-fold symmetric tent convolution from `[-1/2, 1/2)` to
`UnitAddCircle`. Guarded to `0` outside `0 < δ ∧ δ < 1 ∧ 1 ≤ J`. -/
def iteratedBoxcarBump (δ : ℝ) (J : ℕ) : C(UnitAddCircle, ℝ) :=
  if h : 0 < δ ∧ δ < 1 ∧ 1 ≤ J then
    ⟨AddCircle.liftIco (1 : ℝ) (-1 / 2) (iteratedTentReal (bumpList δ J)),
      liftIco_continuous_bump h.1 h.2.1 J⟩
  else 0

/-- Definitional characterization of `AddCircle.iteratedBoxcarBump`. -/
private theorem iteratedBoxcarBump_def (δ : ℝ) (J : ℕ) :
    ⇑(iteratedBoxcarBump δ J) =
      if 0 < δ ∧ δ < 1 ∧ 1 ≤ J then
        AddCircle.liftIco (1 : ℝ) (-1 / 2)
          (iteratedTentReal (List.ofFn fun j : Fin J ↦ δ * boxcarRadius J j))
      else 0 := by
  ext y; rw [iteratedBoxcarBump]; split_ifs <;> rfl

/-- Pointwise evaluation of `AddCircle.iteratedBoxcarBump`. -/
private theorem iteratedBoxcarBump_apply (δ : ℝ) (J : ℕ) (y : UnitAddCircle) :
    iteratedBoxcarBump δ J y =
      if 0 < δ ∧ δ < 1 ∧ 1 ≤ J then
        AddCircle.liftIco (1 : ℝ) (-1 / 2)
          (iteratedTentReal (List.ofFn fun j : Fin J ↦ δ * boxcarRadius J j)) y
      else 0 := by
  rw [congrFun (iteratedBoxcarBump_def δ J) y]; split_ifs <;> rfl

/-- `iteratedBoxcarBump` vanishes outside `0 < δ ∧ δ < 1 ∧ 1 ≤ J`. -/
@[simp]
theorem iteratedBoxcarBump_of_not_valid {δ : ℝ} {J : ℕ} (h : ¬ (0 < δ ∧ δ < 1 ∧ 1 ≤ J)) :
    iteratedBoxcarBump δ J = 0 := by
  ext y; rw [iteratedBoxcarBump_apply, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; rfl

/-- Evaluation of `iteratedBoxcarBump δ J` at `(x : UnitAddCircle)` for `x ∈ [-1/2, 1/2]`. -/
private theorem iteratedBoxcarBump_coe_apply {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 1 ≤ J) {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    iteratedBoxcarBump δ J (x : UnitAddCircle) =
      iteratedTentReal (List.ofFn fun j : Fin J ↦ δ * boxcarRadius J j) x := by
  rw [iteratedBoxcarBump_apply, ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hδ0, hδ1, hJ⟩).elim]
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hcoe : ((1 / 2 : ℝ) : UnitAddCircle) = ((-1 / 2 : ℝ) : UnitAddCircle) := by
      rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, AddCircle.coe_add_period]
    rw [hcoe, AddCircle.liftIco_coe_apply (by norm_num)]
    change iteratedTentReal (bumpList δ J) (-1 / 2) = iteratedTentReal (bumpList δ J) (1 / 2)
    rw [iteratedTentReal_bumpList_half_eq_zero hδ0 hδ1 J (by norm_num),
      iteratedTentReal_bumpList_half_eq_zero hδ0 hδ1 J (by norm_num)]
  · exact AddCircle.liftIco_coe_apply ⟨hx.1, by linarith⟩

private lemma exists_coe_Icc_half (y : UnitAddCircle) :
    ∃ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (x : UnitAddCircle) = y := by
  have hy : y ∈ (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    rw [AddCircle.coe_image_Ico_eq (1 : ℝ) (-1 / 2)]; exact Set.mem_univ y
  obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, ⟨hx.1, by linarith [hx.2]⟩, rfl⟩

/-- `iteratedBoxcarBump δ J` is everywhere nonnegative on `UnitAddCircle`. -/
theorem iteratedBoxcarBump_nonneg (δ : ℝ) (J : ℕ) (y : UnitAddCircle) :
    0 ≤ iteratedBoxcarBump δ J y := by
  by_cases hv : 0 < δ ∧ δ < 1 ∧ 1 ≤ J
  · obtain ⟨x, hx, rfl⟩ := exists_coe_Icc_half y
    rw [iteratedBoxcarBump_coe_apply hv.1 hv.2.1 hv.2.2 hx]; exact iteratedTentReal_nonneg _ x
  · rw [iteratedBoxcarBump_of_not_valid hv]; rfl

/-- `iteratedBoxcarBump δ J` is an even function on `UnitAddCircle`. -/
@[simp, grind =]
theorem iteratedBoxcarBump_even (δ : ℝ) (J : ℕ) (y : UnitAddCircle) :
    iteratedBoxcarBump δ J (-y) = iteratedBoxcarBump δ J y := by
  by_cases hv : 0 < δ ∧ δ < 1 ∧ 1 ≤ J
  · obtain ⟨x, hx, rfl⟩ := exists_coe_Icc_half y
    have hnx : -x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [← AddCircle.coe_neg, iteratedBoxcarBump_coe_apply hv.1 hv.2.1 hv.2.2 hnx,
      iteratedBoxcarBump_coe_apply hv.1 hv.2.1 hv.2.2 hx, iteratedTentReal_neg]
  · rw [iteratedBoxcarBump_of_not_valid hv]; rfl

/-- Strict open-interval vanishing: `iteratedBoxcarBump δ J (t : UnitAddCircle) = 0` whenever
`δ / 2 ≤ Real.distInt t`. -/
theorem iteratedBoxcarBump_eq_zero_of_distInt_ge (δ : ℝ) (J : ℕ) {t : ℝ}
    (ht : δ / 2 ≤ Real.distInt t) : iteratedBoxcarBump δ J (t : UnitAddCircle) = 0 := by
  by_cases hv : 0 < δ ∧ δ < 1 ∧ 1 ≤ J
  · let x : ℝ := t - (round t : ℝ)
    have hcoe : (t : UnitAddCircle) = (x : UnitAddCircle) := by
      rw [show t = x + ((round t : ℤ) • (1 : ℝ)) by dsimp only [x]; simp,
        AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    have hx_abs : |x| = Real.distInt t := by rw [Real.distInt_def]
    have hle : |x| ≤ 1 / 2 := hx_abs.symm ▸ Real.distInt_le_half t
    rw [hcoe, iteratedBoxcarBump_coe_apply hv.1 hv.2.1 hv.2.2
      ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩]
    exact iteratedTentReal_eq_zero_of_le (bumpList_pos hv.1)
      (bumpList_sum_le hv.1 J) (hx_abs ▸ ht)
  · rw [iteratedBoxcarBump_of_not_valid hv]; rfl

/-- Strict open-interval vanishing under `δ / 2 < Real.distInt t`. -/
theorem iteratedBoxcarBump_eq_zero_of_distInt_gt (δ : ℝ) (J : ℕ) {t : ℝ}
    (ht : δ / 2 < Real.distInt t) : iteratedBoxcarBump δ J (t : UnitAddCircle) = 0 :=
  iteratedBoxcarBump_eq_zero_of_distInt_ge δ J ht.le

/-- `iteratedBoxcarBump δ J` vanishes outside the image of `(-δ / 2, δ / 2)` on
`UnitAddCircle`. -/
theorem iteratedBoxcarBump_support_Ioo (δ : ℝ) (J : ℕ) {y : UnitAddCircle}
    (hy : y ∉ (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Ioo (-δ / 2) (δ / 2)) :
    iteratedBoxcarBump δ J y = 0 := by
  by_cases hv : 0 < δ ∧ δ < 1 ∧ 1 ≤ J
  · obtain ⟨x, hx, rfl⟩ := exists_coe_Icc_half y
    rw [iteratedBoxcarBump_coe_apply hv.1 hv.2.1 hv.2.2 hx]
    by_contra hne
    have hsupp := support_iteratedTentReal_subset_Ioo (bumpList_pos hv.1) hne
    have hsum := bumpList_sum_le hv.1 J
    exact hy ⟨x, ⟨by linarith [hsupp.1], by linarith [hsupp.2]⟩, rfl⟩
  · rw [iteratedBoxcarBump_of_not_valid hv]; rfl

/-- `iteratedBoxcarBump δ J` vanishes outside the image of `[-δ / 2, δ / 2]` on
`UnitAddCircle`. -/
theorem iteratedBoxcarBump_support (δ : ℝ) (J : ℕ) {y : UnitAddCircle}
    (hy : y ∉ (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (-δ / 2) (δ / 2)) :
    iteratedBoxcarBump δ J y = 0 :=
  iteratedBoxcarBump_support_Ioo δ J (fun h ↦ hy (Set.image_mono Set.Ioo_subset_Icc_self h))

/-- Exact Fourier coefficients of `iteratedBoxcarBump δ J` as a finite product of `sinc^2`. -/
theorem fourierCoeff_iteratedBoxcarBump {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 1 ≤ J) (k : ℤ) :
    fourierCoeff (fun y : UnitAddCircle ↦ (iteratedBoxcarBump δ J y : ℂ)) k =
      ((∏ j ∈ Finset.range J,
          Real.sinc (Real.pi * (δ *
            (if J ≤ 1 then (1 / 2 : ℝ) else 1 / (4 * ((j + 1 : ℕ) : ℝ) ^ 2))) * k) ^ 2 :
          ℝ) :
        ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ k (-1 / 2), one_div_one, one_smul,
    show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num,
    intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hcongr : ∫ x in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        fourier (-k) (x : UnitAddCircle) • (iteratedBoxcarBump δ J (x : UnitAddCircle) : ℂ) =
      ∫ x in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        (iteratedTentReal (bumpList δ J) x : ℂ) * fourier (-k) (x : UnitAddCircle) :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      rw [smul_eq_mul, mul_comm, iteratedBoxcarBump_coe_apply hδ0 hδ1 hJ ⟨hx.1.le, hx.2⟩]; rfl
  have hcompl : ∀ x : ℝ, x ∉ Set.Ioc (-1 / 2 : ℝ) (1 / 2) →
      (iteratedTentReal (bumpList δ J) x : ℂ) * fourier (-k) (x : UnitAddCircle) = 0 := by
    intro x hx
    have h0 : iteratedTentReal (bumpList δ J) x = 0 := by
      apply iteratedTentReal_eq_zero_of_le (bumpList_pos hδ0) (bumpList_sum_le hδ0 J)
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt
      · exact (neg_le_abs x).trans' (by linarith)
      · exact (le_abs_self x).trans' (by linarith)
    simp [h0]
  rw [hcongr, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    fourierTransform_iteratedTentReal (bumpList_ne_nil hJ) (bumpList_pos hδ0) k]
  congr 1; simp only [bumpList, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  simp_rw [← boxcarRadius_def]
  exact Fin.prod_univ_eq_prod_range
    (fun j : ℕ ↦ Real.sinc (Real.pi * (δ * boxcarRadius J j) * k) ^ 2) J

/-- The `0`-th Fourier coefficient of `iteratedBoxcarBump δ J` equals `1`. -/
theorem fourierCoeff_iteratedBoxcarBump_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 1 ≤ J) :
    fourierCoeff (fun y : UnitAddCircle ↦ (iteratedBoxcarBump δ J y : ℂ)) 0 = 1 := by
  rw [fourierCoeff_iteratedBoxcarBump hδ0 hδ1 hJ 0]; simp

/-- The Haar integral of `iteratedBoxcarBump δ J` on `UnitAddCircle` equals `1`. -/
theorem integral_iteratedBoxcarBump {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ} (hJ : 1 ≤ J) :
    ∫ y : UnitAddCircle, iteratedBoxcarBump δ J y ∂haarAddCircle = 1 := by
  have h0 := fourierCoeff_iteratedBoxcarBump_zero hδ0 hδ1 hJ
  have hfc :
      fourierCoeff (fun y : UnitAddCircle ↦ (iteratedBoxcarBump δ J y : ℂ)) 0 =
        ((∫ y : UnitAddCircle, iteratedBoxcarBump δ J y ∂haarAddCircle : ℝ) : ℂ) := by
    simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, integral_complex_ofReal]
  rw [hfc, ← Complex.ofReal_one] at h0; exact Complex.ofReal_injective h0

private lemma fourierCoeff_iteratedBoxcarBump_of_not_valid {δ : ℝ} {J : ℕ}
    (hv : ¬ (0 < δ ∧ δ < 1 ∧ 1 ≤ J)) (k : ℤ) :
    fourierCoeff (fun y : UnitAddCircle ↦ (iteratedBoxcarBump δ J y : ℂ)) k = 0 := by
  simp [iteratedBoxcarBump_of_not_valid hv, fourierCoeff]

/-- Every Fourier coefficient of `iteratedBoxcarBump δ J` has zero imaginary part and
nonnegative real part. -/
theorem fourierCoeff_iteratedBoxcarBump_nonneg_real (δ : ℝ) (J : ℕ) (k : ℤ) :
    (fourierCoeff (fun y : UnitAddCircle ↦ (iteratedBoxcarBump δ J y : ℂ)) k).im = 0 ∧
      0 ≤ (fourierCoeff (fun y : UnitAddCircle ↦ (iteratedBoxcarBump δ J y : ℂ)) k).re := by
  by_cases hv : 0 < δ ∧ δ < 1 ∧ 1 ≤ J
  · rw [fourierCoeff_iteratedBoxcarBump hv.1 hv.2.1 hv.2.2 k,
      Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, Finset.prod_nonneg fun _ _ ↦ sq_nonneg _⟩
  · simp [fourierCoeff_iteratedBoxcarBump_of_not_valid hv k]

/-- Every Fourier coefficient of `iteratedBoxcarBump δ J` has real part at most `1`. -/
theorem fourierCoeff_iteratedBoxcarBump_le_one (δ : ℝ) (J : ℕ) (k : ℤ) :
    (fourierCoeff (fun y : UnitAddCircle ↦ (iteratedBoxcarBump δ J y : ℂ)) k).re ≤ 1 := by
  by_cases hv : 0 < δ ∧ δ < 1 ∧ 1 ≤ J
  · rw [fourierCoeff_iteratedBoxcarBump hv.1 hv.2.1 hv.2.2 k, Complex.ofReal_re]
    simp_rw [← boxcarRadius_def]
    refine Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ ?_
    nlinarith [abs_le.mp (Real.abs_sinc_le_one (Real.pi * (δ * boxcarRadius J j) * k))]
  · simp [fourierCoeff_iteratedBoxcarBump_of_not_valid hv k]

private lemma factorial_mul_two_pow_le (n : ℕ) (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (n : ℝ) ^ n := by
  refine Nat.le_induction (by norm_num) ?_ n hn
  intro k hk ih
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbern := one_add_mul_le_pow (a := (k : ℝ)⁻¹) (by linarith [inv_nonneg.mpr hk_pos.le]) k
  rw [mul_inv_cancel₀ hk_pos.ne', one_add_one_eq_two,
    show (1 + (k : ℝ)⁻¹) ^ k = ((k : ℝ) + 1) ^ k / (k : ℝ) ^ k by
      rw [← div_pow, show ((k : ℝ) + 1) / (k : ℝ) = 1 + (k : ℝ)⁻¹ by field_simp [hk_pos.ne']],
    le_div_iff₀ (pow_pos hk_pos k)] at hbern
  calc (Nat.factorial (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1 - 1)
      = ((k : ℝ) + 1) * ((Nat.factorial k : ℝ) * (2 : ℝ) ^ (k - 1)) * 2 := by
          rw [Nat.factorial_succ, show k + 1 - 1 = k - 1 + 1 by omega, pow_succ]; push_cast; ring
    _ ≤ ((k : ℝ) + 1) * (2 * (k : ℝ) ^ k) := by nlinarith
    _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by gcongr
    _ = ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by push_cast; rw [pow_succ']

private lemma factorial_le_pow_mul_two_zpow (n : ℕ) (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ) + 1) := by
  rw [show (2 : ℝ) ^ (-(n : ℤ) + 1) = ((2 : ℝ) ^ (n - 1))⁻¹ by
      rw [show -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast],
    le_mul_inv_iff₀ (pow_pos two_pos _)]
  exact factorial_mul_two_pow_le n hn

/-- Super-polynomial frequency decay of the Fourier coefficients of `iteratedBoxcarBump δ J`. -/
theorem fourierCoeff_iteratedBoxcarBump_decay {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 1 ≤ J) {k : ℤ} (hk : k ≠ 0) :
    (fourierCoeff (fun y : UnitAddCircle ↦ (iteratedBoxcarBump δ J y : ℂ)) k).re ≤
      ((J : ℝ) ^ 2 / (δ * |(k : ℝ)|)) ^ (2 * J) := by
  rw [fourierCoeff_iteratedBoxcarBump hδ0 hδ1 hJ k, Complex.ofReal_re]
  simp_rw [← boxcarRadius_def]
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hfactor : ∀ j ∈ Finset.range J,
      Real.sinc (Real.pi * (δ * boxcarRadius J j) * k) ^ 2 ≤
        (boxcarRadius J j)⁻¹ ^ 2 / (Real.pi * (δ * |(k : ℝ)|)) ^ 2 := fun j _ ↦ by
    have hr := boxcarRadius_pos J j
    let arg : ℝ := Real.pi * (δ * boxcarRadius J j) * k
    have harg : arg ≠ 0 :=
      mul_ne_zero (mul_ne_zero Real.pi_ne_zero (mul_pos hδ0 hr).ne') (Int.cast_ne_zero.mpr hk)
    rw [show Real.pi * (δ * boxcarRadius J j) * k = arg from rfl, Real.sinc_of_ne_zero harg,
      div_pow, ← sq_abs arg]
    have habs : |arg| = Real.pi * (δ * |(k : ℝ)|) * boxcarRadius J j := by
      dsimp only [arg]; simp only [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hδ0, abs_of_pos hr]
      ring
    rw [habs, mul_pow]
    refine (div_le_div_of_nonneg_right
      (by nlinarith [Real.sin_le_one arg, Real.neg_one_le_sin arg] : Real.sin arg ^ 2 ≤ 1)
      (by positivity)).trans_eq ?_
    field_simp [hr.ne', Real.pi_ne_zero, hδ0.ne', hk_pos.ne']
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) hfactor).trans ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
  rcases eq_or_lt_of_le hJ with hJ1 | hJ2
  · subst hJ1
    simp only [Finset.prod_range_one, boxcarRadius_one, Nat.cast_one, one_pow, mul_one,
      div_pow, mul_pow]
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [show ((1 / 2 : ℝ)⁻¹) ^ 2 = 4 by norm_num, div_le_div_iff₀ (by positivity) (by positivity)]
    have hdk : 0 < (δ * |(k : ℝ)|) ^ 2 := by positivity
    nlinarith
  · have hrad_prod :
        ∏ j ∈ Finset.range J, (boxcarRadius J j)⁻¹ ^ 2 =
          (4 : ℝ) ^ (2 * J) * (Nat.factorial J : ℝ) ^ 4 := by
      have hterm : ∀ j ∈ Finset.range J,
          (boxcarRadius J j)⁻¹ ^ 2 = (16 : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 4 := fun j _ ↦ by
        rw [boxcarRadius_of_two_le hJ2 j, one_div, inv_inv]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, Finset.prod_pow, ← Nat.cast_prod,
        Finset.prod_range_add_one_eq_factorial,
        show (16 : ℝ) ^ J = (4 : ℝ) ^ (2 * J) by rw [pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num]]
    have hfact := factorial_le_pow_mul_two_zpow J hJ
    have h4_eq : (4 : ℝ) ^ (2 * J) * ((2 : ℝ) ^ (-(J : ℤ) + 1)) ^ 4 = 16 := by
      have hz : ((2 : ℝ) ^ (-(J : ℤ) + 1)) ^ 4 = (2 : ℝ) ^ (4 - 4 * (J : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
      have h4z : (4 : ℝ) ^ (2 * J) = (2 : ℝ) ^ (4 * (J : ℤ)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← zpow_natCast]
        congr 1; push_cast; ring
      rw [hz, h4z, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hfact4 : (4 : ℝ) ^ (2 * J) * (Nat.factorial J : ℝ) ^ 4 ≤ (16 : ℝ) * (J : ℝ) ^ (4 * J) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hfact 4)
        (by positivity)).trans_eq (by
          rw [mul_pow, ← mul_assoc, mul_right_comm ((4 : ℝ) ^ (2 * J)), h4_eq, ← pow_mul,
            mul_comm J 4])
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hpi2J : (16 : ℝ) ≤ Real.pi ^ (2 * J) := (by nlinarith : (16 : ℝ) ≤ Real.pi ^ 4).trans
      (pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (by omega : 4 ≤ 2 * J))
    rw [hrad_prod, mul_pow, div_pow]
    calc (4 : ℝ) ^ (2 * J) * (Nat.factorial J : ℝ) ^ 4 /
          (Real.pi ^ (2 * J) * (δ * |(k : ℝ)|) ^ (2 * J))
        ≤ (16 * (J : ℝ) ^ (4 * J)) / (Real.pi ^ (2 * J) * (δ * |(k : ℝ)|) ^ (2 * J)) := by gcongr
      _ ≤ (Real.pi ^ (2 * J) * (J : ℝ) ^ (4 * J)) /
            (Real.pi ^ (2 * J) * (δ * |(k : ℝ)|) ^ (2 * J)) := by gcongr
      _ = ((J : ℝ) ^ 2) ^ (2 * J) / (δ * |(k : ℝ)|) ^ (2 * J) := by
          rw [← pow_mul, show 2 * (2 * J) = 4 * J by ring]
          field_simp [pow_ne_zero (2 * J) Real.pi_ne_zero]

/-- The Fourier coefficients of `iteratedBoxcarBump δ J` are summable over `ℤ`. -/
theorem summable_fourierCoeff_iteratedBoxcarBump (δ : ℝ) (J : ℕ) :
    Summable
      (fun k : ℤ ↦ fourierCoeff (fun z : UnitAddCircle ↦ (iteratedBoxcarBump δ J z : ℂ)) k) := by
  by_cases hv : 0 < δ ∧ δ < 1 ∧ 1 ≤ J
  · rcases hv with ⟨hδ0, hδ1, hJ⟩
    let C : ℝ := ((J : ℝ) ^ 2 / δ) ^ (2 * J)
    have hbase : Summable (fun k : ℤ ↦ C * (1 / |(k : ℝ) + 0| ^ ((2 * J : ℕ) : ℝ))) :=
      Summable.mul_left C ((Real.summable_one_div_int_add_rpow 0 ((2 * J : ℕ) : ℝ)).mpr
        (by exact_mod_cast (show 1 < 2 * J by omega)))
    refine hbase.of_norm_bounded_eventually (Filter.eventually_cofinite.mpr
      ((Set.finite_singleton (0 : ℤ)).subset fun k hk ↦ ?_))
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_singleton_iff] at hk ⊢
    by_contra hk0; apply hk.not_ge
    have hnr := fourierCoeff_iteratedBoxcarBump_nonneg_real δ J k
    have hre :
        fourierCoeff (fun z : UnitAddCircle ↦ (iteratedBoxcarBump δ J z : ℂ)) k =
          ((fourierCoeff (fun z : UnitAddCircle ↦ (iteratedBoxcarBump δ J z : ℂ)) k).re : ℂ) :=
      Complex.ext rfl (by simp [hnr.1])
    rw [hre, Complex.norm_real, Real.norm_of_nonneg hnr.2]
    refine (fourierCoeff_iteratedBoxcarBump_decay hδ0 hδ1 hJ hk0).trans_eq ?_
    dsimp only [C]; rw [add_zero, Real.rpow_natCast, div_pow, mul_pow, div_pow]; ring
  · simpa only [fourierCoeff_iteratedBoxcarBump_of_not_valid hv] using summable_zero

/-- Pointwise Fourier series convergence for `iteratedBoxcarBump δ J` on `UnitAddCircle`. -/
theorem hasSum_fourier_series_iteratedBoxcarBump (δ : ℝ) (J : ℕ) (y : UnitAddCircle) :
    HasSum
      (fun k : ℤ ↦
        fourierCoeff (fun z : UnitAddCircle ↦ (iteratedBoxcarBump δ J z : ℂ)) k * fourier k y)
      (iteratedBoxcarBump δ J y : ℂ) :=
  has_pointwise_sum_fourier_series_of_summable
    (f := ⟨fun z ↦ (iteratedBoxcarBump δ J z : ℂ),
      Complex.continuous_ofReal.comp (iteratedBoxcarBump δ J).continuous⟩)
    (summable_fourierCoeff_iteratedBoxcarBump δ J) y

/-- The sum of the Fourier coefficients of `iteratedBoxcarBump δ J` equals its value at `0`. -/
theorem hasSum_fourierCoeff_iteratedBoxcarBump (δ : ℝ) (J : ℕ) :
    HasSum
      (fun k : ℤ ↦ fourierCoeff (fun z : UnitAddCircle ↦ (iteratedBoxcarBump δ J z : ℂ)) k)
      (iteratedBoxcarBump δ J 0 : ℂ) := by
  simpa only [fourier_eval_zero, mul_one] using hasSum_fourier_series_iteratedBoxcarBump δ J 0

/-- The real parts of the Fourier coefficients of `iteratedBoxcarBump δ J` are summable. -/
theorem summable_fourierCoeff_re_iteratedBoxcarBump (δ : ℝ) (J : ℕ) :
    Summable
      (fun k : ℤ ↦
        (fourierCoeff (fun z : UnitAddCircle ↦ (iteratedBoxcarBump δ J z : ℂ)) k).re) :=
  (Complex.reCLM.hasSum (hasSum_fourierCoeff_iteratedBoxcarBump δ J)).summable

/-- The real parts of the Fourier coefficients of `iteratedBoxcarBump δ J` sum to `ψ 0`. -/
theorem tsum_fourierCoeff_re_iteratedBoxcarBump (δ : ℝ) (J : ℕ) :
    ∑' k : ℤ, (fourierCoeff (fun z : UnitAddCircle ↦ (iteratedBoxcarBump δ J z : ℂ)) k).re =
      iteratedBoxcarBump δ J 0 :=
  (Complex.reCLM.hasSum (hasSum_fourierCoeff_iteratedBoxcarBump δ J)).tsum_eq

/-- Upper bound `iteratedBoxcarBump δ J 0 ≤ 4 / δ` for `0 < δ`. -/
theorem iteratedBoxcarBump_zero_le {δ : ℝ} (hδ0 : 0 < δ) (J : ℕ) :
    iteratedBoxcarBump δ J 0 ≤ 4 / δ := by
  by_cases hv : δ < 1 ∧ 1 ≤ J
  · rw [← QuotientAddGroup.mk_zero, iteratedBoxcarBump_coe_apply hδ0 hv.1 hv.2 (by norm_num)]
    exact (iteratedTentReal_zero_le (bumpList_ne_nil hv.2) (bumpList_pos hδ0)).trans
      (bumpList_head_inv hδ0 hv.2)
  · rw [iteratedBoxcarBump_of_not_valid (by tauto)]; positivity

/-- Lower bound `1 ≤ iteratedBoxcarBump δ J 0` for `0 < δ < 1` and `1 ≤ J`. -/
theorem one_le_iteratedBoxcarBump_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 1 ≤ J) : 1 ≤ iteratedBoxcarBump δ J 0 := by
  rw [← tsum_fourierCoeff_re_iteratedBoxcarBump δ J]
  have h0 : (fourierCoeff (fun z : UnitAddCircle ↦ (iteratedBoxcarBump δ J z : ℂ)) 0).re = 1 := by
    rw [fourierCoeff_iteratedBoxcarBump_zero hδ0 hδ1 hJ, Complex.one_re]
  exact h0.symm.trans_le ((summable_fourierCoeff_re_iteratedBoxcarBump δ J).le_tsum 0
    fun k _ ↦ (fourierCoeff_iteratedBoxcarBump_nonneg_real δ J k).2)

/-- Existential summary packaging all properties of the iterated boxcar/tent bump function on
`UnitAddCircle` for `0 < δ < 1` and `1 ≤ J`. -/
theorem exists_iteratedBoxcarBump {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ ψ : C(UnitAddCircle, ℝ),
      (∀ y : UnitAddCircle, 0 ≤ ψ y) ∧ (∀ y : UnitAddCircle, ψ (-y) = ψ y) ∧
      (∀ y : UnitAddCircle,
        y ∉ (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (-δ / 2) (δ / 2) → ψ y = 0) ∧
      (∀ t : ℝ, δ / 2 ≤ Real.distInt t → ψ (t : UnitAddCircle) = 0) ∧
      (∫ y : UnitAddCircle, ψ y ∂haarAddCircle = 1) ∧
      (fourierCoeff (fun y : UnitAddCircle ↦ (ψ y : ℂ)) 0 = 1) ∧
      (∀ k : ℤ, (fourierCoeff (fun y : UnitAddCircle ↦ (ψ y : ℂ)) k).im = 0 ∧
        0 ≤ (fourierCoeff (fun y : UnitAddCircle ↦ (ψ y : ℂ)) k).re ∧
        (fourierCoeff (fun y : UnitAddCircle ↦ (ψ y : ℂ)) k).re ≤ 1) ∧
      (∀ k : ℤ, k ≠ 0 →
        (fourierCoeff (fun y : UnitAddCircle ↦ (ψ y : ℂ)) k).re ≤
          ((J : ℝ) ^ 2 / (δ * |(k : ℝ)|)) ^ (2 * J)) ∧
      (Summable fun k : ℤ ↦ fourierCoeff (fun y : UnitAddCircle ↦ (ψ y : ℂ)) k) ∧
      (∀ y : UnitAddCircle,
        HasSum (fun k : ℤ ↦ fourierCoeff (fun z : UnitAddCircle ↦ (ψ z : ℂ)) k * fourier k y)
          (ψ y : ℂ)) ∧
      ψ 0 ≤ 4 / δ :=
  ⟨iteratedBoxcarBump δ J, iteratedBoxcarBump_nonneg δ J, iteratedBoxcarBump_even δ J,
    fun _ hy ↦ iteratedBoxcarBump_support δ J hy,
    fun _ ht ↦ iteratedBoxcarBump_eq_zero_of_distInt_ge δ J ht,
    integral_iteratedBoxcarBump hδ0 hδ1 hJ, fourierCoeff_iteratedBoxcarBump_zero hδ0 hδ1 hJ,
    fun k ↦ ⟨(fourierCoeff_iteratedBoxcarBump_nonneg_real δ J k).1,
      (fourierCoeff_iteratedBoxcarBump_nonneg_real δ J k).2,
      fourierCoeff_iteratedBoxcarBump_le_one δ J k⟩,
    fun _ hk ↦ fourierCoeff_iteratedBoxcarBump_decay hδ0 hδ1 hJ hk,
    summable_fourierCoeff_iteratedBoxcarBump δ J, hasSum_fourier_series_iteratedBoxcarBump δ J,
    iteratedBoxcarBump_zero_le hδ0 J⟩

/-! ### Part 4: Concrete Positive and Sharpness Witnesses -/

/-- Exact peak value at `0` for `J = 1`: `iteratedBoxcarBump δ 1 0 = 2 / δ`. -/
theorem iteratedBoxcarBump_one_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    iteratedBoxcarBump δ 1 0 = 2 / δ := by
  rw [← QuotientAddGroup.mk_zero, iteratedBoxcarBump_coe_apply hδ0 hδ1 le_rfl (by norm_num)]
  simp only [List.ofFn_succ, List.ofFn_zero, boxcarRadius_one, iteratedTentReal_singleton]
  rw [tentReal_zero (by positivity : 0 < δ * (1 / 2))]; field_simp [hδ0.ne']

/-- Positive support witness at `δ / 4` for `J = 1`:
`iteratedBoxcarBump δ 1 ((δ / 4 : ℝ) : UnitAddCircle) = 1 / δ`. -/
theorem iteratedBoxcarBump_one_quarter_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    iteratedBoxcarBump δ 1 ((δ / 4 : ℝ) : UnitAddCircle) = 1 / δ := by
  rw [iteratedBoxcarBump_coe_apply hδ0 hδ1 le_rfl ⟨by linarith, by linarith⟩]
  simp only [List.ofFn_succ, boxcarRadius_one, Fin.val_eq_zero, List.ofFn_zero,
    iteratedTentReal_singleton]
  rw [tentReal_of_pos (by positivity : 0 < δ * (1 / 2)), abs_of_pos (by positivity),
    show 1 - δ / 4 / (δ * (1 / 2)) = 1 / 2 by field_simp [hδ0.ne']; ring,
    max_eq_right (by norm_num)]
  field_simp [hδ0.ne']

/-- Concrete `J = 1` Fourier coefficient and decay witness at `δ = 1 / 2`, `k = 1`:
the first Fourier coefficient equals `Real.sinc (Real.pi / 4) ^ 2` and lies strictly in `(0, 1]`
while satisfying the decay bound `≤ 4`. -/
theorem fourierCoeff_iteratedBoxcarBump_half_one_one :
    fourierCoeff (fun y : UnitAddCircle ↦ (iteratedBoxcarBump (1 / 2) 1 y : ℂ)) 1 =
      ((Real.sinc (Real.pi / 4) ^ 2 : ℝ) : ℂ) ∧
      0 < (fourierCoeff (fun y : UnitAddCircle ↦ (iteratedBoxcarBump (1 / 2) 1 y : ℂ)) 1).re ∧
      (fourierCoeff (fun y : UnitAddCircle ↦ (iteratedBoxcarBump (1 / 2) 1 y : ℂ)) 1).re ≤ 4 := by
  have hfc := fourierCoeff_iteratedBoxcarBump (δ := 1 / 2) (by norm_num) (by norm_num)
    (J := 1) le_rfl 1
  simp_rw [← boxcarRadius_def] at hfc
  simp only [Finset.prod_range_one, boxcarRadius_one, Int.cast_one, mul_one] at hfc
  rw [show Real.pi * (1 / 2 * (1 / 2)) = Real.pi / 4 by ring] at hfc
  refine ⟨hfc, ?_, ?_⟩
  · rw [hfc, Complex.ofReal_re]; refine sq_pos_of_pos (Real.sinc_pos ?_)
    rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]
  · have hdec := fourierCoeff_iteratedBoxcarBump_decay (δ := 1 / 2) (by norm_num) (by norm_num)
      (J := 1) le_rfl (k := 1) one_ne_zero
    norm_num at hdec; exact hdec

/-- Concrete `J = 2` positive peak and boundary-vanishing witness at `δ = 1 / 2`:
`1 ≤ ψ(0) ≤ 8` while `ψ(1/4) = 0` and `ψ(1/2) = 0`. -/
theorem iteratedBoxcarBump_half_two_witness :
    1 ≤ iteratedBoxcarBump (1 / 2) 2 0 ∧ iteratedBoxcarBump (1 / 2) 2 0 ≤ 8 ∧
      iteratedBoxcarBump (1 / 2) 2 ((1 / 4 : ℝ) : UnitAddCircle) = 0 ∧
      iteratedBoxcarBump (1 / 2) 2 ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
  refine ⟨one_le_iteratedBoxcarBump_zero (by norm_num) (by norm_num) (by omega),
    (iteratedBoxcarBump_zero_le (by norm_num) 2).trans_eq (by norm_num), ?_, ?_⟩
  · refine iteratedBoxcarBump_eq_zero_of_distInt_ge (1 / 2) 2 ?_
    rw [Real.distInt_def, round_eq_zero_iff.mpr (by norm_num)]; norm_num
  · refine iteratedBoxcarBump_eq_zero_of_distInt_ge (1 / 2) 2 ?_
    simp only [Real.distInt_def, one_div, round_two_inv]; norm_num

end
end AddCircle
