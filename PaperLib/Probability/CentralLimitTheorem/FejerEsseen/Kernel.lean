module

public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.EuclideanKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The Real-Line Fejér–Sinc Kernel and Its Centered Primitive

This module develops the real-line Fejér–sinc band-limited probability kernel `fejerSincKernel` and
its centered cumulative primitive `fejerSincPrim`, establishing the bridge to
`PaperLib.Real.euclideanFejerKernel`, closed forms, the cosine integral representation, unit mass,
differentiability and fundamental theorem of calculus identities, asymptotic limits `±1 / 2`, and
inverse-square tail decay.

## Main declarations

* `ProbabilityTheory.fejerSincKernel`, `ProbabilityTheory.fejerSincPrim`, and
  `ProbabilityTheory.fejerSincKernel_eq_euclideanFejerKernel`: the real-line Fejér–sinc kernel,
  its centered primitive, and its bridge to `PaperLib.Real.euclideanFejerKernel`.
* `ProbabilityTheory.fejerSincKernel_eq_one_sub_cos_div`,
  `ProbabilityTheory.fejerSincKernel_eq_inv_pi_mul_intervalIntegral_cos`,
  `ProbabilityTheory.integrable_fejerSincKernel`, `ProbabilityTheory.integral_fejerSincKernel`,
  `ProbabilityTheory.hasDerivAt_fejerSincPrim`,
  `ProbabilityTheory.fejerSincPrim_eq_intervalIntegral`,
  `ProbabilityTheory.setIntegral_Iic_fejerSincKernel`,
  `ProbabilityTheory.abs_fejerSincPrim_le_half`, `ProbabilityTheory.tendsto_fejerSincPrim_atTop`,
  `ProbabilityTheory.tendsto_fejerSincPrim_atBot`, and
  `ProbabilityTheory.setIntegral_abs_gt_fejerSincKernel_le`: closed form, cosine representation,
  unit mass, derivative, asymptotic limits `±1 / 2`, and `4 / (π * T * s)` tail bound.
-/

public section

open Filter MeasureTheory Real Set
open scoped Interval Topology

namespace ProbabilityTheory

/-! ### 1. Real-Line Fejér–Sinc Kernel and Centered Primitive -/

/-- The real-line Fejér–sinc kernel `k_T(x) = (T / (2π)) * sinc(T x / 2)²`. -/
@[pp_nodot]
noncomputable def fejerSincKernel (T x : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.sinc (T * x / 2) ^ 2

/-- Unfolding equation for `ProbabilityTheory.fejerSincKernel`. -/
theorem fejerSincKernel_def (T x : ℝ) :
    fejerSincKernel T x = T / (2 * Real.pi) * Real.sinc (T * x / 2) ^ 2 := by rfl

/-- At bandwidth `T = 0`, `fejerSincKernel 0 x` vanishes for all `x : ℝ`. -/
@[simp, grind =]
theorem fejerSincKernel_zero_left (x : ℝ) : fejerSincKernel 0 x = 0 := by simp [fejerSincKernel_def]

/-- At the origin `x = 0`, `fejerSincKernel T 0` equals `T / (2 * Real.pi)`. -/
@[simp, grind =]
theorem fejerSincKernel_zero_right (T : ℝ) : fejerSincKernel T 0 = T / (2 * Real.pi) := by
  simp [fejerSincKernel_def]

/-- Evenness of `fejerSincKernel T` in the spatial variable. -/
@[simp, grind =]
theorem fejerSincKernel_neg_right (T x : ℝ) : fejerSincKernel T (-x) = fejerSincKernel T x := by
  rw [fejerSincKernel_def, fejerSincKernel_def, mul_neg, neg_div, Real.sinc_neg]

/-- Oddness of `fejerSincKernel` in the bandwidth parameter `T`. -/
@[simp, grind =]
theorem fejerSincKernel_neg_left (T x : ℝ) : fejerSincKernel (-T) x = -fejerSincKernel T x := by
  rw [fejerSincKernel_def, fejerSincKernel_def, show -T * x / 2 = -(T * x / 2) by ring,
    Real.sinc_neg]
  ring

/-- For `0 ≤ T`, `fejerSincKernel T` coincides with `PaperLib.Real.euclideanFejerKernel (T / (2π))`.
-/
theorem fejerSincKernel_eq_euclideanFejerKernel {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    fejerSincKernel T x = PaperLib.Real.euclideanFejerKernel (T / (2 * Real.pi)) x := by
  rcases hT.eq_or_lt with rfl | hTpos
  · simp
  · rw [fejerSincKernel_def, PaperLib.Real.euclideanFejerKernel_of_pos (by positivity)]
    congr 3
    field_simp

/-- `fejerSincKernel T` is continuous on `ℝ` for every `T : ℝ`. -/
@[fun_prop]
theorem continuous_fejerSincKernel (T : ℝ) : Continuous (fejerSincKernel T) := by
  rw [funext (fejerSincKernel_def T)]; fun_prop

/-- The centered cumulative primitive `π⁻¹ * ∫ t in 0..T, y * sinc(t * y) * (1 - t / T)` of
`fejerSincKernel`. -/
@[pp_nodot]
noncomputable def fejerSincPrim (T y : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ t in (0 : ℝ)..T, y * Real.sinc (t * y) * (1 - t / T)

/-- Unfolding equation for `ProbabilityTheory.fejerSincPrim`. -/
theorem fejerSincPrim_def (T y : ℝ) :
    fejerSincPrim T y = Real.pi⁻¹ * ∫ t in (0 : ℝ)..T, y * Real.sinc (t * y) * (1 - t / T) := by
  rfl

/-- `fejerSincPrim T` vanishes at the origin `y = 0`. -/
@[simp, grind =]
theorem fejerSincPrim_zero_right (T : ℝ) : fejerSincPrim T 0 = 0 := by simp [fejerSincPrim_def]

/-- At bandwidth `T = 0`, `fejerSincPrim 0 y` vanishes for all `y : ℝ`. -/
@[simp, grind =]
theorem fejerSincPrim_zero_left (y : ℝ) : fejerSincPrim 0 y = 0 := by simp [fejerSincPrim_def]

/-- Oddness of `fejerSincPrim T` in the spatial variable. -/
@[simp, grind =]
theorem fejerSincPrim_neg_right (T y : ℝ) : fejerSincPrim T (-y) = -fejerSincPrim T y := by
  rw [fejerSincPrim_def, fejerSincPrim_def,
    show (fun t : ℝ ↦ -y * Real.sinc (t * -y) * (1 - t / T)) =
      fun t : ℝ ↦ -(y * Real.sinc (t * y) * (1 - t / T)) by
      ext t; rw [mul_neg, Real.sinc_neg]; ring,
    intervalIntegral.integral_neg, mul_neg]

/-- Positive witness on `ℝ`: for `0 < T`, `fejerSincKernel T` takes strictly positive values. -/
theorem exists_fejerSincKernel_pos {T : ℝ} (hT : 0 < T) : ∃ x : ℝ, 0 < fejerSincKernel T x :=
  ⟨0, by rw [fejerSincKernel_zero_right]; positivity⟩

/-- Vanishing witness away from `0`: `fejerSincKernel T` vanishes at a nonzero real point. -/
theorem exists_fejerSincKernel_eq_zero (T : ℝ) : ∃ x : ℝ, x ≠ 0 ∧ fejerSincKernel T x = 0 := by
  rcases eq_or_ne T 0 with rfl | hT
  · exact ⟨1, one_ne_zero, by simp⟩
  · refine ⟨2 * Real.pi / T, div_ne_zero Real.two_pi_pos.ne' hT, ?_⟩
    rw [fejerSincKernel_def, show T * (2 * Real.pi / T) / 2 = Real.pi by field_simp,
      Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div, sq, mul_zero, mul_zero]

/-- Sharpness of `0 ≤ T` in `fejerSincKernel_eq_euclideanFejerKernel`: fails whenever `T < 0`. -/
theorem not_fejerSincKernel_eq_euclideanFejerKernel_of_neg {T : ℝ} (hT : T < 0) :
    fejerSincKernel T 0 ≠ PaperLib.Real.euclideanFejerKernel (T / (2 * Real.pi)) 0 := by
  rw [fejerSincKernel_zero_right, PaperLib.Real.euclideanFejerKernel_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hT.le Real.two_pi_pos.le)]
  exact div_ne_zero hT.ne Real.two_pi_pos.ne'

/-! ### 2. Regularity, Unit Mass, Asymptotic Limits, and Tail Decay -/

/-- For `T ≠ 0` and `x ≠ 0`, `fejerSincKernel T x = (1 - cos(T x)) / (π T x²)`. -/
theorem fejerSincKernel_eq_one_sub_cos_div {T x : ℝ} (hT : T ≠ 0) (hx : x ≠ 0) :
    fejerSincKernel T x = (1 - Real.cos (T * x)) / (Real.pi * T * x ^ 2) := by
  have hcos : 1 - Real.cos (T * x) = 2 * Real.sin (T * x / 2) ^ 2 := by
    conv_lhs => rw [show T * x = 2 * (T * x / 2) by ring]
    rw [Real.cos_two_mul, Real.cos_sq']; linarith
  rw [fejerSincKernel_def, Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hT hx) two_ne_zero), hcos]
  field_simp

/-- Cosine integral representation `fejerSincKernel T x = π⁻¹ * ∫ t in 0..T, (1 - t / T) * cos(t x)`
for all `T, x : ℝ`. -/
theorem fejerSincKernel_eq_inv_pi_mul_intervalIntegral_cos (T x : ℝ) :
    fejerSincKernel T x = Real.pi⁻¹ * ∫ t in (0 : ℝ)..T, (1 - t / T) * Real.cos (t * x) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t / T) * Real.cos (t * x)) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  rcases eq_or_ne x 0 with rfl | hx
  · have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / (2 * T)) ((1 - t / T) * Real.cos (t * 0)) t :=
      fun t _ ↦ by
        convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const (2 * T)) using 1
        rw [mul_zero, Real.cos_zero, mul_one]; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, fejerSincKernel_zero_right]
    field_simp; ring
  · let F : ℝ → ℝ := fun s ↦ (1 - s / T) * (Real.sin (s * x) / x) - Real.cos (s * x) / (T * x ^ 2)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F ((1 - t / T) * Real.cos (t * x)) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / T) (0 - 1 / T) t :=
          (hasDerivAt_const t 1).sub ((hasDerivAt_id' t).div_const T)
        convert (h1.mul ((((hasDerivAt_id' t).mul_const x).sin).div_const x)).sub
          ((((hasDerivAt_id' t).mul_const x).cos).div_const (T * x ^ 2)) using 1
        field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
      fejerSincKernel_eq_one_sub_cos_div hT hx]
    simp only [F, div_self hT, sub_self, zero_mul, zero_div, Real.sin_zero, Real.cos_zero]
    field_simp; ring

/-- For `0 ≤ T`, `fejerSincKernel T` is everywhere nonnegative. -/
theorem fejerSincKernel_nonneg {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : 0 ≤ fejerSincKernel T x :=
  mul_nonneg (div_nonneg hT Real.two_pi_pos.le) (sq_nonneg _)

/-- For `0 ≤ T`, `fejerSincKernel T` is everywhere bounded above by `T / (2π)`. -/
theorem fejerSincKernel_le_div_two_pi {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    fejerSincKernel T x ≤ T / (2 * Real.pi) := by
  rw [fejerSincKernel_def]
  exact mul_le_of_le_one_right (div_nonneg hT Real.two_pi_pos.le)
    (by simpa [sq_le_one_iff_abs_le_one] using Real.abs_sinc_le_one (T * x / 2))

/-- For `0 < T` and `x ≠ 0`, `fejerSincKernel T x ≤ 2 / (π T x²)`. -/
theorem fejerSincKernel_le_two_div {T x : ℝ} (hT : 0 < T) (hx : x ≠ 0) :
    fejerSincKernel T x ≤ 2 / (Real.pi * T * x ^ 2) := by
  rw [fejerSincKernel_eq_one_sub_cos_div hT.ne' hx]
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (T * x)]) (by positivity)

/-- `fejerSincKernel T` is Lebesgue integrable on `ℝ` for every `T : ℝ`. -/
theorem integrable_fejerSincKernel (T : ℝ) : Integrable (fejerSincKernel T) := by
  rcases le_or_gt 0 T with hT | hT
  · rw [funext (fejerSincKernel_eq_euclideanFejerKernel hT)]
    exact PaperLib.Real.integrable_euclideanFejerKernel (T / (2 * Real.pi))
  · rw [show fejerSincKernel T =
        fun x ↦ -PaperLib.Real.euclideanFejerKernel (-T / (2 * Real.pi)) x by
      ext x; rw [← neg_neg (fejerSincKernel T x), ← fejerSincKernel_neg_left,
        fejerSincKernel_eq_euclideanFejerKernel (neg_nonneg.mpr hT.le)] ]
    exact (PaperLib.Real.integrable_euclideanFejerKernel (-T / (2 * Real.pi))).neg

/-- For `0 < T`, `fejerSincKernel T` integrates to `1` over `ℝ`. -/
theorem integral_fejerSincKernel {T : ℝ} (hT : 0 < T) : ∫ x : ℝ, fejerSincKernel T x = 1 := by
  simp_rw [fejerSincKernel_eq_euclideanFejerKernel hT.le]
  exact PaperLib.Real.integral_euclideanFejerKernel (by positivity)

/-- Differentiating `fejerSincPrim T` at any `y : ℝ` yields `fejerSincKernel T y`. -/
theorem hasDerivAt_fejerSincPrim (T y : ℝ) :
    HasDerivAt (fejerSincPrim T) (fejerSincKernel T y) y := by
  let F : ℝ → ℝ → ℝ := fun u t ↦ u * Real.sinc (t * u) * (1 - t / T)
  let F' : ℝ → ℝ → ℝ := fun u t ↦ (1 - t / T) * Real.cos (t * u)
  have hbnd : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) T → ∀ u ∈ (Set.univ : Set ℝ), ‖F' u t‖ ≤ |1 - t / T| :=
    ae_of_all _ fun t _ u _ ↦ by
      simp only [F', Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one (t * u))
  have hdiff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) T → ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun v ↦ F v t) (F' u t) u :=
    ae_of_all _ fun t _ u _ ↦ by
      convert (Real.hasDerivAt_mul_sinc_mul t u).mul_const (1 - t / T) using 1
      simp only [F']; ring
  rw [fejerSincKernel_eq_inv_pi_mul_intervalIntegral_cos T y]
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall fun u ↦ (by fun_prop : Continuous (F u)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F y)).intervalIntegrable 0 T)
    (by fun_prop : Continuous (F' y)).aestronglyMeasurable hbnd
    ((by fun_prop : Continuous fun t : ℝ ↦ |1 - t / T|).intervalIntegrable 0 T) hdiff).2.const_mul
    Real.pi⁻¹

/-- `fejerSincPrim T` is differentiable everywhere on `ℝ` for every `T : ℝ`. -/
theorem differentiable_fejerSincPrim (T : ℝ) : Differentiable ℝ (fejerSincPrim T) :=
  fun y ↦ (hasDerivAt_fejerSincPrim T y).differentiableAt

/-- `fejerSincPrim T` is continuous on `ℝ` for every `T : ℝ`. -/
@[fun_prop]
theorem continuous_fejerSincPrim (T : ℝ) : Continuous (fejerSincPrim T) :=
  (differentiable_fejerSincPrim T).continuous

/-- The derivative of `fejerSincPrim T` equals `fejerSincKernel T`. -/
@[simp]
theorem deriv_fejerSincPrim (T y : ℝ) : deriv (fejerSincPrim T) y = fejerSincKernel T y :=
  (hasDerivAt_fejerSincPrim T y).deriv

/-- Fundamental theorem of calculus identity `fejerSincPrim T y = ∫ u in 0..y, fejerSincKernel T u`.
-/
theorem fejerSincPrim_eq_intervalIntegral (T y : ℝ) :
    fejerSincPrim T y = ∫ u in (0 : ℝ)..y, fejerSincKernel T u := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_fejerSincPrim T u)
    ((continuous_fejerSincKernel T).intervalIntegrable 0 y), fejerSincPrim_zero_right, sub_zero]

/-- Oddness of `fejerSincPrim` in the bandwidth parameter `T`. -/
@[simp, grind =]
theorem fejerSincPrim_neg_left (T y : ℝ) : fejerSincPrim (-T) y = -fejerSincPrim T y := by
  simp_rw [fejerSincPrim_eq_intervalIntegral, fejerSincKernel_neg_left,
    intervalIntegral.integral_neg]

/-- For `0 ≤ T`, `fejerSincPrim T` is monotone nondecreasing on `ℝ`. -/
theorem monotone_fejerSincPrim {T : ℝ} (hT : 0 ≤ T) : Monotone (fejerSincPrim T) :=
  monotone_of_deriv_nonneg (differentiable_fejerSincPrim T) fun y ↦ by
    rw [deriv_fejerSincPrim]; exact fejerSincKernel_nonneg hT y

private lemma setIntegral_Ioi_and_Iic_zero_fejerSincKernel {T : ℝ} (hT : 0 < T) :
    (∫ y in Set.Ioi (0 : ℝ), fejerSincKernel T y = 1 / 2) ∧
      (∫ y in Set.Iic (0 : ℝ), fejerSincKernel T y = 1 / 2) := by
  have hint := integrable_fejerSincKernel T
  have hsum : (∫ y in Set.Iic (0 : ℝ), fejerSincKernel T y) +
      (∫ y in Set.Ioi (0 : ℝ), fejerSincKernel T y) = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ, integral_fejerSincKernel hT]
  have hsymm : (∫ y in Set.Iic (0 : ℝ), fejerSincKernel T y) =
      ∫ y in Set.Ioi (0 : ℝ), fejerSincKernel T y := by
    simpa only [neg_zero, fejerSincKernel_neg_right] using
      (integral_comp_neg_Ioi (c := (0 : ℝ)) (fejerSincKernel T)).symm
  exact ⟨by linarith, by linarith⟩

/-- For `0 < T` and `u : ℝ`, `∫ y in (-∞, u], fejerSincKernel T y = 1 / 2 + fejerSincPrim T u`. -/
theorem setIntegral_Iic_fejerSincKernel {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ∫ y in Set.Iic u, fejerSincKernel T y = 1 / 2 + fejerSincPrim T u := by
  have hint := integrable_fejerSincKernel T
  have h0 := (setIntegral_Ioi_and_Iic_zero_fejerSincKernel hT).2
  rw [fejerSincPrim_eq_intervalIntegral]
  rcases le_or_gt 0 u with hu | hu
  · have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 u) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
    rw [← Set.Iic_union_Ioc_eq_Iic hu, setIntegral_union hdisj measurableSet_Ioc
      hint.integrableOn hint.integrableOn, h0, intervalIntegral.integral_of_le hu]
  · have hdisj : Disjoint (Set.Iic u) (Set.Ioc u 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
    have hsplit : (∫ y in Set.Iic u, fejerSincKernel T y) +
        (∫ y in Set.Ioc u 0, fejerSincKernel T y) = 1 / 2 := by
      rw [← setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn,
        Set.Iic_union_Ioc_eq_Iic hu.le, h0]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hu.le]; linarith

/-- Uniform primitive bound `|fejerSincPrim T y| ≤ 1 / 2` for all `T, y : ℝ`. -/
theorem abs_fejerSincPrim_le_half (T y : ℝ) : |fejerSincPrim T y| ≤ 1 / 2 := by
  have hpos : ∀ {S : ℝ}, 0 < S → |fejerSincPrim S y| ≤ 1 / 2 := fun {S} hS ↦ by
    have hIic := setIntegral_Iic_fejerSincKernel hS y
    have hlow : 0 ≤ ∫ u in Set.Iic y, fejerSincKernel S u :=
      setIntegral_nonneg measurableSet_Iic fun u _ ↦ fejerSincKernel_nonneg hS.le u
    have hhigh : ∫ u in Set.Iic y, fejerSincKernel S u ≤ 1 := by
      rw [← integral_fejerSincKernel hS]
      exact setIntegral_le_integral (integrable_fejerSincKernel S)
        (ae_of_all _ (fejerSincKernel_nonneg hS.le))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · rw [← abs_neg, ← fejerSincPrim_neg_left]; exact hpos (neg_pos.mpr hT)
  · rw [fejerSincPrim_zero_left, abs_zero]; norm_num
  · exact hpos hT

/-- For `0 < T`, `fejerSincPrim T y → 1 / 2` as `y → +∞`. -/
theorem tendsto_fejerSincPrim_atTop {T : ℝ} (hT : 0 < T) :
    Tendsto (fejerSincPrim T) atTop (𝓝 (1 / 2)) := by
  rw [funext (fejerSincPrim_eq_intervalIntegral T),
    ← (setIntegral_Ioi_and_Iic_zero_fejerSincKernel hT).1]
  exact intervalIntegral_tendsto_integral_Ioi 0
    (integrable_fejerSincKernel T).integrableOn tendsto_id

/-- For `0 < T`, `fejerSincPrim T y → -1 / 2` as `y → -∞`. -/
theorem tendsto_fejerSincPrim_atBot {T : ℝ} (hT : 0 < T) :
    Tendsto (fejerSincPrim T) atBot (𝓝 (-(1 / 2))) := by
  simpa only [Function.comp_def, fejerSincPrim_neg_right, neg_neg] using
    ((tendsto_fejerSincPrim_atTop hT).comp tendsto_neg_atBot_atTop).neg

/-- Non-vacuity witness on `ℝ`: for `0 < T`, `fejerSincPrim T` takes both signs. -/
theorem exists_fejerSincPrim_pos_and_neg {T : ℝ} (hT : 0 < T) :
    (∃ y : ℝ, 0 < fejerSincPrim T y) ∧ (∃ y : ℝ, fejerSincPrim T y < 0) :=
  ⟨((tendsto_fejerSincPrim_atTop hT).eventually (eventually_gt_nhds (by norm_num))).exists,
    ((tendsto_fejerSincPrim_atBot hT).eventually (eventually_lt_nhds (by norm_num))).exists⟩

/-- Inverse-square tail bound: for `0 < T` and `0 < s`,
`∫ y in {y : ℝ | s < |y|}, fejerSincKernel T y ≤ 4 / (π T s)`. -/
theorem setIntegral_abs_gt_fejerSincKernel_le {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    ∫ y in {y : ℝ | s < |y|}, fejerSincKernel T y ≤ 4 / (Real.pi * T * s) := by
  have hset : {y : ℝ | s < |y|} = (Set.Icc (-s) s)ᶜ := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le]
  rw [hset]
  simp_rw [fejerSincKernel_eq_euclideanFejerKernel hT.le]
  refine (PaperLib.Real.setIntegral_compl_Icc_euclideanFejerKernel_le (by positivity) hs)
    |>.trans_eq ?_
  field_simp; ring

end ProbabilityTheory
