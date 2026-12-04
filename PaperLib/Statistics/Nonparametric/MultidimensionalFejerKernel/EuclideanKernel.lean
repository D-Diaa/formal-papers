module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg

/-!
# Continuous Multidimensional Euclidean Bartlett Window and Fejér Kernel

This file develops the continuous univariate and multidimensional Euclidean Bartlett (tent)
spectral weight and Fejér (`sinc²`) kernel on `ℝ` and `d → ℝ`, together with their centered boxcar
autoconvolution representation, subtraction-form positive definiteness, exact `±2πi` Fourier
transform and Bochner inversion identities, unique Bochner representing probability-measure
characterization, and explicit `L¹` tail concentration bounds outside `[-δ, δ]^d`.

## Main declarations

* `PaperLib.Real.euclideanBartlettWeight`: continuous univariate Bartlett tent weight `max 0 (1 -
  |ξ| / T)` for `0 < T` (`0` for `T ≤ 0`), with open support `(-T, T)`
  (`PaperLib.Real.support_euclideanBartlettWeight`).
* `PaperLib.Real.euclideanFejerKernel`: continuous univariate Euclidean Fejér kernel
  `T * Real.sinc (Real.pi * T * x) ^ 2` for `0 < T` (`0` for `T ≤ 0`), with away-from-zero formula
  `PaperLib.Real.euclideanFejerKernel_of_ne_zero`.
* `PaperLib.Real.mEuclideanBartlettWeight` and `PaperLib.Real.mEuclideanFejerKernel`:
  multidimensional tensor-product Bartlett weight and Euclidean Fejér kernel on `d → ℝ`.
* `PaperLib.Real.euclideanBartlettWeight_eq_inv_mul_integral_indicator`,
  `PaperLib.Real.isPositiveDefiniteSub_euclideanBartlettWeight`, and
  `PaperLib.Real.isPositiveDefiniteSub_mEuclideanBartlettWeight`: centered `[-T / 2, T / 2]`
  indicator autoconvolution identity and subtraction-form positive definiteness of the Bartlett
  weights, contrasted with the univariate and multidimensional boxcar counterexamples
  `PaperLib.Real.not_isPositiveDefiniteSub_boxcar` and
  `PaperLib.Real.not_isPositiveDefiniteSub_mBoxcar`.
* `PaperLib.Real.integral_euclideanBartlettWeight_mul_cexp`,
  `PaperLib.Real.integral_euclideanBartlettWeight_mul_cexp_neg`,
  `PaperLib.Real.fourierInv_euclideanBartlettWeight`,
  `PaperLib.Real.integral_mEuclideanBartlettWeight_mul_cexp`, and
  `PaperLib.Real.integral_mEuclideanBartlettWeight_mul_cexp_neg`: exact `±2πi` Fourier integral
  evaluations of the Bartlett weight to the Euclidean Fejér kernel.
* `PaperLib.Real.integrable_euclideanFejerKernel`, `PaperLib.Real.integral_euclideanFejerKernel`,
  `PaperLib.Real.integral_euclideanFejerKernel_mul_cexp`,
  `PaperLib.Real.integral_euclideanFejerKernel_mul_cexp_pos`,
  `PaperLib.Real.integrable_mEuclideanFejerKernel`, `PaperLib.Real.integral_mEuclideanFejerKernel`,
  `PaperLib.Real.integral_mEuclideanFejerKernel_mul_cexp`, and
  `PaperLib.Real.integral_mEuclideanFejerKernel_mul_cexp_pos`: `L¹` integrability, unit total mass,
  and `±2πi` Bochner Fourier inversion of the Fejér kernel.
* `PaperLib.Real.mEuclideanFejerMeasure`,
  `PaperLib.Real.isProbabilityMeasure_mEuclideanFejerMeasure`,
  `PaperLib.Real.not_isProbabilityMeasure_mEuclideanFejerMeasure_zero`,
  `PaperLib.Real.integral_cexp_mEuclideanFejerMeasure`, and
  `PaperLib.Real.eq_mEuclideanFejerMeasure_of_forall_integral_cexp`: the bundled Fejér Borel
  probability measure on `d → ℝ` and its uniqueness as the Bochner representing measure of
  `PaperLib.Real.mEuclideanBartlettWeight`.
* `PaperLib.Real.setIntegral_compl_Icc_euclideanFejerKernel_le` and
  `PaperLib.Real.setIntegral_compl_pi_Icc_mEuclideanFejerKernel_le`: explicit `O(1 / (δ T))` tail
  bounds outside `[-δ, δ]` and `[-δ, δ]^d`.
-/

public section

open ComplexConjugate Filter MeasureTheory
open scoped ComplexOrder FourierTransform Topology

namespace PaperLib.Real

open _root_.Real

/-! ### 1. Univariate and multidimensional Euclidean Bartlett weight and Fejér kernel -/

/-- The continuous univariate Euclidean Bartlett (tent) spectral weight with cutoff `T`, equal to
`max 0 (1 - |ξ| / T)` for `0 < T` and identically `0` for `T ≤ 0`. -/
@[pp_nodot]
noncomputable def euclideanBartlettWeight (T ξ : ℝ) : ℝ :=
  if 0 < T then max 0 (1 - |ξ| / T) else 0

/-- The continuous univariate Euclidean Fejér (`sinc²`) kernel with bandwidth `T`, equal to
`T * Real.sinc (Real.pi * T * x) ^ 2` for `0 < T` and identically `0` for `T ≤ 0`. -/
@[pp_nodot]
noncomputable def euclideanFejerKernel (T x : ℝ) : ℝ :=
  if 0 < T then T * Real.sinc (Real.pi * T * x) ^ 2 else 0

/-- Unfolding equation for `PaperLib.Real.euclideanBartlettWeight`. -/
theorem euclideanBartlettWeight_def (T ξ : ℝ) :
    euclideanBartlettWeight T ξ = if 0 < T then max 0 (1 - |ξ| / T) else 0 := by rfl

/-- Unfolding equation for `PaperLib.Real.euclideanFejerKernel`. -/
theorem euclideanFejerKernel_def (T x : ℝ) :
    euclideanFejerKernel T x = if 0 < T then T * Real.sinc (Real.pi * T * x) ^ 2 else 0 := by rfl

/-- For `T ≤ 0`, `euclideanBartlettWeight T` vanishes identically. -/
theorem euclideanBartlettWeight_of_nonpos {T : ℝ} (hT : T ≤ 0) (ξ : ℝ) :
    euclideanBartlettWeight T ξ = 0 :=
  ite_eq_right (not_lt.mpr hT)

/-- For `T ≤ 0`, `euclideanFejerKernel T` vanishes identically. -/
theorem euclideanFejerKernel_of_nonpos {T : ℝ} (hT : T ≤ 0) (x : ℝ) :
    euclideanFejerKernel T x = 0 :=
  ite_eq_right (not_lt.mpr hT)

/-- At zero cutoff `T = 0`, `euclideanBartlettWeight 0` vanishes identically. -/
@[simp, grind =]
theorem euclideanBartlettWeight_zero_left (ξ : ℝ) : euclideanBartlettWeight 0 ξ = 0 :=
  euclideanBartlettWeight_of_nonpos le_rfl ξ

/-- At zero bandwidth `T = 0`, `euclideanFejerKernel 0` vanishes identically. -/
@[simp, grind =]
theorem euclideanFejerKernel_zero_left (x : ℝ) : euclideanFejerKernel 0 x = 0 :=
  euclideanFejerKernel_of_nonpos le_rfl x

/-- For `0 < T`, `euclideanBartlettWeight T ξ = max 0 (1 - |ξ| / T)`. -/
theorem euclideanBartlettWeight_of_pos {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    euclideanBartlettWeight T ξ = max 0 (1 - |ξ| / T) :=
  ite_eq_left hT

/-- For `0 < T`, `euclideanFejerKernel T x = T * Real.sinc (Real.pi * T * x) ^ 2`. -/
theorem euclideanFejerKernel_of_pos {T : ℝ} (hT : 0 < T) (x : ℝ) :
    euclideanFejerKernel T x = T * Real.sinc (Real.pi * T * x) ^ 2 :=
  ite_eq_left hT

/-- For `0 < T` and `x ≠ 0`, `euclideanFejerKernel T x = sin(π T x)² / (π² T x²)`. -/
theorem euclideanFejerKernel_of_ne_zero {T x : ℝ} (hT : 0 < T) (hx : x ≠ 0) :
    euclideanFejerKernel T x = Real.sin (Real.pi * T * x) ^ 2 / (Real.pi ^ 2 * T * x ^ 2) := by
  have hθ : Real.pi * T * x ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hT.ne') hx
  rw [euclideanFejerKernel_of_pos hT, Real.sinc_of_ne_zero hθ]
  field_simp

/-- Inside `[-T, T]` for `0 < T`, the Bartlett weight equals `1 - |ξ| / T`. -/
theorem euclideanBartlettWeight_of_abs_le {T ξ : ℝ} (hT : 0 < T) (hξ : |ξ| ≤ T) :
    euclideanBartlettWeight T ξ = 1 - |ξ| / T := by
  rw [euclideanBartlettWeight_of_pos hT, max_eq_right_iff, sub_nonneg, div_le_one hT]
  exact hξ

/-- Outside `(-T, T)`, the Bartlett weight vanishes unconditionally in `T`. -/
theorem euclideanBartlettWeight_of_le_abs {T ξ : ℝ} (hξ : T ≤ |ξ|) :
    euclideanBartlettWeight T ξ = 0 := by
  by_cases hT : 0 < T
  · rw [euclideanBartlettWeight_of_pos hT, max_eq_left_iff, sub_nonpos, one_le_div hT]
    exact hξ
  · exact euclideanBartlettWeight_of_nonpos (not_lt.mp hT) ξ

/-- For `0 < T`, the open support of `euclideanBartlettWeight T` is `(-T, T)`. -/
theorem support_euclideanBartlettWeight {T : ℝ} (hT : 0 < T) :
    Function.support (euclideanBartlettWeight T) = Set.Ioo (-T) T := by
  ext ξ
  rw [Function.mem_support, euclideanBartlettWeight_of_pos hT, ne_eq, max_eq_left_iff,
    not_le, sub_pos, div_lt_one hT, abs_lt, Set.mem_Ioo]

/-- At the origin `ξ = 0`, `euclideanBartlettWeight T 0 = 1` for every `0 < T`. -/
@[simp, grind =]
theorem euclideanBartlettWeight_zero_right {T : ℝ} (hT : 0 < T) :
    euclideanBartlettWeight T 0 = 1 := by
  simp [euclideanBartlettWeight_of_pos hT]

/-- At the origin `x = 0`, `euclideanFejerKernel T 0 = T` for every `0 < T`. -/
@[simp, grind =]
theorem euclideanFejerKernel_zero_right {T : ℝ} (hT : 0 < T) :
    euclideanFejerKernel T 0 = T := by
  simp [euclideanFejerKernel_of_pos hT]

/-- The univariate Euclidean Bartlett weight is even in `ξ`. -/
@[simp, grind =]
theorem euclideanBartlettWeight_neg (T ξ : ℝ) :
    euclideanBartlettWeight T (-ξ) = euclideanBartlettWeight T ξ := by
  simp [euclideanBartlettWeight_def]

/-- The univariate Euclidean Fejér kernel is even in `x`. -/
@[simp, grind =]
theorem euclideanFejerKernel_neg (T x : ℝ) :
    euclideanFejerKernel T (-x) = euclideanFejerKernel T x := by
  simp [euclideanFejerKernel_def, mul_neg]

/-- The univariate Bartlett weight is everywhere nonnegative. -/
theorem euclideanBartlettWeight_nonneg (T ξ : ℝ) : 0 ≤ euclideanBartlettWeight T ξ := by
  by_cases hT : 0 < T
  · rw [euclideanBartlettWeight_of_pos hT]
    exact le_max_left 0 _
  · rw [euclideanBartlettWeight_of_nonpos (not_lt.mp hT)]

/-- The univariate Euclidean Fejér kernel is everywhere nonnegative. -/
theorem euclideanFejerKernel_nonneg (T x : ℝ) : 0 ≤ euclideanFejerKernel T x := by
  by_cases hT : 0 < T
  · rw [euclideanFejerKernel_of_pos hT]
    exact mul_nonneg hT.le (sq_nonneg _)
  · rw [euclideanFejerKernel_of_nonpos (not_lt.mp hT)]

/-- The univariate Bartlett weight never exceeds `1`. -/
theorem euclideanBartlettWeight_le_one (T ξ : ℝ) : euclideanBartlettWeight T ξ ≤ 1 := by
  by_cases hT : 0 < T
  · rw [euclideanBartlettWeight_of_pos hT]
    exact max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg ξ) hT.le))
  · rw [euclideanBartlettWeight_of_nonpos (not_lt.mp hT)]
    exact zero_le_one

/-- For `0 ≤ T`, the univariate Euclidean Fejér kernel is bounded above by `T`. -/
theorem euclideanFejerKernel_le {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    euclideanFejerKernel T x ≤ T := by
  rcases hT.eq_or_lt with rfl | hTpos
  · simp
  · rw [euclideanFejerKernel_of_pos hTpos]
    have hsinc : Real.sinc (Real.pi * T * x) ^ 2 ≤ 1 := by
      simpa [sq_le_one_iff_abs_le_one] using abs_sinc_le_one (Real.pi * T * x)
    exact mul_le_of_le_one_right hTpos.le hsinc

/-- The univariate Bartlett weight is continuous in the frequency variable. -/
@[fun_prop]
theorem continuous_euclideanBartlettWeight (T : ℝ) : Continuous (euclideanBartlettWeight T) := by
  by_cases hT : 0 < T
  · rw [funext (euclideanBartlettWeight_of_pos hT)]
    fun_prop
  · rw [funext (euclideanBartlettWeight_of_nonpos (not_lt.mp hT))]
    exact continuous_const

/-- The univariate Euclidean Fejér kernel is continuous in the spatial variable. -/
@[fun_prop]
theorem continuous_euclideanFejerKernel (T : ℝ) : Continuous (euclideanFejerKernel T) := by
  by_cases hT : 0 < T
  · rw [funext (euclideanFejerKernel_of_pos hT)]
    fun_prop
  · rw [funext (euclideanFejerKernel_of_nonpos (not_lt.mp hT))]
    exact continuous_const

/-- The univariate Bartlett weight has compact support (contained in `[-T, T]`). -/
theorem hasCompactSupport_euclideanBartlettWeight (T : ℝ) :
    HasCompactSupport (euclideanBartlettWeight T) := by
  refine HasCompactSupport.intro (K := Set.Icc (-T) T) isCompact_Icc fun ξ hξ ↦
    euclideanBartlettWeight_of_le_abs ?_
  by_contra! hlt
  exact hξ (abs_le.mp hlt.le)

/-- The univariate Bartlett weight is Lebesgue integrable on `ℝ`. -/
theorem integrable_euclideanBartlettWeight (T : ℝ) :
    MeasureTheory.Integrable (euclideanBartlettWeight T) :=
  (continuous_euclideanBartlettWeight T).integrable_of_hasCompactSupport
    (hasCompactSupport_euclideanBartlettWeight T)

section MultidimensionalDefs

variable {d : Type*} [Fintype d]

/-- The multidimensional tensor-product Euclidean Bartlett spectral weight on `d → ℝ` with
coordinate cutoffs `T : d → ℝ`. -/
noncomputable def mEuclideanBartlettWeight (T ξ : d → ℝ) : ℝ :=
  ∏ i : d, euclideanBartlettWeight (T i) (ξ i)

/-- The multidimensional tensor-product Euclidean Fejér kernel on `d → ℝ` with coordinate
bandwidths `T : d → ℝ`. -/
noncomputable def mEuclideanFejerKernel (T x : d → ℝ) : ℝ :=
  ∏ i : d, euclideanFejerKernel (T i) (x i)

/-- Unfolding equation for `PaperLib.Real.mEuclideanBartlettWeight`. -/
theorem mEuclideanBartlettWeight_def (T ξ : d → ℝ) :
    mEuclideanBartlettWeight T ξ = ∏ i : d, euclideanBartlettWeight (T i) (ξ i) := by rfl

/-- Unfolding equation for `PaperLib.Real.mEuclideanFejerKernel`. -/
theorem mEuclideanFejerKernel_def (T x : d → ℝ) :
    mEuclideanFejerKernel T x = ∏ i : d, euclideanFejerKernel (T i) (x i) := by rfl

/-- At zero cutoff tuple `0 : d → ℝ` on a nonempty index type `d`, `mEuclideanBartlettWeight`
vanishes identically. -/
@[simp, grind =]
theorem mEuclideanBartlettWeight_zero_left [Nonempty d] (ξ : d → ℝ) :
    mEuclideanBartlettWeight (0 : d → ℝ) ξ = 0 := by
  obtain ⟨i⟩ := ‹Nonempty d›
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- At zero bandwidth tuple `0 : d → ℝ` on a nonempty index type `d`, `mEuclideanFejerKernel`
vanishes identically. -/
@[simp, grind =]
theorem mEuclideanFejerKernel_zero_left [Nonempty d] (x : d → ℝ) :
    mEuclideanFejerKernel (0 : d → ℝ) x = 0 := by
  obtain ⟨i⟩ := ‹Nonempty d›
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- At the origin `0 : d → ℝ`, `mEuclideanBartlettWeight T 0 = 1` when every `T i > 0`. -/
@[simp, grind =]
theorem mEuclideanBartlettWeight_zero_right {T : d → ℝ} (hT : ∀ i, 0 < T i) :
    mEuclideanBartlettWeight T 0 = 1 := by
  simp [mEuclideanBartlettWeight_def, hT]

/-- At the origin `0 : d → ℝ`, `mEuclideanFejerKernel T 0 = ∏ i, T i` when every `T i > 0`. -/
@[simp, grind =]
theorem mEuclideanFejerKernel_zero_right {T : d → ℝ} (hT : ∀ i, 0 < T i) :
    mEuclideanFejerKernel T 0 = ∏ i, T i := by
  simp [mEuclideanFejerKernel_def, hT]

/-- The multidimensional Euclidean Bartlett weight is even in `ξ`. -/
@[simp, grind =]
theorem mEuclideanBartlettWeight_neg (T ξ : d → ℝ) :
    mEuclideanBartlettWeight T (-ξ) = mEuclideanBartlettWeight T ξ := by
  simp [mEuclideanBartlettWeight_def]

/-- The multidimensional Euclidean Fejér kernel is even in `x`. -/
@[simp, grind =]
theorem mEuclideanFejerKernel_neg (T x : d → ℝ) :
    mEuclideanFejerKernel T (-x) = mEuclideanFejerKernel T x := by
  simp [mEuclideanFejerKernel_def]

/-- The multidimensional Bartlett weight is everywhere nonnegative. -/
theorem mEuclideanBartlettWeight_nonneg (T ξ : d → ℝ) :
    0 ≤ mEuclideanBartlettWeight T ξ :=
  Finset.prod_nonneg fun i _ ↦ euclideanBartlettWeight_nonneg (T i) (ξ i)

/-- The multidimensional Euclidean Fejér kernel is everywhere nonnegative. -/
theorem mEuclideanFejerKernel_nonneg (T x : d → ℝ) :
    0 ≤ mEuclideanFejerKernel T x :=
  Finset.prod_nonneg fun i _ ↦ euclideanFejerKernel_nonneg (T i) (x i)

/-- The multidimensional Bartlett weight never exceeds `1`. -/
theorem mEuclideanBartlettWeight_le_one (T ξ : d → ℝ) :
    mEuclideanBartlettWeight T ξ ≤ 1 := by
  rw [mEuclideanBartlettWeight_def, ← Finset.prod_const_one (s := (Finset.univ : Finset d))]
  gcongr with i
  exacts [fun j _ ↦ euclideanBartlettWeight_nonneg (T j) (ξ j),
    euclideanBartlettWeight_le_one (T i) (ξ i)]

/-- When all coordinate bandwidths are nonnegative, the multidimensional Euclidean Fejér kernel is
bounded above by `∏ i, T i`. -/
theorem mEuclideanFejerKernel_le {T : d → ℝ} (hT : ∀ i, 0 ≤ T i) (x : d → ℝ) :
    mEuclideanFejerKernel T x ≤ ∏ i, T i := by
  rw [mEuclideanFejerKernel_def]
  gcongr with i
  exacts [fun j _ ↦ euclideanFejerKernel_nonneg (T j) (x j), euclideanFejerKernel_le (hT i) (x i)]

/-- The multidimensional Bartlett weight is continuous on `d → ℝ`. -/
@[fun_prop]
theorem continuous_mEuclideanBartlettWeight (T : d → ℝ) :
    Continuous (mEuclideanBartlettWeight T) := by
  rw [funext (mEuclideanBartlettWeight_def T)]
  fun_prop

/-- The multidimensional Euclidean Fejér kernel is continuous on `d → ℝ`. -/
@[fun_prop]
theorem continuous_mEuclideanFejerKernel (T : d → ℝ) :
    Continuous (mEuclideanFejerKernel T) := by
  rw [funext (mEuclideanFejerKernel_def T)]
  fun_prop

/-- The multidimensional Bartlett weight has compact support on `d → ℝ`. -/
theorem hasCompactSupport_mEuclideanBartlettWeight (T : d → ℝ) :
    HasCompactSupport (mEuclideanBartlettWeight T) := by
  refine HasCompactSupport.intro
    (K := Set.pi Set.univ fun i : d ↦ Set.Icc (-T i) (T i))
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) fun ξ hξ ↦ ?_
  simp only [Set.mem_univ_pi, not_forall] at hξ
  obtain ⟨i, hi⟩ := hξ
  refine Finset.prod_eq_zero (Finset.mem_univ i) (euclideanBartlettWeight_of_le_abs ?_)
  by_contra! hlt
  exact hi (abs_le.mp hlt.le)

/-- The multidimensional Bartlett weight is Lebesgue integrable on `d → ℝ`. -/
theorem integrable_mEuclideanBartlettWeight (T : d → ℝ) :
    MeasureTheory.Integrable (mEuclideanBartlettWeight T) :=
  (continuous_mEuclideanBartlettWeight T).integrable_of_hasCompactSupport
    (hasCompactSupport_mEuclideanBartlettWeight T)

end MultidimensionalDefs

/-! ### 2. Positive definiteness and exact Fourier transform of the Bartlett weight -/

/-- Self-convolution representation of the univariate Bartlett tent weight via shifted boxcar
indicators of length `T > 0`. -/
private lemma integral_indicator_Icc_mul_eq_euclideanBartlettWeight {T : ℝ} (hT : 0 < T)
    (a b : ℝ) :
    T⁻¹ * ∫ u : ℝ, (Set.Icc a (a + T)).indicator (fun _ ↦ (1 : ℝ)) u *
      (Set.Icc b (b + T)).indicator (fun _ ↦ (1 : ℝ)) u =
      euclideanBartlettWeight T (a - b) := by
  have hprod : (fun u : ℝ ↦ (Set.Icc a (a + T)).indicator (fun _ ↦ (1 : ℝ)) u *
        (Set.Icc b (b + T)).indicator (fun _ ↦ (1 : ℝ)) u) =
      (Set.Icc (max a b) (min (a + T) (b + T))).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u
    rw [← Set.Icc_inter_Icc]
    simp only [Set.indicator, Set.mem_inter_iff]
    split_ifs <;> simp_all
  have hlen : min (a + T) (b + T) - max a b = T - |a - b| := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left (by linarith), max_eq_right hab, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left hba, abs_of_nonneg (by linarith)]
      ring
  have htoReal : (ENNReal.ofReal (T - |a - b|)).toReal = max 0 (T - |a - b|) := by
    by_cases hsub : 0 ≤ T - |a - b|
    · rw [ENNReal.toReal_ofReal hsub, max_eq_right hsub]
    · have hle : T - |a - b| ≤ 0 := le_of_not_ge hsub
      rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero, max_eq_left hle]
  rw [hprod, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Icc, hlen, htoReal, mul_max_of_nonneg _ _ (inv_nonneg.mpr hT.le),
    mul_zero, euclideanBartlettWeight_of_pos hT]
  congr 1
  field_simp

/-- Centered boxcar autoconvolution identity: for `0 < T` and every `ξ : ℝ`, the univariate
Bartlett weight is `T⁻¹` times the Lebesgue autoconvolution of the indicator of `[-T / 2, T / 2]`.
-/
theorem euclideanBartlettWeight_eq_inv_mul_integral_indicator {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    euclideanBartlettWeight T ξ =
      T⁻¹ * ∫ u : ℝ, Set.indicator (Set.Icc (-(T / 2)) (T / 2)) (fun _ ↦ (1 : ℝ)) u *
        Set.indicator (Set.Icc (-(T / 2)) (T / 2)) (fun _ ↦ (1 : ℝ)) (u + ξ) := by
  have h := (integral_indicator_Icc_mul_eq_euclideanBartlettWeight hT
    (-(T / 2)) (-(T / 2) - ξ)).symm
  rw [(by ring : -(T / 2) + T = T / 2), (by ring : -(T / 2) - (-(T / 2) - ξ) = ξ)] at h
  rw [h]
  congr 2
  ext u
  congr 1
  simp only [Set.indicator, Set.mem_Icc]
  exact if_congr ⟨fun hu ↦ ⟨by linarith, by linarith⟩, fun hu ↦ ⟨by linarith, by linarith⟩⟩ rfl rfl

/-- The univariate Bartlett weight is subtraction-form positive definite on `ℝ` for every
`T : ℝ`. -/
theorem isPositiveDefiniteSub_euclideanBartlettWeight (T : ℝ) :
    TauCeti.IsPositiveDefiniteSub (fun ξ : ℝ ↦ (euclideanBartlettWeight T ξ : ℂ)) := by
  by_cases hT : 0 < T
  · rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
    intro n c v
    let ind : ℝ → ℝ → ℂ := fun a u ↦ ((Set.Icc a (a + T)).indicator (fun _ ↦ (1 : ℝ)) u : ℂ)
    have hind_int : ∀ a b : ℝ, Integrable (fun u : ℝ ↦ ind a u * conj (ind b u)) := fun a b ↦ by
      have heq : (fun u : ℝ ↦ ind a u * conj (ind b u)) =
          fun u : ℝ ↦ (((Set.Icc a (a + T) ∩ Set.Icc b (b + T)).indicator
            (fun _ ↦ (1 : ℝ)) u : ℝ) : ℂ) := by
        ext u
        simp only [ind, Set.indicator, Set.mem_inter_iff]
        split_ifs <;> simp_all
      rw [heq]
      exact Integrable.ofReal ((continuousOn_const.integrableOn_compact
        (isCompact_Icc.inter isCompact_Icc)).integrable_indicator
        (measurableSet_Icc.inter measurableSet_Icc))
    have hterm : ∀ i j : Fin n,
        c i * conj (c j) * (euclideanBartlettWeight T (v i - v j) : ℂ) =
          ((T⁻¹ : ℝ) : ℂ) * ∫ u : ℝ, c i * conj (c j) * (ind (v i) u * conj (ind (v j) u)) := by
      intro i j
      rw [← integral_indicator_Icc_mul_eq_euclideanBartlettWeight hT (v i) (v j),
        Complex.ofReal_mul, integral_const_mul, ← integral_complex_ofReal]
      have hreal : (fun u : ℝ ↦ (((Set.Icc (v i) (v i + T)).indicator (fun _ ↦ (1 : ℝ)) u *
            (Set.Icc (v j) (v j + T)).indicator (fun _ ↦ (1 : ℝ)) u : ℝ) : ℂ)) =
          fun u : ℝ ↦ ind (v i) u * conj (ind (v j) u) := by
        ext u
        simp only [ind, Set.indicator]
        split_ifs <;> simp
      rw [hreal]
      ring
    simp_rw [hterm, ← Finset.mul_sum,
      ← integral_finsetSum Finset.univ fun j _ ↦ (hind_int _ (v j)).const_mul _]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hind_int (v i) (v j)).const_mul _]
    have hnormSq : (fun u : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
          c i * conj (c j) * (ind (v i) u * conj (ind (v j) u))) =
        fun u : ℝ ↦ ((Complex.normSq (∑ i : Fin n, c i * ind (v i) u) : ℝ) : ℂ) := by
      ext u
      rw [← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
    rw [hnormSq, integral_complex_ofReal, ← Complex.ofReal_mul]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr
      (mul_nonneg (inv_nonneg.mpr hT.le) (integral_nonneg fun u ↦ Complex.normSq_nonneg _))
  · simpa only [euclideanBartlettWeight_of_nonpos (not_lt.mp hT), Complex.ofReal_zero] using
      (TauCeti.isPositiveDefiniteSub_zero (G := ℝ))

/-- The multidimensional Bartlett weight is subtraction-form positive definite on `d → ℝ`. -/
theorem isPositiveDefiniteSub_mEuclideanBartlettWeight {d : Type*} [Fintype d] (T : d → ℝ) :
    TauCeti.IsPositiveDefiniteSub (fun ξ : d → ℝ ↦ (mEuclideanBartlettWeight T ξ : ℂ)) := by
  simp_rw [mEuclideanBartlettWeight_def, Complex.ofReal_prod]
  exact TauCeti.IsPositiveDefiniteSub.prod fun i _ ↦
    (isPositiveDefiniteSub_euclideanBartlettWeight (T i)).comp_addMonoidHom
      (Pi.evalAddMonoidHom (fun _ : d ↦ ℝ) i)

/-- Negative witness on the `[Nontrivial]` group `ℝ`: unlike the triangular Bartlett tent weight,
the raw rectangular boxcar indicator of `[-1, 1]` is **not** positive definite. Evaluating the
Hermitian form at `v = ![0, 1, 2]` with weights `c = ![1, -1, 1]` yields `3 - 4 = -1 < 0`. -/
theorem not_isPositiveDefiniteSub_boxcar :
    ¬ TauCeti.IsPositiveDefiniteSub (fun ξ : ℝ ↦ if |ξ| ≤ 1 then (1 : ℂ) else 0) := by
  intro hpd
  have h := (Complex.nonneg_iff.mp
    (TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mp hpd 3 ![1, -1, 1] ![0, 1, 2])).1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  norm_num at h

/-- Multidimensional negative witness on `d → ℝ` for any finite nonempty index type `d`: the unit
hypercube boxcar indicator of `[-1, 1]^d` is **not** subtraction-form positive definite. -/
theorem not_isPositiveDefiniteSub_mBoxcar {d : Type*} [Fintype d] [Nonempty d] :
    ¬ TauCeti.IsPositiveDefiniteSub
      (fun ξ : d → ℝ ↦ if ∀ i : d, |ξ i| ≤ 1 then (1 : ℂ) else 0) := by
  intro hpd
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let φ : ℝ →+ (d → ℝ) := { toFun := fun t _ ↦ t, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have heq : (fun t : ℝ ↦ if ∀ _ : d, |t| ≤ 1 then (1 : ℂ) else 0) =
      fun t : ℝ ↦ if |t| ≤ 1 then (1 : ℂ) else 0 :=
    funext fun t ↦ if_congr ⟨fun h ↦ h i₀, fun h _ ↦ h⟩ rfl rfl
  exact not_isPositiveDefiniteSub_boxcar (heq ▸ hpd.comp_addMonoidHom φ)

/-- Real interval integral underlying the Fourier transform of the univariate Bartlett weight. -/
private lemma intervalIntegral_one_sub_div_mul_cos {T : ℝ} (hT : 0 < T) (x : ℝ) :
    2 * (∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * Real.cos (2 * Real.pi * x * ξ)) =
      euclideanFejerKernel T x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ ↦ s - s * s / (2 * T))
          ((1 - ξ / T) * Real.cos (2 * Real.pi * 0 * ξ)) ξ := by
      intro ξ _
      convert (hasDerivAt_id' ξ).sub (((hasDerivAt_id' ξ).mul (hasDerivAt_id' ξ)).div_const (2 * T))
        using 1
      rw [mul_zero, zero_mul, Real.cos_zero, mul_one]
      field_simp
      ring
    have hint : IntervalIntegrable
        (fun ξ : ℝ ↦ (1 - ξ / T) * Real.cos (2 * Real.pi * 0 * ξ)) volume 0 T :=
      (by fun_prop : Continuous _).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      euclideanFejerKernel_zero_right hT]
    field_simp
    ring
  · set ω : ℝ := 2 * Real.pi * x
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
    let F : ℝ → ℝ :=
      fun s ↦ (1 - s / T) * (Real.sin (ω * s) / ω) - Real.cos (ω * s) / (T * ω ^ 2)
    have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt F ((1 - ξ / T) * Real.cos (ω * ξ)) ξ := fun ξ _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / T) (0 - 1 / T) ξ :=
        (hasDerivAt_const ξ 1).sub ((hasDerivAt_id' ξ).div_const T)
      have h2 := (((hasDerivAt_id' ξ).const_mul ω).sin).div_const ω
      have h3 := (((hasDerivAt_id' ξ).const_mul ω).cos).div_const (T * ω ^ 2)
      convert (h1.mul h2).sub h3 using 1
      field_simp
      ring
    have hint : IntervalIntegrable (fun ξ : ℝ ↦ (1 - ξ / T) * Real.cos (ω * ξ)) volume 0 T :=
      (by fun_prop : Continuous _).intervalIntegrable 0 T
    have hcos : 1 - Real.cos (ω * T) = 2 * Real.sin (Real.pi * T * x) ^ 2 := by
      have harg : ω * T = 2 * (Real.pi * T * x) := by simp only [ω]; ring
      rw [harg, Real.cos_two_mul, Real.cos_sq']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      euclideanFejerKernel_of_ne_zero hT hx]
    have hdiff : F T - F 0 = (1 - Real.cos (ω * T)) / (T * ω ^ 2) := by
      simp only [F, div_self hT.ne', sub_self, zero_mul, zero_div, mul_zero, Real.sin_zero,
        Real.cos_zero]
      ring
    rw [hdiff, hcos]
    simp only [ω]
    field_simp

/-- For `0 < T`, the Fourier integral of the univariate Bartlett weight against `exp(2πi ξ x)`
equals the Euclidean Fejér kernel `euclideanFejerKernel T x`. -/
theorem integral_euclideanBartlettWeight_mul_cexp {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∫ ξ : ℝ, (euclideanBartlettWeight T ξ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ξ * x) = euclideanFejerKernel T x := by
  let g : ℝ → ℂ := fun ξ ↦
    (euclideanBartlettWeight T ξ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ * x)
  have hg_cont : Continuous g := by fun_prop
  have hsupp : Function.support g ⊆ Set.Ioc (-T) T := by
    intro ξ hξ
    have hmem : ξ ∈ Function.support (euclideanBartlettWeight T) := fun h0 ↦ hξ (by simp [g, h0])
    rw [support_euclideanBartlettWeight hT] at hmem
    exact ⟨hmem.1, hmem.2.le⟩
  change ∫ ξ : ℝ, g ξ = euclideanFejerKernel T x
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    ← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (-T) 0)
      (hg_cont.intervalIntegrable 0 T)]
  have hneg : (∫ ξ in (-T)..(0 : ℝ), g ξ) = ∫ ξ in (0 : ℝ)..T, g (-ξ) := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := T)).symm
  rw [hneg, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun ξ ↦ g (-ξ)).intervalIntegrable 0 T)
    (hg_cont.intervalIntegrable 0 T)]
  have hcongr : Set.EqOn (fun ξ : ℝ ↦ g (-ξ) + g ξ)
      (fun ξ : ℝ ↦ ((2 * ((1 - ξ / T) * Real.cos (2 * Real.pi * x * ξ)) : ℝ) : ℂ))
      (Set.uIcc 0 T) := by
    intro ξ hξ
    rw [Set.uIcc_of_le hT.le] at hξ
    have hbw : euclideanBartlettWeight T ξ = 1 - ξ / T := by
      rw [euclideanBartlettWeight_of_abs_le hT (by rw [abs_of_nonneg hξ.1]; exact hξ.2),
        abs_of_nonneg hξ.1]
    simp only [g, euclideanBartlettWeight_neg, hbw, ← mul_add]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * x) +
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * x) =
        2 * Complex.cos ((2 * Real.pi * x * ξ : ℝ) : ℂ) := by
      rw [Complex.two_cos]
      have e1 : 2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * x =
          -((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have e2 : 2 * Real.pi * Complex.I * (ξ : ℂ) * x =
          ((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [e1, e2, add_comm]
    rw [hexp, ← Complex.ofReal_cos]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, intervalIntegral_one_sub_div_mul_cos hT x]

/-- For `0 < T`, the Fourier integral of the univariate Bartlett weight against `exp(-2πi ξ x)`
also equals `euclideanFejerKernel T x`. -/
theorem integral_euclideanBartlettWeight_mul_cexp_neg {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∫ ξ : ℝ, (euclideanBartlettWeight T ξ : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ξ * x) = euclideanFejerKernel T x := by
  simpa [mul_neg, neg_mul] using integral_euclideanBartlettWeight_mul_cexp hT (-x)

/-- For `0 < T`, the inverse Fourier transform `𝓕⁻` of the univariate Bartlett weight is the
Euclidean Fejér kernel. -/
theorem fourierInv_euclideanBartlettWeight {T : ℝ} (hT : 0 < T) (x : ℝ) :
    FourierTransformInv.fourierInv (fun ξ : ℝ ↦ (euclideanBartlettWeight T ξ : ℂ)) x =
      euclideanFejerKernel T x := by
  rw [Real.fourierInv_eq', ← integral_euclideanBartlettWeight_mul_cexp hT x]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [mul_comm]
  congr 2
  ring

/-- Multidimensional Fourier integral of the tensor-product Bartlett weight on `d → ℝ` against
`exp(2πi ∑ᵢ ξᵢ xᵢ)` when every coordinate cutoff is positive. -/
theorem integral_mEuclideanBartlettWeight_mul_cexp {d : Type*} [Fintype d] {T : d → ℝ}
    (hT : ∀ i, 0 < T i) (x : d → ℝ) :
    ∫ ξ : d → ℝ, (mEuclideanBartlettWeight T ξ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, ξ i * x i) =
      mEuclideanFejerKernel T x := by
  have hprod : (fun ξ : d → ℝ ↦ (mEuclideanBartlettWeight T ξ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, ξ i * x i)) =
      fun ξ : d → ℝ ↦ ∏ i : d, (euclideanBartlettWeight (T i) (ξ i) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ξ i * x i) := by
    ext ξ
    rw [mEuclideanBartlettWeight_def, Complex.ofReal_prod, Complex.ofReal_sum, Finset.mul_sum,
      Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2
    push_cast
    ring
  rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun i t ↦ (euclideanBartlettWeight (T i) t : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * t * x i))]
  simp_rw [integral_euclideanBartlettWeight_mul_cexp (hT _) (x _)]
  simp [mEuclideanFejerKernel_def]

/-- Multidimensional Fourier integral of the tensor-product Bartlett weight on `d → ℝ` against
`exp(-2πi ∑ᵢ ξᵢ xᵢ)` when every coordinate cutoff is positive. -/
theorem integral_mEuclideanBartlettWeight_mul_cexp_neg {d : Type*} [Fintype d] {T : d → ℝ}
    (hT : ∀ i, 0 < T i) (x : d → ℝ) :
    ∫ ξ : d → ℝ, (mEuclideanBartlettWeight T ξ : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, ξ i * x i) =
      mEuclideanFejerKernel T x := by
  simpa [mul_neg, neg_mul, Finset.sum_neg_distrib] using
    integral_mEuclideanBartlettWeight_mul_cexp hT (-x)

/-! ### 3. Unit mass, Bochner inversion, probability measure, and tail concentration -/

/-- The univariate Euclidean Fejér kernel is Lebesgue integrable on `ℝ` for every `T : ℝ`. -/
theorem integrable_euclideanFejerKernel (T : ℝ) :
    MeasureTheory.Integrable (euclideanFejerKernel T) := by
  by_cases hT : 0 < T
  · let F : ℝ → ℂ := fun ξ ↦ (euclideanBartlettWeight T ξ : ℂ)
    have hint_inv : Integrable (FourierTransformInv.fourierInv F) :=
      TauCeti.integrable_fourierInv_of_posSemidef F
        (isPositiveDefiniteSub_euclideanBartlettWeight T).posSemidef
        (integrable_euclideanBartlettWeight T).ofReal
        (Complex.continuous_ofReal.comp (continuous_euclideanBartlettWeight T))
    have heq : (fun x : ℝ ↦ (FourierTransformInv.fourierInv F x).re) = euclideanFejerKernel T :=
      funext fun x ↦ by rw [fourierInv_euclideanBartlettWeight hT x, Complex.ofReal_re]
    exact heq ▸ hint_inv.re
  · rw [funext (euclideanFejerKernel_of_nonpos (not_lt.mp hT))]
    exact integrable_zero ℝ ℝ volume

/-- Bochner Fourier inversion for the univariate Euclidean Fejér kernel (`0 < T`): integrating
`euclideanFejerKernel T x` against `exp(-2πi v x)` recovers `euclideanBartlettWeight T v`. -/
theorem integral_euclideanFejerKernel_mul_cexp {T : ℝ} (hT : 0 < T) (v : ℝ) :
    ∫ x : ℝ, (euclideanFejerKernel T x : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * v * x) = euclideanBartlettWeight T v := by
  let F : ℝ → ℂ := fun ξ ↦ (euclideanBartlettWeight T ξ : ℂ)
  have hboch := TauCeti.integral_fourierAtom_withDensity_re_fourierInv F
    (isPositiveDefiniteSub_euclideanBartlettWeight T).posSemidef
    (integrable_euclideanBartlettWeight T).ofReal
    (Complex.continuous_ofReal.comp (continuous_euclideanBartlettWeight T)) v
  have hdens : (fun x : ℝ ↦ ENNReal.ofReal (FourierTransformInv.fourierInv F x).re) =
      fun x : ℝ ↦ ENNReal.ofReal (euclideanFejerKernel T x) :=
    funext fun x ↦ by rw [fourierInv_euclideanBartlettWeight hT x, Complex.ofReal_re]
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (euclideanFejerKernel T x) := by fun_prop
  rw [hdens, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hboch
  dsimp only [F] at hboch
  rw [← hboch]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (euclideanFejerKernel_nonneg T x), Complex.real_smul,
    TauCeti.fourierAtom_apply]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  ring

/-- Positive-sign Bochner Fourier inversion for the univariate Euclidean Fejér kernel (`0 < T`):
integrating `euclideanFejerKernel T x` against `exp(2πi v x)` recovers
`euclideanBartlettWeight T v`. -/
theorem integral_euclideanFejerKernel_mul_cexp_pos {T : ℝ} (hT : 0 < T) (v : ℝ) :
    ∫ x : ℝ, (euclideanFejerKernel T x : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * v * x) = euclideanBartlettWeight T v := by
  simpa [mul_neg, neg_mul] using integral_euclideanFejerKernel_mul_cexp hT (-v)

/-- For `0 < T`, the univariate Euclidean Fejér kernel has unit total mass `∫ x, K_T(x) = 1`. -/
theorem integral_euclideanFejerKernel {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ, euclideanFejerKernel T x = 1 := by
  have h0 := integral_euclideanFejerKernel_mul_cexp hT 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    euclideanBartlettWeight_zero_right hT, Complex.ofReal_one] at h0
  rw [integral_complex_ofReal] at h0
  exact Complex.ofReal_inj.mp h0

section MultidimensionalBochner

variable {d : Type*} [Fintype d]

/-- The multidimensional Euclidean Fejér kernel is Lebesgue integrable on `d → ℝ`. -/
theorem integrable_mEuclideanFejerKernel (T : d → ℝ) :
    MeasureTheory.Integrable (mEuclideanFejerKernel T) :=
  MeasureTheory.Integrable.fintype_prod fun i ↦ integrable_euclideanFejerKernel (T i)

/-- When all coordinate bandwidths are positive, the multidimensional Euclidean Fejér kernel
integrates to `1` on `d → ℝ`. -/
theorem integral_mEuclideanFejerKernel {T : d → ℝ} (hT : ∀ i, 0 < T i) :
    ∫ x : d → ℝ, mEuclideanFejerKernel T x = 1 := by
  simp_rw [mEuclideanFejerKernel_def]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun i t ↦ euclideanFejerKernel (T i) t)]
  simp [integral_euclideanFejerKernel (hT _)]

/-- Multidimensional Bochner Fourier inversion for the Euclidean Fejér kernel (`∀ i, 0 < T i`):
integrating `mEuclideanFejerKernel T x` against `exp(-2πi ∑ᵢ vᵢ xᵢ)` recovers
`mEuclideanBartlettWeight T v`. -/
theorem integral_mEuclideanFejerKernel_mul_cexp {T : d → ℝ} (hT : ∀ i, 0 < T i) (v : d → ℝ) :
    ∫ x : d → ℝ, (mEuclideanFejerKernel T x : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, v i * x i) =
      mEuclideanBartlettWeight T v := by
  have hprod : (fun x : d → ℝ ↦ (mEuclideanFejerKernel T x : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, v i * x i)) =
      fun x : d → ℝ ↦ ∏ i : d, (euclideanFejerKernel (T i) (x i) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * v i * x i) := by
    ext x
    rw [mEuclideanFejerKernel_def, Complex.ofReal_prod, Complex.ofReal_sum, Finset.mul_sum,
      Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2
    push_cast
    ring
  rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun i t ↦ (euclideanFejerKernel (T i) t : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * v i * t))]
  simp_rw [integral_euclideanFejerKernel_mul_cexp (hT _) (v _)]
  simp [mEuclideanBartlettWeight_def]

/-- Positive-sign multidimensional Bochner Fourier inversion for the Euclidean Fejér kernel
(`∀ i, 0 < T i`): integrating `mEuclideanFejerKernel T x` against `exp(2πi ∑ᵢ vᵢ xᵢ)` recovers
`mEuclideanBartlettWeight T v`. -/
theorem integral_mEuclideanFejerKernel_mul_cexp_pos {T : d → ℝ} (hT : ∀ i, 0 < T i) (v : d → ℝ) :
    ∫ x : d → ℝ, (mEuclideanFejerKernel T x : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, v i * x i) =
      mEuclideanBartlettWeight T v := by
  simpa [mul_neg, neg_mul, Finset.sum_neg_distrib] using
    integral_mEuclideanFejerKernel_mul_cexp hT (-v)

/-- The finite Borel measure on `d → ℝ` with Lebesgue density `mEuclideanFejerKernel T`. -/
noncomputable def mEuclideanFejerMeasure (T : d → ℝ) : MeasureTheory.Measure (d → ℝ) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (mEuclideanFejerKernel T x)

/-- Unfolding equation for `PaperLib.Real.mEuclideanFejerMeasure`. -/
theorem mEuclideanFejerMeasure_def (T : d → ℝ) :
    mEuclideanFejerMeasure T =
      volume.withDensity fun x ↦ ENNReal.ofReal (mEuclideanFejerKernel T x) := by rfl

/-- Evaluation of `mEuclideanFejerMeasure T` on a measurable set `s`. -/
theorem mEuclideanFejerMeasure_apply {T : d → ℝ} {s : Set (d → ℝ)} (hs : MeasurableSet s) :
    mEuclideanFejerMeasure T s = ∫⁻ x in s, ENNReal.ofReal (mEuclideanFejerKernel T x) :=
  withDensity_apply _ hs

/-- Bochner integration against `mEuclideanFejerMeasure T` reduces to Lebesgue integration against
the kernel weight `mEuclideanFejerKernel T`. -/
theorem integral_mEuclideanFejerMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : d → ℝ) (f : (d → ℝ) → E) :
    ∫ x, f x ∂mEuclideanFejerMeasure T = ∫ x, mEuclideanFejerKernel T x • f x := by
  have hmeas : Measurable fun x : d → ℝ ↦ ENNReal.ofReal (mEuclideanFejerKernel T x) := by
    fun_prop
  rw [mEuclideanFejerMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mEuclideanFejerKernel_nonneg T x)]

/-- `mEuclideanFejerMeasure T` is always a finite measure on `d → ℝ`. -/
instance isFiniteMeasure_mEuclideanFejerMeasure (T : d → ℝ) :
    MeasureTheory.IsFiniteMeasure (mEuclideanFejerMeasure T) :=
  isFiniteMeasure_withDensity_ofReal (integrable_mEuclideanFejerKernel T).2

/-- At zero bandwidth tuple `0 : d → ℝ` on a nonempty index type `d`, `mEuclideanFejerMeasure 0`
is the zero measure. -/
@[simp, grind =]
theorem mEuclideanFejerMeasure_zero [Nonempty d] :
    mEuclideanFejerMeasure (0 : d → ℝ) = 0 := by
  simp [mEuclideanFejerMeasure_def]

/-- When all coordinate bandwidths are strictly positive, `mEuclideanFejerMeasure T` is a
probability measure on `d → ℝ`. -/
theorem isProbabilityMeasure_mEuclideanFejerMeasure {T : d → ℝ} (hT : ∀ i, 0 < T i) :
    MeasureTheory.IsProbabilityMeasure (mEuclideanFejerMeasure T) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [mEuclideanFejerMeasure_apply MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_mEuclideanFejerKernel T)
      (ae_of_all _ (mEuclideanFejerKernel_nonneg T)),
    integral_mEuclideanFejerKernel hT, ENNReal.ofReal_one]

/-- Negative witness on any nonempty index type `d` (where `d → ℝ` is `[Nontrivial]`): at zero
bandwidth `T = 0`, `mEuclideanFejerMeasure 0` is the zero measure and hence not a probability
measure. -/
theorem not_isProbabilityMeasure_mEuclideanFejerMeasure_zero [Nonempty d] :
    ¬ MeasureTheory.IsProbabilityMeasure (mEuclideanFejerMeasure (0 : d → ℝ)) := by
  intro hprob
  have huniv := hprob.measure_univ
  simp at huniv

/-- When all coordinate bandwidths are positive, the Fourier--Stieltjes transform of
`mEuclideanFejerMeasure T` equals `mEuclideanBartlettWeight T`. -/
theorem integral_cexp_mEuclideanFejerMeasure {T : d → ℝ} (hT : ∀ i, 0 < T i) (v : d → ℝ) :
    ∫ x : d → ℝ, Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, v i * x i)
      ∂mEuclideanFejerMeasure T = mEuclideanBartlettWeight T v := by
  simp_rw [integral_mEuclideanFejerMeasure, Complex.real_smul]
  exact integral_mEuclideanFejerKernel_mul_cexp hT v

/-- Uniqueness of the Bochner representing measure: when `∀ i, 0 < T i`, `mEuclideanFejerMeasure T`
is the unique finite Borel measure `μ` on `d → ℝ` whose Fourier--Stieltjes transform equals
`mEuclideanBartlettWeight T`. -/
theorem eq_mEuclideanFejerMeasure_of_forall_integral_cexp {T : d → ℝ} (hT : ∀ i, 0 < T i)
    (μ : MeasureTheory.Measure (d → ℝ)) [MeasureTheory.IsFiniteMeasure μ]
    (hμ : ∀ v : d → ℝ,
      ∫ x : d → ℝ, Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, v i * x i) ∂μ =
        mEuclideanBartlettWeight T v) :
    μ = mEuclideanFejerMeasure T := by
  let e : (d → ℝ) ≃ᵐ EuclideanSpace ℝ d :=
    (EuclideanSpace.equiv d ℝ).symm.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map e μ = Measure.map e (mEuclideanFejerMeasure T) := by
    refine TauCeti.Measure.ext_of_forall_integral_fourierAtom_eq fun v ↦ ?_
    have heq : ∀ x : d → ℝ, TauCeti.fourierAtom v (e x) =
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (e.symm v) i * x i) := fun x ↦ by
      rw [TauCeti.fourierAtom_apply, PiLp.inner_apply]
      rfl
    rw [integral_map_equiv, integral_map_equiv]
    simp_rw [heq]
    exact (hμ (e.symm v)).trans (integral_cexp_mEuclideanFejerMeasure hT (e.symm v)).symm
  calc μ = Measure.map (e.symm ∘ e) μ := by simp
    _ = Measure.map e.symm (Measure.map e μ) :=
        (Measure.map_map e.symm.measurable e.measurable).symm
    _ = Measure.map e.symm (Measure.map e (mEuclideanFejerMeasure T)) := by rw [hmap]
    _ = Measure.map (e.symm ∘ e) (mEuclideanFejerMeasure T) :=
        Measure.map_map e.symm.measurable e.measurable
    _ = mEuclideanFejerMeasure T := by simp

end MultidimensionalBochner

/-! ### 4. Tail concentration bounds outside `[-δ, δ]` and `[-δ, δ]^d` -/

/-- Improper integral `∫_{δ}^{∞} x⁻² dx = δ⁻¹` for `0 < δ`. -/
private lemma setIntegral_Ioi_inv_sq {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Set.Ioi δ) ∧
      ∫ x in Set.Ioi δ, (x ^ 2)⁻¹ = δ⁻¹ := by
  have hderiv : ∀ x ∈ Set.Ici δ, HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((x ^ 2)⁻¹) x := fun x hx ↦ by
    convert (hasDerivAt_inv (lt_of_lt_of_le hδ hx).ne').neg using 1
    ring
  have hnonneg : ∀ x ∈ Set.Ioi δ, (0 : ℝ) ≤ (x ^ 2)⁻¹ :=
    fun x _ ↦ inv_nonneg.mpr (sq_nonneg x)
  have htendsto : Tendsto (fun t : ℝ ↦ -t⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htendsto, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto]
  ring

/-- Explicit `L¹` tail concentration bound for the univariate Euclidean Fejér kernel outside
`[-δ, δ]` (`0 < T`, `0 < δ`). -/
theorem setIntegral_compl_Icc_euclideanFejerKernel_le {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    ∫ x in (Set.Icc (-δ) δ)ᶜ, euclideanFejerKernel T x ≤ 2 / (Real.pi ^ 2 * δ * T) := by
  have hcompl : (Set.Icc (-δ) δ)ᶜ = Set.Iio (-δ) ∪ Set.Ioi δ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hdisj : Disjoint (Set.Iio (-δ)) (Set.Ioi δ) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp hx2]
  have hint_right : IntegrableOn (euclideanFejerKernel T) (Set.Ioi δ) :=
    (integrable_euclideanFejerKernel T).integrableOn
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi
    (integrable_euclideanFejerKernel T).integrableOn hint_right]
  have hsymm : (∫ x in Set.Iio (-δ), euclideanFejerKernel T x) =
      ∫ x in Set.Ioi δ, euclideanFejerKernel T x := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    simp only [euclideanFejerKernel_neg]
  rw [hsymm]
  obtain ⟨hinv_int, hinv_val⟩ := setIntegral_Ioi_inv_sq hδ
  have hpt : ∀ x ∈ Set.Ioi δ,
      euclideanFejerKernel T x ≤ (Real.pi ^ 2 * T)⁻¹ * (x ^ 2)⁻¹ := fun x hx ↦ by
    have hx0 : x ≠ 0 := (lt_trans hδ hx).ne'
    rw [euclideanFejerKernel_of_ne_zero hT hx0]
    have hsin : Real.sin (Real.pi * T * x) ^ 2 ≤ 1 := sin_sq_le_one _
    calc Real.sin (Real.pi * T * x) ^ 2 / (Real.pi ^ 2 * T * x ^ 2)
        ≤ 1 / (Real.pi ^ 2 * T * x ^ 2) := by gcongr
      _ = (Real.pi ^ 2 * T)⁻¹ * (x ^ 2)⁻¹ := by field_simp
  have htail : (∫ x in Set.Ioi δ, euclideanFejerKernel T x) ≤ 1 / (Real.pi ^ 2 * δ * T) := by
    calc (∫ x in Set.Ioi δ, euclideanFejerKernel T x)
        ≤ ∫ x in Set.Ioi δ, (Real.pi ^ 2 * T)⁻¹ * (x ^ 2)⁻¹ :=
          setIntegral_mono_on hint_right (hinv_int.const_mul _) measurableSet_Ioi hpt
      _ = (Real.pi ^ 2 * T)⁻¹ * ∫ x in Set.Ioi δ, (x ^ 2)⁻¹ := integral_const_mul _ _
      _ = (Real.pi ^ 2 * T)⁻¹ * δ⁻¹ := by rw [hinv_val]
      _ = 1 / (Real.pi ^ 2 * δ * T) := by field_simp
  exact (add_le_add htail htail).trans_eq (by ring)

/-- Explicit multidimensional `L¹` tail concentration bound for `mEuclideanFejerKernel T` outside
the cube `[-δ, δ]^d` (`∀ i, 0 < T i`, `0 < δ`). -/
theorem setIntegral_compl_pi_Icc_mEuclideanFejerKernel_le {d : Type*} [Fintype d]
    {T : d → ℝ} (hT : ∀ i, 0 < T i) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in (Set.pi Set.univ fun _ : d ↦ Set.Icc (-δ) δ)ᶜ, mEuclideanFejerKernel T x ≤
      ∑ i : d, 2 / (Real.pi ^ 2 * δ * T i) := by
  classical
  let S : Set (d → ℝ) := (Set.pi Set.univ fun _ : d ↦ Set.Icc (-δ) δ)ᶜ
  let A : d → Set (d → ℝ) := fun i ↦ {x : d → ℝ | x i ∈ (Set.Icc (-δ) δ)ᶜ}
  have hS_meas : MeasurableSet S := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).compl
  have hA_meas : ∀ i : d, MeasurableSet (A i) :=
    fun i ↦ measurableSet_Icc.compl.preimage (measurable_pi_apply i)
  have hpt : ∀ x : d → ℝ,
      S.indicator (mEuclideanFejerKernel T) x ≤
        ∑ i : d, (A i).indicator (mEuclideanFejerKernel T) x := fun x ↦ by
    by_cases hx : x ∈ S
    · have hex : ∃ i : d, x ∈ A i := by
        by_contra! hall
        exact hx fun i _ ↦ Set.not_notMem.mp (hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [Set.indicator_of_mem hx, ← Set.indicator_of_mem hi₀ (mEuclideanFejerKernel T)]
      exact Finset.single_le_sum
        (fun i _ ↦ Set.indicator_nonneg (fun y _ ↦ mEuclideanFejerKernel_nonneg T y) x)
        (Finset.mem_univ i₀)
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun i _ ↦
        Set.indicator_nonneg (fun y _ ↦ mEuclideanFejerKernel_nonneg T y) x
  have hint_S : Integrable (S.indicator (mEuclideanFejerKernel T)) :=
    (integrable_mEuclideanFejerKernel T).indicator hS_meas
  have hint_A : ∀ i : d, Integrable ((A i).indicator (mEuclideanFejerKernel T)) :=
    fun i ↦ (integrable_mEuclideanFejerKernel T).indicator (hA_meas i)
  have hcoord : ∀ i : d,
      (∫ x, (A i).indicator (mEuclideanFejerKernel T) x) =
        ∫ t in (Set.Icc (-δ) δ)ᶜ, euclideanFejerKernel (T i) t := fun i ↦ by
    let g : d → ℝ → ℝ := fun j t ↦
      if j = i then (Set.Icc (-δ) δ)ᶜ.indicator (euclideanFejerKernel (T j)) t
      else euclideanFejerKernel (T j) t
    have hfeq : (A i).indicator (mEuclideanFejerKernel T) =
        fun x : d → ℝ ↦ ∏ j : d, g j (x j) := by
      ext x
      by_cases hxi : x ∈ A i
      · rw [Set.indicator_of_mem hxi, mEuclideanFejerKernel_def]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rcases eq_or_ne j i with rfl | hji
        · simp only [g, ↓reduceIte]
          exact (Set.indicator_of_mem (s := (Set.Icc (-δ) δ)ᶜ) hxi _).symm
        · simp [g, hji]
      · rw [Set.indicator_of_notMem hxi]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [g, ↓reduceIte]
        exact Set.indicator_of_notMem (s := (Set.Icc (-δ) δ)ᶜ) hxi _
    rw [hfeq, MeasureTheory.integral_fintype_prod_volume_eq_prod g, Finset.prod_eq_single i]
    · simp [g, integral_indicator measurableSet_Icc.compl]
    · intro j _ hji
      simp [g, hji, integral_euclideanFejerKernel (hT j)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc ∫ x in S, mEuclideanFejerKernel T x
      = ∫ x, S.indicator (mEuclideanFejerKernel T) x := (integral_indicator hS_meas).symm
    _ ≤ ∫ x, ∑ i : d, (A i).indicator (mEuclideanFejerKernel T) x :=
        integral_mono hint_S (integrable_finsetSum Finset.univ fun i _ ↦ hint_A i) hpt
    _ = ∑ i : d, ∫ x, (A i).indicator (mEuclideanFejerKernel T) x :=
        integral_finsetSum Finset.univ fun i _ ↦ hint_A i
    _ = ∑ i : d, ∫ t in (Set.Icc (-δ) δ)ᶜ, euclideanFejerKernel (T i) t :=
        Finset.sum_congr rfl fun i _ ↦ hcoord i
    _ ≤ ∑ i : d, 2 / (Real.pi ^ 2 * δ * T i) :=
        Finset.sum_le_sum fun i _ ↦ setIntegral_compl_Icc_euclideanFejerKernel_le (hT i) hδ

end PaperLib.Real
