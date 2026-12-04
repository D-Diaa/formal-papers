module

public import PaperLib.Analysis.Calculus.PeriodicContDiff.SecondOrder
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import PaperLib.Analysis.Calculus.PeriodicContDiff.Compactness
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.Fredholm.Zero

/-!
# Periodic Differential Operators, Rescaled Fourier Uniqueness, and Fredholm Theory

Develops rescaled real Fourier uniqueness on `PeriodicC0Space T ℝ`, explicit integrating-factor
invertibility for constant-coefficient first-order periodic differential operators `D_{a,b}^{(1)}`
and second-order mean-augmented operators `L_{a,b}` on general real Banach spaces, Fredholm index
zero for lower-order compact perturbations on `PeriodicC2Space T E` (when `E` is proper), the
finite-dimensional bordering lemma for Fredholm operators between Hausdorff topological vector
spaces, and non-vacuity / sharpness examples.

## Main declarations

* `PaperLib.PeriodicContDiff.PeriodicC0Space.fourierCosL`,
  `PaperLib.PeriodicContDiff.PeriodicC0Space.fourierSinL`,
  `PaperLib.PeriodicContDiff.PeriodicC0Space.eq_zero_of_forall_fourierCoeff_eq_zero`,
  `PaperLib.PeriodicContDiff.PeriodicC0Space.fourierCosL_cosMode`: rescaled real Fourier
  functionals, uniqueness, and cosine mode orthogonality on `C_T^0(ℝ, ℝ)`.
* `PaperLib.PeriodicContDiff.PeriodicC1Space.firstOrderDiffL`,
  `PaperLib.PeriodicContDiff.PeriodicC1Space.firstOrderInvL`,
  `PaperLib.PeriodicContDiff.PeriodicC1Space.firstOrderDiffCLE`,
  `PaperLib.PeriodicContDiff.PeriodicC1Space.isInvertible_firstOrderDiffL`: constant-coefficient
  first-order periodic operator `a v' + b v` and its explicit integrating-factor inverse.
* `PaperLib.PeriodicContDiff.PeriodicC2Space.secondOrderMeanDiffL`,
  `PaperLib.PeriodicContDiff.PeriodicC2Space.secondOrderMeanInvL`,
  `PaperLib.PeriodicContDiff.PeriodicC2Space.secondOrderMeanDiffCLE`,
  `PaperLib.PeriodicContDiff.PeriodicC2Space.isInvertible_secondOrderMeanDiffL`,
  `PaperLib.PeriodicContDiff.PeriodicC2Space.isFredholm_secondOrderMeanDiffL`,
  `PaperLib.PeriodicContDiff.PeriodicC2Space.index_secondOrderMeanDiffL`: invertibility and
  Fredholm index zero for the second-order mean-augmented operator
  `a w'' + b w' + const (μ_T w)`.
* `PaperLib.PeriodicContDiff.PeriodicC2Space.isFredholm_secondOrder_add_compact`,
  `PaperLib.PeriodicContDiff.PeriodicC2Space.index_secondOrder_add_compact_eq_zero`: Fredholm
  index zero for lower-order compact perturbations of second-order periodic operators when `E` is
  proper.
* `PaperLib.ContinuousLinearMap.borderL`, `PaperLib.ContinuousLinearMap.IsFredholm.border`,
  `PaperLib.ContinuousLinearMap.index_border`,
  `PaperLib.ContinuousLinearMap.IsFredholm.isInvertible_border_of_injective`: finite-dimensional
  bordering lemma for Fredholm operators and invertibility from injectivity at index zero.
* `PaperLib.PeriodicContDiff.PeriodicC1Space.not_mem_range_derivC0L_const_one`,
  `PaperLib.PeriodicContDiff.PeriodicC2Space.linearIndependent_cosModeC2L`,
  `PaperLib.PeriodicContDiff.PeriodicC2Space.not_finiteDimensional_ker_secondOrderMeanDiffL_zero`,
  `PaperLib.PeriodicContDiff.PeriodicC2Space.not_isFredholm_secondOrderMeanDiffL_zero`:
  obstruction and sharpness results.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace PaperLib.PeriodicContDiff

/-! ### 1. Rescaled Real Fourier Functionals and Uniqueness on `C_T^0(ℝ, ℝ)` -/

namespace PeriodicC0Space

section RescaledFourier

variable {T : ℝ}

private def trigFourierCLM (hT : 0 < T) (w : ℝ → ℝ) (hwc : Continuous w)
    (hw1 : ∀ t : ℝ, |w t| ≤ 1) : PeriodicC0Space T ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (2 / T) * ∫ t in (0 : ℝ)..T, u t * w t
      map_add' := fun u v ↦ by
        have hu : IntervalIntegrable (fun t ↦ u t * w t) volume 0 T :=
          (u.continuous.mul hwc).intervalIntegrable 0 T
        have hv : IntervalIntegrable (fun t ↦ v t * w t) volume 0 T :=
          (v.continuous.mul hwc).intervalIntegrable 0 T
        have hadd : (fun t ↦ (u + v) t * w t) = fun t ↦ u t * w t + v t * w t := by
          funext t
          rw [add_apply, add_mul]
        rw [hadd, intervalIntegral.integral_add hu hv, mul_add]
      map_smul' := fun c u ↦ by
        have hsmul : (fun t ↦ (c • u) t * w t) = fun t ↦ c * (u t * w t) := by
          funext t
          rw [smul_apply, smul_eq_mul, mul_assoc]
        rw [hsmul, intervalIntegral.integral_const_mul, RingHom.id_apply]
        ring }
    2 fun u ↦ by
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
        (f := fun t ↦ u t * w t) (C := ‖u‖) fun t _ ↦ by
          calc ‖u t * w t‖ = ‖u t‖ * ‖w t‖ := norm_mul _ _
            _ ≤ ‖u‖ * 1 := mul_le_mul (u.norm_apply_le t)
                (by simpa only [Real.norm_eq_abs] using hw1 t) (norm_nonneg _) (norm_nonneg _)
            _ = ‖u‖ := mul_one _
      rw [sub_zero, abs_of_pos hT, Real.norm_eq_abs] at hint
      change ‖(2 / T) * ∫ t in (0 : ℝ)..T, u t * w t‖ ≤ 2 * ‖u‖
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos two_pos hT)]
      calc (2 / T) * |∫ t in (0 : ℝ)..T, u t * w t|
          ≤ (2 / T) * (‖u‖ * T) := mul_le_mul_of_nonneg_left hint (div_pos two_pos hT).le
        _ = 2 * ‖u‖ := by field_simp [hT.ne']

private theorem norm_trigFourierCLM_le (hT : 0 < T) (w : ℝ → ℝ) (hwc : Continuous w)
    (hw1 : ∀ t : ℝ, |w t| ≤ 1) : ‖trigFourierCLM hT w hwc hw1‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two _

/-- Rescaled real cosine Fourier functional `u ↦ (2 / T) * ∫ t in 0..T, u t * cos (n * ω * t)`
with `ω = 2π / T` on `PeriodicC0Space T ℝ`. -/
def fourierCosL (hT : 0 < T) (n : ℕ) : PeriodicC0Space T ℝ →L[ℝ] ℝ :=
  trigFourierCLM hT (fun t ↦ Real.cos ((n : ℝ) * (2 * Real.pi / T) * t)) (by fun_prop)
    fun _ ↦ Real.abs_cos_le_one _

/-- Rescaled real sine Fourier functional `u ↦ (2 / T) * ∫ t in 0..T, u t * sin (n * ω * t)`
with `ω = 2π / T` on `PeriodicC0Space T ℝ`. -/
def fourierSinL (hT : 0 < T) (n : ℕ) : PeriodicC0Space T ℝ →L[ℝ] ℝ :=
  trigFourierCLM hT (fun t ↦ Real.sin ((n : ℝ) * (2 * Real.pi / T) * t)) (by fun_prop)
    fun _ ↦ Real.abs_sin_le_one _

/-- Defining integral formula for `fourierCosL`. -/
theorem fourierCosL_def (hT : 0 < T) (n : ℕ) (u : PeriodicC0Space T ℝ) :
    fourierCosL hT n u =
      (2 / T) * ∫ t in (0 : ℝ)..T, u t * Real.cos ((n : ℝ) * (2 * Real.pi / T) * t) := by rfl

/-- Defining integral formula for `fourierSinL`. -/
theorem fourierSinL_def (hT : 0 < T) (n : ℕ) (u : PeriodicC0Space T ℝ) :
    fourierSinL hT n u =
      (2 / T) * ∫ t in (0 : ℝ)..T, u t * Real.sin ((n : ℝ) * (2 * Real.pi / T) * t) := by rfl

/-- Operator norm bound `‖fourierCosL hT n‖ ≤ 2`. -/
theorem norm_fourierCosL_le (hT : 0 < T) (n : ℕ) :
    ‖fourierCosL (T := T) hT n‖ ≤ 2 :=
  norm_trigFourierCLM_le hT _ _ _

/-- Operator norm bound `‖fourierSinL hT n‖ ≤ 2`. -/
theorem norm_fourierSinL_le (hT : 0 < T) (n : ℕ) :
    ‖fourierSinL (T := T) hT n‖ ≤ 2 :=
  norm_trigFourierCLM_le hT _ _ _

private theorem fourier_neg_nat_mul_ofReal {T : ℝ} (hT : 0 < T) (n : ℕ) (x u : ℝ) :
    @fourier T (-(n : ℤ)) (x : AddCircle T) • (u : ℂ) =
      (((u * Real.cos ((n : ℝ) * (2 * Real.pi / T) * x) : ℝ) : ℂ) -
        ((u * Real.sin ((n : ℝ) * (2 * Real.pi / T) * x) : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply, smul_eq_mul]
  have harg : 2 * Real.pi * Complex.I * ↑(-(n : ℤ)) * ↑x / ↑T =
      ↑(-((n : ℝ) * (2 * Real.pi / T) * x)) * Complex.I := by
    push_cast
    field_simp [hT.ne']
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem fourier_pos_nat_mul_ofReal {T : ℝ} (hT : 0 < T) (n : ℕ) (x u : ℝ) :
    @fourier T (n : ℤ) (x : AddCircle T) • (u : ℂ) =
      (((u * Real.cos ((n : ℝ) * (2 * Real.pi / T) * x) : ℝ) : ℂ) +
        ((u * Real.sin ((n : ℝ) * (2 * Real.pi / T) * x) : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply, smul_eq_mul]
  have harg : 2 * Real.pi * Complex.I * ↑(n : ℤ) * ↑x / ↑T =
      ↑((n : ℝ) * (2 * Real.pi / T) * x) * Complex.I := by
    push_cast
    field_simp [hT.ne']
  rw [harg, Complex.exp_mul_I]
  push_cast
  ring

/-- Uniqueness of rescaled real Fourier coefficients on `PeriodicC0Space T ℝ`: if the period mean
and all cosine/sine Fourier coefficients of `u` vanish, then `u = 0`. -/
theorem eq_zero_of_forall_fourierCoeff_eq_zero (hT : 0 < T) {u : PeriodicC0Space T ℝ}
    (h0 : periodMeanL hT u = 0)
    (hn : ∀ n : ℕ, 1 ≤ n → fourierCosL hT n u = 0 ∧ fourierSinL hT n u = 0) : u = 0 := by
  have : Fact (0 < T) := ⟨hT⟩
  let f : C(AddCircle T, ℂ) :=
    ⟨fun x ↦ (u.toAddCircleContinuousMap x : ℂ),
      Complex.continuous_ofReal.comp u.toAddCircleContinuousMap.continuous⟩
  have hf_coe : ∀ x : ℝ, f (x : AddCircle T) = (u x : ℂ) := fun x ↦ by
    change (u.toAddCircleContinuousMap (x : AddCircle T) : ℂ) = (u x : ℂ)
    rw [toAddCircleContinuousMap_coe]
  have hf_coeff : ∀ k : ℤ, fourierCoeff f k = 0 := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral f k 0, zero_add]
    simp_rw [hf_coe]
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Nat.cast_zero, neg_zero, fourier_zero, one_smul,
          intervalIntegral.integral_ofReal]
        have hmean : ∫ x in (0 : ℝ)..T, u x = 0 := by
          have hm := h0
          rw [periodMeanL_def, smul_eq_zero, inv_eq_zero, or_iff_right hT.ne'] at hm
          exact hm
        rw [hmean, Complex.ofReal_zero, smul_zero]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        obtain ⟨hc, hs⟩ := hn n hn1
        simp_rw [fourier_neg_nat_mul_ofReal hT n]
        have h1 : IntervalIntegrable
            (fun x ↦
              ((u x * Real.cos ((n : ℝ) * (2 * Real.pi / T) * x) : ℝ) : ℂ))
            volume 0 T :=
          (Complex.continuous_ofReal.comp
            (u.continuous.mul (by fun_prop))).intervalIntegrable 0 T
        have h2 : IntervalIntegrable
            (fun x ↦
              ((u x * Real.sin ((n : ℝ) * (2 * Real.pi / T) * x) : ℝ) : ℂ) *
                Complex.I)
            volume 0 T :=
          ((Complex.continuous_ofReal.comp
            (u.continuous.mul (by fun_prop))).mul continuous_const).intervalIntegrable 0 T
        rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
        have hic :
            ∫ x in (0 : ℝ)..T, u x * Real.cos ((n : ℝ) * (2 * Real.pi / T) * x) = 0 := by
          rw [fourierCosL_def, mul_eq_zero, div_eq_zero_iff] at hc
          exact hc.resolve_left (by simp [hT.ne'])
        have his :
            ∫ x in (0 : ℝ)..T, u x * Real.sin ((n : ℝ) * (2 * Real.pi / T) * x) = 0 := by
          rw [fourierSinL_def, mul_eq_zero, div_eq_zero_iff] at hs
          exact hs.resolve_left (by simp [hT.ne'])
        rw [hic, his, Complex.ofReal_zero, zero_mul, sub_zero, smul_zero]
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Nat.cast_zero, neg_zero, fourier_zero, one_smul,
          intervalIntegral.integral_ofReal]
        have hmean : ∫ x in (0 : ℝ)..T, u x = 0 := by
          have hm := h0
          rw [periodMeanL_def, smul_eq_zero, inv_eq_zero, or_iff_right hT.ne'] at hm
          exact hm
        rw [hmean, Complex.ofReal_zero, smul_zero]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        obtain ⟨hc, hs⟩ := hn n hn1
        simp_rw [neg_neg, fourier_pos_nat_mul_ofReal hT n]
        have h1 : IntervalIntegrable
            (fun x ↦
              ((u x * Real.cos ((n : ℝ) * (2 * Real.pi / T) * x) : ℝ) : ℂ))
            volume 0 T :=
          (Complex.continuous_ofReal.comp
            (u.continuous.mul (by fun_prop))).intervalIntegrable 0 T
        have h2 : IntervalIntegrable
            (fun x ↦
              ((u x * Real.sin ((n : ℝ) * (2 * Real.pi / T) * x) : ℝ) : ℂ) *
                Complex.I)
            volume 0 T :=
          ((Complex.continuous_ofReal.comp
            (u.continuous.mul (by fun_prop))).mul continuous_const).intervalIntegrable 0 T
        rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
        have hic :
            ∫ x in (0 : ℝ)..T, u x * Real.cos ((n : ℝ) * (2 * Real.pi / T) * x) = 0 := by
          rw [fourierCosL_def, mul_eq_zero, div_eq_zero_iff] at hc
          exact hc.resolve_left (by simp [hT.ne'])
        have his :
            ∫ x in (0 : ℝ)..T, u x * Real.sin ((n : ℝ) * (2 * Real.pi / T) * x) = 0 := by
          rw [fourierSinL_def, mul_eq_zero, div_eq_zero_iff] at hs
          exact hs.resolve_left (by simp [hT.ne'])
        rw [hic, his, Complex.ofReal_zero, zero_mul, add_zero, smul_zero]
  let F : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f
  have hparseval : HasSum (fun k : ℤ ↦ ‖fourierCoeff F k‖ ^ 2)
      (∫ x : AddCircle T, ‖F x‖ ^ 2 ∂AddCircle.haarAddCircle) :=
    hasSum_sq_fourierCoeff F
  have hzero : HasSum (fun k : ℤ ↦ ‖fourierCoeff F k‖ ^ 2) 0 := by
    have heq : (fun k : ℤ ↦ ‖fourierCoeff F k‖ ^ 2) = 0 := by
      funext k
      have hk : fourierCoeff F k = 0 := (fourierCoeff_toLp f k).trans (hf_coeff k)
      rw [Pi.zero_apply, hk, norm_zero, sq, mul_zero]
    rw [heq]
    exact hasSum_zero
  have hint0 : ∫ x : AddCircle T, ‖F x‖ ^ 2 ∂AddCircle.haarAddCircle = 0 :=
    hparseval.unique hzero
  have hae : (fun x : AddCircle T ↦ ‖F x‖ ^ 2) =ᵐ[AddCircle.haarAddCircle]
      fun x : AddCircle T ↦ ‖f x‖ ^ 2 := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) f]
      with x hx
    rw [hx]
  rw [integral_congr_ae hae] at hint0
  have hintf : Integrable (fun x : AddCircle T ↦ ‖f x‖ ^ 2) AddCircle.haarAddCircle :=
    (f.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have haef : (fun x : AddCircle T ↦ ‖f x‖ ^ 2) =ᵐ[AddCircle.haarAddCircle] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hintf).1 hint0
  have hfeq : (fun x : AddCircle T ↦ ‖f x‖ ^ 2) = 0 :=
    MeasureTheory.Measure.eq_of_ae_eq haef (f.continuous.norm.pow 2) continuous_zero
  ext t
  have hnorm0 : ‖f (t : AddCircle T)‖ ^ 2 = 0 := congrFun hfeq (t : AddCircle T)
  have hf0 : f (t : AddCircle T) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  rw [hf_coe] at hf0
  exact Complex.ofReal_eq_zero.mp hf0

private theorem integral_cos_int_mul_omega_eq_zero {T : ℝ} (hT : 0 < T) {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.cos ((k : ℝ) * (2 * Real.pi / T) * t) = 0 := by
  let c : ℝ := (k : ℝ) * (2 * Real.pi / T)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (Int.cast_ne_zero.mpr hk) ?_
    exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hT.ne'
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ c⁻¹ * Real.sin (c * s)) (Real.cos (c * t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hs := (Real.hasDerivAt_sin (c * t)).comp t hlin
    have hdiv : HasDerivAt (fun s : ℝ ↦ c⁻¹ * Real.sin (c * s))
        (c⁻¹ * (Real.cos (c * t) * c)) t :=
      hs.const_mul c⁻¹
    convert hdiv using 1
    field_simp [hc]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (c * t)) volume 0 T :=
    (Continuous.comp Real.continuous_cos
      (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have harg : c * T = (k : ℝ) * (2 * Real.pi) := by
    dsimp only [c]
    field_simp [hT.ne']
  have hsin : Real.sin (0 + (k : ℝ) * (2 * Real.pi)) = Real.sin 0 :=
    Real.sin_add_int_mul_two_pi 0 k
  rw [zero_add, Real.sin_zero] at hsin
  rw [harg, hsin, mul_zero, mul_zero, Real.sin_zero, mul_zero, sub_self]

/-- Orthogonality of the rescaled cosine modes under `fourierCosL`. -/
theorem fourierCosL_cosMode (hT : 0 < T) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    fourierCosL hT m (cosMode hT n) = if m = n then 1 else 0 := by
  rw [fourierCosL_def]
  simp_rw [cosMode_apply]
  have hrew : (fun t : ℝ ↦
      Real.cos ((n : ℝ) * (2 * Real.pi / T) * t) *
        Real.cos ((m : ℝ) * (2 * Real.pi / T) * t)) =
      fun t : ℝ ↦
        (1 / 2 : ℝ) * (Real.cos (((n : ℤ) - m : ℤ) * (2 * Real.pi / T) * t) +
          Real.cos (((n : ℤ) + m : ℤ) * (2 * Real.pi / T) * t)) := by
    funext t
    have hmul := Real.two_mul_cos_mul_cos
      ((n : ℝ) * (2 * Real.pi / T) * t) ((m : ℝ) * (2 * Real.pi / T) * t)
    push_cast
    have hsub : (n : ℝ) * (2 * Real.pi / T) * t - (m : ℝ) * (2 * Real.pi / T) * t =
        ((n : ℝ) - (m : ℝ)) * (2 * Real.pi / T) * t := by ring
    have hadd : (n : ℝ) * (2 * Real.pi / T) * t + (m : ℝ) * (2 * Real.pi / T) * t =
        ((n : ℝ) + (m : ℝ)) * (2 * Real.pi / T) * t := by ring
    rw [hsub, hadd] at hmul
    linarith
  rw [hrew]
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos (((n : ℤ) - m : ℤ) * (2 * Real.pi / T) * t)) volume 0 T :=
    (Continuous.comp Real.continuous_cos
      (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos (((n : ℤ) + m : ℤ) * (2 * Real.pi / T) * t)) volume 0 T :=
    (Continuous.comp Real.continuous_cos
      (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2]
  have hsum_ne : (n : ℤ) + m ≠ 0 := by omega
  rw [integral_cos_int_mul_omega_eq_zero hT hsum_ne, add_zero]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    field_simp [hT.ne']
  · have hdiff_ne : (n : ℤ) - m ≠ 0 := by omega
    rw [integral_cos_int_mul_omega_eq_zero hT hdiff_ne, mul_zero, mul_zero]
    simp only [hmn, ↓reduceIte]

end RescaledFourier

end PeriodicC0Space

/-! ### 2. First-Order Constant-Coefficient Periodic Differential Operator -/

namespace PeriodicC1Space

section FirstOrderOp

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant-coefficient first-order periodic differential operator `v ↦ a • v' + b • v` from
`PeriodicC1Space T E` to `PeriodicC0Space T E`. -/
def firstOrderDiffL (a b : ℝ) : PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E :=
  a • derivC0L + b • toC0L

@[simp]
theorem firstOrderDiffL_apply (a b : ℝ) (v : PeriodicC1Space T E) :
    firstOrderDiffL a b v = a • v.derivC0 + b • v.toC0 := by
  simp [firstOrderDiffL]

/-- Pointwise evaluation of `firstOrderDiffL a b v` at `t : ℝ`. -/
theorem firstOrderDiffL_apply_apply (a b : ℝ) (v : PeriodicC1Space T E) (t : ℝ) :
    firstOrderDiffL a b v t = a • v.derivC0 t + b • v t := by
  simp

private theorem eq_zero_of_firstOrderDiffL_eq_zero (hT : 0 < T) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) {v : PeriodicC1Space T E} (hv : firstOrderDiffL a b v = 0) : v = 0 := by
  let lam : ℝ := b / a
  have hlam : lam ≠ 0 := div_ne_zero hb ha
  let φ : ℝ → E := fun t ↦ Real.exp (lam * t) • v t
  have hφderiv : ∀ t : ℝ, HasDerivAt φ 0 t := fun t ↦ by
    have he := (Real.hasDerivAt_exp (lam * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul lam)
    have hsm : HasDerivAt φ
        (Real.exp (lam * t) • v.derivC0 t + (Real.exp (lam * t) * lam) • v t) t :=
      he.smul (v.hasDerivAt t)
    have hvpt : a • v.derivC0 t + b • v t = 0 := by
      simpa using DFunLike.congr_fun hv t
    have hvderiv : v.derivC0 t = (-lam) • v t := by
      have h1 : a • v.derivC0 t = (-b) • v t := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hvpt
      have h2 := congrArg (a⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ ha, one_smul, smul_smul] at h2
      simpa [lam, div_eq_inv_mul, neg_mul] using h2
    convert hsm using 1
    rw [hvderiv, smul_smul, ← add_smul]
    have hzero : Real.exp (lam * t) * -lam + Real.exp (lam * t) * lam = 0 := by ring
    rw [hzero, zero_smul]
  have hconst : φ T = φ 0 := is_const_of_deriv_eq_zero (fun t ↦ (hφderiv t).differentiableAt)
    (fun t ↦ (hφderiv t).deriv) T 0
  have hv0 : v 0 = 0 := by
    have hvT : v T = v 0 := by simpa using v.apply_add_period 0
    have hdiff : (Real.exp (lam * T) - 1) • v 0 = 0 := by
      dsimp only [φ] at hconst
      rw [mul_zero, Real.exp_zero, one_smul, hvT] at hconst
      rw [sub_smul, one_smul, hconst, sub_self]
    have hexp_ne : Real.exp (lam * T) - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rw [← Real.exp_zero]
      exact Real.exp_injective.ne (mul_ne_zero hlam hT.ne')
    exact (smul_eq_zero.mp hdiff).resolve_left hexp_ne
  ext t
  have hct : φ t = φ 0 := is_const_of_deriv_eq_zero (fun s ↦ (hφderiv s).differentiableAt)
    (fun s ↦ (hφderiv s).deriv) t 0
  dsimp only [φ] at hct
  rw [hv0, smul_zero] at hct
  exact (smul_eq_zero.mp hct).resolve_left (Real.exp_ne_zero _)

end FirstOrderOp

section FirstOrderInv

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def firstOrderInvRaw (a b T : ℝ) (f : PeriodicC0Space T E) (t : ℝ) : E :=
  (a * (Real.exp ((b / a) * T) - 1))⁻¹ •
    ∫ s in (0 : ℝ)..T, Real.exp ((b / a) * s) • f (t + s)

omit [CompleteSpace E] in
private theorem firstOrderInvRaw_add_period {a b T : ℝ} (f : PeriodicC0Space T E) (t : ℝ) :
    firstOrderInvRaw a b T f (t + T) = firstOrderInvRaw a b T f t := by
  dsimp only [firstOrderInvRaw]
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
  rw [add_right_comm, f.apply_add_period (t + s)]

omit [CompleteSpace E] in
private theorem firstOrderInvRaw_eq_exp_neg_mul_integral {a b T : ℝ} (f : PeriodicC0Space T E)
    (t : ℝ) :
    ∫ s in (0 : ℝ)..T, Real.exp ((b / a) * s) • f (t + s) =
      Real.exp (-((b / a) * t)) •
        ∫ r in t..(t + T), Real.exp ((b / a) * r) • f r := by
  have hch := intervalIntegral.integral_comp_add_right
    (fun r : ℝ ↦ Real.exp ((b / a) * r) • f r) t (a := (0 : ℝ)) (b := T)
  rw [zero_add, add_comm T t] at hch
  have hrew : (fun s : ℝ ↦ Real.exp ((b / a) * (s + t)) • f (s + t)) =
      fun s : ℝ ↦ Real.exp ((b / a) * t) • (Real.exp ((b / a) * s) • f (t + s)) := by
    funext s
    rw [mul_add, add_comm ((b / a) * s), Real.exp_add, smul_smul, add_comm s t]
  rw [← hch, hrew, intervalIntegral.integral_smul, smul_smul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_smul]

private theorem hasDerivAt_firstOrderInvRaw {a b T : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hT : 0 < T)
    (f : PeriodicC0Space T E) (t : ℝ) :
    HasDerivAt (firstOrderInvRaw a b T f)
      (-(b / a) • firstOrderInvRaw a b T f t + a⁻¹ • f t) t := by
  let lam : ℝ := b / a
  have hlam : lam ≠ 0 := div_ne_zero hb ha
  have hexp_ne : Real.exp (lam * T) - 1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    rw [← Real.exp_zero]
    exact Real.exp_injective.ne (mul_ne_zero hlam hT.ne')
  let g : ℝ → E := fun r ↦ Real.exp (lam * r) • f r
  have hgc : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    f.continuous
  let I : ℝ → E := fun u ↦ ∫ r in u..(u + T), g r
  have hI_eq : ∀ u : ℝ, I u = (∫ r in (0 : ℝ)..(u + T), g r) - ∫ r in (0 : ℝ)..u, g r :=
    fun u ↦ (intervalIntegral.integral_interval_sub_left
      (hgc.intervalIntegrable 0 (u + T)) (hgc.intervalIntegrable 0 u)).symm
  have hI_deriv : HasDerivAt I (g (t + T) - g t) t := by
    have h0 : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, g r) (g x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 x)
        (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
    have hadd : HasDerivAt (fun u : ℝ ↦ u + T) 1 t := by
      simpa using (hasDerivAt_id t).add_const T
    have h1 := (h0 (t + T)).scomp t hadd
    have h2 := h0 t
    convert h1.sub h2 using 1
    · funext u
      exact hI_eq u
    · rw [one_smul]
  have he_deriv : HasDerivAt (fun u : ℝ ↦ Real.exp (-(lam * u)))
      (-lam * Real.exp (-(lam * t))) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -(lam * u)) (-lam) t := by
      convert (hasDerivAt_id' t).const_mul (-lam) using 1
      · ext u
        ring
      · ring
    convert hlin.exp using 1
    ring
  have hprod := (he_deriv.smul hI_deriv).const_smul (a * (Real.exp (lam * T) - 1))⁻¹
  have hg_sub : g (t + T) - g t = (Real.exp (lam * t) * (Real.exp (lam * T) - 1)) • f t := by
    dsimp only [g]
    calc Real.exp (lam * (t + T)) • f (t + T) - Real.exp (lam * t) • f t
        = (Real.exp (lam * t) * Real.exp (lam * T)) • f t -
            (Real.exp (lam * t) * 1) • f t := by
          rw [f.apply_add_period t, mul_add, Real.exp_add, mul_one]
      _ = (Real.exp (lam * t) * (Real.exp (lam * T) - 1)) • f t := by
          rw [← sub_smul, mul_sub_one, mul_one]
  have hfun_eq : (a * (Real.exp (lam * T) - 1))⁻¹ • (fun u ↦ Real.exp (-(lam * u))) • I =
      firstOrderInvRaw a b T f := by
    funext u
    change (a * (Real.exp (lam * T) - 1))⁻¹ • (Real.exp (-(lam * u)) • I u) = _
    dsimp only [firstOrderInvRaw, I, g, lam]
    rw [firstOrderInvRaw_eq_exp_neg_mul_integral f u]
  rw [hfun_eq] at hprod
  convert hprod using 1
  dsimp only [firstOrderInvRaw, I, g]
  rw [hg_sub, firstOrderInvRaw_eq_exp_neg_mul_integral f t, smul_add]
  have h1 : (a * (Real.exp (lam * T) - 1))⁻¹ • Real.exp (-(lam * t)) •
      (Real.exp (lam * t) * (Real.exp (lam * T) - 1)) • f t = a⁻¹ • f t := by
    rw [smul_smul, smul_smul]
    congr 1
    have hexp_inv : Real.exp (-(lam * t)) * Real.exp (lam * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (a * (Real.exp (lam * T) - 1))⁻¹ * Real.exp (-(lam * t)) *
          (Real.exp (lam * t) * (Real.exp (lam * T) - 1))
        = (a * (Real.exp (lam * T) - 1))⁻¹ *
            ((Real.exp (-(lam * t)) * Real.exp (lam * t)) * (Real.exp (lam * T) - 1)) := by ring
      _ = (a * (Real.exp (lam * T) - 1))⁻¹ * (Real.exp (lam * T) - 1) := by
          rw [hexp_inv, one_mul]
      _ = a⁻¹ := by field_simp [ha, hexp_ne]
  have h2 : (a * (Real.exp (lam * T) - 1))⁻¹ • (-lam * Real.exp (-(lam * t))) •
      ∫ r in t..t + T, Real.exp (lam * r) • f r =
      (-(b / a)) • (a * (Real.exp ((b / a) * T) - 1))⁻¹ • Real.exp (-((b / a) * t)) •
        ∫ r in t..t + T, Real.exp ((b / a) * r) • f r := by
    dsimp only [lam]
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [h1, h2, add_comm]

omit [CompleteSpace E] in
private theorem norm_firstOrderInvRaw_le {a b T : ℝ} (hT : 0 < T)
    (f : PeriodicC0Space T E) (t : ℝ) :
    ‖firstOrderInvRaw a b T f t‖ ≤
      (|(a * (Real.exp ((b / a) * T) - 1))⁻¹| * Real.exp (|b / a| * T) * T) * ‖f‖ := by
  dsimp only [firstOrderInvRaw]
  rw [norm_smul, Real.norm_eq_abs]
  have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) T,
      ‖Real.exp ((b / a) * s) • f (t + s)‖ ≤ Real.exp (|b / a| * T) * ‖f‖ := fun s hs ↦ by
    rw [Set.uIoc_of_le hT.le] at hs
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp ((b / a) * s) ≤ Real.exp (|b / a| * T) := by
      refine Real.exp_le_exp.mpr ?_
      calc (b / a) * s ≤ |b / a| * s :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hs.1.le
        _ ≤ |b / a| * T := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)
    exact mul_le_mul hexp (f.norm_apply_le (t + s)) (norm_nonneg _) (Real.exp_pos _).le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [sub_zero, abs_of_pos hT] at hint
  calc |(a * (Real.exp ((b / a) * T) - 1))⁻¹| *
        ‖∫ s in (0 : ℝ)..T, Real.exp ((b / a) * s) • f (t + s)‖
      ≤ |(a * (Real.exp ((b / a) * T) - 1))⁻¹| * (Real.exp (|b / a| * T) * ‖f‖ * T) :=
        mul_le_mul_of_nonneg_left hint (abs_nonneg _)
    _ = (|(a * (Real.exp ((b / a) * T) - 1))⁻¹| * Real.exp (|b / a| * T) * T) * ‖f‖ := by
        ring

private def firstOrderInvFun {a b T : ℝ} (hT : 0 < T) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : PeriodicC0Space T E) : PeriodicC1Space T E :=
  ofHasDerivAtPeriodic hT (firstOrderInvRaw a b T f)
    (fun t ↦ -(b / a) • firstOrderInvRaw a b T f t + a⁻¹ • f t)
    (((continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_firstOrderInvRaw ha hb hT f t).continuousAt).const_smul
        (-(b / a))).add (f.continuous.const_smul a⁻¹))
    (firstOrderInvRaw_add_period f)
    (hasDerivAt_firstOrderInvRaw ha hb hT f)

private theorem firstOrderInvFun_apply {a b T : ℝ} (hT : 0 < T) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : PeriodicC0Space T E) (t : ℝ) :
    firstOrderInvFun hT ha hb f t = firstOrderInvRaw a b T f t :=
  ofHasDerivAtPeriodic_apply hT _ _ _ _ _ t

private theorem derivC0_firstOrderInvFun {a b T : ℝ} (hT : 0 < T) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : PeriodicC0Space T E) (t : ℝ) :
    (firstOrderInvFun hT ha hb f).derivC0 t =
      -(b / a) • firstOrderInvRaw a b T f t + a⁻¹ • f t :=
  derivC0_ofHasDerivAtPeriodic hT _ _ _ _ _ t

/-- Explicit integrating-factor inverse of `firstOrderDiffL a b` (`0 < T`, `a ≠ 0`, `b ≠ 0`,
`[CompleteSpace E]`). -/
def firstOrderInvL (hT : 0 < T) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    PeriodicC0Space T E →L[ℝ] PeriodicC1Space T E :=
  let C₀ : ℝ := |(a * (Real.exp ((b / a) * T) - 1))⁻¹| * Real.exp (|b / a| * T) * T
  LinearMap.mkContinuous
    { toFun := firstOrderInvFun hT ha hb
      map_add' := fun f g ↦ ext fun t ↦ by
        rw [add_apply, firstOrderInvFun_apply, firstOrderInvFun_apply, firstOrderInvFun_apply]
        dsimp only [firstOrderInvRaw]
        have hint : ∀ (h : PeriodicC0Space T E),
            IntervalIntegrable (fun s : ℝ ↦ Real.exp ((b / a) * s) • h (t + s)) volume 0 T :=
          fun h ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
            (h.continuous.comp (continuous_const.add continuous_id))).intervalIntegrable 0 T
        have heq : (fun s : ℝ ↦ Real.exp ((b / a) * s) • (f + g) (t + s)) =
            (fun s : ℝ ↦ Real.exp ((b / a) * s) • f (t + s) +
              Real.exp ((b / a) * s) • g (t + s)) := by
          funext s
          rw [PeriodicC0Space.add_apply, smul_add]
        rw [heq, intervalIntegral.integral_add (hint f) (hint g), smul_add]
      map_smul' := fun c f ↦ ext fun t ↦ by
        rw [smul_apply, RingHom.id_apply, firstOrderInvFun_apply, firstOrderInvFun_apply]
        dsimp only [firstOrderInvRaw]
        have heq : (fun s : ℝ ↦ Real.exp ((b / a) * s) • (c • f) (t + s)) =
            (fun s : ℝ ↦ c • (Real.exp ((b / a) * s) • f (t + s))) := by
          funext s
          rw [PeriodicC0Space.smul_apply, smul_comm]
        rw [heq, intervalIntegral.integral_smul, smul_comm] }
    (C₀ + |b / a| * C₀ + |a⁻¹|) fun f ↦ by
      change ‖(firstOrderInvFun hT ha hb f).toC0‖ + ‖(firstOrderInvFun hT ha hb f).derivC0‖ ≤
        (C₀ + |b / a| * C₀ + |a⁻¹|) * ‖f‖
      have h0 : ‖(firstOrderInvFun hT ha hb f).toC0‖ ≤ C₀ * ‖f‖ :=
        PeriodicC0Space.norm_le_of_forall_apply_le (by positivity) fun t ↦ by
          rw [toC0_apply, firstOrderInvFun_apply]
          exact norm_firstOrderInvRaw_le hT f t
      have h1 : ‖(firstOrderInvFun hT ha hb f).derivC0‖ ≤ (|b / a| * C₀ + |a⁻¹|) * ‖f‖ :=
        PeriodicC0Space.norm_le_of_forall_apply_le (by positivity) fun t ↦ by
          rw [derivC0_firstOrderInvFun]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
          have hraw := norm_firstOrderInvRaw_le (a := a) (b := b) hT f t
          calc |b / a| * ‖firstOrderInvRaw a b T f t‖ + |a⁻¹| * ‖f t‖
              ≤ |b / a| * (C₀ * ‖f‖) + |a⁻¹| * ‖f‖ := by
                gcongr
                exact f.norm_apply_le t
            _ = (|b / a| * C₀ + |a⁻¹|) * ‖f‖ := by ring
      linarith

/-- Explicit integral formula for `firstOrderInvL`. -/
@[simp, grind =]
theorem firstOrderInvL_apply (hT : 0 < T) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (f : PeriodicC0Space T E) (t : ℝ) :
    firstOrderInvL hT ha hb f t =
      (a * (Real.exp ((b / a) * T) - 1))⁻¹ •
        ∫ s in (0 : ℝ)..T, Real.exp ((b / a) * s) • f (t + s) := by
  change firstOrderInvFun hT ha hb f t = _
  exact firstOrderInvFun_apply hT ha hb f t

/-- Right-inverse identity `firstOrderDiffL a b ∘L firstOrderInvL hT ha hb = id`. -/
@[simp]
theorem firstOrderDiffL_comp_firstOrderInvL (hT : 0 < T) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (firstOrderDiffL (T := T) (E := E) a b).comp (firstOrderInvL hT ha hb) =
      ContinuousLinearMap.id ℝ _ := by
  ext f t
  rw [ContinuousLinearMap.comp_apply, firstOrderDiffL_apply_apply,
    ContinuousLinearMap.id_apply]
  have hderiv : (firstOrderInvL hT ha hb f).derivC0 t =
      -(b / a) • firstOrderInvRaw a b T f t + a⁻¹ • f t := by
    change (firstOrderInvFun hT ha hb f).derivC0 t = _
    exact derivC0_firstOrderInvFun hT ha hb f t
  have hval : firstOrderInvL hT ha hb f t = firstOrderInvRaw a b T f t := by
    change firstOrderInvFun hT ha hb f t = _
    exact firstOrderInvFun_apply hT ha hb f t
  rw [hderiv, hval, smul_add, smul_smul, smul_smul,
    show a * -(b / a) = -b by field_simp [ha],
    show a * a⁻¹ = 1 by field_simp [ha], one_smul, neg_smul]
  abel

/-- Left-inverse identity `firstOrderInvL hT ha hb ∘L firstOrderDiffL a b = id`. -/
@[simp]
theorem firstOrderInvL_comp_firstOrderDiffL (hT : 0 < T) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (firstOrderInvL (T := T) (E := E) hT ha hb).comp (firstOrderDiffL a b) =
      ContinuousLinearMap.id ℝ _ := by
  ext v t
  have hdiff : firstOrderDiffL a b (firstOrderInvL hT ha hb (firstOrderDiffL a b v) - v) = 0 := by
    rw [map_sub, ← ContinuousLinearMap.comp_apply, firstOrderDiffL_comp_firstOrderInvL hT ha hb,
      ContinuousLinearMap.id_apply, sub_self]
  have h0 := eq_zero_of_firstOrderDiffL_eq_zero hT ha hb hdiff
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  exact DFunLike.congr_fun (sub_eq_zero.mp h0) t

/-- Continuous linear equivalence `PeriodicC1Space T E ≃L[ℝ] PeriodicC0Space T E` induced by
`firstOrderDiffL a b` (`0 < T`, `a ≠ 0`, `b ≠ 0`, `[CompleteSpace E]`). -/
def firstOrderDiffCLE (hT : 0 < T) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    PeriodicC1Space T E ≃L[ℝ] PeriodicC0Space T E :=
  ContinuousLinearEquiv.equivOfInverse (firstOrderDiffL a b) (firstOrderInvL hT ha hb)
    (fun v ↦ DFunLike.congr_fun (firstOrderInvL_comp_firstOrderDiffL hT ha hb) v)
    (fun f ↦ DFunLike.congr_fun (firstOrderDiffL_comp_firstOrderInvL hT ha hb) f)

@[simp]
theorem coe_firstOrderDiffCLE (hT : 0 < T) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (firstOrderDiffCLE (T := T) (E := E) hT ha hb :
      PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E) = firstOrderDiffL a b := by rfl

@[simp]
theorem coe_firstOrderDiffCLE_symm (hT : 0 < T) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((firstOrderDiffCLE (T := T) (E := E) hT ha hb).symm :
      PeriodicC0Space T E →L[ℝ] PeriodicC1Space T E) = firstOrderInvL hT ha hb := by rfl

/-- Invertibility of `firstOrderDiffL a b` for `0 < T`, `a ≠ 0`, `b ≠ 0`, `[CompleteSpace E]`. -/
theorem isInvertible_firstOrderDiffL (hT : 0 < T) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (firstOrderDiffL (T := T) (E := E) a b).IsInvertible :=
  ⟨firstOrderDiffCLE hT ha hb, by rfl⟩

end FirstOrderInv

end PeriodicC1Space

/-! ### 3. Second-Order Mean-Augmented Operator and Compact Perturbations -/

namespace PeriodicC2Space

section SecondOrderOp

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order mean-augmented periodic differential operator
`w ↦ a • w'' + b • w' + const (μ_T w)` from `PeriodicC2Space T E` to `PeriodicC0Space T E`. -/
def secondOrderMeanDiffL (hT : 0 < T) (a b : ℝ) :
    PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E :=
  a • secondDerivC0L + b • derivC0L +
    PeriodicC0Space.constL.comp ((PeriodicC0Space.periodMeanL hT).comp toC0L)

@[simp]
theorem secondOrderMeanDiffL_apply (hT : 0 < T) (a b : ℝ) (w : PeriodicC2Space T E) :
    secondOrderMeanDiffL hT a b w =
      a • w.secondDerivC0 + b • w.derivC0 +
        PeriodicC0Space.const (PeriodicC0Space.periodMeanL hT w.toC0) := by
  simp [secondOrderMeanDiffL]

/-- Pointwise evaluation of `secondOrderMeanDiffL hT a b w` at `t : ℝ`. -/
theorem secondOrderMeanDiffL_apply_apply (hT : 0 < T) (a b : ℝ) (w : PeriodicC2Space T E)
    (t : ℝ) :
    secondOrderMeanDiffL hT a b w t =
      a • w.secondDerivC0 t + b • w.derivC0 t + PeriodicC0Space.periodMeanL hT w.toC0 := by
  simp

private def zeroMeanPartL (hT : 0 < T) : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T E :=
  ContinuousLinearMap.id ℝ _ - PeriodicC0Space.constL.comp (PeriodicC0Space.periodMeanL hT)

private theorem zeroMeanPartL_apply (hT : 0 < T) (f : PeriodicC0Space T E) :
    zeroMeanPartL hT f = f - PeriodicC0Space.const (PeriodicC0Space.periodMeanL hT f) := by
  simp [zeroMeanPartL]

private theorem p2_toC0_eq_toC1_toC0 (u : PeriodicC2Space T E) : u.toC0 = u.toC1.toC0 :=
  PeriodicC0Space.ext fun t ↦ by simp

private theorem p2_derivC0_eq_derivC1_toC0 (u : PeriodicC2Space T E) :
    u.derivC0 = u.derivC1.toC0 :=
  PeriodicC0Space.ext fun t ↦ by simp

private theorem p2_secondDerivC0_eq_derivC1_derivC0 (u : PeriodicC2Space T E) :
    u.secondDerivC0 = u.derivC1.derivC0 :=
  PeriodicC0Space.ext fun t ↦ by
    rw [← PeriodicC2Space.deriv_deriv_eq, ← PeriodicC1Space.deriv_eq]
    congr 1
    exact funext fun s ↦ (u.derivC1_apply s).symm

end SecondOrderOp

section SecondOrderInv

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem periodMeanL_zeroMeanPartL (hT : 0 < T) (f : PeriodicC0Space T E) :
    PeriodicC0Space.periodMeanL hT (zeroMeanPartL hT f) = 0 := by
  rw [zeroMeanPartL_apply, map_sub, PeriodicC0Space.periodMeanL_const, sub_self]

private def zeroMeanSolveL (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    PeriodicC0Space T E →L[ℝ] PeriodicC1Space T E :=
  if hb : b = 0 then
    a⁻¹ • (PeriodicC0Space.zeroMeanAntiderivL hT).comp (zeroMeanPartL hT)
  else
    (PeriodicC1Space.firstOrderInvL hT ha hb).comp (zeroMeanPartL hT)

private theorem periodMeanL_zeroMeanSolveL (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (f : PeriodicC0Space T E) :
    PeriodicC0Space.periodMeanL hT (zeroMeanSolveL hT ha b f).toC0 = 0 := by
  dsimp only [zeroMeanSolveL]
  split_ifs with hb
  · simp [PeriodicC0Space.periodMeanL_zeroMeanAntiderivL]
  · set v := PeriodicC1Space.firstOrderInvL hT ha hb (zeroMeanPartL hT f)
    have hode : a • v.derivC0 + b • v.toC0 = zeroMeanPartL hT f := by
      have hcomp := DFunLike.congr_fun
        (PeriodicC1Space.firstOrderDiffL_comp_firstOrderInvL (T := T) (E := E) hT ha hb)
        (zeroMeanPartL hT f)
      rw [ContinuousLinearMap.comp_apply, PeriodicC1Space.firstOrderDiffL_apply,
        ContinuousLinearMap.id_apply] at hcomp
      exact hcomp
    have hmean := congrArg (PeriodicC0Space.periodMeanL hT) hode
    rw [map_add, map_smul, map_smul, PeriodicC1Space.periodMeanL_derivC0, smul_zero, zero_add,
      periodMeanL_zeroMeanPartL, smul_eq_zero] at hmean
    exact hmean.resolve_left hb

private theorem firstOrderDiffL_zeroMeanSolveL (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (f : PeriodicC0Space T E) :
    PeriodicC1Space.firstOrderDiffL a b (zeroMeanSolveL hT ha b f) = zeroMeanPartL hT f := by
  dsimp only [zeroMeanSolveL]
  split_ifs with hb
  · subst hb
    rw [PeriodicC1Space.firstOrderDiffL_apply, zero_smul, add_zero, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, PeriodicC1Space.derivC0_smul,
      PeriodicC1Space.derivC0_zeroMeanAntiderivL, periodMeanL_zeroMeanPartL,
      PeriodicC0Space.const_zero, sub_zero, smul_smul, mul_inv_cancel₀ ha, one_smul]
  · have hcomp := DFunLike.congr_fun
      (PeriodicC1Space.firstOrderDiffL_comp_firstOrderInvL (T := T) (E := E) hT ha hb)
      (zeroMeanPartL hT f)
    rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp

/-- Explicit continuous linear inverse of `secondOrderMeanDiffL hT a b` (`0 < T`, `a ≠ 0`,
`b : ℝ`, `[CompleteSpace E]`). -/
def secondOrderMeanInvL (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    PeriodicC0Space T E →L[ℝ] PeriodicC2Space T E :=
  constL.comp (PeriodicC0Space.periodMeanL hT) +
    (PeriodicC1Space.zeroMeanAntiderivC2L hT).comp (zeroMeanSolveL hT ha b)

private theorem secondOrderMeanInvL_def (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (f : PeriodicC0Space T E) :
    secondOrderMeanInvL hT ha b f =
      const (PeriodicC0Space.periodMeanL hT f) +
        PeriodicC1Space.zeroMeanAntiderivC2L hT (zeroMeanSolveL hT ha b f) := by
  rw [secondOrderMeanInvL, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, constL_apply]

/-- Right-inverse identity `secondOrderMeanDiffL hT a b ∘L secondOrderMeanInvL hT ha b = id`. -/
@[simp]
theorem secondOrderMeanDiffL_comp_secondOrderMeanInvL (hT : 0 < T) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) :
    (secondOrderMeanDiffL (T := T) (E := E) hT a b).comp (secondOrderMeanInvL hT ha b) =
      ContinuousLinearMap.id ℝ _ := by
  ext f t
  rw [ContinuousLinearMap.comp_apply, secondOrderMeanInvL_def, secondOrderMeanDiffL_apply]
  set v := zeroMeanSolveL (T := T) (E := E) hT ha b f
  set u := PeriodicC1Space.zeroMeanAntiderivC2L hT v
  have hvmean : PeriodicC0Space.periodMeanL hT v.toC0 = 0 := periodMeanL_zeroMeanSolveL hT ha b f
  have humean : PeriodicC0Space.periodMeanL hT (const (PeriodicC0Space.periodMeanL hT f) + u).toC0 =
      PeriodicC0Space.periodMeanL hT f := by
    rw [toC0_add, toC0_const, map_add, PeriodicC0Space.periodMeanL_const]
    dsimp only [u]
    rw [PeriodicC0Space.periodMeanL_zeroMeanAntiderivC2L, add_zero]
  have hud1 : (const (PeriodicC0Space.periodMeanL hT f) + u).derivC0 = v.toC0 := by
    rw [derivC0_add, derivC0_const, zero_add, p2_derivC0_eq_derivC1_toC0,
      derivC1_zeroMeanAntiderivC2L_of_periodMeanL_eq_zero hT hvmean]
  have hud2 : (const (PeriodicC0Space.periodMeanL hT f) + u).secondDerivC0 = v.derivC0 := by
    rw [secondDerivC0_add, secondDerivC0_const, zero_add,
      secondDerivC0_zeroMeanAntiderivC2L]
  rw [humean, hud1, hud2]
  have hode := firstOrderDiffL_zeroMeanSolveL hT ha b f
  rw [PeriodicC1Space.firstOrderDiffL_apply, zeroMeanPartL_apply] at hode
  rw [hode, sub_add_cancel, ContinuousLinearMap.id_apply]

/-- Left-inverse identity `secondOrderMeanInvL hT ha b ∘L secondOrderMeanDiffL hT a b = id`. -/
@[simp]
theorem secondOrderMeanInvL_comp_secondOrderMeanDiffL (hT : 0 < T) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) :
    (secondOrderMeanInvL (T := T) (E := E) hT ha b).comp (secondOrderMeanDiffL hT a b) =
      ContinuousLinearMap.id ℝ _ := by
  ext w t
  rw [ContinuousLinearMap.comp_apply, secondOrderMeanInvL_def, ContinuousLinearMap.id_apply]
  set f := secondOrderMeanDiffL hT a b w
  have hw2 : w.secondDerivC0 = w.derivC1.derivC0 := p2_secondDerivC0_eq_derivC1_derivC0 w
  have hw1 : w.derivC0 = w.toC1.derivC0 :=
    (p2_derivC0_eq_derivC1_toC0 w).trans w.toC1_derivC0_eq.symm
  have hf_mean : PeriodicC0Space.periodMeanL hT f = PeriodicC0Space.periodMeanL hT w.toC0 := by
    dsimp only [f]
    rw [secondOrderMeanDiffL_apply, map_add, map_add, map_smul, map_smul,
      PeriodicC0Space.periodMeanL_const, hw2, hw1,
      PeriodicC1Space.periodMeanL_derivC0, PeriodicC1Space.periodMeanL_derivC0,
      smul_zero, smul_zero, zero_add, zero_add]
  have hzero_f : zeroMeanPartL hT f = PeriodicC1Space.firstOrderDiffL a b w.derivC1 := by
    dsimp only [f]
    rw [zeroMeanPartL_apply, hf_mean, secondOrderMeanDiffL_apply, add_sub_cancel_right,
      PeriodicC1Space.firstOrderDiffL_apply, hw2, p2_derivC0_eq_derivC1_toC0]
  have hv_eq : zeroMeanSolveL hT ha b f = w.derivC1 := by
    dsimp only [zeroMeanSolveL]
    split_ifs with hb
    · subst hb
      rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, hzero_f,
        PeriodicC1Space.firstOrderDiffL_apply, zero_smul, add_zero]
      have hmw : PeriodicC0Space.periodMeanL hT w.derivC1.toC0 = 0 := by
        rw [← w.toC1_derivC0_eq]
        exact PeriodicC1Space.periodMeanL_derivC0 hT w.toC1
      have hunt := PeriodicC1Space.eq_zeroMeanAntiderivL_of_derivC0L_eq hT rfl hmw
      have hsmul : PeriodicC0Space.zeroMeanAntiderivL hT (a • w.derivC1.derivC0) =
          a • PeriodicC0Space.zeroMeanAntiderivL hT w.derivC1.derivC0 :=
        map_smul _ a _
      rw [hsmul, smul_smul, inv_mul_cancel₀ ha, one_smul, ← hunt]
    · rw [ContinuousLinearMap.comp_apply, hzero_f, ← ContinuousLinearMap.comp_apply,
        PeriodicC1Space.firstOrderInvL_comp_firstOrderDiffL hT ha hb,
        ContinuousLinearMap.id_apply]
  have hw0 : w - const (PeriodicC0Space.periodMeanL hT w.toC0) =
      PeriodicC1Space.zeroMeanAntiderivC2L hT (zeroMeanSolveL hT ha b f) := by
    refine eq_zeroMeanAntiderivC2L_of_derivC1_eq hT ?_ ?_
    · rw [derivC1_sub, derivC1_const, sub_zero, hv_eq]
    · rw [toC0_sub, toC0_const, map_sub, PeriodicC0Space.periodMeanL_const, sub_self]
  rw [hf_mean, ← hw0, add_sub_cancel]

/-- Continuous linear equivalence `PeriodicC2Space T E ≃L[ℝ] PeriodicC0Space T E` induced by
`secondOrderMeanDiffL hT a b` (`0 < T`, `a ≠ 0`, `b : ℝ`, `[CompleteSpace E]`). -/
def secondOrderMeanDiffCLE (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    PeriodicC2Space T E ≃L[ℝ] PeriodicC0Space T E :=
  ContinuousLinearEquiv.equivOfInverse (secondOrderMeanDiffL hT a b) (secondOrderMeanInvL hT ha b)
    (fun w ↦ DFunLike.congr_fun (secondOrderMeanInvL_comp_secondOrderMeanDiffL hT ha b) w)
    (fun f ↦ DFunLike.congr_fun (secondOrderMeanDiffL_comp_secondOrderMeanInvL hT ha b) f)

@[simp]
theorem coe_secondOrderMeanDiffCLE (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (secondOrderMeanDiffCLE (T := T) (E := E) hT ha b :
      PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E) = secondOrderMeanDiffL hT a b := by rfl

@[simp]
theorem coe_secondOrderMeanDiffCLE_symm (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ((secondOrderMeanDiffCLE (T := T) (E := E) hT ha b).symm :
      PeriodicC0Space T E →L[ℝ] PeriodicC2Space T E) = secondOrderMeanInvL hT ha b := by rfl

/-- Invertibility of `secondOrderMeanDiffL hT a b` for `0 < T`, `a ≠ 0`, `b : ℝ`,
`[CompleteSpace E]`. -/
theorem isInvertible_secondOrderMeanDiffL (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (secondOrderMeanDiffL (T := T) (E := E) hT a b).IsInvertible :=
  ⟨secondOrderMeanDiffCLE hT ha b, by rfl⟩

/-- `secondOrderMeanDiffL hT a b` is Fredholm for `0 < T`, `a ≠ 0`, `b : ℝ`,
`[CompleteSpace E]`. -/
theorem isFredholm_secondOrderMeanDiffL (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ContinuousLinearMap.IsFredholm (secondOrderMeanDiffL (T := T) (E := E) hT a b) :=
  (isInvertible_secondOrderMeanDiffL hT ha b).isFredholm

/-- `secondOrderMeanDiffL hT a b` has Fredholm index `0` for `0 < T`, `a ≠ 0`, `b : ℝ`,
`[CompleteSpace E]`. -/
theorem index_secondOrderMeanDiffL (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (secondOrderMeanDiffL (T := T) (E := E) hT a b).index = 0 := by
  rw [← coe_secondOrderMeanDiffCLE hT ha b]
  exact ContinuousLinearEquiv.index_eq_zero _

end SecondOrderInv

section CompactPerturbations

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

private theorem isCompactOperator_secondOrder_perturbation (hT : 0 < T)
    (K₁ : PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E)
    (K₀ : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T E) :
    IsCompactOperator
      ((K₁.comp toC1L +
        (K₀ - PeriodicC0Space.constL.comp (PeriodicC0Space.periodMeanL hT)).comp toC0L :
          PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E) :
        PeriodicC2Space T E → PeriodicC0Space T E) := by
  have h1 : IsCompactOperator (K₁.comp (toC1L (T := T) (E := E)) :
      PeriodicC2Space T E → PeriodicC0Space T E) :=
    (isCompactOperator_toC1L hT).clm_comp K₁
  have h0 : IsCompactOperator
      (((K₀ - PeriodicC0Space.constL.comp (PeriodicC0Space.periodMeanL hT)).comp
        (toC0L (T := T) (E := E)) : PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E) :
        PeriodicC2Space T E → PeriodicC0Space T E) := by
    simpa only [ContinuousLinearMap.coe_comp] using
      (isCompactOperator_toC0L hT).clm_comp
        (K₀ - PeriodicC0Space.constL.comp (PeriodicC0Space.periodMeanL hT))
  simpa only [FunLike.coe_add] using h1.add h0

omit [ProperSpace E] in
private theorem secondOrder_add_compact_eq (hT : 0 < T) (a b : ℝ)
    (K₁ : PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E)
    (K₀ : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T E) :
    a • secondDerivC0L + b • derivC0L + K₁.comp toC1L + K₀.comp toC0L =
      secondOrderMeanDiffL hT a b +
        (K₁.comp toC1L +
          (K₀ - PeriodicC0Space.constL.comp (PeriodicC0Space.periodMeanL hT)).comp toC0L) := by
  ext w t
  simp [secondOrderMeanDiffL_apply]
  abel

/-- Any lower-order compact perturbation `a w'' + b w' + K₁ w + K₀ w` (`a ≠ 0`, `0 < T`,
`[ProperSpace E]`) is a Fredholm operator `PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E`. -/
theorem isFredholm_secondOrder_add_compact (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (K₁ : PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E)
    (K₀ : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T E) :
    ContinuousLinearMap.IsFredholm
      (a • secondDerivC0L + b • derivC0L + K₁.comp toC1L + K₀.comp toC0L) := by
  rw [secondOrder_add_compact_eq hT a b K₁ K₀]
  exact (isFredholm_secondOrderMeanDiffL hT ha b).add_of_isCompactOperator
    (isCompactOperator_secondOrder_perturbation hT K₁ K₀)

/-- Any lower-order compact perturbation `a w'' + b w' + K₁ w + K₀ w` (`a ≠ 0`, `0 < T`,
`[ProperSpace E]`) has Fredholm index `0`. -/
theorem index_secondOrder_add_compact_eq_zero (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (K₁ : PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E)
    (K₀ : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T E) :
    (a • secondDerivC0L + b • derivC0L + K₁.comp toC1L + K₀.comp toC0L).index = 0 := by
  rw [secondOrder_add_compact_eq hT a b K₁ K₀,
    ContinuousLinearMap.index_add_of_isCompactOperator
      (isFredholm_secondOrderMeanDiffL hT ha b)
      (isCompactOperator_secondOrder_perturbation hT K₁ K₀),
    index_secondOrderMeanDiffL hT ha b]

end CompactPerturbations

end PeriodicC2Space

end PaperLib.PeriodicContDiff

/-! ### 4. Finite-Dimensional Bordering Lemma for Fredholm Operators -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section BorderingMap

variable {𝕜 X Y G H : Type*} [Semiring 𝕜]
  [AddCommMonoid X] [TopologicalSpace X] [Module 𝕜 X]
  [AddCommMonoid Y] [TopologicalSpace Y] [Module 𝕜 Y] [ContinuousAdd Y]
  [AddCommMonoid G] [TopologicalSpace G] [Module 𝕜 G]
  [AddCommMonoid H] [TopologicalSpace H] [Module 𝕜 H] [ContinuousAdd H]

/-- Bordered block continuous linear operator `(x, g) ↦ (A x + B g, C x + D g)` from
`X × G` to `Y × H`. -/
def borderL (A : X →L[𝕜] Y) (B : G →L[𝕜] Y) (C : X →L[𝕜] H) (D : G →L[𝕜] H) :
    X × G →L[𝕜] Y × H :=
  (A.comp (fst 𝕜 X G) + B.comp (snd 𝕜 X G)).prod (C.comp (fst 𝕜 X G) + D.comp (snd 𝕜 X G))

@[simp, grind =]
theorem borderL_apply (A : X →L[𝕜] Y) (B : G →L[𝕜] Y) (C : X →L[𝕜] H) (D : G →L[𝕜] H)
    (p : X × G) : borderL A B C D p = (A p.1 + B p.2, C p.1 + D p.2) := by rfl

end BorderingMap

section BorderingHelpers

variable {𝕜 X Y G H : Type*} [Ring 𝕜]
  [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [AddCommGroup Y] [TopologicalSpace Y] [Module 𝕜 Y] [ContinuousAdd Y]
  [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G]
  [AddCommGroup H] [TopologicalSpace H] [Module 𝕜 H] [ContinuousAdd H]

private def borderPerturbL (B : G →L[𝕜] Y) (C : X →L[𝕜] H) (D : G →L[𝕜] H) :
    X × G →L[𝕜] Y × H :=
  (B.comp (snd 𝕜 X G)).prod (C.comp (fst 𝕜 X G) + D.comp (snd 𝕜 X G))

private theorem borderL_eq_prodMap_add (A : X →L[𝕜] Y) (B : G →L[𝕜] Y) (C : X →L[𝕜] H)
    (D : G →L[𝕜] H) :
    borderL A B C D = A.prodMap (0 : G →L[𝕜] H) + borderPerturbL B C D := by
  ext p <;> simp [borderPerturbL]

end BorderingHelpers

section BorderingFredholm

open Module

variable {𝕜 X Y G H : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [T2Space X]
  [AddCommGroup Y] [TopologicalSpace Y] [Module 𝕜 Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 Y] [T2Space Y]
  [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G]
  [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G] [T2Space G] [FiniteDimensional 𝕜 G]
  [AddCommGroup H] [TopologicalSpace H] [Module 𝕜 H]
  [IsTopologicalAddGroup H] [ContinuousSMul 𝕜 H] [T2Space H] [FiniteDimensional 𝕜 H]

omit [CompleteSpace 𝕜] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [T2Space X]
  [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 Y] [T2Space Y] [IsTopologicalAddGroup G]
  [ContinuousSMul 𝕜 G] [T2Space G] [ContinuousSMul 𝕜 H] [T2Space H] in
private theorem hasFiniteRange_borderPerturbL (B : G →L[𝕜] Y) (C : X →L[𝕜] H) (D : G →L[𝕜] H) :
    LinearMap.HasFiniteRange (borderPerturbL B C D : X × G →ₗ[𝕜] Y × H) := by
  rw [LinearMap.HasFiniteRange, Submodule.fg_iff_finiteDimensional]
  let R : Submodule 𝕜 (Y × H) := (LinearMap.range (B : G →ₗ[𝕜] Y)).prod (⊤ : Submodule 𝕜 H)
  have hle : LinearMap.range (borderPerturbL B C D : X × G →ₗ[𝕜] Y × H) ≤ R := by
    rintro ⟨y, h⟩ ⟨⟨x, g⟩, hEq⟩
    simp only [coe_coe, borderPerturbL, _root_.ContinuousLinearMap.prod_apply, comp_apply,
      add_apply, Prod.mk.injEq] at hEq
    exact ⟨⟨g, hEq.1⟩, trivial⟩
  have : FiniteDimensional 𝕜 (LinearMap.range (B : G →ₗ[𝕜] Y)) := by
    rw [← Submodule.fg_iff_finiteDimensional]
    exact LinearMap.HasFiniteRange.of_finite_dom.fg_range
  have : FiniteDimensional 𝕜 R := (Submodule.prodEquiv _ _).symm.finiteDimensional
  exact Submodule.finiteDimensional_of_le hle

/-- Bordering a Fredholm operator `A : X →L[𝕜] Y` by finite-dimensional spaces `G, H` produces
a Fredholm operator `borderL A B C D`. -/
theorem IsFredholm.border {A : X →L[𝕜] Y} (hA : IsFredholm A) {B : G →L[𝕜] Y} {C : X →L[𝕜] H}
    {D : G →L[𝕜] H} :
    IsFredholm (borderL A B C D) := by
  rw [borderL_eq_prodMap_add]
  have h0 : IsFredholm (0 : G →L[𝕜] H) :=
    TauCeti.isFredholm_zero_iff.mpr ⟨inferInstance, inferInstance⟩
  exact (hA.prodMap h0).add_hasFiniteRange (hasFiniteRange_borderPerturbL B C D)

/-- Bordering a Fredholm operator `A : X →L[𝕜] Y` by finite-dimensional spaces `G, H` of equal
dimension preserves the Fredholm index: `(borderL A B C D).index = A.index`. -/
theorem index_border {A : X →L[𝕜] Y} (hA : IsFredholm A) {B : G →L[𝕜] Y} {C : X →L[𝕜] H}
    {D : G →L[𝕜] H} (hdim : finrank 𝕜 G = finrank 𝕜 H) :
    (borderL A B C D).index = A.index := by
  rw [borderL_eq_prodMap_add]
  have h0 : IsFredholm (0 : G →L[𝕜] H) :=
    TauCeti.isFredholm_zero_iff.mpr ⟨inferInstance, inferInstance⟩
  have hprod : IsFredholm (A.prodMap (0 : G →L[𝕜] H)) := hA.prodMap h0
  have := hA.finite_ker
  have := hA.finite_coker
  have := h0.finite_ker
  have := h0.finite_coker
  rw [index_add_of_hasFiniteRange hprod (hasFiniteRange_borderPerturbL B C D),
    index_prodMap, index_zero, hdim, sub_self, add_zero]

/-- If `A : X →L[𝕜] Y` is Fredholm of index `0`, `finrank 𝕜 G = finrank 𝕜 H`, and `borderL A B C D`
is injective, then `borderL A B C D` is continuously invertible. -/
theorem IsFredholm.isInvertible_border_of_injective {A : X →L[𝕜] Y} (hA : IsFredholm A)
    (hA0 : A.index = 0) {B : G →L[𝕜] Y} {C : X →L[𝕜] H} {D : G →L[𝕜] H}
    (hdim : finrank 𝕜 G = finrank 𝕜 H) (hinj : Function.Injective (borderL A B C D)) :
    (borderL A B C D).IsInvertible :=
  (IsFredholm.border hA).isInvertible_of_injective_of_index_eq_zero hinj
    ((index_border hA hdim).trans hA0)

end BorderingFredholm

end PaperLib.ContinuousLinearMap

/-! ### 5. Non-Vacuity and Sharpness Examples for `C_T^k` Operators -/

namespace PaperLib.PeriodicContDiff

section Witnesses

private theorem periodMeanL_cosModeC2L_eq_zero {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) :
    PeriodicC0Space.periodMeanL hT (PeriodicC2Space.cosModeC2L hT n (1 : ℝ)).toC0 = 0 := by
  let u := PeriodicC2Space.cosModeC2L (T := T) hT n (1 : ℝ)
  have h2 := PeriodicC2Space.secondDerivC0_cosModeC2L (T := T) hT n (1 : ℝ)
  have hu2 : u.secondDerivC0 = u.derivC1.derivC0 := by
    refine PeriodicC0Space.ext fun t ↦ ?_
    rw [← PeriodicC2Space.deriv_deriv_eq, ← PeriodicC1Space.deriv_eq]
    congr 1
    exact funext fun s ↦ (u.derivC1_apply s).symm
  have hmean2 : PeriodicC0Space.periodMeanL hT u.secondDerivC0 = 0 := by
    rw [hu2]
    exact PeriodicC1Space.periodMeanL_derivC0 hT u.derivC1
  rw [h2, map_smul, ← PeriodicC2Space.toC0_cosModeC2L hT n (1 : ℝ), smul_eq_zero] at hmean2
  have hc_ne : -((n : ℝ) * (2 * Real.pi / T)) ^ 2 ≠ 0 := by
    refine neg_ne_zero.mpr (pow_ne_zero 2 ?_)
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hT.ne')
  simpa [u] using hmean2.resolve_left hc_ne

-- Positive eigenfunction witness in `PeriodicC2Space T ℝ`: the mode `t ↦ cos ((2π / T) * t)` is
-- nonzero, has zero period mean, and satisfies `u'' + (2π / T)^2 • u = 0`.
example {T : ℝ} (hT : 0 < T) :
    PeriodicC2Space.cosModeC2L hT 1 (1 : ℝ) ≠ 0 ∧
      PeriodicC0Space.periodMeanL hT (PeriodicC2Space.cosModeC2L hT 1 (1 : ℝ)).toC0 = 0 ∧
      (PeriodicC2Space.cosModeC2L hT 1 (1 : ℝ)).secondDerivC0 +
        (2 * Real.pi / T) ^ 2 • (PeriodicC2Space.cosModeC2L hT 1 (1 : ℝ)).toC0 = 0 := by
  refine ⟨?_, periodMeanL_cosModeC2L_eq_zero hT le_rfl, ?_⟩
  · intro h0
    have hval := DFunLike.congr_fun h0 0
    simp at hval
  · rw [PeriodicC2Space.secondDerivC0_cosModeC2L, PeriodicC2Space.toC0_cosModeC2L]
    simp only [Nat.cast_one, one_mul, neg_smul, neg_add_cancel]

/-- Zero-mean obstruction to periodic primitives: the constant function `1` does not lie in the
range of `PeriodicC1Space.derivC0L : PeriodicC1Space T ℝ →L[ℝ] PeriodicC0Space T ℝ`. -/
theorem PeriodicC1Space.not_mem_range_derivC0L_const_one {T : ℝ} (hT : 0 < T) :
    ∀ v : PeriodicC1Space T ℝ, PeriodicC1Space.derivC0L v ≠ PeriodicC0Space.const 1 := by
  intro v hv
  have hmean := congrArg (PeriodicC0Space.periodMeanL hT) hv
  rw [PeriodicC1Space.derivC0L_apply, PeriodicC1Space.periodMeanL_derivC0 hT v,
    PeriodicC0Space.periodMeanL_const] at hmean
  exact zero_ne_one hmean

/-- Linear independence of the infinitely many rescaled cosine modes `n ↦ cosModeC2L hT (n + 1) 1`
in `PeriodicC2Space T ℝ`. -/
theorem PeriodicC2Space.linearIndependent_cosModeC2L {T : ℝ} (hT : 0 < T) :
    LinearIndependent ℝ (fun n : ℕ ↦ PeriodicC2Space.cosModeC2L hT (n + 1) (1 : ℝ)) := by
  rw [linearIndependent_iff']
  intro s c hc m hm
  have hc0 : PeriodicC0Space.fourierCosL hT (m + 1)
      ((∑ n ∈ s, c n • PeriodicC2Space.cosModeC2L hT (n + 1) (1 : ℝ)).toC0) = 0 := by
    rw [hc, PeriodicC2Space.toC0_zero, map_zero]
  have hsum_toC0 : (∑ n ∈ s, c n • PeriodicC2Space.cosModeC2L hT (n + 1) (1 : ℝ)).toC0 =
      ∑ n ∈ s, c n • PeriodicC0Space.cosMode hT (n + 1) := by
    rw [← PeriodicC2Space.toC0L_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, PeriodicC2Space.toC0L_apply, PeriodicC2Space.toC0_cosModeC2L]
    congr 1
    exact PeriodicC0Space.ext fun t ↦ by simp
  rw [hsum_toC0, map_sum] at hc0
  have hsum : ∑ n ∈ s, c n * (if m + 1 = n + 1 then (1 : ℝ) else 0) = 0 := by
    refine Eq.trans ?_ hc0
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul, PeriodicC0Space.fourierCosL_cosMode hT (by omega) (by omega)]
  simpa [hm] using hsum

/-- Sharpness of `a ≠ 0` in `secondOrderMeanDiffL`: at `a = b = 0`, the kernel of
`secondOrderMeanDiffL hT 0 0 : PeriodicC2Space T ℝ →L[ℝ] PeriodicC0Space T ℝ` is not
finite-dimensional. -/
theorem PeriodicC2Space.not_finiteDimensional_ker_secondOrderMeanDiffL_zero {T : ℝ} (hT : 0 < T) :
    ¬ FiniteDimensional ℝ
      (LinearMap.ker (PeriodicC2Space.secondOrderMeanDiffL (T := T) (E := ℝ) hT 0 0 :
        PeriodicC2Space T ℝ →ₗ[ℝ] PeriodicC0Space T ℝ)) := by
  open Module in
  intro hfin
  set K := LinearMap.ker (PeriodicC2Space.secondOrderMeanDiffL (T := T) (E := ℝ) hT 0 0 :
    PeriodicC2Space T ℝ →ₗ[ℝ] PeriodicC0Space T ℝ)
  have hmem : ∀ n : ℕ, PeriodicC2Space.cosModeC2L hT (n + 1) (1 : ℝ) ∈ K := fun n ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      PeriodicC2Space.secondOrderMeanDiffL_apply, zero_smul, zero_smul, zero_add, zero_add,
      periodMeanL_cosModeC2L_eq_zero hT (Nat.le_add_left 1 n), PeriodicC0Space.const_zero]
  let f : Fin (finrank ℝ K + 1) → K := fun i ↦
    ⟨PeriodicC2Space.cosModeC2L hT (i.1 + 1) (1 : ℝ), hmem i.1⟩
  have hli : LinearIndependent ℝ f := by
    have hcomp :
        LinearIndependent ℝ (fun i : Fin (finrank ℝ K + 1) ↦ (f i : PeriodicC2Space T ℝ)) :=
      (PeriodicC2Space.linearIndependent_cosModeC2L hT).comp Fin.val Fin.val_injective
    exact LinearIndependent.of_comp K.subtype hcomp
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Sharpness of `a ≠ 0` in `isFredholm_secondOrderMeanDiffL`: `secondOrderMeanDiffL hT 0 0`
fails to be a Fredholm operator. -/
theorem PeriodicC2Space.not_isFredholm_secondOrderMeanDiffL_zero {T : ℝ} (hT : 0 < T) :
    ¬ ContinuousLinearMap.IsFredholm
      (PeriodicC2Space.secondOrderMeanDiffL (T := T) (E := ℝ) hT 0 0) := by
  intro hF
  exact PeriodicC2Space.not_finiteDimensional_ker_secondOrderMeanDiffL_zero hT hF.finite_ker

end Witnesses

end PaperLib.PeriodicContDiff
