module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Esseen's Concentration Inequality and Circular Fejér Bounds

Under standard Lean axioms, this module establishes Esseen's concentration inequality for finite
Borel measures on `ℝ` together with its periodic analogue on `ℝ` and `UnitAddCircle`:

1. **Real Fejér / dilated sinc-squared kernel**: `MeasureTheory.fejerKernelReal T u =
   T * (Real.sinc (Real.pi * T * u)) ^ 2`, its continuity, symmetry, uniform bounds
   `0 ≤ fejerKernelReal T u ≤ T`, the Jordan-inequality lower bound
   `(2 / Real.pi) ^ 2 * T ≤ fejerKernelReal T u` for `|u| ≤ 1 / (2 * T)`, and its Fourier
   inversion integral representation over `[-T, T]` against the tent weight `max (1 - |ξ| / T) 0`.
2. **Esseen's concentration inequality (`MeasureTheory.esseen_concentration_closedBall`)**:
   for any finite Borel measure `σ` on `ℝ`, `T > 0`, and `x₀ : ℝ`,
   `σ.real (Metric.closedBall x₀ (1 / (2 * T))) ≤
     (Real.pi ^ 2 / (4 * T)) * ∫ ξ in Set.Icc (-T) T, ‖∫ y : ℝ, exp (-2π i ξ y) ∂σ‖`.
3. **Circular Fejér polynomial and concentration bounds**:
   `MeasureTheory.fejerTrigPoly N θ`, its sum-of-exponentials square identity, its exact closed
   form `(N + 1)⁻¹ * (sin ((N + 1) π θ) / sin (π θ)) ^ 2` (and `N + 1` when `sin (π θ) = 0`),
   its lower bound `(2 / Real.pi) ^ 2 * (N + 1)` near `ℤ`, and the concentration inequalities
   `MeasureTheory.circular_fejer_concentration_le` on `ℝ` and
   `MeasureTheory.circular_fejer_concentration_unitAddCircle_le` on `UnitAddCircle` (via
   `MeasureTheory.fejerTrigPolyCircle`).
4. **Non-vacuity and sharpness witnesses**: Dirac measure witnesses for both concentration
   inequalities, boundary sharpness of the real Fejér kernel lower bound at `u = 1 / (2 * T)`,
   and concrete evaluations of `fejerTrigPoly`.

## Main declarations

* `MeasureTheory.fejerKernelReal`, `MeasureTheory.le_fejerKernelReal_of_abs_le`,
  `MeasureTheory.fejerKernelReal_eq_integral_complex`,
  `MeasureTheory.fejerKernelReal_eq_integral_re`.
* `MeasureTheory.esseen_concentration_closedBall`.
* `MeasureTheory.fejerTrigPoly`, `MeasureTheory.fejerTrigPoly_eq_norm_sq_sum`,
  `MeasureTheory.fejerTrigPoly_eq_sin_div_sq`, `MeasureTheory.fejerTrigPoly_of_sin_eq_zero`,
  `MeasureTheory.le_fejerTrigPoly_of_exists_int_abs_sub_le`, `MeasureTheory.fejerTrigPolyCircle`.
* `MeasureTheory.circular_fejer_concentration_le`,
  `MeasureTheory.circular_fejer_concentration_unitAddCircle_le`.
* `MeasureTheory.esseen_concentration_dirac_witness`,
  `MeasureTheory.fejerKernelReal_half_inv_witness`,
  `MeasureTheory.fejerTrigPoly_zero_witness`,
  `MeasureTheory.circular_fejer_concentration_dirac_witness`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

/-! ### 1. Real Fejér / Dilated Sinc-Squared Kernel -/

section RealFejerKernel

/-- The real Fejér (dilated sinc-squared) kernel `K_T(u) = T * (Real.sinc (π T u))^2`. -/
@[pp_nodot]
def fejerKernelReal (T u : ℝ) : ℝ :=
  T * (Real.sinc (Real.pi * T * u)) ^ 2

/-- Definitional unfolding of `MeasureTheory.fejerKernelReal`. -/
theorem fejerKernelReal_def (T u : ℝ) :
    fejerKernelReal T u = T * (Real.sinc (Real.pi * T * u)) ^ 2 := by rfl

/-- Evaluation of `MeasureTheory.fejerKernelReal` at `u = 0`. -/
@[simp, grind =]
theorem fejerKernelReal_zero (T : ℝ) : fejerKernelReal T 0 = T := by
  simp [fejerKernelReal]

/-- Evenness of `MeasureTheory.fejerKernelReal` in the spatial variable. -/
@[simp, grind =]
theorem fejerKernelReal_neg (T u : ℝ) : fejerKernelReal T (-u) = fejerKernelReal T u := by
  simp [fejerKernelReal, mul_neg]

/-- Explicit sine-quotient formula for `MeasureTheory.fejerKernelReal` away from `0`. -/
theorem fejerKernelReal_of_ne_zero {T u : ℝ} (hT : T ≠ 0) (hu : u ≠ 0) :
    fejerKernelReal T u =
      ((Real.sin (Real.pi * T * u)) / (Real.pi * T * u)) ^ 2 * T := by
  have harg : Real.pi * T * u ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hT) hu
  rw [fejerKernelReal_def, Real.sinc_of_ne_zero harg, mul_comm]

/-- Piecewise expression for `MeasureTheory.fejerKernelReal` matching the classical
`if u = 0 then T else (sin (π T u) / (π T u)) ^ 2 * T` formula. -/
theorem fejerKernelReal_eq_ite (T u : ℝ) :
    fejerKernelReal T u =
      if u = 0 then T
      else ((Real.sin (Real.pi * T * u)) / (Real.pi * T * u)) ^ 2 * T := by
  by_cases hu : u = 0
  · subst hu; simp
  · simp only [hu, ↓reduceIte]
    by_cases hT : T = 0
    · subst hT; simp [fejerKernelReal_def]
    · exact fejerKernelReal_of_ne_zero hT hu

/-- Nonnegativity of `MeasureTheory.fejerKernelReal` for `0 ≤ T`. -/
theorem fejerKernelReal_nonneg {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : 0 ≤ fejerKernelReal T u := by
  rw [fejerKernelReal_def]
  positivity

/-- Uniform upper bound `fejerKernelReal T u ≤ T` for `0 ≤ T`. -/
theorem fejerKernelReal_le {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : fejerKernelReal T u ≤ T := by
  rw [fejerKernelReal_def]
  have hsq : (Real.sinc (Real.pi * T * u)) ^ 2 ≤ 1 := by
    have h1 : |Real.sinc (Real.pi * T * u)| ≤ 1 := Real.abs_sinc_le_one _
    nlinarith [abs_le.mp h1]
  nlinarith

/-- Continuity of `u ↦ fejerKernelReal T u` on `ℝ`. -/
@[fun_prop]
theorem continuous_fejerKernelReal (T : ℝ) : Continuous (fejerKernelReal T) := by
  rw [show fejerKernelReal T = fun u ↦ T * (Real.sinc (Real.pi * T * u)) ^ 2 from
    funext (fejerKernelReal_def T)]
  exact continuous_const.mul
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)

private lemma two_div_pi_le_sinc {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    2 / Real.pi ≤ Real.sinc x := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [Real.sinc_zero, div_le_one Real.pi_pos]
    linarith [Real.two_le_pi]
  · have hsinc_pos : 0 < Real.sinc x :=
      Real.sinc_pos (hx.trans_lt (half_lt_self Real.pi_pos))
    have hmul := Real.mul_abs_le_abs_sin hx
    have hdiv : 2 / Real.pi ≤ |Real.sin x| / |x| := by
      rw [le_div_iff₀ (abs_pos.mpr hx0)]
      exact hmul
    rw [← abs_div, ← Real.sinc_of_ne_zero hx0, abs_of_pos hsinc_pos] at hdiv
    exact hdiv

/-- Jordan-inequality lower bound: for `0 < T` and `|u| ≤ 1 / (2 * T)`,
`(2 / Real.pi) ^ 2 * T ≤ fejerKernelReal T u`. -/
theorem le_fejerKernelReal_of_abs_le {T u : ℝ} (hT : 0 < T) (hu : |u| ≤ 1 / (2 * T)) :
    (2 / Real.pi) ^ 2 * T ≤ fejerKernelReal T u := by
  have harg : |Real.pi * T * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos hT)]
    calc
      Real.pi * T * |u| ≤ Real.pi * T * (1 / (2 * T)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = Real.pi / 2 := by field_simp [hT.ne']
  have hsinc : 2 / Real.pi ≤ Real.sinc (Real.pi * T * u) := two_div_pi_le_sinc harg
  have hsq : (2 / Real.pi) ^ 2 ≤ (Real.sinc (Real.pi * T * u)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsinc 2
  rw [fejerKernelReal_def, mul_comm ((2 / Real.pi) ^ 2) T]
  exact mul_le_mul_of_nonneg_left hsq hT.le

private lemma intervalIntegral_one_add_div_mul_cexp {T : ℝ} (hT : 0 < T) {α : ℂ} (hα : α ≠ 0) :
    ∫ ξ in (-T)..0, ((1 + ξ / T : ℝ) : ℂ) * Complex.exp (α * (ξ : ℂ)) =
      1 / α + (Complex.exp (-α * (T : ℂ)) - 1) / ((T : ℂ) * α ^ 2) := by
  let F : ℝ → ℂ := fun ξ ↦
    (((1 + ξ / T : ℝ) : ℂ) / α - 1 / ((T : ℂ) * α ^ 2)) * Complex.exp (α * (ξ : ℂ))
  have hderiv : ∀ ξ ∈ Set.uIcc (-T) 0,
      HasDerivAt F (((1 + ξ / T : ℝ) : ℂ) * Complex.exp (α * (ξ : ℂ))) ξ := by
    intro ξ _
    have hA : HasDerivAt (fun t : ℝ ↦ ((1 + t / T : ℝ) : ℂ) / α - 1 / ((T : ℂ) * α ^ 2))
        (1 / ((T : ℂ) * α)) ξ := by
      have ht : HasDerivAt (fun t : ℝ ↦ ((1 + t / T : ℝ) : ℂ)) (1 / (T : ℂ)) ξ := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / T) (1 / T) ξ := by
          simpa using ((hasDerivAt_id ξ).div_const T).const_add (1 : ℝ)
        simpa [Complex.ofReal_div] using hlin.ofReal_comp
      convert (ht.div_const α).sub_const (1 / ((T : ℂ) * α ^ 2)) using 1
      field_simp [hT.ne', hα]
    have hE : HasDerivAt (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (ξ : ℂ)) * α) ξ := by
      have harg : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ)) α ξ := by
        simpa using (hasDerivAt_id ξ).ofReal_comp.const_mul α
      exact (Complex.hasDerivAt_exp (α * (ξ : ℂ))).comp ξ harg
    convert hA.mul hE using 1
    field_simp [hT.ne', hα]
    ring
  have hint : IntervalIntegrable
      (fun ξ : ℝ ↦ ((1 + ξ / T : ℝ) : ℂ) * Complex.exp (α * (ξ : ℂ))) volume (-T) 0 := by
    refine Continuous.intervalIntegrable ?_ (-T) 0
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  simp only [F, Complex.ofReal_zero, zero_div, add_zero, Complex.ofReal_one, mul_zero,
    Complex.exp_zero, mul_one, Complex.ofReal_neg, neg_div, mul_neg]
  field_simp [hT_ne, hα]
  push_cast
  ring

private lemma intervalIntegral_one_sub_div_mul_cexp {T : ℝ} (hT : 0 < T) {α : ℂ} (hα : α ≠ 0) :
    ∫ ξ in (0 : ℝ)..T, ((1 - ξ / T : ℝ) : ℂ) * Complex.exp (α * (ξ : ℂ)) =
      (Complex.exp (α * (T : ℂ)) - 1) / ((T : ℂ) * α ^ 2) - 1 / α := by
  let F : ℝ → ℂ := fun ξ ↦
    (((1 - ξ / T : ℝ) : ℂ) / α + 1 / ((T : ℂ) * α ^ 2)) * Complex.exp (α * (ξ : ℂ))
  have hderiv : ∀ ξ ∈ Set.uIcc 0 T,
      HasDerivAt F (((1 - ξ / T : ℝ) : ℂ) * Complex.exp (α * (ξ : ℂ))) ξ := by
    intro ξ _
    have hA : HasDerivAt (fun t : ℝ ↦ ((1 - t / T : ℝ) : ℂ) / α + 1 / ((T : ℂ) * α ^ 2))
        (-1 / ((T : ℂ) * α)) ξ := by
      have ht : HasDerivAt (fun t : ℝ ↦ ((1 - t / T : ℝ) : ℂ)) ((-T⁻¹ : ℝ) : ℂ) ξ := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t / T) (-T⁻¹) ξ := by
          simpa using ((hasDerivAt_id ξ).div_const T).const_sub (1 : ℝ)
        exact hlin.ofReal_comp
      convert (ht.div_const α).add_const (1 / ((T : ℂ) * α ^ 2)) using 1
      push_cast
      field_simp [hT.ne', hα]
    have hE : HasDerivAt (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (ξ : ℂ)) * α) ξ := by
      have harg : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ)) α ξ := by
        simpa using (hasDerivAt_id ξ).ofReal_comp.const_mul α
      exact (Complex.hasDerivAt_exp (α * (ξ : ℂ))).comp ξ harg
    convert hA.mul hE using 1
    field_simp [hT.ne', hα]
    ring
  have hint : IntervalIntegrable
      (fun ξ : ℝ ↦ ((1 - ξ / T : ℝ) : ℂ) * Complex.exp (α * (ξ : ℂ))) volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  simp only [F, Complex.ofReal_zero, zero_div, sub_zero, Complex.ofReal_one, mul_zero,
    Complex.exp_zero, mul_one]
  field_simp [hT_ne, hα]
  push_cast
  ring

/-- **Fourier inversion representation of `MeasureTheory.fejerKernelReal`** (complex-valued
integral form): for `0 < T` and every `u : ℝ`,
`(fejerKernelReal T u : ℂ) = ∫ ξ in Set.Icc (-T) T, max (1 - |ξ| / T) 0 * exp (2π i ξ u)`. -/
theorem fejerKernelReal_eq_integral_complex {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (fejerKernelReal T u : ℂ) =
      ∫ ξ in Set.Icc (-T) T,
        ((max (1 - |ξ| / T) 0 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)) := by
  let g : ℝ → ℂ := fun ξ ↦
    ((max (1 - |ξ| / T) 0 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hsplit : ∫ ξ in (-T)..T, g ξ = (∫ ξ in (-T)..0, g ξ) + ∫ ξ in (0 : ℝ)..T, g ξ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-T) 0) (hg_cont.intervalIntegrable 0 T)).symm
  rw [hsplit]
  have hleft : ∫ ξ in (-T)..0, g ξ =
      ∫ ξ in (-T)..0, ((1 + ξ / T : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le (by linarith : -T ≤ 0)] at hξ
    have hξ0 : ξ ≤ 0 := hξ.2
    have hTξ : -T ≤ ξ := hξ.1
    have hmax : max (1 - |ξ| / T) 0 = 1 + ξ / T := by
      rw [abs_of_nonpos hξ0, neg_div, sub_neg_eq_add, max_eq_left]
      have : -1 ≤ ξ / T := by rw [le_div_iff₀ hT]; linarith
      linarith
    simp only [g, hmax]
    congr 2; ring
  have hright : ∫ ξ in (0 : ℝ)..T, g ξ =
      ∫ ξ in (0 : ℝ)..T, ((1 - ξ / T : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le hT.le] at hξ
    have h0ξ : 0 ≤ ξ := hξ.1
    have hξT : ξ ≤ T := hξ.2
    have hmax : max (1 - |ξ| / T) 0 = 1 - ξ / T := by
      rw [abs_of_nonneg h0ξ, max_eq_left]
      have : ξ / T ≤ 1 := by rw [div_le_one hT]; exact hξT
      linarith
    simp only [g, hmax]
    congr 2; ring
  rw [hleft, hright]
  by_cases hu : u = 0
  · subst hu
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have hl : ∫ ξ in (-T)..0, ((1 + ξ / T : ℝ) : ℂ) = ((T / 2 : ℝ) : ℂ) := by
      let F : ℝ → ℂ := fun ξ ↦ ((ξ + ξ ^ 2 / (2 * T) : ℝ) : ℂ)
      have hderiv : ∀ ξ ∈ Set.uIcc (-T) 0, HasDerivAt F ((1 + ξ / T : ℝ) : ℂ) ξ := by
        intro ξ _
        have hlin : HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / (2 * T)) (1 + ξ / T) ξ := by
          have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 ξ := hasDerivAt_id ξ
          have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * T)) (ξ / T) ξ := by
            convert ((hasDerivAt_pow 2 ξ).div_const (2 * T)) using 1
            field_simp [hT.ne']; ring
          exact h1.add h2
        exact hlin.ofReal_comp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) (-T) 0)]
      simp only [F]
      rw [← Complex.ofReal_sub]
      congr 1; field_simp [hT.ne']; ring
    have hr : ∫ ξ in (0 : ℝ)..T, ((1 - ξ / T : ℝ) : ℂ) = ((T / 2 : ℝ) : ℂ) := by
      let F : ℝ → ℂ := fun ξ ↦ ((ξ - ξ ^ 2 / (2 * T) : ℝ) : ℂ)
      have hderiv : ∀ ξ ∈ Set.uIcc 0 T, HasDerivAt F ((1 - ξ / T : ℝ) : ℂ) ξ := by
        intro ξ _
        have hlin : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / (2 * T)) (1 - ξ / T) ξ := by
          have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 ξ := hasDerivAt_id ξ
          have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * T)) (ξ / T) ξ := by
            convert ((hasDerivAt_pow 2 ξ).div_const (2 * T)) using 1
            field_simp [hT.ne']; ring
          exact h1.sub h2
        exact hlin.ofReal_comp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 T)]
      simp only [F]
      rw [← Complex.ofReal_sub]
      congr 1; field_simp [hT.ne']; ring
    rw [hl, hr, ← Complex.ofReal_add, fejerKernelReal_zero]
    congr 1; ring
  · let α : ℂ := 2 * Real.pi * Complex.I * (u : ℂ)
    have hα : α ≠ 0 := by
      simp [α, Real.pi_ne_zero, Complex.I_ne_zero, hu]
    have hsplit_eq : (∫ ξ in (-T)..0, ((1 + ξ / T : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))) +
        ∫ ξ in (0 : ℝ)..T, ((1 - ξ / T : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) =
        (∫ ξ in (-T)..0, ((1 + ξ / T : ℝ) : ℂ) * Complex.exp (α * (ξ : ℂ))) +
        ∫ ξ in (0 : ℝ)..T, ((1 - ξ / T : ℝ) : ℂ) * Complex.exp (α * (ξ : ℂ)) := rfl
    rw [hsplit_eq, intervalIntegral_one_add_div_mul_cexp hT hα,
      intervalIntegral_one_sub_div_mul_cexp hT hα, fejerKernelReal_of_ne_zero hT.ne' hu]
    have hα_sq : α ^ 2 = -((4 * Real.pi ^ 2 * u ^ 2 : ℝ) : ℂ) := by
      simp only [α]
      push_cast
      calc
        (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ 2 =
            4 * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = -(4 * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 2) := by
            rw [Complex.I_sq]; ring
    have hexp_sum : Complex.exp (α * (T : ℂ)) + Complex.exp (-α * (T : ℂ)) - 2 =
        ((-4 * Real.sin (Real.pi * T * u) ^ 2 : ℝ) : ℂ) := by
      have harg1 : α * (T : ℂ) = ((2 * (Real.pi * T * u) : ℝ) : ℂ) * Complex.I := by
        simp only [α]; push_cast; ring
      have harg2 : -α * (T : ℂ) = ((-(2 * (Real.pi * T * u)) : ℝ) : ℂ) * Complex.I := by
        simp only [α]; push_cast; ring
      rw [harg1, harg2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      have hreal : 2 * Real.cos (2 * (Real.pi * T * u)) - 2 =
          -4 * Real.sin (Real.pi * T * u) ^ 2 := by
        rw [Real.cos_two_mul, Real.cos_sq']; ring
      have hneg : Real.cos (-(2 * (Real.pi * T * u))) = Real.cos (2 * (Real.pi * T * u)) :=
        Real.cos_neg _
      have hnegs : Real.sin (-(2 * (Real.pi * T * u))) = -Real.sin (2 * (Real.pi * T * u)) :=
        Real.sin_neg _
      rw [hneg, hnegs]
      calc
        (Real.cos (2 * (Real.pi * T * u)) : ℂ) +
            (Real.sin (2 * (Real.pi * T * u)) : ℂ) * Complex.I +
            ((Real.cos (2 * (Real.pi * T * u)) : ℂ) +
              ((-Real.sin (2 * (Real.pi * T * u)) : ℝ) : ℂ) * Complex.I) - 2 =
            ((2 * Real.cos (2 * (Real.pi * T * u)) - 2 : ℝ) : ℂ) := by push_cast; ring
        _ = ((-4 * Real.sin (Real.pi * T * u) ^ 2 : ℝ) : ℂ) := by rw [hreal]
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hdenom_ne : (T : ℂ) * α ^ 2 ≠ 0 := mul_ne_zero hT_ne (pow_ne_zero 2 hα)
    calc
      (((Real.sin (Real.pi * T * u) / (Real.pi * T * u)) ^ 2 * T : ℝ) : ℂ)
        = ((-4 * Real.sin (Real.pi * T * u) ^ 2 : ℝ) : ℂ) /
            (-((T : ℂ) * ((4 * Real.pi ^ 2 * u ^ 2 : ℝ) : ℂ))) := by
        push_cast
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
        field_simp [hT_ne, hpi_ne, hu_ne]
      _ = (Complex.exp (α * (T : ℂ)) + Complex.exp (-α * (T : ℂ)) - 2) /
            ((T : ℂ) * α ^ 2) := by
        rw [hexp_sum, hα_sq]; ring
      _ = 1 / α + (Complex.exp (-α * (T : ℂ)) - 1) / ((T : ℂ) * α ^ 2) +
          ((Complex.exp (α * (T : ℂ)) - 1) / ((T : ℂ) * α ^ 2) - 1 / α) := by
        field_simp [hdenom_ne, hα]; ring

/-- **Real-part Fourier inversion representation of `MeasureTheory.fejerKernelReal`**:
for `0 < T` and `u : ℝ`,
`fejerKernelReal T u = ∫ ξ in Set.Icc (-T) T, max (1 - |ξ| / T) 0 * (exp (2π i ξ u)).re`. -/
theorem fejerKernelReal_eq_integral_re {T : ℝ} (hT : 0 < T) (u : ℝ) :
    fejerKernelReal T u =
      ∫ ξ in Set.Icc (-T) T,
        max (1 - |ξ| / T) 0 *
          (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))).re := by
  have hre := congrArg Complex.re (fejerKernelReal_eq_integral_complex hT u)
  rw [Complex.ofReal_re] at hre
  have hint : IntegrableOn (fun ξ : ℝ ↦
      ((max (1 - |ξ| / T) 0 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))) (Set.Icc (-T) T) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact Continuous.continuousOn (by fun_prop)
  rw [hre]
  change Complex.reCLM _ = _
  rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp [Complex.reCLM_apply]

end RealFejerKernel

/-! ### 2. Esseen's Concentration Inequality on `ℝ` -/

section EsseenReal

private lemma continuous_charFunReal (σ : Measure ℝ) [IsFiniteMeasure σ] :
    Continuous fun ξ : ℝ ↦
      ∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) ∂σ := by
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro ξ
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  · intro ξ
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ) =
        ((-2 * Real.pi * ξ * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  · exact integrable_const (1 : ℝ)
  · exact Filter.Eventually.of_forall fun y ↦ by fun_prop

/-- **Esseen's concentration inequality on `ℝ`**: for any finite Borel measure `σ` on `ℝ`,
`T > 0`, and center `x₀ : ℝ`,
`σ.real (Metric.closedBall x₀ (1 / (2 * T))) ≤
  (Real.pi ^ 2 / (4 * T)) * ∫ ξ in Set.Icc (-T) T, ‖∫ y : ℝ, exp (-2π i ξ y) ∂σ‖`. -/
theorem esseen_concentration_closedBall (σ : Measure ℝ) [IsFiniteMeasure σ]
    {T : ℝ} (hT : 0 < T) (x₀ : ℝ) :
    σ.real (Metric.closedBall x₀ (1 / (2 * T))) ≤
      (Real.pi ^ 2 / (4 * T)) *
        ∫ ξ in Set.Icc (-T) T,
          ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) ∂σ‖ := by
  let B : Set ℝ := Metric.closedBall x₀ (1 / (2 * T))
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hK_cont : Continuous (fun y : ℝ ↦ fejerKernelReal T (x₀ - y)) :=
    (continuous_fejerKernelReal T).comp (continuous_const.sub continuous_id)
  have hK_bd : ∀ y : ℝ, ‖fejerKernelReal T (x₀ - y)‖ ≤ T := fun y ↦ by
    rw [Real.norm_of_nonneg (fejerKernelReal_nonneg hT.le _)]
    exact fejerKernelReal_le hT.le _
  have hK_int : Integrable (fun y : ℝ ↦ fejerKernelReal T (x₀ - y)) σ :=
    Integrable.of_bound hK_cont.aestronglyMeasurable T (Filter.Eventually.of_forall hK_bd)
  have hlow : ((2 / Real.pi) ^ 2 * T) * σ.real B ≤
      ∫ y : ℝ, fejerKernelReal T (x₀ - y) ∂σ := by
    have h_ind : ∫ y : ℝ, B.indicator (fun _ ↦ (2 / Real.pi) ^ 2 * T) y ∂σ =
        ((2 / Real.pi) ^ 2 * T) * σ.real B := by
      rw [MeasureTheory.integral_indicator hB_meas, MeasureTheory.integral_const,
        Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm, Measure.real_def]
    rw [← h_ind]
    refine MeasureTheory.integral_mono
      (Integrable.indicator (integrable_const _) hB_meas) hK_int fun y ↦ ?_
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      have hdist : |x₀ - y| ≤ 1 / (2 * T) := by
        simpa [B, Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] using hy
      exact le_fejerKernelReal_of_abs_le hT hdist
    · rw [Set.indicator_of_notMem hy]
      exact fejerKernelReal_nonneg hT.le _
  let μT : Measure ℝ := volume.restrict (Set.Icc (-T) T)
  have instFiniteIcc : IsFiniteMeasure μT :=
    ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩
  let g : ℝ → ℝ → ℂ := fun y ξ ↦
    ((max (1 - |ξ| / T) 0 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * ((x₀ - y : ℝ) : ℂ))
  have hg_cont : Continuous (Function.uncurry g) := by
    change Continuous fun p : ℝ × ℝ ↦
      ((max (1 - |p.2| / T) 0 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * ((x₀ - p.1 : ℝ) : ℂ))
    fun_prop
  have hg_bd : ∀ p : ℝ × ℝ, ‖Function.uncurry g p‖ ≤ 1 := by
    rintro ⟨y, ξ⟩
    dsimp [g]
    have hmax_nonneg : 0 ≤ max (1 - |ξ| / T) 0 := le_max_right _ _
    have hmax_le : max (1 - |ξ| / T) 0 ≤ 1 := by
      refine max_le ?_ zero_le_one
      have : 0 ≤ |ξ| / T := div_nonneg (abs_nonneg ξ) hT.le
      linarith
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((x₀ - y : ℝ) : ℂ) =
        ((2 * Real.pi * ξ * (x₀ - y) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmax_nonneg, harg,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hmax_le
  have hg_prod : Integrable (Function.uncurry g) (σ.prod μT) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bd)
  have hrepr : ((∫ y : ℝ, fejerKernelReal T (x₀ - y) ∂σ : ℝ) : ℂ) =
      ∫ y : ℝ, ∫ ξ : ℝ, g y ξ ∂μT ∂σ := by
    rw [← integral_complex_ofReal]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    exact fejerKernelReal_eq_integral_complex hT (x₀ - y)
  have hswap : ∫ y : ℝ, ∫ ξ : ℝ, g y ξ ∂μT ∂σ = ∫ ξ : ℝ, ∫ y : ℝ, g y ξ ∂σ ∂μT :=
    MeasureTheory.integral_integral_swap hg_prod
  have hfactor : ∀ ξ : ℝ, ∫ y : ℝ, g y ξ ∂σ =
      (((max (1 - |ξ| / T) 0 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x₀ : ℂ))) *
        ∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) ∂σ := by
    intro ξ
    have heq : (fun y : ℝ ↦ g y ξ) = fun y : ℝ ↦
        (((max (1 - |ξ| / T) 0 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x₀ : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) := by
      ext y
      dsimp [g]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((x₀ - y : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x₀ : ℂ) +
            (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ)) := by
        push_cast; ring
      rw [harg, Complex.exp_add, ← mul_assoc]
    rw [heq, MeasureTheory.integral_const_mul]
  have hnorm_rhs_int : Integrable (fun ξ : ℝ ↦
      ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) ∂σ‖) μT :=
    ((continuous_norm.comp (continuous_charFunReal σ)).continuousOn.integrableOn_Icc)
  have hup : ∫ y : ℝ, fejerKernelReal T (x₀ - y) ∂σ ≤
      ∫ ξ in Set.Icc (-T) T,
        ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) ∂σ‖ := by
    have hnonneg : 0 ≤ ∫ y : ℝ, fejerKernelReal T (x₀ - y) ∂σ :=
      MeasureTheory.integral_nonneg fun y ↦ fejerKernelReal_nonneg hT.le _
    calc
      ∫ y : ℝ, fejerKernelReal T (x₀ - y) ∂σ =
          ‖((∫ y : ℝ, fejerKernelReal T (x₀ - y) ∂σ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ = ‖∫ ξ : ℝ, ∫ y : ℝ, g y ξ ∂σ ∂μT‖ := by rw [hrepr, hswap]
      _ ≤ ∫ ξ : ℝ, ‖∫ y : ℝ, g y ξ ∂σ‖ ∂μT := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ,
          ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) ∂σ‖ ∂μT := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hnorm_rhs_int (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [hfactor ξ, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_max_right _ _)]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x₀ : ℂ) =
            ((2 * Real.pi * ξ * x₀ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hmax_le : max (1 - |ξ| / T) 0 ≤ 1 := by
          refine max_le ?_ zero_le_one
          have : 0 ≤ |ξ| / T := div_nonneg (abs_nonneg ξ) hT.le
          linarith
        exact mul_le_of_le_one_left (norm_nonneg _) hmax_le
  have hconst_pos : 0 < (2 / Real.pi) ^ 2 * T := by positivity
  calc
    σ.real B = ((2 / Real.pi) ^ 2 * T)⁻¹ * (((2 / Real.pi) ^ 2 * T) * σ.real B) := by
      field_simp [hconst_pos.ne']
    _ ≤ ((2 / Real.pi) ^ 2 * T)⁻¹ * ∫ y : ℝ, fejerKernelReal T (x₀ - y) ∂σ :=
      mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hconst_pos.le)
    _ ≤ ((2 / Real.pi) ^ 2 * T)⁻¹ * ∫ ξ in Set.Icc (-T) T,
          ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) ∂σ‖ :=
      mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hconst_pos.le)
    _ = (Real.pi ^ 2 / (4 * T)) * ∫ ξ in Set.Icc (-T) T,
          ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) ∂σ‖ := by
      congr 1; field_simp [Real.pi_ne_zero, hT.ne']; ring

end EsseenReal

/-! ### 3. Circular / Torus Fejér Trigonometric Polynomial and Concentration Bounds -/

section CircularFejer

/-- The circular Fejér trigonometric polynomial of order `N`:
`fejerTrigPoly N θ = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 - |k| / (N + 1)) * Re(exp (2π i k θ))`. -/
@[pp_nodot]
def fejerTrigPoly (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    (1 - |(k : ℝ)| / (N + 1 : ℝ)) *
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ))).re

/-- Definitional unfolding of `MeasureTheory.fejerTrigPoly`. -/
theorem fejerTrigPoly_def (N : ℕ) (θ : ℝ) :
    fejerTrigPoly N θ =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (1 - |(k : ℝ)| / (N + 1 : ℝ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ))).re := by rfl

/-- Sum-of-exponentials square representation of `MeasureTheory.fejerTrigPoly`:
`fejerTrigPoly N θ = (N + 1)⁻¹ * ‖∑ j ∈ Finset.range (N + 1), exp (2π i j θ)‖ ^ 2`. -/
theorem fejerTrigPoly_eq_norm_sq_sum (N : ℕ) (θ : ℝ) :
    fejerTrigPoly N θ =
      (N + 1 : ℝ)⁻¹ *
        ‖∑ j ∈ Finset.range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (θ : ℂ))‖ ^ 2 := by
  let S : ℂ := ∑ j ∈ Finset.range (N + 1),
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (θ : ℂ))
  have hnormSq : ((‖S‖ : ℂ) ^ 2) = S * starRingEnd ℂ S := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hconj : starRingEnd ℂ S =
      ∑ l ∈ Finset.range (N + 1),
        Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (θ : ℂ))) := by
    simp only [S, map_sum, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun l _ ↦ congrArg Complex.exp ?_
    simp [Complex.conj_ofReal, map_ofNat]
  have hdouble : Complex.ofReal (N + 1 : ℝ)⁻¹ * (S * starRingEnd ℂ S) =
      Complex.ofReal (N + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - l : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [hconj, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hgroup : ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - l : ℤ) : ℂ) * (θ : ℂ)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (((N + 1 - k.natAbs : ℕ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))) := by
    have hmap : ∀ j ∈ Finset.range (N + 1), ∀ l ∈ Finset.range (N + 1),
        (j : ℤ) - (l : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := by
      intro j hj l hl
      rw [Finset.mem_range] at hj hl
      rw [Finset.mem_Icc]
      omega
    rw [← Finset.sum_product']
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.range (N + 1) ×ˢ Finset.range (N + 1))
      (t := Finset.Icc (-(N : ℤ)) N)
      (g := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ))
      (f := fun p : ℕ × ℕ ↦
        Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
      (fun p hp ↦ hmap p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hcongr : ∑ x ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
        Complex.exp (2 * Real.pi * Complex.I * (((x.1 : ℤ) - (x.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
        ∑ _x ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)).card = N + 1 - k.natAbs := by
      by_cases hk0 : 0 ≤ k
      · trans (Finset.Ico k.natAbs (N + 1)).card
        · refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            rw [Finset.mem_Ico]
            omega
          · intro p hp q hq heq
            simp only [Finset.mem_filter] at hp hq
            ext <;> [exact heq; omega]
          · intro a ha
            rw [Finset.mem_Ico] at ha
            refine ⟨(a, a - k.natAbs), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
        · simp
      · trans (Finset.Ico 0 (N + 1 - k.natAbs)).card
        · refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            rw [Finset.mem_Ico]
            omega
          · intro p hp q hq heq
            simp only [Finset.mem_filter] at hp hq
            ext <;> [exact heq; omega]
          · intro a ha
            rw [Finset.mem_Ico] at ha
            refine ⟨(a, a + k.natAbs), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
        · simp
    rw [hcard]
  have hre := congrArg Complex.re
    (((congrArg (Complex.ofReal (N + 1 : ℝ)⁻¹ * ·) hnormSq).trans hdouble).trans (by rw [hgroup]))
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  rw [hre, fejerTrigPoly_def, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hkle : k.natAbs ≤ N := by omega
  have hcoef : (N + 1 : ℝ)⁻¹ * ((N + 1 - k.natAbs : ℕ) : ℝ) = 1 - |(k : ℝ)| / (N + 1 : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
    field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
  rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hcoef,
    Complex.re_ofReal_mul]
  congr 2

/-- Nonnegativity `0 ≤ fejerTrigPoly N θ` for all `N : ℕ` and `θ : ℝ`. -/
theorem fejerTrigPoly_nonneg (N : ℕ) (θ : ℝ) : 0 ≤ fejerTrigPoly N θ := by
  rw [fejerTrigPoly_eq_norm_sq_sum]
  positivity

/-- Value of `MeasureTheory.fejerTrigPoly` at `0`: `fejerTrigPoly N 0 = N + 1`. -/
@[simp, grind =]
theorem fejerTrigPoly_zero (N : ℕ) : fejerTrigPoly N 0 = (N : ℝ) + 1 := by
  rw [fejerTrigPoly_eq_norm_sq_sum]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  push_cast
  field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]

/-- Evenness of `MeasureTheory.fejerTrigPoly` in `θ`. -/
@[simp, grind =]
theorem fejerTrigPoly_neg (N : ℕ) (θ : ℝ) : fejerTrigPoly N (-θ) = fejerTrigPoly N θ := by
  rw [fejerTrigPoly_def, fejerTrigPoly_def]
  refine Finset.sum_nbij (fun k ↦ -k) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨-k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), neg_neg k⟩
  · intro k _
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) * ((-θ : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℝ) * (θ : ℂ) := by push_cast; ring
    rw [harg]
    simp

/-- `1`-periodicity of `MeasureTheory.fejerTrigPoly` under integer shifts. -/
theorem fejerTrigPoly_add_int (N : ℕ) (θ : ℝ) (m : ℤ) :
    fejerTrigPoly N (θ + m) = fejerTrigPoly N θ := by
  rw [fejerTrigPoly_def, fejerTrigPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) * ((θ + m : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) * (θ : ℂ) +
        ((k * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Continuity of `θ ↦ fejerTrigPoly N θ` on `ℝ`. -/
@[fun_prop]
theorem continuous_fejerTrigPoly (N : ℕ) : Continuous (fejerTrigPoly N) := by
  rw [show fejerTrigPoly N = fun θ : ℝ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (1 - |(k : ℝ)| / (N + 1 : ℝ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ))).re from
    funext (fejerTrigPoly_def N)]
  fun_prop

/-- Uniform upper bound `fejerTrigPoly N θ ≤ N + 1`. -/
theorem fejerTrigPoly_le (N : ℕ) (θ : ℝ) : fejerTrigPoly N θ ≤ (N : ℝ) + 1 := by
  rw [fejerTrigPoly_def]
  calc
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (1 - |(k : ℝ)| / (N + 1 : ℝ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ))).re
      ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 - |(k : ℝ)| / (N + 1 : ℝ)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk_abs : |(k : ℝ)| ≤ N := abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      have hwt : 0 ≤ 1 - |(k : ℝ)| / (N + 1 : ℝ) := by
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have hre : (Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ))).re ≤ 1 := by
        have harg : 2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ) =
            ((2 * Real.pi * k * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re]
        exact Real.cos_le_one _
      exact mul_le_of_le_one_right hwt hre
    _ = (N : ℝ) + 1 := by
      have hre_zero := fejerTrigPoly_zero N
      rw [fejerTrigPoly_def] at hre_zero
      simpa using hre_zero

private lemma norm_cexp_two_mul_pi_I_sub_one_sq (α : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) - 1‖ ^ 2 =
      4 * Real.sin (Real.pi * α) ^ 2 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) =
      ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    zero_add, Complex.one_im, sub_zero]
  rw [show 2 * Real.pi * α = 2 * (Real.pi * α) by ring, Real.cos_two_mul', Real.sin_two_mul]
  linear_combination
    (Real.cos (Real.pi * α) ^ 2 + Real.sin (Real.pi * α) ^ 2 - 1) *
      Real.cos_sq_add_sin_sq (Real.pi * α)

/-- Exact closed form of `MeasureTheory.fejerTrigPoly` away from `sin (π θ) = 0`:
`fejerTrigPoly N θ = (N + 1)⁻¹ * (sin ((N + 1) π θ) / sin (π θ)) ^ 2`. -/
theorem fejerTrigPoly_eq_sin_div_sq {N : ℕ} {θ : ℝ} (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    fejerTrigPoly N θ =
      (N + 1 : ℝ)⁻¹ * (Real.sin ((N + 1 : ℝ) * Real.pi * θ) / Real.sin (Real.pi * θ)) ^ 2 := by
  rw [fejerTrigPoly_eq_norm_sq_sum]
  congr 1
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  have hsum_pow : (∑ j ∈ Finset.range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (θ : ℂ))) =
      ∑ j ∈ Finset.range (N + 1), z ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [z, ← Complex.exp_nat_mul]
    congr 1; ring
  have hgeom := geom_sum_mul z (N + 1)
  have hnorm_mul : ‖∑ j ∈ Finset.range (N + 1), z ^ j‖ ^ 2 * ‖z - 1‖ ^ 2 =
      ‖z ^ (N + 1) - 1‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, hgeom]
  have hz1 : ‖z - 1‖ ^ 2 = 4 * Real.sin (Real.pi * θ) ^ 2 :=
    norm_cexp_two_mul_pi_I_sub_one_sq θ
  have hzN : ‖z ^ (N + 1) - 1‖ ^ 2 = 4 * Real.sin ((N + 1 : ℝ) * Real.pi * θ) ^ 2 := by
    have hzpow : z ^ (N + 1) =
        Complex.exp (2 * Real.pi * Complex.I * (((N + 1 : ℝ) * θ : ℝ) : ℂ)) := by
      simp only [z, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hzpow, norm_cexp_two_mul_pi_I_sub_one_sq, show Real.pi * ((N + 1 : ℝ) * θ) =
      (N + 1 : ℝ) * Real.pi * θ by ring]
  have hden_ne : 4 * Real.sin (Real.pi * θ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin)
  rw [hsum_pow]
  rw [hz1, hzN] at hnorm_mul
  apply mul_right_cancel₀ hden_ne
  rw [hnorm_mul]
  field_simp [hsin]

/-- Exact value of `MeasureTheory.fejerTrigPoly` when `sin (π θ) = 0`: `fejerTrigPoly N θ = N + 1`.
-/
theorem fejerTrigPoly_of_sin_eq_zero (N : ℕ) {θ : ℝ} (hsin : Real.sin (Real.pi * θ) = 0) :
    fejerTrigPoly N θ = (N : ℝ) + 1 := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  have hθ : θ = m := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    rw [← hm, mul_comm]
  rw [hθ, show (m : ℝ) = 0 + (m : ℤ) by ring, fejerTrigPoly_add_int, fejerTrigPoly_zero]

/-- Complete piecewise closed form of `MeasureTheory.fejerTrigPoly`. -/
theorem fejerTrigPoly_eq_ite (N : ℕ) (θ : ℝ) :
    fejerTrigPoly N θ =
      if Real.sin (Real.pi * θ) = 0 then (N : ℝ) + 1
      else (N + 1 : ℝ)⁻¹ *
        (Real.sin ((N + 1 : ℝ) * Real.pi * θ) / Real.sin (Real.pi * θ)) ^ 2 := by
  by_cases hsin : Real.sin (Real.pi * θ) = 0
  · simp [hsin, fejerTrigPoly_of_sin_eq_zero N hsin]
  · simp [hsin, fejerTrigPoly_eq_sin_div_sq hsin]

/-- Near-integer lower bound for `MeasureTheory.fejerTrigPoly`: if `∃ k : ℤ, |θ - k| ≤
1 / (2 * (N + 1 : ℝ))`, then `(2 / Real.pi) ^ 2 * (N + 1 : ℝ) ≤ fejerTrigPoly N θ`. -/
theorem le_fejerTrigPoly_of_exists_int_abs_sub_le (N : ℕ) {θ : ℝ}
    (hθ : ∃ k : ℤ, |θ - k| ≤ 1 / (2 * (N + 1 : ℝ))) :
    (2 / Real.pi) ^ 2 * (N + 1 : ℝ) ≤ fejerTrigPoly N θ := by
  rcases hθ with ⟨k, hk⟩
  let δ : ℝ := θ - k
  have hδ : |δ| ≤ 1 / (2 * (N + 1 : ℝ)) := hk
  have hper : fejerTrigPoly N θ = fejerTrigPoly N δ := by
    rw [show θ = δ + k by simp [δ], fejerTrigPoly_add_int]
  rw [hper]
  by_cases hδ0 : δ = 0
  · rw [hδ0, fejerTrigPoly_zero]
    have h0 : 0 ≤ 2 / Real.pi := by positivity
    have h2pi : 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; exact Real.two_le_pi
    have hsq : (2 / Real.pi) ^ 2 ≤ 1 := by nlinarith [h0, h2pi]
    nlinarith [(by positivity : 0 ≤ (N : ℝ) + 1)]
  · have hδ_half : |δ| ≤ 1 / 2 := by
      refine hδ.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
      linarith [(by positivity : 0 ≤ (N : ℝ))]
    have hpiδ_pos : 0 < Real.pi * |δ| := mul_pos Real.pi_pos (abs_pos.mpr hδ0)
    have hpiδ_lt : Real.pi * |δ| < Real.pi := by
      have : Real.pi * |δ| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hδ_half]
      linarith [Real.pi_pos]
    have hsin_ne : Real.sin (Real.pi * δ) ≠ 0 := by
      intro h0
      have habs : Real.sin (Real.pi * |δ|) = 0 := by
        rcases le_or_gt 0 δ with hpos | hneg
        · rwa [abs_of_nonneg hpos]
        · rw [abs_of_neg hneg, mul_neg, Real.sin_neg, neg_eq_zero]; exact h0
      exact (Real.sin_pos_of_pos_of_lt_pi hpiδ_pos hpiδ_lt).ne' habs
    rw [fejerTrigPoly_eq_sin_div_sq hsin_ne]
    have harg : |(N + 1 : ℝ) * Real.pi * δ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos Real.pi_pos]
      calc
        (N + 1 : ℝ) * Real.pi * |δ| ≤ (N + 1 : ℝ) * Real.pi * (1 / (2 * (N + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hδ (by positivity)
        _ = Real.pi / 2 := by field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
    have hnum : 2 * (N + 1 : ℝ) * |δ| ≤ |Real.sin ((N + 1 : ℝ) * Real.pi * δ)| := by
      have hj := Real.mul_abs_le_abs_sin harg
      rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos Real.pi_pos] at hj
      calc
        2 * (N + 1 : ℝ) * |δ| = 2 / Real.pi * ((N + 1 : ℝ) * Real.pi * |δ|) := by
          field_simp [Real.pi_ne_zero]
        _ ≤ |Real.sin ((N + 1 : ℝ) * Real.pi * δ)| := hj
    have hden_pos : 0 < |Real.sin (Real.pi * δ)| := abs_pos.mpr hsin_ne
    have hden_le : |Real.sin (Real.pi * δ)| ≤ Real.pi * |δ| := by
      simpa [abs_mul, abs_of_pos Real.pi_pos] using Real.abs_sin_le_abs (x := Real.pi * δ)
    have hratio : (2 / Real.pi) * (N + 1 : ℝ) ≤
        |Real.sin ((N + 1 : ℝ) * Real.pi * δ) / Real.sin (Real.pi * δ)| := by
      rw [abs_div, le_div_iff₀ hden_pos]
      calc
        (2 / Real.pi) * (N + 1 : ℝ) * |Real.sin (Real.pi * δ)|
          ≤ (2 / Real.pi) * (N + 1 : ℝ) * (Real.pi * |δ|) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = 2 * (N + 1 : ℝ) * |δ| := by field_simp [Real.pi_ne_zero]
        _ ≤ |Real.sin ((N + 1 : ℝ) * Real.pi * δ)| := hnum
    have hsq : ((2 / Real.pi) * (N + 1 : ℝ)) ^ 2 ≤
        (Real.sin ((N + 1 : ℝ) * Real.pi * δ) / Real.sin (Real.pi * δ)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hratio 2
    have hN1 : (0 : ℝ) < N + 1 := by positivity
    calc
      (2 / Real.pi) ^ 2 * (N + 1 : ℝ) = (N + 1 : ℝ)⁻¹ * ((2 / Real.pi) * (N + 1 : ℝ)) ^ 2 := by
        field_simp [hN1.ne']
      _ ≤ (N + 1 : ℝ)⁻¹ * (Real.sin ((N + 1 : ℝ) * Real.pi * δ) / Real.sin (Real.pi * δ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hN1.le)

/-- **Circular Fejér concentration bound on `ℝ`**: for any finite Borel measure `σ` on `ℝ`,
`N : ℕ`, and center `θ₀ : ℝ`,
`σ.real {θ : ℝ | ∃ k : ℤ, |θ - θ₀ - k| ≤ 1 / (2 * (N + 1 : ℝ))} ≤
  (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) *
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖∫ θ : ℝ, exp (-2π i k θ) ∂σ‖`. -/
theorem circular_fejer_concentration_le (σ : Measure ℝ) [IsFiniteMeasure σ]
    (N : ℕ) (θ₀ : ℝ) :
    σ.real {θ : ℝ | ∃ k : ℤ, |θ - θ₀ - k| ≤ 1 / (2 * (N + 1 : ℝ))} ≤
      (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) *
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖∫ θ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ)) ∂σ‖ := by
  let S : Set ℝ := {θ : ℝ | ∃ k : ℤ, |θ - θ₀ - k| ≤ 1 / (2 * (N + 1 : ℝ))}
  have hS_eq : S = ⋃ k : ℤ, Metric.closedBall (θ₀ + k) (1 / (2 * (N + 1 : ℝ))) := by
    ext θ
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_closedBall, Real.dist_eq]
    refine exists_congr fun k ↦ by rw [sub_add_eq_sub_sub]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall
  have hF_cont : Continuous fun θ : ℝ ↦ fejerTrigPoly N (θ - θ₀) :=
    (continuous_fejerTrigPoly N).comp (continuous_id.sub continuous_const)
  have hF_bd : ∀ θ : ℝ, ‖fejerTrigPoly N (θ - θ₀)‖ ≤ (N : ℝ) + 1 := fun θ ↦ by
    rw [Real.norm_of_nonneg (fejerTrigPoly_nonneg N _)]
    exact fejerTrigPoly_le N _
  have hF_int : Integrable (fun θ : ℝ ↦ fejerTrigPoly N (θ - θ₀)) σ :=
    Integrable.of_bound hF_cont.aestronglyMeasurable ((N : ℝ) + 1)
      (Filter.Eventually.of_forall hF_bd)
  have hlow : ((2 / Real.pi) ^ 2 * (N + 1 : ℝ)) * σ.real S ≤
      ∫ θ : ℝ, fejerTrigPoly N (θ - θ₀) ∂σ := by
    have h_ind : ∫ θ : ℝ, S.indicator (fun _ ↦ (2 / Real.pi) ^ 2 * (N + 1 : ℝ)) θ ∂σ =
        ((2 / Real.pi) ^ 2 * (N + 1 : ℝ)) * σ.real S := by
      rw [MeasureTheory.integral_indicator hS_meas, MeasureTheory.integral_const,
        Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm, Measure.real_def]
    rw [← h_ind]
    refine MeasureTheory.integral_mono
      (Integrable.indicator (integrable_const _) hS_meas) hF_int fun θ ↦ ?_
    by_cases hθ : θ ∈ S
    · rw [Set.indicator_of_mem hθ]
      exact le_fejerTrigPoly_of_exists_int_abs_sub_le N hθ
    · rw [Set.indicator_of_notMem hθ]
      exact fejerTrigPoly_nonneg N _
  have hint_exp : ∀ k : ℤ, Integrable (fun θ : ℝ ↦
      ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ₀ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ))) σ := fun k ↦ by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      |1 - |(k : ℝ)| / (N + 1 : ℝ)| (Filter.Eventually.of_forall fun θ ↦ ?_)
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) * (θ₀ : ℂ) =
        ((2 * Real.pi * k * θ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : -2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) * (θ : ℂ) =
        ((-2 * Real.pi * k * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, h1, h2,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  have hfejer_rew : ∀ θ : ℝ, fejerTrigPoly N (θ - θ₀) =
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ₀ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ))).re := by
    intro θ
    rw [← fejerTrigPoly_neg, show -(θ - θ₀) = θ₀ - θ by ring, fejerTrigPoly_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) * ((θ₀ - θ : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) * (θ₀ : ℂ) +
          (-2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) * (θ : ℂ)) := by
      push_cast; ring
    rw [← Complex.re_ofReal_mul, harg, Complex.exp_add, ← mul_assoc]
  have hup : ∫ θ : ℝ, fejerTrigPoly N (θ - θ₀) ∂σ ≤
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ‖∫ θ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ)) ∂σ‖ := by
    have hsum_int : Integrable (fun θ : ℝ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ₀ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ))) σ :=
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_exp k
    have hre_int : ∫ θ : ℝ, fejerTrigPoly N (θ - θ₀) ∂σ =
        (∫ θ : ℝ, ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ₀ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ)) ∂σ).re := by
      simp_rw [hfejer_rew, ← Complex.reCLM_apply]
      exact ContinuousLinearMap.integral_comp_comm Complex.reCLM hsum_int
    rw [hre_int, MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_exp k]
    calc
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ∫ θ : ℝ, ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ₀ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ)) ∂σ).re
        ≤ ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            ∫ θ : ℝ, ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ₀ : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ)) ∂σ‖ :=
        Complex.re_le_norm _
      _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖∫ θ : ℝ, ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (θ₀ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ)) ∂σ‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖∫ θ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ)) ∂σ‖ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [MeasureTheory.integral_const_mul, norm_mul, norm_mul]
        have hk_abs : |(k : ℝ)| ≤ N := abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
        have hwt_nonneg : 0 ≤ 1 - |(k : ℝ)| / (N + 1 : ℝ) := by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
        have hwt_le : 1 - |(k : ℝ)| / (N + 1 : ℝ) ≤ 1 := by
          have : 0 ≤ |(k : ℝ)| / (N + 1 : ℝ) := by positivity
          linarith
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) * (θ₀ : ℂ) =
            ((2 * Real.pi * k * θ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [Complex.norm_real, Real.norm_of_nonneg hwt_nonneg, harg,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_of_le_one_left (norm_nonneg _) hwt_le
  have hconst_pos : 0 < (2 / Real.pi) ^ 2 * (N + 1 : ℝ) := by positivity
  calc
    σ.real S = ((2 / Real.pi) ^ 2 * (N + 1 : ℝ))⁻¹ *
        (((2 / Real.pi) ^ 2 * (N + 1 : ℝ)) * σ.real S) := by
      field_simp [hconst_pos.ne']
    _ ≤ ((2 / Real.pi) ^ 2 * (N + 1 : ℝ))⁻¹ * ∫ θ : ℝ, fejerTrigPoly N (θ - θ₀) ∂σ :=
      mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hconst_pos.le)
    _ ≤ ((2 / Real.pi) ^ 2 * (N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖∫ θ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ)) ∂σ‖ :=
      mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hconst_pos.le)
    _ = (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) * ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖∫ θ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ)) ∂σ‖ := by
      congr 1; field_simp [Real.pi_ne_zero, (by positivity : (N : ℝ) + 1 ≠ 0)]; ring

/-- The circular Fejér trigonometric polynomial on `UnitAddCircle`:
`fejerTrigPolyCircle N x =
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 - |k| / (N + 1)) * (fourier k x).re`. -/
@[pp_nodot]
def fejerTrigPolyCircle (N : ℕ) (x : UnitAddCircle) : ℝ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    (1 - |(k : ℝ)| / (N + 1 : ℝ)) * (fourier k x).re

/-- Definitional unfolding of `MeasureTheory.fejerTrigPolyCircle`. -/
theorem fejerTrigPolyCircle_def (N : ℕ) (x : UnitAddCircle) :
    fejerTrigPolyCircle N x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (1 - |(k : ℝ)| / (N + 1 : ℝ)) * (fourier k x).re := by rfl

/-- Evaluation of `MeasureTheory.fejerTrigPolyCircle` on a real representative `(θ : UnitAddCircle)`
recovers `MeasureTheory.fejerTrigPoly N θ`. -/
@[simp, grind =]
theorem fejerTrigPolyCircle_coe (N : ℕ) (θ : ℝ) :
    fejerTrigPolyCircle N (θ : UnitAddCircle) = fejerTrigPoly N θ := by
  rw [fejerTrigPolyCircle_def, fejerTrigPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
  push_cast
  rfl

/-- Continuity of `x ↦ fejerTrigPolyCircle N x` on `UnitAddCircle`. -/
@[fun_prop]
theorem continuous_fejerTrigPolyCircle (N : ℕ) : Continuous (fejerTrigPolyCircle N) := by
  rw [show fejerTrigPolyCircle N = fun x : UnitAddCircle ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (1 - |(k : ℝ)| / (N + 1 : ℝ)) * (fourier k x).re from
    funext (fejerTrigPolyCircle_def N)]
  fun_prop

/-- **Circular Fejér concentration bound on `UnitAddCircle`** (`AddCircle 1`):
for any finite Borel measure `μ` on `UnitAddCircle`, `N : ℕ`, and `θ₀ : UnitAddCircle`,
`μ.real (Metric.closedBall θ₀ (1 / (2 * (N + 1 : ℝ)))) ≤
  (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) *
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖∫ x : UnitAddCircle, fourier (-k) x ∂μ‖`. -/
theorem circular_fejer_concentration_unitAddCircle_le (μ : Measure UnitAddCircle)
    [IsFiniteMeasure μ] (N : ℕ) (θ₀ : UnitAddCircle) :
    μ.real (Metric.closedBall θ₀ (1 / (2 * (N + 1 : ℝ)))) ≤
      (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) *
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖∫ x : UnitAddCircle, fourier (-k) x ∂μ‖ := by
  let B : Set UnitAddCircle := Metric.closedBall θ₀ (1 / (2 * (N + 1 : ℝ)))
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  let K : UnitAddCircle → ℝ := fun x ↦ fejerTrigPolyCircle N (x - θ₀)
  have hK_cont : Continuous K :=
    (continuous_fejerTrigPolyCircle N).comp (continuous_id.sub continuous_const)
  have hK_nonneg : ∀ x : UnitAddCircle, 0 ≤ K x := fun x ↦ by
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (x - θ₀)
    dsimp [K]
    rw [← hu, fejerTrigPolyCircle_coe]
    exact fejerTrigPoly_nonneg N u
  have hK_le : ∀ x : UnitAddCircle, K x ≤ (N : ℝ) + 1 := fun x ↦ by
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (x - θ₀)
    dsimp [K]
    rw [← hu, fejerTrigPolyCircle_coe]
    exact fejerTrigPoly_le N u
  have hK_int : Integrable K μ :=
    Integrable.of_bound hK_cont.aestronglyMeasurable ((N : ℝ) + 1)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hK_nonneg x)]; exact hK_le x)
  have hlow : ((2 / Real.pi) ^ 2 * (N + 1 : ℝ)) * μ.real B ≤ ∫ x : UnitAddCircle, K x ∂μ := by
    have h_ind : ∫ x : UnitAddCircle, B.indicator (fun _ ↦ (2 / Real.pi) ^ 2 * (N + 1 : ℝ)) x ∂μ =
        ((2 / Real.pi) ^ 2 * (N + 1 : ℝ)) * μ.real B := by
      rw [MeasureTheory.integral_indicator hB_meas, MeasureTheory.integral_const,
        Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm, Measure.real_def]
    rw [← h_ind]
    refine MeasureTheory.integral_mono
      (Integrable.indicator (integrable_const _) hB_meas) hK_int fun x ↦ ?_
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (x - θ₀)
      have hnorm : |u - round u| ≤ 1 / (2 * (N + 1 : ℝ)) := by
        rw [← UnitAddCircle.norm_eq (x := u)]
        have hcoe : (u : UnitAddCircle) = x - θ₀ := hu
        rw [hcoe, ← dist_eq_norm]
        simpa [B, Metric.mem_closedBall] using hx
      dsimp [K]
      rw [← hu, fejerTrigPolyCircle_coe]
      exact le_fejerTrigPoly_of_exists_int_abs_sub_le N ⟨round u, hnorm⟩
    · rw [Set.indicator_of_notMem hx]
      exact hK_nonneg x
  have hK_rew : ∀ x : UnitAddCircle, K x =
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
          fourier k θ₀ * fourier (-k) x).re := by
    intro x
    dsimp [K]
    rw [fejerTrigPolyCircle_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg_re : (1 - |(k : ℝ)| / (N + 1 : ℝ)) * (fourier k (x - θ₀)).re =
        (((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
          starRingEnd ℂ (fourier k (x - θ₀))).re := by
      have hc : (((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
          starRingEnd ℂ (fourier k (x - θ₀))) =
          starRingEnd ℂ (((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
            fourier k (x - θ₀)) := by
        simp [Complex.conj_ofReal]
      rw [hc, Complex.conj_re, Complex.re_ofReal_mul]
    rw [hneg_re, ← fourier_neg]
    have hsplit : (fourier (-k) (x - θ₀) : ℂ) = (fourier k θ₀ : ℂ) * (fourier (-k) x : ℂ) := by
      have h1 : (-k) • (x - θ₀) = ((-k) • x) + (k • θ₀) := by
        rw [smul_sub, sub_eq_add_neg, ← neg_smul, neg_neg]
      simp only [fourier_apply, h1, AddCircle.toCircle_add, Circle.coe_mul]
      ring
    rw [hsplit, ← mul_assoc]
    simp only [fourier_apply]
  have hint_f : ∀ k : ℤ, Integrable (fun x : UnitAddCircle ↦
      ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) * fourier k θ₀ * fourier (-k) x) μ := fun k ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact continuous_const.mul (fourier (-k)).continuous
  have hup : ∫ x : UnitAddCircle, K x ∂μ ≤
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖∫ x : UnitAddCircle, fourier (-k) x ∂μ‖ := by
    have hsum_int : Integrable (fun x : UnitAddCircle ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) * fourier k θ₀ * fourier (-k) x) μ :=
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_f k
    have hre_int : ∫ x : UnitAddCircle, K x ∂μ =
        (∫ x : UnitAddCircle, ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) * fourier k θ₀ * fourier (-k) x ∂μ).re := by
      simp_rw [hK_rew, ← Complex.reCLM_apply]
      exact ContinuousLinearMap.integral_comp_comm Complex.reCLM hsum_int
    rw [hre_int, MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_f k]
    calc
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ∫ x : UnitAddCircle, ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
            fourier k θ₀ * fourier (-k) x ∂μ).re
        ≤ ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            ∫ x : UnitAddCircle, ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
              fourier k θ₀ * fourier (-k) x ∂μ‖ := Complex.re_le_norm _
      _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖∫ x : UnitAddCircle, ((1 - |(k : ℝ)| / (N + 1 : ℝ) : ℝ) : ℂ) *
            fourier k θ₀ * fourier (-k) x ∂μ‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖∫ x : UnitAddCircle, fourier (-k) x ∂μ‖ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [MeasureTheory.integral_const_mul, norm_mul, norm_mul]
        have hk_abs : |(k : ℝ)| ≤ N := abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
        have hwt_nonneg : 0 ≤ 1 - |(k : ℝ)| / (N + 1 : ℝ) := by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
        have hwt_le : 1 - |(k : ℝ)| / (N + 1 : ℝ) ≤ 1 := by
          have : 0 ≤ |(k : ℝ)| / (N + 1 : ℝ) := by positivity
          linarith
        have hf_norm : ‖(fourier (T := 1) k θ₀ : ℂ)‖ = 1 := by
          rw [fourier_apply, Circle.norm_coe]
        rw [Complex.norm_real, Real.norm_of_nonneg hwt_nonneg, hf_norm, mul_one]
        exact mul_le_of_le_one_left (norm_nonneg _) hwt_le
  have hconst_pos : 0 < (2 / Real.pi) ^ 2 * (N + 1 : ℝ) := by positivity
  calc
    μ.real B = ((2 / Real.pi) ^ 2 * (N + 1 : ℝ))⁻¹ *
        (((2 / Real.pi) ^ 2 * (N + 1 : ℝ)) * μ.real B) := by
      field_simp [hconst_pos.ne']
    _ ≤ ((2 / Real.pi) ^ 2 * (N + 1 : ℝ))⁻¹ * ∫ x : UnitAddCircle, K x ∂μ :=
      mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hconst_pos.le)
    _ ≤ ((2 / Real.pi) ^ 2 * (N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖∫ x : UnitAddCircle, fourier (-k) x ∂μ‖ :=
      mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hconst_pos.le)
    _ = (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) * ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖∫ x : UnitAddCircle, fourier (-k) x ∂μ‖ := by
      congr 1; field_simp [Real.pi_ne_zero, (by positivity : (N : ℝ) + 1 ≠ 0)]; ring

end CircularFejer

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Dirac measure witness** for `MeasureTheory.esseen_concentration_closedBall`:
at `σ = Measure.dirac x₀`, the LHS equals `1` and the RHS evaluates to `Real.pi ^ 2 / 2`,
yielding the concrete bound `1 ≤ Real.pi ^ 2 / 2`. -/
theorem esseen_concentration_dirac_witness {T : ℝ} (hT : 0 < T) (x₀ : ℝ) :
    (Measure.dirac x₀).real (Metric.closedBall x₀ (1 / (2 * T))) = 1 ∧
      (Real.pi ^ 2 / (4 * T)) *
        ∫ ξ in Set.Icc (-T) T,
          ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))
            ∂Measure.dirac x₀‖ = Real.pi ^ 2 / 2 ∧
      (1 : ℝ) ≤ Real.pi ^ 2 / 2 := by
  have h1 : (Measure.dirac x₀).real (Metric.closedBall x₀ (1 / (2 * T))) = 1 := by
    have hmem : x₀ ∈ Metric.closedBall x₀ (1 / (2 * T)) := by
      rw [Metric.mem_closedBall, dist_self]; positivity
    rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_closedBall,
      Set.indicator_of_mem hmem]
    simp
  have h2 : (Real.pi ^ 2 / (4 * T)) *
      ∫ ξ in Set.Icc (-T) T,
        ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))
          ∂Measure.dirac x₀‖ = Real.pi ^ 2 / 2 := by
    have hint : ∀ ξ : ℝ,
        ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))
          ∂Measure.dirac x₀‖ = 1 := fun ξ ↦ by
      rw [MeasureTheory.integral_dirac]
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x₀ : ℂ) =
          ((-2 * Real.pi * ξ * x₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp_rw [hint]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    field_simp [hT.ne']; ring
  have h3 : (1 : ℝ) ≤ Real.pi ^ 2 / 2 := by
    have := esseen_concentration_closedBall (Measure.dirac x₀) hT x₀
    rwa [h1, h2] at this
  exact ⟨h1, h2, h3⟩

/-- **Boundary sharpness witness** for `MeasureTheory.le_fejerKernelReal_of_abs_le`:
for `0 < T`, equality holds at `u = 1 / (2 * T)`, i.e.
`fejerKernelReal T (1 / (2 * T)) = (2 / Real.pi) ^ 2 * T`. -/
theorem fejerKernelReal_half_inv_witness {T : ℝ} (hT : 0 < T) :
    fejerKernelReal T (1 / (2 * T)) = (2 / Real.pi) ^ 2 * T := by
  have hu : (1 / (2 * T) : ℝ) ≠ 0 := by positivity
  rw [fejerKernelReal_of_ne_zero hT.ne' hu]
  have harg : Real.pi * T * (1 / (2 * T)) = Real.pi / 2 := by field_simp [hT.ne']
  rw [harg, Real.sin_pi_div_two]
  ring

/-- **Concrete evaluation witness** for `MeasureTheory.fejerTrigPoly`:
`fejerTrigPoly 0 0 = 1` and `fejerTrigPoly 1 (1 / 2) = 0`. -/
theorem fejerTrigPoly_zero_witness :
    fejerTrigPoly 0 0 = 1 ∧ fejerTrigPoly 1 (1 / 2) = 0 := by
  refine ⟨by simp, ?_⟩
  have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) ≠ 0 := by
    rw [mul_one_div, Real.sin_pi_div_two]; exact one_ne_zero
  rw [fejerTrigPoly_eq_sin_div_sq hsin]
  have hnum : Real.sin (((1 : ℕ) + 1 : ℝ) * Real.pi * (1 / 2 : ℝ)) = 0 := by
    have : (((1 : ℕ) + 1 : ℝ) * Real.pi * (1 / 2 : ℝ)) = Real.pi := by norm_num; ring
    rw [this, Real.sin_pi]
  push_cast at hnum ⊢
  rw [hnum, zero_div, zero_pow (by norm_num), mul_zero]

/-- **Dirac measure witness** for `MeasureTheory.circular_fejer_concentration_le`:
for `σ = Measure.dirac θ₀` and `N : ℕ`, the LHS is `1`, the RHS is
`(Real.pi ^ 2 / (4 * (N + 1 : ℝ))) * (2 * N + 1)`, and `1 ≤ (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) *
(2 * N + 1)`. -/
theorem circular_fejer_concentration_dirac_witness (N : ℕ) (θ₀ : ℝ) :
    (Measure.dirac θ₀).real {θ : ℝ | ∃ k : ℤ, |θ - θ₀ - k| ≤ 1 / (2 * (N + 1 : ℝ))} = 1 ∧
      (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) *
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖∫ θ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ))
            ∂Measure.dirac θ₀‖ =
        (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) * (2 * (N : ℝ) + 1) ∧
      (1 : ℝ) ≤ (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) * (2 * (N : ℝ) + 1) := by
  let S : Set ℝ := {θ : ℝ | ∃ k : ℤ, |θ - θ₀ - k| ≤ 1 / (2 * (N + 1 : ℝ))}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = ⋃ k : ℤ, Metric.closedBall (θ₀ + k) (1 / (2 * (N + 1 : ℝ))) := by
      ext θ
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_closedBall, Real.dist_eq]
      exact exists_congr fun k ↦ by rw [sub_add_eq_sub_sub]
    rw [hS_eq]
    exact MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall
  have h1 : (Measure.dirac θ₀).real S = 1 := by
    have hmem : θ₀ ∈ S := ⟨0, by simp only [sub_self, Int.cast_zero, abs_zero]; positivity⟩
    rw [Measure.real_def, Measure.dirac_apply' _ hS_meas, Set.indicator_of_mem hmem]
    simp
  have h2 : (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) *
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ‖∫ θ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ))
          ∂Measure.dirac θ₀‖ =
      (Real.pi ^ 2 / (4 * (N + 1 : ℝ))) * (2 * (N : ℝ) + 1) := by
    have hterm : ∀ k : ℤ,
        ‖∫ θ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (θ : ℂ))
          ∂Measure.dirac θ₀‖ = 1 := fun k ↦ by
      rw [MeasureTheory.integral_dirac]
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) * (θ₀ : ℂ) =
          ((-2 * Real.pi * k * θ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp_rw [hterm]
    rw [Finset.sum_const, Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul, mul_one,
      show ((N : ℤ) + 1 + N).toNat = 2 * N + 1 by omega]
    push_cast; rfl
  have h3 := circular_fejer_concentration_le (Measure.dirac θ₀) N θ₀
  rw [h1, h2] at h3
  exact ⟨h1, h2, h3⟩

end Witnesses

end MeasureTheory
