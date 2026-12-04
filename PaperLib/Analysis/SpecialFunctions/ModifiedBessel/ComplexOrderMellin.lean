module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bilateral Exponential and Scaled Mellin Integrals for Complex-Order Macdonald Functions

Bilateral exponential representation, scaled Mellin–Basset integral identity, and Gaussian
modulus bound for Macdonald's modified Bessel function of the second kind `Complex.besselKOrder`:

1. **Gaussian modulus bound (`Complex.norm_besselKOrder_le_sqrt_mul_exp`)**:
   `‖K_s(x)‖ ≤ √(2π / x) * exp (-x + (Re s)^2 / (2x))` for `0 < x`.
2. **Bilateral exponential integral (`Complex.besselKOrder_eq_half_integral_exp`)**:
   `K_s(x) = (1 / 2) * ∫ v : ℝ, exp (s * v - (x / 2) * (exp v + exp (-v)))` for `0 < x`.
3. **Scaled Mellin–Basset integral (`Complex.integrableOn_cpow_sub_one_mul_exp_neg_add_div`,
   `Complex.integral_Ioi_cpow_sub_one_mul_exp_neg_add_div`)**: for `0 < a` and `0 < b`,
   `∫ y in Ioi 0, y ^ (s - 1) * exp (-π * (a * y + b / y)) = 2 * (b / a) ^ (s / 2) * K_s(2π √(ab))`.

## Main declarations

* `Complex.norm_besselKOrder_le_sqrt_mul_exp`: Gaussian upper bound in argument and real order.
* `Complex.besselKOrder_eq_half_integral_exp`: bilateral exponential integral on `ℝ`.
* `Complex.integrableOn_cpow_sub_one_mul_exp_neg_add_div`: integrability of the scaled Mellin
  integrand on `(0, ∞)`.
* `Complex.integral_Ioi_cpow_sub_one_mul_exp_neg_add_div`: evaluation of the scaled Mellin
  integral in terms of `Complex.besselKOrder`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Complex

/-- Gaussian upper bound on `Complex.besselKOrder s x` for `0 < x`:
`‖Complex.besselKOrder s x‖ ≤ Real.sqrt (2 * Real.pi / x) * Real.exp (-x + s.re ^ 2 / (2 * x))`.
-/
theorem norm_besselKOrder_le_sqrt_mul_exp (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖besselKOrder s x‖ ≤ Real.sqrt (2 * Real.pi / x) * Real.exp (-x + s.re ^ 2 / (2 * x)) :=
  (norm_besselKOrder_le s x).trans (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp s.re hx)

/-- **Bilateral exponential integral representation**: for every `s : ℂ` and `0 < x`,
`K_s(x) = (1 / 2) * ∫ v : ℝ, exp (s * v - (x / 2) * (exp v + exp (-v)))`. -/
theorem besselKOrder_eq_half_integral_exp (s : ℂ) {x : ℝ} (hx : 0 < x) :
    besselKOrder s x =
      (1 / 2 : ℂ) * ∫ v : ℝ, exp
        (s * (v : ℂ) - ((x / 2 : ℝ) : ℂ) * ((Real.exp v + Real.exp (-v) : ℝ) : ℂ)) := by
  rw [besselKOrder_eq_basset_integral s hx]
  congr 1
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by rw [image_univ, Real.range_exp]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun v _ ↦ (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hexp_ne : (Real.exp v : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos v).ne'
  have hcpow : ((Real.exp v : ℝ) : ℂ) ^ (s - 1) = exp ((s - 1) * (v : ℂ)) := by
    rw [cpow_def_of_ne_zero hexp_ne, ← ofReal_log (Real.exp_pos v).le, Real.log_exp, mul_comm]
  have hcosh : -(x / 2 : ℂ) * (((Real.exp v : ℝ) : ℂ) + ((Real.exp v : ℝ) : ℂ)⁻¹) =
      -((x / 2 : ℝ) : ℂ) * ((Real.exp v + Real.exp (-v) : ℝ) : ℂ) := by
    rw [ofReal_exp, ← exp_neg, ← ofReal_exp]
    push_cast; ring
  rw [real_smul, abs_of_pos (Real.exp_pos v), hcpow, hcosh,
    ofReal_exp v, ← mul_assoc, ← exp_add, ← exp_add]
  congr 1; push_cast; ring

private lemma scaled_basset_integrand_eq (s : ℂ) {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) :
    let c : ℝ := Real.sqrt (b / a)
    let x : ℝ := 2 * Real.pi * Real.sqrt (a * b)
    (c : ℂ) * (((c * u : ℝ) : ℂ) ^ (s - 1) *
        (Real.exp (-Real.pi * (a * (c * u) + b / (c * u))) : ℂ)) =
      ((b / a : ℝ) : ℂ) ^ (s / 2) *
        ((u : ℂ) ^ (s - 1) * exp (-(x / 2 : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹))) := by
  intro c x
  have hc : 0 < c := by dsimp [c]; positivity
  have hac : a * c = Real.sqrt (a * b) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hb.le ha.le), Real.sq_sqrt (mul_nonneg ha.le hb.le)]
    field_simp [ha.ne']
  have hbc : b / c = Real.sqrt (a * b) := by
    have hmul : Real.sqrt (a * b) * c = b := by
      dsimp [c]
      rw [← Real.sqrt_mul (mul_pos ha hb).le,
        show a * b * (b / a) = b ^ 2 by field_simp [ha.ne'], Real.sqrt_sq hb.le]
    exact ((eq_div_iff hc.ne').mpr hmul).symm
  have hexp : (Real.exp (-Real.pi * (a * (c * u) + b / (c * u))) : ℂ) =
      exp (-(x / 2 : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹)) := by
    rw [ofReal_exp]
    congr 1
    have h1 : a * (c * u) = Real.sqrt (a * b) * u := by rw [← mul_assoc, hac]
    have h2 : b / (c * u) = Real.sqrt (a * b) * u⁻¹ := by rw [← div_div, hbc, div_eq_mul_inv]
    rw [h1, h2]
    dsimp [x]
    push_cast; ring
  have hcpow_cu : ((c * u : ℝ) : ℂ) ^ (s - 1) = (c : ℂ) ^ (s - 1) * (u : ℂ) ^ (s - 1) := by
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hc.le hu.le]
  have hcpow_c : (c : ℂ) * (c : ℂ) ^ (s - 1) = (c : ℂ) ^ s := by
    have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    conv_lhs => lhs; rw [← cpow_one (c : ℂ)]
    rw [← cpow_add _ _ hc_ne, add_sub_cancel]
  have hcpow_ba : (c : ℂ) ^ s = ((b / a : ℝ) : ℂ) ^ (s / 2) := by
    have hba : 0 < b / a := div_pos hb ha
    have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    have hba_ne : ((b / a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hba.ne'
    have hlog : Real.log c = (1 / 2 : ℝ) * Real.log (b / a) := by
      dsimp [c]; rw [Real.sqrt_eq_rpow, Real.log_rpow hba]
    rw [cpow_def_of_ne_zero hc_ne, cpow_def_of_ne_zero hba_ne,
      ← ofReal_log hc.le, ← ofReal_log hba.le, hlog]
    push_cast; ring_nf
  rw [hexp, hcpow_cu, ← mul_assoc, ← mul_assoc, hcpow_c, hcpow_ba, mul_assoc]

/-- Integrability of the scaled Mellin–Basset integrand
`y ↦ (y : ℂ) ^ (s - 1) * (Real.exp (-Real.pi * (a * y + b / y)) : ℂ)` on `(0, ∞)` for
`0 < a` and `0 < b`. -/
theorem integrableOn_cpow_sub_one_mul_exp_neg_add_div (s : ℂ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    IntegrableOn
      (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) * (Real.exp (-Real.pi * (a * y + b / y)) : ℂ))
      (Ioi 0) := by
  let c : ℝ := Real.sqrt (b / a)
  let x : ℝ := 2 * Real.pi * Real.sqrt (a * b)
  have hc : 0 < c := by dsimp [c]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have himg : (fun u : ℝ ↦ c * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ mul_pos hc hu,
      fun hy ↦ ⟨y / c, div_pos hy hc, mul_div_cancel₀ y hc.ne'⟩⟩
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (hasDerivAt_const_mul c).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h)]
  have hmul_int : IntegrableOn
      (fun u : ℝ ↦ ((b / a : ℝ) : ℂ) ^ (s / 2) *
        ((u : ℂ) ^ (s - 1) * exp (-(x / 2 : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹))))
      (Ioi 0) :=
    (integrableOn_bassetMacdonald_complexOrder s hx).const_mul _
  refine hmul_int.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [real_smul, abs_of_pos hc]
  exact (scaled_basset_integrand_eq s ha hb hu).symm

/-- **Scaled Mellin–Bessel integral identity**: for all `s : ℂ` and `0 < a`, `0 < b`,
`∫ y in Ioi 0, (y : ℂ) ^ (s - 1) * (Real.exp (-Real.pi * (a * y + b / y)) : ℂ) =`
`2 * ((b / a : ℝ) : ℂ) ^ (s / 2) * besselKOrder s (2 * Real.pi * Real.sqrt (a * b))`. -/
theorem integral_Ioi_cpow_sub_one_mul_exp_neg_add_div (s : ℂ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    ∫ y in Ioi (0 : ℝ),
        (y : ℂ) ^ (s - 1) * (Real.exp (-Real.pi * (a * y + b / y)) : ℂ) =
      2 * ((b / a : ℝ) : ℂ) ^ (s / 2) * besselKOrder s (2 * Real.pi * Real.sqrt (a * b)) := by
  let c : ℝ := Real.sqrt (b / a)
  let x : ℝ := 2 * Real.pi * Real.sqrt (a * b)
  have hc : 0 < c := by dsimp [c]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hcomp := integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) * (Real.exp (-Real.pi * (a * y + b / y)) : ℂ)) 0 hc
  rw [mul_zero, real_smul] at hcomp
  have hmul : ∫ y in Ioi (0 : ℝ),
        (y : ℂ) ^ (s - 1) * (Real.exp (-Real.pi * (a * y + b / y)) : ℂ) =
      (c : ℂ) * ∫ u in Ioi (0 : ℝ),
        ((c * u : ℝ) : ℂ) ^ (s - 1) *
          (Real.exp (-Real.pi * (a * (c * u) + b / (c * u))) : ℂ) := by
    have h' := congrArg ((c : ℂ) * ·) hcomp
    have hinv : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
      push_cast; exact mul_inv_cancel₀ (ofReal_ne_zero.mpr hc.ne')
    rw [← mul_assoc, hinv, one_mul] at h'
    exact h'.symm
  rw [hmul, ← integral_const_mul]
  have hcongr : ∫ u in Ioi (0 : ℝ), (c : ℂ) * (((c * u : ℝ) : ℂ) ^ (s - 1) *
        (Real.exp (-Real.pi * (a * (c * u) + b / (c * u))) : ℂ)) =
      ((b / a : ℝ) : ℂ) ^ (s / 2) * ∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (s - 1) * exp (-(x / 2 : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ scaled_basset_integrand_eq s ha hb hu
  have hbasset : ∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (s - 1) * exp (-(x / 2 : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹)) =
      2 * besselKOrder s x := by
    rw [besselKOrder_eq_basset_integral s hx]
    ring
  rw [hcongr, hbasset]
  ring

end Complex

end
