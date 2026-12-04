module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.NavierStokesCascade

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Driving Second-Iterate Lower Bound for 3D Navier–Stokes Norm Inflation

This module establishes the quantitative lower bound on the physical-space evaluation of the
driving `(0, 0, 1)` term of the second Picard iterate `U₂ = weightedOseenBilinear U₁ U₁` at time
`t_* = 1 / 2` and point `x₀ = EuclideanSpace.single 1 (1 / 8)` for the lacunary wave-packet linear
heat flow `U₁ = inflationLinearPath α₀ γ hβ r` (`\label{thm:uhc-ns-well-ill-posed}`(ii)):

1. **Exact 1D Gaussian convolution & oscillatory integrals**: exact formulas for the
   self-convolution of `exp(-4 π² s x²) g_β(x)`, its Gaussian-weighted integral, the oscillatory
   Gaussian integral `∫ 2π x sin((π/4) x) exp(-A x²) dx`, and the diagonal lacunary lower bound on
   `C₂(s, ξ₂)`.
2. **Driving `(0, 0, 1)` term lower bound**: unweighting `weightedOseenTerm 0 0 1 U₁ U₁ (1/2)`
   gives a strictly positive main integral `≥ c_drive * α₀² γ r` minus a Leray correction
   controlled by `O(β⁻¹ α₀² γ (r + 1))`.

## Main declarations

* `MeasureTheory.sum_inv_shellFreq_le`
* `MeasureTheory.integrable_exp_two_mul_gauss1D`
* `MeasureTheory.integrable_abs_exp_two_mul_gauss1D`
* `MeasureTheory.integrable_f2_aux`
* `MeasureTheory.integral_f2_le`
* `MeasureTheory.integral_sq_S1_shift_half_le`
* `MeasureTheory.eval_weightedOseenTerm_001_half_lower`
-/
@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.UpperHalfSpaceCarleson
open scoped Convolution ENNReal FourierTransform NNReal Pointwise Real RealInnerProductSpace
  SchwartzMap

namespace MeasureTheory

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Shared 1D Gaussian, oscillatory, and lacunary helpers -/

section OneDimHelpers

theorem sum_inv_shellFreq_le (r : ℕ) : ∑ m ∈ Finset.range r, (shellFreq m)⁻¹ ≤ 1 := by
  have h1 (m : ℕ) : (shellFreq m)⁻¹ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
    rw [shellFreq_def, pow_succ', mul_inv, one_div, inv_pow]
  simp_rw [h1, ← Finset.mul_sum]
  rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  have hdiv : ((1 / 4 : ℝ) ^ r - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ r) := by ring
  rw [hdiv]; nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ r by positivity]

theorem integrable_exp_two_mul_gauss1D {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ Real.exp (2 * β * |x|) * gauss1D β x) volume := by
  have hrew : (fun x : ℝ ↦ Real.exp (2 * β * |x|) * gauss1D β x) =
      fun x ↦ β * Real.exp (2 * |β * x| - Real.pi * (β * x) ^ 2) := by
    ext x; rw [gauss1D_def, abs_mul, abs_of_pos hβ, mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [hrew]; exact (integrable_exp_two_abs_sub_pi_sq.comp_mul_left' hβ.ne').const_mul β

theorem integrable_abs_exp_two_mul_gauss1D {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ |x| * Real.exp (2 * β * |x|) * gauss1D β x) volume := by
  have hrew : (fun x : ℝ ↦ |x| * Real.exp (2 * β * |x|) * gauss1D β x) =
      fun x ↦ |β * x| * Real.exp (2 * |β * x| - Real.pi * (β * x) ^ 2) := by
    ext x; rw [gauss1D_def, abs_mul, abs_of_pos hβ]
    calc |x| * Real.exp (2 * β * |x|) * (β * Real.exp (-(Real.pi * (β * x) ^ 2)))
      _ = (β * |x|) * (Real.exp (2 * β * |x|) * Real.exp (-(Real.pi * (β * x) ^ 2))) := by ring
      _ = β * |x| * Real.exp (2 * (β * |x|) - Real.pi * (β * x) ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  rw [hrew]; exact integrable_abs_mul_exp_two_abs_sub_pi_sq.comp_mul_left' hβ.ne'

theorem integrable_f2_aux {β s : ℝ} (hβ : 0 < β) (hs : 0 ≤ s) (r : ℕ) :
    Integrable (fun u : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) *
      (u * ∑ m ∈ Finset.range r, (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m))))
      volume := by
  have hsh (k : ℝ) : Integrable (fun u : ℝ ↦ |u| * gauss1D β (u - k)) volume := by
    have hd : Integrable (fun u : ℝ ↦ (|u - k| + |k|) * gauss1D β (u - k)) volume :=
      (((integrable_abs_mul_gauss1D hβ).comp_sub_right k).add
        (((integrable_gauss1D hβ).comp_sub_right k).const_mul |k|)).congr
        (.of_forall fun _ ↦ by simp [add_mul])
    refine hd.mono' (by simp_rw [gauss1D_def]; fun_prop : Continuous fun u : ℝ ↦
      |u| * gauss1D β (u - k)).aestronglyMeasurable (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gauss1D_nonneg hβ.le _))]
    exact mul_le_mul_of_nonneg_right
      (by simpa [sub_add_cancel] using abs_add_le (u - k) k) (gauss1D_nonneg hβ.le _)
  have hdom : Integrable (fun u : ℝ ↦ ∑ m ∈ Finset.range r,
      (|u| * gauss1D β (u - shellFreq m) + |u| * gauss1D β (u + shellFreq m))) volume :=
    integrable_finsetSum _ fun m _ ↦ (hsh (shellFreq m)).add
      ((hsh (-shellFreq m)).congr (.of_forall fun _ ↦ by simp [sub_neg_eq_add]))
  refine hdom.mono' (by simp_rw [gauss1D_def]; fun_prop : Continuous fun u : ℝ ↦
    Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * (u * ∑ m ∈ Finset.range r,
      (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m)))).aestronglyMeasurable
    (.of_forall fun u ↦ ?_)
  have hψ_nn : 0 ≤ u * ∑ m ∈ Finset.range r,
      (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun m _ ↦ mul_gauss1D_sub_gauss1D_nonneg hβ (shellFreq_pos m).le u
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hψ_nn)]
  have hexp : Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * (u * ∑ m ∈ Finset.range r,
          (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m)))
    _ ≤ 1 * (|u| * |∑ m ∈ Finset.range r,
          (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m))|) := by
        refine mul_le_mul hexp ?_ hψ_nn zero_le_one
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ |u| * ∑ m ∈ Finset.range r,
          (gauss1D β (u - shellFreq m) + gauss1D β (u + shellFreq m)) := by
        rw [one_mul]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun m _ ↦ (abs_sub _ _).trans_eq ?_)) (abs_nonneg _)
        rw [abs_of_nonneg (gauss1D_nonneg hβ.le _), abs_of_nonneg (gauss1D_nonneg hβ.le _)]
    _ = ∑ m ∈ Finset.range r,
          (|u| * gauss1D β (u - shellFreq m) + |u| * gauss1D β (u + shellFreq m)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_exp_neg_mul_sq_conv (a x : ℝ) :
    ∫ u : ℝ, Real.exp (-(a * u ^ 2)) * Real.exp (-(a * (x - u) ^ 2)) =
      Real.sqrt (Real.pi / (2 * a)) * Real.exp (-(a / 2) * x ^ 2) := by
  have hrew : (fun u : ℝ ↦ Real.exp (-(a * u ^ 2)) * Real.exp (-(a * (x - u) ^ 2))) =
      fun u ↦ Real.exp (-(a / 2) * x ^ 2) * Real.exp (-(2 * a) * (u - x / 2) ^ 2) := by
    ext u; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-(2 * a) * v ^ 2)) (x / 2),
    integral_gaussian (2 * a), mul_comm]

private lemma integral_cos_mul_exp_neg_mul_sq {A b : ℝ} (hA : 0 < A) :
    ∫ x : ℝ, Real.cos (b * x) * Real.exp (-A * x ^ 2) =
      Real.sqrt (Real.pi / A) * Real.exp (-(b ^ 2) / (4 * A)) := by
  have hfg := fourierIntegral_gaussian (b := (A : ℂ)) (by simpa using hA) (b : ℂ)
  have hre_lhs : (∫ x : ℝ, Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) *
        Complex.exp (-(A : ℂ) * (x : ℂ) ^ 2)).re =
      ∫ x : ℝ, Real.cos (b * x) * Real.exp (-A * x ^ 2) := by
    have hint : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) *
        Complex.exp (-(A : ℂ) * (x : ℂ) ^ 2)) volume := by
      refine (integrable_exp_neg_mul_sq hA).mono' (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) *
          Complex.exp (-(A : ℂ) * (x : ℂ) ^ 2)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
      have h1 : (Complex.I * (b : ℂ) * (x : ℂ)).re = 0 := by simp [mul_assoc]
      have h2 : (-(A : ℂ) * (x : ℂ) ^ 2).re = -A * x ^ 2 := by norm_cast
      rw [h1, h2, Real.exp_zero, one_mul]
    rw [show (∫ x : ℝ, Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) *
          Complex.exp (-(A : ℂ) * (x : ℂ) ^ 2)).re =
        Complex.reCLM (∫ x : ℝ, Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) *
          Complex.exp (-(A : ℂ) * (x : ℂ) ^ 2)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) *
      Complex.exp (-(A : ℂ) * (x : ℂ) ^ 2)).re = _
    rw [show Complex.I * (b : ℂ) * (x : ℂ) = ((b * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(A : ℂ) * (x : ℂ) ^ 2 = ((-A * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre_rhs : (((Real.pi : ℂ) / (A : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(b : ℂ) ^ 2 / (4 * (A : ℂ)))).re =
      Real.sqrt (Real.pi / A) * Real.exp (-(b ^ 2) / (4 * A)) := by
    have hpow : ((Real.pi : ℂ) / (A : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / A) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hA.le), Real.sqrt_eq_rpow]
    have hexp : Complex.exp (-(b : ℂ) ^ 2 / (4 * (A : ℂ))) =
        ((Real.exp (-(b ^ 2) / (4 * A)) : ℝ) : ℂ) := by
      rw [show -(b : ℂ) ^ 2 / (4 * (A : ℂ)) = ((-(b ^ 2) / (4 * A) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre_lhs, hfg, hre_rhs]

private lemma integral_mul_sin_mul_exp_neg_mul_sq {A b : ℝ} (hA : 0 < A) :
    ∫ x : ℝ, x * Real.sin (b * x) * Real.exp (-A * x ^ 2) =
      (b / (2 * A)) * Real.sqrt (Real.pi / A) * Real.exp (-(b ^ 2) / (4 * A)) := by
  let u : ℝ → ℝ := fun x ↦ Real.sin (b * x)
  let u' : ℝ → ℝ := fun x ↦ b * Real.cos (b * x)
  let v : ℝ → ℝ := fun x ↦ -(1 / (2 * A)) * Real.exp (-A * x ^ 2)
  let v' : ℝ → ℝ := fun x ↦ x * Real.exp (-A * x ^ 2)
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    have h := (Real.hasDerivAt_sin (b * x)).comp x ((hasDerivAt_id x).const_mul b)
    simpa [u, u', Function.comp_def, mul_comm] using h
  have hv (x : ℝ) : HasDerivAt v (v' x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -A * t ^ 2) (-A * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (-A))
    have h2 := ((Real.hasDerivAt_exp _).comp x h1).const_mul (-(1 / (2 * A)))
    refine h2.congr_deriv ?_; dsimp only [v']; field_simp [hA.ne']
  have hint_uv' : Integrable (u * v') volume := by
    refine (integrable_mul_exp_neg_mul_sq hA).norm.mono'
      (by dsimp only [u, v', Pi.mul_apply]; fun_prop : Continuous (u * v')).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    dsimp only [u, v', Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  have hint_u'v : Integrable (u' * v) volume := by
    refine ((integrable_exp_neg_mul_sq hA).const_mul (|b| / (2 * A))).mono'
      (by dsimp only [u', v, Pi.mul_apply]; fun_prop : Continuous (u' * v)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    dsimp only [u', v, Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_one,
      abs_of_pos (by positivity : 0 < 2 * A), abs_of_pos (Real.exp_pos _)]
    calc |b| * |Real.cos (b * x)| * (1 / (2 * A) * Real.exp (-A * x ^ 2))
      _ ≤ |b| * 1 * (1 / (2 * A) * Real.exp (-A * x ^ 2)) := by gcongr; exact Real.abs_cos_le_one _
      _ = |b| / (2 * A) * Real.exp (-A * x ^ 2) := by ring
  have hint_uv : Integrable (u * v) volume := by
    refine ((integrable_exp_neg_mul_sq hA).const_mul (1 / (2 * A))).mono'
      (by dsimp only [u, v, Pi.mul_apply]; fun_prop : Continuous (u * v)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    dsimp only [u, v, Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_div, abs_one,
      abs_of_pos (by positivity : 0 < 2 * A), abs_of_pos (Real.exp_pos _)]
    calc |Real.sin (b * x)| * (1 / (2 * A) * Real.exp (-A * x ^ 2))
      _ ≤ 1 * (1 / (2 * A) * Real.exp (-A * x ^ 2)) := by gcongr; exact Real.abs_sin_le_one _
      _ = 1 / (2 * A) * Real.exp (-A * x ^ 2) := one_mul _
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hu x) (fun x _ ↦ hv x) hint_uv' hint_u'v hint_uv
  have hlhs : (fun x : ℝ ↦ x * Real.sin (b * x) * Real.exp (-A * x ^ 2)) =
      fun x ↦ u x * v' x := funext fun x ↦ by dsimp only [u, v']; ring
  have hrhs : (fun x : ℝ ↦ u' x * v x) =
      fun x ↦ -(b / (2 * A)) * (Real.cos (b * x) * Real.exp (-A * x ^ 2)) :=
    funext fun x ↦ by dsimp only [u', v]; ring
  rw [hlhs, hibp, hrhs, integral_const_mul, neg_mul, neg_neg,
    integral_cos_mul_exp_neg_mul_sq hA, mul_assoc]

private lemma integral_I0_lower {β s : ℝ} (hβ : 1 ≤ β) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    let f₀ : ℝ → ℝ := fun u ↦ Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β u
    let C₀ : ℝ → ℝ := fun ξ₀ ↦ ∫ u : ℝ, f₀ u * f₀ (ξ₀ - u)
    Integrable (fun ξ₀ : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₀ ^ 2)) * C₀ ξ₀) volume ∧
    (1 / 12 : ℝ) ≤ ∫ ξ₀ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₀ ^ 2)) * C₀ ξ₀ := by
  intro f₀ C₀
  have hβ0 : 0 < β := by linarith
  set a : ℝ := Real.pi * β ^ 2 + 4 * Real.pi ^ 2 * s
  have ha : 0 < a := by positivity
  have hf₀_eq (u : ℝ) : f₀ u = β * Real.exp (-(a * u ^ 2)) := by
    dsimp only [f₀, a]; rw [gauss1D_def, mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hC₀_eq (ξ₀ : ℝ) : C₀ ξ₀ =
      (β ^ 2 * Real.sqrt (Real.pi / (2 * a))) * Real.exp (-(a / 2) * ξ₀ ^ 2) := by
    dsimp only [C₀]
    simp_rw [hf₀_eq, show ∀ u : ℝ, β * Real.exp (-(a * u ^ 2)) *
        (β * Real.exp (-(a * (ξ₀ - u) ^ 2))) =
      β ^ 2 * (Real.exp (-(a * u ^ 2)) * Real.exp (-(a * (ξ₀ - u) ^ 2))) from fun _ ↦ by ring]
    rw [integral_const_mul, integral_exp_neg_mul_sq_conv a ξ₀, mul_assoc]
  set B : ℝ := a / 2 + 4 * Real.pi ^ 2 * (1 / 2 - s)
  have hB : 0 < B := by
    have h1 : 0 ≤ 4 * Real.pi ^ 2 * (1 / 2 - s) := by positivity [sub_nonneg.mpr hs1]
    dsimp only [B]; linarith
  have hprod_eq : (fun ξ₀ : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₀ ^ 2)) * C₀ ξ₀) =
      fun ξ₀ ↦ (β ^ 2 * Real.sqrt (Real.pi / (2 * a))) * Real.exp (-B * ξ₀ ^ 2) := by
    ext ξ₀; rw [hC₀_eq ξ₀, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2; dsimp only [B]; ring
  rw [hprod_eq]
  refine ⟨(integrable_exp_neg_mul_sq hB).const_mul _, ?_⟩
  rw [integral_const_mul, integral_gaussian B]
  have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hβ2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ
  have ha_le : 2 * a ≤ 16 * Real.pi * β ^ 2 := by
    have h1 : 4 * Real.pi * s ≤ 7 := by nlinarith [Real.pi_lt_d2]
    have h2 : 4 * Real.pi ^ 2 * s ≤ 7 * Real.pi := by nlinarith [Real.pi_pos]
    have h3 : 7 * Real.pi ≤ 7 * Real.pi * β ^ 2 := by nlinarith [Real.pi_pos]
    dsimp only [a]; linarith
  have hB_le : B ≤ 9 * Real.pi * β ^ 2 := by
    have h1 : 2 * Real.pi ^ 2 * (1 - s) ≤ 8 * Real.pi := by nlinarith [Real.pi_pos]
    have h2 : 8 * Real.pi ≤ 8 * Real.pi * β ^ 2 := by nlinarith [Real.pi_pos]
    dsimp only [B, a]; nlinarith [Real.pi_pos]
  have hsq1 : (4 * β)⁻¹ ≤ Real.sqrt (Real.pi / (2 * a)) := by
    rw [show (4 * β)⁻¹ = Real.sqrt ((16 * β ^ 2)⁻¹) by
      rw [Real.sqrt_inv, show 16 * β ^ 2 = (4 * β) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsq2 : (3 * β)⁻¹ ≤ Real.sqrt (Real.pi / B) := by
    rw [show (3 * β)⁻¹ = Real.sqrt ((9 * β ^ 2)⁻¹) by
      rw [Real.sqrt_inv, show 9 * β ^ 2 = (3 * β) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hprod := mul_le_mul hsq1 hsq2 (by positivity) (Real.sqrt_nonneg _)
  calc (1 / 12 : ℝ) = β ^ 2 * ((4 * β)⁻¹ * (3 * β)⁻¹) := by field_simp [hβ0.ne']; ring
    _ ≤ β ^ 2 * (Real.sqrt (Real.pi / (2 * a)) * Real.sqrt (Real.pi / B)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = β ^ 2 * Real.sqrt (Real.pi / (2 * a)) * Real.sqrt (Real.pi / B) := by ring

private lemma integral_I1_lower {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    let f₁ : ℝ → ℝ := fun u ↦ Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D 1 u
    let C₁ : ℝ → ℝ := fun ξ₁ ↦ ∫ u : ℝ, f₁ u * f₁ (ξ₁ - u)
    Integrable (fun ξ₁ : ℝ ↦ (2 * Real.pi * ξ₁ * Real.sin ((Real.pi / 4) * ξ₁)) *
        Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₁ ^ 2)) * C₁ ξ₁) volume ∧
    (1 / 1000 : ℝ) ≤ ∫ ξ₁ : ℝ, (2 * Real.pi * ξ₁ * Real.sin ((Real.pi / 4) * ξ₁)) *
        Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₁ ^ 2)) * C₁ ξ₁ := by
  intro f₁ C₁
  set a : ℝ := Real.pi + 4 * Real.pi ^ 2 * s
  have ha : 0 < a := by positivity
  have hf₁_eq (u : ℝ) : f₁ u = Real.exp (-(a * u ^ 2)) := by
    dsimp only [f₁, a]; rw [gauss1D_def, one_mul, one_mul, ← Real.exp_add]; congr 1; ring
  have hC₁_eq (ξ₁ : ℝ) : C₁ ξ₁ =
      Real.sqrt (Real.pi / (2 * a)) * Real.exp (-(a / 2) * ξ₁ ^ 2) := by
    dsimp only [C₁]; simp_rw [hf₁_eq]; exact integral_exp_neg_mul_sq_conv a ξ₁
  set A : ℝ := a / 2 + 4 * Real.pi ^ 2 * (1 / 2 - s)
  have hA_ge : 1 ≤ A := by dsimp only [A, a]; nlinarith [Real.pi_gt_three]
  have hA : 0 < A := by linarith
  have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hA_le : A ≤ 36 := by dsimp only [A, a]; nlinarith [Real.pi_pos]
  have h2a_le : 2 * a ≤ 18 * Real.pi := by
    have h1 : 4 * Real.pi * s ≤ 8 := by nlinarith [Real.pi_pos]
    dsimp only [a]; nlinarith [Real.pi_pos]
  have hrew : (fun ξ₁ : ℝ ↦ (2 * Real.pi * ξ₁ * Real.sin ((Real.pi / 4) * ξ₁)) *
        Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₁ ^ 2)) * C₁ ξ₁) =
      fun ξ₁ ↦ (2 * Real.pi * Real.sqrt (Real.pi / (2 * a))) *
        (ξ₁ * Real.sin ((Real.pi / 4) * ξ₁) * Real.exp (-A * ξ₁ ^ 2)) := by
    ext ξ₁; rw [hC₁_eq ξ₁]
    have hexp : Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₁ ^ 2)) *
        Real.exp (-(a / 2) * ξ₁ ^ 2) = Real.exp (-A * ξ₁ ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp only [A]; ring
    linear_combination (2 * Real.pi * ξ₁ * Real.sin ((Real.pi / 4) * ξ₁) *
      Real.sqrt (Real.pi / (2 * a))) * hexp
  rw [hrew]
  have hint_core : Integrable (fun ξ₁ : ℝ ↦
      ξ₁ * Real.sin ((Real.pi / 4) * ξ₁) * Real.exp (-A * ξ₁ ^ 2)) volume := by
    refine (integrable_mul_exp_neg_mul_sq hA).norm.mono'
      (by fun_prop : Continuous fun ξ₁ : ℝ ↦
        ξ₁ * Real.sin ((Real.pi / 4) * ξ₁) * Real.exp (-A * ξ₁ ^ 2)).aestronglyMeasurable
      (.of_forall fun ξ₁ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc |ξ₁| * |Real.sin (Real.pi / 4 * ξ₁)| * Real.exp (-A * ξ₁ ^ 2)
      _ ≤ |ξ₁| * 1 * Real.exp (-A * ξ₁ ^ 2) := by gcongr; exact Real.abs_sin_le_one _
      _ = |ξ₁| * Real.exp (-A * ξ₁ ^ 2) := by ring
  refine ⟨hint_core.const_mul _, ?_⟩
  rw [integral_const_mul, integral_mul_sin_mul_exp_neg_mul_sq hA]
  have hsq_2a : (1 / 5 : ℝ) ≤ Real.sqrt (Real.pi / (2 * a)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  have hsq_A : (1 / 4 : ℝ) ≤ Real.sqrt (Real.pi / A) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hA]
    nlinarith [Real.pi_gt_three]
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-((Real.pi / 4) ^ 2) / (4 * A)) := by
    have harg : -((Real.pi / 4) ^ 2) / (4 * A) ≥ -(1 / 2 : ℝ) := by
      rw [ge_iff_le, neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
      nlinarith
    calc (1 / 2 : ℝ) ≤ 1 + (-(1 / 2 : ℝ)) := by norm_num
      _ ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      _ ≤ Real.exp (-((Real.pi / 4) ^ 2) / (4 * A)) := Real.exp_le_exp.mpr harg
  have hcoef : (1 / 100 : ℝ) ≤ (Real.pi / 4) / (2 * A) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_three]
  have h1 : (6 : ℝ) * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.sqrt (Real.pi / (2 * a)) :=
    mul_le_mul (by linarith [Real.pi_gt_three]) hsq_2a (by norm_num) (by positivity)
  have h2 : (1 / 100 : ℝ) * (1 / 4 : ℝ) ≤ (Real.pi / 4) / (2 * A) * Real.sqrt (Real.pi / A) :=
    mul_le_mul hcoef hsq_A (by norm_num) (by positivity)
  have h3 : ((1 / 100 : ℝ) * (1 / 4 : ℝ)) * (1 / 2 : ℝ) ≤
      (Real.pi / 4) / (2 * A) * Real.sqrt (Real.pi / A) *
        Real.exp (-((Real.pi / 4) ^ 2) / (4 * A)) :=
    mul_le_mul h2 hexp_ge (by norm_num) (by positivity)
  have h4 := mul_le_mul h1 h3 (by norm_num) (by positivity)
  linarith

private lemma integral_I2_lower {β : ℝ} (hβ : 10 ≤ β) (r : ℕ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / 2) :
    let ψ : ℝ → ℝ := fun u ↦ u * ∑ m ∈ Finset.range r,
      (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m))
    let f₂ : ℝ → ℝ := fun u ↦ Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * ψ u
    let C₂ : ℝ → ℝ := fun ξ₂ ↦ ∫ u : ℝ, f₂ u * f₂ (ξ₂ - u)
    (Real.exp (-9) / 16) * (∑ m ∈ Finset.range r,
        shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2))) ≤
      ∫ ξ₂ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₂ ^ 2)) * C₂ ξ₂ := by
  intro ψ f₂ C₂
  have hβ0 : 0 < β := by linarith
  have hψ_nn (u : ℝ) : 0 ≤ ψ u := by
    dsimp only [ψ]; rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun m _ ↦ mul_gauss1D_sub_gauss1D_nonneg hβ0 (shellFreq_pos m).le u
  have hf₂_nn (u : ℝ) : 0 ≤ f₂ u := mul_nonneg (Real.exp_pos _).le (hψ_nn u)
  have hf₂_int : Integrable f₂ volume := integrable_f2_aux hβ0 hs0 r
  have hC₂_int : Integrable C₂ volume :=
    hf₂_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf₂_int
  have hC₂_nn (ξ₂ : ℝ) : 0 ≤ C₂ ξ₂ := integral_nonneg fun u ↦ mul_nonneg (hf₂_nn u) (hf₂_nn _)
  have hlhs_int : Integrable (fun ξ₂ : ℝ ↦
      Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₂ ^ 2)) * C₂ ξ₂) volume :=
    hC₂_int.mono' ((by fun_prop : Continuous fun ξ₂ : ℝ ↦
        Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₂ ^ 2))).aestronglyMeasurable.mul
      hC₂_int.aestronglyMeasurable) (.of_forall fun ξ₂ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hC₂_nn ξ₂))]
        exact mul_le_of_le_one_left (hC₂_nn ξ₂)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [sub_nonneg.mpr hs1]))))
  set δ : ℝ := (2 * β)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 20 := by
    dsimp only [δ]; rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hf₂_even (u : ℝ) : f₂ (-u) = f₂ u := by
    dsimp only [f₂, ψ]; simp only [neg_sq, neg_mul]
    congr 1; rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : gauss1D β (-u - shellFreq m) = gauss1D β (u + shellFreq m) := by
      rw [← gauss1D_neg]; congr 1; ring
    have h2 : gauss1D β (-u + shellFreq m) = gauss1D β (u - shellFreq m) := by
      rw [← gauss1D_neg]; congr 1; ring
    rw [h1, h2]; ring
  have hf₂_near (m : ℕ) (hm : m ∈ Finset.range r) (u : ℝ) (hu : |u - shellFreq m| ≤ 2 * δ) :
      (β / 4) * shellFreq m * Real.exp (-Real.pi) *
        Real.exp (-(16 * Real.pi ^ 2 * s * shellFreq m ^ 2)) ≤ f₂ u := by
    have hk4 := four_le_shellFreq m
    have hu_ge : shellFreq m / 2 ≤ u := by linarith [(abs_le.mp hu).1]
    have hu_le : u ≤ 2 * shellFreq m := by linarith [(abs_le.mp hu).2]
    have hterm_ge : (β / 2) * Real.exp (-Real.pi) ≤
        gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m) := by
      have h1 : β * Real.exp (-Real.pi) ≤ gauss1D β (u - shellFreq m) := by
        rw [gauss1D_def]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ0.le
        have hbu : |β * (u - shellFreq m)| ≤ 1 := by
          rw [abs_mul, abs_of_pos hβ0]
          calc β * |u - shellFreq m| ≤ β * (2 * δ) := mul_le_mul_of_nonneg_left hu hβ0.le
            _ = 1 := by dsimp only [δ]; field_simp [hβ0.ne']
        have hsq : (β * (u - shellFreq m)) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (β * (u - shellFreq m))]
        nlinarith [Real.pi_pos]
      have h2 : gauss1D β (u + shellFreq m) ≤ (β / 2) * Real.exp (-Real.pi) := by
        rw [gauss1D_def]
        have harg : Real.pi + 1 ≤ Real.pi * (β * (u + shellFreq m)) ^ 2 := by
          have hsum : (4 : ℝ) ≤ u + shellFreq m := by linarith
          have hbus : (40 : ℝ) ≤ β * (u + shellFreq m) := by nlinarith
          have hsq : (1600 : ℝ) ≤ (β * (u + shellFreq m)) ^ 2 := by nlinarith
          nlinarith [Real.pi_gt_three]
        have hexp : Real.exp (-(Real.pi * (β * (u + shellFreq m)) ^ 2)) ≤
            (1 / 2 : ℝ) * Real.exp (-Real.pi) := by
          rw [show (1 / 2 : ℝ) * Real.exp (-Real.pi) = Real.exp (-Real.pi) / 2 by ring,
            le_div_iff₀ zero_lt_two,
            show Real.exp (-(Real.pi * (β * (u + shellFreq m)) ^ 2)) * 2 ≤ Real.exp (-Real.pi) ↔
              2 ≤ Real.exp (-Real.pi) * Real.exp (Real.pi * (β * (u + shellFreq m)) ^ 2) by
                rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]]
          rw [← Real.exp_add]
          calc (2 : ℝ) = 1 + 1 := by norm_num
            _ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            _ ≤ Real.exp (-Real.pi + Real.pi * (β * (u + shellFreq m)) ^ 2) :=
                Real.exp_le_exp.mpr (by linarith)
        calc β * Real.exp (-(Real.pi * (β * (u + shellFreq m)) ^ 2))
          _ ≤ β * ((1 / 2 : ℝ) * Real.exp (-Real.pi)) := mul_le_mul_of_nonneg_left hexp hβ0.le
          _ = β / 2 * Real.exp (-Real.pi) := by ring
      linarith
    have hψ_ge : (β / 4) * shellFreq m * Real.exp (-Real.pi) ≤ ψ u := by
      dsimp only [ψ]; rw [Finset.mul_sum]
      refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦
        mul_gauss1D_sub_gauss1D_nonneg hβ0 (shellFreq_pos j).le u) hm)
      calc (β / 4) * shellFreq m * Real.exp (-Real.pi)
        _ = (shellFreq m / 2) * ((β / 2) * Real.exp (-Real.pi)) := by ring
        _ ≤ u * (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m)) :=
            mul_le_mul hu_ge hterm_ge (by positivity) (by linarith)
    have hexp_ge : Real.exp (-(16 * Real.pi ^ 2 * s * shellFreq m ^ 2)) ≤
        Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hu2 : u ^ 2 ≤ 4 * shellFreq m ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hu2 (by positivity : 0 ≤ 4 * Real.pi ^ 2 * s)]
    dsimp only [f₂]
    calc (β / 4) * shellFreq m * Real.exp (-Real.pi) *
          Real.exp (-(16 * Real.pi ^ 2 * s * shellFreq m ^ 2))
      _ = Real.exp (-(16 * Real.pi ^ 2 * s * shellFreq m ^ 2)) *
            ((β / 4) * shellFreq m * Real.exp (-Real.pi)) := by ring
      _ ≤ Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * ψ u :=
          mul_le_mul hexp_ge hψ_ge (by positivity) (Real.exp_pos _).le
  let J : ℕ → Set ℝ := fun m ↦ Ioo (shellFreq m - δ) (shellFreq m + δ)
  have hJ_disj : PairwiseDisjoint (↑(Finset.range r) : Set ℕ) J := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro u ⟨hu1, hu2⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h4 : 4 * shellFreq m₁ ≤ shellFreq m₂ := by
        rw [shellFreq_def, shellFreq_def, ← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [four_le_shellFreq m₁, hu1.2, hu2.1]
    · have h4 : 4 * shellFreq m₂ ≤ shellFreq m₁ := by
        rw [shellFreq_def, shellFreq_def, ← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [four_le_shellFreq m₂, hu1.1, hu2.2]
  have hC₂_ge (ξ₂ : ℝ) (hξ₂ : ξ₂ ∈ Ioo (-δ) δ) :
      (β / 16) * Real.exp (-(2 * Real.pi)) *
        ∑ m ∈ Finset.range r,
          shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2)) ≤ C₂ ξ₂ := by
    have hprod_int : Integrable (fun u : ℝ ↦ f₂ u * f₂ (ξ₂ - u)) volume := by
      have hbdd : ∃ M, ∀ u, f₂ u ≤ M := by
        refine ⟨∑ m ∈ Finset.range r, (2 * shellFreq m + 2) * β, fun u ↦ ?_⟩
        dsimp only [f₂, ψ]
        have h1 : Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        calc Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) *
              (u * ∑ m ∈ Finset.range r,
                (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m)))
          _ ≤ 1 * (|u| * ∑ m ∈ Finset.range r,
                (gauss1D β (u - shellFreq m) + gauss1D β (u + shellFreq m))) := by
              refine mul_le_mul h1 ?_ (hψ_nn u) zero_le_one
              calc u * ∑ m ∈ Finset.range r,
                      (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m))
                _ ≤ |u| * |∑ m ∈ Finset.range r,
                      (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m))| := by
                    rw [← abs_mul]; exact le_abs_self _
                _ ≤ |u| * ∑ m ∈ Finset.range r,
                      (gauss1D β (u - shellFreq m) + gauss1D β (u + shellFreq m)) := by
                    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun m _ ↦ (abs_sub _ _).trans_eq ?_)) (abs_nonneg _)
                    rw [abs_of_nonneg (gauss1D_nonneg hβ0.le _),
                      abs_of_nonneg (gauss1D_nonneg hβ0.le _)]
          _ = ∑ m ∈ Finset.range r,
                (|u| * gauss1D β (u - shellFreq m) + |u| * gauss1D β (u + shellFreq m)) := by
              rw [one_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ m ∈ Finset.range r, (2 * shellFreq m + 2) * β := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              have hpt (k : ℝ) : |u| * gauss1D β (u - k) ≤ (|k| + 1) * β := by
                have htri : |u| ≤ |u - k| + |k| := by
                  simpa [sub_add_cancel] using abs_add_le (u - k) k
                have hg1 : gauss1D β (u - k) ≤ β := by
                  rw [gauss1D_def]
                  exact mul_le_of_le_one_right hβ0.le
                    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
                have hgu : |u - k| * gauss1D β (u - k) ≤ 1 := by
                  rw [gauss1D_def,
                    show |u - k| * (β * Real.exp (-(Real.pi * (β * (u - k)) ^ 2))) =
                      |β * (u - k)| * Real.exp (-(Real.pi * (β * (u - k)) ^ 2)) by
                        rw [abs_mul, abs_of_pos hβ0]; ring,
                    Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
                  have hadd := Real.add_one_le_exp (Real.pi * (β * (u - k)) ^ 2)
                  have hsq : (β * (u - k)) ^ 2 = |β * (u - k)| ^ 2 := (sq_abs _).symm
                  nlinarith [sq_nonneg (|β * (u - k)| - 1 / 2), Real.pi_gt_three, hsq]
                have := mul_le_mul_of_nonneg_right htri (gauss1D_nonneg hβ0.le (u - k))
                have := mul_le_mul_of_nonneg_left hg1 (abs_nonneg k)
                nlinarith
              have hp1 := hpt (shellFreq m); have hp2 := hpt (-shellFreq m)
              rw [sub_neg_eq_add, abs_neg] at hp2
              rw [abs_of_pos (shellFreq_pos m)] at hp1 hp2; linarith
      obtain ⟨M, hM⟩ := hbdd
      refine (hf₂_int.const_mul M).mono'
        (by dsimp only [f₂, ψ]; simp_rw [gauss1D_def]; fun_prop :
          Continuous fun u : ℝ ↦ f₂ u * f₂ (ξ₂ - u)).aestronglyMeasurable (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hf₂_nn u) (hf₂_nn _)), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (hf₂_nn u)
    have hUnion : ∑ m ∈ Finset.range r, ∫ u in J m, f₂ u * f₂ (ξ₂ - u) ≤ C₂ ξ₂ := by
      rw [← integral_biUnion_finset (Finset.range r) (fun _ _ ↦ measurableSet_Ioo) hJ_disj
        (fun _ _ ↦ hprod_int.integrableOn)]
      exact setIntegral_le_integral hprod_int (.of_forall fun u ↦ mul_nonneg (hf₂_nn u) (hf₂_nn _))
    refine le_trans ?_ hUnion
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    set c : ℝ := (β / 4) * shellFreq m * Real.exp (-Real.pi) *
      Real.exp (-(16 * Real.pi ^ 2 * s * shellFreq m ^ 2))
    have hconst : ∫ _u in J m, c ^ 2 = (2 * δ) * c ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
    have hle_Jm : (2 * δ) * c ^ 2 ≤ ∫ u in J m, f₂ u * f₂ (ξ₂ - u) := by
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        hprod_int.integrableOn measurableSet_Ioo fun u hu ↦ ?_
      have hu1 : |u - shellFreq m| ≤ 2 * δ := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      have hu2 : |(u - ξ₂) - shellFreq m| ≤ 2 * δ := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hξ₂.1, hξ₂.2]
      have hf1 := hf₂_near m hm u hu1
      have hf2 : c ≤ f₂ (ξ₂ - u) := by
        rw [show ξ₂ - u = -(u - ξ₂) by ring, hf₂_even]
        exact hf₂_near m hm (u - ξ₂) hu2
      have hc_nn : 0 ≤ c := by dsimp only [c]; positivity [shellFreq_pos m]
      rw [sq]; exact mul_le_mul hf1 hf2 hc_nn (hf₂_nn u)
    refine le_trans ?_ hle_Jm
    have heq : (2 * δ) * c ^ 2 = (β / 16) * Real.exp (-(2 * Real.pi)) *
        (shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2))) := by
      dsimp only [c, δ]
      have he1 : Real.exp (-Real.pi) ^ 2 = Real.exp (-(2 * Real.pi)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(16 * Real.pi ^ 2 * s * shellFreq m ^ 2)) ^ 2 =
          Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc 2 * (2 * β)⁻¹ * ((β / 4) * shellFreq m * Real.exp (-Real.pi) *
              Real.exp (-(16 * Real.pi ^ 2 * s * shellFreq m ^ 2))) ^ 2
        _ = (2 * (2 * β)⁻¹ * (β / 4) ^ 2) * Real.exp (-Real.pi) ^ 2 *
              (shellFreq m ^ 2 * Real.exp (-(16 * Real.pi ^ 2 * s * shellFreq m ^ 2)) ^ 2) := by
            ring
        _ = (β / 16) * Real.exp (-(2 * Real.pi)) *
              (shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2))) := by
            rw [he1, he2]; field_simp [hβ0.ne']; ring
    rw [heq]
  have hIoo_le : ∫ ξ₂ in Ioo (-δ) δ,
        Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₂ ^ 2)) * C₂ ξ₂ ≤
      ∫ ξ₂ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₂ ^ 2)) * C₂ ξ₂ :=
    setIntegral_le_integral hlhs_int
      (.of_forall fun ξ₂ ↦ mul_nonneg (Real.exp_pos _).le (hC₂_nn ξ₂))
  refine le_trans ?_ hIoo_le
  set Ssum : ℝ := ∑ m ∈ Finset.range r,
    shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2))
  have hSsum_nn : 0 ≤ Ssum := Finset.sum_nonneg fun m _ ↦ by positivity [shellFreq_pos m]
  have hconst_int : ∫ _ξ₂ in Ioo (-δ) δ,
        Real.exp (-1) * ((β / 16) * Real.exp (-(2 * Real.pi)) * Ssum) =
      (2 * δ) * (Real.exp (-1) * ((β / 16) * Real.exp (-(2 * Real.pi)) * Ssum)) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
  have hmono : (2 * δ) * (Real.exp (-1) * ((β / 16) * Real.exp (-(2 * Real.pi)) * Ssum)) ≤
      ∫ ξ₂ in Ioo (-δ) δ, Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₂ ^ 2)) * C₂ ξ₂ := by
    rw [← hconst_int]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      hlhs_int.integrableOn measurableSet_Ioo fun ξ₂ hξ₂ ↦ ?_
    have hξ2_sq : ξ₂ ^ 2 ≤ δ ^ 2 := by
      have hab : |ξ₂| ≤ δ := abs_le.mpr ⟨hξ₂.1.le, hξ₂.2.le⟩
      rw [← sq_abs ξ₂]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₂ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₂ ^ 2 ≤ 2 * Real.pi ^ 2 * δ ^ 2 := by
        have hstep : 4 * Real.pi ^ 2 * (1 / 2 - s) ≤ 2 * Real.pi ^ 2 := by
          nlinarith [Real.pi_pos]
        exact mul_le_mul hstep hξ2_sq (sq_nonneg ξ₂) (by positivity)
      have h2 : 2 * Real.pi ^ 2 * δ ^ 2 ≤ 1 := by
        have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
        have hd2 : δ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le 2
        nlinarith [sq_nonneg δ]
      linarith
    exact mul_le_mul hexp_ge (hC₂_ge ξ₂ hξ₂) (by positivity) (Real.exp_pos _).le
  refine le_trans ?_ hmono
  have hsimpl : (2 * δ) * (Real.exp (-1) * ((β / 16) * Real.exp (-(2 * Real.pi)) * Ssum)) =
      (Real.exp (-(1 + 2 * Real.pi)) / 16) * Ssum := by
    dsimp only [δ]
    rw [show Real.exp (-1) * ((β / 16) * Real.exp (-(2 * Real.pi)) * Ssum) =
        (β / 16) * (Real.exp (-1) * Real.exp (-(2 * Real.pi))) * Ssum by ring,
      ← Real.exp_add, show (-1 : ℝ) + -(2 * Real.pi) = -(1 + 2 * Real.pi) by ring]
    field_simp [hβ0.ne']
  rw [hsimpl]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (by norm_num)) hSsum_nn
  linarith [Real.pi_lt_four]

private lemma integral_Ioo_half_shellFreq_sq_exp_ge (m : ℕ) :
    (1 / (64 * Real.pi ^ 2) : ℝ) ≤
      ∫ s in Ioo (0 : ℝ) (1 / 2),
        shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2)) := by
  set a : ℝ := 32 * Real.pi ^ 2 * shellFreq m ^ 2
  have ha : 0 < a := by positivity [shellFreq_pos m]
  have hrew : (fun s : ℝ ↦ shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2))) =
      fun s ↦ shellFreq m ^ 2 * Real.exp (-a * s) :=
    funext fun s ↦ by dsimp only [a]; ring_nf
  rw [hrew, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hint : ∫ s in (0 : ℝ)..(1 / 2), Real.exp (-a * s) = (1 - Real.exp (-a * (1 / 2))) / a := by
    have hderiv (x : ℝ) : HasDerivAt (fun t : ℝ ↦ -(1 / a) * Real.exp (-a * t))
        (Real.exp (-a * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      have h2 := ((Real.hasDerivAt_exp _).comp x h1).const_mul (-(1 / a))
      refine h2.congr_deriv ?_; field_simp [ha.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-a * s)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]; ring
  rw [hint]
  have hexp_le : Real.exp (-a * (1 / 2)) ≤ 1 / 2 := by
    have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hk : (16 : ℝ) ≤ shellFreq m ^ 2 := by nlinarith [four_le_shellFreq m]
    have ha2 : 2 ≤ a * (1 / 2) := by dsimp only [a]; nlinarith
    rw [neg_mul, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) zero_lt_two]
    linarith [Real.add_one_le_exp (a * (1 / 2))]
  calc (1 / (64 * Real.pi ^ 2) : ℝ)
      = shellFreq m ^ 2 * ((1 / 2 : ℝ) / a) := by
          dsimp only [a]; field_simp [Real.pi_ne_zero, (shellFreq_pos m).ne']; ring
    _ ≤ shellFreq m ^ 2 * ((1 - Real.exp (-a * (1 / 2))) / a) := by gcongr; linarith

private lemma integral_abs_mul_C0_le {β s : ℝ} (hβ : 0 < β) (hs0 : 0 ≤ s) :
    let f₀ : ℝ → ℝ := fun u ↦ Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β u
    let C₀ : ℝ → ℝ := fun ξ₀ ↦ ∫ u : ℝ, f₀ u * f₀ (ξ₀ - u)
    Integrable (fun ξ₀ : ℝ ↦ |ξ₀| * C₀ ξ₀) volume ∧
    ∫ ξ₀ : ℝ, |ξ₀| * C₀ ξ₀ ≤ 4 * β⁻¹ := by
  intro f₀ C₀
  set a : ℝ := Real.pi * β ^ 2 + 4 * Real.pi ^ 2 * s
  have ha : 0 < a := by positivity
  have hf₀_eq (u : ℝ) : f₀ u = β * Real.exp (-(a * u ^ 2)) := by
    dsimp only [f₀, a]; rw [gauss1D_def, mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hC₀_eq (ξ₀ : ℝ) : C₀ ξ₀ =
      (β ^ 2 * Real.sqrt (Real.pi / (2 * a))) * Real.exp (-(a / 2) * ξ₀ ^ 2) := by
    dsimp only [C₀]
    simp_rw [hf₀_eq, show ∀ u : ℝ, β * Real.exp (-(a * u ^ 2)) *
        (β * Real.exp (-(a * (ξ₀ - u) ^ 2))) =
      β ^ 2 * (Real.exp (-(a * u ^ 2)) * Real.exp (-(a * (ξ₀ - u) ^ 2))) from fun _ ↦ by ring]
    rw [integral_const_mul, integral_exp_neg_mul_sq_conv a ξ₀, mul_assoc]
  have habs_int : Integrable (fun ξ₀ : ℝ ↦ |ξ₀| * C₀ ξ₀) volume := by
    have h1 := (integrable_mul_exp_neg_mul_sq (by positivity : 0 < a / 2)).norm.const_mul
      (β ^ 2 * Real.sqrt (Real.pi / (2 * a)))
    refine h1.congr (.of_forall fun ξ₀ ↦ ?_)
    dsimp only
    rw [hC₀_eq ξ₀, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
  refine ⟨habs_int, ?_⟩
  have hC₀_le (ξ₀ : ℝ) : C₀ ξ₀ ≤ β * Real.exp (-(Real.pi / 2) * (β * ξ₀) ^ 2) := by
    rw [hC₀_eq ξ₀]
    have hsq : Real.sqrt (Real.pi / (2 * a)) ≤ β⁻¹ := by
      rw [show β⁻¹ = Real.sqrt (β ^ 2)⁻¹ by rw [Real.sqrt_inv, Real.sqrt_sq hβ.le]]
      refine Real.sqrt_le_sqrt ?_
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      dsimp only [a]; nlinarith [Real.pi_pos]
    have hexp : Real.exp (-(a / 2) * ξ₀ ^ 2) ≤ Real.exp (-(Real.pi / 2) * (β * ξ₀) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 0 ≤ 2 * Real.pi ^ 2 * s * ξ₀ ^ 2 := by positivity
      dsimp only [a]; linarith [show -(Real.pi / 2) * (β * ξ₀) ^ 2 -
        (-((Real.pi * β ^ 2 + 4 * Real.pi ^ 2 * s) / 2) * ξ₀ ^ 2) =
        2 * Real.pi ^ 2 * s * ξ₀ ^ 2 by ring]
    calc (β ^ 2 * Real.sqrt (Real.pi / (2 * a))) * Real.exp (-(a / 2) * ξ₀ ^ 2)
      _ ≤ (β ^ 2 * β⁻¹) * Real.exp (-(Real.pi / 2) * (β * ξ₀) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hexp (Real.exp_pos _).le
            (by positivity)
      _ = β * Real.exp (-(Real.pi / 2) * (β * ξ₀) ^ 2) := by field_simp [hβ.ne']
  have hdom_int : Integrable (fun ξ₀ : ℝ ↦
      |ξ₀| * (β * Real.exp (-(Real.pi / 2) * (β * ξ₀) ^ 2))) volume := by
    have h := (integrable_mul_exp_neg_mul_sq
      (by positivity : 0 < (Real.pi / 2) * β ^ 2)).norm.const_mul β
    refine h.congr (.of_forall fun ξ₀ ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-((Real.pi / 2) * β ^ 2) * ξ₀ ^ 2) =
        Real.exp (-(Real.pi / 2) * (β * ξ₀) ^ 2) := by congr 1; ring
    rw [hexp]; ring
  calc ∫ ξ₀ : ℝ, |ξ₀| * C₀ ξ₀
    _ ≤ ∫ ξ₀ : ℝ, |ξ₀| * (β * Real.exp (-(Real.pi / 2) * (β * ξ₀) ^ 2)) :=
        integral_mono habs_int hdom_int fun ξ₀ ↦
          mul_le_mul_of_nonneg_left (hC₀_le ξ₀) (abs_nonneg _)
    _ = β⁻¹ * ∫ u : ℝ, |u| * Real.exp (-(Real.pi / 2) * u ^ 2) := by
        have hrew : (fun ξ₀ : ℝ ↦ |ξ₀| * (β * Real.exp (-(Real.pi / 2) * (β * ξ₀) ^ 2))) =
            fun ξ₀ ↦ |β * ξ₀| * Real.exp (-(Real.pi / 2) * (β * ξ₀) ^ 2) := by
          ext ξ₀; rw [abs_mul, abs_of_pos hβ]; ring
        rw [hrew, Measure.integral_comp_mul_left
          (fun u : ℝ ↦ |u| * Real.exp (-(Real.pi / 2) * u ^ 2)) β,
          abs_of_pos (inv_pos.mpr hβ), smul_eq_mul]
    _ ≤ β⁻¹ * 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpt (u : ℝ) : |u| * Real.exp (-(Real.pi / 2) * u ^ 2) ≤
            Real.exp (-(Real.pi / 4) * u ^ 2) := by
          have hu : |u| ≤ Real.exp ((Real.pi / 4) * u ^ 2) := by
            have hadd := Real.add_one_le_exp ((Real.pi / 4) * u ^ 2)
            have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
            nlinarith [sq_nonneg (|u| - 2 / 3), Real.pi_gt_three, hsq]
          calc |u| * Real.exp (-(Real.pi / 2) * u ^ 2)
            _ ≤ Real.exp ((Real.pi / 4) * u ^ 2) * Real.exp (-(Real.pi / 2) * u ^ 2) :=
                mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
            _ = Real.exp (-(Real.pi / 4) * u ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        have hlhs_i : Integrable (fun u : ℝ ↦ |u| * Real.exp (-(Real.pi / 2) * u ^ 2)) volume :=
          (integrable_mul_exp_neg_mul_sq (by positivity : 0 < Real.pi / 2)).norm.congr
            (.of_forall fun u ↦ by
              dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
        calc ∫ u : ℝ, |u| * Real.exp (-(Real.pi / 2) * u ^ 2)
          _ ≤ ∫ u : ℝ, Real.exp (-(Real.pi / 4) * u ^ 2) :=
              integral_mono hlhs_i (integrable_exp_neg_mul_sq (by positivity)) hpt
          _ = 2 := by
              rw [integral_gaussian (Real.pi / 4),
                show Real.pi / (Real.pi / 4) = 4 by field_simp [Real.pi_ne_zero],
                show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
          _ ≤ 4 := by norm_num
    _ = 4 * β⁻¹ := mul_comm _ _

theorem integral_f2_le {β : ℝ} (hβ : 1 ≤ β) (r : ℕ) {s : ℝ} (hs0 : 0 ≤ s) :
    ∫ u : ℝ, Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) *
        (u * ∑ m ∈ Finset.range r, (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m))) ≤
      3 * (∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) +
        8 * β⁻¹ := by
  have hβ0 : 0 < β := by linarith
  have hint_sh (k : ℝ) : Integrable (fun u : ℝ ↦
      |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u - k)) volume := by
    have hd : Integrable (fun u : ℝ ↦ (|u - k| + |k|) * gauss1D β (u - k)) volume :=
      (((integrable_abs_mul_gauss1D hβ0).comp_sub_right k).add
        (((integrable_gauss1D hβ0).comp_sub_right k).const_mul |k|)).congr
        (.of_forall fun _ ↦ by simp [add_mul])
    refine hd.mono' (by simp_rw [gauss1D_def]; fun_prop : Continuous fun u : ℝ ↦
      |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u - k)).aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity [gauss1D_nonneg hβ0.le (u - k)])]
    have he : Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u - k)
      _ ≤ |u| * 1 * gauss1D β (u - k) := by gcongr; exact gauss1D_nonneg hβ0.le _
      _ ≤ (|u - k| + |k|) * gauss1D β (u - k) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right
            (by simpa [sub_add_cancel] using abs_add_le (u - k) k) (gauss1D_nonneg hβ0.le _)
  have hint_m (m : ℕ) : Integrable (fun u : ℝ ↦
      |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u - shellFreq m) +
      |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u + shellFreq m)) volume :=
    (hint_sh (shellFreq m)).add ((hint_sh (-shellFreq m)).congr
      (.of_forall fun _ ↦ by simp [sub_neg_eq_add]))
  have hdom : Integrable (fun u : ℝ ↦ ∑ m ∈ Finset.range r,
      (|u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u - shellFreq m) +
       |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u + shellFreq m))) volume :=
    integrable_finsetSum _ fun m _ ↦ hint_m m
  have hpt (u : ℝ) : Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) *
      (u * ∑ m ∈ Finset.range r, (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m))) ≤
      ∑ m ∈ Finset.range r,
        (|u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u - shellFreq m) +
         |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u + shellFreq m)) := by
    calc Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * (u * ∑ m ∈ Finset.range r,
            (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m)))
      _ ≤ Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * (|u| * |∑ m ∈ Finset.range r,
            (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m))|) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * (|u| * ∑ m ∈ Finset.range r,
            (gauss1D β (u - shellFreq m) + gauss1D β (u + shellFreq m))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦
              (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (gauss1D_nonneg hβ0.le _),
                abs_of_nonneg (gauss1D_nonneg hβ0.le _)]))) (abs_nonneg _)) (Real.exp_pos _).le
      _ = ∑ m ∈ Finset.range r,
            (|u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u - shellFreq m) +
             |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u + shellFreq m)) := by
          rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  calc ∫ u : ℝ, Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) *
          (u * ∑ m ∈ Finset.range r, (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m)))
    _ ≤ ∫ u : ℝ, ∑ m ∈ Finset.range r,
          (|u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u - shellFreq m) +
           |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u + shellFreq m)) :=
        integral_mono (integrable_f2_aux hβ0 hs0 r) hdom hpt
    _ = ∑ m ∈ Finset.range r, 2 * ∫ u : ℝ,
          |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u - shellFreq m) := by
        rw [integral_finsetSum _ fun m _ ↦ hint_m m]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_add (hint_sh (shellFreq m))
          ((hint_sh (-shellFreq m)).congr (.of_forall fun _ ↦ by simp [sub_neg_eq_add]))]
        have hsym : ∫ u : ℝ, |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) *
              gauss1D β (u + shellFreq m) =
            ∫ u : ℝ, |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) *
              gauss1D β (u - shellFreq m) := by
          rw [← integral_neg_eq_self (fun u : ℝ ↦
            |u| * Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β (u - shellFreq m)) volume]
          refine integral_congr_ae (.of_forall fun u ↦ ?_)
          have h1 : gauss1D β (-u - shellFreq m) = gauss1D β (u + shellFreq m) := by
            rw [← gauss1D_neg]; congr 1; ring
          simp [h1]
        rw [hsym]; ring
    _ ≤ ∑ m ∈ Finset.range r, 2 * ((3 / 2) * shellFreq m *
          Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)) + 4 * (β * shellFreq m)⁻¹) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          (integral_abs_mul_exp_mul_gauss1D_shift_le hβ (four_le_shellFreq m) hs0) zero_le_two
    _ = 3 * (∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) +
          8 * β⁻¹ * (∑ m ∈ Finset.range r, (shellFreq m)⁻¹) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_inv]
        congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ ≤ 3 * (∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) +
          8 * β⁻¹ := by
        linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 8 * β⁻¹) (sum_inv_shellFreq_le r)]

private lemma integral_conv_self_eq_sq {g : ℝ → ℝ} (hg : Integrable g volume) :
    ∫ x : ℝ, (∫ u : ℝ, g u * g (x - u)) = (∫ u : ℝ, g u) ^ 2 := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ g p.2 * g (p.1 - p.2)) (volume.prod volume) :=
    hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg
  rw [← integral_prod (fun p : ℝ × ℝ ↦ g p.2 * g (p.1 - p.2)) hprod, integral_prod_symm _ hprod]
  simp_rw [integral_const_mul, integral_sub_right_eq_self g, integral_mul_const, sq]

theorem integral_sq_S1_shift_half_le (β : ℝ) (r : ℕ) {t : ℝ} (ht : t ≤ 1) :
    ∫ s in Ioo (0 : ℝ) t,
      (3 * (∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) +
        8 * β⁻¹) ^ 2 ≤
      18 * (r : ℝ) + 128 * β⁻¹ ^ 2 := by
  set S₁ : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range r,
    shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))
  have h1 : ∫ s in Ioo (0 : ℝ) t, (3 * S₁ s + 8 * β⁻¹) ^ 2 ≤
      ∫ s in Ioo (0 : ℝ) 1, (3 * S₁ s + 8 * β⁻¹) ^ 2 :=
    setIntegral_mono_set (((by dsimp only [S₁]; fun_prop : Continuous fun s ↦
      (3 * S₁ s + 8 * β⁻¹) ^ 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall (Ioo_subset_Ioo_right ht))
  refine h1.trans ?_
  have hS1_sq1 : IntegrableOn (fun s ↦ S₁ s ^ 2) (Ioo (0 : ℝ) 1) volume :=
    ((by dsimp only [S₁]; fun_prop : Continuous fun s ↦ S₁ s ^ 2).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hdom1 : IntegrableOn (fun s ↦ 18 * S₁ s ^ 2 + 128 * β⁻¹ ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (hS1_sq1.const_mul 18).add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  calc ∫ s in Ioo (0 : ℝ) 1, (3 * S₁ s + 8 * β⁻¹) ^ 2
    _ ≤ ∫ s in Ioo (0 : ℝ) 1, (18 * S₁ s ^ 2 + 128 * β⁻¹ ^ 2) :=
        setIntegral_mono_on (((by dsimp only [S₁]; fun_prop : Continuous fun s ↦
          (3 * S₁ s + 8 * β⁻¹) ^ 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
          hdom1 measurableSet_Ioo fun s _ ↦ by nlinarith [sq_nonneg (3 * S₁ s - 8 * β⁻¹)]
    _ = 18 * (∫ s in Ioo (0 : ℝ) 1, S₁ s ^ 2) + 128 * β⁻¹ ^ 2 := by
        rw [integral_add (hS1_sq1.const_mul 18)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)), integral_const_mul]; simp
    _ ≤ 18 * (r : ℝ) + 128 * β⁻¹ ^ 2 := by linarith [integral_sum_lacunary_sq_le r]

end OneDimHelpers

/-! ### 2. Driving `(0, 0, 1)` physical-space lower bound at `t_* = 1 / 2` -/

section DrivingLowerBound

private lemma eval_weightedOseenSlice_001_half_lower (α₀ : ℝ) {γ β : ℝ} (hγ0 : 0 ≤ γ)
    (hβ : 10 ≤ β) (r : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    let hβ0 : 0 < β := by linarith
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 / 8)
    (Real.exp (-9) / (192000 : ℝ)) * α₀ ^ 2 * γ *
        (∑ m ∈ Finset.range r,
          shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2))) -
      4 * Real.pi * β⁻¹ * α₀ ^ 2 * γ *
        (3 * (∑ m ∈ Finset.range r,
          shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) + 8 * β⁻¹) ^ 2 ≤
    (evalUnweightedFourierInvCLM hβ0.le (by norm_num : (1 / 2 : ℝ) ≤ 2) x₀
      (weightedOseenSlice β 0 0 1 (1 / 2) s (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1))).re := by
  intro hβ0 U₁ x₀
  have hβ1 : 1 ≤ β := by linarith
  have hcl : (clamp01Icc s).1 = s := clamp01_eq_of_mem ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩
  have hs2 : s ≤ 2 := hs.2.le.trans (by norm_num)
  let ψ : ℝ → ℝ := fun u ↦ u * ∑ m ∈ Finset.range r,
    (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m))
  have hψ_nn (u : ℝ) : 0 ≤ ψ u := by
    dsimp only [ψ]; rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun m _ ↦ mul_gauss1D_sub_gauss1D_nonneg hβ0 (shellFreq_pos m).le u
  let f₀ : ℝ → ℝ := fun u ↦ Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D β u
  let f₁ : ℝ → ℝ := fun u ↦ Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * gauss1D 1 u
  let f₂ : ℝ → ℝ := fun u ↦ Real.exp (-(4 * Real.pi ^ 2 * s * u ^ 2)) * ψ u
  let C₀ : ℝ → ℝ := fun ξ₀ ↦ ∫ u : ℝ, f₀ u * f₀ (ξ₀ - u)
  let C₁ : ℝ → ℝ := fun ξ₁ ↦ ∫ u : ℝ, f₁ u * f₁ (ξ₁ - u)
  let C₂ : ℝ → ℝ := fun ξ₂ ↦ ∫ u : ℝ, f₂ u * f₂ (ξ₂ - u)
  have hf₀_int : Integrable f₀ volume :=
    (integrable_gauss1D hβ0).mono'
      (by dsimp only [f₀]; simp_rw [gauss1D_def]; fun_prop : Continuous f₀).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))]
        exact mul_le_of_le_one_left (gauss1D_nonneg hβ0.le _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [hs.1.le]))))
  have hf₁_int : Integrable f₁ volume :=
    (integrable_gauss1D one_pos).mono'
      (by dsimp only [f₁]; simp_rw [gauss1D_def]; fun_prop : Continuous f₁).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg zero_le_one _))]
        exact mul_le_of_le_one_left (gauss1D_nonneg zero_le_one _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [hs.1.le]))))
  have hf₂_int : Integrable f₂ volume := integrable_f2_aux hβ0 hs.1.le r
  have hC₀_int : Integrable C₀ volume := hf₀_int.integrable_convolution (.mul ℝ ℝ) hf₀_int
  have hC₁_int : Integrable C₁ volume := hf₁_int.integrable_convolution (.mul ℝ ℝ) hf₁_int
  have hC₂_int : Integrable C₂ volume := hf₂_int.integrable_convolution (.mul ℝ ℝ) hf₂_int
  have hC₀_nn (ξ₀ : ℝ) : 0 ≤ C₀ ξ₀ :=
    integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))
      (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))
  have hC₁_nn (ξ₁ : ℝ) : 0 ≤ C₁ ξ₁ :=
    integral_nonneg fun _ ↦ mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg zero_le_one _))
      (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg zero_le_one _))
  have hC₂_nn (ξ₂ : ℝ) : 0 ≤ C₂ ξ₂ :=
    integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (hψ_nn _))
      (mul_nonneg (Real.exp_pos _).le (hψ_nn _))
  have hnorm_split (t : ℝ) (ξ : E3) :
      Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) =
        Real.exp (-(4 * Real.pi ^ 2 * t * ξ 0 ^ 2)) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ξ 1 ^ 2)) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) := by
    rw [EuclideanSpace.norm_sq_eq, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; ring
  have hu0 : unweightFun β s (U₁ (clamp01Icc s) 0) =ᵐ[volume]
      fun ξ : E3 ↦ ((α₀ * (f₀ (ξ 0) * f₁ (ξ 1) * f₂ (ξ 2)) : ℝ) : ℂ) := by
    filter_upwards [coeFn_inflationLinearLp α₀ γ hβ0 r (clamp01Icc s) 0] with ξ hξ
    change (Real.exp (-((2 - s) * β * |ξ 0|)) : ℂ) * U₁ (clamp01Icc s) 0 ξ = _
    rw [inflationLinearPath_apply, hξ, hcl]
    rw [inflationLinearFun_apply]
    rw [inflationFreqSchwartz_zero_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -((2 - s) * β * |ξ 0|) + ((2 - s) * β * |ξ 0| - 4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) =
        -(4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) by ring,
      ← Complex.ofReal_mul, hnorm_split s ξ]
    congr 1; dsimp only [f₀, f₁, f₂, ψ]; ring
  have hu1 : unweightFun β s (U₁ (clamp01Icc s) 1) =ᵐ[volume]
      fun ξ : E3 ↦ ((α₀ * γ * (f₀ (ξ 0) * f₁ (ξ 1) * f₂ (ξ 2)) : ℝ) : ℂ) := by
    filter_upwards [coeFn_inflationLinearLp α₀ γ hβ0 r (clamp01Icc s) 1] with ξ hξ
    change (Real.exp (-((2 - s) * β * |ξ 0|)) : ℂ) * U₁ (clamp01Icc s) 1 ξ = _
    rw [inflationLinearPath_apply, hξ, hcl]
    rw [inflationLinearFun_apply]
    rw [inflationFreqSchwartz_one_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -((2 - s) * β * |ξ 0|) + ((2 - s) * β * |ξ 0| - 4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) =
        -(4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) by ring,
      ← Complex.ofReal_mul, hnorm_split s ξ]
    congr 1; dsimp only [f₀, f₁, f₂, ψ]; ring
  have hconv_ae (ξ : E3) :
      (unweightFun β s (U₁ (clamp01Icc s) 0) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        unweightFun β s (U₁ (clamp01Icc s) 1)) ξ =
      ((α₀ ^ 2 * γ * (C₀ (ξ 0) * C₁ (ξ 1) * C₂ (ξ 2)) : ℝ) : ℂ) := by
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    have hu1_sub : (fun ζ : E3 ↦ unweightFun β s (U₁ (clamp01Icc s) 1) (ξ - ζ)) =ᵐ[volume]
        fun ζ ↦ ((α₀ * γ * (f₀ ((ξ - ζ) 0) * f₁ ((ξ - ζ) 1) * f₂ ((ξ - ζ) 2)) : ℝ) : ℂ) :=
      ((Measure.measurePreserving_sub_left (volume : Measure E3) ξ
        ).quasiMeasurePreserving.ae_eq_comp hu1).mono fun ζ hζ ↦ hζ
    calc ∫ ζ : E3, unweightFun β s (U₁ (clamp01Icc s) 0) ζ *
            unweightFun β s (U₁ (clamp01Icc s) 1) (ξ - ζ)
      _ = ∫ ζ : E3, ((α₀ ^ 2 * γ * ((f₀ (ζ 0) * f₀ (ξ 0 - ζ 0)) *
            (f₁ (ζ 1) * f₁ (ξ 1 - ζ 1)) * (f₂ (ζ 2) * f₂ (ξ 2 - ζ 2))) : ℝ) : ℂ) := by
          refine integral_congr_ae (hu0.and hu1_sub |>.mono fun ζ ⟨h0, h1⟩ ↦ ?_)
          dsimp only at h0 h1 ⊢
          rw [h0, h1, ← Complex.ofReal_mul]; congr 1; simp only [PiLp.sub_apply]; ring
      _ = ((∫ ζ : E3, α₀ ^ 2 * γ * ((f₀ (ζ 0) * f₀ (ξ 0 - ζ 0)) *
            (f₁ (ζ 1) * f₁ (ξ 1 - ζ 1)) * (f₂ (ζ 2) * f₂ (ξ 2 - ζ 2))) : ℝ) : ℂ) :=
          integral_complex_ofReal
      _ = ((α₀ ^ 2 * γ * (C₀ (ξ 0) * C₁ (ξ 1) * C₂ (ξ 2)) : ℝ) : ℂ) := by
          congr 1
          rw [integral_const_mul, integral_euclideanSpace_fin3_prod
            (fun u ↦ f₀ u * f₀ (ξ 0 - u)) (fun u ↦ f₁ u * f₁ (ξ 1 - u))
            (fun u ↦ f₂ u * f₂ (ξ 2 - u))]
  have hunw_slice : unweightFun β (1 / 2) (weightedOseenSlice β 0 0 1 (1 / 2) s
      (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1)) =ᵐ[volume]
      fun ξ : E3 ↦ -(oseenTensorSymbol 0 0 1 (1 / 2 - s) ξ *
        ((α₀ ^ 2 * γ * (C₀ (ξ 0) * C₁ (ξ 1) * C₂ (ξ 2)) : ℝ) : ℂ)) := by
    filter_upwards [coeFn_weightedOseenSlice hβ0.le hs2 hs.2 0 0 1
      (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1)] with ξ hξ
    change (Real.exp (-((2 - 1 / 2) * β * |ξ 0|)) : ℂ) *
      weightedOseenSlice β 0 0 1 (1 / 2) s (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1) ξ = _
    rw [hξ]
    change (Real.exp (-((2 - 1 / 2) * β * |ξ 0|)) : ℂ) *
      (-oseenTensorSymbol 0 0 1 (1 / 2 - s) ξ *
        ∫ ζ, (weightExp β (1 / 2) s ξ ζ : ℂ) *
          (U₁ (clamp01Icc s) 0 ζ * U₁ (clamp01Icc s) 1 (ξ - ζ))) = _
    rw [show (Real.exp (-((2 - 1 / 2) * β * |ξ 0|)) : ℂ) * (-oseenTensorSymbol 0 0 1 (1 / 2 - s) ξ *
        ∫ ζ, (weightExp β (1 / 2) s ξ ζ : ℂ) *
          (U₁ (clamp01Icc s) 0 ζ * U₁ (clamp01Icc s) 1 (ξ - ζ))) =
        -(oseenTensorSymbol 0 0 1 (1 / 2 - s) ξ *
          ((Real.exp (-((2 - 1 / 2) * β * |ξ 0|)) : ℂ) *
            ∫ ζ, (weightExp β (1 / 2) s ξ ζ : ℂ) *
              (U₁ (clamp01Icc s) 0 ζ * U₁ (clamp01Icc s) 1 (ξ - ζ)))) by ring,
      ← integral_const_mul, ← hconv_ae ξ]
    congr 2; simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    change (Real.exp (-((2 - 1 / 2) * β * |ξ 0|)) : ℂ) *
        ((weightExp β (1 / 2) s ξ ζ : ℂ) * (U₁ (clamp01Icc s) 0 ζ * U₁ (clamp01Icc s) 1 (ξ - ζ))) =
      ((Real.exp (-((2 - s) * β * |ζ 0|)) : ℂ) * U₁ (clamp01Icc s) 0 ζ) *
        ((Real.exp (-((2 - s) * β * |(ξ - ζ) 0|)) : ℂ) * U₁ (clamp01Icc s) 1 (ξ - ζ))
    rw [← mul_assoc, ← Complex.ofReal_mul, weightExp_factor, Complex.ofReal_mul]; ring
  set M : E3 → ℝ := fun ξ ↦
    α₀ ^ 2 * γ *
      ((Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ 0 ^ 2)) * C₀ (ξ 0)) *
       ((2 * Real.pi * ξ 1 * Real.sin ((Real.pi / 4) * ξ 1)) *
          Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ 1 ^ 2)) * C₁ (ξ 1)) *
       (Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ 2 ^ 2)) * C₂ (ξ 2)))
  set E : E3 → ℝ := fun ξ ↦
    (2 * Real.pi * ξ 1 * Real.sin ((Real.pi / 4) * ξ 1)) *
      (ξ 0 ^ 2 / ‖ξ‖ ^ 2) * Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ‖ξ‖ ^ 2)) *
      (α₀ ^ 2 * γ * (C₀ (ξ 0) * C₁ (ξ 1) * C₂ (ξ 2)))
  have hL_eq : (evalUnweightedFourierInvCLM hβ0.le (by norm_num : (1 / 2 : ℝ) ≤ 2) x₀
      (weightedOseenSlice β 0 0 1 (1 / 2) s (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1))).re =
      ∫ ξ : E3, (M ξ - E ξ) := by
    have h1 := integrable_unweightFun hβ0.le (by norm_num : (1 / 2 : ℝ) ≤ 2) (L1.integrable_coeFn
      (weightedOseenSlice β 0 0 1 (1 / 2) s (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1)))
    have hint_u : Integrable (fun ξ : E3 ↦
        𝐞 (⟪ξ, x₀⟫) • unweightFun β (1 / 2) (weightedOseenSlice β 0 0 1 (1 / 2) s
          (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1)) ξ) volume :=
      h1.norm.mono' ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
        ).aestronglyMeasurable.smul h1.aestronglyMeasurable)
        (.of_forall fun _ ↦ by rw [Circle.norm_smul])
    rw [evalUnweightedFourierInvCLM_apply, Real.fourierInv_eq,
      show (∫ ξ : E3, 𝐞 (⟪ξ, x₀⟫) • unweightFun β (1 / 2) (weightedOseenSlice β 0 0 1 (1 / 2) s
        (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1)) ξ).re =
        Complex.reCLM (∫ ξ : E3, 𝐞 (⟪ξ, x₀⟫) • unweightFun β (1 / 2)
          (weightedOseenSlice β 0 0 1 (1 / 2) s
            (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1)) ξ) from rfl,
      ← Complex.reCLM.integral_comp_comm hint_u]
    refine integral_congr_ae (hunw_slice.mono fun ξ hξ ↦ ?_)
    change (𝐞 (⟪ξ, x₀⟫) • unweightFun β (1 / 2) (weightedOseenSlice β 0 0 1 (1 / 2) s
      (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1)) ξ).re = M ξ - E ξ
    rw [hξ, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    have hinner : ⟪ξ, x₀⟫ = (1 / 8 : ℝ) * ξ 1 := by
      dsimp only [x₀]; rw [EuclideanSpace.inner_single_right]; simp
    rw [hinner, show ((2 * Real.pi * ((1 / 8 : ℝ) * ξ 1) : ℝ) : ℂ) * Complex.I =
        (((Real.pi / 4) * ξ 1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    dsimp only
    rw [oseenTensorSymbol_def, leraySymbol_apply]
    simp only [↓reduceIte, mul_neg, Complex.neg_re]
    set R : ℝ := (1 - ξ 0 * ξ 0 / ‖ξ‖ ^ 2) *
      Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ‖ξ‖ ^ 2)) *
      (α₀ ^ 2 * γ * (C₀ (ξ 0) * C₁ (ξ 1) * C₂ (ξ 2)))
    have hprod : (Complex.cos (((Real.pi / 4) * ξ 1 : ℝ) : ℂ) +
          Complex.sin (((Real.pi / 4) * ξ 1 : ℝ) : ℂ) * Complex.I) *
        (2 * Real.pi * Complex.I * (ξ 1 : ℂ) * ((1 : ℂ) - ((ξ 0 * ξ 0 / ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          (Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ‖ξ‖ ^ 2)) : ℂ) *
          ((α₀ ^ 2 * γ * (C₀ (ξ 0) * C₁ (ξ 1) * C₂ (ξ 2)) : ℝ) : ℂ)) =
        ((Real.cos ((Real.pi / 4) * ξ 1) : ℂ) + (Real.sin ((Real.pi / 4) * ξ 1) : ℂ) * Complex.I) *
          (((2 * Real.pi * ξ 1 * R : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; congr 1; dsimp only [R]; push_cast; ring
    rw [hprod]
    have hre : (((Real.cos ((Real.pi / 4) * ξ 1) : ℂ) +
          (Real.sin ((Real.pi / 4) * ξ 1) : ℂ) * Complex.I) *
        (((2 * Real.pi * ξ 1 * R : ℝ) : ℂ) * Complex.I)).re =
        -(Real.sin ((Real.pi / 4) * ξ 1) * (2 * Real.pi * ξ 1 * R)) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, neg_neg]; dsimp only [R, M, E]; rw [hnorm_split (1 / 2 - s) ξ]; ring
  have ⟨hI0_int, hI0_ge⟩ := integral_I0_lower hβ1 hs.1.le hs.2.le
  have ⟨hI1_int, hI1_ge⟩ := integral_I1_lower hs.1.le hs.2.le
  have hI2_int : Integrable (fun ξ₂ : ℝ ↦
      Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₂ ^ 2)) * C₂ ξ₂) volume :=
    hC₂_int.mono'
      ((by fun_prop : Continuous fun ξ₂ : ℝ ↦
        Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₂ ^ 2))).aestronglyMeasurable.mul
        hC₂_int.aestronglyMeasurable)
      (.of_forall fun ξ₂ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hC₂_nn ξ₂))]
        exact mul_le_of_le_one_left (hC₂_nn ξ₂)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [sub_pos.mpr hs.2]))))
  have hM_int : Integrable M volume :=
    (integrable_euclideanSpace_fin3_prod hI0_int hI1_int hI2_int).const_mul (α₀ ^ 2 * γ)
  have ⟨habsC0_int, habsC0_le⟩ := integral_abs_mul_C0_le hβ0 hs.1.le
  have hEdom_int : Integrable (fun ξ : E3 ↦
      (Real.pi * α₀ ^ 2 * γ) * ((|ξ 0| * C₀ (ξ 0)) * C₁ (ξ 1) * C₂ (ξ 2))) volume :=
    (integrable_euclideanSpace_fin3_prod habsC0_int hC₁_int hC₂_int).const_mul
      (Real.pi * α₀ ^ 2 * γ)
  have hE_le_dom (ξ : E3) : |E ξ| ≤
      (Real.pi * α₀ ^ 2 * γ) * ((|ξ 0| * C₀ (ξ 0)) * C₁ (ξ 1) * C₂ (ξ 2)) := by
    dsimp only [E]
    have hcoord : |2 * Real.pi * ξ 1 * Real.sin ((Real.pi / 4) * ξ 1) * (ξ 0 ^ 2 / ‖ξ‖ ^ 2)| ≤
        Real.pi * |ξ 0| := by
      by_cases hξ : ξ = 0
      · subst hξ; simp
      have hnorm_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
      have h2ab : 2 * |ξ 1| * |ξ 0| ≤ ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs]
        nlinarith [sq_nonneg (|ξ 0| - |ξ 1|), sq_nonneg |ξ 2|]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg (ξ 0)), abs_of_pos hnorm_pos]
      calc 2 * Real.pi * |ξ 1| * |Real.sin (Real.pi / 4 * ξ 1)| * (ξ 0 ^ 2 / ‖ξ‖ ^ 2)
        _ ≤ 2 * Real.pi * |ξ 1| * 1 * (ξ 0 ^ 2 / ‖ξ‖ ^ 2) := by
            gcongr; exact Real.abs_sin_le_one _
        _ = Real.pi * |ξ 0| * ((2 * |ξ 1| * |ξ 0|) / ‖ξ‖ ^ 2) := by rw [← sq_abs (ξ 0)]; ring
        _ ≤ Real.pi * |ξ 0| * 1 := by gcongr; exact (div_le_one hnorm_pos).mpr h2ab
        _ = Real.pi * |ξ 0| := mul_one _
    have hprod_nn : 0 ≤ α₀ ^ 2 * γ * (C₀ (ξ 0) * C₁ (ξ 1) * C₂ (ξ 2)) :=
      mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (hC₀_nn (ξ 0)) (hC₁_nn (ξ 1))) (hC₂_nn (ξ 2)))
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hprod_nn]
    have hexp : Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ‖ξ‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [sub_pos.mpr hs.2]))
    calc |2 * Real.pi * ξ 1 * Real.sin (Real.pi / 4 * ξ 1) * (ξ 0 ^ 2 / ‖ξ‖ ^ 2)| *
            Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ‖ξ‖ ^ 2)) *
            (α₀ ^ 2 * γ * (C₀ (ξ 0) * C₁ (ξ 1) * C₂ (ξ 2)))
      _ ≤ (Real.pi * |ξ 0|) * 1 * (α₀ ^ 2 * γ * (C₀ (ξ 0) * C₁ (ξ 1) * C₂ (ξ 2))) := by
          gcongr
      _ = (Real.pi * α₀ ^ 2 * γ) * ((|ξ 0| * C₀ (ξ 0)) * C₁ (ξ 1) * C₂ (ξ 2)) := by ring
  have hE_int : Integrable E volume := by
    have h1 : Measurable (fun ξ : E3 ↦ (2 * Real.pi * ξ 1 * Real.sin ((Real.pi / 4) * ξ 1)) *
        (ξ 0 ^ 2 / ‖ξ‖ ^ 2) * Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ‖ξ‖ ^ 2))) := by
      fun_prop
    have h2 := ((integrable_euclideanSpace_fin3_prod hC₀_int hC₁_int hC₂_int
      ).const_mul (α₀ ^ 2 * γ)).aestronglyMeasurable
    exact hEdom_int.mono' (h1.aestronglyMeasurable.mul h2)
      (.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hE_le_dom ξ)
  rw [hL_eq, integral_sub hM_int hE_int]
  have hM_ge : (Real.exp (-9) / (192000 : ℝ)) * α₀ ^ 2 * γ *
      (∑ m ∈ Finset.range r,
        shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2))) ≤
      ∫ ξ : E3, M ξ := by
    dsimp only [M]
    rw [integral_const_mul, integral_euclideanSpace_fin3_prod
      (fun ξ₀ ↦ Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₀ ^ 2)) * C₀ ξ₀)
      (fun ξ₁ ↦ (2 * Real.pi * ξ₁ * Real.sin ((Real.pi / 4) * ξ₁)) *
        Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₁ ^ 2)) * C₁ ξ₁)
      (fun ξ₂ ↦ Real.exp (-(4 * Real.pi ^ 2 * (1 / 2 - s) * ξ₂ ^ 2)) * C₂ ξ₂)]
    have hI2_ge := integral_I2_lower hβ r hs.1.le hs.2.le
    have hSsum_nn : 0 ≤ ∑ m ∈ Finset.range r,
        shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2)) :=
      Finset.sum_nonneg fun m _ ↦ by positivity [shellFreq_pos m]
    have h12 := mul_le_mul hI0_ge hI1_ge (by norm_num) (by linarith)
    have h123 := mul_le_mul h12 hI2_ge (by positivity) (by linarith)
    have hfull := mul_le_mul_of_nonneg_left h123 (by positivity : 0 ≤ α₀ ^ 2 * γ)
    linarith
  have hE_le : ∫ ξ : E3, E ξ ≤ 4 * Real.pi * β⁻¹ * α₀ ^ 2 * γ *
      (3 * (∑ m ∈ Finset.range r,
        shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) + 8 * β⁻¹) ^ 2 := by
    refine (integral_mono hE_int hEdom_int fun ξ ↦ (le_abs_self (E ξ)).trans (hE_le_dom ξ)).trans ?_
    rw [integral_const_mul, integral_euclideanSpace_fin3_prod (fun ξ₀ ↦ |ξ₀| * C₀ ξ₀) C₁ C₂,
      integral_conv_self_eq_sq hf₁_int, integral_conv_self_eq_sq hf₂_int]
    have hf1_le : ∫ u : ℝ, f₁ u ≤ 1 := by
      calc ∫ u : ℝ, f₁ u ≤ ∫ u : ℝ, gauss1D 1 u :=
            integral_mono hf₁_int (integrable_gauss1D one_pos) fun u ↦
              mul_le_of_le_one_left (gauss1D_nonneg zero_le_one _)
                (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [hs.1.le])))
        _ = 1 := integral_gauss1D one_pos
    have hf1_nn : 0 ≤ ∫ u : ℝ, f₁ u := integral_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg zero_le_one _)
    have hf1_sq : (∫ u : ℝ, f₁ u) ^ 2 ≤ 1 := by nlinarith
    have hf2_le := integral_f2_le hβ1 r hs.1.le
    have hf2_nn : 0 ≤ ∫ u : ℝ, f₂ u := integral_nonneg fun u ↦
      mul_nonneg (Real.exp_pos _).le (hψ_nn u)
    have hf2_sq := pow_le_pow_left₀ hf2_nn hf2_le 2
    have hp1 : (∫ ξ₀ : ℝ, |ξ₀| * C₀ ξ₀) * (∫ u : ℝ, f₁ u) ^ 2 ≤ 4 * β⁻¹ := by
      simpa using mul_le_mul habsC0_le hf1_sq (sq_nonneg _) (by positivity)
    have hp2 := mul_le_mul hp1 hf2_sq (sq_nonneg _) (by positivity)
    have hfull := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ Real.pi * α₀ ^ 2 * γ)
    linarith
  linarith

/-- Exact real-space lower bound on the driving `(0, 0, 1)` term of `U₂` at `t_* = 1 / 2` and
`x₀ = EuclideanSpace.single 1 (1 / 8)`. -/
theorem eval_weightedOseenTerm_001_half_lower (α₀ : ℝ) {γ β : ℝ} (hγ0 : 0 ≤ γ)
    (hβ : 10 ≤ β) (r : ℕ) :
    let hβ0 : 0 < β := by linarith
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    let tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 / 8)
    (Real.exp (-9) / (12288000 * Real.pi ^ 2)) * α₀ ^ 2 * γ * (r : ℝ) -
        4 * Real.pi * β⁻¹ * α₀ ^ 2 * γ * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) ≤
      (evalUnweightedFourierInvCLM hβ0.le (tHalf.2.2.trans (by norm_num)) x₀
        (weightedOseenTerm hβ0.le 0 0 1 U₁ U₁ tHalf)).re := by
  intro hβ0 U₁ tHalf x₀
  set L := evalUnweightedFourierInvCLM hβ0.le (tHalf.2.2.trans (by norm_num)) x₀
  have hslice_int := integrableOn_weightedOseenSlice_Ioo hβ0.le 0 0 1 U₁ U₁ tHalf
  have hL_comm : (L (weightedOseenTerm hβ0.le 0 0 1 U₁ U₁ tHalf)).re =
      ∫ s in Ioo (0 : ℝ) (1 / 2), (L (weightedOseenSlice β 0 0 1 (1 / 2) s
        (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1))).re := by
    rw [weightedOseenTerm_apply, ← L.integral_comp_comm hslice_int]
    exact Complex.reCLM.integral_comp_comm (L.integrable_comp hslice_int) |>.symm
  rw [hL_comm]
  set Ssum : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range r,
    shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2))
  set S1 : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range r,
    shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))
  have hSsum_int : IntegrableOn Ssum (Ioo (0 : ℝ) (1 / 2)) volume :=
    ((by dsimp only [Ssum]; fun_prop : Continuous Ssum).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hS1_sq_int : IntegrableOn (fun s ↦ (3 * S1 s + 8 * β⁻¹) ^ 2) (Ioo (0 : ℝ) (1 / 2)) volume :=
    ((by dsimp only [S1]; fun_prop : Continuous fun s ↦ (3 * S1 s + 8 * β⁻¹) ^ 2
      ).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hrhs_int : IntegrableOn (fun s ↦ (L (weightedOseenSlice β 0 0 1 (1 / 2) s
      (U₁ (clamp01Icc s) 0) (U₁ (clamp01Icc s) 1))).re) (Ioo (0 : ℝ) (1 / 2)) volume :=
    (Complex.reCLM.comp (L.restrictScalars ℝ)).integrable_comp hslice_int
  have hmono := setIntegral_mono_on
    ((hSsum_int.const_mul ((Real.exp (-9) / 192000) * α₀ ^ 2 * γ)).sub
      (hS1_sq_int.const_mul (4 * Real.pi * β⁻¹ * α₀ ^ 2 * γ))) hrhs_int measurableSet_Ioo
    fun s hs ↦ eval_weightedOseenSlice_001_half_lower α₀ hγ0 hβ r hs
  refine le_trans ?_ hmono
  simp only [Pi.sub_apply]
  rw [integral_sub (hSsum_int.const_mul _) (hS1_sq_int.const_mul _),
    integral_const_mul, integral_const_mul]
  have hmain_int : (r : ℝ) / (64 * Real.pi ^ 2) ≤ ∫ s in Ioo (0 : ℝ) (1 / 2), Ssum s := by
    dsimp only [Ssum]
    have hm_int (m : ℕ) : IntegrableOn (fun s : ℝ ↦
        shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2)))
        (Ioo (0 : ℝ) (1 / 2)) volume :=
      ((by fun_prop : Continuous fun s : ℝ ↦
        shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2))).integrableOn_Icc
        ).mono_set Ioo_subset_Icc_self
    rw [integral_finsetSum _ fun m _ ↦ hm_int m]
    calc (r : ℝ) / (64 * Real.pi ^ 2)
        = ∑ _m ∈ Finset.range r, (1 / (64 * Real.pi ^ 2) : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ m ∈ Finset.range r, ∫ s in Ioo (0 : ℝ) (1 / 2),
            shellFreq m ^ 2 * Real.exp (-(32 * Real.pi ^ 2 * s * shellFreq m ^ 2)) :=
          Finset.sum_le_sum fun m _ ↦ integral_Ioo_half_shellFreq_sq_exp_ge m
  have herr_int := integral_sq_S1_shift_half_le β r (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hpart1 : (Real.exp (-9) / (12288000 * Real.pi ^ 2)) * α₀ ^ 2 * γ * (r : ℝ) ≤
      (Real.exp (-9) / 192000) * α₀ ^ 2 * γ * ∫ s in Ioo (0 : ℝ) (1 / 2), Ssum s := by
    have hmul := mul_le_mul_of_nonneg_left hmain_int
      (by positivity : 0 ≤ (Real.exp (-9) / 192000) * α₀ ^ 2 * γ)
    refine le_trans ?_ hmul
    exact (show (Real.exp (-9) / (12288000 * Real.pi ^ 2)) * α₀ ^ 2 * γ * (r : ℝ) =
      (Real.exp (-9) / 192000) * α₀ ^ 2 * γ * ((r : ℝ) / (64 * Real.pi ^ 2)) by ring).le
  have hpart2 := mul_le_mul_of_nonneg_left herr_int
    (by positivity : 0 ≤ 4 * Real.pi * β⁻¹ * α₀ ^ 2 * γ)
  linarith

end DrivingLowerBound

end MeasureTheory
