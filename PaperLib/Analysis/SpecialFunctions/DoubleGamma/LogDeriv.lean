module

public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Basic
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Logarithmic Derivatives of the Zamolodchikov Double Gamma Function

Explicit integral representations on `(0, ∞)` for the first, second, and third derivatives of the
Zamolodchikov logarithm `Complex.doubleGammaLog b` on `{z : ℂ | 0 < z.re}` (and its real
restriction `Real.doubleGammaLog b` on `(0, ∞)`) for `0 < b`, together with special values at
`(b, z) = (1, 1)` and the polygamma decomposition of the third derivative at `b = 1`.

## Main declarations

* `Complex.hasDerivAt_doubleGammaLog`, `Complex.deriv_doubleGammaLog`,
  `Complex.hasDerivAt_doubleGammaLog_deriv1`, `Complex.iteratedDeriv_two_doubleGammaLog`,
  `Complex.hasDerivAt_doubleGammaLog_deriv2`, `Complex.iteratedDeriv_three_doubleGammaLog`.
* `Real.hasDerivAt_doubleGammaLog`, `Real.deriv_doubleGammaLog`.
* `Complex.re_deriv_doubleGammaLog_one_one`, `Real.deriv_doubleGammaLog_one_one`,
  `Complex.re_iteratedDeriv_two_doubleGammaLog_one_one`,
  `Complex.neg_re_iteratedDeriv_three_doubleGammaLog_one`.
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped Topology

/-! ### Kernel bounds and complex derivatives on `{z : ℂ | 0 < z.re}` -/

namespace Complex

private noncomputable def dgSinhDouble (u : ℝ) : ℝ := Real.exp (u / 2) - Real.exp (-u / 2)

private theorem dg_le_sinhDouble {u : ℝ} (hu : 0 ≤ u) : u ≤ dgSinhDouble u := by
  let f : ℝ → ℝ := fun s ↦ dgSinhDouble s - s
  have hderiv (s : ℝ) : HasDerivAt f (1 / 2 * (Real.exp (s / 2) + Real.exp (-s / 2)) - 1) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2)) (Real.exp (s / 2) * (1 / 2)) s := by
      simpa using ((hasDerivAt_id s).div_const 2).exp
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r / 2)) (Real.exp (-s / 2) * (-1 / 2)) s := by
      simpa using (((hasDerivAt_id s).neg).div_const 2).exp
    exact ((h1.sub h2).sub (hasDerivAt_id s)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
        (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).sub continuous_id).continuousOn
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s _ ↦ ?_
    rw [(hderiv s).deriv]
    have h1 : Real.exp (s / 2) = Real.exp (s / 4) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-s / 2) = Real.exp (-s / 4) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (s / 4) * Real.exp (-s / 4) = 1 := by
      rw [← Real.exp_add, show s / 4 + -s / 4 = 0 by ring, Real.exp_zero]
    have heq : 1 / 2 * (Real.exp (s / 2) + Real.exp (-s / 2)) - 1 =
        1 / 2 * (Real.exp (s / 4) - Real.exp (-s / 4)) ^ 2 := by rw [h1, h2]; linear_combination h3
    linarith [show 0 ≤ 1 / 2 * (Real.exp (s / 4) - Real.exp (-s / 4)) ^ 2 by positivity]
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  rw [show f 0 = 0 by simp [f, dgSinhDouble]] at hle; exact sub_nonneg.mp hle

private theorem dg_norm_of_hasDerivAt_uIcc {g g' : ℝ → ℂ} (C : ℝ)
    (hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s) (hg' : Continuous g') (h0 : g 0 = 0)
    (hbd : ∀ s : ℝ, 0 < s → s ≤ 1 → ‖g' s‖ ≤ C) : ‖g 1‖ ≤ C := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg'.intervalIntegrable 0 1)
  rw [h0, sub_zero] at hftc; rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun s hs ↦ ?_).trans
    (by norm_num)
  rw [uIoc_of_le zero_le_one] at hs; exact hbd s hs.1 hs.2

private theorem dg_norm_cexp_sub_one_le (x : ℂ) : ‖Complex.exp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * x) - 1) (x * Complex.exp ((s : ℂ) * x)) s :=
    fun s _ ↦ by simpa [mul_comm] using
      (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const x).cexp).sub_const 1
  simpa using dg_norm_of_hasDerivAt_uIcc (‖x‖ * Real.exp ‖x‖) hd (by fun_prop) (by simp)
    fun s hs0 hs1 ↦ by
      rw [norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg x)
      exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm x) hs0.le).trans
        ((mul_le_mul_of_nonneg_right hs1 (norm_nonneg x)).trans_eq (one_mul _))

private theorem dg_norm_cexp_sub_one_sub_le (x : ℂ) :
    ‖Complex.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * x) - 1 - (r : ℂ) * x)
        (x * (Complex.exp ((s : ℂ) * x) - 1)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * x) x s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const x
    exact ((h1.cexp.sub_const 1).sub h1).congr_deriv (by ring)
  simpa using dg_norm_of_hasDerivAt_uIcc (‖x‖ ^ 2 * Real.exp ‖x‖) hd (by fun_prop) (by simp)
    fun s hs0 hs1 ↦ by
      have hsx : ‖(s : ℂ) * x‖ ≤ ‖x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        exact mul_le_of_le_one_left (norm_nonneg x) hs1
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (dg_norm_cexp_sub_one_le _) (norm_nonneg x)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul hsx (Real.exp_le_exp.mpr hsx)
          (Real.exp_nonneg _) (norm_nonneg x)) (norm_nonneg x)).trans_eq (by ring))

private theorem dg_norm_cexp_sub_quadratic_le (x : ℂ) :
    ‖Complex.exp x - 1 - x - x ^ 2 / 2‖ ≤ ‖x‖ ^ 3 * Real.exp ‖x‖ := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * x) - 1 - (r : ℂ) * x - ((r : ℂ) * x) ^ 2 / 2)
        (x * (Complex.exp ((s : ℂ) * x) - 1 - (s : ℂ) * x)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * x) x s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const x
    exact (((h1.cexp.sub_const 1).sub h1).sub ((h1.pow 2).div_const 2)).congr_deriv (by ring)
  simpa using dg_norm_of_hasDerivAt_uIcc (‖x‖ ^ 3 * Real.exp ‖x‖) hd (by fun_prop) (by simp)
    fun s hs0 hs1 ↦ by
      have hsx : ‖(s : ℂ) * x‖ ≤ ‖x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        exact mul_le_of_le_one_left (norm_nonneg x) hs1
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (dg_norm_cexp_sub_one_sub_le _) (norm_nonneg x)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsx 2)
          (Real.exp_le_exp.mpr hsx) (Real.exp_nonneg _) (sq_nonneg _))
          (norm_nonneg x)).trans_eq (by ring))

private theorem dg_abs_exp_sub_quadratic_le {x M : ℝ} (hx : |x| ≤ M) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ |x| ^ 3 * Real.exp M := by
  have h := dg_norm_cexp_sub_quadratic_le (x : ℂ)
  rw [show Complex.exp (x : ℂ) - 1 - (x : ℂ) - (x : ℂ) ^ 2 / 2 =
      ((Real.exp x - 1 - x - x ^ 2 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by positivity))

private theorem dg_sinhDouble_sub_le {M u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    dgSinhDouble u - u ≤ Real.exp (M / 2) / 4 * u ^ 3 := by
  have hu1 : |u / 2| = u / 2 := abs_of_nonneg (by linarith)
  have hu2 : |-u / 2| = u / 2 := by rw [abs_of_nonpos (by linarith)]; ring
  have h1 := dg_abs_exp_sub_quadratic_le (x := u / 2) (M := M / 2) (by linarith)
  have h2 := dg_abs_exp_sub_quadratic_le (x := -u / 2) (M := M / 2) (by linarith)
  rw [hu1] at h1; rw [hu2] at h2
  rw [show dgSinhDouble u - u = (Real.exp (u / 2) - 1 - u / 2 - (u / 2) ^ 2 / 2) -
      (Real.exp (-u / 2) - 1 - (-u / 2) - (-u / 2) ^ 2 / 2) by dsimp only [dgSinhDouble]; ring]
  linarith [abs_le.mp h1, abs_le.mp h2,
    show 2 * ((u / 2) ^ 3 * Real.exp (M / 2)) = Real.exp (M / 2) / 4 * u ^ 3 by ring]

private noncomputable def dgSinhProd (b t : ℝ) : ℝ := dgSinhDouble (b * t) * dgSinhDouble (b⁻¹ * t)

private theorem dg_one_sub_exp_mul_one_sub_exp_eq_complex {b t : ℝ} :
    (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))) =
      Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) * (dgSinhProd b t : ℂ) := by
  have h1 (u : ℝ) : 1 - Real.exp (-u) = Real.exp (-(u / 2)) * dgSinhDouble u := by
    rw [dgSinhDouble, mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      show -(u / 2) + -u / 2 = -u by ring]
  have hr : (1 - Real.exp (-b * t)) * (1 - Real.exp (-b⁻¹ * t)) =
      Real.exp (-(Real.doubleGammaQ b / 2) * t) * dgSinhProd b t := by
    rw [dgSinhProd, show -b * t = -(b * t) by ring, show -b⁻¹ * t = -(b⁻¹ * t) by ring, h1, h1,
      Real.doubleGammaQ_def]
    have heq : Real.exp (-(b * t / 2)) * Real.exp (-(b⁻¹ * t / 2)) =
        Real.exp (-((b + b⁻¹) / 2) * t) := by rw [← Real.exp_add]; congr 1; ring
    rw [show Real.exp (-(b * t / 2)) * dgSinhDouble (b * t) *
        (Real.exp (-(b⁻¹ * t / 2)) * dgSinhDouble (b⁻¹ * t)) =
      (Real.exp (-(b * t / 2)) * Real.exp (-(b⁻¹ * t / 2))) *
        (dgSinhDouble (b * t) * dgSinhDouble (b⁻¹ * t)) by ring, heq]
  have h := congrArg ((↑) : ℝ → ℂ) hr; push_cast at h
  simpa only [doubleGammaQ_ofReal, Complex.ofReal_mul] using h

private theorem dg_exp_div_den_eq {b t : ℝ} (z : ℂ) :
    Complex.exp (-z * (t : ℂ)) /
        ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) =
      Complex.exp (-(z - doubleGammaQ b / 2) * (t : ℂ)) / (dgSinhProd b t : ℂ) := by
  rw [dg_one_sub_exp_mul_one_sub_exp_eq_complex, show Complex.exp (-z * (t : ℂ)) =
      Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) *
        Complex.exp (-(z - doubleGammaQ b / 2) * (t : ℂ)) by rw [← Complex.exp_add]; congr 1; ring,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

private theorem dg_sinhDouble_prod_bounds {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      0 < dgSinhProd b t ∧ t ^ 2 ≤ dgSinhProd b t ∧ 1 - t ^ 2 / dgSinhProd b t ≤ K * t ^ 2 := by
  let C₁ := Real.exp (b / 2) / 4 * b ^ 3; let C₂ := Real.exp (b⁻¹ / 2) / 4 * b⁻¹ ^ 3
  let K : ℝ := C₁ * (b⁻¹ + C₂) + b * C₂
  refine ⟨K, by positivity, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  have hbt := dg_le_sinhDouble (mul_nonneg hb.le ht0.le)
  have hbit := dg_le_sinhDouble (mul_nonneg (inv_pos.mpr hb).le ht0.le)
  have hprod : t ^ 2 = (b * t) * (b⁻¹ * t) := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hb.ne', one_mul, sq]
  have hsq : t ^ 2 ≤ dgSinhProd b t := by
    rw [dgSinhProd, hprod]
    exact mul_le_mul hbt hbit (by positivity) ((mul_nonneg hb.le ht0.le).trans hbt)
  have hS_pos : 0 < dgSinhProd b t := (sq_pos_of_pos ht0).trans_le hsq
  refine ⟨hS_pos, hsq, ?_⟩
  have hd1 : dgSinhDouble (b * t) - b * t ≤ C₁ * t ^ 3 := by
    have h := dg_sinhDouble_sub_le (mul_nonneg hb.le ht0.le) (mul_le_of_le_one_right hb.le ht1)
    dsimp only [C₁]; linarith [show Real.exp (b / 2) / 4 * (b * t) ^ 3 =
      Real.exp (b / 2) / 4 * b ^ 3 * t ^ 3 by ring]
  have hd2 : dgSinhDouble (b⁻¹ * t) - b⁻¹ * t ≤ C₂ * t ^ 3 := by
    have h := dg_sinhDouble_sub_le (mul_nonneg (inv_pos.mpr hb).le ht0.le)
      (mul_le_of_le_one_right (inv_pos.mpr hb).le ht1)
    dsimp only [C₂]; linarith [show Real.exp (b⁻¹ / 2) / 4 * (b⁻¹ * t) ^ 3 =
      Real.exp (b⁻¹ / 2) / 4 * b⁻¹ ^ 3 * t ^ 3 by ring]
  have hle_bit : dgSinhDouble (b⁻¹ * t) ≤ (b⁻¹ + C₂) * t := by
    linarith [mul_le_mul_of_nonneg_left (show t ^ 3 ≤ t by nlinarith [sq_nonneg t])
      (show 0 ≤ C₂ by positivity)]
  have hgap : dgSinhProd b t - t ^ 2 ≤ K * t ^ 4 := by
    rw [dgSinhProd, show dgSinhDouble (b * t) * dgSinhDouble (b⁻¹ * t) - t ^ 2 =
        (dgSinhDouble (b * t) - b * t) * dgSinhDouble (b⁻¹ * t) +
          (b * t) * (dgSinhDouble (b⁻¹ * t) - b⁻¹ * t) by rw [hprod]; ring]
    have h1 := mul_le_mul hd1 hle_bit ((mul_nonneg (inv_pos.mpr hb).le ht0.le).trans hbit)
      (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ b * t)
    dsimp only [K]
    linarith [show (C₁ * t ^ 3) * ((b⁻¹ + C₂) * t) = C₁ * (b⁻¹ + C₂) * t ^ 4 by ring,
      show (b * t) * (C₂ * t ^ 3) = b * C₂ * t ^ 4 by ring]
  rw [one_sub_div hS_pos.ne', div_le_iff₀ hS_pos]
  exact hgap.trans ((by ring : K * t ^ 4 = K * t ^ 2 * t ^ 2).le.trans
    (mul_le_mul_of_nonneg_left hsq (by positivity)))

private theorem dg_norm_one_sub_exp_neg_ofReal_le {t : ℝ} (ht : 0 ≤ t) :
    ‖1 - Complex.exp (-(t : ℂ))‖ ≤ t := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  linarith [Real.add_one_le_exp (-t)]

private theorem dg_den0_pos {b : ℝ} (hb : 0 < b) :
    0 < (1 - Real.exp (-b)) * (1 - Real.exp (-b⁻¹)) :=
  mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hb))))

private theorem dg_norm_exp_div_den_le_on_Ioi {b a t : ℝ} {z : ℂ} (hb : 0 < b) (hza : a ≤ z.re)
    (ht : 1 < t) :
    ‖Complex.exp (-z * (t : ℂ)) /
      ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))))‖ ≤
        1 / ((1 - Real.exp (-b)) * (1 - Real.exp (-b⁻¹))) * Real.exp (-a * t) := by
  have hdb : 0 < 1 - Real.exp (-b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  have hdbi : 0 < 1 - Real.exp (-b⁻¹) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hb)))
  have h1 : 1 - Real.exp (-b) ≤ 1 - Real.exp (-b * t) := by
    linarith [Real.exp_le_exp.mpr (show -b * t ≤ -b by nlinarith)]
  have h2 : 1 - Real.exp (-b⁻¹) ≤ 1 - Real.exp (-b⁻¹ * t) := by
    have hmul := mul_le_mul_of_nonpos_left ht.le (neg_nonpos.mpr (inv_pos.mpr hb).le)
    linarith [Real.exp_le_exp.mpr (by linarith : -b⁻¹ * t ≤ -b⁻¹)]
  have hge := mul_le_mul h1 h2 hdbi.le (hdb.le.trans h1)
  have hcast : (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))) =
      (((1 - Real.exp (-b * t)) * (1 - Real.exp (-b⁻¹ * t)) : ℝ) : ℂ) := by push_cast; ring_nf
  rw [norm_div, Complex.norm_exp, mul_re, neg_re, ofReal_re, neg_im, ofReal_im, mul_zero,
    sub_zero, hcast, Complex.norm_real, Real.norm_of_nonneg ((dg_den0_pos hb).le.trans hge)]
  exact (div_le_div₀ (Real.exp_pos _).le le_rfl (dg_den0_pos hb) hge).trans
    ((by ring : Real.exp (-z.re * t) / ((1 - Real.exp (-b)) * (1 - Real.exp (-b⁻¹))) =
      1 / ((1 - Real.exp (-b)) * (1 - Real.exp (-b⁻¹))) * Real.exp (-z.re * t)).le.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (one_div_nonneg.mpr (dg_den0_pos hb).le)))

private theorem dg_den_ne_zero {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))) ≠ 0 := by
  have hden_re (c : ℝ) (hc : 0 < c) : 1 - Complex.exp (-(c : ℂ) * (t : ℂ)) ≠ 0 := by
    rw [show 1 - Complex.exp (-(c : ℂ) * (t : ℂ)) = ((1 - Real.exp (-c * t) : ℝ) : ℂ) by
      push_cast; ring_nf]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  exact mul_ne_zero (hden_re b hb)
    (by simpa [Complex.ofReal_inv] using hden_re b⁻¹ (inv_pos.mpr hb))

private noncomputable def dgIntegrand1 (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  -Complex.exp (-z * (t : ℂ)) /
      ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) +
    (doubleGammaQ b / 2 - z) / (t : ℂ) * Complex.exp (-(t : ℂ)) + 1 / (t : ℂ) ^ 2

private noncomputable def dgIntegrand2 (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * Complex.exp (-z * (t : ℂ)) /
      ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) -
    Complex.exp (-(t : ℂ)) / (t : ℂ)

private noncomputable def dgIntegrand3 (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  -(t : ℂ) ^ 2 * Complex.exp (-z * (t : ℂ)) /
    ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))))

private theorem dg_norm_one_sub_sq_div_le {t S B : ℝ} (hpos : 0 < S) (hge : t ^ 2 ≤ S)
    (hgap : 1 - t ^ 2 / S ≤ B) : ‖1 - (t : ℂ) ^ 2 / (S : ℂ)‖ ≤ B := by
  rw [show 1 - (t : ℂ) ^ 2 / (S : ℂ) = ((1 - t ^ 2 / S : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hge))]
  exact hgap

private theorem norm_dgIntegrand1_le_on_Ioc {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : ℂ}, ‖z - doubleGammaQ b / 2‖ ≤ R →
      ∀ t ∈ Ioc (0 : ℝ) 1, ‖dgIntegrand1 b z t‖ ≤ C := by
  obtain ⟨K, hK0, hK⟩ := dg_sinhDouble_prod_bounds hb
  let C : ℝ := R ^ 2 * Real.exp R + K + R * (K + 1)
  refine ⟨C, by positivity, fun {z} hz t ht ↦ ?_⟩
  obtain ⟨hS_pos, hS_ge, hS_gap⟩ := hK t ht
  let S := dgSinhProd b t; set w : ℂ := z - doubleGammaQ b / 2
  have ht0 := ht.1; have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hSC : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
  have hsplit : dgIntegrand1 b z t =
      -(Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ)) / (S : ℂ) +
        (1 / (t : ℂ) ^ 2) * (1 - (t : ℂ) ^ 2 / (S : ℂ)) +
        (w / (t : ℂ)) * (((t : ℂ) ^ 2 / (S : ℂ) - 1) + (1 - Complex.exp (-(t : ℂ)))) := by
    rw [dgIntegrand1, neg_div, dg_exp_div_den_eq,
      show doubleGammaQ b / 2 - z = -w by dsimp only [w]; ring]
    dsimp only [S] at hSC ⊢; field_simp [htC, hSC]; dsimp only [w]; ring_nf
  have hw_t : ‖-w * (t : ℂ)‖ ≤ R := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans hz
  have hexp2 : ‖Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ)‖ ≤ R ^ 2 * Real.exp R * t ^ 2 := by
    have h := dg_norm_cexp_sub_one_sub_le (-w * (t : ℂ))
    rw [show Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ) =
        Complex.exp (-w * (t : ℂ)) - 1 - (-w * (t : ℂ)) by ring]
    have hnorm : ‖-w * (t : ℂ)‖ ^ 2 = ‖w‖ ^ 2 * t ^ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le, mul_pow]
    calc _ ≤ ‖-w * (t : ℂ)‖ ^ 2 * Real.exp ‖-w * (t : ℂ)‖ := h
      _ ≤ (R ^ 2 * t ^ 2) * Real.exp R := by
          rw [hnorm]; exact mul_le_mul (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg t))
            (Real.exp_le_exp.mpr hw_t) (Real.exp_nonneg _) (by positivity)
      _ = R ^ 2 * Real.exp R * t ^ 2 := by ring
  have hgap2 := dg_norm_one_sub_sq_div_le hS_pos hS_ge hS_gap
  have hgap1 : ‖(t : ℂ) ^ 2 / (S : ℂ) - 1‖ ≤ K * t := by
    rw [norm_sub_rev]; exact hgap2.trans (mul_le_mul_of_nonneg_left (by nlinarith [ht.2]) hK0)
  have ht1' : ‖-(Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ)) / (S : ℂ)‖ ≤
      R ^ 2 * Real.exp R := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
    exact (div_le_div_of_nonneg_right hexp2 hS_pos.le).trans
      ((div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht0) hS_ge).trans_eq
        (by field_simp [ht0.ne']))
  have ht2' : ‖(1 / (t : ℂ) ^ 2) * (1 - (t : ℂ) ^ 2 / (S : ℂ))‖ ≤ K := by
    rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (mul_le_mul_of_nonneg_left hgap2 (by positivity)).trans_eq (by field_simp [ht0.ne'])
  have ht3' : ‖(w / (t : ℂ)) * (((t : ℂ) ^ 2 / (S : ℂ) - 1) + (1 - Complex.exp (-(t : ℂ))))‖ ≤
      R * (K + 1) := by
    have hsum :=
      (norm_add_le _ _).trans (add_le_add hgap1 (dg_norm_one_sub_exp_neg_ofReal_le ht0.le))
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (mul_le_mul (div_le_div_of_nonneg_right hz ht0.le) (by linarith : ‖_‖ ≤ (K + 1) * t)
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp [ht0.ne'])
  rw [hsplit]; grw [norm_add_le, norm_add_le]; dsimp only [C]; linarith

private theorem norm_dgIntegrand1_le_on_Ioi {b a R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ ∀ {z : ℂ}, a ≤ z.re → ‖z - doubleGammaQ b / 2‖ ≤ R →
      ∀ t ∈ Ioi (1 : ℝ), ‖dgIntegrand1 b z t‖ ≤
        D₁ * (Real.exp (-a * t) + Real.exp (-t)) + D₂ * t ^ (-2 : ℝ) := by
  have hden0 := dg_den0_pos hb
  let D₁ : ℝ := 1 / ((1 - Real.exp (-b)) * (1 - Real.exp (-b⁻¹))) + R
  refine ⟨D₁, 1, by positivity, zero_le_one, fun {z} hza hzR t (ht : 1 < t) ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans ht
  have h1 : ‖-Complex.exp (-z * (t : ℂ)) /
      ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))))‖ ≤
      1 / ((1 - Real.exp (-b)) * (1 - Real.exp (-b⁻¹))) * (Real.exp (-a * t) + Real.exp (-t)) := by
    rw [neg_div, norm_neg]
    exact (dg_norm_exp_div_den_le_on_Ioi hb hza ht).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-t)]) (by positivity))
  have h2 : ‖(doubleGammaQ b / 2 - z) / (t : ℂ) * Complex.exp (-(t : ℂ))‖ ≤
      R * (Real.exp (-a * t) + Real.exp (-t)) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, norm_sub_rev,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right ((div_le_self (norm_nonneg _) ht.le).trans hzR)
      (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-a * t)]) hR)
  have h3 : ‖(1 : ℂ) / (t : ℂ) ^ 2‖ ≤ 1 * t ^ (-2 : ℝ) := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, one_mul,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast, one_div]
  rw [dgIntegrand1]; grw [norm_add_le, norm_add_le]; dsimp only [D₁]; linarith

private theorem norm_dgIntegrand2_le_on_Ioc {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : ℂ}, ‖z - doubleGammaQ b / 2‖ ≤ R →
      ∀ t ∈ Ioc (0 : ℝ) 1, ‖dgIntegrand2 b z t‖ ≤ C := by
  obtain ⟨K, hK0, hK⟩ := dg_sinhDouble_prod_bounds hb
  let C : ℝ := R * Real.exp R + K + 1
  refine ⟨C, by positivity, fun {z} hz t ht ↦ ?_⟩
  obtain ⟨hS_pos, hS_ge, hS_gap⟩ := hK t ht
  let S := dgSinhProd b t; set w : ℂ := z - doubleGammaQ b / 2
  have ht0 := ht.1; have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hSC : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
  have hsplit : dgIntegrand2 b z t =
      (t : ℂ) * (Complex.exp (-w * (t : ℂ)) - 1) / (S : ℂ) -
        (1 / (t : ℂ)) * (1 - (t : ℂ) ^ 2 / (S : ℂ)) +
        (1 - Complex.exp (-(t : ℂ))) / (t : ℂ) := by
    rw [dgIntegrand2, mul_div_assoc, dg_exp_div_den_eq]
    dsimp only [S] at hSC ⊢; field_simp [htC, hSC]; dsimp only [w]; ring_nf
  have hw_t : ‖-w * (t : ℂ)‖ ≤ R := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans hz
  have ht1' : ‖(t : ℂ) * (Complex.exp (-w * (t : ℂ)) - 1) / (S : ℂ)‖ ≤ R * Real.exp R := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
      Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
    have hexp1 : ‖Complex.exp (-w * (t : ℂ)) - 1‖ ≤ R * Real.exp R * t := by
      have h := dg_norm_cexp_sub_one_le (-w * (t : ℂ))
      have hnorm : ‖-w * (t : ℂ)‖ = ‖w‖ * t := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      rw [hnorm] at hw_t h
      exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hz ht0.le)
        (Real.exp_le_exp.mpr hw_t) (Real.exp_nonneg _) (by positivity)).trans_eq (by ring))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 ht0.le) hS_pos.le).trans
      ((div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht0) hS_ge).trans_eq
        (by field_simp [ht0.ne']))
  have ht2' : ‖(1 / (t : ℂ)) * (1 - (t : ℂ) ^ 2 / (S : ℂ))‖ ≤ K := by
    have hgap2 := dg_norm_one_sub_sq_div_le hS_pos hS_ge hS_gap
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (mul_le_mul_of_nonneg_left hgap2 (by positivity)).trans
      ((by field_simp [ht0.ne'] : 1 / t * (K * t ^ 2) = K * t).le.trans (by nlinarith [ht.2]))
  have ht3' : ‖(1 - Complex.exp (-(t : ℂ))) / (t : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (div_le_one ht0).mpr (dg_norm_one_sub_exp_neg_ofReal_le ht0.le)
  rw [hsplit]; grw [norm_add_le, norm_sub_le]; dsimp only [C]; linarith

private theorem norm_dgIntegrand2_le_on_Ioi {b a : ℝ} (hb : 0 < b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {z : ℂ}, a ≤ z.re →
      ∀ t ∈ Ioi (1 : ℝ), ‖dgIntegrand2 b z t‖ ≤ D * (t * Real.exp (-a * t) + Real.exp (-t)) := by
  have hden0 := dg_den0_pos hb
  let den0 : ℝ := (1 - Real.exp (-b)) * (1 - Real.exp (-b⁻¹))
  let D : ℝ := max (1 / den0) 1
  refine ⟨D, by positivity, fun {z} hza t (ht : 1 < t) ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans ht
  have h1 : ‖(t : ℂ) * Complex.exp (-z * (t : ℂ)) /
      ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))))‖ ≤
      (1 / den0) * (t * Real.exp (-a * t)) := by
    rw [mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (mul_le_mul_of_nonneg_left (dg_norm_exp_div_den_le_on_Ioi hb hza ht) ht0.le).trans_eq
      (by ring)
  have h2 : ‖Complex.exp (-(t : ℂ)) / (t : ℂ)‖ ≤ Real.exp (-t) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact div_le_self (Real.exp_pos _).le ht.le
  rw [dgIntegrand2]
  have hD1 : 1 / den0 ≤ D := le_max_left _ _; have hD2 : 1 ≤ D := le_max_right _ _
  calc _ ≤ (1 / den0) * (t * Real.exp (-a * t)) + 1 * Real.exp (-t) := by
        linarith [(norm_sub_le _ _).trans (add_le_add h1 h2)]
    _ ≤ D * (t * Real.exp (-a * t)) + D * Real.exp (-t) := by gcongr
    _ = D * (t * Real.exp (-a * t) + Real.exp (-t)) := by ring

private theorem norm_dgIntegrand3_le_on_Ioc {b R : ℝ} (hb : 0 < b) :
    ∀ {z : ℂ}, ‖z - doubleGammaQ b / 2‖ ≤ R →
      ∀ t ∈ Ioc (0 : ℝ) 1, ‖dgIntegrand3 b z t‖ ≤ Real.exp R := by
  obtain ⟨_, _, hK⟩ := dg_sinhDouble_prod_bounds hb
  intro z hz t ht
  obtain ⟨hS_pos, hS_ge, _⟩ := hK t ht
  have hrew : dgIntegrand3 b z t =
      -(t : ℂ) ^ 2 * Complex.exp (-(z - doubleGammaQ b / 2) * (t : ℂ)) / (dgSinhProd b t : ℂ) := by
    rw [dgIntegrand3, mul_div_assoc, dg_exp_div_den_eq, mul_div_assoc]
  rw [hrew, norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
    Complex.norm_real, Real.norm_of_nonneg hS_pos.le, Complex.norm_exp, mul_re, neg_re, ofReal_re,
    neg_im, ofReal_im, mul_zero, sub_zero]
  have hre_le : (-(z - doubleGammaQ b / 2)).re * t ≤ R :=
    (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) ht.1.le).trans
      ((by rw [norm_neg] : ‖-(z - doubleGammaQ b / 2)‖ * t = ‖z - doubleGammaQ b / 2‖ * t).le.trans
        ((mul_le_mul hz ht.2 ht.1.le ((norm_nonneg _).trans hz)).trans_eq (mul_one R)))
  calc t ^ 2 * Real.exp (-(z - doubleGammaQ b / 2).re * t) / dgSinhProd b t ≤
        t ^ 2 * Real.exp R / dgSinhProd b t := by gcongr; exact hre_le
    _ ≤ t ^ 2 * Real.exp R / t ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht.1) hS_ge
    _ = Real.exp R := by field_simp [ht.1.ne']

private theorem norm_dgIntegrand3_le_on_Ioi {b a : ℝ} (hb : 0 < b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {z : ℂ}, a ≤ z.re →
      ∀ t ∈ Ioi (1 : ℝ), ‖dgIntegrand3 b z t‖ ≤ D * (t ^ 2 * Real.exp (-a * t)) := by
  have hden0 := dg_den0_pos hb
  refine ⟨1 / ((1 - Real.exp (-b)) * (1 - Real.exp (-b⁻¹))), by positivity,
    fun {z} hza t (ht : 1 < t) ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [dgIntegrand3, neg_mul, neg_div, norm_neg, mul_div_assoc, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg ht0.le]
  exact (mul_le_mul_of_nonneg_left (dg_norm_exp_div_den_le_on_Ioi hb hza ht)
    (sq_nonneg t)).trans_eq (by ring)

private theorem integrableOn_piecewise_Ioi {C : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 1)) :
    IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then C else g t) (Ioi 0) := by
  have hIoc : IntegrableOn (fun _ : ℝ ↦ C) (Ioc 0 1) := by simp [Real.volume_Ioc]
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  exact ⟨hIoc.congr_fun (fun t ht ↦ by simp [ht.2]) measurableSet_Ioc,
    hg.congr_fun (fun t ht ↦ by simp [not_le.mpr ht]) measurableSet_Ioi⟩

private theorem integrableOn_dg_majorant1 {a D₁ D₂ C : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun t : ℝ ↦ if t ≤ 1 then C else D₁ * (Real.exp (-a * t) + Real.exp (-t)) +
        D₂ * t ^ (-2 : ℝ)) (Ioi 0) := by
  refine integrableOn_piecewise_Ioi ?_
  have he1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi 1) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1
  have he2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
  exact ((he1.add he2).const_mul D₁).add
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul D₂)

private theorem integrableOn_dg_majorant2 {a D C : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun t : ℝ ↦ if t ≤ 1 then C else D * (t * Real.exp (-a * t) + Real.exp (-t))) (Ioi 0) := by
  refine integrableOn_piecewise_Ioi ?_
  have h1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-a * t)) (Ioi 1) :=
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 ha).mono_set
      (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
  exact (h1.add h2).const_mul D

private theorem integrableOn_dg_majorant3 {a D C : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then C else D * (t ^ 2 * Real.exp (-a * t))) (Ioi 0) :=
  integrableOn_piecewise_Ioi
    ((((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2 ha).mono_set
      (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t _ ↦ by simp [neg_mul])
        measurableSet_Ioi).const_mul D)

private theorem hasDerivAt_and_integrableOn_Ioi_of_dominated {b : ℝ} {f : ℂ → ℂ}
    {F F' : ℂ → ℝ → ℂ} {z : ℂ} (hz : 0 < z.re)
    (hf_eq : ∀ {w : ℂ}, 0 < w.re → ∫ t in Ioi (0 : ℝ), F w t = f w)
    (hF_meas : ∀ w : ℂ, Measurable (F w)) (hF'_meas : Measurable (F' z))
    (hF_int : IntegrableOn (F z) (Ioi 0)) {bound : ℝ → ℝ} (hbound_int : IntegrableOn bound (Ioi 0))
    (h_bound : ∀ t : ℝ, 0 < t → ∀ {w : ℂ}, z.re / 2 ≤ w.re →
      ‖w - doubleGammaQ b / 2‖ ≤ ‖z - doubleGammaQ b / 2‖ + z.re / 2 → ‖F' w t‖ ≤ bound t)
    (h_diff : ∀ t : ℝ, 0 < t → ∀ w : ℂ, HasDerivAt (fun u ↦ F u t) (F' w t) w) :
    IntegrableOn (F' z) (Ioi 0) ∧ HasDerivAt f (∫ t in Ioi (0 : ℝ), F' z t) z := by
  let r : ℝ := z.re / 2
  have hr : 0 < r := half_pos hz
  have hball (w : ℂ) (hw : w ∈ Metric.ball z r) :
      0 < w.re ∧ r ≤ w.re ∧ ‖w - doubleGammaQ b / 2‖ ≤ ‖z - doubleGammaQ b / 2‖ + r := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h := (Complex.abs_re_le_norm (w - z)).trans_lt hw
    rw [sub_re, abs_lt] at h
    have hwR : ‖w - doubleGammaQ b / 2‖ ≤ ‖z - doubleGammaQ b / 2‖ + r := by
      calc ‖w - doubleGammaQ b / 2‖ = ‖(w - z) + (z - doubleGammaQ b / 2)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - doubleGammaQ b / 2‖ := norm_add_le _ _
        _ ≤ ‖z - doubleGammaQ b / 2‖ + r := by linarith
    exact ⟨by dsimp [r] at h; linarith, by dsimp [r] at h ⊢; linarith, hwR⟩
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hr)
    (Eventually.of_forall fun w ↦ (hF_meas w).aestronglyMeasurable) hF_int
    hF'_meas.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
        exact h_bound t ht (hball w hw).2.1 (hball w hw).2.2) hbound_int
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _ using h_diff t ht w)
  refine ⟨hint.1, hint.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw using (hf_eq (hball w hw).1).symm

private theorem doubleGammaLog_deriv1_aux {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (dgIntegrand1 b z) (Ioi 0) ∧
      HasDerivAt (doubleGammaLog b) (∫ t in Ioi (0 : ℝ), dgIntegrand1 b z t) z := by
  let R : ℝ := ‖z - doubleGammaQ b / 2‖ + z.re / 2
  obtain ⟨C, _, hC⟩ := norm_dgIntegrand1_le_on_Ioc hb (by positivity : 0 ≤ R)
  obtain ⟨D₁, D₂, _, _, hD⟩ := norm_dgIntegrand1_le_on_Ioi hb (by positivity : 0 ≤ R)
  refine hasDerivAt_and_integrableOn_Ioi_of_dominated (b := b) (F := doubleGammaIntegrand b)
    (F' := dgIntegrand1 b) hz
    (fun hw ↦ by simp only [doubleGammaLog_def, hb, hw, and_self, ↓reduceIte])
    (fun w ↦ by rw [show doubleGammaIntegrand b w = _ from funext (doubleGammaIntegrand_def b w)]
                fun_prop)
    (by unfold dgIntegrand1; fun_prop) (integrableOn_doubleGammaIntegrand hb hz)
    (integrableOn_dg_majorant1 (C := C) (D₁ := D₁) (D₂ := D₂) (half_pos hz))
    (fun t ht _ hw_re hw_R ↦ by
      by_cases ht1 : t ≤ 1 <;> simp only [ht1, ↓reduceIte]
      exacts [hC hw_R t ⟨ht, ht1⟩, hD hw_re hw_R t (not_le.mp ht1)]) fun t ht w ↦ ?_
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hden := dg_den_ne_zero hb ht
  have h1 : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u * (t : ℂ)))
      (-(t : ℂ) * Complex.exp (-w * (t : ℂ))) w := by
    simpa [mul_comm] using ((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp
  have h2 : HasDerivAt (fun u : ℂ ↦ (doubleGammaQ b / 2 - u) ^ 2 / 2 * Complex.exp (-(t : ℂ)))
      (-(doubleGammaQ b / 2 - w) * Complex.exp (-(t : ℂ))) w :=
    ((((hasDerivAt_id w).const_sub (doubleGammaQ b / 2)).pow 2).div_const 2).mul_const
      (Complex.exp (-(t : ℂ))) |>.congr_deriv (by dsimp; ring)
  have h3 : HasDerivAt (fun u : ℂ ↦ (u - doubleGammaQ b / 2) / (t : ℂ)) ((t : ℂ)⁻¹) w := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_id w).sub_const (doubleGammaQ b / 2)).div_const (t : ℂ)
  let c₀ := Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))
  let d₀ := (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))
  have hcomb := ((((h1.sub_const c₀).div_const d₀).sub h2).add h3).const_mul ((t : ℂ)⁻¹)
  rw [show (fun u : ℂ ↦ doubleGammaIntegrand b u t) = _ from
    funext (fun u ↦ doubleGammaIntegrand_def b u t)]
  refine hcomb.congr_deriv ?_; dsimp only [dgIntegrand1, d₀]; field_simp [htC, hden]; ring

/-- First derivative of `Complex.doubleGammaLog b` on `{0 < z.re}` for `0 < b`. -/
theorem hasDerivAt_doubleGammaLog {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (doubleGammaLog b)
      (∫ t in Ioi (0 : ℝ), (-Complex.exp (-z * (t : ℂ)) /
          ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) +
        (doubleGammaQ b / 2 - z) / (t : ℂ) * Complex.exp (-(t : ℂ)) + 1 / (t : ℂ) ^ 2)) z :=
  (doubleGammaLog_deriv1_aux hb hz).2

/-- Value of `deriv (Complex.doubleGammaLog b) z` on `{0 < z.re}` for `0 < b`. -/
theorem deriv_doubleGammaLog {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    deriv (doubleGammaLog b) z =
      ∫ t in Ioi (0 : ℝ), (-Complex.exp (-z * (t : ℂ)) /
          ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) +
        (doubleGammaQ b / 2 - z) / (t : ℂ) * Complex.exp (-(t : ℂ)) + 1 / (t : ℂ) ^ 2) :=
  (hasDerivAt_doubleGammaLog hb hz).deriv

private theorem doubleGammaLog_deriv2_aux {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (dgIntegrand2 b z) (Ioi 0) ∧
      HasDerivAt (deriv (doubleGammaLog b)) (∫ t in Ioi (0 : ℝ), dgIntegrand2 b z t) z := by
  let R : ℝ := ‖z - doubleGammaQ b / 2‖ + z.re / 2
  obtain ⟨C, _, hC⟩ := norm_dgIntegrand2_le_on_Ioc hb (by positivity : 0 ≤ R)
  obtain ⟨D, _, hD⟩ := norm_dgIntegrand2_le_on_Ioi (a := z.re / 2) hb
  refine hasDerivAt_and_integrableOn_Ioi_of_dominated (b := b) (F := dgIntegrand1 b)
    (F' := dgIntegrand2 b) hz (fun hw ↦ (deriv_doubleGammaLog hb hw).symm)
    (fun _ ↦ by unfold dgIntegrand1; fun_prop) (by unfold dgIntegrand2; fun_prop)
    (doubleGammaLog_deriv1_aux hb hz).1
    (integrableOn_dg_majorant2 (C := C) (D := D) (half_pos hz))
    (fun t ht _ hw_re hw_R ↦ by
      by_cases ht1 : t ≤ 1 <;> simp only [ht1, ↓reduceIte]
      exacts [hC hw_R t ⟨ht, ht1⟩, hD hw_re t (not_le.mp ht1)]) fun t ht w ↦ ?_
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hden := dg_den_ne_zero hb ht
  have h1 : HasDerivAt (fun u : ℂ ↦ -Complex.exp (-u * (t : ℂ)))
      ((t : ℂ) * Complex.exp (-w * (t : ℂ))) w :=
    (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp.neg).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; ring_nf)
  have h2 : HasDerivAt (fun u : ℂ ↦ (doubleGammaQ b / 2 - u) / (t : ℂ) * Complex.exp (-(t : ℂ)))
      (-(Complex.exp (-(t : ℂ)) / (t : ℂ))) w :=
    ((((hasDerivAt_id w).const_sub (doubleGammaQ b / 2)).div_const (t : ℂ)).mul_const
      (Complex.exp (-(t : ℂ)))).congr_deriv (by ring)
  let d₀ := (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))
  refine (((h1.div_const d₀).add h2).add_const (1 / (t : ℂ) ^ 2)).congr_deriv ?_
  dsimp only [dgIntegrand2, d₀]; field_simp [htC, hden]; ring

/-- Second derivative of `Complex.doubleGammaLog b` via `HasDerivAt` on `{0 < z.re}`. -/
theorem hasDerivAt_doubleGammaLog_deriv1 {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (deriv (doubleGammaLog b))
      (∫ t in Ioi (0 : ℝ), ((t : ℂ) * Complex.exp (-z * (t : ℂ)) /
          ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) -
        Complex.exp (-(t : ℂ)) / (t : ℂ))) z :=
  (doubleGammaLog_deriv2_aux hb hz).2

/-- Value of `iteratedDeriv 2 (Complex.doubleGammaLog b) z` on `{0 < z.re}` for `0 < b`. -/
theorem iteratedDeriv_two_doubleGammaLog {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv 2 (doubleGammaLog b) z =
      ∫ t in Ioi (0 : ℝ), ((t : ℂ) * Complex.exp (-z * (t : ℂ)) /
          ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) -
        Complex.exp (-(t : ℂ)) / (t : ℂ)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hasDerivAt_doubleGammaLog_deriv1 hb hz).deriv

private theorem doubleGammaLog_deriv3_aux {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (dgIntegrand3 b z) (Ioi 0) ∧
      HasDerivAt (iteratedDeriv 2 (doubleGammaLog b))
        (∫ t in Ioi (0 : ℝ), dgIntegrand3 b z t) z := by
  let R : ℝ := ‖z - doubleGammaQ b / 2‖ + z.re / 2
  obtain ⟨D, _, hD⟩ := norm_dgIntegrand3_le_on_Ioi (a := z.re / 2) hb
  refine hasDerivAt_and_integrableOn_Ioi_of_dominated (b := b) (F := dgIntegrand2 b)
    (F' := dgIntegrand3 b) hz (fun hw ↦ (iteratedDeriv_two_doubleGammaLog hb hw).symm)
    (fun _ ↦ by unfold dgIntegrand2; fun_prop) (by unfold dgIntegrand3; fun_prop)
    (doubleGammaLog_deriv2_aux hb hz).1
    (integrableOn_dg_majorant3 (C := Real.exp R) (D := D) (half_pos hz))
    (fun t ht _ hw_re hw_R ↦ by
      by_cases ht1 : t ≤ 1 <;> simp only [ht1, ↓reduceIte]
      exacts [norm_dgIntegrand3_le_on_Ioc hb hw_R t ⟨ht, ht1⟩, hD hw_re t (not_le.mp ht1)])
    fun t _ w ↦ ?_
  let d₀ := (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))
  have h1 : HasDerivAt (fun u : ℂ ↦ (t : ℂ) * Complex.exp (-u * (t : ℂ)))
      (-(t : ℂ) ^ 2 * Complex.exp (-w * (t : ℂ))) w :=
    ((((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp).const_mul (t : ℂ)).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; ring_nf)
  exact ((h1.div_const d₀).sub_const (Complex.exp (-(t : ℂ)) / (t : ℂ))).congr_deriv rfl

/-- Third derivative of `Complex.doubleGammaLog b` via `HasDerivAt` on `{0 < z.re}`. -/
theorem hasDerivAt_doubleGammaLog_deriv2 {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (iteratedDeriv 2 (doubleGammaLog b)) (-∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ 2 * Complex.exp (-z * (t : ℂ)) /
        ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))))) z := by
  refine (doubleGammaLog_deriv3_aux hb hz).2.congr_deriv ?_; rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [dgIntegrand3]; ring

/-- Value of `iteratedDeriv 3 (Complex.doubleGammaLog b) z` on `{0 < z.re}` for `0 < b`. -/
theorem iteratedDeriv_three_doubleGammaLog {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv 3 (doubleGammaLog b) z = -∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ 2 * Complex.exp (-z * (t : ℂ)) /
        ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) := by
  rw [iteratedDeriv_succ]; exact (hasDerivAt_doubleGammaLog_deriv2 hb hz).deriv

private theorem re_setIntegral_Ioi_eq {g : ℝ → ℂ} {f : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hfg : ∀ t : ℝ, (g t).re = f t) :
    (∫ t in Ioi (0 : ℝ), g t).re = (∫ t in Ioi (0 : ℝ), f t) ∧ IntegrableOn f (Ioi 0) := by
  refine ⟨?_, IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hg)
    (fun t _ ↦ hfg t) measurableSet_Ioi⟩
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hfg t

end Complex

/-! ### Real specializations on `(0, ∞)` -/

namespace Real

private theorem hasDerivAt_doubleGammaLog_eq_re {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (doubleGammaLog b) (deriv (Complex.doubleGammaLog b) (x : ℂ)).re x := by
  have hz : 0 < (x : ℂ).re := by simpa using hx
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Complex.hasDerivAt_doubleGammaLog hb hz).comp_ofReal
  have hfun : (⇑Complex.reCLM ∘ fun s : ℝ ↦ Complex.doubleGammaLog b (s : ℂ)) = doubleGammaLog b :=
    by ext s; simp [Complex.doubleGammaLog_ofReal]
  rw [hfun, Complex.reCLM_apply, ← Complex.deriv_doubleGammaLog hb hz] at hre; exact hre

/-- First derivative of `Real.doubleGammaLog b` on `(0, ∞)` for `0 < b`. -/
theorem hasDerivAt_doubleGammaLog {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (doubleGammaLog b) (∫ t in Ioi (0 : ℝ),
      (-Real.exp (-x * t) / ((1 - Real.exp (-b * t)) * (1 - Real.exp (-b⁻¹ * t))) +
        (doubleGammaQ b / 2 - x) / t * Real.exp (-t) + 1 / t ^ 2)) x := by
  have hz : 0 < (x : ℂ).re := by simpa using hx
  refine (hasDerivAt_doubleGammaLog_eq_re hb hx).congr_deriv ?_
  rw [Complex.deriv_doubleGammaLog hb hz]
  exact (Complex.re_setIntegral_Ioi_eq (Complex.doubleGammaLog_deriv1_aux hb hz).1 fun t ↦ by
    rw [Complex.dgIntegrand1, ← Complex.doubleGammaQ_ofReal]
    have hc : -Complex.exp (-(x : ℂ) * (t : ℂ)) /
          ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) +
        ((doubleGammaQ b : ℂ) / 2 - (x : ℂ)) / (t : ℂ) * Complex.exp (-(t : ℂ)) + 1 / (t : ℂ) ^ 2 =
        ((-Real.exp (-x * t) / ((1 - Real.exp (-b * t)) * (1 - Real.exp (-b⁻¹ * t))) +
          (doubleGammaQ b / 2 - x) / t * Real.exp (-t) + 1 / t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf
    rw [hc, Complex.ofReal_re]).1

/-- Value of `deriv (Real.doubleGammaLog b) x` on `(0, ∞)` for `0 < b`. -/
theorem deriv_doubleGammaLog {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    deriv (Real.doubleGammaLog b) x = ∫ t in Ioi (0 : ℝ),
      (-Real.exp (-x * t) / ((1 - Real.exp (-b * t)) * (1 - Real.exp (-b⁻¹ * t))) +
        (doubleGammaQ b / 2 - x) / t * Real.exp (-t) + 1 / t ^ 2) :=
  (hasDerivAt_doubleGammaLog hb hx).deriv

end Real

/-! ### Special values and polygamma identities at `b = 1` -/

namespace Complex

private theorem integral_Ioi_eq_sub_of_hasDerivAt {f H : ℝ → ℝ} {a b : ℝ}
    (hf_int : IntegrableOn f (Ioi 0)) (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt H (f t) t)
    (hH_zero : Tendsto H (𝓝[>] 0) (𝓝 a)) (hH_top : Tendsto H atTop (𝓝 b)) :
    ∫ t in Ioi (0 : ℝ), f t = b - a := by
  have h_eps (ε : ℝ) (hε : 0 < ε) : ∫ t in Ioi ε, f t = b - H ε := by
    have h_int_lim := intervalIntegral_tendsto_integral_Ioi ε
      (hf_int.mono_set (Ioi_subset_Ioi hε.le)) tendsto_id
    have h_ftc : (fun R : ℝ ↦ ∫ t in ε..R, f t) =ᶠ[atTop] fun R : ℝ ↦ H R - H ε := by
      filter_upwards [eventually_ge_atTop ε] with R hR
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ by rw [uIcc_of_le hR] at ht; exact hderiv t (lt_of_lt_of_le hε ht.1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
          (hf_int.mono_set fun t ht ↦ lt_trans hε ht.1))
    exact tendsto_nhds_unique h_int_lim ((hH_top.sub tendsto_const_nhds).congr' h_ftc.symm)
  have h_prim := hf_int.continuousWithinAt_Ici_primitive_Ioi.mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact tendsto_nhds_unique h_prim ((tendsto_const_nhds.sub hH_zero).congr'
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using (h_eps ε hε).symm))

private theorem dg_den_one_eq (t : ℝ) :
    (1 - Complex.exp (-((1 : ℝ) : ℂ) * (t : ℂ))) *
      (1 - Complex.exp (-(((1 : ℝ) : ℂ))⁻¹ * (t : ℂ))) = (((1 - Real.exp (-t)) ^ 2 : ℝ) : ℂ) := by
  push_cast; simp [sq]

private theorem dg_one_sub_exp_neg_ne_zero {t : ℝ} (ht : 0 < t) : 1 - Real.exp (-t) ≠ 0 :=
  (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'

private theorem dg_hasDerivAt_one_sub_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t :=
  ((hasDerivAt_id t).neg.exp.const_sub 1).congr_deriv (by dsimp; ring)

private theorem dg_tendsto_one_sub_exp_neg_atTop :
    Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero

private theorem tendsto_div_one_sub_exp_neg_nhdsGT_zero {g H : ℝ → ℝ} {c : ℝ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (h_eq : ∀ t : ℝ, 0 < t → 1 - Real.exp (-t) ≠ 0 → g t / ((1 - Real.exp (-t)) / t) = H t) :
    Tendsto H (𝓝[>] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) 1 0 := by
    simpa using dg_hasDerivAt_one_sub_exp_neg 0
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (ht : 0 < _) ↦
    Set.mem_compl_singleton_iff.mpr ht.ne'
  have hden : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (𝓝[>] 0) (𝓝 1) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 hsub)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field])
  have hdiv := hg.div hden one_ne_zero; rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact h_eq t ht (dg_one_sub_exp_neg_ne_zero ht)

/-- Special value `(deriv (Complex.doubleGammaLog 1) 1).re = 1 / 2`. -/
theorem re_deriv_doubleGammaLog_one_one : (deriv (Complex.doubleGammaLog 1) 1).re = 1 / 2 := by
  have hre_int := re_setIntegral_Ioi_eq
    (doubleGammaLog_deriv1_aux zero_lt_one (by norm_num : 0 < (1 : ℂ).re)).1
    (f := fun t ↦ 1 / t ^ 2 - Real.exp (-t) / (1 - Real.exp (-t)) ^ 2) fun t ↦ by
      rw [dgIntegrand1, doubleGammaQ_one, dg_den_one_eq]
      have hcast : -Complex.exp (-(1 : ℂ) * (t : ℂ)) / (((1 - Real.exp (-t)) ^ 2 : ℝ) : ℂ) +
          ((2 : ℂ) / 2 - 1) / (t : ℂ) * Complex.exp (-(t : ℂ)) + 1 / (t : ℂ) ^ 2 =
          ((1 / t ^ 2 - Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf
      rw [hcast, Complex.ofReal_re]
  let H : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t))⁻¹ - t⁻¹
  have hH_deriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt H (1 / t ^ 2 - Real.exp (-t) / (1 - Real.exp (-t)) ^ 2) t :=
    (((dg_hasDerivAt_one_sub_exp_neg t).inv (dg_one_sub_exp_neg_ne_zero ht)).sub
      (hasDerivAt_inv ht.ne')).congr_deriv (by ring)
  have hH_top : Tendsto H atTop (𝓝 1) := by
    have h2 := (dg_tendsto_one_sub_exp_neg_atTop.inv₀ one_ne_zero).sub tendsto_inv_atTop_zero
    rw [inv_one, sub_zero] at h2; exact h2.congr fun _ ↦ rfl
  have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hq_sub : Tendsto (fun t : ℝ ↦ (Real.exp (-t) - 1 + t) / t ^ 2 - 1 / 2) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ (by simpa using ht0.const_mul (Real.exp 1))
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      have hq := dg_abs_exp_sub_quadratic_le (x := -t) (M := 1) (by rwa [abs_neg, abs_of_pos ht0])
      rw [abs_neg, abs_of_pos ht0, show (-t) ^ 2 = t ^ 2 by ring,
        show Real.exp (-t) - 1 - -t - t ^ 2 / 2 = Real.exp (-t) - 1 + t - t ^ 2 / 2 by ring] at hq
      rw [show (Real.exp (-t) - 1 + t) / t ^ 2 - 1 / 2 =
          (Real.exp (-t) - 1 + t - t ^ 2 / 2) / t ^ 2 by field_simp [ht0.ne'],
        Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht0)]
      exact (div_le_div_of_nonneg_right hq (sq_nonneg t)).trans_eq (by field_simp [ht0.ne'])
    exact tendsto_div_one_sub_exp_neg_nhdsGT_zero (by simpa using hq_sub.add_const (1 / 2 : ℝ))
      fun t ht hden ↦ by dsimp only [H]; field_simp [ht.ne', hden]; ring
  have hval := integral_Ioi_eq_sub_of_hasDerivAt hre_int.2 hH_deriv hH_zero hH_top
  rw [deriv_doubleGammaLog zero_lt_one (by norm_num : 0 < (1 : ℂ).re)]
  exact hre_int.1.trans (hval.trans (by norm_num))

/-- Special value `(iteratedDeriv 2 (Complex.doubleGammaLog 1) 1).re = 1 + γ`. -/
theorem re_iteratedDeriv_two_doubleGammaLog_one_one :
    (iteratedDeriv 2 (doubleGammaLog 1) 1).re = 1 + Real.eulerMascheroniConstant := by
  have hre_int := re_setIntegral_Ioi_eq
    (doubleGammaLog_deriv2_aux zero_lt_one (by norm_num : 0 < (1 : ℂ).re)).1
    (f := fun t ↦ t * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 - Real.exp (-t) / t) fun t ↦ by
      rw [dgIntegrand2, dg_den_one_eq]
      have hcast : (t : ℂ) * Complex.exp (-(1 : ℂ) * (t : ℂ)) /
            (((1 - Real.exp (-t)) ^ 2 : ℝ) : ℂ) - Complex.exp (-(t : ℂ)) / (t : ℂ) =
          ((t * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 - Real.exp (-t) / t : ℝ) : ℂ) := by
        push_cast; ring_nf
      rw [hcast, Complex.ofReal_re]
  have h1_int : IntegrableOn
      (fun t : ℝ ↦ t * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 -
        Real.exp (-t) / (1 - Real.exp (-t))) (Ioi 0) :=
    (hre_int.2.sub Real.integrableOn_euler_kernel_Ioi).congr_fun
      (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  let H : ℝ → ℝ := fun t ↦ -(t * Real.exp (-t) / (1 - Real.exp (-t)))
  have hH_deriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt H (t * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 -
        Real.exp (-t) / (1 - Real.exp (-t))) t := by
    have hden := dg_one_sub_exp_neg_ne_zero ht
    have hnum : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s))
        (1 * Real.exp (-t) + t * (-Real.exp (-t))) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_id t).neg.exp.congr_deriv (by dsimp; ring))
    exact (hnum.div (dg_hasDerivAt_one_sub_exp_neg t) hden).neg.congr_deriv
      (by field_simp [hden]; ring)
  have hH_top : Tendsto H atTop (𝓝 0) := by
    have hnum : Tendsto (fun t : ℝ ↦ -(t * Real.exp (-t))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
    have hdiv := hnum.div dg_tendsto_one_sub_exp_neg_atTop one_ne_zero
    rw [zero_div] at hdiv; exact hdiv.congr fun t ↦ by simp only [Pi.div_apply, H]; ring
  have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 (-1)) := by
    have h0 : ContinuousAt (fun t : ℝ ↦ -Real.exp (-t)) 0 := by fun_prop
    exact tendsto_div_one_sub_exp_neg_nhdsGT_zero (g := fun t ↦ -Real.exp (-t)) (c := -1)
      (by simpa using h0.tendsto.mono_left nhdsWithin_le_nhds)
      fun t ht _ ↦ by dsimp only [H]; field_simp [ht.ne']
  have hval := integral_Ioi_eq_sub_of_hasDerivAt h1_int hH_deriv hH_zero hH_top
  have hsplit : ∫ t in Ioi (0 : ℝ),
        (t * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 - Real.exp (-t) / t) =
      (∫ t in Ioi (0 : ℝ), (t * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 -
        Real.exp (-t) / (1 - Real.exp (-t)))) +
      ∫ t in Ioi (0 : ℝ), (1 / (1 - Real.exp (-t)) - 1 / t) * Real.exp (-t) := by
    rw [← integral_add h1_int Real.integrableOn_euler_kernel_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [iteratedDeriv_two_doubleGammaLog zero_lt_one (by norm_num : 0 < (1 : ℂ).re)]
  exact hre_int.1.trans (by rw [hsplit, hval, ← Real.eulerMascheroniConstant_eq_integral]; ring)

/-- Polygamma decomposition of the third derivative of `Complex.doubleGammaLog 1` along `(0, ∞)`. -/
theorem neg_re_iteratedDeriv_three_doubleGammaLog_one {x : ℝ} (hx : 0 < x) :
    -(iteratedDeriv 3 (doubleGammaLog 1) (x : ℂ)).re =
      2 * Real.polygamma 1 x + (x - 1) * Real.polygamma 2 x := by
  have hxC : 0 < (x : ℂ).re := by simpa using hx
  have hre_int := re_setIntegral_Ioi_eq (doubleGammaLog_deriv3_aux zero_lt_one hxC).1
    (f := fun t ↦ -(t ^ 2 * Real.exp (-x * t) / (1 - Real.exp (-t)) ^ 2)) fun t ↦ by
      rw [dgIntegrand3, dg_den_one_eq]
      have hcast : -(t : ℂ) ^ 2 * Complex.exp (-(x : ℂ) * (t : ℂ)) /
          (((1 - Real.exp (-t)) ^ 2 : ℝ) : ℂ) =
          ((-(t ^ 2 * Real.exp (-x * t) / (1 - Real.exp (-t)) ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]
  have hint_pos : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-x * t) / (1 - Real.exp (-t)) ^ 2)
      (Ioi 0) := (IntegrableOn.neg hre_int.2).congr_fun (fun _ _ ↦ neg_neg _) measurableSet_Ioi
  have hval_re : -(iteratedDeriv 3 (doubleGammaLog 1) (x : ℂ)).re =
      ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-x * t) / (1 - Real.exp (-t)) ^ 2 := by
    have h3 : iteratedDeriv 3 (doubleGammaLog 1) (x : ℂ) =
        ∫ t in Ioi (0 : ℝ), dgIntegrand3 1 (x : ℂ) t := by
      rw [iteratedDeriv_three_doubleGammaLog zero_lt_one hxC, ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [dgIntegrand3]; ring
    rw [h3, hre_int.1, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ neg_neg _
  have hi1 := (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (m := 1) le_rfl hx).const_mul (-2)
  have hi2 :=
    (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (m := 2) (by norm_num) hx).const_mul (x - 1)
  let f : ℝ → ℝ := fun t ↦ (-2 : ℝ) * (t ^ 1 * Real.exp (-x * t) / (1 - Real.exp (-t))) +
    (x - 1) * (t ^ 2 * Real.exp (-x * t) / (1 - Real.exp (-t))) +
    t ^ 2 * Real.exp (-x * t) / (1 - Real.exp (-t)) ^ 2
  have hf_int : IntegrableOn f (Ioi 0) := (hi1.add hi2).add hint_pos
  let H : ℝ → ℝ := fun t ↦ -(t ^ 2 * Real.exp (-x * t) / (1 - Real.exp (-t)))
  have hH_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt H (f t) t := by
    have hden := dg_one_sub_exp_neg_ne_zero ht
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-x * s)) (-x * Real.exp (-x * t)) t :=
      (((hasDerivAt_id t).const_mul (-x)).exp).congr_deriv (by simp only [id_eq]; ring)
    exact (((hasDerivAt_pow 2 t).mul he).div (dg_hasDerivAt_one_sub_exp_neg t) hden).neg.congr_deriv
      (by dsimp only [f, Pi.mul_apply]; field_simp [hden]; ring)
  have hH_top : Tendsto H atTop (𝓝 0) := by
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) x hx
    have hnum : Tendsto (fun t : ℝ ↦ -(t ^ 2 * Real.exp (-x * t))) atTop (𝓝 0) := by
      simpa only [neg_zero] using (h0.neg.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]))
    have hdiv := hnum.div dg_tendsto_one_sub_exp_neg_atTop one_ne_zero
    rw [zero_div] at hdiv; exact hdiv.congr fun t ↦ by simp only [Pi.div_apply, H]; ring
  have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun t : ℝ ↦ -(t * Real.exp (-x * t))) 0 := by fun_prop
    exact tendsto_div_one_sub_exp_neg_nhdsGT_zero
      (by simpa only [mul_zero, zero_mul, neg_zero] using h0.tendsto.mono_left nhdsWithin_le_nhds)
      fun t ht _ ↦ by dsimp only [H]; field_simp [ht.ne']
  have hzero := integral_Ioi_eq_sub_of_hasDerivAt hf_int hH_deriv hH_zero hH_top
  have hsplit : ∫ t in Ioi (0 : ℝ), f t =
      (-2 : ℝ) * (∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-x * t) / (1 - Real.exp (-t))) +
        (x - 1) * (∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-x * t) / (1 - Real.exp (-t))) +
        ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-x * t) / (1 - Real.exp (-t)) ^ 2 := by
    have ha1 := integral_add (hi1.add hi2) hint_pos; have ha2 := integral_add hi1 hi2
    dsimp only [Pi.add_apply] at ha1 ha2; change ∫ t in Ioi (0 : ℝ), (_ + _ + _) = _
    rw [ha1, ha2, integral_const_mul, integral_const_mul]
  have hp1 := by simpa only [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul] using
    Real.neg_one_pow_mul_polygamma_eq_integral (m := 1) le_rfl hx
  have hp2 := by simpa only [show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num, neg_one_mul] using
    Real.neg_one_pow_mul_polygamma_eq_integral (m := 2) (by norm_num) hx
  rw [sub_zero, hsplit, ← hp1, ← hp2, ← hval_re] at hzero; linarith

end Complex

namespace Real

/-- Special value `deriv (Real.doubleGammaLog 1) 1 = 1 / 2`. -/
theorem deriv_doubleGammaLog_one_one : deriv (Real.doubleGammaLog 1) 1 = 1 / 2 :=
  (hasDerivAt_doubleGammaLog_eq_re zero_lt_one zero_lt_one).deriv.trans
    (by rw [Complex.ofReal_one, Complex.re_deriv_doubleGammaLog_one_one])

end Real
