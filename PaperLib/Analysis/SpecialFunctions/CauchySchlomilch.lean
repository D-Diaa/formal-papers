/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cauchy--Schlömilch Exponential Integrals and Hyperbolic Pairwise Kernels

This module develops the Cauchy--Schlömilch exponential integrals over `(0, ∞)`,
$$J(a, b) = \int_0^\infty e^{-(a t^2 + b / t^2)} \, \mathrm{d}t, \qquad
I(a, b) = \int_0^\infty (a t^2 + b / t^2) e^{-(a t^2 + b / t^2)} \, \mathrm{d}t$$
for $a > 0$ and $b \ge 0$, without differentiation under the integral sign, via the inversion
symmetry $t \mapsto \sqrt{b/a}/t$ and the diffeomorphism $\varphi(t) = \sqrt{a}\,t - \sqrt{b}/t$
onto $\mathbb{R}$. It then applies these formulas to the pairwise hyperbolic squared height kernel
$$Q(t; h_1, h_2) = \frac{1}{4}\left(t^2 + 2(h_1^2 + h_2^2) +
\frac{(h_2^2 - h_1^2)^2}{t^2}\right),$$
evaluates the quadrant Gaussian integrals involving $\max(h_1^2, h_2^2)$, and establishes closed
forms for the resulting triple integrals over $(0, \infty)^3$ in both Bochner (`ℝ`) and Lebesgue
(`ℝ≥0∞`) form.

## Main declarations

* `Real.cauchySchlomilchExp`, `Real.cauchySchlomilchExp_def`,
  `Real.integrableOn_exp_neg_quad_inv_sq_Ioi`, `Real.cauchySchlomilchExp_eq`,
  `Real.cauchySchlomilchExp_zero_right`: definition, half-line integrability, exact closed form
  for $J(a, b)$, and $b = 0$ specialization.
* `Real.cauchySchlomilchWeightedExp`, `Real.cauchySchlomilchWeightedExp_def`,
  `Real.integrableOn_quad_inv_sq_mul_exp_neg_Ioi`, `Real.cauchySchlomilchWeightedExp_eq`,
  `Real.cauchySchlomilchWeightedExp_zero_right`: definition, half-line integrability, exact closed
  form for $I(a, b)$, and $b = 0$ specialization.
* `Real.pairwiseHyperbolicSq`, `Real.pairwiseHyperbolicSq_def`,
  `Real.pairwiseHyperbolicSq_nonneg`, `Real.pairwiseHyperbolicSq_comm`,
  `Real.pairwiseHyperbolicSq_neg_left`, `Real.pairwiseHyperbolicSq_neg_mid`,
  `Real.pairwiseHyperbolicSq_neg_right`, `Real.pairwiseHyperbolicSq_self`: definition,
  nonnegativity, symmetry, parity, and diagonal evaluation of $Q(t; h_1, h_2)$.
* `Real.integrableOn_exp_neg_mul_pairwiseHyperbolicSq`,
  `Real.integral_Ioi_exp_neg_mul_pairwiseHyperbolicSq`,
  `Real.integrableOn_mul_pairwiseHyperbolicSq_exp_neg`,
  `Real.integral_Ioi_mul_pairwiseHyperbolicSq_exp_neg`: inner $t$-integrals over $(0, \infty)$
  yielding $\max(h_1^2, h_2^2)$ Gaussian weights.
* `Real.lintegral_Ioi_Ioi_exp_neg_mul_max_sq`, `Real.lintegral_Ioi_Ioi_max_sq_mul_exp_neg`,
  `Real.integrableOn_Ioi_prod_exp_neg_mul_max_sq`,
  `Real.integrableOn_Ioi_prod_max_sq_mul_exp_neg`, `Real.integral_Ioi_Ioi_exp_neg_mul_max_sq`,
  `Real.integral_Ioi_Ioi_max_sq_mul_exp_neg`: quadrant $\max(h_1^2, h_2^2)$ Gaussian integrals
  in `ℝ≥0∞` and `ℝ`.
* `Real.integral_triple_Ioi_exp_neg_mul_pairwiseHyperbolicSq`,
  `Real.integral_triple_Ioi_exp_neg_mul_pairwiseHyperbolicSq_rpow`,
  `Real.integral_triple_Ioi_mul_pairwiseHyperbolicSq_exp_neg`,
  `Real.integral_triple_Ioi_mul_pairwiseHyperbolicSq_exp_neg_rpow`,
  `Real.lintegral_triple_Ioi_exp_neg_mul_pairwiseHyperbolicSq`,
  `Real.lintegral_triple_Ioi_exp_neg_mul_pairwiseHyperbolicSq_rpow`,
  `Real.lintegral_triple_Ioi_mul_pairwiseHyperbolicSq_exp_neg`,
  `Real.lintegral_triple_Ioi_mul_pairwiseHyperbolicSq_exp_neg_rpow`: triple integrals over
  $(0, \infty)^3$ in `ℝ` and `ℝ≥0∞`.
* `Real.cauchySchlomilchExp_one_zero`, `Real.cauchySchlomilchExp_one_one`,
  `Real.cauchySchlomilchWeightedExp_one_one`, `Real.not_integrableOn_exp_neg_quad_inv_sq_nonpos`:
  concrete evaluation benchmarks and non-integrability sharpness witness.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Real

/-! ### Private change-of-variables and elementary helpers -/

private lemma quad_inv_sq_eq_sub_sq_add {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ≠ 0) :
    a * t ^ 2 + b / t ^ 2 = (√a * t - √b / t) ^ 2 + 2 * √(a * b) := by
  have ha2 : √a ^ 2 = a := sq_sqrt ha
  have hb2 : √b ^ 2 = b := sq_sqrt hb
  have hab : √a * √b = √(a * b) := (sqrt_mul ha b).symm
  field_simp [ht]
  rw [← hab]
  have hring : (t ^ 2 * √a - √b) ^ 2 + t ^ 2 * 2 * (√a * √b) = √a ^ 2 * t ^ 4 + √b ^ 2 := by ring
  rw [hring, ha2, hb2]

private lemma mul_exp_neg_le_two_mul_exp_neg_half (x : ℝ) :
    x * exp (-x) ≤ 2 * exp (-(x / 2)) := by
  have h1 : x / 2 ≤ exp (x / 2) := by linarith [add_one_le_exp (x / 2)]
  have h2 : x ≤ 2 * exp (x / 2) := by linarith
  have hpos : 0 ≤ exp (-x) := (exp_pos _).le
  calc
    x * exp (-x) ≤ (2 * exp (x / 2)) * exp (-x) := mul_le_mul_of_nonneg_right h2 hpos
    _ = 2 * (exp (x / 2) * exp (-x)) := by ring
    _ = 2 * exp (-(x / 2)) := by
      rw [← exp_add]
      congr 2
      ring

private lemma integral_Ioi_even_comp_cauchySchlomilch {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : ℝ → ℝ} (hg_even : ∀ x, g (-x) = g x)
    (hg_int : IntegrableOn (fun t : ℝ ↦ g (√a * t - √b / t)) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), g (√a * t - √b / t) = (∫ y : ℝ, g y) / (2 * √a) := by
  let c : ℝ := √(b / a)
  have hc : 0 < c := by positivity
  let ψ : ℝ → ℝ := fun t ↦ c / t
  have hψ_img : ψ '' Ioi 0 = Ioi 0 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨c / y, div_pos hc hy, ?_⟩⟩
    · rintro ⟨t, ht, rfl⟩
      exact div_pos hc ht
    · dsimp [ψ]
      field_simp [hc.ne', hy.ne']
  have hψ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (-c / t ^ 2) (Ioi 0) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hd : HasDerivAt (fun x : ℝ ↦ c * x⁻¹) (c * -(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht0).const_mul c
    have hd' : HasDerivAt ψ (-c / t ^ 2) t := by
      convert hd using 1
      · ext x; exact div_eq_mul_inv c x
      · ring
    exact hd'.hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioi 0) := by
    intro x hx y hy hxy
    dsimp [ψ] at hxy
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hy0 : y ≠ 0 := ne_of_gt hy
    have hmul : c * y = c * x := by
      calc
        c * y = (c / x) * (x * y) := by field_simp [hx0]
        _ = (c / y) * (x * y) := by rw [hxy]
        _ = c * x := by field_simp [hy0]
    exact (mul_left_cancel₀ hc.ne' hmul).symm
  let φ : ℝ → ℝ := fun t ↦ √a * t - √b / t
  have hφ_symm : ∀ {t : ℝ}, 0 < t → φ (ψ t) = -φ t := by
    intro t ht
    dsimp [φ, ψ, c]
    rw [sqrt_div hb.le]
    have hsa : √a ≠ 0 := (sqrt_pos.mpr ha).ne'
    have hsb : √b ≠ 0 := (sqrt_pos.mpr hb).ne'
    field_simp [ht.ne', hsa, hsb]
    ring
  have hc_mul_sa : √a * c = √b := by
    dsimp [c]
    rw [sqrt_div hb.le, mul_div_cancel₀ _ (sqrt_pos.mpr ha).ne']
  have hψ_int : IntegrableOn (fun t : ℝ ↦ (√b / t ^ 2) * g (φ t)) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ |-c / t ^ 2| • g (φ (ψ t))) (Ioi 0) := by
      rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hψ_deriv
        hψ_inj (fun s ↦ g (φ s)), hψ_img]
      exact hg_int
    refine IntegrableOn.congr_fun (h1.const_mul (√a)) (fun t ht ↦ ?_) measurableSet_Ioi
    have hneg : |-c / t ^ 2| = c / t ^ 2 := by
      rw [neg_div, abs_neg, abs_of_pos (div_pos hc (sq_pos_of_pos ht))]
    simp only [smul_eq_mul, hneg, hφ_symm ht, hg_even]
    rw [← mul_assoc, ← mul_div_assoc, hc_mul_sa]
  have hψ_eq : ∫ t in Ioi (0 : ℝ), (√b / t ^ 2) * g (φ t) =
      √a * ∫ t in Ioi (0 : ℝ), g (φ t) := by
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj
      (fun s ↦ g (φ s))
    rw [hψ_img] at hcov
    have hcov' : ∫ t in Ioi (0 : ℝ), (c / t ^ 2) * g (φ t) = ∫ s in Ioi (0 : ℝ), g (φ s) := by
      calc
        ∫ t in Ioi (0 : ℝ), (c / t ^ 2) * g (φ t)
          = ∫ t in Ioi (0 : ℝ), |-c / t ^ 2| • g (φ (ψ t)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
            have hneg : |-c / t ^ 2| = c / t ^ 2 := by
              rw [neg_div, abs_neg, abs_of_pos (div_pos hc (sq_pos_of_pos ht))]
            simp only [smul_eq_mul, hneg, hφ_symm ht, hg_even]
        _ = ∫ s in Ioi (0 : ℝ), g (φ s) := hcov.symm
    calc
      ∫ t in Ioi (0 : ℝ), (√b / t ^ 2) * g (φ t)
        = ∫ t in Ioi (0 : ℝ), √a * ((c / t ^ 2) * g (φ t)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [← mul_assoc, ← mul_div_assoc, hc_mul_sa]
      _ = √a * ∫ t in Ioi (0 : ℝ), (c / t ^ 2) * g (φ t) := integral_const_mul _ _
      _ = √a * ∫ t in Ioi (0 : ℝ), g (φ t) := by rw [hcov']
  have hφ_img : φ '' Ioi 0 = univ := by
    refine eq_univ_iff_forall.mpr fun y ↦ ?_
    let R : ℝ := √(y ^ 2 + 4 * √(a * b))
    have hR2 : R ^ 2 = y ^ 2 + 4 * √(a * b) := sq_sqrt (by positivity)
    have hlt : y ^ 2 < y ^ 2 + 4 * √(a * b) := by
      have : 0 < 4 * √(a * b) := by positivity
      linarith
    have hyR_lt : |y| < R := by
      rw [← sqrt_sq_eq_abs y]
      exact sqrt_lt_sqrt (sq_nonneg y) hlt
    have hyR_pos : 0 < y + R := by linarith [neg_le_abs y]
    have ht_pos : 0 < (y + R) / (2 * √a) := div_pos hyR_pos (by positivity)
    refine ⟨(y + R) / (2 * √a), ht_pos, ?_⟩
    dsimp [φ]
    have hsa : √a ≠ 0 := (sqrt_pos.mpr ha).ne'
    have hmul_ab : √a * √b = √(a * b) := (sqrt_mul ha.le b).symm
    field_simp [hsa, hyR_pos.ne']
    nlinarith [hR2, hmul_ab, sq_sqrt ha.le]
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (√a + √b / t ^ 2) (Ioi 0) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hd1 : HasDerivAt (fun x : ℝ ↦ √a * x) (√a) t := by
      simpa using (hasDerivAt_id' t).const_mul (√a)
    have hd2 : HasDerivAt (fun x : ℝ ↦ √b * x⁻¹) (√b * -(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht0).const_mul (√b)
    have hd : HasDerivAt φ (√a + √b / t ^ 2) t := by
      convert hd1.sub hd2 using 1
      · ext x; dsimp [φ]; rw [div_eq_mul_inv]
      · ring
    exact hd.hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro x hx y hy hxy
    dsimp [φ] at hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have hfac : (x - y) * (√a + √b / (x * y)) = 0 := by
      have hx0 : x ≠ 0 := ne_of_gt hx'
      have hy0 : y ≠ 0 := ne_of_gt hy'
      field_simp [hx0, hy0]
      nlinarith [show √a * x - √b / x = √a * y - √b / y from hxy,
        show √a * x * y * x - √b * y = √a * y * x * y - √b * x by
          have := congrArg (fun z ↦ z * (x * y)) hxy
          field_simp [hx0, hy0] at this
          linarith]
    have hpos : 0 < √a + √b / (x * y) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  have hfull : ∫ y : ℝ, g y = ∫ t in Ioi (0 : ℝ), (√a + √b / t ^ 2) * g (φ t) := by
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj g
    rw [hφ_img, Measure.restrict_univ] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hpos : |√a + √b / t ^ 2| = √a + √b / t ^ 2 := abs_of_pos (by positivity)
    simp only [smul_eq_mul, hpos]
  have hsplit : ∫ t in Ioi (0 : ℝ), (√a + √b / t ^ 2) * g (φ t) =
      2 * √a * ∫ t in Ioi (0 : ℝ), g (φ t) := by
    calc
      ∫ t in Ioi (0 : ℝ), (√a + √b / t ^ 2) * g (φ t)
        = ∫ t in Ioi (0 : ℝ), (√a * g (φ t) + (√b / t ^ 2) * g (φ t)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          ring
      _ = (∫ t in Ioi (0 : ℝ), √a * g (φ t)) + ∫ t in Ioi (0 : ℝ), (√b / t ^ 2) * g (φ t) :=
          integral_add (hg_int.const_mul _) hψ_int
      _ = √a * (∫ t in Ioi (0 : ℝ), g (φ t)) + √a * (∫ t in Ioi (0 : ℝ), g (φ t)) := by
          rw [integral_const_mul, hψ_eq]
      _ = 2 * √a * ∫ t in Ioi (0 : ℝ), g (φ t) := by ring
  have h2sa : 2 * √a ≠ 0 := by positivity
  rw [hfull, hsplit, mul_div_cancel_left₀ _ h2sa]

private lemma integral_sq_mul_exp_neg_sq :
    ∫ u : ℝ, u ^ 2 * exp (-u ^ 2) = √π / 2 := by
  have h1 : ∫ u : ℝ, u ^ 2 * exp (-u ^ 2) = 2 * ∫ u in Ioi (0 : ℝ), u ^ 2 * exp (-u ^ 2) := by
    have heq : (fun u : ℝ ↦ u ^ 2 * exp (-u ^ 2)) =
        fun u : ℝ ↦ (fun y : ℝ ↦ y ^ 2 * exp (-y ^ 2)) |u| := by
      ext u
      simp [sq_abs]
    conv_lhs => rw [heq]
    rw [integral_comp_abs (f := fun y : ℝ ↦ y ^ 2 * exp (-y ^ 2))]
  have h2 : ∫ u in Ioi (0 : ℝ), u ^ 2 * exp (-u ^ 2) = √π / 4 := by
    have hgamma := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2) two_pos (by norm_num)
    have hcongr : ∫ u in Ioi (0 : ℝ), u ^ 2 * exp (-u ^ 2) =
        ∫ u in Ioi (0 : ℝ), u ^ (2 : ℝ) * exp (-u ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp
    rw [hcongr, hgamma, show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  rw [h1, h2]
  ring

/-! ### 1. The Cauchy--Schlömilch exponential integral J(a, b) -/

/-- The Cauchy--Schlömilch exponential integral
`J(a, b) = ∫ t in Ioi 0, Real.exp (-(a * t ^ 2 + b / t ^ 2))`. -/
def cauchySchlomilchExp (a b : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-(a * t ^ 2 + b / t ^ 2))

/-- Definitional unfolding of `Real.cauchySchlomilchExp`. -/
theorem cauchySchlomilchExp_def (a b : ℝ) :
    cauchySchlomilchExp a b = ∫ t in Ioi (0 : ℝ), exp (-(a * t ^ 2 + b / t ^ 2)) :=
  rfl

/-- Integrability of `t ↦ Real.exp (-(a * t ^ 2 + b / t ^ 2))` on `(0, ∞)` for `a > 0` and
`b ≥ 0`. -/
theorem integrableOn_exp_neg_quad_inv_sq_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ ↦ exp (-(a * t ^ 2 + b / t ^ 2))) (Ioi 0) := by
  refine (integrable_exp_neg_mul_sq ha).integrableOn.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.rexp (ContinuousOn.neg ?_)
    exact ((continuousOn_pow 2).const_mul a).add
      (continuousOn_const.div (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (ne_of_gt ht))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_of_nonneg (exp_pos _).le]
    apply exp_le_exp.mpr
    have hdiv : 0 ≤ b / t ^ 2 := div_nonneg hb (sq_nonneg t)
    linarith

/-- Closed form of the Cauchy--Schlömilch exponential integral: for `a > 0` and `b ≥ 0`,
`cauchySchlomilchExp a b = √π / (2 * √a) * exp (-2 * √(a * b))`. -/
theorem cauchySchlomilchExp_eq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    cauchySchlomilchExp a b = √π / (2 * √a) * exp (-2 * √(a * b)) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [cauchySchlomilchExp_def]
    simp only [zero_div, add_zero, mul_zero, sqrt_zero, exp_zero, mul_one, ← neg_mul]
    rw [integral_gaussian_Ioi a, sqrt_div pi_pos.le]
    ring
  · have hint : IntegrableOn (fun t : ℝ ↦ exp (-(√a * t - √b / t) ^ 2)) (Ioi 0) := by
      have h1 : IntegrableOn (fun t : ℝ ↦ exp (2 * √(a * b)) * exp (-(a * t ^ 2 + b / t ^ 2)))
          (Ioi 0) :=
        (integrableOn_exp_neg_quad_inv_sq_Ioi ha hb_pos.le).const_mul _
      refine IntegrableOn.congr_fun h1 (fun t ht ↦ ?_) measurableSet_Ioi
      rw [quad_inv_sq_eq_sub_sq_add ha.le hb_pos.le (ne_of_gt ht), ← exp_add]
      congr 1
      ring
    have heven : ∀ x : ℝ, exp (-(-x) ^ 2) = exp (-x ^ 2) := fun x ↦ by simp
    have hev := integral_Ioi_even_comp_cauchySchlomilch ha hb_pos
      (g := fun x : ℝ ↦ exp (-x ^ 2)) heven hint
    have hgauss : ∫ y : ℝ, exp (-y ^ 2) = √π := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hgauss] at hev
    rw [cauchySchlomilchExp_def]
    have hcongr : ∫ t in Ioi (0 : ℝ), exp (-(a * t ^ 2 + b / t ^ 2)) =
        exp (-2 * √(a * b)) * ∫ t in Ioi (0 : ℝ), exp (-(√a * t - √b / t) ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [quad_inv_sq_eq_sub_sq_add ha.le hb_pos.le (ne_of_gt ht), ← exp_add]
      congr 1
      ring
    rw [hcongr, hev]
    ring

/-- Evaluation of `Real.cauchySchlomilchExp` at `b = 0` for `a > 0`. -/
@[simp]
theorem cauchySchlomilchExp_zero_right {a : ℝ} (ha : 0 < a) :
    cauchySchlomilchExp a 0 = √π / (2 * √a) := by
  simpa using cauchySchlomilchExp_eq ha le_rfl

/-! ### 2. The weighted Cauchy--Schlömilch integral I(a, b) -/

/-- The weighted Cauchy--Schlömilch integral
`I(a, b) = ∫ t in Ioi 0, (a * t ^ 2 + b / t ^ 2) * Real.exp (-(a * t ^ 2 + b / t ^ 2))`. -/
def cauchySchlomilchWeightedExp (a b : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (a * t ^ 2 + b / t ^ 2) * exp (-(a * t ^ 2 + b / t ^ 2))

/-- Definitional unfolding of `Real.cauchySchlomilchWeightedExp`. -/
theorem cauchySchlomilchWeightedExp_def (a b : ℝ) :
    cauchySchlomilchWeightedExp a b =
      ∫ t in Ioi (0 : ℝ), (a * t ^ 2 + b / t ^ 2) * exp (-(a * t ^ 2 + b / t ^ 2)) :=
  rfl

/-- Integrability of `t ↦ (a * t ^ 2 + b / t ^ 2) * Real.exp (-(a * t ^ 2 + b / t ^ 2))` on
`(0, ∞)` for `a > 0` and `b ≥ 0`. -/
theorem integrableOn_quad_inv_sq_mul_exp_neg_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ ↦ (a * t ^ 2 + b / t ^ 2) * exp (-(a * t ^ 2 + b / t ^ 2)))
      (Ioi 0) := by
  refine ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul 2).integrableOn.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hq : ContinuousOn (fun t : ℝ ↦ a * t ^ 2 + b / t ^ 2) (Ioi 0) :=
      ((continuousOn_pow 2).const_mul a).add
        (continuousOn_const.div (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (ne_of_gt ht))
    exact hq.mul (ContinuousOn.rexp hq.neg)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hx : 0 ≤ a * t ^ 2 + b / t ^ 2 := by positivity
    have hnn : 0 ≤ (a * t ^ 2 + b / t ^ 2) * exp (-(a * t ^ 2 + b / t ^ 2)) :=
      mul_nonneg hx (exp_pos _).le
    rw [norm_of_nonneg hnn]
    refine (mul_exp_neg_le_two_mul_exp_neg_half _).trans ?_
    have hdiv : 0 ≤ b / t ^ 2 := div_nonneg hb (sq_nonneg t)
    gcongr
    linarith

/-- Closed form of the weighted Cauchy--Schlömilch integral: for `a > 0` and `b ≥ 0`,
`cauchySchlomilchWeightedExp a b = √π / (4 * √a) * exp (-2 * √(a * b)) * (1 + 4 * √(a * b))`. -/
theorem cauchySchlomilchWeightedExp_eq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    cauchySchlomilchWeightedExp a b =
      √π / (4 * √a) * exp (-2 * √(a * b)) * (1 + 4 * √(a * b)) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [cauchySchlomilchWeightedExp_def]
    simp only [zero_div, add_zero, mul_zero, sqrt_zero, exp_zero, mul_one, ← neg_mul]
    have hcongr : ∫ t in Ioi (0 : ℝ), a * t ^ 2 * exp (-a * t ^ 2) =
        a * ∫ t in Ioi (0 : ℝ), t ^ (2 : ℝ) * exp (-a * t ^ (2 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp [mul_assoc]
    have hgamma := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := a)
      two_pos (by norm_num) ha
    rw [hcongr, hgamma, show -(2 + 1 : ℝ) / 2 = -(3 / 2 : ℝ) by norm_num,
      show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    have hpow : a * a ^ (-(3 / 2 : ℝ)) = (√a)⁻¹ := by
      rw [sqrt_eq_rpow, ← rpow_neg ha.le]
      conv_lhs =>
        arg 1
        rw [← rpow_one a]
      rw [← rpow_add ha]
      congr 1
      norm_num
    calc
      a * (a ^ (-(3 / 2 : ℝ)) * (1 / 2) * (1 / 2 * √π))
        = (a * a ^ (-(3 / 2 : ℝ))) * (√π / 4) := by ring
      _ = (√a)⁻¹ * (√π / 4) := by rw [hpow]
      _ = √π / (4 * √a) := by ring
  · have hint_sq : IntegrableOn
        (fun t : ℝ ↦ (√a * t - √b / t) ^ 2 * exp (-(√a * t - √b / t) ^ 2)) (Ioi 0) := by
      have h1 := ((integrableOn_quad_inv_sq_mul_exp_neg_Ioi ha hb_pos.le).sub
        ((integrableOn_exp_neg_quad_inv_sq_Ioi ha hb_pos.le).const_mul (2 * √(a * b)))).const_mul
        (exp (2 * √(a * b)))
      refine IntegrableOn.congr_fun h1 (fun t ht ↦ ?_) measurableSet_Ioi
      have hq := quad_inv_sq_eq_sub_sq_add ha.le hb_pos.le (ne_of_gt ht)
      have hexp : exp (-(√a * t - √b / t) ^ 2) =
          exp (2 * √(a * b)) * exp (-(a * t ^ 2 + b / t ^ 2)) := by
        rw [hq, ← exp_add]
        congr 1
        ring
      have hsub : (√a * t - √b / t) ^ 2 = a * t ^ 2 + b / t ^ 2 - 2 * √(a * b) := by linarith
      simp only [Pi.sub_apply]
      rw [hexp, hsub]
      ring
    have heven : ∀ x : ℝ, (-x) ^ 2 * exp (-(-x) ^ 2) = x ^ 2 * exp (-x ^ 2) := fun x ↦ by simp
    have hev := integral_Ioi_even_comp_cauchySchlomilch ha hb_pos
      (g := fun x : ℝ ↦ x ^ 2 * exp (-x ^ 2)) heven hint_sq
    rw [integral_sq_mul_exp_neg_sq] at hev
    have hsplit : cauchySchlomilchWeightedExp a b =
        exp (-2 * √(a * b)) * (∫ t in Ioi (0 : ℝ),
            (√a * t - √b / t) ^ 2 * exp (-(√a * t - √b / t) ^ 2)) +
          2 * √(a * b) * cauchySchlomilchExp a b := by
      rw [cauchySchlomilchWeightedExp_def, cauchySchlomilchExp_def, ← integral_const_mul,
        ← integral_const_mul, ← integral_add (hint_sq.const_mul _)
          ((integrableOn_exp_neg_quad_inv_sq_Ioi ha hb_pos.le).const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hq := quad_inv_sq_eq_sub_sq_add ha.le hb_pos.le (ne_of_gt ht)
      have hexp : exp (-2 * √(a * b)) * exp (-(√a * t - √b / t) ^ 2) =
          exp (-(a * t ^ 2 + b / t ^ 2)) := by
        rw [hq, ← exp_add]
        congr 1
        ring
      calc
        (a * t ^ 2 + b / t ^ 2) * exp (-(a * t ^ 2 + b / t ^ 2))
          = ((√a * t - √b / t) ^ 2 + 2 * √(a * b)) * exp (-(a * t ^ 2 + b / t ^ 2)) := by
            rw [hq]
        _ = (√a * t - √b / t) ^ 2 * (exp (-2 * √(a * b)) * exp (-(√a * t - √b / t) ^ 2)) +
              2 * √(a * b) * exp (-(a * t ^ 2 + b / t ^ 2)) := by
            rw [hexp]; ring
        _ = exp (-2 * √(a * b)) * ((√a * t - √b / t) ^ 2 * exp (-(√a * t - √b / t) ^ 2)) +
              2 * √(a * b) * exp (-(a * t ^ 2 + b / t ^ 2)) := by
            ring
    rw [hsplit, hev, cauchySchlomilchExp_eq ha hb_pos.le]
    ring

/-- Evaluation of `Real.cauchySchlomilchWeightedExp` at `b = 0` for `a > 0`. -/
@[simp]
theorem cauchySchlomilchWeightedExp_zero_right {a : ℝ} (ha : 0 < a) :
    cauchySchlomilchWeightedExp a 0 = √π / (4 * √a) := by
  simpa using cauchySchlomilchWeightedExp_eq ha le_rfl

/-! ### 3. Pairwise hyperbolic height kernel and triple integrals over `(0, ∞)^3` -/

/-- The pairwise hyperbolic squared height kernel
`Q(t; h₁, h₂) = (t ^ 2 + 2 * (h₁ ^ 2 + h₂ ^ 2) + (h₂ ^ 2 - h₁ ^ 2) ^ 2 / t ^ 2) / 4`. -/
def pairwiseHyperbolicSq (t h₁ h₂ : ℝ) : ℝ :=
  (t ^ 2 + 2 * (h₁ ^ 2 + h₂ ^ 2) + (h₂ ^ 2 - h₁ ^ 2) ^ 2 / t ^ 2) / 4

/-- Definitional unfolding of `Real.pairwiseHyperbolicSq`. -/
theorem pairwiseHyperbolicSq_def (t h₁ h₂ : ℝ) :
    pairwiseHyperbolicSq t h₁ h₂ =
      (t ^ 2 + 2 * (h₁ ^ 2 + h₂ ^ 2) + (h₂ ^ 2 - h₁ ^ 2) ^ 2 / t ^ 2) / 4 :=
  rfl

/-- Nonnegativity of `Real.pairwiseHyperbolicSq`. -/
theorem pairwiseHyperbolicSq_nonneg (t h₁ h₂ : ℝ) : 0 ≤ pairwiseHyperbolicSq t h₁ h₂ := by
  rw [pairwiseHyperbolicSq_def]
  positivity

/-- Symmetry of `Real.pairwiseHyperbolicSq` in `h₁` and `h₂`. -/
theorem pairwiseHyperbolicSq_comm (t h₁ h₂ : ℝ) :
    pairwiseHyperbolicSq t h₁ h₂ = pairwiseHyperbolicSq t h₂ h₁ := by
  simp only [pairwiseHyperbolicSq_def]
  ring

/-- Evenness of `Real.pairwiseHyperbolicSq` in `t`. -/
@[simp, grind =]
theorem pairwiseHyperbolicSq_neg_left (t h₁ h₂ : ℝ) :
    pairwiseHyperbolicSq (-t) h₁ h₂ = pairwiseHyperbolicSq t h₁ h₂ := by
  simp only [pairwiseHyperbolicSq_def, neg_sq]

/-- Evenness of `Real.pairwiseHyperbolicSq` in `h₁`. -/
@[simp, grind =]
theorem pairwiseHyperbolicSq_neg_mid (t h₁ h₂ : ℝ) :
    pairwiseHyperbolicSq t (-h₁) h₂ = pairwiseHyperbolicSq t h₁ h₂ := by
  simp only [pairwiseHyperbolicSq_def, neg_sq]

/-- Evenness of `Real.pairwiseHyperbolicSq` in `h₂`. -/
@[simp, grind =]
theorem pairwiseHyperbolicSq_neg_right (t h₁ h₂ : ℝ) :
    pairwiseHyperbolicSq t h₁ (-h₂) = pairwiseHyperbolicSq t h₁ h₂ := by
  simp only [pairwiseHyperbolicSq_def, neg_sq]

/-- Diagonal evaluation `pairwiseHyperbolicSq t h h = (t ^ 2 + 4 * h ^ 2) / 4`. -/
@[simp, grind =]
theorem pairwiseHyperbolicSq_self (t h : ℝ) :
    pairwiseHyperbolicSq t h h = (t ^ 2 + 4 * h ^ 2) / 4 := by
  simp only [pairwiseHyperbolicSq_def]
  ring

private lemma mul_pairwiseHyperbolicSq_split (c t h₁ h₂ : ℝ) :
    c * pairwiseHyperbolicSq t h₁ h₂ =
      (c / 4 * t ^ 2 + c / 4 * (h₂ ^ 2 - h₁ ^ 2) ^ 2 / t ^ 2) + c / 2 * (h₁ ^ 2 + h₂ ^ 2) := by
  rw [pairwiseHyperbolicSq_def]
  ring

private lemma add_abs_sub_div_two_eq_max (x y : ℝ) : (x + y + |y - x|) / 2 = max x y := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right h]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left h]
    ring

private lemma two_mul_sqrt_pairwise_params {c : ℝ} (hc : 0 < c) (h₁ h₂ : ℝ) :
    2 * √(c / 4 * (c / 4 * (h₂ ^ 2 - h₁ ^ 2) ^ 2)) = c / 2 * |h₂ ^ 2 - h₁ ^ 2| := by
  have hsq : c / 4 * (c / 4 * (h₂ ^ 2 - h₁ ^ 2) ^ 2) = (c / 4 * (h₂ ^ 2 - h₁ ^ 2)) ^ 2 := by ring
  rw [hsq, sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < c / 4)]
  ring

private lemma sqrt_div_four_eq {c : ℝ} (hc : 0 ≤ c) : √(c / 4) = √c / 2 := by
  rw [sqrt_div hc, show √4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]

/-- Integrability of `t ↦ Real.exp (-(c * pairwiseHyperbolicSq t h₁ h₂))` on `(0, ∞)` for
`c > 0`. -/
theorem integrableOn_exp_neg_mul_pairwiseHyperbolicSq {c : ℝ} (hc : 0 < c) (h₁ h₂ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ exp (-(c * pairwiseHyperbolicSq t h₁ h₂))) (Ioi 0) := by
  have h1 := (integrableOn_exp_neg_quad_inv_sq_Ioi (a := c / 4)
    (b := c / 4 * (h₂ ^ 2 - h₁ ^ 2) ^ 2) (by positivity) (by positivity)).const_mul
    (exp (-(c / 2 * (h₁ ^ 2 + h₂ ^ 2))))
  refine IntegrableOn.congr_fun h1 (fun t _ ↦ ?_) measurableSet_Ioi
  rw [mul_pairwiseHyperbolicSq_split, ← exp_add]
  congr 1
  ring

/-- Inner `t`-integral of `Real.exp (-(c * pairwiseHyperbolicSq t h₁ h₂))` over `(0, ∞)` for
`c > 0`. -/
theorem integral_Ioi_exp_neg_mul_pairwiseHyperbolicSq {c : ℝ} (hc : 0 < c) (h₁ h₂ : ℝ) :
    (∫ t in Ioi (0 : ℝ), exp (-(c * pairwiseHyperbolicSq t h₁ h₂))) =
      √π / √c * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))) := by
  set a : ℝ := c / 4
  set b : ℝ := c / 4 * (h₂ ^ 2 - h₁ ^ 2) ^ 2
  set d : ℝ := c / 2 * (h₁ ^ 2 + h₂ ^ 2)
  have hcongr : ∫ t in Ioi (0 : ℝ), exp (-(c * pairwiseHyperbolicSq t h₁ h₂)) =
      exp (-d) * cauchySchlomilchExp a b := by
    rw [cauchySchlomilchExp_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_pairwiseHyperbolicSq_split, ← exp_add]
    congr 1
    dsimp [a, b, d]
    ring
  rw [hcongr, cauchySchlomilchExp_eq (by positivity) (by positivity)]
  have hsqrt_a : √a = √c / 2 := sqrt_div_four_eq hc.le
  have hr : 2 * √(a * b) = c / 2 * |h₂ ^ 2 - h₁ ^ 2| := two_mul_sqrt_pairwise_params hc h₁ h₂
  have hexp_eq : d + 2 * √(a * b) = c * max (h₁ ^ 2) (h₂ ^ 2) := by
    rw [hr]
    dsimp [d]
    rw [← add_abs_sub_div_two_eq_max (h₁ ^ 2) (h₂ ^ 2)]
    ring
  calc
    exp (-d) * (√π / (2 * √a) * exp (-2 * √(a * b)))
      = √π / (2 * (√c / 2)) * (exp (-d) * exp (-2 * √(a * b))) := by rw [hsqrt_a]; ring
    _ = √π / √c * exp (-(d + 2 * √(a * b))) := by
        rw [← exp_add]
        congr 1
        · ring
        · congr 1; ring
    _ = √π / √c * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))) := by rw [hexp_eq]

/-- Integrability of
`t ↦ (c * pairwiseHyperbolicSq t h₁ h₂) * Real.exp (-(c * pairwiseHyperbolicSq t h₁ h₂))` on
`(0, ∞)` for `c > 0`. -/
theorem integrableOn_mul_pairwiseHyperbolicSq_exp_neg {c : ℝ} (hc : 0 < c) (h₁ h₂ : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ (c * pairwiseHyperbolicSq t h₁ h₂) * exp (-(c * pairwiseHyperbolicSq t h₁ h₂)))
      (Ioi 0) := by
  set a : ℝ := c / 4
  set b : ℝ := c / 4 * (h₂ ^ 2 - h₁ ^ 2) ^ 2
  set d : ℝ := c / 2 * (h₁ ^ 2 + h₂ ^ 2)
  have h1 := ((integrableOn_quad_inv_sq_mul_exp_neg_Ioi (a := a) (b := b)
    (by positivity) (by positivity)).const_mul (exp (-d))).add
    ((integrableOn_exp_neg_quad_inv_sq_Ioi (a := a) (b := b)
      (by positivity) (by positivity)).const_mul (d * exp (-d)))
  refine IntegrableOn.congr_fun h1 (fun t _ ↦ ?_) measurableSet_Ioi
  have hsplit := mul_pairwiseHyperbolicSq_split c t h₁ h₂
  have hexp : exp (-d) * exp (-(a * t ^ 2 + b / t ^ 2)) =
      exp (-(c * pairwiseHyperbolicSq t h₁ h₂)) := by
    rw [hsplit, ← exp_add]
    congr 1
    ring
  rw [hsplit]
  calc
    exp (-d) * ((a * t ^ 2 + b / t ^ 2) * exp (-(a * t ^ 2 + b / t ^ 2))) +
        d * exp (-d) * exp (-(a * t ^ 2 + b / t ^ 2))
      = ((a * t ^ 2 + b / t ^ 2) + d) * (exp (-d) * exp (-(a * t ^ 2 + b / t ^ 2))) := by ring
    _ = ((a * t ^ 2 + b / t ^ 2) + d) *
          exp (-((a * t ^ 2 + b / t ^ 2) + d)) := by
        rw [← hsplit, hexp]

/-- Inner `t`-integral of
`(c * pairwiseHyperbolicSq t h₁ h₂) * Real.exp (-(c * pairwiseHyperbolicSq t h₁ h₂))` over
`(0, ∞)` for `c > 0`. -/
theorem integral_Ioi_mul_pairwiseHyperbolicSq_exp_neg {c : ℝ} (hc : 0 < c) (h₁ h₂ : ℝ) :
    (∫ t in Ioi (0 : ℝ),
        (c * pairwiseHyperbolicSq t h₁ h₂) * exp (-(c * pairwiseHyperbolicSq t h₁ h₂))) =
      √π / (2 * √c) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))) * (1 + 2 * c * max (h₁ ^ 2) (h₂ ^ 2)) := by
  set a : ℝ := c / 4
  set b : ℝ := c / 4 * (h₂ ^ 2 - h₁ ^ 2) ^ 2
  set d : ℝ := c / 2 * (h₁ ^ 2 + h₂ ^ 2)
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ exp (-d) * ((a * t ^ 2 + b / t ^ 2) * exp (-(a * t ^ 2 + b / t ^ 2))))
      (Ioi 0) :=
    (integrableOn_quad_inv_sq_mul_exp_neg_Ioi (by positivity) (by positivity)).const_mul _
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ d * exp (-d) * exp (-(a * t ^ 2 + b / t ^ 2))) (Ioi 0) :=
    (integrableOn_exp_neg_quad_inv_sq_Ioi (by positivity) (by positivity)).const_mul _
  have hcongr : (∫ t in Ioi (0 : ℝ),
        (c * pairwiseHyperbolicSq t h₁ h₂) * exp (-(c * pairwiseHyperbolicSq t h₁ h₂))) =
      exp (-d) * cauchySchlomilchWeightedExp a b + d * exp (-d) * cauchySchlomilchExp a b := by
    rw [cauchySchlomilchWeightedExp_def, cauchySchlomilchExp_def, ← integral_const_mul,
      ← integral_const_mul, ← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hsplit := mul_pairwiseHyperbolicSq_split c t h₁ h₂
    have hexp : exp (-d) * exp (-(a * t ^ 2 + b / t ^ 2)) =
        exp (-(c * pairwiseHyperbolicSq t h₁ h₂)) := by
      rw [hsplit, ← exp_add]
      congr 1
      dsimp [a, b, d]
      ring
    calc
      (c * pairwiseHyperbolicSq t h₁ h₂) * exp (-(c * pairwiseHyperbolicSq t h₁ h₂))
        = ((a * t ^ 2 + b / t ^ 2) + d) *
            (exp (-d) * exp (-(a * t ^ 2 + b / t ^ 2))) := by
          rw [← hsplit, hexp]
      _ = exp (-d) * ((a * t ^ 2 + b / t ^ 2) * exp (-(a * t ^ 2 + b / t ^ 2))) +
            d * exp (-d) * exp (-(a * t ^ 2 + b / t ^ 2)) := by
          ring
  rw [hcongr, cauchySchlomilchWeightedExp_eq (by positivity) (by positivity),
    cauchySchlomilchExp_eq (by positivity) (by positivity)]
  have hsqrt_a : √a = √c / 2 := sqrt_div_four_eq hc.le
  have hr : 2 * √(a * b) = c / 2 * |h₂ ^ 2 - h₁ ^ 2| := two_mul_sqrt_pairwise_params hc h₁ h₂
  have hexp_eq : d + 2 * √(a * b) = c * max (h₁ ^ 2) (h₂ ^ 2) := by
    rw [hr]
    dsimp [d]
    rw [← add_abs_sub_div_two_eq_max (h₁ ^ 2) (h₂ ^ 2)]
    ring
  have hexp_prod : exp (-d) * exp (-2 * √(a * b)) = exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))) := by
    rw [← exp_add, ← hexp_eq]
    congr 1
    ring
  have hlin : 1 + 4 * √(a * b) + 2 * d = 1 + 2 * c * max (h₁ ^ 2) (h₂ ^ 2) := by
    linarith [hexp_eq]
  calc
    exp (-d) * (√π / (4 * √a) * exp (-2 * √(a * b)) * (1 + 4 * √(a * b))) +
        d * exp (-d) * (√π / (2 * √a) * exp (-2 * √(a * b)))
      = √π / (2 * √c) * (exp (-d) * exp (-2 * √(a * b))) * (1 + 4 * √(a * b) + 2 * d) := by
        rw [hsqrt_a]; ring
    _ = √π / (2 * √c) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))) *
          (1 + 2 * c * max (h₁ ^ 2) (h₂ ^ 2)) := by
        rw [hexp_prod, hlin]

/-! ### 4. Quadrant Gaussian integrals with `max (h₁ ^ 2) (h₂ ^ 2)` -/

private lemma lintegral_Ioi_Ioi_comp_max_sq {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ), g (max (h₁ ^ 2) (h₂ ^ 2))) =
      2 * ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal h * g (h ^ 2) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.2 ≤ p.1 then g (p.1 ^ 2) else 0
  let F₂ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.1 < p.2 then g (p.2 ^ 2) else 0
  have hF₁ : Measurable F₁ :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (hg.comp (measurable_fst.pow_const 2)) measurable_const
  have hF₂ : Measurable F₂ :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hg.comp (measurable_snd.pow_const 2)) measurable_const
  have hdecomp :
      (∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ), g (max (h₁ ^ 2) (h₂ ^ 2))) =
        (∫⁻ h₁, ∫⁻ h₂, F₁ (h₁, h₂) ∂μ₀ ∂μ₀) + ∫⁻ h₁, ∫⁻ h₂, F₂ (h₁, h₂) ∂μ₀ ∂μ₀ := by
    have hcongr1 :
        (∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ), g (max (h₁ ^ 2) (h₂ ^ 2))) =
          ∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ), (F₁ (h₁, h₂) + F₂ (h₁, h₂)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun h₁ hh₁ ↦ ?_
      refine setLIntegral_congr_fun measurableSet_Ioi fun h₂ hh₂ ↦ ?_
      have h1pos : 0 < h₁ := hh₁
      have h2pos : 0 < h₂ := hh₂
      dsimp [F₁, F₂]
      rcases le_or_gt h₂ h₁ with hle | hlt
      · have hsq : h₂ ^ 2 ≤ h₁ ^ 2 := (sq_le_sq₀ h2pos.le h1pos.le).mpr hle
        simp [max_eq_left hsq, hle, not_lt.mpr hle]
      · have hsq : h₁ ^ 2 < h₂ ^ 2 := sq_lt_sq' (by linarith) hlt
        simp [max_eq_right hsq.le, hlt, not_le.mpr hlt]
    rw [hcongr1]
    have hadd_in (h₁ : ℝ) :
        (∫⁻ h₂ in Ioi (0 : ℝ), (F₁ (h₁, h₂) + F₂ (h₁, h₂))) =
          (∫⁻ h₂, F₁ (h₁, h₂) ∂μ₀) + ∫⁻ h₂, F₂ (h₁, h₂) ∂μ₀ :=
      lintegral_add_left (hF₁.comp measurable_prodMk_left) _
    simp_rw [hadd_in]
    exact lintegral_add_left hF₁.lintegral_prod_right' _
  have hterm1 : (∫⁻ h₁, ∫⁻ h₂, F₁ (h₁, h₂) ∂μ₀ ∂μ₀) =
      ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal h * g (h ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun h₁ hh₁ ↦ ?_
    have hind : (fun h₂ ↦ F₁ (h₁, h₂)) = (Iic h₁).indicator (fun _ ↦ g (h₁ ^ 2)) := by
      ext h₂
      simp [F₁, indicator, mem_Iic]
    rw [hind, lintegral_indicator measurableSet_Iic, setLIntegral_const,
      Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi, Real.volume_Ioc, sub_zero,
      mul_comm]
  have hterm2 : (∫⁻ h₁, ∫⁻ h₂, F₂ (h₁, h₂) ∂μ₀ ∂μ₀) =
      ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal h * g (h ^ 2) := by
    rw [← lintegral_prod _ hF₂.aemeasurable, lintegral_prod_symm _ hF₂.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun h₂ hh₂ ↦ ?_
    have hind : (fun h₁ ↦ F₂ (h₁, h₂)) = (Iio h₂).indicator (fun _ ↦ g (h₂ ^ 2)) := by
      ext h₁
      simp [F₂, indicator, mem_Iio]
    rw [hind, lintegral_indicator measurableSet_Iio, setLIntegral_const,
      Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero,
      mul_comm]
  rw [hdecomp, hterm1, hterm2, ← two_mul]

private lemma lintegral_Ioi_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    (∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal h * ENNReal.ofReal (exp (-(c * h ^ 2)))) =
      ENNReal.ofReal (2 * c)⁻¹ := by
  let F : ℝ → ℝ := fun h ↦ -(2 * c)⁻¹ * exp (-(c * h ^ 2))
  have hderiv : ∀ h ∈ Ici (0 : ℝ), HasDerivAt F (h * exp (-(c * h ^ 2))) h := by
    intro h _
    have hd := (((hasDerivAt_pow 2 h).const_mul (-c)).exp).const_mul (-(2 * c)⁻¹)
    convert hd using 1
    · ext x
      dsimp [F]
      congr 3
      ring
    · field_simp [hc.ne']
      ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun h : ℝ ↦ exp (-(c * h ^ 2))) atTop (𝓝 0) := by
      refine tendsto_exp_atBot.comp ?_
      simpa only [neg_mul] using
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
    simpa [F] using hexp.const_mul (-(2 * c)⁻¹)
  have hint : IntegrableOn (fun h : ℝ ↦ h * exp (-(c * h ^ 2))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun h hh ↦ mul_nonneg (le_of_lt hh) (exp_pos _).le)
      htend
  have hval : ∫ h in Ioi (0 : ℝ), h * exp (-(c * h ^ 2)) = (2 * c)⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    simp [F]
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun h hh ↦ ?_
    exact (ENNReal.ofReal_mul (le_of_lt hh)).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    exact mul_nonneg (le_of_lt hh) (exp_pos _).le

private lemma lintegral_Ioi_mul_sq_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    (∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal h *
        ENNReal.ofReal ((c * h ^ 2) * exp (-(c * h ^ 2)))) =
      ENNReal.ofReal (2 * c)⁻¹ := by
  let G : ℝ → ℝ := fun h ↦ -(2 * c)⁻¹ * (c * h ^ 2 + 1) * exp (-(c * h ^ 2))
  have hderiv : ∀ h ∈ Ici (0 : ℝ), HasDerivAt G (h * (c * h ^ 2) * exp (-(c * h ^ 2))) h := by
    intro h _
    have hpoly : HasDerivAt (fun x : ℝ ↦ -(2 * c)⁻¹ * (c * x ^ 2 + 1))
        (-(2 * c)⁻¹ * (2 * c * h)) h := by
      convert ((((hasDerivAt_pow 2 h).const_mul c).add_const 1).const_mul (-(2 * c)⁻¹)) using 1
      ring
    have hexp : HasDerivAt (fun x : ℝ ↦ exp (-(c * x ^ 2)))
        (-(c * (2 * h)) * exp (-(c * h ^ 2))) h := by
      convert ((hasDerivAt_pow 2 h).const_mul (-c)).exp using 1
      · ext x
        congr 2
        ring
      · simp only [neg_mul]
        norm_num
        ring
    have hprod := hpoly.mul hexp
    convert hprod using 1
    field_simp [hc.ne']
    ring
  have htend : Tendsto G atTop (𝓝 0) := by
    have hpoly : Tendsto (fun h : ℝ ↦ (c * h ^ 2 + 1) * exp (-(c * h ^ 2))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun u : ℝ ↦ (u + 1) * exp (-u)) atTop (𝓝 0) := by
        have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h0 := tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        simpa [add_mul, pow_one] using h1.add h0
      have hquad : Tendsto (fun h : ℝ ↦ c * h ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop hc
      exact hsq.comp hquad
    simpa [G, mul_assoc] using hpoly.const_mul (-(2 * c)⁻¹)
  have hint : IntegrableOn (fun h : ℝ ↦ h * (c * h ^ 2) * exp (-(c * h ^ 2))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun h hh ↦ mul_nonneg (mul_nonneg (le_of_lt hh) (by positivity)) (exp_pos _).le) htend
  have hval : ∫ h in Ioi (0 : ℝ), h * (c * h ^ 2) * exp (-(c * h ^ 2)) = (2 * c)⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    simp [G]
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun h hh ↦ ?_
    rw [← ENNReal.ofReal_mul (le_of_lt hh)]
    congr 1
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    exact mul_nonneg (mul_nonneg (le_of_lt hh) (by positivity)) (exp_pos _).le

/-- Quadrant `ℝ≥0∞` Gaussian integral of `ENNReal.ofReal (Real.exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))`
over `(0, ∞)^2` for `c > 0`. -/
theorem lintegral_Ioi_Ioi_exp_neg_mul_max_sq {c : ℝ} (hc : 0 < c) :
    (∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))) =
      ENNReal.ofReal c⁻¹ := by
  have hg : Measurable fun u : ℝ ↦ ENNReal.ofReal (exp (-(c * u))) := by fun_prop
  rw [lintegral_Ioi_Ioi_comp_max_sq hg, lintegral_Ioi_mul_exp_neg_mul_sq hc,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  field_simp [hc.ne']

/-- Quadrant `ℝ≥0∞` weighted Gaussian integral of
`ENNReal.ofReal ((c * max (h₁ ^ 2) (h₂ ^ 2)) * Real.exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))` over
`(0, ∞)^2` for `c > 0`. -/
theorem lintegral_Ioi_Ioi_max_sq_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    (∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ),
        ENNReal.ofReal ((c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))) =
      ENNReal.ofReal c⁻¹ := by
  have hg : Measurable fun u : ℝ ↦ ENNReal.ofReal ((c * u) * exp (-(c * u))) := by fun_prop
  rw [lintegral_Ioi_Ioi_comp_max_sq hg, lintegral_Ioi_mul_sq_mul_exp_neg_mul_sq hc,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  field_simp [hc.ne']

/-- Product integrability of `(h₁, h₂) ↦ Real.exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))` on
`(0, ∞) × (0, ∞)` for `c > 0`. -/
theorem integrableOn_Ioi_prod_exp_neg_mul_max_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun p : ℝ × ℝ ↦ exp (-(c * max (p.1 ^ 2) (p.2 ^ 2)))) (Ioi 0 ×ˢ Ioi 0) := by
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  refine ⟨(by fun_prop : Continuous fun p : ℝ × ℝ ↦
    exp (-(c * max (p.1 ^ 2) (p.2 ^ 2)))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ (by fun_prop)]
  have heq (x y : ℝ) : ‖exp (-(c * max (x ^ 2) (y ^ 2)))‖ₑ =
      ENNReal.ofReal (exp (-(c * max (x ^ 2) (y ^ 2)))) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (exp_pos _).le]
  simp_rw [heq]
  rw [lintegral_Ioi_Ioi_exp_neg_mul_max_sq hc]
  exact ENNReal.ofReal_lt_top

/-- Product integrability of
`(h₁, h₂) ↦ (c * max (h₁ ^ 2) (h₂ ^ 2)) * Real.exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))` on
`(0, ∞) × (0, ∞)` for `c > 0`. -/
theorem integrableOn_Ioi_prod_max_sq_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ (c * max (p.1 ^ 2) (p.2 ^ 2)) * exp (-(c * max (p.1 ^ 2) (p.2 ^ 2))))
      (Ioi 0 ×ˢ Ioi 0) := by
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  refine ⟨(by fun_prop : Continuous fun p : ℝ × ℝ ↦
    (c * max (p.1 ^ 2) (p.2 ^ 2)) * exp (-(c * max (p.1 ^ 2) (p.2 ^ 2)))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ (by fun_prop)]
  have heq (x y : ℝ) :
      ‖(c * max (x ^ 2) (y ^ 2)) * exp (-(c * max (x ^ 2) (y ^ 2)))‖ₑ =
      ENNReal.ofReal ((c * max (x ^ 2) (y ^ 2)) * exp (-(c * max (x ^ 2) (y ^ 2)))) := by
    have hnn : 0 ≤ (c * max (x ^ 2) (y ^ 2)) * exp (-(c * max (x ^ 2) (y ^ 2))) := by
      have hm : 0 ≤ max (x ^ 2) (y ^ 2) := le_max_of_le_left (sq_nonneg _)
      positivity
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
  simp_rw [heq]
  rw [lintegral_Ioi_Ioi_max_sq_mul_exp_neg hc]
  exact ENNReal.ofReal_lt_top

/-- Quadrant Gaussian integral
`∫ h₁ in Ioi 0, ∫ h₂ in Ioi 0, Real.exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))) = c⁻¹` for `c > 0`. -/
theorem integral_Ioi_Ioi_exp_neg_mul_max_sq {c : ℝ} (hc : 0 < c) :
    (∫ h₁ in Ioi (0 : ℝ), ∫ h₂ in Ioi (0 : ℝ), exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))) = c⁻¹ := by
  have hint := integrableOn_Ioi_prod_exp_neg_mul_max_sq hc
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hint
  have hfub : (∫ h₁ in Ioi (0 : ℝ), ∫ h₂ in Ioi (0 : ℝ), exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))) =
      ∫ p : ℝ × ℝ, exp (-(c * max (p.1 ^ 2) (p.2 ^ 2)))
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (integral_prod _ hint).symm
  have hof : ENNReal.ofReal
      (∫ p : ℝ × ℝ, exp (-(c * max (p.1 ^ 2) (p.2 ^ 2)))
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) =
      ENNReal.ofReal c⁻¹ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (exp_pos _).le),
      lintegral_prod _ (by fun_prop), lintegral_Ioi_Ioi_exp_neg_mul_max_sq hc]
  rw [hfub]
  have hnn : 0 ≤ ∫ p : ℝ × ℝ, exp (-(c * max (p.1 ^ 2) (p.2 ^ 2)))
      ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    integral_nonneg fun _ ↦ (exp_pos _).le
  exact (ENNReal.ofReal_eq_ofReal_iff hnn (inv_nonneg.mpr hc.le)).mp hof

/-- Quadrant weighted Gaussian integral
`∫ h₁ in Ioi 0, ∫ h₂ in Ioi 0, (c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))`
equals `c⁻¹` for `c > 0`. -/
theorem integral_Ioi_Ioi_max_sq_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    (∫ h₁ in Ioi (0 : ℝ), ∫ h₂ in Ioi (0 : ℝ),
        (c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))) = c⁻¹ := by
  have hint := integrableOn_Ioi_prod_max_sq_mul_exp_neg hc
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hint
  have hnn_pt : ∀ p : ℝ × ℝ,
      0 ≤ (c * max (p.1 ^ 2) (p.2 ^ 2)) * exp (-(c * max (p.1 ^ 2) (p.2 ^ 2))) := fun p ↦ by
    have hm : 0 ≤ max (p.1 ^ 2) (p.2 ^ 2) := le_max_of_le_left (sq_nonneg _)
    positivity
  have hfub : (∫ h₁ in Ioi (0 : ℝ), ∫ h₂ in Ioi (0 : ℝ),
        (c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))) =
      ∫ p : ℝ × ℝ, (c * max (p.1 ^ 2) (p.2 ^ 2)) * exp (-(c * max (p.1 ^ 2) (p.2 ^ 2)))
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (integral_prod _ hint).symm
  have hof : ENNReal.ofReal
      (∫ p : ℝ × ℝ, (c * max (p.1 ^ 2) (p.2 ^ 2)) * exp (-(c * max (p.1 ^ 2) (p.2 ^ 2)))
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) =
      ENNReal.ofReal c⁻¹ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn_pt),
      lintegral_prod _ (by fun_prop), lintegral_Ioi_Ioi_max_sq_mul_exp_neg hc]
  rw [hfub]
  have hnn : 0 ≤ ∫ p : ℝ × ℝ, (c * max (p.1 ^ 2) (p.2 ^ 2)) *
      exp (-(c * max (p.1 ^ 2) (p.2 ^ 2)))
      ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    integral_nonneg hnn_pt
  exact (ENNReal.ofReal_eq_ofReal_iff hnn (inv_nonneg.mpr hc.le)).mp hof

/-! ### 5. Triple hyperbolic midpoint integrals over `(0, ∞)^3` -/

private lemma c_rpow_neg_three_halves {c : ℝ} (hc : 0 < c) :
    c ^ (-(3 / 2 : ℝ)) = (c * √c)⁻¹ := by
  rw [show -(3 / 2 : ℝ) = (-1 : ℝ) + -(1 / 2 : ℝ) by norm_num, rpow_add hc,
    rpow_neg_one, rpow_neg hc.le, ← sqrt_eq_rpow, mul_inv_rev, mul_comm]

private lemma integrableOn_Ioi_exp_neg_mul_max_sq_snd {c : ℝ} (hc : 0 < c) (h₁ : ℝ) :
    IntegrableOn (fun h₂ : ℝ ↦ exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))) (Ioi 0) := by
  refine (integrable_exp_neg_mul_sq hc).integrableOn.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun h₂ : ℝ ↦
      exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))).aestronglyMeasurable
  · filter_upwards with h₂
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (by nlinarith [le_max_right (h₁ ^ 2) (h₂ ^ 2)])

private lemma integrableOn_Ioi_max_sq_mul_exp_neg_snd {c : ℝ} (hc : 0 < c) (h₁ : ℝ) :
    IntegrableOn (fun h₂ : ℝ ↦ (c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))
      (Ioi 0) := by
  refine ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul 2).integrableOn.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun h₂ : ℝ ↦
      (c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))).aestronglyMeasurable
  · filter_upwards with h₂
    have hm : 0 ≤ max (h₁ ^ 2) (h₂ ^ 2) := le_max_of_le_right (sq_nonneg _)
    have hx : 0 ≤ c * max (h₁ ^ 2) (h₂ ^ 2) := mul_nonneg hc.le hm
    rw [norm_of_nonneg (mul_nonneg hx (exp_pos _).le)]
    refine (mul_exp_neg_le_two_mul_exp_neg_half _).trans ?_
    have hle : c * h₂ ^ 2 ≤ c * max (h₁ ^ 2) (h₂ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
    gcongr
    linarith

/-- Triple `ℝ`-valued integral of `Real.exp (-(c * pairwiseHyperbolicSq t h₁ h₂))` over
`(0, ∞)^3` for `c > 0`, in reciprocal square-root form. -/
theorem integral_triple_Ioi_exp_neg_mul_pairwiseHyperbolicSq {c : ℝ} (hc : 0 < c) :
    (∫ h₁ in Ioi (0 : ℝ), ∫ h₂ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        exp (-(c * pairwiseHyperbolicSq t h₁ h₂))) =
      √π / (c * √c) := by
  simp_rw [integral_Ioi_exp_neg_mul_pairwiseHyperbolicSq hc, integral_const_mul]
  rw [integral_Ioi_Ioi_exp_neg_mul_max_sq hc]
  ring

/-- Triple `ℝ`-valued integral of `Real.exp (-(c * pairwiseHyperbolicSq t h₁ h₂))` over
`(0, ∞)^3` for `c > 0`, in `c ^ (-(3 / 2 : ℝ))` form. -/
theorem integral_triple_Ioi_exp_neg_mul_pairwiseHyperbolicSq_rpow {c : ℝ} (hc : 0 < c) :
    (∫ h₁ in Ioi (0 : ℝ), ∫ h₂ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        exp (-(c * pairwiseHyperbolicSq t h₁ h₂))) =
      √π * c ^ (-(3 / 2 : ℝ)) := by
  rw [integral_triple_Ioi_exp_neg_mul_pairwiseHyperbolicSq hc, c_rpow_neg_three_halves hc,
    div_eq_mul_inv]

/-- Triple `ℝ`-valued integral of
`(c * pairwiseHyperbolicSq t h₁ h₂) * Real.exp (-(c * pairwiseHyperbolicSq t h₁ h₂))` over
`(0, ∞)^3` for `c > 0`, in reciprocal square-root form. -/
theorem integral_triple_Ioi_mul_pairwiseHyperbolicSq_exp_neg {c : ℝ} (hc : 0 < c) :
    (∫ h₁ in Ioi (0 : ℝ), ∫ h₂ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        (c * pairwiseHyperbolicSq t h₁ h₂) * exp (-(c * pairwiseHyperbolicSq t h₁ h₂))) =
      3 * √π / (2 * c * √c) := by
  simp_rw [integral_Ioi_mul_pairwiseHyperbolicSq_exp_neg hc]
  have hp1 : Integrable (fun h₁ : ℝ ↦ ∫ h₂ in Ioi (0 : ℝ),
      exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))) (volume.restrict (Ioi 0)) := by
    have hprod := integrableOn_Ioi_prod_exp_neg_mul_max_sq hc
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hprod
    exact hprod.integral_prod_left
  have hp2 : Integrable (fun h₁ : ℝ ↦ ∫ h₂ in Ioi (0 : ℝ),
      (c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))
      (volume.restrict (Ioi 0)) := by
    have hprod := integrableOn_Ioi_prod_max_sq_mul_exp_neg hc
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hprod
    exact hprod.integral_prod_left
  have hrewrite :
      (fun h₁ : ℝ ↦ ∫ h₂ in Ioi (0 : ℝ),
        √π / (2 * √c) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))) *
          (1 + 2 * c * max (h₁ ^ 2) (h₂ ^ 2))) =
      fun h₁ : ℝ ↦ √π / (2 * √c) *
        ((∫ h₂ in Ioi (0 : ℝ), exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))) +
          2 * ∫ h₂ in Ioi (0 : ℝ),
            (c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))) := by
    ext h₁
    have h1 := integrableOn_Ioi_exp_neg_mul_max_sq_snd hc h₁
    have h2 := integrableOn_Ioi_max_sq_mul_exp_neg_snd hc h₁
    rw [← integral_const_mul (2 : ℝ) _, ← integral_add h1 (h2.const_mul 2), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun h₂ _ ↦ ?_
    ring
  rw [hrewrite, integral_const_mul, integral_add hp1 (hp2.const_mul 2), integral_const_mul,
    integral_Ioi_Ioi_exp_neg_mul_max_sq hc, integral_Ioi_Ioi_max_sq_mul_exp_neg hc]
  ring

/-- Triple `ℝ`-valued integral of
`(c * pairwiseHyperbolicSq t h₁ h₂) * Real.exp (-(c * pairwiseHyperbolicSq t h₁ h₂))` over
`(0, ∞)^3` for `c > 0`, in `c ^ (-(3 / 2 : ℝ))` form. -/
theorem integral_triple_Ioi_mul_pairwiseHyperbolicSq_exp_neg_rpow {c : ℝ} (hc : 0 < c) :
    (∫ h₁ in Ioi (0 : ℝ), ∫ h₂ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        (c * pairwiseHyperbolicSq t h₁ h₂) * exp (-(c * pairwiseHyperbolicSq t h₁ h₂))) =
      3 / 2 * √π * c ^ (-(3 / 2 : ℝ)) := by
  rw [integral_triple_Ioi_mul_pairwiseHyperbolicSq_exp_neg hc, c_rpow_neg_three_halves hc]
  ring

/-- Triple `ℝ≥0∞` Lebesgue integral of
`ENNReal.ofReal (Real.exp (-(c * pairwiseHyperbolicSq t h₁ h₂)))` over `(0, ∞)^3` for `c > 0`, in
reciprocal square-root form. -/
theorem lintegral_triple_Ioi_exp_neg_mul_pairwiseHyperbolicSq {c : ℝ} (hc : 0 < c) :
    (∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-(c * pairwiseHyperbolicSq t h₁ h₂)))) =
      ENNReal.ofReal (√π / (c * √c)) := by
  have hinner (h₁ h₂ : ℝ) :
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(c * pairwiseHyperbolicSq t h₁ h₂)))) =
        ENNReal.ofReal (√π / √c) * ENNReal.ofReal (exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_neg_mul_pairwiseHyperbolicSq hc h₁ h₂) (ae_of_all _ fun _ ↦ (exp_pos _).le),
      integral_Ioi_exp_neg_mul_pairwiseHyperbolicSq hc, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_Ioi_Ioi_exp_neg_mul_max_sq hc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Triple `ℝ≥0∞` Lebesgue integral of
`ENNReal.ofReal (Real.exp (-(c * pairwiseHyperbolicSq t h₁ h₂)))` over `(0, ∞)^3` for `c > 0`, in
`c ^ (-(3 / 2 : ℝ))` form. -/
theorem lintegral_triple_Ioi_exp_neg_mul_pairwiseHyperbolicSq_rpow {c : ℝ} (hc : 0 < c) :
    (∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-(c * pairwiseHyperbolicSq t h₁ h₂)))) =
      ENNReal.ofReal (√π * c ^ (-(3 / 2 : ℝ))) := by
  rw [lintegral_triple_Ioi_exp_neg_mul_pairwiseHyperbolicSq hc, c_rpow_neg_three_halves hc,
    div_eq_mul_inv]

/-- Triple `ℝ≥0∞` Lebesgue integral of
`ENNReal.ofReal ((c * pairwiseHyperbolicSq t h₁ h₂) * exp (-(c * pairwiseHyperbolicSq t h₁ h₂)))`
over `(0, ∞)^3` for `c > 0`, in reciprocal square-root form. -/
theorem lintegral_triple_Ioi_mul_pairwiseHyperbolicSq_exp_neg {c : ℝ} (hc : 0 < c) :
    (∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((c * pairwiseHyperbolicSq t h₁ h₂) *
          exp (-(c * pairwiseHyperbolicSq t h₁ h₂)))) =
      ENNReal.ofReal (3 * √π / (2 * c * √c)) := by
  have hinner (h₁ h₂ : ℝ) :
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((c * pairwiseHyperbolicSq t h₁ h₂) *
          exp (-(c * pairwiseHyperbolicSq t h₁ h₂)))) =
        ENNReal.ofReal (√π / (2 * √c)) *
          (ENNReal.ofReal (exp (-(c * max (h₁ ^ 2) (h₂ ^ 2)))) +
            ENNReal.ofReal 2 * ENNReal.ofReal
              ((c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))) := by
    have hnn_int : ∀ t : ℝ,
        0 ≤ (c * pairwiseHyperbolicSq t h₁ h₂) * exp (-(c * pairwiseHyperbolicSq t h₁ h₂)) :=
      fun t ↦ mul_nonneg (mul_nonneg hc.le (pairwiseHyperbolicSq_nonneg t h₁ h₂)) (exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_mul_pairwiseHyperbolicSq_exp_neg hc h₁ h₂) (ae_of_all _ hnn_int),
      integral_Ioi_mul_pairwiseHyperbolicSq_exp_neg hc]
    have hmul_eq : √π / (2 * √c) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))) *
          (1 + 2 * c * max (h₁ ^ 2) (h₂ ^ 2)) =
        √π / (2 * √c) * (exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))) +
          2 * ((c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))) := by
      ring
    have hm : 0 ≤ max (h₁ ^ 2) (h₂ ^ 2) := le_max_of_le_left (sq_nonneg _)
    rw [hmul_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (exp_pos _).le
      (by positivity), ENNReal.ofReal_mul zero_le_two]
  simp_rw [hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let g₁ : ℝ → ℝ → ℝ≥0∞ := fun h₁ h₂ ↦ ENNReal.ofReal (exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))
  let g₂ : ℝ → ℝ → ℝ≥0∞ := fun h₁ h₂ ↦
    ENNReal.ofReal ((c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))
  have hg₁ : Measurable (Function.uncurry g₁) := by
    change Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (exp (-(c * max (p.1 ^ 2) (p.2 ^ 2))))
    fun_prop
  have hg₁_left (h₁ : ℝ) : Measurable (fun h₂ : ℝ ↦ g₁ h₁ h₂) :=
    hg₁.comp measurable_prodMk_left
  have hg₁_int : Measurable (fun h₁ : ℝ ↦ ∫⁻ h₂ in Ioi (0 : ℝ), g₁ h₁ h₂) :=
    hg₁.lintegral_prod_right'
  have hadd_in (h₁ : ℝ) :
      (∫⁻ h₂ in Ioi (0 : ℝ), (g₁ h₁ h₂ + ENNReal.ofReal 2 * g₂ h₁ h₂)) =
        (∫⁻ h₂ in Ioi (0 : ℝ), g₁ h₁ h₂) + ENNReal.ofReal 2 * ∫⁻ h₂ in Ioi (0 : ℝ), g₂ h₁ h₂ := by
    rw [lintegral_add_left (hg₁_left h₁), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal (√π / (2 * √c)) *
      ∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ), (g₁ h₁ h₂ + ENNReal.ofReal 2 * g₂ h₁ h₂) =
    ENNReal.ofReal (3 * √π / (2 * c * √c))
  simp_rw [hadd_in]
  rw [lintegral_add_left hg₁_int, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal (√π / (2 * √c)) *
      ((∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ),
          ENNReal.ofReal (exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))) +
        ENNReal.ofReal 2 * ∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ),
          ENNReal.ofReal ((c * max (h₁ ^ 2) (h₂ ^ 2)) * exp (-(c * max (h₁ ^ 2) (h₂ ^ 2))))) =
    ENNReal.ofReal (3 * √π / (2 * c * √c))
  rw [lintegral_Ioi_Ioi_exp_neg_mul_max_sq hc, lintegral_Ioi_Ioi_max_sq_mul_exp_neg hc,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Triple `ℝ≥0∞` Lebesgue integral of
`ENNReal.ofReal ((c * pairwiseHyperbolicSq t h₁ h₂) * exp (-(c * pairwiseHyperbolicSq t h₁ h₂)))`
over `(0, ∞)^3` for `c > 0`, in `c ^ (-(3 / 2 : ℝ))` form. -/
theorem lintegral_triple_Ioi_mul_pairwiseHyperbolicSq_exp_neg_rpow {c : ℝ} (hc : 0 < c) :
    (∫⁻ h₁ in Ioi (0 : ℝ), ∫⁻ h₂ in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((c * pairwiseHyperbolicSq t h₁ h₂) *
          exp (-(c * pairwiseHyperbolicSq t h₁ h₂)))) =
      ENNReal.ofReal (3 / 2 * √π * c ^ (-(3 / 2 : ℝ))) := by
  rw [lintegral_triple_Ioi_mul_pairwiseHyperbolicSq_exp_neg hc, c_rpow_neg_three_halves hc]
  congr 1
  ring

/-! ### 6. Concrete evaluation and sharpness witnesses -/

/-- Concrete evaluation at `(a, b) = (1, 0)`: `cauchySchlomilchExp 1 0 = √π / 2`. -/
theorem cauchySchlomilchExp_one_zero : cauchySchlomilchExp 1 0 = √π / 2 := by
  rw [cauchySchlomilchExp_eq zero_lt_one le_rfl]
  simp

/-- Concrete evaluation at `(a, b) = (1, 1)`:
`cauchySchlomilchExp 1 1 = √π / 2 * Real.exp (-2)`. -/
theorem cauchySchlomilchExp_one_one : cauchySchlomilchExp 1 1 = √π / 2 * exp (-2) := by
  rw [cauchySchlomilchExp_eq zero_lt_one zero_le_one]
  simp

/-- Concrete evaluation of the weighted integral at `(a, b) = (1, 1)`:
`cauchySchlomilchWeightedExp 1 1 = 5 * √π / 4 * Real.exp (-2)`. -/
theorem cauchySchlomilchWeightedExp_one_one :
    cauchySchlomilchWeightedExp 1 1 = 5 * √π / 4 * exp (-2) := by
  rw [cauchySchlomilchWeightedExp_eq zero_lt_one zero_le_one]
  norm_num
  ring

/-- Sharpness of the sign assumptions `0 < a` and `0 ≤ b`: when `a ≤ 0` and `b ≤ 0`, the
integrand `t ↦ Real.exp (-(a * t ^ 2 + b / t ^ 2))` is at least `1` everywhere on `(0, ∞)` and
hence fails to be integrable on `Set.Ioi 0`. -/
theorem not_integrableOn_exp_neg_quad_inv_sq_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    ¬ IntegrableOn (fun t : ℝ ↦ exp (-(a * t ^ 2 + b / t ^ 2))) (Ioi 0) := by
  intro h
  have hle : ∫⁻ _ : ℝ in Ioi (0 : ℝ), (1 : ℝ≥0∞) ≤
      ∫⁻ t : ℝ in Ioi (0 : ℝ), ‖exp (-(a * t ^ 2 + b / t ^ 2))‖ₑ := by
    refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
    have hnonpos : a * t ^ 2 + b / t ^ 2 ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg t))
        (div_nonpos_of_nonpos_of_nonneg hb (sq_nonneg t))
    have h1 : (1 : ℝ) ≤ exp (-(a * t ^ 2 + b / t ^ 2)) :=
      one_le_exp (neg_nonneg.mpr hnonpos)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (exp_pos _).le]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h1
  have htop : ∫⁻ _ : ℝ in Ioi (0 : ℝ), (1 : ℝ≥0∞) = ⊤ := by
    simp [Real.volume_Ioi]
  exact not_lt_of_ge (htop ▸ hle) h.2

end Real

end
