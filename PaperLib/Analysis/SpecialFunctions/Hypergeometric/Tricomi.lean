/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tricomi's Confluent Hypergeometric Function and Laplace–Gegenbauer Integrals

This module develops Tricomi's confluent hypergeometric function of the second kind
`Real.tricomiPsi a c u` ($\Psi(a, c; u)$) via its convergent Laplace-type integral representation
for `0 < a` and `0 < u` (valid uniformly for all real parameters `c : ℝ`, including integer
values `c = n ≥ 1`), establishes positivity and Kummer's parameter-reflection transformation
$\Psi(a, c; u) = u^{1 - c} \Psi(a - c + 1, 2 - c; u)$, evaluates the closed-form error-function
specialization $\Psi(1/2, 1/2; u)$, and proves the Laplace–cosine transform and Gegenbauer
trigonometric integral used in resolvent and Green-kernel evaluations.

## Main declarations

* `Real.tricomiPsi`, `Real.tricomiPsi_def`: Tricomi's confluent hypergeometric function
  $\Psi(a, c; u)$ defined by Euler–Tricomi's integral on `(0, ∞)`.
* `Real.integrableOn_tricomiPsi_integrand`, `Real.Gamma_mul_tricomiPsi_eq_integral`,
  `Real.tricomiPsi_pos`: integrability, integral identity, and strict positivity for `0 < a`,
  `0 < u`.
* `Real.tricomiPsi_kummer_transform`: Kummer's reflection identity
  $\Psi(a, c; u) = u^{1 - c} \Psi(a - c + 1, 2 - c; u)$ for `0 < a`, `0 < a - c + 1`, `0 < u`.
* `Real.tricomiPsi_one_half_self_eq_erfc`: closed-form witness
  $\Psi(1/2, 1/2; u) = \sqrt{\pi} e^u \mathrm{erfc}(\sqrt{u})$ for `0 < u`.
* `Real.integral_Ioi_rpow_mul_exp_neg_mul_cos`: Laplace–cosine integral
  $\int_0^\infty x^{\nu - 1} e^{-\alpha x} \cos(\theta x)\,dx =
  \Gamma(\nu) (\alpha^2 + \theta^2)^{-\nu/2} \cos(\nu \arctan(\theta / \alpha))$.
* `Real.integral_gegenbauer_cos`: Gegenbauer trigonometric integral
  $\int_0^\varepsilon (\cos \kappa - \cos \varepsilon)^{n/2 - 1} \cos(n \kappa / 2)\,d\kappa =
  \frac{\sqrt{\pi}\,\Gamma(n/2)}{2^{n/2}\Gamma((n+1)/2)} (\sin \varepsilon)^{n - 1}$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Topology

namespace Real

/-! ### Tricomi's Confluent Hypergeometric Function -/

/-- Tricomi's confluent hypergeometric function $\Psi(a, c; u)$, defined via the convergent
Laplace-type integral
$\Gamma(a)^{-1} \int_0^\infty e^{-at} \exp(-u / (e^t - 1)) (1 - e^{-t})^{-c}\,dt$
for `a, c, u : ℝ`. -/
def tricomiPsi (a c u : ℝ) : ℝ :=
  (Gamma a)⁻¹ *
    ∫ t in Ioi (0 : ℝ), exp (-a * t) * exp (-u / (exp t - 1)) * (1 - exp (-t)) ^ (-c)

/-- Definitional integral formula for `Real.tricomiPsi`. -/
theorem tricomiPsi_def (a c u : ℝ) :
    tricomiPsi a c u =
      (Gamma a)⁻¹ *
        ∫ t in Ioi (0 : ℝ), exp (-a * t) * exp (-u / (exp t - 1)) * (1 - exp (-t)) ^ (-c) :=
  rfl

private lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - exp (-t) := by
  have : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma exp_sub_one_pos {t : ℝ} (ht : 0 < t) : 0 < exp t - 1 := by
  have : 1 < exp t := one_lt_exp_iff.mpr ht
  linarith

private lemma exp_neg_div_le_pow {s : ℝ} (hs : 0 < s) (m : ℕ) :
    exp (-s) ≤ (m ! : ℝ) * s ^ (-(m : ℝ)) := by
  have hpow : s ^ m / (m ! : ℝ) ≤ exp s :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (sum_le_exp_of_nonneg hs.le (m + 1))
  have hm : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [exp_neg, rpow_neg hs.le, rpow_natCast]
  calc (exp s)⁻¹ ≤ (s ^ m / (m ! : ℝ))⁻¹ :=
        inv_anti₀ (div_pos (pow_pos hs m) hm) hpow
    _ = (m ! : ℝ) * (s ^ m)⁻¹ := by rw [inv_div, div_eq_mul_inv, mul_comm]

/-- Integrability of the Tricomi integrand `t ↦ exp (-a * t) * exp (-u / (exp t - 1)) *
(1 - exp (-t)) ^ (-c)` on `(0, ∞)` for `0 < a` and `0 < u`. -/
theorem integrableOn_tricomiPsi_integrand {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (c : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ exp (-a * t) * exp (-u / (exp t - 1)) * (1 - exp (-t)) ^ (-c)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ exp (-a * t) * exp (-u / (exp t - 1)) * (1 - exp (-t)) ^ (-c)) volume := by
    refine ((Continuous.aestronglyMeasurable (by fun_prop)).mul ?_).mul ?_
    · exact (measurable_const.div (measurable_id.exp.sub measurable_const)).exp.aestronglyMeasurable
    · exact ((measurable_const.sub measurable_id.neg.exp).pow_const (-c)).aestronglyMeasurable
  constructor
  · let m : ℕ := max 0 ⌈c⌉₊
    have hm_ge : c ≤ (m : ℝ) := (Nat.le_ceil c).trans (by exact_mod_cast le_max_right 0 ⌈c⌉₊)
    let C : ℝ := (m ! : ℝ) * (exp 1 / u) ^ (m : ℝ) * exp (m : ℝ)
    have hconst : IntegrableOn (fun _ : ℝ ↦ C) (Ioc 0 1) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have h1et : 0 < 1 - exp (-t) := one_sub_exp_neg_pos ht0
    have het1 : 0 < exp t - 1 := exp_sub_one_pos ht0
    rw [norm_of_nonneg (by positivity)]
    have hexp_a : exp (-a * t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have het_le : exp t - 1 ≤ exp 1 * t := by
      have h1 : 1 - t ≤ exp (-t) := by linarith [add_one_le_exp (-t)]
      have h2 : 1 - exp (-t) ≤ t := by linarith
      have h3 : exp t - 1 = exp t * (1 - exp (-t)) := by
        rw [mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
      rw [h3]
      exact mul_le_mul (exp_le_exp.mpr ht1) h2 h1et.le (exp_pos 1).le
    have hs_pos : 0 < u / (exp t - 1) := div_pos hu het1
    have hs_ge : (u / exp 1) * t⁻¹ ≤ u / (exp t - 1) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (exp_pos 1) het1]
      calc u * t⁻¹ * (exp t - 1) ≤ u * t⁻¹ * (exp 1 * t) :=
            mul_le_mul_of_nonneg_left het_le (by positivity)
        _ = u * exp 1 * (t⁻¹ * t) := by ring
        _ = u * exp 1 := by rw [inv_mul_cancel₀ ht0.ne', mul_one]
    have hexp_u : exp (-u / (exp t - 1)) ≤ (m ! : ℝ) * (exp 1 / u) ^ (m : ℝ) * t ^ (m : ℝ) := by
      have h1 := exp_neg_div_le_pow hs_pos m
      have h2 : (u / (exp t - 1)) ^ (-(m : ℝ)) ≤ (exp 1 / u) ^ (m : ℝ) * t ^ (m : ℝ) := by
        calc (u / (exp t - 1)) ^ (-(m : ℝ))
            ≤ ((u / exp 1) * t⁻¹) ^ (-(m : ℝ)) :=
              rpow_le_rpow_of_nonpos (by positivity) hs_ge (neg_nonpos.mpr (Nat.cast_nonneg m))
          _ = (u / exp 1) ^ (-(m : ℝ)) * (t⁻¹) ^ (-(m : ℝ)) :=
              mul_rpow (by positivity) (inv_nonneg.mpr ht0.le)
          _ = (exp 1 / u) ^ (m : ℝ) * t ^ (m : ℝ) := by
              rw [rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div,
                rpow_neg (inv_nonneg.mpr ht0.le), inv_rpow ht0.le, inv_inv]
      rw [neg_div]
      calc exp (-(u / (exp t - 1))) ≤ (m ! : ℝ) * (u / (exp t - 1)) ^ (-(m : ℝ)) := h1
        _ ≤ (m ! : ℝ) * ((exp 1 / u) ^ (m : ℝ) * t ^ (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have hlow : t * exp (-1) ≤ 1 - exp (-t) := by
      have h1 : t + 1 ≤ exp t := by linarith [add_one_le_exp t]
      have h2 : 1 - exp (-t) = (exp t - 1) * exp (-t) := by
        rw [sub_mul, one_mul, ← exp_add, add_neg_cancel, exp_zero]
      rw [h2]
      exact mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith)) (exp_pos (-1)).le
        (by linarith [one_lt_exp_iff.mpr ht0])
    have hhigh : 1 - exp (-t) ≤ 1 := by linarith [exp_pos (-t)]
    have hpow_c : (1 - exp (-t)) ^ (-c) ≤ exp (m : ℝ) * t ^ (-(m : ℝ)) := by
      rcases le_or_gt c 0 with hc | hc
      · have hnc : 0 ≤ -c := by linarith
        have h1 : (1 - exp (-t)) ^ (-c) ≤ 1 := rpow_le_one h1et.le hhigh hnc
        have h2 : 1 ≤ exp (m : ℝ) := one_le_exp (Nat.cast_nonneg m)
        have h3 : 1 ≤ t ^ (-(m : ℝ)) := by
          rw [rpow_neg ht0.le]
          exact (one_le_inv₀ (rpow_pos_of_pos ht0 _)).mpr
            (rpow_le_one ht0.le ht1 (Nat.cast_nonneg m))
        nlinarith
      · have h1 : (1 - exp (-t)) ^ (-c) ≤ (t * exp (-1)) ^ (-c) :=
          rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
        rw [mul_rpow ht0.le (exp_pos (-1)).le, ← exp_mul, neg_one_mul, neg_neg] at h1
        have h2 : t ^ (-c) ≤ t ^ (-(m : ℝ)) :=
          rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
        have h3 : exp c ≤ exp (m : ℝ) := exp_le_exp.mpr hm_ge
        calc (1 - exp (-t)) ^ (-c) ≤ t ^ (-c) * exp c := h1
          _ ≤ t ^ (-(m : ℝ)) * exp (m : ℝ) :=
            mul_le_mul h2 h3 (exp_pos c).le (rpow_nonneg ht0.le _)
          _ = exp (m : ℝ) * t ^ (-(m : ℝ)) := mul_comm _ _
    calc exp (-a * t) * exp (-u / (exp t - 1)) * (1 - exp (-t)) ^ (-c)
        ≤ 1 * ((m ! : ℝ) * (exp 1 / u) ^ (m : ℝ) * t ^ (m : ℝ)) *
            (exp (m : ℝ) * t ^ (-(m : ℝ))) := by
          gcongr
      _ = C * (t ^ (m : ℝ) * t ^ (-(m : ℝ))) := by dsimp only [C]; ring
      _ = C := by rw [← rpow_add ht0, add_neg_cancel, rpow_zero, mul_one]
  · let K : ℝ := max 1 ((1 - exp (-1)) ^ (-c))
    have hdom : IntegrableOn (fun t : ℝ ↦ K * exp (-a * t)) (Ioi 1) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (by norm_num) zero_lt_one ha
        ).mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun
        (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi |>.const_mul K
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht1 : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have h1et : 0 < 1 - exp (-t) := one_sub_exp_neg_pos ht0
    have h1e1 : 0 < 1 - exp (-1) := one_sub_exp_neg_pos zero_lt_one
    rw [norm_of_nonneg (by positivity)]
    have hexp_u : exp (-u / (exp t - 1)) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (exp_sub_one_pos ht0).le)
    have hpow_c : (1 - exp (-t)) ^ (-c) ≤ K := by
      rcases le_or_gt c 0 with hc | hc
      · exact (rpow_le_one h1et.le (by linarith [exp_pos (-t)]) (by linarith)).trans
          (le_max_left _ _)
      · have hge : 1 - exp (-1) ≤ 1 - exp (-t) := by
          linarith [exp_le_exp.mpr (by linarith : -t ≤ -1)]
        exact (rpow_le_rpow_of_nonpos h1e1 hge (by linarith)).trans (le_max_right _ _)
    calc exp (-a * t) * exp (-u / (exp t - 1)) * (1 - exp (-t)) ^ (-c)
        ≤ exp (-a * t) * 1 * K := by gcongr
      _ = K * exp (-a * t) := by ring

/-- Euler–Tricomi integral identity
$\Gamma(a) \Psi(a, c; u) = \int_0^\infty e^{-at} \exp(-u / (e^t - 1)) (1 - e^{-t})^{-c}\,dt$
for `0 < a` and `0 < u`. -/
theorem Gamma_mul_tricomiPsi_eq_integral {a u : ℝ} (ha : 0 < a) (c : ℝ) :
    Gamma a * tricomiPsi a c u =
      ∫ t in Ioi (0 : ℝ), exp (-a * t) * exp (-u / (exp t - 1)) * (1 - exp (-t)) ^ (-c) := by
  rw [tricomiPsi_def, mul_inv_cancel_left₀ (Gamma_pos_of_pos ha).ne']

/-- Strict positivity `0 < Real.tricomiPsi a c u` for `0 < a` and `0 < u`. -/
theorem tricomiPsi_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (c : ℝ) :
    0 < tricomiPsi a c u := by
  rw [tricomiPsi_def]
  refine mul_pos (inv_pos.mpr (Gamma_pos_of_pos ha)) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_tricomiPsi_integrand ha hu c)]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support
        (fun t : ℝ ↦ exp (-a * t) * exp (-u / (exp t - 1)) * (1 - exp (-t)) ^ (-c)) := by
      intro t (ht : 0 < t)
      have h1et := one_sub_exp_neg_pos ht
      exact ne_of_gt (by positivity)
    rw [inter_eq_right.mpr hsub]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have h1et := one_sub_exp_neg_pos ht
    positivity

private lemma tricomiPsi_subst_rpow (a c u : ℝ) :
    ∫ t in Ioi (0 : ℝ), exp (-a * t) * exp (-u / (exp t - 1)) * (1 - exp (-t)) ^ (-c) =
      ∫ r in Ioi (0 : ℝ), r ^ (a - 1) * (r + 1) ^ (c - a - 1) * exp (-u * r) := by
  let psi : ℝ → ℝ := fun r ↦ Real.log (1 + 1 / r)
  have hbij : BijOn psi (Ioi 0) (Ioi 0) := by
    refine ⟨fun r (hr : 0 < r) ↦ ?_, fun r₁ (hr₁ : 0 < r₁) r₂ (hr₂ : 0 < r₂) heq ↦ ?_,
      fun t (ht : 0 < t) ↦ ?_⟩
    · exact Real.log_pos (by linarith [one_div_pos.mpr hr])
    · have h1 := congrArg Real.exp heq
      rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h1
      have : 1 / r₁ = 1 / r₂ := by linarith
      simpa using this
    · refine ⟨1 / (Real.exp t - 1), one_div_pos.mpr (exp_sub_one_pos ht), ?_⟩
      dsimp only [psi]
      rw [one_div_one_div, add_sub_cancel, Real.log_exp]
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt psi (-(1 / (r * (r + 1)))) (Ioi 0) r := by
    intro r (hr : 0 < r)
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 1 / x) (-(1 / r ^ 2)) r := by
      simp only [one_div]
      exact (((hasDerivAt_id r).inv hr.ne').const_add (1 : ℝ)).congr_deriv (by dsimp; ring)
    have hpos : 0 < 1 + 1 / r := by positivity
    refine (h1.log hpos.ne').hasDerivWithinAt.congr_deriv ?_
    field_simp [hr.ne', (show r + 1 ≠ 0 by linarith)]
  conv_lhs => rw [← hbij.image_eq]
  rw [integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hderiv hbij.injOn]
  refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
    fun r (hr : 0 < r) ↦ ?_
  have hr1 : 0 < r + 1 := by linarith
  have h1r : 0 < 1 + 1 / r := by positivity
  have hexp_psi : exp (psi r) = (r + 1) / r := by
    rw [exp_log h1r]; field_simp [hr.ne']
  have hexp_neg_psi : exp (-psi r) = r / (r + 1) := by
    rw [exp_neg, hexp_psi, inv_div]
  have h1_sub : 1 - exp (-psi r) = (r + 1)⁻¹ := by
    rw [hexp_neg_psi]; field_simp [hr1.ne']; ring
  have hexp_sub_1 : exp (psi r) - 1 = r⁻¹ := by
    rw [hexp_psi]; field_simp [hr.ne']; ring
  have habs : |-(1 / (r * (r + 1)))| = r⁻¹ * (r + 1)⁻¹ := by
    rw [abs_neg, abs_of_pos (by positivity), one_div, mul_inv]
  rw [smul_eq_mul, habs]
  have ha_pow : exp (-a * psi r) = (r / (r + 1)) ^ a := by
    rw [show -a * psi r = a * (-psi r) by ring, mul_comm, exp_mul, hexp_neg_psi]
  rw [ha_pow, hexp_sub_1, h1_sub, div_rpow hr.le hr1.le, inv_rpow hr1.le,
    div_eq_mul_inv, div_eq_mul_inv, inv_inv, ← rpow_neg hr1.le, ← rpow_neg hr1.le, neg_neg]
  calc r⁻¹ * (r + 1)⁻¹ * (r ^ a * (r + 1) ^ (-a) * exp (-u * r) * (r + 1) ^ c)
      = (r ^ (-1 : ℝ) * r ^ a) * ((r + 1) ^ (-1 : ℝ) * (r + 1) ^ (-a) * (r + 1) ^ c) *
          exp (-u * r) := by
        rw [rpow_neg_one, rpow_neg_one]; ring
    _ = r ^ (a - 1) * (r + 1) ^ (c - a - 1) * exp (-u * r) := by
        rw [← rpow_add hr, ← rpow_add hr1, ← rpow_add hr1]
        congr 2 <;> ring_nf

/-- **Kummer's reflection transformation for Tricomi's $\Psi$**:
$\Psi(a, c; u) = u^{1 - c} \Psi(a - c + 1, 2 - c; u)$ for `0 < a`, `0 < a - c + 1`, `0 < u`. -/
theorem tricomiPsi_kummer_transform {a c u : ℝ} (ha : 0 < a) (hac : 0 < a - c + 1) (hu : 0 < u) :
    tricomiPsi a c u = u ^ (1 - c) * tricomiPsi (a - c + 1) (2 - c) u := by
  have hΓa : 0 < Gamma a := Gamma_pos_of_pos ha
  have hΓac : 0 < Gamma (a - c + 1) := Gamma_pos_of_pos hac
  suffices h : Gamma a * Gamma (a - c + 1) * tricomiPsi a c u =
      Gamma a * Gamma (a - c + 1) * (u ^ (1 - c) * tricomiPsi (a - c + 1) (2 - c) u) by
    exact mul_left_cancel₀ (mul_pos hΓa hΓac).ne' h
  have hL : Gamma a * tricomiPsi a c u =
      ∫ r in Ioi (0 : ℝ), r ^ (a - 1) * (r + 1) ^ (c - a - 1) * exp (-u * r) := by
    rw [Gamma_mul_tricomiPsi_eq_integral ha, tricomiPsi_subst_rpow a c u]
  have hR : Gamma (a - c + 1) * tricomiPsi (a - c + 1) (2 - c) u =
      ∫ r in Ioi (0 : ℝ), r ^ (a - c) * (r + 1) ^ (-a) * exp (-u * r) := by
    rw [Gamma_mul_tricomiPsi_eq_integral hac, tricomiPsi_subst_rpow (a - c + 1) (2 - c) u]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    congr 2 <;> ring_nf
  let F : ℝ × ℝ → ℝ := fun yr ↦
    yr.1 ^ (a - 1) * yr.2 ^ (a - c) * exp (-(yr.1 + yr.2 + yr.1 * yr.2 / u))
  have hF_meas :
      AEStronglyMeasurable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have h1 : AEStronglyMeasurable (fun yr : ℝ × ℝ ↦ yr.1 ^ (a - 1))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
      (measurable_fst.pow_const (a - 1)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun yr : ℝ × ℝ ↦ yr.2 ^ (a - c))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
      (measurable_snd.pow_const (a - c)).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun yr : ℝ × ℝ ↦ exp (-(yr.1 + yr.2 + yr.1 * yr.2 / u)))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
      ((measurable_fst.add measurable_snd).add
        ((measurable_fst.mul measurable_snd).div_const u)).neg.exp.aestronglyMeasurable
    exact (h1.mul h2).mul h3
  have hinner_r : ∀ y : ℝ, 0 < y →
      ∫ r in Ioi (0 : ℝ), F (y, r) =
        Gamma (a - c + 1) * u ^ (a - c + 1) * (y ^ (a - 1) * (y + u) ^ (c - a - 1) * exp (-y)) := by
    intro y hy
    have hα : 0 < 1 + y / u := by positivity
    have hgam := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := a - c) (b := 1 + y / u)
      zero_lt_one (by linarith) hα
    have hcongr : (∫ r in Ioi (0 : ℝ), F (y, r)) = (y ^ (a - 1) * exp (-y)) *
        ∫ r in Ioi (0 : ℝ), r ^ (a - c) * exp (-(1 + y / u) * r ^ (1 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [F]
      rw [rpow_one, show -(y + r + y * r / u) = -y + -(1 + y / u) * r by ring, exp_add]
      ring
    rw [hcongr, hgam, div_one, div_one, mul_one]
    have hpow : (1 + y / u) ^ (-(a - c + 1)) = u ^ (a - c + 1) * (y + u) ^ (c - a - 1) := by
      have hyu : 0 < y + u := by linarith
      rw [show 1 + y / u = (y + u) / u by field_simp [hu.ne']; exact add_comm u y,
        div_rpow hyu.le hu.le, div_eq_mul_inv, ← rpow_neg hu.le, mul_comm]
      congr 1 <;> (congr 1; ring)
    rw [hpow]
    ring_nf
  have hinner_y : ∀ r : ℝ, 0 < r →
      ∫ y in Ioi (0 : ℝ), F (y, r) =
        Gamma a * u ^ a * (r ^ (a - c) * (r + u) ^ (-a) * exp (-r)) := by
    intro r hr
    have hα : 0 < 1 + r / u := by positivity
    have hgam := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := a - 1) (b := 1 + r / u)
      zero_lt_one (by linarith) hα
    have hcongr : (∫ y in Ioi (0 : ℝ), F (y, r)) = (r ^ (a - c) * exp (-r)) *
        ∫ y in Ioi (0 : ℝ), y ^ (a - 1) * exp (-(1 + r / u) * y ^ (1 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      dsimp only [F]
      rw [rpow_one, show -(y + r + y * r / u) = -r + -(1 + r / u) * y by ring, exp_add]
      ring
    rw [hcongr, hgam, show a - 1 + 1 = a by ring, div_one]
    have hpow : (1 + r / u) ^ (-a) = u ^ a * (r + u) ^ (-a) := by
      have hru : 0 < r + u := by linarith
      rw [show 1 + r / u = (r + u) / u by field_simp [hu.ne']; exact add_comm u r,
        div_rpow hru.le hu.le, div_eq_mul_inv, ← rpow_neg hu.le, neg_neg, mul_comm]
    rw [hpow]
    ring_nf
  have hscale_L :
      ∫ y in Ioi (0 : ℝ), y ^ (a - 1) * (y + u) ^ (c - a - 1) * exp (-y) =
        u ^ (c - 1) * (Gamma a * tricomiPsi a c u) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun s ↦ s ^ (a - 1) * (s + 1) ^ (c - a - 1) * exp (-u * s)) 0 (inv_pos.mpr hu)
    rw [mul_zero, smul_eq_mul, inv_inv] at hcomp
    have hcomp' :
        (∫ r in Ioi (0 : ℝ), r ^ (a - 1) * (r + 1) ^ (c - a - 1) * exp (-u * r)) =
          u⁻¹ * ∫ y in Ioi (0 : ℝ), (u⁻¹ * y) ^ (a - 1) * (u⁻¹ * y + 1) ^ (c - a - 1) *
            exp (-u * (u⁻¹ * y)) := by
      calc (∫ r in Ioi (0 : ℝ), r ^ (a - 1) * (r + 1) ^ (c - a - 1) * exp (-u * r))
          = u⁻¹ * (u * ∫ r in Ioi (0 : ℝ), r ^ (a - 1) * (r + 1) ^ (c - a - 1) * exp (-u * r)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]
        _ = u⁻¹ * ∫ y in Ioi (0 : ℝ), (u⁻¹ * y) ^ (a - 1) * (u⁻¹ * y + 1) ^ (c - a - 1) *
              exp (-u * (u⁻¹ * y)) := by rw [← hcomp]
    rw [hL, hcomp', ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hyu : 0 < y + u := by linarith
    have h1 : (u⁻¹ * y) ^ (a - 1) = u ^ (1 - a) * y ^ (a - 1) := by
      rw [mul_rpow (inv_nonneg.mpr hu.le) hy.le, inv_rpow hu.le, ← rpow_neg hu.le,
        show -(a - 1) = 1 - a by ring]
    have h2 : (u⁻¹ * y + 1) ^ (c - a - 1) = u ^ (a + 1 - c) * (y + u) ^ (c - a - 1) := by
      rw [show u⁻¹ * y + 1 = (y + u) / u by field_simp [hu.ne'],
        div_rpow hyu.le hu.le, div_eq_mul_inv, ← rpow_neg hu.le,
        show -(c - a - 1) = a + 1 - c by ring, mul_comm]
    have h3 : -u * (u⁻¹ * y) = -y := by field_simp [hu.ne']
    rw [h1, h2, h3]
    calc y ^ (a - 1) * (y + u) ^ (c - a - 1) * exp (-y)
        = (u ^ (c - 1) * u ^ (-1 : ℝ) * u ^ (1 - a) * u ^ (a + 1 - c)) *
            (y ^ (a - 1) * (y + u) ^ (c - a - 1) * exp (-y)) := by
          rw [← rpow_add hu, ← rpow_add hu, ← rpow_add hu,
            show c - 1 + -1 + (1 - a) + (a + 1 - c) = 0 by ring, rpow_zero, one_mul]
      _ = u ^ (c - 1) * (u⁻¹ * (u ^ (1 - a) * y ^ (a - 1) *
            (u ^ (a + 1 - c) * (y + u) ^ (c - a - 1)) * exp (-y))) := by
          rw [rpow_neg_one]; ring
  have hscale_R :
      ∫ r in Ioi (0 : ℝ), r ^ (a - c) * (r + u) ^ (-a) * exp (-r) =
        u ^ (1 - c) * (Gamma (a - c + 1) * tricomiPsi (a - c + 1) (2 - c) u) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun s ↦ s ^ (a - c) * (s + 1) ^ (-a) * exp (-u * s)) 0 (inv_pos.mpr hu)
    rw [mul_zero, smul_eq_mul, inv_inv] at hcomp
    have hcomp' :
        (∫ r in Ioi (0 : ℝ), r ^ (a - c) * (r + 1) ^ (-a) * exp (-u * r)) =
          u⁻¹ * ∫ y in Ioi (0 : ℝ), (u⁻¹ * y) ^ (a - c) * (u⁻¹ * y + 1) ^ (-a) *
            exp (-u * (u⁻¹ * y)) := by
      calc (∫ r in Ioi (0 : ℝ), r ^ (a - c) * (r + 1) ^ (-a) * exp (-u * r))
          = u⁻¹ * (u * ∫ r in Ioi (0 : ℝ), r ^ (a - c) * (r + 1) ^ (-a) * exp (-u * r)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]
        _ = u⁻¹ * ∫ y in Ioi (0 : ℝ), (u⁻¹ * y) ^ (a - c) * (u⁻¹ * y + 1) ^ (-a) *
              exp (-u * (u⁻¹ * y)) := by rw [← hcomp]
    rw [hR, hcomp', ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hru : 0 < r + u := by linarith
    have h1 : (u⁻¹ * r) ^ (a - c) = u ^ (c - a) * r ^ (a - c) := by
      rw [mul_rpow (inv_nonneg.mpr hu.le) hr.le, inv_rpow hu.le, ← rpow_neg hu.le,
        show -(a - c) = c - a by ring]
    have h2 : (u⁻¹ * r + 1) ^ (-a) = u ^ a * (r + u) ^ (-a) := by
      rw [show u⁻¹ * r + 1 = (r + u) / u by field_simp [hu.ne'],
        div_rpow hru.le hu.le, div_eq_mul_inv, ← rpow_neg hu.le, neg_neg, mul_comm]
    have h3 : -u * (u⁻¹ * r) = -r := by field_simp [hu.ne']
    rw [h1, h2, h3]
    calc r ^ (a - c) * (r + u) ^ (-a) * exp (-r)
        = (u ^ (1 - c) * u ^ (-1 : ℝ) * u ^ (c - a) * u ^ a) *
            (r ^ (a - c) * (r + u) ^ (-a) * exp (-r)) := by
          rw [← rpow_add hu, ← rpow_add hu, ← rpow_add hu,
            show 1 - c + -1 + (c - a) + a = 0 by ring, rpow_zero, one_mul]
      _ = u ^ (1 - c) * (u⁻¹ * (u ^ (c - a) * r ^ (a - c) *
            (u ^ a * (r + u) ^ (-a)) * exp (-r))) := by
          rw [rpow_neg_one]; ring
  have houter_int :
      IntegrableOn (fun y : ℝ ↦ y ^ (a - 1) * (y + u) ^ (c - a - 1) * exp (-y)) (Ioi 0) := by
    by_cases hpow : c - a - 1 ≤ 0
    · refine ((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a - 1)
        zero_lt_one one_pos).const_mul (u ^ (c - a - 1))).mono'
        (by fun_prop : Measurable fun y : ℝ ↦
          y ^ (a - 1) * (y + u) ^ (c - a - 1) * exp (-y)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      rw [norm_of_nonneg (by positivity), rpow_one]
      have hle : (y + u) ^ (c - a - 1) ≤ u ^ (c - a - 1) :=
        rpow_le_rpow_of_nonpos hu (by linarith) hpow
      rw [show u ^ (c - a - 1) * (y ^ (a - 1) * exp (-1 * y)) =
        y ^ (a - 1) * u ^ (c - a - 1) * exp (-y) by ring_nf]
      gcongr
    · have hp : 0 < c - a - 1 := not_le.mp hpow
      let p : ℝ := c - a - 1
      have hdom : IntegrableOn (fun y : ℝ ↦
          (2 ^ p * u ^ p) * (y ^ (a - 1) * exp (-1 * y ^ (1 : ℝ))) +
            2 ^ p * (y ^ (c - 2) * exp (-1 * y ^ (1 : ℝ)))) (Ioi 0) :=
        ((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a - 1)
          zero_lt_one one_pos).const_mul (2 ^ p * u ^ p)).add
          ((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < c - 2)
            zero_lt_one one_pos).const_mul (2 ^ p))
      refine hdom.mono'
        (by fun_prop : Measurable fun y : ℝ ↦
          y ^ (a - 1) * (y + u) ^ p * exp (-y)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      rw [norm_of_nonneg (by positivity), rpow_one]
      have hsum_le : (y + u) ^ p ≤ 2 ^ p * (u ^ p + y ^ p) := by
        have hmax : y + u ≤ 2 * max u y := by linarith [le_max_left u y, le_max_right u y]
        calc (y + u) ^ p ≤ (2 * max u y) ^ p := rpow_le_rpow (by positivity) hmax hp.le
          _ = 2 ^ p * (max u y) ^ p := mul_rpow zero_le_two (le_max_of_le_left hu.le)
          _ ≤ 2 ^ p * (u ^ p + y ^ p) := by
            rcases le_total u y with huy | hyu
            · rw [max_eq_right huy]
              nlinarith [rpow_pos_of_pos hu p, rpow_pos_of_pos (zero_lt_two : (0 : ℝ) < 2) p]
            · rw [max_eq_left hyu]
              nlinarith [rpow_pos_of_pos hy p, rpow_pos_of_pos (zero_lt_two : (0 : ℝ) < 2) p]
      have hpow_add : y ^ (a - 1) * y ^ p = y ^ (c - 2) := by
        rw [← rpow_add hy]; congr 1; dsimp [p]; ring
      calc y ^ (a - 1) * (y + u) ^ p * exp (-y)
          ≤ y ^ (a - 1) * (2 ^ p * (u ^ p + y ^ p)) * exp (-y) := by gcongr
        _ = (2 ^ p * u ^ p) * (y ^ (a - 1) * exp (-1 * y)) +
              2 ^ p * ((y ^ (a - 1) * y ^ p) * exp (-1 * y)) := by ring_nf
        _ = (2 ^ p * u ^ p) * (y ^ (a - 1) * exp (-1 * y)) +
              2 ^ p * (y ^ (c - 2) * exp (-1 * y)) := by rw [hpow_add]
  have hF_int : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (a - c) * exp (-(1 + y / u) * r ^ (1 : ℝ))) (Ioi 0) :=
        integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a - c)
          zero_lt_one (by positivity)
      exact MeasureTheory.IntegrableOn.congr_fun
        (h1.const_mul (y ^ (a - 1) * exp (-y)))
        (fun r _ ↦ by
          dsimp only [F]
          rw [rpow_one, show -(y + r + y * r / u) = -y + -(1 + y / u) * r by ring, exp_add]
          ring)
        measurableSet_Ioi
    · refine IntegrableOn.congr_fun (houter_int.const_mul (Gamma (a - c + 1) * u ^ (a - c + 1)))
        (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
      rw [← hinner_r y hy]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      dsimp only [F]
      rw [Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (rpow_nonneg hy.le (a - 1)) (rpow_nonneg hr.le (a - c)))
          (exp_pos _).le)]
  have hfubini : (∫ y in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F (y, r)) =
      ∫ r in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), F (y, r) :=
    integral_integral_swap hF_int
  have hLHS_eq : (∫ y in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F (y, r)) =
      Gamma (a - c + 1) * u ^ (a - c + 1) * (u ^ (c - 1) * (Gamma a * tricomiPsi a c u)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ hinner_r y hy), integral_const_mul,
      hscale_L]
  have hRHS_eq : (∫ r in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), F (y, r)) =
      Gamma a * u ^ a * (u ^ (1 - c) * (Gamma (a - c + 1) * tricomiPsi (a - c + 1) (2 - c) u)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ hinner_y r hr), integral_const_mul,
      hscale_R]
  rw [hLHS_eq, hRHS_eq] at hfubini
  calc Gamma a * Gamma (a - c + 1) * tricomiPsi a c u
      = (Gamma a * Gamma (a - c + 1) * tricomiPsi a c u) *
          (u ^ (-a) * u ^ (a - c + 1) * u ^ (c - 1)) := by
        have hpow : u ^ (-a) * u ^ (a - c + 1) * u ^ (c - 1) = 1 := by
          rw [← rpow_add hu, ← rpow_add hu, show -a + (a - c + 1) + (c - 1) = 0 by ring, rpow_zero]
        rw [hpow, mul_one]
    _ = u ^ (-a) * (Gamma (a - c + 1) * u ^ (a - c + 1) *
          (u ^ (c - 1) * (Gamma a * tricomiPsi a c u))) := by ring
    _ = u ^ (-a) * (Gamma a * u ^ a *
          (u ^ (1 - c) * (Gamma (a - c + 1) * tricomiPsi (a - c + 1) (2 - c) u))) := by
        rw [hfubini]
    _ = (Gamma a * Gamma (a - c + 1) * (u ^ (1 - c) * tricomiPsi (a - c + 1) (2 - c) u)) *
          (u ^ (-a) * u ^ a) := by ring
    _ = Gamma a * Gamma (a - c + 1) * (u ^ (1 - c) * tricomiPsi (a - c + 1) (2 - c) u) := by
        rw [← rpow_add hu, neg_add_cancel, rpow_zero, mul_one]

/-- Closed-form witness $\Psi(1/2, 1/2; u) = \sqrt{\pi} e^u \mathrm{erfc}(\sqrt{u})$ for `0 < u`. -/
theorem tricomiPsi_one_half_self_eq_erfc {u : ℝ} (hu : 0 < u) :
    tricomiPsi (1 / 2) (1 / 2) u = Real.sqrt π * exp u * TauCeti.Real.erfc (Real.sqrt u) := by
  have h1 := tricomiPsi_subst_rpow (1 / 2) (1 / 2) u
  have hsub : (∫ r in Ioi (0 : ℝ),
      r ^ ((1 / 2 : ℝ) - 1) * (r + 1) ^ ((1 / 2 : ℝ) - 1 / 2 - 1) * exp (-u * r)) =
      2 * ∫ s in Ioi (0 : ℝ), (s ^ 2 + 1)⁻¹ * exp (-u * s ^ 2) := by
    have hbij : BijOn (fun s : ℝ ↦ s ^ 2) (Ioi 0) (Ioi 0) :=
      ⟨fun _ (hs : 0 < _) ↦ sq_pos_of_pos hs,
       fun _ (hs₁ : 0 < _) _ (hs₂ : 0 < _) h ↦ by nlinarith,
       fun r (hr : 0 < r) ↦ ⟨Real.sqrt r, Real.sqrt_pos.mpr hr, Real.sq_sqrt hr.le⟩⟩
    have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * s) (Ioi 0) s :=
      fun s _ ↦ ((hasDerivAt_pow 2 s).congr_deriv (by ring)).hasDerivWithinAt
    conv_lhs =>
      rw [← hbij.image_eq,
        integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
          hderiv hbij.injOn]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
      fun s (hs : 0 < s) ↦ ?_
    rw [abs_of_pos (by positivity), smul_eq_mul,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
      show (1 / 2 : ℝ) - 1 / 2 - 1 = (-1 : ℝ) by ring,
      rpow_neg (sq_nonneg s), ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le, rpow_neg_one]
    field_simp [hs.ne']
  let G : ℝ × ℝ → ℝ := fun sv ↦ exp (-(sv.1 ^ 2 + 1) * (u + sv.2))
  have hG_meas :
      AEStronglyMeasurable G ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (by fun_prop : Continuous fun sv : ℝ × ℝ ↦
      exp (-(sv.1 ^ 2 + 1) * (u + sv.2))).aestronglyMeasurable
  have hinner_v : ∀ s : ℝ, 0 < s →
      ∫ v in Ioi (0 : ℝ), G (s, v) = (s ^ 2 + 1)⁻¹ * exp (-u * (s ^ 2 + 1)) := by
    intro s _
    have hgam := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 0) (b := s ^ 2 + 1)
      zero_lt_one (by norm_num) (by positivity)
    rw [show -((0 : ℝ) + 1) / 1 = -1 by norm_num, show ((0 : ℝ) + 1) / 1 = 1 by norm_num,
      Gamma_one, mul_one, rpow_neg_one] at hgam
    have hcongr : (∫ v in Ioi (0 : ℝ), G (s, v)) =
        exp (-u * (s ^ 2 + 1)) *
          ∫ v in Ioi (0 : ℝ), v ^ (0 : ℝ) * exp (-(s ^ 2 + 1) * v ^ (1 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      dsimp only [G]
      rw [rpow_zero, one_mul, rpow_one,
        show -(s ^ 2 + 1) * (u + v) = -u * (s ^ 2 + 1) + -(s ^ 2 + 1) * v by ring, exp_add]
    rw [hcongr, hgam, div_one, mul_one, mul_comm]
  have hinner_s : ∀ v : ℝ, 0 < v →
      ∫ s in Ioi (0 : ℝ), G (s, v) =
        Real.sqrt π / 2 * ((u + v) ^ (-(1 / 2 : ℝ)) * exp (-(u + v))) := by
    intro v hv
    have huv : 0 < u + v := by linarith
    have hgauss := integral_gaussian_Ioi (u + v)
    have hcongr : (∫ s in Ioi (0 : ℝ), G (s, v)) =
        exp (-(u + v)) * ∫ s in Ioi (0 : ℝ), exp (-(u + v) * s ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [G]
      rw [show -(s ^ 2 + 1) * (u + v) = -(u + v) + -(u + v) * s ^ 2 by ring, exp_add]
    rw [hcongr, hgauss, Real.sqrt_div pi_nonneg, Real.sqrt_eq_rpow (u + v),
      rpow_neg huv.le, div_eq_mul_inv]
    ring
  have houter_v : IntegrableOn (fun v : ℝ ↦ (u + v) ^ (-(1 / 2 : ℝ)) * exp (-(u + v))) (Ioi 0) := by
    have hdom : IntegrableOn
        (fun v : ℝ ↦ (u ^ (-(1 / 2 : ℝ)) * exp (-u)) * (v ^ (0 : ℝ) * exp (-1 * v ^ (1 : ℝ))))
        (Ioi 0) :=
      (_root_.integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0)
        (by norm_num) zero_lt_one one_pos).const_mul (u ^ (-(1 / 2 : ℝ)) * exp (-u))
    refine hdom.mono'
      (by fun_prop : Measurable fun v : ℝ ↦
        (u + v) ^ (-(1 / 2 : ℝ)) * exp (-(u + v))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [norm_of_nonneg (by positivity), rpow_zero, one_mul, rpow_one]
    have hpow : (u + v) ^ (-(1 / 2 : ℝ)) ≤ u ^ (-(1 / 2 : ℝ)) :=
      rpow_le_rpow_of_nonpos hu (by linarith) (by norm_num)
    have hexp : exp (-(u + v)) = exp (-u) * exp (-1 * v) := by
      rw [show -(u + v) = -u + -1 * v by ring, exp_add]
    rw [hexp]
    calc (u + v) ^ (-(1 / 2 : ℝ)) * (exp (-u) * exp (-1 * v))
        ≤ u ^ (-(1 / 2 : ℝ)) * (exp (-u) * exp (-1 * v)) := by gcongr
      _ = u ^ (-(1 / 2 : ℝ)) * exp (-u) * exp (-1 * v) := by ring
  have hG_int : Integrable G ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      exact MeasureTheory.IntegrableOn.congr_fun
        ((_root_.integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0)
          (by norm_num) zero_lt_one (by positivity : 0 < s ^ 2 + 1)).const_mul
          (exp (-u * (s ^ 2 + 1))))
        (fun v _ ↦ by
          dsimp only [G]
          rw [rpow_zero, one_mul, rpow_one,
            show -(s ^ 2 + 1) * (u + v) = -u * (s ^ 2 + 1) + -(s ^ 2 + 1) * v by ring, exp_add])
        measurableSet_Ioi
    · have hint_s : IntegrableOn (fun s : ℝ ↦ (s ^ 2 + 1)⁻¹ * exp (-u * (s ^ 2 + 1))) (Ioi 0) := by
        have hdom := (_root_.integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 0)
          (by norm_num) zero_lt_two hu).const_mul (exp (-u))
        refine hdom.mono'
          (by fun_prop : Measurable fun s : ℝ ↦
            (s ^ 2 + 1)⁻¹ * exp (-u * (s ^ 2 + 1))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
        rw [norm_of_nonneg (by positivity)]
        have hinv : (s ^ 2 + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have hexp : exp (-u * (s ^ 2 + 1)) = exp (-u) * exp (-u * s ^ 2) := by
          rw [show -u * (s ^ 2 + 1) = -u + -u * s ^ 2 by ring, exp_add]
        rw [hexp, rpow_zero, one_mul]
        simpa using mul_le_mul_of_nonneg_right hinv (by positivity)
      refine IntegrableOn.congr_fun hint_s (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
      rw [← hinner_v s hs]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      dsimp only [G]
      rw [Real.norm_of_nonneg (exp_pos _).le]
  have hfubini : (∫ s in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), G (s, v)) =
      ∫ v in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G (s, v) :=
    integral_integral_swap hG_int
  have herfc_int : (∫ v in Ioi (0 : ℝ), (u + v) ^ (-(1 / 2 : ℝ)) * exp (-(u + v))) =
      Real.sqrt π * TauCeti.Real.erfc (Real.sqrt u) := by
    have hbij : BijOn (fun w : ℝ ↦ w ^ 2 - u) (Ioi (Real.sqrt u)) (Ioi 0) := by
      refine ⟨fun w (hw : Real.sqrt u < w) ↦ ?_,
        fun w₁ (hw₁ : Real.sqrt u < w₁) w₂ (hw₂ : Real.sqrt u < w₂) h ↦ ?_,
        fun v (hv : 0 < v) ↦ ⟨Real.sqrt (u + v), ?_, ?_⟩⟩
      · have hsq : u < w ^ 2 := by
          have := mul_self_lt_mul_self (Real.sqrt_nonneg u) hw
          rwa [Real.mul_self_sqrt hu.le, ← sq] at this
        exact sub_pos.mpr hsq
      · have hw1_pos : 0 < w₁ := (Real.sqrt_nonneg u).trans_lt hw₁
        have hw2_pos : 0 < w₂ := (Real.sqrt_nonneg u).trans_lt hw₂
        nlinarith
      · exact Real.sqrt_lt_sqrt hu.le (by linarith)
      · dsimp only; rw [Real.sq_sqrt (by linarith)]; ring
    have hderiv : ∀ w ∈ Ioi (Real.sqrt u),
        HasDerivWithinAt (fun x : ℝ ↦ x ^ 2 - u) (2 * w) (Ioi (Real.sqrt u)) w :=
      fun w _ ↦ (((hasDerivAt_pow 2 w).sub_const u).congr_deriv (by ring)).hasDerivWithinAt
    rw [← hbij.image_eq,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hbij.injOn]
    have hcongr : (∫ w in Ioi (Real.sqrt u),
        |2 * w| • ((u + (w ^ 2 - u)) ^ (-(1 / 2 : ℝ)) * exp (-(u + (w ^ 2 - u))))) =
        2 * ∫ w in Ioi (Real.sqrt u), exp (-w ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : Real.sqrt u < w) ↦ ?_
      have hw_pos : 0 < w := (Real.sqrt_nonneg u).trans_lt hw
      rw [abs_of_pos (by positivity), smul_eq_mul, add_sub_cancel, rpow_neg (sq_nonneg w),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hw_pos.le]
      field_simp [hw_pos.ne']
    have htail : (∫ w in Ioi (Real.sqrt u), exp (-w ^ 2)) =
        Real.sqrt π / 2 * TauCeti.Real.erfc (Real.sqrt u) := by
      have hunion : Ioc (0 : ℝ) (Real.sqrt u) ∪ Ioi (Real.sqrt u) = Ioi 0 :=
        Ioc_union_Ioi_eq_Ioi (Real.sqrt_nonneg u)
      have hdisj : Disjoint (Ioc (0 : ℝ) (Real.sqrt u)) (Ioi (Real.sqrt u)) :=
        Ioc_disjoint_Ioi_same
      have hint_all : IntegrableOn (fun w : ℝ ↦ exp (-w ^ 2)) (Ioi 0) :=
        (_root_.integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 0)
          (by norm_num) zero_lt_two one_pos).congr_fun
          (fun w _ ↦ by simp) measurableSet_Ioi
      have hsplit := setIntegral_union hdisj measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self)
        (hint_all.mono_set (Ioi_subset_Ioi (Real.sqrt_nonneg u)))
      have hgauss1 : (∫ x in Ioi (0 : ℝ), exp (-x ^ 2)) = Real.sqrt π / 2 := by
        simpa using integral_gaussian_Ioi (1 : ℝ)
      rw [hunion, hgauss1, ← intervalIntegral.integral_of_le (Real.sqrt_nonneg u)] at hsplit
      rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_def]
      have hsqπ : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt pi_nonneg
      have hsq_ne : Real.sqrt π ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
      have h2_over : 2 / Real.sqrt π * (∫ x in (0 : ℝ)..Real.sqrt u, exp (-x ^ 2)) =
          1 - (∫ w in Ioi (Real.sqrt u), exp (-w ^ 2)) / (Real.sqrt π / 2) := by
        field_simp [hsq_ne]
        linarith [hsplit, hsqπ]
      rw [h2_over]
      field_simp [hsq_ne]
      ring
    rw [hcongr, htail]
    ring
  have hLHS_v : (∫ s in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), G (s, v)) =
      exp (-u) * ∫ s in Ioi (0 : ℝ), (s ^ 2 + 1)⁻¹ * exp (-u * s ^ 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ hinner_v s hs), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [show -u * (s ^ 2 + 1) = -u + -u * s ^ 2 by ring, exp_add]
    ring
  have hRHS_s : (∫ v in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G (s, v)) =
      Real.sqrt π / 2 * (Real.sqrt π * TauCeti.Real.erfc (Real.sqrt u)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun v hv ↦ hinner_s v hv), integral_const_mul,
      herfc_int]
  rw [hLHS_v, hRHS_s] at hfubini
  have hint_s : (∫ s in Ioi (0 : ℝ), (s ^ 2 + 1)⁻¹ * exp (-u * s ^ 2)) =
      exp u * (Real.sqrt π / 2 * (Real.sqrt π * TauCeti.Real.erfc (Real.sqrt u))) := by
    calc (∫ s in Ioi (0 : ℝ), (s ^ 2 + 1)⁻¹ * exp (-u * s ^ 2))
        = exp u * (exp (-u) * ∫ s in Ioi (0 : ℝ), (s ^ 2 + 1)⁻¹ * exp (-u * s ^ 2)) := by
          rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      _ = _ := by rw [hfubini]
  have hsq_ne : Real.sqrt π ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
  have hGamma_mul :
      Gamma (1 / 2) * tricomiPsi (1 / 2) (1 / 2) u =
        Real.sqrt π * (Real.sqrt π * exp u * TauCeti.Real.erfc (Real.sqrt u)) := by
    rw [tricomiPsi_def, Gamma_one_half_eq, h1, hsub, hint_s]
    field_simp [hsq_ne]
  rw [Gamma_one_half_eq] at hGamma_mul
  exact mul_left_cancel₀ hsq_ne hGamma_mul

/-! ### Laplace–Cosine Transform and Gegenbauer Trigonometric Integral -/

/-- **Laplace–cosine transform**: for `0 < ν`, `0 < α`, and `θ : ℝ`,
$\int_0^\infty x^{\nu - 1} e^{-\alpha x} \cos(\theta x)\,dx =
\Gamma(\nu) (\alpha^2 + \theta^2)^{-\nu/2} \cos(\nu \arctan(\theta / \alpha))$. -/
theorem integral_Ioi_rpow_mul_exp_neg_mul_cos {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (θ : ℝ) :
    ∫ x in Ioi (0 : ℝ), x ^ (ν - 1) * exp (-α * x) * cos (θ * x) =
      Gamma ν * (α ^ 2 + θ ^ 2) ^ (-(ν / 2)) * cos (ν * arctan (θ / α)) := by
  let z : ℂ := (α : ℂ) - (θ : ℂ) * Complex.I
  have hzre : 0 < z.re := by simpa [z] using hα
  have hint := Complex.integrableOn_exp_neg_mul_rpow hν hzre
  have hre_eq :
      (∫ x in Ioi (0 : ℝ),
        (Complex.exp (-(z * (x : ℂ))) * ((x ^ (ν - 1) : ℝ) : ℂ)).re) =
        ∫ x in Ioi (0 : ℝ), x ^ (ν - 1) * exp (-α * x) * cos (θ * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hexp : -(z * (x : ℂ)) = ((-α * x : ℝ) : ℂ) + ((θ * x : ℝ) : ℂ) * Complex.I := by
      dsimp [z]; push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im]
    ring
  have hre_int : (∫ x in Ioi (0 : ℝ),
      (Complex.exp (-(z * (x : ℂ))) * ((x ^ (ν - 1) : ℝ) : ℂ)).re) =
      (∫ x in Ioi (0 : ℝ), Complex.exp (-(z * (x : ℂ))) * ((x ^ (ν - 1) : ℝ) : ℂ)).re :=
    integral_re hint
  rw [← hre_eq, hre_int, Complex.integral_exp_neg_mul_rpow_eq hν hzre]
  have hnormSq : Complex.normSq z = α ^ 2 + θ ^ 2 := by
    rw [Complex.normSq_apply]; simp [z]; ring
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr (fun h ↦ by simp [h] at hzre)
  have hnorm_eq : ‖z‖ = Real.sqrt (α ^ 2 + θ ^ 2) := by
    rw [Complex.norm_def, hnormSq]
  have harg : Complex.arg z = arctan (-θ / α) := by
    have habs : |Complex.arg z| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hzre)
    have htan := Complex.tan_arg z
    have hdiv : z.im / z.re = -θ / α := by simp [z]
    rw [← hdiv, ← htan, arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2]
  have hlog :
      Complex.log z = ((Real.log ‖z‖ : ℝ) : ℂ) + ((arctan (-θ / α) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log, harg]
  have hcexp : Complex.exp (-(ν : ℂ) * Complex.log z) =
      ((‖z‖ ^ (-ν) : ℝ) : ℂ) * (Complex.cos ((ν * arctan (θ / α) : ℝ)) +
        Complex.sin ((ν * arctan (θ / α) : ℝ)) * Complex.I) := by
    rw [hlog, neg_mul, mul_add, neg_add_rev, Complex.exp_add, ← neg_mul]
    have h1 : Complex.exp (-((ν : ℂ) * ((Real.log ‖z‖ : ℝ) : ℂ))) = ((‖z‖ ^ (-ν) : ℝ) : ℂ) := by
      rw [rpow_def_of_pos hnorm_pos, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
      congr 1; ring
    have h2 : -(ν : ℂ) * (((arctan (-θ / α) : ℝ) : ℂ) * Complex.I) =
        ((ν * arctan (θ / α) : ℝ) : ℂ) * Complex.I := by
      rw [neg_div, arctan_neg]
      push_cast; ring
    rw [h1, h2, Complex.exp_ofReal_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm]
  rw [hcexp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]
  have hpow : ‖z‖ ^ (-ν) = (α ^ 2 + θ ^ 2) ^ (-(ν / 2)) := by
    rw [hnorm_eq, Real.sqrt_eq_rpow, ← rpow_mul (by positivity)]
    congr 1; ring
  rw [hpow]
  ring

private lemma cos_sub_cos_eq_two_mul_sin_sq_sub {κ ε : ℝ} :
    cos κ - cos ε = 2 * (sin (ε / 2) ^ 2 - sin (κ / 2) ^ 2) := by
  have h1 : cos κ = 1 - 2 * sin (κ / 2) ^ 2 := by
    have := cos_two_mul (κ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this
    linarith [sin_sq_add_cos_sq (κ / 2)]
  have h2 : cos ε = 1 - 2 * sin (ε / 2) ^ 2 := by
    have := cos_two_mul (ε / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this
    linarith [sin_sq_add_cos_sq (ε / 2)]
  linarith

private lemma hasDerivAt_gegenbauer_one {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < π)
    {κ : ℝ} (hκ : κ ∈ Ico (0 : ℝ) ε) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt 2 * arcsin (sin (x / 2) / sin (ε / 2)))
      ((cos κ - cos ε) ^ ((1 : ℝ) / 2 - 1) * cos ((1 : ℝ) / 2 * κ)) κ := by
  have hs_pos : 0 < sin (ε / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hlt_s : sin (κ / 2) < sin (ε / 2) :=
    strictMonoOn_sin ⟨by linarith [hκ.1, Real.pi_pos], by linarith [hκ.2, hεπ]⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith [hκ.2])
  have hlt1 : sin (κ / 2) / sin (ε / 2) < 1 := (div_lt_one hs_pos).mpr hlt_s
  have hnn_s : 0 ≤ sin (κ / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hκ.1]) (by linarith [hκ.2, hεπ])
  have hgt1 : -1 < sin (κ / 2) / sin (ε / 2) := by
    linarith [div_nonneg hnn_s hs_pos.le]
  have hsin_d : HasDerivAt (fun x : ℝ ↦ sin (x / 2) / sin (ε / 2))
      (cos (κ / 2) / (2 * sin (ε / 2))) κ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) κ := (hasDerivAt_id κ).div_const 2
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_sin (κ / 2)).comp κ h1).div_const (sin (ε / 2))
  have harcsin := (hasDerivAt_arcsin hgt1.ne' hlt1.ne).comp κ hsin_d |>.const_mul (Real.sqrt 2)
  refine harcsin.congr_deriv ?_
  have hsub_pos : 0 < sin (ε / 2) ^ 2 - sin (κ / 2) ^ 2 := by nlinarith
  have hcos_sub : 0 < cos κ - cos ε := by rw [cos_sub_cos_eq_two_mul_sin_sq_sub]; positivity
  have hsq_eq : Real.sqrt (1 - (sin (κ / 2) / sin (ε / 2)) ^ 2) * sin (ε / 2) =
      Real.sqrt (sin (ε / 2) ^ 2 - sin (κ / 2) ^ 2) := by
    have h1 : 1 - (sin (κ / 2) / sin (ε / 2)) ^ 2 =
        (sin (ε / 2) ^ 2 - sin (κ / 2) ^ 2) / sin (ε / 2) ^ 2 := by
      field_simp [hs_pos.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hs_pos.le,
      div_mul_cancel₀ _ hs_pos.ne']
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring, rpow_neg hcos_sub.le, ← Real.sqrt_eq_rpow,
    cos_sub_cos_eq_two_mul_sin_sq_sub, Real.sqrt_mul zero_le_two,
    show (1 : ℝ) / 2 * κ = κ / 2 by ring]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : Real.sqrt (sin (ε / 2) ^ 2 - sin (κ / 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hsub_pos).ne'
  have hs2 : Real.sqrt (1 - (sin (κ / 2) / sin (ε / 2)) ^ 2) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hsq_eq; exact hs1 hsq_eq.symm
  calc Real.sqrt 2 * (1 / Real.sqrt (1 - (sin (κ / 2) / sin (ε / 2)) ^ 2) *
          (cos (κ / 2) / (2 * sin (ε / 2))))
      = (Real.sqrt 2 * cos (κ / 2)) /
          (2 * (Real.sqrt (1 - (sin (κ / 2) / sin (ε / 2)) ^ 2) * sin (ε / 2))) := by ring
    _ = (Real.sqrt 2 * cos (κ / 2)) /
          ((Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (sin (ε / 2) ^ 2 - sin (κ / 2) ^ 2)) := by
        rw [hsq_eq, hsq2]
    _ = (Real.sqrt 2 * Real.sqrt (sin (ε / 2) ^ 2 - sin (κ / 2) ^ 2))⁻¹ * cos (κ / 2) := by
        field_simp [hs1, (Real.sqrt_pos.mpr zero_lt_two).ne']

private lemma integral_gegenbauer_cos_one {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < π) :
    (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ ((1 : ℝ) / 2 - 1) * cos ((1 : ℝ) / 2 * κ)) =
      Real.sqrt π * Gamma ((1 : ℝ) / 2) / (2 ^ ((1 : ℝ) / 2) * Gamma (((1 : ℝ) + 1) / 2)) *
        sin ε ^ (1 - 1) := by
  have hs_pos : 0 < sin (ε / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let F : ℝ → ℝ := fun κ ↦ Real.sqrt 2 * arcsin (sin (κ / 2) / sin (ε / 2))
  have hcont : ContinuousOn F (Icc 0 ε) := by
    refine continuousOn_const.mul (continuous_arcsin.comp_continuousOn ?_)
    exact ((continuous_sin.comp (continuous_id.div_const 2)).div_const (sin (ε / 2))).continuousOn
  have hnonneg : ∀ κ ∈ Ioo (min 0 ε) (max 0 ε),
      0 ≤ (cos κ - cos ε) ^ ((1 : ℝ) / 2 - 1) * cos ((1 : ℝ) / 2 * κ) := by
    intro κ hκ
    have hκ' : κ ∈ Ioo 0 ε := by simpa [min_eq_left hε0.le, max_eq_right hε0.le] using hκ
    have hcos_sub : 0 < cos κ - cos ε :=
      sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hκ'.1.le hεπ.le hκ'.2)
    have hcos_pos : 0 ≤ cos ((1 : ℝ) / 2 * κ) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hκ'.1, Real.pi_pos], by linarith [hκ'.2, hεπ]⟩
    positivity
  have hderiv_Ioo : ∀ κ ∈ Ioo (0 : ℝ) ε,
      HasDerivAt F ((cos κ - cos ε) ^ ((1 : ℝ) / 2 - 1) * cos ((1 : ℝ) / 2 * κ)) κ :=
    fun κ hκ ↦ hasDerivAt_gegenbauer_one hε0 hεπ ⟨hκ.1.le, hκ.2⟩
  have hcont_uIcc : ContinuousOn F [[0, ε]] := by rwa [Set.uIcc_of_le hε0.le]
  have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont_uIcc
    (fun κ hκ ↦ hderiv_Ioo κ (by simpa [min_eq_left hε0.le, max_eq_right hε0.le] using hκ)) hnonneg
  have ht0 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hε0]
    exact (hcont.continuousWithinAt ⟨le_rfl, hε0.le⟩).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have htε : Tendsto F (𝓝[<] ε) (𝓝 (F ε)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hε0]
    exact (hcont.continuousWithinAt ⟨hε0.le, le_rfl⟩).mono_left
      (nhdsWithin_mono ε Ioo_subset_Icc_self)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hε0 hderiv_Ioo hint ht0 htε]
  have hF0 : F 0 = 0 := by simp [F]
  have hFε : F ε = Real.sqrt 2 * (π / 2) := by
    simp [F, div_self hs_pos.ne']
  rw [hFε, hF0, sub_zero, Gamma_one_half_eq, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Gamma_one,
    mul_one, ← Real.sqrt_eq_rpow, pow_zero, mul_one]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsqπ : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt pi_nonneg
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  nlinarith [hsq2, hsqπ]

private lemma intervalIntegrable_gegenbauer_general {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < π)
    (n : ℕ) (hn : 1 ≤ n) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 ε)) :
    IntervalIntegrable (fun κ : ℝ ↦ (cos κ - cos ε) ^ ((n : ℝ) / 2 - 1) * g κ) volume 0 ε := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hcos_half_pos : 0 < cos (ε / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    let F : ℝ → ℝ := fun κ ↦ Real.sqrt 2 * arcsin (sin (κ / 2) / sin (ε / 2))
    have hcont : ContinuousOn F [[0, ε]] := by
      rw [Set.uIcc_of_le hε0.le]
      exact continuousOn_const.mul (continuous_arcsin.comp_continuousOn
        (((continuous_sin.comp (continuous_id.div_const 2)).div_const _).continuousOn))
    have hnonneg : ∀ κ ∈ Ioo (min 0 ε) (max 0 ε),
        0 ≤ (cos κ - cos ε) ^ ((1 : ℝ) / 2 - 1) * cos ((1 : ℝ) / 2 * κ) := by
      intro κ hκ
      have hκ' : κ ∈ Ioo 0 ε := by simpa [min_eq_left hε0.le, max_eq_right hε0.le] using hκ
      have hcos_sub : 0 < cos κ - cos ε :=
        sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hκ'.1.le hεπ.le hκ'.2)
      have hcos_pos : 0 ≤ cos ((1 : ℝ) / 2 * κ) :=
        cos_nonneg_of_mem_Icc ⟨by linarith [hκ'.1, Real.pi_pos], by linarith [hκ'.2, hεπ]⟩
      positivity
    have hf1_int : IntervalIntegrable
        (fun κ : ℝ ↦ (cos κ - cos ε) ^ ((1 : ℝ) / 2 - 1) * cos ((1 : ℝ) / 2 * κ)) volume 0 ε :=
      intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont
        (fun κ hκ ↦ by
          have hκ' : κ ∈ Ioo 0 ε := by simpa [min_eq_left hε0.le, max_eq_right hε0.le] using hκ
          exact hasDerivAt_gegenbauer_one hε0 hεπ ⟨hκ'.1.le, hκ'.2⟩) hnonneg
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    let C : ℝ := max M 0 / cos (ε / 2)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε0.le] at hf1_int ⊢
    rw [Nat.cast_one]
    have hmeas : AEStronglyMeasurable
        (fun κ : ℝ ↦ (cos κ - cos ε) ^ ((1 : ℝ) / 2 - 1) * g κ)
        (volume.restrict (Ioc 0 ε)) := by
      refine AEStronglyMeasurable.mul ?_
        ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      exact (((continuous_cos.sub continuous_const).measurable).pow_const _).aestronglyMeasurable
    refine (hf1_int.const_mul C).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with κ hκ
    by_cases hκε : κ = ε
    · subst hκε
      rw [sub_self, show ((1 : ℝ) / 2 - 1) = -(1 / 2 : ℝ) by ring,
        Real.zero_rpow (by norm_num)]
      simp
    · have hlt : κ < ε := lt_of_le_of_ne hκ.2 hκε
      have hcos_sub : 0 < cos κ - cos ε :=
        sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hκ.1.le hεπ.le hlt)
      have hcos_ge : cos (ε / 2) ≤ cos ((1 : ℝ) / 2 * κ) := by
        rw [show (1 : ℝ) / 2 * κ = κ / 2 by ring]
        exact cos_le_cos_of_nonneg_of_le_pi (by linarith [hκ.1]) (by linarith) (by linarith)
      have hg_le : ‖g κ‖ ≤ max M 0 := (hM κ ⟨hκ.1.le, hκ.2⟩).trans (le_max_left M 0)
      rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg hcos_sub.le _)]
      have h1 : ‖g κ‖ ≤ C * cos ((1 : ℝ) / 2 * κ) := by
        calc ‖g κ‖ ≤ max M 0 := hg_le
          _ = C * cos (ε / 2) := by dsimp [C]; field_simp [hcos_half_pos.ne']
          _ ≤ C * cos ((1 : ℝ) / 2 * κ) :=
            mul_le_mul_of_nonneg_left hcos_ge (div_nonneg (le_max_right M 0) hcos_half_pos.le)
      calc (cos κ - cos ε) ^ ((1 : ℝ) / 2 - 1) * ‖g κ‖
          ≤ (cos κ - cos ε) ^ ((1 : ℝ) / 2 - 1) * (C * cos ((1 : ℝ) / 2 * κ)) :=
            mul_le_mul_of_nonneg_left h1 (rpow_nonneg hcos_sub.le _)
        _ = C * ((cos κ - cos ε) ^ ((1 : ℝ) / 2 - 1) * cos ((1 : ℝ) / 2 * κ)) := by ring
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ (hg.mono (by
      rw [Set.uIcc_of_le hε0.le])))
    refine (continuous_cos.sub continuous_const).continuousOn.rpow_const fun _ _ ↦ ?_
    right
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith

private lemma integral_gegenbauer_cos_two {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < π) :
    (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ ((2 : ℝ) / 2 - 1) * cos ((2 : ℝ) / 2 * κ)) =
      Real.sqrt π * Gamma ((2 : ℝ) / 2) / (2 ^ ((2 : ℝ) / 2) * Gamma (((2 : ℝ) + 1) / 2)) *
        sin ε ^ (2 - 1) := by
  have hcongr : (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ ((2 : ℝ) / 2 - 1) * cos ((2 : ℝ) / 2 * κ)) =
      ∫ κ in (0 : ℝ)..ε, cos κ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show volume {κ : ℝ | ¬ (κ ≠ ε)} = 0 by simp)] with κ hκ hmem
    rw [Set.uIoc_of_le hε0.le] at hmem
    have hpos : 0 < cos κ - cos ε :=
      sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hmem.1.le hεπ.le (lt_of_le_of_ne hmem.2 hκ))
    rw [show (2 : ℝ) / 2 - 1 = 0 by norm_num, rpow_zero, one_mul,
      show (2 : ℝ) / 2 * κ = κ by ring]
  rw [hcongr, integral_cos, sin_zero, sub_zero, show (2 : ℝ) / 2 = 1 by norm_num, Gamma_one,
    rpow_one, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Gamma_one_half_eq, pow_one]
  field_simp [Real.sqrt_ne_zero'.mpr pi_pos]

private lemma integral_gegenbauer_cos_step {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < π)
    (n : ℕ) (hn : 1 ≤ n) :
    2 * ((n : ℝ) + 1) *
      (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (((n + 2 : ℕ) : ℝ) / 2 - 1) *
        cos (((n + 2 : ℕ) : ℝ) / 2 * κ)) =
      (n : ℝ) * sin ε ^ 2 *
        (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ ((n : ℝ) / 2 - 1) * cos ((n : ℝ) / 2 * κ)) := by
  let m : ℝ := (n : ℝ) / 2
  have hm_pos : 0 < m := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [m]; linarith
  have hint : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 ε) →
      IntervalIntegrable (fun κ : ℝ ↦ (cos κ - cos ε) ^ (m - 1) * g κ) volume 0 ε :=
    intervalIntegrable_gegenbauer_general hε0 hεπ n hn
  have hae_Ioo : ∀ᵐ κ ∂volume, κ ∈ Ι (0 : ℝ) ε → κ ∈ Ioo (0 : ℝ) ε := by
    rw [Set.uIoc_of_le hε0.le]
    filter_upwards [ae_iff.mpr (show volume {κ : ℝ | ¬ (κ ≠ ε)} = 0 by simp)] with κ hκ hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hκ⟩
  let I_n : ℝ := ∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) * cos (m * κ)
  let J_n : ℝ := ∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) * cos ((m + 1) * κ)
  let I_next : ℝ :=
    ∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (((n + 2 : ℕ) : ℝ) / 2 - 1) *
      cos (((n + 2 : ℕ) : ℝ) / 2 * κ)
  have hI_next_eq : I_next =
      ∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) * ((cos κ - cos ε) * cos ((m + 1) * κ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_Ioo] with κ hκ hmem
    obtain ⟨h0, hε⟩ := hκ hmem
    have hpos : 0 < cos κ - cos ε := sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi h0.le hεπ.le hε)
    have hexp : (((n + 2 : ℕ) : ℝ) / 2 - 1) = (m - 1) + 1 := by dsimp [m]; push_cast; ring
    have harg : (((n + 2 : ℕ) : ℝ) / 2 * κ) = (m + 1) * κ := by dsimp [m]; push_cast; ring
    rw [hexp, harg, rpow_add hpos, rpow_one]
    ring
  have hftc : ∀ k : ℝ,
      (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) *
        (-m * sin κ * sin (k * κ) + k * (cos κ - cos ε) * cos (k * κ))) = 0 := by
    intro k
    let F : ℝ → ℝ := fun κ ↦ (cos κ - cos ε) ^ m * sin (k * κ)
    let f : ℝ → ℝ := fun κ ↦ (cos κ - cos ε) ^ (m - 1) *
      (-m * sin κ * sin (k * κ) + k * (cos κ - cos ε) * cos (k * κ))
    have hcont : ContinuousOn F (Icc 0 ε) := by
      refine ContinuousOn.mul ?_
        (continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      exact (continuous_cos.sub continuous_const).continuousOn.rpow_const fun _ _ ↦ Or.inr hm_pos.le
    have hderiv : ∀ κ ∈ Ioo (0 : ℝ) ε, HasDerivAt F (f κ) κ := by
      intro κ hκ
      have hpos : 0 < cos κ - cos ε :=
        sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hκ.1.le hεπ.le hκ.2)
      have hd1 : HasDerivAt (fun x : ℝ ↦ (cos x - cos ε) ^ m)
          (m * (cos κ - cos ε) ^ (m - 1) * (-sin κ)) κ :=
        (((hasDerivAt_cos κ).sub_const (cos ε)).rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ sin (k * x)) (cos (k * κ) * k) κ := by
        have hlin : HasDerivAt (fun x : ℝ ↦ k * x) k κ := by
          simpa using (hasDerivAt_id κ).const_mul k
        exact HasDerivAt.comp κ (hasDerivAt_sin (k * κ)) hlin
      refine (hd1.mul hd2).congr_deriv ?_
      have hpow : (cos κ - cos ε) ^ m = (cos κ - cos ε) ^ (m - 1) * (cos κ - cos ε) := by
        calc (cos κ - cos ε) ^ m = (cos κ - cos ε) ^ ((m - 1) + 1) := by ring_nf
          _ = (cos κ - cos ε) ^ (m - 1) * (cos κ - cos ε) ^ (1 : ℝ) := rpow_add hpos _ _
          _ = (cos κ - cos ε) ^ (m - 1) * (cos κ - cos ε) := by rw [rpow_one]
      dsimp only [f]
      rw [hpow]
      ring
    have hf_int : IntervalIntegrable f volume 0 ε :=
      hint _ (by fun_prop : Continuous fun κ : ℝ ↦
        -m * sin κ * sin (k * κ) + k * (cos κ - cos ε) * cos (k * κ)).continuousOn
    have ht0 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hε0]
      exact (hcont.continuousWithinAt ⟨le_rfl, hε0.le⟩).mono_left
        (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have htε : Tendsto F (𝓝[<] ε) (𝓝 (F ε)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hε0]
      exact (hcont.continuousWithinAt ⟨hε0.le, le_rfl⟩).mono_left
        (nhdsWithin_mono ε Ioo_subset_Icc_self)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hε0 hderiv hf_int ht0 htε]
    dsimp only [F]
    rw [sub_self, zero_rpow hm_pos.ne', zero_mul, mul_zero, sin_zero, mul_zero, sub_self]
  have hid1 : J_n = cos ε * I_n := by
    have h0 := hftc m
    have hrew : (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) *
        (-m * sin κ * sin (m * κ) + m * (cos κ - cos ε) * cos (m * κ))) =
        m * (J_n - cos ε * I_n) := by
      have h2 := hint (fun κ ↦ cos (m * κ)) (by fun_prop : Continuous _).continuousOn
      have h3 := hint (fun κ ↦ cos ((m + 1) * κ)) (by fun_prop : Continuous _).continuousOn
      have hcongr : (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) *
          (-m * sin κ * sin (m * κ) + m * (cos κ - cos ε) * cos (m * κ))) =
          m * ((∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) * cos ((m + 1) * κ)) -
            cos ε * (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) * cos (m * κ))) := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub h3 (h2.const_mul _),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun κ _ ↦ ?_
        have htrig : -m * sin κ * sin (m * κ) =
            -m * (cos (m * κ) * cos κ - cos ((m + 1) * κ)) := by
          have : sin κ * sin (m * κ) = cos (m * κ) * cos κ - cos ((m + 1) * κ) := by
            rw [show (m + 1) * κ = m * κ + κ by ring, cos_add]; ring
          linear_combination -m * this
        rw [htrig]; ring
      rw [hcongr]
    rw [hrew, mul_eq_zero] at h0
    rcases h0 with hm0 | hdiff
    · exact absurd hm0 hm_pos.ne'
    · linarith
  have hid2 : (2 * m + 1) * I_next = m * (I_n - cos ε * J_n) := by
    have h0 := hftc (m + 1)
    have h1 := hint (fun κ ↦ (cos κ - cos ε) * cos ((m + 1) * κ))
      (by fun_prop : Continuous _).continuousOn
    have h2 := hint (fun κ ↦ cos (m * κ)) (by fun_prop : Continuous _).continuousOn
    have h3 := hint (fun κ ↦ cos ((m + 1) * κ)) (by fun_prop : Continuous _).continuousOn
    have hcongr : (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) *
        (-m * sin κ * sin ((m + 1) * κ) + (m + 1) * (cos κ - cos ε) * cos ((m + 1) * κ))) =
        (2 * m + 1) * (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) *
          ((cos κ - cos ε) * cos ((m + 1) * κ))) -
        m * ((∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) * cos (m * κ)) -
          cos ε * (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (m - 1) * cos ((m + 1) * κ))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub h2 (h3.const_mul _),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun κ _ ↦ ?_
        have htrig : -m * sin κ * sin ((m + 1) * κ) =
            -m * (cos (m * κ) - cos ((m + 1) * κ) * cos κ) := by
          have hcos : sin κ * sin ((m + 1) * κ) = cos (m * κ) - cos ((m + 1) * κ) * cos κ := by
            have : m * κ = (m + 1) * κ - κ := by ring
            rw [this, cos_sub]; ring
          linear_combination -m * hcos
        rw [htrig]; ring
      · exact h1.const_mul _
      · exact (h2.sub (h3.const_mul _)).const_mul _
    rw [hcongr, ← hI_next_eq] at h0
    linarith
  have hsin2 : 1 - cos ε ^ 2 = sin ε ^ 2 := by linarith [sin_sq_add_cos_sq ε]
  rw [hid1] at hid2
  have hm2 : 2 * m = (n : ℝ) := by dsimp [m]; ring
  calc 2 * ((n : ℝ) + 1) *
        (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ (((n + 2 : ℕ) : ℝ) / 2 - 1) *
          cos (((n + 2 : ℕ) : ℝ) / 2 * κ))
      = 2 * ((2 * m + 1) * I_next) := by
        dsimp only [I_next]; rw [← hm2]; ring
    _ = 2 * (m * (I_n - cos ε * (cos ε * I_n))) := by
        rw [hid2]
    _ = (2 * m) * (1 - cos ε ^ 2) * I_n := by ring
    _ = (n : ℝ) * sin ε ^ 2 *
          (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ ((n : ℝ) / 2 - 1) * cos ((n : ℝ) / 2 * κ)) := by
        rw [hm2, hsin2]

/-- **Gegenbauer trigonometric integral**: for `1 ≤ n` and `0 < ε < π`,
$\int_0^\varepsilon (\cos \kappa - \cos \varepsilon)^{n/2 - 1} \cos(n \kappa / 2)\,d\kappa =
\frac{\sqrt{\pi}\,\Gamma(n/2)}{2^{n/2}\Gamma((n+1)/2)} (\sin \varepsilon)^{n - 1}$. -/
theorem integral_gegenbauer_cos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < π) :
    (∫ κ in (0 : ℝ)..ε, (cos κ - cos ε) ^ ((n : ℝ) / 2 - 1) * cos ((n : ℝ) / 2 * κ)) =
      Real.sqrt π * Gamma ((n : ℝ) / 2) / (2 ^ ((n : ℝ) / 2) * Gamma (((n : ℝ) + 1) / 2)) *
        sin ε ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simpa only [Nat.cast_one] using integral_gegenbauer_cos_one hε0 hεπ
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
    · simpa only [Nat.cast_ofNat] using integral_gegenbauer_cos_two hε0 hεπ
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hk : 1 ≤ k := by omega
    have hstep := integral_gegenbauer_cos_step hε0 hεπ k hk
    have hih := ih k (by omega) hk
    have hcoeff_ne : 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [hih] at hstep
    have hΓ1 : Gamma (((k + 2 : ℕ) : ℝ) / 2) = ((k : ℝ) / 2) * Gamma ((k : ℝ) / 2) := by
      rw [show (((k + 2 : ℕ) : ℝ) / 2) = (k : ℝ) / 2 + 1 by push_cast; ring,
        Gamma_add_one (by positivity)]
    have hΓ2 : Gamma ((((k + 2 : ℕ) : ℝ) + 1) / 2) =
        (((k : ℝ) + 1) / 2) * Gamma (((k : ℝ) + 1) / 2) := by
      rw [show ((((k + 2 : ℕ) : ℝ) + 1) / 2) = ((k : ℝ) + 1) / 2 + 1 by push_cast; ring,
        Gamma_add_one (by positivity)]
    have hpow2 : (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) = 2 * (2 : ℝ) ^ ((k : ℝ) / 2) := by
      rw [show (((k + 2 : ℕ) : ℝ) / 2) = (k : ℝ) / 2 + 1 by push_cast; ring,
        rpow_add zero_lt_two, rpow_one, mul_comm]
    have hpow_sin : sin ε ^ (k + 2 - 1) = sin ε ^ 2 * sin ε ^ (k - 1) := by
      rw [show k + 2 - 1 = 2 + (k - 1) by omega, pow_add]
    rw [hΓ1, hΓ2, hpow2, hpow_sin]
    have hΓ2_ne : Gamma (((k : ℝ) + 1) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have h2_ne : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos zero_lt_two _).ne'
    apply mul_left_cancel₀ hcoeff_ne
    rw [hstep]
    field_simp [hΓ2_ne, h2_ne]

end Real
