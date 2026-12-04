/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import PaperLib.Analysis.SpecialFunctions.FoxH.Moments
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Large-Argument Incomplete Gamma Asymptotics and Alternating Binomial--Beta Identity

This module establishes the exponential tail decay and half-line Mellin transform of
`Real.upperIncompleteGamma`, derives the exact tail decomposition and large-argument little-$o$
asymptotics as $A D^\alpha \to \infty$ for power-weighted lower incomplete Gamma moments, proves
the alternating binomial--Beta identity via Euler's Beta integral, and records concrete special
values and boundary checks.

## Main results

* `Real.exists_upperIncompleteGamma_le_mul_exp_neg_half`,
  `Real.tendsto_rpow_mul_upperIncompleteGamma_atTop`: exponential and superpolynomial tail decay
  of $\Gamma(a, u)$ as $u \to \infty$.
* `Real.integrableOn_upperIncompleteGamma_mul_rpow_Ioi`,
  `Real.integral_Ioi_upperIncompleteGamma_mul_rpow`: half-line Mellin transform
  $\int_0^\infty \Gamma(a, u)\,u^{p - 1}\,du = \Gamma(a + p) / p$.
* `Real.integral_Ioc_zero_one_upperIncompleteGamma_mul_rpow`,
  `Real.integral_lowerIncompleteGamma_mul_rpow_tail_eq`,
  `Real.isLittleO_integral_lowerIncompleteGamma_mul_rpow_atTop`,
  `Real.isLittleO_integral_lowerIncompleteGamma_mul_rpow_large_A`: exact tail formula and
  large-argument asymptotic expansion as $A D^\alpha \to \infty$.
* `Real.sum_neg_one_pow_choose_div_eq`: alternating binomial--Beta identity
  $\binom{K}{k} \sum_{j = 0}^{K - k} (-1)^j \binom{K - k}{j} \frac{k}{k + j} = 1$.
* `Real.integral_lowerIncompleteGamma_one_one_eq`, `Real.sum_neg_one_pow_choose_div_three_two`,
  `Real.sum_neg_one_pow_choose_div_zero_ne`: closed-form evaluation and boundary-sharpness checks.

## References

* C. Fox, *The $G$ and $H$ functions as symmetrical Fourier kernels*, Trans. Amer. Math. Soc.
  **98** (1961), no. 3, 395–429, doi:10.1090/s0002-9947-1961-0131578-3.
* E. M. Wright, *The asymptotic expansion of the generalized hypergeometric function*, Proc.
  London Math. Soc. **s2-46** (1940), 389–408, doi:10.1112/plms/s2-46.1.389.
* R. Beals and J. Szmigielski, *Meijer $G$-functions: a gentle introduction*, Notices Amer.
  Math. Soc. **60** (2013), no. 6, 866–874, doi:10.1090/noti1016.
* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, Cambridge, 2001, doi:10.1017/cbo9780511546662.
* A. M. Mathai, R. K. Saxena, and H. J. Haubold, *The $H$-Function: Theory and Applications*,
  Springer, New York, 2009, doi:10.1007/978-1-4419-0916-9.

## Tags

incomplete gamma, Mellin transform, asymptotic expansion, binomial identity, Beta integral, Fox H
-/

public section

noncomputable section

open Real Filter MeasureTheory Set Asymptotics
open scoped Topology Interval

namespace Real

/-! ### Large-argument asymptotics ($y = A D^\alpha \to \infty$) -/

private lemma rpow_mul_exp_neg_nonneg {a t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t ^ (a - 1) * Real.exp (-t) :=
  mul_nonneg (rpow_nonneg ht _) (exp_nonneg _)

/-- Exponential tail decay of `Real.upperIncompleteGamma`: for every `a : ℝ`, there exists
`C > 0` such that `upperIncompleteGamma a u ≤ C * Real.exp (-u / 2)` for all `1 ≤ u`. -/
theorem exists_upperIncompleteGamma_le_mul_exp_neg_half (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u → upperIncompleteGamma a u ≤ C * Real.exp (-u / 2) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (a - 1) * Real.exp (-(1 / 2 * t))
  have hint : IntegrableOn g (Ioi 1) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num) zero_lt_one
  let C : ℝ := ∫ t in Ioi (1 : ℝ), g t
  -- Step 1: Positivity of the reference tail integral `C`.
  have hC : 0 < C := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      exact mul_nonneg (rpow_nonneg (zero_lt_one.trans ht).le _) (exp_nonneg _)
    · have hsup : Function.support g ∩ Ioi 1 = Ioi 1 :=
        Set.ext fun t ↦ ⟨fun h ↦ h.2, fun h ↦
          ⟨(mul_pos (rpow_pos_of_pos (zero_lt_one.trans h) _) (exp_pos _)).ne', h⟩⟩
      rw [hsup, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  -- Step 2: Factor out `Real.exp (-u / 2)` from `e^{-t}` on `(u, ∞)` and compare with `C`.
  rw [upperIncompleteGamma_eq_integral (zero_le_one.trans hu)]
  have hint_u : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) (Ioi u) := by
    simpa only [one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one (zero_lt_one.trans_le hu)
  have hmono1 : ∫ t in Ioi u, t ^ (a - 1) * Real.exp (-t) ≤
      ∫ t in Ioi u, Real.exp (-u / 2) * g t := by
    refine setIntegral_mono_on hint_u ((hint.mono_set (Ioi_subset_Ioi hu)).const_mul _)
      measurableSet_Ioi fun t (ht : u < t) ↦ ?_
    have hexp : Real.exp (-t) ≤ Real.exp (-u / 2) * Real.exp (-(1 / 2 * t)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc t ^ (a - 1) * Real.exp (-t)
        ≤ t ^ (a - 1) * (Real.exp (-u / 2) * Real.exp (-(1 / 2 * t))) :=
          mul_le_mul_of_nonneg_left hexp (rpow_nonneg (zero_lt_one.trans (hu.trans_lt ht)).le _)
      _ = Real.exp (-u / 2) * g t := by dsimp only [g]; ring
  have hmono2 : ∫ t in Ioi u, g t ≤ C :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (rpow_nonneg (zero_lt_one.trans ht).le _) (exp_nonneg _))
      (Ioi_subset_Ioi hu).eventuallySubset
  rw [integral_const_mul] at hmono1
  calc ∫ t in Ioi u, t ^ (a - 1) * Real.exp (-t)
      ≤ Real.exp (-u / 2) * ∫ t in Ioi u, g t := hmono1
    _ ≤ Real.exp (-u / 2) * C := mul_le_mul_of_nonneg_left hmono2 (exp_nonneg _)
    _ = C * Real.exp (-u / 2) := mul_comm _ _

/-- Superpolynomial decay of `Real.upperIncompleteGamma`: for every `a p : ℝ`,
`u ^ p * upperIncompleteGamma a u → 0` as `u → ∞`. -/
theorem tendsto_rpow_mul_upperIncompleteGamma_atTop (a p : ℝ) :
    Tendsto (fun u : ℝ ↦ u ^ p * upperIncompleteGamma a u) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_upperIncompleteGamma_le_mul_exp_neg_half a
  have hlim : Tendsto (fun u : ℝ ↦ C * (u ^ p * Real.exp (-(1 / 2) * u))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (1 / 2) (by norm_num)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact mul_nonneg (rpow_nonneg (zero_le_one.trans hu) _) (upperIncompleteGamma_nonneg a u)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    calc u ^ p * upperIncompleteGamma a u
        ≤ u ^ p * (C * Real.exp (-u / 2)) :=
          mul_le_mul_of_nonneg_left (hC u hu) (rpow_nonneg (zero_le_one.trans hu) _)
      _ = C * (u ^ p * Real.exp (-(1 / 2) * u)) := by
          rw [show -u / 2 = -(1 / 2) * u by ring]; ring

private def tonelliKernel (a p : ℝ) (q : ℝ × ℝ) : ℝ :=
  if 0 < q.1 ∧ q.1 < q.2 then q.1 ^ (p - 1) * (q.2 ^ (a - 1) * Real.exp (-q.2)) else 0

private lemma tonelliKernel_nonneg (a p : ℝ) (q : ℝ × ℝ) : 0 ≤ tonelliKernel a p q := by
  dsimp only [tonelliKernel]
  split_ifs with h
  · exact mul_nonneg (rpow_nonneg h.1.le _) (rpow_mul_exp_neg_nonneg (h.1.trans h.2).le)
  · exact le_rfl

private lemma tonelliKernel_eq_zero_of_nonpos_snd {a p u t : ℝ} (ht : t ≤ 0) :
    tonelliKernel a p (u, t) = 0 :=
  ite_eq_right_iff.2 fun h ↦ False.elim (by linarith)

private lemma tonelliKernel_eq_zero_of_nonpos_fst {a p u t : ℝ} (hu : u ≤ 0) :
    tonelliKernel a p (u, t) = 0 :=
  ite_eq_right_iff.2 fun h ↦ False.elim (by linarith)

private lemma tonelliKernel_snd_eq_indicator {a p t : ℝ} :
    (fun u : ℝ ↦ tonelliKernel a p (u, t)) =
      (Ioo (0 : ℝ) t).indicator (fun u : ℝ ↦ u ^ (p - 1) * (t ^ (a - 1) * Real.exp (-t))) := by
  ext u
  dsimp only [tonelliKernel]
  by_cases hu : 0 < u ∧ u < t
  · rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hu)), indicator_of_mem hu]
  · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hu h)), indicator_of_notMem hu]

private lemma indicator_upperIncompleteGamma_mul_rpow (a p : ℝ) :
    (fun u : ℝ ↦ ∫ t : ℝ, tonelliKernel a p (u, t)) =
      (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ upperIncompleteGamma a u * u ^ (p - 1)) := by
  ext u
  rcases le_or_gt u 0 with hu | hu
  · simp_rw [tonelliKernel_eq_zero_of_nonpos_fst hu, integral_zero]
    rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from not_lt.2 hu)]
  · rw [indicator_of_mem (mem_Ioi.2 hu)]
    have hsub : (fun t : ℝ ↦ tonelliKernel a p (u, t)) =
        (Ioi u).indicator (fun t : ℝ ↦ u ^ (p - 1) * (t ^ (a - 1) * Real.exp (-t))) := by
      ext t
      dsimp only [tonelliKernel]
      by_cases ht : u < t
      · rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h ⟨hu, ht⟩)), indicator_of_mem (mem_Ioi.2 ht)]
      · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (ht h.2)),
          indicator_of_notMem (show t ∉ Ioi u from ht)]
    rw [hsub, integral_indicator measurableSet_Ioi, integral_const_mul,
      ← upperIncompleteGamma_eq_integral hu.le, mul_comm]

private lemma integral_Ioo_rpow_mul_const {a p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    ∫ u in Ioo 0 t, u ^ (p - 1) * (t ^ (a - 1) * Real.exp (-t)) =
      p⁻¹ * (t ^ (a + p - 1) * Real.exp (-t)) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1)),
    sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  have hpow : t ^ p * t ^ (a - 1) = t ^ (a + p - 1) := by rw [← rpow_add ht]; congr 1; ring
  rw [div_eq_mul_inv, mul_comm (t ^ p), mul_assoc p⁻¹, ← mul_assoc (t ^ p), hpow]

private lemma upperIncompleteGamma_tonelli_aux {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    Integrable (tonelliKernel a p) (volume.prod volume) ∧
      ∫ q, tonelliKernel a p q ∂(volume.prod volume) = Gamma (a + p) / p := by
  have hH_meas : Measurable (tonelliKernel a p) := Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)) (by fun_prop) measurable_const
  -- Step 1: Compute the inner `u`-lintegral slice for fixed `t`.
  have hinner : ∀ t : ℝ, ∫⁻ u : ℝ, ENNReal.ofReal (tonelliKernel a p (u, t)) = ENNReal.ofReal
      ((Ioi (0 : ℝ)).indicator
        (fun y : ℝ ↦ p⁻¹ * (y ^ (a + p - 1) * Real.exp (-y))) t) := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · simp_rw [tonelliKernel_eq_zero_of_nonpos_snd ht, ENNReal.ofReal_zero, lintegral_zero]
      rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt.2 ht), ENNReal.ofReal_zero]
    · rw [indicator_of_mem (mem_Ioi.2 ht)]
      have hint_u :
          IntegrableOn (fun u : ℝ ↦ u ^ (p - 1) * (t ^ (a - 1) * Real.exp (-t))) (Ioo 0 t) :=
        ((intervalIntegral.intervalIntegrable_rpow'
          (by linarith : (-1 : ℝ) < p - 1)).1.mono_set Ioo_subset_Ioc_self).mul_const _
      have hnn_u : 0 ≤ᵐ[volume.restrict (Ioo 0 t)]
          (fun u : ℝ ↦ u ^ (p - 1) * (t ^ (a - 1) * Real.exp (-t))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_nonneg (rpow_nonneg hu.1.le _) (rpow_mul_exp_neg_nonneg ht.le)
      have hofReal : (fun u : ℝ ↦ ENNReal.ofReal (tonelliKernel a p (u, t))) =
          (Ioo (0 : ℝ) t).indicator
            (fun u : ℝ ↦ ENNReal.ofReal (u ^ (p - 1) * (t ^ (a - 1) * Real.exp (-t)))) := by
        ext u
        rw [congrFun (tonelliKernel_snd_eq_indicator (a := a) (p := p) (t := t)) u]
        exact congrFun (indicator_comp_of_zero ENNReal.ofReal_zero).symm u
      rw [hofReal, lintegral_indicator measurableSet_Ioo,
        ← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u, integral_Ioo_rpow_mul_const hp ht]
  -- Step 2: Evaluate the outer `t`-integral via `Gamma (a + p)` and conclude joint integrability.
  have hap : 0 < a + p := add_pos ha hp
  have hint_t : IntegrableOn (fun y : ℝ ↦ p⁻¹ * (y ^ (a + p - 1) * Real.exp (-y))) (Ioi 0) :=
    ((GammaIntegral_convergent hap).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi).const_mul p⁻¹
  have hnn_t :
      0 ≤ᵐ[volume.restrict (Ioi 0)] (fun y : ℝ ↦ p⁻¹ * (y ^ (a + p - 1) * Real.exp (-y))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    exact mul_nonneg (inv_nonneg.2 hp.le) (rpow_mul_exp_neg_nonneg hy.le)
  have hval_t :
      ∫ y in Ioi (0 : ℝ), p⁻¹ * (y ^ (a + p - 1) * Real.exp (-y)) = Gamma (a + p) / p := by
    rw [integral_const_mul, Gamma_eq_integral hap,
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _, mul_comm, div_eq_mul_inv]
  have hlint_swap : ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (tonelliKernel a p q) ∂(volume.prod volume) =
      ENNReal.ofReal (Gamma (a + p) / p) := by
    rw [MeasureTheory.lintegral_prod_symm' (fun q ↦ ENNReal.ofReal (tonelliKernel a p q))
      (ENNReal.measurable_ofReal.comp hH_meas)]
    have hofReal_t : (fun t : ℝ ↦ ∫⁻ u : ℝ, ENNReal.ofReal (tonelliKernel a p (u, t))) =
        (Ioi (0 : ℝ)).indicator
          (fun y : ℝ ↦ ENNReal.ofReal (p⁻¹ * (y ^ (a + p - 1) * Real.exp (-y)))) := by
      ext t; rw [hinner t]; exact congrFun (indicator_comp_of_zero ENNReal.ofReal_zero).symm t
    rw [hofReal_t, lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t, hval_t]
  have hint_H : Integrable (tonelliKernel a p) (volume.prod volume) := by
    refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
    have hen : (fun q : ℝ × ℝ ↦ ‖tonelliKernel a p q‖ₑ) =
        fun q : ℝ × ℝ ↦ ENNReal.ofReal (tonelliKernel a p q) := by
      ext q; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tonelliKernel_nonneg a p q)]
    rw [HasFiniteIntegral, hen, hlint_swap]
    exact ENNReal.ofReal_lt_top
  -- Step 3: Swap Bochner integration order via Fubini's theorem.
  refine ⟨hint_H, ?_⟩
  rw [integral_prod_symm _ hint_H]
  have ht_eq : (fun t : ℝ ↦ ∫ u : ℝ, tonelliKernel a p (u, t)) =
      (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ p⁻¹ * (y ^ (a + p - 1) * Real.exp (-y))) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · simp_rw [tonelliKernel_eq_zero_of_nonpos_snd ht, integral_zero]
      rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt.2 ht)]
    · rw [indicator_of_mem (mem_Ioi.2 ht), tonelliKernel_snd_eq_indicator,
        integral_indicator measurableSet_Ioo, integral_Ioo_rpow_mul_const hp ht]
  rw [ht_eq, integral_indicator measurableSet_Ioi, hval_t]

/-- Integrability of $u \mapsto \Gamma(a, u) u^{p - 1}$ on $(0, \infty)$ for `0 < a` and `0 < p`. -/
theorem integrableOn_upperIncompleteGamma_mul_rpow_Ioi {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    IntegrableOn (fun u : ℝ ↦ upperIncompleteGamma a u * u ^ (p - 1)) (Ioi 0) := by
  obtain ⟨hint_H, _⟩ := upperIncompleteGamma_tonelli_aux ha hp
  have hint_left := hint_H.integral_prod_left
  rw [indicator_upperIncompleteGamma_mul_rpow a p,
    integrable_indicator_iff measurableSet_Ioi] at hint_left
  exact hint_left

/-- Exact half-line Mellin transform of the upper incomplete Gamma function: for `0 < a` and
`0 < p`,
$$\int_0^\infty \Gamma(a, u)\, u^{p - 1}\,du = \frac{\Gamma(a + p)}{p}.$$ -/
theorem integral_Ioi_upperIncompleteGamma_mul_rpow {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    ∫ u in Ioi 0, upperIncompleteGamma a u * u ^ (p - 1) = Gamma (a + p) / p := by
  obtain ⟨hint_H, hint_val⟩ := upperIncompleteGamma_tonelli_aux ha hp
  rw [integral_prod _ hint_H, indicator_upperIncompleteGamma_mul_rpow a p,
    integral_indicator measurableSet_Ioi] at hint_val
  exact hint_val

/-- Change-of-variables identity for the upper incomplete Gamma moment on $(0, 1]$: for `0 < α`
and `0 < y`,
$$\int_0^1 \Gamma(a, y x^\alpha) x^{b - 1}\,dx =
\frac{1}{\alpha} y^{-b / \alpha} \int_0^y \Gamma(a, u) u^{b / \alpha - 1}\,du.$$ -/
theorem integral_Ioc_zero_one_upperIncompleteGamma_mul_rpow {a b α y : ℝ}
    (hα : 0 < α) (hy : 0 < y) :
    ∫ x in Ioc 0 1, upperIncompleteGamma a (y * x ^ α) * x ^ (b - 1) =
      α⁻¹ * y ^ (-(b / α)) * ∫ u in Ioc 0 y, upperIncompleteGamma a u * u ^ (b / α - 1) := by
  let f : ℝ → ℝ := fun x ↦ y * x ^ α
  let g : ℝ → ℝ := fun u ↦ upperIncompleteGamma a u * u ^ (b / α - 1)
  -- Step 1: Verify bijection, injectivity, and derivative of `f x = y * x ^ α` on `(0, 1)`.
  have himg : f '' Ioo 0 1 = Ioo 0 y := by
    ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mul_pos hy (rpow_pos_of_pos hx.1 α),
        by simpa using mul_lt_mul_of_pos_left (rpow_lt_one hx.1.le hx.2 hα) hy⟩
    · intro hu
      refine ⟨(u / y) ^ α⁻¹, ⟨rpow_pos_of_pos (div_pos hu.1 hy) _,
        rpow_lt_one (div_pos hu.1 hy).le ((div_lt_one hy).2 hu.2) (inv_pos.2 hα)⟩, ?_⟩
      dsimp only [f]
      rw [← rpow_mul (div_pos hu.1 hy).le, inv_mul_cancel₀ hα.ne', rpow_one,
        mul_div_cancel₀ _ hy.ne']
  have hinj : InjOn f (Ioo 0 1) := fun x₁ hx₁ x₂ hx₂ h ↦
    rpow_left_injOn hα.ne' hx₁.1.le hx₂.1.le (mul_left_cancel₀ hy.ne' h)
  have hderiv : ∀ x ∈ Ioo 0 1, HasDerivWithinAt f (y * α * x ^ (α - 1)) (Ioo 0 1) x :=
    fun x hx ↦ by
      simpa only [f, mul_assoc] using
        ((hasDerivAt_rpow_const (p := α) (Or.inl hx.1.ne')).const_mul y).hasDerivWithinAt
  -- Step 2: Apply change of variables and simplify the Jacobian factor on `(0, 1)`.
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
  rw [himg] at hsub
  have hcongr : ∫ x in Ioo 0 1, |y * α * x ^ (α - 1)| • g (f x) =
      α * y ^ (b / α) * ∫ x in Ioo 0 1, upperIncompleteGamma a (y * x ^ α) * x ^ (b - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x (hx : x ∈ Ioo 0 1) ↦ ?_
    have hx0 : 0 < x := hx.1
    dsimp only [f, g]
    rw [smul_eq_mul, abs_of_pos (mul_pos (mul_pos hy hα) (rpow_pos_of_pos hx0 _)),
      mul_rpow hy.le (rpow_nonneg hx0.le α), ← rpow_mul hx0.le]
    have hy_pow : y * y ^ (b / α - 1) = y ^ (b / α) := by
      conv_lhs => lhs; rw [← rpow_one y]
      rw [← rpow_add hy]; congr 1; ring
    have hx_pow : x ^ (α - 1) * x ^ (α * (b / α - 1)) = x ^ (b - 1) := by
      rw [← rpow_add hx0]; congr 1; field_simp [hα.ne']; ring
    calc y * α * x ^ (α - 1) *
          (upperIncompleteGamma a (y * x ^ α) * (y ^ (b / α - 1) * x ^ (α * (b / α - 1))))
        = α * (y * y ^ (b / α - 1)) * upperIncompleteGamma a (y * x ^ α) *
            (x ^ (α - 1) * x ^ (α * (b / α - 1))) := by ring
      _ = α * y ^ (b / α) * (upperIncompleteGamma a (y * x ^ α) * x ^ (b - 1)) := by
          rw [hy_pow, hx_pow]; ring
  -- Step 3: Pass from `Ioo` to `Ioc` and cancel `α * y ^ (b / α)`.
  rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc] at hsub
  rw [hsub]
  have hyb : y ^ (-(b / α)) * y ^ (b / α) = 1 := by
    rw [← rpow_add hy, neg_add_cancel, rpow_zero]
  rw [← mul_assoc, ← mul_assoc, mul_assoc α⁻¹ (y ^ (-(b / α))), mul_comm (y ^ (-(b / α))) α,
    ← mul_assoc α⁻¹ α, inv_mul_cancel₀ hα.ne', one_mul, hyb, one_mul]

/-- Exact tail decomposition for the power-weighted lower incomplete Gamma moment: for `0 < a`,
`0 < b`, `0 < α`, and `0 < y`,
$$\int_0^1 \gamma(a, y x^\alpha) x^{b - 1}\,dx -
\left(\frac{\Gamma(a)}{b} - \frac{\Gamma(a + b/\alpha)}{b} y^{-b/\alpha}\right) =
\frac{1}{\alpha} y^{-b/\alpha} \int_y^\infty \Gamma(a, u) u^{b/\alpha - 1}\,du.$$ -/
theorem integral_lowerIncompleteGamma_mul_rpow_tail_eq {a b α y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hy : 0 < y) :
    (∫ x in Ioc 0 1, TauCeti.lowerIncompleteGamma a (y * x ^ α) * x ^ (b - 1)) -
        (Gamma a / b - Gamma (a + b / α) / b * y ^ (-(b / α))) =
      (α⁻¹ * ∫ u in Ioi y, upperIncompleteGamma a u * u ^ (b / α - 1)) * y ^ (-(b / α)) := by
  -- Step 1: Split `γ(a, y x^α) = Γ(a) - Γ(a, y x^α)` on `(0, 1]`.
  have hint_low := integrableOn_lowerIncompleteGamma_mul_rpow_Ioc α 1 y ha hb
  have hint_pow : IntegrableOn (fun x : ℝ ↦ Gamma a * x ^ (b - 1)) (Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow'
      (by linarith : (-1 : ℝ) < b - 1)).1).const_mul (Gamma a)
  have hsub_fn : (fun x : ℝ ↦ TauCeti.lowerIncompleteGamma a (y * x ^ α) * x ^ (b - 1)) =
      fun x : ℝ ↦ Gamma a * x ^ (b - 1) - upperIncompleteGamma a (y * x ^ α) * x ^ (b - 1) := by
    ext x; rw [upperIncompleteGamma_eq_gamma_sub ha]; ring
  have hint_up :
      IntegrableOn (fun x : ℝ ↦ upperIncompleteGamma a (y * x ^ α) * x ^ (b - 1)) (Ioc 0 1) := by
    rw [show (fun x : ℝ ↦ upperIncompleteGamma a (y * x ^ α) * x ^ (b - 1)) =
      fun x : ℝ ↦
        Gamma a * x ^ (b - 1) - TauCeti.lowerIncompleteGamma a (y * x ^ α) * x ^ (b - 1) by
      ext x; rw [upperIncompleteGamma_eq_gamma_sub ha]; ring]
    exact hint_pow.sub hint_low
  have hsplit1 : ∫ x in Ioc 0 1, TauCeti.lowerIncompleteGamma a (y * x ^ α) * x ^ (b - 1) =
      Gamma a / b - ∫ x in Ioc 0 1, upperIncompleteGamma a (y * x ^ α) * x ^ (b - 1) := by
    conv_lhs => rw [hsub_fn]
    rw [integral_sub hint_pow hint_up, integral_Ioc_rpow_const_mul hb zero_lt_one, one_rpow,
      mul_one]
  -- Step 2: Rescale to `(0, y]` and decompose `∫_0^y = ∫_0^∞ - ∫_y^∞`.
  have hint_Ioi := integrableOn_upperIncompleteGamma_mul_rpow_Ioi ha (div_pos hb hα)
  have hunion : (∫ u in Ioc 0 y, upperIncompleteGamma a u * u ^ (b / α - 1)) +
      ∫ u in Ioi y, upperIncompleteGamma a u * u ^ (b / α - 1) = (α / b) * Gamma (a + b / α) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_Ioi.mono_set Ioc_subset_Ioi_self) (hint_Ioi.mono_set (Ioi_subset_Ioi hy.le)),
      Ioc_union_Ioi_eq_Ioi hy.le, integral_Ioi_upperIncompleteGamma_mul_rpow ha (div_pos hb hα)]
    field_simp [hb.ne', hα.ne']
  have hIoc_y : ∫ u in Ioc 0 y, upperIncompleteGamma a u * u ^ (b / α - 1) =
      (α / b) * Gamma (a + b / α) - ∫ u in Ioi y, upperIncompleteGamma a u * u ^ (b / α - 1) :=
    eq_sub_of_add_eq hunion
  rw [hsplit1, integral_Ioc_zero_one_upperIncompleteGamma_mul_rpow hα hy, hIoc_y]
  have hα_cancel : α⁻¹ * (α / b) = 1 / b := by field_simp [hα.ne', hb.ne']
  calc Gamma a / b - α⁻¹ * y ^ (-(b / α)) * ((α / b) * Gamma (a + b / α) -
          ∫ u in Ioi y, upperIncompleteGamma a u * u ^ (b / α - 1)) -
        (Gamma a / b - Gamma (a + b / α) / b * y ^ (-(b / α)))
      = (Gamma (a + b / α) / b - (α⁻¹ * (α / b)) * Gamma (a + b / α)) * y ^ (-(b / α)) +
          (α⁻¹ * ∫ u in Ioi y, upperIncompleteGamma a u * u ^ (b / α - 1)) * y ^ (-(b / α)) := by
        ring
    _ = (α⁻¹ * ∫ u in Ioi y, upperIncompleteGamma a u * u ^ (b / α - 1)) * y ^ (-(b / α)) := by
        rw [hα_cancel]; ring

/-- Large-argument little-$o$ asymptotic as $y \to \infty$: for `0 < a`, `0 < b`, and `0 < α`,
$$\int_0^1 \gamma(a, y x^\alpha) x^{b - 1}\,dx -
\left(\frac{\Gamma(a)}{b} - \frac{\Gamma(a + b/\alpha)}{b} y^{-b/\alpha}\right) =
o\bigl(y^{-b/\alpha}\bigr) \qquad (y \to \infty).$$ -/
theorem isLittleO_integral_lowerIncompleteGamma_mul_rpow_atTop {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) :
    (fun y : ℝ ↦
        (∫ x in Ioc 0 1, TauCeti.lowerIncompleteGamma a (y * x ^ α) * x ^ (b - 1)) -
          (Gamma a / b - Gamma (a + b / α) / b * y ^ (-(b / α)))) =o[atTop]
      (fun y : ℝ ↦ y ^ (-(b / α))) := by
  let g : ℝ → ℝ := fun u ↦ upperIncompleteGamma a u * u ^ (b / α - 1)
  have hint_g := integrableOn_upperIncompleteGamma_mul_rpow_Ioi ha (div_pos hb hα)
  have htend_Ioi : Tendsto (fun y : ℝ ↦ ∫ u in Ioi y, g u) atTop (𝓝 0) := by
    have hsub :
        Tendsto (fun y : ℝ ↦ (∫ u in Ioi 0, g u) - ∫ u in (0 : ℝ)..y, g u) atTop (𝓝 0) := by
      simpa only [g, sub_self, id_eq] using (tendsto_const_nhds (x := ∫ u in Ioi 0, g u)).sub
        (intervalIntegral_tendsto_integral_Ioi 0 hint_g tendsto_id)
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    rw [intervalIntegral.integral_of_le hy]
    have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_g.mono_set Ioc_subset_Ioi_self) (hint_g.mono_set (Ioi_subset_Ioi hy))
    rw [Ioc_union_Ioi_eq_Ioi hy] at hu; linarith
  have ho : (fun y : ℝ ↦ (α⁻¹ * ∫ u in Ioi y, g u) * y ^ (-(b / α))) =o[atTop]
      (fun y : ℝ ↦ y ^ (-(b / α))) := by
    simpa using (Asymptotics.isLittleO_one_iff ℝ |>.2 (by
      simpa only [mul_zero] using htend_Ioi.const_mul α⁻¹)).mul_isBigO
      (Asymptotics.isBigO_refl (fun y : ℝ ↦ y ^ (-(b / α))) atTop)
  refine ho.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact (integral_lowerIncompleteGamma_mul_rpow_tail_eq ha hb hα hy).symm

/-- General large-argument asymptotic as $A \to \infty$ for fixed $D > 0$. -/
theorem isLittleO_integral_lowerIncompleteGamma_mul_rpow_large_A {a b α D : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hD : 0 < D) :
    (fun A : ℝ ↦
        (∫ x in Ioc 0 D, TauCeti.lowerIncompleteGamma a (A * x ^ α) * x ^ (b - 1)) -
          D ^ b * (Gamma a / b - Gamma (a + b / α) / b * (A * D ^ α) ^ (-(b / α)))) =o[atTop]
      (fun A : ℝ ↦ A ^ (-(b / α))) := by
  have ho := isLittleO_integral_lowerIncompleteGamma_mul_rpow_atTop ha hb hα
  have htend : Tendsto (fun A : ℝ ↦ A * D ^ α) atTop atTop :=
    tendsto_id.atTop_mul_const (rpow_pos_of_pos hD α)
  refine ((ho.comp_tendsto htend).const_mul_left (D ^ b)).congr'
    (Eventually.of_forall fun A ↦ ?_) EventuallyEq.rfl |>.trans_isBigO
    (Asymptotics.isBigO_iff.2 ⟨(D ^ α) ^ (-(b / α)), ?_⟩)
  · simp only [Function.comp_apply]; rw [integral_Ioc_rescale hD]; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    simp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (rpow_nonneg (mul_pos hA (rpow_pos_of_pos hD α)).le _),
      Real.norm_of_nonneg (rpow_nonneg hA.le _), mul_rpow hA.le (rpow_nonneg hD.le α), mul_comm]

/-! ### Alternating binomial--Beta identity -/

/-- Alternating binomial--Beta identity: for all `k K : ℕ` with `1 ≤ k` and `k ≤ K`,
$$\binom{K}{k} \sum_{j = 0}^{K - k} (-1)^j \binom{K - k}{j} \frac{k}{k + j} = 1.$$ -/
theorem sum_neg_one_pow_choose_div_eq {k K : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) :
    (K.choose k : ℝ) *
        ∑ j ∈ Finset.range (K - k + 1),
          (-1 : ℝ) ^ j * ((K - k).choose j : ℝ) * ((k : ℝ) / (k + j : ℝ)) = 1 := by
  let m : ℕ := K - k
  let φ : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (m + 1),
    ((k : ℝ) * (m.choose j : ℝ) / ((k : ℝ) + j)) * x ^ (k + j)
  -- Step 1: Differentiate the antiderivative `φ` termwise to obtain `k x^{k - 1} (1 + x)^m`.
  have hφ_zero : φ 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [zero_pow (by omega : k + j ≠ 0), mul_zero]
  have hφ_neg_one : φ (-1) = (-1 : ℝ) ^ k * ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (m.choose j : ℝ) * ((k : ℝ) / (k + j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]; ring
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ ((k : ℝ) * x ^ (k - 1) * (1 + x) ^ m) x := fun x ↦ by
    have hsum : HasDerivAt φ (∑ j ∈ Finset.range (m + 1),
        ((k : ℝ) * (m.choose j : ℝ) / ((k : ℝ) + j)) *
          (((k + j : ℕ) : ℝ) * x ^ (k + j - 1))) x := by
      convert HasDerivAt.sum fun j (_ : j ∈ Finset.range (m + 1)) ↦
        (hasDerivAt_pow (k + j) x).const_mul ((k : ℝ) * (m.choose j : ℝ) / ((k : ℝ) + j)) using 1
      ext y; simp [φ]
    have hbin : (1 + x) ^ m = ∑ j ∈ Finset.range (m + 1), x ^ j * (m.choose j : ℝ) := by
      simpa only [one_pow, mul_one, add_comm x 1] using add_pow x 1 m
    have heq : (∑ j ∈ Finset.range (m + 1),
          ((k : ℝ) * (m.choose j : ℝ) / ((k : ℝ) + j)) *
            (((k + j : ℕ) : ℝ) * x ^ (k + j - 1))) =
        (k : ℝ) * x ^ (k - 1) * (1 + x) ^ m := by
      rw [hbin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : (k : ℝ) + (j : ℝ) ≠ 0 := by positivity
      have hexp : k + j - 1 = (k - 1) + j := by omega
      push_cast; rw [hexp, pow_add]; field_simp [hne]
    exact heq ▸ hsum
  -- Step 2: Apply the fundamental theorem of calculus on `[-1, 0]` and substitute `x = -t`.
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hφ_deriv x)
    ((by fun_prop : Continuous fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1) * (1 + x) ^ m).intervalIntegrable
      (-1) 0)
  rw [hφ_zero, zero_sub] at hftc
  have hneg := intervalIntegral.integral_comp_neg
    (fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1) * (1 + x) ^ m) (a := (0 : ℝ)) (b := 1)
  rw [neg_zero] at hneg
  have hrewrite : ∫ x in (0 : ℝ)..1, (k : ℝ) * (-x) ^ (k - 1) * (1 + -x) ^ m =
      (-1 : ℝ) ^ (k - 1) * (k : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (k - 1) * (1 - t) ^ m := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← sub_eq_add_neg 1 t, neg_eq_neg_one_mul t, mul_pow]; ring
  have hk_pow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ]
    ring
  have hsum_eq_beta : ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (m.choose j : ℝ) * ((k : ℝ) / (k + j : ℝ)) =
      (k : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (k - 1) * (1 - t) ^ m := by
    have h1 : (-1 : ℝ) ^ (k - 1) * ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * ((k : ℝ) / (k + j : ℝ)) =
        (-1 : ℝ) ^ (k - 1) * ((k : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (k - 1) * (1 - t) ^ m) := by
      calc (-1 : ℝ) ^ (k - 1) * ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ j * (m.choose j : ℝ) * ((k : ℝ) / (k + j : ℝ))
          = -φ (-1) := by rw [hφ_neg_one, hk_pow]; ring
        _ = ∫ x in (-1 : ℝ)..0, (k : ℝ) * x ^ (k - 1) * (1 + x) ^ m := hftc.symm
        _ = ∫ x in (0 : ℝ)..1, (k : ℝ) * (-x) ^ (k - 1) * (1 + -x) ^ m := hneg.symm
        _ = (-1 : ℝ) ^ (k - 1) * ((k : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (k - 1) * (1 - t) ^ m) := by
            rw [hrewrite, mul_assoc]
    exact mul_left_cancel₀ (pow_ne_zero (k - 1) (by norm_num)) h1
  -- Step 3: Evaluate Euler's Beta integral `B(k, m + 1) = (k - 1)! m! / K!` and simplify.
  have hbetaC : ((∫ t in (0 : ℝ)..1, t ^ (k - 1) * (1 - t) ^ m : ℝ) : ℂ) =
      Complex.betaIntegral (k : ℂ) ((m + 1 : ℕ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hk_sub : (k : ℂ) - 1 = ((k - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub hk, Nat.cast_one]
    have hm_sub : ((m + 1 : ℕ) : ℂ) - 1 = (m : ℂ) := by push_cast; ring
    rw [hk_sub, hm_sub, Complex.cpow_natCast, Complex.cpow_natCast]; push_cast; rfl
  rw [Complex.betaIntegral_eq_Gamma_mul_div (k : ℂ) ((m + 1 : ℕ) : ℂ)
    (by simp only [Complex.natCast_re]; positivity)
    (by simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re,
          Complex.one_re]
        positivity)] at hbetaC
  have hk_pred : Complex.Gamma (k : ℂ) = ((k - 1).factorial : ℂ) := by
    have hk1 : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by exact_mod_cast Nat.sub_add_cancel hk
    rw [← hk1]; exact Complex.Gamma_nat_eq_factorial (k - 1)
  have hm_fac : Complex.Gamma ((m + 1 : ℕ) : ℂ) = (m.factorial : ℂ) := by
    push_cast; exact Complex.Gamma_nat_eq_factorial m
  have hK_fac : Complex.Gamma ((k : ℂ) + ((m + 1 : ℕ) : ℂ)) = (K.factorial : ℂ) := by
    have hK_eq : k + (m + 1) = K + 1 := by omega
    rw [show (k : ℂ) + ((m + 1 : ℕ) : ℂ) = ((K + 1 : ℕ) : ℂ) by exact_mod_cast hK_eq]
    push_cast; exact Complex.Gamma_nat_eq_factorial K
  rw [hk_pred, hm_fac, hK_fac] at hbetaC
  have hbetaR : ∫ t in (0 : ℝ)..1, t ^ (k - 1) * (1 - t) ^ m =
      ((k - 1).factorial : ℝ) * (m.factorial : ℝ) / (K.factorial : ℝ) := by
    rw [← Complex.ofReal_inj]; simpa using hbetaC
  rw [hsum_eq_beta, hbetaR]
  have hk_fac_eq : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
  have hchooseR :
      (K.choose k : ℝ) * ((k.factorial : ℝ) * (m.factorial : ℝ)) = (K.factorial : ℝ) := by
    exact_mod_cast (by
      simpa only [mul_assoc, m] using Nat.choose_mul_factorial_mul_factorial hkK)
  have hK0 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero K)
  calc
    (K.choose k : ℝ) *
        ((k : ℝ) * (((k - 1).factorial : ℝ) * (m.factorial : ℝ) / (K.factorial : ℝ)))
      = (K.choose k : ℝ) * (((k : ℝ) * ((k - 1).factorial : ℝ)) * (m.factorial : ℝ)) /
          (K.factorial : ℝ) := by ring
    _ = (K.choose k : ℝ) * ((k.factorial : ℝ) * (m.factorial : ℝ)) / (K.factorial : ℝ) := by
        rw [hk_fac_eq]
    _ = (K.factorial : ℝ) / (K.factorial : ℝ) := by rw [hchooseR]
    _ = 1 := div_self hK0

/-! ### Special values and boundary checks -/

/-- Concrete closed-form check for the power-weighted lower incomplete Gamma moment at
`(a, b, α, D, A) = (1, 1, 1, 1, 1)`:
$$\int_0^1 \gamma(1, x)\,dx = e^{-1}.$$ -/
theorem integral_lowerIncompleteGamma_one_one_eq :
    ∫ x in Ioc (0 : ℝ) 1, TauCeti.lowerIncompleteGamma 1 (1 * x ^ (1 : ℝ)) * x ^ ((1 : ℝ) - 1) =
      Real.exp (-1) := by
  have hcongr :
      ∫ x in Ioc (0 : ℝ) 1, TauCeti.lowerIncompleteGamma 1 (1 * x ^ (1 : ℝ)) * x ^ ((1 : ℝ) - 1) =
        ∫ x in (0 : ℝ)..1, (1 - Real.exp (-x)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x (hx : x ∈ Ioc 0 1) ↦ ?_
    simp [TauCeti.lowerIncompleteGamma_one hx.1.le]
  rw [hcongr]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t + Real.exp (-t)) (1 - Real.exp (-x)) x :=
    fun x ↦ by simpa [sub_eq_add_neg] using (hasDerivAt_id x).fun_add ((hasDerivAt_neg x).exp)
  have hint : IntervalIntegrable (fun x : ℝ ↦ 1 - Real.exp (-x)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ 1 - Real.exp (-x)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint]; simp

/-- Evaluation of `Real.sum_neg_one_pow_choose_div_eq` at `K = 3, k = 2`. -/
theorem sum_neg_one_pow_choose_div_three_two :
    ((3 : ℕ).choose 2 : ℝ) *
        ∑ j ∈ Finset.range (3 - 2 + 1),
          (-1 : ℝ) ^ j * (((3 : ℕ) - 2).choose j : ℝ) * ((2 : ℝ) / (2 + j : ℝ)) = 1 :=
  sum_neg_one_pow_choose_div_eq (k := 2) (K := 3) (by norm_num) (by norm_num)

/-- Boundary sharpness check for `Real.sum_neg_one_pow_choose_div_eq` at `k = 0`: under Lean's
totalized real division (`0 / 0 = 0` for the `j = 0` summand `(0 : ℝ) / (0 + 0)`), every summand
equals `0` so the product is `0 ≠ 1`, showing `1 ≤ k` cannot be omitted. -/
theorem sum_neg_one_pow_choose_div_zero_ne (K : ℕ) :
    (K.choose 0 : ℝ) *
        ∑ j ∈ Finset.range (K - 0 + 1),
          (-1 : ℝ) ^ j * ((K - 0).choose j : ℝ) * ((0 : ℝ) / (0 + j : ℝ)) ≠ 1 := by
  simp

end Real

end
