/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Complex Stationary Phase and Laplace Minimum Lower Bounds

Quantitative and asymptotic one-dimensional complex stationary phase estimates on $[-\varepsilon,
\varepsilon]$ for $C^3$ complex phases $\varphi : \mathbb{R} \to \mathbb{C}$ with a nondegenerate
critical point at $0$ satisfying $\varphi(0) = \varphi'(0) = 0$, $\mathrm{Im}\,\varphi''(0) > 0$,
and $\mathrm{Im}\,\varphi(\sigma) \ge c \sigma^2$, together with a $k^{-1/2}$ Laplace integral
lower bound near an interior minimum $s_1$ of a nonnegative $C^2$ real phase. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Asymptotics.norm_cexp_sub_cexp_le`,
  `PaperLib.Asymptotics.exists_norm_sub_quadratic_taylor_le`,
  `PaperLib.Asymptotics.exists_abs_le_sq_of_contDiffOn_two`: complex exponential difference bound
  and centered Taylor remainder estimates on symmetric closed intervals.
- `PaperLib.Asymptotics.norm_setIntegral_compl_Ioc_cexp_neg_sq_le`: $O(T^{-1})$ tail estimate for
  complex Gaussian integrals outside $(-T, T]$.
- `PaperLib.Asymptotics.norm_integral_cexp_sub_explicit_gaussian_le`,
  `PaperLib.Asymptotics.norm_integral_cexp_sub_gaussian_le`,
  `PaperLib.Asymptotics.tendsto_complexStationaryPhase_one_dim`: quantitative $O(k^{-1})$ error
  bound and limit form for one-dimensional complex stationary phase integrals.
- `PaperLib.Asymptotics.laplace_min_integral_lower_bound`: $c / \sqrt{k}$ lower bound for
  Laplace integrals $\int_{s_1 - \delta}^{s_1 + \delta} \mathrm{e}^{-k g(s)}\,\mathrm{d}s$ around
  an interior minimum.
- `PaperLib.Asymptotics.tendsto_complexStationaryPhase_one_dim_quad`,
  `PaperLib.Asymptotics.laplace_min_integral_lower_bound_quartic`: concrete quadratic and quartic
  calibration evaluations.

## References

- C. Chester, B. Friedman, and F. Ursell, *An extension of the method of steepest descents*,
  Math. Proc. Cambridge Philos. Soc. 53 (1957), no. 3, 599–611, doi:10.1017/S0305004100032655.
- M. V. Fedoryuk, *Asymptotic Methods in Analysis*, in *Analysis I*, Encyclopaedia Math. Sci. 13,
  Springer-Verlag, Berlin, 1989, doi:10.1007/978-3-642-61310-4_2.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics Math.,
  Springer-Verlag, Berlin, 2003, doi:10.1007/978-3-642-61497-2.
- R. Wong, *Asymptotic Approximations of Integrals*, Classics Appl. Math. 34, SIAM,
  Philadelphia, PA, 2001, doi:10.1137/1.9780898719260.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Asymptotics

/-! ### 1. Exponential Difference and Centered Taylor Remainder Bounds -/

section TaylorAndExp

/-- Difference bound for the complex exponential:
$\|\mathrm{e}^{z_1} - \mathrm{e}^{z_2}\| \le \exp(\max(\mathrm{Re}\,z_1, \mathrm{Re}\,z_2))
\|z_1 - z_2\|$. -/
theorem norm_cexp_sub_cexp_le (z₁ z₂ : ℂ) :
    ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ Real.exp (max z₁.re z₂.re) * ‖z₁ - z₂‖ := by
  let γ : ℝ → ℂ := fun t ↦ z₂ + (t : ℂ) * (z₁ - z₂)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (γ t)) (Complex.exp (γ t) * (z₁ - z₂)) t := by
    intro t _
    have hγ : HasDerivAt γ (z₁ - z₂) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (z₁ - z₂)) (z₁ - z₂) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z₁ - z₂)
      exact h1.const_add z₂
    exact hγ.cexp
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (γ t) * (z₁ - z₂)) := by fun_prop
  have hftc : Complex.exp z₁ - Complex.exp z₂ =
      ∫ t in (0 : ℝ)..1, Complex.exp (γ t) * (z₁ - z₂) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp [γ]
  rw [hftc]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖Complex.exp (γ t) * (z₁ - z₂)‖ ≤ Real.exp (max z₁.re z₂.re) * ‖z₁ - z₂‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hre : (γ t).re ≤ max z₁.re z₂.re := by
      have hcalc : (γ t).re = (1 - t) * z₂.re + t * z₁.re := by
        simp [γ, Complex.add_re, Complex.mul_re]
        ring
      rw [hcalc]
      nlinarith [le_max_left z₁.re z₂.re, le_max_right z₁.re z₂.re]
    rw [norm_mul, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (norm_nonneg _)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma taylorWithinEval_two_Icc_zero {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ_at : ContDiffAt ℝ 2 φ 0) (u : ℝ) :
    taylorWithinEval φ 2 (Set.Icc 0 ε) 0 u =
      φ 0 + (u : ℂ) * deriv φ 0 + ((u : ℂ) ^ 2 / 2) * iteratedDeriv 2 φ 0 := by
  have hu : UniqueDiffOn ℝ (Set.Icc 0 ε) := uniqueDiffOn_Icc hε
  have h0 : (0 : ℝ) ∈ Set.Icc 0 ε := Set.left_mem_Icc.mpr hε.le
  have h1 : iteratedDerivWithin 1 φ (Set.Icc 0 ε) 0 = deriv φ 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ_at.of_le (by norm_num)) h0,
      iteratedDeriv_one]
  have h2 : iteratedDerivWithin 2 φ (Set.Icc 0 ε) 0 = iteratedDeriv 2 φ 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hu hφ_at h0
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, h1, h2]
  simp only [Nat.factorial, mul_one, sub_zero, Complex.real_smul]
  push_cast
  ring

/-- Third-order centered Taylor remainder bound on $[-ε, ε]$ for a $C^3$ complex function with
$\varphi(0) = \varphi'(0) = 0$. -/
theorem exists_norm_sub_quadratic_taylor_le {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ 3 φ (Set.Icc (-ε) ε)) (hφ0 : φ 0 = 0) (hd1 : deriv φ 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ ∈ Set.Icc (-ε) ε,
      ‖φ σ - ((σ : ℂ) ^ 2 / 2) * iteratedDeriv 2 φ 0‖ ≤ M * |σ| ^ 3 := by
  let φ_neg : ℝ → ℂ := fun t ↦ φ (-t)
  have hIcc_mem : Set.Icc (-ε) ε ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have hφ_at : ContDiffAt ℝ 3 φ 0 := hφ.contDiffAt hIcc_mem
  have hφ_neg_at : ContDiffAt ℝ 3 φ_neg 0 :=
    (by simpa using hφ_at : ContDiffAt ℝ 3 φ (-0)).comp 0 contDiff_neg.contDiffAt
  have hφ_pos : ContDiffOn ℝ (2 + 1 : ℕ) φ (Set.Icc 0 ε) := by
    simpa using hφ.mono (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hφ_neg : ContDiffOn ℝ (2 + 1 : ℕ) φ_neg (Set.Icc 0 ε) := by
    have hcomp : ContDiffOn ℝ 3 φ_neg (Set.Icc 0 ε) :=
      hφ.comp contDiff_neg.contDiffOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using hcomp
  obtain ⟨C₁, hC₁⟩ := exists_taylor_mean_remainder_bound hφ_pos
  obtain ⟨C₂, hC₂⟩ := exists_taylor_mean_remainder_bound hφ_neg
  have hφ_neg0 : φ_neg 0 = 0 := by simp [φ_neg, hφ0]
  have hd1_neg : deriv φ_neg 0 = 0 := by
    rw [← iteratedDeriv_one]
    simp [φ_neg, iteratedDeriv_comp_neg, iteratedDeriv_one, hd1]
  have hd2_neg : iteratedDeriv 2 φ_neg 0 = iteratedDeriv 2 φ 0 := by
    simp [φ_neg, iteratedDeriv_comp_neg]
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun σ hσ ↦ ?_⟩
  rcases le_total 0 σ with hσ0 | hσ0
  · have hσ_mem : σ ∈ Set.Icc 0 ε := ⟨hσ0, hσ.2⟩
    have htay := hC₁ σ hσ_mem
    rw [taylorWithinEval_two_Icc_zero hε (hφ_at.of_le (by norm_num)), hφ0, hd1] at htay
    simp only [mul_zero, add_zero, zero_add, sub_zero] at htay
    rw [abs_of_nonneg hσ0]
    exact htay.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₁ C₂).trans (le_max_left _ 0)) (pow_nonneg hσ0 3))
  · have hneg_mem : -σ ∈ Set.Icc 0 ε := ⟨neg_nonneg.mpr hσ0, by linarith [hσ.1]⟩
    have htay := hC₂ (-σ) hneg_mem
    rw [taylorWithinEval_two_Icc_zero hε (hφ_neg_at.of_le (by norm_num)), hφ_neg0, hd1_neg,
      hd2_neg] at htay
    simp only [φ_neg, neg_neg, Complex.ofReal_neg, neg_sq, mul_zero, add_zero, zero_add,
      sub_zero] at htay
    rw [abs_of_nonpos hσ0]
    exact htay.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C₁ C₂).trans (le_max_left _ 0)) (pow_nonneg (neg_nonneg.mpr hσ0) 3))

private lemma taylorWithinEval_one_Icc_zero {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg_at : ContDiffAt ℝ 1 g 0) (u : ℝ) :
    taylorWithinEval g 1 (Set.Icc 0 δ) 0 u = g 0 + u * deriv g 0 := by
  have hu : UniqueDiffOn ℝ (Set.Icc 0 δ) := uniqueDiffOn_Icc hδ
  have h0 : (0 : ℝ) ∈ Set.Icc 0 δ := Set.left_mem_Icc.mpr hδ.le
  have h1 : iteratedDerivWithin 1 g (Set.Icc 0 δ) 0 = deriv g 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hg_at h0, iteratedDeriv_one]
  rw [taylorWithinEval_succ, taylor_within_zero_eval, h1]
  simp [smul_eq_mul]

/-- Second-order centered quadratic upper bound on $[s_1 - \delta, s_1 + \delta]$ for a $C^2$
function $g : \mathbb{R} \to \mathbb{R}$ with $g(s_1) = g'(s_1) = 0$. -/
theorem exists_abs_le_sq_of_contDiffOn_two {s₁ δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (s₁ - δ) (s₁ + δ))) (hg0 : g s₁ = 0)
    (hd1 : deriv g s₁ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Icc (s₁ - δ) (s₁ + δ), |g s| ≤ C * (s - s₁) ^ 2 := by
  let g_pos : ℝ → ℝ := fun u ↦ g (s₁ + u)
  let g_neg : ℝ → ℝ := fun u ↦ g (s₁ - u)
  have hIcc_mem : Set.Icc (s₁ - δ) (s₁ + δ) ∈ 𝓝 s₁ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hg_at : ContDiffAt ℝ 2 g s₁ := hg.contDiffAt hIcc_mem
  have hg_pos_at : ContDiffAt ℝ 2 g_pos 0 :=
    (by simpa using hg_at : ContDiffAt ℝ 2 g (s₁ + id 0)).comp 0
      (contDiff_const.add contDiff_id).contDiffAt
  have hg_neg_at : ContDiffAt ℝ 2 g_neg 0 :=
    (by simpa using hg_at : ContDiffAt ℝ 2 g (s₁ - id 0)).comp 0
      (contDiff_const.sub contDiff_id).contDiffAt
  have hg_pos_on : ContDiffOn ℝ (1 + 1 : ℕ) g_pos (Set.Icc 0 δ) := by
    have hcomp : ContDiffOn ℝ 2 g_pos (Set.Icc 0 δ) :=
      hg.comp (contDiff_const.add contDiff_id).contDiffOn
        fun u hu ↦ ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
    simpa using hcomp
  have hg_neg_on : ContDiffOn ℝ (1 + 1 : ℕ) g_neg (Set.Icc 0 δ) := by
    have hcomp : ContDiffOn ℝ 2 g_neg (Set.Icc 0 δ) :=
      hg.comp (contDiff_const.sub contDiff_id).contDiffOn
        fun u hu ↦ ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
    simpa using hcomp
  obtain ⟨C₁, hC₁⟩ := exists_taylor_mean_remainder_bound hg_pos_on
  obtain ⟨C₂, hC₂⟩ := exists_taylor_mean_remainder_bound hg_neg_on
  have hg_pos0 : g_pos 0 = 0 := by simp [g_pos, hg0]
  have hg_neg0 : g_neg 0 = 0 := by simp [g_neg, hg0]
  have hd1_pos : deriv g_pos 0 = 0 := by
    rw [← iteratedDeriv_one]
    simp [g_pos, iteratedDeriv_comp_const_add, iteratedDeriv_one, hd1]
  have hd1_neg : deriv g_neg 0 = 0 := by
    rw [← iteratedDeriv_one]
    simp [g_neg, iteratedDeriv_comp_const_sub, iteratedDeriv_one, hd1]
  refine ⟨max (max C₁ C₂) 1, by positivity, fun s hs ↦ ?_⟩
  rcases le_total s₁ s with hs1 | hs1
  · have hu_mem : s - s₁ ∈ Set.Icc 0 δ := ⟨sub_nonneg.mpr hs1, by linarith [hs.2]⟩
    have htay := hC₁ (s - s₁) hu_mem
    rw [taylorWithinEval_one_Icc_zero hδ (hg_pos_at.of_le (by norm_num)), hg_pos0, hd1_pos,
      mul_zero, add_zero, sub_zero, sub_zero, Real.norm_eq_abs] at htay
    simp only [g_pos, add_sub_cancel] at htay
    exact htay.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₁ C₂).trans (le_max_left _ 1)) (sq_nonneg _))
  · have hu_mem : s₁ - s ∈ Set.Icc 0 δ := ⟨sub_nonneg.mpr hs1, by linarith [hs.1]⟩
    have htay := hC₂ (s₁ - s) hu_mem
    rw [taylorWithinEval_one_Icc_zero hδ (hg_neg_at.of_le (by norm_num)), hg_neg0, hd1_neg,
      mul_zero, add_zero, sub_zero, sub_zero, Real.norm_eq_abs] at htay
    simp only [g_neg, sub_sub_cancel] at htay
    rw [show (s - s₁) ^ 2 = (s₁ - s) ^ 2 by ring]
    exact htay.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C₁ C₂).trans (le_max_left _ 1)) (sq_nonneg _))

end TaylorAndExp

/-! ### 2. Complex Gaussian Tail Estimate -/

section GaussianTail

/-- Tail estimate for the complex Gaussian integral outside $(-T, T]$ when $\mathrm{Re}\,a > 0$:
$\bigl\|\int_{\mathbb{R} \setminus (-T, T]} \mathrm{e}^{-a y^2}\,\mathrm{d}y\bigr\|
\le \frac{1}{T} \int_{\mathbb{R}} |y|\,\mathrm{e}^{-(\mathrm{Re}\,a) y^2}\,\mathrm{d}y$. -/
theorem norm_setIntegral_compl_Ioc_cexp_neg_sq_le {a : ℂ} (ha : 0 < a.re) {T : ℝ}
    (hT : 0 < T) :
    ‖∫ y in (Set.Ioc (-T) T)ᶜ, Complex.exp (-a * (y : ℂ) ^ 2)‖ ≤
      (∫ y : ℝ, |y| * Real.exp (-a.re * y ^ 2)) / T := by
  have hint_g : Integrable (fun y : ℝ ↦ Complex.exp (-a * (y : ℂ) ^ 2)) :=
    integrable_cexp_neg_mul_sq ha
  have hint_abs : Integrable (fun y : ℝ ↦ |y| * Real.exp (-a.re * y ^ 2)) :=
    (integrable_mul_exp_neg_mul_sq ha).norm.congr (ae_of_all _ fun y ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
  have hmono : ∫ y in (Set.Ioc (-T) T)ᶜ, ‖Complex.exp (-a * (y : ℂ) ^ 2)‖ ≤
      ∫ y in (Set.Ioc (-T) T)ᶜ, T⁻¹ * (|y| * Real.exp (-a.re * y ^ 2)) := by
    refine setIntegral_mono_on hint_g.norm.integrableOn
      (hint_abs.const_mul T⁻¹).integrableOn measurableSet_Ioc.compl fun y hy ↦ ?_
    rw [norm_cexp_neg_mul_sq a y]
    have hTy : T ≤ |y| := by
      rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
      rcases hy with h1 | h1
      · exact (by linarith : T ≤ -y).trans (neg_le_abs y)
      · exact h1.le.trans (le_abs_self y)
    have h1 : 1 ≤ T⁻¹ * |y| := by
      rw [inv_mul_eq_div]
      exact (one_le_div hT).mpr hTy
    calc Real.exp (-a.re * y ^ 2)
        = 1 * Real.exp (-a.re * y ^ 2) := (one_mul _).symm
      _ ≤ (T⁻¹ * |y|) * Real.exp (-a.re * y ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = T⁻¹ * (|y| * Real.exp (-a.re * y ^ 2)) := mul_assoc _ _ _
  calc ‖∫ y in (Set.Ioc (-T) T)ᶜ, Complex.exp (-a * (y : ℂ) ^ 2)‖
      ≤ ∫ y in (Set.Ioc (-T) T)ᶜ, ‖Complex.exp (-a * (y : ℂ) ^ 2)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in (Set.Ioc (-T) T)ᶜ, T⁻¹ * (|y| * Real.exp (-a.re * y ^ 2)) := hmono
    _ = T⁻¹ * ∫ y in (Set.Ioc (-T) T)ᶜ, |y| * Real.exp (-a.re * y ^ 2) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ T⁻¹ * ∫ y : ℝ, |y| * Real.exp (-a.re * y ^ 2) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint_abs (ae_of_all _ fun _ ↦ by positivity))
          (inv_nonneg.mpr hT.le)
    _ = (∫ y : ℝ, |y| * Real.exp (-a.re * y ^ 2)) / T := by rw [div_eq_inv_mul]

end GaussianTail

/-! ### 3. One-Dimensional Complex Stationary Phase -/

section ComplexStationaryPhase

private lemma norm_integral_cexp_sub_gaussian_Ioc_le {ε c M c₀ k : ℝ} {φ : ℝ → ℂ} {a : ℂ}
    (ha_def : a = -(Complex.I / 2) * iteratedDeriv 2 φ 0)
    (hk_pos : 0 < k) (hM_nn : 0 ≤ M) (hc₀_c : c₀ ≤ c) (hc₀_a : c₀ ≤ a.re)
    (hI₃_int : Integrable (fun y : ℝ ↦ |y| ^ 3 * Real.exp (-c₀ * y ^ 2)))
    (him : ∀ σ ∈ Set.Icc (-ε) ε, c * σ ^ 2 ≤ (φ σ).im)
    (hM_taylor : ∀ σ ∈ Set.Icc (-ε) ε,
      ‖φ σ - ((σ : ℂ) ^ 2 / 2) * iteratedDeriv 2 φ 0‖ ≤ M * |σ| ^ 3)
    (hf_int : IntervalIntegrable (fun y : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * φ (y / Real.sqrt k))) volume
      (-(ε * Real.sqrt k)) (ε * Real.sqrt k))
    (hg_int : IntervalIntegrable (fun y : ℝ ↦ Complex.exp (-a * (y : ℂ) ^ 2)) volume
      (-(ε * Real.sqrt k)) (ε * Real.sqrt k))
    (hT_nn : -(ε * Real.sqrt k) ≤ ε * Real.sqrt k) :
    ‖∫ y in (-(ε * Real.sqrt k))..(ε * Real.sqrt k),
        (Complex.exp (Complex.I * (k : ℂ) * φ (y / Real.sqrt k)) -
          Complex.exp (-a * (y : ℂ) ^ 2))‖ ≤
      (M * ∫ y : ℝ, |y| ^ 3 * Real.exp (-c₀ * y ^ 2)) / Real.sqrt k := by
  let s : ℝ := Real.sqrt k
  let T : ℝ := ε * s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hk_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = k := Real.sq_sqrt hk_pos.le
  let f : ℝ → ℂ := fun σ ↦ Complex.exp (Complex.I * (k : ℂ) * φ σ)
  let g : ℝ → ℂ := fun y ↦ Complex.exp (-a * (y : ℂ) ^ 2)
  rw [intervalIntegral.integral_of_le hT_nn]
  have hint_diff : IntegrableOn (fun y : ℝ ↦ ‖f (y / s) - g y‖) (Set.Ioc (-T) T) :=
    (hf_int.1.sub hg_int.1).norm
  have hpt : ∀ y ∈ Set.Ioc (-T) T,
      ‖f (y / s) - g y‖ ≤ (M / s) * (|y| ^ 3 * Real.exp (-c₀ * y ^ 2)) := by
    intro y hy
    have hσ_mem : y / s ∈ Set.Icc (-ε) ε :=
      ⟨by rw [le_div_iff₀ hs_pos]; linarith [hy.1],
       by rw [div_le_iff₀ hs_pos]; linarith [hy.2]⟩
    let z₁ : ℂ := Complex.I * (k : ℂ) * φ (y / s)
    let z₂ : ℂ := -a * (y : ℂ) ^ 2
    have hz₁_re : z₁.re ≤ -c₀ * y ^ 2 := by
      have hcalc : z₁.re = -k * (φ (y / s)).im := by simp [z₁, Complex.mul_re]
      have h1 : c * (y / s) ^ 2 ≤ (φ (y / s)).im := him (y / s) hσ_mem
      have h2 : k * (c * (y / s) ^ 2) = c * y ^ 2 := by
        rw [div_pow, hs_sq]; field_simp [hk_pos.ne']
      rw [hcalc]
      nlinarith [sq_nonneg y]
    have hz₂_re : z₂.re ≤ -c₀ * y ^ 2 := by
      have hcalc : z₂.re = -a.re * y ^ 2 := by simp [z₂, sq, Complex.mul_re]
      rw [hcalc]
      nlinarith [sq_nonneg y]
    have hmax_re : max z₁.re z₂.re ≤ -c₀ * y ^ 2 := max_le hz₁_re hz₂_re
    have hz_diff : z₁ - z₂ =
        Complex.I * (k : ℂ) *
          (φ (y / s) - (((y / s : ℝ) : ℂ) ^ 2 / 2) * iteratedDeriv 2 φ 0) := by
      have hk_eq : (k : ℂ) * ((y / s : ℝ) : ℂ) ^ 2 = (y : ℂ) ^ 2 := by
        rw [Complex.ofReal_div, div_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, hs_sq]
        field_simp [Complex.ofReal_ne_zero.mpr hk_pos.ne']
      dsimp only [z₁, z₂]
      rw [ha_def]
      linear_combination (Complex.I / 2 * iteratedDeriv 2 φ 0) * hk_eq
    have hnorm_diff : ‖z₁ - z₂‖ ≤ (M / s) * |y| ^ 3 := by
      rw [hz_diff, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hk_pos.le]
      have htay := hM_taylor (y / s) hσ_mem
      have hpow : k * (M * |y / s| ^ 3) = (M / s) * |y| ^ 3 := by
        rw [abs_div, abs_of_pos hs_pos, div_pow, ← hs_sq]
        field_simp [hs_ne]
      exact (mul_le_mul_of_nonneg_left htay hk_pos.le).trans_eq hpow
    have hexp_diff : ‖f (y / s) - g y‖ ≤ Real.exp (-c₀ * y ^ 2) * ((M / s) * |y| ^ 3) :=
      (norm_cexp_sub_cexp_le z₁ z₂).trans
        (mul_le_mul (Real.exp_le_exp.mpr hmax_re) hnorm_diff (norm_nonneg _)
          (Real.exp_pos _).le)
    exact hexp_diff.trans_eq (by ring)
  calc ‖∫ y in Set.Ioc (-T) T, (f (y / s) - g y)‖
      ≤ ∫ y in Set.Ioc (-T) T, ‖f (y / s) - g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Ioc (-T) T, (M / s) * (|y| ^ 3 * Real.exp (-c₀ * y ^ 2)) :=
        setIntegral_mono_on hint_diff (hI₃_int.const_mul (M / s)).integrableOn
          measurableSet_Ioc hpt
    _ = (M / s) * ∫ y in Set.Ioc (-T) T, |y| ^ 3 * Real.exp (-c₀ * y ^ 2) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (M / s) * ∫ y : ℝ, |y| ^ 3 * Real.exp (-c₀ * y ^ 2) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hI₃_int (ae_of_all _ fun _ ↦ by positivity))
          (div_nonneg hM_nn hs_pos.le)
    _ = (M * ∫ y : ℝ, |y| ^ 3 * Real.exp (-c₀ * y ^ 2)) / s := by ring

/-- Explicit-constant quantitative 1D complex stationary phase estimate on $[-\varepsilon,
\varepsilon]$ around a nondegenerate critical point at $0$ with $\mathrm{Im}\,\varphi''(0) > 0$:
for $C_2 = \bigl(\pi / (-\tfrac{\mathrm{i}}{2} \varphi''(0))\bigr)^{1/2} \neq 0$, there exists
$C_3 > 0$ such that
$\bigl\|\int_{-\varepsilon}^{\varepsilon} \mathrm{e}^{\mathrm{i} k \varphi(\sigma)}\,
\mathrm{d}\sigma - C_2 / \sqrt{k}\bigr\| \le C_3 / k$ for all $k \ge 1$. -/
theorem norm_integral_cexp_sub_explicit_gaussian_le {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 3 φ (Set.Icc (-ε) ε)) (hφ0 : φ 0 = 0)
    (hd1 : deriv φ 0 = 0) (hd2 : 0 < (iteratedDeriv 2 φ 0).im)
    (him : ∀ σ ∈ Set.Icc (-ε) ε, c * σ ^ 2 ≤ (φ σ).im) :
    let C₂ : ℂ := (↑Real.pi / (-(Complex.I / 2) * iteratedDeriv 2 φ 0)) ^ (1 / 2 : ℂ)
    C₂ ≠ 0 ∧ ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ k : ℝ, 1 ≤ k →
      ‖(∫ σ in (-ε)..ε, Complex.exp (Complex.I * (k : ℂ) * φ σ)) -
        C₂ / (Real.sqrt k : ℂ)‖ ≤ C₃ / k := by
  -- Step 1: set up the Gaussian coefficient `a`, its integral `C₂`, and the Taylor bound `M`.
  let a : ℂ := -(Complex.I / 2) * iteratedDeriv 2 φ 0
  have ha_re : a.re = (iteratedDeriv 2 φ 0).im / 2 := by
    simp [a]
    ring
  have ha_pos : 0 < a.re := by rw [ha_re]; exact half_pos hd2
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha_pos; exact lt_irrefl 0 ha_pos
  let C₂ : ℂ := (↑Real.pi / a) ^ (1 / 2 : ℂ)
  have hC₂_ne : C₂ ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ha_ne))
  have hC₂_eq : ∫ y : ℝ, Complex.exp (-a * (y : ℂ) ^ 2) = C₂ :=
    integral_gaussian_complex ha_pos
  obtain ⟨M, hM_nn, hM_taylor⟩ := exists_norm_sub_quadratic_taylor_le hε hφ hφ0 hd1
  let c₀ : ℝ := min c a.re
  have hc₀ : 0 < c₀ := lt_min hc ha_pos
  let I₃ : ℝ := ∫ y : ℝ, |y| ^ 3 * Real.exp (-c₀ * y ^ 2)
  let I₁ : ℝ := ∫ y : ℝ, |y| * Real.exp (-a.re * y ^ 2)
  have hI₃_int : Integrable (fun y : ℝ ↦ |y| ^ 3 * Real.exp (-c₀ * y ^ 2)) :=
    (integrable_rpow_mul_exp_neg_mul_sq hc₀ (by norm_num : (-1 : ℝ) < 3)).norm.congr
      (ae_of_all _ fun y ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow])
  refine ⟨hC₂_ne, M * I₃ + I₁ / ε + 1, by positivity, fun k hk ↦ ?_⟩
  -- Step 2: rescale `σ = y / √k` and split `C₂` into `(-T, T]` and its complement.
  have hk_pos : 0 < k := by linarith
  let s : ℝ := Real.sqrt k
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hk_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hsc_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  let T : ℝ := ε * s
  have hT_pos : 0 < T := mul_pos hε hs_pos
  let f : ℝ → ℂ := fun σ ↦ Complex.exp (Complex.I * (k : ℂ) * φ σ)
  let g : ℝ → ℂ := fun y ↦ Complex.exp (-a * (y : ℂ) ^ 2)
  have hsub_int : ∫ σ in (-ε)..ε, f σ = (s : ℂ)⁻¹ * ∫ y in (-T)..T, f (y / s) := by
    have hcomp := intervalIntegral.integral_comp_div (f := f) (a := -T) (b := T) hs_ne
    rw [show -T / s = -ε by dsimp [T]; field_simp [hs_ne],
      show T / s = ε by dsimp [T]; field_simp [hs_ne], Complex.real_smul] at hcomp
    rw [hcomp, ← mul_assoc, inv_mul_cancel₀ hsc_ne, one_mul]
  have hC₂_split : C₂ = (∫ y in (-T)..T, g y) + ∫ y in (Set.Ioc (-T) T)ᶜ, g y := by
    rw [← hC₂_eq, ← MeasureTheory.integral_add_compl measurableSet_Ioc
      (integrable_cexp_neg_mul_sq ha_pos), intervalIntegral.integral_of_le (by linarith)]
  have hf_cont : ContinuousOn (fun y : ℝ ↦ f (y / s)) (Set.Icc (-T) T) := by
    have hcont_φ : ContinuousOn φ (Set.Icc (-ε) ε) := hφ.continuousOn
    refine ContinuousOn.cexp
      (continuousOn_const.mul (hcont_φ.comp (continuous_id.div_const s).continuousOn ?_))
    intro y hy
    exact ⟨by rw [le_div_iff₀ hs_pos]; linarith [hy.1],
      by rw [div_le_iff₀ hs_pos]; linarith [hy.2]⟩
  have hf_int : IntervalIntegrable (fun y : ℝ ↦ f (y / s)) volume (-T) T :=
    hf_cont.intervalIntegrable_of_Icc (by linarith)
  have hg_int : IntervalIntegrable g volume (-T) T :=
    (by fun_prop : Continuous g).intervalIntegrable (-T) T
  have hdiff_eq : (∫ σ in (-ε)..ε, f σ) - C₂ / (s : ℂ) =
      (s : ℂ)⁻¹ * ((∫ y in (-T)..T, (f (y / s) - g y)) -
        ∫ y in (Set.Ioc (-T) T)ᶜ, g y) := by
    rw [hsub_int, hC₂_split, intervalIntegral.integral_sub hf_int hg_int, div_eq_inv_mul]
    ring
  -- Step 3: combine the main-interval Taylor remainder bound with the Gaussian tail bound.
  have hmain_err : ‖∫ y in (-T)..T, (f (y / s) - g y)‖ ≤ (M * I₃) / s :=
    norm_integral_cexp_sub_gaussian_Ioc_le rfl hk_pos hM_nn (min_le_left _ _) (min_le_right _ _)
      hI₃_int him hM_taylor hf_int hg_int (by linarith)
  have htail_err : ‖∫ y in (Set.Ioc (-T) T)ᶜ, g y‖ ≤ (I₁ / ε) / s := by
    refine (norm_setIntegral_compl_Ioc_cexp_neg_sq_le ha_pos hT_pos).trans_eq ?_
    dsimp [I₁, T]
    rw [div_div]
  rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  calc s⁻¹ * ‖(∫ y in (-T)..T, (f (y / s) - g y)) - ∫ y in (Set.Ioc (-T) T)ᶜ, g y‖
      ≤ s⁻¹ * (‖∫ y in (-T)..T, (f (y / s) - g y)‖ + ‖∫ y in (Set.Ioc (-T) T)ᶜ, g y‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hs_pos.le)
    _ ≤ s⁻¹ * ((M * I₃) / s + (I₁ / ε) / s) :=
        mul_le_mul_of_nonneg_left (add_le_add hmain_err htail_err) (inv_nonneg.mpr hs_pos.le)
    _ = (M * I₃ + I₁ / ε) / k := by
        rw [← hs_sq]; field_simp [hs_ne]
    _ ≤ (M * I₃ + I₁ / ε + 1) / k :=
        div_le_div_of_nonneg_right (by linarith) hk_pos.le

/-- Quantitative 1D complex stationary phase bound: there exist a nonzero constant $C_2 \neq 0$
and $C_3 > 0$ such that
$\bigl\|\int_{-\varepsilon}^{\varepsilon} \mathrm{e}^{\mathrm{i} k \varphi(\sigma)}\,
\mathrm{d}\sigma - C_2 / \sqrt{k}\bigr\| \le C_3 / k$ for all $k \ge 1$. -/
theorem norm_integral_cexp_sub_gaussian_le {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ 3 φ (Set.Icc (-ε) ε)) (hφ0 : φ 0 = 0) (hd1 : deriv φ 0 = 0)
    (hd2 : 0 < (iteratedDeriv 2 φ 0).im)
    (him : ∀ σ ∈ Set.Icc (-ε) ε, c * σ ^ 2 ≤ (φ σ).im) :
    ∃ C₂ : ℂ, C₂ ≠ 0 ∧ ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ k : ℝ, 1 ≤ k →
      ‖(∫ σ in (-ε)..ε, Complex.exp (Complex.I * (k : ℂ) * φ σ)) -
        C₂ / (Real.sqrt k : ℂ)‖ ≤ C₃ / k := by
  have h := norm_integral_cexp_sub_explicit_gaussian_le hε hc hφ hφ0 hd1 hd2 him
  exact ⟨_, h.1, h.2⟩

/-- Limit form of 1D complex stationary phase: as $k \to +\infty$,
$\sqrt{k} \int_{-\varepsilon}^{\varepsilon} \mathrm{e}^{\mathrm{i} k \varphi(\sigma)}\,
\mathrm{d}\sigma \to (\pi / (-\tfrac{\mathrm{i}}{2}\varphi''(0)))^{1/2}$. -/
theorem tendsto_complexStationaryPhase_one_dim {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 3 φ (Set.Icc (-ε) ε)) (hφ0 : φ 0 = 0)
    (hd1 : deriv φ 0 = 0) (hd2 : 0 < (iteratedDeriv 2 φ 0).im)
    (him : ∀ σ ∈ Set.Icc (-ε) ε, c * σ ^ 2 ≤ (φ σ).im) :
    Tendsto (fun k : ℝ ↦ (Real.sqrt k : ℂ) *
        ∫ σ in (-ε)..ε, Complex.exp (Complex.I * (k : ℂ) * φ σ))
      atTop (𝓝 ((↑Real.pi / (-(Complex.I / 2) * iteratedDeriv 2 φ 0)) ^ (1 / 2 : ℂ))) := by
  obtain ⟨_, C₃, _, hbound⟩ :=
    norm_integral_cexp_sub_explicit_gaussian_le hε hc hφ hφ0 hd1 hd2 him
  let C₂ : ℂ := (↑Real.pi / (-(Complex.I / 2) * iteratedDeriv 2 φ 0)) ^ (1 / 2 : ℂ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun k ↦
        (Real.sqrt_eq_rpow k).symm) :
      Tendsto (fun k : ℝ ↦ C₃ / Real.sqrt k) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  have hk_pos : 0 < k := by linarith
  have hs_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsc_ne : (Real.sqrt k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hrew : (Real.sqrt k : ℂ) * (∫ σ in (-ε)..ε, Complex.exp (Complex.I * (k : ℂ) * φ σ)) -
      C₂ = (Real.sqrt k : ℂ) *
        ((∫ σ in (-ε)..ε, Complex.exp (Complex.I * (k : ℂ) * φ σ)) - C₂ / (Real.sqrt k : ℂ)) := by
    field_simp [hsc_ne]
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  calc Real.sqrt k *
        ‖(∫ σ in (-ε)..ε, Complex.exp (Complex.I * (k : ℂ) * φ σ)) - C₂ / (Real.sqrt k : ℂ)‖
      ≤ Real.sqrt k * (C₃ / k) := mul_le_mul_of_nonneg_left (hbound k hk) hs_pos.le
    _ = C₃ / Real.sqrt k := by
        rw [mul_div_assoc', div_eq_div_iff hk_pos.ne' hs_pos.ne', mul_comm C₃ k, mul_right_comm,
          Real.mul_self_sqrt hk_pos.le, mul_comm]

end ComplexStationaryPhase

/-! ### 4. Laplace Minimum Integral Lower Bound -/

section LaplaceLowerBound

/-- Lower bound of order $k^{-1/2}$ for Laplace integrals near an interior minimum $s_1$ of a
nonnegative $C^2$ real phase $g$ with $g(s_1) = g'(s_1) = 0$. -/
theorem laplace_min_integral_lower_bound {s₁ δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc (s₁ - δ) (s₁ + δ))) (hg0 : g s₁ = 0)
    (hd1 : deriv g s₁ = 0) (hgnn : ∀ s ∈ Set.Icc (s₁ - δ) (s₁ + δ), 0 ≤ g s) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℝ, 1 ≤ k →
      c / Real.sqrt k ≤ ∫ s in (s₁ - δ)..(s₁ + δ), Real.exp (-k * g s) := by
  obtain ⟨C, hC_pos, hC_le⟩ := exists_abs_le_sq_of_contDiffOn_two hδ hg hg0 hd1
  let δ₀ : ℝ := δ * Real.sqrt C
  have hδ₀ : 0 < δ₀ := mul_pos hδ (Real.sqrt_pos.mpr hC_pos)
  let I₀ : ℝ := ∫ y in (-δ₀)..δ₀, Real.exp (-y ^ 2)
  have hI₀_pos : 0 < I₀ :=
    intervalIntegral.integral_pos (by linarith) (by fun_prop : Continuous _).continuousOn
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨by linarith, by linarith⟩, Real.exp_pos _⟩
  refine ⟨I₀ / Real.sqrt C, div_pos hI₀_pos (Real.sqrt_pos.mpr hC_pos), fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := by linarith
  have hkC_pos : 0 < k * C := mul_pos hk_pos hC_pos
  let r : ℝ := Real.sqrt (k * C)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hkC_pos
  have hr_ge : Real.sqrt C ≤ r :=
    Real.sqrt_le_sqrt (by nlinarith [hC_pos.le])
  have hr_eq : r = Real.sqrt k * Real.sqrt C := Real.sqrt_mul hk_pos.le C
  have hgauss_sub :
      ∫ s in (s₁ - δ)..(s₁ + δ), Real.exp (-k * (C * (s - s₁) ^ 2)) =
        r⁻¹ * ∫ y in (-δ * r)..(δ * r), Real.exp (-y ^ 2) := by
    have h1 := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ Real.exp (-k * (C * u ^ 2))) s₁ (a := s₁ - δ) (b := s₁ + δ)
    rw [show s₁ - δ - s₁ = -δ by ring, show s₁ + δ - s₁ = δ by ring] at h1
    have hfun : ∀ u : ℝ, Real.exp (-k * (C * u ^ 2)) = Real.exp (-(r * u) ^ 2) := fun u ↦ by
      congr 1; rw [mul_pow, Real.sq_sqrt hkC_pos.le]; ring
    have h2 := intervalIntegral.integral_comp_mul_left (fun y : ℝ ↦ Real.exp (-y ^ 2))
      (a := -δ) (b := δ) hr_pos.ne'
    rw [smul_eq_mul, mul_neg, show -(r * δ) = -δ * r by ring,
      show r * δ = δ * r by ring] at h2
    rw [h1]
    simp_rw [hfun]
    exact h2
  have hI₀_le : I₀ ≤ ∫ y in (-δ * r)..(δ * r), Real.exp (-y ^ 2) := by
    dsimp only [I₀]
    rw [intervalIntegral.integral_of_le (by linarith [hδ₀]),
      intervalIntegral.integral_of_le (by nlinarith [hδ, hr_pos])]
    refine setIntegral_mono_set ((by fun_prop : Continuous _).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) ?_
    exact (Set.Ioc_subset_Ioc (by nlinarith [hδ, hr_ge])
      (by nlinarith [hδ, hr_ge])).eventuallySubset
  have hg_mono :
      ∫ s in (s₁ - δ)..(s₁ + δ), Real.exp (-k * (C * (s - s₁) ^ 2)) ≤
        ∫ s in (s₁ - δ)..(s₁ + δ), Real.exp (-k * g s) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hg.continuousOn)).intervalIntegrable_of_Icc (by linarith))
      fun s hs ↦ Real.exp_le_exp.mpr ?_
    have hgs : g s ≤ C * (s - s₁) ^ 2 := by
      rw [← abs_of_nonneg (hgnn s hs)]
      exact hC_le s hs
    exact mul_le_mul_of_nonpos_left hgs (by linarith)
  calc (I₀ / Real.sqrt C) / Real.sqrt k
      = r⁻¹ * I₀ := by
        rw [hr_eq, div_div, mul_comm (Real.sqrt C), div_eq_inv_mul]
    _ ≤ r⁻¹ * ∫ y in (-δ * r)..(δ * r), Real.exp (-y ^ 2) :=
        mul_le_mul_of_nonneg_left hI₀_le (inv_nonneg.mpr hr_pos.le)
    _ = ∫ s in (s₁ - δ)..(s₁ + δ), Real.exp (-k * (C * (s - s₁) ^ 2)) := hgauss_sub.symm
    _ ≤ ∫ s in (s₁ - δ)..(s₁ + δ), Real.exp (-k * g s) := hg_mono

end LaplaceLowerBound

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Concrete stationary phase witness on $[-1, 1]$ with $\varphi(\sigma) = \mathrm{i}\sigma^2$:
$\sqrt{k}\int_{-1}^{1} \mathrm{e}^{-k\sigma^2}\,\mathrm{d}\sigma \to \sqrt{\pi}$. -/
theorem tendsto_complexStationaryPhase_one_dim_quad :
    Tendsto (fun k : ℝ ↦ (Real.sqrt k : ℂ) *
        ∫ σ in (-1 : ℝ)..1, Complex.exp (Complex.I * (k : ℂ) * (Complex.I * (σ : ℂ) ^ 2)))
      atTop (𝓝 ((↑Real.pi : ℂ) ^ (1 / 2 : ℂ))) := by
  let φ : ℝ → ℂ := fun σ ↦ Complex.I * (σ : ℂ) ^ 2
  have hof_cd : ContDiff ℝ 3 (fun σ : ℝ ↦ (σ : ℂ)) := Complex.ofRealCLM.contDiff.of_le le_top
  have hφ : ContDiffOn ℝ 3 φ (Set.Icc (-1 : ℝ) 1) :=
    (contDiff_const.mul (hof_cd.pow 2)).contDiffOn
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hd1 : deriv φ 0 = 0 := by
    have h0 : HasDerivAt (fun σ : ℝ ↦ (σ : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have hd : HasDerivAt φ (Complex.I * ((2 : ℕ) * (0 : ℂ) ^ (2 - 1) * 1)) 0 :=
      (h0.fun_pow 2).const_mul Complex.I
    simpa using hd.deriv
  have hd2 : iteratedDeriv 2 φ 0 = 2 * Complex.I := by
    have hderiv : deriv φ = fun σ : ℝ ↦ (2 * Complex.I) * (σ : ℂ) := by
      ext σ
      have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 σ := Complex.ofRealCLM.hasDerivAt
      have hsq : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) ((2 : ℕ) * (σ : ℂ) ^ (2 - 1) * 1) σ :=
        h0.fun_pow 2
      exact (hsq.const_mul Complex.I).deriv.trans (by norm_num; ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    have h0 : HasDerivAt (fun σ : ℝ ↦ (σ : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun σ : ℝ ↦ (2 * Complex.I) * (σ : ℂ)) (2 * Complex.I * 1) 0 :=
      h0.const_mul (2 * Complex.I)
    simpa using hlin.deriv
  have hd2_im : 0 < (iteratedDeriv 2 φ 0).im := by simp [hd2]
  have him : ∀ σ ∈ Set.Icc (-1 : ℝ) 1, 1 * σ ^ 2 ≤ (φ σ).im := fun σ _ ↦ by
    simp [φ, ← Complex.ofReal_pow]
  have hlim := tendsto_complexStationaryPhase_one_dim zero_lt_one zero_lt_one hφ hφ0 hd1 hd2_im him
  rwa [hd2, show -(Complex.I / 2) * (2 * Complex.I) = (1 : ℂ) by
    calc -(Complex.I / 2) * (2 * Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by simp, div_one] at hlim

/-- Concrete Laplace lower bound witness at a degenerate quartic minimum $g(s) = (s - 1)^4$. -/
theorem laplace_min_integral_lower_bound_quartic :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℝ, 1 ≤ k →
      c / Real.sqrt k ≤ ∫ s in (0 : ℝ)..2, Real.exp (-k * (s - 1) ^ 4) := by
  let g : ℝ → ℝ := fun s ↦ (s - 1) ^ 4
  have hg : ContDiffOn ℝ 2 g (Set.Icc (1 - 1) (1 + 1)) := by fun_prop
  have hg0 : g 1 = 0 := by simp [g]
  have hd1 : deriv g 1 = 0 := by
    have hd : HasDerivAt g ((4 : ℕ) * (1 - 1 : ℝ) ^ (4 - 1) * 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sub_const 1).fun_pow 4
    simpa using hd.deriv
  have hgnn : ∀ s ∈ Set.Icc (1 - 1 : ℝ) (1 + 1), 0 ≤ g s := fun s _ ↦ by positivity
  have h := laplace_min_integral_lower_bound (s₁ := 1) (δ := 1) zero_lt_one hg hg0 hd1 hgnn
  simpa [g, show (1 - 1 : ℝ) = 0 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num] using h

end Witnesses

end PaperLib.Asymptotics
