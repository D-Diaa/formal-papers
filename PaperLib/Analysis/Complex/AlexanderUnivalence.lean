/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Alexander's Univalence Criterion and Cauchy Contour Coefficient Identities

This module establishes J. W. Alexander II's classical univalence criterion on the open unit
disk together with Cauchy contour integral formulas for power series coefficients and simple poles
on concentric annuli, proved under standard Lean axioms.

## Main declarations

* `Complex.injectiveOn_ball_of_re_one_sub_mul_deriv_pos`: close-to-convexity univalence
  criterion with respect to $-\log(1 - z)$: if $f$ is holomorphic on $B(0, 1)$ and
  $\mathrm{Re}((1 - z) f'(z)) > 0$ for all $z \in B(0, 1)$, then $f$ is injective on $B(0, 1)$.
* `Complex.re_one_sub_mul_deriv_pos_of_alexander`: if $f(z) = \sum_{q=0}^{\infty} a_{q+1} z^{q+1}$
  on $B(0, 1)$ with $a_1 \ne 0$ and
  $\sum_{q=0}^{\infty} \|(q + 1) a_{q+1} - (q + 2) a_{q+2}\| \le \|a_1\|$, then
  $\mathrm{Re}((1 - z) f'(z) / a_1) > 0$ on $B(0, 1)$.
* `Complex.alexander_injectiveOn_ball`: Alexander's univalence theorem: a convergent power series
  $f(z) = \sum_{q=0}^{\infty} a_{q+1} z^{q+1}$ on $B(0, 1)$ satisfying $a_1 \ne 0$ and
  $\sum_{q=0}^{\infty} \|(q + 1) a_{q+1} - (q + 2) a_{q+2}\| \le \|a_1\|$ is injective on
  $B(0, 1)$.
* `Complex.circleIntegral_powerSeries_coeff_div`: Cauchy coefficient extraction
  $(2\pi i)^{-1} \oint_{|z|=\varepsilon} g(z) z^{-(S+1)}\,dz = c_S$ for a power series
  $g(z) = \sum_{n=0}^{\infty} c_n z^n$ on $B(0, R)$ with $0 < \varepsilon < R$.
* `Complex.circleIntegral_simplePole_annulus`: residue evaluation across concentric circles
  $(2\pi i)^{-1} \oint_{|z|=R} (g(z)/h(z))\,dz - (2\pi i)^{-1} \oint_{|z|=r} (g(z)/h(z))\,dz$
  equals $g(z_0) / h'(z_0)$ when $z_0$ is the unique root of $h$ in $\overline{B}(0, R)$,
  $r < \|z_0\| < R$, and $h'(z_0) \ne 0$.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Complex

/-! ### Close-to-convexity with respect to $-\log(1 - z)$ -/

/-- Image domain of the open unit disk under $z \mapsto -\log(1 - z)$:
$\{w \in \mathbb{C} : |\mathrm{Im}\,w| < \pi/2 \text{ and } -\log 2 < \mathrm{Re}\,w +
\log(\cos(\mathrm{Im}\,w))\}$. -/
private def logOneSubDomain : Set ℂ :=
  {w : ℂ | |w.im| < Real.pi / 2 ∧ -Real.log 2 < w.re + Real.log (Real.cos w.im)}

/-- Inverse map $w \mapsto 1 - e^{-w}$ of $z \mapsto -\log(1 - z)$. -/
private def oneSubExpNeg (w : ℂ) : ℂ := 1 - Complex.exp (-w)

private lemma oneSubExpNeg_mem_ball {w : ℂ} (hw : w ∈ logOneSubDomain) :
    oneSubExpNeg w ∈ Metric.ball (0 : ℂ) 1 := by
  rcases hw with ⟨him, hre⟩
  rw [Metric.mem_ball, dist_zero_right]
  have him' : w.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [abs_lt] at him
    exact ⟨by linarith [him.1], him.2⟩
  have hcos : 0 < Real.cos w.im := Real.cos_pos_of_mem_Ioo him'
  have hlog : Real.log (Real.exp (-w.re)) < Real.log (2 * Real.cos w.im) := by
    rw [Real.log_exp, Real.log_mul (by positivity) hcos.ne']
    linarith
  have hexp : Real.exp (-w.re) < 2 * Real.cos w.im :=
    (Real.log_lt_log_iff (Real.exp_pos _) (by positivity)).mp hlog
  have hexp_pos : 0 < Real.exp (-w.re) := Real.exp_pos _
  have hsq : Complex.normSq (oneSubExpNeg w) < 1 := by
    have hre_exp : (Complex.exp (-w)).re = Real.exp (-w.re) * Real.cos w.im := by
      simp [Complex.exp_re]
    have hns_exp : Complex.normSq (Complex.exp (-w)) = Real.exp (-w.re) * Real.exp (-w.re) := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
      simp [sq]
    have hexpand : Complex.normSq (1 - Complex.exp (-w)) =
        1 - 2 * (Complex.exp (-w)).re + Complex.normSq (Complex.exp (-w)) := by
      simp [Complex.normSq_apply]
      ring
    rw [oneSubExpNeg, hexpand, hre_exp, hns_exp]
    nlinarith
  have hsq1 : ‖oneSubExpNeg w‖ ^ 2 < 1 ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using hsq
  nlinarith [norm_nonneg (oneSubExpNeg w)]

private lemma one_sub_re_pos_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 - z).re := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hre : z.re ≤ ‖z‖ := le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z)
  simp only [sub_re, one_re]
  linarith

private lemma neg_log_one_sub_mem_logOneSubDomain {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    -Complex.log (1 - z) ∈ logOneSubDomain := by
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hre_pos : 0 < (1 - z).re := one_sub_re_pos_of_mem_ball hz
  have hne : 1 - z ≠ 0 := fun h ↦ by simp [h] at hre_pos
  have hnorm_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hne
  have him : |(-Complex.log (1 - z)).im| < Real.pi / 2 := by
    rw [neg_im, abs_neg, Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
  refine ⟨him, ?_⟩
  have him' : (-Complex.log (1 - z)).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [abs_lt] at him
    exact ⟨by linarith [him.1], him.2⟩
  have hcos_pos : 0 < Real.cos (-Complex.log (1 - z)).im := Real.cos_pos_of_mem_Ioo him'
  have hcos_eq : ‖1 - z‖ * Real.cos (-Complex.log (1 - z)).im = (1 - z).re := by
    simp [Complex.log_im, Real.cos_neg, Complex.norm_mul_cos_arg]
  have hsq : ‖1 - z‖ ^ 2 < 2 * (1 - z).re := by
    rw [← Complex.normSq_eq_norm_sq]
    have h1 : Complex.normSq (1 - z) = 1 - 2 * z.re + ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    have hzsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    simp only [sub_re, one_re] at *
    linarith
  have hlt : ‖1 - z‖ < 2 * Real.cos (-Complex.log (1 - z)).im := by
    nlinarith
  have hlog : Real.log ‖1 - z‖ < Real.log (2 * Real.cos (-Complex.log (1 - z)).im) :=
    Real.log_lt_log hnorm_pos hlt
  rw [Real.log_mul (by positivity) hcos_pos.ne'] at hlog
  simp only [neg_re, Complex.log_re]
  linarith

private lemma oneSubExpNeg_neg_log_one_sub {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    oneSubExpNeg (-Complex.log (1 - z)) = z := by
  have hre_pos : 0 < (1 - z).re := one_sub_re_pos_of_mem_ball hz
  have hne : 1 - z ≠ 0 := fun h ↦ by simp [h] at hre_pos
  simp [oneSubExpNeg, Complex.exp_log hne]

private lemma concaveOn_log_cos :
    ConcaveOn ℝ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (fun y ↦ Real.log (Real.cos y)) := by
  set D : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hD_open : IsOpen D := isOpen_Ioo
  have hD_conv : Convex ℝ D := convex_Ioo _ _
  have hderiv1 : ∀ y ∈ D,
      HasDerivAt (fun x ↦ Real.log (Real.cos x)) (-Real.sin y / Real.cos y) y := by
    intro y hy
    have hcos : Real.cos y ≠ 0 := (Real.cos_pos_of_mem_Ioo hy).ne'
    convert (Real.hasDerivAt_cos y).log hcos using 1
  have hdiff1 : DifferentiableOn ℝ (fun x ↦ Real.log (Real.cos x)) D :=
    fun y hy ↦ (hderiv1 y hy).differentiableAt.differentiableWithinAt
  have heq_deriv : Set.EqOn (deriv (fun x ↦ Real.log (Real.cos x)))
      (fun x ↦ -Real.sin x / Real.cos x) D :=
    fun y hy ↦ (hderiv1 y hy).deriv
  have hderiv2 : ∀ y ∈ D,
      HasDerivAt (fun x ↦ -Real.sin x / Real.cos x) (-1 / Real.cos y ^ 2) y := by
    intro y hy
    have hcos : Real.cos y ≠ 0 := (Real.cos_pos_of_mem_Ioo hy).ne'
    convert ((Real.hasDerivAt_sin y).neg).div (Real.hasDerivAt_cos y) hcos using 1
    have htrig : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := Real.cos_sq_add_sin_sq y
    field_simp
    simp only [Pi.neg_apply]
    linarith
  have hdiff2 : DifferentiableOn ℝ (deriv (fun x ↦ Real.log (Real.cos x))) D := by
    intro y hy
    exact ((hderiv2 y hy).differentiableAt.differentiableWithinAt).congr heq_deriv (heq_deriv hy)
  refine concaveOn_of_deriv2_nonpos' hD_conv hdiff1 hdiff2 fun y hy ↦ ?_
  have h2 : deriv (deriv (fun x ↦ Real.log (Real.cos x))) y =
      deriv (fun x ↦ -Real.sin x / Real.cos x) y :=
    Filter.EventuallyEq.deriv_eq (heq_deriv.eventuallyEq_of_mem (hD_open.mem_nhds hy))
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, h2, (hderiv2 y hy).deriv]
  have hsq_pos : 0 < Real.cos y ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hy)
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hsq_pos.le

private lemma convex_logOneSubDomain : Convex ℝ logOneSubDomain := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rcases hw₁ with ⟨him₁, hre₁⟩
  rcases hw₂ with ⟨him₂, hre₂⟩
  have him₁' : w₁.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [abs_lt] at him₁
    exact ⟨by linarith [him₁.1], him₁.2⟩
  have him₂' : w₂.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [abs_lt] at him₂
    exact ⟨by linarith [him₂.1], him₂.2⟩
  have him_mem : (a • w₁ + b • w₂).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    simpa [add_im, smul_im, smul_eq_mul] using convex_Ioo _ _ him₁' him₂' ha hb hab
  refine ⟨?_, ?_⟩
  · rw [abs_lt]
    exact ⟨by linarith [him_mem.1], him_mem.2⟩
  · have hconc := concaveOn_log_cos.2 him₁' him₂' ha hb hab
    simp only [smul_eq_mul] at hconc
    simp only [add_re, smul_re, smul_eq_mul, add_im, smul_im]
    have hsum_log : a * (-Real.log 2) + b * (-Real.log 2) = -Real.log 2 := by
      linear_combination -Real.log 2 * hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have h1 : a * (-Real.log 2) < a * (w₁.re + Real.log (Real.cos w₁.im)) :=
        mul_lt_mul_of_pos_left hre₁ ha_pos
      have h2 : b * (-Real.log 2) ≤ b * (w₂.re + Real.log (Real.cos w₂.im)) :=
        mul_le_mul_of_nonneg_left hre₂.le hb
      linarith

/-- Close-to-convexity univalence criterion with respect to $-\log(1 - z)$: if $f$ is complex
differentiable on the open unit disk $B(0, 1)$ and $\mathrm{Re}((1 - z) f'(z)) > 0$ for every
$z \in B(0, 1)$, then $f$ is injective on $B(0, 1)$. -/
theorem injectiveOn_ball_of_re_one_sub_mul_deriv_pos {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ((1 - z) * deriv f z).re) :
    Set.InjOn f (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hfz
  by_contra hne
  set w₁ : ℂ := -Complex.log (1 - z₁)
  set w₂ : ℂ := -Complex.log (1 - z₂)
  have hw₁ : w₁ ∈ logOneSubDomain := neg_log_one_sub_mem_logOneSubDomain hz₁
  have hw₂ : w₂ ∈ logOneSubDomain := neg_log_one_sub_mem_logOneSubDomain hz₂
  have hγ0 : oneSubExpNeg w₁ = z₁ := oneSubExpNeg_neg_log_one_sub hz₁
  have hγ1 : oneSubExpNeg w₂ = z₂ := oneSubExpNeg_neg_log_one_sub hz₂
  have hw_ne : w₂ - w₁ ≠ 0 := by
    intro hsub
    have heq : w₁ = w₂ := (sub_eq_zero.mp hsub).symm
    exact hne (by rw [← hγ0, ← hγ1, heq])
  set ℓ : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) * w₁ + (t : ℂ) * w₂
  set γ : ℝ → ℂ := fun t ↦ oneSubExpNeg (ℓ t)
  have hℓ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ℓ t ∈ logOneSubDomain := by
    intro t ht
    have hsmul : ℓ t = (1 - t) • w₁ + t • w₂ := by
      simp [ℓ, Complex.real_smul]
    rw [hsmul]
    exact convex_logOneSubDomain hw₁ hw₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ht ↦ oneSubExpNeg_mem_ball (hℓ_mem t ht)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ ((1 - γ t) * (w₂ - w₁)) t := by
    intro t
    have hℓ_deriv : HasDerivAt ℓ (w₂ - w₁) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      convert ((h1.const_sub 1).mul_const w₁).add (h1.mul_const w₂) using 1
      ring
    have hψ_deriv : HasDerivAt oneSubExpNeg (Complex.exp (-ℓ t)) (ℓ t) := by
      refine ((hasDerivAt_neg (ℓ t)).cexp).const_sub 1 |>.congr_deriv ?_
      ring
    refine (hψ_deriv.scomp t hℓ_deriv).congr_deriv ?_
    simp only [γ, oneSubExpNeg, smul_eq_mul]
    ring
  set φ : ℝ → ℝ := fun t ↦ ((f (γ t) - f z₁) / (w₂ - w₁)).re
  set ψ : ℝ → ℝ := fun t ↦ ((1 - γ t) * deriv f (γ t)).re
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := by
    intro t ht
    have hf_at : DifferentiableAt ℂ f (γ t) :=
      hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hγ_mem t ht))
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (γ s))
        (((1 - γ t) * deriv f (γ t)) * (w₂ - w₁)) t := by
      refine (hf_at.hasDerivAt.scomp t (hγ_deriv t)).congr_deriv ?_
      simp only [smul_eq_mul]
      ring
    have hsub : HasDerivAt (fun s : ℝ ↦ (f (γ s) - f z₁) / (w₂ - w₁))
        ((((1 - γ t) * deriv f (γ t)) * (w₂ - w₁)) / (w₂ - w₁)) t :=
      (hcomp.sub_const (f z₁)).div_const (w₂ - w₁)
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsub).congr_deriv ?_
    simp [ψ, mul_div_cancel_right₀ _ hw_ne]
  have hγ_cont : Continuous γ := by
    unfold γ oneSubExpNeg ℓ
    continuity
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
    have hf'_cont : ContinuousOn (deriv f) (Metric.ball 0 1) :=
      (hf.deriv Metric.isOpen_ball).continuousOn
    refine Complex.continuous_re.comp_continuousOn ?_
    refine ContinuousOn.mul ?_ (hf'_cont.comp hγ_cont.continuousOn hγ_mem)
    exact (continuous_const.sub hγ_cont).continuousOn
  have hφ_deriv' : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt φ (ψ t) t := by
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hφ_deriv
  have hψ_int : IntervalIntegrable ψ volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hψ_cont
  have hint_eq : ∫ t in (0 : ℝ)..1, ψ t = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv' hψ_int
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, ψ t := by
    refine intervalIntegral.integral_pos zero_lt_one hψ_cont
      (fun t ht ↦ (hre (γ t) (hγ_mem t (Set.Ioc_subset_Icc_self ht))).le)
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
    exact hre (γ 0) (hγ_mem 0 (Set.left_mem_Icc.mpr zero_le_one))
  have hφ0 : φ 0 = 0 := by
    have h0 : γ 0 = z₁ := by simp [γ, ℓ, hγ0]
    simp [φ, h0]
  have hφ1 : φ 1 = 0 := by
    have h1 : γ 1 = z₂ := by simp [γ, ℓ, hγ1]
    simp [φ, h1, hfz]
  linarith

/-! ### Power series analyticity and term-by-term differentiation -/

private lemma hasFPowerSeriesOnBall_of_hasSum {c : ℕ → ℂ} {g : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hg : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (g z)) :
    HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal R) where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hrR : (r : ℝ) < R := by
      have hr' : ENNReal.ofReal (r : ℝ) < ENNReal.ofReal R := by simpa using hr
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hr'
    have hmem : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simp [Metric.mem_ball, abs_of_nonneg r.coe_nonneg, hrR]
    have hsum : Summable (fun n : ℕ ↦ c n * ((r : ℝ) : ℂ) ^ n) := (hg _ hmem).summable
    have htend : Tendsto (fun n : ℕ ↦ ‖c n * ((r : ℝ) : ℂ) ^ n‖) atTop (nhds 0) := by
      simpa using hsum.tendsto_atTop_zero.norm
    obtain ⟨C, hC⟩ := htend.bddAbove_range
    refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound C fun n ↦ ?_
    have hn : ‖c n * ((r : ℝ) : ℂ) ^ n‖ ≤ C := hC ⟨n, rfl⟩
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      abs_of_nonneg r.coe_nonneg] using hn
  r_pos := ENNReal.ofReal_pos.mpr hR
  hasSum := by
    intro y hy
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
    have hyR : y ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hy
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hg y hyR

private lemma hasSum_deriv_of_hasSum_powerSeries {c : ℕ → ℂ} {g : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hg : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (g z))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasSum (fun q : ℕ ↦ ((q + 1 : ℂ)) * c (q + 1) * z ^ q) (deriv g z) := by
  have hznorm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨r, hzr, hrR⟩ := exists_between hznorm
  obtain ⟨r₁, hrr₁, hr₁R⟩ := exists_between hrR
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  have hr₁_pos : 0 < r₁ := lt_trans hr_pos hrr₁
  have hr₁_mem : (r₁ : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simp [Metric.mem_ball, abs_of_nonneg hr₁_pos.le, hr₁R]
  have hsum_r₁ : Summable (fun n : ℕ ↦ c n * (r₁ : ℂ) ^ n) := (hg _ hr₁_mem).summable
  obtain ⟨C₀, hC₀⟩ := hsum_r₁.tendsto_atTop_zero.norm.bddAbove_range
  set C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hcoeff_bound : ∀ m : ℕ, ‖c (m + 1)‖ * r₁ ^ (m + 1) ≤ C := by
    intro m
    have hm : ‖c (m + 1) * (r₁ : ℂ) ^ (m + 1)‖ ≤ C₀ := hC₀ ⟨m + 1, rfl⟩
    have hm' : ‖c (m + 1)‖ * r₁ ^ (m + 1) ≤ C₀ := by
      simpa [norm_mul, norm_pow, abs_of_nonneg hr₁_pos.le] using hm
    exact le_trans hm' (le_max_left C₀ 0)
  set term : ℕ → ℂ → ℂ := fun n w ↦ c n * w ^ n
  set dterm : ℕ → ℂ → ℂ := fun n w ↦
    Nat.casesOn n 0 (fun m ↦ ((m + 1 : ℂ)) * c (m + 1) * w ^ m)
  set u : ℕ → ℝ := fun n ↦
    Nat.casesOn n 0 (fun m ↦ (C / r₁) * ((m + 1 : ℝ) * (r / r₁) ^ m))
  have hq_nonneg : 0 ≤ r / r₁ := div_nonneg hr_pos.le hr₁_pos.le
  have hq_lt : r / r₁ < 1 := (div_lt_one hr₁_pos).mpr hrr₁
  have hu_summable : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hs1 : Summable (fun m : ℕ ↦ (m : ℝ) * (r / r₁) ^ m) := by
      simpa [Real.norm_of_nonneg hq_nonneg] using
        summable_pow_mul_geometric_of_norm_lt_one 1
          (by simpa [Real.norm_of_nonneg hq_nonneg] using hq_lt)
    have hs2 : Summable (fun m : ℕ ↦ (r / r₁) ^ m) :=
      summable_geometric_of_lt_one hq_nonneg hq_lt
    have hs3 : Summable (fun m : ℕ ↦ (m + 1 : ℝ) * (r / r₁) ^ m) := by
      convert hs1.add hs2 using 1
      ext m
      ring
    simpa [u] using hs3.mul_left (C / r₁)
  have hderiv_term : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      HasDerivAt (term n) (dterm n w) w := by
    intro n w _
    cases n with
    | zero =>
      simpa [term, dterm] using hasDerivAt_const w (c 0)
    | succ m =>
      convert (hasDerivAt_pow (m + 1) w).const_mul (c (m + 1)) using 1
      simp only [dterm, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel_right]
      ring
  have hnorm_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r → ‖dterm n w‖ ≤ u n := by
    intro n w hw
    cases n with
    | zero => simp [dterm, u]
    | succ m =>
      have hwnorm : dist w 0 ≤ r := (Metric.mem_ball.mp hw).le
      rw [dist_zero_right] at hwnorm
      have hwpow : ‖w‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg w) hwnorm m
      have hc_le : ‖c (m + 1)‖ ≤ C / r₁ ^ (m + 1) :=
        (le_div_iff₀ (pow_pos hr₁_pos (m + 1))).mpr (hcoeff_bound m)
      have h1 : ‖dterm (m + 1) w‖ = (m + 1 : ℝ) * ‖c (m + 1)‖ * ‖w‖ ^ m := by
        simp only [dterm, norm_mul, norm_pow]
        norm_cast
      rw [h1]
      have h2 : (m + 1 : ℝ) * ‖c (m + 1)‖ * ‖w‖ ^ m ≤
          (m + 1 : ℝ) * (C / r₁ ^ (m + 1)) * r ^ m := by
        gcongr
      refine le_trans h2 ?_
      simp only [u, div_pow, pow_succ']
      field_simp
      exact le_rfl
  have hz_ball_r : z ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hzr
  have h0_ball_r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr_pos
  have h0_ball_R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  have htsum_deriv : HasDerivAt (fun w ↦ ∑' n : ℕ, term n w) (∑' n : ℕ, dterm n z) z :=
    hasDerivAt_tsum_of_isPreconnected hu_summable Metric.isOpen_ball
      (convex_ball (0 : ℂ) r).isPreconnected hderiv_term hnorm_le h0_ball_r
      (hg 0 h0_ball_R).summable hz_ball_r
  have hev : (fun w ↦ ∑' n : ℕ, term n w) =ᶠ[𝓝 z] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball_r] with w hw
    have hwR : w ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball hrR.le hw
    exact (hg w hwR).tsum_eq
  have hg_deriv : HasDerivAt g (∑' n : ℕ, dterm n z) z :=
    htsum_deriv.congr_of_eventuallyEq hev.symm
  have hdterm_summable : Summable (fun n : ℕ ↦ dterm n z) :=
    Summable.of_norm_bounded hu_summable (fun n ↦ hnorm_le n z hz_ball_r)
  have hsum_dterm : HasSum (fun n : ℕ ↦ dterm n z)
      (deriv g z + ∑ i ∈ Finset.range 1, dterm i z) := by
    rw [hg_deriv.deriv]
    simpa [dterm] using hdterm_summable.hasSum
  simpa [dterm] using (hasSum_nat_add_iff 1).mpr hsum_dterm

private def shiftSeq (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | q + 1 => a (q + 1)

@[simp]
private lemma shiftSeq_zero (a : ℕ → ℂ) : shiftSeq a 0 = 0 := rfl

@[simp]
private lemma shiftSeq_succ (a : ℕ → ℂ) (q : ℕ) : shiftSeq a (q + 1) = a (q + 1) := rfl

/-! ### Alexander's univalence theorem -/

/-- Under Alexander's coefficient bound
$\sum_{q=0}^{\infty} \|(q + 1) a_{q+1} - (q + 2) a_{q+2}\| \le \|a_1\|$ with $a_1 \ne 0$, the power
series $f(z) = \sum_{q=0}^{\infty} a_{q+1} z^{q+1}$ satisfies $\mathrm{Re}((1 - z) f'(z) / a_1) > 0$
throughout the open unit disk $B(0, 1)$. -/
theorem re_one_sub_mul_deriv_pos_of_alexander {a : ℕ → ℂ} {f : ℂ → ℂ}
    (ha1 : a 1 ≠ 0)
    (hsum_f : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun q : ℕ ↦ a (q + 1) * z ^ (q + 1)) (f z))
    (halex : Summable fun q : ℕ ↦ ‖((q + 1 : ℂ)) * a (q + 1) - ((q + 2 : ℂ)) * a (q + 2)‖)
    (halex_le : ∑' q : ℕ, ‖((q + 1 : ℂ)) * a (q + 1) - ((q + 2 : ℂ)) * a (q + 2)‖ ≤ ‖a 1‖)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((1 - z) * deriv f z / a 1).re := by
  have hsum_c : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ shiftSeq a n * w ^ n) (f w) := by
    intro w hw
    have h1 : HasSum (fun q : ℕ ↦ shiftSeq a (q + 1) * w ^ (q + 1)) (f w) := by
      simpa only [shiftSeq_succ] using hsum_f w hw
    have h2 : HasSum (fun n : ℕ ↦ shiftSeq a n * w ^ n)
        (f w + ∑ i ∈ Finset.range 1, shiftSeq a i * w ^ i) :=
      (hasSum_nat_add_iff 1).mp h1
    simpa only [Finset.sum_range_one, shiftSeq_zero, zero_mul, add_zero] using h2
  have hderiv_sum : HasSum (fun q : ℕ ↦ ((q + 1 : ℂ)) * a (q + 1) * z ^ q) (deriv f z) := by
    simpa only [shiftSeq_succ] using hasSum_deriv_of_hasSum_powerSeries zero_lt_one hsum_c hz
  set b : ℕ → ℂ := fun q ↦ ((q + 1 : ℂ)) * a (q + 1) * z ^ q
  set d : ℕ → ℂ := fun q ↦ ((q + 1 : ℂ)) * a (q + 1) - ((q + 2 : ℂ)) * a (q + 2)
  have hsum_mul : HasSum (fun q : ℕ ↦ (1 - z) * b q) ((1 - z) * deriv f z) :=
    hderiv_sum.mul_left (1 - z)
  have htend1 : Tendsto (fun N : ℕ ↦ ∑ q ∈ Finset.range N, (1 - z) * b q)
      atTop (nhds ((1 - z) * deriv f z)) :=
    hsum_mul.tendsto_sum_nat
  have htend_b : Tendsto b atTop (nhds 0) := hderiv_sum.summable.tendsto_atTop_zero
  have htend2 : Tendsto (fun N : ℕ ↦ ∑ q ∈ Finset.range N, (b q - b (q + 1)))
      atTop (nhds (a 1)) := by
    have htele : ∀ N : ℕ, ∑ q ∈ Finset.range N, (b q - b (q + 1)) = a 1 - b N := by
      intro N
      rw [Finset.sum_range_sub']
      simp [b]
    simp_rw [htele]
    simpa using tendsto_const_nhds.sub htend_b
  have hdiff_id : ∀ q : ℕ, d q * z ^ (q + 1) = (b q - b (q + 1)) - (1 - z) * b q := by
    intro q
    simp only [d, b, pow_succ', Nat.cast_add, Nat.cast_one]
    ring
  have htend_d : Tendsto (fun N : ℕ ↦ ∑ q ∈ Finset.range N, d q * z ^ (q + 1))
      atTop (nhds (a 1 - (1 - z) * deriv f z)) := by
    have hsum_eq : ∀ N : ℕ, ∑ q ∈ Finset.range N, d q * z ^ (q + 1) =
        (∑ q ∈ Finset.range N, (b q - b (q + 1))) - (∑ q ∈ Finset.range N, (1 - z) * b q) := by
      intro N
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ hdiff_id q
    simp_rw [hsum_eq]
    exact htend2.sub htend1
  have hznorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hd_summable_norm : Summable (fun q : ℕ ↦ ‖d q * z ^ (q + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) halex
    rw [norm_mul, norm_pow]
    have hpow : ‖z‖ ^ (q + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hznorm.le
    exact mul_le_of_le_one_right (norm_nonneg _) hpow
  have hsum_d : HasSum (fun q : ℕ ↦ d q * z ^ (q + 1)) (a 1 - (1 - z) * deriv f z) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hd_summable_norm).mpr htend_d
  set W : ℂ := a 1 - (1 - z) * deriv f z
  have hW_lt : ‖W‖ < ‖a 1‖ := by
    by_cases hz0 : z = 0
    · have hW0 : W = 0 := by
        exact hsum_d.unique (by simp [hz0])
      rw [hW0, norm_zero]
      exact norm_pos_iff.mpr ha1
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have ha1_pos : 0 < ‖a 1‖ := norm_pos_iff.mpr ha1
      have hW_le1 : ‖W‖ ≤ ∑' q : ℕ, ‖d q * z ^ (q + 1)‖ := by
        rw [← hsum_d.tsum_eq]
        exact norm_tsum_le_tsum_norm hd_summable_norm
      have hW_le2 : ∑' q : ℕ, ‖d q * z ^ (q + 1)‖ ≤ ∑' q : ℕ, ‖d q‖ * ‖z‖ := by
        refine Summable.tsum_le_tsum (fun q ↦ ?_) hd_summable_norm (halex.mul_right ‖z‖)
        rw [norm_mul, norm_pow]
        have hpow : ‖z‖ ^ (q + 1) ≤ ‖z‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg z) hznorm.le (Nat.le_add_left 1 q)
        rw [pow_one] at hpow
        exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      rw [tsum_mul_right] at hW_le2
      have hW_le3 : (∑' q : ℕ, ‖d q‖) * ‖z‖ ≤ ‖a 1‖ * ‖z‖ :=
        mul_le_mul_of_nonneg_right halex_le (norm_nonneg z)
      have hW_lt4 : ‖a 1‖ * ‖z‖ < ‖a 1‖ * 1 :=
        mul_lt_mul_of_pos_left hznorm ha1_pos
      linarith
  have hdiv_lt : ‖W / a 1‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr ha1)).mpr hW_lt
  have hre_W : (W / a 1).re < 1 :=
    lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) hdiv_lt
  have hdecomp : (1 - z) * deriv f z / a 1 = 1 - W / a 1 := by
    simp only [W]
    field_simp
    ring
  rw [hdecomp, sub_re, one_re]
  linarith

/-- J. W. Alexander II's univalence criterion (1915): if
$f(z) = \sum_{q=0}^{\infty} a_{q+1} z^{q+1}$ converges on $B(0, 1)$ with $a_1 \ne 0$ and
$\sum_{q=0}^{\infty} \|(q + 1) a_{q+1} - (q + 2) a_{q+2}\| \le \|a_1\|$, then $f$ is injective on
the open unit disk $B(0, 1)$. -/
theorem alexander_injectiveOn_ball {a : ℕ → ℂ} {f : ℂ → ℂ}
    (ha1 : a 1 ≠ 0)
    (hsum_f : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun q : ℕ ↦ a (q + 1) * z ^ (q + 1)) (f z))
    (halex : Summable fun q : ℕ ↦ ‖((q + 1 : ℂ)) * a (q + 1) - ((q + 2 : ℂ)) * a (q + 2)‖)
    (halex_le : ∑' q : ℕ, ‖((q + 1 : ℂ)) * a (q + 1) - ((q + 2 : ℂ)) * a (q + 2)‖ ≤ ‖a 1‖) :
    Set.InjOn f (Metric.ball 0 1) := by
  have hsum_c : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ shiftSeq a n * w ^ n) (f w) := by
    intro w hw
    have h1 : HasSum (fun q : ℕ ↦ shiftSeq a (q + 1) * w ^ (q + 1)) (f w) := by
      simpa only [shiftSeq_succ] using hsum_f w hw
    have h2 : HasSum (fun n : ℕ ↦ shiftSeq a n * w ^ n)
        (f w + ∑ i ∈ Finset.range 1, shiftSeq a i * w ^ i) :=
      (hasSum_nat_add_iff 1).mp h1
    simpa only [Finset.sum_range_one, shiftSeq_zero, zero_mul, add_zero] using h2
  have hp :
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (shiftSeq a)) 0
        (ENNReal.ofReal 1) :=
    hasFPowerSeriesOnBall_of_hasSum zero_lt_one hsum_c
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    refine hp.differentiableOn.mono fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hw
  set g : ℂ → ℂ := fun z ↦ f z / a 1
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf_diff.div_const (a 1)
  have hg_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ((1 - z) * deriv g z).re := by
    intro z hz
    have hdg : deriv g z = deriv f z / a 1 := deriv_div_const (a 1)
    rw [hdg, ← mul_div_assoc]
    exact re_one_sub_mul_deriv_pos_of_alexander ha1 hsum_f halex halex_le hz
  have hg_inj : Set.InjOn g (Metric.ball 0 1) :=
    injectiveOn_ball_of_re_one_sub_mul_deriv_pos hg_diff hg_re
  intro z₁ hz₁ z₂ hz₂ hfz
  apply hg_inj hz₁ hz₂
  simp [g, hfz]

/-! ### Cauchy contour coefficient and simple-pole formulas -/

/-- Cauchy contour integral formula extracting the $S$-th Taylor coefficient of a convergent power
series $g(z) = \sum_{n=0}^{\infty} c_n z^n$ on $B(0, R)$ along a circle of radius
$0 < \varepsilon < R$. -/
theorem circleIntegral_powerSeries_coeff_div {c : ℕ → ℂ} {g : ℂ → ℂ} {R ε : ℝ}
    (hε0 : 0 < ε) (hεR : ε < R)
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (g z))
    (S : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, ε), g z / z ^ (S + 1)) = c S := by
  have hR0 : 0 < R := lt_trans hε0 hεR
  have hp :
      HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal R) :=
    hasFPowerSeriesOnBall_of_hasSum hR0 hg
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R) := by
    simpa using hp.differentiableOn
  set ε_nn : NNReal := ⟨ε, hε0.le⟩
  have hg_closed : DifferentiableOn ℂ g (Metric.closedBall 0 ε_nn) :=
    hg_diff.mono (Metric.closedBall_subset_ball hεR)
  have hcauchy : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 ε_nn) 0 ε_nn :=
    hg_closed.hasFPowerSeriesOnBall hε0
  have heq_series : FormalMultilinearSeries.ofScalars ℂ c = cauchyPowerSeries g 0 ε_nn :=
    hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hcauchy.hasFPowerSeriesAt
  have heval := congr_arg (fun p ↦ p S (fun _ ↦ (1 : ℂ))) heq_series
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    cauchyPowerSeries_apply] at heval
  change c S = (2 * Real.pi * Complex.I)⁻¹ *
    (∮ z in C(0, ε), (1 / (z - 0)) ^ S * ((z - 0)⁻¹ * g z)) at heval
  rw [heval]
  congr 1
  refine circleIntegral.integral_congr hε0.le fun z _ ↦ ?_
  simp only [sub_zero, pow_succ', div_eq_mul_inv]
  ring

/-- Residue evaluation of the difference of Cauchy contour integrals of $g(z)/h(z)$ along
concentric circles of radii $r < \|z_0\| < R$ when $g$ and $h$ are holomorphic on $B(0, R_1)$ with
$R < R_1$, $z_0$ is the unique root of $h$ in $\overline{B}(0, R)$, and $h'(z_0) \ne 0$. -/
theorem circleIntegral_simplePole_annulus {g h : ℂ → ℂ} {R₁ R r : ℝ} {z₀ : ℂ}
    (hr0 : 0 < r) (hrz : r < ‖z₀‖) (hzR : ‖z₀‖ < R) (hRR₁ : R < R₁)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R₁))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R₁))
    (hz₀_root : h z₀ = 0)
    (hh_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, z ≠ z₀ → h z ≠ 0)
    (hh'_ne : deriv h z₀ ≠ 0) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, R), g z / h z) -
      (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), g z / h z) =
    g z₀ / deriv h z₀ := by
  have hR_pos : 0 < R := lt_trans (lt_trans hr0 hrz) hzR
  have hz₀_R₁ : z₀ ∈ Metric.ball (0 : ℂ) R₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  set h₁ : ℂ → ℂ := dslope h z₀
  have hh₁ : DifferentiableOn ℂ h₁ (Metric.ball 0 R₁) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hz₀_R₁)).mpr hh
  have hh₁_z₀ : h₁ z₀ = deriv h z₀ := dslope_same h z₀
  have hh_factor : ∀ z : ℂ, z ≠ z₀ → h z = (z - z₀) * h₁ z := by
    intro z hne
    have hsl : h₁ z = (z - z₀)⁻¹ * h z := by
      simp [h₁, dslope_of_ne h hne, slope, hz₀_root, smul_eq_mul]
    rw [hsl, mul_inv_cancel_left₀ (sub_ne_zero.mpr hne)]
  have hh₁_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, h₁ z ≠ 0 := by
    intro z hz
    by_cases hzeq : z = z₀
    · rw [hzeq, hh₁_z₀]
      exact hh'_ne
    · intro hzero
      have hhz : h z = 0 := by rw [hh_factor z hzeq, hzero, mul_zero]
      exact hh_ne z hz hzeq hhz
  set φ : ℂ → ℂ := fun z ↦ g z / h₁ z
  have hφ_closedR : DifferentiableOn ℂ φ (Metric.closedBall 0 R) :=
    (hg.mono (Metric.closedBall_subset_ball hRR₁)).div
      (hh₁.mono (Metric.closedBall_subset_ball hRR₁)) hh₁_ne
  have hR_eq : ∮ z in C(0, R), g z / h z = ∮ z in C(0, R), (z - z₀)⁻¹ • φ z := by
    refine circleIntegral.integral_congr hR_pos.le fun z hz ↦ ?_
    have hznorm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hzne : z ≠ z₀ := fun h ↦ by linarith [h ▸ hznorm]
    have hzcl : z ∈ Metric.closedBall (0 : ℂ) R := Metric.sphere_subset_closedBall hz
    have hh₁z : h₁ z ≠ 0 := hh₁_ne z hzcl
    rw [hh_factor z hzne]
    simp only [φ, smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  have hz₀_ballR : z₀ ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right] using hzR
  have hcauchyR : (∮ z in C(0, R), (z - z₀)⁻¹ • φ z) = (2 * Real.pi * Complex.I) • φ z₀ :=
    hφ_closedR.circleIntegral_sub_inv_smul hz₀_ballR
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hintR : (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, R), g z / h z) = g z₀ / deriv h z₀ := by
    rw [hR_eq, hcauchyR, smul_eq_mul, inv_mul_cancel_left₀ h2pi_ne]
    simp [φ, hh₁_z₀]
  have hr_sub_R : Metric.closedBall (0 : ℂ) r ⊆ Metric.closedBall (0 : ℂ) R :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hgh_closedr : DifferentiableOn ℂ (fun z ↦ g z / h z) (Metric.closedBall 0 r) := by
    refine (hg.mono (hr_sub_R.trans (Metric.closedBall_subset_ball hRR₁))).div
      (hh.mono (hr_sub_R.trans (Metric.closedBall_subset_ball hRR₁))) fun z hz ↦ ?_
    have hzne : z ≠ z₀ := by
      intro h
      have hle : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      linarith [h ▸ hle]
    exact hh_ne z (hr_sub_R hz) hzne
  have hgh_diffcl : DiffContOnCl ℂ (fun z ↦ g z / h z) (Metric.ball 0 r) :=
    ⟨hgh_closedr.mono Metric.ball_subset_closedBall,
      by simpa [closure_ball (0 : ℂ) hr0.ne'] using hgh_closedr.continuousOn⟩
  have hintr : ∮ z in C(0, r), g z / h z = 0 := hgh_diffcl.circleIntegral_eq_zero hr0.le
  rw [hintR, hintr, mul_zero, sub_zero]

end Complex
