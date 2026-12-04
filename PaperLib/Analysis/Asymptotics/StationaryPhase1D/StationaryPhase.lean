module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Defs.Filter

import PaperLib.Analysis.Asymptotics.StationaryPhase1D.Fresnel
import PaperLib.Analysis.Asymptotics.StationaryPhase1D.NonStationaryIBP
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Separation.Hausdorff

/-!
# Leading-Order 1D Stationary Phase on the Real Line

This module establishes the leading-order one-dimensional stationary phase theorems for $C^2$
phases and non-compactly-supported $C^1$ amplitudes—both for $L^1(\mathbb{R})$ Bochner integrals
and for conditionally convergent symmetric improper integrals $\lim_{R \to +\infty} \int_{-R}^R$—via
a three-scale decomposition into exterior rays, intermediate collars
$[x_0 \pm \delta, x_0 \pm M / \sqrt{\lambda}]$, and the rescaled compact core
$[x_0 - M / \sqrt{\lambda}, x_0 + M / \sqrt{\lambda}]$, without invoking the Morse lemma.

## Main declarations

* `Asymptotics.sqrt_mul_norm_intervalIntegral_rightCollar_le`
* `Asymptotics.sqrt_mul_norm_intervalIntegral_leftCollar_le`
* `Asymptotics.tendsto_sqrt_mul_intervalIntegral_core`
* `Asymptotics.tendsto_sqrt_mul_intervalIntegral_local_pos`
* `Asymptotics.tendsto_stationaryPhase1D_pos`
* `Asymptotics.tendsto_stationaryPhase1D_neg`
* `Asymptotics.tendsto_stationaryPhase1D_of_secondDeriv_pos_of_integrableOn`
* `Asymptotics.tendsto_stationaryPhase1D_of_secondDeriv_pos`
* `Asymptotics.tendsto_stationaryPhase1D_improper_pos`
* `Asymptotics.tendsto_stationaryPhase1D_improper_of_secondDeriv_pos`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Asymptotics

private lemma norm_cexp_I_mul_real (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma contDiff_one_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h : ContDiff ℝ (1 + 1) f := hf
  exact h.deriv'

private lemma log_le_two_mul_sqrt {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 2 * √t := by
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  have hlog : Real.log t = 2 * Real.log (√t) := by
    have hsq : t = (√t) ^ 2 := (Real.sq_sqrt ht.le).symm
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    push_cast; rfl
  rw [hlog]
  linarith [Real.log_le_sub_one_of_pos hs]

private lemma norm_cexp_I_sub_cexp_I_le (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤ |α - β| := by
  let g_exp : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have hderiv : ∀ t ∈ uIcc β α,
      HasDerivAt g_exp (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    exact (hd.cexp).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.I * Complex.exp (Complex.I * (t : ℂ)))
      volume β α :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.I * Complex.exp (Complex.I * (t : ℂ))).intervalIntegrable β α
  have hftc : g_exp α - g_exp β = ∫ t in β..α, Complex.I * Complex.exp (Complex.I * (t : ℂ)) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  dsimp only [g_exp] at hftc
  rw [hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ ?_).trans
    (by simp)
  rw [norm_mul, Complex.norm_I, one_mul, norm_cexp_I_mul_real]

/-- Quantitative right-collar oscillatory bound on $[x_0 + M / \sqrt{\lambda}, x_0 + \delta]$
near a nondegenerate local minimum $x_0$. -/
theorem sqrt_mul_norm_intervalIntegral_rightCollar_le {Ψ : ℝ → ℝ} {g : ℝ → ℂ}
    {x₀ b δ G₀ G₁ M lam : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (hM : 1 ≤ M)
    (hlam : (M / δ) ^ 2 < lam)
    (hΨ : ContDiff ℝ 2 Ψ) (hg : ContDiff ℝ 1 g) (hcrit : deriv Ψ x₀ = 0)
    (hdd_lo : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), b / 2 ≤ deriv (deriv Ψ) x)
    (hdd_hi : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), deriv (deriv Ψ) x ≤ 2 * b)
    (hg_hi : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ‖g x‖ ≤ G₀)
    (hdg_hi : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ‖deriv g x‖ ≤ G₁) :
    √lam * ‖∫ x in (x₀ + M / √lam)..(x₀ + δ),
        Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x‖ ≤
      10 * G₀ / (b * M) + 2 * G₀ / (b * δ * √lam) +
        4 * G₁ * √δ / (b * √(√lam)) := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt (sq_nonneg _) hlam
  have hs : 0 < √lam := Real.sqrt_pos.mpr hlam_pos
  have hss : 0 < √(√lam) := Real.sqrt_pos.mpr hs
  set r : ℝ := M / √lam
  have hr_pos : 0 < r := div_pos (by linarith) hs
  have hr_lt : r < δ := by
    have h1 : M / δ < √lam := by
      have hnn : 0 ≤ M / δ := div_nonneg (by linarith) hδ.le
      nlinarith [Real.sq_sqrt hlam_pos.le]
    rw [div_lt_iff₀ hδ] at h1
    rw [show r = M / √lam from rfl, div_lt_iff₀ hs]
    linarith
  have hab : x₀ + r ≤ x₀ + δ := by linarith
  have hsub : Icc (x₀ + r) (x₀ + δ) ⊆ Icc (x₀ - δ) (x₀ + δ) :=
    fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hdΨ_diff : Differentiable ℝ (deriv Ψ) := hΨ.differentiable_deriv_two
  have hdΨ_lb : ∀ x ∈ Icc (x₀ + r) (x₀ + δ), b / 2 * (x - x₀) ≤ deriv Ψ x := by
    intro x hx
    have hx0_le : x₀ ≤ x := by linarith [hx.1]
    have hsub_x : Icc x₀ x ⊆ Icc (x₀ - δ) (x₀ + δ) :=
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
    have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc x₀ x)
      (hdΨ_diff.continuous.continuousOn)
      (fun y _ ↦ (hdΨ_diff y).differentiableWithinAt)
      (fun y hy ↦ hdd_lo y (hsub_x (interior_subset hy)))
      x₀ (left_mem_Icc.mpr hx0_le) x (right_mem_Icc.mpr hx0_le) hx0_le
    linarith [hcrit]
  have hdΨ_pos : ∀ x ∈ Icc (x₀ + r) (x₀ + δ), 0 < deriv Ψ x := fun x hx ↦ by
    have : 0 < b / 2 * (x - x₀) := mul_pos (by positivity) (by linarith [hx.1])
    linarith [hdΨ_lb x hx]
  let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
  have hq_diff : ∀ x ∈ Icc (x₀ + r) (x₀ + δ), DifferentiableAt ℝ q x := fun x hx ↦
    (hg.differentiable one_ne_zero x).div
      (Complex.ofRealCLM.differentiableAt.comp x (hdΨ_diff x))
      (Complex.ofReal_ne_zero.mpr (hdΨ_pos x hx).ne')
  have hdq_cont : ContinuousOn (fun x ↦ deriv q x) (Icc (x₀ + r) (x₀ + δ)) := by
    have hdΨ_cont : Continuous (deriv Ψ) := hdΨ_diff.continuous
    have hddΨ_cont : Continuous (deriv (deriv Ψ)) :=
      (contDiff_one_deriv_of_two hΨ).continuous_deriv_one
    have hdg_cont : Continuous (deriv g) := hg.continuous_deriv_one
    refine (ContinuousOn.sub
      (hdg_cont.continuousOn.div (Complex.continuous_ofReal.comp hdΨ_cont).continuousOn
        fun x hx ↦ Complex.ofReal_ne_zero.mpr (hdΨ_pos x hx).ne')
      (hg.continuous.continuousOn.mul
        ((Complex.continuous_ofReal.comp hddΨ_cont).continuousOn.div
          ((Complex.continuous_ofReal.comp hdΨ_cont).pow 2).continuousOn
          fun x hx ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hdΨ_pos x hx).ne')))).congr
      fun x hx ↦ deriv_div_deriv_eq hΨ hg (hdΨ_pos x hx).ne'
  have hibp := norm_intervalIntegral_cexp_mul_le hab hlam_pos
    (fun x _ ↦ hΨ.differentiable (by norm_num) x)
    (fun x hx ↦ (hdΨ_pos x hx).ne') hq_diff
    (hg.continuous.intervalIntegrable _ _)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdq_cont.integrableOn_Icc)
  have hbnd_a : ‖g (x₀ + r)‖ / |deriv Ψ (x₀ + r)| ≤ 2 * G₀ / (b * r) := by
    have hmem : x₀ + r ∈ Icc (x₀ + r) (x₀ + δ) := left_mem_Icc.mpr hab
    rw [abs_of_pos (hdΨ_pos _ hmem)]
    calc
      ‖g (x₀ + r)‖ / deriv Ψ (x₀ + r)
          ≤ G₀ / (b / 2 * ((x₀ + r) - x₀)) :=
        div_le_div₀ hG₀ (hg_hi _ (hsub hmem)) (by rw [add_sub_cancel_left]; positivity)
          (hdΨ_lb _ hmem)
      _ = 2 * G₀ / (b * r) := by field_simp [hb.ne', hr_pos.ne']; ring
  have hbnd_b : ‖g (x₀ + δ)‖ / |deriv Ψ (x₀ + δ)| ≤ 2 * G₀ / (b * δ) := by
    have hmem : x₀ + δ ∈ Icc (x₀ + r) (x₀ + δ) := right_mem_Icc.mpr hab
    rw [abs_of_pos (hdΨ_pos _ hmem)]
    calc
      ‖g (x₀ + δ)‖ / deriv Ψ (x₀ + δ)
          ≤ G₀ / (b / 2 * ((x₀ + δ) - x₀)) :=
        div_le_div₀ hG₀ (hg_hi _ (hsub hmem)) (by rw [add_sub_cancel_left]; positivity)
          (hdΨ_lb _ hmem)
      _ = 2 * G₀ / (b * δ) := by field_simp [hb.ne', hδ.ne']; ring
  let maj : ℝ → ℝ := fun x ↦ 2 * G₁ / b * (x - x₀)⁻¹ + 8 * G₀ / b * ((x - x₀) ^ 2)⁻¹
  have hmaj_cont : ContinuousOn maj (uIcc (x₀ + r) (x₀ + δ)) := by
    rw [uIcc_of_le hab]
    refine ContinuousOn.add
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
        fun x hx ↦ by dsimp; linarith [hx.1]))
      (continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).pow 2).inv₀
        fun x hx ↦ pow_ne_zero 2 (by dsimp; linarith [hx.1])))
  have hdq_le : ∀ x ∈ Icc (x₀ + r) (x₀ + δ), ‖deriv q x‖ ≤ maj x := by
    intro x hx
    have hx_sub : 0 < x - x₀ := by linarith [hx.1]
    have hdΨ_x : b / 2 * (x - x₀) ≤ deriv Ψ x := hdΨ_lb x hx
    have hdd_pos : 0 < deriv (deriv Ψ) x := lt_of_lt_of_le (by positivity) (hdd_lo x (hsub hx))
    rw [deriv_div_deriv_eq hΨ hg (hdΨ_pos x hx).ne']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hdΨ_pos x hx),
      norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdd_pos,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 : ‖deriv g x‖ / deriv Ψ x ≤ 2 * G₁ / b * (x - x₀)⁻¹ := by
      calc
        ‖deriv g x‖ / deriv Ψ x ≤ G₁ / (b / 2 * (x - x₀)) :=
          div_le_div₀ hG₁ (hdg_hi x (hsub hx)) (by positivity) hdΨ_x
        _ = 2 * G₁ / b * (x - x₀)⁻¹ := by field_simp [hb.ne', hx_sub.ne']
    have h2 : ‖g x‖ * (deriv (deriv Ψ) x / (deriv Ψ x) ^ 2) ≤
        8 * G₀ / b * ((x - x₀) ^ 2)⁻¹ := by
      have hsq_le : (b / 2 * (x - x₀)) ^ 2 ≤ (deriv Ψ x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdΨ_x 2
      calc
        ‖g x‖ * (deriv (deriv Ψ) x / (deriv Ψ x) ^ 2)
            ≤ G₀ * (2 * b / (b / 2 * (x - x₀)) ^ 2) :=
          mul_le_mul (hg_hi x (hsub hx))
            (div_le_div₀ (by positivity) (hdd_hi x (hsub hx)) (by positivity) hsq_le)
            (by positivity) hG₀
        _ = 8 * G₀ / b * ((x - x₀) ^ 2)⁻¹ := by field_simp [hb.ne', hx_sub.ne']; ring
    dsimp only [maj]
    linarith
  have hmaj_int_le : ∫ x in (x₀ + r)..(x₀ + δ), ‖deriv q x‖ ≤
      2 * G₁ / b * (2 * √(δ * √lam)) + 8 * G₀ / b * (√lam / M) := by
    have hle1 : ∫ x in (x₀ + r)..(x₀ + δ), ‖deriv q x‖ ≤ ∫ x in (x₀ + r)..(x₀ + δ), maj x :=
      intervalIntegral.integral_mono_on hab
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdq_cont.norm.integrableOn_Icc)
        hmaj_cont.intervalIntegrable hdq_le
    have hprim : ∀ x ∈ uIcc (x₀ + r) (x₀ + δ),
        HasDerivAt (fun t ↦ 2 * G₁ / b * Real.log (t - x₀) - 8 * G₀ / b * (t - x₀)⁻¹)
          (maj x) x := by
      rw [uIcc_of_le hab]
      intro x hx
      have hx_ne : x - x₀ ≠ 0 := by linarith [hx.1]
      have hsub_d : HasDerivAt (fun t ↦ t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      have hlog_d : HasDerivAt (fun t ↦ Real.log (t - x₀)) ((x - x₀)⁻¹) x := by
        have hc := (Real.hasDerivAt_log hx_ne).comp x hsub_d
        simpa [Function.comp_def] using hc
      have hinv_d : HasDerivAt (fun t ↦ (t - x₀)⁻¹) (-((x - x₀) ^ 2)⁻¹) x :=
        (hsub_d.inv hx_ne).congr_deriv (by ring)
      refine ((hlog_d.const_mul (2 * G₁ / b)).sub (hinv_d.const_mul (8 * G₀ / b))).congr_deriv ?_
      dsimp only [maj]; ring
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hmaj_cont.intervalIntegrable
    rw [heval] at hle1
    simp only [add_sub_cancel_left] at hle1
    have hlog_le : Real.log δ - Real.log r ≤ 2 * √(δ * √lam) := by
      rw [← Real.log_div hδ.ne' hr_pos.ne']
      have hdiv_le : δ / r ≤ δ * √lam := by
        dsimp only [r]
        rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [mul_pos hδ hs]
      exact (Real.log_le_log (div_pos hδ hr_pos) hdiv_le).trans
        (log_le_two_mul_sqrt (mul_pos hδ hs))
    have hinv_le : r⁻¹ - δ⁻¹ ≤ √lam / M := by
      have hr_inv : r⁻¹ = √lam / M := by dsimp only [r]; rw [inv_div]
      rw [hr_inv]
      linarith [inv_pos.mpr hδ]
    have h1 : 2 * G₁ / b * Real.log δ - 8 * G₀ / b * δ⁻¹ -
        (2 * G₁ / b * Real.log r - 8 * G₀ / b * r⁻¹) =
        2 * G₁ / b * (Real.log δ - Real.log r) + 8 * G₀ / b * (r⁻¹ - δ⁻¹) := by ring
    rw [h1] at hle1
    exact hle1.trans (add_le_add
      (mul_le_mul_of_nonneg_left hlog_le (by positivity))
      (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
  have hsqrt_prod : √(δ * √lam) = √δ * √(√lam) := Real.sqrt_mul hδ.le (√lam)
  calc
    √lam * ‖∫ x in (x₀ + r)..(x₀ + δ),
        Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x‖
        ≤ √lam * (lam⁻¹ * (2 * G₀ / (b * r) + 2 * G₀ / (b * δ) +
            (2 * G₁ / b * (2 * √(δ * √lam)) + 8 * G₀ / b * (√lam / M)))) := by
      refine mul_le_mul_of_nonneg_left (hibp.trans ?_) hs.le
      exact mul_le_mul_of_nonneg_left (by linarith [hbnd_a, hbnd_b, hmaj_int_le])
        (inv_nonneg.mpr hlam_pos.le)
    _ = 10 * G₀ / (b * M) + 2 * G₀ / (b * δ * √lam) + 4 * G₁ * √δ / (b * √(√lam)) := by
      dsimp only [r]
      rw [hsqrt_prod]
      have hinv1 : lam⁻¹ = (√lam)⁻¹ ^ 2 := by
        rw [inv_pow, Real.sq_sqrt hlam_pos.le]
      have hinv2 : (√lam)⁻¹ = (√(√lam))⁻¹ ^ 2 := by
        rw [inv_pow, Real.sq_sqrt hs.le]
      have h1 : √lam * (lam⁻¹ * (2 * G₀ / (b * (M / √lam)))) = 2 * G₀ / (b * M) := by
        rw [hinv1]; field_simp [hb.ne', hs.ne', (by linarith : M ≠ 0)]
      have h2 : √lam * (lam⁻¹ * (2 * G₀ / (b * δ))) = 2 * G₀ / (b * δ * √lam) := by
        rw [hinv1]; field_simp [hb.ne', hδ.ne', hs.ne']
      have h3 : √lam * (lam⁻¹ * (2 * G₁ / b * (2 * (√δ * √(√lam))))) =
          4 * G₁ * √δ / (b * √(√lam)) := by
        have h3a : √lam * (lam⁻¹ * (2 * G₁ / b * (2 * (√δ * √(√lam))))) =
            (√lam)⁻¹ * (4 * G₁ * √δ * √(√lam) / b) := by
          rw [hinv1]; field_simp [hb.ne', hs.ne']; ring
        rw [h3a, hinv2]
        field_simp [hb.ne', hss.ne']
      have h4 : √lam * (lam⁻¹ * (8 * G₀ / b * (√lam / M))) = 8 * G₀ / (b * M) := by
        rw [hinv1]; field_simp [hb.ne', hs.ne', (by linarith : M ≠ 0)]
      linear_combination h1 + h2 + h3 + h4

/-- Quantitative left-collar oscillatory bound on $[x_0 - \delta, x_0 - M / \sqrt{\lambda}]$
near a nondegenerate local minimum $x_0$, obtained from the right-collar bound by reflection
$x \mapsto 2 x_0 - x$. -/
theorem sqrt_mul_norm_intervalIntegral_leftCollar_le {Ψ : ℝ → ℝ} {g : ℝ → ℂ}
    {x₀ b δ G₀ G₁ M lam : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (hM : 1 ≤ M)
    (hlam : (M / δ) ^ 2 < lam)
    (hΨ : ContDiff ℝ 2 Ψ) (hg : ContDiff ℝ 1 g) (hcrit : deriv Ψ x₀ = 0)
    (hdd_lo : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), b / 2 ≤ deriv (deriv Ψ) x)
    (hdd_hi : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), deriv (deriv Ψ) x ≤ 2 * b)
    (hg_hi : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ‖g x‖ ≤ G₀)
    (hdg_hi : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ‖deriv g x‖ ≤ G₁) :
    √lam * ‖∫ x in (x₀ - δ)..(x₀ - M / √lam),
        Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x‖ ≤
      10 * G₀ / (b * M) + 2 * G₀ / (b * δ * √lam) +
        4 * G₁ * √δ / (b * √(√lam)) := by
  let Ψr : ℝ → ℝ := fun y ↦ Ψ (2 * x₀ - y)
  let gr : ℝ → ℂ := fun y ↦ g (2 * x₀ - y)
  have hΨr : ContDiff ℝ 2 Ψr := hΨ.comp (contDiff_const.sub contDiff_id)
  have hgr : ContDiff ℝ 1 gr := hg.comp (contDiff_const.sub contDiff_id)
  have hsub_d : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * x₀ - t) (-1) y := fun y ↦ by
    simpa using (hasDerivAt_id y).const_sub (2 * x₀)
  have hdΨr : ∀ y : ℝ, deriv Ψr y = -deriv Ψ (2 * x₀ - y) := fun y ↦ by
    have hd := (HasDerivAt.comp y
      ((hΨ.differentiable (by norm_num) (2 * x₀ - y)).hasDerivAt) (hsub_d y)).deriv
    simpa [Ψr, Function.comp_def] using hd
  have hddΨr : ∀ y : ℝ, deriv (deriv Ψr) y = deriv (deriv Ψ) (2 * x₀ - y) := fun y ↦ by
    rw [funext hdΨr]
    have hdΨ : Differentiable ℝ (deriv Ψ) := hΨ.differentiable_deriv_two
    have hd := ((HasDerivAt.comp y (hdΨ (2 * x₀ - y)).hasDerivAt (hsub_d y)).neg).deriv
    simpa [Function.comp_def] using hd
  have hdgr : ∀ y : ℝ, deriv gr y = -deriv g (2 * x₀ - y) := fun y ↦ by
    have hd := (HasDerivAt.scomp y
      ((hg.differentiable one_ne_zero (2 * x₀ - y)).hasDerivAt) (hsub_d y)).deriv
    simpa [gr, Function.comp_def] using hd
  have hcrit_r : deriv Ψr x₀ = 0 := by
    rw [hdΨr, show 2 * x₀ - x₀ = x₀ by ring, hcrit, neg_zero]
  have hrefl_mem : ∀ y ∈ Icc (x₀ - δ) (x₀ + δ), 2 * x₀ - y ∈ Icc (x₀ - δ) (x₀ + δ) :=
    fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hright := sqrt_mul_norm_intervalIntegral_rightCollar_le hb hδ hG₀ hG₁ hM hlam
    hΨr hgr hcrit_r
    (fun y hy ↦ by rw [hddΨr]; exact hdd_lo _ (hrefl_mem y hy))
    (fun y hy ↦ by rw [hddΨr]; exact hdd_hi _ (hrefl_mem y hy))
    (fun y hy ↦ hg_hi _ (hrefl_mem y hy))
    (fun y hy ↦ by rw [hdgr, norm_neg]; exact hdg_hi _ (hrefl_mem y hy))
  have heq : (∫ y in (x₀ + M / √lam)..(x₀ + δ),
        Complex.exp (Complex.I * ((lam * Ψr y : ℝ) : ℂ)) * gr y) =
      ∫ x in (x₀ - δ)..(x₀ - M / √lam),
        Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x := by
    let F : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x
    change (∫ y in (x₀ + M / √lam)..(x₀ + δ), F (2 * x₀ - y)) =
      ∫ x in (x₀ - δ)..(x₀ - M / √lam), F x
    have h1 : (∫ y in (x₀ + M / √lam)..(x₀ + δ), F (2 * x₀ + -y)) =
        ∫ u in (-(x₀ + δ))..(-(x₀ + M / √lam)), F (2 * x₀ + u) :=
      intervalIntegral.integral_comp_neg (fun u ↦ F (2 * x₀ + u))
    have h2 : (∫ u in (-(x₀ + δ))..(-(x₀ + M / √lam)), F (2 * x₀ + u)) =
        ∫ x in (2 * x₀ + -(x₀ + δ))..(2 * x₀ + -(x₀ + M / √lam)), F x :=
      intervalIntegral.integral_comp_add_left F (2 * x₀)
    simp only [sub_eq_add_neg] at h1 ⊢
    rw [h1, h2]
    congr 1 <;> ring
  rwa [heq] at hright

/-- Rescaled compact-core limit on $[x_0 - M / \sqrt{\lambda}, x_0 + M / \sqrt{\lambda}]$ for any
fixed $M > 0$. -/
theorem tendsto_sqrt_mul_intervalIntegral_core {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₀ M : ℝ}
    (hM : 0 < M) (hΨ : ContDiff ℝ 2 Ψ) (hg : Continuous g) (hcrit : deriv Ψ x₀ = 0) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        ∫ x in (x₀ - M / √lam)..(x₀ + M / √lam),
          Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
      atTop
      (𝓝 (g x₀ * ∫ u in (-M)..M,
        Complex.exp (Complex.I * ((deriv (deriv Ψ) x₀ / 2 * u ^ 2 : ℝ) : ℂ)))) := by
  set b : ℝ := deriv (deriv Ψ) x₀
  let f : ℝ → ℝ := fun t ↦ Ψ (x₀ + t) - Ψ x₀ - b / 2 * t ^ 2
  have hf_diff : Differentiable ℝ f := by
    dsimp only [f]
    have h1 : Differentiable ℝ (fun t : ℝ ↦ Ψ (x₀ + t)) :=
      (hΨ.differentiable (by norm_num)).comp (differentiable_id.const_add x₀)
    exact (h1.sub (differentiable_const _)).sub ((differentiable_id.pow 2).const_mul (b / 2))
  have hdf : ∀ t : ℝ, deriv f t = deriv Ψ (x₀ + t) - b * t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ Ψ (x₀ + s)) (deriv Ψ (x₀ + t)) t := by
      have hc := (hΨ.differentiable (by norm_num) (x₀ + t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_add x₀)
      simpa [Function.comp_def] using hc
    have hd2 : HasDerivAt (fun s : ℝ ↦ b / 2 * s ^ 2) (b * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul (b / 2)).congr_deriv ?_
      ring
    exact ((hd1.sub_const (Ψ x₀)).sub hd2).deriv
  have hdf_diff : Differentiable ℝ (deriv f) := by
    rw [funext hdf]
    have hdΨ : Differentiable ℝ (deriv Ψ) := hΨ.differentiable_deriv_two
    exact (hdΨ.comp (differentiable_id.const_add x₀)).sub (differentiable_id.const_mul b)
  have hddf : ∀ t : ℝ, deriv (deriv f) t = deriv (deriv Ψ) (x₀ + t) - b := fun t ↦ by
    rw [funext hdf]
    have hdΨ : Differentiable ℝ (deriv Ψ) := hΨ.differentiable_deriv_two
    have hd1 : HasDerivAt (fun s : ℝ ↦ deriv Ψ (x₀ + s)) (deriv (deriv Ψ) (x₀ + t)) t := by
      have hc := (hdΨ (x₀ + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x₀)
      simpa [Function.comp_def] using hc
    have hd2 : HasDerivAt (fun s : ℝ ↦ b * s) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    exact (hd1.sub hd2).deriv
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [add_zero]; ring
  have hdf0 : deriv f 0 = 0 := by rw [hdf, add_zero, hcrit, mul_zero, sub_self]
  have hddΨ_cont : Continuous (deriv (deriv Ψ)) :=
    (contDiff_one_deriv_of_two hΨ).continuous_deriv_one
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℝ := 2 * M * (1 + ‖g x₀‖ * M ^ 2)
  have hK : 0 < K := by positivity
  set η : ℝ := ε / (2 * K)
  have hη : 0 < η := div_pos hε (by positivity)
  have hcont_dd : ContinuousAt (fun t : ℝ ↦ deriv (deriv Ψ) (x₀ + t)) 0 :=
    (hddΨ_cont.continuousAt).comp ((continuous_const.add continuous_id).continuousAt)
  rcases Metric.continuousAt_iff.mp hcont_dd η hη with ⟨r₁, hr₁_pos, hr₁⟩
  rcases Metric.continuousAt_iff.mp (hg.continuousAt (x := x₀)) η hη with ⟨r₂, hr₂_pos, hr₂⟩
  set r : ℝ := min r₁ r₂ / 2
  have hr_pos : 0 < r := half_pos (lt_min hr₁_pos hr₂_pos)
  have hr_lt₁ : r < r₁ := lt_of_lt_of_le (half_lt_self (lt_min hr₁_pos hr₂_pos)) (min_le_left _ _)
  have hr_lt₂ : r < r₂ := lt_of_lt_of_le (half_lt_self (lt_min hr₁_pos hr₂_pos)) (min_le_right _ _)
  have hf_taylor : ∀ t : ℝ, |t| ≤ r → |f t| ≤ η * t ^ 2 := by
    intro t ht
    have hddf_le : ∀ s ∈ Icc (-|t|) |t|, ‖deriv (deriv f) s‖ ≤ η := by
      intro s hs
      have hst : |s| ≤ |t| := abs_le.mpr hs
      have hs_abs : |s| < r₁ := (hst.trans ht).trans_lt hr_lt₁
      have hlt := hr₁ (show dist s 0 < r₁ by simpa [Real.dist_eq] using hs_abs)
      rw [Real.dist_eq, add_zero] at hlt
      rw [Real.norm_eq_abs, hddf s]
      exact hlt.le
    have h0_mem : (0 : ℝ) ∈ Icc (-|t|) |t| := ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
    have hdf_le : ∀ s ∈ Icc (-|t|) |t|, ‖deriv f s‖ ≤ η * |t| := by
      intro s hs
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hdf_diff z) hddf_le (convex_Icc (-|t|) |t|) h0_mem hs
      rw [hdf0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hη.le)
    have ht_mem : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
    have hmvt2 := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hf_diff z) hdf_le (convex_Icc (-|t|) |t|) h0_mem ht_mem
    rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt2
    simpa [mul_assoc, sq, sq_abs] using hmvt2
  refine ⟨(M / r) ^ 2 + 1, fun lam hlam_ge ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_le_of_lt (sq_nonneg (M / r)) (by linarith)
  have hs : 0 < √lam := Real.sqrt_pos.mpr hlam_pos
  have hMr_le : M / √lam ≤ r := by
    have h1 : M / r < √lam := by
      have hnn : 0 ≤ M / r := div_nonneg hM.le hr_pos.le
      nlinarith [Real.sq_sqrt hlam_pos.le]
    rw [div_lt_iff₀ hr_pos] at h1
    rw [div_le_iff₀ hs]
    linarith
  let A_fn : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.I * ((lam * (Ψ (x₀ + u / √lam) - Ψ x₀) : ℝ) : ℂ)) * g (x₀ + u / √lam)
  let B_fn : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((b / 2 * u ^ 2 : ℝ) : ℂ)) * g x₀
  have hcov : ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        (∫ x in (x₀ - M / √lam)..(x₀ + M / √lam),
          Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x) =
      ∫ u in (-M)..M, A_fn u := by
    let H : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((lam * (Ψ x - Ψ x₀) : ℝ) : ℂ)) * g x
    have hsub : (∫ u in (-M)..M, A_fn u) = ((√lam : ℝ) : ℂ) *
        ∫ x in (x₀ - M / √lam)..(x₀ + M / √lam), H x := by
      have h1 : (∫ u in (-M)..M, H (x₀ + u / √lam)) =
          ∫ v in (-M)..M, H ((√lam)⁻¹ * v + x₀) := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        congr 1; ring
      have h2 : (∫ v in (-M)..M, H ((√lam)⁻¹ * v + x₀)) =
          ((√lam)⁻¹)⁻¹ • ∫ x in ((√lam)⁻¹ * (-M) + x₀)..((√lam)⁻¹ * M + x₀), H x :=
        intervalIntegral.integral_comp_mul_add H (inv_ne_zero hs.ne') x₀
      change (∫ u in (-M)..M, H (x₀ + u / √lam)) = _
      rw [h1, h2, inv_inv, Complex.real_smul]
      congr 2 <;> ring
    rw [hsub]
    have hmul : Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        (∫ x in (x₀ - M / √lam)..(x₀ + M / √lam),
          Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x) =
        ∫ x in (x₀ - M / √lam)..(x₀ + M / √lam), H x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [H]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [mul_assoc, hmul]
  have hlim_eq : g x₀ * (∫ u in (-M)..M,
        Complex.exp (Complex.I * ((b / 2 * u ^ 2 : ℝ) : ℂ))) =
      ∫ u in (-M)..M, B_fn u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [B_fn]; ring
  rw [dist_eq_norm, hcov, hlim_eq]
  have hA_int : IntervalIntegrable A_fn volume (-M) M :=
    (by
      dsimp only [A_fn]
      have hΨc : Continuous Ψ := hΨ.continuous
      fun_prop : Continuous A_fn).intervalIntegrable (-M) M
  have hB_int : IntervalIntegrable B_fn volume (-M) M :=
    (by dsimp only [B_fn]; fun_prop : Continuous B_fn).intervalIntegrable (-M) M
  rw [← intervalIntegral.integral_sub hA_int hB_int]
  have hpt_le : ∀ u ∈ Ioc (-M) M, ‖A_fn u - B_fn u‖ ≤ η * (1 + ‖g x₀‖ * M ^ 2) := by
    intro u hu
    have hu_abs : |u| ≤ M := abs_le.mpr ⟨hu.1.le, hu.2⟩
    set t : ℝ := u / √lam
    have ht_abs : |t| ≤ r := by
      dsimp only [t]
      rw [abs_div, abs_of_pos hs]
      exact (div_le_div_of_nonneg_right hu_abs hs.le).trans hMr_le
    have ht_r₂ : dist (x₀ + t) x₀ < r₂ := by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact ht_abs.trans_lt hr_lt₂
    have hg_diff : ‖g (x₀ + t) - g x₀‖ ≤ η := by
      rw [← dist_eq_norm]
      exact (hr₂ ht_r₂).le
    have hphase_diff : |lam * (Ψ (x₀ + t) - Ψ x₀) - b / 2 * u ^ 2| ≤ η * M ^ 2 := by
      have hid : lam * (Ψ (x₀ + t) - Ψ x₀) - b / 2 * u ^ 2 = lam * f t := by
        dsimp only [f, t]
        have hsq : √lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
        have hterm : b / 2 * u ^ 2 = lam * (b / 2 * (u / √lam) ^ 2) := by
          rw [div_pow, hsq]
          field_simp [hlam_pos.ne']
        rw [hterm]
        ring
      rw [hid, abs_mul, abs_of_pos hlam_pos]
      calc
        lam * |f t| ≤ lam * (η * t ^ 2) :=
          mul_le_mul_of_nonneg_left (hf_taylor t ht_abs) hlam_pos.le
        _ = η * u ^ 2 := by
          dsimp only [t]
          rw [div_pow, Real.sq_sqrt hlam_pos.le]
          field_simp [hlam_pos.ne']
        _ ≤ η * M ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hη.le
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    have hdecomp : A_fn u - B_fn u =
        Complex.exp (Complex.I * ((lam * (Ψ (x₀ + t) - Ψ x₀) : ℝ) : ℂ)) * (g (x₀ + t) - g x₀) +
          (Complex.exp (Complex.I * ((lam * (Ψ (x₀ + t) - Ψ x₀) : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((b / 2 * u ^ 2 : ℝ) : ℂ))) * g x₀ := by
      dsimp only [A_fn, B_fn, t]; ring
    rw [hdecomp]
    calc
      ‖Complex.exp (Complex.I * ((lam * (Ψ (x₀ + t) - Ψ x₀) : ℝ) : ℂ)) * (g (x₀ + t) - g x₀) +
          (Complex.exp (Complex.I * ((lam * (Ψ (x₀ + t) - Ψ x₀) : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((b / 2 * u ^ 2 : ℝ) : ℂ))) * g x₀‖
          ≤ ‖Complex.exp (Complex.I * ((lam * (Ψ (x₀ + t) - Ψ x₀) : ℝ) : ℂ))‖ *
              ‖g (x₀ + t) - g x₀‖ +
            ‖Complex.exp (Complex.I * ((lam * (Ψ (x₀ + t) - Ψ x₀) : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((b / 2 * u ^ 2 : ℝ) : ℂ))‖ * ‖g x₀‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
      _ ≤ 1 * η + (η * M ^ 2) * ‖g x₀‖ := by
        rw [norm_cexp_I_mul_real]
        gcongr
        exact (norm_cexp_I_sub_cexp_I_le _ _).trans hphase_diff
      _ = η * (1 + ‖g x₀‖ * M ^ 2) := by ring
  have hint_le : ‖∫ u in (-M)..M, (A_fn u - B_fn u)‖ ≤
      ∫ u in (-M)..M, η * (1 + ‖g x₀‖ * M ^ 2) :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith) (Eventually.of_forall hpt_le)
      intervalIntegrable_const
  rw [intervalIntegral.integral_const, sub_neg_eq_add, show M + M = 2 * M by ring,
    smul_eq_mul] at hint_le
  have hval : 2 * M * (η * (1 + ‖g x₀‖ * M ^ 2)) = ε / 2 := by
    dsimp only [η, K]
    field_simp [hK.ne']
  linarith

/-- Local leading-order stationary phase limit on $[x_0 - \delta, x_0 + \delta]$ where
$\Psi'(x_0) = 0$ and $\frac{1}{2}\Psi''(x_0) \le \Psi''(x) \le 2\Psi''(x_0)$. -/
theorem tendsto_sqrt_mul_intervalIntegral_local_pos {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₀ δ : ℝ}
    (hδ : 0 < δ) (hΨ : ContDiff ℝ 2 Ψ) (hg : ContDiff ℝ 1 g)
    (hcrit : deriv Ψ x₀ = 0) (hconv : 0 < deriv (deriv Ψ) x₀)
    (hdd_lo : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), deriv (deriv Ψ) x₀ / 2 ≤ deriv (deriv Ψ) x)
    (hdd_hi : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), deriv (deriv Ψ) x ≤ 2 * deriv (deriv Ψ) x₀) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        ∫ x in (x₀ - δ)..(x₀ + δ),
          Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
      atTop
      (𝓝 (((√(2 * Real.pi / deriv (deriv Ψ) x₀) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * g x₀)) := by
  set b : ℝ := deriv (deriv Ψ) x₀
  set L : ℂ :=
    ((√(2 * Real.pi / b) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * g x₀
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv_one
  have hG₀_ex : ∃ G₀ ≥ 0, ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ‖g x‖ ≤ G₀ := by
    obtain ⟨m, _, hm⟩ := (isCompact_Icc (a := x₀ - δ) (b := x₀ + δ)).exists_isMaxOn
      ⟨x₀, by linarith, by linarith⟩ (hg.continuous.norm.continuousOn)
    exact ⟨max (‖g m‖) 0, le_max_right _ _, fun x hx ↦ (hm hx).trans (le_max_left _ _)⟩
  have hG₁_ex : ∃ G₁ ≥ 0, ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ‖deriv g x‖ ≤ G₁ := by
    obtain ⟨m, _, hm⟩ := (isCompact_Icc (a := x₀ - δ) (b := x₀ + δ)).exists_isMaxOn
      ⟨x₀, by linarith, by linarith⟩ (hdg_cont.norm.continuousOn)
    exact ⟨max (‖deriv g m‖) 0, le_max_right _ _, fun x hx ↦ (hm hx).trans (le_max_left _ _)⟩
  rcases hG₀_ex with ⟨G₀, hG₀, hg_hi⟩
  rcases hG₁_ex with ⟨G₁, hG₁, hdg_hi⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfres_lim := tendsto_intervalIntegral_cexp_I_mul_sq_atTop hconv
  have hmul_fres : Tendsto (fun M : ℝ ↦ g x₀ * ∫ u in (-M)..M,
      Complex.exp (Complex.I * ((b / 2 * u ^ 2 : ℝ) : ℂ))) atTop (𝓝 L) := by
    have h1 := tendsto_const_nhds (x := g x₀) |>.mul hfres_lim
    rwa [mul_comm (g x₀)] at h1
  rcases Metric.tendsto_atTop.mp hmul_fres (ε / 4) (by linarith) with ⟨M₁, hM₁⟩
  set M : ℝ := max (max M₁ 1) (80 * G₀ / (b * ε) + 1)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM_pos : 0 < M := by linarith
  have hM_fres : dist (g x₀ * ∫ u in (-M)..M,
      Complex.exp (Complex.I * ((b / 2 * u ^ 2 : ℝ) : ℂ))) L < ε / 4 :=
    hM₁ M ((le_max_left _ _).trans (le_max_left _ _))
  have hM_collar : 10 * G₀ / (b * M) < ε / 8 := by
    have h1 : 80 * G₀ / (b * ε) < M := by
      linarith [le_max_right (max M₁ 1) (80 * G₀ / (b * ε) + 1)]
    have h2 : 80 * G₀ < M * (b * ε) := (div_lt_iff₀ (by positivity)).mp h1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rcases Metric.tendsto_atTop.mp
    (tendsto_sqrt_mul_intervalIntegral_core hM_pos hΨ hg.continuous hcrit) (ε / 4) (by linarith)
    with ⟨Λ₁, hΛ₁⟩
  have h_rem_lim : Tendsto (fun lam : ℝ ↦
      2 * G₀ / (b * δ * √lam) + 4 * G₁ * √δ / (b * √(√lam))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun lam : ℝ ↦ 2 * G₀ / (b * δ * √lam)) atTop (𝓝 0) := by
      have : (fun lam : ℝ ↦ 2 * G₀ / (b * δ * √lam)) =
          fun lam : ℝ ↦ (2 * G₀ / (b * δ)) / √lam := by ext lam; ring
      rw [this]
      exact tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h2 : Tendsto (fun lam : ℝ ↦ 4 * G₁ * √δ / (b * √(√lam))) atTop (𝓝 0) := by
      have hss : Tendsto (fun lam : ℝ ↦ √(√lam)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
      have : (fun lam : ℝ ↦ 4 * G₁ * √δ / (b * √(√lam))) =
          fun lam : ℝ ↦ (4 * G₁ * √δ / b) / √(√lam) := by ext lam; ring
      rw [this]
      exact tendsto_const_nhds.div_atTop hss
    simpa using h1.add h2
  rcases Metric.tendsto_atTop.mp h_rem_lim (ε / 8) (by linarith) with ⟨Λ₂, hΛ₂⟩
  refine ⟨max (max Λ₁ Λ₂) ((M / δ) ^ 2 + 1), fun lam hlam_ge ↦ ?_⟩
  have hlam₁ : Λ₁ ≤ lam :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hlam_ge
  have hlam₂ : Λ₂ ≤ lam :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hlam_ge
  have hlam_col : (M / δ) ^ 2 < lam := by
    have := (le_max_right _ _).trans hlam_ge
    linarith
  have hlam_pos : 0 < lam := lt_of_le_of_lt (sq_nonneg _) hlam_col
  have hs : 0 < √lam := Real.sqrt_pos.mpr hlam_pos
  let F : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x
  have hF_cont : Continuous F := by
    dsimp only [F]
    have hΨc : Continuous Ψ := hΨ.continuous
    have hgc : Continuous g := hg.continuous
    fun_prop
  have hsplit : ∫ x in (x₀ - δ)..(x₀ + δ), F x =
      (∫ x in (x₀ - δ)..(x₀ - M / √lam), F x) +
      (∫ x in (x₀ - M / √lam)..(x₀ + M / √lam), F x) +
      (∫ x in (x₀ + M / √lam)..(x₀ + δ), F x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (x₀ - δ) (x₀ + M / √lam))
        (hF_cont.intervalIntegrable (x₀ + M / √lam) (x₀ + δ)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (x₀ - δ) (x₀ - M / √lam))
        (hF_cont.intervalIntegrable (x₀ - M / √lam) (x₀ + M / √lam))]
  let w : ℂ := ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ))
  have hw_norm : ‖w‖ = √lam := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_of_nonneg hs.le,
      show -Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ) = Complex.I * ((-(lam * Ψ x₀) : ℝ) : ℂ) by
        push_cast; ring,
      norm_cexp_I_mul_real, mul_one]
  have hcolL := sqrt_mul_norm_intervalIntegral_leftCollar_le
    (hb := hconv) hδ hG₀ hG₁ hM1 hlam_col hΨ hg hcrit hdd_lo hdd_hi hg_hi hdg_hi
  have hcolR := sqrt_mul_norm_intervalIntegral_rightCollar_le
    (hb := hconv) hδ hG₀ hG₁ hM1 hlam_col hΨ hg hcrit hdd_lo hdd_hi hg_hi hdg_hi
  have hrem_small : 2 * G₀ / (b * δ * √lam) + 4 * G₁ * √δ / (b * √(√lam)) < ε / 8 := by
    have hd := hΛ₂ lam hlam₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd
  have hcolL_lt : ‖w * ∫ x in (x₀ - δ)..(x₀ - M / √lam), F x‖ < ε / 4 := by
    rw [norm_mul, hw_norm]
    dsimp only [F]
    have : √lam * ‖∫ x in (x₀ - δ)..(x₀ - M / √lam),
        Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x‖ ≤
        10 * G₀ / (b * M) + (2 * G₀ / (b * δ * √lam) + 4 * G₁ * √δ / (b * √(√lam))) := by
      simpa only [add_assoc] using hcolL
    linarith
  have hcolR_lt : ‖w * ∫ x in (x₀ + M / √lam)..(x₀ + δ), F x‖ < ε / 4 := by
    rw [norm_mul, hw_norm]
    dsimp only [F]
    have : √lam * ‖∫ x in (x₀ + M / √lam)..(x₀ + δ),
        Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x‖ ≤
        10 * G₀ / (b * M) + (2 * G₀ / (b * δ * √lam) + 4 * G₁ * √δ / (b * √(√lam))) := by
      simpa only [add_assoc] using hcolR
    linarith
  have hcore_lt : dist (w * ∫ x in (x₀ - M / √lam)..(x₀ + M / √lam), F x)
      (g x₀ * ∫ u in (-M)..M, Complex.exp (Complex.I * ((b / 2 * u ^ 2 : ℝ) : ℂ))) < ε / 4 :=
    hΛ₁ lam hlam₁
  let I_fres : ℂ := g x₀ * ∫ u in (-M)..M, Complex.exp (Complex.I * ((b / 2 * u ^ 2 : ℝ) : ℂ))
  rw [dist_eq_norm, hsplit]
  have hdecomp : w * ((∫ x in (x₀ - δ)..(x₀ - M / √lam), F x) +
      (∫ x in (x₀ - M / √lam)..(x₀ + M / √lam), F x) +
      (∫ x in (x₀ + M / √lam)..(x₀ + δ), F x)) - L =
      (w * ∫ x in (x₀ - δ)..(x₀ - M / √lam), F x) +
      (w * ∫ x in (x₀ + M / √lam)..(x₀ + δ), F x) +
      ((w * ∫ x in (x₀ - M / √lam)..(x₀ + M / √lam), F x) - I_fres) +
      (I_fres - L) := by
    ring
  rw [hdecomp]
  have htri : ‖(w * ∫ x in (x₀ - δ)..(x₀ - M / √lam), F x) +
      (w * ∫ x in (x₀ + M / √lam)..(x₀ + δ), F x) +
      ((w * ∫ x in (x₀ - M / √lam)..(x₀ + M / √lam), F x) - I_fres) +
      (I_fres - L)‖ ≤
      ‖w * ∫ x in (x₀ - δ)..(x₀ - M / √lam), F x‖ +
      ‖w * ∫ x in (x₀ + M / √lam)..(x₀ + δ), F x‖ +
      dist (w * ∫ x in (x₀ - M / √lam)..(x₀ + M / √lam), F x) I_fres +
      dist I_fres L := by
    simp only [dist_eq_norm]
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact norm_add_le _ _
  linarith

private lemma exists_local_delta_and_exterior_bounds {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₀ x₁ x₂ c₀ : ℝ}
    (hx₁ : x₁ < x₀) (hx₂ : x₀ < x₂) (hc₀ : 0 < c₀)
    (hΨ : ContDiff ℝ 2 Ψ) (hg : ContDiff ℝ 1 g)
    (hconv : 0 < deriv (deriv Ψ) x₀)
    (hnonstat : ∀ x ∈ Icc x₁ x₂, deriv Ψ x = 0 → x = x₀)
    (hlb_left : ∀ x ∈ Iic x₁, c₀ ≤ |deriv Ψ x|)
    (hlb_right : ∀ x ∈ Ici x₂, c₀ ≤ |deriv Ψ x|)
    (hdq_left : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Iic x₁))
    (hdq_right : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Ici x₂)) :
    ∃ δ > 0, ∃ c_ext > 0,
      (∀ x ∈ Icc (x₀ - δ) (x₀ + δ), deriv (deriv Ψ) x₀ / 2 ≤ deriv (deriv Ψ) x) ∧
      (∀ x ∈ Icc (x₀ - δ) (x₀ + δ), deriv (deriv Ψ) x ≤ 2 * deriv (deriv Ψ) x₀) ∧
      (∀ x ∈ Iic (x₀ - δ), c_ext ≤ |deriv Ψ x|) ∧
      (∀ x ∈ Ici (x₀ + δ), c_ext ≤ |deriv Ψ x|) ∧
      (∀ x ∈ Iic (x₀ - δ), DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) ∧
      (∀ x ∈ Ici (x₀ + δ), DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) ∧
      IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Iic (x₀ - δ)) ∧
      IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Ici (x₀ + δ)) := by
  set b : ℝ := deriv (deriv Ψ) x₀
  have hddΨ_cont : Continuous (deriv (deriv Ψ)) :=
    (contDiff_one_deriv_of_two hΨ).continuous_deriv_one
  have hdΨ_cont : Continuous (deriv Ψ) := hΨ.continuous_deriv (by norm_num)
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv_one
  have hdd_nhd : ∀ᶠ x in 𝓝 x₀, b / 2 ≤ deriv (deriv Ψ) x ∧ deriv (deriv Ψ) x ≤ 2 * b := by
    have hlo : ∀ᶠ x in 𝓝 x₀, b / 2 ≤ deriv (deriv Ψ) x :=
      (hddΨ_cont.continuousAt (x := x₀)).eventually (Ici_mem_nhds (by linarith : b / 2 < b))
    have hhi : ∀ᶠ x in 𝓝 x₀, deriv (deriv Ψ) x ≤ 2 * b :=
      (hddΨ_cont.continuousAt (x := x₀)).eventually (Iic_mem_nhds (by linarith : b < 2 * b))
    exact hlo.and hhi
  rcases Metric.eventually_nhds_iff.mp hdd_nhd with ⟨δ₀, hδ₀_pos, hδ₀⟩
  set δ : ℝ := min (min (x₀ - x₁) (x₂ - x₀)) (δ₀ / 2)
  have hδ_pos : 0 < δ := by
    have : 0 < min (x₀ - x₁) (x₂ - x₀) := lt_min (by linarith) (by linarith)
    exact lt_min this (half_pos hδ₀_pos)
  have hx₁_le : x₁ ≤ x₀ - δ := by
    have : δ ≤ x₀ - x₁ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hx₂_le : x₀ + δ ≤ x₂ := by
    have : δ ≤ x₂ - x₀ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hdd_lo : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), b / 2 ≤ deriv (deriv Ψ) x := fun x hx ↦ by
    have hdist : dist x x₀ < δ₀ := by
      rw [Real.dist_eq]
      have habs : |x - x₀| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hδ_lt : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
      linarith
    exact (hδ₀ hdist).1
  have hdd_hi : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), deriv (deriv Ψ) x ≤ 2 * b := fun x hx ↦ by
    have hdist : dist x x₀ < δ₀ := by
      rw [Real.dist_eq]
      have habs : |x - x₀| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hδ_lt : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
      linarith
    exact (hδ₀ hdist).2
  have hmid_lb : ∀ s : Set ℝ, s ⊆ Icc x₁ (x₀ - δ) ∪ Icc (x₀ + δ) x₂ →
      ∀ x ∈ s, 0 < |deriv Ψ x| := by
    intro s hs x hx
    rw [abs_pos]
    intro h0
    rcases hs hx with hL | hR
    · have heq := hnonstat x ⟨hL.1, by linarith [hL.2, hδ_pos]⟩ h0
      linarith [hL.2, hδ_pos]
    · have heq := hnonstat x ⟨by linarith [hR.1, hδ_pos], hR.2⟩ h0
      linarith [hR.1, hδ_pos]
  have hcompact_lb : ∀ a c : ℝ, a ≤ c → (∀ x ∈ Icc a c, deriv Ψ x ≠ 0) →
      ∃ m > 0, ∀ x ∈ Icc a c, m ≤ |deriv Ψ x| := by
    intro a c hac hne
    obtain ⟨z, hz, hmin⟩ := (isCompact_Icc (a := a) (b := c)).exists_isMinOn ⟨a, le_rfl, hac⟩
      (hdΨ_cont.abs.continuousOn)
    exact ⟨|deriv Ψ z|, abs_pos.mpr (hne z hz), fun x hx ↦ hmin hx⟩
  obtain ⟨cL, hcL_pos, hcL⟩ := hcompact_lb x₁ (x₀ - δ) hx₁_le fun x hx ↦
    abs_pos.mp (hmid_lb _ subset_union_left x hx)
  obtain ⟨cR, hcR_pos, hcR⟩ := hcompact_lb (x₀ + δ) x₂ hx₂_le fun x hx ↦
    abs_pos.mp (hmid_lb _ subset_union_right x hx)
  let c_ext : ℝ := min (min c₀ cL) cR
  have hc_ext : 0 < c_ext := lt_min (lt_min hc₀ hcL_pos) hcR_pos
  have hlb_extL : ∀ x ∈ Iic (x₀ - δ), c_ext ≤ |deriv Ψ x| := fun x hx ↦ by
    by_cases hx1 : x ≤ x₁
    · exact (min_le_left _ _ |>.trans (min_le_left _ _)).trans (hlb_left x hx1)
    · exact (min_le_left _ _ |>.trans (min_le_right _ _)).trans (hcL x ⟨by linarith, hx⟩)
  have hlb_extR : ∀ x ∈ Ici (x₀ + δ), c_ext ≤ |deriv Ψ x| := fun x hx ↦ by
    by_cases hx2 : x₂ ≤ x
    · exact (min_le_left _ _ |>.trans (min_le_left _ _)).trans (hlb_right x hx2)
    · exact (min_le_right _ _).trans (hcR x ⟨hx, by linarith⟩)
  have hdq_compact : ∀ a c : ℝ, a ≤ c → (∀ x ∈ Icc a c, deriv Ψ x ≠ 0) →
      IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Icc a c) := by
    intro a c hac hne
    obtain ⟨m, hm, hm_lb⟩ := hcompact_lb a c hac hne
    obtain ⟨D, _, hD⟩ := (isCompact_Icc (a := a) (b := c)).exists_isMaxOn ⟨a, le_rfl, hac⟩
      ((contDiff_one_deriv_of_two hΨ).continuous_deriv_one.abs.continuousOn)
    refine integrableOn_deriv_div_deriv_of_bdd measurableSet_Icc hm
      (B := |deriv (deriv Ψ) D| / m ^ 2) hΨ hg hm_lb (fun x hx ↦ ?_)
      hg.continuous.integrableOn_Icc hdg_cont.integrableOn_Icc
    refine div_le_div₀ (abs_nonneg _) (hD hx) (sq_pos_of_pos hm) ?_
    rw [← sq_abs (deriv Ψ x)]
    exact pow_le_pow_left₀ hm.le (hm_lb x hx) 2
  have hdq_extL : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
      (Iic (x₀ - δ)) := by
    rw [show Iic (x₀ - δ) = Iic x₁ ∪ Icc x₁ (x₀ - δ) by
      ext x; simp only [mem_Iic, mem_union, mem_Icc]; constructor <;> intro h <;> grind]
    refine hdq_left.union (hdq_compact x₁ (x₀ - δ) hx₁_le fun x hx h0 ↦ ?_)
    have := hlb_extL x hx.2; rw [h0, abs_zero] at this; linarith
  have hdq_extR : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
      (Ici (x₀ + δ)) := by
    rw [show Ici (x₀ + δ) = Icc (x₀ + δ) x₂ ∪ Ici x₂ by
      ext x; simp only [mem_Ici, mem_union, mem_Icc]; constructor <;> intro h <;> grind]
    refine (hdq_compact (x₀ + δ) x₂ hx₂_le fun x hx h0 ↦ ?_).union hdq_right
    have := hlb_extR x hx.1; rw [h0, abs_zero] at this; linarith
  have hq_diff_L : ∀ x ∈ Iic (x₀ - δ),
      DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x :=
    fun x hx ↦ (hg.differentiable one_ne_zero x).div
      (Complex.ofRealCLM.differentiableAt.comp x (hΨ.differentiable_deriv_two x))
      (Complex.ofReal_ne_zero.mpr fun h0 ↦ by
        have := hlb_extL x hx; rw [h0, abs_zero] at this; linarith)
  have hq_diff_R : ∀ x ∈ Ici (x₀ + δ),
      DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x :=
    fun x hx ↦ (hg.differentiable one_ne_zero x).div
      (Complex.ofRealCLM.differentiableAt.comp x (hΨ.differentiable_deriv_two x))
      (Complex.ofReal_ne_zero.mpr fun h0 ↦ by
        have := hlb_extR x hx; rw [h0, abs_zero] at this; linarith)
  exact ⟨δ, hδ_pos, c_ext, hc_ext, hdd_lo, hdd_hi, hlb_extL, hlb_extR,
    hq_diff_L, hq_diff_R, hdq_extL, hdq_extR⟩

/-- Leading-order 1D stationary phase asymptotics on `ℝ` around a nondegenerate local minimum $x_0$
($\Psi'(x_0) = 0$, $\Psi''(x_0) > 0$). -/
theorem tendsto_stationaryPhase1D_pos {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₀ x₁ x₂ c₀ : ℝ}
    (hx₁ : x₁ < x₀) (hx₂ : x₀ < x₂) (hc₀ : 0 < c₀)
    (hΨ : ContDiff ℝ 2 Ψ) (hg : ContDiff ℝ 1 g)
    (hcrit : deriv Ψ x₀ = 0) (hconv : 0 < deriv (deriv Ψ) x₀)
    (hnonstat : ∀ x ∈ Icc x₁ x₂, deriv Ψ x = 0 → x = x₀)
    (hlb_left : ∀ x ∈ Iic x₁, c₀ ≤ |deriv Ψ x|)
    (hlb_right : ∀ x ∈ Ici x₂, c₀ ≤ |deriv Ψ x|)
    (hg_int : Integrable g)
    (hdq_left : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Iic x₁))
    (hdq_right : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Ici x₂)) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        ∫ x : ℝ, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
      atTop
      (𝓝 (((√(2 * Real.pi / deriv (deriv Ψ) x₀) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * g x₀)) := by
  obtain ⟨δ, hδ_pos, c_ext, hc_ext, hdd_lo, hdd_hi, hlb_extL, hlb_extR,
    hq_diff_L, hq_diff_R, hdq_extL, hdq_extR⟩ :=
    exists_local_delta_and_exterior_bounds hx₁ hx₂ hc₀ hΨ hg hconv hnonstat
      hlb_left hlb_right hdq_left hdq_right
  have h_loc := tendsto_sqrt_mul_intervalIntegral_local_pos hδ_pos hΨ hg hcrit hconv hdd_lo hdd_hi
  have h_extL_lim : Tendsto (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
      ∫ x in Iic (x₀ - δ), Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
      atTop (𝓝 0) := by
    have h0 := tendsto_sqrt_mul_setIntegral_Iic_cexp_mul_zero hc_ext
      (fun x _ ↦ hΨ.differentiable (by norm_num) x) hq_diff_L hlb_extL
      hg_int.integrableOn hdq_extL
    have h0_norm : Tendsto (fun lam : ℝ ↦
        ‖((√lam : ℝ) : ℂ) *
          ∫ x in Iic (x₀ - δ), Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero] using h0.norm
    refine squeeze_zero_norm ?_ h0_norm
    intro lam
    rw [mul_assoc, norm_mul, norm_mul, norm_mul,
      show -Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ) = Complex.I * ((-(lam * Ψ x₀) : ℝ) : ℂ) by
        push_cast; ring,
      norm_cexp_I_mul_real, one_mul]
  have h_extR_lim : Tendsto (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
      ∫ x in Ici (x₀ + δ), Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
      atTop (𝓝 0) := by
    have h0 := tendsto_sqrt_mul_setIntegral_Ici_cexp_mul_zero hc_ext
      (fun x _ ↦ hΨ.differentiable (by norm_num) x) hq_diff_R hlb_extR
      hg_int.integrableOn hdq_extR
    have h0_norm : Tendsto (fun lam : ℝ ↦
        ‖((√lam : ℝ) : ℂ) *
          ∫ x in Ici (x₀ + δ), Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero] using h0.norm
    refine squeeze_zero_norm ?_ h0_norm
    intro lam
    rw [mul_assoc, norm_mul, norm_mul, norm_mul,
      show -Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ) = Complex.I * ((-(lam * Ψ x₀) : ℝ) : ℂ) by
        push_cast; ring,
      norm_cexp_I_mul_real, one_mul]
  have hsum := (h_extL_lim.add h_loc).add h_extR_lim
  rw [zero_add, add_zero] at hsum
  refine hsum.congr fun lam ↦ ?_
  let F : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x
  have hF_int : Integrable F := by
    have hEc : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) := by
      have hΨc : Continuous Ψ := hΨ.continuous
      fun_prop
    refine hg_int.norm.mono' (hEc.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  have h1 : ∫ x : ℝ, F x = (∫ x in Iic (x₀ - δ), F x) + ∫ x in Ioi (x₀ - δ), F x := by
    have hc := (integral_add_compl (s := Iic (x₀ - δ)) measurableSet_Iic hF_int).symm
    rwa [compl_Iic] at hc
  have h2 : ∫ x in Ioi (x₀ - δ), F x =
      (∫ x in (x₀ - δ)..(x₀ + δ), F x) + ∫ x in Ici (x₀ + δ), F x := by
    rw [integral_Ici_eq_integral_Ioi]
    exact (intervalIntegral.integral_interval_add_Ioi (a := x₀ - δ) (b := x₀ + δ)
      hF_int.integrableOn hF_int.integrableOn).symm
  change _ = _ * ∫ x : ℝ, F x
  rw [h1, h2]
  ring

/-- Leading-order 1D stationary phase asymptotics on `ℝ` around a nondegenerate local maximum $x_0$
($\Psi'(x_0) = 0$, $\Psi''(x_0) < 0$), proved by conjugating `tendsto_stationaryPhase1D_pos` on
$-\Psi$ and $\overline{g}$. -/
theorem tendsto_stationaryPhase1D_neg {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₀ x₁ x₂ c₀ : ℝ}
    (hx₁ : x₁ < x₀) (hx₂ : x₀ < x₂) (hc₀ : 0 < c₀)
    (hΨ : ContDiff ℝ 2 Ψ) (hg : ContDiff ℝ 1 g)
    (hcrit : deriv Ψ x₀ = 0) (hconc : deriv (deriv Ψ) x₀ < 0)
    (hnonstat : ∀ x ∈ Icc x₁ x₂, deriv Ψ x = 0 → x = x₀)
    (hlb_left : ∀ x ∈ Iic x₁, c₀ ≤ |deriv Ψ x|)
    (hlb_right : ∀ x ∈ Ici x₂, c₀ ≤ |deriv Ψ x|)
    (hg_int : Integrable g)
    (hdq_left : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Iic x₁))
    (hdq_right : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Ici x₂)) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        ∫ x : ℝ, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
      atTop
      (𝓝 (((√(2 * Real.pi / (-deriv (deriv Ψ) x₀)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * g x₀)) := by
  let Ψn : ℝ → ℝ := fun x ↦ -Ψ x
  let gn : ℝ → ℂ := fun x ↦ star (g x)
  have hΨn : ContDiff ℝ 2 Ψn := hΨ.neg
  have hgn : ContDiff ℝ 1 gn := Complex.conjCLE.toContinuousLinearMap.contDiff.comp hg
  have hdΨn : ∀ x : ℝ, deriv Ψn x = -deriv Ψ x := fun x ↦ by simp [Ψn]
  have hddΨn : ∀ x : ℝ, deriv (deriv Ψn) x = -deriv (deriv Ψ) x := fun x ↦ by
    rw [funext hdΨn]; simp
  have hcrit_n : deriv Ψn x₀ = 0 := by rw [hdΨn, hcrit, neg_zero]
  have hconv_n : 0 < deriv (deriv Ψn) x₀ := by rw [hddΨn]; linarith
  have hnonstat_n : ∀ x ∈ Icc x₁ x₂, deriv Ψn x = 0 → x = x₀ := fun x hx h0 ↦
    hnonstat x hx (by rw [hdΨn] at h0; linarith)
  have hlb_left_n : ∀ x ∈ Iic x₁, c₀ ≤ |deriv Ψn x| := fun x hx ↦ by
    rw [hdΨn, abs_neg]; exact hlb_left x hx
  have hlb_right_n : ∀ x ∈ Ici x₂, c₀ ≤ |deriv Ψn x| := fun x hx ↦ by
    rw [hdΨn, abs_neg]; exact hlb_right x hx
  have hgn_int : Integrable gn := Complex.conjCLE.toContinuousLinearMap.integrable_comp hg_int
  have hq_rel : (fun y ↦ gn y / ((deriv Ψn y : ℝ) : ℂ)) =
      fun y ↦ -star (g y / ((deriv Ψ y : ℝ) : ℂ)) := by
    ext y
    dsimp only [gn]
    rw [hdΨn, Complex.ofReal_neg, div_neg, star_div₀, Complex.star_def, Complex.conj_ofReal]
  have hderiv_rel : ∀ x : ℝ,
      deriv (fun y ↦ gn y / ((deriv Ψn y : ℝ) : ℂ)) x =
        -star (deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) := fun x ↦ by
    rw [hq_rel]
    let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
    change deriv (fun y ↦ -Complex.conjCLE (q y)) x = -Complex.conjCLE (deriv q x)
    by_cases hdiff : DifferentiableAt ℝ q x
    · exact ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).neg).deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ -Complex.conjCLE (q y)) x := fun h ↦ by
        have h2 : DifferentiableAt ℝ (fun y ↦ Complex.conjCLE (-(-Complex.conjCLE (q y)))) x :=
          Complex.conjCLE.differentiableAt.comp x h.neg
        have hid : (fun y ↦ Complex.conjCLE (-(-Complex.conjCLE (q y)))) = q := by
          ext y; simp
        rw [hid] at h2
        exact hdiff h2
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdiff,
        map_zero, neg_zero]
  have hdq_left_n : IntegrableOn (fun x ↦ deriv (fun y ↦ gn y / ((deriv Ψn y : ℝ) : ℂ)) x)
      (Iic x₁) := by
    simp_rw [hderiv_rel]
    exact (Complex.conjCLE.toContinuousLinearMap.integrableOn_comp hdq_left).neg
  have hdq_right_n : IntegrableOn (fun x ↦ deriv (fun y ↦ gn y / ((deriv Ψn y : ℝ) : ℂ)) x)
      (Ici x₂) := by
    simp_rw [hderiv_rel]
    exact (Complex.conjCLE.toContinuousLinearMap.integrableOn_comp hdq_right).neg
  have hpos := tendsto_stationaryPhase1D_pos hx₁ hx₂ hc₀ hΨn hgn hcrit_n hconv_n
    hnonstat_n hlb_left_n hlb_right_n hgn_int hdq_left_n hdq_right_n
  have hconj := (continuous_star.tendsto _).comp hpos
  have hval : star (((√(2 * Real.pi / deriv (deriv Ψn) x₀) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * gn x₀) =
      ((√(2 * Real.pi / (-deriv (deriv Ψ) x₀)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * g x₀ := by
    rw [hddΨn]
    have hstar_exp : star (Complex.exp (Complex.I * (Real.pi / 4 : ℂ))) =
        Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) := by
      change (starRingEnd ℂ) (Complex.exp (Complex.I * (Real.pi / 4 : ℂ))) = _
      rw [← Complex.exp_conj]
      congr 1
      simp [map_ofNat]
    dsimp only [gn]
    rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      hstar_exp, star_star]
  rw [hval] at hconj
  refine hconj.congr fun lam ↦ ?_
  dsimp only [Function.comp_def]
  have hcomm : star (∫ x : ℝ, Complex.exp (Complex.I * ((lam * Ψn x : ℝ) : ℂ)) * gn x) =
      ∫ x : ℝ, star (Complex.exp (Complex.I * ((lam * Ψn x : ℝ) : ℂ)) * gn x) := by
    let Fn : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((lam * Ψn x : ℝ) : ℂ)) * gn x
    have hFn_int : Integrable Fn := by
      have hEc : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * ((lam * Ψn x : ℝ) : ℂ)) := by
        have hΨnc : Continuous Ψn := hΨn.continuous
        fun_prop
      refine hgn_int.norm.mono' (hEc.aestronglyMeasurable.mul hgn_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Fn]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
    exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hFn_int).symm
  have hstar_pref :
      star (((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψn x₀ : ℝ) : ℂ))) =
        ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    congr 1
    change (starRingEnd ℂ) (Complex.exp (-Complex.I * ((lam * Ψn x₀ : ℝ) : ℂ))) = _
    rw [← Complex.exp_conj]
    congr 1
    dsimp only [Ψn]
    simp
  rw [star_mul', hstar_pref, hcomm]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Ψn, gn]
  rw [star_mul', star_star]
  congr 1
  change (starRingEnd ℂ) (Complex.exp (Complex.I * ((lam * -Ψ x : ℝ) : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- Strictly convex $C^2$ stationary phase asymptotics assuming exterior quotient-derivative
integrability on $(-\infty, x_0 - 1]$ and $[x_0 + 1, \infty)$. -/
theorem tendsto_stationaryPhase1D_of_secondDeriv_pos_of_integrableOn
    {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₀ : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hcrit : deriv Ψ x₀ = 0)
    (hconv : ∀ x : ℝ, 0 < deriv (deriv Ψ) x)
    (hg : ContDiff ℝ 1 g) (hg_int : Integrable g)
    (hdq_left : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
      (Iic (x₀ - 1)))
    (hdq_right : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
      (Ici (x₀ + 1))) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        ∫ x : ℝ, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
      atTop
      (𝓝 (((√(2 * Real.pi / deriv (deriv Ψ) x₀) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * g x₀)) := by
  have hmono : StrictMono (deriv Ψ) := strictMono_of_deriv_pos hconv
  set c_L : ℝ := -deriv Ψ (x₀ - 1)
  set c_R : ℝ := deriv Ψ (x₀ + 1)
  have hcL : 0 < c_L := by
    have : deriv Ψ (x₀ - 1) < deriv Ψ x₀ := hmono (by linarith)
    linarith [hcrit]
  have hcR : 0 < c_R := by
    have : deriv Ψ x₀ < deriv Ψ (x₀ + 1) := hmono (by linarith)
    linarith [hcrit]
  set c₀ : ℝ := min c_L c_R
  have hc₀ : 0 < c₀ := lt_min hcL hcR
  refine tendsto_stationaryPhase1D_pos (x₁ := x₀ - 1) (x₂ := x₀ + 1) (by linarith) (by linarith)
    hc₀ hΨ hg hcrit (hconv x₀) ?_ ?_ ?_ hg_int hdq_left hdq_right
  · intro x _ h0
    exact hmono.injective (h0.trans hcrit.symm)
  · intro x hx
    have hle : deriv Ψ x ≤ deriv Ψ (x₀ - 1) := hmono.monotone hx
    have hneg : deriv Ψ x < 0 := by linarith
    rw [abs_of_neg hneg]
    exact (min_le_left _ _).trans (by linarith)
  · intro x hx
    have hle : deriv Ψ (x₀ + 1) ≤ deriv Ψ x := hmono.monotone hx
    have hpos : 0 < deriv Ψ x := by linarith
    rw [abs_of_pos hpos]
    exact (min_le_right _ _).trans hle

/-- Strictly convex $C^2$ stationary phase asymptotics on `ℝ` without any exterior
quotient-derivative hypothesis when $g \in C^1(\mathbb{R}; \mathbb{C})$ with
$g, g' \in L^1(\mathbb{R})$. -/
theorem tendsto_stationaryPhase1D_of_secondDeriv_pos
    {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₀ : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hcrit : deriv Ψ x₀ = 0)
    (hconv : ∀ x : ℝ, 0 < deriv (deriv Ψ) x)
    (hg : ContDiff ℝ 1 g) (hg_int : Integrable g) (hdg_int : Integrable (deriv g)) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        ∫ x : ℝ, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
      atTop
      (𝓝 (((√(2 * Real.pi / deriv (deriv Ψ) x₀) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * g x₀)) :=
  tendsto_stationaryPhase1D_of_secondDeriv_pos_of_integrableOn hΨ hcrit hconv hg hg_int
    (integrableOn_Iic_deriv_div_deriv_of_secondDeriv_pos hΨ hcrit hconv hg hdg_int)
    (integrableOn_Ici_deriv_div_deriv_of_secondDeriv_pos hΨ hcrit hconv hg hdg_int)

/-- Improper symmetric 1D stationary phase convergence and leading-order asymptotics around a
nondegenerate local minimum $x_0$ ($\Psi'(x_0) = 0$, $\Psi''(x_0) > 0$) for conditionally
convergent $C^1$ amplitudes satisfying $\lim_{x \to \pm\infty} g(x) = 0$, without requiring
$g \in L^1(\mathbb{R})$. -/
theorem tendsto_stationaryPhase1D_improper_pos {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₀ x₁ x₂ c₀ : ℝ}
    (hx₁ : x₁ < x₀) (hx₂ : x₀ < x₂) (hc₀ : 0 < c₀)
    (hΨ : ContDiff ℝ 2 Ψ) (hg : ContDiff ℝ 1 g)
    (hcrit : deriv Ψ x₀ = 0) (hconv : 0 < deriv (deriv Ψ) x₀)
    (hnonstat : ∀ x ∈ Icc x₁ x₂, deriv Ψ x = 0 → x = x₀)
    (hlb_left : ∀ x ∈ Iic x₁, c₀ ≤ |deriv Ψ x|)
    (hlb_right : ∀ x ∈ Ici x₂, c₀ ≤ |deriv Ψ x|)
    (hg_bot : Tendsto g atBot (𝓝 0)) (hg_top : Tendsto g atTop (𝓝 0))
    (hdq_left : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Iic x₁))
    (hdq_right : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Ici x₂)) :
    (∀ lam : ℝ, 0 < lam → ∃ I_lam : ℂ,
      Tendsto (fun R : ℝ ↦
        ∫ x in (-R)..R, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
        atTop (𝓝 I_lam)) ∧
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        limUnder atTop (fun R : ℝ ↦
          ∫ x in (-R)..R, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x))
      atTop
      (𝓝 (((√(2 * Real.pi / deriv (deriv Ψ) x₀) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * g x₀)) := by
  obtain ⟨δ, hδ_pos, c_ext, hc_ext, hdd_lo, hdd_hi, hlb_extL, hlb_extR,
    hq_diff_L, hq_diff_R, hdq_extL, hdq_extR⟩ :=
    exists_local_delta_and_exterior_bounds hx₁ hx₂ hc₀ hΨ hg hconv hnonstat
      hlb_left hlb_right hdq_left hdq_right
  let C_L : ℝ := ‖g (x₀ - δ)‖ / c_ext +
    ∫ x in Iic (x₀ - δ), ‖deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x‖
  let C_R : ℝ := ‖g (x₀ + δ)‖ / c_ext +
    ∫ x in Ici (x₀ + δ), ‖deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x‖
  have hray_decomp : ∀ lam : ℝ, 0 < lam →
      ∃ I_L I_R : ℂ,
        Tendsto (fun R : ℝ ↦
          ∫ x in (-R)..R, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
          atTop
          (𝓝 (I_L +
            (∫ x in (x₀ - δ)..(x₀ + δ),
              Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x) +
            I_R)) ∧
        ‖I_L‖ ≤ lam⁻¹ * C_L ∧ ‖I_R‖ ≤ lam⁻¹ * C_R := by
    intro lam hlam
    obtain ⟨I_L, hIL_tend, hIL_norm⟩ := exists_tendsto_intervalIntegral_cexp_mul_atBot
      hc_ext hlam (fun x _ ↦ hΨ.differentiable (by norm_num) x) hq_diff_L hlb_extL
      hg.continuous.continuousOn hg_bot hdq_extL
    obtain ⟨I_R, hIR_tend, hIR_norm⟩ := exists_tendsto_intervalIntegral_cexp_mul_atTop
      hc_ext hlam (fun x _ ↦ hΨ.differentiable (by norm_num) x) hq_diff_R hlb_extR
      hg.continuous.continuousOn hg_top hdq_extR
    let F : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x
    have hF_cont : Continuous F := by
      dsimp only [F]
      have hΨc : Continuous Ψ := hΨ.continuous
      have hgc : Continuous g := hg.continuous
      fun_prop
    have hIL_symm : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..(x₀ - δ), F x) atTop (𝓝 I_L) :=
      hIL_tend.comp tendsto_neg_atTop_atBot
    have hsum_tend :=
      (hIL_symm.add (tendsto_const_nhds (x := ∫ x in (x₀ - δ)..(x₀ + δ), F x))).add hIR_tend
    refine ⟨I_L, I_R, hsum_tend.congr fun R ↦ ?_, hIL_norm, hIR_norm⟩
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (-R) (x₀ - δ))
        (hF_cont.intervalIntegrable (x₀ - δ) (x₀ + δ)),
      intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (-R) (x₀ + δ))
        (hF_cont.intervalIntegrable (x₀ + δ) R)]
  refine ⟨fun lam hlam ↦ ?_, ?_⟩
  · obtain ⟨I_L, I_R, htend, _, _⟩ := hray_decomp lam hlam
    exact ⟨_, htend⟩
  · have h_loc := tendsto_sqrt_mul_intervalIntegral_local_pos hδ_pos hΨ hg hcrit hconv
      hdd_lo hdd_hi
    let locFn : ℝ → ℂ := fun lam ↦
      ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        ∫ x in (x₀ - δ)..(x₀ + δ), Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x
    let impFn : ℝ → ℂ := fun lam ↦
      ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        limUnder atTop (fun R : ℝ ↦
          ∫ x in (-R)..R, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
    have hdiff_lim : Tendsto (fun lam ↦ impFn lam - locFn lam) atTop (𝓝 0) := by
      have hmaj : Tendsto (fun lam : ℝ ↦ (C_L + C_R) / √lam) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      obtain ⟨I_L, I_R, htend, hIL_norm, hIR_norm⟩ := hray_decomp lam hlam
      have hs : 0 < √lam := Real.sqrt_pos.mpr hlam
      dsimp only [impFn, locFn]
      rw [htend.limUnder_eq]
      have hsub : ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
            (I_L + (∫ x in (x₀ - δ)..(x₀ + δ),
              Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x) + I_R) -
          ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
            (∫ x in (x₀ - δ)..(x₀ + δ),
              Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x) =
          ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
            (I_L + I_R) := by ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_of_nonneg hs.le,
        show -Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ) = Complex.I * ((-(lam * Ψ x₀) : ℝ) : ℂ) by
          push_cast; ring,
        norm_cexp_I_mul_real, mul_one]
      calc
        √lam * ‖I_L + I_R‖ ≤ √lam * (‖I_L‖ + ‖I_R‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hs.le
        _ ≤ √lam * (lam⁻¹ * (C_L + C_R)) := by
          refine mul_le_mul_of_nonneg_left ?_ hs.le
          linarith
        _ = (C_L + C_R) / √lam := by
          field_simp [hlam.ne', hs.ne']
          linear_combination (C_L + C_R) * Real.sq_sqrt hlam.le
    have hsum := h_loc.add hdiff_lim
    rw [add_zero] at hsum
    exact hsum.congr fun lam ↦ by dsimp only [locFn, impFn]; ring

/-- Improper symmetric 1D stationary phase convergence and leading-order asymptotics for strictly
convex $C^2$ phases ($\Psi'(x_0) = 0$, $\Psi'' > 0$ on `ℝ`) and conditionally convergent $C^1$
amplitudes satisfying $\lim_{x \to \pm\infty} g(x) = 0$ and $g' \in L^1(\mathbb{R})$, without
assuming $g \in L^1(\mathbb{R})$. -/
theorem tendsto_stationaryPhase1D_improper_of_secondDeriv_pos
    {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₀ : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hcrit : deriv Ψ x₀ = 0)
    (hconv : ∀ x : ℝ, 0 < deriv (deriv Ψ) x)
    (hg : ContDiff ℝ 1 g)
    (hg_bot : Tendsto g atBot (𝓝 0)) (hg_top : Tendsto g atTop (𝓝 0))
    (hdg_int : Integrable (deriv g)) :
    (∀ lam : ℝ, 0 < lam → ∃ I_lam : ℂ,
      Tendsto (fun R : ℝ ↦
        ∫ x in (-R)..R, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
        atTop (𝓝 I_lam)) ∧
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam * Ψ x₀ : ℝ) : ℂ)) *
        limUnder atTop (fun R : ℝ ↦
          ∫ x in (-R)..R, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x))
      atTop
      (𝓝 (((√(2 * Real.pi / deriv (deriv Ψ) x₀) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * g x₀)) := by
  have hmono : StrictMono (deriv Ψ) := strictMono_of_deriv_pos hconv
  set c_L : ℝ := -deriv Ψ (x₀ - 1)
  set c_R : ℝ := deriv Ψ (x₀ + 1)
  have hcL : 0 < c_L := by
    have : deriv Ψ (x₀ - 1) < deriv Ψ x₀ := hmono (by linarith)
    linarith [hcrit]
  have hcR : 0 < c_R := by
    have : deriv Ψ x₀ < deriv Ψ (x₀ + 1) := hmono (by linarith)
    linarith [hcrit]
  set c₀ : ℝ := min c_L c_R
  have hc₀ : 0 < c₀ := lt_min hcL hcR
  refine tendsto_stationaryPhase1D_improper_pos (x₁ := x₀ - 1) (x₂ := x₀ + 1)
    (by linarith) (by linarith) hc₀ hΨ hg hcrit (hconv x₀) ?_ ?_ ?_ hg_bot hg_top
    (integrableOn_Iic_deriv_div_deriv_of_secondDeriv_pos hΨ hcrit hconv hg hdg_int)
    (integrableOn_Ici_deriv_div_deriv_of_secondDeriv_pos hΨ hcrit hconv hg hdg_int)
  · intro x _ h0
    exact hmono.injective (h0.trans hcrit.symm)
  · intro x hx
    have hle : deriv Ψ x ≤ deriv Ψ (x₀ - 1) := hmono.monotone hx
    have hneg : deriv Ψ x < 0 := by linarith
    rw [abs_of_neg hneg]
    exact (min_le_left _ _).trans (by linarith)
  · intro x hx
    have hle : deriv Ψ (x₀ + 1) ≤ deriv Ψ x := hmono.monotone hx
    have hpos : 0 < deriv Ψ x := by linarith
    rw [abs_of_pos hpos]
    exact (min_le_right _ _).trans hle

end Asymptotics
