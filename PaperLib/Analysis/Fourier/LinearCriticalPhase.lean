/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Linear-Critical-Phase Oscillatory Integrals and Smoothed Frostman-$L^2$ Approximation

This module provides two reusable harmonic-analysis and geometric-measure estimates:

1. **Linear-critical-phase 1D oscillatory integral estimates** (`namespace Fourier`):
   - **Nonvanishing-phase integration by parts**
     (`Fourier.norm_intervalIntegral_exp_I_le_of_nonvanishing_deriv`): for $C^1$ amplitude $a$ and
     $C^2$ real phase $\theta$ with $\theta' \neq 0$ on $[s, t]$,
     $$
       \left\|\int_s^t e^{\mathrm{i}\theta(x)} a(x)\,\mathrm{d}x\right\|
       \le \frac{\|a(t)\|}{|\theta'(t)|} + \frac{\|a(s)\|}{|\theta'(s)|}
         + \int_s^t \left(\frac{\|a'(x)\|}{|\theta'(x)|}
           + \frac{\|a(x)\|\,|\theta''(x)|}{\theta'(x)^2}\right)\mathrm{d}x.
     $$
   - **Critical-point decay** (`Fourier.norm_intervalIntegral_exp_I_linearCritical`): when
     $\psi'(x) = \varphi(x)(\alpha x + \beta)$ on $[u, v] \subseteq [-M, M]$ with
     $r / M \le |\varphi(x)|$ and $|\varphi'(x)| \le M r$, and $\alpha \neq 0$, $\lambda \neq 0$,
     splitting at $p \pm \delta_0$ ($p = -\beta/\alpha$,
     $\delta_0 = (r|\alpha\lambda|)^{-1/2}$) yields decay
     $O((r|\alpha\lambda|)^{-1/2}(C_0 + C_1))$ with explicit constant
     $2 + (3M + M^4 + M^2)/\pi$.
   - **Non-stationary decay** (`Fourier.norm_intervalIntegral_exp_I_linearNonStationary`): when
     $\beta \neq 0$ and $|\alpha| \le |\beta| / (2M)$, the phase gradient never vanishes on
     $[-M, M]$ and integration by parts yields decay $O((r|\beta\lambda|)^{-1}(C_0 + C_1))$ with
     explicit constant $(4M + 2M^4 + 2M^2)/\pi$.
   - **Unified $M$-uniform bound** (`Fourier.exists_const_linearCriticalPhase_bound` and
     `Fourier.exists_const_linearCriticalPhase_bound_sSup`) plus quadratic, linear, zero-frequency,
     and constant-phase witnesses.

2. **Smoothed Frostman–$L^2$ approximation inequality** (`namespace MeasureTheory`):
   - For a finite-mass measure $m$ on $[a, b]$ ($m([a, b]) \le 1$) satisfying the scale-$\eta$
     Frostman condition $m([x - \eta, x + \eta]) \le C_0 \eta^s$, averaging $|f|$ against
     $(2\eta)^{-1} \mathbf{1}_{[-\eta, \eta]}$, applying Tonelli's theorem, bounding the smoothed
     density in $L^1 \cap L^\infty$, and applying Cauchy–Schwarz yields
     $$
       \int_{[a, b]} \|f(x)\|\,\mathrm{d}m(x)
       \le \sqrt{\frac{C_0}{2}}\,\eta^{(s - 1)/2}
           \left(\int_{[a - \eta, b + \eta]} \|f(y)\|^2\,\mathrm{d}y\right)^{1/2}
         + \eta D
     $$
     (`MeasureTheory.integral_norm_Icc_le_l2_add_lipschitz_of_frostman`,
     `MeasureTheory.integral_norm_Icc_le_l2_add_deriv_of_frostman`), together with the unit-constant
     form `MeasureTheory.integral_norm_Icc_le_l2_add_deriv_of_frostman_one`, the
     `MeasureTheory.IsFrostmanMeasure` bridge
     `MeasureTheory.integral_norm_Icc_le_l2_add_deriv_of_isFrostmanMeasure`, and positive and
     negative witnesses.

## Main declarations

- `Fourier.norm_intervalIntegral_exp_I_le_of_nonvanishing_deriv`: 1D integration by parts
  oscillatory bound on `[s, t]` for nonvanishing $C^2$ phase derivative.
- `Fourier.norm_intervalIntegral_exp_I_linearCritical`: explicit `(r * |α * lam|) ^ (-1/2)` decay
  bound for `ψ'(x) = φ(x) * (α * x + β)` with `α ≠ 0`.
- `Fourier.norm_intervalIntegral_exp_I_linearNonStationary`: explicit `(r * |β * lam|)⁻¹` decay
  bound when `β ≠ 0` and `|α| ≤ |β| / (2 * M)`.
- `Fourier.exists_const_linearCriticalPhase_bound`,
  `Fourier.exists_const_linearCriticalPhase_bound_sSup`: unified constant `C(M) > 0` covering both
  regimes, and `sSup`-norm $C^1$ formulation.
- `Fourier.norm_intervalIntegral_exp_I_sq_half_le`,
  `Fourier.norm_intervalIntegral_exp_I_linear_le`,
  `Fourier.norm_intervalIntegral_exp_I_zero_freq_eq`,
  `Fourier.norm_intervalIntegral_exp_I_const_phase_eq`: positive and sharpness witnesses.
- `MeasureTheory.integral_norm_Icc_le_l2_add_lipschitz_of_frostman`,
  `MeasureTheory.integral_norm_Icc_le_l2_add_deriv_of_frostman`,
  `MeasureTheory.integral_norm_Icc_le_l2_add_deriv_of_frostman_one`,
  `MeasureTheory.integral_norm_Icc_le_l2_add_deriv_of_isFrostmanMeasure`: smoothed Frostman–$L^2$
  approximation inequalities.
- `MeasureTheory.isFrostmanMeasure_half_volume_restrict_Icc_zero_two`,
  `MeasureTheory.integral_norm_Icc_zero_two_half_volume_witness`,
  `MeasureTheory.dirac_zero_frostman_approx_counterexample`: normalized Lebesgue witness and Dirac
  counterexample.
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Topology

namespace Fourier

/-! ### 1. Integration by Parts for Nonvanishing Phase Derivative -/

private lemma norm_exp_ofReal_mul_I (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

/-- **1D integration by parts bound for oscillatory integrals with nonvanishing derivative**:
on `[s, t]` with `s ≤ t`, if `θ` is twice differentiable with continuous `θ''` and `θ' x ≠ 0`
everywhere on `[s, t]`, and `a` is differentiable with continuous derivative `a'` on `[s, t]`, then
`‖∫ x in s..t, exp (i * θ x) * a x‖ ≤ ‖a t‖ / |θ' t| + ‖a s‖ / |θ' s| +
  ∫ x in s..t, (‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2)`. -/
theorem norm_intervalIntegral_exp_I_le_of_nonvanishing_deriv
    {θ θ' θ'' : ℝ → ℝ} {a a' : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hθ : ∀ x ∈ Icc s t, HasDerivAt θ (θ' x) x)
    (hθ' : ∀ x ∈ Icc s t, HasDerivAt θ' (θ'' x) x)
    (hθ''_cont : ContinuousOn θ'' (Icc s t))
    (hθ'_ne : ∀ x ∈ Icc s t, θ' x ≠ 0)
    (ha : ∀ x ∈ Icc s t, HasDerivAt a (a' x) x)
    (ha'_cont : ContinuousOn a' (Icc s t)) :
    ‖∫ x in s..t, Complex.exp ((θ x : ℂ) * Complex.I) * a x‖ ≤
      ‖a t‖ / |θ' t| + ‖a s‖ / |θ' s| +
        ∫ x in s..t, (‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2) := by
  rcases hst.eq_or_lt with rfl | _
  · simp only [intervalIntegral.integral_same, norm_zero, add_zero]
    positivity
  have hθ_cont : ContinuousOn θ (Icc s t) :=
    fun x hx ↦ (hθ x hx).continuousAt.continuousWithinAt
  have hθ'_cont : ContinuousOn θ' (Icc s t) :=
    fun x hx ↦ (hθ' x hx).continuousAt.continuousWithinAt
  have ha_cont : ContinuousOn a (Icc s t) :=
    fun x hx ↦ (ha x hx).continuousAt.continuousWithinAt
  let u : ℝ → ℂ := fun x ↦ -Complex.I * (a x * ((θ' x : ℂ))⁻¹)
  let u' : ℝ → ℂ := fun x ↦
    -Complex.I * (a' x * ((θ' x : ℂ))⁻¹ + a x * (-((θ'' x : ℂ)) / (θ' x : ℂ) ^ 2))
  let v : ℝ → ℂ := fun x ↦ Complex.exp ((θ x : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun x ↦ Complex.I * (θ' x : ℂ) * v x
  have hu_deriv : ∀ x ∈ Set.uIcc s t, HasDerivAt u (u' x) x := by
    rw [Set.uIcc_of_le hst]
    intro x hx
    exact ((ha x hx).mul ((hθ' x hx).ofReal_comp.inv
      (Complex.ofReal_ne_zero.mpr (hθ'_ne x hx)))).const_mul (-Complex.I)
  have hv_deriv : ∀ x ∈ Set.uIcc s t, HasDerivAt v (v' x) x := by
    rw [Set.uIcc_of_le hst]
    intro x hx
    exact ((hθ x hx).ofReal_comp.mul_const Complex.I).cexp.congr_deriv
      (by simp only [v', v]; ring)
  have hu'_cont : ContinuousOn u' (Icc s t) := by
    have hinv : ContinuousOn (fun x ↦ ((θ' x : ℂ))⁻¹) (Icc s t) :=
      (Complex.continuous_ofReal.comp_continuousOn hθ'_cont).inv₀
        fun x hx ↦ Complex.ofReal_ne_zero.mpr (hθ'_ne x hx)
    have hsq : ContinuousOn (fun x ↦ -((θ'' x : ℂ)) / (θ' x : ℂ) ^ 2) (Icc s t) :=
      (Complex.continuous_ofReal.comp_continuousOn hθ''_cont).neg.div
        ((Complex.continuous_ofReal.comp_continuousOn hθ'_cont).pow 2)
        fun x hx ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hθ'_ne x hx))
    exact continuousOn_const.mul ((ha'_cont.mul hinv).add (ha_cont.mul hsq))
  have hv_cont : ContinuousOn v (Icc s t) :=
    Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hθ_cont).mul continuousOn_const)
  have hv'_cont : ContinuousOn v' (Icc s t) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hθ'_cont)).mul hv_cont
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    (hu'_cont.intervalIntegrable_of_Icc hst) (hv'_cont.intervalIntegrable_of_Icc hst)
  have hlhs_eq : ∫ x in s..t, Complex.exp ((θ x : ℂ) * Complex.I) * a x =
      ∫ x in s..t, u x * v' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hst] at hx
    have hneC : (θ' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hθ'_ne x hx)
    simp only [u, v, v']
    field_simp [hneC]
    simp [Complex.I_sq]
  have hu_norm : ∀ x ∈ Icc s t, ‖u x * v x‖ = ‖a x‖ / |θ' x| := fun x _ ↦ by
    simp [u, v, div_eq_mul_inv]
  have hrhs_cont : ContinuousOn
      (fun x ↦ ‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2) (Icc s t) :=
    (ha'_cont.norm.div hθ'_cont.abs fun x hx ↦ abs_ne_zero.mpr (hθ'_ne x hx)).add
      ((ha_cont.norm.mul hθ''_cont.abs).div (hθ'_cont.pow 2)
        fun x hx ↦ pow_ne_zero 2 (hθ'_ne x hx))
  have hu'v_norm : ∀ x ∈ Icc s t,
      ‖u' x * v x‖ ≤ ‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2 := fun x _ ↦ by
    calc ‖u' x * v x‖
        = ‖a' x * ((θ' x : ℂ))⁻¹ + a x * (-((θ'' x : ℂ)) / (θ' x : ℂ) ^ 2)‖ := by
          simp only [u', v, norm_mul, norm_neg, Complex.norm_I, one_mul,
            norm_exp_ofReal_mul_I, mul_one]
      _ ≤ ‖a' x * ((θ' x : ℂ))⁻¹‖ + ‖a x * (-((θ'' x : ℂ)) / (θ' x : ℂ) ^ 2)‖ :=
          norm_add_le _ _
      _ = ‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2 := by
          simp only [norm_mul, norm_neg, norm_inv, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_mul_inv, mul_assoc]
  have hint_le : ‖∫ x in s..t, u' x * v x‖ ≤
      ∫ x in s..t, (‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2) :=
    (intervalIntegral.norm_integral_le_integral_norm hst).trans
      (intervalIntegral.integral_mono_on hst
        ((hu'_cont.mul hv_cont).norm.intervalIntegrable_of_Icc hst)
        (hrhs_cont.intervalIntegrable_of_Icc hst) hu'v_norm)
  rw [hlhs_eq, hibp]
  calc ‖u t * v t - u s * v s - ∫ x in s..t, u' x * v x‖
      ≤ (‖u t * v t‖ + ‖u s * v s‖) + ‖∫ x in s..t, u' x * v x‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖a t‖ / |θ' t| + ‖a s‖ / |θ' s| +
          ∫ x in s..t, (‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2) := by
        rw [hu_norm t ⟨hst, le_rfl⟩, hu_norm s ⟨le_rfl, hst⟩]; gcongr

/-! ### 2. Linear-Critical-Phase and Non-Stationary Estimates -/

private lemma linearPhase_θ_derivs
    {lam α β : ℝ} {ψ φ φ' : ℝ → ℝ} {s t u v : ℝ} (hsub : Icc s t ⊆ Icc u v)
    (hψ : ∀ x ∈ Icc u v, HasDerivAt ψ (φ x * (α * x + β)) x)
    (hφ : ∀ x ∈ Icc u v, HasDerivAt φ (φ' x) x)
    (hφ'_cont : ContinuousOn φ' (Icc u v)) :
    (∀ x ∈ Icc s t, HasDerivAt (fun y ↦ 2 * Real.pi * lam * ψ y)
      (2 * Real.pi * lam * (φ x * (α * x + β))) x) ∧
    (∀ x ∈ Icc s t, HasDerivAt (fun y ↦ 2 * Real.pi * lam * (φ y * (α * y + β)))
      (2 * Real.pi * lam * (φ' x * (α * x + β) + φ x * α)) x) ∧
    ContinuousOn (fun x ↦ 2 * Real.pi * lam * (φ' x * (α * x + β) + φ x * α)) (Icc s t) := by
  have hφ_cont : ContinuousOn φ (Icc u v) :=
    fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt
  refine ⟨fun x hx ↦ (hψ x (hsub hx)).const_mul _, fun x hx ↦ ?_, ?_⟩
  · have hlin : HasDerivAt (fun y ↦ α * y + β) α x := by
      simpa using ((hasDerivAt_id x).const_mul α).add_const β
    exact ((hφ x (hsub hx)).mul hlin).const_mul _
  · exact continuousOn_const.mul
      (((hφ'_cont.mono hsub).mul
        ((continuousOn_const.mul continuousOn_id).add continuousOn_const)).add
        ((hφ_cont.mono hsub).mul continuousOn_const))

private lemma integral_inv_sq_sub_le
    {s t p δ₀ : ℝ} (hst : s < t) (hδ₀ : 0 < δ₀)
    (hsep : (∀ x ∈ Icc s t, δ₀ ≤ x - p) ∨ (∀ x ∈ Icc s t, δ₀ ≤ p - x)) :
    ∫ x in s..t, |x - p|⁻¹ ^ 2 ≤ δ₀⁻¹ := by
  rcases hsep with hpos | hneg
  · have hcont : ContinuousOn (fun x ↦ (x - p)⁻¹ ^ 2) (Icc s t) :=
      ((continuousOn_id.sub continuousOn_const).inv₀
        fun x hx ↦ (lt_of_lt_of_le hδ₀ (hpos x hx)).ne').pow 2
    have hd : ∀ x ∈ Set.uIcc s t, HasDerivAt (fun y ↦ -(y - p)⁻¹) ((x - p)⁻¹ ^ 2) x := by
      rw [Set.uIcc_of_le hst.le]
      intro x hx
      have hne : x - p ≠ 0 := (lt_of_lt_of_le hδ₀ (hpos x hx)).ne'
      exact (((hasDerivAt_id x).sub_const p).inv hne).neg.congr_deriv
        (by field_simp [hne]; rfl)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable_of_Icc hst.le)
    have heq : ∫ x in s..t, |x - p|⁻¹ ^ 2 = ∫ x in s..t, (x - p)⁻¹ ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hst.le] at hx
        rw [abs_of_pos (lt_of_lt_of_le hδ₀ (hpos x hx))]
    rw [heq, hftc]
    have h1 : (s - p)⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ₀ (hpos s ⟨le_rfl, hst.le⟩)
    have h2 : 0 ≤ (t - p)⁻¹ := (inv_pos.mpr (lt_of_lt_of_le hδ₀ (hpos t ⟨hst.le, le_rfl⟩))).le
    linarith
  · have hcont : ContinuousOn (fun x ↦ (p - x)⁻¹ ^ 2) (Icc s t) :=
      ((continuousOn_const.sub continuousOn_id).inv₀
        fun x hx ↦ (lt_of_lt_of_le hδ₀ (hneg x hx)).ne').pow 2
    have hd : ∀ x ∈ Set.uIcc s t, HasDerivAt (fun y ↦ (p - y)⁻¹) ((p - x)⁻¹ ^ 2) x := by
      rw [Set.uIcc_of_le hst.le]
      intro x hx
      have hne : p - x ≠ 0 := (lt_of_lt_of_le hδ₀ (hneg x hx)).ne'
      exact (((hasDerivAt_const x p).sub (hasDerivAt_id x)).inv hne).congr_deriv
        (by dsimp; field_simp [hne]; norm_num)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable_of_Icc hst.le)
    have heq : ∫ x in s..t, |x - p|⁻¹ ^ 2 = ∫ x in s..t, (p - x)⁻¹ ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hst.le] at hx
        rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le hδ₀ (hneg x hx))]
    rw [heq, hftc]
    have h1 : (p - t)⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ₀ (hneg t ⟨hst.le, le_rfl⟩)
    have h2 : 0 ≤ (p - s)⁻¹ := (inv_pos.mpr (lt_of_lt_of_le hδ₀ (hneg s ⟨le_rfl, hst.le⟩))).le
    linarith

private lemma outer_linearCritical_deriv_ratio
    {M r lam α x p δ₀ : ℝ} {φ φ' : ℝ → ℝ}
    (hM : 0 < M) (hr : 0 < r) (hlam : lam ≠ 0) (hα : α ≠ 0)
    (hδ₀_pos : 0 < δ₀) (hδ₀_sq : δ₀ ^ 2 = (r * |α * lam|)⁻¹)
    (hφx : r / M ≤ |φ x|) (hφ'x : |φ' x| ≤ M * r) (hdist : δ₀ ≤ |x - p|) :
    |2 * Real.pi * lam * (φ' x * (α * x + -p * α) + φ x * α)| /
        (2 * Real.pi * lam * (φ x * (α * x + -p * α))) ^ 2 ≤
      (M ^ 3 / (2 * Real.pi)) * δ₀ + (M / (2 * Real.pi)) * δ₀ ^ 2 * |x - p|⁻¹ ^ 2 := by
  have hlin : α * x + -p * α = α * (x - p) := by ring
  have hφx_pos : 0 < |φ x| := lt_of_lt_of_le (div_pos hr hM) hφx
  have hdist_pos : 0 < |x - p| := lt_of_lt_of_le hδ₀_pos hdist
  have hnum : |2 * Real.pi * lam * (φ' x * (α * x + -p * α) + φ x * α)| ≤
      2 * Real.pi * |lam| * (|φ' x| * |α| * |x - p| + |φ x| * |α|) := by
    rw [hlin, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (abs_add_le _ _).trans_eq (by simp only [abs_mul]; ring)
  have hden : (2 * Real.pi * lam * (φ x * (α * x + -p * α))) ^ 2 =
      (2 * Real.pi * |lam| * |φ x| * |α| * |x - p|) ^ 2 := by
    rw [← sq_abs, hlin]
    simp only [abs_mul, abs_of_pos Real.two_pi_pos]; ring_nf
  have hsplit : 2 * Real.pi * |lam| * (|φ' x| * |α| * |x - p| + |φ x| * |α|) /
      (2 * Real.pi * |lam| * |φ x| * |α| * |x - p|) ^ 2 =
      |φ' x| / (2 * Real.pi * |lam| * |φ x| ^ 2 * |α| * |x - p|) +
        1 / (2 * Real.pi * |lam| * |φ x| * |α| * |x - p| ^ 2) := by
    field_simp [Real.two_pi_pos.ne', (abs_pos.mpr hlam).ne', (abs_pos.mpr hα).ne',
      hφx_pos.ne', hdist_pos.ne']
  have hinv : (r * (|α| * |lam|))⁻¹ = δ₀ ^ 2 := by rw [← abs_mul, hδ₀_sq]
  have ht1 : |φ' x| / (2 * Real.pi * |lam| * |φ x| ^ 2 * |α| * |x - p|) ≤
      (M ^ 3 / (2 * Real.pi)) * δ₀ := by
    have hden_lb : 2 * Real.pi * |lam| * ((r / M) ^ 2 * δ₀) * |α| ≤
        2 * Real.pi * |lam| * |φ x| ^ 2 * |α| * |x - p| := by
      have h2 := mul_le_mul (pow_le_pow_left₀ (div_pos hr hM).le hφx 2) hdist hδ₀_pos.le
        (sq_nonneg _)
      calc 2 * Real.pi * |lam| * ((r / M) ^ 2 * δ₀) * |α|
          = 2 * Real.pi * |lam| * |α| * ((r / M) ^ 2 * δ₀) := by ring
        _ ≤ 2 * Real.pi * |lam| * |α| * (|φ x| ^ 2 * |x - p|) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * Real.pi * |lam| * |φ x| ^ 2 * |α| * |x - p| := by ring
    calc |φ' x| / (2 * Real.pi * |lam| * |φ x| ^ 2 * |α| * |x - p|)
        ≤ (M * r) / (2 * Real.pi * |lam| * ((r / M) ^ 2 * δ₀) * |α|) :=
          div_le_div₀ (by positivity) hφ'x (by positivity) hden_lb
      _ = (M ^ 3 / (2 * Real.pi)) * ((r * (|α| * |lam|))⁻¹ * δ₀⁻¹) := by
          field_simp [Real.two_pi_pos.ne', hM.ne', hr.ne', (abs_pos.mpr hlam).ne',
            (abs_pos.mpr hα).ne', hδ₀_pos.ne']
      _ = (M ^ 3 / (2 * Real.pi)) * δ₀ := by rw [hinv]; field_simp [hδ₀_pos.ne']
  have ht2 : 1 / (2 * Real.pi * |lam| * |φ x| * |α| * |x - p| ^ 2) ≤
      (M / (2 * Real.pi)) * δ₀ ^ 2 * |x - p|⁻¹ ^ 2 := by
    have hden_lb : 2 * Real.pi * |lam| * (r / M) * |α| * |x - p| ^ 2 ≤
        2 * Real.pi * |lam| * |φ x| * |α| * |x - p| ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hφx (show 0 ≤ 2 * Real.pi * |lam| by positivity),
        show 0 ≤ |α| * |x - p| ^ 2 by positivity]
    calc 1 / (2 * Real.pi * |lam| * |φ x| * |α| * |x - p| ^ 2)
        ≤ 1 / (2 * Real.pi * |lam| * (r / M) * |α| * |x - p| ^ 2) :=
          div_le_div₀ zero_le_one le_rfl (by positivity) hden_lb
      _ = (M / (2 * Real.pi)) * (r * (|α| * |lam|))⁻¹ * |x - p|⁻¹ ^ 2 := by
          field_simp [Real.two_pi_pos.ne', hM.ne', hr.ne', (abs_pos.mpr hlam).ne',
            (abs_pos.mpr hα).ne', hdist_pos.ne']
      _ = (M / (2 * Real.pi)) * δ₀ ^ 2 * |x - p|⁻¹ ^ 2 := by rw [hinv]
  calc |2 * Real.pi * lam * (φ' x * (α * x + -p * α) + φ x * α)| /
        (2 * Real.pi * lam * (φ x * (α * x + -p * α))) ^ 2
      ≤ (2 * Real.pi * |lam| * (|φ' x| * |α| * |x - p| + |φ x| * |α|)) /
          (2 * Real.pi * |lam| * |φ x| * |α| * |x - p|) ^ 2 := by
        rw [hden]; exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = _ := hsplit
    _ ≤ _ := add_le_add ht1 ht2

private lemma outer_linearCritical_ibp_bound
    {M r u v lam α β C₀ C₁ s t δ₀ : ℝ} {ψ φ φ' : ℝ → ℝ} {a a' : ℝ → ℂ}
    (hM : 0 < M) (hr : 0 < r) (hlam : lam ≠ 0) (hα : α ≠ 0)
    (hδ₀ : δ₀ = (r * |α * lam|) ^ (-(1 / 2 : ℝ)))
    (hst : s ≤ t) (hsub : Icc s t ⊆ Icc u v)
    (hsep : (∀ x ∈ Icc s t, δ₀ ≤ x - (-β / α)) ∨ (∀ x ∈ Icc s t, δ₀ ≤ (-β / α) - x))
    (hψ : ∀ x ∈ Icc u v, HasDerivAt ψ (φ x * (α * x + β)) x)
    (hφ : ∀ x ∈ Icc u v, HasDerivAt φ (φ' x) x)
    (hφ'_cont : ContinuousOn φ' (Icc u v))
    (hφ_lb : ∀ x ∈ Icc u v, r / M ≤ |φ x|)
    (hφ'_ub : ∀ x ∈ Icc u v, |φ' x| ≤ M * r)
    (ha : ∀ x ∈ Icc u v, HasDerivAt a (a' x) x)
    (ha'_cont : ContinuousOn a' (Icc u v))
    (ha_ub : ∀ x ∈ Icc u v, ‖a x‖ ≤ C₀)
    (ha'_ub : ∀ x ∈ Icc u v, ‖a' x‖ ≤ C₁) :
    ‖∫ x in s..t, Complex.exp ((2 * Real.pi * lam * ψ x : ℝ) * Complex.I) * a x‖ ≤
      (3 * M / (2 * Real.pi)) * C₀ * δ₀ +
        (t - s) * ((M ^ 3 / (2 * Real.pi)) * C₀ + (M / (2 * Real.pi)) * C₁) * δ₀ := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (a s)).trans (ha_ub s (hsub ⟨le_rfl, hst⟩))
  have hC₁ : 0 ≤ C₁ := (norm_nonneg (a' s)).trans (ha'_ub s (hsub ⟨le_rfl, hst⟩))
  have hral_pos : 0 < r * |α * lam| := mul_pos hr (abs_pos.mpr (mul_ne_zero hα hlam))
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀]; exact Real.rpow_pos_of_pos hral_pos _
  have hδ₀_sq : δ₀ ^ 2 = (r * |α * lam|)⁻¹ := by
    rw [hδ₀, ← Real.rpow_natCast, ← Real.rpow_mul hral_pos.le]; norm_num [Real.rpow_neg_one]
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp only [intervalIntegral.integral_same, norm_zero, sub_self, zero_mul]; positivity
  set p : ℝ := -β / α
  have hpα : β = -p * α := by simp only [p]; field_simp [hα]
  have hdist_ge : ∀ x ∈ Icc s t, δ₀ ≤ |x - p| := fun x hx ↦ by
    rcases hsep with hpos | hneg
    · exact (hpos x hx).trans (le_abs_self _)
    · rw [abs_sub_comm]; exact (hneg x hx).trans (le_abs_self _)
  obtain ⟨hθ_d, hθ'_d, hθ''_c⟩ := linearPhase_θ_derivs hsub hψ hφ hφ'_cont
  let θ' : ℝ → ℝ := fun x ↦ 2 * Real.pi * lam * (φ x * (α * x + β))
  let θ'' : ℝ → ℝ := fun x ↦ 2 * Real.pi * lam * (φ' x * (α * x + β) + φ x * α)
  have hθ'_lb : ∀ x ∈ Icc s t, 2 * Real.pi * r * |α * lam| / M * |x - p| ≤ |θ' x| := fun x hx ↦ by
    have hθ'eq : |θ' x| = 2 * Real.pi * |lam| * |φ x| * (|α| * |x - p|) := by
      simp only [θ', hpα, show α * x + -p * α = α * (x - p) by ring, abs_mul,
        abs_of_pos Real.two_pi_pos]; ring
    have hfac : 2 * Real.pi * r * |α * lam| / M * |x - p| =
        2 * Real.pi * |lam| * (r / M) * (|α| * |x - p|) := by rw [abs_mul]; ring
    rw [hθ'eq, hfac]; gcongr; exact hφ_lb x (hsub hx)
  have hθ'_ne : ∀ x ∈ Icc s t, θ' x ≠ 0 := fun x hx h0 ↦ by
    have h1 := hθ'_lb x hx; rw [h0, abs_zero] at h1
    have hpos : 0 < 2 * Real.pi * r * |α * lam| / M * |x - p| :=
      mul_pos (div_pos (mul_pos (mul_pos Real.two_pi_pos hr)
        (abs_pos.mpr (mul_ne_zero hα hlam))) hM) (lt_of_lt_of_le hδ₀_pos (hdist_ge x hx))
    linarith
  have hibp := norm_intervalIntegral_exp_I_le_of_nonvanishing_deriv hst hθ_d hθ'_d hθ''_c hθ'_ne
    (fun x hx ↦ ha x (hsub hx)) (ha'_cont.mono hsub)
  have hinv_δ₀ : ∀ x ∈ Icc s t, |θ' x|⁻¹ ≤ (M / (2 * Real.pi)) * δ₀ := fun x hx ↦ by
    have hdist_pos : 0 < |x - p| := lt_of_lt_of_le hδ₀_pos (hdist_ge x hx)
    have h1 : |θ' x|⁻¹ ≤ (M / (2 * Real.pi)) * δ₀ ^ 2 * |x - p|⁻¹ := by
      refine (inv_anti₀ (by positivity) (hθ'_lb x hx)).trans_eq ?_
      rw [hδ₀_sq]; field_simp [Real.two_pi_pos.ne', hM.ne', hr.ne', hral_pos.ne', hdist_pos.ne']
    calc |θ' x|⁻¹ ≤ (M / (2 * Real.pi)) * δ₀ ^ 2 * |x - p|⁻¹ := h1
      _ ≤ (M / (2 * Real.pi)) * δ₀ ^ 2 * δ₀⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hδ₀_pos (hdist_ge x hx)) (by positivity)
      _ = (M / (2 * Real.pi)) * δ₀ := by field_simp [Real.two_pi_pos.ne', hδ₀_pos.ne']
  have hbd_end : ‖a t‖ / |θ' t| + ‖a s‖ / |θ' s| ≤ (M / Real.pi) * C₀ * δ₀ := by
    have hpt : ∀ x ∈ Icc s t, ‖a x‖ / |θ' x| ≤ (M / (2 * Real.pi)) * C₀ * δ₀ := fun x hx ↦ by
      rw [div_eq_mul_inv]
      exact (mul_le_mul (ha_ub x (hsub hx)) (hinv_δ₀ x hx) (inv_nonneg.mpr (abs_nonneg _)) hC₀
        ).trans_eq (by ring)
    linarith [hpt t ⟨hst, le_rfl⟩, hpt s ⟨le_rfl, hst⟩,
      show (M / (2 * Real.pi)) * C₀ * δ₀ + (M / (2 * Real.pi)) * C₀ * δ₀ =
        (M / Real.pi) * C₀ * δ₀ by ring]
  let Kconst : ℝ := ((M ^ 3 / (2 * Real.pi)) * C₀ + (M / (2 * Real.pi)) * C₁) * δ₀
  let Kinv : ℝ := (M / (2 * Real.pi)) * C₀ * δ₀ ^ 2
  have hpt_bd : ∀ x ∈ Icc s t,
      ‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2 ≤ Kconst + Kinv * |x - p|⁻¹ ^ 2 := fun x hx ↦ by
    have h1 : ‖a' x‖ / |θ' x| ≤ (M / (2 * Real.pi)) * C₁ * δ₀ := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul (ha'_ub x (hsub hx)) (hinv_δ₀ x hx) (inv_nonneg.mpr (abs_nonneg _)) hC₁
        ).trans_eq (by ring)
    have hratio : |θ'' x| / θ' x ^ 2 ≤
        (M ^ 3 / (2 * Real.pi)) * δ₀ + (M / (2 * Real.pi)) * δ₀ ^ 2 * |x - p|⁻¹ ^ 2 := by
      simpa only [θ', θ'', hpα] using outer_linearCritical_deriv_ratio hM hr hlam hα
        hδ₀_pos hδ₀_sq (hφ_lb x (hsub hx)) (hφ'_ub x (hsub hx)) (hdist_ge x hx)
    have h2 : ‖a x‖ * |θ'' x| / θ' x ^ 2 ≤
        (M ^ 3 / (2 * Real.pi)) * C₀ * δ₀ + Kinv * |x - p|⁻¹ ^ 2 := by
      rw [mul_div_assoc]
      exact (mul_le_mul (ha_ub x (hsub hx)) hratio (div_nonneg (abs_nonneg _) (sq_nonneg _)) hC₀
        ).trans_eq (by simp only [Kinv]; ring)
    linarith [show (M / (2 * Real.pi)) * C₁ * δ₀ +
        ((M ^ 3 / (2 * Real.pi)) * C₀ * δ₀ + Kinv * |x - p|⁻¹ ^ 2) =
        Kconst + Kinv * |x - p|⁻¹ ^ 2 by simp only [Kconst]; ring]
  have ha_cont : ContinuousOn a (Icc s t) :=
    fun x hx ↦ (ha x (hsub hx)).continuousAt.continuousWithinAt
  have hθ'_cont : ContinuousOn θ' (Icc s t) :=
    fun x hx ↦ (hθ'_d x hx).continuousAt.continuousWithinAt
  have hlhs_int_cont : ContinuousOn (fun x ↦ ‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2)
      (Icc s t) :=
    ((ha'_cont.mono hsub).norm.div hθ'_cont.abs fun x hx ↦ abs_ne_zero.mpr (hθ'_ne x hx)).add
      ((ha_cont.norm.mul hθ''_c.abs).div (hθ'_cont.pow 2)
        fun x hx ↦ pow_ne_zero 2 (hθ'_ne x hx))
  have hinv_sq_cont : ContinuousOn (fun x ↦ |x - p|⁻¹ ^ 2) (Icc s t) :=
    ((continuousOn_id.sub continuousOn_const).abs.inv₀
      fun x hx ↦ (lt_of_lt_of_le hδ₀_pos (hdist_ge x hx)).ne').pow 2
  have hinv_cont : ContinuousOn (fun x ↦ Kconst + Kinv * |x - p|⁻¹ ^ 2) (Icc s t) :=
    continuousOn_const.add (continuousOn_const.mul hinv_sq_cont)
  have hint_mono :
      ∫ x in s..t, (‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2) ≤
        ∫ x in s..t, (Kconst + Kinv * |x - p|⁻¹ ^ 2) :=
    intervalIntegral.integral_mono_on hst (hlhs_int_cont.intervalIntegrable_of_Icc hst)
      (hinv_cont.intervalIntegrable_of_Icc hst) hpt_bd
  have hrhs_eval : ∫ x in s..t, (Kconst + Kinv * |x - p|⁻¹ ^ 2) =
      (t - s) * Kconst + Kinv * ∫ x in s..t, |x - p|⁻¹ ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hinv_sq_cont.intervalIntegrable_of_Icc hst).const_mul Kinv),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
  have hKinv_nn : 0 ≤ Kinv := by positivity
  have hinv_sq_le := integral_inv_sq_sub_le hst_lt hδ₀_pos hsep
  have hterm_int : ∫ x in s..t, (‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2) ≤
      (t - s) * Kconst + (M / (2 * Real.pi)) * C₀ * δ₀ := by
    calc ∫ x in s..t, (‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2)
        ≤ (t - s) * Kconst + Kinv * ∫ x in s..t, |x - p|⁻¹ ^ 2 := hrhs_eval ▸ hint_mono
      _ ≤ (t - s) * Kconst + Kinv * δ₀⁻¹ := by gcongr
      _ = (t - s) * Kconst + (M / (2 * Real.pi)) * C₀ * δ₀ := by
          simp only [Kinv]; field_simp [Real.two_pi_pos.ne', hδ₀_pos.ne']
  calc ‖∫ x in s..t, Complex.exp ((2 * Real.pi * lam * ψ x : ℝ) * Complex.I) * a x‖
      ≤ ‖a t‖ / |θ' t| + ‖a s‖ / |θ' s| +
          ∫ x in s..t, (‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2) := hibp
    _ ≤ (M / Real.pi) * C₀ * δ₀ + ((t - s) * Kconst + (M / (2 * Real.pi)) * C₀ * δ₀) :=
        add_le_add hbd_end hterm_int
    _ = (3 * M / (2 * Real.pi)) * C₀ * δ₀ +
          (t - s) * ((M ^ 3 / (2 * Real.pi)) * C₀ + (M / (2 * Real.pi)) * C₁) * δ₀ := by
        simp only [Kconst]; ring

/-- **Linear-critical-phase 1D oscillatory integral estimate (critical-point regime)**:
if $u \le v$ with $[u, v] \subseteq [-M, M]$ ($M > 0$), $\psi'(x) = \varphi(x)(\alpha x + \beta)$
on $[u, v]$ with $r / M \le |\varphi(x)|$ and $|\varphi'(x)| \le M r$ ($r > 0$), $a$ is $C^1$ on
$[u, v]$ with $\|a(x)\| \le C_0$ and $\|a'(x)\| \le C_1$, and $\alpha \neq 0$, $\lambda \neq 0$,
then
$$
  \left\|\int_u^v e^{2\pi\mathrm{i}\lambda\psi(x)} a(x)\,\mathrm{d}x\right\|
  \le \left(2 + \frac{3M + M^4 + M^2}{\pi}\right)(r|\alpha\lambda|)^{-1/2}(C_0 + C_1).
$$ -/
theorem norm_intervalIntegral_exp_I_linearCritical
    {M r u v lam α β C₀ C₁ : ℝ} {ψ φ φ' : ℝ → ℝ} {a a' : ℝ → ℂ}
    (hM : 0 < M) (hr : 0 < r) (huv : u ≤ v) (hMu : -M ≤ u) (hvM : v ≤ M)
    (hlam : lam ≠ 0) (hα : α ≠ 0)
    (hψ : ∀ x ∈ Icc u v, HasDerivAt ψ (φ x * (α * x + β)) x)
    (hφ : ∀ x ∈ Icc u v, HasDerivAt φ (φ' x) x)
    (hφ'_cont : ContinuousOn φ' (Icc u v))
    (hφ_lb : ∀ x ∈ Icc u v, r / M ≤ |φ x|)
    (hφ'_ub : ∀ x ∈ Icc u v, |φ' x| ≤ M * r)
    (ha : ∀ x ∈ Icc u v, HasDerivAt a (a' x) x)
    (ha'_cont : ContinuousOn a' (Icc u v))
    (ha_ub : ∀ x ∈ Icc u v, ‖a x‖ ≤ C₀)
    (ha'_ub : ∀ x ∈ Icc u v, ‖a' x‖ ≤ C₁) :
    ‖∫ x in u..v, Complex.exp ((2 * Real.pi * lam * ψ x : ℝ) * Complex.I) * a x‖ ≤
      (2 + (3 * M + M ^ 4 + M ^ 2) / Real.pi) *
        (r * |α * lam|) ^ (-(1 / 2 : ℝ)) * (C₀ + C₁) := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (a u)).trans (ha_ub u ⟨le_rfl, huv⟩)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg (a' u)).trans (ha'_ub u ⟨le_rfl, huv⟩)
  let δ₀ : ℝ := (r * |α * lam|) ^ (-(1 / 2 : ℝ))
  have hral_pos : 0 < r * |α * lam| := mul_pos hr (abs_pos.mpr (mul_ne_zero hα hlam))
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hral_pos _
  let p : ℝ := -β / α
  let c₁ : ℝ := max u (min v (p - δ₀))
  let c₂ : ℝ := max u (min v (p + δ₀))
  have huc₁ : u ≤ c₁ := le_max_left _ _
  have hc₁c₂ : c₁ ≤ c₂ := max_le_max_left u (min_le_min_left v (by linarith))
  have hc₂v : c₂ ≤ v := max_le huv (min_le_left _ _)
  have hc₂_sub : c₂ - c₁ ≤ 2 * δ₀ := by
    have hmin : min v (p + δ₀) ≤ min v (p - δ₀) + 2 * δ₀ := by
      rcases le_total v (p - δ₀) with hv1 | hv1
      · rw [min_eq_left hv1]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right hv1]; exact (min_le_right _ _).trans (by linarith)
    have hmax : c₂ ≤ c₁ + 2 * δ₀ := max_le (by linarith [huc₁])
      (hmin.trans (by linarith [le_max_right u (min v (p - δ₀))]))
    linarith
  let F : ℝ → ℂ := fun x ↦ Complex.exp ((2 * Real.pi * lam * ψ x : ℝ) * Complex.I) * a x
  have hF_cont : ContinuousOn F (Icc u v) :=
    (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (fun x hx ↦ (hψ x hx).continuousAt.continuousWithinAt))).mul
        continuousOn_const)).mul (fun x hx ↦ (ha x hx).continuousAt.continuousWithinAt)
  have hint : ∀ s t, u ≤ s → s ≤ t → t ≤ v → IntervalIntegrable F volume s t :=
    fun s t hus hst htv ↦ (hF_cont.mono (Icc_subset_Icc hus htv)).intervalIntegrable_of_Icc hst
  have hsplit : ∫ x in u..v, F x =
      (∫ x in u..c₁, F x) + (∫ x in c₁..c₂, F x) + (∫ x in c₂..v, F x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hint u c₁ le_rfl huc₁ (hc₁c₂.trans hc₂v)) (hint c₁ c₂ huc₁ hc₁c₂ hc₂v),
      intervalIntegral.integral_add_adjacent_intervals
      (hint u c₂ le_rfl (huc₁.trans hc₁c₂) hc₂v) (hint c₂ v (huc₁.trans hc₁c₂) hc₂v le_rfl)]
  have hleft : ‖∫ x in u..c₁, F x‖ ≤
      (3 * M / (2 * Real.pi)) * C₀ * δ₀ +
        (c₁ - u) * ((M ^ 3 / (2 * Real.pi)) * C₀ + (M / (2 * Real.pi)) * C₁) * δ₀ := by
    rcases huc₁.eq_or_lt with h_eq | h_lt
    · rw [← h_eq, intervalIntegral.integral_same, norm_zero, sub_self, zero_mul]; positivity
    · have hc₁_le : c₁ ≤ p - δ₀ := by
        change max u (min v (p - δ₀)) ≤ p - δ₀
        rcases max_cases u (min v (p - δ₀)) with ⟨h, _⟩ | ⟨h, _⟩
        · exfalso; linarith
        · rw [h]; exact min_le_right _ _
      exact outer_linearCritical_ibp_bound hM hr hlam hα rfl huc₁
        (Icc_subset_Icc_right (hc₁c₂.trans hc₂v))
        (Or.inr fun x hx ↦ by linarith [hx.2, hc₁_le])
        hψ hφ hφ'_cont hφ_lb hφ'_ub ha ha'_cont ha_ub ha'_ub
  have hright : ‖∫ x in c₂..v, F x‖ ≤
      (3 * M / (2 * Real.pi)) * C₀ * δ₀ +
        (v - c₂) * ((M ^ 3 / (2 * Real.pi)) * C₀ + (M / (2 * Real.pi)) * C₁) * δ₀ := by
    rcases hc₂v.eq_or_lt with h_eq | h_lt
    · rw [h_eq, intervalIntegral.integral_same, norm_zero, sub_self, zero_mul]; positivity
    · have hc₂_ge : p + δ₀ ≤ c₂ := by
        have hmin_lt : min v (p + δ₀) < v := lt_of_le_of_lt (le_max_right u _) h_lt
        rcases min_cases v (p + δ₀) with ⟨h, _⟩ | ⟨h, _⟩
        · exfalso; linarith
        · exact h ▸ le_max_right u _
      exact outer_linearCritical_ibp_bound hM hr hlam hα rfl hc₂v
        (Icc_subset_Icc_left (huc₁.trans hc₁c₂))
        (Or.inl fun x hx ↦ by linarith [hx.1, hc₂_ge])
        hψ hφ hφ'_cont hφ_lb hφ'_ub ha ha'_cont ha_ub ha'_ub
  have hmid : ‖∫ x in c₁..c₂, F x‖ ≤ 2 * δ₀ * C₀ := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := C₀)
      (a := c₁) (b := c₂) (f := F) fun x hx ↦ by
        rw [Set.uIoc_of_le hc₁c₂] at hx
        simp only [F, norm_mul, norm_exp_ofReal_mul_I, one_mul]
        exact ha_ub x ⟨huc₁.trans hx.1.le, hx.2.trans hc₂v⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hc₁c₂)] at hbd
    exact (hbd.trans (mul_le_mul_of_nonneg_left hc₂_sub hC₀)).trans_eq (by ring)
  have hlen : (c₁ - u) + (v - c₂) ≤ 2 * M := by linarith
  have hrate_nn : 0 ≤ ((M ^ 3 / (2 * Real.pi)) * C₀ + (M / (2 * Real.pi)) * C₁) * δ₀ := by
    positivity
  calc ‖∫ x in u..v, F x‖
      ≤ ‖∫ x in u..c₁, F x‖ + ‖∫ x in c₁..c₂, F x‖ + ‖∫ x in c₂..v, F x‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((3 * M / (2 * Real.pi)) * C₀ * δ₀ +
          (c₁ - u) * ((M ^ 3 / (2 * Real.pi)) * C₀ + (M / (2 * Real.pi)) * C₁) * δ₀) +
          2 * δ₀ * C₀ + ((3 * M / (2 * Real.pi)) * C₀ * δ₀ +
          (v - c₂) * ((M ^ 3 / (2 * Real.pi)) * C₀ + (M / (2 * Real.pi)) * C₁) * δ₀) :=
        add_le_add (add_le_add hleft hmid) hright
    _ = (3 * M / Real.pi) * C₀ * δ₀ + 2 * δ₀ * C₀ +
          ((c₁ - u) + (v - c₂)) * (((M ^ 3 / (2 * Real.pi)) * C₀ +
            (M / (2 * Real.pi)) * C₁) * δ₀) := by ring
    _ ≤ (3 * M / Real.pi) * C₀ * δ₀ + 2 * δ₀ * C₀ +
          (2 * M) * (((M ^ 3 / (2 * Real.pi)) * C₀ + (M / (2 * Real.pi)) * C₁) * δ₀) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hlen hrate_nn)
    _ = (2 + (3 * M + M ^ 4) / Real.pi) * C₀ * δ₀ + (M ^ 2 / Real.pi) * C₁ * δ₀ := by
        field_simp [Real.pi_pos.ne']; ring
    _ ≤ (2 + (3 * M + M ^ 4 + M ^ 2) / Real.pi) * δ₀ * (C₀ + C₁) := by
        have h1 : 2 + (3 * M + M ^ 4) / Real.pi ≤ 2 + (3 * M + M ^ 4 + M ^ 2) / Real.pi :=
          add_le_add le_rfl (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg M))
            Real.pi_pos.le)
        have h2 : M ^ 2 / Real.pi ≤ 2 + (3 * M + M ^ 4 + M ^ 2) / Real.pi := by
          have hsub2 : M ^ 2 / Real.pi ≤ (3 * M + M ^ 4 + M ^ 2) / Real.pi :=
            div_le_div_of_nonneg_right (by linarith [hM, pow_nonneg hM.le 4]) Real.pi_pos.le
          linarith
        nlinarith [mul_nonneg hδ₀_pos.le hC₀, mul_nonneg hδ₀_pos.le hC₁]

private lemma linearNonStationary_deriv_ratio
    {M r lam α β x : ℝ} {φ φ' : ℝ → ℝ}
    (hM : 0 < M) (hr : 0 < r) (hlam : lam ≠ 0) (hβ : β ≠ 0) (hαβ : |α| ≤ |β| / (2 * M))
    (hφx : r / M ≤ |φ x|) (hφ'x : |φ' x| ≤ M * r) (hlinx : |β| / 2 ≤ |α * x + β|) :
    |2 * Real.pi * lam * (φ' x * (α * x + β) + φ x * α)| /
        (2 * Real.pi * lam * (φ x * (α * x + β))) ^ 2 ≤
      ((M ^ 3 + 1) / Real.pi) * (r * |β * lam|)⁻¹ := by
  have hφx_pos : 0 < |φ x| := lt_of_lt_of_le (div_pos hr hM) hφx
  have hlin_pos : 0 < |α * x + β| := lt_of_lt_of_le (div_pos (abs_pos.mpr hβ) zero_lt_two) hlinx
  have hnum : |2 * Real.pi * lam * (φ' x * (α * x + β) + φ x * α)| ≤
      2 * Real.pi * |lam| * (|φ' x| * |α * x + β| + |φ x| * |α|) := by
    rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (abs_add_le _ _).trans_eq (by simp only [abs_mul])
  have hden : (2 * Real.pi * lam * (φ x * (α * x + β))) ^ 2 =
      (2 * Real.pi * |lam| * |φ x| * |α * x + β|) ^ 2 := by
    rw [← sq_abs]; simp only [abs_mul, abs_of_pos Real.two_pi_pos]; ring_nf
  have hsplit : 2 * Real.pi * |lam| * (|φ' x| * |α * x + β| + |φ x| * |α|) /
      (2 * Real.pi * |lam| * |φ x| * |α * x + β|) ^ 2 =
      |φ' x| / (2 * Real.pi * |lam| * |φ x| ^ 2 * |α * x + β|) +
        |α| / (2 * Real.pi * |lam| * |φ x| * |α * x + β| ^ 2) := by
    field_simp [Real.two_pi_pos.ne', (abs_pos.mpr hlam).ne', hφx_pos.ne', hlin_pos.ne']
  have ht1 : |φ' x| / (2 * Real.pi * |lam| * |φ x| ^ 2 * |α * x + β|) ≤
      (M ^ 3 / Real.pi) * (r * |β * lam|)⁻¹ := by
    have hden_lb : 2 * Real.pi * |lam| * (r / M) ^ 2 * (|β| / 2) ≤
        2 * Real.pi * |lam| * |φ x| ^ 2 * |α * x + β| := by
      have h3 := mul_le_mul (pow_le_pow_left₀ (div_pos hr hM).le hφx 2) hlinx
        (div_nonneg (abs_nonneg _) zero_le_two) (sq_nonneg _)
      calc 2 * Real.pi * |lam| * (r / M) ^ 2 * (|β| / 2)
          = 2 * Real.pi * |lam| * ((r / M) ^ 2 * (|β| / 2)) := by ring
        _ ≤ 2 * Real.pi * |lam| * (|φ x| ^ 2 * |α * x + β|) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * Real.pi * |lam| * |φ x| ^ 2 * |α * x + β| := by ring
    calc |φ' x| / (2 * Real.pi * |lam| * |φ x| ^ 2 * |α * x + β|)
        ≤ (M * r) / (2 * Real.pi * |lam| * (r / M) ^ 2 * (|β| / 2)) :=
          div_le_div₀ (by positivity) hφ'x (by positivity) hden_lb
      _ = (M ^ 3 / Real.pi) * (r * |β * lam|)⁻¹ := by
          rw [abs_mul]; field_simp [Real.pi_pos.ne', hM.ne', hr.ne', (abs_pos.mpr hβ).ne',
            (abs_pos.mpr hlam).ne']
  have ht2 : |α| / (2 * Real.pi * |lam| * |φ x| * |α * x + β| ^ 2) ≤
      (1 / Real.pi) * (r * |β * lam|)⁻¹ := by
    have hden_lb : 2 * Real.pi * |lam| * (r / M) * (|β| / 2) ^ 2 ≤
        2 * Real.pi * |lam| * |φ x| * |α * x + β| ^ 2 := by
      have h3 := mul_le_mul hφx (pow_le_pow_left₀ (by positivity) hlinx 2)
        (sq_nonneg _) (by positivity)
      calc 2 * Real.pi * |lam| * (r / M) * (|β| / 2) ^ 2
          = 2 * Real.pi * |lam| * ((r / M) * (|β| / 2) ^ 2) := by ring
        _ ≤ 2 * Real.pi * |lam| * (|φ x| * |α * x + β| ^ 2) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * Real.pi * |lam| * |φ x| * |α * x + β| ^ 2 := by ring
    calc |α| / (2 * Real.pi * |lam| * |φ x| * |α * x + β| ^ 2)
        ≤ (|β| / (2 * M)) / (2 * Real.pi * |lam| * (r / M) * (|β| / 2) ^ 2) :=
          div_le_div₀ (by positivity) hαβ (by positivity) hden_lb
      _ = (1 / Real.pi) * (r * |β * lam|)⁻¹ := by
          rw [abs_mul]; field_simp [Real.pi_pos.ne', hM.ne', hr.ne', (abs_pos.mpr hβ).ne',
            (abs_pos.mpr hlam).ne']
  calc |2 * Real.pi * lam * (φ' x * (α * x + β) + φ x * α)| /
        (2 * Real.pi * lam * (φ x * (α * x + β))) ^ 2
      ≤ (2 * Real.pi * |lam| * (|φ' x| * |α * x + β| + |φ x| * |α|)) /
          (2 * Real.pi * |lam| * |φ x| * |α * x + β|) ^ 2 := by
        rw [hden]; exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = _ := hsplit
    _ ≤ (M ^ 3 / Real.pi) * (r * |β * lam|)⁻¹ + (1 / Real.pi) * (r * |β * lam|)⁻¹ :=
        add_le_add ht1 ht2
    _ = ((M ^ 3 + 1) / Real.pi) * (r * |β * lam|)⁻¹ := by ring

/-- **Linear-critical-phase 1D oscillatory integral estimate (non-stationary regime)**:
if $u \le v$ with $[u, v] \subseteq [-M, M]$ ($M > 0$), $\psi'(x) = \varphi(x)(\alpha x + \beta)$
on $[u, v]$ with $r / M \le |\varphi(x)|$ and $|\varphi'(x)| \le M r$ ($r > 0$), $a$ is $C^1$ on
$[u, v]$ with $\|a(x)\| \le C_0$ and $\|a'(x)\| \le C_1$, and $\beta \neq 0$,
$|\alpha| \le |\beta|/(2M)$, $\lambda \neq 0$, then
$$
  \left\|\int_u^v e^{2\pi\mathrm{i}\lambda\psi(x)} a(x)\,\mathrm{d}x\right\|
  \le \frac{4M + 2M^4 + 2M^2}{\pi}(r|\beta\lambda|)^{-1}(C_0 + C_1).
$$ -/
theorem norm_intervalIntegral_exp_I_linearNonStationary
    {M r u v lam α β C₀ C₁ : ℝ} {ψ φ φ' : ℝ → ℝ} {a a' : ℝ → ℂ}
    (hM : 0 < M) (hr : 0 < r) (huv : u ≤ v) (hMu : -M ≤ u) (hvM : v ≤ M)
    (hlam : lam ≠ 0) (hβ : β ≠ 0) (hαβ : |α| ≤ |β| / (2 * M))
    (hψ : ∀ x ∈ Icc u v, HasDerivAt ψ (φ x * (α * x + β)) x)
    (hφ : ∀ x ∈ Icc u v, HasDerivAt φ (φ' x) x)
    (hφ'_cont : ContinuousOn φ' (Icc u v))
    (hφ_lb : ∀ x ∈ Icc u v, r / M ≤ |φ x|)
    (hφ'_ub : ∀ x ∈ Icc u v, |φ' x| ≤ M * r)
    (ha : ∀ x ∈ Icc u v, HasDerivAt a (a' x) x)
    (ha'_cont : ContinuousOn a' (Icc u v))
    (ha_ub : ∀ x ∈ Icc u v, ‖a x‖ ≤ C₀)
    (ha'_ub : ∀ x ∈ Icc u v, ‖a' x‖ ≤ C₁) :
    ‖∫ x in u..v, Complex.exp ((2 * Real.pi * lam * ψ x : ℝ) * Complex.I) * a x‖ ≤
      ((4 * M + 2 * M ^ 4 + 2 * M ^ 2) / Real.pi) *
        (r * |β * lam|)⁻¹ * (C₀ + C₁) := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (a u)).trans (ha_ub u ⟨le_rfl, huv⟩)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg (a' u)).trans (ha'_ub u ⟨le_rfl, huv⟩)
  have hK_pos : 0 < r * |β * lam| := mul_pos hr (abs_pos.mpr (mul_ne_zero hβ hlam))
  rcases huv.eq_or_lt with rfl | _
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  obtain ⟨hθ_d, hθ'_d, hθ''_c⟩ := linearPhase_θ_derivs Subset.rfl hψ hφ hφ'_cont
  let θ' : ℝ → ℝ := fun x ↦ 2 * Real.pi * lam * (φ x * (α * x + β))
  let θ'' : ℝ → ℝ := fun x ↦ 2 * Real.pi * lam * (φ' x * (α * x + β) + φ x * α)
  have hlin_lb : ∀ x ∈ Icc u v, |β| / 2 ≤ |α * x + β| := fun x hx ↦ by
    have hxM : |x| ≤ M := abs_le.mpr ⟨hMu.trans hx.1, hx.2.trans hvM⟩
    have hax : |α * x| ≤ |β| / 2 := by
      rw [abs_mul]
      exact (mul_le_mul hαβ hxM (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hM.ne'])
    have hrev := abs_sub_abs_le_abs_sub β (-(α * x))
    rw [sub_neg_eq_add, abs_neg, add_comm β (α * x)] at hrev
    linarith
  have hθ'_lb : ∀ x ∈ Icc u v, Real.pi * (r * |β * lam|) / M ≤ |θ' x| := fun x hx ↦ by
    have heq : |θ' x| = 2 * Real.pi * |lam| * |φ x| * |α * x + β| := by
      simp only [θ', abs_mul, abs_of_pos Real.two_pi_pos]; ring
    have hfac : Real.pi * (r * |β * lam|) / M =
        2 * Real.pi * |lam| * (r / M) * (|β| / 2) := by rw [abs_mul]; ring
    rw [heq, hfac]; gcongr; exacts [hφ_lb x hx, hlin_lb x hx]
  have hθ'_ne : ∀ x ∈ Icc u v, θ' x ≠ 0 := fun x hx h0 ↦ by
    have h1 := hθ'_lb x hx; rw [h0, abs_zero] at h1
    have hpos : 0 < Real.pi * (r * |β * lam|) / M := div_pos (mul_pos Real.pi_pos hK_pos) hM
    linarith
  have hibp := norm_intervalIntegral_exp_I_le_of_nonvanishing_deriv huv hθ_d hθ'_d hθ''_c hθ'_ne
    ha ha'_cont
  have hinv_bd : ∀ x ∈ Icc u v, |θ' x|⁻¹ ≤ (M / Real.pi) * (r * |β * lam|)⁻¹ := fun x hx ↦ by
    refine (inv_anti₀ (div_pos (mul_pos Real.pi_pos hK_pos) hM) (hθ'_lb x hx)).trans_eq ?_
    field_simp [Real.pi_pos.ne', hK_pos.ne', hM.ne']
  have hbd_end : ‖a v‖ / |θ' v| + ‖a u‖ / |θ' u| ≤
      (2 * M / Real.pi) * C₀ * (r * |β * lam|)⁻¹ := by
    have hpt : ∀ x ∈ Icc u v, ‖a x‖ / |θ' x| ≤ (M / Real.pi) * C₀ * (r * |β * lam|)⁻¹ :=
        fun x hx ↦ by
      rw [div_eq_mul_inv]
      exact (mul_le_mul (ha_ub x hx) (hinv_bd x hx) (inv_nonneg.mpr (abs_nonneg _)) hC₀
        ).trans_eq (by ring)
    linarith [hpt v ⟨huv, le_rfl⟩, hpt u ⟨le_rfl, huv⟩,
      show (M / Real.pi) * C₀ * (r * |β * lam|)⁻¹ + (M / Real.pi) * C₀ * (r * |β * lam|)⁻¹ =
        (2 * M / Real.pi) * C₀ * (r * |β * lam|)⁻¹ by ring]
  let Bconst : ℝ := ((M / Real.pi) * C₁ + ((M ^ 3 + 1) / Real.pi) * C₀) * (r * |β * lam|)⁻¹
  have hpt_bd : ∀ x ∈ Icc u v,
      ‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2 ≤ Bconst := fun x hx ↦ by
    have h1 : ‖a' x‖ / |θ' x| ≤ (M / Real.pi) * C₁ * (r * |β * lam|)⁻¹ := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul (ha'_ub x hx) (hinv_bd x hx) (inv_nonneg.mpr (abs_nonneg _)) hC₁
        ).trans_eq (by ring)
    have h2 : ‖a x‖ * |θ'' x| / θ' x ^ 2 ≤ ((M ^ 3 + 1) / Real.pi) * C₀ * (r * |β * lam|)⁻¹ := by
      rw [mul_div_assoc]
      exact (mul_le_mul (ha_ub x hx) (linearNonStationary_deriv_ratio hM hr hlam hβ hαβ
        (hφ_lb x hx) (hφ'_ub x hx) (hlin_lb x hx))
        (div_nonneg (abs_nonneg _) (sq_nonneg _)) hC₀).trans_eq (by ring)
    linarith [show (M / Real.pi) * C₁ * (r * |β * lam|)⁻¹ +
        ((M ^ 3 + 1) / Real.pi) * C₀ * (r * |β * lam|)⁻¹ = Bconst by simp only [Bconst]; ring]
  have ha_cont : ContinuousOn a (Icc u v) := fun x hx ↦ (ha x hx).continuousAt.continuousWithinAt
  have hθ'_cont : ContinuousOn θ' (Icc u v) :=
    fun x hx ↦ (hθ'_d x hx).continuousAt.continuousWithinAt
  have hlhs_cont : ContinuousOn (fun x ↦ ‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2)
      (Icc u v) :=
    (ha'_cont.norm.div hθ'_cont.abs fun x hx ↦ abs_ne_zero.mpr (hθ'_ne x hx)).add
      ((ha_cont.norm.mul hθ''_c.abs).div (hθ'_cont.pow 2) fun x hx ↦ pow_ne_zero 2 (hθ'_ne x hx))
  have hint_const : ∫ x in u..v, (‖a' x‖ / |θ' x| + ‖a x‖ * |θ'' x| / θ' x ^ 2) ≤
      (v - u) * Bconst := by
    have hmono := intervalIntegral.integral_mono_on huv (hlhs_cont.intervalIntegrable_of_Icc huv)
      (intervalIntegrable_const (μ := volume)) hpt_bd
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hlen : v - u ≤ 2 * M := by linarith
  have hBconst_nn : 0 ≤ Bconst := by positivity
  calc ‖∫ x in u..v, Complex.exp ((2 * Real.pi * lam * ψ x : ℝ) * Complex.I) * a x‖
      ≤ (2 * M / Real.pi) * C₀ * (r * |β * lam|)⁻¹ + (v - u) * Bconst :=
        hibp.trans (add_le_add hbd_end hint_const)
    _ ≤ (2 * M / Real.pi) * C₀ * (r * |β * lam|)⁻¹ + (2 * M) * Bconst := by gcongr
    _ = ((4 * M + 2 * M ^ 4) / Real.pi) * C₀ * (r * |β * lam|)⁻¹ +
          ((2 * M ^ 2) / Real.pi) * C₁ * (r * |β * lam|)⁻¹ := by
        simp only [Bconst]; field_simp [Real.pi_pos.ne']; ring
    _ ≤ ((4 * M + 2 * M ^ 4 + 2 * M ^ 2) / Real.pi) * (r * |β * lam|)⁻¹ * (C₀ + C₁) := by
        have h1 : (4 * M + 2 * M ^ 4) / Real.pi ≤ (4 * M + 2 * M ^ 4 + 2 * M ^ 2) / Real.pi :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) Real.pi_pos.le
        have h2 : 2 * M ^ 2 / Real.pi ≤ (4 * M + 2 * M ^ 4 + 2 * M ^ 2) / Real.pi :=
          div_le_div_of_nonneg_right (by linarith [hM, pow_nonneg hM.le 4]) Real.pi_pos.le
        have hinv_nn : 0 ≤ (r * |β * lam|)⁻¹ := inv_nonneg.mpr hK_pos.le
        nlinarith [mul_nonneg hinv_nn hC₀, mul_nonneg hinv_nn hC₁]

/-- **Unified linear-critical-phase oscillatory integral bound**: for every $M > 0$, there exists
$C = C(M) > 0$ such that for all $r > 0$, $[u, v] \subseteq [-M, M]$ ($u \le v$),
$\lambda \neq 0$, $\alpha, \beta \in \mathbb{R}$, $\psi'(x) = \varphi(x)(\alpha x + \beta)$ with
$r / M \le |\varphi(x)|$ and $|\varphi'(x)| \le M r$ on $[u, v]$, and $C^1$ amplitude $a$ with
$\|a\| \le C_0$ and $\|a'\| \le C_1$ on $[u, v]$, both the critical-point decay
($\alpha \neq 0$) and non-stationary decay ($\beta \neq 0$, $|\alpha| \le |\beta| / (2M)$) hold
with the same constant $C$. -/
theorem exists_const_linearCriticalPhase_bound {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ {r u v lam α β C₀ C₁ : ℝ} {ψ φ φ' : ℝ → ℝ} {a a' : ℝ → ℂ},
      0 < r → u ≤ v → -M ≤ u → v ≤ M → lam ≠ 0 →
      (∀ x ∈ Icc u v, HasDerivAt ψ (φ x * (α * x + β)) x) →
      (∀ x ∈ Icc u v, HasDerivAt φ (φ' x) x) →
      ContinuousOn φ' (Icc u v) →
      (∀ x ∈ Icc u v, r / M ≤ |φ x|) →
      (∀ x ∈ Icc u v, |φ' x| ≤ M * r) →
      (∀ x ∈ Icc u v, HasDerivAt a (a' x) x) →
      ContinuousOn a' (Icc u v) →
      (∀ x ∈ Icc u v, ‖a x‖ ≤ C₀) →
      (∀ x ∈ Icc u v, ‖a' x‖ ≤ C₁) →
      (α ≠ 0 →
        ‖∫ x in u..v, Complex.exp ((2 * Real.pi * lam * ψ x : ℝ) * Complex.I) * a x‖ ≤
          C * (r * |α * lam|) ^ (-(1 / 2 : ℝ)) * (C₀ + C₁)) ∧
      (β ≠ 0 → |α| ≤ |β| / (2 * M) →
        ‖∫ x in u..v, Complex.exp ((2 * Real.pi * lam * ψ x : ℝ) * Complex.I) * a x‖ ≤
          C * (r * |β * lam|)⁻¹ * (C₀ + C₁)) := by
  refine ⟨2 + (4 * M + 2 * M ^ 4 + 2 * M ^ 2) / Real.pi, by positivity, ?_⟩
  intro r u v lam α β C₀ C₁ ψ φ φ' a a' hr huv hMu hvM hlam
    hψ hφ hφ'_cont hφ_lb hφ'_ub ha ha'_cont ha_ub ha'_ub
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (a u)).trans (ha_ub u ⟨le_rfl, huv⟩)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg (a' u)).trans (ha'_ub u ⟨le_rfl, huv⟩)
  refine ⟨fun hα ↦ ?_, fun hβ hαβ ↦ ?_⟩
  · refine (norm_intervalIntegral_exp_I_linearCritical hM hr huv hMu hvM hlam hα
      hψ hφ hφ'_cont hφ_lb hφ'_ub ha ha'_cont ha_ub ha'_ub).trans ?_
    have hcoeff : 2 + (3 * M + M ^ 4 + M ^ 2) / Real.pi ≤
        2 + (4 * M + 2 * M ^ 4 + 2 * M ^ 2) / Real.pi := by
      gcongr <;> linarith [pow_nonneg hM.le 4, pow_nonneg hM.le 2]
    have hrpow_nn : 0 ≤ (r * |α * lam|) ^ (-(1 / 2 : ℝ)) * (C₀ + C₁) := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff hrpow_nn
  · refine (norm_intervalIntegral_exp_I_linearNonStationary hM hr huv hMu hvM hlam hβ hαβ
      hψ hφ hφ'_cont hφ_lb hφ'_ub ha ha'_cont ha_ub ha'_ub).trans ?_
    have hcoeff : (4 * M + 2 * M ^ 4 + 2 * M ^ 2) / Real.pi ≤
        2 + (4 * M + 2 * M ^ 4 + 2 * M ^ 2) / Real.pi := by linarith
    have hinv_nn : 0 ≤ (r * |β * lam|)⁻¹ * (C₀ + C₁) := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff hinv_nn

/-- **$C^1$-supremum form of the linear-critical-phase oscillatory integral bound**: same as
`Fourier.exists_const_linearCriticalPhase_bound` with explicit $C^1$ supremum norm
`sSup ((fun x ↦ ‖a x‖) '' Icc u v) + sSup ((fun x ↦ ‖a' x‖) '' Icc u v)`. -/
theorem exists_const_linearCriticalPhase_bound_sSup {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ {r u v lam α β : ℝ} {ψ φ φ' : ℝ → ℝ} {a a' : ℝ → ℂ},
      0 < r → u ≤ v → -M ≤ u → v ≤ M → lam ≠ 0 →
      (∀ x ∈ Icc u v, HasDerivAt ψ (φ x * (α * x + β)) x) →
      (∀ x ∈ Icc u v, HasDerivAt φ (φ' x) x) →
      ContinuousOn φ' (Icc u v) →
      (∀ x ∈ Icc u v, r / M ≤ |φ x|) →
      (∀ x ∈ Icc u v, |φ' x| ≤ M * r) →
      (∀ x ∈ Icc u v, HasDerivAt a (a' x) x) →
      ContinuousOn a' (Icc u v) →
      (α ≠ 0 →
        ‖∫ x in u..v, Complex.exp ((2 * Real.pi * lam * ψ x : ℝ) * Complex.I) * a x‖ ≤
          C * (r * |α * lam|) ^ (-(1 / 2 : ℝ)) *
            (sSup ((fun x ↦ ‖a x‖) '' Icc u v) + sSup ((fun x ↦ ‖a' x‖) '' Icc u v))) ∧
      (β ≠ 0 → |α| ≤ |β| / (2 * M) →
        ‖∫ x in u..v, Complex.exp ((2 * Real.pi * lam * ψ x : ℝ) * Complex.I) * a x‖ ≤
          C * (r * |β * lam|)⁻¹ *
            (sSup ((fun x ↦ ‖a x‖) '' Icc u v) + sSup ((fun x ↦ ‖a' x‖) '' Icc u v))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_linearCriticalPhase_bound hM
  refine ⟨C, hC_pos, fun {r u v lam α β ψ φ φ' a a'}
      hr huv hMu hvM hlam hψ hφ hφ'_cont hφ_lb hφ'_ub ha ha'_cont ↦ ?_⟩
  have ha_cont : ContinuousOn a (Icc u v) :=
    fun x hx ↦ (ha x hx).continuousAt.continuousWithinAt
  have hbdd0 : BddAbove ((fun x ↦ ‖a x‖) '' Icc u v) := isCompact_Icc.bddAbove_image ha_cont.norm
  have hbdd1 : BddAbove ((fun x ↦ ‖a' x‖) '' Icc u v) := isCompact_Icc.bddAbove_image ha'_cont.norm
  exact hC hr huv hMu hvM hlam hψ hφ hφ'_cont hφ_lb hφ'_ub ha ha'_cont
    (fun x hx ↦ le_csSup hbdd0 (mem_image_of_mem _ hx))
    (fun x hx ↦ le_csSup hbdd1 (mem_image_of_mem _ hx))

/-! ### 3. Positive and Sharpness Witnesses for Linear Critical Phases -/

/-- **Quadratic-phase witness**: for $\psi(x) = x^2 / 2$ ($\varphi \equiv 1$, $\alpha = 1$,
$\beta = 0$) on $[-1, 1]$ and $\lambda \neq 0$, `norm_intervalIntegral_exp_I_linearCritical` yields
$\|\int_{-1}^1 e^{\pi \mathrm{i} \lambda x^2}\,\mathrm{d}x\| \le (2 + 5/\pi)|\lambda|^{-1/2}$. -/
theorem norm_intervalIntegral_exp_I_sq_half_le {lam : ℝ} (hlam : lam ≠ 0) :
    ‖∫ x in (-1 : ℝ)..1, Complex.exp ((2 * Real.pi * lam * (x ^ 2 / 2) : ℝ) * Complex.I)‖ ≤
      (2 + 5 / Real.pi) * |lam| ^ (-(1 / 2 : ℝ)) := by
  have h := norm_intervalIntegral_exp_I_linearCritical (M := 1) (r := 1) (u := -1) (v := 1)
    (lam := lam) (α := 1) (β := 0) (C₀ := 1) (C₁ := 0)
    (ψ := fun x ↦ x ^ 2 / 2) (φ := fun _ ↦ 1) (φ' := fun _ ↦ 0)
    (a := fun _ ↦ 1) (a' := fun _ ↦ 0)
    zero_lt_one zero_lt_one (by norm_num) le_rfl le_rfl hlam one_ne_zero
    (fun x _ ↦ by
      have hd := ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2
      convert hd using 1
      · ext y; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring)
    (fun x _ ↦ hasDerivAt_const x 1) continuousOn_const
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun x _ ↦ hasDerivAt_const x (1 : ℂ)) continuousOn_const
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
  simpa using h.trans_eq (by norm_num)

/-- **Linear non-stationary phase witness**: for $\psi(x) = x$ ($\varphi \equiv 1$, $\alpha = 0$,
$\beta = 1$) on $[0, 1]$ and $\lambda \neq 0$, `norm_intervalIntegral_exp_I_linearNonStationary`
yields $\|\int_0^1 e^{2\pi \mathrm{i} \lambda x}\,\mathrm{d}x\| \le (8/\pi)|\lambda|^{-1}$. -/
theorem norm_intervalIntegral_exp_I_linear_le {lam : ℝ} (hlam : lam ≠ 0) :
    ‖∫ x in (0 : ℝ)..1, Complex.exp ((2 * Real.pi * lam * x : ℝ) * Complex.I)‖ ≤
      (8 / Real.pi) * |lam|⁻¹ := by
  have h := norm_intervalIntegral_exp_I_linearNonStationary (M := 1) (r := 1) (u := 0) (v := 1)
    (lam := lam) (α := 0) (β := 1) (C₀ := 1) (C₁ := 0)
    (ψ := id) (φ := fun _ ↦ 1) (φ' := fun _ ↦ 0)
    (a := fun _ ↦ 1) (a' := fun _ ↦ 0)
    zero_lt_one zero_lt_one zero_le_one (by norm_num) le_rfl hlam one_ne_zero (by norm_num)
    (fun x _ ↦ by simpa using hasDerivAt_id x)
    (fun x _ ↦ hasDerivAt_const x 1) continuousOn_const
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun x _ ↦ hasDerivAt_const x (1 : ℂ)) continuousOn_const
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
  simpa using h.trans_eq (by norm_num)

/-- **Zero-frequency non-decay witness**: at $\lambda = 0$, for any phase $\psi$ and $u \le v$,
$\|\int_u^v e^{2\pi\mathrm{i}\cdot 0\cdot \psi(x)}\,\mathrm{d}x\| = v - u$, demonstrating that
$\lambda \neq 0$ cannot be omitted. -/
theorem norm_intervalIntegral_exp_I_zero_freq_eq (ψ : ℝ → ℝ) {u v : ℝ} (huv : u ≤ v) :
    ‖∫ x in u..v, Complex.exp ((2 * Real.pi * 0 * ψ x : ℝ) * Complex.I)‖ = v - u := by
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
    intervalIntegral.integral_const, Complex.real_smul, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (sub_nonneg.mpr huv)

/-- **Degenerate-phase non-decay witness**: when $\alpha = \beta = 0$ (constant phase
$\psi \equiv c$), $\|\int_u^v e^{2\pi\mathrm{i}\lambda c}\,\mathrm{d}x\| = v - u$ for every
$\lambda \in \mathbb{R}$, showing that $\alpha \neq 0$ or $\beta \neq 0$ is necessary. -/
theorem norm_intervalIntegral_exp_I_const_phase_eq (lam c : ℝ) {u v : ℝ} (huv : u ≤ v) :
    ‖∫ _ in u..v, Complex.exp ((2 * Real.pi * lam * c : ℝ) * Complex.I)‖ = v - u := by
  rw [intervalIntegral.integral_const, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv), norm_exp_ofReal_mul_I, mul_one]

end Fourier

/-! ### 4. Smoothed Frostman–L² Approximation Inequality -/

namespace MeasureTheory

private lemma frostman_box_enorm_le
    {a b η D x : ℝ} (hη : 0 < η) (hD : 0 ≤ D) {f : ℝ → ℂ}
    (hx : x ∈ Icc a b)
    (hf_lip : ∀ z ∈ Icc a b, ∀ y ∈ Icc (z - η) (z + η), ‖f z - f y‖ ≤ D * η)
    (hK_row : ∀ u y : ℝ,
      ({p : ℝ × ℝ | |p.1 - p.2| ≤ η}.indicator (fun _ ↦ (1 : ENNReal)) (u, y)) =
        (Icc (u - η) (u + η)).indicator (fun _ ↦ 1) y) :
    ‖f x‖ₑ ≤ (ENNReal.ofReal (2 * η))⁻¹ *
        (∫⁻ y, ({p : ℝ × ℝ | |p.1 - p.2| ≤ η}.indicator (fun _ ↦ (1 : ENNReal)) (x, y)) *
          ‖f y‖ₑ ∂(volume.restrict (Icc (a - η) (b + η)))) +
      ENNReal.ofReal (η * D) := by
  have h2η_pos : 0 < 2 * η := by positivity
  have hc2η_ne_zero : ENNReal.ofReal (2 * η) ≠ 0 := (ENNReal.ofReal_pos.mpr h2η_pos).ne'
  have hc2η_ne_top : ENNReal.ofReal (2 * η) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub_x : Icc (x - η) (x + η) ⊆ Icc (a - η) (b + η) :=
    Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2])
  have hvol_x : volume (Icc (x - η) (x + η)) = ENNReal.ofReal (2 * η) := by
    rw [Real.volume_Icc]; congr 1; ring
  have hineq_y : ∀ y ∈ Icc (x - η) (x + η), ‖f x‖ₑ ≤ ‖f y‖ₑ + ENNReal.ofReal (η * D) := by
    intro y hy
    have hreal : ‖f x‖ ≤ ‖f y‖ + η * D := by
      linarith [norm_sub_norm_le (f x) (f y), hf_lip x hx y hy]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hη.le hD)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hset_le : ∫⁻ _ in Icc (x - η) (x + η), ‖f x‖ₑ ∂volume ≤
      ∫⁻ y in Icc (x - η) (x + η), (‖f y‖ₑ + ENNReal.ofReal (η * D)) ∂volume :=
    setLIntegral_mono' measurableSet_Icc hineq_y
  have hset_l :
      ∫⁻ _ in Icc (x - η) (x + η), ‖f x‖ₑ ∂volume = ENNReal.ofReal (2 * η) * ‖f x‖ₑ := by
    rw [setLIntegral_const, hvol_x, mul_comm]
  have hset_r :
      ∫⁻ y in Icc (x - η) (x + η), (‖f y‖ₑ + ENNReal.ofReal (η * D)) ∂volume =
        (∫⁻ y, ({p : ℝ × ℝ | |p.1 - p.2| ≤ η}.indicator (fun _ ↦ (1 : ENNReal)) (x, y)) *
          ‖f y‖ₑ ∂(volume.restrict (Icc (a - η) (b + η)))) +
          ENNReal.ofReal (2 * η) * ENNReal.ofReal (η * D) := by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol_x,
      mul_comm (ENNReal.ofReal (η * D))]
    congr 1
    have hcongr :
        ∫⁻ y, ({p : ℝ × ℝ | |p.1 - p.2| ≤ η}.indicator (fun _ ↦ (1 : ENNReal)) (x, y)) *
          ‖f y‖ₑ ∂(volume.restrict (Icc (a - η) (b + η))) =
        ∫⁻ y in Icc (a - η) (b + η),
          (Icc (x - η) (x + η)).indicator (fun z ↦ ‖f z‖ₑ) y ∂volume :=
      lintegral_congr fun y ↦ by
        rw [hK_row x y]
        by_cases hy : y ∈ Icc (x - η) (x + η) <;> simp [hy]
    rw [hcongr, setLIntegral_indicator measurableSet_Icc, Set.inter_eq_left.mpr hsub_x]
  rw [hset_l, hset_r] at hset_le
  have hmul := mul_le_mul_right hset_le (ENNReal.ofReal (2 * η))⁻¹
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc2η_ne_zero hc2η_ne_top, one_mul, mul_add,
    ← mul_assoc, ENNReal.inv_mul_cancel hc2η_ne_zero hc2η_ne_top, one_mul] at hmul

/-- **Smoothed Frostman–$L^2$ approximation inequality (local Lipschitz form)**: if $a \le b$,
$\eta > 0$, $C_0 \ge 0$, $m([a, b]) \le 1$, $m([x - \eta, x + \eta]) \le C_0 \eta^s$ for all
$x \in \mathbb{R}$, and $f : \mathbb{R} \to \mathbb{C}$ is continuous on $[a - \eta, b + \eta]$
with $\|f(x) - f(y)\| \le D \eta$ whenever $x \in [a, b]$ and $|y - x| \le \eta$ ($D \ge 0$),
then
$$
  \int_{[a, b]} \|f(x)\|\,\mathrm{d}m(x)
  \le \sqrt{\frac{C_0}{2}}\,\eta^{(s - 1)/2}
      \left(\int_{[a - \eta, b + \eta]} \|f(y)\|^2\,\mathrm{d}y\right)^{1/2} + \eta D.
$$ -/
theorem integral_norm_Icc_le_l2_add_lipschitz_of_frostman
    {m : Measure ℝ} {a b η C₀ s D : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D)
    (hm_mass : m (Icc a b) ≤ 1)
    (hm_frost : ∀ x : ℝ, m (Icc (x - η) (x + η)) ≤ ENNReal.ofReal (C₀ * η ^ s))
    {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Icc (a - η) (b + η)))
    (hf_lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc (x - η) (x + η), ‖f x - f y‖ ≤ D * η) :
    ∫ x in Icc a b, ‖f x‖ ∂m ≤
      Real.sqrt (C₀ / 2) * η ^ ((s - 1) / 2) *
        Real.sqrt (∫ y in Icc (a - η) (b + η), ‖f y‖ ^ 2) + η * D := by
  let m₀ : Measure ℝ := m.restrict (Icc a b)
  let ν : Measure ℝ := volume.restrict (Icc (a - η) (b + η))
  have hm₀_univ : m₀ univ ≤ 1 := by simpa [m₀] using hm_mass
  have hm₀_fin : IsFiniteMeasure m₀ := ⟨hm₀_univ.trans_lt ENNReal.one_lt_top⟩
  have hsub : Icc a b ⊆ Icc (a - η) (b + η) := Icc_subset_Icc (by linarith) (by linarith)
  have hf_meas_m₀ : AEStronglyMeasurable f m₀ :=
    (hf_cont.mono hsub).aestronglyMeasurable measurableSet_Icc
  have hf_meas_ν : AEStronglyMeasurable f ν := hf_cont.aestronglyMeasurable measurableSet_Icc
  let Kset : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| ≤ η}
  have hKset_meas : MeasurableSet Kset :=
    (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
  let K : ℝ × ℝ → ENNReal := Kset.indicator (fun _ ↦ (1 : ENNReal))
  have hK_meas : Measurable K := measurable_const.indicator hKset_meas
  have hK_row : ∀ x y : ℝ, K (x, y) = (Icc (x - η) (x + η)).indicator (fun _ ↦ 1) y := fun x y ↦ by
    by_cases hxy : |x - y| ≤ η
    · have hy : y ∈ Icc (x - η) (x + η) := by
        rw [abs_sub_le_iff] at hxy; exact ⟨by linarith, by linarith⟩
      simp only [K, Set.indicator_of_mem (show (x, y) ∈ Kset from hxy), Set.indicator_of_mem hy]
    · have hy : y ∉ Icc (x - η) (x + η) :=
        fun hy ↦ hxy (abs_sub_le_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      simp only [K, Set.indicator_of_notMem (show (x, y) ∉ Kset from hxy),
        Set.indicator_of_notMem hy]
  have hK_col : ∀ x y : ℝ, K (x, y) = (Icc (y - η) (y + η)).indicator (fun _ ↦ 1) x := fun x y ↦ by
    by_cases hxy : |x - y| ≤ η
    · have hx : x ∈ Icc (y - η) (y + η) := by
        rw [abs_sub_le_iff] at hxy; exact ⟨by linarith, by linarith⟩
      simp only [K, Set.indicator_of_mem (show (x, y) ∈ Kset from hxy), Set.indicator_of_mem hx]
    · have hx : x ∉ Icc (y - η) (y + η) :=
        fun hx ↦ hxy (abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      simp only [K, Set.indicator_of_notMem (show (x, y) ∉ Kset from hxy),
        Set.indicator_of_notMem hx]
  have h2η_pos : 0 < 2 * η := by positivity
  have hc2η_ne_zero : ENNReal.ofReal (2 * η) ≠ 0 := (ENNReal.ofReal_pos.mpr h2η_pos).ne'
  have hc2η_ne_top : ENNReal.ofReal (2 * η) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv2η_ne_top : (ENNReal.ofReal (2 * η))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc2η_ne_zero
  have hae_x : ∀ᵐ x ∂m₀,
      ‖f x‖ₑ ≤ (ENNReal.ofReal (2 * η))⁻¹ * (∫⁻ y, K (x, y) * ‖f y‖ₑ ∂ν) +
        ENNReal.ofReal (η * D) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact frostman_box_enorm_le hη hD hx hf_lip hK_row
  have hK_mul_meas : AEMeasurable (Function.uncurry (fun x y ↦ K (x, y) * ‖f y‖ₑ)) (m₀.prod ν) :=
    hK_meas.aemeasurable.mul hf_meas_ν.eNorm.comp_snd
  let ρ : ℝ → ENNReal := fun y ↦ (ENNReal.ofReal (2 * η))⁻¹ * m₀ (Icc (y - η) (y + η))
  have hrow : ∀ y : ℝ, m₀ (Icc (y - η) (y + η)) = ∫⁻ x, K (x, y) ∂m₀ := fun y ↦ by
    have heq : ∫⁻ x, K (x, y) ∂m₀ =
        ∫⁻ x, (Icc (y - η) (y + η)).indicator (fun _ ↦ (1 : ENNReal)) x ∂m₀ :=
      lintegral_congr fun x ↦ hK_col x y
    rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul]
  have hρ_meas : Measurable ρ := by
    rw [show ρ = fun y ↦ (ENNReal.ofReal (2 * η))⁻¹ * ∫⁻ x, K (x, y) ∂m₀ by
      ext y; simp only [ρ, hrow]]
    exact measurable_const.mul hK_meas.lintegral_prod_left'
  have hswap1 :
      (ENNReal.ofReal (2 * η))⁻¹ * ∫⁻ x, (∫⁻ y, K (x, y) * ‖f y‖ₑ ∂ν) ∂m₀ =
        ∫⁻ y, ‖f y‖ₑ * ρ y ∂ν := by
    rw [lintegral_lintegral_swap hK_mul_meas, ← lintegral_const_mul' _ _ hinv2η_ne_top]
    refine lintegral_congr fun y ↦ ?_
    have hcol : ∫⁻ x, K (x, y) * ‖f y‖ₑ ∂m₀ = m₀ (Icc (y - η) (y + η)) * ‖f y‖ₑ := by
      have heq : (fun x ↦ K (x, y) * ‖f y‖ₑ) =
          fun x ↦ (Icc (y - η) (y + η)).indicator (fun _ ↦ ‖f y‖ₑ) x := by
        ext x; rw [hK_col x y]; by_cases hx : x ∈ Icc (y - η) (y + η) <;> simp [hx]
      rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const]; ring
    rw [hcol]; simp only [ρ]; ring
  have hm₀_int_le : ∫⁻ x, ‖f x‖ₑ ∂m₀ ≤ (∫⁻ y, ‖f y‖ₑ * ρ y ∂ν) + ENNReal.ofReal (η * D) := by
    calc ∫⁻ x, ‖f x‖ₑ ∂m₀
        ≤ ∫⁻ x, ((ENNReal.ofReal (2 * η))⁻¹ * (∫⁻ y, K (x, y) * ‖f y‖ₑ ∂ν) +
            ENNReal.ofReal (η * D)) ∂m₀ := lintegral_mono_ae hae_x
      _ = (ENNReal.ofReal (2 * η))⁻¹ * (∫⁻ x, ∫⁻ y, K (x, y) * ‖f y‖ₑ ∂ν ∂m₀) +
            ENNReal.ofReal (η * D) * m₀ univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ hinv2η_ne_top,
            lintegral_const]
      _ ≤ (∫⁻ y, ‖f y‖ₑ * ρ y ∂ν) + ENNReal.ofReal (η * D) * 1 := by rw [hswap1]; gcongr
      _ = (∫⁻ y, ‖f y‖ₑ * ρ y ∂ν) + ENNReal.ofReal (η * D) := by rw [mul_one]
  have hρ_ub : ∀ y : ℝ, ρ y ≤ ENNReal.ofReal ((C₀ / 2) * η ^ (s - 1)) := fun y ↦ by
    have hm_le : m₀ (Icc (y - η) (y + η)) ≤ ENNReal.ofReal (C₀ * η ^ s) :=
      (Measure.restrict_apply_le _ _).trans (hm_frost y)
    refine (mul_le_mul_right hm_le (ENNReal.ofReal (2 * η))⁻¹).trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos h2η_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr h2η_pos.le)]
    congr 1; rw [Real.rpow_sub_one hη.ne']; ring
  have hρ_l1 : ∫⁻ y, ρ y ∂ν ≤ 1 := by
    have hrew : (fun y ↦ ρ y) = fun y ↦ (ENNReal.ofReal (2 * η))⁻¹ * ∫⁻ x, K (x, y) ∂m₀ := by
      ext y; simp only [ρ, hrow]
    have hK_aem : AEMeasurable (Function.uncurry (fun x y ↦ K (x, y))) (m₀.prod ν) :=
      hK_meas.aemeasurable
    rw [hrew, lintegral_const_mul' _ _ hinv2η_ne_top, ← lintegral_lintegral_swap hK_aem]
    have hinner : ∀ x : ℝ, ∫⁻ y, K (x, y) ∂ν ≤ ENNReal.ofReal (2 * η) := fun x ↦ by
      have heq : ∫⁻ y, K (x, y) ∂ν =
          ∫⁻ y, (Icc (x - η) (x + η)).indicator (fun _ ↦ (1 : ENNReal)) y ∂ν :=
        lintegral_congr fun y ↦ hK_row x y
      rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul]
      exact (Measure.restrict_apply_le _ _).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
    calc (ENNReal.ofReal (2 * η))⁻¹ * ∫⁻ x, (∫⁻ y, K (x, y) ∂ν) ∂m₀
        ≤ (ENNReal.ofReal (2 * η))⁻¹ * ∫⁻ _ : ℝ, ENNReal.ofReal (2 * η) ∂m₀ := by
          gcongr with x; exact hinner x
      _ = ((ENNReal.ofReal (2 * η))⁻¹ * ENNReal.ofReal (2 * η)) * m₀ univ := by
          rw [lintegral_const, mul_assoc]
      _ = m₀ univ := by rw [ENNReal.inv_mul_cancel hc2η_ne_zero hc2η_ne_top, one_mul]
      _ ≤ 1 := hm₀_univ
  have hρ_l2 : ∫⁻ y, ρ y ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal ((C₀ / 2) * η ^ (s - 1)) := by
    calc ∫⁻ y, ρ y ^ (2 : ℝ) ∂ν
        = ∫⁻ y, ρ y * ρ y ∂ν := lintegral_congr fun y ↦ by rw [ENNReal.rpow_two]; ring
      _ ≤ ∫⁻ y, ENNReal.ofReal ((C₀ / 2) * η ^ (s - 1)) * ρ y ∂ν :=
          lintegral_mono fun y ↦ mul_le_mul_left (hρ_ub y) (ρ y)
      _ = ENNReal.ofReal ((C₀ / 2) * η ^ (s - 1)) * ∫⁻ y, ρ y ∂ν := lintegral_const_mul _ hρ_meas
      _ ≤ ENNReal.ofReal ((C₀ / 2) * η ^ (s - 1)) * 1 := mul_le_mul_right hρ_l1 _
      _ = ENNReal.ofReal ((C₀ / 2) * η ^ (s - 1)) := mul_one _
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq ν h22 hf_meas_ν.eNorm hρ_meas.aemeasurable
  have hl2_f_fin : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hf_cont.norm
    have hB_nn : 0 ≤ B := (norm_nonneg (f (a - η))).trans
      (hB (mem_image_of_mem _ ⟨le_rfl, by linarith⟩))
    have hae_B : ∀ᵐ y ∂ν, ‖f y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hB (mem_image_of_mem _ hy)) 2)
    have hν_fin : ν univ < ⊤ := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    calc ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (B ^ 2) ∂ν := lintegral_mono_ae hae_B
      _ = ENNReal.ofReal (B ^ 2) * ν univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν_fin
  have h1_ne_top : (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hl2_f_fin.ne).ne
  have h2_ne_top : (ENNReal.ofReal ((C₀ / 2) * η ^ (s - 1))) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top h1_ne_top h2_ne_top, ENNReal.ofReal_ne_top⟩)
    (hm₀_int_le.trans (add_le_add (hcs.trans (by gcongr)) le_rfl))
  have hlhs_eq : (∫⁻ x, ‖f x‖ₑ ∂m₀).toReal = ∫ x in Icc a b, ‖f x‖ ∂m :=
    (integral_norm_eq_lintegral_eNorm hf_meas_m₀).symm
  have hl2_f_eq : (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν).toReal =
      ∫ y in Icc (a - η) (b + η), ‖f y‖ ^ 2 := by
    have heq : (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν) = ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂ν :=
      lintegral_congr fun y ↦ by
        rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [heq, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hf_meas_ν.norm.pow 2)]
  have hconst_eq : ((ENNReal.ofReal ((C₀ / 2) * η ^ (s - 1))) ^ (1 / 2 : ℝ)).toReal =
      Real.sqrt (C₀ / 2) * η ^ ((s - 1) / 2) := by
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hη.le,
      ← Real.sqrt_eq_rpow]
    ring_nf
  rw [hlhs_eq, ENNReal.toReal_add (ENNReal.mul_ne_top h1_ne_top h2_ne_top) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hl2_f_eq, ← Real.sqrt_eq_rpow, hconst_eq,
    ENNReal.toReal_ofReal (mul_nonneg hη.le hD)] at htoReal
  linarith

/-- **Smoothed Frostman–$L^2$ approximation inequality**: if $a \le b$, $\eta > 0$, $C_0 \ge 0$,
$m([a, b]) \le 1$, $m([x - \eta, x + \eta]) \le C_0 \eta^s$ for all $x \in \mathbb{R}$, and
$f : \mathbb{R} \to \mathbb{C}$ is differentiable on $[a - \eta, b + \eta]$ with $\|f'(x)\| \le D$,
then
$$
  \int_{[a, b]} \|f(x)\|\,\mathrm{d}m(x)
  \le \sqrt{\frac{C_0}{2}}\,\eta^{(s - 1)/2}
      \left(\int_{[a - \eta, b + \eta]} \|f(y)\|^2\,\mathrm{d}y\right)^{1/2} + \eta D.
$$ -/
theorem integral_norm_Icc_le_l2_add_deriv_of_frostman
    {m : Measure ℝ} {a b η C₀ s D : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (hC₀ : 0 ≤ C₀)
    (hm_mass : m (Icc a b) ≤ 1)
    (hm_frost : ∀ x : ℝ, m (Icc (x - η) (x + η)) ≤ ENNReal.ofReal (C₀ * η ^ s))
    {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Icc (a - η) (b + η), HasDerivAt f (f' x) x)
    (hf'_ub : ∀ x ∈ Icc (a - η) (b + η), ‖f' x‖ ≤ D) :
    ∫ x in Icc a b, ‖f x‖ ∂m ≤
      Real.sqrt (C₀ / 2) * η ^ ((s - 1) / 2) *
        Real.sqrt (∫ y in Icc (a - η) (b + η), ‖f y‖ ^ 2) + η * D := by
  have haη_mem : a - η ∈ Icc (a - η) (b + η) := ⟨le_rfl, by linarith⟩
  have hD : 0 ≤ D := (norm_nonneg (f' (a - η))).trans (hf'_ub (a - η) haη_mem)
  have hf_cont : ContinuousOn f (Icc (a - η) (b + η)) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hf_lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc (x - η) (x + η), ‖f x - f y‖ ≤ D * η := by
    intro x hx y hy
    have hsub : Icc a b ⊆ Icc (a - η) (b + η) := Icc_subset_Icc (by linarith) (by linarith)
    have hsub_x : Icc (x - η) (x + η) ⊆ Icc (a - η) (b + η) :=
      Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2])
    have hmvt := (convex_Icc (a - η) (b + η)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hf z hz).hasDerivWithinAt) hf'_ub (hsub_x hy) (hsub hx)
    have hdist : ‖x - y‖ ≤ η := by
      rw [Real.norm_eq_abs, abs_sub_le_iff]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hD)
  exact integral_norm_Icc_le_l2_add_lipschitz_of_frostman hab hη hC₀ hD hm_mass hm_frost
    hf_cont hf_lip

/-- **Unit-constant smoothed Frostman–$L^2$ approximation inequality**: specialization of
`MeasureTheory.integral_norm_Icc_le_l2_add_deriv_of_frostman` to $C_0 = 1$, using
$\sqrt{1/2} \le 1$ to obtain coefficient $1$ in front of $\eta^{(s - 1)/2} \|f\|_{L^2}$. -/
theorem integral_norm_Icc_le_l2_add_deriv_of_frostman_one
    {m : Measure ℝ} {a b η s D : ℝ}
    (hab : a ≤ b) (hη : 0 < η)
    (hm_mass : m (Icc a b) ≤ 1)
    (hm_frost : ∀ x : ℝ, m (Icc (x - η) (x + η)) ≤ ENNReal.ofReal (η ^ s))
    {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Icc (a - η) (b + η), HasDerivAt f (f' x) x)
    (hf'_ub : ∀ x ∈ Icc (a - η) (b + η), ‖f' x‖ ≤ D) :
    ∫ x in Icc a b, ‖f x‖ ∂m ≤
      η ^ ((s - 1) / 2) * Real.sqrt (∫ y in Icc (a - η) (b + η), ‖f y‖ ^ 2) + η * D := by
  have hm_frost' : ∀ x : ℝ, m (Icc (x - η) (x + η)) ≤ ENNReal.ofReal (1 * η ^ s) := by
    simpa [one_mul] using hm_frost
  have h := integral_norm_Icc_le_l2_add_deriv_of_frostman hab hη zero_le_one hm_mass hm_frost'
    hf hf'_ub
  have hsqrt : Real.sqrt (1 / 2 : ℝ) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
  have hnn : 0 ≤ η ^ ((s - 1) / 2) * Real.sqrt (∫ y in Icc (a - η) (b + η), ‖f y‖ ^ 2) := by
    positivity
  calc ∫ x in Icc a b, ‖f x‖ ∂m
      ≤ Real.sqrt (1 / 2) * η ^ ((s - 1) / 2) *
          Real.sqrt (∫ y in Icc (a - η) (b + η), ‖f y‖ ^ 2) + η * D := h
    _ ≤ 1 * (η ^ ((s - 1) / 2) * Real.sqrt (∫ y in Icc (a - η) (b + η), ‖f y‖ ^ 2)) +
          η * D := by nlinarith
    _ = η ^ ((s - 1) / 2) * Real.sqrt (∫ y in Icc (a - η) (b + η), ‖f y‖ ^ 2) + η * D := by
        ring

/-- **Smoothed Frostman–$L^2$ approximation via `MeasureTheory.IsFrostmanMeasure`**: bridges the
canonical metric Frostman predicate `IsFrostmanMeasure m s (ENNReal.ofReal C₀) r₀` to the
interval estimate `MeasureTheory.integral_norm_Icc_le_l2_add_deriv_of_frostman` whenever
`ENNReal.ofReal η ≤ r₀`. -/
theorem integral_norm_Icc_le_l2_add_deriv_of_isFrostmanMeasure
    {m : Measure ℝ} {a b η C₀ s D : ℝ} {r₀ : ENNReal}
    (hab : a ≤ b) (hη : 0 < η) (hC₀ : 0 ≤ C₀) (hη_le : ENNReal.ofReal η ≤ r₀)
    (hm_mass : m (Icc a b) ≤ 1)
    (hm_frost : IsFrostmanMeasure m s (ENNReal.ofReal C₀) r₀)
    {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Icc (a - η) (b + η), HasDerivAt f (f' x) x)
    (hf'_ub : ∀ x ∈ Icc (a - η) (b + η), ‖f' x‖ ≤ D) :
    ∫ x in Icc a b, ‖f x‖ ∂m ≤
      Real.sqrt (C₀ / 2) * η ^ ((s - 1) / 2) *
        Real.sqrt (∫ y in Icc (a - η) (b + η), ‖f y‖ ^ 2) + η * D := by
  have hm_icc : ∀ x : ℝ, m (Icc (x - η) (x + η)) ≤ ENNReal.ofReal (C₀ * η ^ s) := fun x ↦ by
    let η' : NNReal := ⟨η, hη.le⟩
    have hball : Icc (x - η) (x + η) = Metric.closedEBall x (ENNReal.ofReal η) := by
      rw [← Real.closedBall_eq_Icc, show η = (η' : ℝ) from rfl,
        ← Metric.closedEBall_coe, ENNReal.ofReal_coe_nnreal]
    rw [hball]
    refine (hm_frost.measure_closedEBall_le x hη_le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos hη, ← ENNReal.ofReal_mul hC₀]
  exact integral_norm_Icc_le_l2_add_deriv_of_frostman hab hη hC₀ hm_mass hm_icc hf hf'_ub

/-! ### 5. Positive and Negative Witnesses for Frostman–L² Approximation -/

/-- **Normalized Lebesgue Frostman witness**: `(1 / 2 : ENNReal) • volume.restrict (Icc 0 2)` is a
probability measure on `[0, 2]` satisfying `IsFrostmanMeasure _ 1 (ENNReal.ofReal 1) 1`. -/
theorem isFrostmanMeasure_half_volume_restrict_Icc_zero_two :
    IsFrostmanMeasure ((1 / 2 : ENNReal) • volume.restrict (Icc (0 : ℝ) 2))
      1 (ENNReal.ofReal 1) 1 := by
  refine isFrostmanMeasure_of_closedBall_le (r₀ := 1) zero_lt_one ENNReal.ofReal_ne_top
    fun x r _ ↦ ?_
  calc ((1 / 2 : ENNReal) • volume.restrict (Icc (0 : ℝ) 2)) (Metric.closedBall x r)
      = (1 / 2 : ENNReal) * (volume.restrict (Icc (0 : ℝ) 2)) (Metric.closedBall x r) := by simp
    _ ≤ (1 / 2 : ENNReal) * volume (Metric.closedBall x r) :=
        mul_le_mul_right (Measure.restrict_apply_le _ _) _
    _ = (1 / 2 : ENNReal) * ENNReal.ofReal (2 * (r : ℝ)) := by rw [Real.volume_closedBall x r]
    _ = ENNReal.ofReal 1 * (r : ENNReal) ^ (1 : ℝ) := by
        rw [ENNReal.rpow_one, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ← mul_assoc]
        norm_num [ENNReal.inv_mul_cancel]

/-- **Positive Frostman–$L^2$ approximation witness**: for normalized Lebesgue measure
$m = \frac{1}{2} \mathrm{Leb}|_{[0, 2]}$, linear function $f(x) = x$, and $\eta = 1/2$, the
Frostman–$L^2$ inequality yields
$\int_{[0, 2]} \|x\|\,\mathrm{d}m(x) \le
  \sqrt{1/2} (\int_{-1/2}^{5/2} y^2\,\mathrm{d}y)^{1/2} + 1/2$. -/
theorem integral_norm_Icc_zero_two_half_volume_witness :
    let m : Measure ℝ := (1 / 2 : ENNReal) • volume.restrict (Icc (0 : ℝ) 2)
    ∫ x in Icc (0 : ℝ) 2, ‖(x : ℂ)‖ ∂m ≤
      Real.sqrt (1 / 2) * (1 / 2 : ℝ) ^ ((1 - 1 : ℝ) / 2) *
        Real.sqrt (∫ y in Icc ((0 : ℝ) - 1 / 2) (2 + 1 / 2), ‖(y : ℂ)‖ ^ 2) + (1 / 2 : ℝ) * 1 := by
  intro m
  have hm_mass : m (Icc (0 : ℝ) 2) ≤ 1 := by
    simp only [m, smul_apply, smul_eq_mul, Measure.restrict_apply_self, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_ofNat]
    norm_num [ENNReal.inv_mul_cancel]
  exact integral_norm_Icc_le_l2_add_deriv_of_isFrostmanMeasure (a := 0) (b := 2) (η := 1 / 2)
    (C₀ := 1) (s := 1) (D := 1) (r₀ := 1) (by norm_num) (by norm_num) zero_le_one
    (ENNReal.ofReal_le_one.mpr (by norm_num)) hm_mass
    isFrostmanMeasure_half_volume_restrict_Icc_zero_two
    (f := fun x : ℝ ↦ (x : ℂ)) (f' := fun _ ↦ (1 : ℂ))
    (fun x _ ↦ (hasDerivAt_id x).ofReal_comp)
    (fun _ _ ↦ by norm_num)

/-- **Negative witness showing necessity of the Frostman condition**: for the Dirac probability
measure $\delta_0$ on $[0, 0]$, $f \equiv 1$ ($D = 0$), $s = 2$, $C_0 = 1$, and $\eta = 1/4$, the
left-hand side $\int_{[0, 0]} \|1\|\,\mathrm{d}\delta_0 = 1$ strictly exceeds the Frostman–$L^2$
right-hand side $\sqrt{1/2}\,(1/4)^{(2-1)/2} (\int_{[-1/4, 1/4]} 1\,\mathrm{d}y)^{1/2} = 1/4$. -/
theorem dirac_zero_frostman_approx_counterexample :
    let m : Measure ℝ := Measure.dirac 0
    m (Icc (0 : ℝ) 0) ≤ 1 ∧
    Real.sqrt (1 / 2) * (1 / 4 : ℝ) ^ ((2 - 1 : ℝ) / 2) *
        Real.sqrt (∫ _ in Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4), ‖(1 : ℂ)‖ ^ 2) + (1 / 4 : ℝ) * 0 <
      ∫ _ in Icc (0 : ℝ) 0, ‖(1 : ℂ)‖ ∂m := by
  intro m
  refine ⟨by simp [m], ?_⟩
  have hlhs : ∫ _ in Icc (0 : ℝ) 0, ‖(1 : ℂ)‖ ∂m = 1 := by simp [m]
  have hrhs_int : ∫ _ in Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4), ‖(1 : ℂ)‖ ^ 2 = 1 / 2 := by
    simp; norm_num
  have hrpow : (1 / 4 : ℝ) ^ ((2 - 1 : ℝ) / 2) = 1 / 2 := by
    rw [show (2 - 1 : ℝ) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hlhs, hrhs_int, hrpow]
  have hmul : Real.sqrt (1 / 2 : ℝ) * (1 / 2) * Real.sqrt (1 / 2) + 1 / 4 * 0 = 1 / 4 := by
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

end MeasureTheory

