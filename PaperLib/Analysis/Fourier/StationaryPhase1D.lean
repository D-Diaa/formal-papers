/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# One-Dimensional Stationary Phase Asymptotic Expansion

This module proves the one-dimensional stationary phase asymptotic expansion with explicit leading
Fresnel constant and $O(\lambda^{-1})$ remainder (Stein, *Harmonic Analysis*, Chapter VIII,
Proposition 3 and Remark 1.3.4) for $C^5$ real phases with a unique nondegenerate critical point
and $C^2$ amplitudes.

The proof proceeds in four elementary steps without invoking the inverse function theorem:
1. **Finite-interval quadratic Fresnel asymptotic**
   (`MeasureTheory.integral_exp_I_mul_sq_asymptotic`): for $A < 0 < B$ and $\omega > 0$, rescaling
   and applying the improper Fresnel tail asymptotics from
   `PaperLib.Analysis.SpecialFunctions.FresnelTransition` yields
   $\int_A^B e^{i \omega y^2}\,dy = e^{i\pi/4} \sqrt{\pi/\omega} + O(\omega^{-1})$ with the
   explicit constant $3/|A| + 3/B$.
2. **Non-stationary integration by parts** on subintervals where $P' \neq 0$, giving an
   $O(\lambda^{-1})$ bound for $C^2$ phases and $C^1$ amplitudes.
3. **1D Morse coordinate without inversion**: using Hadamard's quadratic remainder
   $q(t) = \int_0^1 (1 - s) P''(s t)\,ds$ and the $C^3$ local coordinate
   $u(t) = t \sqrt{2 q(t) / P''(0)}$ satisfying $P(t) = \frac{1}{2} P''(0) u(t)^2$ on
   $[-\rho, \rho]$, we split $\eta(t) = \eta(0) u'(t) + H(t)$ with $H(0) = 0$. The leading term
   changes variables directly to a quadratic Fresnel integral via
   `intervalIntegral.integral_deriv_smul_comp`, while $H(t) / P'(t)$ extends to a $C^1$ function
   on $[-\rho, \rho]$ via Hadamard's first-order quotient and integrates by parts to
   $O(\lambda^{-1})$.
4. **Signed and $e^{2\pi i \lambda P(t)}$ forms**: complex conjugation yields the
   negative-frequency asymptotic, and rescaling $\lambda \mapsto 2\pi\lambda$ yields both interval
   and whole-line compact-support expansions in the standard exponential normalization, together
   with concrete quadratic-phase and zero-phase sharpness witnesses.

## Main declarations

* `MeasureTheory.integral_exp_I_mul_sq_asymptotic`: explicit $O(\omega^{-1})$ asymptotic for
  $\int_A^B e^{i \omega y^2}\,dy$ when $A < 0 < B$ and $\omega > 0$.
* `MeasureTheory.exists_stationaryPhase1D_asymptotic_pos`: 1D stationary phase asymptotic with
  $O(\lambda^{-1})$ remainder for $\int_a^b e^{i \lambda P(t)} \eta(t)\,dt$ ($\lambda > 0$,
  $P''(0) > 0$).
* `MeasureTheory.exists_stationaryPhase1D_asymptotic_neg`: negative-frequency counterpart for
  $\lambda < 0$ obtained by complex conjugation.
* `MeasureTheory.exists_stationaryPhase1D_stdExp_asymptotic`: unified two-sided asymptotic for
  $\int_a^b e^{2\pi i \lambda P(t)} \eta(t)\,dt$ with real-valued $\eta$ and conjugate leading
  constants $C_{\mathrm{sta}}$ vs $\overline{C_{\mathrm{sta}}}$.
* `MeasureTheory.exists_stationaryPhase1D_stdExp_integral_asymptotic`: whole-line integral version
  when $\mathrm{tsupport}(\eta) \subseteq (a, b)$.
* `MeasureTheory.exists_stationaryPhase1D_quadratic_witness`,
  `MeasureTheory.stationaryPhase1D_zero_phase_const`: non-vacuous quadratic-phase positive witness
  and constant-phase sharpness witness.
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped ContDiff Topology

namespace MeasureTheory

/-! ### 1. Finite-interval quadratic Fresnel asymptotic -/

section FresnelInterval

private lemma norm_exp_I_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_pi_div_four :
    Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

private lemma intervalIntegral_exp_I_sq_eq_fresnel (a b : ℝ) :
    ∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2) =
      ((Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)) -
        ((Real.fresnelCosTail b : ℂ) + Complex.I * (Real.fresnelSinTail b : ℂ)) := by
  have hc : ∫ y in a..b, Real.cos (y ^ 2) = Real.fresnelCosTail a - Real.fresnelCosTail b := by
    rw [Real.intervalIntegral_cos_sq_eq, Real.fresnelCosTail_def, Real.fresnelCosTail_def]
    ring
  have hs : ∫ y in a..b, Real.sin (y ^ 2) = Real.fresnelSinTail a - Real.fresnelSinTail b := by
    rw [Real.intervalIntegral_sin_sq_eq, Real.fresnelSinTail_def, Real.fresnelSinTail_def]
    ring
  have hpt : ∀ y : ℝ, Complex.exp (Complex.I * (y : ℂ) ^ 2) =
      ((Real.cos (y ^ 2) : ℝ) : ℂ) + Complex.I * ((Real.sin (y ^ 2) : ℝ) : ℂ) := fun y ↦ by
    rw [show Complex.I * (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y : ℝ ↦ ((Real.cos (y ^ 2) : ℝ) : ℂ)).intervalIntegrable a b)
      ((by fun_prop : Continuous fun y : ℝ ↦
        Complex.I * ((Real.sin (y ^ 2) : ℝ) : ℂ)).intervalIntegrable a b),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hc, hs]
  push_cast
  ring

private lemma norm_fresnelTail_le_three_div {a : ℝ} (ha : 0 < a) :
    ‖(Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)‖ ≤ 3 / a := by
  by_cases ha1 : 1 ≤ a
  · let z : ℂ := (Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)
    let w : ℂ := -Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ))
    have hsub := Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le ha
    have hw : ‖w‖ = 1 / (2 * a) := by
      dsimp only [w]
      rw [norm_div, norm_neg,
        show Complex.I * (a : ℂ) ^ 2 = Complex.I * ((a ^ 2 : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_ofReal, norm_mul, norm_mul,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
        Complex.norm_I, mul_one, Complex.norm_of_nonneg ha.le]
    have hz : ‖z‖ ≤ 1 / (2 * a) + 1 / (2 * a ^ 3) := by
      calc ‖z‖ = ‖w + (z - w)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
        _ ≤ 1 / (2 * a) + 1 / (2 * a ^ 3) := by rw [hw]; gcongr
    have ha_le : a ≤ a ^ 3 := by nlinarith [sq_nonneg a]
    have h1 : 1 / (2 * a ^ 3) ≤ 1 / (2 * a) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / a ≤ 3 / a := by rw [div_le_div_iff_of_pos_right ha]; norm_num
    exact hz.trans (by linarith [show 1 / (2 * a) + 1 / (2 * a) = 1 / a by ring])
  · push Not at ha1
    have hdiff := intervalIntegral_exp_I_sq_eq_fresnel 0 a
    have heq : (Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ) =
        ((Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ)) -
          ∫ y in (0 : ℝ)..a, Complex.exp (Complex.I * (y : ℂ) ^ 2) := by
      linear_combination hdiff
    have h0 : (Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ) =
        ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
      rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero]
      push_cast; ring
    have hnorm0 : ‖(Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ)‖ ≤
        Real.sqrt (Real.pi / 2) := by
      rw [h0, norm_mul, Complex.norm_of_nonneg (by positivity)]
      have h1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num
      rw [h1I]
      have h2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (Real.pi / 2)]
    have hnorm_int : ‖∫ y in (0 : ℝ)..a, Complex.exp (Complex.I * (y : ℂ) ^ 2)‖ ≤ a := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := (0 : ℝ)) (b := a) (f := fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2))
        fun y _ ↦ by
          rw [show Complex.I * (y : ℂ) ^ 2 = Complex.I * ((y ^ 2 : ℝ) : ℂ) by push_cast; ring,
            norm_exp_I_ofReal]
      simpa [abs_of_pos ha] using hbd
    have hpi : Real.sqrt (Real.pi / 2) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_four]
    have h3 : 3 ≤ 3 / a := by
      rw [le_div_iff₀ ha]; linarith
    calc ‖(Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)‖
        ≤ ‖(Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ)‖ +
            ‖∫ y in (0 : ℝ)..a, Complex.exp (Complex.I * (y : ℂ) ^ 2)‖ := by
          rw [heq]; exact norm_sub_le _ _
      _ ≤ Real.sqrt (Real.pi / 2) + a := add_le_add hnorm0 hnorm_int
      _ ≤ 3 := by linarith
      _ ≤ 3 / a := h3

/-- **Finite-interval quadratic Fresnel asymptotic**: for every $A < 0 < B$ and $\omega > 0$,
$\left\|\int_A^B e^{i \omega y^2}\,dy - e^{i \pi / 4}\sqrt{\pi / \omega}\right\| \le
  \left(\frac{3}{|A|} + \frac{3}{B}\right) / \omega$. -/
theorem integral_exp_I_mul_sq_asymptotic {A B : ℝ} (hA : A < 0) (hB : 0 < B)
    {w : ℝ} (hw : 0 < w) :
    ‖(∫ y in A..B, Complex.exp (Complex.I * ((w * y ^ 2 : ℝ) : ℂ))) -
        Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          ((Real.sqrt (Real.pi / w) : ℝ) : ℂ)‖ ≤
      (3 / |A| + 3 / B) / w := by
  set s : ℝ := Real.sqrt w
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hw
  have hs_sq : s ^ 2 = w := Real.sq_sqrt hw.le
  have hscale : ∫ y in A..B, Complex.exp (Complex.I * ((w * y ^ 2 : ℝ) : ℂ)) =
      ((s⁻¹ : ℝ) : ℂ) * ∫ z in (s * A)..(s * B), Complex.exp (Complex.I * (z : ℂ) ^ 2) := by
    have hsub := intervalIntegral.integral_deriv_smul_comp
      (a := A) (b := B) (f := fun y : ℝ ↦ s * y) (f' := fun _ ↦ s)
      (g := fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) ^ 2))
      (fun x _ ↦ by simpa using (hasDerivAt_id x).const_mul s)
      continuousOn_const
      (by fun_prop)
    have hsmul : ∫ x in A..B, s • Complex.exp (Complex.I * ((s * x : ℝ) : ℂ) ^ 2) =
        (s : ℂ) * ∫ x in A..B, Complex.exp (Complex.I * ((w * x ^ 2 : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [Complex.real_smul]
      congr 2
      have harg : (s * x : ℝ) ^ 2 = w * x ^ 2 := by rw [mul_pow, hs_sq]
      rw [← Complex.ofReal_pow, harg]
    simp only [Function.comp_apply] at hsub
    rw [hsmul] at hsub
    have hsc_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    calc ∫ y in A..B, Complex.exp (Complex.I * ((w * y ^ 2 : ℝ) : ℂ))
        = ((s⁻¹ : ℝ) : ℂ) * ((s : ℂ) *
            ∫ y in A..B, Complex.exp (Complex.I * ((w * y ^ 2 : ℝ) : ℂ))) := by
          rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hsc_ne, one_mul]
      _ = ((s⁻¹ : ℝ) : ℂ) * ∫ z in (s * A)..(s * B), Complex.exp (Complex.I * (z : ℂ) ^ 2) := by
          rw [hsub]
  have hsplit : ∫ z in (s * A)..(s * B), Complex.exp (Complex.I * (z : ℂ) ^ 2) =
      (∫ z in (0 : ℝ)..(s * (-A)), Complex.exp (Complex.I * (z : ℂ) ^ 2)) +
        ∫ z in (0 : ℝ)..(s * B), Complex.exp (Complex.I * (z : ℂ) ^ 2) := by
    have hcont : Continuous fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) ^ 2) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (s * A) 0) (hcont.intervalIntegrable 0 (s * B))]
    congr 1
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s * (-A))
      (fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) ^ 2))
    simp only [Complex.ofReal_neg, neg_sq, neg_zero] at hneg
    rw [show -(s * -A) = s * A by ring] at hneg
    rw [hneg, intervalIntegral.integral_symm]
  have hlead : ((s⁻¹ : ℝ) : ℂ) *
      (2 * ((Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ))) =
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Real.sqrt (Real.pi / w) : ℝ) : ℂ) := by
    rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero, exp_I_pi_div_four]
    have hsq : Real.sqrt (Real.pi / 2) = Real.sqrt 2 / 2 * Real.sqrt Real.pi := by
      have h1 : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
        Real.sqrt_div Real.pi_pos.le 2
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [h1]
      field_simp [h2ne]
      nlinarith [h2]
    have hsqw : Real.sqrt (Real.pi / w) = s⁻¹ * Real.sqrt Real.pi := by
      rw [Real.sqrt_div Real.pi_pos.le w, div_eq_inv_mul]
    rw [hsq, hsqw]
    push_cast
    ring
  have hdiff : (∫ y in A..B, Complex.exp (Complex.I * ((w * y ^ 2 : ℝ) : ℂ))) -
        Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          ((Real.sqrt (Real.pi / w) : ℝ) : ℂ) =
      -((s⁻¹ : ℝ) : ℂ) *
        (((Real.fresnelCosTail (s * (-A)) : ℂ) +
            Complex.I * (Real.fresnelSinTail (s * (-A)) : ℂ)) +
          ((Real.fresnelCosTail (s * B) : ℂ) +
            Complex.I * (Real.fresnelSinTail (s * B) : ℂ))) := by
    rw [hscale, hsplit, intervalIntegral_exp_I_sq_eq_fresnel, intervalIntegral_exp_I_sq_eq_fresnel,
      ← hlead]
    ring
  rw [hdiff, norm_mul, norm_neg, Complex.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
  have hA_pos : 0 < s * (-A) := mul_pos hs_pos (neg_pos.mpr hA)
  have hB_pos : 0 < s * B := mul_pos hs_pos hB
  have hbdA := norm_fresnelTail_le_three_div hA_pos
  have hbdB := norm_fresnelTail_le_three_div hB_pos
  have htri : ‖((Real.fresnelCosTail (s * (-A)) : ℂ) +
          Complex.I * (Real.fresnelSinTail (s * (-A)) : ℂ)) +
        ((Real.fresnelCosTail (s * B) : ℂ) +
          Complex.I * (Real.fresnelSinTail (s * B) : ℂ))‖ ≤
      3 / (s * (-A)) + 3 / (s * B) :=
    (norm_add_le _ _).trans (add_le_add hbdA hbdB)
  calc s⁻¹ * ‖_‖ ≤ s⁻¹ * (3 / (s * (-A)) + 3 / (s * B)) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hs_pos.le)
    _ = (3 / |A| + 3 / B) / w := by
        rw [abs_of_neg hA]
        have hsne : s ≠ 0 := hs_pos.ne'
        have hAne : -A ≠ 0 := (neg_pos.mpr hA).ne'
        have hBne : B ≠ 0 := hB.ne'
        field_simp [hsne, hAne, hBne, hw.ne']
        rw [← hs_sq]
        ring

end FresnelInterval

/-! ### 2. Integration by parts for oscillatory integrals -/

section OscillatoryIBP

private lemma exists_ibp_mul_deriv_bound {α β : ℝ} (hαβ : α ≤ β)
    {P : ℝ → ℝ} {G : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc α β ⊆ U)
    (hP_cd : ContDiffOn ℝ 2 P U) (hG_cd : ContDiffOn ℝ 1 G U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ‖∫ t in α..β,
          Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * (G t * ((deriv P t : ℝ) : ℂ))‖ ≤
        C / lam := by
  have hP'_cont : ContinuousOn (deriv P) (Set.Icc α β) :=
    (hP_cd.continuousOn_deriv_of_isOpen hU (by norm_num)).mono hsub
  have hG'_cont : ContinuousOn (deriv G) (Set.Icc α β) :=
    (hG_cd.continuousOn_deriv_of_isOpen hU le_rfl).mono hsub
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hG'_cont
  let M : ℝ := max M₀ 0
  let C : ℝ := ‖G β‖ + ‖G α‖ + M * (β - α)
  have hC_nn : 0 ≤ C := by
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hba_nn : 0 ≤ β - α := sub_nonneg.mpr hαβ
    positivity
  refine ⟨C, hC_nn, fun lam hlam ↦ ?_⟩
  let v : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) / (Complex.I * (lam : ℂ))
  have hv_deriv : ∀ t ∈ Set.uIcc α β,
      HasDerivAt v (Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * ((deriv P t : ℝ) : ℂ)) t := by
    intro t ht
    rw [Set.uIcc_of_le hαβ] at ht
    have hmem : t ∈ U := hsub ht
    have hP_at : HasDerivAt P (deriv P t) t :=
      (((hP_cd t hmem).contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)).hasDerivAt
    have harg : HasDerivAt (fun x : ℝ ↦ Complex.I * ((lam * P x : ℝ) : ℂ))
        (Complex.I * ((lam * deriv P t : ℝ) : ℂ)) t := by
      simpa [Complex.ofReal_mul, mul_assoc] using
        (hP_at.const_mul lam).ofReal_comp.const_mul Complex.I
    refine (harg.cexp.div_const (Complex.I * (lam : ℂ))).congr_deriv ?_
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    push_cast
    field_simp [Complex.I_ne_zero, hlamC]
  have hG_deriv : ∀ t ∈ Set.uIcc α β, HasDerivAt G (deriv G t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hαβ] at ht
    have hmem : t ∈ U := hsub ht
    exact (((hG_cd t hmem).contDiffAt (hU.mem_nhds hmem)).differentiableAt one_ne_zero).hasDerivAt
  have hv'_cont : ContinuousOn
      (fun t ↦ Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * ((deriv P t : ℝ) : ℂ))
      (Set.uIcc α β) := by
    rw [Set.uIcc_of_le hαβ]
    exact (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (hP_cd.continuousOn.mono hsub))))).mul
      (Complex.continuous_ofReal.comp_continuousOn hP'_cont)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hG_deriv hv_deriv
    (by rw [← Set.uIcc_of_le hαβ] at hG'_cont; exact hG'_cont.intervalIntegrable)
    hv'_cont.intervalIntegrable
  have hcongr : ∫ t in α..β,
      Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * (G t * ((deriv P t : ℝ) : ℂ)) =
      ∫ t in α..β,
        G t * (Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * ((deriv P t : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcongr, hibp]
  have hv_norm : ∀ t : ℝ, ‖v t‖ = 1 / lam := fun t ↦ by
    dsimp only [v]
    rw [norm_div, norm_exp_I_ofReal, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_of_nonneg hlam.le]
  have hint_bd : ‖∫ t in α..β, deriv G t * v t‖ ≤ M * (β - α) / lam := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M / lam)
      (a := α) (b := β) (f := fun t ↦ deriv G t * v t) fun t ht ↦ by
        rw [Set.uIoc_of_le hαβ] at ht
        rw [norm_mul, hv_norm, mul_one_div]
        exact div_le_div_of_nonneg_right
          ((hM₀ t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) hlam.le
    rw [abs_of_nonneg (sub_nonneg.mpr hαβ)] at hbd
    exact hbd.trans_eq (by ring)
  calc ‖G β * v β - G α * v α - ∫ t in α..β, deriv G t * v t‖
      ≤ ‖G β * v β - G α * v α‖ + ‖∫ t in α..β, deriv G t * v t‖ := norm_sub_le _ _
    _ ≤ (‖G β * v β‖ + ‖G α * v α‖) + M * (β - α) / lam := by
        gcongr; exact norm_sub_le _ _
    _ = C / lam := by
        rw [norm_mul, norm_mul, hv_norm, hv_norm]; dsimp only [C]; ring

private lemma exists_nonstationary_ibp_bound {α β : ℝ} (hαβ : α ≤ β)
    {P : ℝ → ℝ} {η : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc α β ⊆ U)
    (hP_cd : ContDiffOn ℝ 2 P U) (hη_cd : ContDiffOn ℝ 1 η U)
    (hP'_ne : ∀ t ∈ Set.Icc α β, deriv P t ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ‖∫ t in α..β, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t‖ ≤ C / lam := by
  let W : Set ℝ := {t ∈ U | deriv P t ≠ 0}
  have hP'_cd : ContDiffOn ℝ 1 (deriv P) U := hP_cd.deriv_of_isOpen hU (by norm_num)
  have hW_open : IsOpen W := hP'_cd.continuousOn.isOpen_inter_preimage hU isOpen_ne
  have hW_sub : W ⊆ U := fun _ ht ↦ ht.1
  have hsubW : Set.Icc α β ⊆ W := fun t ht ↦ ⟨hsub ht, hP'_ne t ht⟩
  let g : ℝ → ℂ := fun t ↦ η t / ((deriv P t : ℝ) : ℂ)
  have hg_cd : ContDiffOn ℝ 1 g W := by
    have hinv : ContDiffOn ℝ 1 (fun t : ℝ ↦ (deriv P t)⁻¹) W :=
      (hP'_cd.mono hW_sub).inv fun _ ht ↦ ht.2
    have hinvC : ContDiffOn ℝ 1 (fun t : ℝ ↦ (((deriv P t)⁻¹ : ℝ) : ℂ)) W :=
      (Complex.ofRealCLM.contDiff (n := (1 : ℕ∞))).comp_contDiffOn
        (f := fun t ↦ (deriv P t)⁻¹) hinv
    exact ((hη_cd.mono hW_sub).mul hinvC).congr fun t _ ↦ by
      simp only [g, Complex.ofReal_inv, div_eq_mul_inv]
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_ibp_mul_deriv_bound hαβ hW_open hsubW (hP_cd.mono hW_sub) hg_cd
  refine ⟨C, hC_nn, fun lam hlam ↦ ?_⟩
  have hcongr : ∫ t in α..β, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t =
      ∫ t in α..β,
        Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * (g t * ((deriv P t : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hαβ] at ht
    have hne : ((deriv P t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hP'_ne t ht)
    dsimp only [g]
    rw [div_mul_cancel₀ _ hne]
  rw [hcongr]
  exact hC lam hlam

end OscillatoryIBP

/-! ### 3. Hadamard quotients and local Morse coordinate -/

section HadamardMorse

private lemma contDiffOn_parametric_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {n : ℕ∞} {w : ℝ → ℝ} (hw : ContDiffOn ℝ n w (Set.Icc 0 1))
    {f : ℝ → E} (hf : ContDiffOn ℝ n f (Set.Ioo (-r) r)) :
    ContDiffOn ℝ n (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, w s • f (s * t)) (Set.Ioo (-r) r) := by
  let F : ℝ → ℝ → E := fun t s ↦ w s • f (s * t)
  have hmem : ∀ p ∈ Set.Ioo (-r) r ×ˢ Set.uIcc (0 : ℝ) 1, p.2 * p.1 ∈ Set.Ioo (-r) r := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [Set.mem_Ioo] at ht ⊢
    constructor <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
  have hF_cd : ContDiffOn ℝ n F.uncurry (Set.Ioo (-r) r ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have hw' : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ w p.2) (Set.Ioo (-r) r ×ˢ Set.uIcc (0 : ℝ) 1) :=
      hw.comp contDiffOn_snd fun p hp ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hp; exact hp.2
    have hmul : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ p.2 * p.1)
        (Set.Ioo (-r) r ×ˢ Set.uIcc (0 : ℝ) 1) := contDiffOn_snd.mul contDiffOn_fst
    exact hw'.smul (hf.comp hmul hmem)
  exact hF_cd.parametric_intervalIntegral isOpen_Ioo

private lemma hadamard_first_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Set.Ioo (-r) r)) (hf0 : f 0 = 0) {t : ℝ} (ht : t ∈ Set.Ioo (-r) r) :
    f t = t • ∫ s in (0 : ℝ)..1, deriv f (s * t) := by
  have hts : ∀ s ∈ Set.Icc (0 : ℝ) 1, s * t ∈ Set.Ioo (-r) r := fun s hs ↦ by
    simp only [Set.mem_Ioo] at ht ⊢
    constructor <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ f (τ * t)) (t • deriv f (s * t)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hmem := hts s hs
    have hf_at : HasDerivAt f (deriv f (s * t)) (s * t) :=
      (((hf (s * t) hmem).contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt
        one_ne_zero).hasDerivAt
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * t) t s := by
      simpa using (hasDerivAt_id s).mul_const t
    exact hf_at.scomp s hlin
  have hd_cont : ContinuousOn (deriv f) (Set.Ioo (-r) r) :=
    hf.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hint : IntervalIntegrable (fun s : ℝ ↦ t • deriv f (s * t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.smul
      (hd_cont.comp (continuous_id.mul continuous_const).continuousOn hts)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_smul] at hftc
  simpa [hf0] using hftc.symm

private lemma hadamard_quad_eq {r : ℝ} {P : ℝ → ℝ}
    (hP : ContDiffOn ℝ 2 P (Set.Ioo (-r) r)) (hP0 : P 0 = 0) (hP'0 : deriv P 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (-r) r) :
    P t = t ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv P) (s * t) := by
  have hts : ∀ s ∈ Set.Icc (0 : ℝ) 1, s * t ∈ Set.Ioo (-r) r := fun s hs ↦ by
    simp only [Set.mem_Ioo] at ht ⊢
    constructor <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
  have hP'_cd : ContDiffOn ℝ 1 (deriv P) (Set.Ioo (-r) r) :=
    hP.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hP''_cont : ContinuousOn (deriv (deriv P)) (Set.Ioo (-r) r) :=
    hP'_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have h1 : P t = t * ∫ s in (0 : ℝ)..1, deriv P (s * t) := by
    simpa [smul_eq_mul] using hadamard_first_eq (hP.of_le (by norm_num)) hP0 ht
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ (τ - 1) * deriv P (τ * t))
        (deriv P (s * t) + (s - 1) * (t * deriv (deriv P) (s * t))) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hmem := hts s hs
    have hlin1 : HasDerivAt (fun τ : ℝ ↦ τ - 1) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (1 : ℝ)
    have hP'_at : HasDerivAt (deriv P) (deriv (deriv P) (s * t)) (s * t) :=
      (((hP'_cd (s * t) hmem).contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt
        one_ne_zero).hasDerivAt
    have hlin2 : HasDerivAt (fun τ : ℝ ↦ τ * t) t s := by
      simpa using (hasDerivAt_id s).mul_const t
    have hcomp : HasDerivAt (fun τ : ℝ ↦ deriv P (τ * t)) (t * deriv (deriv P) (s * t)) s := by
      have h' : HasDerivAt (deriv P ∘ fun τ : ℝ ↦ τ * t) (deriv (deriv P) (s * t) * t) s :=
        hP'_at.comp s hlin2
      exact h'.congr_deriv (mul_comm _ _)
    exact (hlin1.fun_mul hcomp).congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ deriv P (s * t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
    exact hP'_cd.continuousOn.comp (continuous_id.mul continuous_const).continuousOn hts
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ (s - 1) * (t * deriv (deriv P) (s * t))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le zero_le_one]
    exact (continuous_id.sub continuous_const).continuousOn.mul
      (continuousOn_const.mul
        (hP''_cont.comp (continuous_id.mul continuous_const).continuousOn hts))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hneg : ∫ s in (0 : ℝ)..1, (s - 1) * (t * deriv (deriv P) (s * t)) =
      -(t * ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv P) (s * t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  simp only [sub_self, zero_mul, zero_sub, neg_mul, one_mul, hP'0, neg_zero] at hftc
  have hint_eq : ∫ s in (0 : ℝ)..1, deriv P (s * t) =
      t * ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv P) (s * t) := by
    linarith [hftc, hneg]
  rw [h1, hint_eq]
  ring

private lemma integral_one_sub_zero_one : ∫ s in (0 : ℝ)..1, (1 - s) = (1 / 2 : ℝ) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ s - s ^ 2 / 2) (f' := fun s : ℝ ↦ 1 - s) (a := 0) (b := 1)
    (fun s _ ↦ (hasDerivAt_id s).sub (by simpa [mul_comm] using (hasDerivAt_pow 2 s).div_const 2))
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
  norm_num at h
  exact h

private lemma exists_local_morse_coord {r₀ : ℝ} (hr₀ : 0 < r₀) {P : ℝ → ℝ}
    (hP : ContDiffOn ℝ 5 P (Set.Ioo (-r₀) r₀))
    (hP0 : P 0 = 0) (hP'0 : deriv P 0 = 0) (hP''0 : 0 < deriv (deriv P) 0) :
    ∃ (r : ℝ) (σ u : ℝ → ℝ),
      0 < r ∧ r ≤ r₀ ∧
      ContDiffOn ℝ 3 σ (Set.Ioo (-r) r) ∧
      ContDiffOn ℝ 3 u (Set.Ioo (-r) r) ∧
      (∀ t ∈ Set.Ioo (-r) r, 0 < σ t) ∧
      (∀ t ∈ Set.Ioo (-r) r, u t = t * σ t) ∧
      deriv u 0 = 1 ∧
      (∀ t ∈ Set.Ioo (-r) r, 0 < deriv u t) ∧
      (∀ t ∈ Set.Ioo (-r) r, P t = (deriv (deriv P) 0 / 2) * u t ^ 2) ∧
      (∀ t ∈ Set.Ioo (-r) r, deriv P t = deriv (deriv P) 0 * u t * deriv u t) := by
  set c : ℝ := deriv (deriv P) 0
  have hP'_Ioo : ContDiffOn ℝ 4 (deriv P) (Set.Ioo (-r₀) r₀) :=
    hP.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hP''_cd : ContDiffOn ℝ 3 (deriv (deriv P)) (Set.Ioo (-r₀) r₀) :=
    hP'_Ioo.deriv_of_isOpen isOpen_Ioo (by norm_num)
  let q : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv P) (s * t)
  have hq_cd : ContDiffOn ℝ 3 q (Set.Ioo (-r₀) r₀) := by
    have hw : ContDiffOn ℝ (3 : ℕ∞) (fun s : ℝ ↦ (1 : ℝ) - s) (Set.Icc 0 1) :=
      contDiffOn_const.sub contDiffOn_id
    have hP''_cd' : ContDiffOn ℝ ((3 : ℕ∞) : WithTop ℕ∞) (deriv (deriv P)) (Set.Ioo (-r₀) r₀) :=
      hP''_cd
    exact (contDiffOn_parametric_scale (n := (3 : ℕ∞)) hw hP''_cd').congr
      fun t _ ↦ by simp only [q, smul_eq_mul]
  have hq0 : q 0 = c / 2 := by
    dsimp only [q]
    simp only [mul_zero, intervalIntegral.integral_mul_const, integral_one_sub_zero_one]
    ring
  have hq_cont0 : ContinuousAt q 0 :=
    (hq_cd 0 ⟨neg_lt_zero.mpr hr₀, hr₀⟩).continuousWithinAt.continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₀, hr₀⟩)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.eventually_nhds_iff.mp (hq_cont0.eventually (Ioi_mem_nhds (by rw [hq0]; positivity)))
  set r₂ : ℝ := min r₀ r₁
  have hr₂_pos : 0 < r₂ := lt_min hr₀ hr₁_pos
  have hr₂_sub : Set.Ioo (-r₂) r₂ ⊆ Set.Ioo (-r₀) r₀ := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left r₀ r₁], by linarith [ht.2, min_le_left r₀ r₁]⟩
  have hq_pos : ∀ t ∈ Set.Ioo (-r₂) r₂, 0 < q t := fun t ht ↦ by
    apply hr₁
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right r₀ r₁], by linarith [ht.2, min_le_right r₀ r₁]⟩
  let σ : ℝ → ℝ := fun t ↦ Real.sqrt (2 * q t / c)
  have hσ_cd : ContDiffOn ℝ 3 σ (Set.Ioo (-r₂) r₂) := by
    refine ((contDiffOn_const.mul (hq_cd.mono hr₂_sub)).div_const c).sqrt ?_
    intro t ht
    exact (div_pos (mul_pos two_pos (hq_pos t ht)) hP''0).ne'
  have hσ_pos : ∀ t ∈ Set.Ioo (-r₂) r₂, 0 < σ t := fun t ht ↦
    Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (hq_pos t ht)) hP''0)
  have hσ0 : σ 0 = 1 := by
    dsimp only [σ]
    rw [hq0, show 2 * (c / 2) / c = 1 by field_simp [hP''0.ne'], Real.sqrt_one]
  let u : ℝ → ℝ := fun t ↦ t * σ t
  have hu_cd : ContDiffOn ℝ 3 u (Set.Ioo (-r₂) r₂) := contDiffOn_id.mul hσ_cd
  have hu'_cd : ContDiffOn ℝ 2 (deriv u) (Set.Ioo (-r₂) r₂) :=
    hu_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hu'0 : deriv u 0 = 1 := by
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-r₂) r₂ := ⟨neg_lt_zero.mpr hr₂_pos, hr₂_pos⟩
    have hσ_at : HasDerivAt σ (deriv σ 0) 0 :=
      (((hσ_cd 0 h0mem).contDiffAt (isOpen_Ioo.mem_nhds h0mem)).differentiableAt
        (by norm_num)).hasDerivAt
    have hu_at : HasDerivAt u (1 * σ 0 + 0 * deriv σ 0) 0 := (hasDerivAt_id 0).fun_mul hσ_at
    rw [hu_at.deriv, hσ0]; ring
  have hu'_cont0 : ContinuousAt (deriv u) 0 :=
    (hu'_cd 0 ⟨neg_lt_zero.mpr hr₂_pos, hr₂_pos⟩).continuousWithinAt.continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₂_pos, hr₂_pos⟩)
  have hu'_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv u t :=
    hu'_cont0.eventually (Ioi_mem_nhds (by rw [hu'0]; norm_num))
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.eventually_nhds_iff.mp hu'_pos_ev
  set r : ℝ := min r₂ r₃
  have hr_pos : 0 < r := lt_min hr₂_pos hr₃_pos
  have hr_le : r ≤ r₀ := (min_le_left r₂ r₃).trans (min_le_left r₀ r₁)
  have hr_sub_r₂ : Set.Ioo (-r) r ⊆ Set.Ioo (-r₂) r₂ := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left r₂ r₃], by linarith [ht.2, min_le_left r₂ r₃]⟩
  have hr_sub_r₀ : Set.Ioo (-r) r ⊆ Set.Ioo (-r₀) r₀ := hr_sub_r₂.trans hr₂_sub
  have hu'_pos : ∀ t ∈ Set.Ioo (-r) r, 0 < deriv u t := fun t ht ↦ by
    apply hr₃
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right r₂ r₃], by linarith [ht.2, min_le_right r₂ r₃]⟩
  have hP_eq_u : ∀ t ∈ Set.Ioo (-r) r, P t = (c / 2) * u t ^ 2 := fun t ht ↦ by
    have hquad := hadamard_quad_eq (hP.of_le (by norm_num)) hP0 hP'0 (hr_sub_r₀ ht)
    have hq_nn : 0 ≤ 2 * q t / c := (div_pos (mul_pos two_pos (hq_pos t (hr_sub_r₂ ht))) hP''0).le
    rw [hquad]
    dsimp only [u, σ]
    rw [mul_pow, Real.sq_sqrt hq_nn]
    change t ^ 2 * q t = c / 2 * (t ^ 2 * (2 * q t / c))
    field_simp [hP''0.ne']
  have hP'_eq_u : ∀ t ∈ Set.Ioo (-r) r, deriv P t = c * u t * deriv u t := fun t ht ↦ by
    have hcongr : P =ᶠ[𝓝 t] fun x ↦ (c / 2) * u x ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hP_eq_u
    have hu_at : HasDerivAt u (deriv u t) t :=
      (((hu_cd t (hr_sub_r₂ ht)).contDiffAt (isOpen_Ioo.mem_nhds (hr_sub_r₂ ht))).differentiableAt
        (by norm_num)).hasDerivAt
    have hder : HasDerivAt (fun x ↦ (c / 2) * u x ^ 2) (c * u t * deriv u t) t := by
      refine ((hu_at.pow 2).const_mul (c / 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    rw [hcongr.deriv_eq, hder.deriv]
  exact ⟨r, σ, u, hr_pos, hr_le, hσ_cd.mono hr_sub_r₂, hu_cd.mono hr_sub_r₂,
    fun t ht ↦ hσ_pos t (hr_sub_r₂ ht), fun _ _ ↦ rfl, hu'0, hu'_pos, hP_eq_u, hP'_eq_u⟩

end HadamardMorse

/-! ### 4. One-dimensional stationary phase theorems -/

section StationaryPhaseMain

/-- **One-dimensional stationary phase asymptotic ($\lambda > 0$)**: let $a < 0 < b$ and let
$U \supseteq [a, b]$ be an open set on which the real phase $P$ is $C^5$ and the complex amplitude
$\eta$ is $C^2$. Assume that $P(0) = 0$, $P'(0) = 0$, $P''(0) > 0$, and $P'(t) \neq 0$ for every
$t \in [a, b] \setminus \{0\}$. Then there exists $C \ge 0$ such that for every $\lambda > 0$,
$$\left\|\int_a^b e^{i \lambda P(t)} \eta(t)\,dt -
  \eta(0) e^{i\pi/4} \sqrt{\frac{2\pi}{\lambda P''(0)}}\right\| \le \frac{C}{\lambda}.$$ -/
theorem exists_stationaryPhase1D_asymptotic_pos
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {U : Set ℝ} (hU : IsOpen U) (habU : Set.Icc a b ⊆ U)
    {P : ℝ → ℝ} {η : ℝ → ℂ}
    (hP_cd : ContDiffOn ℝ 5 P U) (hη_cd : ContDiffOn ℝ 2 η U)
    (hP0 : P 0 = 0) (hP'0 : deriv P 0 = 0) (hP''0 : 0 < deriv (deriv P) 0)
    (hP'_ne : ∀ t ∈ Set.Icc a b, t ≠ 0 → deriv P t ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ‖(∫ t in a..b, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t) -
          η 0 * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            ((Real.sqrt (2 * Real.pi / (lam * deriv (deriv P) 0)) : ℝ) : ℂ)‖ ≤
        C / lam := by
  set c : ℝ := deriv (deriv P) 0
  set r₀ : ℝ := min (-a) b
  have hr₀_pos : 0 < r₀ := lt_min (neg_pos.mpr ha) hb
  have hIoo_sub_Icc : Set.Ioo (-r₀) r₀ ⊆ Set.Icc a b := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (-a) b], by linarith [ht.2, min_le_right (-a) b]⟩
  obtain ⟨r, σ, u, hr_pos, hr_le, hσ_cd, hu_cd, hσ_pos, hu_eq, hu'0, hu'_pos, hP_eq_u, hP'_eq_u⟩ :=
    exists_local_morse_coord hr₀_pos (hP_cd.mono (hIoo_sub_Icc.trans habU)) hP0 hP'0 hP''0
  have hr_sub_U : Set.Ioo (-r) r ⊆ U :=
    ((Set.Ioo_subset_Ioo (neg_le_neg hr_le) hr_le).trans hIoo_sub_Icc).trans habU
  have hu'_cd : ContDiffOn ℝ 2 (deriv u) (Set.Ioo (-r) r) :=
    hu_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)
  set ρ : ℝ := r / 2 with hρ_def
  have hρ_pos : 0 < ρ := half_pos hr_pos
  have hρ_lt_r : ρ < r := by rw [hρ_def]; linarith
  have hle_ρ : -ρ ≤ ρ := by linarith
  have hIccρ_sub_r : Set.Icc (-ρ) ρ ⊆ Set.Ioo (-r) r := fun t ht ↦
    ⟨by linarith [ht.1, hρ_lt_r], by linarith [ht.2, hρ_lt_r]⟩
  have ha_lt_negρ : a < -ρ := by linarith [hρ_lt_r, hr_le, min_le_left (-a) b]
  have hρ_lt_b : ρ < b := by linarith [hρ_lt_r, hr_le, min_le_right (-a) b]
  -- Split `η = η 0 * u' + H` on `(-r, r)` and represent `H = G * P'` with `G ∈ C^1((-r, r))`
  let H : ℝ → ℂ := fun t ↦ η t - η 0 * ((deriv u t : ℝ) : ℂ)
  have hH_cd : ContDiffOn ℝ 2 H (Set.Ioo (-r) r) := by
    have hu'_C : ContDiffOn ℝ 2 (fun t ↦ ((deriv u t : ℝ) : ℂ)) (Set.Ioo (-r) r) :=
      (Complex.ofRealCLM.contDiff (n := (2 : ℕ∞))).comp_contDiffOn (f := deriv u) hu'_cd
    exact (hη_cd.mono hr_sub_U).sub (contDiffOn_const.mul hu'_C)
  have hH0 : H 0 = 0 := by simp [H, hu'0]
  let Htilde : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..1, deriv H (s * t)
  have hHtilde_cd : ContDiffOn ℝ 1 Htilde (Set.Ioo (-r) r) := by
    have hH'_cd : ContDiffOn ℝ 1 (deriv H) (Set.Ioo (-r) r) :=
      hH_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact (contDiffOn_parametric_scale (n := (1 : ℕ∞))
      (contDiffOn_const (c := (1 : ℝ))) hH'_cd).congr fun t _ ↦ by simp only [Htilde, one_smul]
  let Ptilde : ℝ → ℝ := fun t ↦ c * σ t * deriv u t
  have hPtilde_cd : ContDiffOn ℝ 1 Ptilde (Set.Ioo (-r) r) :=
    (contDiffOn_const.mul (hσ_cd.of_le (by norm_num))).mul (hu'_cd.of_le (by norm_num))
  have hPtilde_pos : ∀ t ∈ Set.Ioo (-r) r, 0 < Ptilde t := fun t ht ↦
    mul_pos (mul_pos hP''0 (hσ_pos t ht)) (hu'_pos t ht)
  let G : ℝ → ℂ := fun t ↦ Htilde t / ((Ptilde t : ℝ) : ℂ)
  have hG_cd : ContDiffOn ℝ 1 G (Set.Ioo (-r) r) := by
    have hinv : ContDiffOn ℝ 1 (fun t : ℝ ↦ (Ptilde t)⁻¹) (Set.Ioo (-r) r) :=
      hPtilde_cd.inv fun t ht ↦ (hPtilde_pos t ht).ne'
    have hinvC : ContDiffOn ℝ 1 (fun t : ℝ ↦ (((Ptilde t)⁻¹ : ℝ) : ℂ)) (Set.Ioo (-r) r) :=
      (Complex.ofRealCLM.contDiff (n := (1 : ℕ∞))).comp_contDiffOn
        (f := fun t ↦ (Ptilde t)⁻¹) hinv
    exact (hHtilde_cd.mul hinvC).congr fun t _ ↦ by
      simp only [G, Complex.ofReal_inv, div_eq_mul_inv]
  have hH_eq_GP' : ∀ t ∈ Set.Ioo (-r) r, H t = G t * ((deriv P t : ℝ) : ℂ) := fun t ht ↦ by
    have hH1 : H t = (t : ℂ) * Htilde t := by
      have h0 := hadamard_first_eq (hH_cd.of_le (by norm_num)) hH0 ht
      rwa [Complex.real_smul] at h0
    have hP1 : deriv P t = t * Ptilde t := by
      rw [hP'_eq_u t ht, hu_eq t ht]; dsimp only [Ptilde]; ring
    have hne : ((Ptilde t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hPtilde_pos t ht).ne'
    rw [hH1, hP1]; dsimp only [G]; push_cast; field_simp [hne]
  -- Bound the inner remainder on `[-ρ, ρ]` via `exists_ibp_mul_deriv_bound`
  obtain ⟨C_rem, hC_rem_nn, hrem_raw⟩ := exists_ibp_mul_deriv_bound hle_ρ isOpen_Ioo
    hIccρ_sub_r ((hP_cd.mono hr_sub_U).of_le (by norm_num)) hG_cd
  have hrem_bd : ∀ lam : ℝ, 0 < lam →
      ‖∫ t in (-ρ)..ρ, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * H t‖ ≤ C_rem / lam := by
    intro lam hlam
    have hcongr : ∫ t in (-ρ)..ρ, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * H t =
        ∫ t in (-ρ)..ρ,
          Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * (G t * ((deriv P t : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hle_ρ] at ht; rw [hH_eq_GP' t (hIccρ_sub_r ht)]
    rw [hcongr]
    exact hrem_raw lam hlam
  -- Main term on `[-ρ, ρ]` via change of variables `y = u(t)` and Fresnel asymptotic
  have hu_negρ : u (-ρ) < 0 := by
    rw [hu_eq (-ρ) (hIccρ_sub_r ⟨le_rfl, hle_ρ⟩)]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hρ_pos)
      (hσ_pos (-ρ) (hIccρ_sub_r ⟨le_rfl, hle_ρ⟩))
  have hu_ρ : 0 < u ρ := by
    rw [hu_eq ρ (hIccρ_sub_r ⟨hle_ρ, le_rfl⟩)]
    exact mul_pos hρ_pos (hσ_pos ρ (hIccρ_sub_r ⟨hle_ρ, le_rfl⟩))
  let C_main : ℝ := ‖η 0‖ * ((3 / |u (-ρ)| + 3 / u ρ) / (c / 2))
  have hC_main_nn : 0 ≤ C_main := by
    have : 0 < |u (-ρ)| := abs_pos.mpr hu_negρ.ne
    positivity
  have hmain_bd : ∀ lam : ℝ, 0 < lam →
      ‖(∫ t in (-ρ)..ρ, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) *
          (η 0 * ((deriv u t : ℝ) : ℂ))) -
          η 0 * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            ((Real.sqrt (2 * Real.pi / (lam * c)) : ℝ) : ℂ)‖ ≤ C_main / lam := by
    intro lam hlam
    have hcov : ∫ t in (-ρ)..ρ, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) *
        (η 0 * ((deriv u t : ℝ) : ℂ)) =
        η 0 * ∫ y in (u (-ρ))..(u ρ),
          Complex.exp (Complex.I * (((lam * c / 2) * y ^ 2 : ℝ) : ℂ)) := by
      have hpull : ∫ t in (-ρ)..ρ, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) *
          (η 0 * ((deriv u t : ℝ) : ℂ)) =
          η 0 * ∫ t in (-ρ)..ρ,
            deriv u t • Complex.exp (Complex.I * (((lam * c / 2) * u t ^ 2 : ℝ) : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hle_ρ] at ht
        rw [hP_eq_u t (hIccρ_sub_r ht), Complex.real_smul,
          show lam * (c / 2 * u t ^ 2) = lam * c / 2 * u t ^ 2 by ring]
        ring
      rw [hpull]
      congr 1
      exact intervalIntegral.integral_deriv_smul_comp (a := -ρ) (b := ρ) (f := u) (f' := deriv u)
        (g := fun y : ℝ ↦ Complex.exp (Complex.I * (((lam * c / 2) * y ^ 2 : ℝ) : ℂ)))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hle_ρ] at ht
          have hmem := hIccρ_sub_r ht
          exact (((hu_cd t hmem).contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt
            (by norm_num)).hasDerivAt)
        (by rw [Set.uIcc_of_le hle_ρ]; exact hu'_cd.continuousOn.mono hIccρ_sub_r)
        (by fun_prop)
    have harg_eq : Real.pi / (lam * c / 2) = 2 * Real.pi / (lam * c) := by
      field_simp [hlam.ne', hP''0.ne']
    rw [hcov, show η 0 * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          ((Real.sqrt (2 * Real.pi / (lam * c)) : ℝ) : ℂ) =
        η 0 * (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          ((Real.sqrt (Real.pi / (lam * c / 2)) : ℝ) : ℂ)) by rw [harg_eq]; ring,
      ← mul_sub, norm_mul]
    have hfr := integral_exp_I_mul_sq_asymptotic hu_negρ hu_ρ (w := lam * c / 2) (by positivity)
    calc ‖η 0‖ * ‖_‖
        ≤ ‖η 0‖ * ((3 / |u (-ρ)| + 3 / u ρ) / (lam * c / 2)) :=
          mul_le_mul_of_nonneg_left hfr (norm_nonneg _)
      _ = C_main / lam := by dsimp only [C_main]; field_simp [hlam.ne', hP''0.ne']
  -- Outer non-stationary intervals `[a, -ρ]` and `[ρ, b]`
  obtain ⟨C_left, hC_left_nn, hleft_bd⟩ := exists_nonstationary_ibp_bound ha_lt_negρ.le hU
    ((Set.Icc_subset_Icc_right (by linarith)).trans habU) (hP_cd.of_le (by norm_num))
    (hη_cd.of_le (by norm_num))
    (fun t ht ↦ hP'_ne t ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2]))
  obtain ⟨C_right, hC_right_nn, hright_bd⟩ := exists_nonstationary_ibp_bound hρ_lt_b.le hU
    ((Set.Icc_subset_Icc_left (by linarith)).trans habU) (hP_cd.of_le (by norm_num))
    (hη_cd.of_le (by norm_num))
    (fun t ht ↦ hP'_ne t ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1]))
  refine ⟨C_left + C_main + C_rem + C_right, by positivity, fun lam hlam ↦ ?_⟩
  have hcont_exp : ContinuousOn
      (fun t ↦ Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ))) (Set.Icc a b) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (hP_cd.continuousOn.mono habU))))
  have hint_sub : ∀ α β, a ≤ α → α ≤ β → β ≤ b →
      IntervalIntegrable (fun t ↦ Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t)
        volume α β := fun α β h1 h2 h3 ↦
    ((hcont_exp.mul (hη_cd.continuousOn.mono habU)).mono
      (Set.Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc h2
  have hsplit_ab : ∫ t in a..b, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t =
      (∫ t in a..(-ρ), Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t) +
      (∫ t in (-ρ)..ρ, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t) +
      (∫ t in ρ..b, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hint_sub a (-ρ) le_rfl ha_lt_negρ.le (by linarith))
        (hint_sub (-ρ) ρ ha_lt_negρ.le hle_ρ hρ_lt_b.le),
      intervalIntegral.integral_add_adjacent_intervals
        (hint_sub a ρ le_rfl (by linarith) hρ_lt_b.le)
        (hint_sub ρ b (by linarith) hρ_lt_b.le le_rfl)]
  have hsplit_mid : ∫ t in (-ρ)..ρ, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t =
      (∫ t in (-ρ)..ρ, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) *
        (η 0 * ((deriv u t : ℝ) : ℂ))) +
      (∫ t in (-ρ)..ρ, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * H t) := by
    have hIccρ_ab : Set.Icc (-ρ) ρ ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc ha_lt_negρ.le hρ_lt_b.le
    have hcont_m : ContinuousOn
        (fun t ↦ Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * (η 0 * ((deriv u t : ℝ) : ℂ)))
        (Set.Icc (-ρ) ρ) :=
      (hcont_exp.mono hIccρ_ab).mul (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (hu'_cd.continuousOn.mono hIccρ_sub_r)))
    have hcont_H : ContinuousOn
        (fun t ↦ Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * H t) (Set.Icc (-ρ) ρ) :=
      (hcont_exp.mono hIccρ_ab).mul (hH_cd.continuousOn.mono hIccρ_sub_r)
    rw [← intervalIntegral.integral_add (hcont_m.intervalIntegrable_of_Icc hle_ρ)
      (hcont_H.intervalIntegrable_of_Icc hle_ρ)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [H]; ring
  set L : ℂ := η 0 * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
    ((Real.sqrt (2 * Real.pi / (lam * c)) : ℝ) : ℂ)
  set I₁ : ℂ := ∫ t in a..(-ρ), Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t
  set I₂ : ℂ := ∫ t in (-ρ)..ρ,
    Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * (η 0 * ((deriv u t : ℝ) : ℂ))
  set I₃ : ℂ := ∫ t in (-ρ)..ρ, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * H t
  set I₄ : ℂ := ∫ t in ρ..b, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t
  rw [hsplit_ab, hsplit_mid, show I₁ + (I₂ + I₃) + I₄ - L = I₁ + (I₂ - L) + I₃ + I₄ by ring]
  calc ‖I₁ + (I₂ - L) + I₃ + I₄‖
      ≤ ‖I₁ + (I₂ - L) + I₃‖ + ‖I₄‖ := norm_add_le _ _
    _ ≤ ‖I₁ + (I₂ - L)‖ + ‖I₃‖ + ‖I₄‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖I₁‖ + ‖I₂ - L‖ + ‖I₃‖ + ‖I₄‖ := by gcongr; exact norm_add_le _ _
    _ ≤ C_left / lam + C_main / lam + C_rem / lam + C_right / lam := by
        gcongr
        · exact hleft_bd lam hlam
        · exact hmain_bd lam hlam
        · exact hrem_bd lam hlam
        · exact hright_bd lam hlam
    _ = (C_left + C_main + C_rem + C_right) / lam := by ring

/-- **One-dimensional stationary phase asymptotic ($\lambda < 0$)**: under the same hypotheses as
`exists_stationaryPhase1D_asymptotic_pos`, there exists $C \ge 0$ such that for every
$\lambda < 0$,
$$\left\|\int_a^b e^{i \lambda P(t)} \eta(t)\,dt -
  \eta(0) e^{-i\pi/4} \sqrt{\frac{2\pi}{(-\lambda) P''(0)}}\right\| \le \frac{C}{-\lambda}.$$ -/
theorem exists_stationaryPhase1D_asymptotic_neg
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {U : Set ℝ} (hU : IsOpen U) (habU : Set.Icc a b ⊆ U)
    {P : ℝ → ℝ} {η : ℝ → ℂ}
    (hP_cd : ContDiffOn ℝ 5 P U) (hη_cd : ContDiffOn ℝ 2 η U)
    (hP0 : P 0 = 0) (hP'0 : deriv P 0 = 0) (hP''0 : 0 < deriv (deriv P) 0)
    (hP'_ne : ∀ t ∈ Set.Icc a b, t ≠ 0 → deriv P t ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, lam < 0 →
      ‖(∫ t in a..b, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t) -
          η 0 * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            ((Real.sqrt (2 * Real.pi / ((-lam) * deriv (deriv P) 0)) : ℝ) : ℂ)‖ ≤
        C / (-lam) := by
  have hconj_cd : ContDiffOn ℝ 2 (fun t ↦ starRingEnd ℂ (η t)) U :=
    Complex.conjCLE.contDiff.comp_contDiffOn hη_cd
  obtain ⟨C, hC_nn, hC⟩ := exists_stationaryPhase1D_asymptotic_pos ha hb hU habU hP_cd hconj_cd
    hP0 hP'0 hP''0 hP'_ne
  refine ⟨C, hC_nn, fun lam hlam ↦ ?_⟩
  have hneg_pos : 0 < -lam := neg_pos.mpr hlam
  have hhab : a ≤ b := by linarith
  have hconj_int : starRingEnd ℂ
      (∫ t in a..b, Complex.exp (Complex.I * (((-lam) * P t : ℝ) : ℂ)) * starRingEnd ℂ (η t)) =
      ∫ t in a..b, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t := by
    rw [intervalIntegral.integral_of_le hhab, intervalIntegral.integral_of_le hhab,
      ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_conj]
    push_cast
    ring_nf
  have hconj_lead : starRingEnd ℂ
      (starRingEnd ℂ (η 0) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Real.sqrt (2 * Real.pi / ((-lam) * deriv (deriv P) 0)) : ℝ) : ℂ)) =
      η 0 * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Real.sqrt (2 * Real.pi / ((-lam) * deriv (deriv P) 0)) : ℝ) : ℂ) := by
    rw [map_mul, map_mul, Complex.conj_conj, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal]
  have hnorm_eq :
      ‖(∫ t in a..b, Complex.exp (Complex.I * ((lam * P t : ℝ) : ℂ)) * η t) -
          η 0 * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            ((Real.sqrt (2 * Real.pi / ((-lam) * deriv (deriv P) 0)) : ℝ) : ℂ)‖ =
      ‖(∫ t in a..b, Complex.exp (Complex.I * (((-lam) * P t : ℝ) : ℂ)) * starRingEnd ℂ (η t)) -
          starRingEnd ℂ (η 0) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            ((Real.sqrt (2 * Real.pi / ((-lam) * deriv (deriv P) 0)) : ℝ) : ℂ)‖ := by
    rw [← hconj_int, ← hconj_lead, ← map_sub, Complex.norm_conj]
  rw [hnorm_eq]
  exact hC (-lam) hneg_pos

/-- **Two-sided 1D stationary phase asymptotic in the standard exponential normalization**
$e(\alpha) = e^{2\pi i \alpha}$: for real-valued $\eta \in C^2(U)$ and $P \in C^5(U)$ with
$P(0) = P'(0) = 0$, $P''(0) > 0$, and $P' \neq 0$ on $[a, b] \setminus \{0\}$, setting
$C_{\mathrm{sta}} = \eta(0) e^{i\pi/4} / \sqrt{P''(0)}$, there exists $C \ge 0$ such that:
- for all $\lambda > 0$,
  $\left\|\int_a^b e^{2\pi i \lambda P(t)} \eta(t)\,dt - C_{\mathrm{sta}} / \sqrt{\lambda}\right\|
    \le C / \lambda$,
- for all $\lambda < 0$,
  $\left\|\int_a^b e^{2\pi i \lambda P(t)} \eta(t)\,dt -
    \overline{C_{\mathrm{sta}}} / \sqrt{-\lambda}\right\| \le C / (-\lambda)$. -/
theorem exists_stationaryPhase1D_stdExp_asymptotic
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {U : Set ℝ} (hU : IsOpen U) (habU : Set.Icc a b ⊆ U)
    {P η : ℝ → ℝ}
    (hP_cd : ContDiffOn ℝ 5 P U) (hη_cd : ContDiffOn ℝ 2 η U)
    (hP0 : P 0 = 0) (hP'0 : deriv P 0 = 0) (hP''0 : 0 < deriv (deriv P) 0)
    (hP'_ne : ∀ t ∈ Set.Icc a b, t ≠ 0 → deriv P t ≠ 0) :
    let C_sta : ℂ :=
      (η 0 : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
        ((Real.sqrt (deriv (deriv P) 0) : ℝ) : ℂ)
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ lam : ℝ, 0 < lam →
        ‖(∫ t in a..b, Complex.exp (2 * Real.pi * Complex.I * ((lam * P t : ℝ) : ℂ)) * (η t : ℂ)) -
            C_sta / ((Real.sqrt lam : ℝ) : ℂ)‖ ≤ C / lam) ∧
      (∀ lam : ℝ, lam < 0 →
        ‖(∫ t in a..b, Complex.exp (2 * Real.pi * Complex.I * ((lam * P t : ℝ) : ℂ)) * (η t : ℂ)) -
            star C_sta / ((Real.sqrt (-lam) : ℝ) : ℂ)‖ ≤ C / (-lam)) := by
  intro C_sta
  have hηC_cd : ContDiffOn ℝ 2 (fun t ↦ (η t : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hη_cd
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_stationaryPhase1D_asymptotic_pos ha hb hU habU hP_cd hηC_cd
    hP0 hP'0 hP''0 hP'_ne
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_stationaryPhase1D_asymptotic_neg ha hb hU habU hP_cd hηC_cd
    hP0 hP'0 hP''0 hP'_ne
  refine ⟨max C₁ C₂ / (2 * Real.pi), by positivity, ?_, ?_⟩
  · intro lam hlam
    have h2pi_pos : 0 < 2 * Real.pi * lam := by positivity
    have harg : ∀ t : ℝ, 2 * Real.pi * Complex.I * ((lam * P t : ℝ) : ℂ) =
        Complex.I * (((2 * Real.pi * lam) * P t : ℝ) : ℂ) := fun t ↦ by push_cast; ring
    have hsqrt : Real.sqrt (2 * Real.pi / ((2 * Real.pi * lam) * deriv (deriv P) 0)) =
        (Real.sqrt (deriv (deriv P) 0))⁻¹ * (Real.sqrt lam)⁻¹ := by
      rw [show 2 * Real.pi / ((2 * Real.pi * lam) * deriv (deriv P) 0) =
          (deriv (deriv P) 0)⁻¹ * lam⁻¹ by field_simp [Real.pi_ne_zero, hlam.ne', hP''0.ne'],
        Real.sqrt_mul (inv_nonneg.mpr hP''0.le), Real.sqrt_inv, Real.sqrt_inv]
    have hlead : (η 0 : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Real.sqrt (2 * Real.pi / ((2 * Real.pi * lam) * deriv (deriv P) 0)) : ℝ) : ℂ) =
        C_sta / ((Real.sqrt lam : ℝ) : ℂ) := by
      rw [hsqrt]
      dsimp only [C_sta]
      push_cast
      ring
    simp_rw [harg]
    rw [← hlead]
    refine (hC₁ (2 * Real.pi * lam) h2pi_pos).trans ?_
    rw [div_div, mul_comm (2 * Real.pi) lam]
    exact div_le_div_of_nonneg_right (le_max_left C₁ C₂) (by positivity)
  · intro lam hlam
    have hneg_pos : 0 < -lam := neg_pos.mpr hlam
    have h2pi_neg : 2 * Real.pi * lam < 0 := mul_neg_of_pos_of_neg (by positivity) hlam
    have harg : ∀ t : ℝ, 2 * Real.pi * Complex.I * ((lam * P t : ℝ) : ℂ) =
        Complex.I * (((2 * Real.pi * lam) * P t : ℝ) : ℂ) := fun t ↦ by push_cast; ring
    have hsqrt : Real.sqrt (2 * Real.pi / ((-(2 * Real.pi * lam)) * deriv (deriv P) 0)) =
        (Real.sqrt (deriv (deriv P) 0))⁻¹ * (Real.sqrt (-lam))⁻¹ := by
      rw [show 2 * Real.pi / ((-(2 * Real.pi * lam)) * deriv (deriv P) 0) =
          (deriv (deriv P) 0)⁻¹ * (-lam)⁻¹ by
        have : -(2 * Real.pi * lam) = 2 * Real.pi * (-lam) := by ring
        rw [this]; field_simp [Real.pi_ne_zero, hneg_pos.ne', hP''0.ne'],
        Real.sqrt_mul (inv_nonneg.mpr hP''0.le), Real.sqrt_inv, Real.sqrt_inv]
    have hstar : star C_sta =
        (η 0 : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
          ((Real.sqrt (deriv (deriv P) 0) : ℝ) : ℂ) := by
      dsimp only [C_sta]
      rw [Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hlead : (η 0 : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Real.sqrt (2 * Real.pi / ((-(2 * Real.pi * lam)) * deriv (deriv P) 0)) : ℝ) : ℂ) =
        star C_sta / ((Real.sqrt (-lam) : ℝ) : ℂ) := by
      rw [hsqrt, hstar]
      push_cast
      ring
    simp_rw [harg]
    rw [← hlead]
    refine (hC₂ (2 * Real.pi * lam) h2pi_neg).trans ?_
    rw [show -(2 * Real.pi * lam) = (2 * Real.pi) * (-lam) by ring, div_div]
    exact div_le_div_of_nonneg_right (le_max_right C₁ C₂) (by positivity)

/-- **Whole-line compact-support stationary phase asymptotic in the standard exponential
normalization**: under the hypotheses of `exists_stationaryPhase1D_stdExp_asymptotic`, if
$\mathrm{tsupport}(\eta) \subseteq (a, b)$, then the whole-line Bochner integral
$\int_{\mathbb{R}} e^{2\pi i \lambda P(t)} \eta(t)\,dt$ obeys the same two-sided
$O(|\lambda|^{-1})$ asymptotic expansion. -/
theorem exists_stationaryPhase1D_stdExp_integral_asymptotic
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {U : Set ℝ} (hU : IsOpen U) (habU : Set.Icc a b ⊆ U)
    {P η : ℝ → ℝ}
    (hP_cd : ContDiffOn ℝ 5 P U) (hη_cd : ContDiffOn ℝ 2 η U)
    (hsupp : tsupport η ⊆ Set.Ioo a b)
    (hP0 : P 0 = 0) (hP'0 : deriv P 0 = 0) (hP''0 : 0 < deriv (deriv P) 0)
    (hP'_ne : ∀ t ∈ Set.Icc a b, t ≠ 0 → deriv P t ≠ 0) :
    let C_sta : ℂ :=
      (η 0 : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
        ((Real.sqrt (deriv (deriv P) 0) : ℝ) : ℂ)
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ lam : ℝ, 0 < lam →
        ‖(∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((lam * P t : ℝ) : ℂ)) * (η t : ℂ)) -
            C_sta / ((Real.sqrt lam : ℝ) : ℂ)‖ ≤ C / lam) ∧
      (∀ lam : ℝ, lam < 0 →
        ‖(∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((lam * P t : ℝ) : ℂ)) * (η t : ℂ)) -
            star C_sta / ((Real.sqrt (-lam) : ℝ) : ℂ)‖ ≤ C / (-lam)) := by
  intro C_sta
  obtain ⟨C, hC_nn, hpos, hneg⟩ := exists_stationaryPhase1D_stdExp_asymptotic ha hb hU habU
    hP_cd hη_cd hP0 hP'0 hP''0 hP'_ne
  have heq : ∀ lam : ℝ,
      (∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((lam * P t : ℝ) : ℂ)) * (η t : ℂ)) =
        ∫ t in a..b, Complex.exp (2 * Real.pi * Complex.I * ((lam * P t : ℝ) : ℂ)) * (η t : ℂ) := by
    intro lam
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have hnot : t ∉ tsupport η := fun hmem ↦ ht (Set.Ioo_subset_Ioc_self (hsupp hmem))
    rw [image_eq_zero_of_notMem_tsupport hnot]
    simp
  refine ⟨C, hC_nn, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · rw [heq lam]; exact hpos lam hlam
  · rw [heq lam]; exact hneg lam hlam

end StationaryPhaseMain

/-! ### 5. Positive and sharpness witnesses -/

section Witnesses

/-- **Positive quadratic-phase witness**: for $P(t) = t^2 / 2$ and $\eta(t) = 1$ on $[-1, 1]$,
all hypotheses of `exists_stationaryPhase1D_asymptotic_pos` hold simultaneously and yield
$\int_{-1}^{1} e^{i \lambda t^2 / 2}\,dt = e^{i\pi/4} \sqrt{2\pi / \lambda} + O(\lambda^{-1})$. -/
theorem exists_stationaryPhase1D_quadratic_witness :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ‖(∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * ((lam * (t ^ 2 / 2) : ℝ) : ℂ)) * (1 : ℂ)) -
          Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            ((Real.sqrt (2 * Real.pi / lam) : ℝ) : ℂ)‖ ≤ C / lam := by
  let P : ℝ → ℝ := fun t ↦ t ^ 2 / 2
  have hP_cd : ContDiffOn ℝ 5 P Set.univ :=
    ((contDiff_id.pow 2).div_const 2).contDiffOn
  have hP'_eq : deriv P = id := by
    ext t
    have h : HasDerivAt P t t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
      simp
    exact h.deriv
  have hP''_eq : deriv (deriv P) 0 = 1 := by
    rw [hP'_eq]; exact (hasDerivAt_id (0 : ℝ)).deriv
  obtain ⟨C, hC_nn, hC⟩ := exists_stationaryPhase1D_asymptotic_pos (a := -1) (b := 1)
    (by norm_num) (by norm_num) isOpen_univ (Set.subset_univ _) hP_cd
    (contDiffOn_const (c := (1 : ℂ)))
    (by simp [P]) (by simp [hP'_eq]) (by rw [hP''_eq]; norm_num)
    (fun t _ ht ↦ by simpa [hP'_eq] using ht)
  refine ⟨C, hC_nn, fun lam hlam ↦ ?_⟩
  simpa [P, hP''_eq] using hC lam hlam

/-- **Zero-phase sharpness witness**: without the nondegeneracy hypothesis $P''(0) > 0$, the
oscillatory integral $\int_a^b e^{i \lambda \cdot 0}\,dt$ has constant modulus $b - a > 0$
independent of $\lambda$, showing that no $\lambda^{-1/2}$ decay holds for degenerate phases. -/
theorem stationaryPhase1D_zero_phase_const {a b : ℝ} (hab : a ≤ b) (lam : ℝ) :
    ‖∫ _t in a..b, Complex.exp (Complex.I * ((lam * (0 : ℝ) : ℝ) : ℂ)) * (1 : ℂ)‖ = b - a := by
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    intervalIntegral.integral_const, Complex.real_smul,
    Complex.norm_of_nonneg (sub_nonneg.mpr hab)]

end Witnesses

end MeasureTheory
