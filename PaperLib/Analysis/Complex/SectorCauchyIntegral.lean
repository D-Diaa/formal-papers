/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Log-Polar Sector Cauchy Integral Theorems

This module develops Cauchy integral formulas for planar sectors parameterized in log-polar
coordinates `(t, θ) ↦ t * exp (θ * I)`.

## Main results

* `PaperLib.Complex.norm_sub_mul_exp_ge_of_angle`: uniform lower bound on `‖r - t * exp (±β * I)‖`
  for nonnegative `r, t` and `0 < β ≤ π`.
* `PaperLib.Complex.sectorLogPolarBoundary_eq_innerArc`: Cauchy's theorem on a truncated log-polar
  sector `[ε, r₀] × [-β, β]` for a Banach-space-valued holomorphic function on `ℂ \ {0}` multiplied
  by an entire weight `Ψ (log z)`.
* `PaperLib.Complex.sectorLogPolarCauchy_eq_neg_two_pi_I_mul`: Cauchy's integral formula on a
  sector `(0, r₀] × [-β, β]` with quadratic vanishing of `Ψ (log t + θ * I)` as `t → 0⁺`.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, New York, 1979.
* B. M. Solomjak, *Calculuses, annihilators and hyperinvariant subspaces*,
  J. Operator Theory **9** (1983), no. 2, 341–370.
-/

public section

namespace PaperLib.Complex

open MeasureTheory Set Filter Topology
open scoped Interval

private lemma norm_sub_mul_exp_pos_angle {r t β : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi) :
    (if β < Real.pi / 2 then Real.sin β else 1) * r ≤
      ‖(r : ℂ) - (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I)‖ := by
  set z : ℂ := (r : ℂ) - (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I)
  have hz_re : z.re = r - t * Real.cos β := by
    simp [z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hz_im : z.im = -(t * Real.sin β) := by
    simp [z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hsq : ‖z‖ ^ 2 = r ^ 2 - 2 * r * t * Real.cos β + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
    nlinarith [Real.sin_sq_add_cos_sq β]
  split_ifs with hβ_half
  · have hsin_nonneg : 0 ≤ Real.sin β :=
      Real.sin_nonneg_of_nonneg_of_le_pi hβ_pos.le hβ_le
    have hle_sq : (Real.sin β * r) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [hsq]
      nlinarith [Real.sin_sq_add_cos_sq β, sq_nonneg (r * Real.cos β - t)]
    exact le_of_sq_le_sq hle_sq (norm_nonneg z)
  · have hcos_nonpos : Real.cos β ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hβ_half) (by linarith [Real.pi_pos])
    have hle_sq : (1 * r) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [hsq]
      nlinarith [mul_nonneg hr ht]
    exact le_of_sq_le_sq hle_sq (norm_nonneg z)

/-- Lower bound on the distance from a nonnegative real `r` to the rays `t * exp (±β * I)` for
`t ≥ 0` and `0 < β ≤ π`. -/
theorem norm_sub_mul_exp_ge_of_angle {r t β : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi) :
    (if β < Real.pi / 2 then Real.sin β else 1) * r ≤
      ‖(r : ℂ) - (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I)‖ ∧
    (if β < Real.pi / 2 then Real.sin β else 1) * r ≤
      ‖(r : ℂ) - (t : ℂ) * Complex.exp (-(β : ℂ) * Complex.I)‖ := by
  have hpos := norm_sub_mul_exp_pos_angle hr ht hβ_pos hβ_le
  refine ⟨hpos, ?_⟩
  have hconj :
      starRingEnd ℂ ((r : ℂ) - (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) =
        (r : ℂ) - (t : ℂ) * Complex.exp (-(β : ℂ) * Complex.I) := by
    rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [← hconj, RCLike.norm_conj]
  exact hpos

private lemma integral_exp_log_subst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → E) :
    ∫ u in Real.log a..Real.log b, Real.exp u • g (Real.exp u) = ∫ t in a..b, g t := by
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := Real.log a) (b := Real.log b) (f := Real.exp) (f' := Real.exp) (g := g)
    Real.continuous_exp.continuousOn
    (fun x _ ↦ Real.hasDerivAt_exp x)
    (fun x _ ↦ (Real.exp_pos x).le)
  simpa [Function.comp_def, Real.exp_log ha, Real.exp_log hb] using h

/-- **Cauchy's theorem on a truncated log-polar sector**: for an entire weight `Ψ : ℂ → ℂ` and a
normed-space-valued function `F : ℂ → E` holomorphic on `ℂ \ {0}`, the integral of
`Ψ (log z) • F z dz` along the two bounding rays and outer arc of `[ε, r₀] × [-β, β]` equals the
integral along the inner arc of radius `ε`. -/
theorem sectorLogPolarBoundary_eq_innerArc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ψ : ℂ → ℂ} {F : ℂ → E} {ε r₀ β : ℝ}
    (hε : 0 < ε) (hεr : ε < r₀) (hβ : 0 < β)
    (hΨ : Differentiable ℂ Ψ) (hF : DifferentiableOn ℂ F ({0}ᶜ : Set ℂ)) :
    (∫ t in ε..r₀,
        (Ψ (Real.log t - (β : ℂ) * Complex.I) * Complex.exp (-(β : ℂ) * Complex.I)) •
          F ((t : ℂ) * Complex.exp (-(β : ℂ) * Complex.I))) +
      (∫ θ in (-β)..β,
        (Ψ (Real.log r₀ + (θ : ℂ) * Complex.I) *
          (Complex.I * (r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) •
          F ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
      (∫ t in ε..r₀,
        (Ψ (Real.log t + (β : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I)) •
          F ((t : ℂ) * Complex.exp ((β : ℂ) * Complex.I))) =
      ∫ θ in (-β)..β,
        (Ψ (Real.log ε + (θ : ℂ) * Complex.I) *
          (Complex.I * (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) •
          F ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hr₀ : 0 < r₀ := hε.trans hεr
  let h : ℂ → E := fun w ↦ (Ψ w * Complex.exp w) • F (Complex.exp w)
  have hh_diff : Differentiable ℂ h := fun w ↦ by
    have hFw : DifferentiableAt ℂ F (Complex.exp w) :=
      hF.differentiableAt (isOpen_compl_singleton.mem_nhds (Complex.exp_ne_zero w))
    exact ((hΨ w).mul Complex.differentiableAt_exp).smul (hFw.comp w Complex.differentiableAt_exp)
  let z : ℂ := ⟨Real.log ε, -β⟩
  let w : ℂ := ⟨Real.log r₀, β⟩
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h z w
    (by
      rw [Set.uIcc_of_le (Real.log_le_log hε hεr.le),
        Set.uIcc_of_le (by linarith : -β ≤ β)]
      exact hh_diff.differentiableOn)
  have hhoriz : ∀ s : ℝ,
      ∫ u in Real.log ε..Real.log r₀, h ((u : ℂ) + (s : ℂ) * Complex.I) =
        ∫ t in ε..r₀,
          (Ψ (Real.log t + (s : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I)) •
            F ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) := by
    intro s
    rw [← integral_exp_log_subst hε hr₀]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [h, Real.log_exp, Complex.exp_add, Complex.ofReal_exp]
    rw [← smul_assoc, Complex.real_smul, Complex.ofReal_exp]
    congr 1
    ring
  have hvert : ∀ {ρ : ℝ}, 0 < ρ →
      Complex.I • ∫ θ in (-β)..β, h ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) =
        ∫ θ in (-β)..β,
          (Ψ (Real.log ρ + (θ : ℂ) * Complex.I) *
            (Complex.I * (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) •
            F ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro ρ hρ
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) =
        (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
    simp only [h, hexp, smul_smul]
    congr 1
    ring
  have hbot :
      ∫ u in Real.log ε..Real.log r₀, h ((u : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) =
        ∫ t in ε..r₀,
          (Ψ (Real.log t - (β : ℂ) * Complex.I) * Complex.exp (-(β : ℂ) * Complex.I)) •
            F ((t : ℂ) * Complex.exp (-(β : ℂ) * Complex.I)) := by
    simpa [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using hhoriz (-β)
  simp only [z, w] at hrect
  rw [hbot, hhoriz β, hvert hr₀, hvert hε] at hrect
  exact sub_eq_zero.mp (by rw [← hrect]; abel)

private lemma dslope_exp_ne_zero_of_im_le_pi {w₀ w : ℂ} (hw₀_im : w₀.im = 0)
    (hw_im : |w.im| ≤ Real.pi) : dslope Complex.exp w₀ w ≠ 0 := by
  by_cases hww₀ : w = w₀
  · subst hww₀
    rw [dslope_same, Complex.deriv_exp]
    exact Complex.exp_ne_zero w
  · intro hzero
    have hexp_eq : Complex.exp w = Complex.exp w₀ := by
      have hmul := sub_smul_dslope Complex.exp w₀ w
      rw [smul_eq_mul, hzero, mul_zero] at hmul
      exact sub_eq_zero.mp hmul.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him : w.im = (n : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simp [hw₀_im] at this
      linarith
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    have habs : |(n : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
      rw [him, abs_mul, abs_of_pos h2pi_pos] at hw_im
      exact hw_im
    have hn_abs : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hn0 : n = 0 := by
      rcases lt_or_ge n 0 with hlt | hge
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        rw [abs_of_neg (by linarith)] at hn_abs
        linarith
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · rfl
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)] at hn_abs
          linarith
    apply hww₀
    simpa [hn0] using hn

private lemma sectorLogPolarCauchy_truncated
    {Ψ : ℂ → ℂ} {ε r r₀ β : ℝ}
    (hε : 0 < ε) (hεr : ε < r) (hrr₀ : r < r₀) (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi)
    (hΨ : Differentiable ℂ Ψ) :
    (∫ t in ε..r₀,
        Ψ (Real.log t - (β : ℂ) * Complex.I) * Complex.exp (-(β : ℂ) * Complex.I) /
          ((r : ℂ) - (t : ℂ) * Complex.exp (-(β : ℂ) * Complex.I))) +
      (∫ θ in (-β)..β,
        Ψ (Real.log r₀ + (θ : ℂ) * Complex.I) *
          (Complex.I * (r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          ((r : ℂ) - (r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
      (∫ t in ε..r₀,
        Ψ (Real.log t + (β : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I) /
          ((r : ℂ) - (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I))) -
      (∫ θ in (-β)..β,
        Ψ (Real.log ε + (θ : ℂ) * Complex.I) *
          (Complex.I * (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          ((r : ℂ) - (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      -(2 * Real.pi * Complex.I) * Ψ (Real.log r) := by
  have hr : 0 < r := hε.trans hεr
  have hr₀ : 0 < r₀ := hr.trans hrr₀
  let w₀ : ℂ := (Real.log r : ℂ)
  let q : ℂ → ℂ := dslope Complex.exp w₀
  let H : ℂ → ℂ := fun w ↦ Ψ w * Complex.exp w / q w
  have hexp_w₀ : Complex.exp w₀ = (r : ℂ) := by
    simp [w₀, ← Complex.ofReal_exp, Real.exp_log hr]
  have hq_diff : Differentiable ℂ q := by
    have hdiffOn : DifferentiableOn ℂ q Set.univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_exp.differentiableOn
    exact fun w ↦ hdiffOn.differentiableAt Filter.univ_mem
  have hH_diff : ∀ w ∈ Icc (Real.log ε) (Real.log r₀) ×ℂ Icc (-β) β,
      DifferentiableAt ℂ H w := by
    intro w hw
    have hw_im : |w.im| ≤ Real.pi := abs_le.mpr ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hqw : q w ≠ 0 := dslope_exp_ne_zero_of_im_le_pi (by simp [w₀]) hw_im
    exact ((hΨ w).mul Complex.differentiableAt_exp).div (hq_diff w) hqw
  have hHw₀ : H w₀ = Ψ (Real.log r) := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp [H, q, dslope_same, Complex.deriv_exp, hexp_w₀, hr_ne, w₀]
  have hH_formula : ∀ w : ℂ, w ≠ w₀ →
      (w - w₀)⁻¹ * H w = -(Ψ w * Complex.exp w / ((r : ℂ) - Complex.exp w)) := by
    intro w _
    have hmul : (w - w₀) * q w = Complex.exp w - (r : ℂ) := by
      simpa [q, smul_eq_mul, hexp_w₀] using sub_smul_dslope Complex.exp w₀ w
    have h1 : (w - w₀)⁻¹ * (Ψ w * Complex.exp w / q w) =
        Ψ w * Complex.exp w / ((w - w₀) * q w) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [show H w = Ψ w * Complex.exp w / q w from rfl, h1, hmul,
      ← neg_sub (r : ℂ) (Complex.exp w), div_neg]
  have hrect := Complex.integral_boundary_rect_sub_inv_smul (F := H)
    (a := Real.log ε) (b := Real.log r₀) (c := -β) (d := β) (s₀ := w₀)
    (by simp [w₀, Real.log_lt_log hε hεr])
    (by simp [w₀, Real.log_lt_log hr hrr₀])
    (by simp [w₀, hβ_pos])
    (by simp [w₀, hβ_pos])
    hH_diff
  simp only [smul_eq_mul, hHw₀] at hrect
  have hhoriz : ∀ s : ℝ, s ≠ 0 →
      ∫ u in Real.log ε..Real.log r₀,
        ((u : ℂ) + (s : ℂ) * Complex.I - w₀)⁻¹ * H ((u : ℂ) + (s : ℂ) * Complex.I) =
      -(∫ t in ε..r₀,
        Ψ (Real.log t + (s : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I) /
          ((r : ℂ) - (t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) := by
    intro s hs
    rw [← intervalIntegral.integral_neg, ← integral_exp_log_subst hε hr₀]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hne : (u : ℂ) + (s : ℂ) * Complex.I ≠ w₀ := fun heq ↦
      hs (by simpa [w₀] using congrArg Complex.im heq)
    rw [hH_formula _ hne, Complex.real_smul, Complex.ofReal_exp]
    simp only [Real.log_exp, Complex.exp_add]
    ring
  have hvert : ∀ {ρ : ℝ}, 0 < ρ → ρ ≠ r →
      Complex.I * ∫ θ in (-β)..β,
        ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I - w₀)⁻¹ *
          H ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) =
      -(∫ θ in (-β)..β,
        Ψ (Real.log ρ + (θ : ℂ) * Complex.I) *
          (Complex.I * (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          ((r : ℂ) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    intro ρ hρ hρr
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hne : (Real.log ρ : ℂ) + (θ : ℂ) * Complex.I ≠ w₀ := by
      intro heq
      have hlog : Real.log ρ = Real.log r := by simpa [w₀] using congrArg Complex.re heq
      exact hρr (by rw [← Real.exp_log hρ, ← Real.exp_log hr, hlog])
    have hexp : Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) =
        (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
    rw [hH_formula _ hne, hexp]
    ring
  have hbot :
      ∫ u in Real.log ε..Real.log r₀,
        ((u : ℂ) + ((-β : ℝ) : ℂ) * Complex.I - w₀)⁻¹ *
          H ((u : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) =
      -(∫ t in ε..r₀,
        Ψ (Real.log t - (β : ℂ) * Complex.I) * Complex.exp (-(β : ℂ) * Complex.I) /
          ((r : ℂ) - (t : ℂ) * Complex.exp (-(β : ℂ) * Complex.I))) := by
    simpa [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using hhoriz (-β) (by linarith)
  rw [hbot, hhoriz β hβ_pos.ne', hvert hr₀ hrr₀.ne', hvert hε hεr.ne] at hrect
  linear_combination -hrect

private lemma integrableOn_ray_integrand
    {Ψ : ℂ → ℂ} {r r₀ β C : ℝ}
    (hr : 0 < r) (hr₀ : 0 < r₀) (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi)
    (hΨ : Differentiable ℂ Ψ)
    (hdecay : ∀ t ∈ Set.Ioc 0 r₀, ∀ θ ∈ Set.Icc (-β) β,
      ‖Ψ (Real.log t + (θ : ℂ) * Complex.I)‖ ≤ C * t ^ 2)
    (s : ℝ) (hs : s = β ∨ s = -β) :
    IntegrableOn
      (fun t : ℝ ↦
        Ψ (Real.log t + (s : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I) /
          ((r : ℂ) - (t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)))
      (Set.uIcc 0 r₀) volume := by
  let cβ : ℝ := if β < Real.pi / 2 then Real.sin β else 1
  have hcβ_pos : 0 < cβ := by
    dsimp only [cβ]
    split_ifs with h
    · exact Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith)
    · norm_num
  have hC_nonneg : 0 ≤ C := by
    have h0 := hdecay r₀ ⟨hr₀, le_rfl⟩ 0 ⟨by linarith, hβ_pos.le⟩
    have h1 : 0 ≤ C * r₀ ^ 2 := (norm_nonneg _).trans h0
    nlinarith [sq_pos_of_pos hr₀]
  have hden_ge : ∀ t : ℝ, 0 ≤ t →
      cβ * r ≤ ‖(r : ℂ) - (t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)‖ := by
    intro t ht
    have hpair := norm_sub_mul_exp_ge_of_angle hr.le ht hβ_pos hβ_le
    rcases hs with rfl | rfl
    · exact hpair.1
    · rw [Complex.ofReal_neg]
      exact hpair.2
  have hs_mem : s ∈ Set.Icc (-β) β := by
    rcases hs with rfl | rfl <;> constructor <;> linarith
  let f : ℝ → ℂ := fun t ↦
    Ψ (Real.log t + (s : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I) /
      ((r : ℂ) - (t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
  have hcont : ContinuousOn f (Set.Ioc 0 r₀) := by
    intro t ht
    have hlog : ContinuousAt (fun x : ℝ ↦ (Real.log x : ℂ) + (s : ℂ) * Complex.I) t :=
      (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.1.ne')).add
        continuousAt_const
    have hnum : ContinuousAt
        (fun x : ℝ ↦ Ψ (Real.log x + (s : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I)) t :=
      (hΨ.continuous.continuousAt.comp hlog).mul continuousAt_const
    have hden_cont : ContinuousAt
        (fun x : ℝ ↦ (r : ℂ) - (x : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) t :=
      continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hden_ne : (r : ℂ) - (t : ℂ) * Complex.exp ((s : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have hge := hden_ge t ht.1.le
      rw [h0, norm_zero] at hge
      linarith [mul_pos hcβ_pos hr]
    exact (hnum.div hden_cont hden_ne).continuousWithinAt
  have hInt_Ioc : IntegrableOn f (Set.Ioc 0 r₀) volume := by
    refine IntegrableOn.of_bound (measure_Ioc_lt_top (a := (0 : ℝ)) (b := r₀))
      (hcont.aestronglyMeasurable measurableSet_Ioc) (C * r₀ ^ 2 / (cβ * r)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnum_le :
        ‖Ψ (Real.log t + (s : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I)‖ ≤
          C * r₀ ^ 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖Ψ (Real.log t + (s : ℂ) * Complex.I)‖
          ≤ C * t ^ 2 := hdecay t ht s hs_mem
        _ ≤ C * r₀ ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ht.1.le ht.2 2) hC_nonneg
    rw [norm_div]
    exact div_le_div₀ (by positivity) hnum_le (mul_pos hcβ_pos hr) (hden_ge t ht.1.le)
  rw [Set.uIcc_of_le hr₀.le]
  exact hInt_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm

private lemma tendsto_innerArc_zero
    {Ψ : ℂ → ℂ} {r r₀ β C : ℝ}
    (hr : 0 < r) (hrr₀ : r < r₀) (hβ_pos : 0 < β)
    (hdecay : ∀ t ∈ Set.Ioc 0 r₀, ∀ θ ∈ Set.Icc (-β) β,
      ‖Ψ (Real.log t + (θ : ℂ) * Complex.I)‖ ≤ C * t ^ 2) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ θ in (-β)..β,
          Ψ (Real.log ε + (θ : ℂ) * Complex.I) *
            (Complex.I * (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
            ((r : ℂ) - (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hr₀ : 0 < r₀ := hr.trans hrr₀
  have hC_nonneg : 0 ≤ C := by
    have h0 := hdecay r₀ ⟨hr₀, le_rfl⟩ 0 ⟨by linarith, hβ_pos.le⟩
    have h1 : 0 ≤ C * r₀ ^ 2 := (norm_nonneg _).trans h0
    nlinarith [sq_pos_of_pos hr₀]
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖∫ θ in (-β)..β,
          Ψ (Real.log ε + (θ : ℂ) * Complex.I) *
            (Complex.I * (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
            ((r : ℂ) - (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        (4 * β * C / r) * ε ^ 3 := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_le_r₀ : ε ≤ r₀ := by linarith [hε.2]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -β) (b := β) (C := (2 * C / r) * ε ^ 3)
      (f := fun θ : ℝ ↦
        Ψ (Real.log ε + (θ : ℂ) * Complex.I) *
          (Complex.I * (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          ((r : ℂ) - (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (fun θ hθ ↦ by
        have hθ_mem : θ ∈ Set.Icc (-β) β := by
          rw [Set.uIoc_of_le (by linarith : -β ≤ β)] at hθ
          exact ⟨hθ.1.le, hθ.2⟩
        have hΨ_le : ‖Ψ (Real.log ε + (θ : ℂ) * Complex.I)‖ ≤ C * ε ^ 2 :=
          hdecay ε ⟨hε_pos, hε_le_r₀⟩ θ hθ_mem
        have hden_ge : r / 2 ≤ ‖(r : ℂ) - (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
          have htri := norm_sub_norm_le (r : ℂ) ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          rw [Complex.norm_real, Real.norm_of_nonneg hr.le, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hε_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
          linarith [hε.2]
        rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg hε_pos.le, Complex.norm_exp_ofReal_mul_I,
          mul_one]
        have hnum_le : ‖Ψ (Real.log ε + (θ : ℂ) * Complex.I)‖ * ε ≤ C * ε ^ 3 := by
          have := mul_le_mul_of_nonneg_right hΨ_le hε_pos.le
          linarith [show C * ε ^ 2 * ε = C * ε ^ 3 by ring]
        calc ‖Ψ (Real.log ε + (θ : ℂ) * Complex.I)‖ * ε /
              ‖(r : ℂ) - (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
            ≤ (C * ε ^ 3) / (r / 2) :=
              div_le_div₀ (by positivity) hnum_le (half_pos hr) hden_ge
          _ = (2 * C / r) * ε ^ 3 := by ring)
    have habs : |β - -β| = 2 * β := by
      rw [sub_neg_eq_add, abs_of_pos (by linarith)]
      ring
    rw [habs] at hle
    calc _ ≤ (2 * C / r) * ε ^ 3 * (2 * β) := hle
      _ = (4 * β * C / r) * ε ^ 3 := by ring
  have hzero : Tendsto (fun ε : ℝ ↦ (4 * β * C / r) * ε ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ (4 * β * C / r) * ε ^ 3) := by fun_prop
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound hzero

/-- **Cauchy integral formula on a log-polar sector**: if `Ψ : ℂ → ℂ` is entire and satisfies
`‖Ψ (log t + θ * I)‖ ≤ C * t ^ 2` on `(0, r₀] × [-β, β]` with `0 < r < r₀` and `0 < β ≤ π`, then
the boundary integral of `Ψ (log z) / (r - z) dz` along the two rays and outer arc of the sector
equals `-(2 * π * I) * Ψ (log r)`. -/
theorem sectorLogPolarCauchy_eq_neg_two_pi_I_mul
    {Ψ : ℂ → ℂ} {r r₀ β C : ℝ}
    (hr : 0 < r) (hrr₀ : r < r₀) (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi)
    (hΨ : Differentiable ℂ Ψ)
    (hdecay : ∀ t ∈ Set.Ioc 0 r₀, ∀ θ ∈ Set.Icc (-β) β,
      ‖Ψ (Real.log t + (θ : ℂ) * Complex.I)‖ ≤ C * t ^ 2) :
    (∫ t in (0 : ℝ)..r₀,
        Ψ (Real.log t - (β : ℂ) * Complex.I) * Complex.exp (-(β : ℂ) * Complex.I) /
          ((r : ℂ) - (t : ℂ) * Complex.exp (-(β : ℂ) * Complex.I))) +
      (∫ θ in (-β)..β,
        Ψ (Real.log r₀ + (θ : ℂ) * Complex.I) *
          (Complex.I * (r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          ((r : ℂ) - (r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
      (∫ t in (0 : ℝ)..r₀,
        Ψ (Real.log t + (β : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I) /
          ((r : ℂ) - (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I))) =
      -(2 * Real.pi * Complex.I) * Ψ (Real.log r) := by
  have hr₀ : 0 < r₀ := hr.trans hrr₀
  let fbot : ℝ → ℂ := fun t ↦
    Ψ (Real.log t - (β : ℂ) * Complex.I) * Complex.exp (-(β : ℂ) * Complex.I) /
      ((r : ℂ) - (t : ℂ) * Complex.exp (-(β : ℂ) * Complex.I))
  let ftop : ℝ → ℂ := fun t ↦
    Ψ (Real.log t + (β : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I) /
      ((r : ℂ) - (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I))
  let outer : ℂ :=
    ∫ θ in (-β)..β,
      Ψ (Real.log r₀ + (θ : ℂ) * Complex.I) *
        (Complex.I * (r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
        ((r : ℂ) - (r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let inner : ℝ → ℂ := fun ε ↦
    ∫ θ in (-β)..β,
      Ψ (Real.log ε + (θ : ℂ) * Complex.I) *
        (Complex.I * (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
        ((r : ℂ) - (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hint_bot : IntegrableOn fbot (Set.uIcc 0 r₀) volume := by
    have h := integrableOn_ray_integrand hr hr₀ hβ_pos hβ_le hΨ hdecay (-β) (Or.inr rfl)
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_uIcc
    simp [fbot, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  have hint_top : IntegrableOn ftop (Set.uIcc 0 r₀) volume :=
    integrableOn_ray_integrand hr hr₀ hβ_pos hβ_le hΨ hdecay β (Or.inl rfl)
  have htend_tail : ∀ {f : ℝ → ℂ}, IntegrableOn f (Set.uIcc 0 r₀) volume →
      Tendsto (fun ε : ℝ ↦ ∫ t in ε..r₀, f t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..r₀, f t)) := by
    intro f hf
    have hprim : ContinuousOn (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, f t) (Set.Icc 0 r₀) := by
      simpa [Set.uIcc_of_le hr₀.le] using
        intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := r₀) hf
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 r₀] (0 : ℝ) :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hr₀) Set.Ioo_subset_Icc_self)
    have h0 : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, f t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hwithin := (hprim 0 ⟨le_rfl, hr₀.le⟩).tendsto
      rw [intervalIntegral.integral_same] at hwithin
      exact hwithin.mono_left hle_nhds
    have hsub : Tendsto (fun ε : ℝ ↦ (∫ t in (0 : ℝ)..r₀, f t) - ∫ t in (0 : ℝ)..ε, f t)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..r₀, f t)) := by
      simpa using tendsto_const_nhds.sub h0
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with ε hε
    have hf_int : IntervalIntegrable f volume 0 r₀ := hf.intervalIntegrable
    have h0ε : IntervalIntegrable f volume 0 ε :=
      hf_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le hr₀.le]; exact ⟨hε.1.le, hε.2.le⟩))
    have hεr₀ : IntervalIntegrable f volume ε r₀ :=
      hf_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hr₀.le]; exact ⟨hε.1.le, hε.2.le⟩) right_mem_uIcc)
    exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h0ε hεr₀)).symm
  have hlim_lhs :
      Tendsto
        (fun ε : ℝ ↦ (∫ t in ε..r₀, fbot t) + outer - (∫ t in ε..r₀, ftop t) - inner ε)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∫ t in (0 : ℝ)..r₀, fbot t) + outer - (∫ t in (0 : ℝ)..r₀, ftop t))) := by
    have hinner := tendsto_innerArc_zero hr hrr₀ hβ_pos hdecay
    simpa [sub_zero] using
      (((htend_tail hint_bot).add tendsto_const_nhds).sub (htend_tail hint_top)).sub hinner
  have hlim_rhs :
      Tendsto
        (fun ε : ℝ ↦ (∫ t in ε..r₀, fbot t) + outer - (∫ t in ε..r₀, ftop t) - inner ε)
        (𝓝[>] (0 : ℝ))
        (𝓝 (-(2 * Real.pi * Complex.I) * Ψ (Real.log r))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    exact (sectorLogPolarCauchy_truncated hε.1 hε.2 hrr₀ hβ_pos hβ_le hΨ).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Concrete witness evaluating `PaperLib.Complex.sectorLogPolarCauchy_eq_neg_two_pi_I_mul` for
`Ψ w = exp (2 * w)` on `(0, 1] × [-π / 2, π / 2]` at `r = 1 / 2`. -/
private theorem sectorLogPolarCauchy_exp_two_witness :
    (∫ t in (0 : ℝ)..(1 : ℝ),
        Complex.exp (2 * (Real.log t - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) /
          (((1 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I))) +
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Complex.exp (2 * (Real.log (1 : ℝ) + (θ : ℂ) * Complex.I)) *
          (Complex.I * ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          (((1 / 2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
      (∫ t in (0 : ℝ)..(1 : ℝ),
        Complex.exp (2 * (Real.log t + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) /
          (((1 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I))) =
      -((Real.pi : ℂ) * Complex.I / 2) := by
  have hΨ : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (2 * w)) :=
    Complex.differentiable_exp.comp (differentiable_id.const_mul 2)
  have hdecay : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      ‖Complex.exp (2 * (Real.log t + (θ : ℂ) * Complex.I))‖ ≤ 1 * t ^ 2 := by
    intro t ht θ _
    rw [Complex.norm_exp, one_mul]
    have hre : (2 * ((Real.log t : ℂ) + (θ : ℂ) * Complex.I)).re = 2 * Real.log t := by
      simp
    rw [hre, show 2 * Real.log t = Real.log t + Real.log t by ring, Real.exp_add,
      Real.exp_log ht.1, sq]
  have hmain := sectorLogPolarCauchy_eq_neg_two_pi_I_mul
    (Ψ := fun w : ℂ ↦ Complex.exp (2 * w)) (r := 1 / 2) (r₀ := 1) (β := Real.pi / 2) (C := 1)
    (by norm_num) (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hΨ hdecay
  have hrhs : Complex.exp (2 * (Real.log (1 / 2 : ℝ) : ℂ)) = (1 / 4 : ℂ) := by
    rw [show (2 : ℂ) * (Real.log (1 / 2 : ℝ) : ℂ) =
        ((Real.log (1 / 2 : ℝ) + Real.log (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  rw [hrhs] at hmain
  rw [hmain]
  ring

end PaperLib.Complex
