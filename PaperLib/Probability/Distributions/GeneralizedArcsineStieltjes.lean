/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.GeneralizedArcsine

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Stieltjes Transform of Lamperti's Generalized Arcsine Distribution

This module computes Lamperti's closed-form Stieltjes transform of the generalized arcsine
distribution (`integral_inv_one_add_mul_generalizedArcsineMeasure`) under standard Lean axioms,
via Cauchy's rectangle theorem on $\mathbb{C} \setminus [0, 1]$:
$$
  \int_{\mathbb{R}} \frac{1}{1 + \ell x}\,d\Lambda_{\alpha, b}(x)
  = \frac{(1 + \ell)^{\alpha - 1} + b}{(1 + \ell)^\alpha + b}
  \qquad (\alpha \in (0, 1),\; b > 0,\; \ell \ge 0).
$$

## Main declarations

- `PaperLib.ProbabilityTheory.integral_inv_one_add_mul_generalizedArcsineMeasure`

- `\label{sec:dist-arcsine-stieltjes}`: module overview.
- `\label{thm:dist-arcsine-stieltjes}`: `integral_inv_one_add_mul_generalizedArcsineMeasure`.

## References

- J. Lamperti, "An occupation time theorem for a class of stochastic processes", *Transactions of
  the American Mathematical Society* 88 (1958), 380–387, Theorem 3.2.
  DOI: `10.1090/S0002-9947-1958-0094863-X`, MR0094863, zbMATH `0080.34901`.
- M. Barlow, J. Pitman, and M. Yor, "Une extension multidimensionnelle de la loi de l'arc sinus",
  *Séminaire de Probabilités XXIII*, Lecture Notes in Math. 1372, Springer, Berlin, 1989,
  pp. 294–314, Theorem 1. DOI: `10.1007/BFb0083980`, MR1022917, zbMATH `0684.60072`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Stieltjes Transform of Lamperti's Generalized Arcsine Law -/

section GeneralizedArcsineStieltjes

private def stieltjesKernel (α b : ℝ) (z : ℂ) : ℂ :=
  (1 / z) * ((((z - 1) / z) ^ ((α - 1 : ℝ) : ℂ) + (b : ℂ)) /
    (((z - 1) / z) ^ (α : ℂ) + (b : ℂ)))

private lemma sub_one_div_mem_slitPlane {z : ℂ} (hz : z ∉ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 1) :
    (z - 1) / z ∈ Complex.slitPlane := by
  have hz0 : z ≠ 0 := fun h ↦ hz ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  rcases h with ⟨hre, him⟩
  have hreal : (z - 1) / z = (((z - 1) / z).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  set r : ℝ := -((z - 1) / z).re
  have hr : 0 ≤ r := neg_nonneg.mpr hre
  have heq : (z - 1) / z = -(r : ℂ) := by rw [hreal]; simp [r]
  have h1 : z - 1 = -(r : ℂ) * z := (div_eq_iff hz0).mp heq
  have h2 : z * ((1 + r : ℝ) : ℂ) = 1 := by push_cast; linear_combination h1
  have h1r_pos : 0 < 1 + r := by linarith
  have hz_eq : z = ((1 / (1 + r) : ℝ) : ℂ) := by
    have h1r_ne : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1r_pos.ne'
    apply mul_right_cancel₀ h1r_ne
    rw [h2, ← Complex.ofReal_mul, one_div_mul_cancel h1r_pos.ne', Complex.ofReal_one]
  exact hz ⟨1 / (1 + r), ⟨by positivity, (div_le_one h1r_pos).mpr (by linarith)⟩, hz_eq.symm⟩

private lemma arg_ne_pi_of_mem_slitPlane {u : ℂ} (hu : u ∈ Complex.slitPlane) :
    u.arg ≠ Real.pi := by
  intro hpi
  have hneg : u = -(‖u‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u, hpi]
    simp [Complex.exp_pi_mul_I]
  rw [hneg, Complex.mem_slitPlane_iff] at hu
  simp only [Complex.neg_re, Complex.ofReal_re, neg_pos, Complex.neg_im, Complex.ofReal_im,
    neg_zero, ne_eq, not_true_eq_false, or_false] at hu
  exact not_lt_of_ge (norm_nonneg u) hu

private lemma cpow_add_pos_norm_sq_ge {u : ℂ} (hu : u ∈ Complex.slitPlane)
    {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) :
    ((1 + Real.cos (Real.pi * α)) / 2) * (‖u‖ ^ (2 * α) + b ^ 2) ≤
      ‖u ^ (α : ℂ) + (b : ℂ)‖ ^ 2 := by
  have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
  have harg_lt : |u.arg| < Real.pi :=
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg u,
      (Complex.arg_le_pi u).lt_of_ne (arg_ne_pi_of_mem_slitPlane hu)⟩
  have hcpow : u ^ (α : ℂ) =
      ((‖u‖ ^ α : ℝ) : ℂ) * Complex.exp ((u.arg * α : ℝ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hu0, Complex.log,
      show (Real.log ‖u‖ + u.arg * I) * (α : ℂ) =
        ((Real.log ‖u‖ * α : ℝ) : ℂ) + ((u.arg * α : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos (norm_pos_iff.mpr hu0)]
  have hre : (u ^ (α : ℂ) + (b : ℂ)).re = ‖u‖ ^ α * Real.cos (u.arg * α) + b := by
    rw [hcpow, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  have him : (u ^ (α : ℂ) + (b : ℂ)).im = ‖u‖ ^ α * Real.sin (u.arg * α) := by
    rw [hcpow, Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im]
  have hnorm_sq : ‖u ^ (α : ℂ) + (b : ℂ)‖ ^ 2 =
      (‖u‖ ^ α) ^ 2 + 2 * b * ‖u‖ ^ α * Real.cos (u.arg * α) + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    linear_combination (‖u‖ ^ α) ^ 2 * Real.cos_sq_add_sin_sq (u.arg * α)
  have hcos_ge : Real.cos (Real.pi * α) ≤ Real.cos (u.arg * α) := by
    rw [← Real.cos_abs (u.arg * α), abs_mul, abs_of_pos hα0]
    refine Real.antitoneOn_cos ?_ ?_ (mul_le_mul_of_nonneg_right harg_lt.le hα0.le)
    · exact ⟨mul_nonneg (abs_nonneg _) hα0.le,
        (mul_le_mul_of_nonneg_right harg_lt.le hα0.le).trans
          (mul_le_of_le_one_right Real.pi_pos.le hα1.le)⟩
    · exact ⟨mul_nonneg Real.pi_pos.le hα0.le, mul_le_of_le_one_right Real.pi_pos.le hα1.le⟩
  have h2α : ‖u‖ ^ (2 * α) = (‖u‖ ^ α) ^ 2 := by
    rw [mul_comm 2 α, Real.rpow_mul (norm_nonneg u), Real.rpow_two]
  have h1c : 0 ≤ 1 - Real.cos (Real.pi * α) := sub_nonneg.mpr (Real.cos_le_one _)
  have h1p : 0 ≤ 1 + Real.cos (Real.pi * α) := by linarith [Real.neg_one_le_cos (Real.pi * α)]
  have hR : 0 ≤ ‖u‖ ^ α := Real.rpow_nonneg (norm_nonneg u) α
  rw [hnorm_sq, h2α]
  have hstep1 : (‖u‖ ^ α) ^ 2 + 2 * b * ‖u‖ ^ α * Real.cos (Real.pi * α) + b ^ 2 ≤
      (‖u‖ ^ α) ^ 2 + 2 * b * ‖u‖ ^ α * Real.cos (u.arg * α) + b ^ 2 := by
    have : 0 ≤ 2 * b * ‖u‖ ^ α := by positivity
    nlinarith
  have hstep2 : ((1 + Real.cos (Real.pi * α)) / 2) * ((‖u‖ ^ α) ^ 2 + b ^ 2) ≤
      (‖u‖ ^ α) ^ 2 + 2 * b * ‖u‖ ^ α * Real.cos (Real.pi * α) + b ^ 2 := by
    have hdiff : (‖u‖ ^ α) ^ 2 + 2 * b * ‖u‖ ^ α * Real.cos (Real.pi * α) + b ^ 2 -
        ((1 + Real.cos (Real.pi * α)) / 2) * ((‖u‖ ^ α) ^ 2 + b ^ 2) =
        ((1 - Real.cos (Real.pi * α)) / 2) * (‖u‖ ^ α - b) ^ 2 +
          (1 + Real.cos (Real.pi * α)) * (b * ‖u‖ ^ α) := by ring
    linarith [mul_nonneg (div_nonneg h1c zero_le_two) (sq_nonneg (‖u‖ ^ α - b)),
      mul_nonneg h1p (mul_nonneg hb.le hR)]
  exact hstep2.trans hstep1

private lemma cos_pi_mul_gt_neg_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -1 < Real.cos (Real.pi * α) := by
  have hlt : Real.pi * α < Real.pi := by nlinarith [Real.pi_pos]
  have := Real.strictAntiOn_cos ⟨mul_nonneg Real.pi_pos.le hα0.le, hlt.le⟩
    ⟨Real.pi_pos.le, le_rfl⟩ hlt
  simpa [Real.cos_pi] using this

private lemma cpow_add_pos_ne_zero {u : ℂ} (hu : u ∈ Complex.slitPlane)
    {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) :
    u ^ (α : ℂ) + (b : ℂ) ≠ 0 := by
  have hge := cpow_add_pos_norm_sq_ge hu hα0 hα1 hb
  have hc : 0 < (1 + Real.cos (Real.pi * α)) / 2 := by linarith [cos_pi_mul_gt_neg_one hα0 hα1]
  have hpos : 0 < ‖u ^ (α : ℂ) + (b : ℂ)‖ ^ 2 :=
    lt_of_lt_of_le
      (mul_pos hc (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (norm_nonneg u) _)
        (sq_pos_of_pos hb))) hge
  intro h0
  rw [h0, norm_zero, zero_pow two_ne_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma differentiableAt_stieltjesKernel {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    {z : ℂ} (hz : z ∉ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 1) :
    DifferentiableAt ℂ (stieltjesKernel α b) z := by
  have hz0 : z ≠ 0 := fun h ↦ hz ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩
  have hu : (z - 1) / z ∈ Complex.slitPlane := sub_one_div_mem_slitPlane hz
  have hq : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1) / w) z :=
    (differentiableAt_id.sub (differentiableAt_const 1)).div differentiableAt_id hz0
  have hnum : DifferentiableAt ℂ
      (fun w : ℂ ↦ ((w - 1) / w) ^ ((α - 1 : ℝ) : ℂ) + (b : ℂ)) z :=
    (hq.cpow_const hu).add (differentiableAt_const _)
  have hden : DifferentiableAt ℂ
      (fun w : ℂ ↦ ((w - 1) / w) ^ (α : ℂ) + (b : ℂ)) z :=
    (hq.cpow_const hu).add (differentiableAt_const _)
  exact ((differentiableAt_const (1 : ℂ)).div differentiableAt_id hz0).mul
    (hnum.div hden (cpow_add_pos_ne_zero hu hα0 hα1 hb))

private lemma norm_stieltjesKernel_le {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ∉ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 1 →
      ‖stieltjesKernel α b z‖ ≤ C * (1 + ‖z‖ ^ (α - 1) + ‖z - 1‖ ^ (α - 1)) := by
  set c₁ : ℝ := √((1 + Real.cos (Real.pi * α)) / 2)
  have hc₁ : 0 < c₁ := Real.sqrt_pos.mpr (by linarith [cos_pi_mul_gt_neg_one hα0 hα1])
  set C : ℝ := max (2 / c₁) (max (b * 2 ^ α / c₁) (2 ^ α / (c₁ * b)))
  have hC : 0 < C := lt_of_lt_of_le (div_pos two_pos hc₁) (le_max_left _ _)
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := fun h ↦ hz ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩
  have hz1 : z - 1 ≠ 0 := fun h ↦ hz ⟨1, ⟨zero_le_one, le_rfl⟩, (sub_eq_zero.mp h).symm⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz1n : 0 < ‖z - 1‖ := norm_pos_iff.mpr hz1
  set u : ℂ := (z - 1) / z
  have hu : u ∈ Complex.slitPlane := sub_one_div_mem_slitPlane hz
  have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
  have hun : ‖u‖ = ‖z - 1‖ / ‖z‖ := norm_div (z - 1) z
  have hden_sq := cpow_add_pos_norm_sq_ge hu hα0 hα1 hb
  have hden_ge_u : c₁ * ‖u‖ ^ α ≤ ‖u ^ (α : ℂ) + (b : ℂ)‖ := by
    have h1 : (c₁ * ‖u‖ ^ α) ^ 2 ≤ ‖u ^ (α : ℂ) + (b : ℂ)‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [cos_pi_mul_gt_neg_one hα0 hα1]),
        ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg u), mul_comm α 2]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg b))
        (by linarith [cos_pi_mul_gt_neg_one hα0 hα1])).trans hden_sq
    exact le_of_sq_le_sq h1 (norm_nonneg _)
  have hden_ge_b : c₁ * b ≤ ‖u ^ (α : ℂ) + (b : ℂ)‖ := by
    have h1 : (c₁ * b) ^ 2 ≤ ‖u ^ (α : ℂ) + (b : ℂ)‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [cos_pi_mul_gt_neg_one hα0 hα1])]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg u) _))
        (by linarith [cos_pi_mul_gt_neg_one hα0 hα1])).trans hden_sq
    exact le_of_sq_le_sq h1 (norm_nonneg _)
  have hnorm_u_pow : ∀ r : ℝ, ‖u ^ (r : ℂ)‖ = ‖u‖ ^ r := fun r ↦ by
    simp [Complex.norm_cpow_of_ne_zero hu0]
  have hsplit : ‖stieltjesKernel α b z‖ ≤
      ‖u‖ ^ (α - 1) / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖) +
        b / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖) := by
    dsimp only [stieltjesKernel]
    rw [norm_mul, norm_div, norm_one, one_div, norm_div]
    calc ‖z‖⁻¹ * (‖u ^ ((α - 1 : ℝ) : ℂ) + (b : ℂ)‖ / ‖u ^ (α : ℂ) + (b : ℂ)‖)
        ≤ ‖z‖⁻¹ * ((‖u ^ ((α - 1 : ℝ) : ℂ)‖ + ‖(b : ℂ)‖) / ‖u ^ (α : ℂ) + (b : ℂ)‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖u‖ ^ (α - 1) / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖) +
            b / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖) := by
          rw [hnorm_u_pow, Complex.norm_real, Real.norm_of_nonneg hb.le]; ring
  rcases le_total ‖z‖ ‖z - 1‖ with hle | hle
  · have hz1_half : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have htri : (1 : ℝ) ≤ ‖z‖ + ‖z - 1‖ := by simpa using norm_sub_le z (z - 1)
      linarith
    have hterm1 : ‖u‖ ^ (α - 1) / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖) ≤ 2 / c₁ := by
      calc ‖u‖ ^ (α - 1) / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖)
          ≤ ‖u‖ ^ (α - 1) / (‖z‖ * (c₁ * ‖u‖ ^ α)) := by gcongr
        _ = 1 / (c₁ * ‖z - 1‖) := by
            have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
            rw [Real.rpow_sub hu_pos, Real.rpow_one, hun]
            field_simp [hc₁.ne', hzn.ne', hz1n.ne', (Real.rpow_pos_of_pos hu_pos α).ne']
        _ ≤ 2 / c₁ := by rw [div_le_div_iff₀ (mul_pos hc₁ hz1n) hc₁]; nlinarith
    have hterm2 : b / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖) ≤ (b * 2 ^ α / c₁) * ‖z‖ ^ (α - 1) := by
      calc b / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖)
          ≤ b / (‖z‖ * (c₁ * ‖u‖ ^ α)) := by gcongr
        _ = (b / c₁) * ‖z - 1‖ ^ (-α) * ‖z‖ ^ (α - 1) := by
            rw [hun, Real.div_rpow hz1n.le hzn.le, Real.rpow_neg hz1n.le,
              Real.rpow_sub hzn, Real.rpow_one]
            field_simp [hc₁.ne', hzn.ne', (Real.rpow_pos_of_pos hz1n α).ne']
        _ ≤ (b * 2 ^ α / c₁) * ‖z‖ ^ (α - 1) := by
            have hpow : ‖z - 1‖ ^ (-α) ≤ 2 ^ α := by
              rw [Real.rpow_neg hz1n.le]
              have hle' : (2 : ℝ)⁻¹ ^ α ≤ ‖z - 1‖ ^ α :=
                Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
              rw [Real.inv_rpow zero_le_two] at hle'
              exact (inv_le_comm₀ (Real.rpow_pos_of_pos hz1n α)
                (Real.rpow_pos_of_pos zero_lt_two α)).mpr hle'
            have hmul : (b / c₁) * ‖z - 1‖ ^ (-α) ≤ b * 2 ^ α / c₁ := by
              calc (b / c₁) * ‖z - 1‖ ^ (-α) ≤ (b / c₁) * 2 ^ α := by gcongr
                _ = b * 2 ^ α / c₁ := by ring
            exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hzn.le _)
    have hC1 : 2 / c₁ ≤ C := le_max_left _ _
    have hC2 : b * 2 ^ α / c₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc ‖stieltjesKernel α b z‖
        ≤ 2 / c₁ + (b * 2 ^ α / c₁) * ‖z‖ ^ (α - 1) := hsplit.trans (add_le_add hterm1 hterm2)
      _ ≤ C * 1 + C * ‖z‖ ^ (α - 1) := by
          rw [mul_one]
          exact add_le_add hC1 (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hzn.le _))
      _ ≤ C * (1 + ‖z‖ ^ (α - 1) + ‖z - 1‖ ^ (α - 1)) := by
          nlinarith [Real.rpow_nonneg hz1n.le (α - 1)]
  · have hz_half : (1 / 2 : ℝ) ≤ ‖z‖ := by
      have htri : (1 : ℝ) ≤ ‖z‖ + ‖z - 1‖ := by simpa using norm_sub_le z (z - 1)
      linarith
    have hterm1 : ‖u‖ ^ (α - 1) / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖) ≤
        (2 ^ α / (c₁ * b)) * ‖z - 1‖ ^ (α - 1) := by
      calc ‖u‖ ^ (α - 1) / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖)
          ≤ ‖u‖ ^ (α - 1) / (‖z‖ * (c₁ * b)) := by gcongr
        _ = (1 / (c₁ * b)) * ‖z‖ ^ (-α) * ‖z - 1‖ ^ (α - 1) := by
            rw [hun, Real.div_rpow hz1n.le hzn.le, Real.rpow_sub hzn, Real.rpow_one,
              Real.rpow_neg hzn.le]
            field_simp [hc₁.ne', hb.ne', hzn.ne', (Real.rpow_pos_of_pos hzn α).ne']
        _ ≤ (2 ^ α / (c₁ * b)) * ‖z - 1‖ ^ (α - 1) := by
            have hpow : ‖z‖ ^ (-α) ≤ 2 ^ α := by
              rw [Real.rpow_neg hzn.le]
              have hle' : (2 : ℝ)⁻¹ ^ α ≤ ‖z‖ ^ α :=
                Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
              rw [Real.inv_rpow zero_le_two] at hle'
              exact (inv_le_comm₀ (Real.rpow_pos_of_pos hzn α)
                (Real.rpow_pos_of_pos zero_lt_two α)).mpr hle'
            have hmul : (1 / (c₁ * b)) * ‖z‖ ^ (-α) ≤ 2 ^ α / (c₁ * b) := by
              calc (1 / (c₁ * b)) * ‖z‖ ^ (-α) ≤ (1 / (c₁ * b)) * 2 ^ α := by gcongr
                _ = 2 ^ α / (c₁ * b) := by ring
            exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hz1n.le _)
    have hterm2 : b / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖) ≤ 2 / c₁ := by
      calc b / (‖z‖ * ‖u ^ (α : ℂ) + (b : ℂ)‖)
          ≤ b / (‖z‖ * (c₁ * b)) := by gcongr
        _ = 1 / (c₁ * ‖z‖) := by field_simp [hb.ne', hc₁.ne', hzn.ne']
        _ ≤ 2 / c₁ := by rw [div_le_div_iff₀ (mul_pos hc₁ hzn) hc₁]; nlinarith
    have hC1 : 2 / c₁ ≤ C := le_max_left _ _
    have hC3 : 2 ^ α / (c₁ * b) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc ‖stieltjesKernel α b z‖
        ≤ (2 ^ α / (c₁ * b)) * ‖z - 1‖ ^ (α - 1) + 2 / c₁ :=
          hsplit.trans (add_le_add hterm1 hterm2)
      _ ≤ C * ‖z - 1‖ ^ (α - 1) + C * 1 := by
          rw [mul_one]
          exact add_le_add (mul_le_mul_of_nonneg_right hC3 (Real.rpow_nonneg hz1n.le _)) hC1
      _ ≤ C * (1 + ‖z‖ ^ (α - 1) + ‖z - 1‖ ^ (α - 1)) := by
          nlinarith [Real.rpow_nonneg hzn.le (α - 1)]

private lemma norm_stieltjesKernel_large {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 2 ≤ ‖z‖ → ‖stieltjesKernel α b z‖ ≤ C / ‖z‖ := by
  set c₁ : ℝ := √((1 + Real.cos (Real.pi * α)) / 2)
  have hc₁ : 0 < c₁ := Real.sqrt_pos.mpr (by linarith [cos_pi_mul_gt_neg_one hα0 hα1])
  refine ⟨((1 / 2 : ℝ) ^ (α - 1) + b) / (c₁ * b), by positivity, fun z hz ↦ ?_⟩
  have hzn : 0 < ‖z‖ := by linarith
  have hz_not : z ∉ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 1 := by
    rintro ⟨x, hx, rfl⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1] at hz
    linarith [hx.2]
  set u : ℂ := (z - 1) / z
  have hu : u ∈ Complex.slitPlane := sub_one_div_mem_slitPlane hz_not
  have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
  have hu_ge : (1 / 2 : ℝ) ≤ ‖u‖ := by
    rw [norm_div]
    have htri : ‖z‖ - 1 ≤ ‖z - 1‖ := by simpa using norm_sub_norm_le z 1
    rw [div_le_div_iff₀ two_pos hzn]; linarith
  have hden_ge : c₁ * b ≤ ‖u ^ (α : ℂ) + (b : ℂ)‖ := by
    have hden_sq := cpow_add_pos_norm_sq_ge hu hα0 hα1 hb
    have h1 : (c₁ * b) ^ 2 ≤ ‖u ^ (α : ℂ) + (b : ℂ)‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [cos_pi_mul_gt_neg_one hα0 hα1])]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg u) _))
        (by linarith [cos_pi_mul_gt_neg_one hα0 hα1])).trans hden_sq
    exact le_of_sq_le_sq h1 (norm_nonneg _)
  have hnum_le : ‖u ^ ((α - 1 : ℝ) : ℂ) + (b : ℂ)‖ ≤ (1 / 2 : ℝ) ^ (α - 1) + b := by
    have hpow_le : ‖u‖ ^ (α - 1) ≤ (1 / 2 : ℝ) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge (by linarith)
    calc ‖u ^ ((α - 1 : ℝ) : ℂ) + (b : ℂ)‖
        ≤ ‖u ^ ((α - 1 : ℝ) : ℂ)‖ + ‖(b : ℂ)‖ := norm_add_le _ _
      _ = ‖u‖ ^ (α - 1) + b := by
          simp [Complex.norm_cpow_of_ne_zero hu0, Real.norm_of_nonneg hb.le]
      _ ≤ (1 / 2 : ℝ) ^ (α - 1) + b := by linarith
  dsimp only [stieltjesKernel]
  rw [norm_mul, norm_div, norm_one, norm_div]
  calc 1 / ‖z‖ * (‖u ^ ((α - 1 : ℝ) : ℂ) + (b : ℂ)‖ / ‖u ^ (α : ℂ) + (b : ℂ)‖)
      ≤ 1 / ‖z‖ * (((1 / 2 : ℝ) ^ (α - 1) + b) / (c₁ * b)) := by gcongr
    _ = ((1 / 2 : ℝ) ^ (α - 1) + b) / (c₁ * b) / ‖z‖ := by ring

private lemma stieltjesKernel_conj {α b : ℝ} {z : ℂ}
    (hz : z ∉ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 1) :
    stieltjesKernel α b (conj z) = conj (stieltjesKernel α b z) := by
  have hu : (z - 1) / z ∈ Complex.slitPlane := sub_one_div_mem_slitPlane hz
  have harg_ne : ((z - 1) / z).arg ≠ Real.pi := arg_ne_pi_of_mem_slitPlane hu
  have hcpow : ∀ r : ℝ, ((conj z - 1) / conj z) ^ (r : ℂ) =
      conj (((z - 1) / z) ^ (r : ℂ)) := fun r ↦ by
    have hconj_div : (conj z - 1) / conj z = conj ((z - 1) / z) := by simp
    rw [hconj_div]
    have h := Complex.cpow_conj ((z - 1) / z) (r : ℂ) harg_ne
    simp only [Complex.conj_ofReal] at h
    have h' := congrArg (starRingEnd ℂ) h
    simpa using h'.symm
  dsimp only [stieltjesKernel]
  rw [hcpow (α - 1), hcpow α]
  simp

private lemma tendsto_stieltjesKernel_im {α b x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε : ℝ ↦ (stieltjesKernel α b ((x : ℂ) + (ε : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 (-Real.pi * generalizedArcsinePDFReal α b x)) := by
  let r : ℝ := (1 - x) / x
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hx.2) hx.1
  let ω : ℂ := Complex.exp ((Real.pi * α : ℝ) * I)
  let u : ℝ → ℂ := fun ε ↦ ((x : ℂ) + (ε : ℂ) * I - 1) / ((x : ℂ) + (ε : ℂ) * I)
  have hz_t : Tendsto (fun ε : ℝ ↦ (x : ℂ) + (ε : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * I) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const I
    simpa using tendsto_const_nhds.add h1
  have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝 (-(r : ℂ))) := by
    have hdiv := (hz_t.sub (tendsto_const_nhds (x := (1 : ℂ)))).div hz_t
      (Complex.ofReal_ne_zero.mpr hx.1.ne')
    have hlim : ((x : ℂ) - 1) / (x : ℂ) = -(r : ℂ) := by
      push_cast [r]
      field_simp [Complex.ofReal_ne_zero.mpr hx.1.ne']
      ring
    rw [hlim] at hdiv
    exact hdiv
  have hu_im_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (u ε).im := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    set z : ℂ := (x : ℂ) + (ε : ℂ) * I
    have hz_ne : z ≠ 0 := fun h ↦ hε.ne' (by simpa [z] using congrArg Complex.im h)
    have hnsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
    have him_eq : (u ε).im = ε / Complex.normSq z := by
      have h1 : u ε = 1 - z⁻¹ := by dsimp only [u, z]; rw [sub_div, div_self hz_ne, one_div]
      rw [h1, Complex.sub_im, Complex.one_im, zero_sub, Complex.inv_im]
      have hzim : z.im = ε := by simp [z]
      rw [hzim]; ring
    rw [him_eq]
    exact div_pos hε hnsq
  have hnorm_t : Tendsto (fun ε : ℝ ↦ ‖u ε‖) (𝓝[>] 0) (𝓝 r) := by
    have h := (continuous_norm.tendsto _).comp hu_tendsto
    have hlim : ‖(-(r : ℂ))‖ = r := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    rw [hlim] at h
    exact h
  have harg_tendsto : Tendsto (fun ε : ℝ ↦ (u ε).arg) (𝓝[>] 0) (𝓝 Real.pi) := by
    have hre_t : Tendsto (fun ε : ℝ ↦ (u ε).re) (𝓝[>] 0) (𝓝 (-r)) := by
      have h := (Complex.continuous_re.tendsto _).comp hu_tendsto
      simpa only [Function.comp_def, Complex.neg_re, Complex.ofReal_re] using h
    have hq_t : Tendsto (fun ε : ℝ ↦ (u ε).re / ‖u ε‖) (𝓝[>] 0) (𝓝 (-1)) := by
      have h := hre_t.div hnorm_t hr_pos.ne'
      have hlim : -r / r = -1 := by rw [neg_div, div_self hr_pos.ne']
      rw [hlim] at h
      exact h
    have harccos : Tendsto (fun ε : ℝ ↦ Real.arccos ((u ε).re / ‖u ε‖)) (𝓝[>] 0) (𝓝 Real.pi) := by
      have h := (Real.continuous_arccos.tendsto (-1)).comp hq_t
      rw [Real.arccos_neg_one] at h
      exact h
    refine harccos.congr' ?_
    filter_upwards [hu_im_pos] with ε him
    have hu0 : u ε ≠ 0 := fun h ↦ by simp [h] at him
    exact (Complex.arg_of_im_nonneg_of_ne_zero him.le hu0).symm
  have hcpow_tendsto : ∀ s : ℝ, Tendsto (fun ε : ℝ ↦ (u ε) ^ (s : ℂ))
      (𝓝[>] 0) (𝓝 (((r ^ s : ℝ) : ℂ) * Complex.exp ((Real.pi * s : ℝ) * I))) := by
    intro s
    have hpow_t : Tendsto (fun ε : ℝ ↦
        ((‖u ε‖ ^ s : ℝ) : ℂ) * Complex.exp ((((u ε).arg * s : ℝ) : ℂ) * I))
        (𝓝[>] 0) (𝓝 (((r ^ s : ℝ) : ℂ) * Complex.exp ((Real.pi * s : ℝ) * I))) := by
      refine ((Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuousAt_rpow_const r s (Or.inl hr_pos.ne')).tendsto.comp hnorm_t)).mul ?_
      exact (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp (harg_tendsto.mul_const s)).mul_const I)
    refine hpow_t.congr' ?_
    filter_upwards [hu_im_pos] with ε him
    have hu0 : u ε ≠ 0 := fun h ↦ by simp [h] at him
    rw [Complex.cpow_def_of_ne_zero hu0, Complex.log,
      show (Real.log ‖u ε‖ + (u ε).arg * I) * (s : ℂ) =
        ((Real.log ‖u ε‖ * s : ℝ) : ℂ) + (((u ε).arg * s : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos (norm_pos_iff.mpr hu0)]
  have hden_lim_ne : ((r ^ α : ℝ) : ℂ) * ω + (b : ℂ) ≠ 0 := by
    intro h0
    have him0 := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im, ω, Complex.exp_ofReal_mul_I_im] at him0
    have hsin : 0 < Real.sin (Real.pi * α) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
    exact (mul_pos (Real.rpow_pos_of_pos hr_pos α) hsin).ne' him0
  have hF_tendsto : Tendsto (fun ε : ℝ ↦ stieltjesKernel α b ((x : ℂ) + (ε : ℂ) * I))
      (𝓝[>] 0) (𝓝 ((1 / (x : ℂ)) *
        ((((r ^ (α - 1) : ℝ) : ℂ) * Complex.exp ((Real.pi * (α - 1) : ℝ) * I) + (b : ℂ)) /
          (((r ^ α : ℝ) : ℂ) * ω + (b : ℂ))))) :=
    (tendsto_const_nhds.div hz_t (Complex.ofReal_ne_zero.mpr hx.1.ne')).mul
      (((hcpow_tendsto (α - 1)).add tendsto_const_nhds).div
        ((hcpow_tendsto α).add tendsto_const_nhds) hden_lim_ne)
  have him_tendsto : Tendsto (fun ε : ℝ ↦ (stieltjesKernel α b ((x : ℂ) + (ε : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 (((1 / (x : ℂ)) *
        ((((r ^ (α - 1) : ℝ) : ℂ) * Complex.exp ((Real.pi * (α - 1) : ℝ) * I) + (b : ℂ)) /
          (((r ^ α : ℝ) : ℂ) * ω + (b : ℂ)))).im)) :=
    (Complex.continuous_im.tendsto _).comp hF_tendsto
  suffices hlim_eq : ((1 / (x : ℂ)) *
        ((((r ^ (α - 1) : ℝ) : ℂ) * Complex.exp ((Real.pi * (α - 1) : ℝ) * I) + (b : ℂ)) /
          (((r ^ α : ℝ) : ℂ) * ω + (b : ℂ)))).im =
      -Real.pi * generalizedArcsinePDFReal α b x by
    rwa [hlim_eq] at him_tendsto
  have hexp_sub : Complex.exp ((Real.pi * (α - 1) : ℝ) * I) = -ω := by
    have h1 : ((Real.pi * (α - 1) : ℝ) : ℂ) * I =
        ((Real.pi * α : ℝ) : ℂ) * I - (Real.pi : ℂ) * I := by push_cast; ring
    rw [h1, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [hexp_sub]
  have h1 : ((1 / (x : ℂ)) *
      ((((r ^ (α - 1) : ℝ) : ℂ) * (-ω) + (b : ℂ)) / (((r ^ α : ℝ) : ℂ) * ω + (b : ℂ)))).im =
      (1 / x) * (((((r ^ (α - 1) : ℝ) : ℂ) * (-ω) + (b : ℂ)) /
        (((r ^ α : ℝ) : ℂ) * ω + (b : ℂ))).im) := by
    rw [show (1 / (x : ℂ)) = ((1 / x : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
  rw [h1, Complex.div_im]
  have hω_re : ω.re = Real.cos (Real.pi * α) := Complex.exp_ofReal_mul_I_re _
  have hω_im : ω.im = Real.sin (Real.pi * α) := Complex.exp_ofReal_mul_I_im _
  have hnsq : Complex.normSq (((r ^ α : ℝ) : ℂ) * ω + (b : ℂ)) =
      r ^ (2 * α) + 2 * b * r ^ α * Real.cos (Real.pi * α) + b ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero, Complex.add_im, Complex.mul_im, hω_re, hω_im]
    rw [show r ^ (2 * α) = (r ^ α) ^ 2 by rw [mul_comm 2 α, Real.rpow_mul hr_pos.le, Real.rpow_two]]
    linear_combination (r ^ α) ^ 2 * Real.cos_sq_add_sin_sq (Real.pi * α)
  have hnum_im :
      ((((r ^ (α - 1) : ℝ) : ℂ) * (-ω) + (b : ℂ)).im * (((r ^ α : ℝ) : ℂ) * ω + (b : ℂ)).re -
        (((r ^ (α - 1) : ℝ) : ℂ) * (-ω) + (b : ℂ)).re * (((r ^ α : ℝ) : ℂ) * ω + (b : ℂ)).im) =
      -(b * Real.sin (Real.pi * α) * r ^ (α - 1) * (1 + r)) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im, Complex.neg_im, hω_re, hω_im]
    have hrr : r ^ α = r ^ (α - 1) * r := by
      rw [← Real.rpow_add_one hr_pos.ne']; ring_nf
    rw [hrr]; ring
  rw [hnsq, ← sub_div, hnum_im, generalizedArcsinePDFReal_of_mem hα0 hα1 hb hx]
  have h1r : 1 + r = 1 / x := by dsimp only [r]; field_simp [hx.1.ne']; ring
  rw [h1r]
  have hx1_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hden_scale :
      (r ^ (2 * α) + 2 * b * r ^ α * Real.cos (Real.pi * α) + b ^ 2) * x ^ (2 * α) =
      b ^ 2 * x ^ (2 * α) + 2 * b * x ^ α * (1 - x) ^ α * Real.cos (Real.pi * α) +
        (1 - x) ^ (2 * α) := by
    dsimp only [r]
    rw [Real.div_rpow hx1_pos.le hx.1.le, Real.div_rpow hx1_pos.le hx.1.le]
    have hx2 : x ^ (2 * α) = x ^ α * x ^ α := by rw [← Real.rpow_add hx.1, two_mul]
    rw [hx2]
    field_simp [(Real.rpow_pos_of_pos hx.1 α).ne']
    ring
  have hnum_scale :
      (1 / x) * (-(b * Real.sin (Real.pi * α) * r ^ (α - 1) * (1 / x))) * x ^ (2 * α) =
      -(b * Real.sin (Real.pi * α) * (x ^ (α - 1) * (1 - x) ^ (α - 1))) := by
    dsimp only [r]
    rw [Real.div_rpow hx1_pos.le hx.1.le]
    have hx_exp : x ^ (2 * α) / (x * x * x ^ (α - 1)) = x ^ (α - 1) := by
      have hxx : x * x * x ^ (α - 1) = x ^ (α + 1) := by
        calc x * x * x ^ (α - 1) = x ^ (1 : ℝ) * x ^ (1 : ℝ) * x ^ (α - 1) := by
              rw [Real.rpow_one]
          _ = x ^ (1 + 1 + (α - 1)) := by rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]
          _ = x ^ (α + 1) := by ring_nf
      rw [hxx, ← Real.rpow_sub hx.1]; ring_nf
    calc (1 / x) * (-(b * Real.sin (Real.pi * α) * ((1 - x) ^ (α - 1) / x ^ (α - 1)) * (1 / x))) *
          x ^ (2 * α)
        = -(b * Real.sin (Real.pi * α) * (1 - x) ^ (α - 1) *
            (x ^ (2 * α) / (x * x * x ^ (α - 1)))) := by ring
      _ = -(b * Real.sin (Real.pi * α) * (x ^ (α - 1) * (1 - x) ^ (α - 1))) := by
          rw [hx_exp]; ring
  have hden1_ne : r ^ (2 * α) + 2 * b * r ^ α * Real.cos (Real.pi * α) + b ^ 2 ≠ 0 := by
    intro h0; rw [h0] at hnsq; exact hden_lim_ne (Complex.normSq_eq_zero.mp hnsq)
  have hx2α_ne : x ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hx.1 (2 * α)).ne'
  have hlhs_scale : (1 / x) * (-(b * Real.sin (Real.pi * α) * r ^ (α - 1) * (1 / x)) /
      (r ^ (2 * α) + 2 * b * r ^ α * Real.cos (Real.pi * α) + b ^ 2)) =
      ((1 / x) * (-(b * Real.sin (Real.pi * α) * r ^ (α - 1) * (1 / x))) * x ^ (2 * α)) /
      ((r ^ (2 * α) + 2 * b * r ^ α * Real.cos (Real.pi * α) + b ^ 2) * x ^ (2 * α)) := by
    rw [← mul_div_assoc, ← mul_div_mul_right _ _ hx2α_ne]
  rw [hlhs_scale, hnum_scale, hden_scale]
  field_simp [Real.pi_pos.ne']

private def rectBoundaryIntegral (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * I)) -
    (∫ x in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * I)) +
    I * (∫ y in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * I)) -
    I * (∫ y in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * I))

private lemma rectBoundaryIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (h : DifferentiableOn ℂ f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂)) :
    rectBoundaryIntegral f x₁ x₂ y₁ y₂ = 0 := by
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((x₁ : ℂ) + (y₁ : ℂ) * I) ((x₂ : ℂ) + (y₂ : ℂ) * I) (by simpa using h)
  simpa [rectBoundaryIntegral] using h0

private lemma rectBoundaryIntegral_split_x {f : ℂ → ℂ} {x₁ x₂ x₃ y₁ y₂ : ℝ}
    (h12_bot : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y₁ : ℂ) * I)) volume x₁ x₂)
    (h23_bot : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y₁ : ℂ) * I)) volume x₂ x₃)
    (h12_top : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y₂ : ℂ) * I)) volume x₁ x₂)
    (h23_top : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y₂ : ℂ) * I)) volume x₂ x₃) :
    rectBoundaryIntegral f x₁ x₃ y₁ y₂ =
      rectBoundaryIntegral f x₁ x₂ y₁ y₂ + rectBoundaryIntegral f x₂ x₃ y₁ y₂ := by
  dsimp only [rectBoundaryIntegral]
  rw [← intervalIntegral.integral_add_adjacent_intervals h12_bot h23_bot,
    ← intervalIntegral.integral_add_adjacent_intervals h12_top h23_top]
  ring

private lemma rectBoundaryIntegral_split_y {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ y₃ : ℝ}
    (h12_r : IntervalIntegrable (fun y : ℝ ↦ f ((x₂ : ℂ) + (y : ℂ) * I)) volume y₁ y₂)
    (h23_r : IntervalIntegrable (fun y : ℝ ↦ f ((x₂ : ℂ) + (y : ℂ) * I)) volume y₂ y₃)
    (h12_l : IntervalIntegrable (fun y : ℝ ↦ f ((x₁ : ℂ) + (y : ℂ) * I)) volume y₁ y₂)
    (h23_l : IntervalIntegrable (fun y : ℝ ↦ f ((x₁ : ℂ) + (y : ℂ) * I)) volume y₂ y₃) :
    rectBoundaryIntegral f x₁ x₂ y₁ y₃ =
      rectBoundaryIntegral f x₁ x₂ y₁ y₂ + rectBoundaryIntegral f x₁ x₂ y₂ y₃ := by
  dsimp only [rectBoundaryIntegral]
  rw [← intervalIntegral.integral_add_adjacent_intervals h12_r h23_r,
    ← intervalIntegral.integral_add_adjacent_intervals h12_l h23_l]
  ring

private lemma rectBoundaryIntegral_inv_sub (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    rectBoundaryIntegral (fun z : ℂ ↦ (z - (w : ℂ))⁻¹) (w - ε) (w + ε) (-ε) ε =
      2 * (Real.pi : ℂ) * I := by
  have hshift : ∀ c : ℂ,
      ∫ t in (w - ε)..(w + ε), (((t : ℂ) + c) - (w : ℂ))⁻¹ =
        ∫ u in (-ε)..ε, ((u : ℂ) + c)⁻¹ := fun c ↦ by
    have := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ ↦ ((u : ℂ) + c)⁻¹) (a := w - ε) (b := w + ε) w
    convert this using 1
    · congr 1; ext t; push_cast; ring_nf
    · congr 1 <;> ring
  have hreal_odd : ∫ u in (-ε)..ε, u / (u ^ 2 + ε ^ 2) = 0 := by
    have hderiv : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (t ^ 2 + ε ^ 2))
        (u / (u ^ 2 + ε ^ 2)) u := fun u ↦ by
      have h1 := ((hasDerivAt_pow 2 u).add_const (ε ^ 2)).log (by positivity)
      refine (h1.const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
    have hcont : Continuous (fun u : ℝ ↦ u / (u ^ 2 + ε ^ 2)) :=
      continuous_id.div ((continuous_pow 2).add continuous_const) (fun _ ↦ by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
      (hcont.intervalIntegrable _ _)]
    simp
  have hreal_even : ∫ u in (-ε)..ε, ε / (u ^ 2 + ε ^ 2) = Real.pi / 2 := by
    have hderiv : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ Real.arctan (t / ε))
        (ε / (u ^ 2 + ε ^ 2)) u := fun u ↦ by
      refine (((hasDerivAt_id u).div_const ε).arctan).congr_deriv ?_
      dsimp only [id]
      field_simp [hε.ne']; ring
    have hcont : Continuous (fun u : ℝ ↦ ε / (u ^ 2 + ε ^ 2)) :=
      continuous_const.div ((continuous_pow 2).add continuous_const) (fun _ ↦ by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
      (hcont.intervalIntegrable _ _),
      div_self hε.ne', neg_div, div_self hε.ne', Real.arctan_neg, Real.arctan_one]
    ring
  have hinv_lin : ∀ a b : ℝ → ℝ, Continuous a → Continuous b →
      (∀ t, a t ^ 2 + b t ^ 2 = t ^ 2 + ε ^ 2) →
      ∫ t in (-ε)..ε, ((a t : ℂ) + (b t : ℂ) * I)⁻¹ =
        ((∫ t in (-ε)..ε, a t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) -
          ((∫ t in (-ε)..ε, b t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * I := by
    intro a b ha hb hsq
    have heq : ∀ t : ℝ, ((a t : ℂ) + (b t : ℂ) * I)⁻¹ =
        ((a t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) - ((b t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * I := by
      intro t
      have hpos : 0 < t ^ 2 + ε ^ 2 := by positivity
      have hne : (a t : ℂ) + (b t : ℂ) * I ≠ 0 := by
        intro h0
        have ha0 : a t = 0 := by simpa using congrArg Complex.re h0
        have hb0 : b t = 0 := by simpa using congrArg Complex.im h0
        have := hsq t; rw [ha0, hb0] at this; linarith
      have hns : ((t ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      apply mul_right_cancel₀ hne
      rw [inv_mul_cancel₀ hne]
      have hsq_c : (a t : ℂ) ^ 2 + (b t : ℂ) ^ 2 = ((t ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast hsq t
      have hrhs : (((a t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) - ((b t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * I) *
          ((a t : ℂ) + (b t : ℂ) * I) =
          (((a t : ℂ) - (b t : ℂ) * I) * ((a t : ℂ) + (b t : ℂ) * I)) /
            ((t ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hrhs, eq_div_iff hns, one_mul]
      symm
      calc ((a t : ℂ) - (b t : ℂ) * I) * ((a t : ℂ) + (b t : ℂ) * I)
          = (a t : ℂ) ^ 2 - (b t : ℂ) ^ 2 * I ^ 2 := by ring
        _ = (a t : ℂ) ^ 2 + (b t : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        _ = ((t ^ 2 + ε ^ 2 : ℝ) : ℂ) := hsq_c
    simp_rw [heq]
    have hc1 : IntervalIntegrable (fun t : ℝ ↦ ((a t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ)) volume (-ε) ε :=
      (Complex.continuous_ofReal.comp
        (ha.div ((continuous_pow 2).add continuous_const)
          fun t ↦ (by positivity : (0 : ℝ) < t ^ 2 + ε ^ 2).ne')).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun t : ℝ ↦ ((b t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * I)
        volume (-ε) ε :=
      ((Complex.continuous_ofReal.comp
        (hb.div ((continuous_pow 2).add continuous_const)
          fun t ↦ (by positivity : (0 : ℝ) < t ^ 2 + ε ^ 2).ne')).mul
        continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hbot : ∫ u in (-ε)..ε, ((u : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹ = ((Real.pi / 2 : ℝ) : ℂ) * I := by
    rw [hinv_lin (fun t ↦ t) (fun _ ↦ -ε) continuous_id continuous_const (fun t ↦ by simp)]
    have hneg : ∫ t in (-ε)..ε, (-ε) / (t ^ 2 + ε ^ 2) = -(Real.pi / 2) := by
      simp_rw [neg_div]; rw [intervalIntegral.integral_neg, hreal_even]
    rw [hreal_odd, hneg]
    simp
  have htop : ∫ u in (-ε)..ε, ((u : ℂ) + (ε : ℂ) * I)⁻¹ = -(((Real.pi / 2 : ℝ) : ℂ) * I) := by
    rw [hinv_lin (fun t ↦ t) (fun _ ↦ ε) continuous_id continuous_const (fun _ ↦ rfl),
      hreal_odd, hreal_even]
    simp
  have hright : ∫ y in (-ε)..ε, ((ε : ℂ) + (y : ℂ) * I)⁻¹ = ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [hinv_lin (fun _ ↦ ε) (fun t ↦ t) continuous_const continuous_id
        (fun t ↦ by simp [add_comm]),
      hreal_even, hreal_odd]
    simp
  have hleft : ∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ = -((Real.pi / 2 : ℝ) : ℂ) := by
    rw [hinv_lin (fun _ ↦ -ε) (fun t ↦ t) continuous_const continuous_id
        (fun t ↦ by simp [add_comm])]
    have hneg : ∫ t in (-ε)..ε, (-ε) / (t ^ 2 + ε ^ 2) = -(Real.pi / 2) := by
      simp_rw [neg_div]; rw [intervalIntegral.integral_neg, hreal_even]
    rw [hneg, hreal_odd]
    simp
  dsimp only [rectBoundaryIntegral]
  rw [hshift (((-ε : ℝ) : ℂ) * I), hshift ((ε : ℂ) * I)]
  have hr_eq : (fun y : ℝ ↦ ((((w + ε : ℝ) : ℂ) + (y : ℂ) * I) - (w : ℂ))⁻¹) =
      fun y : ℝ ↦ ((ε : ℂ) + (y : ℂ) * I)⁻¹ := by ext y; push_cast; ring_nf
  have hl_eq : (fun y : ℝ ↦ ((((w - ε : ℝ) : ℂ) + (y : ℂ) * I) - (w : ℂ))⁻¹) =
      fun y : ℝ ↦ (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := by ext y; push_cast; ring_nf
  rw [hr_eq, hl_eq, hbot, htop, hright, hleft]
  push_cast; ring

private lemma rectBoundaryIntegral_residue {α b w ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (_hw : w < 0) (hε0 : 0 < ε) (hεw : ε < -w) :
    rectBoundaryIntegral (fun z : ℂ ↦ stieltjesKernel α b z / (z - (w : ℂ)))
      (w - ε) (w + ε) (-ε) ε = 2 * (Real.pi : ℂ) * I * stieltjesKernel α b (w : ℂ) := by
  let F : ℂ → ℂ := stieltjesKernel α b
  have hF_diff : ∀ z ∈ uIcc (w - ε) (w + ε) ×ℂ uIcc (-ε) ε, DifferentiableAt ℂ F z := by
    intro z hz
    refine differentiableAt_stieltjesKernel hα0 hα1 hb ?_
    rintro ⟨x, hx, rfl⟩
    have hre : x ∈ uIcc (w - ε) (w + ε) := by simpa using hz.1
    rw [Set.uIcc_of_le (by linarith)] at hre
    linarith [hx.1, hre.2]
  let q : ℂ → ℂ := fun z ↦
    if z = (w : ℂ) then deriv F (w : ℂ) else (F z - F (w : ℂ)) / (z - (w : ℂ))
  have hq_cont : ContinuousOn q (uIcc (w - ε) (w + ε) ×ℂ uIcc (-ε) ε) := by
    intro z hz
    by_cases hzw : z = (w : ℂ)
    · subst hzw
      have hd : HasDerivAt F (deriv F (w : ℂ)) (w : ℂ) := (hF_diff (w : ℂ) hz).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd
      have ht : ContinuousAt q (w : ℂ) := by
        rw [ContinuousAt, Metric.tendsto_nhds_nhds]
        have hd' := Metric.tendsto_nhdsWithin_nhds.mp hd
        intro δ hδ
        obtain ⟨r, hr, hball⟩ := hd' δ hδ
        refine ⟨r, hr, fun y hy ↦ ?_⟩
        by_cases hyw : y = (w : ℂ)
        · subst hyw; simp [hδ]
        · have hne : y - (w : ℂ) ≠ 0 := sub_ne_zero.mpr hyw
          have hdist : dist (y - (w : ℂ)) 0 < r := by simpa [Complex.dist_eq] using hy
          simpa [q, hyw, div_eq_inv_mul, smul_eq_mul] using hball hne hdist
      exact ht.continuousWithinAt
    · have hne : z - (w : ℂ) ≠ 0 := sub_ne_zero.mpr hzw
      have hloc : ContinuousAt (fun y : ℂ ↦ (F y - F (w : ℂ)) / (y - (w : ℂ))) z :=
        ((hF_diff z hz).continuousAt.sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) hne
      refine hloc.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [q, hzw])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzw)] with y hy
      simp [q, hy]
  have hq_diff : ∀ z ∈ (Ioo (min (w - ε) (w + ε)) (max (w - ε) (w + ε)) ×ℂ
      Ioo (min (-ε) ε) (max (-ε) ε)) \ {(w : ℂ)}, DifferentiableAt ℂ q z := by
    intro z hz
    have hzw : z ≠ (w : ℂ) := hz.2
    have hmem : z ∈ uIcc (w - ε) (w + ε) ×ℂ uIcc (-ε) ε :=
      ⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩
    have hd : DifferentiableAt ℂ (fun y : ℂ ↦ (F y - F (w : ℂ)) / (y - (w : ℂ))) z :=
      ((hF_diff z hmem).sub (differentiableAt_const _)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hzw)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hzw] with y hy
    simp [q, hy]
  have hq_zero : rectBoundaryIntegral q (w - ε) (w + ε) (-ε) ε = 0 := by
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable q
      (((w - ε : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * I) (((w + ε : ℝ) : ℂ) + (ε : ℂ) * I)
      {(w : ℂ)} (Set.countable_singleton _) (by simpa using hq_cont) (by simpa using hq_diff)
    simpa [rectBoundaryIntegral] using h0
  have hsplit : ∀ z : ℂ, z ≠ (w : ℂ) →
      F z / (z - (w : ℂ)) = q z + F (w : ℂ) * (z - (w : ℂ))⁻¹ := fun z hz ↦ by
    simp only [q, hz, ↓reduceIte]; ring
  have hcont_inv : ∀ y : ℝ, y ≠ 0 →
      Continuous (fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * I) - (w : ℂ))⁻¹) := fun y hy ↦
    ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀ fun _ h ↦
      hy (by simpa using congrArg Complex.im h)
  have hcont_inv_v : ∀ x : ℝ, x ≠ w →
      Continuous (fun y : ℝ ↦ (((x : ℂ) + (y : ℂ) * I) - (w : ℂ))⁻¹) := fun x hx ↦
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const).inv₀ fun _ h ↦ hx (by simpa [sub_eq_zero] using congrArg Complex.re h)
  have hq_int_h : ∀ y ∈ uIcc (-ε) ε,
      IntervalIntegrable (fun x : ℝ ↦ q ((x : ℂ) + (y : ℂ) * I)) volume (w - ε) (w + ε) :=
    fun y hy ↦ (hq_cont.comp
      (show Continuous (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) from
        Complex.continuous_ofReal.add continuous_const).continuousOn
      fun x hx ↦ ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have hq_int_v : ∀ x ∈ uIcc (w - ε) (w + ε),
      IntervalIntegrable (fun y : ℝ ↦ q ((x : ℂ) + (y : ℂ) * I)) volume (-ε) ε :=
    fun x hx ↦ (hq_cont.comp
      (show Continuous (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) from
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun y hy ↦ ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have hrect_eq : rectBoundaryIntegral (fun z : ℂ ↦ F z / (z - (w : ℂ))) (w - ε) (w + ε) (-ε) ε =
      rectBoundaryIntegral q (w - ε) (w + ε) (-ε) ε +
        F (w : ℂ) * rectBoundaryIntegral (fun z : ℂ ↦ (z - (w : ℂ))⁻¹) (w - ε) (w + ε) (-ε) ε := by
    have hside_h : ∀ y : ℝ, y ∈ uIcc (-ε) ε → y ≠ 0 →
        ∫ x in (w - ε)..(w + ε), F ((x : ℂ) + (y : ℂ) * I) / (((x : ℂ) + (y : ℂ) * I) - (w : ℂ)) =
          (∫ x in (w - ε)..(w + ε), q ((x : ℂ) + (y : ℂ) * I)) +
            F (w : ℂ) * ∫ x in (w - ε)..(w + ε), (((x : ℂ) + (y : ℂ) * I) - (w : ℂ))⁻¹ :=
      fun y hy hy0 ↦ by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hq_int_h y hy)
          (((hcont_inv y hy0).intervalIntegrable _ _).const_mul _)]
        refine intervalIntegral.integral_congr fun _ _ ↦ hsplit _ fun h ↦
          hy0 (by simpa using congrArg Complex.im h)
    have hside_v : ∀ x : ℝ, x ∈ uIcc (w - ε) (w + ε) → x ≠ w →
        ∫ y in (-ε)..ε, F ((x : ℂ) + (y : ℂ) * I) / (((x : ℂ) + (y : ℂ) * I) - (w : ℂ)) =
          (∫ y in (-ε)..ε, q ((x : ℂ) + (y : ℂ) * I)) +
            F (w : ℂ) * ∫ y in (-ε)..ε, (((x : ℂ) + (y : ℂ) * I) - (w : ℂ))⁻¹ :=
      fun x hx hxw ↦ by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hq_int_v x hx)
          (((hcont_inv_v x hxw).intervalIntegrable _ _).const_mul _)]
        refine intervalIntegral.integral_congr fun _ _ ↦ hsplit _ fun h ↦
          hxw (by simpa [sub_eq_zero] using congrArg Complex.re h)
    dsimp only [rectBoundaryIntegral]
    rw [hside_h (-ε) (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
          (by linarith),
      hside_h ε (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩) hε0.ne',
      hside_v (w + ε) (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩)
          (by linarith),
      hside_v (w - ε) (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
          (by linarith)]
    ring
  rw [hrect_eq, hq_zero, zero_add, rectBoundaryIntegral_inv_sub w hε0]
  ring

private lemma rectBoundaryIntegral_outer_eq_sum {α b w ε M : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (_hw : w < 0) (hε0 : 0 < ε) (hεw : 3 * ε < -w) (hM : max 2 (-2 * w + 2) < M) :
    let g : ℂ → ℂ := fun z ↦ stieltjesKernel α b z / (z - (w : ℂ))
    rectBoundaryIntegral g (-M) M (-M) M =
      rectBoundaryIntegral g (w - ε) (w + ε) (-ε) ε +
        rectBoundaryIntegral g (-ε) (1 + ε) (-ε) ε := by
  intro g
  have hg_diff : ∀ z : ℂ, z ≠ (w : ℂ) → z ∉ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 1 →
      DifferentiableAt ℂ g z := fun z hzw hz ↦
    (differentiableAt_stieltjesKernel hα0 hα1 hb hz).div
      (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hzw)
  have hzero : ∀ x₁ x₂ y₁ y₂ : ℝ,
      (∀ z ∈ uIcc x₁ x₂ ×ℂ uIcc y₁ y₂, z ≠ (w : ℂ) ∧ z ∉ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 1) →
      rectBoundaryIntegral g x₁ x₂ y₁ y₂ = 0 := fun x₁ x₂ y₁ y₂ hgood ↦
    rectBoundaryIntegral_eq_zero_of_differentiableOn fun z hz ↦
      (hg_diff z (hgood z hz).1 (hgood z hz).2).differentiableWithinAt
  have hint_h : ∀ y : ℝ, y ≠ 0 → ∀ a b' : ℝ,
      IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) volume a b' := fun y hy a b' ↦ by
    refine Continuous.intervalIntegrable ?_ a b'
    rw [continuous_iff_continuousAt]
    intro x
    have hgood : (x : ℂ) + (y : ℂ) * I ≠ (w : ℂ) ∧
        (x : ℂ) + (y : ℂ) * I ∉ (fun t : ℝ ↦ (t : ℂ)) '' Icc 0 1 := by
      refine ⟨fun h ↦ hy (by simpa using congrArg Complex.im h), ?_⟩
      rintro ⟨t, _, ht⟩; exact hy (by simpa using congrArg Complex.im ht.symm)
    have hlin : Continuous (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    exact ContinuousAt.comp (g := g) (hg_diff _ hgood.1 hgood.2).continuousAt hlin.continuousAt
  have hint_v : ∀ x : ℝ, x ≠ w → x ∉ Icc (0 : ℝ) 1 → ∀ a b' : ℝ,
      IntervalIntegrable (fun y : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) volume a b' :=
    fun x hxw hx a b' ↦ by
      refine Continuous.intervalIntegrable ?_ a b'
      rw [continuous_iff_continuousAt]
      intro y
      have hgood : (x : ℂ) + (y : ℂ) * I ≠ (w : ℂ) ∧
          (x : ℂ) + (y : ℂ) * I ∉ (fun t : ℝ ↦ (t : ℂ)) '' Icc 0 1 := by
        refine ⟨fun h ↦ hxw (by simpa using congrArg Complex.re h), ?_⟩
        rintro ⟨t, ht, hEq⟩
        exact hx ((by simpa using congrArg Complex.re hEq : t = x) ▸ ht)
      have hlin : Continuous (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ContinuousAt.comp (g := g) (hg_diff _ hgood.1 hgood.2).continuousAt hlin.continuousAt
  have hM2 : 2 < M := (le_max_left _ _).trans_lt hM
  have hMw : -2 * w + 2 < M := (le_max_right _ _).trans_lt hM
  have hbot : rectBoundaryIntegral g (-M) M (-M) (-ε) = 0 :=
    hzero (-M) M (-M) (-ε) fun z hz ↦ by
      have him : z.im ∈ Icc (-M) (-ε) := by
        simpa [Set.uIcc_of_le (by linarith : -M ≤ -ε)] using hz.2
      refine ⟨fun h ↦ by rw [h] at him; simp at him; linarith, ?_⟩
      rintro ⟨t, _, rfl⟩; simp at him; linarith
  have htop : rectBoundaryIntegral g (-M) M ε M = 0 :=
    hzero (-M) M ε M fun z hz ↦ by
      have him : z.im ∈ Icc ε M := by simpa [Set.uIcc_of_le (by linarith : ε ≤ M)] using hz.2
      refine ⟨fun h ↦ by rw [h] at him; simp at him; linarith, ?_⟩
      rintro ⟨t, _, rfl⟩; simp at him; linarith
  have hmid1 : rectBoundaryIntegral g (-M) (w - ε) (-ε) ε = 0 :=
    hzero (-M) (w - ε) (-ε) ε fun z hz ↦ by
      have hre : z.re ∈ Icc (-M) (w - ε) := by
        simpa [Set.uIcc_of_le (by linarith : -M ≤ w - ε)] using hz.1
      refine ⟨fun h ↦ by rw [h] at hre; simp at hre; linarith, ?_⟩
      rintro ⟨t, ht, rfl⟩; simp at hre; linarith [ht.1]
  have hmid3 : rectBoundaryIntegral g (w + ε) (-ε) (-ε) ε = 0 :=
    hzero (w + ε) (-ε) (-ε) ε fun z hz ↦ by
      have hre : z.re ∈ Icc (w + ε) (-ε) := by
        simpa [Set.uIcc_of_le (by linarith : w + ε ≤ -ε)] using hz.1
      refine ⟨fun h ↦ by rw [h] at hre; simp at hre; linarith, ?_⟩
      rintro ⟨t, ht, rfl⟩; simp at hre; linarith [ht.1]
  have hmid5 : rectBoundaryIntegral g (1 + ε) M (-ε) ε = 0 :=
    hzero (1 + ε) M (-ε) ε fun z hz ↦ by
      have hre : z.re ∈ Icc (1 + ε) M := by
        simpa [Set.uIcc_of_le (by linarith : 1 + ε ≤ M)] using hz.1
      refine ⟨fun h ↦ by rw [h] at hre; simp at hre; linarith, ?_⟩
      rintro ⟨t, ht, rfl⟩; simp at hre; linarith [ht.2]
  have hy1 := rectBoundaryIntegral_split_y (f := g) (x₁ := -M) (x₂ := M) (y₁ := -M) (y₂ := -ε)
    (y₃ := M) (hint_v M (by linarith) (by intro h; linarith [h.2]) _ _)
    (hint_v M (by linarith) (by intro h; linarith [h.2]) _ _)
    (hint_v (-M) (by linarith) (by intro h; linarith [h.1]) _ _)
    (hint_v (-M) (by linarith) (by intro h; linarith [h.1]) _ _)
  have hy2 := rectBoundaryIntegral_split_y (f := g) (x₁ := -M) (x₂ := M) (y₁ := -ε) (y₂ := ε)
    (y₃ := M) (hint_v M (by linarith) (by intro h; linarith [h.2]) _ _)
    (hint_v M (by linarith) (by intro h; linarith [h.2]) _ _)
    (hint_v (-M) (by linarith) (by intro h; linarith [h.1]) _ _)
    (hint_v (-M) (by linarith) (by intro h; linarith [h.1]) _ _)
  have hx1 := rectBoundaryIntegral_split_x (f := g) (x₁ := -M) (x₂ := w - ε) (x₃ := M)
    (y₁ := -ε) (y₂ := ε) (hint_h (-ε) (by linarith) _ _) (hint_h (-ε) (by linarith) _ _)
    (hint_h ε hε0.ne' _ _) (hint_h ε hε0.ne' _ _)
  have hx2 := rectBoundaryIntegral_split_x (f := g) (x₁ := w - ε) (x₂ := w + ε) (x₃ := M)
    (y₁ := -ε) (y₂ := ε) (hint_h (-ε) (by linarith) _ _) (hint_h (-ε) (by linarith) _ _)
    (hint_h ε hε0.ne' _ _) (hint_h ε hε0.ne' _ _)
  have hx3 := rectBoundaryIntegral_split_x (f := g) (x₁ := w + ε) (x₂ := -ε) (x₃ := M)
    (y₁ := -ε) (y₂ := ε) (hint_h (-ε) (by linarith) _ _) (hint_h (-ε) (by linarith) _ _)
    (hint_h ε hε0.ne' _ _) (hint_h ε hε0.ne' _ _)
  have hx4 := rectBoundaryIntegral_split_x (f := g) (x₁ := -ε) (x₂ := 1 + ε) (x₃ := M)
    (y₁ := -ε) (y₂ := ε) (hint_h (-ε) (by linarith) _ _) (hint_h (-ε) (by linarith) _ _)
    (hint_h ε hε0.ne' _ _) (hint_h ε hε0.ne' _ _)
  rw [hy1, hbot, zero_add, hy2, htop, add_zero, hx1, hmid1, zero_add, hx2, hx3, hmid3, zero_add,
    hx4, hmid5, add_zero]

private lemma rectBoundaryIntegral_cut_eq_neg_residue {α b w ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (hw : w < 0) (hε0 : 0 < ε) (hεw : 3 * ε < -w) :
    rectBoundaryIntegral (fun z : ℂ ↦ stieltjesKernel α b z / (z - (w : ℂ)))
      (-ε) (1 + ε) (-ε) ε = -(2 * (Real.pi : ℂ) * I * stieltjesKernel α b (w : ℂ)) := by
  let g : ℂ → ℂ := fun z ↦ stieltjesKernel α b z / (z - (w : ℂ))
  obtain ⟨C, hC, hlarge⟩ := norm_stieltjesKernel_large hα0 hα1 hb
  have houter_tendsto : Tendsto (fun M : ℝ ↦ rectBoundaryIntegral g (-M) M (-M) M) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun M : ℝ ↦ 16 * C / M) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (max 2 (2 * |w|))] with M hM
    have hM2 : 2 < M := (le_max_left _ _).trans_lt hM
    have hMw : 2 * |w| < M := (le_max_right _ _).trans_lt hM
    have hbd : ∀ z : ℂ, M ≤ ‖z‖ → ‖g z‖ ≤ 2 * C / M ^ 2 := fun z hz ↦ by
      have hz2 : 2 ≤ ‖z‖ := hM2.le.trans hz
      have hzw : M / 2 ≤ ‖z - (w : ℂ)‖ := by
        have htri := norm_sub_norm_le z (w : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at htri; linarith
      dsimp only [g]; rw [norm_div]
      calc ‖stieltjesKernel α b z‖ / ‖z - (w : ℂ)‖
          ≤ (C / ‖z‖) / (M / 2) := by gcongr; exact hlarge z hz2
        _ ≤ (C / M) / (M / 2) := by gcongr
        _ = 2 * C / M ^ 2 := by field_simp [(by linarith : M ≠ 0)]
    have hM0 : 0 ≤ M := by linarith
    have hside : ∀ f : ℝ → ℂ, (∀ t ∈ Icc (-M) M, ‖f t‖ ≤ 2 * C / M ^ 2) →
        ‖∫ t in (-M)..M, f t‖ ≤ 4 * C / M := fun f hf ↦ by
      calc ‖∫ t in (-M)..M, f t‖
          ≤ (2 * C / M ^ 2) * |M - (-M)| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
            rw [Set.uIoc_of_le (by linarith)] at ht; exact hf t ⟨ht.1.le, ht.2⟩
        _ = 4 * C / M := by
            rw [show M - (-M) = 2 * M by ring, abs_of_nonneg (by linarith)]
            field_simp [(by linarith : M ≠ 0)]; ring
    have hbot_le := hside (fun x ↦ g ((x : ℂ) + ((-M : ℝ) : ℂ) * I)) fun x _ ↦ hbd _ (by
      simpa [abs_of_nonneg hM0] using Complex.abs_im_le_norm ((x : ℂ) + ((-M : ℝ) : ℂ) * I))
    have htop_le := hside (fun x ↦ g ((x : ℂ) + (M : ℂ) * I)) fun x _ ↦ hbd _ (by
      simpa [abs_of_nonneg hM0] using Complex.abs_im_le_norm ((x : ℂ) + (M : ℂ) * I))
    have hr_le := hside (fun y ↦ g ((M : ℂ) + (y : ℂ) * I)) fun y _ ↦ hbd _ (by
      simpa [abs_of_nonneg hM0] using Complex.abs_re_le_norm ((M : ℂ) + (y : ℂ) * I))
    have hl_le := hside (fun y ↦ g (((-M : ℝ) : ℂ) + (y : ℂ) * I)) fun y _ ↦ hbd _ (by
      simpa [abs_of_nonneg hM0] using Complex.abs_re_le_norm (((-M : ℝ) : ℂ) + (y : ℂ) * I))
    dsimp only [rectBoundaryIntegral]
    set s1 : ℂ := ∫ x in (-M)..M, g ((x : ℂ) + ((-M : ℝ) : ℂ) * I)
    set s2 : ℂ := ∫ x in (-M)..M, g ((x : ℂ) + (M : ℂ) * I)
    set s3 : ℂ := I * ∫ y in (-M)..M, g ((M : ℂ) + (y : ℂ) * I)
    set s4 : ℂ := I * ∫ y in (-M)..M, g (((-M : ℝ) : ℂ) + (y : ℂ) * I)
    have ht1 : ‖s1 - s2 + s3 - s4‖ ≤ ‖s1 - s2 + s3‖ + ‖s4‖ := norm_sub_le _ _
    have ht2 : ‖s1 - s2 + s3‖ ≤ ‖s1 - s2‖ + ‖s3‖ := norm_add_le _ _
    have ht3 : ‖s1 - s2‖ ≤ ‖s1‖ + ‖s2‖ := norm_sub_le _ _
    have hs3 : ‖s3‖ ≤ 4 * C / M := by
      dsimp only [s3]; rw [norm_mul, Complex.norm_I, one_mul]; exact hr_le
    have hs4 : ‖s4‖ ≤ 4 * C / M := by
      dsimp only [s4]; rw [norm_mul, Complex.norm_I, one_mul]; exact hl_le
    have hsum16 : 4 * C / M + 4 * C / M + 4 * C / M + 4 * C / M = 16 * C / M := by ring
    linarith
  have hconst_tendsto : Tendsto (fun M : ℝ ↦ rectBoundaryIntegral g (-M) M (-M) M) atTop
      (𝓝 (2 * (Real.pi : ℂ) * I * stieltjesKernel α b (w : ℂ) +
        rectBoundaryIntegral g (-ε) (1 + ε) (-ε) ε)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max 2 (-2 * w + 2))] with M hM
    rw [rectBoundaryIntegral_outer_eq_sum hα0 hα1 hb hw hε0 hεw hM,
      rectBoundaryIntegral_residue hα0 hα1 hb hw hε0 (by linarith)]
  exact eq_neg_of_add_eq_zero_right (tendsto_nhds_unique hconst_tendsto houter_tendsto)

private lemma norm_stieltjesKernel_div_le {α b w C : ℝ} (hα1 : α < 1) (hC : 0 < C)
    (hbound : ∀ z : ℂ, z ∉ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 1 →
      ‖stieltjesKernel α b z‖ ≤ C * (1 + ‖z‖ ^ (α - 1) + ‖z - 1‖ ^ (α - 1)))
    {z : ℂ} (hz_not : z ∉ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 1)
    {r₀ r₁ d : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hd : 0 < d)
    (hz0 : r₀ ≤ ‖z‖) (hz1 : r₁ ≤ ‖z - 1‖) (hzw : d ≤ ‖z - (w : ℂ)‖) :
    ‖stieltjesKernel α b z / (z - (w : ℂ))‖ ≤
      (C / d) * (1 + r₀ ^ (α - 1) + r₁ ^ (α - 1)) := by
  have h1 : ‖z‖ ^ (α - 1) ≤ r₀ ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hr₀ hz0 (by linarith)
  have h2 : ‖z - 1‖ ^ (α - 1) ≤ r₁ ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hr₁ hz1 (by linarith)
  rw [norm_div]
  calc ‖stieltjesKernel α b z‖ / ‖z - (w : ℂ)‖
      ≤ (C * (1 + ‖z‖ ^ (α - 1) + ‖z - 1‖ ^ (α - 1))) / d := by
        gcongr; exact hbound z hz_not
    _ ≤ (C * (1 + r₀ ^ (α - 1) + r₁ ^ (α - 1))) / d := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hC.le) hd.le
    _ = (C / d) * (1 + r₀ ^ (α - 1) + r₁ ^ (α - 1)) := by ring

/-- **Stieltjes transform of Lamperti's generalized arcsine distribution**: for all $\alpha \in
(0, 1)$, $b > 0$, and $\ell \ge 0$,
$$
  \int_{\mathbb{R}} \frac{1}{1 + \ell x}\,d\Lambda_{\alpha, b}(x)
  = \frac{(1 + \ell)^{\alpha - 1} + b}{(1 + \ell)^\alpha + b}.
$$ -/
theorem integral_inv_one_add_mul_generalizedArcsineMeasure {α b l : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hl : 0 ≤ l) :
    ∫ x, (1 + l * x)⁻¹ ∂(generalizedArcsineMeasure α b) =
      ((1 + l) ^ (α - 1) + b) / ((1 + l) ^ α + b) := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · have hprob : IsProbabilityMeasure (generalizedArcsineMeasure α b) :=
      isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb
    have hden : (1 : ℝ) + b ≠ 0 := by linarith
    have huniv : (generalizedArcsineMeasure α b).real Set.univ = 1 := by
      rw [Measure.real, hprob.measure_univ, ENNReal.toReal_one]
    simp [huniv, div_self hden]
  set w : ℝ := -(l⁻¹)
  have hw : w < 0 := neg_lt_zero.mpr (inv_pos.mpr hl_pos)
  have hnw : 0 < -w := neg_pos.mpr hw
  let g : ℂ → ℂ := fun z ↦ stieltjesKernel α b z / (z - (w : ℂ))
  obtain ⟨C, hC, hbound⟩ := norm_stieltjesKernel_le hα0 hα1 hb
  have hFw : stieltjesKernel α b (w : ℂ) =
      ((-l : ℝ) : ℂ) * (((1 + l) ^ (α - 1) + b) / ((1 + l) ^ α + b) : ℝ) := by
    dsimp only [stieltjesKernel]
    have hq : ((w : ℂ) - 1) / (w : ℂ) = ((1 + l : ℝ) : ℂ) := by
      dsimp only [w]; push_cast; field_simp [hl_pos.ne']; ring
    have hinvw : 1 / (w : ℂ) = ((-l : ℝ) : ℂ) := by
      dsimp only [w]; push_cast; field_simp [hl_pos.ne']
    rw [hq, hinvw, ← Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ 1 + l),
      ← Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ 1 + l)]
    push_cast; ring
  have hcut_const : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      rectBoundaryIntegral g (-ε) (1 + ε) (-ε) ε =
        -(2 * (Real.pi : ℂ) * I * stieltjesKernel α b (w : ℂ)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (-w) / 4 by linarith)] with ε hε
    exact rectBoundaryIntegral_cut_eq_neg_residue hα0 hα1 hb hw hε.1 (by linarith [hε.2])
  have hsmall : ∀ K : ℝ, 0 ≤ K →
      Tendsto (fun ε : ℝ ↦ K * ε * (2 + ε ^ (α - 1))) (𝓝[>] 0) (𝓝 0) := fun K _ ↦ by
    have h1 : Tendsto (fun ε : ℝ ↦ 2 * K * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    have h2 : Tendsto (fun ε : ℝ ↦ K * ε ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα0.ne'] using tendsto_const_nhds.mul
        (((Real.continuous_rpow_const hα0.le).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    refine (by simpa using h1.add h2 : Tendsto (fun ε : ℝ ↦ 2 * K * ε + K * ε ^ α)
      (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpow : ε * ε ^ (α - 1) = ε ^ α := by
      calc ε * ε ^ (α - 1) = ε ^ (1 : ℝ) * ε ^ (α - 1) := by rw [Real.rpow_one]
        _ = ε ^ (1 + (α - 1)) := (Real.rpow_add hε _ _).symm
        _ = ε ^ α := by ring_nf
    calc 2 * K * ε + K * ε ^ α = 2 * K * ε + K * (ε * ε ^ (α - 1)) := by rw [hpow]
      _ = K * ε * (2 + ε ^ (α - 1)) := by ring
  have hvert_l : Tendsto (fun ε : ℝ ↦
      ∫ y in (-ε)..ε, g (((-ε : ℝ) : ℂ) + (y : ℂ) * I)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (hsmall (2 * C / (-w / 2)) (by positivity))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (-w) / 2 by linarith)] with ε hε
    calc ‖∫ y in (-ε)..ε, g (((-ε : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (C / (-w / 2) * (2 + ε ^ (α - 1))) * |ε - (-ε)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ ↦ ?_
          set z : ℂ := ((-ε : ℝ) : ℂ) + (y : ℂ) * I
          have h := norm_stieltjesKernel_div_le (w := w) (d := -w / 2) hα1 hC hbound (z := z)
            (by rintro ⟨t, ht, hEq⟩
                have : t = -ε := by simpa [z] using congrArg Complex.re hEq
                linarith [ht.1, hε.1])
            hε.1 zero_lt_one (by linarith)
            (by simpa [z, abs_of_pos hε.1] using Complex.abs_re_le_norm z)
            (by have := Complex.abs_re_le_norm (z - 1)
                have hre : (z - 1).re = -ε - 1 := by simp [z]
                rw [hre, abs_of_neg (by linarith [hε.1])] at this; linarith [hε.1])
            (by have := Complex.abs_re_le_norm (z - (w : ℂ))
                have hre : (z - (w : ℂ)).re = -ε - w := by simp [z]
                rw [hre, abs_of_pos (by linarith [hε.2])] at this; linarith [hε.2])
          simpa [g, Real.one_rpow,
            show (1 : ℝ) + ε ^ (α - 1) + 1 = 2 + ε ^ (α - 1) by ring] using h
      _ = 2 * C / (-w / 2) * ε * (2 + ε ^ (α - 1)) := by
          rw [show ε - (-ε) = 2 * ε by ring, abs_of_pos (by linarith [hε.1])]; ring
  have hvert_r : Tendsto (fun ε : ℝ ↦
      ∫ y in (-ε)..ε, g (((1 + ε : ℝ) : ℂ) + (y : ℂ) * I)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (hsmall (2 * C / (-w)) (by positivity))
    filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
    calc ‖∫ y in (-ε)..ε, g (((1 + ε : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (C / (-w) * (2 + ε ^ (α - 1))) * |ε - (-ε)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ ↦ ?_
          set z : ℂ := ((1 + ε : ℝ) : ℂ) + (y : ℂ) * I
          have h := norm_stieltjesKernel_div_le (w := w) (d := -w) hα1 hC hbound (z := z)
            (by rintro ⟨t, ht, hEq⟩
                have : t = 1 + ε := by simpa [z] using congrArg Complex.re hEq
                linarith [ht.2])
            zero_lt_one hε0 hnw
            (by have := Complex.abs_re_le_norm z
                have hre : z.re = 1 + ε := by simp [z]
                rw [hre, abs_of_pos (by linarith)] at this; linarith)
            (by have := Complex.abs_re_le_norm (z - 1)
                have hre : (z - 1).re = ε := by simp [z]
                rw [hre, abs_of_pos hε0] at this; exact this)
            (by have := Complex.abs_re_le_norm (z - (w : ℂ))
                have hre : (z - (w : ℂ)).re = 1 + ε - w := by simp [z]
                rw [hre, abs_of_pos (by linarith)] at this; linarith)
          simpa [g, Real.one_rpow,
            show (1 : ℝ) + 1 + ε ^ (α - 1) = 2 + ε ^ (α - 1) by ring] using h
      _ = 2 * C / (-w) * ε * (2 + ε ^ (α - 1)) := by
          rw [show ε - (-ε) = 2 * ε by ring, abs_of_pos (by linarith)]; ring
  have hover_l : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Tendsto (fun ε : ℝ ↦ ∫ x in (-ε)..0, g ((x : ℂ) + ((sgn * ε : ℝ) : ℂ) * I))
        (𝓝[>] 0) (𝓝 0) := by
    intro sgn hsgn
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (hsmall (C / (-w / 2)) (by positivity))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (-w) / 2 by linarith)] with ε hε
    calc ‖∫ x in (-ε)..0, g ((x : ℂ) + ((sgn * ε : ℝ) : ℂ) * I)‖
        ≤ (C / (-w / 2) * (2 + ε ^ (α - 1))) * |(0 : ℝ) - (-ε)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
          rw [Set.uIoc_of_le (by linarith [hε.1])] at hx
          set z : ℂ := (x : ℂ) + ((sgn * ε : ℝ) : ℂ) * I
          have h := norm_stieltjesKernel_div_le (w := w) (d := -w / 2) hα1 hC hbound (z := z)
            (by rintro ⟨t, _, hEq⟩
                have him0 : sgn * ε = 0 := by simpa [z] using congrArg Complex.im hEq.symm
                have h1 : |sgn * ε| = 0 := by rw [him0, abs_zero]
                rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hε.1] at h1; linarith [hε.1])
            hε.1 zero_lt_one (by linarith)
            (by have := Complex.abs_im_le_norm z
                have him : z.im = sgn * ε := by simp [z]
                rw [him, abs_mul, hsgn_abs, one_mul, abs_of_pos hε.1] at this; exact this)
            (by have := Complex.abs_re_le_norm (z - 1)
                have hre : (z - 1).re = x - 1 := by simp [z]
                rw [hre, abs_of_neg (by linarith [hx.2])] at this; linarith [hx.2])
            (by have := Complex.abs_re_le_norm (z - (w : ℂ))
                have hre : (z - (w : ℂ)).re = x - w := by simp [z]
                rw [hre, abs_of_pos (by linarith [hx.1, hε.2])] at this; linarith [hx.1, hε.2])
          simpa [g, Real.one_rpow,
            show (1 : ℝ) + ε ^ (α - 1) + 1 = 2 + ε ^ (α - 1) by ring] using h
      _ = C / (-w / 2) * ε * (2 + ε ^ (α - 1)) := by
          rw [sub_neg_eq_add, zero_add, abs_of_pos hε.1]; ring
  have hover_r : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Tendsto (fun ε : ℝ ↦ ∫ x in (1 : ℝ)..(1 + ε), g ((x : ℂ) + ((sgn * ε : ℝ) : ℂ) * I))
        (𝓝[>] 0) (𝓝 0) := by
    intro sgn hsgn
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (hsmall (C / (-w)) (by positivity))
    filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
    calc ‖∫ x in (1 : ℝ)..(1 + ε), g ((x : ℂ) + ((sgn * ε : ℝ) : ℂ) * I)‖
        ≤ (C / (-w) * (2 + ε ^ (α - 1))) * |(1 + ε) - 1| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
          rw [Set.uIoc_of_le (by linarith)] at hx
          set z : ℂ := (x : ℂ) + ((sgn * ε : ℝ) : ℂ) * I
          have h := norm_stieltjesKernel_div_le (w := w) (d := -w) hα1 hC hbound (z := z)
            (by rintro ⟨t, _, hEq⟩
                have him0 : sgn * ε = 0 := by simpa [z] using congrArg Complex.im hEq.symm
                have h1 : |sgn * ε| = 0 := by rw [him0, abs_zero]
                rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hε0] at h1; linarith)
            zero_lt_one hε0 hnw
            (by have := Complex.abs_re_le_norm z
                have hre : z.re = x := by simp [z]
                rw [hre, abs_of_pos (by linarith [hx.1])] at this; linarith [hx.1])
            (by have := Complex.abs_im_le_norm (z - 1)
                have him : (z - 1).im = sgn * ε := by simp [z]
                rw [him, abs_mul, hsgn_abs, one_mul, abs_of_pos hε0] at this; exact this)
            (by have := Complex.abs_re_le_norm (z - (w : ℂ))
                have hre : (z - (w : ℂ)).re = x - w := by simp [z]
                rw [hre, abs_of_pos (by linarith [hx.1])] at this; linarith [hx.1])
          simpa [g, Real.one_rpow,
            show (1 : ℝ) + 1 + ε ^ (α - 1) = 2 + ε ^ (α - 1) by ring] using h
      _ = C / (-w) * ε * (2 + ε ^ (α - 1)) := by
          rw [add_sub_cancel_left, abs_of_pos hε0]; ring
  have hg_cont : ∀ y : ℝ, y ≠ 0 → Continuous (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) := by
    intro y hy
    rw [continuous_iff_continuousAt]
    intro x
    have hz_not : (x : ℂ) + (y : ℂ) * I ∉ (fun t : ℝ ↦ (t : ℂ)) '' Icc 0 1 := by
      rintro ⟨t, _, hEq⟩; exact hy (by simpa using congrArg Complex.im hEq.symm)
    have hzw : (x : ℂ) + (y : ℂ) * I ≠ (w : ℂ) := fun h ↦
      hy (by simpa using congrArg Complex.im h)
    have hlin : Continuous (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hg_diff : DifferentiableAt ℂ g ((x : ℂ) + (y : ℂ) * I) :=
      (differentiableAt_stieltjesKernel hα0 hα1 hb hz_not).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hzw)
    exact ContinuousAt.comp (g := g) hg_diff.continuousAt hlin.continuousAt
  have hmain_tendsto : Tendsto (fun ε : ℝ ↦
      (∫ x in (0 : ℝ)..1, g ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)) -
        (∫ x in (0 : ℝ)..1, g ((x : ℂ) + (ε : ℂ) * I)))
      (𝓝[>] 0) (𝓝 (2 * (Real.pi : ℂ) * I *
        ((∫ x in Ioo (0 : ℝ) 1, generalizedArcsinePDFReal α b x / (x - w) : ℝ) : ℂ))) := by
    have hdom_int : IntegrableOn (fun x : ℝ ↦
        (2 * C / (-w)) * (1 + x ^ (α - 1) + (1 - x) ^ (α - 1))) (Ioo (0 : ℝ) 1) := by
      have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
        integrableOn_const (by simp)
      have h2 : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1)) (Ioo (0 : ℝ) 1) := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h3 : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (α - 1)) (Ioo (0 : ℝ) 1) := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        have hcomp := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
          (r := α - 1) (by linarith)).comp_sub_left 1
        simpa using hcomp.symm
      exact ((h1.add h2).add h3).const_mul _
    have hdct : Tendsto (fun ε : ℝ ↦
        ∫ x in Ioo (0 : ℝ) 1, (-2 * I * (((g ((x : ℂ) + (ε : ℂ) * I)).im : ℝ) : ℂ)))
        (𝓝[>] 0) (𝓝 (∫ x in Ioo (0 : ℝ) 1,
          (-2 * I * (((-Real.pi * generalizedArcsinePDFReal α b x / (x - w) : ℝ) : ℂ))))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x : ℝ ↦ (2 * C / (-w)) * (1 + x ^ (α - 1) + (1 - x) ^ (α - 1))) ?_ ?_ hdom_int ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (continuous_const.mul (Complex.continuous_ofReal.comp
          (Complex.continuous_im.comp (hg_cont ε hε.ne')))).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
        set z : ℂ := (x : ℂ) + (ε : ℂ) * I
        have hbg := norm_stieltjesKernel_div_le (w := w) (d := -w) hα1 hC hbound (z := z)
          (by rintro ⟨t, _, hEq⟩; exact hε.ne' (by simpa [z] using congrArg Complex.im hEq.symm))
          hx.1 (sub_pos.mpr hx.2) hnw
          (by simpa [z, abs_of_pos hx.1] using Complex.abs_re_le_norm z)
          (by have := Complex.abs_re_le_norm (z - 1)
              have hre : (z - 1).re = x - 1 := by simp [z]
              rw [hre, abs_of_neg (by linarith [hx.2])] at this; linarith [hx.2])
          (by have := Complex.abs_re_le_norm (z - (w : ℂ))
              have hre : (z - (w : ℂ)).re = x - w := by simp [z]
              rw [hre, abs_of_pos (by linarith [hx.1])] at this; linarith [hx.1])
        calc ‖-2 * I * (((g z).im : ℝ) : ℂ)‖
            = 2 * |(g z).im| := by
              rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 2 * ‖g z‖ := by gcongr; exact Complex.abs_im_le_norm (g z)
          _ ≤ 2 * ((C / (-w)) * (1 + x ^ (α - 1) + (1 - x) ^ (α - 1))) := by gcongr
          _ = (2 * C / (-w)) * (1 + x ^ (α - 1) + (1 - x) ^ (α - 1)) := by ring
      · refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
        have hF_im := tendsto_stieltjesKernel_im hα0 hα1 hb hx
        have hre_bd : ∀ᶠ ε : ℝ in 𝓝[>] 0,
            ‖stieltjesKernel α b ((x : ℂ) + (ε : ℂ) * I)‖ ≤
              C * (1 + x ^ (α - 1) + (1 - x) ^ (α - 1)) := by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          set z : ℂ := (x : ℂ) + (ε : ℂ) * I
          have hz_not : z ∉ (fun t : ℝ ↦ (t : ℂ)) '' Icc 0 1 := by
            rintro ⟨t, _, hEq⟩; exact hε.ne' (by simpa [z] using congrArg Complex.im hEq.symm)
          have hzn : x ≤ ‖z‖ := by simpa [z, abs_of_pos hx.1] using Complex.abs_re_le_norm z
          have hz1n : 1 - x ≤ ‖z - 1‖ := by
            have := Complex.abs_re_le_norm (z - 1)
            have hre : (z - 1).re = x - 1 := by simp [z]
            rw [hre, abs_of_neg (by linarith [hx.2])] at this; linarith
          have h1 : ‖z‖ ^ (α - 1) ≤ x ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos hx.1 hzn (by linarith)
          have h2 : ‖z - 1‖ ^ (α - 1) ≤ (1 - x) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hx.2) hz1n (by linarith)
          exact (hbound z hz_not).trans
            (mul_le_mul_of_nonneg_left (by linarith) hC.le)
        set M_x : ℝ := C * (1 + x ^ (α - 1) + (1 - x) ^ (α - 1))
        have hterm2 : Tendsto (fun ε : ℝ ↦
            (stieltjesKernel α b ((x : ℂ) + (ε : ℂ) * I)).re * ε / ((x - w) ^ 2 + ε ^ 2))
            (𝓝[>] 0) (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have htop0 : Tendsto (fun ε : ℝ ↦ M_x * ε / (x - w) ^ 2) (𝓝[>] 0) (𝓝 0) := by
            have h1 : Tendsto (fun ε : ℝ ↦ M_x * ε) (𝓝[>] 0) (𝓝 0) := by
              simpa using tendsto_const_nhds.mul
                ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
            simpa using h1.div_const ((x - w) ^ 2)
          refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htop0
          filter_upwards [self_mem_nhdsWithin, hre_bd] with ε (hε : 0 < ε) hFb
          have hden_pos : 0 < (x - w) ^ 2 + ε ^ 2 := by positivity
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hε, abs_of_pos hden_pos]
          calc |(stieltjesKernel α b ((x : ℂ) + (ε : ℂ) * I)).re| * ε / ((x - w) ^ 2 + ε ^ 2)
              ≤ ‖stieltjesKernel α b ((x : ℂ) + (ε : ℂ) * I)‖ * ε / (x - w) ^ 2 := by
                refine div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) hε.le)
                  (sq_pos_of_pos (by linarith [hx.1])) (le_add_of_nonneg_right (sq_nonneg ε))
            _ ≤ M_x * ε / (x - w) ^ 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hFb hε.le) (sq_nonneg _)
        have hterm1 : Tendsto (fun ε : ℝ ↦
            (stieltjesKernel α b ((x : ℂ) + (ε : ℂ) * I)).im * (x - w) / ((x - w) ^ 2 + ε ^ 2))
            (𝓝[>] 0) (𝓝 (-Real.pi * generalizedArcsinePDFReal α b x / (x - w))) := by
          have hden : Tendsto (fun ε : ℝ ↦ (x - w) ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 ((x - w) ^ 2)) := by
            simpa using tendsto_const_nhds.add
              (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
          have hdiv := (hF_im.mul_const (x - w)).div hden (pow_ne_zero 2 (by linarith [hx.1]))
          have hlim : (-Real.pi * generalizedArcsinePDFReal α b x) * (x - w) / (x - w) ^ 2 =
              -Real.pi * generalizedArcsinePDFReal α b x / (x - w) := by
            field_simp [(by linarith [hx.1] : x - w ≠ 0)]
          rwa [hlim] at hdiv
        have hg_im : Tendsto (fun ε : ℝ ↦ (g ((x : ℂ) + (ε : ℂ) * I)).im)
            (𝓝[>] 0) (𝓝 (-Real.pi * generalizedArcsinePDFReal α b x / (x - w))) := by
          have hdiff := hterm1.sub hterm2
          rw [sub_zero] at hdiff
          refine hdiff.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε _
          dsimp only [g]
          rw [Complex.div_im, Complex.normSq_apply]
          simp [sub_eq_add_neg]; ring
        exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hg_im)
    have hlim_eq :
        ∫ x in Ioo (0 : ℝ) 1,
          (-2 * I * (((-Real.pi * generalizedArcsinePDFReal α b x / (x - w) : ℝ) : ℂ))) =
        2 * (Real.pi : ℂ) * I *
          ((∫ x in Ioo (0 : ℝ) 1, generalizedArcsinePDFReal α b x / (x - w) : ℝ) : ℂ) := by
      have heq : ∀ x : ℝ,
          -2 * I * (((-Real.pi * generalizedArcsinePDFReal α b x / (x - w) : ℝ) : ℂ)) =
          (2 * (Real.pi : ℂ) * I) * ((generalizedArcsinePDFReal α b x / (x - w) : ℝ) : ℂ) := by
        intro x; push_cast; ring
      simp_rw [heq]
      rw [integral_const_mul]
      exact congrArg (2 * (Real.pi : ℂ) * I * ·) integral_ofReal
    rw [hlim_eq] at hdct
    refine hdct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← intervalIntegral.integral_sub ((hg_cont (-ε) (by linarith)).intervalIntegrable 0 1)
      ((hg_cont ε hε.ne').intervalIntegrable 0 1), intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    set z : ℂ := (x : ℂ) + (ε : ℂ) * I
    have hz_not : z ∉ (fun t : ℝ ↦ (t : ℂ)) '' Icc 0 1 := by
      rintro ⟨t, _, hEq⟩; exact hε.ne' (by simpa [z] using congrArg Complex.im hEq.symm)
    have hconj_z : (x : ℂ) + ((-ε : ℝ) : ℂ) * I = conj z := by apply Complex.ext <;> simp [z]
    have hconj_g : g (conj z) = conj (g z) := by
      dsimp only [g]; rw [stieltjesKernel_conj hz_not]; simp
    rw [hconj_z, hconj_g]
    apply Complex.ext <;> simp; ring
  have hcut_tendsto : Tendsto (fun ε : ℝ ↦ rectBoundaryIntegral g (-ε) (1 + ε) (-ε) ε)
      (𝓝[>] 0) (𝓝 (2 * (Real.pi : ℂ) * I *
        ((∫ x in Ioo (0 : ℝ) 1, generalizedArcsinePDFReal α b x / (x - w) : ℝ) : ℂ))) := by
    have hcomb := (((hover_l (-1) (Or.inr rfl)).sub (hover_l 1 (Or.inl rfl))).add hmain_tendsto).add
      ((hover_r (-1) (Or.inr rfl)).sub (hover_r 1 (Or.inl rfl))) |>.add
        (((tendsto_const_nhds (x := I)).mul hvert_r).sub
          ((tendsto_const_nhds (x := I)).mul hvert_l))
    simp only [sub_self, zero_add, add_zero, mul_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsplit : ∀ y : ℝ, y ≠ 0 →
        ∫ x in (-ε)..(1 + ε), g ((x : ℂ) + (y : ℂ) * I) =
          (∫ x in (-ε)..0, g ((x : ℂ) + (y : ℂ) * I)) +
            (∫ x in (0 : ℝ)..1, g ((x : ℂ) + (y : ℂ) * I)) +
            (∫ x in (1 : ℝ)..(1 + ε), g ((x : ℂ) + (y : ℂ) * I)) := fun y hy ↦ by
      rw [intervalIntegral.integral_add_adjacent_intervals
          ((hg_cont y hy).intervalIntegrable (-ε) 0) ((hg_cont y hy).intervalIntegrable 0 1),
        intervalIntegral.integral_add_adjacent_intervals
          ((hg_cont y hy).intervalIntegrable (-ε) 1)
          ((hg_cont y hy).intervalIntegrable 1 (1 + ε))]
    dsimp only [rectBoundaryIntegral]
    rw [hsplit (-ε) (by linarith), hsplit ε hε.ne']
    simp only [neg_one_mul, one_mul]; ring
  have hEq_c : 2 * (Real.pi : ℂ) * I *
      ((∫ x in Ioo (0 : ℝ) 1, generalizedArcsinePDFReal α b x / (x - w) : ℝ) : ℂ) =
      -(2 * (Real.pi : ℂ) * I * stieltjesKernel α b (w : ℂ)) :=
    tendsto_nhds_unique hcut_tendsto (tendsto_const_nhds.congr' (hcut_const.mono fun _ h ↦ h.symm))
  have h2piI : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hEq_c' : ((∫ x in Ioo (0 : ℝ) 1, generalizedArcsinePDFReal α b x / (x - w) : ℝ) : ℂ) =
      -stieltjesKernel α b (w : ℂ) := by
    apply mul_left_cancel₀ h2piI; rw [hEq_c]; ring
  rw [hFw] at hEq_c'
  have hEq_r : ∫ x in Ioo (0 : ℝ) 1, generalizedArcsinePDFReal α b x / (x - w) =
      l * (((1 + l) ^ (α - 1) + b) / ((1 + l) ^ α + b)) := by
    have hre := congrArg Complex.re hEq_c'
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero, neg_mul, neg_neg] at hre
    exact hre
  have hmeas_int : ∫ x, (1 + l * x)⁻¹ ∂(generalizedArcsineMeasure α b) =
      l⁻¹ * ∫ x in Ioo (0 : ℝ) 1, generalizedArcsinePDFReal α b x / (x - w) := by
    rw [integral_generalizedArcsineMeasure_eq, ← integral_indicator measurableSet_Ioo,
      ← integral_const_mul]
    simp_rw [smul_eq_mul]
    have heq : (fun x : ℝ ↦ generalizedArcsinePDFReal α b x * (1 + l * x)⁻¹) =
        fun x : ℝ ↦ l⁻¹ * (Ioo (0 : ℝ) 1).indicator
          (fun y ↦ generalizedArcsinePDFReal α b y / (y - w)) x := by
      ext x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hx]; dsimp only [w]; field_simp [hl_pos.ne']; ring
      · simp [hx]
    rw [heq]
  rw [hmeas_int, hEq_r, inv_mul_cancel_left₀ hl_pos.ne']

end GeneralizedArcsineStieltjes

end PaperLib.ProbabilityTheory
