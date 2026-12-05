/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.GaussianStirling

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LSeries.ShiftedStirling
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta

/-!
# Shifted Completed-Zeta Contour Identity and Vertical-Line Approximation

This module establishes the pointwise `O(1 / t)` Gaussian-Mellin vertical-line approximation for
`‖riemannZeta ((1 / 2 + δ) + t * I)‖ ^ 2` across the Selberg collar `0 < δ ≤ 1 / 6` and `t ≥ 200`.

## Main declarations

- `PaperLib.LSeries.shiftedPoleKernel`, `PaperLib.LSeries.shiftedApproxIntegrand`,
  `PaperLib.LSeries.shiftedPoleKernel_def`, `PaperLib.LSeries.shiftedPoleKernel_neg`,
  `PaperLib.LSeries.shiftedApproxIntegrand_def`,
  `PaperLib.LSeries.norm_shiftedPoleKernel_one_add_mul_I_le`,
  `PaperLib.LSeries.integrable_shiftedApproxIntegrand_one`,
  `PaperLib.LSeries.exists_abs_zeta_shifted_sq_sub_approx_le`.

## References

- A. Selberg, Arch. Math. Naturv. B **48** (1946), no. 5, 89–155, §4.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped ComplexConjugate Interval

namespace PaperLib.LSeries

/-! ### 2. Odd Shifted Completed-Zeta Contour Identity and Stirling Approximation -/
/-- Odd two-pole kernel `(1 / 2) * ((u - δ)⁻¹ + (u + δ)⁻¹)` extracting the symmetric simple poles
at `u = ±δ`. -/
noncomputable def shiftedPoleKernel (δ : ℝ) (u : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((u - (δ : ℂ))⁻¹ + (u + (δ : ℂ))⁻¹)

/-- Definitional expansion of `shiftedPoleKernel`. -/
theorem shiftedPoleKernel_def (δ : ℝ) (u : ℂ) :
    shiftedPoleKernel δ u = (1 / 2 : ℂ) * ((u - (δ : ℂ))⁻¹ + (u + (δ : ℂ))⁻¹) := by
  unfold shiftedPoleKernel
  rfl

/-- Oddness `shiftedPoleKernel δ (-u) = -shiftedPoleKernel δ u`. -/
@[simp]
theorem shiftedPoleKernel_neg (δ : ℝ) (u : ℂ) :
    shiftedPoleKernel δ (-u) = -shiftedPoleKernel δ u := by
  dsimp only [shiftedPoleKernel]
  rw [show -u - (δ : ℂ) = -(u + (δ : ℂ)) by ring,
    show -u + (δ : ℂ) = -(u - (δ : ℂ)) by ring, inv_neg, inv_neg]
  ring

private noncomputable def shiftedCompletedIntegrand (t δ : ℝ) (u : ℂ) : ℂ :=
  (completedRiemannZeta (RiemannZeta.critPt t + u) *
      completedRiemannZeta (1 - RiemannZeta.critPt t + u)) /
    (Gammaℝ (RiemannZeta.critPt t + (δ : ℂ)) *
      Gammaℝ (1 - RiemannZeta.critPt t + (δ : ℂ))) *
    Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u

/-- Stirling-approximated vertical-line integrand on `Re u = 1` for
`‖riemannZeta ((1 / 2 + δ) + t * I)‖ ^ 2`. -/
noncomputable def shiftedApproxIntegrand (t δ : ℝ) (u : ℂ) : ℂ :=
  ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) *
    (riemannZeta (RiemannZeta.critPt t + u) * riemannZeta (1 - RiemannZeta.critPt t + u)) *
    Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u

/-- Definitional expansion of `shiftedApproxIntegrand`. -/
theorem shiftedApproxIntegrand_def (t δ : ℝ) (u : ℂ) :
    shiftedApproxIntegrand t δ u =
      ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (u - (δ : ℂ)) *
        (riemannZeta (RiemannZeta.critPt t + u) * riemannZeta (1 - RiemannZeta.critPt t + u)) *
        Complex.exp (u ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ u := by
  unfold shiftedApproxIntegrand
  rfl

private lemma re_critPt_one_add_mul_I (t y : ℝ) :
    (RiemannZeta.critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I)).re = 3 / 2 ∧
      (1 - RiemannZeta.critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I)).re = 3 / 2 :=
  ⟨by rw [RiemannZeta.critPt_add_one_add_mul_I]; simp,
    by rw [RiemannZeta.one_sub_critPt_add_one_add_mul_I]; simp⟩

private lemma shiftedCompletedIntegrand_neg (t δ : ℝ) (u : ℂ) :
    shiftedCompletedIntegrand t δ (-u) = -shiftedCompletedIntegrand t δ u := by
  dsimp only [shiftedCompletedIntegrand]
  have h1 : completedRiemannZeta (RiemannZeta.critPt t + -u) =
      completedRiemannZeta (1 - RiemannZeta.critPt t + u) := by
    rw [← completedRiemannZeta_one_sub (RiemannZeta.critPt t + -u)]; congr 1; ring
  have h2 : completedRiemannZeta (1 - RiemannZeta.critPt t + -u) =
      completedRiemannZeta (RiemannZeta.critPt t + u) := by
    rw [← completedRiemannZeta_one_sub (1 - RiemannZeta.critPt t + -u)]; congr 1; ring
  rw [h1, h2, mul_comm (completedRiemannZeta (1 - RiemannZeta.critPt t + u)),
    neg_sq, shiftedPoleKernel_neg]
  ring

/-- On `Re u = 1`, `‖shiftedPoleKernel δ (1 + y * I)‖ ≤ 2` whenever `|δ| ≤ 1 / 2`. -/
theorem norm_shiftedPoleKernel_one_add_mul_I_le {δ : ℝ} (hδ : |δ| ≤ 1 / 2) (y : ℝ) :
    ‖shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 := by
  dsimp only [shiftedPoleKernel]
  have h1 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (y : ℂ) * Complex.I - (δ : ℂ)‖ := by
    have hre : ((1 : ℂ) + (y : ℂ) * Complex.I - (δ : ℂ)).re = 1 - δ := by simp
    have := Complex.abs_re_le_norm ((1 : ℂ) + (y : ℂ) * Complex.I - (δ : ℂ))
    rw [hre] at this; linarith [(abs_le.mp hδ).2, le_abs_self (1 - δ)]
  have h2 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (y : ℂ) * Complex.I + (δ : ℂ)‖ := by
    have hre : ((1 : ℂ) + (y : ℂ) * Complex.I + (δ : ℂ)).re = 1 + δ := by simp
    have := Complex.abs_re_le_norm ((1 : ℂ) + (y : ℂ) * Complex.I + (δ : ℂ))
    rw [hre] at this; linarith [(abs_le.mp hδ).1, le_abs_self (1 + δ)]
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have htri := norm_add_le (((1 : ℂ) + (y : ℂ) * Complex.I - (δ : ℂ))⁻¹)
    (((1 : ℂ) + (y : ℂ) * Complex.I + (δ : ℂ))⁻¹)
  rw [norm_inv, norm_inv] at htri
  have hi1 : ‖(1 : ℂ) + (y : ℂ) * Complex.I - (δ : ℂ)‖⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have hi2 : ‖(1 : ℂ) + (y : ℂ) * Complex.I + (δ : ℂ)‖⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
  linarith

private lemma norm_zeta_three_halves_le (v : ℝ) :
    ‖riemannZeta ((3 / 2 : ℂ) + (v : ℂ) * Complex.I)‖ ≤ (riemannZeta (3 / 2)).re := by
  have hhas : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
      (riemannZeta (3 / 2)).re := by
    simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3 / 2) (by norm_num)
  set s : ℂ := (3 / 2 : ℂ) + (v : ℂ) * Complex.I
  have hsre : 1 < s.re := by simp [s]; norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsre]
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := fun n ↦ by
    have hn_eq : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [one_div, norm_inv, hn_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      show s.re = (3 / 2 : ℝ) by simp [s], ← Real.rpow_neg (by positivity)]
  have hsn : Summable (fun n : ℕ ↦ ‖1 / ((n : ℂ) + 1) ^ s‖) :=
    hhas.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsn).trans
    ((Summable.tsum_le_tsum hterm hsn hhas.summable).trans_eq hhas.tsum_eq)

private lemma norm_exp_one_add_mul_I_sq_sub_le (y δ : ℝ) :
    ‖Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2)‖ ≤
      Real.exp 1 * Real.exp (-(y ^ 2)) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hre : (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2).re = 1 - y ^ 2 - δ ^ 2 := by
    rw [sq, sq]; simp [Complex.mul_re]; ring
  rw [hre]; linarith [sq_nonneg δ]

private lemma norm_zeta_critPt_prod_le (t y : ℝ) :
    ‖riemannZeta (RiemannZeta.critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I)) *
        riemannZeta (1 - RiemannZeta.critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (riemannZeta (3 / 2)).re ^ 2 + 1 := by
  have hz1 : ‖riemannZeta (RiemannZeta.critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (riemannZeta (3 / 2)).re := by
    rw [RiemannZeta.critPt_add_one_add_mul_I]; exact norm_zeta_three_halves_le _
  have hz2 : ‖riemannZeta (1 - RiemannZeta.critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (riemannZeta (3 / 2)).re := by
    rw [RiemannZeta.one_sub_critPt_add_one_add_mul_I]; exact norm_zeta_three_halves_le _
  have hnn : 0 ≤ (riemannZeta (3 / 2)).re := (norm_nonneg _).trans (norm_zeta_three_halves_le 0)
  rw [norm_mul, sq]; linarith [mul_le_mul hz1 hz2 (norm_nonneg _) hnn]

/-- Integrability of `y ↦ shiftedApproxIntegrand t δ (1 + y * I)` for `t > 0` and `|δ| ≤ 1 / 2`. -/
theorem integrable_shiftedApproxIntegrand_one {t δ : ℝ} (ht : 0 < t) (hδ : |δ| ≤ 1 / 2) :
    Integrable
      (fun y : ℝ ↦ shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)) volume := by
  obtain ⟨Z32, hZ32_def⟩ : ∃ v : ℝ, v = (riemannZeta (3 / 2)).re := ⟨_, rfl⟩
  have hZ32_nn : 0 ≤ Z32 := hZ32_def ▸ (norm_nonneg _).trans (norm_zeta_three_halves_le 0)
  have hcont : Continuous
      (fun y : ℝ ↦ shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    obtain ⟨hre1, hre2⟩ := re_critPt_one_add_mul_I t y
    have hs1 : RiemannZeta.critPt t + w ≠ 1 := fun h ↦ by
      rw [h, Complex.one_re] at hre1; norm_num at hre1
    have hs2 : 1 - RiemannZeta.critPt t + w ≠ 1 := fun h ↦ by
      rw [h, Complex.one_re] at hre2; norm_num at hre2
    have hc_pow : DifferentiableAt ℂ
        (fun z : ℂ ↦ ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (z - (δ : ℂ))) w := by
      have heq : (fun z : ℂ ↦ ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (z - (δ : ℂ))) =
          fun z : ℂ ↦ Complex.exp ((Real.log (t / (2 * Real.pi)) : ℂ) * (z - (δ : ℂ))) := by
        ext z
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
          ← Complex.ofReal_log (by positivity)]
      rw [heq]
      exact Complex.differentiable_exp.differentiableAt.comp w
        ((differentiableAt_const _).mul (differentiableAt_id.sub_const _))
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (RiemannZeta.critPt t + z)) w :=
      (differentiableAt_riemannZeta hs1).comp w ((differentiableAt_const _).add differentiableAt_id)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (1 - RiemannZeta.critPt t + z)) w :=
      (differentiableAt_riemannZeta hs2).comp w ((differentiableAt_const _).add differentiableAt_id)
    have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2 - (δ : ℂ) ^ 2)) w :=
      Complex.differentiable_exp.differentiableAt.comp w
        ((differentiableAt_id.pow 2).sub_const _)
    have hw_m : w - (δ : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [w] at this; linarith [(abs_le.mp hδ).2]
    have hw_p : w + (δ : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [w] at this; linarith [(abs_le.mp hδ).1]
    have hd4 : DifferentiableAt ℂ (shiftedPoleKernel δ) w := by
      unfold shiftedPoleKernel
      exact (differentiableAt_const _).mul
        (((by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ u - (δ : ℂ)) w).inv hw_m).add
          ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ u + (δ : ℂ)) w).inv hw_p))
    exact (((hc_pow.mul (hd1.mul hd2)).mul hd3).mul hd4).continuousAt.comp
      (f := fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
  have hdom : Integrable (fun y : ℝ ↦
      (2 * (t / (2 * Real.pi)) ^ (1 - δ) * (Z32 ^ 2 + 1) * Real.exp 1) *
        Real.exp (-1 * y ^ 2)) volume :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
  dsimp only [shiftedApproxIntegrand]
  have hw_re : (w - (δ : ℂ)).re = 1 - δ := by simp [w]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hw_re]
  have hz_prod := hZ32_def ▸ norm_zeta_critPt_prod_le t y
  have hexp_w := norm_exp_one_add_mul_I_sq_sub_le y δ
  have hpk := norm_shiftedPoleKernel_one_add_mul_I_le hδ y
  calc (t / (2 * Real.pi)) ^ (1 - δ) *
        ‖riemannZeta (RiemannZeta.critPt t + w) *
          riemannZeta (1 - RiemannZeta.critPt t + w)‖ *
        ‖Complex.exp (w ^ 2 - (δ : ℂ) ^ 2)‖ * ‖shiftedPoleKernel δ w‖
      ≤ (t / (2 * Real.pi)) ^ (1 - δ) * (Z32 ^ 2 + 1) *
          (Real.exp 1 * Real.exp (-(y ^ 2))) * 2 :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hz_prod (by positivity))
            hexp_w (norm_nonneg _) (by positivity))
          hpk (norm_nonneg _) (by positivity)
    _ = (2 * (t / (2 * Real.pi)) ^ (1 - δ) * (Z32 ^ 2 + 1) * Real.exp 1) *
          Real.exp (-1 * y ^ 2) := by rw [show -(y ^ 2) = -1 * y ^ 2 by ring]; ring

private lemma shiftedCompleted_one_add_mul_I_eq {t δ : ℝ} (ht : 200 ≤ t) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 4) (y : ℝ) :
    shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I) =
      RiemannZeta.gammaRatio t ((1 : ℂ) + (y : ℂ) * Complex.I) *
        (RiemannZeta.gammaRatio t (δ : ℂ))⁻¹ *
        (riemannZeta (RiemannZeta.critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I)) *
          riemannZeta (1 - RiemannZeta.critPt t + ((1 : ℂ) + (y : ℂ) * Complex.I))) *
        Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2 - (δ : ℂ) ^ 2) *
        shiftedPoleKernel δ ((1 : ℂ) + (y : ℂ) * Complex.I) := by
  set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
  obtain ⟨hre1, hre2⟩ := re_critPt_one_add_mul_I t y
  have hs1_ne0 : RiemannZeta.critPt t + w ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hre1; norm_num at hre1
  have hs2_ne0 : 1 - RiemannZeta.critPt t + w ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hre2; norm_num at hre2
  have hG1_ne : Gammaℝ (RiemannZeta.critPt t + w) ≠ 0 := by
    rw [Gammaℝ_def]
    refine mul_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
      (Complex.Gamma_ne_zero_of_re_pos ?_)
    rw [Complex.div_ofNat_re]; dsimp only [w]; rw [hre1]; norm_num
  have hG2_ne : Gammaℝ (1 - RiemannZeta.critPt t + w) ≠ 0 := by
    rw [Gammaℝ_def]
    refine mul_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
      (Complex.Gamma_ne_zero_of_re_pos ?_)
    rw [Complex.div_ofNat_re]; dsimp only [w]; rw [hre2]; norm_num
  have hΛ1 : completedRiemannZeta (RiemannZeta.critPt t + w) =
      Gammaℝ (RiemannZeta.critPt t + w) * riemannZeta (RiemannZeta.critPt t + w) := by
    rw [riemannZeta_def_of_ne_zero hs1_ne0, mul_div_cancel₀ _ hG1_ne]
  have hΛ2 : completedRiemannZeta (1 - RiemannZeta.critPt t + w) =
      Gammaℝ (1 - RiemannZeta.critPt t + w) * riemannZeta (1 - RiemannZeta.critPt t + w) := by
    rw [riemannZeta_def_of_ne_zero hs2_ne0, mul_div_cancel₀ _ hG2_ne]
  have hden0 : Gammaℝ (RiemannZeta.critPt t) * Gammaℝ (1 - RiemannZeta.critPt t) ≠ 0 := by
    simpa using (norm_inv_gammaRatio_real_sub_rpow_le ht le_rfl (by norm_num)).1
  have hdenδ : Gammaℝ (RiemannZeta.critPt t + (δ : ℂ)) *
      Gammaℝ (1 - RiemannZeta.critPt t + (δ : ℂ)) ≠ 0 :=
    (norm_inv_gammaRatio_real_sub_rpow_le ht hδ0 hδ1).1
  obtain ⟨hd0a, hd0b⟩ := mul_ne_zero_iff.mp hden0
  obtain ⟨hdδa, hdδb⟩ := mul_ne_zero_iff.mp hdenδ
  dsimp only [shiftedCompletedIntegrand]
  rw [RiemannZeta.gammaRatio_def, RiemannZeta.gammaRatio_def, hΛ1, hΛ2]
  field_simp [hd0a, hd0b, hdδa, hdδb]

private lemma rectInt_shiftedCompletedIntegrand_eq {t δ : ℝ} (ht : 200 ≤ t) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 6)
    (hdenδ_ne : Gammaℝ (RiemannZeta.critPt t + (δ : ℂ)) *
      Gammaℝ (1 - RiemannZeta.critPt t + (δ : ℂ)) ≠ 0) :
    RiemannZeta.rectInt (shiftedCompletedIntegrand t δ) (-1) 1 (-(t / 2)) (t / 2) =
      2 * (Real.pi : ℂ) * Complex.I *
        ((‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  have ht_pos : 0 < t := by linarith
  let U : Set ℂ := {u : ℂ | |u.re| < 3 / 2 ∧ |u.im| < 3 * t / 4}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hrect_sub : Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-(t / 2)) (t / 2) ⊆ U := fun u ⟨hx, hy⟩ ↦
    ⟨(abs_le.mpr hx).trans_lt (by norm_num), (abs_le.mpr hy).trans_lt (by linarith)⟩
  let G_hol : ℂ → ℂ := fun u ↦
    (1 / 2 : ℂ) * ((completedRiemannZeta (RiemannZeta.critPt t + u) *
        completedRiemannZeta (1 - RiemannZeta.critPt t + u)) /
      (Gammaℝ (RiemannZeta.critPt t + (δ : ℂ)) *
        Gammaℝ (1 - RiemannZeta.critPt t + (δ : ℂ))) *
      Complex.exp (u ^ 2 - (δ : ℂ) ^ 2))
  have hG_diff : DifferentiableOn ℂ G_hol U := by
    intro u ⟨_, hu_im⟩
    have him1 : 0 < (RiemannZeta.critPt t + u).im := by
      simp [RiemannZeta.critPt_def]; linarith [(abs_lt.mp hu_im).1]
    have him2 : (1 - RiemannZeta.critPt t + u).im < 0 := by
      simp [RiemannZeta.critPt_def]; linarith [(abs_lt.mp hu_im).2]
    have hs1_0 : RiemannZeta.critPt t + u ≠ 0 := fun h ↦ by simp [h] at him1
    have hs1_1 : RiemannZeta.critPt t + u ≠ 1 := fun h ↦ by simp [h] at him1
    have hs2_0 : 1 - RiemannZeta.critPt t + u ≠ 0 := fun h ↦ by simp [h] at him2
    have hs2_1 : 1 - RiemannZeta.critPt t + u ≠ 1 := fun h ↦ by simp [h] at him2
    have hd1 : DifferentiableAt ℂ
        (fun z : ℂ ↦ completedRiemannZeta (RiemannZeta.critPt t + z)) u :=
      ((TauCeti.analyticAt_completedRiemannZeta hs1_0 hs1_1).differentiableAt).comp u
        ((differentiableAt_const _).add differentiableAt_id)
    have hd2 : DifferentiableAt ℂ
        (fun z : ℂ ↦ completedRiemannZeta (1 - RiemannZeta.critPt t + z)) u :=
      ((TauCeti.analyticAt_completedRiemannZeta hs2_0 hs2_1).differentiableAt).comp u
        ((differentiableAt_const _).add differentiableAt_id)
    have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2 - (δ : ℂ) ^ 2)) u :=
      Complex.differentiable_exp.differentiableAt.comp u
        ((differentiableAt_id.pow 2).sub_const _)
    exact ((differentiableAt_const _).mul (((hd1.mul hd2).div_const _).mul hd3)
      ).differentiableWithinAt
  let edges := Set.uIcc (-1 : ℝ) 1 ×ℂ ({-(t / 2), t / 2} : Set ℝ) ∪
    ({-1, 1} : Set ℝ) ×ℂ Set.uIcc (-(t / 2)) (t / 2)
  have hed_sub : edges ⊆ U := by
    rintro u (⟨hx, him | him⟩ | ⟨hre | hre, hy⟩) <;> change |u.re| < 3 / 2 ∧ |u.im| < 3 * t / 4
    · rw [Set.mem_preimage, Set.uIcc_of_le (by norm_num)] at hx
      exact ⟨(abs_le.mpr hx).trans_lt (by norm_num),
        by rw [show u.im = -(t / 2) from him, abs_neg, abs_of_pos (by positivity)]; linarith⟩
    · rw [Set.mem_preimage, Set.uIcc_of_le (by norm_num)] at hx
      exact ⟨(abs_le.mpr hx).trans_lt (by norm_num),
        by rw [show u.im = t / 2 from him, abs_of_pos (by positivity)]; linarith⟩
    · rw [Set.mem_preimage, Set.uIcc_of_le (by linarith)] at hy
      exact ⟨by rw [show u.re = -1 from hre]; norm_num, (abs_le.mpr hy).trans_lt (by linarith)⟩
    · rw [Set.mem_preimage, Set.uIcc_of_le (by linarith)] at hy
      exact ⟨by rw [show u.re = 1 from hre]; norm_num, (abs_le.mpr hy).trans_lt (by linarith)⟩
  have hp1_ne : ∀ z ∈ edges, z - (δ : ℂ) ≠ 0 := fun z hz h ↦ by
    rw [sub_eq_zero.mp h] at hz
    rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> simp at * <;> linarith
  have hp2_ne : ∀ z ∈ edges, z - (-(δ : ℂ)) ≠ 0 := fun z hz h ↦ by
    rw [sub_eq_zero.mp h] at hz
    rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> simp at * <;> linarith
  have hcongr : RiemannZeta.rectInt (shiftedCompletedIntegrand t δ) (-1) 1 (-(t / 2)) (t / 2) =
      RiemannZeta.rectInt (fun u ↦ G_hol u / (u - (δ : ℂ)) + G_hol u / (u - (-(δ : ℂ))))
        (-1) 1 (-(t / 2)) (t / 2) := by
    have hedge : ∀ u ∈ edges, shiftedCompletedIntegrand t δ u =
        G_hol u / (u - (δ : ℂ)) + G_hol u / (u - (-(δ : ℂ))) := fun u _ ↦ by
      dsimp only [shiftedCompletedIntegrand, shiftedPoleKernel, G_hol]; rw [sub_neg_eq_add]; ring
    exact RiemannZeta.rectInt_congr
      (fun x hx ↦ hedge _ (Or.inl ⟨by simpa using hx, by simp⟩))
      (fun x hx ↦ hedge _ (Or.inl ⟨by simpa using hx, by simp⟩))
      (fun y hy ↦ hedge _ (Or.inr ⟨by simp, by simpa using hy⟩))
      (fun y hy ↦ hedge _ (Or.inr ⟨by simp, by simpa using hy⟩))
  have hc1 : ContinuousOn (fun u ↦ G_hol u / (u - (δ : ℂ))) edges :=
    ((hG_diff.mono hed_sub).continuousOn).div (continuousOn_id.sub continuousOn_const) hp1_ne
  have hc2 : ContinuousOn (fun u ↦ G_hol u / (u - (-(δ : ℂ)))) edges :=
    ((hG_diff.mono hed_sub).continuousOn).div (continuousOn_id.sub continuousOn_const) hp2_ne
  rw [hcongr, RiemannZeta.rectInt_add_continuous hc1 hc2,
    RiemannZeta.rectInt_div_sub_eq hU_open hrect_sub
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith) hG_diff,
    RiemannZeta.rectInt_div_sub_eq hU_open hrect_sub
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith) hG_diff]
  have hG_even : G_hol (-(δ : ℂ)) = G_hol (δ : ℂ) := by
    dsimp only [G_hol]
    have h1 : completedRiemannZeta (RiemannZeta.critPt t + -(δ : ℂ)) =
        completedRiemannZeta (1 - RiemannZeta.critPt t + (δ : ℂ)) := by
      rw [← completedRiemannZeta_one_sub (RiemannZeta.critPt t + -(δ : ℂ))]; congr 1; ring
    have h2 : completedRiemannZeta (1 - RiemannZeta.critPt t + -(δ : ℂ)) =
        completedRiemannZeta (RiemannZeta.critPt t + (δ : ℂ)) := by
      rw [← completedRiemannZeta_one_sub (1 - RiemannZeta.critPt t + -(δ : ℂ))]; congr 1; ring
    rw [h1, h2, mul_comm (completedRiemannZeta (1 - RiemannZeta.critPt t + (δ : ℂ))), neg_sq]
  have hG_val : (2 : ℂ) * G_hol (δ : ℂ) =
      ((‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    set s₁ : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hs1_eq : RiemannZeta.critPt t + (δ : ℂ) = s₁ := by
      dsimp only [s₁]; rw [RiemannZeta.critPt_def]; push_cast; ring
    have hs2_eq : 1 - RiemannZeta.critPt t + (δ : ℂ) = conj s₁ := by
      apply Complex.ext <;> simp [RiemannZeta.critPt_def, s₁]; ring
    have hs1_ne0 : s₁ ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp [s₁] at this; linarith
    have hcs1_ne0 : conj s₁ ≠ 0 := map_ne_zero_iff _ (RingHom.injective _) |>.mpr hs1_ne0
    have hG1_ne : Gammaℝ s₁ ≠ 0 := fun h ↦ hdenδ_ne (by rw [hs1_eq, h, zero_mul])
    have hG2_ne : Gammaℝ (conj s₁) ≠ 0 := fun h ↦ hdenδ_ne (by rw [hs2_eq, h, mul_zero])
    have hΛ1 : completedRiemannZeta s₁ = Gammaℝ s₁ * riemannZeta s₁ := by
      rw [riemannZeta_def_of_ne_zero hs1_ne0, mul_div_cancel₀ _ hG1_ne]
    have hΛ2 : completedRiemannZeta (conj s₁) = Gammaℝ (conj s₁) * riemannZeta (conj s₁) := by
      rw [riemannZeta_def_of_ne_zero hcs1_ne0, mul_div_cancel₀ _ hG2_ne]
    dsimp only [G_hol]
    rw [hs1_eq, hs2_eq, sub_self, Complex.exp_zero, mul_one, hΛ1, hΛ2, riemannZeta_conj]
    have hmul : (2 : ℂ) * ((1 / 2 : ℂ) *
        ((Gammaℝ s₁ * riemannZeta s₁ * (Gammaℝ (conj s₁) * conj (riemannZeta s₁))) /
          (Gammaℝ s₁ * Gammaℝ (conj s₁)))) = riemannZeta s₁ * conj (riemannZeta s₁) := by
      field_simp [hG1_ne, hG2_ne]
    rw [hmul, Complex.mul_conj', Complex.ofReal_pow]
  rw [hG_even]
  linear_combination 2 * (Real.pi : ℂ) * Complex.I * hG_val

private lemma integrable_y3_exp_half_sq :
    Integrable (fun y : ℝ ↦ (1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) volume := by
  obtain ⟨B_y3, _, hB_y3_bd⟩ :=
    RiemannZeta.exists_rpow_mul_exp_neg_le (A := 3) (η := 1 / 4) (by norm_num)
  let M_y : ℝ := max (2 * Real.exp (1 / 4)) B_y3
  have hd1 : Integrable (fun y : ℝ ↦ M_y * Real.exp (-(1 / 4) * |y|)) volume :=
    ((TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 4)).congr
      (Eventually.of_forall fun y ↦ by rw [neg_mul])).const_mul M_y
  refine hd1.mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt (1 : ℝ) |y| with hy | hy
  · have hy_sq : Real.exp (-(y ^ 2 / 2)) ≤
        Real.exp (-(1 / 4) * |y|) * Real.exp (-(1 / 4) * |y|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_abs y])
    have hp3 : 1 + |y| ^ 3 ≤ (1 + |y|) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [abs_nonneg y, sq_nonneg |y|]
    calc (1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))
        ≤ (1 + |y|) ^ (3 : ℝ) * (Real.exp (-(1 / 4) * |y|) * Real.exp (-(1 / 4) * |y|)) :=
          mul_le_mul hp3 hy_sq (Real.exp_pos _).le (by positivity)
      _ = ((1 + |y|) ^ (3 : ℝ) * Real.exp (-(1 / 4) * |y|)) * Real.exp (-(1 / 4) * |y|) := by ring
      _ ≤ B_y3 * Real.exp (-(1 / 4) * |y|) :=
          mul_le_mul_of_nonneg_right (hB_y3_bd |y| (abs_nonneg y)) (Real.exp_pos _).le
      _ ≤ M_y * Real.exp (-(1 / 4) * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have h1 : 1 + |y| ^ 3 ≤ 2 := by nlinarith [abs_nonneg y, sq_nonneg |y|]
    have h2 : Real.exp (-(y ^ 2 / 2)) ≤ Real.exp (1 / 4) * Real.exp (-(1 / 4) * |y|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
    calc (1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))
        ≤ 2 * (Real.exp (1 / 4) * Real.exp (-(1 / 4) * |y|)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = (2 * Real.exp (1 / 4)) * Real.exp (-(1 / 4) * |y|) := by ring
      _ ≤ M_y * Real.exp (-(1 / 4) * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

private lemma exists_abs_zeta_shifted_sq_sub_completed_le :
    ∃ C_c1 : ℝ, 0 < C_c1 ∧ ∀ (t δ : ℝ), 200 ≤ t → 0 < δ → δ ≤ 1 / 6 →
      Integrable
        (fun y : ℝ ↦ shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)) volume ∧
      |‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
        (((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re| ≤
      C_c1 / t := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hst_strip⟩ :=
    RiemannZeta.exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  obtain ⟨Cζ, Aζ, hCζ, _, hζ_strip⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip 0 3
  obtain ⟨C_gr, hC_gr, hgr_bd⟩ := RiemannZeta.exists_norm_gammaRatio_one_add_mul_I_le
  obtain ⟨B_200, hB_200, hB_200_bd⟩ :=
    RiemannZeta.exists_rpow_mul_exp_neg_le (A := 2) (η := 1 / 200) (by norm_num)
  let A_Λ : ℝ := max Aζ 0 + 1
  let C_Λ : ℝ := c₂ * Cζ
  let C_den : ℝ := Real.pi ^ (1 / 2 : ℝ) / c₁ ^ 2
  obtain ⟨B_hor, hB_hor, hB_hor_bd⟩ :=
    RiemannZeta.exists_rpow_mul_exp_neg_le (A := 2 * A_Λ + 5 / 2) (η := 1) one_pos
  obtain ⟨Z32, hZ32_def⟩ : ∃ v : ℝ, v = (riemannZeta (3 / 2)).re := ⟨_, rfl⟩
  have hZ32_nn : 0 ≤ Z32 := hZ32_def ▸ (norm_nonneg _).trans (norm_zeta_three_halves_le 0)
  have hdom_y3 := integrable_y3_exp_half_sq
  obtain ⟨I_y3, hI_y3_def⟩ : ∃ v : ℝ,
      v = ∫ y : ℝ, (1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2)) := ⟨_, rfl⟩
  have hI_y3_nn : 0 ≤ I_y3 := hI_y3_def ▸ integral_nonneg fun _ ↦ by positivity
  have hΛ_bd : ∀ z : ℂ, |z.re| ≤ 2 → 2 ≤ |z.im| →
      ‖completedRiemannZeta z‖ ≤
        C_Λ * (1 + |z.im|) ^ A_Λ * Real.exp (-Real.pi * |z.im| / 4) := by
    have hhalf : ∀ u : ℂ, (1 / 2 : ℝ) ≤ u.re → u.re ≤ 3 → 2 ≤ |u.im| →
        ‖completedRiemannZeta u‖ ≤
          C_Λ * (1 + |u.im|) ^ A_Λ * Real.exp (-Real.pi * |u.im| / 4) := by
      intro u hlo hhi him
      have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hlo; linarith
      have hΓne : Gammaℝ u ≠ 0 := by
        rw [Gammaℝ_def]
        exact mul_ne_zero
          (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
          (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      have hΛ_eq : completedRiemannZeta u = Gammaℝ u * riemannZeta u := by
        rw [riemannZeta_def_of_ne_zero hu0, mul_div_cancel₀ _ hΓne]
      rw [hΛ_eq, norm_mul, Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hpi_le1 : Real.pi ^ ((-u / 2).re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by simp; linarith)
      have hΓ_ub := (hst_strip (u / 2) (by simp; linarith) (by simp; linarith)).2
      have him_half : |(u / 2).im| = |u.im| / 2 := by simp [abs_div]
      rw [him_half, show -Real.pi * (|u.im| / 2) / 2 = -Real.pi * |u.im| / 4 by ring] at hΓ_ub
      have hrpow_u : (1 + |u.im| / 2) ^ ((u / 2).re - 1 / 2) ≤ (1 + |u.im|) ^ (1 : ℝ) := by
        calc (1 + |u.im| / 2) ^ ((u / 2).re - 1 / 2)
            ≤ (1 + |u.im| / 2) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u.im]) (by simp; linarith)
          _ ≤ (1 + |u.im|) ^ (1 : ℝ) := by
              rw [Real.rpow_one, Real.rpow_one]; linarith [abs_nonneg u.im]
      have hζ_ub : ‖riemannZeta u‖ ≤ Cζ * (1 + |u.im|) ^ max Aζ 0 :=
        (hζ_strip u (by linarith) hhi (by linarith)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u.im]) (le_max_left _ _))
          hCζ.le)
      calc Real.pi ^ (-u / 2).re * ‖Complex.Gamma (u / 2)‖ * ‖riemannZeta u‖
          ≤ 1 * (c₂ * (1 + |u.im|) ^ (1 : ℝ) * Real.exp (-Real.pi * |u.im| / 4)) *
              (Cζ * (1 + |u.im|) ^ max Aζ 0) :=
            mul_le_mul
              (mul_le_mul hpi_le1
                (hΓ_ub.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrpow_u hc₂.le) (Real.exp_pos _).le))
                (norm_nonneg _) zero_le_one)
              hζ_ub (norm_nonneg _) (by positivity)
        _ = C_Λ * ((1 + |u.im|) ^ max Aζ 0 * (1 + |u.im|) ^ (1 : ℝ)) *
              Real.exp (-Real.pi * |u.im| / 4) := by
            dsimp only [C_Λ]; ring
        _ = C_Λ * (1 + |u.im|) ^ A_Λ * Real.exp (-Real.pi * |u.im| / 4) := by
            rw [← Real.rpow_add (by positivity : 0 < 1 + |u.im|)]
    intro z hz_re hz_im
    rcases le_total (1 / 2 : ℝ) z.re with hge | hle
    · exact hhalf z hge (by linarith [(abs_le.mp hz_re).2]) hz_im
    · rw [← completedRiemannZeta_one_sub z]
      have h3 : |(1 - z).im| = |z.im| := by simp
      simpa [h3] using hhalf (1 - z) (by simp; linarith)
        (by simp; linarith [(abs_le.mp hz_re).1]) (by rwa [h3])
  let C_hor : ℝ := 4 * Real.pi⁻¹ * C_Λ ^ 2 * C_den * (2 : ℝ) ^ (2 * A_Λ) * Real.exp 1 * B_hor
  let C_tail1 : ℝ := 4 * Real.pi⁻¹ * C_gr * (Z32 ^ 2 + 1) * Real.exp 1 * B_200 * I_y3
  refine ⟨C_hor + C_tail1 + 1, by positivity, fun t δ ht hδ0 hδ1 ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hδ_quarter : δ ≤ 1 / 4 := by linarith
  have hδ_abs : |δ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hdenδ_ne, hinv_gr⟩ := norm_inv_gammaRatio_real_sub_rpow_le ht hδ0.le hδ_quarter
  have hinv_gr_le2 : ‖(RiemannZeta.gammaRatio t (δ : ℂ))⁻¹‖ ≤ 2 := by
    have htri := norm_sub_norm_le ((RiemannZeta.gammaRatio t (δ : ℂ))⁻¹)
      ((((t / (2 * Real.pi)) ^ (-δ) : ℝ) : ℂ))
    have hrp1 : ‖(((t / (2 * Real.pi)) ^ (-δ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]) (by linarith)
    have h160 : 160 / t ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hrect_eq := rectInt_shiftedCompletedIntegrand_eq ht hδ0 hδ1 hdenδ_ne
  have hleft_eq : (∫ y in (-(t / 2))..(t / 2),
        shiftedCompletedIntegrand t δ (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      -∫ y in (-(t / 2))..(t / 2),
        shiftedCompletedIntegrand t δ (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ ↦ shiftedCompletedIntegrand t δ (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      (a := -(t / 2)) (b := t / 2)
    rw [neg_neg] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have heq : ((-1 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
        -(((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
    rw [heq, shiftedCompletedIntegrand_neg]
  have hden0_inv_le : ‖Gammaℝ (RiemannZeta.critPt t + (δ : ℂ)) *
        Gammaℝ (1 - RiemannZeta.critPt t + (δ : ℂ))‖⁻¹ ≤
      2 * C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2) := by
    have hlb_Γ := (hst_strip (RiemannZeta.critPt t / 2)
      (by simp [RiemannZeta.critPt_def]; norm_num)
      (by simp [RiemannZeta.critPt_def]; norm_num)).1
    have him_c : |(RiemannZeta.critPt t / 2).im| = t / 2 := by
      simp [RiemannZeta.critPt_def, abs_of_pos ht_pos, abs_div]
    have hre_c : (RiemannZeta.critPt t / 2).re - 1 / 2 = -(1 / 4 : ℝ) := by
      simp [RiemannZeta.critPt_def]; norm_num
    rw [him_c, hre_c, show -Real.pi * (t / 2) / 2 = -Real.pi * t / 4 by ring] at hlb_Γ
    have hnorm_G : ‖Gammaℝ (RiemannZeta.critPt t)‖ =
        Real.pi ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma (RiemannZeta.critPt t / 2)‖ := by
      rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      congr 2; simp [RiemannZeta.critPt_def]; norm_num
    have hlb_t : (1 + t) ^ (-(1 / 4 : ℝ)) ≤ (1 + t / 2) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have hlb_all : Real.pi ^ (-(1 / 4 : ℝ)) * c₁ * (1 + t) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-Real.pi * t / 4) ≤ ‖Gammaℝ (RiemannZeta.critPt t)‖ := by
      rw [hnorm_G]
      calc Real.pi ^ (-(1 / 4 : ℝ)) * c₁ * (1 + t) ^ (-(1 / 4 : ℝ)) *
              Real.exp (-Real.pi * t / 4)
          ≤ Real.pi ^ (-(1 / 4 : ℝ)) *
              (c₁ * (1 + t / 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi * t / 4)) :=
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlb_t
                (by positivity : 0 ≤ Real.pi ^ (-(1 / 4 : ℝ)) * c₁))
              (Real.exp_pos _).le).trans_eq (by ring)
        _ ≤ Real.pi ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma (RiemannZeta.critPt t / 2)‖ :=
            mul_le_mul_of_nonneg_left hlb_Γ (by positivity)
    have hpos_lb : 0 < Real.pi ^ (-(1 / 4 : ℝ)) * c₁ * (1 + t) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-Real.pi * t / 4) := by positivity
    have hconj0 : Gammaℝ (1 - RiemannZeta.critPt t) = conj (Gammaℝ (RiemannZeta.critPt t)) := by
      rw [show 1 - RiemannZeta.critPt t = conj (RiemannZeta.critPt t) by
        apply Complex.ext <;> simp [RiemannZeta.critPt_def]; norm_num, Gammaℝ_conj_loc]
    have hnorm0 : ‖Gammaℝ (RiemannZeta.critPt t) * Gammaℝ (1 - RiemannZeta.critPt t)‖ =
        ‖Gammaℝ (RiemannZeta.critPt t)‖ ^ 2 := by rw [hconj0, norm_mul, Complex.norm_conj, sq]
    have hinv0 : ‖Gammaℝ (RiemannZeta.critPt t) * Gammaℝ (1 - RiemannZeta.critPt t)‖⁻¹ ≤
        C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2) := by
      rw [hnorm0]
      refine (inv_anti₀ (sq_pos_of_pos hpos_lb) (pow_le_pow_left₀ hpos_lb.le hlb_all 2)).trans_eq ?_
      have hpi_sq : (Real.pi ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.pi ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le, Nat.cast_ofNat,
          show -(1 / 4 : ℝ) * 2 = -(1 / 2) by norm_num, Real.rpow_neg Real.pi_pos.le]
      have ht_sq : ((1 + t) ^ (-(1 / 4 : ℝ))) ^ 2 = ((1 + t) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
          show -(1 / 4 : ℝ) * 2 = -(1 / 2) by norm_num, Real.rpow_neg (by positivity)]
      have hexp_sq : (Real.exp (-Real.pi * t / 4)) ^ 2 = (Real.exp (Real.pi * t / 2))⁻¹ := by
        rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
      rw [mul_pow, mul_pow, mul_pow, hpi_sq, ht_sq, hexp_sq]
      dsimp only [C_den]
      field_simp [hc₁.ne', (Real.rpow_pos_of_pos Real.pi_pos (1 / 2)).ne',
        (Real.rpow_pos_of_pos (by positivity : 0 < 1 + t) (1 / 2)).ne',
        (Real.exp_pos (Real.pi * t / 2)).ne']
    have hfac : (Gammaℝ (RiemannZeta.critPt t + (δ : ℂ)) *
          Gammaℝ (1 - RiemannZeta.critPt t + (δ : ℂ)))⁻¹ =
        (RiemannZeta.gammaRatio t (δ : ℂ))⁻¹ *
          (Gammaℝ (RiemannZeta.critPt t) * Gammaℝ (1 - RiemannZeta.critPt t))⁻¹ := by
      rw [RiemannZeta.gammaRatio_def, inv_div]
      have hden0_ne : Gammaℝ (RiemannZeta.critPt t) * Gammaℝ (1 - RiemannZeta.critPt t) ≠ 0 := by
        rw [← norm_pos_iff, hnorm0]; exact sq_pos_of_pos (hpos_lb.trans_le hlb_all)
      obtain ⟨hd0a, hd0b⟩ := mul_ne_zero_iff.mp hden0_ne
      obtain ⟨hdδa, hdδb⟩ := mul_ne_zero_iff.mp hdenδ_ne
      field_simp [hd0a, hd0b, hdδa, hdδb]
    rw [← norm_inv, hfac, norm_mul]
    calc ‖(RiemannZeta.gammaRatio t (δ : ℂ))⁻¹‖ *
          ‖(Gammaℝ (RiemannZeta.critPt t) * Gammaℝ (1 - RiemannZeta.critPt t))⁻¹‖
        ≤ 2 * (C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2)) := by
          rw [norm_inv (Gammaℝ _ * Gammaℝ _)]
          exact mul_le_mul hinv_gr_le2 hinv0 (inv_nonneg.mpr (norm_nonneg _)) zero_le_two
      _ = 2 * C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2) := by ring
  have hhor_edge_le : ∀ ε : ℝ, |ε| = 1 →
      ‖∫ x in (-1 : ℝ)..1,
        shiftedCompletedIntegrand t δ ((x : ℂ) + ((ε * (t / 2) : ℝ) : ℂ) * Complex.I)‖ ≤
        (Real.pi * C_hor) / t := by
    intro ε hε
    let M_hor : ℝ := (Real.pi * C_hor / 2) / t
    refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-1 : ℝ) ≤ 1)
      (g := fun _ ↦ M_hor) (Eventually.of_forall fun x hx ↦ ?_)
      (intervalIntegrable_const (μ := volume))).trans ?_
    · set y₀ : ℝ := ε * (t / 2)
      have hy₀_abs : |y₀| = t / 2 := by
        dsimp [y₀]; rw [abs_mul, hε, one_mul, abs_of_pos (by positivity)]
      set u : ℂ := (x : ℂ) + (y₀ : ℂ) * Complex.I
      have hre1 : |(RiemannZeta.critPt t + u).re| ≤ 2 := by
        have h : (RiemannZeta.critPt t + u).re = 1 / 2 + x := by simp [RiemannZeta.critPt_def, u]
        rw [h, abs_le]; constructor <;> linarith [hx.1.le, hx.2]
      have hre2 : |(1 - RiemannZeta.critPt t + u).re| ≤ 2 := by
        have h : (1 - RiemannZeta.critPt t + u).re = 1 - 1 / 2 + x := by
          simp [RiemannZeta.critPt_def, u]
        rw [h, abs_le]; constructor <;> linarith [hx.1.le, hx.2]
      have him1_lo : t / 2 ≤ |(RiemannZeta.critPt t + u).im| := by
        have h := abs_sub_abs_le_abs_sub t (-y₀)
        rw [sub_neg_eq_add, abs_of_pos ht_pos, abs_neg, hy₀_abs] at h
        simp only [RiemannZeta.critPt_def, u, Complex.add_im, Complex.div_ofNat_im, Complex.one_im,
          zero_div, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, zero_add]
        linarith
      have him2_lo : t / 2 ≤ |(1 - RiemannZeta.critPt t + u).im| := by
        have h := abs_sub_abs_le_abs_sub (-t) (-y₀)
        rw [sub_neg_eq_add, abs_neg, abs_of_pos ht_pos, abs_neg, hy₀_abs] at h
        simp only [RiemannZeta.critPt_def, u, Complex.add_im, Complex.sub_im, Complex.one_im,
          Complex.div_ofNat_im, zero_div, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add, zero_sub]
        linarith
      have him1_hi : 1 + |(RiemannZeta.critPt t + u).im| ≤ 2 * (1 + t) := by
        have htri := abs_add_le t y₀; rw [abs_of_pos ht_pos, hy₀_abs] at htri
        simp [RiemannZeta.critPt_def, u]; linarith
      have him2_hi : 1 + |(1 - RiemannZeta.critPt t + u).im| ≤ 2 * (1 + t) := by
        have htri := abs_add_le (-t) y₀; rw [abs_neg, abs_of_pos ht_pos, hy₀_abs] at htri
        simp [RiemannZeta.critPt_def, u]; linarith
      have hΛ1 := hΛ_bd (RiemannZeta.critPt t + u) hre1 (by linarith)
      have hΛ2 := hΛ_bd (1 - RiemannZeta.critPt t + u) hre2 (by linarith)
      have hexp_im : Real.exp (-Real.pi * |(RiemannZeta.critPt t + u).im| / 4) *
          Real.exp (-Real.pi * |(1 - RiemannZeta.critPt t + u).im| / 4) *
          Real.exp (Real.pi * t / 2) ≤ 1 := by
        have hsum : 2 * t ≤ |(RiemannZeta.critPt t + u).im| +
            |(1 - RiemannZeta.critPt t + u).im| := by
          have h := abs_sub (t + y₀) (-t + y₀)
          rw [show (t + y₀) - (-t + y₀) = 2 * t by ring, abs_of_pos (by linarith)] at h
          simpa [RiemannZeta.critPt_def, u] using h
        rw [← Real.exp_add, ← Real.exp_add]
        have hmul_pi := mul_le_mul_of_nonneg_left hsum Real.pi_pos.le
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hexp_u : ‖Complex.exp (u ^ 2 - (δ : ℂ) ^ 2)‖ ≤ Real.exp 1 * Real.exp (-t) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        have hre_sq : (u ^ 2 - (δ : ℂ) ^ 2).re = x ^ 2 - y₀ ^ 2 - δ ^ 2 := by
          dsimp only [u]; rw [sq, sq]; simp [Complex.mul_re]; ring
        have hx2 : x ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1.le, hx.2⟩)
        have hy2 : y₀ ^ 2 = t ^ 2 / 4 := by dsimp only [y₀]; rw [mul_pow, ← sq_abs ε, hε]; ring
        have ht2 : 4 * t ≤ t ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
        rw [hre_sq, hy2]
        exact Real.exp_le_exp.mpr (by linarith [sq_nonneg δ])
      have hpk_le : ‖shiftedPoleKernel δ u‖ ≤ 1 := by
        dsimp only [shiftedPoleKernel]
        have hd1 : (1 : ℝ) ≤ ‖u - (δ : ℂ)‖ := by
          have h := Complex.abs_im_le_norm (u - (δ : ℂ))
          have him : (u - (δ : ℂ)).im = y₀ := by simp [u]
          rw [him, hy₀_abs] at h; linarith
        have hd2 : (1 : ℝ) ≤ ‖u + (δ : ℂ)‖ := by
          have h := Complex.abs_im_le_norm (u + (δ : ℂ))
          have him : (u + (δ : ℂ)).im = y₀ := by simp [u]
          rw [him, hy₀_abs] at h; linarith
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        have htri := norm_add_le ((u - (δ : ℂ))⁻¹) ((u + (δ : ℂ))⁻¹)
        rw [norm_inv, norm_inv] at htri
        linarith [inv_le_one_of_one_le₀ hd1, inv_le_one_of_one_le₀ hd2]
      have hA_Λ_nn : 0 ≤ A_Λ := by dsimp [A_Λ]; linarith [le_max_right Aζ 0]
      have hrp1 : (1 + |(RiemannZeta.critPt t + u).im|) ^ A_Λ ≤
          (2 : ℝ) ^ A_Λ * (1 + t) ^ A_Λ := by
        rw [← Real.mul_rpow zero_le_two (by positivity)]
        exact Real.rpow_le_rpow (by positivity) him1_hi hA_Λ_nn
      have hrp2 : (1 + |(1 - RiemannZeta.critPt t + u).im|) ^ A_Λ ≤
          (2 : ℝ) ^ A_Λ * (1 + t) ^ A_Λ := by
        rw [← Real.mul_rpow zero_le_two (by positivity)]
        exact Real.rpow_le_rpow (by positivity) him2_hi hA_Λ_nn
      dsimp only [shiftedCompletedIntegrand]
      rw [norm_mul, norm_mul, norm_div, norm_mul, div_eq_mul_inv]
      have hprod_Λ : ‖completedRiemannZeta (RiemannZeta.critPt t + u)‖ *
            ‖completedRiemannZeta (1 - RiemannZeta.critPt t + u)‖ *
            ‖Gammaℝ (RiemannZeta.critPt t + (δ : ℂ)) *
              Gammaℝ (1 - RiemannZeta.critPt t + (δ : ℂ))‖⁻¹ ≤
          (2 * C_Λ ^ 2 * C_den * (2 : ℝ) ^ (2 * A_Λ)) * (1 + t) ^ (2 * A_Λ + 1 / 2) := by
        calc ‖completedRiemannZeta (RiemannZeta.critPt t + u)‖ *
              ‖completedRiemannZeta (1 - RiemannZeta.critPt t + u)‖ *
              ‖Gammaℝ (RiemannZeta.critPt t + (δ : ℂ)) *
                Gammaℝ (1 - RiemannZeta.critPt t + (δ : ℂ))‖⁻¹
            ≤ (C_Λ * ((2 : ℝ) ^ A_Λ * (1 + t) ^ A_Λ) *
                  Real.exp (-Real.pi * |(RiemannZeta.critPt t + u).im| / 4)) *
                (C_Λ * ((2 : ℝ) ^ A_Λ * (1 + t) ^ A_Λ) *
                  Real.exp (-Real.pi * |(1 - RiemannZeta.critPt t + u).im| / 4)) *
                (2 * C_den * (1 + t) ^ (1 / 2 : ℝ) * Real.exp (Real.pi * t / 2)) :=
              mul_le_mul
                (mul_le_mul
                  (hΛ1.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hrp1 (by positivity)) (Real.exp_pos _).le))
                  (hΛ2.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hrp2 (by positivity)) (Real.exp_pos _).le))
                  (norm_nonneg _) (by positivity))
                hden0_inv_le (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
          _ = (2 * C_Λ ^ 2 * C_den * ((2 : ℝ) ^ A_Λ * (2 : ℝ) ^ A_Λ)) *
                ((1 + t) ^ A_Λ * (1 + t) ^ A_Λ * (1 + t) ^ (1 / 2 : ℝ)) *
                (Real.exp (-Real.pi * |(RiemannZeta.critPt t + u).im| / 4) *
                  Real.exp (-Real.pi * |(1 - RiemannZeta.critPt t + u).im| / 4) *
                  Real.exp (Real.pi * t / 2)) := by ring
          _ ≤ (2 * C_Λ ^ 2 * C_den * (2 : ℝ) ^ (2 * A_Λ)) *
                (1 + t) ^ (2 * A_Λ + 1 / 2) * 1 := by
              rw [← Real.rpow_add two_pos, ← two_mul,
                ← Real.rpow_add (by positivity : 0 < 1 + t), ← two_mul,
                ← Real.rpow_add (by positivity : 0 < 1 + t)]
              exact mul_le_mul_of_nonneg_left hexp_im (by positivity)
          _ = (2 * C_Λ ^ 2 * C_den * (2 : ℝ) ^ (2 * A_Λ)) * (1 + t) ^ (2 * A_Λ + 1 / 2) :=
              mul_one _
      have ht_decay : (1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp (-t) ≤ B_hor / t := by
        rw [le_div_iff₀ ht_pos]
        have hB := hB_hor_bd t ht_pos.le
        rw [neg_one_mul] at hB
        have ht_le : t ≤ (1 + t) ^ (2 : ℝ) := by rw [Real.rpow_two, add_sq]; linarith [sq_nonneg t]
        calc (1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp (-t) * t
            ≤ (1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp (-t) * (1 + t) ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_left ht_le (by positivity)
          _ = ((1 + t) ^ (2 * A_Λ + 1 / 2) * (1 + t) ^ (2 : ℝ)) * Real.exp (-t) := by ring
          _ = (1 + t) ^ (2 * A_Λ + 5 / 2) * Real.exp (-t) := by
              rw [← Real.rpow_add (by positivity)]; congr 2; ring
          _ ≤ B_hor := hB
      calc _ ≤ ((2 * C_Λ ^ 2 * C_den * (2 : ℝ) ^ (2 * A_Λ)) * (1 + t) ^ (2 * A_Λ + 1 / 2)) *
              (Real.exp 1 * Real.exp (-t)) * 1 :=
            mul_le_mul (mul_le_mul hprod_Λ hexp_u (norm_nonneg _) (by positivity))
              hpk_le (norm_nonneg _) (by positivity)
        _ = (2 * C_Λ ^ 2 * C_den * (2 : ℝ) ^ (2 * A_Λ) * Real.exp 1) *
              ((1 + t) ^ (2 * A_Λ + 1 / 2) * Real.exp (-t)) := by ring
        _ ≤ (2 * C_Λ ^ 2 * C_den * (2 : ℝ) ^ (2 * A_Λ) * Real.exp 1) * (B_hor / t) :=
            mul_le_mul_of_nonneg_left ht_decay (by positivity)
        _ = M_hor := by
            dsimp only [M_hor, C_hor]
            field_simp [Real.pi_ne_zero, ht_pos.ne']
            ring
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      exact le_of_eq (by dsimp only [M_hor]; ring)
  have hcont_c1 : Continuous
      (fun y : ℝ ↦ shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    obtain ⟨hre1, hre2⟩ := re_critPt_one_add_mul_I t y
    have hs1_0 : RiemannZeta.critPt t + w ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hre1; norm_num at hre1
    have hs1_1 : RiemannZeta.critPt t + w ≠ 1 := fun h ↦ by
      rw [h, Complex.one_re] at hre1; norm_num at hre1
    have hs2_0 : 1 - RiemannZeta.critPt t + w ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hre2; norm_num at hre2
    have hs2_1 : 1 - RiemannZeta.critPt t + w ≠ 1 := fun h ↦ by
      rw [h, Complex.one_re] at hre2; norm_num at hre2
    have hd1 : DifferentiableAt ℂ
        (fun z : ℂ ↦ completedRiemannZeta (RiemannZeta.critPt t + z)) w :=
      ((TauCeti.analyticAt_completedRiemannZeta hs1_0 hs1_1).differentiableAt).comp w
        ((differentiableAt_const _).add differentiableAt_id)
    have hd2 : DifferentiableAt ℂ
        (fun z : ℂ ↦ completedRiemannZeta (1 - RiemannZeta.critPt t + z)) w :=
      ((TauCeti.analyticAt_completedRiemannZeta hs2_0 hs2_1).differentiableAt).comp w
        ((differentiableAt_const _).add differentiableAt_id)
    have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2 - (δ : ℂ) ^ 2)) w :=
      Complex.differentiable_exp.differentiableAt.comp w
        ((differentiableAt_id.pow 2).sub_const _)
    have hw_m : w - (δ : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [w] at this; linarith
    have hw_p : w + (δ : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [w] at this; linarith
    have hd4 : DifferentiableAt ℂ (shiftedPoleKernel δ) w := by
      unfold shiftedPoleKernel
      exact (differentiableAt_const _).mul
        (((by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ u - (δ : ℂ)) w).inv hw_m).add
          ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ u + (δ : ℂ)) w).inv hw_p))
    exact ((((hd1.mul hd2).div_const _).mul hd3).mul hd4).continuousAt.comp
      (f := fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
  have hnorm_c1 : ∀ y : ℝ,
      ‖shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1) * (1 + t + |y|) * Real.exp (-(y ^ 2)) := by
    intro y
    rw [shiftedCompleted_one_add_mul_I_eq ht hδ0.le hδ_quarter y]
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hz_prod := hZ32_def ▸ norm_zeta_critPt_prod_le t y
    have hexp_w := norm_exp_one_add_mul_I_sq_sub_le y δ
    have hpk := norm_shiftedPoleKernel_one_add_mul_I_le hδ_abs y
    have hgr := hgr_bd t y (by linarith)
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖RiemannZeta.gammaRatio t w‖ * ‖(RiemannZeta.gammaRatio t (δ : ℂ))⁻¹‖ *
          ‖riemannZeta (RiemannZeta.critPt t + w) *
            riemannZeta (1 - RiemannZeta.critPt t + w)‖ *
          ‖Complex.exp (w ^ 2 - (δ : ℂ) ^ 2)‖ * ‖shiftedPoleKernel δ w‖
        ≤ (C_gr * (1 + t + |y|)) * 2 * (Z32 ^ 2 + 1) *
            (Real.exp 1 * Real.exp (-(y ^ 2))) * 2 :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul (mul_le_mul hgr hinv_gr_le2 (norm_nonneg _) (by positivity))
                hz_prod (norm_nonneg _) (by positivity))
              hexp_w (norm_nonneg _) (by positivity))
            hpk (norm_nonneg _) (by positivity)
      _ = (4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1) * (1 + t + |y|) * Real.exp (-(y ^ 2)) := by ring
  have hint_c1 : Integrable
      (fun y : ℝ ↦ shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)) volume := by
    have hdom : Integrable (fun y : ℝ ↦
        (4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1 * (2 + t)) *
          ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2)))) volume := hdom_y3.const_mul _
    refine hdom.mono' hcont_c1.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hy_le : 1 + t + |y| ≤ (2 + t) * (1 + |y| ^ 3) := by
      have h1 : (2 + t) * (1 + |y| ^ 3) = 2 + t + 2 * |y| ^ 3 + t * |y| ^ 3 := by ring
      rw [h1]
      have htnn : 0 ≤ t * |y| ^ 3 := mul_nonneg ht_pos.le (pow_nonneg (abs_nonneg y) 3)
      rcases le_or_gt |y| 1 with hy1 | hy1
      · linarith [pow_nonneg (abs_nonneg y) 3]
      · have hy3 : |y| ≤ |y| ^ 3 := by
          have : 1 ≤ |y| ^ 2 := one_le_pow₀ hy1.le
          have hmul := mul_le_mul_of_nonneg_left this (abs_nonneg y)
          rwa [mul_one, ← pow_succ'] at hmul
        linarith [pow_nonneg (abs_nonneg y) 3]
    have hexp_le : Real.exp (-(y ^ 2)) ≤ Real.exp (-(y ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg y])
    exact (hnorm_c1 y).trans (by
      calc (4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1) * (1 + t + |y|) * Real.exp (-(y ^ 2))
          ≤ (4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1) *
              ((2 + t) * (1 + |y| ^ 3)) * Real.exp (-(y ^ 2 / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hy_le (by positivity))
              hexp_le (Real.exp_pos _).le (by positivity)
        _ = (4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1 * (2 + t)) *
              ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by ring)
  have herr_contour : |‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re| ≤
      (C_hor + C_tail1) / t := by
    let f1 : ℝ → ℂ := fun y ↦ shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)
    let I_mid : ℂ := ∫ y in (-(t / 2))..(t / 2), f1 y
    let H_bot : ℂ := ∫ x in (-1 : ℝ)..1,
      shiftedCompletedIntegrand t δ ((x : ℂ) + ((-(t / 2) : ℝ) : ℂ) * Complex.I)
    let H_top : ℂ := ∫ x in (-1 : ℝ)..1,
      shiftedCompletedIntegrand t δ ((x : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)
    have hrect_split :
        RiemannZeta.rectInt (shiftedCompletedIntegrand t δ) (-1) 1 (-(t / 2)) (t / 2) =
          (H_bot - H_top) + 2 * Complex.I * I_mid := by
      rw [RiemannZeta.rectInt_def]
      have hcast1 : ((1 : ℝ) : ℂ) = (1 : ℂ) := Complex.ofReal_one
      have hl := hleft_eq
      rw [hcast1] at hl
      simp only [H_bot, H_top, I_mid, f1, hcast1, hl]
      ring
    rw [hrect_eq] at hrect_split
    have h2piI_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    have hmid_id : ((‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) -
        ((Real.pi⁻¹ : ℝ) : ℂ) * I_mid =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (H_bot - H_top) := by
      have h := congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) hrect_split
      rw [inv_mul_cancel_left₀ h2piI_ne] at h
      have hmid_c : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * Complex.I * I_mid) =
          ((Real.pi⁻¹ : ℝ) : ℂ) * I_mid := by
        push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [mul_add, hmid_c] at h
      linear_combination h
    have hmid_re : |‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
        (((Real.pi⁻¹ : ℝ) : ℂ) * I_mid).re| ≤ C_hor / t := by
      have hre := congrArg Complex.re hmid_id
      rw [Complex.sub_re, Complex.ofReal_re] at hre
      rw [hre]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hb_bot := hhor_edge_le (-1) (by norm_num)
      have hb_top := hhor_edge_le 1 (by norm_num)
      simp only [neg_one_mul, one_mul] at hb_bot hb_top
      have htri := (norm_sub_le H_bot H_top).trans (add_le_add hb_bot hb_top)
      calc (2 * Real.pi)⁻¹ * ‖H_bot - H_top‖
          ≤ (2 * Real.pi)⁻¹ * ((Real.pi * C_hor) / t + (Real.pi * C_hor) / t) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = C_hor / t := by field_simp [Real.pi_ne_zero, ht_pos.ne']; ring
    have htail_norm : ‖(∫ y : ℝ, f1 y) - I_mid‖ ≤ (Real.pi * C_tail1) / t := by
      have hle_ab : -(t / 2) ≤ t / 2 := by linarith
      have hpart := integral_add_compl (s := Set.Ioc (-(t / 2)) (t / 2))
        measurableSet_Ioc hint_c1
      have hsub_eq : (∫ y : ℝ, f1 y) - I_mid =
          ∫ y in (Set.Ioc (-(t / 2)) (t / 2))ᶜ, f1 y := by
        dsimp only [I_mid]
        rw [intervalIntegral.integral_of_le hle_ab, ← hpart]
        ring
      rw [hsub_eq]
      have hdom_t : Integrable (fun y : ℝ ↦
          ((4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1 * B_200) / t) *
            ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2)))) volume := hdom_y3.const_mul _
      have hpt_compl : ∀ y ∈ (Set.Ioc (-(t / 2)) (t / 2))ᶜ,
          ‖f1 y‖ ≤ ((4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1 * B_200) / t) *
            ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by
        intro y hy
        rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
        have hy_ge : t / 2 ≤ |y| := by
          rcases hy with h1 | h2
          · linarith [neg_le_abs y]
          · exact h2.le.trans (le_abs_self y)
        have hy2_ge : t / 100 ≤ y ^ 2 := by
          have hp := pow_le_pow_left₀ (by positivity) hy_ge 2
          rw [sq_abs, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
          have ht4 : t / 100 ≤ t ^ 2 / 4 := by
            rw [div_le_div_iff₀ (by norm_num) (by norm_num), sq]
            have := mul_le_mul_of_nonneg_right ht ht_pos.le
            linarith
          exact ht4.trans hp
        have hexp_sp : Real.exp (-(y ^ 2)) ≤
            Real.exp (-(1 / 200) * t) * Real.exp (-(y ^ 2 / 2)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hy_prod : 1 + t + |y| ≤ (1 + t) * (1 + |y| ^ 3) := by
          have hy1 : 1 ≤ |y| := by linarith
          have hy3 : |y| ≤ |y| ^ 3 := by
            have : 1 ≤ |y| ^ 2 := one_le_pow₀ hy1
            have hmul := mul_le_mul_of_nonneg_left this (abs_nonneg y)
            rwa [mul_one, ← pow_succ'] at hmul
          have h1 : (1 + t) * (1 + |y| ^ 3) = 1 + t + |y| ^ 3 + t * |y| ^ 3 := by ring
          rw [h1]; linarith [mul_nonneg ht_pos.le (pow_nonneg (abs_nonneg y) 3)]
        have ht_exp : (1 + t) * Real.exp (-(1 / 200) * t) ≤ B_200 / t := by
          rw [le_div_iff₀ ht_pos]
          have h := hB_200_bd t ht_pos.le
          rw [Real.rpow_two] at h
          have ht_sq : (1 + t) * t ≤ (1 + t) ^ 2 := by rw [add_sq]; linarith [sq_nonneg t]
          calc (1 + t) * Real.exp (-(1 / 200) * t) * t
              = ((1 + t) * t) * Real.exp (-(1 / 200) * t) := by ring
            _ ≤ (1 + t) ^ 2 * Real.exp (-(1 / 200) * t) :=
                mul_le_mul_of_nonneg_right ht_sq (Real.exp_pos _).le
            _ ≤ B_200 := h
        exact (hnorm_c1 y).trans (by
          calc (4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1) * (1 + t + |y|) * Real.exp (-(y ^ 2))
              ≤ (4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1) * ((1 + t) * (1 + |y| ^ 3)) *
                  (Real.exp (-(1 / 200) * t) * Real.exp (-(y ^ 2 / 2))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hy_prod (by positivity))
                  hexp_sp (Real.exp_pos _).le (by positivity)
            _ = (4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1) *
                  ((1 + t) * Real.exp (-(1 / 200) * t)) *
                  ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by ring
            _ ≤ (4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1) * (B_200 / t) *
                  ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ht_exp (by positivity)) (by positivity)
            _ = ((4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1 * B_200) / t) *
                  ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by ring)
      have h1 := norm_integral_le_integral_norm
        (f := f1) (μ := volume.restrict (Set.Ioc (-(t / 2)) (t / 2))ᶜ)
      have h2 := setIntegral_mono_on hint_c1.norm.integrableOn hdom_t.integrableOn
        measurableSet_Ioc.compl hpt_compl
      have h3 := setIntegral_le_integral (s := (Set.Ioc (-(t / 2)) (t / 2))ᶜ) hdom_t
        (Eventually.of_forall fun _ ↦ by positivity)
      have h4 : (∫ y : ℝ, ((4 * C_gr * (Z32 ^ 2 + 1) * Real.exp 1 * B_200) / t) *
          ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2)))) = (Real.pi * C_tail1) / t := by
        rw [integral_const_mul, ← hI_y3_def]
        dsimp only [C_tail1]
        field_simp [Real.pi_ne_zero, ht_pos.ne']
      exact h1.trans (h2.trans (h3.trans_eq h4))
    have htail_re : |(((Real.pi⁻¹ : ℝ) : ℂ) * I_mid).re -
        (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, f1 y).re| ≤ C_tail1 / t := by
      rw [← Complex.sub_re, ← mul_sub]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev]
      calc Real.pi⁻¹ * ‖(∫ y : ℝ, f1 y) - I_mid‖
          ≤ Real.pi⁻¹ * ((Real.pi * C_tail1) / t) :=
            mul_le_mul_of_nonneg_left htail_norm (by positivity)
        _ = C_tail1 / t := by field_simp [Real.pi_ne_zero, ht_pos.ne']
    have htri := abs_sub_le
      (‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
      ((((Real.pi⁻¹ : ℝ) : ℂ) * I_mid).re)
      ((((Real.pi⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, f1 y).re)
    calc _ ≤ C_hor / t + C_tail1 / t := by linarith
      _ = (C_hor + C_tail1) / t := by ring
  exact ⟨hint_c1, herr_contour.trans (div_le_div_of_nonneg_right (by linarith) ht_pos.le)⟩

private lemma exists_abs_completed_sub_approx_le :
    ∃ C_st : ℝ, 0 < C_st ∧ ∀ (t δ : ℝ), 200 ≤ t → 0 < δ → δ ≤ 1 / 6 →
      Integrable
        (fun y : ℝ ↦ shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)) volume →
      |(((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re -
        (((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re| ≤
      C_st / t := by
  obtain ⟨C_gr, _, hgr_bd⟩ := RiemannZeta.exists_norm_gammaRatio_one_add_mul_I_le
  obtain ⟨B_200, _, hB_200_bd⟩ :=
    RiemannZeta.exists_rpow_mul_exp_neg_le (A := 2) (η := 1 / 200) (by norm_num)
  obtain ⟨Z32, hZ32_def⟩ : ∃ v : ℝ, v = (riemannZeta (3 / 2)).re := ⟨_, rfl⟩
  have hZ32_nn : 0 ≤ Z32 := hZ32_def ▸ (norm_nonneg _).trans (norm_zeta_three_halves_le 0)
  have hdom_y3 := integrable_y3_exp_half_sq
  obtain ⟨I_y3, hI_y3_def⟩ : ∃ v : ℝ,
      v = ∫ y : ℝ, (1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2)) := ⟨_, rfl⟩
  have hI_y3_nn : 0 ≤ I_y3 := hI_y3_def ▸ integral_nonneg fun _ ↦ by positivity
  let K_st : ℝ := 2 * (Z32 ^ 2 + 1) * Real.exp 1 * (max 480 (2 * (C_gr + 1) * B_200) + 160)
  refine ⟨Real.pi⁻¹ * K_st * I_y3 + 1, by positivity, fun t δ ht hδ0 hδ1 hint_c1 ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hδ_quarter : δ ≤ 1 / 4 := by linarith
  have hδ_abs : |δ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨_, hinv_gr⟩ := norm_inv_gammaRatio_real_sub_rpow_le ht hδ0.le hδ_quarter
  have hinv_gr_le2 : ‖(RiemannZeta.gammaRatio t (δ : ℂ))⁻¹‖ ≤ 2 := by
    have htri := norm_sub_norm_le ((RiemannZeta.gammaRatio t (δ : ℂ))⁻¹)
      ((((t / (2 * Real.pi)) ^ (-δ) : ℝ) : ℂ))
    have hrp1 : ‖(((t / (2 * Real.pi)) ^ (-δ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]) (by linarith)
    have h160 : 160 / t ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hint_a1 := integrable_shiftedApproxIntegrand_one ht_pos hδ_abs
  have herr_stirling : |(((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re -
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re| ≤
      (Real.pi⁻¹ * K_st * I_y3) / t := by
    have hsub_re : (((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re -
        (((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re =
        (((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, (shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I) -
            shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I))).re := by
      rw [integral_sub hint_c1 hint_a1, mul_sub, Complex.sub_re]
    rw [hsub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpt_st : ∀ y : ℝ,
        ‖shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I) -
            shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (K_st / t) * ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by
      intro y
      rw [shiftedCompleted_one_add_mul_I_eq ht hδ0.le hδ_quarter y]
      set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
      have hw_re : w.re = 1 := by
        simp only [w, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im]; ring
      have hcpow_split : ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (w - (δ : ℂ)) =
          ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w * (((t / (2 * Real.pi)) ^ (-δ) : ℝ) : ℂ) := by
        rw [sub_eq_add_neg,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by positivity)),
          ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
      dsimp only [shiftedApproxIntegrand]
      rw [hcpow_split]
      obtain ⟨g_err, hg_err_def⟩ : ∃ v : ℂ,
          v = (RiemannZeta.gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w) *
              (RiemannZeta.gammaRatio t (δ : ℂ))⁻¹ +
            ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w *
              ((RiemannZeta.gammaRatio t (δ : ℂ))⁻¹ -
                (((t / (2 * Real.pi)) ^ (-δ) : ℝ) : ℂ)) := ⟨_, rfl⟩
      have hfac : RiemannZeta.gammaRatio t w * (RiemannZeta.gammaRatio t (δ : ℂ))⁻¹ *
            (riemannZeta (RiemannZeta.critPt t + w) *
              riemannZeta (1 - RiemannZeta.critPt t + w)) *
            Complex.exp (w ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ w -
          ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w * (((t / (2 * Real.pi)) ^ (-δ) : ℝ) : ℂ) *
            (riemannZeta (RiemannZeta.critPt t + w) *
              riemannZeta (1 - RiemannZeta.critPt t + w)) *
            Complex.exp (w ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ w =
          g_err * (riemannZeta (RiemannZeta.critPt t + w) *
              riemannZeta (1 - RiemannZeta.critPt t + w)) *
            Complex.exp (w ^ 2 - (δ : ℂ) ^ 2) * shiftedPoleKernel δ w := by rw [hg_err_def]; ring
      rw [hfac, norm_mul, norm_mul, norm_mul]
      have hz_prod := hZ32_def ▸ norm_zeta_critPt_prod_le t y
      have hexp_w := norm_exp_one_add_mul_I_sq_sub_le y δ
      have hpk := norm_shiftedPoleKernel_one_add_mul_I_le hδ_abs y
      have hA0_B : ‖((t / (2 * Real.pi) : ℝ) : ℂ) ^ w *
          ((RiemannZeta.gammaRatio t (δ : ℂ))⁻¹ - (((t / (2 * Real.pi)) ^ (-δ) : ℝ) : ℂ))‖ ≤
          160 * (1 + |y| ^ 3) / t := by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hw_re, Real.rpow_one]
        have ht_le : t / (2 * Real.pi) ≤ t :=
          div_le_self ht_pos.le (by linarith [Real.two_le_pi])
        have h1_le : (1 : ℝ) ≤ 1 + |y| ^ 3 := by linarith [pow_nonneg (abs_nonneg y) 3]
        calc t / (2 * Real.pi) *
              ‖(RiemannZeta.gammaRatio t (δ : ℂ))⁻¹ - (((t / (2 * Real.pi)) ^ (-δ) : ℝ) : ℂ)‖
            ≤ t * (160 / t ^ 2) := mul_le_mul ht_le hinv_gr (norm_nonneg _) ht_pos.le
          _ = 160 * 1 / t := by field_simp [ht_pos.ne']
          _ ≤ 160 * (1 + |y| ^ 3) / t := div_le_div_of_nonneg_right (by linarith) ht_pos.le
      have htri_g : ‖g_err‖ ≤ ‖RiemannZeta.gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖ *
          ‖(RiemannZeta.gammaRatio t (δ : ℂ))⁻¹‖ + 160 * (1 + |y| ^ 3) / t := by
        rw [hg_err_def]
        have h := norm_add_le
          ((RiemannZeta.gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w) *
            (RiemannZeta.gammaRatio t (δ : ℂ))⁻¹)
          (((t / (2 * Real.pi) : ℝ) : ℂ) ^ w *
            ((RiemannZeta.gammaRatio t (δ : ℂ))⁻¹ - (((t / (2 * Real.pi)) ^ (-δ) : ℝ) : ℂ)))
        rw [norm_mul] at h; exact h.trans (add_le_add le_rfl hA0_B)
      rcases le_or_gt |y| (√t / 10) with hy_sm | hy_lg
      · have hgr_diff := RiemannZeta.norm_gammaRatio_one_add_mul_I_sub_cpow_le ht hy_sm
        have hsum_gr : ‖g_err‖ ≤
            (max 480 (2 * (C_gr + 1) * B_200) + 160) * (1 + |y| ^ 3) / t := by
          have h1 := mul_le_mul hgr_diff hinv_gr_le2 (norm_nonneg _) (by positivity)
          have hmax : (480 : ℝ) ≤ max 480 (2 * (C_gr + 1) * B_200) := le_max_left _ _
          have hnum : 240 * (1 + |y| ^ 3) / t * 2 + 160 * (1 + |y| ^ 3) / t ≤
              (max 480 (2 * (C_gr + 1) * B_200) + 160) * (1 + |y| ^ 3) / t := by
            rw [show 240 * (1 + |y| ^ 3) / t * 2 + 160 * (1 + |y| ^ 3) / t =
              (480 + 160) * (1 + |y| ^ 3) / t by ring]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ht_pos.le
          linarith
        have hexp_half : Real.exp (-(y ^ 2)) ≤ Real.exp (-(y ^ 2 / 2)) :=
          Real.exp_le_exp.mpr (by linarith [sq_nonneg y])
        calc _ ≤ ((max 480 (2 * (C_gr + 1) * B_200) + 160) * (1 + |y| ^ 3) / t) *
                (Z32 ^ 2 + 1) * (Real.exp 1 * Real.exp (-(y ^ 2 / 2))) * 2 :=
              mul_le_mul
                (mul_le_mul (mul_le_mul hsum_gr hz_prod (norm_nonneg _) (by positivity))
                  (hexp_w.trans (mul_le_mul_of_nonneg_left hexp_half (Real.exp_pos _).le))
                  (norm_nonneg _) (by positivity))
                hpk (norm_nonneg _) (by positivity)
          _ = (K_st / t) * ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by dsimp only [K_st]; ring
      · have hy2_gt : t / 100 ≤ y ^ 2 := by
          have hp := pow_le_pow_left₀ (by positivity) hy_lg.le 2
          rw [sq_abs, div_pow, Real.sq_sqrt ht_pos.le, show (10 : ℝ) ^ 2 = 100 by norm_num] at hp
          exact hp
        have hgr_lg : ‖RiemannZeta.gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖ ≤
            (C_gr + 1) * (1 + t) * (1 + |y| ^ 3) := by
          have htri := norm_sub_le
            (RiemannZeta.gammaRatio t w) (((t / (2 * Real.pi) : ℝ) : ℂ) ^ w)
          have h1 := hgr_bd t y (by linarith)
          have h2 : ‖((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖ ≤ t := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hw_re, Real.rpow_one]
            exact div_le_self ht_pos.le (by linarith [Real.two_le_pi])
          have hy_y3 : |y| ≤ |y| ^ 3 := by
            have h1y : 1 ≤ y ^ 2 := by linarith
            have hmul := mul_le_mul_of_nonneg_left h1y (abs_nonneg y)
            rwa [mul_one, ← sq_abs, ← pow_succ'] at hmul
          have hty : 1 + t + |y| ≤ (1 + t) * (1 + |y| ^ 3) := by
            have hmul : (1 + t) * (1 + |y| ^ 3) = 1 + t + |y| ^ 3 + t * |y| ^ 3 := by ring
            rw [hmul]; linarith [mul_nonneg ht_pos.le (pow_nonneg (abs_nonneg y) 3)]
          have hc1 : C_gr * (1 + t + |y|) + t ≤ (C_gr + 1) * (1 + t + |y|) := by
            have : C_gr * (1 + t + |y|) + (1 + t + |y|) = (C_gr + 1) * (1 + t + |y|) := by ring
            linarith [abs_nonneg y]
          calc ‖RiemannZeta.gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖
              ≤ (C_gr + 1) * (1 + t + |y|) := by linarith
            _ ≤ (C_gr + 1) * ((1 + t) * (1 + |y| ^ 3)) :=
                mul_le_mul_of_nonneg_left hty (by positivity)
            _ = (C_gr + 1) * (1 + t) * (1 + |y| ^ 3) := by ring
        have hexp_sp : Real.exp (-(y ^ 2)) ≤
            Real.exp (-(1 / 200) * t) * Real.exp (-(y ^ 2 / 2)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have ht_exp : (1 + t) * Real.exp (-(1 / 200) * t) ≤ B_200 / t := by
          rw [le_div_iff₀ ht_pos]
          have h := hB_200_bd t ht_pos.le
          rw [Real.rpow_two] at h
          have ht_sq : (1 + t) * t ≤ (1 + t) ^ 2 := by rw [add_sq]; linarith [sq_nonneg t]
          calc (1 + t) * Real.exp (-(1 / 200) * t) * t
              = ((1 + t) * t) * Real.exp (-(1 / 200) * t) := by ring
            _ ≤ (1 + t) ^ 2 * Real.exp (-(1 / 200) * t) :=
                mul_le_mul_of_nonneg_right ht_sq (Real.exp_pos _).le
            _ ≤ B_200 := h
        have h1 := mul_le_mul hgr_lg hinv_gr_le2 (norm_nonneg _) (by positivity)
        have hexp_le1 : Real.exp (-(1 / 200) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hcomb_gr : ‖g_err‖ * Real.exp (-(1 / 200) * t) ≤
            (max 480 (2 * (C_gr + 1) * B_200) + 160) * (1 + |y| ^ 3) / t := by
          have hterm1 : (C_gr + 1) * (1 + t) * (1 + |y| ^ 3) * 2 * Real.exp (-(1 / 200) * t) ≤
              (2 * (C_gr + 1) * B_200) * (1 + |y| ^ 3) / t := by
            calc (C_gr + 1) * (1 + t) * (1 + |y| ^ 3) * 2 * Real.exp (-(1 / 200) * t)
                = (2 * (C_gr + 1) * (1 + |y| ^ 3)) * ((1 + t) * Real.exp (-(1 / 200) * t)) := by
                  ring
              _ ≤ (2 * (C_gr + 1) * (1 + |y| ^ 3)) * (B_200 / t) :=
                  mul_le_mul_of_nonneg_left ht_exp (by positivity)
              _ = (2 * (C_gr + 1) * B_200) * (1 + |y| ^ 3) / t := by ring
          have hterm2 : (160 * (1 + |y| ^ 3) / t) * Real.exp (-(1 / 200) * t) ≤
              160 * (1 + |y| ^ 3) / t := mul_le_of_le_one_right (by positivity) hexp_le1
          have hmax : 2 * (C_gr + 1) * B_200 ≤ max 480 (2 * (C_gr + 1) * B_200) := le_max_right _ _
          have hmax_mul : (2 * (C_gr + 1) * B_200) * (1 + |y| ^ 3) / t ≤
              max 480 (2 * (C_gr + 1) * B_200) * (1 + |y| ^ 3) / t :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmax (by positivity)) ht_pos.le
          have hm := mul_le_mul_of_nonneg_right (htri_g.trans (add_le_add h1 le_rfl))
            (Real.exp_pos (-(1 / 200) * t)).le
          rw [add_mul] at hm
          calc _ ≤ max 480 (2 * (C_gr + 1) * B_200) * (1 + |y| ^ 3) / t +
                  160 * (1 + |y| ^ 3) / t := by linarith
            _ = (max 480 (2 * (C_gr + 1) * B_200) + 160) * (1 + |y| ^ 3) / t := by ring
        calc _ ≤ ‖g_err‖ * (Z32 ^ 2 + 1) *
                (Real.exp 1 * (Real.exp (-(1 / 200) * t) * Real.exp (-(y ^ 2 / 2)))) * 2 :=
              mul_le_mul
                (mul_le_mul (mul_le_mul le_rfl hz_prod (norm_nonneg _) (by positivity))
                  (hexp_w.trans (mul_le_mul_of_nonneg_left hexp_sp (Real.exp_pos _).le))
                  (norm_nonneg _) (by positivity))
                hpk (norm_nonneg _) (by positivity)
          _ = (‖g_err‖ * Real.exp (-(1 / 200) * t)) *
                (2 * (Z32 ^ 2 + 1) * Real.exp 1 * Real.exp (-(y ^ 2 / 2))) := by ring
          _ ≤ ((max 480 (2 * (C_gr + 1) * B_200) + 160) * (1 + |y| ^ 3) / t) *
                (2 * (Z32 ^ 2 + 1) * Real.exp 1 * Real.exp (-(y ^ 2 / 2))) :=
              mul_le_mul_of_nonneg_right hcomb_gr (by positivity)
          _ = (K_st / t) * ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by dsimp [K_st]; ring
    have hint_le : (∫ y : ℝ, ‖shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I) -
        shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)‖) ≤ (K_st / t) * I_y3 := by
      have h := integral_mono (hint_c1.sub hint_a1).norm (hdom_y3.const_mul (K_st / t)) hpt_st
      rwa [integral_const_mul, ← hI_y3_def] at h
    calc Real.pi⁻¹ * ‖∫ y : ℝ, (shiftedCompletedIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I) -
            shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ Real.pi⁻¹ * ((K_st / t) * I_y3) :=
          mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hint_le)
            (by positivity)
      _ = (Real.pi⁻¹ * K_st * I_y3) / t := by ring
  exact herr_stirling.trans (div_le_div_of_nonneg_right (by linarith) ht_pos.le)

/-- Pointwise `O(1 / t)` vertical-line approximation for `‖riemannZeta ((1 / 2 + δ) + t * I)‖ ^ 2`
across `t ≥ 200` and `0 < δ ≤ 1 / 6`. -/
theorem exists_abs_zeta_shifted_sq_sub_approx_le :
    ∃ C_sh : ℝ, 0 < C_sh ∧ ∀ (t δ : ℝ), 200 ≤ t → 0 < δ → δ ≤ 1 / 6 →
      |‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
        (((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, shiftedApproxIntegrand t δ ((1 : ℂ) + (y : ℂ) * Complex.I)).re| ≤
      C_sh / t := by
  obtain ⟨C_c1, hC_c1, hc1⟩ := exists_abs_zeta_shifted_sq_sub_completed_le
  obtain ⟨C_st, hC_st, hst⟩ := exists_abs_completed_sub_approx_le
  refine ⟨C_c1 + C_st, by positivity, fun t δ ht hδ0 hδ1 ↦ ?_⟩
  obtain ⟨hint_c1, herr1⟩ := hc1 t δ ht hδ0 hδ1
  have herr2 := hst t δ ht hδ0 hδ1 hint_c1
  exact ((abs_sub_le _ _ _).trans (add_le_add herr1 herr2)).trans_eq (add_div _ _ _).symm
end PaperLib.LSeries
