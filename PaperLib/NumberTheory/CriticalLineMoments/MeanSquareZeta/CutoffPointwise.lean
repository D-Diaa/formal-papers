module

public import PaperLib.NumberTheory.CriticalLineMoments.OffDiagonalSum

import PaperLib.NumberTheory.CriticalLineMoments.GaussianStirling
import PaperLib.NumberTheory.CriticalLineMoments.MellinContour
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Pointwise Gaussian-Mellin Dirichlet Decomposition on the Critical Line

This module proves the pointwise `O(1 / t)` Gaussian-Mellin Dirichlet-series decomposition of
`‖ζ(1/2 + it)‖^2` for `t ≥ 200`, expressing `‖ζ(1/2 + it)‖^2` as `diagonalCutoffSum t` plus four
times the real part of `∑' p, offDiagonalCutoffTerm p t` up to `O(1 / t)`.

## Main declarations

- `RiemannZeta.exists_abs_zeta_sq_sub_cutoffSums_le`: pointwise `O(1 / t)` decomposition of
  `‖ζ(1/2 + it)‖^2` into `diagonalCutoffSum t + 4 * (∑' p, offDiagonalCutoffTerm p t).re` for all
  `t ≥ 200`.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped ComplexConjugate
open PaperLib.RiemannZeta (gaussianCutoff gaussianCutoff_def gaussianCutoff_eq_ofReal_re
  diagonalCutoffSum diagonalCutoffSum_def)

namespace RiemannZeta

private noncomputable def pointwiseApproxIntegrand (t : ℝ) (w : ℂ) : ℂ :=
  ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w *
    (riemannZeta (critPt t + w) * riemannZeta (1 - critPt t + w)) *
    (Complex.exp (w ^ 2) / w)

private lemma one_le_norm_one_add_mul_I_pt (y : ℝ) :
    (1 : ℝ) ≤ ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ := by
  have hre : ((1 : ℂ) + (y : ℂ) * Complex.I).re = 1 := by simp
  have habs : |((1 : ℂ) + (y : ℂ) * Complex.I).re| = 1 := by
    rw [hre]
    norm_num
  calc (1 : ℝ) = |((1 : ℂ) + (y : ℂ) * Complex.I).re| := habs.symm
    _ ≤ ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _

private lemma norm_zeta_three_halves_vertical_le (u : ℝ) :
    ‖riemannZeta ((3 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ≤ (riemannZeta (3 / 2)).re := by
  have hhas : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
      (riemannZeta (3 / 2)).re := by
    simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3 / 2) (by norm_num)
  set s : ℂ := (3 / 2 : ℂ) + (u : ℂ) * Complex.I
  have hsre : 1 < s.re := by
    simp only [s, add_re, div_ofNat_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_self, add_zero]
    norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsre]
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_eq : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [one_div, norm_inv, hn_eq,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, show s.re = (3 / 2 : ℝ) by simp [s],
      ← Real.rpow_neg hn_pos.le]
  have hsum_norm : Summable (fun n : ℕ ↦ ‖1 / ((n : ℂ) + 1) ^ s‖) :=
    hhas.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((Summable.tsum_le_tsum hterm hsum_norm hhas.summable).trans_eq hhas.tsum_eq)

private lemma integrable_pointwiseApproxIntegrand_one {t : ℝ} (ht : 0 < t) :
    Integrable
      (fun y : ℝ ↦ pointwiseApproxIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) volume := by
  let Z32 : ℝ := (riemannZeta (3 / 2)).re
  have hZ32_nn : 0 ≤ Z32 := (norm_nonneg _).trans (norm_zeta_three_halves_vertical_le 0)
  have hdom : Integrable
      (fun y : ℝ ↦ (Z32 ^ 2 * (t / (2 * Real.pi)) * Real.exp 1) * Real.exp (-1 * y ^ 2)) volume :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  have hcont : Continuous
      (fun y : ℝ ↦ pointwiseApproxIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp [w] at hre
    have hre1 : (critPt t + w).re = 3 / 2 := by
      rw [critPt_add_one_add_mul_I]
      simp
    have hre2 : (1 - critPt t + w).re = 3 / 2 := by
      rw [one_sub_critPt_add_one_add_mul_I]
      simp
    have hs1 : critPt t + w ≠ 1 := fun h ↦ by
      rw [h] at hre1
      norm_num at hre1
    have hs2 : 1 - critPt t + w ≠ 1 := fun h ↦ by
      rw [h] at hre2
      norm_num at hre2
    have hc_pow : DifferentiableAt ℂ
        (fun z : ℂ ↦ ((t / (2 * Real.pi) : ℝ) : ℂ) ^ z) w := by
      have heq : (fun z : ℂ ↦ ((t / (2 * Real.pi) : ℝ) : ℂ) ^ z) =
          fun z : ℂ ↦ Complex.exp ((Real.log (t / (2 * Real.pi)) : ℂ) * z) := by
        ext z
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
          ← Complex.ofReal_log (by positivity)]
      rw [heq]
      exact Complex.differentiable_exp.differentiableAt.comp w
        ((differentiableAt_const _).mul differentiableAt_id)
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (critPt t + z)) w :=
      (differentiableAt_riemannZeta hs1).comp w
        ((differentiableAt_const _).add differentiableAt_id)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (1 - critPt t + z)) w :=
      (differentiableAt_riemannZeta hs2).comp w
        ((differentiableAt_const _).add differentiableAt_id)
    have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2) / z) w :=
      (Complex.differentiable_exp.differentiableAt.comp w
        (differentiableAt_id.pow 2)).div differentiableAt_id hw_ne
    exact ((hc_pow.mul (hd1.mul hd2)).mul hd3).continuousAt.comp
      (f := fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
  have hw_sq_re : (w ^ 2).re = 1 - y ^ 2 := by
    rw [sq]
    simp [w, Complex.mul_re]
    ring
  dsimp only [pointwiseApproxIntegrand]
  rw [norm_mul, norm_mul, norm_mul, norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    show w.re = 1 by simp [w], Real.rpow_one, Complex.norm_exp, hw_sq_re,
    show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-(y ^ 2)) by
      rw [sub_eq_add_neg, Real.exp_add]]
  have hz1 : ‖riemannZeta (critPt t + w)‖ ≤ Z32 := by
    rw [critPt_add_one_add_mul_I]
    exact norm_zeta_three_halves_vertical_le _
  have hz2 : ‖riemannZeta (1 - critPt t + w)‖ ≤ Z32 := by
    rw [one_sub_critPt_add_one_add_mul_I]
    exact norm_zeta_three_halves_vertical_le _
  have hdiv : Real.exp 1 * Real.exp (-(y ^ 2)) / ‖w‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) :=
    div_le_self (by positivity) (one_le_norm_one_add_mul_I_pt y)
  calc t / (2 * Real.pi) * (‖riemannZeta (critPt t + w)‖ * ‖riemannZeta (1 - critPt t + w)‖) *
        (Real.exp 1 * Real.exp (-(y ^ 2)) / ‖w‖)
      ≤ t / (2 * Real.pi) * (Z32 * Z32) * (Real.exp 1 * Real.exp (-(y ^ 2))) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hz1 hz2 (norm_nonneg _) hZ32_nn) (by positivity))
          hdiv (by positivity) (by positivity)
    _ = (Z32 ^ 2 * (t / (2 * Real.pi)) * Real.exp 1) * Real.exp (-1 * y ^ 2) := by
        rw [show -(y ^ 2) = -1 * y ^ 2 by ring]
        ring

private lemma exists_abs_completed_sub_pointwiseApprox_le :
    ∃ C_st : ℝ, 0 < C_st ∧ ∀ t : ℝ, 200 ≤ t →
      |(((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re -
        (((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, pointwiseApproxIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re| ≤
      C_st / t := by
  obtain ⟨C_gr, _, hgr_bd⟩ := exists_norm_gammaRatio_one_add_mul_I_le
  obtain ⟨B_200, _, hB_200_bd⟩ :=
    exists_rpow_mul_exp_neg_le (A := 2) (η := 1 / 200) (by norm_num)
  obtain ⟨B_y3, _, hB_y3_bd⟩ :=
    exists_rpow_mul_exp_neg_le (A := 3) (η := 1 / 4) (by norm_num)
  let Z32 : ℝ := (riemannZeta (3 / 2)).re
  have hZ32_nn : 0 ≤ Z32 := (norm_nonneg _).trans (norm_zeta_three_halves_vertical_le 0)
  let K_pt : ℝ := (Z32 ^ 2 + 1) * Real.exp 1 * max 240 ((C_gr + 1) * B_200)
  have hdom_y : Integrable (fun y : ℝ ↦ (1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) volume := by
    let M_y : ℝ := max (2 * Real.exp (1 / 4)) B_y3
    have hd1 : Integrable (fun y : ℝ ↦ M_y * Real.exp (-(1 / 4) * |y|)) volume := by
      have h := TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 4)
      exact (h.congr (Eventually.of_forall fun y ↦ by rw [neg_mul])).const_mul M_y
    have hcont : Continuous (fun y : ℝ ↦ (1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by fun_prop
    refine hd1.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    rcases le_or_gt (1 : ℝ) |y| with hy | hy
    · have hy_sq : Real.exp (-(y ^ 2 / 2)) ≤
          Real.exp (-(1 / 4) * |y|) * Real.exp (-(1 / 4) * |y|) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq : |y| ≤ |y| ^ 2 := by nlinarith
        rw [sq_abs] at hsq
        linarith
      have hp3 : 1 + |y| ^ 3 ≤ (1 + |y|) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith [abs_nonneg y, sq_nonneg |y|]
      have hB := hB_y3_bd |y| (abs_nonneg y)
      calc (1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))
          ≤ (1 + |y|) ^ (3 : ℝ) * (Real.exp (-(1 / 4) * |y|) * Real.exp (-(1 / 4) * |y|)) :=
            mul_le_mul hp3 hy_sq (Real.exp_pos _).le (by positivity)
        _ = ((1 + |y|) ^ (3 : ℝ) * Real.exp (-(1 / 4) * |y|)) * Real.exp (-(1 / 4) * |y|) := by
            ring
        _ ≤ B_y3 * Real.exp (-(1 / 4) * |y|) :=
            mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
        _ ≤ M_y * Real.exp (-(1 / 4) * |y|) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · have h1 : 1 + |y| ^ 3 ≤ 2 := by nlinarith [abs_nonneg y, sq_nonneg |y|]
      have h2 : Real.exp (-(y ^ 2 / 2)) ≤ Real.exp (1 / 4) * Real.exp (-(1 / 4) * |y|) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
      calc (1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))
          ≤ 2 * (Real.exp (1 / 4) * Real.exp (-(1 / 4) * |y|)) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = (2 * Real.exp (1 / 4)) * Real.exp (-(1 / 4) * |y|) := by ring
        _ ≤ M_y * Real.exp (-(1 / 4) * |y|) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  let I_dom : ℝ := ∫ y : ℝ, (1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))
  have hI_nn : 0 ≤ I_dom := integral_nonneg fun _ ↦ by positivity
  let C_st : ℝ := Real.pi⁻¹ * K_pt * I_dom + 1
  refine ⟨C_st, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hint_c := integrable_completedMomentIntegrand_one ht
  have hint_a := integrable_pointwiseApproxIntegrand_one ht_pos
  have hsub_re : (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re -
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, pointwiseApproxIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re =
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, (completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) -
          pointwiseApproxIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I))).re := by
    rw [integral_sub hint_c hint_a, mul_sub, Complex.sub_re]
  rw [hsub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpt : ∀ y : ℝ,
      ‖completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) -
          pointwiseApproxIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (K_pt / t) * ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by
    intro y
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hre1 : (critPt t + w).re = 3 / 2 := by
      rw [critPt_add_one_add_mul_I]
      simp
    have hre2 : (1 - critPt t + w).re = 3 / 2 := by
      rw [one_sub_critPt_add_one_add_mul_I]
      simp
    have hs1_ne0 : critPt t + w ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hre1
      norm_num at hre1
    have hs2_ne0 : 1 - critPt t + w ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hre2
      norm_num at hre2
    have hG1_ne : Gammaℝ (critPt t + w) ≠ 0 := by
      rw [Gammaℝ_def]
      exact mul_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
        (Complex.Gamma_ne_zero_of_re_pos (by simp [hre1]))
    have hG2_ne : Gammaℝ (1 - critPt t + w) ≠ 0 := by
      rw [Gammaℝ_def]
      exact mul_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
        (Complex.Gamma_ne_zero_of_re_pos (by simp [hre2]))
    have hΛ1_eq : completedRiemannZeta (critPt t + w) =
        Gammaℝ (critPt t + w) * riemannZeta (critPt t + w) := by
      rw [riemannZeta_def_of_ne_zero hs1_ne0, mul_div_cancel₀ _ hG1_ne]
    have hΛ2_eq : completedRiemannZeta (1 - critPt t + w) =
        Gammaℝ (1 - critPt t + w) * riemannZeta (1 - critPt t + w) := by
      rw [riemannZeta_def_of_ne_zero hs2_ne0, mul_div_cancel₀ _ hG2_ne]
    have hfac : completedMomentIntegrand t w - pointwiseApproxIntegrand t w =
        (gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w) *
          (riemannZeta (critPt t + w) * riemannZeta (1 - critPt t + w)) *
          (Complex.exp (w ^ 2) / w) := by
      rw [completedMomentIntegrand_def, gammaRatio_def]
      dsimp only [pointwiseApproxIntegrand]
      rw [hΛ1_eq, hΛ2_eq]
      ring
    rw [hfac, norm_mul, norm_mul]
    have hz_prod : ‖riemannZeta (critPt t + w) * riemannZeta (1 - critPt t + w)‖ ≤
        Z32 ^ 2 + 1 := by
      rw [norm_mul]
      have hz1 : ‖riemannZeta (critPt t + w)‖ ≤ Z32 := by
        rw [critPt_add_one_add_mul_I]
        exact norm_zeta_three_halves_vertical_le _
      have hz2 : ‖riemannZeta (1 - critPt t + w)‖ ≤ Z32 := by
        rw [one_sub_critPt_add_one_add_mul_I]
        exact norm_zeta_three_halves_vertical_le _
      nlinarith [norm_nonneg (riemannZeta (critPt t + w)),
        norm_nonneg (riemannZeta (1 - critPt t + w)),
        mul_le_mul hz1 hz2 (norm_nonneg _) hZ32_nn]
    have hw_sq_re : (w ^ 2).re = 1 - y ^ 2 := by
      rw [sq]
      simp [w, Complex.mul_re]
      ring
    have hexp_w : ‖Complex.exp (w ^ 2) / w‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) := by
      rw [norm_div, Complex.norm_exp, hw_sq_re, sub_eq_add_neg, Real.exp_add]
      exact div_le_self (by positivity) (one_le_norm_one_add_mul_I_pt y)
    rcases le_or_gt |y| (√t / 10) with hy_sm | hy_lg
    · have hgr_diff : ‖gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖ ≤
          240 * (1 + |y| ^ 3) / t :=
        norm_gammaRatio_one_add_mul_I_sub_cpow_le ht hy_sm
      have hexp_half : Real.exp (-(y ^ 2)) ≤ Real.exp (-(y ^ 2 / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
      calc ‖gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖ *
            ‖riemannZeta (critPt t + w) * riemannZeta (1 - critPt t + w)‖ *
            ‖Complex.exp (w ^ 2) / w‖
          ≤ (240 * (1 + |y| ^ 3) / t) * (Z32 ^ 2 + 1) *
              (Real.exp 1 * Real.exp (-(y ^ 2 / 2))) :=
            mul_le_mul
              (mul_le_mul hgr_diff hz_prod (norm_nonneg _) (by positivity))
              (hexp_w.trans (mul_le_mul_of_nonneg_left hexp_half (Real.exp_pos _).le))
              (norm_nonneg _) (by positivity)
        _ = (((Z32 ^ 2 + 1) * Real.exp 1 * 240) / t) *
              ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by ring
        _ ≤ (K_pt / t) * ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) ht_pos.le)
              (by positivity)
    · have hy2_gt : t / 100 ≤ y ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hy_lg.le 2
        rw [sq_abs, div_pow, Real.sq_sqrt ht_pos.le] at h
        linarith
      have hgr_lg : ‖gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖ ≤
          (C_gr + 1) * (1 + t) * (1 + |y| ^ 3) := by
        have htri := norm_sub_le (gammaRatio t w) (((t / (2 * Real.pi) : ℝ) : ℂ) ^ w)
        have h1 := hgr_bd t y (by linarith)
        have h2 : ‖((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖ ≤ t := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
            show w.re = 1 by simp [w], Real.rpow_one]
          exact div_le_self ht_pos.le (by linarith [Real.two_le_pi])
        have hy_le_y3 : |y| ≤ |y| ^ 3 := by
          have h2y : 2 ≤ |y| ^ 2 := by
            rw [sq_abs]
            linarith
          have h3 : |y| ^ 3 = |y| * |y| ^ 2 := by ring
          rw [h3]
          nlinarith [abs_nonneg y]
        have hprod_ty : 1 + t + |y| ≤ (1 + t) * (1 + |y| ^ 3) := by
          have hnn : 0 ≤ t * |y| ^ 3 := mul_nonneg ht_pos.le (pow_nonneg (abs_nonneg y) 3)
          linarith
        calc ‖gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖
            ≤ C_gr * (1 + t + |y|) + t := by linarith
          _ ≤ (C_gr + 1) * (1 + t + |y|) := by nlinarith [abs_nonneg y]
          _ ≤ (C_gr + 1) * ((1 + t) * (1 + |y| ^ 3)) :=
              mul_le_mul_of_nonneg_left hprod_ty (by positivity)
          _ = (C_gr + 1) * (1 + t) * (1 + |y| ^ 3) := by ring
      have hexp_split : Real.exp (-(y ^ 2)) ≤
          Real.exp (-(1 / 200) * t) * Real.exp (-(y ^ 2 / 2)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have ht_exp : (1 + t) * Real.exp (-(1 / 200) * t) ≤ B_200 / t := by
        rw [le_div_iff₀ ht_pos]
        have h := hB_200_bd t ht_pos.le
        rw [Real.rpow_two] at h
        have hle : (1 + t) * t ≤ (1 + t) ^ 2 := by nlinarith
        calc (1 + t) * Real.exp (-(1 / 200) * t) * t
            = ((1 + t) * t) * Real.exp (-(1 / 200) * t) := by ring
          _ ≤ (1 + t) ^ 2 * Real.exp (-(1 / 200) * t) :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
          _ ≤ B_200 := h
      calc ‖gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖ *
            ‖riemannZeta (critPt t + w) * riemannZeta (1 - critPt t + w)‖ *
            ‖Complex.exp (w ^ 2) / w‖
          ≤ ((C_gr + 1) * (1 + t) * (1 + |y| ^ 3)) * (Z32 ^ 2 + 1) *
              (Real.exp 1 * (Real.exp (-(1 / 200) * t) * Real.exp (-(y ^ 2 / 2)))) :=
            mul_le_mul
              (mul_le_mul hgr_lg hz_prod (norm_nonneg _) (by positivity))
              (hexp_w.trans (mul_le_mul_of_nonneg_left hexp_split (Real.exp_pos _).le))
              (norm_nonneg _) (by positivity)
        _ = ((Z32 ^ 2 + 1) * Real.exp 1 * (C_gr + 1)) * ((1 + t) * Real.exp (-(1 / 200) * t)) *
              ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by ring
        _ ≤ ((Z32 ^ 2 + 1) * Real.exp 1 * (C_gr + 1)) * (B_200 / t) *
              ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht_exp (by positivity)) (by positivity)
        _ = (((Z32 ^ 2 + 1) * Real.exp 1 * ((C_gr + 1) * B_200)) / t) *
              ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by ring
        _ ≤ (K_pt / t) * ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) ht_pos.le)
              (by positivity)
  have hint_le : (∫ y : ℝ,
      ‖completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) -
          pointwiseApproxIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)‖) ≤
      (K_pt / t) * I_dom := by
    have h := integral_mono (hint_c.sub hint_a).norm (hdom_y.const_mul (K_pt / t)) hpt
    rwa [integral_const_mul] at h
  have hC_st_le : Real.pi⁻¹ * K_pt * I_dom ≤ C_st := by
    dsimp only [C_st]
    linarith
  calc Real.pi⁻¹ * ‖∫ y : ℝ, (completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) -
          pointwiseApproxIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ Real.pi⁻¹ * ((K_pt / t) * I_dom) :=
        mul_le_mul_of_nonneg_left
          ((norm_integral_le_integral_norm _).trans hint_le) (by positivity)
    _ = (Real.pi⁻¹ * K_pt * I_dom) / t := by ring
    _ ≤ C_st / t := div_le_div_of_nonneg_right hC_st_le ht_pos.le

private lemma re_pointwiseApproxIntegral_eq {t : ℝ} (ht : 0 < t) :
    (((Real.pi⁻¹ : ℝ) : ℂ) *
      ∫ y : ℝ, pointwiseApproxIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re =
      diagonalCutoffSum t + 4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re := by
  let H_p : ℕ × ℕ → ℝ → ℂ := fun p y ↦
    let w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w *
      ((1 / ((p.1 : ℂ) + 1) ^ (critPt t + w)) *
        (1 / ((p.2 : ℂ) + 1) ^ (1 - critPt t + w))) *
      (Complex.exp (w ^ 2) / w)
  have hdom_y : Integrable
      (fun y : ℝ ↦ (t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)) volume :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  have hH_norm : ∀ (p : ℕ × ℕ) (y : ℝ),
      ‖H_p p y‖ ≤
        (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) *
          ((t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)) := by
    intro p y
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hre1 : (critPt t + w).re = 3 / 2 := by
      rw [critPt_add_one_add_mul_I]
      simp
    have hre2 : (1 - critPt t + w).re = 3 / 2 := by
      rw [one_sub_critPt_add_one_add_mul_I]
      simp
    have hp1_eq : ((p.1 : ℂ) + 1) = (((p.1 : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast
      ring
    have hp2_eq : ((p.2 : ℂ) + 1) = (((p.2 : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast
      ring
    have hw_sq_re : (w ^ 2).re = 1 - y ^ 2 := by
      rw [sq]
      simp [w, Complex.mul_re]
      ring
    dsimp only [H_p]
    rw [one_div, one_div, norm_mul, norm_mul, norm_mul, norm_div, norm_inv, norm_inv,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      show w.re = 1 by simp [w], Real.rpow_one, hp1_eq, hp2_eq,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      hre1, hre2, ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
      Complex.norm_exp, hw_sq_re,
      show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-(y ^ 2)) by
        rw [sub_eq_add_neg, Real.exp_add]]
    have hdiv : Real.exp 1 * Real.exp (-(y ^ 2)) / ‖w‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) :=
      div_le_self (by positivity) (one_le_norm_one_add_mul_I_pt y)
    calc t / (2 * Real.pi) *
          (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) *
          (Real.exp 1 * Real.exp (-(y ^ 2)) / ‖w‖)
        ≤ t / (2 * Real.pi) *
            (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) *
            (Real.exp 1 * Real.exp (-(y ^ 2))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) *
            ((t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)) := by
          rw [show -(y ^ 2) = -1 * y ^ 2 by ring]
          ring
  have hH_eval : ∀ (p : ℕ × ℕ) (y : ℝ),
      H_p p y =
        (((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
          (((2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t : ℝ) : ℂ) ^
            (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
            (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
              ((1 : ℂ) + (y : ℂ) * Complex.I))) := by
    intro p y
    set m1 : ℝ := (p.1 : ℝ) + 1
    set n1 : ℝ := (p.2 : ℝ) + 1
    have hm1 : 0 < m1 := by positivity
    have hn1 : 0 < n1 := by positivity
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    dsimp only [H_p]
    have hp1_eq : ((p.1 : ℂ) + 1) = (m1 : ℂ) := by
      dsimp only [m1]
      push_cast
      ring
    have hp2_eq : ((p.2 : ℂ) + 1) = (n1 : ℂ) := by
      dsimp only [n1]
      push_cast
      ring
    have h1 : ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w *
        ((1 / ((p.1 : ℂ) + 1) ^ (critPt t + w)) *
          (1 / ((p.2 : ℂ) + 1) ^ (1 - critPt t + w))) =
        (((m1 * n1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((n1 / m1 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
          ((2 * Real.pi * (m1 * n1) / t : ℝ) : ℂ) ^ (-w) := by
      rw [one_div, one_div, hp1_eq, hp2_eq,
        ← Complex.cpow_neg, ← Complex.cpow_neg,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm1.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn1.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
        ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hm1.le,
        ← Complex.ofReal_log hn1.le, ← Complex.ofReal_log (by positivity),
        ← Complex.ofReal_log (by positivity),
        Real.rpow_def_of_pos (mul_pos hm1 hn1), Complex.ofReal_exp,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hlog_mn : Real.log (m1 * n1) = Real.log m1 + Real.log n1 :=
        Real.log_mul hm1.ne' hn1.ne'
      have hlog_nm : Real.log (n1 / m1) = Real.log n1 - Real.log m1 :=
        Real.log_div hn1.ne' hm1.ne'
      have hlog_u : Real.log (2 * Real.pi * (m1 * n1) / t) =
          Real.log m1 + Real.log n1 - Real.log (t / (2 * Real.pi)) := by
        rw [Real.log_div (by positivity) ht.ne', Real.log_mul (by positivity) (by positivity),
          hlog_mn, Real.log_div ht.ne' (by positivity)]
        ring
      rw [hlog_mn, hlog_nm, hlog_u, critPt_def]
      push_cast
      ring
    rw [h1]
    ring
  have hH_int : ∀ p : ℕ × ℕ, Integrable (H_p p) volume := by
    intro p
    refine (hdom_y.const_mul
      (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ)))).mono' ?_
      (Eventually.of_forall (hH_norm p))
    refine Continuous.aestronglyMeasurable ?_
    have hfun : H_p p = fun y : ℝ ↦ _ := funext (hH_eval p)
    rw [hfun]
    set u : ℝ := 2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t
    have hu_pos : 0 < u := by positivity
    have hcp : (fun y : ℝ ↦ (u : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I))) =
        fun y : ℝ ↦ Complex.exp (-((1 : ℂ) + (y : ℂ) * Complex.I) * (Real.log u : ℂ)) := by
      ext y
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
        ← Complex.ofReal_log hu_pos.le, mul_comm]
    refine continuous_const.mul ((?_ : Continuous fun y : ℝ ↦
      (u : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I))).mul
      ((by fun_prop : Continuous _).div (by fun_prop) fun y h ↦ ?_))
    · rw [hcp]
      fun_prop
    · have hre := congrArg Complex.re h
      simp at hre
  have hhas : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
      (riemannZeta (3 / 2)).re := by
    simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3 / 2) (by norm_num)
  have hsum_32 : Summable (fun p : ℕ × ℕ ↦
      ((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
    hhas.summable.mul_of_nonneg hhas.summable (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  let I_d : ℝ := ∫ y : ℝ, (t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)
  have hsum_int : Summable (fun p : ℕ × ℕ ↦ ∫ y : ℝ, ‖H_p p y‖) := by
    refine (hsum_32.mul_right I_d).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hle := integral_mono (hH_int p).norm
      (hdom_y.const_mul (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))))
      (hH_norm p)
    rwa [integral_const_mul] at hle
  have htsum_y : ∀ y : ℝ, (∑' p : ℕ × ℕ, H_p p y) =
      pointwiseApproxIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hre1 : (critPt t + w).re = 3 / 2 := by
      rw [critPt_add_one_add_mul_I]
      simp
    have hre2 : (1 - critPt t + w).re = 3 / 2 := by
      rw [one_sub_critPt_add_one_add_mul_I]
      simp
    have hgt1 : 1 < (critPt t + w).re := by
      rw [hre1]
      norm_num
    have hgt2 : 1 < (1 - critPt t + w).re := by
      rw [hre2]
      norm_num
    have hsn : ∀ z : ℂ, z.re = 3 / 2 → Summable (fun n : ℕ ↦ ‖1 / ((n : ℂ) + 1) ^ z‖) := by
      intro z hz
      refine hhas.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      have hn_eq : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [one_div, norm_inv, hn_eq,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz, ← Real.rpow_neg (by positivity)]
    dsimp only [pointwiseApproxIntegrand, H_p]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hgt1, zeta_eq_tsum_one_div_nat_add_one_cpow hgt2,
      tsum_mul_tsum_of_summable_norm (hsn _ hre1) (hsn _ hre2),
      ← tsum_mul_left, ← tsum_mul_right]
  have hswap := (MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hsum_int).symm
  simp_rw [htsum_y] at hswap
  rw [hswap, ← tsum_mul_left]
  let A : ℕ × ℕ → ℂ := fun p ↦ ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, H_p p y
  have hA_sum_norm : Summable (fun p : ℕ × ℕ ↦ ‖A p‖) := by
    refine (hsum_int.mul_left Real.pi⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    dsimp only [A]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  have hA_eq : ∀ p : ℕ × ℕ, A p =
      (2 : ℂ) * (((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
        gaussianCutoff (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t) := by
    intro p
    dsimp only [A]
    simp_rw [hH_eval p]
    rw [integral_const_mul, gaussianCutoff_def]
    have h2pi : ((Real.pi⁻¹ : ℝ) : ℂ) = (2 : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      push_cast
      field_simp [Real.pi_ne_zero]
    rw [h2pi]
    ring
  let A_diag : ℕ × ℕ → ℂ := fun p ↦ if p.1 = p.2 then A p else 0
  let A_lt : ℕ × ℕ → ℂ := fun p ↦ if p.1 < p.2 then A p else 0
  let A_gt : ℕ × ℕ → ℂ := fun p ↦ if p.2 < p.1 then A p else 0
  have hs_diag : Summable A_diag := Summable.of_norm
    (hA_sum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      dsimp only [A_diag]
      by_cases h : p.1 = p.2
      · simp [h]
      · simp [h])
  have hs_lt : Summable A_lt := Summable.of_norm
    (hA_sum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      dsimp only [A_lt]
      by_cases h : p.1 < p.2
      · simp [h]
      · simp [h])
  have hs_gt : Summable A_gt := Summable.of_norm
    (hA_sum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      dsimp only [A_gt]
      by_cases h : p.2 < p.1
      · simp [h]
      · simp [h])
  have htri_p : A = fun p ↦ A_diag p + A_lt p + A_gt p := by
    ext p
    dsimp only [A_diag, A_lt, A_gt]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have h1 : p.1 ≠ p.2 := h.ne
      have h2 : ¬ p.2 < p.1 := not_lt_of_gt h
      simp [h, h1, h2]
    · simp [h]
    · have h1 : p.1 ≠ p.2 := h.ne'
      have h2 : ¬ p.1 < p.2 := not_lt_of_gt h
      simp [h, h1, h2]
  change (∑' p : ℕ × ℕ, A p).re = _
  have htsum_split : (∑' p : ℕ × ℕ, A p) =
      (∑' p : ℕ × ℕ, A_diag p) + (∑' p : ℕ × ℕ, A_lt p) + (∑' p : ℕ × ℕ, A_gt p) := by
    rw [htri_p, ((hs_diag.add hs_lt).hasSum.add hs_gt.hasSum).tsum_eq,
      (hs_diag.hasSum.add hs_lt.hasSum).tsum_eq]
  rw [htsum_split, Complex.add_re, Complex.add_re]
  have hdiag_val : (∑' p : ℕ × ℕ, A_diag p).re = diagonalCutoffSum t := by
    have hinj : Function.Injective (fun n : ℕ ↦ ((n, n) : ℕ × ℕ)) :=
      fun m n h ↦ (Prod.mk.inj h).1
    have hsupp : Function.support A_diag ⊆ Set.range (fun n : ℕ ↦ ((n, n) : ℕ × ℕ)) := by
      intro p hp
      rw [Function.mem_support] at hp
      by_cases h : p.1 = p.2
      · exact ⟨p.1, Prod.ext rfl h⟩
      · exfalso
        exact hp (by simp [A_diag, h])
    rw [← hinj.tsum_eq hsupp]
    have hterm_d : ∀ n : ℕ, A_diag (n, n) =
        ((2 * (((n : ℝ) + 1)⁻¹ *
          (gaussianCutoff (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t)).re) : ℝ) : ℂ) := by
      intro n
      dsimp only [A_diag]
      simp only [↓reduceIte, hA_eq (n, n)]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hu_pos : 0 < 2 * Real.pi * (((n : ℝ) + 1) * ((n : ℝ) + 1)) / t := by positivity
      have hrp : (((n : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) = ((n : ℝ) + 1)⁻¹ := by
        rw [← sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
          show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
      have hdiv1 : (((n : ℝ) + 1) / ((n : ℝ) + 1) : ℝ) = 1 := div_self hn_pos.ne'
      rw [hrp, hdiv1, Complex.ofReal_one, Complex.one_cpow, mul_one,
        gaussianCutoff_eq_ofReal_re hu_pos, ← sq]
      push_cast
      ring
    simp_rw [hterm_d, ← Complex.ofReal_tsum, Complex.ofReal_re, tsum_mul_left,
      diagonalCutoffSum_def]
  have hlt_val : (∑' p : ℕ × ℕ, A_lt p).re =
      2 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re := by
    have heq : A_lt = fun p : ℕ × ℕ ↦ (2 : ℂ) * offDiagonalCutoffTerm p t := by
      ext p
      dsimp only [A_lt]
      rw [offDiagonalCutoffTerm_def]
      split_ifs with hp
      · rw [hA_eq p]
        ring
      · simp
    rw [heq, tsum_mul_left, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hgt_val : (∑' p : ℕ × ℕ, A_gt p).re =
      2 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq A_gt]
    have heq : (fun p : ℕ × ℕ ↦ A_gt (Equiv.prodComm ℕ ℕ p)) =
        fun p : ℕ × ℕ ↦ (2 : ℂ) * conj (offDiagonalCutoffTerm p t) := by
      ext p
      dsimp only [A_gt, Equiv.prodComm_apply, Prod.swap]
      rw [offDiagonalCutoffTerm_def]
      split_ifs with hp
      · rw [hA_eq (p.2, p.1)]
        set m1 : ℝ := (p.1 : ℝ) + 1
        set n1 : ℝ := (p.2 : ℝ) + 1
        have hm1 : 0 < m1 := by positivity
        have hn1 : 0 < n1 := by positivity
        have hu_pos : 0 < 2 * Real.pi * (m1 * n1) / t := by positivity
        have hmul_c : n1 * m1 = m1 * n1 := mul_comm _ _
        have hosc_conj : conj (((n1 / m1 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
            ((m1 / n1 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
            ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity),
            ← Complex.exp_conj]
          congr 1
          have hlog_inv : Real.log (m1 / n1) = -Real.log (n1 / m1) := by
            rw [← Real.log_inv, inv_div]
          rw [hlog_inv]
          simp [Complex.conj_ofReal, Complex.conj_I]
        have hgc_conj : conj (gaussianCutoff (2 * Real.pi * (m1 * n1) / t)) =
            gaussianCutoff (2 * Real.pi * (m1 * n1) / t) := by
          rw [gaussianCutoff_eq_ofReal_re hu_pos, Complex.conj_ofReal]
        simp only [map_mul, Complex.conj_ofReal, hosc_conj, hgc_conj, hmul_c]
        ring
      · simp
    rw [heq, tsum_mul_left, ← Complex.conj_tsum,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.conj_re]
  rw [hdiag_val, hlt_val, hgt_val]
  ring

/-- Pointwise `O(1 / t)` Gaussian-Mellin Dirichlet decomposition of `‖ζ(1/2 + it)‖^2` on
`t ≥ 200`. -/
theorem exists_abs_zeta_sq_sub_cutoffSums_le :
    ∃ C_pt : ℝ, 0 < C_pt ∧ ∀ t : ℝ, 200 ≤ t →
      |‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
        (diagonalCutoffSum t + 4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re)| ≤
      C_pt / t := by
  obtain ⟨C_pole, hC_pole, hpole⟩ := exists_norm_zeta_sq_sub_completedMomentIntegral_le
  obtain ⟨C_st, _, hst⟩ := exists_abs_completed_sub_pointwiseApprox_le
  let C_pt : ℝ := C_pole + C_st
  refine ⟨C_pt, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hp_t := hpole t ht
  have hs_t := hst t ht
  have happ_t := re_pointwiseApproxIntegral_eq ht_pos
  have hcast_re : ∀ z : ℂ, (Real.pi⁻¹ * z).re = (((Real.pi⁻¹ : ℝ) : ℂ) * z).re :=
    fun _ ↦ rfl
  rw [hcast_re, critPt_def] at hp_t
  rw [happ_t] at hs_t
  have ht2_le : t ^ (-2 : ℝ) ≤ t⁻¹ := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t)
      (by norm_num : (-2 : ℝ) ≤ -1)
    rwa [Real.rpow_neg_one] at h1
  have hp_t' : |‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re| ≤
      C_pole / t := by
    rw [div_eq_mul_inv]
    exact hp_t.trans (mul_le_mul_of_nonneg_left ht2_le hC_pole.le)
  have htri := abs_sub_le (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
    (((Real.pi⁻¹ : ℝ) : ℂ) *
      ∫ y : ℝ, completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re
    (diagonalCutoffSum t + 4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re)
  calc |‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
          (diagonalCutoffSum t + 4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re)|
      ≤ C_pole / t + C_st / t := by linarith
    _ = C_pt / t := by
        dsimp only [C_pt]
        ring

end RiemannZeta
