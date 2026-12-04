/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.Defs

import PaperLib.NumberTheory.CriticalLineMoments.GaussianCutoff
import PaperLib.NumberTheory.CriticalLineMoments.GaussianStirling
import PaperLib.NumberTheory.CriticalLineMoments.MellinContour
import PaperLib.NumberTheory.CriticalLineMoments.OffDiagonalSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Gaussian-Mellin Dirichlet Expansion and Critical-Line Second Moment

This module completes the unconditional proof of the Hardy–Littlewood–Ingham second-moment
asymptotic (`RiemannZeta.zetaMeanSq_sub_hardyLittlewoodMain_isBigO`) from standard Lean axioms:

1. **Gamma-ratio replacement on $\mathrm{Re}(w) = 1$**: combining the central-window
   second-order Stirling estimate (`norm_gammaRatio_one_add_mul_I_sub_cpow_le`) on
   $\lvert y \rvert \le \sqrt{t} / 10$ with the Gaussian tail $e^{-y^2 / 2} \le e^{-t / 200}$ on
   $\lvert y \rvert > \sqrt{t} / 10$ approximates the completed-zeta integral on
   $\mathrm{Re}(w) = 1$ by the Dirichlet-series integral up to $O(t^{-1})$.
2. **Dirichlet-series expansion**: expanding $\zeta(s + 1 + iy)\,\zeta(1 - s + 1 + iy)$ absolutely
   on $\mathrm{Re}(s + 1 + iy) = 3/2 > 1$ and interchanging summation and integration via
   Fubini identifies the approximated vertical integral with `diagonalCutoffSum t` plus four times
   the real part of `∑' p, offDiagonalCutoffTerm p t`.
3. **Time integration over $[0, T]$**: integrating the $O(t^{-2}) + O(t^{-1})$ pointwise error
   yields $O(\log T)$, while `exists_integral_diagonalCutoffSum_sub_hardyLittlewoodMain_le` gives
   `hardyLittlewoodMain T + O(T^{1/2})` and `exists_norm_integral_tsum_offDiagonalCutoffTerm_le`
   bounds the oscillatory off-diagonal integral by $O(T^{1/2}\log T)$.

## Main declarations

- `RiemannZeta.zetaMeanSq_sub_hardyLittlewoodMain_isBigO`: unconditional proof that
  `zetaMeanSq T - hardyLittlewoodMain T = O(T ^ (1/2) * log T)` as `T → ∞`.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped ComplexConjugate
open PaperLib.RiemannZeta (gaussianCutoff gaussianCutoff_def gaussianCutoff_eq_ofReal_re
  diagonalCutoffSum diagonalCutoffSum_def continuousOn_diagonalCutoffSum
  exists_integral_diagonalCutoffSum_sub_hardyLittlewoodMain_le)

namespace RiemannZeta

/-! ### Approximated Vertical Integral, Dirichlet-Series Expansion, and Time Integration -/

private noncomputable def approxMomentIntegrand (t : ℝ) (w : ℂ) : ℂ :=
  ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w *
    (riemannZeta (critPt t + w) * riemannZeta (1 - critPt t + w)) *
    (Complex.exp (w ^ 2) / w)

private lemma norm_zeta_three_halves_add_mul_I_le (u : ℝ) :
    ‖riemannZeta ((3 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 3 := by
  set s : ℂ := (3 / 2 : ℂ) + (u : ℂ) * Complex.I
  have hsre : 1 < s.re := by simp [s]; norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsre]
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div, norm_inv, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, show s.re = (3 / 2 : ℝ) by simp [s],
      ← Real.rpow_neg hn_pos.le]
  have hfin : ∀ u_f : Finset ℕ,
      (∑ n ∈ u_f, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
    intro u_f
    let B : ℕ := u_f.sup id + 1
    have hsub : u_f ⊆ Finset.range B := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    have hind : ∀ N : ℕ, (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ≤
        if N = 0 then 0 else 3 - 2 / √(N : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [Finset.range_zero, Finset.sum_empty, zero_add, CharP.cast_eq_zero,
            Real.one_rpow, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, Real.sqrt_one, div_one]
          norm_num
        · simp only [hk.ne', Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
          have hstep : ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
              2 / √(k : ℝ) - 2 / √((k : ℝ) + 1) := by
            have hrw : ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) = 1 / (((k : ℝ) + 1) * √((k : ℝ) + 1)) := by
              rw [Real.rpow_neg (by positivity), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
                Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
            rw [hrw]
            have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
            have hsk1 : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
            have hdiff : (√((k : ℝ) + 1) - √(k : ℝ)) * (√((k : ℝ) + 1) + √(k : ℝ)) = 1 := by
              nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 1),
                Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k)]
            have hsum_le : √((k : ℝ) + 1) + √(k : ℝ) ≤ 2 * √((k : ℝ) + 1) := by
              linarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ k + 1)]
            have hprod_le : √(k : ℝ) * √((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
              nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 1),
                Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ k + 1), hsk.le]
            rw [div_sub_div _ _ hsk.ne' hsk1.ne',
              div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : 1 ≤ 2 * (√((k : ℝ) + 1) - √(k : ℝ)) * ((k : ℝ) + 1) := by
              have hpos_d : 0 ≤ √((k : ℝ) + 1) - √(k : ℝ) :=
                sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
              calc (1 : ℝ) = (√((k : ℝ) + 1) - √(k : ℝ)) * (√((k : ℝ) + 1) + √(k : ℝ)) :=
                    hdiff.symm
                _ ≤ (√((k : ℝ) + 1) - √(k : ℝ)) * (2 * √((k : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_left hsum_le hpos_d
                _ ≤ (√((k : ℝ) + 1) - √(k : ℝ)) * (2 * ((k : ℝ) + 1)) := by
                    refine mul_le_mul_of_nonneg_left ?_ hpos_d
                    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 1)]
                _ = 2 * (√((k : ℝ) + 1) - √(k : ℝ)) * ((k : ℝ) + 1) := by ring
            nlinarith [hprod_le]
          push_cast; linarith
    refine (hind B).trans ?_
    have hB_ne : B ≠ 0 := Nat.succ_ne_zero _
    simp only [hB_ne, ↓reduceIte]
    have : 0 ≤ 2 / √(B : ℝ) := by positivity
    linarith
  have hsum_rpow : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
    summable_of_sum_le (fun _ ↦ by positivity) hfin
  have hsum_norm : Summable (fun n : ℕ ↦ ‖1 / ((n : ℂ) + 1) ^ s‖) :=
    hsum_rpow.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((Summable.tsum_le_tsum hterm hsum_norm hsum_rpow).trans
      (Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hfin))

private lemma integrable_approxMomentIntegrand_one {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ ↦ approxMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) volume := by
  have hdom : Integrable
      (fun y : ℝ ↦ (9 * (t / (2 * Real.pi)) * Real.exp 1) * Real.exp (-1 * y ^ 2)) volume :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  have hcont : Continuous
      (fun y : ℝ ↦ approxMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this
    have hre1 : (critPt t + w).re = 3 / 2 := by
      rw [critPt_add_one_add_mul_I]; simp
    have hre2 : (1 - critPt t + w).re = 3 / 2 := by
      rw [one_sub_critPt_add_one_add_mul_I]; simp
    have hs1 : critPt t + w ≠ 1 := fun h ↦ by rw [h] at hre1; norm_num at hre1
    have hs2 : 1 - critPt t + w ≠ 1 := fun h ↦ by rw [h] at hre2; norm_num at hre2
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
  dsimp only [approxMomentIntegrand]
  rw [norm_mul, norm_mul, norm_mul, norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    show w.re = 1 by simp [w], Real.rpow_one, Complex.norm_exp,
    show (w ^ 2).re = 1 - y ^ 2 by rw [sq]; simp [w, Complex.mul_re]; ring,
    show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-(y ^ 2)) by
      rw [sub_eq_add_neg, Real.exp_add]]
  have hz1 : ‖riemannZeta (critPt t + w)‖ ≤ 3 := by
    rw [critPt_add_one_add_mul_I]; exact norm_zeta_three_halves_add_mul_I_le _
  have hz2 : ‖riemannZeta (1 - critPt t + w)‖ ≤ 3 := by
    rw [one_sub_critPt_add_one_add_mul_I]; exact norm_zeta_three_halves_add_mul_I_le _
  have hw_ge1 : (1 : ℝ) ≤ ‖w‖ := by
    calc (1 : ℝ) = |w.re| := by simp [w]
      _ ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hdiv : Real.exp 1 * Real.exp (-(y ^ 2)) / ‖w‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) :=
    div_le_self (by positivity) hw_ge1
  calc t / (2 * Real.pi) * (‖riemannZeta (critPt t + w)‖ * ‖riemannZeta (1 - critPt t + w)‖) *
        (Real.exp 1 * Real.exp (-(y ^ 2)) / ‖w‖)
      ≤ t / (2 * Real.pi) * (3 * 3) * (Real.exp 1 * Real.exp (-(y ^ 2))) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hz1 hz2 (norm_nonneg _) (by norm_num)) (by positivity))
          hdiv (by positivity) (by positivity)
    _ = (9 * (t / (2 * Real.pi)) * Real.exp 1) * Real.exp (-1 * y ^ 2) := by
        rw [show -(y ^ 2) = -1 * y ^ 2 by ring]; ring

private lemma exists_abs_completed_sub_approxMomentIntegral_le :
    ∃ C_st : ℝ, 0 < C_st ∧ ∀ t : ℝ, 200 ≤ t →
      |(Real.pi⁻¹ * ∫ y : ℝ, completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re -
        (Real.pi⁻¹ * ∫ y : ℝ, approxMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re| ≤
      C_st / t := by
  obtain ⟨C_gr, hC_gr, hgr_bd⟩ := exists_norm_gammaRatio_one_add_mul_I_le
  obtain ⟨B_200, hB_200, hB_200_bd⟩ :=
    exists_rpow_mul_exp_neg_le (A := 2) (η := 1 / 200) (by norm_num)
  obtain ⟨B_y3, hB_y3, hB_y3_bd⟩ :=
    exists_rpow_mul_exp_neg_le (A := 3) (η := 1 / 4) (by norm_num)
  let K_pt : ℝ := 9 * Real.exp 1 * max 240 ((C_gr + 1) * B_200)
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
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have : |y| ≤ |y| ^ 2 := by nlinarith
        rw [sq_abs] at this; linarith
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
  have hint_a := integrable_approxMomentIntegrand_one ht_pos
  have hsub_re : (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re -
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, approxMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re =
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, (completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) -
          approxMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I))).re := by
    rw [integral_sub hint_c hint_a, mul_sub, Complex.sub_re]
  change |(((Real.pi⁻¹ : ℝ) : ℂ) * _).re - (((Real.pi⁻¹ : ℝ) : ℂ) * _).re| ≤ _
  rw [hsub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpt : ∀ y : ℝ,
      ‖completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) -
          approxMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (K_pt / t) * ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by
    intro y
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hre1 : (critPt t + w).re = 3 / 2 := by
      rw [critPt_add_one_add_mul_I]; simp
    have hre2 : (1 - critPt t + w).re = 3 / 2 := by
      rw [one_sub_critPt_add_one_add_mul_I]; simp
    have hs1_ne0 : critPt t + w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre1; norm_num at hre1
    have hs2_ne0 : 1 - critPt t + w ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hre2; norm_num at hre2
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
    have hfac : completedMomentIntegrand t w - approxMomentIntegrand t w =
        (gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w) *
          (riemannZeta (critPt t + w) * riemannZeta (1 - critPt t + w)) *
          (Complex.exp (w ^ 2) / w) := by
      rw [completedMomentIntegrand_def, gammaRatio_def]
      dsimp only [approxMomentIntegrand]
      rw [hΛ1_eq, hΛ2_eq]; ring
    rw [hfac, norm_mul, norm_mul]
    have hz_prod : ‖riemannZeta (critPt t + w) * riemannZeta (1 - critPt t + w)‖ ≤ 9 := by
      rw [norm_mul]
      have hz1 : ‖riemannZeta (critPt t + w)‖ ≤ 3 := by
        rw [critPt_add_one_add_mul_I]; exact norm_zeta_three_halves_add_mul_I_le _
      have hz2 : ‖riemannZeta (1 - critPt t + w)‖ ≤ 3 := by
        rw [one_sub_critPt_add_one_add_mul_I]; exact norm_zeta_three_halves_add_mul_I_le _
      nlinarith [norm_nonneg (riemannZeta (critPt t + w)),
        norm_nonneg (riemannZeta (1 - critPt t + w))]
    have hexp_w : ‖Complex.exp (w ^ 2) / w‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) := by
      rw [norm_div, Complex.norm_exp, show (w ^ 2).re = 1 - y ^ 2 by
        rw [sq]; simp [w, Complex.mul_re]; ring, sub_eq_add_neg, Real.exp_add]
      exact div_le_self (by positivity) (by
        calc (1 : ℝ) = |w.re| := by simp [w]
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w)
    rcases le_or_gt |y| (√t / 10) with hy_sm | hy_lg
    · have hgr_diff : ‖gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖ ≤
          240 * (1 + |y| ^ 3) / t :=
        norm_gammaRatio_one_add_mul_I_sub_cpow_le ht hy_sm
      have hexp_half : Real.exp (-(y ^ 2)) ≤ Real.exp (-(y ^ 2 / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
      calc ‖gammaRatio t w - ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖ *
            ‖riemannZeta (critPt t + w) * riemannZeta (1 - critPt t + w)‖ *
            ‖Complex.exp (w ^ 2) / w‖
          ≤ (240 * (1 + |y| ^ 3) / t) * 9 * (Real.exp 1 * Real.exp (-(y ^ 2 / 2))) :=
            mul_le_mul
              (mul_le_mul hgr_diff hz_prod (norm_nonneg _) (by positivity))
              (hexp_w.trans (mul_le_mul_of_nonneg_left hexp_half (Real.exp_pos _).le))
              (norm_nonneg _) (by positivity)
        _ = ((9 * Real.exp 1 * 240) / t) * ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by ring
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
          have h2y : 2 ≤ |y| ^ 2 := by rw [sq_abs]; linarith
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
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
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
          ≤ ((C_gr + 1) * (1 + t) * (1 + |y| ^ 3)) * 9 *
              (Real.exp 1 * (Real.exp (-(1 / 200) * t) * Real.exp (-(y ^ 2 / 2)))) :=
            mul_le_mul
              (mul_le_mul hgr_lg hz_prod (norm_nonneg _) (by positivity))
              (hexp_w.trans (mul_le_mul_of_nonneg_left hexp_split (Real.exp_pos _).le))
              (norm_nonneg _) (by positivity)
        _ = (9 * Real.exp 1 * (C_gr + 1)) * ((1 + t) * Real.exp (-(1 / 200) * t)) *
              ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by ring
        _ ≤ (9 * Real.exp 1 * (C_gr + 1)) * (B_200 / t) *
              ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht_exp (by positivity)) (by positivity)
        _ = ((9 * Real.exp 1 * ((C_gr + 1) * B_200)) / t) *
              ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) := by ring
        _ ≤ (K_pt / t) * ((1 + |y| ^ 3) * Real.exp (-(y ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) ht_pos.le)
              (by positivity)
  have hint_le : (∫ y : ℝ,
      ‖completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) -
          approxMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)‖) ≤
      (K_pt / t) * I_dom := by
    have h := integral_mono (hint_c.sub hint_a).norm (hdom_y.const_mul (K_pt / t)) hpt
    rwa [integral_const_mul] at h
  calc Real.pi⁻¹ * ‖∫ y : ℝ, (completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) -
          approxMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ Real.pi⁻¹ * ((K_pt / t) * I_dom) :=
        mul_le_mul_of_nonneg_left
          ((norm_integral_le_integral_norm _).trans hint_le) (by positivity)
    _ = (Real.pi⁻¹ * K_pt * I_dom) / t := by ring
    _ ≤ C_st / t := div_le_div_of_nonneg_right (by dsimp only [C_st]; linarith) ht_pos.le

private lemma re_approxMomentIntegral_eq {t : ℝ} (ht : 0 < t) :
    (((Real.pi⁻¹ : ℝ) : ℂ) *
      ∫ y : ℝ, approxMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re =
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
      rw [critPt_add_one_add_mul_I]; simp
    have hre2 : (1 - critPt t + w).re = 3 / 2 := by
      rw [one_sub_critPt_add_one_add_mul_I]; simp
    dsimp only [H_p]
    rw [one_div, one_div, norm_mul, norm_mul, norm_mul, norm_div, norm_inv, norm_inv,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      show w.re = 1 by simp [w], Real.rpow_one,
      show ((p.1 : ℂ) + 1) = (((p.1 : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      show ((p.2 : ℂ) + 1) = (((p.2 : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      hre1, hre2, ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
      Complex.norm_exp, show (w ^ 2).re = 1 - y ^ 2 by rw [sq]; simp [w, Complex.mul_re]; ring,
      show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-(y ^ 2)) by
        rw [sub_eq_add_neg, Real.exp_add]]
    have hdiv : Real.exp 1 * Real.exp (-(y ^ 2)) / ‖w‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) :=
      div_le_self (by positivity) (by
        calc (1 : ℝ) = |w.re| := by simp [w]
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w)
    calc t / (2 * Real.pi) *
          (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) *
          (Real.exp 1 * Real.exp (-(y ^ 2)) / ‖w‖)
        ≤ t / (2 * Real.pi) *
            (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) *
            (Real.exp 1 * Real.exp (-(y ^ 2))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) *
            ((t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)) := by
          rw [show -(y ^ 2) = -1 * y ^ 2 by ring]; ring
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
    have h1 : ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w *
        ((1 / ((p.1 : ℂ) + 1) ^ (critPt t + w)) *
          (1 / ((p.2 : ℂ) + 1) ^ (1 - critPt t + w))) =
        (((m1 * n1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((n1 / m1 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
          ((2 * Real.pi * (m1 * n1) / t : ℝ) : ℂ) ^ (-w) := by
      rw [one_div, one_div,
        show ((p.1 : ℂ) + 1) = (m1 : ℂ) by dsimp only [m1]; push_cast; ring,
        show ((p.2 : ℂ) + 1) = (n1 : ℂ) by dsimp only [n1]; push_cast; ring,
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
      push_cast; ring
    rw [h1]; ring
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
    · rw [hcp]; fun_prop
    · have := congrArg Complex.re h; simp at this
  have hsum_32 : Summable (fun p : ℕ × ℕ ↦
      ((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    have hhas : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
        (riemannZeta (3 / 2)).re := by
      simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3 / 2) (by norm_num)
    let S₁ : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))
    have hle1 : ∀ B : ℕ, (∑ n ∈ Finset.range B, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ≤ S₁ :=
      fun B ↦ hhas.summable.sum_le_tsum (Finset.range B) fun _ _ ↦ by positivity
    refine summable_of_sum_le (fun _ ↦ by positivity) (c := S₁ ^ 2) fun u ↦ ?_
    let B : ℕ := u.sup (fun p ↦ max p.1 p.2) + 1
    have hu_sub : u ⊆ Finset.range B ×ˢ Finset.range B := fun p hp ↦ by
      have hle : max p.1 p.2 ≤ u.sup (fun q ↦ max q.1 q.2) :=
        Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only [B]; omega),
        Finset.mem_range.mpr (by dsimp only [B]; omega)⟩
    calc (∑ p ∈ u, ((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
        ≤ ∑ p ∈ Finset.range B ×ˢ Finset.range B,
            ((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun _ _ _ ↦ by positivity
      _ = (∑ n ∈ Finset.range B, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ^ 2 := by
          rw [Finset.sum_product, sq]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ S₁ ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (hle1 B) 2
  let I_d : ℝ := ∫ y : ℝ, (t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)
  have hsum_int : Summable (fun p : ℕ × ℕ ↦ ∫ y : ℝ, ‖H_p p y‖) := by
    refine (hsum_32.mul_right I_d).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hle := integral_mono (hH_int p).norm
      (hdom_y.const_mul (((p.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(3 / 2 : ℝ))))
      (hH_norm p)
    rwa [integral_const_mul] at hle
  have htsum_y : ∀ y : ℝ, (∑' p : ℕ × ℕ, H_p p y) =
      approxMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hre1 : (critPt t + w).re = 3 / 2 := by
      rw [critPt_add_one_add_mul_I]; simp
    have hre2 : (1 - critPt t + w).re = 3 / 2 := by
      rw [one_sub_critPt_add_one_add_mul_I]; simp
    have hgt1 : 1 < (critPt t + w).re := by rw [hre1]; norm_num
    have hgt2 : 1 < (1 - critPt t + w).re := by rw [hre2]; norm_num
    have hhas : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
        (riemannZeta (3 / 2)).re := by
      simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3 / 2) (by norm_num)
    have hsn : ∀ z : ℂ, z.re = 3 / 2 → Summable (fun n : ℕ ↦ ‖1 / ((n : ℂ) + 1) ^ z‖) := by
      intro z hz
      refine hhas.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [one_div, norm_inv, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz, ← Real.rpow_neg (by positivity)]
    dsimp only [approxMomentIntegrand, H_p]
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
      push_cast; field_simp [Real.pi_ne_zero]
    rw [h2pi]; ring
  let A_diag : ℕ × ℕ → ℂ := fun p ↦ if p.1 = p.2 then A p else 0
  let A_lt : ℕ × ℕ → ℂ := fun p ↦ if p.1 < p.2 then A p else 0
  let A_gt : ℕ × ℕ → ℂ := fun p ↦ if p.2 < p.1 then A p else 0
  have hs_diag : Summable A_diag := Summable.of_norm
    (hA_sum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      dsimp only [A_diag]; split_ifs <;> simp)
  have hs_lt : Summable A_lt := Summable.of_norm
    (hA_sum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      dsimp only [A_lt]; split_ifs <;> simp)
  have hs_gt : Summable A_gt := Summable.of_norm
    (hA_sum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      dsimp only [A_gt]; split_ifs <;> simp)
  have htri_p : A = fun p ↦ A_diag p + A_lt p + A_gt p := by
    ext p; dsimp only [A_diag, A_lt, A_gt]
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
      · exfalso; exact hp (by simp [A_diag, h])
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
      push_cast; ring
    simp_rw [hterm_d, ← Complex.ofReal_tsum, Complex.ofReal_re, tsum_mul_left,
      diagonalCutoffSum_def]
  have hlt_val : (∑' p : ℕ × ℕ, A_lt p).re =
      2 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re := by
    have heq : A_lt = fun p : ℕ × ℕ ↦ (2 : ℂ) * offDiagonalCutoffTerm p t := by
      ext p; dsimp only [A_lt]; rw [offDiagonalCutoffTerm_def]
      split_ifs with hp
      · rw [hA_eq p]; ring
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
  rw [hdiag_val, hlt_val, hgt_val]; ring

/-- **Hardy–Littlewood / Ingham critical-line second moment** proved unconditionally from standard
Lean axioms: `zetaMeanSq T - hardyLittlewoodMain T = O(T ^ (1/2) * log T)` as `T → ∞`. -/
theorem zetaMeanSq_sub_hardyLittlewoodMain_isBigO :
    (fun T : ℝ ↦ zetaMeanSq T - hardyLittlewoodMain T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
  obtain ⟨C_pole, hC_pole, hpole⟩ := exists_norm_zeta_sq_sub_completedMomentIntegral_le
  obtain ⟨C_st, hC_st, hst⟩ := exists_abs_completed_sub_approxMomentIntegral_le
  obtain ⟨C_diag_int, hC_diag_int, hdiag_int⟩ :=
    exists_integral_diagonalCutoffSum_sub_hardyLittlewoodMain_le
  obtain ⟨C_off, hC_off, hoff_int⟩ := exists_norm_integral_tsum_offDiagonalCutoffTerm_le
  let C_pt : ℝ := C_pole + C_st
  let I_0_200 : ℝ := ∫ t in (0 : ℝ)..200, ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
  let D_10_200 : ℝ := ∫ t in (10 : ℝ)..200, diagonalCutoffSum t
  let O_10_200 : ℝ := 4 * (∫ t in (10 : ℝ)..200, ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re
  let C_const : ℝ := |I_0_200| + |D_10_200| + |O_10_200| + |hardyLittlewoodMain 10|
  let C_tot : ℝ := C_pt + C_diag_int + 4 * C_off + C_const + 1
  refine IsBigO.of_bound C_tot ?_
  filter_upwards [eventually_ge_atTop (200 : ℝ)] with T hT
  have hT_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he
  have hT_half_ge1 : 1 ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hscale_ge1 : 1 ≤ T ^ (1 / 2 : ℝ) * Real.log T :=
    one_le_mul_of_one_le_of_one_le hT_half_ge1 hlogT_ge1
  rw [Real.norm_eq_abs,
    Real.norm_of_nonneg (by linarith [hscale_ge1] : 0 ≤ T ^ (1 / 2 : ℝ) * Real.log T)]
  have hcont_z : Continuous (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) := by
    refine Continuous.pow (continuous_norm.comp (continuous_iff_continuousAt.mpr fun t ↦ ?_)) 2
    have hne1 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ by
      have h1 : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
      rw [h, Complex.one_re] at h1
      norm_num at h1
    exact (differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun s : ℝ ↦ (1 / 2 : ℂ) + (s : ℂ) * Complex.I) (by fun_prop)
  have hz_split : zetaMeanSq T =
      I_0_200 + ∫ t in (200 : ℝ)..T, ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 := by
    rw [zetaMeanSq_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_z.intervalIntegrable 0 200) (hcont_z.intervalIntegrable 200 T)]
  have hint_D_10_200 : IntervalIntegrable diagonalCutoffSum volume 10 200 :=
    (continuousOn_diagonalCutoffSum.mono fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact Set.mem_Ioi.mpr (by linarith [ht.1])).intervalIntegrable
  have hint_D_200_T : IntervalIntegrable diagonalCutoffSum volume 200 T :=
    (continuousOn_diagonalCutoffSum.mono fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht
      exact Set.mem_Ioi.mpr (by linarith [ht.1])).intervalIntegrable
  have hD_split : (∫ t in (200 : ℝ)..T, diagonalCutoffSum t) =
      (∫ t in (10 : ℝ)..T, diagonalCutoffSum t) - D_10_200 := by
    have h := intervalIntegral.integral_add_adjacent_intervals hint_D_10_200 hint_D_200_T
    dsimp only [D_10_200]; linarith
  let offRe : ℝ → ℝ := fun t ↦ (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re
  have hcont_off : ContinuousOn offRe (Set.Ici (10 : ℝ)) :=
    Complex.continuous_re.comp_continuousOn continuousOn_tsum_offDiagonalCutoffTerm
  have hint_O_10_200 : IntervalIntegrable (fun t : ℝ ↦ ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t)
      volume 10 200 :=
    (continuousOn_tsum_offDiagonalCutoffTerm.mono fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht; exact ht.1).intervalIntegrable
  have hint_O_200_T : IntervalIntegrable (fun t : ℝ ↦ ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t)
      volume 200 T :=
    (continuousOn_tsum_offDiagonalCutoffTerm.mono fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht; change (10 : ℝ) ≤ t; linarith [ht.1]).intervalIntegrable
  have hint_OR_200_T : IntervalIntegrable (fun t : ℝ ↦ 4 * offRe t) volume 200 T :=
    ((hcont_off.mono fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht; change (10 : ℝ) ≤ t; linarith [ht.1]).const_mul
      4).intervalIntegrable
  have hO_split : (∫ t in (200 : ℝ)..T, 4 * offRe t) =
      4 * (∫ t in (10 : ℝ)..T, ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re - O_10_200 := by
    rw [intervalIntegral.integral_const_mul]
    have hre200 : (∫ t in (200 : ℝ)..T, offRe t) =
        (∫ t in (200 : ℝ)..T, ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re :=
      Complex.reCLM.intervalIntegral_comp_comm hint_O_200_T
    have hadj := congrArg Complex.re
      (intervalIntegral.integral_add_adjacent_intervals hint_O_10_200 hint_O_200_T)
    rw [Complex.add_re] at hadj
    rw [hre200]; dsimp only [O_10_200]; linarith
  have hpt_200 : ∀ t : ℝ, 200 ≤ t →
      |‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 -
          (diagonalCutoffSum t + 4 * offRe t)| ≤
        C_pt * t⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hp_t := hpole t ht
    have hs_t := hst t ht
    have happ_t := re_approxMomentIntegral_eq ht_pos
    have hcast_re : ∀ z : ℂ, (Real.pi⁻¹ * z).re = (((Real.pi⁻¹ : ℝ) : ℂ) * z).re :=
      fun _ ↦ rfl
    rw [hcast_re] at hp_t hs_t
    rw [happ_t] at hs_t
    rw [critPt_def] at hp_t
    have ht2_le : t ^ (-2 : ℝ) ≤ t⁻¹ := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t)
        (by norm_num : (-2 : ℝ) ≤ -1)
      rwa [Real.rpow_neg_one] at h1
    have htri := abs_sub_le (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2)
      ((((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re)
      (diagonalCutoffSum t + 4 * offRe t)
    have hp_t' : |‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 -
        (((Real.pi⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ, completedMomentIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re| ≤
        C_pole * t⁻¹ :=
      hp_t.trans (mul_le_mul_of_nonneg_left ht2_le hC_pole.le)
    rw [div_eq_mul_inv] at hs_t
    dsimp only [C_pt, offRe] at *
    linarith
  have hint_rem_200 : |(∫ t in (200 : ℝ)..T, ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) -
      ((∫ t in (200 : ℝ)..T, diagonalCutoffSum t) + ∫ t in (200 : ℝ)..T, 4 * offRe t)| ≤
      C_pt * Real.log T := by
    rw [← intervalIntegral.integral_add hint_D_200_T hint_OR_200_T,
      ← intervalIntegral.integral_sub (hcont_z.intervalIntegrable 200 T)
        (hint_D_200_T.add hint_OR_200_T)]
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ C_pt * t⁻¹) volume 200 T :=
      ((ContinuousOn.inv₀ continuousOn_id fun t ht ↦ by
        rw [Set.uIcc_of_le hT] at ht
        dsimp only [id_eq]; linarith [ht.1]).const_mul C_pt).intervalIntegrable
    have hle := intervalIntegral.norm_integral_le_of_norm_le hT
      (Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hpt_200 t ht.1.le) hint_inv
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv (by rw [Set.uIcc_of_le hT]; intro h0; linarith [h0.1]),
      Real.log_div hT_pos.ne' (by norm_num)] at hle
    have hlog200_nn : 0 ≤ Real.log 200 := Real.log_nonneg (by norm_num)
    nlinarith [hC_pole, hC_st]
  have hdiag_T := hdiag_int 10 T (by norm_num) (by linarith)
  have hoff_T : |(∫ t in (10 : ℝ)..T, ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re| ≤
      C_off * (T ^ (1 / 2 : ℝ) * Real.log T) :=
    (Complex.abs_re_le_norm _).trans (hoff_int T (by linarith))
  have hid_all : zetaMeanSq T - hardyLittlewoodMain T =
      ((∫ t in (200 : ℝ)..T, ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) -
        ((∫ t in (200 : ℝ)..T, diagonalCutoffSum t) + ∫ t in (200 : ℝ)..T, 4 * offRe t)) +
      ((∫ t in (10 : ℝ)..T, diagonalCutoffSum t) -
        (hardyLittlewoodMain T - hardyLittlewoodMain 10)) +
      4 * (∫ t in (10 : ℝ)..T, ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re +
      (I_0_200 - D_10_200 - O_10_200 - hardyLittlewoodMain 10) := by
    rw [hz_split, hD_split, hO_split]; ring
  rw [hid_all]
  have hconst_le : |I_0_200 - D_10_200 - O_10_200 - hardyLittlewoodMain 10| ≤ C_const := by
    dsimp only [C_const]
    linarith [abs_sub (I_0_200 - D_10_200 - O_10_200) (hardyLittlewoodMain 10),
      abs_sub (I_0_200 - D_10_200) O_10_200,
      abs_sub I_0_200 D_10_200]
  have htri_all : |((∫ t in (200 : ℝ)..T, ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) -
        ((∫ t in (200 : ℝ)..T, diagonalCutoffSum t) + ∫ t in (200 : ℝ)..T, 4 * offRe t)) +
      ((∫ t in (10 : ℝ)..T, diagonalCutoffSum t) -
        (hardyLittlewoodMain T - hardyLittlewoodMain 10)) +
      4 * (∫ t in (10 : ℝ)..T, ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re +
      (I_0_200 - D_10_200 - O_10_200 - hardyLittlewoodMain 10)| ≤
      |(∫ t in (200 : ℝ)..T, ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) -
        ((∫ t in (200 : ℝ)..T, diagonalCutoffSum t) + ∫ t in (200 : ℝ)..T, 4 * offRe t)| +
      |(∫ t in (10 : ℝ)..T, diagonalCutoffSum t) -
        (hardyLittlewoodMain T - hardyLittlewoodMain 10)| +
      4 * |(∫ t in (10 : ℝ)..T, ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re| + C_const := by
    set X₁ := (∫ t in (200 : ℝ)..T, ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) -
      ((∫ t in (200 : ℝ)..T, diagonalCutoffSum t) + ∫ t in (200 : ℝ)..T, 4 * offRe t)
    set X₂ := (∫ t in (10 : ℝ)..T, diagonalCutoffSum t) -
      (hardyLittlewoodMain T - hardyLittlewoodMain 10)
    set X₃ := (∫ t in (10 : ℝ)..T, ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re
    set X₄ := I_0_200 - D_10_200 - O_10_200 - hardyLittlewoodMain 10
    have h4x : |4 * X₃| = 4 * |X₃| := by rw [abs_mul, abs_of_pos (by norm_num)]
    linarith [abs_add_le (X₁ + X₂ + 4 * X₃) X₄, abs_add_le (X₁ + X₂) (4 * X₃),
      abs_add_le X₁ X₂, h4x, hconst_le]
  have hlog_le_scale : Real.log T ≤ T ^ (1 / 2 : ℝ) * Real.log T :=
    le_mul_of_one_le_left (by linarith) hT_half_ge1
  have hhalf_le_scale : T ^ (1 / 2 : ℝ) ≤ T ^ (1 / 2 : ℝ) * Real.log T :=
    le_mul_of_one_le_right (by positivity) hlogT_ge1
  have hC_const_nn : 0 ≤ C_const := by dsimp only [C_const]; positivity
  dsimp only [C_tot]
  nlinarith [htri_all, hint_rem_200, hdiag_T, hoff_T, hlog_le_scale, hhalf_le_scale, hscale_ge1,
    hC_pole, hC_st, hC_diag_int, hC_off, hC_const_nn]

end RiemannZeta
