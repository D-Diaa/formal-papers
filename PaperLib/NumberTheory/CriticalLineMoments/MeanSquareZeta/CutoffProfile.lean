/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.GaussianCutoff

import PaperLib.NumberTheory.CriticalLineMoments.MellinContour
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Higher-Order Decay, Time Derivatives, and Sharp Diagonal Shift for the Gaussian-Mellin Cutoff

This module (in namespace `PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta`)
establishes the cutoff regularity, arbitrary-order polynomial decay, and diagonal contour-shift
estimates needed for the smoothed critical-line second moment under standard Lean axioms:

1. **Higher-order decay and time derivatives of the Gaussian-Mellin cutoff**:
   proves `(gaussianCutoff u).re ≤ C * min 1 (u ^ (-A))` for all `A ≥ 0` and `u > 0`, defines the
   time weight `cutoffTimeWeight K t = (gaussianCutoff (K / t)).re` together with its first two
   explicit `t`-derivatives `cutoffTimeDeriv1` and `cutoffTimeDeriv2`, proves continuity of
   `cutoffTimeDeriv2`, and establishes uniform `min(1, (K / t) ^ (-A))` decay bounds on both
   derivatives for every `A ≥ 0`.
2. **Sharp `O(t ^ (-3/4))` diagonal contour shift**:
   shifts the vertical Mellin integral for `diagonalCutoffSum t` from `Re(w) = 1` across the double
   pole at `w = 0` to `Re(w) = -3/4`, upgrading the diagonal remainder to `O(t ^ (-3/4))` for all
   `t ≥ 10`.

## Main declarations

- `cutoffTimeWeight`, `cutoffTimeDeriv1`, `cutoffTimeDeriv2`:
  real time-cutoff profile and its first two derivatives.
- `hasDerivAt_cutoffTimeWeight`, `hasDerivAt_cutoffTimeDeriv1`,
  `continuousAt_cutoffTimeDeriv2`, `exists_cutoffTimeDeriv_bounds`:
  derivative formulas, continuity of the second derivative, and `min(1, (K / t) ^ (-A))` decay
  bounds for every `A ≥ 0`.
- `exists_re_gaussianCutoff_rpow_le`:
  `O(min(1, u ^ (-A)))` polynomial decay of `gaussianCutoff` for every `A ≥ 0`.
- `exists_diagonalCutoffSum_sub_main_three_quarters_le`:
  `O(t ^ (-3/4))` asymptotic for `diagonalCutoffSum t`.
-/

open Asymptotics Complex Filter MeasureTheory Real RiemannZeta Set Topology
open PaperLib.RiemannZeta (gaussianCutoff gaussianCutoff_def hasDerivAt_gaussianCutoff_re
  gaussianCutoff_eq_ofReal_re re_gaussianCutoff_nonneg exists_re_gaussianCutoff_le
  diagonalCutoffSum diagonalCutoffSum_def)

namespace PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta

/-! ### 1. Time Derivatives and Higher-Order Decay of the Gaussian-Mellin Cutoff -/

/-- Real Gaussian-Mellin time-cutoff profile `t ↦ (gaussianCutoff (K / t)).re`. -/
@[expose] public noncomputable def cutoffTimeWeight (K t : ℝ) : ℝ :=
  (gaussianCutoff (K / t)).re

/-- First derivative with respect to `t` of `cutoffTimeWeight K t` for `K > 0` and `t > 0`. -/
public noncomputable def cutoffTimeDeriv1 (K t : ℝ) : ℝ :=
  (2 * √Real.pi * t)⁻¹ * Real.exp (-(Real.log (K / t) ^ 2 / 4))

/-- Second derivative with respect to `t` of `cutoffTimeWeight K t` for `K > 0` and `t > 0`. -/
public noncomputable def cutoffTimeDeriv2 (K t : ℝ) : ℝ :=
  -(2 * √Real.pi * t ^ 2)⁻¹ * (1 - Real.log (K / t) / 2) *
    Real.exp (-(Real.log (K / t) ^ 2 / 4))

/-- Derivative formula `HasDerivAt (cutoffTimeWeight K) (cutoffTimeDeriv1 K t) t` for `K > 0` and
`t > 0`. -/
public theorem hasDerivAt_cutoffTimeWeight {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    HasDerivAt (cutoffTimeWeight K) (cutoffTimeDeriv1 K t) t := by
  have hu_pos : 0 < K / t := div_pos hK ht
  have hd_u : HasDerivAt (fun s : ℝ ↦ K / s) (-(K / t ^ 2)) t := by
    simpa [div_eq_mul_inv, sq] using (hasDerivAt_inv ht.ne').const_mul K
  have hd_comp := (hasDerivAt_gaussianCutoff_re hu_pos).comp t hd_u
  have hev_w : cutoffTimeWeight K =ᶠ[𝓝 t] ((fun x ↦ (gaussianCutoff x).re) ∘ HDiv.hDiv K) :=
    Eventually.of_forall fun _ ↦ rfl
  refine (hd_comp.congr_of_eventuallyEq hev_w).congr_deriv ?_
  dsimp only [cutoffTimeDeriv1]
  have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ht_ne : t ≠ 0 := ht.ne'
  have hK_ne : K ≠ 0 := hK.ne'
  field_simp [ht_ne, hK_ne, hsqrt_ne]

/-- Derivative formula `HasDerivAt (cutoffTimeDeriv1 K) (cutoffTimeDeriv2 K t) t` for `K > 0` and
`t > 0`. -/
public theorem hasDerivAt_cutoffTimeDeriv1 {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    HasDerivAt (cutoffTimeDeriv1 K) (cutoffTimeDeriv2 K t) t := by
  have hd_inv : HasDerivAt (fun s : ℝ ↦ (2 * √Real.pi)⁻¹ * s⁻¹)
      ((2 * √Real.pi)⁻¹ * (-(t ^ 2)⁻¹)) t :=
    (hasDerivAt_inv ht.ne').const_mul (2 * √Real.pi)⁻¹
  have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log K - Real.log s) (0 - t⁻¹) t :=
    (hasDerivAt_const t (Real.log K)).sub (Real.hasDerivAt_log ht.ne')
  have hd_arg : HasDerivAt (fun s : ℝ ↦ -((Real.log K - Real.log s) ^ 2 / 4))
      (-((2 * (Real.log K - Real.log t) * (0 - t⁻¹)) / 4)) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (Real.log K - Real.log s) ^ 2)
        (2 * (Real.log K - Real.log t) ^ (2 - 1) * (0 - t⁻¹)) t :=
      hd_log.pow 2
    have hneg := (hsq.div_const 4).neg
    refine (hneg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [pow_one]
  have hd_prod := hd_inv.mul hd_arg.exp
  have hev : cutoffTimeDeriv1 K =ᶠ[𝓝 t]
      ((fun s ↦ (2 * √Real.pi)⁻¹ * s⁻¹) *
        fun s ↦ Real.exp (-((Real.log K - Real.log s) ^ 2 / 4))) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    change cutoffTimeDeriv1 K s =
      ((2 * √Real.pi)⁻¹ * s⁻¹) * Real.exp (-((Real.log K - Real.log s) ^ 2 / 4))
    dsimp only [cutoffTimeDeriv1]
    rw [mul_inv, Real.log_div hK.ne' hs.ne']
  refine (hd_prod.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [cutoffTimeDeriv2]
  rw [Real.log_div hK.ne' ht.ne']
  have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp [ht_ne, hsqrt_ne]
  ring

/-- Continuity of `cutoffTimeDeriv2 K` at `t` for `K > 0` and `t > 0`. -/
public theorem continuousAt_cutoffTimeDeriv2 {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    ContinuousAt (cutoffTimeDeriv2 K) t := by
  have hdiv : ContinuousAt (fun s : ℝ ↦ K / s) t :=
    continuousAt_const.div continuousAt_id ht.ne'
  have hlog : ContinuousAt (fun s : ℝ ↦ Real.log (K / s)) t :=
    (Real.continuousAt_log (div_pos hK ht).ne').comp hdiv
  have hinv : ContinuousAt (fun s : ℝ ↦ -(2 * √Real.pi * s ^ 2)⁻¹) t := by
    refine ContinuousAt.neg (ContinuousAt.inv₀ ?_ ?_)
    · exact continuousAt_const.mul (continuousAt_id.pow 2)
    · exact (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)) (sq_pos_of_pos ht)).ne'
  have hlin : ContinuousAt (fun s : ℝ ↦ 1 - Real.log (K / s) / 2) t :=
    continuousAt_const.sub (hlog.div_const 2)
  have hexp : ContinuousAt (fun s : ℝ ↦ Real.exp (-(Real.log (K / s) ^ 2 / 4))) t :=
    Real.continuous_exp.continuousAt.comp ((hlog.pow 2).div_const 4).neg
  exact (hinv.mul hlin).mul hexp

/-- Uniform `min(1, (K / t) ^ (-A))` decay bounds for `cutoffTimeDeriv1 K t` and
`cutoffTimeDeriv2 K t` across all `K > 0` and `t > 0`, for any `A ≥ 0`. -/
public theorem exists_cutoffTimeDeriv_bounds (A : ℝ) (hA : 0 ≤ A) :
    ∃ C_d : ℝ, 0 < C_d ∧ ∀ (K t : ℝ), 0 < K → 0 < t →
      |cutoffTimeDeriv1 K t| ≤ (C_d / t) * min 1 ((K / t) ^ (-A)) ∧
      |cutoffTimeDeriv2 K t| ≤ (C_d / t ^ 2) * min 1 ((K / t) ^ (-A)) := by
  obtain ⟨B_lin, hB_lin_pos, hB_lin_bd⟩ :=
    exists_rpow_mul_exp_neg_le (A := 1) (η := 1 / 8) (by norm_num)
  let c_A : ℝ := (A + 1 / 8) ^ 2
  let C_raw : ℝ := (2 * √Real.pi)⁻¹ * max (B_lin * Real.exp 1) (B_lin * Real.exp c_A)
  let C_d : ℝ := C_raw + 1
  refine ⟨C_d, by positivity, fun K t hK ht ↦ ?_⟩
  set u : ℝ := K / t
  have hu_pos : 0 < u := div_pos hK ht
  set x : ℝ := Real.log u
  have hexp_core : (1 + |x| / 2) * Real.exp (-(x ^ 2 / 4)) ≤
      max (B_lin * Real.exp 1) (B_lin * Real.exp c_A) * min 1 (u ^ (-A)) := by
    have hlin : 1 + |x| / 2 ≤ 1 + |x| := by linarith [abs_nonneg x]
    have hB_x : (1 + |x|) * Real.exp (-(1 / 8) * |x|) ≤ B_lin := by
      have h := hB_lin_bd |x| (abs_nonneg x)
      rwa [Real.rpow_one] at h
    rcases le_or_gt 1 u with hu1 | hu1
    · have hmin : min 1 (u ^ (-A)) = u ^ (-A) :=
        min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hu1 (neg_nonpos.mpr hA))
      have hx_nn : 0 ≤ x := Real.log_nonneg hu1
      have hquad : -(x ^ 2 / 4) ≤ -(1 / 8) * |x| + c_A + (-A) * x := by
        rw [abs_of_nonneg hx_nn]
        dsimp only [c_A]
        nlinarith [sq_nonneg (x / 2 - (A + 1 / 8))]
      have hexp_le : Real.exp (-(x ^ 2 / 4)) ≤
          Real.exp (-(1 / 8) * |x|) * Real.exp c_A * u ^ (-A) := by
        calc Real.exp (-(x ^ 2 / 4))
            ≤ Real.exp (-(1 / 8) * |x| + c_A + (-A) * x) := Real.exp_le_exp.mpr hquad
          _ = Real.exp (-(1 / 8) * |x|) * Real.exp c_A * Real.exp (x * (-A)) := by
              rw [Real.exp_add, Real.exp_add, mul_comm (-A) x]
          _ = Real.exp (-(1 / 8) * |x|) * Real.exp c_A * u ^ (-A) := by
              rw [← Real.rpow_def_of_pos hu_pos]
      rw [hmin]
      calc (1 + |x| / 2) * Real.exp (-(x ^ 2 / 4))
          ≤ (1 + |x|) * (Real.exp (-(1 / 8) * |x|) * Real.exp c_A * u ^ (-A)) :=
            mul_le_mul hlin hexp_le (Real.exp_pos _).le (by positivity)
        _ = (((1 + |x|) * Real.exp (-(1 / 8) * |x|)) * Real.exp c_A) * u ^ (-A) := by ring
        _ ≤ (B_lin * Real.exp c_A) * u ^ (-A) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hB_x (Real.exp_pos _).le)
              (Real.rpow_nonneg hu_pos.le _)
        _ ≤ max (B_lin * Real.exp 1) (B_lin * Real.exp c_A) * u ^ (-A) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu_pos.le _)
    · have hmin : min 1 (u ^ (-A)) = 1 :=
        min_eq_left (by
          have h := Real.rpow_le_rpow_of_exponent_ge hu_pos hu1.le (neg_nonpos.mpr hA)
          simpa using h)
      have hquad : -(x ^ 2 / 4) ≤ -(1 / 8) * |x| + 1 := by
        have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
        nlinarith [sq_nonneg (|x| - 1 / 4), abs_nonneg x, hsq]
      have hexp_le : Real.exp (-(x ^ 2 / 4)) ≤ Real.exp (-(1 / 8) * |x|) * Real.exp 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hquad
      rw [hmin, mul_one]
      calc (1 + |x| / 2) * Real.exp (-(x ^ 2 / 4))
          ≤ (1 + |x|) * (Real.exp (-(1 / 8) * |x|) * Real.exp 1) :=
            mul_le_mul hlin hexp_le (Real.exp_pos _).le (by positivity)
        _ = ((1 + |x|) * Real.exp (-(1 / 8) * |x|)) * Real.exp 1 := by ring
        _ ≤ B_lin * Real.exp 1 :=
            mul_le_mul_of_nonneg_right hB_x (Real.exp_pos _).le
        _ ≤ max (B_lin * Real.exp 1) (B_lin * Real.exp c_A) := le_max_left _ _
  have hmin_nn : 0 ≤ min 1 (u ^ (-A)) :=
    le_min zero_le_one (Real.rpow_nonneg hu_pos.le _)
  have hC_lt : C_raw ≤ C_d := by
    dsimp only [C_d]
    linarith
  constructor
  · dsimp only [cutoffTimeDeriv1]
    rw [abs_of_nonneg (by positivity)]
    have h1_le : (1 : ℝ) ≤ 1 + |x| / 2 := by linarith [abs_nonneg x]
    have hstep : Real.exp (-(x ^ 2 / 4)) ≤
        max (B_lin * Real.exp 1) (B_lin * Real.exp c_A) * min 1 (u ^ (-A)) := by
      calc Real.exp (-(x ^ 2 / 4))
          = 1 * Real.exp (-(x ^ 2 / 4)) := (one_mul _).symm
        _ ≤ (1 + |x| / 2) * Real.exp (-(x ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_right h1_le (Real.exp_pos _).le
        _ ≤ max (B_lin * Real.exp 1) (B_lin * Real.exp c_A) * min 1 (u ^ (-A)) := hexp_core
    calc (2 * √Real.pi * t)⁻¹ * Real.exp (-(x ^ 2 / 4))
        ≤ (2 * √Real.pi * t)⁻¹ *
            (max (B_lin * Real.exp 1) (B_lin * Real.exp c_A) * min 1 (u ^ (-A))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (C_raw / t) * min 1 (u ^ (-A)) := by
          dsimp only [C_raw]
          rw [mul_inv]
          ring
      _ ≤ (C_d / t) * min 1 (u ^ (-A)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC_lt ht.le) hmin_nn
  · dsimp only [cutoffTimeDeriv2]
    have habs_lin : |1 - x / 2| ≤ 1 + |x| / 2 := by
      have h := abs_sub_le (1 : ℝ) 0 (x / 2)
      have h2 : |0 - x / 2| = |x| / 2 := by
        rw [zero_sub, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      rw [sub_zero, abs_one, h2] at h
      exact h
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.exp_pos _).le]
    calc (2 * √Real.pi * t ^ 2)⁻¹ * |1 - x / 2| * Real.exp (-(x ^ 2 / 4))
        ≤ (2 * √Real.pi * t ^ 2)⁻¹ * ((1 + |x| / 2) * Real.exp (-(x ^ 2 / 4))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right habs_lin (Real.exp_pos _).le) (by positivity)
      _ ≤ (2 * √Real.pi * t ^ 2)⁻¹ *
            (max (B_lin * Real.exp 1) (B_lin * Real.exp c_A) * min 1 (u ^ (-A))) :=
          mul_le_mul_of_nonneg_left hexp_core (by positivity)
      _ = (C_raw / t ^ 2) * min 1 (u ^ (-A)) := by
          dsimp only [C_raw]
          rw [mul_inv]
          ring
      _ ≤ (C_d / t ^ 2) * min 1 (u ^ (-A)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC_lt (sq_nonneg t)) hmin_nn

/-- Arbitrary polynomial `O(min(1, u ^ (-A)))` decay of `(gaussianCutoff u).re` on `(0, ∞)`
for every `A ≥ 0`. -/
public theorem exists_re_gaussianCutoff_rpow_le (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u →
      (gaussianCutoff u).re ≤ C * min 1 (u ^ (-A)) := by
  exact exists_re_gaussianCutoff_le hA

/-! ### 2. Sharp `O(t ^ (-3/4))` Diagonal Contour Shift -/

private noncomputable def sharpDiagIntegrand (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (w * (Real.log (t / (2 * Real.pi)) : ℂ)) *
    riemannZeta (1 + 2 * w) * (Complex.exp (w ^ 2) / w)

private lemma one_le_norm_one_add_mul_I_aux (y : ℝ) :
    (1 : ℝ) ≤ ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ := by
  have hre : ((1 : ℂ) + (y : ℂ) * Complex.I).re = 1 := by simp
  have habs : |((1 : ℂ) + (y : ℂ) * Complex.I).re| = 1 := by
    rw [hre]
    norm_num
  calc (1 : ℝ) = |((1 : ℂ) + (y : ℂ) * Complex.I).re| := habs.symm
    _ ≤ ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _

private lemma norm_gaussianCutoffIntegrand_le_aux {u : ℝ} (hu : 0 < u) (y : ℝ) :
    ‖(u : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
      (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
        ((1 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      u⁻¹ * Real.exp 1 * Real.exp (-1 * y ^ 2) := by
  have hre_sq : (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2).re = 1 - y ^ 2 := by
    rw [sq]
    simp [Complex.mul_re]
    ring
  rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu,
    show (-((1 : ℂ) + (y : ℂ) * Complex.I)).re = -1 by simp, Real.rpow_neg_one, Complex.norm_exp,
    hre_sq, sub_eq_add_neg, Real.exp_add]
  have hdiv : Real.exp 1 * Real.exp (-(y ^ 2)) / ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ ≤
      Real.exp 1 * Real.exp (-(y ^ 2)) :=
    div_le_self (by positivity) (one_le_norm_one_add_mul_I_aux y)
  calc u⁻¹ * (Real.exp 1 * Real.exp (-(y ^ 2)) / ‖(1 : ℂ) + (y : ℂ) * Complex.I‖)
      ≤ u⁻¹ * (Real.exp 1 * Real.exp (-(y ^ 2))) :=
        mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hu.le)
    _ = u⁻¹ * Real.exp 1 * Real.exp (-1 * y ^ 2) := by
        rw [show -(y ^ 2) = -1 * y ^ 2 by ring]
        ring

private lemma diagonalCutoffSum_eq_re_sharpDiagIntegrand {t : ℝ} (ht : 0 < t) :
    diagonalCutoffSum t =
      (Real.pi⁻¹ * ∫ y : ℝ, sharpDiagIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re := by
  have hsum3 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-3 : ℝ)) := by
    have h := (Real.summable_nat_rpow.mpr (by norm_num : (-3 : ℝ) < -1)).comp_injective
      Nat.succ_injective
    exact h.congr fun n ↦ by simp [Function.comp]
  let G_n : ℕ → ℝ → ℂ := fun n y ↦
    ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
      ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t : ℝ) : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
      (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (y : ℂ) * Complex.I))
  have hdom_y : Integrable
      (fun y : ℝ ↦ (t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)) volume :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  have hG_norm : ∀ (n : ℕ) (y : ℝ),
      ‖G_n n y‖ ≤ ((n : ℝ) + 1) ^ (-3 : ℝ) *
        ((t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)) := by
    intro n y
    have hu_pos : 0 < 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t := by positivity
    dsimp only [G_n]
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpt := norm_gaussianCutoffIntegrand_le_aux hu_pos y
    have halg : ((n : ℝ) + 1)⁻¹ *
        ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t)⁻¹ * Real.exp 1 * Real.exp (-1 * y ^ 2)) =
        ((n : ℝ) + 1) ^ (-3 : ℝ) *
          ((t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)) := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le, Real.rpow_natCast]
      field_simp [hn.ne', Real.pi_ne_zero, ht.ne']
    exact (mul_le_mul_of_nonneg_left hpt (by positivity)).trans_eq halg
  have hG_int : ∀ n : ℕ, Integrable (G_n n) volume := by
    intro n
    have hu_pos : 0 < 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t := by positivity
    refine (hdom_y.const_mul (((n : ℝ) + 1) ^ (-3 : ℝ))).mono' ?_
      (Eventually.of_forall (hG_norm n))
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [G_n]
    have hcp : (fun y : ℝ ↦
        ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t : ℝ) : ℂ) ^
          (-((1 : ℂ) + (y : ℂ) * Complex.I))) =
        fun y : ℝ ↦ Complex.exp
          (-((1 : ℂ) + (y : ℂ) * Complex.I) *
            (Real.log (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t) : ℂ)) := by
      ext y
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
        ← Complex.ofReal_log hu_pos.le, mul_comm]
    refine (continuous_const.mul ?_).mul
      ((by fun_prop : Continuous _).div (by fun_prop) fun y h ↦ ?_)
    · rw [hcp]
      fun_prop
    · have h1 := one_le_norm_one_add_mul_I_aux y
      rw [h, norm_zero] at h1
      linarith
  let I_dom : ℝ := ∫ y : ℝ, (t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)
  have hsum_int : Summable (fun n : ℕ ↦ ∫ y : ℝ, ‖G_n n y‖) := by
    refine (hsum3.mul_right I_dom).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hle := integral_mono (hG_int n).norm (hdom_y.const_mul (((n : ℝ) + 1) ^ (-3 : ℝ)))
      (hG_norm n)
    rwa [integral_const_mul] at hle
  have hlhs_c : ((diagonalCutoffSum t : ℝ) : ℂ) =
      ((Real.pi⁻¹ : ℝ) : ℂ) * ∑' n : ℕ, ∫ y : ℝ, G_n n y := by
    rw [diagonalCutoffSum_def, Complex.ofReal_mul, Complex.ofReal_tsum,
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hu_pos : 0 < 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t := by positivity
    rw [Complex.ofReal_mul, ← gaussianCutoff_eq_ofReal_re hu_pos, gaussianCutoff_def]
    dsimp only [G_n]
    have hconst : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
        (∫ y : ℝ, ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t : ℝ) : ℂ) ^
            (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (y : ℂ) * Complex.I))) =
        ∫ y : ℝ, ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
          ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t : ℝ) : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
            ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have h2pi : ∀ z : ℂ,
        ((2 : ℝ) : ℂ) * (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * z)) =
        ((Real.pi⁻¹ : ℝ) : ℂ) * (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * z) := fun z ↦ by
      push_cast
      field_simp [Real.pi_ne_zero]
    rw [h2pi, hconst]
  have htsum_y : ∀ y : ℝ, (∑' n : ℕ, G_n n y) =
      sharpDiagIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    dsimp only [G_n, sharpDiagIntegrand]
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hre3 : 1 < (1 + 2 * w).re := by simp [w]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre3, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    have hu_pos : 0 < 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t := by positivity
    have hlog_u : Real.log (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t) =
        2 * Real.log ((n : ℝ) + 1) - Real.log (t / (2 * Real.pi)) := by
      rw [Real.log_div (by positivity) ht.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_div ht.ne' (by positivity)]
      push_cast
      ring
    have hcpow_u : ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t : ℝ) : ℂ) ^ (-w) =
        Complex.exp (w * (Real.log (t / (2 * Real.pi)) : ℂ)) *
          Complex.exp (-(2 * w) * (Real.log ((n : ℝ) + 1) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
        ← Complex.ofReal_log hu_pos.le, hlog_u, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hcpow_n : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(2 * w) * (Real.log ((n : ℝ) + 1) : ℂ)) =
        1 / ((n : ℂ) + 1) ^ (1 + 2 * w) := by
      have hn_eq : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [one_div, hn_eq, ← Complex.cpow_neg,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le]
      have hinv_n : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) =
          Complex.exp (-(Real.log ((n : ℝ) + 1) : ℂ)) := by
        rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hn_pos, Complex.ofReal_inv]
      rw [hinv_n, ← Complex.exp_add]
      congr 1
      ring
    calc ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
            ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t : ℝ) : ℂ) ^ (-w) *
            (Complex.exp (w ^ 2) / w)
        = Complex.exp (w * (Real.log (t / (2 * Real.pi)) : ℂ)) *
            (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
              Complex.exp (-(2 * w) * (Real.log ((n : ℝ) + 1) : ℂ))) *
            (Complex.exp (w ^ 2) / w) := by
              rw [hcpow_u]
              ring
      _ = Complex.exp (w * (Real.log (t / (2 * Real.pi)) : ℂ)) *
            (1 / ((n : ℂ) + 1) ^ (1 + 2 * w)) * (Complex.exp (w ^ 2) / w) := by
              rw [hcpow_n]
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hsum_int] at hlhs_c
  simp_rw [htsum_y] at hlhs_c
  have hre := congrArg Complex.re hlhs_c
  simpa using hre

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * |y|)) volume := by
  have hL : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * |y|)) (Set.Iic (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Iic hc 0).congr_fun ?_ measurableSet_Iic
    intro y hy
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp hy)]
    ring_nf
  have hR : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * |y|)) (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun ?_ measurableSet_Ioi
    intro y hy
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hy)]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hL.union hR

private lemma integrable_sharpDiagIntegrand_vertical (t : ℝ) {σ : ℝ}
    (hσ : σ = -(3 / 4 : ℝ) ∨ σ = 1) :
    Integrable (fun y : ℝ ↦ sharpDiagIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)) volume := by
  obtain ⟨Cζ, Aζ, hCζ, _, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (-1) 3
  obtain ⟨B_g, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := Aζ) (η := 1 / 2) (by norm_num)
  have hσ_ne0 : σ ≠ 0 := by
    rcases hσ with rfl | rfl
    · norm_num
    · norm_num
  let L_t : ℂ := (Real.log (t / (2 * Real.pi)) : ℂ)
  have hcont : Continuous
      (fun y : ℝ ↦ sharpDiagIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hw0 : w ≠ 0 := fun h ↦ hσ_ne0 (by simpa [w] using congrArg Complex.re h)
    have h12w : 1 + 2 * w ≠ 1 := fun h ↦ hw0 (by linear_combination (1 / 2 : ℂ) * h)
    have hd_e1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z * L_t)) w :=
      Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.mul_const L_t)
    have hd_z : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (1 + 2 * z)) w :=
      (differentiableAt_riemannZeta h12w).comp w
        ((differentiableAt_const 1).add (differentiableAt_id.const_mul 2))
    have hd_e2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2) / z) w :=
      (Complex.differentiable_exp.differentiableAt.comp w
        (differentiableAt_id.pow 2)).div differentiableAt_id hw0
    have hd : DifferentiableAt ℂ (sharpDiagIntegrand t) w := (hd_e1.mul hd_z).mul hd_e2
    exact hd.continuousAt.comp (f := fun v : ℝ ↦ (σ : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
  obtain ⟨M_c, hM_c⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont.continuousOn
  let E_σ : ℝ := Real.exp (σ * Real.log (t / (2 * Real.pi)) + σ ^ 2)
  let K_σ : ℝ := max (max M_c 0 * Real.exp (1 / 2))
    (2 * E_σ * Cζ * (3 : ℝ) ^ (max Aζ 0) * B_g)
  have hdom_σ : Integrable (fun y : ℝ ↦ K_σ * Real.exp (-(1 / 2) * |y|)) volume :=
    (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K_σ
  refine hdom_σ.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rcases le_or_gt (1 : ℝ) |y| with hy | hy
  · set w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hσ_lo : -(3 / 4 : ℝ) ≤ σ := by
      rcases hσ with rfl | rfl
      · norm_num
      · norm_num
    have hσ_hi : σ ≤ 1 := by
      rcases hσ with rfl | rfl
      · norm_num
      · norm_num
    have hre_lo : (-1 : ℝ) ≤ (1 + 2 * w).re := by
      simp only [w, add_re, one_re, mul_re, re_ofNat, ofReal_re, im_ofNat, mul_zero,
        I_re, ofReal_im, I_im, mul_one, sub_self, add_zero]
      linarith
    have hre_hi : (1 + 2 * w).re ≤ 3 := by
      simp only [w, add_re, one_re, mul_re, re_ofNat, ofReal_re, im_ofNat, mul_zero,
        I_re, ofReal_im, I_im, mul_one, sub_self, add_zero]
      linarith
    have him_ge : 1 ≤ |(1 + 2 * w).im| := by
      simp only [w, add_im, one_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, ofReal_re,
        I_im, mul_one, ofReal_im, I_re, zero_add, abs_mul, Nat.abs_ofNat]
      linarith
    have hζ := hζ_strip (1 + 2 * w) hre_lo hre_hi him_ge
    have him_2w : |(1 + 2 * w).im| = 2 * |y| := by simp [w, abs_mul]
    rw [him_2w] at hζ
    have hrpow_2y : (1 + 2 * |y|) ^ Aζ ≤ (3 : ℝ) ^ (max Aζ 0) * (1 + |y|) ^ Aζ := by
      rcases le_or_gt 0 Aζ with hA | hA
      · rw [max_eq_left hA, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg y]) hA
      · have h1 : (1 + 2 * |y|) ^ Aζ ≤ (1 + |y|) ^ Aζ :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [abs_nonneg y]) hA.le
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (max Aζ 0) :=
          Real.one_le_rpow (by norm_num) (le_max_right _ _)
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |y|) Aζ]
    have hw_inv : ‖w‖⁻¹ ≤ 2 := by
      have hw_ge : (1 / 2 : ℝ) ≤ ‖w‖ := by
        calc (1 / 2 : ℝ) ≤ |y| := by linarith
          _ = |w.im| := by simp [w]
          _ ≤ ‖w‖ := Complex.abs_im_le_norm w
      rw [inv_le_comm₀ (by linarith) two_pos]
      norm_num
      exact hw_ge
    dsimp only [sharpDiagIntegrand]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (w * (Real.log (t / (2 * Real.pi)) : ℂ)).re =
        σ * Real.log (t / (2 * Real.pi)) := by simp [w, Complex.mul_re]
    have hre2 : (w ^ 2).re = σ ^ 2 - y ^ 2 := by
      rw [sq]
      simp [w, Complex.mul_re]
      ring
    rw [hre1, hre2, sub_eq_add_neg, Real.exp_add]
    have hy_sq : Real.exp (-(y ^ 2)) ≤
        Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : |y| ≤ |y| ^ 2 := by nlinarith
      rw [sq_abs] at hsq
      linarith
    have hcomb_exp : Real.exp (σ * Real.log (t / (2 * Real.pi))) * Real.exp (σ ^ 2) = E_σ := by
      dsimp only [E_σ]
      rw [← Real.exp_add]
    have hB_y := hB_bd |y| (abs_nonneg y)
    have hpos_c : 0 ≤ 2 * E_σ * Cζ * (3 : ℝ) ^ (max Aζ 0) := by
      dsimp only [E_σ]
      positivity
    calc Real.exp (σ * Real.log (t / (2 * Real.pi))) * ‖riemannZeta (1 + 2 * w)‖ *
          (Real.exp (σ ^ 2) * Real.exp (-(y ^ 2)) / ‖w‖)
        = Real.exp (σ * Real.log (t / (2 * Real.pi))) * Real.exp (σ ^ 2) *
            ‖riemannZeta (1 + 2 * w)‖ * ‖w‖⁻¹ * Real.exp (-(y ^ 2)) := by
              rw [div_eq_mul_inv]
              ring
      _ ≤ E_σ * (Cζ * ((3 : ℝ) ^ (max Aζ 0) * (1 + |y|) ^ Aζ)) * 2 *
            (Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|)) := by
              rw [hcomb_exp]
              exact mul_le_mul
                (mul_le_mul
                  (mul_le_mul_of_nonneg_left
                    (hζ.trans (mul_le_mul_of_nonneg_left hrpow_2y hCζ.le)) (Real.exp_pos _).le)
                  hw_inv (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
                hy_sq (Real.exp_pos _).le (by positivity)
      _ = ((2 * E_σ * Cζ * (3 : ℝ) ^ (max Aζ 0)) *
            ((1 + |y|) ^ Aζ * Real.exp (-(1 / 2) * |y|))) *
            Real.exp (-(1 / 2) * |y|) := by ring
      _ ≤ ((2 * E_σ * Cζ * (3 : ℝ) ^ (max Aζ 0)) * B_g) * Real.exp (-(1 / 2) * |y|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_y hpos_c) (Real.exp_pos _).le
      _ ≤ K_σ * Real.exp (-(1 / 2) * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp hy).1.le, (abs_lt.mp hy).2.le⟩
    have hexp1 : 1 ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2) * |y|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hM_le : ‖sharpDiagIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ max M_c 0 :=
      (hM_c y hy_Icc).trans (le_max_left _ _)
    calc ‖sharpDiagIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ max M_c 0 * 1 := by linarith
      _ ≤ max M_c 0 * (Real.exp (1 / 2) * Real.exp (-(1 / 2) * |y|)) :=
          mul_le_mul_of_nonneg_left hexp1 (le_max_right _ _)
      _ = (max M_c 0 * Real.exp (1 / 2)) * Real.exp (-(1 / 2) * |y|) := by ring
      _ ≤ K_σ * Real.exp (-(1 / 2) * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

private lemma tendsto_sharpDiagIntegrand_horizontal (t : ℝ) {ε : ℝ} (hε : |ε| = 1) :
    Tendsto (fun R : ℝ ↦
      ∫ x : ℝ in (-(3 / 4 : ℝ))..1,
        sharpDiagIntegrand t ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  obtain ⟨Cζ, Aζ, hCζ, _, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (-1) 3
  obtain ⟨B_g, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := Aζ) (η := 1 / 2) (by norm_num)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let E_max : ℝ := Real.exp (|Real.log (t / (2 * Real.pi))| + 1)
  let C_h : ℝ := (7 / 4) * (E_max * Cζ * (3 : ℝ) ^ (max Aζ 0) * B_g)
  have hup : Tendsto (fun R : ℝ ↦ C_h * Real.exp (-(1 / 2) * R)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).const_mul C_h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have habs : |ε * R| = R := by
    rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith)]
  have hbd_x : ∀ x ∈ Set.uIoc (-(3 / 4 : ℝ)) 1,
      ‖sharpDiagIntegrand t ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I)‖ ≤
        (E_max * Cζ * (3 : ℝ) ^ (max Aζ 0) * B_g) * Real.exp (-(1 / 2) * R) := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    set w : ℂ := (x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I
    have hre_lo : (-1 : ℝ) ≤ (1 + 2 * w).re := by
      simp only [w, add_re, one_re, mul_re, re_ofNat, ofReal_re, im_ofNat, mul_zero,
        I_re, ofReal_im, I_im, mul_one, sub_self, add_zero]
      linarith [hx.1]
    have hre_hi : (1 + 2 * w).re ≤ 3 := by
      simp only [w, add_re, one_re, mul_re, re_ofNat, ofReal_re, im_ofNat, mul_zero,
        I_re, ofReal_im, I_im, mul_one, sub_self, add_zero]
      linarith [hx.2]
    have him_ge : 1 ≤ |(1 + 2 * w).im| := by
      simp only [w, add_im, one_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, ofReal_re,
        I_im, mul_one, ofReal_im, I_re, zero_add, abs_mul, Nat.abs_ofNat, habs]
      linarith
    have hζ := hζ_strip (1 + 2 * w) hre_lo hre_hi him_ge
    have him_2w : |(1 + 2 * w).im| = 2 * R := by simp [w, abs_mul, habs]
    rw [him_2w] at hζ
    have hrpow_2R : (1 + 2 * R) ^ Aζ ≤ (3 : ℝ) ^ (max Aζ 0) * (1 + R) ^ Aζ := by
      rcases le_or_gt 0 Aζ with hA | hA
      · rw [max_eq_left hA, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hA
      · have h1 : (1 + 2 * R) ^ Aζ ≤ (1 + R) ^ Aζ :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hA.le
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (max Aζ 0) :=
          Real.one_le_rpow (by norm_num) (le_max_right _ _)
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + R) Aζ]
    have hw_inv : ‖w‖⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by
        calc (1 : ℝ) ≤ R := hR
          _ = |w.im| := by simp [w, habs]
          _ ≤ ‖w‖ := Complex.abs_im_le_norm w)
    dsimp only [sharpDiagIntegrand]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (w * (Real.log (t / (2 * Real.pi)) : ℂ)).re =
        x * Real.log (t / (2 * Real.pi)) := by simp [w, Complex.mul_re]
    have hre2 : (w ^ 2).re = x ^ 2 - R ^ 2 := by
      rw [sq]
      simp [w, Complex.mul_re]
      have hε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
      nlinarith
    rw [hre1, hre2, sub_eq_add_neg, Real.exp_add]
    have hexp_x : Real.exp (x * Real.log (t / (2 * Real.pi))) * Real.exp (x ^ 2) ≤ E_max := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have h1 : x * Real.log (t / (2 * Real.pi)) ≤ |Real.log (t / (2 * Real.pi))| := by
        calc x * Real.log (t / (2 * Real.pi))
            ≤ |x * Real.log (t / (2 * Real.pi))| := le_abs_self _
          _ = |x| * |Real.log (t / (2 * Real.pi))| := abs_mul _ _
          _ ≤ 1 * |Real.log (t / (2 * Real.pi))| :=
              mul_le_mul_of_nonneg_right hx_abs (abs_nonneg _)
          _ = _ := one_mul _
      have hx2 : x ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      linarith
    have hR_sq : Real.exp (-(R ^ 2)) ≤ Real.exp (-(1 / 2) * R) * Real.exp (-(1 / 2) * R) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hB_R := hB_bd R (by linarith)
    have hpos_c : 0 ≤ E_max * Cζ * (3 : ℝ) ^ (max Aζ 0) := by
      dsimp only [E_max]
      positivity
    have hE_pos : 0 ≤ E_max := by
      dsimp only [E_max]
      positivity
    calc Real.exp (x * Real.log (t / (2 * Real.pi))) * ‖riemannZeta (1 + 2 * w)‖ *
          (Real.exp (x ^ 2) * Real.exp (-(R ^ 2)) / ‖w‖)
        = (Real.exp (x * Real.log (t / (2 * Real.pi))) * Real.exp (x ^ 2)) *
            ‖riemannZeta (1 + 2 * w)‖ * ‖w‖⁻¹ * Real.exp (-(R ^ 2)) := by
              rw [div_eq_mul_inv]
              ring
      _ ≤ E_max * (Cζ * ((3 : ℝ) ^ (max Aζ 0) * (1 + R) ^ Aζ)) * 1 *
            (Real.exp (-(1 / 2) * R) * Real.exp (-(1 / 2) * R)) :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul hexp_x
                (hζ.trans (mul_le_mul_of_nonneg_left hrpow_2R hCζ.le))
                (norm_nonneg _) hE_pos)
              hw_inv (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
            hR_sq (Real.exp_pos _).le (by positivity)
      _ = ((E_max * Cζ * (3 : ℝ) ^ (max Aζ 0)) *
            ((1 + R) ^ Aζ * Real.exp (-(1 / 2) * R))) * Real.exp (-(1 / 2) * R) := by ring
      _ ≤ ((E_max * Cζ * (3 : ℝ) ^ (max Aζ 0)) * B_g) * Real.exp (-(1 / 2) * R) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_R hpos_c) (Real.exp_pos _).le
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbd_x
  rw [show |(1 : ℝ) - -(3 / 4 : ℝ)| = 7 / 4 by norm_num] at hnorm_int
  have hCh_eq : E_max * Cζ * (3 : ℝ) ^ max Aζ 0 * B_g * Real.exp (-(1 / 2) * R) * (7 / 4) =
      C_h * Real.exp (-(1 / 2) * R) := by
    dsimp only [C_h]
    ring
  exact hnorm_int.trans_eq hCh_eq

private lemma integral_sharpDiagIntegrand_one_eq (t : ℝ) :
    (∫ y : ℝ, sharpDiagIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) *
        (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
          Real.eulerMascheroniConstant : ℝ) : ℂ) +
      ∫ y : ℝ, sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I) := by
  let L_t : ℂ := (Real.log (t / (2 * Real.pi)) : ℂ)
  let F : ℂ → ℂ := fun w ↦
    (1 / 2 : ℂ) * Complex.exp (w * L_t) * zetaMulSubOne (1 + 2 * w) * Complex.exp (w ^ 2)
  have hF_diff : Differentiable ℂ F :=
    (((differentiable_const _).mul (Complex.differentiable_exp.comp
      (differentiable_id.mul_const L_t))).mul
      (differentiable_zetaMulSubOne.comp ((differentiable_const 1).add
        (differentiable_id.const_mul 2)))).mul
      (Complex.differentiable_exp.comp (differentiable_id.pow 2))
  have hderiv_F0 : deriv F 0 =
      (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
        Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    have hd_e1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * L_t)) L_t 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ w * L_t) L_t 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).mul_const L_t
      simpa using h1.cexp
    have hd_z : HasDerivAt (fun w : ℂ ↦ zetaMulSubOne (1 + 2 * w))
        (2 * (Real.eulerMascheroniConstant : ℂ)) 0 := by
      have hlin : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + 2 * w) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).const_add (1 : ℂ)
      have hc := HasDerivAt.comp (0 : ℂ) (by simpa using hasDerivAt_zetaMulSubOne_one) hlin
      exact hc.congr_deriv (by ring)
    have hd_e2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2)) 0 0 := by
      have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℂ)
      simpa using hsq.cexp
    have hd_F : HasDerivAt F
        (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
          Real.eulerMascheroniConstant : ℝ) : ℂ) 0 := by
      refine (((hd_e1.const_mul (1 / 2 : ℂ)).mul hd_z).mul hd_e2).congr_deriv ?_
      simp only [L_t, zero_mul, Complex.exp_zero, mul_zero, add_zero, zetaMulSubOne_one,
        zero_pow two_ne_zero, Pi.mul_apply]
      push_cast
      ring
    exact hd_F.deriv
  have hcast_1 : ∀ y : ℝ,
      sharpDiagIntegrand t (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        sharpDiagIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) := fun _ ↦ by
    push_cast
    rfl
  have hcast_nq : ∀ y : ℝ,
      sharpDiagIntegrand t (((-(3 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I) := fun _ ↦ by
    push_cast
    rfl
  have hint_1 : Integrable
      (fun y : ℝ ↦ sharpDiagIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) volume :=
    (integrable_sharpDiagIntegrand_vertical t (σ := 1) (Or.inr rfl)).congr
      (Eventually.of_forall hcast_1)
  have hint_nq : Integrable
      (fun y : ℝ ↦ sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I)) volume :=
    (integrable_sharpDiagIntegrand_vertical t (σ := -(3 / 4)) (Or.inl rfl)).congr
      (Eventually.of_forall hcast_nq)
  have htend_1 : Tendsto (fun R : ℝ ↦
      ∫ y in (-R)..R, sharpDiagIntegrand t (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, sharpDiagIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_1 tendsto_neg_atTop_atBot tendsto_id).congr
      fun _ ↦ intervalIntegral.integral_congr fun y _ ↦ (hcast_1 y).symm
  have htend_nq : Tendsto (fun R : ℝ ↦
      ∫ y in (-R)..R, sharpDiagIntegrand t (((-(3 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_nq tendsto_neg_atTop_atBot tendsto_id).congr
      fun _ ↦ intervalIntegral.integral_congr fun y _ ↦ (hcast_nq y).symm
  have htend_bot : Tendsto (fun R : ℝ ↦
      ∫ x in (-(3 / 4 : ℝ))..1, sharpDiagIntegrand t ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) :=
    (tendsto_sharpDiagIntegrand_horizontal t (ε := -1) (by norm_num)).congr fun _ ↦ by simp
  have htend_top : Tendsto (fun R : ℝ ↦
      ∫ x in (-(3 / 4 : ℝ))..1, sharpDiagIntegrand t ((x : ℂ) + (R : ℂ) * Complex.I))
      atTop (𝓝 0) :=
    (tendsto_sharpDiagIntegrand_horizontal t (ε := 1) (by norm_num)).congr fun _ ↦ by simp
  have hrect_ev : ∀ᶠ R : ℝ in atTop,
      rectInt (sharpDiagIntegrand t) (-(3 / 4)) 1 (-R) R =
        2 * (Real.pi : ℂ) * Complex.I * deriv F 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h0_im_lo : -R < (0 : ℂ).im := by
      simp only [zero_im]
      linarith
    have h0_im_hi : (0 : ℂ).im < R := by
      simp only [zero_im]
      linarith
    have hcongr : rectInt (sharpDiagIntegrand t) (-(3 / 4)) 1 (-R) R =
        rectInt (fun w : ℂ ↦ F w / (w - 0) ^ 2) (-(3 / 4)) 1 (-R) R := by
      refine rectInt_congr_on_Icc_of_ne (by norm_num) (by linarith)
        (p := 0) (by simp) (by simp) h0_im_lo.ne' h0_im_hi.ne fun w _ hw ↦ ?_
      have h12w : 1 + 2 * w ≠ 1 := fun h ↦ hw (by linear_combination (1 / 2 : ℂ) * h)
      dsimp only [sharpDiagIntegrand, F]
      rw [riemannZeta_eq_zetaMulSubOne_div h12w, sub_zero, show 1 + 2 * w - 1 = 2 * w by ring]
      field_simp [hw]
      ring
    rw [hcongr, rectInt_div_sub_sq_eq isOpen_univ (Set.subset_univ _)
      (by simp) (by simp) h0_im_lo h0_im_hi hF_diff.differentiableOn]
  have htend_rect : Tendsto
      (fun R : ℝ ↦ rectInt (sharpDiagIntegrand t) (-(3 / 4)) 1 (-R) R) atTop
      (𝓝 (Complex.I * ((∫ y : ℝ, sharpDiagIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ, sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I))))) := by
    simpa [rectInt_def, mul_sub] using
      (((htend_bot.sub htend_top).add (htend_1.const_mul Complex.I)).sub
        (htend_nq.const_mul Complex.I))
  have heq_I := tendsto_nhds_unique htend_rect
    (tendsto_const_nhds.congr' (hrect_ev.mono fun _ h ↦ h.symm))
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have h := congrArg (Complex.I⁻¹ * ·) heq_I
  rw [inv_mul_cancel_left₀ hI_ne,
    show Complex.I⁻¹ * (2 * (Real.pi : ℂ) * Complex.I * deriv F 0) =
      2 * (Real.pi : ℂ) * deriv F 0 by field_simp [hI_ne], hderiv_F0] at h
  linear_combination h

/-- Sharp diagonal contour-shift asymptotic:
`diagonalCutoffSum t = log t + 2 * γ - log (2 * π) + O(t ^ (-3/4))` for all `t ≥ 10`. -/
public theorem exists_diagonalCutoffSum_sub_main_three_quarters_le :
    ∃ C_diag : ℝ, 0 < C_diag ∧ ∀ t : ℝ, 10 ≤ t →
      |diagonalCutoffSum t -
        (Real.log t + 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi))| ≤
      C_diag * t ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨Cζ, Aζ, hCζ, _, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (-1) 3
  obtain ⟨B_g, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := Aζ) (η := 1 / 2) (by norm_num)
  have hcont_line : Continuous
      (fun y : ℝ ↦ riemannZeta (-(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    have hne1 : -(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp at hre
      norm_num at hre
    exact (differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun v : ℝ ↦ -(1 / 2 : ℂ) + ((2 * v : ℝ) : ℂ) * Complex.I) (by fun_prop)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont_line.continuousOn
  let K_left : ℝ := 2 * Real.exp (9 / 16) *
    max (max M₀ 0 * Real.exp (1 / 2)) (Cζ * (3 : ℝ) ^ (max Aζ 0) * B_g)
  have hdom_left : Integrable (fun y : ℝ ↦ K_left * Real.exp (-(1 / 2) * |y|)) volume :=
    (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K_left
  let I_left : ℝ := ∫ y : ℝ, K_left * Real.exp (-(1 / 2) * |y|)
  have hI_nn : 0 ≤ I_left := integral_nonneg fun _ ↦ by
    dsimp only [K_left]
    positivity
  let C_diag : ℝ := Real.pi⁻¹ * (2 * Real.pi) ^ (3 / 4 : ℝ) * I_left + 1
  refine ⟨C_diag, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  rw [diagonalCutoffSum_eq_re_sharpDiagIntegrand ht_pos, integral_sharpDiagIntegrand_one_eq t]
  have hint_nq : Integrable
      (fun y : ℝ ↦ sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I)) volume :=
    (integrable_sharpDiagIntegrand_vertical t (σ := -(3 / 4)) (Or.inl rfl)).congr
      (Eventually.of_forall fun _ ↦ by
        push_cast
        rfl)
  have hmain_re : ((((Real.pi⁻¹ : ℝ) : ℂ) *
      (2 * (Real.pi : ℂ) *
        (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
          Real.eulerMascheroniConstant : ℝ) : ℂ)))).re =
      Real.log t + 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi) := by
    have hlog_div : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log (2 * Real.pi) :=
      Real.log_div ht_pos.ne' (by positivity)
    have hpi_c : (((Real.pi⁻¹ : ℝ) : ℂ) *
        (2 * (Real.pi : ℂ) *
          (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
            Real.eulerMascheroniConstant : ℝ) : ℂ))) =
        (((Real.log t + 2 * Real.eulerMascheroniConstant -
          Real.log (2 * Real.pi) : ℝ)) : ℂ) := by
      rw [hlog_div]
      push_cast
      field_simp [Real.pi_ne_zero]
      ring
    rw [hpi_c, Complex.ofReal_re]
  have hre_split : ((((Real.pi⁻¹ : ℝ) : ℂ) *
      (2 * (Real.pi : ℂ) *
          (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
            Real.eulerMascheroniConstant : ℝ) : ℂ) +
        ∫ y : ℝ, sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I))).re) -
      (Real.log t + 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) =
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I)).re := by
    rw [mul_add, Complex.add_re, hmain_re]
    ring
  change |((((Real.pi⁻¹ : ℝ) : ℂ) * _).re) - _| ≤ _
  rw [hre_split]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpt_nq : ∀ y : ℝ,
      ‖sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I)‖ ≤
        (t / (2 * Real.pi)) ^ (-(3 / 4 : ℝ)) * (K_left * Real.exp (-(1 / 2) * |y|)) := by
    intro y
    set w : ℂ := (-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I
    have h12w : 1 + 2 * w = -(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I := by
      dsimp only [w]
      push_cast
      ring
    dsimp only [sharpDiagIntegrand]
    rw [h12w, norm_mul, norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (w * (Real.log (t / (2 * Real.pi)) : ℂ)).re =
        -(3 / 4 : ℝ) * Real.log (t / (2 * Real.pi)) := by simp [w, Complex.mul_re]
    have hre2 : (w ^ 2).re = 9 / 16 - y ^ 2 := by
      rw [sq]
      simp [w, Complex.mul_re]
      ring
    rw [hre1, show Real.exp (-(3 / 4 : ℝ) * Real.log (t / (2 * Real.pi))) =
        (t / (2 * Real.pi)) ^ (-(3 / 4 : ℝ)) by
      rw [Real.rpow_def_of_pos (by positivity), mul_comm],
      hre2, sub_eq_add_neg, Real.exp_add]
    have hw_inv : ‖w‖⁻¹ ≤ 2 := by
      have hw_re_eq : |w.re| = 3 / 4 := by
        simp only [w, add_re, neg_re, div_ofNat_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_self, add_zero]
        norm_num
      have hw_ge : (1 / 2 : ℝ) ≤ ‖w‖ := by
        calc (1 / 2 : ℝ) ≤ 3 / 4 := by norm_num
          _ = |w.re| := hw_re_eq.symm
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      rw [inv_le_comm₀ (by linarith) two_pos]
      norm_num
      exact hw_ge
    have hfactor : ‖riemannZeta (-(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I)‖ *
        (Real.exp (9 / 16) * Real.exp (-(y ^ 2)) / ‖w‖) ≤
        K_left * Real.exp (-(1 / 2) * |y|) := by
      rw [div_eq_mul_inv]
      rcases le_or_gt (1 : ℝ) |y| with hy | hy
      · have hs_lo : (-1 : ℝ) ≤ (-(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I).re := by
          simp only [add_re, neg_re, one_div, inv_re, re_ofNat, normSq_ofNat, mul_re, ofReal_re,
            I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
          norm_num
        have hs_hi : (-(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I).re ≤ 3 := by
          simp only [add_re, neg_re, one_div, inv_re, re_ofNat, normSq_ofNat, mul_re, ofReal_re,
            I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
          norm_num
        have hs_im : 1 ≤ |(-(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I).im| := by
          simp only [add_im, neg_im, one_div, inv_im, im_ofNat, neg_zero, zero_div, mul_im,
            ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, zero_add, abs_mul,
            Nat.abs_ofNat]
          linarith
        have hζ := hζ_strip (-(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I) hs_lo hs_hi hs_im
        have him : |(-(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I).im| = 2 * |y| := by
          simp [abs_mul]
        rw [him] at hζ
        have hrpow_2y : (1 + 2 * |y|) ^ Aζ ≤ (3 : ℝ) ^ (max Aζ 0) * (1 + |y|) ^ Aζ := by
          rcases le_or_gt 0 Aζ with hA | hA
          · rw [max_eq_left hA, ← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg y]) hA
          · have h1 : (1 + 2 * |y|) ^ Aζ ≤ (1 + |y|) ^ Aζ :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [abs_nonneg y]) hA.le
            have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (max Aζ 0) :=
              Real.one_le_rpow (by norm_num) (le_max_right _ _)
            nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |y|) Aζ]
        have hy_sq : Real.exp (-(y ^ 2)) ≤
            Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsq : |y| ≤ |y| ^ 2 := by nlinarith
          rw [sq_abs] at hsq
          linarith
        have hB_y := hB_bd |y| (abs_nonneg y)
        calc ‖riemannZeta (-(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I)‖ *
              (Real.exp (9 / 16) * Real.exp (-(y ^ 2)) * ‖w‖⁻¹)
            ≤ (Cζ * ((3 : ℝ) ^ (max Aζ 0) * (1 + |y|) ^ Aζ)) *
                (Real.exp (9 / 16) *
                  (Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|)) * 2) :=
              mul_le_mul (hζ.trans (mul_le_mul_of_nonneg_left hrpow_2y hCζ.le))
                (mul_le_mul (mul_le_mul_of_nonneg_left hy_sq (Real.exp_pos _).le) hw_inv
                  (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
                (by positivity) (by positivity)
          _ = ((2 * Real.exp (9 / 16) * (Cζ * (3 : ℝ) ^ (max Aζ 0))) *
                ((1 + |y|) ^ Aζ * Real.exp (-(1 / 2) * |y|))) *
                Real.exp (-(1 / 2) * |y|) := by ring
          _ ≤ ((2 * Real.exp (9 / 16) * (Cζ * (3 : ℝ) ^ (max Aζ 0))) * B_g) *
                Real.exp (-(1 / 2) * |y|) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hB_y (by positivity)) (Real.exp_pos _).le
          _ = (2 * Real.exp (9 / 16) * (Cζ * (3 : ℝ) ^ (max Aζ 0) * B_g)) *
                Real.exp (-(1 / 2) * |y|) := by ring
          _ ≤ K_left * Real.exp (-(1 / 2) * |y|) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (Real.exp_pos _).le
      · have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp hy).1.le, (abs_lt.mp hy).2.le⟩
        have hexp1 : Real.exp (-(y ^ 2)) ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2) * |y|) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y, abs_nonneg y])
        calc ‖riemannZeta (-(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I)‖ *
              (Real.exp (9 / 16) * Real.exp (-(y ^ 2)) * ‖w‖⁻¹)
            ≤ max M₀ 0 * (Real.exp (9 / 16) *
                (Real.exp (1 / 2) * Real.exp (-(1 / 2) * |y|)) * 2) :=
              mul_le_mul ((hM₀ y hy_Icc).trans (le_max_left _ _))
                (mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le) hw_inv
                  (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
                (by positivity) (by positivity)
          _ = (2 * Real.exp (9 / 16) * (max M₀ 0 * Real.exp (1 / 2))) *
                Real.exp (-(1 / 2) * |y|) := by ring
          _ ≤ K_left * Real.exp (-(1 / 2) * |y|) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (Real.exp_pos _).le
    calc (t / (2 * Real.pi)) ^ (-(3 / 4 : ℝ)) *
          ‖riemannZeta (-(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I)‖ *
          (Real.exp (9 / 16) * Real.exp (-(y ^ 2)) / ‖w‖)
        = (t / (2 * Real.pi)) ^ (-(3 / 4 : ℝ)) *
            (‖riemannZeta (-(1 / 2 : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I)‖ *
              (Real.exp (9 / 16) * Real.exp (-(y ^ 2)) / ‖w‖)) := by ring
      _ ≤ (t / (2 * Real.pi)) ^ (-(3 / 4 : ℝ)) *
            (K_left * Real.exp (-(1 / 2) * |y|)) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
  have hint_le : (∫ y : ℝ,
      ‖sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I)‖) ≤
      (t / (2 * Real.pi)) ^ (-(3 / 4 : ℝ)) * I_left := by
    have h := integral_mono hint_nq.norm
      (hdom_left.const_mul ((t / (2 * Real.pi)) ^ (-(3 / 4 : ℝ)))) hpt_nq
    rwa [integral_const_mul] at h
  have hrpow_t : (t / (2 * Real.pi)) ^ (-(3 / 4 : ℝ)) =
      (2 * Real.pi) ^ (3 / 4 : ℝ) * t ^ (-(3 / 4 : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
  have hC_le : Real.pi⁻¹ * (2 * Real.pi) ^ (3 / 4 : ℝ) * I_left ≤ C_diag := by
    dsimp only [C_diag]
    linarith
  calc Real.pi⁻¹ * ‖∫ y : ℝ, sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I)‖
      ≤ Real.pi⁻¹ * ∫ y : ℝ,
          ‖sharpDiagIntegrand t ((-(3 / 4 : ℂ)) + (y : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ Real.pi⁻¹ * ((t / (2 * Real.pi)) ^ (-(3 / 4 : ℝ)) * I_left) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (Real.pi⁻¹ * (2 * Real.pi) ^ (3 / 4 : ℝ) * I_left) * t ^ (-(3 / 4 : ℝ)) := by
        rw [hrpow_t]
        ring
    _ ≤ C_diag * t ^ (-(3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)

end PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta
