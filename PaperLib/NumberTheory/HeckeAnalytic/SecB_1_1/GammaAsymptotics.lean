/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterGamma
public import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Reciprocal growth, Stirling vertical-line ratios, and strip convexity for Hecke Gamma factors

This module provides the analytic inputs on completed archimedean Hecke Gamma factors and
Phragmén–Lindelöf strip convexity needed for convexity bounds on Hecke L-functions:

1. **Reciprocal entireness and finite-order growth**: `(heckeGammaFactor p m v ·)⁻¹` is entire,
   vanishes at `s = 0` when `harmonicDeg p m = 0` and `v = 0`, satisfies an explicit
   `exp (C (1 + ‖s‖) log (2 + ‖s‖))` global bound, and is `O(exp (‖s‖ ^ 2))` as `s → ∞`.
2. **Stirling vertical-line ratios**: for a single `Gammaℝ` factor and for `heckeGammaFactor`,
   vertical-line ratios of the form `Γ_K(1 + δ - i t) / Γ_K(-δ + i t)` grow at most like
   `C * (1 + |t|) ^ ([K : ℚ] * (1 / 2 + δ))`.
3. **Phragmén–Lindelöf polynomial-edge convexity**: a holomorphic function of finite order on a
   vertical strip bounded by `M₁ (1 + |t|) ^ α` and `M₂ (1 + |t|) ^ β` on the two edges satisfies
   the linearly interpolated polynomial bound throughout the closed strip.

## Main declarations

* `TauCeti.LFunctions.differentiable_inv_heckeGammaFactor`: entireness of the reciprocal Hecke
  Gamma factor.
* `TauCeti.LFunctions.inv_heckeGammaFactor_zero_eq_zero`: vanishing at `0` for trivial archimedean
  parameters.
* `TauCeti.LFunctions.exists_norm_inv_heckeGammaFactor_le_exp_mul_log`: explicit global order-one
  growth bound for the reciprocal Hecke Gamma factor.
* `TauCeti.LFunctions.isBigO_inv_heckeGammaFactor_exp_sq`: `O(exp (‖s‖ ^ 2))` growth of the
  reciprocal Hecke Gamma factor.
* `TauCeti.LFunctions.exists_norm_Gammaℝ_ratio_le`: sharp Stirling vertical-line ratio bound for a
  single real archimedean Gamma factor.
* `TauCeti.LFunctions.exists_norm_heckeGammaFactor_ratio_le`: sharp Stirling vertical-line ratio
  bound for `heckeGammaFactor`.
* `TauCeti.LFunctions.norm_le_convexity_of_isBigO_exp_rpow`: Phragmén–Lindelöf polynomial-edge
  convexity interpolation on a vertical strip.
-/

public noncomputable section

open Complex Filter Set NumberField NumberField.InfinitePlace Asymptotics Bornology
open scoped BigOperators ComplexConjugate Real Topology

namespace TauCeti.LFunctions

/-! ### 1. Reciprocal entireness, vanishing at zero, and finite-order growth -/

section HeckeGammaGrowth

variable {K : Type*} [Field K] [NumberField K]

/-- The reciprocal of `heckeGammaFactor p m v` is an entire function of `s`. -/
theorem differentiable_inv_heckeGammaFactor
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) :
    Differentiable ℂ (fun s ↦ (heckeGammaFactor p m v s)⁻¹) := by
  have hfun : (fun s : ℂ ↦ (heckeGammaFactor p m v s)⁻¹) =
      fun s ↦ ∏ w : InfinitePlace K,
        (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
          (harmonicPlaceDeg p m w : ℂ)))⁻¹ := by
    funext s
    rw [heckeGammaFactor_def, ← Finset.prod_inv_distrib]
  rw [hfun]
  have hprod : ∀ S : Finset (InfinitePlace K),
      Differentiable ℂ (fun s : ℂ ↦ ∏ w ∈ S,
        (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
          (harmonicPlaceDeg p m w : ℂ)))⁻¹) := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      simp
    | @insert w T hw ih =>
      have hstep : (fun s : ℂ ↦ ∏ u ∈ insert w T,
            (Gammaℝ ((mult u : ℂ) * (s - Complex.I * (v u : ℂ)) +
              (harmonicPlaceDeg p m u : ℂ)))⁻¹) =
          fun s ↦ (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
              (harmonicPlaceDeg p m w : ℂ)))⁻¹ *
            ∏ u ∈ T, (Gammaℝ ((mult u : ℂ) * (s - Complex.I * (v u : ℂ)) +
              (harmonicPlaceDeg p m u : ℂ)))⁻¹ :=
        funext fun s ↦ Finset.prod_insert hw
      rw [hstep]
      have hlin : Differentiable ℂ (fun s : ℂ ↦
          (mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)) :=
        ((differentiable_id.sub (differentiable_const _)).const_mul _).add (differentiable_const _)
      exact (Complex.differentiable_Gammaℝ_inv.comp hlin).mul ih
  exact hprod Finset.univ

/-- When `harmonicDeg p m = 0` and `v = 0`, the reciprocal Hecke Gamma factor vanishes at `0`. -/
theorem inv_heckeGammaFactor_zero_eq_zero
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ)
    (hdeg : harmonicDeg p m = 0) (hv : v = 0) :
    (heckeGammaFactor p m v 0)⁻¹ = 0 := by
  obtain ⟨w, hw⟩ := Finset.univ_nonempty (α := InfinitePlace K)
  have hzero : heckeGammaFactor p m v 0 = 0 := by
    rw [heckeGammaFactor_def]
    refine Finset.prod_eq_zero hw ?_
    have hd : harmonicPlaceDeg p m w = 0 :=
      harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w
    have hvw : v w = 0 := by rw [hv]; rfl
    simp [hd, hvw, Gammaℝ_def, Complex.Gamma_zero]
  rw [hzero, inv_zero]

/-- Explicit global order-one growth bound for `(heckeGammaFactor p m v s)⁻¹`. -/
theorem exists_norm_inv_heckeGammaFactor_le_exp_mul_log
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) :
    ∃ C > 0, ∀ s : ℂ,
      ‖(heckeGammaFactor p m v s)⁻¹‖ ≤ Real.exp (C * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  set A : ℝ := 1 + ∑ w : InfinitePlace K,
    ((mult w : ℝ) * (1 + |v w|) + (harmonicPlaceDeg p m w : ℝ)) with hA_def
  have hA_ge_one : 1 ≤ A := by
    have hsum : 0 ≤ ∑ w : InfinitePlace K,
        ((mult w : ℝ) * (1 + |v w|) + (harmonicPlaceDeg p m w : ℝ)) :=
      Finset.sum_nonneg fun w _ ↦ by positivity
    linarith
  have hA_pos : 0 < A := by linarith
  have hlogA_nonneg : 0 ≤ Real.log A := Real.log_nonneg hA_ge_one
  set B : ℝ := 15 * A * (2 * Real.log A + 1) with hB_def
  have hB_pos : 0 < B := by positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card (InfinitePlace K) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(Fintype.card (InfinitePlace K) : ℝ) * B, mul_pos hcard_pos hB_pos, fun s ↦ ?_⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + ‖s‖) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith [norm_nonneg s] : (2 : ℝ) ≤ 2 + ‖s‖)
    norm_num at h1
    linarith
  have hfac (w : InfinitePlace K) :
      ‖(Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
          (harmonicPlaceDeg p m w : ℂ)))⁻¹‖ ≤
        Real.exp (B * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
    set z : ℂ := (mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)
    have hw_term : (mult w : ℝ) * (1 + |v w|) + (harmonicPlaceDeg p m w : ℝ) ≤ A - 1 := by
      rw [hA_def]
      have hle := Finset.single_le_sum
        (f := fun u : InfinitePlace K ↦
          (mult u : ℝ) * (1 + |v u|) + (harmonicPlaceDeg p m u : ℝ))
        (fun u _ ↦ by positivity) (Finset.mem_univ w)
      linarith
    have hmult_le : (mult w : ℝ) ≤ A := by
      have : 0 ≤ (mult w : ℝ) * |v w| + (harmonicPlaceDeg p m w : ℝ) := by positivity
      nlinarith
    have hz_norm : ‖z‖ ≤ (mult w : ℝ) * (‖s‖ + |v w|) + (harmonicPlaceDeg p m w : ℝ) := by
      calc
        ‖z‖ ≤ ‖(mult w : ℂ) * (s - Complex.I * (v w : ℂ))‖ + ‖(harmonicPlaceDeg p m w : ℂ)‖ :=
          norm_add_le _ _
        _ = (mult w : ℝ) * ‖s - Complex.I * (v w : ℂ)‖ + (harmonicPlaceDeg p m w : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        _ ≤ (mult w : ℝ) * (‖s‖ + ‖Complex.I * (v w : ℂ)‖) + (harmonicPlaceDeg p m w : ℝ) := by
          gcongr
          exact norm_sub_le _ _
        _ = (mult w : ℝ) * (‖s‖ + |v w|) + (harmonicPlaceDeg p m w : ℝ) := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1z : 1 + ‖z‖ ≤ A * (1 + ‖s‖) := by
      have hm_nonneg : 0 ≤ (mult w : ℝ) := Nat.cast_nonneg _
      have hs_nonneg : 0 ≤ ‖s‖ := norm_nonneg s
      nlinarith
    have h2z : 2 + ‖z‖ ≤ A * (2 + ‖s‖) := by nlinarith
    have hlogz : Real.log (2 + ‖z‖) ≤ (2 * Real.log A + 1) * Real.log (2 + ‖s‖) := by
      have hle : Real.log (2 + ‖z‖) ≤ Real.log (A * (2 + ‖s‖)) :=
        Real.log_le_log (by positivity) h2z
      rw [Real.log_mul hA_pos.ne' (by positivity)] at hle
      nlinarith
    refine (Complex.norm_inv_Gammaℝ_le_exp_mul_log z).trans (Real.exp_le_exp.mpr ?_)
    have hlog_nonneg : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    calc
      15 * (1 + ‖z‖) * Real.log (2 + ‖z‖)
          ≤ 15 * (A * (1 + ‖s‖)) * ((2 * Real.log A + 1) * Real.log (2 + ‖s‖)) := by
        gcongr
      _ = B * (1 + ‖s‖) * Real.log (2 + ‖s‖) := by rw [hB_def]; ring
  rw [heckeGammaFactor_def, ← Finset.prod_inv_distrib, norm_prod]
  calc
    ∏ w : InfinitePlace K,
        ‖(Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
          (harmonicPlaceDeg p m w : ℂ)))⁻¹‖
      ≤ ∏ _w : InfinitePlace K, Real.exp (B * (1 + ‖s‖) * Real.log (2 + ‖s‖)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ hfac w
    _ = Real.exp (∑ _w : InfinitePlace K, B * (1 + ‖s‖) * Real.log (2 + ‖s‖)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp ((Fintype.card (InfinitePlace K) : ℝ) * B * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring_nf

/-- The reciprocal Hecke Gamma factor is `O(exp (‖s‖ ^ 2))` as `s → ∞`. -/
theorem isBigO_inv_heckeGammaFactor_exp_sq
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) :
    (fun s : ℂ ↦ (heckeGammaFactor p m v s)⁻¹)
      =O[Bornology.cobounded ℂ] (fun s : ℂ ↦ Real.exp (‖s‖ ^ (2 : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_inv_heckeGammaFactor_le_exp_mul_log p m v
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (max 2 (32 * C ^ 2 + 2))]
    with s hs
  set r : ℝ := ‖s‖
  have hr2 : 2 ≤ r := (le_max_left _ _).trans hs
  have hrC : 32 * C ^ 2 + 2 ≤ r := (le_max_right _ _).trans hs
  have hr_pos : 0 < r := by linarith
  have h2r_pos : 0 < 2 + r := by linarith
  have hsqrt_pos : 0 < √(2 + r) := Real.sqrt_pos.mpr h2r_pos
  have hlog_nonneg : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (2 + r) ≤ 2 * √(2 + r) := by
    have hsq : Real.log (√(2 + r)) = Real.log (2 + r) / 2 := Real.log_sqrt h2r_pos.le
    have hlin : Real.log (√(2 + r)) ≤ √(2 + r) - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hquad : (4 * C * √(2 + r)) ^ 2 ≤ r ^ 2 := by
    have hsq : √(2 + r) ^ 2 = 2 + r := Real.sq_sqrt h2r_pos.le
    have h2r_le : 2 + r ≤ 2 * r := by linarith
    calc
      (4 * C * √(2 + r)) ^ 2 = 16 * C ^ 2 * (2 + r) := by
        rw [mul_pow, mul_pow, hsq]; ring
      _ ≤ 16 * C ^ 2 * (2 * r) := by gcongr
      _ = 32 * C ^ 2 * r := by ring
      _ ≤ r * r := by nlinarith
      _ = r ^ 2 := by ring
  have h4C : 4 * C * √(2 + r) ≤ r := by
    by_contra h
    push Not at h
    nlinarith
  have h1r : 1 + r ≤ 2 * r := by linarith
  have hexp_le : C * (1 + r) * Real.log (2 + r) ≤ r ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc
      C * (1 + r) * Real.log (2 + r)
          ≤ C * (2 * r) * (2 * √(2 + r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1r hC.le) hlog_le hlog_nonneg (by positivity)
      _ = (4 * C * √(2 + r)) * r := by ring
      _ ≤ r * r := mul_le_mul_of_nonneg_right h4C hr_pos.le
      _ = r ^ 2 := by ring
  exact (hbound s).trans (Real.exp_le_exp.mpr hexp_le)

end HeckeGammaGrowth

/-! ### 2. Sharp Stirling vertical-line ratio bounds -/

section GammaRatio

/-- For `u > 0`, the argument of `a + u * I` equals `π / 2 - arctan (a / u)`. -/
private lemma arg_ofReal_add_ofReal_mul_I_of_pos (a : ℝ) {u : ℝ} (hu : 0 < u) :
    ((a : ℂ) + (u : ℂ) * Complex.I).arg = Real.pi / 2 - Real.arctan (a / u) := by
  set z : ℂ := (a : ℂ) + (u : ℂ) * Complex.I
  set θ : ℝ := Real.pi / 2 - Real.arctan (a / u)
  have hz_re : z.re = a := by simp [z]
  have hz_im : z.im = u := by simp [z]
  have hz0 : z ≠ 0 := fun h ↦ hu.ne' (by simpa [hz_im] using congrArg Complex.im h)
  have hz_mem : z.arg ∈ Set.Icc 0 Real.pi :=
    ⟨Complex.arg_nonneg_iff.mpr (by rw [hz_im]; exact hu.le), Complex.arg_le_pi z⟩
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := by
    have hlt := Real.arctan_lt_pi_div_two (a / u)
    have hgt := Real.neg_pi_div_two_lt_arctan (a / u)
    dsimp [θ]
    exact ⟨by linarith, by linarith⟩
  have hnorm_sq : ‖z‖ ^ 2 = (u * √(1 + (a / u) ^ 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im, mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hnorm_eq : ‖z‖ = u * √(1 + (a / u) ^ 2) := by
    have h1 : 0 ≤ ‖z‖ := norm_nonneg z
    have h2 : 0 ≤ u * √(1 + (a / u) ^ 2) := by positivity
    nlinarith
  have hcos : Real.cos z.arg = Real.cos θ := by
    rw [Complex.cos_arg hz0, hz_re, hnorm_eq, Real.cos_pi_div_two_sub, Real.sin_arctan]
    field_simp
  exact Real.strictAntiOn_cos.injOn hz_mem hθ_mem hcos

/-- Along any horizontal line `Im z = u ≠ 0`, `|u * (arg (a₁ + i u) - arg (a₂ + i u))| ≤ |a₁ - a₂|`.
-/
private lemma abs_mul_arg_sub_le (a₁ a₂ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    |u * (((a₁ : ℂ) + (u : ℂ) * Complex.I).arg -
      ((a₂ : ℂ) + (u : ℂ) * Complex.I).arg)| ≤ |a₁ - a₂| := by
  have hpos : ∀ {v : ℝ}, 0 < v →
      |v * (((a₁ : ℂ) + (v : ℂ) * Complex.I).arg -
        ((a₂ : ℂ) + (v : ℂ) * Complex.I).arg)| ≤ |a₁ - a₂| := by
    intro v hv
    rw [arg_ofReal_add_ofReal_mul_I_of_pos a₁ hv, arg_ofReal_add_ofReal_mul_I_of_pos a₂ hv]
    have hsub : (Real.pi / 2 - Real.arctan (a₁ / v)) - (Real.pi / 2 - Real.arctan (a₂ / v)) =
        Real.arctan (a₂ / v) - Real.arctan (a₁ / v) := by ring
    rw [hsub, abs_mul, abs_of_pos hv]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.arctan) (C := 1)
      (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt)
      (fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity))
      convex_univ (Set.mem_univ (a₁ / v)) (Set.mem_univ (a₂ / v))
    simp only [Real.norm_eq_abs, one_mul] at hmv
    have hdiv : |a₂ / v - a₁ / v| = |a₁ - a₂| / v := by
      rw [← sub_div, abs_div, abs_of_pos hv, abs_sub_comm]
    rw [hdiv] at hmv
    calc
      v * |Real.arctan (a₂ / v) - Real.arctan (a₁ / v)| ≤ v * (|a₁ - a₂| / v) := by gcongr
      _ = |a₁ - a₂| := mul_div_cancel₀ _ hv.ne'
  rcases lt_or_gt_of_ne hu with hneg | hpos'
  · have hv : 0 < -u := neg_pos.mpr hneg
    have harg (a : ℝ) : ((a : ℂ) + (u : ℂ) * Complex.I).arg =
        -((a : ℂ) + ((-u : ℝ) : ℂ) * Complex.I).arg := by
      set w : ℂ := (a : ℂ) + ((-u : ℝ) : ℂ) * Complex.I
      have hw_conj : conj w = (a : ℂ) + (u : ℂ) * Complex.I := by
        simp [w, Complex.conj_ofReal]
      have hw_ne_pi : w.arg ≠ Real.pi := by
        intro hpi
        have him := Complex.arg_eq_pi_iff.mp hpi
        have : w.im = -u := by simp [w]
        linarith [him.2]
      rw [← hw_conj, Complex.arg_conj]
      exact ite_eq_right_iff.mpr fun h ↦ (hw_ne_pi h).elim
    rw [harg a₁, harg a₂]
    have heq : u * (-((a₁ : ℂ) + ((-u : ℝ) : ℂ) * Complex.I).arg -
        -((a₂ : ℂ) + ((-u : ℝ) : ℂ) * Complex.I).arg) =
        (-u) * (((a₁ : ℂ) + ((-u : ℝ) : ℂ) * Complex.I).arg -
        ((a₂ : ℂ) + ((-u : ℝ) : ℂ) * Complex.I).arg) := by ring
    rw [heq]
    exact hpos hv
  · exact hpos hpos'

/-- If `|z.re| ≤ |z.im|` and `z.im ≠ 0`, then `|z.arg| ≤ π - π / 4`. -/
private lemma abs_arg_le_pi_sub_pi_div_four {z : ℂ} (hre : |z.re| ≤ |z.im|) (him : z.im ≠ 0) :
    |z.arg| ≤ Real.pi - Real.pi / 4 := by
  have hz0 : z ≠ 0 := fun h ↦ him (by simp [h])
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hsq : 2 * z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hre_le : z.re ^ 2 ≤ z.im ^ 2 := by
      rw [← sq_abs z.re, ← sq_abs z.im]
      gcongr
    linarith
  have hsqrt : √2 * |z.re| ≤ ‖z‖ := by
    have h1 : (√2 * |z.re|) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
      exact hsq
    nlinarith [norm_nonneg z, Real.sqrt_nonneg 2, abs_nonneg z.re]
  have hcos_le : Real.cos (Real.pi - Real.pi / 4) ≤ Real.cos |z.arg| := by
    rw [Real.cos_pi_sub, Real.cos_pi_div_four, Real.cos_abs, Complex.cos_arg hz0]
    rw [le_div_iff₀ hnorm_pos]
    have hre_ge : -|z.re| ≤ z.re := neg_abs_le z.re
    have hmul : |z.re| ≤ (√2 / 2) * ‖z‖ := by
      have h2 : (√2 / 2) * √2 = 1 := by
        rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]
        norm_num
      have h3 := mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ √2 / 2 by positivity)
      rw [← mul_assoc, h2, one_mul] at h3
      exact h3
    linarith
  have hmem1 : |z.arg| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩
  have hmem2 : Real.pi - Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact (Real.strictAntiOn_cos.le_iff_ge hmem2 hmem1).mp hcos_le

/-- Continuity of `Gammaℝ` on the open right half-plane `0 < Re z`. -/
private lemma continuousAt_Gammaℝ_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Complex.Gammaℝ z := by
  have hdef : Complex.Gammaℝ = fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
    funext Complex.Gammaℝ_def
  rw [hdef]
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2)) z :=
    (differentiableAt_id.neg.div_const 2).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) z :=
    (Complex.differentiableAt_Gamma _ fun k hk ↦ by
      have hre := congrArg Complex.re hk
      simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]).comp _ (differentiableAt_id.div_const 2)
  exact (h1.mul h2).continuousAt

/-- Stirling tail estimate for `‖Gamma (a₁ + i u)‖ * ‖Gamma (a₂ + i u)‖⁻¹` when
`|u| > |a₁| + |a₂| + 1`. -/
private lemma norm_Gamma_ratio_tail_le (a₁ a₂ u : ℝ) (hu : |a₁| + |a₂| + 1 < |u|) :
    ‖Complex.Gamma ((a₁ : ℂ) + (u : ℂ) * Complex.I)‖ *
        ‖Complex.Gamma ((a₂ : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤
      Real.exp ((|a₁ - 1 / 2| + |a₂ - 1 / 2|) * Real.log 2 + 2 * |a₁ - a₂| +
        4 / (1 - Real.cos (Real.pi / 4)) ^ 3) * |u| ^ (a₁ - a₂) := by
  have hu_gt_one : 1 < |u| := by linarith [abs_nonneg a₁, abs_nonneg a₂]
  have hu_abs_pos : 0 < |u| := by linarith
  have hu_ne : u ≠ 0 := abs_pos.mp hu_abs_pos
  set z₁ : ℂ := (a₁ : ℂ) + (u : ℂ) * Complex.I
  set z₂ : ℂ := (a₂ : ℂ) + (u : ℂ) * Complex.I
  have hz₁_re : z₁.re = a₁ := by simp [z₁]
  have hz₁_im : z₁.im = u := by simp [z₁]
  have hz₂_re : z₂.re = a₂ := by simp [z₂]
  have hz₂_im : z₂.im = u := by simp [z₂]
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ hu_ne (by simpa [hz₁_im] using congrArg Complex.im h)
  have hz₂_ne : z₂ ≠ 0 := fun h ↦ hu_ne (by simpa [hz₂_im] using congrArg Complex.im h)
  have hG₁_ne : Complex.Gamma z₁ ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦
    hu_ne (by simpa [hz₁_im] using congrArg Complex.im hn)
  have hG₂_ne : Complex.Gamma z₂ ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦
    hu_ne (by simpa [hz₂_im] using congrArg Complex.im hn)
  have hcos_lt_one : Real.cos (Real.pi / 4) < 1 := by
    rw [Real.cos_pi_div_four]
    have : √2 < 2 := by
      have hsq : √2 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  set Kst : ℝ := 2 / (1 - Real.cos (Real.pi / 4)) ^ 3
  have hKst_pos : 0 < Kst := div_pos two_pos (pow_pos (sub_pos.mpr hcos_lt_one) 3)
  have hδ_pos : 0 < Real.pi / 4 := by positivity
  have hδ_lt : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  have harg₁ : |z₁.arg| ≤ Real.pi - Real.pi / 4 :=
    abs_arg_le_pi_sub_pi_div_four (by rw [hz₁_re, hz₁_im]; linarith [abs_nonneg a₂])
      (by rw [hz₁_im]; exact hu_ne)
  have harg₂ : |z₂.arg| ≤ Real.pi - Real.pi / 4 :=
    abs_arg_le_pi_sub_pi_div_four (by rw [hz₂_re, hz₂_im]; linarith [abs_nonneg a₁])
      (by rw [hz₂_im]; exact hu_ne)
  have hst₁ := TauCeti.abs_log_norm_Gamma_sub_stirling_le hδ_pos hδ_lt harg₁ hz₁_ne
  have hst₂ := TauCeti.abs_log_norm_Gamma_sub_stirling_le hδ_pos hδ_lt harg₂ hz₂_ne
  have hz₁_ge_one : 1 ≤ ‖z₁‖ :=
    le_trans hu_gt_one.le (by rw [← hz₁_im]; exact Complex.abs_im_le_norm z₁)
  have hz₂_ge_one : 1 ≤ ‖z₂‖ :=
    le_trans hu_gt_one.le (by rw [← hz₂_im]; exact Complex.abs_im_le_norm z₂)
  have hK₁ : 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * ‖z₁‖) ≤ Kst := by
    dsimp [Kst]; rw [← div_div]; exact div_le_self hKst_pos.le hz₁_ge_one
  have hK₂ : 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * ‖z₂‖) ≤ Kst := by
    dsimp [Kst]; rw [← div_div]; exact div_le_self hKst_pos.le hz₂_ge_one
  rw [hz₁_re, hz₁_im] at hst₁
  rw [hz₂_re, hz₂_im] at hst₂
  have hlog₁_le : Real.log ‖Complex.Gamma z₁‖ ≤
      (a₁ - 1 / 2) * Real.log ‖z₁‖ - u * z₁.arg - a₁ + Real.log (2 * Real.pi) / 2 + Kst := by
    linarith [(abs_le.mp hst₁).2]
  have hlog₂_ge : (a₂ - 1 / 2) * Real.log ‖z₂‖ - u * z₂.arg - a₂ +
      Real.log (2 * Real.pi) / 2 - Kst ≤ Real.log ‖Complex.Gamma z₂‖ := by
    linarith [(abs_le.mp hst₂).1]
  have hlog_diff (a : ℝ) (ha : |a| ≤ |u|) :
      0 ≤ Real.log ‖(a : ℂ) + (u : ℂ) * Complex.I‖ - Real.log |u| ∧
      Real.log ‖(a : ℂ) + (u : ℂ) * Complex.I‖ - Real.log |u| ≤ Real.log 2 := by
    set z : ℂ := (a : ℂ) + (u : ℂ) * Complex.I
    have hge : |u| ≤ ‖z‖ := by
      have him : z.im = u := by simp [z]
      rw [← him]; exact Complex.abs_im_le_norm z
    have hle : ‖z‖ ≤ 2 * |u| := by
      have hns : ‖z‖ ^ 2 = a ^ 2 + u ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]; ring
      have ha2 : a ^ 2 ≤ u ^ 2 := by rw [← sq_abs a, ← sq_abs u]; gcongr
      have hsq : ‖z‖ ^ 2 ≤ (2 * |u|) ^ 2 := by
        rw [hns, mul_pow, sq_abs]
        nlinarith [sq_nonneg u]
      nlinarith [norm_nonneg z]
    constructor
    · linarith [Real.log_le_log hu_abs_pos hge]
    · have hlog2_le := Real.log_le_log (lt_of_lt_of_le hu_abs_pos hge) hle
      rw [Real.log_mul two_ne_zero hu_abs_pos.ne'] at hlog2_le
      linarith
  have hd₁ := hlog_diff a₁ (by linarith [abs_nonneg a₂])
  have hd₂ := hlog_diff a₂ (by linarith [abs_nonneg a₁])
  have hterm₁ : (a₁ - 1 / 2) * (Real.log ‖z₁‖ - Real.log |u|) ≤ |a₁ - 1 / 2| * Real.log 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hd₁.1).trans
      (mul_le_mul_of_nonneg_left hd₁.2 (abs_nonneg _))
  have hterm₂ : -((a₂ - 1 / 2) * (Real.log ‖z₂‖ - Real.log |u|)) ≤
      |a₂ - 1 / 2| * Real.log 2 := by
    rw [show -((a₂ - 1 / 2) * (Real.log ‖z₂‖ - Real.log |u|)) =
      (-(a₂ - 1 / 2)) * (Real.log ‖z₂‖ - Real.log |u|) by ring]
    exact (mul_le_mul_of_nonneg_right (neg_le_abs _) hd₂.1).trans
      (mul_le_mul_of_nonneg_left hd₂.2 (abs_nonneg _))
  have harg_diff : -(u * (z₁.arg - z₂.arg)) ≤ |a₁ - a₂| :=
    (neg_le_abs _).trans (abs_mul_arg_sub_le a₁ a₂ hu_ne)
  have ha_diff : -(a₁ - a₂) ≤ |a₁ - a₂| := neg_le_abs _
  have h2K : 2 * Kst = 4 / (1 - Real.cos (Real.pi / 4)) ^ 3 := by dsimp [Kst]; ring
  have hlog_ratio : Real.log ‖Complex.Gamma z₁‖ - Real.log ‖Complex.Gamma z₂‖ ≤
      (a₁ - a₂) * Real.log |u| + ((|a₁ - 1 / 2| + |a₂ - 1 / 2|) * Real.log 2 + 2 * |a₁ - a₂| +
        4 / (1 - Real.cos (Real.pi / 4)) ^ 3) := by
    have hdecomp : (a₁ - 1 / 2) * Real.log ‖z₁‖ - (a₂ - 1 / 2) * Real.log ‖z₂‖ =
        (a₁ - a₂) * Real.log |u| + (a₁ - 1 / 2) * (Real.log ‖z₁‖ - Real.log |u|) -
          (a₂ - 1 / 2) * (Real.log ‖z₂‖ - Real.log |u|) := by ring
    linarith
  have hratio_eq : ‖Complex.Gamma z₁‖ * ‖Complex.Gamma z₂‖⁻¹ =
      Real.exp (Real.log ‖Complex.Gamma z₁‖ - Real.log ‖Complex.Gamma z₂‖) := by
    rw [Real.exp_sub, Real.exp_log (norm_pos_iff.mpr hG₁_ne),
      Real.exp_log (norm_pos_iff.mpr hG₂_ne), div_eq_mul_inv]
  rw [hratio_eq]
  calc
    Real.exp (Real.log ‖Complex.Gamma z₁‖ - Real.log ‖Complex.Gamma z₂‖)
        ≤ Real.exp ((a₁ - a₂) * Real.log |u| +
          ((|a₁ - 1 / 2| + |a₂ - 1 / 2|) * Real.log 2 + 2 * |a₁ - a₂| +
            4 / (1 - Real.cos (Real.pi / 4)) ^ 3)) := Real.exp_le_exp.mpr hlog_ratio
    _ = Real.exp ((|a₁ - 1 / 2| + |a₂ - 1 / 2|) * Real.log 2 + 2 * |a₁ - a₂| +
          4 / (1 - Real.cos (Real.pi / 4)) ^ 3) * Real.exp (Real.log |u| * (a₁ - a₂)) := by
        rw [Real.exp_add, mul_comm (a₁ - a₂), mul_comm]
    _ = _ := by rw [Real.rpow_def_of_pos hu_abs_pos]

/-- Sharp Stirling vertical-line ratio bound for a single real archimedean factor `Gammaℝ`. -/
theorem exists_norm_Gammaℝ_ratio_le
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα : α₂ ≤ α₁) (c : ℝ) (hc : 0 < c) (u₀ : ℝ) :
    ∃ C > 0, ∀ t : ℝ,
      ‖Complex.Gammaℝ ((α₁ : ℂ) - (c * (t - u₀) : ℝ) * Complex.I) *
        (Complex.Gammaℝ ((α₂ : ℂ) + (c * (t - u₀) : ℝ) * Complex.I))⁻¹‖ ≤
      C * (1 + |t|) ^ ((α₁ - α₂) / 2) := by
  set a₁ : ℝ := α₁ / 2
  set a₂ : ℝ := α₂ / 2
  set U₀ : ℝ := |a₁| + |a₂| + 1
  set F : ℝ → ℂ := fun t ↦
    Complex.Gammaℝ ((α₁ : ℂ) - (c * (t - u₀) : ℝ) * Complex.I) *
      (Complex.Gammaℝ ((α₂ : ℂ) + (c * (t - u₀) : ℝ) * Complex.I))⁻¹
  have hF_cont : Continuous F := by
    refine Continuous.mul ?_ ?_
    · rw [continuous_iff_continuousAt]
      intro t
      have hre : 0 < ((α₁ : ℂ) - (c * (t - u₀) : ℝ) * Complex.I).re := by
        simpa [Complex.sub_re] using hα₁
      exact ContinuousAt.comp (g := Complex.Gammaℝ)
        (continuousAt_Gammaℝ_of_re_pos hre) (by fun_prop)
    · exact Complex.differentiable_Gammaℝ_inv.continuous.comp (by fun_prop)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := u₀ - 2 * U₀ / c) (b := u₀ + 2 * U₀ / c)).exists_bound_of_continuousOn
      hF_cont.continuousOn
  set E₀ : ℝ := (|a₁ - 1 / 2| + |a₂ - 1 / 2|) * Real.log 2 + 2 * |a₁ - a₂| +
    4 / (1 - Real.cos (Real.pi / 4)) ^ 3
  set Mu : ℝ := (c / 2) * (1 + |u₀|)
  have hMu_pos : 0 < Mu := by dsimp [Mu]; positivity
  set Ctail : ℝ := Real.pi ^ (a₂ - a₁) * Real.exp E₀ * Mu ^ (a₁ - a₂)
  set C : ℝ := max (max M₀ 1) Ctail + 1
  have hC_pos : 0 < C := by
    have h1 : (1 : ℝ) ≤ max (max M₀ 1) Ctail := (le_max_right M₀ 1).trans (le_max_left _ _)
    linarith
  refine ⟨C, hC_pos, fun t ↦ ?_⟩
  set y : ℝ := c * (t - u₀)
  set u : ℝ := y / 2
  have hexp_nonneg : 0 ≤ (α₁ - α₂) / 2 := by linarith
  by_cases hu_small : |u| ≤ U₀
  · have ht_mem : t ∈ Set.Icc (u₀ - 2 * U₀ / c) (u₀ + 2 * U₀ / c) := by
      have habs : |t - u₀| ≤ 2 * U₀ / c := by
        have h1 : c * |t - u₀| / 2 = |u| := by
          dsimp [u, y]
          rw [abs_div, abs_mul, abs_of_pos hc, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [le_div_iff₀ hc]
        linarith
      rw [abs_le] at habs
      exact ⟨by linarith, by linarith⟩
    have hpow : (1 : ℝ) ≤ (1 + |t|) ^ ((α₁ - α₂) / 2) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) hexp_nonneg
    have hM₀_le_C : M₀ ≤ C := by
      have h1 : M₀ ≤ max M₀ 1 := le_max_left _ _
      have h2 : max M₀ 1 ≤ max (max M₀ 1) Ctail := le_max_left _ _
      linarith
    calc
      ‖F t‖ ≤ M₀ := hM₀ t ht_mem
      _ ≤ C := hM₀_le_C
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + |t|) ^ ((α₁ - α₂) / 2) := mul_le_mul_of_nonneg_left hpow hC_pos.le
  · push Not at hu_small
    have hu_abs_pos : 0 < |u| := by
      have : (1 : ℝ) ≤ U₀ := by dsimp [U₀]; linarith [abs_nonneg a₁, abs_nonneg a₂]
      linarith
    have hconj : Complex.Gammaℝ ((α₁ : ℂ) - (y : ℂ) * Complex.I) =
        conj (Complex.Gammaℝ ((α₁ : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [← Complex.Gammaℝ_conj]
      congr 1
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hF_norm : ‖F t‖ =
        Real.pi ^ (a₂ - a₁) *
          (‖Complex.Gamma ((a₁ : ℂ) + (u : ℂ) * Complex.I)‖ *
            ‖Complex.Gamma ((a₂ : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) := by
      change ‖Complex.Gammaℝ ((α₁ : ℂ) - (y : ℂ) * Complex.I) *
          (Complex.Gammaℝ ((α₂ : ℂ) + (y : ℂ) * Complex.I))⁻¹‖ = _
      rw [norm_mul, norm_inv, hconj, Complex.norm_conj,
        Complex.Gammaℝ_def, Complex.Gammaℝ_def, norm_mul, norm_mul, mul_inv]
      have hdiv₁ : ((α₁ : ℂ) + (y : ℂ) * Complex.I) / 2 = (a₁ : ℂ) + (u : ℂ) * Complex.I := by
        dsimp [a₁, u]; push_cast; ring
      have hdiv₂ : ((α₂ : ℂ) + (y : ℂ) * Complex.I) / 2 = (a₂ : ℂ) + (u : ℂ) * Complex.I := by
        dsimp [a₂, u]; push_cast; ring
      have hre₁ : (-((α₁ : ℂ) + (y : ℂ) * Complex.I) / 2).re = -a₁ := by
        dsimp [a₁]
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      have hre₂ : (-((α₂ : ℂ) + (y : ℂ) * Complex.I) / 2).re = -a₂ := by
        dsimp [a₂]
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [hdiv₁, hdiv₂, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hre₁, hre₂,
        ← Real.rpow_neg Real.pi_pos.le, neg_neg,
        show Real.pi ^ (-a₁) * ‖Complex.Gamma ((a₁ : ℂ) + (u : ℂ) * Complex.I)‖ *
            (Real.pi ^ a₂ * ‖Complex.Gamma ((a₂ : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) =
          (Real.pi ^ a₂ * Real.pi ^ (-a₁)) *
            (‖Complex.Gamma ((a₁ : ℂ) + (u : ℂ) * Complex.I)‖ *
              ‖Complex.Gamma ((a₂ : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) by ring,
        ← Real.rpow_add Real.pi_pos, ← sub_eq_add_neg]
    have hG_ratio := norm_Gamma_ratio_tail_le a₁ a₂ u hu_small
    have hu_le : |u| ≤ Mu * (1 + |t|) := by
      have h1 : |u| = (c / 2) * |t - u₀| := by
        dsimp [u, y]
        rw [abs_div, abs_mul, abs_of_pos hc, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      have h2 : |t - u₀| ≤ |t| + |u₀| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le t (-u₀)
      have h3 : |t| + |u₀| ≤ (1 + |u₀|) * (1 + |t|) := by
        nlinarith [abs_nonneg t, abs_nonneg u₀]
      rw [h1]
      dsimp [Mu]
      nlinarith
    have ha_eq : a₁ - a₂ = (α₁ - α₂) / 2 := by dsimp [a₁, a₂]; ring
    have hu_rpow : |u| ^ (a₁ - a₂) ≤ Mu ^ (a₁ - a₂) * (1 + |t|) ^ ((α₁ - α₂) / 2) := by
      calc
        |u| ^ (a₁ - a₂) ≤ (Mu * (1 + |t|)) ^ (a₁ - a₂) :=
          Real.rpow_le_rpow hu_abs_pos.le hu_le (by rw [ha_eq]; exact hexp_nonneg)
        _ = Mu ^ (a₁ - a₂) * (1 + |t|) ^ ((α₁ - α₂) / 2) := by
          rw [Real.mul_rpow hMu_pos.le (by positivity), ha_eq]
    have hCtail_le_C : Ctail ≤ C := by
      have h1 : Ctail ≤ max (max M₀ 1) Ctail := le_max_right _ _
      linarith
    rw [hF_norm]
    calc
      Real.pi ^ (a₂ - a₁) *
          (‖Complex.Gamma ((a₁ : ℂ) + (u : ℂ) * Complex.I)‖ *
            ‖Complex.Gamma ((a₂ : ℂ) + (u : ℂ) * Complex.I)‖⁻¹)
          ≤ Real.pi ^ (a₂ - a₁) * (Real.exp E₀ * |u| ^ (a₁ - a₂)) :=
        mul_le_mul_of_nonneg_left hG_ratio (Real.rpow_pos_of_pos Real.pi_pos _).le
      _ ≤ Real.pi ^ (a₂ - a₁) *
          (Real.exp E₀ * (Mu ^ (a₁ - a₂) * (1 + |t|) ^ ((α₁ - α₂) / 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu_rpow (Real.exp_pos _).le)
          (Real.rpow_pos_of_pos Real.pi_pos _).le
      _ = Ctail * (1 + |t|) ^ ((α₁ - α₂) / 2) := by dsimp [Ctail]; ring
      _ ≤ C * (1 + |t|) ^ ((α₁ - α₂) / 2) :=
        mul_le_mul_of_nonneg_right hCtail_le_C (Real.rpow_nonneg (by positivity) _)

end GammaRatio

section HarmonicPlaceDegNeg

variable {K : Type*} [Field K]

/-- Negating the complex angular frequencies `m` leaves `harmonicPlaceDeg` unchanged. -/
private lemma harmonicPlaceDeg_neg
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : InfinitePlace K) :
    harmonicPlaceDeg p (-m) w = harmonicPlaceDeg p m w := by
  by_cases hw : w.IsReal
  · rw [harmonicPlaceDeg_isReal p (-m) ⟨w, hw⟩, harmonicPlaceDeg_isReal p m ⟨w, hw⟩]
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [harmonicPlaceDeg_isComplex p (-m) ⟨w, hc⟩, harmonicPlaceDeg_isComplex p m ⟨w, hc⟩,
      Pi.neg_apply, Int.natAbs_neg]

end HarmonicPlaceDegNeg

section HeckeGammaRatio

variable {K : Type*} [Field K] [NumberField K]

/-- Sharp Stirling vertical-line ratio bound for `heckeGammaFactor`. -/
theorem exists_norm_heckeGammaFactor_ratio_le
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ t : ℝ,
      ‖heckeGammaFactor p (-m) (-v) (((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I) *
        (heckeGammaFactor p m v (((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤
      C * (1 + |t|) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 + δ)) := by
  have hplace (w : InfinitePlace K) :
      ∃ Cw > 0, ∀ t : ℝ,
        ‖Complex.Gammaℝ ((mult w : ℂ) * ((((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I) -
            Complex.I * ((-v) w : ℂ)) + (harmonicPlaceDeg p (-m) w : ℂ)) *
          (Complex.Gammaℝ ((mult w : ℂ) * ((((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) -
            Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)))⁻¹‖ ≤
        Cw * (1 + |t|) ^ ((mult w : ℝ) * (1 / 2 + δ)) := by
    set α₁ : ℝ := (mult w : ℝ) * (1 + δ) + (harmonicPlaceDeg p m w : ℝ)
    set α₂ : ℝ := -(mult w : ℝ) * δ + (harmonicPlaceDeg p m w : ℝ)
    have hm_pos : (0 : ℝ) < (mult w : ℝ) := Nat.cast_pos.mpr InfinitePlace.mult_pos
    have hα₁ : 0 < α₁ := by dsimp [α₁]; positivity
    have hα : α₂ ≤ α₁ := by dsimp [α₁, α₂]; nlinarith
    obtain ⟨Cw, hCw_pos, hCw⟩ :=
      exists_norm_Gammaℝ_ratio_le α₁ α₂ hα₁ hα (mult w : ℝ) hm_pos (v w)
    refine ⟨Cw, hCw_pos, fun t ↦ ?_⟩
    have harg₁ : (mult w : ℂ) * ((((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I) -
        Complex.I * ((-v) w : ℂ)) + (harmonicPlaceDeg p (-m) w : ℂ) =
        (α₁ : ℂ) - ((mult w : ℝ) * (t - v w) : ℝ) * Complex.I := by
      rw [harmonicPlaceDeg_neg, Pi.neg_apply]
      dsimp [α₁]
      push_cast
      ring
    have harg₂ : (mult w : ℂ) * ((((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) -
        Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ) =
        (α₂ : ℂ) + ((mult w : ℝ) * (t - v w) : ℝ) * Complex.I := by
      dsimp [α₂]
      push_cast
      ring
    have hexp : (α₁ - α₂) / 2 = (mult w : ℝ) * (1 / 2 + δ) := by
      dsimp [α₁, α₂]
      ring
    rw [harg₁, harg₂, ← hexp]
    exact hCw t
  choose Cw hCw_pos hCw using hplace
  refine ⟨∏ w : InfinitePlace K, Cw w, Finset.prod_pos fun w _ ↦ hCw_pos w, fun t ↦ ?_⟩
  rw [heckeGammaFactor_def, heckeGammaFactor_def, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib, norm_prod]
  have h1t : (0 : ℝ) < 1 + |t| := by positivity
  calc
    ∏ w : InfinitePlace K,
        ‖Complex.Gammaℝ ((mult w : ℂ) * ((((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I) -
            Complex.I * ((-v) w : ℂ)) + (harmonicPlaceDeg p (-m) w : ℂ)) *
          (Complex.Gammaℝ ((mult w : ℂ) * ((((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) -
            Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)))⁻¹‖
      ≤ ∏ w : InfinitePlace K, Cw w * (1 + |t|) ^ ((mult w : ℝ) * (1 / 2 + δ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ hCw w t
    _ = (∏ w : InfinitePlace K, Cw w) *
        ∏ w : InfinitePlace K, (1 + |t|) ^ ((mult w : ℝ) * (1 / 2 + δ)) :=
        Finset.prod_mul_distrib
    _ = (∏ w : InfinitePlace K, Cw w) *
        (1 + |t|) ^ (∑ w : InfinitePlace K, (mult w : ℝ) * (1 / 2 + δ)) := by
        rw [Real.rpow_sum_of_pos h1t]
    _ = (∏ w : InfinitePlace K, Cw w) *
        (1 + |t|) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 + δ)) := by
        congr 2
        rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

end HeckeGammaRatio

/-! ### 3. Phragmén–Lindelöf polynomial-edge convexity interpolation -/

section PhragmenLindelofConvexity

/-- Elementary Gaussian damping bound: `(1 + u) ^ r * exp (-u ^ 2) ≤ exp (r ^ 2 / 4)`. -/
private lemma one_add_rpow_mul_exp_neg_sq_le {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    (1 + u) ^ r * Real.exp (-(u ^ 2)) ≤ Real.exp (r ^ 2 / 4) := by
  have h1 : (1 + u) ^ r ≤ Real.exp (r * u) := by
    have hlog : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)]
    rw [Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc
    (1 + u) ^ r * Real.exp (-(u ^ 2))
        ≤ Real.exp (r * u) * Real.exp (-(u ^ 2)) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (r * u - u ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (r ^ 2 / 4) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u - r / 2)])

/-- **Phragmén–Lindelöf polynomial-edge convexity interpolation**: a holomorphic function of
finite order on a vertical strip `a < Re z < b` satisfying polynomial bounds `M₁ (1 + |t|) ^ α`
and `M₂ (1 + |t|) ^ β` on the left and right edges obeys the linearly interpolated polynomial bound
throughout the closed strip `a ≤ Re z ≤ b`. -/
theorem norm_le_convexity_of_isBigO_exp_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a b α β M₁ M₂ : ℝ} (hab : a < b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hd : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b))
    (hg : ∃ A B : ℝ, f =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo a b)]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)))
    (ha : ∀ t : ℝ, ‖f ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₁ * (1 + |t|) ^ α)
    (hb : ∀ t : ℝ, ‖f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₂ * (1 + |t|) ^ β) :
    ∃ C > 0, ∀ z : ℂ, z.re ∈ Set.Icc a b →
      ‖f z‖ ≤ C * (1 + |z.im|) ^
        ((1 - (z.re - a) / (b - a)) * α + ((z.re - a) / (b - a)) * β) := by
  set K₁ : ℝ := M₁ * Real.exp ((b - a) ^ 2 + α ^ 2 / 4)
  set K₂ : ℝ := M₂ * Real.exp ((b - a) ^ 2 + β ^ 2 / 4)
  set C : ℝ := max K₁ K₂ + 1
  have hK₁_nonneg : 0 ≤ K₁ := mul_nonneg hM₁ (Real.exp_pos _).le
  have hC_pos : 0 < C := by
    have : 0 ≤ max K₁ K₂ := le_trans hK₁_nonneg (le_max_left _ _)
    linarith
  have hK₁_le_C : K₁ ≤ C := by linarith [le_max_left K₁ K₂]
  have hK₂_le_C : K₂ ≤ C := by linarith [le_max_right K₁ K₂]
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
  let g : ℂ → E := fun w ↦ Complex.exp ((w - z) ^ 2) • f w
  have hre_sq (w : ℂ) : ((w - z) ^ 2).re = (w.re - z.re) ^ 2 - (w.im - z.im) ^ 2 := by
    rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    ring
  have hexp_norm (w : ℂ) :
      ‖Complex.exp ((w - z) ^ 2)‖ =
        Real.exp ((w.re - z.re) ^ 2) * Real.exp (-((w.im - z.im) ^ 2)) := by
    rw [Complex.norm_exp, hre_sq, sub_eq_add_neg, Real.exp_add]
  have hgd : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo a b) := by
    have hexp_diff : Differentiable ℂ (fun w : ℂ ↦ Complex.exp ((w - z) ^ 2)) :=
      ((differentiable_id.sub (differentiable_const z)).pow 2).cexp
    exact hexp_diff.diffContOnCl.smul hd
  have hgg : ∃ A B : ℝ, g =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo a b)]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    obtain ⟨A, B, hfO⟩ := hg
    obtain ⟨D, hD⟩ := hfO.bound
    refine ⟨A, B, IsBigO.of_bound (Real.exp ((b - a) ^ 2) * max D 0) ?_⟩
    filter_upwards [hD, (eventually_mem_principal (Complex.re ⁻¹' Set.Ioo a b)).filter_mono
      inf_le_right] with w hw hstrip
    have hre_le : (w.re - z.re) ^ 2 ≤ (b - a) ^ 2 := by
      have h1 : -(b - a) ≤ w.re - z.re := by linarith [hstrip.1, hz.2]
      have h2 : w.re - z.re ≤ b - a := by linarith [hstrip.2, hz.1]
      nlinarith
    have hexp_le : ‖Complex.exp ((w - z) ^ 2)‖ ≤ Real.exp ((b - a) ^ 2) := by
      rw [hexp_norm]
      calc
        Real.exp ((w.re - z.re) ^ 2) * Real.exp (-((w.im - z.im) ^ 2))
            ≤ Real.exp ((b - a) ^ 2) * 1 :=
          mul_le_mul (Real.exp_le_exp.mpr hre_le)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
            (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp ((b - a) ^ 2) := mul_one _
    have hfw : ‖f w‖ ≤ max D 0 * ‖Real.exp (B * ‖w‖ ^ A)‖ :=
      hw.trans (mul_le_mul_of_nonneg_right (le_max_left D 0) (norm_nonneg _))
    calc
      ‖g w‖ = ‖Complex.exp ((w - z) ^ 2)‖ * ‖f w‖ := norm_smul _ _
      _ ≤ Real.exp ((b - a) ^ 2) * (max D 0 * ‖Real.exp (B * ‖w‖ ^ A)‖) :=
        mul_le_mul hexp_le hfw (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((b - a) ^ 2) * max D 0 * ‖Real.exp (B * ‖w‖ ^ A)‖ := by ring
  have hedge {x M r : ℝ} (hx : x ∈ Set.Icc a b) (hM : 0 ≤ M) (hr : 0 ≤ r)
      (hf_edge : ∀ t : ℝ, ‖f ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (1 + |t|) ^ r)
      (hK_le : M * Real.exp ((b - a) ^ 2 + r ^ 2 / 4) ≤ C) :
      ∀ w : ℂ, w.re = x → ‖g w‖ ≤ C * (1 + |z.im|) ^ r := by
    intro w hw
    have hw_eq : w = (x : ℂ) + (w.im : ℂ) * Complex.I := by
      rw [← hw]; exact (Complex.re_add_im w).symm
    have hfw : ‖f w‖ ≤ M * (1 + |w.im|) ^ r := by
      conv_lhs => rw [hw_eq]
      exact hf_edge w.im
    have hre_le : (w.re - z.re) ^ 2 ≤ (b - a) ^ 2 := by
      rw [hw]
      have h1 : -(b - a) ≤ x - z.re := by linarith [hx.1, hz.2]
      have h2 : x - z.re ≤ b - a := by linarith [hx.2, hz.1]
      nlinarith
    have him_prod : 1 + |w.im| ≤ (1 + |z.im|) * (1 + |w.im - z.im|) := by
      have htri : |w.im| ≤ |z.im| + |w.im - z.im| := by
        simpa [add_sub_cancel] using abs_add_le z.im (w.im - z.im)
      nlinarith [abs_nonneg z.im, abs_nonneg (w.im - z.im)]
    have hrpow_le : (1 + |w.im|) ^ r ≤ (1 + |z.im|) ^ r * (1 + |w.im - z.im|) ^ r := by
      calc
        (1 + |w.im|) ^ r ≤ ((1 + |z.im|) * (1 + |w.im - z.im|)) ^ r :=
          Real.rpow_le_rpow (by positivity) him_prod hr
        _ = (1 + |z.im|) ^ r * (1 + |w.im - z.im|) ^ r :=
          Real.mul_rpow (by positivity) (by positivity)
    have hdamp : (1 + |w.im - z.im|) ^ r * Real.exp (-((w.im - z.im) ^ 2)) ≤
        Real.exp (r ^ 2 / 4) := by
      rw [← sq_abs (w.im - z.im)]
      exact one_add_rpow_mul_exp_neg_sq_le hr (abs_nonneg _)
    calc
      ‖g w‖ = Real.exp ((w.re - z.re) ^ 2) * Real.exp (-((w.im - z.im) ^ 2)) * ‖f w‖ := by
        rw [norm_smul, hexp_norm]
      _ ≤ Real.exp ((b - a) ^ 2) * Real.exp (-((w.im - z.im) ^ 2)) *
          (M * ((1 + |z.im|) ^ r * (1 + |w.im - z.im|) ^ r)) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le)
          (hfw.trans (mul_le_mul_of_nonneg_left hrpow_le hM))
          (norm_nonneg _) (by positivity)
      _ = M * Real.exp ((b - a) ^ 2) * (1 + |z.im|) ^ r *
          ((1 + |w.im - z.im|) ^ r * Real.exp (-((w.im - z.im) ^ 2))) := by ring
      _ ≤ M * Real.exp ((b - a) ^ 2) * (1 + |z.im|) ^ r * Real.exp (r ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hdamp (by positivity)
      _ = M * Real.exp ((b - a) ^ 2 + r ^ 2 / 4) * (1 + |z.im|) ^ r := by
        rw [Real.exp_add]; ring
      _ ≤ C * (1 + |z.im|) ^ r :=
        mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg (by positivity) _)
  have hga : ∀ w : ℂ, w.re = a → ‖g w‖ ≤ C * (1 + |z.im|) ^ α :=
    hedge (Set.left_mem_Icc.mpr hab.le) hM₁ hα ha hK₁_le_C
  have hgb : ∀ w : ℂ, w.re = b → ‖g w‖ ≤ C * (1 + |z.im|) ^ β :=
    hedge (Set.right_mem_Icc.mpr hab.le) hM₂ hβ hb hK₂_le_C
  have hinterp :=
    TauCeti.PhragmenLindelof.norm_le_interp_of_isBigO_exp_rpow hab hgd hgg hga hgb hz
  have hgz : g z = f z := by simp [g]
  rw [hgz] at hinterp
  set θ : ℝ := (z.re - a) / (b - a)
  have h1z : (0 : ℝ) < 1 + |z.im| := by positivity
  refine hinterp.trans_eq ?_
  rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg h1z.le _),
    Real.mul_rpow hC_pos.le (Real.rpow_nonneg h1z.le _),
    ← Real.rpow_mul h1z.le, ← Real.rpow_mul h1z.le]
  calc
    C ^ (1 - θ) * (1 + |z.im|) ^ (α * (1 - θ)) * (C ^ θ * (1 + |z.im|) ^ (β * θ))
        = (C ^ (1 - θ) * C ^ θ) *
          ((1 + |z.im|) ^ (α * (1 - θ)) * (1 + |z.im|) ^ (β * θ)) := by ring
    _ = C ^ ((1 - θ) + θ) * (1 + |z.im|) ^ (α * (1 - θ) + β * θ) := by
        rw [← Real.rpow_add hC_pos, ← Real.rpow_add h1z]
    _ = C * (1 + |z.im|) ^ ((1 - θ) * α + θ * β) := by
        rw [sub_add_cancel, Real.rpow_one]
        congr 2
        ring

end PhragmenLindelofConvexity

end TauCeti.LFunctions
