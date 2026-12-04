/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight
public import TauCeti.NumberTheory.LSeries.MellinGrowth

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Reciprocal Hecke Gamma Stirling estimates and vertical-strip `WeakFEPair.Λ₀` bounds

This file supplies the archimedean Stirling estimates and Mellin strip bounds used for polynomial
vertical-strip growth of finite Hecke L-functions:

1. `invHeckeGamma p m v`: the entire reciprocal of `heckeGammaFactor p m v`.
2. `exists_norm_invHeckeGamma_le_exp_on_strip`: exponential vertical-strip upper bound
   `‖invHeckeGamma p m v s‖ ≤ C * exp (B * |s.im|)` on any strip `a ≤ s.re ≤ b`, `T ≤ |s.im|`.
3. `exists_norm_heckeGammaFactor_ratio_le_on_line`: polynomial upper bound on any vertical line
   `s.re = a`, `T ≤ |s.im|`, for the functional-equation Gamma ratio
   `‖heckeGammaFactor p m (-v) (1 - s) * invHeckeGamma p m v s‖ ≤ C * |s.im| ^ N`.
4. `exists_norm_weakFEPair_Λ₀_le_on_strip`: for any `P : WeakFEPair ℂ`, `P.Λ₀ (s / 2)` is
   uniformly bounded on every vertical strip `a ≤ s.re ≤ b`.
-/

public noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace Set TauCeti Topology
open scoped BigOperators Real

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Reciprocal Hecke Gamma factor and basic symmetries -/

/-- The entire reciprocal `∏ w, (Gammaℝ (mult w * (s - i * v w) + d w))⁻¹` of
`heckeGammaFactor p m v s`. -/
def invHeckeGamma
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (s : ℂ) : ℂ :=
  ∏ w : InfinitePlace K,
    (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)))⁻¹

theorem invHeckeGamma_def
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (s : ℂ) :
    invHeckeGamma p m v s =
      ∏ w : InfinitePlace K,
        (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
          (harmonicPlaceDeg p m w : ℂ)))⁻¹ := (rfl)

theorem invHeckeGamma_eq_inv
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (s : ℂ) :
    invHeckeGamma p m v s = (heckeGammaFactor p m v s)⁻¹ := by
  rw [invHeckeGamma_def, heckeGammaFactor_def, Finset.prod_inv_distrib]

theorem differentiable_invHeckeGamma
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) :
    Differentiable ℂ (invHeckeGamma p m v) := by
  intro s
  unfold invHeckeGamma
  have hprod : ∀ S : Finset (InfinitePlace K),
      DifferentiableAt ℂ (fun z : ℂ ↦ ∏ w ∈ S,
        (Gammaℝ ((mult w : ℂ) * (z - Complex.I * (v w : ℂ)) +
          (harmonicPlaceDeg p m w : ℂ)))⁻¹) s := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert w T hw ih =>
      have hfun : (fun z : ℂ ↦ ∏ u ∈ insert w T,
          (Gammaℝ ((mult u : ℂ) * (z - Complex.I * (v u : ℂ)) +
            (harmonicPlaceDeg p m u : ℂ)))⁻¹) =
          fun z ↦ (Gammaℝ ((mult w : ℂ) * (z - Complex.I * (v w : ℂ)) +
            (harmonicPlaceDeg p m w : ℂ)))⁻¹ *
          ∏ u ∈ T, (Gammaℝ ((mult u : ℂ) * (z - Complex.I * (v u : ℂ)) +
            (harmonicPlaceDeg p m u : ℂ)))⁻¹ :=
        funext fun z ↦ Finset.prod_insert hw
      rw [hfun]
      have hlin : DifferentiableAt ℂ
          (fun z : ℂ ↦ (mult w : ℂ) * (z - Complex.I * (v w : ℂ)) +
            (harmonicPlaceDeg p m w : ℂ)) s :=
        ((differentiableAt_id.sub (differentiableAt_const _)).const_mul _).add
          (differentiableAt_const _)
      exact (differentiable_Gammaℝ_inv.differentiableAt.comp s hlin).mul ih
  exact hprod Finset.univ

omit [NumberField K] in
theorem harmonicPlaceDeg_neg
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : InfinitePlace K) :
    harmonicPlaceDeg p (-m) w = harmonicPlaceDeg p m w := by
  rcases isReal_or_isComplex w with hw | hw
  · rw [harmonicPlaceDeg_isReal p (-m) ⟨w, hw⟩, harmonicPlaceDeg_isReal p m ⟨w, hw⟩]
  · rw [harmonicPlaceDeg_isComplex p (-m) ⟨w, hw⟩, harmonicPlaceDeg_isComplex p m ⟨w, hw⟩]
    simp [Pi.neg_apply]

theorem harmonicDeg_neg
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) :
    harmonicDeg p (-m) = harmonicDeg p m := by
  rw [harmonicDeg_eq_sum_add_sum, harmonicDeg_eq_sum_add_sum]
  congr 1
  exact Finset.sum_congr rfl fun w _ ↦ by simp [Pi.neg_apply]

theorem heckeGammaFactor_neg_freq
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (s : ℂ) :
    heckeGammaFactor p (-m) v s = heckeGammaFactor p m v s := by
  rw [heckeGammaFactor_def, heckeGammaFactor_def]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [harmonicPlaceDeg_neg]

/-! ### 2. Stirling bounds on vertical strips and lines -/

private theorem abs_im_mul_arg_sub_pi_div_two_mul_abs_im_le {z : ℂ} (hz : z.im ≠ 0) :
    |z.im * z.arg - Real.pi / 2 * (|z.im|)| ≤ Real.pi / 2 * |z.re| := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hmul : z.im * z.arg = |z.im| * |z.arg| := by
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have harg : z.arg < 0 := Complex.arg_neg_iff.mpr hneg
      rw [abs_of_neg hneg, abs_of_neg harg, neg_mul_neg]
    · have harg : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hpos.le
      rw [abs_of_pos hpos, abs_of_nonneg harg]
  set θ : ℝ := |z.arg| - Real.pi / 2
  have hθ_le : |θ| ≤ Real.pi / 2 := by
    rw [abs_le]
    have h1 : 0 ≤ |z.arg| := abs_nonneg _
    have h2 : |z.arg| ≤ Real.pi := Complex.abs_arg_le_pi z
    dsimp only [θ]
    constructor <;> linarith
  have hsin_eq : |Real.sin θ| = |z.re| / ‖z‖ := by
    have h1 : Real.sin θ = -Real.cos |z.arg| := by
      dsimp only [θ]; rw [Real.sin_sub_pi_div_two]
    rw [h1, abs_neg, Real.cos_abs, Complex.cos_arg hz0, abs_div, abs_of_pos hnorm_pos]
  have hjordan : 2 / Real.pi * |θ| ≤ |Real.sin θ| := by
    have h := Real.mul_le_sin (abs_nonneg θ) hθ_le
    rcases le_or_gt 0 θ with h0 | h0
    · rw [abs_of_nonneg h0] at h ⊢; exact h.trans (le_abs_self _)
    · rw [abs_of_neg h0] at h ⊢; rw [Real.sin_neg] at h
      exact h.trans (by rw [← abs_neg]; exact le_abs_self _)
  have hθ_bound : |θ| ≤ Real.pi / 2 * (|z.re| / ‖z‖) := by
    rw [hsin_eq] at hjordan
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul' := mul_le_mul_of_nonneg_left hjordan (by positivity : 0 ≤ Real.pi / 2)
    have hcancel : Real.pi / 2 * (2 / Real.pi * |θ|) = |θ| := by field_simp [hpi.ne']
    rwa [hcancel] at hmul'
  have hsub : z.im * z.arg - Real.pi / 2 * |z.im| = |z.im| * θ := by
    rw [hmul]; dsimp only [θ]; ring
  rw [hsub, abs_mul, abs_abs]
  calc |z.im| * |θ|
      ≤ |z.im| * (Real.pi / 2 * (|z.re| / ‖z‖)) :=
        mul_le_mul_of_nonneg_left hθ_bound (abs_nonneg _)
    _ = Real.pi / 2 * |z.re| * (|z.im| / ‖z‖) := by ring
    _ ≤ Real.pi / 2 * |z.re| * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hnorm_pos).mpr (Complex.abs_im_le_norm z))
          (by positivity)
    _ = Real.pi / 2 * |z.re| := mul_one _

private theorem abs_arg_le_three_pi_div_four_of_abs_re_le_abs_im {z : ℂ}
    (h : |z.re| ≤ |z.im|) (him : z.im ≠ 0) :
    |z.arg| ≤ Real.pi - Real.pi / 4 := by
  have hz0 : z ≠ 0 := fun h0 ↦ him (by simp [h0])
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hsq : 2 * z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    have h1 : z.re ^ 2 ≤ z.im ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg z.re) h
      nlinarith [sq_abs z.re, sq_abs z.im]
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hcos_ge : Real.cos (Real.pi - Real.pi / 4) ≤ Real.cos |z.arg| := by
    rw [Real.cos_abs, Complex.cos_arg hz0, Real.cos_pi_sub, Real.cos_pi_div_four,
      le_div_iff₀ hnorm_pos]
    have hsqrt : |z.re| ≤ √2 / 2 * ‖z‖ := by
      have hsq' : |z.re| ^ 2 ≤ (√2 / 2 * ‖z‖) ^ 2 := by
        rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      exact le_of_sq_le_sq hsq' (by positivity)
    linarith [neg_abs_le z.re]
  have hpi34 : Real.pi - Real.pi / 4 ∈ Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg_mem : |z.arg| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hcos_ge (Real.strictAntiOn_cos hpi34 harg_mem hlt)

private theorem exists_stirling_strip_const (M : ℝ) (hM : 0 ≤ M) :
    ∃ E : ℝ, 0 < E ∧ ∀ z : ℂ, |z.re| ≤ M → max M 1 ≤ |z.im| →
      |Real.log ‖Complex.Gamma z‖ -
        ((z.re - 1 / 2) * Real.log ‖z‖ - Real.pi / 2 * |z.im|)| ≤ E := by
  set K_st : ℝ := 2 / (1 - Real.cos (Real.pi / 4)) ^ 3
  set E : ℝ := K_st + Real.pi / 2 * M + M + |Real.log (2 * Real.pi) / 2| + 1
  have hcos_lt : Real.cos (Real.pi / 4) < 1 := by
    rw [Real.cos_pi_div_four]
    have : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hK_pos : 0 < K_st := div_pos zero_lt_two (pow_pos (sub_pos.mpr hcos_lt) 3)
  refine ⟨E, by positivity, fun z hre him ↦ ?_⟩
  have him1 : 1 ≤ |z.im| := (le_max_right M 1).trans him
  have him_ne : z.im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at him1; linarith
  have hz0 : z ≠ 0 := fun h0 ↦ him_ne (by simp [h0])
  have hnorm1 : 1 ≤ ‖z‖ := him1.trans (Complex.abs_im_le_norm z)
  have harg : |z.arg| ≤ Real.pi - Real.pi / 4 :=
    abs_arg_le_three_pi_div_four_of_abs_re_le_abs_im
      (hre.trans ((le_max_left M 1).trans him)) him_ne
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := z) (δ := Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos]) harg hz0
  have him_arg := abs_im_mul_arg_sub_pi_div_two_mul_abs_im_le him_ne
  have hK_le : 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * ‖z‖) ≤ K_st := by
    rw [← div_div]
    exact div_le_self hK_pos.le hnorm1
  have hsplit : Real.log ‖Complex.Gamma z‖ -
        ((z.re - 1 / 2) * Real.log ‖z‖ - Real.pi / 2 * |z.im|) =
      (Real.log ‖Complex.Gamma z‖ -
        ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2)) -
      (z.im * z.arg - Real.pi / 2 * |z.im|) - z.re + Real.log (2 * Real.pi) / 2 := by ring
  rw [hsplit]
  have h1 := abs_add_le
    ((Real.log ‖Complex.Gamma z‖ -
      ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2)) -
      (z.im * z.arg - Real.pi / 2 * |z.im|) - z.re) (Real.log (2 * Real.pi) / 2)
  have h2 := abs_sub
    ((Real.log ‖Complex.Gamma z‖ -
      ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2)) -
      (z.im * z.arg - Real.pi / 2 * |z.im|)) z.re
  have h3 := abs_sub
    (Real.log ‖Complex.Gamma z‖ -
      ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2))
    (z.im * z.arg - Real.pi / 2 * |z.im|)
  have hpiM : Real.pi / 2 * |z.re| ≤ Real.pi / 2 * M :=
    mul_le_mul_of_nonneg_left hre (by positivity)
  dsimp only [E]
  linarith

private theorem exists_norm_inv_Gammaℝ_le_exp_on_strip {a b : ℝ} :
    ∃ (C B T : ℝ), 0 < C ∧ 0 < B ∧ 1 < T ∧
      ∀ z : ℂ, a ≤ z.re → z.re ≤ b → T ≤ |z.im| →
        ‖(Gammaℝ z)⁻¹‖ ≤ C * Real.exp (B * |z.im|) := by
  set M : ℝ := (|a| + |b|) / 2 + 1
  have hM : 0 ≤ M := by positivity
  obtain ⟨E, hE, hst⟩ := exists_stirling_strip_const M hM
  set T : ℝ := 2 * (max M 1) + 2
  have hT : 1 < T := by
    have : 1 ≤ max M 1 := le_max_right M 1
    dsimp only [T]; linarith
  set A_re : ℝ := M + 1 / 2
  set C : ℝ := Real.exp (E + (|a| + |b|) / 2 * |Real.log Real.pi| + A_re * (M + 1))
  set B : ℝ := Real.pi / 4 + A_re / 2
  refine ⟨C, B, T, Real.exp_pos _, by positivity, hT, fun z hza hzb hzim ↦ ?_⟩
  have hz_re : |z.re| ≤ |a| + |b| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have habs2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
  have hhalf_re : |(z / 2).re| ≤ M := by
    rw [Complex.div_ofNat_re, abs_div, habs2]; dsimp only [M]; linarith
  have hhalf_im : max M 1 ≤ |(z / 2).im| := by
    rw [Complex.div_ofNat_im, abs_div, habs2]; dsimp only [T] at hzim; linarith
  have hhalf_im_ne : (z / 2).im ≠ 0 := fun h0 ↦ by
    have h1 : 1 ≤ |(z / 2).im| := (le_max_right M 1).trans hhalf_im
    rw [h0, abs_zero] at h1; linarith
  have hGne : Complex.Gamma (z / 2) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ by
    have := congrArg Complex.im hk
    simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at this
    exact hhalf_im_ne this
  have hGpos : 0 < ‖Complex.Gamma (z / 2)‖ := norm_pos_iff.mpr hGne
  have hst_z := (abs_le.mp (hst (z / 2) hhalf_re hhalf_im)).1
  have hnorm_half : 1 ≤ ‖z / 2‖ :=
    ((le_max_right M 1).trans hhalf_im).trans (Complex.abs_im_le_norm (z / 2))
  have hlog_ge : 0 ≤ Real.log ‖z / 2‖ := Real.log_nonneg hnorm_half
  have hlog_le : Real.log ‖z / 2‖ ≤ ‖z / 2‖ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hnorm_le : ‖z / 2‖ ≤ M + |z.im| / 2 := by
    have htri := Complex.norm_le_abs_re_add_abs_im (z / 2)
    rw [Complex.div_ofNat_im, abs_div, habs2] at htri
    linarith
  have hre_term : -((z / 2).re - 1 / 2) * Real.log ‖z / 2‖ ≤ A_re * (M + |z.im| / 2) := by
    have h1 : -((z / 2).re - 1 / 2) ≤ A_re := by
      have := (abs_le.mp hhalf_re).1; dsimp only [A_re]; linarith
    calc -((z / 2).re - 1 / 2) * Real.log ‖z / 2‖
        ≤ A_re * Real.log ‖z / 2‖ := mul_le_mul_of_nonneg_right h1 hlog_ge
      _ ≤ A_re * (M + |z.im| / 2) :=
          mul_le_mul_of_nonneg_left (hlog_le.trans hnorm_le) (by positivity)
  have hlog_inv_G : -Real.log ‖Complex.Gamma (z / 2)‖ ≤
      E + A_re * M + (Real.pi / 4 + A_re / 2) * |z.im| := by
    have him_eq : |(z / 2).im| = |z.im| / 2 := by rw [Complex.div_ofNat_im, abs_div, habs2]
    rw [him_eq] at hst_z; linarith
  have hpi_norm : ‖((Real.pi : ℂ) ^ (-z / 2))⁻¹‖ = Real.exp ((z.re / 2) * Real.log Real.pi) := by
    rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      show (-z / 2).re = -(z.re / 2) by simp [Complex.div_ofNat_re, neg_div],
      Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_neg]
    congr 1; ring
  have hpi_le : (z.re / 2) * Real.log Real.pi ≤ (|a| + |b|) / 2 * |Real.log Real.pi| := by
    calc (z.re / 2) * Real.log Real.pi
        ≤ |(z.re / 2) * Real.log Real.pi| := le_abs_self _
      _ = |z.re| / 2 * |Real.log Real.pi| := by rw [abs_mul, abs_div, habs2]
      _ ≤ (|a| + |b|) / 2 * |Real.log Real.pi| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  rw [Gammaℝ_def, mul_inv, norm_mul, hpi_norm, norm_inv, ← Real.exp_log hGpos, ← Real.exp_neg,
    ← Real.exp_add]
  dsimp only [C, B]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hApos : 0 ≤ A_re := by positivity
  linarith

/-- Exponential vertical-strip upper bound for `invHeckeGamma p m v` on any vertical strip
`a ≤ s.re ≤ b` at large height `T ≤ |s.im|`. -/
theorem exists_norm_invHeckeGamma_le_exp_on_strip
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {a b : ℝ} :
    ∃ (C B T : ℝ), 0 < C ∧ 0 < B ∧ 1 < T ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T ≤ |s.im| →
        ‖invHeckeGamma p m v s‖ ≤ C * Real.exp (B * |s.im|) := by
  have hplace (w : InfinitePlace K) :
      ∃ (Cw Bw Tw : ℝ), 0 < Cw ∧ 0 < Bw ∧ 1 < Tw ∧
        ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Tw ≤ |s.im| →
          ‖(Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
            (harmonicPlaceDeg p m w : ℂ)))⁻¹‖ ≤ Cw * Real.exp (Bw * |s.im|) := by
    set a_w : ℝ := (mult w : ℝ) * a + (harmonicPlaceDeg p m w : ℝ)
    set b_w : ℝ := (mult w : ℝ) * b + (harmonicPlaceDeg p m w : ℝ)
    obtain ⟨C₀, B₀, T₀, hC₀, hB₀, hT₀, hbd⟩ :=
      exists_norm_inv_Gammaℝ_le_exp_on_strip (a := a_w) (b := b_w)
    set mw : ℝ := (mult w : ℝ)
    have hmw : 1 ≤ mw := one_le_mult (w := w)
    refine ⟨C₀ * Real.exp (B₀ * mw * |v w|), B₀ * mw, max T₀ 1 + |v w| + 1,
      by positivity, by positivity, by linarith [le_max_right T₀ 1, abs_nonneg (v w)],
      fun s hsa hsb hsim ↦ ?_⟩
    set z : ℂ := (mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)
    have hz_re : z.re = mw * s.re + (harmonicPlaceDeg p m w : ℝ) := by
      simp [z, mw, Complex.mul_re, Complex.sub_re]
    have hz_im : z.im = mw * (s.im - v w) := by
      simp [z, mw, Complex.mul_im, Complex.sub_im]
    have hza : a_w ≤ z.re := by rw [hz_re]; dsimp only [a_w]; nlinarith
    have hzb : z.re ≤ b_w := by rw [hz_re]; dsimp only [b_w]; nlinarith
    have hzim_ge : T₀ ≤ |z.im| := by
      rw [hz_im, abs_mul, abs_of_pos (by linarith : 0 < mw)]
      have h1 : |s.im| - |v w| ≤ |s.im - v w| := abs_sub_abs_le_abs_sub s.im (v w)
      have h2 : T₀ ≤ |s.im| - |v w| := by linarith [le_max_left T₀ 1]
      nlinarith
    have hzim_le : |z.im| ≤ mw * (|s.im| + |v w|) := by
      rw [hz_im, abs_mul, abs_of_pos (by linarith : 0 < mw)]
      exact mul_le_mul_of_nonneg_left (abs_sub s.im (v w)) (by linarith)
    calc ‖(Gammaℝ z)⁻¹‖
        ≤ C₀ * Real.exp (B₀ * |z.im|) := hbd z hza hzb hzim_ge
      _ ≤ C₀ * Real.exp (B₀ * (mw * (|s.im| + |v w|))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hzim_le hB₀.le)) hC₀.le
      _ = C₀ * Real.exp (B₀ * mw * |v w|) * Real.exp (B₀ * mw * |s.im|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  choose Cw Bw Tw hCw hBw hTw hbdw using hplace
  refine ⟨∏ w : InfinitePlace K, Cw w, ∑ w : InfinitePlace K, Bw w,
    (Finset.univ.sup' Finset.univ_nonempty Tw) + 1,
    Finset.prod_pos fun w _ ↦ hCw w,
    Finset.sum_pos (fun w _ ↦ hBw w) Finset.univ_nonempty,
    by
      obtain ⟨w₀, _⟩ := Finset.univ_nonempty (α := InfinitePlace K)
      linarith [hTw w₀, Finset.le_sup' Tw (Finset.mem_univ w₀)],
    fun s hsa hsb hsim ↦ ?_⟩
  rw [invHeckeGamma_def, norm_prod, Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ ?_
  have hTw_le : Tw w ≤ |s.im| := le_trans (Finset.le_sup' Tw (Finset.mem_univ w)) (by linarith)
  exact hbdw w s hsa hsb hTw_le

private theorem exists_norm_Gammaℝ_ratio_le_on_line (m : ℕ) (hm : 1 ≤ m) (d : ℕ) (vw a : ℝ) :
    ∃ (N : ℕ) (C T : ℝ), 0 < C ∧ 1 < T ∧
      ∀ s : ℂ, s.re = a → T ≤ |s.im| →
        ‖Gammaℝ ((m : ℂ) * (1 - s + Complex.I * (vw : ℂ)) + (d : ℂ)) *
          (Gammaℝ ((m : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)))⁻¹‖ ≤ C * |s.im| ^ N := by
  set r₁ : ℝ := ((m : ℝ) * (1 - a) + (d : ℝ)) / 2
  set r₂ : ℝ := ((m : ℝ) * a + (d : ℝ)) / 2
  set M : ℝ := max |r₁| |r₂| + 1
  have hM : 0 ≤ M := by positivity
  obtain ⟨E, hE, hst⟩ := exists_stirling_strip_const M hM
  set N : ℕ := Nat.ceil (max (r₁ - r₂) 0)
  set T : ℝ := 4 * max M 1 + 2 * |vw| + 4
  have hT : 1 < T := by
    have : 1 ≤ max M 1 := le_max_right M 1
    dsimp only [T]; linarith [abs_nonneg vw]
  set C_log : ℝ := 2 * E + ((m : ℝ) * |1 - 2 * a| / 2) * |Real.log Real.pi| +
    (|r₁ - 1 / 2| + |r₂ - 1 / 2|) * Real.log (4 * M + 4 * (m : ℝ) + 4) +
    |r₁ - r₂| * Real.log (m : ℝ)
  refine ⟨N, Real.exp C_log, T, Real.exp_pos _, hT, fun s hsre hsim ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have habs2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
  set w₁ : ℂ := (m : ℂ) * (1 - s + Complex.I * (vw : ℂ)) + (d : ℂ)
  set w₂ : ℂ := (m : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)
  set z₁ : ℂ := w₁ / 2
  set z₂ : ℂ := w₂ / 2
  have hz₁_re : z₁.re = r₁ := by
    simp [z₁, w₁, r₁, hsre, Complex.div_ofNat_re, Complex.mul_re, Complex.sub_re]
  have hz₂_re : z₂.re = r₂ := by
    simp [z₂, w₂, r₂, hsre, Complex.div_ofNat_re, Complex.mul_re, Complex.sub_re]
  have hz₁_im : z₁.im = (m : ℝ) * (-s.im + vw) / 2 := by
    simp [z₁, w₁, Complex.div_ofNat_im, Complex.mul_im, Complex.sub_im]
  have hz₂_im : z₂.im = (m : ℝ) * (s.im - vw) / 2 := by
    simp [z₂, w₂, Complex.div_ofNat_im, Complex.mul_im, Complex.sub_im]
  have habs_im_eq : |z₁.im| = |z₂.im| := by
    rw [hz₁_im, hz₂_im]
    have : (m : ℝ) * (-s.im + vw) / 2 = -((m : ℝ) * (s.im - vw) / 2) := by ring
    rw [this, abs_neg]
  have htsub_ge : |s.im| / 2 ≤ |s.im - vw| := by
    have h1 := abs_sub_abs_le_abs_sub s.im vw
    dsimp only [T] at hsim; linarith [le_max_right M 1]
  have htsub_le : |s.im - vw| ≤ 2 * |s.im| := by
    have h1 := abs_sub s.im vw
    dsimp only [T] at hsim; linarith [le_max_right M 1]
  have hz₂_im_ge : max M 1 ≤ |z₂.im| := by
    rw [hz₂_im, abs_div, abs_mul, abs_of_pos hm_pos, habs2]
    have h1 : |s.im| / 4 ≤ (m : ℝ) * |s.im - vw| / 2 := by nlinarith
    dsimp only [T] at hsim
    linarith [abs_nonneg vw, le_max_right M 1]
  have hz₁_im_ge : max M 1 ≤ |z₁.im| := habs_im_eq.symm ▸ hz₂_im_ge
  have hz₁_re_le : |z₁.re| ≤ M := by
    rw [hz₁_re]; dsimp only [M]; linarith [le_max_left |r₁| |r₂|]
  have hz₂_re_le : |z₂.re| ≤ M := by
    rw [hz₂_re]; dsimp only [M]; linarith [le_max_right |r₁| |r₂|]
  have hG₁_ne : Complex.Gamma z₁ ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ by
    have h1 := congrArg Complex.im hk
    simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at h1
    have h2 : 1 ≤ |z₁.im| := (le_max_right M 1).trans hz₁_im_ge
    rw [h1, abs_zero] at h2; linarith
  have hG₂_ne : Complex.Gamma z₂ ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ by
    have h1 := congrArg Complex.im hk
    simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at h1
    have h2 : 1 ≤ |z₂.im| := (le_max_right M 1).trans hz₂_im_ge
    rw [h1, abs_zero] at h2; linarith
  have hG₁_pos : 0 < ‖Complex.Gamma z₁‖ := norm_pos_iff.mpr hG₁_ne
  have hG₂_pos : 0 < ‖Complex.Gamma z₂‖ := norm_pos_iff.mpr hG₂_ne
  have hst₁ := (abs_le.mp (hst z₁ hz₁_re_le hz₁_im_ge)).2
  have hst₂ := (abs_le.mp (hst z₂ hz₂_re_le hz₂_im_ge)).1
  have hnorm_z₁_ge : |z₂.im| ≤ ‖z₁‖ := habs_im_eq ▸ Complex.abs_im_le_norm z₁
  have hnorm_z₂_ge : |z₂.im| ≤ ‖z₂‖ := Complex.abs_im_le_norm z₂
  have hnorm_z₁_le : ‖z₁‖ ≤ 2 * |z₂.im| := by
    have htri := Complex.norm_le_abs_re_add_abs_im z₁
    rw [habs_im_eq] at htri; linarith [le_max_left M 1]
  have hnorm_z₂_le : ‖z₂‖ ≤ 2 * |z₂.im| := by
    have htri := Complex.norm_le_abs_re_add_abs_im z₂
    linarith [le_max_left M 1]
  have hz₂_im_pos : 0 < |z₂.im| := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hz₂_im_ge)
  have hnorm₁_pos : 0 < ‖z₁‖ := lt_of_lt_of_le hz₂_im_pos hnorm_z₁_ge
  have hnorm₂_pos : 0 < ‖z₂‖ := lt_of_lt_of_le hz₂_im_pos hnorm_z₂_ge
  have hsim_ge1 : 1 ≤ |s.im| := le_trans hT.le hsim
  have hsim_pos : 0 < |s.im| := lt_of_lt_of_le zero_lt_one hsim_ge1
  have hz₂_lo : (m : ℝ) * |s.im| / 4 ≤ |z₂.im| := by
    rw [hz₂_im, abs_div, abs_mul, abs_of_pos hm_pos, habs2]; nlinarith
  have hz₂_hi : |z₂.im| ≤ (m : ℝ) * |s.im| := by
    rw [hz₂_im, abs_div, abs_mul, abs_of_pos hm_pos, habs2]; nlinarith
  have hlog_z_diff (z : ℂ) (hlo : |z₂.im| ≤ ‖z‖) (hhi : ‖z‖ ≤ 2 * |z₂.im|) (hpos : 0 < ‖z‖) :
      |Real.log ‖z‖ - Real.log ((m : ℝ) * |s.im|)| ≤ Real.log (4 * M + 4 * (m : ℝ) + 4) := by
    have hlog4 : Real.log 4 ≤ Real.log (4 * M + 4 * (m : ℝ) + 4) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog2 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    rw [abs_le]
    constructor
    · have h1 : Real.log ((m : ℝ) * |s.im| / 4) ≤ Real.log ‖z‖ :=
        Real.log_le_log (by positivity) (hz₂_lo.trans hlo)
      rw [Real.log_div (by positivity) (by norm_num)] at h1; linarith
    · have h2 : Real.log ‖z‖ ≤ Real.log (2 * ((m : ℝ) * |s.im|)) :=
        Real.log_le_log hpos (hhi.trans (by linarith))
      rw [Real.log_mul (by norm_num) (by positivity)] at h2; linarith
  have hlog_z₁_diff := hlog_z_diff z₁ hnorm_z₁_ge hnorm_z₁_le hnorm₁_pos
  have hlog_z₂_diff := hlog_z_diff z₂ hnorm_z₂_ge hnorm_z₂_le hnorm₂_pos
  have hlog_ratio : Real.log ‖Complex.Gamma z₁‖ - Real.log ‖Complex.Gamma z₂‖ ≤
      2 * E + (|r₁ - 1 / 2| + |r₂ - 1 / 2|) * Real.log (4 * M + 4 * (m : ℝ) + 4) +
        |r₁ - r₂| * Real.log (m : ℝ) + (N : ℝ) * Real.log |s.im| := by
    rw [hz₁_re, habs_im_eq] at hst₁
    rw [hz₂_re] at hst₂
    have hdiff1 : (r₁ - 1 / 2) * (Real.log ‖z₁‖ - Real.log ((m : ℝ) * |s.im|)) ≤
        |r₁ - 1 / 2| * Real.log (4 * M + 4 * (m : ℝ) + 4) := by
      calc (r₁ - 1 / 2) * (Real.log ‖z₁‖ - Real.log ((m : ℝ) * |s.im|))
          ≤ |(r₁ - 1 / 2) * (Real.log ‖z₁‖ - Real.log ((m : ℝ) * |s.im|))| := le_abs_self _
        _ = |r₁ - 1 / 2| * |Real.log ‖z₁‖ - Real.log ((m : ℝ) * |s.im|)| := abs_mul _ _
        _ ≤ |r₁ - 1 / 2| * Real.log (4 * M + 4 * (m : ℝ) + 4) :=
            mul_le_mul_of_nonneg_left hlog_z₁_diff (abs_nonneg _)
    have hdiff2 : -(r₂ - 1 / 2) * (Real.log ‖z₂‖ - Real.log ((m : ℝ) * |s.im|)) ≤
        |r₂ - 1 / 2| * Real.log (4 * M + 4 * (m : ℝ) + 4) := by
      calc -(r₂ - 1 / 2) * (Real.log ‖z₂‖ - Real.log ((m : ℝ) * |s.im|))
          ≤ |-(r₂ - 1 / 2) * (Real.log ‖z₂‖ - Real.log ((m : ℝ) * |s.im|))| := le_abs_self _
        _ = |r₂ - 1 / 2| * |Real.log ‖z₂‖ - Real.log ((m : ℝ) * |s.im|)| := by
            rw [abs_mul, abs_neg]
        _ ≤ |r₂ - 1 / 2| * Real.log (4 * M + 4 * (m : ℝ) + 4) :=
            mul_le_mul_of_nonneg_left hlog_z₂_diff (abs_nonneg _)
    have hmain : (r₁ - r₂) * Real.log ((m : ℝ) * |s.im|) ≤
        |r₁ - r₂| * Real.log (m : ℝ) + (N : ℝ) * Real.log |s.im| := by
      rw [Real.log_mul hm_pos.ne' hsim_pos.ne', mul_add]
      have h1 : (r₁ - r₂) * Real.log (m : ℝ) ≤ |r₁ - r₂| * Real.log (m : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg hm_ge1)
      have h2 : (r₁ - r₂) * Real.log |s.im| ≤ (N : ℝ) * Real.log |s.im| :=
        mul_le_mul_of_nonneg_right ((le_max_left (r₁ - r₂) 0).trans (Nat.le_ceil _))
          (Real.log_nonneg hsim_ge1)
      linarith
    linarith
  have hpi_ratio : ‖(Real.pi : ℂ) ^ (-w₁ / 2) * ((Real.pi : ℂ) ^ (-w₂ / 2))⁻¹‖ ≤
      Real.exp (((m : ℝ) * |1 - 2 * a| / 2) * |Real.log Real.pi|) := by
    rw [norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Real.rpow_def_of_pos Real.pi_pos,
      Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_neg, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hre_diff : (-w₁ / 2).re + -(-w₂ / 2).re = -((m : ℝ) * (1 - 2 * a) / 2) := by
      have h1 : (-w₁ / 2).re = -r₁ := by
        rw [show -w₁ / 2 = -z₁ by dsimp only [z₁]; ring, Complex.neg_re, hz₁_re]
      have h2 : (-w₂ / 2).re = -r₂ := by
        rw [show -w₂ / 2 = -z₂ by dsimp only [z₂]; ring, Complex.neg_re, hz₂_re]
      rw [h1, h2]; dsimp only [r₁, r₂]; ring
    have heq : Real.log Real.pi * (-w₁ / 2).re + -(Real.log Real.pi * (-w₂ / 2).re) =
        -((m : ℝ) * (1 - 2 * a) / 2) * Real.log Real.pi := by
      linarith [congrArg (Real.log Real.pi * ·) hre_diff]
    rw [heq]
    calc -((m : ℝ) * (1 - 2 * a) / 2) * Real.log Real.pi
        ≤ |-((m : ℝ) * (1 - 2 * a) / 2) * Real.log Real.pi| := le_abs_self _
      _ = (m : ℝ) * |1 - 2 * a| / 2 * |Real.log Real.pi| := by
          rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hm_pos, habs2]
  have hG_ratio : ‖Complex.Gamma z₁ * (Complex.Gamma z₂)⁻¹‖ =
      Real.exp (Real.log ‖Complex.Gamma z₁‖ - Real.log ‖Complex.Gamma z₂‖) := by
    rw [norm_mul, norm_inv, Real.exp_sub, Real.exp_log hG₁_pos, Real.exp_log hG₂_pos,
      div_eq_mul_inv]
  have hprod_eq : Gammaℝ w₁ * (Gammaℝ w₂)⁻¹ =
      ((Real.pi : ℂ) ^ (-w₁ / 2) * ((Real.pi : ℂ) ^ (-w₂ / 2))⁻¹) *
        (Complex.Gamma z₁ * (Complex.Gamma z₂)⁻¹) := by
    rw [Gammaℝ_def, Gammaℝ_def, mul_inv]; dsimp only [z₁, z₂]; ring
  rw [hprod_eq, norm_mul, hG_ratio]
  calc ‖(Real.pi : ℂ) ^ (-w₁ / 2) * ((Real.pi : ℂ) ^ (-w₂ / 2))⁻¹‖ *
        Real.exp (Real.log ‖Complex.Gamma z₁‖ - Real.log ‖Complex.Gamma z₂‖)
      ≤ Real.exp (((m : ℝ) * |1 - 2 * a| / 2) * |Real.log Real.pi|) *
        Real.exp (2 * E + (|r₁ - 1 / 2| + |r₂ - 1 / 2|) * Real.log (4 * M + 4 * (m : ℝ) + 4) +
          |r₁ - r₂| * Real.log (m : ℝ) + (N : ℝ) * Real.log |s.im|) :=
        mul_le_mul hpi_ratio (Real.exp_le_exp.mpr hlog_ratio)
          (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp C_log * Real.exp ((N : ℝ) * Real.log |s.im|) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [C_log]; ring
    _ = Real.exp C_log * |s.im| ^ N := by
        rw [mul_comm (N : ℝ), ← Real.rpow_def_of_pos hsim_pos, Real.rpow_natCast]

/-- Polynomial upper bound along any vertical line `s.re = a` for the functional-equation Gamma
ratio `heckeGammaFactor p m (-v) (1 - s) * invHeckeGamma p m v s`. -/
theorem exists_norm_heckeGammaFactor_ratio_le_on_line
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (a : ℝ) :
    ∃ (N : ℕ) (C T : ℝ), 0 < C ∧ 1 < T ∧
      ∀ s : ℂ, s.re = a → T ≤ |s.im| →
        ‖heckeGammaFactor p m (-v) (1 - s) * invHeckeGamma p m v s‖ ≤ C * |s.im| ^ N := by
  have hplace (w : InfinitePlace K) :
      ∃ (Nw : ℕ) (Cw Tw : ℝ), 0 < Cw ∧ 1 < Tw ∧
        ∀ s : ℂ, s.re = a → Tw ≤ |s.im| →
          ‖Gammaℝ ((mult w : ℂ) * (1 - s - Complex.I * ((-v w : ℝ) : ℂ)) +
              (harmonicPlaceDeg p m w : ℂ)) *
            (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
              (harmonicPlaceDeg p m w : ℂ)))⁻¹‖ ≤ Cw * |s.im| ^ Nw := by
    obtain ⟨Nw, Cw, Tw, hCw, hTw, hbd⟩ := exists_norm_Gammaℝ_ratio_le_on_line
      (mult w) (Nat.pos_of_ne_zero (mult_ne_zero (w := w))) (harmonicPlaceDeg p m w) (v w) a
    refine ⟨Nw, Cw, Tw, hCw, hTw, fun s hsre hsim ↦ ?_⟩
    have heq : (mult w : ℂ) * (1 - s - Complex.I * ((-v w : ℝ) : ℂ)) +
        (harmonicPlaceDeg p m w : ℂ) =
        (mult w : ℂ) * (1 - s + Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ) := by
      push_cast; ring
    rw [heq]
    exact hbd s hsre hsim
  choose Nw Cw Tw hCw hTw hbdw using hplace
  refine ⟨∑ w : InfinitePlace K, Nw w, ∏ w : InfinitePlace K, Cw w,
    (Finset.univ.sup' Finset.univ_nonempty Tw) + 1,
    Finset.prod_pos fun w _ ↦ hCw w,
    by
      obtain ⟨w₀, _⟩ := Finset.univ_nonempty (α := InfinitePlace K)
      linarith [hTw w₀, Finset.le_sup' Tw (Finset.mem_univ w₀)],
    fun s hsre hsim ↦ ?_⟩
  rw [heckeGammaFactor_def, invHeckeGamma_def, ← Finset.prod_mul_distrib, norm_prod,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ ?_
  have hTw_le : Tw w ≤ |s.im| := le_trans (Finset.le_sup' Tw (Finset.mem_univ w)) (by linarith)
  simpa only [Pi.neg_apply] using hbdw w s hsre hTw_le

/-! ### 3. Uniform vertical-strip bound on `WeakFEPair.Λ₀` -/

private theorem exists_integrableOn_Ioi_one_rpow_mul_norm
    {f : ℝ → ℂ} (hf_int : LocallyIntegrableOn f (Ioi 0))
    (hf_top : ∀ r : ℝ, f =O[atTop] fun u ↦ u ^ r) (r_max : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (r_max - 1) * ‖f u‖) (Ioi 1) := by
  obtain ⟨C, hC⟩ := (hf_top (-r_max - 1)).bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨R₀, hR₀⟩ := hC
  set R : ℝ := max R₀ 2
  have hR1 : (1 : ℝ) < R := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right R₀ 2)
  have hR0 : (0 : ℝ) < R := lt_trans zero_lt_one hR1
  have hsplit : Ioi (1 : ℝ) = Ioc 1 R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR1.le).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcc_int : IntegrableOn f (Icc 1 R) :=
      hf_int.integrableOn_compact_subset (fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1) isCompact_Icc
    have hnorm_int : IntegrableOn (fun u : ℝ ↦ ‖f u‖) (Ioc 1 R) :=
      IntegrableOn.mono_set hcc_int.norm Ioc_subset_Icc_self
    have hpow_meas : ContinuousOn (fun u : ℝ ↦ u ^ (r_max - 1)) (Icc 1 R) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne'
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hpow_meas
    refine (hnorm_int.const_mul (max B 0)).mono'
      ((hpow_meas.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self |>.mul
        hnorm_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_norm]
    have hle : |u ^ (r_max - 1)| ≤ max B 0 :=
      (Real.norm_eq_abs _ ▸ hB u (Ioc_subset_Icc_self hu)).trans (le_max_left B 0)
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  · have htail : IntegrableOn (fun u : ℝ ↦ max C 0 * u ^ (-2 : ℝ)) (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR0).const_mul (max C 0)
    have hmeas_f : AEStronglyMeasurable (fun u : ℝ ↦ ‖f u‖) (volume.restrict (Ioi R)) :=
      (hf_int.mono_set (Ioi_subset_Ioi hR0.le)).aestronglyMeasurable.norm
    have hmeas_pow : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (r_max - 1))
        (volume.restrict (Ioi R)) :=
      (continuousOn_id.rpow_const fun x (hx : R < x) ↦
        Or.inl (hR0.trans hx).ne').aestronglyMeasurable measurableSet_Ioi
    refine htail.mono' (hmeas_pow.mul hmeas_f) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hR0.trans hu
    have hu_ge : R₀ ≤ u := le_trans (le_max_left R₀ 2) hu.le
    have hfu := hR₀ u hu_ge
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)] at hfu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _), abs_norm]
    calc u ^ (r_max - 1) * ‖f u‖
        ≤ u ^ (r_max - 1) * (max C 0 * u ^ (-r_max - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hu_pos _).le
          exact hfu.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
            (Real.rpow_pos_of_pos hu_pos _).le)
      _ = max C 0 * (u ^ (r_max - 1) * u ^ (-r_max - 1)) := by ring
      _ = max C 0 * u ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hu_pos]; congr 2; ring

/-- For any `WeakFEPair ℂ`, its entire part `P.Λ₀ (s / 2)` is uniformly bounded on every vertical
strip `a ≤ s.re ≤ b`. -/
theorem exists_norm_weakFEPair_Λ₀_le_on_strip (P : WeakFEPair ℂ) {a b : ℝ} :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ₀ (s / 2)‖ ≤ M := by
  have hf_int := exists_integrableOn_Ioi_one_rpow_mul_norm
    (P.hf_int.sub (locallyIntegrableOn_const P.f₀)) P.hf_top (b / 2)
  have hg_int := exists_integrableOn_Ioi_one_rpow_mul_norm
    (P.hg_int.sub (locallyIntegrableOn_const P.g₀)) P.hg_top (P.k - a / 2)
  set M₁ : ℝ := ∫ u : ℝ in Ioi 1, u ^ (b / 2 - 1) * ‖P.f u - P.f₀‖
  set M₂ : ℝ := ∫ u : ℝ in Ioi 1, u ^ (P.k - a / 2 - 1) * ‖P.g u - P.g₀‖
  have hM₁ : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (Real.rpow_pos_of_pos (lt_trans zero_lt_one hu) _).le (norm_nonneg _)
  have hM₂ : 0 ≤ M₂ := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (Real.rpow_pos_of_pos (lt_trans zero_lt_one hu) _).le (norm_nonneg _)
  refine ⟨M₁ + ‖P.ε‖ * M₂, by positivity, fun s hsa hsb ↦ ?_⟩
  have hf_s : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s / 2 - 1) • (P.f u - P.f₀)) (Ioi 1) := by
    have hmeas_f := ((P.hf_int.sub (locallyIntegrableOn_const P.f₀)).mono_set
      (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
    have hmeas_p : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ (s / 2 - 1))
        (volume.restrict (Ioi 1)) :=
      (Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : 1 < x) ↦
        Or.inl (by simp [lt_trans zero_lt_one hx])).aestronglyMeasurable measurableSet_Ioi
    refine hf_int.mono' (hmeas_p.smul hmeas_f) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : (s / 2 - 1).re ≤ b / 2 - 1 := by simp [Complex.div_ofNat_re]; linarith
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hu.le hre) (norm_nonneg _)
  have hg_s : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ ((P.k - s / 2) - 1) • (P.g u - P.g₀))
      (Ioi 1) := by
    have hmeas_g := ((P.hg_int.sub (locallyIntegrableOn_const P.g₀)).mono_set
      (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
    have hmeas_p : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ ((P.k - s / 2) - 1))
        (volume.restrict (Ioi 1)) :=
      (Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : 1 < x) ↦
        Or.inl (by simp [lt_trans zero_lt_one hx])).aestronglyMeasurable measurableSet_Ioi
    refine hg_int.mono' (hmeas_p.smul hmeas_g) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : ((P.k - s / 2) - 1).re ≤ P.k - a / 2 - 1 := by
      simp [Complex.div_ofNat_re]; linarith
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hu.le hre) (norm_nonneg _)
  rw [P.Λ₀_eq_integral_add_smul_integral (s / 2) hf_s hg_s]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hf_s.norm hf_int
      measurableSet_Ioi fun u hu ↦ ?_)
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : (s / 2 - 1).re ≤ b / 2 - 1 := by simp [Complex.div_ofNat_re]; linarith
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hu.le hre) (norm_nonneg _)
  · rw [_root_.norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hg_s.norm hg_int measurableSet_Ioi fun u hu ↦ ?_)) (norm_nonneg _)
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : ((P.k - s / 2) - 1).re ≤ P.k - a / 2 - 1 := by
      simp [Complex.div_ofNat_re]; linarith
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hu.le hre) (norm_nonneg _)

end TauCeti.LFunctions
