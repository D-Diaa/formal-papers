/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_1_1.DirichletEuler
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
import PaperLib.NumberTheory.HeckeAnalytic.SecB_1_1.GlobalContinuation

/-!
# Growth order, Euler product, and convexity bounds for finite-part Hecke L-functions

This module develops the complete analytic theory of the finite-part Hecke L-function
`heckeFiniteL χ` for an arbitrary continuous (not necessarily unitary) Hecke character
`χ : HeckeCharacter K` of a number field `K`:

1. **Global meromorphic continuation and pole structure**:
   * `heckeFiniteL_eq_LSeries`: on `Re s > 1 - χ.shift`, `heckeFiniteL χ s` coincides with the
     norm-regrouped Dirichlet `LSeries` of `heckeMultiplicativeWeight χ`.
   * `exists_entire_sub_pole_mul_heckeFiniteL`: for every continuous `χ : HeckeCharacter K`, there
     exists an entire function agreeing with `(s - (1 - w₀)) * heckeFiniteL χ s` (where
     `w₀ = χ.shift + I * heckeAvgImShift χ.unitaryPart`), vanishing at `1 - w₀` whenever `χ` is
     not a complex norm power `HeckeCharacter.normPow K w`.
   * `differentiable_heckeFiniteL`: if `∀ w : ℂ, χ ≠ HeckeCharacter.normPow K w`, then
     `heckeFiniteL χ` is entire.
   * `analyticAt_heckeFiniteL_of_ne`: for every continuous `χ`, `heckeFiniteL χ` is analytic at
     every `s : ℂ` not equal to `1 - w` for any `w` with `χ = HeckeCharacter.normPow K w`.
2. **Dirichlet series, Euler product, uniform convergence, and nonvanishing**:
   * `heckeFiniteL_eq_tsum`, `hasProd_eulerFactor_heckeFiniteL`,
     `tprod_eulerFactor_heckeFiniteL`: absolute convergence of the ideal-indexed Dirichlet series
     and Euler product on `Re s > 1 - χ.shift`.
   * `tendstoUniformlyOn_dirichletSeries_heckeFiniteL`,
     `tendstoUniformlyOn_eulerProduct_heckeFiniteL`, `norm_heckeFiniteL_le_of_le_re`: uniform
     convergence of the Dirichlet series and Euler product and uniform boundedness on every closed
     right half-plane `Re s ≥ 1 - χ.shift + ε` (`ε > 0`).
   * `heckeFiniteL_ne_zero_of_lt_re`, `heckeFiniteL_ne_zero_of_le_re`: nonvanishing on
     `Re s > 1 - χ.shift`, and boundary nonvanishing on `Re s ≥ 1 - χ.shift` whenever `χ` is not a
     complex norm power.
3. **Phragmén–Lindelöf convexity and vertical-strip polynomial growth bounds**:
   * `exists_norm_heckeFiniteL_le_convexity_of_dist_pole`: for every continuous `χ`, `ε > 0`, and
     `r > 0`, on the shifted critical strip `-χ.shift ≤ Re s ≤ 1 - χ.shift` away from the possible
     pole at distance `≥ r`,
     `‖heckeFiniteL χ s‖ ≤ C * (1 + |s.im|) ^ ([K : ℚ] * (1 - (s.re + χ.shift)) / 2 + ε)`.
   * `exists_norm_heckeFiniteL_le_convexity_of_ne_normPow`: the pole-free convexity bound across
     the entire closed shifted critical strip when `∀ w, χ ≠ HeckeCharacter.normPow K w`.
   * `exists_norm_heckeFiniteL_criticalLine_le_convexity`,
     `exists_norm_heckeFiniteL_shifted_criticalLine_le_convexity`: sharp critical-line convexity
     bounds `O((1 + |t|) ^ ([K : ℚ] / 4 + ε))` for every unitary (resp. arbitrary continuous)
     Hecke character `χ`.
   * `exists_norm_heckeFiniteL_criticalLine_le_poly`,
     `exists_norm_heckeFiniteL_shifted_criticalLine_le_poly`,
     `exists_norm_heckeFiniteL_strip_le_poly`: classical polynomial growth bounds on the critical
     line and on arbitrary compact vertical strips `a ≤ Re s ≤ b` away from poles.
4. **Specialization over `ℚ` and non-vacuity instances**:
   * `heckeFiniteL_one_rat_eq_riemannZeta`: `heckeFiniteL (1 : HeckeCharacter ℚ) s = riemannZeta s`
     for all `s ≠ 1`, yielding the sharp `O((1 + |t|) ^ (1 / 4 + ε))` critical-line convexity bound
     for `riemannZeta` and for nontrivial continuous norm characters on `ℚ`.
-/

public noncomputable section

namespace LFunctions

open Complex Filter IsDedekindDomain Metric NumberField Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators NumberField Topology nonZeroDivisors

section GlobalContinuationAndDirichlet

variable {K : Type*} [Field K] [NumberField K]

/-- Normalization of an arbitrary continuous Hecke character `χ`:
`χ = normalizedHeckeChar χ * normPow K (heckeNormShift χ)`, where `normalizedHeckeChar χ` is
unitary (`shift = 0`) and has zero average imaginary shift (`heckeAvgImShift = 0`). -/
private def heckeNormShift (χ : HeckeCharacter K) : ℂ :=
  (χ.shift : ℂ) + Complex.I * (heckeAvgImShift χ.unitaryPart : ℂ)

private def normalizedHeckeChar (χ : HeckeCharacter K) : HeckeCharacter K :=
  χ.unitaryPart * HeckeCharacter.normPow K (-(Complex.I * (heckeAvgImShift χ.unitaryPart : ℂ)))

private theorem normalizedHeckeChar_shift (χ : HeckeCharacter K) :
    (normalizedHeckeChar χ).shift = 0 := by
  rw [normalizedHeckeChar, HeckeCharacter.shift_mul, HeckeCharacter.shift_unitaryPart,
    HeckeCharacter.shift_normPow]
  simp

private theorem normalizedHeckeChar_avgImShift (χ : HeckeCharacter K) :
    heckeAvgImShift (normalizedHeckeChar χ) = 0 :=
  heckeAvgImShift_mul_normPow_neg χ.unitaryPart

private theorem normalizedHeckeChar_mul_normPow (χ : HeckeCharacter K) :
    normalizedHeckeChar χ * HeckeCharacter.normPow K (heckeNormShift χ) = χ := by
  rw [normalizedHeckeChar, heckeNormShift, mul_assoc, ← HeckeCharacter.normPow_add]
  have hsum : -(Complex.I * (heckeAvgImShift χ.unitaryPart : ℂ)) +
      ((χ.shift : ℂ) + Complex.I * (heckeAvgImShift χ.unitaryPart : ℂ)) = (χ.shift : ℂ) := by
    ring
  rw [hsum, χ.unitaryPart_mul_normPow_shift]

private theorem heckeFiniteL_eq_normalized (χ : HeckeCharacter K) (s : ℂ) :
    heckeFiniteL χ s = heckeFiniteL (normalizedHeckeChar χ) (s + heckeNormShift χ) := by
  conv_lhs => rw [← normalizedHeckeChar_mul_normPow χ]
  exact heckeFiniteL_mul_normPow (normalizedHeckeChar χ) (heckeNormShift χ) s

private theorem heckeAvgImShift_normPow_I_mul (t : ℝ) :
    heckeAvgImShift (HeckeCharacter.normPow K (Complex.I * t)) = t := by
  have h1 : HeckeCharacter.normPow K (Complex.I * t) =
      (1 : HeckeCharacter K) * HeckeCharacter.normPow K (Complex.I * t) := (one_mul _).symm
  rw [h1, heckeAvgImShift_def]
  simp_rw [heckeRawIm_mul_normPow_I_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, InfinitePlace.sum_mult_eq, add_div]
  have h0 : (∑ w : InfinitePlace K, (w.mult : ℝ) * heckeRawIm (1 : HeckeCharacter K) w) /
      (Module.finrank ℚ K : ℝ) = 0 := by
    rw [← heckeAvgImShift_def, heckeAvgImShift_one]
  have hfin : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [h0, zero_add, mul_div_cancel_left₀ t hfin]

private theorem normalizedHeckeChar_eq_one_iff (χ : HeckeCharacter K) :
    normalizedHeckeChar χ = 1 ↔ ∃ w : ℂ, χ = HeckeCharacter.normPow K w := by
  constructor
  · intro h1
    refine ⟨heckeNormShift χ, ?_⟩
    have hmul := normalizedHeckeChar_mul_normPow χ
    rw [h1, one_mul] at hmul
    exact hmul.symm
  · rintro ⟨w, rfl⟩
    have h1 : normalizedHeckeChar (HeckeCharacter.normPow K w) *
        HeckeCharacter.normPow K (heckeNormShift (HeckeCharacter.normPow K w)) =
        HeckeCharacter.normPow K w :=
      normalizedHeckeChar_mul_normPow (HeckeCharacter.normPow K w)
    have hshift_eq : (heckeNormShift (HeckeCharacter.normPow K w)).re = w.re := by
      simp [heckeNormShift, HeckeCharacter.shift_normPow]
    have hnorm : normalizedHeckeChar (HeckeCharacter.normPow K w) =
        HeckeCharacter.normPow K (w - heckeNormShift (HeckeCharacter.normPow K w)) := by
      have hmul := congrArg (· * HeckeCharacter.normPow K
        (-(heckeNormShift (HeckeCharacter.normPow K w)))) h1
      simp only [mul_assoc, ← HeckeCharacter.normPow_add, add_neg_cancel,
        HeckeCharacter.normPow_zero, mul_one] at hmul
      simpa [sub_eq_add_neg] using hmul
    set z : ℂ := w - heckeNormShift (HeckeCharacter.normPow K w)
    have hz_re : z.re = 0 := by simp [z, hshift_eq]
    have hz_eq : z = Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [hz_re]
    have havg0 : heckeAvgImShift (HeckeCharacter.normPow K z) = 0 := by
      rw [← hnorm]; exact normalizedHeckeChar_avgImShift _
    have hz_im : z.im = 0 := by
      rw [hz_eq, heckeAvgImShift_normPow_I_mul] at havg0
      exact havg0
    have hz0 : z = 0 := by apply Complex.ext <;> simp [hz_re, hz_im]
    rw [hnorm, hz0, HeckeCharacter.normPow_zero]

private theorem normPow_eq_iff_eq_heckeNormShift {χ : HeckeCharacter K} {w : ℂ}
    (hw : χ = HeckeCharacter.normPow K w) :
    w = heckeNormShift χ := by
  have h1 : normalizedHeckeChar χ = 1 := (normalizedHeckeChar_eq_one_iff χ).mpr ⟨w, hw⟩
  have hmul : HeckeCharacter.normPow K (heckeNormShift χ) = HeckeCharacter.normPow K w := by
    have h := normalizedHeckeChar_mul_normPow χ
    rw [h1, one_mul] at h
    exact h.trans hw
  have hdiff : HeckeCharacter.normPow K (heckeNormShift χ - w) = 1 := by
    rw [sub_eq_add_neg, HeckeCharacter.normPow_add, HeckeCharacter.normPow_neg, hmul,
      mul_inv_cancel]
  have hre : (heckeNormShift χ - w).re = 0 := by
    have hs := congrArg HeckeCharacter.shift hdiff
    rwa [HeckeCharacter.shift_normPow, HeckeCharacter.shift_one] at hs
  set z : ℂ := heckeNormShift χ - w
  have hz_eq : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hre]
  have him : z.im = 0 := by
    have havg := congrArg heckeAvgImShift hdiff
    rw [hz_eq, heckeAvgImShift_normPow_I_mul, heckeAvgImShift_one] at havg
    exact havg
  have hz0 : z = 0 := by apply Complex.ext <;> simp [hre, him]
  exact (sub_eq_zero.mp hz0).symm

/-- For a normalized unitary Hecke character `χ` (`χ.shift = 0`, `heckeAvgImShift χ = 0`),
`heckeFiniteL χ` is the meromorphic normal form of `s ↦ G s / (s - 1)` where `G` is the global
entire continuation from `exists_entire_sub_one_mul_LSeries_normalized`. -/
private theorem heckeFiniteL_eq_div_sub_one_of_normalized
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (_havg : heckeAvgImShift χ = 0)
    {G : ℂ → ℂ} (hG_diff : Differentiable ℂ G)
    (hG_eq : ∀ s : ℂ, 1 < s.re →
      G s = (s - 1) *
        LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s) :
    (∀ s : ℂ, s ≠ 1 → heckeFiniteL χ s = G s / (s - 1)) ∧
      (∀ s : ℂ, 1 < s.re →
        heckeFiniteL χ s =
          LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) s) ∧
      (G 1 = 0 → ∀ s : ℂ, heckeFiniteL χ s = dslope G 1 s) := by
  have hG_an : AnalyticOnNhd ℂ G Set.univ := analyticOnNhd_univ_iff_differentiable.mpr hG_diff
  have hq_mero : Meromorphic (fun s : ℂ ↦ G s / (s - 1)) := fun s ↦
    (hG_an s (mem_univ s)).meromorphicAt.div
      (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hq_an_ne1 : ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (fun z : ℂ ↦ G z / (z - 1)) s := fun s hs ↦
    (hG_an s (mem_univ s)).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs)
  have hq_an_gt : AnalyticOnNhd ℂ (fun z : ℂ ↦ G z / (z - 1)) {s : ℂ | 1 - χ.shift < s.re} := by
    intro s (hs : 1 - χ.shift < s.re)
    exact hq_an_ne1 s (fun h ↦ by rw [h, Complex.one_re, hχ] at hs; linarith)
  have hq_eqOn : Set.EqOn (fun z : ℂ ↦ G z / (z - 1))
      (LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction))
      {s : ℂ | 1 - χ.shift < s.re} := by
    intro s (hs : 1 - χ.shift < s.re)
    rw [hχ, sub_zero] at hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h, Complex.one_re] at hs; linarith
    have hL := hG_eq s hs
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, val_unitaryHeckeWeight] at hL
    dsimp only
    rw [hL, mul_div_cancel_left₀ _ hs1]
  have hne1 : ∀ s : ℂ, s ≠ 1 → heckeFiniteL χ s = G s / (s - 1) := by
    intro s hs
    rw [heckeFiniteL_def]
    exact TauCeti.meromorphicContinuation_apply hq_mero hq_an_gt hq_eqOn (hq_an_ne1 s hs)
  refine ⟨hne1, fun s hs ↦ ?_, fun hG1 s ↦ ?_⟩
  · have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hs; linarith
    rw [hne1 s hs1]
    exact hq_eqOn (by simpa [hχ] using hs)
  · have hdslope_an : AnalyticOnNhd ℂ (dslope G 1) Set.univ := fun z _ ↦
      hG_an.dslope 1 z (mem_univ z)
    have hds_eqOn : Set.EqOn (dslope G 1)
        (LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction))
        {z : ℂ | 1 - χ.shift < z.re} := by
      intro z (hz : 1 - χ.shift < z.re)
      have hz1 : z ≠ 1 := fun h ↦ by rw [h, Complex.one_re, hχ] at hz; linarith
      rw [dslope_of_ne G hz1, slope_def_field, hG1, sub_zero]
      exact hq_eqOn hz
    have hEq : heckeFiniteL χ = dslope G 1 := by
      rw [heckeFiniteL_def]
      exact TauCeti.meromorphicContinuation_eq hdslope_an.meromorphicNFOn hds_eqOn
    exact congrFun hEq s

/-- **Dirichlet series agreement of `heckeFiniteL χ`** on its half-plane of absolute convergence
`Re s > 1 - χ.shift`, for an arbitrary continuous Hecke character `χ`. -/
theorem heckeFiniteL_eq_LSeries (χ : HeckeCharacter K) {s : ℂ} (hs : 1 - χ.shift < s.re) :
    heckeFiniteL χ s =
      LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) s := by
  obtain ⟨G, hG_diff, hG_eq, -, -, -⟩ :=
    exists_entire_sub_one_mul_LSeries_normalized
      (normalizedHeckeChar_shift χ) (normalizedHeckeChar_avgImShift χ)
  have hnorm := heckeFiniteL_eq_div_sub_one_of_normalized
    (normalizedHeckeChar_shift χ) (normalizedHeckeChar_avgImShift χ) hG_diff hG_eq
  rw [heckeFiniteL_eq_normalized]
  have hs' : 1 < (s + heckeNormShift χ).re := by
    simp only [Complex.add_re, heckeNormShift, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    linarith
  rw [hnorm.2.1 _ hs', ← LSeries_heckeMultiplicativeWeight_mul_normPow,
    normalizedHeckeChar_mul_normPow]

/-- **Global entire continuation of `(s - (1 - w₀)) * heckeFiniteL χ s`**: for an arbitrary
continuous Hecke character `χ : HeckeCharacter K`, setting
`w₀ = χ.shift + I * heckeAvgImShift χ.unitaryPart`, there exists an entire function `G : ℂ → ℂ`
such that `heckeFiniteL χ s = G s / (s - (1 - w₀))` for all `s ≠ 1 - w₀`, and `G (1 - w₀) = 0`
whenever `χ` is not a complex norm power `HeckeCharacter.normPow K w`. -/
theorem exists_entire_sub_pole_mul_heckeFiniteL (χ : HeckeCharacter K) :
    ∃ (w₀ : ℂ) (G : ℂ → ℂ), w₀.re = χ.shift ∧ Differentiable ℂ G ∧
      (∀ s : ℂ, s ≠ 1 - w₀ → heckeFiniteL χ s = G s / (s - (1 - w₀))) ∧
      ((∀ w : ℂ, χ ≠ HeckeCharacter.normPow K w) → G (1 - w₀) = 0) ∧
      (∀ w : ℂ, χ = HeckeCharacter.normPow K w → w = w₀) := by
  obtain ⟨G₀, hG₀_diff, hG₀_eq, hG₀_zero, -, -⟩ :=
    exists_entire_sub_one_mul_LSeries_normalized
      (normalizedHeckeChar_shift χ) (normalizedHeckeChar_avgImShift χ)
  have hnorm := heckeFiniteL_eq_div_sub_one_of_normalized
    (normalizedHeckeChar_shift χ) (normalizedHeckeChar_avgImShift χ) hG₀_diff hG₀_eq
  refine ⟨heckeNormShift χ, fun s ↦ G₀ (s + heckeNormShift χ),
    by simp [heckeNormShift], hG₀_diff.comp (differentiable_id.add (differentiable_const _)),
    fun s hs ↦ ?_, fun hnt ↦ ?_, fun w hw ↦ normPow_eq_iff_eq_heckeNormShift hw⟩
  · rw [heckeFiniteL_eq_normalized]
    have hne1 : s + heckeNormShift χ ≠ 1 := fun h ↦ hs (by linear_combination h)
    rw [hnorm.1 _ hne1]
    congr 1; ring
  · dsimp only
    have hadd : (1 - heckeNormShift χ) + heckeNormShift χ = 1 := by ring
    rw [hadd]
    refine hG₀_zero fun h1 ↦ ?_
    obtain ⟨w, hw⟩ := (normalizedHeckeChar_eq_one_iff χ).mp h1
    exact hnt w hw

/-- **Entireness of `heckeFiniteL χ`** whenever `χ` is not a complex norm power
`HeckeCharacter.normPow K w`. -/
theorem differentiable_heckeFiniteL {χ : HeckeCharacter K}
    (hnt : ∀ w : ℂ, χ ≠ HeckeCharacter.normPow K w) :
    Differentiable ℂ (heckeFiniteL χ) := by
  obtain ⟨G₀, hG₀_diff, hG₀_eq, hG₀_zero, -, -⟩ :=
    exists_entire_sub_one_mul_LSeries_normalized
      (normalizedHeckeChar_shift χ) (normalizedHeckeChar_avgImShift χ)
  have hnorm := heckeFiniteL_eq_div_sub_one_of_normalized
    (normalizedHeckeChar_shift χ) (normalizedHeckeChar_avgImShift χ) hG₀_diff hG₀_eq
  have hχ₀_ne : normalizedHeckeChar χ ≠ 1 := fun h1 ↦ by
    obtain ⟨w, hw⟩ := (normalizedHeckeChar_eq_one_iff χ).mp h1
    exact hnt w hw
  have hEq : heckeFiniteL χ = fun s ↦ dslope G₀ 1 (s + heckeNormShift χ) :=
    funext fun s ↦ (heckeFiniteL_eq_normalized χ s).trans (hnorm.2.2 (hG₀_zero hχ₀_ne) _)
  rw [hEq]
  have hdslope_diff : Differentiable ℂ (dslope G₀ 1) := fun z ↦
    ((analyticOnNhd_univ_iff_differentiable.mpr hG₀_diff).dslope 1 z (mem_univ z)).differentiableAt
  exact hdslope_diff.comp (differentiable_id.add (differentiable_const _))

/-- For every continuous Hecke character `χ`, `heckeFiniteL χ` is analytic at every `s : ℂ`
that is not the pole `1 - w` of a complex norm power `χ = HeckeCharacter.normPow K w`. -/
theorem analyticAt_heckeFiniteL_of_ne (χ : HeckeCharacter K) {s : ℂ}
    (hs : ∀ w : ℂ, χ = HeckeCharacter.normPow K w → s ≠ 1 - w) :
    AnalyticAt ℂ (heckeFiniteL χ) s := by
  by_cases hpow : ∃ w : ℂ, χ = HeckeCharacter.normPow K w
  · obtain ⟨w, hw⟩ := hpow
    obtain ⟨w₀, G, -, hG_diff, hG_eq, -, hw_eq⟩ := exists_entire_sub_pole_mul_heckeFiniteL χ
    have hww₀ : w = w₀ := hw_eq w hw
    have hs_ne : s ≠ 1 - w₀ := hww₀ ▸ hs w hw
    have hAn : AnalyticAt ℂ (fun z : ℂ ↦ G z / (z - (1 - w₀))) s :=
      (analyticOnNhd_univ_iff_differentiable.mpr hG_diff s (mem_univ s)).div
        (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs_ne)
    refine hAn.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hs_ne] with z hz
    exact (hG_eq z hz).symm
  · push Not at hpow
    exact analyticOnNhd_univ_iff_differentiable.mpr
      (differentiable_heckeFiniteL hpow) s (mem_univ s)

/-! ### Dirichlet series, Euler product, uniform convergence, and nonvanishing on `heckeFiniteL` -/

/-- For `Re s > 1 - χ.shift`, `heckeFiniteL χ s` equals the absolutely convergent ideal-indexed
Dirichlet series `∑' I : (Ideal (𝓞 K))⁰, χ(I) / N(I) ^ s`. -/
theorem heckeFiniteL_eq_tsum (χ : HeckeCharacter K) {s : ℂ} (hs : 1 - χ.shift < s.re) :
    heckeFiniteL χ s =
      ∑' I : (Ideal (𝓞 K))⁰,
        heckeMultiplicativeWeight χ (I : Ideal (𝓞 K)) /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s := by
  rw [heckeFiniteL_eq_LSeries χ hs]
  exact LSeries_heckeMultiplicativeWeight_eq_tsum χ hs

/-- For `Re s > 1 - χ.shift`, the Euler product over height-one primes converges unconditionally
to `heckeFiniteL χ s`. -/
theorem hasProd_eulerFactor_heckeFiniteL (χ : HeckeCharacter K) {s : ℂ}
    (hs : 1 - χ.shift < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      (1 - heckeMultiplicativeWeight χ v.asIdeal / (v.asIdeal.absNorm : ℂ) ^ s)⁻¹)
      (heckeFiniteL χ s) := by
  rw [heckeFiniteL_eq_LSeries χ hs]
  exact hasProd_eulerFactor_heckeMultiplicativeWeight χ hs

/-- For `Re s > 1 - χ.shift`, `heckeFiniteL χ s` equals the Euler product
`∏' v, (1 - χ(v) N(v) ^ (-s))⁻¹`. -/
theorem tprod_eulerFactor_heckeFiniteL (χ : HeckeCharacter K) {s : ℂ}
    (hs : 1 - χ.shift < s.re) :
    ∏' v : HeightOneSpectrum (𝓞 K),
      (1 - heckeMultiplicativeWeight χ v.asIdeal / (v.asIdeal.absNorm : ℂ) ^ s)⁻¹ =
      heckeFiniteL χ s :=
  (hasProd_eulerFactor_heckeFiniteL χ hs).tprod_eq

/-- **Uniform convergence of the Dirichlet series of `heckeFiniteL χ`** on every closed right
half-plane `{s : ℂ | 1 - χ.shift + ε ≤ s.re}` (`ε > 0`). -/
theorem tendstoUniformlyOn_dirichletSeries_heckeFiniteL (χ : HeckeCharacter K)
    {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn
      (fun (S : Finset (Ideal (𝓞 K))⁰) (s : ℂ) ↦
        ∑ I ∈ S, heckeMultiplicativeWeight χ (I : Ideal (𝓞 K)) /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)
      (heckeFiniteL χ) Filter.atTop {s : ℂ | 1 - χ.shift + ε ≤ s.re} := by
  refine (tendstoUniformlyOn_dirichletSeries_heckeMultiplicativeWeight χ hε).congr_right fun s hs ↦
    (heckeFiniteL_eq_LSeries χ (by linarith [hs.out])).symm

/-- **Uniform convergence of the Euler product of `heckeFiniteL χ`** on every closed right
half-plane `{s : ℂ | 1 - χ.shift + ε ≤ s.re}` (`ε > 0`). -/
theorem tendstoUniformlyOn_eulerProduct_heckeFiniteL (χ : HeckeCharacter K)
    {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn
      (fun (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) ↦
        ∏ v ∈ S, (1 - heckeMultiplicativeWeight χ v.asIdeal / (v.asIdeal.absNorm : ℂ) ^ s)⁻¹)
      (heckeFiniteL χ) Filter.atTop {s : ℂ | 1 - χ.shift + ε ≤ s.re} := by
  refine (tendstoUniformlyOn_eulerProduct_heckeMultiplicativeWeight χ hε).congr_right fun s hs ↦
    (heckeFiniteL_eq_LSeries χ (by linarith [hs.out])).symm

/-- **Uniform boundedness of `heckeFiniteL χ`** on `{s : ℂ | 1 - χ.shift + ε ≤ s.re}` (`ε > 0`). -/
theorem norm_heckeFiniteL_le_of_le_re (χ : HeckeCharacter K) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1 - χ.shift + ε ≤ s.re) :
    ‖heckeFiniteL χ s‖ ≤
      ∑' I : (Ideal (𝓞 K))⁰, ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (1 + ε))⁻¹ := by
  rw [heckeFiniteL_eq_LSeries χ (by linarith)]
  simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
    norm_LSeries_heckeMultiplicativeWeight_le χ hε hs

/-- `heckeFiniteL χ` does not vanish on its half-plane of absolute convergence
`Re s > 1 - χ.shift`. -/
theorem heckeFiniteL_ne_zero_of_lt_re (χ : HeckeCharacter K) {s : ℂ} (hs : 1 - χ.shift < s.re) :
    heckeFiniteL χ s ≠ 0 := by
  rw [heckeFiniteL_eq_LSeries χ hs]
  exact LSeries_heckeMultiplicativeWeight_ne_zero χ hs

/-- **Boundary nonvanishing of `heckeFiniteL χ`**: if `χ` is not a complex norm power
`HeckeCharacter.normPow K w`, then `heckeFiniteL χ s ≠ 0` on the closed half-plane
`Re s ≥ 1 - χ.shift`. -/
theorem heckeFiniteL_ne_zero_of_le_re {χ : HeckeCharacter K}
    (hnt : ∀ w : ℂ, χ ≠ HeckeCharacter.normPow K w)
    {s : ℂ} (hs : 1 - χ.shift ≤ s.re) :
    heckeFiniteL χ s ≠ 0 := by
  have hu_nt : ∀ t : ℝ, χ.unitaryPart ≠ HeckeCharacter.normPow K (Complex.I * t) := by
    intro t hEq
    refine hnt (Complex.I * (t : ℂ) + (χ.shift : ℂ)) ?_
    have hfac := χ.unitaryPart_mul_normPow_shift
    rw [hEq, ← HeckeCharacter.normPow_add] at hfac
    exact hfac.symm
  have hf_an : AnalyticOnNhd ℂ (heckeFiniteL χ.unitaryPart) {z : ℂ | 0 < z.re} := by
    have hnt_u : ∀ w : ℂ, χ.unitaryPart ≠ HeckeCharacter.normPow K w := by
      intro w hEq
      refine hnt (w + (χ.shift : ℂ)) ?_
      have hfac := χ.unitaryPart_mul_normPow_shift
      rw [hEq, ← HeckeCharacter.normPow_add] at hfac
      exact hfac.symm
    exact (analyticOnNhd_univ_iff_differentiable.mpr (differentiable_heckeFiniteL hnt_u)).mono
      (subset_univ _)
  have hf_eq : Set.EqOn (heckeFiniteL χ.unitaryPart)
      (LSeries (normCoeff K
        (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart).toIdealArithmeticFunction))
      {z : ℂ | 1 < z.re} := by
    intro z hz
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, val_unitaryHeckeWeight]
    exact heckeFiniteL_eq_LSeries χ.unitaryPart
      (by simpa [HeckeCharacter.shift_unitaryPart] using hz)
  rw [heckeFiniteL_eq_unitaryPart]
  exact unitaryHeckeLFunction_ne_zero_of_one_le_re χ.shift_unitaryPart hu_nt hf_an hf_eq
    (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)

end GlobalContinuationAndDirichlet

/-! ### Phragmén–Lindelöf convexity and polynomial growth bounds -/

section ConvexityBounds

variable {K : Type*} [Field K] [NumberField K]

/-- Elementary ratio bound: for `δ > 0` and `z : ℂ` with `-δ ≤ z.re`,
`‖(z - 1) / (z + (2 + 2 * δ))‖ ≤ 1`. -/
private theorem norm_sub_one_div_add_le_one {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : -δ ≤ z.re) :
    ‖(z - 1) / (z + ((2 + 2 * δ : ℝ) : ℂ))‖ ≤ 1 := by
  have hden_re : 0 < (z + ((2 + 2 * δ : ℝ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hden_ne : z + ((2 + 2 * δ : ℝ) : ℂ) ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hden_re; linarith
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden_ne)]
  have hsq : ‖z - 1‖ ^ 2 ≤ ‖z + ((2 + 2 * δ : ℝ) : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith
  nlinarith [norm_nonneg (z - 1), norm_nonneg (z + ((2 + 2 * δ : ℝ) : ℂ))]

/-- Elementary inverse bound: for `δ > 0` and `z : ℂ` with `-δ ≤ z.re`,
`‖(z + (2 + 2 * δ))⁻¹‖ ≤ 1`. -/
private theorem norm_inv_add_le_one {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : -δ ≤ z.re) :
    ‖(z + ((2 + 2 * δ : ℝ) : ℂ))⁻¹‖ ≤ 1 := by
  have hre : 1 ≤ (z + ((2 + 2 * δ : ℝ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hnorm : 1 ≤ ‖z + ((2 + 2 * δ : ℝ) : ℂ)‖ := hre.trans (Complex.re_le_norm _)
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hnorm

/-- Shift bound on `1 + |t + t₀|`: for any `t, t₀ : ℝ`,
`1 + |t + t₀| ≤ (1 + |t₀|) * (1 + |t|)`. -/
private theorem one_add_abs_add_le (t t₀ : ℝ) :
    1 + |t + t₀| ≤ (1 + |t₀|) * (1 + |t|) := by
  have htri : |t + t₀| ≤ |t| + |t₀| := abs_add_le t t₀
  nlinarith [abs_nonneg t, abs_nonneg t₀]

/-- **Sharp damped convexity bound for a normalized unitary Hecke character** (`χ.shift = 0`,
`heckeAvgImShift χ = 0`): for every `δ > 0`, the damped function
`s ↦ ((s - 1) / (s + 2 + 2 * δ)) * heckeFiniteL χ s` (extended holomorphically across `s = 1`)
satisfies on `-δ ≤ Re s ≤ 1 + δ` the sharp convexity bound with exponent
`[K : ℚ] * (1 - Re s) / 2 + [K : ℚ] * δ / 2`. -/
private theorem exists_damped_convexity_normalized
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc (-δ) (1 + δ) → s ≠ 1 →
      ‖(s - 1) / (s + ((2 + 2 * δ : ℝ) : ℂ)) * heckeFiniteL χ s‖ ≤
        C * (1 + |s.im|) ^ ((Module.finrank ℚ K : ℝ) * (1 - s.re) / 2 +
          (Module.finrank ℚ K : ℝ) * δ / 2) := by
  obtain ⟨G, hG_diff, hG_eq, -, hG_strip, hG_left⟩ :=
    exists_entire_sub_one_mul_LSeries_normalized hχ havg
  have hnorm := heckeFiniteL_eq_div_sub_one_of_normalized hχ havg hG_diff hG_eq
  let H : ℂ → ℂ := fun w ↦ G w / (w + ((2 + 2 * δ : ℝ) : ℂ))
  have hH_eq : ∀ w : ℂ, w ≠ 1 →
      H w = (w - 1) / (w + ((2 + 2 * δ : ℝ) : ℂ)) * heckeFiniteL χ w := by
    intro w hw1
    rw [hnorm.1 w hw1]
    have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    dsimp only [H]
    field_simp [hw1']
  have hab : -δ < 1 + δ := by linarith
  have hHd : DiffContOnCl ℂ H (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ)) := by
    have hcl_sub : closure (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ)) ⊆
        {w : ℂ | -(1 + 2 * δ) < w.re} := by
      intro w hw
      have hw' : w.re ∈ Set.Icc (-δ) (1 + δ) := by
        have hsub : Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ) ⊆ Complex.re ⁻¹' Set.Icc (-δ) (1 + δ) :=
          fun z hz ↦ Set.Ioo_subset_Icc_self hz
        exact (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr hsub hw
      change -(1 + 2 * δ) < w.re
      linarith [hw'.1]
    have hdiff_on : DifferentiableOn ℂ H {w : ℂ | -(1 + 2 * δ) < w.re} := by
      intro w (hw : -(1 + 2 * δ) < w.re)
      have hne : w + ((2 + 2 * δ : ℝ) : ℂ) ≠ 0 := by
        intro h0
        have hre : (w + ((2 + 2 * δ : ℝ) : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
        simp only [Complex.add_re, Complex.ofReal_re] at hre
        linarith
      exact ((hG_diff w).div ((differentiableAt_id).add (differentiableAt_const _))
        hne).differentiableWithinAt
    exact ⟨hdiff_on.mono (fun w hw ↦ hcl_sub (subset_closure hw)),
      (hdiff_on.continuousOn).mono hcl_sub⟩
  have hHg : ∃ A B : ℝ, H =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ))]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    obtain ⟨B, -, hGB⟩ := hG_strip (-δ) (1 + δ) hab
    obtain ⟨D, hD⟩ := hGB.bound
    refine ⟨2, B, Asymptotics.IsBigO.of_bound D ?_⟩
    filter_upwards [hD,
      (eventually_mem_principal (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ))).filter_mono
        inf_le_right] with w hw hstrip
    dsimp only [H]
    rw [div_eq_mul_inv, norm_mul]
    calc ‖G w‖ * ‖(w + ((2 + 2 * δ : ℝ) : ℂ))⁻¹‖
        ≤ ‖G w‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_inv_add_le_one hδ hstrip.1.le) (norm_nonneg _)
      _ = ‖G w‖ := mul_one _
      _ ≤ D * ‖Real.exp (B * ‖w‖ ^ (2 : ℝ))‖ := hw
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := hG_left δ hδ
  obtain ⟨Cγ, hCγ_pos, hCγ⟩ :=
    exists_norm_heckeGammaFactor_ratio_le (heckeRealParity χ) (heckeComplexFreq χ)
      (heckeImagExp χ) hδ
  have ha : ∀ t : ℝ, ‖H (((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (M₁ * Cγ) * (1 + |t|) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 + δ)) := by
    intro t
    set s : ℂ := ((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = -δ := by simp [s]
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h, Complex.one_re] at hs_re; linarith
    have hH_fac : H s = ((s - 1) / (s + ((2 + 2 * δ : ℝ) : ℂ))) * (G s / (s - 1)) := by
      dsimp only [H]; field_simp [hs1]
    rw [hH_fac, norm_mul]
    have h1 := norm_sub_one_div_add_le_one hδ (le_of_eq hs_re.symm)
    have h2 := (hM₁ t).trans (mul_le_mul_of_nonneg_left (hCγ t) hM₁_pos.le)
    calc ‖(s - 1) / (s + ((2 + 2 * δ : ℝ) : ℂ))‖ * ‖G s / (s - 1)‖
        ≤ 1 * (M₁ * (Cγ * (1 + |t|) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 + δ)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = (M₁ * Cγ) * (1 + |t|) ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 + δ)) := by ring
  set M₂ : ℝ := ∑' I : (Ideal (𝓞 K))⁰, ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (1 + δ))⁻¹
  have hM₂_nonneg : 0 ≤ M₂ :=
    tsum_nonneg fun _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hb : ∀ t : ℝ, ‖H (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₂ * (1 + |t|) ^ (0 : ℝ) := by
    intro t
    set s : ℂ := ((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = 1 + δ := by simp [s]
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hs_re; linarith
    rw [hH_eq s hs1, norm_mul, Real.rpow_zero, mul_one]
    have h1 : ‖(s - 1) / (s + ((2 + 2 * δ : ℝ) : ℂ))‖ ≤ 1 :=
      norm_sub_one_div_add_le_one hδ (by linarith)
    have h2 : ‖heckeFiniteL χ s‖ ≤ M₂ :=
      norm_heckeFiniteL_le_of_le_re χ hδ (by rw [hs_re, hχ, sub_zero])
    calc ‖(s - 1) / (s + ((2 + 2 * δ : ℝ) : ℂ))‖ * ‖heckeFiniteL χ s‖
        ≤ 1 * M₂ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = M₂ := one_mul M₂
  have hα : 0 ≤ (Module.finrank ℚ K : ℝ) * (1 / 2 + δ) := by positivity
  obtain ⟨C, hC_pos, hC⟩ := norm_le_convexity_of_isBigO_exp_rpow hab hα le_rfl
    (mul_nonneg hM₁_pos.le hCγ_pos.le) hM₂_nonneg hHd hHg ha hb
  refine ⟨C, hC_pos, fun s hs hs1 ↦ ?_⟩
  rw [← hH_eq s hs1]
  have hbd := hC s hs
  have hexp : (1 - (s.re - -δ) / (1 + δ - -δ)) * ((Module.finrank ℚ K : ℝ) * (1 / 2 + δ)) +
      (s.re - -δ) / (1 + δ - -δ) * 0 =
      (Module.finrank ℚ K : ℝ) * (1 - s.re) / 2 + (Module.finrank ℚ K : ℝ) * δ / 2 := by
    have hden : (1 + δ - -δ : ℝ) ≠ 0 := by linarith
    field_simp [hden]
    ring
  rwa [hexp] at hbd

/-- **Sharp convexity bound over the shifted critical strip `-χ.shift ≤ Re s ≤ 1 - χ.shift` away
from any pole** for an arbitrary continuous Hecke character `χ : HeckeCharacter K`:
for every `ε > 0` and every pole-exclusion radius `r > 0`, there exists `C > 0` such that
`‖heckeFiniteL χ s‖ ≤ C * (1 + |s.im|) ^ ([K : ℚ] * (1 - (s.re + χ.shift)) / 2 + ε)`
for all `s` in the closed shifted critical strip at distance `≥ r` from any pole `1 - w`
(when `χ = HeckeCharacter.normPow K w`). -/
theorem exists_norm_heckeFiniteL_le_convexity_of_dist_pole (χ : HeckeCharacter K)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ C > 0, ∀ s : ℂ, -χ.shift ≤ s.re → s.re ≤ 1 - χ.shift →
      (∀ w : ℂ, χ = HeckeCharacter.normPow K w → r ≤ ‖s - (1 - w)‖) →
      ‖heckeFiniteL χ s‖ ≤
        C * (1 + |s.im|) ^ ((Module.finrank ℚ K : ℝ) * (1 - (s.re + χ.shift)) / 2 + ε) := by
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  set δ : ℝ := 2 * ε / n
  have hδ : 0 < δ := by positivity
  have hnd : n * δ / 2 = ε := by dsimp only [δ]; field_simp [hn_pos.ne']
  set χ₀ := normalizedHeckeChar χ
  set t₀ : ℝ := heckeAvgImShift χ.unitaryPart
  have hχ₀_shift : χ₀.shift = 0 := normalizedHeckeChar_shift χ
  have hχ₀_avg : heckeAvgImShift χ₀ = 0 := normalizedHeckeChar_avgImShift χ
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_damped_convexity_normalized hχ₀_shift hχ₀_avg hδ
  have hshift_re (s : ℂ) : (s + heckeNormShift χ).re = s.re + χ.shift := by
    simp [heckeNormShift]
  have hshift_im (s : ℂ) : (s + heckeNormShift χ).im = s.im + t₀ := by
    simp [heckeNormShift, t₀]
  by_cases hpow : ∃ w : ℂ, χ = HeckeCharacter.normPow K w
  · obtain ⟨w, hw⟩ := hpow
    have hww₀ : w = heckeNormShift χ := normPow_eq_iff_eq_heckeNormShift hw
    set K_pole : ℝ := 1 + (3 + 2 * δ) / r
    set K_im : ℝ := (1 + |t₀|) ^ (n / 2 + ε)
    have hK_pole_pos : 0 < K_pole := by positivity
    have hK_im_pos : 0 < K_im := by positivity
    refine ⟨C₀ * K_pole * K_im, by positivity, fun s hs_lo hs_hi hdist ↦ ?_⟩
    set z : ℂ := s + heckeNormShift χ
    have hz_re : z.re = s.re + χ.shift := hshift_re s
    have hz_im : z.im = s.im + t₀ := hshift_im s
    have hz_mem : z.re ∈ Set.Icc (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
    have hz_dist : r ≤ ‖z - 1‖ := by
      have hsub : z - 1 = s - (1 - w) := by dsimp only [z]; rw [hww₀]; ring
      rw [hsub]
      exact hdist w hw
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at hz_dist; linarith
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hden_ne : z + ((2 + 2 * δ : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hre : (z + ((2 + 2 * δ : ℝ) : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      linarith [hz_mem.1]
    have hfac : heckeFiniteL χ s =
        ((z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1)) *
          ((z - 1) / (z + ((2 + 2 * δ : ℝ) : ℂ)) * heckeFiniteL χ₀ z) := by
      rw [heckeFiniteL_eq_normalized]
      change heckeFiniteL χ₀ z = _
      rw [← mul_assoc, div_mul_div_cancel₀ hz1', div_self hden_ne, one_mul]
    have hratio : ‖(z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1)‖ ≤ K_pole := by
      have hsplit : (z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1) =
          1 + ((3 + 2 * δ : ℝ) : ℂ) / (z - 1) := by
        field_simp [hz1']; push_cast; ring
      rw [hsplit]
      calc ‖(1 : ℂ) + ((3 + 2 * δ : ℝ) : ℂ) / (z - 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖((3 + 2 * δ : ℝ) : ℂ) / (z - 1)‖ := norm_add_le _ _
        _ = 1 + (3 + 2 * δ) / ‖z - 1‖ := by
            rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ 1 + (3 + 2 * δ) / r :=
            add_le_add_right (div_le_div_of_nonneg_left (by positivity) hr hz_dist) 1
    have hexp_nonneg : 0 ≤ n * (1 - z.re) / 2 + ε := by
      have : 0 ≤ 1 - z.re := by linarith
      positivity
    have hexp_le : n * (1 - z.re) / 2 + ε ≤ n / 2 + ε := by
      have : 0 ≤ z.re := by linarith
      nlinarith
    have him_bd : (1 + |z.im|) ^ (n * (1 - z.re) / 2 + ε) ≤
        K_im * (1 + |s.im|) ^ (n * (1 - z.re) / 2 + ε) := by
      rw [hz_im]
      calc (1 + |s.im + t₀|) ^ (n * (1 - z.re) / 2 + ε)
          ≤ ((1 + |t₀|) * (1 + |s.im|)) ^ (n * (1 - z.re) / 2 + ε) :=
            Real.rpow_le_rpow (by positivity) (one_add_abs_add_le s.im t₀) hexp_nonneg
        _ = (1 + |t₀|) ^ (n * (1 - z.re) / 2 + ε) *
              (1 + |s.im|) ^ (n * (1 - z.re) / 2 + ε) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ K_im * (1 + |s.im|) ^ (n * (1 - z.re) / 2 + ε) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t₀]) hexp_le)
              (Real.rpow_nonneg (by positivity) _)
    rw [hfac, norm_mul]
    have hbd := hC₀ z hz_mem hz1
    rw [hnd] at hbd
    calc ‖(z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1)‖ *
          ‖(z - 1) / (z + ((2 + 2 * δ : ℝ) : ℂ)) * heckeFiniteL χ₀ z‖
        ≤ K_pole * (C₀ * (1 + |z.im|) ^ (n * (1 - z.re) / 2 + ε)) :=
          mul_le_mul hratio hbd (norm_nonneg _) hK_pole_pos.le
      _ ≤ K_pole * (C₀ * (K_im * (1 + |s.im|) ^ (n * (1 - z.re) / 2 + ε))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left him_bd hC₀_pos.le) hK_pole_pos.le
      _ = (C₀ * K_pole * K_im) * (1 + |s.im|) ^ (n * (1 - (s.re + χ.shift)) / 2 + ε) := by
          rw [hz_re]; ring
  · -- Pole-free case: `heckeFiniteL χ₀` is entire; apply `norm_le_convexity_of_isBigO_exp_rpow`
    -- directly to `heckeFiniteL χ₀` on `[-δ, 1 + δ]`.
    push Not at hpow
    have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ by
      obtain ⟨w, hw⟩ := (normalizedHeckeChar_eq_one_iff χ).mp h1
      exact hpow w hw
    obtain ⟨G, hG_diff, hG_eq, hG_zero, hG_strip, hG_left⟩ :=
      exists_entire_sub_one_mul_LSeries_normalized hχ₀_shift hχ₀_avg
    have hnorm := heckeFiniteL_eq_div_sub_one_of_normalized hχ₀_shift hχ₀_avg hG_diff hG_eq
    have hL₀_eq : heckeFiniteL χ₀ = dslope G 1 := funext (hnorm.2.2 (hG_zero hχ₀_ne))
    have hL₀_diff : Differentiable ℂ (heckeFiniteL χ₀) := by
      rw [hL₀_eq]
      exact fun z ↦ ((analyticOnNhd_univ_iff_differentiable.mpr hG_diff).dslope 1 z
        (mem_univ z)).differentiableAt
    have hab : -δ < 1 + δ := by linarith
    have hL₀_strip : ∃ A B : ℝ, heckeFiniteL χ₀ =O[Bornology.cobounded ℂ ⊓
        𝓟 (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ))] (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
      obtain ⟨B, hB_pos, hGB⟩ := hG_strip (-δ) (1 + δ) hab
      obtain ⟨D, hD⟩ := hGB.bound
      have hmem2 : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, (2 : ℝ) ≤ ‖w‖ :=
        eventually_cobounded_le_norm 2
      refine ⟨2, B, Asymptotics.IsBigO.of_bound D ?_⟩
      filter_upwards [hD, hmem2.filter_mono inf_le_left] with w hw hw2
      have hw1_ge : 1 ≤ ‖w - 1‖ := by
        have htri : ‖w‖ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := by
          simpa using norm_add_le (w - 1) (1 : ℂ)
        rw [norm_one] at htri
        linarith
      have hw1 : w ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at hw1_ge; linarith
      rw [hnorm.1 w hw1, norm_div]
      calc ‖G w‖ / ‖w - 1‖
          ≤ ‖G w‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hw1_ge
        _ = ‖G w‖ := div_one _
        _ ≤ D * ‖Real.exp (B * ‖w‖ ^ (2 : ℝ))‖ := hw
    obtain ⟨M₁, hM₁_pos, hM₁⟩ := hG_left δ hδ
    obtain ⟨Cγ, hCγ_pos, hCγ⟩ :=
      exists_norm_heckeGammaFactor_ratio_le (heckeRealParity χ₀) (heckeComplexFreq χ₀)
        (heckeImagExp χ₀) hδ
    have ha : ∀ t : ℝ, ‖heckeFiniteL χ₀ (((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (M₁ * Cγ) * (1 + |t|) ^ (n * (1 / 2 + δ)) := by
      intro t
      set z : ℂ := ((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hz1 : z ≠ 1 := fun h ↦ by
        have hre : z.re = -δ := by simp [z]
        rw [h, Complex.one_re] at hre; linarith
      rw [hnorm.1 z hz1]
      calc ‖G z / (z - 1)‖
          ≤ M₁ * ‖heckeGammaFactor (heckeRealParity χ₀) (-heckeComplexFreq χ₀)
              (-heckeImagExp χ₀) (((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I) *
            (heckeGammaFactor (heckeRealParity χ₀) (heckeComplexFreq χ₀)
              (heckeImagExp χ₀) z)⁻¹‖ := hM₁ t
        _ ≤ M₁ * (Cγ * (1 + |t|) ^ (n * (1 / 2 + δ))) :=
            mul_le_mul_of_nonneg_left (hCγ t) hM₁_pos.le
        _ = (M₁ * Cγ) * (1 + |t|) ^ (n * (1 / 2 + δ)) := by ring
    set M₂ : ℝ := ∑' I : (Ideal (𝓞 K))⁰, ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (1 + δ))⁻¹
    have hM₂_nonneg : 0 ≤ M₂ :=
      tsum_nonneg fun _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hb : ∀ t : ℝ, ‖heckeFiniteL χ₀ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M₂ * (1 + |t|) ^ (0 : ℝ) := by
      intro t
      rw [Real.rpow_zero, mul_one]
      exact norm_heckeFiniteL_le_of_le_re χ₀ hδ (by simp [hχ₀_shift])
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := norm_le_convexity_of_isBigO_exp_rpow hab (by positivity) le_rfl
      (mul_nonneg hM₁_pos.le hCγ_pos.le) hM₂_nonneg hL₀_diff.diffContOnCl hL₀_strip ha hb
    set K_im : ℝ := (1 + |t₀|) ^ (n / 2 + ε)
    refine ⟨C₁ * K_im, by positivity, fun s hs_lo hs_hi _ ↦ ?_⟩
    set z : ℂ := s + heckeNormShift χ
    have hz_re : z.re = s.re + χ.shift := hshift_re s
    have hz_im : z.im = s.im + t₀ := hshift_im s
    have hz_mem : z.re ∈ Set.Icc (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
    have hbd := hC₁ z hz_mem
    have hexp : (1 - (z.re - -δ) / (1 + δ - -δ)) * (n * (1 / 2 + δ)) +
        (z.re - -δ) / (1 + δ - -δ) * 0 = n * (1 - z.re) / 2 + ε := by
      have hden : (1 + δ - -δ : ℝ) ≠ 0 := by linarith
      rw [← hnd]
      field_simp [hden]
      ring
    rw [hexp] at hbd
    have hexp_nonneg : 0 ≤ n * (1 - z.re) / 2 + ε := by
      have : 0 ≤ 1 - z.re := by linarith
      positivity
    have hexp_le : n * (1 - z.re) / 2 + ε ≤ n / 2 + ε := by
      have : 0 ≤ z.re := by linarith
      nlinarith
    have him_bd : (1 + |z.im|) ^ (n * (1 - z.re) / 2 + ε) ≤
        K_im * (1 + |s.im|) ^ (n * (1 - z.re) / 2 + ε) := by
      rw [hz_im]
      calc (1 + |s.im + t₀|) ^ (n * (1 - z.re) / 2 + ε)
          ≤ ((1 + |t₀|) * (1 + |s.im|)) ^ (n * (1 - z.re) / 2 + ε) :=
            Real.rpow_le_rpow (by positivity) (one_add_abs_add_le s.im t₀) hexp_nonneg
        _ = (1 + |t₀|) ^ (n * (1 - z.re) / 2 + ε) *
              (1 + |s.im|) ^ (n * (1 - z.re) / 2 + ε) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ K_im * (1 + |s.im|) ^ (n * (1 - z.re) / 2 + ε) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t₀]) hexp_le)
              (Real.rpow_nonneg (by positivity) _)
    rw [heckeFiniteL_eq_normalized]
    calc ‖heckeFiniteL χ₀ z‖
        ≤ C₁ * (1 + |z.im|) ^ (n * (1 - z.re) / 2 + ε) := hbd
      _ ≤ C₁ * (K_im * (1 + |s.im|) ^ (n * (1 - z.re) / 2 + ε)) :=
          mul_le_mul_of_nonneg_left him_bd hC₁_pos.le
      _ = (C₁ * K_im) * (1 + |s.im|) ^ (n * (1 - (s.re + χ.shift)) / 2 + ε) := by
          rw [hz_re]; ring

/-- **Sharp convexity bound over the full closed shifted critical strip
`-χ.shift ≤ Re s ≤ 1 - χ.shift`** whenever `χ` is not a complex norm power
`HeckeCharacter.normPow K w`. -/
theorem exists_norm_heckeFiniteL_le_convexity_of_ne_normPow {χ : HeckeCharacter K}
    (hnt : ∀ w : ℂ, χ ≠ HeckeCharacter.normPow K w) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ, -χ.shift ≤ s.re → s.re ≤ 1 - χ.shift →
      ‖heckeFiniteL χ s‖ ≤
        C * (1 + |s.im|) ^ ((Module.finrank ℚ K : ℝ) * (1 - (s.re + χ.shift)) / 2 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_heckeFiniteL_le_convexity_of_dist_pole χ hε one_pos
  exact ⟨C, hC_pos, fun s hlo hhi ↦ hC s hlo hhi fun w hw ↦ (hnt w hw).elim⟩

/-- **Sharp critical-line convexity bound for an arbitrary continuous Hecke character** `χ`:
for every `ε > 0`, on the shifted critical line `Re s = 1 / 2 - χ.shift`,
`‖heckeFiniteL χ ((1 / 2 - χ.shift) + t * I)‖ ≤ C * (1 + |t|) ^ ([K : ℚ] / 4 + ε)`. -/
theorem exists_norm_heckeFiniteL_shifted_criticalLine_le_convexity (χ : HeckeCharacter K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ,
      ‖heckeFiniteL χ (((1 / 2 - χ.shift : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ ((Module.finrank ℚ K : ℝ) / 4 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_heckeFiniteL_le_convexity_of_dist_pole χ hε (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨C, hC_pos, fun t ↦ ?_⟩
  set s : ℂ := ((1 / 2 - χ.shift : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 - χ.shift := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hdist : ∀ w : ℂ, χ = HeckeCharacter.normPow K w → (1 / 2 : ℝ) ≤ ‖s - (1 - w)‖ := by
    intro w hw
    have hw_re : w.re = χ.shift := by
      have hs := congrArg HeckeCharacter.shift hw
      rw [HeckeCharacter.shift_normPow] at hs
      exact hs.symm
    have hre : ((1 - w) - s).re = 1 / 2 := by
      simp only [Complex.sub_re, Complex.one_re, hw_re, hs_re]
      ring
    calc (1 / 2 : ℝ) = ((1 - w) - s).re := hre.symm
      _ ≤ ‖(1 - w) - s‖ := Complex.re_le_norm _
      _ = ‖s - (1 - w)‖ := norm_sub_rev _ _
  have hbd := hC s (by linarith) (by linarith) hdist
  have hexp : (Module.finrank ℚ K : ℝ) * (1 - (s.re + χ.shift)) / 2 + ε =
      (Module.finrank ℚ K : ℝ) / 4 + ε := by
    rw [hs_re]; ring
  rwa [hs_im, hexp] at hbd

/-- **Sharp critical-line convexity bound for every unitary Hecke character** (`χ.shift = 0`):
for every `ε > 0`, there exists `C > 0` such that
`‖heckeFiniteL χ (1 / 2 + t * I)‖ ≤ C * (1 + |t|) ^ ([K : ℚ] / 4 + ε)` for all `t : ℝ`. -/
theorem exists_norm_heckeFiniteL_criticalLine_le_convexity
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ,
      ‖heckeFiniteL χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ ((Module.finrank ℚ K : ℝ) / 4 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_heckeFiniteL_shifted_criticalLine_le_convexity χ hε
  refine ⟨C, hC_pos, fun t ↦ ?_⟩
  have hcast : (((1 / 2 - χ.shift : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [hχ, sub_zero]; norm_num
  simpa only [hcast] using hC t

/-- **Classical polynomial growth bound on the shifted critical line** for an arbitrary continuous
Hecke character `χ`: there exist `C > 0` and `N : ℕ` such that
`‖heckeFiniteL χ ((1 / 2 - χ.shift) + t * I)‖ ≤ C * (1 + |t|) ^ N` for all `t : ℝ`. -/
theorem exists_norm_heckeFiniteL_shifted_criticalLine_le_poly (χ : HeckeCharacter K) :
    ∃ C > 0, ∃ N : ℕ, ∀ t : ℝ,
      ‖heckeFiniteL χ (((1 / 2 - χ.shift : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ N := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_heckeFiniteL_shifted_criticalLine_le_convexity χ one_pos
  set N : ℕ := Module.finrank ℚ K + 1
  refine ⟨C, hC_pos, N, fun t ↦ (hC t).trans ?_⟩
  have hexp : (Module.finrank ℚ K : ℝ) / 4 + 1 ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [show (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) by positivity]
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hexp) hC_pos.le

/-- **Classical polynomial growth bound on the critical line `Re s = 1 / 2`** for every unitary
Hecke character `χ` (`χ.shift = 0`). -/
theorem exists_norm_heckeFiniteL_criticalLine_le_poly
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    ∃ C > 0, ∃ N : ℕ, ∀ t : ℝ,
      ‖heckeFiniteL χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ N := by
  obtain ⟨C, hC_pos, N, hC⟩ := exists_norm_heckeFiniteL_shifted_criticalLine_le_poly χ
  refine ⟨C, hC_pos, N, fun t ↦ ?_⟩
  have hcast : (((1 / 2 - χ.shift : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [hχ, sub_zero]; norm_num
  simpa only [hcast] using hC t

/-- **Polynomial growth bound on an arbitrary vertical strip `a ≤ Re s ≤ b`** away from any pole
for an arbitrary continuous Hecke character `χ : HeckeCharacter K`: for any `a ≤ b` and pole
exclusion radius `r > 0`, there exist `C > 0` and `N : ℕ` such that
`‖heckeFiniteL χ s‖ ≤ C * (1 + |s.im|) ^ N` for all `s` with `a ≤ s.re ≤ b` at distance `≥ r` from
any pole `1 - w` (when `χ = HeckeCharacter.normPow K w`). -/
theorem exists_norm_heckeFiniteL_strip_le_poly (χ : HeckeCharacter K)
    {a b r : ℝ} (_hab : a ≤ b) (hr : 0 < r) :
    ∃ C > 0, ∃ N : ℕ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      (∀ w : ℂ, χ = HeckeCharacter.normPow K w → r ≤ ‖s - (1 - w)‖) →
      ‖heckeFiniteL χ s‖ ≤ C * (1 + |s.im|) ^ N := by
  set δ : ℝ := max 1 (max (-a - χ.shift) (b + χ.shift - 1))
  have hδ : 0 < δ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ha_ge : -δ ≤ a + χ.shift := by
    have : -a - χ.shift ≤ δ := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hb_le : b + χ.shift ≤ 1 + δ := by
    have : b + χ.shift - 1 ≤ δ := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  set χ₀ := normalizedHeckeChar χ
  set t₀ : ℝ := heckeAvgImShift χ.unitaryPart
  have hχ₀_shift : χ₀.shift = 0 := normalizedHeckeChar_shift χ
  have hχ₀_avg : heckeAvgImShift χ₀ = 0 := normalizedHeckeChar_avgImShift χ
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_damped_convexity_normalized hχ₀_shift hχ₀_avg hδ
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  set α : ℝ := n * (1 / 2 + δ)
  have hα_nonneg : 0 ≤ α := by positivity
  set N : ℕ := Nat.ceil α
  have hα_le_N : α ≤ (N : ℝ) := Nat.le_ceil α
  set K_im : ℝ := (1 + |t₀|) ^ N
  have hK_im_pos : 0 < K_im := by positivity
  by_cases hpow : ∃ w : ℂ, χ = HeckeCharacter.normPow K w
  · obtain ⟨w, hw⟩ := hpow
    have hww₀ : w = heckeNormShift χ := normPow_eq_iff_eq_heckeNormShift hw
    set K_pole : ℝ := 1 + (3 + 2 * δ) / r
    have hK_pole_pos : 0 < K_pole := by positivity
    refine ⟨C₀ * K_pole * K_im, by positivity, N, fun s hs_lo hs_hi hdist ↦ ?_⟩
    set z : ℂ := s + heckeNormShift χ
    have hz_re : z.re = s.re + χ.shift := by simp [z, heckeNormShift]
    have hz_im : z.im = s.im + t₀ := by simp [z, heckeNormShift, t₀]
    have hz_mem : z.re ∈ Set.Icc (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
    have hz_dist : r ≤ ‖z - 1‖ := by
      have hsub : z - 1 = s - (1 - w) := by dsimp only [z]; rw [hww₀]; ring
      rw [hsub]
      exact hdist w hw
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at hz_dist; linarith
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hden_ne : z + ((2 + 2 * δ : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hre : (z + ((2 + 2 * δ : ℝ) : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      linarith [hz_mem.1]
    have hfac : heckeFiniteL χ s =
        ((z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1)) *
          ((z - 1) / (z + ((2 + 2 * δ : ℝ) : ℂ)) * heckeFiniteL χ₀ z) := by
      rw [heckeFiniteL_eq_normalized]
      change heckeFiniteL χ₀ z = _
      rw [← mul_assoc, div_mul_div_cancel₀ hz1', div_self hden_ne, one_mul]
    have hratio : ‖(z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1)‖ ≤ K_pole := by
      have hsplit : (z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1) =
          1 + ((3 + 2 * δ : ℝ) : ℂ) / (z - 1) := by
        field_simp [hz1']; push_cast; ring
      rw [hsplit]
      calc ‖(1 : ℂ) + ((3 + 2 * δ : ℝ) : ℂ) / (z - 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖((3 + 2 * δ : ℝ) : ℂ) / (z - 1)‖ := norm_add_le _ _
        _ = 1 + (3 + 2 * δ) / ‖z - 1‖ := by
            rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ 1 + (3 + 2 * δ) / r :=
            add_le_add_right (div_le_div_of_nonneg_left (by positivity) hr hz_dist) 1
    have hexp_le : n * (1 - z.re) / 2 + n * δ / 2 ≤ (N : ℝ) := by
      have h1 : n * (1 - z.re) / 2 + n * δ / 2 ≤ α := by
        dsimp only [α]
        nlinarith [hz_mem.1, show (0 : ℝ) ≤ n by positivity]
      exact h1.trans hα_le_N
    have hpow_bd : (1 + |z.im|) ^ (n * (1 - z.re) / 2 + n * δ / 2) ≤
        K_im * (1 + |s.im|) ^ N := by
      calc (1 + |z.im|) ^ (n * (1 - z.re) / 2 + n * δ / 2)
          ≤ (1 + |z.im|) ^ (N : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.im]) hexp_le
        _ = (1 + |s.im + t₀|) ^ N := by rw [Real.rpow_natCast, hz_im]
        _ ≤ ((1 + |t₀|) * (1 + |s.im|)) ^ N :=
            pow_le_pow_left₀ (by positivity) (one_add_abs_add_le s.im t₀) N
        _ = K_im * (1 + |s.im|) ^ N := by rw [mul_pow]
    rw [hfac, norm_mul]
    calc ‖(z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1)‖ *
          ‖(z - 1) / (z + ((2 + 2 * δ : ℝ) : ℂ)) * heckeFiniteL χ₀ z‖
        ≤ K_pole * (C₀ * (1 + |z.im|) ^ (n * (1 - z.re) / 2 + n * δ / 2)) :=
          mul_le_mul hratio (hC₀ z hz_mem hz1) (norm_nonneg _) hK_pole_pos.le
      _ ≤ K_pole * (C₀ * (K_im * (1 + |s.im|) ^ N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_bd hC₀_pos.le) hK_pole_pos.le
      _ = (C₀ * K_pole * K_im) * (1 + |s.im|) ^ N := by ring
  · push Not at hpow
    -- Entire case: bound `heckeFiniteL χ₀` directly on `[-δ, 1 + δ]` via `C₀` away from `1`
    -- and compactness on the closed ball `‖z - 1‖ ≤ 1`.
    have hL₀_diff : Differentiable ℂ (heckeFiniteL χ₀) := by
      refine differentiable_heckeFiniteL fun w hw ↦ ?_
      refine hpow (w + heckeNormShift χ) ?_
      have hfac := normalizedHeckeChar_mul_normPow χ
      change χ₀ * HeckeCharacter.normPow K (heckeNormShift χ) = χ at hfac
      rw [hw, ← HeckeCharacter.normPow_add] at hfac
      exact hfac.symm
    obtain ⟨M_ball, hM_ball⟩ :=
      (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn
        hL₀_diff.continuous.continuousOn
    set K_pole : ℝ := 1 + (3 + 2 * δ)
    set C_tot : ℝ := max (C₀ * K_pole * K_im) (max M_ball 0 + 1)
    have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le (by linarith [le_max_right M_ball 0])
      (le_max_right _ _)
    refine ⟨C_tot, hC_tot_pos, N, fun s hs_lo hs_hi _ ↦ ?_⟩
    set z : ℂ := s + heckeNormShift χ
    have hz_re : z.re = s.re + χ.shift := by simp [z, heckeNormShift]
    have hz_im : z.im = s.im + t₀ := by simp [z, heckeNormShift, t₀]
    have hz_mem : z.re ∈ Set.Icc (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
    rw [heckeFiniteL_eq_normalized]
    by_cases hball : ‖z - 1‖ ≤ 1
    · have h1 : ‖heckeFiniteL χ₀ z‖ ≤ M_ball :=
        hM_ball z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hball)
      have hpow1 : (1 : ℝ) ≤ (1 + |s.im|) ^ N := one_le_pow₀ (by linarith [abs_nonneg s.im])
      calc ‖heckeFiniteL χ₀ z‖ ≤ M_ball := h1
        _ ≤ max M_ball 0 + 1 := by linarith [le_max_left M_ball 0]
        _ ≤ C_tot := le_max_right _ _
        _ = C_tot * 1 := (mul_one _).symm
        _ ≤ C_tot * (1 + |s.im|) ^ N := mul_le_mul_of_nonneg_left hpow1 hC_tot_pos.le
    · push Not at hball
      have hz1 : z ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at hball; linarith
      have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hden_ne : z + ((2 + 2 * δ : ℝ) : ℂ) ≠ 0 := by
        intro h0
        have hre : (z + ((2 + 2 * δ : ℝ) : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
        simp only [Complex.add_re, Complex.ofReal_re] at hre
        linarith [hz_mem.1]
      have hfac : heckeFiniteL χ₀ z =
          ((z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1)) *
            ((z - 1) / (z + ((2 + 2 * δ : ℝ) : ℂ)) * heckeFiniteL χ₀ z) := by
        rw [← mul_assoc, div_mul_div_cancel₀ hz1', div_self hden_ne, one_mul]
      have hratio : ‖(z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1)‖ ≤ K_pole := by
        have hsplit : (z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1) =
            1 + ((3 + 2 * δ : ℝ) : ℂ) / (z - 1) := by
          field_simp [hz1']; push_cast; ring
        rw [hsplit]
        calc ‖(1 : ℂ) + ((3 + 2 * δ : ℝ) : ℂ) / (z - 1)‖
            ≤ ‖(1 : ℂ)‖ + ‖((3 + 2 * δ : ℝ) : ℂ) / (z - 1)‖ := norm_add_le _ _
          _ = 1 + (3 + 2 * δ) / ‖z - 1‖ := by
              rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          _ ≤ 1 + (3 + 2 * δ) / 1 :=
              add_le_add_right (div_le_div_of_nonneg_left (by positivity) zero_lt_one hball.le) 1
          _ = K_pole := by simp [K_pole]
      have hexp_le : n * (1 - z.re) / 2 + n * δ / 2 ≤ (N : ℝ) := by
        have h1 : n * (1 - z.re) / 2 + n * δ / 2 ≤ α := by
          dsimp only [α]
          nlinarith [hz_mem.1, show (0 : ℝ) ≤ n by positivity]
        exact h1.trans hα_le_N
      have hpow_bd : (1 + |z.im|) ^ (n * (1 - z.re) / 2 + n * δ / 2) ≤
          K_im * (1 + |s.im|) ^ N := by
        calc (1 + |z.im|) ^ (n * (1 - z.re) / 2 + n * δ / 2)
            ≤ (1 + |z.im|) ^ (N : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.im]) hexp_le
          _ = (1 + |s.im + t₀|) ^ N := by rw [Real.rpow_natCast, hz_im]
          _ ≤ ((1 + |t₀|) * (1 + |s.im|)) ^ N :=
              pow_le_pow_left₀ (by positivity) (one_add_abs_add_le s.im t₀) N
          _ = K_im * (1 + |s.im|) ^ N := by rw [mul_pow]
      rw [hfac, norm_mul]
      calc ‖(z + ((2 + 2 * δ : ℝ) : ℂ)) / (z - 1)‖ *
            ‖(z - 1) / (z + ((2 + 2 * δ : ℝ) : ℂ)) * heckeFiniteL χ₀ z‖
          ≤ K_pole * (C₀ * (1 + |z.im|) ^ (n * (1 - z.re) / 2 + n * δ / 2)) :=
            mul_le_mul hratio (hC₀ z hz_mem hz1) (norm_nonneg _) (by positivity)
        _ ≤ K_pole * (C₀ * (K_im * (1 + |s.im|) ^ N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_bd hC₀_pos.le) (by positivity)
        _ = (C₀ * K_pole * K_im) * (1 + |s.im|) ^ N := by ring
        _ ≤ C_tot * (1 + |s.im|) ^ N :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end ConvexityBounds

/-! ### Specialization over `ℚ` and concrete non-vacuity instances -/

section RationalSpecialization

/-- Over `ℚ`, the finite-part Hecke L-function of the trivial character agrees with `riemannZeta`
at every `s ≠ 1`. -/
theorem heckeFiniteL_one_rat_eq_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    heckeFiniteL (1 : HeckeCharacter ℚ) s = riemannZeta s := by
  rw [heckeFiniteL_one]
  exact dedekindZetaC_rat_eq_riemannZeta hs

/-- **Concrete critical-line convexity bound for the Riemann zeta function**:
for every `ε > 0`, `‖riemannZeta (1 / 2 + t * I)‖ ≤ C * (1 + |t|) ^ (1 / 4 + ε)` for all `t : ℝ`. -/
theorem exists_norm_riemannZeta_criticalLine_le_convexity {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ ((1 / 4 : ℝ) + ε) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_heckeFiniteL_criticalLine_le_convexity (K := ℚ)
      (χ := (1 : HeckeCharacter ℚ)) HeckeCharacter.shift_one hε
  refine ⟨C, hC_pos, fun t ↦ ?_⟩
  have hne1 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  rw [← heckeFiniteL_one_rat_eq_riemannZeta hne1]
  simpa using hC t

/-- **Concrete shifted critical-line convexity bound for a nontrivial continuous norm character
over `ℚ`**: for any `z : ℂ` and `ε > 0`, `HeckeCharacter.normPow ℚ z` satisfies the sharp
convexity bound on `Re s = 1 / 2 - z.re`. -/
theorem exists_norm_heckeFiniteL_normPow_rat_criticalLine_le_convexity (z : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ,
      ‖heckeFiniteL (HeckeCharacter.normPow ℚ z)
        (((1 / 2 - z.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ ((1 / 4 : ℝ) + ε) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_heckeFiniteL_shifted_criticalLine_le_convexity (HeckeCharacter.normPow ℚ z) hε
  refine ⟨C, hC_pos, fun t ↦ ?_⟩
  simpa [HeckeCharacter.shift_normPow] using hC t

end RationalSpecialization

end LFunctions
