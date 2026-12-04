/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_1P2.Defs

import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_1P2.ZetaZeroFree
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff

/-!
# Classical Zero-Free Region and Logarithmic-Derivative Bound for Unitary Hecke L-Functions

Using the Blaschke–Borel–Carathéodory–Landau lemmas, 3-4-1 inequality, and vertical-strip growth
bounds from `ZeroFreeBase`, this module proves the classical zero-free region
`σ > 1 - C / log (|t| + 3)` and the `O((log (|t| + 3)) ^ 2)` logarithmic-derivative bound on
`σ ≥ 1 - α * C / log (|t| + 3)` for every unitary Hecke character `χ` (`χ.shift = 0`) that is not
a pure imaginary norm power, under standard Lean axioms. Its 1-to-1 companion outline is.

Both subcases for `χ ^ 2` are handled:
1. If `χ ^ 2` is not a pure imaginary norm power, then `unitaryHeckeL (χ ^ 2)` is entire on
   `{s | 0 < s.re}` with uniform polynomial growth on `1/4 ≤ s.re`, and the 3-4-1 + Blaschke
   argument applies uniformly for all `t : ℝ`.
2. If `χ ^ 2 = normPow K (I * u)` for some `u : ℝ`, then `unitaryHeckeL (χ ^ 2) s = ζ_K(s + i u)`
   has a simple pole at `s = 1 - i u`. The compact interval `|2 t + u| ≤ 1` is covered by
   nonvanishing of `unitaryHeckeL χ hχ` on `{1} × [-|u|/2 - 1, |u|/2 + 1]` and compactness, while
   `|2 t + u| ≥ 1` stays away from the pole so the 3-4-1 + Blaschke argument applies.

## Main declarations

* `LFunctions.exists_zero_free_and_logDeriv_bound_unitaryHeckeL`
-/

public noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField Set Topology
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions
open scoped BigOperators ComplexConjugate NumberField Real nonZeroDivisors

namespace LFunctions

attribute [local instance] Classical.propDecidable

section HeckeCharacterZfr

variable {K : Type*} [Field K] [NumberField K]

private theorem exists_zero_free_unitaryHeckeL
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    ∃ C > (0 : ℝ), C / Real.log 3 ≤ 1 / 4 ∧
      (∀ s : ℂ, 1 - C / Real.log (|s.im| + 3) < s.re → unitaryHeckeL χ hχ s ≠ 0) := by
  have hχ2 : (χ ^ 2).shift = 0 := by rw [sq, HeckeCharacter.shift_mul, hχ, add_zero]
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := exists_inv_norm_LSeries_unitary_le (K := K)
  obtain ⟨C₀, hC₀_ge1, hC₀⟩ := exists_neg_re_logDeriv_dedekindZetaC_real_le (K := K)
  obtain ⟨C_gr1, hCgr1_pos, hCgr1⟩ := exists_norm_unitaryHeckeL_le_of_not_normPow hχ hnt
  obtain ⟨C_341, hC341_nn, h341⟩ := three_four_one_unitaryHeckeL (K := K) χ hχ
  have hL_an : AnalyticOnNhd ℂ (unitaryHeckeL χ hχ) {z : ℂ | 0 < z.re} :=
    analyticOnNhd_unitaryHeckeL_of_not_normPow hχ hnt
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
  set d : ℕ := Module.finrank ℚ K + 2
  -- Unified growth bound on `unitaryHeckeL (χ ^ 2)` outside a compact `t`-interval `[-R₀, R₀]`.
  have hsq_info : ∃ (R₀ C_gr2 : ℝ), 0 ≤ R₀ ∧ 0 < C_gr2 ∧
      (∀ (t : ℝ), R₀ ≤ |t| → ∀ z : ℂ, 1 / 4 ≤ z.re → |z.im - 2 * t| ≤ 1 / 4 →
        AnalyticAt ℂ (unitaryHeckeL (χ ^ 2) hχ2) z ∧
        ‖unitaryHeckeL (χ ^ 2) hχ2 z‖ ≤ C_gr2 * (|t| + 3) ^ d) := by
    by_cases h2np : ∃ u : ℝ, χ ^ 2 = HeckeCharacter.normPow K (Complex.I * u)
    · obtain ⟨u, hu⟩ := h2np
      obtain ⟨C_ζ, hCζ_pos, hCζ⟩ := exists_norm_dedekindZetaC_le_away_from_one (K := K)
      have hL2_eq : ∀ z : ℂ, unitaryHeckeL (χ ^ 2) hχ2 z =
          dedekindZetaC K (z + Complex.I * u) := by
        intro z
        have h := unitaryHeckeL_normPow (K := K) u z
        convert h using 2
      set R₀ : ℝ := |u| / 2 + 1
      set K_u : ℝ := (2 + |u|) ^ d
      refine ⟨R₀, C_ζ * K_u, by positivity, by positivity, fun t ht z hz_re hz_im ↦ ?_⟩
      have h2t_u : 1 ≤ |2 * t + u| := by
        have h1 : 2 * |t| - |u| ≤ |2 * t + u| := by
          have := abs_sub_abs_le_abs_sub (2 * t) (-u)
          rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos zero_lt_two] at this
          exact this
        dsimp only [R₀] at ht; linarith
      have hzu_im_ge : 1 / 2 ≤ |(z + Complex.I * u).im| := by
        have him : (z + Complex.I * u).im = z.im + u := by simp
        rw [him]
        have h1 : |2 * t + u| - |z.im - 2 * t| ≤ |z.im + u| := by
          have := abs_sub_abs_le_abs_sub (2 * t + u) (-(z.im - 2 * t))
          rw [sub_neg_eq_add, abs_neg] at this
          have heq : 2 * t + u + (z.im - 2 * t) = z.im + u := by ring
          rw [heq] at this; exact this
        linarith
      have hzu_ne1 : z + Complex.I * u ≠ 1 := fun h ↦ by
        rw [h] at hzu_im_ge; simp at hzu_im_ge; linarith
      have hzu_im_le : |(z + Complex.I * u).im| + 3 ≤ (2 + |u|) * (|t| + 3) := by
        have him : (z + Complex.I * u).im = z.im + u := by simp
        rw [him]
        have h1 : |z.im| ≤ 2 * |t| + 1 / 4 := by
          have hsub := abs_sub_abs_le_abs_sub z.im (2 * t)
          have h2t : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos zero_lt_two]
          linarith
        have htri := abs_add_le z.im u
        nlinarith [abs_nonneg t, abs_nonneg u]
      have han : AnalyticAt ℂ (unitaryHeckeL (χ ^ 2) hχ2) z := by
        have hcomp : AnalyticAt ℂ (fun w : ℂ ↦ dedekindZetaC K (w + Complex.I * u)) z :=
          (analyticAt_dedekindZetaC_of_re_pos (by simp; linarith) hzu_ne1).comp
            (f := fun w : ℂ ↦ w + Complex.I * u) (analyticAt_id.add analyticAt_const)
        exact hcomp.congr (Filter.Eventually.of_forall fun w ↦ (hL2_eq w).symm)
      refine ⟨han, ?_⟩
      rw [hL2_eq z]
      calc ‖dedekindZetaC K (z + Complex.I * u)‖
          ≤ C_ζ * (|(z + Complex.I * u).im| + 3) ^ d := hCζ _ (by simp; linarith) hzu_im_ge
        _ ≤ C_ζ * ((2 + |u|) * (|t| + 3)) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzu_im_le d) hCζ_pos.le
        _ = (C_ζ * K_u) * (|t| + 3) ^ d := by rw [mul_pow]; dsimp only [K_u]; ring
    · push Not at h2np
      obtain ⟨C_2, hC2_pos, hC2⟩ := exists_norm_unitaryHeckeL_le_of_not_normPow hχ2 h2np
      have hL2_an := analyticOnNhd_unitaryHeckeL_of_not_normPow hχ2 h2np
      refine ⟨0, C_2 * (2 : ℝ) ^ d, le_rfl, by positivity, fun t _ z hz_re hz_im ↦ ?_⟩
      refine ⟨hL2_an z (show 0 < z.re by linarith), ?_⟩
      have hzim_le : |z.im| + 3 ≤ 2 * (|t| + 3) := by
        have hsub := abs_sub_abs_le_abs_sub z.im (2 * t)
        have h2t : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos zero_lt_two]
        linarith
      calc ‖unitaryHeckeL (χ ^ 2) hχ2 z‖ ≤ C_2 * (|z.im| + 3) ^ d := hC2 z hz_re
        _ ≤ C_2 * (2 * (|t| + 3)) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzim_le d) hC2_pos.le
        _ = (C_2 * (2 : ℝ) ^ d) * (|t| + 3) ^ d := by rw [mul_pow]; ring
  obtain ⟨R₀, C_gr2, hR₀_nn, hCgr2_pos, hsq_bd⟩ := hsq_info
  -- Compact-interval zero-free strip on `|s.im| ≤ R₀ + 1`:
  have hε_ex : ∃ ε > (0 : ℝ), ε ≤ 1 / 4 ∧
      ∀ s : ℂ, 1 - ε ≤ s.re → s.re ≤ 1 → |s.im| ≤ R₀ + 1 → unitaryHeckeL χ hχ s ≠ 0 := by
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ unitaryHeckeL χ hχ z ≠ 0} := by
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hz0, hLz⟩
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz0,
        (hL_an z hz0).continuousAt.eventually_ne hLz] with w hw1 hw2
      exact ⟨hw1, hw2⟩
    have hcomp : IsCompact ((fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) ''
        Set.Icc (-(R₀ + 1) : ℝ) (R₀ + 1)) :=
      isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hsub : (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) '' Set.Icc (-(R₀ + 1) : ℝ) (R₀ + 1) ⊆
        {z : ℂ | 0 < z.re ∧ unitaryHeckeL χ hχ z ≠ 0} := by
      rintro z ⟨t, _, rfl⟩
      exact ⟨by simp, unitaryHeckeL_ne_zero_of_one_le_re hχ hnt (by simp)⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hcomp.exists_thickening_subset_open hopen hsub
    refine ⟨min (δ / 2) (1 / 4), by positivity, min_le_right _ _, fun s hs_lo hs_hi him ↦ ?_⟩
    have hs_thick : s ∈ Metric.thickening δ
        ((fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) '' Set.Icc (-(R₀ + 1) : ℝ) (R₀ + 1)) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(1 : ℂ) + (s.im : ℂ) * I, ⟨s.im, abs_le.mp him, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff : s - ((1 : ℂ) + (s.im : ℂ) * I) = ((s.re - 1 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
      linarith
    exact (hδ_sub hs_thick).2
  obtain ⟨ε, hε_pos, hε_le, hε_zf⟩ := hε_ex
  -- 3-4-1 + Blaschke zero-free region for `|s.im| ≥ R₀`:
  set B_fac : ℝ := max (max (C_gr1 * (2 : ℝ) ^ d * C_inv) (C_gr2 * C_inv) * 64) 4
  have hB_ge4 : 4 ≤ B_fac := le_max_right _ _
  set S₀ : ℝ := 200 * (Real.log B_fac + (d : ℝ) + 2) + 3 * C₀ + C_341 + 100
  have hS₀_ge : 100 ≤ S₀ := by
    have hlogB : 0 ≤ Real.log B_fac := Real.log_nonneg (by linarith)
    have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    dsimp only [S₀]; linarith
  set L : ℝ := (S₀ + 1000) ^ 2
  have hL_ge : 1000000 ≤ L := by dsimp only [L]; nlinarith
  have hlogL_le : Real.log L ≤ 2 * (S₀ + 1000) := by
    have h1 : Real.log (S₀ + 1000) ≤ S₀ + 1000 :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [show L = (S₀ + 1000) ^ 2 from rfl, Real.log_pow]; push_cast; linarith
  have hzf_large : ∀ s : ℂ, 1 - (1 / (8 * L)) / Real.log (|s.im| + 3) < s.re → R₀ ≤ |s.im| →
      unitaryHeckeL χ hχ s ≠ 0 := by
    intro ρ hρ_re hρ_im hρ0
    have hρ_lt1 : ρ.re < 1 := by
      by_contra h; push Not at h
      exact unitaryHeckeL_ne_zero_of_one_le_re hχ hnt h hρ0
    set t : ℝ := ρ.im
    set H : ℝ := |t| + 3
    have hH3 : 3 ≤ H := by dsimp only [H]; linarith [abs_nonneg t]
    have hlogH_ge1 : (1 : ℝ) ≤ Real.log H :=
      hlog3_ge1.trans (Real.log_le_log (by norm_num) hH3)
    set η : ℝ := (1 / L) / Real.log H
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 16 := by
      dsimp only [η]
      rw [div_le_iff₀ (by linarith)]
      have : (1 : ℝ) / L ≤ 1 / 16 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    set σ : ℝ := 1 + η
    have hσ1 : 1 < σ := by linarith
    have hσ2 : σ ≤ 2 := by linarith
    set M_bd : ℝ := B_fac * H ^ d / η
    have hM_ge2 : 2 ≤ M_bd := by
      have hH_ge1 : (1 : ℝ) ≤ H ^ d := one_le_pow₀ (by linarith)
      have h1 : B_fac ≤ B_fac * H ^ d := le_mul_of_one_le_right (by linarith) hH_ge1
      have h2 : B_fac * H ^ d ≤ M_bd := by
        dsimp only [M_bd]; rw [le_div_iff₀ hη_pos]; nlinarith
      linarith
    have hlogM_le : Real.log M_bd ≤ (Real.log B_fac + (d : ℝ) + 1 + Real.log L) * Real.log H := by
      have hlog_eq : Real.log M_bd = Real.log B_fac + (d : ℝ) * Real.log H +
          Real.log L + Real.log (Real.log H) := by
        have hMeq : M_bd = B_fac * H ^ d * L * Real.log H := by
          dsimp only [M_bd, η]
          field_simp [show L ≠ 0 by linarith, show Real.log H ≠ 0 by linarith]
        rw [hMeq, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hloglog : Real.log (Real.log H) ≤ Real.log H :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hlogB_nn : 0 ≤ Real.log B_fac := Real.log_nonneg (by linarith)
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      rw [hlog_eq]; nlinarith
    -- Blaschke inputs for `L(·, χ)` on `closedBall (σ + i t) (1 / 4)`:
    set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs₁_re : s₁.re = σ := by simp [s₁]
    have hs₁_im : s₁.im = t := by simp [s₁]
    have h1_an : AnalyticOnNhd ℂ (unitaryHeckeL χ hχ) (closedBall s₁ (1 / 4)) := fun z hz ↦ by
      have hd : ‖z - s₁‖ ≤ 1 / 4 := by simpa only [mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - σ| ≤ 1 / 4 := by
        have := Complex.abs_re_le_norm (z - s₁); rw [sub_re, hs₁_re] at this; exact this.trans hd
      exact hL_an z (show 0 < z.re by linarith [(abs_le.mp hre).1])
    have h1_ne : unitaryHeckeL χ hχ s₁ ≠ 0 :=
      unitaryHeckeL_ne_zero_of_one_le_re hχ hnt (by rw [hs₁_re]; linarith)
    have h1_bd : ∀ z ∈ closedBall s₁ (1 / 4),
        ‖unitaryHeckeL χ hχ z / unitaryHeckeL χ hχ s₁‖ ≤ M_bd := fun z hz ↦ by
      have hd : ‖z - s₁‖ ≤ 1 / 4 := by simpa only [mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - σ| ≤ 1 / 4 := by
        have := Complex.abs_re_le_norm (z - s₁); rw [sub_re, hs₁_re] at this; exact this.trans hd
      have him : |z.im - t| ≤ 1 / 4 := by
        have := Complex.abs_im_le_norm (z - s₁); rw [sub_im, hs₁_im] at this; exact this.trans hd
      have hz_H : |z.im| + 3 ≤ 2 * H := by
        have := abs_sub_abs_le_abs_sub z.im t; dsimp only [H]; linarith [(abs_le.mp him).2]
      have hnum : ‖unitaryHeckeL χ hχ z‖ ≤ C_gr1 * (2 * H) ^ d :=
        (hCgr1 z (by linarith [(abs_le.mp hre).1])).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hz_H d) hCgr1_pos.le)
      have hinv : ‖(unitaryHeckeL χ hχ s₁)⁻¹‖ ≤ C_inv / η := by
        rw [unitaryHeckeL_eq_LSeries _ _ (by rw [hs₁_re]; linarith)]
        have h := hCinv (unitaryHeckeWeight χ hχ) (s := s₁)
          (by rw [hs₁_re]; linarith) (by rw [hs₁_re]; linarith)
        have hsub : s₁.re - 1 = η := by rw [hs₁_re]; dsimp only [σ]; ring
        rwa [hsub] at h
      rw [div_eq_mul_inv, norm_mul]
      calc ‖unitaryHeckeL χ hχ z‖ * ‖(unitaryHeckeL χ hχ s₁)⁻¹‖
          ≤ (C_gr1 * (2 * H) ^ d) * (C_inv / η) :=
            mul_le_mul hnum hinv (norm_nonneg _) (by positivity)
        _ = (C_gr1 * (2 : ℝ) ^ d * C_inv) * H ^ d / η := by rw [mul_pow]; ring
        _ ≤ B_fac * H ^ d / η := by
            gcongr
            have h1 : C_gr1 * (2 : ℝ) ^ d * C_inv ≤
                max (C_gr1 * (2 : ℝ) ^ d * C_inv) (C_gr2 * C_inv) := le_max_left _ _
            have h2 : max (C_gr1 * (2 : ℝ) ^ d * C_inv) (C_gr2 * C_inv) ≤
                max (C_gr1 * (2 : ℝ) ^ d * C_inv) (C_gr2 * C_inv) * 64 := by
              have : 0 ≤ max (C_gr1 * (2 : ℝ) ^ d * C_inv) (C_gr2 * C_inv) := by positivity
              linarith
            exact (h1.trans h2).trans (le_max_left _ _)
    have h1_zr : ∀ r ∈ closedBall s₁ (1 / 8), unitaryHeckeL χ hχ r = 0 → r.re < s₁.re :=
      fun r _ hr0 ↦ by
        by_contra hge; push Not at hge
        exact unitaryHeckeL_ne_zero_of_one_le_re hχ hnt (by linarith [hs₁_re]) hr0
    -- Blaschke inputs for `L(·, χ ^ 2)` on `closedBall (σ + 2 i t) (1 / 4)`:
    set s₂ : ℂ := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I
    have hs₂_re : s₂.re = σ := by simp [s₂]
    have hs₂_im : s₂.im = 2 * t := by simp [s₂]
    have h2_info : ∀ z ∈ closedBall s₂ (1 / 4),
        AnalyticAt ℂ (unitaryHeckeL (χ ^ 2) hχ2) z ∧
        ‖unitaryHeckeL (χ ^ 2) hχ2 z‖ ≤ C_gr2 * H ^ d := fun z hz ↦ by
      have hd : ‖z - s₂‖ ≤ 1 / 4 := by simpa only [mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - σ| ≤ 1 / 4 := by
        have := Complex.abs_re_le_norm (z - s₂); rw [sub_re, hs₂_re] at this; exact this.trans hd
      have him : |z.im - 2 * t| ≤ 1 / 4 := by
        have := Complex.abs_im_le_norm (z - s₂); rw [sub_im, hs₂_im] at this; exact this.trans hd
      exact hsq_bd t hρ_im z (by linarith [(abs_le.mp hre).1]) him
    have h2_an : AnalyticOnNhd ℂ (unitaryHeckeL (χ ^ 2) hχ2) (closedBall s₂ (1 / 4)) :=
      fun z hz ↦ (h2_info z hz).1
    have h2_ne : unitaryHeckeL (χ ^ 2) hχ2 s₂ ≠ 0 := by
      rw [unitaryHeckeL_eq_LSeries _ _ (by rw [hs₂_re]; linarith)]
      have hsum := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight (χ ^ 2) hχ2)
        (by rw [hs₂_re]; linarith)
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum ⊢
      rw [← (unitaryHeckeWeight (χ ^ 2) hχ2).1.exp_tsum_prime_pow_eq_LSeries hsum]
      exact Complex.exp_ne_zero _
    have h2_bd : ∀ z ∈ closedBall s₂ (1 / 4),
        ‖unitaryHeckeL (χ ^ 2) hχ2 z / unitaryHeckeL (χ ^ 2) hχ2 s₂‖ ≤ M_bd := fun z hz ↦ by
      have hnum : ‖unitaryHeckeL (χ ^ 2) hχ2 z‖ ≤ C_gr2 * H ^ d := (h2_info z hz).2
      have hinv : ‖(unitaryHeckeL (χ ^ 2) hχ2 s₂)⁻¹‖ ≤ C_inv / η := by
        rw [unitaryHeckeL_eq_LSeries _ _ (by rw [hs₂_re]; linarith)]
        have h := hCinv (unitaryHeckeWeight (χ ^ 2) hχ2) (s := s₂)
          (by rw [hs₂_re]; linarith) (by rw [hs₂_re]; linarith)
        have hsub : s₂.re - 1 = η := by rw [hs₂_re]; dsimp only [σ]; ring
        rwa [hsub] at h
      rw [div_eq_mul_inv, norm_mul]
      calc ‖unitaryHeckeL (χ ^ 2) hχ2 z‖ * ‖(unitaryHeckeL (χ ^ 2) hχ2 s₂)⁻¹‖
          ≤ (C_gr2 * H ^ d) * (C_inv / η) :=
            mul_le_mul hnum hinv (norm_nonneg _) (by positivity)
        _ = (C_gr2 * C_inv) * H ^ d / η := by ring
        _ ≤ B_fac * H ^ d / η := by
            gcongr
            have h1 : C_gr2 * C_inv ≤
                max (C_gr1 * (2 : ℝ) ^ d * C_inv) (C_gr2 * C_inv) := le_max_right _ _
            have h2 : max (C_gr1 * (2 : ℝ) ^ d * C_inv) (C_gr2 * C_inv) ≤
                max (C_gr1 * (2 : ℝ) ^ d * C_inv) (C_gr2 * C_inv) * 64 := by
              have : 0 ≤ max (C_gr1 * (2 : ℝ) ^ d * C_inv) (C_gr2 * C_inv) := by positivity
              linarith
            exact (h1.trans h2).trans (le_max_left _ _)
    have h2_zr : ∀ r ∈ closedBall s₂ (1 / 8), unitaryHeckeL (χ ^ 2) hχ2 r = 0 → r.re < s₂.re :=
      fun r _ hr0 ↦ by
        by_contra hge; push Not at hge
        have hr1 : 1 < r.re := by linarith [hs₂_re]
        rw [unitaryHeckeL_eq_LSeries _ _ hr1] at hr0
        have hsum := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight (χ ^ 2) hχ2) hr1
        rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum hr0
        rw [← (unitaryHeckeWeight (χ ^ 2) hχ2).1.exp_tsum_prime_pow_eq_LSeries hsum] at hr0
        exact Complex.exp_ne_zero _ hr0
    have hρ_in_ball : ρ ∈ closedBall s₁ (1 / 8) := by
      rw [mem_closedBall, dist_eq_norm]
      have hdiff : ρ - s₁ = ((ρ.re - σ : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, t]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have h1 : (1 / (8 * L)) / Real.log H ≤ 1 / 16 := by
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (8 * L) ≤ 1 / 16 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      linarith
    have h42 : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
    have hB1 := neg_re_logDeriv_le_of_analyticOnNhd_closedBall (R := 1 / 4) (by norm_num) hM_ge2
      h1_an h1_ne h1_bd (by rw [h42]; exact h1_zr) ρ (by rw [h42]; exact hρ_in_ball) hρ0
    have hB2 := neg_re_logDeriv_le_of_analyticOnNhd_closedBall_drop
      (R := 1 / 4) (by norm_num) hM_ge2 h2_an h2_ne h2_bd (by rw [h42]; exact h2_zr)
    have hs1_dist : ‖s₁ - ρ‖ = σ - ρ.re := by
      have hdiff : s₁ - ρ = ((σ - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, t]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hre1 : (s₁.re - ρ.re) / ‖s₁ - ρ‖ ^ 2 - (s₁.re - ρ.re) / (1 / 4 : ℝ) ^ 2 =
        1 / (σ - ρ.re) - 16 * (σ - ρ.re) := by
      rw [hs₁_re, hs1_dist]; field_simp [show σ - ρ.re ≠ 0 by linarith]; ring
    rw [hre1] at hB1
    have hpole := hC₀ σ hσ1 hσ2
    have h341_t := h341 hσ1 t
    have hσ_sub : σ - 1 = η := by dsimp only [σ]; ring
    rw [hσ_sub] at hpole
    exact zfr_three_four_one_contradiction hB_ge4 hC₀_ge1 hC341_nn rfl rfl hlogH_ge1 rfl rfl
      hρ_lt1 hρ_re hlogM_le hpole hB1 hB2 h341_t
  set C_zf : ℝ := min (1 / (8 * L)) (ε * Real.log 3)
  have hlog3_pos : 0 < Real.log 3 := by linarith [hlog3_ge1]
  have hCzf_pos : 0 < C_zf := lt_min (by positivity) (mul_pos hε_pos hlog3_pos)
  have hCzf_le : C_zf / Real.log 3 ≤ 1 / 4 := by
    calc C_zf / Real.log 3 ≤ (ε * Real.log 3) / Real.log 3 :=
          div_le_div_of_nonneg_right (min_le_right _ _) hlog3_pos.le
      _ = ε := mul_div_cancel_right₀ ε hlog3_pos.ne'
      _ ≤ 1 / 4 := hε_le
  refine ⟨C_zf, hCzf_pos, hCzf_le, fun s hs_re ↦ ?_⟩
  by_cases hge1 : 1 ≤ s.re
  · exact unitaryHeckeL_ne_zero_of_one_le_re hχ hnt hge1
  · push Not at hge1
    by_cases him : R₀ ≤ |s.im|
    · have hlog_nn : 0 ≤ Real.log (|s.im| + 3) :=
        Real.log_nonneg (by linarith [abs_nonneg s.im])
      have hle : C_zf / Real.log (|s.im| + 3) ≤ (1 / (8 * L)) / Real.log (|s.im| + 3) :=
        div_le_div_of_nonneg_right (min_le_left _ _) hlog_nn
      exact hzf_large s (lt_of_le_of_lt (sub_le_sub_left hle 1) hs_re) him
    · push Not at him
      have hlog_ge : Real.log 3 ≤ Real.log (|s.im| + 3) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
      have hle : C_zf / Real.log (|s.im| + 3) ≤ ε :=
        calc C_zf / Real.log (|s.im| + 3)
            ≤ (ε * Real.log 3) / Real.log (|s.im| + 3) :=
              div_le_div_of_nonneg_right (min_le_right _ _) (hlog3_pos.le.trans hlog_ge)
          _ ≤ (ε * Real.log 3) / Real.log 3 :=
              div_le_div_of_nonneg_left (mul_nonneg hε_pos.le hlog3_pos.le) hlog3_pos hlog_ge
          _ = ε := mul_div_cancel_right₀ ε hlog3_pos.ne'
      exact hε_zf s (le_of_lt (lt_of_le_of_lt (sub_le_sub_left hle 1) hs_re)) hge1.le
        (him.le.trans (le_add_of_nonneg_right zero_le_one))

/-- **Classical zero-free region and `O((log(|t| + 3)) ^ 2)` logarithmic-derivative bound for
non-norm-power unitary Hecke L-functions:** for any unitary Hecke character `χ` (`χ.shift = 0`)
such that `∀ t : ℝ, χ ≠ normPow K (I * t)`, there exists `C > 0` (with `C / log 3 ≤ 1 / 4`) such
that:
1. `unitaryHeckeL χ hχ (σ + i t) ≠ 0` whenever `σ > 1 - C / log (|t| + 3)`;
2. for every `α ∈ (0, 1)`, there exists `M > 0` such that
   `‖logDeriv (unitaryHeckeL χ hχ) (σ + i t)‖ ≤ M * (log (|t| + 3)) ^ 2` whenever
   `σ ≥ 1 - α * C / log (|t| + 3)`. -/
theorem exists_zero_free_and_logDeriv_bound_unitaryHeckeL
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    ∃ C > (0 : ℝ), C / Real.log 3 ≤ 1 / 4 ∧
      (∀ s : ℂ, 1 - C / Real.log (|s.im| + 3) < s.re → unitaryHeckeL χ hχ s ≠ 0) ∧
      (∀ α : ℝ, 0 < α → α < 1 → ∃ M > (0 : ℝ), ∀ s : ℂ,
        1 - α * (C / Real.log (|s.im| + 3)) ≤ s.re →
          ‖logDeriv (unitaryHeckeL χ hχ) s‖ ≤ M * (Real.log (|s.im| + 3)) ^ 2) := by
  obtain ⟨C_zf, hCzf_pos, hCzf_le, hzf_all⟩ := exists_zero_free_unitaryHeckeL hχ hnt
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := exists_inv_norm_LSeries_unitary_le (K := K)
  obtain ⟨C_gr1, hCgr1_pos, hCgr1⟩ := exists_norm_unitaryHeckeL_le_of_not_normPow hχ hnt
  have hL_an : AnalyticOnNhd ℂ (unitaryHeckeL χ hχ) {z : ℂ | 0 < z.re} :=
    analyticOnNhd_unitaryHeckeL_of_not_normPow hχ hnt
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
  set d : ℕ := Module.finrank ℚ K + 2
  refine ⟨C_zf, hCzf_pos, hCzf_le, hzf_all, ?_⟩
  intro α hα0 hα1
  have hM₀_ex : ∃ M₀ > (0 : ℝ), ∀ s : ℂ, 3 / 2 ≤ s.re →
      ‖logDeriv (unitaryHeckeL χ hχ) s‖ ≤ M₀ := by
    have hsum_1 : Summable (fun I : (Ideal (𝓞 K))⁰ ↦
        ‖idealTerm K (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K)
          (3 / 2 : ℂ) I‖) := by
      have habs : idealAbscissaOfAbsConv K
          (1 : UnitaryIdealWeight K).toIdealArithmeticFunction < ((3 / 2 : ℂ)).re :=
        idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun I ↦ by
          simpa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using
            (1 : UnitaryIdealWeight K).norm_le_one (I : Ideal (𝓞 K))) (by norm_num)
      have h := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_one,
        IdealArithmeticFunction.vonMangoldtTransform_one] at h
      exact h.norm
    set M₀ : ℝ := (∑' I : (Ideal (𝓞 K))⁰,
      ‖idealTerm K (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K)
        (3 / 2 : ℂ) I‖) + 1
    refine ⟨M₀, add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ norm_nonneg _) one_pos,
      fun s hs ↦ ?_⟩
    have hs1 : 1 < s.re := by linarith
    have hld := LSeries_normCoeff_twistedVonMangoldt_eq_neg_logDeriv_unitaryHeckeL χ hχ hs1
    have hnorm_eq : ‖logDeriv (unitaryHeckeL χ hχ) s‖ =
        ‖LSeries (normCoeff K (twistedVonMangoldt χ hχ)) s‖ := by
      rw [hld, norm_neg]
    have habs_s : idealAbscissaOfAbsConv K
        (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction < s.re :=
      idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun I ↦ by
        simpa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using
          (unitaryHeckeWeight χ hχ).norm_le_one (I : Ideal (𝓞 K))) hs1
    have hsum_s : Summable (idealTerm K (twistedVonMangoldt χ hχ) s) := by
      rw [twistedVonMangoldt_def]
      exact IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs_s
    have hL_eq : LSeries (normCoeff K (twistedVonMangoldt χ hχ)) s =
        ∑' I : (Ideal (𝓞 K))⁰, idealTerm K (twistedVonMangoldt χ hχ) s I :=
      (regroupByNorm K hsum_s.hasSum).LSeries_eq
    rw [hnorm_eq, hL_eq]
    have hterm_le : ∀ I : (Ideal (𝓞 K))⁰,
        ‖idealTerm K (twistedVonMangoldt χ hχ) s I‖ ≤
          ‖idealTerm K (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K)
            (3 / 2 : ℂ) I‖ := fun I ↦ by
      have hNpos : 0 < Ideal.absNorm (I : Ideal (𝓞 K)) :=
        Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := (I : Ideal (𝓞 K)))).not.mpr
          (nonZeroDivisors.coe_ne_zero I))
      simp only [idealTerm_def, norm_div, Complex.norm_natCast_cpow_of_pos hNpos]
      have hre32 : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
      rw [hre32]
      exact div_le_div₀ (norm_nonneg _) (norm_twistedVonMangoldt_le_vonMangoldt χ hχ I)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNpos) _)
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hNpos) hs)
    have htsum_le := tsum_of_norm_bounded hsum_1.hasSum hterm_le
    dsimp only [M₀]; linarith
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := hM₀_ex
  set N : ℕ := Nat.ceil (16 / (1 - α)) + 4
  set C_u : ℝ := C_gr1 * (2 : ℝ) ^ d
  have hCu_pos : 0 < C_u := by positivity
  set K_m0 : ℝ := max (C_u * C_inv * (16 / ((1 - α) * C_zf))) 2
  have hKm0_ge2 : 2 ≤ K_m0 := le_max_right _ _
  set M_chain : ℝ := (24 * (3 : ℝ) ^ N * (Real.log K_m0 + (d : ℝ) + 1)) * (4 / ((1 - α) * C_zf))
  set M_final : ℝ := max M₀ M_chain + 1
  refine ⟨M_final, by positivity, fun s hs_lo ↦ ?_⟩
  set t : ℝ := s.im
  set H : ℝ := |t| + 3
  have hH3 : 3 ≤ H := by dsimp only [H]; linarith [abs_nonneg t]
  have hlogH_ge1 : (1 : ℝ) ≤ Real.log H :=
    hlog3_ge1.trans (Real.log_le_log (by norm_num) hH3)
  have hlogH_sq_ge1 : (1 : ℝ) ≤ (Real.log H) ^ 2 := by nlinarith
  rcases le_or_gt (3 / 2 : ℝ) s.re with hge32 | hlt32
  · calc ‖logDeriv (unitaryHeckeL χ hχ) s‖ ≤ M₀ := hM₀ s hge32
      _ ≤ M_final := by dsimp only [M_final]; linarith [le_max_left M₀ M_chain]
      _ ≤ M_final * (Real.log H) ^ 2 := le_mul_of_one_le_right (by positivity) hlogH_sq_ge1
  · set η : ℝ := C_zf / Real.log H
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 4 := by
      calc η = C_zf / Real.log H := rfl
        _ ≤ C_zf / Real.log 3 := div_le_div_of_nonneg_left hCzf_pos.le (by linarith)
            (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
        _ ≤ 1 / 4 := hCzf_le
    set r : ℝ := ((1 - α) / 4) * η
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 / 16 := by dsimp only [r]; nlinarith
    have hball_ok : ∀ σ_c : ℝ, 1 - α * η ≤ σ_c → σ_c ≤ 3 / 2 →
        DifferentiableOn ℂ (unitaryHeckeL χ hχ) (ball ((σ_c : ℂ) + (t : ℂ) * I) r) ∧
        ∀ z ∈ ball ((σ_c : ℂ) + (t : ℂ) * I) r,
          unitaryHeckeL χ hχ z ≠ 0 ∧ ‖unitaryHeckeL χ hχ z‖ ≤ C_u * H ^ d := by
      intro σ_c hσc_lo hσc_hi
      have hz_info : ∀ z ∈ ball ((σ_c : ℂ) + (t : ℂ) * I) r,
          1 / 4 ≤ z.re ∧ |z.im| + 3 ≤ 2 * H ∧ 1 - C_zf / Real.log (|z.im| + 3) < z.re := by
        intro z hz
        have hd : ‖z - ((σ_c : ℂ) + (t : ℂ) * I)‖ < r := by
          simpa only [mem_ball, dist_eq_norm] using hz
        have hre_d : |z.re - σ_c| < r := by
          have := Complex.abs_re_le_norm (z - ((σ_c : ℂ) + (t : ℂ) * I))
          simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero] at this
          exact lt_of_le_of_lt this hd
        have him_d : |z.im - t| < r := by
          have := Complex.abs_im_le_norm (z - ((σ_c : ℂ) + (t : ℂ) * I))
          simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
            zero_add, add_zero] at this
          exact lt_of_le_of_lt this hd
        have h2 : |z.im| - |t| ≤ |z.im - t| := abs_sub_abs_le_abs_sub z.im t
        have hz_re_lo : 1 - ((1 + 3 * α) / 4) * η < z.re := by
          have := (abs_lt.mp hre_d).1; dsimp only [r] at this; linarith
        have hz_im_le : |z.im| + 3 ≤ H + r := by dsimp only [H]; linarith [(abs_lt.mp him_d).2]
        have hlog_z : Real.log (|z.im| + 3) ≤ Real.log H * (1 + (1 - α) / 48) := by
          have hdiv_le : (|z.im| + 3) / H ≤ 1 + r / 3 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          have hlog_diff : Real.log (|z.im| + 3) - Real.log H ≤ r / 3 := by
            rw [← Real.log_div (by positivity) (by linarith)]
            exact (Real.log_le_log (div_pos (by positivity) (by linarith)) hdiv_le).trans
              ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
          have hr3 : r / 3 ≤ ((1 - α) / 48) * Real.log H := by dsimp only [r]; nlinarith
          linarith
        have hzf_ineq : ((1 + 3 * α) / 4) * η < C_zf / Real.log (|z.im| + 3) := by
          have hprod_lt : ((1 + 3 * α) / 4) * (1 + (1 - α) / 48) < 1 := by nlinarith
          have hden_pos : 0 < Real.log (|z.im| + 3) :=
            Real.log_pos (by linarith [abs_nonneg z.im])
          rw [lt_div_iff₀ hden_pos]
          calc ((1 + 3 * α) / 4) * η * Real.log (|z.im| + 3)
              ≤ ((1 + 3 * α) / 4) * η * (Real.log H * (1 + (1 - α) / 48)) :=
                mul_le_mul_of_nonneg_left hlog_z (by positivity)
            _ = (((1 + 3 * α) / 4) * (1 + (1 - α) / 48)) * C_zf := by
                dsimp only [η]; field_simp [show Real.log H ≠ 0 by linarith]
            _ < 1 * C_zf := mul_lt_mul_of_pos_right hprod_lt hCzf_pos
            _ = C_zf := one_mul C_zf
        exact ⟨by nlinarith, by linarith, by linarith⟩
      refine ⟨fun z hz ↦ (hL_an z (show 0 < z.re by linarith [(hz_info z hz).1])).differentiableAt
        |>.differentiableWithinAt, fun z hz ↦ ?_⟩
      obtain ⟨hz14, hz2H, hzzf⟩ := hz_info z hz
      refine ⟨hzf_all z hzzf, ?_⟩
      calc ‖unitaryHeckeL χ hχ z‖ ≤ C_gr1 * (|z.im| + 3) ^ d := hCgr1 z hz14
        _ ≤ C_gr1 * (2 * H) ^ d := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hz2H d) hCgr1_pos.le
        _ = C_u * H ^ d := by rw [mul_pow]; dsimp only [C_u]; ring
    have hstart_bd : ∀ σ₀ : ℝ, 1 + r / 4 ≤ σ₀ → σ₀ ≤ 3 / 2 →
        C_u * H ^ d / ‖unitaryHeckeL χ hχ ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
          K_m0 * H ^ d * Real.log H := by
      intro σ₀ hσ₀_lo hσ₀_hi
      have hinv : ‖(unitaryHeckeL χ hχ ((σ₀ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ C_inv / (r / 4) := by
        rw [unitaryHeckeL_eq_LSeries _ _ (by simp; linarith)]
        have h := hCinv (unitaryHeckeWeight χ hχ)
          (s := (σ₀ : ℂ) + (t : ℂ) * I) (by simp; linarith) (by simp; linarith)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero] at h
        exact h.trans (div_le_div_of_nonneg_left hCinv_pos.le (by positivity) (by linarith))
      rw [div_eq_mul_inv, ← norm_inv]
      calc C_u * H ^ d * ‖(unitaryHeckeL χ hχ ((σ₀ : ℂ) + (t : ℂ) * I))⁻¹‖
          ≤ C_u * H ^ d * (C_inv / (r / 4)) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (C_u * C_inv * (16 / ((1 - α) * C_zf))) * H ^ d * Real.log H := by
            dsimp only [r, η]
            field_simp [show 1 - α ≠ 0 by linarith, hCzf_pos.ne', show Real.log H ≠ 0 by linarith]
            ring
        _ ≤ K_m0 * H ^ d * Real.log H := by gcongr; exact le_max_left _ _
    have hbd := norm_logDeriv_le_of_horizontal_chain (F := unitaryHeckeL χ hχ) (s := s)
      (α := α) (C_zf := C_zf) (H := H) (C_u := C_u) (K_m0 := K_m0) (d := d) (N := N)
      hα0 hα1 hCzf_pos hCzf_le hH3 hlog3_ge1 hCu_pos hKm0_ge2
      (Nat.le_add_right _ 4) hs_lo hlt32 hball_ok hstart_bd
    exact hbd.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [M_final, M_chain]; linarith [le_max_right M₀ M_chain]) (sq_nonneg _))

end HeckeCharacterZfr

end LFunctions
