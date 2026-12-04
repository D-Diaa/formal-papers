/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CamassaHolm.BesselBridge

import PaperLib.Analysis.Sobolev.BesselPotential.FourierEstimates
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Subcritical `H^r` Energy Stability and Uniqueness for Generalized Camassa–Holm

This module establishes the subcritical `H^r` (`1 / 2 < r < min 1 (s - 1)`) energy stability
framework and uniqueness theorems for the generalized Camassa–Holm equation on `ℝ` using standard
Lean axioms only:

## Main definitions
* `PaperLib.CamassaHolm.chStabOrder` and `PaperLib.CamassaHolm.chStabExp`: canonical subcritical
  stability regularity index `r = (1 / 2 + min 1 (s - 1)) / 2` and mollifier error exponent
  `σ = min 1 (s - 1 - r)` for `3 / 2 < s`.

## Main results
* `PaperLib.CamassaHolm.exists_norm_inclusion_chNonlocal_sub_le`: local `H^r` Lipschitz estimate
  for the nonlocal operator `chNonlocal` on bounded balls of `H^s(ℝ, ℂ)`.
* `PaperLib.CamassaHolm.exists_ch_hr_diff_estimate`: unified Gronwall-type `H^r` difference and
  Cauchy estimate for pairs of real-valued solutions (`ε₁, ε₂ ≥ 0`, `|dir| ≤ 1`).
* `PaperLib.CamassaHolm.ch_bessel_unique`,
  `PaperLib.CamassaHolm.ch_mollified_seq_eq_of_l2_tendsto`, and
  `PaperLib.CamassaHolm.ch_uniqueness_isSolution`: uniqueness of strong Bessel solutions,
  mollified `L²`-limits, and `IsSolution`.

## References

* S. Hakkaev and K. Kirchev, *Commun. Partial Differential Equations* 30 (2005), 761–781.
* S. Lai and Y. Wu, *J. Differential Equations* 248 (2010), 2038–2063.
-/

public section
noncomputable section

open BesselPotentialSpace CamassaHolm Filter MeasureTheory Metric PaperLib.Analysis.Sobolev Set
  TauCeti
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped BesselPotentialSpace InnerProductSpace Real Topology ZeroAtInfty

namespace PaperLib.CamassaHolm

/-! ### 1. Subcritical Stability Regularity Index and Rate Exponent -/

/-- Subcritical stability regularity index `r = (1 / 2 + min 1 (s - 1)) / 2` satisfying
`1 / 2 < r < 1` and `r < s - 1` whenever `3 / 2 < s`. -/
def chStabOrder (s : ℝ) : ℝ := (1 / 2 + min 1 (s - 1)) / 2

/-- Definitional expansion of `chStabOrder`. -/
theorem chStabOrder_def (s : ℝ) : chStabOrder s = (1 / 2 + min 1 (s - 1)) / 2 := by rfl

/-- For `3 / 2 < s`, `1 / 2 < chStabOrder s`. -/
theorem one_half_lt_chStabOrder {s : ℝ} (hs : 3 / 2 < s) : 1 / 2 < chStabOrder s := by
  rw [chStabOrder_def]
  have hmin : (1 / 2 : ℝ) < min 1 (s - 1) := lt_min (by norm_num) (by linarith)
  linarith

/-- For every `s : ℝ`, `chStabOrder s < 1`. -/
theorem chStabOrder_lt_one (s : ℝ) : chStabOrder s < 1 := by
  rw [chStabOrder_def]
  linarith [min_le_left (1 : ℝ) (s - 1)]

/-- For `3 / 2 < s`, `chStabOrder s < s - 1`. -/
theorem chStabOrder_lt_sub_one {s : ℝ} (hs : 3 / 2 < s) : chStabOrder s < s - 1 := by
  rw [chStabOrder_def]
  linarith [min_le_right (1 : ℝ) (s - 1), hs]

/-- Subcritical mollifier error exponent `σ = min 1 (s - 1 - chStabOrder s)`. -/
def chStabExp (s : ℝ) : ℝ := min 1 (s - 1 - chStabOrder s)

/-- Definitional expansion of `chStabExp`. -/
theorem chStabExp_def (s : ℝ) : chStabExp s = min 1 (s - 1 - chStabOrder s) := by rfl

/-- For `3 / 2 < s`, `0 < chStabExp s`. -/
theorem chStabExp_pos {s : ℝ} (hs : 3 / 2 < s) : 0 < chStabExp s := by
  rw [chStabExp_def]
  exact lt_min zero_lt_one (sub_pos.mpr (chStabOrder_lt_sub_one hs))

/-- For every `s : ℝ`, `chStabExp s ≤ 1`. -/
theorem chStabExp_le_one (s : ℝ) : chStabExp s ≤ 1 := by
  rw [chStabExp_def]
  exact min_le_left 1 _

/-- For every `s : ℝ`, `chStabOrder s + chStabExp s ≤ s - 1`. -/
theorem chStabOrder_add_chStabExp_le (s : ℝ) :
    chStabOrder s + chStabExp s ≤ s - 1 := by
  rw [chStabExp_def]
  linarith [min_le_right (1 : ℝ) (s - 1 - chStabOrder s)]

/-! ### Private Sobolev Calculus, Algebraic, and Energy Helpers -/

private lemma norm_inclusion_apply_le {r s : ℝ} (h : r ≤ s) (u : H^{s}(ℝ, ℂ)) :
    ‖BesselPotentialSpace.inclusion h u‖ ≤ ‖u‖ :=
  ((BesselPotentialSpace.inclusion h).le_opNorm u).trans <|
    (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le h) (norm_nonneg u)).trans_eq
      (one_mul _)

private lemma inclusion_injective {r s : ℝ} (h : r ≤ s) :
    Function.Injective (BesselPotentialSpace.inclusion (E := ℝ) (G := ℂ) (p := 2) h) :=
  fun _ _ huv ↦ BesselPotentialSpace.ext <| by simpa using congrArg BesselPotentialSpace.toDistr huv

private lemma inclusion_inclusion_eq {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃)
    (u : H^{r₃}(ℝ, ℂ)) :
    BesselPotentialSpace.inclusion h₁₂ (BesselPotentialSpace.inclusion h₂₃ u) =
      BesselPotentialSpace.inclusion (h₁₂.trans h₂₃) u :=
  BesselPotentialSpace.ext <| by simp

private lemma inclusion_besselLineDerivCLM {r s : ℝ} (h : r ≤ s) (v : ℝ) (u : H^{s}(ℝ, ℂ)) :
    BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1) (besselLineDerivCLM s v u) =
      besselLineDerivCLM r v (BesselPotentialSpace.inclusion h u) :=
  BesselPotentialSpace.ext <| by simp [toDistr_besselLineDerivCLM]

private lemma norm_besselLineDerivCLM_one_le (s : ℝ) (u : H^{s}(ℝ, ℂ)) :
    ‖besselLineDerivCLM s (1 : ℝ) u‖ ≤ 2 * Real.pi * ‖u‖ := by
  have h1 := (besselLineDerivCLM (E := ℝ) (F := ℂ) s (1 : ℝ)).le_opNorm u
  have h2 := BesselPotentialSpace.norm_besselLineDerivCLM_le (E := ℝ) (F := ℂ) s (1 : ℝ)
  rw [norm_one, mul_one] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))

private lemma besselMul_assoc {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r)
    (u v w : H^{r}(ℝ, ℂ)) :
    besselMul hr u (besselMul hr v w) = besselMul hr (besselMul hr u v) w :=
  toZeroAtInftyCLM_injective hr <| ZeroAtInftyContinuousMap.ext fun x ↦ by
    simp only [toZeroAtInftyCLM_besselMul_apply, mul_assoc]

private lemma besselMul_sq_sub_sq {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r)
    (u v : H^{r}(ℝ, ℂ)) :
    besselMul hr u u - besselMul hr v v = besselMul hr (u + v) (u - v) :=
  toZeroAtInftyCLM_injective hr <| ZeroAtInftyContinuousMap.ext fun x ↦ by
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply, toZeroAtInftyCLM_besselMul_apply,
      toZeroAtInftyCLM_besselMul_apply, toZeroAtInftyCLM_besselMul_apply,
      map_add, map_sub, FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply]
    ring

private lemma hasDerivWithinAt_norm_sq_lp {f : ℝ → Lp ℂ 2 (volume : Measure ℝ)}
    {f' : Lp ℂ 2 (volume : Measure ℝ)} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' S t) :
    HasDerivWithinAt (fun τ ↦ ‖f τ‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) S t := by
  set z : Lp ℂ 2 (volume : Measure ℝ) := f t
  let L : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] ℝ :=
    (2 : ℝ) • (Complex.reCLM.comp ((innerSL ℂ z).restrictScalars ℝ))
  have hfd : HasFDerivAt (fun x : Lp ℂ 2 (volume : Measure ℝ) ↦ ‖x‖ ^ 2) L z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : (fun h : Lp ℂ 2 (volume : Measure ℝ) ↦ ‖z + h‖ ^ 2 - ‖z‖ ^ 2 - L h) =
        fun h ↦ ‖h‖ ^ 2 := funext fun h ↦ by
      have hexp : ‖z + h‖ ^ 2 = ‖z‖ ^ 2 + 2 * (⟪z, h⟫_ℂ).re + ‖h‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using norm_add_sq (𝕜 := ℂ) z h
      have hLh : L h = 2 * (⟪z, h⟫_ℂ).re := by
        simp [L, smul_eq_mul]
      linarith
    rw [hrem]
    have hid : (fun h : Lp ℂ 2 (volume : Measure ℝ) ↦ ‖h‖) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using (continuous_norm.tendsto (0 : Lp ℂ 2 (volume : Measure ℝ)))
    have hmul := hid.mul_isBigO
      (Asymptotics.isBigO_refl (fun h : Lp ℂ 2 (volume : Measure ℝ) ↦ ‖h‖) (𝓝 0))
    simp only [one_mul] at hmul
    have ho : (fun h : Lp ℂ 2 (volume : Measure ℝ) ↦ ‖h‖ * ‖h‖) =o[𝓝 0]
        (fun h : Lp ℂ 2 (volume : Measure ℝ) ↦ h) :=
      Asymptotics.isLittleO_norm_right.mp hmul
    simpa only [sq] using ho
  have hcomp := hfd.comp_hasDerivWithinAt t hf
  have hval : L f' = 2 * (⟪z, f'⟫_ℂ).re := by simp [L, smul_eq_mul]
  simpa only [Function.comp_def, hval] using hcomp

private lemma gronwall_mvt_le {K δ T : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) {E E' : ℝ → ℝ}
    (hE : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt E (E' t) (Set.Icc 0 T) t)
    (hbd : ∀ t ∈ Set.Icc 0 T, E' t ≤ K * E t + δ) :
    ∀ t ∈ Set.Icc 0 T, E t ≤ Real.exp (K * t) * (E 0 + δ * t) := by
  intro t ht
  let G : ℝ → ℝ := fun τ ↦ Real.exp (-K * τ) * E τ - δ * τ
  have hG_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt G
      (Real.exp (-K * τ) * (E' τ - K * E τ) - δ) (Set.Icc 0 T) τ := fun τ hτ ↦ by
    have hexp : HasDerivWithinAt (fun σ : ℝ ↦ Real.exp (-K * σ))
        ((-K) * Real.exp (-K * τ)) (Set.Icc 0 T) τ := by
      have h1 : HasDerivAt (fun σ : ℝ ↦ -K * σ) (-K) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-K)
      simpa only [mul_comm] using (h1.exp).hasDerivWithinAt
    have hmul := hexp.mul (hE τ hτ)
    have hlin : HasDerivWithinAt (fun σ : ℝ ↦ δ * σ) δ (Set.Icc 0 T) τ := by
      simpa using ((hasDerivAt_id τ).const_mul δ).hasDerivWithinAt
    convert hmul.sub hlin using 1
    ring
  have hG_cont : ContinuousOn G (Set.Icc 0 T) := fun τ hτ ↦
    (hG_deriv τ hτ).continuousWithinAt
  have hG_anti : AntitoneOn G (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hG_cont
      (fun τ hτ ↦ (hG_deriv τ (interior_subset hτ)).mono interior_subset)
      (fun τ hτ ↦ by
        have hτ' : τ ∈ Set.Icc 0 T := interior_subset hτ
        have h1 : Real.exp (-K * τ) * (E' τ - K * E τ) ≤ Real.exp (-K * τ) * δ :=
          mul_le_mul_of_nonneg_left (by linarith [hbd τ hτ']) (Real.exp_pos _).le
        have h2 : Real.exp (-K * τ) * δ ≤ 1 * δ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hτ'.1])) hδ
        linarith)
  have hGt : G t ≤ G 0 := hG_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp only [G] at hGt
  rw [mul_zero, Real.exp_zero, one_mul, mul_zero, sub_zero] at hGt
  have hmul := mul_le_mul_of_nonneg_left (show Real.exp (-K * t) * E t ≤ E 0 + δ * t by linarith)
    (Real.exp_pos (K * t)).le
  rwa [← mul_assoc, ← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero, one_mul]
    at hmul

/-! ### 2. Nonlocal `H^r` Difference Estimate -/

private lemma exists_norm_inclusion_chSource_poly_sub_le {n : ℕ} {s : ℝ} (hs : 3 / 2 < s)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u₁ u₂ : H^{s}(ℝ, ℂ), ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
      ‖BesselPotentialSpace.inclusion (by linarith [chStabOrder_lt_sub_one hs] :
            chStabOrder s - 1 ≤ s - 1)
          ((((((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ)) •
              chPow (n + 1) (by omega) (by linarith)
                (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₁)) -
            ((((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ)) •
              chPow (n + 1) (by omega) (by linarith)
                (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₂))‖ ≤
        C * ‖BesselPotentialSpace.inclusion
          (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) (u₁ - u₂)‖ := by
  set r : ℝ := chStabOrder s
  have hr_lo : 1 / 2 < r := one_half_lt_chStabOrder hs
  have hr_lt : r < s - 1 := chStabOrder_lt_sub_one hs
  obtain ⟨Cp2, hCp2_nn, hCp2⟩ := exists_norm_chPow_sub_le (n + 1) (by omega) hr_lo
  set c₂ : ℝ := (n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1))
  have hc₂_nn : 0 ≤ c₂ := by positivity
  refine ⟨c₂ * Cp2 * R ^ n, by positivity, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  rw [← smul_sub, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc₂_nn]
  have hstep : ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1)
      (chPow (n + 1) (by omega) (by linarith)
          (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₁) -
        chPow (n + 1) (by omega) (by linarith)
          (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₂))‖ ≤
      ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
        (chPow (n + 1) (by omega) (by linarith)
            (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₁) -
          chPow (n + 1) (by omega) (by linarith)
            (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₂))‖ := by
    rw [← inclusion_inclusion_eq (by linarith : r - 1 ≤ r) (by linarith : r ≤ s - 1)]
    exact norm_inclusion_apply_le _ _
  have heq : BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
      (chPow (n + 1) (by omega) (by linarith)
          (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₁) -
        chPow (n + 1) (by omega) (by linarith)
          (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₂)) =
      chPow (n + 1) (by omega) hr_lo
          (BesselPotentialSpace.inclusion (by linarith : r ≤ s) u₁) -
        chPow (n + 1) (by omega) hr_lo
          (BesselPotentialSpace.inclusion (by linarith : r ≤ s) u₂) := by
    rw [map_sub, inclusion_chPow (n + 1) (by omega) hr_lo (by linarith : r ≤ s - 1),
      inclusion_chPow (n + 1) (by omega) hr_lo (by linarith : r ≤ s - 1),
      inclusion_inclusion_eq, inclusion_inclusion_eq]
  rw [heq] at hstep
  have hmax : max ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) u₁‖
      ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) u₂‖ ≤ R :=
    max_le ((norm_inclusion_apply_le _ u₁).trans hu₁) ((norm_inclusion_apply_le _ u₂).trans hu₂)
  have hpow := (hCp2 _ _).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax n)
      hCp2_nn) (norm_nonneg _)
  rw [← map_sub] at hpow
  calc c₂ * ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1) _‖
      ≤ c₂ * (Cp2 * R ^ n *
          ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖) :=
        mul_le_mul_of_nonneg_left (hstep.trans hpow) hc₂_nn
    _ = (c₂ * Cp2 * R ^ n) *
          ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by ring

private lemma exists_norm_inclusion_chSource_sub_le_one {n : ℕ} (hn : 1 ≤ n) (h2 : ¬ 2 ≤ n)
    {s : ℝ} (hs : 3 / 2 < s) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u₁ u₂ : H^{s}(ℝ, ℂ), ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
      ‖BesselPotentialSpace.inclusion (by linarith [chStabOrder_lt_sub_one hs] :
            chStabOrder s - 1 ≤ s - 1) (chSource n hn hs u₁ - chSource n hn hs u₂)‖ ≤
        C * ‖BesselPotentialSpace.inclusion
          (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) (u₁ - u₂)‖ := by
  set r : ℝ := chStabOrder s
  have hr_lo : 1 / 2 < r := one_half_lt_chStabOrder hs
  have hr_hi : r < 1 := chStabOrder_lt_one s
  have hr_lt : r < s - 1 := chStabOrder_lt_sub_one hs
  have hs1_gt : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) :=
    FractionalSobolev.finrank_real_lt_two_mul (by linarith)
  obtain ⟨Cneg, hCneg_pos, hneg⟩ := exists_norm_besselMul_sub_one_le hr_lo hr_hi.le
  obtain ⟨Cpoly, hCpoly_nn, hpoly⟩ := exists_norm_inclusion_chSource_poly_sub_le (n := n) hs hR
  set C₁ : ℝ := (1 / 2 : ℝ) * (Cneg * (4 * Real.pi * R) * (2 * Real.pi))
  refine ⟨C₁ + Cpoly, by positivity, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  set ux₁ := besselLineDerivCLM s (1 : ℝ) u₁
  set ux₂ := besselLineDerivCLM s (1 : ℝ) u₂
  have hsplit : chSource n hn hs u₁ - chSource n hn hs u₂ =
      (((1 : ℝ) / 2 : ℝ) : ℂ) • besselMul hs1_gt (ux₁ + ux₂) (ux₁ - ux₂) +
      (((((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) •
          chPow (n + 1) (by omega) (by linarith)
            (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₁)) -
        ((((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) •
          chPow (n + 1) (by omega) (by linarith)
            (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₂))) := by
    rw [chSource_def, chSource_def]
    simp only [h2, ↓reduceDIte, ← besselMul_sq_sub_sq hs1_gt ux₁ ux₂, smul_sub]
    abel
  have hux_sum : ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) (ux₁ + ux₂)‖ ≤
      4 * Real.pi * R := by
    refine (norm_inclusion_apply_le _ _).trans ((norm_add_le _ _).trans ?_)
    have h1 := (norm_besselLineDerivCLM_one_le s u₁).trans
      (mul_le_mul_of_nonneg_left hu₁ (by positivity))
    have h2' := (norm_besselLineDerivCLM_one_le s u₂).trans
      (mul_le_mul_of_nonneg_left hu₂ (by positivity))
    linarith
  have hux_diff : ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1) (ux₁ - ux₂)‖ ≤
      2 * Real.pi * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by
    rw [show ux₁ - ux₂ = besselLineDerivCLM s (1 : ℝ) (u₁ - u₂) from (map_sub _ u₁ u₂).symm,
      inclusion_besselLineDerivCLM (by linarith : r ≤ s)]
    exact norm_besselLineDerivCLM_one_le r _
  rw [hsplit, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  have ht1 : ‖(((1 : ℝ) / 2 : ℝ) : ℂ) •
      BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1)
        (besselMul hs1_gt (ux₁ + ux₂) (ux₁ - ux₂))‖ ≤
      C₁ * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by
    have hhalf : ‖(((1 : ℝ) / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [norm_smul, hhalf]
    have hprod_le : ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1)
        (besselMul hs1_gt (ux₁ + ux₂) (ux₁ - ux₂))‖ ≤
        Cneg * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) (ux₁ + ux₂)‖ *
          ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1) (ux₁ - ux₂)‖ := by
      rw [← besselMulSubOneCLM_inclusion hr_lo hr_hi.le hr_lt.le]
      exact hneg _ _
    have h1 : Cneg * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) (ux₁ + ux₂)‖ *
          ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1) (ux₁ - ux₂)‖ ≤
        Cneg * (4 * Real.pi * R) *
          (2 * Real.pi * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖) := by
      gcongr
    calc (1 / 2 : ℝ) * ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1)
            (besselMul hs1_gt (ux₁ + ux₂) (ux₁ - ux₂))‖
        ≤ (1 / 2 : ℝ) * (Cneg * (4 * Real.pi * R) *
            (2 * Real.pi * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖)) :=
          mul_le_mul_of_nonneg_left (hprod_le.trans h1) (by norm_num)
      _ = C₁ * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by
          simp only [C₁]; ring
  have h2_le := hpoly u₁ u₂ hu₁ hu₂
  linarith

private lemma exists_norm_inclusion_chSource_sub_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u₁ u₂ : H^{s}(ℝ, ℂ), ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
      ‖BesselPotentialSpace.inclusion (by linarith [chStabOrder_lt_sub_one hs] :
            chStabOrder s - 1 ≤ s - 1) (chSource n hn hs u₁ - chSource n hn hs u₂)‖ ≤
        C * ‖BesselPotentialSpace.inclusion
          (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) (u₁ - u₂)‖ := by
  by_cases h2 : 2 ≤ n
  · set r : ℝ := chStabOrder s
    have hr_lo : 1 / 2 < r := one_half_lt_chStabOrder hs
    have hr_hi : r < 1 := chStabOrder_lt_one s
    have hr_lt : r < s - 1 := chStabOrder_lt_sub_one hs
    have hs1_gt : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) :=
      FractionalSobolev.finrank_real_lt_two_mul (by linarith)
    have hr_gt : (Module.finrank ℝ ℝ : ℝ) < 2 * r :=
      FractionalSobolev.finrank_real_lt_two_mul hr_lo
    obtain ⟨Cneg, hCneg_pos, hneg⟩ := exists_norm_besselMul_sub_one_le hr_lo hr_hi.le
    obtain ⟨Cpoly, hCpoly_nn, hpoly⟩ := exists_norm_inclusion_chSource_poly_sub_le (n := n) hs hR
    obtain ⟨Cp1, hCp1_nn, hCp1⟩ :=
      exists_norm_chPow_le (n - 1) (by omega) (by linarith : 1 / 2 < s - 1)
    obtain ⟨Cl1, hCl1_nn, hCl1⟩ := exists_norm_chPow_sub_le (n - 1) (by omega) hr_lo
    set M_r : ℝ := ‖besselMul (E := ℝ) hr_gt‖
    set M_s : ℝ := ‖besselMul (E := ℝ) hs1_gt‖
    set C₁ : ℝ := ((n : ℝ) / 2) *
      (M_r * Cl1 * R ^ (n - 2) * (M_s * (2 * Real.pi * R) ^ 2) +
        Cneg * (M_s * (Cp1 * R ^ (n - 1)) * (4 * Real.pi * R)) * (2 * Real.pi))
    refine ⟨C₁ + Cpoly, by positivity, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
    set ux₁ := besselLineDerivCLM s (1 : ℝ) u₁
    set ux₂ := besselLineDerivCLM s (1 : ℝ) u₂
    set p₁ := chPow (n - 1) (by omega) (by linarith : 1 / 2 < s - 1)
      (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₁)
    set p₂ := chPow (n - 1) (by omega) (by linarith : 1 / 2 < s - 1)
      (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₂)
    have hsplit : chSource n hn hs u₁ - chSource n hn hs u₂ =
        (((n : ℝ) / 2 : ℝ) : ℂ) •
          (besselMul hs1_gt p₁ (besselMul hs1_gt ux₁ ux₁) -
            besselMul hs1_gt p₂ (besselMul hs1_gt ux₂ ux₂)) +
        (((((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) •
            chPow (n + 1) (by omega) (by linarith)
              (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₁)) -
          ((((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) •
            chPow (n + 1) (by omega) (by linarith)
              (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u₂))) := by
      rw [chSource_def, chSource_def]
      simp only [h2, ↓reduceDIte, smul_sub]
      abel
    have hprod_split :
        besselMul hs1_gt p₁ (besselMul hs1_gt ux₁ ux₁) -
          besselMul hs1_gt p₂ (besselMul hs1_gt ux₂ ux₂) =
        besselMul hs1_gt (p₁ - p₂) (besselMul hs1_gt ux₁ ux₁) +
          besselMul hs1_gt (besselMul hs1_gt p₂ (ux₁ + ux₂)) (ux₁ - ux₂) := by
      have hsq := besselMul_sq_sub_sq hs1_gt ux₁ ux₂
      rw [← besselMul_assoc hs1_gt p₂ (ux₁ + ux₂) (ux₁ - ux₂), ← hsq]
      simp only [map_sub, sub_apply]
      abel
    have hux₁_bd : ‖ux₁‖ ≤ 2 * Real.pi * R :=
      (norm_besselLineDerivCLM_one_le s u₁).trans
        (mul_le_mul_of_nonneg_left hu₁ (by positivity))
    have hux₂_bd : ‖ux₂‖ ≤ 2 * Real.pi * R :=
      (norm_besselLineDerivCLM_one_le s u₂).trans
        (mul_le_mul_of_nonneg_left hu₂ (by positivity))
    have htermA : ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1)
        (besselMul hs1_gt (p₁ - p₂) (besselMul hs1_gt ux₁ ux₁))‖ ≤
        (M_r * Cl1 * R ^ (n - 2) * (M_s * (2 * Real.pi * R) ^ 2)) *
          ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by
      have h1 : ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1)
          (besselMul hs1_gt (p₁ - p₂) (besselMul hs1_gt ux₁ ux₁))‖ ≤
          ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
            (besselMul hs1_gt (p₁ - p₂) (besselMul hs1_gt ux₁ ux₁))‖ := by
        rw [← inclusion_inclusion_eq (by linarith : r - 1 ≤ r) (by linarith : r ≤ s - 1)]
        exact norm_inclusion_apply_le _ _
      rw [TauCeti.inclusion_besselMul hr_gt (by linarith : r ≤ s - 1)] at h1
      have hpdiff : BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) (p₁ - p₂) =
          chPow (n - 1) (by omega) hr_lo
              (BesselPotentialSpace.inclusion (by linarith : r ≤ s) u₁) -
            chPow (n - 1) (by omega) hr_lo
              (BesselPotentialSpace.inclusion (by linarith : r ≤ s) u₂) := by
        rw [map_sub, inclusion_chPow (n - 1) (by omega) hr_lo (by linarith : r ≤ s - 1),
          inclusion_chPow (n - 1) (by omega) hr_lo (by linarith : r ≤ s - 1),
          inclusion_inclusion_eq, inclusion_inclusion_eq]
      have hmax : max ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) u₁‖
          ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) u₂‖ ≤ R :=
        max_le ((norm_inclusion_apply_le _ u₁).trans hu₁) ((norm_inclusion_apply_le _ u₂).trans hu₂)
      have hpdiff_bd : ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) (p₁ - p₂)‖ ≤
          Cl1 * R ^ (n - 2) * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by
        rw [hpdiff]
        have hlip := hCl1 (BesselPotentialSpace.inclusion (by linarith : r ≤ s) u₁)
          (BesselPotentialSpace.inclusion (by linarith : r ≤ s) u₂)
        rw [show n - 1 - 1 = n - 2 by omega, ← map_sub] at hlip
        exact hlip.trans <| mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax (n - 2)) hCl1_nn)
          (norm_nonneg _)
      have hux2_bd : ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
          (besselMul hs1_gt ux₁ ux₁)‖ ≤ M_s * (2 * Real.pi * R) ^ 2 := by
        refine (norm_inclusion_apply_le _ _).trans ?_
        calc ‖besselMul hs1_gt ux₁ ux₁‖
            ≤ M_s * ‖ux₁‖ * ‖ux₁‖ := ContinuousLinearMap.le_opNorm₂ (besselMul hs1_gt) ux₁ ux₁
          _ ≤ M_s * (2 * Real.pi * R) * (2 * Real.pi * R) := by gcongr
          _ = M_s * (2 * Real.pi * R) ^ 2 := by ring
      calc ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1)
              (besselMul hs1_gt (p₁ - p₂) (besselMul hs1_gt ux₁ ux₁))‖
          ≤ M_r * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1) (p₁ - p₂)‖ *
              ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
                (besselMul hs1_gt ux₁ ux₁)‖ :=
            h1.trans (ContinuousLinearMap.le_opNorm₂ (besselMul hr_gt) _ _)
        _ ≤ M_r * (Cl1 * R ^ (n - 2) *
              ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖) *
              (M_s * (2 * Real.pi * R) ^ 2) := by gcongr
        _ = (M_r * Cl1 * R ^ (n - 2) * (M_s * (2 * Real.pi * R) ^ 2)) *
              ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by ring
    have htermB : ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1)
        (besselMul hs1_gt (besselMul hs1_gt p₂ (ux₁ + ux₂)) (ux₁ - ux₂))‖ ≤
        (Cneg * (M_s * (Cp1 * R ^ (n - 1)) * (4 * Real.pi * R)) * (2 * Real.pi)) *
          ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by
      have hg_bd : ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
          (besselMul hs1_gt p₂ (ux₁ + ux₂))‖ ≤
          M_s * (Cp1 * R ^ (n - 1)) * (4 * Real.pi * R) := by
        refine (norm_inclusion_apply_le _ _).trans ?_
        have hp₂_bd : ‖p₂‖ ≤ Cp1 * R ^ (n - 1) := (hCp1 _).trans <|
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) ((norm_inclusion_apply_le _ u₂).trans hu₂) _) hCp1_nn
        have hsum_bd : ‖ux₁ + ux₂‖ ≤ 4 * Real.pi * R :=
          (norm_add_le _ _).trans (by linarith)
        calc ‖besselMul hs1_gt p₂ (ux₁ + ux₂)‖
            ≤ M_s * ‖p₂‖ * ‖ux₁ + ux₂‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ M_s * (Cp1 * R ^ (n - 1)) * (4 * Real.pi * R) := by gcongr
      have hv_bd : ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1) (ux₁ - ux₂)‖ ≤
          2 * Real.pi * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by
        rw [show ux₁ - ux₂ = besselLineDerivCLM s (1 : ℝ) (u₁ - u₂) from (map_sub _ u₁ u₂).symm,
          inclusion_besselLineDerivCLM (by linarith : r ≤ s)]
        exact norm_besselLineDerivCLM_one_le r _
      calc ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1)
              (besselMul hs1_gt (besselMul hs1_gt p₂ (ux₁ + ux₂)) (ux₁ - ux₂))‖
          ≤ Cneg * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
                (besselMul hs1_gt p₂ (ux₁ + ux₂))‖ *
              ‖BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1) (ux₁ - ux₂)‖ := by
            rw [← besselMulSubOneCLM_inclusion hr_lo hr_hi.le hr_lt.le]
            exact hneg _ _
        _ ≤ Cneg * (M_s * (Cp1 * R ^ (n - 1)) * (4 * Real.pi * R)) *
              (2 * Real.pi * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖) :=
            by gcongr
        _ = (Cneg * (M_s * (Cp1 * R ^ (n - 1)) * (4 * Real.pi * R)) * (2 * Real.pi)) *
              ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by ring
    rw [hsplit, map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖(((n : ℝ) / 2 : ℝ) : ℂ) •
        BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1)
          (besselMul hs1_gt p₁ (besselMul hs1_gt ux₁ ux₁) -
            besselMul hs1_gt p₂ (besselMul hs1_gt ux₂ ux₂))‖ ≤
        C₁ * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by
      rw [hprod_split, map_add, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)]
      have hadd := (norm_add_le _ _).trans (add_le_add htermA htermB)
      calc ((n : ℝ) / 2) * ‖_‖
          ≤ ((n : ℝ) / 2) * (_ * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ +
              _ * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖) :=
            mul_le_mul_of_nonneg_left hadd (by positivity)
        _ = C₁ * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) (u₁ - u₂)‖ := by
            simp only [C₁]; ring
    have h2_le := hpoly u₁ u₂ hu₁ hu₂
    linarith
  · exact exists_norm_inclusion_chSource_sub_le_one hn h2 hs hR

/-- **Nonlocal `H^r` Lipschitz estimate**: on any bounded ball `‖u‖_{H^s} ≤ R` (`3 / 2 < s`), the
nonlocal Camassa–Holm operator `chNonlocal` is Lipschitz in `H^r(ℝ, ℂ)` with `r = chStabOrder s`. -/
theorem exists_norm_inclusion_chNonlocal_sub_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u₁ u₂ : H^{s}(ℝ, ℂ), ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
      ‖BesselPotentialSpace.inclusion
          (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s)
          (chNonlocal n hn hs u₁ - chNonlocal n hn hs u₂)‖ ≤
        C * ‖BesselPotentialSpace.inclusion
          (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) (u₁ - u₂)‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_inclusion_chSource_sub_le hn hs hR
  refine ⟨C, hC0, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  have heq : BesselPotentialSpace.inclusion
      (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s)
      (chNonlocal n hn hs u₁ - chNonlocal n hn hs u₂) =
      -(helmholtzDerivCLM (chStabOrder s)
        (BesselPotentialSpace.inclusion
          (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s - 1 ≤ s - 1)
          (chSource n hn hs u₁ - chSource n hn hs u₂))) := by
    rw [chNonlocal_def, chNonlocal_def, show -(helmholtzDerivCLM s (chSource n hn hs u₁)) -
        -(helmholtzDerivCLM s (chSource n hn hs u₂)) =
        -(helmholtzDerivCLM s (chSource n hn hs u₁ - chSource n hn hs u₂)) by
      rw [map_sub]; abel]
    rw [map_neg, inclusion_helmholtzDerivCLM]
  rw [heq, norm_neg]
  calc ‖helmholtzDerivCLM (chStabOrder s)
          (BesselPotentialSpace.inclusion _ (chSource n hn hs u₁ - chSource n hn hs u₂))‖
      ≤ ‖helmholtzDerivCLM (chStabOrder s)‖ *
          ‖BesselPotentialSpace.inclusion _ (chSource n hn hs u₁ - chSource n hn hs u₂)‖ :=
        (helmholtzDerivCLM _).le_opNorm _
    _ ≤ 1 * ‖BesselPotentialSpace.inclusion _ (chSource n hn hs u₁ - chSource n hn hs u₂)‖ :=
        mul_le_mul_of_nonneg_right (norm_helmholtzDerivCLM_le _) (norm_nonneg _)
    _ = ‖BesselPotentialSpace.inclusion _ (chSource n hn hs u₁ - chSource n hn hs u₂)‖ := one_mul _
    _ ≤ C * ‖BesselPotentialSpace.inclusion _ (u₁ - u₂)‖ := hC u₁ u₂ hu₁ hu₂

/-! ### 3. Unified `H^r` Energy Stability and Cauchy Estimate -/

private lemma exists_hr_flux_inner_bound {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ (M₁ M₂ : ℝ), 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → 0 ≤ ε₂ → ∀ u₁ u₂ : H^{s}(ℝ, ℂ),
        ‖u₁‖ ≤ R → ‖u₂‖ ≤ R → TauCeti.besselConj (by linarith) u₁ = u₁ →
        |(⟪(BesselPotentialSpace.inclusion
              (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) (u₁ - u₂)).toLp,
            (BesselPotentialSpace.inclusion
              (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s - 1)
              (chMollFluxSub1 n hn hs ε₁ u₁ - chMollFluxSub1 n hn hs ε₂ u₂)).toLp⟫_ℂ).re| ≤
          M₁ * ‖BesselPotentialSpace.inclusion
              (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) (u₁ - u₂)‖ ^ 2 +
            M₂ * ‖BesselPotentialSpace.inclusion
              (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) (u₁ - u₂)‖ *
              (ε₁ ^ chStabExp s + ε₂ ^ chStabExp s) := by
  set r : ℝ := chStabOrder s
  set σ : ℝ := chStabExp s
  have hr_lo : 1 / 2 < r := one_half_lt_chStabOrder hs
  have hr_hi : r < 1 := chStabOrder_lt_one s
  have hr_lt : r < s - 1 := chStabOrder_lt_sub_one hs
  have hσ_pos : 0 < σ := chStabExp_pos hs
  have hrσ : r + σ ≤ s - 1 := chStabOrder_add_chStabExp_le s
  have hr_gt : (Module.finrank ℝ ℝ : ℝ) < 2 * r := FractionalSobolev.finrank_real_lt_two_mul hr_lo
  have hs1_gt : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) :=
    FractionalSobolev.finrank_real_lt_two_mul (by linarith)
  have hs0_gt : (Module.finrank ℝ ℝ : ℝ) < 2 * s :=
    FractionalSobolev.finrank_real_lt_two_mul (by linarith)
  obtain ⟨Cp, hCp_nn, hCp⟩ := exists_norm_chPow_le n hn (by linarith : 1 / 2 < s)
  obtain ⟨Cl, hCl_nn, hCl⟩ := exists_norm_chPow_sub_le n hn hr_lo
  obtain ⟨Ccomm, hCcomm_pos, hcomm⟩ :=
    exists_norm_bessel_commutator_deriv_le (by linarith : 0 ≤ r) hr_hi.le hs
      (by linarith : r + 1 ≤ s)
  set M_r : ℝ := ‖besselMul (E := ℝ) hr_gt‖
  set M_s : ℝ := ‖besselMul (E := ℝ) hs1_gt‖
  set C₀_s1 : ℝ := ‖toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs1_gt‖
  have hMr_nn : 0 ≤ M_r := norm_nonneg (besselMul (E := ℝ) hr_gt)
  have hMs_nn : 0 ≤ M_s := norm_nonneg (besselMul (E := ℝ) hs1_gt)
  have hC0_nn : 0 ≤ C₀_s1 := norm_nonneg (toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs1_gt)
  set A_c : ℝ := M_s * (Cp * R ^ n) * (2 * Real.pi * R)
  set B_c : ℝ := M_r * (Cp * R ^ n) * (2 * Real.pi * R)
  set C_lip : ℝ := M_r * (Cl * R ^ (n - 1)) * (2 * Real.pi * R)
  set C_cm : ℝ := Ccomm * (Cp * R ^ n)
  set C_ibp : ℝ := (1 / 2 : ℝ) * (C₀_s1 * (2 * Real.pi * (Cp * R ^ n)))
  refine ⟨C_lip + C_cm + C_ibp, A_c + B_c, by positivity, by positivity,
    fun {ε₁ ε₂} hε₁ hε₂ u₁ u₂ hu₁ hu₂ hu₁_real ↦ ?_⟩
  set w : H^{s}(ℝ, ℂ) := u₁ - u₂
  set w_r : H^{r}(ℝ, ℂ) := BesselPotentialSpace.inclusion (by linarith : r ≤ s) w
  set p₁ : H^{s}(ℝ, ℂ) := chPow n hn (by linarith) u₁
  set p₂ : H^{s}(ℝ, ℂ) := chPow n hn (by linarith) u₂
  set ux₁ : H^{s - 1}(ℝ, ℂ) := besselLineDerivCLM s (1 : ℝ) u₁
  set ux₂ : H^{s - 1}(ℝ, ℂ) := besselLineDerivCLM s (1 : ℝ) u₂
  set q₁ : H^{s - 1}(ℝ, ℂ) := besselMul hs1_gt
    (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) p₁) (kmMollCLM (s - 1) ε₁ ux₁)
  set q₂ : H^{s - 1}(ℝ, ℂ) := besselMul hs1_gt
    (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) p₂) (kmMollCLM (s - 1) ε₂ ux₂)
  set inc_r1 : H^{s - 1}(ℝ, ℂ) →L[ℂ] H^{r}(ℝ, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
  set inc_r : H^{s}(ℝ, ℂ) →L[ℂ] H^{r}(ℝ, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : r ≤ s)
  have hp₁_bd : ‖p₁‖ ≤ Cp * R ^ n :=
    (hCp u₁).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu₁ n) hCp_nn)
  have hp₂_bd : ‖p₂‖ ≤ Cp * R ^ n :=
    (hCp u₂).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu₂ n) hCp_nn)
  have hux₁_bd : ‖ux₁‖ ≤ 2 * Real.pi * R :=
    (norm_besselLineDerivCLM_one_le s u₁).trans (mul_le_mul_of_nonneg_left hu₁ (by positivity))
  have hux₂_bd : ‖ux₂‖ ≤ 2 * Real.pi * R :=
    (norm_besselLineDerivCLM_one_le s u₂).trans (mul_le_mul_of_nonneg_left hu₂ (by positivity))
  have hq₁_eq : inc_r1 q₁ = besselMul hr_gt (inc_r p₁) (kmMollCLM r ε₁ (inc_r1 ux₁)) := by
    simp only [q₁, inc_r1, inc_r]
    rw [TauCeti.inclusion_besselMul hr_gt (by linarith : r ≤ s - 1), inclusion_inclusion_eq,
      TauCeti.inclusion_kmMollCLM (by linarith : r ≤ s - 1)]
  have hq₂_eq : inc_r1 q₂ = besselMul hr_gt (inc_r p₂) (kmMollCLM r ε₂ (inc_r1 ux₂)) := by
    simp only [q₂, inc_r1, inc_r]
    rw [TauCeti.inclusion_besselMul hr_gt (by linarith : r ≤ s - 1), inclusion_inclusion_eq,
      TauCeti.inclusion_kmMollCLM (by linarith : r ≤ s - 1)]
  set T_A1 : H^{r}(ℝ, ℂ) := inc_r1 q₁ - kmMollCLM r ε₁ (inc_r1 q₁)
  set T_A2 : H^{r}(ℝ, ℂ) := inc_r1 q₂ - kmMollCLM r ε₂ (inc_r1 q₂)
  set T_B1 : H^{r}(ℝ, ℂ) := besselMul hr_gt (inc_r p₁) (inc_r1 ux₁ - kmMollCLM r ε₁ (inc_r1 ux₁))
  set T_B2 : H^{r}(ℝ, ℂ) := besselMul hr_gt (inc_r p₂) (inc_r1 ux₂ - kmMollCLM r ε₂ (inc_r1 ux₂))
  set T_C : H^{r}(ℝ, ℂ) := besselMul hr_gt (inc_r p₁ - inc_r p₂) (inc_r1 ux₂)
  set T_D : H^{r}(ℝ, ℂ) := besselMul hr_gt (inc_r p₁) (inc_r1 (besselLineDerivCLM s (1 : ℝ) w))
  have hflux_eq : inc_r1 (chMollFluxSub1 n hn hs ε₁ u₁ - chMollFluxSub1 n hn hs ε₂ u₂) =
      (-T_A1 + T_A2 - T_B1 + T_B2 + T_C) + T_D := by
    have h1 : inc_r1 (chMollFluxSub1 n hn hs ε₁ u₁) = kmMollCLM r ε₁ (inc_r1 q₁) := by
      rw [chMollFluxSub1_def]
      exact TauCeti.inclusion_kmMollCLM (by linarith : r ≤ s - 1) ε₁ q₁
    have h2 : inc_r1 (chMollFluxSub1 n hn hs ε₂ u₂) = kmMollCLM r ε₂ (inc_r1 q₂) := by
      rw [chMollFluxSub1_def]
      exact TauCeti.inclusion_kmMollCLM (by linarith : r ≤ s - 1) ε₂ q₂
    have hdw : inc_r1 (besselLineDerivCLM s (1 : ℝ) w) = inc_r1 ux₁ - inc_r1 ux₂ := by
      simp only [w, ux₁, ux₂, map_sub]
    rw [map_sub, h1, h2]
    dsimp only [T_A1, T_A2, T_B1, T_B2, T_C, T_D]
    rw [hdw, map_sub, map_sub, map_sub, sub_apply, map_sub, ← hq₁_eq, ← hq₂_eq]
    abel
  have hA1 : ‖T_A1‖ ≤ A_c * ε₁ ^ σ := by
    have hq₁_bd : ‖q₁‖ ≤ A_c := by
      calc ‖q₁‖ ≤ M_s * ‖BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) p₁‖ *
              ‖kmMollCLM (s - 1) ε₁ ux₁‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ M_s * (Cp * R ^ n) * (2 * Real.pi * R) := by
            have h1 := (norm_inclusion_apply_le (sub_le_self s zero_le_one) p₁).trans hp₁_bd
            have h2 := (norm_kmMollCLM_apply_le (s - 1) ε₁ ux₁).trans hux₁_bd
            gcongr
        _ = A_c := rfl
    calc ‖T_A1‖ ≤ ε₁ ^ σ * ‖BesselPotentialSpace.inclusion hrσ q₁‖ :=
          norm_sub_kmMollCLM_inclusion_le (by linarith : r ≤ s - 1) hσ_pos.le hrσ hε₁ q₁
      _ ≤ ε₁ ^ σ * A_c := mul_le_mul_of_nonneg_left ((norm_inclusion_apply_le hrσ q₁).trans hq₁_bd)
          (Real.rpow_nonneg hε₁ σ)
      _ = A_c * ε₁ ^ σ := mul_comm _ _
  have hA2 : ‖T_A2‖ ≤ A_c * ε₂ ^ σ := by
    have hq₂_bd : ‖q₂‖ ≤ A_c := by
      calc ‖q₂‖ ≤ M_s * ‖BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) p₂‖ *
              ‖kmMollCLM (s - 1) ε₂ ux₂‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ M_s * (Cp * R ^ n) * (2 * Real.pi * R) := by
            have h1 := (norm_inclusion_apply_le (sub_le_self s zero_le_one) p₂).trans hp₂_bd
            have h2 := (norm_kmMollCLM_apply_le (s - 1) ε₂ ux₂).trans hux₂_bd
            gcongr
        _ = A_c := rfl
    calc ‖T_A2‖ ≤ ε₂ ^ σ * ‖BesselPotentialSpace.inclusion hrσ q₂‖ :=
          norm_sub_kmMollCLM_inclusion_le (by linarith : r ≤ s - 1) hσ_pos.le hrσ hε₂ q₂
      _ ≤ ε₂ ^ σ * A_c := mul_le_mul_of_nonneg_left ((norm_inclusion_apply_le hrσ q₂).trans hq₂_bd)
          (Real.rpow_nonneg hε₂ σ)
      _ = A_c * ε₂ ^ σ := mul_comm _ _
  have hB1 : ‖T_B1‖ ≤ B_c * ε₁ ^ σ := by
    have hm1 :=
      (norm_sub_kmMollCLM_inclusion_le (by linarith : r ≤ s - 1) hσ_pos.le hrσ hε₁ ux₁).trans
        (mul_le_mul_of_nonneg_left ((norm_inclusion_apply_le hrσ ux₁).trans hux₁_bd)
          (Real.rpow_nonneg hε₁ σ))
    calc ‖T_B1‖ ≤ M_r * ‖inc_r p₁‖ * ‖inc_r1 ux₁ - kmMollCLM r ε₁ (inc_r1 ux₁)‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ M_r * (Cp * R ^ n) * (ε₁ ^ σ * (2 * Real.pi * R)) := by
          have hp := (norm_inclusion_apply_le (by linarith : r ≤ s) p₁).trans hp₁_bd
          gcongr
      _ = B_c * ε₁ ^ σ := by simp only [B_c]; ring
  have hB2 : ‖T_B2‖ ≤ B_c * ε₂ ^ σ := by
    have hm2 :=
      (norm_sub_kmMollCLM_inclusion_le (by linarith : r ≤ s - 1) hσ_pos.le hrσ hε₂ ux₂).trans
        (mul_le_mul_of_nonneg_left ((norm_inclusion_apply_le hrσ ux₂).trans hux₂_bd)
          (Real.rpow_nonneg hε₂ σ))
    calc ‖T_B2‖ ≤ M_r * ‖inc_r p₂‖ * ‖inc_r1 ux₂ - kmMollCLM r ε₂ (inc_r1 ux₂)‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ M_r * (Cp * R ^ n) * (ε₂ ^ σ * (2 * Real.pi * R)) := by
          have hp := (norm_inclusion_apply_le (by linarith : r ≤ s) p₂).trans hp₂_bd
          gcongr
      _ = B_c * ε₂ ^ σ := by simp only [B_c]; ring
  have hC : ‖T_C‖ ≤ C_lip * ‖w_r‖ := by
    have hpdiff : inc_r p₁ - inc_r p₂ =
        chPow n hn hr_lo (inc_r u₁) - chPow n hn hr_lo (inc_r u₂) := by
      simp only [p₁, p₂, inc_r]
      rw [inclusion_chPow n hn hr_lo (by linarith : r ≤ s),
        inclusion_chPow n hn hr_lo (by linarith : r ≤ s)]
    have hmax : max ‖inc_r u₁‖ ‖inc_r u₂‖ ≤ R :=
      max_le ((norm_inclusion_apply_le _ u₁).trans hu₁) ((norm_inclusion_apply_le _ u₂).trans hu₂)
    have hlip : ‖inc_r p₁ - inc_r p₂‖ ≤ Cl * R ^ (n - 1) * ‖w_r‖ := by
      rw [hpdiff]
      have h1 := hCl (inc_r u₁) (inc_r u₂)
      rw [← map_sub] at h1
      exact h1.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax (n - 1)) hCl_nn)
        (norm_nonneg _)
    calc ‖T_C‖ ≤ M_r * ‖inc_r p₁ - inc_r p₂‖ * ‖inc_r1 ux₂‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ M_r * (Cl * R ^ (n - 1) * ‖w_r‖) * (2 * Real.pi * R) := by
          have h2 := (norm_inclusion_apply_le (by linarith : r ≤ s - 1) ux₂).trans hux₂_bd
          gcongr
      _ = C_lip * ‖w_r‖ := by simp only [C_lip]; ring
  have hrest_bd : ‖-T_A1 + T_A2 - T_B1 + T_B2 + T_C‖ ≤
      C_lip * ‖w_r‖ + (A_c + B_c) * (ε₁ ^ σ + ε₂ ^ σ) := by
    have h1 := norm_add_le (-T_A1 + T_A2 - T_B1 + T_B2) T_C
    have h2 := norm_add_le (-T_A1 + T_A2 - T_B1) T_B2
    have h3 := norm_sub_le (-T_A1 + T_A2) T_B1
    have h4 := norm_add_le (-T_A1) T_A2
    rw [norm_neg] at h4
    linarith
  have hD_bd : |(⟪w_r.toLp, T_D.toLp⟫_ℂ).re| ≤ (C_cm + C_ibp) * ‖w_r‖ ^ 2 := by
    set v : H^{1}(ℝ, ℂ) := BesselPotentialSpace.inclusion (by linarith : 1 ≤ s - r)
      (besselPotentialShiftₗᵢ s r 2 w)
    set g : Lp ℂ 2 (volume : Measure ℝ) := c0MulLp1D (toZeroAtInftyCLM hs0_gt p₁)
      (BesselPotentialSpace.inclusion (sub_nonneg.mpr le_rfl)
        (besselLineDerivCLM 1 (1 : ℝ) v)).toLp
    have hsplit_inner : ⟪w_r.toLp, T_D.toLp⟫_ℂ =
        ⟪w_r.toLp, T_D.toLp - g⟫_ℂ + ⟪w_r.toLp, g⟫_ℂ := by
      rw [← inner_add_right, sub_add_cancel]
    have hcomm_bd : ‖T_D.toLp - g‖ ≤ C_cm * ‖w_r‖ := by
      have hT_D : T_D = inc_r1 (besselMul hs1_gt
          (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) p₁)
          (besselLineDerivCLM s (1 : ℝ) w)) := by
        dsimp only [T_D, inc_r1, inc_r]
        rw [TauCeti.inclusion_besselMul hr_gt (by linarith : r ≤ s - 1), inclusion_inclusion_eq]
      have hv_deriv : BesselPotentialSpace.inclusion (sub_nonneg.mpr le_rfl)
            (besselLineDerivCLM 1 (1 : ℝ) v) =
          BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)
            (besselLineDerivCLM (s - r) (1 : ℝ) (besselPotentialShiftₗᵢ s r 2 w)) := by
        dsimp only [v]
        rw [← inclusion_besselLineDerivCLM (by linarith : 1 ≤ s - r), inclusion_inclusion_eq]
      have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] fun x ↦ toZeroAtInftyCLM hs0_gt p₁ x *
          ((BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)
            (besselLineDerivCLM (s - r) (1 : ℝ) (besselPotentialShiftₗᵢ s r 2 w))).toLp :
            ℝ → ℂ) x := by
        simpa only [g, hv_deriv] using coeFn_c0MulLp1D (toZeroAtInftyCLM hs0_gt p₁)
          (BesselPotentialSpace.inclusion (sub_nonneg.mpr le_rfl)
            (besselLineDerivCLM 1 (1 : ℝ) v)).toLp
      have hc := hcomm p₁ w g hg_ae
      rw [← hT_D] at hc
      calc ‖T_D.toLp - g‖ ≤ Ccomm * ‖p₁‖ * ‖w_r‖ := hc
        _ ≤ Ccomm * (Cp * R ^ n) * ‖w_r‖ := by gcongr
        _ = C_cm * ‖w_r‖ := rfl
    have h1 : |(⟪w_r.toLp, T_D.toLp - g⟫_ℂ).re| ≤ C_cm * ‖w_r‖ ^ 2 := by
      calc |(⟪w_r.toLp, T_D.toLp - g⟫_ℂ).re|
          ≤ ‖⟪w_r.toLp, T_D.toLp - g⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖w_r.toLp‖ * ‖T_D.toLp - g‖ := norm_inner_le_norm _ _
        _ = ‖w_r‖ * ‖T_D.toLp - g‖ := by rw [BesselPotentialSpace.norm_toLp_eq]
        _ ≤ ‖w_r‖ * (C_cm * ‖w_r‖) := mul_le_mul_of_nonneg_left hcomm_bd (norm_nonneg _)
        _ = C_cm * ‖w_r‖ ^ 2 := by ring
    have hp₁_real : TauCeti.besselConj (by linarith) p₁ = p₁ := by
      dsimp only [p₁]
      rw [besselConj_chPow, hu₁_real]
    have hw_eq : w_r.toLp = (BesselPotentialSpace.inclusion zero_le_one v).toLp := by
      dsimp only [v, w_r]
      rw [inclusion_inclusion_eq, inclusion_besselPotentialShiftₗᵢ_toLp (by linarith : 0 ≤ s - r) w]
      apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
      change (FourierTransform.fourier
          (BesselPotentialSpace.inclusion (by linarith : r ≤ s) w).toLp : Lp ℂ 2 volume) =
        (FourierTransform.fourier
          (BesselPotentialSpace.inclusion (by linarith : 0 + r ≤ s) w).toLp : Lp ℂ 2 volume)
      apply Lp.ext
      filter_upwards [TauCeti.fourier_inclusion_toLp_ae_eq (by linarith : r ≤ s) w,
        TauCeti.fourier_inclusion_toLp_ae_eq (by linarith : 0 + r ≤ s) w] with ξ h1 h2
      rw [h1, h2, zero_add]
    have h2 : |(⟪w_r.toLp, g⟫_ℂ).re| ≤ C_ibp * ‖w_r‖ ^ 2 := by
      have hibp := abs_re_inner_c0MulLp1D_lineDeriv_le hs hp₁_real v
      rw [← hw_eq, BesselPotentialSpace.norm_toLp_eq] at hibp
      have hdb : ‖toZeroAtInftyCLM hs1_gt (besselLineDerivCLM s (1 : ℝ) p₁)‖ ≤
          C₀_s1 * (2 * Real.pi * (Cp * R ^ n)) := by
        calc ‖toZeroAtInftyCLM hs1_gt (besselLineDerivCLM s (1 : ℝ) p₁)‖
            ≤ C₀_s1 * ‖besselLineDerivCLM s (1 : ℝ) p₁‖ := by
              simpa only [C₀_s1] using
                (toZeroAtInftyCLM hs1_gt).le_opNorm (besselLineDerivCLM s (1 : ℝ) p₁)
          _ ≤ C₀_s1 * (2 * Real.pi * ‖p₁‖) :=
              mul_le_mul_of_nonneg_left (norm_besselLineDerivCLM_one_le s p₁) hC0_nn
          _ ≤ C₀_s1 * (2 * Real.pi * (Cp * R ^ n)) := by gcongr
      calc |(⟪w_r.toLp, g⟫_ℂ).re|
          ≤ (1 / 2) * ‖toZeroAtInftyCLM hs1_gt (besselLineDerivCLM s (1 : ℝ) p₁)‖ * ‖w_r‖ ^ 2 :=
            hibp
        _ ≤ C_ibp * ‖w_r‖ ^ 2 := by
            simp only [C_ibp]
            gcongr
    rw [hsplit_inner, Complex.add_re]
    exact (abs_add_le _ _).trans (by linarith)
  rw [hflux_eq, BesselPotentialSpace.toLp_add, inner_add_right, Complex.add_re]
  have hrest_in : |(⟪w_r.toLp, (-T_A1 + T_A2 - T_B1 + T_B2 + T_C).toLp⟫_ℂ).re| ≤
      C_lip * ‖w_r‖ ^ 2 + (A_c + B_c) * ‖w_r‖ * (ε₁ ^ σ + ε₂ ^ σ) := by
    calc |(⟪w_r.toLp, (-T_A1 + T_A2 - T_B1 + T_B2 + T_C).toLp⟫_ℂ).re|
        ≤ ‖⟪w_r.toLp, (-T_A1 + T_A2 - T_B1 + T_B2 + T_C).toLp⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖w_r.toLp‖ * ‖(-T_A1 + T_A2 - T_B1 + T_B2 + T_C).toLp‖ := norm_inner_le_norm _ _
      _ = ‖w_r‖ * ‖-T_A1 + T_A2 - T_B1 + T_B2 + T_C‖ := by
          rw [BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.norm_toLp_eq]
      _ ≤ ‖w_r‖ * (C_lip * ‖w_r‖ + (A_c + B_c) * (ε₁ ^ σ + ε₂ ^ σ)) :=
          mul_le_mul_of_nonneg_left hrest_bd (norm_nonneg _)
      _ = C_lip * ‖w_r‖ ^ 2 + (A_c + B_c) * ‖w_r‖ * (ε₁ ^ σ + ε₂ ^ σ) := by ring
  exact (abs_add_le _ _).trans (by linarith)

/-- **Unified `H^r` energy stability and Cauchy estimate**: for any two real-valued trajectories
in `H^s(ℝ, ℂ)` (`3 / 2 < s`, `‖uᵢ t‖ ≤ R`) solving the regularized or unregularized generalized
Camassa–Holm evolution (`ε₁, ε₂ ≥ 0`, `|dir| ≤ 1`) on `[0, T]`, their `H^r` difference
(`r = chStabOrder s`, `σ = chStabExp s`) satisfies
`‖u₁ t - u₂ t‖_{H^r}² ≤ exp(K t) (‖u₁ 0 - u₂ 0‖_{H^r}² + C (ε₁^σ + ε₂^σ)² t)`. -/
theorem exists_ch_hr_diff_estimate {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ (K C : ℝ), 0 ≤ K ∧ 0 ≤ C ∧
      ∀ {dir T ε₁ ε₂ : ℝ}, |dir| ≤ 1 → 0 ≤ T → 0 ≤ ε₁ → 0 ≤ ε₂ →
      ∀ {u₁ u₂ : ℝ → H^{s}(ℝ, ℂ)},
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt
          (fun τ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (u₁ τ))
          (chRhsSub1 n hn hs dir ε₁ (u₁ t)) (Set.Icc 0 T) t) →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt
          (fun τ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (u₂ τ))
          (chRhsSub1 n hn hs dir ε₂ (u₂ t)) (Set.Icc 0 T) t) →
        (∀ t ∈ Set.Icc 0 T, ‖u₁ t‖ ≤ R ∧ ‖u₂ t‖ ≤ R) →
        (∀ t ∈ Set.Icc 0 T,
          TauCeti.besselConj (by linarith) (u₁ t) = u₁ t ∧
          TauCeti.besselConj (by linarith) (u₂ t) = u₂ t) →
        ∀ t ∈ Set.Icc 0 T,
          ‖BesselPotentialSpace.inclusion
              (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) (u₁ t - u₂ t)‖ ^ 2 ≤
            Real.exp (K * t) *
              (‖BesselPotentialSpace.inclusion
                  (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s)
                  (u₁ 0 - u₂ 0)‖ ^ 2 +
                C * (ε₁ ^ chStabExp s + ε₂ ^ chStabExp s) ^ 2 * t) := by
  set r : ℝ := chStabOrder s
  set σ : ℝ := chStabExp s
  have hr_lt : r < s - 1 := chStabOrder_lt_sub_one hs
  obtain ⟨Cnl, hCnl_nn, hnl⟩ := exists_norm_inclusion_chNonlocal_sub_le hn hs hR
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hflux⟩ := exists_hr_flux_inner_bound hn hs hR
  set K : ℝ := 2 * (M₁ + Cnl) + 1
  set C : ℝ := M₂ ^ 2
  refine ⟨K, C, by positivity, by positivity,
    fun {dir T ε₁ ε₂} hdir _hT hε₁ hε₂ {u₁ u₂} hu₁ hu₂ hbd hreal ↦ ?_⟩
  let inc_r1 : H^{s - 1}(ℝ, ℂ) →L[ℂ] H^{r}(ℝ, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
  let inc_r : H^{s}(ℝ, ℂ) →L[ℂ] H^{r}(ℝ, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : r ≤ s)
  let W : ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun τ ↦ (inc_r (u₁ τ - u₂ τ)).toLp
  let W' : ℝ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun τ ↦ (inc_r1 (chRhsSub1 n hn hs dir ε₁ (u₁ τ) - chRhsSub1 n hn hs dir ε₂ (u₂ τ))).toLp
  let Lmap : H^{s - 1}(ℝ, ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ r 2).toContinuousLinearEquiv.toContinuousLinearMap.comp
      inc_r1).restrictScalars ℝ
  have hW_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt W (W' τ) (Set.Icc 0 T) τ := fun τ hτ ↦ by
    have hd := Lmap.hasFDerivAt.comp_hasDerivWithinAt τ ((hu₁ τ hτ).sub (hu₂ τ hτ))
    have hfun : (fun σ ↦ Lmap (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (u₁ σ) -
        BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (u₂ σ))) = W := funext fun σ ↦ by
      simp only [W, Lmap, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        BesselPotentialSpace.toLpₗᵢ_apply, inc_r1, inc_r]
      rw [← map_sub, inclusion_inclusion_eq]
    have hval : Lmap (chRhsSub1 n hn hs dir ε₁ (u₁ τ) - chRhsSub1 n hn hs dir ε₂ (u₂ τ)) = W' τ :=
      by
      simp only [W', Lmap, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        BesselPotentialSpace.toLpₗᵢ_apply]
    simpa only [Function.comp_def, Pi.sub_apply, hfun, hval] using hd
  have hE_deriv : ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun σ ↦ ‖inc_r (u₁ σ - u₂ σ)‖ ^ 2)
        (2 * (⟪W τ, W' τ⟫_ℂ).re) (Set.Icc 0 T) τ := fun τ hτ ↦ by
    have h1 := hasDerivWithinAt_norm_sq_lp (hW_deriv τ hτ)
    have hfun : (fun σ ↦ ‖W σ‖ ^ 2) = fun σ ↦ ‖inc_r (u₁ σ - u₂ σ)‖ ^ 2 := funext fun σ ↦ by
      simp only [W, BesselPotentialSpace.norm_toLp_eq]
    rwa [hfun] at h1
  have hE_bd : ∀ τ ∈ Set.Icc 0 T,
      2 * (⟪W τ, W' τ⟫_ℂ).re ≤
        K * ‖inc_r (u₁ τ - u₂ τ)‖ ^ 2 + C * (ε₁ ^ σ + ε₂ ^ σ) ^ 2 := fun τ hτ ↦ by
    set wr := inc_r (u₁ τ - u₂ τ)
    have hrhs_split : inc_r1 (chRhsSub1 n hn hs dir ε₁ (u₁ τ) - chRhsSub1 n hn hs dir ε₂ (u₂ τ)) =
        (dir : ℂ) • (-(inc_r1 (chMollFluxSub1 n hn hs ε₁ (u₁ τ) -
            chMollFluxSub1 n hn hs ε₂ (u₂ τ))) +
          inc_r (chNonlocal n hn hs (u₁ τ) - chNonlocal n hn hs (u₂ τ))) := by
      rw [chRhsSub1_def, chRhsSub1_def, ← smul_sub, map_smul]
      congr 1
      have hsub : (-chMollFluxSub1 n hn hs ε₁ (u₁ τ) +
            BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)
              (chNonlocal n hn hs (u₁ τ))) -
          (-chMollFluxSub1 n hn hs ε₂ (u₂ τ) +
            BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)
              (chNonlocal n hn hs (u₂ τ))) =
          -(chMollFluxSub1 n hn hs ε₁ (u₁ τ) - chMollFluxSub1 n hn hs ε₂ (u₂ τ)) +
            BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)
              (chNonlocal n hn hs (u₁ τ) - chNonlocal n hn hs (u₂ τ)) := by
        rw [map_sub]; abel
      rw [hsub, map_add, map_neg]
      congr 1
      exact inclusion_inclusion_eq _ _ _
    have hre_dir : (⟪W τ, W' τ⟫_ℂ).re =
        dir * (-(⟪wr.toLp, (inc_r1 (chMollFluxSub1 n hn hs ε₁ (u₁ τ) -
            chMollFluxSub1 n hn hs ε₂ (u₂ τ))).toLp⟫_ℂ).re +
          (⟪wr.toLp, (inc_r (chNonlocal n hn hs (u₁ τ) - chNonlocal n hn hs (u₂ τ))).toLp⟫_ℂ).re) :=
      by
      simp only [W, W', wr, hrhs_split, BesselPotentialSpace.toLp_smul,
        BesselPotentialSpace.toLp_add, BesselPotentialSpace.toLp_neg, inner_smul_right,
        inner_add_right, inner_neg_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.add_re, Complex.neg_re]
    have hnl_in : |(⟪wr.toLp,
        (inc_r (chNonlocal n hn hs (u₁ τ) - chNonlocal n hn hs (u₂ τ))).toLp⟫_ℂ).re| ≤
        Cnl * ‖wr‖ ^ 2 := by
      calc |(⟪wr.toLp, (inc_r _).toLp⟫_ℂ).re|
          ≤ ‖⟪wr.toLp, (inc_r _).toLp⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖wr.toLp‖ * ‖(inc_r _).toLp‖ := norm_inner_le_norm _ _
        _ = ‖wr‖ * ‖inc_r (chNonlocal n hn hs (u₁ τ) - chNonlocal n hn hs (u₂ τ))‖ := by
            rw [BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.norm_toLp_eq]
        _ ≤ ‖wr‖ * (Cnl * ‖wr‖) :=
            mul_le_mul_of_nonneg_left (hnl (u₁ τ) (u₂ τ) (hbd τ hτ).1 (hbd τ hτ).2) (norm_nonneg _)
        _ = Cnl * ‖wr‖ ^ 2 := by ring
    have hflux_in : |(⟪wr.toLp, (inc_r1 (chMollFluxSub1 n hn hs ε₁ (u₁ τ) -
        chMollFluxSub1 n hn hs ε₂ (u₂ τ))).toLp⟫_ℂ).re| ≤
        M₁ * ‖wr‖ ^ 2 + M₂ * ‖wr‖ * (ε₁ ^ σ + ε₂ ^ σ) :=
      hflux hε₁ hε₂ (u₁ τ) (u₂ τ) (hbd τ hτ).1 (hbd τ hτ).2 (hreal τ hτ).1
    have habs_tot : |(⟪W τ, W' τ⟫_ℂ).re| ≤
        (M₁ + Cnl) * ‖wr‖ ^ 2 + M₂ * ‖wr‖ * (ε₁ ^ σ + ε₂ ^ σ) := by
      rw [hre_dir, abs_mul]
      have hsum :
          |-(⟪wr.toLp, (inc_r1 (chMollFluxSub1 n hn hs ε₁ (u₁ τ) -
              chMollFluxSub1 n hn hs ε₂ (u₂ τ))).toLp⟫_ℂ).re +
            (⟪wr.toLp, (inc_r (chNonlocal n hn hs (u₁ τ) -
              chNonlocal n hn hs (u₂ τ))).toLp⟫_ℂ).re| ≤
          (M₁ + Cnl) * ‖wr‖ ^ 2 + M₂ * ‖wr‖ * (ε₁ ^ σ + ε₂ ^ σ) :=
        (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hflux_in, hnl_in])
      calc |dir| * |_| ≤ 1 * ((M₁ + Cnl) * ‖wr‖ ^ 2 + M₂ * ‖wr‖ * (ε₁ ^ σ + ε₂ ^ σ)) :=
            mul_le_mul hdir hsum (abs_nonneg _) zero_le_one
        _ = (M₁ + Cnl) * ‖wr‖ ^ 2 + M₂ * ‖wr‖ * (ε₁ ^ σ + ε₂ ^ σ) := one_mul _
    have hle_abs : (⟪W τ, W' τ⟫_ℂ).re ≤ |(⟪W τ, W' τ⟫_ℂ).re| := le_abs_self _
    have hyoung : 2 * (M₂ * ‖wr‖ * (ε₁ ^ σ + ε₂ ^ σ)) ≤
        ‖wr‖ ^ 2 + M₂ ^ 2 * (ε₁ ^ σ + ε₂ ^ σ) ^ 2 := by
      nlinarith [sq_nonneg (‖wr‖ - M₂ * (ε₁ ^ σ + ε₂ ^ σ))]
    simp only [K, C]
    linarith
  exact gronwall_mvt_le (by positivity) (by positivity) hE_deriv hE_bd

/-! ### 4. Uniqueness Corollaries -/

/-- **Uniqueness for strong Bessel solutions**: two bounded real-valued solutions of the
unregularized (`ε = 0`) generalized Camassa–Holm evolution on `[0, T]` with the same initial datum
coincide on `[0, T]`. -/
theorem ch_bessel_unique {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) {dir T R : ℝ}
    (hdir : |dir| ≤ 1) (hT : 0 ≤ T) (hR : 0 ≤ R) {u₁ u₂ : ℝ → H^{s}(ℝ, ℂ)}
    (hu₁ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt
      (fun τ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (u₁ τ))
      (chRhsSub1 n hn hs dir 0 (u₁ t)) (Set.Icc 0 T) t)
    (hu₂ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt
      (fun τ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (u₂ τ))
      (chRhsSub1 n hn hs dir 0 (u₂ t)) (Set.Icc 0 T) t)
    (hbd : ∀ t ∈ Set.Icc 0 T, ‖u₁ t‖ ≤ R ∧ ‖u₂ t‖ ≤ R)
    (hreal : ∀ t ∈ Set.Icc 0 T,
      TauCeti.besselConj (by linarith) (u₁ t) = u₁ t ∧
      TauCeti.besselConj (by linarith) (u₂ t) = u₂ t)
    (h0 : u₁ 0 = u₂ 0) :
    ∀ t ∈ Set.Icc 0 T, u₁ t = u₂ t := by
  obtain ⟨K, C, _, _, hest⟩ := exists_ch_hr_diff_estimate hn hs hR
  intro t ht
  have hle := hest hdir hT le_rfl le_rfl hu₁ hu₂ hbd hreal t ht
  rw [h0, sub_self, map_zero, norm_zero, Real.zero_rpow (chStabExp_pos hs).ne'] at hle
  simp only [zero_pow two_ne_zero, add_zero, mul_zero, zero_mul] at hle
  have hnorm0 : ‖BesselPotentialSpace.inclusion
      (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) (u₁ t - u₂ t)‖ = 0 := by
    nlinarith [norm_nonneg (BesselPotentialSpace.inclusion
      (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) (u₁ t - u₂ t))]
  have hinc0 : BesselPotentialSpace.inclusion
      (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) (u₁ t - u₂ t) =
      BesselPotentialSpace.inclusion
      (by linarith [chStabOrder_lt_sub_one hs] : chStabOrder s ≤ s) 0 := by
    rw [norm_eq_zero.mp hnorm0, map_zero]
  exact sub_eq_zero.mp (inclusion_injective _ hinc0)

/-- **Uniqueness of `L²`-limits of mollified Camassa–Holm sequences**: if two uniformly bounded
real-valued sequences solving the mollified ODE at `ε_k = 1 / (k + 1)` converge pointwise in `L²`
to `A` and `B` on `[0, T]` with `A 0 = B 0`, then `A t = B t` for all `t ∈ [0, T]`. -/
theorem ch_mollified_seq_eq_of_l2_tendsto {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {dir T R : ℝ} (hdir : |dir| ≤ 1) (hT : 0 ≤ T) (hR : 0 ≤ R)
    {a b : ℕ → ℝ → H^{s}(ℝ, ℂ)} {A B : ℝ → H^{s}(ℝ, ℂ)}
    (ha_deriv : ∀ k, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun τ ↦ a k τ)
      (chMollRhs n hn hs dir (1 / ((k : ℝ) + 1)) (by positivity) (a k t)) (Set.Icc 0 T) t)
    (hb_deriv : ∀ k, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun τ ↦ b k τ)
      (chMollRhs n hn hs dir (1 / ((k : ℝ) + 1)) (by positivity) (b k t)) (Set.Icc 0 T) t)
    (ha_bd : ∀ k, ∀ t ∈ Set.Icc 0 T, ‖a k t‖ ≤ R)
    (hb_bd : ∀ k, ∀ t ∈ Set.Icc 0 T, ‖b k t‖ ≤ R)
    (ha_real : ∀ k, ∀ t ∈ Set.Icc 0 T, TauCeti.besselConj (by linarith) (a k t) = a k t)
    (hb_real : ∀ k, ∀ t ∈ Set.Icc 0 T, TauCeti.besselConj (by linarith) (b k t) = b k t)
    (ha_lim : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun k ↦ (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (a k t)).toLp)
        atTop (𝓝 (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (A t)).toLp))
    (hb_lim : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun k ↦ (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (b k t)).toLp)
        atTop (𝓝 (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (B t)).toLp))
    (h0 : A 0 = B 0) :
    ∀ t ∈ Set.Icc 0 T, A t = B t := by
  set r : ℝ := chStabOrder s
  set σ : ℝ := chStabExp s
  have hr0 : 0 ≤ r := by linarith [one_half_lt_chStabOrder hs]
  have hrs : r ≤ s := by linarith [chStabOrder_lt_sub_one hs]
  have hσ_pos : 0 < σ := chStabExp_pos hs
  obtain ⟨K, C, _, _, hest⟩ := exists_ch_hr_diff_estimate hn hs hR
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  have hderiv_sub (f : ℝ → H^{s}(ℝ, ℂ)) (k : ℕ)
      (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f
        (chMollRhs n hn hs dir (ε k) (hε_pos k) (f t)) (Set.Icc 0 T) t)
      (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivWithinAt
        (fun τ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (f τ))
        (chRhsSub1 n hn hs dir (ε k) (f t)) (Set.Icc 0 T) t := by
    have h1 := ((BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)).restrictScalars ℝ
      |>.hasFDerivAt.comp_hasDerivWithinAt t (hf t ht))
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      inclusion_chMollRhs] using h1
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hl2_diff (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      Tendsto (fun k ↦ ‖BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (a k t - b k t)‖)
        atTop (𝓝 ‖BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (A t - B t)‖) := by
    have hsub := ((ha_lim t ht).sub (hb_lim t ht)).norm
    refine hsub.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans ?_
    · rw [← BesselPotentialSpace.toLp_sub, ← map_sub, BesselPotentialSpace.norm_toLp_eq]
    · rw [← BesselPotentialSpace.toLp_sub, ← map_sub, BesselPotentialSpace.norm_toLp_eq]
  have h0_l2 : Tendsto
      (fun k ↦ ‖BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (a k 0 - b k 0)‖)
      atTop (𝓝 0) := by
    have h := hl2_diff 0 h0_mem
    rwa [h0, sub_self, map_zero, norm_zero] at h
  have h0_hr : Tendsto (fun k ↦ ‖BesselPotentialSpace.inclusion hrs (a k 0 - b k 0)‖)
      atTop (𝓝 0) := by
    have hr_lt_s : r < s := by linarith [chStabOrder_lt_sub_one hs]
    have hexp_pos : 0 < 1 - r / s := sub_pos.mpr ((div_lt_one (by linarith)).mpr hr_lt_s)
    have hup_tend : Tendsto (fun k ↦
        ‖BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (a k 0 - b k 0)‖ ^ (1 - r / s) *
          (2 * R) ^ (r / s)) atTop (𝓝 0) := by
      have hrp := (Real.continuousAt_rpow_const 0 (1 - r / s) (Or.inr hexp_pos.le)).tendsto.comp
        h0_l2
      rw [Real.zero_rpow hexp_pos.ne'] at hrp
      simpa only [Function.comp_def, zero_mul] using hrp.mul_const ((2 * R) ^ (r / s))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hup_tend
    have hint := TauCeti.norm_inclusion_le_rpow_mul_rpow hr0 hrs (by linarith : 0 < s)
      (a k 0 - b k 0)
    have hdiff_bd : ‖a k 0 - b k 0‖ ≤ 2 * R :=
      (norm_sub_le _ _).trans (by linarith [ha_bd k 0 h0_mem, hb_bd k 0 h0_mem])
    exact hint.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hdiff_bd (div_nonneg hr0 (by linarith)))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hε_pow : Tendsto (fun k : ℕ ↦ (ε k) ^ σ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (Real.continuousAt_rpow_const 0 σ (Or.inr hσ_pos.le)).tendsto.comp h1
    rwa [Real.zero_rpow hσ_pos.ne'] at h2
  intro t ht
  have hbound (k : ℕ) :
      ‖BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (a k t - b k t)‖ ^ 2 ≤
        Real.exp (K * t) *
          (‖BesselPotentialSpace.inclusion hrs (a k 0 - b k 0)‖ ^ 2 +
            C * ((ε k) ^ σ + (ε k) ^ σ) ^ 2 * t) := by
    have hlow : ‖BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (a k t - b k t)‖ ≤
        ‖BesselPotentialSpace.inclusion hrs (a k t - b k t)‖ := by
      rw [← inclusion_inclusion_eq hr0 hrs]
      exact norm_inclusion_apply_le hr0 _
    have hsq : ‖BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (a k t - b k t)‖ ^ 2 ≤
        ‖BesselPotentialSpace.inclusion hrs (a k t - b k t)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlow 2
    exact hsq.trans <| hest hdir hT (hε_pos k).le (hε_pos k).le
      (hderiv_sub (a k) k (ha_deriv k)) (hderiv_sub (b k) k (hb_deriv k))
      (fun τ hτ ↦ ⟨ha_bd k τ hτ, hb_bd k τ hτ⟩)
      (fun τ hτ ↦ ⟨ha_real k τ hτ, hb_real k τ hτ⟩) t ht
  have hrhs_tend : Tendsto (fun k ↦ Real.exp (K * t) *
      (‖BesselPotentialSpace.inclusion hrs (a k 0 - b k 0)‖ ^ 2 +
        C * ((ε k) ^ σ + (ε k) ^ σ) ^ 2 * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ‖BesselPotentialSpace.inclusion hrs (a k 0 - b k 0)‖ ^ 2)
        atTop (𝓝 0) := by simpa only [zero_pow two_ne_zero] using h0_hr.pow 2
    have h2 : Tendsto (fun k ↦ C * ((ε k) ^ σ + (ε k) ^ σ) ^ 2 * t) atTop (𝓝 0) := by
      simpa only [add_zero, zero_pow two_ne_zero, mul_zero, zero_mul] using
        (((hε_pow.add hε_pow).pow 2).const_mul C).mul_const t
    simpa only [add_zero, mul_zero] using (h1.add h2).const_mul (Real.exp (K * t))
  have hle0 : ‖BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (A t - B t)‖ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto ((hl2_diff t ht).pow 2) hrhs_tend (Eventually.of_forall hbound)
  have hnorm0 : ‖BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (A t - B t)‖ = 0 := by
    nlinarith [norm_nonneg (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (A t - B t))]
  have hinc0 : BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) (A t - B t) =
      BesselPotentialSpace.inclusion (by linarith : 0 ≤ s) 0 := by
    rw [norm_eq_zero.mp hnorm0, map_zero]
  exact sub_eq_zero.mp (inclusion_injective _ hinc0)

/-- **Uniqueness for strong Sobolev solutions (`IsSolution`)**: two strong `H^s(ℝ)` solutions
(`s > 3 / 2`, `n ≥ 1`) of the generalized Camassa–Holm equation sharing the same initial datum
coincide identically on their common existence interval `[0, min T₁ T₂)`. -/
theorem ch_uniqueness_isSolution {n : ℕ} {s T₁ T₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsSolution n s T₁ u₁) (hu₂ : IsSolution n s T₂ u₂)
    (h0 : ∀ x : ℝ, u₁ 0 x = u₂ 0 x) :
    ∀ t ∈ Set.Ico 0 (min T₁ T₂), ∀ x : ℝ, u₁ t x = u₂ t x := by
  have hn : 1 ≤ n := hu₁.one_le
  have hs : 3 / 2 < s := hu₁.three_halves_lt
  have hs0 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s)
  have hs1 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1)
  intro t ht
  have ht₁ : t < T₁ := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht₂ : t < T₂ := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hsub₁ : Set.Icc 0 t ⊆ Set.Ico 0 T₁ := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht₁⟩
  have hsub₂ : Set.Icc 0 t ⊆ Set.Ico 0 T₂ := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht₂⟩
  let U₁ : ℝ → H^{s}(ℝ, ℂ) := fun τ ↦ (hu₁.sobolevCurve τ).toBessel
  let U₂ : ℝ → H^{s}(ℝ, ℂ) := fun τ ↦ (hu₂.sobolevCurve τ).toBessel
  have hU₁_cont : ContinuousOn U₁ (Set.Icc 0 t) :=
    ((RealFracSobolev.toBesselCLM (E := ℝ) (s := s)).continuous.comp_continuousOn
      (hu₁.continuousOn_sobolevCurve.mono hsub₁)).congr
      fun τ _ ↦ (RealFracSobolev.toBesselCLM_apply _).symm
  have hU₂_cont : ContinuousOn U₂ (Set.Icc 0 t) :=
    ((RealFracSobolev.toBesselCLM (E := ℝ) (s := s)).continuous.comp_continuousOn
      (hu₂.continuousOn_sobolevCurve.mono hsub₂)).congr
      fun τ _ ↦ (RealFracSobolev.toBesselCLM_apply _).symm
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc.image_of_continuousOn hU₁_cont).isBounded.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc.image_of_continuousOn hU₂_cont).isBounded.exists_norm_le
  set R : ℝ := max (max R₁ R₂) 0
  have hderiv_sol : ∀ {T : ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSolution n s T u)
      (hsub : Set.Icc 0 t ⊆ Set.Ico 0 T) (τ : ℝ) (hτ : τ ∈ Set.Icc 0 t),
      HasDerivWithinAt
        (fun σ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)
          (hu.sobolevCurve σ).toBessel)
        (chRhsSub1 n hn hs 1 0 (hu.sobolevCurve τ).toBessel) (Set.Icc 0 t) τ := by
    intro T u hu hsub τ hτ
    have hd := (RealFracSobolev.toBesselCLM (E := ℝ) (s := s - 1)).hasFDerivAt.comp_hasDerivWithinAt
      τ ((hu.hasDerivWithinAt_sobolevCurve (hsub hτ)).mono hsub)
    have hfun : (fun σ ↦ RealFracSobolev.toBesselCLM
        (FractionalSobolev.inclusion (sub_le_self s zero_le_one) (hu.sobolevCurve σ))) =
        fun σ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)
          (hu.sobolevCurve σ).toBessel := funext fun σ ↦ by
      rw [RealFracSobolev.toBesselCLM_apply, FractionalSobolev.toBessel_inclusion]
    have hval : RealFracSobolev.toBesselCLM (hu.sobolevDerivCurve τ) =
        chRhsSub1 n hn hs 1 0 (hu.sobolevCurve τ).toBessel := by
      rw [RealFracSobolev.toBesselCLM_apply]
      refine toZeroAtInftyCLM_injective hs1 (ZeroAtInftyContinuousMap.ext fun y ↦ ?_)
      rw [toZeroAtInftyCLM_toBessel_apply hs1, hu.toZeroAtInfty_sobolevDerivCurve_eq (hsub hτ) y,
        toZeroAtInftyCLM_chRhsSub1_zero_toBessel_apply n hn hs 1 (hu.sobolevCurve τ) y, one_mul]
      have hslice : u τ = ⇑(FractionalSobolev.toZeroAtInfty hs0 (hu.sobolevCurve τ)) :=
        funext (hu.slice_eq_toZeroAtInfty (hsub hτ))
      rw [hslice]
    simpa only [Function.comp_def, hfun, hval] using hd
  have hU0 : U₁ 0 = U₂ 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht.1⟩
    dsimp only [U₁, U₂]
    congr 1
    exact hu₁.sobolevCurve_eq_of_eq (hsub₁ h0_mem) fun y ↦
      (h0 y).trans (hu₂.slice_eq_toZeroAtInfty (hsub₂ h0_mem) y)
  have hUt : U₁ t = U₂ t := ch_bessel_unique hn hs (dir := 1) (T := t) (R := R)
    (by norm_num) ht.1 (le_max_right _ _)
    (hderiv_sol hu₁ hsub₁) (hderiv_sol hu₂ hsub₂)
    (fun τ hτ ↦ ⟨(hR₁ _ ⟨τ, hτ, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hR₂ _ ⟨τ, hτ, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))⟩)
    (fun τ _ ↦ ⟨besselConj_toBessel _ _, besselConj_toBessel _ _⟩)
    hU0 t ⟨ht.1, le_rfl⟩
  intro x
  apply Complex.ofReal_injective
  rw [hu₁.slice_eq_toZeroAtInfty (hsub₁ ⟨ht.1, le_rfl⟩) x,
    hu₂.slice_eq_toZeroAtInfty (hsub₂ ⟨ht.1, le_rfl⟩) x,
    ← toZeroAtInftyCLM_toBessel_apply hs0, ← toZeroAtInftyCLM_toBessel_apply hs0]
  exact congrArg (fun z : H^{s}(ℝ, ℂ) ↦ toZeroAtInftyCLM hs0 z x) hUt

end PaperLib.CamassaHolm
