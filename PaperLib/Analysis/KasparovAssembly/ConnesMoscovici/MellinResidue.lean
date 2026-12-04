/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.JloExpansion

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Truncated Mellin Transform, Meromorphic Residue Extraction, and Heat-Zeta Mellin Identity

This module develops the truncated Mellin transform
`mellinTrunc g z = ∫ t in (0, 1], t^{z - 1} g(t) dt` and its meromorphic residue predicate
`HasMellinResidue g res` at `z = 0`. We establish:

* `HasMellinResidue.unique` and algebraic closure under addition, subtraction, scalar
  multiplication, finite sums, constants, and `O(t^δ)` remainders (`δ > 0`).
* Entireness of exponentially decaying Mellin tails on `(1, ∞)` and scaled Gamma integrals.
* Explicit eigenbasis formulas for `S.diracKernelProj` and `S.spectralZeta Q`.
* `hasMellinResidue_diffOpHeat_nablaChain`: Mellin residue of heat-kernel differential-operator
  traces `t ↦ t^{q + d} Tr(diffOpHeat b lam d c t)` in terms of `Γ(z + q + d) ζ_Q(2q + 2d + 2z)`
  plus the finite-rank kernel term when `q + d = 0`.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp

namespace TauCeti
namespace ConnesMoscovici

/-! ### 1. Truncated Mellin Transform and `HasMellinResidue` API -/

section MellinCore

/-- Truncated Mellin transform on `(0, 1]`: `M[g](z) = ∫_{0}^{1} t^{z - 1} g(t) dt`. -/
def mellinTrunc (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (z - 1) * g t

theorem mellinTrunc_def (g : ℝ → ℂ) (z : ℂ) :
    mellinTrunc g z = ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (z - 1) * g t := by
  rw [mellinTrunc]

@[simp] theorem mellinTrunc_zero (z : ℂ) : mellinTrunc 0 z = 0 := by
  simp [mellinTrunc_def]

/-- `g : ℝ → ℂ` has **polynomial Mellin bound** on `(0, 1]` if it is continuous on `(0, 1]` and
satisfies `‖g t‖ ≤ C * t ^ (-K)` for some constants `C, K : ℝ`. -/
def HasMellinBound (g : ℝ → ℂ) : Prop :=
  ContinuousOn g (Set.Ioc (0 : ℝ) 1) ∧
    ∃ C K : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t‖ ≤ C * t ^ (-K)

theorem hasMellinBound_iff (g : ℝ → ℂ) :
    HasMellinBound g ↔
      ContinuousOn g (Set.Ioc (0 : ℝ) 1) ∧
        ∃ C K : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t‖ ≤ C * t ^ (-K) :=
  Iff.rfl

/-- `g : ℝ → ℂ` has **Mellin residue `res` at `z = 0`** if its truncated Mellin transform
`mellinTrunc g` admits a meromorphic continuation `F` to some left-shifted right half-plane
`{z : ℂ | -δ < z.re}` (`δ > 0`) agreeing with `mellinTrunc g` on `{z | R < z.re}` and satisfying
`Contour.residue F 0 = res`. -/
def HasMellinResidue (g : ℝ → ℂ) (res : ℂ) : Prop :=
  ∃ (δ R : ℝ) (F : ℂ → ℂ), 0 < δ ∧
    MeromorphicOn F {z : ℂ | -δ < z.re} ∧
    (∀ z : ℂ, R < z.re → F z = mellinTrunc g z) ∧
    Contour.residue F 0 = res

theorem hasMellinResidue_iff (g : ℝ → ℂ) (res : ℂ) :
    HasMellinResidue g res ↔
      ∃ (δ R : ℝ) (F : ℂ → ℂ), 0 < δ ∧
        MeromorphicOn F {z : ℂ | -δ < z.re} ∧
        (∀ z : ℂ, R < z.re → F z = mellinTrunc g z) ∧
        Contour.residue F 0 = res :=
  Iff.rfl

private lemma abs_log_le_inv_mul_rpow_neg {t ε : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    |Real.log t| ≤ ε⁻¹ * t ^ (-ε) := by
  have hlog_le : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  rw [abs_of_nonpos hlog_le]
  have hu_pos : 0 < t ^ (-ε) := Real.rpow_pos_of_pos ht0 (-ε)
  have hlu : Real.log (t ^ (-ε)) ≤ t ^ (-ε) - 1 := Real.log_le_sub_one_of_pos hu_pos
  rw [Real.log_rpow ht0] at hlu
  have h1 : ε * (-Real.log t) ≤ t ^ (-ε) := by linarith
  calc -Real.log t = ε⁻¹ * (ε * (-Real.log t)) := by field_simp [hε.ne']
    _ ≤ ε⁻¹ * t ^ (-ε) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)

/-- **Uniqueness of the Mellin residue** via the meromorphic identity theorem on half-planes. -/
theorem HasMellinResidue.unique {g : ℝ → ℂ} {r₁ r₂ : ℂ}
    (h₁ : HasMellinResidue g r₁) (h₂ : HasMellinResidue g r₂) : r₁ = r₂ := by
  obtain ⟨δ₁, R₁, F₁, hδ₁, hM₁, hEq₁, hRes₁⟩ := h₁
  obtain ⟨δ₂, R₂, F₂, hδ₂, hM₂, hEq₂, hRes₂⟩ := h₂
  let δ := min δ₁ δ₂
  let R := max R₁ R₂
  let U : Set ℂ := {z : ℂ | -δ < z.re}
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hU_sub₁ : U ⊆ {z : ℂ | -δ₁ < z.re} := fun z hz ↦
    lt_of_le_of_lt (neg_le_neg (min_le_left δ₁ δ₂)) hz
  have hU_sub₂ : U ⊆ {z : ℂ | -δ₂ < z.re} := fun z hz ↦
    lt_of_le_of_lt (neg_le_neg (min_le_right δ₁ δ₂)) hz
  have hMdiff : MeromorphicOn (F₁ - F₂) U :=
    fun z hz ↦ (hM₁ z (hU_sub₁ hz)).sub (hM₂ z (hU_sub₂ hz))
  have hU_conv : Convex ℝ U :=
    convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (-δ)
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  let w₀ : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have hw₀_U : w₀ ∈ U := by
    change -δ < ((max R 0 + 1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    linarith [le_max_right R 0]
  have h0_U : (0 : ℂ) ∈ U := by
    change -δ < (0 : ℂ).re
    simp [hδ]
  have hopen_R : IsOpen {z : ℂ | R < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hw₀_R : R < w₀.re := by
    change R < ((max R 0 + 1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    linarith [le_max_left R 0]
  have hev_w₀ : (F₁ - F₂) =ᶠ[𝓝 w₀] 0 := by
    filter_upwards [hopen_R.mem_nhds hw₀_R] with z hz
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    rw [hEq₁ z ((le_max_left R₁ R₂).trans_lt hz), hEq₂ z ((le_max_right R₁ R₂).trans_lt hz)]
  have hord_w₀ : meromorphicOrderAt (F₁ - F₂) w₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (hev_w₀.filter_mono nhdsWithin_le_nhds)
  have hord_0 : meromorphicOrderAt (F₁ - F₂) 0 = ⊤ :=
    hMdiff.meromorphicOrderAt_eq_top_of_isPreconnected hU_pre hw₀_U h0_U hord_w₀
  have hne : F₁ =ᶠ[𝓝[≠] 0] F₂ := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hord_0] with z hz
    exact sub_eq_zero.mp hz
  rw [← hRes₁, ← hRes₂]
  exact Contour.residue_congr_nhdsNE hne

theorem hasMellinBound_zero : HasMellinBound (0 : ℝ → ℂ) :=
  ⟨continuousOn_const, 0, 0, fun _ _ ↦ by simp⟩

theorem hasMellinBound_const (c : ℂ) : HasMellinBound (fun _ ↦ c) :=
  ⟨continuousOn_const, ‖c‖, 0, fun _ _ ↦ by simp⟩

theorem hasMellinBound_const_mul (c : ℂ) {g : ℝ → ℂ} (hg : HasMellinBound g) :
    HasMellinBound (fun t ↦ c * g t) := by
  obtain ⟨hc, C, K, hbd⟩ := hg
  refine ⟨continuousOn_const.mul hc, ‖c‖ * max C 0, K, fun t ht ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hbd t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg ht.1.le _))) (norm_nonneg c)

theorem hasMellinBound_add {g₁ g₂ : ℝ → ℂ} (h₁ : HasMellinBound g₁) (h₂ : HasMellinBound g₂) :
    HasMellinBound (fun t ↦ g₁ t + g₂ t) := by
  obtain ⟨hc₁, C₁, K₁, hbd₁⟩ := h₁
  obtain ⟨hc₂, C₂, K₂, hbd₂⟩ := h₂
  let K := max K₁ K₂
  refine ⟨hc₁.add hc₂, max C₁ 0 + max C₂ 0, K, fun t ht ↦ ?_⟩
  have hle₁ : t ^ (-K₁) ≤ t ^ (-K) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (neg_le_neg (le_max_left K₁ K₂))
  have hle₂ : t ^ (-K₂) ≤ t ^ (-K) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (neg_le_neg (le_max_right K₁ K₂))
  have hb₁ : ‖g₁ t‖ ≤ max C₁ 0 * t ^ (-K) :=
    (hbd₁ t ht).trans ((mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
      (Real.rpow_nonneg ht.1.le _)).trans (mul_le_mul_of_nonneg_left hle₁ (le_max_right C₁ 0)))
  have hb₂ : ‖g₂ t‖ ≤ max C₂ 0 * t ^ (-K) :=
    (hbd₂ t ht).trans ((mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
      (Real.rpow_nonneg ht.1.le _)).trans (mul_le_mul_of_nonneg_left hle₂ (le_max_right C₂ 0)))
  calc ‖g₁ t + g₂ t‖ ≤ ‖g₁ t‖ + ‖g₂ t‖ := norm_add_le _ _
    _ ≤ max C₁ 0 * t ^ (-K) + max C₂ 0 * t ^ (-K) := add_le_add hb₁ hb₂
    _ = (max C₁ 0 + max C₂ 0) * t ^ (-K) := by ring

theorem hasMellinBound_sub {g₁ g₂ : ℝ → ℂ} (h₁ : HasMellinBound g₁) (h₂ : HasMellinBound g₂) :
    HasMellinBound (fun t ↦ g₁ t - g₂ t) := by
  have heq : (fun t ↦ g₁ t - g₂ t) = fun t ↦ g₁ t + (-1 : ℂ) * g₂ t := by ext t; ring
  rw [heq]
  exact hasMellinBound_add h₁ (hasMellinBound_const_mul (-1) h₂)

theorem hasMellinBound_finsetSum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ}
    (hg : ∀ i ∈ s, HasMellinBound (g i)) :
    HasMellinBound (fun t ↦ ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact hasMellinBound_zero
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact hasMellinBound_add (hg a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

theorem hasMellinBound_congr {g₁ g₂ : ℝ → ℂ}
    (heq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g₁ t = g₂ t) (h : HasMellinBound g₁) :
    HasMellinBound g₂ := by
  obtain ⟨hc, C, K, hbd⟩ := h
  exact ⟨hc.congr fun t ht ↦ (heq t ht).symm, C, K, fun t ht ↦ by rw [← heq t ht]; exact hbd t ht⟩

theorem integrableOn_mellinTrunc_of_bound {g : ℝ → ℂ} {C K : ℝ}
    (hg_cont : ContinuousOn g (Set.Ioc (0 : ℝ) 1))
    (hg_bd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t‖ ≤ C * t ^ (-K))
    {z : ℂ} (hz : K < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * g t) (Set.Ioc (0 : ℝ) 1) := by
  have hcpow_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (Set.Ioc (0 : ℝ) 1) := by
    intro t ht
    have h1 : ContinuousAt (fun w : ℂ ↦ w ^ (z - 1)) (t : ℂ) :=
      continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht.1)
    exact (h1.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * g t)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (hcpow_cont.mul hg_cont).aestronglyMeasurable measurableSet_Ioc
  have hint_dom : IntegrableOn (fun t : ℝ ↦ max C 0 * t ^ (z.re - K - 1)) (Set.Ioc (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (z.re - K - 1)) (Set.Ioc (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    exact h1.const_mul (max C 0)
  refine hint_dom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re]
  have hb : ‖g t‖ ≤ max C 0 * t ^ (-K) :=
    (hg_bd t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg ht.1.le _))
  calc t ^ (z.re - 1) * ‖g t‖
      ≤ t ^ (z.re - 1) * (max C 0 * t ^ (-K)) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht.1.le _)
    _ = max C 0 * (t ^ (z.re - 1) * t ^ (-K)) := by ring
    _ = max C 0 * t ^ (z.re - K - 1) := by
        rw [← Real.rpow_add ht.1]; congr 2; ring

/-- **Holomorphy of the truncated Mellin transform** on `{z | K < z.re}` for continuous functions
on `(0, 1]` satisfying `‖g t‖ ≤ C * t ^ (-K)`. -/
theorem analyticOnNhd_mellinTrunc_of_bound {g : ℝ → ℂ} {C K : ℝ}
    (hg_cont : ContinuousOn g (Set.Ioc (0 : ℝ) 1))
    (hg_bd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t‖ ≤ C * t ^ (-K)) :
    AnalyticOnNhd ℂ (mellinTrunc g) {z : ℂ | K < z.re} := by
  have hopen : IsOpen {z : ℂ | K < z.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [analyticOnNhd_iff_differentiableOn hopen]
  intro z₀ hz₀
  have hK_lt : K < z₀.re := hz₀
  let ε : ℝ := (z₀.re - K) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  let s : Set ℂ := Metric.ball z₀ ε
  have hs_nhds : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hε
  let F : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (z - 1) * g t
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (z - 1) * Complex.log (t : ℂ) * g t
  let bound : ℝ → ℝ := fun t ↦ (max C 0 * ε⁻¹) * t ^ (ε - 1)
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    filter_upwards with z
    have hcpow_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (Set.Ioc (0 : ℝ) 1) := by
      intro t ht
      exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht.1)).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    exact (hcpow_cont.mul hg_cont).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F z₀) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrableOn_mellinTrunc_of_bound hg_cont hg_bd hK_lt
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (z₀ - 1) * Complex.log (t : ℂ))
        (Set.Ioc (0 : ℝ) 1) := by
      intro t ht
      have ha : ContinuousAt (fun w : ℂ ↦ w ^ (z₀ - 1)) (t : ℂ) :=
        continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht.1)
      have hb : ContinuousAt Complex.log (t : ℂ) :=
        continuousAt_clog (Complex.ofReal_mem_slitPlane.mpr ht.1)
      exact ((ha.mul hb).comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    exact (h1.mul hg_cont).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ∀ z ∈ s, ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    have hz_re : K + 2 * ε ≤ z.re := by
      have hdist : ‖z - z₀‖ < ε := by simpa [s, Metric.mem_ball, dist_eq_norm] using hz
      have habs := (Complex.abs_re_le_norm (z - z₀)).trans hdist.le
      rw [Complex.sub_re] at habs
      have hge := (abs_le.mp habs).1
      dsimp [ε] at *; linarith
    have hlog : ‖Complex.log (t : ℂ)‖ ≤ ε⁻¹ * t ^ (-ε) := by
      rw [← Complex.ofReal_log ht.1.le, Complex.norm_real, Real.norm_eq_abs]
      exact abs_log_le_inv_mul_rpow_neg ht.1 ht.2 hε
    have hpow : t ^ (z.re - 1) ≤ t ^ (K + 2 * ε - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
    have hgt : ‖g t‖ ≤ max C 0 * t ^ (-K) :=
      (hg_bd t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg ht.1.le _))
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re,
      Complex.one_re]
    calc t ^ (z.re - 1) * ‖Complex.log (t : ℂ)‖ * ‖g t‖
        ≤ (t ^ (K + 2 * ε - 1) * (ε⁻¹ * t ^ (-ε))) * (max C 0 * t ^ (-K)) := by
          refine mul_le_mul (mul_le_mul hpow hlog (norm_nonneg _) (Real.rpow_nonneg ht.1.le _))
            hgt (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg ht.1.le _)
              (mul_nonneg (inv_nonneg.mpr hε.le) (Real.rpow_nonneg ht.1.le _)))
      _ = (max C 0 * ε⁻¹) * (t ^ (K + 2 * ε - 1) * t ^ (-ε) * t ^ (-K)) := by ring
      _ = (max C 0 * ε⁻¹) * t ^ (ε - 1) := by
          rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]; congr 2; ring
  have hbound_int : Integrable bound (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (ε - 1)) (Set.Ioc (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    exact h1.const_mul (max C 0 * ε⁻¹)
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ∀ z ∈ s, HasDerivAt (F · t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z _
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have h1 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1))
        ((t : ℂ) ^ (z - 1) * Complex.log (t : ℂ) * 1) z :=
      ((hasDerivAt_id z).sub_const 1).const_cpow (Or.inl hne)
    rw [mul_one] at h1
    exact h1.mul_const (g t)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have hmeq : (fun w ↦ ∫ t in Set.Ioc (0 : ℝ) 1, F w t) = mellinTrunc g := by
    ext w; rw [mellinTrunc_def]
  rw [hmeq] at hd
  exact hd.differentiableAt.differentiableWithinAt

theorem hasMellinResidue_zero : HasMellinResidue (0 : ℝ → ℂ) 0 := by
  refine ⟨1, 0, fun _ ↦ 0, zero_lt_one, (analyticOnNhd_const (v := (0 : ℂ))).meromorphicOn,
    fun z _ ↦ by simp, Contour.residue_eq_zero_of_analyticAt analyticAt_const⟩

theorem hasMellinResidue_const (c : ℂ) : HasMellinResidue (fun _ ↦ c) c := by
  refine ⟨1, 0, fun z ↦ c * (z - 0)⁻¹, zero_lt_one, ?_, ?_,
    Contour.residue_const_mul_sub_inv c 0⟩
  · intro z _
    exact (MeromorphicAt.const c z).mul ((MeromorphicAt.id z).sub (MeromorphicAt.const 0 z)).inv
  · intro z hz
    dsimp only
    rw [sub_zero, mellinTrunc_def, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const,
      integral_cpow (Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith))]
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    simp only [sub_add_cancel, Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
      Complex.zero_cpow hz0, sub_zero]
    ring

theorem hasMellinResidue_of_bound {g : ℝ → ℂ} {C δ : ℝ} (hδ : 0 < δ)
    (hg_cont : ContinuousOn g (Set.Ioc (0 : ℝ) 1))
    (hg_bd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t‖ ≤ C * t ^ δ) :
    HasMellinResidue g 0 := by
  have hbd' : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t‖ ≤ C * t ^ (-(-δ)) := by
    simpa only [neg_neg] using hg_bd
  have han : AnalyticOnNhd ℂ (mellinTrunc g) {z : ℂ | -δ < z.re} :=
    analyticOnNhd_mellinTrunc_of_bound hg_cont hbd'
  have h0_mem : (0 : ℂ) ∈ {z : ℂ | -δ < z.re} := by simp [hδ]
  exact ⟨δ, 0, mellinTrunc g, hδ, han.meromorphicOn, fun _ _ ↦ rfl,
    Contour.residue_eq_zero_of_analyticAt (han 0 h0_mem)⟩

theorem hasMellinResidue_rpow_nat (c : ℂ) (n : ℕ) :
    HasMellinResidue (fun t : ℝ ↦ c * (t : ℂ) ^ n) (if n = 0 then c else 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hasMellinResidue_const c
  · simp only [hn, ↓reduceIte]
    refine hasMellinResidue_of_bound (C := ‖c‖) zero_lt_one
      (continuousOn_const.mul (Complex.continuous_ofReal.pow n).continuousOn) fun t ht ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le, Real.rpow_one]
    have hpow : t ^ n ≤ t ^ 1 := pow_le_pow_of_le_one ht.1.le ht.2 (Nat.one_le_iff_ne_zero.mpr hn)
    rw [pow_one] at hpow
    exact mul_le_mul_of_nonneg_left hpow (norm_nonneg c)

theorem hasMellinResidue_congr {g₁ g₂ : ℝ → ℂ} {r : ℂ}
    (heq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g₁ t = g₂ t) (h : HasMellinResidue g₁ r) :
    HasMellinResidue g₂ r := by
  obtain ⟨δ, R, F, hδ, hM, hEq, hRes⟩ := h
  refine ⟨δ, R, F, hδ, hM, fun z hz ↦ (hEq z hz).trans ?_, hRes⟩
  rw [mellinTrunc_def, mellinTrunc_def]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [heq t ht]

theorem hasMellinResidue_const_mul (c : ℂ) {g : ℝ → ℂ} {r : ℂ} (h : HasMellinResidue g r) :
    HasMellinResidue (fun t ↦ c * g t) (c * r) := by
  obtain ⟨δ, R, F, hδ, hM, hEq, hRes⟩ := h
  refine ⟨δ, R, fun z ↦ c * F z, hδ,
    fun z hz ↦ (MeromorphicAt.const c z).mul (hM z hz), fun z hz ↦ ?_, ?_⟩
  · dsimp only
    rw [hEq z hz, mellinTrunc_def, mellinTrunc_def, ← integral_const_mul]
    congr 1; ext t; ring
  · rw [Contour.residue_const_mul, hRes]

theorem hasMellinResidue_add {g₁ g₂ : ℝ → ℂ} {r₁ r₂ : ℂ}
    (hb₁ : HasMellinBound g₁) (hb₂ : HasMellinBound g₂)
    (h₁ : HasMellinResidue g₁ r₁) (h₂ : HasMellinResidue g₂ r₂) :
    HasMellinResidue (fun t ↦ g₁ t + g₂ t) (r₁ + r₂) := by
  obtain ⟨hc₁, C₁, K₁, hbd₁⟩ := hb₁
  obtain ⟨hc₂, C₂, K₂, hbd₂⟩ := hb₂
  obtain ⟨δ₁, R₁, F₁, hδ₁, hM₁, hEq₁, hRes₁⟩ := h₁
  obtain ⟨δ₂, R₂, F₂, hδ₂, hM₂, hEq₂, hRes₂⟩ := h₂
  let δ := min δ₁ δ₂
  let R := max (max R₁ R₂) (max K₁ K₂)
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub₁ : {z : ℂ | -δ < z.re} ⊆ {z : ℂ | -δ₁ < z.re} := fun z hz ↦
    lt_of_le_of_lt (neg_le_neg (min_le_left δ₁ δ₂)) hz
  have hsub₂ : {z : ℂ | -δ < z.re} ⊆ {z : ℂ | -δ₂ < z.re} := fun z hz ↦
    lt_of_le_of_lt (neg_le_neg (min_le_right δ₁ δ₂)) hz
  have hM₁' : MeromorphicOn F₁ {z : ℂ | -δ < z.re} := fun z hz ↦ hM₁ z (hsub₁ hz)
  have hM₂' : MeromorphicOn F₂ {z : ℂ | -δ < z.re} := fun z hz ↦ hM₂ z (hsub₂ hz)
  have h0_mem : (0 : ℂ) ∈ {z : ℂ | -δ < z.re} := by simp [hδ]
  refine ⟨δ, R, F₁ + F₂, hδ, hM₁'.add hM₂', fun z hz ↦ ?_, ?_⟩
  · have hR₁ : R₁ < z.re := ((le_max_left R₁ R₂).trans (le_max_left _ _)).trans_lt hz
    have hR₂ : R₂ < z.re := ((le_max_right R₁ R₂).trans (le_max_left _ _)).trans_lt hz
    have hK₁ : K₁ < z.re := ((le_max_left K₁ K₂).trans (le_max_right _ _)).trans_lt hz
    have hK₂ : K₂ < z.re := ((le_max_right K₁ K₂).trans (le_max_right _ _)).trans_lt hz
    simp only [Pi.add_apply, hEq₁ z hR₁, hEq₂ z hR₂, mellinTrunc_def]
    rw [← integral_add (integrableOn_mellinTrunc_of_bound hc₁ hbd₁ hK₁)
      (integrableOn_mellinTrunc_of_bound hc₂ hbd₂ hK₂)]
    congr 1; ext t; ring
  · rw [Contour.residue_add (hM₁' 0 h0_mem) (hM₂' 0 h0_mem), hRes₁, hRes₂]

theorem hasMellinResidue_sub {g₁ g₂ : ℝ → ℂ} {r₁ r₂ : ℂ}
    (hb₁ : HasMellinBound g₁) (hb₂ : HasMellinBound g₂)
    (h₁ : HasMellinResidue g₁ r₁) (h₂ : HasMellinResidue g₂ r₂) :
    HasMellinResidue (fun t ↦ g₁ t - g₂ t) (r₁ - r₂) := by
  have h := hasMellinResidue_add hb₁ (hasMellinBound_const_mul (-1) hb₂) h₁
    (hasMellinResidue_const_mul (-1) h₂)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

theorem hasMellinResidue_finsetSum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ} {r : ι → ℂ}
    (hb : ∀ i ∈ s, HasMellinBound (g i)) (hr : ∀ i ∈ s, HasMellinResidue (g i) (r i)) :
    HasMellinResidue (fun t ↦ ∑ i ∈ s, g i t) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact hasMellinResidue_zero
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact hasMellinResidue_add (hb a (Finset.mem_insert_self a s))
        (hasMellinBound_finsetSum s fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
        (hr a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hr i (Finset.mem_insert_of_mem hi)))

end MellinCore

/-! ### 2. Entireness of Exponentially Decaying Mellin Tails and Scaled Gamma Integrals -/

section MellinTails

private lemma rpow_mul_exp_neg_le_of_pos {β α t : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) (ht : 0 ≤ t) :
    t ^ β * Real.exp (-α * t) ≤
      α ^ (-β) * (1 + ((Nat.ceil β).factorial : ℝ)) := by
  have h1 := rpow_mul_exp_neg_le (α := β) (y := α * t) hβ (mul_nonneg hα.le ht)
  rw [Real.mul_rpow hα.le ht, ← neg_mul] at h1
  have hαp : 0 < α ^ β := Real.rpow_pos_of_pos hα β
  rw [Real.rpow_neg hα.le, ← div_eq_inv_mul, le_div_iff₀' hαp]
  linarith [mul_assoc (α ^ β) (t ^ β) (Real.exp (-α * t))]

/-- Integrability on `(1, ∞)` of `t ↦ t^{z - 1} h(t)` for continuous exponentially decaying `h`. -/
theorem integrableOn_mellinTail_of_exp_decay {h : ℝ → ℂ} {C α : ℝ} (hα : 0 < α)
    (hh_cont : ContinuousOn h (Set.Ioi (1 : ℝ)))
    (hh_bd : ∀ t : ℝ, 1 < t → ‖h t‖ ≤ C * Real.exp (-α * t)) (z : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * h t) (Set.Ioi (1 : ℝ)) := by
  let β : ℝ := max (z.re + 2) 0
  have hβ : 0 ≤ β := le_max_right _ 0
  let M : ℝ := max C 0 * (α ^ (-β) * (1 + ((Nat.ceil β).factorial : ℝ)))
  have hdom : IntegrableOn (fun t : ℝ ↦ M * t ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul M
  have hcpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (Set.Ioi (1 : ℝ)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht0)).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * h t)
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (hcpow.mul hh_cont).aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  dsimp only [M]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
  have hht : ‖h t‖ ≤ max C 0 * Real.exp (-α * t) :=
    (hh_bd t ht1).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
  have hpow : t ^ (z.re + 1) ≤ t ^ β :=
    Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [le_max_left (z.re + 2) 0])
  have hexp := rpow_mul_exp_neg_le_of_pos hβ hα ht0.le
  calc t ^ (z.re - 1) * ‖h t‖
      ≤ t ^ (z.re - 1) * (max C 0 * Real.exp (-α * t)) :=
        mul_le_mul_of_nonneg_left hht (Real.rpow_nonneg ht0.le _)
    _ = max C 0 * (t ^ (z.re + 1) * Real.exp (-α * t)) * t ^ (-2 : ℝ) := by
        have hr : t ^ (z.re - 1) = t ^ (z.re + 1) * t ^ (-2 : ℝ) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        rw [hr]; ring
    _ ≤ max C 0 * (t ^ β * Real.exp (-α * t)) * t ^ (-2 : ℝ) := by gcongr
    _ ≤ max C 0 * (α ^ (-β) * (1 + ((Nat.ceil β).factorial : ℝ))) * t ^ (-2 : ℝ) := by gcongr

/-- **Entireness of exponentially decaying Mellin tails**: if `h` is continuous on `(1, ∞)` and
satisfies `‖h t‖ ≤ C * exp(-α * t)` with `α > 0`, then `z ↦ ∫_{1}^{∞} t^{z - 1} h(t) dt` is
entire on `ℂ`. -/
theorem analyticOnNhd_mellinTail_of_exp_decay {h : ℝ → ℂ} {C α : ℝ} (hα : 0 < α)
    (hh_cont : ContinuousOn h (Set.Ioi (1 : ℝ)))
    (hh_bd : ∀ t : ℝ, 1 < t → ‖h t‖ ≤ C * Real.exp (-α * t)) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * h t) Set.univ := by
  rw [analyticOnNhd_iff_differentiableOn isOpen_univ]
  intro z₀ _
  let s : Set ℂ := Metric.ball z₀ 1
  have hs_nhds : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  let F : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (z - 1) * h t
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (z - 1) * Complex.log (t : ℂ) * h t
  let β : ℝ := max (z₀.re + 3) 0
  have hβ : 0 ≤ β := le_max_right _ 0
  let M : ℝ := max C 0 * (α ^ (-β) * (1 + ((Nat.ceil β).factorial : ℝ)))
  let bound : ℝ → ℝ := fun t ↦ M * t ^ (-2 : ℝ)
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    filter_upwards with z
    have hcpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (Set.Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
      exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht0)).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    exact (hcpow.mul hh_cont).aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (z₀ - 1) * Complex.log (t : ℂ))
        (Set.Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
      have ha : ContinuousAt (fun w : ℂ ↦ w ^ (z₀ - 1)) (t : ℂ) :=
        continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht0)
      have hb : ContinuousAt Complex.log (t : ℂ) :=
        continuousAt_clog (Complex.ofReal_mem_slitPlane.mpr ht0)
      exact ((ha.mul hb).comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    exact (h1.mul hh_cont).aestronglyMeasurable measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul M
  have hF_int : Integrable (F z₀) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    integrableOn_mellinTail_of_exp_decay hα hh_cont hh_bd z₀
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ z ∈ s, ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    have hz_re : z.re ≤ z₀.re + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [s, Metric.mem_ball, dist_eq_norm] using hz
      have habs := (Complex.abs_re_le_norm (z - z₀)).trans hdist.le
      rw [Complex.sub_re] at habs
      linarith [(abs_le.mp habs).2]
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlog : ‖Complex.log (t : ℂ)‖ ≤ t := by
      rw [← Complex.ofReal_log ht0.le, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
      linarith [Real.log_le_sub_one_of_pos ht0]
    have hht : ‖h t‖ ≤ max C 0 * Real.exp (-α * t) :=
      (hh_bd t ht1).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
    have hpow : t ^ (z.re + 2) ≤ t ^ β :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [le_max_left (z₀.re + 3) 0])
    have hexp := rpow_mul_exp_neg_le_of_pos hβ hα ht0.le
    dsimp only [F', bound, M]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re,
      Complex.one_re]
    calc t ^ (z.re - 1) * ‖Complex.log (t : ℂ)‖ * ‖h t‖
        ≤ t ^ (z.re - 1) * t * (max C 0 * Real.exp (-α * t)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg ht0.le _))
            hht (norm_nonneg _) (by positivity)
      _ = max C 0 * (t ^ (z.re + 2) * Real.exp (-α * t)) * t ^ (-2 : ℝ) := by
          have hr : t ^ (z.re - 1) * t = t ^ (z.re + 2) * t ^ (-2 : ℝ) := by
            rw [show t ^ (z.re - 1) * t = t ^ (z.re - 1) * t ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add ht0, ← Real.rpow_add ht0]
            congr 1; ring
          rw [hr]; ring
      _ ≤ max C 0 * (t ^ β * Real.exp (-α * t)) * t ^ (-2 : ℝ) := by gcongr
      _ ≤ max C 0 * (α ^ (-β) * (1 + ((Nat.ceil β).factorial : ℝ))) * t ^ (-2 : ℝ) := by gcongr
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ z ∈ s, HasDerivAt (F · t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have h1 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1))
        ((t : ℂ) ^ (z - 1) * Complex.log (t : ℂ) * 1) z :=
      ((hasDerivAt_id z).sub_const 1).const_cpow (Or.inl hne)
    rw [mul_one] at h1
    exact h1.mul_const (h t)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2).differentiableAt.differentiableWithinAt

private lemma integrableOn_and_integral_Ioi_cpow_mul_exp_neg {a : ℝ} (ha : 0 < a) {w : ℂ}
    (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * (Real.exp (-a * t) : ℂ)) (Set.Ioi (0 : ℝ)) ∧
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * (Real.exp (-a * t) : ℂ) =
      (a : ℂ) ^ (-w) * Complex.Gamma w := by
  have hexp_cont : Continuous (fun t : ℝ ↦ (Real.exp (-a * t) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul continuous_id').rexp
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * (Real.exp (-a * t) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ if h1 : t ≤ 1 then Or.inl ⟨h, h1⟩ else Or.inr (lt_of_not_ge h1),
        fun h ↦ h.elim And.left (lt_trans zero_lt_one)⟩
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · refine integrableOn_mellinTrunc_of_bound (C := 1) (K := 0) hexp_cont.continuousOn
        (fun t ht ↦ ?_) hw
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_zero, Real.rpow_zero,
        mul_one]
      exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    · refine integrableOn_mellinTail_of_exp_decay (C := 1) ha hexp_cont.continuousOn
        (fun t _ ↦ ?_) w
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  refine ⟨hint, ?_⟩
  have hne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hrew : ∀ t ∈ Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (w - 1) * (Real.exp (-a * t) : ℂ) =
        (a : ℂ) ^ (-(w - 1)) * ((Real.exp (-(a * t)) : ℂ) * ((a * t : ℝ) : ℂ) ^ (w - 1)) := by
    intro t ht
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le ht.le, neg_mul]
    have hcan : (a : ℂ) ^ (-(w - 1)) * (a : ℂ) ^ (w - 1) = 1 := by
      rw [← Complex.cpow_add _ _ hne, neg_add_cancel, Complex.cpow_zero]
    calc (t : ℂ) ^ (w - 1) * (Real.exp (-(a * t)) : ℂ)
        = ((a : ℂ) ^ (-(w - 1)) * (a : ℂ) ^ (w - 1)) *
            ((t : ℂ) ^ (w - 1) * (Real.exp (-(a * t)) : ℂ)) := by rw [hcan, one_mul]
      _ = (a : ℂ) ^ (-(w - 1)) *
            ((Real.exp (-(a * t)) : ℂ) * ((a : ℂ) ^ (w - 1) * (t : ℂ) ^ (w - 1))) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul]
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ (w - 1)) 0 ha
  rw [mul_zero] at hsub
  rw [hsub, Complex.real_smul, ← Complex.GammaIntegral, ← Complex.Gamma_eq_integral hw,
    ← mul_assoc]
  congr 1
  rw [Complex.ofReal_inv, ← Complex.cpow_neg_one (a : ℂ), ← Complex.cpow_add _ _ hne]
  congr 1; ring

private lemma integral_Ioi_rpow_mul_exp_neg_real {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (r - 1) * Real.exp (-a * t) = a ^ (-r) * Real.Gamma r := by
  have hc := (integrableOn_and_integral_Ioi_cpow_mul_exp_neg ha
    (w := (r : ℂ)) (by simpa using hr)).2
  have hlhs : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((r : ℂ) - 1) * (Real.exp (-a * t) : ℂ) =
      ((∫ t in Set.Ioi (0 : ℝ), t ^ (r - 1) * Real.exp (-a * t) : ℝ) : ℂ) := by
    have hof : (∫ t in Set.Ioi (0 : ℝ), ((t ^ (r - 1) * Real.exp (-a * t) : ℝ) : ℂ)) =
        ((∫ t in Set.Ioi (0 : ℝ), t ^ (r - 1) * Real.exp (-a * t) : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hof]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.le, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hlhs, Complex.Gamma_ofReal, ← Complex.ofReal_neg, ← Complex.ofReal_cpow ha.le,
    ← Complex.ofReal_mul] at hc
  exact Complex.ofReal_injective hc

private lemma integral_tsum_of_countable_summable {ι : Type*} [Countable ι]
    {F : ι → ℝ → ℂ} {s : Set ℝ}
    (hF_int : ∀ i : ι, Integrable (F i) (volume.restrict s))
    (hF_sum : Summable fun i ↦ ∫ t in s, ‖F i t‖) :
    ∑' i : ι, (∫ t in s, F i t) = ∫ t in s, (∑' i : ι, F i t) :=
  integral_tsum_of_summable_integral_norm hF_int hF_sum

end MellinTails

/-! ### 3. Eigenbasis Spectral Zeta Identity and Heat-Trace Mellin Residue -/

section HeatZetaMellin

variable {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Explicit finite-rank eigenbasis formula for `S.diracKernelProj`. -/
theorem diracKernelProj_apply_eq_sum {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) (x : H) :
    PaperLib.SpectralTriple.diracKernelProj S x = ∑ k ∈ hfin.toFinset, ⟪b k, x⟫_ℂ • b k := by
  classical
  have hsum : HasSum
      (fun k : κ ↦ PaperLib.SpectralTriple.diracKernelProj S (⟪b k, x⟫_ℂ • b k))
      (PaperLib.SpectralTriple.diracKernelProj S x) := by
    have hr := (b.hasSum_repr x).map
      (PaperLib.SpectralTriple.diracKernelProj S).toLinearMap.toAddMonoidHom
      (PaperLib.SpectralTriple.diracKernelProj S).continuous
    refine hr.congr_fun fun k ↦ ?_
    change PaperLib.SpectralTriple.diracKernelProj S (⟪b k, x⟫_ℂ • b k) =
      PaperLib.SpectralTriple.diracKernelProj S (b.repr x k • b k)
    rw [b.repr_apply_apply]
  have hterm : ∀ k : κ, PaperLib.SpectralTriple.diracKernelProj S (⟪b k, x⟫_ℂ • b k) =
      if lam k = 0 then ⟪b k, x⟫_ℂ • b k else 0 := fun k ↦ by
    obtain ⟨hkd, hke⟩ := heig k
    rw [map_smul, diracKernelProj_apply_eigenvector S hkd hke]
    split_ifs <;> simp
  rw [← hsum.tsum_eq]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := hfin.toFinset) fun k hk ↦ by
    have hne : lam k ≠ 0 := fun h0 ↦ hk (hfin.mem_toFinset.mpr h0)
    simp [hne]]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have h0 : lam k = 0 := hfin.mem_toFinset.mp hk
    simp [h0]

/-- Inner product of `b n` with `S.diracKernelProj y`. -/
theorem inner_basis_diracKernelProj {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) (n : κ) (y : H) :
    ⟪b n, PaperLib.SpectralTriple.diracKernelProj S y⟫_ℂ =
      if lam n = 0 then ⟪b n, y⟫_ℂ else 0 := by
  classical
  rw [diracKernelProj_apply_eq_sum S b lam heig hfin y, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  by_cases hn : lam n = 0
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [Ne.symm hkn]
    · intro hnot; exact absurd (hfin.mem_toFinset.mpr hn) hnot
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : n ≠ k := fun h ↦ hn (h ▸ hfin.mem_toFinset.mp hk)
    simp [hne]

/-- Trace-class property and eigenbasis trace formula for `B * S.diracKernelProj`. -/
theorem hilbertTrace_mul_diracKernelProj {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) (B : H →L[ℂ] H) :
    IsTraceClass (B * PaperLib.SpectralTriple.diracKernelProj S) ∧
      hilbertTrace (B * PaperLib.SpectralTriple.diracKernelProj S) =
        ∑ k ∈ hfin.toFinset, ⟪b k, B (b k)⟫_ℂ := by
  classical
  have hle :
      LinearMap.range ((B * PaperLib.SpectralTriple.diracKernelProj S : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
        Submodule.span ℂ ((fun k ↦ B (b k)) '' (hfin.toFinset : Set κ)) := by
    rintro _ ⟨x, rfl⟩
    change B (PaperLib.SpectralTriple.diracKernelProj S x) ∈ _
    rw [diracKernelProj_apply_eq_sum S b lam heig hfin x, map_sum]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have hfin_set : ((fun k ↦ B (b k)) '' (hfin.toFinset : Set κ)).Finite :=
    (Finset.finite_toSet hfin.toFinset).image _
  have hfd_span : FiniteDimensional ℂ
      (Submodule.span ℂ ((fun k ↦ B (b k)) '' (hfin.toFinset : Set κ))) :=
    FiniteDimensional.span_of_finite ℂ hfin_set
  have htc : IsTraceClass (B * PaperLib.SpectralTriple.diracKernelProj S) :=
    isTraceClass_of_finiteDimensional_range (Submodule.finiteDimensional_of_le hle)
  refine ⟨htc, ?_⟩
  rw [← operatorTraceOn_eq_hilbertTrace htc b, operatorTraceOn_def]
  have hterm : ∀ k : κ, ⟪b k, (B * PaperLib.SpectralTriple.diracKernelProj S) (b k)⟫_ℂ =
      if lam k = 0 then ⟪b k, B (b k)⟫_ℂ else 0 := fun k ↦ by
    obtain ⟨hkd, hke⟩ := heig k
    rw [mul_apply_eq_comp, diracKernelProj_apply_eigenvector S hkd hke]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [tsum_eq_sum (s := hfin.toFinset) fun k hk ↦ by
    have hne : lam k ≠ 0 := fun h0 ↦ hk (hfin.mem_toFinset.mpr h0)
    simp [hne]]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have h0 : lam k = 0 := hfin.mem_toFinset.mp hk
    simp [h0]

/-- **Eigenbasis Dirichlet-series formula for `S.spectralZeta Q w`** on a right half-plane. -/
theorem spectralZeta_eq_tsum_basis {κ : Type*} (S : SpectralTriple A H) (hc : S.IsCompact)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite)
    {Q : H →ₗ.[ℂ] H} (hdom : ∀ n : κ, b n ∈ Q.domain)
    (hcont : PaperLib.SpectralTriple.IsSpectralZetaContinuation S Q
      (PaperLib.SpectralTriple.spectralZeta S Q)) :
    ∃ R : ℝ, ∀ w : ℂ, R < w.re →
      PaperLib.SpectralTriple.spectralZeta S Q w =
        ∑' n : κ, if lam n = 0 then (0 : ℂ)
          else ((|lam n| : ℝ) : ℂ) ^ (-w) * ⟪b n, Q ⟨b n, hdom n⟩⟫_ℂ := by
  classical
  obtain ⟨_, R, hR⟩ := (PaperLib.SpectralTriple.isSpectralZetaContinuation_iff _ _ _).mp hcont
  refine ⟨max R 0, fun w hw ↦ ?_⟩
  have hwR : R < w.re := (le_max_left R 0).trans_lt hw
  have hw0 : 0 < w.re := (le_max_right R 0).trans_lt hw
  obtain ⟨_, K, hKtc, hKeq, hKtr⟩ := hR w hwR
  have hfw : PaperLib.SpectralTriple.spectralZeta S Q w = operatorTraceOn b K := by
    let b0 := (exists_hilbertBasis ℂ H).choose_spec.choose
    have h0 := (hKtr _ b0).2
    rw [h0, operatorTraceOn_eq_hilbertTrace hKtc b0, ← operatorTraceOn_eq_hilbertTrace hKtc b]
  rw [hfw, operatorTraceOn_def]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨hv, hKv⟩ := hKeq (b n)
  rw [hKv, sub_apply, one_apply_eq_self, inner_sub_right,
    inner_basis_diracKernelProj S b lam heig hfin n]
  by_cases hln : lam n = 0
  · simp [hln]
  · simp only [hln, ↓reduceIte, sub_zero]
    have hpow := diracNegComplexPower_apply_eigenvector S hc b lam heig hw0 n
    simp only [hln, ↓reduceIte] at hpow
    have hsub : (⟨PaperLib.SpectralTriple.diracNegComplexPower S w (b n), hv⟩ : Q.domain) =
        (((|lam n| : ℝ) : ℂ) ^ (-w)) • ⟨b n, hdom n⟩ := Subtype.ext hpow
    rw [hsub, LinearPMap.map_smul, inner_smul_right]

/-- Continuity of `t ↦ hilbertTrace (diffOpHeat b lam d c t)` on `(0, ∞)`. -/
theorem continuousOn_hilbertTrace_diffOpHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (d : ℕ) (c : Fin (d + 1) → (H →L[ℂ] H)) :
    ContinuousOn (fun t : ℝ ↦ hilbertTrace (diffOpHeat b lam d c t)) (Set.Ioi (0 : ℝ)) := by
  intro t₀ ht₀
  have ht₀' : 0 < t₀ := Set.mem_Ioi.mp ht₀
  let δ : ℝ := t₀ / 2
  have hδ : 0 < δ := half_pos ht₀'
  let U : Set ℝ := Set.Ioi δ
  have hU_open : IsOpen U := isOpen_Ioi
  have ht₀_U : t₀ ∈ U := by change δ < t₀; dsimp [δ]; linarith
  have hcontU : ContinuousOn (fun t : ℝ ↦ hilbertTrace (diffOpHeat b lam d c t)) U := by
    have hrew : ∀ t ∈ U, hilbertTrace (diffOpHeat b lam d c t) =
        ∑ j : Fin (d + 1),
          hilbertTrace ((c j * heatOp b lam (t - δ)) * absDiracPowHeat b lam j.1 δ) := by
      intro t ht
      have htδ : 0 ≤ t - δ := sub_nonneg.mpr (Set.mem_Ioi.mp ht).le
      have ht_pos : 0 < t := lt_trans hδ (Set.mem_Ioi.mp ht)
      rw [diffOpHeat_def, hilbertTrace_sum Finset.univ fun j _ ↦
        isTraceClass_mul_left (c j) (isTraceClass_absDiracPowHeat b lam hfin hs hsumm j.1 ht_pos)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, heatOp_mul_absDiracPowHeat b lam j.1 htδ hδ, sub_add_cancel]
    refine (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_).congr hrew
    refine continuousOn_hilbertTrace_strong_mul_absDiracPowHeat b lam j.1 hδ
      (summable_and_tsum_abs_pow_mul_exp_neg_sq lam hfin hs hsumm j.1 hδ).1
      (M := ‖c j‖) (fun t _ ↦ ?_) (fun v ↦ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (norm_heatOp_le_one b lam (t - δ)))
    · have hheat : ContinuousOn (fun t : ℝ ↦ heatOp b lam (t - δ) v) U :=
        (continuousOn_heatOp_apply b lam v).comp
          (continuous_id.sub continuous_const).continuousOn
          (fun t ht ↦ Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ioi.mp ht).le))
      exact (c j).continuous.continuousOn.comp hheat (Set.mapsTo_univ _ _)
  exact (hcontU.continuousAt (hU_open.mem_nhds ht₀_U)).continuousWithinAt

/-- Polynomial Mellin bound for `t ↦ (t : ℂ) ^ r * hilbertTrace (diffOpHeat b lam d c t)`. -/
theorem hasMellinBound_rpow_mul_diffOpHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (d : ℕ) (c : Fin (d + 1) → (H →L[ℂ] H)) (r : ℕ) :
    HasMellinBound (fun t : ℝ ↦ (t : ℂ) ^ r * hilbertTrace (diffOpHeat b lam d c t)) := by
  have hcont_tr := continuousOn_hilbertTrace_diffOpHeat b lam hfin hs hsumm d c
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (t : ℂ) ^ r * hilbertTrace (diffOpHeat b lam d c t)) (Set.Ioc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.pow r).continuousOn.mul (hcont_tr.mono Set.Ioc_subset_Ioi_self)
  let S₀ : ℝ := ∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)
  let C : ℝ := ∑ j : Fin (d + 1), ‖c j‖ *
    ((hfin.toFinset.card : ℝ) +
      (1 + ((Nat.ceil (((j.1 : ℝ) + s) / 2)).factorial : ℝ)) * S₀)
  refine ⟨hcont, C, ((d : ℝ) + s) / 2, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le,
    diffOpHeat_def, hilbertTrace_sum Finset.univ fun j _ ↦
      isTraceClass_mul_left (c j) (isTraceClass_absDiracPowHeat b lam hfin hs hsumm j.1 ht0)]
  have htr_le : ‖∑ j : Fin (d + 1), hilbertTrace (c j * absDiracPowHeat b lam j.1 t)‖ ≤
      C * t ^ (-(((d : ℝ) + s) / 2)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨hsj, htsum_j⟩ := summable_and_tsum_abs_pow_mul_exp_neg_sq lam hfin hs hsumm j.1 ht0
    have h1 := (norm_hilbertTrace_mul_absDiracPowHeat_le b lam (c j) j.1 ht0 hsj).trans
      (mul_le_mul_of_nonneg_left htsum_j (norm_nonneg (c j)))
    have hif_le : (if j.1 = 0 then (hfin.toFinset.card : ℝ) else 0) ≤
        (hfin.toFinset.card : ℝ) := by
      split_ifs
      · exact le_rfl
      · exact Nat.cast_nonneg _
    have h1_le_pow : (1 : ℝ) ≤ t ^ (-(((d : ℝ) + s) / 2)) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (show -(((d : ℝ) + s) / 2) ≤ 0 by
        have : (0 : ℝ) ≤ (d : ℝ) + s := by positivity
        linarith)
    have hj_le_d : (j.1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
    have hpow_j : t ^ (-((j.1 : ℝ) + s) / 2) ≤ t ^ (-(((d : ℝ) + s) / 2)) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
    have hS0_nn : 0 ≤ S₀ := tsum_nonneg fun k ↦ by split_ifs <;> positivity
    refine h1.trans ?_
    rw [mul_assoc (‖c j‖)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (c j))
    calc (if j.1 = 0 then (hfin.toFinset.card : ℝ) else 0) +
          ((1 + ((Nat.ceil (((j.1 : ℝ) + s) / 2)).factorial : ℝ)) * S₀) *
            t ^ (-((j.1 : ℝ) + s) / 2)
        ≤ (hfin.toFinset.card : ℝ) * t ^ (-(((d : ℝ) + s) / 2)) +
          ((1 + ((Nat.ceil (((j.1 : ℝ) + s) / 2)).factorial : ℝ)) * S₀) *
            t ^ (-(((d : ℝ) + s) / 2)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hpow_j (by positivity))
          calc (if j.1 = 0 then (hfin.toFinset.card : ℝ) else 0)
              ≤ (hfin.toFinset.card : ℝ) * 1 := by linarith
            _ ≤ (hfin.toFinset.card : ℝ) * t ^ (-(((d : ℝ) + s) / 2)) :=
                mul_le_mul_of_nonneg_left h1_le_pow (Nat.cast_nonneg _)
      _ = ((hfin.toFinset.card : ℝ) +
          (1 + ((Nat.ceil (((j.1 : ℝ) + s) / 2)).factorial : ℝ)) * S₀) *
            t ^ (-(((d : ℝ) + s) / 2)) := by ring
  have htr_pow : t ^ r ≤ 1 := pow_le_one₀ ht0.le ht1
  calc t ^ r * ‖∑ j : Fin (d + 1), hilbertTrace (c j * absDiracPowHeat b lam j.1 t)‖
      ≤ 1 * (C * t ^ (-(((d : ℝ) + s) / 2))) :=
        mul_le_mul htr_pow htr_le (norm_nonneg _) zero_le_one
    _ = C * t ^ (-(((d : ℝ) + s) / 2)) := one_mul _

/-- **Mellin residue of a single heat-kernel differential-operator trace term**:
for `c = mulLeftDiffOp B (nablaChainDiffOp S m a k)`, `d = ∑ k_i`, and `Q = B ∘ P`,
the function `t ↦ t^{q + d} Tr(diffOpHeat b lam d c t)` has Mellin residue at `z = 0` equal to
`Res_{z=0} (Γ(z + q + d) ζ_Q(2q + 2d + 2z)) + (if q + d = 0 then ∑_{λ_n = 0} ⟨b_n, Q b_n⟩ else 0)`.
-/
theorem hasMellinResidue_diffOpHeat_nablaChain {κ : Type*} (S : SpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular S) (hc : S.IsCompact)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (B : H →L[ℂ] H) (q m : ℕ) (a : Fin m → A) (k : Fin m → ℕ)
    (hcont : PaperLib.SpectralTriple.IsSpectralZetaContinuation S
      (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤)
        (PaperLib.SpectralTriple.nablaCommutatorProd S m a k))
      (PaperLib.SpectralTriple.spectralZeta S
        (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤)
          (PaperLib.SpectralTriple.nablaCommutatorProd S m a k)))) :
    let d := ∑ i : Fin m, k i
    let c := mulLeftDiffOp B (nablaChainDiffOp S m a k)
    let Q := pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤)
      (PaperLib.SpectralTriple.nablaCommutatorProd S m a k)
    HasMellinResidue
      (fun t : ℝ ↦ (t : ℂ) ^ (q + d) * hilbertTrace (diffOpHeat b lam d c t))
      (Contour.residue (fun z : ℂ ↦ Complex.Gamma (z + (q : ℂ) + (d : ℂ)) *
          PaperLib.SpectralTriple.spectralZeta S Q ((2 * q : ℂ) + 2 * (d : ℂ) + 2 * z)) 0 +
        if q + d = 0 then
          ∑ n ∈ hfin.toFinset, ⟪b n, evalDiffOp b lam d c (b n) (sobolevMem_basis b lam d n)⟫_ℂ
        else 0) := by
  classical
  intro d c Q
  let μ : κ → ℂ := fun n ↦ ⟪b n, evalDiffOp b lam d c (b n) (sobolevMem_basis b lam d n)⟫_ℂ
  have hQ_dom : ∀ n : κ, b n ∈ Q.domain := fun n ↦
    (diffOpHeat_mulLeft_nablaChain_apply_basis S hreg b lam heig B m a k zero_lt_one n).choose
  have hμ_eq_Q : ∀ n : κ, μ n = ⟪b n, Q ⟨b n, hQ_dom n⟩⟫_ℂ := fun n ↦ by
    have h1 := diffOpHeat_apply_basis b lam d c zero_lt_one n
    have h2 := (diffOpHeat_mulLeft_nablaChain_apply_basis S hreg b lam heig B m a k
      zero_lt_one n).choose_spec
    have h3 : (Real.exp (-1 * lam n ^ 2) : ℂ) •
        evalDiffOp b lam d c (b n) (sobolevMem_basis b lam d n) =
        (Real.exp (-1 * lam n ^ 2) : ℂ) • Q ⟨b n, hQ_dom n⟩ := h1.symm.trans h2
    have hne : (Real.exp (-1 * lam n ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hvec := smul_right_injective H hne h3
    change ⟪b n, evalDiffOp b lam d c (b n) (sobolevMem_basis b lam d n)⟫_ℂ = _
    rw [hvec]
  obtain ⟨δ_gap, hδ_pos, hδ_gap⟩ := exists_spectral_gap S hc b lam heig
  -- Polynomial bound `‖μ n‖ ≤ C_μ * |λ_n|^d` for `lam n ≠ 0`.
  let M_c : ℝ := ∑ j : Fin (d + 1), ‖c j‖
  let C_μ : ℝ := M_c * (1 + δ_gap ^ (-(d : ℝ)))
  have hC_μ_nn : 0 ≤ C_μ := by
    have hM_nn : 0 ≤ M_c := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    positivity
  have hμ_bound : ∀ n : κ, lam n ≠ 0 → ‖μ n‖ ≤ C_μ * |lam n| ^ d := by
    intro n hln
    have hgap_n : δ_gap ≤ |lam n| := hδ_gap n hln
    have hpos_n : 0 < |lam n| := lt_of_lt_of_le hδ_pos hgap_n
    have hpow_le : ∀ j : Fin (d + 1), |lam n| ^ j.1 ≤ (1 + δ_gap ^ (-(d : ℝ))) * |lam n| ^ d := by
      intro j
      have hj_le : j.1 ≤ d := Nat.le_of_lt_succ j.2
      by_cases h1 : 1 ≤ |lam n|
      · have hle : |lam n| ^ j.1 ≤ |lam n| ^ d := pow_le_pow_right₀ h1 hj_le
        calc |lam n| ^ j.1 ≤ 1 * |lam n| ^ d := by linarith
          _ ≤ (1 + δ_gap ^ (-(d : ℝ))) * |lam n| ^ d :=
              mul_le_mul_of_nonneg_right (by linarith [Real.rpow_nonneg hδ_pos.le (-(d : ℝ))])
                (pow_nonneg hpos_n.le d)
      · have hlt : |lam n| ≤ 1 := le_of_not_ge h1
        have hle1 : |lam n| ^ j.1 ≤ 1 := pow_le_one₀ hpos_n.le hlt
        have hδd : δ_gap ^ d ≤ |lam n| ^ d := pow_le_pow_left₀ hδ_pos.le hgap_n d
        have hinv : (1 : ℝ) ≤ δ_gap ^ (-(d : ℝ)) * |lam n| ^ d := by
          rw [Real.rpow_neg hδ_pos.le, Real.rpow_natCast, ← div_eq_inv_mul,
            one_le_div (pow_pos hδ_pos d)]
          exact hδd
        calc |lam n| ^ j.1 ≤ 1 := hle1
          _ ≤ δ_gap ^ (-(d : ℝ)) * |lam n| ^ d := hinv
          _ ≤ (1 + δ_gap ^ (-(d : ℝ))) * |lam n| ^ d := by
              nlinarith [pow_nonneg hpos_n.le d]
    have hev : evalDiffOp b lam d c (b n) (sobolevMem_basis b lam d n) =
        ∑ j : Fin (d + 1), ((|lam n| ^ j.1 : ℝ) : ℂ) • c j (b n) := by
      rw [evalDiffOp_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [absDiracPowApply_basis b lam j.1 n _, map_smul]
    dsimp only [μ]
    rw [hev, inner_sum]
    refine (norm_sum_le _ _).trans ?_
    have hsum_le : ∑ j : Fin (d + 1), ‖⟪b n, ((|lam n| ^ j.1 : ℝ) : ℂ) • c j (b n)⟫_ℂ‖ ≤
        ∑ j : Fin (d + 1), ‖c j‖ * ((1 + δ_gap ^ (-(d : ℝ))) * |lam n| ^ d) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcs : ‖⟪b n, c j (b n)⟫_ℂ‖ ≤ ‖c j‖ := by
        calc ‖⟪b n, c j (b n)⟫_ℂ‖ ≤ ‖b n‖ * ‖c j (b n)‖ := norm_inner_le_norm _ _
          _ = ‖c j (b n)‖ := by rw [b.orthonormal.1 n, one_mul]
          _ ≤ ‖c j‖ * ‖b n‖ := (c j).le_opNorm (b n)
          _ = ‖c j‖ := by rw [b.orthonormal.1 n, mul_one]
      calc |lam n| ^ j.1 * ‖⟪b n, c j (b n)⟫_ℂ‖
          ≤ ((1 + δ_gap ^ (-(d : ℝ))) * |lam n| ^ d) * ‖c j‖ :=
            mul_le_mul (hpow_le j) hcs (norm_nonneg _) (by positivity)
        _ = ‖c j‖ * ((1 + δ_gap ^ (-(d : ℝ))) * |lam n| ^ d) := by ring
    exact hsum_le.trans_eq (by rw [← Finset.sum_mul]; dsimp [C_μ, M_c]; ring)
  -- Split `hilbertTrace (diffOpHeat b lam d c t) = kerVal + orthVal t` for `t > 0`.
  let kerVal : ℂ := ∑ n ∈ hfin.toFinset, μ n
  let orthVal : ℝ → ℂ := fun t ↦
    ∑' n : κ, if lam n = 0 then (0 : ℂ) else (Real.exp (-t * lam n ^ 2) : ℂ) * μ n
  have htr_split : ∀ {t : ℝ}, 0 < t →
      hilbertTrace (diffOpHeat b lam d c t) = kerVal + orthVal t := by
    intro t ht
    have htc := isTraceClass_diffOpHeat b lam hfin hs hsumm d c ht
    rw [← operatorTraceOn_eq_hilbertTrace htc b, operatorTraceOn_def]
    have hsumm_c : Summable (fun n : κ ↦ ⟪b n, diffOpHeat b lam d c t (b n)⟫_ℂ) :=
      (isTraceClass_summable_norm_inner htc b).of_norm
    have hterm : ∀ n : κ, ⟪b n, diffOpHeat b lam d c t (b n)⟫_ℂ =
        (Real.exp (-t * lam n ^ 2) : ℂ) * μ n := fun n ↦ by
      rw [diffOpHeat_apply_basis b lam d c ht n, inner_smul_right]
    simp_rw [hterm] at hsumm_c ⊢
    rw [← hsumm_c.sum_add_tsum_compl (s := hfin.toFinset)]
    congr 1
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have h0 : lam n = 0 := hfin.mem_toFinset.mp hn
      simp [h0]
    · have hts : (∑' x : ↥(hfin.toFinset : Set κ)ᶜ,
          (Real.exp (-t * lam x.1 ^ 2) : ℂ) * μ x.1) =
          ∑' n : κ, (hfin.toFinset : Set κ)ᶜ.indicator
            (fun n ↦ (Real.exp (-t * lam n ^ 2) : ℂ) * μ n) n :=
        tsum_subtype (hfin.toFinset : Set κ)ᶜ
          (fun n ↦ (Real.exp (-t * lam n ^ 2) : ℂ) * μ n)
      rw [hts]
      refine tsum_congr fun n ↦ ?_
      by_cases h0 : lam n = 0
      · have hnot : n ∉ (hfin.toFinset : Set κ)ᶜ := by
          rw [Set.mem_compl_iff, Finset.mem_coe, hfin.mem_toFinset]
          exact not_not.mpr h0
        rw [Set.indicator_of_notMem hnot]; simp [h0]
      · have hmem : n ∈ (hfin.toFinset : Set κ)ᶜ := by
          rw [Set.mem_compl_iff, Finset.mem_coe, hfin.mem_toFinset]
          exact h0
        rw [Set.indicator_of_mem hmem]; simp [h0]
  let g_full : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (q + d) * hilbertTrace (diffOpHeat b lam d c t)
  let g_ker : ℝ → ℂ := fun t ↦ kerVal * (t : ℂ) ^ (q + d)
  let g_orth : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (q + d) * orthVal t
  have hfull_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g_full t = g_orth t + g_ker t := fun t ht ↦ by
    dsimp only [g_full, g_orth, g_ker]
    rw [htr_split ht.1]; ring
  have hb_full : HasMellinBound g_full :=
    hasMellinBound_rpow_mul_diffOpHeat b lam hfin hs hsumm d c (q + d)
  have hb_ker : HasMellinBound g_ker := by
    refine ⟨continuousOn_const.mul (Complex.continuous_ofReal.pow (q + d)).continuousOn,
      ‖kerVal‖, 0, fun t ht ↦ ?_⟩
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le, neg_zero,
      Real.rpow_zero, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)
  have hb_orth : HasMellinBound g_orth :=
    hasMellinBound_congr (fun t ht ↦ by rw [hfull_eq t ht, add_sub_cancel_right])
      (hasMellinBound_sub hb_full hb_ker)
  have hres_ker : HasMellinResidue g_ker (if q + d = 0 then kerVal else 0) :=
    hasMellinResidue_rpow_nat kerVal (q + d)
  -- Exponential decay of `g_orth` on `(1, ∞)`.
  have hcont_orth_Ioi : ContinuousOn g_orth (Set.Ioi (1 : ℝ)) := by
    have hcont_full_Ioi : ContinuousOn g_full (Set.Ioi (0 : ℝ)) :=
      (Complex.continuous_ofReal.pow (q + d)).continuousOn.mul
        (continuousOn_hilbertTrace_diffOpHeat b lam hfin hs hsumm d c)
    have hcont_ker_Ioi : ContinuousOn g_ker (Set.Ioi (0 : ℝ)) :=
      continuousOn_const.mul (Complex.continuous_ofReal.pow (q + d)).continuousOn
    refine ((hcont_full_Ioi.sub hcont_ker_Ioi).mono (fun _ ht ↦ lt_trans zero_lt_one ht)).congr
      fun t ht ↦ ?_
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    dsimp only [Pi.sub_apply, g_full, g_ker, g_orth]
    rw [htr_split ht0]; ring
  let α_tail : ℝ := δ_gap ^ 2 / 4
  have hα_pos : 0 < α_tail := by dsimp [α_tail]; positivity
  have hsumm_half : Summable (fun n : κ ↦
      if lam n = 0 then (0 : ℝ) else C_μ * (|lam n| ^ d * Real.exp (-(1 / 2) * lam n ^ 2))) := by
    have h1 := (summable_and_tsum_abs_pow_mul_exp_neg_sq lam hfin hs hsumm d
      (by norm_num : (0 : ℝ) < 1 / 2)).1
    refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
      (h1.mul_left C_μ)
    split_ifs
    · positivity
    · exact le_rfl
  let S_half : ℝ := ∑' n : κ,
    if lam n = 0 then (0 : ℝ) else C_μ * (|lam n| ^ d * Real.exp (-(1 / 2) * lam n ^ 2))
  let C_poly : ℝ := α_tail ^ (-((q + d : ℕ) : ℝ)) *
    (1 + ((Nat.ceil ((q + d : ℕ) : ℝ)).factorial : ℝ))
  have hbd_orth_Ioi :
      ∀ t : ℝ, 1 < t → ‖g_orth t‖ ≤ (C_poly * S_half) * Real.exp (-α_tail * t) := by
    intro t ht1
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    dsimp only [g_orth, orthVal]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hterm_le : ∀ n : κ,
        ‖if lam n = 0 then (0 : ℂ) else (Real.exp (-t * lam n ^ 2) : ℂ) * μ n‖ ≤
          Real.exp (-(δ_gap ^ 2 / 2) * t) *
            (if lam n = 0 then (0 : ℝ)
              else C_μ * (|lam n| ^ d * Real.exp (-(1 / 2) * lam n ^ 2))) := by
      intro n
      by_cases h0 : lam n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have hgap : δ_gap ^ 2 ≤ lam n ^ 2 := by
          have := hδ_gap n h0
          nlinarith [sq_abs (lam n), abs_nonneg (lam n)]
        have hexp_le : Real.exp (-t * lam n ^ 2) ≤
            Real.exp (-(δ_gap ^ 2 / 2) * t) * Real.exp (-(1 / 2) * lam n ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg (lam n)]
        calc Real.exp (-t * lam n ^ 2) * ‖μ n‖
            ≤ (Real.exp (-(δ_gap ^ 2 / 2) * t) * Real.exp (-(1 / 2) * lam n ^ 2)) *
                (C_μ * |lam n| ^ d) :=
              mul_le_mul hexp_le (hμ_bound n h0) (norm_nonneg _) (by positivity)
          _ = Real.exp (-(δ_gap ^ 2 / 2) * t) *
                (C_μ * (|lam n| ^ d * Real.exp (-(1 / 2) * lam n ^ 2))) := by ring
    have hnorm_orth : ‖∑' n : κ,
          if lam n = 0 then (0 : ℂ) else (Real.exp (-t * lam n ^ 2) : ℂ) * μ n‖ ≤
        Real.exp (-(δ_gap ^ 2 / 2) * t) * S_half := by
      have hmaj := hsumm_half.mul_left (Real.exp (-(δ_gap ^ 2 / 2) * t))
      have hsumm_n : Summable (fun n : κ ↦
          ‖if lam n = 0 then (0 : ℂ) else (Real.exp (-t * lam n ^ 2) : ℂ) * μ n‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
      calc ‖∑' n : κ, if lam n = 0 then (0 : ℂ) else (Real.exp (-t * lam n ^ 2) : ℂ) * μ n‖
          ≤ ∑' n : κ,
              ‖if lam n = 0 then (0 : ℂ) else (Real.exp (-t * lam n ^ 2) : ℂ) * μ n‖ :=
            norm_tsum_le_tsum_norm hsumm_n
        _ ≤ ∑' n : κ, Real.exp (-(δ_gap ^ 2 / 2) * t) *
              (if lam n = 0 then (0 : ℝ)
                else C_μ * (|lam n| ^ d * Real.exp (-(1 / 2) * lam n ^ 2))) :=
            hsumm_n.tsum_le_tsum hterm_le hmaj
        _ = Real.exp (-(δ_gap ^ 2 / 2) * t) * S_half := tsum_mul_left
    have hpoly : t ^ (q + d) * Real.exp (-α_tail * t) ≤ C_poly := by
      simpa only [Real.rpow_natCast] using
        rpow_mul_exp_neg_le_of_pos (Nat.cast_nonneg (q + d)) hα_pos ht0.le
    have hsplit_exp : Real.exp (-(δ_gap ^ 2 / 2) * t) =
        Real.exp (-α_tail * t) * Real.exp (-α_tail * t) := by
      rw [← Real.exp_add]; congr 1; dsimp [α_tail]; ring
    have hS_nn : 0 ≤ S_half := tsum_nonneg fun n ↦ by split_ifs <;> positivity
    calc t ^ (q + d) * ‖∑' n : κ,
            if lam n = 0 then (0 : ℂ) else (Real.exp (-t * lam n ^ 2) : ℂ) * μ n‖
        ≤ t ^ (q + d) * (Real.exp (-(δ_gap ^ 2 / 2) * t) * S_half) :=
          mul_le_mul_of_nonneg_left hnorm_orth (pow_nonneg ht0.le _)
      _ = (t ^ (q + d) * Real.exp (-α_tail * t)) * S_half * Real.exp (-α_tail * t) := by
          rw [hsplit_exp]; ring
      _ ≤ C_poly * S_half * Real.exp (-α_tail * t) := by
          gcongr
  let T_tail : ℂ → ℂ := fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * g_orth t
  have hT_entire : AnalyticOnNhd ℂ T_tail Set.univ :=
    analyticOnNhd_mellinTail_of_exp_decay hα_pos hcont_orth_Ioi hbd_orth_Ioi
  -- Now prove `HasMellinResidue g_orth (Res_0 (Γ(z+q+d) ζ_Q(2q+2d+2z)))`.
  obtain ⟨R_zeta, hR_zeta⟩ := spectralZeta_eq_tsum_basis S hc b lam heig hfin hQ_dom hcont
  let F_main : ℂ → ℂ := fun z ↦ Complex.Gamma (z + (q : ℂ) + (d : ℂ)) *
    PaperLib.SpectralTriple.spectralZeta S Q ((2 * q : ℂ) + 2 * (d : ℂ) + 2 * z)
  have hF_mero : MeromorphicOn F_main Set.univ := by
    intro z _
    have hg_an : AnalyticAt ℂ (fun w : ℂ ↦ w + (q : ℂ) + (d : ℂ)) z :=
      (analyticAt_id.add analyticAt_const).add analyticAt_const
    have hgam : MeromorphicAt (fun w : ℂ ↦ Complex.Gamma (w + (q : ℂ) + (d : ℂ))) z :=
      MeromorphicAt.comp_analyticAt (g := fun w : ℂ ↦ w + (q : ℂ) + (d : ℂ))
        (Meromorphic.Gamma (z + (q : ℂ) + (d : ℂ))) hg_an
    have hz_an : AnalyticAt ℂ (fun w : ℂ ↦ (2 * q : ℂ) + 2 * (d : ℂ) + 2 * w) z :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hzm : MeromorphicAt (PaperLib.SpectralTriple.spectralZeta S Q)
        ((2 * q : ℂ) + 2 * (d : ℂ) + 2 * z) :=
      ((PaperLib.SpectralTriple.isSpectralZetaContinuation_iff _ _ _).mp hcont).1.meromorphicOn _
        (Set.mem_univ _)
    have hzc : MeromorphicAt
        (fun w : ℂ ↦ PaperLib.SpectralTriple.spectralZeta S Q ((2 * q : ℂ) + 2 * (d : ℂ) + 2 * w))
        z :=
      MeromorphicAt.comp_analyticAt (g := fun w : ℂ ↦ (2 * q : ℂ) + 2 * (d : ℂ) + 2 * w) hzm hz_an
    exact hgam.mul hzc
  have hres_orth : HasMellinResidue g_orth (Contour.residue F_main 0) := by
    obtain ⟨hc_o, C_o, K_o, hbd_o⟩ := hb_orth
    let R_big : ℝ := max (max (R_zeta / 2) ((s + 1) / 2)) (max K_o 1)
    refine ⟨1, R_big, F_main - T_tail, zero_lt_one,
      fun z _ ↦ (hF_mero z (Set.mem_univ z)).sub
        (hT_entire.meromorphicOn z (Set.mem_univ z)),
      fun z hz ↦ ?_, ?_⟩
    · -- Prove `(F_main - T_tail) z = mellinTrunc g_orth z` for `R_big < z.re`.
      have hz_Rzeta : R_zeta < ((2 * q : ℂ) + 2 * (d : ℂ) + 2 * z).re := by
        have h1 : R_zeta / 2 < z.re := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hz
        simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
        have hqd : (0 : ℝ) ≤ (q : ℝ) + (d : ℝ) := by positivity
        linarith
      have hz_Ko : K_o < z.re := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hz
      have hz_pos : 0 < z.re := lt_trans zero_lt_one
        (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hz)
      have hz_s : (s + 1) / 2 < z.re := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hz
      have hzw_pos : 0 < (z + (q : ℂ) + (d : ℂ)).re := by
        simp only [Complex.add_re, Complex.natCast_re]; positivity
      -- Countability of `{n : κ | lam n ≠ 0}` via `hsumm.countable_support`.
      let κ' := {n : κ | lam n ≠ 0}
      have hsupp_eq : κ' =
          Function.support (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)) := by
        ext n
        simp only [κ', Function.mem_support]
        by_cases h0 : lam n = 0
        · simp [h0]
        · simp [h0, (Real.rpow_pos_of_pos (abs_pos.mpr h0) (-s)).ne']
      have hcnt : Countable κ' := (hsupp_eq ▸ hsumm.countable_support).to_subtype
      let G : κ' → ℝ → ℂ := fun n t ↦
        ((t : ℂ) ^ (z + (q : ℂ) + (d : ℂ) - 1) * (Real.exp (-t * lam n.1 ^ 2) : ℂ)) * μ n.1
      have hG_int : ∀ n : κ', Integrable (G n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
        intro n
        have ha : 0 < lam n.1 ^ 2 := sq_pos_of_ne_zero n.2
        have h1 := (integrableOn_and_integral_Ioi_cpow_mul_exp_neg ha hzw_pos).1
        have heq : G n = fun t : ℝ ↦
            ((t : ℂ) ^ (z + (q : ℂ) + (d : ℂ) - 1) * (Real.exp (-(lam n.1 ^ 2) * t) : ℂ)) *
              μ n.1 := by
          ext t; dsimp [G]
          have hmul : -t * lam n.1 ^ 2 = -(lam n.1 ^ 2) * t := by ring
          rw [hmul]
        rw [heq]
        exact h1.mul_const (μ n.1)
      have hG_norm_sum : Summable (fun n : κ' ↦ ∫ t in Set.Ioi (0 : ℝ), ‖G n t‖) := by
        have hsub_summ : Summable (fun n : κ' ↦ |lam n.1| ^ (-s)) := by
          have h1 := hsumm.comp_injective (Subtype.val_injective (p := (· ∈ κ')))
          exact h1.congr fun n ↦ by
            have hne : lam n.1 ≠ 0 := n.2
            simp [hne]
        let α := (z + (q : ℂ) + (d : ℂ)).re
        have hα_pos' : 0 < α := hzw_pos
        have hC_sum := hsub_summ.mul_left
          (C_μ * Real.Gamma α * δ_gap ^ (-(2 * z.re + 2 * (q : ℝ) + (d : ℝ) - s)))
        refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) hC_sum
        have ha : 0 < lam n.1 ^ 2 := sq_pos_of_ne_zero n.2
        have habs : 0 < |lam n.1| := abs_pos.mpr n.2
        have hnorm_eq : ∫ t in Set.Ioi (0 : ℝ), ‖G n t‖ =
            ‖μ n.1‖ * ((lam n.1 ^ 2) ^ (-α) * Real.Gamma α) := by
          have hrew : ∀ t ∈ Set.Ioi (0 : ℝ),
              ‖G n t‖ = ‖μ n.1‖ * (t ^ (α - 1) * Real.exp (-(lam n.1 ^ 2) * t)) := fun t ht ↦ by
            dsimp only [G, α]
            rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
              Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            have hneg : -t * lam n.1 ^ 2 = -(lam n.1 ^ 2) * t := by ring
            rw [hneg]; ring
          rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
            integral_Ioi_rpow_mul_exp_neg_real ha hα_pos']
        rw [hnorm_eq]
        have hlam_pow : (lam n.1 ^ 2) ^ (-α) = |lam n.1| ^ (-(2 * α)) := by
          rw [← sq_abs (lam n.1), ← Real.rpow_natCast |lam n.1| 2, ← Real.rpow_mul habs.le]
          congr 1; push_cast; ring
        rw [hlam_pow]
        have hα_val : α = z.re + (q : ℝ) + (d : ℝ) := by
          simp [α]
        have hexp_ge : 0 ≤ 2 * z.re + 2 * (q : ℝ) + (d : ℝ) - s := by
          have : (0 : ℝ) ≤ 2 * (q : ℝ) + (d : ℝ) := by positivity
          linarith
        have hδ_le : |lam n.1| ^ (-(2 * z.re + 2 * (q : ℝ) + (d : ℝ) - s)) ≤
            δ_gap ^ (-(2 * z.re + 2 * (q : ℝ) + (d : ℝ) - s)) :=
          Real.rpow_le_rpow_of_nonpos hδ_pos (hδ_gap n.1 n.2) (by linarith)
        have hgam_nn : 0 ≤ Real.Gamma α := (Real.Gamma_pos_of_pos hα_pos').le
        calc ‖μ n.1‖ * (|lam n.1| ^ (-(2 * α)) * Real.Gamma α)
            ≤ (C_μ * |lam n.1| ^ d) * (|lam n.1| ^ (-(2 * α)) * Real.Gamma α) :=
              mul_le_mul_of_nonneg_right (hμ_bound n.1 n.2) (by positivity)
          _ = C_μ * Real.Gamma α * (|lam n.1| ^ (d : ℝ) * |lam n.1| ^ (-(2 * α))) := by
              rw [Real.rpow_natCast]; ring
          _ = C_μ * Real.Gamma α *
                (|lam n.1| ^ (-(2 * z.re + 2 * (q : ℝ) + (d : ℝ) - s)) * |lam n.1| ^ (-s)) := by
              rw [← Real.rpow_add habs, ← Real.rpow_add habs, hα_val]; congr 2; ring
          _ ≤ C_μ * Real.Gamma α *
                (δ_gap ^ (-(2 * z.re + 2 * (q : ℝ) + (d : ℝ) - s)) * |lam n.1| ^ (-s)) := by
              gcongr
          _ = C_μ * Real.Gamma α * δ_gap ^ (-(2 * z.re + 2 * (q : ℝ) + (d : ℝ) - s)) *
                |lam n.1| ^ (-s) := by ring
      -- Fubini via `@integral_tsum_of_countable_summable`.
      have hfub := @integral_tsum_of_countable_summable κ' hcnt G (Set.Ioi (0 : ℝ)) hG_int
        hG_norm_sum
      -- Compute LHS of `hfub`: `F_main z`.
      have hlhs_fub : (∑' n : κ', ∫ t in Set.Ioi (0 : ℝ), G n t) = F_main z := by
        have hterm_int : ∀ n : κ', ∫ t in Set.Ioi (0 : ℝ), G n t =
            Complex.Gamma (z + (q : ℂ) + (d : ℂ)) *
              (((|lam n.1| : ℝ) : ℂ) ^ (-((2 * q : ℂ) + 2 * (d : ℂ) + 2 * z)) * μ n.1) := by
          intro n
          have ha : 0 < lam n.1 ^ 2 := sq_pos_of_ne_zero n.2
          have habs : 0 < |lam n.1| := abs_pos.mpr n.2
          have hrew : G n = fun t : ℝ ↦
              ((t : ℂ) ^ (z + (q : ℂ) + (d : ℂ) - 1) * (Real.exp (-(lam n.1 ^ 2) * t) : ℂ)) *
                μ n.1 := by
            ext t; dsimp [G]
            have hmul : -t * lam n.1 ^ 2 = -(lam n.1 ^ 2) * t := by ring
            rw [hmul]
          rw [hrew, integral_mul_const,
            (integrableOn_and_integral_Ioi_cpow_mul_exp_neg ha hzw_pos).2]
          have hcpow : ((lam n.1 ^ 2 : ℝ) : ℂ) ^ (-(z + (q : ℂ) + (d : ℂ))) =
              ((|lam n.1| : ℝ) : ℂ) ^ (-((2 * q : ℂ) + 2 * (d : ℂ) + 2 * z)) := by
            have hsq_ne : ((|lam n.1| ^ 2 : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 habs.ne')
            rw [← sq_abs (lam n.1), Complex.cpow_def_of_ne_zero hsq_ne,
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr habs.ne'),
              ← Complex.ofReal_log (sq_nonneg |lam n.1|), ← Complex.ofReal_log habs.le,
              Real.log_pow]
            push_cast; congr 1; ring
          rw [hcpow]; ring
        simp_rw [hterm_int, tsum_mul_left]
        dsimp only [F_main]
        congr 1
        rw [hR_zeta _ hz_Rzeta]
        have hts := tsum_subtype κ' (fun n : κ ↦
          ((|lam n| : ℝ) : ℂ) ^ (-((2 * q : ℂ) + 2 * (d : ℂ) + 2 * z)) * μ n)
        rw [hts]
        refine tsum_congr fun n ↦ ?_
        by_cases h0 : lam n = 0
        · have hnot : n ∉ κ' := by simp [κ', h0]
          simp [h0, Set.indicator_of_notMem hnot]
        · have hmem : n ∈ κ' := h0
          simp [h0, Set.indicator_of_mem hmem, hμ_eq_Q n]
      -- Compute RHS of `hfub`: `∫_{Ioi 0} t^{z - 1} g_orth t`.
      have hrhs_fub : (∫ t in Set.Ioi (0 : ℝ), ∑' n : κ', G n t) =
          ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * g_orth t := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have hts := tsum_subtype κ' (fun n : κ ↦
          ((t : ℂ) ^ (z + (q : ℂ) + (d : ℂ) - 1) * (Real.exp (-t * lam n ^ 2) : ℂ)) * μ n)
        rw [hts]
        have hpow : (t : ℂ) ^ (z + (q : ℂ) + (d : ℂ) - 1) =
            (t : ℂ) ^ (z - 1) * (t : ℂ) ^ (q + d) := by
          rw [← Complex.cpow_natCast (t : ℂ) (q + d),
            ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
          congr 1; push_cast; ring
        have hind : ∀ n : κ, κ'.indicator (fun n : κ ↦
            ((t : ℂ) ^ (z + (q : ℂ) + (d : ℂ) - 1) * (Real.exp (-t * lam n ^ 2) : ℂ)) * μ n) n =
            ((t : ℂ) ^ (z - 1) * (t : ℂ) ^ (q + d)) *
              (if lam n = 0 then (0 : ℂ) else (Real.exp (-t * lam n ^ 2) : ℂ) * μ n) := by
          intro n
          by_cases h0 : lam n = 0
          · have hnot : n ∉ κ' := by simp [κ', h0]
            simp [h0, Set.indicator_of_notMem hnot]
          · have hmem : n ∈ κ' := h0
            simp only [Set.indicator_of_mem hmem, h0, ↓reduceIte, hpow]; ring
        simp_rw [hind, tsum_mul_left]
        dsimp only [g_orth, orthVal]; ring
      -- Split `Ioi 0 = Ioc 0 1 ∪ Ioi 1`.
      have hint_trunc :
          IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * g_orth t) (Set.Ioc (0 : ℝ) 1) :=
        integrableOn_mellinTrunc_of_bound hc_o hbd_o hz_Ko
      have hint_tail :
          IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * g_orth t) (Set.Ioi (1 : ℝ)) :=
        integrableOn_mellinTail_of_exp_decay hα_pos hcont_orth_Ioi hbd_orth_Ioi z
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun h ↦ if h1 : t ≤ 1 then Or.inl ⟨h, h1⟩ else Or.inr (lt_of_not_ge h1),
          fun h ↦ h.elim And.left (lt_trans zero_lt_one)⟩
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2
      have hF_eq : F_main z = mellinTrunc g_orth z + T_tail z := by
        rw [← hlhs_fub, hfub, hrhs_fub, hunion,
          setIntegral_union hdisj measurableSet_Ioi hint_trunc hint_tail,
          mellinTrunc_def]
      rw [Pi.sub_apply, hF_eq, add_sub_cancel_right]
    · rw [Contour.residue_sub (hF_mero 0 (Set.mem_univ 0))
        (hT_entire.meromorphicOn 0 (Set.mem_univ 0)),
        Contour.residue_eq_zero_of_analyticAt (hT_entire 0 (Set.mem_univ 0)), sub_zero]
  have hsum := hasMellinResidue_add hb_orth hb_ker hres_orth hres_ker
  exact hasMellinResidue_congr (fun t ht ↦ (hfull_eq t ht).symm) hsum

end HeatZetaMellin

end ConnesMoscovici
end TauCeti
