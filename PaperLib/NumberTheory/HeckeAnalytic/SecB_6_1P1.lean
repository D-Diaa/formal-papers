/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.BorelLandau
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.DirichletCoeff
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.HeckeStripBound

import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.GammaStripBounds
import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.SummatoryAsymptotic
import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.ZeroFreeRegion
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet

/-!
# Zero-Free Regions and Logarithmic-Derivative Estimates for Unitary Hecke L-Functions

This module assembles the zero-free region, Dirichlet-series, summatory-asymptotic, and
Ingham-style logarithmic-derivative estimates for finite Hecke L-functions `L_f(s, χ)` attached to
unitary Hecke characters `χ : HeckeCharacter K` (`χ.shift = 0`) over any number field `K : Type*`.

It builds on the foundational submodules under `PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1`:
* `DirichletCoeff`: Dirichlet coefficients `unitaryHeckeCoeff`, real-indexed coefficients
  `unitaryHeckeRealCoeff`, summatory function `unitaryHeckeSummatory`, multiplicativity,
  divisor bounds `a_m = O(m ^ ε)` and `S_{K,χ}(x) = O(x ^ (1 + ε))`, von Mangoldt coefficients
  `unitaryHeckeVonMangoldtCoeff` (`A_m = O(log m)`), log-derivative bounds on `Re s > 1`, and
  the Euler-product logarithm `unitaryHeckeLogSeries`.
* `SummatoryAsymptotic`: classification of characters trivial on `C_K¹`, convergence of the
  normalized summatory function to `NumberField.dedekindZeta_residue K` in the trivial-on-`C_K¹`
  case, and `o(x)` cancellation in the nontrivial-on-`C_K¹` case.
* `BorelLandau`: shifted Borel–Carathéodory bounds, Blaschke-product Landau log-derivative
  estimates, simple connectivity of `zeroFreeDomain η T₀`, global holomorphic logarithms, and
  Ingham concentric-circle bounds.
* `HeckeStripBound`: global meromorphic continuation `unitaryHeckeLFunctionC`, symmetries,
  holomorphy away from poles, and Phragmén–Lindelöf polynomial vertical-strip bounds.
* `ZeroFreeRegion`: the classical Hadamard–de la Vallée Poussin zero-free region
  `classical_zero_free_region_unitaryHeckeLFunctionC` (and the explicit-conductor specialization
  `classical_zero_free_region_rayClassCharacter` for finite-order ray class characters).

Specifically, this module proves the Ingham-type logarithm and logarithmic-derivative bounds inside
any zero-free region `σ > 1 - η(t)` governed by a decreasing boundary curve `η : ℝ → ℝ`,
specializes them to the classical de la Vallée Poussin zero-free region (including on the `1`-line
`σ = 1`), and establishes concrete non-vacuity checks over `ℚ`.

## Main declarations

* `HeckeAnalytic.logDeriv_unitaryHeckeLFunctionC_eq_LSeries`
* `HeckeAnalytic.norm_logDeriv_unitaryHeckeLFunctionC_of_re_gt`
* `HeckeAnalytic.exists_holomorphicLog_unitaryHeckeLFunctionC`
* `HeckeAnalytic.ingham_log_and_logDeriv_bound_unitaryHeckeLFunctionC`
* `HeckeAnalytic.ingham_logDeriv_bound_unitaryHeckeLFunctionC`
* `HeckeAnalytic.classical_logDeriv_bound_unitaryHeckeLFunctionC`
* `HeckeAnalytic.classical_logDeriv_bound_on_oneLine_unitaryHeckeLFunctionC`
* `HeckeAnalytic.nonvacuity_rat_trivial_hecke`
* `HeckeAnalytic.nonvacuity_rat_quadratic_hecke`

## Remarks

* **Real-zero interval**: For a general unitary Hecke character `χ`, uniqueness, simplicity, and
  the quadratic-character condition (`χ ^ 2 = 1`) for real zeros of `L_f(s, χ)` hold on the
  classical Hadamard–de la Vallée Poussin interval
  `[1 - A / ([K : ℚ] ^ 4 * log (A_{K,χ} * 3)), 1)` rather than on all of `[1 / 2, 1]`. At the
  central point `s = 1 / 2`, finite Hecke L-functions can vanish to higher order or vanish for
  non-quadratic characters (for example, algebraic Hecke characters attached to CM elliptic curves
  of rank `≥ 2`). Accordingly, `classical_zero_free_region_unitaryHeckeLFunctionC` and
  `classical_zero_free_region_rayClassCharacter` establish uniqueness, simplicity, and `χ ^ 2 = 1`
  on `[1 - A / ([K : ℚ] ^ 4 * log (A_{K,χ} * 3)), 1)`.
-/

public noncomputable section

open Asymptotics Complex ComplexConjugate Filter IsDedekindDomain Metric NumberField Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions Topology
open scoped BigOperators NumberField Real nonZeroDivisors

namespace HeckeAnalytic

attribute [local instance] Classical.propDecidable

private lemma one_le_log_abs_add_three (t : ℝ) : 1 ≤ Real.log (|t| + 3) := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg t])

/-! ### 1. Holomorphic logarithm on a zero-free domain and right-half-plane log-derivative bound -/

/-- Uniform right-half-plane logarithmic derivative bound for the global finite Hecke L-function:
there exists `A > 0` depending only on `K` such that for every unitary Hecke character `χ` and
every `s` with `1 < Re s`,
`‖logDeriv (unitaryHeckeLFunctionC χ hχ) s‖ ≤ A / min (Re s - 1) 1`. -/
theorem norm_logDeriv_unitaryHeckeLFunctionC_of_re_gt (K : Type*) [Field K] [NumberField K] :
    ∃ A > (0 : ℝ), ∀ (χ : HeckeCharacter K) (hχ : χ.shift = 0) {s : ℂ}, 1 < s.re →
      ‖logDeriv (unitaryHeckeLFunctionC χ hχ) s‖ ≤ A / min (s.re - 1) 1 := by
  obtain ⟨A, hA, hbd⟩ := exists_bound_norm_logDeriv_unitaryHeckeLSeries K
  refine ⟨A, hA, fun χ hχ {s} hs ↦ ?_⟩
  have hev : unitaryHeckeLFunctionC χ hχ =ᶠ[𝓝 s] LSeries (unitaryHeckeCoeff χ hχ) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    rw [unitaryHeckeLFunctionC_eq_LSeries χ hχ hz, unitaryHeckeCoeff_def]
  rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply]
  exact hbd χ hχ hs

section InghamLogDeriv

variable {K : Type*} [Field K] [NumberField K]

/-- On `Re s > 1`, `logDeriv (unitaryHeckeLFunctionC χ hχ) s` coincides with the logarithmic
derivative of the Dirichlet series `LSeries (unitaryHeckeCoeff χ hχ)`. -/
theorem logDeriv_unitaryHeckeLFunctionC_eq_LSeries (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (unitaryHeckeLFunctionC χ hχ) s =
      logDeriv (LSeries (unitaryHeckeCoeff χ hχ)) s := by
  have hev : unitaryHeckeLFunctionC χ hχ =ᶠ[𝓝 s] LSeries (unitaryHeckeCoeff χ hχ) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    rw [unitaryHeckeLFunctionC_eq_LSeries χ hχ hz, unitaryHeckeCoeff_def]
  rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]

/-- If `unitaryHeckeLFunctionC χ hχ` is holomorphic and nonvanishing on `zeroFreeDomain η T₀` for
a continuous nonnegative boundary function `η : ℝ → ℝ`, then the Euler-product logarithm
`unitaryHeckeLogSeries χ hχ` extends holomorphically to a branch `F` of
`log (unitaryHeckeLFunctionC χ hχ)` on `zeroFreeDomain η T₀` with
`deriv F s = logDeriv (unitaryHeckeLFunctionC χ hχ) s`. -/
theorem exists_holomorphicLog_unitaryHeckeLFunctionC (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {η : ℝ → ℝ} (hη : Continuous η) (hη_nn : ∀ t, 0 ≤ η t) (T₀ : ℝ)
    (hdiff : DifferentiableOn ℂ (unitaryHeckeLFunctionC χ hχ) (zeroFreeDomain η T₀))
    (hne : ∀ s ∈ zeroFreeDomain η T₀, unitaryHeckeLFunctionC χ hχ s ≠ 0) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (zeroFreeDomain η T₀) ∧
      (∀ s ∈ zeroFreeDomain η T₀, Complex.exp (F s) = unitaryHeckeLFunctionC χ hχ s) ∧
      (∀ s ∈ zeroFreeDomain η T₀, 1 < s.re → F s = unitaryHeckeLogSeries χ hχ s) ∧
      (∀ s ∈ zeroFreeDomain η T₀, deriv F s = logDeriv (unitaryHeckeLFunctionC χ hχ) s) := by
  obtain ⟨F, hF_diff, hF_exp, hF_eq, hF_der⟩ :=
    exists_holomorphicLog_zeroFreeDomain hη hη_nn T₀ hdiff hne
      (differentiableOn_unitaryHeckeLogSeries χ hχ) (fun s hs ↦ by
        rw [exp_unitaryHeckeLogSeries_eq χ hχ hs, unitaryHeckeLFunctionC_eq_LSeries χ hχ hs,
          unitaryHeckeCoeff_def])
  exact ⟨F, hF_diff, hF_exp, hF_eq, fun s hs ↦ by simpa [logDeriv_apply] using hF_der s hs⟩

/-! ### 2. Ingham concentric-circle bounds in a general zero-free region -/

/-- The outer open Ingham disk `ball (inghamCenter η α T) (((1 + 3 α) / 2) * η T)` is contained in
`zeroFreeDomain η T₀` whenever `0 < α < 1`, `η` is antitone on `[T₀, ∞)`, `0 < η T ≤ 1 / 2`,
`T₀ + 1 < T`, and `((1 + α) / 2) * η T < η (T + ((1 + 3 α) / 2) * η T)`. -/
private lemma ball_inghamCenter_subset_zeroFreeDomain {η : ℝ → ℝ} {α T₀ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη_half : η T ≤ 1 / 2)
    (hη_anti : ∀ ⦃u v : ℝ⦄, T₀ ≤ u → u ≤ v → η v ≤ η u)
    (hT : T₀ + 1 < T)
    (hη_shift : (1 + α) / 2 * η T < η (T + (1 + 3 * α) / 2 * η T)) :
    Metric.ball (inghamCenter η α T) ((1 + 3 * α) / 2 * η T) ⊆ zeroFreeDomain η T₀ := by
  intro z hz
  have hdist : ‖z - inghamCenter η α T‖ < (1 + 3 * α) / 2 * η T := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hrad_lt_one : (1 + 3 * α) / 2 * η T < 1 := by nlinarith
  have him_abs : |z.im - T| ≤ ‖z - inghamCenter η α T‖ := by
    simpa [inghamCenter_im] using Complex.abs_im_le_norm (z - inghamCenter η α T)
  have hre_abs : |z.re - (1 + α * η T)| ≤ ‖z - inghamCenter η α T‖ := by
    simpa [inghamCenter_re] using Complex.abs_re_le_norm (z - inghamCenter η α T)
  have him_gt : T₀ < z.im := by linarith [(abs_le.mp him_abs).1]
  have him_le : z.im ≤ T + (1 + 3 * α) / 2 * η T := by linarith [(abs_le.mp him_abs).2]
  have hη_le : η (T + (1 + 3 * α) / 2 * η T) ≤ η z.im := hη_anti him_gt.le him_le
  have hre_gt : 1 - (1 + α) / 2 * η T < z.re := by
    have h1 := (abs_le.mp hre_abs).1
    linarith
  exact mem_zeroFreeDomain.mpr ⟨by linarith, him_gt⟩

/-- The Dedekind zeta function `dedekindZetaC K` is not differentiable at `s = 1`. -/
private lemma not_differentiableAt_dedekindZetaC_one :
    ¬ DifferentiableAt ℂ (dedekindZetaC K) 1 := by
  intro hdiff
  have hlim0 : Tendsto (fun z : ℂ ↦ (z - 1) * dedekindZetaC K z) (𝓝[≠] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ (z - 1) * dedekindZetaC K z) 1 :=
      (continuousAt_id.sub continuousAt_const).mul hdiff.continuousAt
    have ht : Tendsto (fun z : ℂ ↦ (z - 1) * dedekindZetaC K z) (𝓝[≠] 1)
        (𝓝 ((1 - 1) * dedekindZetaC K 1)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self, zero_mul] using ht
  have hlim_res : Tendsto (fun z : ℂ ↦ (z - 1) * dedekindZetaC K z) (𝓝[≠] 1)
      (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
    have hc : Tendsto (subOneMulDedekindZeta K) (𝓝[≠] 1) (𝓝 (subOneMulDedekindZeta K 1)) :=
      ((differentiable_subOneMulDedekindZeta (K := K)).continuous.tendsto 1).mono_left
        nhdsWithin_le_nhds
    rw [subOneMulDedekindZeta_one] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [subOneMulDedekindZeta_of_ne_one (K := K) hz, unitaryHeckeLFunctionC_one_eq_dedekindZetaC]
  have h0_eq : (0 : ℂ) = (NumberField.dedekindZeta_residue K : ℂ) :=
    tendsto_nhds_unique hlim0 hlim_res
  exact (NumberField.dedekindZeta_residue_pos K).ne' (Complex.ofReal_injective h0_eq.symm)

/-- Uniform polynomial upper bound for `‖unitaryHeckeLFunctionC χ hχ z‖` on the outer Ingham disk
`ball (inghamCenter η α T) (((1 + 3 α) / 2) * η T)` for all `T ≥ T₁`. -/
private lemma exists_poly_bound_inghamBall (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {η : ℝ → ℝ} (hη_cont : Continuous η) {α T₀ T₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT₀_nn : 0 ≤ T₀) (hT₁ : T₀ + 1 < T₁)
    (hη_pos : ∀ t, T₀ ≤ t → 0 < η t) (hη_half : ∀ t, T₀ ≤ t → η t ≤ 1 / 2)
    (hdiff : DifferentiableOn ℂ (unitaryHeckeLFunctionC χ hχ) (zeroFreeDomain η T₀)) :
    ∃ C_M ≥ (1 : ℝ), ∀ T : ℝ, T₁ ≤ T →
      ∀ z ∈ Metric.ball (inghamCenter η α T) ((1 + 3 * α) / 2 * η T),
        ‖unitaryHeckeLFunctionC χ hχ z‖ ≤ C_M * (T + 4) ^ (Module.finrank ℚ K + 1) := by
  by_cases hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))
  · obtain ⟨C_e, hC_e, hbd_e⟩ := exists_halfPlane_poly_bound_entire hχ hnt
    refine ⟨max C_e 1, le_max_right _ _, fun T hT z hz ↦ ?_⟩
    have hηT_pos : 0 < η T := hη_pos T (by linarith)
    have hηT_half : η T ≤ 1 / 2 := hη_half T (by linarith)
    have hdist : ‖z - inghamCenter η α T‖ < (1 + 3 * α) / 2 * η T := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hrad_lt1 : (1 + 3 * α) / 2 * η T < 1 := by nlinarith
    have hre_abs : |z.re - (1 + α * η T)| ≤ ‖z - inghamCenter η α T‖ := by
      simpa [inghamCenter_re] using Complex.abs_re_le_norm (z - inghamCenter η α T)
    have him_abs : |z.im - T| ≤ ‖z - inghamCenter η α T‖ := by
      simpa [inghamCenter_im] using Complex.abs_im_le_norm (z - inghamCenter η α T)
    have hre_ge : -1 / 2 ≤ z.re := by linarith [(abs_le.mp hre_abs).1]
    have him_le : |z.im| + 3 ≤ T + 4 := by
      have hz_im_pos : 0 ≤ z.im := by linarith [(abs_le.mp him_abs).1]
      rw [abs_of_nonneg hz_im_pos]; linarith [(abs_le.mp him_abs).2]
    exact (hbd_e z hre_ge).trans <| mul_le_mul (le_max_left C_e 1)
      (pow_le_pow_left₀ (by positivity) him_le _) (by positivity) (by positivity)
  · push Not at hnt
    obtain ⟨t₀, ht₀⟩ := hnt
    have hL_eq (s : ℂ) : unitaryHeckeLFunctionC χ hχ s = dedekindZetaC K (s + I * (t₀ : ℂ)) := by
      have h1 : χ = (1 : HeckeCharacter K) * normPow K (I * (t₀ : ℂ)) := by
        rw [one_mul]; exact ht₀
      rw [unitaryHeckeLFunctionC_congr_char h1 hχ (shift_mul_normPow_I_mul shift_one t₀),
        unitaryHeckeLFunctionC_mul_normPow 1 shift_one t₀ s,
        unitaryHeckeLFunctionC_one_eq_dedekindZetaC]
    have hneg_t₀_le : -t₀ ≤ T₀ := by
      by_contra hgt; push Not at hgt
      have hmem : (1 : ℂ) - I * (t₀ : ℂ) ∈ zeroFreeDomain η T₀ := by
        rw [mem_zeroFreeDomain]
        have hpos : 0 < η (-t₀) := hη_pos (-t₀) hgt.le
        have hre1 : ((1 : ℂ) - I * (t₀ : ℂ)).re = 1 := by simp
        have him1 : ((1 : ℂ) - I * (t₀ : ℂ)).im = -t₀ := by simp
        rw [hre1, him1]
        exact ⟨by linarith, hgt⟩
      have hdiff_at : DifferentiableAt ℂ (unitaryHeckeLFunctionC χ hχ) (1 - I * (t₀ : ℂ)) :=
        hdiff.differentiableAt ((isOpen_zeroFreeDomain hη_cont T₀).mem_nhds hmem)
      have hζ_diff : DifferentiableAt ℂ (dedekindZetaC K) 1 := by
        have hcomp : DifferentiableAt ℂ (fun s ↦ unitaryHeckeLFunctionC χ hχ (s - I * (t₀ : ℂ)))
            1 :=
          hdiff_at.comp 1 (differentiableAt_id.sub (differentiableAt_const _))
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [hL_eq]; ring_nf
      exact not_differentiableAt_dedekindZetaC_one (K := K) hζ_diff
    obtain ⟨C_z, hC_z, hbd_z⟩ :=
      exists_strip_poly_bound_normalized (1 : HeckeCharacter K) shift_one heckeAvgImShift_one
    set δ : ℝ := T₁ - (T₀ + 1)
    have hδ_pos : 0 < δ := sub_pos.mpr hT₁
    set Z32 : ℝ := ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(3 / 2 : ℝ))
    have hZ32_nn : 0 ≤ Z32 := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    set N : ℕ := Module.finrank ℚ K + 1
    set C_M : ℝ := max (C_z / δ * (1 + |t₀|) ^ N) (max Z32 1)
    have hC_M1 : 1 ≤ C_M := (le_max_right Z32 1).trans (le_max_right _ _)
    refine ⟨C_M, hC_M1, fun T hT z hz ↦ ?_⟩
    have hηT_pos : 0 < η T := hη_pos T (by linarith)
    have hηT_half : η T ≤ 1 / 2 := hη_half T (by linarith)
    have hdist : ‖z - inghamCenter η α T‖ < (1 + 3 * α) / 2 * η T := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hrad_lt1 : (1 + 3 * α) / 2 * η T < 1 := by nlinarith
    have hre_abs : |z.re - (1 + α * η T)| ≤ ‖z - inghamCenter η α T‖ := by
      simpa [inghamCenter_re] using Complex.abs_re_le_norm (z - inghamCenter η α T)
    have him_abs : |z.im - T| ≤ ‖z - inghamCenter η α T‖ := by
      simpa [inghamCenter_im] using Complex.abs_im_le_norm (z - inghamCenter η α T)
    have hre_ge : -1 / 2 ≤ z.re := by linarith [(abs_le.mp hre_abs).1]
    have hz_im_gt : T₀ + δ < z.im := by linarith [(abs_le.mp him_abs).1]
    have hz_im_le : z.im < T + 1 := by linarith [(abs_le.mp him_abs).2]
    by_cases hre_le : z.re ≤ 3 / 2
    · set w : ℂ := z + I * (t₀ : ℂ)
      have hw_re : w.re = z.re := by simp [w]
      have hw_im : w.im = z.im + t₀ := by simp [w]
      have hnorm_w1 : δ ≤ ‖w - 1‖ := by
        have him_w : δ ≤ |w.im| := by
          rw [hw_im, abs_of_pos (by linarith)]; linarith
        have h1 : |w.im| = |(w - 1).im| := by simp
        exact him_w.trans (h1.trans_le (Complex.abs_im_le_norm (w - 1)))
      have hmul := hbd_z w (by rwa [hw_re]) (by rwa [hw_re])
      rw [unitaryHeckeLFunctionC_one_eq_dedekindZetaC, norm_mul] at hmul
      have hdiv : ‖dedekindZetaC K w‖ ≤ C_z / δ * (|w.im| + 3) ^ N := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
        calc ‖dedekindZetaC K w‖ * δ ≤ ‖dedekindZetaC K w‖ * ‖w - 1‖ :=
              mul_le_mul_of_nonneg_left hnorm_w1 (norm_nonneg _)
          _ = ‖w - 1‖ * ‖dedekindZetaC K w‖ := mul_comm _ _
          _ ≤ C_z * (|w.im| + 3) ^ N := hmul
      have htri : |w.im| + 3 ≤ (1 + |t₀|) * (T + 4) := by
        have hz_im_nn : 0 ≤ z.im := by linarith
        have hw_abs : |w.im| ≤ z.im + |t₀| := by
          rw [hw_im]; exact (abs_add_le z.im t₀).trans (by rw [abs_of_nonneg hz_im_nn])
        nlinarith [abs_nonneg t₀]
      rw [hL_eq z]
      have hT4_nn : 0 ≤ T + 4 := by linarith
      calc ‖dedekindZetaC K w‖
          ≤ C_z / δ * (|w.im| + 3) ^ N := hdiv
        _ ≤ C_z / δ * ((1 + |t₀|) * (T + 4)) ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htri N) (by positivity)
        _ = (C_z / δ * (1 + |t₀|) ^ N) * (T + 4) ^ N := by rw [mul_pow, mul_assoc]
        _ ≤ C_M * (T + 4) ^ N := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hre_le
      rw [unitaryHeckeLFunctionC_eq_LSeries χ hχ (by linarith)]
      have h1 := norm_LSeries_unitary_le_of_re_ge χ hχ (by norm_num : (1 : ℝ) < 3 / 2) hre_le.le
      have hZ_le : Z32 ≤ C_M := (le_max_left Z32 1).trans (le_max_right _ _)
      have hpow1 : (1 : ℝ) ≤ (T + 4) ^ N := one_le_pow₀ (by linarith)
      exact (h1.trans hZ_le).trans (le_mul_of_one_le_right (by linarith) hpow1)

/-- **Ingham-type logarithm and logarithmic-derivative estimates in a general zero-free region**:
let `χ : HeckeCharacter K` (`χ.shift = 0`) and let `η : ℝ → ℝ` be a continuous, nonnegative,
antitone boundary curve on `[T₀, ∞)` (`T₀ ≥ 0`, `T₁ > T₀ + 1`, `0 < α < 1`) satisfying:
1. `0 < η t ≤ 1 / 2` for `t ≥ T₀`;
2. `((1 + α) / 2) * η T < η (T + ((1 + 3 α) / 2) * η T)` for `T ≥ T₁`;
3. `unitaryHeckeLFunctionC χ hχ` is holomorphic and nonvanishing on `zeroFreeDomain η T₀`.

Then there exists a holomorphic branch `F` of `log (unitaryHeckeLFunctionC χ hχ)` on
`zeroFreeDomain η T₀` extending `unitaryHeckeLogSeries χ hχ` and a constant `C > 0` such that
for all `T ≥ T₁` and `σ ∈ [1 - α * η T, 1 + α * η T]`:
* `‖F (σ + I * T)‖ ≤ C * (Real.log (T + 3) + Real.log (1 / (α * η T)) + 1)`, and
* `‖logDeriv (unitaryHeckeLFunctionC χ hχ) (σ + I * T)‖ ≤
    C * (Real.log (T + 3) + Real.log (1 / (α * η T)) + 1) / η T`. -/
theorem ingham_log_and_logDeriv_bound_unitaryHeckeLFunctionC
    (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hη_nn : ∀ t, 0 ≤ η t)
    {α T₀ T₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT₀_nn : 0 ≤ T₀) (hT₁ : T₀ + 1 < T₁)
    (hη_pos : ∀ t, T₀ ≤ t → 0 < η t)
    (hη_half : ∀ t, T₀ ≤ t → η t ≤ 1 / 2)
    (hη_anti : ∀ ⦃u v : ℝ⦄, T₀ ≤ u → u ≤ v → η v ≤ η u)
    (hη_shift : ∀ T, T₁ ≤ T → (1 + α) / 2 * η T < η (T + (1 + 3 * α) / 2 * η T))
    (hdiff : DifferentiableOn ℂ (unitaryHeckeLFunctionC χ hχ) (zeroFreeDomain η T₀))
    (hne : ∀ s ∈ zeroFreeDomain η T₀, unitaryHeckeLFunctionC χ hχ s ≠ 0) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (zeroFreeDomain η T₀) ∧
      (∀ s ∈ zeroFreeDomain η T₀, Complex.exp (F s) = unitaryHeckeLFunctionC χ hχ s) ∧
      (∀ s ∈ zeroFreeDomain η T₀, 1 < s.re → F s = unitaryHeckeLogSeries χ hχ s) ∧
      (∀ s ∈ zeroFreeDomain η T₀, deriv F s = logDeriv (unitaryHeckeLFunctionC χ hχ) s) ∧
      ∃ C > (0 : ℝ), ∀ T : ℝ, T₁ ≤ T → ∀ σ : ℝ,
        1 - α * η T ≤ σ → σ ≤ 1 + α * η T →
          ‖F ((σ : ℂ) + (T : ℂ) * I)‖ ≤
              C * (Real.log (T + 3) + Real.log (1 / (α * η T)) + 1) ∧
          ‖logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (T : ℂ) * I)‖ ≤
              C * (Real.log (T + 3) + Real.log (1 / (α * η T)) + 1) / η T := by
  obtain ⟨F, hF_diff, hF_exp, hF_eq, hF_der⟩ :=
    exists_holomorphicLog_unitaryHeckeLFunctionC χ hχ hη_cont hη_nn T₀ hdiff hne
  obtain ⟨C_M, hC_M1, hpoly⟩ :=
    exists_poly_bound_inghamBall χ hχ hη_cont hα0 hα1 hT₀_nn hT₁ hη_pos hη_half hdiff
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_bound_norm_unitaryHeckeLogSeries K
  set N : ℕ := Module.finrank ℚ K + 1
  set K_val : ℝ := 8 * α / (1 - α)
  set K_der : ℝ := 16 * (1 + 3 * α) / (1 - α) ^ 2
  set B₀ : ℝ := Real.log C_M + 2 * (N : ℝ) + Real.log (max C_log 1) + 1
  have hB₀_ge1 : (1 : ℝ) ≤ B₀ := by
    dsimp only [B₀]
    have h1 : 0 ≤ Real.log C_M := Real.log_nonneg hC_M1
    have h2 : 0 ≤ Real.log (max C_log 1) := Real.log_nonneg (le_max_right _ _)
    have h3 : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
    linarith
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_ge1
  set C : ℝ := max ((K_val + 1) * B₀) (K_der * B₀)
  have hK_val_pos : 0 < K_val := div_pos (by positivity) (sub_pos.mpr hα1)
  have hK_der_pos : 0 < K_der := div_pos (by positivity) (pow_pos (sub_pos.mpr hα1) 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos (by positivity) hB₀_pos) (le_max_left _ _)
  refine ⟨F, hF_diff, hF_exp, hF_eq, hF_der, C, hC_pos, fun T hT σ hσ_lo hσ_hi ↦ ?_⟩
  have hηT_pos : 0 < η T := hη_pos T (by linarith)
  have hηT_half : η T ≤ 1 / 2 := hη_half T (by linarith)
  have hball_sub := ball_inghamCenter_subset_zeroFreeDomain hα0 hα1 hηT_half hη_anti
    (by linarith) (hη_shift T hT)
  have hs₀_mem_ball : inghamCenter η α T ∈
      Metric.ball (inghamCenter η α T) ((1 + 3 * α) / 2 * η T) :=
    Metric.mem_ball_self (by positivity)
  have hs₀_mem_Ω : inghamCenter η α T ∈ zeroFreeDomain η T₀ := hball_sub hs₀_mem_ball
  have hs₀_re_gt : 1 < (inghamCenter η α T).re := by
    rw [inghamCenter_re]; linarith [mul_pos hα0 hηT_pos]
  have hs₀_F : F (inghamCenter η α T) = unitaryHeckeLogSeries χ hχ (inghamCenter η α T) :=
    hF_eq _ hs₀_mem_Ω hs₀_re_gt
  have hαη_le1 : α * η T ≤ 1 := by nlinarith
  have hmin_eq : min ((inghamCenter η α T).re - 1) 1 = α * η T := by
    rw [inghamCenter_re, add_sub_cancel_left]; exact min_eq_left hαη_le1
  have hnorm_Fs₀ : ‖F (inghamCenter η α T)‖ ≤
      Real.log (max C_log 1) + Real.log (1 / (α * η T)) := by
    rw [hs₀_F]
    have h1 := hlog_bd χ hχ hs₀_re_gt
    rw [hmin_eq] at h1
    have h2 : Real.log (C_log / (α * η T)) ≤
        Real.log (max C_log 1) + Real.log (1 / (α * η T)) := by
      rw [show C_log / (α * η T) = C_log * (1 / (α * η T)) by ring,
        Real.log_mul hC_log.ne' (by positivity)]
      exact add_le_add_left (Real.log_le_log hC_log (le_max_left _ _)) _
    exact h1.trans h2
  set M : ℝ := Real.log (C_M * (T + 4) ^ N)
  have hre_le_M : ∀ z ∈ Metric.ball (inghamCenter η α T) ((1 + 3 * α) / 2 * η T),
      (F z).re ≤ M := by
    intro z hz
    have hne_z : unitaryHeckeLFunctionC χ hχ z ≠ 0 := hne z (hball_sub hz)
    have hnorm_pos : 0 < ‖unitaryHeckeLFunctionC χ hχ z‖ := norm_pos_iff.mpr hne_z
    have hexp_norm : Real.exp (F z).re = ‖unitaryHeckeLFunctionC χ hχ z‖ := by
      rw [← hF_exp z (hball_sub hz), Complex.norm_exp]
    rw [← Real.log_exp (F z).re, hexp_norm]
    exact Real.log_le_log hnorm_pos (hpoly T hT z hz)
  have hM_le : M ≤ Real.log C_M + 2 * (N : ℝ) * Real.log (T + 3) := by
    dsimp only [M]
    have hT_pos : 0 < T := by linarith
    have hT4_le : T + 4 ≤ (T + 3) ^ 2 := by nlinarith
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have hlog4 : Real.log (T + 4) ≤ 2 * Real.log (T + 3) := by
      calc Real.log (T + 4) ≤ Real.log ((T + 3) ^ 2) := Real.log_le_log (by positivity) hT4_le
        _ = 2 * Real.log (T + 3) := by rw [Real.log_pow]; norm_num
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  set Q : ℝ := Real.log (T + 3) + Real.log (1 / (α * η T)) + 1
  have hlogT3 : 1 ≤ Real.log (T + 3) := by
    have := one_le_log_abs_add_three T
    rwa [abs_of_pos (by linarith : 0 < T)] at this
  have hlog_inv_nn : 0 ≤ Real.log (1 / (α * η T)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (mul_pos hα0 hηT_pos)]; exact hαη_le1
  have hM_sub_re : M - (F (inghamCenter η α T)).re ≤ B₀ * Q := by
    have hneg_re : -(F (inghamCenter η α T)).re ≤ ‖F (inghamCenter η α T)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h1 : M - (F (inghamCenter η α T)).re ≤
        Real.log C_M + 2 * (N : ℝ) * Real.log (T + 3) +
          Real.log (max C_log 1) + Real.log (1 / (α * η T)) := by
      linarith
    have hCM_le : Real.log C_M + Real.log (max C_log 1) ≤ B₀ := by
      dsimp only [B₀]; linarith [show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity]
    have h2N_le : 2 * (N : ℝ) ≤ B₀ := by
      dsimp only [B₀]
      have : 0 ≤ Real.log C_M := Real.log_nonneg hC_M1
      have : 0 ≤ Real.log (max C_log 1) := Real.log_nonneg (le_max_right _ _)
      linarith
    dsimp only [Q]; nlinarith
  set z : ℂ := (σ : ℂ) + (T : ℂ) * I
  have hz_cb : z ∈ Metric.closedBall (inghamCenter η α T) (2 * α * η T) :=
    mem_closedBall_inghamCenter_of_re_mem hα0 hηT_pos hσ_lo hσ_hi
  have hz_ball : z ∈ Metric.ball (inghamCenter η α T) ((1 + 3 * α) / 2 * η T) := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz_cb) (by nlinarith)
  have hz_Ω : z ∈ zeroFreeDomain η T₀ := hball_sub hz_ball
  obtain ⟨hval_bd, hder_bd⟩ := ingham_borelCaratheodory_estimates hα0 hα1 hηT_pos
    (hF_diff.mono hball_sub) hre_le_M hz_cb
  have hFs₀_le : ‖F (inghamCenter η α T)‖ ≤ B₀ * Q := by
    have h2 : Real.log (max C_log 1) ≤ B₀ := by
      dsimp only [B₀]
      have : 0 ≤ Real.log C_M := Real.log_nonneg hC_M1
      linarith [show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity]
    dsimp only [Q]; nlinarith
  have hQ_pos : 0 < Q := by dsimp only [Q]; linarith
  constructor
  · calc ‖F z‖ = ‖(F z - F (inghamCenter η α T)) + F (inghamCenter η α T)‖ := by ring_nf
      _ ≤ ‖F z - F (inghamCenter η α T)‖ + ‖F (inghamCenter η α T)‖ := norm_add_le _ _
      _ ≤ K_val * (M - (F (inghamCenter η α T)).re) + B₀ * Q := add_le_add hval_bd hFs₀_le
      _ ≤ K_val * (B₀ * Q) + B₀ * Q :=
          add_le_add_left (mul_le_mul_of_nonneg_left hM_sub_re hK_val_pos.le) _
      _ = ((K_val + 1) * B₀) * Q := by ring
      _ ≤ C * Q := mul_le_mul_of_nonneg_right (le_max_left _ _) hQ_pos.le
  · rw [← hF_der z hz_Ω]
    have hder_rew : 16 * (1 + 3 * α) / ((1 - α) ^ 2 * η T) = K_der / η T := by
      dsimp only [K_der]; rw [div_div]
    rw [hder_rew] at hder_bd
    calc ‖deriv F z‖
        ≤ (K_der / η T) * (M - (F (inghamCenter η α T)).re) := hder_bd
      _ ≤ (K_der / η T) * (B₀ * Q) :=
          mul_le_mul_of_nonneg_left hM_sub_re (div_nonneg hK_der_pos.le hηT_pos.le)
      _ = (K_der * B₀) * Q / η T := by ring
      _ ≤ C * Q / η T := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ_pos.le) hηT_pos.le

/-- **Ingham logarithmic-derivative bound on the half-plane `σ ≥ 1 - α η(T)`**:
combining `ingham_log_and_logDeriv_bound_unitaryHeckeLFunctionC` (for
`1 - α η(T) ≤ σ ≤ 1 + α η(T)`) with `norm_logDeriv_unitaryHeckeLFunctionC_of_re_gt` (for
`σ > 1 + α η(T)`), if additionally `η T ≥ c / Real.log (T + 3)` for `T ≥ T₁`, then there exists
`C > 0` such that for all `T ≥ T₁` and all `σ ≥ 1 - α η(T)`:
`‖logDeriv (unitaryHeckeLFunctionC χ hχ) (σ + I * T)‖ ≤ C * (Real.log (T + 3)) ^ 2`. -/
theorem ingham_logDeriv_bound_unitaryHeckeLFunctionC
    (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hη_nn : ∀ t, 0 ≤ η t)
    {α T₀ T₁ c_η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT₀_nn : 0 ≤ T₀) (hT₁ : T₀ + 1 < T₁) (hc_η : 0 < c_η)
    (hη_pos : ∀ t, T₀ ≤ t → 0 < η t)
    (hη_half : ∀ t, T₀ ≤ t → η t ≤ 1 / 2)
    (hη_anti : ∀ ⦃u v : ℝ⦄, T₀ ≤ u → u ≤ v → η v ≤ η u)
    (hη_shift : ∀ T, T₁ ≤ T → (1 + α) / 2 * η T < η (T + (1 + 3 * α) / 2 * η T))
    (hη_lb : ∀ T, T₁ ≤ T → c_η / Real.log (T + 3) ≤ η T)
    (hdiff : DifferentiableOn ℂ (unitaryHeckeLFunctionC χ hχ) (zeroFreeDomain η T₀))
    (hne : ∀ s ∈ zeroFreeDomain η T₀, unitaryHeckeLFunctionC χ hχ s ≠ 0) :
    ∃ C > (0 : ℝ), ∀ T : ℝ, T₁ ≤ T → ∀ σ : ℝ, 1 - α * η T ≤ σ →
      ‖logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (T : ℂ) * I)‖ ≤
        C * (Real.log (T + 3)) ^ 2 := by
  obtain ⟨_, _, _, _, _, C₁, hC₁, hbd₁⟩ :=
    ingham_log_and_logDeriv_bound_unitaryHeckeLFunctionC χ hχ hη_cont hη_nn hα0 hα1
      hT₀_nn hT₁ hη_pos hη_half hη_anti hη_shift hdiff hne
  obtain ⟨A_K, hA_K, hbd_gt⟩ := norm_logDeriv_unitaryHeckeLFunctionC_of_re_gt K
  set M_log : ℝ := max (Real.log (1 / (α * c_η))) 0
  set C_in : ℝ := C₁ * (3 + M_log) / c_η
  set C_out : ℝ := A_K / (α * c_η)
  refine ⟨max C_in C_out, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun T hT σ hσ ↦ ?_⟩
  have hηT_pos : 0 < η T := hη_pos T (by linarith)
  have hηT_half : η T ≤ 1 / 2 := hη_half T (by linarith)
  have hlogT3 : 1 ≤ Real.log (T + 3) := by
    have := one_le_log_abs_add_three T
    rwa [abs_of_pos (by linarith : 0 < T)] at this
  have hinv_η : (η T)⁻¹ ≤ Real.log (T + 3) / c_η := by
    have hlb := hη_lb T hT
    calc (η T)⁻¹ ≤ (c_η / Real.log (T + 3))⁻¹ :=
          inv_anti₀ (div_pos hc_η (by linarith)) hlb
      _ = Real.log (T + 3) / c_η := inv_div _ _
  by_cases hσ_le : σ ≤ 1 + α * η T
  · have hstep := (hbd₁ T hT σ hσ hσ_le).2
    have hlog_inv : Real.log (1 / (α * η T)) ≤ M_log + Real.log (T + 3) := by
      have h1 : 1 / (α * η T) ≤ (1 / (α * c_η)) * Real.log (T + 3) := by
        rw [one_div, mul_inv, one_div, mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hinv_η.trans_eq (by rw [div_eq_inv_mul])) (by positivity)
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by positivity) (by linarith)] at h2
      have hloglog : Real.log (Real.log (T + 3)) ≤ Real.log (T + 3) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      linarith [le_max_left (Real.log (1 / (α * c_η))) 0]
    have hQ_le : Real.log (T + 3) + Real.log (1 / (α * η T)) + 1 ≤
        (3 + M_log) * Real.log (T + 3) := by
      have hM_nn : 0 ≤ M_log := le_max_right _ _
      nlinarith
    calc ‖logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (T : ℂ) * I)‖
        ≤ C₁ * (Real.log (T + 3) + Real.log (1 / (α * η T)) + 1) / η T := hstep
      _ ≤ C₁ * ((3 + M_log) * Real.log (T + 3)) * (η T)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQ_le hC₁.le) (inv_nonneg.mpr hηT_pos.le)
      _ ≤ C₁ * ((3 + M_log) * Real.log (T + 3)) * (Real.log (T + 3) / c_η) :=
          mul_le_mul_of_nonneg_left hinv_η (by positivity)
      _ = C_in * (Real.log (T + 3)) ^ 2 := by dsimp only [C_in]; ring
      _ ≤ max C_in C_out * (Real.log (T + 3)) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hσ_le
    have hre_eq : ((σ : ℂ) + (T : ℂ) * I).re = σ := by simp
    have hs_re : 1 < ((σ : ℂ) + (T : ℂ) * I).re := by
      rw [hre_eq]; linarith [mul_pos hα0 hηT_pos]
    have hgt := hbd_gt χ hχ hs_re
    rw [hre_eq] at hgt
    have hαη_le1 : α * η T ≤ 1 := by nlinarith
    have hmin_ge : α * η T ≤ min (σ - 1) 1 := le_min (by linarith) hαη_le1
    have hdiv_le : A_K / min (σ - 1) 1 ≤ A_K / (α * η T) :=
      div_le_div_of_nonneg_left hA_K.le (mul_pos hα0 hηT_pos) hmin_ge
    have h1 : A_K / (α * η T) ≤ C_out * Real.log (T + 3) := by
      calc A_K / (α * η T) = (A_K / α) * (η T)⁻¹ := by ring
        _ ≤ (A_K / α) * (Real.log (T + 3) / c_η) :=
            mul_le_mul_of_nonneg_left hinv_η (by positivity)
        _ = C_out * Real.log (T + 3) := by dsimp only [C_out]; ring
    have hlog_sq : Real.log (T + 3) ≤ (Real.log (T + 3)) ^ 2 := by nlinarith
    calc ‖logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (T : ℂ) * I)‖
        ≤ A_K / min (σ - 1) 1 := hgt
      _ ≤ A_K / (α * η T) := hdiv_le
      _ ≤ C_out * Real.log (T + 3) := h1
      _ ≤ C_out * (Real.log (T + 3)) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ ≤ max C_in C_out * (Real.log (T + 3)) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### 3. Specialization to the classical zero-free region and the `1`-line -/

/-- Conjugation symmetry for the logarithmic derivative of a unitary Hecke L-function:
`‖logDeriv (unitaryHeckeLFunctionC χ hχ) (conj s)‖ =
  ‖logDeriv (unitaryHeckeLFunctionC χ⁻¹ _) s‖`. -/
private lemma norm_logDeriv_unitaryHeckeLFunctionC_conj (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (s : ℂ) :
    ‖logDeriv (unitaryHeckeLFunctionC χ hχ) (conj s)‖ =
      ‖logDeriv (unitaryHeckeLFunctionC χ⁻¹ (by rw [shift_inv, hχ, neg_zero])) s‖ := by
  have hχ_inv : χ⁻¹.shift = 0 := by rw [shift_inv, hχ, neg_zero]
  have hfun : unitaryHeckeLFunctionC χ⁻¹ hχ_inv =
      (starRingEnd ℂ) ∘ unitaryHeckeLFunctionC χ hχ ∘ (starRingEnd ℂ) := by
    ext z
    simpa [Function.comp_apply, starRingEnd_self_apply] using
      unitaryHeckeLFunctionC_inv_conj χ hχ (conj z)
  have hval : ‖unitaryHeckeLFunctionC χ⁻¹ hχ_inv s‖ = ‖unitaryHeckeLFunctionC χ hχ (conj s)‖ := by
    rw [hfun, Function.comp_apply, Function.comp_apply, Complex.norm_conj]
  have hder : ‖deriv (unitaryHeckeLFunctionC χ⁻¹ hχ_inv) s‖ =
      ‖deriv (unitaryHeckeLFunctionC χ hχ) (conj s)‖ := by
    rw [hfun]
    have hconj_deriv : ∀ g : ℂ → ℂ, ∀ w : ℂ,
        deriv ((starRingEnd ℂ) ∘ g ∘ (starRingEnd ℂ)) w = conj (deriv g (conj w)) := by
      intro g w
      by_cases hd : DifferentiableAt ℂ g (conj w)
      · have h := (HasDerivAt.conj_conj (hd.hasDerivAt)).deriv
        rwa [starRingEnd_self_apply] at h
      · have hnd : ¬ DifferentiableAt ℂ ((starRingEnd ℂ) ∘ g ∘ (starRingEnd ℂ)) w := by
          intro h
          apply hd
          have h2 := (HasDerivAt.conj_conj h.hasDerivAt).differentiableAt
          have h2' : (starRingEnd ℂ) ∘ ((starRingEnd ℂ) ∘ g ∘ (starRingEnd ℂ)) ∘
              (starRingEnd ℂ) = g := by
            ext z; simp [Function.comp_apply]
          rw [h2'] at h2
          exact h2
        rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, map_zero]
    rw [hconj_deriv, Complex.norm_conj]
  rw [logDeriv_apply, logDeriv_apply, norm_div, norm_div, hder, hval]

/-- Upper-half-plane specialization of the classical zero-free region to the Ingham
logarithmic-derivative bound: for any unitary Hecke character `χ`, there exist `T₁ ≥ 2` and
`c, C > 0` such that on `σ ≥ 1 - c / log (T + 3)` and `T ≥ T₁`,
`‖logDeriv (unitaryHeckeLFunctionC χ hχ) (σ + I * T)‖ ≤ C * (log (T + 3)) ^ 2`. -/
private lemma classical_logDeriv_bound_pos_im (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ∃ (c : ℝ) (_ : 0 < c) (T₁ : ℝ) (_ : 2 ≤ T₁) (C : ℝ) (_ : 0 < C),
      ∀ T : ℝ, T₁ ≤ T → ∀ σ : ℝ, 1 - c / Real.log (T + 3) ≤ σ →
        ‖logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (T : ℂ) * I)‖ ≤
          C * (Real.log (T + 3)) ^ 2 := by
  obtain ⟨A, hA_pos, hZFR⟩ := classical_zero_free_region_unitaryHeckeLFunctionC
  obtain ⟨A_χ, hA_χ1, hno_zero, _, _⟩ := hZFR K χ hχ
  set d4 : ℝ := (Module.finrank ℚ K : ℝ) ^ 4
  have hd4_pos : 0 < d4 := pow_pos (Nat.cast_pos.mpr Module.finrank_pos) 4
  set c₀ : ℝ := min (A / (2 * d4)) (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by norm_num)
  let η : ℝ → ℝ := fun t ↦ c₀ / Real.log (A_χ * (|t| + 3))
  have hlog_ge1 (t : ℝ) : 1 ≤ Real.log (A_χ * (|t| + 3)) := by
    rw [Real.log_mul (by linarith) (by positivity)]
    linarith [Real.log_nonneg hA_χ1, one_le_log_abs_add_three t]
  have hη_cont : Continuous η :=
    continuous_const.div
      (Continuous.log (continuous_const.mul (continuous_abs.add continuous_const)) fun t ↦
        (mul_pos (by linarith) (show (0 : ℝ) < |t| + 3 by linarith [abs_nonneg t])).ne')
      fun t ↦ (lt_of_lt_of_le zero_lt_one (hlog_ge1 t)).ne'
  have hη_nn (t : ℝ) : 0 ≤ η t := div_nonneg hc₀_pos.le (by linarith [hlog_ge1 t])
  have hη_pos (t : ℝ) : 0 < η t := div_pos hc₀_pos (by linarith [hlog_ge1 t])
  have hη_half (t : ℝ) : η t ≤ 1 / 2 := by
    calc η t = c₀ / Real.log (A_χ * (|t| + 3)) := rfl
      _ ≤ c₀ / 1 := div_le_div_of_nonneg_left hc₀_pos.le zero_lt_one (hlog_ge1 t)
      _ = c₀ := div_one _
      _ ≤ 1 / 2 := min_le_right _ _
  set T₀ : ℝ := if h : ∃ t : ℝ, χ = normPow K (I * (t : ℂ)) then |h.choose| + 1 else 1
  have hT₀_ge1 : 1 ≤ T₀ := by
    dsimp only [T₀]; split_ifs with h
    · linarith [abs_nonneg h.choose]
    · exact le_rfl
  have hT₀_nn : 0 ≤ T₀ := by linarith
  have hne_pole (s : ℂ) (hs : s ∈ zeroFreeDomain η T₀) :
      ∀ t : ℝ, χ = normPow K (I * (t : ℂ)) → s ≠ 1 - I * (t : ℂ) := by
    intro t ht heq
    have hex : ∃ u : ℝ, χ = normPow K (I * (u : ℂ)) := ⟨t, ht⟩
    have ht_eq : t = hex.choose :=
      normPow_I_mul_injective (ht.symm.trans hex.choose_spec)
    have hT₀_eq : T₀ = |hex.choose| + 1 := by dsimp only [T₀]; rw [dite_eq_left hex]
    have him : s.im = -t := by rw [heq]; simp
    have hgt : T₀ < s.im := (mem_zeroFreeDomain.mp hs).2
    rw [him, ht_eq, hT₀_eq] at hgt
    linarith [neg_le_abs hex.choose]
  have hdiff : DifferentiableOn ℂ (unitaryHeckeLFunctionC χ hχ) (zeroFreeDomain η T₀) := by
    intro s hs
    exact (analyticAt_unitaryHeckeLFunctionC_of_ne_pole hχ
      (hne_pole s hs)).differentiableAt.differentiableWithinAt
  have hne_zero : ∀ s ∈ zeroFreeDomain η T₀, unitaryHeckeLFunctionC χ hχ s ≠ 0 := by
    intro s hs
    have hs' := mem_zeroFreeDomain.mp hs
    have hre_ge : 1 - A / (d4 * Real.log (A_χ * (|s.im| + 3))) ≤ s.re := by
      have h1 : 1 - η s.im < s.re := hs'.1
      have hlog_pos : 0 < Real.log (A_χ * (|s.im| + 3)) :=
        lt_of_lt_of_le zero_lt_one (hlog_ge1 s.im)
      have h2 : η s.im ≤ A / (d4 * Real.log (A_χ * (|s.im| + 3))) := by
        dsimp only [η]
        have hc_le : c₀ ≤ A / (2 * d4) := min_le_left _ _
        calc c₀ / Real.log (A_χ * (|s.im| + 3))
            ≤ (A / (2 * d4)) / Real.log (A_χ * (|s.im| + 3)) :=
              div_le_div_of_nonneg_right hc_le hlog_pos.le
          _ = A / (2 * d4 * Real.log (A_χ * (|s.im| + 3))) := by rw [div_div]
          _ ≤ A / (d4 * Real.log (A_χ * (|s.im| + 3))) :=
              div_le_div_of_nonneg_left hA_pos.le (mul_pos hd4_pos hlog_pos)
                (by nlinarith)
      linarith
    have him_ne : s.im ≠ 0 := by linarith [hs'.2]
    exact hno_zero s hre_ge (hne_pole s hs) (Or.inr (Or.inl him_ne))
  have hη_anti : ∀ ⦃u v : ℝ⦄, T₀ ≤ u → u ≤ v → η v ≤ η u := by
    intro u v hu huv
    dsimp only [η]
    refine div_le_div_of_nonneg_left hc₀_pos.le (by linarith [hlog_ge1 u]) ?_
    refine Real.log_le_log (by positivity) ?_
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  set T₁ : ℝ := max (T₀ + 2) 2
  have hT₁_gt : T₀ + 1 < T₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hT₁_ge2 : 2 ≤ T₁ := le_max_right _ _
  have hη_shift : ∀ T, T₁ ≤ T →
      (1 + (1 / 2 : ℝ)) / 2 * η T < η (T + (1 + 3 * (1 / 2 : ℝ)) / 2 * η T) := by
    intro T hT
    have hT_pos : 0 < T := by linarith
    have hηT_pos : 0 < η T := hη_pos T
    have hrad_le1 : (1 + 3 * (1 / 2 : ℝ)) / 2 * η T ≤ 1 := by
      have := hη_half T; linarith
    have hrad_nn : 0 ≤ (1 + 3 * (1 / 2 : ℝ)) / 2 * η T := by positivity
    set r : ℝ := (1 + 3 * (1 / 2 : ℝ)) / 2 * η T
    have hr_nn : 0 ≤ r := hrad_nn
    have hr_le1 : r ≤ 1 := hrad_le1
    have hlogT : 1 ≤ Real.log (A_χ * (T + 3)) := by
      have := hlog_ge1 T; rwa [abs_of_pos hT_pos] at this
    have hA_pos_r : 0 < A_χ := by linarith
    have hlog_add : Real.log (A_χ * (T + r + 3)) < (4 / 3 : ℝ) * Real.log (A_χ * (T + 3)) := by
      have hratio : A_χ * (T + r + 3) ≤ (6 / 5 : ℝ) * (A_χ * (T + 3)) := by
        have hT2 : 2 ≤ T := by linarith
        nlinarith
      have h1 : Real.log (A_χ * (T + r + 3)) ≤ Real.log ((6 / 5 : ℝ) * (A_χ * (T + 3))) :=
        Real.log_le_log (mul_pos hA_pos_r (by linarith)) hratio
      rw [Real.log_mul (by norm_num) (mul_pos hA_pos_r (by linarith)).ne'] at h1
      have hlog65 : Real.log (6 / 5 : ℝ) < 1 / 3 :=
        (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)).trans_lt (by norm_num)
      linarith
    have hden_pos : 0 < Real.log (A_χ * (T + r + 3)) :=
      lt_of_lt_of_le zero_lt_one (by
        have := hlog_ge1 (T + r); rwa [abs_of_pos (by linarith)] at this)
    have hη_lhs : η T = c₀ / Real.log (A_χ * (T + 3)) := by
      dsimp only [η]; rw [abs_of_pos hT_pos]
    have hη_rhs : η (T + r) = c₀ / Real.log (A_χ * (T + r + 3)) := by
      dsimp only [η]; rw [abs_of_pos (by linarith)]
    rw [show (1 + (1 / 2 : ℝ)) / 2 * η T = c₀ / ((4 / 3 : ℝ) * Real.log (A_χ * (T + 3))) by
        rw [hη_lhs]; ring,
      show η (T + (1 + 3 * (1 / 2 : ℝ)) / 2 * η T) = c₀ / Real.log (A_χ * (T + r + 3)) from hη_rhs]
    exact div_lt_div_of_pos_left hc₀_pos hden_pos hlog_add
  set c_η : ℝ := c₀ / (Real.log A_χ + 1)
  have hc_η_pos : 0 < c_η := div_pos hc₀_pos (by linarith [Real.log_nonneg hA_χ1])
  have hη_lb : ∀ T, T₁ ≤ T → c_η / Real.log (T + 3) ≤ η T := by
    intro T hT
    have hT_pos : 0 < T := by linarith
    have hlogT3 : 1 ≤ Real.log (T + 3) := by
      have := one_le_log_abs_add_three T; rwa [abs_of_pos hT_pos] at this
    dsimp only [η, c_η]
    rw [abs_of_pos hT_pos, div_div, Real.log_mul (by linarith) (by positivity)]
    refine div_le_div_of_nonneg_left hc₀_pos.le (by linarith [Real.log_nonneg hA_χ1]) ?_
    nlinarith [Real.log_nonneg hA_χ1]
  obtain ⟨C, hC_pos, hbd⟩ := ingham_logDeriv_bound_unitaryHeckeLFunctionC χ hχ hη_cont hη_nn
    (α := 1 / 2) (T₀ := T₀) (T₁ := T₁) (c_η := c_η) (by norm_num) (by norm_num)
    hT₀_nn hT₁_gt hc_η_pos (fun t _ ↦ hη_pos t) (fun t _ ↦ hη_half t)
    hη_anti hη_shift hη_lb hdiff hne_zero
  refine ⟨(1 / 2 : ℝ) * c_η, by positivity, T₁, hT₁_ge2, C, hC_pos, fun T hT σ hσ ↦ ?_⟩
  have hσ' : 1 - (1 / 2 : ℝ) * η T ≤ σ := by
    have := hη_lb T hT
    have : (1 / 2 : ℝ) * c_η / Real.log (T + 3) ≤ (1 / 2 : ℝ) * η T := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left this (by norm_num)
    linarith
  exact hbd T hT σ hσ'

/-- **Classical logarithmic-derivative bound for unitary Hecke L-functions (two-sided in `Im s`)**:
for every number field `K` and every unitary Hecke character `χ : HeckeCharacter K`
(`χ.shift = 0`), there exist constants `c > 0`, `T₁ ≥ 2`, and `C > 0` such that for every `s : ℂ`
with `|Im s| ≥ T₁` and `Re s ≥ 1 - c / log (|Im s| + 3)`,
`‖logDeriv (unitaryHeckeLFunctionC χ hχ) s‖ ≤ C * (log (|Im s| + 3)) ^ 2`. -/
theorem classical_logDeriv_bound_unitaryHeckeLFunctionC
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ∃ (c : ℝ) (_ : 0 < c) (T₁ : ℝ) (_ : 2 ≤ T₁) (C : ℝ) (_ : 0 < C),
      ∀ s : ℂ, T₁ ≤ |s.im| → 1 - c / Real.log (|s.im| + 3) ≤ s.re →
        ‖logDeriv (unitaryHeckeLFunctionC χ hχ) s‖ ≤ C * (Real.log (|s.im| + 3)) ^ 2 := by
  have hχ_inv : χ⁻¹.shift = 0 := by rw [shift_inv, hχ, neg_zero]
  obtain ⟨c₁, hc₁, T₁, hT₁, C₁, hC₁, hbd₁⟩ := classical_logDeriv_bound_pos_im χ hχ
  obtain ⟨c₂, hc₂, T₂, hT₂, C₂, hC₂, hbd₂⟩ := classical_logDeriv_bound_pos_im χ⁻¹ hχ_inv
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max T₁ T₂, hT₁.trans (le_max_left _ _),
    max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun s hs_im hs_re ↦ ?_⟩
  have hlog_pos : 0 < Real.log (|s.im| + 3) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_abs_add_three s.im)
  by_cases him_nn : 0 ≤ s.im
  · have hT : T₁ ≤ s.im := (le_max_left T₁ T₂).trans (by rwa [abs_of_nonneg him_nn] at hs_im)
    have hlog_nn : 0 ≤ Real.log (s.im + 3) := by
      have h := hlog_pos.le; rwa [abs_of_nonneg him_nn] at h
    have hre' : 1 - c₁ / Real.log (s.im + 3) ≤ s.re := by
      rw [abs_of_nonneg him_nn] at hs_re
      have hdiv := div_le_div_of_nonneg_right (min_le_left c₁ c₂) hlog_nn
      linarith
    have hs_eq : (s.re : ℂ) + (s.im : ℂ) * I = s := Complex.re_add_im s
    have hstep := hbd₁ s.im hT s.re hre'
    rw [hs_eq, ← abs_of_nonneg him_nn] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
  · push Not at him_nn
    have hT : T₂ ≤ -s.im := (le_max_right T₁ T₂).trans (by rwa [abs_of_neg him_nn] at hs_im)
    have hlog_nn : 0 ≤ Real.log (-s.im + 3) := by
      have h := hlog_pos.le; rwa [abs_of_neg him_nn] at h
    have hre' : 1 - c₂ / Real.log (-s.im + 3) ≤ s.re := by
      rw [abs_of_neg him_nn] at hs_re
      have hdiv := div_le_div_of_nonneg_right (min_le_right c₁ c₂) hlog_nn
      linarith
    have hconj_eq : (s.re : ℂ) + ((-s.im : ℝ) : ℂ) * I = conj s := by
      apply Complex.ext <;> simp
    have hstep := hbd₂ (-s.im) hT s.re hre'
    rw [hconj_eq, ← abs_of_neg him_nn] at hstep
    have hsym := norm_logDeriv_unitaryHeckeLFunctionC_conj χ hχ (conj s)
    rw [starRingEnd_self_apply] at hsym
    rw [hsym]
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))

/-- **Classical logarithmic-derivative bound on the `1`-line**: for every number field `K` and
every unitary Hecke character `χ : HeckeCharacter K` (`χ.shift = 0`),
`logDeriv (unitaryHeckeLFunctionC χ hχ) (1 + I * t) = O((log (|t| + 3)) ^ 2)` as `|t| → ∞`. -/
theorem classical_logDeriv_bound_on_oneLine_unitaryHeckeLFunctionC
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ∃ (T₁ : ℝ) (_ : 2 ≤ T₁) (C : ℝ) (_ : 0 < C),
      ∀ t : ℝ, T₁ ≤ |t| →
        ‖logDeriv (unitaryHeckeLFunctionC χ hχ) ((1 : ℂ) + (t : ℂ) * I)‖ ≤
          C * (Real.log (|t| + 3)) ^ 2 := by
  obtain ⟨c, hc, T₁, hT₁, C, hC, hbd⟩ := classical_logDeriv_bound_unitaryHeckeLFunctionC χ hχ
  refine ⟨T₁, hT₁, C, hC, fun t ht ↦ ?_⟩
  have hlog_pos : 0 < Real.log (|t| + 3) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_abs_add_three t)
  have hs_re : 1 - c / Real.log (|((1 : ℂ) + (t : ℂ) * I).im| + 3) ≤
      ((1 : ℂ) + (t : ℂ) * I).re := by
    simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, sub_self,
      add_zero, add_im, one_im, mul_im, mul_one, zero_add]
    linarith [div_pos hc hlog_pos]
  simpa using hbd ((1 : ℂ) + (t : ℂ) * I) (by simpa using ht) hs_re

end InghamLogDeriv

/-! ### 4. Concrete intended-domain non-vacuity checks over `ℚ` -/

/-- Non-vacuity check: for the trivial unitary Hecke character on `ℚ`, `unitaryHeckeLFunctionC`
specializes to the Riemann zeta function (`dedekindZetaC ℚ`), its zero-free region and `1`-line
logarithmic-derivative bound are inhabited, and its summatory function has asymptotic density
`NumberField.dedekindZeta_residue ℚ > 0`. -/
theorem nonvacuity_rat_trivial_hecke :
    (0 < NumberField.dedekindZeta_residue ℚ) ∧
    (∃ (T₁ : ℝ) (_ : 2 ≤ T₁) (C : ℝ) (_ : 0 < C),
      ∀ t : ℝ, T₁ ≤ |t| →
        ‖logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter ℚ) shift_one)
          ((1 : ℂ) + (t : ℂ) * I)‖ ≤ C * (Real.log (|t| + 3)) ^ 2) :=
  ⟨NumberField.dedekindZeta_residue_pos ℚ,
    classical_logDeriv_bound_on_oneLine_unitaryHeckeLFunctionC (1 : HeckeCharacter ℚ) shift_one⟩

/-- Non-vacuity check on `ℚ` for the nontrivial quadratic Dirichlet character `ZMod.χ₄` mod `4`:
it is nontrivial on `C_ℚ¹`, quadratic (`χ ^ 2 = 1`), its ideal summatory function is `o(x)`, and
its finite Hecke L-function satisfies the classical `1`-line logarithmic-derivative bound. -/
theorem nonvacuity_rat_quadratic_hecke :
    ∃ (χ : HeckeCharacter ℚ) (hχ : χ.shift = 0),
      χ ≠ 1 ∧ χ ^ 2 = 1 ∧
      (¬ ∀ c ∈ IdeleClassGroup.normOne ℚ, χ c = 1) ∧
      ((fun x : ℝ ↦
          TauCeti.idealSummatory ℚ (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction x)
        =o[atTop] fun x : ℝ ↦ x) ∧
      (∃ (T₁ : ℝ) (_ : 2 ≤ T₁) (C : ℝ) (_ : 0 < C),
        ∀ t : ℝ, T₁ ≤ |t| →
          ‖logDeriv (unitaryHeckeLFunctionC χ hχ) ((1 : ℂ) + (t : ℂ) * I)‖ ≤
            C * (Real.log (|t| + 3)) ^ 2) := by
  let ψ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let χ : HeckeCharacter ℚ := ofDirichletCharacter 4 (by norm_num) ψ
  have hχ : χ.shift = 0 := shift_eq_zero_of_isOfFinOrder (isFiniteOrder_ofDirichletCharacter ψ)
  have hψ_ne1 : ψ ≠ 1 := by
    intro h
    have h3 : ψ (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) := congrArg (· 3) h
    have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    have hu : IsUnit (3 : ZMod 4) := by decide
    rw [MulChar.one_apply hu] at h3
    simp only [ψ, MulChar.ringHomComp_apply, hv, map_neg, map_one] at h3
    norm_num at h3
  have hχ_ne1 : χ ≠ 1 := fun h ↦ hψ_ne1 (ofDirichletCharacter_injective (by simpa [χ] using h))
  have hψ_sq : ψ ^ 2 = 1 := by
    ext x
    rw [sq, MulChar.mul_apply, MulChar.one_apply x.isUnit]
    simp only [ψ, MulChar.ringHomComp_apply, ← map_mul]
    have hsq : ∀ u : (ZMod 4)ˣ, ZMod.χ₄ ((u : ZMod 4) * (u : ZMod 4)) = 1 := by decide
    rw [hsq x, map_one]
  have hχ_sq : χ ^ 2 = 1 := by
    dsimp only [χ]; rw [← map_pow, hψ_sq, map_one]
  have hntriv : ¬ ∀ c ∈ IdeleClassGroup.normOne ℚ, χ c = 1 := by
    intro htriv
    obtain ⟨t₀, ht₀, _⟩ := (trivial_on_normOne_iff_existsUnique_normPow hχ).mp htriv
    have h2 : normPow ℚ (I * ((-2 * t₀ : ℝ) : ℂ)) = normPow ℚ (I * ((0 : ℝ) : ℂ)) := by
      rw [ofReal_zero, mul_zero, normPow_zero, ← hχ_sq, ht₀, sq, ← normPow_add]
      congr 1; push_cast; ring
    have ht0 : -2 * t₀ = 0 := normPow_I_mul_injective h2
    have : t₀ = 0 := by linarith
    subst this
    simp only [ofReal_zero, mul_zero, neg_zero, normPow_zero] at ht₀
    exact hχ_ne1 ht₀
  exact ⟨χ, hχ, hχ_ne1, hχ_sq, hntriv, isLittleO_idealSummatory_unitaryHeckeWeight hχ hntriv,
    classical_logDeriv_bound_on_oneLine_unitaryHeckeLFunctionC χ hχ⟩

end HeckeAnalytic
