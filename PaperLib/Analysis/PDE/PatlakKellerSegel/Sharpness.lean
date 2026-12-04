/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PatlakKellerSegel.MildSolution

import TauCeti.Analysis.PDE.HeatKernel.Smoothing

/-!
# Base Cases and Hypothesis-Sharpness Counterexamples for 2D Patlak–Keller–Segel

This module establishes positive base cases, critical-threshold algebra, and
hypothesis-sharpness counterexamples accompanying the two-dimensional parabolic–elliptic
Patlak–Keller–Segel mild-solution theory, Dongyi Wei's $8\pi$ dichotomy, and heat-kernel
monotonicity inequality on `EuclideanSpace ℝ (Fin 2)`, proved under standard Lean axioms.

## Main definitions

No new public definitions; this module operates on `PatlakKellerSegel.planarDriftKernel`,
`PatlakKellerSegel.IsWeaklyContinuousL1On`, `PatlakKellerSegel.IsTwoDPKSMildSolutionOn`,
`PatlakKellerSegel.IsNonnegTwoDPKSMildSolutionOn`, and
`PatlakKellerSegel.IsNonnegTwoDPKSMildSolutionUpTo` from
`PaperLib.Analysis.PDE.PatlakKellerSegel.MildSolution`.

## Main results

* `PaperLib.PatlakKellerSegel.isNonnegTwoDPKSMildSolutionUpTo_zero`: global zero mild solution on
  `[0, ∞)`.
* `PaperLib.PatlakKellerSegel.planarDriftKernel_single_zero`: exact `-(2 * π)⁻¹` normalization
  witness on the first standard unit vector.
* `PaperLib.PatlakKellerSegel.wei_heat_monotonicity_zero_base`: unconditional base case of Wei's
  heat-kernel monotonicity inequality for `n₀ = 0`, `n = 0`.
* `PaperLib.PatlakKellerSegel.wei_threshold_mass_lt_self_iff`,
  `PaperLib.PatlakKellerSegel.wei_threshold_mass_eight_pi`: algebraic sharpness of the critical
  mass threshold `8 * π`.
* `PaperLib.PatlakKellerSegel.not_isTwoDPKSMildSolutionOn_const_one`: non-integrable constant data
  fails mild-solution existence.
* `PaperLib.PatlakKellerSegel.not_isWeaklyContinuousL1On_jump`: jump at `t = 0` violates weak-`L¹`
  continuity.
* `PaperLib.PatlakKellerSegel.not_isNonnegTwoDPKSMildSolutionOn_neg_heatKernel`: negative initial
  data fails `IsNonnegTwoDPKSMildSolutionOn`.
* `PaperLib.PatlakKellerSegel.wei_heat_monotonicity_linear_heat_fails`: linear heat flow
  `u(t) = heatKernel (1 + t)` preserves mass, nonnegativity, and weak-`L¹` continuity yet violates
  Wei's monotonicity inequality at `(s, t, z) = (10, 1, 0)`, showing the necessity of the nonlinear
  Patlak–Keller–Segel Duhamel structure.

## References

* Dongyi Wei, *Global well-posedness and blow-up for the 2-D Patlak–Keller–Segel equation*,
  *J. Funct. Anal.* **274** (2018), no. 2, 388–401, DOI: `10.1016/j.jfa.2017.10.019`.
* Adrien Blanchet, Eric A. Carlen, and José A. Carrillo, *Functional inequalities, thick tails and
  asymptotics for the critical mass Patlak–Keller–Segel model*, *J. Funct. Anal.* **262** (2012),
  no. 5, 2142–2230, DOI: `10.1016/j.jfa.2011.12.012`.
* Lawrence C. Evans, *Partial Differential Equations*, Graduate Studies in Mathematics, vol. 19,
  Amer. Math. Soc., 2010, DOI: `10.1090/gsm/019`.
-/

public section

noncomputable section

namespace PaperLib.PatlakKellerSegel

open Filter _root_.MeasureTheory Module _root_.PatlakKellerSegel Real Set Topology TauCeti
open scoped Convolution ENNReal

/-- Positive base case: the zero trajectory is a global nonnegative mild solution on `[0, ∞)`. -/
theorem isNonnegTwoDPKSMildSolutionUpTo_zero :
    IsNonnegTwoDPKSMildSolutionUpTo 0 ⊤ 0 :=
  ⟨by simp, fun _ hT _ ↦ isNonnegTwoDPKSMildSolutionOn_zero hT⟩

/-- Normalization witness: on the first standard unit vector, `planarDriftKernel` evaluates to
`-(2 * π)⁻¹ • EuclideanSpace.single 0 1`. -/
theorem planarDriftKernel_single_zero :
    planarDriftKernel (EuclideanSpace.single 0 (1 : ℝ)) =
      (-(2 * π)⁻¹) • EuclideanSpace.single 0 (1 : ℝ) := by
  have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [PiLp.norm_single]
  rw [planarDriftKernel_def, hnorm]
  norm_num

/-- Unconditional base case of Wei's heat-kernel monotonicity inequality for `n₀ = 0`, `n = 0`:
differentiability and `0 ≤ 0` hold for every `s t : ℝ` and `z : EuclideanSpace ℝ (Fin 2)`. -/
theorem wei_heat_monotonicity_zero_base (s t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ
      (fun τ ↦ (heatKernel (s - τ) ⋆ ((0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) τ)) z) t ∧
    (3 * (∫ x : EuclideanSpace ℝ (Fin 2), (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x) /
        (8 * π * (s - t))) *
        (heatKernel (s - t) ⋆ ((0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) t)) z -
      (∫ x : EuclideanSpace ℝ (Fin 2), (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x) ^ 2 /
        (16 * π ^ 2 * (s - t) ^ 2) ≤
      deriv
        (fun τ ↦ (heatKernel (s - τ) ⋆ ((0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) τ)) z) t := by
  have hzero :
      (fun τ : ℝ ↦
        (heatKernel (s - τ) ⋆ ((0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) τ)) z) = 0 := by
    ext τ
    simp
  rw [hzero]
  refine ⟨differentiableAt_const (0 : ℝ), ?_⟩
  simp

/-- Critical-mass threshold algebra: for `M > 8 * π / 3`, `2 * M ^ 2 / (3 * M - 8 * π) < M`
if and only if `M > 8 * π`. -/
theorem wei_threshold_mass_lt_self_iff {M : ℝ} (hM : 8 * π / 3 < M) :
    2 * M ^ 2 / (3 * M - 8 * π) < M ↔ 8 * π < M := by
  have hden : 0 < 3 * M - 8 * π := by linarith
  have hMpos : 0 < M := lt_trans (by positivity) hM
  rw [div_lt_iff₀ hden]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Sharpness equality at the critical mass `8 * π`:
`2 * (8 * π) ^ 2 / (3 * (8 * π) - 8 * π) = 8 * π`. -/
theorem wei_threshold_mass_eight_pi :
    2 * (8 * π) ^ 2 / (3 * (8 * π) - 8 * π) = 8 * π := by
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- Sharpness counterexample: the constant datum `n₀ = 1` on `ℝ²` is not integrable, hence admits
no mild solution `IsTwoDPKSMildSolutionOn` on any positive interval `[0, T)`. -/
theorem not_isTwoDPKSMildSolutionOn_const_one {T : ℝ}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} :
    ¬ IsTwoDPKSMildSolutionOn (fun _ ↦ 1) T n := by
  intro h
  have hint : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) := h.integrable_initial
  rw [integrable_const_iff] at hint
  rcases hint with h10 | hvol
  · norm_num at h10
  · have hlt : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
      hvol.measure_univ_lt_top
    rw [measure_univ_of_isAddLeftInvariant] at hlt
    exact lt_irrefl ⊤ hlt

/-- Sharpness counterexample: dropping weak-`L¹` continuity at `t = 0` gives a nonnegative family
in `L¹ ∩ L^{4/3}` that fails `IsWeaklyContinuousL1On 1`. -/
theorem not_isWeaklyContinuousL1On_jump :
    ¬ IsWeaklyContinuousL1On 1
      (fun t : ℝ ↦ if t = 0 then (0 : EuclideanSpace ℝ (Fin 2) → ℝ) else heatKernel 1) := by
  intro h
  let n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦ if t = 0 then 0 else heatKernel 1
  have hcont : ContinuousWithinAt
      (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2), n t x) (Set.Ico 0 1) 0 :=
    h.continuousOn_integral 0 ⟨le_rfl, zero_lt_one⟩
  have hnhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝[Set.Ico 0 1] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact nhdsWithin_mono 0 Ioo_subset_Ico_self
  have htend : Tendsto
      (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2), n t x) (𝓝[>] 0) (𝓝 0) := by
    simpa [n] using hcont.tendsto.mono_left hnhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∫ x : EuclideanSpace ℝ (Fin 2), n t x) = 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ne_of_gt ht
    simp only [n, hne, ↓reduceIte]
    exact integral_heatKernel one_pos
  have h10 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ hh ↦ hh.symm)) htend
  norm_num at h10

/-- Sharpness counterexample: without nonnegativity, the reflected heat trajectory
`n t = -heatKernel (1 + t)` fails `IsNonnegTwoDPKSMildSolutionOn (-heatKernel 1) 1 n`. -/
theorem not_isNonnegTwoDPKSMildSolutionOn_neg_heatKernel :
    ¬ IsNonnegTwoDPKSMildSolutionOn (fun x ↦ -heatKernel 1 x) 1
      (fun t x ↦ -heatKernel (1 + t) x) := by
  intro h
  have hnn : 0 ≤ᵐ[volume] fun x : EuclideanSpace ℝ (Fin 2) ↦ -heatKernel 1 x := h.nonneg_initial
  have hle : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin 2), -heatKernel 1 x := integral_nonneg_of_ae hnn
  rw [integral_neg, integral_heatKernel one_pos] at hle
  linarith

private lemma isWeaklyContinuousL1On_heatKernel_add {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT : 0 < T) :
    IsWeaklyContinuousL1On T (fun t ↦ heatKernel (t₀ + t)) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have ht₀T : 0 < t₀ + T := by linarith
  refine ⟨fun t ht ↦ integrable_heatKernel (by linarith [ht.1]), fun φ hφ ↦ ?_⟩
  -- Step 1: Bound `|φ|` a.e. by its essential supremum `Cφ`.
  let Cφ : ℝ := (eLpNormEssSup φ volume).toReal
  have hφ_bdd : ∀ᵐ x ∂volume, ‖φ x‖ ≤ Cφ := by
    have hne : eLpNormEssSup φ volume ≠ ⊤ := by
      rw [← eLpNorm_exponent_top hφ.aestronglyMeasurable]
      exact hφ.eLpNorm_ne_top
    filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := volume)] with x hx
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hne hx
  -- Step 2: Construct an integrable Gaussian dominating majorant on `[0, T)`.
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (4 * π * t₀)⁻¹ * exp (-‖x‖ ^ 2 / (4 * (t₀ + T))) * Cφ
  have hbound_int : Integrable bound := by
    have hK := integrable_heatKernel (E := EuclideanSpace ℝ (Fin 2)) ht₀T
    have hKeq : bound = fun x ↦ ((t₀ + T) / t₀ * Cφ) * heatKernel (t₀ + T) x := by
      ext x
      dsimp only [bound]
      rw [heatKernel_apply, hdim]
      have hpow : (4 * π * (t₀ + T)) ^ (-((2 : ℕ) : ℝ) / 2) = (4 * π * (t₀ + T))⁻¹ := by
        norm_num [rpow_neg_one]
      rw [hpow]
      have hpi : π ≠ 0 := pi_ne_zero
      have ht₀_ne : t₀ ≠ 0 := ht₀.ne'
      have ht₀T_ne : t₀ + T ≠ 0 := ht₀T.ne'
      field_simp
    rw [hKeq]
    exact hK.const_mul _
  -- Step 3: Apply dominated convergence on `[0, T)`.
  refine continuousOn_of_dominated ?_ ?_ hbound_int ?_
  · intro t _
    exact ((contDiff_heatKernel (E := EuclideanSpace ℝ (Fin 2)) (k := ⊤)
      (t₀ + t)).continuous.aestronglyMeasurable).mul hφ.aestronglyMeasurable
  · intro t ht
    have ht_pos : 0 < t₀ + t := by linarith [ht.1]
    have ht_le : t₀ + t ≤ t₀ + T := by linarith [ht.2]
    filter_upwards [hφ_bdd] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hKx : |heatKernel (t₀ + t) x| ≤
        (4 * π * t₀)⁻¹ * exp (-‖x‖ ^ 2 / (4 * (t₀ + T))) := by
      rw [abs_of_pos (heatKernel_pos ht_pos x), heatKernel_apply, hdim]
      have hpow : (4 * π * (t₀ + t)) ^ (-((2 : ℕ) : ℝ) / 2) = (4 * π * (t₀ + t))⁻¹ := by
        norm_num [rpow_neg_one]
      rw [hpow]
      refine mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
      · exact inv_anti₀ (by positivity) (by nlinarith [pi_pos, ht.1])
      · rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    exact mul_le_mul hKx (by simpa using hx) (abs_nonneg _) (by positivity)
  · filter_upwards with x
    refine ContinuousOn.mul ?_ continuousOn_const
    have hadd : ContinuousOn (fun t : ℝ ↦ t₀ + t) (Set.Ico 0 T) :=
      (continuous_const.add continuous_id).continuousOn
    have h4π : ContinuousOn (fun t : ℝ ↦ (4 * π * (t₀ + t))⁻¹) (Set.Ico 0 T) :=
      ContinuousOn.inv₀ (continuousOn_const.mul hadd) fun t ht ↦ by
        have ht_pos : 0 < t₀ + t := by linarith [ht.1]
        positivity
    have hexp : ContinuousOn (fun t : ℝ ↦ exp (-‖x‖ ^ 2 / (4 * (t₀ + t)))) (Set.Ico 0 T) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.div (continuousOn_const.mul hadd)
        fun t ht ↦ by
          have ht_pos : 0 < t₀ + t := by linarith [ht.1]
          positivity)
    refine (h4π.mul hexp).congr fun t _ ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [heatKernel_apply, hdim]
    norm_num [rpow_neg_one]

/-- **Sharpness counterexample for Wei's monotonicity inequality**: removing the nonlinear
Patlak–Keller–Segel Duhamel equation breaks Wei's differential heat-kernel monotonicity inequality.
The linear heat trajectory `u(t) = heatKernel (1 + t)` is nonnegative, mass-preserving
(`∫ u(t) = 1`), and weakly continuous in `L¹` on `[0, 10)`, yet at `(s, t, z) = (10, 1, 0)` its
`t`-derivative (`0`) is strictly smaller than the lower-bound expression in Wei's monotonicity
inequality. -/
theorem wei_heat_monotonicity_linear_heat_fails :
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦ heatKernel (1 + t)
    IsWeaklyContinuousL1On 10 u ∧
    (∀ t ∈ Set.Ico 0 10, 0 ≤ᵐ[volume] u t ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), u t x = ∫ x : EuclideanSpace ℝ (Fin 2), u 0 x) ∧
    deriv (fun τ ↦ (heatKernel (10 - τ) ⋆ u τ) 0) 1 <
      (3 * (∫ x : EuclideanSpace ℝ (Fin 2), u 0 x) / (8 * π * (10 - 1))) *
          (heatKernel (10 - 1) ⋆ u 1) 0 -
        (∫ x : EuclideanSpace ℝ (Fin 2), u 0 x) ^ 2 / (16 * π ^ 2 * (10 - 1) ^ 2) := by
  intro u
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hwc : IsWeaklyContinuousL1On 10 u :=
    isWeaklyContinuousL1On_heatKernel_add one_pos (by norm_num)
  have hmass : ∀ t ∈ Set.Ico (0 : ℝ) 10, 0 ≤ᵐ[volume] u t ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), u t x = ∫ x : EuclideanSpace ℝ (Fin 2), u 0 x := by
    intro t ht
    refine ⟨ae_of_all _ fun x ↦ (heatKernel_pos (by linarith [ht.1]) x).le, ?_⟩
    dsimp only [u]
    rw [integral_heatKernel (by linarith [ht.1]), add_zero, integral_heatKernel one_pos]
  have hev : (fun τ : ℝ ↦ (heatKernel (10 - τ) ⋆ u τ) (0 : EuclideanSpace ℝ (Fin 2))) =ᶠ[𝓝 1]
      fun _ ↦ heatKernel 11 (0 : EuclideanSpace ℝ (Fin 2)) := by
    have hmem : Set.Ioo (-1 : ℝ) 10 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with τ hτ
    have h1 : 0 < 10 - τ := by linarith [hτ.2]
    have h2 : 0 < 1 + τ := by linarith [hτ.1]
    dsimp only [u]
    rw [heatKernel_convolution_heatKernel h1 h2, show (10 - τ) + (1 + τ) = 11 by ring]
  have hderiv : deriv (fun τ ↦ (heatKernel (10 - τ) ⋆ u τ) 0) 1 = 0 := by
    rw [hev.deriv_eq, deriv_const]
  have hu0 : ∫ x : EuclideanSpace ℝ (Fin 2), u 0 x = 1 := by
    dsimp only [u]
    rw [add_zero, integral_heatKernel one_pos]
  have hval : (heatKernel (10 - 1) ⋆ u 1) (0 : EuclideanSpace ℝ (Fin 2)) = (44 * π)⁻¹ := by
    dsimp only [u]
    rw [heatKernel_convolution_heatKernel (by norm_num) (by norm_num),
      show (10 - 1 : ℝ) + (1 + 1) = 11 by norm_num, heatKernel_apply, hdim,
      show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one]
    simp only [norm_zero, zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one]
    ring
  refine ⟨hwc, hmass, ?_⟩
  rw [hderiv, hu0, hval]
  have hsimp :
      (3 * 1 / (8 * π * (10 - 1))) * (44 * π)⁻¹ - 1 ^ 2 / (16 * π ^ 2 * (10 - 1) ^ 2) =
        (5 / 28512 : ℝ) * π⁻¹ ^ 2 := by
    field_simp
    ring
  rw [hsimp]
  positivity

end PaperLib.PatlakKellerSegel

end
