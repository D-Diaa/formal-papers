/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Brezis–Merle Exponential Integrability for Logarithmic Potentials

This module proves the Brezis–Merle exponential integrability inequality for subcritical
logarithmic potentials on measurable subsets of the complex plane: if `ρ ≥ 0` on `Ω` with
`M = ∫ η in Ω, ρ η`, `q > 0` satisfies `q * M < 2`, and `‖y - η‖ ≤ C₀` on `Ω' × Ω`, then
`exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η)` is integrable on `Ω'` with integral at most
`2 * π * C₀ ^ 2 / (2 - q * M)` (when `M > 0`, or when `Ω` is nonempty / `Ω'` lies in a disk
of radius `C₀`, and `max (volume.real Ω') (2 * π * C₀ ^ 2 / (2 - q * M))` whenever
`volume Ω' < ⊤`). It also provides a critical-mass sharpness counterexample (`q * M = 2`) where
the exponential potential fails to be integrable.

## Main declarations

* `PaperLib.PDE.PlanarPoisson.integral_exp_mul_setIntegral_log_div_norm_le`: Brezis–Merle
  exponential integrability for `M > 0`.
* `PaperLib.PDE.PlanarPoisson.integral_exp_mul_setIntegral_log_div_norm_le_of_subset_closedBall`:
  same bound for all `M ≥ 0` with `q * M < 2` when `Ω.Nonempty` (or `Ω' ⊆ closedBall c C₀`).
* `PaperLib.PDE.PlanarPoisson.integral_exp_mul_setIntegral_log_div_norm_le_max`: bound by
  `max (volume.real Ω') (2 * π * C₀ ^ 2 / (2 - q * M))` when `volume Ω' < ⊤`.
* `PaperLib.PDE.PlanarPoisson.not_integrableOn_exp_critical_log_potential`: critical-mass
  sharpness witness at `q * M = 2` on `ball 0 1`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Real

namespace PaperLib.PDE.PlanarPoisson

private lemma lintegral_enorm_sub_rpow_neg_ball_le {s : ℝ} (hs : s < 2) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (η : ℂ) :
    ∫⁻ y in ball η C₀, ENNReal.ofReal (C₀ / ‖y - η‖) ^ s ≤
      ENNReal.ofReal (2 * π * C₀ ^ 2 / (2 - s)) := by
  have hint_ball :
      ∫ y in ball η C₀, ‖η - y‖ ^ (-s) = 2 * π * (C₀ ^ (2 - s) / (2 - s)) := by
    have h := TauCeti.integral_norm_sub_rpow_ball (E := ℂ) (mu := volume)
      (s := -s) (by simp [Complex.finrank_real_complex]; linarith) hC₀.le η
    rw [Complex.finrank_real_complex, measureReal_def, Complex.volume_ball] at h
    simpa [← sub_eq_add_neg] using h
  have hint_pos : IntegrableOn (fun y : ℂ ↦ C₀ ^ s * ‖η - y‖ ^ (-s)) (ball η C₀) :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume)
      (s := -s) (by simp [Complex.finrank_real_complex]; linarith) η).const_mul _
  have heval : ∫ y in ball η C₀, C₀ ^ s * ‖η - y‖ ^ (-s) = 2 * π * C₀ ^ 2 / (2 - s) := by
    rw [integral_const_mul, hint_ball]
    have h2 : (C₀ : ℝ) ^ s * C₀ ^ (2 - s) = C₀ ^ 2 := by
      rw [← Real.rpow_add hC₀, add_sub_cancel, Real.rpow_two]
    calc C₀ ^ s * (2 * π * (C₀ ^ (2 - s) / (2 - s)))
        = 2 * π * (C₀ ^ s * C₀ ^ (2 - s)) / (2 - s) := by ring
      _ = 2 * π * C₀ ^ 2 / (2 - s) := by rw [h2]
  rw [← heval, ofReal_integral_eq_lintegral_ofReal hint_pos
    (ae_of_all _ fun y ↦
      mul_nonneg (Real.rpow_nonneg hC₀.le _) (Real.rpow_nonneg (norm_nonneg _) _))]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton η))] with y hy
  have hy_ne : y ≠ η := by simpa using hy
  have hy_pos : 0 < ‖y - η‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
  have hny_pos : 0 < ‖η - y‖ := by simpa [norm_sub_rev] using hy_pos
  have hdiv_pos : 0 < C₀ / ‖η - y‖ := div_pos hC₀ hny_pos
  rw [norm_sub_rev, ENNReal.ofReal_rpow_of_pos hdiv_pos, Real.div_rpow hC₀.le hny_pos.le,
    Real.rpow_neg hny_pos.le, ← div_eq_mul_inv, div_eq_mul_inv (C₀ ^ s)]

/-- **Brezis–Merle exponential integrability** for subcritical logarithmic potentials (`M > 0`).
If `ρ ≥ 0` on `Ω` is integrable on `Ω` with `M = ∫ η in Ω, ρ η > 0`, `q > 0` satisfies
`q * M < 2`, and `‖y - η‖ ≤ C₀` on `Ω' × Ω` with `C₀ > 0`, then
`y ↦ exp (q * ∫ η in Ω, log (C₀ / ‖y - η‖) * ρ η)` is integrable on `Ω'` with integral at most
`2 * π * C₀ ^ 2 / (2 - q * M)`. -/
theorem integral_exp_mul_setIntegral_log_div_norm_le
    {Ω Ω' : Set ℂ} (hΩ : MeasurableSet Ω) (hΩ' : MeasurableSet Ω')
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hbd : ∀ y ∈ Ω', ∀ η ∈ Ω, ‖y - η‖ ≤ C₀)
    {ρ : ℂ → ℝ} (hρ_int : IntegrableOn ρ Ω) (hρ_nonneg : ∀ η ∈ Ω, 0 ≤ ρ η)
    {q : ℝ} (hq : 0 < q) (hM_pos : 0 < ∫ η in Ω, ρ η)
    (hqM : q * ∫ η in Ω, ρ η < 2) :
    IntegrableOn (fun y : ℂ ↦ Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η)) Ω' ∧
      ∫ y in Ω', Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η) ≤
        2 * π * C₀ ^ 2 / (2 - q * ∫ η in Ω, ρ η) := by
  set M : ℝ := ∫ η in Ω, ρ η
  let ρ' : ℂ → ℝ := hρ_int.aestronglyMeasurable.mk ρ
  have hρ'_meas : Measurable ρ' := hρ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hρ_ae : ρ =ᵐ[volume.restrict Ω] ρ' := hρ_int.aestronglyMeasurable.ae_eq_mk
  have hρ'_int : IntegrableOn ρ' Ω := hρ_int.congr_fun_ae hρ_ae
  have hM_eq : ∫ η in Ω, ρ' η = M := integral_congr_ae hρ_ae.symm
  have hpot_eq : ∀ y : ℂ, (∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η) =
      ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ' η := fun y ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hρ_ae] with η hη
    rw [hη]
  simp_rw [hpot_eq]
  have hρ'_nonneg_ae : ∀ᵐ η ∂(volume.restrict Ω), 0 ≤ ρ' η := by
    filter_upwards [ae_restrict_mem hΩ, hρ_ae] with η hη heq
    rw [← heq]
    exact hρ_nonneg η hη
  let ν : Measure ℂ := (volume.restrict Ω).withDensity (fun η ↦ ENNReal.ofReal (M⁻¹ * ρ' η))
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : IntegrableOn (fun η ↦ M⁻¹ * ρ' η) Ω := hρ'_int.const_mul M⁻¹
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · rw [integral_const_mul, hM_eq, inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]
    · filter_upwards [hρ'_nonneg_ae] with η hη
      exact mul_nonneg (inv_nonneg.mpr hM_pos.le) hη
  have hν_ae : ∀ᵐ η ∂ν, η ∈ Ω ∧ 0 ≤ ρ' η := by
    rw [ae_iff, withDensity_apply' _ {η | ¬ (η ∈ Ω ∧ 0 ≤ ρ' η)}]
    have hnull : (volume.restrict Ω) {η | ¬ (η ∈ Ω ∧ 0 ≤ ρ' η)} = 0 := by
      rw [← ae_iff]
      filter_upwards [ae_restrict_mem hΩ, hρ'_nonneg_ae] with η hη1 hη2
      exact ⟨hη1, hη2⟩
    exact setLIntegral_measure_zero _ _ hnull
  have hν_ne : ∀ y : ℂ, ∀ᵐ η ∂ν, η ≠ y := by
    intro y
    rw [ae_iff, withDensity_apply' _ {η | ¬ η ≠ y}]
    have hnull : (volume.restrict Ω) {η | ¬ η ≠ y} ≤ volume ({y} : Set ℂ) := by
      simp
    have h0 : (volume.restrict Ω) {η | ¬ η ≠ y} = 0 :=
      le_antisymm (hnull.trans_eq (measure_singleton y)) bot_le
    exact setLIntegral_measure_zero _ _ h0
  let K : ℂ → ℂ → ℝ≥0∞ := fun y η ↦ ENNReal.ofReal (C₀ / ‖y - η‖) ^ (q * M)
  have hK_meas : Measurable (Function.uncurry K) := by
    refine Measurable.pow_const ?_ _
    exact (measurable_const.div
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable).ennreal_ofReal
  have htonelli :
      (∫⁻ y in Ω', ∫⁻ η, K y η ∂ν) = ∫⁻ η, ∫⁻ y in Ω', K y η ∂volume ∂ν :=
    lintegral_lintegral_swap hK_meas.aemeasurable
  have hinner_bound : ∀ η ∈ Ω,
      ∫⁻ y in Ω', K y η ≤ ENNReal.ofReal (2 * π * C₀ ^ 2 / (2 - q * M)) := by
    intro η hη
    have hsub : Ω' ⊆ closedBall η C₀ := fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact hbd y hy η hη
    calc ∫⁻ y in Ω', K y η
        ≤ ∫⁻ y in closedBall η C₀, K y η := lintegral_mono_set hsub
      _ = ∫⁻ y in ball η C₀, K y η := by
          rw [Measure.restrict_congr_set ((volume : Measure ℂ).addHaar_closedBall_ae_eq_ball η C₀)]
      _ ≤ ENNReal.ofReal (2 * π * C₀ ^ 2 / (2 - q * M)) :=
          lintegral_enorm_sub_rpow_neg_ball_le hqM hC₀ η
  have houter_bound :
      (∫⁻ y in Ω', ∫⁻ η, K y η ∂ν) ≤ ENNReal.ofReal (2 * π * C₀ ^ 2 / (2 - q * M)) := by
    rw [htonelli]
    calc ∫⁻ η, ∫⁻ y in Ω', K y η ∂volume ∂ν
        ≤ ∫⁻ _ : ℂ, ENNReal.ofReal (2 * π * C₀ ^ 2 / (2 - q * M)) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hν_ae] with η hη
          exact hinner_bound η hη.1
      _ = ENNReal.ofReal (2 * π * C₀ ^ 2 / (2 - q * M)) := by
          rw [lintegral_const, measure_univ, mul_one]
  have h_ae_finite : ∀ᵐ y ∂(volume.restrict Ω'), ∫⁻ η, K y η ∂ν < ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_right' hK_meas)
      (houter_bound.trans_lt ENNReal.ofReal_lt_top).ne
  have hqM_pos : 0 < q * M := mul_pos hq hM_pos
  have h_ae_jensen : ∀ᵐ y ∂(volume.restrict Ω'),
      ENNReal.ofReal (Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ' η)) ≤
        ∫⁻ η, K y η ∂ν := by
    filter_upwards [ae_restrict_mem hΩ', h_ae_finite] with y hy hfin
    have hlog_int_ν : Integrable (fun η ↦ Real.log (C₀ / ‖y - η‖)) ν := by
      have hm : AEStronglyMeasurable (fun η ↦ Real.log (C₀ / ‖y - η‖)) ν :=
        (by fun_prop : Measurable _).aestronglyMeasurable
      refine ⟨hm, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hdom : ∀ᵐ η ∂ν, ‖Real.log (C₀ / ‖y - η‖)‖ₑ ≤
          ENNReal.ofReal (q * M)⁻¹ * K y η := by
        filter_upwards [hν_ae, hν_ne y] with η hη hne
        have hy_pos : 0 < ‖y - η‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
        have hlog0 : 0 ≤ Real.log (C₀ / ‖y - η‖) :=
          Real.log_nonneg ((one_le_div hy_pos).mpr (hbd y hy η hη.1))
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hlog0]
        dsimp only [K]
        rw [ENNReal.ofReal_rpow_of_pos (div_pos hC₀ hy_pos),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hqM_pos.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (q * M) * Real.log (C₀ / ‖y - η‖) + 1 ≤
            Real.exp ((q * M) * Real.log (C₀ / ‖y - η‖)) :=
          Real.add_one_le_exp _
        have h2 : (q * M) * Real.log (C₀ / ‖y - η‖) ≤
            (C₀ / ‖y - η‖) ^ (q * M) := by
          rw [mul_comm (q * M), Real.exp_mul, Real.exp_log (div_pos hC₀ hy_pos)] at h1
          linarith
        rw [inv_mul_eq_div, le_div_iff₀' hqM_pos]
        exact h2
      calc ∫⁻ η, ‖Real.log (C₀ / ‖y - η‖)‖ₑ ∂ν
          ≤ ∫⁻ η, ENNReal.ofReal (q * M)⁻¹ * K y η ∂ν := lintegral_mono_ae hdom
        _ = ENNReal.ofReal (q * M)⁻¹ * ∫⁻ η, K y η ∂ν :=
            lintegral_const_mul _ (Measurable.pow_const (by fun_prop) _)
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    have hexp_int_ν : Integrable (fun η ↦ Real.exp (q * M * Real.log (C₀ / ‖y - η‖))) ν := by
      have hm : AEStronglyMeasurable (fun η ↦ Real.exp (q * M * Real.log (C₀ / ‖y - η‖))) ν :=
        (by fun_prop : Measurable _).aestronglyMeasurable
      refine ⟨hm, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun η ↦ ‖Real.exp (q * M * Real.log (C₀ / ‖y - η‖))‖ₑ) =ᵐ[ν]
          fun η ↦ K y η := by
        filter_upwards [hν_ne y] with η hne
        have hy_pos : 0 < ‖y - η‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
        dsimp only [K]
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _), mul_comm (q * M),
          Real.exp_mul, Real.exp_log (div_pos hC₀ hy_pos),
          ENNReal.ofReal_rpow_of_pos (div_pos hC₀ hy_pos)]
      rwa [lintegral_congr_ae heq]
    have hjensen : Real.exp (q * M * ∫ η, Real.log (C₀ / ‖y - η‖) ∂ν) ≤
        ∫ η, Real.exp (q * M * Real.log (C₀ / ‖y - η‖)) ∂ν := by
      have hconv : ConvexOn ℝ univ (fun t : ℝ ↦ Real.exp (q * M * t)) :=
        (convexOn_exp.comp_affineMap ((LinearMap.mul ℝ ℝ (q * M)).toAffineMap)).subset
          (subset_univ _) convex_univ
      exact hconv.map_integral_le
        (Continuous.continuousOn (by fun_prop))
        isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hlog_int_ν hexp_int_ν
    have hint_eq : q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ' η =
        q * M * ∫ η, Real.log (C₀ / ‖y - η‖) ∂ν := by
      have h4 : ∫ η, Real.log (C₀ / ‖y - η‖) ∂ν =
          M⁻¹ * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ' η := by
        rw [integral_withDensity_eq_integral_toReal_smul
          (f := fun η ↦ ENNReal.ofReal (M⁻¹ * ρ' η))
          ((measurable_const.mul hρ'_meas).ennreal_ofReal)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hρ'_nonneg_ae] with η hη
        rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hM_pos.le) hη), smul_eq_mul]
        ring
      rw [h4]
      field_simp [hM_pos.ne']
    have hrhs_eq : ENNReal.ofReal (∫ η, Real.exp (q * M * Real.log (C₀ / ‖y - η‖)) ∂ν) =
        ∫⁻ η, K y η ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal hexp_int_ν (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      refine lintegral_congr_ae ?_
      filter_upwards [hν_ne y] with η hne
      have hy_pos : 0 < ‖y - η‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
      dsimp only [K]
      rw [mul_comm (q * M), Real.exp_mul, Real.exp_log (div_pos hC₀ hy_pos),
        ENNReal.ofReal_rpow_of_pos (div_pos hC₀ hy_pos)]
    rw [hint_eq, ← hrhs_eq]
    exact ENNReal.ofReal_le_ofReal hjensen
  have h_meas_lhs :
      Measurable (fun y : ℂ ↦ Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ' η)) := by
    refine Measurable.exp (Measurable.const_mul ?_ q)
    have hjoint : StronglyMeasurable
        (Function.uncurry fun y η : ℂ ↦ Real.log (C₀ / ‖y - η‖) * ρ' η) :=
      (((measurable_const.div (continuous_norm.comp
        (continuous_fst.sub continuous_snd)).measurable).log).mul
        (hρ'_meas.comp measurable_snd)).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_right' hjoint).measurable
  have hlint_lhs :
      (∫⁻ y in Ω', ENNReal.ofReal (Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ' η))) ≤
        ENNReal.ofReal (2 * π * C₀ ^ 2 / (2 - q * M)) := by
    calc ∫⁻ y in Ω', ENNReal.ofReal (Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ' η))
        ≤ ∫⁻ y in Ω', ∫⁻ η, K y η ∂ν := lintegral_mono_ae h_ae_jensen
      _ ≤ ENNReal.ofReal (2 * π * C₀ ^ 2 / (2 - q * M)) := houter_bound
  have hint_lhs :
      IntegrableOn (fun y : ℂ ↦ Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ' η)) Ω' := by
    refine ⟨h_meas_lhs.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun y : ℂ ↦ ‖Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ' η)‖ₑ) =
        fun y ↦ ENNReal.ofReal (Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ' η)) := by
      ext y
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [heq]
    exact hlint_lhs.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_lhs, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact hlint_lhs

private lemma integral_exp_mul_setIntegral_log_div_norm_eq_volume_real_of_mass_zero
    {Ω Ω' : Set ℂ} (hΩ : MeasurableSet Ω) {C₀ : ℝ} {ρ : ℂ → ℝ} (hρ_int : IntegrableOn ρ Ω)
    (hρ_nonneg : ∀ η ∈ Ω, 0 ≤ ρ η) (hM0 : ∫ η in Ω, ρ η = 0) {q : ℝ}
    (hΩ' : volume Ω' ≠ ⊤) :
    IntegrableOn (fun y : ℂ ↦ Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η)) Ω' ∧
      ∫ y in Ω', Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η) = volume.real Ω' := by
  have hρ_zero : ρ =ᵐ[volume.restrict Ω] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hρ_int).mp hM0
    filter_upwards [ae_restrict_mem hΩ] with η hη
    exact hρ_nonneg η hη
  have hpot0 : ∀ y : ℂ, ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η = 0 := fun y ↦ by
    have hmul0 : (fun η ↦ Real.log (C₀ / ‖y - η‖) * ρ η) =ᵐ[volume.restrict Ω] 0 := by
      filter_upwards [hρ_zero] with η hη
      simp only [Pi.zero_apply] at hη ⊢
      rw [hη, mul_zero]
    rw [integral_congr_ae hmul0]
    simp
  have heq : (fun y : ℂ ↦ Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η)) =
      fun _ ↦ (1 : ℝ) := by
    ext y
    rw [hpot0 y, mul_zero, Real.exp_zero]
  rw [heq]
  refine ⟨integrableOn_const hΩ', ?_⟩
  simp

/-- **Brezis–Merle exponential integrability** when `volume Ω' < ⊤` and `M ≥ 0`:
the integral is bounded by `max (volume.real Ω') (2 * π * C₀ ^ 2 / (2 - q * M))`. -/
theorem integral_exp_mul_setIntegral_log_div_norm_le_max
    {Ω Ω' : Set ℂ} (hΩ : MeasurableSet Ω) (hΩ' : MeasurableSet Ω') (hΩ'_fin : volume Ω' ≠ ⊤)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hbd : ∀ y ∈ Ω', ∀ η ∈ Ω, ‖y - η‖ ≤ C₀)
    {ρ : ℂ → ℝ} (hρ_int : IntegrableOn ρ Ω) (hρ_nonneg : ∀ η ∈ Ω, 0 ≤ ρ η)
    {q : ℝ} (hq : 0 < q) (hqM : q * ∫ η in Ω, ρ η < 2) :
    IntegrableOn (fun y : ℂ ↦ Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η)) Ω' ∧
      ∫ y in Ω', Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η) ≤
        max (volume.real Ω') (2 * π * C₀ ^ 2 / (2 - q * ∫ η in Ω, ρ η)) := by
  have hM_nonneg : 0 ≤ ∫ η in Ω, ρ η := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem hΩ] with η hη
    exact hρ_nonneg η hη
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · obtain ⟨hint, heq⟩ := integral_exp_mul_setIntegral_log_div_norm_eq_volume_real_of_mass_zero
      hΩ hρ_int hρ_nonneg hM0.symm hΩ'_fin
    exact ⟨hint, heq.le.trans (le_max_left _ _)⟩
  · obtain ⟨hint, hle⟩ := integral_exp_mul_setIntegral_log_div_norm_le hΩ hΩ' hC₀ hbd
      hρ_int hρ_nonneg hq hM_pos hqM
    exact ⟨hint, hle.trans (le_max_right _ _)⟩

/-- **Brezis–Merle exponential integrability** when `Ω.Nonempty` (or `Ω' ⊆ closedBall c C₀`):
for all `M ≥ 0` with `q * M < 2`, the integral is bounded by `2 * π * C₀ ^ 2 / (2 - q * M)`. -/
theorem integral_exp_mul_setIntegral_log_div_norm_le_of_subset_closedBall
    {Ω Ω' : Set ℂ} (hΩ : MeasurableSet Ω) (hΩ' : MeasurableSet Ω')
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hbd : ∀ y ∈ Ω', ∀ η ∈ Ω, ‖y - η‖ ≤ C₀)
    (hcover : Ω.Nonempty ∨ ∃ c : ℂ, Ω' ⊆ closedBall c C₀)
    {ρ : ℂ → ℝ} (hρ_int : IntegrableOn ρ Ω) (hρ_nonneg : ∀ η ∈ Ω, 0 ≤ ρ η)
    {q : ℝ} (hq : 0 < q) (hqM : q * ∫ η in Ω, ρ η < 2) :
    IntegrableOn (fun y : ℂ ↦ Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η)) Ω' ∧
      ∫ y in Ω', Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η) ≤
        2 * π * C₀ ^ 2 / (2 - q * ∫ η in Ω, ρ η) := by
  have hM_nonneg : 0 ≤ ∫ η in Ω, ρ η := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem hΩ] with η hη
    exact hρ_nonneg η hη
  rcases lt_or_eq_of_le hM_nonneg with hM_pos | hM0
  · exact integral_exp_mul_setIntegral_log_div_norm_le hΩ hΩ' hC₀ hbd hρ_int hρ_nonneg hq hM_pos hqM
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, Ω' ⊆ closedBall c C₀ := by
      rcases hcover with ⟨η₀, hη₀⟩ | hc
      · exact ⟨η₀, fun y hy ↦ mem_closedBall.mpr (by rw [dist_eq_norm]; exact hbd y hy η₀ hη₀)⟩
      · exact hc
    have hΩ'_fin : volume Ω' ≠ ⊤ :=
      ((measure_mono hc).trans_lt measure_closedBall_lt_top).ne
    obtain ⟨hint, heq⟩ := integral_exp_mul_setIntegral_log_div_norm_eq_volume_real_of_mass_zero
      hΩ hρ_int hρ_nonneg hM0.symm hΩ'_fin
    refine ⟨hint, heq.le.trans ?_⟩
    have hvol_le : volume.real Ω' ≤ π * C₀ ^ 2 := by
      have h1 : volume Ω' ≤ volume (closedBall c C₀) := measure_mono hc
      have h2 : volume.real Ω' ≤ volume.real (closedBall c C₀) :=
        ENNReal.toReal_mono measure_closedBall_lt_top.ne h1
      simp only [measureReal_def, Complex.volume_closedBall] at h2
      have h3 : (ENNReal.ofReal C₀ ^ 2 * (↑NNReal.pi : ℝ≥0∞)).toReal = π * C₀ ^ 2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC₀.le,
          ENNReal.coe_toReal]
        change C₀ ^ 2 * π = π * C₀ ^ 2
        ring
      rw [measureReal_def]
      linarith
    rw [← hM0, mul_zero, sub_zero]
    nlinarith [Real.pi_pos, sq_nonneg C₀]

/-! ### Positive and sharpness witnesses -/

/-- Positive `[Nontrivial]` witness: a nonzero constant density on `ball 0 1` satisfies the
subcritical Brezis–Merle hypotheses and has integrable exponential potential. -/
private theorem exists_subcritical_brezisMerle_witness :
    ∃ (Ω : Set ℂ) (ρ : ℂ → ℝ) (q C₀ : ℝ),
      MeasurableSet Ω ∧ 0 < C₀ ∧ (∀ y ∈ Ω, ∀ η ∈ Ω, ‖y - η‖ ≤ C₀) ∧
      IntegrableOn ρ Ω ∧ (∀ η ∈ Ω, 0 ≤ ρ η) ∧ 0 < q ∧ 0 < ∫ η in Ω, ρ η ∧
      q * ∫ η in Ω, ρ η < 2 ∧
      IntegrableOn (fun y : ℂ ↦ Real.exp (q * ∫ η in Ω, Real.log (C₀ / ‖y - η‖) * ρ η)) Ω := by
  have hM_val : ∫ _η in ball (0 : ℂ) 1, (2 * π)⁻¹ = 1 / 2 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Complex.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal]
    change π * (2 * π)⁻¹ = 1 / 2
    field_simp [Real.pi_ne_zero]
  refine ⟨ball (0 : ℂ) 1, fun _ ↦ (2 * π)⁻¹, 1, 2, measurableSet_ball, two_pos, ?_, ?_, ?_,
    one_pos, ?_, ?_, ?_⟩
  · intro y hy η hη
    rw [mem_ball_zero_iff] at hy hη
    calc ‖y - η‖ ≤ ‖y‖ + ‖η‖ := norm_sub_le y η
      _ ≤ 1 + 1 := add_le_add hy.le hη.le
      _ = 2 := by norm_num
  · exact integrableOn_const measure_ball_lt_top.ne
  · intro _ _; positivity
  · rw [hM_val]; norm_num
  · rw [hM_val]; norm_num
  · exact (integral_exp_mul_setIntegral_log_div_norm_le measurableSet_ball measurableSet_ball
      two_pos (fun y hy η hη ↦ by
        rw [mem_ball_zero_iff] at hy hη
        calc ‖y - η‖ ≤ ‖y‖ + ‖η‖ := norm_sub_le y η
          _ ≤ 1 + 1 := add_le_add hy.le hη.le
          _ = 2 := by norm_num)
      (integrableOn_const measure_ball_lt_top.ne) (fun _ _ ↦ by positivity)
      one_pos (by rw [hM_val]; norm_num) (by rw [hM_val]; norm_num)).1

/-- Critical-mass sharpness witness: at `q * M = 2`, the point-mass limit
`exp (2 * log (1 / ‖y‖)) = ‖y‖⁻²` is not integrable on `ball (0 : ℂ) 1`. -/
theorem not_integrableOn_exp_critical_log_potential :
    ¬ IntegrableOn (fun y : ℂ ↦ Real.exp (2 * Real.log (1 / ‖y‖))) (ball (0 : ℂ) 1) := by
  intro hint
  have heq : (fun y : ℂ ↦ Real.exp (2 * Real.log (1 / ‖y‖))) =ᵐ[volume.restrict (ball (0 : ℂ) 1)]
      fun y : ℂ ↦ ‖y‖ ^ (-(2 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ)))]
      with y hy
    have hy0 : y ≠ 0 := by simpa using hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    rw [one_div, Real.log_inv, mul_neg, Real.exp_neg, mul_comm (2 : ℝ) (Real.log ‖y‖),
      Real.exp_mul, Real.exp_log hyn, ← Real.rpow_neg hyn.le]
  have hint_pow : IntegrableOn (fun y : ℂ ↦ ‖y‖ ^ (-(2 : ℝ))) (ball (0 : ℂ) 1) :=
    hint.congr_fun_ae heq
  have hiff := (TauCeti.integrableOn_norm_rpow_ball_iff (E := ℂ) (mu := volume)
    (s := -2) one_pos).mp hint_pow
  rw [Complex.finrank_real_complex] at hiff
  norm_num at hiff

end PaperLib.PDE.PlanarPoisson
