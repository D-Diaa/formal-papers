/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.WavePacket

import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.FourierMultiplier
import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.WavePacketOrthogonality
import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.FrequencyVanishing
import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.OscillatoryKernel
import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.OscillatoryBranch
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Single-Scale Midpoint $L^2$ Exponential Decay

This module combines the branch $T T^*$ $L^2$ decay estimate
`PaperLib.MeasureTheory.exists_integral_norm_sum_convOp_psiBranch_sq_le` with the large-derivative
frequency vanishing lemma
(`PaperLib.MeasureTheory.generalWavePacketFamilyPiece_eq_zero_of_large_deriv`) and exact
$2^j$-rescaling to prove `PaperLib.MeasureTheory.exists_norm_generalWavePacketFamilyPiece_le`:
the uniform single-scale $O(2^{-m/16})$ exponential decay bound for all `j : ℤ` with
`deriv γ (2^(-j)) ≠ 0`, `m ≥ 4`, `f, g ∈ L²`, and `h ∈ L^∞`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section RescalingHelpers

private lemma quasiMeasurePreserving_sub_volume :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2) (volume.prod volume) volume := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  refine ⟨hm.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have h0 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s)) = 0 := fun x ↦ by
    change volume ((fun y : ℝ ↦ x - y) ⁻¹' s) = 0
    rw [(Measure.measurePreserving_sub_left volume x).measure_preimage hs.nullMeasurableSet, hμs]
  simp_rw [h0, lintegral_zero]

private lemma measurePreserving_sub_right_volume (u : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ x - u) volume volume :=
  measurePreserving_sub_right volume u

private lemma integrable_rescaledFreqKernel {ϕ : ℝ → ℂ} (hϕ : IsWavePacketCutoff ϕ)
    {β : ℝ} (hβ : β ≠ 0) (p₀ : ℝ) :
    Integrable (rescaledFreqKernel ϕ β p₀) volume := by
  rw [rescaledFreqKernel_def]
  have h0 := integrable_invFourierTransformPaper_of_contDiff_hasCompactSupport
    (hϕ.contDiff.of_le (by simp)) hϕ.hasCompactSupport
  have heq : (fun x : ℝ ↦ invFourierTransformPaper (fun τ : ℝ ↦ ϕ (β * τ - p₀)) x) =
      fun x ↦ ((|β|⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((p₀ * x / β : ℝ) : ℂ)) *
        invFourierTransformPaper ϕ (x / β) := by
    ext x; exact invFourierTransformPaper_comp_affine ϕ hβ p₀ x
  change Integrable (fun x : ℝ ↦ invFourierTransformPaper (fun τ : ℝ ↦ ϕ (β * τ - p₀)) x) volume
  rw [heq]
  have hcomp : Integrable (fun x : ℝ ↦ invFourierTransformPaper ϕ (x / β)) volume := by
    simpa only [div_eq_inv_mul] using h0.comp_mul_left' (inv_ne_zero hβ)
  refine (hcomp.norm.const_mul |β|⁻¹).mono' ?_ (.of_forall fun x ↦ ?_)
  · exact ((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).div_const β))))).aestronglyMeasurable).mul
      hcomp.aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
      Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma memLp_mul_of_memLp_two_of_bound {g H : ℝ → ℂ} {B : ℝ}
    (hg : MemLp g 2 volume) (hH_meas : AEStronglyMeasurable H volume)
    (hB : 0 ≤ B) (hH_bd : ∀ x : ℝ, ‖H x‖ ≤ B) :
    MemLp (fun x ↦ g x * H x) 2 volume ∧
      eLpNorm (fun x ↦ g x * H x) 2 volume ≤ ENNReal.ofReal B * eLpNorm g 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ g x * H x) volume :=
    hg.aestronglyMeasurable.mul hH_meas
  have hnorm_le : ∀ x : ℝ, ‖g x * H x‖ ≤ ‖((B : ℂ) • g) x‖ := fun x ↦ by
    rw [Pi.smul_apply, norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hH_bd x) (norm_nonneg _)
  have hmem : MemLp (fun x ↦ g x * H x) 2 volume :=
    (hg.const_smul (B : ℂ)).mono hmeas (.of_forall hnorm_le)
  have hle : eLpNorm (fun x ↦ g x * H x) 2 volume ≤ ENNReal.ofReal B * eLpNorm g 2 volume := by
    calc eLpNorm (fun x ↦ g x * H x) 2 volume
        ≤ eLpNorm ((B : ℂ) • g) 2 volume := eLpNorm_mono hmeas hnorm_le
      _ = ‖(B : ℂ)‖ₑ * eLpNorm g 2 volume := eLpNorm_const_smul (B : ℂ) g 2 volume
      _ = ENNReal.ofReal B * eLpNorm g 2 volume := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hB]
  exact ⟨hmem, hle⟩

private lemma eLpNorm_two_sq_eq_ofReal_integral {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume ^ (2 : ℝ) = ENNReal.ofReal (∫ x : ℝ, ‖f x‖ ^ 2) := by
  have hint : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hf.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma integral_norm_sq_eq_toReal_sq {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    (∫ x : ℝ, ‖f x‖ ^ 2) = (eLpNorm f 2 volume).toReal ^ 2 := by
  have h1 := eLpNorm_two_sq_eq_ofReal_integral hf
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ← ENNReal.toReal_rpow, Real.rpow_two] at h2
  exact h2.symm

private lemma lintegral_conv_sq_le {f k : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hk : AEMeasurable k volume) :
    (∫⁻ u : ℝ, (∫⁻ x : ℝ, f x * k (x - u)) ^ (2 : ℝ)) ≤
      (∫⁻ y : ℝ, k y) ^ (2 : ℝ) * (∫⁻ x : ℝ, f x ^ (2 : ℝ)) := by
  have hqsub_swap :
      QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2 - p.1) (volume.prod volume) volume :=
    quasiMeasurePreserving_sub_volume.comp
      (Measure.measurePreserving_swap (μ := volume) (ν := volume)).quasiMeasurePreserving
  have hpoint : ∀ u : ℝ,
      (∫⁻ x : ℝ, f x * k (x - u)) ^ (2 : ℝ) ≤
        (∫⁻ x : ℝ, f x ^ (2 : ℝ) * k (x - u)) * (∫⁻ y : ℝ, k y) := by
    intro u
    have hk_sub : AEMeasurable (fun x : ℝ ↦ k (x - u)) volume :=
      hk.comp_quasiMeasurePreserving (measurePreserving_sub_right_volume u).quasiMeasurePreserving
    have hsplit : (∫⁻ x : ℝ, f x * k (x - u)) =
        ∫⁻ x : ℝ, (f x * k (x - u) ^ ((1 : ℝ) / 2)) * k (x - u) ^ ((1 : ℝ) / 2) := by
      refine lintegral_congr fun x ↦ ?_
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [hsplit]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (hf.mul (hk_sub.pow_const ((1 : ℝ) / 2))) (hk_sub.pow_const ((1 : ℝ) / 2))
    have hsq := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one, ENNReal.rpow_one] at hsq
    refine hsq.trans_eq ?_
    congr 1
    · refine lintegral_congr fun x ↦ ?_
      rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
    · calc (∫⁻ x : ℝ, (k (x - u) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ))
          = ∫⁻ x : ℝ, k (x - u) := lintegral_congr fun x ↦ by
              rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
        _ = ∫⁻ y : ℝ, k y := lintegral_sub_right_eq_self k u
  calc (∫⁻ u : ℝ, (∫⁻ x : ℝ, f x * k (x - u)) ^ (2 : ℝ))
      ≤ ∫⁻ u : ℝ, (∫⁻ x : ℝ, f x ^ (2 : ℝ) * k (x - u)) * (∫⁻ y : ℝ, k y) :=
        lintegral_mono hpoint
    _ = (∫⁻ u : ℝ, ∫⁻ x : ℝ, f x ^ (2 : ℝ) * k (x - u)) * (∫⁻ y : ℝ, k y) :=
        lintegral_mul_const'' _ (by
          have hprod : AEMeasurable (fun p : ℝ × ℝ ↦ f p.2 ^ (2 : ℝ) * k (p.2 - p.1))
              (volume.prod volume) :=
            ((hf.pow_const (2 : ℝ)).comp_snd).mul (hk.comp_quasiMeasurePreserving hqsub_swap)
          exact hprod.lintegral_prod_right')
    _ = (∫⁻ x : ℝ, ∫⁻ u : ℝ, f x ^ (2 : ℝ) * k (x - u)) * (∫⁻ y : ℝ, k y) := by
        congr 1
        refine lintegral_lintegral_swap ?_
        exact ((hf.pow_const (2 : ℝ)).comp_snd).mul (hk.comp_quasiMeasurePreserving hqsub_swap)
    _ = (∫⁻ x : ℝ, f x ^ (2 : ℝ) * ∫⁻ y : ℝ, k y) * (∫⁻ y : ℝ, k y) := by
        congr 1
        refine lintegral_congr fun x ↦ ?_
        have hkm : AEMeasurable (fun u : ℝ ↦ k (x - u)) volume :=
          hk.comp_quasiMeasurePreserving
            (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
        rw [lintegral_const_mul'' _ hkm, lintegral_sub_left_eq_self k x]
    _ = (∫⁻ y : ℝ, k y) ^ (2 : ℝ) * (∫⁻ x : ℝ, f x ^ (2 : ℝ)) := by
        rw [lintegral_mul_const'' _ (hf.pow_const (2 : ℝ)), mul_assoc, ← sq, ← ENNReal.rpow_two,
          mul_comm]

end RescalingHelpers

section SingleScaleDecay

private lemma quasiMeasurePreserving_mul_left_volume {a : ℝ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun u : ℝ ↦ a * u) volume volume := by
  refine ⟨(measurable_const_mul a).aemeasurable, ?_⟩
  rw [Real.map_volume_mul_left ha]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

private lemma memLp_comp_mul_left_top {h : ℝ → ℂ} {a : ℝ} (ha : a ≠ 0)
    (hh : MemLp h ⊤ volume) :
    MemLp (fun u : ℝ ↦ h (a * u)) ⊤ volume ∧
      eLpNorm (fun u : ℝ ↦ h (a * u)) ⊤ volume ≤ eLpNorm h ⊤ volume := by
  have hq := quasiMeasurePreserving_mul_left_volume ha
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ h (a * u)) volume :=
    hh.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  have hae : ∀ᵐ u ∂volume, ‖h (a * u)‖ₑ ≤ eLpNorm h ⊤ volume := by
    have hbd := ae_le_eLpNormEssSup (f := h) (μ := volume)
    rw [← eLpNorm_exponent_top hh.aestronglyMeasurable] at hbd
    exact hq.ae hbd
  have hle : eLpNorm (fun u : ℝ ↦ h (a * u)) ⊤ volume ≤ eLpNorm h ⊤ volume := by
    rw [eLpNorm_exponent_top hmeas]
    exact essSup_le_of_ae_le _ hae
  exact ⟨lt_of_le_of_lt hle hh.eLpNorm_lt_top, hle⟩

private lemma memLp_and_eLpNorm_rescale_two {f : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hf : MemLp f 2 volume) :
    MemLp (fun u : ℝ ↦ ((Real.sqrt a⁻¹ : ℝ) : ℂ) * f (a⁻¹ * u)) 2 volume ∧
      eLpNorm (fun u : ℝ ↦ ((Real.sqrt a⁻¹ : ℝ) : ℂ) * f (a⁻¹ * u)) 2 volume =
        eLpNorm f 2 volume := by
  have ha_inv_ne : a⁻¹ ≠ 0 := inv_ne_zero ha.ne'
  have hq := quasiMeasurePreserving_mul_left_volume ha_inv_ne
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ ((Real.sqrt a⁻¹ : ℝ) : ℂ) * f (a⁻¹ * u)) volume :=
    aestronglyMeasurable_const.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq)
  have hlint : (∫⁻ u : ℝ, ‖((Real.sqrt a⁻¹ : ℝ) : ℂ) * f (a⁻¹ * u)‖ₑ ^ (2 : ℝ)) =
      ∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
    have hrew : ∀ u : ℝ, ‖((Real.sqrt a⁻¹ : ℝ) : ℂ) * f (a⁻¹ * u)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal a⁻¹ * ‖f (a⁻¹ * u)‖ₑ ^ (2 : ℝ) := fun u ↦ by
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (inv_nonneg.mpr ha.le)]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmap : (∫⁻ u : ℝ, ‖f (a⁻¹ * u)‖ₑ ^ (2 : ℝ)) =
        ∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ) ∂(Measure.map (fun u : ℝ ↦ a⁻¹ * u) volume) := by
      refine (lintegral_map' (f := fun x : ℝ ↦ ‖f x‖ₑ ^ (2 : ℝ)) ?_
        (measurable_const_mul a⁻¹).aemeasurable).symm
      rw [Real.map_volume_mul_left ha_inv_ne]
      exact (hf.aestronglyMeasurable.eNorm.pow_const _).smul_measure _
    rw [hmap, Real.map_volume_mul_left ha_inv_ne, lintegral_smul_measure, smul_eq_mul,
      inv_inv, abs_of_pos ha, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
      inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
  have heq : eLpNorm (fun u : ℝ ↦ ((Real.sqrt a⁻¹ : ℝ) : ℂ) * f (a⁻¹ * u)) 2 volume =
      eLpNorm f 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmeas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [hlint]
  exact ⟨by change eLpNorm _ 2 volume < ⊤; rw [heq]; exact hf.eLpNorm_lt_top, heq⟩

private lemma integral_convOp_mul_eq_adj {F GH ψ : ℝ → ℂ}
    (hF : MemLp F 2 volume) (hGH : MemLp GH 2 volume) (hψ : Integrable ψ volume) :
    (∫ u : ℝ, convOp F ψ u * GH u) = ∫ x : ℝ, F x * convOp GH (fun v ↦ ψ (-v)) x := by
  let Φ : ℝ × ℝ → ℂ := fun p ↦ F p.2 * ψ (p.1 - p.2) * GH p.1
  have hΦ_meas : AEStronglyMeasurable Φ (volume.prod volume) := by
    exact ((hF.aestronglyMeasurable.comp_snd).mul
      (hψ.aestronglyMeasurable.comp_quasiMeasurePreserving
        quasiMeasurePreserving_sub_volume)).mul
      hGH.aestronglyMeasurable.comp_fst
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    refine ⟨hΦ_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hΦ_meas.eNorm]
    have hinner : ∀ u : ℝ, (∫⁻ x : ℝ, ‖Φ (u, x)‖ₑ) =
        ‖GH u‖ₑ * ∫⁻ x : ℝ, ‖F x‖ₑ * ‖ψ (u - x)‖ₑ := fun u ↦ by
      have hm : AEMeasurable (fun x : ℝ ↦ ‖F x‖ₑ * ‖ψ (u - x)‖ₑ) volume :=
        hF.aestronglyMeasurable.eNorm.mul
          (hψ.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
            (Measure.measurePreserving_sub_left volume u).quasiMeasurePreserving)
      rw [← lintegral_const_mul'' _ hm]
      refine lintegral_congr fun x ↦ ?_
      simp only [Φ, eNorm_mul]; ring
    simp_rw [hinner]
    have hA_meas : AEMeasurable (fun u : ℝ ↦ ∫⁻ x : ℝ, ‖F x‖ₑ * ‖ψ (u - x)‖ₑ) volume :=
      ((hF.aestronglyMeasurable.eNorm.comp_snd).mul
        (hψ.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
          quasiMeasurePreserving_sub_volume)).lintegral_prod_right'
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hGH.aestronglyMeasurable.eNorm hA_meas
    refine lt_of_le_of_lt hcs (ENNReal.mul_lt_top ?_ ?_)
    · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have h2 := eLpNorm_two_sq_eq_ofReal_integral hGH
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hGH.aestronglyMeasurable] at h2
      simp only [ENNReal.toReal_ofNat, one_div] at h2
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one] at h2
      rw [h2]; exact ENNReal.ofReal_ne_top
    · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have hψNeg : AEMeasurable (fun y : ℝ ↦ ‖ψ (-y)‖ₑ) volume :=
        hψ.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving
      have hrew_u : ∀ u : ℝ, (∫⁻ x : ℝ, ‖F x‖ₑ * ‖ψ (u - x)‖ₑ) =
          ∫⁻ x : ℝ, ‖F x‖ₑ * ‖ψ (-(x - u))‖ₑ := fun u ↦
        lintegral_congr fun x ↦ by rw [neg_sub]
      simp_rw [hrew_u]
      refine (lt_of_le_of_lt (lintegral_conv_sq_le hF.aestronglyMeasurable.eNorm hψNeg)
        (ENNReal.mul_lt_top ?_ ?_)).ne
      · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
        rw [lintegral_neg_eq_self (fun y : ℝ ↦ ‖ψ y‖ₑ)]
        exact (hasFiniteIntegral_iff_eNorm.mp hψ.hasFiniteIntegral).ne
      · have h2 := eLpNorm_two_sq_eq_ofReal_integral hF
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          hF.aestronglyMeasurable] at h2
        simp only [ENNReal.toReal_ofNat, one_div] at h2
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one] at h2
        rw [h2]; exact ENNReal.ofReal_lt_top
  have hlhs : (∫ u : ℝ, convOp F ψ u * GH u) = ∫ p : ℝ × ℝ, Φ p ∂volume.prod volume := by
    rw [MeasureTheory.integral_prod Φ hΦ_int]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [convOp_eq_integral_mul_sub, ← integral_mul_const]
  have hrhs : (∫ x : ℝ, F x * convOp GH (fun v ↦ ψ (-v)) x) =
      ∫ p : ℝ × ℝ, Φ p ∂volume.prod volume := by
    rw [MeasureTheory.integral_prod_symm Φ hΦ_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [convOp_eq_integral_mul_sub, ← integral_const_mul]
    congr 1 with u; dsimp [Φ]; rw [neg_sub]; ring
  exact hlhs.trans hrhs.symm

/-- **Single-scale midpoint $L^2$ exponential decay estimate**: for any curve `γ`, wave-packet
cutoffs `ϕf, ϕg, ϕh`, uniform curved stationary-phase family `(rFam, rInvFam, ϕStarFam)`, and
reflection flag `reflectH`, there exists `C₁ ≥ 0` such that for every `j : ℤ` with
`deriv γ (2^(-j)) ≠ 0`, every `m ≥ 4`, and all `f, g ∈ L²`, `h ∈ L^∞`,
`‖Λ_{j, m}(f, g, h)‖ₑ ≤ ENNReal.ofReal (C₁ * 2^(-m/16)) * ‖F_j‖₂ *`
`(∑_{p₀} ‖G_{j, p₀}‖₂²)^{1/2} * ‖h‖_∞`. -/
theorem exists_norm_generalWavePacketFamilyPiece_le
    {γ : ℝ → ℝ} {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕf ϕg ϕh : ℝ → ℂ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hϕf : IsWavePacketCutoff ϕf) (hϕg : IsWavePacketCutoff ϕg) (hϕh : IsWavePacketCutoff ϕh)
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (reflectH : Bool) :
    ∃ C₁ ≥ (0 : ℝ), ∀ (j : ℤ), deriv γ ((2 : ℝ) ^ (-j)) ≠ 0 →
      ∀ ⦃m : ℕ⦄, 4 ≤ m →
        ∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH j m f g h‖ₑ ≤
            ENNReal.ofReal (C₁ * midpointL2DecayFactor m) *
              eLpNorm (convOp f (invFourierTransformPaper (wavePacketPhiScale ϕf ((m : ℤ) + j))))
                2 volume *
              (∑ p₀ ∈ dyadicIndexSet m,
                eLpNorm (convOp g (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j (p₀ : ℝ))))
                  2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
              eLpNorm h ⊤ volume := by
  obtain ⟨C_br, hC_br_nn, hbr⟩ := exists_integral_norm_sum_convOp_psiBranch_sq_le hϕh hPhase
  refine ⟨2 * C_br, by positivity, fun j hdj m hm f g h hf hg hh ↦ ?_⟩
  by_cases hbig : 60 ≤ |deriv γ ((2 : ℝ) ^ (-j))|
  · rw [generalWavePacketFamilyPiece_eq_zero_of_large_deriv hϕf hϕg hϕh hPhase reflectH hm hbig hf
      hg hh, eNorm_zero]
    exact zero_le
  push Not at hbig
  let D := dyadicIndexSet m
  let F : ℝ → ℂ := convOp f (invFourierTransformPaper (wavePacketPhiScale ϕf ((m : ℤ) + j)))
  let G : ℕ → ℝ → ℂ := fun p₀ ↦
    convOp g (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j (p₀ : ℝ)))
  let γ_h : ℝ → ℝ := cond reflectH (-γ) γ
  let β : ℝ := deriv γ_h ((2 : ℝ) ^ (-j))
  have hβ_abs : |β| = |deriv γ ((2 : ℝ) ^ (-j))| := by
    dsimp [β, γ_h]
    cases reflectH
    · simp only [Bool.cond_false]
    · simp only [Bool.cond_true, deriv.neg, abs_neg]
  have hβ_ne : β ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hβ_abs; exact hdj (abs_eq_zero.mp hβ_abs.symm)
  have hβ_le : |β| ≤ 60 := by rw [hβ_abs]; exact hbig.le
  -- L² membership of F and G p₀
  have hKf_int : Integrable (invFourierTransformPaper (wavePacketPhiScale ϕf ((m : ℤ) + j)))
      volume := by
    have h0 := integrable_invFourierTransformPaper_of_contDiff_hasCompactSupport
      (hϕf.contDiff.of_le (by simp)) hϕf.hasCompactSupport
    have heq : invFourierTransformPaper (wavePacketPhiScale ϕf ((m : ℤ) + j)) =
        fun x ↦ (((2 : ℝ) ^ ((m : ℤ) + j) : ℝ) : ℂ) *
          invFourierTransformPaper ϕf ((2 : ℝ) ^ ((m : ℤ) + j) * x) := by
      ext x; exact invFourierTransformPaper_wavePacketPhiScale ϕf ((m : ℤ) + j) x
    rw [heq]
    exact (h0.comp_mul_left' (zpow_pos two_pos _).ne').const_mul _
  have hF_mem : MemLp F 2 volume := memLp_convOp_two hf hKf_int
  have hG_mem : ∀ p₀ ∈ D, MemLp (G p₀) 2 volume := fun p₀ _ ↦ by
    have h0 := integrable_invFourierTransformPaper_of_contDiff_hasCompactSupport
      (hϕg.contDiff.of_le (by simp)) hϕg.hasCompactSupport
    have ha_ne : deriv γ ((2 : ℝ) ^ (-j)) / (2 : ℝ) ^ j ≠ 0 :=
      div_ne_zero hdj (zpow_pos two_pos j).ne'
    have hKg_int : Integrable (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j (p₀ : ℝ)))
        volume := by
      have heq : invFourierTransformPaper (wavePacketPhiFreq γ ϕg j (p₀ : ℝ)) =
          fun x ↦ ((|(deriv γ ((2 : ℝ) ^ (-j)) / (2 : ℝ) ^ j)|⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((p₀ : ℝ) * x /
              (deriv γ ((2 : ℝ) ^ (-j)) / (2 : ℝ) ^ j) : ℝ) : ℂ)) *
            invFourierTransformPaper ϕg (x / (deriv γ ((2 : ℝ) ^ (-j)) / (2 : ℝ) ^ j)) := by
        ext x
        have hw : wavePacketPhiFreq γ ϕg j (p₀ : ℝ) =
            fun η ↦ ϕg ((deriv γ ((2 : ℝ) ^ (-j)) / (2 : ℝ) ^ j) * η - (p₀ : ℝ)) := by
          ext η; rw [wavePacketPhiFreq_def]; congr 1; ring
        rw [hw]
        exact invFourierTransformPaper_comp_affine ϕg ha_ne (p₀ : ℝ) x
      rw [heq]
      have hcomp : Integrable
          (fun x : ℝ ↦ invFourierTransformPaper ϕg (x / (deriv γ ((2 : ℝ) ^ (-j)) / (2 : ℝ) ^ j)))
          volume := by
        simpa only [div_eq_inv_mul] using h0.comp_mul_left' (inv_ne_zero ha_ne)
      refine (hcomp.norm.const_mul |(deriv γ ((2 : ℝ) ^ (-j)) / (2 : ℝ) ^ j)|⁻¹).mono' ?_
        (.of_forall fun x ↦ ?_)
      · exact ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).div_const _))))).aestronglyMeasurable).mul
          hcomp.aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
          Complex.norm_exp_I_mul_ofReal, mul_one]
    exact memLp_convOp_two hg hKg_int
  -- Rescale by a = 2^j > 0
  let a : ℝ := (2 : ℝ) ^ j
  have ha : 0 < a := zpow_pos two_pos j
  let F_sc : ℝ → ℂ := fun u ↦ ((Real.sqrt a⁻¹ : ℝ) : ℂ) * F (a⁻¹ * u)
  let g_sc : ℕ → ℝ → ℂ := fun p₀ u ↦ ((Real.sqrt a⁻¹ : ℝ) : ℂ) * G p₀ (a⁻¹ * u)
  let h_sc : ℝ → ℂ := fun u ↦ h (a⁻¹ * u)
  have hF_sc := memLp_and_eLpNorm_rescale_two ha hF_mem
  have hg_sc : ∀ p₀ ∈ D,
      MemLp (g_sc p₀) 2 volume ∧ eLpNorm (g_sc p₀) 2 volume = eLpNorm (G p₀) 2 volume :=
    fun p₀ hp₀ ↦ memLp_and_eLpNorm_rescale_two ha (hG_mem p₀ hp₀)
  have hh_sc := memLp_comp_mul_left_top (inv_ne_zero ha.ne') hh
  let H_sc : ℕ → ℝ → ℂ := fun p₀ ↦ convOp h_sc (rescaledFreqKernel ϕh β (p₀ : ℝ))
  let GH_sc : ℕ → ℝ → ℂ := fun p₀ u ↦ g_sc p₀ u * H_sc p₀ u
  -- Exact rescaling identity for each p₀ ∈ D
  have hKh_rescale : ∀ (p₀ : ℕ) (y : ℝ),
      cond reflectH
        (fun z ↦ invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)) (-z))
        (invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ))) (a⁻¹ * y) =
      ((a : ℝ) : ℂ) * rescaledFreqKernel ϕh β (p₀ : ℝ) y := by
    intro p₀ y
    have hcond : cond reflectH
        (fun z ↦ invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)) (-z))
        (invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ))) (a⁻¹ * y) =
        invFourierTransformPaper (wavePacketPhiFreq γ_h ϕh j (p₀ : ℝ)) (a⁻¹ * y) := by
      dsimp [γ_h]
      cases reflectH
      · simp only [Bool.cond_false]
      · simp only [Bool.cond_true]
        exact invFourierTransformPaper_wavePacketPhiFreq_neg_arg γ ϕh j (p₀ : ℝ) (a⁻¹ * y)
    rw [hcond, rescaledFreqKernel_def]
    have hw : wavePacketPhiFreq γ_h ϕh j (p₀ : ℝ) = fun η ↦ ϕh ((β / a) * η - (p₀ : ℝ)) := by
      ext η; rw [wavePacketPhiFreq_def]; dsimp [β, a]; congr 1; ring
    rw [hw, invFourierTransformPaper_comp_affine ϕh (div_ne_zero hβ_ne ha.ne') (p₀ : ℝ) (a⁻¹ * y),
      invFourierTransformPaper_comp_affine ϕh hβ_ne (p₀ : ℝ) y]
    have h1 : |β / a|⁻¹ = a * |β|⁻¹ := by
      rw [abs_div, abs_of_pos ha, inv_div, div_eq_mul_inv]
    have h2 : (p₀ : ℝ) * (a⁻¹ * y) / (β / a) = (p₀ : ℝ) * y / β := by field_simp [ha.ne', hβ_ne]
    have h3 : (a⁻¹ * y) / (β / a) = y / β := by field_simp [ha.ne', hβ_ne]
    rw [h1, h2, h3]
    push_cast; ring
  have hK_int : ∀ p₀ : ℕ, Integrable (rescaledFreqKernel ϕh β (p₀ : ℝ)) volume := fun p₀ ↦
    integrable_rescaledFreqKernel hϕh hβ_ne (p₀ : ℝ)
  have hGH_sc_mem : ∀ p₀ ∈ D, MemLp (GH_sc p₀) 2 volume := fun p₀ hp₀ ↦
    (memLp_mul_of_memLp_two_of_bound (hg_sc p₀ hp₀).1
      (aestronglyMeasurable_convOp_of_memLp_top hh_sc.1 (hK_int p₀))
      (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) ENNReal.toReal_nonneg)
      (fun u ↦ norm_convOp_le_of_memLp_top hh_sc.1 (hK_int p₀) u)).1
  have hpiece_eq :
      generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH j m f g h =
        (∫ x : ℝ, F_sc x * ∑ p₀ ∈ D, convOp (GH_sc p₀)
          (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) true (-v)) x) +
        (∫ x : ℝ, F_sc x * ∑ p₀ ∈ D, convOp (GH_sc p₀)
          (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) false (-v)) x) := by
    rw [generalWavePacketFamilyPiece_def]
    have hterm : ∀ p₀ ∈ D,
        (∫ x : ℝ,
          convOp F (stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j) x *
            G p₀ x *
            convOp h (cond reflectH
              (fun y ↦ invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)) (-y))
              (invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)))) x) =
        (∫ x : ℝ, F_sc x * convOp (GH_sc p₀)
          (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) true (-v)) x) +
        (∫ x : ℝ, F_sc x * convOp (GH_sc p₀)
          (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) false (-v)) x) := by
      intro p₀ hp₀
      let ψT : ℝ → ℂ := psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) true
      let ψF : ℝ → ℂ := psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) false
      have hψT_int : Integrable ψT volume :=
        (continuous_and_integrable_psiBranch hPhase j hp₀ true).2
      have hψF_int : Integrable ψF volume :=
        (continuous_and_integrable_psiBranch hPhase j hp₀ false).2
      have hsub_x :
          (∫ x : ℝ,
            convOp F (stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j) x *
              G p₀ x *
              convOp h (cond reflectH
                (fun y ↦ invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)) (-y))
                (invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)))) x) =
          ∫ u : ℝ, (convOp F_sc ψT u + convOp F_sc ψF u) * GH_sc p₀ u := by
        have hchange : ∀ Φ : ℝ → ℂ, (∫ x : ℝ, Φ x) = ((a⁻¹ : ℝ) : ℂ) * ∫ u : ℝ, Φ (a⁻¹ * u) :=
          fun Φ ↦ by
            rw [Measure.integral_comp_mul_left Φ a⁻¹, inv_inv, abs_of_pos ha, Complex.real_smul,
              ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one,
              one_mul]
        rw [hchange, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        have hH_u : convOp h (cond reflectH
            (fun y ↦ invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)) (-y))
            (invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)))) (a⁻¹ * u) =
            H_sc p₀ u := by
          rw [convOp_def, hchange, ← integral_const_mul]
          dsimp [H_sc]; rw [convOp_def]
          congr 1 with y
          rw [hKh_rescale p₀ y]
          dsimp [h_sc]
          rw [show a⁻¹ * u - a⁻¹ * y = a⁻¹ * (u - y) by ring]
          have hcancel : ((a⁻¹ : ℝ) : ℂ) * (h (a⁻¹ * (u - y)) * (((a : ℝ) : ℂ) *
              rescaledFreqKernel ϕh β (p₀ : ℝ) y)) =
              h (a⁻¹ * (u - y)) * rescaledFreqKernel ϕh β (p₀ : ℝ) y := by
            calc ((a⁻¹ : ℝ) : ℂ) * (h (a⁻¹ * (u - y)) * (((a : ℝ) : ℂ) *
                    rescaledFreqKernel ϕh β (p₀ : ℝ) y))
                = (((a⁻¹ * a : ℝ) : ℂ)) * (h (a⁻¹ * (u - y)) *
                    rescaledFreqKernel ϕh β (p₀ : ℝ) y) := by push_cast; ring
              _ = h (a⁻¹ * (u - y)) * rescaledFreqKernel ϕh β (p₀ : ℝ) y := by
                    rw [inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
          exact hcancel
        have hF_u : convOp F (stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j)
            (a⁻¹ * u) = ((Real.sqrt a : ℝ) : ℂ) * (convOp F_sc ψT u + convOp F_sc ψF u) := by
          rw [convOp_def, hchange, ← integral_const_mul]
          have hadd : (∫ v : ℝ, ((a⁻¹ : ℝ) : ℂ) * (F (a⁻¹ * u - a⁻¹ * v) *
              stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j (a⁻¹ * v))) =
              ∫ v : ℝ, ((Real.sqrt a : ℝ) : ℂ) * (F_sc (u - v) * (ψT v + ψF v)) := by
            congr 1 with v
            rw [stationaryPhasePsiMain_def, show a * (a⁻¹ * v) = v by field_simp [ha.ne'],
              mul_assoc (((a : ℝ) : ℂ)), ← psiBranch_add_eq hPhase j hp₀ v]
            dsimp [F_sc, ψT, ψF]
            rw [show a⁻¹ * u - a⁻¹ * v = a⁻¹ * (u - v) by ring]
            have hsq : ((a⁻¹ : ℝ) : ℂ) * ((a : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one]
            have hsq2 : ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt a⁻¹ : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, ← Real.sqrt_mul ha.le, mul_inv_cancel₀ ha.ne',
                Real.sqrt_one, Complex.ofReal_one]
            linear_combination
              (F (a⁻¹ * (u - v)) * (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (↑p₀) true v +
                psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (↑p₀) false v)) * (hsq - hsq2)
          rw [hadd, integral_const_mul]
          congr 1
          have hmem2_of_bd : ∀ {ψ : ℝ → ℂ}, Integrable ψ volume → (∃ M ≥ (0 : ℝ), ∀ v, ‖ψ v‖ ≤ M) →
              MemLp ψ 2 volume := by
            intro ψ hψ ⟨M, hM, hbd⟩
            change eLpNorm ψ 2 volume < ⊤
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
              hψ.aestronglyMeasurable]
            simp only [ENNReal.toReal_ofNat, one_div]
            refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
            have hle : (∫⁻ v : ℝ, ‖ψ v‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal M * ∫⁻ v : ℝ, ‖ψ v‖ₑ := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_mono fun v ↦ ?_
              rw [ENNReal.rpow_two, sq]
              exact mul_le_mul_of_nonneg_right
                (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbd v)) zero_le
            exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (hasFiniteIntegral_iff_eNorm.mp hψ.hasFiniteIntegral))).ne
          obtain ⟨B, hB_nn, hB⟩ := hPhase.2.2.2.2.2.2.2.2.1
          have hbd_br : ∀ (ε : Bool) (v : ℝ),
              ‖psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε v‖ ≤ B := fun ε v ↦ by
            rw [psiBranch_def]
            split_ifs
            · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
              simpa only [iteratedDeriv_zero] using (hB j).2.2.2 0 (Nat.zero_le 2) _
            · rw [norm_zero]; exact hB_nn
          have hψT_mem2 : MemLp ψT 2 volume := hmem2_of_bd hψT_int ⟨B, hB_nn, hbd_br true⟩
          have hψF_mem2 : MemLp ψF 2 volume := hmem2_of_bd hψF_int ⟨B, hB_nn, hbd_br false⟩
          have hF_sc_sub : MemLp (fun v : ℝ ↦ F_sc (u - v)) 2 volume :=
            hF_sc.1.comp_measurePreserving (Measure.measurePreserving_sub_left volume u)
          have h1 : Integrable (fun v : ℝ ↦ F_sc (u - v) * ψT v) volume :=
            hF_sc_sub.integrable_mul hψT_mem2
          have h2 : Integrable (fun v : ℝ ↦ F_sc (u - v) * ψF v) volume :=
            hF_sc_sub.integrable_mul hψF_mem2
          simp_rw [mul_add]
          rw [integral_add h1 h2, convOp_def, convOp_def]
        dsimp only
        rw [hH_u, hF_u]
        have hG_u : G p₀ (a⁻¹ * u) = ((Real.sqrt a : ℝ) : ℂ) * g_sc p₀ u := by
          dsimp [g_sc]
          rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul ha.le,
            mul_inv_cancel₀ ha.ne', Real.sqrt_one, Complex.ofReal_one, one_mul]
        rw [hG_u]
        dsimp [GH_sc]
        have hsqa : ((a⁻¹ : ℝ) : ℂ) * ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt a : ℝ) : ℂ) = 1 := by
          rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le,
            ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one]
        linear_combination
          ((convOp F_sc ψT u + convOp F_sc ψF u) * g_sc p₀ u * H_sc p₀ u) * hsqa
      rw [hsub_x]
      have hmulT : Integrable (fun u : ℝ ↦ convOp F_sc ψT u * GH_sc p₀ u) volume :=
        (memLp_convOp_two hF_sc.1 hψT_int).integrable_mul (hGH_sc_mem p₀ hp₀)
      have hmulF : Integrable (fun u : ℝ ↦ convOp F_sc ψF u * GH_sc p₀ u) volume :=
        (memLp_convOp_two hF_sc.1 hψF_int).integrable_mul (hGH_sc_mem p₀ hp₀)
      simp_rw [add_mul]
      rw [integral_add hmulT hmulF,
        integral_convOp_mul_eq_adj hF_sc.1 (hGH_sc_mem p₀ hp₀) hψT_int,
        integral_convOp_mul_eq_adj hF_sc.1 (hGH_sc_mem p₀ hp₀) hψF_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · rw [← integral_finsetSum (f := fun p₀ x ↦ F_sc x * convOp (GH_sc p₀)
          (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) true (-v)) x) D
          fun p₀ hp₀ ↦
        hF_sc.1.integrable_mul (memLp_convOp_two (hGH_sc_mem p₀ hp₀)
          ((continuous_and_integrable_psiBranch hPhase j hp₀ true).2.comp_neg))]
      congr 1 with x; rw [Finset.mul_sum]
    · rw [← integral_finsetSum (f := fun p₀ x ↦ F_sc x * convOp (GH_sc p₀)
          (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) false (-v)) x) D
          fun p₀ hp₀ ↦
        hF_sc.1.integrable_mul (memLp_convOp_two (hGH_sc_mem p₀ hp₀)
          ((continuous_and_integrable_psiBranch hPhase j hp₀ false).2.comp_neg))]
      congr 1 with x; rw [Finset.mul_sum]
  -- Bound each branch via Cauchy–Schwarz + Branch TT* theorem
  have hbranch_bd : ∀ ε : Bool,
      ‖∫ x : ℝ, F_sc x * ∑ p₀ ∈ D, convOp (GH_sc p₀)
          (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε (-v)) x‖ₑ ≤
        ENNReal.ofReal (C_br * midpointL2DecayFactor m) *
          eLpNorm F 2 volume *
          (∑ p₀ ∈ D, eLpNorm (G p₀) 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
          eLpNorm h ⊤ volume := by
    intro ε
    let Z : ℝ → ℂ := fun x ↦ ∑ p₀ ∈ D, convOp (GH_sc p₀)
      (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε (-v)) x
    have hZ_mem : MemLp Z 2 volume :=
      memLp_finsetSum D fun p₀ hp₀ ↦
        memLp_convOp_two (hGH_sc_mem p₀ hp₀)
          ((continuous_and_integrable_psiBranch hPhase j hp₀ ε).2.comp_neg)
    have hcs_real : ‖∫ x : ℝ, F_sc x * Z x‖ ≤
        (eLpNorm F_sc 2 volume).toReal * (eLpNorm Z 2 volume).toReal := by
      have h1 := MeasureTheory.eNorm_integral_le_lintegral_eNorm (μ := volume)
        (fun x : ℝ ↦ F_sc x * Z x)
      have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        hF_sc.1.aestronglyMeasurable.eNorm hZ_mem.aestronglyMeasurable.eNorm
      have h3 : ‖∫ x : ℝ, F_sc x * Z x‖ₑ ≤ eLpNorm F_sc 2 volume * eLpNorm Z 2 volume := by
        calc ‖∫ x : ℝ, F_sc x * Z x‖ₑ
            ≤ ∫⁻ x : ℝ, ‖F_sc x‖ₑ * ‖Z x‖ₑ := by simpa only [eNorm_mul] using h1
          _ ≤ (∫⁻ x : ℝ, ‖F_sc x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
                (∫⁻ x : ℝ, ‖Z x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := h2
          _ = eLpNorm F_sc 2 volume * eLpNorm Z 2 volume := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
                hF_sc.1.aestronglyMeasurable,
                eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
                hZ_mem.aestronglyMeasurable]
              simp only [ENNReal.toReal_ofNat]
              rfl
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hF_sc.1.eLpNorm_lt_top.ne hZ_mem.eLpNorm_lt_top.ne) h3
      rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
        at htoReal
    have hZ_bd : (eLpNorm Z 2 volume).toReal ≤
        C_br * midpointL2DecayFactor m * (eLpNorm h_sc ⊤ volume).toReal *
          Real.sqrt (∑ p₀ ∈ D, ∫ x : ℝ, ‖g_sc p₀ x‖ ^ 2) := by
      have htt : (∫ u : ℝ, ‖Z u‖ ^ 2) ≤
          (C_br * midpointL2DecayFactor m * (eLpNorm h_sc ⊤ volume).toReal) ^ 2 *
            ∑ p₀ ∈ D, ∫ x : ℝ, ‖g_sc p₀ x‖ ^ 2 :=
        hbr j m ε hβ_ne hβ_le hh_sc.1 (fun p₀ hp₀ ↦ (hg_sc p₀ hp₀).1)
      rw [integral_norm_sq_eq_toReal_sq hZ_mem] at htt
      have hsqrt := Real.sqrt_le_sqrt htt
      rwa [Real.sqrt_sq ENNReal.toReal_nonneg,
        Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (mul_nonneg hC_br_nn (midpointL2DecayFactor_pos m).le)
          ENNReal.toReal_nonneg)] at hsqrt
    have hh_sc_toReal : (eLpNorm h_sc ⊤ volume).toReal ≤ (eLpNorm h ⊤ volume).toReal :=
      ENNReal.toReal_mono hh.eLpNorm_lt_top.ne hh_sc.2
    have hnorm_le : ‖∫ x : ℝ, F_sc x * Z x‖ ≤
        C_br * midpointL2DecayFactor m * (eLpNorm F 2 volume).toReal *
          Real.sqrt (∑ p₀ ∈ D, (eLpNorm (G p₀) 2 volume).toReal ^ 2) *
          (eLpNorm h ⊤ volume).toReal := by
      have hg_eq : (∑ p₀ ∈ D, ∫ x : ℝ, ‖g_sc p₀ x‖ ^ 2) =
          ∑ p₀ ∈ D, (eLpNorm (G p₀) 2 volume).toReal ^ 2 := by
        refine Finset.sum_congr rfl fun p₀ hp₀ ↦ ?_
        rw [integral_norm_sq_eq_toReal_sq (hg_sc p₀ hp₀).1, (hg_sc p₀ hp₀).2]
      rw [hF_sc.2] at hcs_real
      rw [hg_eq] at hZ_bd
      calc ‖∫ x : ℝ, F_sc x * Z x‖
          ≤ (eLpNorm F 2 volume).toReal * (eLpNorm Z 2 volume).toReal := hcs_real
        _ ≤ (eLpNorm F 2 volume).toReal *
              (C_br * midpointL2DecayFactor m * (eLpNorm h_sc ⊤ volume).toReal *
                Real.sqrt (∑ p₀ ∈ D, (eLpNorm (G p₀) 2 volume).toReal ^ 2)) :=
            mul_le_mul_of_nonneg_left hZ_bd ENNReal.toReal_nonneg
        _ ≤ (eLpNorm F 2 volume).toReal *
              (C_br * midpointL2DecayFactor m * (eLpNorm h ⊤ volume).toReal *
                Real.sqrt (∑ p₀ ∈ D, (eLpNorm (G p₀) 2 volume).toReal ^ 2)) := by
            have hfac_nn : 0 ≤ C_br * midpointL2DecayFactor m :=
              mul_nonneg hC_br_nn (midpointL2DecayFactor_pos m).le
            gcongr
        _ = C_br * midpointL2DecayFactor m * (eLpNorm F 2 volume).toReal *
              Real.sqrt (∑ p₀ ∈ D, (eLpNorm (G p₀) 2 volume).toReal ^ 2) *
              (eLpNorm h ⊤ volume).toReal := by ring
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hnorm_le).trans_eq ?_
    have hfac_nn : 0 ≤ C_br * midpointL2DecayFactor m :=
      mul_nonneg hC_br_nn (midpointL2DecayFactor_pos m).le
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hfac_nn,
      ENNReal.ofReal_toReal hF_mem.eLpNorm_lt_top.ne,
      ENNReal.ofReal_toReal hh.eLpNorm_lt_top.ne]
    congr 2
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun p₀ hp₀ ↦ ?_
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hG_mem p₀ hp₀).eLpNorm_lt_top.ne]
  rw [hpiece_eq]
  calc ‖(∫ x : ℝ, F_sc x * ∑ p₀ ∈ D, convOp (GH_sc p₀)
            (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) true (-v)) x) +
          (∫ x : ℝ, F_sc x * ∑ p₀ ∈ D, convOp (GH_sc p₀)
            (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) false (-v)) x)‖ₑ
      ≤ ‖∫ x : ℝ, F_sc x * ∑ p₀ ∈ D, convOp (GH_sc p₀)
            (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) true (-v)) x‖ₑ +
        ‖∫ x : ℝ, F_sc x * ∑ p₀ ∈ D, convOp (GH_sc p₀)
            (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) false (-v)) x‖ₑ :=
        eNorm_add_le _ _
    _ ≤ ENNReal.ofReal (C_br * midpointL2DecayFactor m) *
            eLpNorm F 2 volume *
            (∑ p₀ ∈ D, eLpNorm (G p₀) 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
            eLpNorm h ⊤ volume +
          ENNReal.ofReal (C_br * midpointL2DecayFactor m) *
            eLpNorm F 2 volume *
            (∑ p₀ ∈ D, eLpNorm (G p₀) 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
            eLpNorm h ⊤ volume := add_le_add (hbranch_bd true) (hbranch_bd false)
    _ = ENNReal.ofReal (2 * C_br * midpointL2DecayFactor m) *
          eLpNorm F 2 volume *
          (∑ p₀ ∈ D, eLpNorm (G p₀) 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
          eLpNorm h ⊤ volume := by
        rw [show 2 * C_br * midpointL2DecayFactor m =
            2 * (C_br * midpointL2DecayFactor m) by ring,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

end SingleScaleDecay

end PaperLib.MeasureTheory
