/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.WavePacket
public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.WavePacketOrthogonality
public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.OscillatoryKernel

import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.FourierMultiplier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Oscillatory $T T^*$ Branch $L^2$ Decay

This module combines the Fourier-multiplier Van der Corput decay bound (Bound 5A), the pairwise
off-diagonal kernel decay bound (Bound 5B), and the local unit-interval wave-packet orthogonality
estimate (Ingredient 4) to prove
`PaperLib.MeasureTheory.exists_integral_norm_sum_convOp_psiBranch_sq_le`: the uniform
$O(2^{-m/8})$ branch $T T^*$ $L^2$ estimate at the normalized scale.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section HelperLemmas

private lemma eNorm_conj (z : ℂ) : ‖starRingEnd ℂ z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]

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

private lemma fourierTransformPaper_comp_neg (K : ℝ → ℂ) (ξ : ℝ) :
    fourierTransformPaper (fun v : ℝ ↦ K (-v)) ξ = fourierTransformPaper K (-ξ) := by
  rw [fourierTransformPaper_def, fourierTransformPaper_def,
    ← integral_neg_eq_self (fun x : ℝ ↦ K (-x) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)))
      volume]
  congr 1 with x
  rw [neg_neg]
  congr 2
  push_cast; ring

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

/-- Off-diagonal Fubini bound for two branch convolutions `W₀ = F₀ * ψ₀(-·)` and
`W₁ = F₁ * ψ₁(-·)`. -/
private lemma eNorm_integral_convOp_mul_conj_le
    {F₀ F₁ ψ₀ ψ₁ : ℝ → ℂ}
    (hF₀ : MemLp F₀ 2 volume) (hF₁ : MemLp F₁ 2 volume)
    (hψ₀ : Integrable ψ₀ volume) (hψ₁ : Integrable ψ₁ volume) :
    ‖∫ u : ℝ, convOp F₀ (fun v ↦ ψ₀ (-v)) u *
        starRingEnd ℂ (convOp F₁ (fun v ↦ ψ₁ (-v)) u)‖ₑ ≤
      ∫⁻ x : ℝ, ∫⁻ x' : ℝ,
        ‖F₀ x‖ₑ * ‖F₁ x'‖ₑ *
          ‖∫ y : ℝ, ψ₀ y * starRingEnd ℂ (ψ₁ (y - (x - x')))‖ₑ := by
  let Φ : (ℝ × ℝ) × ℝ → ℂ := fun p ↦
    F₀ p.1.1 * ψ₀ (p.1.1 - p.2) *
      (starRingEnd ℂ (F₁ p.1.2) * starRingEnd ℂ (ψ₁ (p.1.2 - p.2)))
  have hΦ_meas : AEStronglyMeasurable Φ ((volume.prod volume).prod volume) := by
    have hq1 : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1)
        ((volume.prod volume).prod volume) volume :=
      Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
    have hq2 : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2)
        ((volume.prod volume).prod volume) volume :=
      Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst
    have hqsub1 : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 - p.2)
        ((volume.prod volume).prod volume) volume := by
      have hm : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 - p.2) :=
        (measurable_fst.comp measurable_fst).sub measurable_snd
      refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
      rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
      have h0 : ∀ q : ℝ × ℝ,
          volume (Prod.mk q ⁻¹' ((fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 - p.2) ⁻¹' s)) = 0 := fun q ↦ by
        change volume ((fun u : ℝ ↦ q.1 - u) ⁻¹' s) = 0
        rw [(Measure.measurePreserving_sub_left volume q.1).measure_preimage hs.nullMeasurableSet,
          hμs]
      simp_rw [h0, lintegral_zero]
    have hqsub2 : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 - p.2)
        ((volume.prod volume).prod volume) volume := by
      have hm : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 - p.2) :=
        (measurable_snd.comp measurable_fst).sub measurable_snd
      refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
      rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
      have h0 : ∀ q : ℝ × ℝ,
          volume (Prod.mk q ⁻¹' ((fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 - p.2) ⁻¹' s)) = 0 := fun q ↦ by
        change volume ((fun u : ℝ ↦ q.2 - u) ⁻¹' s) = 0
        rw [(Measure.measurePreserving_sub_left volume q.2).measure_preimage hs.nullMeasurableSet,
          hμs]
      simp_rw [h0, lintegral_zero]
    exact ((hF₀.aestronglyMeasurable.comp_quasiMeasurePreserving hq1).mul
      (hψ₀.aestronglyMeasurable.comp_quasiMeasurePreserving hqsub1)).mul
      (((Complex.continuous_conj.comp_aestronglyMeasurable
        hF₁.aestronglyMeasurable).comp_quasiMeasurePreserving hq2).mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable
        hψ₁.aestronglyMeasurable).comp_quasiMeasurePreserving hqsub2))
  have hqsub_swap :
      QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2 - p.1) (volume.prod volume) volume :=
    quasiMeasurePreserving_sub_volume.comp
      (Measure.measurePreserving_swap (μ := volume) (ν := volume)).quasiMeasurePreserving
  have hΦ_int : Integrable Φ ((volume.prod volume).prod volume) := by
    refine ⟨hΦ_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hΦ_meas.eNorm]
    have hinner : ∀ u : ℝ,
        (∫⁻ q : ℝ × ℝ, ‖Φ (q, u)‖ₑ ∂volume.prod volume) =
          (∫⁻ x : ℝ, ‖F₀ x‖ₑ * ‖ψ₀ (x - u)‖ₑ) *
            (∫⁻ x' : ℝ, ‖F₁ x'‖ₑ * ‖ψ₁ (x' - u)‖ₑ) := by
      intro u
      have hm1 : AEMeasurable (fun x : ℝ ↦ ‖F₀ x‖ₑ * ‖ψ₀ (x - u)‖ₑ) volume :=
        hF₀.aestronglyMeasurable.eNorm.mul
          (hψ₀.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
            (measurePreserving_sub_right_volume u).quasiMeasurePreserving)
      have hm2 : AEMeasurable (fun x' : ℝ ↦ ‖F₁ x'‖ₑ * ‖ψ₁ (x' - u)‖ₑ) volume :=
        hF₁.aestronglyMeasurable.eNorm.mul
          (hψ₁.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
            (measurePreserving_sub_right_volume u).quasiMeasurePreserving)
      have hm_prod : AEMeasurable (fun q : ℝ × ℝ ↦ ‖Φ (q, u)‖ₑ) (volume.prod volume) := by
        have heq : (fun q : ℝ × ℝ ↦ ‖Φ (q, u)‖ₑ) =
            fun q ↦ (‖F₀ q.1‖ₑ * ‖ψ₀ (q.1 - u)‖ₑ) * (‖F₁ q.2‖ₑ * ‖ψ₁ (q.2 - u)‖ₑ) := by
          ext ⟨x, x'⟩; simp [Φ]
        rw [heq]
        exact (hm1.comp_fst).mul (hm2.comp_snd)
      rw [lintegral_prod _ hm_prod]
      have heq_inner : ∀ x : ℝ,
          (∫⁻ x' : ℝ, ‖Φ ((x, x'), u)‖ₑ) =
            (‖F₀ x‖ₑ * ‖ψ₀ (x - u)‖ₑ) * ∫⁻ x' : ℝ, ‖F₁ x'‖ₑ * ‖ψ₁ (x' - u)‖ₑ := fun x ↦ by
        simp only [Φ, eNorm_mul, eNorm_conj]
        exact lintegral_const_mul'' _ hm2
      simp_rw [heq_inner]
      exact lintegral_mul_const'' _ hm1
    simp_rw [hinner]
    have hA₀_meas : AEMeasurable (fun u : ℝ ↦ ∫⁻ x : ℝ, ‖F₀ x‖ₑ * ‖ψ₀ (x - u)‖ₑ) volume :=
      ((hF₀.aestronglyMeasurable.eNorm.comp_snd).mul
        (hψ₀.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
          hqsub_swap)).lintegral_prod_right'
    have hA₁_meas : AEMeasurable (fun u : ℝ ↦ ∫⁻ x' : ℝ, ‖F₁ x'‖ₑ * ‖ψ₁ (x' - u)‖ₑ) volume :=
      ((hF₁.aestronglyMeasurable.eNorm.comp_snd).mul
        (hψ₁.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
          hqsub_swap)).lintegral_prod_right'
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hA₀_meas hA₁_meas
    refine lt_of_le_of_lt hcs (ENNReal.mul_lt_top ?_ ?_)
    · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      refine (lt_of_le_of_lt (lintegral_conv_sq_le hF₀.aestronglyMeasurable.eNorm
        hψ₀.aestronglyMeasurable.eNorm) (ENNReal.mul_lt_top ?_ ?_)).ne
      · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
          (hasFiniteIntegral_iff_eNorm.mp hψ₀.hasFiniteIntegral).ne
      · have h2 := eLpNorm_two_sq_eq_ofReal_integral hF₀
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          hF₀.aestronglyMeasurable] at h2
        simp only [ENNReal.toReal_ofNat, one_div] at h2
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one] at h2
        rw [h2]; exact ENNReal.ofReal_lt_top
    · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      refine (lt_of_le_of_lt (lintegral_conv_sq_le hF₁.aestronglyMeasurable.eNorm
        hψ₁.aestronglyMeasurable.eNorm) (ENNReal.mul_lt_top ?_ ?_)).ne
      · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
          (hasFiniteIntegral_iff_eNorm.mp hψ₁.hasFiniteIntegral).ne
      · have h2 := eLpNorm_two_sq_eq_ofReal_integral hF₁
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          hF₁.aestronglyMeasurable] at h2
        simp only [ENNReal.toReal_ofNat, one_div] at h2
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one] at h2
        rw [h2]; exact ENNReal.ofReal_lt_top
  have hW_eq : (∫ u : ℝ, convOp F₀ (fun v ↦ ψ₀ (-v)) u *
        starRingEnd ℂ (convOp F₁ (fun v ↦ ψ₁ (-v)) u)) =
      ∫ p : (ℝ × ℝ) × ℝ, Φ p ∂(volume.prod volume).prod volume := by
    rw [MeasureTheory.integral_prod_symm Φ hΦ_int]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have hprod_u : (∫ q : ℝ × ℝ, Φ (q, u) ∂volume.prod volume) =
        (∫ x : ℝ, F₀ x * ψ₀ (x - u)) *
          ∫ x' : ℝ, starRingEnd ℂ (F₁ x') * starRingEnd ℂ (ψ₁ (x' - u)) :=
      MeasureTheory.integral_prod_mul (fun x ↦ F₀ x * ψ₀ (x - u))
        (fun x' ↦ starRingEnd ℂ (F₁ x') * starRingEnd ℂ (ψ₁ (x' - u)))
    dsimp only
    rw [hprod_u]
    congr 1
    · rw [convOp_eq_integral_mul_sub]
      congr 1 with x; rw [neg_sub]
    · rw [convOp_eq_integral_mul_sub, ← integral_conj]
      congr 1 with x'; rw [map_mul, neg_sub]
  have hswap : (∫ p : (ℝ × ℝ) × ℝ, Φ p ∂(volume.prod volume).prod volume) =
      ∫ q : ℝ × ℝ, (F₀ q.1 * starRingEnd ℂ (F₁ q.2) *
        ∫ y : ℝ, ψ₀ y * starRingEnd ℂ (ψ₁ (y - (q.1 - q.2)))) ∂volume.prod volume := by
    rw [MeasureTheory.integral_prod Φ hΦ_int]
    refine integral_congr_ae (.of_forall fun ⟨x, x'⟩ ↦ ?_)
    have hfac : (fun u : ℝ ↦ Φ ((x, x'), u)) =
        fun u ↦ (F₀ x * starRingEnd ℂ (F₁ x')) *
          (ψ₀ (x - u) * starRingEnd ℂ (ψ₁ (x' - u))) := by
      ext u; dsimp [Φ]; ring
    dsimp only
    rw [hfac, integral_const_mul]
    congr 1
    rw [← integral_sub_left_eq_self (fun y : ℝ ↦ ψ₀ y * starRingEnd ℂ (ψ₁ (y - (x - x'))))
      volume x]
    congr 1 with u; congr 3; ring
  rw [hW_eq, hswap]
  have hint_q : Integrable (fun q : ℝ × ℝ ↦
      F₀ q.1 * starRingEnd ℂ (F₁ q.2) *
        ∫ y : ℝ, ψ₀ y * starRingEnd ℂ (ψ₁ (y - (q.1 - q.2)))) (volume.prod volume) := by
    have h1 := hΦ_int.integral_prod_left
    refine h1.congr (.of_forall fun ⟨x, x'⟩ ↦ ?_)
    have hfac : (fun u : ℝ ↦ Φ ((x, x'), u)) =
        fun u ↦ (F₀ x * starRingEnd ℂ (F₁ x')) *
          (ψ₀ (x - u) * starRingEnd ℂ (ψ₁ (x' - u))) := by
      ext u; dsimp [Φ]; ring
    dsimp only
    rw [hfac, integral_const_mul]
    congr 1
    rw [← integral_sub_left_eq_self (fun y : ℝ ↦ ψ₀ y * starRingEnd ℂ (ψ₁ (y - (x - x'))))
      volume x]
    congr 1 with u; congr 3; ring
  calc ‖∫ q : ℝ × ℝ, (F₀ q.1 * starRingEnd ℂ (F₁ q.2) *
          ∫ y : ℝ, ψ₀ y * starRingEnd ℂ (ψ₁ (y - (q.1 - q.2)))) ∂volume.prod volume‖ₑ
      ≤ ∫⁻ q : ℝ × ℝ, ‖F₀ q.1 * starRingEnd ℂ (F₁ q.2) *
          ∫ y : ℝ, ψ₀ y * starRingEnd ℂ (ψ₁ (y - (q.1 - q.2)))‖ₑ ∂volume.prod volume :=
        MeasureTheory.eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ x : ℝ, ∫⁻ x' : ℝ,
          ‖F₀ x‖ₑ * ‖F₁ x'‖ₑ *
            ‖∫ y : ℝ, ψ₀ y * starRingEnd ℂ (ψ₁ (y - (x - x')))‖ₑ := by
        rw [lintegral_prod _ hint_q.aestronglyMeasurable.eNorm]
        refine lintegral_congr fun x ↦ lintegral_congr fun x' ↦ ?_
        simp only [eNorm_mul, eNorm_conj]

end HelperLemmas

section BranchTTStar

/-- **Branch $T T^*$ $L^2$ decay estimate**: for any wave-packet cutoff `ϕh` and uniform curved
stationary-phase family `(rFam, rInvFam, ϕStarFam)`, there exists `C_br ≥ 0` such that for all
`j : ℤ`, `m : ℕ`, `ε : Bool`, `β ≠ 0` with `|β| ≤ 60`, `h ∈ L^∞`, and any family
`gFam : ℕ → ℝ → ℂ` with `gFam p₀ ∈ L²` (`p₀ ∈ dyadicIndexSet m`), the branch sum
`∑_{p₀ ∈ D_m} convOp (gFam p₀ * convOp h (rescaledFreqKernel ϕh β p₀)) (psiBranch ... (-·))`
satisfies the uniform `O(2^(-m/16))` $L^2$ decay bound. -/
theorem exists_integral_norm_sum_convOp_psiBranch_sq_le
    {ϕh : ℝ → ℂ} (hϕh : IsWavePacketCutoff ϕh)
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam) :
    ∃ C_br ≥ (0 : ℝ), ∀ (j : ℤ) (m : ℕ) (ε : Bool) {β : ℝ}, β ≠ 0 → |β| ≤ 60 →
      ∀ {h : ℝ → ℂ}, MemLp h ⊤ volume →
      ∀ {gFam : ℕ → ℝ → ℂ}, (∀ p₀ ∈ dyadicIndexSet m, MemLp (gFam p₀) 2 volume) →
        (∫ u : ℝ,
          ‖∑ p₀ ∈ dyadicIndexSet m,
            convOp (fun x ↦ gFam p₀ x * convOp h (rescaledFreqKernel ϕh β (p₀ : ℝ)) x)
              (fun v ↦ psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε (-v)) u‖ ^ 2) ≤
          (C_br * midpointL2DecayFactor m * (eLpNorm h ⊤ volume).toReal) ^ 2 *
            ∑ p₀ ∈ dyadicIndexSet m, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2 := by
  have hCγ : 1 < Cγ := hPhase.1
  obtain ⟨C₃, hC₃_nn, h5A⟩ := exists_norm_fourierTransformPaper_psiBranch_le hPhase
  obtain ⟨C₄, hC₄_nn, h5B⟩ := exists_norm_pairwiseKernel_le hPhase
  obtain ⟨C_loc, hC_loc_nn, h4⟩ := exists_sum_setIntegral_convOp_rescaledFreqKernel_sq_le hϕh
  let M_K : ℝ := ∫ y : ℝ, ‖invFourierTransformPaper ϕh y‖
  have hM_K_nn : 0 ≤ M_K := integral_nonneg fun _ ↦ norm_nonneg _
  let K_int : ℕ := Nat.ceil (2 * Cγ) + 1
  let K_fin : Finset ℤ := Finset.Icc (-(K_int : ℤ)) (K_int : ℤ)
  let C_near : ℝ := 3 * (C₃ * M_K) ^ 2
  let C_far : ℝ := 2 * (K_fin.card : ℝ) * C₄ * C_loc
  let C_br : ℝ := Real.sqrt (C_near + C_far)
  have hC_near_nn : 0 ≤ C_near := by dsimp [C_near]; positivity
  have hC_far_nn : 0 ≤ C_far := by dsimp [C_far]; positivity
  refine ⟨C_br, Real.sqrt_nonneg _, fun j m ε β hβ_ne hβ_le h hh gFam hg ↦ ?_⟩
  let D := dyadicIndexSet m
  let H : ℕ → ℝ → ℂ := fun p₀ ↦ convOp h (rescaledFreqKernel ϕh β (p₀ : ℝ))
  let GH : ℕ → ℝ → ℂ := fun p₀ x ↦ gFam p₀ x * H p₀ x
  let ψNeg : ℕ → ℝ → ℂ := fun p₀ v ↦
    psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε (-v)
  let W : ℕ → ℝ → ℂ := fun p₀ ↦ convOp (GH p₀) (ψNeg p₀)
  have hK_int : ∀ p₀ : ℕ, Integrable (rescaledFreqKernel ϕh β (p₀ : ℝ)) volume := fun p₀ ↦
    integrable_rescaledFreqKernel hϕh hβ_ne (p₀ : ℝ)
  have hH_bd : ∀ (p₀ : ℕ) (x : ℝ), ‖H p₀ x‖ ≤ M_K * (eLpNorm h ⊤ volume).toReal := fun p₀ x ↦ by
    have h1 := norm_convOp_le_of_memLp_top hh (hK_int p₀) x
    have h2 : (∫ y : ℝ, ‖rescaledFreqKernel ϕh β (p₀ : ℝ) y‖) = M_K := by
      rw [rescaledFreqKernel_def]
      exact integral_norm_invFourierTransformPaper_comp_affine ϕh hβ_ne (p₀ : ℝ)
    rwa [h2] at h1
  have hH_meas : ∀ p₀ : ℕ, AEStronglyMeasurable (H p₀) volume := fun p₀ ↦
    aestronglyMeasurable_convOp_of_memLp_top hh (hK_int p₀)
  have hGH_mem : ∀ p₀ ∈ D, MemLp (GH p₀) 2 volume := fun p₀ hp₀ ↦
    (memLp_mul_of_memLp_two_of_bound (hg p₀ hp₀) (hH_meas p₀)
      (mul_nonneg hM_K_nn ENNReal.toReal_nonneg) (hH_bd p₀)).1
  have hGH_norm : ∀ p₀ ∈ D,
      eLpNorm (GH p₀) 2 volume ≤
        ENNReal.ofReal (M_K * (eLpNorm h ⊤ volume).toReal) * eLpNorm (gFam p₀) 2 volume :=
    fun p₀ hp₀ ↦
      (memLp_mul_of_memLp_two_of_bound (hg p₀ hp₀) (hH_meas p₀)
        (mul_nonneg hM_K_nn ENNReal.toReal_nonneg) (hH_bd p₀)).2
  have hψ_int : ∀ p₀ ∈ D, Integrable (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε)
      volume := fun p₀ hp₀ ↦ (continuous_and_integrable_psiBranch hPhase j hp₀ ε).2
  have hψNeg_int : ∀ p₀ ∈ D, Integrable (ψNeg p₀) volume := fun p₀ hp₀ ↦
    (hψ_int p₀ hp₀).comp_neg
  have hW_mem : ∀ p₀ ∈ D, MemLp (W p₀) 2 volume := fun p₀ hp₀ ↦
    memLp_convOp_two (hGH_mem p₀ hp₀) (hψNeg_int p₀ hp₀)
  have hW_l2 : ∀ p₀ ∈ D,
      (∫ u : ℝ, ‖W p₀ u‖ ^ 2) ≤
        (C₃ * M_K * (eLpNorm h ⊤ volume).toReal) ^ 2 * (2 : ℝ) ^ (-(m : ℝ)) *
          ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2 := by
    intro p₀ hp₀
    have hft : ∀ ξ : ℝ, ‖fourierTransformPaper (ψNeg p₀) ξ‖ ≤ C₃ * (2 : ℝ) ^ (-(m : ℝ) / 2) :=
      fun ξ ↦ by
        rw [show fourierTransformPaper (ψNeg p₀) ξ =
            fourierTransformPaper (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε) (-ξ)
          from fourierTransformPaper_comp_neg _ ξ]
        exact h5A j m p₀ hp₀ ε (-ξ)
    have hle := eLpNorm_convOp_two_le_of_fourier_le (hGH_mem p₀ hp₀) (hψNeg_int p₀ hp₀) hft
    have hle2 : eLpNorm (W p₀) 2 volume ≤
        ENNReal.ofReal (C₃ * (2 : ℝ) ^ (-(m : ℝ) / 2) * (M_K * (eLpNorm h ⊤ volume).toReal)) *
          eLpNorm (gFam p₀) 2 volume := by
      rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact hle.trans (mul_le_mul_of_nonneg_left (hGH_norm p₀ hp₀) zero_le)
    have htoReal : (eLpNorm (W p₀) 2 volume).toReal ≤
        C₃ * (2 : ℝ) ^ (-(m : ℝ) / 2) * (M_K * (eLpNorm h ⊤ volume).toReal) *
          (eLpNorm (gFam p₀) 2 volume).toReal := by
      have hne : ENNReal.ofReal (C₃ * (2 : ℝ) ^ (-(m : ℝ) / 2) *
          (M_K * (eLpNorm h ⊤ volume).toReal)) * eLpNorm (gFam p₀) 2 volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg p₀ hp₀).eLpNorm_lt_top.ne
      have h1 := ENNReal.toReal_mono hne hle2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    rw [integral_norm_sq_eq_toReal_sq (hW_mem p₀ hp₀),
      integral_norm_sq_eq_toReal_sq (hg p₀ hp₀)]
    have hsq : (eLpNorm (W p₀) 2 volume).toReal ^ 2 ≤
        (C₃ * (2 : ℝ) ^ (-(m : ℝ) / 2) * (M_K * (eLpNorm h ⊤ volume).toReal) *
          (eLpNorm (gFam p₀) 2 volume).toReal) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
    have hrpow : ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; ring
    calc (eLpNorm (W p₀) 2 volume).toReal ^ 2
        ≤ (C₃ * (2 : ℝ) ^ (-(m : ℝ) / 2) * (M_K * (eLpNorm h ⊤ volume).toReal) *
            (eLpNorm (gFam p₀) 2 volume).toReal) ^ 2 := hsq
      _ = (C₃ * M_K * (eLpNorm h ⊤ volume).toReal) ^ 2 * ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 *
            (eLpNorm (gFam p₀) 2 volume).toReal ^ 2 := by ring
      _ = (C₃ * M_K * (eLpNorm h ⊤ volume).toReal) ^ 2 * (2 : ℝ) ^ (-(m : ℝ)) *
            (eLpNorm (gFam p₀) 2 volume).toReal ^ 2 := by rw [hrpow]
  -- Expand ‖∑_{p₀} W p₀‖² = ∑_{p₀, p₁} Re(W p₀ * conj (W p₁))
  have hprod_int : ∀ p₀ ∈ D, ∀ p₁ ∈ D,
      Integrable (fun u : ℝ ↦ W p₀ u * starRingEnd ℂ (W p₁ u)) volume := fun p₀ hp₀ p₁ hp₁ ↦
    (hW_mem p₀ hp₀).integrable_mul
      ((hW_mem p₁ hp₁).mono (Complex.continuous_conj.comp_aestronglyMeasurable
        (hW_mem p₁ hp₁).aestronglyMeasurable) (.of_forall fun u ↦ (Complex.norm_conj (W p₁ u)).le))
  have hexpand : (∫ u : ℝ, ‖∑ p₀ ∈ D, W p₀ u‖ ^ 2) ≤
      ∑ p₀ ∈ D, ∑ p₁ ∈ D, ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ := by
    have hpt : ∀ u : ℝ, ‖∑ p₀ ∈ D, W p₀ u‖ ^ 2 =
        (∑ p₀ ∈ D, ∑ p₁ ∈ D, W p₀ u * starRingEnd ℂ (W p₁ u)).re := fun u ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        ← Complex.mul_conj, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hpt]
    have hsum_int : Integrable (fun u : ℝ ↦ ∑ p₀ ∈ D, ∑ p₁ ∈ D, W p₀ u * starRingEnd ℂ (W p₁ u))
        volume :=
      integrable_finsetSum D fun p₀ hp₀ ↦
        integrable_finsetSum D fun p₁ hp₁ ↦ hprod_int p₀ hp₀ p₁ hp₁
    simp_rw [← Complex.reCLM_apply]
    rw [Complex.reCLM.integral_comp_comm hsum_int, Complex.reCLM_apply]
    rw [integral_finsetSum D (fun p₀ hp₀ ↦ integrable_finsetSum D fun p₁ hp₁ ↦
      hprod_int p₀ hp₀ p₁ hp₁)]
    have hinner_eq : (∑ p₀ ∈ D, ∫ u : ℝ, ∑ p₁ ∈ D, W p₀ u * starRingEnd ℂ (W p₁ u)) =
        ∑ p₀ ∈ D, ∑ p₁ ∈ D, ∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u) :=
      Finset.sum_congr rfl fun p₀ hp₀ ↦ integral_finsetSum D fun p₁ hp₁ ↦ hprod_int p₀ hp₀ p₁ hp₁
    rw [hinner_eq]
    calc (∑ p₀ ∈ D, ∑ p₁ ∈ D, ∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)).re
        ≤ ‖∑ p₀ ∈ D, ∑ p₁ ∈ D, ∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ p₀ ∈ D, ‖∑ p₁ ∈ D, ∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ := norm_sum_le _ _
      _ ≤ ∑ p₀ ∈ D, ∑ p₁ ∈ D, ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ :=
          Finset.sum_le_sum fun p₀ _ ↦ norm_sum_le _ _
  -- Split double sum at Δ = 2^(3m/4)
  let Δ : ℝ := (2 : ℝ) ^ (3 * (m : ℝ) / 4)
  have hΔ_ge1 : 1 ≤ Δ := Real.one_le_rpow one_le_two (by positivity)
  have hsplit_sum :
      (∑ p₀ ∈ D, ∑ p₁ ∈ D, ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖) =
        (∑ p₀ ∈ D, ∑ p₁ ∈ D,
          if |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ then ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0) +
        (∑ p₀ ∈ D, ∑ p₁ ∈ D,
          if Δ < |(p₀ : ℝ) - (p₁ : ℝ)| then ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    by_cases hle : |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  -- Near-diagonal bound via pointwise AM-GM + Bound 5A
  have hnear :
      (∑ p₀ ∈ D, ∑ p₁ ∈ D,
          if |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ then ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0) ≤
        C_near * (2 : ℝ) ^ (-(m : ℝ) / 8) * (eLpNorm h ⊤ volume).toReal ^ 2 *
          ∑ p₀ ∈ D, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2 := by
    have hamgm : ∀ p₀ ∈ D, ∀ p₁ ∈ D,
        ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ ≤
          ((∫ u : ℝ, ‖W p₀ u‖ ^ 2) + (∫ u : ℝ, ‖W p₁ u‖ ^ 2)) / 2 := by
      intro p₀ hp₀ p₁ hp₁
      have h0 : Integrable (fun u : ℝ ↦ ‖W p₀ u‖ ^ 2) volume := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (hW_mem p₀ hp₀).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
      have h1 : Integrable (fun u : ℝ ↦ ‖W p₁ u‖ ^ 2) volume := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (hW_mem p₁ hp₁).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
      calc ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖
          ≤ ∫ u : ℝ, ‖W p₀ u * starRingEnd ℂ (W p₁ u)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, (‖W p₀ u‖ ^ 2 + ‖W p₁ u‖ ^ 2) / 2 := by
            refine integral_mono (hprod_int p₀ hp₀ p₁ hp₁).norm ((h0.add h1).div_const 2) fun u ↦ ?_
            rw [norm_mul, Complex.norm_conj]
            nlinarith [sq_nonneg (‖W p₀ u‖ - ‖W p₁ u‖)]
        _ = ((∫ u : ℝ, ‖W p₀ u‖ ^ 2) + (∫ u : ℝ, ‖W p₁ u‖ ^ 2)) / 2 := by
            rw [integral_div, integral_add h0 h1]
    have hcard : ∀ p₀ ∈ D,
        ((D.filter (fun p₁ : ℕ ↦ |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ)).card : ℝ) ≤ 3 * Δ := by
      intro p₀ _
      let k : ℕ := Nat.floor Δ
      have hsub : D.filter (fun p₁ : ℕ ↦ |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ) ⊆
          Finset.Icc (p₀ - k) (p₀ + k) := by
        intro p₁ hp₁
        rw [Finset.mem_filter] at hp₁
        rw [Finset.mem_Icc]
        have hab := abs_le.mp hp₁.2
        have h1 : p₁ ≤ p₀ + k := by
          have : (p₁ : ℝ) - (p₀ : ℝ) ≤ Δ := by linarith
          by_cases hle : p₁ ≤ p₀
          · omega
          · have hnat : ((p₁ - p₀ : ℕ) : ℝ) ≤ Δ := by
              rw [Nat.cast_sub (le_of_not_ge hle)]; linarith
            have hk : p₁ - p₀ ≤ k := Nat.le_floor hnat
            omega
        have h2 : p₀ - k ≤ p₁ := by
          by_cases hle : p₀ ≤ p₁
          · omega
          · have hnat : ((p₀ - p₁ : ℕ) : ℝ) ≤ Δ := by
              rw [Nat.cast_sub (le_of_not_ge hle)]; linarith
            have hk : p₀ - p₁ ≤ k := Nat.le_floor hnat
            omega
        exact ⟨h2, h1⟩
      have hc1 : (D.filter (fun p₁ : ℕ ↦ |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ)).card ≤ 2 * k + 1 := by
        calc (D.filter (fun p₁ : ℕ ↦ |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ)).card
            ≤ (Finset.Icc (p₀ - k) (p₀ + k)).card := Finset.card_le_card hsub
          _ = p₀ + k + 1 - (p₀ - k) := Nat.card_Icc _ _
          _ ≤ 2 * k + 1 := by omega
      have hk_le : (k : ℝ) ≤ Δ := Nat.floor_le (by linarith)
      calc ((D.filter (fun p₁ : ℕ ↦ |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ)).card : ℝ)
          ≤ (2 * k + 1 : ℕ) := by exact_mod_cast hc1
        _ = 2 * (k : ℝ) + 1 := by push_cast; ring
        _ ≤ 2 * Δ + 1 := by linarith
        _ ≤ 3 * Δ := by linarith
    have hstep1 :
        (∑ p₀ ∈ D, ∑ p₁ ∈ D,
          if |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ then ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0) ≤
        ∑ p₀ ∈ D, ∑ p₁ ∈ D,
          if |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ then
            ((∫ u : ℝ, ‖W p₀ u‖ ^ 2) + (∫ u : ℝ, ‖W p₁ u‖ ^ 2)) / 2 else 0 := by
      refine Finset.sum_le_sum fun p₀ hp₀ ↦ Finset.sum_le_sum fun p₁ hp₁ ↦ ?_
      split_ifs
      · exact hamgm p₀ hp₀ p₁ hp₁
      · exact le_rfl
    have hstep2 :
        (∑ p₀ ∈ D, ∑ p₁ ∈ D,
          if |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ then
            ((∫ u : ℝ, ‖W p₀ u‖ ^ 2) + (∫ u : ℝ, ‖W p₁ u‖ ^ 2)) / 2 else 0) =
        ∑ p₀ ∈ D, ((D.filter (fun p₁ : ℕ ↦ |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ)).card : ℝ) *
          (∫ u : ℝ, ‖W p₀ u‖ ^ 2) := by
      have hsplit : ∀ p₀ p₁ : ℕ,
          (if |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ then
            ((∫ u : ℝ, ‖W p₀ u‖ ^ 2) + (∫ u : ℝ, ‖W p₁ u‖ ^ 2)) / 2 else 0) =
          (if |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ then (∫ u : ℝ, ‖W p₀ u‖ ^ 2) / 2 else 0) +
          (if |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ then (∫ u : ℝ, ‖W p₁ u‖ ^ 2) / 2 else 0) := by
        intro p₀ p₁; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsym : (∑ p₀ ∈ D, ∑ p₁ ∈ D,
            if |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ then (∫ u : ℝ, ‖W p₁ u‖ ^ 2) / 2 else 0) =
          ∑ p₀ ∈ D, ∑ p₁ ∈ D,
            if |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ then (∫ u : ℝ, ‖W p₀ u‖ ^ 2) / 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₀ _ ↦ ?_
        rw [abs_sub_comm]
      rw [hsym, ← two_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    have hpow_le : Δ * (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(m : ℝ) / 8) := by
      dsimp [Δ]
      rw [← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    calc (∑ p₀ ∈ D, ∑ p₁ ∈ D,
            if |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ then ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0)
        ≤ ∑ p₀ ∈ D, ((D.filter (fun p₁ : ℕ ↦ |(p₀ : ℝ) - (p₁ : ℝ)| ≤ Δ)).card : ℝ) *
            (∫ u : ℝ, ‖W p₀ u‖ ^ 2) := hstep1.trans_eq hstep2
      _ ≤ ∑ p₀ ∈ D, (3 * Δ) *
            ((C₃ * M_K * (eLpNorm h ⊤ volume).toReal) ^ 2 * (2 : ℝ) ^ (-(m : ℝ)) *
              ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2) := by
          refine Finset.sum_le_sum fun p₀ hp₀ ↦
            mul_le_mul (hcard p₀ hp₀) (hW_l2 p₀ hp₀) (integral_nonneg fun _ ↦ sq_nonneg _)
              (by positivity)
      _ = (3 * (C₃ * M_K) ^ 2) * (Δ * (2 : ℝ) ^ (-(m : ℝ))) *
            (eLpNorm h ⊤ volume).toReal ^ 2 * ∑ p₀ ∈ D, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₀ _ ↦ by ring
      _ ≤ C_near * (2 : ℝ) ^ (-(m : ℝ) / 8) * (eLpNorm h ⊤ volume).toReal ^ 2 *
            ∑ p₀ ∈ D, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2 := by
          dsimp [C_near]
          have hsum_nn : 0 ≤ ∑ p₀ ∈ D, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
          gcongr
  -- Far-off-diagonal bound via Fubini + Bound 5B + unit-interval decomposition + Ingredient 4
  have hfar :
      (∑ p₀ ∈ D, ∑ p₁ ∈ D,
          if Δ < |(p₀ : ℝ) - (p₁ : ℝ)| then ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0) ≤
        C_far * (2 : ℝ) ^ (-(m : ℝ) / 8) * (eLpNorm h ⊤ volume).toReal ^ 2 *
          ∑ p₀ ∈ D, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2 := by
    let S : ℝ → ℝ≥0∞ := fun x ↦ ∑ p₀ ∈ D, ‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ
    let ind : ℝ → ℝ≥0∞ := Set.indicator {w : ℝ | |w| < 2 * Cγ} (fun _ ↦ 1)
    have hfar_enorm :
        ENNReal.ofReal (∑ p₀ ∈ D, ∑ p₁ ∈ D,
          if Δ < |(p₀ : ℝ) - (p₁ : ℝ)| then ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0) ≤
        ENNReal.ofReal (C₄ * (2 : ℝ) ^ (-(m : ℝ) / 8)) *
          ∫⁻ x : ℝ, ∫⁻ x' : ℝ, S x * S x' * ind (x - x') := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> positivity)]
      have hsum_inner : ∀ p₀ ∈ D,
          ENNReal.ofReal (∑ p₁ ∈ D, if Δ < |(p₀ : ℝ) - (p₁ : ℝ)| then
            ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0) =
          ∑ p₁ ∈ D, ENNReal.ofReal (if Δ < |(p₀ : ℝ) - (p₁ : ℝ)| then
            ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0) :=
        fun p₀ _ ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by split_ifs <;> positivity
      rw [Finset.sum_congr rfl hsum_inner]
      have hterm : ∀ p₀ ∈ D, ∀ p₁ ∈ D,
          ENNReal.ofReal (if Δ < |(p₀ : ℝ) - (p₁ : ℝ)| then
            ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0) ≤
          ENNReal.ofReal (C₄ * (2 : ℝ) ^ (-(m : ℝ) / 8)) *
            ∫⁻ x : ℝ, ∫⁻ x' : ℝ,
              (‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) * (‖gFam p₁ x'‖ₑ * ‖H p₁ x'‖ₑ) * ind (x - x') := by
        intro p₀ hp₀ p₁ hp₁
        by_cases hgt : Δ < |(p₀ : ℝ) - (p₁ : ℝ)|
        · simp only [hgt, ↓reduceIte]; rw [ofReal_norm]
          have hne : p₀ ≠ p₁ := fun heq ↦ by
            subst heq; simp only [sub_self, abs_zero] at hgt; linarith
          have hfub := eNorm_integral_convOp_mul_conj_le (hGH_mem p₀ hp₀) (hGH_mem p₁ hp₁)
            (hψ_int p₀ hp₀) (hψ_int p₁ hp₁)
          have hker_bd : ∀ w : ℝ,
              ‖∫ y : ℝ, psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε y *
                  starRingEnd ℂ
                    (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₁ : ℝ) ε (y - w))‖ₑ ≤
                ENNReal.ofReal (C₄ * (2 : ℝ) ^ (-(m : ℝ) / 8)) * ind w := by
            intro w
            rw [← pairwiseKernel_def]
            by_cases hw : |w| < 2 * Cγ
            · rw [show ind w = 1 by exact Set.indicator_of_mem hw _, mul_one,
                ← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              have h5 := h5B j m p₀ hp₀ p₁ hp₁ hne ε w
              have hrpow_le : |(p₀ : ℝ) - (p₁ : ℝ)| ^ (-(3 : ℝ) / 2) ≤ Δ ^ (-(3 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_nonpos (by linarith) hgt.le (by norm_num)
              have hpow_eq : (2 : ℝ) ^ m * Δ ^ (-(3 : ℝ) / 2) = (2 : ℝ) ^ (-(m : ℝ) / 8) := by
                dsimp [Δ]
                rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul two_pos.le,
                  ← Real.rpow_add two_pos]
                congr 1; ring
              calc ‖pairwiseKernel (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) (p₁ : ℝ) ε w‖
                  ≤ C₄ * (2 : ℝ) ^ m * |(p₀ : ℝ) - (p₁ : ℝ)| ^ (-(3 : ℝ) / 2) := h5
                _ ≤ C₄ * (2 : ℝ) ^ m * Δ ^ (-(3 : ℝ) / 2) := by gcongr
                _ = C₄ * ((2 : ℝ) ^ m * Δ ^ (-(3 : ℝ) / 2)) := by ring
                _ = C₄ * (2 : ℝ) ^ (-(m : ℝ) / 8) := by rw [hpow_eq]
            · push Not at hw
              rw [pairwiseKernel_eq_zero_of_two_mul_le hPhase j hp₀ hp₁ ε hw, eNorm_zero]
              exact zero_le
          calc ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ₑ
              ≤ ∫⁻ x : ℝ, ∫⁻ x' : ℝ,
                  ‖GH p₀ x‖ₑ * ‖GH p₁ x'‖ₑ *
                    (ENNReal.ofReal (C₄ * (2 : ℝ) ^ (-(m : ℝ) / 8)) * ind (x - x')) :=
                hfub.trans (lintegral_mono fun x ↦ lintegral_mono fun x' ↦
                  mul_le_mul_of_nonneg_left (hker_bd (x - x')) zero_le)
            _ = ∫⁻ x : ℝ, ∫⁻ x' : ℝ,
                  ENNReal.ofReal (C₄ * (2 : ℝ) ^ (-(m : ℝ) / 8)) *
                    ((‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) * (‖gFam p₁ x'‖ₑ * ‖H p₁ x'‖ₑ) * ind (x - x')) := by
                refine lintegral_congr fun x ↦ lintegral_congr fun x' ↦ ?_
                simp only [GH, eNorm_mul]; ring
            _ = ENNReal.ofReal (C₄ * (2 : ℝ) ^ (-(m : ℝ) / 8)) *
                  ∫⁻ x : ℝ, ∫⁻ x' : ℝ,
                    (‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) * (‖gFam p₁ x'‖ₑ * ‖H p₁ x'‖ₑ) * ind (x - x') := by
                simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        · simp only [hgt, ↓reduceIte, ENNReal.ofReal_zero]; exact zero_le
      calc ∑ p₀ ∈ D, ∑ p₁ ∈ D,
              ENNReal.ofReal (if Δ < |(p₀ : ℝ) - (p₁ : ℝ)| then
                ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0)
          ≤ ∑ p₀ ∈ D, ∑ p₁ ∈ D,
              ENNReal.ofReal (C₄ * (2 : ℝ) ^ (-(m : ℝ) / 8)) *
                ∫⁻ x : ℝ, ∫⁻ x' : ℝ,
                  (‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) * (‖gFam p₁ x'‖ₑ * ‖H p₁ x'‖ₑ) * ind (x - x') :=
            Finset.sum_le_sum fun p₀ hp₀ ↦ Finset.sum_le_sum fun p₁ hp₁ ↦ hterm p₀ hp₀ p₁ hp₁
        _ = ENNReal.ofReal (C₄ * (2 : ℝ) ^ (-(m : ℝ) / 8)) *
              ∑ p₀ ∈ D, ∑ p₁ ∈ D,
                ∫⁻ x : ℝ, ∫⁻ x' : ℝ,
                  (‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) * (‖gFam p₁ x'‖ₑ * ‖H p₁ x'‖ₑ) * ind (x - x') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p₀ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ENNReal.ofReal (C₄ * (2 : ℝ) ^ (-(m : ℝ) / 8)) *
              ∫⁻ x : ℝ, ∫⁻ x' : ℝ, S x * S x' * ind (x - x') := by
            congr 1
            have hmeas_term : ∀ p₀ ∈ D, ∀ p₁ ∈ D, ∀ x : ℝ,
                AEMeasurable (fun x' : ℝ ↦
                  (‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) * (‖gFam p₁ x'‖ₑ * ‖H p₁ x'‖ₑ) * ind (x - x'))
                  volume := fun p₀ hp₀ p₁ hp₁ x ↦ by
              have hind_m : Measurable (fun x' : ℝ ↦ ind (x - x')) :=
                (measurable_const.indicator
                  (isOpen_lt continuous_abs continuous_const).measurableSet).comp
                  (measurable_const.sub measurable_id)
              exact (aemeasurable_const.mul ((hg p₁ hp₁).aestronglyMeasurable.eNorm.mul
                (hH_meas p₁).eNorm)).mul hind_m.aemeasurable
            have hmeas_outer : ∀ p₀ ∈ D, ∀ p₁ ∈ D,
                AEMeasurable (fun x : ℝ ↦ ∫⁻ x' : ℝ,
                  (‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) * (‖gFam p₁ x'‖ₑ * ‖H p₁ x'‖ₑ) * ind (x - x'))
                  volume := fun p₀ hp₀ p₁ hp₁ ↦ by
              have hind_prod : Measurable (fun q : ℝ × ℝ ↦ ind (q.1 - q.2)) :=
                (measurable_const.indicator
                  (isOpen_lt continuous_abs continuous_const).measurableSet).comp
                  (measurable_fst.sub measurable_snd)
              exact ((((hg p₀ hp₀).aestronglyMeasurable.eNorm.mul
                (hH_meas p₀).eNorm).comp_fst).mul
                (((hg p₁ hp₁).aestronglyMeasurable.eNorm.mul
                  (hH_meas p₁).eNorm).comp_snd) |>.mul hind_prod.aemeasurable).lintegral_prod_right'
            have h1 : ∀ p₀ ∈ D,
                (∑ p₁ ∈ D, ∫⁻ x : ℝ, ∫⁻ x' : ℝ,
                  (‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) * (‖gFam p₁ x'‖ₑ * ‖H p₁ x'‖ₑ) * ind (x - x')) =
                ∫⁻ x : ℝ, ∫⁻ x' : ℝ,
                  (‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) * S x' * ind (x - x') := fun p₀ hp₀ ↦ by
              rw [← lintegral_finsetSum' D (fun p₁ hp₁ ↦ hmeas_outer p₀ hp₀ p₁ hp₁)]
              refine lintegral_congr fun x ↦ ?_
              rw [← lintegral_finsetSum' D (fun p₁ hp₁ ↦ hmeas_term p₀ hp₀ p₁ hp₁ x)]
              refine lintegral_congr fun x' ↦ ?_
              dsimp [S]
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_congr rfl h1]
            have hmeas_outer' : ∀ p₀ ∈ D,
                AEMeasurable (fun x : ℝ ↦ ∫⁻ x' : ℝ,
                  (‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) * S x' * ind (x - x')) volume := fun p₀ hp₀ ↦ by
              have hind_prod : Measurable (fun q : ℝ × ℝ ↦ ind (q.1 - q.2)) :=
                (measurable_const.indicator
                  (isOpen_lt continuous_abs continuous_const).measurableSet).comp
                  (measurable_fst.sub measurable_snd)
              have hS_m : AEMeasurable S volume :=
                Finset.aemeasurable_fun_sum D fun p₁ hp₁ ↦
                  (hg p₁ hp₁).aestronglyMeasurable.eNorm.mul (hH_meas p₁).eNorm
              exact ((((hg p₀ hp₀).aestronglyMeasurable.eNorm.mul
                (hH_meas p₀).eNorm).comp_fst).mul hS_m.comp_snd |>.mul
                hind_prod.aemeasurable).lintegral_prod_right'
            rw [← lintegral_finsetSum' D hmeas_outer']
            refine lintegral_congr fun x ↦ ?_
            have hmeas_inner' : ∀ p₀ ∈ D,
                AEMeasurable (fun x' : ℝ ↦
                  (‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) * S x' * ind (x - x')) volume := fun p₀ hp₀ ↦ by
              have hind_m : Measurable (fun x' : ℝ ↦ ind (x - x')) :=
                (measurable_const.indicator
                  (isOpen_lt continuous_abs continuous_const).measurableSet).comp
                  (measurable_const.sub measurable_id)
              have hS_m : AEMeasurable S volume :=
                Finset.aemeasurable_fun_sum D fun p₁ hp₁ ↦
                  (hg p₁ hp₁).aestronglyMeasurable.eNorm.mul (hH_meas p₁).eNorm
              exact (aemeasurable_const.mul hS_m).mul hind_m.aemeasurable
            rw [← lintegral_finsetSum' D hmeas_inner']
            refine lintegral_congr fun x' ↦ ?_
            dsimp [S]
            rw [Finset.sum_mul, Finset.sum_mul]
    -- Unit-interval decomposition of ∫⁻ x, ∫⁻ x', S x * S x' * ind (x - x')
    let I : ℤ → Set ℝ := fun n ↦ Set.Ico (n : ℝ) ((n : ℝ) + 1)
    have hI_meas : ∀ n : ℤ, MeasurableSet (I n) := fun _ ↦ measurableSet_Ico
    have hI_disj : Pairwise (Function.onFun Disjoint I) := by
      intro n₁ n₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      have h1 : Int.floor x = n₁ := Int.floor_eq_iff.mpr hx1
      have h2 : Int.floor x = n₂ := Int.floor_eq_iff.mpr hx2
      exact hne (h1.symm.trans h2)
    have hI_univ : (⋃ n : ℤ, I n) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨Int.floor x, Int.floor_le x, Int.lt_floor_add_one x⟩
    let B : ℤ → ℝ≥0∞ := fun n ↦ ∫⁻ x in I n, S x
    have hB_sq : ∀ n : ℤ,
        B n ^ (2 : ℝ) ≤
          ENNReal.ofReal (C_loc * (eLpNorm h ⊤ volume).toReal ^ 2) *
            ∑ p₀ ∈ D, ∫⁻ x in I n, ‖gFam p₀ x‖ₑ ^ (2 : ℝ) := by
      intro n
      have hB_le : B n ≤
          ∑ p₀ ∈ D,
            (∫⁻ x in I n, ‖gFam p₀ x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
              (∫⁻ x in I n, ‖H p₀ x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        dsimp [B, S]
        rw [lintegral_finsetSum' (f := fun p₀ x ↦ ‖gFam p₀ x‖ₑ * ‖H p₀ x‖ₑ) D fun p₀ hp₀ ↦
          ((hg p₀ hp₀).aestronglyMeasurable.eNorm.mul (hH_meas p₀).eNorm).restrict]
        refine Finset.sum_le_sum fun p₀ hp₀ ↦ ?_
        simpa only [one_div, Pi.mul_apply] using ENNReal.lintegral_mul_le_Lp_mul_Lq
          (volume.restrict (I n)) Real.HolderConjugate.two_two
          (hg p₀ hp₀).aestronglyMeasurable.eNorm.restrict (hH_meas p₀).eNorm.restrict
      have hcs := ENNReal.inner_le_Lp_mul_Lq D
        (fun p₀ ↦ (∫⁻ x in I n, ‖gFam p₀ x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2))
        (fun p₀ ↦ (∫⁻ x in I n, ‖H p₀ x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2))
        Real.HolderConjugate.two_two
      have hB_cs := hB_le.trans hcs
      have hsq := ENNReal.rpow_le_rpow hB_cs (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one, ENNReal.rpow_one] at hsq
      simp_rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
      have hH_loc : (∑ p₀ ∈ D, ∫⁻ x in I n, ‖H p₀ x‖ₑ ^ (2 : ℝ)) ≤
          ENNReal.ofReal (C_loc * (eLpNorm h ⊤ volume).toReal ^ 2) := by
        have heq_p : ∀ p₀ ∈ D,
            (∫⁻ x in I n, ‖H p₀ x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal (∫ x in I n, ‖H p₀ x‖ ^ 2) := by
          intro p₀ _
          have hint_H : IntegrableOn (fun x : ℝ ↦ ‖H p₀ x‖ ^ 2) (I n) volume := by
            have hvol : volume (I n) < ⊤ := by
              rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
            have hconst : IntegrableOn (fun _ : ℝ ↦ (M_K * (eLpNorm h ⊤ volume).toReal) ^ 2)
                (I n) volume := integrableOn_const hvol.ne
            refine hconst.mono' (((hH_meas p₀).norm.pow 2).restrict) (.of_forall fun x ↦ ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hH_bd p₀ x) 2
          rw [ofReal_integral_eq_lintegral_ofReal hint_H (.of_forall fun _ ↦ sq_nonneg _)]
          refine lintegral_congr fun x ↦ ?_
          rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [Finset.sum_congr rfl heq_p,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (h4 hβ_ne hβ_le m n hh)
      calc B n ^ (2 : ℝ)
          ≤ (∑ p₀ ∈ D, ∫⁻ x in I n, ‖gFam p₀ x‖ₑ ^ (2 : ℝ)) *
              (∑ p₀ ∈ D, ∫⁻ x in I n, ‖H p₀ x‖ₑ ^ (2 : ℝ)) := hsq
        _ ≤ (∑ p₀ ∈ D, ∫⁻ x in I n, ‖gFam p₀ x‖ₑ ^ (2 : ℝ)) *
              ENNReal.ofReal (C_loc * (eLpNorm h ⊤ volume).toReal ^ 2) :=
            mul_le_mul_of_nonneg_left hH_loc zero_le
        _ = ENNReal.ofReal (C_loc * (eLpNorm h ⊤ volume).toReal ^ 2) *
              ∑ p₀ ∈ D, ∫⁻ x in I n, ‖gFam p₀ x‖ₑ ^ (2 : ℝ) := mul_comm _ _
    have hSS_le : (∫⁻ x : ℝ, ∫⁻ x' : ℝ, S x * S x' * ind (x - x')) ≤
        ENNReal.ofReal (2 * (K_fin.card : ℝ) * C_loc * (eLpNorm h ⊤ volume).toReal ^ 2) *
          ∑ p₀ ∈ D, eLpNorm (gFam p₀) 2 volume ^ (2 : ℝ) := by
      have hdecomp_x : (∫⁻ x : ℝ, ∫⁻ x' : ℝ, S x * S x' * ind (x - x')) =
          ∑' n : ℤ, ∑' n' : ℤ, ∫⁻ x in I n, ∫⁻ x' in I n', S x * S x' * ind (x - x') := by
        rw [← setLIntegral_univ, ← hI_univ, lintegral_iUnion hI_meas hI_disj]
        refine tsum_congr fun n ↦ ?_
        have hdecomp_x' : ∀ x : ℝ, (∫⁻ x' : ℝ, S x * S x' * ind (x - x')) =
            ∑' n' : ℤ, ∫⁻ x' in I n', S x * S x' * ind (x - x') := fun x ↦ by
          rw [← setLIntegral_univ, ← hI_univ, lintegral_iUnion hI_meas hI_disj]
        simp_rw [hdecomp_x']
        have hS_m : AEMeasurable S volume :=
          Finset.aemeasurable_fun_sum D fun p₁ hp₁ ↦
            (hg p₁ hp₁).aestronglyMeasurable.eNorm.mul (hH_meas p₁).eNorm
        have hind_prod : Measurable (fun q : ℝ × ℝ ↦ ind (q.1 - q.2)) :=
          (measurable_const.indicator
            (isOpen_lt continuous_abs continuous_const).measurableSet).comp
            (measurable_fst.sub measurable_snd)
        refine lintegral_tsum fun n' ↦ ?_
        exact (((hS_m.restrict (s := I n)).comp_fst.mul
          (hS_m.restrict (s := I n')).comp_snd).mul
          hind_prod.aemeasurable).lintegral_prod_right'
      have hband : ∀ n n' : ℤ,
          (∫⁻ x in I n, ∫⁻ x' in I n', S x * S x' * ind (x - x')) ≤
            if n' - n ∈ K_fin then B n * B n' else 0 := by
        intro n n'
        by_cases hk : n' - n ∈ K_fin
        · simp only [hk, ↓reduceIte]
          have h1 : (∫⁻ x in I n, ∫⁻ x' in I n', S x * S x' * ind (x - x')) ≤
              ∫⁻ x in I n, ∫⁻ x' in I n', S x * S x' := by
            refine lintegral_mono fun x ↦ lintegral_mono fun x' ↦ ?_
            have hind_le : ind (x - x') ≤ 1 := by
              dsimp [ind]; by_cases hmem : |x - x'| < 2 * Cγ
              · rw [Set.indicator_of_mem hmem]
              · rw [Set.indicator_of_notMem hmem]; exact zero_le_one
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hind_le zero_le
          refine h1.trans_eq ?_
          have hS_m : AEMeasurable S (volume.restrict (I n')) :=
            (Finset.aemeasurable_fun_sum D fun p₁ hp₁ ↦
              (hg p₁ hp₁).aestronglyMeasurable.eNorm.mul (hH_meas p₁).eNorm).restrict
          have hS_m2 : AEMeasurable S (volume.restrict (I n)) :=
            (Finset.aemeasurable_fun_sum D fun p₁ hp₁ ↦
              (hg p₁ hp₁).aestronglyMeasurable.eNorm.mul (hH_meas p₁).eNorm).restrict
          simp_rw [lintegral_const_mul'' _ hS_m]
          exact lintegral_mul_const'' _ hS_m2
        · simp only [hk, ↓reduceIte]
          have hzero : ∀ x ∈ I n, ∀ x' ∈ I n', ind (x - x') = 0 := by
            intro x hx x' hx'
            refine Set.indicator_of_notMem (fun hlt ↦ hk ?_) _
            rw [Set.mem_ofPred_eq, abs_lt] at hlt
            have hceil : 2 * Cγ ≤ (Nat.ceil (2 * Cγ) : ℝ) := Nat.le_ceil (2 * Cγ)
            have hlo : (-(K_int : ℤ) : ℝ) ≤ ((n' - n : ℤ) : ℝ) := by
              push_cast [K_int]; linarith [hx.1, hx.2, hx'.1, hx'.2]
            have hhi : ((n' - n : ℤ) : ℝ) ≤ ((K_int : ℤ) : ℝ) := by
              push_cast [K_int]; linarith [hx.1, hx.2, hx'.1, hx'.2]
            exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
          have hlint0 : (∫⁻ x in I n, ∫⁻ x' in I n', S x * S x' * ind (x - x')) = 0 := by
            rw [← lintegral_zero (μ := volume.restrict (I n))]
            refine setLIntegral_congr_fun (hI_meas n) fun x hx ↦ ?_
            rw [← lintegral_zero (μ := volume.restrict (I n'))]
            exact setLIntegral_congr_fun (hI_meas n') fun x' hx' ↦ by
              rw [hzero x hx x' hx', mul_zero]
          exact hlint0.le
      calc (∫⁻ x : ℝ, ∫⁻ x' : ℝ, S x * S x' * ind (x - x'))
          = ∑' n : ℤ, ∑' n' : ℤ, ∫⁻ x in I n, ∫⁻ x' in I n', S x * S x' * ind (x - x') :=
            hdecomp_x
        _ ≤ ∑' n : ℤ, ∑' n' : ℤ, if n' - n ∈ K_fin then B n * B n' else 0 :=
            tsum_le_tsum fun n ↦ tsum_le_tsum fun n' ↦ hband n n'
        _ = ∑' n : ℤ, ∑ k ∈ K_fin, B n * B (n + k) := by
            refine tsum_congr fun n ↦ ?_
            rw [← (Equiv.addLeft n).tsum_eq]
            simp only [Equiv.coe_addLeft, add_sub_cancel_left]
            rw [tsum_eq_sum (s := K_fin) fun k hk ↦ by simp only [hk, ↓reduceIte]]
            exact Finset.sum_congr rfl fun k hk ↦ by simp only [hk, ↓reduceIte]
        _ = ∑ k ∈ K_fin, ∑' n : ℤ, B n * B (n + k) :=
            Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable
        _ ≤ ∑ k ∈ K_fin, (2 : ℝ≥0∞) * ∑' n : ℤ, B n ^ (2 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hsq_le : ∀ n : ℤ, B n * B (n + k) ≤ B n ^ (2 : ℝ) + B (n + k) ^ (2 : ℝ) :=
              fun n ↦ by
                rw [ENNReal.rpow_two, ENNReal.rpow_two, sq, sq]
                rcases le_total (B n) (B (n + k)) with hle | hle
                · exact (mul_le_mul_of_nonneg_right hle zero_le).trans le_add_self
                · exact (mul_le_mul_of_nonneg_left hle zero_le).trans le_self_add
            calc (∑' n : ℤ, B n * B (n + k))
                ≤ ∑' n : ℤ, (B n ^ (2 : ℝ) + B (n + k) ^ (2 : ℝ)) := tsum_le_tsum hsq_le
              _ = (∑' n : ℤ, B n ^ (2 : ℝ)) + ∑' n : ℤ, B (n + k) ^ (2 : ℝ) := tsum_add
              _ = (∑' n : ℤ, B n ^ (2 : ℝ)) + ∑' n : ℤ, B n ^ (2 : ℝ) := by
                  congr 1; exact (Equiv.addRight k).tsum_eq (fun m ↦ B m ^ (2 : ℝ))
              _ = 2 * ∑' n : ℤ, B n ^ (2 : ℝ) := (two_mul _).symm
        _ = (K_fin.card : ℝ≥0∞) * (2 * ∑' n : ℤ, B n ^ (2 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_fin.card : ℝ≥0∞) * (2 * (ENNReal.ofReal (C_loc * (eLpNorm h ⊤ volume).toReal ^ 2) *
              ∑' n : ℤ, ∑ p₀ ∈ D, ∫⁻ x in I n, ‖gFam p₀ x‖ₑ ^ (2 : ℝ))) := by
            gcongr
            rw [← ENNReal.tsum_mul_left]
            exact tsum_le_tsum hB_sq
        _ = ENNReal.ofReal (2 * (K_fin.card : ℝ) * C_loc * (eLpNorm h ⊤ volume).toReal ^ 2) *
              ∑ p₀ ∈ D, eLpNorm (gFam p₀) 2 volume ^ (2 : ℝ) := by
            have hsum_g : (∑' n : ℤ, ∑ p₀ ∈ D, ∫⁻ x in I n, ‖gFam p₀ x‖ₑ ^ (2 : ℝ)) =
                ∑ p₀ ∈ D, eLpNorm (gFam p₀) 2 volume ^ (2 : ℝ) := by
              rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
              refine Finset.sum_congr rfl fun p₀ hp₀ ↦ ?_
              rw [← lintegral_iUnion hI_meas hI_disj, hI_univ, setLIntegral_univ,
                eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
                  (hg p₀ hp₀).aestronglyMeasurable]
              simp only [ENNReal.toReal_ofNat, one_div]
              rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
                ENNReal.rpow_one]
            rw [hsum_g, show 2 * (K_fin.card : ℝ) * C_loc * (eLpNorm h ⊤ volume).toReal ^ 2 =
                (K_fin.card : ℝ) * (2 * (C_loc * (eLpNorm h ⊤ volume).toReal ^ 2)) by ring,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul zero_le_two,
              ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
            ring
    have hfar_comb :
        ENNReal.ofReal (∑ p₀ ∈ D, ∑ p₁ ∈ D,
          if Δ < |(p₀ : ℝ) - (p₁ : ℝ)| then ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0) ≤
        ENNReal.ofReal (C_far * (2 : ℝ) ^ (-(m : ℝ) / 8) * (eLpNorm h ⊤ volume).toReal ^ 2 *
          ∑ p₀ ∈ D, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2) := by
      have hg_ofReal : (∑ p₀ ∈ D, eLpNorm (gFam p₀) 2 volume ^ (2 : ℝ)) =
          ENNReal.ofReal (∑ p₀ ∈ D, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
        exact Finset.sum_congr rfl fun p₀ hp₀ ↦ eLpNorm_two_sq_eq_ofReal_integral (hg p₀ hp₀)
      calc ENNReal.ofReal (∑ p₀ ∈ D, ∑ p₁ ∈ D,
              if Δ < |(p₀ : ℝ) - (p₁ : ℝ)| then ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ else 0)
          ≤ ENNReal.ofReal (C₄ * (2 : ℝ) ^ (-(m : ℝ) / 8)) *
              (ENNReal.ofReal (2 * (K_fin.card : ℝ) * C_loc * (eLpNorm h ⊤ volume).toReal ^ 2) *
                ∑ p₀ ∈ D, eLpNorm (gFam p₀) 2 volume ^ (2 : ℝ)) :=
            hfar_enorm.trans (mul_le_mul_of_nonneg_left hSS_le zero_le)
        _ = ENNReal.ofReal (C_far * (2 : ℝ) ^ (-(m : ℝ) / 8) * (eLpNorm h ⊤ volume).toReal ^ 2 *
              ∑ p₀ ∈ D, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2) := by
            rw [hg_ofReal, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [C_far]; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have : 0 ≤ ∑ p₀ ∈ D, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      positivity)).mp hfar_comb
  -- Combine near-diagonal and far-off-diagonal bounds
  have hdecay_sq : midpointL2DecayFactor m ^ 2 = (2 : ℝ) ^ (-(m : ℝ) / 8) := by
    rw [midpointL2DecayFactor_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]
    congr 1; push_cast; ring
  calc (∫ u : ℝ, ‖∑ p₀ ∈ D, W p₀ u‖ ^ 2)
      ≤ ∑ p₀ ∈ D, ∑ p₁ ∈ D, ‖∫ u : ℝ, W p₀ u * starRingEnd ℂ (W p₁ u)‖ := hexpand
    _ ≤ (C_near + C_far) * (2 : ℝ) ^ (-(m : ℝ) / 8) * (eLpNorm h ⊤ volume).toReal ^ 2 *
          ∑ p₀ ∈ D, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2 := by
        rw [hsplit_sum]; linarith
    _ = (C_br * midpointL2DecayFactor m * (eLpNorm h ⊤ volume).toReal) ^ 2 *
          ∑ p₀ ∈ D, ∫ x : ℝ, ‖gFam p₀ x‖ ^ 2 := by
        have hbr_sq : C_br ^ 2 = C_near + C_far := Real.sq_sqrt (add_nonneg hC_near_nn hC_far_nn)
        rw [mul_pow, mul_pow, hbr_sq, hdecay_sq]

end BranchTTStar

end PaperLib.MeasureTheory
