/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinStability
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.BilinearResolvent
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedTruncation
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedNormBound
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Silverstein Limiting Spectral Law and Bilinear Resolvent Convergence

This file closes the global Silverstein fixed-point loop for anisotropic sample covariance matrices
`A^{1/2} (n⁻¹ Z Zᵀ) A^{1/2}` with deterministic PSD population covariance `A` and standardized
fourth-moment entry arrays `Z` satisfying uniform fourth-moment integrability.

## Main results

* `ProbabilityTheory.anisotropicSampleCovariance_hasLimitingSpectralDistributionInProb`: global
  limiting spectral distribution `generalizedMarchenkoPasturMeasure c H` in probability.
* `ProbabilityTheory.tendstoInMeasure_bilinear_anisotropicResolvent_sub_det`: convergence in
  probability of bilinear forms `uᴴ R(z) v` to `uᴴ ((-z m_{c,H}(z)) • Aℂ - z • 1)⁻¹ v`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix MatrixOrder ComplexConjugate BigOperators
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ProbabilityTheory

/-! ### Bounded-array convergence of `detBeta`, resolvent transforms, and bilinear forms -/

section BoundedConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `L² → 0` convergence implies convergence in probability (`TendstoInMeasure`). -/
theorem tendstoInMeasure_of_tendsto_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → Ω → E}
    (hint : ∀ᶠ k in atTop, Integrable (fun ω ↦ ‖f k ω‖ ^ 2) P)
    (hlim : Tendsto (fun k ↦ ∫ ω, ‖f k ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop (fun _ ↦ (0 : E)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hlim_div : Tendsto (fun k ↦ ENNReal.ofReal ((∫ ω, ‖f k ω‖ ^ 2 ∂P) / ε ^ 2))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hlim.div_const (ε ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_div
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hint] with k hk
  have hsub : {ω | ε ≤ ‖f k ω - 0‖} ⊆ {ω | ε ^ 2 ≤ ‖f k ω‖ ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
    exact pow_le_pow_left₀ hε.le hω 2
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ sq_nonneg ‖f k ω‖) hk (ε ^ 2)
  have hreal : P.real {ω | ε ^ 2 ≤ ‖f k ω‖ ^ 2} ≤ (∫ ω, ‖f k ω‖ ^ 2 ∂P) / ε ^ 2 := by
    rw [le_div_iff₀' (sq_pos_of_pos hε)]; exact hmk
  calc P {ω | ε ≤ ‖f k ω - 0‖}
      ≤ P {ω | ε ^ 2 ≤ ‖f k ω‖ ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | ε ^ 2 ≤ ‖f k ω‖ ^ 2}) :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ ≤ ENNReal.ofReal ((∫ ω, ‖f k ω‖ ^ 2 ∂P) / ε ^ 2) := ENNReal.ofReal_le_ofReal hreal

private lemma tendsto_betaErrSq_zero {p n : ℕ → ℕ} {c M₄ C_A : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM4 : 0 ≤ M₄)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_norm : ∀ k, ‖A k‖ ≤ C_A)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ betaErrSq (p k) (n k) M₄ ‖A k‖ z) atTop (𝓝 0) := by
  have hinv_n : Tendsto (fun k ↦ ((n k : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  have hpn : Tendsto (fun k ↦ (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c) := hS.tendsto_aspectRatio
  let U : ℕ → ℝ := fun k ↦
    3 * (‖z‖ / z.im) ^ 4 * (
      (2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2) * (n k : ℝ)⁻¹ +
      (C_A ^ 2 / z.im ^ 2 +
        4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          z.im ^ 4) * ((n k : ℝ)⁻¹) ^ 2)
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦
        2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2) atTop (𝓝 _) :=
      ((hpn.const_mul (2 * M₄)).mul_const (C_A ^ 2)).div_const (z.im ^ 2)
    have h1n : Tendsto (fun k ↦
        (2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2) * (n k : ℝ)⁻¹)
        atTop (𝓝 0) := by
      simpa using h1.mul hinv_n
    have hinner : Tendsto (fun k ↦
        1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) atTop (𝓝 _) :=
      ((((hpn.pow 2).mul_const (C_A ^ 2)).mul_const ((‖z‖ / z.im) ^ 2)).div_const
        (z.im ^ 2)).const_add 1
    have h2 : Tendsto (fun k ↦
        C_A ^ 2 / z.im ^ 2 +
        4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          z.im ^ 4) atTop (𝓝 _) :=
      (((((hpn.const_mul (4 * M₄)).mul_const (C_A ^ 4)).mul_const
        ((‖z‖ / z.im) ^ 2)).mul hinner).div_const (z.im ^ 4)).const_add (C_A ^ 2 / z.im ^ 2)
    have h2n : Tendsto (fun k ↦
        (C_A ^ 2 / z.im ^ 2 +
        4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          z.im ^ 4) * ((n k : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using h2.mul (hinv_n.pow 2)
    simpa [U] using (h1n.add h2n).const_mul (3 * (‖z‖ / z.im) ^ 4)
  refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hU_lim
  · rw [betaErrSq_def]; positivity
  · rw [betaErrSq_def]
    have hAn : ‖A k‖ ≤ C_A := hA_norm k
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
    have hrew : ∀ x : ℝ,
        2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * x ^ 2 / ((n k : ℝ) * z.im ^ 2) +
          x ^ 2 / ((n k : ℝ) ^ 2 * z.im ^ 2) +
          4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * x ^ 4 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * x ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
            ((n k : ℝ) ^ 2 * z.im ^ 4) =
        (2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * x ^ 2 / z.im ^ 2) * (n k : ℝ)⁻¹ +
          (x ^ 2 / z.im ^ 2 +
            4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * x ^ 4 * (‖z‖ / z.im) ^ 2 *
              (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * x ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
              z.im ^ 4) * ((n k : ℝ)⁻¹) ^ 2 := fun x ↦ by
      field_simp [hn_pos.ne', hz.ne']; ring
    rw [hrew ‖A k‖]
    dsimp only [U]
    gcongr

private lemma tendsto_trace_sub_detResolvent_zero {p n : ℕ → ℕ} {c M₄ C_A C_B : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM4 : 0 ≤ M₄)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_norm : ∀ k, ‖A k‖ ≤ C_A)
    {B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ} (hB_norm : ∀ k, ‖B k‖ ≤ C_B)
    {W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ} {K : ℕ → ℝ}
    (hW : ∀ᶠ k in atTop, IsBoundedStandardizedArray (W k) P (K k) M₄)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ ((n k : ℂ)⁻¹) *
        ∫ ω, (B k * (anisotropicResolvent (A k) (W k ω) z -
          detResolvent P (A k) (W k) z)).trace ∂P) atTop (𝓝 0) := by
  have hβ0 := tendsto_betaErrSq_zero hS hM4 hA_norm hz
  have hinv_n : Tendsto (fun k ↦ ((n k : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  have hpn : Tendsto (fun k ↦ (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c) := hS.tendsto_aspectRatio
  let U : ℕ → ℝ := fun k ↦
    ((‖z‖ / z.im) * C_A * C_B / z.im ^ 2) * (n k : ℝ)⁻¹ +
      √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) *
        √(4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * C_B ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ +
          2 * (((p k : ℝ) / (n k : ℝ)) * C_A * C_B / z.im ^ 2) ^ 2)
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ((‖z‖ / z.im) * C_A * C_B / z.im ^ 2) * (n k : ℝ)⁻¹)
        atTop (𝓝 0) := by simpa using hinv_n.const_mul _
    have h2 : Tendsto (fun k ↦ √(betaErrSq (p k) (n k) M₄ ‖A k‖ z)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hβ0
    have h3 : Tendsto (fun k ↦
        √(4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * C_B ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ +
          2 * (((p k : ℝ) / (n k : ℝ)) * C_A * C_B / z.im ^ 2) ^ 2)) atTop (𝓝 _) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp <|
        ((((((hpn.const_mul (4 * M₄)).mul_const (C_A ^ 2)).mul_const (C_B ^ 2)).div_const
          (z.im ^ 4)).mul hinv_n).add
            (((((hpn.mul_const C_A).mul_const C_B).div_const (z.im ^ 2)).pow 2).const_mul 2))
    simpa [U] using h1.add (by simpa using h2.mul h3)
  refine squeeze_zero_norm' ?_ hU_lim
  filter_upwards [hW] with k hWk
  have hbd := norm_integral_trace_mul_sub_detResolvent_le (hS.sampleSize_pos k) (hA_psd k) hWk
    (B k) hz
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
  have hAn := hA_norm k
  have hBn := hB_norm k
  refine hbd.trans ?_
  have hrew1 : (‖z‖ / z.im) * ‖A k‖ * ‖B k‖ / ((n k : ℝ) * z.im ^ 2) =
      ((‖z‖ / z.im) * ‖A k‖ * ‖B k‖ / z.im ^ 2) * (n k : ℝ)⁻¹ := by
    field_simp [hn_pos.ne', hz.ne']
  have hrew2 : 4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 * ‖B k‖ ^ 2 / ((n k : ℝ) * z.im ^ 4) =
      4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 * ‖B k‖ ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ := by
    field_simp [hn_pos.ne', hz.ne']
  have hCA : 0 ≤ C_A := (norm_nonneg (A 0)).trans (hA_norm 0)
  rw [hrew1, hrew2]
  dsimp only [U]
  gcongr

/-- **Convergence of `detBeta` and companion Stieltjes expectation** for bounded standardized
arrays: `detBeta P (A k) (W k) z → -z * generalizedCompanionMPStieltjes c H z` and
`𝔼[companionStieltjes (A k) (W k) z] → generalizedCompanionMPStieltjes c H z`. -/
theorem tendsto_detBeta_and_companionStieltjes_of_bounded
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ C_A : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM4 : 0 ≤ M₄)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_norm : ∀ k, ‖A k‖ ≤ C_A) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (hA_lim : Tendsto (fun k ↦ (A k).spectralMeasure (hA_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ} {K : ℕ → ℝ}
    (hW : ∀ᶠ k in atTop, IsBoundedStandardizedArray (W k) P (K k) M₄)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ detBeta P (A k) (W k) z) atTop
      (𝓝 (-z * generalizedCompanionMPStieltjes c H z)) ∧
    Tendsto (fun k ↦ ∫ ω, companionStieltjes (A k) (W k ω) z ∂P) atTop
      (𝓝 (generalizedCompanionMPStieltjes c H z)) := by
  let Δ₁ : ℕ → ℂ := fun k ↦ ((n k : ℂ)⁻¹) *
    ∫ ω, (ofRealMat (A k) * (anisotropicResolvent (A k) (W k ω) z -
      detResolvent P (A k) (W k) z)).trace ∂P
  let Δ₀ : ℕ → ℂ := fun k ↦ ((n k : ℂ)⁻¹) *
    ∫ ω, ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) *
      (anisotropicResolvent (A k) (W k ω) z - detResolvent P (A k) (W k) z)).trace ∂P
  have hΔ₁_lim : Tendsto Δ₁ atTop (𝓝 0) :=
    tendsto_trace_sub_detResolvent_zero (C_B := C_A) hS hM4 hA_psd hA_norm
      (fun k ↦ (l2_opNorm_ofRealMat_le (A k)).trans (hA_norm k)) hW hz
  have hΔ₀_lim : Tendsto Δ₀ atTop (𝓝 0) :=
    tendsto_trace_sub_detResolvent_zero (C_B := 1) hS hM4 hA_psd hA_norm
      (fun _ ↦ by simp) hW hz
  let m_n : ℕ → ℂ := fun k ↦
    generalizedCompanionMPStieltjes ((p k : ℝ) / (n k : ℝ))
      ((A k).spectralMeasure (hA_psd k).isHermitian : Measure ℝ) z
  have hmn_lim : Tendsto m_n atTop (𝓝 (generalizedCompanionMPStieltjes c H z)) :=
    tendsto_genCompanionMPStieltjes_of_tendsto (fun k ↦ by positivity)
      hS.tendsto_aspectRatio (fun k ↦ isCompactNonnegProbMeasure_spectralMeasure (hA_psd k))
      hH hA_lim hz
  have hzΔ_small : ∀ᶠ k in atTop, ‖z * Δ₁ k‖ ≤ z.im / 2 := by
    have h0 : Tendsto (fun k ↦ ‖z * Δ₁ k‖) atTop (𝓝 0) := by
      simpa using (hΔ₁_lim.const_mul z).norm
    filter_upwards [h0.eventually (gt_mem_nhds (half_pos hz))] with k hk
    exact hk.le
  let m_hat : ℕ → ℂ := fun k ↦ -detBeta P (A k) (W k) z / z
  have hmhat_diff : Tendsto (fun k ↦ m_hat k - m_n k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using ((hΔ₁_lim.const_mul z).norm).const_mul (4 / z.im ^ 2))
    filter_upwards [hW, hzΔ_small] with k hWk hsmall
    have hex := detBeta_and_companionStieltjes_exact (hS.sampleSize_pos k) (hA_psd k)
      hWk.1.aemeasurable hz
    simpa [m_hat, m_n, norm_mul] using norm_sub_genCompanionMPStieltjes_le (by positivity)
      (isCompactNonnegProbMeasure_spectralMeasure (hA_psd k)) hz hex.1 hsmall hex.2.2.1
  have hmhat_lim : Tendsto m_hat atTop (𝓝 (generalizedCompanionMPStieltjes c H z)) := by
    have h := hmhat_diff.add hmn_lim
    simpa [sub_add_cancel] using h
  have hdetBeta_lim : Tendsto (fun k ↦ detBeta P (A k) (W k) z) atTop
      (𝓝 (-z * generalizedCompanionMPStieltjes c H z)) := by
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    have hrew : (fun k ↦ detBeta P (A k) (W k) z) = fun k ↦ -z * m_hat k := funext fun k ↦ by
      dsimp only [m_hat]; field_simp [hz0]
    rw [hrew]
    exact hmhat_lim.const_mul (-z)
  have hcomp_lim : Tendsto (fun k ↦ ∫ ω, companionStieltjes (A k) (W k ω) z ∂P) atTop
      (𝓝 (generalizedCompanionMPStieltjes c H z)) := by
    have hsum : Tendsto (fun k ↦ m_hat k + m_hat k * Δ₁ k + Δ₀ k) atTop
        (𝓝 (generalizedCompanionMPStieltjes c H z)) := by
      simpa using (hmhat_lim.add (hmhat_lim.mul hΔ₁_lim)).add hΔ₀_lim
    refine hsum.congr' ?_
    filter_upwards [hW] with k hWk
    have hex := detBeta_and_companionStieltjes_exact (hS.sampleSize_pos k) (hA_psd k)
      hWk.1.aemeasurable hz
    simpa [m_hat, Δ₁, Δ₀] using hex.2.2.2.symm
  exact ⟨hdetBeta_lim, hcomp_lim⟩

/-- **Bounded-array resolvent transform convergence in probability**: for bounded standardized
arrays, the empirical resolvent transform of `Matrix.anisotropicSampleCovariance (A k) (W k)`
converges in probability to `resolventTransform (generalizedMarchenkoPasturMeasure c H) z`. -/
theorem tendstoInMeasure_resolventTransform_bounded
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ C_A : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM4 : 0 ≤ M₄)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_norm : ∀ k, ‖A k‖ ≤ C_A) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (hA_lim : Tendsto (fun k ↦ (A k).spectralMeasure (hA_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ} {K : ℕ → ℝ}
    (hW : ∀ᶠ k in atTop, IsBoundedStandardizedArray (W k) P (K k) M₄)
    {z : ℂ} (hz : 0 < z.im) :
    TendstoInMeasure P
      (fun k ω ↦ resolventTransform
        ((Matrix.anisotropicSampleCovariance (A k) (W k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (W k ω)) : Measure ℝ) z)
      atTop (fun _ ↦ resolventTransform (generalizedMarchenkoPasturMeasure c H) z) := by
  have hcomp_exp := (tendsto_detBeta_and_companionStieltjes_of_bounded hS hM4 hA_psd hA_norm
    hH hA_lim hW hz).2
  set m₀ := generalizedCompanionMPStieltjes c H z
  have hvar_zero : Tendsto (fun k ↦ ∫ ω, ‖companionStieltjes (A k) (W k ω) z -
      ∫ ω', companionStieltjes (A k) (W k ω') z ∂P‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hinv_n : Tendsto (fun k ↦ ((n k : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
    have hpn : Tendsto (fun k ↦ (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c) := hS.tendsto_aspectRatio
    let U : ℕ → ℝ := fun k ↦
      4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        z.im ^ 4 * ((n k : ℝ)⁻¹) ^ 2
    have hU_lim : Tendsto U atTop (𝓝 0) := by
      have hinner : Tendsto (fun k ↦
          1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) atTop (𝓝 _) :=
        ((((hpn.pow 2).mul_const (C_A ^ 2)).mul_const ((‖z‖ / z.im) ^ 2)).div_const
          (z.im ^ 2)).const_add 1
      have h1 : Tendsto (fun k ↦
          4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
            z.im ^ 4) atTop (𝓝 _) :=
        (((((hpn.const_mul (4 * M₄)).mul_const (C_A ^ 2)).mul_const
          ((‖z‖ / z.im) ^ 2)).mul hinner).div_const (z.im ^ 4))
      simpa [U] using h1.mul (hinv_n.pow 2)
    refine squeeze_zero'
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hU_lim
    filter_upwards [hW] with k hWk
    have hdiff_eq : ∀ ω, companionStieltjes (A k) (W k ω) z -
        ∫ ω', companionStieltjes (A k) (W k ω') z ∂P =
        ((n k : ℂ)⁻¹) * ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) *
          anisotropicResolvent (A k) (W k ω) z).trace -
        ∫ ω', ((n k : ℂ)⁻¹) * ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) *
          anisotropicResolvent (A k) (W k ω') z).trace ∂P := fun ω ↦ by
      have hint_R : Integrable (fun ω' ↦ (anisotropicResolvent (A k) (W k ω') z).trace) P := by
        simpa using integrable_trace_mul_anisotropicResolvent (A k) hWk.1.aemeasurable 1 hz
      have hrew : (fun ω' ↦ companionStieltjes (A k) (W k ω') z) =
          fun ω' ↦ ((n k : ℂ)⁻¹) * (anisotropicResolvent (A k) (W k ω') z).trace +
            (((p k : ℂ) / (n k : ℂ)) - 1) / z :=
        funext fun ω' ↦ companionStieltjes_def (A k) (W k ω') z
      rw [hrew, integral_add (hint_R.const_mul _) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      simp [companionStieltjes_def]
    simp_rw [hdiff_eq]
    have hvar := integral_norm_trace_mul_anisotropicResolvent_sub_integral_sq_le
      (hS.sampleSize_pos k) (hA_psd k) hWk (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) hz
    have h1n : ‖(1 : Matrix (Fin (p k)) (Fin (p k)) ℂ)‖ = 1 := by simp
    rw [h1n] at hvar
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
    refine hvar.trans ?_
    have hrew :
        4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 * 1 ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * ‖A k‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          ((n k : ℝ) ^ 2 * z.im ^ 4) =
        4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A k‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * ‖A k‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          z.im ^ 4 * ((n k : ℝ)⁻¹) ^ 2 := by
      field_simp [hn_pos.ne', hz.ne']
    rw [hrew]
    have hAn := hA_norm k
    dsimp only [U]
    gcongr
  have hcomp_inProb : TendstoInMeasure P
      (fun k ω ↦ companionStieltjes (A k) (W k ω) z - m₀) atTop (fun _ ↦ (0 : ℂ)) := by
    refine tendstoInMeasure_of_tendsto_integral_norm_sq ?_ ?_
    · filter_upwards [hW] with k hWk
      have hm_tr : AEMeasurable (fun ω ↦ (anisotropicResolvent (A k) (W k ω) z).trace) P := by
        simpa using
          (integrable_trace_mul_anisotropicResolvent (A k) hWk.1.aemeasurable 1 hz).aemeasurable
      have hm_comp : AEMeasurable (fun ω ↦ companionStieltjes (A k) (W k ω) z - m₀) P :=
        ((aemeasurable_const.mul hm_tr).add aemeasurable_const).sub aemeasurable_const
      refine Integrable.of_bound (hm_comp.norm.pow_const 2).aestronglyMeasurable
        (((n k : ℝ)⁻¹ * ((p k : ℝ) * z.im⁻¹) + ‖(((p k : ℂ) / (n k : ℂ)) - 1) / z‖ +
          ‖m₀‖) ^ 2) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have htr : ‖((n k : ℂ)⁻¹) * (anisotropicResolvent (A k) (W k ω) z).trace‖ ≤
          (n k : ℝ)⁻¹ * ((p k : ℝ) * z.im⁻¹) := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (anisotropicResolvent (A k) (W k ω) z)
        simp only [Fintype.card_fin] at h1
        have h2 := l2_opNorm_anisotropicResolvent_le (A k) (W k ω) hz
        gcongr
        exact h1.trans (by gcongr)
      rw [companionStieltjes_def]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add htr le_rfl))
        le_rfl)
    · let U : ℕ → ℝ := fun k ↦
        2 * (∫ ω, ‖companionStieltjes (A k) (W k ω) z -
          ∫ ω', companionStieltjes (A k) (W k ω') z ∂P‖ ^ 2 ∂P) +
        2 * ‖(∫ ω', companionStieltjes (A k) (W k ω') z ∂P) - m₀‖ ^ 2
      have hU0 : Tendsto U atTop (𝓝 0) := by
        have hbias : Tendsto (fun k ↦ ‖(∫ ω', companionStieltjes (A k) (W k ω') z ∂P) - m₀‖ ^ 2)
            atTop (𝓝 0) := by
          simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hcomp_exp).pow 2)
        simpa [U] using (hvar_zero.const_mul 2).add (hbias.const_mul 2)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hU0
      filter_upwards [hW] with k hWk
      set μk := ∫ ω', companionStieltjes (A k) (W k ω') z ∂P
      have hm_tr : AEMeasurable (fun ω ↦ (anisotropicResolvent (A k) (W k ω) z).trace) P := by
        simpa using
          (integrable_trace_mul_anisotropicResolvent (A k) hWk.1.aemeasurable 1 hz).aemeasurable
      have hm_comp : AEMeasurable (fun ω ↦ companionStieltjes (A k) (W k ω) z) P :=
        (aemeasurable_const.mul hm_tr).add aemeasurable_const
      have hbd_comp : ∀ ω, ‖companionStieltjes (A k) (W k ω) z‖ ≤
          (n k : ℝ)⁻¹ * ((p k : ℝ) * z.im⁻¹) +
            ‖(((p k : ℂ) / (n k : ℂ)) - 1) / z‖ := fun ω ↦ by
        rw [companionStieltjes_def]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (anisotropicResolvent (A k) (W k ω) z)
        simp only [Fintype.card_fin] at h1
        have h2 := l2_opNorm_anisotropicResolvent_le (A k) (W k ω) hz
        gcongr; exact h1.trans (by gcongr)
      have hint_lhs : Integrable (fun ω ↦ ‖companionStieltjes (A k) (W k ω) z - m₀‖ ^ 2) P :=
        Integrable.of_bound
          (((hm_comp.sub aemeasurable_const).norm).pow_const 2).aestronglyMeasurable
          (((n k : ℝ)⁻¹ * ((p k : ℝ) * z.im⁻¹) +
            ‖(((p k : ℂ) / (n k : ℂ)) - 1) / z‖ + ‖m₀‖) ^ 2) (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _)
                ((norm_sub_le _ _).trans (add_le_add (hbd_comp ω) le_rfl)) 2)
      have hint_var : Integrable (fun ω ↦ ‖companionStieltjes (A k) (W k ω) z - μk‖ ^ 2) P :=
        Integrable.of_bound
          (((hm_comp.sub aemeasurable_const).norm).pow_const 2).aestronglyMeasurable
          (((n k : ℝ)⁻¹ * ((p k : ℝ) * z.im⁻¹) +
            ‖(((p k : ℂ) / (n k : ℂ)) - 1) / z‖ + ‖μk‖) ^ 2) (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _)
                ((norm_sub_le _ _).trans (add_le_add (hbd_comp ω) le_rfl)) 2)
      have hpt : ∀ ω, ‖companionStieltjes (A k) (W k ω) z - m₀‖ ^ 2 ≤
          2 * ‖companionStieltjes (A k) (W k ω) z - μk‖ ^ 2 + 2 * ‖μk - m₀‖ ^ 2 := fun ω ↦ by
        have htri : ‖companionStieltjes (A k) (W k ω) z - m₀‖ ≤
            ‖companionStieltjes (A k) (W k ω) z - μk‖ + ‖μk - m₀‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (companionStieltjes (A k) (W k ω) z - μk) (μk - m₀)
        have hsq : (‖companionStieltjes (A k) (W k ω) z - μk‖ + ‖μk - m₀‖) ^ 2 ≤
            2 * ‖companionStieltjes (A k) (W k ω) z - μk‖ ^ 2 + 2 * ‖μk - m₀‖ ^ 2 := by
          nlinarith [sq_nonneg (‖companionStieltjes (A k) (W k ω) z - μk‖ - ‖μk - m₀‖)]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
      calc ∫ ω, ‖companionStieltjes (A k) (W k ω) z - m₀‖ ^ 2 ∂P
          ≤ ∫ ω, (2 * ‖companionStieltjes (A k) (W k ω) z - μk‖ ^ 2 + 2 * ‖μk - m₀‖ ^ 2) ∂P :=
            integral_mono hint_lhs ((hint_var.const_mul 2).add (integrable_const _)) hpt
        _ = U k := by
            rw [integral_add (hint_var.const_mul 2) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, one_smul]
  have hc_pos : 0 < c := hS.aspectRatio_pos
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hrel_lim : m₀ = (c : ℂ) * resolventTransform (generalizedMarchenkoPasturMeasure c H) z +
      ((c : ℂ) - 1) / z := by
    rw [show m₀ = resolventTransform (generalizedCompanionMPMeasure c H) z from
      (resolventTransform_generalizedCompanionMPMeasure hc_pos.le hH hz).symm]
    exact resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc_pos hH hz
  rw [tendstoInMeasure_iff_norm] at hcomp_inProb ⊢
  intro ε hε
  set m_g := resolventTransform (generalizedMarchenkoPasturMeasure c H) z
  let err_c : ℕ → ℝ := fun k ↦
    |(p k : ℝ) / (n k : ℝ) - c| * (‖m_g‖ + ‖z‖⁻¹)
  have herr_c_lim : Tendsto err_c atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ |(p k : ℝ) / (n k : ℝ) - c|) atTop (𝓝 0) := by
      simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hS.tendsto_aspectRatio
    simpa [err_c] using h1.mul_const (‖m_g‖ + ‖z‖⁻¹)
  have hck_ge : ∀ᶠ k in atTop, c / 2 ≤ (p k : ℝ) / (n k : ℝ) := by
    filter_upwards [hS.tendsto_aspectRatio.eventually (lt_mem_nhds (half_lt_self hc_pos))] with k hk
    exact hk.le
  have herr_small : ∀ᶠ k in atTop, err_c k ≤ (c / 4) * ε :=
    (herr_c_lim.eventually (gt_mem_nhds (by positivity))).mono fun _ h ↦ h.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hcomp_inProb ((c / 4) * ε) (by positivity)) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hck_ge, herr_small] with k hck herr
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  set ck : ℝ := (p k : ℝ) / (n k : ℝ)
  set m_emp := resolventTransform
    ((Matrix.anisotropicSampleCovariance (A k) (W k ω)).spectralMeasure
      (Matrix.isHermitian_anisotropicSampleCovariance (A k) (W k ω)) : Measure ℝ) z
  have hck_pos : 0 < ck := lt_of_lt_of_le (half_pos hc_pos) hck
  have hcomp_k :=
    companionStieltjes_eq_resolventTransform (hS.sampleSize_pos k) (A k) (W k ω) hz.ne'
  have hdiff_id : (ck : ℂ) * (m_emp - m_g) =
      (companionStieltjes (A k) (W k ω) z - m₀) - ((ck - c : ℝ) : ℂ) * (m_g + z⁻¹) := by
    rw [hcomp_k, hrel_lim]; dsimp only [ck, m_emp]; push_cast; field_simp [hz_ne]; ring
  have hnorm_ge : (c / 2) * ε ≤ ‖(ck : ℂ) * (m_emp - m_g)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hck_pos.le]
    exact mul_le_mul hck hω hε.le hck_pos.le
  have hnorm_le : ‖(ck : ℂ) * (m_emp - m_g)‖ ≤
      ‖companionStieltjes (A k) (W k ω) z - m₀‖ + err_c k := by
    rw [hdiff_id]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [norm_inv])) (abs_nonneg _)
  linarith

private lemma norm_bilinear_le {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) (u v : Fin p → ℂ) :
    ‖star u ⬝ᵥ (M *ᵥ v)‖ ≤ ‖M‖ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := by
  let uE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 u
  let vE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 v
  have hinner : ⟪uE, M.toEuclideanLin vE⟫_ℂ = star u ⬝ᵥ (M *ᵥ v) := by
    simp [uE, vE, PiLp.inner_apply, dotProduct, RCLike.star_def, mul_comm]
  have huE : ‖uE‖ = √(∑ i : Fin p, ‖u i‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg uE), EuclideanSpace.norm_sq_eq]
  have hvE : ‖vE‖ = √(∑ i : Fin p, ‖v i‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg vE), EuclideanSpace.norm_sq_eq]
  calc ‖star u ⬝ᵥ (M *ᵥ v)‖ = ‖⟪uE, M.toEuclideanLin vE⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖uE‖ * ‖M.toEuclideanLin vE‖ := norm_inner_le_norm _ _
    _ ≤ ‖uE‖ * (‖M‖ * ‖vE‖) := by gcongr; exact M.l2_opNorm_mulVec vE
    _ = ‖M‖ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := by rw [huE, hvE]; ring

private lemma l2_opNorm_inv_smul_sub_inv_smul_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) {z b₁ b₂ : ℂ} (hz : 0 < z.im) (hb₁ : b₁.im ≤ 0) (hb₂ : b₂.im ≤ 0) :
    ‖(b₁ • ofRealMat A - z • 1)⁻¹ - (b₂ • ofRealMat A - z • 1)⁻¹‖ ≤
      z.im⁻¹ * (‖b₁ - b₂‖ * ‖A‖) * z.im⁻¹ := by
  set D₁ := (b₁ • ofRealMat A - z • 1)⁻¹
  set D₂ := (b₂ • ofRealMat A - z • 1)⁻¹
  have h1 := inv_smul_ofRealMat_sub_smul_one_spec hA hz hb₁
  have h2 := inv_smul_ofRealMat_sub_smul_one_spec hA hz hb₂
  have hD₁_mul : D₁ * (b₁ • ofRealMat A - z • 1) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h1.1)
  have hD₂_mul : (b₂ • ofRealMat A - z • 1) * D₂ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h2.1)
  have hdiff : D₁ - D₂ = -(D₁ * ((b₁ - b₂) • ofRealMat A) * D₂) := by
    calc D₁ - D₂
        = D₁ * 1 - 1 * D₂ := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = D₁ * ((b₂ • ofRealMat A - z • 1) * D₂) -
            (D₁ * (b₁ • ofRealMat A - z • 1)) * D₂ := by rw [hD₂_mul, hD₁_mul]
      _ = D₁ * ((b₂ • ofRealMat A - z • 1) - (b₁ • ofRealMat A - z • 1)) * D₂ := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul]
      _ = -(D₁ * (b₁ • ofRealMat A - b₂ • ofRealMat A) * D₂) := by
            rw [sub_sub_sub_cancel_right, ← neg_sub (b₁ • ofRealMat A), Matrix.mul_neg,
              Matrix.neg_mul]
      _ = -(D₁ * ((b₁ - b₂) • ofRealMat A) * D₂) := by rw [sub_smul]
  rw [hdiff, norm_neg]
  calc ‖D₁ * ((b₁ - b₂) • ofRealMat A) * D₂‖
      ≤ ‖D₁‖ * ‖(b₁ - b₂) • ofRealMat A‖ * ‖D₂‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖D₁‖ * (‖b₁ - b₂‖ * ‖ofRealMat A‖) * ‖D₂‖ := by rw [norm_smul]
    _ ≤ z.im⁻¹ * (‖b₁ - b₂‖ * ‖A‖) * z.im⁻¹ := by
        gcongr
        · exact h1.2.1
        · exact l2_opNorm_ofRealMat_le A
        · exact h2.2.1

/-- **Bounded-array bilinear resolvent convergence in probability**: for bounded standardized
arrays and deterministic `L²`-bounded vectors `u k, v k`,
`u_kᴴ (R_k(z) - ((-z m_{c,H}(z)) • A_k - z • 1)⁻¹) v_k → 0` in probability. -/
theorem tendstoInMeasure_bilinear_anisotropicResolvent_bounded
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ C_A B_u B_v : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM4 : 0 ≤ M₄) (hCA : 0 ≤ C_A)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_norm : ∀ k, ‖A k‖ ≤ C_A) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (hA_lim : Tendsto (fun k ↦ (A k).spectralMeasure (hA_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ} {K : ℕ → ℝ}
    (hW : ∀ᶠ k in atTop, IsBoundedStandardizedArray (W k) P (K k) M₄)
    (u v : ∀ k, Fin (p k) → ℂ)
    (hu : ∀ k, ∑ i : Fin (p k), ‖u k i‖ ^ 2 ≤ B_u)
    (hv : ∀ k, ∑ i : Fin (p k), ‖v k i‖ ^ 2 ≤ B_v)
    {z : ℂ} (hz : 0 < z.im) :
    TendstoInMeasure P
      (fun k ω ↦ star (u k) ⬝ᵥ
        ((anisotropicResolvent (A k) (W k ω) z -
          ((-z * generalizedCompanionMPStieltjes c H z) • ofRealMat (A k) - z • 1)⁻¹) *ᵥ (v k)))
      atTop (fun _ ↦ (0 : ℂ)) := by
  have hBu : 0 ≤ B_u := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hu 0)
  set b₀ := -z * generalizedCompanionMPStieltjes c H z
  have hb₀_im : b₀.im ≤ 0 := by
    simpa [b₀] using im_neg_mul_generalizedCompanionMPStieltjes_nonpos hS.aspectRatio_pos.le hH hz
  have hb_lim : Tendsto (fun k ↦ detBeta P (A k) (W k) z) atTop (𝓝 b₀) :=
    (tendsto_detBeta_and_companionStieltjes_of_bounded hS hM4 hA_psd hA_norm hH hA_lim hW hz).1
  have hβ0 := tendsto_betaErrSq_zero hS hM4 hA_norm hz
  have hinv_n : Tendsto (fun k ↦ ((n k : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  have hR_sub_D : TendstoInMeasure P
      (fun k ω ↦ star (u k) ⬝ᵥ ((anisotropicResolvent (A k) (W k ω) z -
        detResolvent P (A k) (W k) z) *ᵥ (v k))) atTop (fun _ ↦ (0 : ℂ)) := by
    refine tendstoInMeasure_of_tendsto_integral_norm_sq ?_ ?_
    · filter_upwards [hW] with k hWk
      have hmeas : AEMeasurable (fun ω ↦ star (u k) ⬝ᵥ ((anisotropicResolvent (A k) (W k ω) z -
          detResolvent P (A k) (W k) z) *ᵥ (v k))) P := by
        have hfn : Measurable (fun B : Matrix (Fin (p k)) (Fin (p k)) ℂ ↦
            star (u k) ⬝ᵥ ((B - detResolvent P (A k) (W k) z) *ᵥ (v k))) :=
          Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_const.mul <|
            Finset.measurable_fun_sum Finset.univ fun j _ ↦
              (((Matrix.measurable_apply (i := i) (j := j)).sub measurable_const).mul
                measurable_const)
        exact (hfn.comp (measurable_anisotropicResolvent (n := n k) (A k) z)).comp_aemeasurable
          hWk.1.aemeasurable
      refine Integrable.of_bound (hmeas.norm.pow_const 2).aestronglyMeasurable
        ((2 * z.im⁻¹ * √B_u * √B_v) ^ 2) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h1 := norm_bilinear_le (anisotropicResolvent (A k) (W k ω) z -
        detResolvent P (A k) (W k) z) (u k) (v k)
      have hop : ‖anisotropicResolvent (A k) (W k ω) z - detResolvent P (A k) (W k) z‖ ≤
          2 * z.im⁻¹ :=
        (norm_sub_le _ _).trans (by
          linarith [l2_opNorm_anisotropicResolvent_le (A k) (W k ω) hz,
            l2_opNorm_detResolvent_le (hA_psd k) hWk.1.aemeasurable hz])
      have huk := hu k
      have hvk := hv k
      exact h1.trans (by gcongr)
    · let U : ℕ → ℝ := fun k ↦
        (2 * (M₄ + 3) * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ +
          2 * ((‖z‖ / z.im) ^ 2 * C_A ^ 2 / z.im ^ 3 * (n k : ℝ)⁻¹ +
            √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) * √(M₄ + 3) * C_A / z.im ^ 2) ^ 2) * B_u * B_v
      have hU0 : Tendsto U atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ 2 * (M₄ + 3) * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 4 *
            (n k : ℝ)⁻¹) atTop (𝓝 0) := by simpa using hinv_n.const_mul _
        have h2 : Tendsto (fun k ↦ (‖z‖ / z.im) ^ 2 * C_A ^ 2 / z.im ^ 3 * (n k : ℝ)⁻¹)
            atTop (𝓝 0) := by simpa using hinv_n.const_mul _
        have h3 : Tendsto (fun k ↦ √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) * √(M₄ + 3) * C_A /
            z.im ^ 2) atTop (𝓝 0) := by
          simpa using (((Real.continuous_sqrt.continuousAt.tendsto.comp hβ0).mul_const
            (√(M₄ + 3))).mul_const C_A).div_const (z.im ^ 2)
        have h4 : Tendsto (fun k ↦ 2 * ((‖z‖ / z.im) ^ 2 * C_A ^ 2 / z.im ^ 3 * (n k : ℝ)⁻¹ +
            √(betaErrSq (p k) (n k) M₄ ‖A k‖ z) * √(M₄ + 3) * C_A / z.im ^ 2) ^ 2)
            atTop (𝓝 0) := by
          simpa using (((h2.add h3).pow 2).const_mul 2)
        simpa [U] using ((h1.add h4).mul_const B_u).mul_const B_v
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hU0
      filter_upwards [hW] with k hWk
      have hbd := integral_norm_bilinear_sub_detResolvent_sq_le (hS.sampleSize_pos k) (hA_psd k)
        hWk (u k) (v k) hz
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      have hAn := hA_norm k
      have huk := hu k
      have hvk := hv k
      refine hbd.trans ?_
      have hrew1 : 2 * (M₄ + 3) * ‖A k‖ ^ 2 * (‖z‖ / z.im) ^ 2 / ((n k : ℝ) * z.im ^ 4) =
          2 * (M₄ + 3) * ‖A k‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ := by
        field_simp [hn_pos.ne', hz.ne']
      have hrew2 : (‖z‖ / z.im) ^ 2 * ‖A k‖ ^ 2 / ((n k : ℝ) * z.im ^ 3) =
          (‖z‖ / z.im) ^ 2 * ‖A k‖ ^ 2 / z.im ^ 3 * (n k : ℝ)⁻¹ := by
        field_simp [hn_pos.ne', hz.ne']
      rw [hrew1, hrew2]
      dsimp only [U]
      have hsu : 0 ≤ ∑ i : Fin (p k), ‖u k i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsv : 0 ≤ ∑ i : Fin (p k), ‖v k i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      gcongr
  have hD_err : Tendsto (fun k ↦ ‖star (u k) ⬝ᵥ ((detResolvent P (A k) (W k) z -
      (b₀ • ofRealMat (A k) - z • 1)⁻¹) *ᵥ (v k))‖) atTop (𝓝 0) := by
    have hU0 : Tendsto (fun k ↦
        z.im⁻¹ * (‖detBeta P (A k) (W k) z - b₀‖ * C_A) * z.im⁻¹ * √B_u * √B_v) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ ‖detBeta P (A k) (W k) z - b₀‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hb_lim
      simpa using
        ((((h0.mul_const C_A).const_mul z.im⁻¹).mul_const z.im⁻¹).mul_const √B_u).mul_const
        √B_v
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hU0
    filter_upwards [hW] with k hWk
    have hbk_im := (detBeta_spec (hA_psd k) hWk.1.aemeasurable hz).2.2.1
    have h1 := norm_bilinear_le
      (detResolvent P (A k) (W k) z - (b₀ • ofRealMat (A k) - z • 1)⁻¹) (u k) (v k)
    have h2 := l2_opNorm_inv_smul_sub_inv_smul_le (hA_psd k) hz hbk_im hb₀_im
    have hAn := hA_norm k
    have huk := hu k
    have hvk := hv k
    exact h1.trans (by gcongr; exact h2.trans (by gcongr))
  rw [tendstoInMeasure_iff_norm] at hR_sub_D ⊢
  intro ε hε
  have hD_small : ∀ᶠ k in atTop, ‖star (u k) ⬝ᵥ ((detResolvent P (A k) (W k) z -
      (b₀ • ofRealMat (A k) - z • 1)⁻¹) *ᵥ (v k))‖ ≤ ε / 2 :=
    (hD_err.eventually (gt_mem_nhds (half_pos hε))).mono fun _ h ↦ h.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hR_sub_D (ε / 2) (half_pos hε)) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hD_small] with k hk
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  have hsplit : star (u k) ⬝ᵥ ((anisotropicResolvent (A k) (W k ω) z -
      (b₀ • ofRealMat (A k) - z • 1)⁻¹) *ᵥ (v k)) =
      star (u k) ⬝ᵥ ((anisotropicResolvent (A k) (W k ω) z -
        detResolvent P (A k) (W k) z) *ᵥ (v k)) +
      star (u k) ⬝ᵥ ((detResolvent P (A k) (W k) z -
        (b₀ • ofRealMat (A k) - z • 1)⁻¹) *ᵥ (v k)) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, sub_add_sub_cancel]
  rw [hsplit] at hω
  linarith [norm_add_le
    (star (u k) ⬝ᵥ ((anisotropicResolvent (A k) (W k ω) z -
      detResolvent P (A k) (W k) z) *ᵥ (v k)))
    (star (u k) ⬝ᵥ ((detResolvent P (A k) (W k) z -
      (b₀ • ofRealMat (A k) - z • 1)⁻¹) *ᵥ (v k)))]

end BoundedConvergence

/-! ### Diagonal Borel–Cantelli subsequence lemma and LSD convergence in probability -/

section LimitingSpectralDistributionInProb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Countable diagonal Borel–Cantelli extraction**: if a countable family of sequences
`f a k` converges in probability to `g a`, then there exists a single strictly increasing
subsequence `φ` along which `f a (φ k) → g a` almost surely simultaneously for all `a`. -/
theorem exists_subseq_ae_tendsto_forall {α E : Type*} [Countable α] [PseudoEMetricSpace E]
    {f : α → ℕ → Ω → E} {g : α → Ω → E}
    (h : ∀ a, TendstoInMeasure P (f a) atTop (g a)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a, ∀ᵐ ω ∂P, Tendsto (fun k ↦ f a (φ k) ω) atTop (𝓝 (g a ω)) := by
  rcases isEmpty_or_nonempty α with hempty | hne
  · exact ⟨id, strictMono_id, fun a ↦ isEmptyElim a⟩
  obtain ⟨e, he⟩ := exists_surjective_nat α
  have hstep : ∀ (m N : ℕ), ∃ k > N, ∀ j ≤ m,
      P {ω | ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) ≤ edist (f (e j) k ω) (g (e j) ω)} ≤
        ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := fun m N ↦ by
    have hpos : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
      have h2 : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
      exact ENNReal.pow_pos h2 (m + 1)
    have hall : ∀ᶠ k in atTop, N < k ∧ ∀ j ∈ Finset.range (m + 1),
        P {ω | ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) ≤ edist (f (e j) k ω) (g (e j) ω)} <
          ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
      refine (eventually_gt_atTop N).and ?_
      rw [eventually_all_finset]
      intro j _
      exact (h (e j) (((2 : ℝ≥0∞)⁻¹) ^ (m + 1)) hpos).eventually (gt_mem_nhds hpos)
    obtain ⟨k, hkN, hkj⟩ := hall.exists
    exact ⟨k, hkN, fun j hj ↦ (hkj j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).le⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
    fun m prev ↦ Classical.choose (hstep (m + 1) prev)
  have hφ_lt : ∀ m, φ m < φ (m + 1) := fun m ↦
    (Classical.choose_spec (hstep (m + 1) (φ m))).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_lt
  have hφ_bd : ∀ m j, j ≤ m →
      P {ω | ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) ≤ edist (f (e j) (φ m) ω) (g (e j) ω)} ≤
        ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := fun m j hj ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2 j hj
    | succ m => exact (Classical.choose_spec (hstep (m + 1) (φ m))).2 j hj
  refine ⟨φ, hφ_mono, fun a ↦ ?_⟩
  obtain ⟨j, rfl⟩ := he a
  let s : ℕ → Set Ω := fun m ↦
    {ω | ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) ≤ edist (f (e j) (φ m) ω) (g (e j) ω)}
  have hsum_ne_top : ∑' m : ℕ, P (s m) ≠ ⊤ := by
    let u : ℕ → ℝ≥0∞ := fun m ↦ if m < j then 1 else ((2 : ℝ≥0∞)⁻¹) ^ (m + 1)
    have hle : ∀ m, P (s m) ≤ u m := fun m ↦ by
      dsimp only [u]
      split_ifs with hmj
      · exact prob_le_one
      · exact hφ_bd m j (Nat.le_of_not_lt hmj)
    have hgeom : ∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ m ≠ ⊤ := by
      rw [ENNReal.tsum_geometric]
      have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
      exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne'
    have hu_le : ∀ m, u m ≤ (if m < j then 1 else 0) + ((2 : ℝ≥0∞)⁻¹) ^ m := fun m ↦ by
      dsimp only [u]
      split_ifs with hmj
      · exact le_self_add
      · rw [zero_add, pow_succ]
        exact mul_le_of_le_one_right bot_le (ENNReal.inv_le_one.mpr (by norm_num))
    have hfin : ∑' m : ℕ, (if m < j then (1 : ℝ≥0∞) else 0) ≠ ⊤ := by
      have hsum_eq : ∑' m : ℕ, (if m < j then (1 : ℝ≥0∞) else 0) =
          ∑ m ∈ Finset.range j, (1 : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := Finset.range j)]
        · refine Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
        · intro m hm; simp [Finset.mem_range.not.mp hm]
      rw [hsum_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact ENNReal.natCast_ne_top j
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, hgeom⟩) ?_
    calc ∑' m : ℕ, P (s m)
        ≤ ∑' m : ℕ, ((if m < j then (1 : ℝ≥0∞) else 0) + ((2 : ℝ≥0∞)⁻¹) ^ m) :=
          tsum_le_tsum fun m ↦ (hle m).trans (hu_le m)
      _ = (∑' m : ℕ, (if m < j then (1 : ℝ≥0∞) else 0)) + ∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ m :=
          CompleteLattice.summable.tsum_add CompleteLattice.summable
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  rw [EMetric.tendsto_nhds]
  intro ε hε
  have hpow0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (m + 1)) atTop (𝓝 0) := by
    have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
    exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hω, hpow0.eventually (gt_mem_nhds hε)] with m hm hlt
  exact (not_le.mp hm).trans hlt

/-- **Resolvent-transform criterion for `HasLimitingSpectralDistributionInProb`**: if for every
`z ∈ ℂ⁺` the empirical resolvent transform of `A k` converges in probability to
`resolventTransform μ z`, then `A k` has limiting spectral distribution `μ` in probability. -/
theorem hasLimitingSpectralDistributionInProb_of_tendstoInMeasure_resolventTransform
    {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA : ∀ k ω, (A k ω).IsHermitian)
    (hMeas : ∀ k i j, AEStronglyMeasurable (fun ω ↦ A k ω i j) P)
    {μ : Measure ℝ} (hμ : IsProbabilityMeasure μ)
    (hres : ∀ z : ℂ, 0 < z.im →
      TendstoInMeasure P
        (fun k ω ↦ resolventTransform ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) z)
        atTop (fun _ ↦ resolventTransform μ z)) :
    HasLimitingSpectralDistributionInProb P hA μ := by
  rw [hasLimitingSpectralDistributionInProb_iff]
  refine ⟨hμ, fun x hx ↦ ?_⟩
  rw [exists_seq_tendstoInMeasure_atTop_iff
    (fun k ↦ aestronglyMeasurable_cdf_spectralMeasure (hA k) (hMeas k) x)]
  intro ns hns
  obtain ⟨D, hD_sub, hD_count, hD_dense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace
      {z : ℂ | 0 < z.im}).exists_countable_dense_subset
  have hD_cnt : Countable D := hD_count.to_subtype
  obtain ⟨ns', hns', hae_D⟩ := exists_subseq_ae_tendsto_forall (α := D)
    (f := fun z k ω ↦ resolventTransform ((A (ns k) ω).spectralMeasure (hA (ns k) ω) : Measure ℝ)
      z.1)
    (g := fun z _ ↦ resolventTransform μ z.1)
    fun z ↦ (hres z.1 (hD_sub z.2)).comp hns.tendsto_atTop
  refine ⟨ns', hns', ?_⟩
  have hweak : ∀ᵐ ω ∂P, Tendsto (fun k ↦ (A (ns (ns' k)) ω).spectralMeasure (hA (ns (ns' k)) ω))
      atTop (𝓝 ⟨μ, hμ⟩) :=
    ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform_of_subset_closure
      hD_count hD_dense fun z hz ↦ hae_D ⟨z, hz⟩
  have hcont : ContinuousAt (cdf μ) x := (Measure.continuousAt_cdf_iff μ x).2 hx
  filter_upwards [hweak] with ω hω
  exact ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hω hcont

end LimitingSpectralDistributionInProb

/-! ### Truncation transfer and unbounded main theorems -/

section UnboundedMain

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Index-shift wrapper for `tendsto_measure_l2_opNorm_sampleCovariance_gt` accepting an
eventually-bounded sequence of `4 (n k)^(1/3)`-bounded standardized arrays. -/
theorem tendsto_measure_l2_opNorm_sampleCovariance_gt_eventually
    {p n : ℕ → ℕ} {c M₄ : ℝ} (hS : IsMarchenkoPasturSchedule p n c)
    {W : ∀ j, Ω → Matrix (Fin (p j)) (Fin (n j)) ℝ}
    (hW : ∀ᶠ j in atTop,
      IsBoundedStandardizedArray (W j) P (4 * (n j : ℝ) ^ ((1 : ℝ) / 3)) M₄) :
    Tendsto (fun j ↦ P {ω | 32 * (2 + c) < ‖Matrix.sampleCovariance (W j ω)‖})
      atTop (𝓝 0) := by
  rw [eventually_atTop] at hW
  obtain ⟨N, hN⟩ := hW
  have hS_shift : IsMarchenkoPasturSchedule (fun k ↦ p (k + N)) (fun k ↦ n (k + N)) c := by
    rw [isMarchenkoPasturSchedule_iff]
    exact ⟨fun k ↦ hS.featureDim_pos (k + N), fun k ↦ hS.sampleSize_pos (k + N),
      hS.tendsto_sampleSize_atTop.comp (tendsto_add_atTop_nat N), hS.aspectRatio_pos,
      hS.tendsto_aspectRatio.comp (tendsto_add_atTop_nat N)⟩
  have hlim := tendsto_measure_l2_opNorm_sampleCovariance_gt hS_shift
    (W := fun k ↦ W (k + N)) (fun k ↦ hN (k + N) (Nat.le_add_left N k))
  exact (tendsto_add_atTop_iff_nat N).1 hlim

/-- **Truncation operator-norm transfer**: if `W k` is eventually a `4 (n k)^(1/3)`-bounded
standardized array and `‖(√(n k))⁻¹ • (Z k - W k)‖ → 0` in probability, then for any bounded
sequence of PSD population covariances `A k`,
`‖anisotropicSampleCovariance (A k) (Z k) - anisotropicSampleCovariance (A k) (W k)‖ → 0`
in probability. -/
theorem tendstoInMeasure_l2_opNorm_anisotropicSampleCovariance_sub_of_trunc
    {p n : ℕ → ℕ} {c M₄ C_A : ℝ} (hS : IsMarchenkoPasturSchedule p n c) (hCA : 0 ≤ C_A)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_norm : ∀ k, ‖A k‖ ≤ C_A)
    {Z W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hW : ∀ᶠ k in atTop,
      IsBoundedStandardizedArray (W k) P (4 * (n k : ℝ) ^ ((1 : ℝ) / 3)) M₄)
    (hdiff : TendstoInMeasure P
      (fun k ω ↦ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖) atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P
      (fun k ω ↦ ‖Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
        Matrix.anisotropicSampleCovariance (A k) (W k ω)‖) atTop (fun _ ↦ (0 : ℝ)) := by
  have hW_op := tendsto_measure_l2_opNorm_sampleCovariance_gt_eventually hS hW
  rw [tendstoInMeasure_iff_norm] at hdiff ⊢
  intro ε hε
  set K₀ : ℝ := 2 * √(32 * (2 + c)) + 1
  have hK₀ : 0 < K₀ := by positivity
  set δ : ℝ := min 1 (ε / (2 * (C_A + 1) * K₀))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hlim_sum : Tendsto (fun k ↦
      P {ω | 32 * (2 + c) < ‖Matrix.sampleCovariance (W k ω)‖} +
      P {ω | δ ≤ ‖‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖ - 0‖}) atTop (𝓝 0) := by
    simpa using hW_op.add (hdiff δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards with k
  have hsub :
      {ω | ε ≤ ‖‖Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
          Matrix.anisotropicSampleCovariance (A k) (W k ω)‖ - 0‖} ⊆
      {ω | 32 * (2 + c) < ‖Matrix.sampleCovariance (W k ω)‖} ∪
      {ω | δ ≤ ‖‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖ - 0‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, sub_zero, norm_norm]
      at hnot hω
    rcases hnot with ⟨hW_le, hD_lt⟩
    have hY_sq : ‖((Real.sqrt (n k) : ℝ)⁻¹ • W k ω)‖ ^ 2 =
        ‖Matrix.sampleCovariance (W k ω)‖ :=
      Matrix.l2_opNorm_inv_sqrt_smul_sq (hS.sampleSize_pos k) (W k ω)
    have hY_le : ‖((Real.sqrt (n k) : ℝ)⁻¹ • W k ω)‖ ≤ √(32 * (2 + c)) :=
      Real.le_sqrt_of_sq_le (hY_sq.le.trans hW_le)
    have hD_le1 : ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖ ≤ 1 :=
      hD_lt.le.trans (min_le_left _ _)
    have hpert := Matrix.l2_opNorm_anisoSampleCov_sub_le (hS.sampleSize_pos k)
      (hA_psd k) (Z k ω) (W k ω)
    have hAn : ‖A k‖ ≤ C_A + 1 := (hA_norm k).trans (by linarith)
    have htot : ‖Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
        Matrix.anisotropicSampleCovariance (A k) (W k ω)‖ < ε := by
      calc ‖Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
            Matrix.anisotropicSampleCovariance (A k) (W k ω)‖
          ≤ ‖A k‖ * ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖ *
              (2 * ‖((Real.sqrt (n k) : ℝ)⁻¹ • W k ω)‖ +
                ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖) := hpert
        _ ≤ (C_A + 1) * ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖ * K₀ := by
              have hsum : 2 * ‖((Real.sqrt (n k) : ℝ)⁻¹ • W k ω)‖ +
                  ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖ ≤ K₀ := by
                dsimp only [K₀]; linarith
              exact mul_le_mul (mul_le_mul_of_nonneg_right hAn (norm_nonneg _)) hsum
                (by positivity) (by positivity)
        _ < (C_A + 1) * δ * K₀ := by
              have h1 : (C_A + 1) * ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖ <
                  (C_A + 1) * δ := mul_lt_mul_of_pos_left hD_lt (by positivity)
              exact mul_lt_mul_of_pos_right h1 hK₀
        _ ≤ (C_A + 1) * (ε / (2 * (C_A + 1) * K₀)) * K₀ := by
              gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp [(show (C_A + 1 : ℝ) ≠ 0 by positivity), hK₀.ne']
        _ < ε := half_lt_self hε
    exact htot.not_ge hω
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- **Global deterministic Silverstein–Marchenko–Pastur law in probability**: for uniformly
operator-norm-bounded PSD deterministic matrices `A k` whose spectral measures converge weakly to
`H` (`IsCompactNonnegProbMeasure H`) and standardized fourth-moment arrays `Z k` satisfying uniform
fourth-moment integrability along a Marchenko–Pastur schedule `(p, n, c)`,
`anisotropicSampleCovariance (A k) (Z k)` has limiting spectral distribution
`generalizedMarchenkoPasturMeasure c H` in probability. -/
theorem anisotropicSampleCovariance_hasLimitingSpectralDistributionInProb
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ C_A : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hCA : 0 ≤ C_A)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_norm : ∀ k, ‖A k‖ ≤ C_A) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (hA_lim : Tendsto (fun k ↦ (A k).spectralMeasure (hA_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P) :
    HasLimitingSpectralDistributionInProb P
      (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω))
      (generalizedMarchenkoPasturMeasure c H) := by
  have hM4 : 0 ≤ M₄ :=
    (integral_nonneg fun ω ↦ by positivity).trans
      ((hZ 0).integral_pow_four_entry_le (Classical.arbitrary _) ⟨0, hS.sampleSize_pos 0⟩)
  obtain ⟨φ, _, hW_ev, hdiff⟩ := exists_truncRescale_approximation hS hZ hUI
  let W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ := fun k ω ↦ φ k (Z k ω)
  have hMZ_MW := tendstoInMeasure_l2_opNorm_anisotropicSampleCovariance_sub_of_trunc
    hS hCA hA_psd hA_norm hW_ev hdiff
  have hMeas : ∀ k i j, AEStronglyMeasurable
      (fun ω ↦ Matrix.anisotropicSampleCovariance (A k) (Z k ω) i j) P := fun k i j ↦ by
    have hcont : Continuous (fun M : Matrix (Fin (p k)) (Fin (n k)) ℝ ↦
        Matrix.anisotropicSampleCovariance (A k) M i j) := by
      simp only [Matrix.anisotropicSampleCovariance_def, Matrix.sampleCovariance_def,
        Fintype.card_fin, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.conjTranspose_apply, star_trivial]
      fun_prop
    exact (hcont.measurable.comp_aemeasurable (hZ k).aemeasurable).aestronglyMeasurable
  have hμ := (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hS.aspectRatio_pos
    hH).isProbabilityMeasure
  refine hasLimitingSpectralDistributionInProb_of_tendstoInMeasure_resolventTransform
    (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) hMeas hμ fun z hz ↦ ?_
  have hW_res := tendstoInMeasure_resolventTransform_bounded hS (by positivity) hA_psd hA_norm
    hH hA_lim hW_ev hz
  rw [tendstoInMeasure_iff_norm] at hW_res hMZ_MW ⊢
  intro ε hε
  have hlim_sum := (hW_res (ε / 2) (half_pos hε)).add (hMZ_MW (ε / 2 * z.im ^ 2) (by positivity))
  rw [add_zero] at hlim_sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards with k
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero, norm_norm] at hω ⊢
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  have hstab := norm_resolventTransform_spectralMeasure_real_sub_le
    (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω))
    (Matrix.isHermitian_anisotropicSampleCovariance (A k) (W k ω)) hz
  have hdiff_lt : ‖resolventTransform
      ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
      (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) z -
      resolventTransform ((Matrix.anisotropicSampleCovariance (A k) (W k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (W k ω)) : Measure ℝ) z‖ < ε / 2 := by
    calc _ ≤ z.im⁻¹ * ‖Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
            Matrix.anisotropicSampleCovariance (A k) (W k ω)‖ * z.im⁻¹ := hstab
      _ < z.im⁻¹ * (ε / 2 * z.im ^ 2) * z.im⁻¹ := by gcongr
      _ = ε / 2 := by field_simp [hz.ne']
  have htri : ‖resolventTransform
      ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
      (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) z -
      resolventTransform (generalizedMarchenkoPasturMeasure c H) z‖ < ε := by
    have heq : resolventTransform
        ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) z -
        resolventTransform (generalizedMarchenkoPasturMeasure c H) z =
        (resolventTransform ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) z -
         resolventTransform ((Matrix.anisotropicSampleCovariance (A k) (W k ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance (A k) (W k ω)) : Measure ℝ) z) +
        (resolventTransform ((Matrix.anisotropicSampleCovariance (A k) (W k ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance (A k) (W k ω)) : Measure ℝ) z -
         resolventTransform (generalizedMarchenkoPasturMeasure c H) z) := by ring
    rw [heq]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact htri.not_ge hω

/-- **Global deterministic bilinear resolvent convergence in probability** for unbounded
standardized fourth-moment arrays satisfying uniform fourth-moment integrability. -/
theorem tendstoInMeasure_bilinear_anisotropicResolvent_sub_det
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ C_A B_u B_v : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hCA : 0 ≤ C_A)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_norm : ∀ k, ‖A k‖ ≤ C_A) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (hA_lim : Tendsto (fun k ↦ (A k).spectralMeasure (hA_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P)
    (u v : ∀ k, Fin (p k) → ℂ)
    (hu : ∀ k, ∑ i : Fin (p k), ‖u k i‖ ^ 2 ≤ B_u)
    (hv : ∀ k, ∑ i : Fin (p k), ‖v k i‖ ^ 2 ≤ B_v)
    {z : ℂ} (hz : 0 < z.im) :
    TendstoInMeasure P
      (fun k ω ↦ star (u k) ⬝ᵥ
        ((anisotropicResolvent (A k) (Z k ω) z -
          ((-z * generalizedCompanionMPStieltjes c H z) • ofRealMat (A k) - z • 1)⁻¹) *ᵥ (v k)))
      atTop (fun _ ↦ (0 : ℂ)) := by
  have hM4 : 0 ≤ M₄ :=
    (integral_nonneg fun ω ↦ by positivity).trans
      ((hZ 0).integral_pow_four_entry_le (Classical.arbitrary _) ⟨0, hS.sampleSize_pos 0⟩)
  obtain ⟨φ, _, hW_ev, hdiff⟩ := exists_truncRescale_approximation hS hZ hUI
  let W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ := fun k ω ↦ φ k (Z k ω)
  have hMZ_MW := tendstoInMeasure_l2_opNorm_anisotropicSampleCovariance_sub_of_trunc
    hS hCA hA_psd hA_norm hW_ev hdiff
  have hW_bilin := tendstoInMeasure_bilinear_anisotropicResolvent_bounded hS (by positivity)
    hCA hA_psd hA_norm hH hA_lim hW_ev u v hu hv hz
  set b₀ := -z * generalizedCompanionMPStieltjes c H z
  rw [tendstoInMeasure_iff_norm] at hW_bilin hMZ_MW ⊢
  intro ε hε
  set K_uv : ℝ := √B_u * √B_v + 1
  have hK_uv : 0 < K_uv := by positivity
  have hlim_sum := (hW_bilin (ε / 2) (half_pos hε)).add
    (hMZ_MW (ε / 2 * z.im ^ 2 / K_uv) (by positivity))
  rw [add_zero] at hlim_sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards with k
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero, norm_norm] at hω ⊢
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  set R_Z := anisotropicResolvent (A k) (Z k ω) z
  set R_W := anisotropicResolvent (A k) (W k ω) z
  have hHZ : (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω))).IsHermitian :=
    isHermitian_ofRealMat (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω))
  have hHW : (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (W k ω))).IsHermitian :=
    isHermitian_ofRealMat (Matrix.isHermitian_anisotropicSampleCovariance (A k) (W k ω))
  have hRZ_mul : R_Z * (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1
      (hHZ.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne')))
  have hRW_mul : (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (W k ω)) - z • 1) * R_W = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      (hHW.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne')))
  have hR_diff : R_Z - R_W = -(R_Z * ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
      Matrix.anisotropicSampleCovariance (A k) (W k ω)) * R_W) := by
    calc R_Z - R_W
        = R_Z * 1 - 1 * R_W := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = R_Z * ((ofRealMat (Matrix.anisotropicSampleCovariance (A k) (W k ω)) - z • 1) * R_W) -
            (R_Z * (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)) *
              R_W := by
            rw [hRW_mul, hRZ_mul]
      _ = R_Z * ((ofRealMat (Matrix.anisotropicSampleCovariance (A k) (W k ω)) - z • 1) -
            (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)) * R_W := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul]
      _ = -(R_Z * (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) -
            ofRealMat (Matrix.anisotropicSampleCovariance (A k) (W k ω))) * R_W) := by
            rw [sub_sub_sub_cancel_right, ← neg_sub (ofRealMat _), Matrix.mul_neg, Matrix.neg_mul]
      _ = -(R_Z * ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
            Matrix.anisotropicSampleCovariance (A k) (W k ω)) * R_W) := by rw [ofRealMat_sub]
  have hop_diff : ‖R_Z - R_W‖ ≤ z.im⁻¹ *
      ‖Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
        Matrix.anisotropicSampleCovariance (A k) (W k ω)‖ * z.im⁻¹ := by
    rw [hR_diff, norm_neg]
    calc ‖R_Z * ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
            Matrix.anisotropicSampleCovariance (A k) (W k ω)) * R_W‖
        ≤ ‖R_Z‖ * ‖ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
            Matrix.anisotropicSampleCovariance (A k) (W k ω))‖ * ‖R_W‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ z.im⁻¹ * ‖Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
            Matrix.anisotropicSampleCovariance (A k) (W k ω)‖ * z.im⁻¹ := by
          gcongr
          · exact l2_opNorm_anisotropicResolvent_le (A k) (Z k ω) hz
          · exact l2_opNorm_ofRealMat_le _
          · exact l2_opNorm_anisotropicResolvent_le (A k) (W k ω) hz
  have hbilin_diff : ‖star (u k) ⬝ᵥ ((R_Z - R_W) *ᵥ (v k))‖ < ε / 2 := by
    have hnb := norm_bilinear_le (R_Z - R_W) (u k) (v k)
    have huk := hu k
    have hvk := hv k
    have hprod_le : √(∑ i : Fin (p k), ‖u k i‖ ^ 2) * √(∑ i : Fin (p k), ‖v k i‖ ^ 2) ≤ K_uv := by
      have : √(∑ i : Fin (p k), ‖u k i‖ ^ 2) * √(∑ i : Fin (p k), ‖v k i‖ ^ 2) ≤ √B_u * √B_v := by
        gcongr
      dsimp only [K_uv]; linarith
    calc ‖star (u k) ⬝ᵥ ((R_Z - R_W) *ᵥ (v k))‖
        ≤ ‖R_Z - R_W‖ * (√(∑ i : Fin (p k), ‖u k i‖ ^ 2) * √(∑ i : Fin (p k), ‖v k i‖ ^ 2)) := by
          linarith [hnb]
      _ ≤ (z.im⁻¹ * ‖Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
            Matrix.anisotropicSampleCovariance (A k) (W k ω)‖ * z.im⁻¹) * K_uv :=
          mul_le_mul hop_diff hprod_le (by positivity) (by positivity)
      _ < (z.im⁻¹ * (ε / 2 * z.im ^ 2 / K_uv) * z.im⁻¹) * K_uv := by gcongr
      _ = ε / 2 := by field_simp [hz.ne', hK_uv.ne']
  have hsplit : star (u k) ⬝ᵥ ((R_Z - (b₀ • ofRealMat (A k) - z • 1)⁻¹) *ᵥ (v k)) =
      star (u k) ⬝ᵥ ((R_Z - R_W) *ᵥ (v k)) +
      star (u k) ⬝ᵥ ((R_W - (b₀ • ofRealMat (A k) - z • 1)⁻¹) *ᵥ (v k)) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, sub_add_sub_cancel]
  have htot : ‖star (u k) ⬝ᵥ ((R_Z - (b₀ • ofRealMat (A k) - z • 1)⁻¹) *ᵥ (v k))‖ < ε := by
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact htot.not_ge hω

end UnboundedMain

end ProbabilityTheory
