/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.ContinuousWavelet.Basic
public import PaperLib.Analysis.FractionalCalculus.WeylFourier
public import PaperLib.Analysis.Fourier.MeyerWavelet.Reconstruction

import PaperLib.Analysis.PDE.LogarithmicLaplacian.ConvolutionMultiplier
import PaperLib.Analysis.TranslationalTiling.Periodicity

/-!
# Wavelet Admissibility, Calderón–Moyal Identity, and Time-Frequency Obstruction

This module establishes wavelet admissibility and the Calderón–Moyal orthogonality and energy
identities both on $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and on full $L^2(\mathbb{R})$,
together with the analytic time-frequency localization obstruction and concrete admissible and
non-admissible wavelet witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MeasureTheory.waveletAdmissibilityConst`,
  `MeasureTheory.waveletAdmissibilityConst_eq_inv_two_pi_mul_angularFourier`,
  `MeasureTheory.IsAdmissibleWavelet`, `MeasureTheory.IsAdmissibleWavelet.fourier_zero_eq_zero`:
  admissibility constant, predicate, and necessity of the zero-mean condition for `L¹` wavelets.
* `MeasureTheory.waveletAdmissibilityConstLp`,
  `MeasureTheory.IsAdmissibleWaveletLp`,
  `MeasureTheory.isAdmissibleWaveletLp_toLp_iff`,
  `MeasureTheory.isAdmissibleWaveletLp_bandlimitedTest`:
  `L²(ℝ)` admissibility constant and predicate via `Lp.bochnerPlancherelEquiv`.
* `MeasureTheory.cwtFreqKernel`, `MeasureTheory.cwtFreqKernel_integrable_and_memLp`,
  `MeasureTheory.bochnerFourierInv_cwtFreqKernel_eq`,
  `MeasureTheory.integral_b_cwt_mul_conj`, `MeasureTheory.integral_norm_sq_cwt_eq`,
  `MeasureTheory.integral_scale_bochnerFourier_sq`,
  `MeasureTheory.integrable_cwtEnergyDensity`:
  frequency-space CWT kernel and single-scale Plancherel/Fubini identities.
* `MeasureTheory.integral_scale_lp_bochnerPlancherel_sq`,
  `MeasureTheory.integrable_cwtEnergyDensityLp`,
  `MeasureTheory.cwtLp_moyal_orthogonality`, `MeasureTheory.cwtLp_moyal_energy`,
  `MeasureTheory.cwt_moyal_orthogonality_memLp`, `MeasureTheory.cwt_moyal_energy_memLp`:
  full-`L²(ℝ)` Calderón–Moyal orthogonality and energy identities without `L¹` assumptions.
* `MeasureTheory.cwt_moyal_orthogonality`, `MeasureTheory.cwt_moyal_energy`:
  Calderón–Moyal orthogonality and energy identities on `L¹(ℝ) ∩ L²(ℝ)`.
* `MeasureTheory.ae_eq_zero_of_compactSupport_time_and_fourier`,
  `MeasureTheory.bochnerFourier_bandlimitedTest`,
  `MeasureTheory.isAdmissibleWavelet_bandlimitedTest`,
  `MeasureTheory.not_isAdmissibleWavelet_zero`,
  `MeasureTheory.not_isAdmissibleWavelet_gaussian`:
  time-frequency localization obstruction and concrete positive/negative wavelet witnesses.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open PaperLib.MeasureTheory (norm_bochnerFourier_le continuous_bochnerFourier)
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace MeasureTheory

private lemma ae_ne_zero_real : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : (∫ x, (f x : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

private lemma norm_bochnerFourier_real_le (ψ : ℝ → ℂ) (ω : ℝ) :
    ‖bochnerFourier ψ ω‖ ≤ ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖ := by
  simpa only [Module.finrank_self ℝ, Nat.cast_one] using norm_bochnerFourier_le ψ ω

private lemma not_integrableOn_Ioc_inv_pos {δ : ℝ} (hδ : 0 < δ) :
    ¬ IntegrableOn (fun ω : ℝ ↦ ω⁻¹) (Ioc 0 δ) volume := by
  intro hint
  have hnonneg : ∀ᵐ ω ∂(volume.restrict (Ioc 0 δ)), 0 ≤ ω⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω hω; exact inv_nonneg.mpr hω.1.le
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((∫ ω in Ioc 0 δ, ω⁻¹) + 1))
  let ε : ℝ := δ / ((N : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < δ := by
    dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
    have hN1 : (1 : ℝ) < (N : ℝ) + 1 := by linarith [Real.exp_pos ((∫ ω in Ioc 0 δ, ω⁻¹) + 1)]
    nlinarith
  have hle : (∫ ω in Ioc ε δ, ω⁻¹) ≤ ∫ ω in Ioc 0 δ, ω⁻¹ :=
    setIntegral_mono_set hint hnonneg (.of_forall fun x hx ↦ ⟨hε_pos.trans hx.1, hx.2⟩)
  have heval : (∫ ω in Ioc ε δ, ω⁻¹) = Real.log (δ / ε) := by
    rw [← intervalIntegral.integral_of_le hε_lt.le, integral_inv_of_pos hε_pos hδ]
  have hlog_gt : (∫ ω in Ioc 0 δ, ω⁻¹) + 1 < Real.log (δ / ε) := by
    have hdiv_eq : δ / ε = (N : ℝ) + 1 := by dsimp only [ε]; field_simp [hδ.ne']
    rw [hdiv_eq, Real.lt_log_iff_exp_lt (by positivity)]; linarith
  linarith

/-! ### 1. Wavelet Admissibility Constant and Zero-Mean Necessity -/

section Admissibility

/-- Normalized angular-frequency wavelet admissibility integral
`∫ ω, ‖bochnerFourier ψ ω‖ ^ 2 / |ω|`. -/
@[expose] def waveletAdmissibilityConst (ψ : ℝ → ℂ) : ℝ :=
  ∫ ω : ℝ, ‖bochnerFourier ψ ω‖ ^ 2 / |ω|

/-- Definitional unfolding of `MeasureTheory.waveletAdmissibilityConst`. -/
theorem waveletAdmissibilityConst_def (ψ : ℝ → ℂ) :
    waveletAdmissibilityConst ψ = ∫ ω : ℝ, ‖bochnerFourier ψ ω‖ ^ 2 / |ω| := rfl

/-- Evaluation formula for `MeasureTheory.waveletAdmissibilityConst`. -/
@[simp, grind =]
theorem waveletAdmissibilityConst_apply (ψ : ℝ → ℂ) :
    waveletAdmissibilityConst ψ = ∫ ω : ℝ, ‖bochnerFourier ψ ω‖ ^ 2 / |ω| := rfl

/-- `waveletAdmissibilityConst ψ` is always nonnegative. -/
theorem waveletAdmissibilityConst_nonneg (ψ : ℝ → ℂ) : 0 ≤ waveletAdmissibilityConst ψ :=
  integral_nonneg fun ω ↦ div_nonneg (sq_nonneg _) (abs_nonneg ω)

/-- Explicit relation between `waveletAdmissibilityConst ψ` and the unnormalized angular-frequency
Fourier transform `MeasureTheory.angularFourier ψ`:
`waveletAdmissibilityConst ψ = (2π)⁻¹ * ∫ ω, ‖angularFourier ψ ω‖ ^ 2 / |ω|`. -/
theorem waveletAdmissibilityConst_eq_inv_two_pi_mul_angularFourier (ψ : ℝ → ℂ) :
    waveletAdmissibilityConst ψ =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖angularFourier ψ ω‖ ^ 2 / |ω| := by
  rw [waveletAdmissibilityConst_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [bochnerFourier_def, Module.finrank_self ℝ]
  simp only [Nat.cast_one, RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul,
    norm_mul, Complex.norm_real]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpi_pos.le _), mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hpi_pos.le]
  have hexp : -(1 : ℝ) / 2 * (2 : ℕ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, mul_div_assoc, angularFourier_def]
  have hint : (∫ x : ℝ, Complex.exp (-((ω * x : ℝ) : ℂ) * Complex.I) * ψ x) =
      ∫ x : ℝ, Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * ψ x :=
    integral_congr_ae (.of_forall fun t ↦ by
      dsimp only; congr 2; push_cast; ring)
  rw [hint]

/-- A function `ψ : ℝ → ℂ` is an admissible mother wavelet if `ψ ∈ L²(ℝ)`, its admissibility
integral is finite, and `0 < waveletAdmissibilityConst ψ`. -/
@[expose] def IsAdmissibleWavelet (ψ : ℝ → ℂ) : Prop :=
  MemLp ψ 2 volume ∧ 0 < waveletAdmissibilityConst ψ ∧
    Integrable (fun ω : ℝ ↦ ‖bochnerFourier ψ ω‖ ^ 2 / |ω|) volume

/-- Definitional unfolding of `MeasureTheory.IsAdmissibleWavelet`. -/
theorem isAdmissibleWavelet_def (ψ : ℝ → ℂ) :
    IsAdmissibleWavelet ψ =
      (MemLp ψ 2 volume ∧ 0 < waveletAdmissibilityConst ψ ∧
        Integrable (fun ω : ℝ ↦ ‖bochnerFourier ψ ω‖ ^ 2 / |ω|) volume) := rfl

/-- Characterization of `MeasureTheory.IsAdmissibleWavelet`. -/
@[simp, grind =]
theorem isAdmissibleWavelet_iff {ψ : ℝ → ℂ} :
    IsAdmissibleWavelet ψ ↔
      MemLp ψ 2 volume ∧ 0 < waveletAdmissibilityConst ψ ∧
        Integrable (fun ω : ℝ ↦ ‖bochnerFourier ψ ω‖ ^ 2 / |ω|) volume := Iff.rfl

/-- An admissible wavelet belongs to `L²(ℝ)`. -/
theorem IsAdmissibleWavelet.memLp_two {ψ : ℝ → ℂ} (hψ : IsAdmissibleWavelet ψ) :
    MemLp ψ 2 volume := hψ.1

/-- An admissible wavelet has strictly positive admissibility constant. -/
theorem IsAdmissibleWavelet.pos_admissibilityConst {ψ : ℝ → ℂ} (hψ : IsAdmissibleWavelet ψ) :
    0 < waveletAdmissibilityConst ψ := hψ.2.1

/-- An admissible wavelet has integrable `‖bochnerFourier ψ ω‖ ^ 2 / |ω|`. -/
theorem IsAdmissibleWavelet.integrable_div_abs {ψ : ℝ → ℂ} (hψ : IsAdmissibleWavelet ψ) :
    Integrable (fun ω : ℝ ↦ ‖bochnerFourier ψ ω‖ ^ 2 / |ω|) volume := hψ.2.2

/-- Necessity of the zero-mean condition for integrable admissible wavelets:
if `ψ ∈ L¹(ℝ)` is admissible, then `bochnerFourier ψ 0 = 0` (hence `∫ t, ψ t = 0`). -/
theorem IsAdmissibleWavelet.fourier_zero_eq_zero {ψ : ℝ → ℂ}
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ) :
    bochnerFourier ψ 0 = 0 := by
  by_contra hne
  have hpos0 : 0 < ‖bochnerFourier ψ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let c : ℝ := ‖bochnerFourier ψ 0‖ ^ 2 / 2
  have hc : 0 < c := half_pos hpos0
  have hclt : c < ((fun x : ℝ ↦ ‖bochnerFourier ψ x‖ ^ 2) 0) := by dsimp only [c]; linarith
  have hnhds : ∀ᶠ ω in nhds (0 : ℝ), c < ‖bochnerFourier ψ ω‖ ^ 2 :=
    ((continuous_pow 2).comp (continuous_bochnerFourier hψ).norm).continuousAt.tendsto
      (Ioi_mem_nhds hclt)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hnhds
  have hmono : IntegrableOn (fun ω : ℝ ↦ c * ω⁻¹) (Ioc 0 (δ / 2)) volume := by
    have hcontOn : ContinuousOn (fun ω : ℝ ↦ c * ω⁻¹) (Ioc 0 (δ / 2)) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun _ hx ↦ hx.1.ne')
    refine hadm.integrable_div_abs.integrableOn.mono'
      (hcontOn.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω hω
    have hlt : ω < δ := hω.2.trans_lt (half_lt_self hδ_pos)
    have hle := (hδ_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos hω.1]; exact hlt)).le
    have hval : ‖c * ω⁻¹‖ = c / |ω| := by
      rw [Real.norm_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr hω.1.le)),
        ← div_eq_mul_inv, abs_of_pos hω.1]
    rw [hval]
    exact div_le_div_of_nonneg_right hle (abs_nonneg ω)
  have hinv : IntegrableOn (fun ω : ℝ ↦ ω⁻¹) (Ioc 0 (δ / 2)) volume :=
    IntegrableOn.congr_fun (hmono.const_mul c⁻¹)
      (fun ω _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
      measurableSet_Ioc
  exact not_integrableOn_Ioc_inv_pos (half_pos hδ_pos) hinv

/-- Admissibility constant of an `L²(ℝ)` mother wavelet `ψ` computed from its unitary
Bochner–Plancherel transform `Lp.bochnerPlancherelEquiv ℝ ℂ ψ`. -/
@[expose] def waveletAdmissibilityConstLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  ∫ ω : ℝ, ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) ω‖ ^ 2 / |ω|

/-- Definitional unfolding of `MeasureTheory.waveletAdmissibilityConstLp`. -/
theorem waveletAdmissibilityConstLp_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    waveletAdmissibilityConstLp ψ =
      ∫ ω : ℝ, ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) ω‖ ^ 2 / |ω| := rfl

/-- Evaluation formula for `MeasureTheory.waveletAdmissibilityConstLp`. -/
@[simp, grind =]
theorem waveletAdmissibilityConstLp_apply (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    waveletAdmissibilityConstLp ψ =
      ∫ ω : ℝ, ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) ω‖ ^ 2 / |ω| := rfl

/-- `waveletAdmissibilityConstLp ψ` is always nonnegative. -/
theorem waveletAdmissibilityConstLp_nonneg (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    0 ≤ waveletAdmissibilityConstLp ψ :=
  integral_nonneg fun ω ↦ div_nonneg (sq_nonneg _) (abs_nonneg ω)

/-- For `ψ ∈ L¹(ℝ) ∩ L²(ℝ)`, `waveletAdmissibilityConstLp (hψ₂.toLp ψ)` agrees with
`waveletAdmissibilityConst ψ`. -/
theorem waveletAdmissibilityConstLp_toLp_eq {ψ : ℝ → ℂ} (hψ₁ : Integrable ψ volume)
    (hψ₂ : MemLp ψ 2 volume) :
    waveletAdmissibilityConstLp (hψ₂.toLp ψ) = waveletAdmissibilityConst ψ := by
  rw [waveletAdmissibilityConstLp_def, waveletAdmissibilityConst_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ₁.coeFn_bochnerPlancherelEquiv_toLp hψ₂] with ω hω
  rw [hω]

/-- An `L²(ℝ)` function `ψ : Lp ℂ 2 volume` is an admissible mother wavelet if its admissibility
constant is strictly positive and `ω ↦ ‖(Φ_B ψ)(ω)‖ ^ 2 / |ω|` is integrable. -/
@[expose] def IsAdmissibleWaveletLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  0 < waveletAdmissibilityConstLp ψ ∧
    Integrable (fun ω : ℝ ↦ ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) ω‖ ^ 2 / |ω|) volume

/-- Definitional unfolding of `MeasureTheory.IsAdmissibleWaveletLp`. -/
theorem isAdmissibleWaveletLp_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    IsAdmissibleWaveletLp ψ =
      (0 < waveletAdmissibilityConstLp ψ ∧
        Integrable (fun ω : ℝ ↦ ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) ω‖ ^ 2 / |ω|) volume) :=
  rfl

/-- Characterization of `MeasureTheory.IsAdmissibleWaveletLp`. -/
@[simp, grind =]
theorem isAdmissibleWaveletLp_iff {ψ : Lp ℂ 2 (volume : Measure ℝ)} :
    IsAdmissibleWaveletLp ψ ↔
      0 < waveletAdmissibilityConstLp ψ ∧
        Integrable (fun ω : ℝ ↦ ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) ω‖ ^ 2 / |ω|) volume :=
  Iff.rfl

/-- An `L²`-admissible wavelet has strictly positive admissibility constant. -/
theorem IsAdmissibleWaveletLp.pos_admissibilityConst {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : IsAdmissibleWaveletLp ψ) : 0 < waveletAdmissibilityConstLp ψ :=
  hψ.1

/-- An `L²`-admissible wavelet has integrable `‖(Φ_B ψ)(ω)‖ ^ 2 / |ω|`. -/
theorem IsAdmissibleWaveletLp.integrable_div_abs {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : IsAdmissibleWaveletLp ψ) :
    Integrable (fun ω : ℝ ↦ ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) ω‖ ^ 2 / |ω|) volume :=
  hψ.2

/-- Equivalence between `IsAdmissibleWaveletLp (hψ₂.toLp ψ)` and `IsAdmissibleWavelet ψ` for
`ψ ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
theorem isAdmissibleWaveletLp_toLp_iff {ψ : ℝ → ℂ} (hψ₁ : Integrable ψ volume)
    (hψ₂ : MemLp ψ 2 volume) :
    IsAdmissibleWaveletLp (hψ₂.toLp ψ) ↔ IsAdmissibleWavelet ψ := by
  have hae : (fun ω : ℝ ↦ ‖(Lp.bochnerPlancherelEquiv ℝ ℂ (hψ₂.toLp ψ) : ℝ → ℂ) ω‖ ^ 2 / |ω|)
      =ᵐ[volume] fun ω : ℝ ↦ ‖bochnerFourier ψ ω‖ ^ 2 / |ω| := by
    filter_upwards [hψ₁.coeFn_bochnerPlancherelEquiv_toLp hψ₂] with ω hω
    rw [hω]
  rw [isAdmissibleWaveletLp_iff, isAdmissibleWavelet_iff,
    waveletAdmissibilityConstLp_toLp_eq hψ₁ hψ₂, integrable_congr hae]
  exact ⟨fun h ↦ ⟨hψ₂, h⟩, fun h ↦ h.2⟩

end Admissibility

/-! ### 2. Calderón–Moyal Orthogonality and Energy Identities -/

section Moyal

/-- Angular-frequency kernel whose inverse Bochner–Fourier transform at `b` gives `cwt ψ f a b`:
`cwtFreqKernel ψ f a ω = (2π)^{1/2} |a|^{1/2} f̂(ω) conj(ψ̂(a * ω))`. -/
@[expose] def cwtFreqKernel (ψ f : ℝ → ℂ) (a ω : ℝ) : ℂ :=
  (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
    bochnerFourier f ω * starRingEnd ℂ (bochnerFourier ψ (a * ω))

/-- Definitional unfolding of `MeasureTheory.cwtFreqKernel`. -/
theorem cwtFreqKernel_def (ψ f : ℝ → ℂ) (a ω : ℝ) :
    cwtFreqKernel ψ f a ω =
      (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
        bochnerFourier f ω * starRingEnd ℂ (bochnerFourier ψ (a * ω)) := rfl

/-- Integrability and `L²(ℝ)` membership of `cwtFreqKernel ψ f a` for `f, ψ ∈ L¹(ℝ) ∩ L²(ℝ)`
and nonzero scale `a ≠ 0`. -/
theorem cwtFreqKernel_integrable_and_memLp {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hψ₂ : MemLp ψ 2 volume)
    {a : ℝ} (ha : a ≠ 0) :
    Integrable (cwtFreqKernel ψ f a) volume ∧ MemLp (cwtFreqKernel ψ f a) 2 volume := by
  have hFf₂ : MemLp (bochnerFourier f) 2 volume := hf.memLp_bochnerFourier_two hf₂
  have hFψ₂ : MemLp (bochnerFourier ψ) 2 volume := hψ.memLp_bochnerFourier_two hψ₂
  have hFψ_dil : MemLp (fun ω : ℝ ↦ bochnerFourier ψ (a * ω)) 2 volume := by
    rw [memLp_iff]; simp_rw [← smul_eq_mul]
    rw [eLpNorm_comp_smul_two hFψ₂.aestronglyMeasurable ha]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFψ₂.eLpNorm_lt_top
  have hint : Integrable (cwtFreqKernel ψ f a) volume := by
    refine ((hFf₂.integrable_mul hFψ_dil.star).const_mul
      (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ)).congr (.of_forall fun ω ↦ ?_)
    simp [cwtFreqKernel, mul_assoc]
  set M : ℝ := ((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a|) *
    (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖)
  refine ⟨hint, MemLp.of_le_mul (c := M) hFf₂ hint.aestronglyMeasurable (.of_forall fun ω ↦ ?_)⟩
  simp only [cwtFreqKernel, norm_mul, Complex.norm_real, RCLike.norm_conj]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hbd := norm_bochnerFourier_real_le ψ (a * ω)
  calc (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| * ‖bochnerFourier f ω‖ *
        ‖bochnerFourier ψ (a * ω)‖
      ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| * ‖bochnerFourier f ω‖ *
        (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖) := by gcongr
    _ = M * ‖bochnerFourier f ω‖ := by dsimp [M]; ring

/-- Inverse Bochner–Fourier transform of `cwtFreqKernel ψ f a` recovers `cwt ψ f a`. -/
theorem bochnerFourierInv_cwtFreqKernel_eq {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hψ₂ : MemLp ψ 2 volume)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    bochnerFourierInv (cwtFreqKernel ψ f a) b = cwt ψ f a b := by
  rw [cwt_eq_bochnerFourier hf hf₂ hψ hψ₂ ha b, bochnerFourierInv_def, Module.finrank_self ℝ]
  simp only [Nat.cast_one, RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul,
    cwtFreqKernel]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hpi : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hcoeff : (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) = (Real.sqrt |a| : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_assoc, hpi, one_mul]
  dsimp only; rw [← hcoeff]; ring

/-- Fixed-scale Parseval pairing of two continuous wavelet transforms over translation `b`. -/
theorem integral_b_cwt_mul_conj {f g ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g volume) (hg₂ : MemLp g 2 volume)
    (hψ : Integrable ψ volume) (hψ₂ : MemLp ψ 2 volume)
    {a : ℝ} (ha : a ≠ 0) :
    (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ g a b)) =
      ∫ ω : ℝ, ((2 * Real.pi * |a| : ℝ) : ℂ) *
        (bochnerFourier f ω * starRingEnd ℂ (bochnerFourier g ω)) *
        ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hKf₁, hKf₂⟩ := cwtFreqKernel_integrable_and_memLp hf hf₂ hψ hψ₂ ha
  obtain ⟨hKg₁, hKg₂⟩ := cwtFreqKernel_integrable_and_memLp hg hg₂ hψ hψ₂ ha
  have h1 : (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ g a b)) =
      ∫ b : ℝ, bochnerFourierInv (cwtFreqKernel ψ f a) b *
        starRingEnd ℂ (bochnerFourierInv (cwtFreqKernel ψ g a) b) :=
    integral_congr_ae (.of_forall fun b ↦ by
      dsimp only
      rw [bochnerFourierInv_cwtFreqKernel_eq hf hf₂ hψ hψ₂ ha b,
        bochnerFourierInv_cwtFreqKernel_eq hg hg₂ hψ hψ₂ ha b])
  rw [h1, integral_bochnerFourierInv_mul_conj hKf₁ hKf₂ hKg₁ hKg₂]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only [cwtFreqKernel]
  rw [map_mul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  have hsq_coeff : (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) =
      ((2 * Real.pi * |a| : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    have hpi : (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (1 / 2 : ℝ) = 2 * Real.pi := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc ((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a|) *
          ((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a|)
        = ((2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (1 / 2 : ℝ)) *
          (Real.sqrt |a| * Real.sqrt |a|) := by ring
      _ = (2 * Real.pi) * |a| := by rw [hpi, Real.mul_self_sqrt (abs_nonneg a)]
  have hnorm_sq : starRingEnd ℂ (bochnerFourier ψ (a * ω)) * bochnerFourier ψ (a * ω) =
      ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  calc (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
        bochnerFourier f ω * starRingEnd ℂ (bochnerFourier ψ (a * ω)) *
        ((((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
          starRingEnd ℂ (bochnerFourier g ω) * bochnerFourier ψ (a * ω))
      = ((((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ)) *
          (bochnerFourier f ω * starRingEnd ℂ (bochnerFourier g ω)) *
          (starRingEnd ℂ (bochnerFourier ψ (a * ω)) * bochnerFourier ψ (a * ω)) := by ring
    _ = ((2 * Real.pi * |a| : ℝ) : ℂ) *
          (bochnerFourier f ω * starRingEnd ℂ (bochnerFourier g ω)) *
          ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) := by rw [hsq_coeff, hnorm_sq]

/-- Fixed-scale `L²` energy identity for `cwt ψ f a`. -/
theorem integral_norm_sq_cwt_eq {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hψ₂ : MemLp ψ 2 volume)
    {a : ℝ} (ha : a ≠ 0) :
    (∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2) =
      (2 * Real.pi * |a|) *
        ∫ ω : ℝ, ‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2 := by
  have hm := congrArg Complex.re (integral_b_cwt_mul_conj hf hf₂ hf hf₂ hψ hψ₂ ha)
  have hL : (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ f a b)).re =
      ∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2 := by
    have hpt : (fun b : ℝ ↦ cwt ψ f a b * starRingEnd ℂ (cwt ψ f a b)) =
        fun b : ℝ ↦ ((‖cwt ψ f a b‖ ^ 2 : ℝ) : ℂ) := by
      ext b; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hpt, integral_complex_ofReal, Complex.ofReal_re]
  have hR : (∫ ω : ℝ, ((2 * Real.pi * |a| : ℝ) : ℂ) *
        (bochnerFourier f ω * starRingEnd ℂ (bochnerFourier f ω)) *
        ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ)).re =
      (2 * Real.pi * |a|) *
        ∫ ω : ℝ, ‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2 := by
    have hpt : (fun ω : ℝ ↦ ((2 * Real.pi * |a| : ℝ) : ℂ) *
          (bochnerFourier f ω * starRingEnd ℂ (bochnerFourier f ω)) *
          ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ)) =
        fun ω : ℝ ↦ (((2 * Real.pi * |a|) *
          (‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2) : ℝ) : ℂ) := by
      ext ω; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]; push_cast; ring
    rw [hpt, integral_complex_ofReal, Complex.ofReal_re, integral_const_mul]
  linarith

/-- Scale integral `∫ a, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)` equals
`waveletAdmissibilityConst ψ` for every nonzero frequency `ω ≠ 0`. -/
theorem integral_scale_bochnerFourier_sq {ψ : ℝ → ℂ} {ω : ℝ} (hω : ω ≠ 0) :
    (∫ a : ℝ, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) =
      waveletAdmissibilityConst ψ := by
  have hchg := Measure.integral_comp_mul_left
    (fun a : ℝ ↦ ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) ω⁻¹
  rw [inv_inv, smul_eq_mul] at hchg
  have hsub : (∫ u : ℝ, ‖bochnerFourier ψ (ω⁻¹ * u * ω)‖ ^ 2 *
        (|ω⁻¹ * u| / (ω⁻¹ * u) ^ 2)) =
      |ω| * waveletAdmissibilityConst ψ := by
    rw [waveletAdmissibilityConst_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_real] with u hu
    have hcancel : ω⁻¹ * u * ω = u := by field_simp [hω]
    have habs_u : |u| / u ^ 2 = |u|⁻¹ := by rw [← sq_abs u, sq, div_self_mul_self']
    have hratio : |ω⁻¹ * u| / (ω⁻¹ * u) ^ 2 = |ω| * (|u| / u ^ 2) := by
      rw [habs_u, abs_mul, abs_inv, mul_pow, inv_pow, ← sq_abs ω, ← sq_abs u]
      field_simp [abs_ne_zero.mpr hω, abs_ne_zero.mpr hu]
    rw [hcancel, hratio, habs_u, div_eq_mul_inv]; ring
  rw [hsub] at hchg
  exact mul_left_cancel₀ (abs_ne_zero.mpr hω) hchg.symm

/-- Joint product-space integrability of the CWT energy density
`(2π |p.1| / p.1 ^ 2) * ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2`. -/
theorem integrable_cwtEnergyDensity {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ) :
    Integrable (fun p : ℝ × ℝ ↦
      (2 * Real.pi * (|p.1| / p.1 ^ 2)) *
        ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2) (volume.prod volume) := by
  have hFf_sq : Integrable (fun ω : ℝ ↦ ‖bochnerFourier f ω‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hf.memLp_bochnerFourier_two hf₂).aestronglyMeasurable).mp
      (hf.memLp_bochnerFourier_two hf₂)
  have hFf_meas : Measurable (fun ω : ℝ ↦ ‖bochnerFourier f ω‖ ^ 2) :=
    ((continuous_bochnerFourier hf).norm.pow 2).measurable
  have hFψ_meas : Measurable (fun p : ℝ × ℝ ↦ ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2) :=
    (((continuous_bochnerFourier hψ).norm.comp
      (continuous_fst.mul continuous_snd)).pow 2).measurable
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (2 * Real.pi * (|p.1| / p.1 ^ 2)) *
        ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2) (volume.prod volume) :=
    (((measurable_const.mul (measurable_fst.norm.div (measurable_fst.pow_const 2))).mul
      (hFf_meas.comp measurable_snd)).mul hFψ_meas).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_ne_zero_real] with ω hω
    refine ((hadm.integrable_div_abs.comp_mul_right' hω).const_mul
      (2 * Real.pi * ‖bochnerFourier f ω‖ ^ 2 * |ω|)).congr ?_
    filter_upwards [ae_ne_zero_real] with a ha
    rw [abs_mul]
    have habs_a : |a| / a ^ 2 = |a|⁻¹ := by rw [← sq_abs a, sq, div_self_mul_self']
    rw [habs_a, div_eq_mul_inv, mul_inv]
    field_simp [abs_ne_zero.mpr hω, abs_ne_zero.mpr ha]
  · refine (hFf_sq.const_mul (2 * Real.pi * waveletAdmissibilityConst ψ)).congr ?_
    filter_upwards [ae_ne_zero_real] with ω hω
    have hpt : (fun a : ℝ ↦ ‖(2 * Real.pi * (|a| / a ^ 2)) *
          ‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2‖) = fun a : ℝ ↦
        (2 * Real.pi * ‖bochnerFourier f ω‖ ^ 2) *
          (‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) := by
      ext a; rw [Real.norm_of_nonneg (by positivity)]; ring
    rw [hpt, integral_const_mul, integral_scale_bochnerFourier_sq hω]; ring

/-- **Calderón–Moyal Orthogonality Identity**: for `f, g ∈ L¹(ℝ) ∩ L²(ℝ)` and an integrable
admissible wavelet `ψ`,
`∫ a, (∫ b, cwt ψ f a b * conj (cwt ψ g a b)) / a ^ 2 = 2π C_ψ ∫ t, f(t) conj(g(t))`. -/
theorem cwt_moyal_orthogonality {f g ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g volume) (hg₂ : MemLp g 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ) :
    ∫ a : ℝ, (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ g a b)) / (a ^ 2 : ℂ) =
      ((2 * Real.pi * waveletAdmissibilityConst ψ : ℝ) : ℂ) *
        ∫ t : ℝ, f t * starRingEnd ℂ (g t) := by
  let Φ : ℝ × ℝ → ℂ := fun p ↦
    ((2 * Real.pi * (|p.1| / p.1 ^ 2) : ℝ) : ℂ) *
      (bochnerFourier f p.2 * starRingEnd ℂ (bochnerFourier g p.2)) *
      ((‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2 : ℝ) : ℂ)
  have hFf_c := continuous_bochnerFourier hf
  have hFg_c := continuous_bochnerFourier hg
  have hFψ_c := continuous_bochnerFourier hψ
  have hΦ_meas : AEStronglyMeasurable Φ (volume.prod volume) :=
    (((Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_fst.norm.div (measurable_fst.pow_const 2)))).mul
      (((hFf_c.comp continuous_snd).mul
        (Complex.continuous_conj.comp (hFg_c.comp continuous_snd))).measurable)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((hFψ_c.norm.comp
          (continuous_fst.mul continuous_snd)).pow 2).measurable)).aestronglyMeasurable
  have hdom_prod : Integrable (fun p : ℝ × ℝ ↦
      (2 * Real.pi * (|p.1| / p.1 ^ 2)) *
        (‖bochnerFourier f p.2‖ * ‖bochnerFourier g p.2‖) *
        ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2) (volume.prod volume) := by
    have h1 := (integrable_cwtEnergyDensity hf hf₂ hψ hadm).add
      (integrable_cwtEnergyDensity hg hg₂ hψ hadm)
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        (2 * Real.pi * (|p.1| / p.1 ^ 2)) *
          (‖bochnerFourier f p.2‖ * ‖bochnerFourier g p.2‖) *
          ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2) (volume.prod volume) :=
      (((measurable_const.mul (measurable_fst.norm.div (measurable_fst.pow_const 2))).mul
        (((hFf_c.norm.comp continuous_snd).mul
          (hFg_c.norm.comp continuous_snd)).measurable)).mul
        (((hFψ_c.norm.comp
          (continuous_fst.mul continuous_snd)).pow 2).measurable)).aestronglyMeasurable
    refine h1.mono' hm (.of_forall fun p ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖bochnerFourier f p.2‖ - ‖bochnerFourier g p.2‖),
      show 0 ≤ (2 * Real.pi * (|p.1| / p.1 ^ 2)) * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2 by
        positivity]
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    refine hdom_prod.mono' hΦ_meas (.of_forall fun p ↦ ?_)
    dsimp only [Φ]
    simp only [norm_mul, Complex.norm_real, RCLike.norm_conj,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (|p.1| / p.1 ^ 2)),
      Real.norm_of_nonneg (sq_nonneg _)]
    exact le_rfl
  have hL : (∫ a : ℝ, (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ g a b)) / (a ^ 2 : ℂ)) =
      ∫ a : ℝ, ∫ ω : ℝ, Φ (a, ω) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_real] with a ha
    rw [integral_b_cwt_mul_conj hf hf₂ hg hg₂ hψ hadm.memLp_two ha, ← integral_div]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [Φ]; push_cast; ring
  rw [hL, integral_integral_swap hΦ_int]
  have hR : (∫ ω : ℝ, ∫ a : ℝ, Φ (a, ω)) =
      ((2 * Real.pi * waveletAdmissibilityConst ψ : ℝ) : ℂ) *
        ∫ ω : ℝ, bochnerFourier f ω * starRingEnd ℂ (bochnerFourier g ω) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_real] with ω hω
    have hpt : (fun a : ℝ ↦ Φ (a, ω)) = fun a : ℝ ↦
        (((2 * Real.pi : ℝ) : ℂ) * (bochnerFourier f ω * starRingEnd ℂ (bochnerFourier g ω))) *
          ((‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2) : ℝ) : ℂ) := by
      ext a; dsimp only [Φ]; push_cast; ring
    rw [hpt, integral_const_mul, integral_complex_ofReal,
      integral_scale_bochnerFourier_sq hω]
    push_cast; ring
  rw [hR]; congr 1
  have hparseval := hg.integral_inner_bochnerFourier_eq hg₂ hf hf₂
  have h1 : (∫ ω : ℝ, bochnerFourier f ω * starRingEnd ℂ (bochnerFourier g ω)) =
      ∫ ω : ℝ, ⟪bochnerFourier g ω, bochnerFourier f ω⟫_ℂ :=
    integral_congr_ae (.of_forall fun ω ↦ (RCLike.inner_apply _ _).symm)
  have h2 : (∫ t : ℝ, ⟪g t, f t⟫_ℂ) = ∫ t : ℝ, f t * starRingEnd ℂ (g t) :=
    integral_congr_ae (.of_forall fun t ↦ RCLike.inner_apply _ _)
  rw [h1, hparseval, h2]

/-- **Calderón–Moyal Energy Identity**: for `f ∈ L¹(ℝ) ∩ L²(ℝ)` and an integrable admissible
wavelet `ψ`,
`∫ a, (∫ b, ‖cwt ψ f a b‖ ^ 2) / a ^ 2 = 2π C_ψ ∫ t, ‖f t‖ ^ 2`. -/
theorem cwt_moyal_energy {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ) :
    ∫ a : ℝ, (∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2) / a ^ 2 =
      (2 * Real.pi * waveletAdmissibilityConst ψ) * ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have hm := congrArg Complex.re (cwt_moyal_orthogonality hf hf₂ hf hf₂ hψ hadm)
  have hL : (∫ a : ℝ, (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ f a b)) / (a ^ 2 : ℂ)).re =
      ∫ a : ℝ, (∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2) / a ^ 2 := by
    have hpt : (fun a : ℝ ↦
          (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ f a b)) / (a ^ 2 : ℂ)) =
        fun a : ℝ ↦ (((∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2) / a ^ 2 : ℝ) : ℂ) := by
      ext a
      have h1 : (fun b : ℝ ↦ cwt ψ f a b * starRingEnd ℂ (cwt ψ f a b)) =
          fun b : ℝ ↦ ((‖cwt ψ f a b‖ ^ 2 : ℝ) : ℂ) := by
        ext b; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, integral_complex_ofReal]; push_cast; rfl
    rw [hpt, integral_complex_ofReal, Complex.ofReal_re]
  have hR : (((2 * Real.pi * waveletAdmissibilityConst ψ : ℝ) : ℂ) *
        ∫ t : ℝ, f t * starRingEnd ℂ (f t)).re =
      (2 * Real.pi * waveletAdmissibilityConst ψ) * ∫ t : ℝ, ‖f t‖ ^ 2 := by
    have hpt : (fun t : ℝ ↦ f t * starRingEnd ℂ (f t)) =
        fun t : ℝ ↦ ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
      ext t; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hpt, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  linarith

/-- Scale integral `∫ a, ‖(Φ_B ψ)(a * ω)‖ ^ 2 * (|a| / a ^ 2)` equals
`waveletAdmissibilityConstLp ψ` for every nonzero frequency `ω ≠ 0`. -/
theorem integral_scale_lp_bochnerPlancherel_sq (ψ : Lp ℂ 2 (volume : Measure ℝ))
    {ω : ℝ} (hω : ω ≠ 0) :
    (∫ a : ℝ, ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)‖ ^ 2 * (|a| / a ^ 2)) =
      waveletAdmissibilityConstLp ψ := by
  have hchg := Measure.integral_comp_mul_left
    (fun a : ℝ ↦ ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)‖ ^ 2 * (|a| / a ^ 2)) ω⁻¹
  rw [inv_inv, smul_eq_mul] at hchg
  have hsub : (∫ u : ℝ, ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (ω⁻¹ * u * ω)‖ ^ 2 *
        (|ω⁻¹ * u| / (ω⁻¹ * u) ^ 2)) =
      |ω| * waveletAdmissibilityConstLp ψ := by
    rw [waveletAdmissibilityConstLp_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_real] with u hu
    have hcancel : ω⁻¹ * u * ω = u := by field_simp [hω]
    have habs_u : |u| / u ^ 2 = |u|⁻¹ := by rw [← sq_abs u, sq, div_self_mul_self']
    have hratio : |ω⁻¹ * u| / (ω⁻¹ * u) ^ 2 = |ω| * (|u| / u ^ 2) := by
      rw [habs_u, abs_mul, abs_inv, mul_pow, inv_pow, ← sq_abs ω, ← sq_abs u]
      field_simp [abs_ne_zero.mpr hω, abs_ne_zero.mpr hu]
    rw [hcancel, hratio, habs_u, div_eq_mul_inv]; ring
  rw [hsub] at hchg
  exact mul_left_cancel₀ (abs_ne_zero.mpr hω) hchg.symm

/-- Joint product-space integrability of the full-`L²(ℝ)` CWT energy density
`(2π |p.1| / p.1 ^ 2) * ‖(Φ_B f)(p.2)‖ ^ 2 * ‖(Φ_B ψ)(p.1 * p.2)‖ ^ 2`. -/
theorem integrable_cwtEnergyDensityLp (f ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hadm : IsAdmissibleWaveletLp ψ) :
    Integrable (fun p : ℝ × ℝ ↦
      (2 * Real.pi * (|p.1| / p.1 ^ 2)) *
        ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) p.2‖ ^ 2 *
        ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (p.1 * p.2)‖ ^ 2)
      (volume.prod volume) := by
  have hFf_mem : MemLp (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) 2 volume := Lp.memLp _
  have hFψ_mem : MemLp (Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) 2 volume := Lp.memLp _
  have hFf_sq : Integrable (fun ω : ℝ ↦ ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω‖ ^ 2)
      volume :=
    (memLp_two_iff_integrable_sq_norm hFf_mem.aestronglyMeasurable).mp hFf_mem
  have hFψ_meas : Measurable (fun ω : ℝ ↦
      ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) ω‖) :=
    (Lp.stronglyMeasurable _).measurable.norm
  have hFψ_ae_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (p.1 * p.2)‖ ^ 2)
      (volume.prod volume) :=
    ((hFψ_meas.comp
      (continuous_fst.mul continuous_snd).measurable).pow_const 2).aestronglyMeasurable
  have hFf_meas : Measurable (fun ω : ℝ ↦
      ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω‖ ^ 2) :=
    ((Lp.stronglyMeasurable _).measurable.norm).pow_const 2
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (2 * Real.pi * (|p.1| / p.1 ^ 2)) *
        ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) p.2‖ ^ 2 *
        ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (p.1 * p.2)‖ ^ 2)
      (volume.prod volume) :=
    (((measurable_const.mul (measurable_fst.norm.div (measurable_fst.pow_const 2))).mul
      (hFf_meas.comp measurable_snd)).aestronglyMeasurable).mul hFψ_ae_meas
  rw [integrable_prod_iff' hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_ne_zero_real] with ω hω
    refine ((hadm.integrable_div_abs.comp_mul_right' hω).const_mul
      (2 * Real.pi * ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω‖ ^ 2 * |ω|)).congr ?_
    filter_upwards [ae_ne_zero_real] with a ha
    rw [abs_mul]
    have habs_a : |a| / a ^ 2 = |a|⁻¹ := by rw [← sq_abs a, sq, div_self_mul_self']
    rw [habs_a, div_eq_mul_inv, mul_inv]
    field_simp [abs_ne_zero.mpr hω, abs_ne_zero.mpr ha]
  · refine (hFf_sq.const_mul (2 * Real.pi * waveletAdmissibilityConstLp ψ)).congr ?_
    filter_upwards [ae_ne_zero_real] with ω hω
    have hpt : (fun a : ℝ ↦ ‖(2 * Real.pi * (|a| / a ^ 2)) *
          ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω‖ ^ 2 *
          ‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)‖ ^ 2‖) = fun a : ℝ ↦
        (2 * Real.pi * ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω‖ ^ 2) *
          (‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)‖ ^ 2 * (|a| / a ^ 2)) := by
      ext a; rw [Real.norm_of_nonneg (by positivity)]; ring
    rw [hpt, integral_const_mul, integral_scale_lp_bochnerPlancherel_sq ψ hω]; ring

/-- **Full-`L²(ℝ)` Calderón–Moyal Orthogonality Identity**: for all `f, g ∈ L²(ℝ)` and any
`L²`-admissible wavelet `ψ : Lp ℂ 2 volume` (with zero `L¹` hypotheses),
`∫ a, (∫ b, cwtLp ψ f a b * conj (cwtLp ψ g a b)) / a ^ 2 = 2π C_ψ ⟪g, f⟫_ℂ`. -/
theorem cwtLp_moyal_orthogonality {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hadm : IsAdmissibleWaveletLp ψ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ a : ℝ, (∫ b : ℝ, cwtLp ψ f a b * starRingEnd ℂ (cwtLp ψ g a b)) / (a ^ 2 : ℂ) =
      ((2 * Real.pi * waveletAdmissibilityConstLp ψ : ℝ) : ℂ) * ⟪g, f⟫_ℂ := by
  let Ff : ℝ → ℂ := (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ)
  let Fg : ℝ → ℂ := (Lp.bochnerPlancherelEquiv ℝ ℂ g : ℝ → ℂ)
  let Fψ : ℝ → ℂ := (Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ)
  have hFf_m : Measurable Ff := (Lp.stronglyMeasurable _).measurable
  have hFg_m : Measurable Fg := (Lp.stronglyMeasurable _).measurable
  have hFψ_m : Measurable Fψ := (Lp.stronglyMeasurable _).measurable
  let Φ : ℝ × ℝ → ℂ := fun p ↦
    ((2 * Real.pi * (|p.1| / p.1 ^ 2) : ℝ) : ℂ) *
      (Ff p.2 * starRingEnd ℂ (Fg p.2)) *
      ((‖Fψ (p.1 * p.2)‖ ^ 2 : ℝ) : ℂ)
  have hΦ_meas : AEStronglyMeasurable Φ (volume.prod volume) :=
    (((Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_fst.norm.div (measurable_fst.pow_const 2)))).mul
      ((hFf_m.comp measurable_snd).mul
        (Complex.continuous_conj.measurable.comp (hFg_m.comp measurable_snd)))).mul
      (Complex.continuous_ofReal.measurable.comp
        ((hFψ_m.comp
          (continuous_fst.mul continuous_snd).measurable).norm.pow_const 2))).aestronglyMeasurable
  have hdom_prod : Integrable (fun p : ℝ × ℝ ↦
      (2 * Real.pi * (|p.1| / p.1 ^ 2)) * (‖Ff p.2‖ * ‖Fg p.2‖) * ‖Fψ (p.1 * p.2)‖ ^ 2)
      (volume.prod volume) := by
    have h1 := (integrable_cwtEnergyDensityLp f ψ hadm).add
      (integrable_cwtEnergyDensityLp g ψ hadm)
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        (2 * Real.pi * (|p.1| / p.1 ^ 2)) * (‖Ff p.2‖ * ‖Fg p.2‖) * ‖Fψ (p.1 * p.2)‖ ^ 2)
        (volume.prod volume) :=
      (((measurable_const.mul (measurable_fst.norm.div (measurable_fst.pow_const 2))).mul
        (((hFf_m.comp measurable_snd).norm).mul ((hFg_m.comp measurable_snd).norm))).mul
        ((hFψ_m.comp (continuous_fst.mul continuous_snd).measurable).norm.pow_const
          2)).aestronglyMeasurable
    refine h1.mono' hm (.of_forall fun p ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖Ff p.2‖ - ‖Fg p.2‖),
      show 0 ≤ (2 * Real.pi * (|p.1| / p.1 ^ 2)) * ‖Fψ (p.1 * p.2)‖ ^ 2 by positivity]
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    refine hdom_prod.mono' hΦ_meas (.of_forall fun p ↦ ?_)
    dsimp only [Φ]
    simp only [norm_mul, Complex.norm_real, RCLike.norm_conj,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (|p.1| / p.1 ^ 2)),
      Real.norm_of_nonneg (sq_nonneg _)]
    exact le_rfl
  have hae_Kf : ∀ᵐ a : ℝ ∂volume, MemLp (cwtFreqKernelLp ψ f a) 2 volume := by
    have hslice := (integrable_cwtEnergyDensityLp f ψ hadm).prod_right_ae
    filter_upwards [ae_ne_zero_real, hslice] with a ha hslice_a
    have hmem_meas : AEStronglyMeasurable (cwtFreqKernelLp ψ f a) volume :=
      (integrable_cwtFreqKernelLp ψ f ha).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmem_meas).mpr ?_
    have hcoeff : ∀ ω : ℝ, ‖cwtFreqKernelLp ψ f a ω‖ ^ 2 =
        a ^ 2 * ((2 * Real.pi * (|a| / a ^ 2)) * ‖Ff ω‖ ^ 2 * ‖Fψ (a * ω)‖ ^ 2) := by
      intro ω
      rw [cwtFreqKernelLp_def]
      simp only [norm_mul, Complex.norm_real, RCLike.norm_conj,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a|)]
      rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ _),
        ← Real.rpow_mul (by positivity)]
      have hexp : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
      rw [hexp, Real.rpow_one, Real.sq_sqrt (abs_nonneg a)]
      field_simp [ha]
      ring
    simp_rw [hcoeff]
    exact hslice_a.const_mul (a ^ 2)
  have hae_Kg : ∀ᵐ a : ℝ ∂volume, MemLp (cwtFreqKernelLp ψ g a) 2 volume := by
    have hslice := (integrable_cwtEnergyDensityLp g ψ hadm).prod_right_ae
    filter_upwards [ae_ne_zero_real, hslice] with a ha hslice_a
    have hmem_meas : AEStronglyMeasurable (cwtFreqKernelLp ψ g a) volume :=
      (integrable_cwtFreqKernelLp ψ g ha).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmem_meas).mpr ?_
    have hcoeff : ∀ ω : ℝ, ‖cwtFreqKernelLp ψ g a ω‖ ^ 2 =
        a ^ 2 * ((2 * Real.pi * (|a| / a ^ 2)) * ‖Fg ω‖ ^ 2 * ‖Fψ (a * ω)‖ ^ 2) := by
      intro ω
      rw [cwtFreqKernelLp_def]
      simp only [norm_mul, Complex.norm_real, RCLike.norm_conj,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a|)]
      rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ _),
        ← Real.rpow_mul (by positivity)]
      have hexp : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
      rw [hexp, Real.rpow_one, Real.sq_sqrt (abs_nonneg a)]
      field_simp [ha]
      ring
    simp_rw [hcoeff]
    exact hslice_a.const_mul (a ^ 2)
  have hL : (∫ a : ℝ, (∫ b : ℝ, cwtLp ψ f a b * starRingEnd ℂ (cwtLp ψ g a b)) / (a ^ 2 : ℂ)) =
      ∫ a : ℝ, ∫ ω : ℝ, Φ (a, ω) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_real, hae_Kf, hae_Kg] with a ha hKf2 hKg2
    have hKf1 := integrable_cwtFreqKernelLp ψ f ha
    have hKg1 := integrable_cwtFreqKernelLp ψ g ha
    have hb : (∫ b : ℝ, cwtLp ψ f a b * starRingEnd ℂ (cwtLp ψ g a b)) =
        ∫ b : ℝ, bochnerFourierInv (cwtFreqKernelLp ψ f a) b *
          starRingEnd ℂ (bochnerFourierInv (cwtFreqKernelLp ψ g a) b) :=
      integral_congr_ae (.of_forall fun b ↦ by
        dsimp only
        rw [bochnerFourierInv_cwtFreqKernelLp_eq ψ f ha b,
          bochnerFourierInv_cwtFreqKernelLp_eq ψ g ha b])
    rw [hb, integral_bochnerFourierInv_mul_conj hKf1 hKf2 hKg1 hKg2, ← integral_div]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [Φ, Ff, Fg, Fψ]
    rw [cwtFreqKernelLp_def, cwtFreqKernelLp_def]
    rw [map_mul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    have hsq_coeff : (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
        (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) =
        ((2 * Real.pi * |a| : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      have hpi : (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (1 / 2 : ℝ) = 2 * Real.pi := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      calc ((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a|) *
            ((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a|)
          = ((2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (1 / 2 : ℝ)) *
            (Real.sqrt |a| * Real.sqrt |a|) := by ring
        _ = (2 * Real.pi) * |a| := by rw [hpi, Real.mul_self_sqrt (abs_nonneg a)]
    have hnorm_sq : starRingEnd ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω) =
        ((‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hmul_c :
        (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω *
          starRingEnd ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)) *
          ((((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
            starRingEnd ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ g : ℝ → ℂ) ω) *
            (Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)) =
        ((2 * Real.pi * |a| : ℝ) : ℂ) *
          ((Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω *
            starRingEnd ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ g : ℝ → ℂ) ω)) *
          ((‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)‖ ^ 2 : ℝ) : ℂ) := by
      calc (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
            (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω *
            starRingEnd ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)) *
            ((((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
              starRingEnd ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ g : ℝ → ℂ) ω) *
              (Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω))
          = ((((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
              (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ)) *
              ((Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω *
                starRingEnd ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ g : ℝ → ℂ) ω)) *
              (starRingEnd ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)) *
                (Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)) := by ring
        _ = ((2 * Real.pi * |a| : ℝ) : ℂ) *
              ((Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω *
                starRingEnd ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ g : ℝ → ℂ) ω)) *
              ((‖(Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)‖ ^ 2 : ℝ) : ℂ) := by
          rw [hsq_coeff, hnorm_sq]
    rw [hmul_c]; push_cast; ring
  rw [hL, integral_integral_swap hΦ_int]
  have hR : (∫ ω : ℝ, ∫ a : ℝ, Φ (a, ω)) =
      ((2 * Real.pi * waveletAdmissibilityConstLp ψ : ℝ) : ℂ) *
        ∫ ω : ℝ, Ff ω * starRingEnd ℂ (Fg ω) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_real] with ω hω
    have hpt : (fun a : ℝ ↦ Φ (a, ω)) = fun a : ℝ ↦
        (((2 * Real.pi : ℝ) : ℂ) * (Ff ω * starRingEnd ℂ (Fg ω))) *
          ((‖Fψ (a * ω)‖ ^ 2 * (|a| / a ^ 2) : ℝ) : ℂ) := by
      ext a; dsimp only [Φ]; push_cast; ring
    rw [hpt, integral_const_mul, integral_complex_ofReal,
      integral_scale_lp_bochnerPlancherel_sq ψ hω]
    push_cast; ring
  rw [hR]; congr 1
  rw [← Lp.inner_bochnerPlancherelEquiv g f, L2.inner_def]
  exact integral_congr_ae (.of_forall fun ω ↦ RCLike.inner_apply _ _)

/-- **Full-`L²(ℝ)` Calderón–Moyal Energy Identity**: for any `f ∈ L²(ℝ)` and any
`L²`-admissible wavelet `ψ : Lp ℂ 2 volume` (with zero `L¹` hypotheses),
`∫ a, (∫ b, ‖cwtLp ψ f a b‖ ^ 2) / a ^ 2 = (2π C_ψ) * ‖f‖ ^ 2`. -/
theorem cwtLp_moyal_energy {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hadm : IsAdmissibleWaveletLp ψ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ a : ℝ, (∫ b : ℝ, ‖cwtLp ψ f a b‖ ^ 2) / a ^ 2 =
      (2 * Real.pi * waveletAdmissibilityConstLp ψ) * ‖f‖ ^ 2 := by
  have hm := congrArg Complex.re (cwtLp_moyal_orthogonality hadm f f)
  have hL : (∫ a : ℝ, (∫ b : ℝ, cwtLp ψ f a b * starRingEnd ℂ (cwtLp ψ f a b)) /
        (a ^ 2 : ℂ)).re =
      ∫ a : ℝ, (∫ b : ℝ, ‖cwtLp ψ f a b‖ ^ 2) / a ^ 2 := by
    have hpt : (fun a : ℝ ↦
          (∫ b : ℝ, cwtLp ψ f a b * starRingEnd ℂ (cwtLp ψ f a b)) / (a ^ 2 : ℂ)) =
        fun a : ℝ ↦ (((∫ b : ℝ, ‖cwtLp ψ f a b‖ ^ 2) / a ^ 2 : ℝ) : ℂ) := by
      ext a
      have h1 : (fun b : ℝ ↦ cwtLp ψ f a b * starRingEnd ℂ (cwtLp ψ f a b)) =
          fun b : ℝ ↦ ((‖cwtLp ψ f a b‖ ^ 2 : ℝ) : ℂ) := by
        ext b; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, integral_complex_ofReal]; push_cast; rfl
    rw [hpt, integral_complex_ofReal, Complex.ofReal_re]
  have hR : (((2 * Real.pi * waveletAdmissibilityConstLp ψ : ℝ) : ℂ) * ⟪f, f⟫_ℂ).re =
      (2 * Real.pi * waveletAdmissibilityConstLp ψ) * ‖f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  linarith

/-- **Function-level Full-`L²(ℝ)` Calderón–Moyal Orthogonality Identity**: for all
`f, g, ψ ∈ L²(ℝ)` with `IsAdmissibleWaveletLp (hψ₂.toLp ψ)` (requiring no `L¹` hypotheses),
`∫ a, (∫ b, cwt ψ f a b * conj (cwt ψ g a b)) / a ^ 2 = 2π C_ψ ∫ t, f(t) conj(g(t))`. -/
theorem cwt_moyal_orthogonality_memLp {f g ψ : ℝ → ℂ}
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (hψ₂ : MemLp ψ 2 volume)
    (hadm : IsAdmissibleWaveletLp (hψ₂.toLp ψ)) :
    ∫ a : ℝ, (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ g a b)) / (a ^ 2 : ℂ) =
      ((2 * Real.pi * waveletAdmissibilityConstLp (hψ₂.toLp ψ) : ℝ) : ℂ) *
        ∫ t : ℝ, f t * starRingEnd ℂ (g t) := by
  have hm := cwtLp_moyal_orthogonality hadm (hf₂.toLp f) (hg₂.toLp g)
  have hL : (∫ a : ℝ, (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ g a b)) / (a ^ 2 : ℂ)) =
      ∫ a : ℝ, (∫ b : ℝ, cwtLp (hψ₂.toLp ψ) (hf₂.toLp f) a b *
        starRingEnd ℂ (cwtLp (hψ₂.toLp ψ) (hg₂.toLp g) a b)) / (a ^ 2 : ℂ) := by
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    have hb : (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ g a b)) =
        ∫ b : ℝ, cwtLp (hψ₂.toLp ψ) (hf₂.toLp f) a b *
          starRingEnd ℂ (cwtLp (hψ₂.toLp ψ) (hg₂.toLp g) a b) := by
      refine integral_congr_ae (.of_forall fun b ↦ ?_)
      dsimp only
      rw [cwtLp_toLp_eq_cwt hψ₂ hf₂ a b, cwtLp_toLp_eq_cwt hψ₂ hg₂ a b]
    rw [hb]
  have hR : ⟪hg₂.toLp g, hf₂.toLp f⟫_ℂ = ∫ t : ℝ, f t * starRingEnd ℂ (g t) := by
    rw [L2.inner_def (E := ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [hg₂.coeFn_toLp, hf₂.coeFn_toLp] with t hgt hft
    rw [RCLike.inner_apply, hgt, hft]
  rw [hL, hm, hR]

/-- **Function-level Full-`L²(ℝ)` Calderón–Moyal Energy Identity**: for all `f, ψ ∈ L²(ℝ)` with
`IsAdmissibleWaveletLp (hψ₂.toLp ψ)` (requiring no `L¹` hypotheses),
`∫ a, (∫ b, ‖cwt ψ f a b‖ ^ 2) / a ^ 2 = 2π C_ψ ∫ t, ‖f t‖ ^ 2`. -/
theorem cwt_moyal_energy_memLp {f ψ : ℝ → ℂ}
    (hf₂ : MemLp f 2 volume) (hψ₂ : MemLp ψ 2 volume)
    (hadm : IsAdmissibleWaveletLp (hψ₂.toLp ψ)) :
    ∫ a : ℝ, (∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2) / a ^ 2 =
      (2 * Real.pi * waveletAdmissibilityConstLp (hψ₂.toLp ψ)) * ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have hm := cwtLp_moyal_energy hadm (hf₂.toLp f)
  have hL : (∫ a : ℝ, (∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2) / a ^ 2) =
      ∫ a : ℝ, (∫ b : ℝ, ‖cwtLp (hψ₂.toLp ψ) (hf₂.toLp f) a b‖ ^ 2) / a ^ 2 := by
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    have hb : (∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2) =
        ∫ b : ℝ, ‖cwtLp (hψ₂.toLp ψ) (hf₂.toLp f) a b‖ ^ 2 := by
      refine integral_congr_ae (.of_forall fun b ↦ ?_)
      dsimp only
      rw [cwtLp_toLp_eq_cwt hψ₂ hf₂ a b]
    rw [hb]
  have hR : ‖hf₂.toLp f‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
    have hinner := congrArg Complex.re (show ⟪hf₂.toLp f, hf₂.toLp f⟫_ℂ =
        ∫ t : ℝ, f t * starRingEnd ℂ (f t) by
      rw [L2.inner_def (E := ℂ)]
      refine integral_congr_ae ?_
      filter_upwards [hf₂.coeFn_toLp] with t ht
      rw [RCLike.inner_apply, ht])
    have hL' : (⟪hf₂.toLp f, hf₂.toLp f⟫_ℂ).re = ‖hf₂.toLp f‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    have hR' : (∫ t : ℝ, f t * starRingEnd ℂ (f t)).re = ∫ t : ℝ, ‖f t‖ ^ 2 := by
      have hpt : (fun t : ℝ ↦ f t * starRingEnd ℂ (f t)) =
          fun t : ℝ ↦ ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
        ext t; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hpt, integral_complex_ofReal, Complex.ofReal_re]
    linarith
  rw [hL, hm, hR]

end Moyal

/-! ### 3. Time-Frequency Localization Obstruction and Admissible Wavelet Witnesses -/

section ObstructionAndWitnesses

/-- **Analytic time-frequency localization obstruction**: if `f : ℝ → ℂ` is integrable with
compact support and `bochnerFourier f ω = 0` for all `|ω| > Ω`, then `f =ᵐ[volume] 0`. -/
theorem ae_eq_zero_of_compactSupport_time_and_fourier {f : ℝ → ℂ}
    (hf : Integrable f volume) (hsupp : HasCompactSupport f)
    (hband : ∃ Ω : ℝ, ∀ ω : ℝ, Ω < |ω| → bochnerFourier f ω = 0) :
    f =ᵐ[volume] 0 := by
  by_contra hne
  obtain ⟨Ω, hΩ⟩ := hband
  have hdisc : DiscreteTopology ↥{ξ : ℝ | 𝓕 f ξ = 0} :=
    (isClosed_and_discreteTopology_setOf_fourier_eq_zero hf hsupp hne).2
  let R : ℝ := (max Ω 0 + 1) / (2 * Real.pi)
  let r : ℝ := (2 * Real.pi)⁻¹ / 2
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hr_pos : 0 < r := by positivity
  have hball_sub : ∀ ξ ∈ Metric.ball R r, 𝓕 f ξ = 0 := by
    intro ξ hξ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hξ
    have hlo : (max Ω 0 + 1 / 2) / (2 * Real.pi) < ξ := by
      have hRr : R - r = (max Ω 0 + 1 / 2) / (2 * Real.pi) := by
        dsimp only [R, r]; field_simp [hpi_pos.ne']; ring
      linarith [hξ.1]
    have hξ_pos : 0 < ξ := lt_of_lt_of_le (by positivity) hlo.le
    have hgt : Ω < |2 * Real.pi * ξ| := by
      rw [abs_of_pos (mul_pos hpi_pos hξ_pos)]
      have h2 := (div_lt_iff₀ hpi_pos).mp hlo
      linarith [le_max_left Ω 0]
    have hbf0 := hΩ (2 * Real.pi * ξ) hgt
    rw [bochnerFourier_eq_smul_fourier, Module.finrank_self ℝ] at hbf0
    have hcancel : (2 * Real.pi)⁻¹ • (2 * Real.pi * ξ) = ξ := by
      rw [smul_eq_mul]; field_simp [hpi_pos.ne']
    rw [hcancel] at hbf0
    exact (smul_eq_zero.mp hbf0).resolve_left (Real.rpow_pos_of_pos hpi_pos _).ne'
  have hR_mem : R ∈ {ξ : ℝ | 𝓕 f ξ = 0} := hball_sub R (Metric.mem_ball_self hr_pos)
  obtain ⟨U, hU_open, hU_eq⟩ := discreteTopology_subtype_iff'.mp hdisc R hR_mem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
    (hU_open.inter Metric.isOpen_ball) R ⟨by
      have hmem : R ∈ U ∩ {ξ : ℝ | 𝓕 f ξ = 0} := by rw [hU_eq]; exact Set.mem_singleton _
      exact hmem.1, Metric.mem_ball_self hr_pos⟩
  let ξ₁ : ℝ := R + δ / 2
  have hξ₁_ball : ξ₁ ∈ U ∩ Metric.ball R r := hδ_sub (by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp only [ξ₁]
    rw [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  have hξ₁_zero : ξ₁ ∈ {ξ : ℝ | 𝓕 f ξ = 0} := hball_sub ξ₁ hξ₁_ball.2
  have hsing : ξ₁ ∈ U ∩ {ξ : ℝ | 𝓕 f ξ = 0} := ⟨hξ₁_ball.1, hξ₁_zero⟩
  rw [hU_eq, Set.mem_singleton_iff] at hsing
  dsimp only [ξ₁] at hsing; linarith

/-- Exact Bochner–Fourier transform of the bandlimited Schwartz test wavelet
`t ↦ (PaperLib.Real.bandlimitedTest t : ℂ)`. -/
theorem bochnerFourier_bandlimitedTest (ω : ℝ) :
    bochnerFourier (fun t : ℝ ↦ (PaperLib.Real.bandlimitedTest t : ℂ)) ω =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) * PaperLib.Real.bandlimitedTestHat ω : ℝ) : ℂ) := by
  rw [bochnerFourier_def, Module.finrank_self ℝ]
  simp only [Nat.cast_one, RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_mul]
  congr 1
  have hpt : (fun t : ℝ ↦ Complex.exp (-(↑ω * ↑t) * Complex.I) *
        (PaperLib.Real.bandlimitedTest t : ℂ)) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * t * ω) * (PaperLib.Real.bandlimitedTest t : ℂ) := by
    ext t; congr 2; ring
  rw [hpt, PaperLib.Real.fourier_bandlimitedTest ω]

/-- Concrete admissible wavelet witness: `t ↦ (PaperLib.Real.bandlimitedTest t : ℂ)` satisfies
`IsAdmissibleWavelet`. -/
theorem isAdmissibleWavelet_bandlimitedTest :
    IsAdmissibleWavelet (fun t : ℝ ↦ (PaperLib.Real.bandlimitedTest t : ℂ)) := by
  let ψ : ℝ → ℂ := fun t ↦ (PaperLib.Real.bandlimitedTest t : ℂ)
  have hmeas : AEStronglyMeasurable ψ volume :=
    (Complex.continuous_ofReal.comp
      (PaperLib.Real.contDiff_bandlimitedTest (n := 0)).continuous).aestronglyMeasurable
  obtain ⟨C, hC_pos, hdec⟩ := PaperLib.Real.exists_bandlimitedTest_decay 2
  have hinv_cont : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun t ↦ (by positivity : 0 < 1 + t ^ 2).ne'
  have hdom_mem : MemLp (fun t : ℝ ↦ C * (1 + t ^ 2)⁻¹) 2 volume := by
    have h1 : MemLp (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) 2 volume := by
      have hint : Integrable (fun t : ℝ ↦ ‖(1 + t ^ 2)⁻¹‖ ^ 2) volume := by
        refine integrable_inv_one_add_sq.mono' (hinv_cont.norm.pow 2).aestronglyMeasurable
          (.of_forall fun t ↦ ?_)
        have hpos : 0 < 1 + t ^ 2 := by positivity
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), sq]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le)
          (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t]))
      exact (memLp_two_iff_integrable_sq_norm hinv_cont.aestronglyMeasurable).mpr hint
    simpa only [smul_eq_mul] using h1.const_mul C
  have hmem2 : MemLp ψ 2 volume := by
    refine MemLp.mono' hdom_mem hmeas (.of_forall fun t ↦ ?_)
    have h1t_sq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      have habs : t ^ 2 = |t| ^ 2 := (sq_abs t).symm; nlinarith [abs_nonneg t]
    have hpow : (1 + |t|) ^ (-(2 : ℝ)) ≤ (1 + t ^ 2)⁻¹ := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      exact inv_anti₀ (by positivity) h1t_sq
    dsimp only [ψ]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hdec t).trans (mul_le_mul_of_nonneg_left hpow hC_pos.le)
  let g : ℝ → ℝ := fun ω ↦ ‖bochnerFourier ψ ω‖ ^ 2 / |ω|
  have hg_eq : g = fun ω ↦
      (2 * Real.pi)⁻¹ * (|ω| ^ (-(1 : ℝ)) * |PaperLib.Real.bandlimitedTestHat ω| ^ (2 : ℝ)) := by
    ext ω; dsimp only [g, ψ]
    rw [bochnerFourier_bandlimitedTest ω, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity)]
    have hexp : -(1 : ℝ) / 2 * (2 : ℕ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, Real.rpow_neg_one, div_eq_mul_inv,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro ω
    rcases eq_or_ne ω 0 with rfl | hω
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 5 / 8)] with y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      dsimp only [g, ψ]
      rw [bochnerFourier_bandlimitedTest y,
        PaperLib.Real.bandlimitedTestHat_eq_zero_of_not_mem fun h ↦ hy.not_ge h.1]
      simp
    · dsimp only [g, ψ]
      have hhat_cont : Continuous PaperLib.Real.bandlimitedTestHat :=
        (PaperLib.Real.contDiff_bandlimitedTestHat (n := 0)).continuous
      have h1 : ContinuousAt (fun y : ℝ ↦ ‖bochnerFourier ψ y‖ ^ 2) ω := by
        rw [funext bochnerFourier_bandlimitedTest]
        exact (((Complex.continuous_ofReal.comp
          (continuous_const.mul hhat_cont)).norm).pow 2).continuousAt
      exact h1.div continuous_abs.continuousAt (abs_ne_zero.mpr hω)
  have hg_supp : HasCompactSupport g := by
    refine PaperLib.Real.hasCompactSupport_bandlimitedTestHat.mono fun ω hω ↦ ?_
    rw [Function.mem_support] at hω ⊢
    intro h0; apply hω; dsimp only [g, ψ]
    rw [bochnerFourier_bandlimitedTest ω, h0]; simp
  have hg_pos : 0 < waveletAdmissibilityConst ψ := by
    rw [waveletAdmissibilityConst_def]
    change 0 < ∫ ω : ℝ, g ω
    rw [hg_eq, integral_const_mul]
    have hpos := PaperLib.Real.bandlimitedTestHat_pos_integral 2 0 (by norm_num)
    have hexp0 : -(2 : ℝ) * 0 - 1 = -1 := by norm_num
    rw [hexp0] at hpos; exact mul_pos (by positivity) hpos
  exact ⟨hmem2, hg_pos, hg_cont.integrable_of_hasCompactSupport hg_supp⟩

/-- Concrete `L²`-admissible wavelet witness: the `L²(ℝ)` class of
`t ↦ (PaperLib.Real.bandlimitedTest t : ℂ)` satisfies `IsAdmissibleWaveletLp`. -/
theorem isAdmissibleWaveletLp_bandlimitedTest :
    IsAdmissibleWaveletLp
      (isAdmissibleWavelet_bandlimitedTest.memLp_two.toLp
        (fun t : ℝ ↦ (PaperLib.Real.bandlimitedTest t : ℂ))) := by
  have hint : Integrable (fun t : ℝ ↦ (PaperLib.Real.bandlimitedTest t : ℂ)) volume := by
    obtain ⟨C, hC_pos, hdec⟩ := PaperLib.Real.exists_bandlimitedTest_decay 2
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (PaperLib.Real.bandlimitedTest t : ℂ)) volume :=
      isAdmissibleWavelet_bandlimitedTest.memLp_two.aestronglyMeasurable
    have hdom : Integrable (fun t : ℝ ↦ C * (1 + t ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul C
    refine hdom.mono' hmeas (.of_forall fun t ↦ ?_)
    have h1t_sq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      have habs : t ^ 2 = |t| ^ 2 := (sq_abs t).symm; nlinarith [abs_nonneg t]
    have hpow : (1 + |t|) ^ (-(2 : ℝ)) ≤ (1 + t ^ 2)⁻¹ := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      exact inv_anti₀ (by positivity) h1t_sq
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hdec t).trans (mul_le_mul_of_nonneg_left hpow hC_pos.le)
  exact (isAdmissibleWaveletLp_toLp_iff hint isAdmissibleWavelet_bandlimitedTest.memLp_two).mpr
    isAdmissibleWavelet_bandlimitedTest

/-- Negative witness: the zero function is not an admissible wavelet. -/
theorem not_isAdmissibleWavelet_zero : ¬ IsAdmissibleWavelet (0 : ℝ → ℂ) := by
  intro h
  have hpos := h.pos_admissibilityConst
  rw [waveletAdmissibilityConst_def] at hpos
  simp at hpos

/-- Negative witness: the standard Gaussian `t ↦ exp(-t^2 / 2)` is not an admissible wavelet
because its mean `bochnerFourier gauss 0 = 1` is nonzero. -/
theorem not_isAdmissibleWavelet_gaussian :
    ¬ IsAdmissibleWavelet (fun t : ℝ ↦ (Real.exp (-(t ^ 2) / 2) : ℂ)) := by
  intro hadm
  have hint : Integrable (fun t : ℝ ↦ (Real.exp (-(t ^ 2) / 2) : ℂ)) volume := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (.of_forall fun t ↦ by dsimp only; congr 1; ring)).ofReal
  have h0 := hadm.fourier_zero_eq_zero hint
  have hgauss := bochnerFourier_gaussian_real (1 : ℂ) 0
  simp only [Complex.real_smul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one] at hgauss
  rw [hgauss] at h0
  exact one_ne_zero h0

end ObstructionAndWitnesses

end MeasureTheory
