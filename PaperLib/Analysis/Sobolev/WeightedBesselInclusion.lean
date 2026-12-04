/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.WeightedBessel
public import PaperLib.Analysis.Sobolev.WeightedBesselDuality
public import PaperLib.Analysis.Sobolev.WeightedBesselKernel
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.MeasureTheory.Function.Lp.Convolution
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Conjugated Bessel Operators and General Inclusions for Weighted Bessel Sobolev Spaces

This module extends `PaperLib.Analysis.Sobolev.WeightedBessel`,
`PaperLib.Analysis.Sobolev.WeightedBesselDuality`, and
`PaperLib.Analysis.Sobolev.WeightedBesselKernel` with the conjugated Bessel potential operator
`⟨x⟩^s (1 - Δ)^{-δ/2} ⟨x⟩^{-s}` on `L²(E; F)` and the general continuous inclusion
`H^{k₁}_{s₁}(E; F) →L[ℂ] H^{k₂}_{s₂}(E; F)` for all `k₂ ≤ k₁` and `s₂ ≤ s₁`.

## Main declarations

* `WeightedBessel.memLp_laplacianNeg` and `WeightedBessel.memLp_japWeightDiff`: `L^∞` membership
  of the negative-order Bessel symbol `(1 + (2π)² ‖ξ‖²)^{-δ/2}` (`δ ≥ 0`) and weight ratio
  `(1 + ‖x‖²)^{(s₂ - s₁)/2}` (`s₂ ≤ s₁`).
* `WeightedBessel.fourierMultiplierCLM_laplacianNeg_eq_convolutionLp`: identification of the `L²`
  Fourier multiplier `(1 - Δ)^{-δ/2}` (`δ > 0`) with convolution by `exactBesselKernel δ`.
* `WeightedBessel.peetreBesselMajorant`: the Peetre-weighted Bessel majorant
  `2^{|s|/2} (1 + ‖z‖²)^{|s|/2} G_δ(z)` together with its nonnegativity and integrability.
* `WeightedBessel.conjBesselFun` and `WeightedBessel.conjBesselOp`: the conjugated Bessel
  operator `⟨x⟩^s (1 - Δ)^{-δ/2} ⟨x⟩^{-s}` on `L²(E; F)`, proved bounded via Peetre's inequality
  and Young's convolution inequality (`WeightedBessel.norm_conjBesselOp_le`) and identified
  distributionally (`WeightedBessel.toTemperedDistribution_conjBesselOp`).
* `WeightedBessel.weightedSobolevInclusion`: general continuous inclusion
  `H^{k₁}_{s₁}(E; F) →L[ℂ] H^{k₂}_{s₂}(E; F)` for `k₂ ≤ k₁` and `s₂ ≤ s₁`, together with its
  functoriality, compatibility with `weightInclusion`, `orderInclusionZero`, and `ofSchwartz`,
  and unbundled monotonicity `WeightedBessel.MemWeightedSobolev.mono`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Function Set
open scoped ENNReal NNReal Real SchwartzMap BesselPotentialSpace Laplacian ContDiff Topology

namespace WeightedBessel

/-! ### Symbol bounds, Peetre-weighted Bessel majorant, and convolution estimates -/

section SymbolsAndMajorant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_two_pi_smul_sq' (ξ : E) :
    ‖(2 * π) • ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_laplacianSymbol (k : ℝ) :
    (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  have hreal : (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2)).HasTemperateGrowth := by
    have h := Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow (H := E) (2 * π) (k / 2)
    have heq : (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2)) =
        fun ξ : E ↦ (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (k / 2) := by
      ext ξ; rw [norm_two_pi_smul_sq']
    rwa [heq]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hreal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_weightSymbol (s : ℝ) :
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_one_add_norm_sq_rpow (s : ℝ) :
    Continuous (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
    Or.inl (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_laplacianNeg_le {δ : ℝ} (hδ : 0 ≤ δ) (ξ : E) :
    ‖(((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : (1 : ℝ) ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
    have : 0 ≤ (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by positivity
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1
    (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)

/-- For `δ ≥ 0`, the negative-order Bessel symbol `(1 + (2π)² ‖ξ‖²)^{-δ/2}` belongs to `L^∞(E)`. -/
theorem memLp_laplacianNeg {δ : ℝ} (hδ : 0 ≤ δ) :
    MemLp (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ)) ∞
      (volume : Measure E) :=
  memLp_top_of_bound
    (hasTemperateGrowth_laplacianSymbol (-δ)).1.continuous.aestronglyMeasurable
    1 (.of_forall (norm_laplacianNeg_le hδ))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_japWeightDiff_le {s₁ s₂ : ℝ} (h : s₂ ≤ s₁) (x : E) :
    ‖(((1 + ‖x‖ ^ 2) ^ ((s₂ - s₁) / 2) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖])
    (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)

/-- For `s₂ ≤ s₁`, the weight ratio `(1 + ‖x‖²)^{(s₂ - s₁)/2}` belongs to `L^∞(E)`. -/
theorem memLp_japWeightDiff {s₁ s₂ : ℝ} (h : s₂ ≤ s₁) :
    MemLp (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((s₂ - s₁) / 2) : ℝ) : ℂ)) ∞ (volume : Measure E) :=
  memLp_top_of_bound
    (hasTemperateGrowth_weightSymbol (s₂ - s₁)).1.continuous.aestronglyMeasurable
    1 (.of_forall (norm_japWeightDiff_le h))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Peetre-weighted Bessel majorant `2^{|s|/2} (1 + ‖z‖²)^{|s|/2} G_δ(z)`. -/
def peetreBesselMajorant (s δ : ℝ) (z : E) : ℝ :=
  2 ^ (|s| / 2) * (1 + ‖z‖ ^ 2) ^ (|s| / 2) * exactBesselKernel δ z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional formula for `peetreBesselMajorant`. -/
theorem peetreBesselMajorant_def (s δ : ℝ) (z : E) :
    peetreBesselMajorant s δ z =
      2 ^ (|s| / 2) * (1 + ‖z‖ ^ 2) ^ (|s| / 2) * exactBesselKernel δ z := by
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `δ > 0`, `peetreBesselMajorant s δ` is pointwise nonnegative. -/
theorem peetreBesselMajorant_nonneg {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (z : E) :
    0 ≤ peetreBesselMajorant s δ z :=
  mul_nonneg (by positivity) (exactBesselKernel_nonneg hδ z)

/-- For `δ > 0` and every `s : ℝ`, `peetreBesselMajorant s δ` is integrable on `E`. -/
theorem integrable_peetreBesselMajorant {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    Integrable (peetreBesselMajorant (E := E) s δ) := by
  have heq : peetreBesselMajorant (E := E) s δ =
      fun z ↦ 2 ^ (|s| / 2) * ((1 + ‖z‖ ^ 2) ^ (|s| / 2) * exactBesselKernel δ z) := by
    ext z; rw [peetreBesselMajorant_def]; ring
  rw [heq]
  exact (integrable_one_add_norm_sq_rpow_mul_exactBesselKernel hδ (abs_nonneg s)).const_mul _

end SymbolsAndMajorant

/-! ### Conjugated Bessel operators and general continuous inclusions -/

section Inclusion

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- For `δ > 0`, the `L²` Fourier multiplier with symbol `(1 + (2π)² ‖ξ‖²)^{-δ/2}` coincides with
`L²` convolution by `exactBesselKernel δ`. -/
theorem fourierMultiplierCLM_laplacianNeg_eq_convolutionLp {δ : ℝ} (hδ : 0 < δ)
    (v : Lp F 2 (volume : Measure E)) :
    Lp.fourierMultiplierCLM F ((memLp_laplacianNeg (E := E) hδ.le).toLp _) v =
      TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (exactBesselKernel δ) (volume : Measure E) v := by
  have hcont₁ : Continuous
      (Lp.fourierMultiplierCLM F ((memLp_laplacianNeg (E := E) hδ.le).toLp _)) :=
    (Lp.fourierMultiplierCLM F _).continuous
  have hcont₂ : Continuous
      (TauCeti.convolutionLp (F := F) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (exactBesselKernel δ)
        (volume : Measure E)) :=
    (TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (exactBesselKernel δ)
      (volume : Measure E)).continuous
  have hdense : DenseRange (fun φ : 𝓢(E, F) ↦ φ.toLp 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (μ := (volume : Measure E))
  have heq :
      (Lp.fourierMultiplierCLM F ((memLp_laplacianNeg (E := E) hδ.le).toLp _) :
        Lp F 2 (volume : Measure E) → Lp F 2 (volume : Measure E)) =
      (TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (exactBesselKernel δ) (volume : Measure E) :
        Lp F 2 (volume : Measure E) → Lp F 2 (volume : Measure E)) := by
    refine hdense.equalizer hcont₁ hcont₂ (funext fun φ ↦ ?_)
    let K : E → ℝ := exactBesselKernel δ
    have hK : Integrable K := integrable_exactBesselKernel hδ
    have hφ₁ : Integrable (φ : E → F) := φ.integrable
    have hφ₂ : MemLp (φ : E → F) 2 (volume : Measure E) := φ.memLp 2 volume
    let g : E → F :=
      MeasureTheory.convolution K (φ : E → F) (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure E)
    have hg₁ : Integrable g := hK.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hφ₁
    have hφ_toLp : hφ₂.toLp (φ : E → F) = φ.toLp 2 (volume : Measure E) := by
      apply Lp.ext
      exact hφ₂.coeFn_toLp.trans (SchwartzMap.coeFn_toLp φ 2 volume).symm
    have hconv :
        TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) K (volume : Measure E)
          (φ.toLp 2 volume) =ᵐ[volume] g := by
      have h := TauCeti.convolutionLp_ae_eq_convolution (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hK hφ₂
      rwa [hφ_toLp] at h
    have hg₂ : MemLp g 2 (volume : Measure E) :=
      (Lp.memLp (TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) K (volume : Measure E)
        (φ.toLp 2 volume))).ae_eq hconv
    have hconv_eq :
        TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) K (volume : Measure E)
          (φ.toLp 2 volume) = hg₂.toLp g := by
      apply Lp.ext; exact hconv.trans hg₂.coeFn_toLp.symm
    have hF_conv :
        (𝓕 (TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) K (volume : Measure E)
          (φ.toLp 2 volume)) : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕 g := by
      rw [hconv_eq]; exact MeasureTheory.Integrable.coeFn_fourier_toLp hg₁ hg₂
    have hg_complex :
        g = MeasureTheory.convolution (fun x : E ↦ (K x : ℂ)) (φ : E → F)
          (ContinuousLinearMap.lsmul ℂ ℂ) (volume : Measure E) := by
      ext x; simp only [g, MeasureTheory.convolution_lsmul, Complex.coe_smul]
    have hKc : Integrable (fun x : E ↦ (K x : ℂ)) := hK.ofReal
    have hFg : ∀ ξ : E,
        𝓕 g ξ = (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ) • (𝓕 φ : 𝓢(E, F)) ξ := by
      intro ξ
      rw [hg_complex]
      have hconvF := Real.fourier_bilin_convolution_eq (ContinuousLinearMap.lsmul ℂ ℂ) hKc hφ₁ ξ
      rw [hconvF, ContinuousLinearMap.lsmul_apply, fourier_exactBesselKernel hδ ξ,
        SchwartzMap.fourier_coe]
    dsimp only [Function.comp_apply]
    apply (Lp.fourierTransformₗᵢ E F).injective
    change 𝓕 (Lp.fourierMultiplierCLM F ((memLp_laplacianNeg (E := E) hδ.le).toLp _)
        (φ.toLp 2 (volume : Measure E))) =
      𝓕 (TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (exactBesselKernel δ) (volume : Measure E) (φ.toLp 2 (volume : Measure E)))
    apply Lp.ext
    rw [Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_laplacianNeg (E := E) hδ.le).toLp _)
        (𝓕 (φ.toLp 2 (volume : Measure E))),
      (memLp_laplacianNeg (E := E) hδ.le).coeFn_toLp,
      SchwartzMap.coeFn_toLp (𝓕 φ : 𝓢(E, F)) 2 (volume : Measure E),
      hF_conv] with ξ hsmul hm hφF hc
    rw [SchwartzMap.toLp_fourier_eq] at hsmul ⊢
    rw [hsmul, Pi.smul_apply', hm, hφF, hc, hFg]
  exact congrFun heq v

/-- Pointwise integral formula defining the conjugated Bessel potential operator
`⟨x⟩^s (1 - Δ)^{-δ/2} ⟨x⟩^{-s}` on `v ∈ L²(E; F)`. -/
def conjBesselFun (s δ : ℝ) (v : Lp F 2 (volume : Measure E)) (x : E) : F :=
  (1 + ‖x‖ ^ 2) ^ (s / 2) •
    ∫ y : E, exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y)

omit [CompleteSpace F] in
/-- Definitional formula for `conjBesselFun`. -/
theorem conjBesselFun_def (s δ : ℝ) (v : Lp F 2 (volume : Measure E)) (x : E) :
    conjBesselFun s δ v x =
      (1 + ‖x‖ ^ 2) ^ (s / 2) •
        ∫ y : E, exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y) := by
  rfl

omit [CompleteSpace F] in
private theorem aestronglyMeasurable_conjBesselFun (s δ : ℝ)
    (v : Lp F 2 (volume : Measure E)) :
    AEStronglyMeasurable (conjBesselFun (E := E) s δ v) (volume : Measure E) := by
  have hker : AEStronglyMeasurable
      (fun p : E × E ↦ exactBesselKernel δ (p.1 - p.2))
      ((volume : Measure E).prod (volume : Measure E)) :=
    ((measurable_exactBesselKernel δ).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hw : AEStronglyMeasurable
      (fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) ^ (-s / 2))
      ((volume : Measure E).prod (volume : Measure E)) :=
    ((continuous_one_add_norm_sq_rpow (-s)).comp continuous_snd).aestronglyMeasurable
  have hv : AEStronglyMeasurable (fun p : E × E ↦ v p.2)
      ((volume : Measure E).prod (volume : Measure E)) :=
    (Lp.aestronglyMeasurable v).comp_snd
  have hint : AEStronglyMeasurable
      (fun x : E ↦ ∫ y : E, exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y))
      (volume : Measure E) :=
    (hker.smul (hw.smul hv)).integral_prod_right'
  exact (continuous_one_add_norm_sq_rpow s).aestronglyMeasurable.smul hint

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- For any `K ∈ L¹(E; ℝ)` and `v ∈ L²(E; F)`, the function `y ↦ K (x - y) * ‖v y‖` is integrable
for almost every `x ∈ E`. -/
theorem ae_integrable_majorant_conv (K : E → ℝ) (hK : Integrable K)
    (v : Lp F 2 (volume : Measure E)) :
    ∀ᵐ x : E ∂volume, Integrable (fun y : E ↦ K (x - y) * ‖v y‖) volume := by
  let g : E → ℝ := fun y ↦ ‖v y‖
  have hg : MemLp g 2 (volume : Measure E) := (Lp.memLp v).norm
  let H : E → ℝ≥0∞ := (fun z ↦ ‖K z‖ₑ) ⋆ₗ[volume] (fun y ↦ ‖g y‖ₑ)
  have hH_sq : ∫⁻ x : E, H x ^ 2 ∂volume ≤
      (∫⁻ z : E, ‖K z‖ₑ ∂volume) ^ 2 * ∫⁻ y : E, ‖g y‖ₑ ^ 2 ∂volume :=
    MeasureTheory.lintegral_lconvolution_sq_le
      hK.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
  have hK_lt : (∫⁻ z : E, ‖K z‖ₑ ∂volume) < ⊤ := hK.2
  have hg_lt : (∫⁻ y : E, ‖g y‖ₑ ^ 2 ∂volume) < ⊤ := by
    have hv2 : eLpNorm v 2 (volume : Measure E) =
        (∫⁻ y : E, ‖v y‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) :=
      MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Lp.aestronglyMeasurable v) |>.trans (by simp)
    have hrpow : (∫⁻ y : E, ‖v y‖ₑ ^ (2 : ℝ) ∂volume) =
        eLpNorm v 2 (volume : Measure E) ^ (2 : ℝ) := by
      rw [hv2, ← ENNReal.rpow_mul]; norm_num
    have heq : (∫⁻ y : E, ‖g y‖ₑ ^ 2 ∂volume) = ∫⁻ y : E, ‖v y‖ₑ ^ (2 : ℝ) ∂volume := by
      refine lintegral_congr fun y ↦ ?_
      rw [← ENNReal.rpow_natCast]
      simp [g]
    rw [heq, hrpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.eLpNorm_lt_top v).ne
  have hH_sq_lt : (∫⁻ x : E, H x ^ 2 ∂volume) < ⊤ :=
    hH_sq.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hK_lt) hg_lt)
  have hae : ∀ᵐ x : E ∂volume, H x ^ 2 < ⊤ := ae_lt_top'
    ((aemeasurable_lconvolution hK.aestronglyMeasurable.eNorm
      hg.aestronglyMeasurable.eNorm).pow_const 2) hH_sq_lt.ne
  filter_upwards [hae] with x hx
  have hHx : H x < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hx
    simp at hx
  have hfin : HasFiniteIntegral (fun y : E ↦ K (x - y) * g y) volume := by
    rw [HasFiniteIntegral]
    have hsub : (∫⁻ y : E, ‖K (x - y) * g y‖ₑ ∂volume) =
        ∫⁻ z : E, ‖K z * g (x - z)‖ₑ ∂volume := by
      have h1 : (∫⁻ y : E, ‖K (x - y) * g y‖ₑ ∂volume) =
          ∫⁻ y : E, ‖K (-y + x) * g (x - (-y + x))‖ₑ ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        rw [neg_add_eq_sub, sub_sub_cancel]
      have h2 := lintegral_neg_eq_self (μ := (volume : Measure E))
        (fun u : E ↦ ‖K (u + x) * g (x - (u + x))‖ₑ)
      have h3 := lintegral_add_right_eq_self (μ := (volume : Measure E))
        (fun z : E ↦ ‖K z * g (x - z)‖ₑ) x
      calc ∫⁻ y : E, ‖K (x - y) * g y‖ₑ ∂volume
          = ∫⁻ y : E, ‖K (-y + x) * g (x - (-y + x))‖ₑ ∂volume := h1
        _ = ∫⁻ u : E, ‖K (u + x) * g (x - (u + x))‖ₑ ∂volume := h2
        _ = ∫⁻ z : E, ‖K z * g (x - z)‖ₑ ∂volume := h3
    have heq : (∫⁻ z : E, ‖K z * g (x - z)‖ₑ ∂volume) = H x := by
      simp only [H, lconvolution_def]
      refine lintegral_congr fun z ↦ ?_
      rw [eNorm_mul, neg_add_eq_sub]
    rwa [hsub, heq]
  exact ⟨hK.aestronglyMeasurable.convolution_integrand_swap_snd (L := ContinuousLinearMap.mul ℝ ℝ)
    hg.aestronglyMeasurable x, hfin⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- Pointwise Peetre bound on the conjugated Bessel integrand:
`(1 + ‖x‖²)^{s/2} ‖G_δ(x - y) (1 + ‖y‖²)^{-s/2} z‖ ≤ peetreBesselMajorant s δ (x - y) * ‖z‖`. -/
theorem peetre_bessel_pointwise_le (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (x y : E) (z : F) :
    (1 + ‖x‖ ^ 2) ^ (s / 2) *
        ‖exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • z)‖ ≤
      peetreBesselMajorant (E := E) s δ (x - y) * ‖z‖ := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (exactBesselKernel_nonneg hδ _),
    Real.norm_of_nonneg (by positivity)]
  have hpeetre := TauCeti.one_add_norm_sq_rpow_le_mul_sub s x y
  have hypos : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have hKnn := exactBesselKernel_nonneg hδ (x - y)
  have hycancel : (1 + ‖y‖ ^ 2) ^ (s / 2) * (1 + ‖y‖ ^ 2) ^ (-s / 2) = 1 := by
    rw [← Real.rpow_add hypos, neg_div, add_neg_cancel, Real.rpow_zero]
  calc (1 + ‖x‖ ^ 2) ^ (s / 2) *
        (exactBesselKernel δ (x - y) * ((1 + ‖y‖ ^ 2) ^ (-s / 2) * ‖z‖))
      = ((1 + ‖x‖ ^ 2) ^ (s / 2) * (1 + ‖y‖ ^ 2) ^ (-s / 2)) *
          exactBesselKernel δ (x - y) * ‖z‖ := by ring
    _ ≤ ((2 ^ (|s| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s| / 2) * (1 + ‖y‖ ^ 2) ^ (s / 2)) *
          (1 + ‖y‖ ^ 2) ^ (-s / 2)) * exactBesselKernel δ (x - y) * ‖z‖ := by
        gcongr
    _ = (2 ^ (|s| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s| / 2) * exactBesselKernel δ (x - y)) *
          ((1 + ‖y‖ ^ 2) ^ (s / 2) * (1 + ‖y‖ ^ 2) ^ (-s / 2)) * ‖z‖ := by ring
    _ = peetreBesselMajorant (E := E) s δ (x - y) * ‖z‖ := by
        rw [hycancel, mul_one, peetreBesselMajorant_def]

omit [CompleteSpace F] in
private theorem integrable_besselIntegrand_of_majorant {s δ : ℝ} (hδ : 0 < δ)
    (v : Lp F 2 (volume : Measure E)) {x : E}
    (hx : Integrable (fun y : E ↦ peetreBesselMajorant (E := E) s δ (x - y) * ‖v y‖) volume) :
    Integrable (fun y : E ↦ exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y))
      volume := by
  have hm : AEStronglyMeasurable
      (fun y : E ↦ exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y)) volume :=
    ((measurable_exactBesselKernel δ).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
      ((continuous_one_add_norm_sq_rpow (-s)).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable v))
  refine (hx.const_mul (((1 + ‖x‖ ^ 2) ^ (s / 2))⁻¹)).mono' hm (.of_forall fun y ↦ ?_)
  have hxpos : (0 : ℝ) < (1 + ‖x‖ ^ 2) ^ (s / 2) := by positivity
  have h1 := peetre_bessel_pointwise_le s hδ x y (v y)
  calc ‖exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y)‖
      = ((1 + ‖x‖ ^ 2) ^ (s / 2))⁻¹ *
          ((1 + ‖x‖ ^ 2) ^ (s / 2) *
            ‖exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y)‖) := by
        field_simp [hxpos.ne']
    _ ≤ ((1 + ‖x‖ ^ 2) ^ (s / 2))⁻¹ * (peetreBesselMajorant s δ (x - y) * ‖v y‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hxpos.le)

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- Young's `L¹ * L² → L²` convolution bound for a nonnegative integrable kernel `K` convolved
with `‖v ·‖`. -/
theorem eLpNorm_conv_majorant_le (K : E → ℝ) (hK : Integrable K)
    (hK_nn : ∀ z, 0 ≤ K z) (v : Lp F 2 (volume : Measure E)) :
    eLpNorm
        (MeasureTheory.convolution K (fun y ↦ ‖v y‖)
          (ContinuousLinearMap.mul ℝ ℝ) (volume : Measure E)) 2
        (volume : Measure E) ≤
      ENNReal.ofReal (∫ z : E, K z) * eLpNorm v 2 (volume : Measure E) := by
  let g : E → ℝ := fun y ↦ ‖v y‖
  have hg : MemLp g 2 (volume : Measure E) := (Lp.memLp v).norm
  have hy := MeasureTheory.eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℝ ℝ)
    hK.aestronglyMeasurable hg.aestronglyMeasurable one_le_two
  have hmul_le : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)).trans_eq
      ENNReal.ofReal_one
  have hK_norm : eLpNorm K 1 (volume : Measure E) = ENNReal.ofReal (∫ z : E, K z) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable]
    have hcongr : (∫⁻ z : E, ‖K z‖ₑ) = ∫⁻ z : E, ENNReal.ofReal (K z) :=
      lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (hK_nn z)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hK (.of_forall hK_nn)]
  calc eLpNorm (MeasureTheory.convolution K g (ContinuousLinearMap.mul ℝ ℝ) volume) 2 volume
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm K 1 volume * eLpNorm g 2 volume := hy
    _ ≤ 1 * ENNReal.ofReal (∫ z : E, K z) * eLpNorm v 2 volume := by
        rw [hK_norm, eLpNorm_norm (v : E → F) (Lp.aestronglyMeasurable v)]
        gcongr
    _ = ENNReal.ofReal (∫ z : E, K z) * eLpNorm v 2 volume := by rw [one_mul]

omit [CompleteSpace F] in
private theorem memLp_conjBesselFun {s δ : ℝ} (hδ : 0 < δ)
    (v : Lp F 2 (volume : Measure E)) :
    MemLp (conjBesselFun (E := E) s δ v) 2 (volume : Measure E) ∧
      eLpNorm (conjBesselFun (E := E) s δ v) 2 (volume : Measure E) ≤
        ENNReal.ofReal (∫ z : E, peetreBesselMajorant (E := E) s δ z) *
          eLpNorm v 2 (volume : Measure E) := by
  let K : E → ℝ := peetreBesselMajorant (E := E) s δ
  have hK : Integrable K := integrable_peetreBesselMajorant hδ s
  let convKg : E → ℝ :=
    MeasureTheory.convolution K (fun y ↦ ‖v y‖)
      (ContinuousLinearMap.mul ℝ ℝ) (volume : Measure E)
  have hconv_bound := eLpNorm_conv_majorant_le K hK (peetreBesselMajorant_nonneg hδ s) v
  have hpt : ∀ᵐ x : E ∂volume, ‖conjBesselFun (E := E) s δ v x‖ ≤ convKg x := by
    filter_upwards [ae_integrable_majorant_conv K hK v] with x hx
    dsimp only [convKg]
    rw [conjBesselFun_def, norm_smul, Real.norm_of_nonneg (by positivity),
      MeasureTheory.convolution_mul_swap]
    have hdom : ∀ y : E,
        ‖exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y)‖ ≤
          ((1 + ‖x‖ ^ 2) ^ (s / 2))⁻¹ * (K (x - y) * ‖v y‖) := by
      intro y
      have hxpos : (0 : ℝ) < (1 + ‖x‖ ^ 2) ^ (s / 2) := by positivity
      have h1 := peetre_bessel_pointwise_le s hδ x y (v y)
      calc ‖exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y)‖
          = ((1 + ‖x‖ ^ 2) ^ (s / 2))⁻¹ *
              ((1 + ‖x‖ ^ 2) ^ (s / 2) *
                ‖exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y)‖) := by
            field_simp [hxpos.ne']
        _ ≤ ((1 + ‖x‖ ^ 2) ^ (s / 2))⁻¹ * (K (x - y) * ‖v y‖) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hxpos.le)
    calc (1 + ‖x‖ ^ 2) ^ (s / 2) *
          ‖∫ y : E, exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y)‖
        ≤ (1 + ‖x‖ ^ 2) ^ (s / 2) *
            ∫ y : E, ‖exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ (1 + ‖x‖ ^ 2) ^ (s / 2) *
            ∫ y : E, ((1 + ‖x‖ ^ 2) ^ (s / 2))⁻¹ * (K (x - y) * ‖v y‖) := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (hx.const_mul _) (.of_forall hdom))
            (by positivity)
      _ = ∫ y : E, K (x - y) * ‖v y‖ := by
          rw [integral_const_mul, ← mul_assoc,
            mul_inv_cancel₀ (by positivity : (1 + ‖x‖ ^ 2) ^ (s / 2) ≠ 0), one_mul]
  have hel_le : eLpNorm (conjBesselFun (E := E) s δ v) 2 (volume : Measure E) ≤
      eLpNorm convKg 2 (volume : Measure E) :=
    eLpNorm_mono_ae (aestronglyMeasurable_conjBesselFun s δ v) (hpt.mono fun x hx ↦ by
      have hconv_nn : 0 ≤ convKg x :=
        MeasureTheory.integral_nonneg fun y ↦
          mul_nonneg (peetreBesselMajorant_nonneg hδ s y) (norm_nonneg (v (x - y)))
      simpa [Real.norm_of_nonneg hconv_nn] using hx)
  have hel_bound : eLpNorm (conjBesselFun (E := E) s δ v) 2 (volume : Measure E) ≤
      ENNReal.ofReal (∫ z : E, K z) * eLpNorm v 2 (volume : Measure E) :=
    hel_le.trans hconv_bound
  have hel_top : eLpNorm (conjBesselFun (E := E) s δ v) 2 (volume : Measure E) < ⊤ :=
    hel_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top v))
  exact ⟨hel_top, hel_bound⟩

/-- The bounded conjugated Bessel potential operator `⟨x⟩^s (1 - Δ)^{-δ/2} ⟨x⟩^{-s}` on
`L²(E; F)` for `δ > 0` and any weight exponent `s : ℝ`. -/
def conjBesselOp (s δ : ℝ) (hδ : 0 < δ) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun v := (memLp_conjBesselFun hδ v).1.toLp (conjBesselFun (E := E) s δ v)
      map_add' v₁ v₂ := by
        apply Lp.ext
        filter_upwards [(memLp_conjBesselFun hδ (v₁ + v₂)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_conjBesselFun hδ v₁).1.toLp _)
            ((memLp_conjBesselFun hδ v₂).1.toLp _),
          (memLp_conjBesselFun hδ v₁).1.coeFn_toLp,
          (memLp_conjBesselFun hδ v₂).1.coeFn_toLp,
          ae_integrable_majorant_conv (peetreBesselMajorant s δ)
            (integrable_peetreBesselMajorant hδ s) v₁,
          ae_integrable_majorant_conv (peetreBesselMajorant s δ)
            (integrable_peetreBesselMajorant hδ s) v₂]
          with x h12 hadd h1 h2 hint1 hint2
        rw [h12, hadd, Pi.add_apply, h1, h2]
        simp only [conjBesselFun_def]
        have hcongr :
            (∫ y : E, exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • (v₁ + v₂) y)) =
            ∫ y : E,
              exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v₁ y) +
              exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v₂ y) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add v₁ v₂] with y hy
          rw [hy, Pi.add_apply, smul_add, smul_add]
        rw [hcongr,
          integral_add (integrable_besselIntegrand_of_majorant hδ v₁ hint1)
            (integrable_besselIntegrand_of_majorant hδ v₂ hint2),
          smul_add]
      map_smul' c v := by
        apply Lp.ext
        filter_upwards [(memLp_conjBesselFun hδ (c • v)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_conjBesselFun hδ v).1.toLp (conjBesselFun (E := E) s δ v)),
          (memLp_conjBesselFun hδ v).1.coeFn_toLp] with x hcv hsmul hv
        simp only [RingHom.id_apply] at hsmul ⊢
        rw [hcv, hsmul, Pi.smul_apply, hv]
        simp only [conjBesselFun_def]
        have hcongr :
            (∫ y : E, exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • (c • v) y)) =
            ∫ y : E,
              c • (exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s / 2) • v y)) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c v] with y hy
          rw [hy, Pi.smul_apply, smul_comm ((1 + ‖y‖ ^ 2) ^ (-s / 2)) c (v y),
            smul_comm (exactBesselKernel δ (x - y)) c _]
        rw [hcongr, integral_smul, smul_comm] }
    (∫ z : E, peetreBesselMajorant (E := E) s δ z)
    fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      have hbound := (memLp_conjBesselFun (E := E) (s := s) hδ v).2
      have hv_ne : eLpNorm (v : E → F) 2 (volume : Measure E) ≠ ⊤ :=
        (Lp.eLpNorm_lt_top v).ne
      have hcv_ne : eLpNorm (conjBesselFun (E := E) s δ v) 2 (volume : Measure E) ≠ ⊤ :=
        (memLp_conjBesselFun hδ v).1.eLpNorm_lt_top.ne
      rw [← ENNReal.ofReal_toReal hv_ne,
        ← ENNReal.ofReal_mul (integral_nonneg (peetreBesselMajorant_nonneg hδ s)),
        ← ENNReal.ofReal_toReal hcv_ne] at hbound
      have hreal := (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (integral_nonneg (peetreBesselMajorant_nonneg hδ s))
          ENNReal.toReal_nonneg)).mp hbound
      simpa [Lp.norm_def] using hreal

omit [CompleteSpace F] in
/-- Almost-everywhere integral representation of `conjBesselOp`. -/
theorem conjBesselOp_ae_eq {s δ : ℝ} (hδ : 0 < δ)
    (v : Lp F 2 (volume : Measure E)) :
    conjBesselOp (E := E) (F := F) s δ hδ v =ᵐ[volume] conjBesselFun (E := E) s δ v := by
  change (memLp_conjBesselFun hδ v).1.toLp (conjBesselFun (E := E) s δ v) =ᵐ[volume] _
  exact (memLp_conjBesselFun hδ v).1.coeFn_toLp

omit [CompleteSpace F] in
/-- `L²` membership of `conjBesselFun s δ v` for `δ > 0`. -/
theorem memLp_conjBesselFun_of_pos {s δ : ℝ} (hδ : 0 < δ)
    (v : Lp F 2 (volume : Measure E)) :
    MemLp (conjBesselFun (E := E) s δ v) 2 (volume : Measure E) :=
  (memLp_conjBesselFun hδ v).1

omit [CompleteSpace F] in
/-- Definitional characterization of `conjBesselOp` as the `L²` class of `conjBesselFun`. -/
theorem conjBesselOp_def {s δ : ℝ} (hδ : 0 < δ)
    (v : Lp F 2 (volume : Measure E)) :
    conjBesselOp (E := E) (F := F) s δ hδ v =
      (memLp_conjBesselFun_of_pos hδ v).toLp (conjBesselFun (E := E) s δ v) := by
  apply Lp.ext
  exact (conjBesselOp_ae_eq hδ v).trans (memLp_conjBesselFun_of_pos hδ v).coeFn_toLp.symm

omit [CompleteSpace F] in
/-- Operator norm bound for `conjBesselOp` via Peetre's inequality and Young's convolution
inequality. -/
theorem norm_conjBesselOp_le {s δ : ℝ} (hδ : 0 < δ) :
    ‖conjBesselOp (E := E) (F := F) s δ hδ‖ ≤
      ∫ z : E, peetreBesselMajorant (E := E) s δ z :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg (peetreBesselMajorant_nonneg hδ s)) _

private def schwartzConjBessel (s δ : ℝ) : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  (SchwartzMap.smulLeftCLM F
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))).comp
    ((SchwartzMap.fourierMultiplierCLM F
      (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ))).comp
      (SchwartzMap.smulLeftCLM F
        (fun y : E ↦ (((1 + ‖y‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))))

private theorem conjBesselOp_toLp_schwartz {s δ : ℝ} (hδ : 0 < δ) (φ : 𝓢(E, F)) :
    conjBesselOp (E := E) (F := F) s δ hδ (φ.toLp 2 (volume : Measure E)) =
      (schwartzConjBessel (E := E) (F := F) s δ φ).toLp 2 (volume : Measure E) := by
  let ψ : 𝓢(E, F) := SchwartzMap.smulLeftCLM F
    (fun y : E ↦ (((1 + ‖y‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) φ
  let χ : 𝓢(E, F) := SchwartzMap.fourierMultiplierCLM F
    (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ)) ψ
  have hχ_eq : χ.toLp 2 (volume : Measure E) =
      TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (exactBesselKernel δ)
        (volume : Measure E) (ψ.toLp 2 (volume : Measure E)) := by
    have h1 := SchwartzMap.toLp_fourierMultiplierCLM_eq
      (hasTemperateGrowth_laplacianSymbol (-δ))
      (memLp_laplacianNeg (E := E) hδ.le) ψ
    rw [← h1]
    exact fourierMultiplierCLM_laplacianNeg_eq_convolutionLp hδ (ψ.toLp 2 (volume : Measure E))
  have hψ_toLp : (ψ.memLp 2 volume).toLp (ψ : E → F) = ψ.toLp 2 (volume : Measure E) := by
    apply Lp.ext
    exact (ψ.memLp 2 volume).coeFn_toLp.trans (SchwartzMap.coeFn_toLp ψ 2 volume).symm
  have hχ_ae : (χ : E → F) =ᵐ[volume]
      MeasureTheory.convolution (exactBesselKernel δ) (ψ : E → F)
        (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure E) := by
    have hconv := TauCeti.convolutionLp_ae_eq_convolution (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (integrable_exactBesselKernel hδ) (ψ.memLp 2 volume)
    rw [hψ_toLp] at hconv
    filter_upwards [SchwartzMap.coeFn_toLp χ 2 (volume : Measure E), hconv] with x hx hc
    rw [← hx, hχ_eq]
    exact hc
  apply Lp.ext
  filter_upwards [conjBesselOp_ae_eq hδ (φ.toLp 2 (volume : Measure E)),
    SchwartzMap.coeFn_toLp (schwartzConjBessel (E := E) (F := F) s δ φ) 2 (volume : Measure E),
    hχ_ae] with x h1 h2 h3
  rw [h1, h2]
  simp only [schwartzConjBessel, ContinuousLinearMap.comp_apply]
  change conjBesselFun s δ (φ.toLp 2 volume) x =
    (SchwartzMap.smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) χ) x
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_weightSymbol s), h3,
    MeasureTheory.convolution_lsmul_swap, conjBesselFun_def]
  have hsm : ∀ (a : ℝ) (z : F), (((a : ℝ) : ℂ)) • z = a • z := fun a z ↦
    Complex.coe_smul a z
  rw [hsm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp φ 2 (volume : Measure E)] with y hy
  rw [hy]
  simp only [ψ, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_weightSymbol (-s)), hsm]

/-- Distributional action of `conjBesselOp`: as a tempered distribution,
`conjBesselOp s δ hδ v = ⟨x⟩^s (1 - Δ)^{-δ/2} ⟨x⟩^{-s} v`. -/
theorem toTemperedDistribution_conjBesselOp {s δ : ℝ} (hδ : 0 < δ)
    (v : Lp F 2 (volume : Measure E)) :
    ((conjBesselOp (E := E) (F := F) s δ hδ v : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      japWeightOp E F s (laplacianPowerOp E F (-δ) (japWeightOp E F (-s) (v : 𝓢'(E, F)))) := by
  have hcont₁ : Continuous (fun v : Lp F 2 (volume : Measure E) ↦
      ((conjBesselOp (E := E) (F := F) s δ hδ v : Lp F 2 (volume : Measure E)) : 𝓢'(E, F))) :=
    (Lp.toTemperedDistributionCLM F (volume : Measure E) 2).continuous.comp
      (conjBesselOp s δ hδ).continuous
  have hcont₂ : Continuous (fun v : Lp F 2 (volume : Measure E) ↦
      japWeightOp E F s (laplacianPowerOp E F (-δ) (japWeightOp E F (-s) (v : 𝓢'(E, F))))) :=
    (japWeightOp E F s).continuous.comp
      ((laplacianPowerOp E F (-δ)).continuous.comp
        ((japWeightOp E F (-s)).continuous.comp
          (Lp.toTemperedDistributionCLM F (volume : Measure E) 2).continuous))
  have hdense : DenseRange (fun φ : 𝓢(E, F) ↦ φ.toLp 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (μ := (volume : Measure E))
  have heq : ∀ φ : 𝓢(E, F),
      ((conjBesselOp (E := E) (F := F) s δ hδ (φ.toLp 2 (volume : Measure E)) :
        Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
        japWeightOp E F s (laplacianPowerOp E F (-δ)
          (japWeightOp E F (-s) ((φ.toLp 2 (volume : Measure E) : Lp F 2 (volume : Measure E)) :
            𝓢'(E, F)))) := by
    intro φ
    rw [conjBesselOp_toLp_schwartz hδ φ, Lp.toTemperedDistribution_toLp_eq,
      Lp.toTemperedDistribution_toLp_eq]
    simp only [schwartzConjBessel, ContinuousLinearMap.comp_apply, japWeightOp_def,
      laplacianPowerOp_def]
    change (SchwartzMap.toTemperedDistributionCLM E F volume
        (SchwartzMap.smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
          (SchwartzMap.fourierMultiplierCLM F
            (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ))
            (SchwartzMap.smulLeftCLM F
              (fun y : E ↦ (((1 + ‖y‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) φ)))) = _
    rw [← TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq,
      ← TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (hasTemperateGrowth_laplacianSymbol (-δ)),
      ← TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  exact congrFun (hdense.equalizer hcont₁ hcont₂ (funext heq)) v

private noncomputable def inclusionOfLt {k₁ k₂ s₁ s₂ : ℝ} (hk : k₂ < k₁) (hs : s₂ ≤ s₁) :
    WeightedSobolevSpace E F k₁ s₁ →L[ℂ] WeightedSobolevSpace E F k₂ s₂ :=
  let hδ : 0 < k₁ - k₂ := sub_pos.mpr hk
  let mapFn : WeightedSobolevSpace E F k₁ s₁ → WeightedSobolevSpace E F k₂ s₂ := fun u ↦
    { toDistr := u.toDistr
      toLp := conjBesselOp s₂ (k₁ - k₂) hδ (weightInclusion hs u).toLp
      weight_laplacian_eq := by
        rw [toTemperedDistribution_conjBesselOp hδ (weightInclusion hs u).toLp,
          ← (weightInclusion hs u).weight_laplacian_eq, toDistr_weightInclusion,
          japWeightOp_apply_japWeightOp, neg_add_cancel, japWeightOp_zero,
          ContinuousLinearMap.id_apply, laplacianPowerOp_apply_laplacianPowerOp]
        have hk_add : -(k₁ - k₂) + k₁ = k₂ := by ring
        rw [hk_add] }
  { toFun := mapFn
    map_add' u v := by ext; simp [mapFn]
    map_smul' c u := by ext; simp [mapFn]
    cont := by
      have hcomp : mapFn =
          (WeightedSobolevSpace.toLpₗᵢ E F k₂ s₂).symm ∘
            (conjBesselOp (E := E) (F := F) s₂ (k₁ - k₂) hδ) ∘
            (WeightedSobolevSpace.toLpₗᵢ E F k₁ s₂) ∘
            (weightInclusion hs) := by
        ext1 u
        apply WeightedSobolevSpace.injective_toLp E F k₂ s₂
        simp only [mapFn, Function.comp_apply, WeightedSobolevSpace.toLpₗᵢ_apply,
          WeightedSobolevSpace.toLpₗᵢ_symm_apply, WeightedSobolevSpace.toLp_ofLp]
      rw [hcomp]
      exact (WeightedSobolevSpace.toLpₗᵢ E F k₂ s₂).symm.continuous.comp
        ((conjBesselOp s₂ (k₁ - k₂) hδ).continuous.comp
          ((WeightedSobolevSpace.toLpₗᵢ E F k₁ s₂).continuous.comp
            (weightInclusion hs).continuous)) }

/-- General continuous inclusion `H^{k₁}_{s₁}(E; F) →L[ℂ] H^{k₂}_{s₂}(E; F)` for all
`k₂ ≤ k₁` and `s₂ ≤ s₁`. Preserves the underlying tempered distribution. -/
def weightedSobolevInclusion {k₁ k₂ s₁ s₂ : ℝ} (hk : k₂ ≤ k₁) (hs : s₂ ≤ s₁) :
    WeightedSobolevSpace E F k₁ s₁ →L[ℂ] WeightedSobolevSpace E F k₂ s₂ :=
  if hk_eq : k₂ = k₁ then
    { toFun u := (weightInclusion hs u).copy k₂ s₂ hk_eq.symm rfl
      map_add' u v := by ext; simp
      map_smul' c u := by ext; simp
      cont := by
        have hcont : Continuous (fun u : WeightedSobolevSpace E F k₁ s₁ ↦
            (weightInclusion hs u).copy k₂ s₂ hk_eq.symm rfl) := by
          subst hk_eq
          have hcopy : (fun u : WeightedSobolevSpace E F k₂ s₁ ↦
              (weightInclusion hs u).copy k₂ s₂ rfl rfl) = weightInclusion hs :=
            funext fun u ↦ WeightedSobolevSpace.ext (WeightedSobolevSpace.toDistr_copy _ _ _)
          rw [hcopy]
          exact (weightInclusion (E := E) (F := F) hs).continuous
        exact hcont }
  else
    inclusionOfLt (lt_of_le_of_ne hk hk_eq) hs

/-- The general inclusion `weightedSobolevInclusion hk hs` preserves the underlying tempered
distribution. -/
@[simp]
theorem toDistr_weightedSobolevInclusion {k₁ k₂ s₁ s₂ : ℝ} (hk : k₂ ≤ k₁) (hs : s₂ ≤ s₁)
    (u : WeightedSobolevSpace E F k₁ s₁) :
    (weightedSobolevInclusion hk hs u).toDistr = u.toDistr := by
  by_cases hk_eq : k₂ = k₁
  · simp [weightedSobolevInclusion, hk_eq]
  · simp [weightedSobolevInclusion, hk_eq, inclusionOfLt]

/-- `weightedSobolevInclusion` at equal order and weight is the identity. -/
@[simp]
theorem weightedSobolevInclusion_self {k s : ℝ} (u : WeightedSobolevSpace E F k s) :
    weightedSobolevInclusion (le_refl k) (le_refl s) u = u :=
  WeightedSobolevSpace.ext (by simp)

/-- Composition law for `weightedSobolevInclusion`. -/
@[simp]
theorem weightedSobolevInclusion_comp {k₁ k₂ k₃ s₁ s₂ s₃ : ℝ} (hk₁ : k₂ ≤ k₁) (hs₁ : s₂ ≤ s₁)
    (hk₂ : k₃ ≤ k₂) (hs₂ : s₃ ≤ s₂) (u : WeightedSobolevSpace E F k₁ s₁) :
    weightedSobolevInclusion hk₂ hs₂ (weightedSobolevInclusion hk₁ hs₁ u) =
      weightedSobolevInclusion (hk₂.trans hk₁) (hs₂.trans hs₁) u :=
  WeightedSobolevSpace.ext (by simp)

/-- `weightedSobolevInclusion` agrees with `weightInclusion` at equal order. -/
theorem weightedSobolevInclusion_eq_weightInclusion {k s₁ s₂ : ℝ} (hs : s₂ ≤ s₁)
    (u : WeightedSobolevSpace E F k s₁) :
    weightedSobolevInclusion le_rfl hs u = weightInclusion hs u :=
  WeightedSobolevSpace.ext (by simp)

/-- `weightedSobolevInclusion` agrees with `orderInclusionZero` at weight `0`. -/
theorem weightedSobolevInclusion_eq_orderInclusionZero {k₁ k₂ : ℝ} (hk : k₂ ≤ k₁)
    (u : WeightedSobolevSpace E F k₁ 0) :
    weightedSobolevInclusion hk le_rfl u = orderInclusionZero hk u :=
  WeightedSobolevSpace.ext (by simp)

/-- `weightedSobolevInclusion` commutes with `ofSchwartz`. -/
@[simp]
theorem weightedSobolevInclusion_ofSchwartz {k₁ k₂ s₁ s₂ : ℝ} (hk : k₂ ≤ k₁) (hs : s₂ ≤ s₁)
    (f : 𝓢(E, F)) :
    weightedSobolevInclusion hk hs (ofSchwartz k₁ s₁ f) = ofSchwartz k₂ s₂ f :=
  WeightedSobolevSpace.ext (by simp)

/-- Unbundled monotonicity of `MemWeightedSobolev` in both order `k` and weight `s`. -/
theorem MemWeightedSobolev.mono {k₁ k₂ s₁ s₂ : ℝ} (hk : k₂ ≤ k₁) (hs : s₂ ≤ s₁)
    {u : 𝓢'(E, F)} (hu : MemWeightedSobolev k₁ s₁ u) :
    MemWeightedSobolev k₂ s₂ u := by
  simpa using
    (weightedSobolevInclusion hk hs hu.toWeightedSobolevSpace).memWeightedSobolev_toDistr

/-- For `k₂ = k₁`, `weightedSobolevInclusion` has the same `L²` representative as
`weightInclusion`. -/
theorem toLp_weightedSobolevInclusion_of_eq {k s₁ s₂ : ℝ} (hs : s₂ ≤ s₁)
    (u : WeightedSobolevSpace E F k s₁) :
    (weightedSobolevInclusion (le_refl k) hs u).toLp = (weightInclusion hs u).toLp := by
  rw [weightedSobolevInclusion_eq_weightInclusion]

/-- For `k₂ < k₁`, the `L²` representative of `weightedSobolevInclusion hk.le hs u` is given by
applying `conjBesselOp s₂ (k₁ - k₂)` to `(weightInclusion hs u).toLp`. -/
theorem toLp_weightedSobolevInclusion_of_lt {k₁ k₂ s₁ s₂ : ℝ} (hk : k₂ < k₁) (hs : s₂ ≤ s₁)
    (u : WeightedSobolevSpace E F k₁ s₁) :
    (weightedSobolevInclusion hk.le hs u).toLp =
      conjBesselOp s₂ (k₁ - k₂) (sub_pos.mpr hk) (weightInclusion hs u).toLp := by
  simp [weightedSobolevInclusion, hk.ne, inclusionOfLt]

end Inclusion

end WeightedBessel
