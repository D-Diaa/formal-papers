/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import PaperLib.Analysis.FunctionalSpaces.WeightedBesov.BesselPotential
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# Bessel Potential Embeddings and Fractional Sobolev Multiplier Bounds

This module connects scaled Bessel potentials on tempered distributions and $L^2$ Fourier
multipliers on real fractional Sobolev spaces to Rychkov's weighted Besov spaces
$\mathcal{B}^{s, w}_{p, q}$ on `EuclideanSpace ℝ (Fin d)` (Stein 1970, Chapter V; Rychkov 2001).
We prove compatibility of `MemLp.rychkovPolyToTempered` with `Distribution.ofFun`, establish the
$(1 - c\Delta)^{-s/2} : L^p(P) \to \mathcal{B}^{s, P}_{p, \infty}$ embedding ($c > 0$, $s \le 1$,
$1 \le p < \infty$) in tempered-distribution and kernel-intertwining forms, construct real-valued
$L^2$ Fourier multipliers `MeasureTheory.Lp.realFourierMultiplier`, and prove a unified
`PaperLib.RealFracSobolev`-to-exponential-weighted-Besov bound with dimension-only constant.

## Main declarations

* `MeasureTheory.MemLp.locallyIntegrable_volume_of_rychkovPolyWeight`,
  `MeasureTheory.MemLp.toRealDistribution_rychkovPolyToTempered`.
* `Distribution.exists_weightedBesovENorm_rychkovPolyWeight_le_besselPotential`,
  `Distribution.memWeightedBesov_rychkovPolyWeight_of_besselPotentialScaled_eq`,
  `Distribution.exists_weightedBesovENorm_rychkovPolyWeight_le_of_besselRychkovKernel_conv`.
* `MeasureTheory.Lp.realFourierMultiplier`, `MeasureTheory.Lp.norm_realFourierMultiplier_le`,
  `MeasureTheory.Lp.ofReal_compLp_realFourierMultiplier_eq`,
  `MeasureTheory.Lp.fourier_ofReal_realFourierMultiplier_ae`.
* `Distribution.exists_weightedBesovENorm_expWeight_realFourierMultiplier_le`,
  `Distribution.memWeightedBesov_expWeight_realFourierMultiplier`.
-/

public section
noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate Convolution Distributions ENNReal FourierTransform NNReal Real
  SchwartzMap Topology

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝓓R[" d "]" => 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)
local notation "𝓓'R[" d "]" => 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)

/-! ### Consistency of polynomial-weighted tempered and regular distributions -/
namespace MeasureTheory
/-- Every `g ∈ L^p(rychkovPolyWeight d)` with `1 ≤ p < ∞` is locally integrable with respect to
Lebesgue measure `volume` on `EuclideanSpace ℝ (Fin d)`. -/
theorem MemLp.locallyIntegrable_volume_of_rychkovPolyWeight {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {g : E[d] → ℝ}
    (hg : MemLp g p (weightedVolume (rychkovPolyWeight d))) : LocallyIntegrable g volume := by
  have hnorm := eLpNorm_weightedVolume_eq_mul_rpow (measurable_rychkovPolyWeight d).aemeasurable
    (rychkovPolyWeight_pos d) (zero_lt_one.trans_le hp) hp_top g
  have hw_lp : MemLp (fun x ↦ rychkovPolyWeight d x ^ (1 / p.toReal) * g x) p volume := by
    rw [MemLp, ← hnorm]; exact hg.eLpNorm_lt_top
  have hc : Continuous fun x : E[d] ↦ rychkovPolyWeight d x ^ (-(1 / p.toReal)) :=
    (continuous_rychkovPolyWeight d).rpow_const fun x ↦ Or.inl (rychkovPolyWeight_pos d x).ne'
  refine ((hw_lp.locallyIntegrable hp).continuous_smul hc).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← Real.rpow_add (rychkovPolyWeight_pos d x), neg_add_cancel, Real.rpow_zero,
    one_mul]

/-- Restricting the tempered distribution `hg.rychkovPolyToTempered hp hp_top` of any
`g ∈ L^p(rychkovPolyWeight d)` (`1 ≤ p < ∞`) to real test functions recovers the regular
distribution `Distribution.ofFun ⊤ g volume ⊤`. -/
theorem MemLp.toRealDistribution_rychkovPolyToTempered {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {g : E[d] → ℝ}
    (hg : MemLp g p (weightedVolume (rychkovPolyWeight d))) :
    (hg.rychkovPolyToTempered hp hp_top).toRealDistribution =
      Distribution.ofFun (⊤ : Opens E[d]) g volume ⊤ := by
  ext ψ
  rw [TemperedDistribution.toRealDistribution_apply, hg.rychkovPolyToTempered_apply hp hp_top,
    Distribution.ofFun_apply
      ((hg.locallyIntegrable_volume_of_rychkovPolyWeight hp hp_top).locallyIntegrableOn _)]
  have heq : (fun x : E[d] ↦ (((ψ.hasCompactSupport.toSchwartzMap ψ.contDiff).postcompCLM
      Complex.ofRealCLM) x) * (g x : ℂ)) = fun x ↦ ((ψ x * g x : ℝ) : ℂ) := by ext x; simp
  rw [heq, integral_complex_ofReal, Complex.ofReal_re]; rfl
end MeasureTheory

/-! ### Bessel-potential embedding into polynomial-weighted Besov spaces -/
namespace Distribution
section BesselEmbedding
variable {d : ℕ}

private lemma fourier_smul_besselSymbol_fourierInv_translate_reflect {c : ℝ} (hc : 0 ≤ c) (s : ℝ)
    (ψ : 𝓓R[d]) (x y : E[d]) :
    let χ := TestFunction.translate x (TestFunction.reflect ψ)
    let u : 𝓢(E[d], ℂ) := (χ.hasCompactSupport.toSchwartzMap χ.contDiff).postcompCLM
      Complex.ofRealCLM
    (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ : E[d] ↦ (SchwartzMap.besselSymbolScaled c (-s) ξ : ℂ))
      (𝓕⁻ u))) y = (TestFunction.besselRychkovKernel c s ψ (x - y) : ℂ) := by
  intro χ u
  let ψC : 𝓢(E[d], ℂ) := (ψ.hasCompactSupport.toSchwartzMap ψ.contDiff).postcompCLM
    Complex.ofRealCLM
  set σ : E[d] → ℂ := fun ξ ↦ (SchwartzMap.besselSymbolScaled c (-s) ξ : ℂ)
  have hσ_tg : σ.HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.comp
    (SchwartzMap.hasTemperateGrowth_besselSymbolScaled c (-s))
  have hfinv_u (ξ : E[d]) :
      (𝓕⁻ u) ξ = Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * (𝓕 ψC) ξ := by
    rw [congrFun (SchwartzMap.fourierInv_coe u) ξ, congrFun (SchwartzMap.fourier_coe ψC) ξ,
      Real.fourierInv_eq', Real.fourier_eq', ← integral_sub_left_eq_self
        (fun z ↦ Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) • (u : _ → ℂ) z) volume x,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_); dsimp only
    have hu_apply : (u : E[d] → ℂ) (x - w) = (ψC : _ → ℂ) w := by simp [u, ψC, χ]
    rw [hu_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; rw [inner_sub_left]; push_cast; ring
  rw [congrFun (SchwartzMap.fourier_coe _) y, Real.fourier_eq',
    TestFunction.ofReal_besselRychkovKernel_eq_fourierInv hc, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hσ_tg, hfinv_u ξ, congrFun (SchwartzMap.fourier_coe ψC) ξ]
  have hσ_eq : σ ξ = (((1 + c * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
    dsimp only [σ]; rw [SchwartzMap.besselSymbolScaled_of_nonneg hc, neg_div]
  have hψC_eq : (ψC : E[d] → ℂ) = fun z ↦ (ψ z : ℂ) := by ext z; simp [ψC]
  rw [hσ_eq, hψC_eq]; simp only [smul_eq_mul]
  rw [show Complex.exp (↑(-2 * Real.pi * inner ℝ ξ y) * Complex.I) *
        ((((1 + c * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
          (Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
            𝓕 (fun z : E[d] ↦ (ψ z : ℂ)) ξ)) =
      (Complex.exp (↑(-2 * Real.pi * inner ℝ ξ y) * Complex.I) *
        Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I)) *
        ((((1 + c * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
          𝓕 (fun z : E[d] ↦ (ψ z : ℂ)) ξ) by ring, ← Complex.exp_add]
  congr 2; rw [inner_sub_right, real_inner_comm x ξ]; push_cast; ring

private lemma testConv_toRealDistribution_of_besselPotentialScaled_eq {c s : ℝ} (hc : 0 ≤ c)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : 𝓢'(E[d], ℂ)} {g : E[d] → ℝ}
    (hg : MemLp g p (weightedVolume (rychkovPolyWeight d)))
    (hfg : TemperedDistribution.besselPotentialScaled E[d] ℂ c s f =
      hg.rychkovPolyToTempered hp hp_top) (ψ : 𝓓R[d]) (x : E[d]) :
    testConv ψ f.toRealDistribution x =
      (TestFunction.besselRychkovKernel c s ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x := by
  have hf : f = TemperedDistribution.besselPotentialScaled E[d] ℂ c (-s)
      (hg.rychkovPolyToTempered hp hp_top) :=
    ((TemperedDistribution.besselPotentialScaled_neg_apply_eq_iff c s
      (hg.rychkovPolyToTempered hp hp_top) f).mpr hfg).symm
  rw [testConv_apply, TemperedDistribution.toRealDistribution_apply]; conv_lhs => rw [hf]
  rw [TemperedDistribution.besselPotentialScaled_def,
    TemperedDistribution.fourierMultiplierCLM_apply_apply, hg.rychkovPolyToTempered_apply hp hp_top]
  have hint_eq : (fun y : E[d] ↦
        (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ : E[d] ↦ (SchwartzMap.besselSymbolScaled c (-s) ξ : ℂ))
          (𝓕⁻ (((TestFunction.translate x (TestFunction.reflect ψ)).hasCompactSupport.toSchwartzMap
            (TestFunction.translate x (TestFunction.reflect ψ)).contDiff).postcompCLM
            Complex.ofRealCLM)))) y * (g y : ℂ)) =
      fun y ↦ ((TestFunction.besselRychkovKernel c s ψ (x - y) * g y : ℝ) : ℂ) := by
    ext y
    rw [fourier_smul_besselSymbol_fourierInv_translate_reflect hc s ψ x y, Complex.ofReal_mul]
  rw [hint_eq, integral_complex_ofReal, Complex.ofReal_re, convolution_mul_swap]

private lemma exists_weightedBesovENorm_rychkovPolyWeight_le_of_testConv_eq
    {c s : ℝ} (hc : 0 < c) (hs : s ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    ∃ C > 0, ∀ (u : 𝓓'R[d]) (g : E[d] → ℝ), AEStronglyMeasurable g volume →
      (∀ (ψ : 𝓓R[d]) (x : E[d]), testConv ψ u x =
        (TestFunction.besselRychkovKernel c s ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x) →
      weightedBesovENorm (TestFunction.stdRychkovKernel d) (rychkovPolyWeight d) s p ∞ u ≤
        ENNReal.ofReal C * eLpNorm g p (weightedVolume (rychkovPolyWeight d)) := by
  obtain ⟨φ₀, hφ₀⟩ := TestFunction.exists_isRychkovKernel d (2 * d + 2)
  obtain ⟨M, hM_pos, hM⟩ :=
    TestFunction.exists_integral_one_add_norm_pow_besselRychkovKernel_rychkovBlock_le hc hs hφ₀
      le_rfl
  obtain ⟨_, C_eq, _, hC_eq_pos, h_equiv⟩ :=
    exists_weightedBesovENorm_rychkovPolyWeight_equiv (s := s)
      (TestFunction.isRychkovKernel_stdRychkovKernel d) hφ₀
      (by push_cast; linarith) (by push_cast; linarith)
  have hp_r : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_r
  set C : ℝ := C_eq * ((2 : ℝ) ^ ((d : ℝ) / p.toReal) * M)
  refine ⟨C, by positivity, fun u g hg_meas hconv ↦ ?_⟩
  have hterm (j : ℕ) : weightedBesovTerm φ₀ (rychkovPolyWeight d) s p u j ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / p.toReal) * M) *
        eLpNorm g p (weightedVolume (rychkovPolyWeight d)) := by
    set Kj := TestFunction.besselRychkovKernel c s (TestFunction.rychkovBlock φ₀ j)
    have hKj_meas : AEStronglyMeasurable Kj volume :=
      (TestFunction.continuous_besselRychkovKernel c s _).aestronglyMeasurable
    have hK_int : Integrable (fun y ↦ (1 + ‖y‖ ^ (d + 1)) * |Kj y|) volume :=
      TestFunction.integrable_one_add_norm_pow_besselRychkovKernel c s (d + 1) _
    have hKp_meas : AEStronglyMeasurable
        (fun y ↦ (1 + ‖y‖ ^ (d + 1)) ^ (1 / p.toReal) * |Kj y|) volume :=
      (((continuous_const.add (continuous_norm.pow _)).rpow_const fun y ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ (d + 1)).ne').aestronglyMeasurable.mul
          hKj_meas.norm)
    have hL1_le : eLpNorm (fun y ↦ (1 + ‖y‖ ^ (d + 1)) ^ (1 / p.toReal) * |Kj y|) 1 volume ≤
        ENNReal.ofReal (M * (2 : ℝ) ^ (-s * (j : ℝ))) := by
      have hpt_le : eLpNorm (fun y ↦ (1 + ‖y‖ ^ (d + 1)) ^ (1 / p.toReal) * |Kj y|) 1 volume ≤
          eLpNorm (fun y ↦ (1 + ‖y‖ ^ (d + 1)) * |Kj y|) 1 volume := by
        refine eLpNorm_mono_ae hKp_meas (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
          (by linarith [pow_nonneg (norm_nonneg y) (d + 1)])
          (div_le_one_of_le₀ hp_r hp_pos.le)).trans_eq (Real.rpow_one _)) (abs_nonneg _)
      have heq_int : eLpNorm (fun y ↦ (1 + ‖y‖ ^ (d + 1)) * |Kj y|) 1 volume =
          ENNReal.ofReal (∫ y, (1 + ‖y‖ ^ (d + 1)) * |Kj y|) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hK_int.aestronglyMeasurable,
          ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall fun _ ↦ by positivity)]
        exact lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (by positivity)
      exact (hpt_le.trans_eq heq_int).trans (ENNReal.ofReal_le_ofReal (hM j))
    rw [weightedBesovTerm_def, funext (hconv (TestFunction.rychkovBlock φ₀ j))]
    refine (mul_le_mul_right ((eLpNorm_convolution_rychkovPolyWeight_le hp hp_top hKj_meas
      hg_meas).trans (mul_le_mul_left (mul_le_mul_right hL1_le _) _)) _).trans_eq ?_
    rw [← mul_assoc]; congr 1
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hcancel : (2 : ℝ) ^ ((j : ℝ) * s) * (2 : ℝ) ^ (-s * (j : ℝ)) = 1 := by
      rw [← Real.rpow_add two_pos, show (j : ℝ) * s + -s * (j : ℝ) = 0 by ring, Real.rpow_zero]
    exact (by ring : (2 : ℝ) ^ ((j : ℝ) * s) * (2 : ℝ) ^ ((d : ℝ) / p.toReal) *
      (M * (2 : ℝ) ^ (-s * (j : ℝ))) = ((2 : ℝ) ^ ((d : ℝ) / p.toReal) * M) *
      ((2 : ℝ) ^ ((j : ℝ) * s) * (2 : ℝ) ^ (-s * (j : ℝ)))).trans (by rw [hcancel, mul_one])
  refine ((h_equiv p ∞ hp hp_top le_top u).2.trans (mul_le_mul_right ?_ _)).trans_eq
    (by rw [← mul_assoc, ← ENNReal.ofReal_mul hC_eq_pos.le])
  rw [weightedBesovENorm_top]; exact iSup_le hterm

/-- **Bessel-potential embedding into polynomial-weighted Besov spaces (kernel-intertwining
form).** For `0 < c`, `s ≤ 1`, and `1 ≤ p < ∞`, there exists `C > 0` depending only on `d, c, s, p`
such that whenever locally integrable `F` and a.e. strongly measurable `g` satisfy
`(ψ ⋆ F) x = (besselRychkovKernel c s ψ ⋆ g) x` for all `ψ` and `x`,
`weightedBesovENorm (stdRychkovKernel d) (rychkovPolyWeight d) s p ∞ (ofFun ⊤ F volume ⊤) ≤
  ENNReal.ofReal C * eLpNorm g p (weightedVolume (rychkovPolyWeight d))`. -/
theorem exists_weightedBesovENorm_rychkovPolyWeight_le_of_besselRychkovKernel_conv
    {c s : ℝ} (hc : 0 < c) (hs : s ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    ∃ C > 0, ∀ {F g : E[d] → ℝ}, LocallyIntegrable F volume → AEStronglyMeasurable g volume →
      (∀ (ψ : 𝓓R[d]) (x : E[d]), ((ψ : E[d] → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) x =
        (TestFunction.besselRychkovKernel c s ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x) →
      weightedBesovENorm (TestFunction.stdRychkovKernel d) (rychkovPolyWeight d) s p ∞
        (ofFun (⊤ : Opens E[d]) F volume ⊤) ≤
        ENNReal.ofReal C * eLpNorm g p (weightedVolume (rychkovPolyWeight d)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_weightedBesovENorm_rychkovPolyWeight_le_of_testConv_eq (d := d) hc hs hp hp_top
  refine ⟨C, hC_pos, fun hF hg hconv ↦ hC _ _ hg fun ψ x ↦ ?_⟩
  rw [congrFun (testConv_ofFun ψ hF) x, hconv ψ x]

/-- **Bessel-potential embedding into polynomial-weighted Besov spaces (tempered-distribution
form).** For `0 < c`, `s ≤ 1`, and `1 ≤ p < ∞`, there exists `C > 0` depending only on `d, c, s, p`
such that whenever `f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)` and `g ∈ L^p(rychkovPolyWeight d)` satisfy
`besselPotentialScaled _ ℂ c s f = hg.rychkovPolyToTempered hp hp_top`, we have
`weightedBesovENorm (stdRychkovKernel d) (rychkovPolyWeight d) s p ∞ f.toRealDistribution ≤
  ENNReal.ofReal C * eLpNorm g p (weightedVolume (rychkovPolyWeight d))`. -/
theorem exists_weightedBesovENorm_rychkovPolyWeight_le_besselPotential
    {c s : ℝ} (hc : 0 < c) (hs : s ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    ∃ C > 0, ∀ (f : 𝓢'(E[d], ℂ)) (g : E[d] → ℝ)
      (hg : MemLp g p (weightedVolume (rychkovPolyWeight d))),
      TemperedDistribution.besselPotentialScaled E[d] ℂ c s f =
        hg.rychkovPolyToTempered hp hp_top →
      weightedBesovENorm (TestFunction.stdRychkovKernel d) (rychkovPolyWeight d) s p ∞
        f.toRealDistribution ≤
        ENNReal.ofReal C * eLpNorm g p (weightedVolume (rychkovPolyWeight d)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_weightedBesovENorm_rychkovPolyWeight_le_of_testConv_eq (d := d) hc hs hp hp_top
  exact ⟨C, hC_pos, fun f g hg hfg ↦ hC f.toRealDistribution g
    (hg.aestronglyMeasurable_volume_of_rychkovPolyWeight hp hp_top)
    (testConv_toRealDistribution_of_besselPotentialScaled_eq hc.le hp hp_top hg hfg)⟩

/-- Under the hypotheses of `exists_weightedBesovENorm_rychkovPolyWeight_le_besselPotential`,
`f.toRealDistribution` belongs to `MemWeightedBesov (stdRychkovKernel d) (rychkovPolyWeight d) s p
∞`. -/
theorem memWeightedBesov_rychkovPolyWeight_of_besselPotentialScaled_eq
    {c s : ℝ} (hc : 0 < c) (hs : s ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : 𝓢'(E[d], ℂ)} {g : E[d] → ℝ} (hg : MemLp g p (weightedVolume (rychkovPolyWeight d)))
    (hfg : TemperedDistribution.besselPotentialScaled E[d] ℂ c s f =
      hg.rychkovPolyToTempered hp hp_top) :
    MemWeightedBesov (TestFunction.stdRychkovKernel d) (rychkovPolyWeight d) s p ∞
      f.toRealDistribution := by
  obtain ⟨C, -, hC⟩ :=
    exists_weightedBesovENorm_rychkovPolyWeight_le_besselPotential (d := d) hc hs hp hp_top
  rw [memWeightedBesov_iff]
  exact (hC f g hg hfg).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

private lemma volume_ac_weightedVolume_rychkovPolyWeight (d : ℕ) :
    (volume : Measure E[d]) ≪ weightedVolume (rychkovPolyWeight d) :=
  Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [weightedVolume_def, withDensity_apply _ hs,
      lintegral_eq_zero_iff (measurable_rychkovPolyWeight d).ennreal_ofReal] at h0
    have heq : (volume.restrict s) univ = 0 :=
      measure_mono_null (fun x _ ↦ (ENNReal.ofReal_pos.mpr (rychkovPolyWeight_pos d x)).ne') h0
    rwa [Measure.restrict_apply_univ] at heq

instance instFactIntegralStdRychkovKernelNeZero (d : ℕ) :
    Fact (∫ x : E[d], TestFunction.stdRychkovKernel d x ≠ 0) :=
  ⟨(TestFunction.isRychkovKernel_iff.mp (TestFunction.isRychkovKernel_stdRychkovKernel d)).1⟩

instance instFactContinuousRychkovPolyWeight (d : ℕ) : Fact (Continuous (rychkovPolyWeight d)) :=
  ⟨continuous_rychkovPolyWeight d⟩

instance instFactAEMeasurableRychkovPolyWeight (d : ℕ) :
    Fact (AEMeasurable (rychkovPolyWeight d) volume) :=
  ⟨(measurable_rychkovPolyWeight d).aemeasurable⟩

instance instFactPosRychkovPolyWeight (d : ℕ) : Fact (∀ x : E[d], 0 < rychkovPolyWeight d x) :=
  ⟨rychkovPolyWeight_pos d⟩

/-- Continuous real-linear Bessel-potential operator `(1 - c Δ)^{-s / 2}` mapping
`Lp ℝ p (weightedVolume (rychkovPolyWeight d))` (`0 < c`, `s ≤ 1`, `1 ≤ p < ∞`) continuously into
`WeightedBesovSpace (stdRychkovKernel d) (rychkovPolyWeight d) s p ∞`. -/
def besselPolyBesovCLM (d : ℕ) {c s : ℝ} (hc : 0 < c) (hs : s ≤ 1) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    Lp ℝ p (weightedVolume (rychkovPolyWeight d)) →L[ℝ]
      WeightedBesovSpace (TestFunction.stdRychkovKernel d) (rychkovPolyWeight d) s p ∞ := by
  have hp : 1 ≤ p := Fact.out; have hp_top : p ≠ ∞ := Fact.out
  let hex := exists_weightedBesovENorm_rychkovPolyWeight_le_besselPotential (d := d) hc hs hp hp_top
  let C : ℝ := hex.choose
  have hC_pos : 0 < C := hex.choose_spec.1
  have hC := hex.choose_spec.2
  let toTemp (g : Lp ℝ p (weightedVolume (rychkovPolyWeight d))) : 𝓢'(E[d], ℂ) :=
    TemperedDistribution.besselPotentialScaled E[d] ℂ c (-s)
      ((Lp.memLp g).rychkovPolyToTempered hp hp_top)
  have hpot (g : Lp ℝ p (weightedVolume (rychkovPolyWeight d))) :
      TemperedDistribution.besselPotentialScaled E[d] ℂ c s (toTemp g) =
        (Lp.memLp g).rychkovPolyToTempered hp hp_top := by
    dsimp only [toTemp]
    rw [TemperedDistribution.besselPotentialScaled_besselPotentialScaled_apply, add_neg_cancel,
      TemperedDistribution.besselPotentialScaled_zero, ContinuousLinearMap.id_apply]
  have hadd_temp (g₁ g₂ : Lp ℝ p (weightedVolume (rychkovPolyWeight d))) :
      (Lp.memLp (g₁ + g₂)).rychkovPolyToTempered hp hp_top =
        (Lp.memLp g₁).rychkovPolyToTempered hp hp_top +
          (Lp.memLp g₂).rychkovPolyToTempered hp hp_top := by
    ext φ
    rw [add_apply, MemLp.rychkovPolyToTempered_apply, MemLp.rychkovPolyToTempered_apply,
      MemLp.rychkovPolyToTempered_apply,
      ← integral_add ((Lp.memLp g₁).integrable_schwartz_mul_of_rychkovPolyWeight hp hp_top φ)
        ((Lp.memLp g₂).integrable_schwartz_mul_of_rychkovPolyWeight hp hp_top φ)]
    refine integral_congr_ae (((volume_ac_weightedVolume_rychkovPolyWeight d).ae_eq
      (Lp.coeFn_add g₁ g₂)).mono fun x hx ↦ ?_)
    dsimp only [Pi.add_apply] at hx ⊢; rw [hx, Complex.ofReal_add, mul_add]
  have hsmul_temp (r : ℝ) (g : Lp ℝ p (weightedVolume (rychkovPolyWeight d))) :
      (Lp.memLp (r • g)).rychkovPolyToTempered hp hp_top =
        (r : ℂ) • (Lp.memLp g).rychkovPolyToTempered hp hp_top := by
    ext φ
    rw [smul_apply, smul_eq_mul, MemLp.rychkovPolyToTempered_apply,
      MemLp.rychkovPolyToTempered_apply, ← integral_const_mul]
    refine integral_congr_ae (((volume_ac_weightedVolume_rychkovPolyWeight d).ae_eq
      (Lp.coeFn_smul r g)).mono fun x hx ↦ ?_)
    dsimp only [Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx, Complex.ofReal_mul]; ring
  refine LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨(toTemp g).toRealDistribution,
        memWeightedBesov_rychkovPolyWeight_of_besselPotentialScaled_eq hc hs hp hp_top
          (Lp.memLp g) (hpot g)⟩
      map_add' := fun g₁ g₂ ↦ WeightedBesovSpace.ext (by
        dsimp only [toTemp]
        rw [hadd_temp, map_add, WeightedBesovSpace.toDistr_add]
        ext ψ; simp [TemperedDistribution.toRealDistribution_apply])
      map_smul' := fun r g ↦ WeightedBesovSpace.ext (by
        dsimp only [toTemp, RingHom.id_apply]
        rw [hsmul_temp, map_smul, WeightedBesovSpace.toDistr_smul]
        ext ψ; simp [TemperedDistribution.toRealDistribution_apply]) }
    C fun g ↦ ?_
  rw [WeightedBesovSpace.norm_def, Lp.norm_def]
  have hle := hC (toTemp g) g (Lp.memLp g) (hpot g)
  rw [← ENNReal.toReal_ofReal hC_pos.le, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hle

/-- Convolving `besselPolyBesovCLM d hc hs p g` with any test function `ψ` gives the spatial
convolution `besselRychkovKernel c s ψ ⋆ g`. -/
theorem testConv_besselPolyBesovCLM {c s : ℝ} (hc : 0 < c) (hs : s ≤ 1) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
    (g : Lp ℝ p (weightedVolume (rychkovPolyWeight d))) (ψ : 𝓓R[d]) (x : E[d]) :
    testConv ψ (besselPolyBesovCLM d hc hs p g).toDistr x =
      (TestFunction.besselRychkovKernel c s ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x := by
  have hp : 1 ≤ p := Fact.out; have hp_top : p ≠ ∞ := Fact.out
  refine testConv_toRealDistribution_of_besselPotentialScaled_eq hc.le hp hp_top (Lp.memLp g) ?_
    ψ x
  change TemperedDistribution.besselPotentialScaled E[d] ℂ c s
    (TemperedDistribution.besselPotentialScaled E[d] ℂ c (-s)
      ((Lp.memLp g).rychkovPolyToTempered hp hp_top)) = _
  rw [TemperedDistribution.besselPotentialScaled_besselPotentialScaled_apply, add_neg_cancel,
    TemperedDistribution.besselPotentialScaled_zero, ContinuousLinearMap.id_apply]

/-- If locally integrable `F` and `g ∈ Lp ℝ p (weightedVolume (rychkovPolyWeight d))` satisfy the
a.e. convolution intertwining `(ψ_j ⋆ F) =ᵐ[volume] (besselRychkovKernel c s ψ_j ⋆ g)` on every
canonical dyadic Rychkov block `ψ_j`, then `(besselPolyBesovCLM d hc hs p g).toDistr` coincides with
the regular distribution `ofFun ⊤ F volume ⊤`. -/
theorem besselPolyBesovCLM_toDistr_eq_ofFun_of_rychkovBlock_conv
    {c s : ℝ} (hc : 0 < c) (hs : s ≤ 1) (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
    {F : E[d] → ℝ} (hF : LocallyIntegrable F volume)
    (g : Lp ℝ p (weightedVolume (rychkovPolyWeight d)))
    (hconv : ∀ j : ℕ,
      ((TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) j : E[d] → ℝ)
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) =ᵐ[volume]
      (TestFunction.besselRychkovKernel c s
        (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) j)
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g)) :
    (besselPolyBesovCLM d hc hs p g).toDistr = ofFun (⊤ : Opens E[d]) F volume ⊤ := by
  have hp : 1 ≤ p := Fact.out
  refine sub_eq_zero.mp (eq_zero_of_weightedBesovENorm_eq_zero
    (TestFunction.isRychkovKernel_iff.mp (TestFunction.isRychkovKernel_stdRychkovKernel d)).1
    (measurable_rychkovPolyWeight d).aemeasurable (rychkovPolyWeight_pos d) (s := s)
    (zero_lt_one.trans_le hp) (q := ∞) ENNReal.zero_lt_top ?_)
  rw [weightedBesovENorm_top]
  refine ENNReal.iSup_eq_zero.mpr fun j ↦ ?_
  rw [weightedBesovTerm_def, mul_eq_zero]; right
  have hae_vol : testConv (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) j)
      ((besselPolyBesovCLM d hc hs p g).toDistr - ofFun (⊤ : Opens E[d]) F volume ⊤) =ᵐ[volume]
      (0 : E[d] → ℝ) := by
    filter_upwards [hconv j] with x hx
    rw [testConv_sub, Pi.sub_apply, testConv_besselPolyBesovCLM,
      congrFun (testConv_ofFun _ hF) x, hx, sub_self, Pi.zero_apply]
  have hae_w : testConv (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) j)
      ((besselPolyBesovCLM d hc hs p g).toDistr - ofFun (⊤ : Opens E[d]) F volume ⊤)
      =ᵐ[weightedVolume (rychkovPolyWeight d)] (0 : E[d] → ℝ) :=
    (withDensity_absolutelyContinuous volume _).ae_eq hae_vol
  rw [eLpNorm_congr_ae hae_w, eLpNorm_zero]

end BesselEmbedding
end Distribution

/-! ### Real-valued $L^2$ Fourier multipliers -/
namespace MeasureTheory.Lp
section RealFourierMultiplier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "L2R" => Lp ℝ 2 (volume : Measure E)
local notation "L2C" => Lp ℂ 2 (volume : Measure E)

/-- Continuous real-linear $L^2$ Fourier multiplier operator on `Lp ℝ 2 (volume : Measure E)`
associated with a real symbol `m : E → ℝ`, defined by taking the real part of
`fourierMultiplierCLM ℂ (Complex.ofRealCLM.compLp (hm.toLp m))` on `Complex.ofRealCLM.compLp u`
when `hm : MemLp m ∞ volume`, and `0` otherwise. -/
def realFourierMultiplier (m : E → ℝ) : L2R →L[ℝ] L2R :=
  @dite _ (MemLp m ∞ (volume : Measure E)) (Classical.propDecidable _)
    (fun hm ↦ Complex.reCLM.compLpL 2 (volume : Measure E) ∘L
      (fourierMultiplierCLM ℂ (Complex.ofRealCLM.compLp (hm.toLp m))).restrictScalars ℝ ∘L
      Complex.ofRealCLM.compLpL 2 (volume : Measure E))
    (fun _ ↦ 0)

/-- Explicit formula for `realFourierMultiplier m` when `m ∈ L^∞(volume)`. -/
theorem realFourierMultiplier_of_memLp {m : E → ℝ} (hm : MemLp m ∞ (volume : Measure E)) :
    realFourierMultiplier m = Complex.reCLM.compLpL 2 (volume : Measure E) ∘L
      (fourierMultiplierCLM ℂ (Complex.ofRealCLM.compLp (hm.toLp m))).restrictScalars ℝ ∘L
      Complex.ofRealCLM.compLpL 2 (volume : Measure E) := by
  unfold realFourierMultiplier; exact dite_eq_left_of_eq_true (eq_true hm)

/-- `realFourierMultiplier m` vanishes outside `L^∞(volume)`. -/
theorem realFourierMultiplier_of_not_memLp {m : E → ℝ} (hm : ¬ MemLp m ∞ (volume : Measure E)) :
    realFourierMultiplier m = 0 := by
  unfold realFourierMultiplier; exact dite_eq_right_of_eq_false (eq_false hm)

private theorem realFourierMultiplier_apply_of_memLp {m : E → ℝ}
    (hm : MemLp m ∞ (volume : Measure E)) (u : L2R) :
    realFourierMultiplier m u = Complex.reCLM.compLp
      (fourierMultiplierCLM ℂ (Complex.ofRealCLM.compLp (hm.toLp m))
        (Complex.ofRealCLM.compLp u)) := by
  rw [realFourierMultiplier_of_memLp hm]; rfl

/-- Congruence of `realFourierMultiplier` under almost-everywhere equality of symbols. -/
theorem realFourierMultiplier_congr_ae {m₁ m₂ : E → ℝ} (h : m₁ =ᵐ[volume] m₂) :
    realFourierMultiplier m₁ = realFourierMultiplier m₂ := by
  by_cases hm₁ : MemLp m₁ ∞ (volume : Measure E)
  · have hm₂ : MemLp m₂ ∞ (volume : Measure E) := hm₁.ae_eq h
    have hto : hm₁.toLp m₁ = hm₂.toLp m₂ := by
      apply Lp.ext
      filter_upwards [hm₁.coeFn_toLp, hm₂.coeFn_toLp, h] with ξ h1 h2 h12; rw [h1, h2, h12]
    rw [realFourierMultiplier_of_memLp hm₁, realFourierMultiplier_of_memLp hm₂, hto]
  · rw [realFourierMultiplier_of_not_memLp hm₁,
      realFourierMultiplier_of_not_memLp fun hm₂ ↦ hm₁ (hm₂.ae_eq h.symm)]

@[simp]
theorem realFourierMultiplier_zero : realFourierMultiplier (0 : E → ℝ) = 0 := by
  have hm : MemLp (0 : E → ℝ) ∞ (volume : Measure E) := MemLp.zero
  have h0 : Complex.ofRealCLM.compLp (0 : Lp ℝ ∞ (volume : Measure E)) = 0 :=
    map_zero (Complex.ofRealCLM.compLpL ∞ (volume : Measure E))
  rw [realFourierMultiplier_of_memLp hm, MemLp.toLp_zero, h0, fourierMultiplierCLM_zero]; ext1; simp

/-- Linearity of `realFourierMultiplier` in the symbol under addition. -/
theorem realFourierMultiplier_add {m₁ m₂ : E → ℝ}
    (hm₁ : MemLp m₁ ∞ (volume : Measure E)) (hm₂ : MemLp m₂ ∞ (volume : Measure E)) :
    realFourierMultiplier (m₁ + m₂) = realFourierMultiplier m₁ + realFourierMultiplier m₂ := by
  have hm : MemLp (m₁ + m₂) ∞ (volume : Measure E) := hm₁.add hm₂
  ext1 u; rw [add_apply, realFourierMultiplier_apply_of_memLp hm,
    realFourierMultiplier_apply_of_memLp hm₁, realFourierMultiplier_apply_of_memLp hm₂]
  have hsym : Complex.ofRealCLM.compLp (hm.toLp (m₁ + m₂)) =
      Complex.ofRealCLM.compLp (hm₁.toLp m₁) + Complex.ofRealCLM.compLp (hm₂.toLp m₂) := by
    rw [MemLp.toLp_add hm₁ hm₂]
    exact map_add (Complex.ofRealCLM.compLpL ∞ (volume : Measure E)) _ _
  rw [hsym, fourierMultiplierCLM_add, add_apply]
  exact map_add (Complex.reCLM.compLpL 2 (volume : Measure E)) _ _

/-- Scalar linearity of `realFourierMultiplier` in the symbol. -/
theorem realFourierMultiplier_smul (c : ℝ) (m : E → ℝ) :
    realFourierMultiplier (c • m) = c • realFourierMultiplier m := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul]
  · by_cases hm : MemLp m ∞ (volume : Measure E)
    · have hcm : MemLp (c • m) ∞ (volume : Measure E) := hm.const_smul c
      ext1 u; rw [smul_apply, realFourierMultiplier_apply_of_memLp hcm,
        realFourierMultiplier_apply_of_memLp hm]
      have hsym : Complex.ofRealCLM.compLp (hcm.toLp (c • m)) =
          (c : ℂ) • Complex.ofRealCLM.compLp (hm.toLp m) := by
        rw [MemLp.toLp_const_smul c hm]
        exact (map_smul (Complex.ofRealCLM.compLpL ∞ (volume : Measure E)) c _).trans
          (Complex.coe_smul _ _).symm
      rw [hsym, fourierMultiplierCLM_smul, smul_apply]
      change (Complex.reCLM.compLpL 2 (volume : Measure E)) ((c : ℂ) • _) = _
      rw [Complex.coe_smul]; exact map_smul (Complex.reCLM.compLpL 2 (volume : Measure E)) c _
    · rw [realFourierMultiplier_of_not_memLp fun hcm ↦
          hm (by simpa [inv_smul_smul₀ hc] using hcm.const_smul c⁻¹),
        realFourierMultiplier_of_not_memLp hm, smul_zero]

/-- Subtraction linearity of `realFourierMultiplier` in the symbol. -/
theorem realFourierMultiplier_sub {m₁ m₂ : E → ℝ}
    (hm₁ : MemLp m₁ ∞ (volume : Measure E)) (hm₂ : MemLp m₂ ∞ (volume : Measure E)) :
    realFourierMultiplier (m₁ - m₂) = realFourierMultiplier m₁ - realFourierMultiplier m₂ := by
  rw [sub_eq_add_neg, show (-m₂ : E → ℝ) = (-1 : ℝ) • m₂ by ext; simp,
    realFourierMultiplier_add hm₁ (hm₂.const_smul (-1)), realFourierMultiplier_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Operator-norm bound `‖realFourierMultiplier m u‖ ≤ B * ‖u‖` whenever `|m ξ| ≤ B` a.e. (`0 ≤ B`).
-/
theorem norm_realFourierMultiplier_le {m : E → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmB : ∀ᵐ ξ ∂volume, |m ξ| ≤ B) (u : L2R) : ‖realFourierMultiplier m u‖ ≤ B * ‖u‖ := by
  by_cases hm : MemLp m ∞ (volume : Measure E)
  · rw [realFourierMultiplier_apply_of_memLp hm]
    set vC := fourierMultiplierCLM ℂ (Complex.ofRealCLM.compLp (hm.toLp m))
      (Complex.ofRealCLM.compLp u)
    have hre_le : ‖Complex.reCLM.compLp vC‖ ≤ ‖vC‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top vC)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [Complex.reCLM.coeFn_compLp vC] with x hx
      rw [hx, Complex.reCLM_apply, Real.norm_eq_abs]; exact Complex.abs_re_le_norm (vC x)
    have hm_norm : ‖Complex.ofRealCLM.compLp (hm.toLp m)‖ ≤ B := by
      rw [Lp.norm_def]; refine ENNReal.toReal_le_of_le_ofReal hB ?_
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (hm.toLp m), hm.coeFn_toLp, hmB]
        with ξ h1 h2 h3
      rw [h1, h2, Complex.ofRealCLM_apply, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal h3
    have hu_norm : ‖Complex.ofRealCLM.compLp u‖ = ‖u‖ := by
      rw [Lp.norm_def, Lp.norm_def]; congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp u] with x hx; simp [hx]
    exact hre_le.trans ((norm_fourierMultiplierCLM_apply_le _ _).trans
      (by rw [hu_norm]; exact mul_le_mul_of_nonneg_right hm_norm (norm_nonneg u)))
  · rw [realFourierMultiplier_of_not_memLp hm, zero_apply, norm_zero]
    exact mul_nonneg hB (norm_nonneg u)

private theorem conj_fourier_ofReal_schwartz (φ : 𝓢(E, ℝ)) (ξ : E) :
    conj (𝓕 (φ.postcompCLM Complex.ofRealCLM : E → ℂ) ξ) =
      𝓕 (φ.postcompCLM Complex.ofRealCLM : E → ℂ) (-ξ) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul, inner_neg_right,
    mul_neg, map_mul, map_neg, map_ofNat, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]; congr 2; ring

/-- For an even essentially bounded real symbol `m` (`∀ ξ, m (-ξ) = m ξ`),
`fourierMultiplierCLM ℂ (ofReal ∘ m) (ofReal ∘ u)` is almost everywhere real-valued, so
complexifying `realFourierMultiplier m u` recovers the complex $L^2$ multiplier. -/
theorem ofReal_compLp_realFourierMultiplier_eq {m : E → ℝ}
    (hm : MemLp m ∞ (volume : Measure E)) (heven : ∀ ξ, m (-ξ) = m ξ) (u : L2R) :
    Complex.ofRealCLM.compLp (realFourierMultiplier m u) =
      fourierMultiplierCLM ℂ (Complex.ofRealCLM.compLp (hm.toLp m))
        (Complex.ofRealCLM.compLp u) := by
  set mC : Lp ℂ ∞ (volume : Measure E) := Complex.ofRealCLM.compLp (hm.toLp m)
  let L_lhs : L2R →L[ℝ] L2C :=
    Complex.ofRealCLM.compLpL 2 (volume : Measure E) ∘L realFourierMultiplier m
  let L_rhs : L2R →L[ℝ] L2C := (fourierMultiplierCLM ℂ mC).restrictScalars ℝ ∘L
    Complex.ofRealCLM.compLpL 2 (volume : Measure E)
  change L_lhs u = L_rhs u
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    u (isClosed_eq L_lhs.continuous L_rhs.continuous) fun φ ↦ ?_
  change Complex.ofRealCLM.compLp (realFourierMultiplier m (φ.toLp 2)) =
    fourierMultiplierCLM ℂ mC (Complex.ofRealCLM.compLp (φ.toLp 2))
  rw [realFourierMultiplier_apply_of_memLp hm]
  set vC : L2C := fourierMultiplierCLM ℂ mC (Complex.ofRealCLM.compLp (φ.toLp 2))
  suffices hv_im : ∀ᵐ x ∂(volume : Measure E), ((vC x).re : ℂ) = vC x by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp vC),
      Complex.reCLM.coeFn_compLp vC, hv_im] with x h1 h2 h3
    rw [h1, h2, Complex.ofRealCLM_apply, Complex.reCLM_apply, h3]
  let φC : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
  have hφC_lp : Complex.ofRealCLM.compLp (φ.toLp 2) = φC.toLp 2 := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (φ.toLp 2), φ.coeFn_toLp 2, φC.coeFn_toLp 2]
      with x h1 h2 h3; simp [h1, h2, h3, φC]
  set h_fun : E → ℂ := fun ξ ↦ (m ξ : ℂ) * (𝓕 φC) ξ
  have hh_int : Integrable h_fun volume :=
    (memLp_one_iff_integrable.mp (hm.ofReal.smul ((𝓕 φC).memLp 1 volume))).congr
      (Eventually.of_forall fun _ ↦ smul_eq_mul _ _)
  set wLp : L2C := (mC • 𝓕 (Complex.ofRealCLM.compLp (φ.toLp 2)) : L2C)
  have hw_ae : wLp =ᵐ[volume] h_fun := by
    dsimp only [wLp]; rw [hφC_lp, SchwartzMap.toLp_fourier_eq]
    filter_upwards [coeFn_lpSMul (r := 2) mC ((𝓕 φC).toLp 2),
      Complex.ofRealCLM.coeFn_compLp (hm.toLp m), hm.coeFn_toLp, (𝓕 φC).coeFn_toLp 2]
      with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply', h2, h3, h4, Complex.ofRealCLM_apply, smul_eq_mul]
  have hv_ae : vC =ᵐ[volume] 𝓕⁻ h_fun := by
    rw [show vC = 𝓕⁻ wLp from fourierMultiplierCLM_apply mC _]
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕⁻ wLp)
      hh_int.continuous_fourierInv.locallyIntegrable fun ψ ↦ ?_
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply wLp hh_int hw_ae ψ
  filter_upwards [hv_ae] with x hx; rw [hx]
  suffices hconj : conj (𝓕⁻ h_fun x) = 𝓕⁻ h_fun x by
    exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj).symm
  have hh_conj (ξ : E) : conj (h_fun ξ) = h_fun (-ξ) := by
    dsimp only [h_fun]
    rw [map_mul, Complex.conj_ofReal, ← heven ξ, SchwartzMap.fourier_coe,
      conj_fourier_ofReal_schwartz]
  rw [Real.fourierInv_eq', ← integral_conj, ← integral_neg_eq_self
    (fun ξ ↦ Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) • h_fun ξ) volume]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, hh_conj ξ, inner_neg_left, mul_neg,
    Complex.ofReal_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul]

/-- On the Fourier side, `realFourierMultiplier m u` for an even essentially bounded real symbol `m`
multiplies `𝓕 (ofReal ∘ u)` pointwise a.e. by `m`. -/
theorem fourier_ofReal_realFourierMultiplier_ae {m : E → ℝ}
    (hm : MemLp m ∞ (volume : Measure E)) (heven : ∀ ξ, m (-ξ) = m ξ) (u : L2R) :
    (𝓕 (Complex.ofRealCLM.compLp (realFourierMultiplier m u)) : L2C) =ᵐ[volume]
      fun ξ ↦ (m ξ : ℂ) • (𝓕 (Complex.ofRealCLM.compLp u) : L2C) ξ := by
  rw [ofReal_compLp_realFourierMultiplier_eq hm heven, fourier_fourierMultiplierCLM]
  filter_upwards [coeFn_lpSMul (r := 2) (Complex.ofRealCLM.compLp (hm.toLp m))
      (𝓕 (Complex.ofRealCLM.compLp u)),
    Complex.ofRealCLM.coeFn_compLp (hm.toLp m), hm.coeFn_toLp] with ξ h1 h2 h3
  simp [h1, h2, h3]
end RealFourierMultiplier
end MeasureTheory.Lp

/-! ### Fractional Sobolev $L^2$-Fourier multiplier bound in exponential-weighted Besov spaces -/
namespace Distribution
section RealFracSobolevMultiplier

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add, Complex.one_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2); rw [mul_div_cancel₀ θ two_ne_zero] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    rw [htrig, sq_abs]; linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma norm_fourier_vanishing_zero_le_rpow {d : ℕ} {φ : 𝓓R[d]} (hφ0 : ∫ x, φ x = 0) :
    ∃ B ≥ 1, ∀ {κ : ℝ}, κ ∈ Set.Icc (0 : ℝ) 1 → ∀ η : E[d],
      ‖𝓕 (fun x : E[d] ↦ (φ x : ℂ)) η‖ ≤ B * (2 * Real.pi * ‖η‖) ^ κ := by
  have hφ_int : Integrable (fun x : E[d] ↦ |φ x|) volume :=
    φ.continuous.abs.integrable_of_hasCompactSupport φ.hasCompactSupport.norm
  have hxφ_int : Integrable (fun x : E[d] ↦ ‖x‖ * |φ x|) volume :=
    (continuous_norm.mul φ.continuous.abs).integrable_of_hasCompactSupport
      φ.hasCompactSupport.norm.mul_left
  set I₀ : ℝ := ∫ x : E[d], |φ x|; set I₁ : ℝ := ∫ x : E[d], ‖x‖ * |φ x|
  set B : ℝ := max 1 (max I₀ I₁)
  refine ⟨B, le_max_left 1 _, fun {κ} hκ η ↦ ?_⟩
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rcases le_or_gt (2 * Real.pi * ‖η‖) 1 with hle | hgt
  · have hlip : ‖𝓕 (fun x : E[d] ↦ (φ x : ℂ)) η‖ ≤ I₁ * (2 * Real.pi * ‖η‖) := by
      have hzero : ∫ x : E[d], (φ x : ℂ) = 0 := by
        rw [integral_complex_ofReal, hφ0, Complex.ofReal_zero]
      have hφC_int : Integrable (fun x : E[d] ↦ (φ x : ℂ)) volume :=
        (Complex.continuous_ofReal.comp φ.continuous).integrable_of_hasCompactSupport
          (φ.hasCompactSupport.comp_left Complex.ofReal_zero)
      have hexp_int : Integrable (fun x : E[d] ↦
          Complex.exp (↑(-2 * Real.pi * inner ℝ x η) * Complex.I) • (φ x : ℂ)) volume :=
        hφ_int.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul
          continuous_const)).aestronglyMeasurable.smul hφC_int.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs])
      rw [Real.fourier_eq', ← sub_zero (∫ x, _), ← hzero, ← integral_sub hexp_int hφC_int]
      refine (norm_integral_le_of_norm_le (hxφ_int.const_mul (2 * Real.pi * ‖η‖))
        (Eventually.of_forall fun x ↦ ?_)).trans_eq (by rw [integral_const_mul, mul_comm])
      rw [smul_eq_mul, show Complex.exp (↑(-2 * Real.pi * inner ℝ x η) * Complex.I) * (φ x : ℂ) -
          (φ x : ℂ) = (Complex.exp (↑(-2 * Real.pi * inner ℝ x η) * Complex.I) - 1) * (φ x : ℂ)
          by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htheta : |-2 * Real.pi * inner ℝ x η| ≤ (2 * Real.pi * ‖η‖) * ‖x‖ := by
        rw [show -2 * Real.pi * inner ℝ x η = -(2 * Real.pi * inner ℝ x η) by ring,
          abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
        exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x η) Real.two_pi_pos.le).trans_eq
          (by ring)
      exact (mul_le_mul_of_nonneg_right (norm_exp_ofReal_mul_I_sub_one_le _) (abs_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right htheta (abs_nonneg _)).trans_eq (by ring))
    have hrpow_ge : 2 * Real.pi * ‖η‖ ≤ (2 * Real.pi * ‖η‖) ^ κ := by
      rcases eq_or_lt_of_le (by positivity : 0 ≤ 2 * Real.pi * ‖η‖) with h0 | hpos
      · rw [← h0]; rcases eq_or_lt_of_le hκ.1 with rfl | hκ_pos
        · simp
        · rw [Real.zero_rpow hκ_pos.ne']
      · exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hpos hle hκ.2)
    exact hlip.trans ((mul_le_mul_of_nonneg_right
      ((le_max_right I₀ I₁).trans (le_max_right 1 _)) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hrpow_ge hB_pos.le))
  · have hl1 : ‖𝓕 (fun x : E[d] ↦ (φ x : ℂ)) η‖ ≤ I₀ := by
      rw [Real.fourier_eq']
      refine norm_integral_le_of_norm_le hφ_int (Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (hl1.trans ((le_max_left I₀ I₁).trans (le_max_right 1 _))).trans
      (le_mul_of_one_le_right hB_pos.le (Real.one_le_rpow hgt.le hκ.1))

private lemma rpow_add_of_nonneg {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ^ a * x ^ b = x ^ (a + b) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · rw [Real.zero_rpow ha_pos.ne', zero_mul, Real.zero_rpow (add_pos ha_pos hb_pos).ne']
  · exact (Real.rpow_add hx_pos a b).symm

private lemma rpow_le_one_add_rpow_of_le {t p s : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) (hps : p ≤ s) :
    t ^ p ≤ 1 + t ^ s := by
  rcases le_or_gt t 1 with hle | hgt
  · linarith [Real.rpow_le_one ht hle hp, Real.rpow_nonneg ht s]
  · linarith [Real.rpow_le_rpow_of_exponent_le hgt.le hps]

private lemma eLpNorm_two_testFunction_conv_eq_fourier {d : ℕ} (ψ : 𝓓R[d])
    (v : Lp ℝ 2 (volume : Measure E[d])) :
    eLpNorm ((ψ : E[d] → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] v) 2 volume =
      eLpNorm (fun ξ : E[d] ↦ (𝓕 (fun y : E[d] ↦ (ψ y : ℂ)) ξ) *
        (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 volume) ξ) 2 volume := by
  let ψC : 𝓢(E[d], ℂ) := (ψ.hasCompactSupport.toSchwartzMap ψ.contDiff).postcompCLM
    Complex.ofRealCLM
  set σ : 𝓢(E[d], ℂ) := 𝓕 ψC; set vC : Lp ℂ 2 (volume : Measure E[d]) := Complex.ofRealCLM.compLp v
  have hconv_ae : Lp.fourierMultiplierCLM ℂ (σ.toLp ∞ volume) vC =ᵐ[volume]
      fun x ↦ (((ψ : E[d] → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] v) x : ℂ) := by
    filter_upwards [SchwartzMap.coeFn_fourierMultiplierCLM_toLp σ vC] with x hx
    rw [hx, FourierTransform.fourierInv_fourier_eq ψC, convolution_mul_swap]
    have hint_eq : (fun y : E[d] ↦ ψC (x - y) • vC y) =ᵐ[volume]
        fun y ↦ ((ψ (x - y) * v y : ℝ) : ℂ) := by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp v] with y hy; simp [ψC, vC, hy]
    rw [integral_congr_ae hint_eq, integral_complex_ofReal]
  have hnorm_lhs : eLpNorm ((ψ : E[d] → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] v) 2 volume =
      eLpNorm (Lp.fourierMultiplierCLM ℂ (σ.toLp ∞ volume) vC) 2 volume := by
    refine eLpNorm_congr_norm_ae (ψ.continuous.aestronglyMeasurable.convolution
      (ContinuousLinearMap.mul ℝ ℝ) (Lp.aestronglyMeasurable v)) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hconv_ae] with x hx; rw [hx, Complex.norm_real]
  set Mv : Lp ℂ 2 (volume : Measure E[d]) := Lp.fourierMultiplierCLM ℂ (σ.toLp ∞ volume) vC
  set FMv : Lp ℂ 2 (volume : Measure E[d]) := 𝓕 Mv
  have hiso : eLpNorm Mv 2 volume = eLpNorm FMv 2 volume := by
    have h := congrArg ENNReal.ofReal (Lp.norm_fourier_eq Mv).symm
    rwa [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top Mv),
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top FMv)] at h
  rw [hnorm_lhs, hiso, show FMv = (σ.toLp ∞ volume • 𝓕 vC : Lp ℂ 2 (volume : Measure E[d])) from
    Lp.fourier_fourierMultiplierCLM (σ.toLp ∞ volume) vC]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (σ.toLp ∞ volume) (𝓕 vC), σ.coeFn_toLp ∞ volume]
    with ξ h1 h2; rw [h1, Pi.smul_apply', h2, smul_eq_mul]; congr 1

private lemma exists_norm_fourier_rychkovBlock_mul_symbol_le (d : ℕ) :
    ∃ B > 0, ∀ {κ r s A : ℝ}, κ ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ r → r + κ ≤ s → 0 ≤ A →
      ∀ {m : E[d] → ℝ}, (∀ ξ, |m ξ| ≤ A * (2 * Real.pi * ‖ξ‖) ^ r) → ∀ (j : ℕ) (ξ : E[d]),
        (2 : ℝ) ^ ((j : ℝ) * κ) *
          ‖𝓕 (fun y : E[d] ↦ (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) j y :
            ℂ)) ξ‖ * |m ξ| ≤ B * A * (1 + (2 * Real.pi * ‖ξ‖) ^ s) := by
  set φ₀ := TestFunction.stdRychkovKernel d; set φ := TestFunction.rychkovDiff φ₀
  obtain ⟨B_φ, hBφ_ge1, hBφ⟩ := norm_fourier_vanishing_zero_le_rpow
    (TestFunction.integral_eq_zero_of_hasVanishingMoments
      (TestFunction.isRychkovKernel_iff.mp (TestFunction.isRychkovKernel_stdRychkovKernel d)).2)
  have hφ₀_int : Integrable (fun x : E[d] ↦ |φ₀ x|) volume :=
    φ₀.continuous.abs.integrable_of_hasCompactSupport φ₀.hasCompactSupport.norm
  set I_φ₀ : ℝ := ∫ x : E[d], |φ₀ x|; set B : ℝ := max I_φ₀ B_φ
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (hBφ_ge1.trans (le_max_right _ _))
  refine ⟨B, hB_pos, fun {κ r s A} hκ hr hrs hA {m} hm_pow j ξ ↦ ?_⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [TestFunction.rychkovBlock_zero, CharP.cast_eq_zero, zero_mul, Real.rpow_zero,
      one_mul]
    have hF0 : ‖𝓕 (fun y : E[d] ↦ (φ₀ y : ℂ)) ξ‖ ≤ B := by
      refine (?_ : _ ≤ I_φ₀).trans (le_max_left I_φ₀ B_φ); rw [Real.fourier_eq']
      refine norm_integral_le_of_norm_le hφ₀_int (Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hF0 (hm_pow ξ) (abs_nonneg _) hB_pos.le).trans
      ((by ring : B * (A * (2 * Real.pi * ‖ξ‖) ^ r) = B * A * (2 * Real.pi * ‖ξ‖) ^ r).trans_le
        (mul_le_mul_of_nonneg_left (rpow_le_one_add_rpow_of_le (by positivity) hr
          ((le_add_of_nonneg_right hκ.1).trans hrs)) (mul_nonneg hB_pos.le hA)))
  · have hψj : TestFunction.rychkovBlock φ₀ j = TestFunction.dyadicRescale j φ := by
      simp [TestFunction.rychkovBlock_def, hj0, φ]
    have hF_resc : 𝓕 (fun y : E[d] ↦ (TestFunction.rychkovBlock φ₀ j y : ℂ)) ξ =
        𝓕 (fun y : E[d] ↦ (φ y : ℂ)) (((2 : ℝ) ^ j)⁻¹ • ξ) := by
      rw [hψj]
      have hcoe : (fun y : E[d] ↦ (TestFunction.dyadicRescale j φ y : ℂ)) =
          ((2 : ℝ) ^ (d * j)) • fun y : E[d] ↦ (φ ((2 : ℝ) ^ j • y) : ℂ) := by
        ext y; simp [TestFunction.dyadicRescale_apply, Complex.real_smul]
      have hsmul_f (a : ℝ) (h : E[d] → ℂ) (ζ : E[d]) : 𝓕 (a • h) ζ = a • 𝓕 h ζ := by
        rw [Real.fourier_eq', Real.fourier_eq', ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          simp only [Pi.smul_apply]; rw [smul_comm])
      rw [hcoe, hsmul_f, TauCeti.fourier_comp_smul (fun y : E[d] ↦ (φ y : ℂ)) ((2 : ℝ) ^ j) ξ,
        finrank_euclideanSpace_fin, abs_of_pos (by positivity), ← pow_mul, mul_comm j d,
        smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [hF_resc]
    have hFj_le : (2 : ℝ) ^ ((j : ℝ) * κ) *
        ‖𝓕 (fun y : E[d] ↦ (φ y : ℂ)) (((2 : ℝ) ^ j)⁻¹ • ξ)‖ ≤ B * (2 * Real.pi * ‖ξ‖) ^ κ := by
      have h1 := hBφ hκ (((2 : ℝ) ^ j)⁻¹ • ξ)
      have hpow_inv : (((2 : ℝ) ^ j)⁻¹) ^ κ = (2 : ℝ) ^ (-((j : ℝ) * κ)) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        show 2 * Real.pi * (((2 : ℝ) ^ j)⁻¹ * ‖ξ‖) = ((2 : ℝ) ^ j)⁻¹ * (2 * Real.pi * ‖ξ‖) by ring,
        Real.mul_rpow (by positivity) (by positivity), hpow_inv] at h1
      have hcancel : (2 : ℝ) ^ ((j : ℝ) * κ) * (2 : ℝ) ^ (-((j : ℝ) * κ)) = 1 := by
        rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
        ((by ring : (2 : ℝ) ^ ((j : ℝ) * κ) *
            (B_φ * ((2 : ℝ) ^ (-((j : ℝ) * κ)) * (2 * Real.pi * ‖ξ‖) ^ κ)) =
          B_φ * ((2 : ℝ) ^ ((j : ℝ) * κ) * (2 : ℝ) ^ (-((j : ℝ) * κ))) *
            (2 * Real.pi * ‖ξ‖) ^ κ).trans_le
          (by
            rw [hcancel, mul_one]
            exact mul_le_mul_of_nonneg_right (show B_φ ≤ B from le_max_right I_φ₀ B_φ)
              (by positivity)))
    refine (mul_le_mul hFj_le (hm_pow ξ) (abs_nonneg _) (by positivity)).trans ?_
    rw [show (B * (2 * Real.pi * ‖ξ‖) ^ κ) * (A * (2 * Real.pi * ‖ξ‖) ^ r) =
        B * A * ((2 * Real.pi * ‖ξ‖) ^ r * (2 * Real.pi * ‖ξ‖) ^ κ) by ring,
      rpow_add_of_nonneg (by positivity) hr hκ.1]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_one_add_rpow_of_le (by positivity) (add_nonneg hr hκ.1) hrs)
      (mul_nonneg hB_pos.le hA)

/-- **Fractional Sobolev $L^2$-Fourier multiplier bound in exponential-weighted Besov spaces.**
For every dimension `d : ℕ`, there exists a constant `C > 0` depending only on `d` such that for
all `κ ∈ [0, 1]`, `r ≥ 0`, `s ≥ r + κ`, `μ ≥ 0`, `A ≥ 0`, every bounded even measurable symbol
`m : EuclideanSpace ℝ (Fin d) → ℝ` satisfying `∀ ξ, |m ξ| ≤ A * (2 * π * ‖ξ‖) ^ r`, and every
`u : PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin d)) s`, the regular distribution induced by
`Lp.realFourierMultiplier m u.toLp` satisfies
`weightedBesovENorm (stdRychkovKernel d) (expWeight μ) κ 2 ∞ (ofFun ⊤ (T_m u) volume ⊤) ≤
  ENNReal.ofReal (C * A) * ENNReal.ofReal ‖u‖`. -/
theorem exists_weightedBesovENorm_expWeight_realFourierMultiplier_le (d : ℕ) :
    ∃ C > 0, ∀ {κ r s μ A : ℝ}, κ ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ r → r + κ ≤ s → 0 ≤ μ → 0 ≤ A →
      ∀ {m : E[d] → ℝ}, AEStronglyMeasurable m volume →
      (∃ M, ∀ ξ, |m ξ| ≤ M) → (∀ ξ, m (-ξ) = m ξ) →
      (∀ ξ, |m ξ| ≤ A * (2 * Real.pi * ‖ξ‖) ^ r) →
      ∀ u : PaperLib.RealFracSobolev E[d] s,
        weightedBesovENorm (TestFunction.stdRychkovKernel d) (expWeight μ) κ 2 ∞
          (ofFun (⊤ : Opens E[d]) (Lp.realFourierMultiplier m u.toLp) volume ⊤) ≤
          ENNReal.ofReal (C * A) * ENNReal.ofReal ‖u‖ := by
  obtain ⟨B, hB_pos, hB⟩ := exists_norm_fourier_rychkovBlock_mul_symbol_le d
  refine ⟨2 * B, by positivity,
    fun {κ r s μ A} hκ hr hrs hμ hA {m} hm_meas ⟨M_bdd, hm_bdd⟩ heven hm_pow u ↦ ?_⟩
  have hs0 : 0 ≤ s := (add_nonneg hr hκ.1).trans hrs
  have hm_top : MemLp m ∞ volume := memLp_top_of_bound hm_meas M_bdd
    (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hm_bdd ξ)
  set v : Lp ℝ 2 (volume : Measure E[d]) := Lp.realFourierMultiplier m u.toLp
  rw [weightedBesovENorm_top]; refine iSup_le fun j ↦ ?_
  rw [weightedBesovTerm_def, testConv_ofFun _ ((Lp.memLp v).locallyIntegrable one_le_two)]
  set ψj := TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) j
  have hψj_cont : Continuous fun ξ : E[d] ↦ 𝓕 (fun y : E[d] ↦ (ψj y : ℂ)) ξ :=
    ((Complex.continuous_ofReal.comp ψj.continuous).integrable_of_hasCompactSupport
      (ψj.hasCompactSupport.comp_left Complex.ofReal_zero)).continuous_fourier
  have hraw : eLpNorm (fun ξ : E[d] ↦ (𝓕 (fun y : E[d] ↦ (ψj y : ℂ)) ξ) *
        (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 volume) ξ) 2 volume ≤
      ENNReal.ofReal (((2 : ℝ) ^ ((j : ℝ) * κ))⁻¹ * (B * A)) *
        eLpNorm (fun ξ : E[d] ↦ ‖u.fourierLp ξ‖ + ‖u.weightedFourier ξ‖) 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hψj_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_ 2
    filter_upwards [Lp.fourier_ofReal_realFourierMultiplier_ae hm_top heven u.toLp,
      u.weightedFourier_ae hs0] with ξ hfv hwf
    dsimp only [Pi.mul_apply, v]
    rw [hfv, ← u.fourierLp_def, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      hwf, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpos_2j : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * κ) := by positivity
    rw [mul_assoc ((2 : ℝ) ^ ((j : ℝ) * κ))⁻¹, ← div_eq_inv_mul, le_div_iff₀' hpos_2j]
    exact (by ring : (2 : ℝ) ^ ((j : ℝ) * κ) *
        (‖𝓕 (fun y : E[d] ↦ (ψj y : ℂ)) ξ‖ * (|m ξ| * ‖u.fourierLp ξ‖)) =
      ((2 : ℝ) ^ ((j : ℝ) * κ) * ‖𝓕 (fun y : E[d] ↦ (ψj y : ℂ)) ξ‖ * |m ξ|) *
        ‖u.fourierLp ξ‖).trans_le ((mul_le_mul_of_nonneg_right (hB hκ hr hrs hA hm_pow j ξ)
          (norm_nonneg _)).trans_eq (by ring))
  have hsum_norm : eLpNorm (fun ξ : E[d] ↦ ‖u.fourierLp ξ‖ + ‖u.weightedFourier ξ‖) 2 volume ≤
      ENNReal.ofReal (2 * ‖u‖) := by
    refine (eLpNorm_add_le (f := fun ξ ↦ ‖u.fourierLp ξ‖) (g := fun ξ ↦ ‖u.weightedFourier ξ‖)
      one_le_two).trans ?_
    have hf_eq : eLpNorm (u.fourierLp : E[d] → ℂ) 2 volume = ENNReal.ofReal ‖u.fourierLp‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    have hw_eq : eLpNorm (u.weightedFourier : E[d] → ℂ) 2 volume =
        ENNReal.ofReal ‖u.weightedFourier‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [eLpNorm_norm (u.fourierLp : E[d] → ℂ) (Lp.aestronglyMeasurable u.fourierLp),
      eLpNorm_norm (u.weightedFourier : E[d] → ℂ) (Lp.aestronglyMeasurable u.weightedFourier),
      hf_eq, hw_eq]
    refine (add_le_add (ENNReal.ofReal_le_ofReal (u.norm_fourierLp.trans_le u.norm_toLp_le))
      (ENNReal.ofReal_le_ofReal u.norm_weightedFourier_le)).trans_eq ?_
    rw [← ENNReal.ofReal_add (norm_nonneg u) (norm_nonneg u), two_mul]
  calc ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * κ)) *
        eLpNorm ((ψj : E[d] → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] v) 2
          (weightedVolume (expWeight μ))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * κ)) *
          eLpNorm ((ψj : E[d] → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] v) 2 volume := by
        gcongr _ * ?_; exact eLpNorm_expWeight_le_volume hμ _
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * κ)) *
          eLpNorm (fun ξ : E[d] ↦ (𝓕 (fun y : E[d] ↦ (ψj y : ℂ)) ξ) *
            (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 volume) ξ) 2 volume := by
        rw [eLpNorm_two_testFunction_conv_eq_fourier ψj v]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * κ)) *
          (ENNReal.ofReal (((2 : ℝ) ^ ((j : ℝ) * κ))⁻¹ * (B * A)) *
            eLpNorm (fun ξ : E[d] ↦ ‖u.fourierLp ξ‖ + ‖u.weightedFourier ξ‖) 2 volume) := by gcongr
    _ = ENNReal.ofReal (B * A) *
          eLpNorm (fun ξ : E[d] ↦ ‖u.fourierLp ξ‖ + ‖u.weightedFourier ξ‖) 2 volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ ENNReal.ofReal (B * A) * ENNReal.ofReal (2 * ‖u‖) := by gcongr
    _ = ENNReal.ofReal (2 * B * A) * ENNReal.ofReal ‖u‖ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hB_pos.le hA), ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- Under the hypotheses of `exists_weightedBesovENorm_expWeight_realFourierMultiplier_le`,
the regular distribution induced by `Lp.realFourierMultiplier m u.toLp` belongs to
`MemWeightedBesov (stdRychkovKernel d) (expWeight μ) κ 2 ∞`. -/
theorem memWeightedBesov_expWeight_realFourierMultiplier {d : ℕ} {κ r s μ A : ℝ}
    (hκ : κ ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hrs : r + κ ≤ s) (hμ : 0 ≤ μ) (hA : 0 ≤ A)
    {m : E[d] → ℝ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_bdd : ∃ M, ∀ ξ, |m ξ| ≤ M) (heven : ∀ ξ, m (-ξ) = m ξ)
    (hm_pow : ∀ ξ, |m ξ| ≤ A * (2 * Real.pi * ‖ξ‖) ^ r) (u : PaperLib.RealFracSobolev E[d] s) :
    MemWeightedBesov (TestFunction.stdRychkovKernel d) (expWeight μ) κ 2 ∞
      (ofFun (⊤ : Opens E[d]) (Lp.realFourierMultiplier m u.toLp) volume ⊤) := by
  obtain ⟨C, -, hC⟩ := exists_weightedBesovENorm_expWeight_realFourierMultiplier_le d
  rw [memWeightedBesov_iff]
  exact (hC hκ hr hrs hμ hA hm_meas hm_bdd heven hm_pow u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
end RealFracSobolevMultiplier
end Distribution
end
