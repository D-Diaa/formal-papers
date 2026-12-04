/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.HeatFlow
public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Convolution Monotonicity of Differential Entropy, Cauchy Entropy Laws, and Stam Defect

This module establishes convolution monotonicity of Shannon differential entropy and entropy power
on finite-dimensional real inner product spaces `E`, closed-form differential entropy and
convolution closure for one-dimensional Cauchy densities, and dilation invariance and Gaussian
sharpness of the affine-invariant Stam defect, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `InformationTheory.cauchyPDF`: one-dimensional Cauchy probability density on `ℝ` with location
  `x₀` and scale `γ > 0` (guarded to `0` for `γ ≤ 0`).
- `InformationTheory.normalizedEntropyPower`: normalized Shannon entropy power
  `N(f) / (2 * π * e)`, calibrated to equal `σ` on `isotropicGaussianPDF σ`.
- `InformationTheory.stamDefect`: dimensionless affine-invariant Stam defect
  `(finrank ℝ E)⁻¹ * N_norm(f) * I(f)` (guarded to `0` when `finrank ℝ E = 0`).

## Main results

- `InformationTheory.shannonDiffEntropy_le_densityConv`: convolution monotonicity
  `shannonDiffEntropy f ≤ shannonDiffEntropy (densityConv f g)` for Euclidean probability densities
  `f, g : E → ℝ` with integrable `f * log f` and `(f ⋆ g) * log (f ⋆ g)`.
- `InformationTheory.shannonEntropyPower_le_densityConv`: convolution monotonicity of Shannon
  entropy power `shannonEntropyPower f ≤ shannonEntropyPower (densityConv f g)` when
  `0 < Module.finrank ℝ E`.
- `InformationTheory.isProbabilityDensity_cauchyPDF`,
  `InformationTheory.integrable_cauchyPDF_mul_log`,
  `InformationTheory.shannonDiffEntropy_cauchyPDF`,
  `InformationTheory.densityConv_cauchyPDF`: unit-mass, `f * log f` integrability, closed-form
  differential entropy `log (4 * π * γ)`, and additive scale closure under convolution for
  one-dimensional Cauchy densities.
- `InformationTheory.stamDefect_dilateDensity`,
  `InformationTheory.stamDefect_isotropicGaussianPDF`,
  `InformationTheory.one_le_stamDefect_real`, `InformationTheory.one_le_stamDefect_fin1`:
  dilation invariance, unit value on isotropic Gaussians, and one-dimensional Stam lower bound.

## References

- A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and Shannon*,
  Information and Control 2 (1959), 101–112. DOI: `10.1016/s0019-9958(59)90348-1`.
- N. M. Blachman, *The convolution inequality for entropy powers*, IEEE Transactions on Information
  Theory 11 (1965), no. 2, 267–271. DOI: `10.1109/tit.1965.1053768`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006. DOI: `10.1002/047174882x`, ISBN: `978-0-471-24195-9`.

## Tags

differential entropy, entropy power, convolution monotonicity, Cauchy distribution, Stam defect
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace InformationTheory

/-! ### Convolution Monotonicity of Differential Entropy -/

section ConvolutionMonotonicity

private lemma integral_mul_log_ge_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {φ : Ω → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ μ) (hφ_log : Integrable (fun y ↦ φ y * Real.log (φ y)) μ) :
    (∫ y, φ y ∂μ) * Real.log (∫ y, φ y ∂μ) ≤ ∫ y, φ y * Real.log (φ y) ∂μ := by
  set a : ℝ := ∫ y, φ y ∂μ
  have ha_nn : 0 ≤ a := integral_nonneg hφ_nn
  rcases ha_nn.eq_or_lt with ha0 | ha_pos
  · have hφ_ae : φ =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hφ_nn) hφ_int).mp ha0.symm
    have hlog_ae : (fun y ↦ φ y * Real.log (φ y)) =ᵐ[μ] 0 :=
      hφ_ae.mono fun y hy ↦ by simp [hy]
    rw [← ha0, zero_mul, integral_congr_ae hlog_ae]
    simp only [Pi.zero_apply, integral_zero, le_rfl]
  · have hpt : ∀ y, (φ y - a) * (Real.log a + 1) ≤ φ y * Real.log (φ y) - a * Real.log a :=
      fun y ↦ Real.mul_log_sub_mul_log_ge ha_pos (hφ_nn y)
    have hint := integral_mono ((hφ_int.sub (integrable_const a)).mul_const (Real.log a + 1))
      (hφ_log.sub (integrable_const (a * Real.log a))) hpt
    simp only [Pi.sub_apply] at hint
    rw [integral_mul_const, integral_sub hφ_int (integrable_const a), integral_const, probReal_univ,
      one_smul, sub_self, zero_mul, integral_sub hφ_log (integrable_const (a * Real.log a)),
      integral_const, probReal_univ, one_smul] at hint
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private noncomputable def subSndEquiv : E × E ≃ᵐ E × E where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := Prod.ext (sub_add_cancel p.1 p.2) rfl
  right_inv p := Prod.ext (add_sub_cancel_right p.1 p.2) rfl
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

private lemma exists_measurable_nonneg_ae_eq {g : E → ℝ} (hg : IsProbabilityDensity g) :
    ∃ g' : E → ℝ, Measurable g' ∧ (∀ z, 0 ≤ g' z) ∧ g =ᵐ[volume] g' := by
  refine ⟨fun z ↦ max (hg.integrable.aestronglyMeasurable.mk g z) 0,
    hg.integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const,
    fun _ ↦ le_max_right _ _, ?_⟩
  exact hg.integrable.aestronglyMeasurable.ae_eq_mk.mono fun z hz ↦ by
    dsimp only; rw [← hz, max_eq_left (hg.nonneg z)]

private lemma densityConv_eq_integral_withDensity {f g : E → ℝ}
    (hg : IsProbabilityDensity g) (x : E) :
    densityConv f g x =
      ∫ y, f (x - y) ∂(volume.withDensity fun z ↦ ENNReal.ofReal (g z)) := by
  obtain ⟨g', hg'_m, hg'_nn, hg_ae⟩ := exists_measurable_nonneg_ae_eq hg
  have hg'_ofReal_m : Measurable fun z ↦ ENNReal.ofReal (g' z) :=
    ENNReal.measurable_ofReal.comp hg'_m
  have hμg : (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) =
      volume.withDensity fun z ↦ ENNReal.ofReal (g' z) :=
    withDensity_congr_ae (hg_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  rw [hμg, integral_withDensity_eq_integral_toReal_smul hg'_ofReal_m
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    densityConv_apply, ← integral_sub_left_eq_self (fun y ↦ f y * g (x - y)) volume x]
  refine integral_congr_ae (hg_ae.mono fun y hy ↦ ?_)
  simp only [sub_sub_cancel, smul_eq_mul, ENNReal.toReal_ofReal (hg'_nn y), hy, mul_comm]

private lemma ae_integrable_and_integral_mul_log_withDensity {f g : E → ℝ}
    (hf : IsProbabilityDensity f) (hg : IsProbabilityDensity g)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    (∀ᵐ x ∂volume,
      Integrable (fun y ↦ f (x - y)) (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) ∧
      Integrable (fun y ↦ f (x - y) * Real.log (f (x - y)))
        (volume.withDensity fun z ↦ ENNReal.ofReal (g z))) ∧
    Integrable (fun x ↦ ∫ y, f (x - y) * Real.log (f (x - y))
      ∂(volume.withDensity fun z ↦ ENNReal.ofReal (g z))) volume ∧
    (∫ x, ∫ y, f (x - y) * Real.log (f (x - y))
      ∂(volume.withDensity fun z ↦ ENNReal.ofReal (g z))) =
      ∫ x, f x * Real.log (f x) := by
  -- Step 1: replace `g` by an a.e. equal measurable nonnegative representative `g'`.
  obtain ⟨g', hg'_m, hg'_nn, hg_ae⟩ := exists_measurable_nonneg_ae_eq hg
  have hg'_ofReal_m : Measurable fun z ↦ ENNReal.ofReal (g' z) :=
    ENNReal.measurable_ofReal.comp hg'_m
  have hg'_int : Integrable g' volume := hg.integrable.congr hg_ae
  have hμg : (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) =
      volume.withDensity fun z ↦ ENNReal.ofReal (g' z) :=
    withDensity_congr_ae (hg_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  -- Step 2: establish joint product integrability via the volume-preserving shear `(x - y, y)`.
  have hmp : MeasurePreserving (subSndEquiv (E := E))
      (volume.prod volume) (volume.prod volume) := by
    change MeasurePreserving (fun p : E × E ↦ (p.1 - p.2, p.2)) _ _
    exact measurePreserving_sub_prod (volume : Measure E) (volume : Measure E)
  have hemb := (subSndEquiv (E := E)).measurableEmbedding
  have hcoe (p : E × E) : subSndEquiv (E := E) p = (p.1 - p.2, p.2) := rfl
  have hprod1 : Integrable (fun p : E × E ↦ g' p.2 * f (p.1 - p.2)) (volume.prod volume) := by
    refine ((hmp.integrable_comp_emb hemb).mpr (hf.integrable.mul_prod hg'_int)).congr
      (ae_of_all _ fun p ↦ ?_)
    simp only [Function.comp_apply, hcoe, mul_comm]
  have hprod2 : Integrable (fun p : E × E ↦ g' p.2 * (f (p.1 - p.2) * Real.log (f (p.1 - p.2))))
      (volume.prod volume) := by
    refine ((hmp.integrable_comp_emb hemb).mpr (hf_log.mul_prod hg'_int)).congr
      (ae_of_all _ fun p ↦ ?_)
    simp only [Function.comp_apply, hcoe, mul_comm]
  -- Step 3: bridge `withDensity` integrability and integrals to `g' * (·)` and apply Fubini.
  have hiff_int (ψ : E → ℝ) (x : E) :
      Integrable (fun y ↦ ψ (x - y)) (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) ↔
        Integrable (fun y ↦ g' y * ψ (x - y)) volume := by
    rw [hμg, integrable_withDensity_iff_integrable_smul' hg'_ofReal_m
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integrable_congr (ae_of_all _ fun y ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hg'_nn y)]
  have heq_int (x : E) :
      (∫ y, f (x - y) * Real.log (f (x - y))
        ∂(volume.withDensity fun z ↦ ENNReal.ofReal (g z))) =
      ∫ y, g' y * (f (x - y) * Real.log (f (x - y))) := by
    rw [hμg, integral_withDensity_eq_integral_toReal_smul hg'_ofReal_m
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hg'_nn y)]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hprod1.prod_right_ae, hprod2.prod_right_ae] with x hx1 hx2
    exact ⟨(hiff_int f x).mpr hx1, (hiff_int (fun z ↦ f z * Real.log (f z)) x).mpr hx2⟩
  · simp_rw [heq_int]
    exact hprod2.integral_prod_left
  · simp_rw [heq_int]
    rw [← integral_prod _ hprod2,
      show (fun p : E × E ↦ g' p.2 * (f (p.1 - p.2) * Real.log (f (p.1 - p.2)))) =
        fun p : E × E ↦ (f (subSndEquiv p).1 * Real.log (f (subSndEquiv p).1)) *
          g' (subSndEquiv p).2 from funext fun p ↦ by simp only [hcoe, mul_comm],
      hmp.integral_comp hemb (fun q : E × E ↦ (f q.1 * Real.log (f q.1)) * g' q.2),
      integral_prod_mul (fun x ↦ f x * Real.log (f x)) g',
      ← integral_congr_ae hg_ae, hg.integral_eq_one, mul_one]

/-- **Convolution monotonicity of Shannon differential entropy**: for Lebesgue probability
densities `f, g : E → ℝ` on a finite-dimensional real inner product space `E` such that both
`f * log f` and `(f ⋆ g) * log (f ⋆ g)` are Lebesgue-integrable,
`shannonDiffEntropy f ≤ shannonDiffEntropy (densityConv f g)`. -/
theorem shannonDiffEntropy_le_densityConv {f g : E → ℝ}
    (hf : IsProbabilityDensity f) (hg : IsProbabilityDensity g)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hfg_log : Integrable (fun x ↦ densityConv f g x * Real.log (densityConv f g x)) volume) :
    shannonDiffEntropy f ≤ shannonDiffEntropy (densityConv f g) := by
  let _ : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) :=
    hg.isProbabilityMeasure_withDensity
  obtain ⟨hae_int, hint_outer, hval_outer⟩ :=
    ae_integrable_and_integral_mul_log_withDensity hf hg hf_log
  have hpt_ae :
      (fun x ↦ densityConv f g x * Real.log (densityConv f g x)) ≤ᵐ[volume]
        fun x ↦ ∫ y, f (x - y) * Real.log (f (x - y))
          ∂(volume.withDensity fun z ↦ ENNReal.ofReal (g z)) := by
    filter_upwards [hae_int] with x ⟨hx1, hx2⟩
    rw [densityConv_eq_integral_withDensity (f := f) hg x]
    exact integral_mul_log_ge_of_isProbabilityMeasure
      (volume.withDensity fun z ↦ ENNReal.ofReal (g z))
      (fun y ↦ hf.nonneg (x - y)) hx1 hx2
  have hmono := integral_mono_ae hfg_log hint_outer hpt_ae
  rw [hval_outer] at hmono
  rw [shannonDiffEntropy_def, shannonDiffEntropy_def]
  linarith

/-- **Convolution monotonicity of Shannon entropy power**: when `0 < Module.finrank ℝ E`,
`shannonEntropyPower f ≤ shannonEntropyPower (densityConv f g)`. -/
theorem shannonEntropyPower_le_densityConv (hdim : 0 < Module.finrank ℝ E) {f g : E → ℝ}
    (hf : IsProbabilityDensity f) (hg : IsProbabilityDensity g)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hfg_log : Integrable (fun x ↦ densityConv f g x * Real.log (densityConv f g x)) volume) :
    shannonEntropyPower f ≤ shannonEntropyPower (densityConv f g) := by
  rw [shannonEntropyPower_of_finrank_pos hdim, shannonEntropyPower_of_finrank_pos hdim]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (shannonDiffEntropy_le_densityConv hf hg hf_log hfg_log) (by positivity))

end ConvolutionMonotonicity

/-! ### One-Dimensional Cauchy Density, Entropy, and Convolution Closure -/

section CauchyDensity

/-- One-dimensional Cauchy probability density `(π * γ * (1 + ((x - x₀) / γ)^2))⁻¹` for `γ > 0`,
guarded to `0` for `γ ≤ 0`. -/
@[expose] def cauchyPDF (x₀ γ : ℝ) (x : ℝ) : ℝ :=
  if γ ≤ 0 then 0 else (Real.pi * γ * (1 + ((x - x₀) / γ) ^ 2))⁻¹

/-- Definitional unfolding of `cauchyPDF`. -/
theorem cauchyPDF_def (x₀ γ x : ℝ) :
    cauchyPDF x₀ γ x = if γ ≤ 0 then 0 else (Real.pi * γ * (1 + ((x - x₀) / γ) ^ 2))⁻¹ := rfl

/-- Evaluation of `cauchyPDF`. -/
@[simp, grind =] theorem cauchyPDF_apply (x₀ γ x : ℝ) :
    cauchyPDF x₀ γ x = if γ ≤ 0 then 0 else (Real.pi * γ * (1 + ((x - x₀) / γ) ^ 2))⁻¹ := rfl

/-- Closed-form formula for `cauchyPDF` when `0 < γ`. -/
theorem cauchyPDF_of_pos {x₀ γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    cauchyPDF x₀ γ x = (Real.pi * γ * (1 + ((x - x₀) / γ) ^ 2))⁻¹ :=
  ite_eq_right_iff.mpr fun h ↦ absurd hγ (not_lt.mpr h)

/-- `cauchyPDF` vanishes identically when `γ ≤ 0`. -/
theorem cauchyPDF_of_nonpos {x₀ γ : ℝ} (hγ : γ ≤ 0) (x : ℝ) :
    cauchyPDF x₀ γ x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hγ h

/-- `cauchyPDF` is everywhere nonnegative. -/
theorem cauchyPDF_nonneg (x₀ γ x : ℝ) : 0 ≤ cauchyPDF x₀ γ x := by
  rw [cauchyPDF_def]
  split_ifs with h
  · exact le_rfl
  · have hγ : 0 < γ := lt_of_not_ge h
    positivity

/-- `cauchyPDF` is strictly positive whenever `0 < γ`. -/
theorem cauchyPDF_pos {x₀ γ : ℝ} (hγ : 0 < γ) (x : ℝ) : 0 < cauchyPDF x₀ γ x := by
  rw [cauchyPDF_of_pos hγ]; positivity

/-- Bridge from `InformationTheory.cauchyPDF` (`γ > 0`) to Mathlib's
`ProbabilityTheory.cauchyPDFReal`. -/
theorem cauchyPDF_eq_probabilityTheory {x₀ γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    cauchyPDF x₀ γ x = ProbabilityTheory.cauchyPDFReal x₀ γ.toNNReal x := by
  rw [cauchyPDF_of_pos hγ, ProbabilityTheory.cauchyPDFReal_def']
  simp [Real.coe_toNNReal γ hγ.le]
  ring

/-- For every `x₀ : ℝ` and `γ > 0`, `cauchyPDF x₀ γ` is a Lebesgue probability density on `ℝ`. -/
theorem isProbabilityDensity_cauchyPDF {x₀ γ : ℝ} (hγ : 0 < γ) :
    IsProbabilityDensity (cauchyPDF x₀ γ) := by
  refine ⟨cauchyPDF_nonneg x₀ γ, ?_, ?_⟩
  · exact (ProbabilityTheory.integrable_cauchyPDFReal x₀ (γ := γ.toNNReal)).congr
      (ae_of_all _ fun x ↦ (cauchyPDF_eq_probabilityTheory hγ x).symm)
  · rw [integral_congr_ae (ae_of_all _ fun x ↦ cauchyPDF_eq_probabilityTheory hγ x)]
    exact ProbabilityTheory.integral_cauchyPDFReal_eq_one x₀ (Real.toNNReal_pos.mpr hγ).ne'

/-- Non-tautology witness: for `γ ≤ 0`, `cauchyPDF x₀ γ` is not a probability density. -/
theorem not_isProbabilityDensity_cauchyPDF_nonpos {x₀ γ : ℝ} (hγ : γ ≤ 0) :
    ¬ IsProbabilityDensity (cauchyPDF x₀ γ) := fun h ↦ by
  have h1 := h.integral_eq_one
  simp_rw [cauchyPDF_of_nonpos hγ] at h1
  simp at h1

private lemma continuous_log_one_add_sq_div :
    Continuous (fun u : ℝ ↦ Real.log (1 + u ^ 2) / (1 + u ^ 2)) := by
  have hpos : ∀ u : ℝ, 0 < 1 + u ^ 2 := fun u ↦ by positivity
  exact ((continuous_const.add (continuous_pow 2)).log fun u ↦ (hpos u).ne').div
    (continuous_const.add (continuous_pow 2)) fun u ↦ (hpos u).ne'

private lemma integrable_log_one_add_sq_div :
    Integrable (fun u : ℝ ↦ Real.log (1 + u ^ 2) / (1 + u ^ 2)) volume := by
  have hdim : (Module.finrank ℝ ℝ : ℝ) < 3 / 2 := by simp; norm_num
  have hdom : Integrable (fun u : ℝ ↦ 4 * (1 + ‖u‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) volume :=
    (integrable_rpow_neg_one_add_norm_sq hdim).const_mul 4
  refine hdom.mono' continuous_log_one_add_sq_div.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  have h1 : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hlog_nn : 0 ≤ Real.log (1 + u ^ 2) := Real.log_nonneg h1
  have hlog_le : Real.log (1 + u ^ 2) ≤ 4 * (1 + u ^ 2) ^ (1 / 4 : ℝ) := by
    have hq : (1 / 4 : ℝ) * Real.log (1 + u ^ 2) ≤ (1 + u ^ 2) ^ (1 / 4 : ℝ) := by
      rw [← Real.log_rpow hpos]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos _)).trans (by linarith)
    linarith
  rw [Real.norm_of_nonneg (div_nonneg hlog_nn hpos.le), Real.norm_eq_abs, sq_abs, div_eq_mul_inv,
    ← Real.rpow_neg_one (1 + u ^ 2)]
  calc Real.log (1 + u ^ 2) * (1 + u ^ 2) ^ (-1 : ℝ)
      ≤ (4 * (1 + u ^ 2) ^ (1 / 4 : ℝ)) * (1 + u ^ 2) ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hpos.le _)
    _ = 4 * ((1 + u ^ 2) ^ (1 / 4 : ℝ) * (1 + u ^ 2) ^ (-1 : ℝ)) := by ring
    _ = 4 * (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
        rw [← Real.rpow_add hpos]; congr 2; norm_num

private lemma integral_log_one_add_sq_div_interval {a b : ℝ}
    (ha : -(Real.pi / 2) < a) (hb : b < Real.pi / 2) (hab : a ≤ b) :
    (∫ u in Real.tan a..Real.tan b, Real.log (1 + u ^ 2) / (1 + u ^ 2)) =
      -2 * ∫ x in (a + Real.pi / 2)..(b + Real.pi / 2), Real.log (Real.sin x) := by
  have hcos_pos : ∀ θ ∈ uIcc a b, 0 < Real.cos θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hab] at hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hderiv : ∀ θ ∈ uIcc a b, HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ :=
    fun θ hθ ↦ Real.hasDerivAt_tan (hcos_pos θ hθ).ne'
  have hcont' : ContinuousOn (fun θ : ℝ ↦ 1 / Real.cos θ ^ 2) (uIcc a b) :=
    ContinuousOn.div continuousOn_const
      ((Real.continuous_cos.comp continuous_id').continuousOn.pow 2)
      fun θ hθ ↦ pow_ne_zero 2 (hcos_pos θ hθ).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hcont' continuous_log_one_add_sq_div
  simp only [Function.comp_apply] at hsub
  have hcongr : EqOn
      (fun θ : ℝ ↦ (Real.log (1 + Real.tan θ ^ 2) / (1 + Real.tan θ ^ 2)) * (1 / Real.cos θ ^ 2))
      (fun θ : ℝ ↦ -2 * Real.log (Real.cos θ)) (uIcc a b) := fun θ hθ ↦ by
    have hc : 0 < Real.cos θ := hcos_pos θ hθ
    have htan : 1 + Real.tan θ ^ 2 = (Real.cos θ ^ 2)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hc.ne'),
        Real.cos_sq_add_sin_sq, one_div]
    dsimp only
    rw [htan, div_inv_eq_mul, one_div, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'), mul_one,
      Real.log_inv, Real.log_pow]
    push_cast; ring
  rw [← hsub, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right
    (fun x : ℝ ↦ Real.log (Real.sin x)) (Real.pi / 2) (a := a) (b := b)
  refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans hshift
  rw [Real.sin_add_pi_div_two]

private lemma integral_log_one_add_sq_div :
    (∫ u : ℝ, Real.log (1 + u ^ 2) / (1 + u ^ 2)) = 2 * Real.pi * Real.log 2 := by
  let l : Filter ℝ := 𝓝[>] 0
  have hid_l : Tendsto id l (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ha_tend : Tendsto (fun ε : ℝ ↦ Real.tan (-(Real.pi / 2) + ε)) l atBot := by
    refine Real.tendsto_tan_neg_pi_div_two.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by simp [hε]⟩
    simpa using (tendsto_const_nhds (x := -(Real.pi / 2))).add hid_l
  have hb_tend : Tendsto (fun ε : ℝ ↦ Real.tan (Real.pi / 2 - ε)) l atTop := by
    refine Real.tendsto_tan_pi_div_two.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by simp [hε]⟩
    simpa using (tendsto_const_nhds (x := Real.pi / 2)).sub hid_l
  have hlhs : Tendsto
      (fun ε : ℝ ↦ ∫ u in Real.tan (-(Real.pi / 2) + ε)..Real.tan (Real.pi / 2 - ε),
        Real.log (1 + u ^ 2) / (1 + u ^ 2))
      l (𝓝 (∫ u : ℝ, Real.log (1 + u ^ 2) / (1 + u ^ 2))) :=
    intervalIntegral_tendsto_integral integrable_log_one_add_sq_div ha_tend hb_tend
  have hprim : Continuous (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, Real.log (Real.sin x)) :=
    intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_log_sin) 0
  have hrhs_lim : Tendsto
      (fun ε : ℝ ↦ -2 * ∫ x in (-(Real.pi / 2) + ε + Real.pi / 2)..(Real.pi / 2 - ε + Real.pi / 2),
        Real.log (Real.sin x))
      l (𝓝 (-2 * ∫ x in (0 : ℝ)..Real.pi, Real.log (Real.sin x))) := by
    have heq_int : ∀ ε : ℝ,
        (∫ x in (-(Real.pi / 2) + ε + Real.pi / 2)..(Real.pi / 2 - ε + Real.pi / 2),
          Real.log (Real.sin x)) =
        (∫ x in (0 : ℝ)..(Real.pi - ε), Real.log (Real.sin x)) -
          (∫ x in (0 : ℝ)..ε, Real.log (Real.sin x)) := fun ε ↦ by
      rw [show -(Real.pi / 2) + ε + Real.pi / 2 = ε by ring,
        show Real.pi / 2 - ε + Real.pi / 2 = Real.pi - ε by ring]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (f := fun x : ℝ ↦ Real.log (Real.sin x)) (a := 0) (b := ε) (c := Real.pi - ε)
        intervalIntegrable_log_sin intervalIntegrable_log_sin
      linarith
    simp_rw [heq_int]
    have h1_arg : Tendsto (fun ε : ℝ ↦ Real.pi - ε) l (𝓝 Real.pi) := by
      simpa using (tendsto_const_nhds (x := Real.pi)).sub hid_l
    have h1 : Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..(Real.pi - ε), Real.log (Real.sin x)) l
        (𝓝 (∫ x in (0 : ℝ)..Real.pi, Real.log (Real.sin x))) :=
      (hprim.tendsto Real.pi).comp h1_arg
    have h2 : Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..ε, Real.log (Real.sin x)) l (𝓝 0) := by
      simpa using (hprim.tendsto 0).comp hid_l
    simpa using tendsto_const_nhds.mul (h1.sub h2)
  have hev : (fun ε : ℝ ↦ ∫ u in Real.tan (-(Real.pi / 2) + ε)..Real.tan (Real.pi / 2 - ε),
      Real.log (1 + u ^ 2) / (1 + u ^ 2)) =ᶠ[l]
      fun ε : ℝ ↦ -2 * ∫ x in (-(Real.pi / 2) + ε + Real.pi / 2)..(Real.pi / 2 - ε + Real.pi / 2),
        Real.log (Real.sin x) := by
    have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
    filter_upwards [Ioo_mem_nhdsGT hpi] with ε hε
    rcases hε with ⟨hε0, hεpi⟩
    exact integral_log_one_add_sq_div_interval (by linarith) (by linarith) (by linarith)
  rw [tendsto_nhds_unique (hlhs.congr' hev) hrhs_lim, integral_log_sin_zero_pi]
  ring

private lemma cauchyPDF_mul_log_eq {x₀ γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    cauchyPDF x₀ γ x * Real.log (cauchyPDF x₀ γ x) =
      -Real.log (Real.pi * γ) * cauchyPDF x₀ γ x -
        (Real.pi * γ)⁻¹ * (Real.log (1 + ((x - x₀) / γ) ^ 2) / (1 + ((x - x₀) / γ) ^ 2)) := by
  have h1 : 0 < Real.pi * γ := by positivity
  have h2 : 0 < 1 + ((x - x₀) / γ) ^ 2 := by positivity
  rw [cauchyPDF_of_pos hγ, Real.log_inv, Real.log_mul h1.ne' h2.ne', mul_inv, div_eq_mul_inv]
  ring

/-- Integrability of `cauchyPDF x₀ γ x * Real.log (cauchyPDF x₀ γ x)` on `ℝ` for `γ > 0`. -/
theorem integrable_cauchyPDF_mul_log {x₀ γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun x ↦ cauchyPDF x₀ γ x * Real.log (cauchyPDF x₀ γ x)) volume := by
  simp_rw [cauchyPDF_mul_log_eq hγ]
  have hterm2 : Integrable
      (fun x ↦ Real.log (1 + ((x - x₀) / γ) ^ 2) / (1 + ((x - x₀) / γ) ^ 2)) volume :=
    (integrable_log_one_add_sq_div.comp_div hγ.ne').comp_sub_right x₀
  exact ((isProbabilityDensity_cauchyPDF hγ).integrable.const_mul _).sub
    (hterm2.const_mul _)

/-- **Closed-form Shannon differential entropy of the 1D Cauchy distribution**: for every
location `x₀ : ℝ` and scale `γ > 0`, `shannonDiffEntropy (cauchyPDF x₀ γ) = log (4 * π * γ)`. -/
theorem shannonDiffEntropy_cauchyPDF {x₀ γ : ℝ} (hγ : 0 < γ) :
    shannonDiffEntropy (cauchyPDF x₀ γ) = Real.log (4 * Real.pi * γ) := by
  have hterm2 : Integrable
      (fun x ↦ Real.log (1 + ((x - x₀) / γ) ^ 2) / (1 + ((x - x₀) / γ) ^ 2)) volume :=
    (integrable_log_one_add_sq_div.comp_div hγ.ne').comp_sub_right x₀
  rw [shannonDiffEntropy_def]
  simp_rw [cauchyPDF_mul_log_eq hγ]
  rw [integral_sub ((isProbabilityDensity_cauchyPDF hγ).integrable.const_mul _)
      (hterm2.const_mul _),
    integral_const_mul, integral_const_mul, (isProbabilityDensity_cauchyPDF hγ).integral_eq_one,
    mul_one, integral_sub_right_eq_self
      (fun u : ℝ ↦ Real.log (1 + (u / γ) ^ 2) / (1 + (u / γ) ^ 2)) x₀,
    Measure.integral_comp_div (fun u : ℝ ↦ Real.log (1 + u ^ 2) / (1 + u ^ 2)) γ,
    smul_eq_mul, abs_of_pos hγ, integral_log_one_add_sq_div]
  have hmul : (Real.pi * γ)⁻¹ * (γ * (2 * Real.pi * Real.log 2)) = Real.log 4 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; push_cast
    field_simp [Real.pi_ne_zero, hγ.ne']
  have hlog4 : Real.log (4 * Real.pi * γ) = Real.log 4 + Real.log (Real.pi * γ) := by
    rw [show 4 * Real.pi * γ = 4 * (Real.pi * γ) by ring]
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    have hpg : Real.pi * γ ≠ 0 := by positivity
    exact Real.log_mul h4 hpg
  rw [hmul, hlog4]
  ring

private lemma tendsto_div_sq_add_zero {l : Filter ℝ}
    (hinv : Tendsto (fun u : ℝ ↦ u⁻¹) l (𝓝 0)) (hne : ∀ᶠ u in l, u ≠ 0) (γ : ℝ) :
    Tendsto (fun u : ℝ ↦ u / (u ^ 2 + γ ^ 2)) l (𝓝 0) := by
  have hrew : (fun u : ℝ ↦ u⁻¹ / (1 + γ ^ 2 * (u⁻¹) ^ 2)) =ᶠ[l]
      fun u : ℝ ↦ u / (u ^ 2 + γ ^ 2) :=
    hne.mono fun u hu ↦ by field_simp [hu]
  refine Tendsto.congr' hrew ?_
  have hden : Tendsto (fun u : ℝ ↦ 1 + γ ^ 2 * (u⁻¹) ^ 2) l (𝓝 1) := by
    have h : Tendsto (fun u : ℝ ↦ 1 + γ ^ 2 * (u⁻¹) ^ 2) l (𝓝 (1 + γ ^ 2 * 0 ^ 2)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (hinv.pow 2))
    rwa [zero_pow two_ne_zero, mul_zero, add_zero] at h
  have hq := hinv.div hden one_ne_zero
  rwa [zero_div] at hq

private lemma tendsto_sq_add_div_sub_sq_add_one {l : Filter ℝ}
    (hinv : Tendsto (fun u : ℝ ↦ u⁻¹) l (𝓝 0)) (hne : ∀ᶠ u in l, u ≠ 0) (c γ₁ γ₂ : ℝ) :
    Tendsto (fun u : ℝ ↦ (u ^ 2 + γ₁ ^ 2) / ((c - u) ^ 2 + γ₂ ^ 2)) l (𝓝 1) := by
  have hrew : (fun u : ℝ ↦ (1 + γ₁ ^ 2 * (u⁻¹) ^ 2) /
      ((c * u⁻¹ - 1) ^ 2 + γ₂ ^ 2 * (u⁻¹) ^ 2)) =ᶠ[l]
      fun u : ℝ ↦ (u ^ 2 + γ₁ ^ 2) / ((c - u) ^ 2 + γ₂ ^ 2) :=
    hne.mono fun u hu ↦ by field_simp [hu]
  refine Tendsto.congr' hrew ?_
  have hnum : Tendsto (fun u : ℝ ↦ 1 + γ₁ ^ 2 * (u⁻¹) ^ 2) l (𝓝 1) := by
    have h : Tendsto (fun u : ℝ ↦ 1 + γ₁ ^ 2 * (u⁻¹) ^ 2) l (𝓝 (1 + γ₁ ^ 2 * 0 ^ 2)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (hinv.pow 2))
    rwa [zero_pow two_ne_zero, mul_zero, add_zero] at h
  have hden : Tendsto (fun u : ℝ ↦ (c * u⁻¹ - 1) ^ 2 + γ₂ ^ 2 * (u⁻¹) ^ 2) l (𝓝 1) := by
    have h : Tendsto (fun u : ℝ ↦ (c * u⁻¹ - 1) ^ 2 + γ₂ ^ 2 * (u⁻¹) ^ 2) l
        (𝓝 ((c * 0 - 1) ^ 2 + γ₂ ^ 2 * 0 ^ 2)) :=
      ((tendsto_const_nhds.mul hinv).sub tendsto_const_nhds).pow 2 |>.add
        (tendsto_const_nhds.mul (hinv.pow 2))
    rwa [mul_zero, zero_sub, neg_one_sq, zero_pow two_ne_zero, mul_zero, add_zero] at h
  have hq := hnum.div hden one_ne_zero
  rwa [div_one] at hq

private lemma integral_inv_sq_add_sq {γ : ℝ} (hγ : 0 < γ) :
    (∫ u : ℝ, ((u ^ 2 + γ ^ 2) ^ 2)⁻¹) = Real.pi / (2 * γ ^ 3) := by
  let G : ℝ → ℝ := fun u ↦
    (2 * γ ^ 2)⁻¹ * (u / (u ^ 2 + γ ^ 2) + γ⁻¹ * Real.arctan (u / γ))
  -- Step 1: verify the antiderivative `G' u = ((u ^ 2 + γ ^ 2) ^ 2)⁻¹`.
  have hderiv : ∀ u : ℝ, HasDerivAt G (((u ^ 2 + γ ^ 2) ^ 2)⁻¹) u := by
    intro u
    have hq : 0 < u ^ 2 + γ ^ 2 := by positivity
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + γ ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (γ ^ 2)
    have hrat : HasDerivAt (fun t : ℝ ↦ t / (t ^ 2 + γ ^ 2))
        ((1 * (u ^ 2 + γ ^ 2) - u * (2 * u)) / (u ^ 2 + γ ^ 2) ^ 2) u :=
      (hasDerivAt_id' u).div hd hq.ne'
    have hat : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / γ))
        ((1 / (1 + (u / γ) ^ 2)) * (1 / γ)) u :=
      HasDerivAt.comp (h₂ := Real.arctan) u (Real.hasDerivAt_arctan (u / γ))
        ((hasDerivAt_id' u).div_const γ)
    refine ((hrat.add (hat.const_mul γ⁻¹)).const_mul (2 * γ ^ 2)⁻¹).congr_deriv ?_
    have h1a : 1 + (u / γ) ^ 2 ≠ 0 := by positivity
    field_simp [hγ.ne', hq.ne', h1a]; ring
  -- Step 2: verify integrability on `ℝ` via domination by `(γ ^ 4)⁻¹ * (1 + (γ⁻¹ * u) ^ 2)⁻¹`.
  have hint_pos : Integrable (fun u : ℝ ↦ ((u ^ 2 + γ ^ 2) ^ 2)⁻¹) volume := by
    have hdom : Integrable (fun u : ℝ ↦ (γ ^ 2)⁻¹ * (1 + (γ⁻¹ * u) ^ 2)⁻¹ * (γ ^ 2)⁻¹) volume :=
      ((integrable_inv_one_add_mul_sq (inv_ne_zero hγ.ne')).const_mul (γ ^ 2)⁻¹).mul_const
        (γ ^ 2)⁻¹
    have hpos_den : ∀ u : ℝ, 0 < (u ^ 2 + γ ^ 2) ^ 2 := fun u ↦ by positivity
    have hcont : Continuous (fun u : ℝ ↦ ((u ^ 2 + γ ^ 2) ^ 2)⁻¹) :=
      (((continuous_pow 2).add continuous_const).pow 2).inv₀ fun u ↦ (hpos_den u).ne'
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos_den u).le)]
    have hge1 : γ ^ 2 * (1 + (γ⁻¹ * u) ^ 2) = u ^ 2 + γ ^ 2 := by field_simp [hγ.ne']; ring
    have hge2 : γ ^ 2 ≤ u ^ 2 + γ ^ 2 := by nlinarith [sq_nonneg u]
    have hmul_le : (γ ^ 2) * (γ ^ 2 * (1 + (γ⁻¹ * u) ^ 2)) ≤ (u ^ 2 + γ ^ 2) ^ 2 := by
      rw [hge1, sq (u ^ 2 + γ ^ 2)]; exact mul_le_mul_of_nonneg_right hge2 (by positivity)
    calc ((u ^ 2 + γ ^ 2) ^ 2)⁻¹
        ≤ (γ ^ 2 * (γ ^ 2 * (1 + (γ⁻¹ * u) ^ 2)))⁻¹ := inv_anti₀ (by positivity) hmul_le
      _ = (γ ^ 2)⁻¹ * (1 + (γ⁻¹ * u) ^ 2)⁻¹ * (γ ^ 2)⁻¹ := by field_simp [hγ.ne']
  -- Step 3: compute `±∞` limits of `G` and apply FTC over `ℝ`.
  have hrat_top : Tendsto (fun u : ℝ ↦ u / (u ^ 2 + γ ^ 2)) atTop (𝓝 0) :=
    tendsto_div_sq_add_zero tendsto_inv_atTop_zero
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hu ↦ hu.ne') γ
  have hrat_bot : Tendsto (fun u : ℝ ↦ u / (u ^ 2 + γ ^ 2)) atBot (𝓝 0) :=
    tendsto_div_sq_add_zero tendsto_inv_atBot_zero
      ((eventually_lt_atBot (0 : ℝ)).mono fun _ hu ↦ hu.ne) γ
  have hG_top : Tendsto G atTop (𝓝 ((2 * γ ^ 2)⁻¹ * (0 + γ⁻¹ * (Real.pi / 2)))) :=
    tendsto_const_nhds.mul (hrat_top.add (tendsto_const_nhds.mul
      ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
        ((tendsto_id : Tendsto id atTop atTop).atTop_div_const hγ))))
  have hG_bot : Tendsto G atBot (𝓝 ((2 * γ ^ 2)⁻¹ * (0 + γ⁻¹ * (-(Real.pi / 2))))) :=
    tendsto_const_nhds.mul (hrat_bot.add (tendsto_const_nhds.mul
      ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp
        ((tendsto_id : Tendsto id atBot atBot).atBot_div_const hγ))))
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint_pos hG_bot hG_top]
  field_simp [hγ.ne']; ring

private lemma integral_inv_sq_add_mul_sub_sq_add {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (c : ℝ) :
    (∫ u : ℝ, ((u ^ 2 + γ₁ ^ 2) * ((c - u) ^ 2 + γ₂ ^ 2))⁻¹) =
      Real.pi * (γ₁ + γ₂) / (γ₁ * γ₂ * (c ^ 2 + (γ₁ + γ₂) ^ 2)) := by
  by_cases hdiff0 : c ^ 2 + (γ₁ - γ₂) ^ 2 = 0
  · have hc0 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg (γ₁ - γ₂)]
    have hγeq : γ₁ = γ₂ := by nlinarith [sq_nonneg c, sq_nonneg (γ₁ - γ₂)]
    subst hc0; subst hγeq
    have hrew : (fun u : ℝ ↦ ((u ^ 2 + γ₁ ^ 2) * ((0 - u) ^ 2 + γ₁ ^ 2))⁻¹) =
        fun u : ℝ ↦ ((u ^ 2 + γ₁ ^ 2) ^ 2)⁻¹ := by
      funext u; congr 1; ring
    rw [hrew, integral_inv_sq_add_sq hγ₁]
    field_simp [Real.pi_ne_zero, hγ₁.ne']; ring
  · have hdiff_pos : 0 < c ^ 2 + (γ₁ - γ₂) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hdiff0)
    set D : ℝ := (c ^ 2 + (γ₁ + γ₂) ^ 2) * (c ^ 2 + (γ₁ - γ₂) ^ 2)
    have hD_pos : 0 < D := mul_pos (by positivity) hdiff_pos
    set B₁ : ℝ := (c ^ 2 - γ₁ ^ 2 + γ₂ ^ 2) / D
    set B₂ : ℝ := (c ^ 2 + γ₁ ^ 2 - γ₂ ^ 2) / D
    let F : ℝ → ℝ := fun u ↦
      (c / D) * Real.log ((u ^ 2 + γ₁ ^ 2) / ((c - u) ^ 2 + γ₂ ^ 2)) +
        (B₁ / γ₁) * Real.arctan (u / γ₁) - (B₂ / γ₂) * Real.arctan ((c - u) / γ₂)
    -- Step 1: verify partial-fraction antiderivative `F'`.
    have hderiv : ∀ u : ℝ, HasDerivAt F (((u ^ 2 + γ₁ ^ 2) * ((c - u) ^ 2 + γ₂ ^ 2))⁻¹) u := by
      intro u
      have hq₁ : 0 < u ^ 2 + γ₁ ^ 2 := by positivity
      have hq₂ : 0 < (c - u) ^ 2 + γ₂ ^ 2 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + γ₁ ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const (γ₁ ^ 2)
      have hsub1 : HasDerivAt (fun t : ℝ ↦ c - t) (-1) u := by
        simpa using (hasDerivAt_const u c).fun_sub (hasDerivAt_id' u)
      have hsq : HasDerivAt (fun t : ℝ ↦ (c - t) ^ 2) ((2 * (c - u)) * (-1)) u :=
        (HasDerivAt.comp (h₂ := fun x : ℝ ↦ x ^ 2) u
          (hasDerivAt_pow 2 (c - u)) hsub1).congr_deriv (by norm_num)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (c - t) ^ 2 + γ₂ ^ 2) (-2 * (c - u)) u := by
        convert hsq.add_const (γ₂ ^ 2) using 1
        ring
      have hrat : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + γ₁ ^ 2) / ((c - t) ^ 2 + γ₂ ^ 2))
          ((2 * u * ((c - u) ^ 2 + γ₂ ^ 2) - (u ^ 2 + γ₁ ^ 2) * (-2 * (c - u))) /
            ((c - u) ^ 2 + γ₂ ^ 2) ^ 2) u :=
        hd1.div hd2 hq₂.ne'
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((t ^ 2 + γ₁ ^ 2) / ((c - t) ^ 2 + γ₂ ^ 2)))
          (((2 * u * ((c - u) ^ 2 + γ₂ ^ 2) - (u ^ 2 + γ₁ ^ 2) * (-2 * (c - u))) /
            ((c - u) ^ 2 + γ₂ ^ 2) ^ 2) / ((u ^ 2 + γ₁ ^ 2) / ((c - u) ^ 2 + γ₂ ^ 2))) u :=
        hrat.log (div_pos hq₁ hq₂).ne'
      have hat1 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / γ₁))
          ((1 / (1 + (u / γ₁) ^ 2)) * (1 / γ₁)) u :=
        HasDerivAt.comp (h₂ := Real.arctan) u (Real.hasDerivAt_arctan (u / γ₁))
          ((hasDerivAt_id' u).div_const γ₁)
      have hat2 : HasDerivAt (fun t : ℝ ↦ Real.arctan ((c - t) / γ₂))
          ((1 / (1 + ((c - u) / γ₂) ^ 2)) * (-1 / γ₂)) u :=
        HasDerivAt.comp (h₂ := Real.arctan) u (Real.hasDerivAt_arctan ((c - u) / γ₂))
          (hsub1.div_const γ₂)
      have htot := ((hlog.const_mul (c / D)).add (hat1.const_mul (B₁ / γ₁))).sub
        (hat2.const_mul (B₂ / γ₂))
      refine htot.congr_deriv ?_
      dsimp only [B₁, B₂]
      have hq₁_ne : u ^ 2 + γ₁ ^ 2 ≠ 0 := hq₁.ne'
      have hq₂_ne : (c - u) ^ 2 + γ₂ ^ 2 ≠ 0 := hq₂.ne'
      have h1a : 1 + (u / γ₁) ^ 2 ≠ 0 := by positivity
      have h2a : 1 + ((c - u) / γ₂) ^ 2 ≠ 0 := by positivity
      field_simp [hq₁_ne, hq₂_ne, hγ₁.ne', hγ₂.ne', hD_pos.ne', h1a, h2a]
      dsimp only [D]; ring
    -- Step 2: compute `±∞` limits of `F`.
    have hlim_ratio_top : Tendsto (fun u : ℝ ↦ (u ^ 2 + γ₁ ^ 2) / ((c - u) ^ 2 + γ₂ ^ 2))
        atTop (𝓝 1) :=
      tendsto_sq_add_div_sub_sq_add_one tendsto_inv_atTop_zero
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ hu ↦ hu.ne') c γ₁ γ₂
    have hlim_ratio_bot : Tendsto (fun u : ℝ ↦ (u ^ 2 + γ₁ ^ 2) / ((c - u) ^ 2 + γ₂ ^ 2))
        atBot (𝓝 1) :=
      tendsto_sq_add_div_sub_sq_add_one tendsto_inv_atBot_zero
        ((eventually_lt_atBot (0 : ℝ)).mono fun _ hu ↦ hu.ne) c γ₁ γ₂
    have hF_top : Tendsto F atTop
        (𝓝 ((B₁ / γ₁) * (Real.pi / 2) - (B₂ / γ₂) * (-(Real.pi / 2)))) := by
      have h1 : Tendsto
          (fun u : ℝ ↦ (c / D) * Real.log ((u ^ 2 + γ₁ ^ 2) / ((c - u) ^ 2 + γ₂ ^ 2)))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim_ratio_top)
      have h2 : Tendsto (fun u : ℝ ↦ (B₁ / γ₁) * Real.arctan (u / γ₁)) atTop
          (𝓝 ((B₁ / γ₁) * (Real.pi / 2))) :=
        tendsto_const_nhds.mul ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
          ((tendsto_id : Tendsto id atTop atTop).atTop_div_const hγ₁))
      have h3 : Tendsto (fun u : ℝ ↦ (B₂ / γ₂) * Real.arctan ((c - u) / γ₂)) atTop
          (𝓝 ((B₂ / γ₂) * (-(Real.pi / 2)))) := by
        refine tendsto_const_nhds.mul
          ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp ?_)
        have hsub : Tendsto (fun u : ℝ ↦ c - u) atTop atBot :=
          (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot).congr fun u ↦
            (sub_eq_add_neg c u).symm
        exact hsub.atBot_div_const hγ₂
      simpa using (h1.add h2).sub h3
    have hF_bot : Tendsto F atBot
        (𝓝 ((B₁ / γ₁) * (-(Real.pi / 2)) - (B₂ / γ₂) * (Real.pi / 2))) := by
      have h1 : Tendsto
          (fun u : ℝ ↦ (c / D) * Real.log ((u ^ 2 + γ₁ ^ 2) / ((c - u) ^ 2 + γ₂ ^ 2)))
          atBot (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim_ratio_bot)
      have h2 : Tendsto (fun u : ℝ ↦ (B₁ / γ₁) * Real.arctan (u / γ₁)) atBot
          (𝓝 ((B₁ / γ₁) * (-(Real.pi / 2)))) :=
        tendsto_const_nhds.mul ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp
          ((tendsto_id : Tendsto id atBot atBot).atBot_div_const hγ₁))
      have h3 : Tendsto (fun u : ℝ ↦ (B₂ / γ₂) * Real.arctan ((c - u) / γ₂)) atBot
          (𝓝 ((B₂ / γ₂) * (Real.pi / 2))) := by
        refine tendsto_const_nhds.mul
          ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp ?_)
        have hsub : Tendsto (fun u : ℝ ↦ c - u) atBot atTop :=
          (tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop).congr fun u ↦
            (sub_eq_add_neg c u).symm
        exact hsub.atTop_div_const hγ₂
      simpa using (h1.add h2).sub h3
    -- Step 3: verify integrability and apply FTC over `ℝ`.
    have hint_pos :
        Integrable (fun u : ℝ ↦ ((u ^ 2 + γ₁ ^ 2) * ((c - u) ^ 2 + γ₂ ^ 2))⁻¹) volume := by
      have hdom :
          Integrable (fun u : ℝ ↦ (γ₂ ^ 2)⁻¹ * (1 + (γ₁⁻¹ * u) ^ 2)⁻¹ * (γ₁ ^ 2)⁻¹) volume :=
        ((integrable_inv_one_add_mul_sq (inv_ne_zero hγ₁.ne')).const_mul (γ₂ ^ 2)⁻¹).mul_const
          (γ₁ ^ 2)⁻¹
      have hpos_den : ∀ u : ℝ, 0 < (u ^ 2 + γ₁ ^ 2) * ((c - u) ^ 2 + γ₂ ^ 2) :=
        fun u ↦ by positivity
      have hcont_den : Continuous (fun u : ℝ ↦ ((u ^ 2 + γ₁ ^ 2) * ((c - u) ^ 2 + γ₂ ^ 2))⁻¹) :=
        (((continuous_pow 2).add continuous_const).mul
          (((continuous_const.sub continuous_id').pow 2).add continuous_const)).inv₀
          fun u ↦ (hpos_den u).ne'
      refine hdom.mono' hcont_den.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      have hpos : 0 < (u ^ 2 + γ₁ ^ 2) * ((c - u) ^ 2 + γ₂ ^ 2) := hpos_den u
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      have hge1 : γ₁ ^ 2 * (1 + (γ₁⁻¹ * u) ^ 2) = u ^ 2 + γ₁ ^ 2 := by field_simp [hγ₁.ne']; ring
      have hge2 : γ₂ ^ 2 ≤ (c - u) ^ 2 + γ₂ ^ 2 := by nlinarith [sq_nonneg (c - u)]
      have hmul_le : (γ₂ ^ 2) * (γ₁ ^ 2 * (1 + (γ₁⁻¹ * u) ^ 2)) ≤
          (u ^ 2 + γ₁ ^ 2) * ((c - u) ^ 2 + γ₂ ^ 2) := by
        rw [hge1, mul_comm (γ₂ ^ 2)]
        exact mul_le_mul_of_nonneg_left hge2 (by positivity)
      calc ((u ^ 2 + γ₁ ^ 2) * ((c - u) ^ 2 + γ₂ ^ 2))⁻¹
          ≤ (γ₂ ^ 2 * (γ₁ ^ 2 * (1 + (γ₁⁻¹ * u) ^ 2)))⁻¹ :=
            inv_anti₀ (by positivity) hmul_le
        _ = (γ₂ ^ 2)⁻¹ * (1 + (γ₁⁻¹ * u) ^ 2)⁻¹ * (γ₁ ^ 2)⁻¹ := by
            field_simp [hγ₁.ne', hγ₂.ne']
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint_pos hF_bot hF_top]
    dsimp only [B₁, B₂]
    have hsum_pos : 0 < c ^ 2 + (γ₁ + γ₂) ^ 2 := by positivity
    field_simp [hγ₁.ne', hγ₂.ne', hD_pos.ne', hsum_pos.ne', hdiff0]
    dsimp only [D]; ring

/-- **Convolution closure of 1D Cauchy densities**: for `γ₁, γ₂ > 0` and `x₁, x₂ : ℝ`,
`densityConv (cauchyPDF x₁ γ₁) (cauchyPDF x₂ γ₂) = cauchyPDF (x₁ + x₂) (γ₁ + γ₂)`. -/
theorem densityConv_cauchyPDF {x₁ x₂ γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    densityConv (cauchyPDF x₁ γ₁) (cauchyPDF x₂ γ₂) = cauchyPDF (x₁ + x₂) (γ₁ + γ₂) := by
  funext x
  have hγ12 : 0 < γ₁ + γ₂ := add_pos hγ₁ hγ₂
  rw [densityConv_apply, cauchyPDF_of_pos hγ12]
  have hrew : (fun y : ℝ ↦ cauchyPDF x₁ γ₁ y * cauchyPDF x₂ γ₂ (x - y)) =
      fun y ↦ (γ₁ * γ₂ / Real.pi ^ 2) *
        (((y - x₁) ^ 2 + γ₁ ^ 2) * (((x - x₁ - x₂) - (y - x₁)) ^ 2 + γ₂ ^ 2))⁻¹ := by
    funext y
    rw [cauchyPDF_of_pos hγ₁, cauchyPDF_of_pos hγ₂]
    have h1 : 0 < (y - x₁) ^ 2 + γ₁ ^ 2 := by positivity
    have h2 : 0 < ((x - x₁ - x₂) - (y - x₁)) ^ 2 + γ₂ ^ 2 := by positivity
    have h3 : 0 < 1 + ((y - x₁) / γ₁) ^ 2 := by positivity
    have h4 : 0 < 1 + ((x - y - x₂) / γ₂) ^ 2 := by positivity
    field_simp [Real.pi_ne_zero, hγ₁.ne', hγ₂.ne', h1.ne', h2.ne', h3.ne', h4.ne']
    ring
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self
      (fun u : ℝ ↦ ((u ^ 2 + γ₁ ^ 2) * (((x - x₁ - x₂) - u) ^ 2 + γ₂ ^ 2))⁻¹) x₁,
    integral_inv_sq_add_mul_sub_sq_add hγ₁ hγ₂ (x - x₁ - x₂)]
  have hsum : 0 < (x - x₁ - x₂) ^ 2 + (γ₁ + γ₂) ^ 2 := by positivity
  have hsum' : 0 < 1 + ((x - (x₁ + x₂)) / (γ₁ + γ₂)) ^ 2 := by positivity
  field_simp [Real.pi_ne_zero, hγ₁.ne', hγ₂.ne', hγ12.ne', hsum.ne', hsum'.ne']
  ring

end CauchyDensity

/-! ### Normalized Entropy Power and Affine-Invariant Stam Defect -/

section NormalizedEntropyPowerAndStamDefect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Normalized Shannon entropy power `N_norm(f) = (2 * π * e)⁻¹ * shannonEntropyPower f`, calibrated
so that `normalizedEntropyPower (isotropicGaussianPDF σ) = σ`. -/
@[expose] def normalizedEntropyPower (f : E → ℝ) : ℝ :=
  (2 * Real.pi * Real.exp 1)⁻¹ * shannonEntropyPower f

/-- Definitional unfolding of `normalizedEntropyPower`. -/
theorem normalizedEntropyPower_def (f : E → ℝ) :
    normalizedEntropyPower f = (2 * Real.pi * Real.exp 1)⁻¹ * shannonEntropyPower f := rfl

/-- Evaluation of `normalizedEntropyPower`. -/
@[simp, grind =] theorem normalizedEntropyPower_apply (f : E → ℝ) :
    normalizedEntropyPower f = (2 * Real.pi * Real.exp 1)⁻¹ * shannonEntropyPower f := rfl

/-- `normalizedEntropyPower` is everywhere nonnegative. -/
theorem normalizedEntropyPower_nonneg (f : E → ℝ) : 0 ≤ normalizedEntropyPower f := by
  rw [normalizedEntropyPower_def, shannonEntropyPower_def]
  split_ifs
  · simp
  · positivity

/-- `normalizedEntropyPower` is strictly positive whenever `0 < Module.finrank ℝ E`. -/
theorem normalizedEntropyPower_pos (hdim : 0 < Module.finrank ℝ E) (f : E → ℝ) :
    0 < normalizedEntropyPower f := by
  rw [normalizedEntropyPower_def]
  exact mul_pos (by positivity) (shannonEntropyPower_pos hdim f)

/-- Scaling of `normalizedEntropyPower` under mass-preserving dilation (`a > 0`). -/
theorem normalizedEntropyPower_dilateDensity {a : ℝ} (ha : 0 < a) (hdim : 0 < Module.finrank ℝ E)
    {f : E → ℝ} (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    normalizedEntropyPower (dilateDensity a f) = a ^ (-2 : ℝ) * normalizedEntropyPower f := by
  rw [normalizedEntropyPower_def, normalizedEntropyPower_def,
    shannonEntropyPower_dilateDensity ha hdim hf hlog]
  ring

/-- Convolution monotonicity of `normalizedEntropyPower` when `0 < Module.finrank ℝ E`. -/
theorem normalizedEntropyPower_le_densityConv (hdim : 0 < Module.finrank ℝ E) {f g : E → ℝ}
    (hf : IsProbabilityDensity f) (hg : IsProbabilityDensity g)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hfg_log : Integrable (fun x ↦ densityConv f g x * Real.log (densityConv f g x)) volume) :
    normalizedEntropyPower f ≤ normalizedEntropyPower (densityConv f g) := by
  rw [normalizedEntropyPower_def, normalizedEntropyPower_def]
  exact mul_le_mul_of_nonneg_left
    (shannonEntropyPower_le_densityConv hdim hf hg hf_log hfg_log) (by positivity)

/-- Closed-form normalized entropy power `normalizedEntropyPower (isotropicGaussianPDF σ) = σ`
(`σ > 0`, `0 < finrank ℝ E`). -/
theorem normalizedEntropyPower_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ)
    (hdim : 0 < Module.finrank ℝ E) :
    normalizedEntropyPower (isotropicGaussianPDF σ : E → ℝ) = σ := by
  rw [normalizedEntropyPower_def, shannonEntropyPower_isotropicGaussianPDF hσ hdim]
  field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne']

/-- Dimensionless affine-invariant Stam defect
`(Module.finrank ℝ E : ℝ)⁻¹ * normalizedEntropyPower f * densityFisherInfo f` (guarded to `0`
when `Module.finrank ℝ E = 0`), equal to `1` on isotropic Gaussians. -/
@[expose] def stamDefect (f : E → ℝ) : ℝ :=
  if Module.finrank ℝ E = 0 then 0
  else (Module.finrank ℝ E : ℝ)⁻¹ * normalizedEntropyPower f * densityFisherInfo f

/-- Definitional unfolding of `stamDefect`. -/
theorem stamDefect_def (f : E → ℝ) :
    stamDefect f = if Module.finrank ℝ E = 0 then 0
      else (Module.finrank ℝ E : ℝ)⁻¹ * normalizedEntropyPower f * densityFisherInfo f := rfl

/-- Evaluation of `stamDefect`. -/
@[simp, grind =] theorem stamDefect_apply (f : E → ℝ) :
    stamDefect f = if Module.finrank ℝ E = 0 then 0
      else (Module.finrank ℝ E : ℝ)⁻¹ * normalizedEntropyPower f * densityFisherInfo f := rfl

/-- Closed-form formula for `stamDefect` when `0 < Module.finrank ℝ E`. -/
theorem stamDefect_of_finrank_pos (hdim : 0 < Module.finrank ℝ E) (f : E → ℝ) :
    stamDefect f = (Module.finrank ℝ E : ℝ)⁻¹ * normalizedEntropyPower f * densityFisherInfo f :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hdim.ne'

/-- `stamDefect` is nonnegative for every everywhere-nonnegative function `f`. -/
theorem stamDefect_nonneg {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ stamDefect f := by
  rw [stamDefect_def]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (by positivity) (normalizedEntropyPower_nonneg f))
      (fisherInfo_nonneg hf)

/-- **Scale invariance of the Stam defect**: for every `a > 0` and continuous probability density
`f` with integrable `f * log f`, `stamDefect (dilateDensity a f) = stamDefect f`. -/
theorem stamDefect_dilateDensity {a : ℝ} (ha : 0 < a) {f : E → ℝ}
    (hf : IsProbabilityDensity f) (hf_cont : Continuous f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    stamDefect (dilateDensity a f) = stamDefect f := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hdim
  · simp [h0]
  · rw [stamDefect_of_finrank_pos hdim, stamDefect_of_finrank_pos hdim,
      normalizedEntropyPower_dilateDensity ha hdim hf hlog,
      fisherInfo_dilateDensity ha hf.nonneg hf_cont]
    have hpow : a ^ (-2 : ℝ) * a ^ (2 : ℕ) = 1 := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]
      simp
    calc (Module.finrank ℝ E : ℝ)⁻¹ * (a ^ (-2 : ℝ) * normalizedEntropyPower f) *
          (a ^ (2 : ℕ) * densityFisherInfo f)
        = (a ^ (-2 : ℝ) * a ^ (2 : ℕ)) *
            ((Module.finrank ℝ E : ℝ)⁻¹ * normalizedEntropyPower f * densityFisherInfo f) := by
          ring
      _ = (Module.finrank ℝ E : ℝ)⁻¹ * normalizedEntropyPower f * densityFisherInfo f := by
          rw [hpow, one_mul]

/-- **Gaussian sharpness of the Stam defect**: for every `σ > 0` and `0 < Module.finrank ℝ E`,
`stamDefect (isotropicGaussianPDF σ) = 1`. -/
theorem stamDefect_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) (hdim : 0 < Module.finrank ℝ E) :
    stamDefect (isotropicGaussianPDF σ : E → ℝ) = 1 := by
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  rw [stamDefect_of_finrank_pos hdim, normalizedEntropyPower_isotropicGaussianPDF hσ hdim,
    fisherInfo_isotropicGaussianPDF hσ]
  field_simp [hn, hσ.ne']

/-- **One-dimensional Stam defect lower bound (`ℝ`)**: for every differentiable probability density
`f : ℝ → ℝ` with finite second moment, integrable `f * log f`, and integrable Fisher quotient
`(deriv f)² / f`, `1 ≤ stamDefect f`. -/
theorem one_le_stamDefect_real {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf : HasFiniteSecondMoment f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hJ : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume) :
    1 ≤ stamDefect f := by
  have hdim : 0 < Module.finrank ℝ ℝ := by simp
  have hiso := two_pi_exp_one_le_shannonEntropyPower_mul_fisherInfoQuot_real hf_diff hf hlog hJ
  have hpi_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  rw [stamDefect_of_finrank_pos hdim, normalizedEntropyPower_def,
    fisherInfo_eq_fisherInfoQuot hf.1.nonneg hf_diff]
  simp only [Module.finrank_self, Nat.cast_one, inv_one, one_mul]
  rw [mul_assoc, inv_mul_eq_div, one_le_div hpi_pos]
  exact hiso

/-- **One-dimensional Stam defect lower bound (`EuclideanSpace ℝ (Fin 1)`)**: for every
differentiable probability density `f : EuclideanSpace ℝ (Fin 1) → ℝ` with finite second moment,
integrable `f * log f`, and integrable Fisher quotient `‖fderiv ℝ f x‖² / f x`,
`1 ≤ stamDefect f`. -/
theorem one_le_stamDefect_fin1 {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : HasFiniteSecondMoment f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hJ : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 / f x) volume) :
    1 ≤ stamDefect f := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
  have hiso := two_pi_exp_one_le_shannonEntropyPower_mul_fisherInfoQuot_fin1 hf_diff hf hlog hJ
  have hpi_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  rw [stamDefect_of_finrank_pos hdim, normalizedEntropyPower_def,
    fisherInfo_eq_fisherInfoQuot hf.1.nonneg hf_diff]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_one, inv_one, one_mul]
  rw [mul_assoc, inv_mul_eq_div, one_le_div hpi_pos]
  exact hiso

end NormalizedEntropyPowerAndStamDefect

/-! ### Explicit One-Dimensional Witnesses -/

section Witnesses

/-- Standard Cauchy entropy witness on `ℝ`: `shannonDiffEntropy (cauchyPDF 0 1) = log (4 * π)`. -/
theorem shannonDiffEntropy_cauchyPDF_zero_one :
    shannonDiffEntropy (cauchyPDF 0 1) = Real.log (4 * Real.pi) := by
  simpa using shannonDiffEntropy_cauchyPDF (x₀ := 0) zero_lt_one

/-- Strict entropy increase under convolution of two standard Cauchy densities on `ℝ`:
`shannonDiffEntropy (cauchyPDF 0 1) <
shannonDiffEntropy (densityConv (cauchyPDF 0 1) (cauchyPDF 0 1))`. -/
theorem shannonDiffEntropy_cauchyPDF_lt_densityConv :
    shannonDiffEntropy (cauchyPDF 0 1) <
      shannonDiffEntropy (densityConv (cauchyPDF 0 1) (cauchyPDF 0 1)) := by
  rw [shannonDiffEntropy_cauchyPDF_zero_one,
    densityConv_cauchyPDF (x₁ := 0) (x₂ := 0) zero_lt_one zero_lt_one, zero_add, one_add_one_eq_two,
    shannonDiffEntropy_cauchyPDF (x₀ := 0) zero_lt_two]
  exact Real.log_lt_log (by positivity) (by linarith [Real.pi_pos])

/-- Non-vacuity witness on `ℝ` for `shannonDiffEntropy_le_densityConv`: all hypotheses hold jointly
on `(cauchyPDF 0 1, cauchyPDF 0 1)` (a heavy-tailed density without finite second moment). -/
theorem shannonDiffEntropy_le_densityConv_cauchy_witness :
    IsProbabilityDensity (cauchyPDF 0 1) ∧
      Integrable (fun x : ℝ ↦ cauchyPDF 0 1 x * Real.log (cauchyPDF 0 1 x)) volume ∧
      Integrable (fun x : ℝ ↦
        densityConv (cauchyPDF 0 1) (cauchyPDF 0 1) x *
          Real.log (densityConv (cauchyPDF 0 1) (cauchyPDF 0 1) x)) volume ∧
      shannonDiffEntropy (cauchyPDF 0 1) ≤
        shannonDiffEntropy (densityConv (cauchyPDF 0 1) (cauchyPDF 0 1)) := by
  have hc1 : IsProbabilityDensity (cauchyPDF 0 1) := isProbabilityDensity_cauchyPDF zero_lt_one
  have hl1 : Integrable (fun x : ℝ ↦ cauchyPDF 0 1 x * Real.log (cauchyPDF 0 1 x)) volume :=
    integrable_cauchyPDF_mul_log zero_lt_one
  have hconv : densityConv (cauchyPDF 0 1) (cauchyPDF 0 1) = cauchyPDF 0 2 := by
    rw [densityConv_cauchyPDF zero_lt_one zero_lt_one]; norm_num
  have hl2 : Integrable (fun x : ℝ ↦
      densityConv (cauchyPDF 0 1) (cauchyPDF 0 1) x *
        Real.log (densityConv (cauchyPDF 0 1) (cauchyPDF 0 1) x)) volume := by
    rw [hconv]
    exact integrable_cauchyPDF_mul_log zero_lt_two
  exact ⟨hc1, hl1, hl2, shannonDiffEntropy_le_densityConv hc1 hc1 hl1 hl2⟩

/-- Sharpness witness on `ℝ`: the standard Gaussian density attains `stamDefect = 1`. -/
theorem stamDefect_gaussian_real_witness :
    stamDefect (isotropicGaussianPDF (1 : ℝ) : ℝ → ℝ) = 1 ∧
      stamDefect (dilateDensity 2 (isotropicGaussianPDF (1 : ℝ) : ℝ → ℝ)) = 1 := by
  have h1 : stamDefect (isotropicGaussianPDF (1 : ℝ) : ℝ → ℝ) = 1 :=
    stamDefect_isotropicGaussianPDF zero_lt_one (by simp : 0 < Module.finrank ℝ ℝ)
  have hg : HasFiniteSecondMoment (isotropicGaussianPDF (1 : ℝ) : ℝ → ℝ) :=
    hasFiniteSecondMoment_isotropicGaussianPDF zero_lt_one
  have hrew : (fun x : ℝ ↦ (isotropicGaussianPDF (1 : ℝ) x) *
      Real.log (isotropicGaussianPDF (1 : ℝ) x)) =
      fun x ↦ (-(Module.finrank ℝ ℝ : ℝ) / 2 * Real.log (2 * Real.pi * 1)) *
        isotropicGaussianPDF (1 : ℝ) x -
        (2 * (1 : ℝ))⁻¹ * (‖x‖ ^ 2 * isotropicGaussianPDF (1 : ℝ) x) := funext fun x ↦ by
    rw [isotropicGaussianPDF_apply zero_lt_one,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_rpow (by positivity), Real.log_exp]; ring
  have hint : Integrable (fun x : ℝ ↦ (isotropicGaussianPDF (1 : ℝ) x) *
      Real.log (isotropicGaussianPDF (1 : ℝ) x)) volume := by
    rw [hrew]
    exact (hg.1.integrable.const_mul _).sub (hg.2.const_mul _)
  have h2 : stamDefect (dilateDensity 2 (isotropicGaussianPDF (1 : ℝ) : ℝ → ℝ)) = 1 := by
    rw [stamDefect_dilateDensity zero_lt_two (isProbabilityDensity_isotropicGaussianPDF zero_lt_one)
      ((contDiff_isotropicGaussianPDF (1 : ℝ) (k := 1)).differentiable one_ne_zero).continuous
      hint, h1]
  exact ⟨h1, h2⟩

end Witnesses

end InformationTheory
