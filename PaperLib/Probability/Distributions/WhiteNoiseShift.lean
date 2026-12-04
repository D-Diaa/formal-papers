/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralEquation.ClassicalVolterra
public import PaperLib.Probability.Distributions.CameronMartinShift
public import PaperLib.Probability.FunctionalLimit.Donsker

import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# White-Noise Shift Experiments and Exact Gaussian Differential Privacy on Path Space

This module develops the continuous-path white-noise shift experiment on $C([0, 1], \mathbb{R})$
and identifies its Neyman–Pearson trade-off function with the exact Gaussian trade-off curve
$G_{\|g - f\|_{L^2([0, 1])}}$ via the Cameron–Martin theorem for the integrated Brownian
covariance operator:

1. **Trade-off invariance under measurable embeddings**:
   `ProbabilityTheory.tradeOff_map_measurableEmbedding` proves
   `tradeOff (P₀.map ι) (P₁.map ι) α = tradeOff P₀ P₁ α` for every `MeasurableEmbedding ι`.
2. **Continuous Volterra operator and path-space embedding into $L^2([0, 1])$**:
   `ProbabilityTheory.volterraContinuousCLM` maps `f : Lp ℝ 2 unitIccMeasure` to the continuous
   primitive $t \mapsto \int_0^t f(s)\,ds$, and `ProbabilityTheory.continuousUnitIntervalToLpL2`
   embeds $C([0, 1], \mathbb{R})$ injectively and continuously into `Lp ℝ 2 unitIccMeasure` as a
   measurable embedding factoring `volterraL2CLM ℝ`.
3. **White-noise covariance operator and Cameron–Martin isometry**:
   `ProbabilityTheory.whiteNoiseCovarianceOp := V ∘L V†` is positive, trace-class, injective, and
   satisfies `V = CFC.sqrt K ∘L U` for a unitary equivalence `U`, showing that
   `range V = cameronMartinSubmodule K` isometrically from $L^2([0, 1])$.
4. **White-noise shift model and exact Gaussian Differential Privacy**:
   `ProbabilityTheory.whiteNoiseShiftMeasure f` translates `stdWienerMeasure` by
   `volterraContinuousCLM f`, pushes forward under `continuousUnitIntervalToLpL2` to
   `hilbertGaussian (volterraL2CLM ℝ f) whiteNoiseCovarianceOp`, and has exact trade-off
   `gaussianTradeOff ‖g - f‖ α`.

## Main declarations

- `ProbabilityTheory.tradeOff_map_measurableEmbedding`
- `ProbabilityTheory.volterraContinuousCLM`, `ProbabilityTheory.continuousUnitIntervalToLpL2`,
  `ProbabilityTheory.continuousUnitIntervalToLpL2_volterraContinuousCLM`,
  `ProbabilityTheory.injective_continuousUnitIntervalToLpL2`,
  `ProbabilityTheory.measurableEmbedding_continuousUnitIntervalToLpL2`
- `ProbabilityTheory.whiteNoiseCovarianceOp`, `ProbabilityTheory.isPositive_whiteNoiseCovarianceOp`,
  `ProbabilityTheory.whiteNoiseCovarianceOp_mem_traceClass`,
  `ProbabilityTheory.ker_volterraL2CLM_eq_bot`,
  `ProbabilityTheory.ker_adjoint_volterraL2CLM_eq_bot`,
  `ProbabilityTheory.volterraL2CLM_eq_sqrt_comp_unitary`,
  `ProbabilityTheory.volterraL2CLM_mem_cameronMartinSubmodule`,
  `ProbabilityTheory.cameronMartinNorm_volterraL2CLM`,
  `ProbabilityTheory.cameronMartinInner_volterraL2CLM`
- `ProbabilityTheory.whiteNoiseShiftMeasure`,
  `ProbabilityTheory.map_continuousUnitIntervalToLpL2_stdWienerMeasure`,
  `ProbabilityTheory.map_continuousUnitIntervalToLpL2_whiteNoiseShiftMeasure`,
  `ProbabilityTheory.tradeOff_whiteNoiseShiftMeasure`,
  `ProbabilityTheory.isGaussianDP_whiteNoiseShift`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BoundedContinuousFunction ENNReal NNReal InnerProductSpace RealInnerProductSpace
  Topology Complex unitInterval

namespace ProbabilityTheory

/-! ### 1. Trade-off invariance under measurable embeddings -/

section MeasurableEmbeddingInvariance

/-- **Trade-off invariance under measurable embeddings**: pushing two probability measures
forward along a `MeasurableEmbedding ι` preserves the Neyman–Pearson trade-off function at
every significance level `α : ℝ`. -/
theorem tradeOff_map_measurableEmbedding {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {ι : X → Y} (hι : MeasurableEmbedding ι) (α : ℝ) :
    tradeOff (P₀.map ι) (P₁.map ι) α = tradeOff P₀ P₁ α := by
  have _ : IsProbabilityMeasure (P₀.map ι) :=
    (Measure.isProbabilityMeasure_map_iff hι.measurable.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (P₁.map ι) :=
    (Measure.isProbabilityMeasure_map_iff hι.measurable.aemeasurable).2 inferInstance
  refine le_antisymm ?_ (tradeOff_le_tradeOff_map P₀ P₁ hι.measurable α)
  rcases lt_or_ge α 0 with hα | hα
  · rw [tradeOff_of_neg (P₀.map ι) (P₁.map ι) hα, tradeOff_of_neg P₀ P₁ hα]
  · have hne : ((fun φ ↦ 1 - testPower φ P₁) ''
        {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ α}).Nonempty := by
      refine ⟨1 - testPower (0 : X → ℝ) P₁, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, ?_⟩,
        rfl⟩
      simpa [testPower_zero_left] using hα
    refine le_csInf hne ?_
    rintro _ ⟨φ, ⟨hφ, hP₀⟩, rfl⟩
    let ψ : Y → ℝ := Function.extend ι φ (fun _ ↦ 0)
    have hψ_meas : Measurable ψ := hι.measurable_extend hφ.measurable measurable_const
    have hψ_icc : ∀ y, ψ y ∈ Icc (0 : ℝ) 1 := by
      intro y
      by_cases hy : y ∈ Set.range ι
      · rcases hy with ⟨x, rfl⟩
        simpa [ψ, hι.injective.extend_apply] using hφ.mem_Icc x
      · simp [ψ, Function.extend_apply' _ _ _ hy]
    have hψ : IsRandomizedTest ψ := isRandomizedTest_iff.2 ⟨hψ_meas, hψ_icc⟩
    have hpow (P : Measure X) : testPower ψ (P.map ι) = testPower φ P := by
      rw [testPower_def, testPower_def,
        integral_map hι.measurable.aemeasurable hψ_meas.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      exact hι.injective.extend_apply φ (fun _ ↦ 0) x
    have hle := tradeOff_le_one_sub_testPower (P₀.map ι) (P₁.map ι) (α := α) hψ
      (by rw [hpow P₀]; exact hP₀)
    rw [hpow P₁] at hle
    exact hle

end MeasurableEmbeddingInvariance

/-! ### 2. Continuous Volterra operator and `C(unitInterval, ℝ)` ↪ `L²([0, 1])` -/

section VolterraContinuousAndEmbedding

private lemma unitIccMeasure_eq : unitIccMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl

private lemma unitIccMeasure_real_univ : unitIccMeasure.real univ = 1 := by
  rw [unitIccMeasure_eq, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma ae_mem_unitIcc : ∀ᵐ x ∂unitIccMeasure, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private lemma integrable_lp_unitIcc (f : Lp ℝ 2 unitIccMeasure) :
    Integrable f unitIccMeasure :=
  (Lp.memLp f).integrable one_le_two

private lemma intervalIntegrable_lp_unitIcc (f : Lp ℝ 2 unitIccMeasure) (t : unitInterval) :
    IntervalIntegrable f volume 0 (t : ℝ) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1).2
    ((integrable_lp_unitIcc f).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right t.2.2))
        le_rfl))

private lemma integral_abs_lp_le_norm (f : Lp ℝ 2 unitIccMeasure) :
    ∫ s, |f s| ∂unitIccMeasure ≤ ‖f‖ := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ) (μ := unitIccMeasure)) (Lp.memLp f).abs
  have hnorm_sq : ∫ s, (f s) ^ 2 ∂unitIccMeasure = ‖f‖ ^ 2 := by
    have h' : ‖f‖ ^ 2 = ∫ s, ⟪f s, f s⟫_ℝ ∂unitIccMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine Eq.trans ?_ h'.symm
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp [sq]
  simp only [Pi.abs_apply, one_mul, one_pow, integral_const, unitIccMeasure_real_univ,
    smul_eq_mul, mul_one, sq_abs, hnorm_sq] at hcs
  exact (sq_le_sq₀ (integral_nonneg fun _ ↦ abs_nonneg _) (norm_nonneg f)).1 hcs

private lemma continuous_volterraPrimitive (f : Lp ℝ 2 unitIccMeasure) :
    Continuous (fun t : unitInterval ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s) := by
  let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator f
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrable_lp_unitIcc f)
  have hcont : Continuous (fun b : ℝ ↦ ∫ s in (0 : ℝ)..b, g s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_int.intervalIntegrable) 0
  refine (hcont.comp continuous_subtype_val).congr fun t ↦ ?_
  refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
  have hsub : uIoc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le t.2.1]
    exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right t.2.2)
  exact Set.indicator_of_mem (hsub hs) f

private lemma volterraPrimitive_add (f g : Lp ℝ 2 unitIccMeasure) (t : unitInterval) :
    ∫ s in (0 : ℝ)..(t : ℝ), (f + g : Lp ℝ 2 unitIccMeasure) s =
      (∫ s in (0 : ℝ)..(t : ℝ), f s) + ∫ s in (0 : ℝ)..(t : ℝ), g s := by
  have hae : (f + g : Lp ℝ 2 unitIccMeasure) =ᵐ[volume.restrict (uIoc (0 : ℝ) (t : ℝ))]
      fun s ↦ f s + g s := by
    refine ae_mono (Measure.restrict_mono ?_ le_rfl) (Lp.coeFn_add f g)
    rw [Set.uIoc_of_le t.2.1]
    exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right t.2.2)
  have hae' : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) (t : ℝ) →
      (f + g : Lp ℝ 2 unitIccMeasure) s = f s + g s :=
    (ae_restrict_iff' measurableSet_uIoc).1 hae
  rw [intervalIntegral.integral_congr_ae hae']
  exact intervalIntegral.integral_add (intervalIntegrable_lp_unitIcc f t)
    (intervalIntegrable_lp_unitIcc g t)

private lemma volterraPrimitive_smul (c : ℝ) (f : Lp ℝ 2 unitIccMeasure) (t : unitInterval) :
    ∫ s in (0 : ℝ)..(t : ℝ), (c • f : Lp ℝ 2 unitIccMeasure) s =
      c * ∫ s in (0 : ℝ)..(t : ℝ), f s := by
  have hae : (c • f : Lp ℝ 2 unitIccMeasure) =ᵐ[volume.restrict (uIoc (0 : ℝ) (t : ℝ))]
      fun s ↦ c * f s := by
    refine ae_mono (Measure.restrict_mono ?_ le_rfl) (Lp.coeFn_smul c f)
    rw [Set.uIoc_of_le t.2.1]
    exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right t.2.2)
  have hae' : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) (t : ℝ) →
      (c • f : Lp ℝ 2 unitIccMeasure) s = c * f s :=
    (ae_restrict_iff' measurableSet_uIoc).1 hae
  rw [intervalIntegral.integral_congr_ae hae', intervalIntegral.integral_const_mul]

private def volterraContinuousMap (f : Lp ℝ 2 unitIccMeasure) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s, continuous_volterraPrimitive f⟩

private lemma norm_volterraContinuousMap_le (f : Lp ℝ 2 unitIccMeasure) :
    ‖volterraContinuousMap f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun t ↦ ?_
  calc ‖volterraContinuousMap f t‖
      = ‖∫ s in (0 : ℝ)..(t : ℝ), f s‖ := rfl
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖f s‖ :=
        intervalIntegral.norm_integral_le_integral_norm t.2.1
    _ = ∫ s in Ioc (0 : ℝ) (t : ℝ), |f s| := by
        rw [intervalIntegral.integral_of_le t.2.1]
        simp only [Real.norm_eq_abs]
    _ ≤ ∫ s, |f s| ∂unitIccMeasure := by
        refine integral_mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right t.2.2))
            le_rfl) (.of_forall fun _ ↦ abs_nonneg _) (integrable_lp_unitIcc f).abs
    _ ≤ ‖f‖ := integral_abs_lp_le_norm f

/-- **Continuous Volterra operator** $V_{\mathrm{cont}} : L^2([0, 1]) \to_L C([0, 1], \mathbb{R})$
sending $f \in L^2([0, 1])$ to its continuous primitive $t \mapsto \int_0^t f(s)\,ds$. -/
def volterraContinuousCLM : Lp ℝ 2 unitIccMeasure →L[ℝ] C(unitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := volterraContinuousMap
      map_add' := fun f g ↦ ContinuousMap.ext (volterraPrimitive_add f g)
      map_smul' := fun c f ↦ ContinuousMap.ext (volterraPrimitive_smul c f) }
    1 (fun f ↦ by simpa using norm_volterraContinuousMap_le f)

@[simp, grind =]
theorem volterraContinuousCLM_apply (f : Lp ℝ 2 unitIccMeasure) (t : unitInterval) :
    volterraContinuousCLM f t = ∫ s in (0 : ℝ)..(t : ℝ), f s := by
  rw [volterraContinuousCLM]
  rfl

theorem norm_volterraContinuousCLM_apply_le (f : Lp ℝ 2 unitIccMeasure) :
    ‖volterraContinuousCLM f‖ ≤ ‖f‖ := by
  rw [volterraContinuousCLM]
  exact norm_volterraContinuousMap_le f

private def projIccBCF (γ : C(unitInterval, ℝ)) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ γ (Set.projIcc 0 1 zero_le_one x))
    (γ.continuous.comp continuous_projIcc)
    ‖γ‖
    (fun x ↦ γ.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one x))

private def unitIntervalToBCFCLM : C(unitInterval, ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := projIccBCF
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun γ ↦ by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg γ)).2 fun x ↦ ?_
      exact γ.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one x))

/-- **Canonical path-space embedding** $C([0, 1], \mathbb{R}) \to_L L^2([0, 1])$ sending a
continuous path $\gamma$ to its equivalence class in $L^2([0, 1], dx)$. -/
def continuousUnitIntervalToLpL2 : C(unitInterval, ℝ) →L[ℝ] Lp ℝ 2 unitIccMeasure :=
  (BoundedContinuousFunction.toLp 2 unitIccMeasure ℝ).comp unitIntervalToBCFCLM

theorem coeFn_continuousUnitIntervalToLpL2 (γ : C(unitInterval, ℝ)) :
    (continuousUnitIntervalToLpL2 γ : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun x ↦ γ (Set.projIcc 0 1 zero_le_one x) := by
  rw [continuousUnitIntervalToLpL2]
  exact BoundedContinuousFunction.coeFn_toLp 2 unitIccMeasure ℝ (unitIntervalToBCFCLM γ)

theorem coeFn_continuousUnitIntervalToLpL2_mem (γ : C(unitInterval, ℝ)) :
    ∀ᵐ x ∂unitIccMeasure, ∃ hx : x ∈ Icc (0 : ℝ) 1,
      (continuousUnitIntervalToLpL2 γ : ℝ → ℝ) x = γ ⟨x, hx⟩ := by
  filter_upwards [coeFn_continuousUnitIntervalToLpL2 γ, ae_mem_unitIcc] with x hx hmem
  refine ⟨hmem, ?_⟩
  rw [hx, Set.projIcc_of_mem zero_le_one hmem]

theorem norm_continuousUnitIntervalToLpL2_apply_le (γ : C(unitInterval, ℝ)) :
    ‖continuousUnitIntervalToLpL2 γ‖ ≤ ‖γ‖ := by
  have hsq : ‖continuousUnitIntervalToLpL2 γ‖ ^ 2 ≤ ‖γ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ s, ⟪(continuousUnitIntervalToLpL2 γ : ℝ → ℝ) s,
          (continuousUnitIntervalToLpL2 γ : ℝ → ℝ) s⟫_ℝ ∂unitIccMeasure
        = ∫ s, (γ (Set.projIcc 0 1 zero_le_one s)) ^ 2 ∂unitIccMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_continuousUnitIntervalToLpL2 γ] with s hs
          simp [hs, sq]
      _ ≤ ∫ _ : ℝ, ‖γ‖ ^ 2 ∂unitIccMeasure := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
            (.of_forall fun s ↦ ?_)
          have hbd : |γ (Set.projIcc 0 1 zero_le_one s)| ≤ ‖γ‖ :=
            γ.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one s)
          simpa only [sq_abs] using sq_le_sq' (by linarith [abs_le.1 hbd]) (abs_le.1 hbd).2
      _ = ‖γ‖ ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Factoring the classical Volterra operator through $C([0, 1], \mathbb{R})$:
`continuousUnitIntervalToLpL2 (volterraContinuousCLM f) = volterraL2CLM ℝ f`. -/
theorem continuousUnitIntervalToLpL2_volterraContinuousCLM (f : Lp ℝ 2 unitIccMeasure) :
    continuousUnitIntervalToLpL2 (volterraContinuousCLM f) = volterraL2CLM ℝ f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_continuousUnitIntervalToLpL2_mem (volterraContinuousCLM f),
    coeFn_volterraL2CLM f] with x ⟨hx, hL⟩ hV
  rw [hL, volterraContinuousCLM_apply, hV]

/-- Injectivity of `continuousUnitIntervalToLpL2` on $C([0, 1], \mathbb{R})$. -/
theorem injective_continuousUnitIntervalToLpL2 :
    Function.Injective continuousUnitIntervalToLpL2 := by
  intro γ₁ γ₂ heq
  have hsub : continuousUnitIntervalToLpL2 (γ₁ - γ₂) = 0 := by
    rw [map_sub, heq, sub_self]
  set γ := γ₁ - γ₂
  have hae0 : ∀ᵐ x ∂unitIccMeasure, ∃ hx : x ∈ Icc (0 : ℝ) 1, γ ⟨x, hx⟩ = 0 := by
    filter_upwards [coeFn_continuousUnitIntervalToLpL2_mem γ,
      show (continuousUnitIntervalToLpL2 γ : ℝ → ℝ) =ᵐ[unitIccMeasure] 0 by
        rw [hsub]; exact Lp.coeFn_zero ℝ 2 unitIccMeasure] with x ⟨hx, hval⟩ h0
    exact ⟨hx, hval.symm.trans h0⟩
  ext t
  by_contra hne
  have hcont : ContinuousAt γ t := γ.continuous.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.1 hcont |γ t| (abs_pos.2 (sub_ne_zero.2 hne))
  have hcl : (t : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact t.2
  obtain ⟨x, hx_Ioo, hx_dist⟩ := Metric.mem_closure_iff.1 hcl δ hδ_pos
  have hne_zero : ∀ y ∈ Ioo (0 : ℝ) 1 ∩ Metric.ball (t : ℝ) δ,
      ∀ hy : y ∈ Icc (0 : ℝ) 1, γ ⟨y, hy⟩ ≠ 0 := by
    intro y ⟨_, hy_ball⟩ hy h0
    have hdist : dist (⟨y, hy⟩ : unitInterval) t < δ := by
      rw [Subtype.dist_eq]
      exact hy_ball
    have hlt := hδ hdist
    rw [h0, Real.dist_eq, zero_sub, abs_neg] at hlt
    exact hlt.false
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ Metric.ball (t : ℝ) δ) :=
    isOpen_Ioo.inter Metric.isOpen_ball
  have hnonempty : (Ioo (0 : ℝ) 1 ∩ Metric.ball (t : ℝ) δ).Nonempty :=
    ⟨x, hx_Ioo, Metric.mem_ball_comm.2 hx_dist⟩
  have hpos : 0 < unitIccMeasure (Ioo (0 : ℝ) 1 ∩ Metric.ball (t : ℝ) δ) := by
    rw [unitIccMeasure_eq, Measure.restrict_apply hopen.measurableSet,
      Set.inter_eq_left.2 (Set.inter_subset_left.trans Ioo_subset_Icc_self)]
    exact hopen.measure_pos volume hnonempty
  have hnull : unitIccMeasure (Ioo (0 : ℝ) 1 ∩ Metric.ball (t : ℝ) δ) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hae0)
    rintro ⟨hy_icc, hy_eq⟩
    exact hne_zero y hy hy_icc hy_eq
  exact hpos.ne' hnull

private lemma denseRange_continuousUnitIntervalToLpL2 :
    DenseRange (continuousUnitIntervalToLpL2 : C(unitInterval, ℝ) → Lp ℝ 2 unitIccMeasure) := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hd : DenseRange (BoundedContinuousFunction.toLp (p := (2 : ℝ≥0∞)) unitIccMeasure ℝ :
      (ℝ →ᵇ ℝ) → Lp ℝ 2 unitIccMeasure) :=
    BoundedContinuousFunction.toLp_denseRange ℝ unitIccMeasure ℝ ENNReal.ofNat_ne_top
  refine hd.mono ?_
  rintro _ ⟨g, rfl⟩
  let g₀ : C(unitInterval, ℝ) :=
    ⟨fun t : unitInterval ↦ g (t : ℝ), g.continuous.comp continuous_subtype_val⟩
  refine ⟨g₀, Lp.ext ?_⟩
  filter_upwards [coeFn_continuousUnitIntervalToLpL2_mem g₀,
    BoundedContinuousFunction.coeFn_toLp 2 unitIccMeasure ℝ g] with x ⟨hx, hL⟩ hR
  exact hL.trans hR.symm

/-- `continuousUnitIntervalToLpL2` is a `MeasurableEmbedding` into `Lp ℝ 2 unitIccMeasure`
equipped with any Borel measurable space structure. -/
theorem measurableEmbedding_continuousUnitIntervalToLpL2
    {m : MeasurableSpace (Lp ℝ 2 unitIccMeasure)} [BorelSpace (Lp ℝ 2 unitIccMeasure)] :
    MeasurableEmbedding continuousUnitIntervalToLpL2 :=
  continuousUnitIntervalToLpL2.continuous.measurableEmbedding
    injective_continuousUnitIntervalToLpL2

end VolterraContinuousAndEmbedding

/-! ### 3. White-noise covariance operator and Cameron–Martin isometry -/

section WhiteNoiseCovariance

/-- **White-noise covariance operator** $K := V V^* : L^2([0, 1]) \to_L L^2([0, 1])$,
where $V$ is the classical Volterra operator `volterraL2CLM ℝ`. -/
def whiteNoiseCovarianceOp : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure :=
  volterraL2CLM ℝ ∘L (volterraL2CLM ℝ).adjoint

theorem whiteNoiseCovarianceOp_def :
    whiteNoiseCovarianceOp = volterraL2CLM ℝ ∘L (volterraL2CLM ℝ).adjoint := by
  rw [whiteNoiseCovarianceOp]

theorem whiteNoiseCovarianceOp_apply (f : Lp ℝ 2 unitIccMeasure) :
    whiteNoiseCovarianceOp f = volterraL2CLM ℝ ((volterraL2CLM ℝ).adjoint f) := by
  rw [whiteNoiseCovarianceOp_def]
  rfl

/-- `whiteNoiseCovarianceOp` is positive (`whiteNoiseCovarianceOp.IsPositive`). -/
theorem isPositive_whiteNoiseCovarianceOp : whiteNoiseCovarianceOp.IsPositive := by
  rw [whiteNoiseCovarianceOp_def]
  have h := ContinuousLinearMap.isPositive_adjoint_comp_self (volterraL2CLM ℝ).adjoint
  simpa only [ContinuousLinearMap.adjoint_adjoint] using h

/-- `whiteNoiseCovarianceOp` belongs to the trace-class operator ideal on `L²([0, 1])`. -/
theorem whiteNoiseCovarianceOp_mem_traceClass :
    whiteNoiseCovarianceOp ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 unitIccMeasure) (Lp ℝ 2 unitIccMeasure)).finiteSubmodule := by
  obtain ⟨_, ⟨b⟩⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 unitIccMeasure)
  have hV_hs : (volterraL2CLM ℝ).IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b, volterraL2CLM_def]
    exact hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top b (volterraKernelL2 ℝ)
  have hVstar_hs : (volterraL2CLM ℝ).adjoint.IsHilbertSchmidt := hV_hs.adjoint
  have hfin : whiteNoiseCovarianceOp.nuclearENorm < ∞ := by
    rw [whiteNoiseCovarianceOp_def]
    have h := hVstar_hs.nuclearENorm_adjoint_comp_lt_top hVstar_hs
    simpa only [ContinuousLinearMap.adjoint_adjoint] using h
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

/-- Injectivity of the classical Volterra operator on $L^2([0, 1])$. -/
theorem ker_volterraL2CLM_eq_bot :
    LinearMap.ker (volterraL2CLM ℝ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  have hcont0 : volterraContinuousCLM f = 0 := by
    apply injective_continuousUnitIntervalToLpL2
    rw [continuousUnitIntervalToLpL2_volterraContinuousCLM, hf, map_zero]
  have hint_Iic (a : ℝ) : ∫ s in Iic a, f s ∂unitIccMeasure = 0 := by
    rcases le_or_gt a 0 with ha0 | ha0
    · have hsub : Iic a ∩ Icc (0 : ℝ) 1 ⊆ {0} := fun x ⟨hxa, hx0, _⟩ ↦
        Set.mem_singleton_iff.2 (le_antisymm (hxa.trans ha0) hx0)
      have hzero : unitIccMeasure (Iic a) = 0 := by
        rw [unitIccMeasure_eq, Measure.restrict_apply measurableSet_Iic]
        exact measure_mono_null hsub Real.volume_singleton
      have hres : unitIccMeasure.restrict (Iic a) = 0 := Measure.restrict_eq_zero.2 hzero
      rw [hres, integral_zero_measure]
    · rcases le_or_gt a 1 with ha1 | ha1
      · have hset : Iic a ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) a := by
          ext x
          simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨hxa, hx0, _⟩ ↦ ⟨hx0, hxa⟩, fun ⟨hx0, hxa⟩ ↦ ⟨hxa, hx0, hxa.trans ha1⟩⟩
        have hIic : unitIccMeasure.restrict (Iic a) = volume.restrict (Icc (0 : ℝ) a) := by
          rw [unitIccMeasure_eq, Measure.restrict_restrict measurableSet_Iic, hset]
        rw [hIic, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha0.le]
        exact DFunLike.congr_fun hcont0 ⟨a, ha0.le, ha1⟩
      · have hset : Iic a ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 :=
          Set.inter_eq_right.2 fun x ⟨_, hx1⟩ ↦ hx1.trans ha1.le
        have hIic : unitIccMeasure.restrict (Iic a) = volume.restrict (Icc (0 : ℝ) 1) := by
          rw [unitIccMeasure_eq, Measure.restrict_restrict measurableSet_Iic, hset]
        rw [hIic, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        exact DFunLike.congr_fun hcont0 1
  have hgen : (Real.measurableSpace : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (Set.range (Set.Iic : ℝ → Set ℝ)) :=
    borel_eq_generateFrom_Iic ℝ
  have hpi : IsPiSystem (Set.range (Set.Iic : ℝ → Set ℝ)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨min a b, Set.Iic_inter_Iic.symm⟩
  have hcover : ⋃ n : ℕ, Iic (n : ℝ) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun x ↦ ⟨Nat.ceil (max x 0),
      (le_max_left x 0).trans (Nat.le_ceil _)⟩
  have hae0 : (f : ℝ → ℝ) =ᵐ[unitIccMeasure] 0 :=
    TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem hgen hpi
      (fun n : ℕ ↦ Iic (n : ℝ)) (fun n ↦ ⟨n, rfl⟩) hcover
      (fun _ ↦ (integrable_lp_unitIcc f).integrableOn)
      (by rintro _ ⟨a, rfl⟩; exact hint_Iic a)
  exact Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 unitIccMeasure).symm)

/-- Injectivity of the adjoint Volterra operator on $L^2([0, 1])$. -/
theorem ker_adjoint_volterraL2CLM_eq_bot :
    LinearMap.ker ((volterraL2CLM ℝ).adjoint :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  have hconj := congrArg (fun T ↦ T f) (unitIccRevLIE_conj_volterraL2CLM ℝ)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, hf] at hconj
  have hV : volterraL2CLM ℝ ((unitIccRevLIE ℝ).symm f) = 0 :=
    (unitIccRevLIE ℝ).injective (hconj.trans (map_zero _).symm)
  have hker : (unitIccRevLIE ℝ).symm f ∈
      LinearMap.ker (volterraL2CLM ℝ : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) := hV
  rw [ker_volterraL2CLM_eq_bot, Submodule.mem_bot] at hker
  exact (unitIccRevLIE ℝ).symm.injective (hker.trans (map_zero _).symm)

/-- **Polar factorization of the Volterra operator**: `volterraL2CLM ℝ = CFC.sqrt K ∘L U` for a
unitary equivalence `U : L²([0, 1]) ≃ₗᵢ[ℝ] L²([0, 1])`. -/
theorem volterraL2CLM_eq_sqrt_comp_unitary :
    ∃ U : Lp ℝ 2 unitIccMeasure ≃ₗᵢ[ℝ] Lp ℝ 2 unitIccMeasure,
      volterraL2CLM ℝ =
        CFC.sqrt whiteNoiseCovarianceOp ∘L
          (U : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure) := by
  let V := volterraL2CLM ℝ
  have hV_inj : Function.Injective V := LinearMap.ker_eq_bot.1 ker_volterraL2CLM_eq_bot
  have hnorm : ∀ x, ‖V.polarFactor x‖ = ‖x‖ := V.norm_polarFactor_apply_of_injective hV_inj
  have hrange : V.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure,
      ContinuousLinearMap.orthogonal_range]
    exact ker_adjoint_volterraL2CLM_eq_bot
  have hcomp1 : V.polarFactor ∘L ContinuousLinearMap.adjoint V.polarFactor = 1 := by
    rw [V.polarFactor_comp_adjoint_polarFactor]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [one_apply_eq_self]
    exact Submodule.starProjection_eq_self_iff.2 (hrange.symm ▸ Submodule.mem_top)
  have hcomp2 : ContinuousLinearMap.adjoint V.polarFactor ∘L V.polarFactor = 1 := by
    rw [V.adjoint_polarFactor_comp_polarFactor]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [one_apply_eq_self]
    exact Submodule.starProjection_eq_self_iff.2
      (by
        rw [LinearMap.ker_eq_bot.2 hV_inj, Submodule.bot_orthogonal_eq_top]
        exact Submodule.mem_top)
  let U : Lp ℝ 2 unitIccMeasure ≃ₗᵢ[ℝ] Lp ℝ 2 unitIccMeasure :=
    { toFun := V.polarFactor
      invFun := ContinuousLinearMap.adjoint V.polarFactor
      left_inv := fun x ↦ congrArg (fun T ↦ T x) hcomp2
      right_inv := fun y ↦ congrArg (fun T ↦ T y) hcomp1
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun c x ↦ map_smul _ c x
      norm_map' := hnorm }
  refine ⟨U, ContinuousLinearMap.ext fun x ↦ ?_⟩
  have hmod : (ContinuousLinearMap.adjoint V).modulus = CFC.sqrt whiteNoiseCovarianceOp := by
    rw [ContinuousLinearMap.modulus_eq_sqrt, ContinuousLinearMap.adjoint_adjoint,
      whiteNoiseCovarianceOp_def]
  have h := congrArg (fun T ↦ T x) V.modulus_adjoint_comp_polarFactor
  rw [hmod] at h
  exact h.symm

private lemma ker_sqrt_whiteNoiseCovarianceOp_eq_bot :
    LinearMap.ker (CFC.sqrt whiteNoiseCovarianceOp).toLinearMap = ⊥ := by
  rw [ker_sqrt_eq_ker_of_isPositive isPositive_whiteNoiseCovarianceOp, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, whiteNoiseCovarianceOp_apply] at hf
  have h1 : (volterraL2CLM ℝ).adjoint f ∈
      LinearMap.ker (volterraL2CLM ℝ : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) := hf
  rw [ker_volterraL2CLM_eq_bot, Submodule.mem_bot] at h1
  have h2 : f ∈ LinearMap.ker ((volterraL2CLM ℝ).adjoint :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) := h1
  rwa [ker_adjoint_volterraL2CLM_eq_bot, Submodule.mem_bot] at h2

/-- Every Volterra primitive `volterraL2CLM ℝ f` belongs to the Cameron–Martin space of
`whiteNoiseCovarianceOp`. -/
theorem volterraL2CLM_mem_cameronMartinSubmodule (f : Lp ℝ 2 unitIccMeasure) :
    volterraL2CLM ℝ f ∈ cameronMartinSubmodule whiteNoiseCovarianceOp := by
  obtain ⟨U, hU⟩ := volterraL2CLM_eq_sqrt_comp_unitary
  refine ⟨U f, ?_⟩
  have h := congrArg (fun T ↦ T f) hU
  exact h.symm

/-- Exact isometry between $L^2([0, 1])$ and the Cameron–Martin space of `whiteNoiseCovarianceOp`:
`cameronMartinNorm whiteNoiseCovarianceOp (volterraL2CLM ℝ f) = ‖f‖`. -/
theorem cameronMartinNorm_volterraL2CLM (f : Lp ℝ 2 unitIccMeasure) :
    cameronMartinNorm whiteNoiseCovarianceOp (volterraL2CLM ℝ f) = ‖f‖ := by
  obtain ⟨U, hU⟩ := volterraL2CLM_eq_sqrt_comp_unitary
  have hV : volterraL2CLM ℝ f = CFC.sqrt whiteNoiseCovarianceOp (U f) :=
    congrArg (fun T ↦ T f) hU
  have horth : U f ∈ (LinearMap.ker (CFC.sqrt whiteNoiseCovarianceOp).toLinearMap)ᗮ := by
    rw [ker_sqrt_whiteNoiseCovarianceOp_eq_bot, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  rw [hV, cameronMartinNorm_apply_sqrt_of_mem_orthogonal whiteNoiseCovarianceOp horth, U.norm_map]

/-- Exact inner-product isometry on the Cameron–Martin space of `whiteNoiseCovarianceOp`:
`cameronMartinInner whiteNoiseCovarianceOp (volterraL2CLM ℝ f) (volterraL2CLM ℝ g) = ⟪f, g⟫_ℝ`. -/
theorem cameronMartinInner_volterraL2CLM (f g : Lp ℝ 2 unitIccMeasure) :
    cameronMartinInner whiteNoiseCovarianceOp (volterraL2CLM ℝ f) (volterraL2CLM ℝ g) =
      ⟪f, g⟫_ℝ := by
  obtain ⟨U, hU⟩ := volterraL2CLM_eq_sqrt_comp_unitary
  have hVf : volterraL2CLM ℝ f = CFC.sqrt whiteNoiseCovarianceOp (U f) :=
    congrArg (fun T ↦ T f) hU
  have hVg : volterraL2CLM ℝ g = CFC.sqrt whiteNoiseCovarianceOp (U g) :=
    congrArg (fun T ↦ T g) hU
  have horth (x : Lp ℝ 2 unitIccMeasure) :
      U x ∈ (LinearMap.ker (CFC.sqrt whiteNoiseCovarianceOp).toLinearMap)ᗮ := by
    rw [ker_sqrt_whiteNoiseCovarianceOp_eq_bot, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  rw [cameronMartinInner_def, hVf, hVg,
    cameronMartinSqrtInv_apply_sqrt_of_mem_orthogonal whiteNoiseCovarianceOp (horth f),
    cameronMartinSqrtInv_apply_sqrt_of_mem_orthogonal whiteNoiseCovarianceOp (horth g),
    U.inner_map_map]

end WhiteNoiseCovariance

/-! ### 4. Additive white-noise shift model on `C(unitInterval, ℝ)` and exact GDP -/

section WhiteNoiseShiftModel

/-- `Lp ℝ 2 unitIccMeasure` is second-countable, inherited from the dense continuous image of
the Polish space `C(unitInterval, ℝ)`. -/
theorem secondCountableTopology_lp_two_unitIcc :
    SecondCountableTopology (Lp ℝ 2 unitIccMeasure) := by
  have _ : TopologicalSpace.SeparableSpace (Lp ℝ 2 unitIccMeasure) :=
    denseRange_continuousUnitIntervalToLpL2.separableSpace
      continuousUnitIntervalToLpL2.continuous
  infer_instance

local instance instSecondCountableTopologyLpUnitIcc :
    SecondCountableTopology (Lp ℝ 2 unitIccMeasure) :=
  secondCountableTopology_lp_two_unitIcc

/-- **Additive white-noise shift measure** on $C([0, 1], \mathbb{R})$ with drift
$f \in L^2([0, 1])$: the pushforward of `stdWienerMeasure` under translation by the continuous
Volterra primitive `volterraContinuousCLM f`. -/
def whiteNoiseShiftMeasure (f : Lp ℝ 2 unitIccMeasure) : Measure C(unitInterval, ℝ) :=
  (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (· + volterraContinuousCLM f)

theorem whiteNoiseShiftMeasure_def (f : Lp ℝ 2 unitIccMeasure) :
    whiteNoiseShiftMeasure f =
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (· + volterraContinuousCLM f) := by
  rw [whiteNoiseShiftMeasure]

instance isProbabilityMeasure_whiteNoiseShiftMeasure (f : Lp ℝ 2 unitIccMeasure) :
    IsProbabilityMeasure (whiteNoiseShiftMeasure f) := by
  rw [whiteNoiseShiftMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_id.add continuous_const).measurable.aemeasurable).2 inferInstance

@[simp, grind =]
theorem whiteNoiseShiftMeasure_zero :
    whiteNoiseShiftMeasure 0 = (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  rw [whiteNoiseShiftMeasure_def, map_zero]
  simp only [add_zero, Measure.map_id']

private lemma inner_continuousUnitIntervalToLpL2 (γ g : C(unitInterval, ℝ)) :
    ⟪continuousUnitIntervalToLpL2 γ, continuousUnitIntervalToLpL2 g⟫_ℝ =
      ∫ t in (0 : ℝ)..1,
        γ (Set.projIcc 0 1 zero_le_one t) * g (Set.projIcc 0 1 zero_le_one t) := by
  rw [L2.inner_def]
  have hcongr : (fun x : ℝ ↦
      ⟪(continuousUnitIntervalToLpL2 γ : ℝ → ℝ) x,
        (continuousUnitIntervalToLpL2 g : ℝ → ℝ) x⟫_ℝ) =ᵐ[unitIccMeasure]
      fun x ↦ γ (Set.projIcc 0 1 zero_le_one x) * g (Set.projIcc 0 1 zero_le_one x) := by
    filter_upwards [coeFn_continuousUnitIntervalToLpL2 γ, coeFn_continuousUnitIntervalToLpL2 g]
      with x hγ hg
    simp only [hγ, hg, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hcongr, unitIccMeasure_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma inner_whiteNoiseCovarianceOp_continuousUnitIntervalToLpL2
    (g : C(unitInterval, ℝ)) :
    ⟪whiteNoiseCovarianceOp (continuousUnitIntervalToLpL2 g),
        continuousUnitIntervalToLpL2 g⟫_ℝ =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        g (Set.projIcc 0 1 zero_le_one s) * g (Set.projIcc 0 1 zero_le_one t) * min s t := by
  let h := continuousUnitIntervalToLpL2 g
  let φ : ℝ → ℝ := fun s ↦ g (Set.projIcc 0 1 zero_le_one s)
  have hφ_cont : Continuous φ := g.continuous.comp continuous_projIcc
  have hφ_bd (s : ℝ) : |φ s| ≤ ‖g‖ := g.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one s)
  have hadj : ⟪whiteNoiseCovarianceOp h, h⟫_ℝ =
      ∫ x, ((volterraL2CLM ℝ).adjoint h : ℝ → ℝ) x *
        ((volterraL2CLM ℝ).adjoint h : ℝ → ℝ) x ∂unitIccMeasure := by
    rw [whiteNoiseCovarianceOp_apply, ← ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
  have hslice : ∀ᵐ x ∂unitIccMeasure,
      ((volterraL2CLM ℝ).adjoint h : ℝ → ℝ) x =
        ∫ s, (if x ≤ s then φ s else 0) ∂unitIccMeasure := by
    filter_upwards [coeFn_adjoint_volterraL2CLM h, ae_mem_unitIcc] with x hx_adj hx
    rw [hx_adj]
    have hae : (h : ℝ → ℝ) =ᵐ[volume.restrict (uIoc x 1)] φ := by
      refine ae_mono (Measure.restrict_mono ?_ le_rfl) (coeFn_continuousUnitIntervalToLpL2 g)
      rw [Set.uIoc_of_le hx.2]
      exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hx.1)
    have hint_eq : ∫ s in x..(1 : ℝ), h s = ∫ s in x..(1 : ℝ), φ s :=
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hae)
    rw [hint_eq]
    have hfun : (fun s : ℝ ↦ if x ≤ s then φ s else 0) = (Ici x).indicator φ := by
      ext s
      simp [Set.indicator, mem_Ici]
    have hset : Icc (0 : ℝ) 1 ∩ Ici x = Icc x 1 := by
      ext s
      simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun ⟨⟨_, hs1⟩, hxs⟩ ↦ ⟨hxs, hs1⟩, fun ⟨hxs, hs1⟩ ↦ ⟨⟨hx.1.trans hxs, hs1⟩, hxs⟩⟩
    rw [hfun, unitIccMeasure_eq, setIntegral_indicator measurableSet_Ici, hset,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2]
  have hprod_slice :
      (fun x ↦ ((volterraL2CLM ℝ).adjoint h : ℝ → ℝ) x *
        ((volterraL2CLM ℝ).adjoint h : ℝ → ℝ) x) =ᵐ[unitIccMeasure]
      fun x ↦ ∫ p : ℝ × ℝ, (if x ≤ p.1 ∧ x ≤ p.2 then φ p.1 * φ p.2 else 0)
        ∂(unitIccMeasure.prod unitIccMeasure) := by
    filter_upwards [hslice] with x hx
    rw [hx, ← integral_prod_mul (μ := unitIccMeasure) (ν := unitIccMeasure)
      (fun s ↦ if x ≤ s then φ s else 0) (fun t ↦ if x ≤ t then φ t else 0)]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases h1 : x ≤ p.1 <;> by_cases h2 : x ≤ p.2 <;> simp [h1, h2]
  have hF_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦
      if q.1 ≤ q.2.1 ∧ q.1 ≤ q.2.2 then φ q.2.1 * φ q.2.2 else 0) :=
    Measurable.ite
      ((measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le measurable_fst (measurable_snd.comp measurable_snd)))
      ((hφ_cont.measurable.comp (measurable_fst.comp measurable_snd)).mul
        (hφ_cont.measurable.comp (measurable_snd.comp measurable_snd)))
      measurable_const
  have hF_int : Integrable (fun q : ℝ × ℝ × ℝ ↦
      if q.1 ≤ q.2.1 ∧ q.1 ≤ q.2.2 then φ q.2.1 * φ q.2.2 else 0)
      (unitIccMeasure.prod (unitIccMeasure.prod unitIccMeasure)) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (‖g‖ * ‖g‖) (.of_forall fun q ↦ ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hφ_bd q.2.1) (hφ_bd q.2.2) (abs_nonneg _) (norm_nonneg g)
    · rw [norm_zero]
      exact mul_nonneg (norm_nonneg g) (norm_nonneg g)
  have hswap : ∫ x, ∫ p : ℝ × ℝ, (if x ≤ p.1 ∧ x ≤ p.2 then φ p.1 * φ p.2 else 0)
        ∂(unitIccMeasure.prod unitIccMeasure) ∂unitIccMeasure =
      ∫ p : ℝ × ℝ, ∫ x, (if x ≤ p.1 ∧ x ≤ p.2 then φ p.1 * φ p.2 else 0)
        ∂unitIccMeasure ∂(unitIccMeasure.prod unitIccMeasure) :=
    integral_integral_swap hF_int
  have ae_mem_prod : ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure),
      p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
    ((Measure.quasiMeasurePreserving_fst (μ := unitIccMeasure)
      (ν := unitIccMeasure)).tendsto_ae.eventually ae_mem_unitIcc).and
      ((Measure.quasiMeasurePreserving_snd (μ := unitIccMeasure)
        (ν := unitIccMeasure)).tendsto_ae.eventually ae_mem_unitIcc)
  have hinner_eval :
      (fun p : ℝ × ℝ ↦ ∫ x, (if x ≤ p.1 ∧ x ≤ p.2 then φ p.1 * φ p.2 else 0)
        ∂unitIccMeasure) =ᵐ[unitIccMeasure.prod unitIccMeasure]
      fun p : ℝ × ℝ ↦ φ p.1 * φ p.2 * min p.1 p.2 := by
    filter_upwards [ae_mem_prod] with p ⟨hp1, hp2⟩
    have hm_icc : min p.1 p.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min hp1.1 hp2.1, min_le_of_left_le hp1.2⟩
    have hpt (x : ℝ) : (if x ≤ p.1 ∧ x ≤ p.2 then φ p.1 * φ p.2 else 0) =
        (φ p.1 * φ p.2) * (if x ≤ min p.1 p.2 then (1 : ℝ) else 0) := by
      by_cases hx : x ≤ min p.1 p.2
      · have hx' : x ≤ p.1 ∧ x ≤ p.2 := le_min_iff.1 hx
        simp [hx, hx']
      · have hx' : ¬ (x ≤ p.1 ∧ x ≤ p.2) := fun h ↦ hx (le_min h.1 h.2)
        simp [hx, hx']
    simp_rw [hpt, integral_const_mul]
    have hfun : (fun x : ℝ ↦ if x ≤ min p.1 p.2 then (1 : ℝ) else 0) =
        (Iic (min p.1 p.2)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      simp [Set.indicator, mem_Iic]
    have hset : Iic (min p.1 p.2) ∩ Icc (0 : ℝ) 1 = Icc 0 (min p.1 p.2) := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨hx1, hx2, _⟩ ↦ ⟨hx2, hx1⟩, fun ⟨hx2, hx1⟩ ↦ ⟨hx1, hx2, hx1.trans hm_icc.2⟩⟩
    rw [hfun, unitIccMeasure_eq, setIntegral_indicator measurableSet_Iic, inter_comm, hset,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm_icc.1,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hΨ_meas : Measurable (fun p : ℝ × ℝ ↦ φ p.1 * φ p.2 * min p.1 p.2) :=
    ((hφ_cont.measurable.comp measurable_fst).mul
      (hφ_cont.measurable.comp measurable_snd)).mul (measurable_fst.min measurable_snd)
  have hΨ_int : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * φ p.2 * min p.1 p.2)
      (unitIccMeasure.prod unitIccMeasure) := by
    refine Integrable.of_bound hΨ_meas.aestronglyMeasurable (‖g‖ * ‖g‖) ?_
    filter_upwards [ae_mem_prod] with p ⟨hp1, hp2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_min hp1.1 hp2.1)]
    have hmin_le : min p.1 p.2 ≤ 1 := min_le_of_left_le hp1.2
    calc |φ p.1| * |φ p.2| * min p.1 p.2
        ≤ (‖g‖ * ‖g‖) * 1 := mul_le_mul (mul_le_mul (hφ_bd p.1) (hφ_bd p.2) (abs_nonneg _)
          (norm_nonneg g)) hmin_le (le_min hp1.1 hp2.1) (mul_nonneg (norm_nonneg g) (norm_nonneg g))
      _ = ‖g‖ * ‖g‖ := mul_one _
  rw [hadj, integral_congr_ae hprod_slice, hswap, integral_congr_ae hinner_eval,
    integral_prod _ hΨ_int, unitIccMeasure_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← unitIccMeasure_eq, unitIccMeasure_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private def riemannUnitPt (n : ℕ) (k : Fin (n + 1)) : unitInterval :=
  ⟨(k : ℝ) / (n + 1 : ℝ),
    div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast k.isLt.le) (by positivity)⟩

private lemma tendsto_riemannSum_oneD (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) * ∑ k : Fin (n + 1), ψ ((k : ℝ) / (n + 1 : ℝ)))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, ψ t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hψ.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (n + 1 : ℝ)
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hstep : 1 / (n + 1 : ℝ) < δ :=
    lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN
  have hsplit : ∫ t in (0 : ℝ)..1, ψ t =
      ∑ k ∈ Finset.range (n + 1), ∫ t in a k..a (k + 1), ψ t := by
    have ha0 : a 0 = 0 := by simp [a]
    have ha1 : a (n + 1) = 1 := by simp [a, div_self hn_pos.ne']
    rw [← ha0, ← ha1]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hψ.intervalIntegrable _ _)).symm
  have hsum_eq : (1 / (n + 1 : ℝ)) * ∑ k : Fin (n + 1), ψ ((k : ℝ) / (n + 1 : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), ψ (a k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ψ ((k : ℝ) / (n + 1 : ℝ))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : a (k + 1) - a k = 1 / (n + 1 : ℝ) := by
      dsimp only [a]
      push_cast
      ring
    rw [hdiff]
  rw [Real.dist_eq, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range (n + 1), ((∫ t in a k..a (k + 1), ψ (a k)) -
          ∫ t in a k..a (k + 1), ψ t)|
      ≤ ∑ k ∈ Finset.range (n + 1), |(∫ t in a k..a (k + 1), ψ (a k)) -
          ∫ t in a k..a (k + 1), ψ t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (n + 1), |∫ t in a k..a (k + 1), (ψ (a k) - ψ t)| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (hψ.intervalIntegrable _ _)]
    _ ≤ ∑ k ∈ Finset.range (n + 1), ∫ t in a k..a (k + 1), |ψ (a k) - ψ t| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hle : a k ≤ a (k + 1) := by
          dsimp only [a]
          gcongr
          linarith
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm hle :
            ‖∫ t in a k..a (k + 1), ψ (a k) - ψ t‖ ≤ _)
    _ ≤ ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), (ε / 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < n + 1 := Finset.mem_range.1 hk
        have hak_mem : a k ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
          div_le_one_of_le₀ (by exact_mod_cast hk_lt.le) hn_pos.le⟩
        have hak1_le : a (k + 1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk_lt) hn_pos.le
        have hle : a k ≤ a (k + 1) := by dsimp only [a]; gcongr; linarith
        refine intervalIntegral.integral_mono_on hle
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (continuous_const.intervalIntegrable _ _) fun t ht ↦ ?_
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨hak_mem.1.trans ht.1, ht.2.trans hak1_le⟩
        have hdist : dist t (a k) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
          calc t - a k ≤ a (k + 1) - a k := sub_le_sub_right ht.2 _
            _ = 1 / (n + 1 : ℝ) := by dsimp only [a]; push_cast; ring
            _ < δ := hstep
        have hlt := hδ t ht_mem (a k) hak_mem hdist
        rw [Real.dist_eq, abs_sub_comm] at hlt
        exact hlt.le
    _ = ε / 2 := by
        have hsum_int : ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), (ε / 2) =
            ∫ _ in (0 : ℝ)..1, (ε / 2) := by
          have ha0 : a 0 = 0 := by simp [a]
          have ha1 : a (n + 1) = 1 := by simp [a, div_self hn_pos.ne']
          rw [← ha0, ← ha1]
          exact intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦
            continuous_const.intervalIntegrable _ _
        rw [hsum_int, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    _ < ε := half_lt_self hε

private lemma tendsto_riemannSum_twoD_continuous (Ψ : ℝ × ℝ → ℝ) (hΨ_cont : Continuous Ψ)
    (C : ℝ) (hΨ_bd : ∀ p, |Ψ p| ≤ C) :
    Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) ^ 2 *
        ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          Ψ ((j : ℝ) / (n + 1 : ℝ), (k : ℝ) / (n + 1 : ℝ)))
      atTop (𝓝 (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Ψ (s, t))) := by
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hΨ_bd (0, 0))
  have hcont_seg (u v : ℝ) (huv : u ≤ v) : Continuous (fun s : ℝ ↦ ∫ t in u..v, Ψ (s, t)) := by
    have heq (s : ℝ) : ∫ t in u..v, Ψ (s, t) = ∫ t, Ψ (s, t) ∂(volume.restrict (Ioc u v)) :=
      intervalIntegral.integral_of_le huv
    simp_rw [heq]
    have _ : IsFiniteMeasure (volume.restrict (Ioc u v)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ C) ?_ ?_
      (integrable_const C) ?_
    · exact fun s ↦ (hΨ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro s
      filter_upwards with t
      simpa only [Real.norm_eq_abs] using hΨ_bd (s, t)
    · filter_upwards with t
      exact hΨ_cont.comp (continuous_id.prodMk continuous_const)
  have houter_cont : Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, Ψ (s, t)) :=
    hcont_seg 0 1 zero_le_one
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΨ_cont.continuousOn)
    (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (n + 1 : ℝ)
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hstep : 1 / (n + 1 : ℝ) < δ :=
    lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN
  have ha_le (k : ℕ) : a k ≤ a (k + 1) := by dsimp only [a]; gcongr; linarith
  have hsplit : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Ψ (s, t) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        ∫ s in a j..a (j + 1), ∫ t in a k..a (k + 1), Ψ (s, t) := by
    have ha0 : a 0 = 0 := by simp [a]
    have ha1 : a (n + 1) = 1 := by simp [a, div_self hn_pos.ne']
    have h1 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Ψ (s, t) =
        ∑ j ∈ Finset.range (n + 1), ∫ s in a j..a (j + 1), ∫ t in (0 : ℝ)..1, Ψ (s, t) := by
      have hsum := (intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := fun s ↦ ∫ t in (0 : ℝ)..1, Ψ (s, t)) (a := a) (n := n + 1)
        (fun j _ ↦ houter_cont.intervalIntegrable (a j) (a (j + 1)))).symm
      rwa [ha0, ha1] at hsum
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 (s : ℝ) : ∫ t in (0 : ℝ)..1, Ψ (s, t) =
        ∑ k ∈ Finset.range (n + 1), ∫ t in a k..a (k + 1), Ψ (s, t) := by
      have hsum := (intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := fun t ↦ Ψ (s, t)) (a := a) (n := n + 1)
        (fun k _ ↦ (hΨ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
          (a k) (a (k + 1)))).symm
      rwa [ha0, ha1] at hsum
    simp_rw [h2]
    exact intervalIntegral.integral_finsetSum fun k _ ↦
      (hcont_seg (a k) (a (k + 1)) (ha_le k)).intervalIntegrable _ _
  have hsum_eq : (1 / (n + 1 : ℝ)) ^ 2 * ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      Ψ ((j : ℝ) / (n + 1 : ℝ), (k : ℝ) / (n + 1 : ℝ)) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        ∫ _ in a j..a (j + 1), ∫ _ in a k..a (k + 1), Ψ (a j, a k) := by
    have hinner_sum (j : ℕ) :
        ∑ k : Fin (n + 1), Ψ ((j : ℝ) / (n + 1 : ℝ), (k : ℝ) / (n + 1 : ℝ)) =
          ∑ k ∈ Finset.range (n + 1), Ψ (a j, a k) :=
      Fin.sum_univ_eq_sum_range (fun k ↦ Ψ (a j, a k)) (n + 1)
    calc (1 / (n + 1 : ℝ)) ^ 2 * ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
            Ψ ((j : ℝ) / (n + 1 : ℝ), (k : ℝ) / (n + 1 : ℝ))
        = (1 / (n + 1 : ℝ)) ^ 2 *
            ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), Ψ (a j, a k) := by
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun j ↦
            ∑ k : Fin (n + 1), Ψ ((j : ℝ) / (n + 1 : ℝ), (k : ℝ) / (n + 1 : ℝ))) (n + 1)]
          exact Finset.sum_congr rfl fun j _ ↦ hinner_sum j
      _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            (1 / (n + 1 : ℝ)) ^ 2 * Ψ (a j, a k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            ∫ _ in a j..a (j + 1), ∫ _ in a k..a (k + 1), Ψ (a j, a k) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
            smul_eq_mul]
          have hdiff (m : ℕ) : a (m + 1) - a m = 1 / (n + 1 : ℝ) := by
            dsimp only [a]; push_cast; ring
          rw [hdiff j, hdiff k]
          ring
  rw [Real.dist_eq, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range (n + 1),
          ((∑ k ∈ Finset.range (n + 1),
              ∫ _ in a j..a (j + 1), ∫ _ in a k..a (k + 1), Ψ (a j, a k)) -
            ∑ k ∈ Finset.range (n + 1),
              ∫ s in a j..a (j + 1), ∫ t in a k..a (k + 1), Ψ (s, t))|
      ≤ ∑ j ∈ Finset.range (n + 1),
          |(∑ k ∈ Finset.range (n + 1),
              ∫ _ in a j..a (j + 1), ∫ _ in a k..a (k + 1), Ψ (a j, a k)) -
            ∑ k ∈ Finset.range (n + 1),
              ∫ s in a j..a (j + 1), ∫ t in a k..a (k + 1), Ψ (s, t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (n + 1), |∑ k ∈ Finset.range (n + 1),
          ((∫ _ in a j..a (j + 1), ∫ _ in a k..a (k + 1), Ψ (a j, a k)) -
            ∫ s in a j..a (j + 1), ∫ t in a k..a (k + 1), Ψ (s, t))| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          |(∫ _ in a j..a (j + 1), ∫ _ in a k..a (k + 1), Ψ (a j, a k)) -
            ∫ s in a j..a (j + 1), ∫ t in a k..a (k + 1), Ψ (s, t)| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          ∫ _ in a j..a (j + 1), ∫ _ in a k..a (k + 1), (ε / 2) := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
        have hj_lt : j < n + 1 := Finset.mem_range.1 hj
        have hk_lt : k < n + 1 := Finset.mem_range.1 hk
        have haj_mem : a j ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
          div_le_one_of_le₀ (by exact_mod_cast hj_lt.le) hn_pos.le⟩
        have hak_mem : a k ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
          div_le_one_of_le₀ (by exact_mod_cast hk_lt.le) hn_pos.le⟩
        have haj1_le : a (j + 1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj_lt) hn_pos.le
        have hak1_le : a (k + 1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk_lt) hn_pos.le
        rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          ((hcont_seg (a k) (a (k + 1)) (ha_le k)).intervalIntegrable _ _)]
        have houter_le : |∫ s in a j..a (j + 1),
            (∫ _ in a k..a (k + 1), Ψ (a j, a k)) - ∫ t in a k..a (k + 1), Ψ (s, t)| ≤
            ∫ s in a j..a (j + 1),
              |(∫ _ in a k..a (k + 1), Ψ (a j, a k)) - ∫ t in a k..a (k + 1), Ψ (s, t)| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦
              (∫ _ in a k..a (k + 1), Ψ (a j, a k)) - ∫ t in a k..a (k + 1), Ψ (s, t))
              (ha_le j)
        refine houter_le.trans ?_
        refine intervalIntegral.integral_mono_on (ha_le j)
          ((continuous_const.sub (hcont_seg (a k) (a (k + 1)) (ha_le k))).abs.intervalIntegrable
            _ _)
          (continuous_const.intervalIntegrable _ _) fun s hs ↦ ?_
        have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨haj_mem.1.trans hs.1, hs.2.trans haj1_le⟩
        have hinner_cont : Continuous fun t : ℝ ↦ Ψ (s, t) :=
          hΨ_cont.comp (continuous_const.prodMk continuous_id)
        rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (hinner_cont.intervalIntegrable _ _)]
        have hinner_le : |∫ t in a k..a (k + 1), Ψ (a j, a k) - Ψ (s, t)| ≤
            ∫ t in a k..a (k + 1), |Ψ (a j, a k) - Ψ (s, t)| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦
              Ψ (a j, a k) - Ψ (s, t)) (ha_le k)
        refine hinner_le.trans ?_
        refine intervalIntegral.integral_mono_on (ha_le k)
          ((continuous_const.sub hinner_cont).abs.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t ht ↦ ?_
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨hak_mem.1.trans ht.1, ht.2.trans hak1_le⟩
        have hdist : dist (s, t) (a j, a k) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
            calc s - a j ≤ a (j + 1) - a j := sub_le_sub_right hs.2 _
              _ = 1 / (n + 1 : ℝ) := by dsimp only [a]; push_cast; ring
              _ < δ := hstep
          · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
            calc t - a k ≤ a (k + 1) - a k := sub_le_sub_right ht.2 _
              _ = 1 / (n + 1 : ℝ) := by dsimp only [a]; push_cast; ring
              _ < δ := hstep
        simpa [Real.dist_eq, abs_sub_comm] using
          (hδ (s, t) ⟨hs_mem, ht_mem⟩ (a j, a k) ⟨haj_mem, hak_mem⟩ hdist).le
    _ = ε / 2 := by
        have hinner : ∀ s : ℝ, ∑ k ∈ Finset.range (n + 1),
            ∫ _ in a k..a (k + 1), (ε / 2) = ε / 2 := fun _ ↦ by
          have ha0 : a 0 = 0 := by simp [a]
          have ha1 : a (n + 1) = 1 := by simp [a, div_self hn_pos.ne']
          have hsum_int : ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), (ε / 2) =
              ∫ _ in (0 : ℝ)..1, (ε / 2) := by
            rw [← ha0, ← ha1]
            exact intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦
              continuous_const.intervalIntegrable _ _
          rw [hsum_int, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
        simp_rw [intervalIntegral.integral_const, smul_eq_mul]
        have hsum_k (j : ℕ) : ∑ k ∈ Finset.range (n + 1),
            (a (j + 1) - a j) * ((a (k + 1) - a k) * (ε / 2)) =
            (a (j + 1) - a j) * (ε / 2) := by
          rw [← Finset.mul_sum]
          congr 1
          simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using hinner 0
        simp_rw [hsum_k]
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using hinner 0
    _ < ε := half_lt_self hε

private lemma tendsto_riemannSum_twoD (g : C(unitInterval, ℝ)) :
    Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) ^ 2 *
        ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          g (riemannUnitPt n j) * g (riemannUnitPt n k) *
            min (riemannUnitPt n j : ℝ) (riemannUnitPt n k : ℝ))
      atTop
      (𝓝 (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        g (Set.projIcc 0 1 zero_le_one s) * g (Set.projIcc 0 1 zero_le_one t) * min s t)) := by
  let φ : ℝ → ℝ := fun s ↦ g (Set.projIcc 0 1 zero_le_one s)
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ φ p.1 * φ p.2 *
    min (Set.projIcc 0 1 zero_le_one p.1 : ℝ) (Set.projIcc 0 1 zero_le_one p.2 : ℝ)
  have hΨ_cont : Continuous Ψ :=
    ((g.continuous.comp continuous_projIcc).comp continuous_fst |>.mul
      ((g.continuous.comp continuous_projIcc).comp continuous_snd)).mul
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).min
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
  have hΨ_bd (p : ℝ × ℝ) : |Ψ p| ≤ ‖g‖ * ‖g‖ := by
    rw [show Ψ p = φ p.1 * φ p.2 * min (Set.projIcc 0 1 zero_le_one p.1 : ℝ)
        (Set.projIcc 0 1 zero_le_one p.2 : ℝ) from rfl, abs_mul, abs_mul]
    have h1 : |φ p.1| ≤ ‖g‖ := g.norm_coe_le_norm _
    have h2 : |φ p.2| ≤ ‖g‖ := g.norm_coe_le_norm _
    have h3 : |min (Set.projIcc 0 1 zero_le_one p.1 : ℝ)
        (Set.projIcc 0 1 zero_le_one p.2 : ℝ)| ≤ 1 := by
      have hm := le_min (Set.projIcc 0 1 zero_le_one p.1).2.1
        (Set.projIcc 0 1 zero_le_one p.2).2.1
      rw [abs_of_nonneg hm]
      exact min_le_of_left_le (Set.projIcc 0 1 zero_le_one p.1).2.2
    calc |φ p.1| * |φ p.2| * |min (Set.projIcc 0 1 zero_le_one p.1 : ℝ)
            (Set.projIcc 0 1 zero_le_one p.2 : ℝ)|
        ≤ (‖g‖ * ‖g‖) * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg g))
          h3 (abs_nonneg _) (mul_nonneg (norm_nonneg g) (norm_nonneg g))
      _ = ‖g‖ * ‖g‖ := mul_one _
  have hrhs_eq : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, φ s * φ t * min s t =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Ψ (s, t) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp [Ψ, Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one ht]
  rw [hrhs_eq]
  refine (tendsto_riemannSum_twoD_continuous Ψ hΨ_cont (‖g‖ * ‖g‖) hΨ_bd).congr fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hj_mem : ((j : ℝ) / (n + 1 : ℝ)) ∈ Icc (0 : ℝ) 1 := (riemannUnitPt n j).2
  have hk_mem : ((k : ℝ) / (n + 1 : ℝ)) ∈ Icc (0 : ℝ) 1 := (riemannUnitPt n k).2
  simp only [Ψ, φ, Set.projIcc_of_mem zero_le_one hj_mem,
    Set.projIcc_of_mem zero_le_one hk_mem]
  rfl

private lemma continuous_charFun_finite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsFiniteMeasure μ] :
    Continuous (charFun μ) := by
  rw [show charFun μ = fun t ↦ ∫ x, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) ∂μ from
    funext fun t ↦ charFun_apply (μ := μ) t]
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · exact fun t ↦ (Continuous.aestronglyMeasurable (by fun_prop))
  · intro t
    filter_upwards with x
    exact (Complex.norm_exp_ofReal_mul_I _).le
  · filter_upwards with x
    exact by fun_prop

/-- **Karhunen–Loève / integrated Brownian law**: pushing standard Wiener measure forward from
$C([0, 1], \mathbb{R})$ to $L^2([0, 1])$ yields the centered Hilbert-space Gaussian measure
`hilbertGaussian 0 whiteNoiseCovarianceOp`. -/
theorem map_continuousUnitIntervalToLpL2_stdWienerMeasure
    {m : MeasurableSpace (Lp ℝ 2 unitIccMeasure)} [BorelSpace (Lp ℝ 2 unitIccMeasure)] :
    (stdWienerMeasure : Measure C(unitInterval, ℝ)).map continuousUnitIntervalToLpL2 =
      hilbertGaussian 0 whiteNoiseCovarianceOp := by
  let W : Measure C(unitInterval, ℝ) := (stdWienerMeasure : Measure C(unitInterval, ℝ))
  let μ₁ : Measure (Lp ℝ 2 unitIccMeasure) := W.map continuousUnitIntervalToLpL2
  let μ₂ : Measure (Lp ℝ 2 unitIccMeasure) := hilbertGaussian 0 whiteNoiseCovarianceOp
  have _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff
      continuousUnitIntervalToLpL2.continuous.measurable.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun ?_
  have hchar2 : charFun μ₂ = fun h : Lp ℝ 2 unitIccMeasure ↦
      Complex.exp (-((⟪whiteNoiseCovarianceOp h, h⟫_ℝ : ℂ) / 2)) := by
    ext h
    rw [charFun_hilbertGaussian 0 isPositive_whiteNoiseCovarianceOp
      whiteNoiseCovarianceOp_mem_traceClass h]
    simp
  have hcont1 : Continuous (charFun μ₁) := continuous_charFun_finite μ₁
  have hcont2 : Continuous (charFun μ₂) := by
    rw [hchar2]
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((whiteNoiseCovarianceOp.continuous).inner continuous_id)).div_const 2).neg
  refine denseRange_continuousUnitIntervalToLpL2.equalizer hcont1 hcont2 (funext fun g ↦ ?_)
  let h : Lp ℝ 2 unitIccMeasure := continuousUnitIntervalToLpL2 g
  have hchar1_g : charFun μ₁ h = ∫ γ : C(unitInterval, ℝ),
      Complex.exp (Complex.ofReal ⟪continuousUnitIntervalToLpL2 γ, h⟫_ℝ * Complex.I) ∂W := by
    rw [charFun_apply, integral_map continuousUnitIntervalToLpL2.continuous.measurable.aemeasurable
      (by fun_prop : Continuous fun x : Lp ℝ 2 unitIccMeasure ↦
        Complex.exp (Complex.ofReal ⟪x, h⟫_ℝ * Complex.I)).aestronglyMeasurable]
  have hW : IsWienerMeasure 1 W := isWienerMeasure_wienerMeasure 1
  let S : ℕ → C(unitInterval, ℝ) → ℝ := fun n γ ↦
    (1 / (n + 1 : ℝ)) * ∑ k : Fin (n + 1), g (riemannUnitPt n k) * γ (riemannUnitPt n k)
  have hSn_gauss (n : ℕ) : HasGaussianLaw (S n) W := by
    let J : Finset unitInterval := Finset.univ.image (riemannUnitPt n)
    let L₀ : (J → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ (1 / (n + 1 : ℝ)) * ∑ k : Fin (n + 1),
          g (riemannUnitPt n k) *
            x ⟨riemannUnitPt n k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
        map_add' := fun x y ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring }
    let L : (J → ℝ) →L[ℝ] ℝ := L₀.toContinuousLinearMap
    have hcomp : S n = fun γ ↦ L (ContinuousMap.evalFinset J γ) := by
      ext γ
      simp only [L, LinearMap.coe_toContinuousLinearMap', L₀, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousMap.evalFinset_apply, S]
    rw [hcomp]
    exact (hW.hasGaussianLaw_evalFinset J).map_fun L
  have hSn_mean (n : ℕ) : W[S n] = 0 := by
    have hint_k (k : Fin (n + 1)) : Integrable (fun γ : C(unitInterval, ℝ) ↦
        g (riemannUnitPt n k) * γ (riemannUnitPt n k)) W :=
      ((hW.hasGaussianLaw_eval (riemannUnitPt n k)).memLp_two.integrable one_le_two).const_mul _
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hint_k k]
    simp_rw [integral_const_mul, hW.integral_eval, mul_zero, Finset.sum_const_zero, mul_zero]
  have hSn_var (n : ℕ) : Var[S n; W] = (1 / (n + 1 : ℝ)) ^ 2 *
      ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        g (riemannUnitPt n j) * g (riemannUnitPt n k) *
          min (riemannUnitPt n j : ℝ) (riemannUnitPt n k : ℝ) := by
    let X : Fin (n + 1) → C(unitInterval, ℝ) → ℝ := fun k γ ↦
      ((1 / (n + 1 : ℝ)) * g (riemannUnitPt n k)) * γ (riemannUnitPt n k)
    have hX_mem2 (k : Fin (n + 1)) : MemLp (X k) 2 W :=
      ((hW.hasGaussianLaw_eval (riemannUnitPt n k)).memLp_two).const_mul _
    have hSn_eq : S n = fun γ ↦ ∑ k : Fin (n + 1), X k γ := by
      ext γ
      dsimp only [S, X]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hSn_eq, variance_fun_sum hX_mem2]
    have hterm (j k : Fin (n + 1)) : cov[X j, X k; W] =
        ((1 / (n + 1 : ℝ)) ^ 2) * (g (riemannUnitPt n j) * g (riemannUnitPt n k) *
          min (riemannUnitPt n j : ℝ) (riemannUnitPt n k : ℝ)) := by
      dsimp only [X]
      rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_eval]
      simp only [NNReal.coe_one]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  have hSn_cf (n : ℕ) : ∫ γ : C(unitInterval, ℝ),
      Complex.exp (Complex.ofReal (S n γ) * Complex.I) ∂W =
      Complex.exp (-((Var[S n; W] : ℂ) / 2)) := by
    have hcf := (hSn_gauss n).charFun_map_eq (1 : ℝ)
    have hlhs : charFun (W.map (S n)) (1 : ℝ) =
        ∫ γ : C(unitInterval, ℝ), Complex.exp (Complex.ofReal (S n γ) * Complex.I) ∂W := by
      rw [charFun_apply_real, integral_map (hSn_gauss n).aemeasurable (by fun_prop)]
      refine integral_congr_ae (.of_forall fun γ ↦ ?_)
      simp
    have hinner1 : (fun γ : C(unitInterval, ℝ) ↦ ⟪(1 : ℝ), S n γ⟫_ℝ) = S n := by
      ext γ
      simp
    rw [hlhs, hinner1, hSn_mean n] at hcf
    simpa [neg_div] using hcf
  have hSn_tend (γ : C(unitInterval, ℝ)) :
      Tendsto (fun n ↦ S n γ) atTop (𝓝 ⟪continuousUnitIntervalToLpL2 γ, h⟫_ℝ) := by
    rw [inner_continuousUnitIntervalToLpL2]
    let ψ : ℝ → ℝ := fun t ↦ γ (Set.projIcc 0 1 zero_le_one t) * g (Set.projIcc 0 1 zero_le_one t)
    have hψ_cont : Continuous ψ :=
      (γ.continuous.comp continuous_projIcc).mul (g.continuous.comp continuous_projIcc)
    have hlim := tendsto_riemannSum_oneD ψ hψ_cont
    refine hlim.congr fun n ↦ ?_
    dsimp only [S]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_mem : ((k : ℝ) / (n + 1 : ℝ)) ∈ Icc (0 : ℝ) 1 := (riemannUnitPt n k).2
    dsimp only [ψ]
    rw [Set.projIcc_of_mem zero_le_one hk_mem, mul_comm]
    rfl
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      ∫ γ : C(unitInterval, ℝ), Complex.exp (Complex.ofReal (S n γ) * Complex.I) ∂W)
      atTop (𝓝 (charFun μ₁ h)) := by
    rw [hchar1_g]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (Continuous.aestronglyMeasurable (by
        have hc : Continuous (S n) := by
          dsimp only [S]
          exact continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
            continuous_const.mul (continuous_eval_const (riemannUnitPt n k)))
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp hc).mul continuous_const))))
      (integrable_const 1)
      (fun n ↦ .of_forall fun γ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
      (.of_forall fun γ ↦ ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).tendsto _).comp (hSn_tend γ))
  have hlim_var : Tendsto (fun n ↦ Var[S n; W]) atTop (𝓝 ⟪whiteNoiseCovarianceOp h, h⟫_ℝ) := by
    rw [inner_whiteNoiseCovarianceOp_continuousUnitIntervalToLpL2 g]
    exact (tendsto_riemannSum_twoD g).congr fun n ↦ (hSn_var n).symm
  have hlim_rhs : Tendsto (fun n ↦ Complex.exp (-((Var[S n; W] : ℂ) / 2))) atTop
      (𝓝 (Complex.exp (-((⟪whiteNoiseCovarianceOp h, h⟫_ℝ : ℂ) / 2)))) :=
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.div_const 2).neg)).tendsto _).comp
      hlim_var
  simp_rw [hSn_cf] at hlim_lhs
  rw [hchar2]
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Pushing `whiteNoiseShiftMeasure f` forward along `continuousUnitIntervalToLpL2` yields
`hilbertGaussian (volterraL2CLM ℝ f) whiteNoiseCovarianceOp`. -/
theorem map_continuousUnitIntervalToLpL2_whiteNoiseShiftMeasure
    {m : MeasurableSpace (Lp ℝ 2 unitIccMeasure)} [BorelSpace (Lp ℝ 2 unitIccMeasure)]
    (f : Lp ℝ 2 unitIccMeasure) :
    (whiteNoiseShiftMeasure f).map continuousUnitIntervalToLpL2 =
      hilbertGaussian (volterraL2CLM ℝ f) whiteNoiseCovarianceOp := by
  have hm1 : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ + volterraContinuousCLM f) :=
    (by fun_prop : Continuous fun γ : C(unitInterval, ℝ) ↦ γ + volterraContinuousCLM f).measurable
  have hm2 : Measurable (fun x : Lp ℝ 2 unitIccMeasure ↦ x + volterraL2CLM ℝ f) :=
    (by fun_prop : Continuous fun x : Lp ℝ 2 unitIccMeasure ↦ x + volterraL2CLM ℝ f).measurable
  rw [whiteNoiseShiftMeasure_def,
    Measure.map_map continuousUnitIntervalToLpL2.continuous.measurable hm1]
  have hcomp : continuousUnitIntervalToLpL2 ∘ (· + volterraContinuousCLM f) =
      (· + volterraL2CLM ℝ f) ∘ continuousUnitIntervalToLpL2 := by
    ext γ
    simp [map_add, continuousUnitIntervalToLpL2_volterraContinuousCLM]
  rw [hcomp, ← Measure.map_map hm2 continuousUnitIntervalToLpL2.continuous.measurable,
    map_continuousUnitIntervalToLpL2_stdWienerMeasure, hilbertGaussian_map_add, zero_add]

/-- **Exact Neyman–Pearson trade-off for white-noise shifts**: for every $f, g \in L^2([0, 1])$
and every significance level $\alpha \in [0, 1]$,
`tradeOff (whiteNoiseShiftMeasure f) (whiteNoiseShiftMeasure g) α = gaussianTradeOff ‖g - f‖ α`. -/
theorem tradeOff_whiteNoiseShiftMeasure (f g : Lp ℝ 2 unitIccMeasure) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (whiteNoiseShiftMeasure f) (whiteNoiseShiftMeasure g) α =
      gaussianTradeOff ‖g - f‖ α := by
  let _ : MeasurableSpace (Lp ℝ 2 unitIccMeasure) := borel (Lp ℝ 2 unitIccMeasure)
  have _ : BorelSpace (Lp ℝ 2 unitIccMeasure) := ⟨rfl⟩
  rw [← tradeOff_map_measurableEmbedding (whiteNoiseShiftMeasure f) (whiteNoiseShiftMeasure g)
      measurableEmbedding_continuousUnitIntervalToLpL2 α,
    map_continuousUnitIntervalToLpL2_whiteNoiseShiftMeasure f,
    map_continuousUnitIntervalToLpL2_whiteNoiseShiftMeasure g,
    tradeOff_hilbertGaussian_eq_gaussianTradeOff isPositive_whiteNoiseCovarianceOp
      whiteNoiseCovarianceOp_mem_traceClass
      (by rw [← map_sub]; exact volterraL2CLM_mem_cameronMartinSubmodule (g - f)) hα,
    ← map_sub, cameronMartinNorm_volterraL2CLM (g - f)]

/-- **Gaussian Differential Privacy (`IsGaussianDP`) for additive white-noise shift mechanisms**:
if `q : D → L²([0, 1])` has $L^2$-sensitivity `‖q d' - q d‖ ≤ μ` on adjacent pairs `Adj d d'`,
then `d ↦ whiteNoiseShiftMeasure (q d)` satisfies `μ`-GDP. -/
theorem isGaussianDP_whiteNoiseShift {D : Type*} (Adj : D → D → Prop) {μ : ℝ}
    {q : D → Lp ℝ 2 unitIccMeasure}
    (hsens : ∀ ⦃d d'⦄, Adj d d' → ‖q d' - q d‖ ≤ μ) :
    IsGaussianDP Adj μ (fun d ↦ whiteNoiseShiftMeasure (q d)) := by
  intro d d' hadj α hα
  rw [tradeOff_whiteNoiseShiftMeasure (q d) (q d') hα]
  exact gaussianTradeOff_le_iff_le.mpr (hsens hadj) α hα

/-- **Non-degenerate witness**: taking the unit constant drift $f = \mathbf{1}_{[0, 1]} \in
L^2([0, 1])$ gives a `1`-GDP white-noise shift mechanism on `Bool` whose trade-off at
$\alpha = 1/2$ is strictly below $1/2$. -/
theorem exists_isGaussianDP_whiteNoiseShift_nontrivial :
    let f : Lp ℝ 2 unitIccMeasure := Lp.const 2 unitIccMeasure (1 : ℝ)
    ‖f‖ = 1 ∧
      IsGaussianDP (fun _ _ : Bool ↦ True) 1
        (fun b ↦ whiteNoiseShiftMeasure (if b then f else 0)) ∧
      tradeOff (whiteNoiseShiftMeasure 0) (whiteNoiseShiftMeasure f) (1 / 2) =
        gaussianTradeOff 1 (1 / 2) ∧
      gaussianTradeOff 1 (1 / 2) < 1 / 2 := by
  let f : Lp ℝ 2 unitIccMeasure := Lp.const 2 unitIccMeasure (1 : ℝ)
  have hf_norm : ‖f‖ = 1 := by
    rw [Lp.norm_const' 2 unitIccMeasure (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top,
      unitIccMeasure_real_univ, Real.one_rpow, mul_one, norm_one]
  refine ⟨hf_norm, ?_, ?_, ?_⟩
  · refine isGaussianDP_whiteNoiseShift (fun _ _ : Bool ↦ True) fun b b' _ ↦ ?_
    have hconst : ‖Lp.const 2 unitIccMeasure (1 : ℝ)‖ = 1 := hf_norm
    cases b <;> cases b' <;> simp [hconst]
  · rw [tradeOff_whiteNoiseShiftMeasure 0 f ⟨by norm_num, by norm_num⟩, sub_zero, hf_norm]
  · have h0 : gaussianTradeOff 0 (1 / 2 : ℝ) = 1 / 2 := by
      rw [gaussianTradeOff_zero ⟨by norm_num, by norm_num⟩]
      norm_num
    conv_rhs => rw [← h0]
    simp_rw [gaussianTradeOff_def]
    have hn0 : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
    have hn1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [hn0, ↓reduceIte, hn1]
    refine strictMono_stdNormalCDF ?_
    linarith

end WhiteNoiseShiftModel

end ProbabilityTheory

end


