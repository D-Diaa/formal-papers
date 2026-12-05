module

public import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Dynamics.KoopmanOperator.SpectralMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Operations

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Perron–Frobenius Transfer Operators on Measures, $L^1$, and $L^2$

This module develops the Perron–Frobenius transfer operator across measures, complex vector
measures, Radon–Nikodym densities on $L^1(\mu)$, diffeomorphism Jacobians on finite-dimensional
normed spaces, and $L^2(\mu)$ Hilbert-space adjoint duality with the Koopman operator:

1. **Measure- and complex-measure Perron–Frobenius operators** (`perronFrobeniusMeasure`,
   `perronFrobeniusComplex`): functoriality, invariant-measure and QMP characterizations, and
   Krylov–Bogoliubov existence of ergodic regular invariant probability measures.
2. **Density Perron–Frobenius operators on `Lp ℝ 1 μ` and `Lp ℂ 1 μ`** (`perronFrobeniusL1Real`,
   `perronFrobeniusL1`): for `[SigmaFinite μ]` and `QuasiMeasurePreserving T μ μ` (without
   assuming `SigmaFinite (μ.map T)`), pushing forward `μ.withDensity (ofReal g±)` yields
   contractions with positivity, Markov integral preservation, functoriality, and $L^\infty$–$L^1$
   duality.
3. **Diffeomorphism Jacobian density formula**: for mutually inverse `T, S : E → E` (`T`
   measurable, `S` differentiable) on a finite-dimensional real normed space with additive Haar
   measure `μ` (or `volume`), `QuasiMeasurePreserving T μ μ` holds and
   `perronFrobeniusL1Real T hqmp g =ᵐ[μ] fun z ↦ |(fderiv ℝ S z).det| * g (S z)`.
4. **Duality with Koopman and spectral bridge**: `lpTwoToOneCLM`, `perronFrobeniusL2`, agreement
   with `perronFrobeniusL1` on `L²`, `P ∘ U = id`, and the Fourier bridge to
   `MeasureTheory.koopmanAngleMeasure`.
5. **Concrete witnesses and non-QMP counterexamples**: circle doubling Haar invariance on
   `AddCircle 1`, dilation non-invariance and 1D Jacobian density on `(ℝ, volume)`,
   irrational-rotation evaluation on `AddCircle 1`, and a non-QMP constant map.

## Main declarations

- `MeasureTheory.perronFrobeniusMeasure`, `MeasureTheory.perronFrobeniusComplex`,
  `MeasureTheory.exists_ergodic_regular_isProbabilityMeasure_perronFrobeniusMeasure`
- `MeasureTheory.perronFrobeniusL1Real`, `MeasureTheory.perronFrobeniusL1`,
  `MeasureTheory.setIntegral_perronFrobeniusL1Real`, `MeasureTheory.setIntegral_perronFrobeniusL1`,
  `MeasureTheory.integral_comp_mul_perronFrobeniusL1Real`,
  `MeasureTheory.integral_comp_mul_perronFrobeniusL1`
- `MeasureTheory.quasiMeasurePreserving_of_leftInverse_rightInverse`,
  `MeasureTheory.perronFrobeniusL1Real_ae_eq_abs_det_fderiv_mul`,
  `MeasureTheory.perronFrobeniusL1_ae_eq_abs_det_fderiv_smul`
- `MeasureTheory.lpTwoToOneCLM`, `MeasureTheory.perronFrobeniusL2`,
  `MeasureTheory.lpTwoToOneCLM_perronFrobeniusL2`,
  `MeasureTheory.koopmanAngleFourierCoeff_eq_inner_perronFrobeniusL2_pow_right`,
  `MeasureTheory.koopmanAngleFourierCoeff_neg_eq_inner_perronFrobeniusL2_pow_left`
- `MeasureTheory.perronFrobeniusMeasure_two_nsmul_haarAddCircle`,
  `MeasureTheory.perronFrobeniusMeasure_two_mul_volume_ne`,
  `MeasureTheory.perronFrobeniusL1Real_two_mul_ae_eq`,
  `MeasureTheory.irrationalRotation_perronFrobeniusL1_fourierLp_one`,
  `MeasureTheory.not_quasiMeasurePreserving_const_zero_volume`
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace MeasureTheory

namespace MeasureTheory

/-! ### 1. Measure- and complex-measure Perron–Frobenius operators -/

section MeasurePerronFrobenius

variable {X : Type*} [MeasurableSpace X]

/-- The **measure-level Perron–Frobenius transfer operator** associated with `T : X → X`,
sending a measure `μ` to its pushforward `μ.map T`. -/
def perronFrobeniusMeasure (T : X → X) (μ : Measure X) : Measure X := μ.map T

/-- Definitional unfolding of `MeasureTheory.perronFrobeniusMeasure`. -/
lemma perronFrobeniusMeasure_def (T : X → X) (μ : Measure X) :
    perronFrobeniusMeasure T μ = μ.map T := rfl

/-- Evaluation of `MeasureTheory.perronFrobeniusMeasure` on a measurable set. -/
@[simp]
theorem perronFrobeniusMeasure_apply {T : X → X} (hT : Measurable T) {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) : perronFrobeniusMeasure T μ s = μ (T ⁻¹' s) :=
  Measure.map_apply hT hs

/-- Evaluation of `MeasureTheory.perronFrobeniusMeasure` under a.e.-measurable `T`. -/
theorem perronFrobeniusMeasure_apply₀ {T : X → X} {μ : Measure X} (hT : AEMeasurable T μ)
    {s : Set X} (hs : MeasurableSet s) : perronFrobeniusMeasure T μ s = μ (T ⁻¹' s) :=
  Measure.map_apply_of_aemeasurable hT hs

/-- The identity map induces the identity on measures. -/
@[simp]
theorem perronFrobeniusMeasure_id (μ : Measure X) : perronFrobeniusMeasure id μ = μ :=
  Measure.map_id

/-- Functoriality of `MeasureTheory.perronFrobeniusMeasure` under measurable composition. -/
theorem perronFrobeniusMeasure_comp {S T : X → X} (hS : Measurable S) (hT : Measurable T)
    (μ : Measure X) :
    perronFrobeniusMeasure (S ∘ T) μ = perronFrobeniusMeasure S (perronFrobeniusMeasure T μ) :=
  (Measure.map_map hS hT).symm

/-- Functoriality of `MeasureTheory.perronFrobeniusMeasure` under a.e.-measurable composition. -/
theorem perronFrobeniusMeasure_comp₀ {S T : X → X} {μ : Measure X}
    (hS : AEMeasurable S (μ.map T)) (hT : AEMeasurable T μ) :
    perronFrobeniusMeasure (S ∘ T) μ = perronFrobeniusMeasure S (perronFrobeniusMeasure T μ) :=
  (AEMeasurable.map_map_of_aemeasurable hS hT).symm

/-- Iterated action of `MeasureTheory.perronFrobeniusMeasure` matches `T^[n]`. -/
theorem perronFrobeniusMeasure_iterate {T : X → X} (hT : Measurable T) (n : ℕ) (μ : Measure X) :
    perronFrobeniusMeasure (T^[n]) μ = (perronFrobeniusMeasure T)^[n] μ := by
  induction n generalizing μ with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ', Function.iterate_succ', Function.comp_apply,
        perronFrobeniusMeasure_comp hT (hT.iterate n), ih]

/-- Additivity of `MeasureTheory.perronFrobeniusMeasure` for measurable `T`. -/
theorem perronFrobeniusMeasure_add {T : X → X} (hT : Measurable T) (μ ν : Measure X) :
    perronFrobeniusMeasure T (μ + ν) =
      perronFrobeniusMeasure T μ + perronFrobeniusMeasure T ν := Measure.map_add μ ν hT

/-- `ℝ≥0∞`-homogeneity of `MeasureTheory.perronFrobeniusMeasure` for measurable `T`. -/
theorem perronFrobeniusMeasure_smul {T : X → X} (hT : Measurable T) (c : ℝ≥0∞) (μ : Measure X) :
    perronFrobeniusMeasure T (c • μ) = c • perronFrobeniusMeasure T μ := by
  rw [perronFrobeniusMeasure_def, Measure.map_smul, perronFrobeniusMeasure_def]
  exact hT.aemeasurable

/-- Fixed-point characterization: `perronFrobeniusMeasure T μ = μ` iff `T` preserves `μ`. -/
theorem perronFrobeniusMeasure_eq_self_iff {T : X → X} (hT : Measurable T) (μ : Measure X) :
    perronFrobeniusMeasure T μ = μ ↔ MeasurePreserving T μ μ :=
  ⟨fun h ↦ ⟨hT, h⟩, fun h ↦ h.map_eq⟩

/-- A `μ`-preserving map fixes `μ` under `MeasureTheory.perronFrobeniusMeasure`. -/
theorem MeasurePreserving.perronFrobeniusMeasure_eq {T : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) : perronFrobeniusMeasure T μ = μ := hT.map_eq

/-- Absolute-continuity characterization: `perronFrobeniusMeasure T μ ≪ μ` iff `T` is QMP. -/
theorem perronFrobeniusMeasure_absolutelyContinuous_iff {T : X → X} (hT : Measurable T)
    (μ : Measure X) : perronFrobeniusMeasure T μ ≪ μ ↔ QuasiMeasurePreserving T μ μ :=
  ⟨fun h ↦ ⟨hT.aemeasurable, h⟩, fun h ↦ h.absolutelyContinuous⟩

/-- A quasi-measure-preserving map yields `perronFrobeniusMeasure T μ ≪ μ`. -/
theorem QuasiMeasurePreserving.perronFrobeniusMeasure_absolutelyContinuous {T : X → X}
    {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ) :
    perronFrobeniusMeasure T μ ≪ μ := hT.absolutelyContinuous

/-- `MeasureTheory.perronFrobeniusMeasure` preserves finiteness of measures. -/
instance instIsFiniteMeasurePerronFrobeniusMeasure (T : X → X) (μ : Measure X)
    [IsFiniteMeasure μ] : IsFiniteMeasure (perronFrobeniusMeasure T μ) :=
  Measure.isFiniteMeasure_map μ T

/-- `MeasureTheory.perronFrobeniusMeasure` preserves probability measures. -/
theorem isProbabilityMeasure_perronFrobeniusMeasure {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hT : AEMeasurable T μ) :
    IsProbabilityMeasure (perronFrobeniusMeasure T μ) :=
  ⟨by rw [perronFrobeniusMeasure_apply₀ hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Integral duality for `MeasureTheory.perronFrobeniusMeasure`. -/
theorem integral_perronFrobeniusMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : X → X} {μ : Measure X} (hT : AEMeasurable T μ) {f : X → E}
    (hf : AEStronglyMeasurable f (perronFrobeniusMeasure T μ)) :
    ∫ x, f x ∂(perronFrobeniusMeasure T μ) = ∫ x, f (T x) ∂μ := integral_map hT hf

/-- The **complex-measure Perron–Frobenius operator** associated with a measurable self-map
`T : X → X`, acting linearly on `ComplexMeasure X` via `VectorMeasure.mapₗ`. -/
def perronFrobeniusComplex (T : X → X) (_hT : Measurable T) :
    ComplexMeasure X →ₗ[ℂ] ComplexMeasure X := VectorMeasure.mapₗ T

/-- Definitional unfolding of `MeasureTheory.perronFrobeniusComplex`. -/
lemma perronFrobeniusComplex_def (T : X → X) (hT : Measurable T) :
    perronFrobeniusComplex T hT = VectorMeasure.mapₗ T := rfl

/-- Evaluation of `MeasureTheory.perronFrobeniusComplex` on a measurable set. -/
@[simp]
theorem perronFrobeniusComplex_apply {T : X → X} (hT : Measurable T) (ν : ComplexMeasure X)
    {s : Set X} (hs : MeasurableSet s) : perronFrobeniusComplex T hT ν s = ν (T ⁻¹' s) :=
  VectorMeasure.map_apply ν hT hs

/-- Total mass preservation for `MeasureTheory.perronFrobeniusComplex`. -/
theorem perronFrobeniusComplex_univ {T : X → X} (hT : Measurable T) (ν : ComplexMeasure X) :
    perronFrobeniusComplex T hT ν Set.univ = ν Set.univ := by
  rw [perronFrobeniusComplex_apply hT ν MeasurableSet.univ, Set.preimage_univ]

/-- The identity map induces the identity on `ComplexMeasure X`. -/
@[simp]
theorem perronFrobeniusComplex_id :
    perronFrobeniusComplex (id : X → X) measurable_id = LinearMap.id := by
  ext ν s hs
  rw [perronFrobeniusComplex_apply measurable_id ν hs, Set.preimage_id, LinearMap.id_apply]

/-- Functoriality of `MeasureTheory.perronFrobeniusComplex` under composition. -/
theorem perronFrobeniusComplex_comp {S T : X → X} (hS : Measurable S) (hT : Measurable T) :
    perronFrobeniusComplex (S ∘ T) (hS.comp hT) =
      (perronFrobeniusComplex S hS).comp (perronFrobeniusComplex T hT) := by
  ext ν s hs
  rw [LinearMap.comp_apply, perronFrobeniusComplex_apply (hS.comp hT) ν hs,
    perronFrobeniusComplex_apply hS _ hs, perronFrobeniusComplex_apply hT ν (hS hs),
    Set.preimage_comp]

/-- Iterated action of `MeasureTheory.perronFrobeniusComplex` matches `T^[n]`. -/
theorem perronFrobeniusComplex_iterate {T : X → X} (hT : Measurable T) (n : ℕ) :
    perronFrobeniusComplex (T^[n]) (hT.iterate n) = (perronFrobeniusComplex T hT) ^ n := by
  induction n with
  | zero =>
      change perronFrobeniusComplex (id : X → X) measurable_id = LinearMap.id
      exact perronFrobeniusComplex_id
  | succ n ih =>
      ext ν s hs
      rw [perronFrobeniusComplex_apply (hT.iterate (n + 1)) ν hs, pow_succ',
        mul_apply_eq_comp, ← ih, perronFrobeniusComplex_apply hT _ hs,
        perronFrobeniusComplex_apply (hT.iterate n) ν (hT hs), Function.iterate_succ',
        Set.preimage_comp]

/-- **Krylov–Bogoliubov fixed-point existence**: every continuous self-map `τ : C(Y, Y)` on a
nonempty compact Hausdorff Borel space `Y` admits an ergodic, regular Borel probability measure
fixed by `MeasureTheory.perronFrobeniusMeasure τ`. -/
theorem exists_ergodic_regular_isProbabilityMeasure_perronFrobeniusMeasure
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] [Nonempty Y] (τ : C(Y, Y)) :
    ∃ μ : Measure Y, Ergodic τ μ ∧ μ.Regular ∧ IsProbabilityMeasure μ ∧
      perronFrobeniusMeasure τ μ = μ := by
  obtain ⟨μ, hμ_erg, hμ_reg, hμ_prob⟩ := exists_ergodic_regular_isProbabilityMeasure τ
  exact ⟨μ, hμ_erg, hμ_reg, hμ_prob, hμ_erg.toMeasurePreserving.map_eq⟩

/-- **Krylov–Bogoliubov fixed-point existence** for a continuous self-map `T : Y → Y`. -/
theorem exists_ergodic_regular_isProbabilityMeasure_perronFrobeniusMeasure_of_continuous
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] [Nonempty Y] {T : Y → Y} (hT : Continuous T) :
    ∃ μ : Measure Y, Ergodic T μ ∧ μ.Regular ∧ IsProbabilityMeasure μ ∧
      perronFrobeniusMeasure T μ = μ :=
  exists_ergodic_regular_isProbabilityMeasure_perronFrobeniusMeasure ⟨T, hT⟩

end MeasurePerronFrobenius

/-! ### 2. Density Perron–Frobenius operators on `L¹(μ; ℝ)` and `L¹(μ; ℂ)` -/

section DensityPerronFrobenius

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

omit [SigmaFinite μ] in
private lemma isFiniteMeasure_withDensity_posPart {g : X → ℝ} (hg : Integrable g μ) :
    IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (max (g x) 0))) := by
  refine isFiniteMeasure_withDensity ?_
  have hle : (∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂μ) ≤ ∫⁻ x, ‖g x‖ₑ ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self (g x)) (abs_nonneg (g x)))
  exact (lt_of_le_of_lt hle hg.hasFiniteIntegral).ne

omit [SigmaFinite μ] in
private lemma integrable_toReal_rnDeriv_map_posPart (T : X → X) {g : X → ℝ}
    (hg : Integrable g μ) :
    Integrable
      (fun x ↦ (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (g y) 0))).map T).rnDeriv μ x).toReal)
      μ := by
  have := isFiniteMeasure_withDensity_posPart hg
  have := Measure.isFiniteMeasure_map (μ.withDensity (fun x ↦ ENNReal.ofReal (max (g x) 0))) T
  simpa only [integrableOn_univ] using
    Measure.integrableOn_toReal_rnDeriv (s := Set.univ) (measure_ne_top _ Set.univ)

private lemma setIntegral_toReal_rnDeriv_map_posPart {T : X → X}
    (hT : QuasiMeasurePreserving T μ μ) {g : X → ℝ} (hg : Integrable g μ)
    {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s,
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (g y) 0))).map T).rnDeriv μ x).toReal ∂μ =
      ∫ x in T ⁻¹' s, max (g x) 0 ∂μ := by
  set ν := μ.withDensity (fun y ↦ ENNReal.ofReal (max (g y) 0))
  have := isFiniteMeasure_withDensity_posPart hg
  have := Measure.isFiniteMeasure_map ν T
  have hTν : QuasiMeasurePreserving T ν μ := hT.mono_left (withDensity_absolutelyContinuous _ _)
  rw [Measure.setIntegral_toReal_rnDeriv hTν.absolutelyContinuous s, measureReal_def,
    Measure.map_apply_of_aemeasurable hTν.aemeasurable hs, withDensity_apply' _ (T ⁻¹' s)]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ le_max_right _ _)
    hg.pos_part.integrableOn.aestronglyMeasurable).symm

/-- Pointwise Radon–Nikodym density representative of the real Perron–Frobenius operator. -/
def perronFrobeniusL1RealFun (T : X → X) (μ : Measure X) (g : Lp ℝ 1 μ) (x : X) : ℝ :=
  (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (g y) 0))).map T).rnDeriv μ x).toReal -
    (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (-g y) 0))).map T).rnDeriv μ x).toReal

omit [SigmaFinite μ] in
/-- Integrability of `MeasureTheory.perronFrobeniusL1RealFun`. -/
lemma integrable_perronFrobeniusL1RealFun (T : X → X) (g : Lp ℝ 1 μ) :
    Integrable (perronFrobeniusL1RealFun T μ g) μ :=
  (integrable_toReal_rnDeriv_map_posPart T (L1.integrable_coeFn g)).sub
    (integrable_toReal_rnDeriv_map_posPart T (L1.integrable_coeFn g).neg)

private lemma setIntegral_perronFrobeniusL1RealFun {T : X → X}
    (hT : QuasiMeasurePreserving T μ μ) (g : Lp ℝ 1 μ) {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, perronFrobeniusL1RealFun T μ g x ∂μ = ∫ x in T ⁻¹' s, g x ∂μ := by
  have hg := L1.integrable_coeFn g
  have h1 := (integrable_toReal_rnDeriv_map_posPart T hg).integrableOn (s := s)
  have h2 := (integrable_toReal_rnDeriv_map_posPart T hg.neg).integrableOn (s := s)
  have hpos := setIntegral_toReal_rnDeriv_map_posPart hT hg hs
  have hneg := setIntegral_toReal_rnDeriv_map_posPart hT hg.neg hs
  have hgneg : IntegrableOn (fun x ↦ max (-g x) 0) (T ⁻¹' s) μ := by
    simpa only [Pi.neg_apply] using hg.neg.pos_part.integrableOn (s := T ⁻¹' s)
  simp only [Pi.neg_apply] at h2 hneg
  dsimp only [perronFrobeniusL1RealFun]
  rw [integral_sub h1 h2, hpos, hneg, ← integral_sub hg.pos_part.integrableOn hgneg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rcases le_total (g x) 0 with hx | hx
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]

private lemma norm_toL1_perronFrobeniusL1RealFun_le {T : X → X}
    (hT : QuasiMeasurePreserving T μ μ) (g : Lp ℝ 1 μ) :
    ‖(integrable_perronFrobeniusL1RealFun T g).toL1 (perronFrobeniusL1RealFun T μ g)‖ ≤ ‖g‖ := by
  have hg := L1.integrable_coeFn g
  have h1 := integrable_toReal_rnDeriv_map_posPart T hg
  have h2 := integrable_toReal_rnDeriv_map_posPart T hg.neg
  have hi1 :
      ∫ x, (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (g y) 0))).map T).rnDeriv μ x).toReal ∂μ =
        ∫ x, max (g x) 0 ∂μ := by
    simpa only [setIntegral_univ, Set.preimage_univ] using
      setIntegral_toReal_rnDeriv_map_posPart hT hg MeasurableSet.univ
  have hi2 :
      ∫ x,
          (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (-g y) 0))).map T).rnDeriv μ x).toReal ∂μ =
        ∫ x, max (-g x) 0 ∂μ := by
    simpa only [setIntegral_univ, Set.preimage_univ, Pi.neg_apply] using
      setIntegral_toReal_rnDeriv_map_posPart hT hg.neg MeasurableSet.univ
  simp only [Pi.neg_apply] at h2
  rw [L1.norm_of_fun_eq_integral_norm, L1.norm_eq_integral_norm]
  have hpt : ∀ x,
      ‖perronFrobeniusL1RealFun T μ g x‖ ≤
        (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (g y) 0))).map T).rnDeriv μ x).toReal +
        (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (-g y) 0))).map T).rnDeriv μ x).toReal := by
    intro x; rw [Real.norm_eq_abs, perronFrobeniusL1RealFun]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
  calc
    ∫ x, ‖perronFrobeniusL1RealFun T μ g x‖ ∂μ
        ≤ ∫ x,
          ((((μ.withDensity (fun y ↦ ENNReal.ofReal (max (g y) 0))).map T).rnDeriv μ x).toReal +
          (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (-g y) 0))).map T).rnDeriv μ x).toReal)
          ∂μ := integral_mono (integrable_perronFrobeniusL1RealFun T g).norm (h1.add h2) hpt
    _ = ∫ x, max (g x) 0 ∂μ + ∫ x, max (-g x) 0 ∂μ := by rw [integral_add h1 h2, hi1, hi2]
    _ = ∫ x, (max (g x) 0 + max (-g x) 0) ∂μ := (integral_add hg.pos_part hg.neg.pos_part).symm
    _ = ∫ x, ‖g x‖ ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs]
      rcases le_total (g x) 0 with hx | hx
      · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]

/-- The **real density Perron–Frobenius operator** on `Lp ℝ 1 μ` associated with a
quasi-measure-preserving self-map `T : X → X` on a σ-finite measure space `(X, μ)`. -/
def perronFrobeniusL1Real (T : X → X) (hT : QuasiMeasurePreserving T μ μ) :
    Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        (integrable_perronFrobeniusL1RealFun T g).toL1 (perronFrobeniusL1RealFun T μ g)
      map_add' := fun g₁ g₂ ↦ by
        refine Lp.ext ?_
        have hL := integrable_perronFrobeniusL1RealFun T (g₁ + g₂)
        have hR₁ := integrable_perronFrobeniusL1RealFun T g₁
        have hR₂ := integrable_perronFrobeniusL1RealFun T g₂
        have hae : perronFrobeniusL1RealFun T μ (g₁ + g₂) =ᵐ[μ]
            perronFrobeniusL1RealFun T μ g₁ + perronFrobeniusL1RealFun T μ g₂ := by
          refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hL (hR₁.add hR₂) fun s hs _ ↦ ?_
          simp only [Pi.add_apply]
          rw [setIntegral_perronFrobeniusL1RealFun hT (g₁ + g₂) hs,
            integral_add hR₁.integrableOn hR₂.integrableOn,
            setIntegral_perronFrobeniusL1RealFun hT g₁ hs,
            setIntegral_perronFrobeniusL1RealFun hT g₂ hs,
            ← integral_add (L1.integrable_coeFn g₁).integrableOn
              (L1.integrable_coeFn g₂).integrableOn]
          exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add g₁ g₂))
        exact (Integrable.coeFn_toL1 hL).trans (hae.trans
          (((Integrable.coeFn_toL1 hR₁).add (Integrable.coeFn_toL1 hR₂)).symm.trans
            (Lp.coeFn_add _ _).symm))
      map_smul' := fun c g ↦ by
        refine Lp.ext ?_
        have hL := integrable_perronFrobeniusL1RealFun T (c • g)
        have hR := integrable_perronFrobeniusL1RealFun T g
        have hae : perronFrobeniusL1RealFun T μ (c • g) =ᵐ[μ]
            fun x ↦ c * perronFrobeniusL1RealFun T μ g x := by
          refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hL (hR.const_mul c) fun s hs _ ↦ ?_
          rw [setIntegral_perronFrobeniusL1RealFun hT (c • g) hs, integral_const_mul,
            setIntegral_perronFrobeniusL1RealFun hT g hs, ← integral_const_mul]
          exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c g))
        have hc : (fun x ↦ c * (hR.toL1 (perronFrobeniusL1RealFun T μ g)) x) =ᵐ[μ]
            fun x ↦ c * perronFrobeniusL1RealFun T μ g x :=
          (Integrable.coeFn_toL1 hR).mono fun x hx ↦ congr_arg (c * ·) hx
        exact (Integrable.coeFn_toL1 hL).trans
          (hae.trans (hc.symm.trans (Lp.coeFn_smul c _).symm)) }
    1 fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [one_mul] using norm_toL1_perronFrobeniusL1RealFun_le hT g

/-- Explicit Radon–Nikodym representative of `MeasureTheory.perronFrobeniusL1Real`. -/
theorem perronFrobeniusL1Real_ae_eq (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℝ 1 μ) :
    (perronFrobeniusL1Real T hT g : X → ℝ) =ᵐ[μ]
      fun x ↦
        (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (g y) 0))).map T).rnDeriv μ x).toReal -
        (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (-g y) 0))).map T).rnDeriv μ x).toReal :=
  Integrable.coeFn_toL1 (integrable_perronFrobeniusL1RealFun T g)

/-- Contraction estimate for `MeasureTheory.perronFrobeniusL1Real`. -/
theorem norm_perronFrobeniusL1Real_apply_le (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℝ 1 μ) :
    ‖perronFrobeniusL1Real T hT g‖ ≤ ‖g‖ :=
  norm_toL1_perronFrobeniusL1RealFun_le hT g

/-- Operator norm bound `‖perronFrobeniusL1Real T hT‖ ≤ 1`. -/
theorem norm_perronFrobeniusL1Real_le (T : X → X) (hT : QuasiMeasurePreserving T μ μ) :
    ‖perronFrobeniusL1Real T hT‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Characterizing set-integral identity for `MeasureTheory.perronFrobeniusL1Real`. -/
theorem setIntegral_perronFrobeniusL1Real (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℝ 1 μ) {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, (perronFrobeniusL1Real T hT g) x ∂μ = ∫ x in T ⁻¹' s, g x ∂μ := by
  rw [setIntegral_congr_ae hs ((perronFrobeniusL1Real_ae_eq T hT g).mono fun x hx _ ↦ hx)]
  exact setIntegral_perronFrobeniusL1RealFun hT g hs

private lemma setIntegral_perronFrobeniusL1Real₀ (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℝ 1 μ) {s : Set X} (hs : NullMeasurableSet s μ) :
    ∫ x in s, (perronFrobeniusL1Real T hT g) x ∂μ = ∫ x in T ⁻¹' s, g x ∂μ := by
  obtain ⟨t, ht, hst⟩ := hs
  rw [setIntegral_congr_set hst, setIntegral_perronFrobeniusL1Real T hT g ht,
    setIntegral_congr_set (hT.preimage_ae_eq hst.symm)]

/-- Markov integral preservation for `MeasureTheory.perronFrobeniusL1Real`. -/
@[simp]
theorem integral_perronFrobeniusL1Real (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℝ 1 μ) :
    ∫ x, (perronFrobeniusL1Real T hT g) x ∂μ = ∫ x, g x ∂μ := by
  rw [← setIntegral_univ, setIntegral_perronFrobeniusL1Real T hT g MeasurableSet.univ,
    Set.preimage_univ, setIntegral_univ]

/-- Positivity of `MeasureTheory.perronFrobeniusL1Real` in the a.e. order. -/
theorem perronFrobeniusL1Real_nonneg_ae (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    {g : Lp ℝ 1 μ} (hg : 0 ≤ᵐ[μ] g) :
    0 ≤ᵐ[μ] perronFrobeniusL1Real T hT g := by
  refine ae_nonneg_of_forall_setIntegral_nonneg (L1.integrable_coeFn _) fun s hs _ ↦ ?_
  rw [setIntegral_perronFrobeniusL1Real T hT g hs]
  exact setIntegral_nonneg_of_ae hg

/-- Positivity of `MeasureTheory.perronFrobeniusL1Real` in `Lp ℝ 1 μ`. -/
theorem perronFrobeniusL1Real_nonneg (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    {g : Lp ℝ 1 μ} (hg : 0 ≤ g) : 0 ≤ perronFrobeniusL1Real T hT g :=
  (Lp.coeFn_nonneg _).mp (perronFrobeniusL1Real_nonneg_ae T hT ((Lp.coeFn_nonneg g).mpr hg))

/-- Monotonicity of `MeasureTheory.perronFrobeniusL1Real` in `Lp ℝ 1 μ`. -/
theorem perronFrobeniusL1Real_mono (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    {g₁ g₂ : Lp ℝ 1 μ} (h : g₁ ≤ g₂) :
    perronFrobeniusL1Real T hT g₁ ≤ perronFrobeniusL1Real T hT g₂ := by
  rw [← sub_nonneg, ← map_sub]
  exact perronFrobeniusL1Real_nonneg T hT (sub_nonneg.mpr h)

/-- Identity map induces the identity on `Lp ℝ 1 μ`. -/
@[simp]
theorem perronFrobeniusL1Real_id :
    perronFrobeniusL1Real (id : X → X) (QuasiMeasurePreserving.id μ) =
      ContinuousLinearMap.id ℝ (Lp ℝ 1 μ) := by
  refine ContinuousLinearMap.ext fun g ↦ Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
  rw [ContinuousLinearMap.id_apply, setIntegral_perronFrobeniusL1Real _ _ g hs, Set.preimage_id]

/-- Covariant functoriality of `MeasureTheory.perronFrobeniusL1Real` under composition. -/
theorem perronFrobeniusL1Real_comp {S T : X → X}
    (hS : QuasiMeasurePreserving S μ μ) (hT : QuasiMeasurePreserving T μ μ) :
    perronFrobeniusL1Real (S ∘ T) (hS.comp hT) =
      (perronFrobeniusL1Real S hS).comp (perronFrobeniusL1Real T hT) := by
  refine ContinuousLinearMap.ext fun g ↦ Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, setIntegral_perronFrobeniusL1Real _ _ g hs,
    setIntegral_perronFrobeniusL1Real S hS _ hs,
    setIntegral_perronFrobeniusL1Real₀ T hT g (hs.nullMeasurableSet.preimage hS),
    Set.preimage_comp]

/-- Iterated action of `MeasureTheory.perronFrobeniusL1Real` matches the operator power. -/
theorem perronFrobeniusL1Real_iterate {T : X → X} (hT : QuasiMeasurePreserving T μ μ) (n : ℕ) :
    perronFrobeniusL1Real (T^[n]) (hT.iterate n) = (perronFrobeniusL1Real T hT) ^ n := by
  induction n with
  | zero =>
      change perronFrobeniusL1Real (id : X → X) (QuasiMeasurePreserving.id μ) = 1
      rw [ContinuousLinearMap.one_def]; exact perronFrobeniusL1Real_id
  | succ n ih =>
      refine ContinuousLinearMap.ext fun g ↦ Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
        (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
      rw [pow_succ', mul_apply_eq_comp, ← ih,
        setIntegral_perronFrobeniusL1Real _ _ g hs, setIntegral_perronFrobeniusL1Real T hT _ hs,
        setIntegral_perronFrobeniusL1Real₀ (T^[n]) (hT.iterate n) g
          (hs.nullMeasurableSet.preimage hT),
        Function.iterate_succ', Set.preimage_comp]

omit [SigmaFinite μ] in
private lemma compMeasurePreserving_setIntegral_eq {𝕜 : Type*} [RCLike 𝕜] {T : X → X}
    (hT : MeasurePreserving T μ μ) (g : Lp 𝕜 1 μ) {s : Set X} (hs : MeasurableSet s) :
    ∫ x in T ⁻¹' s, (Lp.compMeasurePreserving T hT g) x ∂μ = ∫ x in s, g x ∂μ := by
  have hae : (T ⁻¹' s).indicator (⇑(Lp.compMeasurePreserving T hT g)) =ᵐ[μ]
      (T ⁻¹' s).indicator (fun x ↦ g (T x)) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving g hT] with x hx
    by_cases hxs : x ∈ T ⁻¹' s
    · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, hx, Function.comp_apply]
    · simp [hxs]
  rw [← integral_indicator (hT.measurable hs), integral_congr_ae hae, ← integral_indicator hs]
  have hcomp : (fun x ↦ (T ⁻¹' s).indicator (fun x ↦ g (T x)) x) =
      fun x ↦ (s.indicator (⇑g)) (T x) := by
    ext x; by_cases hxs : T x ∈ s <;> simp [hxs]
  rw [hcomp, ← integral_map hT.measurable.aemeasurable
    ((Lp.aestronglyMeasurable g).indicator hs |>.mono_ac hT.map_eq.absolutelyContinuous), hT.map_eq]

/-- Left-inverse property `P(g ∘ T) = g` for a `μ`-preserving map `T` on `Lp ℝ 1 μ`. -/
theorem perronFrobeniusL1Real_compMeasurePreserving {T : X → X} (hT : MeasurePreserving T μ μ)
    (g : Lp ℝ 1 μ) :
    perronFrobeniusL1Real T hT.quasiMeasurePreserving (Lp.compMeasurePreserving T hT g) = g := by
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
  rw [setIntegral_perronFrobeniusL1Real T hT.quasiMeasurePreserving _ hs,
    compMeasurePreserving_setIntegral_eq hT g hs]

omit [SigmaFinite μ] in
private lemma integral_simpleFunc_comp_mul {𝕜 : Type*} [RCLike 𝕜] {T : X → X}
    {g Pg : X → 𝕜} (hg : Integrable g μ) (hPg : Integrable Pg μ)
    (hset : ∀ {s : Set X}, MeasurableSet s → ∫ x in s, Pg x ∂μ = ∫ x in T ⁻¹' s, g x ∂μ)
    (hTmeas : AEMeasurable T μ) (s : SimpleFunc X 𝕜) :
    ∫ x, s (T x) * g x ∂μ = ∫ x, s x * Pg x ∂μ := by
  classical
  have hind : ∀ (t : Set X) (c : 𝕜), MeasurableSet t →
      ∫ x, t.indicator (fun _ ↦ c) (T x) * g x ∂μ =
        ∫ x, t.indicator (fun _ ↦ c) x * Pg x ∂μ := fun t c ht ↦ by
    have hL : (fun x ↦ t.indicator (fun _ ↦ c) (T x) * g x) =
        (T ⁻¹' t).indicator (fun x ↦ c * g x) := by ext x; by_cases hx : T x ∈ t <;> simp [hx]
    have hR : (fun x ↦ t.indicator (fun _ ↦ c) x * Pg x) =
        t.indicator (fun x ↦ c * Pg x) := by ext x; by_cases hx : x ∈ t <;> simp [hx]
    rw [hL, hR, integral_indicator₀ (hTmeas.nullMeasurableSet_preimage ht), integral_indicator ht,
      integral_const_mul, integral_const_mul, hset ht]
  have hs_eq : (s : X → 𝕜) = fun x ↦ ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun _ ↦ c) x := by
    ext x; rw [Finset.sum_eq_single (s x)]
    · simp
    · intro c _ hne; simp [Set.mem_preimage, Set.mem_singleton_iff, Ne.symm hne]
    · intro hmem; exact (hmem (s.mem_range_self x)).elim
  have hsumL : (fun x ↦ s (T x) * g x) =
      fun x ↦ ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun _ ↦ c) (T x) * g x := by
    ext x; rw [congr_fun hs_eq (T x), Finset.sum_mul]
  have hsumR : (fun x ↦ s x * Pg x) =
      fun x ↦ ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun _ ↦ c) x * Pg x := by
    ext x; rw [congr_fun hs_eq x, Finset.sum_mul]
  rw [hsumL, hsumR, integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun c _ ↦ hind _ c (s.measurableSet_preimage {c})
  · intro c _
    have heq : (fun x ↦ (s ⁻¹' {c}).indicator (fun _ ↦ c) x * Pg x) =
        (s ⁻¹' {c}).indicator (fun x ↦ c * Pg x) := by
      ext x; by_cases hx : x ∈ s ⁻¹' {c} <;> simp [hx]
    rw [heq]; exact (hPg.const_mul c).indicator (s.measurableSet_preimage {c})
  · intro c _
    have heq : (fun x ↦ (s ⁻¹' {c}).indicator (fun _ ↦ c) (T x) * g x) =
        (T ⁻¹' (s ⁻¹' {c})).indicator (fun x ↦ c * g x) := by
      ext x; by_cases hx : T x ∈ s ⁻¹' {c} <;> simp [hx]
    rw [heq]; exact (hg.const_mul c).integrableOn.integrable_indicator₀
      (hTmeas.nullMeasurableSet_preimage (s.measurableSet_preimage {c}))

omit [SigmaFinite μ] in
private lemma integral_comp_mul_of_setIntegral {𝕜 : Type*} [RCLike 𝕜] {T : X → X}
    (hT : QuasiMeasurePreserving T μ μ) {g Pg : X → 𝕜} (hg : Integrable g μ)
    (hPg : Integrable Pg μ)
    (hset : ∀ {s : Set X}, MeasurableSet s → ∫ x in s, Pg x ∂μ = ∫ x in T ⁻¹' s, g x ∂μ)
    {f : X → 𝕜} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ∫ x, f (T x) * g x ∂μ = ∫ x, f x * Pg x ∂μ := by
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  let f' := hf.mk f
  have hf' : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hae : f =ᵐ[μ] f' := hf.ae_eq_mk
  have hf'C₀ : ∀ᵐ x ∂μ, ‖f' x‖ ≤ C₀ :=
    (hae.and (hfC.mono fun x hx ↦ hx.trans (le_max_left C 0))).mono fun x ⟨h1, h2⟩ ↦ by
      rwa [← h1]
  let fn := hf'.approxBounded C₀
  have hfn_bound : ∀ n x, ‖fn n x‖ ≤ C₀ := fun n x ↦ hf'.norm_approxBounded_le hC₀ n x
  have hfn_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f' x)) :=
    hf'.tendsto_approxBounded_ae hf'C₀
  have hL_lim :
      Tendsto (fun n ↦ ∫ x, fn n (T x) * g x ∂μ) atTop (𝓝 (∫ x, f (T x) * g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ C₀ * ‖g x‖)
      (fun n ↦ (((fn n).measurable.comp_aemeasurable hT.aemeasurable).aestronglyMeasurable).mul
        hg.aestronglyMeasurable) (hg.norm.const_mul C₀)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hfn_bound n (T x)) (norm_nonneg _)) ?_
    filter_upwards [hT.ae hfn_lim, hT.ae_eq_comp hae] with x hx_lim hx_eq
    change f (T x) = f' (T x) at hx_eq; rw [hx_eq]; exact hx_lim.mul_const (g x)
  have hR_lim :
      Tendsto (fun n ↦ ∫ x, fn n x * Pg x ∂μ) atTop (𝓝 (∫ x, f x * Pg x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ C₀ * ‖Pg x‖)
      (fun n ↦ (fn n).stronglyMeasurable.aestronglyMeasurable.mul hPg.aestronglyMeasurable)
      (hPg.norm.const_mul C₀)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hfn_bound n x) (norm_nonneg _)) ?_
    filter_upwards [hfn_lim, hae] with x hx_lim hx_eq
    rw [hx_eq]; exact hx_lim.mul_const (Pg x)
  rw [show (fun n ↦ ∫ x, fn n (T x) * g x ∂μ) = fun n ↦ ∫ x, fn n x * Pg x ∂μ from
    funext fun n ↦ integral_simpleFunc_comp_mul hg hPg hset hT.aemeasurable (fn n)] at hL_lim
  exact tendsto_nhds_unique hL_lim hR_lim

omit [SigmaFinite μ] in
private lemma lpTop_ae_norm_le {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have hf : AEStronglyMeasurable (⇑f) μ := Lp.aestronglyMeasurable f
  filter_upwards [ae_le_eLpNormEssSup (f := (⇑f)) (μ := μ)] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top hf, ← ofReal_norm] at *
  have hne : eLpNormEssSup (⇑f) μ ≠ ∞ := by
    simpa [eLpNorm_exponent_top hf] using Lp.eLpNorm_ne_top f
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (hx.trans_eq (ENNReal.ofReal_toReal hne).symm)

/-- **$L^\infty$–$L^1$ duality for `MeasureTheory.perronFrobeniusL1Real`**:
`∫ x, f (T x) * g x ∂μ = ∫ x, f x * (perronFrobeniusL1Real T hT g) x ∂μ`. -/
theorem integral_comp_mul_perronFrobeniusL1Real (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (g : Lp ℝ 1 μ) :
    ∫ x, f (T x) * g x ∂μ = ∫ x, f x * (perronFrobeniusL1Real T hT g) x ∂μ :=
  integral_comp_mul_of_setIntegral hT (L1.integrable_coeFn g) (L1.integrable_coeFn _)
    (fun hs ↦ setIntegral_perronFrobeniusL1Real T hT g hs) hf hfC

/-- **$L^\infty$–$L^1$ duality for `MeasureTheory.perronFrobeniusL1Real`** with `f : Lp ℝ ⊤ μ`. -/
theorem integral_comp_mul_perronFrobeniusL1Real_lpTop (T : X → X)
    (hT : QuasiMeasurePreserving T μ μ) (f : Lp ℝ ⊤ μ) (g : Lp ℝ 1 μ) :
    ∫ x, f (T x) * g x ∂μ = ∫ x, f x * (perronFrobeniusL1Real T hT g) x ∂μ :=
  integral_comp_mul_perronFrobeniusL1Real T hT (Lp.aestronglyMeasurable f) (lpTop_ae_norm_le f) g

/-! #### Complex `L¹(μ; ℂ)` extension `perronFrobeniusL1` -/

/-- Underlying `Lp ℂ 1 μ` action of the complex Perron–Frobenius operator. -/
def perronFrobeniusL1Fun (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℂ 1 μ) : Lp ℂ 1 μ :=
  Complex.ofRealCLM.compLpL 1 μ (perronFrobeniusL1Real T hT (Complex.reCLM.compLpL 1 μ g)) +
    Complex.I •
      Complex.ofRealCLM.compLpL 1 μ (perronFrobeniusL1Real T hT (Complex.imCLM.compLpL 1 μ g))

private lemma coeFn_perronFrobeniusL1Fun {T : X → X} (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℂ 1 μ) :
    (perronFrobeniusL1Fun T hT g : X → ℂ) =ᵐ[μ]
      fun x ↦
        Complex.ofRealCLM (perronFrobeniusL1Real T hT (Complex.reCLM.compLpL 1 μ g) x) +
        Complex.I *
          Complex.ofRealCLM (perronFrobeniusL1Real T hT (Complex.imCLM.compLpL 1 μ g) x) := by
  set PRe := perronFrobeniusL1Real T hT (Complex.reCLM.compLpL 1 μ g)
  set PIm := perronFrobeniusL1Real T hT (Complex.imCLM.compLpL 1 μ g)
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL 1 μ PRe)
      (Complex.I • Complex.ofRealCLM.compLpL 1 μ PIm),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 1 μ PIm),
    Complex.ofRealCLM.coeFn_compLpL (p := 1) (μ := μ) PRe,
    Complex.ofRealCLM.coeFn_compLpL (p := 1) (μ := μ) PIm] with x hadd hI hof1 hof2
  dsimp only [perronFrobeniusL1Fun]
  rw [hadd, Pi.add_apply, hI, Pi.smul_apply, smul_eq_mul, hof1, hof2]

private lemma setIntegral_perronFrobeniusL1Fun {T : X → X} (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℂ 1 μ) {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, (perronFrobeniusL1Fun T hT g) x ∂μ = ∫ x in T ⁻¹' s, g x ∂μ := by
  set PRe := perronFrobeniusL1Real T hT (Complex.reCLM.compLpL 1 μ g)
  set PIm := perronFrobeniusL1Real T hT (Complex.imCLM.compLpL 1 μ g)
  have haeR : (g : X → ℂ) =ᵐ[μ] fun x ↦ Complex.ofRealCLM (Complex.reCLM.compLpL 1 μ g x) +
      Complex.I * Complex.ofRealCLM (Complex.imCLM.compLpL 1 μ g x) := by
    filter_upwards [Complex.reCLM.coeFn_compLpL (p := 1) (μ := μ) g,
      Complex.imCLM.coeFn_compLpL (p := 1) (μ := μ) g] with x hx1 hx2
    rw [hx1, hx2, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, mul_comm Complex.I]
    exact (Complex.re_add_im (g x)).symm
  rw [setIntegral_congr_ae hs ((coeFn_perronFrobeniusL1Fun hT g).mono fun x hx _ ↦ hx),
    integral_add (Complex.ofRealCLM.integrable_comp (L1.integrable_coeFn PRe)).integrableOn
      ((Complex.ofRealCLM.integrable_comp (L1.integrable_coeFn PIm)).const_mul _).integrableOn,
    integral_const_mul, integral_congr_ae (ae_restrict_of_ae haeR),
    integral_add (Complex.ofRealCLM.integrable_comp (L1.integrable_coeFn _)).integrableOn
      ((Complex.ofRealCLM.integrable_comp (L1.integrable_coeFn _)).const_mul _).integrableOn,
    integral_const_mul,
    Complex.ofRealCLM.integral_comp_comm (L1.integrable_coeFn PRe).integrableOn,
    Complex.ofRealCLM.integral_comp_comm (L1.integrable_coeFn PIm).integrableOn,
    Complex.ofRealCLM.integral_comp_comm (L1.integrable_coeFn _).integrableOn,
    Complex.ofRealCLM.integral_comp_comm (L1.integrable_coeFn _).integrableOn,
    setIntegral_perronFrobeniusL1Real T hT _ hs, setIntegral_perronFrobeniusL1Real T hT _ hs]

private lemma norm_perronFrobeniusL1Fun_le {T : X → X} (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℂ 1 μ) :
    ‖perronFrobeniusL1Fun T hT g‖ ≤ ‖g‖ := by
  let h := perronFrobeniusL1Fun T hT g
  let u : X → ℂ := fun x ↦ if h x = 0 then 0 else star (h x) / (‖h x‖ : ℂ)
  have hu_meas : AEStronglyMeasurable u μ := by
    have hm : Measurable (⇑h) := (Lp.stronglyMeasurable h).measurable
    refine (Measurable.ite (hm (measurableSet_singleton 0)) measurable_const
      ((Complex.continuous_conj.measurable.comp hm).div
        (Complex.continuous_ofReal.measurable.comp hm.norm))).aestronglyMeasurable
  have hu_bound : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1 := by
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only [u]; split_ifs with hx
    · simp
    · rw [norm_div, Complex.star_def, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hx)]
  have hu_mul : ∀ x, u x * h x = (‖h x‖ : ℂ) := by
    intro x; dsimp only [u]; split_ifs with hx
    · simp [hx]
    · have hne : (‖h x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hne]
  have hnorm_eq : (‖h‖ : ℂ) = ∫ x, u x * h x ∂μ := by
    rw [L1.norm_eq_integral_norm h]
    change Complex.ofRealCLM (∫ x, ‖h x‖ ∂μ) = _
    rw [← Complex.ofRealCLM.integral_comp_comm (L1.integrable_coeFn h).norm]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Complex.ofRealCLM_apply, hu_mul x])
  have hdual : ∫ x, u (T x) * g x ∂μ = ∫ x, u x * h x ∂μ :=
    integral_comp_mul_of_setIntegral hT (L1.integrable_coeFn g) (L1.integrable_coeFn h)
      (fun hs ↦ setIntegral_perronFrobeniusL1Fun hT g hs) hu_meas hu_bound
  have hnorm_le : ‖(‖h‖ : ℂ)‖ ≤ ∫ x, ‖g x‖ ∂μ := by
    rw [hnorm_eq, ← hdual]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (L1.integrable_coeFn g).norm ?_)
    filter_upwards [hT.ae hu_bound] with x hx
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hx
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hnorm_le
  simpa only [L1.norm_eq_integral_norm] using hnorm_le

/-- The **complex density Perron–Frobenius operator** on `Lp ℂ 1 μ` associated with a
quasi-measure-preserving self-map `T : X → X` on a σ-finite measure space `(X, μ)`. -/
def perronFrobeniusL1 (T : X → X) (hT : QuasiMeasurePreserving T μ μ) :
    Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous
    { toFun := perronFrobeniusL1Fun T hT
      map_add' := fun g₁ g₂ ↦ by simp only [perronFrobeniusL1Fun, map_add, smul_add]; abel
      map_smul' := fun c g ↦ by
        refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
          (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
        rw [setIntegral_perronFrobeniusL1Fun hT (c • g) hs, RingHom.id_apply]
        have hL : ∫ x in T ⁻¹' s, (c • g) x ∂μ = c * ∫ x in T ⁻¹' s, g x ∂μ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c g))
        have hR : ∫ x in s, (c • perronFrobeniusL1Fun T hT g) x ∂μ =
            c * ∫ x in s, (perronFrobeniusL1Fun T hT g) x ∂μ := by
          rw [← integral_const_mul]
          exact setIntegral_congr_ae hs ((Lp.coeFn_smul c _).mono fun x hx _ ↦ hx)
        rw [hL, hR, setIntegral_perronFrobeniusL1Fun hT g hs] }
    1 fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [one_mul] using norm_perronFrobeniusL1Fun_le hT g

/-- Definitional expansion of `MeasureTheory.perronFrobeniusL1`. -/
lemma perronFrobeniusL1_apply_def (T : X → X) (hT : QuasiMeasurePreserving T μ μ) (g : Lp ℂ 1 μ) :
    perronFrobeniusL1 T hT g =
      Complex.ofRealCLM.compLpL 1 μ (perronFrobeniusL1Real T hT (Complex.reCLM.compLpL 1 μ g)) +
      Complex.I • Complex.ofRealCLM.compLpL 1 μ
        (perronFrobeniusL1Real T hT (Complex.imCLM.compLpL 1 μ g)) := rfl

/-- Compatibility of `MeasureTheory.perronFrobeniusL1` with `Complex.ofRealCLM.compLpL 1 μ`. -/
theorem perronFrobeniusL1_ofReal (T : X → X) (hT : QuasiMeasurePreserving T μ μ) (g : Lp ℝ 1 μ) :
    perronFrobeniusL1 T hT (Complex.ofRealCLM.compLpL 1 μ g) =
      Complex.ofRealCLM.compLpL 1 μ (perronFrobeniusL1Real T hT g) := by
  have hre : Complex.reCLM.compLpL 1 μ (Complex.ofRealCLM.compLpL 1 μ g) = g := by
    refine Lp.ext ?_
    filter_upwards [Complex.reCLM.coeFn_compLpL (p := 1) (μ := μ) (Complex.ofRealCLM.compLpL 1 μ g),
      Complex.ofRealCLM.coeFn_compLpL (p := 1) (μ := μ) g] with x hx1 hx2
    rw [hx1, hx2, Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
  have him : Complex.imCLM.compLpL 1 μ (Complex.ofRealCLM.compLpL 1 μ g) = 0 := by
    refine Lp.ext ?_
    filter_upwards [Complex.imCLM.coeFn_compLpL (p := 1) (μ := μ) (Complex.ofRealCLM.compLpL 1 μ g),
      Complex.ofRealCLM.coeFn_compLpL (p := 1) (μ := μ) g,
      Lp.coeFn_zero ℝ 1 μ] with x hx1 hx2 hx0
    rw [hx1, hx2, hx0, Complex.imCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_im,
      Pi.zero_apply]
  rw [perronFrobeniusL1_apply_def, hre, him, map_zero, map_zero, smul_zero, add_zero]

/-- Contraction estimate for `MeasureTheory.perronFrobeniusL1`. -/
theorem norm_perronFrobeniusL1_apply_le (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℂ 1 μ) : ‖perronFrobeniusL1 T hT g‖ ≤ ‖g‖ :=
  norm_perronFrobeniusL1Fun_le hT g

/-- Operator norm bound `‖perronFrobeniusL1 T hT‖ ≤ 1`. -/
theorem norm_perronFrobeniusL1_le (T : X → X) (hT : QuasiMeasurePreserving T μ μ) :
    ‖perronFrobeniusL1 T hT‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Characterizing set-integral identity for `MeasureTheory.perronFrobeniusL1`. -/
theorem setIntegral_perronFrobeniusL1 (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℂ 1 μ) {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, (perronFrobeniusL1 T hT g) x ∂μ = ∫ x in T ⁻¹' s, g x ∂μ :=
  setIntegral_perronFrobeniusL1Fun hT g hs

private lemma setIntegral_perronFrobeniusL1₀ (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℂ 1 μ) {s : Set X} (hs : NullMeasurableSet s μ) :
    ∫ x in s, (perronFrobeniusL1 T hT g) x ∂μ = ∫ x in T ⁻¹' s, g x ∂μ := by
  obtain ⟨t, ht, hst⟩ := hs
  rw [setIntegral_congr_set hst, setIntegral_perronFrobeniusL1 T hT g ht,
    setIntegral_congr_set (hT.preimage_ae_eq hst.symm)]

/-- Markov integral preservation for `MeasureTheory.perronFrobeniusL1`. -/
@[simp]
theorem integral_perronFrobeniusL1 (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    (g : Lp ℂ 1 μ) : ∫ x, (perronFrobeniusL1 T hT g) x ∂μ = ∫ x, g x ∂μ := by
  rw [← setIntegral_univ, setIntegral_perronFrobeniusL1 T hT g MeasurableSet.univ,
    Set.preimage_univ, setIntegral_univ]

private lemma compLpL_perronFrobeniusL1 (L : ℂ →L[ℝ] ℝ) (T : X → X)
    (hT : QuasiMeasurePreserving T μ μ) (g : Lp ℂ 1 μ) :
    L.compLpL 1 μ (perronFrobeniusL1 T hT g) =
      perronFrobeniusL1Real T hT (L.compLpL 1 μ g) := by
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
  have hL : ∫ x in s, (L.compLpL 1 μ (perronFrobeniusL1 T hT g)) x ∂μ =
      L (∫ x in s, (perronFrobeniusL1 T hT g) x ∂μ) := by
    rw [setIntegral_congr_ae hs ((L.coeFn_compLpL (p := 1) (μ := μ) _).mono fun x hx _ ↦ hx),
      ← L.integral_comp_comm (L1.integrable_coeFn (perronFrobeniusL1 T hT g)).integrableOn]
  have hR : ∫ x in s, (perronFrobeniusL1Real T hT (L.compLpL 1 μ g)) x ∂μ =
      L (∫ x in T ⁻¹' s, g x ∂μ) := by
    rw [setIntegral_perronFrobeniusL1Real T hT _ hs,
      integral_congr_ae (ae_restrict_of_ae (L.coeFn_compLpL (p := 1) (μ := μ) g)),
      ← L.integral_comp_comm (L1.integrable_coeFn g).integrableOn]
  rw [hL, hR, setIntegral_perronFrobeniusL1 T hT g hs]

/-- Real-part compatibility of `MeasureTheory.perronFrobeniusL1`. -/
theorem re_perronFrobeniusL1 (T : X → X) (hT : QuasiMeasurePreserving T μ μ) (g : Lp ℂ 1 μ) :
    Complex.reCLM.compLpL 1 μ (perronFrobeniusL1 T hT g) =
      perronFrobeniusL1Real T hT (Complex.reCLM.compLpL 1 μ g) :=
  compLpL_perronFrobeniusL1 Complex.reCLM T hT g

/-- Imaginary-part compatibility of `MeasureTheory.perronFrobeniusL1`. -/
theorem im_perronFrobeniusL1 (T : X → X) (hT : QuasiMeasurePreserving T μ μ) (g : Lp ℂ 1 μ) :
    Complex.imCLM.compLpL 1 μ (perronFrobeniusL1 T hT g) =
      perronFrobeniusL1Real T hT (Complex.imCLM.compLpL 1 μ g) :=
  compLpL_perronFrobeniusL1 Complex.imCLM T hT g

/-- Identity map induces the identity on `Lp ℂ 1 μ`. -/
@[simp]
theorem perronFrobeniusL1_id :
    perronFrobeniusL1 (id : X → X) (QuasiMeasurePreserving.id μ) =
      ContinuousLinearMap.id ℂ (Lp ℂ 1 μ) := by
  refine ContinuousLinearMap.ext fun g ↦ Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
  rw [ContinuousLinearMap.id_apply, setIntegral_perronFrobeniusL1 _ _ g hs, Set.preimage_id]

/-- Covariant functoriality of `MeasureTheory.perronFrobeniusL1` under composition. -/
theorem perronFrobeniusL1_comp {S T : X → X}
    (hS : QuasiMeasurePreserving S μ μ) (hT : QuasiMeasurePreserving T μ μ) :
    perronFrobeniusL1 (S ∘ T) (hS.comp hT) =
      (perronFrobeniusL1 S hS).comp (perronFrobeniusL1 T hT) := by
  refine ContinuousLinearMap.ext fun g ↦ Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, setIntegral_perronFrobeniusL1 _ _ g hs,
    setIntegral_perronFrobeniusL1 S hS _ hs,
    setIntegral_perronFrobeniusL1₀ T hT g (hs.nullMeasurableSet.preimage hS), Set.preimage_comp]

/-- Iterated action of `MeasureTheory.perronFrobeniusL1` matches the operator power. -/
theorem perronFrobeniusL1_iterate {T : X → X} (hT : QuasiMeasurePreserving T μ μ) (n : ℕ) :
    perronFrobeniusL1 (T^[n]) (hT.iterate n) = (perronFrobeniusL1 T hT) ^ n := by
  induction n with
  | zero =>
      change perronFrobeniusL1 (id : X → X) (QuasiMeasurePreserving.id μ) = 1
      rw [ContinuousLinearMap.one_def]; exact perronFrobeniusL1_id
  | succ n ih =>
      refine ContinuousLinearMap.ext fun g ↦ Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
        (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
      rw [pow_succ', mul_apply_eq_comp, ← ih,
        setIntegral_perronFrobeniusL1 _ _ g hs, setIntegral_perronFrobeniusL1 T hT _ hs,
        setIntegral_perronFrobeniusL1₀ (T^[n]) (hT.iterate n) g
          (hs.nullMeasurableSet.preimage hT),
        Function.iterate_succ', Set.preimage_comp]

/-- Left-inverse property `P(g ∘ T) = g` for a `μ`-preserving map `T` on `Lp ℂ 1 μ`. -/
theorem perronFrobeniusL1_compMeasurePreserving {T : X → X} (hT : MeasurePreserving T μ μ)
    (g : Lp ℂ 1 μ) :
    perronFrobeniusL1 T hT.quasiMeasurePreserving (Lp.compMeasurePreserving T hT g) = g := by
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
  rw [setIntegral_perronFrobeniusL1 T hT.quasiMeasurePreserving _ hs,
    compMeasurePreserving_setIntegral_eq hT g hs]

/-- **$L^\infty$–$L^1$ duality for `MeasureTheory.perronFrobeniusL1`**:
`∫ x, f (T x) * g x ∂μ = ∫ x, f x * (perronFrobeniusL1 T hT g) x ∂μ`. -/
theorem integral_comp_mul_perronFrobeniusL1 (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (g : Lp ℂ 1 μ) :
    ∫ x, f (T x) * g x ∂μ = ∫ x, f x * (perronFrobeniusL1 T hT g) x ∂μ :=
  integral_comp_mul_of_setIntegral hT (L1.integrable_coeFn g) (L1.integrable_coeFn _)
    (fun hs ↦ setIntegral_perronFrobeniusL1 T hT g hs) hf hfC

/-- Conjugate $L^\infty$–$L^1$ duality for `MeasureTheory.perronFrobeniusL1`. -/
theorem integral_star_comp_mul_perronFrobeniusL1 (T : X → X) (hT : QuasiMeasurePreserving T μ μ)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (g : Lp ℂ 1 μ) :
    ∫ x, star (f (T x)) * g x ∂μ = ∫ x, star (f x) * (perronFrobeniusL1 T hT g) x ∂μ :=
  integral_comp_mul_perronFrobeniusL1 T hT (Complex.continuous_conj.comp_aestronglyMeasurable hf)
    (hfC.mono fun x hx ↦ by simpa only [Complex.star_def, Complex.norm_conj] using hx) g

/-- **$L^\infty$–$L^1$ duality for `MeasureTheory.perronFrobeniusL1`** with `f : Lp ℂ ⊤ μ`. -/
theorem integral_comp_mul_perronFrobeniusL1_lpTop (T : X → X)
    (hT : QuasiMeasurePreserving T μ μ) (f : Lp ℂ ⊤ μ) (g : Lp ℂ 1 μ) :
    ∫ x, f (T x) * g x ∂μ = ∫ x, f x * (perronFrobeniusL1 T hT g) x ∂μ :=
  integral_comp_mul_perronFrobeniusL1 T hT (Lp.aestronglyMeasurable f) (lpTop_ae_norm_le f) g

end DensityPerronFrobenius

/-! ### 3. Diffeomorphism Jacobian density formula -/

section JacobianFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Mutually inverse maps `T, S : E → E` with `T` measurable and `S` differentiable everywhere
make `T` quasi-measure-preserving with respect to any additive Haar measure `μ` on `E`. -/
theorem quasiMeasurePreserving_of_leftInverse_rightInverse (μ : Measure E) [μ.IsAddHaarMeasure]
    {T S : E → E} (hT : Measurable T) (hS : Differentiable ℝ S)
    (hST : Function.LeftInverse S T) (hTS : Function.RightInverse S T) :
    QuasiMeasurePreserving T μ μ := by
  refine ⟨hT.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply hT hs]
  have hpre : T ⁻¹' s = S '' s := by
    ext x
    exact ⟨fun hx ↦ ⟨T x, hx, hST x⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa [hTS y] using hy⟩
  rw [hpre]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hS.differentiableOn hμs

private lemma integrable_abs_det_fderiv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {T S : E → E} (hS : Differentiable ℝ S)
    (hST : Function.LeftInverse S T) (hTS : Function.RightInverse S T)
    {g : E → F} (hg : Integrable g μ) :
    Integrable (fun z ↦ |(fderiv ℝ S z).det| • g (S z)) μ := by
  rw [← integrableOn_univ]
  have huniv : S '' Set.univ = Set.univ := Set.image_univ.trans hST.surjective.range_eq
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ MeasurableSet.univ
    (fun z _ ↦ (hS z).hasFDerivAt.hasFDerivWithinAt) hTS.injective.injOn g
  rw [huniv, integrableOn_univ] at hiff
  exact hiff.mp hg

/-- **Diffeomorphism Jacobian formula for `MeasureTheory.perronFrobeniusL1Real`**:
`(perronFrobeniusL1Real T hqmp g) z = |(fderiv ℝ S z).det| * g (S z)` `μ`-a.e. -/
theorem perronFrobeniusL1Real_ae_eq_abs_det_fderiv_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    {T S : E → E} (hT : Measurable T) (hS : Differentiable ℝ S)
    (hST : Function.LeftInverse S T) (hTS : Function.RightInverse S T) (g : Lp ℝ 1 μ) :
    (perronFrobeniusL1Real T
      (quasiMeasurePreserving_of_leftInverse_rightInverse μ hT hS hST hTS) g : E → ℝ) =ᵐ[μ]
      fun z ↦ |(fderiv ℝ S z).det| * g (S z) := by
  have hint : Integrable (fun z ↦ |(fderiv ℝ S z).det| * g (S z)) μ := by
    simpa only [smul_eq_mul] using
      integrable_abs_det_fderiv_smul μ hS hST hTS (L1.integrable_coeFn g)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _) hint fun A hA _ ↦ ?_
  rw [setIntegral_perronFrobeniusL1Real T _ g hA]
  have hpre : T ⁻¹' A = S '' A := by
    ext x; exact ⟨fun hx ↦ ⟨T x, hx, hST x⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa [hTS y] using hy⟩
  rw [hpre]
  simpa only [smul_eq_mul] using integral_image_eq_integral_abs_det_fderiv_smul μ hA
    (fun z _ ↦ (hS z).hasFDerivAt.hasFDerivWithinAt) hTS.injective.injOn (⇑g)

/-- **Diffeomorphism Jacobian formula for `MeasureTheory.perronFrobeniusL1`**:
`(perronFrobeniusL1 T hqmp g) z = |(fderiv ℝ S z).det| • g (S z)` `μ`-a.e. -/
theorem perronFrobeniusL1_ae_eq_abs_det_fderiv_smul (μ : Measure E) [μ.IsAddHaarMeasure]
    {T S : E → E} (hT : Measurable T) (hS : Differentiable ℝ S)
    (hST : Function.LeftInverse S T) (hTS : Function.RightInverse S T) (g : Lp ℂ 1 μ) :
    (perronFrobeniusL1 T
      (quasiMeasurePreserving_of_leftInverse_rightInverse μ hT hS hST hTS) g : E → ℂ) =ᵐ[μ]
      fun z ↦ |(fderiv ℝ S z).det| • g (S z) := by
  have hint : Integrable (fun z ↦ |(fderiv ℝ S z).det| • g (S z)) μ :=
    integrable_abs_det_fderiv_smul μ hS hST hTS (L1.integrable_coeFn g)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _) hint fun A hA _ ↦ ?_
  rw [setIntegral_perronFrobeniusL1 T _ g hA]
  have hpre : T ⁻¹' A = S '' A := by
    ext x; exact ⟨fun hx ↦ ⟨T x, hx, hST x⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa [hTS y] using hy⟩
  rw [hpre]
  exact integral_image_eq_integral_abs_det_fderiv_smul μ hA
    (fun z _ ↦ (hS z).hasFDerivAt.hasFDerivWithinAt) hTS.injective.injOn (⇑g)

end JacobianFormula

section JacobianVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Specialization of `MeasureTheory.quasiMeasurePreserving_of_leftInverse_rightInverse` to
`volume`. -/
theorem quasiMeasurePreserving_volume_of_leftInverse_rightInverse {T S : E → E}
    (hT : Measurable T) (hS : Differentiable ℝ S)
    (hST : Function.LeftInverse S T) (hTS : Function.RightInverse S T) :
    QuasiMeasurePreserving T volume volume :=
  quasiMeasurePreserving_of_leftInverse_rightInverse volume hT hS hST hTS

/-- Specialization of `MeasureTheory.perronFrobeniusL1Real_ae_eq_abs_det_fderiv_mul` to
`volume`. -/
theorem perronFrobeniusL1Real_volume_ae_eq_abs_det_fderiv_mul {T S : E → E}
    (hT : Measurable T) (hS : Differentiable ℝ S)
    (hST : Function.LeftInverse S T) (hTS : Function.RightInverse S T)
    (g : Lp ℝ 1 (volume : Measure E)) :
    (perronFrobeniusL1Real T
      (quasiMeasurePreserving_volume_of_leftInverse_rightInverse hT hS hST hTS) g : E → ℝ)
        =ᵐ[volume]
      fun z ↦ |(fderiv ℝ S z).det| * g (S z) :=
  perronFrobeniusL1Real_ae_eq_abs_det_fderiv_mul volume hT hS hST hTS g

end JacobianVolume

/-! ### 4. $L^2$–$L^1$ embedding, Koopman duality, and spectral-measure bridge -/

section KoopmanSpectralBridge

variable {X : Type*} [MeasurableSpace X]

section L2ToL1

/-- Hölder norm bound embedding `Lp E 2 μ` into `Lp E 1 μ` on a finite measure space. -/
lemma norm_lpTwoToOne_le {E : Type*} [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ]
    (φ : Lp E 2 μ) :
    ‖(⟨(φ : X →ₘ[μ] E), Lp.antitone (by norm_num : (1 : ℝ≥0∞) ≤ 2) φ.prop⟩ : Lp E 1 μ)‖ ≤
      (μ Set.univ ^ (1 / 2 : ℝ)).toReal * ‖φ‖ := by
  have h12 : eLpNorm (⇑φ) 1 μ ≤
      eLpNorm (⇑φ) 2 μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (Lp.aestronglyMeasurable φ)
  have hexp : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hexp, mul_comm] at h12
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  change (eLpNorm (⇑(φ : X →ₘ[μ] E)) 1 μ).toReal ≤ _
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ?_ (Lp.eLpNorm_ne_top φ)) h12
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ)

/-- Continuous `𝕜`-linear inclusion `Lp E 2 μ →L[𝕜] Lp E 1 μ` on a finite measure space. -/
def lpTwoToOneCLM (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (μ : Measure X) [IsFiniteMeasure μ] : Lp E 2 μ →L[𝕜] Lp E 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨(φ : X →ₘ[μ] E), Lp.antitone (by norm_num : (1 : ℝ≥0∞) ≤ 2) φ.prop⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ((μ Set.univ ^ (1 / 2 : ℝ)).toReal)
    norm_lpTwoToOne_le

/-- Underlying `AEEqFun` representative of `MeasureTheory.lpTwoToOneCLM`. -/
@[simp]
theorem coe_lpTwoToOneCLM {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (μ : Measure X) [IsFiniteMeasure μ] (φ : Lp E 2 μ) :
    ((lpTwoToOneCLM 𝕜 E μ φ : Lp E 1 μ) : X →ₘ[μ] E) = (φ : X →ₘ[μ] E) := rfl

/-- Function coercion of `MeasureTheory.lpTwoToOneCLM` equals the original function coercion. -/
@[simp]
theorem coeFn_lpTwoToOneCLM {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (μ : Measure X) [IsFiniteMeasure μ] (φ : Lp E 2 μ) :
    ((lpTwoToOneCLM 𝕜 E μ φ : Lp E 1 μ) : X → E) = (φ : X → E) := rfl

/-- Norm bound for `MeasureTheory.lpTwoToOneCLM` on a finite measure space. -/
theorem norm_lpTwoToOneCLM_apply_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (μ : Measure X) [IsFiniteMeasure μ]
    (φ : Lp E 2 μ) :
    ‖lpTwoToOneCLM 𝕜 E μ φ‖ ≤ (μ Set.univ ^ (1 / 2 : ℝ)).toReal * ‖φ‖ :=
  norm_lpTwoToOne_le φ

/-- On a probability measure space, `MeasureTheory.lpTwoToOneCLM` is a contraction. -/
theorem norm_lpTwoToOneCLM_apply_le_of_isProbabilityMeasure {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (μ : Measure X)
    [IsProbabilityMeasure μ] (φ : Lp E 2 μ) :
    ‖lpTwoToOneCLM 𝕜 E μ φ‖ ≤ ‖φ‖ := by
  simpa only [measure_univ, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] using
    norm_lpTwoToOneCLM_apply_le (𝕜 := 𝕜) (E := E) μ φ

end L2ToL1

section PerronFrobeniusL2

variable {μ : Measure X}

/-- The **$L^2$ Perron–Frobenius operator** associated with a `μ`-preserving self-map
`T : X → X`, defined as the Hilbert-space adjoint `(koopmanL2CLM T hT)†` on `Lp ℂ 2 μ`. -/
def perronFrobeniusL2 (T : X → X) (hT : MeasurePreserving T μ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ContinuousLinearMap.adjoint (koopmanL2CLM T hT)

/-- Definitional unfolding of `MeasureTheory.perronFrobeniusL2`. -/
lemma perronFrobeniusL2_def (T : X → X) (hT : MeasurePreserving T μ μ) :
    perronFrobeniusL2 T hT = ContinuousLinearMap.adjoint (koopmanL2CLM T hT) := rfl

/-- Adjoint inner-product identity in the second slot. -/
theorem inner_perronFrobeniusL2_right (T : X → X) (hT : MeasurePreserving T μ μ)
    (φ ψ : Lp ℂ 2 μ) : ⟪φ, perronFrobeniusL2 T hT ψ⟫_ℂ = ⟪koopmanL2CLM T hT φ, ψ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (koopmanL2CLM T hT) φ ψ

/-- Adjoint inner-product identity in the first slot. -/
theorem inner_perronFrobeniusL2_left (T : X → X) (hT : MeasurePreserving T μ μ)
    (φ ψ : Lp ℂ 2 μ) : ⟪perronFrobeniusL2 T hT φ, ψ⟫_ℂ = ⟪φ, koopmanL2CLM T hT ψ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left (koopmanL2CLM T hT) ψ φ

/-- Operator norm bound `‖perronFrobeniusL2 T hT‖ ≤ 1`. -/
theorem norm_perronFrobeniusL2_le (T : X → X) (hT : MeasurePreserving T μ μ) :
    ‖perronFrobeniusL2 T hT‖ ≤ 1 := by
  rw [perronFrobeniusL2_def, LinearIsometryEquiv.norm_map]; exact norm_koopmanL2CLM_le T hT

/-- Contraction estimate `‖perronFrobeniusL2 T hT ψ‖ ≤ ‖ψ‖`. -/
theorem norm_perronFrobeniusL2_apply_le (T : X → X) (hT : MeasurePreserving T μ μ)
    (ψ : Lp ℂ 2 μ) : ‖perronFrobeniusL2 T hT ψ‖ ≤ ‖ψ‖ :=
  (ContinuousLinearMap.le_opNorm _ ψ).trans
    (mul_le_of_le_one_left (norm_nonneg ψ) (norm_perronFrobeniusL2_le T hT))

/-- Identity map induces the identity on `Lp ℂ 2 μ`. -/
@[simp]
theorem perronFrobeniusL2_id :
    perronFrobeniusL2 (id : X → X) (MeasurePreserving.id μ) =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  rw [perronFrobeniusL2_def, koopmanL2CLM_id, ContinuousLinearMap.adjoint_id]

/-- Covariant functoriality of `MeasureTheory.perronFrobeniusL2` under composition. -/
theorem perronFrobeniusL2_comp {S T : X → X}
    (hS : MeasurePreserving S μ μ) (hT : MeasurePreserving T μ μ) :
    perronFrobeniusL2 (S ∘ T) (hS.comp hT) =
      (perronFrobeniusL2 S hS).comp (perronFrobeniusL2 T hT) := by
  rw [perronFrobeniusL2_def, koopmanL2CLM_comp hS hT, ContinuousLinearMap.adjoint_comp]; rfl

/-- Iterated action of `MeasureTheory.perronFrobeniusL2` matches the operator power. -/
theorem perronFrobeniusL2_iterate {T : X → X} (hT : MeasurePreserving T μ μ) (n : ℕ) :
    perronFrobeniusL2 (T^[n]) (hT.iterate n) = perronFrobeniusL2 T hT ^ n := by
  induction n with
  | zero =>
      change perronFrobeniusL2 (id : X → X) (MeasurePreserving.id μ) = 1
      rw [ContinuousLinearMap.one_def]
      exact perronFrobeniusL2_id
  | succ n ih =>
      refine ContinuousLinearMap.ext fun φ ↦ ext_inner_right ℂ fun ψ ↦ ?_
      rw [inner_perronFrobeniusL2_left, pow_succ', mul_apply_eq_comp,
        inner_perronFrobeniusL2_left, ← ih, inner_perronFrobeniusL2_left,
        ← ContinuousLinearMap.comp_apply, ← koopmanL2CLM_comp hT (hT.iterate n)]
      congr 1
      refine Lp.ext ?_
      filter_upwards [coeFn_koopmanL2 (T^[n + 1]) (hT.iterate (n + 1)) ψ,
        coeFn_koopmanL2 (T ∘ T^[n]) (hT.comp (hT.iterate n)) ψ] with x hx1 hx2
      change (koopmanL2 (T^[n + 1]) (hT.iterate (n + 1)) ψ : X → ℂ) x =
        (koopmanL2 (T ∘ T^[n]) (hT.comp (hT.iterate n)) ψ : X → ℂ) x
      rw [hx1, hx2, Function.comp_apply, Function.comp_apply, Function.iterate_succ_apply']
      rfl

/-- Left-inverse property `P ∘ U = id` on `Lp ℂ 2 μ` for any `μ`-preserving map `T`. -/
@[simp]
theorem perronFrobeniusL2_comp_koopmanL2CLM (T : X → X) (hT : MeasurePreserving T μ μ) :
    (perronFrobeniusL2 T hT).comp (koopmanL2CLM T hT) =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  refine ContinuousLinearMap.ext fun φ ↦ ext_inner_right ℂ fun ψ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    inner_perronFrobeniusL2_left, koopmanL2CLM_apply, koopmanL2CLM_apply,
    inner_koopmanL2_map_map]

/-- On any σ-finite measure space, `perronFrobeniusL2` agrees `μ`-a.e. with `perronFrobeniusL1`
on `L¹ ∩ L²`. -/
theorem perronFrobeniusL2_ae_eq_perronFrobeniusL1 [SigmaFinite μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {ψ₁ : Lp ℂ 1 μ} {ψ₂ : Lp ℂ 2 μ}
    (hψ : (ψ₁ : X → ℂ) =ᵐ[μ] (ψ₂ : X → ℂ)) :
    (perronFrobeniusL2 T hT ψ₂ : X → ℂ) =ᵐ[μ]
      (perronFrobeniusL1 T hT.quasiMeasurePreserving ψ₁ : X → ℂ) := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hμs ↦ by
      have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa [Measure.restrict_apply_univ] using hμs⟩
      exact ((Lp.memLp _).restrict s).integrable (by norm_num))
    (fun s _ _ ↦ (L1.integrable_coeFn _).integrableOn) fun s hs hμs ↦ ?_
  let χ : Lp ℂ 2 μ := indicatorConstLp 2 hs hμs.ne (1 : ℂ)
  have hL : ∫ x in s, (perronFrobeniusL2 T hT ψ₂) x ∂μ = ⟪χ, perronFrobeniusL2 T hT ψ₂⟫_ℂ := by
    rw [L2.inner_def, ← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))]
      with x hx
    rw [RCLike.inner_apply, hx]
    by_cases hxs : x ∈ s <;> simp [hxs]
  have hM : ⟪koopmanL2CLM T hT χ, ψ₂⟫_ℂ = ∫ x in T ⁻¹' s, ψ₁ x ∂μ := by
    rw [L2.inner_def, ← integral_indicator (hT.measurable hs)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_koopmanL2 T hT χ,
      hT.quasiMeasurePreserving.ae (indicatorConstLp_coeFn (p := 2) (hs := hs)
        (hμs := hμs.ne) (c := (1 : ℂ))), hψ] with x hx1 hx2 hxψ
    change (koopmanL2CLM T hT χ : X → ℂ) x = χ (T x) at hx1
    rw [RCLike.inner_apply, hx1, hx2, ← hxψ]
    by_cases hxs : T x ∈ s <;> simp [hxs]
  rw [hL, inner_perronFrobeniusL2_right, hM,
    setIntegral_perronFrobeniusL1 T hT.quasiMeasurePreserving ψ₁ hs]

/-- On a finite measure space, `MeasureTheory.perronFrobeniusL1` restricts to `L²(μ)` as
`MeasureTheory.perronFrobeniusL2`. -/
theorem lpTwoToOneCLM_perronFrobeniusL2 [IsFiniteMeasure μ] (T : X → X)
    (hT : MeasurePreserving T μ μ) (ψ : Lp ℂ 2 μ) :
    lpTwoToOneCLM ℂ ℂ μ (perronFrobeniusL2 T hT ψ) =
      perronFrobeniusL1 T hT.quasiMeasurePreserving (lpTwoToOneCLM ℂ ℂ μ ψ) :=
  Lp.ext (perronFrobeniusL2_ae_eq_perronFrobeniusL1 hT
    (EventuallyEq.rfl : ((lpTwoToOneCLM ℂ ℂ μ ψ : Lp ℂ 1 μ) : X → ℂ) =ᵐ[μ] (ψ : X → ℂ)))

/-- Iterated coincidence of `perronFrobeniusL2` and `perronFrobeniusL1` on a finite measure
space. -/
theorem lpTwoToOneCLM_perronFrobeniusL2_pow [IsFiniteMeasure μ] (T : X → X)
    (hT : MeasurePreserving T μ μ) (n : ℕ) (ψ : Lp ℂ 2 μ) :
    lpTwoToOneCLM ℂ ℂ μ ((perronFrobeniusL2 T hT ^ n) ψ) =
      (perronFrobeniusL1 T hT.quasiMeasurePreserving ^ n) (lpTwoToOneCLM ℂ ℂ μ ψ) := by
  rw [← perronFrobeniusL2_iterate hT n, ← perronFrobeniusL1_iterate hT.quasiMeasurePreserving n]
  exact lpTwoToOneCLM_perronFrobeniusL2 (T^[n]) (hT.iterate n) ψ

/-- **$L^2$–$L^1$ Koopman–Perron–Frobenius adjoint identity**. -/
theorem inner_koopmanL2CLM_eq_integral_perronFrobeniusL1 [IsFiniteMeasure μ] (T : X → X)
    (hT : MeasurePreserving T μ μ) (φ ψ : Lp ℂ 2 μ) :
    ⟪koopmanL2CLM T hT φ, ψ⟫_ℂ =
      ∫ x, star ((φ : X → ℂ) x) *
        (perronFrobeniusL1 T hT.quasiMeasurePreserving (lpTwoToOneCLM ℂ ℂ μ ψ) : X → ℂ) x ∂μ := by
  rw [← inner_perronFrobeniusL2_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [perronFrobeniusL2_ae_eq_perronFrobeniusL1 hT
    (EventuallyEq.rfl : ((lpTwoToOneCLM ℂ ℂ μ ψ : Lp ℂ 1 μ) : X → ℂ) =ᵐ[μ] (ψ : X → ℂ))]
    with x hx
  rw [RCLike.inner_apply, Complex.star_def, hx, mul_comm]

end PerronFrobeniusL2

section SpectralBridge

variable {μ : Measure X}

/-- When `T ∘ S =ᵐ[μ] id`, `perronFrobeniusL2 T hT = koopmanL2CLM S hS`. -/
theorem perronFrobeniusL2_eq_koopmanL2CLM {T S : X → X} (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S μ μ) (hTS : T ∘ S =ᵐ[μ] id) :
    perronFrobeniusL2 T hT = koopmanL2CLM S hS :=
  continuousLinearMap_adjoint_koopmanL2CLM hT hS hTS

/-- Identification of `perronFrobeniusL2 T hT` with `koopmanL2ZPow hT hS hTS (-1)`. -/
theorem perronFrobeniusL2_eq_koopmanL2ZPow {T S : X → X} (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S μ μ) (hTS : T ∘ S =ᵐ[μ] id) :
    perronFrobeniusL2 T hT = (koopmanL2ZPow hT hS hTS (-1) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  rw [perronFrobeniusL2_eq_koopmanL2CLM hT hS hTS, coe_koopmanL2ZPow_neg_one]

/-- Identification of `perronFrobeniusL2 T hT ^ n` with `koopmanL2ZPow hT hS hTS (-(n : ℤ))`. -/
theorem perronFrobeniusL2_pow_eq_koopmanL2ZPow {T S : X → X} (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S μ μ) (hTS : T ∘ S =ᵐ[μ] id) (n : ℕ) :
    perronFrobeniusL2 T hT ^ n =
      (koopmanL2ZPow hT hS hTS (-(n : ℤ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  rw [perronFrobeniusL2_eq_koopmanL2CLM hT hS hTS, coe_koopmanL2ZPow_neg_ofNat]

/-- On a finite measure space, `perronFrobeniusL1 T` agrees with `koopmanL2CLM S` on `L²(μ)`. -/
theorem perronFrobeniusL1_lpTwoToOne_eq_koopmanL2CLM [IsFiniteMeasure μ] {T S : X → X}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ) (hTS : T ∘ S =ᵐ[μ] id)
    (ψ : Lp ℂ 2 μ) :
    perronFrobeniusL1 T hT.quasiMeasurePreserving (lpTwoToOneCLM ℂ ℂ μ ψ) =
      lpTwoToOneCLM ℂ ℂ μ (koopmanL2CLM S hS ψ) := by
  rw [← lpTwoToOneCLM_perronFrobeniusL2 T hT ψ, perronFrobeniusL2_eq_koopmanL2CLM hT hS hTS]

/-- Spectral moment formula in the second slot for `perronFrobeniusL2 T hT ^ n`. -/
theorem inner_perronFrobeniusL2_pow_right_eq_integral {T S : X → X}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ) (hTS : T ∘ S =ᵐ[μ] id)
    (n : ℕ) (φ : Lp ℂ 2 μ) :
    ⟪φ, (perronFrobeniusL2 T hT ^ n) φ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ (-(n : ℤ)) ∂(koopmanScalarMeasure hT hS hTS φ) := by
  rw [perronFrobeniusL2_pow_eq_koopmanL2ZPow hT hS hTS n]
  exact inner_koopmanL2ZPow_right_eq_integral hT hS hTS (-(n : ℤ)) φ

/-- Spectral moment formula in the first slot for `perronFrobeniusL2 T hT ^ n`. -/
theorem inner_perronFrobeniusL2_pow_left_eq_integral {T S : X → X}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ) (hTS : T ∘ S =ᵐ[μ] id)
    (n : ℕ) (φ : Lp ℂ 2 μ) :
    ⟪(perronFrobeniusL2 T hT ^ n) φ, φ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1, star (z : ℂ) ^ (-(n : ℤ)) ∂
        (koopmanScalarMeasure hT hS hTS φ) := by
  rw [perronFrobeniusL2_pow_eq_koopmanL2ZPow hT hS hTS n]
  exact inner_koopmanL2ZPow_left_eq_integral hT hS hTS (-(n : ℤ)) φ

/-- **Spectral Fourier coefficient via Perron–Frobenius** (`n : ℕ`). -/
theorem koopmanAngleFourierCoeff_eq_inner_perronFrobeniusL2_pow_right {T S : X → X}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ) (hTS : T ∘ S =ᵐ[μ] id)
    (φ : Lp ℂ 2 μ) (n : ℕ) :
    koopmanAngleFourierCoeff (koopmanAngleMeasure hT hS hTS φ) (n : ℤ) =
      (2 * Real.pi : ℂ)⁻¹ * ⟪φ, (perronFrobeniusL2 T hT ^ n) φ⟫_ℂ := by
  rw [koopmanAngleFourierCoeff_koopmanAngleMeasure hT hS hTS φ (n : ℤ),
    coe_koopmanL2ZPow_ofNat hT hS hTS n]
  congr 1
  have hadj : ContinuousLinearMap.adjoint (koopmanL2CLM T hT ^ n) =
      perronFrobeniusL2 T hT ^ n := by
    induction n with
    | zero => simp [ContinuousLinearMap.adjoint_one]
    | succ n ih =>
        rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
          ← perronFrobeniusL2_def, ih, ← ContinuousLinearMap.mul_def, ← pow_succ']
  rw [← ContinuousLinearMap.adjoint_inner_right (koopmanL2CLM T hT ^ n) φ φ, hadj]

/-- **Spectral Fourier coefficient via Perron–Frobenius** (`-(n : ℤ)`). -/
theorem koopmanAngleFourierCoeff_neg_eq_inner_perronFrobeniusL2_pow_left {T S : X → X}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ) (hTS : T ∘ S =ᵐ[μ] id)
    (φ : Lp ℂ 2 μ) (n : ℕ) :
    koopmanAngleFourierCoeff (koopmanAngleMeasure hT hS hTS φ) (-(n : ℤ)) =
      (2 * Real.pi : ℂ)⁻¹ * ⟪(perronFrobeniusL2 T hT ^ n) φ, φ⟫_ℂ := by
  rw [koopmanAngleFourierCoeff_koopmanAngleMeasure hT hS hTS φ (-(n : ℤ)),
    ← perronFrobeniusL2_pow_eq_koopmanL2ZPow hT hS hTS n]

/-- Integral expression of `a_n(ν_φ)` via `MeasureTheory.perronFrobeniusL1`. -/
theorem koopmanAngleFourierCoeff_eq_integral_perronFrobeniusL1_pow_right [IsFiniteMeasure μ]
    {T S : X → X} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hTS : T ∘ S =ᵐ[μ] id) (φ : Lp ℂ 2 μ) (n : ℕ) :
    koopmanAngleFourierCoeff (koopmanAngleMeasure hT hS hTS φ) (n : ℤ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ x, star ((φ : X → ℂ) x) *
        (((perronFrobeniusL1 T hT.quasiMeasurePreserving ^ n) (lpTwoToOneCLM ℂ ℂ μ φ)) :
          X → ℂ) x ∂μ := by
  rw [koopmanAngleFourierCoeff_eq_inner_perronFrobeniusL2_pow_right hT hS hTS φ n, L2.inner_def]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  have hpt := congr_arg (fun f : Lp ℂ 1 μ ↦ (f : X → ℂ) x)
    (lpTwoToOneCLM_perronFrobeniusL2_pow T hT n φ)
  rw [RCLike.inner_apply, Complex.star_def, mul_comm]
  exact congr_arg (star ((φ : X → ℂ) x) * ·) hpt

/-- Integral expression of `a_{-n}(ν_φ)` via `MeasureTheory.perronFrobeniusL1`. -/
theorem koopmanAngleFourierCoeff_neg_eq_integral_perronFrobeniusL1_pow_left [IsFiniteMeasure μ]
    {T S : X → X} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hTS : T ∘ S =ᵐ[μ] id) (φ : Lp ℂ 2 μ) (n : ℕ) :
    koopmanAngleFourierCoeff (koopmanAngleMeasure hT hS hTS φ) (-(n : ℤ)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ x, star (((perronFrobeniusL1 T hT.quasiMeasurePreserving ^ n)
        (lpTwoToOneCLM ℂ ℂ μ φ) : X → ℂ) x) * (φ : X → ℂ) x ∂μ := by
  rw [koopmanAngleFourierCoeff_neg_eq_inner_perronFrobeniusL2_pow_left hT hS hTS φ n, L2.inner_def]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  have hpt := congr_arg (fun f : Lp ℂ 1 μ ↦ (f : X → ℂ) x)
    (lpTwoToOneCLM_perronFrobeniusL2_pow T hT n φ)
  rw [RCLike.inner_apply, Complex.star_def, mul_comm]
  exact congr_arg (· * (φ : X → ℂ) x) (congr_arg star hpt)

end SpectralBridge

end KoopmanSpectralBridge

/-! ### 5. Concrete witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

/-- The doubling map `x ↦ (2 : ℕ) • x` on `AddCircle (1 : ℝ)` preserves normalized Haar measure.
-/
theorem measurePreserving_two_nsmul_haarAddCircle :
    MeasurePreserving (fun x : AddCircle (1 : ℝ) ↦ (2 : ℕ) • x)
      (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
  let dbl : AddCircle (1 : ℝ) →+ AddCircle (1 : ℝ) :=
    { toFun := fun x ↦ (2 : ℕ) • x, map_zero' := by simp, map_add' := fun x y ↦ nsmul_add x y 2 }
  refine AddMonoidHom.measurePreserving (f := dbl) (continuous_nsmul 2) ?_ rfl
  intro y; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨((t / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  change (2 : ℕ) • ((t / 2 : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ))
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ t two_ne_zero]

/-- The measure-level Perron–Frobenius operator of the circle doubling map fixes
`AddCircle.haarAddCircle`. -/
theorem perronFrobeniusMeasure_two_nsmul_haarAddCircle :
    perronFrobeniusMeasure (fun x : AddCircle (1 : ℝ) ↦ (2 : ℕ) • x)
      (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) = (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
  measurePreserving_two_nsmul_haarAddCircle.perronFrobeniusMeasure_eq

/-- Non-invariant pushforward witness: scaling `x ↦ 2 * x` on `(ℝ, volume)` does not fix
Lebesgue measure. -/
theorem perronFrobeniusMeasure_two_mul_volume_ne :
    perronFrobeniusMeasure (fun x : ℝ ↦ 2 * x) volume ≠ volume := by
  intro h
  have hev := congr_arg (fun m : Measure ℝ ↦ m (Set.Icc (0 : ℝ) 1)) h
  have hpre : (fun x : ℝ ↦ 2 * x) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [perronFrobeniusMeasure_apply (measurable_const_mul 2) measurableSet_Icc, hpre,
    Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero, ENNReal.ofReal_one] at hev
  have hlt : ENNReal.ofReal (1 / 2) < ENNReal.ofReal 1 :=
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  rw [ENNReal.ofReal_one, hev] at hlt
  exact lt_irrefl 1 hlt

/-- Dilation `x ↦ 2 * x` on `(ℝ, volume)` is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_two_mul_volume :
    QuasiMeasurePreserving (fun x : ℝ ↦ 2 * x) volume volume :=
  quasiMeasurePreserving_volume_of_leftInverse_rightInverse (S := fun y : ℝ ↦ (2 : ℝ)⁻¹ * y)
    (measurable_const_mul 2) (by fun_prop) (fun x ↦ by ring) (fun y ↦ by ring)

private lemma abs_det_fderiv_half_mul (z : ℝ) :
    |(fderiv ℝ (fun y : ℝ ↦ (2 : ℝ)⁻¹ * y) z).det| = (2 : ℝ)⁻¹ := by
  have hlin : (fun y : ℝ ↦ (2 : ℝ)⁻¹ * y) =
      ⇑((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) := by ext y; simp [smul_eq_mul]
  rw [hlin, ContinuousLinearMap.fderiv]
  change |LinearMap.det ((2 : ℝ)⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))| = (2 : ℝ)⁻¹
  rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]; norm_num

/-- Explicit 1D Jacobian density formula for dilation `T x = 2 * x` on `Lp ℝ 1 volume`. -/
theorem perronFrobeniusL1Real_two_mul_ae_eq (g : Lp ℝ 1 (volume : Measure ℝ)) :
    (perronFrobeniusL1Real (fun x : ℝ ↦ 2 * x) quasiMeasurePreserving_two_mul_volume g : ℝ → ℝ)
        =ᵐ[volume]
      fun z : ℝ ↦ (2 : ℝ)⁻¹ * g ((2 : ℝ)⁻¹ * z) := by
  have h := perronFrobeniusL1Real_volume_ae_eq_abs_det_fderiv_mul
    (S := fun y : ℝ ↦ (2 : ℝ)⁻¹ * y)
    (measurable_const_mul 2) (by fun_prop) (fun x ↦ by ring) (fun y ↦ by ring) g
  filter_upwards [h] with z hz; rwa [abs_det_fderiv_half_mul z] at hz

/-- Explicit evaluation of `perronFrobeniusL1Real (2 * ·)` on `1_{[0, 1]}`, yielding
`2⁻¹ • 1_{[0, 2]}` with unit integral and unit $L^1$ norm. -/
theorem perronFrobeniusL1Real_two_mul_indicator :
    let g : Lp ℝ 1 (volume : Measure ℝ) :=
      indicatorConstLp 1 (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
        (by simp [Real.volume_Icc]) (1 : ℝ)
    let Pg := perronFrobeniusL1Real (fun x : ℝ ↦ 2 * x) quasiMeasurePreserving_two_mul_volume g
    ‖g‖ = 1 ∧ ‖Pg‖ = 1 ∧ (∫ x, Pg x) = 1 ∧
      (Pg : ℝ → ℝ) =ᵐ[volume] (Set.Icc (0 : ℝ) 2).indicator (fun _ ↦ (2 : ℝ)⁻¹) := by
  intro g Pg
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_indicatorConstLp one_ne_zero (by simp)]; simp [Real.volume_real_Icc]
  have hg_ae : (g : ℝ → ℝ) =ᵐ[volume] (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hg_int : ∫ x, g x = 1 := by
    rw [integral_congr_ae hg_ae, integral_indicator measurableSet_Icc]; simp [Real.volume_real_Icc]
  have hPg_int : ∫ x, Pg x = 1 := by rw [integral_perronFrobeniusL1Real, hg_int]
  have hPg_ae : (Pg : ℝ → ℝ) =ᵐ[volume] (Set.Icc (0 : ℝ) 2).indicator (fun _ ↦ (2 : ℝ)⁻¹) := by
    have hqmp : QuasiMeasurePreserving (fun z : ℝ ↦ (2 : ℝ)⁻¹ * z) volume volume :=
      quasiMeasurePreserving_volume_of_leftInverse_rightInverse (S := fun y : ℝ ↦ 2 * y)
        (measurable_const_mul (2 : ℝ)⁻¹) (by fun_prop) (fun x ↦ by ring) (fun y ↦ by ring)
    refine (perronFrobeniusL1Real_two_mul_ae_eq g).trans ?_
    filter_upwards [hqmp.ae hg_ae] with z hz
    rw [hz]
    by_cases hz2 : z ∈ Set.Icc (0 : ℝ) 2
    · have hz1 : (2 : ℝ)⁻¹ * z ∈ Set.Icc (0 : ℝ) 1 := by
        simp only [Set.mem_Icc] at hz2 ⊢; constructor <;> linarith
      simp [hz2, hz1]
    · have hz1 : (2 : ℝ)⁻¹ * z ∉ Set.Icc (0 : ℝ) 1 := by
        intro h; apply hz2; simp only [Set.mem_Icc] at h ⊢; constructor <;> linarith
      simp [hz2, hz1]
  have hPg_norm : ‖Pg‖ = 1 := by
    rw [L1.norm_eq_integral_norm]
    have hae_norm : (fun x ↦ ‖Pg x‖) =ᵐ[volume]
        (Set.Icc (0 : ℝ) 2).indicator (fun _ ↦ (2 : ℝ)⁻¹) := by
      filter_upwards [hPg_ae] with x hx
      by_cases h : x ∈ Set.Icc (0 : ℝ) 2 <;> simp [hx, h]
    rw [integral_congr_ae hae_norm, integral_indicator measurableSet_Icc]
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero, max_eq_left
      (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact ⟨hg_norm, hPg_norm, hPg_int, hPg_ae⟩

/-- Irrational-rotation eigenvalue action of `perronFrobeniusL2` and `perronFrobeniusL1` on
`fourierLp 2 1` over `(AddCircle 1, haarAddCircle)`. -/
theorem irrationalRotation_perronFrobeniusL1_fourierLp_one :
    let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
    let μ := (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)
    let hf := measurePreserving_add_left μ a
    let φ := fourierLp (T := 1) 2 (1 : ℤ)
    perronFrobeniusL2 (a + ·) hf φ = star (@fourier 1 1 a) • φ ∧
      perronFrobeniusL1 (a + ·) hf.quasiMeasurePreserving (lpTwoToOneCLM ℂ ℂ μ φ) =
        star (@fourier 1 1 a) • lpTwoToOneCLM ℂ ℂ μ φ := by
  intro a μ hf φ
  have hmul : star (@fourier 1 1 a) * @fourier 1 1 a = 1 := by
    rw [Complex.star_def, Complex.conj_mul', fourier_one, Circle.norm_coe]; norm_num
  have hp2 : perronFrobeniusL2 (a + ·) hf φ = star (@fourier 1 1 a) • φ := by
    have heig : koopmanL2CLM (a + ·) hf φ = @fourier 1 1 a • φ :=
      irrationalRotation_koopmanL2CLM_fourier_one.2.1
    have hleft := congr_arg (perronFrobeniusL2 (a + ·) hf) heig
    rw [← ContinuousLinearMap.comp_apply, perronFrobeniusL2_comp_koopmanL2CLM,
      ContinuousLinearMap.id_apply, map_smul] at hleft
    calc perronFrobeniusL2 (a + ·) hf φ
        = (star (@fourier 1 1 a) * @fourier 1 1 a) • perronFrobeniusL2 (a + ·) hf φ := by
          rw [hmul, one_smul]
      _ = star (@fourier 1 1 a) • (@fourier 1 1 a • perronFrobeniusL2 (a + ·) hf φ) :=
          mul_smul _ _ _
      _ = star (@fourier 1 1 a) • φ := by rw [← hleft]
  exact ⟨hp2, by rw [← lpTwoToOneCLM_perronFrobeniusL2 (a + ·) hf φ, hp2, map_smul]⟩

/-- Exact spectral Fourier coefficient recovery via `perronFrobeniusL1` for irrational rotation
by `√2` on `(AddCircle 1, haarAddCircle)` and `φ = fourierLp 2 1`. -/
theorem irrationalRotation_koopmanAngleFourierCoeff_perronFrobeniusL1 (n : ℕ) :
    let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
    let μ := (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)
    let hf := measurePreserving_add_left μ a
    let hg := measurePreserving_add_left μ (-a)
    let hfg : (a + ·) ∘ (-a + ·) =ᵐ[μ] id := Eventually.of_forall fun x ↦ by simp
    let φ := fourierLp (T := 1) 2 (1 : ℤ)
    (2 * Real.pi : ℂ)⁻¹ * ∫ x, star ((φ : AddCircle (1 : ℝ) → ℂ) x) *
        (((perronFrobeniusL1 (a + ·) hf.quasiMeasurePreserving ^ n) (lpTwoToOneCLM ℂ ℂ μ φ)) :
          AddCircle (1 : ℝ) → ℂ) x ∂μ =
      (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * Real.sqrt 2) ∧
      koopmanAngleFourierCoeff (koopmanAngleMeasure hf hg hfg φ) (n : ℤ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ x, star ((φ : AddCircle (1 : ℝ) → ℂ) x) *
          (((perronFrobeniusL1 (a + ·) hf.quasiMeasurePreserving ^ n) (lpTwoToOneCLM ℂ ℂ μ φ)) :
            AddCircle (1 : ℝ) → ℂ) x ∂μ := by
  intro a μ hf hg hfg φ
  have h1 := koopmanAngleFourierCoeff_eq_integral_perronFrobeniusL1_pow_right hf hg hfg φ n
  have h2 := irrationalRotation_koopmanAngleFourierCoeff_fourierLp_one hf hg hfg (n : ℤ)
  exact ⟨h1.symm.trans h2, h1⟩

/-- **Non-QMP counterexample**: the constant map `T _ = (0 : ℝ)` on `(ℝ, volume)` is measurable,
yet assigns measure `⊤` to the null singleton `{0}` and fails `QuasiMeasurePreserving`. -/
theorem not_quasiMeasurePreserving_const_zero_volume :
    let T : ℝ → ℝ := fun _ ↦ 0
    Measurable T ∧ volume ({(0 : ℝ)} : Set ℝ) = 0 ∧
      perronFrobeniusMeasure T volume ({(0 : ℝ)} : Set ℝ) = ⊤ ∧
      ¬ (perronFrobeniusMeasure T volume ≪ volume) ∧
      ¬ QuasiMeasurePreserving T volume volume := by
  intro T
  have hm : Measurable T := measurable_const
  have h0 : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  have hpre : T ⁻¹' {(0 : ℝ)} = Set.univ := by ext x; simp [T]
  have hpf : perronFrobeniusMeasure T volume ({(0 : ℝ)} : Set ℝ) = ⊤ := by
    rw [perronFrobeniusMeasure_apply hm (measurableSet_singleton 0), hpre, Real.volume_univ]
  have hnotac : ¬ (perronFrobeniusMeasure T volume ≪ volume) := fun hac ↦
    ENNReal.top_ne_zero (hpf ▸ hac h0)
  exact ⟨hm, h0, hpf, hnotac, fun hqmp ↦ hnotac hqmp.absolutelyContinuous⟩

end Witnesses

end MeasureTheory
