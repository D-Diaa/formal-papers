module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import PaperLib.Analysis.Matrix.HermitianInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Two-Layer Neural Tangent Kernel: Parameter Spaces, Empirical Gram Matrices, and Population Blocks

This module formalizes the Euclidean parameter geometry, forward evaluation, empirical tangent Gram
matrix, gradient descent iteration, and population Neural Tangent Kernel (NTK) block decomposition
for two-layer neural networks using standard Lean axioms.

## Main declarations

- **Parameter spaces**: `HiddenParam`, `NeuronParam`, `NetworkParam`, `HiddenParam.weight`,
  `HiddenParam.bias`, `NeuronParam.hidden`, `NeuronParam.outWeight`, `hiddenProj`, `outWeightProj`,
  `hiddenMarginal`, inner-product/norm splittings, `finrank_*`, `paramTube`, `isCompact_paramTube`.
- **Two-layer network**: `ridgeFunc`, `evalNeuron`, `evalNetwork`, `evalNeuron_eq_sum_ridgeFunc`,
  `evalNetwork_eq_sum_ridgeFunc`, `contDiff_ridgeFunc`, `contDiff_evalNeuron`,
  `contDiff_evalNetwork`.
- **Loss, tangent Gram matrix, and GD**: `residual`, `squaredLoss`, `tangentGramMatrix`, `gdStep`,
  `gdIter`, `tangentGramMatrix_isHermitian`, `tangentGramMatrix_posSemidef`, `gradient_squaredLoss`.
- **Per-neuron and population NTK blocks**: `perNeuronPred`, `gradient_perNeuronPred`,
  `tangentGramMatrix_perNeuronPred`, `neuronObs`, `outWeightProj_gradient_neuronObs`,
  `inner_gradient_neuronObs`, `populationNTK`, `populationHiddenNTK`, `populationOutputNTK`,
  `populationNTK_posSemidef`, `populationHiddenNTK_posSemidef`, `populationOutputNTK_posSemidef`,
  `populationNTK_eq_add`, `populationNTK_sub_output_posSemidef`,
  `populationNTK_sub_hidden_posSemidef`, `le_minEigenvalue_populationNTK`,
  `populationNTK_posDef_of_output_posDef`, `populationNTK_posDef_of_hidden_posDef`.
- **Witnesses**: `evalNetwork_width_one`, `evalNetwork_width_one_id_witness`,
  `populationOutputNTK_dirac_posDef_witness`, `populationNTK_dirac_posDef_witness`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators InnerProductSpace Matrix Pointwise

namespace NeuralNetwork.TwoLayerNTK

/-! ### 1. Euclidean Parameter Spaces -/

section ParameterSpaces

/-- Hidden-unit parameter space `ℝ^{d₀} × ℝ` equipped with the Euclidean `ℓ²` inner product. -/
abbrev HiddenParam (d₀ : ℕ) : Type := WithLp 2 (EuclideanSpace ℝ (Fin d₀) × ℝ)

/-- Single-neuron parameter space `(ℝ^{d₀} × ℝ) × ℝ^{d₂}` with the Euclidean `ℓ²` inner product. -/
abbrev NeuronParam (d₀ d₂ : ℕ) : Type := WithLp 2 (HiddenParam d₀ × EuclideanSpace ℝ (Fin d₂))

/-- Width-`d₁` two-layer network parameter space equipped with the Euclidean `ℓ²` inner product. -/
abbrev NetworkParam (d₀ d₁ d₂ : ℕ) : Type := PiLp 2 (fun _ : Fin d₁ ↦ NeuronParam d₀ d₂)

/-- Construct a hidden-unit parameter from an input weight vector and a scalar bias. -/
@[expose] def HiddenParam.mk {d₀ : ℕ} (w : EuclideanSpace ℝ (Fin d₀)) (b : ℝ) : HiddenParam d₀ :=
  WithLp.toLp 2 (w, b)

/-- Input weight vector of a hidden-unit parameter. -/
@[expose] def HiddenParam.weight {d₀ : ℕ} (ξ : HiddenParam d₀) : EuclideanSpace ℝ (Fin d₀) :=
  ξ.ofLp.1

/-- Scalar bias of a hidden-unit parameter. -/
@[expose] def HiddenParam.bias {d₀ : ℕ} (ξ : HiddenParam d₀) : ℝ := ξ.ofLp.2

theorem HiddenParam.mk_def {d₀ : ℕ} (w : EuclideanSpace ℝ (Fin d₀)) (b : ℝ) :
    HiddenParam.mk w b = WithLp.toLp 2 (w, b) := by rfl

theorem HiddenParam.weight_def {d₀ : ℕ} (ξ : HiddenParam d₀) : ξ.weight = ξ.ofLp.1 := by rfl

theorem HiddenParam.bias_def {d₀ : ℕ} (ξ : HiddenParam d₀) : ξ.bias = ξ.ofLp.2 := by rfl

@[simp] theorem HiddenParam.weight_mk {d₀ : ℕ} (w : EuclideanSpace ℝ (Fin d₀)) (b : ℝ) :
    (HiddenParam.mk w b).weight = w := by rfl

@[simp] theorem HiddenParam.bias_mk {d₀ : ℕ} (w : EuclideanSpace ℝ (Fin d₀)) (b : ℝ) :
    (HiddenParam.mk w b).bias = b := by rfl

@[simp] theorem HiddenParam.weight_toLp {d₀ : ℕ} (w : EuclideanSpace ℝ (Fin d₀)) (b : ℝ) :
    HiddenParam.weight (WithLp.toLp 2 (w, b)) = w := by rfl

@[simp] theorem HiddenParam.bias_toLp {d₀ : ℕ} (w : EuclideanSpace ℝ (Fin d₀)) (b : ℝ) :
    HiddenParam.bias (WithLp.toLp 2 (w, b)) = b := by rfl

@[simp] theorem HiddenParam.mk_weight_bias {d₀ : ℕ} (ξ : HiddenParam d₀) :
    HiddenParam.mk ξ.weight ξ.bias = ξ := by rfl

@[simp] theorem HiddenParam.weight_zero (d₀ : ℕ) : (0 : HiddenParam d₀).weight = 0 := by rfl

@[simp] theorem HiddenParam.bias_zero (d₀ : ℕ) : (0 : HiddenParam d₀).bias = 0 := by rfl

@[simp] theorem HiddenParam.weight_add {d₀ : ℕ} (ξ₁ ξ₂ : HiddenParam d₀) :
    (ξ₁ + ξ₂).weight = ξ₁.weight + ξ₂.weight := by rfl

@[simp] theorem HiddenParam.bias_add {d₀ : ℕ} (ξ₁ ξ₂ : HiddenParam d₀) :
    (ξ₁ + ξ₂).bias = ξ₁.bias + ξ₂.bias := by rfl

@[simp] theorem HiddenParam.weight_sub {d₀ : ℕ} (ξ₁ ξ₂ : HiddenParam d₀) :
    (ξ₁ - ξ₂).weight = ξ₁.weight - ξ₂.weight := by rfl

@[simp] theorem HiddenParam.bias_sub {d₀ : ℕ} (ξ₁ ξ₂ : HiddenParam d₀) :
    (ξ₁ - ξ₂).bias = ξ₁.bias - ξ₂.bias := by rfl

@[simp] theorem HiddenParam.weight_neg {d₀ : ℕ} (ξ : HiddenParam d₀) :
    (-ξ).weight = -ξ.weight := by rfl

@[simp] theorem HiddenParam.bias_neg {d₀ : ℕ} (ξ : HiddenParam d₀) :
    (-ξ).bias = -ξ.bias := by rfl

@[simp] theorem HiddenParam.weight_smul {d₀ : ℕ} (c : ℝ) (ξ : HiddenParam d₀) :
    (c • ξ).weight = c • ξ.weight := by rfl

@[simp] theorem HiddenParam.bias_smul {d₀ : ℕ} (c : ℝ) (ξ : HiddenParam d₀) :
    (c • ξ).bias = c * ξ.bias := by rfl

/-- Extensionality for hidden-unit parameters in terms of weight and bias. -/
theorem HiddenParam.ext {d₀ : ℕ} {ξ₁ ξ₂ : HiddenParam d₀}
    (hw : ξ₁.weight = ξ₂.weight) (hb : ξ₁.bias = ξ₂.bias) : ξ₁ = ξ₂ :=
  (WithLp.equiv 2 (EuclideanSpace ℝ (Fin d₀) × ℝ)).injective (Prod.ext hw hb)

/-- Construct a single-neuron parameter from hidden parameters and an output weight vector. -/
@[expose] def NeuronParam.mk {d₀ d₂ : ℕ} (ξ : HiddenParam d₀) (a : EuclideanSpace ℝ (Fin d₂)) :
    NeuronParam d₀ d₂ := WithLp.toLp 2 (ξ, a)

/-- Hidden-layer parameter `(weight, bias)` of a single neuron. -/
@[expose] def NeuronParam.hidden {d₀ d₂ : ℕ} (z : NeuronParam d₀ d₂) : HiddenParam d₀ :=
  z.ofLp.1

/-- Output weight vector of a single neuron. -/
@[expose] def NeuronParam.outWeight {d₀ d₂ : ℕ} (z : NeuronParam d₀ d₂) :
    EuclideanSpace ℝ (Fin d₂) :=
  z.ofLp.2

theorem NeuronParam.mk_def {d₀ d₂ : ℕ} (ξ : HiddenParam d₀) (a : EuclideanSpace ℝ (Fin d₂)) :
    NeuronParam.mk ξ a = WithLp.toLp 2 (ξ, a) := by rfl

theorem NeuronParam.hidden_def {d₀ d₂ : ℕ} (z : NeuronParam d₀ d₂) : z.hidden = z.ofLp.1 := by rfl

theorem NeuronParam.outWeight_def {d₀ d₂ : ℕ} (z : NeuronParam d₀ d₂) :
    z.outWeight = z.ofLp.2 := by rfl

@[simp] theorem NeuronParam.hidden_mk {d₀ d₂ : ℕ} (ξ : HiddenParam d₀)
    (a : EuclideanSpace ℝ (Fin d₂)) : (NeuronParam.mk ξ a).hidden = ξ := by rfl

@[simp] theorem NeuronParam.outWeight_mk {d₀ d₂ : ℕ} (ξ : HiddenParam d₀)
    (a : EuclideanSpace ℝ (Fin d₂)) : (NeuronParam.mk ξ a).outWeight = a := by rfl

@[simp] theorem NeuronParam.hidden_toLp {d₀ d₂ : ℕ} (ξ : HiddenParam d₀)
    (a : EuclideanSpace ℝ (Fin d₂)) : NeuronParam.hidden (WithLp.toLp 2 (ξ, a)) = ξ := by rfl

@[simp] theorem NeuronParam.outWeight_toLp {d₀ d₂ : ℕ} (ξ : HiddenParam d₀)
    (a : EuclideanSpace ℝ (Fin d₂)) : NeuronParam.outWeight (WithLp.toLp 2 (ξ, a)) = a := by rfl

@[simp] theorem NeuronParam.mk_hidden_outWeight {d₀ d₂ : ℕ} (z : NeuronParam d₀ d₂) :
    NeuronParam.mk z.hidden z.outWeight = z := by rfl

@[simp] theorem NeuronParam.hidden_zero (d₀ d₂ : ℕ) : (0 : NeuronParam d₀ d₂).hidden = 0 := by rfl

@[simp] theorem NeuronParam.outWeight_zero (d₀ d₂ : ℕ) :
    (0 : NeuronParam d₀ d₂).outWeight = 0 := by rfl

@[simp] theorem NeuronParam.hidden_add {d₀ d₂ : ℕ} (z₁ z₂ : NeuronParam d₀ d₂) :
    (z₁ + z₂).hidden = z₁.hidden + z₂.hidden := by rfl

@[simp] theorem NeuronParam.outWeight_add {d₀ d₂ : ℕ} (z₁ z₂ : NeuronParam d₀ d₂) :
    (z₁ + z₂).outWeight = z₁.outWeight + z₂.outWeight := by rfl

@[simp] theorem NeuronParam.hidden_sub {d₀ d₂ : ℕ} (z₁ z₂ : NeuronParam d₀ d₂) :
    (z₁ - z₂).hidden = z₁.hidden - z₂.hidden := by rfl

@[simp] theorem NeuronParam.outWeight_sub {d₀ d₂ : ℕ} (z₁ z₂ : NeuronParam d₀ d₂) :
    (z₁ - z₂).outWeight = z₁.outWeight - z₂.outWeight := by rfl

@[simp] theorem NeuronParam.hidden_neg {d₀ d₂ : ℕ} (z : NeuronParam d₀ d₂) :
    (-z).hidden = -z.hidden := by rfl

@[simp] theorem NeuronParam.outWeight_neg {d₀ d₂ : ℕ} (z : NeuronParam d₀ d₂) :
    (-z).outWeight = -z.outWeight := by rfl

@[simp] theorem NeuronParam.hidden_smul {d₀ d₂ : ℕ} (c : ℝ) (z : NeuronParam d₀ d₂) :
    (c • z).hidden = c • z.hidden := by rfl

@[simp] theorem NeuronParam.outWeight_smul {d₀ d₂ : ℕ} (c : ℝ) (z : NeuronParam d₀ d₂) :
    (c • z).outWeight = c • z.outWeight := by rfl

/-- Extensionality for single-neuron parameters in terms of hidden and output components. -/
theorem NeuronParam.ext {d₀ d₂ : ℕ} {z₁ z₂ : NeuronParam d₀ d₂}
    (hh : z₁.hidden = z₂.hidden) (ho : z₁.outWeight = z₂.outWeight) : z₁ = z₂ :=
  (WithLp.equiv 2 (HiddenParam d₀ × EuclideanSpace ℝ (Fin d₂))).injective (Prod.ext hh ho)

/-- Continuous linear projection from `NeuronParam d₀ d₂` to `HiddenParam d₀`. -/
def hiddenProj (d₀ d₂ : ℕ) : NeuronParam d₀ d₂ →L[ℝ] HiddenParam d₀ :=
  (ContinuousLinearMap.fst ℝ (HiddenParam d₀) (EuclideanSpace ℝ (Fin d₂))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (HiddenParam d₀)
      (EuclideanSpace ℝ (Fin d₂))).toContinuousLinearMap

/-- Continuous linear projection from `NeuronParam d₀ d₂` to `EuclideanSpace ℝ (Fin d₂)`. -/
def outWeightProj (d₀ d₂ : ℕ) : NeuronParam d₀ d₂ →L[ℝ] EuclideanSpace ℝ (Fin d₂) :=
  (ContinuousLinearMap.snd ℝ (HiddenParam d₀) (EuclideanSpace ℝ (Fin d₂))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (HiddenParam d₀)
      (EuclideanSpace ℝ (Fin d₂))).toContinuousLinearMap

theorem hiddenProj_def (d₀ d₂ : ℕ) :
    hiddenProj d₀ d₂ =
      (ContinuousLinearMap.fst ℝ (HiddenParam d₀) (EuclideanSpace ℝ (Fin d₂))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (HiddenParam d₀)
          (EuclideanSpace ℝ (Fin d₂))).toContinuousLinearMap := by rfl

theorem outWeightProj_def (d₀ d₂ : ℕ) :
    outWeightProj d₀ d₂ =
      (ContinuousLinearMap.snd ℝ (HiddenParam d₀) (EuclideanSpace ℝ (Fin d₂))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (HiddenParam d₀)
          (EuclideanSpace ℝ (Fin d₂))).toContinuousLinearMap := by rfl

@[simp] theorem hiddenProj_apply {d₀ d₂ : ℕ} (z : NeuronParam d₀ d₂) :
    hiddenProj d₀ d₂ z = z.hidden := by rfl

@[simp] theorem outWeightProj_apply {d₀ d₂ : ℕ} (z : NeuronParam d₀ d₂) :
    outWeightProj d₀ d₂ z = z.outWeight := by rfl

/-- Pushforward of a neuron-parameter measure onto the hidden-parameter marginal. -/
def hiddenMarginal {d₀ d₂ : ℕ} (μ : Measure (NeuronParam d₀ d₂)) : Measure (HiddenParam d₀) :=
  μ.map (hiddenProj d₀ d₂)

theorem hiddenMarginal_def {d₀ d₂ : ℕ} (μ : Measure (NeuronParam d₀ d₂)) :
    hiddenMarginal μ = μ.map (hiddenProj d₀ d₂) := by rfl

/-- The hidden marginal of a probability measure is a probability measure. -/
theorem isProbabilityMeasure_hiddenMarginal {d₀ d₂ : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (hiddenMarginal μ) :=
  ⟨by rw [hiddenMarginal_def,
    Measure.map_apply (hiddenProj d₀ d₂).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Change-of-variables formula for integrating against `hiddenMarginal μ`. -/
theorem integral_hiddenMarginal {d₀ d₂ : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (NeuronParam d₀ d₂)) {g : HiddenParam d₀ → E}
    (hg : AEStronglyMeasurable g (hiddenMarginal μ)) :
    ∫ ξ, g ξ ∂(hiddenMarginal μ) = ∫ z, g z.hidden ∂μ := by
  simpa only [hiddenMarginal_def, hiddenProj_apply] using
    integral_map (hiddenProj d₀ d₂).continuous.measurable.aemeasurable hg

/-- Inner-product splitting on `HiddenParam d₀`. -/
theorem HiddenParam.inner_eq {d₀ : ℕ} (ξ₁ ξ₂ : HiddenParam d₀) :
    ⟪ξ₁, ξ₂⟫_ℝ = ⟪ξ₁.weight, ξ₂.weight⟫_ℝ + ξ₁.bias * ξ₂.bias := by
  rw [WithLp.prod_inner_apply]
  simp [HiddenParam.weight_def, HiddenParam.bias_def, mul_comm]

/-- Squared-norm splitting on `HiddenParam d₀`. -/
theorem HiddenParam.norm_sq_eq {d₀ : ℕ} (ξ : HiddenParam d₀) :
    ‖ξ‖ ^ 2 = ‖ξ.weight‖ ^ 2 + ξ.bias ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, HiddenParam.inner_eq, real_inner_self_eq_norm_sq]
  ring

/-- Inner-product splitting on `NeuronParam d₀ d₂`. -/
theorem NeuronParam.inner_eq {d₀ d₂ : ℕ} (z₁ z₂ : NeuronParam d₀ d₂) :
    ⟪z₁, z₂⟫_ℝ = ⟪z₁.hidden, z₂.hidden⟫_ℝ + ⟪z₁.outWeight, z₂.outWeight⟫_ℝ := by
  rw [WithLp.prod_inner_apply]; rfl

/-- Squared-norm splitting on `NeuronParam d₀ d₂`. -/
theorem NeuronParam.norm_sq_eq {d₀ d₂ : ℕ} (z : NeuronParam d₀ d₂) :
    ‖z‖ ^ 2 = ‖z.hidden‖ ^ 2 + ‖z.outWeight‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, NeuronParam.inner_eq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Inner-product splitting across hidden neurons on `NetworkParam d₀ d₁ d₂`. -/
theorem NetworkParam.inner_eq {d₀ d₁ d₂ : ℕ} (θ₁ θ₂ : NetworkParam d₀ d₁ d₂) :
    ⟪θ₁, θ₂⟫_ℝ = ∑ m : Fin d₁, ⟪θ₁ m, θ₂ m⟫_ℝ :=
  PiLp.inner_apply θ₁ θ₂

/-- Squared-norm splitting across hidden neurons on `NetworkParam d₀ d₁ d₂`. -/
theorem NetworkParam.norm_sq_eq {d₀ d₁ d₂ : ℕ} (θ : NetworkParam d₀ d₁ d₂) :
    ‖θ‖ ^ 2 = ∑ m : Fin d₁, ‖θ m‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, NetworkParam.inner_eq]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Real dimension of `HiddenParam d₀`. -/
theorem finrank_hiddenParam (d₀ : ℕ) : Module.finrank ℝ (HiddenParam d₀) = d₀ + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d₀) × ℝ)).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

/-- Real dimension of `NeuronParam d₀ d₂`. -/
theorem finrank_neuronParam (d₀ d₂ : ℕ) : Module.finrank ℝ (NeuronParam d₀ d₂) = d₀ + 1 + d₂ := by
  rw [(WithLp.linearEquiv 2 ℝ (HiddenParam d₀ × EuclideanSpace ℝ (Fin d₂))).finrank_eq,
    Module.finrank_prod, finrank_hiddenParam, finrank_euclideanSpace_fin]

/-- Real dimension of `NetworkParam d₀ d₁ d₂`. -/
theorem finrank_networkParam (d₀ d₁ d₂ : ℕ) :
    Module.finrank ℝ (NetworkParam d₀ d₁ d₂) = d₁ * (d₀ + 1 + d₂) := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin d₁ → NeuronParam d₀ d₂)).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_neuronParam]

/-- Closed `R`-neighborhood tube around the support of a neuron-parameter measure `μ`. -/
def paramTube {d₀ d₂ : ℕ} (μ : Measure (NeuronParam d₀ d₂)) (R : ℝ) : Set (NeuronParam d₀ d₂) :=
  {z | ∃ z₀ ∈ μ.support, ‖z - z₀‖ ≤ R}

theorem paramTube_def {d₀ d₂ : ℕ} (μ : Measure (NeuronParam d₀ d₂)) (R : ℝ) :
    paramTube μ R = {z | ∃ z₀ ∈ μ.support, ‖z - z₀‖ ≤ R} := by rfl

@[simp] theorem mem_paramTube {d₀ d₂ : ℕ} {μ : Measure (NeuronParam d₀ d₂)} {R : ℝ}
    {z : NeuronParam d₀ d₂} :
    z ∈ paramTube μ R ↔ ∃ z₀ ∈ μ.support, ‖z - z₀‖ ≤ R := by rfl

/-- If `μ.support` is compact, then the closed tube `paramTube μ R` is compact. -/
theorem isCompact_paramTube {d₀ d₂ : ℕ} {μ : Measure (NeuronParam d₀ d₂)}
    (hK : IsCompact μ.support) (R : ℝ) : IsCompact (paramTube μ R) := by
  have hEq : paramTube μ R = μ.support + Metric.closedBall (0 : NeuronParam d₀ d₂) R := by
    ext z
    simp only [mem_paramTube, Set.mem_add, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨z₀, hz₀, hle⟩; exact ⟨z₀, hz₀, z - z₀, hle, add_sub_cancel z₀ z⟩
    · rintro ⟨z₀, hz₀, v, hv, rfl⟩
      exact ⟨z₀, hz₀, by simpa only [add_sub_cancel_left] using hv⟩
  rw [hEq]
  exact hK.add (isCompact_closedBall (0 : NeuronParam d₀ d₂) R)

end ParameterSpaces

/-! ### 2. Two-Layer NTK Network and Ridge Functions -/

section TwoLayerNetwork

private def hiddenWeightProj (d₀ : ℕ) : HiddenParam d₀ →L[ℝ] EuclideanSpace ℝ (Fin d₀) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d₀)) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d₀)) ℝ).toContinuousLinearMap

private def hiddenBiasProj (d₀ : ℕ) : HiddenParam d₀ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d₀)) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d₀)) ℝ).toContinuousLinearMap

private lemma contDiff_preActivation {d₀ : ℕ} {n : WithTop ℕ∞} (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    ContDiff ℝ n (fun ξ : HiddenParam d₀ ↦ ⟪ξ.weight, x⟫_ℝ + γ * ξ.bias) := by
  have h1 : ContDiff ℝ n (fun ξ : HiddenParam d₀ ↦ ⟪hiddenWeightProj d₀ ξ, x⟫_ℝ) := by
    have hL : (fun w : EuclideanSpace ℝ (Fin d₀) ↦ ⟪w, x⟫_ℝ) = (innerSL ℝ x) := by
      ext w; exact real_inner_comm x w
    exact (hL ▸ (innerSL ℝ x).contDiff).comp (hiddenWeightProj d₀).contDiff
  exact h1.add (contDiff_const.mul (hiddenBiasProj d₀).contDiff)

/-- Vector-valued ridge function associated with hidden parameter `ξ` and output coordinate `q`. -/
def ridgeFunc {d₀ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ) (ξ : HiddenParam d₀) (q : Fin d₂)
    (x : EuclideanSpace ℝ (Fin d₀)) : EuclideanSpace ℝ (Fin d₂) :=
  σ (⟪ξ.weight, x⟫_ℝ + γ * ξ.bias) • EuclideanSpace.single q (1 : ℝ)

/-- Forward evaluation of a single neuron with activation `σ` and bias scaling `γ`. -/
def evalNeuron {d₀ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ) (z : NeuronParam d₀ d₂)
    (x : EuclideanSpace ℝ (Fin d₀)) : EuclideanSpace ℝ (Fin d₂) :=
  σ (⟪z.hidden.weight, x⟫_ℝ + γ * z.hidden.bias) • z.outWeight

/-- NTK-scaled forward evaluation of a width-`d₁` two-layer network. -/
def evalNetwork {d₀ d₁ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ) (θ : NetworkParam d₀ d₁ d₂)
    (x : EuclideanSpace ℝ (Fin d₀)) : EuclideanSpace ℝ (Fin d₂) :=
  (Real.sqrt (d₁ : ℝ))⁻¹ • ∑ m : Fin d₁, evalNeuron σ γ (θ m) x

theorem ridgeFunc_def {d₀ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ) (ξ : HiddenParam d₀) (q : Fin d₂) :
    ridgeFunc σ γ ξ q = fun x ↦
      σ (⟪ξ.weight, x⟫_ℝ + γ * ξ.bias) • EuclideanSpace.single q (1 : ℝ) := by rfl

theorem evalNeuron_def {d₀ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ) (z : NeuronParam d₀ d₂) :
    evalNeuron σ γ z = fun x ↦
      σ (⟪z.hidden.weight, x⟫_ℝ + γ * z.hidden.bias) • z.outWeight := by rfl

theorem evalNetwork_def {d₀ d₁ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ) (θ : NetworkParam d₀ d₁ d₂) :
    evalNetwork σ γ θ = fun x ↦
      (Real.sqrt (d₁ : ℝ))⁻¹ • ∑ m : Fin d₁, evalNeuron σ γ (θ m) x := by rfl

@[simp] theorem ridgeFunc_apply {d₀ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ) (ξ : HiddenParam d₀) (q : Fin d₂)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    ridgeFunc σ γ ξ q x = σ (⟪ξ.weight, x⟫_ℝ + γ * ξ.bias) • EuclideanSpace.single q (1 : ℝ) := by
  rfl

@[simp] theorem evalNeuron_apply {d₀ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ) (z : NeuronParam d₀ d₂)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    evalNeuron σ γ z x = σ (⟪z.hidden.weight, x⟫_ℝ + γ * z.hidden.bias) • z.outWeight := by rfl

@[simp] theorem evalNetwork_apply {d₀ d₁ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ) (θ : NetworkParam d₀ d₁ d₂)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    evalNetwork σ γ θ x =
      (Real.sqrt (d₁ : ℝ))⁻¹ • ∑ m : Fin d₁, evalNeuron σ γ (θ m) x := by rfl

/-- Expansion of a single neuron evaluation as a sum of coordinate ridge functions. -/
theorem evalNeuron_eq_sum_ridgeFunc {d₀ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ) (z : NeuronParam d₀ d₂)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    evalNeuron σ γ z x = ∑ q : Fin d₂, z.outWeight q • ridgeFunc σ γ z.hidden q x := by
  ext j
  simp only [evalNeuron_apply, ridgeFunc_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro q _ hqj; simp [hqj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Expansion of a two-layer network evaluation as a double sum of ridge functions. -/
theorem evalNetwork_eq_sum_ridgeFunc {d₀ d₁ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ)
    (θ : NetworkParam d₀ d₁ d₂) (x : EuclideanSpace ℝ (Fin d₀)) :
    evalNetwork σ γ θ x =
      (Real.sqrt (d₁ : ℝ))⁻¹ •
        ∑ m : Fin d₁, ∑ q : Fin d₂, (θ m).outWeight q • ridgeFunc σ γ (θ m).hidden q x := by
  rw [evalNetwork_apply]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ evalNeuron_eq_sum_ridgeFunc σ γ (θ m) x

/-- Parameter smoothness of `ridgeFunc` inherited from `ContDiff ℝ n σ`. -/
theorem contDiff_ridgeFunc {d₀ d₂ : ℕ} {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ)
    (γ : ℝ) (q : Fin d₂) (x : EuclideanSpace ℝ (Fin d₀)) :
    ContDiff ℝ n (fun ξ : HiddenParam d₀ ↦ ridgeFunc σ γ ξ q x) :=
  (hσ.comp (contDiff_preActivation γ x)).smul contDiff_const

/-- Parameter smoothness of `evalNeuron` inherited from `ContDiff ℝ n σ`. -/
theorem contDiff_evalNeuron {d₀ d₂ : ℕ} {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ)
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin d₀)) :
    ContDiff ℝ n (fun z : NeuronParam d₀ d₂ ↦ evalNeuron σ γ z x) :=
  (hσ.comp ((contDiff_preActivation γ x).comp (hiddenProj d₀ d₂).contDiff)).smul
    (outWeightProj d₀ d₂).contDiff

/-- Parameter smoothness of `evalNetwork` inherited from `ContDiff ℝ n σ`. -/
theorem contDiff_evalNetwork {d₀ d₁ d₂ : ℕ} {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ)
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin d₀)) :
    ContDiff ℝ n (fun θ : NetworkParam d₀ d₁ d₂ ↦ evalNetwork σ γ θ x) := by
  have hsum : ContDiff ℝ n (fun θ : NetworkParam d₀ d₁ d₂ ↦
      ∑ m : Fin d₁, evalNeuron σ γ (θ m) x) :=
    ContDiff.sum fun m _ ↦
      (contDiff_evalNeuron hσ γ x).comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d₁ ↦ NeuronParam d₀ d₂) m).contDiff
  exact (contDiff_const (c := (Real.sqrt (d₁ : ℝ))⁻¹)).smul hsum

end TwoLayerNetwork

/-! ### 3. Loss, Tangent Gram Matrix, and Gradient Descent -/

section ResidualAndLoss

variable {Θ : Type*}

/-- Residual vector `vT - P(θ)` in `ℝ^N`. -/
def residual {N : ℕ} (P : Fin N → Θ → ℝ) (vT : EuclideanSpace ℝ (Fin N)) (θ : Θ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ vT i - P i θ)

theorem residual_def {N : ℕ} (P : Fin N → Θ → ℝ) (vT : EuclideanSpace ℝ (Fin N)) (θ : Θ) :
    residual P vT θ = WithLp.toLp 2 (fun i ↦ vT i - P i θ) := by rfl

@[simp] theorem residual_apply {N : ℕ} (P : Fin N → Θ → ℝ) (vT : EuclideanSpace ℝ (Fin N)) (θ : Θ)
    (i : Fin N) : residual P vT θ i = vT i - P i θ := by rfl

/-- Squared Euclidean residual loss `‖vT - P(θ)‖²`. -/
def squaredLoss {N : ℕ} (P : Fin N → Θ → ℝ) (vT : EuclideanSpace ℝ (Fin N)) (θ : Θ) : ℝ :=
  ‖residual P vT θ‖ ^ 2

theorem squaredLoss_def {N : ℕ} (P : Fin N → Θ → ℝ) (vT : EuclideanSpace ℝ (Fin N)) (θ : Θ) :
    squaredLoss P vT θ = ‖residual P vT θ‖ ^ 2 := by rfl

@[simp] theorem squaredLoss_apply {N : ℕ} (P : Fin N → Θ → ℝ) (vT : EuclideanSpace ℝ (Fin N))
    (θ : Θ) : squaredLoss P vT θ = ‖residual P vT θ‖ ^ 2 := by rfl

/-- Coordinate-sum expansion of the squared Euclidean residual loss. -/
theorem squaredLoss_eq_sum {N : ℕ} (P : Fin N → Θ → ℝ) (vT : EuclideanSpace ℝ (Fin N)) (θ : Θ) :
    squaredLoss P vT θ = ∑ i : Fin N, (vT i - P i θ) ^ 2 := by
  rw [squaredLoss_apply, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of the squared Euclidean residual loss. -/
theorem squaredLoss_nonneg {N : ℕ} (P : Fin N → Θ → ℝ) (vT : EuclideanSpace ℝ (Fin N)) (θ : Θ) :
    0 ≤ squaredLoss P vT θ :=
  sq_nonneg _

end ResidualAndLoss

section GramAndGD

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- Empirical tangent Gram matrix `(⟨∇P_i(θ), ∇P_j(θ)⟩)_{i,j}`. -/
def tangentGramMatrix {N : ℕ} (P : Fin N → Θ → ℝ) (θ : Θ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪gradient (P i) θ, gradient (P j) θ⟫_ℝ

theorem tangentGramMatrix_def {N : ℕ} (P : Fin N → Θ → ℝ) (θ : Θ) :
    tangentGramMatrix P θ = Matrix.of fun i j ↦ ⟪gradient (P i) θ, gradient (P j) θ⟫_ℝ := by rfl

@[simp] theorem tangentGramMatrix_apply {N : ℕ} (P : Fin N → Θ → ℝ) (θ : Θ) (i j : Fin N) :
    tangentGramMatrix P θ i j = ⟪gradient (P i) θ, gradient (P j) θ⟫_ℝ := by rfl

/-- Identification of `tangentGramMatrix` with Mathlib's `Matrix.gram`. -/
theorem tangentGramMatrix_eq_gram {N : ℕ} (P : Fin N → Θ → ℝ) (θ : Θ) :
    tangentGramMatrix P θ = Matrix.gram ℝ (fun i ↦ gradient (P i) θ) := by
  ext i j; simp [Matrix.gram_apply]

/-- The empirical tangent Gram matrix is positive semidefinite. -/
theorem tangentGramMatrix_posSemidef {N : ℕ} (P : Fin N → Θ → ℝ) (θ : Θ) :
    (tangentGramMatrix P θ).PosSemidef := by
  rw [tangentGramMatrix_eq_gram]
  exact Matrix.posSemidef_gram ℝ (fun i ↦ gradient (P i) θ)

/-- The empirical tangent Gram matrix is symmetric (Hermitian over `ℝ`). -/
theorem tangentGramMatrix_isHermitian {N : ℕ} (P : Fin N → Θ → ℝ) (θ : Θ) :
    (tangentGramMatrix P θ).IsHermitian :=
  (tangentGramMatrix_posSemidef P θ).isHermitian

/-- One step of gradient descent with step size `η` on objective `L`. -/
def gdStep (L : Θ → ℝ) (η : ℝ) (θ : Θ) : Θ := θ - η • gradient L θ

theorem gdStep_def (L : Θ → ℝ) (η : ℝ) : gdStep L η = fun θ ↦ θ - η • gradient L θ := by rfl

@[simp] theorem gdStep_apply (L : Θ → ℝ) (η : ℝ) (θ : Θ) :
    gdStep L η θ = θ - η • gradient L θ := by rfl

/-- Sequence of iterates produced by gradient descent starting from `θ₀`. -/
@[expose] def gdIter (L : Θ → ℝ) (η : ℝ) (θ₀ : Θ) : ℕ → Θ
  | 0 => θ₀
  | k + 1 => gdStep L η (gdIter L η θ₀ k)

theorem gdIter_def (L : Θ → ℝ) (η : ℝ) (θ₀ : Θ) :
    gdIter L η θ₀ 0 = θ₀ ∧ ∀ k : ℕ, gdIter L η θ₀ (k + 1) = gdStep L η (gdIter L η θ₀ k) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp] theorem gdIter_zero (L : Θ → ℝ) (η : ℝ) (θ₀ : Θ) : gdIter L η θ₀ 0 = θ₀ := by rfl

@[simp] theorem gdIter_succ (L : Θ → ℝ) (η : ℝ) (θ₀ : Θ) (k : ℕ) :
    gdIter L η θ₀ (k + 1) = gdStep L η (gdIter L η θ₀ k) := by rfl

/-- Gradient formula for the squared residual loss:
`∇ L(θ) = -2 ∑_i (vT_i - P_i(θ)) • ∇ P_i(θ)`. -/
theorem gradient_squaredLoss {N : ℕ} (P : Fin N → Θ → ℝ) (vT : EuclideanSpace ℝ (Fin N)) (θ : Θ)
    (hP : ∀ i, DifferentiableAt ℝ (P i) θ) :
    gradient (squaredLoss P vT) θ =
      (-2 : ℝ) • ∑ i : Fin N, (residual P vT θ i) • gradient (P i) θ := by
  have hfun : squaredLoss P vT = fun x ↦ ∑ i : Fin N, (vT i - P i x) ^ 2 := by
    ext x; exact squaredLoss_eq_sum P vT x
  rw [hfun]
  have hterm : ∀ i : Fin N,
      HasFDerivAt (fun x ↦ (vT i - P i x) ^ 2)
        (InnerProductSpace.toDual ℝ Θ ((-2 * (vT i - P i θ)) • gradient (P i) θ)) θ := by
    intro i
    have hPi := hasGradientAt_iff_hasFDerivAt.mp (hP i).hasGradientAt
    have hsub : HasFDerivAt (fun x ↦ vT i - P i x)
        (-InnerProductSpace.toDual ℝ Θ (gradient (P i) θ)) θ := by
      simpa only [zero_sub] using (hasFDerivAt_const (vT i) θ).fun_sub hPi
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (vT i - P i θ)) (vT i - P i θ) := by
      simpa using hasDerivAt_pow 2 (vT i - P i θ)
    refine (hsq.comp_hasFDerivAt θ hsub).congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_neg, Pi.neg_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  have hgrad : HasGradientAt (fun x ↦ ∑ i : Fin N, (vT i - P i x) ^ 2)
      ((-2 : ℝ) • ∑ i : Fin N, (residual P vT θ i) • gradient (P i) θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hsum.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_sum, Finset.sum_apply,
      inner_smul_left, sum_inner, RCLike.conj_to_real, Finset.mul_sum, residual_apply, mul_assoc]
  exact hgrad.gradient

end GramAndGD

/-! ### 4. Per-Neuron Additive Representation and Population NTK Block Decomposition -/

section PerNeuronAndPopulationNTK

/-- Width-`d₁` additive per-neuron prediction `d₁^{-1/2} ∑_m h_i(θ_m)`. -/
def perNeuronPred {d₀ d₁ d₂ N : ℕ} (h : Fin N → NeuronParam d₀ d₂ → ℝ) (i : Fin N)
    (θ : NetworkParam d₀ d₁ d₂) : ℝ :=
  (Real.sqrt (d₁ : ℝ))⁻¹ * ∑ m : Fin d₁, h i (θ m)

theorem perNeuronPred_def {d₀ d₁ d₂ N : ℕ} (h : Fin N → NeuronParam d₀ d₂ → ℝ) (i : Fin N) :
    perNeuronPred h i = fun θ : NetworkParam d₀ d₁ d₂ ↦
      (Real.sqrt (d₁ : ℝ))⁻¹ * ∑ m : Fin d₁, h i (θ m) := by rfl

@[simp] theorem perNeuronPred_apply {d₀ d₁ d₂ N : ℕ} (h : Fin N → NeuronParam d₀ d₂ → ℝ)
    (i : Fin N) (θ : NetworkParam d₀ d₁ d₂) :
    perNeuronPred h i θ = (Real.sqrt (d₁ : ℝ))⁻¹ * ∑ m : Fin d₁, h i (θ m) := by rfl

/-- Componentwise gradient of an additive per-neuron prediction `perNeuronPred h i`. -/
theorem gradient_perNeuronPred {d₀ d₁ d₂ N : ℕ} (h : Fin N → NeuronParam d₀ d₂ → ℝ)
    (i : Fin N) (θ : NetworkParam d₀ d₁ d₂)
    (hh : ∀ m : Fin d₁, DifferentiableAt ℝ (h i) (θ m)) (m : Fin d₁) :
    (gradient (perNeuronPred h i) θ) m = (Real.sqrt (d₁ : ℝ))⁻¹ • gradient (h i) (θ m) := by
  let g : NetworkParam d₀ d₁ d₂ :=
    WithLp.toLp 2 fun k : Fin d₁ ↦ (Real.sqrt (d₁ : ℝ))⁻¹ • gradient (h i) (θ k)
  have hgrad : HasGradientAt (perNeuronPred h i) g θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : perNeuronPred h i = fun ψ ↦ (Real.sqrt (d₁ : ℝ))⁻¹ * ∑ k : Fin d₁, h i (ψ k) :=
      rfl
    rw [hfun]
    have hterm : ∀ k : Fin d₁,
        HasFDerivAt (fun ψ : NetworkParam d₀ d₁ d₂ ↦ h i (ψ k))
          ((InnerProductSpace.toDual ℝ (NeuronParam d₀ d₂) (gradient (h i) (θ k))).comp
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d₁ ↦ NeuronParam d₀ d₂) k)) θ := fun k ↦
      (hasGradientAt_iff_hasFDerivAt.mp (hh k).hasGradientAt).comp θ
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d₁ ↦ NeuronParam d₀ d₂) k).hasFDerivAt
    have hscaled := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k).const_mul
      (Real.sqrt (d₁ : ℝ))⁻¹
    refine hscaled.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, NetworkParam.inner_eq, FunLike.coe_smul,
      Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, g, inner_smul_left, RCLike.conj_to_real, smul_eq_mul, Finset.mul_sum]
  simpa only [g, PiLp.toLp_apply] using congrFun (congrArg WithLp.ofLp hgrad.gradient) m

/-- Empirical tangent Gram matrix of additive per-neuron predictions equals the empirical average
of single-neuron gradient inner products. -/
theorem tangentGramMatrix_perNeuronPred {d₀ d₁ d₂ N : ℕ} (h : Fin N → NeuronParam d₀ d₂ → ℝ)
    (θ : NetworkParam d₀ d₁ d₂) (hh : ∀ i m, DifferentiableAt ℝ (h i) (θ m)) (i j : Fin N) :
    tangentGramMatrix (perNeuronPred h) θ i j =
      (d₁ : ℝ)⁻¹ * ∑ m : Fin d₁, ⟪gradient (h i) (θ m), gradient (h j) (θ m)⟫_ℝ := by
  rw [tangentGramMatrix_apply, NetworkParam.inner_eq]
  have hterm : ∀ m : Fin d₁,
      ⟪gradient (perNeuronPred h i) θ m, gradient (perNeuronPred h j) θ m⟫_ℝ =
        (d₁ : ℝ)⁻¹ * ⟪gradient (h i) (θ m), gradient (h j) (θ m)⟫_ℝ := fun m ↦ by
    rw [gradient_perNeuronPred h i θ (hh i) m, gradient_perNeuronPred h j θ (hh j) m,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg d₁)]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Bilinear-in-output-weight single-neuron observation `z ↦ ⟨z.outWeight, f(z.hidden)⟩`. -/
def neuronObs {d₀ d₂ : ℕ} (f : HiddenParam d₀ → EuclideanSpace ℝ (Fin d₂))
    (z : NeuronParam d₀ d₂) : ℝ :=
  ⟪z.outWeight, f z.hidden⟫_ℝ

theorem neuronObs_def {d₀ d₂ : ℕ} (f : HiddenParam d₀ → EuclideanSpace ℝ (Fin d₂)) :
    neuronObs f = fun z : NeuronParam d₀ d₂ ↦ ⟪z.outWeight, f z.hidden⟫_ℝ := by rfl

@[simp] theorem neuronObs_apply {d₀ d₂ : ℕ} (f : HiddenParam d₀ → EuclideanSpace ℝ (Fin d₂))
    (z : NeuronParam d₀ d₂) : neuronObs f z = ⟪z.outWeight, f z.hidden⟫_ℝ := by rfl

/-- The output-weight block of the gradient of `neuronObs f` at `z` equals `f z.hidden`. -/
theorem outWeightProj_gradient_neuronObs {d₀ d₂ : ℕ}
    {f : HiddenParam d₀ → EuclideanSpace ℝ (Fin d₂)} {z : NeuronParam d₀ d₂}
    (hf : DifferentiableAt ℝ f z.hidden) :
    outWeightProj d₀ d₂ (gradient (neuronObs f) z) = f z.hidden := by
  have h1 : HasFDerivAt (fun w : NeuronParam d₀ d₂ ↦ w.outWeight) (outWeightProj d₀ d₂) z :=
    (outWeightProj d₀ d₂).hasFDerivAt
  have h2 : HasFDerivAt (fun w : NeuronParam d₀ d₂ ↦ f w.hidden)
      ((fderiv ℝ f z.hidden).comp (hiddenProj d₀ d₂)) z :=
    hf.hasFDerivAt.comp z (hiddenProj d₀ d₂).hasFDerivAt
  have hobs : HasFDerivAt (neuronObs f) _ z := h1.inner ℝ h2
  have hgrad : HasFDerivAt (neuronObs f)
      (InnerProductSpace.toDual ℝ (NeuronParam d₀ d₂) (gradient (neuronObs f) z)) z :=
    hasGradientAt_iff_hasFDerivAt.mp hobs.differentiableAt.hasGradientAt
  have heq := hgrad.unique hobs
  refine ext_inner_right ℝ fun v ↦ ?_
  let δ : NeuronParam d₀ d₂ := NeuronParam.mk 0 v
  have hδ := congrArg (fun L : NeuronParam d₀ d₂ →L[ℝ] ℝ ↦ L δ) heq
  simp only [InnerProductSpace.toDual_apply_apply, NeuronParam.inner_eq,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    hiddenProj_apply, outWeightProj_apply, δ, NeuronParam.hidden_mk, NeuronParam.outWeight_mk,
    inner_zero_right, zero_add, map_zero, real_inner_comm (f z.hidden) v] at hδ
  simpa only [outWeightProj_apply] using hδ

/-- Orthogonal block splitting of single-neuron gradient inner products for `neuronObs`. -/
theorem inner_gradient_neuronObs {d₀ d₂ : ℕ}
    {f₁ f₂ : HiddenParam d₀ → EuclideanSpace ℝ (Fin d₂)} {z : NeuronParam d₀ d₂}
    (hf₁ : DifferentiableAt ℝ f₁ z.hidden) (hf₂ : DifferentiableAt ℝ f₂ z.hidden) :
    ⟪gradient (neuronObs f₁) z, gradient (neuronObs f₂) z⟫_ℝ =
      ⟪hiddenProj d₀ d₂ (gradient (neuronObs f₁) z),
        hiddenProj d₀ d₂ (gradient (neuronObs f₂) z)⟫_ℝ +
      ⟪f₁ z.hidden, f₂ z.hidden⟫_ℝ := by
  rw [NeuronParam.inner_eq, ← hiddenProj_apply, ← hiddenProj_apply,
    ← outWeightProj_apply, ← outWeightProj_apply,
    outWeightProj_gradient_neuronObs hf₁, outWeightProj_gradient_neuronObs hf₂]

/-- Full population NTK matrix `K^∞_{ij} = ∫ ⟨∇ h_i(z), ∇ h_j(z)⟩ dμ(z)`. -/
def populationNTK {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (h : Fin N → NeuronParam d₀ d₂ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ z, ⟪gradient (h i) z, gradient (h j) z⟫_ℝ ∂μ

/-- Hidden-layer population NTK block `K^∞_{hid,ij} = ∫ ⟨∇_ξ h_i(z), ∇_ξ h_j(z)⟩ dμ(z)`. -/
def populationHiddenNTK {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (h : Fin N → NeuronParam d₀ d₂ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    ∫ z, ⟪hiddenProj d₀ d₂ (gradient (h i) z), hiddenProj d₀ d₂ (gradient (h j) z)⟫_ℝ ∂μ

/-- Output-layer population NTK block `K^∞_{out,ij} = ∫ ⟨f_i(ξ), f_j(ξ)⟩ dμ_ξ(ξ)`. -/
def populationOutputNTK {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (f : Fin N → HiddenParam d₀ → EuclideanSpace ℝ (Fin d₂)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ ξ, ⟪f i ξ, f j ξ⟫_ℝ ∂(hiddenMarginal μ)

theorem populationNTK_def {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (h : Fin N → NeuronParam d₀ d₂ → ℝ) :
    populationNTK μ h = Matrix.of fun i j ↦ ∫ z, ⟪gradient (h i) z, gradient (h j) z⟫_ℝ ∂μ := by
  rfl

theorem populationHiddenNTK_def {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (h : Fin N → NeuronParam d₀ d₂ → ℝ) :
    populationHiddenNTK μ h =
      Matrix.of fun i j ↦
        ∫ z, ⟪hiddenProj d₀ d₂ (gradient (h i) z), hiddenProj d₀ d₂ (gradient (h j) z)⟫_ℝ ∂μ := by
  rfl

theorem populationOutputNTK_def {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (f : Fin N → HiddenParam d₀ → EuclideanSpace ℝ (Fin d₂)) :
    populationOutputNTK μ f =
      Matrix.of fun i j ↦ ∫ ξ, ⟪f i ξ, f j ξ⟫_ℝ ∂(hiddenMarginal μ) := by
  rfl

@[simp] theorem populationNTK_apply {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (h : Fin N → NeuronParam d₀ d₂ → ℝ) (i j : Fin N) :
    populationNTK μ h i j = ∫ z, ⟪gradient (h i) z, gradient (h j) z⟫_ℝ ∂μ := by rfl

@[simp] theorem populationHiddenNTK_apply {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (h : Fin N → NeuronParam d₀ d₂ → ℝ) (i j : Fin N) :
    populationHiddenNTK μ h i j =
      ∫ z, ⟪hiddenProj d₀ d₂ (gradient (h i) z), hiddenProj d₀ d₂ (gradient (h j) z)⟫_ℝ ∂μ := by
  rfl

@[simp] theorem populationOutputNTK_apply {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (f : Fin N → HiddenParam d₀ → EuclideanSpace ℝ (Fin d₂)) (i j : Fin N) :
    populationOutputNTK μ f i j = ∫ ξ, ⟪f i ξ, f j ξ⟫_ℝ ∂(hiddenMarginal μ) := by rfl

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, F i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ ω, (∑ i ∈ s, F i ω) ∂μ = ∑ i ∈ s, ∫ ω, F i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma integral_gram_isHermitian {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ} (g : Fin N → Ω → E) :
    (Matrix.of fun i j : Fin N ↦ ∫ ω, ⟪g i ω, g j ω⟫_ℝ ∂μ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, real_inner_comm]

private lemma integral_gram_posSemidef {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ} (g : Fin N → Ω → E)
    (hint : ∀ i j, Integrable (fun ω ↦ ⟪g i ω, g j ω⟫_ℝ) μ) :
    (Matrix.of fun i j : Fin N ↦ ∫ ω, ⟪g i ω, g j ω⟫_ℝ ∂μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨integral_gram_isHermitian g, fun x ↦ ?_⟩
  have hscaled : ∀ i j : Fin N, Integrable (fun ω ↦ x i * (⟪g i ω, g j ω⟫_ℝ * x j)) μ :=
    fun i j ↦ by simpa only [mul_assoc] using ((hint i j).mul_const (x j)).const_mul (x i)
  have hsum_int : ∀ i : Fin N,
      Integrable (fun ω ↦ ∑ j : Fin N, x i * (⟪g i ω, g j ω⟫_ℝ * x j)) μ :=
    fun i ↦ integrable_sum_finset Finset.univ fun j _ ↦ hscaled i j
  have hquad :
      star x ⬝ᵥ (Matrix.of fun i j : Fin N ↦ ∫ ω, ⟪g i ω, g j ω⟫_ℝ ∂μ).mulVec x =
        ∫ ω, ‖∑ i : Fin N, x i • g i ω‖ ^ 2 ∂μ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
    calc
      ∑ i : Fin N, x i * ∑ j : Fin N, (∫ ω, ⟪g i ω, g j ω⟫_ℝ ∂μ) * x j
          = ∑ i : Fin N, ∑ j : Fin N, ∫ ω, x i * (⟪g i ω, g j ω⟫_ℝ * x j) ∂μ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← integral_mul_const, ← integral_const_mul]
      _ = ∑ i : Fin N, ∫ ω, ∑ j : Fin N, x i * (⟪g i ω, g j ω⟫_ℝ * x j) ∂μ :=
            Finset.sum_congr rfl fun i _ ↦
              (integral_sum_finset Finset.univ fun j _ ↦ hscaled i j).symm
      _ = ∫ ω, ∑ i : Fin N, ∑ j : Fin N, x i * (⟪g i ω, g j ω⟫_ℝ * x j) ∂μ :=
            (integral_sum_finset Finset.univ fun i _ ↦ hsum_int i).symm
      _ = ∫ ω, ‖∑ i : Fin N, x i • g i ω‖ ^ 2 ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            dsimp only
            rw [← real_inner_self_eq_norm_sq, sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  rw [hquad]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- The full population NTK matrix is symmetric (Hermitian over `ℝ`). -/
theorem populationNTK_isHermitian {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (h : Fin N → NeuronParam d₀ d₂ → ℝ) : (populationNTK μ h).IsHermitian :=
  integral_gram_isHermitian (fun i z ↦ gradient (h i) z)

/-- The hidden-layer population NTK block is symmetric (Hermitian over `ℝ`). -/
theorem populationHiddenNTK_isHermitian {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (h : Fin N → NeuronParam d₀ d₂ → ℝ) : (populationHiddenNTK μ h).IsHermitian :=
  integral_gram_isHermitian (fun i z ↦ hiddenProj d₀ d₂ (gradient (h i) z))

/-- The output-layer population NTK block is symmetric (Hermitian over `ℝ`). -/
theorem populationOutputNTK_isHermitian {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (f : Fin N → HiddenParam d₀ → EuclideanSpace ℝ (Fin d₂)) :
    (populationOutputNTK μ f).IsHermitian :=
  integral_gram_isHermitian f

/-- The full population NTK matrix is positive semidefinite under pairwise integrability. -/
theorem populationNTK_posSemidef {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (h : Fin N → NeuronParam d₀ d₂ → ℝ)
    (hint : ∀ i j, Integrable (fun z ↦ ⟪gradient (h i) z, gradient (h j) z⟫_ℝ) μ) :
    (populationNTK μ h).PosSemidef :=
  integral_gram_posSemidef (fun i z ↦ gradient (h i) z) hint

/-- The hidden-layer population NTK block is positive semidefinite under pairwise integrability. -/
theorem populationHiddenNTK_posSemidef {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (h : Fin N → NeuronParam d₀ d₂ → ℝ)
    (hint : ∀ i j, Integrable
      (fun z ↦ ⟪hiddenProj d₀ d₂ (gradient (h i) z), hiddenProj d₀ d₂ (gradient (h j) z)⟫_ℝ) μ) :
    (populationHiddenNTK μ h).PosSemidef :=
  integral_gram_posSemidef (fun i z ↦ hiddenProj d₀ d₂ (gradient (h i) z)) hint

/-- The output-layer population NTK block is positive semidefinite under pairwise integrability. -/
theorem populationOutputNTK_posSemidef {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
    (f : Fin N → HiddenParam d₀ → EuclideanSpace ℝ (Fin d₂))
    (hint : ∀ i j, Integrable (fun ξ ↦ ⟪f i ξ, f j ξ⟫_ℝ) (hiddenMarginal μ)) :
    (populationOutputNTK μ f).PosSemidef :=
  integral_gram_posSemidef f hint

section PopulationDecomp

variable {d₀ d₂ N : ℕ} (μ : Measure (NeuronParam d₀ d₂))
  (f : Fin N → HiddenParam d₀ → EuclideanSpace ℝ (Fin d₂))
  (hf : ∀ i, ∀ᵐ z ∂μ, DifferentiableAt ℝ (f i) z.hidden)
  (hintOut : ∀ i j, Integrable (fun ξ ↦ ⟪f i ξ, f j ξ⟫_ℝ) (hiddenMarginal μ))
  (hintHid : ∀ i j, Integrable
    (fun z ↦ ⟪hiddenProj d₀ d₂ (gradient (neuronObs (f i)) z),
      hiddenProj d₀ d₂ (gradient (neuronObs (f j)) z)⟫_ℝ) μ)

include hf hintOut hintHid

/-- Additive block decomposition of the population NTK for bilinear-in-output-weight neuron
observations: `K^∞ = K^∞_out + K^∞_hid`. -/
theorem populationNTK_eq_add :
    populationNTK μ (fun i ↦ neuronObs (f i)) =
      populationOutputNTK μ f + populationHiddenNTK μ (fun i ↦ neuronObs (f i)) := by
  ext i j
  simp only [populationNTK_apply, Matrix.add_apply, populationOutputNTK_apply,
    populationHiddenNTK_apply]
  have hintOutZ : Integrable (fun z : NeuronParam d₀ d₂ ↦ ⟪f i z.hidden, f j z.hidden⟫_ℝ) μ := by
    have hm : AEMeasurable (hiddenProj d₀ d₂) μ :=
      (hiddenProj d₀ d₂).continuous.measurable.aemeasurable
    simpa only [Function.comp_def, hiddenProj_apply] using
      (integrable_map_measure (hintOut i j).aestronglyMeasurable hm).mp (hintOut i j)
  have hae : (fun z ↦ ⟪gradient (neuronObs (f i)) z, gradient (neuronObs (f j)) z⟫_ℝ) =ᵐ[μ]
      (fun z ↦ ⟪hiddenProj d₀ d₂ (gradient (neuronObs (f i)) z),
          hiddenProj d₀ d₂ (gradient (neuronObs (f j)) z)⟫_ℝ +
        ⟪f i z.hidden, f j z.hidden⟫_ℝ) := by
    filter_upwards [hf i, hf j] with z hfi hfj
    exact inner_gradient_neuronObs hfi hfj
  rw [integral_congr_ae hae, integral_add (hintHid i j) hintOutZ,
    integral_hiddenMarginal μ (hintOut i j).aestronglyMeasurable, add_comm]

/-- Loewner dominance `K^∞ ⪰ K^∞_out` (`K^∞ - K^∞_out` is positive semidefinite). -/
theorem populationNTK_sub_output_posSemidef :
    (populationNTK μ (fun i ↦ neuronObs (f i)) - populationOutputNTK μ f).PosSemidef := by
  rw [populationNTK_eq_add μ f hf hintOut hintHid, add_sub_cancel_left]
  exact populationHiddenNTK_posSemidef μ (fun i ↦ neuronObs (f i)) hintHid

/-- Loewner dominance `K^∞ ⪰ K^∞_hid` (`K^∞ - K^∞_hid` is positive semidefinite). -/
theorem populationNTK_sub_hidden_posSemidef :
    (populationNTK μ (fun i ↦ neuronObs (f i)) -
      populationHiddenNTK μ (fun i ↦ neuronObs (f i))).PosSemidef := by
  rw [populationNTK_eq_add μ f hf hintOut hintHid, add_sub_cancel_right]
  exact populationOutputNTK_posSemidef μ f hintOut

/-- Superadditivity lower bound on the smallest eigenvalue of the population NTK:
`λ_min(K^∞_out) + λ_min(K^∞_hid) ≤ λ_min(K^∞)`. -/
theorem le_minEigenvalue_populationNTK [NeZero N]
    (hOut : (populationOutputNTK μ f).IsHermitian)
    (hHid : (populationHiddenNTK μ (fun i ↦ neuronObs (f i))).IsHermitian)
    (hFull : (populationNTK μ (fun i ↦ neuronObs (f i))).IsHermitian) :
    hOut.minEigenvalue + hHid.minEigenvalue ≤ hFull.minEigenvalue := by
  have heq := populationNTK_eq_add μ f hf hintOut hintHid
  have hsum := hOut.le_minEigenvalue_add hHid
  rwa [(hOut.add hHid).minEigenvalue_congr heq.symm hFull] at hsum

/-- Strict positive definiteness of the output population NTK block implies strict positive
definiteness of the full population NTK. -/
theorem populationNTK_posDef_of_output_posDef (hOutPD : (populationOutputNTK μ f).PosDef) :
    (populationNTK μ (fun i ↦ neuronObs (f i))).PosDef := by
  rw [populationNTK_eq_add μ f hf hintOut hintHid]
  exact hOutPD.add_posSemidef (populationHiddenNTK_posSemidef μ (fun i ↦ neuronObs (f i)) hintHid)

/-- Strict positive definiteness of the hidden population NTK block implies strict positive
definiteness of the full population NTK. -/
theorem populationNTK_posDef_of_hidden_posDef
    (hHidPD : (populationHiddenNTK μ (fun i ↦ neuronObs (f i))).PosDef) :
    (populationNTK μ (fun i ↦ neuronObs (f i))).PosDef := by
  rw [populationNTK_eq_add μ f hf hintOut hintHid, add_comm]
  exact hHidPD.add_posSemidef (populationOutputNTK_posSemidef μ f hintOut)

end PopulationDecomp

end PerNeuronAndPopulationNTK

/-! ### 5. Concrete Base-Case Witnesses -/

section Witnesses

/-- At width `d₁ = 1`, `evalNetwork` reduces directly to `evalNeuron` on neuron `0`. -/
theorem evalNetwork_width_one {d₀ d₂ : ℕ} (σ : ℝ → ℝ) (γ : ℝ) (θ : NetworkParam d₀ 1 d₂)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    evalNetwork σ γ θ x = evalNeuron σ γ (θ 0) x := by
  simp [evalNetwork_apply]

/-- Concrete width-`1` evaluation witness with identity activation `σ = id`, `γ = 1`,
`d₀ = d₁ = d₂ = 1`. -/
theorem evalNetwork_width_one_id_witness :
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
    let a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 : ℝ)
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (5 : ℝ)
    let θ : NetworkParam 1 1 1 :=
      WithLp.toLp 2 (fun _ : Fin 1 ↦ NeuronParam.mk (HiddenParam.mk w 1) a)
    evalNetwork id 1 θ x = EuclideanSpace.single 0 (33 : ℝ) := by
  intro w a x θ
  rw [evalNetwork_width_one]
  ext i
  fin_cases i
  simp only [evalNeuron_apply, θ, NeuronParam.hidden_mk, NeuronParam.outWeight_mk,
    HiddenParam.weight_mk, HiddenParam.bias_mk, w, a, x, id_eq, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
    conj_trivial]
  norm_num

/-- Non-vacuity witness: for `N = d₀ = d₂ = 1` and a Dirac measure `δ_{z₀}`, the output population
NTK block for a nonvanishing feature map is strictly positive definite. -/
theorem populationOutputNTK_dirac_posDef_witness :
    let z₀ : NeuronParam 1 1 :=
      NeuronParam.mk (HiddenParam.mk (EuclideanSpace.single 0 (1 : ℝ)) 0)
        (EuclideanSpace.single 0 (1 : ℝ))
    let f : Fin 1 → HiddenParam 1 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    (populationOutputNTK (Measure.dirac z₀) f).PosDef := by
  intro z₀ f
  have hmap : hiddenMarginal (Measure.dirac z₀) = Measure.dirac z₀.hidden := by
    rw [hiddenMarginal_def, Measure.map_dirac' (hiddenProj 1 1).continuous.measurable,
      hiddenProj_apply]
  have hEq : populationOutputNTK (Measure.dirac z₀) f = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [populationOutputNTK_apply, hmap, integral_dirac, Matrix.one_apply_eq, f,
      EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
      mul_one, conj_trivial]
  rw [hEq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  simpa only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.star_apply, star_trivial] using
    mul_self_pos.mpr hx0

/-- Non-vacuity witness: for `N = d₀ = d₂ = 1` and a Dirac measure `δ_{z₀}`, the full population
NTK is strictly positive definite via `populationNTK_posDef_of_output_posDef`. -/
theorem populationNTK_dirac_posDef_witness :
    let z₀ : NeuronParam 1 1 :=
      NeuronParam.mk (HiddenParam.mk (EuclideanSpace.single 0 (1 : ℝ)) 0)
        (EuclideanSpace.single 0 (1 : ℝ))
    let f : Fin 1 → HiddenParam 1 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    (populationNTK (Measure.dirac z₀) (fun i ↦ neuronObs (f i))).PosDef := by
  intro z₀ f
  have hmap : hiddenMarginal (Measure.dirac z₀) = Measure.dirac z₀.hidden := by
    rw [hiddenMarginal_def, Measure.map_dirac' (hiddenProj 1 1).continuous.measurable,
      hiddenProj_apply]
  refine populationNTK_posDef_of_output_posDef (Measure.dirac z₀) f
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ differentiableAt_const _)
    (fun _ _ ↦ by rw [hmap]; exact integrable_dirac eNorm_lt_top)
    (fun _ _ ↦ integrable_dirac eNorm_lt_top)
    populationOutputNTK_dirac_posDef_witness

end Witnesses

end NeuralNetwork.TwoLayerNTK
