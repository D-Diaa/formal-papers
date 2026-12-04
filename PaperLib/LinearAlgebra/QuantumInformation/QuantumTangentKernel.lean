module

public import PaperLib.LinearAlgebra.QuantumInformation.ParameterizedCircuit
public import PaperLib.Probability.Concentration.BoundedDifferences
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Quantum Neural Tangent Kernels and Non-Asymptotic McDiarmid Concentration

This module develops the Quantum Neural Tangent Kernel (QNTK) on layered parameterized
multi-qubit circuits (`PaperLib.LinearAlgebra.QuantumInformation.ParameterizedCircuit`):

1. **QNN output, gradient vector, empirical QNTK, and analytic QNTK** (`QNNObservableAndQNTK`):
   `QuantumInformation.qnnOutput`, `QuantumInformation.qnnPartialDeriv`,
   `QuantumInformation.qnnGrad`, `QuantumInformation.qnnFeatureMap`,
   `QuantumInformation.empiricalQNTK`, `QuantumInformation.qnnInitMeasure`,
   `QuantumInformation.analyticQNTKOf`, `QuantumInformation.analyticQNTK`, and the exact
   single-qubit `Z_k` expectation identity under a `pauliXOp k` rotation.
2. **Light-cone bounded differences and McDiarmid concentration** (`QNTKConcentration`):
   `QuantumInformation.qntkBoundedDiffConst`,
   `QuantumInformation.hasBoundedDifferences_empiricalQNTK`,
   `QuantumInformation.measureReal_abs_empiricalQNTK_sub_analyticQNTKOf_ge_le`,
   `QuantumInformation.measureReal_abs_empiricalQNTK_sub_analyticQNTK_ge_le`, and asymptotic
   convergence in probability under light-cone scaling and uniform lower-bounded kernel
   normalization `0 < c_K ≤ |N_K m|`.
3. **Non-vacuity and sharpness witnesses** (`Witnesses`):
   a non-constant 2-qubit concentration witness, a discrete counterexample proving the two-sided
   exponential prefactor `2` cannot be replaced by `1` for any exponent constant `c > 0`, and a
   scaling counterexample showing asymptotic convergence fails when `N_K m = 1 / m`.

## Main declarations

- `QuantumInformation.qnnOutput`, `QuantumInformation.qnnPartialDeriv`,
  `QuantumInformation.qnnGrad`, `QuantumInformation.qnnFeatureMap`,
  `QuantumInformation.empiricalQNTK`, `QuantumInformation.qnnInitMeasure`,
  `QuantumInformation.analyticQNTKOf`, `QuantumInformation.analyticQNTK`,
  `QuantumInformation.inner_qnnFeatureMap_eq_empiricalQNTK`,
  `QuantumInformation.expectationValue_pauliZOp_pauliRotOp_pauliXOp_ket_zero`.
- `QuantumInformation.qntkBoundedDiffConst`,
  `QuantumInformation.hasBoundedDifferences_empiricalQNTK`,
  `QuantumInformation.measureReal_abs_empiricalQNTK_sub_analyticQNTKOf_ge_le`,
  `QuantumInformation.measureReal_abs_empiricalQNTK_sub_analyticQNTK_ge_le`,
  `QuantumInformation.tendsto_measureReal_abs_empiricalQNTK_sub_analyticQNTK_zero`.
- `QuantumInformation.exists_nontrivial_qntk_concentration_witness`,
  `QuantumInformation.exists_discrete_empiricalQNTK_violating_unit_exp_prefactor`,
  `QuantumInformation.exists_unbounded_empiricalQNTK_failing_convergence_of_inv_norm`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace ENNReal NNReal

namespace QuantumInformation

section QNNObservableAndQNTK

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Normalized multi-observable QNN output
`f(θ) = (1 / N) * ∑ k, ⟨ψ₀ | U(θ)† O_k U(θ) | ψ₀⟩`. -/
noncomputable def qnnOutput {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) : ℝ :=
  (1 / N) * ∑ k : Fin κ, circuitObsExpectation ψ₀ circuit (O k) θ

/-- Definitional expansion of `qnnOutput`. -/
lemma qnnOutput_def {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) :
    qnnOutput N ψ₀ circuit O = fun θ ↦
      (1 / N) * ∑ k : Fin κ, circuitObsExpectation ψ₀ circuit (O k) θ := by rfl

/-- Pointwise evaluation of `qnnOutput`. -/
@[simp, grind =] lemma qnnOutput_apply {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) :
    qnnOutput N ψ₀ circuit O θ =
      (1 / N) * ∑ k : Fin κ, circuitObsExpectation ψ₀ circuit (O k) θ := by rfl

/-- Uniform envelope bound `|qnnOutput N ψ₀ circuit O θ| ≤ κ / |N|` for normalized `ψ₀` and
contraction observables. -/
theorem abs_qnnOutput_le {m p κ : ℕ} (N : ℝ) {ψ₀ : QubitSpace m} (hψ₀ : IsNormalizedState ψ₀)
    (circuit : List (CircuitBlock m p)) {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hO : ∀ k ψ, ‖O k ψ‖ ≤ ‖ψ‖) (θ : Fin p → ℝ) :
    |qnnOutput N ψ₀ circuit O θ| ≤ (κ : ℝ) / |N| := by
  rw [qnnOutput_apply, abs_mul, abs_one_div, one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg N)
  calc |∑ k : Fin κ, circuitObsExpectation ψ₀ circuit (O k) θ|
      ≤ ∑ k : Fin κ, |circuitObsExpectation ψ₀ circuit (O k) θ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin κ, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ abs_circuitObsExpectation_le hψ₀ circuit (hO k) θ
    _ = (κ : ℝ) := by simp

private lemma continuous_circuitObsExpectation {m p : ℕ} (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : QubitSpace m →ₗ[ℂ] QubitSpace m) :
    Continuous (circuitObsExpectation ψ₀ circuit O) := by
  simp_rw [circuitObsExpectation_def, expectationValue_apply]
  have hU := continuous_paramCircuitUnitary circuit ψ₀
  have hO : Continuous (fun θ : Fin p → ℝ ↦ O (paramCircuitUnitary circuit θ ψ₀)) :=
    (LinearMap.continuous_of_finiteDimensional O).comp hU
  exact Complex.continuous_re.comp (hU.inner hO)

/-- Continuity of `θ ↦ qnnOutput N ψ₀ circuit O θ`. -/
theorem continuous_qnnOutput {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) :
    Continuous (qnnOutput N ψ₀ circuit O) := by
  simp_rw [qnnOutput_def]
  exact continuous_const.mul (continuous_finset_sum_real _ fun k _ ↦
    continuous_circuitObsExpectation ψ₀ circuit (O k))

/-- Coordinate `i` partial derivative of `qnnOutput N ψ₀ circuit O` at parameter vector `θ`. -/
noncomputable def qnnPartialDeriv {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) (i : Fin p) : ℝ :=
  (1 / N) * ∑ k : Fin κ,
    deriv (fun t ↦ circuitObsExpectation ψ₀ circuit (O k) (Function.update θ i t)) (θ i)

/-- Definitional expansion of `qnnPartialDeriv`. -/
lemma qnnPartialDeriv_def {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) (i : Fin p) :
    qnnPartialDeriv N ψ₀ circuit O θ i = (1 / N) * ∑ k : Fin κ,
      deriv (fun t ↦ circuitObsExpectation ψ₀ circuit (O k) (Function.update θ i t)) (θ i) := by
  rfl

/-- Pointwise evaluation of `qnnPartialDeriv`. -/
@[simp, grind =] lemma qnnPartialDeriv_apply {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) (i : Fin p) :
    qnnPartialDeriv N ψ₀ circuit O θ i = (1 / N) * ∑ k : Fin κ,
      deriv (fun t ↦ circuitObsExpectation ψ₀ circuit (O k) (Function.update θ i t)) (θ i) := by
  rfl

/-- Exact coordinatewise `HasDerivAt` for `qnnOutput` when every `O k` is symmetric. -/
theorem hasDerivAt_qnnOutput {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hO : ∀ k, (O k).IsSymmetric) (θ : Fin p → ℝ) (i : Fin p) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ qnnOutput N ψ₀ circuit O (Function.update θ i t))
      (qnnPartialDeriv N ψ₀ circuit O (Function.update θ i t₀) i) t₀ := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ k : Fin κ, circuitObsExpectation ψ₀ circuit (O k) (Function.update θ i t))
      (∑ k : Fin κ, deriv (fun t ↦ circuitObsExpectation ψ₀ circuit (O k)
        (Function.update (Function.update θ i t₀) i t)) (Function.update θ i t₀ i)) t₀ := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (deriv_circuitObsExpectation_eq ψ₀ circuit (hO k) (Function.update θ i t₀) i) ▸
      (hasDerivAt_circuitObsExpectation ψ₀ circuit (hO k) θ i t₀)
  simpa only [qnnOutput_apply, qnnPartialDeriv_apply] using hsum.const_mul (1 / N)

/-- Exact partial derivative formula for `qnnOutput`. -/
theorem deriv_qnnOutput_eq {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hO : ∀ k, (O k).IsSymmetric) (θ : Fin p → ℝ) (i : Fin p) :
    deriv (fun t ↦ qnnOutput N ψ₀ circuit O (Function.update θ i t)) (θ i) =
      qnnPartialDeriv N ψ₀ circuit O θ i := by
  simpa only [Function.update_eq_self] using (hasDerivAt_qnnOutput N ψ₀ circuit hO θ i (θ i)).deriv

/-- Continuity of `θ ↦ qnnPartialDeriv N ψ₀ circuit O θ i` for symmetric observables. -/
theorem continuous_qnnPartialDeriv {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hO : ∀ k, (O k).IsSymmetric) (i : Fin p) :
    Continuous (fun θ ↦ qnnPartialDeriv N ψ₀ circuit O θ i) := by
  simp_rw [qnnPartialDeriv_apply]
  exact continuous_const.mul (continuous_finset_sum_real _ fun k _ ↦
    continuous_deriv_circuitObsExpectation ψ₀ circuit (hO k) i)

/-- Gradient vector `∇_θ f(θ) ∈ EuclideanSpace ℝ (Fin p)` of a multi-observable QNN. -/
noncomputable def qnnGrad {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (qnnPartialDeriv N ψ₀ circuit O θ)

/-- Definitional expansion of `qnnGrad`. -/
lemma qnnGrad_def {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) :
    qnnGrad N ψ₀ circuit O θ = WithLp.toLp 2 (qnnPartialDeriv N ψ₀ circuit O θ) := by rfl

/-- Coordinate evaluation of `qnnGrad`. -/
@[simp, grind =] lemma qnnGrad_apply {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) (i : Fin p) :
    (qnnGrad N ψ₀ circuit O θ).ofLp i = qnnPartialDeriv N ψ₀ circuit O θ i := by rfl

/-- Continuity of `θ ↦ qnnGrad N ψ₀ circuit O θ`. -/
theorem continuous_qnnGrad {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hO : ∀ k, (O k).IsSymmetric) :
    Continuous (qnnGrad N ψ₀ circuit O) := by
  change Continuous (fun θ ↦ WithLp.toLp 2 (qnnPartialDeriv N ψ₀ circuit O θ))
  exact (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_qnnPartialDeriv N ψ₀ circuit hO i)

/-- Measurability of `θ ↦ qnnGrad N ψ₀ circuit O θ`. -/
theorem measurable_qnnGrad {m p κ : ℕ} (N : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hO : ∀ k, (O k).IsSymmetric) :
    Measurable (qnnGrad N ψ₀ circuit O) :=
  (continuous_qnnGrad N ψ₀ circuit hO).measurable

/-- QNTK tangent feature map `φ = (1 / √N_K) • ∇_θ f(θ) ∈ EuclideanSpace ℝ (Fin p)`. -/
noncomputable def qnnFeatureMap {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) : EuclideanSpace ℝ (Fin p) :=
  (1 / Real.sqrt N_K) • qnnGrad N ψ₀ circuit O θ

/-- Definitional expansion of `qnnFeatureMap`. -/
lemma qnnFeatureMap_def {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) :
    qnnFeatureMap N N_K ψ₀ circuit O θ = (1 / Real.sqrt N_K) • qnnGrad N ψ₀ circuit O θ := by rfl

/-- Coordinate evaluation of `qnnFeatureMap`. -/
@[simp, grind =] lemma qnnFeatureMap_apply {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit : List (CircuitBlock m p)) (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m)
    (θ : Fin p → ℝ) (i : Fin p) :
    (qnnFeatureMap N N_K ψ₀ circuit O θ).ofLp i =
      (1 / Real.sqrt N_K) * qnnPartialDeriv N ψ₀ circuit O θ i := by rfl

/-- **Empirical QNTK** at parameter vector `θ`:
`K̂_θ(C₁, C₂) = (1 / N_K) * ⟪∇_θ f(C₁; θ), ∇_θ f(C₂; θ)⟫_ℝ`. -/
noncomputable def empiricalQNTK {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) (θ : Fin p → ℝ) : ℝ :=
  (1 / N_K) * ⟪qnnGrad N ψ₀ circuit₁ O θ, qnnGrad N ψ₀ circuit₂ O θ⟫_ℝ

/-- Definitional expansion of `empiricalQNTK`. -/
lemma empiricalQNTK_def {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) (θ : Fin p → ℝ) :
    empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ =
      (1 / N_K) * ⟪qnnGrad N ψ₀ circuit₁ O θ, qnnGrad N ψ₀ circuit₂ O θ⟫_ℝ := by rfl

/-- Coordinate sum formula for `empiricalQNTK`. -/
lemma empiricalQNTK_eq_sum {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) (θ : Fin p → ℝ) :
    empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ =
      (1 / N_K) * ∑ i : Fin p,
        qnnPartialDeriv N ψ₀ circuit₁ O θ i * qnnPartialDeriv N ψ₀ circuit₂ O θ i := by
  rw [empiricalQNTK_def, PiLp.inner_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm, qnnGrad_apply, qnnGrad_apply]

/-- Inner-product identity `⟪φ(C₁), φ(C₂)⟫_ℝ = K̂_θ(C₁, C₂)` when `0 ≤ N_K`. -/
lemma inner_qnnFeatureMap_eq_empiricalQNTK {m p κ : ℕ} (N : ℝ) {N_K : ℝ} (hNK : 0 ≤ N_K)
    (ψ₀ : QubitSpace m) (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) (θ : Fin p → ℝ) :
    ⟪qnnFeatureMap N N_K ψ₀ circuit₁ O θ, qnnFeatureMap N N_K ψ₀ circuit₂ O θ⟫_ℝ =
      empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ := by
  rw [qnnFeatureMap_def, qnnFeatureMap_def, empiricalQNTK_def,
    real_inner_smul_left, real_inner_smul_right]
  have hsq : (1 / Real.sqrt N_K) * (1 / Real.sqrt N_K) = 1 / N_K := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hNK]
  rw [← mul_assoc, hsq]

/-- Symmetry of `empiricalQNTK` in its two circuit arguments. -/
lemma empiricalQNTK_symm {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) (θ : Fin p → ℝ) :
    empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ =
      empiricalQNTK N N_K ψ₀ circuit₂ circuit₁ O θ := by
  rw [empiricalQNTK_def, empiricalQNTK_def, real_inner_comm]

/-- Nonnegativity of diagonal empirical QNTK entries when `0 ≤ N_K`. -/
lemma empiricalQNTK_self_nonneg {m p κ : ℕ} (N : ℝ) {N_K : ℝ} (hNK : 0 ≤ N_K)
    (ψ₀ : QubitSpace m) (circuit : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) (θ : Fin p → ℝ) :
    0 ≤ empiricalQNTK N N_K ψ₀ circuit circuit O θ :=
  mul_nonneg (one_div_nonneg.mpr hNK) real_inner_self_nonneg

/-- Continuity of `θ ↦ empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ`. -/
theorem continuous_empiricalQNTK {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit₁ circuit₂ : List (CircuitBlock m p))
    {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m} (hO : ∀ k, (O k).IsSymmetric) :
    Continuous (empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O) := by
  change Continuous (fun θ ↦
    (1 / N_K) * ⟪qnnGrad N ψ₀ circuit₁ O θ, qnnGrad N ψ₀ circuit₂ O θ⟫_ℝ)
  exact continuous_const.mul ((continuous_qnnGrad N ψ₀ circuit₁ hO).inner
    (continuous_qnnGrad N ψ₀ circuit₂ hO))

/-- Measurability of `θ ↦ empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ`. -/
theorem measurable_empiricalQNTK {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit₁ circuit₂ : List (CircuitBlock m p))
    {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m} (hO : ∀ k, (O k).IsSymmetric) :
    Measurable (empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O) :=
  (continuous_empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ hO).measurable

/-- Uniform random initialization measure `⨂_{i=1}^p Unif[0, π]` on `Fin p → ℝ`. -/
noncomputable def qnnInitMeasure (p : ℕ) : Measure (Fin p → ℝ) :=
  Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure 0 Real.pi

/-- Definitional expansion of `qnnInitMeasure`. -/
lemma qnnInitMeasure_def (p : ℕ) :
    qnnInitMeasure p = Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure 0 Real.pi := by
  rfl

instance instIsProbabilityMeasureQnnInitMeasure (p : ℕ) :
    IsProbabilityMeasure (qnnInitMeasure p) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
  rw [qnnInitMeasure_def]; infer_instance

/-- **Analytic QNTK** with respect to an arbitrary independent product measure `Measure.pi μ`. -/
noncomputable def analyticQNTKOf {m p κ : ℕ} (μ : Fin p → Measure ℝ) (N N_K : ℝ)
    (ψ₀ : QubitSpace m) (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) : ℝ :=
  ∫ θ : Fin p → ℝ, empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ ∂Measure.pi μ

/-- Definitional expansion of `analyticQNTKOf`. -/
lemma analyticQNTKOf_def {m p κ : ℕ} (μ : Fin p → Measure ℝ) (N N_K : ℝ)
    (ψ₀ : QubitSpace m) (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) :
    analyticQNTKOf μ N N_K ψ₀ circuit₁ circuit₂ O =
      ∫ θ : Fin p → ℝ, empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ ∂Measure.pi μ := by rfl

/-- Symmetry of `analyticQNTKOf` in its two circuit arguments. -/
lemma analyticQNTKOf_symm {m p κ : ℕ} (μ : Fin p → Measure ℝ) (N N_K : ℝ)
    (ψ₀ : QubitSpace m) (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) :
    analyticQNTKOf μ N N_K ψ₀ circuit₁ circuit₂ O =
      analyticQNTKOf μ N N_K ψ₀ circuit₂ circuit₁ O := by
  simp_rw [analyticQNTKOf_def, empiricalQNTK_symm]

/-- **Analytic QNTK** `K = 𝔼_{θ₀ ~ Unif[0, π]^p}[K̂_{θ₀}]`. -/
noncomputable def analyticQNTK {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) : ℝ :=
  analyticQNTKOf (fun _ ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) N N_K ψ₀
    circuit₁ circuit₂ O

/-- Definitional expansion of `analyticQNTK`. -/
lemma analyticQNTK_def {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) :
    analyticQNTK N N_K ψ₀ circuit₁ circuit₂ O =
      ∫ θ : Fin p → ℝ, empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ ∂qnnInitMeasure p := by rfl

/-- Symmetry of `analyticQNTK` in its two circuit arguments. -/
lemma analyticQNTK_symm {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) :
    analyticQNTK N N_K ψ₀ circuit₁ circuit₂ O =
      analyticQNTK N N_K ψ₀ circuit₂ circuit₁ O :=
  analyticQNTKOf_symm _ N N_K ψ₀ circuit₁ circuit₂ O

/-- Exact single-qubit `Z_k` expectation on `|0^m⟩` after `pauliRotOp (pauliXOp k) α`:
`⟨0^m | R_{X_k}(α)† Z_k R_{X_k}(α) | 0^m⟩ = cos (2 * α)`. -/
theorem expectationValue_pauliZOp_pauliRotOp_pauliXOp_ket_zero {m : ℕ} (k : Fin m) (α : ℝ) :
    expectationValue (pauliZOp k)
      (pauliRotOp (pauliXOp k) α (ket (fun _ : Fin m ↦ false))) = Real.cos (2 * α) := by
  let x₀ : Fin m → Bool := fun _ ↦ false
  let x₁ : Fin m → Bool := bitFlip k x₀
  have hxne : x₁ ≠ x₀ := fun h ↦ by
    have := congrFun h k; simp [x₀, x₁, bitFlip_same] at this
  have hstate : pauliRotOp (pauliXOp k) α (ket x₀) =
      Complex.cos α • ket x₀ - (Complex.I * Complex.sin α) • ket x₁ := by
    rw [pauliRotOp_apply, pauliXOp_ket]
  have hz0 : pauliZOp k (ket x₀) = ket x₀ := by
    rw [pauliZOp_ket]; simp [x₀, bitSpin_false]
  have hz1 : pauliZOp k (ket x₁) = (-1 : ℂ) • ket x₁ := by
    rw [pauliZOp_ket]; simp [x₁, bitFlip_same, x₀, bitSpin_true]
  have hin00 : ⟪ket x₀, ket x₀⟫_ℂ = 1 := inner_ket_self x₀
  have hin11 : ⟪ket x₁, ket x₁⟫_ℂ = 1 := inner_ket_self x₁
  have hin01 : ⟪ket x₀, ket x₁⟫_ℂ = 0 := inner_ket_of_ne hxne.symm
  have hin10 : ⟪ket x₁, ket x₀⟫_ℂ = 0 := inner_ket_of_ne hxne
  have hc : ⟪pauliRotOp (pauliXOp k) α (ket x₀),
        pauliZOp k (pauliRotOp (pauliXOp k) α (ket x₀))⟫_ℂ =
      Complex.cos α * Complex.cos α - Complex.sin α * Complex.sin α := by
    rw [hstate, map_sub, map_smul, map_smul, hz0, hz1]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hin00, hin11, hin01, hin10, mul_zero, sub_zero, zero_sub, mul_one, mul_neg]
    have hcc : starRingEnd ℂ (Complex.cos (α : ℂ)) = Complex.cos (α : ℂ) := by
      rw [← Complex.ofReal_cos, Complex.conj_ofReal]
    have hss : starRingEnd ℂ (Complex.I * Complex.sin (α : ℂ)) =
        -Complex.I * Complex.sin (α : ℂ) := by
      rw [map_mul, Complex.conj_I, ← Complex.ofReal_sin, Complex.conj_ofReal]
    rw [hcc, hss]
    calc Complex.cos ↑α * Complex.cos ↑α -
            -(Complex.I * Complex.sin ↑α * (-1 * (-Complex.I * Complex.sin ↑α)))
        = Complex.cos ↑α * Complex.cos ↑α +
            (Complex.I * Complex.I) * (Complex.sin ↑α * Complex.sin ↑α) := by ring
      _ = Complex.cos ↑α * Complex.cos ↑α - Complex.sin ↑α * Complex.sin ↑α := by
          rw [Complex.I_mul_I]; ring
  rw [expectationValue_apply, hc, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re,
    ← sq, ← sq]
  linarith [Real.cos_two_mul α, Real.cos_sq_add_sin_sq α]

end QNNObservableAndQNTK

section QNTKConcentration

/-- Per-coordinate McDiarmid bounded-difference constant for `empiricalQNTK`:
`16 * C_use^2 * M_cone^2 * N_cone / (|N_K| * N^2)`. -/
noncomputable def qntkBoundedDiffConst (N N_K : ℝ) (C_use M_cone N_cone : ℕ) : ℝ :=
  16 * (C_use : ℝ) ^ 2 * (M_cone : ℝ) ^ 2 * (N_cone : ℝ) / (|N_K| * N ^ 2)

/-- Definitional expansion of `qntkBoundedDiffConst`. -/
lemma qntkBoundedDiffConst_def (N N_K : ℝ) (C_use M_cone N_cone : ℕ) :
    qntkBoundedDiffConst N N_K C_use M_cone N_cone =
      16 * (C_use : ℝ) ^ 2 * (M_cone : ℝ) ^ 2 * (N_cone : ℝ) / (|N_K| * N ^ 2) := by rfl

private lemma empiricalQNTK_eq_triple_sum {m p κ : ℕ} (N N_K : ℝ) (ψ₀ : QubitSpace m)
    (circuit₁ circuit₂ : List (CircuitBlock m p))
    (O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m) (θ : Fin p → ℝ) :
    empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ =
      (1 / (N_K * N ^ 2)) * ∑ x : Fin p × Fin κ × Fin κ,
        deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₁ (O x.2.1) (Function.update θ x.1 t))
          (θ x.1) *
        deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₂ (O x.2.2) (Function.update θ x.1 t))
          (θ x.1) := by
  rw [empiricalQNTK_eq_sum]
  have hsum : (∑ j : Fin p, qnnPartialDeriv N ψ₀ circuit₁ O θ j *
        qnnPartialDeriv N ψ₀ circuit₂ O θ j) =
      (1 / N ^ 2) * ∑ j : Fin p, ∑ y : Fin κ × Fin κ,
        deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₁ (O y.1) (Function.update θ j t)) (θ j) *
        deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₂ (O y.2) (Function.update θ j t))
          (θ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [qnnPartialDeriv_apply, qnnPartialDeriv_apply, mul_mul_mul_comm, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    ring
  rw [hsum, ← mul_assoc, one_div_mul_one_div]
  congr 1
  symm
  exact Fintype.sum_prod_type (fun x : Fin p × Fin κ × Fin κ ↦
    deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₁ (O x.2.1) (Function.update θ x.1 t))
      (θ x.1) *
    deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₂ (O x.2.2) (Function.update θ x.1 t))
      (θ x.1))

/-- **Light-cone bounded differences for `empiricalQNTK`**: varying parameter `i` while holding all
`r ≠ i` fixed changes `empiricalQNTK` by `0` if `i` lies outside the future light cones of both
circuits, and by at most `qntkBoundedDiffConst N N_K C_use M_cone N_cone` otherwise. -/
theorem hasBoundedDifferences_empiricalQNTK {m p κ : ℕ} (N N_K : ℝ) {ψ₀ : QubitSpace m}
    (hψ₀ : IsNormalizedState ψ₀) (circuit₁ circuit₂ : List (CircuitBlock m p))
    (obsSupp : Fin κ → Finset (Fin m)) {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hOsupp : ∀ k, HasQubitSupport (obsSupp k) (O k)) (hOsymm : ∀ k, (O k).IsSymmetric)
    (hOnorm : ∀ k ψ, ‖O k ψ‖ ≤ ‖ψ‖) {C_use M_cone N_cone : ℕ}
    (hcnt₁ : ∀ i, circuitParamCount circuit₁ i ≤ C_use)
    (hcnt₂ : ∀ i, circuitParamCount circuit₂ i ≤ C_use)
    (hN₁ : ∀ k, (circuitPastLightCone circuit₁ (obsSupp k)).card ≤ N_cone)
    (hN₂ : ∀ k, (circuitPastLightCone circuit₂ (obsSupp k)).card ≤ N_cone)
    (hM₁ : ∀ i, (circuitFutureLightCone circuit₁ obsSupp i).card ≤ M_cone)
    (hM₂ : ∀ i, (circuitFutureLightCone circuit₂ obsSupp i).card ≤ M_cone) :
    ProbabilityTheory.HasBoundedDifferences (empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O)
      (fun i ↦ if (circuitFutureLightCone circuit₁ obsSupp i).Nonempty ∨
          (circuitFutureLightCone circuit₂ obsSupp i).Nonempty
        then qntkBoundedDiffConst N N_K C_use M_cone N_cone else 0) := by
  classical
  rw [ProbabilityTheory.hasBoundedDifferences_iff]
  intro i θ θ' hagree
  rw [empiricalQNTK_eq_triple_sum, empiricalQNTK_eq_triple_sum, ← mul_sub, abs_mul, abs_one_div,
    abs_mul, abs_of_nonneg (sq_nonneg N), one_div_mul_eq_div]
  set D₁ : Fin p → Fin κ → (Fin p → ℝ) → ℝ := fun j k φ ↦
    deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₁ (O k) (Function.update φ j t)) (φ j)
  set D₂ : Fin p → Fin κ → (Fin p → ℝ) → ℝ := fun j k φ ↦
    deriv (fun t ↦ circuitObsExpectation ψ₀ circuit₂ (O k) (Function.update φ j t)) (φ j)
  set S₁ : Finset (Fin p × Fin κ × Fin κ) :=
    (circuitFutureLightCone circuit₁ obsSupp i).biUnion fun k₁ ↦
      (circuitPastLightCone circuit₁ (obsSupp k₁)).biUnion fun j ↦
        (circuitFutureLightCone circuit₂ obsSupp j).image fun k₂ ↦ (j, k₁, k₂)
  set S₂ : Finset (Fin p × Fin κ × Fin κ) :=
    (circuitFutureLightCone circuit₂ obsSupp i).biUnion fun k₂ ↦
      (circuitPastLightCone circuit₂ (obsSupp k₂)).biUnion fun j ↦
        (circuitFutureLightCone circuit₁ obsSupp j).image fun k₁ ↦ (j, k₁, k₂)
  have hvanish : ∀ x : Fin p × Fin κ × Fin κ, x ∉ S₁ ∪ S₂ →
      D₁ x.1 x.2.1 θ * D₂ x.1 x.2.2 θ - D₁ x.1 x.2.1 θ' * D₂ x.1 x.2.2 θ' = 0 := by
    rintro ⟨j, k₁, k₂⟩ hx
    have hx₁ : (j, k₁, k₂) ∉ S₁ := fun h ↦ hx (Finset.mem_union_left _ h)
    have hx₂ : (j, k₁, k₂) ∉ S₂ := fun h ↦ hx (Finset.mem_union_right _ h)
    by_cases hj₁ : j ∈ circuitPastLightCone circuit₁ (obsSupp k₁)
    · by_cases hj₂ : j ∈ circuitPastLightCone circuit₂ (obsSupp k₂)
      · have hk₁_not : k₁ ∉ circuitFutureLightCone circuit₁ obsSupp i := fun hk₁ ↦
          hx₁ (Finset.mem_biUnion.mpr ⟨k₁, hk₁, Finset.mem_biUnion.mpr
            ⟨j, hj₁, Finset.mem_image.mpr ⟨k₂, (mem_circuitFutureLightCone_iff _ _ _ _).mpr hj₂,
              rfl⟩⟩⟩)
        have hk₂_not : k₂ ∉ circuitFutureLightCone circuit₂ obsSupp i := fun hk₂ ↦
          hx₂ (Finset.mem_biUnion.mpr ⟨k₂, hk₂, Finset.mem_biUnion.mpr
            ⟨j, hj₂, Finset.mem_image.mpr ⟨k₁, (mem_circuitFutureLightCone_iff _ _ _ _).mpr hj₁,
              rfl⟩⟩⟩)
        have hd₁ := deriv_circuitObsExpectation_eq_of_notMem_futureLightCone
          ψ₀ circuit₁ obsSupp O hOsupp hk₁_not hagree j
        have hd₂ := deriv_circuitObsExpectation_eq_of_notMem_futureLightCone
          ψ₀ circuit₂ obsSupp O hOsupp hk₂_not hagree j
        change D₁ j k₁ θ * D₂ j k₂ θ - D₁ j k₁ θ' * D₂ j k₂ θ' = 0
        dsimp only [D₁, D₂]; rw [hd₁, hd₂, sub_self]
      · have hd₂ := deriv_circuitObsExpectation_eq_zero_of_notMem ψ₀ circuit₂ (hOsupp k₂) hj₂
          (θ := θ)
        have hd₂' := deriv_circuitObsExpectation_eq_zero_of_notMem ψ₀ circuit₂ (hOsupp k₂) hj₂
          (θ := θ')
        change D₁ j k₁ θ * D₂ j k₂ θ - D₁ j k₁ θ' * D₂ j k₂ θ' = 0
        dsimp only [D₂]; rw [hd₂, hd₂']; ring
    · have hd₁ := deriv_circuitObsExpectation_eq_zero_of_notMem ψ₀ circuit₁ (hOsupp k₁) hj₁
        (θ := θ)
      have hd₁' := deriv_circuitObsExpectation_eq_zero_of_notMem ψ₀ circuit₁ (hOsupp k₁) hj₁
        (θ := θ')
      change D₁ j k₁ θ * D₂ j k₂ θ - D₁ j k₁ θ' * D₂ j k₂ θ' = 0
      dsimp only [D₁]; rw [hd₁, hd₁']; ring
  have hsum_eq : (∑ x : Fin p × Fin κ × Fin κ, D₁ x.1 x.2.1 θ * D₂ x.1 x.2.2 θ) -
      (∑ x : Fin p × Fin κ × Fin κ, D₁ x.1 x.2.1 θ' * D₂ x.1 x.2.2 θ') =
      ∑ x ∈ S₁ ∪ S₂, (D₁ x.1 x.2.1 θ * D₂ x.1 x.2.2 θ - D₁ x.1 x.2.1 θ' * D₂ x.1 x.2.2 θ') := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ hvanish x hx).symm
  have hterm : ∀ x : Fin p × Fin κ × Fin κ,
      |D₁ x.1 x.2.1 θ * D₂ x.1 x.2.2 θ - D₁ x.1 x.2.1 θ' * D₂ x.1 x.2.2 θ'| ≤
        8 * (C_use : ℝ) ^ 2 := fun ⟨j, k₁, k₂⟩ ↦ by
    have b₁ (φ : Fin p → ℝ) : |D₁ j k₁ φ| ≤ 2 * (C_use : ℝ) :=
      (abs_deriv_circuitObsExpectation_le hψ₀ circuit₁ (hOsymm k₁) (hOnorm k₁) φ j).trans
        (by gcongr; exact hcnt₁ j)
    have b₂ (φ : Fin p → ℝ) : |D₂ j k₂ φ| ≤ 2 * (C_use : ℝ) :=
      (abs_deriv_circuitObsExpectation_le hψ₀ circuit₂ (hOsymm k₂) (hOnorm k₂) φ j).trans
        (by gcongr; exact hcnt₂ j)
    calc |D₁ j k₁ θ * D₂ j k₂ θ - D₁ j k₁ θ' * D₂ j k₂ θ'|
        ≤ |D₁ j k₁ θ * D₂ j k₂ θ| + |D₁ j k₁ θ' * D₂ j k₂ θ'| := abs_sub _ _
      _ = |D₁ j k₁ θ| * |D₂ j k₂ θ| + |D₁ j k₁ θ'| * |D₂ j k₂ θ'| := by rw [abs_mul, abs_mul]
      _ ≤ (2 * (C_use : ℝ)) * (2 * (C_use : ℝ)) + (2 * (C_use : ℝ)) * (2 * (C_use : ℝ)) :=
          add_le_add
            (mul_le_mul (b₁ θ) (b₂ θ) (abs_nonneg _) (by positivity))
            (mul_le_mul (b₁ θ') (b₂ θ') (abs_nonneg _) (by positivity))
      _ = 8 * (C_use : ℝ) ^ 2 := by ring
  have hS₁ : S₁.card ≤ (circuitFutureLightCone circuit₁ obsSupp i).card * N_cone * M_cone := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ k₁ ∈ circuitFutureLightCone circuit₁ obsSupp i,
          ((circuitPastLightCone circuit₁ (obsSupp k₁)).biUnion fun j ↦
            (circuitFutureLightCone circuit₂ obsSupp j).image fun k₂ ↦ (j, k₁, k₂)).card
        ≤ ∑ k₁ ∈ circuitFutureLightCone circuit₁ obsSupp i,
            ∑ j ∈ circuitPastLightCone circuit₁ (obsSupp k₁),
              (circuitFutureLightCone circuit₂ obsSupp j).card :=
          Finset.sum_le_sum fun k₁ _ ↦
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ Finset.card_image_le)
      _ ≤ ∑ k₁ ∈ circuitFutureLightCone circuit₁ obsSupp i,
            ∑ _j ∈ circuitPastLightCone circuit₁ (obsSupp k₁), M_cone :=
          Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun j _ ↦ hM₂ j
      _ ≤ ∑ _k₁ ∈ circuitFutureLightCone circuit₁ obsSupp i, N_cone * M_cone := by
          refine Finset.sum_le_sum fun k₁ _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right M_cone (hN₁ k₁)
      _ = (circuitFutureLightCone circuit₁ obsSupp i).card * N_cone * M_cone := by
          rw [Finset.sum_const, smul_eq_mul, mul_assoc]
  have hS₂ : S₂.card ≤ (circuitFutureLightCone circuit₂ obsSupp i).card * N_cone * M_cone := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ k₂ ∈ circuitFutureLightCone circuit₂ obsSupp i,
          ((circuitPastLightCone circuit₂ (obsSupp k₂)).biUnion fun j ↦
            (circuitFutureLightCone circuit₁ obsSupp j).image fun k₁ ↦ (j, k₁, k₂)).card
        ≤ ∑ k₂ ∈ circuitFutureLightCone circuit₂ obsSupp i,
            ∑ j ∈ circuitPastLightCone circuit₂ (obsSupp k₂),
              (circuitFutureLightCone circuit₁ obsSupp j).card :=
          Finset.sum_le_sum fun k₂ _ ↦
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ Finset.card_image_le)
      _ ≤ ∑ k₂ ∈ circuitFutureLightCone circuit₂ obsSupp i,
            ∑ _j ∈ circuitPastLightCone circuit₂ (obsSupp k₂), M_cone :=
          Finset.sum_le_sum fun k₂ _ ↦ Finset.sum_le_sum fun j _ ↦ hM₁ j
      _ ≤ ∑ _k₂ ∈ circuitFutureLightCone circuit₂ obsSupp i, N_cone * M_cone := by
          refine Finset.sum_le_sum fun k₂ _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right M_cone (hN₂ k₂)
      _ = (circuitFutureLightCone circuit₂ obsSupp i).card * N_cone * M_cone := by
          rw [Finset.sum_const, smul_eq_mul, mul_assoc]
  by_cases hne : (circuitFutureLightCone circuit₁ obsSupp i).Nonempty ∨
      (circuitFutureLightCone circuit₂ obsSupp i).Nonempty
  · simp only [hne, ↓reduceIte, qntkBoundedDiffConst_def]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    rw [hsum_eq]
    have hcard : (S₁ ∪ S₂).card ≤ 2 * M_cone * N_cone * M_cone := by
      have h12 := (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hS₁ hS₂)
      have hm1 : (circuitFutureLightCone circuit₁ obsSupp i).card * N_cone * M_cone ≤
          M_cone * N_cone * M_cone :=
        Nat.mul_le_mul_right M_cone (Nat.mul_le_mul_right N_cone (hM₁ i))
      have hm2 : (circuitFutureLightCone circuit₂ obsSupp i).card * N_cone * M_cone ≤
          M_cone * N_cone * M_cone :=
        Nat.mul_le_mul_right M_cone (Nat.mul_le_mul_right N_cone (hM₂ i))
      calc (S₁ ∪ S₂).card ≤ _ := h12
        _ ≤ M_cone * N_cone * M_cone + M_cone * N_cone * M_cone := add_le_add hm1 hm2
        _ = 2 * M_cone * N_cone * M_cone := by ring
    calc |∑ x ∈ S₁ ∪ S₂, (D₁ x.1 x.2.1 θ * D₂ x.1 x.2.2 θ - D₁ x.1 x.2.1 θ' * D₂ x.1 x.2.2 θ')|
        ≤ ∑ x ∈ S₁ ∪ S₂, |D₁ x.1 x.2.1 θ * D₂ x.1 x.2.2 θ - D₁ x.1 x.2.1 θ' * D₂ x.1 x.2.2 θ'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ S₁ ∪ S₂, 8 * (C_use : ℝ) ^ 2 := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = ((S₁ ∪ S₂).card : ℝ) * (8 * (C_use : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * M_cone * N_cone * M_cone : ℕ) : ℝ) * (8 * (C_use : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = 16 * (C_use : ℝ) ^ 2 * (M_cone : ℝ) ^ 2 * (N_cone : ℝ) := by push_cast; ring
  · simp only [hne, ↓reduceIte]; push Not at hne
    have hS₁0 : S₁.card = 0 := Nat.eq_zero_of_le_zero (by simpa [hne.1] using hS₁)
    have hS₂0 : S₂.card = 0 := Nat.eq_zero_of_le_zero (by simpa [hne.2] using hS₂)
    have hU0 : S₁ ∪ S₂ = ∅ := Finset.card_eq_zero.mp
      (Nat.eq_zero_of_le_zero ((Finset.card_union_le S₁ S₂).trans_eq (by rw [hS₁0, hS₂0])))
    rw [hsum_eq, hU0, Finset.sum_empty, abs_zero, zero_div]

/-- Integrability of `empiricalQNTK` under any product probability measure when observables are
symmetric and contraction operators. -/
theorem integrable_empiricalQNTKOf {m p κ : ℕ} (μ : Fin p → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (N N_K : ℝ) {ψ₀ : QubitSpace m}
    (hψ₀ : IsNormalizedState ψ₀) (circuit₁ circuit₂ : List (CircuitBlock m p))
    (obsSupp : Fin κ → Finset (Fin m)) {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hOsupp : ∀ k, HasQubitSupport (obsSupp k) (O k)) (hOsymm : ∀ k, (O k).IsSymmetric)
    (hOnorm : ∀ k ψ, ‖O k ψ‖ ≤ ‖ψ‖) :
    Integrable (empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O) (Measure.pi μ) := by
  let fC : Fin p → ℕ := fun i ↦ max (circuitParamCount circuit₁ i) (circuitParamCount circuit₂ i)
  let fN : Fin κ → ℕ := fun k ↦
    max (circuitPastLightCone circuit₁ (obsSupp k)).card
      (circuitPastLightCone circuit₂ (obsSupp k)).card
  let fM : Fin p → ℕ := fun i ↦
    max (circuitFutureLightCone circuit₁ obsSupp i).card
      (circuitFutureLightCone circuit₂ obsSupp i).card
  let C_use := Finset.univ.sup fC
  let N_cone := Finset.univ.sup fN
  let M_cone := Finset.univ.sup fM
  have hbd := hasBoundedDifferences_empiricalQNTK N N_K hψ₀ circuit₁ circuit₂ obsSupp hOsupp hOsymm
    hOnorm (C_use := C_use) (M_cone := M_cone) (N_cone := N_cone)
    (fun i ↦ (le_max_left _ _).trans (Finset.le_sup (f := fC) (Finset.mem_univ i)))
    (fun i ↦ (le_max_right _ _).trans (Finset.le_sup (f := fC) (Finset.mem_univ i)))
    (fun k ↦ (le_max_left _ _).trans (Finset.le_sup (f := fN) (Finset.mem_univ k)))
    (fun k ↦ (le_max_right _ _).trans (Finset.le_sup (f := fN) (Finset.mem_univ k)))
    (fun i ↦ (le_max_left _ _).trans (Finset.le_sup (f := fM) (Finset.mem_univ i)))
    (fun i ↦ (le_max_right _ _).trans (Finset.le_sup (f := fM) (Finset.mem_univ i)))
  exact hbd.integrable μ (measurable_empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ hOsymm)

/-- **Non-asymptotic McDiarmid QNTK concentration (Girardi–De Palma, Theorem 4.13)** for any
product probability distribution `Measure.pi μ` of independent parameters, with explicit universal
constant `1 / 128` (and tight two-sided prefactor `2`). -/
theorem measureReal_abs_empiricalQNTK_sub_analyticQNTKOf_ge_le {m p κ : ℕ}
    (μ : Fin p → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (N N_K : ℝ)
    {ψ₀ : QubitSpace m} (hψ₀ : IsNormalizedState ψ₀)
    (circuit₁ circuit₂ : List (CircuitBlock m p)) (obsSupp : Fin κ → Finset (Fin m))
    {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hOsupp : ∀ k, HasQubitSupport (obsSupp k) (O k)) (hOsymm : ∀ k, (O k).IsSymmetric)
    (hOnorm : ∀ k ψ, ‖O k ψ‖ ≤ ‖ψ‖) {C_use M_cone N_cone p_act : ℕ}
    (hcnt₁ : ∀ i, circuitParamCount circuit₁ i ≤ C_use)
    (hcnt₂ : ∀ i, circuitParamCount circuit₂ i ≤ C_use)
    (hN₁ : ∀ k, (circuitPastLightCone circuit₁ (obsSupp k)).card ≤ N_cone)
    (hN₂ : ∀ k, (circuitPastLightCone circuit₂ (obsSupp k)).card ≤ N_cone)
    (hM₁ : ∀ i, (circuitFutureLightCone circuit₁ obsSupp i).card ≤ M_cone)
    (hM₂ : ∀ i, (circuitFutureLightCone circuit₂ obsSupp i).card ≤ M_cone)
    (hact : (Finset.univ.filter fun i ↦
      (circuitFutureLightCone circuit₁ obsSupp i).Nonempty ∨
      (circuitFutureLightCone circuit₂ obsSupp i).Nonempty).card ≤ p_act)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {θ | ε ≤ |empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ -
        analyticQNTKOf μ N N_K ψ₀ circuit₁ circuit₂ O|} ≤
      2 * Real.exp (-((1 / 128 : ℝ) * ε ^ 2 * N_K ^ 2 * N ^ 4 /
        ((p_act : ℝ) * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2))) := by
  classical
  let actSet := Finset.univ.filter fun i : Fin p ↦
    (circuitFutureLightCone circuit₁ obsSupp i).Nonempty ∨
    (circuitFutureLightCone circuit₂ obsSupp i).Nonempty
  let c : Fin p → ℝ := fun i ↦ if i ∈ actSet then qntkBoundedDiffConst N N_K C_use M_cone N_cone
    else 0
  have hbd : ProbabilityTheory.HasBoundedDifferences
      (empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O) c := by
    simpa only [c, actSet, Finset.mem_filter, Finset.mem_univ, true_and] using
      hasBoundedDifferences_empiricalQNTK N N_K hψ₀ circuit₁ circuit₂ obsSupp hOsupp hOsymm hOnorm
        hcnt₁ hcnt₂ hN₁ hN₂ hM₁ hM₂
  have hmeas := measurable_empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ hOsymm
  have htail := hbd.measureReal_abs_sub_integral_ge_le μ hmeas hε
  rw [← analyticQNTKOf_def] at htail
  by_cases hzero : ∑ i : Fin p, c i ^ 2 = 0
  · rcases hε.eq_or_lt with rfl | hεpos
    · simp only [sq, zero_mul, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
    · rw [analyticQNTKOf_def, hbd.measureReal_abs_sub_integral_ge_eq_zero μ hzero hεpos]
      positivity
  · refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hsum_pos : 0 < ∑ i : Fin p, c i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hzero)
    have hsum_le : ∑ i : Fin p, c i ^ 2 ≤
        256 * (p_act : ℝ) * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2 /
          (N_K ^ 2 * N ^ 4) := by
      have hterm : ∑ i : Fin p, c i ^ 2 =
          (actSet.card : ℝ) * (qntkBoundedDiffConst N N_K C_use M_cone N_cone) ^ 2 := by
        have hc : ∀ i : Fin p, c i ^ 2 = if i ∈ actSet then
            (qntkBoundedDiffConst N N_K C_use M_cone N_cone) ^ 2 else 0 := fun i ↦ by
          dsimp only [c]; split_ifs <;> simp
        simp_rw [hc, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      have hsq : (qntkBoundedDiffConst N N_K C_use M_cone N_cone) ^ 2 =
          256 * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2 / (N_K ^ 2 * N ^ 4) := by
        simp only [qntkBoundedDiffConst_def, div_pow, mul_pow, sq_abs]; ring
      rw [hterm, hsq]
      calc (actSet.card : ℝ) * (256 * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2 /
              (N_K ^ 2 * N ^ 4))
          ≤ (p_act : ℝ) * (256 * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2 /
              (N_K ^ 2 * N ^ 4)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hact) (by positivity)
        _ = 256 * (p_act : ℝ) * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2 /
              (N_K ^ 2 * N ^ 4) := by ring
    have hB_pos : 0 < 256 * (p_act : ℝ) * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2 /
        (N_K ^ 2 * N ^ 4) := hsum_pos.trans_le hsum_le
    have hdenom_pos : 0 < (p_act : ℝ) * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2 ∧
        0 < N_K ^ 2 * N ^ 4 := by
      have h1 : (p_act : ℝ) * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2 ≠ 0 ∧
          N_K ^ 2 * N ^ 4 ≠ 0 := by
        constructor <;> intro h
        · have hbad : 256 * (p_act : ℝ) * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2 /
              (N_K ^ 2 * N ^ 4) = 0 := by
            rw [show 256 * (p_act : ℝ) * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2 =
                256 * ((p_act : ℝ) * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2)
                by ring, h, mul_zero, zero_div]
          linarith
        · have hbad : 256 * (p_act : ℝ) * (C_use : ℝ) ^ 4 * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2 /
              (N_K ^ 2 * N ^ 4) = 0 := by rw [h, div_zero]
          linarith
      exact ⟨lt_of_le_of_ne (by positivity) (Ne.symm h1.1),
        lt_of_le_of_ne (by positivity) (Ne.symm h1.2)⟩
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * ε ^ 2) hsum_pos hsum_le
    rw [neg_mul, neg_div]
    refine (neg_le_neg hdiv).trans_eq (congrArg Neg.neg ?_)
    field_simp [hdenom_pos.1.ne', hdenom_pos.2.ne']; ring

/-- **Uniform-initialization McDiarmid QNTK concentration** on `qnnInitMeasure p` for circuits
with `circuitParamCount ≤ 1` and `p ≤ L * m`. -/
theorem measureReal_abs_empiricalQNTK_sub_analyticQNTK_ge_le {m p κ L : ℕ} (N N_K : ℝ)
    {ψ₀ : QubitSpace m} (hψ₀ : IsNormalizedState ψ₀)
    (circuit₁ circuit₂ : List (CircuitBlock m p)) (obsSupp : Fin κ → Finset (Fin m))
    {O : Fin κ → QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hOsupp : ∀ k, HasQubitSupport (obsSupp k) (O k)) (hOsymm : ∀ k, (O k).IsSymmetric)
    (hOnorm : ∀ k ψ, ‖O k ψ‖ ≤ ‖ψ‖) {M_cone N_cone : ℕ}
    (hcnt₁ : ∀ i, circuitParamCount circuit₁ i ≤ 1)
    (hcnt₂ : ∀ i, circuitParamCount circuit₂ i ≤ 1)
    (hN₁ : ∀ k, (circuitPastLightCone circuit₁ (obsSupp k)).card ≤ N_cone)
    (hN₂ : ∀ k, (circuitPastLightCone circuit₂ (obsSupp k)).card ≤ N_cone)
    (hM₁ : ∀ i, (circuitFutureLightCone circuit₁ obsSupp i).card ≤ M_cone)
    (hM₂ : ∀ i, (circuitFutureLightCone circuit₂ obsSupp i).card ≤ M_cone)
    (hp : p ≤ L * m) {ε : ℝ} (hε : 0 ≤ ε) :
    (qnnInitMeasure p).real {θ | ε ≤ |empiricalQNTK N N_K ψ₀ circuit₁ circuit₂ O θ -
        analyticQNTK N N_K ψ₀ circuit₁ circuit₂ O|} ≤
      2 * Real.exp (-((1 / 128 : ℝ) * ε ^ 2 * N_K ^ 2 * N ^ 4 /
        ((L : ℝ) * (m : ℝ) * (M_cone : ℝ) ^ 4 * (N_cone : ℝ) ^ 2))) := by
  let : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
  have hact : (Finset.univ.filter fun i : Fin p ↦
      (circuitFutureLightCone circuit₁ obsSupp i).Nonempty ∨
      (circuitFutureLightCone circuit₂ obsSupp i).Nonempty).card ≤ L * m :=
    (Finset.card_filter_le _ _).trans (by simpa using hp)
  simpa only [qnnInitMeasure_def, analyticQNTK, Nat.cast_one, one_pow, mul_one, Nat.cast_mul]
    using measureReal_abs_empiricalQNTK_sub_analyticQNTKOf_ge_le
      (fun _ ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) N N_K hψ₀ circuit₁ circuit₂ obsSupp
      hOsupp hOsymm hOnorm hcnt₁ hcnt₂ hN₁ hN₂ hM₁ hM₂ hact hε

/-- **Asymptotic convergence in probability of the empirical QNTK to the analytic QNTK** under
the light-cone scaling condition `L * m * |M|^4 * |N|^2 / N^4 → 0` and uniform lower-bounded
normalization `0 < c_K ≤ |N_K m|`. -/
theorem tendsto_measureReal_abs_empiricalQNTK_sub_analyticQNTK_zero
    {p κ L M_cone N_cone : ℕ → ℕ} {μ : ∀ m, Fin (p m) → Measure ℝ}
    [∀ m i, IsProbabilityMeasure (μ m i)] {N N_K : ℕ → ℝ} {ψ₀ : ∀ m, QubitSpace m}
    (hψ₀ : ∀ m, IsNormalizedState (ψ₀ m))
    (circuit₁ circuit₂ : ∀ m, List (CircuitBlock m (p m)))
    (obsSupp : ∀ m, Fin (κ m) → Finset (Fin m))
    {O : ∀ m, Fin (κ m) → QubitSpace m →ₗ[ℂ] QubitSpace m}
    (hOsupp : ∀ m k, HasQubitSupport (obsSupp m k) (O m k))
    (hOsymm : ∀ m k, (O m k).IsSymmetric) (hOnorm : ∀ m k ψ, ‖O m k ψ‖ ≤ ‖ψ‖)
    {C_use : ℕ} (hcnt₁ : ∀ m i, circuitParamCount (circuit₁ m) i ≤ C_use)
    (hcnt₂ : ∀ m i, circuitParamCount (circuit₂ m) i ≤ C_use)
    (hN₁ : ∀ m k, (circuitPastLightCone (circuit₁ m) (obsSupp m k)).card ≤ N_cone m)
    (hN₂ : ∀ m k, (circuitPastLightCone (circuit₂ m) (obsSupp m k)).card ≤ N_cone m)
    (hM₁ : ∀ m i, (circuitFutureLightCone (circuit₁ m) (obsSupp m) i).card ≤ M_cone m)
    (hM₂ : ∀ m i, (circuitFutureLightCone (circuit₂ m) (obsSupp m) i).card ≤ M_cone m)
    (hp : ∀ m, p m ≤ L m * m) {c_K : ℝ} (hc_K : 0 < c_K) (hNK : ∀ m, c_K ≤ |N_K m|)
    (hscaling : Tendsto (fun m : ℕ ↦
      ((L m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2) / (N m) ^ 4)
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦
      (Measure.pi (μ m)).real {θ | ε ≤ |empiricalQNTK (N m) (N_K m) (ψ₀ m)
          (circuit₁ m) (circuit₂ m) (O m) θ -
        analyticQNTKOf (μ m) (N m) (N_K m) (ψ₀ m) (circuit₁ m) (circuit₂ m) (O m)|})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hzero_case : ∀ m,
      (L m = 0 ∨ m = 0 ∨ C_use = 0 ∨ M_cone m = 0 ∨ N_cone m = 0 ∨ N m = 0) →
      (Measure.pi (μ m)).real {θ | ε ≤ |empiricalQNTK (N m) (N_K m) (ψ₀ m)
          (circuit₁ m) (circuit₂ m) (O m) θ -
        analyticQNTKOf (μ m) (N m) (N_K m) (ψ₀ m) (circuit₁ m) (circuit₂ m) (O m)|} = 0 := by
    intro m hm
    have hbd := hasBoundedDifferences_empiricalQNTK (N m) (N_K m) (hψ₀ m) (circuit₁ m)
      (circuit₂ m) (obsSupp m) (hOsupp m) (hOsymm m) (hOnorm m) (hcnt₁ m) (hcnt₂ m)
      (hN₁ m) (hN₂ m) (hM₁ m) (hM₂ m)
    have hbd0 : ProbabilityTheory.HasBoundedDifferences
        (empiricalQNTK (N m) (N_K m) (ψ₀ m) (circuit₁ m) (circuit₂ m) (O m)) 0 := by
      refine hbd.mono fun i ↦ ?_
      split_ifs
      · rw [qntkBoundedDiffConst_def]
        rcases hm with hL | rfl | rfl | hM | hN0 | hNm
        · have hp0 : p m = 0 := Nat.le_zero.mp (by simpa [hL] using hp m)
          exact Fin.elim0 (hp0 ▸ i)
        · have hp0 : p 0 = 0 := Nat.le_zero.mp (by simpa using hp 0)
          exact Fin.elim0 (hp0 ▸ i)
        · simp
        · simp [hM]
        · simp [hN0]
        · simp [hNm]
      · rfl
    simpa only [analyticQNTKOf_def] using
      hbd0.measureReal_abs_sub_integral_ge_eq_zero (μ m) (by simp) hε
  by_cases hC : C_use = 0
  · refine ⟨0, fun m _ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, hzero_case m (by simp [hC])]
    exact hδ
  · let K := max (Real.log (2 / δ) + 1) 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let thresh : ℝ := ((1 / 128 : ℝ) * ε ^ 2 * c_K ^ 2) / ((C_use : ℝ) ^ 4 * K)
    have hC_pos : (0 : ℝ) < (C_use : ℝ) ^ 4 := by positivity
    have hthresh_pos : 0 < thresh := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hscaling thresh hthresh_pos
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    by_cases hdeg : L m = 0 ∨ m = 0 ∨ C_use = 0 ∨ M_cone m = 0 ∨ N_cone m = 0 ∨ N m = 0
    · rw [hzero_case m hdeg]; exact hδ
    · push Not at hdeg
      obtain ⟨hLm, hm0, hCu, hMm, hNm, hNval⟩ := hdeg
      have hLm_pos : (0 : ℝ) < L m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hLm)
      have hm0_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hMm_pos : (0 : ℝ) < M_cone m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hMm)
      have hNm_pos : (0 : ℝ) < N_cone m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNm)
      have hCu_pos : (0 : ℝ) < C_use := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCu)
      have hr_pos : 0 < ((L m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2) /
          (N m) ^ 4 := by positivity
      have hr_lt : ((L m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2) /
          (N m) ^ 4 < thresh := by
        have hdist := hM m hm
        rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hdist
        exact hdist
      have hact : (Finset.univ.filter fun i : Fin (p m) ↦
          (circuitFutureLightCone (circuit₁ m) (obsSupp m) i).Nonempty ∨
          (circuitFutureLightCone (circuit₂ m) (obsSupp m) i).Nonempty).card ≤ L m * m :=
        (Finset.card_filter_le _ _).trans (by simpa using hp m)
      have hconc := measureReal_abs_empiricalQNTK_sub_analyticQNTKOf_ge_le (μ m) (N m) (N_K m)
        (hψ₀ m) (circuit₁ m) (circuit₂ m) (obsSupp m) (hOsupp m) (hOsymm m) (hOnorm m)
        (hcnt₁ m) (hcnt₂ m) (hN₁ m) (hN₂ m) (hM₁ m) (hM₂ m) hact hε.le
      have hNK_sq : c_K ^ 2 ≤ (N_K m) ^ 2 := by
        rw [← sq_abs (N_K m)]; exact pow_le_pow_left₀ hc_K.le (hNK m) 2
      have hden_pos : 0 < ((L m * m : ℕ) : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
          (N_cone m : ℝ) ^ 2 := by push_cast; positivity
      have hexp_ge : K < ((1 / 128 : ℝ) * ε ^ 2 * (N_K m) ^ 2 * (N m) ^ 4) /
          (((L m * m : ℕ) : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2) := by
        have h1 : thresh * (C_use : ℝ) ^ 4 = ((1 / 128 : ℝ) * ε ^ 2 * c_K ^ 2) / K := by
          dsimp only [thresh]; field_simp [hC_pos.ne', hK_pos.ne']
        have h2 : (((L m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2) /
            (N m) ^ 4) * (C_use : ℝ) ^ 4 < ((1 / 128 : ℝ) * ε ^ 2 * c_K ^ 2) / K :=
          (mul_lt_mul_of_pos_right hr_lt hC_pos).trans_eq h1
        have h3 := (lt_div_iff₀ hK_pos).mp h2
        have h4 : K < ((1 / 128 : ℝ) * ε ^ 2 * c_K ^ 2) /
            ((((L m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2) / (N m) ^ 4) *
              (C_use : ℝ) ^ 4) := (lt_div_iff₀ (mul_pos hr_pos hC_pos)).mpr (by linarith [h3])
        refine h4.trans_le ?_
        have heq_den : ((((L m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2) /
            (N m) ^ 4) * (C_use : ℝ) ^ 4)⁻¹ =
            (N m) ^ 4 / (((L m * m : ℕ) : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 *
              (N_cone m : ℝ) ^ 2) := by
          push_cast
          field_simp [hNval, hLm_pos.ne', hm0_pos.ne', hCu_pos.ne', hMm_pos.ne', hNm_pos.ne']
        rw [div_eq_mul_inv, heq_den, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        gcongr
      have hexp_lt : Real.exp (-(((1 / 128 : ℝ) * ε ^ 2 * (N_K m) ^ 2 * (N m) ^ 4) /
          (((L m * m : ℕ) : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2))) <
          δ / 2 := by
        have hlog : Real.log (2 / δ) < ((1 / 128 : ℝ) * ε ^ 2 * (N_K m) ^ 2 * (N m) ^ 4) /
            (((L m * m : ℕ) : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2) :=
          lt_of_lt_of_le (by linarith [le_max_left (Real.log (2 / δ) + 1) 1]) hexp_ge.le
        have hlog_eq : Real.log (δ / 2) = -Real.log (2 / δ) := by rw [← Real.log_inv, inv_div]
        have hneg : -(((1 / 128 : ℝ) * ε ^ 2 * (N_K m) ^ 2 * (N m) ^ 4) /
            (((L m * m : ℕ) : ℝ) * (C_use : ℝ) ^ 4 * (M_cone m : ℝ) ^ 4 * (N_cone m : ℝ) ^ 2)) <
            Real.log (δ / 2) := by linarith
        simpa only [Real.exp_log (half_pos hδ)] using Real.exp_lt_exp.mpr hneg
      exact hconc.trans_lt (by linarith)

end QNTKConcentration

section Witnesses

private noncomputable def singleRxBlock (m : ℕ) (q₀ : Fin m) : CircuitBlock m m where
  gates :=
    [ParamGate.rot q₀ (pauliXOp q₀) (isSymmetric_pauliXOp q₀) (pauliXOp_comp_self q₀)
      {q₀} (hasQubitSupport_pauliXOp q₀)]
  pairwiseComm := fun _ ↦ List.pairwise_singleton _ _

private lemma circuitParamCount_singleRx_le {m : ℕ} (q₀ i : Fin m) :
    circuitParamCount [singleRxBlock m q₀] i ≤ 1 := by
  simp only [circuitParamCount_cons, circuitParamCount_nil, add_zero, blockParamCount_def,
    singleRxBlock]
  exact List.countP_le_length

private lemma circuitPastLightCone_singleRx_subset {m : ℕ} (q₀ : Fin m) (S : Finset (Fin m)) :
    circuitPastLightCone [singleRxBlock m q₀] S ⊆ {q₀} := by
  intro i hi
  rw [circuitPastLightCone_cons, circuitBackwardQubits_nil, circuitPastLightCone_nil,
    Finset.union_empty, mem_blockPastLightCone] at hi
  obtain ⟨g, hg, _, hopt⟩ := hi
  simp only [singleRxBlock, List.mem_singleton] at hg
  subst hg
  have hqi : q₀ = i := by simpa using hopt
  simp [hqi]

private lemma circuitPastLightCone_singleRx_card_le {m : ℕ} (q₀ : Fin m) (S : Finset (Fin m)) :
    (circuitPastLightCone [singleRxBlock m q₀] S).card ≤ 1 :=
  (Finset.card_le_card (circuitPastLightCone_singleRx_subset q₀ S)).trans_eq
    (Finset.card_singleton _)

private lemma circuitFutureLightCone_singleRx_card_le {m : ℕ} (q₀ i : Fin m) :
    (circuitFutureLightCone [singleRxBlock m q₀] (fun k ↦ {k}) i).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  rw [mem_circuitFutureLightCone_iff, circuitPastLightCone_cons, circuitBackwardQubits_nil,
    circuitPastLightCone_nil, Finset.union_empty, mem_blockPastLightCone] at ha hb
  obtain ⟨ga, hga, hda, _⟩ := ha
  obtain ⟨gb, hgb, hdb, _⟩ := hb
  simp only [singleRxBlock, List.mem_singleton] at hga hgb
  subst hga hgb
  simp only [ParamGate.supp_rot] at hda hdb
  have haq : a = q₀ := by
    by_contra hne
    exact hda (Finset.disjoint_singleton.mpr (Ne.symm hne))
  have hbq : b = q₀ := by
    by_contra hne
    exact hdb (Finset.disjoint_singleton.mpr (Ne.symm hne))
  exact haq.trans hbq.symm

private lemma circuitObsExpectation_singleRx {m : ℕ} (q₀ k : Fin m) (θ : Fin m → ℝ) :
    circuitObsExpectation (ket fun _ : Fin m ↦ false) [singleRxBlock m q₀]
        (pauliZOp k) θ =
      if k = q₀ then Real.cos (2 * θ q₀) else 1 := by
  let U := pauliRotLinearIsometryEquiv (pauliXOp q₀) (isSymmetric_pauliXOp q₀)
    (pauliXOp_comp_self q₀) (θ q₀)
  have hU_eq : paramCircuitUnitary [singleRxBlock m q₀] θ = U := by
    ext ψ; simp [singleRxBlock, U]
  rw [circuitObsExpectation_apply, hU_eq]
  by_cases hkq : k = q₀
  · subst hkq
    simp only [↓reduceIte]
    dsimp only [U]
    rw [pauliRotLinearIsometryEquiv_apply]
    exact expectationValue_pauliZOp_pauliRotOp_pauliXOp_ket_zero k (θ k)
  · simp only [hkq, ↓reduceIte]
    have hdis : Disjoint ({q₀} : Finset (Fin m)) {k} :=
      Finset.disjoint_singleton.mpr (Ne.symm hkq)
    have hUsupp : HasQubitSupport {q₀} U.toLinearMap := by
      rw [pauliRotLinearIsometryEquiv_toLinearMap]
      exact hasQubitSupport_pauliRotOp (hasQubitSupport_pauliXOp q₀) (θ q₀)
    have hconj := conj_eq_of_hasQubitSupport_disjoint hUsupp (hasQubitSupport_pauliZOp k) hdis
    have hid : expectationValue (pauliZOp k) (U (ket fun _ : Fin m ↦ false)) =
        expectationValue (U.symm.toLinearMap ∘ₗ pauliZOp k ∘ₗ U.toLinearMap)
          (ket fun _ : Fin m ↦ false) := by
      simp only [expectationValue_apply, LinearMap.comp_apply]
      congr 1
      change ⟪U (ket fun _ : Fin m ↦ false), pauliZOp k (U (ket fun _ : Fin m ↦ false))⟫_ℂ =
        ⟪ket fun _ : Fin m ↦ false, U.symm (pauliZOp k (U (ket fun _ : Fin m ↦ false)))⟫_ℂ
      rw [← U.symm.inner_map_map (U (ket fun _ : Fin m ↦ false))
        (pauliZOp k (U (ket fun _ : Fin m ↦ false))), U.symm_apply_apply]
    rw [hid, hconj, expectationValue_apply, pauliZOp_ket]
    simp [bitSpin_false]

private lemma empiricalQNTK_singleRx {m : ℕ} (N N_K : ℝ) (q₀ : Fin m) (θ : Fin m → ℝ) :
    empiricalQNTK N N_K (ket fun _ : Fin m ↦ false) [singleRxBlock m q₀] [singleRxBlock m q₀]
        pauliZOp θ =
      (4 / (N_K * N ^ 2)) * (Real.sin (2 * θ q₀)) ^ 2 := by
  rw [empiricalQNTK_eq_sum]
  have hderiv : ∀ j : Fin m, qnnPartialDeriv N (ket fun _ ↦ false) [singleRxBlock m q₀]
        pauliZOp θ j =
      if j = q₀ then (1 / N) * (-2 * Real.sin (2 * θ q₀)) else 0 := fun j ↦ by
    rw [qnnPartialDeriv_apply]
    have hsum : (∑ k : Fin m, deriv (fun t ↦ circuitObsExpectation (ket fun _ ↦ false)
        [singleRxBlock m q₀] (pauliZOp k) (Function.update θ j t)) (θ j)) =
        deriv (fun t ↦ Real.cos (2 * Function.update θ j t q₀)) (θ j) := by
      rw [Finset.sum_eq_single q₀]
      · congr 1; funext t; simp only [circuitObsExpectation_singleRx, ↓reduceIte]
      · intro k _ hkq
        have hz : (fun t ↦ circuitObsExpectation (ket fun _ : Fin m ↦ false)
              [singleRxBlock m q₀] (pauliZOp k) (Function.update θ j t)) =
            fun _ ↦ 1 := funext fun t ↦ by
          simp only [circuitObsExpectation_singleRx, hkq, ↓reduceIte]
        rw [hz, deriv_const]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    by_cases hjq : j = q₀
    · subst hjq
      simp only [↓reduceIte, Function.update_self]
      have hd := (Real.hasDerivAt_cos (2 * θ j)).comp (θ j) (by
        simpa using (hasDerivAt_id (θ j)).const_mul 2)
      simp only [Function.comp_def] at hd
      rw [hd.deriv]; ring
    · have hz : (fun t ↦ Real.cos (2 * Function.update θ j t q₀)) =
          fun _ ↦ Real.cos (2 * θ q₀) := by
        funext t; rw [Function.update_of_ne (Ne.symm hjq)]
      rw [hz, deriv_const, mul_zero]; simp [hjq]
  simp_rw [hderiv]
  rw [Finset.sum_eq_single q₀]
  · simp only [↓reduceIte]; ring
  · intro j _ hjq; simp [hjq]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma integral_cos_two_nat_mul_add_uniformMeasure {n : ℕ} (hn : 0 < n) (a : ℝ) :
    ∫ t, Real.cos ((2 * n : ℝ) * t + a) ∂TauCeti.Probability.uniformMeasure 0 Real.pi = 0 := by
  rw [TauCeti.Probability.integral_uniformMeasure Real.pi_pos.le]
  have h2n : (2 * n : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc 0 Real.pi,
      HasDerivAt (fun s ↦ (1 / (2 * n : ℝ)) * Real.sin ((2 * n : ℝ) * s + a))
        (Real.cos ((2 * n : ℝ) * t + a)) t := fun t _ ↦ by
    have hi : HasDerivAt (fun s : ℝ ↦ (2 * n : ℝ) * s + a) (2 * n : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * n : ℝ)).add_const a
    have hcomp := (Real.hasDerivAt_sin ((2 * n : ℝ) * t + a)).comp t hi
    refine (hcomp.const_mul (1 / (2 * n : ℝ))).congr_deriv ?_
    field_simp [h2n]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 Real.pi)
  have hpi : (2 * n : ℝ) * Real.pi + a = a + (n : ℕ) * (2 * Real.pi) := by ring
  rw [hint, hpi, Real.sin_add_nat_mul_two_pi, mul_zero, zero_add, sub_self, smul_zero]

private lemma integral_cos_four_uniformMeasure :
    ∫ t, Real.cos (4 * t) ∂TauCeti.Probability.uniformMeasure 0 Real.pi = 0 := by
  have h := integral_cos_two_nat_mul_add_uniformMeasure (n := 2) (by decide) 0
  norm_num at h
  exact h

private lemma integral_sin_sq_two_uniformMeasure :
    ∫ t, (Real.sin (2 * t)) ^ 2 ∂TauCeti.Probability.uniformMeasure 0 Real.pi = 1 / 2 := by
  have heq : (fun t : ℝ ↦ (Real.sin (2 * t)) ^ 2) =
      fun t ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (4 * t) := by
    funext t
    have hc := Real.cos_two_mul (2 * t)
    rw [show 2 * (2 * t) = 4 * t by ring] at hc
    have hs := Real.sin_sq_add_cos_sq (2 * t)
    linarith
  have hint1 : Integrable (fun _ : ℝ ↦ (1 / 2 : ℝ))
      (TauCeti.Probability.uniformMeasure 0 Real.pi) := integrable_const _
  have hint2 : Integrable (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (4 * t))
      (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.integrable_uniformMeasure
      (((Real.continuous_cos.comp (by fun_prop)).const_mul _).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
  rw [heq, integral_sub hint1 hint2, integral_const, integral_const_mul,
    integral_cos_four_uniformMeasure, mul_zero, sub_zero, probReal_univ, one_smul]

private lemma integrable_of_continuous_abs_le {p : ℕ} (μ : Fin p → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {f : (Fin p → ℝ) → ℝ} (hf : Continuous f) (C : ℝ)
    (hC : ∀ θ, |f θ| ≤ C) : Integrable f (Measure.pi μ) :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun θ ↦ by
    simpa [Real.norm_eq_abs] using hC θ)

private lemma analyticQNTK_singleRx {m : ℕ} (N N_K : ℝ) (q₀ : Fin m) :
    analyticQNTK N N_K (ket fun _ : Fin m ↦ false) [singleRxBlock m q₀] [singleRxBlock m q₀]
        pauliZOp =
      2 / (N_K * N ^ 2) := by
  let : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
  rw [analyticQNTK_def]
  simp_rw [empiricalQNTK_singleRx, qnnInitMeasure_def]
  have hint : Integrable (fun θ : Fin m → ℝ ↦ (Real.sin (2 * θ q₀)) ^ 2)
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    integrable_of_continuous_abs_le _ ((Real.continuous_sin.comp (by fun_prop)).pow 2) 1 fun θ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one _)
  have hup := TauCeti.integral_integral_update_pi
    (fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) q₀ hint
  rw [integral_const_mul, ← hup]
  simp only [Function.update_self, integral_sin_sq_two_uniformMeasure, integral_const,
    probReal_univ, one_smul]
  ring

/-- Non-vacuity witness on `m = 2` qubits: a non-constant 2-qubit `R_x` QNN circuit satisfying
all hypotheses of `measureReal_abs_empiricalQNTK_sub_analyticQNTK_ge_le`. -/
theorem exists_nontrivial_qntk_concentration_witness :
    ∃ (ψ₀ : QubitSpace 2) (circuit : List (CircuitBlock 2 2))
      (obsSupp : Fin 2 → Finset (Fin 2)) (O : Fin 2 → QubitSpace 2 →ₗ[ℂ] QubitSpace 2)
      (θ₀ θ₁ : Fin 2 → ℝ),
      IsNormalizedState ψ₀ ∧ (∀ k, HasQubitSupport (obsSupp k) (O k)) ∧
      (∀ k, (O k).IsSymmetric) ∧ (∀ k ψ, ‖O k ψ‖ ≤ ‖ψ‖) ∧
      (∀ i, circuitParamCount circuit i ≤ 1) ∧
      (∀ k, (circuitPastLightCone circuit (obsSupp k)).card ≤ 1) ∧
      (∀ i, (circuitFutureLightCone circuit obsSupp i).card ≤ 1) ∧
      empiricalQNTK (Real.sqrt 2) 1 ψ₀ circuit circuit O θ₀ ≠
        empiricalQNTK (Real.sqrt 2) 1 ψ₀ circuit circuit O θ₁ ∧
      (∀ ε : ℝ, 0 ≤ ε →
        (qnnInitMeasure 2).real {θ | ε ≤ |empiricalQNTK (Real.sqrt 2) 1 ψ₀ circuit circuit O θ -
            analyticQNTK (Real.sqrt 2) 1 ψ₀ circuit circuit O|} ≤
          2 * Real.exp (-((1 / 128 : ℝ) * ε ^ 2 * 1 ^ 2 * (Real.sqrt 2) ^ 4 /
            ((1 : ℝ) * (2 : ℝ) * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 2)))) := by
  let ψ₀ : QubitSpace 2 := ket fun _ ↦ false
  let circuit : List (CircuitBlock 2 2) := [singleRxBlock 2 0]
  let obsSupp : Fin 2 → Finset (Fin 2) := fun k ↦ {k}
  let O : Fin 2 → QubitSpace 2 →ₗ[ℂ] QubitSpace 2 := pauliZOp
  let θ₀ : Fin 2 → ℝ := 0
  let θ₁ : Fin 2 → ℝ := fun _ ↦ Real.pi / 4
  have hne : empiricalQNTK (Real.sqrt 2) 1 ψ₀ circuit circuit O θ₀ ≠
      empiricalQNTK (Real.sqrt 2) 1 ψ₀ circuit circuit O θ₁ := by
    rw [empiricalQNTK_singleRx, empiricalQNTK_singleRx]
    simp [θ₀, θ₁, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sq_sqrt]
    norm_num
  refine ⟨ψ₀, circuit, obsSupp, O, θ₀, θ₁, isNormalizedState_ket _,
    fun k ↦ hasQubitSupport_pauliZOp k, fun k ↦ isSymmetric_pauliZOp k,
    fun k ψ ↦ (norm_pauliZOp k ψ).le, fun i ↦ circuitParamCount_singleRx_le 0 i,
    fun k ↦ circuitPastLightCone_singleRx_card_le 0 {k},
    fun i ↦ circuitFutureLightCone_singleRx_card_le 0 i, hne, ?_⟩
  intro ε hε
  simpa using measureReal_abs_empiricalQNTK_sub_analyticQNTK_ge_le (m := 2) (p := 2) (κ := 2)
    (L := 1) (Real.sqrt 2) 1 (isNormalizedState_ket _) circuit circuit obsSupp
    (fun k ↦ hasQubitSupport_pauliZOp k) (fun k ↦ isSymmetric_pauliZOp k)
    (fun k ψ ↦ (norm_pauliZOp k ψ).le) (M_cone := 1) (N_cone := 1)
    (fun i ↦ circuitParamCount_singleRx_le 0 i) (fun i ↦ circuitParamCount_singleRx_le 0 i)
    (fun k ↦ circuitPastLightCone_singleRx_card_le 0 {k})
    (fun k ↦ circuitPastLightCone_singleRx_card_le 0 {k})
    (fun i ↦ circuitFutureLightCone_singleRx_card_le 0 i)
    (fun i ↦ circuitFutureLightCone_singleRx_card_le 0 i) (by decide) hε

/-- **Sharpness witness for the two-sided exponential prefactor `2`**: on a single-qubit `R_x`
circuit with discrete independent parameter distribution `(δ₀ + δ_{π/4}) / 2`, all light-cone
concentration hypotheses hold with `p_act = C_use = M_cone = N_cone = N = N_K = 1` and
`P(|K̂ - K| ≥ 2) = 1`, which strictly exceeds `exp (-c * ...)` for every exponent constant
`c > 0`. -/
theorem exists_discrete_empiricalQNTK_violating_unit_exp_prefactor :
    ∃ (μ : Fin 1 → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (μ i)) (ψ₀ : QubitSpace 1)
      (circuit : List (CircuitBlock 1 1)) (obsSupp : Fin 1 → Finset (Fin 1))
      (O : Fin 1 → QubitSpace 1 →ₗ[ℂ] QubitSpace 1),
      IsNormalizedState ψ₀ ∧ (∀ k, HasQubitSupport (obsSupp k) (O k)) ∧
      (∀ k, (O k).IsSymmetric) ∧ (∀ k ψ, ‖O k ψ‖ ≤ ‖ψ‖) ∧
      (∀ i, circuitParamCount circuit i ≤ 1) ∧
      (∀ k, (circuitPastLightCone circuit (obsSupp k)).card ≤ 1) ∧
      (∀ i, (circuitFutureLightCone circuit obsSupp i).card ≤ 1) ∧
      analyticQNTKOf μ 1 1 ψ₀ circuit circuit O = 2 ∧
      (Measure.pi μ).real {θ | (2 : ℝ) ≤ |empiricalQNTK 1 1 ψ₀ circuit circuit O θ -
          analyticQNTKOf μ 1 1 ψ₀ circuit circuit O|} = 1 ∧
      (∀ c : ℝ, 0 < c →
        Real.exp (-(c * (2 : ℝ) ^ 2 * 1 ^ 2 * 1 ^ 4 /
          ((1 : ℝ) * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 2))) <
        (Measure.pi μ).real {θ | (2 : ℝ) ≤ |empiricalQNTK 1 1 ψ₀ circuit circuit O θ -
          analyticQNTKOf μ 1 1 ψ₀ circuit circuit O|}) := by
  let ν : Measure ℝ :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (Real.pi / 4))
  have hν_univ : ν Set.univ = 1 := by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.add_halves 1
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  let μ : Fin 1 → Measure ℝ := fun _ ↦ ν
  let ψ₀ : QubitSpace 1 := ket fun _ ↦ false
  let circuit : List (CircuitBlock 1 1) := [singleRxBlock 1 0]
  let obsSupp : Fin 1 → Finset (Fin 1) := fun k ↦ {k}
  let O : Fin 1 → QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := pauliZOp
  have hK_eval : ∀ θ : Fin 1 → ℝ,
      empiricalQNTK 1 1 ψ₀ circuit circuit O θ = 4 * (Real.sin (2 * θ 0)) ^ 2 := fun θ ↦ by
    rw [empiricalQNTK_singleRx]; norm_num
  have hint : Integrable (empiricalQNTK 1 1 ψ₀ circuit circuit O) (Measure.pi μ) := by
    refine integrable_of_continuous_abs_le μ ?_ 4 fun θ ↦ ?_
    · exact continuous_empiricalQNTK 1 1 ψ₀ circuit circuit fun k ↦ isSymmetric_pauliZOp k
    · rw [hK_eval, abs_of_nonneg (by positivity)]
      linarith [(sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one (2 * θ 0))]
  have han : analyticQNTKOf μ 1 1 ψ₀ circuit circuit O = 2 := by
    rw [analyticQNTKOf_def, ← TauCeti.integral_integral_update_pi μ 0 hint]
    have hinner : ∀ θ : Fin 1 → ℝ,
        (∫ t : ℝ, empiricalQNTK 1 1 ψ₀ circuit circuit O (Function.update θ 0 t) ∂ν) = 2 := by
      intro θ
      have hfn : (fun t : ℝ ↦ empiricalQNTK 1 1 ψ₀ circuit circuit O (Function.update θ 0 t)) =
          fun t ↦ 4 * (Real.sin (2 * t)) ^ 2 := by
        funext t; rw [hK_eval, Function.update_self]
      have hint_dirac : ∀ a : ℝ,
          Integrable (fun t : ℝ ↦ 4 * (Real.sin (2 * t)) ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
        fun a ↦ (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure (by simp)
      rw [hfn]
      change ∫ t : ℝ, 4 * (Real.sin (2 * t)) ^ 2
        ∂(((1 / 2 : ℝ≥0∞) • Measure.dirac 0) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (Real.pi / 4))) = 2
      rw [integral_add_measure (hint_dirac 0) (hint_dirac (Real.pi / 4)),
        integral_smul_measure, integral_smul_measure,
        MeasureTheory.integral_dirac _ 0,
        MeasureTheory.integral_dirac _ (Real.pi / 4)]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
        mul_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_pow]
      norm_num
    change (∫ θ : Fin 1 → ℝ,
        (∫ t : ℝ, empiricalQNTK 1 1 ψ₀ circuit circuit O (Function.update θ 0 t) ∂ν)
        ∂Measure.pi μ) = 2
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul]
  have hprob : (Measure.pi μ).real {θ | (2 : ℝ) ≤ |empiricalQNTK 1 1 ψ₀ circuit circuit O θ -
      analyticQNTKOf μ 1 1 ψ₀ circuit circuit O|} = 1 := by
    let S : Set (Fin 1 → ℝ) := {θ | (2 : ℝ) ≤ |empiricalQNTK 1 1 ψ₀ circuit circuit O θ -
      analyticQNTKOf μ 1 1 ψ₀ circuit circuit O|}
    let box : Set (Fin 1 → ℝ) := Set.univ.pi fun _ : Fin 1 ↦ ({0, Real.pi / 4} : Set ℝ)
    have hsub : box ⊆ S := by
      intro θ hθ
      have h0 : θ 0 ∈ ({0, Real.pi / 4} : Set ℝ) := hθ 0 (Set.mem_univ 0)
      change 2 ≤ |empiricalQNTK 1 1 ψ₀ circuit circuit O θ -
        analyticQNTKOf μ 1 1 ψ₀ circuit circuit O|
      rw [han, hK_eval]
      rcases h0 with h00 | h0p
      · rw [h00]; norm_num
      · rw [h0p, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
        norm_num
    have hbox_meas : (Measure.pi μ) box = 1 := by
      rw [Measure.pi_pi]
      have hset0 : ν ({0, Real.pi / 4} : Set ℝ) = 1 := by
        simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem (by simp : (0 : ℝ) ∈ ({0, Real.pi / 4} : Set ℝ)),
          Measure.dirac_apply_of_mem (by simp : (Real.pi / 4 : ℝ) ∈ ({0, Real.pi / 4} : Set ℝ)),
          mul_one]
        exact ENNReal.add_halves 1
      simp [μ, hset0]
    have hge1 : 1 ≤ (Measure.pi μ).real S := by
      calc (1 : ℝ) = ((Measure.pi μ) box).toReal := by rw [hbox_meas, ENNReal.toReal_one]
        _ = (Measure.pi μ).real box := rfl
        _ ≤ (Measure.pi μ).real S := measureReal_mono hsub
    exact le_antisymm measureReal_le_one hge1
  refine ⟨μ, fun _ ↦ hν_prob, ψ₀, circuit, obsSupp, O, isNormalizedState_ket _,
    fun k ↦ hasQubitSupport_pauliZOp k, fun k ↦ isSymmetric_pauliZOp k,
    fun k ψ ↦ (norm_pauliZOp k ψ).le, fun i ↦ circuitParamCount_singleRx_le 0 i,
    fun k ↦ circuitPastLightCone_singleRx_card_le 0 {k},
    fun i ↦ circuitFutureLightCone_singleRx_card_le 0 i, han, hprob, fun c hc ↦ ?_⟩
  rw [hprob, Real.exp_lt_one_iff]
  have hval : c * (2 : ℝ) ^ 2 * 1 ^ 2 * 1 ^ 4 /
      ((1 : ℝ) * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 2) = 4 * c := by ring
  rw [hval]; linarith

/-- **Sharpness witness for the uniform normalization lower bound `0 < c_K ≤ |N_K m|`**:
choosing `N m = m` and vanishing kernel normalization `N_K m = 1 / m^2` on an `m`-qubit
`R_x` circuit with one active parameter satisfies `(L * m * |M|^4 * |N|^2) / N^4 → 0`, yet
`P(|K̂_m - K_m| ≥ 1) ≥ 1 / 16` for all `m ≥ 1`, so `empiricalQNTK` fails to converge in probability
to `analyticQNTK`. -/
theorem exists_unbounded_empiricalQNTK_failing_convergence_of_inv_norm :
    ∃ (N N_K : ℕ → ℝ) (ψ₀ : ∀ m, QubitSpace m)
      (circuit : ∀ m, List (CircuitBlock m m)) (obsSupp : ∀ m, Fin m → Finset (Fin m))
      (O : ∀ m, Fin m → QubitSpace m →ₗ[ℂ] QubitSpace m),
      (∀ m, IsNormalizedState (ψ₀ m)) ∧
      (∀ m k, HasQubitSupport (obsSupp m k) (O m k)) ∧
      (∀ m k, (O m k).IsSymmetric) ∧
      (∀ m k ψ, ‖O m k ψ‖ ≤ ‖ψ‖) ∧
      (∀ m i, circuitParamCount (circuit m) i ≤ 1) ∧
      (∀ m k, (circuitPastLightCone (circuit m) (obsSupp m k)).card ≤ 1) ∧
      (∀ m i, (circuitFutureLightCone (circuit m) (obsSupp m) i).card ≤ 1) ∧
      Tendsto (fun m : ℕ ↦ ((1 : ℝ) * (m : ℝ) * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 2) / (N m) ^ 4)
        atTop (𝓝 0) ∧
      Tendsto N_K atTop (𝓝 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        (1 / 16 : ℝ) ≤ (qnnInitMeasure m).real {θ | (1 : ℝ) ≤
          |empiricalQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m) θ -
            analyticQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m)|}) ∧
      ¬ Tendsto (fun m : ℕ ↦ (qnnInitMeasure m).real {θ | (1 : ℝ) ≤
          |empiricalQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m) θ -
            analyticQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m)|})
        atTop (𝓝 0) := by
  let N : ℕ → ℝ := fun m ↦ (m : ℝ)
  let N_K : ℕ → ℝ := fun m ↦ (m : ℝ)⁻¹ ^ 2
  let ψ₀ : ∀ m, QubitSpace m := fun m ↦ ket fun _ ↦ false
  let circuit : ∀ m, List (CircuitBlock m m) := fun m ↦
    if hm : 0 < m then [singleRxBlock m ⟨0, hm⟩] else []
  let obsSupp : ∀ m, Fin m → Finset (Fin m) := fun _ k ↦ {k}
  let O : ∀ m, Fin m → QubitSpace m →ₗ[ℂ] QubitSpace m := fun _ ↦ pauliZOp
  have hcnt : ∀ m i, circuitParamCount (circuit m) i ≤ 1 := fun m i ↦ by
    dsimp only [circuit]; split_ifs with hm
    · exact circuitParamCount_singleRx_le ⟨0, hm⟩ i
    · simp
  have hN : ∀ m k, (circuitPastLightCone (circuit m) (obsSupp m k)).card ≤ 1 := fun m k ↦ by
    dsimp only [circuit]; split_ifs with hm
    · exact circuitPastLightCone_singleRx_card_le ⟨0, hm⟩ {k}
    · exact Fin.elim0 ((by omega : m = 0) ▸ k)
  have hM : ∀ m i, (circuitFutureLightCone (circuit m) (obsSupp m) i).card ≤ 1 := fun m i ↦ by
    dsimp only [circuit]; split_ifs with hm
    · exact circuitFutureLightCone_singleRx_card_le ⟨0, hm⟩ i
    · exact Fin.elim0 ((by omega : m = 0) ▸ i)
  have hscaling : Tendsto (fun m : ℕ ↦
      ((1 : ℝ) * (m : ℝ) * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 2) / (N m) ^ 4) atTop (𝓝 0) := by
    have hev : (fun m : ℕ ↦ ((1 : ℝ) * (m : ℝ) * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 2) / (N m) ^ 4)
        =ᶠ[atTop] fun m : ℕ ↦ ((m : ℝ) ^ 3)⁻¹ := by
      refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      dsimp only [N]; field_simp [hmpos.ne']
    exact ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))).comp
      tendsto_natCast_atTop_atTop).congr' hev.symm
  have hNK_zero : Tendsto N_K atTop (𝓝 0) := by
    dsimp only [N_K]
    simpa only [zero_pow (by decide : 2 ≠ 0), Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
  have hprob : ∀ m : ℕ, 1 ≤ m →
      (1 / 16 : ℝ) ≤ (qnnInitMeasure m).real {θ | (1 : ℝ) ≤ |empiricalQNTK (N m) (N_K m) (ψ₀ m)
        (circuit m) (circuit m) (O m) θ -
        analyticQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m)|} := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let q₀ : Fin m := ⟨0, hm⟩
    have hc_eq : circuit m = [singleRxBlock m q₀] := by
      dsimp only [circuit]; split_ifs with h
      · rfl
      · exact absurd hm h
    have hden : N_K m * (N m) ^ 2 = 1 := by
      dsimp only [N_K, N]; rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hm_pos.ne')]
    have hK_eval : ∀ θ : Fin m → ℝ,
        empiricalQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m) θ =
          4 * (Real.sin (2 * θ q₀)) ^ 2 := fun θ ↦ by
      rw [hc_eq]
      change empiricalQNTK (N m) (N_K m) (ket fun _ ↦ false) [singleRxBlock m q₀]
        [singleRxBlock m q₀] pauliZOp θ = _
      rw [empiricalQNTK_singleRx, hden, div_one]
    have han : analyticQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m) = 2 := by
      rw [hc_eq]
      change analyticQNTK (N m) (N_K m) (ket fun _ ↦ false) [singleRxBlock m q₀]
        [singleRxBlock m q₀] pauliZOp = 2
      rw [analyticQNTK_singleRx, hden, div_one]
    let box : Set (Fin m → ℝ) :=
      Set.univ.pi fun i ↦ if i = q₀ then Set.Ioc 0 (Real.pi / 12) else Set.Ioc 0 Real.pi
    have hsub : box ⊆ {θ | (1 : ℝ) ≤ |empiricalQNTK (N m) (N_K m) (ψ₀ m) (circuit m)
        (circuit m) (O m) θ -
        analyticQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m)|} := by
      intro θ hθ
      have hq : θ q₀ ∈ Set.Ioc 0 (Real.pi / 12) := by
        simpa [box] using hθ q₀ (Set.mem_univ q₀)
      have h4le : 4 * θ q₀ ≤ Real.pi / 3 := by linarith [hq.2]
      have hcos_ge : 1 / 2 ≤ Real.cos (4 * θ q₀) := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [hq.1], by linarith [Real.pi_pos, h4le]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h4le
      have hdiff : empiricalQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m) θ -
          analyticQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m) =
          -2 * Real.cos (4 * θ q₀) := by
        rw [hK_eval, han]
        have hc := Real.cos_two_mul (2 * θ q₀)
        rw [show 2 * (2 * θ q₀) = 4 * θ q₀ by ring] at hc
        have hs := Real.sin_sq_add_cos_sq (2 * θ q₀)
        linarith
      change (1 : ℝ) ≤ |empiricalQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m) θ -
        analyticQNTK (N m) (N_K m) (ψ₀ m) (circuit m) (circuit m) (O m)|
      rw [hdiff, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg (by linarith)]
      linarith
    have hbox_meas : (qnnInitMeasure m) box = ENNReal.ofReal (1 / 12 : ℝ) := by
      rw [qnnInitMeasure_def, Measure.pi_pi]
      have hfull : TauCeti.Probability.uniformMeasure 0 Real.pi (Set.Ioc 0 Real.pi) = 1 := by
        rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc,
          sub_zero, ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top]
      have hsub_meas :
          TauCeti.Probability.uniformMeasure 0 Real.pi (Set.Ioc 0 (Real.pi / 12)) =
            ENNReal.ofReal (1 / 12 : ℝ) := by
        have hinter : Set.Ioc 0 (Real.pi / 12) ∩ Set.Ioc 0 Real.pi = Set.Ioc 0 (Real.pi / 12) :=
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (by linarith [Real.pi_pos]))
        rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
        simp only [sub_zero]
        rw [← ENNReal.ofReal_inv_of_pos Real.pi_pos, ← ENNReal.ofReal_mul (by positivity),
          show Real.pi⁻¹ * (Real.pi / 12) = 1 / 12 by field_simp [Real.pi_pos.ne']]
      rw [Finset.prod_eq_single q₀]
      · simp [hsub_meas]
      · intro i _ hiq; simp [hiq, hfull]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hbox_real : (1 / 16 : ℝ) ≤ (qnnInitMeasure m).real box := by
      rw [Measure.real, hbox_meas, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    exact hbox_real.trans (measureReal_mono hsub)
  refine ⟨N, N_K, ψ₀, circuit, obsSupp, O, fun _ ↦ isNormalizedState_ket _,
    fun _ k ↦ hasQubitSupport_pauliZOp k, fun _ k ↦ isSymmetric_pauliZOp k,
    fun _ k ψ ↦ (norm_pauliZOp k ψ).le, hcnt, hN, hM, hscaling, hNK_zero, hprob, fun htend ↦ ?_⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend (1 / 16 : ℝ) (by norm_num)
  have h1 := hM (max M 1) (le_max_left M 1)
  have h2 := hprob (max M 1) (le_max_right M 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
  linarith

end Witnesses

end QuantumInformation

end
