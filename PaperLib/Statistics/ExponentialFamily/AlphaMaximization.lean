module

public import PaperLib.Statistics.ExponentialFamily.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Canonical Exponential Families on Finite-Dimensional Inner Product Spaces

Coordinate-free theory of canonical exponential families on a finite-dimensional real inner
product space $E$, bridging to `PaperLib.Statistics.ExponentialFamily.Basic` through the
standard orthonormal basis `stdOrthonormalBasis ℝ E`. All theorems are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Core definitions: `ProbabilityTheory.euclidExpIntegrand`,
  `ProbabilityTheory.euclidPartitionFn`, `ProbabilityTheory.euclidLogPartition`,
  `ProbabilityTheory.euclidNatDomain`, `ProbabilityTheory.euclidExpPDF`,
  `ProbabilityTheory.euclidExpMean`, `ProbabilityTheory.euclidExpCovOp`,
  `ProbabilityTheory.IsNonDegenerateExpFamily`.
- Analytic properties: `ProbabilityTheory.convex_euclidNatDomain`,
  `ProbabilityTheory.convex_interior_euclidNatDomain`, `ProbabilityTheory.euclidExpPDF_pos`,
  `ProbabilityTheory.integrable_euclidExpPDF`, `ProbabilityTheory.integral_euclidExpPDF_eq_one`,
  `ProbabilityTheory.hasGradientAt_euclidLogPartition`,
  `ProbabilityTheory.hasFDerivAt_euclidExpMean`, `ProbabilityTheory.continuousOn_euclidExpMean`,
  `ProbabilityTheory.continuousOn_euclidExpCovOp`,
  `ProbabilityTheory.strictConvexOn_euclidLogPartition`,
  `ProbabilityTheory.injOn_euclidExpMean`, `ProbabilityTheory.inner_sub_euclidExpMean_pos`.
- Bregman and log-ratio inequalities: `ProbabilityTheory.euclidExpPDF_log_ratio_ge`,
  `ProbabilityTheory.euclidExpPDF_log_ratio_gt`,
  `ProbabilityTheory.euclidExpPDF_log_ratio_eq_iff`,
  `ProbabilityTheory.euclidExpPDF_kl_ge_inner`.
- Regularized log-ratio maximization: `ProbabilityTheory.euclidRegLogRatioObj`,
  `ProbabilityTheory.isMaxOn_euclidRegLogRatioObj_iff`,
  `ProbabilityTheory.exists_isMaxOn_euclidRegLogRatioObj_iff`,
  `ProbabilityTheory.existsUnique_isMaxOn_euclidRegLogRatioObj`.
- Negative log-ratio gradient and smoothness: `ProbabilityTheory.euclidNegLogRatioObj`,
  `ProbabilityTheory.hasGradientAt_euclidNegLogRatioObj`,
  `ProbabilityTheory.norm_sub_euclidExpMean_le`,
  `ProbabilityTheory.norm_sub_grad_euclidNegLogRatioObj_le`.
- Non-vacuity witness: `ProbabilityTheory.euclidNatDomain_gaussianLoc`,
  `ProbabilityTheory.euclidExpMean_gaussianLoc`,
  `ProbabilityTheory.isNonDegenerateExpFamily_gaussianLoc`,
  `ProbabilityTheory.isMaxOn_euclidRegLogRatioObj_gaussianLoc`.
-/

public section

open MeasureTheory Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Core definitions -/

section CoreDefinitions

variable {Y : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unnormalized canonical exponential-family integrand `h y * Real.exp ⟪ζ, S y⟫` on a real
inner product space. -/
noncomputable def euclidExpIntegrand (h : Y → ℝ) (S : Y → E) (ζ : E) (y : Y) : ℝ :=
  h y * Real.exp ⟪ζ, S y⟫

lemma euclidExpIntegrand_def (h : Y → ℝ) (S : Y → E) (ζ : E) :
    euclidExpIntegrand h S ζ = fun y ↦ h y * Real.exp ⟪ζ, S y⟫ := by rfl

@[simp, grind =] lemma euclidExpIntegrand_apply (h : Y → ℝ) (S : Y → E) (ζ : E) (y : Y) :
    euclidExpIntegrand h S ζ y = h y * Real.exp ⟪ζ, S y⟫ := by rfl

variable [MeasurableSpace Y]

/-- Partition function `Z(ζ) = ∫ y, euclidExpIntegrand h S ζ y ∂ν`. -/
noncomputable def euclidPartitionFn (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) : ℝ :=
  ∫ y, euclidExpIntegrand h S ζ y ∂ν

lemma euclidPartitionFn_def (ν : Measure Y) (h : Y → ℝ) (S : Y → E) :
    euclidPartitionFn ν h S = fun ζ ↦ ∫ y, euclidExpIntegrand h S ζ y ∂ν := by rfl

lemma euclidPartitionFn_apply (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) :
    euclidPartitionFn ν h S ζ = ∫ y, euclidExpIntegrand h S ζ y ∂ν := by rfl

/-- Log-partition (cumulant generating) function `A(ζ) = Real.log (euclidPartitionFn ν h S ζ)`. -/
noncomputable def euclidLogPartition (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) : ℝ :=
  Real.log (euclidPartitionFn ν h S ζ)

lemma euclidLogPartition_def (ν : Measure Y) (h : Y → ℝ) (S : Y → E) :
    euclidLogPartition ν h S = fun ζ ↦ Real.log (euclidPartitionFn ν h S ζ) := by rfl

lemma euclidLogPartition_apply (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) :
    euclidLogPartition ν h S ζ = Real.log (euclidPartitionFn ν h S ζ) := by rfl

/-- Natural parameter domain `{ζ | Integrable (euclidExpIntegrand h S ζ) ν ∧
0 < euclidPartitionFn ν h S ζ}`. -/
def euclidNatDomain (ν : Measure Y) (h : Y → ℝ) (S : Y → E) : Set E :=
  {ζ | Integrable (euclidExpIntegrand h S ζ) ν ∧ 0 < euclidPartitionFn ν h S ζ}

lemma euclidNatDomain_def (ν : Measure Y) (h : Y → ℝ) (S : Y → E) :
    euclidNatDomain ν h S =
      {ζ | Integrable (euclidExpIntegrand h S ζ) ν ∧ 0 < euclidPartitionFn ν h S ζ} := by rfl

@[simp, grind =] lemma mem_euclidNatDomain_iff (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) :
    ζ ∈ euclidNatDomain ν h S ↔
      Integrable (euclidExpIntegrand h S ζ) ν ∧ 0 < euclidPartitionFn ν h S ζ := by exact Iff.rfl

/-- Normalized exponential-family density `h y * Real.exp (⟪ζ, S y⟫ - A(ζ))` with respect to
`ν`. -/
noncomputable def euclidExpPDF (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) (y : Y) : ℝ :=
  h y * Real.exp (⟪ζ, S y⟫ - euclidLogPartition ν h S ζ)

lemma euclidExpPDF_def (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) :
    euclidExpPDF ν h S ζ =
      fun y ↦ h y * Real.exp (⟪ζ, S y⟫ - euclidLogPartition ν h S ζ) := by rfl

@[simp, grind =] lemma euclidExpPDF_apply (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E)
    (y : Y) :
    euclidExpPDF ν h S ζ y = h y * Real.exp (⟪ζ, S y⟫ - euclidLogPartition ν h S ζ) := by rfl

/-- Mean parameter `μ(ζ) = ∫ y, euclidExpPDF ν h S ζ y • S y ∂ν` in `E`. -/
noncomputable def euclidExpMean (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) : E :=
  ∫ y, euclidExpPDF ν h S ζ y • S y ∂ν

lemma euclidExpMean_def (ν : Measure Y) (h : Y → ℝ) (S : Y → E) :
    euclidExpMean ν h S = fun ζ ↦ ∫ y, euclidExpPDF ν h S ζ y • S y ∂ν := by rfl

lemma euclidExpMean_apply (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) :
    euclidExpMean ν h S ζ = ∫ y, euclidExpPDF ν h S ζ y • S y ∂ν := by rfl

/-- Covariance operator `Σ(ζ) : E →L[ℝ] E` of the sufficient statistic `S` under the
exponential-family density at `ζ`, represented via the standard orthonormal basis of `E`. -/
noncomputable def euclidExpCovOp [FiniteDimensional ℝ E] (ν : Measure Y) (h : Y → ℝ)
    (S : Y → E) (ζ : E) : E →L[ℝ] E :=
  let b := stdOrthonormalBasis ℝ E
  ∑ i, ∑ j,
    (∫ y, euclidExpPDF ν h S ζ y *
      ⟪b i, S y - euclidExpMean ν h S ζ⟫ *
      ⟪b j, S y - euclidExpMean ν h S ζ⟫ ∂ν) •
    (innerSL ℝ (b j)).smulRight (b i)

lemma euclidExpCovOp_def [FiniteDimensional ℝ E] (ν : Measure Y) (h : Y → ℝ) (S : Y → E) :
    euclidExpCovOp ν h S = fun ζ ↦
      let b := stdOrthonormalBasis ℝ E
      ∑ i, ∑ j,
        (∫ y, euclidExpPDF ν h S ζ y *
          ⟪b i, S y - euclidExpMean ν h S ζ⟫ *
          ⟪b j, S y - euclidExpMean ν h S ζ⟫ ∂ν) •
        (innerSL ℝ (b j)).smulRight (b i) := by rfl

lemma euclidExpCovOp_apply [FiniteDimensional ℝ E] (ν : Measure Y) (h : Y → ℝ) (S : Y → E)
    (ζ u : E) :
    euclidExpCovOp ν h S ζ u =
      let b := stdOrthonormalBasis ℝ E
      ∑ i, ∑ j,
        ((∫ y, euclidExpPDF ν h S ζ y *
          ⟪b i, S y - euclidExpMean ν h S ζ⟫ *
          ⟪b j, S y - euclidExpMean ν h S ζ⟫ ∂ν) * ⟪b j, u⟫) • b i := by
  rw [euclidExpCovOp_def]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul]

/-- Non-degeneracy (minimality and full support) of a canonical exponential family: `ν` is
σ-finite, `h` is measurable and everywhere strictly positive, `S` is measurable, and `S` is not
`ν`-almost everywhere contained in any proper affine hyperplane of `E`. -/
def IsNonDegenerateExpFamily [MeasurableSpace E] (ν : Measure Y) (h : Y → ℝ) (S : Y → E) :
    Prop :=
  SigmaFinite ν ∧ Measurable h ∧ (∀ y, 0 < h y) ∧ Measurable S ∧
    ∀ (u : E) (c : ℝ), (∀ᵐ y ∂ν, ⟪u, S y⟫ = c) → u = 0

lemma isNonDegenerateExpFamily_def [MeasurableSpace E] (ν : Measure Y) (h : Y → ℝ) (S : Y → E) :
    IsNonDegenerateExpFamily ν h S =
      (SigmaFinite ν ∧ Measurable h ∧ (∀ y, 0 < h y) ∧ Measurable S ∧
        ∀ (u : E) (c : ℝ), (∀ᵐ y ∂ν, ⟪u, S y⟫ = c) → u = 0) := by rfl

@[simp, grind =] lemma isNonDegenerateExpFamily_iff [MeasurableSpace E] (ν : Measure Y)
    (h : Y → ℝ) (S : Y → E) :
    IsNonDegenerateExpFamily ν h S ↔
      SigmaFinite ν ∧ Measurable h ∧ (∀ y, 0 < h y) ∧ Measurable S ∧
        ∀ (u : E) (c : ℝ), (∀ᵐ y ∂ν, ⟪u, S y⟫ = c) → u = 0 := by exact Iff.rfl

/-- Regularized log-ratio objective
`∫ y, (φ y + b * euclidExpPDF ν h S ζ₀ y) * Real.log (p(ζ, y) / p(ζ₀, y)) ∂ν`. -/
noncomputable def euclidRegLogRatioObj (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (φ : Y → ℝ)
    (b : ℝ) (ζ₀ ζ : E) : ℝ :=
  ∫ y, (φ y + b * euclidExpPDF ν h S ζ₀ y) *
    Real.log (euclidExpPDF ν h S ζ y / euclidExpPDF ν h S ζ₀ y) ∂ν

lemma euclidRegLogRatioObj_def (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (φ : Y → ℝ) (b : ℝ)
    (ζ₀ : E) :
    euclidRegLogRatioObj ν h S φ b ζ₀ = fun ζ ↦
      ∫ y, (φ y + b * euclidExpPDF ν h S ζ₀ y) *
        Real.log (euclidExpPDF ν h S ζ y / euclidExpPDF ν h S ζ₀ y) ∂ν := by rfl

@[simp, grind =] lemma euclidRegLogRatioObj_apply (ν : Measure Y) (h : Y → ℝ) (S : Y → E)
    (φ : Y → ℝ) (b : ℝ) (ζ₀ ζ : E) :
    euclidRegLogRatioObj ν h S φ b ζ₀ ζ =
      ∫ y, (φ y + b * euclidExpPDF ν h S ζ₀ y) *
        Real.log (euclidExpPDF ν h S ζ y / euclidExpPDF ν h S ζ₀ y) ∂ν := by rfl

/-- Negative log-ratio surrogate
`-∫ y, φ y * Real.log (euclidExpPDF ν h S ζ y / euclidExpPDF ν h S ζ₀ y) ∂ν`. -/
noncomputable def euclidNegLogRatioObj (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (φ : Y → ℝ)
    (ζ₀ ζ : E) : ℝ :=
  -∫ y, φ y * Real.log (euclidExpPDF ν h S ζ y / euclidExpPDF ν h S ζ₀ y) ∂ν

lemma euclidNegLogRatioObj_def (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (φ : Y → ℝ) (ζ₀ : E) :
    euclidNegLogRatioObj ν h S φ ζ₀ = fun ζ ↦
      -∫ y, φ y * Real.log (euclidExpPDF ν h S ζ y / euclidExpPDF ν h S ζ₀ y) ∂ν := by rfl

@[simp, grind =] lemma euclidNegLogRatioObj_apply (ν : Measure Y) (h : Y → ℝ) (S : Y → E)
    (φ : Y → ℝ) (ζ₀ ζ : E) :
    euclidNegLogRatioObj ν h S φ ζ₀ ζ =
      -∫ y, φ y * Real.log (euclidExpPDF ν h S ζ y / euclidExpPDF ν h S ζ₀ y) ∂ν := by rfl

end CoreDefinitions

/-! ### Orthonormal-basis coordinate bridge -/

section CoordBridge

private lemma integrable_finsetSum {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} (s : Finset ι) {f : ι → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure α} (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma continuousAt_finsetSum {ι X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    [AddCommMonoid F] [ContinuousAdd F] (s : Finset ι) {f : ι → X → F} {x : X}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def coordEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ)

variable {Y : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private lemma coordEquiv_apply (ζ : E) (j : Fin (Module.finrank ℝ E)) :
    coordEquiv E ζ j = ⟪stdOrthonormalBasis ℝ E j, ζ⟫ := by
  simp [coordEquiv, OrthonormalBasis.repr_apply_apply]

private lemma sum_coordEquiv_mul (ζ v : E) :
    ∑ j : Fin (Module.finrank ℝ E), coordEquiv E ζ j * coordEquiv E v j = ⟪ζ, v⟫ := by
  have h := (stdOrthonormalBasis ℝ E).sum_inner_mul_inner ζ v
  simp only [coordEquiv_apply]
  simpa only [real_inner_comm ζ] using h

private lemma coordEquiv_symm_eq_sum (x : Fin (Module.finrank ℝ E) → ℝ) :
    (coordEquiv E).symm x = ∑ j : Fin (Module.finrank ℝ E), x j • stdOrthonormalBasis ℝ E j := by
  have h := ((stdOrthonormalBasis ℝ E).sum_repr' ((coordEquiv E).symm x)).symm
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hj : ⟪stdOrthonormalBasis ℝ E j, (coordEquiv E).symm x⟫ = x j := by
    rw [← coordEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hj]

private noncomputable def coordStat (S : Y → E) : Y → Fin (Module.finrank ℝ E) → ℝ :=
  fun y ↦ coordEquiv E (S y)

private lemma euclidExpIntegrand_eq_coord (h : Y → ℝ) (S : Y → E) (ζ : E) (y : Y) :
    euclidExpIntegrand h S ζ y = expFamilyIntegrand h (coordStat S) (coordEquiv E ζ) y := by
  rw [euclidExpIntegrand_apply, expFamilyIntegrand_apply, coordStat, sum_coordEquiv_mul]

variable [MeasurableSpace Y]

private lemma measurable_coordStat [MeasurableSpace E] [BorelSpace E] {S : Y → E}
    (hS : Measurable S) : Measurable (coordStat S) :=
  (coordEquiv E).continuous.measurable.comp hS

private lemma euclidPartitionFn_eq_coord (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) :
    euclidPartitionFn ν h S ζ = partitionFn ν h (coordStat S) (coordEquiv E ζ) := by
  rw [euclidPartitionFn_apply, partitionFn_apply]
  exact integral_congr_ae (ae_of_all _ fun y ↦ euclidExpIntegrand_eq_coord h S ζ y)

private lemma euclidLogPartition_eq_coord (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) :
    euclidLogPartition ν h S ζ = logPartition ν h (coordStat S) (coordEquiv E ζ) := by
  rw [euclidLogPartition_apply, logPartition_apply, euclidPartitionFn_eq_coord]

private lemma euclidNatDomain_eq_preimage (ν : Measure Y) (h : Y → ℝ) (S : Y → E) :
    euclidNatDomain ν h S = coordEquiv E ⁻¹' naturalParamDomain ν h (coordStat S) := by
  ext ζ
  simp only [mem_euclidNatDomain_iff, mem_preimage, mem_naturalParamDomain_iff,
    euclidPartitionFn_eq_coord]
  rw [show euclidExpIntegrand h S ζ = expFamilyIntegrand h (coordStat S) (coordEquiv E ζ)
    from funext (euclidExpIntegrand_eq_coord h S ζ)]

private lemma interior_euclidNatDomain_eq_preimage (ν : Measure Y) (h : Y → ℝ) (S : Y → E) :
    interior (euclidNatDomain ν h S) =
      coordEquiv E ⁻¹' interior (naturalParamDomain ν h (coordStat S)) := by
  rw [euclidNatDomain_eq_preimage]
  exact ((coordEquiv E).toHomeomorph.preimage_interior _).symm

private lemma euclidExpPDF_eq_coord (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) (y : Y) :
    euclidExpPDF ν h S ζ y = expFamilyPDFReal ν h (coordStat S) (coordEquiv E ζ) y := by
  rw [euclidExpPDF_apply, expFamilyPDFReal_apply, coordStat, sum_coordEquiv_mul,
    euclidLogPartition_eq_coord]

private lemma isMinimalExpFamily_of_isNonDegenerate [MeasurableSpace E] [BorelSpace E]
    {ν : Measure Y} {h : Y → ℝ} {S : Y → E} (hnd : IsNonDegenerateExpFamily ν h S)
    (Ω : Set (Fin (Module.finrank ℝ E) → ℝ)) :
    IsMinimalExpFamily ν h (coordStat S) Ω := by
  obtain ⟨_, hh_meas, hh_pos, hS, h_nondeg⟩ := hnd
  rw [isMinimalExpFamily_iff]
  intro η _ v ⟨c, hc⟩
  rw [expFamilyMeasure_def] at hc
  have hpdf_meas : Measurable fun y ↦
      ENNReal.ofReal (expFamilyPDFReal ν h (coordStat S) η y) :=
    (measurable_expFamilyPDFReal ν hh_meas (measurable_coordStat hS) η).ennreal_ofReal
  rw [ae_withDensity_iff hpdf_meas] at hc
  have h_ae : ∀ᵐ y ∂ν, ⟪(coordEquiv E).symm v, S y⟫ = c := by
    filter_upwards [hc] with y hy
    have hpos : 0 < expFamilyPDFReal ν h (coordStat S) η y := by
      rw [expFamilyPDFReal_apply]; exact mul_pos (hh_pos y) (Real.exp_pos _)
    have hsum := hy (ENNReal.ofReal_pos.mpr hpos).ne'
    rw [← sum_coordEquiv_mul, ContinuousLinearEquiv.apply_symm_apply]
    exact hsum
  have hu0 : (coordEquiv E).symm v = 0 := h_nondeg _ c h_ae
  calc v = coordEquiv E ((coordEquiv E).symm v) := ((coordEquiv E).apply_symm_apply v).symm
    _ = 0 := by rw [hu0, map_zero]

private lemma integrable_euclidExpPDF_smul_stat_aux [MeasurableSpace E] [BorelSpace E]
    {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) {ζ : E} (hζ : ζ ∈ interior (euclidNatDomain ν h S)) :
    Integrable (fun y ↦ euclidExpPDF ν h S ζ y • S y) ν := by
  rw [interior_euclidNatDomain_eq_preimage] at hζ
  have h_coord : ∀ j : Fin (Module.finrank ℝ E),
      Integrable (fun y ↦ euclidExpPDF ν h S ζ y * coordStat S y j) ν := by
    intro j
    have hint := integrable_coord_expFamilyMeasure hh_meas hh_nn (measurable_coordStat hS)
      isOpen_interior interior_subset hζ j
    rw [integrable_expFamilyMeasure_iff hh_meas hh_nn (measurable_coordStat hS)] at hint
    exact hint.congr (ae_of_all _ fun y ↦ by dsimp only; rw [euclidExpPDF_eq_coord])
  have h_sum : Integrable
      (fun y ↦ ∑ j : Fin (Module.finrank ℝ E),
        (euclidExpPDF ν h S ζ y * coordStat S y j) • stdOrthonormalBasis ℝ E j) ν :=
    integrable_finsetSum Finset.univ fun j _ ↦ (h_coord j).smul_const _
  refine h_sum.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hS_eq : S y = ∑ j : Fin (Module.finrank ℝ E),
      coordStat S y j • stdOrthonormalBasis ℝ E j := by
    simpa only [coordStat, ContinuousLinearEquiv.symm_apply_apply] using
      coordEquiv_symm_eq_sum (coordStat S y)
  conv_rhs => rw [hS_eq, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]

private lemma coord_euclidExpMean_eq [MeasurableSpace E] [BorelSpace E]
    {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) {ζ : E} (hζ : ζ ∈ interior (euclidNatDomain ν h S)) :
    coordEquiv E (euclidExpMean ν h S ζ) =
      expFamilyMeanParam ν h (coordStat S) (coordEquiv E ζ) := by
  have hint := integrable_euclidExpPDF_smul_stat_aux hh_meas hh_nn hS hζ
  ext j
  rw [euclidExpMean_apply]
  let p : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (Module.finrank ℝ E) ↦ ℝ) j).comp (coordEquiv E).toContinuousLinearMap
  change p (∫ y, euclidExpPDF ν h S ζ y • S y ∂ν) = _
  rw [← p.integral_comp_comm hint, expFamilyMeanParam_apply,
    integral_expFamilyMeasure_eq hh_meas hh_nn (measurable_coordStat hS)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [p, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.proj_apply, map_smul, smul_eq_mul, euclidExpPDF_eq_coord, coordStat]

private lemma euclidExpMean_eq_coord [MeasurableSpace E] [BorelSpace E]
    {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) {ζ : E} (hζ : ζ ∈ interior (euclidNatDomain ν h S)) :
    euclidExpMean ν h S ζ =
      (coordEquiv E).symm (expFamilyMeanParam ν h (coordStat S) (coordEquiv E ζ)) := by
  rw [← coord_euclidExpMean_eq hh_meas hh_nn hS hζ, ContinuousLinearEquiv.symm_apply_apply]

private lemma covEntry_eq_expFamilyCovMatrix [MeasurableSpace E] [BorelSpace E]
    {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) {ζ : E} (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (i j : Fin (Module.finrank ℝ E)) :
    (∫ y, euclidExpPDF ν h S ζ y *
      ⟪stdOrthonormalBasis ℝ E i, S y - euclidExpMean ν h S ζ⟫ *
      ⟪stdOrthonormalBasis ℝ E j, S y - euclidExpMean ν h S ζ⟫ ∂ν) =
      expFamilyCovMatrix ν h (coordStat S) (coordEquiv E ζ) i j := by
  rw [expFamilyCovMatrix_apply,
    integral_expFamilyMeasure_eq hh_meas hh_nn (measurable_coordStat hS)]
  have hmean := coord_euclidExpMean_eq hh_meas hh_nn hS hζ
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [euclidExpPDF_eq_coord, inner_sub_right, inner_sub_right, ← coordEquiv_apply,
    ← coordEquiv_apply, ← coordEquiv_apply, ← coordEquiv_apply, hmean, coordStat]
  ring

private lemma integrable_centered_coord_mul [MeasurableSpace E] [BorelSpace E]
    {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) {ζ : E} (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (i j : Fin (Module.finrank ℝ E)) :
    Integrable (fun y ↦ euclidExpPDF ν h S ζ y *
      ⟪stdOrthonormalBasis ℝ E i, S y - euclidExpMean ν h S ζ⟫ *
      ⟪stdOrthonormalBasis ℝ E j, S y - euclidExpMean ν h S ζ⟫) ν := by
  have hζ_c : coordEquiv E ζ ∈ interior (naturalParamDomain ν h (coordStat S)) := by
    rwa [interior_euclidNatDomain_eq_preimage] at hζ
  have hmean := coord_euclidExpMean_eq hh_meas hh_nn hS hζ
  have h1 := integrable_coord_mul_coord_expFamilyMeasure hh_meas hh_nn (measurable_coordStat hS)
    isOpen_interior interior_subset hζ_c i j
  have h2 := integrable_coord_expFamilyMeasure hh_meas hh_nn (measurable_coordStat hS)
    isOpen_interior interior_subset hζ_c i
  have h3 := integrable_coord_expFamilyMeasure hh_meas hh_nn (measurable_coordStat hS)
    isOpen_interior interior_subset hζ_c j
  have hprob := isProbabilityMeasure_expFamilyMeasure hh_nn (interior_subset hζ_c)
  have hc : Integrable (fun _ : Y ↦ (1 : ℝ))
      (expFamilyMeasure ν h (coordStat S) (coordEquiv E ζ)) := integrable_const 1
  have hcomb1 := h1.sub (h2.mul_const (expFamilyMeanParam ν h (coordStat S) (coordEquiv E ζ) j))
  have hcomb2 := hcomb1.sub (h3.const_mul (expFamilyMeanParam ν h (coordStat S) (coordEquiv E ζ) i))
  have hcomb := hcomb2.add (hc.const_mul (expFamilyMeanParam ν h (coordStat S) (coordEquiv E ζ) i *
      expFamilyMeanParam ν h (coordStat S) (coordEquiv E ζ) j))
  have hprod : Integrable (fun y ↦
      (coordStat S y i - expFamilyMeanParam ν h (coordStat S) (coordEquiv E ζ) i) *
      (coordStat S y j - expFamilyMeanParam ν h (coordStat S) (coordEquiv E ζ) j))
      (expFamilyMeasure ν h (coordStat S) (coordEquiv E ζ)) :=
    hcomb.congr (ae_of_all _ fun y ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  rw [integrable_expFamilyMeasure_iff hh_meas hh_nn (measurable_coordStat hS)] at hprod
  refine hprod.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [euclidExpPDF_eq_coord, inner_sub_right, inner_sub_right, ← coordEquiv_apply,
    ← coordEquiv_apply, ← coordEquiv_apply, ← coordEquiv_apply, hmean, coordStat]
  ring

end CoordBridge

/-! ### Core analytic properties -/

section AnalyticProperties

variable {Y : Type*} [MeasurableSpace Y]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict positivity of `euclidExpPDF` when `h y > 0`. -/
lemma euclidExpPDF_pos (ν : Measure Y) {h : Y → ℝ} (S : Y → E) (ζ : E) {y : Y} (hh : 0 < h y) :
    0 < euclidExpPDF ν h S ζ y := by
  rw [euclidExpPDF_apply]; exact mul_pos hh (Real.exp_pos _)

/-- Nonnegativity of `euclidExpPDF` when `h y ≥ 0`. -/
lemma euclidExpPDF_nonneg (ν : Measure Y) {h : Y → ℝ} (S : Y → E) (ζ : E) {y : Y}
    (hh : 0 ≤ h y) : 0 ≤ euclidExpPDF ν h S ζ y := by
  rw [euclidExpPDF_apply]; exact mul_nonneg hh (Real.exp_pos _).le

/-- Measurability of `euclidExpPDF` when `h` and `S` are measurable. -/
lemma measurable_euclidExpPDF [MeasurableSpace E] [BorelSpace E] (ν : Measure Y) {h : Y → ℝ}
    (hh : Measurable h) {S : Y → E} (hS : Measurable S) (ζ : E) :
    Measurable (euclidExpPDF ν h S ζ) := by
  rw [euclidExpPDF_def]
  exact hh.mul (Real.continuous_exp.measurable.comp
    (((continuous_const.inner continuous_id).measurable.comp hS).sub measurable_const))

/-- Integrability of `euclidExpPDF ν h S ζ` for `ζ ∈ euclidNatDomain ν h S`. -/
lemma integrable_euclidExpPDF {ν : Measure Y} {h : Y → ℝ} {S : Y → E} {ζ : E}
    (hζ : ζ ∈ euclidNatDomain ν h S) : Integrable (euclidExpPDF ν h S ζ) ν := by
  have heq : euclidExpPDF ν h S ζ =
      fun y ↦ (euclidPartitionFn ν h S ζ)⁻¹ * euclidExpIntegrand h S ζ y := by
    ext y
    rw [euclidExpPDF_apply, euclidExpIntegrand_apply, euclidLogPartition_apply,
      Real.exp_sub, Real.exp_log hζ.2]
    ring
  rw [heq]; exact hζ.1.const_mul _

/-- Normalization `∫ y, euclidExpPDF ν h S ζ y ∂ν = 1` for `ζ ∈ euclidNatDomain ν h S`. -/
theorem integral_euclidExpPDF_eq_one {ν : Measure Y} {h : Y → ℝ} {S : Y → E} {ζ : E}
    (hζ : ζ ∈ euclidNatDomain ν h S) : ∫ y, euclidExpPDF ν h S ζ y ∂ν = 1 := by
  have heq : euclidExpPDF ν h S ζ =
      fun y ↦ (euclidPartitionFn ν h S ζ)⁻¹ * euclidExpIntegrand h S ζ y := by
    ext y
    rw [euclidExpPDF_apply, euclidExpIntegrand_apply, euclidLogPartition_apply,
      Real.exp_sub, Real.exp_log hζ.2]
    ring
  rw [heq, integral_const_mul, ← euclidPartitionFn_apply, inv_mul_cancel₀ hζ.2.ne']

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Convexity of the natural parameter domain `euclidNatDomain ν h S`. -/
theorem convex_euclidNatDomain (ν : Measure Y) {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) :
    Convex ℝ (euclidNatDomain ν h S) := by
  rw [euclidNatDomain_eq_preimage]
  exact (convex_naturalParamDomain ν hh_meas hh_nn (measurable_coordStat hS)).linear_preimage
    (coordEquiv E).toLinearMap

/-- Convexity of the interior of `euclidNatDomain ν h S`. -/
theorem convex_interior_euclidNatDomain (ν : Measure Y) {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) :
    Convex ℝ (interior (euclidNatDomain ν h S)) :=
  (convex_euclidNatDomain ν hh_meas hh_nn hS).interior

/-- Integrability of `y ↦ euclidExpPDF ν h S ζ y • S y` for `ζ` in the interior of the natural
parameter domain. -/
theorem integrable_euclidExpPDF_smul_stat {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S)) :
    Integrable (fun y ↦ euclidExpPDF ν h S ζ y • S y) ν :=
  integrable_euclidExpPDF_smul_stat_aux hh_meas hh_nn hS hζ

/-- Gradient identity `HasGradientAt (euclidLogPartition ν h S) (euclidExpMean ν h S ζ) ζ`
on the interior of `euclidNatDomain ν h S`. -/
theorem hasGradientAt_euclidLogPartition {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S)) :
    HasGradientAt (euclidLogPartition ν h S) (euclidExpMean ν h S ζ) ζ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hζ_coord : coordEquiv E ζ ∈ interior (naturalParamDomain ν h (coordStat S)) := by
    rwa [interior_euclidNatDomain_eq_preimage] at hζ
  have h_log := hasFDerivAt_logPartition hh_meas hh_nn (measurable_coordStat hS)
    isOpen_interior interior_subset hζ_coord
  have h_comp := h_log.comp ζ (coordEquiv E).hasFDerivAt
  rw [show euclidLogPartition ν h S = logPartition ν h (coordStat S) ∘ coordEquiv E from
    funext (euclidLogPartition_eq_coord ν h S)]
  refine h_comp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  rw [← coord_euclidExpMean_eq hh_meas hh_nn hS hζ, sum_coordEquiv_mul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Symmetry of the covariance operator `euclidExpCovOp ν h S ζ`. -/
theorem inner_euclidExpCovOp_comm (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ u v : E) :
    ⟪u, euclidExpCovOp ν h S ζ v⟫ = ⟪euclidExpCovOp ν h S ζ u, v⟫ := by
  simp only [euclidExpCovOp_apply, inner_sum, sum_inner, inner_smul_right, inner_smul_left,
    RCLike.conj_to_real]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hint :
      (∫ y, euclidExpPDF ν h S ζ y *
          ⟪stdOrthonormalBasis ℝ E j, S y - euclidExpMean ν h S ζ⟫ *
          ⟪stdOrthonormalBasis ℝ E i, S y - euclidExpMean ν h S ζ⟫ ∂ν) =
      (∫ y, euclidExpPDF ν h S ζ y *
          ⟪stdOrthonormalBasis ℝ E i, S y - euclidExpMean ν h S ζ⟫ *
          ⟪stdOrthonormalBasis ℝ E j, S y - euclidExpMean ν h S ζ⟫ ∂ν) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  rw [hint, real_inner_comm u]; ring

/-- Quadratic-form integral representation of `euclidExpCovOp ν h S ζ` on the interior of the
natural parameter domain. -/
theorem inner_euclidExpCovOp_eq_integral {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S)) (u v : E) :
    ⟪u, euclidExpCovOp ν h S ζ v⟫ =
      ∫ y, euclidExpPDF ν h S ζ y *
        ⟪S y - euclidExpMean ν h S ζ, u⟫ *
        ⟪S y - euclidExpMean ν h S ζ, v⟫ ∂ν := by
  have hint_ij := integrable_centered_coord_mul hh_meas hh_nn hS hζ
  simp only [euclidExpCovOp_apply, inner_sum, inner_smul_right]
  have hpull : ∀ i j : Fin (Module.finrank ℝ E),
      (∫ y, euclidExpPDF ν h S ζ y *
        ⟪stdOrthonormalBasis ℝ E i, S y - euclidExpMean ν h S ζ⟫ *
        ⟪stdOrthonormalBasis ℝ E j, S y - euclidExpMean ν h S ζ⟫ ∂ν) *
        ⟪stdOrthonormalBasis ℝ E j, v⟫ * ⟪u, stdOrthonormalBasis ℝ E i⟫ =
      ∫ y, (euclidExpPDF ν h S ζ y *
        ⟪stdOrthonormalBasis ℝ E i, S y - euclidExpMean ν h S ζ⟫ *
        ⟪stdOrthonormalBasis ℝ E j, S y - euclidExpMean ν h S ζ⟫) *
        (⟪stdOrthonormalBasis ℝ E j, v⟫ * ⟪u, stdOrthonormalBasis ℝ E i⟫) ∂ν := by
    intro i j; rw [integral_mul_const, mul_assoc]
  simp_rw [hpull]
  have hsum_in : ∀ i,
      (∑ j, ∫ y, (euclidExpPDF ν h S ζ y *
        ⟪stdOrthonormalBasis ℝ E i, S y - euclidExpMean ν h S ζ⟫ *
        ⟪stdOrthonormalBasis ℝ E j, S y - euclidExpMean ν h S ζ⟫) *
        (⟪stdOrthonormalBasis ℝ E j, v⟫ * ⟪u, stdOrthonormalBasis ℝ E i⟫) ∂ν) =
      ∫ y, ∑ j, (euclidExpPDF ν h S ζ y *
        ⟪stdOrthonormalBasis ℝ E i, S y - euclidExpMean ν h S ζ⟫ *
        ⟪stdOrthonormalBasis ℝ E j, S y - euclidExpMean ν h S ζ⟫) *
        (⟪stdOrthonormalBasis ℝ E j, v⟫ * ⟪u, stdOrthonormalBasis ℝ E i⟫) ∂ν :=
    fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ (hint_ij i j).mul_const _).symm
  simp_rw [hsum_in]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint_ij i j).mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  set d := S y - euclidExpMean ν h S ζ
  have hu_eq : ∑ i : Fin (Module.finrank ℝ E),
      ⟪stdOrthonormalBasis ℝ E i, d⟫ * ⟪u, stdOrthonormalBasis ℝ E i⟫ = ⟪d, u⟫ := by
    simpa only [coordEquiv_apply, real_inner_comm u] using sum_coordEquiv_mul d u
  have hv_eq : ∑ j : Fin (Module.finrank ℝ E),
      ⟪stdOrthonormalBasis ℝ E j, d⟫ * ⟪stdOrthonormalBasis ℝ E j, v⟫ = ⟪d, v⟫ := by
    simpa only [← coordEquiv_apply] using sum_coordEquiv_mul d v
  calc ∑ i, ∑ j, (euclidExpPDF ν h S ζ y * ⟪stdOrthonormalBasis ℝ E i, d⟫ *
          ⟪stdOrthonormalBasis ℝ E j, d⟫) *
          (⟪stdOrthonormalBasis ℝ E j, v⟫ * ⟪u, stdOrthonormalBasis ℝ E i⟫)
      = euclidExpPDF ν h S ζ y *
          (∑ i, ⟪stdOrthonormalBasis ℝ E i, d⟫ * ⟪u, stdOrthonormalBasis ℝ E i⟫) *
          (∑ j, ⟪stdOrthonormalBasis ℝ E j, d⟫ * ⟪stdOrthonormalBasis ℝ E j, v⟫) := by
        conv_rhs => lhs; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = euclidExpPDF ν h S ζ y * ⟪d, u⟫ * ⟪d, v⟫ := by rw [hu_eq, hv_eq]

/-- Vector-valued Bochner-integral representation of `euclidExpCovOp ν h S ζ u` on the interior
of the natural parameter domain. -/
theorem euclidExpCovOp_apply_eq_integral {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S)) (u : E) :
    euclidExpCovOp ν h S ζ u =
      ∫ y, (euclidExpPDF ν h S ζ y * ⟪S y - euclidExpMean ν h S ζ, u⟫) •
        (S y - euclidExpMean ν h S ζ) ∂ν := by
  have hint_vec : Integrable (fun y ↦
      (euclidExpPDF ν h S ζ y * ⟪S y - euclidExpMean ν h S ζ, u⟫) •
        (S y - euclidExpMean ν h S ζ)) ν := by
    have hd : Measurable fun y ↦ S y - euclidExpMean ν h S ζ := hS.sub measurable_const
    have h_meas : Measurable (fun y ↦
        (euclidExpPDF ν h S ζ y * ⟪S y - euclidExpMean ν h S ζ, u⟫) •
          (S y - euclidExpMean ν h S ζ)) :=
      ((measurable_euclidExpPDF ν hh_meas hS ζ).mul
        ((continuous_id.inner continuous_const).measurable.comp hd)).smul hd
    have h_sq : Integrable (fun y ↦
        euclidExpPDF ν h S ζ y * ‖S y - euclidExpMean ν h S ζ‖ ^ 2) ν := by
      refine (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_centered_coord_mul hh_meas hh_nn hS hζ i i).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hnorm := sum_coordEquiv_mul (S y - euclidExpMean ν h S ζ) (S y - euclidExpMean ν h S ζ)
      rw [real_inner_self_eq_norm_sq] at hnorm
      rw [← hnorm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [coordEquiv_apply]; ring
    refine (h_sq.const_mul ‖u‖).mono' h_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclidExpPDF_nonneg ν S ζ (hh_nn y))]
    calc euclidExpPDF ν h S ζ y * |⟪S y - euclidExpMean ν h S ζ, u⟫| *
          ‖S y - euclidExpMean ν h S ζ‖
        ≤ euclidExpPDF ν h S ζ y * (‖S y - euclidExpMean ν h S ζ‖ * ‖u‖) *
          ‖S y - euclidExpMean ν h S ζ‖ := by
            gcongr
            · exact euclidExpPDF_nonneg ν S ζ (hh_nn y)
            · exact abs_real_inner_le_norm (S y - euclidExpMean ν h S ζ) u
      _ = ‖u‖ * (euclidExpPDF ν h S ζ y * ‖S y - euclidExpMean ν h S ζ‖ ^ 2) := by ring
  refine ext_inner_left ℝ fun v ↦ ?_
  have hcomm := (innerSL ℝ v).integral_comp_comm hint_vec
  rw [innerSL_apply_apply] at hcomm
  rw [inner_euclidExpCovOp_eq_integral hh_meas hh_nn hS hζ v u, ← hcomm]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [innerSL_apply_apply, inner_smul_right, real_inner_comm v]; ring

/-- Positive semidefiniteness of `euclidExpCovOp ν h S ζ` on the interior of the natural
parameter domain. -/
theorem inner_euclidExpCovOp_nonneg {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S)) (u : E) :
    0 ≤ ⟪u, euclidExpCovOp ν h S ζ u⟫ := by
  rw [inner_euclidExpCovOp_eq_integral hh_meas hh_nn hS hζ u u]
  exact integral_nonneg fun y ↦ by
    rw [mul_assoc]; exact mul_nonneg (euclidExpPDF_nonneg ν S ζ (hh_nn y)) (mul_self_nonneg _)

/-- Strict positive definiteness of `euclidExpCovOp ν h S ζ` for a non-degenerate exponential
family. -/
theorem inner_euclidExpCovOp_pos {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {ζ : E} (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    {u : E} (hu : u ≠ 0) :
    0 < ⟪u, euclidExpCovOp ν h S ζ u⟫ := by
  have hh_meas := hnd.2.1; have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hnd.2.2.1 y).le
  have hS := hnd.2.2.2.1
  have hζ_coord : coordEquiv E ζ ∈ interior (naturalParamDomain ν h (coordStat S)) := by
    rwa [interior_euclidNatDomain_eq_preimage] at hζ
  have hpos := posDef_expFamilyCovMatrix_of_minimal hh_meas hh_nn (measurable_coordStat hS)
    isOpen_interior interior_subset (isMinimalExpFamily_of_isNonDegenerate hnd _) hζ_coord
    (fun h0 ↦ hu ((coordEquiv E).map_eq_zero_iff.mp h0))
  have hquad : ⟪u, euclidExpCovOp ν h S ζ u⟫ =
      ∑ i, ∑ j, coordEquiv E u i *
        expFamilyCovMatrix ν h (coordStat S) (coordEquiv E ζ) i j * coordEquiv E u j := by
    simp only [euclidExpCovOp_apply, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covEntry_eq_expFamilyCovMatrix hh_meas hh_nn hS hζ i j,
      coordEquiv_apply u i, coordEquiv_apply u j, real_inner_comm u (stdOrthonormalBasis ℝ E i)]
    ring
  rw [hquad]; exact hpos

/-- Fréchet differentiability of `euclidExpMean ν h S` on the interior of `euclidNatDomain ν h S`,
with derivative equal to the covariance operator `euclidExpCovOp ν h S ζ`. -/
theorem hasFDerivAt_euclidExpMean {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S)) :
    HasFDerivAt (euclidExpMean ν h S) (euclidExpCovOp ν h S ζ) ζ := by
  have hζ_coord : coordEquiv E ζ ∈ interior (naturalParamDomain ν h (coordStat S)) := by
    rwa [interior_euclidNatDomain_eq_preimage] at hζ
  let L_coord : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ∑ i : Fin (Module.finrank ℝ E),
      expFamilyCovMatrix ν h (coordStat S) (coordEquiv E ζ) i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ E) ↦ ℝ) i
  have h_mean_coord : HasFDerivAt (expFamilyMeanParam ν h (coordStat S)) L_coord
      (coordEquiv E ζ) :=
    hasFDerivAt_pi.mpr fun j ↦ hasFDerivAt_expFamilyMeanParam hh_meas hh_nn
      (measurable_coordStat hS) isOpen_interior interior_subset hζ_coord j
  have h_comp : HasFDerivAt
      (fun ζ' ↦ (coordEquiv E).symm (expFamilyMeanParam ν h (coordStat S) (coordEquiv E ζ')))
      ((coordEquiv E).symm.toContinuousLinearMap.comp
        (L_coord.comp (coordEquiv E).toContinuousLinearMap)) ζ :=
    (coordEquiv E).symm.hasFDerivAt.comp ζ (h_mean_coord.comp ζ (coordEquiv E).hasFDerivAt)
  have h_loc : euclidExpMean ν h S =ᶠ[𝓝 ζ]
      fun ζ' ↦ (coordEquiv E).symm (expFamilyMeanParam ν h (coordStat S) (coordEquiv E ζ')) :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hζ) fun ζ' hζ' ↦
      euclidExpMean_eq_coord hh_meas hh_nn hS hζ'
  refine (h_comp.congr_of_eventuallyEq h_loc).congr_fderiv ?_
  ext u
  refine ext_inner_left ℝ fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    euclidExpCovOp_apply, inner_sum, inner_smul_right]
  rw [← sum_coordEquiv_mul v, ContinuousLinearEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [L_coord, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [covEntry_eq_expFamilyCovMatrix hh_meas hh_nn hS hζ j i,
    expFamilyCovMatrix_comm, coordEquiv_apply v j, coordEquiv_apply u i, real_inner_comm v]; ring

/-- Continuity of `euclidExpMean ν h S` on the interior of `euclidNatDomain ν h S`. -/
theorem continuousOn_euclidExpMean {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) :
    ContinuousOn (euclidExpMean ν h S) (interior (euclidNatDomain ν h S)) :=
  fun _ hζ ↦ (hasFDerivAt_euclidExpMean hh_meas hh_nn hS hζ).continuousAt.continuousWithinAt

private lemma continuousAt_second_moment {q : ℕ} {μ : Measure Y} {a : Y → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ y, 0 ≤ a y) {T : Y → Fin q → ℝ} (hT : Measurable T)
    {η : Fin q → ℝ} (hη : η ∈ interior (naturalParamDomain μ a T)) (i j : Fin q) :
    ContinuousAt (fun η' ↦ ∫ y, T y i * T y j * expFamilyIntegrand a T η' y ∂μ) η := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior η hη
  set δ : ℝ := r / 2; have hδ : 0 < δ := by positivity
  let corner : Finset (Fin q) → Fin q → ℝ := fun s k ↦ η k + if k ∈ s then δ else -δ
  have hcorner_mem : ∀ s : Finset (Fin q), corner s ∈ interior (naturalParamDomain μ a T) := by
    intro s; refine hball ?_; rw [mem_ball, dist_pi_lt_iff hr]; intro k
    simp only [corner, Real.dist_eq, add_sub_cancel_left]
    split_ifs <;> simp only [abs_neg, abs_of_pos hδ] <;> (dsimp only [δ]; linarith)
  let bound : Y → ℝ := fun y ↦ ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
    ((T y i) ^ 2 + (T y j) ^ 2) * expFamilyIntegrand a T (corner s) y
  have h_bound_int : Integrable bound μ := by
    refine integrable_finsetSum _ fun s _ ↦ ?_
    have hi := integrable_coord_mul_coord_expFamilyMeasure ha_meas ha_nn hT isOpen_interior
      interior_subset (hcorner_mem s) i i
    have hj := integrable_coord_mul_coord_expFamilyMeasure ha_meas ha_nn hT isOpen_interior
      interior_subset (hcorner_mem s) j j
    rw [integrable_expFamilyMeasure_iff ha_meas ha_nn hT] at hi hj
    have hZ : 0 < partitionFn μ a T (corner s) := (interior_subset (hcorner_mem s)).2
    refine ((hi.add hj).const_mul (partitionFn μ a T (corner s))).congr (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.add_apply, expFamilyPDFReal_eq_div (interior_subset (hcorner_mem s)) y]
    field_simp [hZ.ne']
  refine continuousAt_of_dominated (bound := bound)
    (Eventually.of_forall fun η' ↦
      ((((measurable_pi_apply i).comp hT).mul ((measurable_pi_apply j).comp hT)).mul
        (measurable_expFamilyIntegrand ha_meas hT η')).aestronglyMeasurable)
    ?_ h_bound_int (ae_of_all _ fun y ↦ ?_)
  · refine eventually_of_mem (Metric.ball_mem_nhds η hδ) fun η' hη' ↦ ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expFamilyIntegrand_nonneg (ha_nn y)), abs_mul]
    have h_ab : |T y i| * |T y j| ≤ (T y i) ^ 2 + (T y j) ^ 2 := by
      nlinarith [sq_nonneg (|T y i| - |T y j|), sq_abs (T y i), sq_abs (T y j)]
    set s₀ : Finset (Fin q) := Finset.univ.filter fun k ↦ 0 ≤ T y k
    have h_exp_le : expFamilyIntegrand a T η' y ≤ expFamilyIntegrand a T (corner s₀) y := by
      rw [expFamilyIntegrand_apply, expFamilyIntegrand_apply]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum fun k _ ↦ ?_))
        (ha_nn y)
      have hk : |η' k - η k| < δ := by
        have hlt := (dist_pi_lt_iff hδ).mp (mem_ball.mp hη') k; rwa [Real.dist_eq] at hlt
      simp only [corner, s₀, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hT_nn
      · exact mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp hk).2]) hT_nn
      · push Not at hT_nn
        exact mul_le_mul_of_nonpos_right (by linarith [(abs_lt.mp hk).1]) hT_nn.le
    calc |T y i| * |T y j| * expFamilyIntegrand a T η' y
        ≤ ((T y i) ^ 2 + (T y j) ^ 2) * expFamilyIntegrand a T (corner s₀) y :=
          mul_le_mul h_ab h_exp_le (expFamilyIntegrand_nonneg (ha_nn y)) (by positivity)
      _ ≤ bound y := Finset.single_le_sum (f := fun s ↦ ((T y i) ^ 2 + (T y j) ^ 2) *
            expFamilyIntegrand a T (corner s) y)
          (fun s _ ↦ mul_nonneg (by positivity) (expFamilyIntegrand_nonneg (ha_nn y)))
          (Finset.mem_powerset.mpr (Finset.subset_univ s₀))
  · simp only [expFamilyIntegrand_apply]
    have hsum : ContinuousAt (fun η' : Fin q → ℝ ↦ ∑ k : Fin q, η' k * T y k) η :=
      continuousAt_finsetSum Finset.univ fun k _ ↦
        (continuous_apply k).continuousAt.mul continuousAt_const
    exact continuousAt_const.mul
      (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp hsum))

/-- Continuity of the covariance operator `euclidExpCovOp ν h S` on the interior of
`euclidNatDomain ν h S`, establishing continuous Fréchet differentiability of
`euclidExpMean ν h S`. -/
theorem continuousOn_euclidExpCovOp {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) :
    ContinuousOn (euclidExpCovOp ν h S) (interior (euclidNatDomain ν h S)) := by
  intro ζ hζ
  refine ContinuousAt.continuousWithinAt ?_
  have h_eq : euclidExpCovOp ν h S =ᶠ[𝓝 ζ] fun ζ' ↦
      ∑ i, ∑ j, expFamilyCovMatrix ν h (coordStat S) (coordEquiv E ζ') i j •
        (innerSL ℝ (stdOrthonormalBasis ℝ E j)).smulRight (stdOrthonormalBasis ℝ E i) := by
    refine Filter.eventually_of_mem (isOpen_interior.mem_nhds hζ) fun ζ' hζ' ↦ ?_
    rw [euclidExpCovOp_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covEntry_eq_expFamilyCovMatrix hh_meas hh_nn hS hζ' i j]
  refine ContinuousAt.congr ?_ h_eq.symm
  have hζ_coord : coordEquiv E ζ ∈ interior (naturalParamDomain ν h (coordStat S)) := by
    rwa [interior_euclidNatDomain_eq_preimage] at hζ
  have hcov_cont : ∀ i j, ContinuousAt
      (fun ζ' ↦ expFamilyCovMatrix ν h (coordStat S) (coordEquiv E ζ') i j) ζ := by
    intro i j
    have hloc : (fun η ↦ expFamilyCovMatrix ν h (coordStat S) η i j) =ᶠ[𝓝 (coordEquiv E ζ)]
        fun η ↦ (∫ y, coordStat S y i * coordStat S y j *
          expFamilyIntegrand h (coordStat S) η y ∂ν) / partitionFn ν h (coordStat S) η -
          expFamilyMeanParam ν h (coordStat S) η i *
            expFamilyMeanParam ν h (coordStat S) η j := by
      refine Filter.eventually_of_mem (isOpen_interior.mem_nhds hζ_coord) fun η hη ↦ ?_
      dsimp only
      rw [expFamilyCovMatrix_eq_integral_mul_sub hh_meas hh_nn (measurable_coordStat hS)
        isOpen_interior interior_subset hη i j,
        integral_expFamilyMeasure_eq_div hh_meas hh_nn (measurable_coordStat hS)
          (interior_subset hη), inv_mul_eq_div]
      congr 2
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    have hc : ContinuousAt (fun η ↦ expFamilyCovMatrix ν h (coordStat S) η i j) (coordEquiv E ζ) :=
      ContinuousAt.congr
        (((continuousAt_second_moment hh_meas hh_nn (measurable_coordStat hS) hζ_coord i j).div
          (hasFDerivAt_partitionFn hh_meas hh_nn (measurable_coordStat hS) isOpen_interior
            interior_subset hζ_coord).continuousAt (interior_subset hζ_coord).2.ne').sub
          ((hasFDerivAt_expFamilyMeanParam hh_meas hh_nn (measurable_coordStat hS) isOpen_interior
            interior_subset hζ_coord i).continuousAt.mul
          (hasFDerivAt_expFamilyMeanParam hh_meas hh_nn (measurable_coordStat hS) isOpen_interior
            interior_subset hζ_coord j).continuousAt))
        hloc.symm
    exact hc.comp (coordEquiv E).continuous.continuousAt
  exact continuousAt_finsetSum Finset.univ fun i _ ↦
    continuousAt_finsetSum Finset.univ fun j _ ↦ (hcov_cont i j).smul continuousAt_const

/-- Convexity of `euclidLogPartition ν h S` on the interior of `euclidNatDomain ν h S`. -/
theorem convexOn_euclidLogPartition {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) :
    ConvexOn ℝ (interior (euclidNatDomain ν h S)) (euclidLogPartition ν h S) := by
  refine ⟨convex_interior_euclidNatDomain ν hh_meas hh_nn hS, fun ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab ↦ ?_⟩
  have hconv := convexOn_logPartition hh_meas hh_nn (measurable_coordStat hS)
    isOpen_interior (convex_naturalParamDomain ν hh_meas hh_nn (measurable_coordStat hS)).interior
    interior_subset
  rw [interior_euclidNatDomain_eq_preimage] at hζ₁ hζ₂
  simpa only [euclidLogPartition_eq_coord, map_add, map_smul] using hconv.2 hζ₁ hζ₂ ha hb hab

/-- Strict convexity of `euclidLogPartition ν h S` on the interior of `euclidNatDomain ν h S`
for a non-degenerate exponential family. -/
theorem strictConvexOn_euclidLogPartition {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) :
    StrictConvexOn ℝ (interior (euclidNatDomain ν h S)) (euclidLogPartition ν h S) := by
  have hh_meas := hnd.2.1; have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hnd.2.2.1 y).le
  have hS := hnd.2.2.2.1
  refine ⟨convex_interior_euclidNatDomain ν hh_meas hh_nn hS,
    fun ζ₁ hζ₁ ζ₂ hζ₂ hne a b ha hb hab ↦ ?_⟩
  have hsconv := strictConvexOn_logPartition hh_meas hh_nn (measurable_coordStat hS)
    isOpen_interior (convex_naturalParamDomain ν hh_meas hh_nn (measurable_coordStat hS)).interior
    interior_subset (isMinimalExpFamily_of_isNonDegenerate hnd _)
  rw [interior_euclidNatDomain_eq_preimage] at hζ₁ hζ₂
  simpa only [euclidLogPartition_eq_coord, map_add, map_smul] using
    hsconv.2 hζ₁ hζ₂ (fun heq ↦ hne ((coordEquiv E).injective heq)) ha hb hab

/-- Monotonicity of the mean parameter map on the interior of `euclidNatDomain ν h S`. -/
theorem inner_sub_euclidExpMean_nonneg {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ ζ' : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (hζ' : ζ' ∈ interior (euclidNatDomain ν h S)) :
    0 ≤ ⟪euclidExpMean ν h S ζ - euclidExpMean ν h S ζ', ζ - ζ'⟫ := by
  have hζ_c : coordEquiv E ζ ∈ interior (naturalParamDomain ν h (coordStat S)) := by
    rwa [interior_euclidNatDomain_eq_preimage] at hζ
  have hζ'_c : coordEquiv E ζ' ∈ interior (naturalParamDomain ν h (coordStat S)) := by
    rwa [interior_euclidNatDomain_eq_preimage] at hζ'
  have hnn := inner_sub_expFamilyMeanParam_nonneg hh_meas hh_nn (measurable_coordStat hS)
    isOpen_interior interior_subset hζ'_c hζ_c
  rw [← sum_coordEquiv_mul, map_sub, map_sub,
    coord_euclidExpMean_eq hh_meas hh_nn hS hζ,
    coord_euclidExpMean_eq hh_meas hh_nn hS hζ']
  simpa only [Pi.sub_apply, mul_comm] using hnn

/-- Strict monotonicity of the mean parameter map for a non-degenerate exponential family. -/
theorem inner_sub_euclidExpMean_pos {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {ζ ζ' : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (hζ' : ζ' ∈ interior (euclidNatDomain ν h S)) (hne : ζ ≠ ζ') :
    0 < ⟪euclidExpMean ν h S ζ - euclidExpMean ν h S ζ', ζ - ζ'⟫ := by
  have hh_meas := hnd.2.1; have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hnd.2.2.1 y).le
  have hS := hnd.2.2.2.1
  have hζ_c : coordEquiv E ζ ∈ interior (naturalParamDomain ν h (coordStat S)) := by
    rwa [interior_euclidNatDomain_eq_preimage] at hζ
  have hζ'_c : coordEquiv E ζ' ∈ interior (naturalParamDomain ν h (coordStat S)) := by
    rwa [interior_euclidNatDomain_eq_preimage] at hζ'
  have hpos := inner_sub_expFamilyMeanParam_pos_of_minimal hh_meas hh_nn (measurable_coordStat hS)
    isOpen_interior interior_subset (isMinimalExpFamily_of_isNonDegenerate hnd _) hζ'_c hζ_c
    (fun heq ↦ hne ((coordEquiv E).injective heq).symm)
  rw [← sum_coordEquiv_mul, map_sub, map_sub,
    coord_euclidExpMean_eq hh_meas hh_nn hS hζ,
    coord_euclidExpMean_eq hh_meas hh_nn hS hζ']
  simpa only [Pi.sub_apply, mul_comm] using hpos

/-- Injectivity of `euclidExpMean ν h S` on the interior of `euclidNatDomain ν h S` for a
non-degenerate exponential family. -/
theorem injOn_euclidExpMean {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) :
    Set.InjOn (euclidExpMean ν h S) (interior (euclidNatDomain ν h S)) := by
  intro ζ hζ ζ' hζ' heq; by_contra hne
  have hpos := inner_sub_euclidExpMean_pos hnd hζ hζ' hne
  rw [heq, sub_self, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

end AnalyticProperties

/-! ### Bregman and log-ratio inequalities -/

section BregmanLogRatio

variable {Y : Type*} [MeasurableSpace Y]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise log-ratio identity for canonical exponential-family densities when `h y > 0`. -/
theorem euclidExpPDF_log_ratio_eq (ν : Measure Y) {h : Y → ℝ} (S : Y → E) (ζ ζ' : E) {y : Y}
    (hh : 0 < h y) :
    Real.log (euclidExpPDF ν h S ζ' y / euclidExpPDF ν h S ζ y) =
      ⟪S y, ζ' - ζ⟫ - (euclidLogPartition ν h S ζ' - euclidLogPartition ν h S ζ) := by
  rw [euclidExpPDF_apply, euclidExpPDF_apply, mul_div_mul_left _ _ hh.ne', ← Real.exp_sub,
    Real.log_exp, inner_sub_right, real_inner_comm ζ', real_inner_comm ζ]; ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private lemma line_mem_interior {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ₀ ζ₁ : E}
    (hζ₀ : ζ₀ ∈ interior (euclidNatDomain ν h S))
    (hζ₁ : ζ₁ ∈ interior (euclidNatDomain ν h S)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ζ₀ + t • (ζ₁ - ζ₀) ∈ interior (euclidNatDomain ν h S) := by
  rw [show ζ₀ + t • (ζ₁ - ζ₀) = (1 - t) • ζ₀ + t • ζ₁ from by module]
  exact convex_interior_euclidNatDomain ν hh_meas hh_nn hS hζ₀ hζ₁
    (sub_nonneg.mpr ht.2) ht.1 (by ring)

private lemma exists_line_bregman_slope {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ ζ' : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (hζ' : ζ' ∈ interior (euclidNatDomain ν h S)) :
    ∃ c ∈ Ioo (0 : ℝ) 1,
      euclidLogPartition ν h S ζ - euclidLogPartition ν h S ζ' =
        ⟪euclidExpMean ν h S (ζ' + c • (ζ - ζ')), ζ - ζ'⟫ := by
  let φ : ℝ → ℝ := euclidLogPartition ν h S ∘ fun t ↦ ζ' + t • (ζ - ζ')
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪euclidExpMean ν h S (ζ' + t • (ζ - ζ')), ζ - ζ'⟫ t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ ζ' + s • (ζ - ζ')) (ζ - ζ') t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (ζ - ζ')).const_add ζ'
    have hgrad := (hasGradientAt_iff_hasFDerivAt).mp (hasGradientAt_euclidLogPartition hh_meas
      hh_nn hS (line_mem_interior hh_meas hh_nn hS hζ' hζ ht))
    simpa only [InnerProductSpace.toDual_apply_apply] using hgrad.comp_hasDerivAt t hline
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [sub_zero, div_one] at hslope
  refine ⟨c, hc, ?_⟩
  have h0 : φ 0 = euclidLogPartition ν h S ζ' := by simp [φ]
  have h1 : φ 1 = euclidLogPartition ν h S ζ := by simp [φ]
  rw [← h1, ← h0, ← hslope, (hderiv c (Ioo_subset_Icc_self hc)).deriv]

/-- First-order convexity (Bregman nonnegativity) inequality for `euclidLogPartition`. -/
theorem euclidLogPartition_sub_ge_inner {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ ζ' : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (hζ' : ζ' ∈ interior (euclidNatDomain ν h S)) :
    ⟪euclidExpMean ν h S ζ', ζ - ζ'⟫ ≤
      euclidLogPartition ν h S ζ - euclidLogPartition ν h S ζ' := by
  obtain ⟨c, hc, heq⟩ := exists_line_bregman_slope hh_meas hh_nn hS hζ hζ'
  rw [heq]
  have hmono := inner_sub_euclidExpMean_nonneg hh_meas hh_nn hS
    (line_mem_interior hh_meas hh_nn hS hζ' hζ (Ioo_subset_Icc_self hc)) hζ'
  rw [show (ζ' + c • (ζ - ζ')) - ζ' = c • (ζ - ζ') from by module,
    inner_smul_right, inner_sub_left] at hmono
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmono hc.1)

/-- Strict first-order Bregman inequality for `euclidLogPartition` under non-degeneracy. -/
theorem euclidLogPartition_sub_gt_inner {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {ζ ζ' : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (hζ' : ζ' ∈ interior (euclidNatDomain ν h S)) (hne : ζ ≠ ζ') :
    ⟪euclidExpMean ν h S ζ', ζ - ζ'⟫ <
      euclidLogPartition ν h S ζ - euclidLogPartition ν h S ζ' := by
  have hh_meas := hnd.2.1; have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hnd.2.2.1 y).le
  have hS := hnd.2.2.2.1
  obtain ⟨c, hc, heq⟩ := exists_line_bregman_slope hh_meas hh_nn hS hζ hζ'
  rw [heq]
  have hne_c : ζ' + c • (ζ - ζ') ≠ ζ' := by
    intro h0
    have h1 : c • (ζ - ζ') = 0 := by
      rw [show c • (ζ - ζ') = (ζ' + c • (ζ - ζ')) - ζ' from by module, h0, sub_self]
    rcases smul_eq_zero.mp h1 with hc0 | hsub0
    · exact hc.1.ne' hc0
    · exact hne (sub_eq_zero.mp hsub0)
  have hmono := inner_sub_euclidExpMean_pos hnd
    (line_mem_interior hh_meas hh_nn hS hζ' hζ (Ioo_subset_Icc_self hc)) hζ' hne_c
  rw [show (ζ' + c • (ζ - ζ')) - ζ' = c • (ζ - ζ') from by module,
    inner_smul_right, inner_sub_left] at hmono
  exact sub_pos.mp (pos_of_mul_pos_right hmono hc.1.le)

/-- Strict pointwise Bregman log-ratio lower bound for distinct natural parameters in a
non-degenerate exponential family. -/
theorem euclidExpPDF_log_ratio_gt {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {ζ ζ' : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (hζ' : ζ' ∈ interior (euclidNatDomain ν h S)) (hne : ζ' ≠ ζ) (y : Y) :
    ⟪S y - euclidExpMean ν h S ζ', ζ' - ζ⟫ <
      Real.log (euclidExpPDF ν h S ζ' y / euclidExpPDF ν h S ζ y) := by
  rw [euclidExpPDF_log_ratio_eq ν S ζ ζ' (hnd.2.2.1 y), inner_sub_left]
  have hgt := euclidLogPartition_sub_gt_inner hnd hζ hζ' hne.symm
  have hneg : ⟪euclidExpMean ν h S ζ', ζ - ζ'⟫ = -⟪euclidExpMean ν h S ζ', ζ' - ζ⟫ := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-- Pointwise Bregman log-ratio lower bound for a non-degenerate exponential family. -/
theorem euclidExpPDF_log_ratio_ge {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {ζ ζ' : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (hζ' : ζ' ∈ interior (euclidNatDomain ν h S)) (y : Y) :
    Real.log (euclidExpPDF ν h S ζ' y / euclidExpPDF ν h S ζ y) ≥
      ⟪S y - euclidExpMean ν h S ζ', ζ' - ζ⟫ := by
  by_cases hne : ζ' = ζ
  · subst hne
    rw [div_self (euclidExpPDF_pos ν S ζ' (hnd.2.2.1 y)).ne', Real.log_one, sub_self,
      inner_zero_right]
  · exact (euclidExpPDF_log_ratio_gt hnd hζ hζ' hne y).le

/-- Equality in the pointwise Bregman log-ratio lower bound holds if and only if `ζ' = ζ`. -/
theorem euclidExpPDF_log_ratio_eq_iff {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {ζ ζ' : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (hζ' : ζ' ∈ interior (euclidNatDomain ν h S)) (y : Y) :
    Real.log (euclidExpPDF ν h S ζ' y / euclidExpPDF ν h S ζ y) =
      ⟪S y - euclidExpMean ν h S ζ', ζ' - ζ⟫ ↔ ζ' = ζ := by
  constructor
  · intro heq; by_contra hne
    exact (euclidExpPDF_log_ratio_gt hnd hζ hζ' hne y).ne' heq
  · rintro rfl
    rw [div_self (euclidExpPDF_pos ν S ζ' (hnd.2.2.1 y)).ne', Real.log_one, sub_self,
      inner_zero_right]

/-- Exact evaluation of the integrated log-ratio (negative KL divergence) between two canonical
exponential-family densities. -/
theorem integral_euclidExpPDF_log_ratio_eq {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_pos : ∀ y, 0 < h y) {S : Y → E} (hS : Measurable S) {ζ ζ' : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S)) :
    ∫ y, Real.log (euclidExpPDF ν h S ζ' y / euclidExpPDF ν h S ζ y) *
        euclidExpPDF ν h S ζ y ∂ν =
      ⟪euclidExpMean ν h S ζ, ζ' - ζ⟫ -
        (euclidLogPartition ν h S ζ' - euclidLogPartition ν h S ζ) := by
  have hint_vec := integrable_euclidExpPDF_smul_stat hh_meas (fun y ↦ (hh_pos y).le) hS hζ
  have hint_pdf := integrable_euclidExpPDF (interior_subset hζ)
  have hint_inner : Integrable (fun y ↦ ⟪euclidExpPDF ν h S ζ y • S y, ζ' - ζ⟫) ν :=
    ((innerSL ℝ (ζ' - ζ)).integrable_comp hint_vec).congr
      (ae_of_all _ fun y ↦ by simp only [innerSL_apply_apply, real_inner_comm])
  have hrewrite :
      (fun y ↦ Real.log (euclidExpPDF ν h S ζ' y / euclidExpPDF ν h S ζ y) *
        euclidExpPDF ν h S ζ y) =
      fun y ↦ ⟪euclidExpPDF ν h S ζ y • S y, ζ' - ζ⟫ -
        (euclidLogPartition ν h S ζ' - euclidLogPartition ν h S ζ) *
          euclidExpPDF ν h S ζ y := by
    ext y; rw [euclidExpPDF_log_ratio_eq ν S ζ ζ' (hh_pos y), inner_smul_left,
      RCLike.conj_to_real]; ring
  rw [hrewrite, integral_sub hint_inner (hint_pdf.const_mul _), integral_const_mul,
    integral_euclidExpPDF_eq_one (interior_subset hζ), mul_one]
  congr 1
  simpa only [innerSL_apply_apply, real_inner_comm (ζ' - ζ), euclidExpMean_apply] using
    (innerSL ℝ (ζ' - ζ)).integral_comp_comm hint_vec

/-- Lower and upper (nonpositivity) bounds on the integrated log-ratio (negative KL divergence)
for canonical exponential-family densities. -/
theorem euclidExpPDF_kl_ge_inner {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_pos : ∀ y, 0 < h y) {S : Y → E} (hS : Measurable S) {ζ ζ' : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (hζ' : ζ' ∈ interior (euclidNatDomain ν h S)) :
    ⟪euclidExpMean ν h S ζ - euclidExpMean ν h S ζ', ζ' - ζ⟫ ≤
        ∫ y, Real.log (euclidExpPDF ν h S ζ' y / euclidExpPDF ν h S ζ y) *
          euclidExpPDF ν h S ζ y ∂ν ∧
      ∫ y, Real.log (euclidExpPDF ν h S ζ' y / euclidExpPDF ν h S ζ y) *
          euclidExpPDF ν h S ζ y ∂ν ≤ 0 := by
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hh_pos y).le
  rw [integral_euclidExpPDF_log_ratio_eq hh_meas hh_pos hS hζ]
  have h1 := euclidLogPartition_sub_ge_inner hh_meas hh_nn hS hζ hζ'
  have h2 := euclidLogPartition_sub_ge_inner hh_meas hh_nn hS hζ' hζ
  have hneg : ⟪euclidExpMean ν h S ζ', ζ - ζ'⟫ = -⟪euclidExpMean ν h S ζ', ζ' - ζ⟫ := by
    rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left]; constructor <;> linarith

end BregmanLogRatio

/-! ### Regularized log-ratio maximization equivalence -/

section RegularizedArgmax

variable {Y : Type*} [MeasurableSpace Y]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private lemma integrable_phi_smul_stat {ν : Measure Y} {S : Y → E} (hS : Measurable S)
    {φ : Y → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφS_int : Integrable (fun y ↦ ‖S y‖ * φ y) ν) :
    Integrable (fun y ↦ φ y • S y) ν := by
  refine hφS_int.mono' (hφ_meas.smul hS).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hφ_nn y), mul_comm]

/-- Algebraic reduction of `euclidRegLogRatioObj` to an affine-minus-log-partition objective
centered at the regularized target sufficient statistic. -/
theorem euclidRegLogRatioObj_eq {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_pos : ∀ y, 0 < h y) {S : Y → E} (hS : Measurable S) {φ : Y → ℝ}
    (hφ_meas : Measurable φ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_one : ∫ y, φ y ∂ν = 1)
    (hφS_int : Integrable (fun y ↦ ‖S y‖ * φ y) ν) {b : ℝ} (hb : 0 ≤ b) {ζ₀ : E}
    (hζ₀ : ζ₀ ∈ interior (euclidNatDomain ν h S)) (ζ : E) :
    euclidRegLogRatioObj ν h S φ b ζ₀ ζ =
      (1 + b) *
        (⟪(1 / (1 + b)) • (∫ y, φ y • S y ∂ν) + (b / (1 + b)) • euclidExpMean ν h S ζ₀,
            ζ - ζ₀⟫ -
          (euclidLogPartition ν h S ζ - euclidLogPartition ν h S ζ₀)) := by
  have h1b : 0 < 1 + b := by linarith
  have hφ_int : Integrable φ ν := integrable_of_integral_eq_one hφ_one
  have hφS_vec := integrable_phi_smul_stat hS hφ_meas hφ_nn hφS_int
  have hpS_vec := integrable_euclidExpPDF_smul_stat hh_meas (fun y ↦ (hh_pos y).le) hS hζ₀
  have hp_int := integrable_euclidExpPDF (interior_subset hζ₀)
  have h_w_int : Integrable (fun y ↦ φ y + b * euclidExpPDF ν h S ζ₀ y) ν :=
    hφ_int.add (hp_int.const_mul b)
  have hpS_b : Integrable (fun y ↦ b • (euclidExpPDF ν h S ζ₀ y • S y)) ν :=
    (hpS_vec.smul b).congr (ae_of_all _ fun _ ↦ rfl)
  have h_vec_int : Integrable (fun y ↦ (φ y + b * euclidExpPDF ν h S ζ₀ y) • S y) ν :=
    (hφS_vec.add hpS_b).congr
      (ae_of_all _ fun y ↦ by simp only [Pi.add_apply, add_smul, mul_smul])
  have h_inner_int : Integrable
      (fun y ↦ ⟪(φ y + b * euclidExpPDF ν h S ζ₀ y) • S y, ζ - ζ₀⟫) ν :=
    ((innerSL ℝ (ζ - ζ₀)).integrable_comp h_vec_int).congr
      (ae_of_all _ fun y ↦ by simp only [innerSL_apply_apply, real_inner_comm])
  rw [euclidRegLogRatioObj_apply]
  have h_integrand :
      (fun y ↦ (φ y + b * euclidExpPDF ν h S ζ₀ y) *
        Real.log (euclidExpPDF ν h S ζ y / euclidExpPDF ν h S ζ₀ y)) =
      fun y ↦ ⟪(φ y + b * euclidExpPDF ν h S ζ₀ y) • S y, ζ - ζ₀⟫ -
        (euclidLogPartition ν h S ζ - euclidLogPartition ν h S ζ₀) *
          (φ y + b * euclidExpPDF ν h S ζ₀ y) := by
    ext y; rw [euclidExpPDF_log_ratio_eq ν S ζ₀ ζ (hh_pos y), inner_smul_left,
      RCLike.conj_to_real]; ring
  rw [h_integrand, integral_sub h_inner_int (h_w_int.const_mul _), integral_const_mul]
  have h_sum_w : ∫ y, (φ y + b * euclidExpPDF ν h S ζ₀ y) ∂ν = 1 + b := by
    rw [integral_add hφ_int (hp_int.const_mul b), integral_const_mul, hφ_one,
      integral_euclidExpPDF_eq_one (interior_subset hζ₀), mul_one]
  have h_sum_vec :
      ∫ y, ⟪(φ y + b * euclidExpPDF ν h S ζ₀ y) • S y, ζ - ζ₀⟫ ∂ν =
      ⟪(∫ y, φ y • S y ∂ν) + b • euclidExpMean ν h S ζ₀, ζ - ζ₀⟫ := by
    have hcomm := (innerSL ℝ (ζ - ζ₀)).integral_comp_comm h_vec_int
    have hvec_eq : ∫ y, (φ y + b * euclidExpPDF ν h S ζ₀ y) • S y ∂ν =
        (∫ y, φ y • S y ∂ν) + b • euclidExpMean ν h S ζ₀ := by
      have hcongr : (fun y ↦ (φ y + b * euclidExpPDF ν h S ζ₀ y) • S y) =
          fun y ↦ φ y • S y + b • (euclidExpPDF ν h S ζ₀ y • S y) :=
        funext fun y ↦ by rw [add_smul, mul_smul]
      rw [hcongr, integral_add hφS_vec hpS_b, integral_smul, euclidExpMean_apply]
    rw [hvec_eq] at hcomm
    simpa only [innerSL_apply_apply, real_inner_comm (ζ - ζ₀)] using hcomm
  rw [h_sum_w, h_sum_vec, inner_add_left, inner_smul_left, inner_add_left, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real]
  field_simp [h1b.ne']

/-- First-order optimality characterization for `euclidRegLogRatioObj`: on any open subset
`O ⊆ euclidNatDomain ν h S` containing `ζ₀`, a point `ζStar ∈ O` maximizes
`euclidRegLogRatioObj ν h S φ b ζ₀` over `O` if and only if its mean parameter matches the
convex combination `sStar`. -/
theorem isMaxOn_euclidRegLogRatioObj_iff {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {O : Set E} (hO : IsOpen O)
    (hO_sub : O ⊆ euclidNatDomain ν h S) {ζ₀ : E} (hζ₀ : ζ₀ ∈ O) {b : ℝ} (hb : 0 ≤ b)
    {φ : Y → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_one : ∫ y, φ y ∂ν = 1)
    (hφS_int : Integrable (fun y ↦ ‖S y‖ * φ y) ν) {ζStar : E} (hζStar : ζStar ∈ O) :
    IsMaxOn (euclidRegLogRatioObj ν h S φ b ζ₀) O ζStar ↔
      euclidExpMean ν h S ζStar =
        (1 / (1 + b)) • (∫ y, φ y • S y ∂ν) + (b / (1 + b)) • euclidExpMean ν h S ζ₀ := by
  have hh_meas := hnd.2.1; have hh_pos := hnd.2.2.1
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hh_pos y).le
  have hS := hnd.2.2.2.1
  have hO_int : O ⊆ interior (euclidNatDomain ν h S) := interior_maximal hO_sub hO
  have h1b : 0 < 1 + b := by linarith
  set sStar : E :=
    (1 / (1 + b)) • (∫ y, φ y • S y ∂ν) + (b / (1 + b)) • euclidExpMean ν h S ζ₀
  have h_obj : ∀ ζ : E, euclidRegLogRatioObj ν h S φ b ζ₀ ζ =
      (1 + b) * (⟪sStar, ζ - ζ₀⟫ -
        (euclidLogPartition ν h S ζ - euclidLogPartition ν h S ζ₀)) :=
    fun ζ ↦ euclidRegLogRatioObj_eq hh_meas hh_pos hS hφ_meas hφ_nn hφ_one hφS_int hb
      (hO_int hζ₀) ζ
  constructor
  · intro hmax
    have hf0 : fderiv ℝ (euclidRegLogRatioObj ν h S φ b ζ₀) ζStar = 0 :=
      (hmax.isLocalMax (hO.mem_nhds hζStar)).fderiv_eq_zero
    have hgrad_A := (hasGradientAt_iff_hasFDerivAt).mp
      (hasGradientAt_euclidLogPartition hh_meas hh_nn hS (hO_int hζStar))
    have hlin : HasFDerivAt (fun ζ : E ↦ ⟪sStar, ζ - ζ₀⟫)
        (InnerProductSpace.toDual ℝ E sStar) ζStar :=
      ((innerSL ℝ sStar).hasFDerivAt.comp ζStar ((hasFDerivAt_id ζStar).sub_const ζ₀)).congr_fderiv
        (by ext v; simp [InnerProductSpace.toDual_apply_apply])
    have hdiff : HasFDerivAt (euclidRegLogRatioObj ν h S φ b ζ₀)
        ((1 + b) • (InnerProductSpace.toDual ℝ E sStar -
          InnerProductSpace.toDual ℝ E (euclidExpMean ν h S ζStar))) ζStar := by
      rw [show euclidRegLogRatioObj ν h S φ b ζ₀ = fun ζ ↦
          (1 + b) * (⟪sStar, ζ - ζ₀⟫ -
            (euclidLogPartition ν h S ζ - euclidLogPartition ν h S ζ₀)) from funext h_obj]
      exact (hlin.sub (hgrad_A.sub_const _)).const_mul (1 + b)
    rw [hdiff.fderiv] at hf0
    have hzero := (smul_eq_zero.mp hf0).resolve_left h1b.ne'
    exact (InnerProductSpace.toDual ℝ E).injective (sub_eq_zero.mp hzero).symm
  · intro heq ζ hζ
    change euclidRegLogRatioObj ν h S φ b ζ₀ ζ ≤ euclidRegLogRatioObj ν h S φ b ζ₀ ζStar
    rw [h_obj ζ, h_obj ζStar]
    have hconv := euclidLogPartition_sub_ge_inner hh_meas hh_nn hS (hO_int hζ) (hO_int hζStar)
    rw [heq] at hconv
    have h_inner_sub : ⟪sStar, ζ - ζ₀⟫ - ⟪sStar, ζStar - ζ₀⟫ = ⟪sStar, ζ - ζStar⟫ := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    nlinarith

/-- Existence equivalence for maximizing the regularized log-ratio objective over an open
parameter domain `O ⊆ euclidNatDomain ν h S`. -/
theorem exists_isMaxOn_euclidRegLogRatioObj_iff {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {O : Set E} (hO : IsOpen O)
    (hO_sub : O ⊆ euclidNatDomain ν h S) {ζ₀ : E} (hζ₀ : ζ₀ ∈ O) {b : ℝ} (hb : 0 ≤ b)
    {φ : Y → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_one : ∫ y, φ y ∂ν = 1)
    (hφS_int : Integrable (fun y ↦ ‖S y‖ * φ y) ν) :
    (∃ ζ ∈ O, IsMaxOn (euclidRegLogRatioObj ν h S φ b ζ₀) O ζ) ↔
      (1 / (1 + b)) • (∫ y, φ y • S y ∂ν) + (b / (1 + b)) • euclidExpMean ν h S ζ₀ ∈
        euclidExpMean ν h S '' O := by
  constructor
  · rintro ⟨ζStar, hζStar, hmax⟩
    exact ⟨ζStar, hζStar, (isMaxOn_euclidRegLogRatioObj_iff hnd hO hO_sub hζ₀ hb hφ_meas hφ_nn
      hφ_one hφS_int hζStar).mp hmax⟩
  · rintro ⟨ζStar, hζStar, heq⟩
    exact ⟨ζStar, hζStar, (isMaxOn_euclidRegLogRatioObj_iff hnd hO hO_sub hζ₀ hb hφ_meas hφ_nn
      hφ_one hφS_int hζStar).mpr heq⟩

/-- Existence and uniqueness of the maximizer of `euclidRegLogRatioObj` whenever the regularized
target sufficient statistic lies in `euclidExpMean ν h S '' O`. -/
theorem existsUnique_isMaxOn_euclidRegLogRatioObj {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {O : Set E} (hO : IsOpen O)
    (hO_sub : O ⊆ euclidNatDomain ν h S) {ζ₀ : E} (hζ₀ : ζ₀ ∈ O) {b : ℝ} (hb : 0 ≤ b)
    {φ : Y → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_one : ∫ y, φ y ∂ν = 1)
    (hφS_int : Integrable (fun y ↦ ‖S y‖ * φ y) ν)
    (hs : (1 / (1 + b)) • (∫ y, φ y • S y ∂ν) + (b / (1 + b)) • euclidExpMean ν h S ζ₀ ∈
      euclidExpMean ν h S '' O) :
    ∃! ζStar, ζStar ∈ O ∧ IsMaxOn (euclidRegLogRatioObj ν h S φ b ζ₀) O ζStar := by
  obtain ⟨ζStar, hζStar, heq⟩ := hs
  have hO_int : O ⊆ interior (euclidNatDomain ν h S) := interior_maximal hO_sub hO
  refine ⟨ζStar, ⟨hζStar, (isMaxOn_euclidRegLogRatioObj_iff hnd hO hO_sub hζ₀ hb hφ_meas hφ_nn
    hφ_one hφS_int hζStar).mpr heq⟩, ?_⟩
  rintro ζ' ⟨hζ', hmax'⟩
  have heq' := (isMaxOn_euclidRegLogRatioObj_iff hnd hO hO_sub hζ₀ hb hφ_meas hφ_nn hφ_one
    hφS_int hζ').mp hmax'
  exact injOn_euclidExpMean hnd (hO_int hζ') (hO_int hζStar) (heq'.trans heq.symm)

end RegularizedArgmax

/-! ### Negative log-ratio gradient and smoothness -/

section NegLogRatioSmoothness

variable {Y : Type*} [MeasurableSpace Y]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Explicit representation of `euclidNegLogRatioObj` in terms of `euclidLogPartition` and the
`φ`-weighted sufficient statistic. -/
theorem euclidNegLogRatioObj_eq {ν : Measure Y} {h : Y → ℝ} (hh_pos : ∀ y, 0 < h y)
    {S : Y → E} (hS : Measurable S) {φ : Y → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_one : ∫ y, φ y ∂ν = 1) (hφS_int : Integrable (fun y ↦ ‖S y‖ * φ y) ν) (ζ₀ ζ : E) :
    euclidNegLogRatioObj ν h S φ ζ₀ ζ =
      (euclidLogPartition ν h S ζ - euclidLogPartition ν h S ζ₀) -
        ⟪∫ y, φ y • S y ∂ν, ζ - ζ₀⟫ := by
  have hφ_int : Integrable φ ν := integrable_of_integral_eq_one hφ_one
  have hφS_vec := integrable_phi_smul_stat hS hφ_meas hφ_nn hφS_int
  have h_inner_int : Integrable (fun y ↦ ⟪φ y • S y, ζ - ζ₀⟫) ν :=
    ((innerSL ℝ (ζ - ζ₀)).integrable_comp hφS_vec).congr
      (ae_of_all _ fun y ↦ by simp only [innerSL_apply_apply, real_inner_comm])
  rw [euclidNegLogRatioObj_apply]
  have h_integrand :
      (fun y ↦ φ y * Real.log (euclidExpPDF ν h S ζ y / euclidExpPDF ν h S ζ₀ y)) =
      fun y ↦ ⟪φ y • S y, ζ - ζ₀⟫ -
        (euclidLogPartition ν h S ζ - euclidLogPartition ν h S ζ₀) * φ y := by
    ext y; rw [euclidExpPDF_log_ratio_eq ν S ζ₀ ζ (hh_pos y), inner_smul_left,
      RCLike.conj_to_real]; ring
  rw [h_integrand, integral_sub h_inner_int (hφ_int.const_mul _), integral_const_mul, hφ_one,
    mul_one]
  have h_eq : ∫ y, ⟪φ y • S y, ζ - ζ₀⟫ ∂ν = ⟪∫ y, φ y • S y ∂ν, ζ - ζ₀⟫ := by
    simpa only [innerSL_apply_apply, real_inner_comm (ζ - ζ₀)] using
      (innerSL ℝ (ζ - ζ₀)).integral_comp_comm hφS_vec
  rw [h_eq]; ring

/-- Gradient of the negative log-ratio surrogate `euclidNegLogRatioObj ν h S φ ζ₀` on the
interior of `euclidNatDomain ν h S`. -/
theorem hasGradientAt_euclidNegLogRatioObj {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_pos : ∀ y, 0 < h y) {S : Y → E} (hS : Measurable S) {φ : Y → ℝ}
    (hφ_meas : Measurable φ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_one : ∫ y, φ y ∂ν = 1)
    (hφS_int : Integrable (fun y ↦ ‖S y‖ * φ y) ν) {ζ₀ ζ : E}
    (hζ : ζ ∈ interior (euclidNatDomain ν h S)) :
    HasGradientAt (euclidNegLogRatioObj ν h S φ ζ₀)
      (euclidExpMean ν h S ζ - ∫ y, φ y • S y ∂ν) ζ := by
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hh_pos y).le
  rw [hasGradientAt_iff_hasFDerivAt,
    show euclidNegLogRatioObj ν h S φ ζ₀ = fun ζ' ↦
      (euclidLogPartition ν h S ζ' - euclidLogPartition ν h S ζ₀) -
        ⟪∫ y, φ y • S y ∂ν, ζ' - ζ₀⟫ from
      funext (euclidNegLogRatioObj_eq hh_pos hS hφ_meas hφ_nn hφ_one hφS_int ζ₀)]
  have hA := (hasGradientAt_iff_hasFDerivAt).mp
    (hasGradientAt_euclidLogPartition hh_meas hh_nn hS hζ)
  have hlin : HasFDerivAt (fun ζ' : E ↦ ⟪∫ y, φ y • S y ∂ν, ζ' - ζ₀⟫)
      (InnerProductSpace.toDual ℝ E (∫ y, φ y • S y ∂ν)) ζ :=
    ((innerSL ℝ (∫ y, φ y • S y ∂ν)).hasFDerivAt.comp ζ
      ((hasFDerivAt_id ζ).sub_const ζ₀)).congr_fderiv
      (by ext v; simp [InnerProductSpace.toDual_apply_apply])
  exact ((hA.sub_const _).sub hlin).congr_fderiv (by
    ext v; simp [InnerProductSpace.toDual_apply_apply])

/-- Lipschitz bound on `euclidExpMean ν h S` over any convex subset `C₀` of the interior of
`euclidNatDomain ν h S` on which the covariance operator norm is bounded by `β₀`. -/
theorem norm_sub_euclidExpMean_le {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {C₀ : Set E} (hC₀ : Convex ℝ C₀)
    (hC₀_sub : C₀ ⊆ interior (euclidNatDomain ν h S)) {β₀ : ℝ}
    (hcov : ∀ ζ ∈ C₀, ‖euclidExpCovOp ν h S ζ‖ ≤ β₀) {ζ₁ ζ₂ : E}
    (hζ₁ : ζ₁ ∈ C₀) (hζ₂ : ζ₂ ∈ C₀) :
    ‖euclidExpMean ν h S ζ₁ - euclidExpMean ν h S ζ₂‖ ≤ β₀ * ‖ζ₁ - ζ₂‖ := by
  have hderiv : ∀ ζ ∈ C₀, HasFDerivWithinAt (euclidExpMean ν h S) (euclidExpCovOp ν h S ζ) C₀ ζ :=
    fun ζ hζ ↦ (hasFDerivAt_euclidExpMean hh_meas hh_nn hS (hC₀_sub hζ)).hasFDerivWithinAt
  exact hC₀.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hcov hζ₂ hζ₁

/-- Gradient Lipschitz (`β₀`-smoothness) bound for `euclidNegLogRatioObj` over any convex subset
`C₀` of the interior of `euclidNatDomain ν h S` with covariance operator norm bounded by `β₀`. -/
theorem norm_sub_grad_euclidNegLogRatioObj_le {ν : Measure Y} {h : Y → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S)
    (φ : Y → ℝ) {C₀ : Set E} (hC₀ : Convex ℝ C₀)
    (hC₀_sub : C₀ ⊆ interior (euclidNatDomain ν h S)) {β₀ : ℝ}
    (hcov : ∀ ζ ∈ C₀, ‖euclidExpCovOp ν h S ζ‖ ≤ β₀) {ζ₁ ζ₂ : E}
    (hζ₁ : ζ₁ ∈ C₀) (hζ₂ : ζ₂ ∈ C₀) :
    ‖(euclidExpMean ν h S ζ₁ - ∫ y, φ y • S y ∂ν) -
        (euclidExpMean ν h S ζ₂ - ∫ y, φ y • S y ∂ν)‖ ≤ β₀ * ‖ζ₁ - ζ₂‖ := by
  simpa only [sub_sub_sub_cancel_right] using
    norm_sub_euclidExpMean_le hh_meas hh_nn hS hC₀ hC₀_sub hcov hζ₁ hζ₂

end NegLogRatioSmoothness

/-! ### One-dimensional Gaussian location non-vacuity witness -/

section GaussianWitness

private lemma gaussianLoc_euclidExpIntegrand_eq (ζ y : ℝ) :
    euclidExpIntegrand gaussianLocCarrier (id : ℝ → ℝ) ζ y =
      Real.exp (ζ ^ 2 / 2) * gaussianPDFReal ζ 1 y := by
  rw [euclidExpIntegrand_apply, gaussianLocCarrier_apply, gaussianPDFReal_def]
  simp only [id_eq, RCLike.inner_apply, conj_trivial, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add, show -y ^ 2 / 2 + y * ζ = ζ ^ 2 / 2 + -(y - ζ) ^ 2 / 2
    from by ring, Real.exp_add]; ring

private lemma euclidPartitionFn_gaussianLoc (ζ : ℝ) :
    euclidPartitionFn volume gaussianLocCarrier (id : ℝ → ℝ) ζ = Real.exp (ζ ^ 2 / 2) := by
  rw [euclidPartitionFn_apply, funext (gaussianLoc_euclidExpIntegrand_eq ζ), integral_const_mul,
    integral_gaussianPDFReal_eq_one ζ one_ne_zero, mul_one]

/-- The natural parameter domain of the coordinate-free 1D Gaussian location family is all of
`ℝ`. -/
theorem euclidNatDomain_gaussianLoc :
    euclidNatDomain volume gaussianLocCarrier (id : ℝ → ℝ) = Set.univ := by
  ext ζ; simp only [mem_euclidNatDomain_iff, mem_univ, iff_true]
  refine ⟨?_, by rw [euclidPartitionFn_gaussianLoc]; exact Real.exp_pos _⟩
  rw [funext (gaussianLoc_euclidExpIntegrand_eq ζ)]
  exact (integrable_gaussianPDFReal ζ 1).const_mul _

/-- The log-partition function of the coordinate-free 1D Gaussian location family is `ζ ^ 2 / 2`. -/
theorem euclidLogPartition_gaussianLoc (ζ : ℝ) :
    euclidLogPartition volume gaussianLocCarrier (id : ℝ → ℝ) ζ = ζ ^ 2 / 2 := by
  rw [euclidLogPartition_apply, euclidPartitionFn_gaussianLoc, Real.log_exp]

/-- The density of the coordinate-free 1D Gaussian location family at `ζ` is
`gaussianPDFReal ζ 1`. -/
theorem euclidExpPDF_gaussianLoc (ζ y : ℝ) :
    euclidExpPDF volume gaussianLocCarrier (id : ℝ → ℝ) ζ y = gaussianPDFReal ζ 1 y := by
  rw [euclidExpPDF_apply, euclidLogPartition_gaussianLoc, Real.exp_sub, ← mul_div_assoc]
  have h := gaussianLoc_euclidExpIntegrand_eq ζ y
  rw [euclidExpIntegrand_apply] at h
  rw [h, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- The mean parameter map of the coordinate-free 1D Gaussian location family is the identity. -/
theorem euclidExpMean_gaussianLoc :
    euclidExpMean volume gaussianLocCarrier (id : ℝ → ℝ) = id := by
  ext ζ
  rw [euclidExpMean_apply, id_eq]
  have hpdf : (fun y : ℝ ↦ euclidExpPDF volume gaussianLocCarrier (id : ℝ → ℝ) ζ y •
      (id : ℝ → ℝ) y) = fun y : ℝ ↦ gaussianPDFReal ζ 1 y * y := by
    ext y; rw [euclidExpPDF_gaussianLoc, id_eq, smul_eq_mul]
  rw [hpdf]
  have h_id := integral_id_gaussianReal (μ := ζ) (v := (1 : NNReal))
  rw [gaussianReal_of_var_ne_zero ζ one_ne_zero, gaussianPDF_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDFReal ζ 1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h_id
  simpa only [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ζ 1 _), smul_eq_mul, id_eq] using h_id

/-- The coordinate-free 1D Gaussian location family is non-degenerate. -/
theorem isNonDegenerateExpFamily_gaussianLoc :
    IsNonDegenerateExpFamily volume gaussianLocCarrier (id : ℝ → ℝ) := by
  refine ⟨inferInstance, ?_, ?_, measurable_id, ?_⟩
  · rw [gaussianLocCarrier_def]
    exact measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop))
  · intro y; rw [gaussianLocCarrier_apply]; positivity
  · intro u c hae; by_contra hu
    have hsub : {y : ℝ | y ≠ c / u} ⊆ {y : ℝ | ¬ (⟪u, id y⟫ = c)} := by
      intro y hy heq; apply hy
      simp only [id_eq, RCLike.inner_apply, conj_trivial] at heq
      exact eq_div_of_mul_eq hu heq
    have hzero_compl : volume ({c / u}ᶜ : Set ℝ) = 0 := measure_mono_null hsub (ae_iff.mp hae)
    have hzero_univ : volume (Set.univ : Set ℝ) = 0 := by
      rw [(Set.union_compl_self {c / u}).symm]
      exact le_antisymm ((measure_union_le _ _).trans (by simp [hzero_compl])) bot_le
    rw [Real.volume_univ] at hzero_univ; exact ENNReal.top_ne_zero hzero_univ

/-- Non-vacuity witness for the regularized log-ratio maximization equivalence on the 1D
Gaussian location family with Gaussian target density `gaussianPDFReal μ₀ 1`. -/
theorem isMaxOn_euclidRegLogRatioObj_gaussianLoc (μ₀ ζ₀ : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ ζStar : ℝ,
      IsMaxOn (euclidRegLogRatioObj volume gaussianLocCarrier (id : ℝ → ℝ)
        (gaussianPDFReal μ₀ 1) b ζ₀) Set.univ ζStar ∧
      (∀ ζ' : ℝ, IsMaxOn (euclidRegLogRatioObj volume gaussianLocCarrier (id : ℝ → ℝ)
        (gaussianPDFReal μ₀ 1) b ζ₀) Set.univ ζ' → ζ' = ζStar) ∧
      ζStar = (1 / (1 + b)) * μ₀ + (b / (1 + b)) * ζ₀ := by
  have hφ_meas : Measurable (gaussianPDFReal μ₀ 1) := measurable_gaussianPDFReal μ₀ 1
  have hφ_nn : ∀ y, 0 ≤ gaussianPDFReal μ₀ 1 y := gaussianPDFReal_nonneg μ₀ 1
  have hφ_one : ∫ y, gaussianPDFReal μ₀ 1 y ∂volume = 1 :=
    integral_gaussianPDFReal_eq_one μ₀ one_ne_zero
  have hφS_int : Integrable (fun y : ℝ ↦ ‖(id : ℝ → ℝ) y‖ * gaussianPDFReal μ₀ 1 y) volume := by
    have h1 := (integrable_euclidExpPDF_smul_stat isNonDegenerateExpFamily_gaussianLoc.2.1
      (fun y ↦ (isNonDegenerateExpFamily_gaussianLoc.2.2.1 y).le) measurable_id
      (by rw [euclidNatDomain_gaussianLoc, interior_univ]; exact mem_univ μ₀)).norm
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [norm_smul, euclidExpPDF_gaussianLoc, Real.norm_of_nonneg (hφ_nn y), mul_comm]
  have hmean_phi : ∫ y : ℝ, gaussianPDFReal μ₀ 1 y • (id : ℝ → ℝ) y ∂volume = μ₀ := by
    have h := congrFun euclidExpMean_gaussianLoc μ₀
    rw [euclidExpMean_apply, id_eq] at h
    simpa only [euclidExpPDF_gaussianLoc] using h
  set sStar : ℝ := (1 / (1 + b)) * μ₀ + (b / (1 + b)) * ζ₀
  have hs_eq : (1 / (1 + b)) • (∫ y : ℝ, gaussianPDFReal μ₀ 1 y • (id : ℝ → ℝ) y ∂volume) +
      (b / (1 + b)) • euclidExpMean volume gaussianLocCarrier (id : ℝ → ℝ) ζ₀ = sStar := by
    rw [euclidExpMean_gaussianLoc, id_eq, hmean_phi]; simp only [smul_eq_mul, sStar]
  have hs_mem : (1 / (1 + b)) • (∫ y : ℝ, gaussianPDFReal μ₀ 1 y • (id : ℝ → ℝ) y ∂volume) +
      (b / (1 + b)) • euclidExpMean volume gaussianLocCarrier (id : ℝ → ℝ) ζ₀ ∈
      euclidExpMean volume gaussianLocCarrier (id : ℝ → ℝ) '' Set.univ := by
    rw [euclidExpMean_gaussianLoc, Set.image_id]; exact mem_univ _
  obtain ⟨ζStar, ⟨hζStar_mem, hmax⟩, huniq⟩ :=
    existsUnique_isMaxOn_euclidRegLogRatioObj isNonDegenerateExpFamily_gaussianLoc
      isOpen_univ (by rw [euclidNatDomain_gaussianLoc]) (mem_univ ζ₀) hb hφ_meas hφ_nn hφ_one
      hφS_int hs_mem
  have hζStar_eq : ζStar = sStar := by
    have hmean := (isMaxOn_euclidRegLogRatioObj_iff isNonDegenerateExpFamily_gaussianLoc
      isOpen_univ (by rw [euclidNatDomain_gaussianLoc]) (mem_univ ζ₀) hb hφ_meas hφ_nn hφ_one
      hφS_int hζStar_mem).mp hmax
    rw [hs_eq, euclidExpMean_gaussianLoc, id_eq] at hmean; exact hmean
  exact ⟨ζStar, hmax, fun ζ' hmax' ↦ huniq ζ' ⟨mem_univ ζ', hmax'⟩, hζStar_eq⟩

end GaussianWitness

end ProbabilityTheory
