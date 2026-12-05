module

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Dynamics.FixedPoints.OstrowskiStability
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Multivariate Hawkes Parameter Spaces, Branching Matrices, and Norms

Foundational parameter-space and norm API for finite-range multivariate linear and rectified
(ReLU) Hawkes processes indexed by an arbitrary finite mark space `ι`.

## Main declarations

- `ProbabilityTheory.hawkesBranchingMatrix`, `ProbabilityTheory.hawkesPosBranchingMatrix`:
  integrated interaction and positive-part branching matrices on `[0, A]`.
- `ProbabilityTheory.norm_eigenvalue_le_maxColL1Norm`,
  `ProbabilityTheory.realMatrixSpectralRadius_le_maxColL1Norm`,
  `ProbabilityTheory.realMatrixSpectralRadius_lt_one_of_maxColL1Norm_lt_one`:
  upper bounds on complex eigenvalues and the spectral radius of a real square matrix in terms of
  the canonical column-sum $\ell_1$ matrix operator norm `Matrix.maxColL1Norm`.
- `ProbabilityTheory.hawkesSupportSet`, `ProbabilityTheory.hawkesLinearKernelSet`,
  `ProbabilityTheory.hawkesReluKernelSet`, `ProbabilityTheory.hawkesLinearParamSet`,
  `ProbabilityTheory.hawkesReluParamSet`, `ProbabilityTheory.hawkesReluSubcritParamSet`:
  canonical kernel and parameter sets for linear, rectified, and entrywise-subcritical rectified
  multivariate Hawkes models, together with inclusion, non-vacuity, and inhibitory-separation
  theorems.
- `ProbabilityTheory.hawkesParamL1Norm`, `ProbabilityTheory.hawkesParamL2NormSq`,
  `ProbabilityTheory.hawkesParamL2Norm`, `ProbabilityTheory.hawkesParamELinfNorm`,
  `ProbabilityTheory.hawkesParamLinfNorm`, `ProbabilityTheory.hawkesWeightedL2NormSq`,
  `ProbabilityTheory.hawkesWeightedL2NormSq_equiv_l2NormSq`:
  $L^1$, $L^2$, extended and real-valued $L^\infty$, and weighted $L^2$ parameter norms and norm
  equivalence.
- `ProbabilityTheory.hawkesEntryMul`, `ProbabilityTheory.hawkesEntryDiv`,
  `ProbabilityTheory.hawkesEntryComp`:
  entrywise algebraic and compositional operations on matrix-valued interaction kernels.
-/

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

public section

/-! ### Entrywise matrix-function operations -/

/-- Entrywise product of two matrix-valued interaction kernels. -/
def hawkesEntryMul {ι : Type*} (h₁ h₂ : ι → ι → ℝ → ℝ) : ι → ι → ℝ → ℝ :=
  fun l k x ↦ h₁ l k x * h₂ l k x

/-- Definitional unfolding of `hawkesEntryMul`. -/
theorem hawkesEntryMul_def {ι : Type*} (h₁ h₂ : ι → ι → ℝ → ℝ) :
    hawkesEntryMul h₁ h₂ = fun l k x ↦ h₁ l k x * h₂ l k x := by rfl

/-- Evaluation of `hawkesEntryMul` at indices `(l, k)` and lag `x`. -/
@[simp] theorem hawkesEntryMul_apply {ι : Type*} (h₁ h₂ : ι → ι → ℝ → ℝ) (l k : ι) (x : ℝ) :
    hawkesEntryMul h₁ h₂ l k x = h₁ l k x * h₂ l k x := by rfl

/-- Commutativity of `hawkesEntryMul`. -/
theorem hawkesEntryMul_comm {ι : Type*} (h₁ h₂ : ι → ι → ℝ → ℝ) :
    hawkesEntryMul h₁ h₂ = hawkesEntryMul h₂ h₁ := by
  ext l k x
  exact mul_comm _ _

/-- Entrywise quotient of two matrix-valued interaction kernels. -/
noncomputable def hawkesEntryDiv {ι : Type*} (h₁ h₂ : ι → ι → ℝ → ℝ) : ι → ι → ℝ → ℝ :=
  fun l k x ↦ h₁ l k x / h₂ l k x

/-- Definitional unfolding of `hawkesEntryDiv`. -/
theorem hawkesEntryDiv_def {ι : Type*} (h₁ h₂ : ι → ι → ℝ → ℝ) :
    hawkesEntryDiv h₁ h₂ = fun l k x ↦ h₁ l k x / h₂ l k x := by rfl

/-- Evaluation of `hawkesEntryDiv` at indices `(l, k)` and lag `x`. -/
@[simp] theorem hawkesEntryDiv_apply {ι : Type*} (h₁ h₂ : ι → ι → ℝ → ℝ) (l k : ι) (x : ℝ) :
    hawkesEntryDiv h₁ h₂ l k x = h₁ l k x / h₂ l k x := by rfl

/-- Entrywise post-composition of a matrix-valued interaction kernel with a scalar function. -/
def hawkesEntryComp {ι : Type*} (φ : ℝ → ℝ) (h : ι → ι → ℝ → ℝ) : ι → ι → ℝ → ℝ :=
  fun l k x ↦ φ (h l k x)

/-- Definitional unfolding of `hawkesEntryComp`. -/
theorem hawkesEntryComp_def {ι : Type*} (φ : ℝ → ℝ) (h : ι → ι → ℝ → ℝ) :
    hawkesEntryComp φ h = fun l k x ↦ φ (h l k x) := by rfl

/-- Evaluation of `hawkesEntryComp` at indices `(l, k)` and lag `x`. -/
@[simp] theorem hawkesEntryComp_apply {ι : Type*} (φ : ℝ → ℝ) (h : ι → ι → ℝ → ℝ) (l k : ι)
    (x : ℝ) : hawkesEntryComp φ h l k x = φ (h l k x) := by rfl

/-- Composition law for `hawkesEntryComp`. -/
theorem hawkesEntryComp_comp {ι : Type*} (φ ψ : ℝ → ℝ) (h : ι → ι → ℝ → ℝ) :
    hawkesEntryComp φ (hawkesEntryComp ψ h) = hawkesEntryComp (φ ∘ ψ) h := by rfl

/-! ### Branching matrices -/

/-- Integrated branching matrix of an interaction kernel `h` on `[0, A]`. -/
noncomputable def hawkesBranchingMatrix {ι : Type*} (A : ℝ) (h : ι → ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun l k ↦ ∫ x in Set.Icc 0 A, h l k x

/-- Definitional unfolding of `hawkesBranchingMatrix`. -/
theorem hawkesBranchingMatrix_def {ι : Type*} (A : ℝ) (h : ι → ι → ℝ → ℝ) :
    hawkesBranchingMatrix A h = Matrix.of fun l k ↦ ∫ x in Set.Icc 0 A, h l k x := by rfl

/-- Entrywise evaluation of `hawkesBranchingMatrix`. -/
@[simp] theorem hawkesBranchingMatrix_apply {ι : Type*} (A : ℝ) (h : ι → ι → ℝ → ℝ) (l k : ι) :
    hawkesBranchingMatrix A h l k = ∫ x in Set.Icc 0 A, h l k x := by rfl

/-- The branching matrix of the zero kernel is the zero matrix. -/
@[simp] theorem hawkesBranchingMatrix_zero {ι : Type*} (A : ℝ) :
    hawkesBranchingMatrix (ι := ι) A 0 = 0 := by ext l k; simp

/-- Every entry of the branching matrix of a non-negative kernel is non-negative. -/
theorem hawkesBranchingMatrix_nonneg {ι : Type*} (A : ℝ) {h : ι → ι → ℝ → ℝ}
    (hh : ∀ l k x, 0 ≤ h l k x) (l k : ι) : 0 ≤ hawkesBranchingMatrix A h l k := by
  rw [hawkesBranchingMatrix_apply]
  exact setIntegral_nonneg measurableSet_Icc fun x _ ↦ hh l k x

/-- Integrated positive-part branching matrix of an interaction kernel `h` on `[0, A]`. -/
noncomputable def hawkesPosBranchingMatrix {ι : Type*} (A : ℝ) (h : ι → ι → ℝ → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun l k ↦ ∫ x in Set.Icc 0 A, max (h l k x) 0

/-- Definitional unfolding of `hawkesPosBranchingMatrix`. -/
theorem hawkesPosBranchingMatrix_def {ι : Type*} (A : ℝ) (h : ι → ι → ℝ → ℝ) :
    hawkesPosBranchingMatrix A h =
      Matrix.of fun l k ↦ ∫ x in Set.Icc 0 A, max (h l k x) 0 := by rfl

/-- Entrywise evaluation of `hawkesPosBranchingMatrix`. -/
@[simp] theorem hawkesPosBranchingMatrix_apply {ι : Type*} (A : ℝ) (h : ι → ι → ℝ → ℝ) (l k : ι) :
    hawkesPosBranchingMatrix A h l k = ∫ x in Set.Icc 0 A, max (h l k x) 0 := by rfl

/-- The positive-part branching matrix equals the branching matrix of `x ↦ max x 0` composed
entrywise with `h`. -/
theorem hawkesPosBranchingMatrix_eq_branchingMatrix_entryComp {ι : Type*} (A : ℝ)
    (h : ι → ι → ℝ → ℝ) :
    hawkesPosBranchingMatrix A h =
      hawkesBranchingMatrix A (hawkesEntryComp (fun x ↦ max x 0) h) := by rfl

/-- The positive-part branching matrix of the zero kernel is the zero matrix. -/
@[simp] theorem hawkesPosBranchingMatrix_zero {ι : Type*} (A : ℝ) :
    hawkesPosBranchingMatrix (ι := ι) A 0 = 0 := by ext l k; simp

/-- Every entry of `hawkesPosBranchingMatrix` is non-negative. -/
theorem hawkesPosBranchingMatrix_nonneg {ι : Type*} (A : ℝ) (h : ι → ι → ℝ → ℝ) (l k : ι) :
    0 ≤ hawkesPosBranchingMatrix A h l k := by
  rw [hawkesPosBranchingMatrix_apply]
  exact setIntegral_nonneg measurableSet_Icc fun x _ ↦ le_max_right _ _

/-- For a non-negative kernel, `hawkesPosBranchingMatrix` agrees with `hawkesBranchingMatrix`. -/
theorem hawkesPosBranchingMatrix_eq_hawkesBranchingMatrix_of_nonneg {ι : Type*} (A : ℝ)
    {h : ι → ι → ℝ → ℝ} (hh : ∀ l k x, 0 ≤ h l k x) :
    hawkesPosBranchingMatrix A h = hawkesBranchingMatrix A h := by
  ext l k; simp [max_eq_left (hh l k _)]

/-- For a non-positive kernel, `hawkesPosBranchingMatrix` vanishes identically. -/
theorem hawkesPosBranchingMatrix_eq_zero_of_nonpos {ι : Type*} (A : ℝ) {h : ι → ι → ℝ → ℝ}
    (hh : ∀ l k x, h l k x ≤ 0) : hawkesPosBranchingMatrix A h = 0 := by
  ext l k; simp [max_eq_right (hh l k _)]

/-! ### Spectral radius bound via column-sum $\ell_1$ operator norm -/

/-- Every complex eigenvalue of a real square matrix has modulus at most its column-sum
$\ell_1$ operator norm `M.maxColL1Norm`. -/
theorem norm_eigenvalue_le_maxColL1Norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) μ) :
    ‖μ‖ ≤ M.maxColL1Norm := by
  rcases hμ.exists_hasEigenvector with ⟨v, hv⟩
  have hv_eq : Matrix.mulVec (M.map Complex.ofReal) v = μ • v := by
    simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
  have hS_pos : 0 < ∑ k : ι, ‖v k‖ := by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ι, v k₀ ≠ 0 := Function.ne_iff.mp hv.2
    exact lt_of_lt_of_le (norm_pos_iff.mpr hk₀)
      (Finset.single_le_sum (fun k _ ↦ norm_nonneg (v k)) (Finset.mem_univ k₀))
  have hmul : ‖μ‖ * ∑ k : ι, ‖v k‖ ≤ M.maxColL1Norm * ∑ k : ι, ‖v k‖ := by
    calc
      ‖μ‖ * ∑ k : ι, ‖v k‖ = ∑ l : ι, ‖μ‖ * ‖v l‖ := by rw [Finset.mul_sum]
      _ = ∑ l : ι, ‖(μ • v) l‖ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [Pi.smul_apply, smul_eq_mul]
      _ = ∑ l : ι, ‖Matrix.mulVec (M.map Complex.ofReal) v l‖ := by rw [hv_eq]
      _ ≤ ∑ l : ι, ∑ k : ι, |M l k| * ‖v k‖ := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [Matrix.mulVec, dotProduct]
        calc
          ‖∑ k : ι, (M.map Complex.ofReal) l k * v k‖
              ≤ ∑ k : ι, ‖(M.map Complex.ofReal) l k * v k‖ := norm_sum_le _ _
          _ = ∑ k : ι, |M l k| * ‖v k‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
      _ = ∑ k : ι, (∑ l : ι, |M l k|) * ‖v k‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul ..).symm
      _ ≤ ∑ k : ι, M.maxColL1Norm * ‖v k‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hcol : ∑ l : ι, |M l k| ≤ M.maxColL1Norm := by
          simpa [Matrix.colL1Norm_def, Real.norm_eq_abs] using Matrix.colL1Norm_le_maxColL1Norm M k
        exact mul_le_mul_of_nonneg_right hcol (norm_nonneg (v k))
      _ = M.maxColL1Norm * ∑ k : ι, ‖v k‖ := by rw [Finset.mul_sum]
  exact le_of_mul_le_mul_right hmul hS_pos

/-- The spectral radius of a real square matrix is bounded above by its column-sum $\ell_1$
operator norm `M.maxColL1Norm`. -/
theorem realMatrixSpectralRadius_le_maxColL1Norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : Dynamics.realMatrixSpectralRadius M ≤ M.maxColL1Norm := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hr : 0 < M.maxColL1Norm + ε :=
    add_pos_of_nonneg_of_pos (Matrix.maxColL1Norm_nonneg M) hε
  exact (Dynamics.realMatrixSpectralRadius_lt_of_forall_eigenvalue_lt hr fun μ hμ ↦
    lt_of_le_of_lt (norm_eigenvalue_le_maxColL1Norm M hμ) (lt_add_of_pos_right _ hε)).le

/-- If the column-sum $\ell_1$ operator norm `M.maxColL1Norm` is strictly less than `1`, then
its spectral radius is strictly less than `1`. -/
theorem realMatrixSpectralRadius_lt_one_of_maxColL1Norm_lt_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.maxColL1Norm < 1) :
    Dynamics.realMatrixSpectralRadius M < 1 :=
  (realMatrixSpectralRadius_le_maxColL1Norm M).trans_lt hM

/-! ### Hawkes kernel and parameter spaces -/

/-- Set of interaction kernels whose entries are supported in `[0, A]`. -/
def hawkesSupportSet (A : ℝ) (ι : Type*) : Set (ι → ι → ℝ → ℝ) :=
  {h | ∀ l k, Function.support (h l k) ⊆ Set.Icc 0 A}

/-- Definitional unfolding of `hawkesSupportSet`. -/
theorem hawkesSupportSet_def (A : ℝ) (ι : Type*) :
    hawkesSupportSet A ι = {h | ∀ l k, Function.support (h l k) ⊆ Set.Icc 0 A} := by rfl

/-- Membership characterization for `hawkesSupportSet`. -/
theorem mem_hawkesSupportSet {A : ℝ} {ι : Type*} {h : ι → ι → ℝ → ℝ} :
    h ∈ hawkesSupportSet A ι ↔ ∀ l k, Function.support (h l k) ⊆ Set.Icc 0 A := by rfl

/-- Set of subcritical integrable non-negative interaction kernels supported in `[0, A]`. -/
def hawkesLinearKernelSet (A : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (ι → ι → ℝ → ℝ) :=
  {h ∈ hawkesSupportSet A ι |
    (∀ l k, IntegrableOn (h l k) (Set.Icc 0 A)) ∧ (∀ l k x, 0 ≤ h l k x) ∧
      Dynamics.realMatrixSpectralRadius (hawkesBranchingMatrix A h) < 1}

/-- Definitional unfolding of `hawkesLinearKernelSet`. -/
theorem hawkesLinearKernelSet_def (A : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    hawkesLinearKernelSet A ι =
      {h ∈ hawkesSupportSet A ι |
        (∀ l k, IntegrableOn (h l k) (Set.Icc 0 A)) ∧ (∀ l k x, 0 ≤ h l k x) ∧
          Dynamics.realMatrixSpectralRadius (hawkesBranchingMatrix A h) < 1} := by rfl

/-- Membership characterization for `hawkesLinearKernelSet`. -/
theorem mem_hawkesLinearKernelSet {A : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ι → ι → ℝ → ℝ} :
    h ∈ hawkesLinearKernelSet A ι ↔
      (∀ l k, Function.support (h l k) ⊆ Set.Icc 0 A) ∧
        (∀ l k, IntegrableOn (h l k) (Set.Icc 0 A)) ∧ (∀ l k x, 0 ≤ h l k x) ∧
        Dynamics.realMatrixSpectralRadius (hawkesBranchingMatrix A h) < 1 := by rfl

/-- Set of signed measurable interaction kernels supported in `[0, A]` with integrable positive
part and positive-part branching matrix spectral radius strictly less than `1`. -/
def hawkesReluKernelSet (A : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (ι → ι → ℝ → ℝ) :=
  {h ∈ hawkesSupportSet A ι |
    (∀ l k, AEStronglyMeasurable (h l k) (volume.restrict (Set.Icc 0 A))) ∧
      (∀ l k, IntegrableOn (fun x ↦ max (h l k x) 0) (Set.Icc 0 A)) ∧
      Dynamics.realMatrixSpectralRadius (hawkesPosBranchingMatrix A h) < 1}

/-- Definitional unfolding of `hawkesReluKernelSet`. -/
theorem hawkesReluKernelSet_def (A : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    hawkesReluKernelSet A ι =
      {h ∈ hawkesSupportSet A ι |
        (∀ l k, AEStronglyMeasurable (h l k) (volume.restrict (Set.Icc 0 A))) ∧
          (∀ l k, IntegrableOn (fun x ↦ max (h l k x) 0) (Set.Icc 0 A)) ∧
          Dynamics.realMatrixSpectralRadius (hawkesPosBranchingMatrix A h) < 1} := by rfl

/-- Membership characterization for `hawkesReluKernelSet`. -/
theorem mem_hawkesReluKernelSet {A : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ι → ι → ℝ → ℝ} :
    h ∈ hawkesReluKernelSet A ι ↔
      (∀ l k, Function.support (h l k) ⊆ Set.Icc 0 A) ∧
        (∀ l k, AEStronglyMeasurable (h l k) (volume.restrict (Set.Icc 0 A))) ∧
        (∀ l k, IntegrableOn (fun x ↦ max (h l k x) 0) (Set.Icc 0 A)) ∧
        Dynamics.realMatrixSpectralRadius (hawkesPosBranchingMatrix A h) < 1 := by rfl

/-- Parameter space of positive baselines and subcritical non-negative linear Hawkes kernels. -/
def hawkesLinearParamSet (A : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set ((ι → ℝ) × (ι → ι → ℝ → ℝ)) :=
  {f | (∀ k, 0 < f.1 k) ∧ f.2 ∈ hawkesLinearKernelSet A ι}

/-- Definitional unfolding of `hawkesLinearParamSet`. -/
theorem hawkesLinearParamSet_def (A : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    hawkesLinearParamSet A ι = {f | (∀ k, 0 < f.1 k) ∧ f.2 ∈ hawkesLinearKernelSet A ι} := by rfl

/-- Membership characterization for `hawkesLinearParamSet`. -/
theorem mem_hawkesLinearParamSet {A : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) × (ι → ι → ℝ → ℝ)} :
    f ∈ hawkesLinearParamSet A ι ↔
      (∀ k, 0 < f.1 k) ∧ (∀ l k, Function.support (f.2 l k) ⊆ Set.Icc 0 A) ∧
        (∀ l k, IntegrableOn (f.2 l k) (Set.Icc 0 A)) ∧ (∀ l k x, 0 ≤ f.2 l k x) ∧
        Dynamics.realMatrixSpectralRadius (hawkesBranchingMatrix A f.2) < 1 := by rfl

/-- Parameter space for rectified (ReLU) multivariate Hawkes models with essential supremum
inhibition strictly dominated by each target baseline intensity. -/
def hawkesReluParamSet (A : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set ((ι → ℝ) × (ι → ι → ℝ → ℝ)) :=
  {f | (∀ k, 0 < f.1 k) ∧ f.2 ∈ hawkesReluKernelSet A ι ∧
    ∀ k l, eLpNorm (fun x ↦ max (-(f.2 l k x)) 0) ⊤ (volume.restrict (Set.Icc 0 A)) <
      ENNReal.ofReal (f.1 k)}

/-- Definitional unfolding of `hawkesReluParamSet`. -/
theorem hawkesReluParamSet_def (A : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    hawkesReluParamSet A ι =
      {f | (∀ k, 0 < f.1 k) ∧ f.2 ∈ hawkesReluKernelSet A ι ∧
        ∀ k l, eLpNorm (fun x ↦ max (-(f.2 l k x)) 0) ⊤ (volume.restrict (Set.Icc 0 A)) <
          ENNReal.ofReal (f.1 k)} := by rfl

/-- Membership characterization for `hawkesReluParamSet`. -/
theorem mem_hawkesReluParamSet {A : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) × (ι → ι → ℝ → ℝ)} :
    f ∈ hawkesReluParamSet A ι ↔
      (∀ k, 0 < f.1 k) ∧
        ((∀ l k, Function.support (f.2 l k) ⊆ Set.Icc 0 A) ∧
          (∀ l k, AEStronglyMeasurable (f.2 l k) (volume.restrict (Set.Icc 0 A))) ∧
          (∀ l k, IntegrableOn (fun x ↦ max (f.2 l k x) 0) (Set.Icc 0 A)) ∧
          Dynamics.realMatrixSpectralRadius (hawkesPosBranchingMatrix A f.2) < 1) ∧
        ∀ k l, eLpNorm (fun x ↦ max (-(f.2 l k x)) 0) ⊤ (volume.restrict (Set.Icc 0 A)) <
          ENNReal.ofReal (f.1 k) := by rfl

/-- Subset of `hawkesReluParamSet` whose positive-part branching matrix has every entry strictly
less than `1`. -/
def hawkesReluSubcritParamSet (A : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set ((ι → ℝ) × (ι → ι → ℝ → ℝ)) :=
  {f ∈ hawkesReluParamSet A ι | ∀ l k, hawkesPosBranchingMatrix A f.2 l k < 1}

/-- Definitional unfolding of `hawkesReluSubcritParamSet`. -/
theorem hawkesReluSubcritParamSet_def (A : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    hawkesReluSubcritParamSet A ι =
      {f ∈ hawkesReluParamSet A ι | ∀ l k, hawkesPosBranchingMatrix A f.2 l k < 1} := by rfl

/-- Membership characterization for `hawkesReluSubcritParamSet`. -/
theorem mem_hawkesReluSubcritParamSet {A : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) × (ι → ι → ℝ → ℝ)} :
    f ∈ hawkesReluSubcritParamSet A ι ↔
      ((∀ k, 0 < f.1 k) ∧
        ((∀ l k, Function.support (f.2 l k) ⊆ Set.Icc 0 A) ∧
          (∀ l k, AEStronglyMeasurable (f.2 l k) (volume.restrict (Set.Icc 0 A))) ∧
          (∀ l k, IntegrableOn (fun x ↦ max (f.2 l k x) 0) (Set.Icc 0 A)) ∧
          Dynamics.realMatrixSpectralRadius (hawkesPosBranchingMatrix A f.2) < 1) ∧
        ∀ k l, eLpNorm (fun x ↦ max (-(f.2 l k x)) 0) ⊤ (volume.restrict (Set.Icc 0 A)) <
          ENNReal.ofReal (f.1 k)) ∧
        ∀ l k, hawkesPosBranchingMatrix A f.2 l k < 1 := by rfl

/-- Every linear Hawkes kernel belongs to the rectified Hawkes kernel set. -/
theorem hawkesLinearKernelSet_subset_reluKernelSet (A : ℝ) (ι : Type*) [Fintype ι]
    [DecidableEq ι] : hawkesLinearKernelSet A ι ⊆ hawkesReluKernelSet A ι := by
  intro h hh
  rcases hh with ⟨hsupp, hint, hnonneg, hρ⟩
  refine ⟨hsupp, fun l k ↦ (hint l k).aestronglyMeasurable, fun l k ↦ ?_, ?_⟩
  · simpa [max_eq_left (hnonneg l k _)] using hint l k
  · rwa [hawkesPosBranchingMatrix_eq_hawkesBranchingMatrix_of_nonneg A hnonneg]

/-- Every linear Hawkes parameter belongs to the rectified Hawkes parameter set. -/
theorem hawkesLinearParamSet_subset_reluParamSet (A : ℝ) (ι : Type*) [Fintype ι]
    [DecidableEq ι] : hawkesLinearParamSet A ι ⊆ hawkesReluParamSet A ι := by
  intro f hf
  rcases hf with ⟨hν, hsupp, hint, hnonneg, hρ⟩
  refine ⟨hν, hawkesLinearKernelSet_subset_reluKernelSet A ι ⟨hsupp, hint, hnonneg, hρ⟩,
    fun k l ↦ ?_⟩
  have hzero : (fun x ↦ max (-(f.2 l k x)) 0) = 0 := by
    ext x
    exact max_eq_right (neg_nonpos.mpr (hnonneg l k x))
  rw [hzero, eLpNorm_zero]
  exact ENNReal.ofReal_pos.mpr (hν k)

/-- The entrywise-subcritical rectified parameter set is contained in `hawkesReluParamSet`. -/
theorem hawkesReluSubcritParamSet_subset_reluParamSet (A : ℝ) (ι : Type*) [Fintype ι]
    [DecidableEq ι] : hawkesReluSubcritParamSet A ι ⊆ hawkesReluParamSet A ι :=
  fun _ hf ↦ hf.1

/-- Any linear Hawkes parameter whose branching matrix has column-sum $\ell_1$ operator norm
strictly less than `1` lies in `hawkesReluSubcritParamSet`. -/
theorem mem_hawkesReluSubcritParamSet_of_l1OpNorm_lt_one {A : ℝ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → ℝ) × (ι → ι → ℝ → ℝ)} (hf : f ∈ hawkesLinearParamSet A ι)
    (hnorm : (hawkesBranchingMatrix A f.2).maxColL1Norm < 1) :
    f ∈ hawkesReluSubcritParamSet A ι := by
  refine ⟨hawkesLinearParamSet_subset_reluParamSet A ι hf, fun l k ↦ ?_⟩
  rcases hf with ⟨_, _, _, hnonneg, _⟩
  rw [hawkesPosBranchingMatrix_eq_hawkesBranchingMatrix_of_nonneg A hnonneg]
  have hentry : hawkesBranchingMatrix A f.2 l k ≤
      (hawkesBranchingMatrix A f.2).colL1Norm k := by
    rw [Matrix.colL1Norm_def]
    exact (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.le.trans
        (Finset.single_le_sum (fun i _ ↦ norm_nonneg (hawkesBranchingMatrix A f.2 i k))
          (Finset.mem_univ l)))
  exact hentry.trans_lt
    ((Matrix.colL1Norm_le_maxColL1Norm (hawkesBranchingMatrix A f.2) k).trans_lt hnorm)

/-- The zero interaction kernel lies in `hawkesLinearKernelSet A ι`. -/
theorem zero_mem_hawkesLinearKernelSet (A : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (0 : ι → ι → ℝ → ℝ) ∈ hawkesLinearKernelSet A ι := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ integrableOn_zero, fun _ _ _ ↦ le_rfl, ?_⟩
  · simp [Function.support_zero]
  · simp [Dynamics.realMatrixSpectralRadius_zero]

/-- Any strictly positive baseline paired with the zero kernel lies in `hawkesLinearParamSet`. -/
theorem const_zero_mem_hawkesLinearParamSet (A : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → ℝ} (hν : ∀ k, 0 < ν k) :
    (ν, (0 : ι → ι → ℝ → ℝ)) ∈ hawkesLinearParamSet A ι :=
  ⟨hν, zero_mem_hawkesLinearKernelSet A ι⟩

/-- Any strictly positive baseline paired with the zero kernel lies in
`hawkesReluSubcritParamSet`. -/
theorem const_zero_mem_hawkesReluSubcritParamSet (A : ℝ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ν : ι → ℝ} (hν : ∀ k, 0 < ν k) :
    (ν, (0 : ι → ι → ℝ → ℝ)) ∈ hawkesReluSubcritParamSet A ι := by
  refine mem_hawkesReluSubcritParamSet_of_l1OpNorm_lt_one
    (const_zero_mem_hawkesLinearParamSet A hν) ?_
  simp

/-- For any nonempty finite mark space `ι` and positive range `A > 0`, there exists an inhibitory
parameter in `hawkesReluParamSet A ι` and `hawkesReluSubcritParamSet A ι` that does not belong to
`hawkesLinearParamSet A ι`. -/
theorem exists_mem_hawkesReluParamSet_not_mem_linearParamSet {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : ℝ} (hA : 0 < A) :
    ∃ f : (ι → ℝ) × (ι → ι → ℝ → ℝ),
      f ∈ hawkesReluParamSet A ι ∧ f ∈ hawkesReluSubcritParamSet A ι ∧
        f ∉ hawkesLinearParamSet A ι := by
  classical
  let ν : ι → ℝ := fun _ ↦ 1
  let h : ι → ι → ℝ → ℝ := fun _ _ ↦ Set.indicator (Set.Icc 0 A) (fun _ ↦ -(1 / 2 : ℝ))
  have hh_nonpos : ∀ l k x, h l k x ≤ 0 := by
    intro l k x
    by_cases hx : x ∈ Set.Icc 0 A <;> simp [h, hx]
  have hpos_mat : hawkesPosBranchingMatrix A h = 0 :=
    hawkesPosBranchingMatrix_eq_zero_of_nonpos A hh_nonpos
  have hrelu : (ν, h) ∈ hawkesReluParamSet A ι := by
    refine ⟨fun _ ↦ zero_lt_one,
      ⟨fun _ _ ↦ Set.support_indicator_subset, fun _ _ ↦
        (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable,
        fun l k ↦ by
          have hpos0 : (fun x ↦ max (h l k x) 0) = 0 := by
            ext x; exact max_eq_right (hh_nonpos l k x)
          rw [hpos0]; exact integrableOn_zero, ?_⟩,
      fun k l ↦ ?_⟩
    · rw [hpos_mat, Dynamics.realMatrixSpectralRadius_zero]
      exact zero_lt_one
    · have hmeas : AEStronglyMeasurable (fun x ↦ max (-(h l k x)) 0)
          (volume.restrict (Set.Icc 0 A)) :=
        (((measurable_const.indicator measurableSet_Icc).neg).max
          measurable_const).aestronglyMeasurable
      have hbd : eLpNorm (fun x ↦ max (-(h l k x)) 0) ⊤ (volume.restrict (Set.Icc 0 A)) ≤
          ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [eLpNorm_exponent_top hmeas]
        refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Set.Icc 0 A <;> simp [h, hx]
      exact lt_of_le_of_lt hbd ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
  have hsubcrit : (ν, h) ∈ hawkesReluSubcritParamSet A ι := by
    refine ⟨hrelu, fun l k ↦ ?_⟩
    rw [hpos_mat]
    simp
  have hnotlin : (ν, h) ∉ hawkesLinearParamSet A ι := by
    intro hlin
    rcases hlin with ⟨_, _, _, hnonneg, _⟩
    obtain ⟨k₀⟩ := ‹Nonempty ι›
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 A := ⟨le_rfl, hA.le⟩
    have hge := hnonneg k₀ k₀ 0
    simp [h, h0mem] at hge
    linarith
  exact ⟨(ν, h), hrelu, hsubcrit, hnotlin⟩

/-! ### Parameter norms and weighted $L^2$ norm -/

/-- $L^1$ norm on multivariate Hawkes parameters `(ν, h)` over `[0, A]`. -/
noncomputable def hawkesParamL1Norm {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : ℝ :=
  (∑ k : ι, |f.1 k|) + ∑ l : ι, ∑ k : ι, ∫ x in Set.Icc 0 A, |f.2 l k x|

/-- Definitional unfolding of `hawkesParamL1Norm`. -/
theorem hawkesParamL1Norm_def {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) :
    hawkesParamL1Norm A f =
      (∑ k : ι, |f.1 k|) + ∑ l : ι, ∑ k : ι, ∫ x in Set.Icc 0 A, |f.2 l k x| := by rfl

/-- Non-negativity of `hawkesParamL1Norm`. -/
theorem hawkesParamL1Norm_nonneg {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : 0 ≤ hawkesParamL1Norm A f := by
  rw [hawkesParamL1Norm_def]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦
      setIntegral_nonneg measurableSet_Icc fun x _ ↦ abs_nonneg _)

/-- The $L^1$ norm of the zero parameter vanishes. -/
@[simp] theorem hawkesParamL1Norm_zero {ι : Type*} [Fintype ι] (A : ℝ) :
    hawkesParamL1Norm (ι := ι) A 0 = 0 := by simp [hawkesParamL1Norm_def]

/-- Squared $L^2$ norm on multivariate Hawkes parameters `(ν, h)` over `[0, A]`. -/
noncomputable def hawkesParamL2NormSq {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : ℝ :=
  (∑ k : ι, (f.1 k) ^ 2) + ∑ l : ι, ∑ k : ι, ∫ x in Set.Icc 0 A, (f.2 l k x) ^ 2

/-- Definitional unfolding of `hawkesParamL2NormSq`. -/
theorem hawkesParamL2NormSq_def {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) :
    hawkesParamL2NormSq A f =
      (∑ k : ι, (f.1 k) ^ 2) + ∑ l : ι, ∑ k : ι, ∫ x in Set.Icc 0 A, (f.2 l k x) ^ 2 := by rfl

/-- Non-negativity of `hawkesParamL2NormSq`. -/
theorem hawkesParamL2NormSq_nonneg {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : 0 ≤ hawkesParamL2NormSq A f := by
  rw [hawkesParamL2NormSq_def]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦
      setIntegral_nonneg measurableSet_Icc fun x _ ↦ sq_nonneg _)

/-- The squared $L^2$ norm of the zero parameter vanishes. -/
@[simp] theorem hawkesParamL2NormSq_zero {ι : Type*} [Fintype ι] (A : ℝ) :
    hawkesParamL2NormSq (ι := ι) A 0 = 0 := by simp [hawkesParamL2NormSq_def]

/-- $L^2$ norm on multivariate Hawkes parameters `(ν, h)` over `[0, A]`. -/
noncomputable def hawkesParamL2Norm {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : ℝ :=
  Real.sqrt (hawkesParamL2NormSq A f)

/-- Definitional unfolding of `hawkesParamL2Norm`. -/
theorem hawkesParamL2Norm_def {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) :
    hawkesParamL2Norm A f = Real.sqrt (hawkesParamL2NormSq A f) := by rfl

/-- Non-negativity of `hawkesParamL2Norm`. -/
theorem hawkesParamL2Norm_nonneg {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : 0 ≤ hawkesParamL2Norm A f := by
  rw [hawkesParamL2Norm_def]; exact Real.sqrt_nonneg _

/-- The $L^2$ norm of the zero parameter vanishes. -/
@[simp] theorem hawkesParamL2Norm_zero {ι : Type*} [Fintype ι] (A : ℝ) :
    hawkesParamL2Norm (ι := ι) A 0 = 0 := by simp [hawkesParamL2Norm_def]

/-- Squaring `hawkesParamL2Norm` recovers `hawkesParamL2NormSq`. -/
theorem hawkesParamL2Norm_sq {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) :
    (hawkesParamL2Norm A f) ^ 2 = hawkesParamL2NormSq A f := by
  rw [hawkesParamL2Norm_def]; exact Real.sq_sqrt (hawkesParamL2NormSq_nonneg A f)

/-- Extended `ℝ≥0∞`-valued $L^\infty$ norm on multivariate Hawkes parameters `(ν, h)` over `[0, A]`,
taking `0` when `ι` is empty. -/
noncomputable def hawkesParamELinfNorm {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : ℝ≥0∞ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    max (Finset.univ.sup' h fun k ↦ ENNReal.ofReal |f.1 k|)
      (Finset.univ.sup' h fun l ↦ Finset.univ.sup' h fun k ↦
        eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A)))
  else 0

/-- Definitional unfolding of `hawkesParamELinfNorm`. -/
theorem hawkesParamELinfNorm_def {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) :
    hawkesParamELinfNorm A f =
      if h : (Finset.univ : Finset ι).Nonempty then
        max (Finset.univ.sup' h fun k ↦ ENNReal.ofReal |f.1 k|)
          (Finset.univ.sup' h fun l ↦ Finset.univ.sup' h fun k ↦
            eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A)))
      else 0 := by rfl

/-- The extended $L^\infty$ norm of the zero parameter vanishes. -/
@[simp] theorem hawkesParamELinfNorm_zero {ι : Type*} [Fintype ι] (A : ℝ) :
    hawkesParamELinfNorm (ι := ι) A 0 = 0 := by
  rw [hawkesParamELinfNorm_def]; split_ifs with h
  · exact le_antisymm (max_le (Finset.sup'_le h _ fun k _ ↦ by simp)
      (Finset.sup'_le h _ fun l _ ↦ Finset.sup'_le h _ fun k _ ↦ by simp)) zero_le
  · rfl

/-- Every baseline coordinate's `ENNReal.ofReal |f.1 k|` is bounded above by
`hawkesParamELinfNorm`. -/
theorem ofReal_abs_bg_le_hawkesParamELinfNorm {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) (k : ι) :
    ENNReal.ofReal |f.1 k| ≤ hawkesParamELinfNorm A f := by
  have h : (Finset.univ : Finset ι).Nonempty := ⟨k, Finset.mem_univ k⟩
  rw [hawkesParamELinfNorm_def]; split_ifs
  exact (Finset.le_sup' (fun j ↦ ENNReal.ofReal |f.1 j|) (Finset.mem_univ k)).trans
    (le_max_left _ _)

/-- Every kernel entry's `eLpNorm ... ⊤` on `[0, A]` is bounded above by
`hawkesParamELinfNorm`. -/
theorem eLpNorm_kernel_le_hawkesParamELinfNorm {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) (l k : ι) :
    eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A)) ≤ hawkesParamELinfNorm A f := by
  have h : (Finset.univ : Finset ι).Nonempty := ⟨l, Finset.mem_univ l⟩
  rw [hawkesParamELinfNorm_def]; split_ifs
  exact ((Finset.le_sup' (fun j ↦ eLpNorm (f.2 l j) ⊤ (volume.restrict (Set.Icc 0 A)))
    (Finset.mem_univ k)).trans (Finset.le_sup' (fun i ↦ Finset.univ.sup' h fun j ↦
      eLpNorm (f.2 i j) ⊤ (volume.restrict (Set.Icc 0 A))) (Finset.mem_univ l))).trans
    (le_max_right _ _)

/-- Characterization of upper bounds on `hawkesParamELinfNorm`. -/
theorem hawkesParamELinfNorm_le_iff {ι : Type*} [Fintype ι] (A : ℝ)
    {f : (ι → ℝ) × (ι → ι → ℝ → ℝ)} {c : ℝ≥0∞} :
    hawkesParamELinfNorm A f ≤ c ↔
      (∀ k : ι, ENNReal.ofReal |f.1 k| ≤ c) ∧
        ∀ l k : ι, eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A)) ≤ c := by
  rw [hawkesParamELinfNorm_def]; split_ifs with h
  · simp [max_le_iff, Finset.sup'_le_iff]
  · exact ⟨fun _ ↦ ⟨fun k ↦ False.elim (h ⟨k, Finset.mem_univ k⟩),
      fun l _ ↦ False.elim (h ⟨l, Finset.mem_univ l⟩)⟩, fun _ ↦ zero_le⟩

/-- Real-valued $L^\infty$ norm on multivariate Hawkes parameters `(ν, h)` over `[0, A]`, taking
`0` when `ι` is empty; equal to `(hawkesParamELinfNorm A f).toReal` when all kernels are
essentially bounded. -/
noncomputable def hawkesParamLinfNorm {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    max (Finset.univ.sup' h fun k ↦ |f.1 k|)
      (Finset.univ.sup' h fun l ↦ Finset.univ.sup' h fun k ↦
        (eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))).toReal)
  else 0

/-- Definitional unfolding of `hawkesParamLinfNorm`. -/
theorem hawkesParamLinfNorm_def {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) :
    hawkesParamLinfNorm A f =
      if h : (Finset.univ : Finset ι).Nonempty then
        max (Finset.univ.sup' h fun k ↦ |f.1 k|)
          (Finset.univ.sup' h fun l ↦ Finset.univ.sup' h fun k ↦
            (eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))).toReal)
      else 0 := by rfl

/-- Non-negativity of `hawkesParamLinfNorm`. -/
theorem hawkesParamLinfNorm_nonneg {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : 0 ≤ hawkesParamLinfNorm A f := by
  rw [hawkesParamLinfNorm_def]; split_ifs with h
  · rcases h with ⟨k, hk⟩
    exact le_trans (abs_nonneg (f.1 k))
      ((Finset.le_sup' (fun j ↦ |f.1 j|) hk).trans (le_max_left _ _))
  · exact le_rfl

/-- The $L^\infty$ norm of the zero parameter vanishes. -/
@[simp] theorem hawkesParamLinfNorm_zero {ι : Type*} [Fintype ι] (A : ℝ) :
    hawkesParamLinfNorm (ι := ι) A 0 = 0 := by
  rw [hawkesParamLinfNorm_def]; split_ifs with h
  · refine le_antisymm (max_le (Finset.sup'_le h _ fun k _ ↦ by simp)
      (Finset.sup'_le h _ fun l _ ↦ Finset.sup'_le h _ fun k _ ↦ by simp)) ?_
    rcases h with ⟨k, hk⟩
    exact le_trans (abs_nonneg _)
      ((Finset.le_sup' (fun j ↦ |((0 : (ι → ℝ) × (ι → ι → ℝ → ℝ)).1 j)|) hk).trans
        (le_max_left _ _))
  · rfl

private lemma sup'_toReal_eq {β : Type*} (s : Finset β) (h : s.Nonempty)
    (g : β → ℝ≥0∞) (hg : ∀ b ∈ s, g b ≠ ∞) :
    (s.sup' h g).toReal = s.sup' h (fun b ↦ (g b).toReal) := by
  have hnonneg : 0 ≤ s.sup' h (fun b ↦ (g b).toReal) := by
    rcases h with ⟨b, hb⟩
    exact ENNReal.toReal_nonneg.trans (Finset.le_sup' (fun x ↦ (g x).toReal) hb)
  have hsup_fin : s.sup' h g ≠ ∞ := by
    intro htop
    have hle : s.sup' h g ≤ ENNReal.ofReal (s.sup' h fun b ↦ (g b).toReal) :=
      Finset.sup'_le h _ fun b hb ↦
        (ENNReal.le_ofReal_iff_toReal_le (hg b hb) hnonneg).mpr
          (Finset.le_sup' (fun x ↦ (g x).toReal) hb)
    exact ENNReal.ofReal_ne_top (top_le_iff.mp (htop ▸ hle))
  refine le_antisymm ?_ (Finset.sup'_le h _ fun b hb ↦
    ENNReal.toReal_mono hsup_fin (Finset.le_sup' g hb))
  refine ENNReal.toReal_le_of_le_ofReal hnonneg (Finset.sup'_le h _ fun b hb ↦ ?_)
  exact (ENNReal.le_ofReal_iff_toReal_le (hg b hb) hnonneg).mpr
    (Finset.le_sup' (fun x ↦ (g x).toReal) hb)

/-- Relation between `hawkesParamLinfNorm` and `(hawkesParamELinfNorm A f).toReal` for
essentially bounded kernels. -/
theorem hawkesParamLinfNorm_eq_toReal_hawkesParamELinfNorm {ι : Type*} [Fintype ι] (A : ℝ)
    {f : (ι → ℝ) × (ι → ι → ℝ → ℝ)}
    (hfin : ∀ l k : ι, eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A)) ≠ ⊤) :
    hawkesParamLinfNorm A f = (hawkesParamELinfNorm A f).toReal := by
  rw [hawkesParamLinfNorm_def, hawkesParamELinfNorm_def]; split_ifs with h
  · have hbg_fin : ∀ k ∈ Finset.univ, ENNReal.ofReal |f.1 k| ≠ ⊤ :=
      fun _ _ ↦ ENNReal.ofReal_ne_top
    have hk_fin : ∀ l ∈ Finset.univ,
        (Finset.univ.sup' h fun k ↦ eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))) ≠ ⊤ := by
      intro l _ htop
      have hle : Finset.univ.sup' h
          (fun k ↦ eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))) ≤
          ENNReal.ofReal (Finset.univ.sup' h fun k ↦
            (eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) :=
        Finset.sup'_le h _ fun k hk ↦
          (ENNReal.le_ofReal_iff_toReal_le (hfin l k)
            (ENNReal.toReal_nonneg.trans (Finset.le_sup' (fun j ↦
              (eLpNorm (f.2 l j) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) hk))).mpr
            (Finset.le_sup' (fun j ↦
              (eLpNorm (f.2 l j) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) hk)
      exact ENNReal.ofReal_ne_top (top_le_iff.mp (htop ▸ hle))
    have hbg_sup_fin : (Finset.univ.sup' h fun k ↦ ENNReal.ofReal |f.1 k|) ≠ ⊤ := by
      intro htop
      have hle : (Finset.univ.sup' h fun k ↦ ENNReal.ofReal |f.1 k|) ≤
          ENNReal.ofReal (Finset.univ.sup' h fun k ↦ |f.1 k|) :=
        Finset.sup'_le h _ fun k hk ↦ ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun j ↦ |f.1 j|) hk)
      exact ENNReal.ofReal_ne_top (top_le_iff.mp (htop ▸ hle))
    have hker_sup_fin : (Finset.univ.sup' h fun l ↦ Finset.univ.sup' h fun k ↦
        eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))) ≠ ⊤ := by
      intro htop
      have hle : (Finset.univ.sup' h fun l ↦ Finset.univ.sup' h fun k ↦
          eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))) ≤
          ENNReal.ofReal (Finset.univ.sup' h fun l ↦ Finset.univ.sup' h fun k ↦
            (eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) :=
        Finset.sup'_le h _ fun l hl ↦ Finset.sup'_le h _ fun k hk ↦
          (ENNReal.le_ofReal_iff_toReal_le (hfin l k)
            (ENNReal.toReal_nonneg.trans ((Finset.le_sup' (fun j ↦
              (eLpNorm (f.2 l j) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) hk).trans
              (Finset.le_sup' (fun i ↦ Finset.univ.sup' h fun j ↦
                (eLpNorm (f.2 i j) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) hl)))).mpr
            ((Finset.le_sup' (fun j ↦
              (eLpNorm (f.2 l j) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) hk).trans
              (Finset.le_sup' (fun i ↦ Finset.univ.sup' h fun j ↦
                (eLpNorm (f.2 i j) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) hl))
      exact ENNReal.ofReal_ne_top (top_le_iff.mp (htop ▸ hle))
    rw [ENNReal.toReal_max hbg_sup_fin hker_sup_fin, sup'_toReal_eq _ h _ hbg_fin,
      sup'_toReal_eq _ h _ hk_fin]
    congr 1
    · exact Finset.sup'_congr h rfl fun k _ ↦ (ENNReal.toReal_ofReal (abs_nonneg _)).symm
    · exact Finset.sup'_congr h rfl fun l _ ↦
        (sup'_toReal_eq _ h _ fun k _ ↦ hfin l k).symm
  · simp

/-- Every baseline coordinate's absolute value is bounded above by `hawkesParamLinfNorm`. -/
theorem abs_bg_le_hawkesParamLinfNorm {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) (k : ι) : |f.1 k| ≤ hawkesParamLinfNorm A f := by
  have h : (Finset.univ : Finset ι).Nonempty := ⟨k, Finset.mem_univ k⟩
  rw [hawkesParamLinfNorm_def]; split_ifs
  exact (Finset.le_sup' (fun j ↦ |f.1 j|) (Finset.mem_univ k)).trans (le_max_left _ _)

/-- Every kernel entry's essential supremum on `[0, A]` is bounded above by
`hawkesParamLinfNorm`. -/
theorem eLpNorm_kernel_toReal_le_hawkesParamLinfNorm {ι : Type*} [Fintype ι] (A : ℝ)
    (f : (ι → ℝ) × (ι → ι → ℝ → ℝ)) (l k : ι) :
    (eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))).toReal ≤ hawkesParamLinfNorm A f := by
  have h : (Finset.univ : Finset ι).Nonempty := ⟨l, Finset.mem_univ l⟩
  rw [hawkesParamLinfNorm_def]; split_ifs
  exact ((Finset.le_sup' (fun j ↦ (eLpNorm (f.2 l j) ⊤ (volume.restrict (Set.Icc 0 A))).toReal)
    (Finset.mem_univ k)).trans (Finset.le_sup' (fun i ↦ Finset.univ.sup' h fun j ↦
      (eLpNorm (f.2 i j) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) (Finset.mem_univ l))).trans
    (le_max_right _ _)

/-- Characterization of upper bounds on `hawkesParamLinfNorm` for essentially bounded kernels
and non-negative thresholds. -/
theorem hawkesParamLinfNorm_le_iff {ι : Type*} [Fintype ι] (A : ℝ)
    {f : (ι → ℝ) × (ι → ι → ℝ → ℝ)}
    (hfin : ∀ l k : ι, eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A)) ≠ ⊤)
    {c : ℝ} (hc : 0 ≤ c) :
    hawkesParamLinfNorm A f ≤ c ↔
      (∀ k : ι, |f.1 k| ≤ c) ∧
        ∀ l k : ι, eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A)) ≤ ENNReal.ofReal c := by
  rw [hawkesParamLinfNorm_eq_toReal_hawkesParamELinfNorm A hfin]
  have hnorm_fin : hawkesParamELinfNorm A f ≠ ⊤ := by
    rw [hawkesParamELinfNorm_def]; split_ifs with h
    · intro htop
      have hle : max (Finset.univ.sup' h fun k ↦ ENNReal.ofReal |f.1 k|)
          (Finset.univ.sup' h fun l ↦ Finset.univ.sup' h fun k ↦
            eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))) ≤
          ENNReal.ofReal (max (Finset.univ.sup' h fun k ↦ |f.1 k|)
            (Finset.univ.sup' h fun l ↦ Finset.univ.sup' h fun k ↦
              (eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))).toReal)) := by
        refine max_le (Finset.sup'_le h _ fun k hk ↦ ENNReal.ofReal_le_ofReal
            ((Finset.le_sup' (fun j ↦ |f.1 j|) hk).trans (le_max_left _ _)))
          (Finset.sup'_le h _ fun l hl ↦ Finset.sup'_le h _ fun k hk ↦ ?_)
        have hnonneg : 0 ≤ max (Finset.univ.sup' h fun k ↦ |f.1 k|)
            (Finset.univ.sup' h fun l ↦ Finset.univ.sup' h fun k ↦
              (eLpNorm (f.2 l k) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) :=
          (abs_nonneg (f.1 l)).trans
            ((Finset.le_sup' (fun j ↦ |f.1 j|) hl).trans (le_max_left _ _))
        exact (ENNReal.le_ofReal_iff_toReal_le (hfin l k) hnonneg).mpr
          (((Finset.le_sup' (fun j ↦
            (eLpNorm (f.2 l j) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) hk).trans
            (Finset.le_sup' (fun i ↦ Finset.univ.sup' h fun j ↦
              (eLpNorm (f.2 i j) ⊤ (volume.restrict (Set.Icc 0 A))).toReal) hl)).trans
            (le_max_right _ _))
      exact ENNReal.ofReal_ne_top (top_le_iff.mp (htop ▸ hle))
    · simp
  rw [← ENNReal.le_ofReal_iff_toReal_le hnorm_fin hc, hawkesParamELinfNorm_le_iff]
  simp only [ENNReal.ofReal_le_ofReal_iff hc]

/-- Squared weighted $L^2$ norm of a perturbation `v` relative to a reference parameter `f0`
over `[0, A]`. -/
noncomputable def hawkesWeightedL2NormSq {ι : Type*} [Fintype ι] (A : ℝ)
    (f0 v : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : ℝ :=
  (∑ k : ι, (v.1 k) ^ 2) +
    ∑ l : ι, ∑ k : ι, ∫ x in Set.Icc 0 A, (v.2 l k x) ^ 2 / (f0.1 k + f0.2 l k x)

/-- Definitional unfolding of `hawkesWeightedL2NormSq`. -/
theorem hawkesWeightedL2NormSq_def {ι : Type*} [Fintype ι] (A : ℝ)
    (f0 v : (ι → ℝ) × (ι → ι → ℝ → ℝ)) :
    hawkesWeightedL2NormSq A f0 v =
      (∑ k : ι, (v.1 k) ^ 2) +
        ∑ l : ι, ∑ k : ι, ∫ x in Set.Icc 0 A, (v.2 l k x) ^ 2 / (f0.1 k + f0.2 l k x) := by rfl

/-- The squared weighted $L^2$ norm of the zero perturbation vanishes. -/
@[simp] theorem hawkesWeightedL2NormSq_zero_right {ι : Type*} [Fintype ι] (A : ℝ)
    (f0 : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : hawkesWeightedL2NormSq A f0 0 = 0 := by
  simp [hawkesWeightedL2NormSq_def]

/-- Non-negativity of `hawkesWeightedL2NormSq` when the weight denominator `f0.1 k + f0.2 l k x`
is non-negative on `[0, A]`. -/
theorem hawkesWeightedL2NormSq_nonneg {ι : Type*} [Fintype ι] (A : ℝ)
    {f0 : (ι → ℝ) × (ι → ι → ℝ → ℝ)}
    (hf0 : ∀ l k x, x ∈ Set.Icc 0 A → 0 ≤ f0.1 k + f0.2 l k x)
    (v : (ι → ℝ) × (ι → ι → ℝ → ℝ)) : 0 ≤ hawkesWeightedL2NormSq A f0 v := by
  rw [hawkesWeightedL2NormSq_def]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦
      setIntegral_nonneg measurableSet_Icc fun x hx ↦ div_nonneg (sq_nonneg _) (hf0 l k x hx))

/-- Lower bound on `hawkesWeightedL2NormSq` in terms of `hawkesParamL2NormSq` when the weight
denominator is positive and bounded above by `c₂` on `[0, A]`. -/
theorem le_hawkesWeightedL2NormSq_of_upper_bound {ι : Type*} [Fintype ι] (A : ℝ)
    {f0 v : (ι → ℝ) × (ι → ι → ℝ → ℝ)} {c₂ : ℝ}
    (hpos : ∀ l k x, x ∈ Set.Icc 0 A → 0 < f0.1 k + f0.2 l k x)
    (hupper : ∀ l k x, x ∈ Set.Icc 0 A → f0.1 k + f0.2 l k x ≤ c₂)
    (hint : ∀ l k, IntegrableOn (fun x ↦ (v.2 l k x) ^ 2) (Set.Icc 0 A))
    (hint_w : ∀ l k,
      IntegrableOn (fun x ↦ (v.2 l k x) ^ 2 / (f0.1 k + f0.2 l k x)) (Set.Icc 0 A)) :
    min 1 c₂⁻¹ * hawkesParamL2NormSq A v ≤ hawkesWeightedL2NormSq A f0 v := by
  rw [hawkesParamL2NormSq_def, hawkesWeightedL2NormSq_def, mul_add]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (setIntegral_nonneg measurableSet_Icc fun x _ ↦ sq_nonneg _)).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hint l k).const_mul c₂⁻¹) (hint_w l k) measurableSet_Icc
      fun x hx ↦ ?_
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hpos l k x hx) (hupper l k x hx)

/-- Upper bound on `hawkesWeightedL2NormSq` in terms of `hawkesParamL2NormSq` when the weight
denominator is bounded below by `c₁ > 0` on `[0, A]`. -/
theorem hawkesWeightedL2NormSq_le_of_lower_bound {ι : Type*} [Fintype ι] (A : ℝ)
    {f0 v : (ι → ℝ) × (ι → ι → ℝ → ℝ)} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlower : ∀ l k x, x ∈ Set.Icc 0 A → c₁ ≤ f0.1 k + f0.2 l k x)
    (hint : ∀ l k, IntegrableOn (fun x ↦ (v.2 l k x) ^ 2) (Set.Icc 0 A))
    (hint_w : ∀ l k,
      IntegrableOn (fun x ↦ (v.2 l k x) ^ 2 / (f0.1 k + f0.2 l k x)) (Set.Icc 0 A)) :
    hawkesWeightedL2NormSq A f0 v ≤ max 1 c₁⁻¹ * hawkesParamL2NormSq A v := by
  rw [hawkesParamL2NormSq_def, hawkesWeightedL2NormSq_def, mul_add]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (setIntegral_nonneg measurableSet_Icc fun x _ ↦ sq_nonneg _))
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_w l k) ((hint l k).const_mul c₁⁻¹) measurableSet_Icc
      fun x hx ↦ ?_
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hc₁ (hlower l k x hx)

/-- Uniform equivalence between `hawkesWeightedL2NormSq` and `hawkesParamL2NormSq` when `f0` has
strictly positive baseline `f0.1 k > 0` and measurable, non-negative, uniformly bounded kernel
`0 ≤ f0.2 l k x ≤ M` on `[0, A]`. -/
theorem hawkesWeightedL2NormSq_equiv_l2NormSq {ι : Type*} [Fintype ι] (A M : ℝ)
    {f0 : (ι → ℝ) × (ι → ι → ℝ → ℝ)}
    (hν : ∀ k : ι, 0 < f0.1 k)
    (hh_nonneg : ∀ l k x, x ∈ Set.Icc 0 A → 0 ≤ f0.2 l k x)
    (hh_upper : ∀ l k x, x ∈ Set.Icc 0 A → f0.2 l k x ≤ M)
    (hh_meas : ∀ l k, AEStronglyMeasurable (f0.2 l k) (volume.restrict (Set.Icc 0 A))) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ v : (ι → ℝ) × (ι → ι → ℝ → ℝ),
        (∀ l k, IntegrableOn (fun x ↦ (v.2 l k x) ^ 2) (Set.Icc 0 A)) →
        c₁ * hawkesParamL2NormSq A v ≤ hawkesWeightedL2NormSq A f0 v ∧
          hawkesWeightedL2NormSq A f0 v ≤ c₂ * hawkesParamL2NormSq A v := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let νMin : ℝ := Finset.univ.inf' hne f0.1
    let νMax : ℝ := Finset.univ.sup' hne f0.1
    have hνMin_pos : 0 < νMin := (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hν k
    have hνMax_pos : 0 < νMax := by
      rcases hne with ⟨k, hk⟩; exact lt_of_lt_of_le (hν k) (Finset.le_sup' f0.1 hk)
    let uBound : ℝ := νMax + max M 0
    have huBound_pos : 0 < uBound := add_pos_of_pos_of_nonneg hνMax_pos (le_max_right M 0)
    have hlower : ∀ l k x, x ∈ Set.Icc 0 A → νMin ≤ f0.1 k + f0.2 l k x := fun l k x hx ↦
      (Finset.inf'_le f0.1 (Finset.mem_univ k)).trans
        (le_add_of_nonneg_right (hh_nonneg l k x hx))
    have hupper : ∀ l k x, x ∈ Set.Icc 0 A → f0.1 k + f0.2 l k x ≤ uBound := fun l k x hx ↦
      add_le_add (Finset.le_sup' f0.1 (Finset.mem_univ k))
        ((hh_upper l k x hx).trans (le_max_left M 0))
    refine ⟨min 1 uBound⁻¹, max 1 νMin⁻¹, lt_min zero_lt_one (inv_pos.mpr huBound_pos),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun v hint ↦ ?_⟩
    have hint_w : ∀ l k,
        IntegrableOn (fun x ↦ (v.2 l k x) ^ 2 / (f0.1 k + f0.2 l k x)) (Set.Icc 0 A) := by
      intro l k
      have hmeas_w : AEStronglyMeasurable
          (fun x ↦ (v.2 l k x) ^ 2 / (f0.1 k + f0.2 l k x)) (volume.restrict (Set.Icc 0 A)) :=
        ((hint l k).aestronglyMeasurable.aemeasurable.div
          (aemeasurable_const.add (hh_meas l k).aemeasurable)).aestronglyMeasurable
      refine ((hint l k).const_mul νMin⁻¹).mono' hmeas_w ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hden_pos : 0 < f0.1 k + f0.2 l k x := lt_of_lt_of_le hνMin_pos (hlower l k x hx)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hνMin_pos (hlower l k x hx)
    exact ⟨le_hawkesWeightedL2NormSq_of_upper_bound A
        (fun l k x hx ↦ lt_of_lt_of_le hνMin_pos (hlower l k x hx)) hupper hint hint_w,
      hawkesWeightedL2NormSq_le_of_lower_bound A hνMin_pos hlower hint hint_w⟩
  · have : IsEmpty ι := ⟨fun k ↦ hne ⟨k, Finset.mem_univ k⟩⟩
    exact ⟨1, 1, zero_lt_one, zero_lt_one, fun v _ ↦ by
      simp [hawkesParamL2NormSq_def, hawkesWeightedL2NormSq_def]⟩

end

end ProbabilityTheory
