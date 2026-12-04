module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Probability.Distributions.MatrixNormal.PDF
public import TauCeti.Topology.Instances.Matrix

import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Matrix-Variate Normal Moments, Vectorization, Log-Densities, and Independent Stacking

Reusable moment, vectorization, quadratic-trace, log-density, mode, and independent addition and
block-stacking theorems for the matrix-variate normal distribution
`TauCeti.Probability.matrixNormalMeasure` (Gupta and Nagar, *Matrix Variate Distributions*,
Chapter 2).

Working under the entrywise matrix Banach-space structure `Matrix.Norms.Elementwise` (whose induced
topology and Borel structure coincide definitionally with the product topology and Borel structure
of `Matrix ι κ ℝ`), we establish:
1. Bochner integrability and matrix expectation `∫ X, X ∂matrixNormalMeasure M U V = M` for all
   parameters (including the Dirac fallback outside the positive-semidefinite cone), together with
   weighted and unweighted centered and uncentered second-moment Gram matrix identities
   `∫ X, (X - M) * A * (X - M)ᵀ ∂matrixNormalMeasure M U V = (A * V).trace • U` and
   `∫ X, (X - M)ᵀ * B * (X - M) ∂matrixNormalMeasure M U V = (B * U).trace • V`, and
   trace-normalized covariance recovery;
2. row-stacking vectorization `X ↦ WithLp.toLp 2 Xᵀ.vec` pushing `matrixNormalMeasure M U V` to
   `multivariateGaussian (WithLp.toLp 2 Mᵀ.vec) (U ⊗ₖ V)`, and column- and row-stacked Kronecker
   quadratic-form representations, nonnegativity, and definiteness of the Mahalanobis trace
   `(U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace`;
3. the exact log-density formula `log_matrixNormalPDFReal_of_posDef` and global strict mode of
   `matrixNormalPDFReal M U V` at `X = M` for positive-definite `U` and `V`;
4. measure convolution and `HasLaw` closure under independent matrix addition (with shared column or
   shared row covariance) and independent row-block (`Matrix.fromRows`) and column-block
   (`Matrix.fromCols`) concatenation.

## Main declarations

- `PaperLib.ProbabilityTheory.integrable_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.integral_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.HasLaw.integrable_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.HasLaw.integral_matrixNormalMeasure`:
  Bochner integrability and matrix mean.
- `PaperLib.ProbabilityTheory.integrable_sub_mul_mul_transpose_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.integral_sub_mul_mul_transpose_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.integral_transpose_mul_mul_sub_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.integral_sub_mul_transpose_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.integral_transpose_mul_sub_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.integral_mul_mul_transpose_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.integral_transpose_mul_mul_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.integral_mul_transpose_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.integral_transpose_mul_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.inv_trace_smul_integral_sub_mul_transpose_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.inv_trace_smul_integral_transpose_mul_sub_matrixNormalMeasure`:
  weighted and unweighted second-moment Gram identities and covariance recovery.
- `PaperLib.ProbabilityTheory.map_vec_transpose_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec`,
  `PaperLib.ProbabilityTheory.trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec_transpose`,
  `PaperLib.ProbabilityTheory.trace_inv_mul_sub_mul_inv_mul_transpose_nonneg`,
  `PaperLib.ProbabilityTheory.trace_inv_mul_sub_mul_inv_mul_transpose_eq_zero_iff`:
  row-stacking vectorization and Kronecker Mahalanobis trace identities.
- `PaperLib.ProbabilityTheory.log_matrixNormalPDFReal_of_posDef`,
  `PaperLib.ProbabilityTheory.matrixNormalPDFReal_self_of_posDef`,
  `PaperLib.ProbabilityTheory.matrixNormalPDFReal_le_self`,
  `PaperLib.ProbabilityTheory.matrixNormalPDFReal_eq_self_iff`,
  `PaperLib.ProbabilityTheory.matrixNormalPDFReal_lt_self_iff`:
  exact log-density and strict global mode at the mean.
- `PaperLib.ProbabilityTheory.matrixNormalMeasure_conv_right`,
  `PaperLib.ProbabilityTheory.matrixNormalMeasure_conv_left`,
  `PaperLib.ProbabilityTheory.HasLaw.add_matrixNormalMeasure_right`,
  `PaperLib.ProbabilityTheory.HasLaw.add_matrixNormalMeasure_left`,
  `PaperLib.ProbabilityTheory.HasLaw.fromRows_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.HasLaw.fromCols_matrixNormalMeasure`:
  convolution, independent sums, and independent block stacking.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped Kronecker Matrix Matrix.Norms.Elementwise NNReal

namespace PaperLib.Matrix.Norms.Elementwise

/-- Under `Matrix.Norms.Elementwise`, real finite matrices carry a `ContinuousENorm` definitionally
equal to `SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm` on their product topology,
enabling Bochner integration and `MemLp` APIs directly on `Matrix m n ℝ`. -/
scoped instance instContinuousENormMatrixReal {m n : Type*} [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℝ) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n ℝ) _
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n ℝ)
      Matrix.seminormedAddCommGroup.toSeminormedAddGroup)

end PaperLib.Matrix.Norms.Elementwise

namespace PaperLib.ProbabilityTheory

open scoped PaperLib.Matrix.Norms.Elementwise

/-! ### Bochner integrability and matrix expectation -/

section ExpectationHelpers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma integrable_matrix_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix ι κ ℝ} :
    Integrable f μ ↔ ∀ i j, Integrable (fun ω ↦ f ω i j) μ := by
  have hpi : Integrable (fun ω : Ω ↦ fun i : ι ↦ fun j : κ ↦ f ω i j) μ ↔
      ∀ i j, Integrable (fun ω ↦ f ω i j) μ := by
    simp_rw [integrable_pi_iff]
  exact hpi

private lemma matrix_integral_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix ι κ ℝ} (hf : Integrable f μ) (i : ι) (j : κ) :
    (∫ ω, f ω ∂μ) i j = ∫ ω, f ω i j ∂μ := by
  let L : Matrix ι κ ℝ →L[ℝ] ℝ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id.matrix_elem i j }
  exact (L.integral_comp_comm hf).symm

end ExpectationHelpers

section Expectation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The identity map on `Matrix ι κ ℝ` is Bochner integrable with respect to
`matrixNormalMeasure M U V` for all parameters `M`, `U`, `V` (including the point-mass fallback
outside the positive-semidefinite cone), under `Matrix.Norms.Elementwise`. -/
theorem integrable_matrixNormalMeasure (M : Matrix ι κ ℝ) (U : Matrix ι ι ℝ)
    (V : Matrix κ κ ℝ) :
    Integrable (id : Matrix ι κ ℝ → Matrix ι κ ℝ) (matrixNormalMeasure M U V) :=
  integrable_matrix_iff.mpr fun i j ↦
    (memLp_apply_matrixNormalMeasure M U V i j 1).integrable le_rfl

/-- The Bochner matrix expectation of `matrixNormalMeasure M U V` equals `M` for all parameters
`M`, `U`, `V`. -/
@[scoped simp]
theorem integral_matrixNormalMeasure (M : Matrix ι κ ℝ) (U : Matrix ι ι ℝ)
    (V : Matrix κ κ ℝ) :
    ∫ X, X ∂matrixNormalMeasure M U V = M := by
  ext i j
  have h := matrix_integral_apply (integrable_matrixNormalMeasure M U V) i j
  simpa only [id_eq, integral_apply_matrixNormalMeasure] using h

/-- A random matrix `X : Ω → Matrix ι κ ℝ` with law `matrixNormalMeasure M U V` is Bochner
integrable. -/
theorem HasLaw.integrable_matrixNormalMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix ι κ ℝ}
    {M : Matrix ι κ ℝ} {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hX : HasLaw X (matrixNormalMeasure M U V) P) :
    Integrable X P :=
  hX.integrable_comp (PaperLib.ProbabilityTheory.integrable_matrixNormalMeasure M U V)

/-- A random matrix `X : Ω → Matrix ι κ ℝ` with law `matrixNormalMeasure M U V` has Bochner
integral `M`. -/
theorem HasLaw.integral_matrixNormalMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix ι κ ℝ}
    {M : Matrix ι κ ℝ} {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hX : HasLaw X (matrixNormalMeasure M U V) P) :
    ∫ ω, X ω ∂P = M := by
  have hint :=
    (PaperLib.ProbabilityTheory.integrable_matrixNormalMeasure M U V).aestronglyMeasurable
  simpa only [Function.id_comp, id_eq,
    PaperLib.ProbabilityTheory.integral_matrixNormalMeasure] using hX.integral_comp hint

end Expectation

/-! ### Weighted and unweighted second-moment Gram matrix identities -/

section SecondMoments

private lemma mul_mul_transpose_apply {ι κ : Type*} [Fintype κ]
    (Y : Matrix ι κ ℝ) (A : Matrix κ κ ℝ) (i k : ι) :
    (Y * A * Yᵀ) i k = ∑ l : κ, ∑ j : κ, A j l * (Y i j * Y k l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private lemma memLp_two_apply_matrixNormalMeasure (M : Matrix ι κ ℝ) (U : Matrix ι ι ℝ)
    (V : Matrix κ κ ℝ) (i : ι) (j : κ) :
    MemLp (fun X : Matrix ι κ ℝ ↦ X i j) 2 (matrixNormalMeasure M U V) := by
  simpa using memLp_apply_matrixNormalMeasure M U V i j 2

private lemma integrable_entry_mul_matrixNormalMeasure (M : Matrix ι κ ℝ) (U : Matrix ι ι ℝ)
    (V : Matrix κ κ ℝ) (i k : ι) (j l : κ) :
    Integrable (fun X : Matrix ι κ ℝ ↦ X i j * X k l) (matrixNormalMeasure M U V) :=
  (memLp_two_apply_matrixNormalMeasure M U V i j).integrable_mul
    (memLp_two_apply_matrixNormalMeasure M U V k l)

private lemma integrable_centered_entry_mul_matrixNormalMeasure (M : Matrix ι κ ℝ)
    (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) (i k : ι) (j l : κ) :
    Integrable (fun X : Matrix ι κ ℝ ↦ (X i j - M i j) * (X k l - M k l))
      (matrixNormalMeasure M U V) :=
  ((memLp_two_apply_matrixNormalMeasure M U V i j).sub (memLp_const (M i j))).integrable_mul
    ((memLp_two_apply_matrixNormalMeasure M U V k l).sub (memLp_const (M k l)))

/-- Every centered weighted outer-product map `X ↦ (X - M) * A * (X - M)ᵀ` is Bochner integrable
with respect to `matrixNormalMeasure M U V` (including outside the positive-semidefinite cone). -/
theorem integrable_sub_mul_mul_transpose_matrixNormalMeasure (M : Matrix ι κ ℝ)
    (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) (A : Matrix κ κ ℝ) :
    Integrable (fun X : Matrix ι κ ℝ ↦ (X - M) * A * (X - M)ᵀ)
      (matrixNormalMeasure M U V) := by
  refine integrable_matrix_iff.mpr fun i k ↦ ?_
  simp_rw [mul_mul_transpose_apply _ A i k, Matrix.sub_apply]
  exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_centered_entry_mul_matrixNormalMeasure M U V i k j l).const_mul (A j l)

/-- Every centered weighted inner-product map `X ↦ (X - M)ᵀ * B * (X - M)` is Bochner integrable
with respect to `matrixNormalMeasure M U V`. -/
theorem integrable_transpose_mul_mul_sub_matrixNormalMeasure (M : Matrix ι κ ℝ)
    (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) (B : Matrix ι ι ℝ) :
    Integrable (fun X : Matrix ι κ ℝ ↦ (X - M)ᵀ * B * (X - M))
      (matrixNormalMeasure M U V) := by
  have h := integrable_sub_mul_mul_transpose_matrixNormalMeasure Mᵀ V U B
  rw [← map_transpose_matrixNormalMeasure M U V] at h
  have hmeas : Measurable (Matrix.transpose : Matrix ι κ ℝ → Matrix κ ι ℝ) :=
    continuous_id.matrix_transpose.measurable
  have hcomp : ((fun Y : Matrix κ ι ℝ ↦ (Y - Mᵀ) * B * (Y - Mᵀ)ᵀ) ∘ Matrix.transpose) =
      fun X : Matrix ι κ ℝ ↦ (X - M)ᵀ * B * (X - M) := by
    funext X
    simp [Matrix.transpose_sub, Matrix.mul_assoc]
  exact hcomp ▸ (integrable_map_measure h.aestronglyMeasurable hmeas.aemeasurable).mp h

/-- Every uncentered weighted outer-product map `X ↦ X * A * Xᵀ` is Bochner integrable with respect
to `matrixNormalMeasure M U V`. -/
theorem integrable_mul_mul_transpose_matrixNormalMeasure (M : Matrix ι κ ℝ)
    (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) (A : Matrix κ κ ℝ) :
    Integrable (fun X : Matrix ι κ ℝ ↦ X * A * Xᵀ) (matrixNormalMeasure M U V) := by
  refine integrable_matrix_iff.mpr fun i k ↦ ?_
  simp_rw [mul_mul_transpose_apply _ A i k]
  exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_entry_mul_matrixNormalMeasure M U V i k j l).const_mul (A j l)

/-- Every uncentered weighted inner-product map `X ↦ Xᵀ * B * X` is Bochner integrable with respect
to `matrixNormalMeasure M U V`. -/
theorem integrable_transpose_mul_mul_matrixNormalMeasure (M : Matrix ι κ ℝ)
    (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) (B : Matrix ι ι ℝ) :
    Integrable (fun X : Matrix ι κ ℝ ↦ Xᵀ * B * X) (matrixNormalMeasure M U V) := by
  have h := integrable_mul_mul_transpose_matrixNormalMeasure Mᵀ V U B
  rw [← map_transpose_matrixNormalMeasure M U V] at h
  have hmeas : Measurable (Matrix.transpose : Matrix ι κ ℝ → Matrix κ ι ℝ) :=
    continuous_id.matrix_transpose.measurable
  have hcomp : ((fun Y : Matrix κ ι ℝ ↦ Y * B * Yᵀ) ∘ Matrix.transpose) =
      fun X : Matrix ι κ ℝ ↦ Xᵀ * B * X := by
    funext X
    simp [Matrix.mul_assoc]
  exact hcomp ▸ (integrable_map_measure h.aestronglyMeasurable hmeas.aemeasurable).mp h

/-- **Centered weighted outer-product expectation (Gupta and Nagar, Theorem 2.3.5)**:
for positive-semidefinite covariances `U` and `V` and any (not necessarily symmetric) weight matrix
`A : Matrix κ κ ℝ`,
`∫ X, (X - M) * A * (X - M)ᵀ ∂matrixNormalMeasure M U V = (A * V).trace • U`. -/
theorem integral_sub_mul_mul_transpose_matrixNormalMeasure (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef)
    (A : Matrix κ κ ℝ) :
    ∫ X, (X - M) * A * (X - M)ᵀ ∂matrixNormalMeasure M U V = (A * V).trace • U := by
  ext i k
  rw [matrix_integral_apply (integrable_sub_mul_mul_transpose_matrixNormalMeasure M U V A) i k]
  simp_rw [mul_mul_transpose_apply _ A i k, Matrix.sub_apply]
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_centered_entry_mul_matrixNormalMeasure M U V i k j l).const_mul (A j l)]
  have hentry (l j : κ) :
      ∫ X, A j l * ((X i j - M i j) * (X k l - M k l)) ∂matrixNormalMeasure M U V =
        A j l * (U i k * V j l) := by
    rw [integral_const_mul]
    congr 1
    have hcov := covariance_matrixNormalMeasure M hU hV i k j l
    rwa [covariance, integral_apply_matrixNormalMeasure, integral_apply_matrixNormalMeasure] at hcov
  have hVsymm := hV.isHermitian.isSymm
  calc
    (∑ l : κ, ∫ X, ∑ j : κ, A j l * ((X i j - M i j) * (X k l - M k l))
        ∂matrixNormalMeasure M U V) =
        ∑ l : κ, ∑ j : κ, A j l * (U i k * V j l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_centered_entry_mul_matrixNormalMeasure M U V i k j l).const_mul (A j l)]
      exact Finset.sum_congr rfl fun j _ ↦ hentry l j
    _ = (∑ j : κ, ∑ l : κ, A j l * V l j) * U i k := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hVsymm.apply j l]
      ring
    _ = ((A * V).trace • U) i k := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- **Centered weighted inner-product expectation**:
for positive-semidefinite covariances `U` and `V` and any weight matrix `B : Matrix ι ι ℝ`,
`∫ X, (X - M)ᵀ * B * (X - M) ∂matrixNormalMeasure M U V = (B * U).trace • V`. -/
theorem integral_transpose_mul_mul_sub_matrixNormalMeasure (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef)
    (B : Matrix ι ι ℝ) :
    ∫ X, (X - M)ᵀ * B * (X - M) ∂matrixNormalMeasure M U V = (B * U).trace • V := by
  have h := integral_sub_mul_mul_transpose_matrixNormalMeasure Mᵀ hV hU B
  have hmeas : Measurable (Matrix.transpose : Matrix ι κ ℝ → Matrix κ ι ℝ) :=
    continuous_id.matrix_transpose.measurable
  have hint := integrable_sub_mul_mul_transpose_matrixNormalMeasure Mᵀ V U B
  rw [← map_transpose_matrixNormalMeasure M U V] at h hint
  rw [integral_map hmeas.aemeasurable hint.aestronglyMeasurable] at h
  simpa only [Matrix.transpose_sub, Matrix.transpose_transpose] using h

/-- **Centered unweighted outer-product Gram expectation**:
`∫ X, (X - M) * (X - M)ᵀ ∂matrixNormalMeasure M U V = V.trace • U`. -/
theorem integral_sub_mul_transpose_matrixNormalMeasure (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    ∫ X, (X - M) * (X - M)ᵀ ∂matrixNormalMeasure M U V = V.trace • U := by
  simpa only [Matrix.mul_one, Matrix.one_mul] using
    integral_sub_mul_mul_transpose_matrixNormalMeasure M hU hV 1

/-- **Centered unweighted inner-product Gram expectation**:
`∫ X, (X - M)ᵀ * (X - M) ∂matrixNormalMeasure M U V = U.trace • V`. -/
theorem integral_transpose_mul_sub_matrixNormalMeasure (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    ∫ X, (X - M)ᵀ * (X - M) ∂matrixNormalMeasure M U V = U.trace • V := by
  simpa only [Matrix.mul_one, Matrix.one_mul] using
    integral_transpose_mul_mul_sub_matrixNormalMeasure M hU hV 1

/-- **Uncentered weighted outer-product expectation**:
`∫ X, X * A * Xᵀ ∂matrixNormalMeasure M U V = M * A * Mᵀ + (A * V).trace • U`. -/
theorem integral_mul_mul_transpose_matrixNormalMeasure (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef)
    (A : Matrix κ κ ℝ) :
    ∫ X, X * A * Xᵀ ∂matrixNormalMeasure M U V = M * A * Mᵀ + (A * V).trace • U := by
  ext i k
  rw [matrix_integral_apply (integrable_mul_mul_transpose_matrixNormalMeasure M U V A) i k]
  simp_rw [mul_mul_transpose_apply _ A i k]
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_entry_mul_matrixNormalMeasure M U V i k j l).const_mul (A j l)]
  have hentry (l j : κ) :
      ∫ X, A j l * (X i j * X k l) ∂matrixNormalMeasure M U V =
        A j l * (M i j * M k l) + A j l * (U i k * V j l) := by
    rw [integral_const_mul]
    have hcov := covariance_matrixNormalMeasure M hU hV i k j l
    rw [covariance_eq_sub
      (memLp_two_apply_matrixNormalMeasure M U V i j)
      (memLp_two_apply_matrixNormalMeasure M U V k l),
      integral_apply_matrixNormalMeasure, integral_apply_matrixNormalMeasure] at hcov
    have hmul : ∫ X, X i j * X k l ∂matrixNormalMeasure M U V =
        M i j * M k l + U i k * V j l := by
      simpa [Pi.mul_apply] using eq_add_of_sub_eq' hcov
    rw [hmul]
    ring
  have hVsymm := hV.isHermitian.isSymm
  calc
    (∑ l : κ, ∫ X, ∑ j : κ, A j l * (X i j * X k l) ∂matrixNormalMeasure M U V) =
        ∑ l : κ, ∑ j : κ, (A j l * (M i j * M k l) + A j l * (U i k * V j l)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_entry_mul_matrixNormalMeasure M U V i k j l).const_mul (A j l)]
      exact Finset.sum_congr rfl fun j _ ↦ hentry l j
    _ = (∑ l : κ, ∑ j : κ, A j l * (M i j * M k l)) +
          (∑ j : κ, ∑ l : κ, A j l * V l j) * U i k := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hVsymm.apply j l]
      ring
    _ = (M * A * Mᵀ + (A * V).trace • U) i k := by
      rw [Matrix.add_apply, mul_mul_transpose_apply M A i k]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- **Uncentered weighted inner-product expectation**:
`∫ X, Xᵀ * B * X ∂matrixNormalMeasure M U V = Mᵀ * B * M + (B * U).trace • V`. -/
theorem integral_transpose_mul_mul_matrixNormalMeasure (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef)
    (B : Matrix ι ι ℝ) :
    ∫ X, Xᵀ * B * X ∂matrixNormalMeasure M U V = Mᵀ * B * M + (B * U).trace • V := by
  have h := integral_mul_mul_transpose_matrixNormalMeasure Mᵀ hV hU B
  have hmeas : Measurable (Matrix.transpose : Matrix ι κ ℝ → Matrix κ ι ℝ) :=
    continuous_id.matrix_transpose.measurable
  have hint := integrable_mul_mul_transpose_matrixNormalMeasure Mᵀ V U B
  rw [← map_transpose_matrixNormalMeasure M U V] at h hint
  rw [integral_map hmeas.aemeasurable hint.aestronglyMeasurable] at h
  simpa only [Matrix.transpose_transpose] using h

/-- **Uncentered outer-product second moment**:
`∫ X, X * Xᵀ ∂matrixNormalMeasure M U V = M * Mᵀ + V.trace • U`. -/
theorem integral_mul_transpose_matrixNormalMeasure (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    ∫ X, X * Xᵀ ∂matrixNormalMeasure M U V = M * Mᵀ + V.trace • U := by
  simpa only [Matrix.mul_one, Matrix.one_mul] using
    integral_mul_mul_transpose_matrixNormalMeasure M hU hV 1

/-- **Uncentered inner-product second moment**:
`∫ X, Xᵀ * X ∂matrixNormalMeasure M U V = Mᵀ * M + U.trace • V`. -/
theorem integral_transpose_mul_matrixNormalMeasure (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    ∫ X, Xᵀ * X ∂matrixNormalMeasure M U V = Mᵀ * M + U.trace • V := by
  simpa only [Matrix.mul_one, Matrix.one_mul] using
    integral_transpose_mul_mul_matrixNormalMeasure M hU hV 1

/-- **Trace-normalized row covariance recovery**: when `V.trace ≠ 0` (in particular whenever `κ` is
nonempty and `V` is positive definite), rescaling the centered outer-product expectation by
`(V.trace)⁻¹` recovers `U`. -/
theorem inv_trace_smul_integral_sub_mul_transpose_matrixNormalMeasure (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hVtr : V.trace ≠ 0) :
    (V.trace)⁻¹ • ∫ X, (X - M) * (X - M)ᵀ ∂matrixNormalMeasure M U V = U := by
  rw [integral_sub_mul_transpose_matrixNormalMeasure M hU hV, smul_smul, inv_mul_cancel₀ hVtr,
    one_smul]

/-- **Trace-normalized column covariance recovery**: when `U.trace ≠ 0`, rescaling the centered
inner-product expectation by `(U.trace)⁻¹` recovers `V`. -/
theorem inv_trace_smul_integral_transpose_mul_sub_matrixNormalMeasure (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hUtr : U.trace ≠ 0) :
    (U.trace)⁻¹ • ∫ X, (X - M)ᵀ * (X - M) ∂matrixNormalMeasure M U V = V := by
  rw [integral_transpose_mul_sub_matrixNormalMeasure M hU hV, smul_smul, inv_mul_cancel₀ hUtr,
    one_smul]

end SecondMoments

/-! ### Row-stacking vectorization and Kronecker Mahalanobis trace identities -/

section VectorizationAndTrace

/-- Cyclic invariance relates the row-first Mahalanobis trace
`(U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace` to the column-first trace
`(V⁻¹ * (X - M)ᵀ * U⁻¹ * (X - M)).trace` appearing in `matrixNormalPDFReal`. -/
theorem trace_inv_mul_sub_mul_inv_mul_transpose_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M X : Matrix ι κ ℝ)
    (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) :
    (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace =
      (V⁻¹ * (X - M)ᵀ * U⁻¹ * (X - M)).trace := by
  calc
    (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace =
        ((X - M)ᵀ * (U⁻¹ * (X - M) * V⁻¹)).trace := Matrix.trace_mul_comm _ _
    _ = ((X - M)ᵀ * (U⁻¹ * (X - M)) * V⁻¹).trace := by simp only [Matrix.mul_assoc]
    _ = (V⁻¹ * ((X - M)ᵀ * (U⁻¹ * (X - M)))).trace := Matrix.trace_mul_comm _ _
    _ = (V⁻¹ * (X - M)ᵀ * U⁻¹ * (X - M)).trace := by simp only [Matrix.mul_assoc]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Row-stacking vectorization of a matrix normal law**: pushing `matrixNormalMeasure M U V`
forward along `X ↦ WithLp.toLp 2 Xᵀ.vec` yields the multivariate Gaussian law with mean
`WithLp.toLp 2 Mᵀ.vec` and Kronecker covariance `U ⊗ₖ V` (reversing the column-stacking Kronecker
order `V ⊗ₖ U`). -/
theorem map_vec_transpose_matrixNormalMeasure (M : Matrix ι κ ℝ) {U : Matrix ι ι ℝ}
    {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    (matrixNormalMeasure M U V).map (fun X ↦ WithLp.toLp 2 Xᵀ.vec) =
      multivariateGaussian (WithLp.toLp 2 Mᵀ.vec) (U ⊗ₖ V) := by
  have h := map_vec_matrixNormalMeasure Mᵀ hV hU
  rw [← map_transpose_matrixNormalMeasure M U V,
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  simpa only [Function.comp_def] using h

/-- **Column-stacked Kronecker quadratic representation of the Mahalanobis trace**:
for arbitrary `U` and positive-definite `V`,
`(U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace = (X - M).vec ⬝ᵥ ((V ⊗ₖ U)⁻¹ *ᵥ (X - M).vec)`. -/
theorem trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec (M X : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hV : V.PosDef) :
    (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace =
      (X - M).vec ⬝ᵥ ((V ⊗ₖ U)⁻¹ *ᵥ (X - M).vec) := by
  rw [Matrix.inv_kronecker,
    hV.isHermitian.isSymm.inv.vec_dotProduct_kronecker_mulVec_vec,
    trace_inv_mul_sub_mul_inv_mul_transpose_eq]
  calc
    (V⁻¹ * (X - M)ᵀ * U⁻¹ * (X - M)).trace =
        (((X - M)ᵀ * U⁻¹ * (X - M)) * V⁻¹).trace := by
      simpa only [Matrix.mul_assoc] using
        Matrix.trace_mul_comm V⁻¹ ((X - M)ᵀ * U⁻¹ * (X - M))
    _ = ((X - M)ᵀ * U⁻¹ * (X - M) * V⁻¹).trace := rfl

/-- **Row-stacked Kronecker quadratic representation of the Mahalanobis trace**:
for positive-definite `U` and arbitrary `V`,
`(U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace = (X - M)ᵀ.vec ⬝ᵥ ((U ⊗ₖ V)⁻¹ *ᵥ (X - M)ᵀ.vec)`. -/
theorem trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec_transpose (M X : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosDef) :
    (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace =
      (X - M)ᵀ.vec ⬝ᵥ ((U ⊗ₖ V)⁻¹ *ᵥ (X - M)ᵀ.vec) := by
  have h := trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec Mᵀ Xᵀ (U := V) hU
  rw [← Matrix.transpose_sub, Matrix.transpose_transpose] at h
  rw [← h, trace_inv_mul_sub_mul_inv_mul_transpose_eq]

/-- For positive-definite `U` and `V`, the Mahalanobis trace
`(U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace` is nonnegative. -/
theorem trace_inv_mul_sub_mul_inv_mul_transpose_nonneg (M X : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    0 ≤ (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace := by
  rw [trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec M X hV]
  simpa only [star_trivial] using
    (hV.kronecker hU).inv.posSemidef.dotProduct_mulVec_nonneg (X - M).vec

/-- For positive-definite `U` and `V`, the Mahalanobis trace
`(U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace` vanishes if and only if `X = M`. -/
theorem trace_inv_mul_sub_mul_inv_mul_transpose_eq_zero_iff (M X : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace = 0 ↔ X = M := by
  rw [trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec M X hV]
  have hPD : (V ⊗ₖ U)⁻¹.PosDef := (hV.kronecker hU).inv
  constructor
  · intro h0
    by_contra hne
    have hvec_ne : (X - M).vec ≠ 0 := by
      intro hv
      apply hne
      apply sub_eq_zero.mp
      ext i j
      exact congrFun hv (j, i)
    have hpos : 0 < star (X - M).vec ⬝ᵥ ((V ⊗ₖ U)⁻¹ *ᵥ (X - M).vec) :=
      hPD.dotProduct_mulVec_pos hvec_ne
    simp only [star_trivial] at hpos
    linarith
  · rintro rfl
    simp

end VectorizationAndTrace

/-! ### Log-density formula and unique global mode at the mean -/

section LogDensityAndMode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Exact log-density of a nondegenerate matrix normal law**: for positive-definite `U` and `V`,
`Real.log (matrixNormalPDFReal M U V X)` decomposes into the normalizing log-determinants and half
the Mahalanobis trace. -/
theorem log_matrixNormalPDFReal_of_posDef (M X : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    Real.log (matrixNormalPDFReal M U V X) =
      -(((Fintype.card ι : ℝ) * Fintype.card κ) / 2) * Real.log (2 * Real.pi) -
        ((Fintype.card κ : ℝ) / 2) * Real.log U.det -
        ((Fintype.card ι : ℝ) / 2) * Real.log V.det -
        (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace / 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdetU : 0 < U.det := hU.det_pos
  have hdetV : 0 < V.det := hV.det_pos
  rw [matrixNormalPDFReal_of_posDef M X hU hV,
    ← trace_inv_mul_sub_mul_inv_mul_transpose_eq M X U V,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdetV _).ne',
    Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.rpow_pos_of_pos hdetU _).ne',
    Real.log_rpow h2pi, Real.log_rpow hdetU, Real.log_rpow hdetV, Real.log_exp]
  ring

/-- At `X = M`, the nondegenerate matrix normal density equals its normalizing constant. -/
theorem matrixNormalPDFReal_self_of_posDef (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    matrixNormalPDFReal M U V M =
      (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) * Fintype.card κ) / 2) *
        U.det ^ (-(Fintype.card κ : ℝ) / 2) * V.det ^ (-(Fintype.card ι : ℝ) / 2) := by
  rw [matrixNormalPDFReal_of_posDef M M hU hV]
  simp

/-- **Global maximum of the matrix normal density at the mean**: for positive-definite `U` and `V`,
`matrixNormalPDFReal M U V X ≤ matrixNormalPDFReal M U V M` for every `X`. -/
theorem matrixNormalPDFReal_le_self (M X : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    matrixNormalPDFReal M U V X ≤ matrixNormalPDFReal M U V M := by
  rw [matrixNormalPDFReal_of_posDef M X hU hV, matrixNormalPDFReal_self_of_posDef M hU hV,
    ← trace_inv_mul_sub_mul_inv_mul_transpose_eq M X U V]
  have hdetU := hU.det_pos
  have hdetV := hV.det_pos
  have hC : 0 ≤ (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) * Fintype.card κ) / 2) *
      U.det ^ (-(Fintype.card κ : ℝ) / 2) * V.det ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
  have hexp : Real.exp (-(U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have htr := trace_inv_mul_sub_mul_inv_mul_transpose_nonneg M X hU hV
    linarith
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hC

/-- **Uniqueness of the mode of a nondegenerate matrix normal density**:
`matrixNormalPDFReal M U V X = matrixNormalPDFReal M U V M` if and only if `X = M`. -/
theorem matrixNormalPDFReal_eq_self_iff (M X : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    matrixNormalPDFReal M U V X = matrixNormalPDFReal M U V M ↔ X = M := by
  constructor
  · intro heq
    rw [matrixNormalPDFReal_of_posDef M X hU hV, matrixNormalPDFReal_self_of_posDef M hU hV,
      ← trace_inv_mul_sub_mul_inv_mul_transpose_eq M X U V] at heq
    have hdetU := hU.det_pos
    have hdetV := hV.det_pos
    have hC : (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) * Fintype.card κ) / 2) *
        U.det ^ (-(Fintype.card κ : ℝ) / 2) * V.det ^ (-(Fintype.card ι : ℝ) / 2) ≠ 0 := by
      positivity
    have hexp : Real.exp (-(U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace / 2) = 1 :=
      mul_left_cancel₀ hC (heq.trans (mul_one _).symm)
    rw [Real.exp_eq_one_iff] at hexp
    have htr : (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace = 0 := by linarith
    exact (trace_inv_mul_sub_mul_inv_mul_transpose_eq_zero_iff M X hU hV).mp htr
  · rintro rfl
    rfl

/-- Strict global mode inequality: for positive-definite `U` and `V`,
`matrixNormalPDFReal M U V X < matrixNormalPDFReal M U V M` if and only if `X ≠ M`. -/
theorem matrixNormalPDFReal_lt_self_iff (M X : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    matrixNormalPDFReal M U V X < matrixNormalPDFReal M U V M ↔ X ≠ M := by
  rw [lt_iff_le_and_ne, ne_eq, matrixNormalPDFReal_eq_self_iff M X hU hV]
  exact and_iff_right (matrixNormalPDFReal_le_self M X hU hV)

end LogDensityAndMode

/-! ### Convolution, independent matrix sums, and independent block concatenation -/

section IndependentAdditionAndStacking

/-- **Measure convolution of matrix normal laws with shared column covariance**:
convolving `matrixNormalMeasure M₁ U₁ V` and `matrixNormalMeasure M₂ U₂ V` adds the means and row
covariances. -/
@[scoped simp]
theorem matrixNormalMeasure_conv_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M₁ M₂ : Matrix ι κ ℝ) {U₁ U₂ : Matrix ι ι ℝ}
    {V : Matrix κ κ ℝ} (hU₁ : U₁.PosSemidef) (hU₂ : U₂.PosSemidef) (hV : V.PosSemidef) :
    matrixNormalMeasure M₁ U₁ V ∗ matrixNormalMeasure M₂ U₂ V =
      matrixNormalMeasure (M₁ + M₂) (U₁ + U₂) V := by
  have : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  let L : EuclideanSpace ℝ (κ × ι) →L[ℝ] Matrix ι κ ℝ :=
    { toFun := fun x ↦ Matrix.of fun i j ↦ x.ofLp (j, i)
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl
      cont := continuous_matrix fun i j ↦ PiLp.continuous_apply 2 _ (j, i) }
  have hL : (L : EuclideanSpace ℝ (κ × ι) → Matrix ι κ ℝ) =
      (TauCeti.matrixVecMeasurableEquiv 2).symm :=
    funext fun x ↦ (TauCeti.matrixVecMeasurableEquiv_symm_apply 2 x).symm
  rw [matrixNormalMeasure_of_posSemidef M₁ hU₁ hV,
    matrixNormalMeasure_of_posSemidef M₂ hU₂ hV,
    matrixNormalMeasure_of_posSemidef (M₁ + M₂) (hU₁.add hU₂) hV,
    ← hL, ← Measure.map_conv_continuousLinearMap L,
    multivariateGaussian_conv_multivariateGaussian _ _ (hV.kronecker hU₁) (hV.kronecker hU₂)]
  have hmean : WithLp.toLp 2 M₁.vec + WithLp.toLp 2 M₂.vec = WithLp.toLp 2 (M₁ + M₂).vec := by
    ext ⟨j, i⟩
    rfl
  have hcov : V ⊗ₖ U₁ + V ⊗ₖ U₂ = V ⊗ₖ (U₁ + U₂) := by
    ext ⟨j, i⟩ ⟨l, k⟩
    simp [mul_add]
  rw [hmean, hcov]

/-- **Measure convolution of matrix normal laws with shared row covariance**:
convolving `matrixNormalMeasure M₁ U V₁` and `matrixNormalMeasure M₂ U V₂` adds the means and
column covariances. -/
@[scoped simp]
theorem matrixNormalMeasure_conv_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M₁ M₂ : Matrix ι κ ℝ) {U : Matrix ι ι ℝ}
    {V₁ V₂ : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef) :
    matrixNormalMeasure M₁ U V₁ ∗ matrixNormalMeasure M₂ U V₂ =
      matrixNormalMeasure (M₁ + M₂) U (V₁ + V₂) := by
  have : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have : BorelSpace (Matrix κ ι ℝ) := inferInstanceAs (BorelSpace (κ → ι → ℝ))
  let T : Matrix κ ι ℝ →L[ℝ] Matrix ι κ ℝ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul
      cont := continuous_id.matrix_transpose }
  have hT (M : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
      (matrixNormalMeasure Mᵀ B A).map T = matrixNormalMeasure M A B := by
    simp [T]
  rw [← hT M₁ U V₁, ← hT M₂ U V₂, ← Measure.map_conv_continuousLinearMap T,
    matrixNormalMeasure_conv_right M₁ᵀ M₂ᵀ hV₁ hV₂ hU, ← Matrix.transpose_add, hT]

/-- **Independent sum of matrix normal random matrices with shared column covariance `V`**. -/
theorem HasLaw.add_matrixNormalMeasure_right
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {P : Measure Ω}
    {X Y : Ω → Matrix ι κ ℝ} {M₁ M₂ : Matrix ι κ ℝ}
    {U₁ U₂ : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (matrixNormalMeasure M₁ U₁ V) P)
    (hY : HasLaw Y (matrixNormalMeasure M₂ U₂ V) P)
    (hU₁ : U₁.PosSemidef) (hU₂ : U₂.PosSemidef) (hV : V.PosSemidef) :
    HasLaw (X + Y) (matrixNormalMeasure (M₁ + M₂) (U₁ + U₂) V) P := by
  have : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  simpa only [matrixNormalMeasure_conv_right M₁ M₂ hU₁ hU₂ hV] using hXY.hasLaw_add hX hY

/-- **Independent sum of matrix normal random matrices with shared row covariance `U`**. -/
theorem HasLaw.add_matrixNormalMeasure_left
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {P : Measure Ω}
    {X Y : Ω → Matrix ι κ ℝ} {M₁ M₂ : Matrix ι κ ℝ}
    {U : Matrix ι ι ℝ} {V₁ V₂ : Matrix κ κ ℝ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (matrixNormalMeasure M₁ U V₁) P)
    (hY : HasLaw Y (matrixNormalMeasure M₂ U V₂) P)
    (hU : U.PosSemidef) (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef) :
    HasLaw (X + Y) (matrixNormalMeasure (M₁ + M₂) U (V₁ + V₂)) P := by
  have : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  simpa only [matrixNormalMeasure_conv_left M₁ M₂ hU hV₁ hV₂] using hXY.hasLaw_add hX hY

/-- **Independent row-block concatenation of matrix normal random matrices**:
stacking independent `X ~ MN(M₁, U₁, V)` and `Y ~ MN(M₂, U₂, V)` vertically via `Matrix.fromRows`
yields `MN(fromRows M₁ M₂, fromBlocks U₁ 0 0 U₂, V)`. -/
theorem HasLaw.fromRows_matrixNormalMeasure
    {Ω ι₁ ι₂ κ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ] {P : Measure Ω}
    {X : Ω → Matrix ι₁ κ ℝ} {Y : Ω → Matrix ι₂ κ ℝ}
    {M₁ : Matrix ι₁ κ ℝ} {M₂ : Matrix ι₂ κ ℝ}
    {U₁ : Matrix ι₁ ι₁ ℝ} {U₂ : Matrix ι₂ ι₂ ℝ} {V : Matrix κ κ ℝ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (matrixNormalMeasure M₁ U₁ V) P)
    (hY : HasLaw Y (matrixNormalMeasure M₂ U₂ V) P)
    (hU₁ : U₁.PosSemidef) (hU₂ : U₂.PosSemidef) (hV : V.PosSemidef) :
    HasLaw (fun ω ↦ Matrix.fromRows (X ω) (Y ω))
      (matrixNormalMeasure (Matrix.fromRows M₁ M₂) (Matrix.fromBlocks U₁ 0 0 U₂) V) P := by
  let L₁ : Matrix (ι₁ ⊕ ι₂) ι₁ ℝ := Matrix.fromRows 1 0
  let L₂ : Matrix (ι₁ ⊕ ι₂) ι₂ ℝ := Matrix.fromRows 0 1
  let Iκ : Matrix κ κ ℝ := 1
  have hL₁_meas : Measurable fun A : Matrix ι₁ κ ℝ ↦ L₁ * A * Iκ + 0 :=
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add
      continuous_const).measurable
  have hL₂_meas : Measurable fun B : Matrix ι₂ κ ℝ ↦ L₂ * B * Iκ + 0 :=
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add
      continuous_const).measurable
  have hX' : HasLaw ((fun A : Matrix ι₁ κ ℝ ↦ L₁ * A * Iκ + 0) ∘ X)
      (matrixNormalMeasure (L₁ * M₁ * Iκ + 0) (L₁ * U₁ * L₁ᵀ) (Iκᵀ * V * Iκ)) P :=
    HasLaw.comp ⟨hL₁_meas.aemeasurable,
      map_mul_mul_add_matrixNormalMeasure M₁ hU₁ hV L₁ Iκ 0⟩ hX
  have hY' : HasLaw ((fun B : Matrix ι₂ κ ℝ ↦ L₂ * B * Iκ + 0) ∘ Y)
      (matrixNormalMeasure (L₂ * M₂ * Iκ + 0) (L₂ * U₂ * L₂ᵀ) (Iκᵀ * V * Iκ)) P :=
    HasLaw.comp ⟨hL₂_meas.aemeasurable,
      map_mul_mul_add_matrixNormalMeasure M₂ hU₂ hV L₂ Iκ 0⟩ hY
  have h1V1 : Iκᵀ * V * Iκ = V := by simp [Iκ]
  rw [h1V1] at hX' hY'
  have hU₁' : (L₁ * U₁ * L₁ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hU₁.mul_mul_conjTranspose_same L₁
  have hU₂' : (L₂ * U₂ * L₂ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hU₂.mul_mul_conjTranspose_same L₂
  have hsum := HasLaw.add_matrixNormalMeasure_right
    (hXY.comp hL₁_meas hL₂_meas) hX' hY' hU₁' hU₂' hV
  have hfun : ((fun A : Matrix ι₁ κ ℝ ↦ L₁ * A * Iκ + 0) ∘ X +
        (fun B : Matrix ι₂ κ ℝ ↦ L₂ * B * Iκ + 0) ∘ Y) =
      fun ω ↦ Matrix.fromRows (X ω) (Y ω) := by
    funext ω
    ext (i | i) j <;> simp [L₁, L₂, Iκ, Matrix.fromRows_mul]
  have hmean : (L₁ * M₁ * Iκ + 0) + (L₂ * M₂ * Iκ + 0) = Matrix.fromRows M₁ M₂ := by
    ext (i | i) j <;> simp [L₁, L₂, Iκ, Matrix.fromRows_mul]
  have hcov : L₁ * U₁ * L₁ᵀ + L₂ * U₂ * L₂ᵀ = Matrix.fromBlocks U₁ 0 0 U₂ := by
    ext (i | i) (k | k) <;>
      simp [L₁, L₂, Matrix.fromRows_mul, Matrix.transpose_fromRows, Matrix.mul_fromCols]
  rwa [hfun, hmean, hcov] at hsum

/-- **Independent column-block concatenation of matrix normal random matrices**:
stacking independent `X ~ MN(M₁, U, V₁)` and `Y ~ MN(M₂, U, V₂)` horizontally via
`Matrix.fromCols` yields `MN(fromCols M₁ M₂, U, fromBlocks V₁ 0 0 V₂)`. -/
theorem HasLaw.fromCols_matrixNormalMeasure
    {Ω ι κ₁ κ₂ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι] [DecidableEq κ₁] [DecidableEq κ₂] {P : Measure Ω}
    {X : Ω → Matrix ι κ₁ ℝ} {Y : Ω → Matrix ι κ₂ ℝ}
    {M₁ : Matrix ι κ₁ ℝ} {M₂ : Matrix ι κ₂ ℝ}
    {U : Matrix ι ι ℝ} {V₁ : Matrix κ₁ κ₁ ℝ} {V₂ : Matrix κ₂ κ₂ ℝ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (matrixNormalMeasure M₁ U V₁) P)
    (hY : HasLaw Y (matrixNormalMeasure M₂ U V₂) P)
    (hU : U.PosSemidef) (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef) :
    HasLaw (fun ω ↦ Matrix.fromCols (X ω) (Y ω))
      (matrixNormalMeasure (Matrix.fromCols M₁ M₂) U (Matrix.fromBlocks V₁ 0 0 V₂)) P := by
  have hT₁ : Measurable (Matrix.transpose : Matrix ι κ₁ ℝ → Matrix κ₁ ι ℝ) :=
    continuous_id.matrix_transpose.measurable
  have hT₂ : Measurable (Matrix.transpose : Matrix ι κ₂ ℝ → Matrix κ₂ ι ℝ) :=
    continuous_id.matrix_transpose.measurable
  have hT₃ : Measurable (Matrix.transpose : Matrix (κ₁ ⊕ κ₂) ι ℝ → Matrix ι (κ₁ ⊕ κ₂) ℝ) :=
    continuous_id.matrix_transpose.measurable
  have hXT : HasLaw (fun ω ↦ (X ω)ᵀ) (matrixNormalMeasure M₁ᵀ V₁ U) P :=
    HasLaw.fun_comp ⟨hT₁.aemeasurable, map_transpose_matrixNormalMeasure M₁ U V₁⟩ hX
  have hYT : HasLaw (fun ω ↦ (Y ω)ᵀ) (matrixNormalMeasure M₂ᵀ V₂ U) P :=
    HasLaw.fun_comp ⟨hT₂.aemeasurable, map_transpose_matrixNormalMeasure M₂ U V₂⟩ hY
  have hXYT : IndepFun (fun ω ↦ (X ω)ᵀ) (fun ω ↦ (Y ω)ᵀ) P := hXY.comp hT₁ hT₂
  have hrows := HasLaw.fromRows_matrixNormalMeasure hXYT hXT hYT hV₁ hV₂ hU
  have hback := HasLaw.fun_comp
    ⟨hT₃.aemeasurable,
      map_transpose_matrixNormalMeasure (Matrix.fromRows M₁ᵀ M₂ᵀ) (Matrix.fromBlocks V₁ 0 0 V₂) U⟩
    hrows
  simpa only [Function.comp_def, ← Matrix.transpose_fromCols, Matrix.transpose_transpose] using
    hback

end IndependentAdditionAndStacking

end PaperLib.ProbabilityTheory
