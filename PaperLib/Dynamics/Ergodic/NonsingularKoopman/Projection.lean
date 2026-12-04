module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.InnerProductSpace.Frame
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# Finite-Dictionary Frame Analysis, Orthogonal Projectors, and Petrov--Galerkin Convergence

This module develops the bounded-operator frame and Petrov--Galerkin projection framework for
finite observable dictionaries in an arbitrary (possibly infinite-dimensional) real or complex
Hilbert space `H` (`[RCLike 𝕜]`).

Given a finite dictionary `ψ : ι → H`, the algebraic analysis map `TauCeti.analysisMap 𝕜 ψ` is
lifted via Cauchy--Schwarz to a bounded operator
`PaperLib.InnerProductSpace.analysisCLM 𝕜 ψ : H →L[𝕜] EuclideanSpace 𝕜 ι` without assuming `H` is
finite-dimensional, while
`PaperLib.InnerProductSpace.synthesisCLM 𝕜 ψ : EuclideanSpace 𝕜 ι →L[𝕜] H` lifts
`TauCeti.synthesisMap 𝕜 ψ`. They are mutually adjoint, their composition
`analysisCLM ∘L synthesisCLM` is represented by the Gram matrix `Matrix.gram 𝕜 ψ`, and
invertibility of both the Gram matrix and `analysisCLM ∘L synthesisCLM` is equivalent to linear
independence of `ψ`.

For a linearly independent dictionary `ψ`, the orthogonal projector onto `span 𝕜 (Set.range ψ)` is
expressed both via `Ring.inverse (analysisCLM 𝕜 ψ ∘L synthesisCLM 𝕜 ψ)` and via the Gram matrix
inverse `(Matrix.gram 𝕜 ψ)⁻¹`. For a bounded operator `T : H →L[𝕜] H`, a trial dictionary
`ψ : ι → H`, and a test dictionary `φ : κ → H`,
`PaperLib.InnerProductSpace.petrovMatrix 𝕜 T ψ φ` encodes the overlap matrix
`(⟪ψ i, T (φ j)⟫_𝕜)ᵢⱼ`, yielding operator-norm convergence of one-sided and two-sided
finite-data Petrov--Galerkin regressions under convergent Gram and overlap approximations, dense
trial-space strong and operator-norm convergence `A_φ T† P_{V_N} T S_φ → A_φ T† T S_φ`,
Courant--Fischer Rayleigh-quotient and eigenvalue convergence results, and concrete separation
witnesses in `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `PaperLib.InnerProductSpace.analysisCLM`: bounded analysis operator for a finite dictionary in
  an arbitrary inner product space.
* `PaperLib.InnerProductSpace.synthesisCLM`: bounded synthesis operator for a finite dictionary in
  an arbitrary inner product space.
* `PaperLib.InnerProductSpace.petrovMatrix`: Petrov--Galerkin overlap matrix
  `(⟪ψ i, T (φ j)⟫_𝕜)ᵢⱼ`.

## Main results

* `PaperLib.InnerProductSpace.analysisCLM_def`, `PaperLib.InnerProductSpace.synthesisCLM_def`,
  `PaperLib.InnerProductSpace.analysisCLM_apply`, `PaperLib.InnerProductSpace.synthesisCLM_apply`,
  `PaperLib.InnerProductSpace.synthesisCLM_single`,
  `PaperLib.InnerProductSpace.norm_analysisCLM_le`,
  `PaperLib.InnerProductSpace.norm_analysisCLM_apply_sq`,
  `PaperLib.InnerProductSpace.range_synthesisCLM_eq_span`,
  `PaperLib.InnerProductSpace.injective_synthesisCLM_iff`,
  `PaperLib.InnerProductSpace.inner_synthesisCLM_left`,
  `PaperLib.InnerProductSpace.isometry_synthesisCLM_of_orthonormal`: basic API, norm bounds,
  range, injectivity, adjoint pairing, and orthonormal isometry for `analysisCLM` and
  `synthesisCLM`.
* `PaperLib.InnerProductSpace.adjoint_analysisCLM`,
  `PaperLib.InnerProductSpace.adjoint_synthesisCLM`: mutual adjointness of `analysisCLM` and
  `synthesisCLM`.
* `PaperLib.InnerProductSpace.analysisCLM_comp_synthesisCLM_apply`,
  `PaperLib.InnerProductSpace.analysisCLM_comp_synthesisCLM_eq_gram`,
  `PaperLib.InnerProductSpace.isUnit_gram_iff_linearIndependent`,
  `PaperLib.InnerProductSpace.isUnit_analysisCLM_comp_synthesisCLM_iff`: Gram matrix
  representation and invertibility iff linear independence.
* `PaperLib.InnerProductSpace.starProjection_range_synthesisCLM_eq`,
  `PaperLib.InnerProductSpace.starProjection_range_synthesisCLM_eq_gram_inv`,
  `PaperLib.InnerProductSpace.starProjection_span_eq_synthesisCLM_gram_inv`: orthogonal projector
  formulas onto the dictionary span.
* `PaperLib.InnerProductSpace.petrovMatrix_def`, `PaperLib.InnerProductSpace.petrovMatrix_apply`,
  `PaperLib.InnerProductSpace.petrovMatrix_id_self`,
  `PaperLib.InnerProductSpace.toEuclideanLin_petrovMatrix`: Petrov--Galerkin matrix API and its
  operator factorization `A_ψ ∘L T ∘L S_φ`.
* `PaperLib.InnerProductSpace.tendsto_synthesisCLM_comp_inv_mul`,
  `PaperLib.InnerProductSpace.tendsto_petrovGalerkin_twoSided`: one-sided and two-sided
  Petrov--Galerkin operator-norm convergence from convergent Gram and overlap matrix
  approximations.
* `PaperLib.InnerProductSpace.tendsto_starProjection_of_tendsto_infDist`,
  `PaperLib.InnerProductSpace.tendsto_starProjection_comp_synthesisCLM`,
  `PaperLib.InnerProductSpace.tendsto_analysisCLM_adjoint_comp_starProjection`: dense trial-space
  strong and operator-norm convergence.
* `PaperLib.InnerProductSpace.inner_petrovNormalOp`,
  `PaperLib.InnerProductSpace.re_inner_petrovNormalOp_self`,
  `PaperLib.InnerProductSpace.isSymmetric_petrovNormalOp`,
  `PaperLib.InnerProductSpace.isPositive_petrovNormalOp`,
  `PaperLib.InnerProductSpace.eigenvalues_petrovNormalOp_eq_rayleigh`,
  `PaperLib.InnerProductSpace.isSymmetric_petrovProjectedOp`,
  `PaperLib.InnerProductSpace.eigenvalues_petrovProjected_le`,
  `PaperLib.InnerProductSpace.tendsto_eigenvalues_petrovNormalOp`,
  `PaperLib.InnerProductSpace.sq_singularValues_comp_synthesisCLM_eq_eigenvalues`: symmetric
  variational Rayleigh-quotient characterization, singular-value identity, and eigenvalue
  convergence.
* `PaperLib.InnerProductSpace.exists_nonorthogonal_frame_projector_fin_two`,
  `PaperLib.InnerProductSpace.exists_rank_deficient_gram_fin_two`: concrete positive and negative
  separation witnesses in `EuclideanSpace ℝ (Fin 2)`.

## References

* M. Korda and I. Mezić, *On Convergence of Extended Dynamic Mode Decomposition to the Koopman
  Operator*, J. Nonlinear Sci. 28 (2018), 687–710, DOI `10.1007/s00332-017-9423-0`.
* T. Eisner, B. Farkas, M. Haase, and R. Nagel, *Operator Theoretic Aspects of Ergodic Theory*,
  Graduate Texts in Mathematics 272, Springer, 2015, DOI `10.1007/978-3-319-16898-2`,
  ISBN `978-3-319-16897-5`.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991, ISBN `0-07-054236-8`.
-/

public section

open Filter Matrix Topology
open scoped InnerProductSpace

namespace PaperLib.InnerProductSpace

/-! ### Bounded analysis and synthesis operators -/

section AnalysisSynthesis

variable (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Fintype ι]

/-- The bounded **analysis operator** `x ↦ (⟪ψ i, x⟫_𝕜)ᵢ : H →L[𝕜] EuclideanSpace 𝕜 ι`
associated with a finite dictionary `ψ : ι → H` in an arbitrary inner product space `H`. -/
@[expose]
noncomputable def analysisCLM (ψ : ι → H) : H →L[𝕜] EuclideanSpace 𝕜 ι :=
  (TauCeti.analysisMap 𝕜 ψ).mkContinuous √(∑ i, ‖ψ i‖ ^ 2) fun x ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [TauCeti.norm_analysisMap_sq, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (ψ i) x) 2

/-- The bounded **synthesis operator** `a ↦ ∑ i, a i • ψ i : EuclideanSpace 𝕜 ι →L[𝕜] H`
associated with a finite dictionary `ψ : ι → H` in an arbitrary inner product space `H`. -/
@[expose]
noncomputable def synthesisCLM (ψ : ι → H) : EuclideanSpace 𝕜 ι →L[𝕜] H :=
  (TauCeti.synthesisMap 𝕜 ψ).toContinuousLinearMap

variable {𝕜}

/-- Definitional underlying linear map of `PaperLib.InnerProductSpace.analysisCLM`. -/
theorem analysisCLM_def (ψ : ι → H) :
    (analysisCLM 𝕜 ψ : H →ₗ[𝕜] EuclideanSpace 𝕜 ι) = TauCeti.analysisMap 𝕜 ψ := rfl

/-- Definitional underlying linear map of `PaperLib.InnerProductSpace.synthesisCLM`. -/
theorem synthesisCLM_def (ψ : ι → H) :
    (synthesisCLM 𝕜 ψ : EuclideanSpace 𝕜 ι →ₗ[𝕜] H) = TauCeti.synthesisMap 𝕜 ψ := rfl

/-- Coordinatewise evaluation of `PaperLib.InnerProductSpace.analysisCLM`. -/
@[simp, grind =]
theorem analysisCLM_apply (ψ : ι → H) (x : H) (i : ι) :
    analysisCLM 𝕜 ψ x i = ⟪ψ i, x⟫_𝕜 :=
  TauCeti.analysisMap_apply ψ x i

/-- Evaluation of `PaperLib.InnerProductSpace.synthesisCLM`. -/
@[simp, grind =]
theorem synthesisCLM_apply (ψ : ι → H) (a : EuclideanSpace 𝕜 ι) :
    synthesisCLM 𝕜 ψ a = ∑ i, a i • ψ i := by
  change TauCeti.synthesisMap 𝕜 ψ a = _
  exact TauCeti.synthesisMap_apply ψ a

/-- Evaluation of `PaperLib.InnerProductSpace.synthesisCLM` on a standard basis vector. -/
theorem synthesisCLM_single [DecidableEq ι] (ψ : ι → H) (i : ι) (c : 𝕜) :
    synthesisCLM 𝕜 ψ (EuclideanSpace.single i c) = c • ψ i := by
  change TauCeti.synthesisMap 𝕜 ψ (EuclideanSpace.single i c) = _
  exact TauCeti.synthesisMap_single ψ i c

/-- Operator-norm bound `‖analysisCLM 𝕜 ψ‖ ≤ √(∑ i, ‖ψ i‖ ^ 2)` via Cauchy--Schwarz. -/
theorem norm_analysisCLM_le (ψ : ι → H) :
    ‖analysisCLM 𝕜 ψ‖ ≤ √(∑ i, ‖ψ i‖ ^ 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Squared norm identity `‖analysisCLM 𝕜 ψ x‖ ^ 2 = ∑ i, ‖⟪ψ i, x⟫_𝕜‖ ^ 2`. -/
theorem norm_analysisCLM_apply_sq (ψ : ι → H) (x : H) :
    ‖analysisCLM 𝕜 ψ x‖ ^ 2 = ∑ i, ‖⟪ψ i, x⟫_𝕜‖ ^ 2 :=
  TauCeti.norm_analysisMap_sq ψ x

/-- The range of `PaperLib.InnerProductSpace.synthesisCLM 𝕜 ψ` is the linear span of the
dictionary `ψ`. -/
theorem range_synthesisCLM_eq_span (ψ : ι → H) :
    (synthesisCLM 𝕜 ψ).range = Submodule.span 𝕜 (Set.range ψ) := by
  change LinearMap.range (TauCeti.synthesisMap 𝕜 ψ) = _
  exact TauCeti.range_synthesisMap ψ

/-- The synthesis operator `PaperLib.InnerProductSpace.synthesisCLM 𝕜 ψ` is injective if and only
if `ψ` is linearly independent. -/
theorem injective_synthesisCLM_iff (ψ : ι → H) :
    Function.Injective (synthesisCLM 𝕜 ψ) ↔ LinearIndependent 𝕜 ψ := by
  change Function.Injective (TauCeti.synthesisMap 𝕜 ψ) ↔ _
  exact (TauCeti.linearIndependent_iff_injective_synthesisMap ψ).symm

/-- Adjoint pairing `⟪synthesisCLM 𝕜 ψ a, x⟫_𝕜 = ⟪a, analysisCLM 𝕜 ψ x⟫_𝕜`. -/
theorem inner_synthesisCLM_left (ψ : ι → H) (a : EuclideanSpace 𝕜 ι) (x : H) :
    ⟪synthesisCLM 𝕜 ψ a, x⟫_𝕜 = ⟪a, analysisCLM 𝕜 ψ x⟫_𝕜 :=
  TauCeti.inner_synthesisMap_left ψ a x

/-- For an orthonormal family `φ`, `PaperLib.InnerProductSpace.synthesisCLM 𝕜 φ` is an
isometry. -/
theorem isometry_synthesisCLM_of_orthonormal {φ : ι → H} (hφ : Orthonormal 𝕜 φ) :
    Isometry (synthesisCLM 𝕜 φ) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun a ↦ ?_
  have heq : synthesisCLM 𝕜 φ a = hφ.synthesisMapIsometry a := by
    rw [synthesisCLM_apply, hφ.synthesisMapIsometry_apply]
  rw [heq, LinearIsometry.norm_map]

/-- Coordinate formula for `analysisCLM 𝕜 ψ ∘L synthesisCLM 𝕜 ψ`. -/
theorem analysisCLM_comp_synthesisCLM_apply (ψ : ι → H) (a : EuclideanSpace 𝕜 ι) (i : ι) :
    (analysisCLM 𝕜 ψ ∘L synthesisCLM 𝕜 ψ) a i = ∑ j, ⟪ψ i, ψ j⟫_𝕜 * a j := by
  simp [mul_comm]

/-- `analysisCLM 𝕜 ψ ∘L synthesisCLM 𝕜 ψ` is the continuous linear map induced by the Gram matrix
`Matrix.gram 𝕜 ψ`. -/
theorem analysisCLM_comp_synthesisCLM_eq_gram [DecidableEq ι] (ψ : ι → H) :
    analysisCLM 𝕜 ψ ∘L synthesisCLM 𝕜 ψ =
      (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)).toContinuousLinearMap := by
  ext a i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.gram_apply, mul_comm]

/-- The Gram matrix `Matrix.gram 𝕜 ψ` is a unit if and only if `ψ` is linearly independent. -/
theorem isUnit_gram_iff_linearIndependent [DecidableEq ι] (ψ : ι → H) :
    IsUnit (Matrix.gram 𝕜 ψ) ↔ LinearIndependent 𝕜 ψ := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_gram_ne_zero_iff_linearIndependent]

end AnalysisSynthesis

/-! ### Adjoints and orthogonal projectors onto dictionary spans -/

section AdjointAndProjector

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Fintype ι]

/-- The Hilbert-space adjoint of `PaperLib.InnerProductSpace.analysisCLM 𝕜 ψ` is
`PaperLib.InnerProductSpace.synthesisCLM 𝕜 ψ`. -/
@[simp]
theorem adjoint_analysisCLM (ψ : ι → H) :
    (analysisCLM 𝕜 ψ).adjoint = synthesisCLM 𝕜 ψ := by
  ext a
  refine ext_inner_right 𝕜 fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_synthesisCLM_left]

/-- The Hilbert-space adjoint of `PaperLib.InnerProductSpace.synthesisCLM 𝕜 ψ` is
`PaperLib.InnerProductSpace.analysisCLM 𝕜 ψ`. -/
@[simp]
theorem adjoint_synthesisCLM (ψ : ι → H) :
    (synthesisCLM 𝕜 ψ).adjoint = analysisCLM 𝕜 ψ := by
  rw [← adjoint_analysisCLM, ContinuousLinearMap.adjoint_adjoint]

/-- The Gram operator `analysisCLM 𝕜 ψ ∘L synthesisCLM 𝕜 ψ` is invertible if and only if `ψ` is
linearly independent. -/
theorem isUnit_analysisCLM_comp_synthesisCLM_iff (ψ : ι → H) :
    IsUnit (analysisCLM 𝕜 ψ ∘L synthesisCLM 𝕜 ψ) ↔ LinearIndependent 𝕜 ψ := by
  rw [← adjoint_synthesisCLM, ContinuousLinearMap.isUnit_adjoint_comp_self_iff,
    injective_synthesisCLM_iff]

/-- **Orthogonal projector onto a finite dictionary span (operator-inverse form).** When `ψ` is
linearly independent, `(synthesisCLM 𝕜 ψ).range.starProjection` equals
`synthesisCLM 𝕜 ψ ∘L Ring.inverse (analysisCLM 𝕜 ψ ∘L synthesisCLM 𝕜 ψ) ∘L analysisCLM 𝕜 ψ`. -/
theorem starProjection_range_synthesisCLM_eq {ψ : ι → H} (hψ : LinearIndependent 𝕜 ψ) :
    (synthesisCLM 𝕜 ψ).range.starProjection =
      synthesisCLM 𝕜 ψ ∘L Ring.inverse (analysisCLM 𝕜 ψ ∘L synthesisCLM 𝕜 ψ) ∘L
        analysisCLM 𝕜 ψ := by
  have hunit : IsUnit ((synthesisCLM 𝕜 ψ).adjoint ∘L synthesisCLM 𝕜 ψ) := by
    rw [adjoint_synthesisCLM, isUnit_analysisCLM_comp_synthesisCLM_iff]
    exact hψ
  have hproj := ContinuousLinearMap.starProjection_range_eq hunit
  rwa [adjoint_synthesisCLM] at hproj

/-- **Orthogonal projector onto a finite dictionary span (Gram-matrix-inverse form).** When `ψ` is
linearly independent, `(synthesisCLM 𝕜 ψ).range.starProjection` equals
`synthesisCLM 𝕜 ψ ∘L (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)⁻¹).toContinuousLinearMap ∘L
analysisCLM 𝕜 ψ`. -/
theorem starProjection_range_synthesisCLM_eq_gram_inv [DecidableEq ι] {ψ : ι → H}
    (hψ : LinearIndependent 𝕜 ψ) :
    (synthesisCLM 𝕜 ψ).range.starProjection =
      synthesisCLM 𝕜 ψ ∘L (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)⁻¹).toContinuousLinearMap ∘L
        analysisCLM 𝕜 ψ := by
  rw [starProjection_range_synthesisCLM_eq hψ, analysisCLM_comp_synthesisCLM_eq_gram]
  have hdet : IsUnit (Matrix.gram 𝕜 ψ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_gram_iff_linearIndependent ψ).mpr hψ)
  have hunit : IsUnit (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)).toContinuousLinearMap := by
    rw [← analysisCLM_comp_synthesisCLM_eq_gram, isUnit_analysisCLM_comp_synthesisCLM_iff]
    exact hψ
  have hmul : (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)).toContinuousLinearMap ∘L
      (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)⁻¹).toContinuousLinearMap = 1 := by
    ext a
    rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_toContinuousLinearMap', ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ hdet, Matrix.toLpLin_one]
    rfl
  have hinv : Ring.inverse (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)).toContinuousLinearMap =
      (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)⁻¹).toContinuousLinearMap := by
    have heq := congrArg
      (Ring.inverse (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)).toContinuousLinearMap ∘L ·) hmul
    change (Ring.inverse (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)).toContinuousLinearMap *
      (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)).toContinuousLinearMap) *
      (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)⁻¹).toContinuousLinearMap =
      Ring.inverse (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)).toContinuousLinearMap * 1 at heq
    rw [Ring.inverse_mul_cancel _ hunit, one_mul, mul_one] at heq
    exact heq.symm
  rw [hinv]

/-- Span formulation of
`PaperLib.InnerProductSpace.starProjection_range_synthesisCLM_eq_gram_inv`. -/
theorem starProjection_span_eq_synthesisCLM_gram_inv [DecidableEq ι] {ψ : ι → H}
    (hψ : LinearIndependent 𝕜 ψ) {U : Submodule 𝕜 H} [U.HasOrthogonalProjection]
    (hU : Submodule.span 𝕜 (Set.range ψ) = U) :
    U.starProjection =
      synthesisCLM 𝕜 ψ ∘L (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)⁻¹).toContinuousLinearMap ∘L
        analysisCLM 𝕜 ψ := by
  subst hU
  have hspan : (synthesisCLM 𝕜 ψ).range = Submodule.span 𝕜 (Set.range ψ) :=
    range_synthesisCLM_eq_span ψ
  convert starProjection_range_synthesisCLM_eq_gram_inv hψ using 2
  exact hspan.symm

end AdjointAndProjector

/-! ### Petrov--Galerkin matrix and finite-section convergence -/

section PetrovGalerkin

variable (𝕜 : Type*) {H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The **Petrov--Galerkin overlap matrix** `(⟪ψ i, T (φ j)⟫_𝕜)ᵢⱼ : Matrix ι κ 𝕜` for a bounded
operator `T : H →L[𝕜] H`, trial dictionary `ψ : ι → H`, and test dictionary `φ : κ → H`. -/
@[expose]
def petrovMatrix (T : H →L[𝕜] H) (ψ : ι → H) (φ : κ → H) : Matrix ι κ 𝕜 :=
  Matrix.of fun i j ↦ ⟪ψ i, T (φ j)⟫_𝕜

variable {𝕜}

/-- Definitional formula for `PaperLib.InnerProductSpace.petrovMatrix`. -/
theorem petrovMatrix_def (T : H →L[𝕜] H) (ψ : ι → H) (φ : κ → H) :
    petrovMatrix 𝕜 T ψ φ = Matrix.of fun i j ↦ ⟪ψ i, T (φ j)⟫_𝕜 := rfl

/-- Entrywise evaluation of `PaperLib.InnerProductSpace.petrovMatrix`. -/
@[simp, grind =]
theorem petrovMatrix_apply (T : H →L[𝕜] H) (ψ : ι → H) (φ : κ → H) (i : ι) (j : κ) :
    petrovMatrix 𝕜 T ψ φ i j = ⟪ψ i, T (φ j)⟫_𝕜 := rfl

/-- For the identity operator and a single dictionary `ψ`, `petrovMatrix` reduces to the Gram
matrix `Matrix.gram 𝕜 ψ`. -/
@[simp]
theorem petrovMatrix_id_self (ψ : ι → H) :
    petrovMatrix 𝕜 (ContinuousLinearMap.id 𝕜 H) ψ ψ = Matrix.gram 𝕜 ψ := by
  ext i j
  simp [Matrix.gram_apply]

/-- Operator factorization of the Petrov--Galerkin matrix:
`(Matrix.toEuclideanLin (petrovMatrix 𝕜 T ψ φ)).toContinuousLinearMap =
analysisCLM 𝕜 ψ ∘L T ∘L synthesisCLM 𝕜 φ`. -/
theorem toEuclideanLin_petrovMatrix [Fintype ι] [Fintype κ] [DecidableEq κ] (T : H →L[𝕜] H)
    (ψ : ι → H) (φ : κ → H) :
    (Matrix.toEuclideanLin (petrovMatrix 𝕜 T ψ φ)).toContinuousLinearMap =
      analysisCLM 𝕜 ψ ∘L T ∘L synthesisCLM 𝕜 φ := by
  ext a i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, map_sum, map_smul, mul_comm]

private lemma continuousAt_matrix_nonsing_inv [Fintype ι] [DecidableEq ι] {G : Matrix ι ι 𝕜}
    (hG : IsUnit G) : ContinuousAt (fun A : Matrix ι ι 𝕜 ↦ A⁻¹) G := by
  have hdet : G.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hG).ne_zero
  refine _root_.continuousAt_matrix_inv G ?_
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet

/-- **One-sided Petrov--Galerkin convergence.** If `ψ` is linearly independent and `Gψ` and `A`
converge to `Matrix.gram 𝕜 ψ` and `petrovMatrix 𝕜 T ψ φ` respectively, then
`synthesisCLM 𝕜 ψ ∘L (Matrix.toEuclideanLin ((Gψ M)⁻¹ * A M)).toContinuousLinearMap` converges in
operator norm to `(synthesisCLM 𝕜 ψ).range.starProjection ∘L T ∘L synthesisCLM 𝕜 φ`. -/
theorem tendsto_synthesisCLM_comp_inv_mul [CompleteSpace H] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {T : H →L[𝕜] H} {ψ : ι → H} {φ : κ → H}
    (hψ : LinearIndependent 𝕜 ψ) {α : Type*} {l : Filter α}
    {Gψ : α → Matrix ι ι 𝕜} {A : α → Matrix ι κ 𝕜}
    (hGψ : Tendsto Gψ l (𝓝 (Matrix.gram 𝕜 ψ)))
    (hA : Tendsto A l (𝓝 (petrovMatrix 𝕜 T ψ φ))) :
    Tendsto
      (fun M ↦ synthesisCLM 𝕜 ψ ∘L
        (Matrix.toEuclideanLin ((Gψ M)⁻¹ * A M)).toContinuousLinearMap)
      l (𝓝 ((synthesisCLM 𝕜 ψ).range.starProjection ∘L T ∘L synthesisCLM 𝕜 φ)) := by
  have hunit : IsUnit (Matrix.gram 𝕜 ψ) := (isUnit_gram_iff_linearIndependent ψ).mpr hψ
  have hinv : Tendsto (fun M ↦ (Gψ M)⁻¹) l (𝓝 (Matrix.gram 𝕜 ψ)⁻¹) :=
    (continuousAt_matrix_nonsing_inv hunit).tendsto.comp hGψ
  have hprod : Tendsto (fun M ↦ (Gψ M)⁻¹ * A M) l
      (𝓝 ((Matrix.gram 𝕜 ψ)⁻¹ * petrovMatrix 𝕜 T ψ φ)) :=
    (continuous_fst.matrix_mul continuous_snd).tendsto _ |>.comp (hinv.prodMk_nhds hA)
  have hcont : Continuous
      (fun B : Matrix ι κ 𝕜 ↦ (Matrix.toEuclideanLin B).toContinuousLinearMap) := by
    let L : Matrix ι κ 𝕜 →ₗ[𝕜] (EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 ι) :=
      LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toEuclideanLin.toLinearMap
    exact LinearMap.continuous_of_finiteDimensional L
  have hclm : Tendsto
      (fun M ↦ (Matrix.toEuclideanLin ((Gψ M)⁻¹ * A M)).toContinuousLinearMap)
      l (𝓝 (Matrix.toEuclideanLin ((Matrix.gram 𝕜 ψ)⁻¹ *
        petrovMatrix 𝕜 T ψ φ)).toContinuousLinearMap) :=
    (hcont.tendsto _).comp hprod
  have hcomp : Tendsto
      (fun M ↦ synthesisCLM 𝕜 ψ ∘L
        (Matrix.toEuclideanLin ((Gψ M)⁻¹ * A M)).toContinuousLinearMap)
      l (𝓝 (synthesisCLM 𝕜 ψ ∘L (Matrix.toEuclideanLin ((Matrix.gram 𝕜 ψ)⁻¹ *
        petrovMatrix 𝕜 T ψ φ)).toContinuousLinearMap)) :=
    ((ContinuousLinearMap.compL 𝕜 (EuclideanSpace 𝕜 κ) (EuclideanSpace 𝕜 ι) H
      (synthesisCLM 𝕜 ψ)).continuous.tendsto _).comp hclm
  have hlim : synthesisCLM 𝕜 ψ ∘L (Matrix.toEuclideanLin ((Matrix.gram 𝕜 ψ)⁻¹ *
      petrovMatrix 𝕜 T ψ φ)).toContinuousLinearMap =
      (synthesisCLM 𝕜 ψ).range.starProjection ∘L T ∘L synthesisCLM 𝕜 φ := by
    have hmul : (Matrix.toEuclideanLin ((Matrix.gram 𝕜 ψ)⁻¹ *
        petrovMatrix 𝕜 T ψ φ)).toContinuousLinearMap =
        (Matrix.toEuclideanLin (Matrix.gram 𝕜 ψ)⁻¹).toContinuousLinearMap ∘L
          (Matrix.toEuclideanLin (petrovMatrix 𝕜 T ψ φ)).toContinuousLinearMap := by
      ext a
      rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap',
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    rw [hmul, toEuclideanLin_petrovMatrix, starProjection_range_synthesisCLM_eq_gram_inv hψ]
    simp only [ContinuousLinearMap.comp_assoc]
  rwa [hlim] at hcomp

/-- **Two-sided Petrov--Galerkin convergence.** If both `ψ` and `φ` are linearly independent and
`Gψ`, `Gφ`, `A` converge to `Matrix.gram 𝕜 ψ`, `Matrix.gram 𝕜 φ`, and `petrovMatrix 𝕜 T ψ φ`
respectively, then `synthesisCLM 𝕜 ψ ∘L
(Matrix.toEuclideanLin ((Gψ M)⁻¹ * A M * (Gφ M)⁻¹)).toContinuousLinearMap ∘L analysisCLM 𝕜 φ`
converges in operator norm to
`(synthesisCLM 𝕜 ψ).range.starProjection ∘L T ∘L (synthesisCLM 𝕜 φ).range.starProjection`. -/
theorem tendsto_petrovGalerkin_twoSided [CompleteSpace H] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {T : H →L[𝕜] H} {ψ : ι → H} {φ : κ → H}
    (hψ : LinearIndependent 𝕜 ψ) (hφ : LinearIndependent 𝕜 φ)
    {α : Type*} {l : Filter α}
    {Gψ : α → Matrix ι ι 𝕜} {Gφ : α → Matrix κ κ 𝕜} {A : α → Matrix ι κ 𝕜}
    (hGψ : Tendsto Gψ l (𝓝 (Matrix.gram 𝕜 ψ)))
    (hGφ : Tendsto Gφ l (𝓝 (Matrix.gram 𝕜 φ)))
    (hA : Tendsto A l (𝓝 (petrovMatrix 𝕜 T ψ φ))) :
    Tendsto
      (fun M ↦ synthesisCLM 𝕜 ψ ∘L
        (Matrix.toEuclideanLin ((Gψ M)⁻¹ * A M * (Gφ M)⁻¹)).toContinuousLinearMap ∘L
          analysisCLM 𝕜 φ)
      l (𝓝 ((synthesisCLM 𝕜 ψ).range.starProjection ∘L T ∘L
        (synthesisCLM 𝕜 φ).range.starProjection)) := by
  have h1 := tendsto_synthesisCLM_comp_inv_mul hψ hGψ hA
  have hunitφ : IsUnit (Matrix.gram 𝕜 φ) := (isUnit_gram_iff_linearIndependent φ).mpr hφ
  have hinvφ : Tendsto (fun M ↦ (Gφ M)⁻¹) l (𝓝 (Matrix.gram 𝕜 φ)⁻¹) :=
    (continuousAt_matrix_nonsing_inv hunitφ).tendsto.comp hGφ
  have hcontφ : Continuous
      (fun B : Matrix κ κ 𝕜 ↦ (Matrix.toEuclideanLin B).toContinuousLinearMap) := by
    let L : Matrix κ κ 𝕜 →ₗ[𝕜] (EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) :=
      LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toEuclideanLin.toLinearMap
    exact LinearMap.continuous_of_finiteDimensional L
  have hclmφ : Tendsto
      (fun M ↦ (Matrix.toEuclideanLin (Gφ M)⁻¹).toContinuousLinearMap ∘L analysisCLM 𝕜 φ)
      l (𝓝 ((Matrix.toEuclideanLin (Matrix.gram 𝕜 φ)⁻¹).toContinuousLinearMap ∘L
        analysisCLM 𝕜 φ)) :=
    (((ContinuousLinearMap.compL 𝕜 H (EuclideanSpace 𝕜 κ) (EuclideanSpace 𝕜 κ)).flip
      (analysisCLM 𝕜 φ)).continuous.tendsto _).comp
      ((hcontφ.tendsto _).comp hinvφ)
  have hcomp := ((ContinuousLinearMap.compL 𝕜 H (EuclideanSpace 𝕜 κ) H).continuous₂.tendsto
    (_, _)).comp (h1.prodMk_nhds hclmφ)
  have hfun : (fun M ↦
      (synthesisCLM 𝕜 ψ ∘L (Matrix.toEuclideanLin ((Gψ M)⁻¹ * A M)).toContinuousLinearMap) ∘L
        ((Matrix.toEuclideanLin (Gφ M)⁻¹).toContinuousLinearMap ∘L analysisCLM 𝕜 φ)) =
      (fun M ↦ synthesisCLM 𝕜 ψ ∘L
        (Matrix.toEuclideanLin ((Gψ M)⁻¹ * A M * (Gφ M)⁻¹)).toContinuousLinearMap ∘L
          analysisCLM 𝕜 φ) := by
    ext M x
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hlim :
      ((synthesisCLM 𝕜 ψ).range.starProjection ∘L T ∘L synthesisCLM 𝕜 φ) ∘L
        ((Matrix.toEuclideanLin (Matrix.gram 𝕜 φ)⁻¹).toContinuousLinearMap ∘L
          analysisCLM 𝕜 φ) =
      (synthesisCLM 𝕜 ψ).range.starProjection ∘L T ∘L (synthesisCLM 𝕜 φ).range.starProjection := by
    rw [starProjection_range_synthesisCLM_eq_gram_inv hφ]
    simp only [ContinuousLinearMap.comp_assoc]
  simpa only [Function.comp_def, Function.uncurry_apply_pair, ContinuousLinearMap.compL_apply,
    hfun, hlim] using hcomp

end PetrovGalerkin

/-! ### Dense trial-space convergence and variational Rayleigh principle -/

section DenseTrialAndVariational

variable {𝕜 H κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype κ]

/-- **Strong convergence of orthogonal projections from dense approximating subspaces.** If
`Metric.infDist g (V N : Set H) → 0` for every `g : H`, then `(V N).starProjection g → g` in
`H`. -/
theorem tendsto_starProjection_of_tendsto_infDist {V : ℕ → Submodule 𝕜 H}
    [∀ N, (V N).HasOrthogonalProjection]
    (hV : ∀ g : H, Tendsto (fun N ↦ Metric.infDist g (V N : Set H)) atTop (𝓝 0)) (g : H) :
    Tendsto (fun N ↦ (V N).starProjection g) atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have heq : (fun N ↦ ‖(V N).starProjection g - g‖) =
      fun N ↦ Metric.infDist g (V N : Set H) := by
    ext N
    rw [norm_sub_rev, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
  rw [heq]
  exact hV g

/-- **Operator-norm convergence of projected forward maps out of a finite dictionary.** Under the
density assumption `∀ g, Tendsto (fun N ↦ Metric.infDist g (V N : Set H)) atTop (𝓝 0)`,
`(V N).starProjection ∘L T ∘L synthesisCLM 𝕜 φ` converges to `T ∘L synthesisCLM 𝕜 φ` in operator
norm on `EuclideanSpace 𝕜 κ →L[𝕜] H`. -/
theorem tendsto_starProjection_comp_synthesisCLM (T : H →L[𝕜] H) (φ : κ → H)
    {V : ℕ → Submodule 𝕜 H} [∀ N, (V N).HasOrthogonalProjection]
    (hV : ∀ g : H, Tendsto (fun N ↦ Metric.infDist g (V N : Set H)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (V N).starProjection ∘L T ∘L synthesisCLM 𝕜 φ) atTop
      (𝓝 (T ∘L synthesisCLM 𝕜 φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N ↦ ∑ j, ‖(V N).starProjection (T (φ j)) - T (φ j)‖)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
  · refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun a ↦ ?_
    have hdiff : ((V N).starProjection ∘L T ∘L synthesisCLM 𝕜 φ - T ∘L synthesisCLM 𝕜 φ) a =
        ∑ j, a j • ((V N).starProjection (T (φ j)) - T (φ j)) := by
      simp [map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]
    rw [hdiff]
    calc ‖∑ j, a j • ((V N).starProjection (T (φ j)) - T (φ j))‖
        ≤ ∑ j, ‖a j • ((V N).starProjection (T (φ j)) - T (φ j))‖ := norm_sum_le _ _
      _ = ∑ j, ‖a j‖ * ‖(V N).starProjection (T (φ j)) - T (φ j)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
      _ ≤ ∑ j, ‖a‖ * ‖(V N).starProjection (T (φ j)) - T (φ j)‖ := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le a j) (norm_nonneg _)
      _ = (∑ j, ‖(V N).starProjection (T (φ j)) - T (φ j)‖) * ‖a‖ := by
          rw [← Finset.mul_sum, mul_comm]
  · simpa using tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_starProjection_of_tendsto_infDist hV (T (φ j)))

/-- **Rich-trial-space convergence of the right singular-mode operator.**
Under `∀ g, Tendsto (fun N ↦ Metric.infDist g (V N : Set H)) atTop (𝓝 0)`,
`analysisCLM 𝕜 φ ∘L T.adjoint ∘L (V N).starProjection ∘L T ∘L synthesisCLM 𝕜 φ` converges in
operator norm on `EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ` to
`analysisCLM 𝕜 φ ∘L T.adjoint ∘L T ∘L synthesisCLM 𝕜 φ`. -/
theorem tendsto_analysisCLM_adjoint_comp_starProjection [CompleteSpace H] (T : H →L[𝕜] H)
    (φ : κ → H) {V : ℕ → Submodule 𝕜 H} [∀ N, (V N).HasOrthogonalProjection]
    (hV : ∀ g : H, Tendsto (fun N ↦ Metric.infDist g (V N : Set H)) atTop (𝓝 0)) :
    Tendsto
      (fun N ↦ analysisCLM 𝕜 φ ∘L T.adjoint ∘L (V N).starProjection ∘L T ∘L synthesisCLM 𝕜 φ)
      atTop (𝓝 (analysisCLM 𝕜 φ ∘L T.adjoint ∘L T ∘L synthesisCLM 𝕜 φ)) := by
  have hL := (ContinuousLinearMap.compL 𝕜 (EuclideanSpace 𝕜 κ) H (EuclideanSpace 𝕜 κ)
    (analysisCLM 𝕜 φ ∘L T.adjoint)).continuous.tendsto _ |>.comp
    (tendsto_starProjection_comp_synthesisCLM T φ hV)
  simpa only [Function.comp_def, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_assoc] using hL

section Variational

variable [CompleteSpace H]

/-- Sesquilinear pairing of `analysisCLM 𝕜 φ ∘L A.adjoint ∘L A ∘L synthesisCLM 𝕜 φ` equals
`⟪A (synthesisCLM 𝕜 φ a), A (synthesisCLM 𝕜 φ b)⟫_𝕜`. -/
theorem inner_petrovNormalOp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (A : H →L[𝕜] F) (φ : κ → H) (a b : EuclideanSpace 𝕜 κ) :
    ⟪(analysisCLM 𝕜 φ ∘L A.adjoint ∘L A ∘L synthesisCLM 𝕜 φ) a, b⟫_𝕜 =
      ⟪A (synthesisCLM 𝕜 φ a), A (synthesisCLM 𝕜 φ b)⟫_𝕜 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← adjoint_synthesisCLM,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

/-- Quadratic form of `analysisCLM 𝕜 φ ∘L A.adjoint ∘L A ∘L synthesisCLM 𝕜 φ`:
`RCLike.re ⟪(analysisCLM 𝕜 φ ∘L A.adjoint ∘L A ∘L synthesisCLM 𝕜 φ) a, a⟫_𝕜 =
‖A (synthesisCLM 𝕜 φ a)‖ ^ 2`. -/
theorem re_inner_petrovNormalOp_self {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (A : H →L[𝕜] F) (φ : κ → H) (a : EuclideanSpace 𝕜 κ) :
    RCLike.re ⟪(analysisCLM 𝕜 φ ∘L A.adjoint ∘L A ∘L synthesisCLM 𝕜 φ) a, a⟫_𝕜 =
      ‖A (synthesisCLM 𝕜 φ a)‖ ^ 2 := by
  rw [inner_petrovNormalOp, inner_self_eq_norm_sq]

/-- Symmetry of the right singular-mode Gram operator
`analysisCLM 𝕜 φ ∘L A.adjoint ∘L A ∘L synthesisCLM 𝕜 φ`. -/
theorem isSymmetric_petrovNormalOp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (A : H →L[𝕜] F) (φ : κ → H) :
    ((analysisCLM 𝕜 φ ∘L A.adjoint ∘L A ∘L synthesisCLM 𝕜 φ :
      EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) :
      EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 κ).IsSymmetric := by
  intro a b
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [inner_petrovNormalOp, ← inner_conj_symm, ← inner_petrovNormalOp, inner_conj_symm]

/-- Positivity of the right singular-mode Gram operator
`analysisCLM 𝕜 φ ∘L A.adjoint ∘L A ∘L synthesisCLM 𝕜 φ`. -/
theorem isPositive_petrovNormalOp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (A : H →L[𝕜] F) (φ : κ → H) :
    ((analysisCLM 𝕜 φ ∘L A.adjoint ∘L A ∘L synthesisCLM 𝕜 φ :
      EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) :
      EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 κ).IsPositive :=
  ⟨isSymmetric_petrovNormalOp A φ, fun a ↦ by
    change 0 ≤ RCLike.re ⟪(analysisCLM 𝕜 φ ∘L A.adjoint ∘L A ∘L synthesisCLM 𝕜 φ) a, a⟫_𝕜
    rw [re_inner_petrovNormalOp_self]
    positivity⟩

/-- **Courant--Fischer Rayleigh-quotient formula for right singular-mode eigenvalues.**
For `T : H →L[𝕜] H` and `φ : κ → H`, the `k`-th decreasingly sorted eigenvalue of
`analysisCLM 𝕜 φ ∘L T.adjoint ∘L T ∘L synthesisCLM 𝕜 φ` is the Courant--Fischer max-min of
`‖T (synthesisCLM 𝕜 φ a)‖ ^ 2` over unit coefficient vectors `a` in `(k + 1)`-dimensional
subspaces of `EuclideanSpace 𝕜 κ`. -/
theorem eigenvalues_petrovNormalOp_eq_rayleigh (T : H →L[𝕜] H) (φ : κ → H) {m : ℕ}
    (hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 κ) = m) (k : Fin m) :
    (isSymmetric_petrovNormalOp T φ).eigenvalues hm k =
      ⨆ V : {V : Submodule 𝕜 (EuclideanSpace 𝕜 κ) // Module.finrank 𝕜 V = (k : ℕ) + 1},
        ⨅ a : {a : EuclideanSpace 𝕜 κ // a ∈ (V : Submodule 𝕜 (EuclideanSpace 𝕜 κ)) ∧ ‖a‖ = 1},
          ‖T (synthesisCLM 𝕜 φ (a : EuclideanSpace 𝕜 κ))‖ ^ 2 := by
  rw [(isSymmetric_petrovNormalOp T φ).eigenvalues_eq_iSup_iInf_re_inner hm k]
  refine iSup_congr fun V ↦ iInf_congr fun a ↦ ?_
  change RCLike.re ⟪(analysisCLM 𝕜 φ ∘L T.adjoint ∘L T ∘L synthesisCLM 𝕜 φ) a, a⟫_𝕜 = _
  exact re_inner_petrovNormalOp_self T φ a

private lemma petrovProjectedOp_eq (T : H →L[𝕜] H) (φ : κ → H) (V : Submodule 𝕜 H)
    [V.HasOrthogonalProjection] :
    analysisCLM 𝕜 φ ∘L T.adjoint ∘L V.starProjection ∘L T ∘L synthesisCLM 𝕜 φ =
      analysisCLM 𝕜 φ ∘L (V.starProjection ∘L T).adjoint ∘L
        (V.starProjection ∘L T) ∘L synthesisCLM 𝕜 φ := by
  have hadj : V.starProjection.adjoint = V.starProjection := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (isSelfAdjoint_starProjection V).star_eq
  have hidem (y : H) : V.starProjection (V.starProjection y) = V.starProjection y :=
    Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem y)
  rw [ContinuousLinearMap.adjoint_comp, hadj]
  ext a
  simp only [ContinuousLinearMap.comp_apply, hidem]

/-- **Symmetry of the trial-projected right singular-mode operator.** -/
theorem isSymmetric_petrovProjectedOp (T : H →L[𝕜] H) (φ : κ → H) (V : Submodule 𝕜 H)
    [V.HasOrthogonalProjection] :
    ((analysisCLM 𝕜 φ ∘L T.adjoint ∘L V.starProjection ∘L T ∘L synthesisCLM 𝕜 φ :
      EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) :
      EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 κ).IsSymmetric := by
  rw [petrovProjectedOp_eq]
  exact isSymmetric_petrovNormalOp (V.starProjection ∘L T) φ

/-- **Monotonicity of right singular-mode eigenvalues under trial projection.** For any
projection `P_V = V.starProjection`, the `k`-th eigenvalue of
`analysisCLM 𝕜 φ ∘L T.adjoint ∘L P_V ∘L T ∘L synthesisCLM 𝕜 φ` is at most the `k`-th eigenvalue of
`analysisCLM 𝕜 φ ∘L T.adjoint ∘L T ∘L synthesisCLM 𝕜 φ`. -/
theorem eigenvalues_petrovProjected_le (T : H →L[𝕜] H) (φ : κ → H) (V : Submodule 𝕜 H)
    [V.HasOrthogonalProjection] {m : ℕ} (hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 κ) = m)
    (k : Fin m) :
    (isSymmetric_petrovProjectedOp T φ V).eigenvalues hm k ≤
      (isSymmetric_petrovNormalOp T φ).eigenvalues hm k := by
  refine (isSymmetric_petrovProjectedOp T φ V).eigenvalue_mono
    (isSymmetric_petrovNormalOp T φ) hm (fun a ↦ ?_) k
  have hproj : ((analysisCLM 𝕜 φ ∘L T.adjoint ∘L V.starProjection ∘L T ∘L synthesisCLM 𝕜 φ :
      EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) :
      EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 κ) a =
      (analysisCLM 𝕜 φ ∘L (V.starProjection ∘L T).adjoint ∘L
        (V.starProjection ∘L T) ∘L synthesisCLM 𝕜 φ) a :=
    congrArg (fun M : EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ ↦ M a)
      (petrovProjectedOp_eq T φ V)
  change RCLike.re ⟪((analysisCLM 𝕜 φ ∘L T.adjoint ∘L V.starProjection ∘L T ∘L synthesisCLM 𝕜 φ :
      EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) :
      EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 κ) a, a⟫_𝕜 ≤
    RCLike.re ⟪(analysisCLM 𝕜 φ ∘L T.adjoint ∘L T ∘L synthesisCLM 𝕜 φ) a, a⟫_𝕜
  rw [hproj, re_inner_petrovNormalOp_self, re_inner_petrovNormalOp_self,
    ContinuousLinearMap.comp_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le _) 2

/-- **Eigenvalue convergence under dense trial spaces.** Under
`∀ g, Tendsto (fun N ↦ Metric.infDist g (V N : Set H)) atTop (𝓝 0)`, the `k`-th eigenvalue of
`analysisCLM 𝕜 φ ∘L T.adjoint ∘L (V N).starProjection ∘L T ∘L synthesisCLM 𝕜 φ` converges to the
`k`-th eigenvalue of `analysisCLM 𝕜 φ ∘L T.adjoint ∘L T ∘L synthesisCLM 𝕜 φ`. -/
theorem tendsto_eigenvalues_petrovNormalOp (T : H →L[𝕜] H) (φ : κ → H)
    {V : ℕ → Submodule 𝕜 H} [∀ N, (V N).HasOrthogonalProjection]
    (hV : ∀ g : H, Tendsto (fun N ↦ Metric.infDist g (V N : Set H)) atTop (𝓝 0))
    {m : ℕ} (hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 κ) = m) (k : Fin m) :
    Tendsto (fun N ↦ (isSymmetric_petrovProjectedOp T φ (V N)).eigenvalues hm k) atTop
      (𝓝 ((isSymmetric_petrovNormalOp T φ).eigenvalues hm k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_analysisCLM_adjoint_comp_starProjection T φ hV)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hnorm
  simpa only [Real.norm_eq_abs] using
    LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm
      (isSymmetric_petrovProjectedOp T φ (V N)) (isSymmetric_petrovNormalOp T φ) hm k

/-- **Finite-dimensional squared singular-value identity.** When `H` is finite-dimensional, the
`k`-th squared singular value of `T ∘L synthesisCLM 𝕜 φ` equals the `k`-th eigenvalue of
`analysisCLM 𝕜 φ ∘L T.adjoint ∘L T ∘L synthesisCLM 𝕜 φ`. -/
theorem sq_singularValues_comp_synthesisCLM_eq_eigenvalues [FiniteDimensional 𝕜 H]
    (T : H →L[𝕜] H) (φ : κ → H) {m : ℕ} (hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 κ) = m)
    {k : ℕ} (hk : k < m) :
    ((T ∘L synthesisCLM 𝕜 φ : EuclideanSpace 𝕜 κ →L[𝕜] H) :
      EuclideanSpace 𝕜 κ →ₗ[𝕜] H).singularValues k ^ 2 =
      (isSymmetric_petrovNormalOp T φ).eigenvalues hm ⟨k, hk⟩ := by
  let L : EuclideanSpace 𝕜 κ →L[𝕜] H := T ∘L synthesisCLM 𝕜 φ
  have hgram : (L : EuclideanSpace 𝕜 κ →ₗ[𝕜] H).adjoint ∘ₗ (L : EuclideanSpace 𝕜 κ →ₗ[𝕜] H) =
      ((analysisCLM 𝕜 φ ∘L T.adjoint ∘L T ∘L synthesisCLM 𝕜 φ :
        EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) :
        EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 κ) := by
    rw [ContinuousLinearMap.adjoint_toLinearMap, ← ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.adjoint_comp, adjoint_synthesisCLM]
    dsimp only [L]
    rw [ContinuousLinearMap.comp_assoc]
  rw [LinearMap.sq_singularValues_of_lt _ hm hk]
  exact congrArg (fun f ↦ f ⟨k, hk⟩)
    (LinearMap.IsSymmetric.eigenvalues_congr hgram
      (L : EuclideanSpace 𝕜 κ →ₗ[𝕜] H).isSymmetric_adjoint_comp_self
      (isSymmetric_petrovNormalOp T φ) hm)

end Variational

end DenseTrialAndVariational

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` separation witnesses -/

section SeparationWitnesses

/-- **Positive separation witness in `EuclideanSpace ℝ (Fin 2)`:** the non-orthogonal linearly
independent dictionary `ψ = ![!₂[1, 0], !₂[1, 1]]` has invertible Gram matrix, nontrivial
orthogonal projector `synthesisCLM ℝ ψ ∘L (Matrix.gram ℝ ψ)⁻¹ ∘L analysisCLM ℝ ψ = 1`, and
strictly differs from the unnormalized frame operator `synthesisCLM ℝ ψ ∘L analysisCLM ℝ ψ`. -/
theorem exists_nonorthogonal_frame_projector_fin_two :
    ∃ ψ : Fin 2 → EuclideanSpace ℝ (Fin 2),
      LinearIndependent ℝ ψ ∧
      ¬ Orthonormal ℝ ψ ∧
      IsUnit (Matrix.gram ℝ ψ) ∧
      (synthesisCLM ℝ ψ).range.starProjection =
        synthesisCLM ℝ ψ ∘L (Matrix.toEuclideanLin (Matrix.gram ℝ ψ)⁻¹).toContinuousLinearMap ∘L
          analysisCLM ℝ ψ ∧
      synthesisCLM ℝ ψ ∘L analysisCLM ℝ ψ ≠ (synthesisCLM ℝ ψ).range.starProjection := by
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
  have hli : LinearIndependent ℝ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h1 : a 1 = 0 := by
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ha
      simpa [ψ, Fin.sum_univ_two] using hcoord
    have h0 : a 0 = 0 := by
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ha
      simpa [ψ, Fin.sum_univ_two, h1] using hcoord
    fin_cases i <;> assumption
  have hnot_ortho : ¬ Orthonormal ℝ ψ := by
    intro ho
    have h01 : ⟪ψ 0, ψ 1⟫_ℝ = 0 := ho.2 (by decide : (0 : Fin 2) ≠ 1)
    simp [ψ, PiLp.inner_apply, Fin.sum_univ_two] at h01
  have hunit : IsUnit (Matrix.gram ℝ ψ) := (isUnit_gram_iff_linearIndependent ψ).mpr hli
  have hproj := starProjection_range_synthesisCLM_eq_gram_inv hli
  have hne : synthesisCLM ℝ ψ ∘L analysisCLM ℝ ψ ≠ (synthesisCLM ℝ ψ).range.starProjection := by
    intro heq
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      L (ψ 0)) heq
    have hLHS : (synthesisCLM ℝ ψ ∘L analysisCLM ℝ ψ) (ψ 0) 0 = 2 := by
      simp [ψ, Fin.sum_univ_two, PiLp.inner_apply]
      norm_num
    have hRHS : (synthesisCLM ℝ ψ).range.starProjection (ψ 0) 0 = 1 := by
      have hmem : ψ 0 ∈ (synthesisCLM ℝ ψ).range := by
        rw [range_synthesisCLM_eq_span]
        exact Submodule.subset_span ⟨0, rfl⟩
      rw [Submodule.starProjection_eq_self_iff.mpr hmem]
      simp [ψ]
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hv
    linarith
  exact ⟨ψ, hli, hnot_ortho, hunit, hproj, hne⟩

/-- **Negative separation witness in `EuclideanSpace ℝ (Fin 2)`:** the linearly dependent
rank-deficient dictionary `ψ = ![!₂[1, 0], !₂[2, 0]]` has singular Gram matrix
(`¬ IsUnit (Matrix.gram ℝ ψ)`), non-invertible Gram operator `analysisCLM ℝ ψ ∘L synthesisCLM ℝ ψ`,
and its totalized Gram-inverse formula vanishes while `(synthesisCLM ℝ ψ).range.starProjection` is
nonzero. -/
theorem exists_rank_deficient_gram_fin_two :
    ∃ ψ : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ¬ LinearIndependent ℝ ψ ∧
      ¬ IsUnit (Matrix.gram ℝ ψ) ∧
      ¬ IsUnit (analysisCLM ℝ ψ ∘L synthesisCLM ℝ ψ) ∧
      synthesisCLM ℝ ψ ∘L (Matrix.toEuclideanLin (Matrix.gram ℝ ψ)⁻¹).toContinuousLinearMap ∘L
        analysisCLM ℝ ψ = 0 ∧
      (synthesisCLM ℝ ψ).range.starProjection ≠ 0 := by
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0]]
  have hnli : ¬ LinearIndependent ℝ ψ := by
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : (2 : ℝ) • ψ 0 + (-1 : ℝ) • ψ 1 = 0 := by
      ext i
      fin_cases i <;> simp [ψ]
    have ha := hli ![2, -1] (by simpa [Fin.sum_univ_two] using hsum) 0
    norm_num at ha
  have hnunitG : ¬ IsUnit (Matrix.gram ℝ ψ) :=
    mt (isUnit_gram_iff_linearIndependent ψ).mp hnli
  have hnunitOp : ¬ IsUnit (analysisCLM ℝ ψ ∘L synthesisCLM ℝ ψ) :=
    mt (isUnit_analysisCLM_comp_synthesisCLM_iff ψ).mp hnli
  have hdet0 : ¬ IsUnit (Matrix.gram ℝ ψ).det := by
    rwa [← Matrix.isUnit_iff_isUnit_det]
  have hzero : synthesisCLM ℝ ψ ∘L
      (Matrix.toEuclideanLin (Matrix.gram ℝ ψ)⁻¹).toContinuousLinearMap ∘L analysisCLM ℝ ψ = 0 := by
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet0, map_zero, map_zero,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  have hproj_ne : (synthesisCLM ℝ ψ).range.starProjection ≠ 0 := by
    intro h0
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      L (ψ 0)) h0
    have hmem : ψ 0 ∈ (synthesisCLM ℝ ψ).range := by
      rw [range_synthesisCLM_eq_span]
      exact Submodule.subset_span ⟨0, rfl⟩
    rw [Submodule.starProjection_eq_self_iff.mpr hmem] at hv
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hv
    simp [ψ] at h00
  exact ⟨ψ, hnli, hnunitG, hnunitOp, hzero, hproj_ne⟩

end SeparationWitnesses

end PaperLib.InnerProductSpace
