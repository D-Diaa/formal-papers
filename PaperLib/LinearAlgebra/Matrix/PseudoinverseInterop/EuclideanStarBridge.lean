module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.RingTheory.CoreInverse.StarPenrose
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Interoperability Between Matrix, Star-Ring, and Euclidean Linear-Map Pseudoinverses

This module establishes the three-way equivalence between:

1. Matrix generalized inverses (`Matrix.IsInnerInverse`, `Matrix.IsOuterInverse`,
   `Matrix.IsReflexiveInverse`, `Matrix.IsLeastSquaresInverse`, `Matrix.IsMinNormInverse`,
   `Matrix.IsMoorePenroseInverse`, and `Matrix.pinv`) from
   `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`;
2. Abstract ring and star-ring generalized inverses (`IsInnerInverse`, `IsSemigroupInverse`,
   `StarRing.IsOneThreeInverse`, `StarRing.IsOneFourInverse`, `StarRing.IsMoorePenroseInverse`,
   and `StarRing.moorePenroseInverse`) from `PaperLib.RingTheory.CoreInverse.StarPenrose`; and
3. Euclidean linear-map Moore–Penrose inverses (`LinearMap.IsMoorePenroseInverse` and
   `LinearMap.moorePenroseInverse`) from `TauCeti.Analysis.InnerProductSpace.MoorePenrose`.

It further identifies the orthogonal projections onto the range, kernel, and orthogonal complement
of the kernel of `A.toEuclideanLin` with `(A * A.pinv).toEuclideanLin`,
`(1 - A.pinv * A).toEuclideanLin`, and `(A.pinv * A).toEuclideanLin`, derives the minimum-norm
least-squares optimality characterizations across all three carriers, and verifies concrete
rank-deficient `2 × 2` and rectangular `2 × 1` witnesses over `ℝ`. All results are proved under
standard Lean axioms.

## Main declarations

- `Matrix.PseudoinverseInterop.isInnerInverse_iff_ringInnerInverse`,
  `Matrix.PseudoinverseInterop.isOuterInverse_iff_ringInnerInverse`,
  `Matrix.PseudoinverseInterop.isReflexiveInverse_iff_isSemigroupInverse`,
  `Matrix.PseudoinverseInterop.isLeastSquaresInverse_iff_isOneThreeInverse`,
  `Matrix.PseudoinverseInterop.isMinNormInverse_iff_isOneFourInverse`,
  `Matrix.PseudoinverseInterop.isMoorePenroseInverse_iff_starRing`,
  `Matrix.PseudoinverseInterop.isMoorePenroseInvertible_of_starOrderedField`,
  `Matrix.PseudoinverseInterop.pinv_eq_starRing_moorePenroseInverse`: square-matrix bridge to
  ring and star-ring generalized inverses.
- `Matrix.PseudoinverseInterop.isMoorePenroseInverse_iff_toEuclideanLin`,
  `Matrix.PseudoinverseInterop.pinv_toEuclideanLin_isMoorePenroseInverse`,
  `Matrix.PseudoinverseInterop.toEuclideanLin_pinv_eq_moorePenroseInverse`,
  `Matrix.PseudoinverseInterop.toMatrix_moorePenroseInverse_eq_pinv`,
  `Matrix.PseudoinverseInterop.isMoorePenroseInverse_starRing_iff_toEuclideanLin`,
  `Matrix.PseudoinverseInterop.toEuclideanLin_starRing_moorePenroseInverse_eq`: Euclidean
  linear-map bridge, uniqueness, involution, adjoint/conjugate-transpose transfer, and square
  three-way equivalence.
- `Matrix.PseudoinverseInterop.orthogonalProj_range_eq_mul_pinv`,
  `Matrix.PseudoinverseInterop.orthogonalProj_range_apply_eq_mul_pinv`,
  `Matrix.PseudoinverseInterop.orthogonalProj_ker_eq_one_sub_pinv_mul`,
  `Matrix.PseudoinverseInterop.orthogonalProj_ker_apply_eq_one_sub_pinv_mul`,
  `Matrix.PseudoinverseInterop.orthogonalProj_ker_orthogonal_eq_pinv_mul`,
  `Matrix.PseudoinverseInterop.orthogonalProj_ker_orthogonal_apply_eq_pinv_mul`: orthogonal
  projection identities for range, kernel, and orthogonal complement of kernel.
- `Matrix.PseudoinverseInterop.norm_sub_pinv_le`,
  `Matrix.PseudoinverseInterop.norm_sub_eq_norm_sub_pinv_iff`,
  `Matrix.PseudoinverseInterop.norm_sub_eq_norm_sub_pinv_iff_normalEq`,
  `Matrix.PseudoinverseInterop.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq`,
  `Matrix.PseudoinverseInterop.norm_pinv_le_of_leastSquares`,
  `Matrix.PseudoinverseInterop.norm_pinv_eq_iff_of_leastSquares`: least-squares and minimum-norm
  optimality across matrix, linear-map, and square star-ring carriers.
- `Matrix.PseudoinverseInterop.rankOneTwoByTwo_witness`,
  `Matrix.PseudoinverseInterop.columnTwoByOne_witness`: concrete `2 × 2` and `2 × 1` witnesses.
-/

public section

namespace Matrix.PseudoinverseInterop

open scoped Matrix InnerProductSpace ComplexOrder

/-! ### Square-matrix bridge to ring and star-ring generalized inverses -/

section RingBridge

variable {n R : Type*}

/-- On square matrices over a semiring, matrix inner invertibility coincides with ring inner
invertibility (`A * G * A = A`). -/
theorem isInnerInverse_iff_ringInnerInverse [Semiring R] [Fintype n]
    (A G : Matrix n n R) :
    Matrix.IsInnerInverse A G ↔ _root_.IsInnerInverse A G := by
  rw [Matrix.isInnerInverse_iff, _root_.isInnerInverse_iff]

/-- On square matrices over a semiring, `G` is a matrix outer `{2}`-inverse of `A` if and only if
`A` is a ring inner inverse of `G`. -/
theorem isOuterInverse_iff_ringInnerInverse [Semiring R] [Fintype n]
    (A G : Matrix n n R) :
    Matrix.IsOuterInverse A G ↔ _root_.IsInnerInverse G A := by
  rw [Matrix.isOuterInverse_iff, _root_.isInnerInverse_iff]

/-- On square matrices over a semiring, matrix reflexive `{1,2}`-invertibility coincides with
semigroup inverse (`A * G * A = A ∧ G * A * G = G`). -/
theorem isReflexiveInverse_iff_isSemigroupInverse [Semiring R] [Fintype n]
    (A G : Matrix n n R) :
    Matrix.IsReflexiveInverse A G ↔ _root_.IsSemigroupInverse A G := by
  rw [Matrix.isReflexiveInverse_iff, _root_.isSemigroupInverse_iff]

/-- On square matrices over a star-semiring, matrix least-squares `{1,3}`-invertibility coincides
with `StarRing.IsOneThreeInverse`. -/
theorem isLeastSquaresInverse_iff_isOneThreeInverse [Semiring R] [StarRing R] [Fintype n]
    (A G : Matrix n n R) :
    Matrix.IsLeastSquaresInverse A G ↔ StarRing.IsOneThreeInverse A G := by
  rw [Matrix.isLeastSquaresInverse_iff, StarRing.isOneThreeInverse_iff,
    Matrix.IsHermitian, Matrix.star_eq_conjTranspose]

/-- On square matrices over a star-semiring, matrix minimum-norm `{1,4}`-invertibility coincides
with `StarRing.IsOneFourInverse`. -/
theorem isMinNormInverse_iff_isOneFourInverse [Semiring R] [StarRing R] [Fintype n]
    (A G : Matrix n n R) :
    Matrix.IsMinNormInverse A G ↔ StarRing.IsOneFourInverse A G := by
  rw [Matrix.isMinNormInverse_iff, StarRing.isOneFourInverse_iff,
    Matrix.IsHermitian, Matrix.star_eq_conjTranspose]

/-- On square matrices over a star-semiring, matrix Moore–Penrose invertibility coincides with
`StarRing.IsMoorePenroseInverse`. -/
theorem isMoorePenroseInverse_iff_starRing [Semiring R] [StarRing R] [Fintype n]
    (A G : Matrix n n R) :
    Matrix.IsMoorePenroseInverse A G ↔ StarRing.IsMoorePenroseInverse A G := by
  rw [Matrix.isMoorePenroseInverse_iff, StarRing.isMoorePenroseInverse_iff,
    Matrix.IsHermitian, Matrix.IsHermitian, Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose]

/-- Over a star-ordered field, every square matrix is Moore–Penrose invertible in the star-ring
sense. -/
theorem isMoorePenroseInvertible_of_starOrderedField [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype n] (A : Matrix n n R) :
    StarRing.IsMoorePenroseInvertible A :=
  ((isMoorePenroseInverse_iff_starRing A A.pinv).mp
    (Matrix.isMoorePenroseInverse_pinv A)).isMoorePenroseInvertible

/-- Over a star-ordered field, the matrix pseudoinverse `A.pinv` equals the star-ring
Moore–Penrose inverse `StarRing.moorePenroseInverse A`. -/
theorem pinv_eq_starRing_moorePenroseInverse [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype n] (A : Matrix n n R) :
    A.pinv = StarRing.moorePenroseInverse A :=
  ((isMoorePenroseInverse_iff_starRing A A.pinv).mp
    (Matrix.isMoorePenroseInverse_pinv A)).eq_moorePenroseInverse

end RingBridge

/-! ### Euclidean linear-map bridge and three-way equivalence -/

section EuclideanBridge

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The matrix Moore–Penrose relation `Matrix.IsMoorePenroseInverse A G` holds if and only if
`G.toEuclideanLin` is the Moore–Penrose inverse of `A.toEuclideanLin`. -/
theorem isMoorePenroseInverse_iff_toEuclideanLin [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) (G : Matrix n m 𝕜) :
    Matrix.IsMoorePenroseInverse A G ↔
      A.toEuclideanLin.IsMoorePenroseInverse G.toEuclideanLin := by
  constructor
  · intro h
    exact Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h.1 h.2.1 h.2.2.1 h.2.2.2
  · intro h
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Matrix.toEuclideanLin.injective
      simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_assoc] using h.comp_comp_self
    · apply Matrix.toEuclideanLin.injective
      simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_assoc] using h.comp_comp_self'
    · rw [← Matrix.isSymmetric_toEuclideanLin_iff, Matrix.toLpLin_mul_same]
      exact h.isSymmetric_comp
    · rw [← Matrix.isSymmetric_toEuclideanLin_iff, Matrix.toLpLin_mul_same]
      exact h.isSymmetric_comp'

/-- For every matrix `A` over `𝕜`, `A.pinv.toEuclideanLin` is a Moore–Penrose inverse of
`A.toEuclideanLin`. -/
theorem pinv_toEuclideanLin_isMoorePenroseInverse [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    A.toEuclideanLin.IsMoorePenroseInverse A.pinv.toEuclideanLin :=
  (isMoorePenroseInverse_iff_toEuclideanLin A A.pinv).mp (Matrix.isMoorePenroseInverse_pinv A)

/-- The Euclidean linear map of `A.pinv` equals `A.toEuclideanLin.moorePenroseInverse`. -/
theorem toEuclideanLin_pinv_eq_moorePenroseInverse [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    A.pinv.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse :=
  (A.toEuclideanLin.isMoorePenroseInverse_iff_eq_moorePenroseInverse).mp
    (pinv_toEuclideanLin_isMoorePenroseInverse A)

/-- Converting `A.toEuclideanLin.moorePenroseInverse` back to a matrix recovers `A.pinv`. -/
theorem toMatrix_moorePenroseInverse_eq_pinv [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    Matrix.toEuclideanLin.symm A.toEuclideanLin.moorePenroseInverse = A.pinv := by
  rw [← toEuclideanLin_pinv_eq_moorePenroseInverse A, LinearEquiv.symm_apply_apply]

/-- Uniqueness transfer: any linear map that is a Moore–Penrose inverse of `A.toEuclideanLin`
equals `A.pinv.toEuclideanLin`. -/
theorem toEuclideanLin_pinv_unique [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜)
    {B : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 n}
    (hB : A.toEuclideanLin.IsMoorePenroseInverse B) :
    B = A.pinv.toEuclideanLin := by
  rw [toEuclideanLin_pinv_eq_moorePenroseInverse]
  exact (A.toEuclideanLin.isMoorePenroseInverse_iff_eq_moorePenroseInverse).mp hB

/-- Involution transfer: taking the linear-map Moore–Penrose inverse twice on `A.pinv` returns
`A.toEuclideanLin`. -/
theorem toEuclideanLin_pinv_involutive [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) :
    A.pinv.toEuclideanLin.moorePenroseInverse = A.toEuclideanLin := by
  rw [← toEuclideanLin_pinv_eq_moorePenroseInverse, Matrix.pinv_pinv]

/-- Adjoint/conjugate-transpose transfer between `Matrix.pinv` and
`LinearMap.moorePenroseInverse`. -/
theorem toEuclideanLin_pinv_conjTranspose_eq_adjoint [DecidableEq n] (A : Matrix m n 𝕜) :
    Aᴴ.pinv.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse.adjoint := by
  classical
  rw [Matrix.pinv_conjTranspose, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin_pinv_eq_moorePenroseInverse]

/-- Three-way square-matrix equivalence between star-ring and Euclidean linear-map
Moore–Penrose invertibility. -/
theorem isMoorePenroseInverse_starRing_iff_toEuclideanLin [DecidableEq n]
    (A G : Matrix n n 𝕜) :
    StarRing.IsMoorePenroseInverse A G ↔
      A.toEuclideanLin.IsMoorePenroseInverse G.toEuclideanLin :=
  (isMoorePenroseInverse_iff_starRing A G).symm.trans
    (isMoorePenroseInverse_iff_toEuclideanLin A G)

/-- For any square matrix `A` over `𝕜`, the Euclidean linear map of the star-ring
Moore–Penrose inverse equals `A.toEuclideanLin.moorePenroseInverse`. -/
theorem toEuclideanLin_starRing_moorePenroseInverse_eq [DecidableEq n] (A : Matrix n n 𝕜) :
    (StarRing.moorePenroseInverse A).toEuclideanLin = A.toEuclideanLin.moorePenroseInverse := by
  rw [← pinv_eq_starRing_moorePenroseInverse, toEuclideanLin_pinv_eq_moorePenroseInverse]

/-- For any square matrix `A` over `𝕜`, converting `A.toEuclideanLin.moorePenroseInverse`
back to a matrix yields `StarRing.moorePenroseInverse A`. -/
theorem starRing_moorePenroseInverse_eq_toEuclideanLin_symm [DecidableEq n] (A : Matrix n n 𝕜) :
    StarRing.moorePenroseInverse A =
      Matrix.toEuclideanLin.symm A.toEuclideanLin.moorePenroseInverse := by
  rw [← pinv_eq_starRing_moorePenroseInverse, toMatrix_moorePenroseInverse_eq_pinv]

end EuclideanBridge

/-! ### Orthogonal projection identities for range and kernel -/

section OrthogonalProjections

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Helper: `A * A.pinv` projects onto `range A.toEuclideanLin` pointwise. -/
private lemma starProjection_range_apply_aux [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    (LinearMap.range A.toEuclideanLin).starProjection b = (A * A.pinv).toEuclideanLin b := by
  have hmem : (A * A.pinv).toEuclideanLin b ∈ LinearMap.range A.toEuclideanLin := by
    rw [Matrix.toLpLin_mul_same]
    exact ⟨A.pinv.toEuclideanLin b, rfl⟩
  have hsymm : (A * A.pinv).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_mul_pinv A)
  have horth : ∀ w ∈ LinearMap.range A.toEuclideanLin,
      ⟪b - (A * A.pinv).toEuclideanLin b, w⟫_𝕜 = 0 := by
    rintro w ⟨x, rfl⟩
    have hcomp : (A * A.pinv).toEuclideanLin (A.toEuclideanLin x) = A.toEuclideanLin x := by
      have h1 : (A * A.pinv * A).toEuclideanLin = A.toEuclideanLin := by
        rw [Matrix.mul_pinv_mul_self]
      simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
        LinearMap.congr_fun h1 x
    rw [inner_sub_left, hsymm b (A.toEuclideanLin x), hcomp, sub_self]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth

/-- The orthogonal projection onto `LinearMap.range A.toEuclideanLin` coincides with
`(A * A.pinv).toEuclideanLin`. -/
theorem orthogonalProj_range_eq_mul_pinv [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) :
    (LinearMap.range A.toEuclideanLin).starProjection.toLinearMap =
      (A * A.pinv).toEuclideanLin :=
  LinearMap.ext fun b ↦ starProjection_range_apply_aux A b

/-- Pointwise form of `orthogonalProj_range_eq_mul_pinv`. -/
theorem orthogonalProj_range_apply_eq_mul_pinv [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    (LinearMap.range A.toEuclideanLin).starProjection b = (A * A.pinv).toEuclideanLin b :=
  starProjection_range_apply_aux A b

/-- Linear-map version of the range orthogonal projection identity via
`LinearMap.moorePenroseInverse`. -/
theorem orthogonalProj_range_eq_comp_moorePenroseInverse [DecidableEq n] (A : Matrix m n 𝕜) :
    (LinearMap.range A.toEuclideanLin).starProjection.toLinearMap =
      A.toEuclideanLin ∘ₗ A.toEuclideanLin.moorePenroseInverse := by
  classical
  rw [orthogonalProj_range_eq_mul_pinv, Matrix.toLpLin_mul_same,
    toEuclideanLin_pinv_eq_moorePenroseInverse]

/-- Helper: `1 - A.pinv * A` projects onto `ker A.toEuclideanLin` pointwise. -/
private lemma starProjection_ker_apply_aux [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    (LinearMap.ker A.toEuclideanLin).starProjection x =
      (1 - A.pinv * A).toEuclideanLin x := by
  classical
  have hmem : (1 - A.pinv * A).toEuclideanLin x ∈ LinearMap.ker A.toEuclideanLin := by
    rw [LinearMap.mem_ker]
    have hmul : A * (1 - A.pinv * A) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self]
    have hlin : (A * (1 - A.pinv * A)).toEuclideanLin = 0 := by
      rw [hmul, map_zero]
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hlin x
  have hsymm : (A.pinv * A).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_pinv_mul A)
  have horth : ∀ w ∈ LinearMap.ker A.toEuclideanLin,
      ⟪x - (1 - A.pinv * A).toEuclideanLin x, w⟫_𝕜 = 0 := by
    intro w hw
    have hsub : x - (1 - A.pinv * A).toEuclideanLin x = (A.pinv * A).toEuclideanLin x := by
      rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply, sub_sub_cancel]
    have hzero : (A.pinv * A).toEuclideanLin w = 0 := by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.mem_ker.mp hw, map_zero]
    rw [hsub, hsymm x w, hzero, inner_zero_right]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth

/-- The orthogonal projection onto `LinearMap.ker A.toEuclideanLin` coincides with
`(1 - A.pinv * A).toEuclideanLin`. -/
theorem orthogonalProj_ker_eq_one_sub_pinv_mul [DecidableEq n] (A : Matrix m n 𝕜) :
    (LinearMap.ker A.toEuclideanLin).starProjection.toLinearMap =
      (1 - A.pinv * A).toEuclideanLin :=
  LinearMap.ext fun x ↦ starProjection_ker_apply_aux A x

/-- Pointwise form of `orthogonalProj_ker_eq_one_sub_pinv_mul`. -/
theorem orthogonalProj_ker_apply_eq_one_sub_pinv_mul [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    (LinearMap.ker A.toEuclideanLin).starProjection x = (1 - A.pinv * A).toEuclideanLin x :=
  starProjection_ker_apply_aux A x

/-- Linear-map version of the kernel orthogonal projection identity via
`LinearMap.moorePenroseInverse`. -/
theorem orthogonalProj_ker_eq_id_sub_moorePenroseInverse_comp [DecidableEq n] (A : Matrix m n 𝕜) :
    (LinearMap.ker A.toEuclideanLin).starProjection.toLinearMap =
      LinearMap.id - A.toEuclideanLin.moorePenroseInverse ∘ₗ A.toEuclideanLin := by
  classical
  rw [orthogonalProj_ker_eq_one_sub_pinv_mul, map_sub, Matrix.toLpLin_one,
    Matrix.toLpLin_mul_same, toEuclideanLin_pinv_eq_moorePenroseInverse]

/-- The orthogonal projection onto `(LinearMap.ker A.toEuclideanLin)ᗮ` coincides with
`(A.pinv * A).toEuclideanLin`. -/
theorem orthogonalProj_ker_orthogonal_eq_pinv_mul [DecidableEq n] (A : Matrix m n 𝕜) :
    (LinearMap.ker A.toEuclideanLin)ᗮ.starProjection.toLinearMap =
      (A.pinv * A).toEuclideanLin := by
  refine LinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.coe_coe, Submodule.starProjection_orthogonal_val,
    orthogonalProj_ker_apply_eq_one_sub_pinv_mul, map_sub, LinearMap.sub_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, sub_sub_cancel]

/-- Pointwise form of `orthogonalProj_ker_orthogonal_eq_pinv_mul`. -/
theorem orthogonalProj_ker_orthogonal_apply_eq_pinv_mul [DecidableEq n] (A : Matrix m n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    (LinearMap.ker A.toEuclideanLin)ᗮ.starProjection x = (A.pinv * A).toEuclideanLin x := by
  simpa only [ContinuousLinearMap.coe_coe] using
    LinearMap.congr_fun (orthogonalProj_ker_orthogonal_eq_pinv_mul A) x

/-- Linear-map version of the `(ker A)ᗮ` orthogonal projection identity via
`LinearMap.moorePenroseInverse`. -/
theorem orthogonalProj_ker_orthogonal_eq_moorePenroseInverse_comp [DecidableEq n]
    (A : Matrix m n 𝕜) :
    (LinearMap.ker A.toEuclideanLin)ᗮ.starProjection.toLinearMap =
      A.toEuclideanLin.moorePenroseInverse ∘ₗ A.toEuclideanLin := by
  classical
  rw [orthogonalProj_ker_orthogonal_eq_pinv_mul, Matrix.toLpLin_mul_same,
    toEuclideanLin_pinv_eq_moorePenroseInverse]

end OrthogonalProjections

/-! ### Minimum-norm least-squares optimality across all three carriers -/

section LeastSquares

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Helper: the pseudoinverse residual `A (A⁺ b) - b` is orthogonal to every vector in
`range A.toEuclideanLin`. -/
private lemma inner_residual_eq_zero (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n)
    (b : EuclideanSpace 𝕜 m) :
    ⟪A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b,
      (A * A.pinv).toEuclideanLin b - b⟫_𝕜 = 0 := by
  have hrange : A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b ∈
      LinearMap.range A.toEuclideanLin := by
    refine Submodule.sub_mem _ ⟨x, rfl⟩ ?_
    rw [Matrix.toLpLin_mul_same]
    exact ⟨A.pinv.toEuclideanLin b, rfl⟩
  have horth : b - (A * A.pinv).toEuclideanLin b ∈ (LinearMap.range A.toEuclideanLin)ᗮ := by
    rw [← orthogonalProj_range_apply_eq_mul_pinv]
    exact Submodule.sub_starProjection_mem_orthogonal b
  have h0 : ⟪A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b,
      b - (A * A.pinv).toEuclideanLin b⟫_𝕜 = 0 :=
    horth _ hrange
  have hneg : (A * A.pinv).toEuclideanLin b - b = -(b - (A * A.pinv).toEuclideanLin b) := by
    abel
  rw [hneg, inner_neg_right, h0, neg_zero]

/-- Pythagorean decomposition of the least-squares residual:
`‖A x - b‖ ^ 2 = ‖A x - A (A⁺ b)‖ ^ 2 + ‖A (A⁺ b) - b‖ ^ 2`. -/
theorem norm_sub_sq_eq_pythagoras (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n)
    (b : EuclideanSpace 𝕜 m) :
    ‖A.toEuclideanLin x - b‖ ^ 2 =
      ‖A.toEuclideanLin x - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖ ^ 2 +
        ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ ^ 2 := by
  have hcomp : A.toEuclideanLin (A.pinv.toEuclideanLin b) = (A * A.pinv).toEuclideanLin b := by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hcomp]
  have hsplit : A.toEuclideanLin x - b =
      (A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b) +
        ((A * A.pinv).toEuclideanLin b - b) := by abel
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b)
    ((A * A.pinv).toEuclideanLin b - b)
    (inner_residual_eq_zero A x b)
  rw [← hsplit] at hpyth
  simpa only [sq] using hpyth

/-- **Least-squares optimality**: `x₀ = A.pinv.toEuclideanLin b` minimizes `‖A x - b‖` over all
`x : EuclideanSpace 𝕜 n`. -/
theorem norm_sub_pinv_le (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (b : EuclideanSpace 𝕜 m) :
    ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ ≤ ‖A.toEuclideanLin x - b‖ := by
  have hsq : ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ ^ 2 ≤
      ‖A.toEuclideanLin x - b‖ ^ 2 := by
    rw [norm_sub_sq_eq_pythagoras A x b]
    linarith [sq_nonneg ‖A.toEuclideanLin x - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖]
  nlinarith [norm_nonneg (A.toEuclideanLin (A.pinv.toEuclideanLin b) - b),
    norm_nonneg (A.toEuclideanLin x - b)]

/-- Characterization of all least-squares minimizers via the range projection:
`‖A x - b‖ = ‖A (A⁺ b) - b‖ ↔ A x = (A * A.pinv) b`. -/
theorem norm_sub_eq_norm_sub_pinv_iff (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n)
    (b : EuclideanSpace 𝕜 m) :
    ‖A.toEuclideanLin x - b‖ = ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ ↔
      A.toEuclideanLin x = (A * A.pinv).toEuclideanLin b := by
  have hcomp : A.toEuclideanLin (A.pinv.toEuclideanLin b) = (A * A.pinv).toEuclideanLin b := by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  constructor
  · intro heq
    have hsq := norm_sub_sq_eq_pythagoras A x b
    rw [heq] at hsq
    have hzero : ‖A.toEuclideanLin x - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖ = 0 := by
      nlinarith [norm_nonneg (A.toEuclideanLin x - A.toEuclideanLin (A.pinv.toEuclideanLin b))]
    rw [norm_eq_zero, sub_eq_zero, hcomp] at hzero
    exact hzero
  · intro hx
    rw [hcomp, hx]

/-- Normal-equation characterization of least-squares minimizers:
`‖A x - b‖ = ‖A (A⁺ b) - b‖ ↔ A† (A x) = A† b`. -/
theorem norm_sub_eq_norm_sub_pinv_iff_normalEq (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n)
    (b : EuclideanSpace 𝕜 m) :
    ‖A.toEuclideanLin x - b‖ = ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ ↔
      A.toEuclideanLin.adjoint (A.toEuclideanLin x) = A.toEuclideanLin.adjoint b := by
  rw [norm_sub_eq_norm_sub_pinv_iff]
  constructor
  · intro hx
    rw [hx, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hnorm : (Aᴴ * (A * A.pinv)).toEuclideanLin = Aᴴ.toEuclideanLin := by
      rw [← Matrix.mul_assoc, Matrix.conjTranspose_mul_self_mul_pinv]
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
      LinearMap.congr_fun hnorm b
  · intro hadj
    have hnorm : A.toEuclideanLin.adjoint ((A * A.pinv).toEuclideanLin b) =
        A.toEuclideanLin.adjoint b := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      have hmul : (Aᴴ * (A * A.pinv)).toEuclideanLin = Aᴴ.toEuclideanLin := by
        rw [← Matrix.mul_assoc, Matrix.conjTranspose_mul_self_mul_pinv]
      simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
        LinearMap.congr_fun hmul b
    have hdiff : A.toEuclideanLin.adjoint (A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b) =
        0 := by
      rw [map_sub, hadj, hnorm, sub_self]
    have hrange : A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b ∈
        LinearMap.range A.toEuclideanLin := by
      refine Submodule.sub_mem _ ⟨x, rfl⟩ ?_
      rw [Matrix.toLpLin_mul_same]
      exact ⟨A.pinv.toEuclideanLin b, rfl⟩
    have hinner : ⟪A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b,
        A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b⟫_𝕜 = 0 := by
      obtain ⟨y, hy⟩ := hrange
      calc ⟪A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b,
              A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b⟫_𝕜
          = ⟪A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b,
              A.toEuclideanLin y⟫_𝕜 := by rw [hy]
        _ = ⟪A.toEuclideanLin.adjoint (A.toEuclideanLin x - (A * A.pinv).toEuclideanLin b),
              y⟫_𝕜 := (LinearMap.adjoint_inner_left A.toEuclideanLin _ _).symm
        _ = 0 := by rw [hdiff, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)

/-- Helper: if `x` is a least-squares minimizer for `A x ≈ b`, then `x - A.pinv b` is orthogonal
to `A.pinv b`. -/
private lemma inner_pinv_sub_eq_zero (A : Matrix m n 𝕜) {x : EuclideanSpace 𝕜 n}
    {b : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = (A * A.pinv).toEuclideanLin b) :
    ⟪A.pinv.toEuclideanLin b, x - A.pinv.toEuclideanLin b⟫_𝕜 = 0 := by
  have hker : x - A.pinv.toEuclideanLin b ∈ LinearMap.ker A.toEuclideanLin := by
    rw [LinearMap.mem_ker, map_sub, hx, Matrix.toLpLin_mul_same, LinearMap.comp_apply, sub_self]
  have hproj : A.pinv.toEuclideanLin b = (A.pinv * A).toEuclideanLin (A.pinv.toEuclideanLin b) := by
    have h2 : (A.pinv * A * A.pinv).toEuclideanLin = A.pinv.toEuclideanLin := by
      rw [Matrix.pinv_mul_self_mul_pinv]
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
      (LinearMap.congr_fun h2 b).symm
  have hsymm : (A.pinv * A).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_pinv_mul A)
  have hzero : (A.pinv * A).toEuclideanLin (x - A.pinv.toEuclideanLin b) = 0 := by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.mem_ker.mp hker, map_zero]
  calc ⟪A.pinv.toEuclideanLin b, x - A.pinv.toEuclideanLin b⟫_𝕜
      = ⟪(A.pinv * A).toEuclideanLin (A.pinv.toEuclideanLin b),
          x - A.pinv.toEuclideanLin b⟫_𝕜 := by rw [← hproj]
    _ = ⟪A.pinv.toEuclideanLin b,
          (A.pinv * A).toEuclideanLin (x - A.pinv.toEuclideanLin b)⟫_𝕜 := hsymm _ _
    _ = 0 := by rw [hzero, inner_zero_right]

/-- Pythagorean identity for any least-squares minimizer `x`:
`‖x‖ ^ 2 = ‖A⁺ b‖ ^ 2 + ‖x - A⁺ b‖ ^ 2`. -/
theorem norm_sq_eq_norm_pinv_sq_add_norm_sub_sq (A : Matrix m n 𝕜) {x : EuclideanSpace 𝕜 n}
    {b : EuclideanSpace 𝕜 m}
    (hx : ‖A.toEuclideanLin x - b‖ = ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖) :
    ‖x‖ ^ 2 = ‖A.pinv.toEuclideanLin b‖ ^ 2 + ‖x - A.pinv.toEuclideanLin b‖ ^ 2 := by
  have hx' : A.toEuclideanLin x = (A * A.pinv).toEuclideanLin b :=
    (norm_sub_eq_norm_sub_pinv_iff A x b).mp hx
  have hsplit : x = A.pinv.toEuclideanLin b + (x - A.pinv.toEuclideanLin b) := by abel
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (A.pinv.toEuclideanLin b) (x - A.pinv.toEuclideanLin b) (inner_pinv_sub_eq_zero A hx')
  rw [← hsplit] at hpyth
  simpa only [sq] using hpyth

/-- **Minimum-norm optimality**: among all least-squares minimizers `x`, `A.pinv.toEuclideanLin b`
has minimum Euclidean norm. -/
theorem norm_pinv_le_of_leastSquares (A : Matrix m n 𝕜) {x : EuclideanSpace 𝕜 n}
    {b : EuclideanSpace 𝕜 m}
    (hx : ‖A.toEuclideanLin x - b‖ = ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖) :
    ‖A.pinv.toEuclideanLin b‖ ≤ ‖x‖ := by
  have hsq : ‖A.pinv.toEuclideanLin b‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_norm_pinv_sq_add_norm_sub_sq A hx]
    linarith [sq_nonneg ‖x - A.pinv.toEuclideanLin b‖]
  nlinarith [norm_nonneg (A.pinv.toEuclideanLin b), norm_nonneg x]

/-- **Uniqueness of the minimum-norm least-squares solution**: a least-squares minimizer `x`
achieves the minimum norm `‖A.pinv.toEuclideanLin b‖` if and only if
`x = A.pinv.toEuclideanLin b`. -/
theorem norm_pinv_eq_iff_of_leastSquares (A : Matrix m n 𝕜) {x : EuclideanSpace 𝕜 n}
    {b : EuclideanSpace 𝕜 m}
    (hx : ‖A.toEuclideanLin x - b‖ = ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖) :
    ‖x‖ = ‖A.pinv.toEuclideanLin b‖ ↔ x = A.pinv.toEuclideanLin b := by
  constructor
  · intro hnorm
    have hsq := norm_sq_eq_norm_pinv_sq_add_norm_sub_sq A hx
    rw [hnorm] at hsq
    have hzero : ‖x - A.pinv.toEuclideanLin b‖ = 0 := by
      nlinarith [norm_nonneg (x - A.pinv.toEuclideanLin b)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · intro h
    rw [h]

/-- Consistent-system specialization: for any solution `x` of `A x = b`,
`‖A.pinv.toEuclideanLin b‖ ≤ ‖x‖`, with equality iff `x = A.pinv.toEuclideanLin b`. -/
theorem norm_pinv_le_of_eq (A : Matrix m n 𝕜) {x : EuclideanSpace 𝕜 n} {b : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) :
    ‖A.pinv.toEuclideanLin b‖ ≤ ‖x‖ ∧
      (‖x‖ = ‖A.pinv.toEuclideanLin b‖ ↔ x = A.pinv.toEuclideanLin b) := by
  have hls : ‖A.toEuclideanLin x - b‖ = ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ := by
    rw [norm_sub_eq_norm_sub_pinv_iff, hx]
    have hproj : (A * A.pinv).toEuclideanLin b = b := by
      rw [← hx]
      have h1 : (A * A.pinv * A).toEuclideanLin = A.toEuclideanLin := by
        rw [Matrix.mul_pinv_mul_self]
      simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
        LinearMap.congr_fun h1 x
    exact hproj.symm
  exact ⟨norm_pinv_le_of_leastSquares A hls, norm_pinv_eq_iff_of_leastSquares A hls⟩

end LeastSquares

section LeastSquaresLinearAndStar

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Least-squares optimality stated directly via `A.toEuclideanLin.moorePenroseInverse`. -/
theorem norm_sub_moorePenroseInverse_le (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n)
    (b : EuclideanSpace 𝕜 m) :
    ‖A.toEuclideanLin (A.toEuclideanLin.moorePenroseInverse b) - b‖ ≤
      ‖A.toEuclideanLin x - b‖ := by
  classical
  rw [← toEuclideanLin_pinv_eq_moorePenroseInverse]
  exact norm_sub_pinv_le A x b

/-- Minimum-norm optimality and uniqueness stated directly via
`A.toEuclideanLin.moorePenroseInverse`. -/
theorem norm_moorePenroseInverse_le_of_leastSquares (A : Matrix m n 𝕜) {x : EuclideanSpace 𝕜 n}
    {b : EuclideanSpace 𝕜 m}
    (hx : ‖A.toEuclideanLin x - b‖ =
      ‖A.toEuclideanLin (A.toEuclideanLin.moorePenroseInverse b) - b‖) :
    ‖A.toEuclideanLin.moorePenroseInverse b‖ ≤ ‖x‖ ∧
      (‖x‖ = ‖A.toEuclideanLin.moorePenroseInverse b‖ ↔
        x = A.toEuclideanLin.moorePenroseInverse b) := by
  classical
  rw [← toEuclideanLin_pinv_eq_moorePenroseInverse] at hx ⊢
  exact ⟨norm_pinv_le_of_leastSquares A hx, norm_pinv_eq_iff_of_leastSquares A hx⟩

/-- Least-squares optimality for square matrices stated via `StarRing.moorePenroseInverse A`. -/
theorem norm_sub_starRing_moorePenroseInverse_le (A : Matrix n n 𝕜) (x b : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin ((StarRing.moorePenroseInverse A).toEuclideanLin b) - b‖ ≤
      ‖A.toEuclideanLin x - b‖ := by
  rw [← pinv_eq_starRing_moorePenroseInverse]
  exact norm_sub_pinv_le A x b

/-- Minimum-norm optimality and uniqueness for square matrices stated via
`StarRing.moorePenroseInverse A`. -/
theorem norm_starRing_moorePenroseInverse_le_of_leastSquares (A : Matrix n n 𝕜)
    {x b : EuclideanSpace 𝕜 n}
    (hx : ‖A.toEuclideanLin x - b‖ =
      ‖A.toEuclideanLin ((StarRing.moorePenroseInverse A).toEuclideanLin b) - b‖) :
    ‖(StarRing.moorePenroseInverse A).toEuclideanLin b‖ ≤ ‖x‖ ∧
      (‖x‖ = ‖(StarRing.moorePenroseInverse A).toEuclideanLin b‖ ↔
        x = (StarRing.moorePenroseInverse A).toEuclideanLin b) := by
  rw [← pinv_eq_starRing_moorePenroseInverse] at hx ⊢
  exact ⟨norm_pinv_le_of_leastSquares A hx, norm_pinv_eq_iff_of_leastSquares A hx⟩

end LeastSquaresLinearAndStar

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

private noncomputable def rankOneMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 1], ![0, 0]]

private noncomputable def rankOnePinv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 0], ![(1 / 2 : ℝ), 0]]

private noncomputable def colMat : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![(1 : ℝ)], ![1]]

private noncomputable def colPinv : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), (1 / 2 : ℝ)]]

private lemma isMoorePenroseInverse_rankOneMat :
    Matrix.IsMoorePenroseInverse rankOneMat rankOnePinv := by
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rankOneMat, rankOnePinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rankOneMat, rankOnePinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [rankOneMat, rankOnePinv, Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [rankOneMat, rankOnePinv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma isMoorePenroseInverse_colMat :
    Matrix.IsMoorePenroseInverse colMat colPinv := by
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [colMat, colPinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i; fin_cases j <;>
      simp [colMat, colPinv, Matrix.mul_apply] <;> norm_num
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [colMat, colPinv, Matrix.mul_apply]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i; fin_cases j; simp [colMat, colPinv, Matrix.mul_apply]

/-- Concrete singular rank-1 `2 × 2` real witness `A = ![![1, 1], ![0, 0]]`:
exhibits explicit `A.pinv`, `StarRing.moorePenroseInverse A`,
`A.toEuclideanLin.moorePenroseInverse`, range and kernel orthogonal projections, and strict
least-squares and minimum-norm separations. -/
theorem rankOneTwoByTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 0]]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 0], ![(1 / 2 : ℝ), 0]]
    let P_ran : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
    let P_ker : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(1 / 2 : ℝ), -(1 / 2 : ℝ)], ![-(1 / 2 : ℝ), (1 / 2 : ℝ)]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let x_ls : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let x_sub : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    A.pinv = G ∧
      StarRing.moorePenroseInverse A = G ∧
      A.toEuclideanLin.moorePenroseInverse = G.toEuclideanLin ∧
      (LinearMap.range A.toEuclideanLin).starProjection.toLinearMap = P_ran.toEuclideanLin ∧
      (LinearMap.ker A.toEuclideanLin).starProjection.toLinearMap = P_ker.toEuclideanLin ∧
      ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ < ‖A.toEuclideanLin x_sub - b‖ ∧
      ‖A.toEuclideanLin x_ls - b‖ = ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ ∧
      ‖A.pinv.toEuclideanLin b‖ < ‖x_ls‖ := by
  intro A G P_ran P_ker b x_ls x_sub
  have hpinv : A.pinv = G :=
    Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr isMoorePenroseInverse_rankOneMat
  have hstar : StarRing.moorePenroseInverse A = G := by
    rw [← pinv_eq_starRing_moorePenroseInverse, hpinv]
  have hlin : A.toEuclideanLin.moorePenroseInverse = G.toEuclideanLin := by
    rw [← toEuclideanLin_pinv_eq_moorePenroseInverse, hpinv]
  have hAG : A * A.pinv = P_ran := by
    rw [hpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, P_ran, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hKerMat : 1 - A.pinv * A = P_ker := by
    rw [hpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, P_ker] <;> norm_num
  have hPran : (LinearMap.range A.toEuclideanLin).starProjection.toLinearMap =
      P_ran.toEuclideanLin := by
    rw [orthogonalProj_range_eq_mul_pinv, hAG]
  have hPker : (LinearMap.ker A.toEuclideanLin).starProjection.toLinearMap =
      P_ker.toEuclideanLin := by
    rw [orthogonalProj_ker_eq_one_sub_pinv_mul, hKerMat]
  have hGb : A.pinv.toEuclideanLin b = WithLp.toLp 2 ![(1 : ℝ), 1] := by
    rw [hpinv]
    ext i
    fin_cases i <;> simp [G, b, Matrix.toLpLin_apply]
  have hAGb : A.toEuclideanLin (A.pinv.toEuclideanLin b) = WithLp.toLp 2 ![(2 : ℝ), 0] := by
    rw [hGb]
    ext i
    fin_cases i <;> simp [A, Matrix.toLpLin_apply]; norm_num
  have hAxls : A.toEuclideanLin x_ls = WithLp.toLp 2 ![(2 : ℝ), 0] := by
    ext i
    fin_cases i <;> simp [A, x_ls, Matrix.toLpLin_apply]
  have hAxsub : A.toEuclideanLin x_sub = WithLp.toLp 2 ![(0 : ℝ), 0] := by
    ext i
    fin_cases i <;> simp [A, x_sub, Matrix.toLpLin_apply]
  have hls_eq : ‖A.toEuclideanLin x_ls - b‖ =
      ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ := by
    rw [hAxls, hAGb]
  have hstrict_ls : ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ <
      ‖A.toEuclideanLin x_sub - b‖ := by
    have h1 : ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ ^ 2 = 1 := by
      rw [hAGb, EuclideanSpace.norm_sq_eq]
      simp [b, Fin.sum_univ_two]
    have h2 : ‖A.toEuclideanLin x_sub - b‖ ^ 2 = 5 := by
      rw [hAxsub, EuclideanSpace.norm_sq_eq]
      simp [b, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (A.toEuclideanLin (A.pinv.toEuclideanLin b) - b),
      norm_nonneg (A.toEuclideanLin x_sub - b)]
  have hstrict_mn : ‖A.pinv.toEuclideanLin b‖ < ‖x_ls‖ := by
    have h1 : ‖A.pinv.toEuclideanLin b‖ ^ 2 = 2 := by
      rw [hGb, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
      norm_num
    have h2 : ‖x_ls‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x_ls, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (A.pinv.toEuclideanLin b), norm_nonneg x_ls]
  exact ⟨hpinv, hstar, hlin, hPran, hPker, hstrict_ls, hls_eq, hstrict_mn⟩

/-- Concrete rectangular `2 × 1` full-column-rank real witness `A = ![![1], ![1]]`:
exhibits explicit `A.pinv`, `A.toEuclideanLin.moorePenroseInverse`, orthogonal range and kernel
projections, and strict least-squares separation on an inconsistent right-hand side. -/
theorem columnTwoByOne_witness :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
    let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), (1 / 2 : ℝ)]]
    let P_ran : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(1 / 2 : ℝ), (1 / 2 : ℝ)], ![(1 / 2 : ℝ), (1 / 2 : ℝ)]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let x_sub : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    A.pinv = G ∧
      A.toEuclideanLin.moorePenroseInverse = G.toEuclideanLin ∧
      (LinearMap.range A.toEuclideanLin).starProjection.toLinearMap = P_ran.toEuclideanLin ∧
      (LinearMap.ker A.toEuclideanLin).starProjection.toLinearMap = 0 ∧
      ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ < ‖A.toEuclideanLin x_sub - b‖ := by
  intro A G P_ran b x_sub
  have hpinv : A.pinv = G :=
    Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr isMoorePenroseInverse_colMat
  have hlin : A.toEuclideanLin.moorePenroseInverse = G.toEuclideanLin := by
    rw [← toEuclideanLin_pinv_eq_moorePenroseInverse, hpinv]
  have hAG : A * A.pinv = P_ran := by
    rw [hpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, P_ran, Matrix.mul_apply]
  have hKerMat : 1 - A.pinv * A = 0 := by
    rw [hpinv]
    ext i j
    fin_cases i; fin_cases j; simp [A, G]; norm_num
  have hPran : (LinearMap.range A.toEuclideanLin).starProjection.toLinearMap =
      P_ran.toEuclideanLin := by
    rw [orthogonalProj_range_eq_mul_pinv, hAG]
  have hPker : (LinearMap.ker A.toEuclideanLin).starProjection.toLinearMap = 0 := by
    rw [orthogonalProj_ker_eq_one_sub_pinv_mul, hKerMat, map_zero]
  have hGb : A.pinv.toEuclideanLin b = WithLp.toLp 2 ![(1 : ℝ)] := by
    rw [hpinv]
    ext i
    fin_cases i
    simp [G, b, Matrix.toLpLin_apply]
  have hAGb : A.toEuclideanLin (A.pinv.toEuclideanLin b) = WithLp.toLp 2 ![(1 : ℝ), 1] := by
    rw [hGb]
    ext i
    fin_cases i <;> simp [A, Matrix.toLpLin_apply]
  have hAxsub : A.toEuclideanLin x_sub = WithLp.toLp 2 ![(0 : ℝ), 0] := by
    ext i
    fin_cases i <;> simp [A, x_sub, Matrix.toLpLin_apply]
  have hstrict_ls : ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ <
      ‖A.toEuclideanLin x_sub - b‖ := by
    have h1 : ‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ ^ 2 = 2 := by
      rw [hAGb, EuclideanSpace.norm_sq_eq]
      simp [b, Fin.sum_univ_two]
      norm_num
    have h2 : ‖A.toEuclideanLin x_sub - b‖ ^ 2 = 4 := by
      rw [hAxsub, EuclideanSpace.norm_sq_eq]
      simp [b, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (A.toEuclideanLin (A.pinv.toEuclideanLin b) - b),
      norm_nonneg (A.toEuclideanLin x_sub - b)]
  exact ⟨hpinv, hlin, hPran, hPker, hstrict_ls⟩

end Witnesses

end Matrix.PseudoinverseInterop
