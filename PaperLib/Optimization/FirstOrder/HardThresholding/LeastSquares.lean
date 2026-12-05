/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.FirstOrder.HardThresholding.Basic

/-!
# Support-Restricted Euclidean Least Squares and Mutual-Coherence Sparse Recovery

Support-restricted Euclidean least-squares minimization, minimum-norm Moore–Penrose pseudoinverse
solvers on active index sets, mutual-coherence uniqueness, dimension-free sparse approximation
bounds for unit-column dictionaries, and two-stage hard-thresholding pursuit synthesis under
standard Lean axioms:

1. **Support-restricted least squares (`PaperLib.Matrix.IsSupportLeastSquares`,
   `PaperLib.Matrix.supportLeastSquares`)**: submatrix least-squares bridge, universal existence,
   active-set normal equations, and minimum-norm orthogonality and Pythagorean decomposition
   (`PaperLib.Matrix.IsSupportLeastSquares.vecL2NormSq_eq_add_supportLeastSquares`).
2. **Mutual-coherence uniqueness, unit-column sparse error bounds, and two-stage HTP synthesis**:
   submatrix coherence monotonicity, kernel triviality and uniqueness under
   `((Λ.card : ℝ) - 1) * A.mutualCoherence < 1`, Schur's sharp restricted off-diagonal Gram bound,
   disjoint-support cross-Gram bounds, dimension-free $K$-sparse support-LS error bounds, and
   golden-ratio hard-thresholding pursuit bounds
   (`PaperLib.Matrix.IsSupportLeastSquares.vecL2Norm_sub_le_goldenRatio_of_topMagSupport`).

## Main definitions

- `PaperLib.Matrix.IsSupportLeastSquares`: support-restricted Euclidean least-squares minimizer
  predicate on an active index set `Λ`.
- `PaperLib.Matrix.supportLeastSquares`: canonical minimum-norm Moore–Penrose pseudoinverse solver
  zero-extended outside `Λ`.

## Main results

- `PaperLib.Matrix.isSupportLeastSquares_iff_isLeastSquaresSol_submatrix`,
  `PaperLib.Matrix.isSupportLeastSquares_supportLeastSquares`,
  `PaperLib.Matrix.exists_isSupportLeastSquares`,
  `PaperLib.Matrix.isSupportLeastSquares_iff_normal_eq`,
  `PaperLib.Matrix.IsSupportLeastSquares.dotProduct_supportLeastSquares_sub_eq_zero`,
  `PaperLib.Matrix.IsSupportLeastSquares.vecL2NormSq_eq_add_supportLeastSquares`,
  `PaperLib.Matrix.IsSupportLeastSquares.vecL2Norm_supportLeastSquares_le`,
  `PaperLib.Matrix.IsSupportLeastSquares.vecL2Norm_eq_supportLeastSquares_iff`.
- `PaperLib.Matrix.mutualCoherence_submatrix_le`,
  `PaperLib.Matrix.eq_zero_of_mulVec_eq_zero_of_mutualCoherence`,
  `PaperLib.Matrix.IsSupportLeastSquares.unique`,
  `PaperLib.Matrix.IsSupportLeastSquares.eq_supportLeastSquares`,
  `PaperLib.Matrix.colEuclidean_norm_eq_one_of_sum_sq`,
  `PaperLib.Matrix.colEuclidean_ne_zero_of_sum_sq`,
  `PaperLib.Matrix.abs_transpose_mul_self_apply_le_mutualCoherence`,
  `PaperLib.Matrix.vecL2Norm_vecRestrict_gram_sub_le_of_unitCol`,
  `PaperLib.Matrix.vecL2Norm_vecRestrict_gram_ge_of_unitCol`,
  `PaperLib.Matrix.vecL2Norm_vecRestrict_gram_le_of_disjoint_of_unitCol`,
  `PaperLib.Matrix.IsSupportLeastSquares.vecL2Norm_sub_le_of_unitCol_sub_one`,
  `PaperLib.Matrix.IsSupportLeastSquares.vecL2Norm_sub_le_of_unitCol`,
  `PaperLib.Matrix.IsSupportLeastSquares.vecL2Norm_sub_le_goldenRatio_of_topMagSupport`,
  `PaperLib.Matrix.IsSupportLeastSquares.vecL2Norm_sub_le_goldenRatio_of_topMagSupport_sq`.

## References

- S. Foucart, *Hard Thresholding Pursuit: An Algorithm for Compressive Sensing*, SIAM J. Numer.
  Anal. **49** (2011), no. 6, 2543–2563, `doi:10.1137/100806278`.
- D. L. Donoho and M. Elad, *Optimally sparse representation in general (nonorthogonal)
  dictionaries via $\ell^1$ minimization*, Proc. Natl. Acad. Sci. USA **100** (2003), no. 5,
  2197–2202, `doi:10.1073/pnas.0437847100`.
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser / Springer, New York, 2013,
  `doi:10.1007/978-0-8176-4948-7`, ISBN 978-0-8176-4947-0.

## Tags

hard thresholding pursuit, support-restricted least squares, mutual coherence, sparse recovery
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix

namespace PaperLib.Matrix

/-! ### 1. Support-restricted least squares and canonical pseudoinverse solver -/

section SupportLeastSquaresDefs

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma sparseSupport_subset_iff_forall_notMem {v : n → ℝ} {Λ : Finset n} :
    sparseSupport v ⊆ Λ ↔ ∀ j, j ∉ Λ → v j = 0 :=
  ⟨fun h _ hj ↦ not_not.mp fun hne ↦ hj (h (mem_sparseSupport_iff.mpr hne)),
   fun h j hj ↦ by_contra fun hjΛ ↦ mem_sparseSupport_iff.mp hj (h j hjΛ)⟩

/-- A vector `z : n → ℝ` is a support-restricted Euclidean least-squares solution for `(A, y)`
on `Λ : Finset n` if `z` vanishes outside `Λ` and minimizes the Euclidean residual norm
`vecL2Norm (y - A *ᵥ w)` over all vectors `w : n → ℝ` vanishing outside `Λ`. -/
def IsSupportLeastSquares (A : Matrix m n ℝ) (y : m → ℝ) (Λ : Finset n) (z : n → ℝ) : Prop :=
  (∀ j, j ∉ Λ → z j = 0) ∧
    ∀ w : n → ℝ, (∀ j, j ∉ Λ → w j = 0) → vecL2Norm (y - A *ᵥ z) ≤ vecL2Norm (y - A *ᵥ w)

/-- Equivalence characterization of `PaperLib.Matrix.IsSupportLeastSquares`. -/
@[grind =]
theorem isSupportLeastSquares_iff {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n} {z : n → ℝ} :
    IsSupportLeastSquares A y Λ z ↔ (∀ j, j ∉ Λ → z j = 0) ∧
      ∀ w : n → ℝ, (∀ j, j ∉ Λ → w j = 0) → vecL2Norm (y - A *ᵥ z) ≤ vecL2Norm (y - A *ᵥ w) :=
  Iff.rfl

/-- Equivalent `Matrix.sparseSupport` characterization of
`PaperLib.Matrix.IsSupportLeastSquares`. -/
theorem isSupportLeastSquares_iff_sparseSupport {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n}
    {z : n → ℝ} :
    IsSupportLeastSquares A y Λ z ↔ sparseSupport z ⊆ Λ ∧
      ∀ w : n → ℝ, sparseSupport w ⊆ Λ → vecL2Norm (y - A *ᵥ z) ≤ vecL2Norm (y - A *ᵥ w) := by
  rw [isSupportLeastSquares_iff, sparseSupport_subset_iff_forall_notMem]
  exact and_congr_right' (forall_congr' fun _ ↦
    imp_congr_left sparseSupport_subset_iff_forall_notMem.symm)

/-- A support-restricted least-squares solution on `Λ` vanishes at every coordinate outside `Λ`. -/
theorem IsSupportLeastSquares.eq_zero_of_notMem {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n}
    {z : n → ℝ} (hz : IsSupportLeastSquares A y Λ z) {j : n} (hj : j ∉ Λ) : z j = 0 := hz.1 j hj

/-- The nonzero support of a support-restricted least-squares solution on `Λ` lies inside `Λ`. -/
theorem IsSupportLeastSquares.sparseSupport_subset {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n}
    {z : n → ℝ} (hz : IsSupportLeastSquares A y Λ z) : sparseSupport z ⊆ Λ :=
  sparseSupport_subset_iff_forall_notMem.mpr hz.1

/-- A support-restricted least-squares solution `z` on `Λ` has residual norm at most that of any
candidate `w` vanishing outside `Λ`. -/
theorem IsSupportLeastSquares.vecL2Norm_sub_le {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n}
    {z w : n → ℝ} (hz : IsSupportLeastSquares A y Λ z) (hw : ∀ j, j ∉ Λ → w j = 0) :
    vecL2Norm (y - A *ᵥ z) ≤ vecL2Norm (y - A *ᵥ w) := hz.2 w hw

/-- Every support-restricted least-squares solution on `Λ` is `Λ.card`-sparse. -/
theorem IsSupportLeastSquares.isSparseVec {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n}
    {z : n → ℝ} (hz : IsSupportLeastSquares A y Λ z) : IsSparseVec Λ.card z :=
  isSparseVec_iff.mpr ⟨Λ, le_rfl, fun _ hj ↦ hz.eq_zero_of_notMem hj⟩

/-- The zero vector is a support-restricted least-squares solution for a zero right-hand side. -/
theorem isSupportLeastSquares_zero_right (A : Matrix m n ℝ) (Λ : Finset n) :
    IsSupportLeastSquares A 0 Λ 0 :=
  ⟨fun _ _ ↦ rfl, fun w _ ↦ by simpa using vecL2Norm_nonneg (A *ᵥ w)⟩

/-- On the empty support `∅`, `0` is the unique support-restricted least-squares solution. -/
theorem isSupportLeastSquares_empty_iff {A : Matrix m n ℝ} {y : m → ℝ} {z : n → ℝ} :
    IsSupportLeastSquares A y ∅ z ↔ z = 0 := by
  refine ⟨fun hz ↦ funext fun j ↦ hz.eq_zero_of_notMem (Finset.notMem_empty j), ?_⟩
  rintro rfl; refine ⟨fun _ _ ↦ rfl, fun w hw ↦ ?_⟩
  rw [show w = 0 from funext fun j ↦ hw j (Finset.notMem_empty j)]

end SupportLeastSquaresDefs

section SupportLeastSquaresSolver

variable {m n : Type*} [Fintype m] [DecidableEq n]

/-- Canonical support-restricted least-squares solver obtained by applying the Moore–Penrose
pseudoinverse of the active column submatrix `A.submatrix id Subtype.val` to `y` on `Λ` and
extending by zero outside `Λ`. -/
noncomputable def supportLeastSquares (A : Matrix m n ℝ) (y : m → ℝ) (Λ : Finset n) : n → ℝ :=
  fun j ↦ if hj : j ∈ Λ then ((A.submatrix id (Subtype.val : Λ → n)).pinv *ᵥ y) ⟨j, hj⟩ else 0

/-- Definitional formula for `Matrix.supportLeastSquares`. -/
theorem supportLeastSquares_def (A : Matrix m n ℝ) (y : m → ℝ) (Λ : Finset n) :
    supportLeastSquares A y Λ = fun j ↦
      if hj : j ∈ Λ then ((A.submatrix id (Subtype.val : Λ → n)).pinv *ᵥ y) ⟨j, hj⟩ else 0 := by
  rfl

/-- Outside `Λ`, `Matrix.supportLeastSquares A y Λ` evaluates to `0`. -/
@[simp, grind =] theorem supportLeastSquares_apply_of_notMem (A : Matrix m n ℝ) (y : m → ℝ)
    {Λ : Finset n} {j : n} (hj : j ∉ Λ) : supportLeastSquares A y Λ j = 0 := by
  simp [supportLeastSquares_def, hj]

/-- On `Λ`, `Matrix.supportLeastSquares A y Λ` agrees with `(A.submatrix id Subtype.val).pinv *ᵥ y`.
-/
theorem supportLeastSquares_apply_of_mem (A : Matrix m n ℝ) (y : m → ℝ) {Λ : Finset n}
    {j : n} (hj : j ∈ Λ) :
    supportLeastSquares A y Λ j = ((A.submatrix id (Subtype.val : Λ → n)).pinv *ᵥ y) ⟨j, hj⟩ := by
  simp [supportLeastSquares_def, hj]

/-- On the empty active set `∅`, `Matrix.supportLeastSquares` returns `0`. -/
@[simp, grind =] theorem supportLeastSquares_empty (A : Matrix m n ℝ) (y : m → ℝ) :
    supportLeastSquares A y ∅ = 0 := by ext j; simp

/-- For a zero right-hand side, `Matrix.supportLeastSquares` returns `0`. -/
@[simp, grind =] theorem supportLeastSquares_zero_right (A : Matrix m n ℝ) (Λ : Finset n) :
    supportLeastSquares A 0 Λ = 0 := by ext j; simp [supportLeastSquares_def]

/-- For the zero matrix, `Matrix.supportLeastSquares` returns `0`. -/
@[simp, grind =] theorem supportLeastSquares_zero_left (y : m → ℝ) (Λ : Finset n) :
    supportLeastSquares (0 : Matrix m n ℝ) y Λ = 0 := by
  ext j; rw [supportLeastSquares_def, show (0 : Matrix m n ℝ).submatrix id Subtype.val = 0 from rfl]
  simp

end SupportLeastSquaresSolver

private lemma submatrix_mulVec_eq_of_support {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    {Λ : Finset n} {v : n → ℝ} (hv : ∀ j, j ∉ Λ → v j = 0) :
    (A.submatrix id (Subtype.val : Λ → n)) *ᵥ (fun k : Λ ↦ v k.1) = A *ᵥ v := by
  classical
  ext i; simp only [mulVec, dotProduct, submatrix_apply, id_eq]
  rw [Finset.univ_eq_attach, Λ.sum_attach (fun j ↦ A i j * v j)]
  exact Finset.sum_subset (Finset.subset_univ Λ) fun j _ hj ↦ by rw [hv j hj, mul_zero]

private lemma norm_toEuclideanLin_sub_eq_vecL2Norm {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] (B : Matrix m k ℝ) (y : m → ℝ) (u : EuclideanSpace ℝ k) :
    ‖B.toEuclideanLin u - WithLp.toLp 2 y‖ = vecL2Norm (y - B *ᵥ u.ofLp) := by
  rw [← vecL2Norm_neg, neg_sub, vecL2Norm_eq_norm_toLp]; congr 1

section SupportLeastSquaresNormalEq

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The support of `Matrix.supportLeastSquares A y Λ` is contained in `Λ`. -/
theorem sparseSupport_supportLeastSquares_subset [DecidableEq n]
    (A : Matrix m n ℝ) (y : m → ℝ) (Λ : Finset n) :
    sparseSupport (supportLeastSquares A y Λ) ⊆ Λ :=
  sparseSupport_subset_iff_forall_notMem.mpr fun _ hj ↦ supportLeastSquares_apply_of_notMem A y hj

/-- Bridge between `Matrix.IsSupportLeastSquares` on `Λ` and `Matrix.IsLeastSquaresSol` on the
active column submatrix `A.submatrix id (Subtype.val : Λ → n)`. -/
theorem isSupportLeastSquares_iff_isLeastSquaresSol_submatrix [DecidableEq n]
    {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n} {z : n → ℝ} :
    IsSupportLeastSquares A y Λ z ↔ (∀ j, j ∉ Λ → z j = 0) ∧
      (A.submatrix id (Subtype.val : Λ → n)).IsLeastSquaresSol (WithLp.toLp 2 y)
        (WithLp.toLp 2 fun k : Λ ↦ z k.1) := by
  rw [isSupportLeastSquares_iff]
  refine and_congr_right fun hz ↦ ?_; rw [isLeastSquaresSol_iff]; constructor
  · intro hopt u
    let w : n → ℝ := fun j ↦ if hj : j ∈ Λ then u.ofLp ⟨j, hj⟩ else 0
    have hw : ∀ j, j ∉ Λ → w j = 0 := fun j hj ↦ by simp [w, hj]
    have hwu : (fun k : Λ ↦ w k.1) = u.ofLp := funext fun ⟨j, hj⟩ ↦ by simp [w, hj]
    rw [norm_toEuclideanLin_sub_eq_vecL2Norm, norm_toEuclideanLin_sub_eq_vecL2Norm]
    simpa only [WithLp.ofLp_toLp, submatrix_mulVec_eq_of_support A hz, ← hwu,
      submatrix_mulVec_eq_of_support A hw] using hopt w hw
  · intro hls w hw
    have hle := hls (WithLp.toLp 2 fun k : Λ ↦ w k.1)
    rwa [norm_toEuclideanLin_sub_eq_vecL2Norm, norm_toEuclideanLin_sub_eq_vecL2Norm,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, submatrix_mulVec_eq_of_support A hz,
      submatrix_mulVec_eq_of_support A hw] at hle

/-- The canonical pseudoinverse solver `Matrix.supportLeastSquares A y Λ` solves the
support-restricted least-squares problem on `Λ`. -/
theorem isSupportLeastSquares_supportLeastSquares [DecidableEq n]
    (A : Matrix m n ℝ) (y : m → ℝ) (Λ : Finset n) :
    IsSupportLeastSquares A y Λ (supportLeastSquares A y Λ) := by
  let _ : DecidableEq m := Classical.decEq m
  rw [isSupportLeastSquares_iff_isLeastSquaresSol_submatrix]
  refine ⟨fun j hj ↦ supportLeastSquares_apply_of_notMem A y hj, ?_⟩
  have hpinv : (WithLp.toLp 2 fun k : Λ ↦ supportLeastSquares A y Λ k.1) =
      (A.submatrix id (Subtype.val : Λ → n)).pinv.toEuclideanLin (WithLp.toLp 2 y) := by
    ext ⟨j, hj⟩; exact supportLeastSquares_apply_of_mem A y hj
  exact hpinv ▸ isLeastSquaresSol_pinv _ (WithLp.toLp 2 y)

/-- Support-restricted Euclidean least-squares solutions always exist for every matrix `A`,
target vector `y`, and active index set `Λ`. -/
theorem exists_isSupportLeastSquares (A : Matrix m n ℝ) (y : m → ℝ) (Λ : Finset n) :
    ∃ z : n → ℝ, IsSupportLeastSquares A y Λ z := by
  classical exact ⟨supportLeastSquares A y Λ, isSupportLeastSquares_supportLeastSquares A y Λ⟩

/-- Active-set normal-equations characterization of `Matrix.IsSupportLeastSquares`: `z` is a
support-restricted least-squares solution on `Λ` if and only if `z` vanishes outside `Λ` and
`((Aᵀ * A) *ᵥ z) j = (Aᵀ *ᵥ y) j` for every `j ∈ Λ`. -/
theorem isSupportLeastSquares_iff_normal_eq {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n}
    {z : n → ℝ} :
    IsSupportLeastSquares A y Λ z ↔
      (∀ j, j ∉ Λ → z j = 0) ∧ ∀ j ∈ Λ, ((Aᵀ * A) *ᵥ z) j = (Aᵀ *ᵥ y) j := by
  classical
  rw [isSupportLeastSquares_iff_isLeastSquaresSol_submatrix]
  refine and_congr_right fun hz ↦ ?_
  set B : Matrix m Λ ℝ := A.submatrix id (Subtype.val : Λ → n)
  have hBconj : Bᴴ = Bᵀ := B.conjTranspose_eq_transpose_of_trivial
  have hBy : Bᴴ *ᵥ y = fun k : Λ ↦ (Aᵀ *ᵥ y) k.1 := by
    rw [hBconj]; ext k; simp [B, mulVec, dotProduct]
  have hBz : (Bᴴ * B) *ᵥ (fun k : Λ ↦ z k.1) = fun k : Λ ↦ ((Aᵀ * A) *ᵥ z) k.1 := by
    rw [hBconj, ← mulVec_mulVec, submatrix_mulVec_eq_of_support A hz, ← mulVec_mulVec]
    ext k; simp [B, mulVec, dotProduct]
  rw [isLeastSquaresSol_iff_normal_mulVec]; dsimp only [WithLp.ofLp_toLp]
  rw [hBz, hBy, funext_iff, Subtype.forall]

private lemma norm_toLp_subtype_sq_eq_vecL2NormSq {Λ : Finset n} {v : n → ℝ}
    (hv : ∀ j, j ∉ Λ → v j = 0) :
    ‖(WithLp.toLp 2 fun k : Λ ↦ v k.1 : EuclideanSpace ℝ Λ)‖ ^ 2 = vecL2NormSq v := by
  classical
  rw [← vecL2Norm_eq_norm_toLp, sq_vecL2Norm, vecL2NormSq_def, Finset.univ_eq_attach,
    Λ.sum_attach (fun j ↦ (v j) ^ 2), ← vecL2NormSq_vecRestrict,
    vecRestrict_eq_self_of_support_subset hv]

/-- Pythagorean minimum-norm identity for `Matrix.supportLeastSquares`: for every
support-restricted least-squares solution `z` on `Λ`, `vecL2NormSq z =
vecL2NormSq (supportLeastSquares A y Λ) + vecL2NormSq (z - supportLeastSquares A y Λ)`. -/
theorem IsSupportLeastSquares.vecL2NormSq_eq_add_supportLeastSquares [DecidableEq n]
    {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n} {z : n → ℝ}
    (hz : IsSupportLeastSquares A y Λ z) :
    vecL2NormSq z =
      vecL2NormSq (supportLeastSquares A y Λ) + vecL2NormSq (z - supportLeastSquares A y Λ) := by
  let _ : DecidableEq m := Classical.decEq m
  obtain ⟨hz_supp, hls⟩ := isSupportLeastSquares_iff_isLeastSquaresSol_submatrix.mp hz
  have hpinv : (A.submatrix id (Subtype.val : Λ → n)).pinv.toEuclideanLin (WithLp.toLp 2 y) =
      WithLp.toLp 2 fun k : Λ ↦ supportLeastSquares A y Λ k.1 := by
    ext ⟨j, hj⟩; exact (supportLeastSquares_apply_of_mem A y hj).symm
  have hsub : (WithLp.toLp 2 fun k : Λ ↦ z k.1 : EuclideanSpace ℝ Λ) -
      (WithLp.toLp 2 fun k : Λ ↦ supportLeastSquares A y Λ k.1) =
      WithLp.toLp 2 fun k : Λ ↦ (z - supportLeastSquares A y Λ) k.1 := rfl
  have hpyth := norm_sq_eq_norm_pinv_sq_add_norm_sub_sq hls
  rwa [hpinv, hsub, norm_toLp_subtype_sq_eq_vecL2NormSq hz_supp,
    norm_toLp_subtype_sq_eq_vecL2NormSq (fun _ hj ↦ supportLeastSquares_apply_of_notMem A y hj),
    norm_toLp_subtype_sq_eq_vecL2NormSq (fun j hj ↦ by simp [hz_supp j hj, hj])] at hpyth

/-- Minimum-norm orthogonality: `Matrix.supportLeastSquares A y Λ` is orthogonal in Euclidean dot
product to `z - supportLeastSquares A y Λ` for every support-restricted least-squares solution `z`
on `Λ`. -/
theorem IsSupportLeastSquares.dotProduct_supportLeastSquares_sub_eq_zero [DecidableEq n]
    {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n} {z : n → ℝ}
    (hz : IsSupportLeastSquares A y Λ z) :
    dotProduct (supportLeastSquares A y Λ) (z - supportLeastSquares A y Λ) = 0 := by
  have hexp := vecL2NormSq_add (supportLeastSquares A y Λ) (z - supportLeastSquares A y Λ)
  rw [add_sub_cancel, hz.vecL2NormSq_eq_add_supportLeastSquares] at hexp; linarith

/-- `Matrix.supportLeastSquares A y Λ` has minimum Euclidean norm among all support-restricted
least-squares solutions on `Λ`. -/
theorem IsSupportLeastSquares.vecL2Norm_supportLeastSquares_le [DecidableEq n]
    {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n} {z : n → ℝ}
    (hz : IsSupportLeastSquares A y Λ z) :
    vecL2Norm (supportLeastSquares A y Λ) ≤ vecL2Norm z := by
  refine (sq_le_sq₀ (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)).mp ?_
  rw [sq_vecL2Norm, sq_vecL2Norm, hz.vecL2NormSq_eq_add_supportLeastSquares]
  exact le_add_of_nonneg_right (vecL2NormSq_nonneg _)

/-- Among support-restricted least-squares solutions on `Λ`, `vecL2Norm z` equals
`vecL2Norm (supportLeastSquares A y Λ)` if and only if `z = supportLeastSquares A y Λ`. -/
theorem IsSupportLeastSquares.vecL2Norm_eq_supportLeastSquares_iff [DecidableEq n]
    {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n} {z : n → ℝ}
    (hz : IsSupportLeastSquares A y Λ z) :
    vecL2Norm z = vecL2Norm (supportLeastSquares A y Λ) ↔ z = supportLeastSquares A y Λ := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ congrArg vecL2Norm h⟩
  have hpyth := hz.vecL2NormSq_eq_add_supportLeastSquares
  have hsq : vecL2NormSq z = vecL2NormSq (supportLeastSquares A y Λ) := by
    rw [← sq_vecL2Norm, ← sq_vecL2Norm, hnorm]
  exact sub_eq_zero.mp (vecL2NormSq_eq_zero_iff.mp (by linarith))

end SupportLeastSquaresNormalEq

section SupportLeastSquaresWitnesses

/-- Positive and negative separation witnesses for `PaperLib.Matrix.IsSupportLeastSquares` on
`Fin 2`. -/
private theorem exists_isSupportLeastSquares_and_not_fin2 :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (Λ : Finset (Fin 2)) (z : Fin 2 → ℝ),
      A ≠ 0 ∧ z ≠ 0 ∧ IsSupportLeastSquares A y Λ z) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (Λ : Finset (Fin 2)) (z : Fin 2 → ℝ),
      (∀ j, j ∉ Λ → z j = 0) ∧ ¬ IsSupportLeastSquares A y Λ z) := by
  refine ⟨⟨1, ![1, 2], {0}, ![1, 0], one_ne_zero, fun h ↦ by
      have h0 := congrFun h 0; norm_num at h0, ?_⟩,
    ⟨1, ![1, 2], {0}, 0, fun _ _ ↦ rfl, fun h ↦ ?_⟩⟩
  · rw [isSupportLeastSquares_iff_normal_eq]
    refine ⟨fun j hj ↦ by fin_cases j <;> simp_all, fun j hj ↦ ?_⟩
    rw [Finset.mem_singleton.mp hj]; simp
  · rw [isSupportLeastSquares_iff_normal_eq] at h
    have h0 := h.2 0 (Finset.mem_singleton_self 0); simp at h0

end SupportLeastSquaresWitnesses

/-! ### 2. Mutual-coherence uniqueness and dimension-free unit-column sparse error bounds -/

section SubmatrixCoherence

variable {m n k : Type*} [Fintype m]

/-- Restricting columns along an injective map does not increase `Matrix.mutualCoherence`. -/
theorem mutualCoherence_submatrix_le (A : Matrix m n ℝ) {f : k → n} (hf : Function.Injective f) :
    (A.submatrix id f).mutualCoherence ≤ A.mutualCoherence := by
  refine (mutualCoherence_le_iff (A.submatrix id f) (mutualCoherence_nonneg A)).mpr fun i j hij ↦ ?_
  have hcol : ∀ r : k, (A.submatrix id f).colEuclidean r = A.colEuclidean (f r) :=
    fun r ↦ by ext s; simp
  rw [hcol i, hcol j]
  by_cases hprod : ‖A.colEuclidean (f i)‖ * ‖A.colEuclidean (f j)‖ = 0
  · rw [hprod, div_zero]; exact mutualCoherence_nonneg A
  · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hprod)), ← mul_assoc]
    exact abs_inner_colEuclidean_le_mutualCoherence A (hf.ne hij)

end SubmatrixCoherence

section MutualCoherenceUniqueness

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma ncard_support_eq_card_sparseSupport {α : Type*} [Fintype α] (v : α → ℝ) :
    (Function.support v).ncard = (sparseSupport v).card := by
  rw [show Function.support v = (sparseSupport v : Set α) by ext j; simp [Function.mem_support],
    Set.ncard_coe_finset]

/-- Support-restricted kernel triviality under mutual coherence: if all columns of `A` in `Λ` are
nonzero and `((Λ.card : ℝ) - 1) * A.mutualCoherence < 1`, then every vector `u` supported in `Λ`
with `A *ᵥ u = 0` is zero. -/
theorem eq_zero_of_mulVec_eq_zero_of_mutualCoherence {A : Matrix m n ℝ} {Λ : Finset n}
    (hnz : ∀ j ∈ Λ, A.colEuclidean j ≠ 0) (hcoh : ((Λ.card : ℝ) - 1) * A.mutualCoherence < 1)
    {u : n → ℝ} (hu : ∀ j, j ∉ Λ → u j = 0) (hAu : A *ᵥ u = 0) : u = 0 := by
  classical
  by_contra hu_ne
  let B : Matrix m Λ ℝ := A.submatrix id (Subtype.val : Λ → n)
  let uΛ : Λ → ℝ := fun k ↦ u k.1
  have huΛ_ne : uΛ ≠ 0 := fun h0 ↦ hu_ne <| funext fun j ↦
    if hj : j ∈ Λ then congrFun h0 ⟨j, hj⟩ else hu j hj
  have hBnz : ∀ k : Λ, B.colEuclidean k ≠ 0 := fun k ↦ by
    have hcol : B.colEuclidean k = A.colEuclidean k.1 := by ext i; simp [B]
    exact hcol ▸ hnz k.1 k.2
  have h1 := one_le_mutualCoherence_mul_ncard_support_sub_one hBnz huΛ_ne
    (by rw [submatrix_mulVec_eq_of_support A hu, hAu])
  rw [ncard_support_eq_card_sparseSupport] at h1
  obtain ⟨k₀, hk₀⟩ : ∃ k : Λ, uΛ k ≠ 0 := by by_contra! h; exact huΛ_ne (funext h)
  have hpos_card : (1 : ℝ) ≤ ((sparseSupport uΛ).card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨k₀, mem_sparseSupport_iff.mpr hk₀⟩
  have hle_card : ((sparseSupport uΛ).card : ℝ) ≤ (Λ.card : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (sparseSupport uΛ)).trans_eq (Fintype.card_coe Λ)
  have hbound : B.mutualCoherence * (((sparseSupport uΛ).card : ℝ) - 1) ≤
      ((Λ.card : ℝ) - 1) * A.mutualCoherence :=
    (mul_le_mul_of_nonneg_right (mutualCoherence_submatrix_le A Subtype.val_injective)
      (by linarith)).trans <| (mul_le_mul_of_nonneg_left (by linarith)
      (mutualCoherence_nonneg A)).trans_eq (mul_comm _ _)
  linarith

/-- Uniqueness of support-restricted least-squares solutions under
`((Λ.card : ℝ) - 1) * A.mutualCoherence < 1` and nonzero active columns. -/
theorem IsSupportLeastSquares.unique {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n}
    (hnz : ∀ j ∈ Λ, A.colEuclidean j ≠ 0)
    (hcoh : ((Λ.card : ℝ) - 1) * A.mutualCoherence < 1) {z₁ z₂ : n → ℝ}
    (hz₁ : IsSupportLeastSquares A y Λ z₁) (hz₂ : IsSupportLeastSquares A y Λ z₂) : z₁ = z₂ := by
  classical
  obtain ⟨hz₁_supp, hz₁_eq⟩ := isSupportLeastSquares_iff_normal_eq.mp hz₁
  obtain ⟨hz₂_supp, hz₂_eq⟩ := isSupportLeastSquares_iff_normal_eq.mp hz₂
  let u : n → ℝ := z₁ - z₂
  have hu_supp : ∀ j, j ∉ Λ → u j = 0 := fun j hj ↦ by simp [u, hz₁_supp j hj, hz₂_supp j hj]
  have hu_gram : ∀ j ∈ Λ, ((Aᵀ * A) *ᵥ u) j = 0 := fun j hj ↦ by
    change ((Aᵀ * A) *ᵥ (z₁ - z₂)) j = 0
    rw [mulVec_sub, Pi.sub_apply, hz₁_eq j hj, hz₂_eq j hj, sub_self]
  have hdot : dotProduct (A *ᵥ u) (A *ᵥ u) = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, mulVec_mulVec]
    exact Finset.sum_eq_zero fun j _ ↦
      if hj : j ∈ Λ then by rw [hu_gram j hj, mul_zero] else by rw [hu_supp j hj, zero_mul]
  have hAu : A *ᵥ u = 0 := vecL2NormSq_eq_zero_iff.mp ((vecL2NormSq_eq_dotProduct _).trans hdot)
  exact sub_eq_zero.mp (eq_zero_of_mulVec_eq_zero_of_mutualCoherence hnz hcoh hu_supp hAu)

/-- Uniqueness of support-restricted least-squares solutions under
`(Λ.card : ℝ) * A.mutualCoherence < 1` and nonzero active columns. -/
theorem IsSupportLeastSquares.unique_of_card_mul_lt {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n}
    (hnz : ∀ j ∈ Λ, A.colEuclidean j ≠ 0) (hcoh : (Λ.card : ℝ) * A.mutualCoherence < 1)
    {z₁ z₂ : n → ℝ} (hz₁ : IsSupportLeastSquares A y Λ z₁)
    (hz₂ : IsSupportLeastSquares A y Λ z₂) : z₁ = z₂ :=
  hz₁.unique hnz (by linarith [mutualCoherence_nonneg A]) hz₂

/-- Under `((Λ.card : ℝ) - 1) * A.mutualCoherence < 1` and nonzero active columns, every
support-restricted least-squares solution equals `Matrix.supportLeastSquares A y Λ`. -/
theorem IsSupportLeastSquares.eq_supportLeastSquares [DecidableEq n]
    {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n} (hnz : ∀ j ∈ Λ, A.colEuclidean j ≠ 0)
    (hcoh : ((Λ.card : ℝ) - 1) * A.mutualCoherence < 1) {z : n → ℝ}
    (hz : IsSupportLeastSquares A y Λ z) : z = supportLeastSquares A y Λ :=
  hz.unique hnz hcoh (isSupportLeastSquares_supportLeastSquares A y Λ)

/-- Under `(Λ.card : ℝ) * A.mutualCoherence < 1` and nonzero active columns, every
support-restricted least-squares solution equals `Matrix.supportLeastSquares A y Λ`. -/
theorem IsSupportLeastSquares.eq_supportLeastSquares_of_card_mul_lt [DecidableEq n]
    {A : Matrix m n ℝ} {y : m → ℝ} {Λ : Finset n} (hnz : ∀ j ∈ Λ, A.colEuclidean j ≠ 0)
    (hcoh : (Λ.card : ℝ) * A.mutualCoherence < 1) {z : n → ℝ}
    (hz : IsSupportLeastSquares A y Λ z) : z = supportLeastSquares A y Λ :=
  hz.eq_supportLeastSquares hnz (by linarith [mutualCoherence_nonneg A])

end MutualCoherenceUniqueness

section UnitColGramEntryBounds

variable {m n : Type*} [Fintype m]

/-- A column of `A` with unit sum of squared entries has Euclidean norm `1`. -/
theorem colEuclidean_norm_eq_one_of_sum_sq {A : Matrix m n ℝ} {j : n}
    (hj : ∑ i : m, (A i j) ^ 2 = 1) : ‖A.colEuclidean j‖ = 1 := by
  have hsq : ‖A.colEuclidean j‖ ^ 2 = ∑ i : m, (A i j) ^ 2 := by
    simpa only [colEuclidean_apply] using EuclideanSpace.real_norm_sq_eq (A.colEuclidean j)
  nlinarith [norm_nonneg (A.colEuclidean j)]

/-- A column of `A` with unit sum of squared entries is nonzero. -/
theorem colEuclidean_ne_zero_of_sum_sq {A : Matrix m n ℝ} {j : n}
    (hj : ∑ i : m, (A i j) ^ 2 = 1) : A.colEuclidean j ≠ 0 :=
  fun h0 ↦ by simpa [h0] using colEuclidean_norm_eq_one_of_sum_sq hj

private lemma transpose_mul_self_apply_self_of_sum_sq {A : Matrix m n ℝ} {j : n}
    (hj : ∑ i : m, (A i j) ^ 2 = 1) : (Aᵀ * A) j j = 1 := by
  simpa only [Matrix.mul_apply, transpose_apply, sq] using hj

/-- Off-diagonal Gram entries of a unit-column matrix are bounded in magnitude by
`A.mutualCoherence`. -/
theorem abs_transpose_mul_self_apply_le_mutualCoherence {A : Matrix m n ℝ}
    (hunit : ∀ j : n, ∑ i : m, (A i j) ^ 2 = 1) {i j : n} (hij : i ≠ j) :
    |(Aᵀ * A) i j| ≤ A.mutualCoherence := by
  have hinner : (Aᵀ * A) i j = ⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ := by
    rw [Matrix.mul_apply, PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [hinner]
  simpa only [colEuclidean_norm_eq_one_of_sum_sq (hunit i),
    colEuclidean_norm_eq_one_of_sum_sq (hunit j), mul_one] using
    abs_inner_colEuclidean_le_mutualCoherence A hij

end UnitColGramEntryBounds

section UnitColSparseErrorBound

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Sharp Schur off-diagonal restricted Gram bound for unit-column matrices: for any `u` vanishing
outside `Λ`, `‖((Aᵀ * A - I) u)_Λ‖₂ ≤ (|Λ| - 1) μ(A) ‖u‖₂`. -/
theorem vecL2Norm_vecRestrict_gram_sub_le_of_unitCol {A : Matrix m n ℝ}
    (hunit : ∀ j : n, ∑ i : m, (A i j) ^ 2 = 1) {Λ : Finset n} {u : n → ℝ}
    (hu : ∀ j, j ∉ Λ → u j = 0) :
    vecL2Norm (vecRestrict Λ (((Aᵀ * A) *ᵥ u) - u)) ≤
      ((Λ.card : ℝ) - 1) * A.mutualCoherence * vecL2Norm u := by
  let d : n → ℝ := ((Aᵀ * A) *ᵥ u) - u
  have hd_apply : ∀ i ∈ Λ, d i = ∑ j ∈ Λ.erase i, (Aᵀ * A) i j * u j := fun i hi ↦ by
    have hmul : ((Aᵀ * A) *ᵥ u) i = ∑ j ∈ Λ, (Aᵀ * A) i j * u j := by
      rw [mulVec, dotProduct]
      exact (Finset.sum_subset (Finset.subset_univ Λ) fun j _ hj ↦ by rw [hu j hj, mul_zero]).symm
    dsimp only [d]; rw [Pi.sub_apply, hmul, ← Finset.add_sum_erase _ _ hi,
      transpose_mul_self_apply_self_of_sum_sq (hunit i), one_mul, add_sub_cancel_left]
  rcases Nat.lt_or_ge Λ.card 2 with hlt | hge
  · interval_cases hcard : Λ.card
    · rw [Finset.card_eq_zero.mp hcard] at hu ⊢
      simp [show u = 0 from funext fun j ↦ hu j (Finset.notMem_empty j)]
    · have hzero : vecRestrict Λ d = 0 := by
        ext i; by_cases hi : i ∈ Λ
        · have herase : Λ.erase i = ∅ :=
            Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi, hcard])
          simp [hi, hd_apply i hi, herase]
        · simp [hi]
      rw [hzero, vecL2Norm_zero, Nat.cast_one, sub_self, zero_mul, zero_mul]
  · have hμ := mutualCoherence_nonneg A
    have hcard_ge : (2 : ℝ) ≤ (Λ.card : ℝ) := by exact_mod_cast hge
    let S₁ : ℝ := vecL1NormOn Λ u
    have hd_sq : ∀ i ∈ Λ, (d i) ^ 2 ≤ A.mutualCoherence ^ 2 * (S₁ - |u i|) ^ 2 := fun i hi ↦ by
      have herase_sum : ∑ j ∈ Λ.erase i, |u j| = S₁ - |u i| := by
        have hadd := Finset.add_sum_erase Λ (fun j ↦ |u j|) hi
        dsimp only [S₁]; rw [vecL1NormOn_def]; linarith
      have habs : |d i| ≤ A.mutualCoherence * (S₁ - |u i|) := calc
        |d i| = |∑ j ∈ Λ.erase i, (Aᵀ * A) i j * u j| := by rw [hd_apply i hi]
        _ ≤ ∑ j ∈ Λ.erase i, |(Aᵀ * A) i j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Λ.erase i, |(Aᵀ * A) i j| * |u j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ ∑ j ∈ Λ.erase i, A.mutualCoherence * |u j| :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
            (abs_transpose_mul_self_apply_le_mutualCoherence hunit
              (Finset.ne_of_mem_erase hj).symm) (abs_nonneg _)
        _ = A.mutualCoherence * (S₁ - |u i|) := by rw [← Finset.mul_sum, herase_sum]
      have hrhs_nn : 0 ≤ A.mutualCoherence * (S₁ - |u i|) := (abs_nonneg _).trans habs
      nlinarith [sq_abs (d i), abs_nonneg (d i)]
    have hsum_ident : ∑ i ∈ Λ, (S₁ - |u i|) ^ 2 = ((Λ.card : ℝ) - 2) * S₁ ^ 2 + vecL2NormSq u := by
      have hsub : ∀ i ∈ Λ, (S₁ - |u i|) ^ 2 = S₁ ^ 2 - 2 * S₁ * |u i| + (u i) ^ 2 :=
        fun i _ ↦ by nlinarith [sq_abs (u i)]
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← vecL1NormOn_def Λ u,
        ← vecL2NormSq_vecRestrict, vecRestrict_eq_self_of_support_subset hu]; ring
    have hsum_le : ∑ i ∈ Λ, (S₁ - |u i|) ^ 2 ≤ ((Λ.card : ℝ) - 1) ^ 2 * vecL2NormSq u := by
      rw [hsum_ident]
      have hmul := mul_le_mul_of_nonneg_left
        (sq_vecL1NormOn_le_card_mul_vecL2NormSq Λ u) (show 0 ≤ (Λ.card : ℝ) - 2 by linarith)
      dsimp only [S₁] at *; nlinarith
    have hnorm_sq : vecL2NormSq (vecRestrict Λ d) ≤
        (((Λ.card : ℝ) - 1) * A.mutualCoherence * vecL2Norm u) ^ 2 := by
      rw [vecL2NormSq_vecRestrict]
      refine (Finset.sum_le_sum hd_sq).trans ?_
      rw [← Finset.mul_sum, mul_pow, mul_pow, sq_vecL2Norm]
      exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by ring)
    have hrhs_nonneg : 0 ≤ ((Λ.card : ℝ) - 1) * A.mutualCoherence * vecL2Norm u :=
      mul_nonneg (mul_nonneg (by linarith) hμ) (vecL2Norm_nonneg u)
    rw [vecL2Norm_def, ← Real.sqrt_sq hrhs_nonneg]; exact Real.sqrt_le_sqrt hnorm_sq

/-- Restricted Gram lower bound for unit-column matrices: for any `u` vanishing outside `Λ`,
`(1 - ((Λ.card : ℝ) - 1) * A.mutualCoherence) * vecL2Norm u ≤
vecL2Norm (vecRestrict Λ ((Aᵀ * A) *ᵥ u))`. -/
theorem vecL2Norm_vecRestrict_gram_ge_of_unitCol {A : Matrix m n ℝ}
    (hunit : ∀ j : n, ∑ i : m, (A i j) ^ 2 = 1) {Λ : Finset n} {u : n → ℝ}
    (hu : ∀ j, j ∉ Λ → u j = 0) :
    (1 - ((Λ.card : ℝ) - 1) * A.mutualCoherence) * vecL2Norm u ≤
      vecL2Norm (vecRestrict Λ ((Aᵀ * A) *ᵥ u)) := by
  have hsplit : u = vecRestrict Λ ((Aᵀ * A) *ᵥ u) - vecRestrict Λ (((Aᵀ * A) *ᵥ u) - u) := by
    rw [← vecRestrict_sub, sub_sub_cancel, vecRestrict_eq_self_of_support_subset hu]
  have htri : vecL2Norm u ≤ vecL2Norm (vecRestrict Λ ((Aᵀ * A) *ᵥ u)) +
      vecL2Norm (vecRestrict Λ (((Aᵀ * A) *ᵥ u) - u)) := by
    conv_lhs => rw [hsplit]
    exact vecL2Norm_sub_le _ _
  linarith [vecL2Norm_vecRestrict_gram_sub_le_of_unitCol hunit hu]

/-- Weakened restricted Gram lower bound `(1 - |Λ| μ(A)) ‖u‖₂ ≤ ‖((Aᵀ A) u)_Λ‖₂` for unit-column
matrices and `u` vanishing outside `Λ`. -/
theorem vecL2Norm_vecRestrict_gram_ge_of_unitCol_card {A : Matrix m n ℝ}
    (hunit : ∀ j : n, ∑ i : m, (A i j) ^ 2 = 1) {Λ : Finset n} {u : n → ℝ}
    (hu : ∀ j, j ∉ Λ → u j = 0) :
    (1 - (Λ.card : ℝ) * A.mutualCoherence) * vecL2Norm u ≤
      vecL2Norm (vecRestrict Λ ((Aᵀ * A) *ᵥ u)) :=
  (mul_le_mul_of_nonneg_right (by linarith [mutualCoherence_nonneg A])
    (vecL2Norm_nonneg u)).trans (vecL2Norm_vecRestrict_gram_ge_of_unitCol hunit hu)

/-- Disjoint-support cross-Gram bound for unit-column matrices: if `Disjoint Λ S` and `v` vanishes
outside `S`, then `vecL2Norm (vecRestrict Λ ((Aᵀ * A) *ᵥ v)) ≤
Real.sqrt ((Λ.card : ℝ) * (S.card : ℝ)) * A.mutualCoherence * vecL2Norm v`. -/
theorem vecL2Norm_vecRestrict_gram_le_of_disjoint_of_unitCol {A : Matrix m n ℝ}
    (hunit : ∀ j : n, ∑ i : m, (A i j) ^ 2 = 1) {Λ S : Finset n} (hdisj : Disjoint Λ S)
    {v : n → ℝ} (hv : ∀ j, j ∉ S → v j = 0) :
    vecL2Norm (vecRestrict Λ ((Aᵀ * A) *ᵥ v)) ≤
      Real.sqrt ((Λ.card : ℝ) * (S.card : ℝ)) * A.mutualCoherence * vecL2Norm v :=
  vecL2Norm_vecRestrict_mulVec_le_sqrt_card_mul (Aᵀ * A) Λ S (mutualCoherence_nonneg A)
    (fun _ hi _ hj ↦ abs_transpose_mul_self_apply_le_mutualCoherence hunit
      fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj)) hv

/-- Since a support-restricted least-squares solution `z` vanishes on `Λᶜ`, the inactive-set
residual `vecRestrict Λᶜ (z - x_star)` has norm `vecL2Norm (vecRestrict Λᶜ x_star)`. -/
theorem IsSupportLeastSquares.vecL2Norm_vecRestrict_compl_sub {A : Matrix m n ℝ} {y : m → ℝ}
    {Λ : Finset n} {z : n → ℝ} (hz : IsSupportLeastSquares A y Λ z) (x_star : n → ℝ) :
    vecL2Norm (vecRestrict Λᶜ (z - x_star)) = vecL2Norm (vecRestrict Λᶜ x_star) := by
  have hneg : vecRestrict Λᶜ (z - x_star) = -vecRestrict Λᶜ x_star := by
    ext j; by_cases hj : j ∈ Λ <;> simp [hj, hz.eq_zero_of_notMem]
  rw [hneg, vecL2Norm_neg]

/-- Sharp dimension-free $K$-sparse support-least-squares error bound for unit-column matrices
under `((Λ.card : ℝ) - 1) * A.mutualCoherence < 1`. -/
theorem IsSupportLeastSquares.vecL2Norm_sub_le_of_unitCol_sub_one {A : Matrix m n ℝ}
    (hunit : ∀ j : n, ∑ i : m, (A i j) ^ 2 = 1) {y : m → ℝ} {x_star z : n → ℝ} {K : ℕ}
    {Λ : Finset n} (hx_sol : A *ᵥ x_star = y) (hx_sp : IsSparseVec K x_star)
    (hz : IsSupportLeastSquares A y Λ z)
    (hcoh : ((Λ.card : ℝ) - 1) * A.mutualCoherence < 1) :
    vecL2Norm (z - x_star) ≤
      Real.sqrt (1 + (Λ.card : ℝ) * (K : ℝ) * A.mutualCoherence ^ 2 /
        (1 - ((Λ.card : ℝ) - 1) * A.mutualCoherence) ^ 2) *
        vecL2Norm (vecRestrict Λᶜ (z - x_star)) := by
  have hden : 0 < 1 - ((Λ.card : ℝ) - 1) * A.mutualCoherence := sub_pos.mpr hcoh
  have hμ := mutualCoherence_nonneg A
  obtain ⟨hz_supp, hz_eq⟩ := isSupportLeastSquares_iff_normal_eq.mp hz
  let u : n → ℝ := z - x_star; let uΛ : n → ℝ := vecRestrict Λ u; let uc : n → ℝ := vecRestrict Λᶜ u
  have huΛ_supp : ∀ j, j ∉ Λ → uΛ j = 0 := fun j hj ↦ by simp [uΛ, hj]
  let S₀ : Finset n := sparseSupport x_star \ Λ
  have hS₀_card : (S₀.card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans
      (isSparseVec_iff_card_sparseSupport_le.mp hx_sp)
  have huc_supp : ∀ j, j ∉ S₀ → uc j = 0 := fun j hj ↦ by
    by_cases hjΛ : j ∈ Λ
    · simp [uc, hjΛ]
    · have hx0 : x_star j = 0 := not_not.mp fun hne ↦
        hj (Finset.mem_sdiff.mpr ⟨mem_sparseSupport_iff.mpr hne, hjΛ⟩)
      simp [uc, u, hjΛ, hz_supp j hjΛ, hx0]
  have hgram_eq : vecRestrict Λ ((Aᵀ * A) *ᵥ uΛ) = -vecRestrict Λ ((Aᵀ * A) *ᵥ uc) := by
    have hzero : vecRestrict Λ ((Aᵀ * A) *ᵥ u) = 0 := by
      ext j; rw [vecRestrict_apply, Pi.zero_apply]; split_ifs with hj
      · dsimp only [u]; rw [mulVec_sub, Pi.sub_apply, hz_eq j hj, ← hx_sol, mulVec_mulVec, sub_self]
      · rfl
    exact eq_neg_of_add_eq_zero_left
      (by rw [← vecRestrict_add, ← mulVec_add, vecRestrict_add_compl Λ u, hzero])
  have hprod_le : (1 - ((Λ.card : ℝ) - 1) * A.mutualCoherence) * vecL2Norm uΛ ≤
      Real.sqrt ((Λ.card : ℝ) * (K : ℝ)) * A.mutualCoherence * vecL2Norm uc := calc
    (1 - ((Λ.card : ℝ) - 1) * A.mutualCoherence) * vecL2Norm uΛ
      ≤ vecL2Norm (vecRestrict Λ ((Aᵀ * A) *ᵥ uΛ)) :=
        vecL2Norm_vecRestrict_gram_ge_of_unitCol hunit huΛ_supp
    _ = vecL2Norm (vecRestrict Λ ((Aᵀ * A) *ᵥ uc)) := by rw [hgram_eq, vecL2Norm_neg]
    _ ≤ Real.sqrt ((Λ.card : ℝ) * (S₀.card : ℝ)) * A.mutualCoherence * vecL2Norm uc :=
        vecL2Norm_vecRestrict_gram_le_of_disjoint_of_unitCol hunit Finset.disjoint_sdiff huc_supp
    _ ≤ Real.sqrt ((Λ.card : ℝ) * (K : ℝ)) * A.mutualCoherence * vecL2Norm uc :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS₀_card (Nat.cast_nonneg _))) hμ)
          (vecL2Norm_nonneg uc)
  set c : ℝ := Real.sqrt ((Λ.card : ℝ) * (K : ℝ)) * A.mutualCoherence /
    (1 - ((Λ.card : ℝ) - 1) * A.mutualCoherence)
  have huΛ_le : vecL2Norm uΛ ≤ c * vecL2Norm uc := by
    dsimp only [c]; rw [div_mul_eq_mul_div, le_div_iff₀ hden, mul_comm]; exact hprod_le
  have huΛ_sq : vecL2NormSq uΛ ≤ ((Λ.card : ℝ) * (K : ℝ) * A.mutualCoherence ^ 2 /
      (1 - ((Λ.card : ℝ) - 1) * A.mutualCoherence) ^ 2) * vecL2NormSq uc := by
    have hsq := pow_le_pow_left₀ (vecL2Norm_nonneg uΛ) huΛ_le 2
    dsimp only [c] at hsq
    rwa [sq_vecL2Norm, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), sq_vecL2Norm] at hsq
  set R : ℝ := Real.sqrt (1 + (Λ.card : ℝ) * (K : ℝ) * A.mutualCoherence ^ 2 /
    (1 - ((Λ.card : ℝ) - 1) * A.mutualCoherence) ^ 2)
  have htot_sq : vecL2NormSq u ≤ (R * vecL2Norm uc) ^ 2 := by
    dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by positivity), sq_vecL2Norm,
      ← vecL2NormSq_vecRestrict_add_compl Λ u]
    change vecL2NormSq uΛ + vecL2NormSq uc ≤ _; linarith
  have hrhs_nn : 0 ≤ R * vecL2Norm uc := mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg uc)
  rw [vecL2Norm_def, ← Real.sqrt_sq hrhs_nn]; exact Real.sqrt_le_sqrt htot_sq

/-- Dimension-free $K$-sparse support-least-squares error bound for unit-column matrices under
`(Λ.card : ℝ) * A.mutualCoherence < 1`. -/
theorem IsSupportLeastSquares.vecL2Norm_sub_le_of_unitCol {A : Matrix m n ℝ}
    (hunit : ∀ j : n, ∑ i : m, (A i j) ^ 2 = 1) {y : m → ℝ} {x_star z : n → ℝ} {K : ℕ}
    {Λ : Finset n} (hx_sol : A *ᵥ x_star = y) (hx_sp : IsSparseVec K x_star)
    (hz : IsSupportLeastSquares A y Λ z) (hcoh : (Λ.card : ℝ) * A.mutualCoherence < 1) :
    vecL2Norm (z - x_star) ≤
      Real.sqrt (1 + (Λ.card : ℝ) * (K : ℝ) * A.mutualCoherence ^ 2 /
        (1 - (Λ.card : ℝ) * A.mutualCoherence) ^ 2) *
        vecL2Norm (vecRestrict Λᶜ (z - x_star)) := by
  have hμ := mutualCoherence_nonneg A
  have hden_pos : 0 < 1 - (Λ.card : ℝ) * A.mutualCoherence := sub_pos.mpr hcoh
  have hsq_le : (1 - (Λ.card : ℝ) * A.mutualCoherence) ^ 2 ≤
      (1 - ((Λ.card : ℝ) - 1) * A.mutualCoherence) ^ 2 :=
    pow_le_pow_left₀ hden_pos.le (by linarith) 2
  have hdiv_le := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ (Λ.card : ℝ) * (K : ℝ) * A.mutualCoherence ^ 2)
    (pow_pos hden_pos 2) hsq_le
  exact (hz.vecL2Norm_sub_le_of_unitCol_sub_one hunit hx_sol hx_sp (by linarith)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (vecL2Norm_nonneg _))

end UnitColSparseErrorBound

section TwoStageHTPSynthesis

variable {m n : Type*} [Fintype m] [Fintype n] [LinearOrder n]

/-- Two-stage hard-thresholding pursuit error bound over `Λ = topMagSupport K z_tilde`: combining
support-restricted least squares on `Λ` with the tight golden-ratio hard-thresholding bound under
`(((topMagSupport K z_tilde).card : ℝ) - 1) * A.mutualCoherence < 1`. -/
theorem IsSupportLeastSquares.vecL2Norm_sub_le_goldenRatio_of_topMagSupport {A : Matrix m n ℝ}
    (hunit : ∀ j : n, ∑ i : m, (A i j) ^ 2 = 1) {y : m → ℝ} {x_star z_tilde z_plus : n → ℝ}
    {K : ℕ} (hx_sol : A *ᵥ x_star = y) (hx_sp : IsSparseVec K x_star)
    (hz : IsSupportLeastSquares A y (topMagSupport K z_tilde) z_plus)
    (hcoh : (((topMagSupport K z_tilde).card : ℝ) - 1) * A.mutualCoherence < 1) :
    vecL2Norm (z_plus - x_star) ≤ Real.goldenRatio *
      Real.sqrt (1 + ((topMagSupport K z_tilde).card : ℝ) * (K : ℝ) * A.mutualCoherence ^ 2 /
        (1 - (((topMagSupport K z_tilde).card : ℝ) - 1) * A.mutualCoherence) ^ 2) *
      vecL2Norm (vecRestrict (sparseSupport x_star ∪ topMagSupport K z_tilde)
        (x_star - z_tilde)) := by
  set Λ := topMagSupport K z_tilde
  have hcompl_eq : vecRestrict Λᶜ (z_plus - x_star) =
      -vecRestrict Λᶜ (x_star - vecHardThreshold K z_tilde) := by
    ext j; by_cases hj : j ∈ Λ <;> simp [hj, Λ, hz.eq_zero_of_notMem]
  have hcompl_le : vecL2Norm (vecRestrict Λᶜ (z_plus - x_star)) ≤
      vecL2Norm (x_star - vecHardThreshold K z_tilde) := by
    rw [hcompl_eq, vecL2Norm_neg]; exact vecL2Norm_vecRestrict_le _ _
  have hht := vecL2Norm_sub_vecHardThreshold_le_goldenRatio_topMagSupport (z := z_tilde) hx_sp
  refine (hz.vecL2Norm_sub_le_of_unitCol_sub_one hunit hx_sol hx_sp hcoh).trans ?_
  exact (mul_le_mul_of_nonneg_left (hcompl_le.trans hht) (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Two-stage hard-thresholding pursuit error bound in terms of `K` under
`((K : ℝ) - 1) * A.mutualCoherence < 1`. -/
theorem IsSupportLeastSquares.vecL2Norm_sub_le_goldenRatio_of_topMagSupport_sq {A : Matrix m n ℝ}
    (hunit : ∀ j : n, ∑ i : m, (A i j) ^ 2 = 1) {y : m → ℝ} {x_star z_tilde z_plus : n → ℝ}
    {K : ℕ} (hx_sol : A *ᵥ x_star = y) (hx_sp : IsSparseVec K x_star)
    (hz : IsSupportLeastSquares A y (topMagSupport K z_tilde) z_plus)
    (hcoh : ((K : ℝ) - 1) * A.mutualCoherence < 1) :
    vecL2Norm (z_plus - x_star) ≤ Real.goldenRatio *
      Real.sqrt (1 + (K : ℝ) ^ 2 * A.mutualCoherence ^ 2 /
        (1 - ((K : ℝ) - 1) * A.mutualCoherence) ^ 2) *
      vecL2Norm (vecRestrict (sparseSupport x_star ∪ topMagSupport K z_tilde)
        (x_star - z_tilde)) := by
  set L := (topMagSupport K z_tilde).card; have hμ := mutualCoherence_nonneg A
  have hLK : (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast card_topMagSupport_le K z_tilde
  have hle_mul : ((L : ℝ) - 1) * A.mutualCoherence ≤ ((K : ℝ) - 1) * A.mutualCoherence :=
    mul_le_mul_of_nonneg_right (by linarith) hμ
  have hfrac_le : (L : ℝ) * (K : ℝ) * A.mutualCoherence ^ 2 /
        (1 - ((L : ℝ) - 1) * A.mutualCoherence) ^ 2 ≤
      (K : ℝ) ^ 2 * A.mutualCoherence ^ 2 / (1 - ((K : ℝ) - 1) * A.mutualCoherence) ^ 2 := by
    rcases eq_or_ne K 0 with rfl | _; · simp
    have hdenK : 0 < 1 - ((K : ℝ) - 1) * A.mutualCoherence := sub_pos.mpr hcoh
    have hnum_le : (L : ℝ) * (K : ℝ) * A.mutualCoherence ^ 2 ≤
        (K : ℝ) ^ 2 * A.mutualCoherence ^ 2 := by
      rw [sq (K : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLK (Nat.cast_nonneg K)) (sq_nonneg _)
    exact (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hdenK 2)
        (pow_le_pow_left₀ hdenK.le (by linarith) 2))
  exact (hz.vecL2Norm_sub_le_goldenRatio_of_topMagSupport hunit hx_sol hx_sp
      (hle_mul.trans_lt hcoh)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) Real.goldenRatio_pos.le)
      (vecL2Norm_nonneg _))

end TwoStageHTPSynthesis

end PaperLib.Matrix
