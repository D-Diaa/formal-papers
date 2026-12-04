module

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.LinearAlgebra.TensorProduct.EinsteinProduct
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Column-Major Unfolding Isomorphisms for Einstein Tensors

This module connects order-`(M + N)` Einstein tensors (`PaperLib.Matrix.EinsteinArray`) to standard
matrices and vectors via the canonical column-major multi-index bijection `Matrix.colMajorEquiv`
and vectorization `Matrix.colMajorVecEquiv` from
`PaperLib.LinearAlgebra.TensorProduct.OuterProduct`:

* **Column-major multi-index recurrences and 1-based indexing**: base and Horner recurrence lemmas
  `PaperLib.Matrix.val_colMajorEquiv_zero` and `PaperLib.Matrix.val_colMajorEquiv_castSucc`,
  together with the 1-based column-major formula `PaperLib.Matrix.EinsteinArray.ivecOneBased` and
  its sum expansions.
* **Linear and algebra unfolding isomorphisms**: `PaperLib.Matrix.EinsteinArray.unfoldLinearEquiv`
  and `PaperLib.Matrix.EinsteinArray.unfoldAlgEquiv`, a column-tensor bridge to
  `Matrix.colMajorVecEquiv`, and full preservation of Einstein multiplication (`*`), conjugate
  transposition (`ᴴ`), scalar action (`•`), identity (`1`), nonsingular inverse (`⁻¹`),
  diagonality, Hermitian symmetry, unitarity, determinant, rank, nonsingularity, eigenpairs,
  eigenvalues, and positive definiteness.
* **Concrete `2 × 2 × 2 × 2` witness**: explicit non-diagonal real Hermitian positive-definite
  tensor `PaperLib.Matrix.EinsteinArray.witnessTensor2x2x2x2` over
  `PaperLib.Matrix.EinsteinArray.shape2x2` with eigenpair `(7, 1)`, determinant `189`,
  nonsingularity, and `rank (Aᴴ * A) = 4`.

## Main declarations

* `PaperLib.Matrix.val_colMajorEquiv_zero`, `PaperLib.Matrix.val_colMajorEquiv_castSucc`.
* `PaperLib.Matrix.EinsteinArray.ivecOneBased`,
  `PaperLib.Matrix.EinsteinArray.ivecOneBased_eq_sum`,
  `PaperLib.Matrix.EinsteinArray.ivecOneBased_eq_sum_Ioi`.
* `PaperLib.Matrix.EinsteinArray.unfoldLinearEquiv`,
  `PaperLib.Matrix.EinsteinArray.unfoldAlgEquiv`,
  `PaperLib.Matrix.EinsteinArray.unfoldLinearEquiv_vecToColTensor_apply`,
  `PaperLib.Matrix.EinsteinArray.colMajorVecEquiv_colTensorToVec`.
* `PaperLib.Matrix.EinsteinArray.unfoldLinearEquiv_mul`,
  `PaperLib.Matrix.EinsteinArray.unfoldAlgEquiv_mul`,
  `PaperLib.Matrix.EinsteinArray.unfoldLinearEquiv_conjTranspose`,
  `PaperLib.Matrix.EinsteinArray.unfoldLinearEquiv_inv`,
  `PaperLib.Matrix.EinsteinArray.unfold_isDiagonal`,
  `PaperLib.Matrix.EinsteinArray.unfold_isHermitian`,
  `PaperLib.Matrix.EinsteinArray.unfold_isUnitary`,
  `PaperLib.Matrix.EinsteinArray.unfold_det`, `PaperLib.Matrix.EinsteinArray.unfold_rank`,
  `PaperLib.Matrix.EinsteinArray.unfold_isNonsingular`,
  `PaperLib.Matrix.EinsteinArray.unfold_isEigenpair_iff`,
  `PaperLib.Matrix.EinsteinArray.unfold_isEigenvalue_iff`,
  `PaperLib.Matrix.EinsteinArray.unfold_posDef`.
* `PaperLib.Matrix.EinsteinArray.witnessTensor2x2x2x2`,
  `PaperLib.Matrix.EinsteinArray.witnessTensor2x2x2x2_not_isDiagonal`,
  `PaperLib.Matrix.EinsteinArray.witnessTensor2x2x2x2_posDef`,
  `PaperLib.Matrix.EinsteinArray.witnessTensor2x2x2x2_det`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section ColMajorRecurrence

/-- Base case `N = 0` of `Matrix.colMajorEquiv`: every empty multi-index maps to `0`. -/
@[grind =]
theorem val_colMajorEquiv_zero (I : Fin 0 → ℕ) (i : (j : Fin 0) → Fin (I j)) :
    (colMajorEquiv I i : ℕ) = 0 := by
  simp

/-- Horner recurrence step for `Matrix.colMajorEquiv` on `Fin (N + 1)`:
`colMajorEquiv(i₀, ..., iₙ) = colMajorEquiv(i₀, ..., i_{N-1}) + iₙ * ∏_{j < N} I_j`. -/
theorem val_colMajorEquiv_castSucc {N : ℕ} (I : Fin (N + 1) → ℕ)
    (i : (j : Fin (N + 1)) → Fin (I j)) :
    (colMajorEquiv I i : ℕ) =
      (colMajorEquiv (fun j : Fin N ↦ I j.castSucc) (fun j ↦ i j.castSucc) : ℕ) +
        (i (Fin.last N) : ℕ) * ∏ j : Fin N, I j.castSucc := by
  rw [val_colMajorEquiv, val_colMajorEquiv, Fin.sum_univ_castSucc]
  rfl

end ColMajorRecurrence

namespace EinsteinArray

/-! ### 1. One-Based Column-Major Linear Indexing -/

section OneBasedIndexing

/-- One-based column-major linear index `ivec(i, I) ∈ {1, ..., ∏ j, I j}` for 1-based
multi-indices `i : Fin (N + 1) → ℕ` satisfying `∀ k, 1 ≤ i k` and `∀ k, i k ≤ I k`. -/
def ivecOneBased {N : ℕ} (I : Fin (N + 1) → ℕ) (i : Fin (N + 1) → ℕ)
    (h1 : ∀ k, 1 ≤ i k) (h2 : ∀ k, i k ≤ I k) : ℕ :=
  (colMajorEquiv I (fun k ↦ ⟨i k - 1, by have := h1 k; have := h2 k; omega⟩) : ℕ) + 1

/-- Definitional unfolding of `PaperLib.Matrix.EinsteinArray.ivecOneBased`. -/
theorem ivecOneBased_def {N : ℕ} (I : Fin (N + 1) → ℕ) (i : Fin (N + 1) → ℕ)
    (h1 : ∀ k, 1 ≤ i k) (h2 : ∀ k, i k ≤ I k) :
    ivecOneBased I i h1 h2 =
      (colMajorEquiv I (fun k ↦ ⟨i k - 1, by have := h1 k; have := h2 k; omega⟩) : ℕ) + 1 := by
  rfl

/-- Exact 1-based column-major sum formula:
`ivec(i, I) = i₀ + ∑ k : Fin N, (i k.succ - 1) * ∏ j : Fin k.succ, I (Fin.castLE _ j)`,
matching $i_1 + \sum_{k=2}^{N+1} (i_k - 1) \prod_{j=1}^{k-1} I_j$. -/
theorem ivecOneBased_eq_sum {N : ℕ} (I : Fin (N + 1) → ℕ) (i : Fin (N + 1) → ℕ)
    (h1 : ∀ k, 1 ≤ i k) (h2 : ∀ k, i k ≤ I k) :
    ivecOneBased I i h1 h2 =
      i 0 + ∑ k : Fin N, (i k.succ - 1) * ∏ j : Fin k.succ, I (Fin.castLE k.succ.is_lt.le j) := by
  rw [ivecOneBased_def, val_colMajorEquiv, Fin.sum_univ_succ]
  have h0 : (∏ j : Fin ((0 : Fin (N + 1)) : ℕ),
      I (Fin.castLE (0 : Fin (N + 1)).is_lt.le j)) = 1 :=
    Finset.prod_eq_one fun j _ ↦
      (Nat.not_lt_zero (j : ℕ) (j.isLt.trans_eq (Fin.val_zero (N + 1)))).elim
  rw [h0, mul_one, add_right_comm]
  dsimp only
  rw [Nat.sub_add_cancel (h1 0)]

/-- Equivalent `Finset.Ioi` / `Finset.Iio` form of the 1-based column-major formula:
`ivec(i, I) = i 0 + ∑ k ∈ Finset.Ioi 0, (i k - 1) * ∏ j ∈ Finset.Iio k, I j`. -/
theorem ivecOneBased_eq_sum_Ioi {N : ℕ} (I : Fin (N + 1) → ℕ) (i : Fin (N + 1) → ℕ)
    (h1 : ∀ k, 1 ≤ i k) (h2 : ∀ k, i k ≤ I k) :
    ivecOneBased I i h1 h2 =
      i 0 + ∑ k ∈ Finset.Ioi (0 : Fin (N + 1)), (i k - 1) * ∏ j ∈ Finset.Iio k, I j := by
  rw [ivecOneBased_eq_sum]
  congr 1
  have hIoi : Finset.Ioi (0 : Fin (N + 1)) = Finset.univ.image Fin.succ := by
    ext k
    simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hk
      refine ⟨⟨(k : ℕ) - 1, by omega⟩, Fin.ext ?_⟩
      change (k : ℕ) - 1 + 1 = (k : ℕ)
      have hkpos : 0 < (k : ℕ) := hk
      omega
    · rintro ⟨m, rfl⟩
      exact Fin.succ_pos m
  rw [hIoi, Finset.sum_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg ((i k.succ - 1) * ·) ?_
  rw [← Finset.prod_coe_sort (Finset.Iio k.succ) I]
  refine Fintype.prod_equiv
    { toFun := fun j ↦ ⟨⟨j.1, lt_trans j.isLt k.succ.isLt⟩, Finset.mem_Iio.mpr j.isLt⟩
      invFun := fun j ↦ ⟨j.1.1, Fin.lt_def.mp (Finset.mem_Iio.mp j.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

end OneBasedIndexing

/-! ### 2. Column-Major Unfolding Isomorphisms and Preservation Laws -/

section UnfoldingIsomorphisms

/-- Column-major linear unfolding isomorphism `ϕ` mapping an order-`(M + N)` Einstein tensor
`EinsteinArray I K R` to a matrix of size `(∏ j, I j) × (∏ k, K k)` via
`Matrix.colMajorEquiv`. -/
def unfoldLinearEquiv (R : Type*) [Semiring R] {M N : ℕ} (I : Fin M → ℕ) (K : Fin N → ℕ) :
    EinsteinArray I K R ≃ₗ[R] Matrix (Fin (∏ j, I j)) (Fin (∏ k, K k)) R :=
  Matrix.reindexLinearEquiv R R (colMajorEquiv I) (colMajorEquiv K)

/-- Definitional unfolding of `PaperLib.Matrix.EinsteinArray.unfoldLinearEquiv`. -/
theorem unfoldLinearEquiv_def (R : Type*) [Semiring R] {M N : ℕ}
    (I : Fin M → ℕ) (K : Fin N → ℕ) :
    unfoldLinearEquiv R I K =
      Matrix.reindexLinearEquiv R R (colMajorEquiv I) (colMajorEquiv K) := by
  rfl

@[grind =]
theorem coe_unfoldLinearEquiv (R : Type*) [Semiring R] {M N : ℕ}
    (I : Fin M → ℕ) (K : Fin N → ℕ) :
    ⇑(unfoldLinearEquiv R I K) = Matrix.reindex (colMajorEquiv I) (colMajorEquiv K) := by
  rfl

@[simp, grind =]
theorem unfoldLinearEquiv_apply {R : Type*} [Semiring R] {M N : ℕ}
    (I : Fin M → ℕ) (K : Fin N → ℕ) (A : EinsteinArray I K R)
    (a : Fin (∏ j, I j)) (b : Fin (∏ k, K k)) :
    unfoldLinearEquiv R I K A a b = A ((colMajorEquiv I).symm a) ((colMajorEquiv K).symm b) := by
  rfl

@[grind =]
theorem unfoldLinearEquiv_colMajorEquiv {R : Type*} [Semiring R] {M N : ℕ}
    (I : Fin M → ℕ) (K : Fin N → ℕ) (A : EinsteinArray I K R)
    (i : (j : Fin M) → Fin (I j)) (k : (n : Fin N) → Fin (K n)) :
    unfoldLinearEquiv R I K A (colMajorEquiv I i) (colMajorEquiv K k) = A i k := by
  simp

/-- Square column-major algebra unfolding isomorphism
`ϕ : EinsteinArray I I R ≃ₐ[R] Matrix _ _ R`. -/
def unfoldAlgEquiv (R : Type*) [CommSemiring R] {N : ℕ} (I : Fin N → ℕ) :
    EinsteinArray I I R ≃ₐ[R] Matrix (Fin (∏ j, I j)) (Fin (∏ j, I j)) R :=
  Matrix.reindexAlgEquiv R R (colMajorEquiv I)

/-- Definitional unfolding of `PaperLib.Matrix.EinsteinArray.unfoldAlgEquiv`. -/
theorem unfoldAlgEquiv_def (R : Type*) [CommSemiring R] {N : ℕ} (I : Fin N → ℕ) :
    unfoldAlgEquiv R I = Matrix.reindexAlgEquiv R R (colMajorEquiv I) := by
  rfl

@[grind =]
theorem coe_unfoldAlgEquiv (R : Type*) [CommSemiring R] {N : ℕ} (I : Fin N → ℕ) :
    ⇑(unfoldAlgEquiv R I) = Matrix.reindex (colMajorEquiv I) (colMajorEquiv I) := by
  rfl

@[simp, grind =]
theorem unfoldAlgEquiv_apply {R : Type*} [CommSemiring R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinArray I I R) (a b : Fin (∏ j, I j)) :
    unfoldAlgEquiv R I A a b = A ((colMajorEquiv I).symm a) ((colMajorEquiv I).symm b) := by
  rfl

@[grind =]
theorem unfoldAlgEquiv_colMajorEquiv {R : Type*} [CommSemiring R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinArray I I R) (i k : (j : Fin N) → Fin (I j)) :
    unfoldAlgEquiv R I A (colMajorEquiv I i) (colMajorEquiv I k) = A i k := by
  simp

/-- Entrywise bridge identifying column-tensor unfolding `unfoldLinearEquiv` of
`vecToColTensor x` with `Matrix.colMajorVecEquiv R I x`. -/
theorem unfoldLinearEquiv_vecToColTensor_apply {R : Type*} [Semiring R] {N : ℕ}
    (I : Fin N → ℕ) (x : EinsteinVec N I R) (a : Fin (∏ j, I j))
    (b : Fin (∏ _ : Fin 1, 1)) :
    unfoldLinearEquiv R I (fun _ : Fin 1 ↦ 1) (vecToColTensor x) a b =
      Matrix.colMajorVecEquiv R I x a := by
  rw [unfoldLinearEquiv_apply, vecToColTensor_apply, Matrix.colMajorVecEquiv_apply]

/-- Unfolding a column tensor `vecToColTensor x` agrees columnwise with
`Matrix.colMajorVecEquiv R I x`. -/
theorem unfoldLinearEquiv_vecToColTensor {R : Type*} [Semiring R] {N : ℕ}
    (I : Fin N → ℕ) (x : EinsteinVec N I R) (b : Fin (∏ _ : Fin 1, 1)) :
    (fun a ↦ unfoldLinearEquiv R I (fun _ : Fin 1 ↦ 1) (vecToColTensor x) a b) =
      Matrix.colMajorVecEquiv R I x :=
  funext fun a ↦ unfoldLinearEquiv_vecToColTensor_apply I x a b

/-- Column-major vectorization of `colTensorToVec X` agrees entrywise with unfolding `X` at any
singleton column index. -/
theorem colMajorVecEquiv_colTensorToVec {R : Type*} [Semiring R] {N : ℕ}
    (I : Fin N → ℕ) (X : EinsteinArray I (fun _ : Fin 1 ↦ 1) R)
    (a : Fin (∏ j, I j)) (b : Fin (∏ _ : Fin 1, 1)) :
    Matrix.colMajorVecEquiv R I (colTensorToVec X) a =
      unfoldLinearEquiv R I (fun _ : Fin 1 ↦ 1) X a b := by
  rw [Matrix.colMajorVecEquiv_apply, colTensorToVec_apply, unfoldLinearEquiv_apply]
  congr 1
  exact Subsingleton.elim _ _

/-- `unfoldLinearEquiv` preserves the Einstein product. -/
theorem unfoldLinearEquiv_mul {R : Type*} [Semiring R] {M N L : ℕ}
    (I : Fin M → ℕ) (K : Fin N → ℕ) (J : Fin L → ℕ)
    (A : EinsteinArray I K R) (B : EinsteinArray K J R) :
    unfoldLinearEquiv R I J (A * B) = unfoldLinearEquiv R I K A * unfoldLinearEquiv R K J B :=
  (Matrix.reindexLinearEquiv_mul R R
    (colMajorEquiv I) (colMajorEquiv K) (colMajorEquiv J) A B).symm

/-- `unfoldAlgEquiv` preserves the square Einstein product. -/
theorem unfoldAlgEquiv_mul {R : Type*} [CommSemiring R] {N : ℕ} (I : Fin N → ℕ)
    (A B : EinsteinArray I I R) :
    unfoldAlgEquiv R I (A * B) = unfoldAlgEquiv R I A * unfoldAlgEquiv R I B :=
  map_mul (unfoldAlgEquiv R I) A B

/-- `unfoldLinearEquiv` commutes with conjugate transposition. -/
theorem unfoldLinearEquiv_conjTranspose {R : Type*} [Semiring R] [StarRing R] {M N : ℕ}
    (I : Fin M → ℕ) (K : Fin N → ℕ) (A : EinsteinArray I K R) :
    unfoldLinearEquiv R K I (Aᴴ) = (unfoldLinearEquiv R I K A)ᴴ := by
  ext a b
  simp

/-- `unfoldAlgEquiv` commutes with conjugate transposition. -/
theorem unfoldAlgEquiv_conjTranspose {R : Type*} [CommSemiring R] [StarRing R] {N : ℕ}
    (I : Fin N → ℕ) (A : EinsteinArray I I R) :
    unfoldAlgEquiv R I (Aᴴ) = (unfoldAlgEquiv R I A)ᴴ := by
  ext a b
  simp

/-- `unfoldLinearEquiv` preserves scalar multiplication. -/
theorem unfoldLinearEquiv_smul {R : Type*} [Semiring R] {M N : ℕ}
    (I : Fin M → ℕ) (K : Fin N → ℕ) (c : R) (A : EinsteinArray I K R) :
    unfoldLinearEquiv R I K (c • A) = c • unfoldLinearEquiv R I K A :=
  map_smul (unfoldLinearEquiv R I K) c A

/-- `unfoldAlgEquiv` preserves scalar multiplication. -/
theorem unfoldAlgEquiv_smul {R : Type*} [CommSemiring R] {N : ℕ} (I : Fin N → ℕ)
    (c : R) (A : EinsteinArray I I R) :
    unfoldAlgEquiv R I (c • A) = c • unfoldAlgEquiv R I A :=
  map_smul (unfoldAlgEquiv R I) c A

/-- `unfoldLinearEquiv` maps the identity Einstein tensor to the identity matrix. -/
theorem unfoldLinearEquiv_one {R : Type*} [Semiring R] {N : ℕ} (I : Fin N → ℕ) :
    unfoldLinearEquiv R I I (1 : EinsteinArray I I R) = 1 :=
  Matrix.reindexLinearEquiv_one R R (colMajorEquiv I)

/-- `unfoldAlgEquiv` maps the identity Einstein tensor to the identity matrix. -/
theorem unfoldAlgEquiv_one {R : Type*} [CommSemiring R] {N : ℕ} (I : Fin N → ℕ) :
    unfoldAlgEquiv R I (1 : EinsteinArray I I R) = 1 :=
  map_one (unfoldAlgEquiv R I)

/-- `unfoldLinearEquiv` commutes with nonsingular matrix inverse. -/
theorem unfoldLinearEquiv_inv {R : Type*} [CommRing R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinArray I I R) :
    unfoldLinearEquiv R I I (A⁻¹) = (unfoldLinearEquiv R I I A)⁻¹ := by
  rw [coe_unfoldLinearEquiv, Matrix.inv_reindex]

/-- `unfoldAlgEquiv` commutes with nonsingular matrix inverse. -/
theorem unfoldAlgEquiv_inv {R : Type*} [CommRing R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinArray I I R) :
    unfoldAlgEquiv R I (A⁻¹) = (unfoldAlgEquiv R I A)⁻¹ := by
  rw [coe_unfoldAlgEquiv, Matrix.inv_reindex]

/-- Reindexing a square even-order tensor along `Matrix.colMajorEquiv` preserves diagonality. -/
theorem unfold_isDiagonal {R : Type*} [Zero R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinArray I I R) :
    (Matrix.reindex (colMajorEquiv I) (colMajorEquiv I) A).IsDiag ↔ A.IsDiagonal := by
  rw [isDiagonal_sq_iff_isDiag]
  refine ⟨fun h i j hij ↦ ?_, fun h a b hab ↦ ?_⟩
  · have hij' : colMajorEquiv I i ≠ colMajorEquiv I j := (colMajorEquiv I).injective.ne hij
    simpa using h hij'
  · exact h ((colMajorEquiv I).symm.injective.ne hab)

/-- `unfoldAlgEquiv` preserves and reflects diagonality. -/
theorem unfoldAlgEquiv_isDiagonal {R : Type*} [CommSemiring R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinArray I I R) :
    (unfoldAlgEquiv R I A).IsDiag ↔ A.IsDiagonal :=
  unfold_isDiagonal I A

/-- `unfoldAlgEquiv` preserves and reflects Hermitian symmetry. -/
theorem unfold_isHermitian {R : Type*} [CommSemiring R] [StarRing R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinArray I I R) :
    (unfoldAlgEquiv R I A).IsHermitian ↔ A.IsHermitian :=
  Matrix.isHermitian_reindex_iff (colMajorEquiv I)

/-- `unfoldAlgEquiv` preserves and reflects unitarity. -/
theorem unfold_isUnitary {R : Type*} [CommRing R] [StarRing R] {N : ℕ} (I : Fin N → ℕ)
    (U : EinsteinArray I I R) :
    IsUnitary (unfoldAlgEquiv R I U) ↔ IsUnitary U := by
  rw [isUnitary_iff, isUnitary_iff, ← unfoldAlgEquiv_conjTranspose, ← unfoldAlgEquiv_mul,
    ← unfoldAlgEquiv_one]
  exact (unfoldAlgEquiv R I).injective.eq_iff

/-- `unfoldAlgEquiv` preserves determinants. -/
theorem unfold_det {R : Type*} [CommRing R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinArray I I R) :
    (unfoldAlgEquiv R I A).det = A.det :=
  Matrix.det_reindexAlgEquiv R R (colMajorEquiv I) A

/-- `unfoldLinearEquiv` preserves matrix rank. -/
theorem unfold_rank {R : Type*} [Field R] {M N : ℕ}
    (I : Fin M → ℕ) (K : Fin N → ℕ) (A : EinsteinArray I K R) :
    (unfoldLinearEquiv R I K A).rank = A.rank := by
  rw [coe_unfoldLinearEquiv]
  exact Matrix.rank_reindex (colMajorEquiv I) (colMajorEquiv K) A

/-- `unfoldLinearEquiv` preserves and reflects nonsingularity. -/
theorem unfold_isNonsingular {R : Type*} [Field R] {M N : ℕ}
    (I : Fin M → ℕ) (K : Fin N → ℕ) (A : EinsteinArray I K R) :
    (unfoldLinearEquiv R I K A).rank = min (∏ j, I j) (∏ k, K k) ↔ A.IsNonsingular := by
  rw [unfold_rank, isNonsingular_iff]

/-- `unfoldAlgEquiv` preserves and reflects eigenpairs. -/
theorem unfold_isEigenpair_iff {R : Type*} [CommRing R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinArray I I R) (μ : R) (x : EinsteinVec N I R) :
    IsEigenpair (unfoldAlgEquiv R I A) μ (x ∘ (colMajorEquiv I).symm) ↔ IsEigenpair A μ x := by
  simp only [isEigenpair_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro hne hx
      apply hne
      funext a
      simp [hx]
    · intro hx hne
      apply hx
      funext i
      simpa using congrFun hne (colMajorEquiv I i)
  · constructor
    · intro hmul
      funext i
      have hi := congrFun hmul (colMajorEquiv I i)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        unfoldAlgEquiv_apply, Function.comp_apply, Equiv.symm_apply_apply] at hi ⊢
      rw [(colMajorEquiv I).symm.sum_comp (fun k ↦ A i k * x k)] at hi
      exact hi
    · intro hmul
      funext a
      have ha := congrFun hmul ((colMajorEquiv I).symm a)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        unfoldAlgEquiv_apply, Function.comp_apply] at ha ⊢
      rw [← (colMajorEquiv I).symm.sum_comp
        (fun k ↦ A ((colMajorEquiv I).symm a) k * x k)] at ha
      exact ha

/-- `unfoldAlgEquiv` preserves and reflects eigenvalues. -/
theorem unfold_isEigenvalue_iff {R : Type*} [CommRing R] {N : ℕ} (I : Fin N → ℕ)
    (A : EinsteinArray I I R) (μ : R) :
    IsEigenvalue (unfoldAlgEquiv R I A) μ ↔ IsEigenvalue A μ := by
  rw [isEigenvalue_def, isEigenvalue_def]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ colMajorEquiv I, (unfold_isEigenpair_iff I A μ (y ∘ colMajorEquiv I)).mp ?_⟩
    simpa [Function.comp_assoc] using hy
  · rintro ⟨x, hx⟩
    exact ⟨x ∘ (colMajorEquiv I).symm, (unfold_isEigenpair_iff I A μ x).mpr hx⟩

/-- Reindexing along `Matrix.colMajorEquiv` preserves and reflects positive definiteness. -/
theorem unfold_posDef {R : Type*} [Ring R] [PartialOrder R] [StarRing R] {N : ℕ}
    (I : Fin N → ℕ) (A : EinsteinArray I I R) :
    (Matrix.reindex (colMajorEquiv I) (colMajorEquiv I) A).PosDef ↔ A.PosDef :=
  ⟨fun h ↦ by simpa using h.submatrix (colMajorEquiv I).injective,
    fun h ↦ h.submatrix (colMajorEquiv I).symm.injective⟩

/-- `unfoldAlgEquiv` preserves and reflects positive definiteness. -/
theorem unfoldAlgEquiv_posDef {R : Type*} [CommRing R] [PartialOrder R] [StarRing R] {N : ℕ}
    (I : Fin N → ℕ) (A : EinsteinArray I I R) :
    (unfoldAlgEquiv R I A).PosDef ↔ A.PosDef :=
  unfold_posDef I A

end UnfoldingIsomorphisms

/-! ### 3. Concrete `2 × 2 × 2 × 2` Hermitian Positive-Definite Witness -/

section Witness

/-- Explicit `2 × 2 × 2 × 2` real Hermitian positive-definite non-diagonal Einstein tensor
`A = 3 • 1 + u ⊗ u` where `u` is the all-ones `2 × 2` vector. -/
def witnessTensor2x2x2x2 : EinsteinArray shape2x2 shape2x2 ℝ :=
  (3 : ℝ) • (1 : EinsteinArray shape2x2 shape2x2 ℝ) +
    Matrix.of fun (_ _ : (j : Fin 2) → Fin (shape2x2 j)) ↦ (1 : ℝ)

/-- Definitional unfolding of `PaperLib.Matrix.EinsteinArray.witnessTensor2x2x2x2`. -/
theorem witnessTensor2x2x2x2_def :
    witnessTensor2x2x2x2 =
      (3 : ℝ) • (1 : EinsteinArray shape2x2 shape2x2 ℝ) +
        Matrix.of fun (_ _ : (j : Fin 2) → Fin (shape2x2 j)) ↦ (1 : ℝ) := by
  rfl

/-- `witnessTensor2x2x2x2` is not diagonal. -/
theorem witnessTensor2x2x2x2_not_isDiagonal : ¬ witnessTensor2x2x2x2.IsDiagonal := by
  intro hdiag
  rw [isDiagonal_iff] at hdiag
  let i0 : (j : Fin 2) → Fin (shape2x2 j) := fun _ ↦ 0
  let i1 : (j : Fin 2) → Fin (shape2x2 j) := fun _ ↦ 1
  have h01 : witnessTensor2x2x2x2 i0 i1 = 0 := hdiag i0 i1 ⟨0, by decide⟩
  have hne : i0 ≠ i1 := fun h ↦ Fin.zero_ne_one (congrFun h 0)
  simp [witnessTensor2x2x2x2_def, Matrix.one_apply_ne hne] at h01

/-- `witnessTensor2x2x2x2` is Hermitian. -/
theorem witnessTensor2x2x2x2_isHermitian : witnessTensor2x2x2x2.IsHermitian := by
  rw [isHermitian_iff_entry]
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [witnessTensor2x2x2x2_def, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]

/-- `witnessTensor2x2x2x2` is positive definite. -/
theorem witnessTensor2x2x2x2_posDef : witnessTensor2x2x2x2.PosDef := by
  rw [posDef_iff_entry]
  refine ⟨witnessTensor2x2x2x2_isHermitian, fun x hx ↦ ?_⟩
  have hsum : star x ⬝ᵥ (witnessTensor2x2x2x2 *ᵥ x) =
      3 * (∑ i, x i * x i) + (∑ i, x i) * (∑ j, x j) := by
    simp only [witnessTensor2x2x2x2_def, dotProduct, Matrix.mulVec, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, star_trivial,
      add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [mul_comm, mul_assoc]
      · intro j _ hij
        simp [hij.symm]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  rw [hsum]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hpos1 : 0 < ∑ i, x i * x i :=
    Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hnonneg2 : 0 ≤ (∑ i, x i) * (∑ j, x j) := mul_self_nonneg (∑ i, x i)
  linarith

/-- `(7, fun _ ↦ 1)` is an eigenpair of `witnessTensor2x2x2x2`. -/
theorem witnessTensor2x2x2x2_isEigenpair :
    IsEigenpair witnessTensor2x2x2x2 (7 : ℝ) (fun _ ↦ 1) := by
  rw [isEigenpair_iff]
  refine ⟨fun h ↦ by have := congrFun h (fun _ ↦ 0); norm_num at this, ?_⟩
  ext i
  rw [witnessTensor2x2x2x2_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Matrix.mulVec, Matrix.of_apply,
    dotProduct]
  have hcard : (Finset.univ : Finset ((j : Fin 2) → Fin (shape2x2 j))).card = 4 := by
    simp
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  ring

/-- The determinant of `witnessTensor2x2x2x2` equals `189`. -/
theorem witnessTensor2x2x2x2_det : witnessTensor2x2x2x2.det = 189 := by
  rw [← unfold_det]
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ if i = j then 4 else 1
  have hmat : unfoldAlgEquiv ℝ shape2x2 witnessTensor2x2x2x2 =
      (M.map (Int.castRingHom ℝ) :
        Matrix (Fin (∏ j, shape2x2 j)) (Fin (∏ j, shape2x2 j)) ℝ) := by
    ext a b
    simp only [unfoldAlgEquiv_apply, witnessTensor2x2x2x2_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
      (colMajorEquiv shape2x2).symm.injective.eq_iff]
    change (3 * (if a = b then (1 : ℝ) else 0) + 1 : ℝ) =
      ((if (a : Fin 4) = (b : Fin 4) then (4 : ℤ) else 1 : ℤ) : ℝ)
    by_cases hab : a = b
    · subst hab
      norm_num
    · simp [hab]
  have hdetZ : M.det = 189 := by decide
  have hdetR : (M.map (Int.castRingHom ℝ) :
      Matrix (Fin (∏ j, shape2x2 j)) (Fin (∏ j, shape2x2 j)) ℝ).det = (189 : ℝ) := by
    change (RingHom.mapMatrix (Int.castRingHom ℝ) M).det = (189 : ℝ)
    rw [← RingHom.map_det, hdetZ]
    norm_num
  exact (congrArg Matrix.det hmat).trans hdetR

/-- `witnessTensor2x2x2x2` is nonsingular. -/
theorem witnessTensor2x2x2x2_isNonsingular : witnessTensor2x2x2x2.IsNonsingular :=
  (isNonsingular_sq_iff_det_ne_zero _).mpr (by rw [witnessTensor2x2x2x2_det]; norm_num)

/-- `(witnessTensor2x2x2x2ᴴ * witnessTensor2x2x2x2).rank = 4`. -/
theorem witnessTensor2x2x2x2_rank :
    (witnessTensor2x2x2x2ᴴ * witnessTensor2x2x2x2).rank = 4 := by
  rw [rank_conjTranspose_mul_self, (isNonsingular_iff _).mp witnessTensor2x2x2x2_isNonsingular]
  simp

end Witness

end EinsteinArray

end PaperLib.Matrix
