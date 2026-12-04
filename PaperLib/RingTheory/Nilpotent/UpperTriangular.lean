module

public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Strictly Block-Triangular Matrices, Nilpotency Bounds, and Triangular Invertibility

This module develops the ring-theoretic nilpotency and invertibility theory of strictly
block-triangular and upper-triangular square matrices over arbitrary (not necessarily commutative)
semirings and rings.

Given a square matrix `M : Matrix n n R` and a block-ranking map `b : n → α` into a preordered
type `α`, `Matrix.IsStrictlyBlockTriangular M b` states that `M i j = 0` whenever `¬ (b i < b j)`,
so every nonzero entry strictly increases the block index. Specializing to `b = id` gives
`Matrix.IsStrictlyUpperTriangular M`, connected over linear orders to
`Matrix.IsUpperUnitriangular` (`TauCeti.LinearAlgebra.Matrix.Triangular`) via `M - 1`. On `Fin N`,
the standard superdiagonal Jordan shift matrix `Matrix.jordanShift R N` provides the canonical
extremal example.

## Main declarations

* `Matrix.IsStrictlyBlockTriangular`, `Matrix.isStrictlyBlockTriangular_def`,
  `Matrix.isStrictlyBlockTriangular_iff`, `Matrix.IsStrictlyBlockTriangular.blockTriangular`,
  `Matrix.IsStrictlyBlockTriangular.mul_left`, `Matrix.IsStrictlyBlockTriangular.mul_right`,
  `Matrix.IsStrictlyBlockTriangular.transpose`,
  `Matrix.isStrictlyBlockTriangular_transpose_iff`: strictly block-triangular matrices and their
  two-sided ideal closure inside block-triangular matrices, scalar closure, submatrix/reindex
  compatibility, and transpose/order-dual symmetry.
* `Matrix.IsStrictlyUpperTriangular`, `Matrix.isStrictlyUpperTriangular_def`,
  `Matrix.isStrictlyUpperTriangular_iff`, `Matrix.isStrictlyUpperTriangular_iff_le`,
  `Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag`,
  `Matrix.isStrictlyUpperTriangular_sub_one_iff_isUpperUnitriangular`,
  `Matrix.exists_isStrictlyUpperTriangular_fin_two_int`,
  `Matrix.exists_not_isStrictlyUpperTriangular_fin_two_int`: strictly upper-triangular matrices,
  their bridge `(M - 1).IsStrictlyUpperTriangular ↔ M.IsUpperUnitriangular`, and concrete
  nontrivial positive and negative witnesses on `Matrix (Fin 2) (Fin 2) ℤ`.
* `Matrix.jordanShift`, `Matrix.jordanShift_def`, `Matrix.jordanShift_apply`,
  `Matrix.isStrictlyUpperTriangular_jordanShift`, `Matrix.jordanShift_pow_apply`,
  `Matrix.nilpotencyClass_jordanShift`: the `N × N` superdiagonal Jordan shift matrix, its exact
  `k`-th power formula, and sharpness `nilpotencyClass (Matrix.jordanShift R N) = N` over any
  nontrivial semiring for `0 < N`.
* `Matrix.IsStrictlyBlockTriangular.exists_lt_of_mul_apply_ne_zero`,
  `Matrix.IsStrictlyBlockTriangular.exists_strictChain_of_pow_apply_ne_zero`,
  `Matrix.IsStrictlyBlockTriangular.pow_card_eq_zero`,
  `Matrix.IsStrictlyBlockTriangular.isNilpotent`,
  `Matrix.IsStrictlyBlockTriangular.nilpotencyClass_le_card`,
  `Matrix.IsStrictlyUpperTriangular.pow_card_eq_zero`,
  `Matrix.IsStrictlyUpperTriangular.isNilpotent`,
  `Matrix.IsStrictlyUpperTriangular.nilpotencyClass_le_card`: strict chain propagation for nonzero
  entries of powers and the sharp cardinality bound `M ^ Fintype.card n = 0` over any semiring and
  any preorder.
* `Matrix.BlockTriangular.isNilpotent_iff_forall_diag` (building on
  `Matrix.pow_apply_diag_of_isUpperTriangular` from `TauCeti.LinearAlgebra.Matrix.Triangular`):
  over any (possibly noncommutative) semiring, an upper-triangular matrix `M` is nilpotent if and
  only if each diagonal entry `M i i` is nilpotent.
* `Matrix.BlockTriangular.isNilpotent_sub_one_of_diag`,
  `Matrix.BlockTriangular.isUnit_of_isNilpotent_diag_sub_one`,
  `Matrix.IsUpperUnitriangular.isUnit`,
  `Matrix.BlockTriangular.exists_blockTriangular_inv_iff_forall_diag`,
  `Matrix.BlockTriangular.isUnit_of_forall_isUnit_diag`,
  `Matrix.BlockTriangular.isUnit_iff_forall_isUnit_diag`: unipotent invertibility, two-sided
  upper-triangular inverse characterization over arbitrary rings, and the full diagonal unit
  criterion over commutative rings.
-/

@[expose] public section

open Finset Function OrderDual

namespace Matrix

/-! ### Strictly block-triangular and strictly upper-triangular matrices -/

section StrictlyBlockTriangular

variable {m n α R S : Type*}

section Preorder

variable [Preorder α]

section Zero

variable [Zero R] {M N : Matrix n n R} {b : n → α}

/-- A square matrix `M` is strictly block-triangular with respect to a block-ranking map
`b : n → α` if `M i j = 0` whenever `¬ (b i < b j)`, equivalently every nonzero entry `M i j ≠ 0`
satisfies `b i < b j`. -/
def IsStrictlyBlockTriangular (M : Matrix n n R) (b : n → α) : Prop :=
  ∀ ⦃i j : n⦄, ¬ (b i < b j) → M i j = 0

/-- Definitional unfolding of `Matrix.IsStrictlyBlockTriangular`. -/
theorem isStrictlyBlockTriangular_def (M : Matrix n n R) (b : n → α) :
    M.IsStrictlyBlockTriangular b = ∀ ⦃i j : n⦄, ¬ (b i < b j) → M i j = 0 :=
  rfl

/-- Characterization of `Matrix.IsStrictlyBlockTriangular M b`: `M i j = 0` whenever
`¬ (b i < b j)`. -/
@[grind =]
theorem isStrictlyBlockTriangular_iff :
    M.IsStrictlyBlockTriangular b ↔ ∀ ⦃i j : n⦄, ¬ (b i < b j) → M i j = 0 :=
  Iff.rfl

/-- Every nonzero entry of a strictly block-triangular matrix strictly increases the block rank. -/
theorem IsStrictlyBlockTriangular.lt_of_ne_zero (hM : M.IsStrictlyBlockTriangular b) {i j : n}
    (hne : M i j ≠ 0) : b i < b j := by
  by_contra hlt
  exact hne (hM hlt)

/-- Every diagonal entry of a strictly block-triangular matrix vanishes. -/
theorem IsStrictlyBlockTriangular.diag_eq_zero (hM : M.IsStrictlyBlockTriangular b) (i : n) :
    M i i = 0 :=
  hM (lt_irrefl (b i))

/-- A strictly block-triangular matrix is block-triangular (`M i j = 0` when `b j < b i`). -/
theorem IsStrictlyBlockTriangular.blockTriangular (hM : M.IsStrictlyBlockTriangular b) :
    M.BlockTriangular b :=
  fun _ _ hji ↦ hM (asymm hji)

/-- The zero matrix is strictly block-triangular for any ranking map `b`. -/
theorem isStrictlyBlockTriangular_zero (b : n → α) :
    (0 : Matrix n n R).IsStrictlyBlockTriangular b :=
  fun _ _ _ ↦ rfl

/-- Pulling back rows and columns along `f : m → n` preserves strict block triangularity. -/
protected theorem IsStrictlyBlockTriangular.submatrix {f : m → n}
    (hM : M.IsStrictlyBlockTriangular b) :
    (M.submatrix f f).IsStrictlyBlockTriangular (b ∘ f) :=
  fun _ _ hij ↦ hM hij

/-- Reindexing a matrix by `e : n ≃ m` preserves strict block triangularity along `b ∘ e`. -/
theorem isStrictlyBlockTriangular_reindex_iff {b : m → α} {e : n ≃ m} :
    (reindex e e M).IsStrictlyBlockTriangular b ↔ M.IsStrictlyBlockTriangular (b ∘ e) := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · simpa [reindex_apply] using
      h (i := e i) (j := e j) (by simpa [Function.comp_apply] using hij)
  · simpa [reindex_apply] using
      h (i := e.symm i) (j := e.symm j) (by simpa [Function.comp_apply] using hij)

/-- Transposing a strictly block-triangular matrix gives a strictly block-triangular matrix for
the dual order `toDual ∘ b`. -/
protected theorem IsStrictlyBlockTriangular.transpose (hM : M.IsStrictlyBlockTriangular b) :
    Mᵀ.IsStrictlyBlockTriangular (toDual ∘ b) :=
  fun i j hij ↦ hM (i := j) (j := i) (by simpa [toDual_lt_toDual] using hij)

/-- A transpose matrix is strictly block-triangular for `b` iff the original matrix is strictly
block-triangular for `ofDual ∘ b`. -/
theorem isStrictlyBlockTriangular_transpose_iff {b : n → αᵒᵈ} :
    Mᵀ.IsStrictlyBlockTriangular b ↔ M.IsStrictlyBlockTriangular (ofDual ∘ b) := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · exact h (i := j) (j := i) (by simpa [ofDual_lt_ofDual] using hij)
  · exact h (i := j) (j := i) (by simpa [ofDual_lt_ofDual] using hij)

/-- Entrywise application of a zero-preserving map preserves strict block triangularity. -/
theorem IsStrictlyBlockTriangular.map {F : Type*} [Zero S] [FunLike F R S] [ZeroHomClass F R S]
    (f : F) (hM : M.IsStrictlyBlockTriangular b) : (M.map f).IsStrictlyBlockTriangular b :=
  fun i j hij ↦ by simp [hM hij]

/-- A single-entry matrix `Matrix.single i j c` with `b i < b j` is strictly block-triangular. -/
theorem isStrictlyBlockTriangular_single [DecidableEq n] {i j : n} (hij : b i < b j) (c : R) :
    (single i j c).IsStrictlyBlockTriangular b := by
  intro r s hrs
  apply single_apply_of_ne
  rintro ⟨rfl, rfl⟩
  exact hrs hij

end Zero

/-- Negating a strictly block-triangular matrix preserves strict block triangularity. -/
protected theorem IsStrictlyBlockTriangular.neg [NegZeroClass R] {M : Matrix n n R} {b : n → α}
    (hM : M.IsStrictlyBlockTriangular b) : (-M).IsStrictlyBlockTriangular b :=
  fun i j hij ↦ by rw [Matrix.neg_apply, hM hij, neg_zero]

/-- Adding strictly block-triangular matrices preserves strict block triangularity. -/
protected theorem IsStrictlyBlockTriangular.add [AddZeroClass R] {M N : Matrix n n R} {b : n → α}
    (hM : M.IsStrictlyBlockTriangular b) (hN : N.IsStrictlyBlockTriangular b) :
    (M + N).IsStrictlyBlockTriangular b :=
  fun i j hij ↦ by rw [Matrix.add_apply, hM hij, hN hij, add_zero]

/-- Subtracting strictly block-triangular matrices preserves strict block triangularity. -/
protected theorem IsStrictlyBlockTriangular.sub [SubNegZeroMonoid R] {M N : Matrix n n R}
    {b : n → α} (hM : M.IsStrictlyBlockTriangular b) (hN : N.IsStrictlyBlockTriangular b) :
    (M - N).IsStrictlyBlockTriangular b :=
  fun i j hij ↦ by rw [Matrix.sub_apply, hM hij, hN hij, sub_zero]

/-- Scalar multiplication preserves strict block triangularity. -/
protected theorem IsStrictlyBlockTriangular.smul [Zero R] [SMulZeroClass S R] {M : Matrix n n R}
    {b : n → α} (c : S) (hM : M.IsStrictlyBlockTriangular b) :
    (c • M).IsStrictlyBlockTriangular b :=
  fun i j hij ↦ by rw [Matrix.smul_apply, hM hij, smul_zero]

/-- Strictly block-triangular matrices are closed under multiplication over any preorder. -/
protected theorem IsStrictlyBlockTriangular.mul [Fintype n] [NonUnitalNonAssocSemiring R]
    {M N : Matrix n n R} {b : n → α} (hM : M.IsStrictlyBlockTriangular b)
    (hN : N.IsStrictlyBlockTriangular b) : (M * N).IsStrictlyBlockTriangular b := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hbil : b i < b l
  · have hblj : ¬ (b l < b j) := fun hlj ↦ hij (hbil.trans hlj)
    rw [hN hblj, mul_zero]
  · rw [hM hbil, zero_mul]

end Preorder

section LinearOrder

variable [LinearOrder α]

/-- Over a linear order, a matrix is strictly block-triangular iff it is block-triangular and all
entries in equal-rank blocks vanish (`b i = b j → M i j = 0`). -/
theorem isStrictlyBlockTriangular_iff_blockTriangular_and_eq [Zero R] {M : Matrix n n R}
    {b : n → α} :
    M.IsStrictlyBlockTriangular b ↔
      M.BlockTriangular b ∧ ∀ ⦃i j : n⦄, b i = b j → M i j = 0 := by
  refine ⟨fun hM ↦ ⟨hM.blockTriangular, fun i j hbij ↦ hM (by simp [hbij])⟩,
    fun ⟨hbt, hdiag⟩ i j hij ↦ ?_⟩
  rcases lt_or_eq_of_le (not_lt.mp hij) with hlt | heq
  · exact hbt hlt
  · exact hdiag heq.symm

/-- Left multiplication by a `BlockTriangular` matrix preserves `IsStrictlyBlockTriangular` over a
linearly ordered block-index set. -/
theorem IsStrictlyBlockTriangular.mul_left [Fintype n] [NonUnitalNonAssocSemiring R]
    {A M : Matrix n n R} {b : n → α} (hA : A.BlockTriangular b)
    (hM : M.IsStrictlyBlockTriangular b) : (A * M).IsStrictlyBlockTriangular b := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hli : b l < b i
  · rw [hA hli, zero_mul]
  · have hbil : b i ≤ b l := not_lt.mp hli
    have hblj : ¬ (b l < b j) := fun hlj ↦ hij (lt_of_le_of_lt hbil hlj)
    rw [hM hblj, mul_zero]

/-- Right multiplication by a `BlockTriangular` matrix preserves `IsStrictlyBlockTriangular` over a
linearly ordered block-index set. -/
theorem IsStrictlyBlockTriangular.mul_right [Fintype n] [NonUnitalNonAssocSemiring R]
    {M B : Matrix n n R} {b : n → α} (hM : M.IsStrictlyBlockTriangular b)
    (hB : B.BlockTriangular b) : (M * B).IsStrictlyBlockTriangular b := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hbil : b i < b l
  · have hjl : b j < b l := lt_of_le_of_lt (not_lt.mp hij) hbil
    rw [hB hjl, mul_zero]
  · rw [hM hbil, zero_mul]

end LinearOrder

end StrictlyBlockTriangular

/-! ### Strictly upper-triangular matrices and Jordan shift matrices -/

section StrictlyUpperTriangular

variable {m n R S : Type*}

section Preorder

variable [Preorder n]

/-- A square matrix `M` is strictly upper-triangular if `M i j = 0` whenever `¬ (i < j)`
(i.e. it is strictly block-triangular with respect to `id`). -/
def IsStrictlyUpperTriangular [Zero R] (M : Matrix n n R) : Prop :=
  M.IsStrictlyBlockTriangular id

/-- Definitional unfolding of `Matrix.IsStrictlyUpperTriangular`. -/
theorem isStrictlyUpperTriangular_def [Zero R] (M : Matrix n n R) :
    M.IsStrictlyUpperTriangular = M.IsStrictlyBlockTriangular id :=
  rfl

/-- Characterization of `Matrix.IsStrictlyUpperTriangular M`: `M i j = 0` whenever `¬ (i < j)`. -/
@[grind =]
theorem isStrictlyUpperTriangular_iff [Zero R] {M : Matrix n n R} :
    M.IsStrictlyUpperTriangular ↔ ∀ ⦃i j : n⦄, ¬ (i < j) → M i j = 0 :=
  Iff.rfl

/-- Every diagonal entry of a strictly upper-triangular matrix vanishes. -/
theorem IsStrictlyUpperTriangular.diag_eq_zero [Zero R] {M : Matrix n n R}
    (hM : M.IsStrictlyUpperTriangular) (i : n) : M i i = 0 :=
  IsStrictlyBlockTriangular.diag_eq_zero hM i

/-- A strictly upper-triangular matrix is upper-triangular (`M.BlockTriangular id`). -/
theorem IsStrictlyUpperTriangular.isUpperTriangular [Zero R] {M : Matrix n n R}
    (hM : M.IsStrictlyUpperTriangular) : M.IsUpperTriangular :=
  IsStrictlyBlockTriangular.blockTriangular hM

/-- The zero matrix is strictly upper-triangular. -/
theorem isStrictlyUpperTriangular_zero [Zero R] :
    (0 : Matrix n n R).IsStrictlyUpperTriangular :=
  isStrictlyBlockTriangular_zero id

/-- Negating a strictly upper-triangular matrix preserves strict upper triangularity. -/
protected theorem IsStrictlyUpperTriangular.neg [NegZeroClass R] {M : Matrix n n R}
    (hM : M.IsStrictlyUpperTriangular) : (-M).IsStrictlyUpperTriangular :=
  IsStrictlyBlockTriangular.neg hM

/-- Adding strictly upper-triangular matrices preserves strict upper triangularity. -/
protected theorem IsStrictlyUpperTriangular.add [AddZeroClass R] {M N : Matrix n n R}
    (hM : M.IsStrictlyUpperTriangular) (hN : N.IsStrictlyUpperTriangular) :
    (M + N).IsStrictlyUpperTriangular :=
  IsStrictlyBlockTriangular.add hM hN

/-- Subtracting strictly upper-triangular matrices preserves strict upper triangularity. -/
protected theorem IsStrictlyUpperTriangular.sub [SubNegZeroMonoid R] {M N : Matrix n n R}
    (hM : M.IsStrictlyUpperTriangular) (hN : N.IsStrictlyUpperTriangular) :
    (M - N).IsStrictlyUpperTriangular :=
  IsStrictlyBlockTriangular.sub hM hN

/-- Scalar multiplication preserves strict upper triangularity. -/
protected theorem IsStrictlyUpperTriangular.smul [Zero R] [SMulZeroClass S R] {M : Matrix n n R}
    (c : S) (hM : M.IsStrictlyUpperTriangular) : (c • M).IsStrictlyUpperTriangular :=
  IsStrictlyBlockTriangular.smul c hM

/-- Multiplying strictly upper-triangular matrices preserves strict upper triangularity. -/
protected theorem IsStrictlyUpperTriangular.mul [Fintype n] [NonUnitalNonAssocSemiring R]
    {M N : Matrix n n R} (hM : M.IsStrictlyUpperTriangular) (hN : N.IsStrictlyUpperTriangular) :
    (M * N).IsStrictlyUpperTriangular :=
  IsStrictlyBlockTriangular.mul hM hN

end Preorder

section LinearOrder

variable [LinearOrder n]

/-- Over a linear order, `M` is strictly upper-triangular iff `M i j = 0` whenever `j ≤ i`. -/
theorem isStrictlyUpperTriangular_iff_le [Zero R] {M : Matrix n n R} :
    M.IsStrictlyUpperTriangular ↔ ∀ ⦃i j : n⦄, j ≤ i → M i j = 0 := by
  simp only [isStrictlyUpperTriangular_iff, not_lt]

/-- Over a linear order, `M` is strictly upper-triangular iff `M` is upper-triangular and every
diagonal entry vanishes. -/
theorem isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag [Zero R] {M : Matrix n n R} :
    M.IsStrictlyUpperTriangular ↔ M.IsUpperTriangular ∧ ∀ i : n, M i i = 0 := by
  rw [IsStrictlyUpperTriangular, isStrictlyBlockTriangular_iff_blockTriangular_and_eq]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ h rfl, fun h i j hij ↦ ?_⟩
  cases hij
  exact h i

/-- Over a linear order, `M - 1` is strictly upper-triangular if and only if `M` is
upper-unitriangular. -/
theorem isStrictlyUpperTriangular_sub_one_iff_isUpperUnitriangular
    [DecidableEq n] [AddGroupWithOne R] {M : Matrix n n R} :
    (M - 1).IsStrictlyUpperTriangular ↔ M.IsUpperUnitriangular := by
  rw [isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag]
  refine ⟨fun ⟨htri, hdiag⟩ ↦ (isUpperUnitriangular_def M).mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩,
    fun hM ↦ ⟨hM.isUpperTriangular_sub_one, hM.sub_one_apply_diag⟩⟩
  · have hij : (M - 1) i j = 0 := htri hji
    have hne : i ≠ j := ne_of_gt hji
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at hij
  · have hi := hdiag i
    rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at hi

/-- Left multiplication by an upper-triangular matrix preserves strict upper triangularity. -/
theorem IsStrictlyUpperTriangular.mul_left [Fintype n] [NonUnitalNonAssocSemiring R]
    {A M : Matrix n n R} (hA : A.BlockTriangular id) (hM : M.IsStrictlyUpperTriangular) :
    (A * M).IsStrictlyUpperTriangular :=
  IsStrictlyBlockTriangular.mul_left hA hM

/-- Right multiplication by an upper-triangular matrix preserves strict upper triangularity. -/
theorem IsStrictlyUpperTriangular.mul_right [Fintype n] [NonUnitalNonAssocSemiring R]
    {M B : Matrix n n R} (hM : M.IsStrictlyUpperTriangular) (hB : B.BlockTriangular id) :
    (M * B).IsStrictlyUpperTriangular :=
  IsStrictlyBlockTriangular.mul_right hM hB

/-- Selecting rows and columns along a strictly monotone map out of a linear order preserves strict
upper triangularity. -/
theorem IsStrictlyUpperTriangular.submatrix_of_strictMono [LinearOrder m] [Zero R]
    {M : Matrix n n R} (hM : M.IsStrictlyUpperTriangular) {f : m → n} (hf : StrictMono f) :
    (M.submatrix f f).IsStrictlyUpperTriangular :=
  fun _ _ hij ↦ hM (mt hf.lt_iff_lt.mp hij)

end LinearOrder

/-- Nonzero strictly upper-triangular witness on the nontrivial carrier
`Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem exists_isStrictlyUpperTriangular_fin_two_int :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M ≠ 0 ∧ M.IsStrictlyUpperTriangular := by
  refine ⟨single 0 1 1, ?_, isStrictlyBlockTriangular_single (by decide : (0 : Fin 2) < 1) 1⟩
  intro hzero
  have h01 := congrFun (congrFun hzero 0) 1
  simp at h01

/-- Non-strictly-upper-triangular witness (with nonzero diagonal) on the nontrivial carrier
`Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem exists_not_isStrictlyUpperTriangular_fin_two_int :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.IsUpperTriangular ∧ ¬ M.IsStrictlyUpperTriangular := by
  refine ⟨1, blockTriangular_one, fun h ↦ ?_⟩
  have h00 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := h.diag_eq_zero 0
  simp at h00

end StrictlyUpperTriangular

section JordanShift

/-- The `N × N` superdiagonal Jordan shift matrix over `R`, with `1` on the first superdiagonal
`i + 1 = j` and `0` elsewhere. -/
def jordanShift (R : Type*) [Zero R] [One R] (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j : Fin N ↦ if i.val + 1 = j.val then 1 else 0

/-- Definitional unfolding of `Matrix.jordanShift`. -/
theorem jordanShift_def (R : Type*) [Zero R] [One R] (N : ℕ) :
    jordanShift R N = Matrix.of fun i j : Fin N ↦ if i.val + 1 = j.val then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.jordanShift R N`: `1` when `i.val + 1 = j.val`, else `0`. -/
@[simp, grind =]
theorem jordanShift_apply (R : Type*) [Zero R] [One R] (N : ℕ) (i j : Fin N) :
    jordanShift R N i j = if i.val + 1 = j.val then 1 else 0 :=
  rfl

/-- The Jordan shift matrix `Matrix.jordanShift R N` is strictly upper-triangular. -/
theorem isStrictlyUpperTriangular_jordanShift (R : Type*) [Zero R] [One R] (N : ℕ) :
    (jordanShift R N).IsStrictlyUpperTriangular := by
  rw [isStrictlyUpperTriangular_iff_le]
  intro i j hji
  rw [jordanShift_apply, ite_eq_right_iff]
  have hle : j.val ≤ i.val := hji
  omega

end JordanShift

/-! ### Strict chain propagation, nilpotency bounds, and diagonal criterion -/

section NilpotencyBounds

/-- One-step strict rank increase for products: if `M` is strictly block-triangular and
`(M * N) i j ≠ 0`, there is an intermediate index `l` with `b i < b l`, `M i l ≠ 0`, and
`N l j ≠ 0`. -/
theorem IsStrictlyBlockTriangular.exists_lt_of_mul_apply_ne_zero
    {n α R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] [Preorder α]
    {M N : Matrix n n R} {b : n → α} (hM : M.IsStrictlyBlockTriangular b) {i j : n}
    (hne : (M * N) i j ≠ 0) :
    ∃ l : n, b i < b l ∧ M i l ≠ 0 ∧ N l j ≠ 0 := by
  rw [Matrix.mul_apply] at hne
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨l, hM.lt_of_ne_zero (left_ne_zero_of_mul hl),
    left_ne_zero_of_mul hl, right_ne_zero_of_mul hl⟩

/-- **Strict chain propagation for matrix powers.** Over any semiring `R` and any preorder `α`, if
`M` is strictly block-triangular with respect to `b` and `(M ^ k) i j ≠ 0` for `1 ≤ k`, there
exists a chain `c : Fin (k + 1) → n` from `i` to `j` along which `b ∘ c` strictly increases at
every step. -/
theorem IsStrictlyBlockTriangular.exists_strictChain_of_pow_apply_ne_zero
    {n α R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Preorder α]
    {M : Matrix n n R} {b : n → α} (hM : M.IsStrictlyBlockTriangular b)
    {k : ℕ} (hk : 1 ≤ k) {i j : n} (hne : (M ^ k) i j ≠ 0) :
    ∃ c : Fin (k + 1) → n, c 0 = i ∧ c (Fin.last k) = j ∧
      ∀ t : Fin k, b (c t.castSucc) < b (c t.succ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing i j with
  | zero =>
    rw [pow_one] at hne
    have hlt : b i < b j := hM.lt_of_ne_zero hne
    refine ⟨fun s ↦ if s.val = 0 then i else j, rfl, rfl, ?_⟩
    intro t
    have ht0 : t.val = 0 := Nat.lt_one_iff.mp t.isLt
    simpa [Fin.val_castSucc, Fin.val_succ, ht0] using hlt
  | succ m ih =>
    rw [pow_succ'] at hne
    obtain ⟨l, hbil, _, hpow⟩ := hM.exists_lt_of_mul_apply_ne_zero hne
    obtain ⟨c', hc0, hclast, hstep⟩ := ih (Nat.le_add_left 1 m) hpow
    refine ⟨Fin.cons i c', rfl, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hclast]
    · intro t
      refine Fin.cases ?_ ?_ t
      · simpa [hc0] using hbil
      · intro s
        simpa [Fin.cons_succ, Fin.castSucc_succ] using hstep s

/-- Specialization of strict chain propagation to strictly upper-triangular matrices. -/
theorem IsStrictlyUpperTriangular.exists_strictChain_of_pow_apply_ne_zero
    {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Preorder n]
    {M : Matrix n n R} (hM : M.IsStrictlyUpperTriangular)
    {k : ℕ} (hk : 1 ≤ k) {i j : n} (hne : (M ^ k) i j ≠ 0) :
    ∃ c : Fin (k + 1) → n, c 0 = i ∧ c (Fin.last k) = j ∧
      ∀ t : Fin k, c t.castSucc < c t.succ :=
  IsStrictlyBlockTriangular.exists_strictChain_of_pow_apply_ne_zero hM hk hne

/-- **Nilpotency bound for strictly block-triangular matrices.** Over any semiring `R` and any
preorder `α` (without requiring `[LinearOrder α]` or `[DecidableEq α]`), every strictly
block-triangular matrix on a finite index type `n` satisfies `M ^ Fintype.card n = 0`. -/
theorem IsStrictlyBlockTriangular.pow_card_eq_zero
    {n α R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Preorder α]
    {M : Matrix n n R} {b : n → α} (hM : M.IsStrictlyBlockTriangular b) :
    M ^ Fintype.card n = 0 := by
  by_cases hcard : Fintype.card n = 0
  · have hemp : IsEmpty n := Fintype.card_eq_zero_iff.mp hcard
    ext i
    exact hemp.elim i
  · ext i j
    rw [Matrix.zero_apply]
    by_contra hne
    have hk : 1 ≤ Fintype.card n := Nat.one_le_iff_ne_zero.mpr hcard
    obtain ⟨c, -, -, hstep⟩ := hM.exists_strictChain_of_pow_apply_ne_zero hk hne
    have hmono : StrictMono (b ∘ c) := Fin.strictMono_iff_lt_succ.mpr hstep
    have hinj : Function.Injective c := fun x y hxy ↦
      hmono.injective (congrArg b hxy)
    have hle := Fintype.card_le_of_injective c hinj
    simp only [Fintype.card_fin] at hle
    omega

/-- Every strictly block-triangular matrix over a semiring on a finite index set is nilpotent. -/
theorem IsStrictlyBlockTriangular.isNilpotent
    {n α R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Preorder α]
    {M : Matrix n n R} {b : n → α} (hM : M.IsStrictlyBlockTriangular b) :
    IsNilpotent M :=
  ⟨Fintype.card n, hM.pow_card_eq_zero⟩

/-- The nilpotency class of a strictly block-triangular matrix on a finite index type `n`
is at most `Fintype.card n`. -/
theorem IsStrictlyBlockTriangular.nilpotencyClass_le_card
    {n α R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Preorder α]
    {M : Matrix n n R} {b : n → α} (hM : M.IsStrictlyBlockTriangular b) :
    nilpotencyClass M ≤ Fintype.card n :=
  Nat.sInf_le hM.pow_card_eq_zero

/-- Every strictly upper-triangular matrix over a semiring on a finite preordered index set
satisfies `M ^ Fintype.card n = 0`. -/
theorem IsStrictlyUpperTriangular.pow_card_eq_zero
    {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Preorder n]
    {M : Matrix n n R} (hM : M.IsStrictlyUpperTriangular) :
    M ^ Fintype.card n = 0 :=
  IsStrictlyBlockTriangular.pow_card_eq_zero hM

/-- Every strictly upper-triangular matrix over a semiring on a finite preordered index set is
nilpotent. -/
theorem IsStrictlyUpperTriangular.isNilpotent
    {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Preorder n]
    {M : Matrix n n R} (hM : M.IsStrictlyUpperTriangular) :
    IsNilpotent M :=
  IsStrictlyBlockTriangular.isNilpotent hM

/-- The nilpotency class of a strictly upper-triangular matrix on a finite preordered
index set is at most `Fintype.card n`. -/
theorem IsStrictlyUpperTriangular.nilpotencyClass_le_card
    {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Preorder n]
    {M : Matrix n n R} (hM : M.IsStrictlyUpperTriangular) :
    nilpotencyClass M ≤ Fintype.card n :=
  IsStrictlyBlockTriangular.nilpotencyClass_le_card hM

/-- **Noncommutative diagonal nilpotency criterion.** Over any (possibly noncommutative) semiring
`R`, an upper-triangular matrix `M` is nilpotent if and only if every diagonal entry `M i i` is
nilpotent in `R`. -/
theorem BlockTriangular.isNilpotent_iff_forall_diag
    {n R : Type*} [Fintype n] [DecidableEq n] [LinearOrder n] [Semiring R]
    {M : Matrix n n R} (hM : M.BlockTriangular id) :
    IsNilpotent M ↔ ∀ i : n, IsNilpotent (M i i) := by
  have hpow (q : ℕ) (i : n) : (M ^ q) i i = (M i i) ^ q := by
    convert pow_apply_diag_of_isUpperTriangular hM q i
  refine ⟨fun ⟨k, hk⟩ i ↦ ⟨k, ?_⟩, fun hdiag ↦ ?_⟩
  · rw [← hpow k i, hk, Matrix.zero_apply]
  · classical
    choose f hf using hdiag
    let m : ℕ := Finset.univ.sup f + 1
    have hstrict : (M ^ m).IsStrictlyUpperTriangular := by
      rw [isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag]
      refine ⟨hM.pow m, fun i ↦ ?_⟩
      rw [hpow m i]
      have hfi : f i ≤ m := Nat.le_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ i))
      exact pow_eq_zero_of_le hfi (hf i)
    obtain ⟨q, hq⟩ := hstrict.isNilpotent
    exact ⟨m * q, by rw [pow_mul, hq]⟩

end NilpotencyBounds

/-! ### Sharpness of the Jordan shift bound and unipotent/triangular invertibility -/

section JordanShiftPowers

/-- **Exact power formula for the Jordan shift matrix.** Over any semiring `R`, the `(i, j)` entry
of `Matrix.jordanShift R N ^ k` is `1` if `i + k = j` and `0` otherwise. -/
theorem jordanShift_pow_apply {R : Type*} [Semiring R] (N k : ℕ) (i j : Fin N) :
    (jordanShift R N ^ k) i j = if i.val + k = j.val then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Nat.add_zero, Fin.val_eq_val]
    exact Matrix.one_apply
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hj : j.val = 0
    · rw [Finset.sum_eq_zero]
      · have hne : i.val + (k + 1) ≠ j.val := by omega
        simp [hne]
      · intro l _
        have hne : l.val + 1 ≠ j.val := by omega
        simp [jordanShift_apply, hne]
    · have hpred_lt : j.val - 1 < N := by omega
      let j' : Fin N := ⟨j.val - 1, hpred_lt⟩
      rw [Finset.sum_eq_single j']
      · have hj' : j'.val + 1 = j.val := by
          dsimp [j']
          omega
        rw [ih i j', jordanShift_apply, ite_eq_left hj', mul_one]
        by_cases hik : i.val + k = j'.val
        · have hik' : i.val + (k + 1) = j.val := by
            dsimp [j'] at hik
            omega
          simp [hik, hik']
        · have hik' : i.val + (k + 1) ≠ j.val := by
            dsimp [j'] at hik
            omega
          simp [hik, hik']
      · intro l _ hlj'
        have hne : l.val + 1 ≠ j.val := by
          intro heq
          apply hlj'
          ext
          dsimp [j']
          omega
        simp [jordanShift_apply, hne]
      · exact fun hj' ↦ absurd (Finset.mem_univ j') hj'

/-- **Sharpness of the cardinality bound on `nilpotencyClass`.** Over any nontrivial semiring `R`
and any `0 < N`, the `N × N` Jordan shift matrix has `nilpotencyClass (jordanShift R N) = N`. -/
theorem nilpotencyClass_jordanShift (R : Type*) [Semiring R] [Nontrivial R] {N : ℕ}
    (hN : 0 < N) :
    nilpotencyClass (jordanShift R N) = N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [nilpotencyClass_eq_succ_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    rw [jordanShift_pow_apply, Matrix.zero_apply, ite_eq_right_iff]
    omega
  · intro hzero
    have h0last := congrFun (congrFun hzero ⟨0, Nat.succ_pos m⟩) ⟨m, Nat.lt_succ_self m⟩
    simp [jordanShift_pow_apply] at h0last

end JordanShiftPowers

section TriangularInvertibility

variable {n R : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]

section Ring

variable [Ring R]

/-- If `U` is upper-triangular over an arbitrary ring `R` and each diagonal perturbation
`U i i - 1` is nilpotent, then `U - 1` is nilpotent. -/
theorem BlockTriangular.isNilpotent_sub_one_of_diag
    {U : Matrix n n R} (hU : U.BlockTriangular id)
    (hdiag : ∀ i : n, IsNilpotent (U i i - 1)) :
    IsNilpotent (U - 1) := by
  have htri : (U - 1).BlockTriangular id := hU.sub blockTriangular_one
  rw [htri.isNilpotent_iff_forall_diag]
  intro i
  simpa using hdiag i

/-- If `U` is upper-triangular over an arbitrary ring `R` and each `U i i - 1` is nilpotent, then
`U` is a two-sided unit in `Matrix n n R`. -/
theorem BlockTriangular.isUnit_of_isNilpotent_diag_sub_one
    {U : Matrix n n R} (hU : U.BlockTriangular id)
    (hdiag : ∀ i : n, IsNilpotent (U i i - 1)) :
    IsUnit U := by
  have hnil : IsNilpotent (U - 1) := hU.isNilpotent_sub_one_of_diag hdiag
  simpa only [sub_add_cancel] using hnil.isUnit_add_one

/-- Every upper-unitriangular matrix over any ring is a two-sided unit. -/
theorem IsUpperUnitriangular.isUnit {U : Matrix n n R} (hU : U.IsUpperUnitriangular) :
    IsUnit U :=
  hU.isUpperTriangular.isUnit_of_isNilpotent_diag_sub_one fun i ↦ by simp [hU.apply_diag i]

/-- **Triangular inverse characterization over arbitrary rings.** Over any (possibly
noncommutative) ring `R`, an upper-triangular matrix `U` admits a two-sided upper-triangular
inverse `V` if and only if every diagonal entry `U i i` is a two-sided unit in `R`. -/
theorem BlockTriangular.exists_blockTriangular_inv_iff_forall_diag
    {U : Matrix n n R} (hU : U.BlockTriangular id) :
    (∃ V : Matrix n n R, V.BlockTriangular id ∧ U * V = 1 ∧ V * U = 1) ↔
      ∀ i : n, IsUnit (U i i) := by
  refine ⟨fun ⟨V, hV, hUV, hVU⟩ i ↦ ?_, fun hdiag ↦ ?_⟩
  · refine ⟨⟨U i i, V i i, ?_, ?_⟩, rfl⟩
    · rw [← mul_apply_diag_of_isUpperTriangular hU hV i, hUV, Matrix.one_apply_eq]
    · rw [← mul_apply_diag_of_isUpperTriangular hV hU i, hVU, Matrix.one_apply_eq]
  · let Dinv : Matrix n n R := Matrix.diagonal fun i ↦ ↑(hdiag i).unit⁻¹
    have hDinv_tri : Dinv.BlockTriangular id := blockTriangular_diagonal _
    have hUD_tri : (U * Dinv).BlockTriangular id := hU.mul hDinv_tri
    have hUD_diag : ∀ i : n, (U * Dinv) i i = 1 := by
      intro i
      rw [Matrix.mul_diagonal, (hdiag i).mul_val_inv]
    have hUD_unitri : (U * Dinv).IsUpperUnitriangular :=
      (isUpperUnitriangular_def (U * Dinv)).mpr ⟨hUD_tri, hUD_diag⟩
    have hUD_sub_nil : IsNilpotent (U * Dinv - 1) := by
      convert hUD_unitri.isNilpotent_sub_one
    let N : Matrix n n R := 1 - U * Dinv
    have hN_tri : N.BlockTriangular id := blockTriangular_one.sub hUD_tri
    have hN_nil : IsNilpotent N := by
      simpa [N, neg_sub] using hUD_sub_nil.neg
    obtain ⟨m, hm⟩ := hN_nil
    let S : Matrix n n R := ∑ r ∈ Finset.range m, N ^ r
    have hS_tri : S.BlockTriangular id := by
      intro i j hji
      simp only [S, Matrix.sum_apply]
      exact Finset.sum_eq_zero fun r _ ↦ (hN_tri.pow r) hji
    have hUDS : (U * Dinv) * S = 1 := by
      have heq : U * Dinv = 1 - N := by simp [N]
      rw [heq, mul_neg_geom_sum, hm, sub_zero]
    have hSUD : S * (U * Dinv) = 1 := by
      have heq : U * Dinv = 1 - N := by simp [N]
      rw [heq, geom_sum_mul_neg, hm, sub_zero]
    let D : Matrix n n R := Matrix.diagonal fun i ↦ (hdiag i).unit.val
    have hDinvD : Dinv * D = 1 := by
      simp [D, Dinv, Matrix.diagonal_mul_diagonal]
    refine ⟨Dinv * S, hDinv_tri.mul hS_tri, ?_, ?_⟩
    · rwa [← Matrix.mul_assoc]
    · calc
        (Dinv * S) * U = Dinv * S * (U * (Dinv * D)) := by rw [hDinvD, Matrix.mul_one]
        _ = Dinv * (S * (U * Dinv)) * D := by simp only [Matrix.mul_assoc]
        _ = Dinv * 1 * D := by rw [hSUD]
        _ = 1 := by rw [Matrix.mul_one, hDinvD]

/-- Over any ring `R`, an upper-triangular matrix whose diagonal entries are units in `R` is a
unit in `Matrix n n R`. -/
theorem BlockTriangular.isUnit_of_forall_isUnit_diag
    {U : Matrix n n R} (hU : U.BlockTriangular id) (hdiag : ∀ i : n, IsUnit (U i i)) :
    IsUnit U := by
  obtain ⟨V, -, hUV, hVU⟩ := hU.exists_blockTriangular_inv_iff_forall_diag.mpr hdiag
  exact ⟨⟨U, V, hUV, hVU⟩, rfl⟩

end Ring

section CommRing

variable [CommRing R]

/-- Over a commutative ring `R`, an upper-triangular matrix `U` is invertible if and only if every
diagonal entry `U i i` is a unit in `R`. -/
theorem BlockTriangular.isUnit_iff_forall_isUnit_diag
    {U : Matrix n n R} (hU : U.BlockTriangular id) :
    IsUnit U ↔ ∀ i : n, IsUnit (U i i) := by
  refine ⟨fun h i ↦ ?_, hU.isUnit_of_forall_isUnit_diag⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hU, IsUnit.prod_univ_iff] at h
  exact h i

end CommRing

end TriangularInvertibility

end Matrix
