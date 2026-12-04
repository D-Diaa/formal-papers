module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Semi-Infinite Block Matrices and Block Gauss--Borel Factorization

General algebraic theory of semi-infinite block matrices $G = (G_{i,j})_{i,j \ge 0}$ with blocks in
$\mathrm{Mat}_\iota(R)$ over a commutative ring or field: leading principal block truncations,
quasidefiniteness, semi-infinite lower unitriangular block matrices and their two-sided recursive
inverses, and existence and uniqueness of block Gauss--Borel (LDU) factorizations
$G = S_1^{-1} H S_2^{-\mathsf{T}}$ (equivalently $S_1 G S_2^{\mathsf{T}} = H$).

## Main declarations

* `Matrix.blockTrunc`, `Matrix.blockDiagTrunc`, `Matrix.det_blockDiagTrunc`,
  `Matrix.isUnit_blockDiagTrunc_iff`, `Matrix.inv_blockDiagTrunc`: leading $k \times k$ block
  truncations and block-diagonal truncations indexed by `Fin k × ι`.
* `Matrix.IsQuasidefinite`, `Matrix.isQuasidefinite_iff_isUnit`,
  `Matrix.isQuasidefinite_iff_det_ne_zero`: quasidefiniteness of semi-infinite block matrices.
* `Matrix.IsBlockLowerUnitriangular`, `Matrix.blockLowerMul`, `Matrix.blockLowerInv`,
  `Matrix.isBlockLowerUnitriangular_blockLowerInv`, `Matrix.blockLowerMul_blockLowerInv_self`,
  `Matrix.blockLowerInv_blockLowerMul_self`, `Matrix.inv_blockTrunc_of_isBlockLowerUnitriangular`,
  `Matrix.blockLowerInv_blockLowerInv`: lower unitriangular block matrices and recursive inverses.
* `Matrix.blockLeftRightMul`, `Matrix.blockLDUMul`, `Matrix.IsGaussBorelFactorization`,
  `Matrix.isGaussBorelFactorization_iff_blockLeftRightMul`,
  `Matrix.isGaussBorelFactorization_iff_blockTrunc`,
  `Matrix.isQuasidefinite_of_isGaussBorelFactorization`: block Gauss--Borel factorizations.
* `Matrix.existsUnique_isGaussBorelFactorization`, `Matrix.gaussBorelS₁`, `Matrix.gaussBorelS₂`,
  `Matrix.gaussBorelH`, `Matrix.blockTrunc_inv_eq_gaussBorel`,
  `Matrix.gaussBorel_eq_of_isGaussBorelFactorization`: existence, uniqueness, and canonical factors
  over a field.
* `Matrix.IsQuasidefinite.conj`, `Matrix.laguerreBlockGram`,
  `Matrix.isQuasidefinite_laguerreBlockGram`, `Matrix.isQuasidefinite_diag_finTwo`,
  `Matrix.not_isQuasidefinite_zero_topLeft`: congruence invariance, Laguerre--Vandermonde Hankel
  family, diagonal coupling, and sharpness witnesses.
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### Block truncations and block-diagonal matrices -/

section BlockTrunc

variable {ι R : Type*}

/-- The leading `k × k` block truncation of `G : ℕ → ℕ → Matrix ι ι R`, indexed by `Fin k × ι`. -/
def blockTrunc (G : ℕ → ℕ → Matrix ι ι R) (k : ℕ) : Matrix (Fin k × ι) (Fin k × ι) R :=
  Matrix.of fun a b ↦ G a.1.1 b.1.1 a.2 b.2

theorem blockTrunc_def (G : ℕ → ℕ → Matrix ι ι R) (k : ℕ) :
    blockTrunc G k = Matrix.of fun a b ↦ G a.1.1 b.1.1 a.2 b.2 := rfl

@[simp, grind =] theorem blockTrunc_apply (G : ℕ → ℕ → Matrix ι ι R) (k : ℕ) (a b : Fin k × ι) :
    blockTrunc G k a b = G a.1.1 b.1.1 a.2 b.2 := rfl

@[simp] theorem blockTrunc_zero [Zero R] (k : ℕ) :
    blockTrunc (fun _ _ : ℕ ↦ (0 : Matrix ι ι R)) k = 0 := by ext ⟨a, i⟩ ⟨b, j⟩; simp

@[simp] theorem blockTrunc_add [Add R] (A B : ℕ → ℕ → Matrix ι ι R) (k : ℕ) :
    blockTrunc (fun n m ↦ A n m + B n m) k = blockTrunc A k + blockTrunc B k := by
  ext ⟨a, i⟩ ⟨b, j⟩; simp

@[simp] theorem blockTrunc_sub [Sub R] (A B : ℕ → ℕ → Matrix ι ι R) (k : ℕ) :
    blockTrunc (fun n m ↦ A n m - B n m) k = blockTrunc A k - blockTrunc B k := by
  ext ⟨a, i⟩ ⟨b, j⟩; simp

@[simp] theorem blockTrunc_transpose (G : ℕ → ℕ → Matrix ι ι R) (k : ℕ) :
    (blockTrunc G k)ᵀ = blockTrunc (fun n m ↦ (G m n)ᵀ) k := by ext ⟨a, i⟩ ⟨b, j⟩; simp

@[simp] theorem blockTrunc_smul {α : Type*} [SMul α R] (c : α) (G : ℕ → ℕ → Matrix ι ι R) (k : ℕ) :
    blockTrunc (fun n m ↦ c • G n m) k = c • blockTrunc G k := by ext ⟨a, i⟩ ⟨b, j⟩; simp

theorem blockTrunc_mul_apply [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A B : ℕ → ℕ → Matrix ι ι R) (k : ℕ) (a b : Fin k) (i j : ι) :
    (blockTrunc A k * blockTrunc B k) (a, i) (b, j) =
      (∑ c : Fin k, A a.1 c.1 * B c.1 b.1) i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [Matrix.mul_apply]; rfl

/-- The `k × k` block-diagonal matrix with `m`-th diagonal block `H m`, indexed by `Fin k × ι`. -/
def blockDiagTrunc [Zero R] (H : ℕ → Matrix ι ι R) (k : ℕ) : Matrix (Fin k × ι) (Fin k × ι) R :=
  Matrix.of fun a b ↦ if a.1 = b.1 then H a.1.1 a.2 b.2 else 0

theorem blockDiagTrunc_def [Zero R] (H : ℕ → Matrix ι ι R) (k : ℕ) :
    blockDiagTrunc H k = Matrix.of fun a b ↦ if a.1 = b.1 then H a.1.1 a.2 b.2 else 0 := rfl

@[simp, grind =] theorem blockDiagTrunc_apply [Zero R] (H : ℕ → Matrix ι ι R) (k : ℕ)
    (a b : Fin k × ι) : blockDiagTrunc H k a b = if a.1 = b.1 then H a.1.1 a.2 b.2 else 0 := rfl

@[simp] theorem blockDiagTrunc_one [DecidableEq ι] [Zero R] [One R] (k : ℕ) :
    blockDiagTrunc (fun _ ↦ (1 : Matrix ι ι R)) k = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩; by_cases hab : a = b <;> [ (subst hab; simp [Matrix.one_apply]) ; simp [hab] ]

@[simp] theorem blockDiagTrunc_transpose [Zero R] (H : ℕ → Matrix ι ι R) (k : ℕ) :
    (blockDiagTrunc H k)ᵀ = blockDiagTrunc (fun m ↦ (H m)ᵀ) k := by
  ext ⟨a, i⟩ ⟨b, j⟩; by_cases hab : a = b <;> [ (subst hab; simp) ; simp [hab, Ne.symm hab] ]

section BlockDiagMul

variable [Fintype ι] [NonUnitalNonAssocSemiring R]

@[simp] theorem blockDiagTrunc_mul (H₁ H₂ : ℕ → Matrix ι ι R) (k : ℕ) :
    blockDiagTrunc H₁ k * blockDiagTrunc H₂ k = blockDiagTrunc (fun m ↦ H₁ m * H₂ m) k := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [blockDiagTrunc_apply]
  rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [Ne.symm h])
    (fun h ↦ (h (Finset.mem_univ a)).elim)]
  by_cases hab : a = b <;> [ (subst hab; simp [Matrix.mul_apply]) ; simp [hab] ]

private theorem blockTrunc_mul_blockDiagTrunc (A : ℕ → ℕ → Matrix ι ι R) (H : ℕ → Matrix ι ι R)
    (k : ℕ) : blockTrunc A k * blockDiagTrunc H k = blockTrunc (fun n m ↦ A n m * H m) k := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [blockTrunc_apply, blockDiagTrunc_apply]
  rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ b)).elim)]
  simp [Matrix.mul_apply]

private theorem blockDiagTrunc_mul_blockTrunc (H : ℕ → Matrix ι ι R) (A : ℕ → ℕ → Matrix ι ι R)
    (k : ℕ) : blockDiagTrunc H k * blockTrunc A k = blockTrunc (fun n m ↦ H n * A n m) k := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [blockDiagTrunc_apply, blockTrunc_apply]
  rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [Ne.symm h])
    (fun h ↦ (h (Finset.mem_univ a)).elim)]
  simp [Matrix.mul_apply]

end BlockDiagMul

section BlockDiagDet

variable [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The determinant of `blockDiagTrunc H k` is the product of the determinants of its blocks. -/
theorem det_blockDiagTrunc (H : ℕ → Matrix ι ι R) (k : ℕ) :
    (blockDiagTrunc H k).det = ∏ m : Fin k, (H m.1).det := by
  rw [show blockDiagTrunc H k = Matrix.reindex (Equiv.prodComm ι (Fin k))
      (Equiv.prodComm ι (Fin k)) (Matrix.blockDiagonal fun m : Fin k ↦ H m.1) by
        ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.blockDiagonal_apply],
    Matrix.det_reindex_self, Matrix.det_blockDiagonal]

/-- `blockDiagTrunc H k` is a unit iff each of its first `k` diagonal blocks `H m` is a unit. -/
theorem isUnit_blockDiagTrunc_iff (H : ℕ → Matrix ι ι R) (k : ℕ) :
    IsUnit (blockDiagTrunc H k) ↔ ∀ m : Fin k, IsUnit (H m.1) := by
  simp only [Matrix.isUnit_iff_isUnit_det, det_blockDiagTrunc, IsUnit.prod_iff,
    Finset.mem_univ, forall_const]

/-- The inverse of an invertible `blockDiagTrunc H k` is `blockDiagTrunc (fun m ↦ (H m)⁻¹) k`. -/
theorem inv_blockDiagTrunc {H : ℕ → Matrix ι ι R} {k : ℕ} (hH : ∀ m : Fin k, IsUnit (H m.1)) :
    (blockDiagTrunc H k)⁻¹ = blockDiagTrunc (fun m ↦ (H m)⁻¹) k := by
  refine Matrix.inv_eq_right_inv ?_; rw [blockDiagTrunc_mul]; ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    simp [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hH a)), Matrix.one_apply]
  · simp [hab]

/-- A semi-infinite block matrix `G` is **quasidefinite** if every leading principal `k × k` block
truncation `blockTrunc G k` has unit determinant. -/
def IsQuasidefinite (G : ℕ → ℕ → Matrix ι ι R) : Prop := ∀ k : ℕ, IsUnit (blockTrunc G k).det

theorem isQuasidefinite_def (G : ℕ → ℕ → Matrix ι ι R) :
    IsQuasidefinite G = ∀ k : ℕ, IsUnit (blockTrunc G k).det := rfl

@[simp, grind =] theorem isQuasidefinite_iff {G : ℕ → ℕ → Matrix ι ι R} :
    IsQuasidefinite G ↔ ∀ k : ℕ, IsUnit (blockTrunc G k).det := Iff.rfl

/-- Quasidefiniteness is equivalent to invertibility of every `blockTrunc G k`. -/
theorem isQuasidefinite_iff_isUnit {G : ℕ → ℕ → Matrix ι ι R} :
    IsQuasidefinite G ↔ ∀ k : ℕ, IsUnit (blockTrunc G k) := by
  simp only [isQuasidefinite_iff, Matrix.isUnit_iff_isUnit_det]

end BlockDiagDet

/-- Over a field, quasidefiniteness is equivalent to `(blockTrunc G k).det ≠ 0` for all `k`. -/
theorem isQuasidefinite_iff_det_ne_zero [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    {G : ℕ → ℕ → Matrix ι ι K} : IsQuasidefinite G ↔ ∀ k : ℕ, (blockTrunc G k).det ≠ 0 := by
  simp only [isQuasidefinite_iff, isUnit_iff_ne_zero]

end BlockTrunc

/-! ### Semi-infinite lower unitriangular block matrices and inverses -/

section LowerUnitriangular

variable {ι R : Type*}

section LowerDef

variable [DecidableEq ι] [Zero R] [One R]

/-- A semi-infinite block matrix `S` is **lower unitriangular** if `S n n = 1` and `S n m = 0` for
all `n < m`. -/
def IsBlockLowerUnitriangular (S : ℕ → ℕ → Matrix ι ι R) : Prop :=
  (∀ n, S n n = 1) ∧ ∀ n m, n < m → S n m = 0

theorem isBlockLowerUnitriangular_def (S : ℕ → ℕ → Matrix ι ι R) :
    IsBlockLowerUnitriangular S = ((∀ n, S n n = 1) ∧ ∀ n m, n < m → S n m = 0) := rfl

@[simp, grind =] theorem isBlockLowerUnitriangular_iff {S : ℕ → ℕ → Matrix ι ι R} :
    IsBlockLowerUnitriangular S ↔ (∀ n, S n n = 1) ∧ ∀ n m, n < m → S n m = 0 := Iff.rfl

theorem IsBlockLowerUnitriangular.diag {S : ℕ → ℕ → Matrix ι ι R}
    (hS : IsBlockLowerUnitriangular S) (n : ℕ) : S n n = 1 := hS.1 n

theorem IsBlockLowerUnitriangular.above_diag {S : ℕ → ℕ → Matrix ι ι R}
    (hS : IsBlockLowerUnitriangular S) {n m : ℕ} (h : n < m) : S n m = 0 := hS.2 n m h

end LowerDef

/-- The `(n, m)` block of the product of two semi-infinite block matrices when the left factor is
lower triangular: `∑ k ∈ Finset.range (n + 1), A n k * B k m`. -/
def blockLowerMul [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A B : ℕ → ℕ → Matrix ι ι R) (n m : ℕ) : Matrix ι ι R :=
  ∑ k ∈ Finset.range (n + 1), A n k * B k m

theorem blockLowerMul_def [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A B : ℕ → ℕ → Matrix ι ι R) (n m : ℕ) :
    blockLowerMul A B n m = ∑ k ∈ Finset.range (n + 1), A n k * B k m := rfl

/-- Truncating `blockLowerMul A B` (for lower unitriangular `A`) equals the truncated product. -/
theorem blockTrunc_blockLowerMul_of_isBlockLowerUnitriangular
    [Fintype ι] [DecidableEq ι] [Semiring R]
    {A B : ℕ → ℕ → Matrix ι ι R} (hA : IsBlockLowerUnitriangular A) (k : ℕ) :
    blockTrunc (blockLowerMul A B) k = blockTrunc A k * blockTrunc B k := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [blockTrunc_apply, blockTrunc_mul_apply, blockLowerMul_def]
  have hsum : ∑ c : Fin k, A a.1 c.1 * B c.1 b.1 =
      ∑ c ∈ Finset.range (a.1 + 1), A a.1 c * B c b.1 := by
    rw [Fin.sum_univ_eq_sum_range (fun c ↦ A a.1 c * B c b.1)]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt a.2)) fun c _ hc ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hc
    rw [hA.above_diag (Nat.lt_of_succ_le hc), Matrix.zero_mul]
  rw [hsum]

section LowerInvRing

variable [Fintype ι] [DecidableEq ι] [Ring R]

/-- The recursive inverse of a semi-infinite lower unitriangular block matrix `S`. -/
def blockLowerInv (S : ℕ → ℕ → Matrix ι ι R) : ℕ → ℕ → Matrix ι ι R
  | n, m => if n < m then 0 else if n = m then 1 else -∑ k : Fin n, S n k.1 * blockLowerInv S k.1 m

theorem blockLowerInv_of_lt (S : ℕ → ℕ → Matrix ι ι R) {n m : ℕ} (h : n < m) :
    blockLowerInv S n m = 0 := by rw [blockLowerInv, ite_eq_left_iff]; exact fun hn ↦ (hn h).elim

@[simp] theorem blockLowerInv_diag (S : ℕ → ℕ → Matrix ι ι R) (n : ℕ) :
    blockLowerInv S n n = 1 := by rw [blockLowerInv]; simp

theorem blockLowerInv_of_gt (S : ℕ → ℕ → Matrix ι ι R) {n m : ℕ} (h : m < n) :
    blockLowerInv S n m = -∑ k : Fin n, S n k.1 * blockLowerInv S k.1 m := by
  rw [blockLowerInv]; simp [not_lt.mpr h.le, h.ne']

/-- The recursive block inverse `blockLowerInv S` is lower unitriangular. -/
theorem isBlockLowerUnitriangular_blockLowerInv (S : ℕ → ℕ → Matrix ι ι R) :
    IsBlockLowerUnitriangular (blockLowerInv S) :=
  ⟨blockLowerInv_diag S, fun _ _ h ↦ blockLowerInv_of_lt S h⟩

/-- Right-inverse identity: `S * blockLowerInv S = I` blockwise for lower unitriangular `S`. -/
theorem blockLowerMul_blockLowerInv_self {S : ℕ → ℕ → Matrix ι ι R}
    (hS : IsBlockLowerUnitriangular S) (n m : ℕ) :
    blockLowerMul S (blockLowerInv S) n m = if n = m then 1 else 0 := by
  rw [blockLowerMul_def, Finset.sum_range_succ, hS.diag, Matrix.one_mul]
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte, blockLowerInv_of_lt S hlt, add_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [blockLowerInv_of_lt S (lt_trans (Finset.mem_range.mp hk) hlt), Matrix.mul_zero]
  · simp only [↓reduceIte, blockLowerInv_diag]
    rw [Finset.sum_eq_zero fun k hk ↦ by
      rw [blockLowerInv_of_lt S (Finset.mem_range.mp hk), Matrix.mul_zero], zero_add]
  · simp only [hgt.ne', ↓reduceIte, blockLowerInv_of_gt S hgt,
      Fin.sum_univ_eq_sum_range (fun k ↦ S n k * blockLowerInv S k m), add_neg_cancel]

end LowerInvRing

section LowerInvCommRing

variable [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Every leading `k × k` block truncation of a lower unitriangular matrix has determinant `1`. -/
theorem det_blockTrunc_of_isBlockLowerUnitriangular {S : ℕ → ℕ → Matrix ι ι R}
    (hS : IsBlockLowerUnitriangular S) (k : ℕ) : (blockTrunc S k).det = 1 := by
  have htri : Matrix.BlockTriangular (blockTrunc S k) (OrderDual.toDual ∘ Prod.fst) := by
    intro ⟨a, _⟩ ⟨b, _⟩ hab; change a < b at hab
    rw [blockTrunc_apply, hS.above_diag hab, Matrix.zero_apply]
  rw [htri.det_fintype]
  refine Finset.prod_eq_one fun d _ ↦ ?_
  let a : Fin k := OrderDual.ofDual d
  let e : ι ≃ { x : Fin k × ι // (OrderDual.toDual ∘ Prod.fst) x = d } :=
    ⟨fun i ↦ ⟨(a, i), rfl⟩, fun x ↦ x.1.2, fun _ ↦ rfl,
      fun ⟨⟨_, _⟩, hb⟩ ↦ Subtype.ext (Prod.ext (congrArg OrderDual.ofDual hb.symm) rfl)⟩
  rw [show (blockTrunc S k).toSquareBlock (OrderDual.toDual ∘ Prod.fst) d =
      Matrix.reindex e e (1 : Matrix ι ι R) by
    ext ⟨⟨b, i⟩, hb⟩ ⟨⟨c, j⟩, hc⟩
    obtain rfl : b = a := congrArg OrderDual.ofDual hb
    obtain rfl : c = a := congrArg OrderDual.ofDual hc
    change blockTrunc S k (a, i) (a, j) = (1 : Matrix ι ι R) i j; rw [blockTrunc_apply, hS.diag],
    Matrix.det_reindex_self, Matrix.det_one]

/-- Every leading `k × k` block truncation of a lower unitriangular matrix is a unit. -/
theorem isUnit_blockTrunc_of_isBlockLowerUnitriangular {S : ℕ → ℕ → Matrix ι ι R}
    (hS : IsBlockLowerUnitriangular S) (k : ℕ) : IsUnit (blockTrunc S k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_blockTrunc_of_isBlockLowerUnitriangular hS]
  exact isUnit_one

/-- The matrix inverse of `blockTrunc S k` is `blockTrunc (blockLowerInv S) k`. -/
theorem inv_blockTrunc_of_isBlockLowerUnitriangular {S : ℕ → ℕ → Matrix ι ι R}
    (hS : IsBlockLowerUnitriangular S) (k : ℕ) :
    (blockTrunc S k)⁻¹ = blockTrunc (blockLowerInv S) k := by
  refine Matrix.inv_eq_right_inv ?_; rw [← blockTrunc_blockLowerMul_of_isBlockLowerUnitriangular hS]
  ext ⟨a, i⟩ ⟨b, j⟩; rw [blockTrunc_apply, blockLowerMul_blockLowerInv_self hS]
  by_cases hab : a = b
  · subst hab; simp [Matrix.one_apply]
  · simp [hab, Fin.val_ne_iff.mpr hab]

/-- Left-inverse identity: `blockLowerInv S * S = I` blockwise over a commutative ring. -/
theorem blockLowerInv_blockLowerMul_self {S : ℕ → ℕ → Matrix ι ι R}
    (hS : IsBlockLowerUnitriangular S) (n m : ℕ) :
    blockLowerMul (blockLowerInv S) S n m = if n = m then 1 else 0 := by
  let k := max n m + 1
  have hn : n < k := Nat.lt_succ_of_le (le_max_left n m)
  have hm : m < k := Nat.lt_succ_of_le (le_max_right n m)
  have hmul : blockTrunc (blockLowerMul (blockLowerInv S) S) k = 1 := by
    rw [blockTrunc_blockLowerMul_of_isBlockLowerUnitriangular
        (isBlockLowerUnitriangular_blockLowerInv S),
      ← inv_blockTrunc_of_isBlockLowerUnitriangular hS]
    exact Matrix.nonsing_inv_mul _
      (by rw [det_blockTrunc_of_isBlockLowerUnitriangular hS]; exact isUnit_one)
  ext i j
  have h := congrFun (congrFun hmul (⟨n, hn⟩, i)) (⟨m, hm⟩, j)
  rw [blockTrunc_apply] at h; rw [h]
  by_cases hnm : n = m
  · subst hnm; simp [Matrix.one_apply]
  · simp [hnm]

/-- Involution property: `blockLowerInv (blockLowerInv S) = S` for lower unitriangular `S`. -/
theorem blockLowerInv_blockLowerInv {S : ℕ → ℕ → Matrix ι ι R}
    (hS : IsBlockLowerUnitriangular S) : blockLowerInv (blockLowerInv S) = S := by
  funext n m; let k := max n m + 1
  have hinv : blockTrunc (blockLowerInv (blockLowerInv S)) k = blockTrunc S k := by
    rw [← inv_blockTrunc_of_isBlockLowerUnitriangular (isBlockLowerUnitriangular_blockLowerInv S),
      ← inv_blockTrunc_of_isBlockLowerUnitriangular hS, Matrix.nonsing_inv_nonsing_inv]
    rw [det_blockTrunc_of_isBlockLowerUnitriangular hS]; exact isUnit_one
  ext i j
  simpa [blockTrunc_apply] using congrFun (congrFun hinv (⟨n, Nat.lt_succ_of_le (le_max_left n m)⟩,
    i)) (⟨m, Nat.lt_succ_of_le (le_max_right n m)⟩, j)

end LowerInvCommRing

end LowerUnitriangular

/-! ### Block Gauss--Borel factorization -/

section GaussBorel

variable {ι R : Type*}

section GaussBorelSemiring

variable [Fintype ι] [Semiring R]

/-- The `(n, m)` block of `S₁ * G * S₂ᵀ` when `S₁, S₂` are lower triangular. -/
def blockLeftRightMul (S₁ G S₂ : ℕ → ℕ → Matrix ι ι R) (n m : ℕ) : Matrix ι ι R :=
  ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (m + 1), S₁ n a * G a b * (S₂ m b)ᵀ

theorem blockLeftRightMul_def (S₁ G S₂ : ℕ → ℕ → Matrix ι ι R) (n m : ℕ) :
    blockLeftRightMul S₁ G S₂ n m =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (m + 1), S₁ n a * G a b * (S₂ m b)ᵀ := rfl

/-- The `(n, m)` block of the LDU product `L * H * Uᵀ` for lower triangular `L, U`. -/
def blockLDUMul (L : ℕ → ℕ → Matrix ι ι R) (H : ℕ → Matrix ι ι R) (U : ℕ → ℕ → Matrix ι ι R)
    (n m : ℕ) : Matrix ι ι R :=
  ∑ k ∈ Finset.range (min n m + 1), L n k * H k * (U m k)ᵀ

theorem blockLDUMul_def (L : ℕ → ℕ → Matrix ι ι R) (H : ℕ → Matrix ι ι R)
    (U : ℕ → ℕ → Matrix ι ι R) (n m : ℕ) :
    blockLDUMul L H U n m = ∑ k ∈ Finset.range (min n m + 1), L n k * H k * (U m k)ᵀ := rfl

private theorem blockTrunc_blockLeftRightMul [DecidableEq ι] {S₁ G S₂ : ℕ → ℕ → Matrix ι ι R}
    (hS₁ : IsBlockLowerUnitriangular S₁) (hS₂ : IsBlockLowerUnitriangular S₂) (k : ℕ) :
    blockTrunc (blockLeftRightMul S₁ G S₂) k =
      blockTrunc S₁ k * blockTrunc G k * (blockTrunc S₂ k)ᵀ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [blockTrunc_apply, blockTrunc_transpose,
    ← blockTrunc_blockLowerMul_of_isBlockLowerUnitriangular hS₁, blockTrunc_mul_apply,
    blockLeftRightMul_def]
  have hsum : ∑ c : Fin k, blockLowerMul S₁ G a.1 c.1 * (S₂ b.1 c.1)ᵀ =
      ∑ r ∈ Finset.range (a.1 + 1), ∑ c ∈ Finset.range (b.1 + 1),
        S₁ a.1 r * G r c * (S₂ b.1 c)ᵀ := by
    rw [Fin.sum_univ_eq_sum_range (fun c ↦ blockLowerMul S₁ G a.1 c * (S₂ b.1 c)ᵀ)]
    have hsub : ∑ c ∈ Finset.range k, blockLowerMul S₁ G a.1 c * (S₂ b.1 c)ᵀ =
        ∑ c ∈ Finset.range (b.1 + 1), blockLowerMul S₁ G a.1 c * (S₂ b.1 c)ᵀ := by
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt b.2)) fun c _ hc ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hc
      rw [hS₂.above_diag (Nat.lt_of_succ_le hc), Matrix.transpose_zero, Matrix.mul_zero]
    rw [hsub]; simp_rw [blockLowerMul_def, Finset.sum_mul]; exact Finset.sum_comm
  rw [hsum]

private theorem blockTrunc_blockLDUMul [DecidableEq ι] {L U : ℕ → ℕ → Matrix ι ι R}
    {H : ℕ → Matrix ι ι R} (hL : IsBlockLowerUnitriangular L) (hU : IsBlockLowerUnitriangular U)
    (k : ℕ) :
    blockTrunc (blockLDUMul L H U) k = blockTrunc L k * blockDiagTrunc H k * (blockTrunc U k)ᵀ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [blockTrunc_mul_blockDiagTrunc, blockTrunc_transpose, blockTrunc_mul_apply, blockTrunc_apply,
    blockLDUMul_def]
  have hsum : ∑ c : Fin k, L a.1 c.1 * H c.1 * (U b.1 c.1)ᵀ =
      ∑ c ∈ Finset.range (min a.1 b.1 + 1), L a.1 c * H c * (U b.1 c)ᵀ := by
    rw [Fin.sum_univ_eq_sum_range (fun c ↦ L a.1 c * H c * (U b.1 c)ᵀ)]
    refine (Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_of_lt (lt_of_le_of_lt (min_le_left _ _) a.2)))
      fun c _ hc ↦ ?_).symm
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hc
    rcases lt_or_ge a.1 c with hac | hca
    · rw [hL.above_diag hac, Matrix.zero_mul, Matrix.zero_mul]
    · rw [hU.above_diag (by omega : b.1 < c), Matrix.transpose_zero, Matrix.mul_zero]
  rw [hsum]

end GaussBorelSemiring

/-- `(S₁, S₂, H)` is a **block Gauss--Borel (LDU) factorization** of `G` if `S₁, S₂` are lower
unitriangular, every `H n` is a unit, and `G = S₁⁻¹ H S₂⁻ᵀ` blockwise. -/
def IsGaussBorelFactorization [Fintype ι] [DecidableEq ι] [Ring R]
    (G S₁ S₂ : ℕ → ℕ → Matrix ι ι R) (H : ℕ → Matrix ι ι R) : Prop :=
  IsBlockLowerUnitriangular S₁ ∧ IsBlockLowerUnitriangular S₂ ∧ (∀ n, IsUnit (H n)) ∧
    ∀ i j, G i j = blockLDUMul (blockLowerInv S₁) H (blockLowerInv S₂) i j

theorem isGaussBorelFactorization_def [Fintype ι] [DecidableEq ι] [Ring R]
    (G S₁ S₂ : ℕ → ℕ → Matrix ι ι R) (H : ℕ → Matrix ι ι R) :
    IsGaussBorelFactorization G S₁ S₂ H =
      (IsBlockLowerUnitriangular S₁ ∧ IsBlockLowerUnitriangular S₂ ∧ (∀ n, IsUnit (H n)) ∧
        ∀ i j, G i j = blockLDUMul (blockLowerInv S₁) H (blockLowerInv S₂) i j) := rfl

section GaussBorelCommRing

variable [Fintype ι] [DecidableEq ι] [CommRing R]

private theorem blockTrunc_mul_inv_of_lower {S : ℕ → ℕ → Matrix ι ι R}
    (hS : IsBlockLowerUnitriangular S) (k : ℕ) :
    blockTrunc S k * blockTrunc (blockLowerInv S) k = 1 ∧
      blockTrunc (blockLowerInv S) k * blockTrunc S k = 1 := by
  have hdet : IsUnit (blockTrunc S k).det := by
    rw [det_blockTrunc_of_isBlockLowerUnitriangular hS]; exact isUnit_one
  rw [← inv_blockTrunc_of_isBlockLowerUnitriangular hS]
  exact ⟨Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩

/-- Block Gauss--Borel factorization is equivalent to
`blockTrunc S₁ k * blockTrunc G k * (blockTrunc S₂ k)ᵀ = blockDiagTrunc H k` for all `k`. -/
theorem isGaussBorelFactorization_iff_blockTrunc {G S₁ S₂ : ℕ → ℕ → Matrix ι ι R}
    {H : ℕ → Matrix ι ι R} :
    IsGaussBorelFactorization G S₁ S₂ H ↔
      IsBlockLowerUnitriangular S₁ ∧ IsBlockLowerUnitriangular S₂ ∧ (∀ n, IsUnit (H n)) ∧
        ∀ k, blockTrunc S₁ k * blockTrunc G k * (blockTrunc S₂ k)ᵀ = blockDiagTrunc H k := by
  constructor
  · rintro ⟨hS₁, hS₂, hH, hG⟩; refine ⟨hS₁, hS₂, hH, fun k ↦ ?_⟩
    have hGk : blockTrunc G k = blockTrunc (blockLowerInv S₁) k * blockDiagTrunc H k *
        (blockTrunc (blockLowerInv S₂) k)ᵀ := by
      rw [← blockTrunc_blockLDUMul (isBlockLowerUnitriangular_blockLowerInv S₁)
        (isBlockLowerUnitriangular_blockLowerInv S₂)]
      ext ⟨a, i⟩ ⟨b, j⟩; simp [hG]
    have h2 : (blockTrunc (blockLowerInv S₂) k)ᵀ * (blockTrunc S₂ k)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, (blockTrunc_mul_inv_of_lower hS₂ k).1, Matrix.transpose_one]
    calc blockTrunc S₁ k * blockTrunc G k * (blockTrunc S₂ k)ᵀ
        = (blockTrunc S₁ k * blockTrunc (blockLowerInv S₁) k) * blockDiagTrunc H k *
            ((blockTrunc (blockLowerInv S₂) k)ᵀ * (blockTrunc S₂ k)ᵀ) := by
          rw [hGk]; simp only [Matrix.mul_assoc]
      _ = blockDiagTrunc H k := by
          rw [(blockTrunc_mul_inv_of_lower hS₁ k).1, h2, Matrix.one_mul, Matrix.mul_one]
  · rintro ⟨hS₁, hS₂, hH, htrunc⟩; refine ⟨hS₁, hS₂, hH, fun i j ↦ ?_⟩
    let k := max i j + 1
    have h2 : (blockTrunc S₂ k)ᵀ * (blockTrunc (blockLowerInv S₂) k)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, (blockTrunc_mul_inv_of_lower hS₂ k).2, Matrix.transpose_one]
    have hGk : blockTrunc G k =
        blockTrunc (blockLDUMul (blockLowerInv S₁) H (blockLowerInv S₂)) k := by
      rw [blockTrunc_blockLDUMul (isBlockLowerUnitriangular_blockLowerInv S₁)
        (isBlockLowerUnitriangular_blockLowerInv S₂), ← htrunc k]
      calc blockTrunc G k
          = (blockTrunc (blockLowerInv S₁) k * blockTrunc S₁ k) * blockTrunc G k *
              ((blockTrunc S₂ k)ᵀ * (blockTrunc (blockLowerInv S₂) k)ᵀ) := by
            rw [(blockTrunc_mul_inv_of_lower hS₁ k).2, h2, Matrix.one_mul, Matrix.mul_one]
        _ = blockTrunc (blockLowerInv S₁) k *
              (blockTrunc S₁ k * blockTrunc G k * (blockTrunc S₂ k)ᵀ) *
              (blockTrunc (blockLowerInv S₂) k)ᵀ := by simp only [Matrix.mul_assoc]
    ext r s
    simpa [blockTrunc_apply] using congrFun (congrFun hGk
      (⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩, r)) (⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩, s)

/-- Block Gauss--Borel factorization is equivalent to the biorthogonality relation
`blockLeftRightMul S₁ G S₂ n m = if n = m then H n else 0` for all `n, m`. -/
theorem isGaussBorelFactorization_iff_blockLeftRightMul {G S₁ S₂ : ℕ → ℕ → Matrix ι ι R}
    {H : ℕ → Matrix ι ι R} :
    IsGaussBorelFactorization G S₁ S₂ H ↔
      IsBlockLowerUnitriangular S₁ ∧ IsBlockLowerUnitriangular S₂ ∧ (∀ n, IsUnit (H n)) ∧
        ∀ n m, blockLeftRightMul S₁ G S₂ n m = if n = m then H n else 0 := by
  rw [isGaussBorelFactorization_iff_blockTrunc]
  constructor
  · rintro ⟨hS₁, hS₂, hH, htrunc⟩; refine ⟨hS₁, hS₂, hH, fun n m ↦ ?_⟩
    let k := max n m + 1
    have hn : n < k := Nat.lt_succ_of_le (le_max_left n m)
    have hm : m < k := Nat.lt_succ_of_le (le_max_right n m)
    have hk := htrunc k; rw [← blockTrunc_blockLeftRightMul hS₁ hS₂] at hk
    ext i j
    have h := congrFun (congrFun hk (⟨n, hn⟩, i)) (⟨m, hm⟩, j)
    rw [blockTrunc_apply, blockDiagTrunc_apply] at h; rw [h]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm]
  · rintro ⟨hS₁, hS₂, hH, hlr⟩; refine ⟨hS₁, hS₂, hH, fun k ↦ ?_⟩
    rw [← blockTrunc_blockLeftRightMul hS₁ hS₂]
    ext ⟨a, i⟩ ⟨b, j⟩; rw [blockTrunc_apply, blockDiagTrunc_apply, hlr]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Fin.val_ne_iff.mpr hab]

/-- Every matrix admitting a block Gauss--Borel factorization over a commutative ring is
quasidefinite. -/
theorem isQuasidefinite_of_isGaussBorelFactorization {G S₁ S₂ : ℕ → ℕ → Matrix ι ι R}
    {H : ℕ → Matrix ι ι R} (h : IsGaussBorelFactorization G S₁ S₂ H) : IsQuasidefinite G := by
  rcases isGaussBorelFactorization_iff_blockTrunc.mp h with ⟨hS₁, hS₂, hH, htrunc⟩
  intro k
  have hdet := congrArg Matrix.det (htrunc k)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_blockTrunc_of_isBlockLowerUnitriangular hS₁,
    det_blockTrunc_of_isBlockLowerUnitriangular hS₂,
    one_mul, mul_one, det_blockDiagTrunc] at hdet
  rw [hdet]
  exact IsUnit.prod_iff.mpr fun (m : Fin k) _ ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hH m.1)

end GaussBorelCommRing

end GaussBorel

/-! ### Existence and uniqueness over a field -/

section FieldExistenceUniqueness

private def finSuccProdEquiv (ι : Type*) (n : ℕ) : (Fin n × ι) ⊕ ι ≃ Fin (n + 1) × ι where
  toFun | Sum.inl (a, i) => (a.castSucc, i) | Sum.inr i => (Fin.last n, i)
  invFun x := if h : x.1.1 < n then Sum.inl (⟨x.1.1, h⟩, x.2) else Sum.inr x.2
  left_inv x := by cases x with | inl p => simp [p.1.2] | inr i => simp
  right_inv := fun ⟨a, i⟩ ↦ by
    by_cases h : a.1 < n
    · simp [h]
    · obtain rfl : a = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := a.2; omega)
      simp

private theorem blockTrunc_succ_reindex {ι K : Type*} (G : ℕ → ℕ → Matrix ι ι K) (n : ℕ) :
    Matrix.reindex (finSuccProdEquiv ι n).symm (finSuccProdEquiv ι n).symm (blockTrunc G (n + 1)) =
      Matrix.fromBlocks (blockTrunc G n) (Matrix.of fun (a : Fin n × ι) j ↦ G a.1.1 n a.2 j)
        (Matrix.of fun i (b : Fin n × ι) ↦ G n b.1.1 i b.2) (G n n) := by
  ext x y; cases x <;> cases y <;> simp [finSuccProdEquiv, blockTrunc_apply]

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Canonical left lower unitriangular Gauss--Borel factor `S₁` of a quasidefinite `G`. -/
noncomputable def gaussBorelS₁ (G : ℕ → ℕ → Matrix ι ι K) (_ : IsQuasidefinite G)
    (n m : ℕ) : Matrix ι ι K :=
  if h : m < n then Matrix.of fun i j ↦
    -((Matrix.of fun r (b : Fin n × ι) ↦ G n b.1.1 r b.2) * (blockTrunc G n)⁻¹) i (⟨m, h⟩, j)
  else if n = m then 1 else 0

/-- Canonical right lower unitriangular Gauss--Borel factor `S₂` of a quasidefinite `G`. -/
noncomputable def gaussBorelS₂ (G : ℕ → ℕ → Matrix ι ι K) (_ : IsQuasidefinite G)
    (n m : ℕ) : Matrix ι ι K :=
  if h : m < n then (Matrix.of fun i j ↦
    -((blockTrunc G n)⁻¹ * (Matrix.of fun (a : Fin n × ι) c ↦ G a.1.1 n a.2 c))
      (⟨m, h⟩, i) j)ᵀ
  else if n = m then 1 else 0

/-- Canonical block-diagonal Schur-complement factor `H` of a quasidefinite `G`. -/
noncomputable def gaussBorelH (G : ℕ → ℕ → Matrix ι ι K) (_ : IsQuasidefinite G)
    (n : ℕ) : Matrix ι ι K :=
  G n n - (Matrix.of fun i (b : Fin n × ι) ↦ G n b.1.1 i b.2) * (blockTrunc G n)⁻¹ *
      (Matrix.of fun (a : Fin n × ι) j ↦ G a.1.1 n a.2 j)

theorem gaussBorelS₁_def (G : ℕ → ℕ → Matrix ι ι K) (hG : IsQuasidefinite G) (n m : ℕ) :
    gaussBorelS₁ G hG n m = if h : m < n then Matrix.of fun i j ↦
      -((Matrix.of fun r (b : Fin n × ι) ↦ G n b.1.1 r b.2) * (blockTrunc G n)⁻¹) i (⟨m, h⟩, j)
    else if n = m then 1 else 0 := rfl

theorem gaussBorelS₂_def (G : ℕ → ℕ → Matrix ι ι K) (hG : IsQuasidefinite G) (n m : ℕ) :
    gaussBorelS₂ G hG n m = if h : m < n then (Matrix.of fun i j ↦
      -((blockTrunc G n)⁻¹ * (Matrix.of fun (a : Fin n × ι) c ↦ G a.1.1 n a.2 c))
        (⟨m, h⟩, i) j)ᵀ
    else if n = m then 1 else 0 := rfl

theorem gaussBorelH_def (G : ℕ → ℕ → Matrix ι ι K) (hG : IsQuasidefinite G) (n : ℕ) :
    gaussBorelH G hG n = G n n - (Matrix.of fun i (b : Fin n × ι) ↦ G n b.1.1 i b.2) *
      (blockTrunc G n)⁻¹ * (Matrix.of fun (a : Fin n × ι) j ↦ G a.1.1 n a.2 j) := rfl

/-- The canonical left Gauss--Borel factor `gaussBorelS₁ G hG` is lower unitriangular. -/
theorem isBlockLowerUnitriangular_gaussBorelS₁ (G : ℕ → ℕ → Matrix ι ι K)
    (hG : IsQuasidefinite G) : IsBlockLowerUnitriangular (gaussBorelS₁ G hG) :=
  ⟨fun _ ↦ by simp [gaussBorelS₁], fun _ _ h ↦ by simp [gaussBorelS₁, not_lt.mpr h.le, h.ne]⟩

/-- The canonical right Gauss--Borel factor `gaussBorelS₂ G hG` is lower unitriangular. -/
theorem isBlockLowerUnitriangular_gaussBorelS₂ (G : ℕ → ℕ → Matrix ι ι K)
    (hG : IsQuasidefinite G) : IsBlockLowerUnitriangular (gaussBorelS₂ G hG) :=
  ⟨fun _ ↦ by simp [gaussBorelS₂], fun _ _ h ↦ by simp [gaussBorelS₂, not_lt.mpr h.le, h.ne]⟩

/-- Every diagonal block `gaussBorelH G hG n` is a unit, by the Schur complement formula
`det (blockTrunc G (n + 1)) = det (blockTrunc G n) * det (gaussBorelH G hG n)`. -/
theorem isUnit_gaussBorelH (G : ℕ → ℕ → Matrix ι ι K) (hG : IsQuasidefinite G) (n : ℕ) :
    IsUnit (gaussBorelH G hG n) := by
  have hGsucc : IsUnit (blockTrunc G (n + 1)).det := hG (n + 1)
  have _ : Invertible (blockTrunc G n) := Matrix.invertibleOfIsUnitDet _ (hG n)
  have hdet := congrArg Matrix.det (blockTrunc_succ_reindex G n)
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] at hdet
  rw [Matrix.isUnit_iff_isUnit_det]; rw [hdet] at hGsucc; exact isUnit_of_mul_isUnit_right hGsucc

/-- Every diagonal block `gaussBorelH G hG n` has nonzero determinant. -/
theorem det_gaussBorelH_ne_zero (G : ℕ → ℕ → Matrix ι ι K) (hG : IsQuasidefinite G) (n : ℕ) :
    (gaussBorelH G hG n).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gaussBorelH G hG n))

private theorem sum_gaussBorelS₁_mul_G (G : ℕ → ℕ → Matrix ι ι K) (hG : IsQuasidefinite G)
    (n b : ℕ) (hb : b < n) : ∑ a ∈ Finset.range (n + 1), gaussBorelS₁ G hG n a * G a b = 0 := by
  rw [Finset.sum_range_succ, (isBlockLowerUnitriangular_gaussBorelS₁ G hG).diag, Matrix.one_mul]
  ext i j; rw [Matrix.add_apply, Matrix.sum_apply, Matrix.zero_apply]
  let row : Matrix ι (Fin n × ι) K := Matrix.of fun r p ↦ G n p.1.1 r p.2
  have hsum : ∑ a ∈ Finset.range n, (gaussBorelS₁ G hG n a * G a b) i j =
      -(row * (blockTrunc G n)⁻¹ * blockTrunc G n) i (⟨b, hb⟩, j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun a ↦ (gaussBorelS₁ G hG n a * G a b) i j),
      Matrix.mul_apply, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [gaussBorelS₁, a.2, blockTrunc_apply, row]
  rw [hsum, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hG n), Matrix.mul_one]; simp [row]

private theorem gaussBorelS₂_eq_transpose_S₁ (G : ℕ → ℕ → Matrix ι ι K) (hG : IsQuasidefinite G)
    (hGt : IsQuasidefinite (fun i j ↦ (G j i)ᵀ)) :
    gaussBorelS₂ G hG = gaussBorelS₁ (fun i j ↦ (G j i)ᵀ) hGt := by
  funext n m; by_cases hmn : m < n
  · ext i j
    have hinvt : (blockTrunc (fun a b ↦ (G b a)ᵀ) n)⁻¹ = ((blockTrunc G n)⁻¹)ᵀ := by
      rw [← blockTrunc_transpose, Matrix.transpose_nonsing_inv]
    simp only [gaussBorelS₁, gaussBorelS₂, hmn, ↓reduceDIte, Matrix.transpose_apply,
      Matrix.of_apply, hinvt]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]; rfl)
  · by_cases hnm : n = m <;> [ (subst hnm; simp [gaussBorelS₁, gaussBorelS₂]) ;
      simp [gaussBorelS₁, gaussBorelS₂, hmn, hnm] ]

/-- Biorthogonality of the canonical Gauss--Borel factors. -/
theorem blockLeftRightMul_gaussBorel (G : ℕ → ℕ → Matrix ι ι K) (hG : IsQuasidefinite G)
    (n m : ℕ) :
    blockLeftRightMul (gaussBorelS₁ G hG) G (gaussBorelS₂ G hG) n m =
      if n = m then gaussBorelH G hG n else 0 := by
  rw [blockLeftRightMul_def]; rcases lt_trichotomy n m with hnm | rfl | hmn
  · simp only [ne_of_lt hnm, ↓reduceIte]
    have hGt : IsQuasidefinite (fun i j ↦ (G j i)ᵀ) := fun k ↦ by
      rw [← blockTrunc_transpose, Matrix.det_transpose]; exact hG k
    refine Finset.sum_eq_zero fun a ha ↦ ?_; simp_rw [Matrix.mul_assoc]
    have hcol : ∑ b ∈ Finset.range (m + 1), G a b * (gaussBorelS₂ G hG m b)ᵀ = 0 := by
      have h0 := congrArg Matrix.transpose (sum_gaussBorelS₁_mul_G (fun i j ↦ (G j i)ᵀ) hGt m a
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hnm))
      simpa [Matrix.transpose_sum, Matrix.transpose_mul, gaussBorelS₂_eq_transpose_S₁ G hG hGt]
        using h0
    rw [← Finset.mul_sum, hcol, Matrix.mul_zero]
  · simp only [↓reduceIte]
    rw [Finset.sum_comm, Finset.sum_range_succ,
      (isBlockLowerUnitriangular_gaussBorelS₂ G hG).diag, Matrix.transpose_one]
    simp_rw [Matrix.mul_one]
    rw [Finset.sum_eq_zero fun b hb ↦ by
        rw [← Finset.sum_mul, sum_gaussBorelS₁_mul_G G hG n b (Finset.mem_range.mp hb),
          Matrix.zero_mul], zero_add, Finset.sum_range_succ,
      (isBlockLowerUnitriangular_gaussBorelS₁ G hG).diag, Matrix.one_mul]
    ext i j
    rw [gaussBorelH, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, add_comm, sub_eq_add_neg]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun a ↦ (gaussBorelS₁ G hG n a * G a n) i j),
      Matrix.mul_apply, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [gaussBorelS₁, a.2]
  · simp only [ne_of_gt hmn, ↓reduceIte]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [← Finset.sum_mul, sum_gaussBorelS₁_mul_G G hG n b
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hmn), Matrix.zero_mul]

/-- The canonical triple `(gaussBorelS₁ G hG, gaussBorelS₂ G hG, gaussBorelH G hG)` is a block
Gauss--Borel factorization of `G`. -/
theorem isGaussBorelFactorization_gaussBorel (G : ℕ → ℕ → Matrix ι ι K) (hG : IsQuasidefinite G) :
    IsGaussBorelFactorization G (gaussBorelS₁ G hG) (gaussBorelS₂ G hG) (gaussBorelH G hG) :=
  isGaussBorelFactorization_iff_blockLeftRightMul.mpr
    ⟨isBlockLowerUnitriangular_gaussBorelS₁ G hG, isBlockLowerUnitriangular_gaussBorelS₂ G hG,
      isUnit_gaussBorelH G hG, blockLeftRightMul_gaussBorel G hG⟩

/-- Finite block-truncation identity for the canonical Gauss--Borel factors. -/
theorem blockTrunc_gaussBorel (G : ℕ → ℕ → Matrix ι ι K) (hG : IsQuasidefinite G) (k : ℕ) :
    blockTrunc (gaussBorelS₁ G hG) k * blockTrunc G k * (blockTrunc (gaussBorelS₂ G hG) k)ᵀ =
      blockDiagTrunc (gaussBorelH G hG) k :=
  ((isGaussBorelFactorization_iff_blockTrunc.mp
    (isGaussBorelFactorization_gaussBorel G hG)).2.2.2) k

/-- Exact inverse formula for the leading `k × k` block truncation of a quasidefinite matrix in
terms of its canonical Gauss--Borel factors. -/
theorem blockTrunc_inv_eq_gaussBorel (G : ℕ → ℕ → Matrix ι ι K) (hG : IsQuasidefinite G) (k : ℕ) :
    (blockTrunc G k)⁻¹ = (blockTrunc (gaussBorelS₂ G hG) k)ᵀ *
      blockDiagTrunc (fun m ↦ (gaussBorelH G hG m)⁻¹) k * blockTrunc (gaussBorelS₁ G hG) k := by
  have hH := isUnit_gaussBorelH G hG
  have hDinv : blockDiagTrunc (fun m ↦ (gaussBorelH G hG m)⁻¹) k *
      blockDiagTrunc (gaussBorelH G hG) k = 1 := by
    rw [← inv_blockDiagTrunc (fun m : Fin k ↦ hH m.1)]
    exact Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_blockDiagTrunc_iff _ _).mpr fun m ↦ hH m.1))
  have hS₂inv : IsUnit ((blockTrunc (gaussBorelS₂ G hG) k)ᵀ).det := by
    rw [Matrix.det_transpose,
      det_blockTrunc_of_isBlockLowerUnitriangular (isBlockLowerUnitriangular_gaussBorelS₂ G hG)]
    exact isUnit_one
  refine Matrix.inv_eq_left_inv ?_
  let A := (blockTrunc (gaussBorelS₂ G hG) k)ᵀ *
      blockDiagTrunc (fun m ↦ (gaussBorelH G hG m)⁻¹) k *
      blockTrunc (gaussBorelS₁ G hG) k * blockTrunc G k
  let B := (blockTrunc (gaussBorelS₂ G hG) k)ᵀ
  have hmul : A * B = B := by
    calc A * B = B * (blockDiagTrunc (fun m ↦ (gaussBorelH G hG m)⁻¹) k *
                (blockTrunc (gaussBorelS₁ G hG) k * blockTrunc G k * B)) := by
            simp only [A, B, Matrix.mul_assoc]
      _ = B := by rw [blockTrunc_gaussBorel G hG k, hDinv, Matrix.mul_one]
  change A = 1
  calc A = A * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv _ hS₂inv, Matrix.mul_one]
    _ = B * B⁻¹ := by rw [← Matrix.mul_assoc, hmul]
    _ = 1 := Matrix.mul_nonsing_inv _ hS₂inv

private theorem eq_gaussBorelS₁_of_isGaussBorelFactorization {G S₁ S₂ : ℕ → ℕ → Matrix ι ι K}
    {H : ℕ → Matrix ι ι K} (hG : IsQuasidefinite G)
    (hf : IsGaussBorelFactorization G S₁ S₂ H) : S₁ = gaussBorelS₁ G hG := by
  rcases isGaussBorelFactorization_iff_blockLeftRightMul.mp hf with ⟨hS₁, hS₂, _, hlr⟩
  funext n m; by_cases hmn : m < n
  · have hrow : ∀ b < n, ∑ a ∈ Finset.range (n + 1), S₁ n a * G a b = 0 := fun b hb ↦ by
      induction b using Nat.strongRecOn with
      | ind b ih =>
        have h0 := hlr n b; simp only [ne_of_gt hb, ↓reduceIte] at h0
        rw [blockLeftRightMul_def, Finset.sum_comm, Finset.sum_range_succ,
          hS₂.diag, Matrix.transpose_one] at h0
        simp_rw [Matrix.mul_one] at h0
        rw [Finset.sum_eq_zero fun c hc ↦ by
          have hcb : c < b := Finset.mem_range.mp hc
          rw [← Finset.sum_mul, ih c hcb (lt_trans hcb hb), Matrix.zero_mul], zero_add] at h0
        exact h0
    let R : Matrix ι (Fin n × ι) K := Matrix.of fun i b ↦ S₁ n b.1.1 i b.2
    let row : Matrix ι (Fin n × ι) K := Matrix.of fun i b ↦ G n b.1.1 i b.2
    have hR : R * blockTrunc G n = -row := by
      ext i ⟨b, j⟩
      have hb := hrow b.1 b.2; rw [Finset.sum_range_succ, hS₁.diag, Matrix.one_mul] at hb
      have hbij := congrFun (congrFun hb i) j
      rw [Matrix.add_apply, Matrix.sum_apply, Matrix.zero_apply] at hbij
      rw [show (R * blockTrunc G n) i (b, j) = ∑ a ∈ Finset.range n, (S₁ n a * G a b.1) i j by
        rw [Matrix.mul_apply, Fintype.sum_prod_type,
          ← Fin.sum_univ_eq_sum_range (fun a ↦ (S₁ n a * G a b.1) i j)]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.mul_apply]; rfl, Matrix.neg_apply]
      exact eq_neg_of_add_eq_zero_left hbij
    have hR' : R = -(row * (blockTrunc G n)⁻¹) := by
      rw [← Matrix.neg_mul, ← hR, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hG n), Matrix.mul_one]
    ext i j; simpa [R, row, gaussBorelS₁, hmn] using congrFun (congrFun hR' i) (⟨m, hmn⟩, j)
  · by_cases hnm : n = m
    · subst hnm; rw [hS₁.diag, (isBlockLowerUnitriangular_gaussBorelS₁ G hG).diag]
    · rw [hS₁.above_diag (by omega : n < m),
        (isBlockLowerUnitriangular_gaussBorelS₁ G hG).above_diag (by omega : n < m)]

/-- Uniqueness of the block Gauss--Borel factorization: any factorization `(S₁, S₂, H)` agrees with
`(gaussBorelS₁ G hG, gaussBorelS₂ G hG, gaussBorelH G hG)`. -/
theorem gaussBorel_eq_of_isGaussBorelFactorization {G S₁ S₂ : ℕ → ℕ → Matrix ι ι K}
    {H : ℕ → Matrix ι ι K} (hG : IsQuasidefinite G)
    (hf : IsGaussBorelFactorization G S₁ S₂ H) :
    S₁ = gaussBorelS₁ G hG ∧ S₂ = gaussBorelS₂ G hG ∧ H = gaussBorelH G hG := by
  have h1 := eq_gaussBorelS₁_of_isGaussBorelFactorization hG hf
  have hGt : IsQuasidefinite (fun i j ↦ (G j i)ᵀ) := fun k ↦ by
    rw [← blockTrunc_transpose, Matrix.det_transpose]; exact hG k
  have hft : IsGaussBorelFactorization (fun i j ↦ (G j i)ᵀ) S₂ S₁ (fun n ↦ (H n)ᵀ) := by
    rcases isGaussBorelFactorization_iff_blockTrunc.mp hf with ⟨hS₁, hS₂, hH, htr⟩
    refine isGaussBorelFactorization_iff_blockTrunc.mpr ⟨hS₂, hS₁, fun n ↦ ?_, fun k ↦ ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp (hH n)
    · simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose (htr k)
  have h2 : S₂ = gaussBorelS₂ G hG :=
    (eq_gaussBorelS₁_of_isGaussBorelFactorization hGt hft).trans
      (gaussBorelS₂_eq_transpose_S₁ G hG hGt).symm
  refine ⟨h1, h2, funext fun n ↦ ?_⟩
  have hlr := (isGaussBorelFactorization_iff_blockLeftRightMul.mp hf).2.2.2 n n
  simp only [↓reduceIte] at hlr
  rw [h1, h2, blockLeftRightMul_gaussBorel G hG n n] at hlr; simpa using hlr.symm

/-- **Existence and uniqueness of block Gauss--Borel factorization**: over a field `K`, every
quasidefinite semi-infinite block matrix `G : ℕ → ℕ → Matrix ι ι K` admits a unique block
Gauss--Borel factorization `(S₁, S₂, H)`. -/
theorem existsUnique_isGaussBorelFactorization {G : ℕ → ℕ → Matrix ι ι K}
    (hG : IsQuasidefinite G) :
    ∃! f : (ℕ → ℕ → Matrix ι ι K) × (ℕ → ℕ → Matrix ι ι K) × (ℕ → Matrix ι ι K),
      IsGaussBorelFactorization G f.1 f.2.1 f.2.2 :=
  ⟨(gaussBorelS₁ G hG, gaussBorelS₂ G hG, gaussBorelH G hG),
    isGaussBorelFactorization_gaussBorel G hG,
    fun ⟨_, _, _⟩ hf ↦ by
      rcases gaussBorel_eq_of_isGaussBorelFactorization hG hf with ⟨rfl, rfl, rfl⟩; rfl⟩

end FieldExistenceUniqueness

/-! ### Congruence invariance, Laguerre--Vandermonde Hankel family, and sharpness witnesses -/

section CongruenceAndFamilies

variable {ι R : Type*}

/-- Congruence invariance of quasidefiniteness: if `G` is quasidefinite and `U, V` are units, then
`fun i j ↦ U * G i j * Vᵀ` is quasidefinite. -/
theorem IsQuasidefinite.conj [Fintype ι] [DecidableEq ι] [CommRing R]
    {G : ℕ → ℕ → Matrix ι ι R} (hG : IsQuasidefinite G)
    {U V : Matrix ι ι R} (hU : IsUnit U) (hV : IsUnit V) :
    IsQuasidefinite (fun i j ↦ U * G i j * Vᵀ) := fun k ↦ by
  rw [show blockTrunc (fun i j ↦ U * G i j * Vᵀ) k =
      blockDiagTrunc (fun _ ↦ U) k * blockTrunc G k * (blockDiagTrunc (fun _ ↦ V) k)ᵀ by
        rw [blockDiagTrunc_mul_blockTrunc, blockDiagTrunc_transpose, blockTrunc_mul_blockDiagTrunc],
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_blockDiagTrunc, det_blockDiagTrunc]
  exact IsUnit.mul (IsUnit.mul
    (IsUnit.prod_iff.mpr fun (_ : Fin k) _ ↦ (Matrix.isUnit_iff_isUnit_det _).mp hU) (hG k))
    (IsUnit.prod_iff.mpr fun (_ : Fin k) _ ↦ (Matrix.isUnit_iff_isUnit_det _).mp hV)

/-- The algebraic Laguerre--Vandermonde Hankel block matrix `((i + j)! * c ^ (i + j)) • A`. -/
def laguerreBlockGram {K : Type*} [Semiring K] (A : Matrix ι ι K) (c : K) (i j : ℕ) :
    Matrix ι ι K := (((i + j).factorial : K) * c ^ (i + j)) • A

theorem laguerreBlockGram_def {K : Type*} [Semiring K] (A : Matrix ι ι K) (c : K) (i j : ℕ) :
    laguerreBlockGram A c i j = (((i + j).factorial : K) * c ^ (i + j)) • A := rfl

private theorem nat_factorial_add_eq_sum_choose (i j : ℕ) :
    (i + j).factorial = ∑ k ∈ Finset.range (min i j + 1),
        (i.choose k * i.factorial / k.factorial) * (k.factorial * k.factorial) *
          (j.choose k * j.factorial / k.factorial) := by
  have hvand : (i + j).choose i = ∑ k ∈ Finset.range (min i j + 1), i.choose k * j.choose k := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show ∑ a ∈ Finset.range (i + 1), i.choose a * j.choose (i - a) =
          ∑ k ∈ Finset.range (i + 1), i.choose k * j.choose k by
        rw [← Finset.sum_range_reflect (fun k ↦ i.choose k * j.choose k) (i + 1)]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [show i + 1 - 1 - a = i - a by omega,
          Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left i j)))
      fun k hk hkn ↦ ?_).symm
    rw [Finset.mem_range] at hk hkn; rw [Nat.choose_eq_zero_of_lt (by omega : j < k), mul_zero]
  have hmul := congrArg (fun t ↦ t * i.factorial * j.factorial) hvand
  have hlhs : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at h; linarith
  rw [hlhs, Finset.sum_mul, Finset.sum_mul] at hmul; rw [hmul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ min i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdiv : ∀ n, k ≤ n → n.choose k * n.factorial / k.factorial * k.factorial =
      n.choose k * n.factorial := fun n hkn ↦
    Nat.div_mul_cancel (dvd_mul_of_dvd_right (Nat.factorial_dvd_factorial hkn) _)
  calc i.choose k * j.choose k * i.factorial * j.factorial
      = (i.choose k * i.factorial) * (j.choose k * j.factorial) := by ring
    _ = (i.choose k * i.factorial / k.factorial * k.factorial) *
          (j.choose k * j.factorial / k.factorial * k.factorial) := by
        rw [hdiv i (le_trans hkle (min_le_left i j)), hdiv j (le_trans hkle (min_le_right i j))]
    _ = (i.choose k * i.factorial / k.factorial) * (k.factorial * k.factorial) *
          (j.choose k * j.factorial / k.factorial) := by ring

/-- **Algebraic Laguerre--Vandermonde quasidefiniteness**: over a characteristic-zero field `K`,
for `c ≠ 0` and unit `A : Matrix ι ι K`, `laguerreBlockGram A c` is quasidefinite. -/
theorem isQuasidefinite_laguerreBlockGram [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    [CharZero K] {A : Matrix ι ι K} {c : K} (hc : c ≠ 0) (hA : IsUnit A) :
    IsQuasidefinite (laguerreBlockGram A c) := by
  let L : ℕ → ℕ → Matrix ι ι K := fun n k ↦ if k ≤ n then
      (((n.choose k * n.factorial / k.factorial : ℕ) : K) * c ^ (n - k)) • (1 : Matrix ι ι K)
    else 0
  let H : ℕ → Matrix ι ι K := fun k ↦ (((k.factorial * k.factorial : ℕ) : K) * c ^ (2 * k)) • A
  have hL : IsBlockLowerUnitriangular L :=
    ⟨fun n ↦ by
      simp only [L, le_refl, ↓reduceIte, Nat.choose_self, one_mul, Nat.sub_self, pow_zero, mul_one]
      rw [Nat.div_self (Nat.factorial_pos n)]; simp,
     fun n m hnm ↦ by simp [L, not_le.mpr hnm]⟩
  have hH : ∀ k, IsUnit (H k) := fun k ↦ by
    have hfac : ((k.factorial * k.factorial : ℕ) : K) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero k)
    rcases isUnit_iff_ne_zero.mpr (mul_ne_zero hfac (pow_ne_zero (2 * k) hc)) with ⟨u, hu⟩
    rcases hA with ⟨v, hv⟩
    exact ⟨⟨u • v.1, u⁻¹ • v.2, by simp [Units.smul_def], by simp [Units.smul_def]⟩,
      by simp only [H, Units.smul_def, hu, hv]⟩
  have hG : ∀ i j, laguerreBlockGram A c i j = blockLDUMul L H L i j := fun i j ↦ by
    rw [laguerreBlockGram_def, blockLDUMul_def]
    have hterm : ∀ k ∈ Finset.range (min i j + 1), L i k * H k * (L j k)ᵀ =
        (((i.choose k * i.factorial / k.factorial * (k.factorial * k.factorial) *
          (j.choose k * j.factorial / k.factorial) : ℕ) : K) * c ^ (i + j)) • A := fun k hk ↦ by
      have hkle : k ≤ min i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : c ^ (i - k) * c ^ (2 * k) * c ^ (j - k) = c ^ (i + j) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      simp only [L, H, le_trans hkle (min_le_left i j), le_trans hkle (min_le_right i j),
        ↓reduceIte, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, mul_smul_comm,
        Matrix.one_mul, Matrix.mul_one, smul_smul]
      congr 1; push_cast; rw [← hpow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.sum_mul, ← Nat.cast_sum,
      ← nat_factorial_add_eq_sum_choose]
  exact isQuasidefinite_of_isGaussBorelFactorization
    (S₁ := blockLowerInv L) (S₂ := blockLowerInv L) (H := H)
    ⟨isBlockLowerUnitriangular_blockLowerInv L, isBlockLowerUnitriangular_blockLowerInv L, hH,
      fun i j ↦ by rw [blockLowerInv_blockLowerInv hL, hG i j]⟩

/-- Diagonal coupling of two scalar quasidefinite moment matrices into a `2 × 2` block
quasidefinite matrix. -/
theorem isQuasidefinite_diag_finTwo [CommRing R] {g₀ g₁ : ℕ → ℕ → R}
    (h₀ : IsQuasidefinite (fun i j ↦ Matrix.of fun (_ _ : Fin 1) ↦ g₀ i j))
    (h₁ : IsQuasidefinite (fun i j ↦ Matrix.of fun (_ _ : Fin 1) ↦ g₁ i j)) :
    IsQuasidefinite (fun i j ↦ Matrix.diagonal ![g₀ i j, g₁ i j]) := fun k ↦ by
  let e : (Fin k × Fin 1) ⊕ (Fin k × Fin 1) ≃ Fin k × Fin 2 :=
    ⟨fun | Sum.inl (a, _) => (a, 0) | Sum.inr (a, _) => (a, 1),
      fun x ↦ if x.2 = 0 then Sum.inl (x.1, 0) else Sum.inr (x.1, 0),
      fun x ↦ by cases x with
        | inl p => rcases p with ⟨_, i⟩; fin_cases i; simp
        | inr p => rcases p with ⟨_, i⟩; fin_cases i; simp,
      fun ⟨_, i⟩ ↦ by fin_cases i <;> simp⟩
  have hdet := congrArg Matrix.det (show Matrix.reindex e.symm e.symm
      (blockTrunc (fun i j ↦ Matrix.diagonal ![g₀ i j, g₁ i j]) k) =
      Matrix.fromBlocks (blockTrunc (fun i j ↦ Matrix.of fun (_ _ : Fin 1) ↦ g₀ i j) k) 0 0
        (blockTrunc (fun i j ↦ Matrix.of fun (_ _ : Fin 1) ↦ g₁ i j) k) by
      ext x y; cases x <;> cases y <;> simp [e, blockTrunc_apply])
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁] at hdet
  rw [hdet]; exact IsUnit.mul (h₀ k) (h₁ k)

/-- Sharpness witness: over a nontrivial commutative ring with nonempty `ι`, any semi-infinite
block matrix with `G 0 0 = 0` is neither quasidefinite nor admits a Gauss--Borel factorization. -/
theorem not_isQuasidefinite_zero_topLeft [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [CommRing R] [Nontrivial R] {G : ℕ → ℕ → Matrix ι ι R} (h0 : G 0 0 = 0) :
    ¬IsQuasidefinite G ∧ ∀ (S₁ S₂ : ℕ → ℕ → Matrix ι ι R) (H : ℕ → Matrix ι ι R),
      ¬IsGaussBorelFactorization G S₁ S₂ H := by
  have hnot : ¬IsQuasidefinite G := fun hG ↦ by
    have h1 := hG 1
    rw [show blockTrunc G 1 = 0 by ext ⟨a, _⟩ ⟨b, _⟩; fin_cases a; fin_cases b; simp [h0],
      Matrix.det_zero] at h1
    exact not_isUnit_zero h1
  exact ⟨hnot, fun _ _ _ hf ↦ hnot (isQuasidefinite_of_isGaussBorelFactorization hf)⟩

end CongruenceAndFamilies

end Matrix
