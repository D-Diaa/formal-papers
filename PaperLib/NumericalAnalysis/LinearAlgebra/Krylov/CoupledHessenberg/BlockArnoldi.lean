module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.CoupledHessenberg.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES

/-!
# Paige Interleaving, Block-Arnoldi Equivalence, and Krylov Containment

This module develops Paige interleaving and the equivalence between coupled orthogonal Hessenberg
reductions of `(A, B)` and regularized `2`-block Arnoldi decompositions of the saddle-point/
augmented matrix `[[lam • 1, A], [B, mu • 1]]`:

1. **Paige interleaving & block-matrix algebra (`Matrix.paigeEquiv`, `Matrix.paigePerm`,
   `Matrix.paigeMatrix`, `Matrix.interleaveMat`, `Matrix.blockHessenberg`,
   `Matrix.blockRegShift`)**: explicit bijection `Fin k ⊕ Fin k ≃ Fin (2 * k)`, unitary
   permutation matrix `P_k`, interleaving factorization `diag(V, U) P_k = W_k`, and conjugation
   of off-diagonal and regularized block matrices into `2 × 2` block upper-Hessenberg form.
2. **Block-Arnoldi equivalence, residual reduction, & Krylov containment
   (`Matrix.IsBlockUpperHessenberg`, `Matrix.IsBlockArnoldi`)**: two-way equivalence between
   `IsRectCoupledHessenberg A B V U H F` and `IsBlockArnoldi 2 [[lam • 1, A], [B, mu • 1]]`,
   automatic checkerboard sparsity of interleaved projections, Euclidean residual norm transfer,
   Krylov subspace inclusion `K_k(K, (b, c)) ≤ range W_k`, and residual domination over
   single-vector GMRES, together with `[Nontrivial]` witnesses.

## Main declarations

- `Matrix.paigeEquiv`, `Matrix.paigeEquiv_def`, `Matrix.paigePerm`, `Matrix.paigePerm_def`,
  `Matrix.paigePerm_apply_lt`, `Matrix.paigePerm_apply_ge`, `Matrix.paigePerm_symm_two_mul`,
  `Matrix.paigePerm_symm_two_mul_add_one`, `Matrix.paigeMatrix`, `Matrix.paigeMatrix_def`,
  `Matrix.paigeMatrix_isUnitaryCols`,
  `Matrix.interleaveMat`, `Matrix.interleaveMat_def`, `Matrix.interleaveMat_isUnitaryCols`,
  `Matrix.isUnitaryCols_of_interleaveMat`, `Matrix.blockHessenberg`, `Matrix.blockHessenberg_def`,
  `Matrix.blockRegShift`, `Matrix.blockRegShift_def`, `Matrix.fromBlocks_mul_paigeMatrix`,
  `Matrix.paigeMatrix_conjTranspose_mul_fromBlocks_offDiag`,
  `Matrix.paigeMatrix_conjTranspose_mul_fromBlocks_reg`,
  `Matrix.paigeMatrix_conjTranspose_mul_fromBlocks_rectReg`.
- `Matrix.IsBlockUpperHessenberg`, `Matrix.isBlockUpperHessenberg_def`,
  `Matrix.isBlockUpperHessenberg_two_blockHessenberg_add`, `Matrix.IsBlockArnoldi`,
  `Matrix.isBlockArnoldi_def`, `Matrix.IsBlockArnoldi.conjTranspose_mul_mul`,
  `Matrix.IsRectCoupledHessenberg.isBlockArnoldi`,
  `Matrix.isBlockArnoldi_interleaveMat_iff_isRectCoupledHessenberg`,
  `Matrix.sparsity_of_mul_interleaveMat_eq`, `Matrix.IsBlockArnoldi.linearResidual_eq`,
  `Matrix.IsBlockArnoldi.norm_linearResidual_eq`,
  `Matrix.IsBlockArnoldi.forall_norm_linearResidual_le_iff_isLeastSquaresSol`,
  `Matrix.IsCoupledHessenberg.krylovSubspace_le_range_interleaveMat`,
  `Matrix.IsUnitaryCols.norm_toLp_mulVec`,
  `Matrix.IsRectCoupledHessenberg.norm_linearResidual_le_of_mem_krylovSubspace`,
  `Matrix.IsRectCoupledHessenberg.norm_linearResidual_le_norm_sub_gmresIterate`.
- `Matrix.exists_isBlockUpperHessenberg_and_not_fin_four`,
  `Matrix.exists_isBlockArnoldi_and_not_fin_two`,
  `Matrix.exists_blockArnoldi_strict_krylov_containment_fin_two`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Matrix

section PaigeInterleaving

/-- Paige interleaving equivalence `Fin k ⊕ Fin k ≃ Fin (2 * k)` mapping `inl j ↦ 2 * j`
and `inr j ↦ 2 * j + 1`. -/
def paigeEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun := Sum.elim (fun j ↦ ⟨2 * j.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
  invFun i := if _ : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩ else Sum.inr ⟨i.1 / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl j => simp
    | inr j => simp [Fin.ext_iff]; omega
  right_inv i := by
    by_cases h : i.1 % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega

/-- Definitional expansion of `Matrix.paigeEquiv`. -/
theorem paigeEquiv_def (k : ℕ) :
    paigeEquiv k =
      { toFun := Sum.elim (fun j ↦ ⟨2 * j.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
        invFun := fun i ↦ if _ : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
          else Sum.inr ⟨i.1 / 2, by omega⟩
        left_inv := (paigeEquiv k).left_inv
        right_inv := (paigeEquiv k).right_inv } := rfl

/-- Left injection under `Matrix.paigeEquiv` maps `j` to `2 * j`. -/
@[simp, grind =]
theorem paigeEquiv_inl {k : ℕ} (j : Fin k) :
    paigeEquiv k (Sum.inl j) = ⟨2 * j.1, by omega⟩ := rfl

/-- Right injection under `Matrix.paigeEquiv` maps `j` to `2 * j + 1`. -/
@[simp, grind =]
theorem paigeEquiv_inr {k : ℕ} (j : Fin k) :
    paigeEquiv k (Sum.inr j) = ⟨2 * j.1 + 1, by omega⟩ := rfl

/-- Inverse of `Matrix.paigeEquiv` at an even index `2 * j`. -/
@[simp, grind =]
theorem paigeEquiv_symm_two_mul {k : ℕ} (j : Fin k) :
    (paigeEquiv k).symm ⟨2 * j.1, by omega⟩ = Sum.inl j :=
  (paigeEquiv k).symm_apply_eq.mpr rfl

/-- Inverse of `Matrix.paigeEquiv` at an odd index `2 * j + 1`. -/
@[simp, grind =]
theorem paigeEquiv_symm_two_mul_add_one {k : ℕ} (j : Fin k) :
    (paigeEquiv k).symm ⟨2 * j.1 + 1, by omega⟩ = Sum.inr j :=
  (paigeEquiv k).symm_apply_eq.mpr rfl

/-- The Paige interleaving permutation on `Fin (2 * k)` sending `[0, ..., k-1, k, ..., 2k-1]`
to `[0, 2, ..., 2k-2, 1, 3, ..., 2k-1]`. -/
def paigePerm (k : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  (finCongr (two_mul k)).trans (finSumFinEquiv.symm.trans (paigeEquiv k))

/-- Definitional expansion of `Matrix.paigePerm`. -/
theorem paigePerm_def (k : ℕ) :
    paigePerm k = (finCongr (two_mul k)).trans (finSumFinEquiv.symm.trans (paigeEquiv k)) :=
  rfl

/-- Left-half evaluation of `Matrix.paigePerm`: indices `i < k` map to `2 * i`. -/
@[simp, grind =]
theorem paigePerm_apply_lt {k : ℕ} {i : Fin (2 * k)} (hi : (i : ℕ) < k) :
    paigePerm k i = ⟨2 * i.1, by omega⟩ := by
  rw [paigePerm_def, Equiv.trans_apply, Equiv.trans_apply]
  have h : finSumFinEquiv.symm (finCongr (two_mul k) i) = Sum.inl ⟨i.1, hi⟩ := by
    rw [Equiv.symm_apply_eq]; ext; simp
  rw [h, paigeEquiv_inl]

/-- Right-half evaluation of `Matrix.paigePerm`: indices `k ≤ i` map to `2 * (i - k) + 1`. -/
@[simp, grind =]
theorem paigePerm_apply_ge {k : ℕ} {i : Fin (2 * k)} (hi : k ≤ (i : ℕ)) :
    paigePerm k i = ⟨2 * (i.1 - k) + 1, by omega⟩ := by
  rw [paigePerm_def, Equiv.trans_apply, Equiv.trans_apply]
  have h : finSumFinEquiv.symm (finCongr (two_mul k) i) = Sum.inr ⟨i.1 - k, by omega⟩ := by
    rw [Equiv.symm_apply_eq]; ext; simp; omega
  rw [h, paigeEquiv_inr]

/-- Inverse of `Matrix.paigePerm` maps even index `2 * j` to `j` in the left half. -/
@[simp, grind =]
theorem paigePerm_symm_two_mul {k : ℕ} (j : Fin k) :
    (paigePerm k).symm ⟨2 * j.1, by omega⟩ = ⟨j.1, by omega⟩ := by
  refine (paigePerm k).symm_apply_eq.mpr ?_
  rw [paigePerm_apply_lt (show (⟨j.1, by omega⟩ : Fin (2 * k)).1 < k by simp)]

/-- Inverse of `Matrix.paigePerm` maps odd index `2 * j + 1` to `k + j` in the right half. -/
@[simp, grind =]
theorem paigePerm_symm_two_mul_add_one {k : ℕ} (j : Fin k) :
    (paigePerm k).symm ⟨2 * j.1 + 1, by omega⟩ = ⟨k + j.1, by omega⟩ := by
  refine (paigePerm k).symm_apply_eq.mpr ?_
  rw [paigePerm_apply_ge (show k ≤ (⟨k + j.1, by omega⟩ : Fin (2 * k)).1 by simp)]
  ext; simp

/-- The orthogonal/unitary Paige permutation matrix `P_k` of shape
`(Fin k ⊕ Fin k) × Fin (2 * k)`. -/
def paigeMatrix (k : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin k ⊕ Fin k) (Fin (2 * k)) R :=
  Matrix.of fun a b ↦ if paigeEquiv k a = b then 1 else 0

/-- Definitional expansion of `Matrix.paigeMatrix`. -/
theorem paigeMatrix_def (k : ℕ) (R : Type*) [Zero R] [One R] :
    paigeMatrix k R = Matrix.of fun a b ↦ if paigeEquiv k a = b then 1 else 0 := rfl

/-- Entrywise formula for `Matrix.paigeMatrix`. -/
@[simp, grind =]
theorem paigeMatrix_apply {k : ℕ} {R : Type*} [Zero R] [One R]
    (a : Fin k ⊕ Fin k) (b : Fin (2 * k)) :
    paigeMatrix k R a b = if paigeEquiv k a = b then 1 else 0 := rfl

/-- `paigeMatrix k R` has left inverse equal to its conjugate transpose: `P_kᴴ * P_k = 1`. -/
@[simp]
theorem paigeMatrix_conjTranspose_mul_paigeMatrix (k : ℕ) (R : Type*)
    [Semiring R] [StarRing R] :
    (paigeMatrix k R)ᴴ * paigeMatrix k R = 1 := by
  ext r s
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((paigeEquiv k).symm r) fun x hx ↦ by
    simp [paigeMatrix, show paigeEquiv k x ≠ r from
      fun e ↦ hx ((paigeEquiv k).eq_symm_apply.mpr e)]]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hne : paigeEquiv k ((paigeEquiv k).symm r) ≠ s := by simpa using hrs
    simp [hrs]

/-- `paigeMatrix k R` has right inverse equal to its conjugate transpose: `P_k * P_kᴴ = 1`. -/
@[simp]
theorem paigeMatrix_mul_conjTranspose (k : ℕ) (R : Type*)
    [Semiring R] [StarRing R] :
    paigeMatrix k R * (paigeMatrix k R)ᴴ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_eq_single (paigeEquiv k a) fun x hx ↦ by
    simp [paigeMatrix, Ne.symm hx]]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : paigeEquiv k b ≠ paigeEquiv k a := fun e ↦ hab ((paigeEquiv k).injective e.symm)
    simp [hab, hne]

/-- `paigeMatrix k R` has unitary columns. -/
theorem paigeMatrix_isUnitaryCols (k : ℕ) (R : Type*) [Semiring R] [StarRing R] :
    (paigeMatrix k R).IsUnitaryCols :=
  isUnitaryCols_iff.mpr (paigeMatrix_conjTranspose_mul_paigeMatrix k R)

/-- Interleaved block basis matrix `W_k = [v₀, u₀, v₁, u₁, ..., v_{k-1}, u_{k-1}]` on `I ⊕ J`. -/
def interleaveMat {I J R : Type*} {k : ℕ} [Zero R]
    (V : Matrix I (Fin k) R) (U : Matrix J (Fin k) R) : Matrix (I ⊕ J) (Fin (2 * k)) R :=
  Matrix.of (Sum.elim
    (fun i c ↦ match (paigeEquiv k).symm c with | Sum.inl j => V i j | Sum.inr _ => 0)
    (fun i c ↦ match (paigeEquiv k).symm c with | Sum.inl _ => 0 | Sum.inr j => U i j))

/-- Definitional expansion of `Matrix.interleaveMat`. -/
theorem interleaveMat_def {I J R : Type*} {k : ℕ} [Zero R]
    (V : Matrix I (Fin k) R) (U : Matrix J (Fin k) R) :
    interleaveMat V U = Matrix.of (Sum.elim
      (fun i c ↦ match (paigeEquiv k).symm c with | Sum.inl j => V i j | Sum.inr _ => 0)
      (fun i c ↦ match (paigeEquiv k).symm c with | Sum.inl _ => 0 | Sum.inr j => U i j)) := rfl

/-- Entrywise formula for `Matrix.interleaveMat` on the `I` block. -/
@[simp, grind =]
theorem interleaveMat_apply_inl {I J R : Type*} {k : ℕ} [Zero R]
    (V : Matrix I (Fin k) R) (U : Matrix J (Fin k) R) (i : I) (c : Fin (2 * k)) :
    interleaveMat V U (Sum.inl i) c = match (paigeEquiv k).symm c with
      | Sum.inl j => V i j
      | Sum.inr _ => 0 := rfl

/-- Entrywise formula for `Matrix.interleaveMat` on the `J` block. -/
@[simp, grind =]
theorem interleaveMat_apply_inr {I J R : Type*} {k : ℕ} [Zero R]
    (V : Matrix I (Fin k) R) (U : Matrix J (Fin k) R) (i : J) (c : Fin (2 * k)) :
    interleaveMat V U (Sum.inr i) c = match (paigeEquiv k).symm c with
      | Sum.inl _ => 0
      | Sum.inr j => U i j := rfl

/-- Restricting `interleaveMat V U` to its leading `2 * k` columns yields
`interleaveMat V.firstCols U.firstCols`. -/
theorem interleaveMat_submatrix_eq_firstCols {I J R : Type*} {k : ℕ} [Zero R]
    (V : Matrix I (Fin (k + 1)) R) (U : Matrix J (Fin (k + 1)) R) :
    (interleaveMat V U).submatrix id (Fin.castLE (Nat.mul_le_mul_left 2 (Nat.le_succ k))) =
      interleaveMat V.firstCols U.firstCols := by
  ext row c
  cases h : (paigeEquiv k).symm c with
  | inl j =>
    have hc : Fin.castLE (Nat.mul_le_mul_left 2 (Nat.le_succ k)) c =
        paigeEquiv (k + 1) (Sum.inl j.castSucc) := by
      have hc' : c = paigeEquiv k (Sum.inl j) := (paigeEquiv k).symm_apply_eq.mp h
      ext; simp [hc']
    cases row with
    | inl i =>
      simp only [submatrix_apply, id_eq, interleaveMat_apply_inl]
      rw [hc, Equiv.symm_apply_apply, h]; simp [firstCols_apply]
    | inr i =>
      simp only [submatrix_apply, id_eq, interleaveMat_apply_inr]
      rw [hc, Equiv.symm_apply_apply, h]
  | inr j =>
    have hc : Fin.castLE (Nat.mul_le_mul_left 2 (Nat.le_succ k)) c =
        paigeEquiv (k + 1) (Sum.inr j.castSucc) := by
      have hc' : c = paigeEquiv k (Sum.inr j) := (paigeEquiv k).symm_apply_eq.mp h
      ext; simp [hc']
    cases row with
    | inl i =>
      simp only [submatrix_apply, id_eq, interleaveMat_apply_inl]
      rw [hc, Equiv.symm_apply_apply, h]
    | inr i =>
      simp only [submatrix_apply, id_eq, interleaveMat_apply_inr]
      rw [hc, Equiv.symm_apply_apply, h]; simp [firstCols_apply]

/-- Interleaving factorization: `diag(V, U) * P_k = interleaveMat V U`. -/
theorem fromBlocks_mul_paigeMatrix {I J R : Type*} {k : ℕ}
    [Semiring R] (V : Matrix I (Fin k) R) (U : Matrix J (Fin k) R) :
    Matrix.fromBlocks V 0 0 U * paigeMatrix k R = interleaveMat V U := by
  ext row c
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((paigeEquiv k).symm c) fun x hx ↦ by
    simp [paigeMatrix, show paigeEquiv k x ≠ c from
      fun e ↦ hx ((paigeEquiv k).eq_symm_apply.mpr e)]]
  cases h : (paigeEquiv k).symm c with
  | inl j =>
    have hc : paigeEquiv k (Sum.inl j) = c := ((paigeEquiv k).symm_apply_eq.mp h).symm
    cases row <;> simp [h, hc]
  | inr j =>
    have hc : paigeEquiv k (Sum.inr j) = c := ((paigeEquiv k).symm_apply_eq.mp h).symm
    cases row <;> simp [h, hc]

/-- If `V` and `U` have unitary columns, then `interleaveMat V U` has unitary columns. -/
theorem interleaveMat_isUnitaryCols {I J R : Type*} {k : ℕ} [Fintype I] [Fintype J]
    [Semiring R] [StarRing R] {V : Matrix I (Fin k) R} {U : Matrix J (Fin k) R}
    (hV : V.IsUnitaryCols) (hU : U.IsUnitaryCols) :
    (interleaveMat V U).IsUnitaryCols := by
  rw [← fromBlocks_mul_paigeMatrix V U]
  refine IsUnitaryCols.mul ?_ (paigeMatrix_isUnitaryCols k R)
  rw [isUnitaryCols_iff, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [isUnitaryCols_iff.mp hV, isUnitaryCols_iff.mp hU, fromBlocks_one]

/-- Conversely, if `interleaveMat V U` has unitary columns, then both `V` and `U` do. -/
theorem isUnitaryCols_of_interleaveMat {I J R : Type*} {k : ℕ} [Fintype I] [Fintype J]
    [Semiring R] [StarRing R] {V : Matrix I (Fin k) R} {U : Matrix J (Fin k) R}
    (hW : (interleaveMat V U).IsUnitaryCols) :
    V.IsUnitaryCols ∧ U.IsUnitaryCols := by
  have hP' : ((paigeMatrix k R)ᴴ).IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_conjTranspose]; exact paigeMatrix_mul_conjTranspose k R
  have h1 : (Matrix.fromBlocks V 0 0 U : Matrix (I ⊕ J) (Fin k ⊕ Fin k) R).IsUnitaryCols := by
    have hmul := IsUnitaryCols.mul hW hP'
    simpa only [← fromBlocks_mul_paigeMatrix V U, Matrix.mul_assoc,
      paigeMatrix_mul_conjTranspose, Matrix.mul_one] using hmul
  rw [isUnitaryCols_iff, fromBlocks_conjTranspose, fromBlocks_multiply] at h1
  simp only [conjTranspose_zero, Matrix.mul_zero, add_zero, zero_add] at h1
  refine ⟨isUnitaryCols_iff.mpr ?_, isUnitaryCols_iff.mpr ?_⟩
  · ext i j; simpa [Matrix.one_apply] using congr_fun (congr_fun h1 (Sum.inl i)) (Sum.inl j)
  · ext i j; simpa [Matrix.one_apply] using congr_fun (congr_fun h1 (Sum.inr i)) (Sum.inr j)

/-- `2 × 2` block matrix obtained by interleaving `H` and `F` into `[[0, H_{ij}], [F_{ij}, 0]]`. -/
def blockHessenberg {m k : ℕ} {R : Type*} [Zero R]
    (H F : Matrix (Fin m) (Fin k) R) : Matrix (Fin (2 * m)) (Fin (2 * k)) R :=
  Matrix.of fun r c ↦ match (paigeEquiv m).symm r, (paigeEquiv k).symm c with
    | Sum.inl i, Sum.inr j => H i j
    | Sum.inr i, Sum.inl j => F i j
    | _, _ => 0

/-- Definitional expansion of `Matrix.blockHessenberg`. -/
theorem blockHessenberg_def {m k : ℕ} {R : Type*} [Zero R]
    (H F : Matrix (Fin m) (Fin k) R) :
    blockHessenberg H F = Matrix.of fun r c ↦
      match (paigeEquiv m).symm r, (paigeEquiv k).symm c with
        | Sum.inl i, Sum.inr j => H i j
        | Sum.inr i, Sum.inl j => F i j
        | _, _ => 0 := rfl

/-- Entrywise formula for `Matrix.blockHessenberg`. -/
@[simp, grind =]
theorem blockHessenberg_apply {m k : ℕ} {R : Type*} [Zero R]
    (H F : Matrix (Fin m) (Fin k) R) (r : Fin (2 * m)) (c : Fin (2 * k)) :
    blockHessenberg H F r c = match (paigeEquiv m).symm r, (paigeEquiv k).symm c with
      | Sum.inl i, Sum.inr j => H i j
      | Sum.inr i, Sum.inl j => F i j
      | _, _ => 0 := rfl

/-- Regularized diagonal shift `blockRegShift m k lam mu` placing `lam` at `(2j, 2j)` and
`mu` at `(2j + 1, 2j + 1)` for `j < min m k`. -/
def blockRegShift {R : Type*} [Zero R] (m k : ℕ) (lam mu : R) :
    Matrix (Fin (2 * m)) (Fin (2 * k)) R :=
  Matrix.of fun r c ↦ match (paigeEquiv m).symm r, (paigeEquiv k).symm c with
    | Sum.inl i, Sum.inl j => if (i : ℕ) = (j : ℕ) then lam else 0
    | Sum.inr i, Sum.inr j => if (i : ℕ) = (j : ℕ) then mu else 0
    | _, _ => 0

/-- Definitional expansion of `Matrix.blockRegShift`. -/
theorem blockRegShift_def {R : Type*} [Zero R] (m k : ℕ) (lam mu : R) :
    blockRegShift m k lam mu = Matrix.of fun r c ↦
      match (paigeEquiv m).symm r, (paigeEquiv k).symm c with
        | Sum.inl i, Sum.inl j => if (i : ℕ) = (j : ℕ) then lam else 0
        | Sum.inr i, Sum.inr j => if (i : ℕ) = (j : ℕ) then mu else 0
        | _, _ => 0 := rfl

/-- Entrywise formula for `Matrix.blockRegShift`. -/
@[simp, grind =]
theorem blockRegShift_apply {R : Type*} [Zero R] (m k : ℕ) (lam mu : R)
    (r : Fin (2 * m)) (c : Fin (2 * k)) :
    blockRegShift m k lam mu r c = match (paigeEquiv m).symm r, (paigeEquiv k).symm c with
      | Sum.inl i, Sum.inl j => if (i : ℕ) = (j : ℕ) then lam else 0
      | Sum.inr i, Sum.inr j => if (i : ℕ) = (j : ℕ) then mu else 0
      | _, _ => 0 := rfl

private lemma paigeMatrix_conjTranspose_mul_fromBlocks_aux {m k : ℕ} {R : Type*}
    [Semiring R] [StarRing R] (D₁ D₂ H F : Matrix (Fin m) (Fin k) R) :
    (paigeMatrix m R)ᴴ * Matrix.fromBlocks D₁ H F D₂ * paigeMatrix k R =
      Matrix.of fun r c ↦ match (paigeEquiv m).symm r, (paigeEquiv k).symm c with
        | Sum.inl i, Sum.inl j => D₁ i j
        | Sum.inl i, Sum.inr j => H i j
        | Sum.inr i, Sum.inl j => F i j
        | Sum.inr i, Sum.inr j => D₂ i j := by
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((paigeEquiv k).symm c) fun x hx ↦ by
    simp [paigeMatrix, show paigeEquiv k x ≠ c from
      fun e ↦ hx ((paigeEquiv k).eq_symm_apply.mpr e)]]
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((paigeEquiv m).symm r) fun x hx ↦ by
    simp [paigeMatrix, show paigeEquiv m x ≠ r from
      fun e ↦ hx ((paigeEquiv m).eq_symm_apply.mpr e)]]
  simp only [paigeMatrix_apply, conjTranspose_apply, Equiv.apply_symm_apply, ↓reduceIte,
    star_one, one_mul, mul_one, Matrix.of_apply]
  cases h1 : (paigeEquiv m).symm r <;> cases h2 : (paigeEquiv k).symm c <;> simp

/-- Paige conjugation of an off-diagonal block matrix `[[0, H], [F, 0]]` equals
`blockHessenberg H F`. -/
theorem paigeMatrix_conjTranspose_mul_fromBlocks_offDiag {m k : ℕ} {R : Type*}
    [Semiring R] [StarRing R] (H F : Matrix (Fin m) (Fin k) R) :
    (paigeMatrix m R)ᴴ * Matrix.fromBlocks 0 H F 0 * paigeMatrix k R = blockHessenberg H F := by
  rw [paigeMatrix_conjTranspose_mul_fromBlocks_aux]
  ext r c; cases h1 : (paigeEquiv m).symm r <;> cases h2 : (paigeEquiv k).symm c <;> simp [h1, h2]

/-- Paige conjugation of a square regularized block matrix `[[lam • 1, H], [F, mu • 1]]` equals
`blockHessenberg H F + blockRegShift k k lam mu`. -/
theorem paigeMatrix_conjTranspose_mul_fromBlocks_reg {k : ℕ} {R : Type*}
    [Semiring R] [StarRing R] (lam mu : R) (H F : Matrix (Fin k) (Fin k) R) :
    (paigeMatrix k R)ᴴ * Matrix.fromBlocks (lam • 1) H F (mu • 1) * paigeMatrix k R =
      blockHessenberg H F + blockRegShift k k lam mu := by
  rw [paigeMatrix_conjTranspose_mul_fromBlocks_aux]
  ext r c
  cases h1 : (paigeEquiv k).symm r with
  | inl i => cases h2 : (paigeEquiv k).symm c with
    | inl j => simp [h1, h2, Matrix.one_apply, Fin.ext_iff]
    | inr j => simp [h1, h2]
  | inr i => cases h2 : (paigeEquiv k).symm c with
    | inl j => simp [h1, h2]
    | inr j => simp [h1, h2, Matrix.one_apply, Fin.ext_iff]

/-- Rectangular Paige conjugation with `lam • E` and `mu • E` (`E_{ij} = δ_{ij}`) equals
`blockHessenberg H F + blockRegShift m k lam mu`. -/
theorem paigeMatrix_conjTranspose_mul_fromBlocks_rectReg {m k : ℕ} {R : Type*}
    [Semiring R] [StarRing R] (lam mu : R) (H F : Matrix (Fin m) (Fin k) R) :
    let E : Matrix (Fin m) (Fin k) R := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    (paigeMatrix m R)ᴴ * Matrix.fromBlocks (lam • E) H F (mu • E) * paigeMatrix k R =
      blockHessenberg H F + blockRegShift m k lam mu := by
  intro E
  rw [paigeMatrix_conjTranspose_mul_fromBlocks_aux]
  ext r c
  cases h1 : (paigeEquiv m).symm r with
  | inl i => cases h2 : (paigeEquiv k).symm c with
    | inl j => simp [E, h1, h2]
    | inr j => simp [h1, h2]
  | inr i => cases h2 : (paigeEquiv k).symm c with
    | inl j => simp [h1, h2]
    | inr j => simp [E, h1, h2]

end PaigeInterleaving

section BlockArnoldi

section BlockUpperHessenbergDefs

/-- A matrix `M : Matrix (Fin (p * m)) (Fin (p * k)) R` is *`p`-block upper-Hessenberg* if every
entry strictly below the first block subdiagonal (`(j : ℕ) / p + 1 < (i : ℕ) / p`) vanishes. -/
def IsBlockUpperHessenberg {m k : ℕ} {R : Type*} [Zero R] (p : ℕ)
    (M : Matrix (Fin (p * m)) (Fin (p * k)) R) : Prop :=
  ∀ (i : Fin (p * m)) (j : Fin (p * k)), (j : ℕ) / p + 1 < (i : ℕ) / p → M i j = 0

/-- Definitional expansion of `Matrix.IsBlockUpperHessenberg`. -/
theorem isBlockUpperHessenberg_def {m k : ℕ} {R : Type*} [Zero R] (p : ℕ)
    (M : Matrix (Fin (p * m)) (Fin (p * k)) R) :
    M.IsBlockUpperHessenberg p ↔
      ∀ (i : Fin (p * m)) (j : Fin (p * k)), (j : ℕ) / p + 1 < (i : ℕ) / p → M i j = 0 := Iff.rfl

/-- Simplification characterization of `Matrix.IsBlockUpperHessenberg`. -/
@[simp, grind =]
theorem isBlockUpperHessenberg_iff {m k : ℕ} {R : Type*} [Zero R] {p : ℕ}
    {M : Matrix (Fin (p * m)) (Fin (p * k)) R} :
    M.IsBlockUpperHessenberg p ↔
      ∀ (i : Fin (p * m)) (j : Fin (p * k)), (j : ℕ) / p + 1 < (i : ℕ) / p → M i j = 0 := Iff.rfl

/-- If `H, F` are rectangular upper-Hessenberg, then
`blockHessenberg H F + blockRegShift (k + 1) k lam mu` is `2`-block upper-Hessenberg. -/
theorem isBlockUpperHessenberg_two_blockHessenberg_add {k : ℕ} {R : Type*} [AddZeroClass R]
    (lam mu : R) {H F : Matrix (Fin (k + 1)) (Fin k) R}
    (hH : H.IsRectUpperHessenberg) (hF : F.IsRectUpperHessenberg) :
    (blockHessenberg H F + blockRegShift (k + 1) k lam mu).IsBlockUpperHessenberg 2 := by
  intro r c hrc
  rw [Matrix.add_apply, blockHessenberg_apply, blockRegShift_apply]
  have h1 : ∀ i : Fin (k + 1), (paigeEquiv (k + 1)).symm r = Sum.inl i →
      (i : ℕ) = (r : ℕ) / 2 := fun i hi ↦ by
    have hr := (paigeEquiv (k + 1)).symm_apply_eq.mp hi; rw [hr]; simp
  have h2 : ∀ i : Fin (k + 1), (paigeEquiv (k + 1)).symm r = Sum.inr i →
      (i : ℕ) = (r : ℕ) / 2 := fun i hi ↦ by
    have hr := (paigeEquiv (k + 1)).symm_apply_eq.mp hi; rw [hr]; simp; omega
  have h3 : ∀ j : Fin k, (paigeEquiv k).symm c = Sum.inl j → (j : ℕ) = (c : ℕ) / 2 := fun j hj ↦ by
    have hc := (paigeEquiv k).symm_apply_eq.mp hj; rw [hc]; simp
  have h4 : ∀ j : Fin k, (paigeEquiv k).symm c = Sum.inr j → (j : ℕ) = (c : ℕ) / 2 := fun j hj ↦ by
    have hc := (paigeEquiv k).symm_apply_eq.mp hj; rw [hc]; simp; omega
  cases hr : (paigeEquiv (k + 1)).symm r with
  | inl i => cases hc : (paigeEquiv k).symm c with
    | inl j =>
      have hne : (i : ℕ) ≠ (j : ℕ) := by rw [h1 i hr, h3 j hc]; omega
      simp [hne]
    | inr j =>
      have hlt : (j : ℕ) + 1 < (i : ℕ) := by rw [h1 i hr, h4 j hc]; exact hrc
      dsimp only; rw [(isRectUpperHessenberg_iff.mp hH) i j hlt, zero_add]
  | inr i => cases hc : (paigeEquiv k).symm c with
    | inl j =>
      have hlt : (j : ℕ) + 1 < (i : ℕ) := by rw [h2 i hr, h3 j hc]; exact hrc
      dsimp only; rw [(isRectUpperHessenberg_iff.mp hF) i j hlt, zero_add]
    | inr j =>
      have hne : (i : ℕ) ≠ (j : ℕ) := by rw [h2 i hr, h4 j hc]; omega
      simp [hne]

/-- A `k`-step `p`-block Arnoldi decomposition of `K : Matrix I I R`: unitary columns `W` of
width `p * (k + 1)`, `p`-block upper-Hessenberg `G`, and `K * W_k = W * G` where `W_k` denotes
the leading `p * k` columns of `W`. -/
def IsBlockArnoldi {I : Type*} {k : ℕ} {R : Type*} [Fintype I] [Semiring R] [StarRing R]
    (p : ℕ) (K : Matrix I I R) (W : Matrix I (Fin (p * (k + 1))) R)
    (G : Matrix (Fin (p * (k + 1))) (Fin (p * k)) R) : Prop :=
  W.IsUnitaryCols ∧ G.IsBlockUpperHessenberg p ∧
    K * (W.submatrix id (Fin.castLE (Nat.mul_le_mul_left p (Nat.le_succ k)))) = W * G

/-- Definitional expansion of `Matrix.IsBlockArnoldi`. -/
theorem isBlockArnoldi_def {I : Type*} {p k : ℕ} {R : Type*} [Fintype I] [Semiring R] [StarRing R]
    (K : Matrix I I R) (W : Matrix I (Fin (p * (k + 1))) R)
    (G : Matrix (Fin (p * (k + 1))) (Fin (p * k)) R) :
    IsBlockArnoldi p K W G ↔ W.IsUnitaryCols ∧ G.IsBlockUpperHessenberg p ∧
      K * (W.submatrix id (Fin.castLE (Nat.mul_le_mul_left p (Nat.le_succ k)))) = W * G := Iff.rfl

/-- Simplification characterization of `Matrix.IsBlockArnoldi`. -/
@[simp, grind =]
theorem isBlockArnoldi_iff {I : Type*} {p k : ℕ} {R : Type*} [Fintype I] [Semiring R] [StarRing R]
    {K : Matrix I I R} {W : Matrix I (Fin (p * (k + 1))) R}
    {G : Matrix (Fin (p * (k + 1))) (Fin (p * k)) R} :
    IsBlockArnoldi p K W G ↔ W.IsUnitaryCols ∧ G.IsBlockUpperHessenberg p ∧
      K * (W.submatrix id (Fin.castLE (Nat.mul_le_mul_left p (Nat.le_succ k)))) = W * G := Iff.rfl

/-- Galerkin compression `Wᴴ * K * W_k = G` for a `p`-block Arnoldi decomposition. -/
theorem IsBlockArnoldi.conjTranspose_mul_mul {I : Type*} {p k : ℕ} {R : Type*}
    [Fintype I] [Semiring R] [StarRing R] {K : Matrix I I R}
    {W : Matrix I (Fin (p * (k + 1))) R} {G : Matrix (Fin (p * (k + 1))) (Fin (p * k)) R}
    (h : IsBlockArnoldi p K W G) :
    Wᴴ * K * (W.submatrix id (Fin.castLE (Nat.mul_le_mul_left p (Nat.le_succ k)))) = G := by
  rw [Matrix.mul_assoc, h.2.2, ← Matrix.mul_assoc, isUnitaryCols_iff.mp h.1, Matrix.one_mul]

end BlockUpperHessenbergDefs

section BlockArnoldiEquivalence

private lemma mul_rectEye_eq_firstCols {I R : Type*} {k : ℕ} [Semiring R]
    (V : Matrix I (Fin (k + 1)) R) :
    V * (Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦
      if (i : ℕ) = (j : ℕ) then (1 : R) else 0) = V.firstCols := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single j.castSucc fun l hl ↦ by
    have hne : (l : ℕ) ≠ (j : ℕ) := fun e ↦ hl (Fin.ext (by simpa using e))
    simp [hne]]
  simp [firstCols_apply]

private lemma blockArnoldi_interleave_lhs_rhs {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommSemiring R] [StarRing R]
    (lam mu : R) (A : Matrix I J R) (B : Matrix J I R)
    (V : Matrix I (Fin (k + 1)) R) (U : Matrix J (Fin (k + 1)) R)
    (H F : Matrix (Fin (k + 1)) (Fin k) R) :
    let K := Matrix.fromBlocks (lam • (1 : Matrix I I R)) A B (mu • (1 : Matrix J J R))
    let W := interleaveMat V U
    let G := blockHessenberg H F + blockRegShift (k + 1) k lam mu
    (K * (W.submatrix id (Fin.castLE (Nat.mul_le_mul_left 2 (Nat.le_succ k)))) =
      Matrix.fromBlocks (lam • V.firstCols) (A * U.firstCols)
        (B * V.firstCols) (mu • U.firstCols) * paigeMatrix k R) ∧
    (W * G = Matrix.fromBlocks (lam • V.firstCols) (V * H)
        (U * F) (mu • U.firstCols) * paigeMatrix k R) := by
  intro K W G
  refine ⟨?_, ?_⟩
  · rw [interleaveMat_submatrix_eq_firstCols, ← fromBlocks_mul_paigeMatrix V.firstCols U.firstCols,
      ← Matrix.mul_assoc, fromBlocks_multiply]
    simp [Matrix.smul_mul]
  · let E : Matrix (Fin (k + 1)) (Fin k) R :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    have hG : G = (paigeMatrix (k + 1) R)ᴴ *
        Matrix.fromBlocks (lam • E) H F (mu • E) * paigeMatrix k R :=
      (paigeMatrix_conjTranspose_mul_fromBlocks_rectReg lam mu H F).symm
    calc W * G
        = (Matrix.fromBlocks V 0 0 U * paigeMatrix (k + 1) R) *
            ((paigeMatrix (k + 1) R)ᴴ * Matrix.fromBlocks (lam • E) H F (mu • E) *
              paigeMatrix k R) := by rw [fromBlocks_mul_paigeMatrix, hG]
      _ = Matrix.fromBlocks V 0 0 U *
            (paigeMatrix (k + 1) R * (paigeMatrix (k + 1) R)ᴴ) *
            Matrix.fromBlocks (lam • E) H F (mu • E) * paigeMatrix k R := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.fromBlocks V 0 0 U * Matrix.fromBlocks (lam • E) H F (mu • E) *
            paigeMatrix k R := by
          rw [paigeMatrix_mul_conjTranspose, Matrix.mul_one]
      _ = Matrix.fromBlocks (lam • V.firstCols) (V * H)
            (U * F) (mu • U.firstCols) * paigeMatrix k R := by
          rw [fromBlocks_multiply]
          simp only [Matrix.mul_smul, Matrix.zero_mul, smul_zero, add_zero, zero_add]
          rw [show V * E = V.firstCols from mul_rectEye_eq_firstCols V,
            show U * E = U.firstCols from mul_rectEye_eq_firstCols U]

/-- Forward block-Arnoldi realization: every `(k + 1) × k` rectangular coupled orthogonal Hessenberg
decomposition yields a regularized `2`-block Arnoldi decomposition of
`[[lam • 1, A], [B, mu • 1]]`. -/
theorem IsRectCoupledHessenberg.isBlockArnoldi {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommSemiring R] [StarRing R]
    (lam mu : R) {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin (k + 1)) R} {U : Matrix J (Fin (k + 1)) R}
    {H F : Matrix (Fin (k + 1)) (Fin k) R} (h : IsRectCoupledHessenberg A B V U H F) :
    IsBlockArnoldi 2 (Matrix.fromBlocks (lam • (1 : Matrix I I R)) A B (mu • (1 : Matrix J J R)))
      (interleaveMat V U) (blockHessenberg H F + blockRegShift (k + 1) k lam mu) := by
  have hh := isRectCoupledHessenberg_iff.mp h
  have heq := blockArnoldi_interleave_lhs_rhs lam mu A B V U H F
  refine ⟨interleaveMat_isUnitaryCols hh.1 hh.2.1,
    isBlockUpperHessenberg_two_blockHessenberg_add lam mu hh.2.2.1 hh.2.2.2.1, ?_⟩
  rw [heq.1, heq.2, hh.2.2.2.2.1, hh.2.2.2.2.2]

/-- **Two-way equivalence** between rectangular coupled orthogonal Hessenberg decompositions of
`(A, B)` and regularized `2`-block Arnoldi decompositions of `[[lam • 1, A], [B, mu • 1]]` with
interleaved basis `interleaveMat V U`. -/
theorem isBlockArnoldi_interleaveMat_iff_isRectCoupledHessenberg {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommSemiring R] [StarRing R]
    (lam mu : R) (A : Matrix I J R) (B : Matrix J I R)
    (V : Matrix I (Fin (k + 1)) R) (U : Matrix J (Fin (k + 1)) R)
    (H F : Matrix (Fin (k + 1)) (Fin k) R) :
    IsBlockArnoldi 2 (Matrix.fromBlocks (lam • (1 : Matrix I I R)) A B (mu • (1 : Matrix J J R)))
      (interleaveMat V U) (blockHessenberg H F + blockRegShift (k + 1) k lam mu) ↔
      IsRectCoupledHessenberg A B V U H F := by
  refine ⟨fun hBA ↦ ?_, fun h ↦ IsRectCoupledHessenberg.isBlockArnoldi lam mu h⟩
  have ⟨hV, hU⟩ := isUnitaryCols_of_interleaveMat hBA.1
  have hH : H.IsRectUpperHessenberg := isRectUpperHessenberg_iff.mpr fun i j hij ↦ by
    have hz := hBA.2.1 (paigeEquiv (k + 1) (Sum.inl i)) (paigeEquiv k (Sum.inr j))
      (by simp; omega)
    simpa [paigeEquiv_inl, paigeEquiv_inr] using hz
  have hF : F.IsRectUpperHessenberg := isRectUpperHessenberg_iff.mpr fun i j hij ↦ by
    have hz := hBA.2.1 (paigeEquiv (k + 1) (Sum.inr i)) (paigeEquiv k (Sum.inl j))
      (by simp; omega)
    simpa [paigeEquiv_inl, paigeEquiv_inr] using hz
  have heq := blockArnoldi_interleave_lhs_rhs lam mu A B V U H F
  have hmul : Matrix.fromBlocks (lam • V.firstCols) (A * U.firstCols)
        (B * V.firstCols) (mu • U.firstCols) =
      Matrix.fromBlocks (lam • V.firstCols) (V * H) (U * F) (mu • U.firstCols) := by
    have h1 : Matrix.fromBlocks (lam • V.firstCols) (A * U.firstCols)
          (B * V.firstCols) (mu • U.firstCols) * paigeMatrix k R =
        Matrix.fromBlocks (lam • V.firstCols) (V * H)
          (U * F) (mu • U.firstCols) * paigeMatrix k R := by
      rw [← heq.1, ← heq.2]; exact hBA.2.2
    have h2 := congr_arg (· * (paigeMatrix k R)ᴴ) h1
    simpa only [Matrix.mul_assoc, paigeMatrix_mul_conjTranspose, Matrix.mul_one] using h2
  refine ⟨hV, hU, hH, hF, ?_, ?_⟩
  · ext i j; exact congr_fun (congr_fun hmul (Sum.inl i)) (Sum.inr j)
  · ext i j; exact congr_fun (congr_fun hmul (Sum.inr i)) (Sum.inl j)

/-- Automatic block checkerboard sparsity of any matrix `G` satisfying
`K * (interleaveMat V U)_k = interleaveMat V U * G` when `V, U` have unitary columns. -/
theorem sparsity_of_mul_interleaveMat_eq {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommSemiring R] [StarRing R]
    (lam mu : R) (A : Matrix I J R) (B : Matrix J I R)
    {V : Matrix I (Fin (k + 1)) R} {U : Matrix J (Fin (k + 1)) R}
    (hV : V.IsUnitaryCols) (hU : U.IsUnitaryCols)
    {G : Matrix (Fin (2 * (k + 1))) (Fin (2 * k)) R}
    (hKG : Matrix.fromBlocks (lam • (1 : Matrix I I R)) A B (mu • (1 : Matrix J J R)) *
        ((interleaveMat V U).submatrix id (Fin.castLE (Nat.mul_le_mul_left 2 (Nat.le_succ k)))) =
      interleaveMat V U * G) :
    G = blockHessenberg (Vᴴ * A * U.firstCols) (Uᴴ * B * V.firstCols) +
      blockRegShift (k + 1) k lam mu := by
  have hW : (interleaveMat V U).IsUnitaryCols := interleaveMat_isUnitaryCols hV hU
  have hVV : Vᴴ * V.firstCols =
      Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦ if (i : ℕ) = (j : ℕ) then (1 : R) else 0 := by
    ext i j
    have hVV' := isUnitaryCols_iff.mp hV
    simpa [Matrix.mul_apply, firstCols_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun hVV' i) j.castSucc
  have hUU : Uᴴ * U.firstCols =
      Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦ if (i : ℕ) = (j : ℕ) then (1 : R) else 0 := by
    ext i j
    have hUU' := isUnitaryCols_iff.mp hU
    simpa [Matrix.mul_apply, firstCols_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun hUU' i) j.castSucc
  calc G = (interleaveMat V U)ᴴ *
        (Matrix.fromBlocks (lam • (1 : Matrix I I R)) A B (mu • (1 : Matrix J J R)) *
          ((interleaveMat V U).submatrix id
            (Fin.castLE (Nat.mul_le_mul_left 2 (Nat.le_succ k))))) := by
        rw [hKG, ← Matrix.mul_assoc, isUnitaryCols_iff.mp hW, Matrix.one_mul]
    _ = (paigeMatrix (k + 1) R)ᴴ *
          ((Matrix.fromBlocks Vᴴ 0 0 Uᴴ *
            Matrix.fromBlocks (lam • (1 : Matrix I I R)) A B (mu • (1 : Matrix J J R))) *
            Matrix.fromBlocks V.firstCols 0 0 U.firstCols) * paigeMatrix k R := by
        rw [interleaveMat_submatrix_eq_firstCols, ← fromBlocks_mul_paigeMatrix V U,
          ← fromBlocks_mul_paigeMatrix V.firstCols U.firstCols, conjTranspose_mul,
          fromBlocks_conjTranspose]
        simp only [conjTranspose_zero, Matrix.mul_assoc]
    _ = (paigeMatrix (k + 1) R)ᴴ *
          Matrix.fromBlocks (lam • (Vᴴ * V.firstCols)) (Vᴴ * A * U.firstCols)
            (Uᴴ * B * V.firstCols) (mu • (Uᴴ * U.firstCols)) * paigeMatrix k R := by
        rw [fromBlocks_multiply, fromBlocks_multiply]
        simp [Matrix.mul_smul, Matrix.smul_mul]
    _ = blockHessenberg (Vᴴ * A * U.firstCols) (Uᴴ * B * V.firstCols) +
          blockRegShift (k + 1) k lam mu := by
        rw [hVV, hUU]
        exact paigeMatrix_conjTranspose_mul_fromBlocks_rectReg lam mu _ _

end BlockArnoldiEquivalence

section ResidualAndKrylov

/-- Exact linear residual factorization `rhs - K *ᵥ (W_k *ᵥ y) = W *ᵥ (z₀ - G *ᵥ y)` when
`rhs = W *ᵥ z₀` and `IsBlockArnoldi p K W G`. -/
theorem IsBlockArnoldi.linearResidual_eq {I : Type*} {p k : ℕ} {R : Type*}
    [Fintype I] [CommRing R] [StarRing R] {K : Matrix I I R}
    {W : Matrix I (Fin (p * (k + 1))) R} {G : Matrix (Fin (p * (k + 1))) (Fin (p * k)) R}
    (h : IsBlockArnoldi p K W G) (z₀ : Fin (p * (k + 1)) → R) (y : Fin (p * k) → R) :
    W *ᵥ z₀ - K *ᵥ ((W.submatrix id (Fin.castLE (Nat.mul_le_mul_left p (Nat.le_succ k)))) *ᵥ y) =
      W *ᵥ (z₀ - G *ᵥ y) := by
  rw [mulVec_sub, mulVec_mulVec, h.2.2, ← mulVec_mulVec]

/-- Any matrix with unitary columns preserves the Euclidean 2-norm: `‖W *ᵥ u‖₂ = ‖u‖₂`. -/
theorem IsUnitaryCols.norm_toLp_mulVec {I J 𝕜 : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [RCLike 𝕜] {W : Matrix I J 𝕜} (hW : W.IsUnitaryCols) (u : J → 𝕜) :
    ‖WithLp.toLp 2 (W *ᵥ u)‖ = ‖WithLp.toLp 2 u‖ := by
  have hre' : ∀ z : 𝕜, RCLike.re (star z * z) = ‖z‖ ^ 2 := fun z ↦ by
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hsq : ‖WithLp.toLp 2 (W *ᵥ u)‖ ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 := by
    have hdot : dotProduct (star (W *ᵥ u)) (W *ᵥ u) = dotProduct (star u) u := by
      calc dotProduct (star (W *ᵥ u)) (W *ᵥ u)
          = dotProduct (star u ᵥ* Wᴴ) (W *ᵥ u) := by rw [star_mulVec]
        _ = dotProduct (star u) (Wᴴ *ᵥ (W *ᵥ u)) := (dotProduct_mulVec _ _ _).symm
        _ = dotProduct (star u) u := by rw [mulVec_mulVec, isUnitaryCols_iff.mp hW, one_mulVec]
    have hre := congr_arg RCLike.re hdot
    simp only [dotProduct, map_sum, Pi.star_apply] at hre
    have hreL : (∑ x, RCLike.re (star ((W *ᵥ u) x) * (W *ᵥ u) x)) = ∑ x, ‖(W *ᵥ u) x‖ ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ hre' _
    have hreR : (∑ x, RCLike.re (star (u x) * u x)) = ∑ x, ‖u x‖ ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ hre' _
    rw [hreL, hreR] at hre
    simpa [EuclideanSpace.norm_sq_eq] using hre
  nlinarith [norm_nonneg (WithLp.toLp 2 (W *ᵥ u)), norm_nonneg (WithLp.toLp 2 u),
    sq_nonneg (‖WithLp.toLp 2 (W *ᵥ u)‖ - ‖WithLp.toLp 2 u‖)]

/-- Euclidean norm reduction for block Arnoldi:
`‖W z₀ - K W_k y‖₂ = ‖z₀ - G y‖₂`. -/
theorem IsBlockArnoldi.norm_linearResidual_eq {I : Type*} {p k : ℕ} {𝕜 : Type*}
    [Fintype I] [DecidableEq I] [RCLike 𝕜] {K : Matrix I I 𝕜}
    {W : Matrix I (Fin (p * (k + 1))) 𝕜} {G : Matrix (Fin (p * (k + 1))) (Fin (p * k)) 𝕜}
    (h : IsBlockArnoldi p K W G) (z₀ : Fin (p * (k + 1)) → 𝕜) (y : Fin (p * k) → 𝕜) :
    ‖WithLp.toLp 2 (W *ᵥ z₀) - K.toEuclideanLin
        (WithLp.toLp 2 ((W.submatrix id (Fin.castLE (Nat.mul_le_mul_left p (Nat.le_succ k)))) *ᵥ
          y))‖ =
      ‖WithLp.toLp 2 z₀ - G.toEuclideanLin (WithLp.toLp 2 y)‖ := by
  have h1 : WithLp.toLp 2 (W *ᵥ z₀) - K.toEuclideanLin
      (WithLp.toLp 2 ((W.submatrix id (Fin.castLE (Nat.mul_le_mul_left p (Nat.le_succ k)))) *ᵥ
        y)) =
      WithLp.toLp 2 (W *ᵥ (z₀ - G *ᵥ y)) := by
    ext i
    simp [toLpLin_apply, ← IsBlockArnoldi.linearResidual_eq h z₀ y]
  have h2 : WithLp.toLp 2 z₀ - G.toEuclideanLin (WithLp.toLp 2 y) =
      WithLp.toLp 2 (z₀ - G *ᵥ y) := by
    ext i; simp [toLpLin_apply]
  rw [h1, h2, h.1.norm_toLp_mulVec]

/-- Optimality transfer between the full `I × I` residual minimization and the projected
`(p * (k + 1)) × (p * k)` least-squares problem. -/
theorem IsBlockArnoldi.forall_norm_linearResidual_le_iff_isLeastSquaresSol {I : Type*}
    {p k : ℕ} {𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜] {K : Matrix I I 𝕜}
    {W : Matrix I (Fin (p * (k + 1))) 𝕜} {G : Matrix (Fin (p * (k + 1))) (Fin (p * k)) 𝕜}
    (h : IsBlockArnoldi p K W G) (z₀ : Fin (p * (k + 1)) → 𝕜)
    (yStar : EuclideanSpace 𝕜 (Fin (p * k))) :
    (∀ y : EuclideanSpace 𝕜 (Fin (p * k)),
      ‖WithLp.toLp 2 (W *ᵥ z₀) - K.toEuclideanLin (WithLp.toLp 2
        ((W.submatrix id (Fin.castLE (Nat.mul_le_mul_left p (Nat.le_succ k)))) *ᵥ yStar.ofLp))‖ ≤
      ‖WithLp.toLp 2 (W *ᵥ z₀) - K.toEuclideanLin (WithLp.toLp 2
        ((W.submatrix id (Fin.castLE (Nat.mul_le_mul_left p (Nat.le_succ k)))) *ᵥ y.ofLp))‖) ↔
    (∀ y : EuclideanSpace 𝕜 (Fin (p * k)),
      ‖WithLp.toLp 2 z₀ - G.toEuclideanLin yStar‖ ≤
        ‖WithLp.toLp 2 z₀ - G.toEuclideanLin y‖) := by
  simp only [IsBlockArnoldi.norm_linearResidual_eq h]

/-- **Block-Krylov containment**: for any `k`-step coupled orthogonal Hessenberg decomposition
with `0 < k`, the single-vector order-`k` Krylov subspace generated by
`K = [[lam • 1, A], [B, mu • 1]]` and `Sum.elim (β • V.col 0) (γ • U.col 0)` is contained in
`LinearMap.range (interleaveMat V U).mulVecLin`. -/
theorem IsCoupledHessenberg.krylovSubspace_le_range_interleaveMat {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommSemiring R] [StarRing R]
    (lam mu β γ : R) {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin k) R} {U : Matrix J (Fin k) R} {H F : Matrix (Fin k) (Fin k) R}
    {h_next : R} {v_next : I → R} {f_next : R} {u_next : J → R}
    (h : IsCoupledHessenberg A B V U H F h_next v_next f_next u_next) (hk : 0 < k) :
    let K := Matrix.fromBlocks (lam • (1 : Matrix I I R)) A B (mu • (1 : Matrix J J R))
    let rhs : I ⊕ J → R := Sum.elim (β • V.col ⟨0, hk⟩) (γ • U.col ⟨0, hk⟩)
    Module.End.krylovSubspace K.mulVecLin rhs k ≤
      LinearMap.range (interleaveMat V U).mulVecLin := by
  intro K rhs
  have hmem_range : ∀ (c_v c_u : Fin k → R),
      Sum.elim (V *ᵥ c_v) (U *ᵥ c_u) ∈ LinearMap.range (interleaveMat V U).mulVecLin := by
    intro c_v c_u
    refine ⟨(paigeMatrix k R)ᴴ *ᵥ Sum.elim c_v c_u, ?_⟩
    change interleaveMat V U *ᵥ ((paigeMatrix k R)ᴴ *ᵥ Sum.elim c_v c_u) = _
    rw [mulVec_mulVec, ← fromBlocks_mul_paigeMatrix V U, Matrix.mul_assoc,
      paigeMatrix_mul_conjTranspose, Matrix.mul_one]
    ext (i | j) <;> simp [fromBlocks_mulVec]
  have hinv : ∀ m : ℕ, m < k → ∃ (c_v c_u : Fin k → R),
      (∀ r : Fin k, m < (r : ℕ) → c_v r = 0 ∧ c_u r = 0) ∧
      (K.mulVecLin ^ m) rhs = Sum.elim (V *ᵥ c_v) (U *ᵥ c_u) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Pi.single ⟨0, hk⟩ β, Pi.single ⟨0, hk⟩ γ, fun r hr ↦ ?_, ?_⟩
      · have hne : r ≠ ⟨0, hk⟩ := fun e ↦ by rw [e] at hr; exact Nat.not_lt_zero _ hr
        simp [Pi.single_eq_of_ne hne]
      · simp only [pow_zero, one_apply_eq_self, rhs]
        ext (i | j) <;> simp [col_apply]
    | succ m ih =>
      intro hm1
      obtain ⟨c_v, c_u, hsupp, heq⟩ := ih (Nat.lt_of_succ_lt hm1)
      have hkm : m < k - 1 := by omega
      have hcv_last : c_v ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ = 0 :=
        (hsupp ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ hkm).1
      have hcu_last : c_u ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ = 0 :=
        (hsupp ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ hkm).2
      have hAU_c : A *ᵥ (U *ᵥ c_u) = V *ᵥ (H *ᵥ c_u) := by
        rw [mulVec_mulVec, h.2.2.2.2.2.2.1, dite_eq_left_of_eq_true (eq_true hk),
          add_mulVec, smul_mulVec, ← mulVec_mulVec]
        have hrem : vecMulVec v_next (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) *ᵥ c_u = 0 := by
          ext i
          rw [mulVec, dotProduct, Finset.sum_eq_single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
            (fun r _ hr ↦ by simp [vecMulVec_apply, Pi.single_eq_of_ne hr])
            (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
          simp [vecMulVec_apply, hcu_last]
        rw [hrem, smul_zero, add_zero]
      have hBV_c : B *ᵥ (V *ᵥ c_v) = U *ᵥ (F *ᵥ c_v) := by
        rw [mulVec_mulVec, h.2.2.2.2.2.2.2, dite_eq_left_of_eq_true (eq_true hk),
          add_mulVec, smul_mulVec, ← mulVec_mulVec]
        have hrem : vecMulVec u_next (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) *ᵥ c_v = 0 := by
          ext j
          rw [mulVec, dotProduct, Finset.sum_eq_single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
            (fun r _ hr ↦ by simp [vecMulVec_apply, Pi.single_eq_of_ne hr])
            (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
          simp [vecMulVec_apply, hcv_last]
        rw [hrem, smul_zero, add_zero]
      refine ⟨lam • c_v + H *ᵥ c_u, F *ᵥ c_v + mu • c_u, fun r hr ↦ ?_, ?_⟩
      · have hzero : ∀ (X : Matrix (Fin k) (Fin k) R) (c : Fin k → R), X.IsUpperHessenberg →
            (∀ s : Fin k, m < (s : ℕ) → c s = 0) → (X *ᵥ c) r = 0 := fun X c hX hc ↦ by
          rw [mulVec, dotProduct]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          by_cases hs : m < (s : ℕ)
          · rw [hc s hs, mul_zero]
          · rw [(isUpperHessenberg_fin_iff.mp hX) r s (by omega), zero_mul]
        have hcr : m < (r : ℕ) := lt_trans (Nat.lt_succ_self m) hr
        simp [hsupp r hcr, hzero H c_u h.2.2.1 (fun s hs ↦ (hsupp s hs).2),
          hzero F c_v h.2.2.2.1 (fun s hs ↦ (hsupp s hs).1)]
      · rw [pow_succ', mul_apply_eq_comp, heq]
        change K *ᵥ Sum.elim (V *ᵥ c_v) (U *ᵥ c_u) = _
        rw [show K *ᵥ Sum.elim (V *ᵥ c_v) (U *ᵥ c_u) =
            Sum.elim ((lam • (1 : Matrix I I R)) *ᵥ (V *ᵥ c_v) + A *ᵥ (U *ᵥ c_u))
              (B *ᵥ (V *ᵥ c_v) + (mu • (1 : Matrix J J R)) *ᵥ (U *ᵥ c_u)) by
            ext (i | j) <;> simp [K, fromBlocks_mulVec],
          smul_mulVec, one_mulVec, smul_mulVec, one_mulVec, hAU_c, hBV_c,
          mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨c_v, c_u, -, heq⟩ := hinv m hm
  change (K.mulVecLin ^ m) rhs ∈ LinearMap.range (interleaveMat V U).mulVecLin
  rw [heq]; exact hmem_range c_v c_u

/-- **Residual domination over single-vector Krylov spaces**: if `r₀ = rhs - K x₀` equals
`Sum.elim (β • V.col 0) (γ • U.col 0)`, then the block-Arnoldi least-squares residual over
`x₀ + range (W_k)` is at most `‖rhs - K x‖₂` for every `x ∈ x₀ + K_k(K, r₀)`. -/
theorem IsRectCoupledHessenberg.norm_linearResidual_le_of_mem_krylovSubspace
    {I J 𝕜 : Type*} {k : ℕ} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [RCLike 𝕜]
    (lam mu β γ : 𝕜) {A : Matrix I J 𝕜} {B : Matrix J I 𝕜}
    {V : Matrix I (Fin (k + 1)) 𝕜} {U : Matrix J (Fin (k + 1)) 𝕜}
    {H F : Matrix (Fin (k + 1)) (Fin k) 𝕜} (h : IsRectCoupledHessenberg A B V U H F)
    (hk : 0 < k) (rhs x₀ : EuclideanSpace 𝕜 (I ⊕ J))
    (hr₀ : (rhs - (Matrix.fromBlocks (lam • (1 : Matrix I I 𝕜)) A B
        (mu • (1 : Matrix J J 𝕜))).toEuclideanLin x₀).ofLp =
      Sum.elim (β • V.col 0) (γ • U.col 0))
    {yStar : EuclideanSpace 𝕜 (Fin (2 * k))}
    (hyStar : ∀ y : EuclideanSpace 𝕜 (Fin (2 * k)),
      ‖WithLp.toLp 2 (β • Pi.single 0 1 + γ • Pi.single 1 1) -
        (blockHessenberg H F + blockRegShift (k + 1) k lam mu).toEuclideanLin yStar‖ ≤
      ‖WithLp.toLp 2 (β • Pi.single 0 1 + γ • Pi.single 1 1) -
        (blockHessenberg H F + blockRegShift (k + 1) k lam mu).toEuclideanLin y‖)
    {x : EuclideanSpace 𝕜 (I ⊕ J)}
    (hx : x - x₀ ∈ Module.End.krylovSubspace
      (Matrix.fromBlocks (lam • (1 : Matrix I I 𝕜)) A B (mu • (1 : Matrix J J 𝕜))).toEuclideanLin
      (rhs - (Matrix.fromBlocks (lam • (1 : Matrix I I 𝕜)) A B
        (mu • (1 : Matrix J J 𝕜))).toEuclideanLin x₀) k) :
    ‖rhs - (Matrix.fromBlocks (lam • (1 : Matrix I I 𝕜)) A B
        (mu • (1 : Matrix J J 𝕜))).toEuclideanLin
      (x₀ + WithLp.toLp 2 (interleaveMat V.firstCols U.firstCols *ᵥ yStar.ofLp))‖ ≤
    ‖rhs - (Matrix.fromBlocks (lam • (1 : Matrix I I 𝕜)) A B
        (mu • (1 : Matrix J J 𝕜))).toEuclideanLin x‖ := by
  let K := Matrix.fromBlocks (lam • (1 : Matrix I I 𝕜)) A B (mu • (1 : Matrix J J 𝕜))
  let W := interleaveMat V U
  let Wk := interleaveMat V.firstCols U.firstCols
  let G := blockHessenberg H F + blockRegShift (k + 1) k lam mu
  let z₀ : Fin (2 * (k + 1)) → 𝕜 := β • Pi.single 0 1 + γ • Pi.single 1 1
  have hBA : IsBlockArnoldi 2 K W G := h.isBlockArnoldi lam mu
  have hWz₀ : W *ᵥ z₀ = (rhs - K.toEuclideanLin x₀).ofLp := by
    rw [hr₀]
    have h0 : paigeEquiv (k + 1) (Sum.inl ⟨0, Nat.succ_pos k⟩) = 0 := rfl
    have h1 : paigeEquiv (k + 1) (Sum.inr ⟨0, Nat.succ_pos k⟩) = 1 := rfl
    have hsym0 : (paigeEquiv (k + 1)).symm 0 = Sum.inl ⟨0, Nat.succ_pos k⟩ := by
      rw [← h0, Equiv.symm_apply_apply]
    have hsym1 : (paigeEquiv (k + 1)).symm 1 = Sum.inr ⟨0, Nat.succ_pos k⟩ := by
      rw [← h1, Equiv.symm_apply_apply]
    ext (i | j)
    · rw [mulVec, dotProduct, Finset.sum_eq_single 0 (fun c _ hc ↦ by
        by_cases hc1 : c = 1
        · subst hc1; simp [W, interleaveMat_apply_inl, hsym1]
        · simp [z₀, Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hc1])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      simp [z₀, W, interleaveMat_apply_inl, hsym0, col_apply, mul_comm]
    · rw [mulVec, dotProduct, Finset.sum_eq_single 1 (fun c _ hc ↦ by
        by_cases hc0 : c = 0
        · subst hc0; simp [W, interleaveMat_apply_inr, hsym0]
        · simp [z₀, Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hc0])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      simp [z₀, W, interleaveMat_apply_inr, hsym1, col_apply, mul_comm]
  have hx_ofLp : (x - x₀).ofLp ∈ Module.End.krylovSubspace K.mulVecLin
      (Sum.elim (β • V.col 0) (γ • U.col 0)) k := by
    rw [Module.End.krylovSubspace_def] at hx ⊢
    rw [Submodule.mem_span_image_iff_exists_fun] at hx ⊢
    rcases hx with ⟨s, hs, c, hsum⟩
    refine ⟨s, hs, c, ?_⟩
    have hpow : ∀ m : ℕ, ((K.toEuclideanLin ^ m) (rhs - K.toEuclideanLin x₀)).ofLp =
        (K.mulVecLin ^ m) (Sum.elim (β • V.col 0) (γ • U.col 0)) := fun m ↦ by
      induction m with
      | zero => simpa using hr₀
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change (K.toEuclideanLin ((K.toEuclideanLin ^ m) (rhs - K.toEuclideanLin x₀))).ofLp = _
        rw [toLpLin_apply, WithLp.ofLp_toLp, ihm]; rfl
    have hofLp_sum : ∀ t : Finset s,
        (∑ i ∈ t, c i • (K.toEuclideanLin ^ (i : ℕ)) (rhs - K.toEuclideanLin x₀)).ofLp =
          ∑ i ∈ t, c i • (K.mulVecLin ^ (i : ℕ)) (Sum.elim (β • V.col 0) (γ • U.col 0)) := by
      intro t
      induction t using Finset.induction with
      | empty => rfl
      | insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← hpow (a : ℕ), ← ih]
        ext idx; rfl
    rw [← hofLp_sum Finset.univ, hsum]
  have hle_k : Module.End.krylovSubspace K.mulVecLin
      (Sum.elim (β • V.col 0) (γ • U.col 0)) k ≤ LinearMap.range Wk.mulVecLin := by
    have hv0 : V.firstCols.col ⟨0, hk⟩ = V.col 0 := by ext i; simp [col_apply, firstCols_apply]
    have hu0 : U.firstCols.col ⟨0, hk⟩ = U.col 0 := by ext j; simp [col_apply, firstCols_apply]
    have hle' := h.isCoupledHessenberg.krylovSubspace_le_range_interleaveMat lam mu β γ hk
    simpa [Wk, hv0, hu0] using hle'
  obtain ⟨y, hy⟩ := hle_k hx_ofLp
  have hhy : x - x₀ = WithLp.toLp 2 (Wk *ᵥ y) := by ext i; exact (congr_fun hy i).symm
  have hopt := (hBA.forall_norm_linearResidual_le_iff_isLeastSquaresSol z₀ yStar).mpr hyStar
    (WithLp.toLp 2 y)
  have hWk_sub : W.submatrix id (Fin.castLE (Nat.mul_le_mul_left 2 (Nat.le_succ k))) = Wk :=
    interleaveMat_submatrix_eq_firstCols V U
  rw [hWk_sub] at hopt
  have hL : WithLp.toLp 2 (W *ᵥ z₀) - K.toEuclideanLin (WithLp.toLp 2 (Wk *ᵥ yStar.ofLp)) =
      rhs - K.toEuclideanLin (x₀ + WithLp.toLp 2 (Wk *ᵥ yStar.ofLp)) := by
    rw [map_add, hWz₀]; ext i; simp [sub_sub]
  have hR : WithLp.toLp 2 (W *ᵥ z₀) - K.toEuclideanLin (WithLp.toLp 2 (Wk *ᵥ y)) =
      rhs - K.toEuclideanLin x := by
    rw [← hhy, map_sub, hWz₀]; ext i; simp
  rw [← hL, ← hR]
  simpa using hopt

/-- **Comparison against GMRES**: under `IsUnit K` and `r₀ = Sum.elim (β • V.col 0) (γ • U.col 0)`,
the `2`-block Arnoldi least-squares iterate dominates `K.gmresIterate rhs x₀ k`. -/
theorem IsRectCoupledHessenberg.norm_linearResidual_le_norm_sub_gmresIterate
    {I J 𝕜 : Type*} {k : ℕ} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [RCLike 𝕜]
    (lam mu β γ : 𝕜) {A : Matrix I J 𝕜} {B : Matrix J I 𝕜}
    {V : Matrix I (Fin (k + 1)) 𝕜} {U : Matrix J (Fin (k + 1)) 𝕜}
    {H F : Matrix (Fin (k + 1)) (Fin k) 𝕜} (h : IsRectCoupledHessenberg A B V U H F)
    (hk : 0 < k)
    (hK : IsUnit (Matrix.fromBlocks (lam • (1 : Matrix I I 𝕜)) A B (mu • (1 : Matrix J J 𝕜))))
    (rhs x₀ : EuclideanSpace 𝕜 (I ⊕ J))
    (hr₀ : (rhs - (Matrix.fromBlocks (lam • (1 : Matrix I I 𝕜)) A B
        (mu • (1 : Matrix J J 𝕜))).toEuclideanLin x₀).ofLp =
      Sum.elim (β • V.col 0) (γ • U.col 0))
    {yStar : EuclideanSpace 𝕜 (Fin (2 * k))}
    (hyStar : ∀ y : EuclideanSpace 𝕜 (Fin (2 * k)),
      ‖WithLp.toLp 2 (β • Pi.single 0 1 + γ • Pi.single 1 1) -
        (blockHessenberg H F + blockRegShift (k + 1) k lam mu).toEuclideanLin yStar‖ ≤
      ‖WithLp.toLp 2 (β • Pi.single 0 1 + γ • Pi.single 1 1) -
        (blockHessenberg H F + blockRegShift (k + 1) k lam mu).toEuclideanLin y‖) :
    ‖rhs - (Matrix.fromBlocks (lam • (1 : Matrix I I 𝕜)) A B
        (mu • (1 : Matrix J J 𝕜))).toEuclideanLin
      (x₀ + WithLp.toLp 2 (interleaveMat V.firstCols U.firstCols *ᵥ yStar.ofLp))‖ ≤
    ‖rhs - (Matrix.fromBlocks (lam • (1 : Matrix I I 𝕜)) A B
        (mu • (1 : Matrix J J 𝕜))).toEuclideanLin
      ((Matrix.fromBlocks (lam • (1 : Matrix I I 𝕜)) A B
        (mu • (1 : Matrix J J 𝕜))).gmresIterate rhs x₀ k)‖ :=
  h.norm_linearResidual_le_of_mem_krylovSubspace lam mu β γ hk rhs x₀ hr₀ hyStar
    (gmresIterate_sub_mem_krylovSubspace hK rhs x₀ k)

end ResidualAndKrylov

section BlockArnoldiWitnesses

/-- Positive and negative `[Nontrivial]` witnesses for `Matrix.IsBlockUpperHessenberg` on
`Fin 4` (`p = 1`) and `Fin 6` (`p = 2`). -/
theorem exists_isBlockUpperHessenberg_and_not_fin_four :
    ((∃ M : Matrix (Fin (1 * 4)) (Fin (1 * 4)) ℝ, M.IsBlockUpperHessenberg 1 ∧ M ≠ 0) ∧
     (∃ M : Matrix (Fin (1 * 4)) (Fin (1 * 4)) ℝ, ¬ M.IsBlockUpperHessenberg 1)) ∧
    ((∃ M : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℝ, M.IsBlockUpperHessenberg 2 ∧ M ≠ 0) ∧
     (∃ M : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℝ, ¬ M.IsBlockUpperHessenberg 2)) := by
  refine ⟨⟨⟨1, fun i j hij ↦ by simp [show i ≠ j by intro e; subst e; omega],
      one_ne_zero⟩,
    ⟨Matrix.single 2 0 1, fun h ↦ by have h20 := h 2 0 (by decide); simp at h20⟩⟩,
    ⟨⟨1, fun i j hij ↦ by simp [show i ≠ j by intro e; subst e; omega],
      one_ne_zero⟩,
    ⟨Matrix.single 4 0 1, fun h ↦ by have h40 := h 4 0 (by decide); simp at h40⟩⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for `Matrix.IsBlockArnoldi` on
`Fin 2 ⊕ Fin 2`. -/
theorem exists_isBlockArnoldi_and_not_fin_two :
    (∃ (K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
        (W : Matrix (Fin 2 ⊕ Fin 2) (Fin (2 * 2)) ℝ)
        (G : Matrix (Fin (2 * 2)) (Fin (2 * 1)) ℝ),
      K ≠ 0 ∧ G ≠ 0 ∧ IsBlockArnoldi 2 K W G) ∧
    (∃ (K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
        (W : Matrix (Fin 2 ⊕ Fin 2) (Fin (2 * 2)) ℝ)
        (G : Matrix (Fin (2 * 2)) (Fin (2 * 1)) ℝ),
      ¬ IsBlockArnoldi 2 K W G) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 6], ![7, 8]]
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![3]]
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![5], ![7]]
  have hcs : (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 := rfl
  have hRCH : IsRectCoupledHessenberg A B 1 1 H F := by
    refine ⟨isUnitaryCols_one, isUnitaryCols_one, ?_, ?_, ?_, ?_⟩
    · rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, H, Matrix.mul_apply, firstCols_apply, Matrix.one_apply, hcs]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, F, Matrix.mul_apply, firstCols_apply, Matrix.one_apply, hcs]
  let K := Matrix.fromBlocks ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) A B
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let W := interleaveMat (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let G := blockHessenberg H F + blockRegShift 2 1 (1 : ℝ) 2
  have hBA : IsBlockArnoldi 2 K W G := hRCH.isBlockArnoldi 1 2
  have hKne : K ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inl 0); simp [K] at h00
  have hGne : G ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    have hsy0 : (paigeEquiv 2).symm 0 = Sum.inl 0 := rfl
    have hsy0' : (paigeEquiv 1).symm 0 = Sum.inl 0 := rfl
    simp [G, hsy0, hsy0'] at h00
  exact ⟨⟨K, W, G, hKne, hGne, hBA⟩, ⟨K, 0, G, fun h ↦ not_isUnitaryCols_zero h.1⟩⟩

/-- Concrete strict Krylov containment (`K_1(K, rhs) < range W_1`) and strict block-Arnoldi vs
single-vector GMRES residual gap (`7 / 10 < 5 / 7`) on `Fin 2 ⊕ Fin 2`. -/
theorem exists_blockArnoldi_strict_krylov_containment_fin_two :
    ∃ (K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (W₁ : Matrix (Fin 2 ⊕ Fin 2) (Fin (2 * 1)) ℝ)
      (rhs : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (yStar : EuclideanSpace ℝ (Fin (2 * 1))),
      IsUnit K ∧
      Module.End.krylovSubspace K.mulVecLin rhs.ofLp 1 < LinearMap.range W₁.mulVecLin ∧
      ‖rhs - K.toEuclideanLin (WithLp.toLp 2 (W₁ *ᵥ yStar.ofLp))‖ ^ 2 <
        ‖rhs - K.toEuclideanLin (K.gmresIterate rhs 0 1)‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let K := Matrix.fromBlocks ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) A B
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let W₁ := interleaveMat (1 : Matrix (Fin 2) (Fin 2) ℝ).firstCols
    (1 : Matrix (Fin 2) (Fin 2) ℝ).firstCols
  let rhs : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    WithLp.toLp 2 (Sum.elim (Pi.single 0 1) (Pi.single 0 1))
  let yStar : EuclideanSpace ℝ (Fin (2 * 1)) := WithLp.toLp 2 ![(1 / 2 : ℝ), 2 / 5]
  have hcs : (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 := rfl
  have hsy0 : (paigeEquiv 1).symm 0 = Sum.inl 0 := rfl
  have hsy1 : (paigeEquiv 1).symm 1 = Sum.inr 0 := rfl
  have hRCH : IsRectCoupledHessenberg A B 1 1 H F := by
    refine ⟨isUnitaryCols_one, isUnitaryCols_one, ?_, ?_, ?_, ?_⟩
    · rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, H, Matrix.mul_apply, firstCols_apply, Matrix.one_apply, hcs]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, F, Matrix.mul_apply, firstCols_apply, Matrix.one_apply, hcs]
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (Fin.castSucc 0) = 1 := rfl
  have h11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Fin.castSucc 0) = 0 := by simp
  have hKdet : K.det = 4 := by
    let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
    rw [← Matrix.det_reindex_self e]
    have hs0 : e.symm 0 = Sum.inl 0 := rfl
    have hs1 : e.symm 1 = Sum.inl 1 := rfl
    have hs2 : e.symm 2 = Sum.inr 0 := rfl
    have hs3 : e.symm 3 = Sum.inr 1 := rfl
    have hK' : Matrix.reindex e e K =
        Matrix.of ![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 0, 2, 0], ![1, 0, 0, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e, K, A, B, hs0, hs1, hs2, hs3]
    rw [hK', Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three]; norm_num
  have hKunit : IsUnit K := K.isUnit_iff_isUnit_det.mpr (by rw [hKdet]; norm_num)
  have hle : Module.End.krylovSubspace K.mulVecLin rhs.ofLp 1 ≤ LinearMap.range W₁.mulVecLin := by
    have hle' := hRCH.isCoupledHessenberg.krylovSubspace_le_range_interleaveMat 1 2 1 1 Nat.one_pos
    have hcol0 : (1 : Matrix (Fin 2) (Fin 2) ℝ).firstCols.col 0 = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [col_apply, firstCols_apply, h10, h11]
    simpa [K, W₁, rhs, hcol0] using hle'
  have hstrict : Module.End.krylovSubspace K.mulVecLin rhs.ofLp 1 <
      LinearMap.range W₁.mulVecLin := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    let w : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (Pi.single 0 1) (Pi.single 0 (-1))
    have hw_in : w ∈ LinearMap.range W₁.mulVecLin := by
      refine ⟨![1, -1], ?_⟩
      change W₁ *ᵥ ![1, -1] = w
      ext (i | i) <;> fin_cases i <;>
        simp [W₁, w, mulVec, dotProduct, Fin.sum_univ_two, firstCols_apply, hsy0, hsy1, h10, h11]
    rw [← heq, Module.End.krylovSubspace_one, Submodule.mem_span_singleton] at hw_in
    obtain ⟨t, ht⟩ := hw_in
    have htop := congr_fun ht (Sum.inl 0)
    have hbot := congr_fun ht (Sum.inr 0)
    simp [w, rhs] at htop hbot; linarith
  have hBA_norm : ‖rhs - K.toEuclideanLin (WithLp.toLp 2 (W₁ *ᵥ yStar.ofLp))‖ ^ 2 = 7 / 10 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hs : (∑ i : Fin 2 ⊕ Fin 2,
        ‖(rhs - K.toEuclideanLin (WithLp.toLp 2 (W₁ *ᵥ yStar.ofLp))).ofLp i‖ ^ 2) =
        7 / 10 := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, PiLp.sub_apply, toLpLin_apply,
        Real.norm_eq_abs, sq_abs]
      have hl0 : (rhs.ofLp (Sum.inl 0) - (K *ᵥ (W₁ *ᵥ yStar.ofLp)) (Sum.inl 0)) = 1 / 2 := by
        simp [rhs, K, W₁, yStar, A, B, mulVec, dotProduct, firstCols_apply,
          Fin.sum_univ_two, hsy0, hsy1, h10, h11]; norm_num
      have hl1 : (rhs.ofLp (Sum.inl 1) - (K *ᵥ (W₁ *ᵥ yStar.ofLp)) (Sum.inl 1)) = -(2 / 5) := by
        simp [rhs, K, W₁, yStar, A, B, mulVec, dotProduct, firstCols_apply,
          Fin.sum_univ_two, hsy0, hsy1, h10, h11]
      have hr0 : (rhs.ofLp (Sum.inr 0) - (K *ᵥ (W₁ *ᵥ yStar.ofLp)) (Sum.inr 0)) = 1 / 5 := by
        simp [rhs, K, W₁, yStar, A, B, mulVec, dotProduct, firstCols_apply,
          Fin.sum_univ_two, hsy0, hsy1, h10, h11]; norm_num
      have hr1 : (rhs.ofLp (Sum.inr 1) - (K *ᵥ (W₁ *ᵥ yStar.ofLp)) (Sum.inr 1)) = -(1 / 2) := by
        simp [rhs, K, W₁, yStar, A, B, mulVec, dotProduct, firstCols_apply,
          Fin.sum_univ_two, hsy0, hsy1, h10, h11]
      change _ ^ 2 + _ ^ 2 + (_ ^ 2 + _ ^ 2) = 7 / 10
      rw [hl0, hl1, hr0, hr1]; norm_num
    simpa using hs
  have hGMRES_lb : (5 / 7 : ℝ) ≤ ‖rhs - K.toEuclideanLin (K.gmresIterate rhs 0 1)‖ ^ 2 := by
    have hmem := gmresIterate_sub_mem_krylovSubspace hKunit rhs 0 1
    rw [sub_zero, show rhs - K.toEuclideanLin 0 = rhs by simp,
      Module.End.krylovSubspace_one, Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    rw [← ht, EuclideanSpace.norm_sq_eq]
    have hl0 : (rhs.ofLp (Sum.inl 0) - t * (K *ᵥ rhs.ofLp) (Sum.inl 0)) = 1 - t := by
      simp [rhs, K, A, B, mulVec, dotProduct, Fin.sum_univ_two]
    have hl1 : (rhs.ofLp (Sum.inl 1) - t * (K *ᵥ rhs.ofLp) (Sum.inl 1)) = -t := by
      simp [rhs, K, A, B, mulVec, dotProduct, Fin.sum_univ_two]
    have hr0 : (rhs.ofLp (Sum.inr 0) - t * (K *ᵥ rhs.ofLp) (Sum.inr 0)) = 1 - 2 * t := by
      simp [rhs, K, A, B, mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hr1 : (rhs.ofLp (Sum.inr 1) - t * (K *ᵥ rhs.ofLp) (Sum.inr 1)) = -t := by
      simp [rhs, K, A, B, mulVec, dotProduct, Fin.sum_univ_two]
    have hs : (∑ i : Fin 2 ⊕ Fin 2, ‖(rhs - K.toEuclideanLin (t • rhs)).ofLp i‖ ^ 2) =
        7 * t ^ 2 - 6 * t + 2 := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, PiLp.sub_apply, map_smul,
        toLpLin_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      rw [hl0, hl1, hr0, hr1]; ring
    rw [hs]
    nlinarith [sq_nonneg (7 * t - 3)]
  refine ⟨K, W₁, rhs, yStar, hKunit, hstrict, ?_⟩
  linarith

end BlockArnoldiWitnesses

end BlockArnoldi

end Matrix
