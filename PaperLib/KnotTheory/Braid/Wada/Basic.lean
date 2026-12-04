module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# The Wada Matrix Representation of the Braid Group

Wada's representation of the braid group `TauCeti.BraidGroup n` arises from Wada's faithful
action on the free group `F_n` by taking Fox Jacobian matrices and applying the alternating
abelianization homomorphism `x_k ↦ t` (for `k` even, 0-based) and `x_k ↦ t⁻¹` (for `k` odd,
0-based). This module constructs the resulting `n × n` matrix representation
`PaperLib.KnotTheory.wada` over an arbitrary ring `R` and unit `t : Rˣ`, specializing to
Laurent polynomials `ℤ[T;T⁻¹]` at `t = T`.

Concretely, the elementary braid `TauCeti.BraidGroup.sigma i` is mapped to the matrix that acts
as the identity outside the two strands `i` and `i + 1` it crosses, and equals
`!![1 + ε, ε ^ 2; -1, 1 - ε]` on them, where `ε = wadaGenParam t i` is `t` for even `i` and
`t⁻¹` for odd `i`. Just as for `TauCeti.KnotTheory.burau`, every elementary Wada matrix is a
**rank-one** perturbation of the identity:
`wadaMatrix t i = 1 - vecMulVec (wadaCol (wadaGenParam t i : R) i)`
`  (wadaRow (wadaGenParam t i : R) i)`,
where `wadaCol ε i = -ε • e i + e (i + 1)` and `wadaRow ε i = e i + ε • e (i + 1)`.
Here the self-pairing vanishes (`wadaRow ε i ⬝ᵥ wadaCol ε i = 0 = (-1 : R) + 1`), so the matrix
is unipotent-like (`(wadaMatrix t i - 1) ^ 2 = 0`), has determinant `1`, and has inverse
`1 + vecMulVec u v`. Because consecutive generators invert `ε`
(`wadaGenParam t i * wadaGenParam t (i + 1) = 1`), adjacent row-column pairings satisfy
`v_i ⬝ᵥ u_j = -1` and `v_j ⬝ᵥ u_i = 1`, so the braid and distant commutation relations follow
directly from `TauCeti.one_sub_vecMulVec_braid` and `TauCeti.one_sub_vecMulVec_mul_comm`.

Every Wada matrix fixes the alternating column vector `wadaAltCol t` (`k ↦ 1` for even `k`,
`-t⁻¹` for odd `k`) on the right and the alternating row vector `wadaAltRow t` (`k ↦ 1` for even
`k`, `t` for odd `k`) on the left, so `wada (n + 1) t b - 1` is singular for every braid `b`
(`PaperLib.KnotTheory.det_wada_sub_one`), and every entry of both invariant vectors is a unit.
Finally, adding an uncrossed top strand via `TauCeti.BraidGroup.strandIncl` preserves the
old-strand block and fixes the new strand.

## Main declarations

- **Rank-one vectors and elementary matrices**: `PaperLib.KnotTheory.wadaGenParam`,
  `PaperLib.KnotTheory.wadaCol`, `PaperLib.KnotTheory.wadaRow`, `PaperLib.KnotTheory.wadaMatrix`,
  `PaperLib.KnotTheory.wadaRow_dotProduct_wadaCol_self`,
  `PaperLib.KnotTheory.wadaRow_dotProduct_wadaCol_of_succ`,
  `PaperLib.KnotTheory.wadaRow_dotProduct_wadaCol_of_succ_rev`,
  `PaperLib.KnotTheory.wadaRow_dotProduct_wadaCol_of_not_adjacent`,
  `PaperLib.KnotTheory.wadaMatrix_ne_one`, `PaperLib.KnotTheory.wadaMatrix_mul_comm`,
  `PaperLib.KnotTheory.wadaMatrix_braid`, `PaperLib.KnotTheory.det_wadaMatrix`,
  `PaperLib.KnotTheory.wadaMatrix_sub_one_sq`.
- **The Wada representation**: `PaperLib.KnotTheory.wadaGL`, `PaperLib.KnotTheory.inv_wadaMatrix`,
  `PaperLib.KnotTheory.wada`, `PaperLib.KnotTheory.wada_sigma`, `PaperLib.KnotTheory.det_wada`,
  `PaperLib.KnotTheory.map_wada`, `PaperLib.KnotTheory.map_coe_wada`,
  `PaperLib.KnotTheory.coe_wada_two_sigma_zpow`.
- **Invariant alternating vectors and strand inclusion**: `PaperLib.KnotTheory.wadaAltCol`,
  `PaperLib.KnotTheory.wadaAltRow`, `PaperLib.KnotTheory.wadaMatrix_mulVec_alt`,
  `PaperLib.KnotTheory.vecMul_wadaMatrix_alt`, `PaperLib.KnotTheory.wada_mulVec_alt`,
  `PaperLib.KnotTheory.vecMul_wada_alt`, `PaperLib.KnotTheory.wada_sub_one_mulVec_alt`,
  `PaperLib.KnotTheory.alt_vecMul_wada_sub_one`, `PaperLib.KnotTheory.det_wada_sub_one`,
  `PaperLib.KnotTheory.isUnit_wadaAltCol`, `PaperLib.KnotTheory.isUnit_wadaAltRow`,
  `PaperLib.KnotTheory.col_wada_strandIncl_last`,
  `PaperLib.KnotTheory.submatrix_wada_strandIncl`.
-/

public section

open Matrix

namespace PaperLib.KnotTheory

open TauCeti

variable {R : Type*} {n : ℕ}

section Ring

variable [Ring R]

/-! ### Alternating generator parameter and rank-one vectors -/

/-- The alternating generator parameter for Wada's representation: `t` at even `0`-based indices
and `t⁻¹` at odd `0`-based indices. -/
def wadaGenParam (t : Rˣ) (i : ℕ) : Rˣ :=
  if i % 2 = 0 then t else t⁻¹

/-- Defining formula for `wadaGenParam`. -/
theorem wadaGenParam_def (t : Rˣ) (i : ℕ) :
    wadaGenParam t i = if i % 2 = 0 then t else t⁻¹ := (rfl)

/-- At index `0`, the alternating Wada parameter is `t`. -/
@[simp, grind =] theorem wadaGenParam_zero (t : Rˣ) : wadaGenParam t 0 = t := by
  rw [wadaGenParam_def]; simp

/-- At index `1`, the alternating Wada parameter is `t⁻¹`. -/
@[grind =] theorem wadaGenParam_one (t : Rˣ) : wadaGenParam t 1 = t⁻¹ := by
  rw [wadaGenParam_def]; simp

/-- Shifting the index by `1` inverts the alternating Wada parameter. -/
@[simp, grind =] theorem wadaGenParam_add_one (t : Rˣ) (i : ℕ) :
    wadaGenParam t (i + 1) = (wadaGenParam t i)⁻¹ := by
  rw [wadaGenParam_def, wadaGenParam_def]
  obtain h | h := Nat.mod_two_eq_zero_or_one i <;> simp [Nat.add_mod, h]

/-- Adjacent alternating Wada parameters multiply to `1`. -/
theorem wadaGenParam_mul_succ (t : Rˣ) (i : ℕ) :
    wadaGenParam t i * wadaGenParam t (i + 1) = 1 := by
  rw [wadaGenParam_add_one, mul_inv_cancel]

/-- The column vector `-ε • e i + e (i + 1)` indexed by the strands, where `i` and `i + 1` are
the two strands crossed by `TauCeti.BraidGroup.sigma i`. -/
def wadaCol (ε : R) (i : Fin (n - 1)) : Fin n → R :=
  Pi.single (BraidGroup.strand i) (-ε) + Pi.single (BraidGroup.strandSucc i) 1

/-- Defining formula for `wadaCol`. -/
theorem wadaCol_def (ε : R) (i : Fin (n - 1)) :
    wadaCol ε i = Pi.single (BraidGroup.strand i) (-ε) + Pi.single (BraidGroup.strandSucc i) 1 :=
  (rfl)

/-- The row vector `e i + ε • e (i + 1)` indexed by the strands, where `i` and `i + 1` are the
two strands crossed by `TauCeti.BraidGroup.sigma i`. -/
def wadaRow (ε : R) (i : Fin (n - 1)) : Fin n → R :=
  Pi.single (BraidGroup.strand i) 1 + Pi.single (BraidGroup.strandSucc i) ε

/-- Defining formula for `wadaRow`. -/
theorem wadaRow_def (ε : R) (i : Fin (n - 1)) :
    wadaRow ε i = Pi.single (BraidGroup.strand i) 1 + Pi.single (BraidGroup.strandSucc i) ε := (rfl)

/-- The entries of the Wada column vector. -/
theorem wadaCol_apply (ε : R) (i : Fin (n - 1)) (k : Fin n) :
    wadaCol ε i k = (if k = BraidGroup.strand i then -ε else 0) +
      (if k = BraidGroup.strandSucc i then 1 else 0) := by
  simp [wadaCol_def, Pi.single_apply]

/-- The entries of the Wada row vector. -/
theorem wadaRow_apply (ε : R) (i : Fin (n - 1)) (k : Fin n) :
    wadaRow ε i k = (if k = BraidGroup.strand i then 1 else 0) +
      (if k = BraidGroup.strandSucc i then ε else 0) := by
  simp [wadaRow_def, Pi.single_apply]

/-- Value of `wadaCol ε i` at the lower crossed strand `strand i`. -/
@[simp] theorem wadaCol_strand (ε : R) (i : Fin (n - 1)) :
    wadaCol ε i (BraidGroup.strand i) = -ε := by
  simp [wadaCol_apply, BraidGroup.strand_ne_strandSucc i]

/-- Value of `wadaCol ε i` at the upper crossed strand `strandSucc i`. -/
@[simp] theorem wadaCol_strandSucc (ε : R) (i : Fin (n - 1)) :
    wadaCol ε i (BraidGroup.strandSucc i) = 1 := by
  simp [wadaCol_apply, (BraidGroup.strand_ne_strandSucc i).symm]

/-- Value of `wadaRow ε i` at the lower crossed strand `strand i`. -/
@[simp] theorem wadaRow_strand (ε : R) (i : Fin (n - 1)) :
    wadaRow ε i (BraidGroup.strand i) = 1 := by
  simp [wadaRow_apply, BraidGroup.strand_ne_strandSucc i]

/-- Value of `wadaRow ε i` at the upper crossed strand `strandSucc i`. -/
@[simp] theorem wadaRow_strandSucc (ε : R) (i : Fin (n - 1)) :
    wadaRow ε i (BraidGroup.strandSucc i) = ε := by
  simp [wadaRow_apply, (BraidGroup.strand_ne_strandSucc i).symm]

private theorem wadaCol_apply_of_ne (ε : R) (i : Fin (n - 1)) {k : Fin n}
    (h : k ≠ BraidGroup.strand i) (h' : k ≠ BraidGroup.strandSucc i) : wadaCol ε i k = 0 := by
  simp [wadaCol_apply, h, h']

private theorem wadaRow_apply_of_ne (ε : R) (i : Fin (n - 1)) {k : Fin n}
    (h : k ≠ BraidGroup.strand i) (h' : k ≠ BraidGroup.strandSucc i) : wadaRow ε i k = 0 := by
  simp [wadaRow_apply, h, h']

/-- Dotting the Wada row vector against any vector forms the linear combination
`w (strand i) + ε * w (strandSucc i)`. -/
theorem wadaRow_dotProduct (ε : R) (i : Fin (n - 1)) (w : Fin n → R) :
    wadaRow ε i ⬝ᵥ w = w (BraidGroup.strand i) + ε * w (BraidGroup.strandSucc i) := by
  simp [wadaRow_def, add_dotProduct, single_dotProduct]

/-- Dotting any vector against the Wada column vector computes
`w (strandSucc i) - w (strand i) * ε`. -/
theorem dotProduct_wadaCol (ε : R) (i : Fin (n - 1)) (w : Fin n → R) :
    w ⬝ᵥ wadaCol ε i = w (BraidGroup.strandSucc i) - w (BraidGroup.strand i) * ε := by
  simp [wadaCol_def, dotProduct_add, dotProduct_single, neg_add_eq_sub]

/-- The row and column vectors of a single Wada rank-one block pair to `0`. -/
theorem wadaRow_dotProduct_wadaCol_self (ε : R) (i : Fin (n - 1)) :
    wadaRow ε i ⬝ᵥ wadaCol ε i = 0 := by
  rw [wadaRow_dotProduct, wadaCol_strand, wadaCol_strandSucc, mul_one, neg_add_cancel]

/-- For two consecutive elementary braids `i + 1 = j`, the Wada row of the first pairs with the
Wada column of the second to `-1`. -/
theorem wadaRow_dotProduct_wadaCol_of_succ (t : Rˣ) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    wadaRow (wadaGenParam t i : R) i ⬝ᵥ wadaCol (wadaGenParam t j : R) j = -1 := by
  have h₁ : BraidGroup.strand i ≠ BraidGroup.strand j := by
    rw [BraidGroup.strand_eq_strandSucc_of_succ h]
    exact BraidGroup.strand_ne_strandSucc i
  have h₂ := BraidGroup.strand_ne_strandSucc_of_succ h
  rw [wadaRow_dotProduct, wadaCol_apply_of_ne _ j h₁ h₂, zero_add,
    ← BraidGroup.strand_eq_strandSucc_of_succ h, wadaCol_strand, mul_neg,
    ← Units.val_mul, ← h, wadaGenParam_mul_succ, Units.val_one]

/-- For two consecutive elementary braids `i + 1 = j`, the Wada row of the second pairs with the
Wada column of the first to `1`. -/
theorem wadaRow_dotProduct_wadaCol_of_succ_rev (ε₁ ε₂ : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j) : wadaRow ε₁ j ⬝ᵥ wadaCol ε₂ i = 1 := by
  have hij : i ≠ j := fun hij => by have := congrArg Fin.val hij; omega
  have h₁ := (BraidGroup.strand_ne_strandSucc_of_succ h).symm
  have h₂ := (BraidGroup.strandSucc_ne_strandSucc hij).symm
  rw [wadaRow_dotProduct, BraidGroup.strand_eq_strandSucc_of_succ h, wadaCol_strandSucc,
    wadaCol_apply_of_ne _ i h₁ h₂, mul_zero, add_zero]

/-- Two elementary braids sharing no strand have orthogonal Wada row and column vectors. -/
theorem wadaRow_dotProduct_wadaCol_of_not_adjacent (ε₁ ε₂ : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : wadaRow ε₁ i ⬝ᵥ wadaCol ε₂ j = 0 := by
  have h₁ : BraidGroup.strand i ≠ BraidGroup.strand j := by
    simp only [ne_eq, Fin.ext_iff, BraidGroup.val_strand]; omega
  have h₂ : BraidGroup.strand i ≠ BraidGroup.strandSucc j := by
    simp only [ne_eq, Fin.ext_iff, BraidGroup.val_strand, BraidGroup.val_strandSucc]; omega
  have h₃ : BraidGroup.strandSucc i ≠ BraidGroup.strand j := by
    simp only [ne_eq, Fin.ext_iff, BraidGroup.val_strand, BraidGroup.val_strandSucc]; omega
  have h₄ : BraidGroup.strandSucc i ≠ BraidGroup.strandSucc j := by
    simp only [ne_eq, Fin.ext_iff, BraidGroup.val_strandSucc]; omega
  rw [wadaRow_dotProduct, wadaCol_apply_of_ne _ j h₁ h₂, wadaCol_apply_of_ne _ j h₃ h₄,
    mul_zero, add_zero]

/-! ### The elementary Wada matrices -/

/-- The elementary Wada matrix of `TauCeti.BraidGroup.sigma i` at the unit parameter `t`: the
identity outside the two strands crossed by `sigma i`, and `!![1 + ε, ε ^ 2; -1, 1 - ε]` on them,
where `ε = wadaGenParam t i`. -/
def wadaMatrix (t : Rˣ) (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  1 - vecMulVec (wadaCol (wadaGenParam t i : R) i) (wadaRow (wadaGenParam t i : R) i)

/-- The defining rank-one decomposition of an elementary Wada matrix. -/
theorem wadaMatrix_def (t : Rˣ) (i : Fin (n - 1)) :
    wadaMatrix t i =
      1 - vecMulVec (wadaCol (wadaGenParam t i : R) i) (wadaRow (wadaGenParam t i : R) i) :=
  (rfl)

/-- Entrywise formula for an elementary Wada matrix. -/
theorem wadaMatrix_apply (t : Rˣ) (i : Fin (n - 1)) (a b : Fin n) :
    wadaMatrix t i a b = (if a = b then 1 else 0) -
      wadaCol (wadaGenParam t i : R) i a * wadaRow (wadaGenParam t i : R) i b := by
  rw [wadaMatrix_def, Matrix.sub_apply, vecMulVec_apply, Matrix.one_apply]

/-- The upper left entry of the nontrivial two-by-two block of an elementary Wada matrix. -/
@[simp] theorem wadaMatrix_apply_strand_strand (t : Rˣ) (i : Fin (n - 1)) :
    wadaMatrix t i (BraidGroup.strand i) (BraidGroup.strand i) = 1 + (wadaGenParam t i : R) := by
  rw [wadaMatrix_apply, wadaCol_strand, wadaRow_strand]; simp [sub_neg_eq_add]

/-- The upper right entry of the nontrivial two-by-two block of an elementary Wada matrix. -/
@[simp] theorem wadaMatrix_apply_strand_strandSucc (t : Rˣ) (i : Fin (n - 1)) :
    wadaMatrix t i (BraidGroup.strand i) (BraidGroup.strandSucc i) =
      (wadaGenParam t i : R) ^ 2 := by
  rw [wadaMatrix_apply, wadaCol_strand, wadaRow_strandSucc]
  simp [BraidGroup.strand_ne_strandSucc, sq]

/-- The lower left entry of the nontrivial two-by-two block of an elementary Wada matrix. -/
@[simp] theorem wadaMatrix_apply_strandSucc_strand (t : Rˣ) (i : Fin (n - 1)) :
    wadaMatrix t i (BraidGroup.strandSucc i) (BraidGroup.strand i) = -1 := by
  rw [wadaMatrix_apply, wadaCol_strandSucc, wadaRow_strand]
  simp [(BraidGroup.strand_ne_strandSucc i).symm]

/-- The lower right entry of the nontrivial two-by-two block of an elementary Wada matrix. -/
@[simp] theorem wadaMatrix_apply_strandSucc_strandSucc (t : Rˣ) (i : Fin (n - 1)) :
    wadaMatrix t i (BraidGroup.strandSucc i) (BraidGroup.strandSucc i) =
      1 - (wadaGenParam t i : R) := by
  rw [wadaMatrix_apply, wadaCol_strandSucc, wadaRow_strandSucc]; simp

/-- Away from the two crossed strands the elementary Wada matrix has the rows of the identity. -/
theorem wadaMatrix_apply_of_ne (t : Rˣ) (i : Fin (n - 1)) {a : Fin n}
    (h : a ≠ BraidGroup.strand i) (h' : a ≠ BraidGroup.strandSucc i) (b : Fin n) :
    wadaMatrix t i a b = if a = b then 1 else 0 := by
  rw [wadaMatrix_apply, wadaCol_apply_of_ne _ i h h', zero_mul, sub_zero]

/-- Over a nontrivial ring, no elementary Wada matrix is the identity. -/
theorem wadaMatrix_ne_one [Nontrivial R] (t : Rˣ) (i : Fin (n - 1)) : wadaMatrix t i ≠ 1 := by
  intro h
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) R =>
    M (BraidGroup.strandSucc i) (BraidGroup.strand i)) h
  rw [wadaMatrix_apply_strandSucc_strand,
    Matrix.one_apply_ne (BraidGroup.strand_ne_strandSucc i).symm, neg_eq_zero] at hentry
  exact one_ne_zero hentry

/-- **The distant commutation relation** for the elementary Wada matrices. -/
theorem wadaMatrix_mul_comm (t : Rˣ) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    wadaMatrix t i * wadaMatrix t j = wadaMatrix t j * wadaMatrix t i := by
  rw [wadaMatrix_def, wadaMatrix_def]
  exact TauCeti.one_sub_vecMulVec_mul_comm
    (wadaRow_dotProduct_wadaCol_of_not_adjacent _ _ h)
    (wadaRow_dotProduct_wadaCol_of_not_adjacent _ _ h.symm)

private theorem wadaMatrix_braid_of_succ (t : Rˣ) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    wadaMatrix t i * wadaMatrix t j * wadaMatrix t i =
      wadaMatrix t j * wadaMatrix t i * wadaMatrix t j := by
  rw [wadaMatrix_def, wadaMatrix_def]
  refine TauCeti.one_sub_vecMulVec_braid ?_ ?_
  · rw [wadaRow_dotProduct_wadaCol_self, wadaRow_dotProduct_wadaCol_of_succ t h,
      wadaRow_dotProduct_wadaCol_of_succ_rev _ _ h, neg_mul, one_mul, add_neg_cancel]
  · rw [wadaRow_dotProduct_wadaCol_self, wadaRow_dotProduct_wadaCol_of_succ t h,
      wadaRow_dotProduct_wadaCol_of_succ_rev _ _ h, one_mul, add_neg_cancel]

/-- **The braid relation** for the elementary Wada matrices. -/
theorem wadaMatrix_braid (t : Rˣ) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    wadaMatrix t i * wadaMatrix t j * wadaMatrix t i =
      wadaMatrix t j * wadaMatrix t i * wadaMatrix t j := by
  rcases h with h | h
  · exact wadaMatrix_braid_of_succ t h
  · exact (wadaMatrix_braid_of_succ t h).symm

/-- Every elementary Wada matrix satisfies `(wadaMatrix t i - 1) ^ 2 = 0`. -/
theorem wadaMatrix_sub_one_sq (t : Rˣ) (i : Fin (n - 1)) : (wadaMatrix t i - 1) ^ 2 = 0 := by
  rw [wadaMatrix_def, sub_sub_cancel_left, sq, neg_mul_neg, vecMulVec_mul_vecMulVec,
    wadaRow_dotProduct_wadaCol_self, zero_smul, vecMulVec_zero]

/-- The action of an elementary Wada matrix on a row vector, in rank-one form. -/
theorem vecMul_wadaMatrix (t : Rˣ) (i : Fin (n - 1)) (w : Fin n → R) :
    w ᵥ* wadaMatrix t i =
      w - (w ⬝ᵥ wadaCol (wadaGenParam t i : R) i) • wadaRow (wadaGenParam t i : R) i := by
  rw [wadaMatrix_def, Matrix.vecMul_sub, Matrix.vecMul_one, vecMul_vecMulVec]

end Ring

section CommRing

variable [CommRing R]

/-- The determinant of every elementary Wada matrix is `1`. -/
@[simp] theorem det_wadaMatrix (t : Rˣ) (i : Fin (n - 1)) : (wadaMatrix t i).det = 1 := by
  rw [wadaMatrix_def, TauCeti.det_one_sub_vecMulVec, wadaRow_dotProduct_wadaCol_self, sub_zero]

/-- The action of an elementary Wada matrix on a column vector, in rank-one form. -/
theorem wadaMatrix_mulVec (t : Rˣ) (i : Fin (n - 1)) (v : Fin n → R) :
    wadaMatrix t i *ᵥ v =
      v - (wadaRow (wadaGenParam t i : R) i ⬝ᵥ v) • wadaCol (wadaGenParam t i : R) i := by
  rw [wadaMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

end CommRing

/-! ### The Wada matrix representation `wada : BraidGroup n →* GL (Fin n) R` -/

section RepresentationRing

variable [Ring R]

/-- An elementary Wada matrix as an element of the general linear group, built via
`TauCeti.oneSubVecMulVecGL (-1 : Rˣ)`. -/
def wadaGL (t : Rˣ) (i : Fin (n - 1)) : GL (Fin n) R :=
  TauCeti.oneSubVecMulVecGL (-1 : Rˣ) (wadaCol (wadaGenParam t i : R) i)
    (wadaRow (wadaGenParam t i : R) i)
    (by rw [wadaRow_dotProduct_wadaCol_self, Units.val_neg, Units.val_one, neg_add_cancel])

/-- The matrix underlying `PaperLib.KnotTheory.wadaGL`. -/
@[simp] theorem coe_wadaGL (t : Rˣ) (i : Fin (n - 1)) :
    (wadaGL t i : Matrix (Fin n) (Fin n) R) = wadaMatrix t i := by
  rw [wadaGL, TauCeti.coe_oneSubVecMulVecGL, wadaMatrix_def]

/-- The matrix underlying the inverse of `PaperLib.KnotTheory.wadaGL`. -/
@[simp] theorem coe_wadaGL_inv (t : Rˣ) (i : Fin (n - 1)) :
    (↑(wadaGL t i)⁻¹ : Matrix (Fin n) (Fin n) R) =
      1 + vecMulVec (wadaCol (wadaGenParam t i : R) i) (wadaRow (wadaGenParam t i : R) i) := by
  rw [wadaGL, TauCeti.coe_oneSubVecMulVecGL_inv, inv_neg, inv_one, Units.val_neg, Units.val_one,
    neg_one_smul, vecMulVec_neg, sub_neg_eq_add]

/-- **The Wada matrix representation** of the braid group on `n` strands at a unit `t`, sending
the elementary braid `sigma i` to `PaperLib.KnotTheory.wadaGL t i`. -/
def wada (n : ℕ) (t : Rˣ) : BraidGroup n →* GL (Fin n) R :=
  BraidGroup.lift (wadaGL t)
    (fun h => Units.ext (by simpa only [Units.val_mul, coe_wadaGL] using wadaMatrix_mul_comm t h))
    (fun h => Units.ext (by simpa only [Units.val_mul, coe_wadaGL] using wadaMatrix_braid t h))

/-- The Wada representation maps an elementary braid to `wadaGL t i`. -/
@[simp, grind =] theorem wada_sigma (t : Rˣ) (i : Fin (n - 1)) :
    wada n t (BraidGroup.sigma i) = wadaGL t i :=
  BraidGroup.lift_sigma _ _ _ i

private theorem one_add_pow_of_sq_eq_zero {A : Type*} [Ring A] (X : A) (hX : X ^ 2 = 0) (m : ℕ) :
    (1 + X) ^ m = 1 + (m : ℤ) • X := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : ((m : ℤ) • X) * X = 0 := by rw [smul_mul_assoc, ← sq, hX, smul_zero]
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, hmul, add_zero, add_assoc,
      Nat.cast_succ, add_zsmul, one_zsmul]

/-- Every integer power of an elementary Wada matrix is affine in `wadaMatrix t i - 1`. -/
theorem coe_wada_sigma_zpow (t : Rˣ) (i : Fin (n - 1)) (k : ℤ) :
    (wada n t (BraidGroup.sigma i ^ k) : Matrix (Fin n) (Fin n) R) =
      1 + (k : R) • (wadaMatrix t i - 1) := by
  set N : Matrix (Fin n) (Fin n) R := wadaMatrix t i - 1
  have hN : N ^ 2 = 0 := wadaMatrix_sub_one_sq t i
  have hadd : wadaMatrix t i = 1 + N := by simp [N]
  have hsub : 1 + vecMulVec (wadaCol (wadaGenParam t i : R) i)
      (wadaRow (wadaGenParam t i : R) i) = 1 + (-N) := by simp [N, wadaMatrix_def]
  have hzsmul (c : ℤ) : c • N = (c : R) • N := by ext a b; simp [zsmul_eq_mul]
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow, wada_sigma, Units.val_pow_eq_pow_val,
      coe_wadaGL, hadd, one_add_pow_of_sq_eq_zero N hN m, hzsmul]
  | negSucc m =>
    have hneg : (-N) ^ 2 = 0 := by simpa [sq] using hN
    rw [zpow_negSucc, map_inv, map_pow, ← inv_pow, Units.val_pow_eq_pow_val, wada_sigma,
      coe_wadaGL_inv, hsub, one_add_pow_of_sq_eq_zero (-N) hneg (m + 1), smul_neg, ← neg_smul,
      hzsmul, Int.cast_negSucc, Int.cast_neg, Int.cast_natCast]

/-- Closed form of the two-strand Wada matrix on `sigma 0 ^ k` for every integer `k`. -/
theorem coe_wada_two_sigma_zpow (t : Rˣ) (k : ℤ) :
    (wada 2 t (BraidGroup.sigma 0 ^ k) : Matrix (Fin 2) (Fin 2) R) =
      1 + (k : R) • (wadaMatrix t 0 - 1) :=
  coe_wada_sigma_zpow t 0 k

end RepresentationRing

section RepresentationCommRing
variable [CommRing R]

/-- The nonsingular inverse of an elementary Wada matrix. -/
@[simp] theorem inv_wadaMatrix (t : Rˣ) (i : Fin (n - 1)) :
    (wadaMatrix t i)⁻¹ =
      1 + vecMulVec (wadaCol (wadaGenParam t i : R) i) (wadaRow (wadaGenParam t i : R) i) := by
  rw [wadaMatrix_def, TauCeti.inv_one_sub_vecMulVec (-1 : Rˣ)
    (by rw [wadaRow_dotProduct_wadaCol_self, Units.val_neg, Units.val_one, neg_add_cancel])]
  simp [sub_eq_add_neg]

/-- The determinant of the Wada matrix of any braid is `1`. -/
@[simp] theorem det_wada (t : Rˣ) (b : BraidGroup n) :
    Matrix.GeneralLinearGroup.det (wada n t b) = 1 := by
  have key : (Matrix.GeneralLinearGroup.det (n := Fin n) (R := R)).comp (wada n t) = 1 :=
    BraidGroup.hom_ext fun i => Units.ext <| by simp [det_wadaMatrix]
  exact DFunLike.congr_fun key b

end RepresentationCommRing

section BaseChange
variable {S : Type*}

/-- Scalar base change for `wadaGenParam` along a unit homomorphism. -/
@[simp, grind =] theorem map_wadaGenParam [Ring R] [Ring S] (f : Rˣ →* Sˣ) (t : Rˣ) (i : ℕ) :
    f (wadaGenParam t i) = wadaGenParam (f t) i := by
  rw [wadaGenParam_def, wadaGenParam_def]; split_ifs <;> simp

/-- Scalar base change for `wadaCol` along a ring homomorphism `φ : R →+* S`. -/
@[simp, grind =] theorem map_wadaCol [Ring R] [Ring S] (φ : R →+* S) (ε : R) (i : Fin (n - 1))
    (k : Fin n) : φ (wadaCol ε i k) = wadaCol (φ ε) i k := by
  rw [wadaCol_apply, wadaCol_apply, map_add]; split_ifs <;> simp

/-- Scalar base change for `wadaRow` along a ring homomorphism `φ : R →+* S`. -/
@[simp, grind =] theorem map_wadaRow [Ring R] [Ring S] (φ : R →+* S) (ε : R) (i : Fin (n - 1))
    (k : Fin n) : φ (wadaRow ε i k) = wadaRow (φ ε) i k := by
  rw [wadaRow_apply, wadaRow_apply, map_add]; split_ifs <;> simp

/-- Scalar base change for an elementary Wada matrix along a ring homomorphism `φ : R →+* S`. -/
@[simp, grind =] theorem map_wadaMatrix [Ring R] [Ring S] (φ : R →+* S) (t : Rˣ)
    (i : Fin (n - 1)) :
    (wadaMatrix t i).map φ = wadaMatrix (Units.map φ.toMonoidHom t) i := by
  have hε : φ (wadaGenParam t i : R) = (wadaGenParam (Units.map φ.toMonoidHom t) i : S) := by
    rw [← map_wadaGenParam (Units.map φ.toMonoidHom)]; rfl
  ext a b
  rw [Matrix.map_apply, wadaMatrix_apply, wadaMatrix_apply, map_sub, map_mul,
    map_wadaCol, map_wadaRow, hε]
  split_ifs <;> simp

/-- Functoriality of the Wada representation in `GL (Fin n)` along a ring homomorphism
`φ : R →+* S`. -/
@[simp] theorem map_wada [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (t : Rˣ)
    (b : BraidGroup n) :
    Matrix.GeneralLinearGroup.map φ (wada n t b) = wada n (Units.map φ.toMonoidHom t) b := by
  have h : (Matrix.GeneralLinearGroup.map φ).comp (wada n t) =
      wada n (Units.map φ.toMonoidHom t) :=
    BraidGroup.hom_ext fun i => Units.ext <| by simp [map_wadaMatrix]
  exact DFunLike.congr_fun h b

/-- Entrywise application of `φ : R →+* S` to the Wada matrix of a braid `b`. -/
@[simp, grind =] theorem map_coe_wada [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (t : Rˣ)
    (b : BraidGroup n) :
    (wada n t b : Matrix (Fin n) (Fin n) R).map φ =
      (wada n (Units.map φ.toMonoidHom t) b : Matrix (Fin n) (Fin n) S) :=
  congrArg Units.val (map_wada φ n t b)

end BaseChange

/-! ### Invariant alternating vectors and strand inclusion -/

section InvariantVectorsRing

variable [Ring R]

/-- The invariant alternating column vector for Wada's representation: `1` at even `0`-based
indices and `-t⁻¹` at odd `0`-based indices. -/
def wadaAltCol (t : Rˣ) (k : Fin n) : R := if k.val % 2 = 0 then 1 else -((t⁻¹ : Rˣ) : R)

/-- Defining formula for `wadaAltCol`. -/
theorem wadaAltCol_def (t : Rˣ) (k : Fin n) :
    wadaAltCol t k = if k.val % 2 = 0 then 1 else -((t⁻¹ : Rˣ) : R) := (rfl)

/-- The invariant alternating row vector for Wada's representation: `1` at even `0`-based indices
and `t` at odd `0`-based indices. -/
def wadaAltRow (t : Rˣ) (k : Fin n) : R := if k.val % 2 = 0 then 1 else (t : R)

/-- Defining formula for `wadaAltRow`. -/
theorem wadaAltRow_def (t : Rˣ) (k : Fin n) :
    wadaAltRow t k = if k.val % 2 = 0 then 1 else (t : R) := (rfl)

/-- Every coordinate of `wadaAltCol t` is a unit. -/
theorem isUnit_wadaAltCol (t : Rˣ) (k : Fin n) : IsUnit (wadaAltCol t k) := by
  rw [wadaAltCol_def]; split_ifs <;> [exact isUnit_one; exact (t⁻¹).isUnit.neg]

/-- Every coordinate of `wadaAltRow t` is a unit. -/
theorem isUnit_wadaAltRow (t : Rˣ) (k : Fin n) : IsUnit (wadaAltRow t k) := by
  rw [wadaAltRow_def]; split_ifs <;> [exact isUnit_one; exact t.isUnit]

private theorem wadaRow_dotProduct_wadaAltCol (t : Rˣ) (i : Fin (n - 1)) :
    wadaRow (wadaGenParam t i : R) i ⬝ᵥ wadaAltCol t = 0 := by
  rw [wadaRow_dotProduct, wadaGenParam_def, wadaAltCol_def, wadaAltCol_def,
    BraidGroup.val_strand, BraidGroup.val_strandSucc]
  obtain h | h := Nat.mod_two_eq_zero_or_one (i : ℕ)
  · simp [Nat.add_mod, h, mul_neg, Units.mul_inv]
  · simp [Nat.add_mod, h]

private theorem wadaAltRow_dotProduct_wadaCol (t : Rˣ) (i : Fin (n - 1)) :
    wadaAltRow t ⬝ᵥ wadaCol (wadaGenParam t i : R) i = 0 := by
  rw [dotProduct_wadaCol, wadaGenParam_def, wadaAltRow_def, wadaAltRow_def,
    BraidGroup.val_strand, BraidGroup.val_strandSucc]
  obtain h | h := Nat.mod_two_eq_zero_or_one (i : ℕ)
  · simp [Nat.add_mod, h]
  · simp [Nat.add_mod, h, Units.mul_inv]

/-- The alternating column vector `wadaAltCol t` is fixed by every elementary Wada matrix. -/
@[simp] theorem wadaMatrix_mulVec_alt (t : Rˣ) (i : Fin (n - 1)) :
    wadaMatrix t i *ᵥ wadaAltCol t = wadaAltCol t := by
  rw [wadaMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec,
    wadaRow_dotProduct_wadaAltCol, MulOpposite.op_zero, zero_smul, sub_zero]

/-- The alternating row vector `wadaAltRow t` is fixed by every elementary Wada matrix. -/
@[simp] theorem vecMul_wadaMatrix_alt (t : Rˣ) (i : Fin (n - 1)) :
    wadaAltRow t ᵥ* wadaMatrix t i = wadaAltRow t := by
  rw [vecMul_wadaMatrix, wadaAltRow_dotProduct_wadaCol, zero_smul, sub_zero]

/-- A column vector fixed by every elementary Wada matrix is fixed by the whole Wada
representation. -/
theorem wada_mulVec_of_forall {t : Rˣ} {v : Fin n → R}
    (h : ∀ i : Fin (n - 1), wadaMatrix t i *ᵥ v = v) (b : BraidGroup n) :
    (wada n t b : Matrix (Fin n) (Fin n) R) *ᵥ v = v := by
  refine BraidGroup.sigma_induction_on
    (p := fun b => (wada n t b : Matrix (Fin n) (Fin n) R) *ᵥ v = v) b
    (fun i => by simp only [wada_sigma, coe_wadaGL]; exact h i)
    (by rw [map_one, Units.val_one, Matrix.one_mulVec])
    (fun _ _ hb hb' => by rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hb', hb])
    (fun b hb => ?_)
  have hmul : ((wada n t b⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ
      ((wada n t b : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ v = v := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mulVec]
  rwa [hb] at hmul

/-- A row vector fixed by every elementary Wada matrix is fixed by the whole Wada
representation. -/
theorem vecMul_wada_of_forall {t : Rˣ} {w : Fin n → R}
    (h : ∀ i : Fin (n - 1), w ᵥ* wadaMatrix t i = w) (b : BraidGroup n) :
    w ᵥ* (wada n t b : Matrix (Fin n) (Fin n) R) = w := by
  refine BraidGroup.sigma_induction_on
    (p := fun b => w ᵥ* (wada n t b : Matrix (Fin n) (Fin n) R) = w) b
    (fun i => by simp only [wada_sigma, coe_wadaGL]; exact h i)
    (by rw [map_one, Units.val_one, Matrix.vecMul_one])
    (fun _ _ hb hb' => by rw [map_mul, Units.val_mul, ← Matrix.vecMul_vecMul, hb, hb'])
    (fun b hb => ?_)
  have hmul : w ᵥ* ((wada n t b : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) ᵥ*
      ((wada n t b⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = w := by
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one, Matrix.vecMul_one]
  rwa [hb] at hmul

/-- A matrix intertwining every elementary Wada matrix with the corresponding value of a
representation `ρ` intertwines the whole Wada representation with `ρ`. -/
theorem wada_mul_of_forall {β : Type*} [Fintype β] [DecidableEq β] {t : Rˣ}
    {C : Matrix (Fin n) β R} {ρ : BraidGroup n →* GL β R}
    (h : ∀ i : Fin (n - 1), wadaMatrix t i * C = C * (ρ (BraidGroup.sigma i) : Matrix β β R))
    (b : BraidGroup n) :
    (wada n t b : Matrix (Fin n) (Fin n) R) * C = C * (ρ b : Matrix β β R) := by
  refine BraidGroup.sigma_induction_on
    (p := fun b => (wada n t b : Matrix (Fin n) (Fin n) R) * C = C * (ρ b : Matrix β β R)) b
    (fun i => by simp only [wada_sigma, coe_wadaGL]; exact h i)
    (by rw [map_one, map_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one])
    (fun _ _ hb hb' => by
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.mul_assoc, hb', ← Matrix.mul_assoc,
        hb, Matrix.mul_assoc])
    (fun b hb => ?_)
  have hM : ((wada n t b⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
      ((wada n t b : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hρ : ((ρ b : GL β R) : Matrix β β R) * ((ρ b⁻¹ : GL β R) : Matrix β β R) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  calc ((wada n t b⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * C
      = ((wada n t b⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
          (C * ((ρ b : GL β R) : Matrix β β R)) * ((ρ b⁻¹ : GL β R) : Matrix β β R) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hρ, Matrix.mul_one]
    _ = ((wada n t b⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
          (((wada n t b : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * C) *
          ((ρ b⁻¹ : GL β R) : Matrix β β R) := by rw [hb]
    _ = C * ((ρ b⁻¹ : GL β R) : Matrix β β R) := by rw [← Matrix.mul_assoc, hM, Matrix.one_mul]

/-- **The alternating column vector `wadaAltCol t` is fixed by the Wada representation.** -/
@[simp] theorem wada_mulVec_alt (t : Rˣ) (b : BraidGroup n) :
    (wada n t b : Matrix (Fin n) (Fin n) R) *ᵥ wadaAltCol t = wadaAltCol t :=
  wada_mulVec_of_forall (fun i => wadaMatrix_mulVec_alt t i) b

/-- **The alternating row vector `wadaAltRow t` is fixed by the Wada representation.** -/
@[simp] theorem vecMul_wada_alt (t : Rˣ) (b : BraidGroup n) :
    wadaAltRow t ᵥ* (wada n t b : Matrix (Fin n) (Fin n) R) = wadaAltRow t :=
  vecMul_wada_of_forall (fun i => vecMul_wadaMatrix_alt t i) b

/-- The alternating column vector `wadaAltCol t` is annihilated by `wada n t b - 1`. -/
theorem wada_sub_one_mulVec_alt (t : Rˣ) (b : BraidGroup n) :
    ((wada n t b : Matrix (Fin n) (Fin n) R) - 1) *ᵥ wadaAltCol t = 0 := by
  rw [Matrix.sub_mulVec, wada_mulVec_alt, Matrix.one_mulVec, sub_self]

/-- The alternating row vector `wadaAltRow t` annihilates `wada n t b - 1` on the left. -/
theorem alt_vecMul_wada_sub_one (t : Rˣ) (b : BraidGroup n) :
    wadaAltRow t ᵥ* ((wada n t b : Matrix (Fin n) (Fin n) R) - 1) = 0 := by
  rw [Matrix.vecMul_sub, vecMul_wada_alt, Matrix.vecMul_one, sub_self]

/-- Adding an uncrossed top strand fixes that strand in the Wada matrix: the last column is the
last standard basis vector. -/
@[simp]
theorem col_wada_strandIncl_last (t : Rˣ) (b : BraidGroup (n + 1)) :
    (wada (n + 2) t (BraidGroup.strandIncl b) :
        Matrix (Fin (n + 2)) (Fin (n + 2)) R).col (Fin.last (n + 1)) =
      Pi.single (Fin.last (n + 1)) 1 := by
  rw [← Matrix.mulVec_single_one]
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    rw [BraidGroup.strandIncl_sigma, wada_sigma, coe_wadaGL, wadaMatrix_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, wadaRow_dotProduct,
      BraidGroup.strand_castSucc, BraidGroup.strandSucc_castSucc]
    simp
  | one => rw [map_one, map_one, Units.val_one, Matrix.one_mulVec]
  | mul _ _ hb hb' => simp only [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hb', hb]
  | inv b hb =>
    have hmul : (wada (n + 2) t (BraidGroup.strandIncl b⁻¹) :
          Matrix (Fin (n + 2)) (Fin (n + 2)) R) *ᵥ
        ((wada (n + 2) t (BraidGroup.strandIncl b) :
          Matrix (Fin (n + 2)) (Fin (n + 2)) R) *ᵥ Pi.single (Fin.last (n + 1)) 1) =
        Pi.single (Fin.last (n + 1)) 1 := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel,
        map_one, map_one, Units.val_one, Matrix.one_mulVec]
    rwa [hb] at hmul

/-- **The Wada matrix of a braid with an uncrossed strand added.** Deleting the new strand's row
and column recovers the Wada matrix of the original braid. -/
@[simp]
theorem submatrix_wada_strandIncl (t : Rˣ) (b : BraidGroup (n + 1)) :
    (wada (n + 2) t (BraidGroup.strandIncl b) :
        Matrix (Fin (n + 2)) (Fin (n + 2)) R).submatrix Fin.castSucc Fin.castSucc =
      (wada (n + 1) t b : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  let C : Matrix (Fin (n + 1)) (Fin (n + 2)) R :=
    (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R).submatrix Fin.castSucc id
  have h := wada_mul_of_forall (t := t) (C := C)
    (ρ := (wada (n + 2) t).comp BraidGroup.strandIncl) (fun i => ?_) b
  · ext u v
    have he := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 2)) R => M u v.castSucc) h
    simpa [C, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply] using he.symm
  · rw [MonoidHom.comp_apply, BraidGroup.strandIncl_sigma, wada_sigma, coe_wadaGL]
    ext u v
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [C, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply,
        wadaMatrix_apply, wadaRow_apply, BraidGroup.strand_castSucc,
        BraidGroup.strandSucc_castSucc, (Fin.castSucc_ne_last (BraidGroup.strand i)).symm,
        (Fin.castSucc_ne_last (BraidGroup.strandSucc i)).symm]
    · simp [C, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply,
        wadaMatrix_apply, wadaCol_apply, wadaRow_apply, BraidGroup.strand_castSucc,
        BraidGroup.strandSucc_castSucc, wadaGenParam_def]

end InvariantVectorsRing

section InvariantVectorsCommRing
variable [CommRing R]

/-- **The matrix `wada (n + 1) t b - 1` is singular.** Its determinant vanishes because the
alternating column vector `wadaAltCol t` lies in its kernel and starts with `1`. -/
theorem det_wada_sub_one (t : Rˣ) (b : BraidGroup (n + 1)) :
    ((wada (n + 1) t b : Matrix (Fin (n + 1)) (Fin (n + 1)) R) - 1).det = 0 :=
  Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (wada_sub_one_mulVec_alt t b)
    (i := 0) (by simp [wadaAltCol])

end InvariantVectorsCommRing

end PaperLib.KnotTheory
