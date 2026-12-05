/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Design.OrthogonalDesign.Defs
public import Mathlib.Data.Matrix.PEquiv

/-!
# Goethals--Seidel and Balonin (Propus) Arrays

This module develops `4 × 4` block matrices over `Fin 4 × G`, the Goethals--Seidel array, and the
Balonin (propus) array for group-invariant matrices over finite additive abelian groups:

1. **4×4 block matrix helper**: `PaperLib.Matrix.blockMatrix4`, block evaluation, multiplication,
   transpose, diagonal Kronecker product `PaperLib.Matrix.blockMatrix4_diag_eq_one_kronecker`,
   symmetry characterization `PaperLib.Matrix.isSymm_blockMatrix4_iff`, and skew-type
   characterization `PaperLib.Matrix.isSkewType_blockMatrix4_iff` (with criterion
   `PaperLib.Matrix.isSkewType_blockMatrix4`).
2. **Goethals--Seidel array**: `PaperLib.Matrix.goethalsSeidelRevBlock` and
   `PaperLib.Matrix.goethalsSeidelRevArray`, the block orthogonality identity
   `PaperLib.Matrix.goethalsSeidelRevArray_mul_transpose`, skew-type preservation
   `PaperLib.Matrix.IsSkewType.goethalsSeidelRevArray` (together with specialized
   `PaperLib.Matrix.negShiftPermMatrix` and `PaperLib.Matrix.negPermMatrix` corollaries), and
   entry-membership preservation under negation-closed sets and permutation/reversal matrices.
3. **Balonin (propus) array**: `PaperLib.Matrix.baloninBlock` and `PaperLib.Matrix.baloninArray`,
   symmetry `PaperLib.Matrix.isSymm_baloninArray`, block orthogonality
   `PaperLib.Matrix.baloninArray_mul_transpose` when `C = B`, explicit `(0, 1)` and `(0, 2)`
   off-diagonal block formulas for arbitrary `B, C` (together with
   `PaperLib.Matrix.negShiftPermMatrix` and `PaperLib.Matrix.negPermMatrix` corollaries), and
   entry-membership preservation.
4. **Concrete `[Nontrivial]` witnesses on `ZMod 3`**: positive witnesses on `Fin 4 × ZMod 3`
   with `negShiftPermMatrix (-1 : ZMod 3)` realizing skew-type and symmetric order-`12`
   Hadamard matrices via `PaperLib.Matrix.goethalsSeidelRevArray` and
   `PaperLib.Matrix.baloninArray`, plus a negative sharpness witness showing `B ≠ C` breaks
   block-diagonality of `P * Pᵀ` at the `(0, 0)` vs `(1, 0)` off-diagonal block.

## Main declarations

- `PaperLib.Matrix.blockMatrix4`, `PaperLib.Matrix.blockMatrix4_def`,
  `PaperLib.Matrix.blockMatrix4_apply`, `PaperLib.Matrix.blockMatrix4_mul`,
  `PaperLib.Matrix.blockMatrix4_transpose`,
  `PaperLib.Matrix.blockMatrix4_diag_eq_one_kronecker`,
  `PaperLib.Matrix.isSymm_blockMatrix4_iff`, `PaperLib.Matrix.isSkewType_blockMatrix4_iff`,
  `PaperLib.Matrix.isSkewType_blockMatrix4`.
- `PaperLib.Matrix.goethalsSeidelRevBlock`, `PaperLib.Matrix.goethalsSeidelRevArray`,
  `PaperLib.Matrix.goethalsSeidelRevArray_def`, `PaperLib.Matrix.goethalsSeidelRevArray_apply`,
  `PaperLib.Matrix.goethalsSeidelRevArray_mul_transpose`,
  `PaperLib.Matrix.goethalsSeidelRevArray_negShiftPermMatrix_mul_transpose`,
  `PaperLib.Matrix.goethalsSeidelRevArray_negPermMatrix_mul_transpose`,
  `PaperLib.Matrix.IsSkewType.goethalsSeidelRevArray`,
  `PaperLib.Matrix.IsSkewType.goethalsSeidelRevArray_negShiftPermMatrix`,
  `PaperLib.Matrix.IsSkewType.goethalsSeidelRevArray_negPermMatrix`,
  `PaperLib.Matrix.goethalsSeidelRevArray_entry_mem_of_row_col`,
  `PaperLib.Matrix.goethalsSeidelRevArray_perm_entry_mem`,
  `PaperLib.Matrix.goethalsSeidelRevArray_negShiftPermMatrix_entry_mem`,
  `PaperLib.Matrix.goethalsSeidelRevArray_negPermMatrix_entry_mem`.
- `PaperLib.Matrix.baloninBlock`, `PaperLib.Matrix.baloninArray`,
  `PaperLib.Matrix.baloninArray_def`, `PaperLib.Matrix.baloninArray_apply`,
  `PaperLib.Matrix.isSymm_baloninArray`,
  `PaperLib.Matrix.isSymm_baloninArray_negShiftPermMatrix`,
  `PaperLib.Matrix.isSymm_baloninArray_negPermMatrix`,
  `PaperLib.Matrix.baloninArray_mul_transpose_block_0_1`,
  `PaperLib.Matrix.baloninArray_mul_transpose_block_0_2`,
  `PaperLib.Matrix.baloninArray_mul_transpose`,
  `PaperLib.Matrix.baloninArray_negShiftPermMatrix_mul_transpose`,
  `PaperLib.Matrix.baloninArray_negPermMatrix_mul_transpose`,
  `PaperLib.Matrix.baloninArray_entry_mem_of_row_col`,
  `PaperLib.Matrix.baloninArray_perm_entry_mem`,
  `PaperLib.Matrix.baloninArray_negShiftPermMatrix_entry_mem`,
  `PaperLib.Matrix.baloninArray_negPermMatrix_entry_mem`.
- `PaperLib.Matrix.exists_nontrivial_goethalsSeidelRevArray_zmod3`,
  `PaperLib.Matrix.exists_nontrivial_baloninArray_zmod3`,
  `PaperLib.Matrix.exists_baloninArray_ne_not_blockDiag_zmod3`.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace PaperLib

namespace Matrix

/-! ### 1. 4×4 block matrix helper -/

section

/-- Constructs a `(Fin 4 × G) × (Fin 4 × G)` block matrix from a `4 × 4` family of `G × G`
blocks `B : Fin 4 → Fin 4 → Matrix G G α`. -/
@[expose] def blockMatrix4 {G α : Type*} (B : Fin 4 → Fin 4 → Matrix G G α) :
    Matrix (Fin 4 × G) (Fin 4 × G) α :=
  _root_.Matrix.of fun (r, x) (s, y) ↦ B r s x y

theorem blockMatrix4_def {G α : Type*} (B : Fin 4 → Fin 4 → Matrix G G α) :
    blockMatrix4 B = _root_.Matrix.of fun (r, x) (s, y) ↦ B r s x y := rfl

@[simp, grind =]
theorem blockMatrix4_apply {G α : Type*} (B : Fin 4 → Fin 4 → Matrix G G α)
    (r s : Fin 4) (x y : G) :
    blockMatrix4 B (r, x) (s, y) = B r s x y := rfl

theorem blockMatrix4_injective {G α : Type*} :
    Function.Injective (blockMatrix4 :
      (Fin 4 → Fin 4 → Matrix G G α) → Matrix (Fin 4 × G) (Fin 4 × G) α) := by
  intro A B h
  ext r s x y
  exact congrFun (congrFun h (r, x)) (s, y)

@[simp]
theorem blockMatrix4_inj {G α : Type*} {A B : Fin 4 → Fin 4 → Matrix G G α} :
    blockMatrix4 A = blockMatrix4 B ↔ A = B :=
  blockMatrix4_injective.eq_iff

/-- Multiplication of `4 × 4` block matrices reduces to `4 × 4` block-matrix multiplication. -/
theorem blockMatrix4_mul {G α : Type*} [Fintype G] [NonUnitalNonAssocSemiring α]
    (A B : Fin 4 → Fin 4 → Matrix G G α) :
    blockMatrix4 A * blockMatrix4 B =
      blockMatrix4 fun r s ↦ ∑ t : Fin 4, A r t * B t s := by
  ext ⟨r, x⟩ ⟨s, y⟩
  simp only [blockMatrix4_apply, _root_.Matrix.mul_apply, Fintype.sum_prod_type,
    _root_.Matrix.sum_apply]

/-- Transposition of a `4 × 4` block matrix transposes the block grid and each individual
block. -/
theorem blockMatrix4_transpose {G α : Type*} (B : Fin 4 → Fin 4 → Matrix G G α) :
    (blockMatrix4 B)ᵀ = blockMatrix4 fun r s ↦ (B s r)ᵀ := by
  ext ⟨r, x⟩ ⟨s, y⟩
  rfl

/-- A block-diagonal `4 × 4` matrix with constant diagonal block `M` equals the Kronecker
product `(1 : Matrix (Fin 4) (Fin 4) α) ⊗ₖ M`. -/
theorem blockMatrix4_diag_eq_one_kronecker {G α : Type*} [MulZeroOneClass α]
    (M : Matrix G G α) :
    blockMatrix4 (fun r s ↦ if r = s then M else 0) =
      (1 : Matrix (Fin 4) (Fin 4) α) ⊗ₖ M := by
  ext ⟨r, x⟩ ⟨s, y⟩
  by_cases hrs : r = s <;> simp [hrs]

@[grind =]
theorem isSymm_blockMatrix4_iff {G α : Type*} (B : Fin 4 → Fin 4 → Matrix G G α) :
    (blockMatrix4 B).IsSymm ↔ ∀ r s, (B r s)ᵀ = B s r := by
  rw [_root_.Matrix.IsSymm, blockMatrix4_transpose, blockMatrix4_inj]
  constructor
  · intro h r s
    have hrs := congrFun (congrFun h s) r
    simpa using hrs
  · intro h
    funext r s
    exact h s r

@[grind =]
theorem isSkewType_blockMatrix4_iff {G α : Type*} [InvolutiveNeg α]
    (B : Fin 4 → Fin 4 → Matrix G G α) :
    IsSkewType (blockMatrix4 B) ↔
      (∀ r, IsSkewType (B r r)) ∧ (∀ r x, B r r x x = B 0 0 x x) ∧
      (∀ r s, r ≠ s → (B s r)ᵀ = -B r s) := by
  rw [isSkewType_iff]
  constructor
  · rintro ⟨hdiag, hoff⟩
    refine ⟨fun r ↦ ?_, fun r x ↦ ?_, fun r s hrs ↦ ?_⟩
    · rw [isSkewType_iff]
      refine ⟨fun x y ↦ ?_, fun x y hxy ↦ ?_⟩
      · exact hdiag (r, x) (r, y)
      · exact hoff (r, x) (r, y) (by simp [hxy])
    · exact hdiag (r, x) (0, x)
    · ext x y
      exact hoff (s, y) (r, x) (by simp [hrs.symm])
  · rintro ⟨hskew, hdiag, hoff⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨r, x⟩ ⟨s, y⟩
      calc
        blockMatrix4 B (r, x) (r, x) = B r r x x := rfl
        _ = B 0 0 x x := hdiag r x
        _ = B 0 0 y y := (hskew 0).diag_eq x y
        _ = B s s y y := (hdiag s y).symm
        _ = blockMatrix4 B (s, y) (s, y) := rfl
    · rintro ⟨r, x⟩ ⟨s, y⟩ hne
      by_cases hrs : r = s
      · subst hrs
        have hxy : x ≠ y := fun h ↦ hne (by subst h; rfl)
        exact (hskew r).offDiag_eq_neg hxy
      · have hblock : B s r y x = -B r s x y := congrFun (congrFun (hoff r s hrs) x) y
        rw [blockMatrix4_apply, blockMatrix4_apply, hblock, neg_neg]

/-- Sufficient condition for `PaperLib.Matrix.blockMatrix4 B` to be of skew type: the `(0, 0)`
block is of skew type, all diagonal blocks equal `B 0 0`, and distinct off-diagonal blocks satisfy
`(B s r)ᵀ = -B r s`. -/
theorem isSkewType_blockMatrix4 {G α : Type*} [InvolutiveNeg α]
    {B : Fin 4 → Fin 4 → Matrix G G α}
    (h0 : IsSkewType (B 0 0)) (hdiag : ∀ r, B r r = B 0 0)
    (hoff : ∀ r s, r ≠ s → (B s r)ᵀ = -B r s) :
    IsSkewType (blockMatrix4 B) :=
  (isSkewType_blockMatrix4_iff B).mpr
    ⟨fun r ↦ by rw [hdiag r]; exact h0, fun r x ↦ by rw [hdiag r], hoff⟩

end

/-! ### Private reversal and entry-membership helpers -/

section

private lemma rev_mul_eq {G α : Type*} [AddGroup G] [Fintype G] [DecidableEq G] [Semiring α]
    {R : Matrix G G α} (hRR : R * R = 1)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ)
    {M : Matrix G G α} (hM : IsGroupInvariant M) :
    R * M = Mᵀ * R := by
  calc
    R * M = R * M * (R * R) := by rw [hRR, _root_.Matrix.mul_one]
    _ = (R * M * R) * R := by simp only [_root_.Matrix.mul_assoc]
    _ = Mᵀ * R := by rw [hRconj M hM]

private lemma mul_rev_eq {G α : Type*} [AddGroup G] [Fintype G] [DecidableEq G] [Semiring α]
    {R : Matrix G G α} (hRR : R * R = 1)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ)
    {M : Matrix G G α} (hM : IsGroupInvariant M) :
    M * R = R * Mᵀ := by
  calc
    M * R = (R * R) * M * R := by rw [hRR, _root_.Matrix.one_mul]
    _ = R * (R * M * R) := by simp only [_root_.Matrix.mul_assoc]
    _ = R * Mᵀ := by rw [hRconj M hM]

private lemma isSymm_mul_rev {G α : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [CommSemiring α] {R : Matrix G G α} (hRs : R.IsSymm) (hRR : R * R = 1)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ)
    {M : Matrix G G α} (hM : IsGroupInvariant M) :
    (M * R).IsSymm := by
  rw [_root_.Matrix.IsSymm, _root_.Matrix.transpose_mul, hRs.eq, mul_rev_eq hRR hRconj hM]

private lemma isSymm_rev_mul {G α : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [CommSemiring α] {R : Matrix G G α} (hRs : R.IsSymm) (hRR : R * R = 1)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ)
    {M : Matrix G G α} (hM : IsGroupInvariant M) :
    (R * M).IsSymm := by
  rw [_root_.Matrix.IsSymm, _root_.Matrix.transpose_mul, hRs.eq, rev_mul_eq hRR hRconj hM]

private lemma mul_rev_mul_mul_rev {G α : Type*} [AddGroup G] [Fintype G] [Semiring α]
    {R : Matrix G G α} (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ)
    (M : Matrix G G α) {N : Matrix G G α} (hN : IsGroupInvariant N) :
    (M * R) * (N * R) = M * Nᵀ := by
  calc
    (M * R) * (N * R) = M * (R * N * R) := by simp only [_root_.Matrix.mul_assoc]
    _ = M * Nᵀ := by rw [hRconj N hN]

private lemma rev_mul_mul_rev_mul {G α : Type*} [AddGroup G] [Fintype G] [Semiring α]
    {R : Matrix G G α} (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ)
    {M : Matrix G G α} (hM : IsGroupInvariant M) (N : Matrix G G α) :
    (R * M) * (R * N) = Mᵀ * N := by
  calc
    (R * M) * (R * N) = (R * M * R) * N := by simp only [_root_.Matrix.mul_assoc]
    _ = Mᵀ * N := by rw [hRconj M hM]

private lemma mul_rev_mul_rev_mul {G α : Type*} [Fintype G] [DecidableEq G] [Semiring α]
    {R : Matrix G G α} (hRR : R * R = 1) (M N : Matrix G G α) :
    (M * R) * (R * N) = M * N := by
  calc
    (M * R) * (R * N) = M * (R * R) * N := by simp only [_root_.Matrix.mul_assoc]
    _ = M * N := by rw [hRR, _root_.Matrix.mul_one]

private lemma mul_rev_mul_transpose {G α : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [Semiring α] {R : Matrix G G α} (hRR : R * R = 1)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ)
    (M : Matrix G G α) {A : Matrix G G α} (hA : IsGroupInvariant A) :
    (M * R) * Aᵀ = (M * A) * R := by
  calc
    (M * R) * Aᵀ = M * (R * Aᵀ) := _root_.Matrix.mul_assoc M R Aᵀ
    _ = M * (Aᵀᵀ * R) := by rw [rev_mul_eq hRR hRconj hA.transpose]
    _ = (M * A) * R := by rw [_root_.Matrix.transpose_transpose, _root_.Matrix.mul_assoc]

private lemma rev_mul_mul_transpose {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [CommSemiring α] {R : Matrix G G α} (hRR : R * R = 1)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ)
    {M A : Matrix G G α} (hM : IsGroupInvariant M) (hA : IsGroupInvariant A) :
    (R * M) * Aᵀ = (A * Mᵀ) * R := by
  calc
    (R * M) * Aᵀ = (Mᵀ * R) * Aᵀ := by rw [rev_mul_eq hRR hRconj hM]
    _ = (Mᵀ * A) * R := mul_rev_mul_transpose hRR hRconj Mᵀ hA
    _ = (A * Mᵀ) * R := by rw [hM.transpose.mul_comm hA]

private lemma mul_entry_of_col {G α : Type*} [Fintype G] [NonAssocSemiring α]
    {R : Matrix G G α} (hR_col : ∀ y, ∃ x₀, R x₀ y = 1 ∧ ∀ x, x ≠ x₀ → R x y = 0)
    (M : Matrix G G α) (x y : G) :
    ∃ x₀, (M * R) x y = M x x₀ := by
  obtain ⟨x₀, hx₀, hne⟩ := hR_col y
  refine ⟨x₀, ?_⟩
  rw [_root_.Matrix.mul_apply, Finset.sum_eq_single x₀]
  · rw [hx₀, mul_one]
  · intro w _ hw
    rw [hne w hw, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma rev_mul_entry_of_row {G α : Type*} [Fintype G] [NonAssocSemiring α]
    {R : Matrix G G α} (hR_row : ∀ x, ∃ y₀, R x y₀ = 1 ∧ ∀ y, y ≠ y₀ → R x y = 0)
    (M : Matrix G G α) (x y : G) :
    ∃ y₀, (R * M) x y = M y₀ y := by
  obtain ⟨y₀, hy₀, hne⟩ := hR_row x
  refine ⟨y₀, ?_⟩
  rw [_root_.Matrix.mul_apply, Finset.sum_eq_single y₀]
  · rw [hy₀, one_mul]
  · intro w _ hw
    rw [hne w hw, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma negShiftPermMatrix_row {G α : Type*} [AddCommGroup G] [DecidableEq G]
    [Zero α] [One α] (c : G) :
    ∀ x : G, ∃ y₀ : G,
      (negShiftPermMatrix c : Matrix G G α) x y₀ = 1 ∧
      ∀ y : G, y ≠ y₀ → (negShiftPermMatrix c : Matrix G G α) x y = 0 := by
  intro x
  refine ⟨c - x, ?_, ?_⟩
  · simp [negShiftPermMatrix_apply, add_sub_cancel]
  · intro y hy
    have hxy : x + y ≠ c := fun h ↦ hy (eq_sub_of_add_eq' h)
    simp [negShiftPermMatrix_apply, hxy]

private lemma negShiftPermMatrix_col {G α : Type*} [AddCommGroup G] [DecidableEq G]
    [Zero α] [One α] (c : G) :
    ∀ y : G, ∃ x₀ : G,
      (negShiftPermMatrix c : Matrix G G α) x₀ y = 1 ∧
      ∀ x : G, x ≠ x₀ → (negShiftPermMatrix c : Matrix G G α) x y = 0 := by
  intro y
  refine ⟨c - y, ?_, ?_⟩
  · simp [negShiftPermMatrix_apply, sub_add_cancel]
  · intro x hx
    have hxy : x + y ≠ c := fun h ↦ hx (eq_sub_of_add_eq h)
    simp [negShiftPermMatrix_apply, hxy]

private lemma negPermMatrix_row {G α : Type*} [AddGroup G] [DecidableEq G]
    [Zero α] [One α] :
    ∀ x : G, ∃ y₀ : G,
      (negPermMatrix : Matrix G G α) x y₀ = 1 ∧
      ∀ y : G, y ≠ y₀ → (negPermMatrix : Matrix G G α) x y = 0 := by
  intro x
  refine ⟨-x, ?_, ?_⟩
  · simp [negPermMatrix_apply]
  · intro y hy
    have hxy : x + y ≠ 0 := fun h ↦ hy (eq_neg_of_add_eq_zero_right h)
    simp [negPermMatrix_apply, hxy]

private lemma negPermMatrix_col {G α : Type*} [AddGroup G] [DecidableEq G]
    [Zero α] [One α] :
    ∀ y : G, ∃ x₀ : G,
      (negPermMatrix : Matrix G G α) x₀ y = 1 ∧
      ∀ x : G, x ≠ x₀ → (negPermMatrix : Matrix G G α) x y = 0 := by
  intro y
  refine ⟨-y, ?_, ?_⟩
  · simp [negPermMatrix_apply]
  · intro x hx
    have hxy : x + y ≠ 0 := fun h ↦ hx (eq_neg_of_add_eq_zero_left h)
    simp [negPermMatrix_apply, hxy]

private lemma perm_toMatrix_row {G α : Type*} [DecidableEq G] [Zero α] [One α]
    (σ : Equiv.Perm G) :
    ∀ x : G, ∃ y₀ : G,
      (σ.toPEquiv.toMatrix : Matrix G G α) x y₀ = 1 ∧
      ∀ y : G, y ≠ y₀ → (σ.toPEquiv.toMatrix : Matrix G G α) x y = 0 := by
  intro x
  refine ⟨σ x, ?_, ?_⟩
  · simp [PEquiv.toMatrix_apply]
  · intro y hy
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hy.symm]

private lemma perm_toMatrix_col {G α : Type*} [DecidableEq G] [Zero α] [One α]
    (σ : Equiv.Perm G) :
    ∀ y : G, ∃ x₀ : G,
      (σ.toPEquiv.toMatrix : Matrix G G α) x₀ y = 1 ∧
      ∀ x : G, x ≠ x₀ → (σ.toPEquiv.toMatrix : Matrix G G α) x y = 0 := by
  intro y
  refine ⟨σ.symm y, ?_, ?_⟩
  · simp [PEquiv.toMatrix_apply]
  · intro x hx
    have hne : σ x ≠ y := fun h ↦ hx (σ.eq_symm_apply.mpr h)
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]

private lemma blockMatrix4_mul_transpose_lower_eq_zero {G α : Type*} [Fintype G]
    [CommSemiring α] (B : Fin 4 → Fin 4 → Matrix G G α) {r s : Fin 4}
    (h : ∑ t : Fin 4, B s t * (B r t)ᵀ = 0) :
    ∑ t : Fin 4, B r t * (B s t)ᵀ = 0 := by
  have ht : (∑ t : Fin 4, B s t * (B r t)ᵀ)ᵀ = 0 := by rw [h, _root_.Matrix.transpose_zero]
  rw [_root_.Matrix.transpose_sum] at ht
  simpa only [_root_.Matrix.transpose_mul, _root_.Matrix.transpose_transpose] using ht

end

/-! ### 2. Goethals--Seidel array -/

section

/-- The `4 × 4` grid of `G × G` blocks forming the Goethals--Seidel array
`goethalsSeidelRevArray R A B C D`. -/
@[expose] def goethalsSeidelRevBlock {G α : Type*} [Fintype G] [Ring α]
    (R A B C D : Matrix G G α) : Fin 4 → Fin 4 → Matrix G G α
  | 0, 0 => A
  | 0, 1 => B * R
  | 0, 2 => C * R
  | 0, 3 => D * R
  | 1, 0 => -(B * R)
  | 1, 1 => A
  | 1, 2 => -(R * D)
  | 1, 3 => R * C
  | 2, 0 => -(C * R)
  | 2, 1 => R * D
  | 2, 2 => A
  | 2, 3 => -(R * B)
  | 3, 0 => -(D * R)
  | 3, 1 => -(R * C)
  | 3, 2 => R * B
  | 3, 3 => A

theorem goethalsSeidelRevBlock_def {G α : Type*} [Fintype G] [Ring α]
    (R A B C D : Matrix G G α) (r s : Fin 4) :
    goethalsSeidelRevBlock R A B C D r s = match r, s with
      | 0, 0 => A | 0, 1 => B * R | 0, 2 => C * R | 0, 3 => D * R
      | 1, 0 => -(B * R) | 1, 1 => A | 1, 2 => -(R * D) | 1, 3 => R * C
      | 2, 0 => -(C * R) | 2, 1 => R * D | 2, 2 => A | 2, 3 => -(R * B)
      | 3, 0 => -(D * R) | 3, 1 => -(R * C) | 3, 2 => R * B | 3, 3 => A := rfl

section

variable {G α : Type*} [Fintype G] [Ring α] (R A B C D : Matrix G G α)

@[simp] theorem goethalsSeidelRevBlock_0_0 : goethalsSeidelRevBlock R A B C D 0 0 = A := rfl

@[simp] theorem goethalsSeidelRevBlock_0_1 : goethalsSeidelRevBlock R A B C D 0 1 = B * R := rfl

@[simp] theorem goethalsSeidelRevBlock_0_2 : goethalsSeidelRevBlock R A B C D 0 2 = C * R := rfl

@[simp] theorem goethalsSeidelRevBlock_0_3 : goethalsSeidelRevBlock R A B C D 0 3 = D * R := rfl

@[simp] theorem goethalsSeidelRevBlock_1_0 : goethalsSeidelRevBlock R A B C D 1 0 = -(B * R) := rfl

@[simp] theorem goethalsSeidelRevBlock_1_1 : goethalsSeidelRevBlock R A B C D 1 1 = A := rfl

@[simp] theorem goethalsSeidelRevBlock_1_2 : goethalsSeidelRevBlock R A B C D 1 2 = -(R * D) := rfl

@[simp] theorem goethalsSeidelRevBlock_1_3 : goethalsSeidelRevBlock R A B C D 1 3 = R * C := rfl

@[simp] theorem goethalsSeidelRevBlock_2_0 : goethalsSeidelRevBlock R A B C D 2 0 = -(C * R) := rfl

@[simp] theorem goethalsSeidelRevBlock_2_1 : goethalsSeidelRevBlock R A B C D 2 1 = R * D := rfl

@[simp] theorem goethalsSeidelRevBlock_2_2 : goethalsSeidelRevBlock R A B C D 2 2 = A := rfl

@[simp] theorem goethalsSeidelRevBlock_2_3 : goethalsSeidelRevBlock R A B C D 2 3 = -(R * B) := rfl

@[simp] theorem goethalsSeidelRevBlock_3_0 : goethalsSeidelRevBlock R A B C D 3 0 = -(D * R) := rfl

@[simp] theorem goethalsSeidelRevBlock_3_1 : goethalsSeidelRevBlock R A B C D 3 1 = -(R * C) := rfl

@[simp] theorem goethalsSeidelRevBlock_3_2 : goethalsSeidelRevBlock R A B C D 3 2 = R * B := rfl

@[simp] theorem goethalsSeidelRevBlock_3_3 : goethalsSeidelRevBlock R A B C D 3 3 = A := rfl

end

/-- The **Goethals--Seidel array** of four `G × G` matrices `(A, B, C, D)` with respect to `R`. -/
@[expose] def goethalsSeidelRevArray {G α : Type*} [Fintype G] [Ring α]
    (R A B C D : Matrix G G α) : Matrix (Fin 4 × G) (Fin 4 × G) α :=
  blockMatrix4 (goethalsSeidelRevBlock R A B C D)

theorem goethalsSeidelRevArray_def {G α : Type*} [Fintype G] [Ring α]
    (R A B C D : Matrix G G α) :
    goethalsSeidelRevArray R A B C D = blockMatrix4 (goethalsSeidelRevBlock R A B C D) := rfl

@[simp, grind =]
theorem goethalsSeidelRevArray_apply {G α : Type*} [Fintype G] [Ring α]
    (R A B C D : Matrix G G α) (r s : Fin 4) (x y : G) :
    goethalsSeidelRevArray R A B C D (r, x) (s, y) = goethalsSeidelRevBlock R A B C D r s x y := rfl

private lemma goethalsSeidel_offDiag_0_1 {G α : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [CommRing α] {R A B C D : Matrix G G α}
    (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hC : IsGroupInvariant C)
    (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, goethalsSeidelRevBlock R A B C D 0 t *
      (goethalsSeidelRevBlock R A B C D 1 t)ᵀ = 0 := by
  rw [Fin.sum_univ_four]
  simp only [goethalsSeidelRevBlock_0_0, goethalsSeidelRevBlock_0_1, goethalsSeidelRevBlock_0_2,
    goethalsSeidelRevBlock_0_3, goethalsSeidelRevBlock_1_0, goethalsSeidelRevBlock_1_1,
    goethalsSeidelRevBlock_1_2, goethalsSeidelRevBlock_1_3, _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hB).eq, (isSymm_rev_mul hRs hRR hRconj hD).eq,
    (isSymm_rev_mul hRs hRR hRconj hC).eq, _root_.Matrix.mul_neg, _root_.Matrix.mul_neg,
    ← _root_.Matrix.mul_assoc A B R, mul_rev_mul_transpose hRR hRconj B hA,
    mul_rev_mul_rev_mul hRR C D, mul_rev_mul_rev_mul hRR D C,
    hB.mul_comm hA, hD.mul_comm hC]
  abel

private lemma goethalsSeidel_offDiag_0_2 {G α : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [CommRing α] {R A B C D : Matrix G G α}
    (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hC : IsGroupInvariant C)
    (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, goethalsSeidelRevBlock R A B C D 0 t *
      (goethalsSeidelRevBlock R A B C D 2 t)ᵀ = 0 := by
  rw [Fin.sum_univ_four]
  simp only [goethalsSeidelRevBlock_0_0, goethalsSeidelRevBlock_0_1, goethalsSeidelRevBlock_0_2,
    goethalsSeidelRevBlock_0_3, goethalsSeidelRevBlock_2_0, goethalsSeidelRevBlock_2_1,
    goethalsSeidelRevBlock_2_2, goethalsSeidelRevBlock_2_3, _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hC).eq, (isSymm_rev_mul hRs hRR hRconj hD).eq,
    (isSymm_rev_mul hRs hRR hRconj hB).eq, _root_.Matrix.mul_neg, _root_.Matrix.mul_neg,
    ← _root_.Matrix.mul_assoc A C R, mul_rev_mul_transpose hRR hRconj C hA,
    mul_rev_mul_rev_mul hRR B D, mul_rev_mul_rev_mul hRR D B,
    hC.mul_comm hA, hD.mul_comm hB]
  abel

private lemma goethalsSeidel_offDiag_0_3 {G α : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [CommRing α] {R A B C D : Matrix G G α}
    (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hC : IsGroupInvariant C)
    (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, goethalsSeidelRevBlock R A B C D 0 t *
      (goethalsSeidelRevBlock R A B C D 3 t)ᵀ = 0 := by
  rw [Fin.sum_univ_four]
  simp only [goethalsSeidelRevBlock_0_0, goethalsSeidelRevBlock_0_1, goethalsSeidelRevBlock_0_2,
    goethalsSeidelRevBlock_0_3, goethalsSeidelRevBlock_3_0, goethalsSeidelRevBlock_3_1,
    goethalsSeidelRevBlock_3_2, goethalsSeidelRevBlock_3_3, _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hD).eq, (isSymm_rev_mul hRs hRR hRconj hC).eq,
    (isSymm_rev_mul hRs hRR hRconj hB).eq, _root_.Matrix.mul_neg, _root_.Matrix.mul_neg,
    ← _root_.Matrix.mul_assoc A D R, mul_rev_mul_transpose hRR hRconj D hA,
    mul_rev_mul_rev_mul hRR B C, mul_rev_mul_rev_mul hRR C B,
    hD.mul_comm hA, hC.mul_comm hB]
  abel

private lemma goethalsSeidel_offDiag_1_2 {G α : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [CommRing α] {R A B C D : Matrix G G α}
    (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hC : IsGroupInvariant C)
    (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, goethalsSeidelRevBlock R A B C D 1 t *
      (goethalsSeidelRevBlock R A B C D 2 t)ᵀ = 0 := by
  rw [Fin.sum_univ_four]
  simp only [goethalsSeidelRevBlock_1_0, goethalsSeidelRevBlock_1_1, goethalsSeidelRevBlock_1_2,
    goethalsSeidelRevBlock_1_3, goethalsSeidelRevBlock_2_0, goethalsSeidelRevBlock_2_1,
    goethalsSeidelRevBlock_2_2, goethalsSeidelRevBlock_2_3, _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hC).eq, (isSymm_rev_mul hRs hRR hRconj hD).eq,
    (isSymm_rev_mul hRs hRR hRconj hB).eq, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg, neg_neg,
    _root_.Matrix.neg_mul, _root_.Matrix.mul_neg, mul_rev_mul_mul_rev hRconj B hC,
    rev_mul_mul_rev_mul hRconj hC B, rev_mul_mul_transpose hRR hRconj hD hA,
    rev_mul_eq hRR hRconj hD, ← _root_.Matrix.mul_assoc A Dᵀ R, hC.transpose.mul_comm hB]
  abel

private lemma goethalsSeidel_offDiag_1_3 {G α : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [CommRing α] {R A B C D : Matrix G G α}
    (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hC : IsGroupInvariant C)
    (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, goethalsSeidelRevBlock R A B C D 1 t *
      (goethalsSeidelRevBlock R A B C D 3 t)ᵀ = 0 := by
  rw [Fin.sum_univ_four]
  simp only [goethalsSeidelRevBlock_1_0, goethalsSeidelRevBlock_1_1, goethalsSeidelRevBlock_1_2,
    goethalsSeidelRevBlock_1_3, goethalsSeidelRevBlock_3_0, goethalsSeidelRevBlock_3_1,
    goethalsSeidelRevBlock_3_2, goethalsSeidelRevBlock_3_3, _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hD).eq, (isSymm_rev_mul hRs hRR hRconj hC).eq,
    (isSymm_rev_mul hRs hRR hRconj hB).eq, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg, neg_neg,
    _root_.Matrix.neg_mul, _root_.Matrix.mul_neg, mul_rev_mul_mul_rev hRconj B hD,
    rev_mul_mul_rev_mul hRconj hD B, rev_mul_mul_transpose hRR hRconj hC hA,
    rev_mul_eq hRR hRconj hC, ← _root_.Matrix.mul_assoc A Cᵀ R, hD.transpose.mul_comm hB]
  abel

private lemma goethalsSeidel_offDiag_2_3 {G α : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [CommRing α] {R A B C D : Matrix G G α}
    (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hC : IsGroupInvariant C)
    (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, goethalsSeidelRevBlock R A B C D 2 t *
      (goethalsSeidelRevBlock R A B C D 3 t)ᵀ = 0 := by
  rw [Fin.sum_univ_four]
  simp only [goethalsSeidelRevBlock_2_0, goethalsSeidelRevBlock_2_1, goethalsSeidelRevBlock_2_2,
    goethalsSeidelRevBlock_2_3, goethalsSeidelRevBlock_3_0, goethalsSeidelRevBlock_3_1,
    goethalsSeidelRevBlock_3_2, goethalsSeidelRevBlock_3_3, _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hD).eq, (isSymm_rev_mul hRs hRR hRconj hC).eq,
    (isSymm_rev_mul hRs hRR hRconj hB).eq, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg, neg_neg,
    _root_.Matrix.neg_mul, _root_.Matrix.mul_neg, mul_rev_mul_mul_rev hRconj C hD,
    rev_mul_mul_rev_mul hRconj hD C, rev_mul_mul_transpose hRR hRconj hB hA,
    rev_mul_eq hRR hRconj hB, ← _root_.Matrix.mul_assoc A Bᵀ R, hD.transpose.mul_comm hC]
  abel

/-- **Goethals--Seidel Gram identity**: for `G`-invariant matrices `A, B, C, D` over a finite
additive abelian group `G` and a commutative ring `α`, and a symmetric involution `R` satisfying
`R * M * R = Mᵀ` for all `G`-invariant `M`,
`goethalsSeidelRevArray R A B C D * (goethalsSeidelRevArray R A B C D)ᵀ` equals
`(1 : Matrix (Fin 4) (Fin 4) α) ⊗ₖ (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ)`. -/
theorem goethalsSeidelRevArray_mul_transpose {G α : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [CommRing α] {R A B C D : Matrix G G α}
    (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B)
    (hC : IsGroupInvariant C) (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    goethalsSeidelRevArray R A B C D * (goethalsSeidelRevArray R A B C D)ᵀ =
      (1 : Matrix (Fin 4) (Fin 4) α) ⊗ₖ (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) := by
  rw [goethalsSeidelRevArray_def, blockMatrix4_transpose, blockMatrix4_mul,
    ← blockMatrix4_diag_eq_one_kronecker]
  congr 1
  funext r s
  have hmul_rev_sq : ∀ {M : Matrix G G α}, IsGroupInvariant M →
      (M * R) * (M * R)ᵀ = M * Mᵀ := fun {M} hM ↦ by
    rw [(isSymm_mul_rev hRs hRR hRconj hM).eq]
    exact mul_rev_mul_mul_rev hRconj M hM
  have hrev_mul_sq : ∀ {M : Matrix G G α}, IsGroupInvariant M →
      (R * M) * (R * M)ᵀ = M * Mᵀ := fun {M} hM ↦ by
    rw [(isSymm_rev_mul hRs hRR hRconj hM).eq, rev_mul_mul_rev_mul hRconj hM,
      hM.transpose.mul_comm hM]
  fin_cases r <;> fin_cases s
  · rw [Fin.sum_univ_four]
    dsimp only [goethalsSeidelRevBlock]
    simp only [ite_true]
    rw [hmul_rev_sq hB, hmul_rev_sq hC, hmul_rev_sq hD]
  · simpa using goethalsSeidel_offDiag_0_1 hRs hRR hA hB hC hD hRconj
  · simpa using goethalsSeidel_offDiag_0_2 hRs hRR hA hB hC hD hRconj
  · simpa using goethalsSeidel_offDiag_0_3 hRs hRR hA hB hC hD hRconj
  · simpa using blockMatrix4_mul_transpose_lower_eq_zero (goethalsSeidelRevBlock R A B C D)
      (goethalsSeidel_offDiag_0_1 hRs hRR hA hB hC hD hRconj)
  · rw [Fin.sum_univ_four]
    dsimp only [goethalsSeidelRevBlock]
    simp only [_root_.Matrix.transpose_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg,
      neg_neg, ite_true]
    rw [hmul_rev_sq hB, hrev_mul_sq hD, hrev_mul_sq hC]
    abel
  · simpa using goethalsSeidel_offDiag_1_2 hRs hRR hA hB hC hD hRconj
  · simpa using goethalsSeidel_offDiag_1_3 hRs hRR hA hB hC hD hRconj
  · simpa using blockMatrix4_mul_transpose_lower_eq_zero (goethalsSeidelRevBlock R A B C D)
      (goethalsSeidel_offDiag_0_2 hRs hRR hA hB hC hD hRconj)
  · simpa using blockMatrix4_mul_transpose_lower_eq_zero (goethalsSeidelRevBlock R A B C D)
      (goethalsSeidel_offDiag_1_2 hRs hRR hA hB hC hD hRconj)
  · rw [Fin.sum_univ_four]
    dsimp only [goethalsSeidelRevBlock]
    simp only [_root_.Matrix.transpose_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg,
      neg_neg, ite_true]
    rw [hmul_rev_sq hC, hrev_mul_sq hD, hrev_mul_sq hB]
    abel
  · simpa using goethalsSeidel_offDiag_2_3 hRs hRR hA hB hC hD hRconj
  · simpa using blockMatrix4_mul_transpose_lower_eq_zero (goethalsSeidelRevBlock R A B C D)
      (goethalsSeidel_offDiag_0_3 hRs hRR hA hB hC hD hRconj)
  · simpa using blockMatrix4_mul_transpose_lower_eq_zero (goethalsSeidelRevBlock R A B C D)
      (goethalsSeidel_offDiag_1_3 hRs hRR hA hB hC hD hRconj)
  · simpa using blockMatrix4_mul_transpose_lower_eq_zero (goethalsSeidelRevBlock R A B C D)
      (goethalsSeidel_offDiag_2_3 hRs hRR hA hB hC hD hRconj)
  · rw [Fin.sum_univ_four]
    dsimp only [goethalsSeidelRevBlock]
    simp only [_root_.Matrix.transpose_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg,
      neg_neg, ite_true]
    rw [hmul_rev_sq hD, hrev_mul_sq hC, hrev_mul_sq hB]
    abel

/-- Specialized Goethals--Seidel Gram identity using `R = PaperLib.Matrix.negShiftPermMatrix c`.
-/
theorem goethalsSeidelRevArray_negShiftPermMatrix_mul_transpose {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing α] (c : G)
    {A B C D : Matrix G G α} (hA : IsGroupInvariant A) (hB : IsGroupInvariant B)
    (hC : IsGroupInvariant C) (hD : IsGroupInvariant D) :
    goethalsSeidelRevArray (negShiftPermMatrix c) A B C D *
        (goethalsSeidelRevArray (negShiftPermMatrix c) A B C D)ᵀ =
      (1 : Matrix (Fin 4) (Fin 4) α) ⊗ₖ (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) :=
  goethalsSeidelRevArray_mul_transpose (isSymm_negShiftPermMatrix c)
    (negShiftPermMatrix_mul_self c) hA hB hC hD
    fun _ hM ↦ hM.negShiftPermMatrix_mul_negShiftPermMatrix c

/-- Specialized Goethals--Seidel Gram identity using `R = PaperLib.Matrix.negPermMatrix`. -/
theorem goethalsSeidelRevArray_negPermMatrix_mul_transpose {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing α]
    {A B C D : Matrix G G α} (hA : IsGroupInvariant A) (hB : IsGroupInvariant B)
    (hC : IsGroupInvariant C) (hD : IsGroupInvariant D) :
    goethalsSeidelRevArray negPermMatrix A B C D *
        (goethalsSeidelRevArray negPermMatrix A B C D)ᵀ =
      (1 : Matrix (Fin 4) (Fin 4) α) ⊗ₖ (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) := by
  rw [negPermMatrix_def]
  exact goethalsSeidelRevArray_negShiftPermMatrix_mul_transpose 0 hA hB hC hD

private lemma isSkewType_goethalsSeidel_of_symm_blocks {G α : Type*} [Fintype G] [Ring α]
    {R A B C D : Matrix G G α} (hA : IsSkewType A)
    (hBR : (B * R).IsSymm) (hCR : (C * R).IsSymm) (hDR : (D * R).IsSymm)
    (hRB : (R * B).IsSymm) (hRC : (R * C).IsSymm) (hRD : (R * D).IsSymm) :
    IsSkewType (goethalsSeidelRevArray R A B C D) := by
  rw [goethalsSeidelRevArray_def]
  refine isSkewType_blockMatrix4 hA ?_ ?_
  · intro r
    fin_cases r <;> rfl
  · intro r s hrs
    fin_cases r <;> fin_cases s <;>
      simp_all [hBR.eq, hCR.eq, hDR.eq, hRB.eq, hRC.eq, hRD.eq]

/-- **Goethals--Seidel skew-type preservation**: if `A` is of skew type, `B, C, D` are
`G`-invariant, and `R` is a symmetric involution satisfying `R * M * R = Mᵀ` on `G`-invariant
matrices, then `goethalsSeidelRevArray R A B C D` is of skew type. -/
theorem IsSkewType.goethalsSeidelRevArray {G α : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [CommRing α] {R A B C D : Matrix G G α} (hA : IsSkewType A)
    (hB : IsGroupInvariant B) (hC : IsGroupInvariant C) (hD : IsGroupInvariant D)
    (hRs : R.IsSymm) (hRR : R * R = 1)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    IsSkewType (PaperLib.Matrix.goethalsSeidelRevArray R A B C D) :=
  isSkewType_goethalsSeidel_of_symm_blocks hA
    (isSymm_mul_rev hRs hRR hRconj hB) (isSymm_mul_rev hRs hRR hRconj hC)
    (isSymm_mul_rev hRs hRR hRconj hD) (isSymm_rev_mul hRs hRR hRconj hB)
    (isSymm_rev_mul hRs hRR hRconj hC) (isSymm_rev_mul hRs hRR hRconj hD)

/-- Specialized Goethals--Seidel skew-type preservation for
`R = PaperLib.Matrix.negShiftPermMatrix c`. -/
theorem IsSkewType.goethalsSeidelRevArray_negShiftPermMatrix {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring α] (c : G)
    {A B C D : Matrix G G α} (hA : IsSkewType A)
    (hB : IsGroupInvariant B) (hC : IsGroupInvariant C) (hD : IsGroupInvariant D) :
    IsSkewType (PaperLib.Matrix.goethalsSeidelRevArray (negShiftPermMatrix c) A B C D) :=
  isSkewType_goethalsSeidel_of_symm_blocks hA
    (hB.isSymm_mul_negShiftPermMatrix c) (hC.isSymm_mul_negShiftPermMatrix c)
    (hD.isSymm_mul_negShiftPermMatrix c) (hB.isSymm_negShiftPermMatrix_mul c)
    (hC.isSymm_negShiftPermMatrix_mul c) (hD.isSymm_negShiftPermMatrix_mul c)

/-- Specialized Goethals--Seidel skew-type preservation for `R = PaperLib.Matrix.negPermMatrix`.
-/
theorem IsSkewType.goethalsSeidelRevArray_negPermMatrix {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring α]
    {A B C D : Matrix G G α} (hA : IsSkewType A)
    (hB : IsGroupInvariant B) (hC : IsGroupInvariant C) (hD : IsGroupInvariant D) :
    IsSkewType (PaperLib.Matrix.goethalsSeidelRevArray negPermMatrix A B C D) := by
  rw [negPermMatrix_def]
  exact IsSkewType.goethalsSeidelRevArray_negShiftPermMatrix 0 hA hB hC hD

/-- Entry-membership preservation for `PaperLib.Matrix.goethalsSeidelRevArray`: if all entries of
`A, B, C, D` lie in a negation-closed set `S` and every row and column of `R` is a standard basis
vector, then every entry of `goethalsSeidelRevArray R A B C D` lies in `S`. -/
theorem goethalsSeidelRevArray_entry_mem_of_row_col {G α : Type*} [Fintype G] [Ring α]
    {R A B C D : Matrix G G α} {S : Set α}
    (hS_neg : ∀ ⦃a⦄, a ∈ S → -a ∈ S)
    (hR_row : ∀ x, ∃ y₀, R x y₀ = 1 ∧ ∀ y, y ≠ y₀ → R x y = 0)
    (hR_col : ∀ y, ∃ x₀, R x₀ y = 1 ∧ ∀ x, x ≠ x₀ → R x y = 0)
    (hA : ∀ x y, A x y ∈ S) (hB : ∀ x y, B x y ∈ S)
    (hC : ∀ x y, C x y ∈ S) (hD : ∀ x y, D x y ∈ S)
    (p q : Fin 4 × G) :
    goethalsSeidelRevArray R A B C D p q ∈ S := by
  rcases p with ⟨r, x⟩
  rcases q with ⟨s, y⟩
  have hmul : ∀ {M : Matrix G G α}, (∀ u v, M u v ∈ S) → (M * R) x y ∈ S := by
    intro M hM
    obtain ⟨x₀, hx₀⟩ := mul_entry_of_col hR_col M x y
    rw [hx₀]
    exact hM x x₀
  have hrev : ∀ {M : Matrix G G α}, (∀ u v, M u v ∈ S) → (R * M) x y ∈ S := by
    intro M hM
    obtain ⟨y₀, hy₀⟩ := rev_mul_entry_of_row hR_row M x y
    rw [hy₀]
    exact hM y₀ y
  fin_cases r <;> fin_cases s <;>
    simp only [goethalsSeidelRevArray_apply] <;>
    dsimp only [goethalsSeidelRevBlock]
  · exact hA x y
  · exact hmul hB
  · exact hmul hC
  · exact hmul hD
  · exact hS_neg (hmul hB)
  · exact hA x y
  · exact hS_neg (hrev hD)
  · exact hrev hC
  · exact hS_neg (hmul hC)
  · exact hrev hD
  · exact hA x y
  · exact hS_neg (hrev hB)
  · exact hS_neg (hmul hD)
  · exact hS_neg (hrev hC)
  · exact hrev hB
  · exact hA x y

/-- Entry-membership preservation for `PaperLib.Matrix.goethalsSeidelRevArray` with permutation
matrix `σ.toPEquiv.toMatrix`. -/
theorem goethalsSeidelRevArray_perm_entry_mem {G α : Type*} [Fintype G] [DecidableEq G] [Ring α]
    (σ : Equiv.Perm G) {A B C D : Matrix G G α} {S : Set α}
    (hS_neg : ∀ ⦃a⦄, a ∈ S → -a ∈ S)
    (hA : ∀ x y, A x y ∈ S) (hB : ∀ x y, B x y ∈ S)
    (hC : ∀ x y, C x y ∈ S) (hD : ∀ x y, D x y ∈ S)
    (p q : Fin 4 × G) :
    goethalsSeidelRevArray (σ.toPEquiv.toMatrix : Matrix G G α) A B C D p q ∈ S :=
  goethalsSeidelRevArray_entry_mem_of_row_col hS_neg
    (perm_toMatrix_row σ) (perm_toMatrix_col σ) hA hB hC hD p q

/-- Entry-membership preservation for `PaperLib.Matrix.goethalsSeidelRevArray` with
`R = PaperLib.Matrix.negShiftPermMatrix c`. -/
theorem goethalsSeidelRevArray_negShiftPermMatrix_entry_mem {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring α] (c : G)
    {A B C D : Matrix G G α} {S : Set α}
    (hS_neg : ∀ ⦃a⦄, a ∈ S → -a ∈ S)
    (hA : ∀ x y, A x y ∈ S) (hB : ∀ x y, B x y ∈ S)
    (hC : ∀ x y, C x y ∈ S) (hD : ∀ x y, D x y ∈ S)
    (p q : Fin 4 × G) :
    goethalsSeidelRevArray (negShiftPermMatrix c) A B C D p q ∈ S :=
  goethalsSeidelRevArray_entry_mem_of_row_col hS_neg
    (negShiftPermMatrix_row c) (negShiftPermMatrix_col c) hA hB hC hD p q

/-- Entry-membership preservation for `PaperLib.Matrix.goethalsSeidelRevArray` with
`R = PaperLib.Matrix.negPermMatrix`. -/
theorem goethalsSeidelRevArray_negPermMatrix_entry_mem {G α : Type*}
    [AddGroup G] [Fintype G] [DecidableEq G] [Ring α]
    {A B C D : Matrix G G α} {S : Set α}
    (hS_neg : ∀ ⦃a⦄, a ∈ S → -a ∈ S)
    (hA : ∀ x y, A x y ∈ S) (hB : ∀ x y, B x y ∈ S)
    (hC : ∀ x y, C x y ∈ S) (hD : ∀ x y, D x y ∈ S)
    (p q : Fin 4 × G) :
    goethalsSeidelRevArray negPermMatrix A B C D p q ∈ S :=
  goethalsSeidelRevArray_entry_mem_of_row_col hS_neg
    negPermMatrix_row negPermMatrix_col hA hB hC hD p q

end

/-! ### 3. Balonin (propus) array -/

section

/-- The `4 × 4` grid of `G × G` blocks forming the Balonin (propus) array
`baloninArray R A B C D`. -/
@[expose] def baloninBlock {G α : Type*} [Fintype G] [Ring α]
    (R A B C D : Matrix G G α) : Fin 4 → Fin 4 → Matrix G G α
  | 0, 0 => -A
  | 0, 1 => B * R
  | 0, 2 => C * R
  | 0, 3 => D * R
  | 1, 0 => B * R
  | 1, 1 => R * D
  | 1, 2 => A
  | 1, 3 => -(R * C)
  | 2, 0 => C * R
  | 2, 1 => A
  | 2, 2 => -(R * D)
  | 2, 3 => R * B
  | 3, 0 => D * R
  | 3, 1 => -(R * C)
  | 3, 2 => R * B
  | 3, 3 => A

theorem baloninBlock_def {G α : Type*} [Fintype G] [Ring α]
    (R A B C D : Matrix G G α) (r s : Fin 4) :
    baloninBlock R A B C D r s = match r, s with
      | 0, 0 => -A | 0, 1 => B * R | 0, 2 => C * R | 0, 3 => D * R
      | 1, 0 => B * R | 1, 1 => R * D | 1, 2 => A | 1, 3 => -(R * C)
      | 2, 0 => C * R | 2, 1 => A | 2, 2 => -(R * D) | 2, 3 => R * B
      | 3, 0 => D * R | 3, 1 => -(R * C) | 3, 2 => R * B | 3, 3 => A := rfl

section

variable {G α : Type*} [Fintype G] [Ring α] (R A B C D : Matrix G G α)

@[simp] theorem baloninBlock_0_0 : baloninBlock R A B C D 0 0 = -A := rfl

@[simp] theorem baloninBlock_0_1 : baloninBlock R A B C D 0 1 = B * R := rfl

@[simp] theorem baloninBlock_0_2 : baloninBlock R A B C D 0 2 = C * R := rfl

@[simp] theorem baloninBlock_0_3 : baloninBlock R A B C D 0 3 = D * R := rfl

@[simp] theorem baloninBlock_1_0 : baloninBlock R A B C D 1 0 = B * R := rfl

@[simp] theorem baloninBlock_1_1 : baloninBlock R A B C D 1 1 = R * D := rfl

@[simp] theorem baloninBlock_1_2 : baloninBlock R A B C D 1 2 = A := rfl

@[simp] theorem baloninBlock_1_3 : baloninBlock R A B C D 1 3 = -(R * C) := rfl

@[simp] theorem baloninBlock_2_0 : baloninBlock R A B C D 2 0 = C * R := rfl

@[simp] theorem baloninBlock_2_1 : baloninBlock R A B C D 2 1 = A := rfl

@[simp] theorem baloninBlock_2_2 : baloninBlock R A B C D 2 2 = -(R * D) := rfl

@[simp] theorem baloninBlock_2_3 : baloninBlock R A B C D 2 3 = R * B := rfl

@[simp] theorem baloninBlock_3_0 : baloninBlock R A B C D 3 0 = D * R := rfl

@[simp] theorem baloninBlock_3_1 : baloninBlock R A B C D 3 1 = -(R * C) := rfl

@[simp] theorem baloninBlock_3_2 : baloninBlock R A B C D 3 2 = R * B := rfl

@[simp] theorem baloninBlock_3_3 : baloninBlock R A B C D 3 3 = A := rfl

end

/-- The **Balonin (propus) array** of four `G × G` matrices `(A, B, C, D)` with respect to `R`. -/
@[expose] def baloninArray {G α : Type*} [Fintype G] [Ring α]
    (R A B C D : Matrix G G α) : Matrix (Fin 4 × G) (Fin 4 × G) α :=
  blockMatrix4 (baloninBlock R A B C D)

theorem baloninArray_def {G α : Type*} [Fintype G] [Ring α]
    (R A B C D : Matrix G G α) :
    baloninArray R A B C D = blockMatrix4 (baloninBlock R A B C D) := rfl

@[simp, grind =]
theorem baloninArray_apply {G α : Type*} [Fintype G] [Ring α]
    (R A B C D : Matrix G G α) (r s : Fin 4) (x y : G) :
    baloninArray R A B C D (r, x) (s, y) = baloninBlock R A B C D r s x y := rfl

private lemma isSymm_balonin_of_symm_blocks {G α : Type*} [Fintype G] [Ring α]
    {R A B C D : Matrix G G α} (hA : A.IsSymm)
    (hBR : (B * R).IsSymm) (hCR : (C * R).IsSymm) (hDR : (D * R).IsSymm)
    (hRB : (R * B).IsSymm) (hRC : (R * C).IsSymm) (hRD : (R * D).IsSymm) :
    (baloninArray R A B C D).IsSymm := by
  rw [baloninArray_def, isSymm_blockMatrix4_iff]
  intro r s
  fin_cases r <;> fin_cases s <;>
    simp [hA.eq, hBR.eq, hCR.eq, hDR.eq, hRB.eq, hRC.eq, hRD.eq]

/-- **Balonin symmetry**: if `A` is symmetric, `B, C, D` are `G`-invariant, and `R` is a
symmetric involution satisfying `R * M * R = Mᵀ` on `G`-invariant matrices, then
`baloninArray R A B C D` is symmetric. -/
theorem isSymm_baloninArray {G α : Type*} [AddGroup G] [Fintype G] [DecidableEq G] [CommRing α]
    {R A B C D : Matrix G G α} (hA : A.IsSymm)
    (hB : IsGroupInvariant B) (hC : IsGroupInvariant C) (hD : IsGroupInvariant D)
    (hRs : R.IsSymm) (hRR : R * R = 1)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    (baloninArray R A B C D).IsSymm :=
  isSymm_balonin_of_symm_blocks hA
    (isSymm_mul_rev hRs hRR hRconj hB) (isSymm_mul_rev hRs hRR hRconj hC)
    (isSymm_mul_rev hRs hRR hRconj hD) (isSymm_rev_mul hRs hRR hRconj hB)
    (isSymm_rev_mul hRs hRR hRconj hC) (isSymm_rev_mul hRs hRR hRconj hD)

/-- Specialized Balonin symmetry for `R = PaperLib.Matrix.negShiftPermMatrix c`. -/
theorem isSymm_baloninArray_negShiftPermMatrix {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring α] (c : G)
    {A B C D : Matrix G G α} (hA : A.IsSymm)
    (hB : IsGroupInvariant B) (hC : IsGroupInvariant C) (hD : IsGroupInvariant D) :
    (baloninArray (negShiftPermMatrix c) A B C D).IsSymm :=
  isSymm_balonin_of_symm_blocks hA
    (hB.isSymm_mul_negShiftPermMatrix c) (hC.isSymm_mul_negShiftPermMatrix c)
    (hD.isSymm_mul_negShiftPermMatrix c) (hB.isSymm_negShiftPermMatrix_mul c)
    (hC.isSymm_negShiftPermMatrix_mul c) (hD.isSymm_negShiftPermMatrix_mul c)

/-- Specialized Balonin symmetry for `R = PaperLib.Matrix.negPermMatrix`. -/
theorem isSymm_baloninArray_negPermMatrix {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring α]
    {A B C D : Matrix G G α} (hA : A.IsSymm)
    (hB : IsGroupInvariant B) (hC : IsGroupInvariant C) (hD : IsGroupInvariant D) :
    (baloninArray negPermMatrix A B C D).IsSymm := by
  rw [negPermMatrix_def]
  exact isSymm_baloninArray_negShiftPermMatrix 0 hA hB hC hD

private lemma balonin_block_0_1 {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [CommRing α] {R A B C D : Matrix G G α} (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hC : IsGroupInvariant C)
    (hD : IsGroupInvariant D) (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, baloninBlock R A B C D 0 t * (baloninBlock R A B C D 1 t)ᵀ =
      (B - C) * (D - A * R) := by
  rw [Fin.sum_univ_four]
  simp only [baloninBlock_0_0, baloninBlock_0_1, baloninBlock_0_2, baloninBlock_0_3,
    baloninBlock_1_0, baloninBlock_1_1, baloninBlock_1_2, baloninBlock_1_3,
    _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hB).eq, (isSymm_rev_mul hRs hRR hRconj hD).eq,
    (isSymm_rev_mul hRs hRR hRconj hC).eq, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg,
    mul_rev_mul_rev_mul hRR B D, mul_rev_mul_transpose hRR hRconj C hA,
    mul_rev_mul_rev_mul hRR D C, ← _root_.Matrix.mul_assoc A B R, hD.mul_comm hC, sub_mul,
    mul_sub, mul_sub, ← _root_.Matrix.mul_assoc B A R, ← _root_.Matrix.mul_assoc C A R,
    hB.mul_comm hA]
  abel

private lemma balonin_block_0_2 {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [CommRing α] {R A B C D : Matrix G G α} (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hC : IsGroupInvariant C)
    (hD : IsGroupInvariant D) (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, baloninBlock R A B C D 0 t * (baloninBlock R A B C D 2 t)ᵀ =
      (B - C) * (A * R + D) := by
  rw [Fin.sum_univ_four]
  simp only [baloninBlock_0_0, baloninBlock_0_1, baloninBlock_0_2, baloninBlock_0_3,
    baloninBlock_2_0, baloninBlock_2_1, baloninBlock_2_2, baloninBlock_2_3,
    _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hC).eq, (isSymm_rev_mul hRs hRR hRconj hD).eq,
    (isSymm_rev_mul hRs hRR hRconj hB).eq, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg,
    mul_rev_mul_transpose hRR hRconj B hA, mul_rev_mul_rev_mul hRR C D,
    mul_rev_mul_rev_mul hRR D B, ← _root_.Matrix.mul_assoc A C R, hD.mul_comm hB, sub_mul,
    mul_add, mul_add, ← _root_.Matrix.mul_assoc B A R, ← _root_.Matrix.mul_assoc C A R,
    hC.mul_comm hA]
  abel

private lemma balonin_block_0_3 {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [CommRing α] {R A B C D : Matrix G G α} (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hC : IsGroupInvariant C)
    (hD : IsGroupInvariant D) (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, baloninBlock R A B C D 0 t * (baloninBlock R A B C D 3 t)ᵀ = 0 := by
  rw [Fin.sum_univ_four]
  simp only [baloninBlock_0_0, baloninBlock_0_1, baloninBlock_0_2, baloninBlock_0_3,
    baloninBlock_3_0, baloninBlock_3_1, baloninBlock_3_2, baloninBlock_3_3,
    _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hD).eq, (isSymm_rev_mul hRs hRR hRconj hC).eq,
    (isSymm_rev_mul hRs hRR hRconj hB).eq, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg,
    mul_rev_mul_rev_mul hRR B C, mul_rev_mul_rev_mul hRR C B,
    mul_rev_mul_transpose hRR hRconj D hA, ← _root_.Matrix.mul_assoc A D R,
    hD.mul_comm hA, hC.mul_comm hB]
  abel

private lemma balonin_block_1_2 {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [CommRing α] {R A B C D : Matrix G G α} (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hC : IsGroupInvariant C)
    (hD : IsGroupInvariant D) (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, baloninBlock R A B C D 1 t * (baloninBlock R A B C D 2 t)ᵀ = 0 := by
  rw [Fin.sum_univ_four]
  simp only [baloninBlock_1_0, baloninBlock_1_1, baloninBlock_1_2, baloninBlock_1_3,
    baloninBlock_2_0, baloninBlock_2_1, baloninBlock_2_2, baloninBlock_2_3,
    _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hC).eq, (isSymm_rev_mul hRs hRR hRconj hD).eq,
    (isSymm_rev_mul hRs hRR hRconj hB).eq, _root_.Matrix.mul_neg, _root_.Matrix.neg_mul,
    mul_rev_mul_mul_rev hRconj B hC, rev_mul_mul_transpose hRR hRconj hD hA,
    rev_mul_eq hRR hRconj hD, ← _root_.Matrix.mul_assoc A Dᵀ R, rev_mul_mul_rev_mul hRconj hC B,
    hC.transpose.mul_comm hB]
  abel

private lemma balonin_block_1_3_eq {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [CommRing α] {R A B D : Matrix G G α} (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, baloninBlock R A B B D 1 t * (baloninBlock R A B B D 3 t)ᵀ = 0 := by
  rw [Fin.sum_univ_four]
  simp only [baloninBlock_1_0, baloninBlock_1_1, baloninBlock_1_2, baloninBlock_1_3,
    baloninBlock_3_0, baloninBlock_3_1, baloninBlock_3_2, baloninBlock_3_3,
    _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hD).eq, (isSymm_rev_mul hRs hRR hRconj hB).eq,
    _root_.Matrix.mul_neg, _root_.Matrix.neg_mul, mul_rev_mul_mul_rev hRconj B hD,
    rev_mul_mul_rev_mul hRconj hD B, rev_mul_mul_transpose hRR hRconj hB hA,
    rev_mul_eq hRR hRconj hB, ← _root_.Matrix.mul_assoc A Bᵀ R, hD.transpose.mul_comm hB]
  abel

private lemma balonin_block_2_3_eq {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [CommRing α] {R A B D : Matrix G G α} (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    ∑ t : Fin 4, baloninBlock R A B B D 2 t * (baloninBlock R A B B D 3 t)ᵀ = 0 := by
  rw [Fin.sum_univ_four]
  simp only [baloninBlock_2_0, baloninBlock_2_1, baloninBlock_2_2, baloninBlock_2_3,
    baloninBlock_3_0, baloninBlock_3_1, baloninBlock_3_2, baloninBlock_3_3,
    _root_.Matrix.transpose_neg]
  rw [(isSymm_mul_rev hRs hRR hRconj hD).eq, (isSymm_rev_mul hRs hRR hRconj hB).eq,
    _root_.Matrix.mul_neg, _root_.Matrix.neg_mul, mul_rev_mul_mul_rev hRconj B hD,
    rev_mul_mul_rev_mul hRconj hD B, rev_mul_mul_transpose hRR hRconj hB hA,
    rev_mul_eq hRR hRconj hB, ← _root_.Matrix.mul_assoc A Bᵀ R, hD.transpose.mul_comm hB]
  abel

/-- Explicit `(0, 1)` off-diagonal block entry of `P * Pᵀ` for `P = baloninArray R A B C D`,
showing `((B - C) * (D - A * R)) x y` without assuming `B = C`. -/
theorem baloninArray_mul_transpose_block_0_1 {G α : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [CommRing α] {R A B C D : Matrix G G α} (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B)
    (hC : IsGroupInvariant C) (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) (x y : G) :
    (baloninArray R A B C D * (baloninArray R A B C D)ᵀ) (0, x) (1, y) =
      ((B - C) * (D - A * R)) x y := by
  rw [baloninArray_def, blockMatrix4_transpose, blockMatrix4_mul, blockMatrix4_apply,
    balonin_block_0_1 hRs hRR hA hB hC hD hRconj]

/-- Explicit `(0, 2)` off-diagonal block entry of `P * Pᵀ` for `P = baloninArray R A B C D`,
showing `((B - C) * (A * R + D)) x y` without assuming `B = C`. -/
theorem baloninArray_mul_transpose_block_0_2 {G α : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [CommRing α] {R A B C D : Matrix G G α} (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B)
    (hC : IsGroupInvariant C) (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) (x y : G) :
    (baloninArray R A B C D * (baloninArray R A B C D)ᵀ) (0, x) (2, y) =
      ((B - C) * (A * R + D)) x y := by
  rw [baloninArray_def, blockMatrix4_transpose, blockMatrix4_mul, blockMatrix4_apply,
    balonin_block_0_2 hRs hRR hA hB hC hD hRconj]

/-- **Balonin (propus) Gram identity**: when `A, B, D` are `G`-invariant, `C = B`, and `R` is a
symmetric involution satisfying `R * M * R = Mᵀ` on `G`-invariant matrices,
`baloninArray R A B B D * (baloninArray R A B B D)ᵀ` equals
`(1 : Matrix (Fin 4) (Fin 4) α) ⊗ₖ (A * Aᵀ + (2 : α) • (B * Bᵀ) + D * Dᵀ)`. -/
theorem baloninArray_mul_transpose {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [CommRing α] {R A B D : Matrix G G α} (hRs : R.IsSymm) (hRR : R * R = 1)
    (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) (hD : IsGroupInvariant D)
    (hRconj : ∀ M : Matrix G G α, IsGroupInvariant M → R * M * R = Mᵀ) :
    baloninArray R A B B D * (baloninArray R A B B D)ᵀ =
      (1 : Matrix (Fin 4) (Fin 4) α) ⊗ₖ (A * Aᵀ + (2 : α) • (B * Bᵀ) + D * Dᵀ) := by
  rw [baloninArray_def, blockMatrix4_transpose, blockMatrix4_mul,
    ← blockMatrix4_diag_eq_one_kronecker]
  congr 1
  funext r s
  have hmul_rev_sq : ∀ {M : Matrix G G α}, IsGroupInvariant M →
      (M * R) * (M * R)ᵀ = M * Mᵀ := fun {M} hM ↦ by
    rw [(isSymm_mul_rev hRs hRR hRconj hM).eq]
    exact mul_rev_mul_mul_rev hRconj M hM
  have hrev_mul_sq : ∀ {M : Matrix G G α}, IsGroupInvariant M →
      (R * M) * (R * M)ᵀ = M * Mᵀ := fun {M} hM ↦ by
    rw [(isSymm_rev_mul hRs hRR hRconj hM).eq, rev_mul_mul_rev_mul hRconj hM,
      hM.transpose.mul_comm hM]
  have htwo : (2 : α) • (B * Bᵀ) = B * Bᵀ + B * Bᵀ := two_smul α (B * Bᵀ)
  fin_cases r <;> fin_cases s
  · rw [Fin.sum_univ_four]
    dsimp only [baloninBlock]
    simp only [_root_.Matrix.transpose_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg,
      neg_neg, ite_true]
    rw [hmul_rev_sq hB, hmul_rev_sq hD, htwo]
    abel
  · simpa [sub_self, zero_mul] using balonin_block_0_1 hRs hRR hA hB hB hD hRconj
  · simpa [sub_self, zero_mul] using balonin_block_0_2 hRs hRR hA hB hB hD hRconj
  · simpa using balonin_block_0_3 hRs hRR hA hB hB hD hRconj
  · have h01 : ∑ t : Fin 4, baloninBlock R A B B D 0 t *
        (baloninBlock R A B B D 1 t)ᵀ = 0 := by
      simpa [sub_self, zero_mul] using balonin_block_0_1 hRs hRR hA hB hB hD hRconj
    simpa using blockMatrix4_mul_transpose_lower_eq_zero (baloninBlock R A B B D) h01
  · rw [Fin.sum_univ_four]
    dsimp only [baloninBlock]
    simp only [_root_.Matrix.transpose_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg,
      neg_neg, ite_true]
    rw [hmul_rev_sq hB, hrev_mul_sq hD, hrev_mul_sq hB, htwo]
    abel
  · simpa using balonin_block_1_2 hRs hRR hA hB hB hD hRconj
  · simpa using balonin_block_1_3_eq hRs hRR hA hB hD hRconj
  · have h02 : ∑ t : Fin 4, baloninBlock R A B B D 0 t *
        (baloninBlock R A B B D 2 t)ᵀ = 0 := by
      simpa [sub_self, zero_mul] using balonin_block_0_2 hRs hRR hA hB hB hD hRconj
    simpa using blockMatrix4_mul_transpose_lower_eq_zero (baloninBlock R A B B D) h02
  · simpa using blockMatrix4_mul_transpose_lower_eq_zero (baloninBlock R A B B D)
      (balonin_block_1_2 hRs hRR hA hB hB hD hRconj)
  · rw [Fin.sum_univ_four]
    dsimp only [baloninBlock]
    simp only [_root_.Matrix.transpose_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg,
      neg_neg, ite_true]
    rw [hmul_rev_sq hB, hrev_mul_sq hD, hrev_mul_sq hB, htwo]
    abel
  · simpa using balonin_block_2_3_eq hRs hRR hA hB hD hRconj
  · simpa using blockMatrix4_mul_transpose_lower_eq_zero (baloninBlock R A B B D)
      (balonin_block_0_3 hRs hRR hA hB hB hD hRconj)
  · simpa using blockMatrix4_mul_transpose_lower_eq_zero (baloninBlock R A B B D)
      (balonin_block_1_3_eq hRs hRR hA hB hD hRconj)
  · simpa using blockMatrix4_mul_transpose_lower_eq_zero (baloninBlock R A B B D)
      (balonin_block_2_3_eq hRs hRR hA hB hD hRconj)
  · rw [Fin.sum_univ_four]
    dsimp only [baloninBlock]
    simp only [_root_.Matrix.transpose_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg,
      neg_neg, ite_true]
    rw [hmul_rev_sq hD, hrev_mul_sq hB, htwo]
    abel

/-- Specialized Balonin (propus) Gram identity using `R = PaperLib.Matrix.negShiftPermMatrix c`. -/
theorem baloninArray_negShiftPermMatrix_mul_transpose {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing α] (c : G)
    {A B D : Matrix G G α} (hA : IsGroupInvariant A) (hB : IsGroupInvariant B)
    (hD : IsGroupInvariant D) :
    baloninArray (negShiftPermMatrix c) A B B D *
        (baloninArray (negShiftPermMatrix c) A B B D)ᵀ =
      (1 : Matrix (Fin 4) (Fin 4) α) ⊗ₖ (A * Aᵀ + (2 : α) • (B * Bᵀ) + D * Dᵀ) :=
  baloninArray_mul_transpose (isSymm_negShiftPermMatrix c)
    (negShiftPermMatrix_mul_self c) hA hB hD
    fun _ hM ↦ hM.negShiftPermMatrix_mul_negShiftPermMatrix c

/-- Specialized Balonin (propus) Gram identity using `R = PaperLib.Matrix.negPermMatrix`. -/
theorem baloninArray_negPermMatrix_mul_transpose {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing α]
    {A B D : Matrix G G α} (hA : IsGroupInvariant A) (hB : IsGroupInvariant B)
    (hD : IsGroupInvariant D) :
    baloninArray negPermMatrix A B B D *
        (baloninArray negPermMatrix A B B D)ᵀ =
      (1 : Matrix (Fin 4) (Fin 4) α) ⊗ₖ (A * Aᵀ + (2 : α) • (B * Bᵀ) + D * Dᵀ) := by
  rw [negPermMatrix_def]
  exact baloninArray_negShiftPermMatrix_mul_transpose 0 hA hB hD

/-- Entry-membership preservation for `PaperLib.Matrix.baloninArray`: if all entries of
`A, B, C, D` lie in a negation-closed set `S` and every row and column of `R` is a standard basis
vector, then every entry of `baloninArray R A B C D` lies in `S`. -/
theorem baloninArray_entry_mem_of_row_col {G α : Type*} [Fintype G] [Ring α]
    {R A B C D : Matrix G G α} {S : Set α}
    (hS_neg : ∀ ⦃a⦄, a ∈ S → -a ∈ S)
    (hR_row : ∀ x, ∃ y₀, R x y₀ = 1 ∧ ∀ y, y ≠ y₀ → R x y = 0)
    (hR_col : ∀ y, ∃ x₀, R x₀ y = 1 ∧ ∀ x, x ≠ x₀ → R x y = 0)
    (hA : ∀ x y, A x y ∈ S) (hB : ∀ x y, B x y ∈ S)
    (hC : ∀ x y, C x y ∈ S) (hD : ∀ x y, D x y ∈ S)
    (p q : Fin 4 × G) :
    baloninArray R A B C D p q ∈ S := by
  rcases p with ⟨r, x⟩
  rcases q with ⟨s, y⟩
  have hmul : ∀ {M : Matrix G G α}, (∀ u v, M u v ∈ S) → (M * R) x y ∈ S := by
    intro M hM
    obtain ⟨x₀, hx₀⟩ := mul_entry_of_col hR_col M x y
    rw [hx₀]
    exact hM x x₀
  have hrev : ∀ {M : Matrix G G α}, (∀ u v, M u v ∈ S) → (R * M) x y ∈ S := by
    intro M hM
    obtain ⟨y₀, hy₀⟩ := rev_mul_entry_of_row hR_row M x y
    rw [hy₀]
    exact hM y₀ y
  fin_cases r <;> fin_cases s <;>
    simp only [baloninArray_apply] <;>
    dsimp only [baloninBlock]
  · exact hS_neg (hA x y)
  · exact hmul hB
  · exact hmul hC
  · exact hmul hD
  · exact hmul hB
  · exact hrev hD
  · exact hA x y
  · exact hS_neg (hrev hC)
  · exact hmul hC
  · exact hA x y
  · exact hS_neg (hrev hD)
  · exact hrev hB
  · exact hmul hD
  · exact hS_neg (hrev hC)
  · exact hrev hB
  · exact hA x y

/-- Entry-membership preservation for `PaperLib.Matrix.baloninArray` with permutation matrix
`σ.toPEquiv.toMatrix`. -/
theorem baloninArray_perm_entry_mem {G α : Type*} [Fintype G] [DecidableEq G] [Ring α]
    (σ : Equiv.Perm G) {A B C D : Matrix G G α} {S : Set α}
    (hS_neg : ∀ ⦃a⦄, a ∈ S → -a ∈ S)
    (hA : ∀ x y, A x y ∈ S) (hB : ∀ x y, B x y ∈ S)
    (hC : ∀ x y, C x y ∈ S) (hD : ∀ x y, D x y ∈ S)
    (p q : Fin 4 × G) :
    baloninArray (σ.toPEquiv.toMatrix : Matrix G G α) A B C D p q ∈ S :=
  baloninArray_entry_mem_of_row_col hS_neg
    (perm_toMatrix_row σ) (perm_toMatrix_col σ) hA hB hC hD p q

/-- Entry-membership preservation for `PaperLib.Matrix.baloninArray` with
`R = PaperLib.Matrix.negShiftPermMatrix c`. -/
theorem baloninArray_negShiftPermMatrix_entry_mem {G α : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring α] (c : G)
    {A B C D : Matrix G G α} {S : Set α}
    (hS_neg : ∀ ⦃a⦄, a ∈ S → -a ∈ S)
    (hA : ∀ x y, A x y ∈ S) (hB : ∀ x y, B x y ∈ S)
    (hC : ∀ x y, C x y ∈ S) (hD : ∀ x y, D x y ∈ S)
    (p q : Fin 4 × G) :
    baloninArray (negShiftPermMatrix c) A B C D p q ∈ S :=
  baloninArray_entry_mem_of_row_col hS_neg
    (negShiftPermMatrix_row c) (negShiftPermMatrix_col c) hA hB hC hD p q

/-- Entry-membership preservation for `PaperLib.Matrix.baloninArray` with
`R = PaperLib.Matrix.negPermMatrix`. -/
theorem baloninArray_negPermMatrix_entry_mem {G α : Type*}
    [AddGroup G] [Fintype G] [DecidableEq G] [Ring α]
    {A B C D : Matrix G G α} {S : Set α}
    (hS_neg : ∀ ⦃a⦄, a ∈ S → -a ∈ S)
    (hA : ∀ x y, A x y ∈ S) (hB : ∀ x y, B x y ∈ S)
    (hC : ∀ x y, C x y ∈ S) (hD : ∀ x y, D x y ∈ S)
    (p q : Fin 4 × G) :
    baloninArray negPermMatrix A B C D p q ∈ S :=
  baloninArray_entry_mem_of_row_col hS_neg
    negPermMatrix_row negPermMatrix_col hA hB hC hD p q

end

/-! ### 4. Concrete `[Nontrivial]` witnesses on `ZMod 3` -/

section

private def skewZMod3 : Matrix (ZMod 3) (ZMod 3) ℤ :=
  _root_.Matrix.of fun x y ↦ if y - x = 1 then -1 else 1

private def symmZMod3 : Matrix (ZMod 3) (ZMod 3) ℤ :=
  _root_.Matrix.of fun x y ↦ if y - x = 0 then -1 else 1

private def onesZMod3 : Matrix (ZMod 3) (ZMod 3) ℤ :=
  _root_.Matrix.of fun _ _ ↦ 1

private lemma isGroupInvariant_skewZMod3 : IsGroupInvariant skewZMod3 :=
  (isGroupInvariant_iff_exists_func skewZMod3).mpr ⟨fun g ↦ if g = 1 then -1 else 1, rfl⟩

private lemma isGroupInvariant_symmZMod3 : IsGroupInvariant symmZMod3 :=
  (isGroupInvariant_iff_exists_func symmZMod3).mpr ⟨fun g ↦ if g = 0 then -1 else 1, rfl⟩

private lemma isGroupInvariant_onesZMod3 : IsGroupInvariant onesZMod3 :=
  (isGroupInvariant_iff_exists_func onesZMod3).mpr ⟨fun _ ↦ 1, rfl⟩

private lemma isSkewType_skewZMod3 : IsSkewType skewZMod3 := by
  rw [isSkewType_iff]
  refine ⟨fun x y ↦ ?_, fun x y hxy ↦ ?_⟩
  · simp [skewZMod3]
  · fin_cases x <;> fin_cases y
    all_goals first | exact absurd rfl hxy | decide

private lemma isSymm_symmZMod3 : symmZMod3.IsSymm := by
  ext x y
  simp [symmZMod3, sub_eq_zero, eq_comm]

private lemma isSymm_onesZMod3 : onesZMod3.IsSymm := by
  ext x y
  rfl

private lemma skewZMod3_mem_unitary (x y : ZMod 3) : skewZMod3 x y ∈ (unitary ℤ : Set ℤ) := by
  rw [SetLike.mem_coe, Unitary.mem_iff_eq_one_or_eq_neg_one]
  fin_cases x <;> fin_cases y <;> decide

private lemma symmZMod3_mem_unitary (x y : ZMod 3) : symmZMod3 x y ∈ (unitary ℤ : Set ℤ) := by
  rw [SetLike.mem_coe, Unitary.mem_iff_eq_one_or_eq_neg_one]
  fin_cases x <;> fin_cases y <;> decide

private lemma onesZMod3_mem_unitary (x y : ZMod 3) : onesZMod3 x y ∈ (unitary ℤ : Set ℤ) := by
  rw [SetLike.mem_coe, Unitary.mem_iff_eq_one_or_eq_neg_one]
  exact Or.inl rfl

private lemma gram_sum_zmod3 :
    skewZMod3 * skewZMod3ᵀ + symmZMod3 * symmZMod3ᵀ +
      symmZMod3 * symmZMod3ᵀ + onesZMod3 * onesZMod3ᵀ = (12 : ℤ) • 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> decide

private lemma gram_sum_balonin_zmod3 :
    onesZMod3 * onesZMod3ᵀ + (2 : ℤ) • (symmZMod3 * symmZMod3ᵀ) +
      skewZMod3 * skewZMod3ᵀ = (12 : ℤ) • 1 := by
  rw [two_smul]
  simpa only [add_comm, add_left_comm, add_assoc] using gram_sum_zmod3

private lemma unitary_neg :
    ∀ ⦃a : ℤ⦄, a ∈ (unitary ℤ : Set ℤ) → -a ∈ (unitary ℤ : Set ℤ) := by
  intro a ha
  rw [SetLike.mem_coe, Unitary.mem_iff_eq_one_or_eq_neg_one] at ha ⊢
  rcases ha with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Positive `[Nontrivial]` witness on `ZMod 3` with
`R = PaperLib.Matrix.negShiftPermMatrix (-1 : ZMod 3)`: `PaperLib.Matrix.goethalsSeidelRevArray`
produces an order-`12` skew-type Hadamard matrix satisfying the Kronecker Gram identity. -/
theorem exists_nontrivial_goethalsSeidelRevArray_zmod3 :
    ∃ (A B C D : Matrix (ZMod 3) (ZMod 3) ℤ),
      Nontrivial (Fin 4 × ZMod 3) ∧
      (∀ x y, A x y ∈ unitary ℤ) ∧ (∀ x y, B x y ∈ unitary ℤ) ∧
      (∀ x y, C x y ∈ unitary ℤ) ∧ (∀ x y, D x y ∈ unitary ℤ) ∧
      let R : Matrix (ZMod 3) (ZMod 3) ℤ := negShiftPermMatrix (-1 : ZMod 3)
      let M := goethalsSeidelRevArray R A B C D
      IsSkewType M ∧
      (∀ p q, M p q ∈ unitary ℤ) ∧
      M * Mᵀ = (1 : Matrix (Fin 4) (Fin 4) ℤ) ⊗ₖ (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) ∧
      M.IsHadamard := by
  refine ⟨skewZMod3, symmZMod3, symmZMod3, onesZMod3, inferInstance,
    skewZMod3_mem_unitary, symmZMod3_mem_unitary, symmZMod3_mem_unitary,
    onesZMod3_mem_unitary, ?_⟩
  dsimp only
  have hskew : IsSkewType (goethalsSeidelRevArray (negShiftPermMatrix (-1 : ZMod 3))
      skewZMod3 symmZMod3 symmZMod3 onesZMod3) :=
    isSkewType_skewZMod3.goethalsSeidelRevArray_negShiftPermMatrix (-1)
      isGroupInvariant_symmZMod3 isGroupInvariant_symmZMod3 isGroupInvariant_onesZMod3
  have hmem : ∀ p q, goethalsSeidelRevArray (negShiftPermMatrix (-1 : ZMod 3))
      skewZMod3 symmZMod3 symmZMod3 onesZMod3 p q ∈ unitary ℤ :=
    goethalsSeidelRevArray_negShiftPermMatrix_entry_mem (-1) unitary_neg
      skewZMod3_mem_unitary symmZMod3_mem_unitary symmZMod3_mem_unitary onesZMod3_mem_unitary
  have hgram : goethalsSeidelRevArray (negShiftPermMatrix (-1 : ZMod 3))
        skewZMod3 symmZMod3 symmZMod3 onesZMod3 *
      (goethalsSeidelRevArray (negShiftPermMatrix (-1 : ZMod 3))
        skewZMod3 symmZMod3 symmZMod3 onesZMod3)ᵀ =
      (1 : Matrix (Fin 4) (Fin 4) ℤ) ⊗ₖ
        (skewZMod3 * skewZMod3ᵀ + symmZMod3 * symmZMod3ᵀ +
          symmZMod3 * symmZMod3ᵀ + onesZMod3 * onesZMod3ᵀ) :=
    goethalsSeidelRevArray_negShiftPermMatrix_mul_transpose (-1) isGroupInvariant_skewZMod3
      isGroupInvariant_symmZMod3 isGroupInvariant_symmZMod3 isGroupInvariant_onesZMod3
  refine ⟨hskew, hmem, hgram, ?_⟩
  have hhad_gram : goethalsSeidelRevArray (negShiftPermMatrix (-1 : ZMod 3))
        skewZMod3 symmZMod3 symmZMod3 onesZMod3 *
      (goethalsSeidelRevArray (negShiftPermMatrix (-1 : ZMod 3))
        skewZMod3 symmZMod3 symmZMod3 onesZMod3)ᴴ =
      (Fintype.card (Fin 4 × ZMod 3) : ℤ) • 1 := by
    have hconj : (goethalsSeidelRevArray (negShiftPermMatrix (-1 : ZMod 3))
          skewZMod3 symmZMod3 symmZMod3 onesZMod3)ᴴ =
        (goethalsSeidelRevArray (negShiftPermMatrix (-1 : ZMod 3))
          skewZMod3 symmZMod3 symmZMod3 onesZMod3)ᵀ := by
      ext p q; simp
    rw [hconj, hgram, gram_sum_zmod3, _root_.Matrix.kronecker_smul,
      _root_.Matrix.one_kronecker_one]
    have hcard : (Fintype.card (Fin 4 × ZMod 3) : ℤ) = 12 := by decide
    rw [hcard]
  exact _root_.Matrix.IsHadamard.of_mul_conjTranspose hmem hhad_gram
    ((isRegular_iff_ne_zero).mpr (by decide))

/-- Positive `[Nontrivial]` witness on `ZMod 3` with
`R = PaperLib.Matrix.negShiftPermMatrix (-1 : ZMod 3)`: `PaperLib.Matrix.baloninArray` with equal
middle blocks `B = C` produces an order-`12` symmetric Hadamard matrix satisfying the Kronecker
Gram identity. -/
theorem exists_nontrivial_baloninArray_zmod3 :
    ∃ (A B D : Matrix (ZMod 3) (ZMod 3) ℤ),
      Nontrivial (Fin 4 × ZMod 3) ∧
      (∀ x y, A x y ∈ unitary ℤ) ∧ (∀ x y, B x y ∈ unitary ℤ) ∧
      (∀ x y, D x y ∈ unitary ℤ) ∧
      let R : Matrix (ZMod 3) (ZMod 3) ℤ := negShiftPermMatrix (-1 : ZMod 3)
      let P := baloninArray R A B B D
      P.IsSymm ∧
      (∀ p q, P p q ∈ unitary ℤ) ∧
      P * Pᵀ = (1 : Matrix (Fin 4) (Fin 4) ℤ) ⊗ₖ (A * Aᵀ + (2 : ℤ) • (B * Bᵀ) + D * Dᵀ) ∧
      P.IsHadamard := by
  refine ⟨onesZMod3, symmZMod3, skewZMod3, inferInstance,
    onesZMod3_mem_unitary, symmZMod3_mem_unitary, skewZMod3_mem_unitary, ?_⟩
  dsimp only
  have hsymm : (baloninArray (negShiftPermMatrix (-1 : ZMod 3))
      onesZMod3 symmZMod3 symmZMod3 skewZMod3).IsSymm :=
    isSymm_baloninArray_negShiftPermMatrix (-1) isSymm_onesZMod3
      isGroupInvariant_symmZMod3 isGroupInvariant_symmZMod3 isGroupInvariant_skewZMod3
  have hmem : ∀ p q, baloninArray (negShiftPermMatrix (-1 : ZMod 3))
      onesZMod3 symmZMod3 symmZMod3 skewZMod3 p q ∈ unitary ℤ :=
    baloninArray_negShiftPermMatrix_entry_mem (-1) unitary_neg
      onesZMod3_mem_unitary symmZMod3_mem_unitary symmZMod3_mem_unitary skewZMod3_mem_unitary
  have hgram : baloninArray (negShiftPermMatrix (-1 : ZMod 3))
        onesZMod3 symmZMod3 symmZMod3 skewZMod3 *
      (baloninArray (negShiftPermMatrix (-1 : ZMod 3))
        onesZMod3 symmZMod3 symmZMod3 skewZMod3)ᵀ =
      (1 : Matrix (Fin 4) (Fin 4) ℤ) ⊗ₖ
        (onesZMod3 * onesZMod3ᵀ + (2 : ℤ) • (symmZMod3 * symmZMod3ᵀ) +
          skewZMod3 * skewZMod3ᵀ) :=
    baloninArray_negShiftPermMatrix_mul_transpose (-1) isGroupInvariant_onesZMod3
      isGroupInvariant_symmZMod3 isGroupInvariant_skewZMod3
  refine ⟨hsymm, hmem, hgram, ?_⟩
  have hhad_gram : baloninArray (negShiftPermMatrix (-1 : ZMod 3))
        onesZMod3 symmZMod3 symmZMod3 skewZMod3 *
      (baloninArray (negShiftPermMatrix (-1 : ZMod 3))
        onesZMod3 symmZMod3 symmZMod3 skewZMod3)ᴴ =
      (Fintype.card (Fin 4 × ZMod 3) : ℤ) • 1 := by
    have hconj : (baloninArray (negShiftPermMatrix (-1 : ZMod 3))
          onesZMod3 symmZMod3 symmZMod3 skewZMod3)ᴴ =
        (baloninArray (negShiftPermMatrix (-1 : ZMod 3))
          onesZMod3 symmZMod3 symmZMod3 skewZMod3)ᵀ := by
      ext p q; simp
    rw [hconj, hgram, gram_sum_balonin_zmod3, _root_.Matrix.kronecker_smul,
      _root_.Matrix.one_kronecker_one]
    have hcard : (Fintype.card (Fin 4 × ZMod 3) : ℤ) = 12 := by decide
    rw [hcard]
  exact _root_.Matrix.IsHadamard.of_mul_conjTranspose hmem hhad_gram
    ((isRegular_iff_ne_zero).mpr (by decide))

/-- Negative sharpness witness on `ZMod 3` with
`R = PaperLib.Matrix.negShiftPermMatrix (-1 : ZMod 3)`: when `B ≠ C` (even with `A.IsSymm`, all
blocks `G`-invariant and `{±1}`-valued), the Gram product `P * Pᵀ` of `P = baloninArray R A B C D`
has nonzero `((0, 0), (1, 0))` and `((1, 0), (0, 0))` entries and is therefore not block-diagonal
`1 ⊗ₖ K` for any `K`. -/
theorem exists_baloninArray_ne_not_blockDiag_zmod3 :
    ∃ (A B C D : Matrix (ZMod 3) (ZMod 3) ℤ),
      A.IsSymm ∧ IsGroupInvariant A ∧ IsGroupInvariant B ∧
      IsGroupInvariant C ∧ IsGroupInvariant D ∧ B ≠ C ∧
      let R : Matrix (ZMod 3) (ZMod 3) ℤ := negShiftPermMatrix (-1 : ZMod 3)
      let P := baloninArray R A B C D
      (P * Pᵀ) (0, 0) (1, 0) ≠ 0 ∧
      (P * Pᵀ) (1, 0) (0, 0) ≠ 0 ∧
      ∀ K : Matrix (ZMod 3) (ZMod 3) ℤ,
        P * Pᵀ ≠ (1 : Matrix (Fin 4) (Fin 4) ℤ) ⊗ₖ K := by
  refine ⟨onesZMod3, onesZMod3, -onesZMod3, -onesZMod3, isSymm_onesZMod3,
    isGroupInvariant_onesZMod3, isGroupInvariant_onesZMod3,
    isGroupInvariant_onesZMod3.neg, isGroupInvariant_onesZMod3.neg, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [onesZMod3] at h00
  · dsimp only
    let R : Matrix (ZMod 3) (ZMod 3) ℤ := negShiftPermMatrix (-1 : ZMod 3)
    let P := baloninArray R onesZMod3 onesZMod3 (-onesZMod3) (-onesZMod3)
    have h01 : (P * Pᵀ) (0, 0) (1, 0) ≠ 0 := by
      rw [baloninArray_mul_transpose_block_0_1 (isSymm_negShiftPermMatrix (-1))
        (negShiftPermMatrix_mul_self (-1)) isGroupInvariant_onesZMod3
        isGroupInvariant_onesZMod3 isGroupInvariant_onesZMod3.neg
        isGroupInvariant_onesZMod3.neg
        fun _ hM ↦ hM.negShiftPermMatrix_mul_negShiftPermMatrix (-1)]
      have hval : ((onesZMod3 - -onesZMod3) *
          (-onesZMod3 - onesZMod3 * R)) 0 0 = -12 := by
        decide
      rw [hval]
      norm_num
    have h10 : (P * Pᵀ) (1, 0) (0, 0) ≠ 0 := by
      have hsym : (P * Pᵀ)ᵀ = P * Pᵀ := by
        rw [_root_.Matrix.transpose_mul, _root_.Matrix.transpose_transpose]
      have heq : (P * Pᵀ) (1, 0) (0, 0) = (P * Pᵀ) (0, 0) (1, 0) := by
        simpa using congrFun (congrFun hsym (0, 0)) (1, 0)
      simpa [heq] using h01
    refine ⟨h01, h10, fun K hK ↦ h01 ?_⟩
    have hentry := congrFun (congrFun hK (0, 0)) (1, 0)
    simpa using hentry

end

end Matrix

end PaperLib
