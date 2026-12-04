module

public import PaperLib.Analysis.EquiangularTightFrame.SkewConference
public import PaperLib.NumberTheory.LegendreSymbol.PaleySeidel
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.LinearAlgebra.Matrix.HadamardMatrix.Conjecture

/-!
# Normalized Hadamard Matrices, Symmetric Conference Matrices, and Paley Constructions

This module develops real Hadamard matrix characterizations, orthogonal-group rescaling, even-order
consequences of the classical `4 ∣ n` divisibility obstruction (imported from
`PaperLib.LinearAlgebra.Matrix.HadamardMatrix.Conjecture`), diagonal unitary scaling, explicit
column and row-column sign normalization, symmetric conference matrices, Kronecker doubling, and
Paley's Type I and Type II Hadamard constructions over finite fields:

1. **Real Hadamard matrices, orthogonal rescaling, and even-order consequence**: entrywise `±1`,
   unit-magnitude, and square-one properties on `Matrix n n ℝ`, the one-sided equivalence
   `PaperLib.Matrix.isHadamard_real_iff` (valid for empty and nonempty index types alike),
   rescaling by `(√n)⁻¹` into `Matrix.orthogonalGroup n ℝ`, and evenness for `1 < card n`
   (`PaperLib.Matrix.IsHadamard.even_card_of_real`).
2. **Diagonal unitary scaling and sign normalization**: left and right multiplication by diagonal
   unitary matrices (`PaperLib.Matrix.IsHadamard.diagonal_mul`,
   `PaperLib.Matrix.IsHadamard.mul_diagonal`), column normalization
   `PaperLib.Matrix.normalizeHadamardCol`, and row-column normalization
   `PaperLib.Matrix.normalizeHadamardRowCol` (preserving symmetry at diagonal pivots `(i₀, i₀)`).
3. **Skew-conference matrices and Paley Type I Hadamard matrices**: passage from a real
   skew-conference matrix `C` to Hadamard matrices `1 + C` and `1 - C`, the Paley Type I matrix
   `PaperLib.Matrix.paleyHadamardTypeI F = 1 - paleySkewConferenceMatrix F` on `Option F` (whose
   `none` column is identically `1`) for `Fintype.card F % 4 = 3`, and its `0`-column-normalized
   `Fin (Fintype.card F + 1)` counterpart `PaperLib.Matrix.paleyHadamardTypeIFin`.
4. **Symmetric conference matrices and Paley Type II Hadamard matrices**: the predicate
   `PaperLib.Matrix.IsSymmConferenceMatrix`, the `2 × 2` Kronecker doubling
   `PaperLib.Matrix.hadamardOfSymmConference` producing a symmetric Hadamard matrix on
   `m × Fin 2`, the bordered Paley symmetric conference matrix
   `PaperLib.Matrix.paleySymmConferenceMatrix F` on `Option F` extending
   `-FiniteField.paleySeidelMatrix F` for `Fintype.card F % 4 = 1`, and Paley's Type II symmetric
   Hadamard matrices `PaperLib.Matrix.paleyHadamardTypeII` and
   `PaperLib.Matrix.paleyHadamardTypeIIFin`.
5. **Concrete `[Nontrivial]` and obstruction witnesses**: Paley Type I Hadamard matrices of orders
   `4, 8, 12` over `ZMod 3`, `ZMod 7`, `ZMod 11`, the symmetric Paley Type II Hadamard matrix of
   order `12` over `ZMod 5`, normalized `Fin`-indexed witnesses at orders `4, 8, 12`, and negative
   witnesses for `Fin 4` symmetric conference matrices.

## Main declarations

- Real Hadamard API (`PaperLib.Matrix`): `PaperLib.Matrix.IsHadamard.apply_eq_one_or_neg_one`,
  `PaperLib.Matrix.IsHadamard.abs_apply`, `PaperLib.Matrix.IsHadamard.sq_apply`,
  `PaperLib.Matrix.isHadamard_real_iff`,
  `PaperLib.Matrix.IsHadamard.inv_sqrt_smul_mem_orthogonalGroup`,
  `PaperLib.Matrix.IsHadamard.one_div_sqrt_smul_mem_orthogonalGroup`,
  `PaperLib.Matrix.IsHadamard.even_card_of_real`.
- Diagonal unitary scaling and sign normalization (`PaperLib.Matrix`):
  `PaperLib.Matrix.IsHadamard.diagonal_mul`, `PaperLib.Matrix.IsHadamard.mul_diagonal`,
  `PaperLib.Matrix.normalizeHadamardCol`, `PaperLib.Matrix.normalizeHadamardCol_def`,
  `PaperLib.Matrix.normalizeHadamardCol_apply`,
  `PaperLib.Matrix.IsHadamard.normalizeHadamardCol`,
  `PaperLib.Matrix.IsHadamard.normalizeHadamardCol_col`,
  `PaperLib.Matrix.normalizeHadamardRowCol`, `PaperLib.Matrix.normalizeHadamardRowCol_def`,
  `PaperLib.Matrix.normalizeHadamardRowCol_apply`,
  `PaperLib.Matrix.IsHadamard.normalizeHadamardRowCol`,
  `PaperLib.Matrix.IsHadamard.normalizeHadamardRowCol_col`,
  `PaperLib.Matrix.IsHadamard.normalizeHadamardRowCol_row`,
  `PaperLib.Matrix.IsSymm.normalizeHadamardRowCol_self`.
- Skew-conference and Paley Type I Hadamard matrices (`PaperLib.Matrix`):
  `PaperLib.Matrix.IsSkewConferenceMatrix.isHadamard_one_add`,
  `PaperLib.Matrix.IsSkewConferenceMatrix.isHadamard_one_sub`,
  `PaperLib.Matrix.paleyHadamardTypeI`, `PaperLib.Matrix.paleyHadamardTypeI_def`,
  `PaperLib.Matrix.paleyHadamardTypeI_none_none`,
  `PaperLib.Matrix.paleyHadamardTypeI_none_some`,
  `PaperLib.Matrix.paleyHadamardTypeI_some_none`,
  `PaperLib.Matrix.paleyHadamardTypeI_some_some`,
  `PaperLib.Matrix.paleyHadamardTypeI_col_none`,
  `PaperLib.Matrix.isHadamard_paleyHadamardTypeI`,
  `PaperLib.Matrix.paleyHadamardTypeIFin`, `PaperLib.Matrix.paleyHadamardTypeIFin_def`,
  `PaperLib.Matrix.isHadamard_paleyHadamardTypeIFin`,
  `PaperLib.Matrix.paleyHadamardTypeIFin_col_zero`.
- Symmetric conference and Paley Type II Hadamard matrices (`PaperLib.Matrix`):
  `PaperLib.Matrix.IsSymmConferenceMatrix`, `PaperLib.Matrix.isSymmConferenceMatrix_def`,
  `PaperLib.Matrix.isSymmConferenceMatrix_iff`, `PaperLib.Matrix.IsSymmConferenceMatrix.isSymm`,
  `PaperLib.Matrix.hadamardOfSymmConference`, `PaperLib.Matrix.hadamardOfSymmConference_def`,
  `PaperLib.Matrix.hadamardOfSymmConference_apply`,
  `PaperLib.Matrix.IsSymmConferenceMatrix.isSymm_hadamardOfSymmConference`,
  `PaperLib.Matrix.IsSymmConferenceMatrix.isHadamard_hadamardOfSymmConference`,
  `PaperLib.Matrix.paleySymmConferenceMatrix`, `PaperLib.Matrix.paleySymmConferenceMatrix_def`,
  `PaperLib.Matrix.paleySymmConferenceMatrix_none_none`,
  `PaperLib.Matrix.paleySymmConferenceMatrix_none_some`,
  `PaperLib.Matrix.paleySymmConferenceMatrix_some_none`,
  `PaperLib.Matrix.paleySymmConferenceMatrix_some_some`,
  `PaperLib.Matrix.paleySymmConferenceMatrix_some_some_eq_neg_paleySeidelMatrix`,
  `PaperLib.Matrix.isSymmConferenceMatrix_paleySymmConferenceMatrix`,
  `PaperLib.Matrix.paleyHadamardTypeII`, `PaperLib.Matrix.paleyHadamardTypeII_def`,
  `PaperLib.Matrix.isSymm_paleyHadamardTypeII`,
  `PaperLib.Matrix.isHadamard_paleyHadamardTypeII`,
  `PaperLib.Matrix.paleyHadamardTypeIIFin`, `PaperLib.Matrix.paleyHadamardTypeIIFin_def`,
  `PaperLib.Matrix.isHadamard_paleyHadamardTypeIIFin`,
  `PaperLib.Matrix.isSymm_paleyHadamardTypeIIFin`,
  `PaperLib.Matrix.paleyHadamardTypeIIFin_col_zero`,
  `PaperLib.Matrix.paleyHadamardTypeIIFin_row_zero`.
- Concrete witnesses (`PaperLib.Matrix`):
  `PaperLib.Matrix.isHadamard_paleyTypeI_zmod_three`,
  `PaperLib.Matrix.isHadamard_paleyTypeI_zmod_seven`,
  `PaperLib.Matrix.isHadamard_paleyTypeI_zmod_eleven`,
  `PaperLib.Matrix.isHadamard_paleyTypeII_zmod_five`,
  `PaperLib.Matrix.exists_isHadamard_fin_four`,
  `PaperLib.Matrix.exists_isHadamard_fin_eight`,
  `PaperLib.Matrix.exists_isHadamard_fin_twelve`,
  `PaperLib.Matrix.exists_isSymm_isHadamard_fin_twelve`,
  `PaperLib.Matrix.not_isSymmConferenceMatrix_one_fin_four`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Kronecker

/-! ### 1. Real Hadamard Matrices, Orthogonal Rescaling, and Divisibility Obstruction -/

section RealHadamard

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every entry of a real Hadamard matrix equals `1` or `-1`. -/
theorem IsHadamard.apply_eq_one_or_neg_one {A : Matrix n n ℝ} (hA : A.IsHadamard) (i j : n) :
    A i j = 1 ∨ A i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hA.apply_mem i j)

/-- Every entry of a real Hadamard matrix has absolute value `1`. -/
theorem IsHadamard.abs_apply {A : Matrix n n ℝ} (hA : A.IsHadamard) (i j : n) :
    |A i j| = 1 := by
  rcases IsHadamard.apply_eq_one_or_neg_one hA i j with h | h <;> simp [h]

/-- Every entry of a real Hadamard matrix squares to `1`. -/
theorem IsHadamard.sq_apply {A : Matrix n n ℝ} (hA : A.IsHadamard) (i j : n) :
    A i j ^ 2 = 1 := by
  rcases IsHadamard.apply_eq_one_or_neg_one hA i j with h | h <;> simp [h]

/-- A real square matrix `A : Matrix n n ℝ` is Hadamard if and only if all of its entries lie in
`{1, -1}` and `A * Aᵀ = (Fintype.card n : ℝ) • 1`. -/
theorem isHadamard_real_iff {A : Matrix n n ℝ} :
    A.IsHadamard ↔
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * Aᵀ = (Fintype.card n : ℝ) • 1 := by
  refine ⟨fun hA ↦
    ⟨IsHadamard.apply_eq_one_or_neg_one hA, by simpa using hA.mul_conjTranspose⟩, ?_⟩
  rintro ⟨hpm, hmul⟩
  have hentry : ∀ i j, A i j ∈ unitary ℝ := fun i j ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hpm i j)
  have hmulH : A * Aᴴ = (Fintype.card n : ℝ) • (1 : Matrix n n ℝ) := by
    simpa using hmul
  by_cases hne : Nonempty n
  · have hreg : IsRegular (Fintype.card n : ℝ) :=
      IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact IsHadamard.of_mul_conjTranspose hentry hmulH hreg
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact ⟨hentry, hmulH, Subsingleton.elim _ _⟩

/-- Rescaling a nonempty real Hadamard matrix `A : Matrix n n ℝ` by `(√(card n))⁻¹` yields an
element of `Matrix.orthogonalGroup n ℝ`. -/
theorem IsHadamard.inv_sqrt_smul_mem_orthogonalGroup [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHadamard) :
    ((Real.sqrt (Fintype.card n))⁻¹ • A) ∈ Matrix.orthogonalGroup n ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hpos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hAT : A * Aᵀ = (Fintype.card n : ℝ) • (1 : Matrix n n ℝ) := by
    simpa using hA.mul_conjTranspose
  have hscalar : (Real.sqrt (Fintype.card n))⁻¹ * (Real.sqrt (Fintype.card n))⁻¹ *
      (Fintype.card n : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  rw [Matrix.transpose_smul, smul_mul_smul_comm, hAT, smul_smul, hscalar, one_smul]

/-- Rescaling a nonempty real Hadamard matrix `A : Matrix n n ℝ` by `1 / √(card n)` yields an
element of `Matrix.orthogonalGroup n ℝ`. -/
theorem IsHadamard.one_div_sqrt_smul_mem_orthogonalGroup [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHadamard) :
    ((1 / Real.sqrt (Fintype.card n)) • A) ∈ Matrix.orthogonalGroup n ℝ := by
  simpa only [one_div] using IsHadamard.inv_sqrt_smul_mem_orthogonalGroup hA

/-- Any real Hadamard matrix of order `1 < Fintype.card n` has even order. -/
theorem IsHadamard.even_card_of_real {A : Matrix n n ℝ} (hA : A.IsHadamard)
    (hcard : 1 < Fintype.card n) : Even (Fintype.card n) := by
  by_cases h2 : Fintype.card n = 2
  · rw [h2]
    exact ⟨1, rfl⟩
  · have h4 : 4 ∣ Fintype.card n := IsHadamard.four_dvd_card_of_real hA (by omega)
    exact even_iff_two_dvd.mpr (dvd_trans ⟨2, rfl⟩ h4)

end RealHadamard

/-! ### 2. Diagonal Unitary Scaling and Sign Normalization -/

section DiagonalUnitary

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- Left-multiplying a Hadamard matrix by a diagonal matrix with unitary diagonal entries yields a
Hadamard matrix. -/
theorem IsHadamard.diagonal_mul {A : Matrix n n R} (hA : A.IsHadamard) {d : n → R}
    (hd : ∀ i, d i ∈ unitary R) : (Matrix.diagonal d * A).IsHadamard where
  apply_mem i j := by
    rw [Matrix.diagonal_mul]
    exact mul_mem (hd i) (hA.apply_mem i j)
  mul_conjTranspose := by
    have hd_one : Matrix.diagonal d * Matrix.diagonal (star d) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := n) (α := R) using 2
      ext i
      exact Unitary.mul_star_self_of_mem (hd i)
    calc
      (Matrix.diagonal d * A) * (Matrix.diagonal d * A)ᴴ
        = Matrix.diagonal d * (A * Aᴴ) * Matrix.diagonal (star d) := by
            rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = (Fintype.card n : R) • (Matrix.diagonal d * Matrix.diagonal (star d)) := by
            rw [hA.mul_conjTranspose, mul_smul_comm, Matrix.mul_one, smul_mul_assoc]
      _ = (Fintype.card n : R) • (1 : Matrix n n R) := by rw [hd_one]
  conjTranspose_mul := by
    have hd_one : Matrix.diagonal (star d) * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := n) (α := R) using 2
      ext i
      exact Unitary.star_mul_self_of_mem (hd i)
    calc
      (Matrix.diagonal d * A)ᴴ * (Matrix.diagonal d * A)
        = Aᴴ * (Matrix.diagonal (star d) * Matrix.diagonal d) * A := by
            rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hd_one, Matrix.mul_one]
      _ = (Fintype.card n : R) • (1 : Matrix n n R) := hA.conjTranspose_mul

/-- Right-multiplying a Hadamard matrix by a diagonal matrix with unitary diagonal entries yields a
Hadamard matrix. -/
theorem IsHadamard.mul_diagonal {A : Matrix n n R} (hA : A.IsHadamard) {d : n → R}
    (hd : ∀ i, d i ∈ unitary R) : (A * Matrix.diagonal d).IsHadamard := by
  rw [← isHadamard_transpose_iff, Matrix.transpose_mul, Matrix.diagonal_transpose]
  exact IsHadamard.diagonal_mul hA.transpose hd

end DiagonalUnitary

section SignNormalization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Sign normalization of `A : Matrix n n ℝ` along pivot column `j₀`, multiplying each row `i` by
`A i j₀`. -/
@[expose] def normalizeHadamardCol (A : Matrix n n ℝ) (j₀ : n) : Matrix n n ℝ :=
  Matrix.diagonal (fun i ↦ A i j₀) * A

theorem normalizeHadamardCol_def (A : Matrix n n ℝ) (j₀ : n) :
    normalizeHadamardCol A j₀ = Matrix.diagonal (fun i ↦ A i j₀) * A := rfl

@[simp, grind =]
theorem normalizeHadamardCol_apply (A : Matrix n n ℝ) (j₀ i j : n) :
    normalizeHadamardCol A j₀ i j = A i j₀ * A i j := by
  rw [normalizeHadamardCol_def, Matrix.diagonal_mul]

/-- Column sign normalization preserves the real Hadamard property. -/
theorem IsHadamard.normalizeHadamardCol {A : Matrix n n ℝ} (hA : A.IsHadamard) (j₀ : n) :
    (normalizeHadamardCol A j₀).IsHadamard :=
  IsHadamard.diagonal_mul hA fun i ↦ hA.apply_mem i j₀

/-- Every entry in pivot column `j₀` of `PaperLib.Matrix.normalizeHadamardCol A j₀` equals `1`
when `A` is a real Hadamard matrix. -/
@[grind =]
theorem IsHadamard.normalizeHadamardCol_col {A : Matrix n n ℝ} (hA : A.IsHadamard) (j₀ i : n) :
    PaperLib.Matrix.normalizeHadamardCol A j₀ i j₀ = 1 := by
  rw [normalizeHadamardCol_apply, ← sq]
  exact IsHadamard.sq_apply hA i j₀

/-- Simultaneous row and column sign normalization of `A : Matrix n n ℝ` at pivot `(i₀, j₀)`,
canonicalizing both column `j₀` and row `i₀` to all `+1` entries when `A` is Hadamard. -/
@[expose] def normalizeHadamardRowCol (A : Matrix n n ℝ) (i₀ j₀ : n) : Matrix n n ℝ :=
  Matrix.diagonal (fun i ↦ A i j₀) * A * Matrix.diagonal (fun j ↦ A i₀ j₀ * A i₀ j)

theorem normalizeHadamardRowCol_def (A : Matrix n n ℝ) (i₀ j₀ : n) :
    normalizeHadamardRowCol A i₀ j₀ =
      Matrix.diagonal (fun i ↦ A i j₀) * A * Matrix.diagonal (fun j ↦ A i₀ j₀ * A i₀ j) := rfl

@[simp, grind =]
theorem normalizeHadamardRowCol_apply (A : Matrix n n ℝ) (i₀ j₀ i j : n) :
    normalizeHadamardRowCol A i₀ j₀ i j = A i j₀ * A i j * (A i₀ j₀ * A i₀ j) := by
  rw [normalizeHadamardRowCol_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Row-column sign normalization preserves the real Hadamard property. -/
theorem IsHadamard.normalizeHadamardRowCol {A : Matrix n n ℝ} (hA : A.IsHadamard) (i₀ j₀ : n) :
    (normalizeHadamardRowCol A i₀ j₀).IsHadamard :=
  IsHadamard.mul_diagonal (IsHadamard.diagonal_mul hA fun i ↦ hA.apply_mem i j₀)
    fun j ↦ mul_mem (hA.apply_mem i₀ j₀) (hA.apply_mem i₀ j)

/-- Every entry in pivot column `j₀` of `PaperLib.Matrix.normalizeHadamardRowCol A i₀ j₀` equals
`1` when `A` is a real Hadamard matrix. -/
theorem IsHadamard.normalizeHadamardRowCol_col {A : Matrix n n ℝ} (hA : A.IsHadamard)
    (i₀ j₀ i : n) :
    PaperLib.Matrix.normalizeHadamardRowCol A i₀ j₀ i j₀ = 1 := by
  rw [normalizeHadamardRowCol_apply, ← sq, ← sq, IsHadamard.sq_apply hA i j₀,
    IsHadamard.sq_apply hA i₀ j₀, mul_one]

/-- Every entry in pivot row `i₀` of `PaperLib.Matrix.normalizeHadamardRowCol A i₀ j₀` equals `1`
when `A` is a real Hadamard matrix. -/
theorem IsHadamard.normalizeHadamardRowCol_row {A : Matrix n n ℝ} (hA : A.IsHadamard)
    (i₀ j₀ j : n) :
    PaperLib.Matrix.normalizeHadamardRowCol A i₀ j₀ i₀ j = 1 := by
  rw [normalizeHadamardRowCol_apply,
    show A i₀ j₀ * A i₀ j * (A i₀ j₀ * A i₀ j) = A i₀ j₀ ^ 2 * A i₀ j ^ 2 by ring,
    IsHadamard.sq_apply hA i₀ j₀, IsHadamard.sq_apply hA i₀ j, mul_one]

/-- Row-column sign normalization at a diagonal pivot `(i₀, i₀)` preserves symmetry. -/
theorem IsSymm.normalizeHadamardRowCol_self {A : Matrix n n ℝ} (hA : A.IsSymm) (i₀ : n) :
    (normalizeHadamardRowCol A i₀ i₀).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, normalizeHadamardRowCol_apply, hA.apply]
  ring

end SignNormalization

/-! ### 3. Skew-Conference Matrices and Paley's Type I Construction -/

section SkewConferenceHadamard

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Adding the identity matrix to a real skew-conference matrix yields a real Hadamard matrix. -/
theorem IsSkewConferenceMatrix.isHadamard_one_add {C : Matrix n n ℝ}
    (hC : C.IsSkewConferenceMatrix) : (1 + C).IsHadamard := by
  obtain ⟨hskew, hdiag, hoff, hmul⟩ := isSkewConferenceMatrix_iff.mp hC
  rw [isHadamard_real_iff]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      left
      simp [hdiag i]
    · simpa [Matrix.one_apply_ne hij] using hoff i j hij
  · by_cases hne : Nonempty n
    · have hpos : 1 ≤ Fintype.card n := Fintype.card_pos
      calc
        (1 + C) * (1 + C)ᵀ
          = 1 + (C + Cᵀ) + C * Cᵀ := by
              simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul,
                Matrix.mul_add, Matrix.mul_one, Matrix.one_mul]
              abel
        _ = (1 : Matrix n n ℝ) + ((Fintype.card n - 1 : ℕ) : ℝ) • (1 : Matrix n n ℝ) := by
              rw [hmul, hskew, add_neg_cancel, add_zero]
        _ = (Fintype.card n : ℝ) • (1 : Matrix n n ℝ) := by
              nth_rw 1 [← one_smul ℝ (1 : Matrix n n ℝ)]
              rw [← add_smul]
              congr 1
              rw [Nat.cast_sub hpos, Nat.cast_one, add_sub_cancel]
    · have : IsEmpty n := not_nonempty_iff.mp hne
      exact Subsingleton.elim _ _

/-- Subtracting a real skew-conference matrix from the identity matrix yields a real Hadamard
matrix. -/
theorem IsSkewConferenceMatrix.isHadamard_one_sub {C : Matrix n n ℝ}
    (hC : C.IsSkewConferenceMatrix) : (1 - C).IsHadamard := by
  obtain ⟨hskew, -, -, -⟩ := isSkewConferenceMatrix_iff.mp hC
  have htr : (1 + C)ᵀ = 1 - C := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hskew, sub_eq_add_neg]
  exact htr ▸ (IsSkewConferenceMatrix.isHadamard_one_add hC).transpose

end SkewConferenceHadamard

section PaleyTypeI

/-- **Paley Type I Hadamard matrix** on `Option F`, defined as `1 - paleySkewConferenceMatrix F`.
Its `none` column is identically `+1`. -/
@[expose] def paleyHadamardTypeI (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℝ :=
  1 - paleySkewConferenceMatrix F

theorem paleyHadamardTypeI_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleyHadamardTypeI F = 1 - paleySkewConferenceMatrix F := rfl

@[simp, grind =]
theorem paleyHadamardTypeI_none_none (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleyHadamardTypeI F none none = 1 := by
  simp [paleyHadamardTypeI_def]

@[simp, grind =]
theorem paleyHadamardTypeI_none_some (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x : F) :
    paleyHadamardTypeI F none (some x) = -1 := by
  simp [paleyHadamardTypeI_def]

@[simp, grind =]
theorem paleyHadamardTypeI_some_none (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x : F) :
    paleyHadamardTypeI F (some x) none = 1 := by
  simp [paleyHadamardTypeI_def]

@[simp, grind =]
theorem paleyHadamardTypeI_some_some (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x y : F) :
    paleyHadamardTypeI F (some x) (some y) =
      if x = y then 1 else -(quadraticChar F (y - x) : ℝ) := by
  rw [paleyHadamardTypeI_def, Matrix.sub_apply, paleySkewConferenceMatrix_some_some]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hne : (some x : Option F) ≠ some y := fun h ↦ hxy (Option.some.inj h)
    simp [hxy, Matrix.one_apply_ne hne]

/-- Every entry in the `none` column of `PaperLib.Matrix.paleyHadamardTypeI F` equals `1`. -/
theorem paleyHadamardTypeI_col_none (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (a : Option F) :
    paleyHadamardTypeI F a none = 1 := by
  cases a <;> simp

/-- **Paley's Type I Hadamard theorem**: for any finite field `F` with `Fintype.card F % 4 = 3`,
`PaperLib.Matrix.paleyHadamardTypeI F` is a real Hadamard matrix of order `Fintype.card F + 1`. -/
theorem isHadamard_paleyHadamardTypeI (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) :
    (paleyHadamardTypeI F).IsHadamard :=
  IsSkewConferenceMatrix.isHadamard_one_sub (isSkewConferenceMatrix_paleySkewConferenceMatrix F hq)

/-- Standard `Fin (Fintype.card F + 1)`-indexed **Paley Type I Hadamard matrix**, obtained by
reindexing `PaperLib.Matrix.paleyHadamardTypeI F` along `Option F ≃ Fin (Fintype.card F + 1)` and
normalizing column `0` to `+1`. -/
@[expose] noncomputable def paleyHadamardTypeIFin (F : Type*) [Field F] [Fintype F] :
    Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℝ :=
  let _ : DecidableEq F := Classical.decEq F
  let e : Option F ≃ Fin (Fintype.card F + 1) := Fintype.equivFinOfCardEq Fintype.card_option
  normalizeHadamardCol (Matrix.reindex e e (paleyHadamardTypeI F)) 0

theorem paleyHadamardTypeIFin_def (F : Type*) [Field F] [Fintype F] :
    paleyHadamardTypeIFin F =
      let _ : DecidableEq F := Classical.decEq F
      let e : Option F ≃ Fin (Fintype.card F + 1) := Fintype.equivFinOfCardEq Fintype.card_option
      normalizeHadamardCol (Matrix.reindex e e (paleyHadamardTypeI F)) 0 := rfl

private lemma isHadamard_paleyTypeIReindex {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) :
    (let _ : DecidableEq F := Classical.decEq F
     let e : Option F ≃ Fin (Fintype.card F + 1) := Fintype.equivFinOfCardEq Fintype.card_option
     Matrix.reindex e e (paleyHadamardTypeI F)).IsHadamard := by
  let _ : DecidableEq F := Classical.decEq F
  let e : Option F ≃ Fin (Fintype.card F + 1) := Fintype.equivFinOfCardEq Fintype.card_option
  exact (isHadamard_paleyHadamardTypeI F hq).reindex e e

/-- For any finite field `F` with `Fintype.card F % 4 = 3`,
`PaperLib.Matrix.paleyHadamardTypeIFin F` is a real Hadamard matrix of order
`Fintype.card F + 1`. -/
theorem isHadamard_paleyHadamardTypeIFin {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) :
    (paleyHadamardTypeIFin F).IsHadamard :=
  IsHadamard.normalizeHadamardCol (isHadamard_paleyTypeIReindex hq) 0

/-- Every entry in column `0` of `PaperLib.Matrix.paleyHadamardTypeIFin F` equals `1` when
`Fintype.card F % 4 = 3`. -/
theorem paleyHadamardTypeIFin_col_zero {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (i : Fin (Fintype.card F + 1)) :
    paleyHadamardTypeIFin F i 0 = 1 :=
  IsHadamard.normalizeHadamardCol_col (isHadamard_paleyTypeIReindex hq) 0 i

end PaleyTypeI

/-! ### 4. Symmetric Conference Matrices and Paley's Type II Construction -/

section SymmConference

/-- A matrix `S : Matrix n n 𝕜` over `[Ring 𝕜]` is a **symmetric conference matrix** if `Sᵀ = S`,
diagonal entries vanish, off-diagonal entries are `±1`, and `S * S = (card n - 1) • 1`. -/
@[expose] def IsSymmConferenceMatrix {𝕜 n : Type*} [Ring 𝕜] [Fintype n] [DecidableEq n]
    (S : Matrix n n 𝕜) : Prop :=
  Sᵀ = S ∧ (∀ i, S i i = 0) ∧ (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) ∧
    S * S = ((Fintype.card n - 1 : ℕ) : 𝕜) • (1 : Matrix n n 𝕜)

theorem isSymmConferenceMatrix_def {𝕜 n : Type*} [Ring 𝕜] [Fintype n] [DecidableEq n]
    (S : Matrix n n 𝕜) :
    IsSymmConferenceMatrix S =
      (Sᵀ = S ∧ (∀ i, S i i = 0) ∧ (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) ∧
        S * S = ((Fintype.card n - 1 : ℕ) : 𝕜) • (1 : Matrix n n 𝕜)) := rfl

@[grind =]
theorem isSymmConferenceMatrix_iff {𝕜 n : Type*} [Ring 𝕜] [Fintype n] [DecidableEq n]
    {S : Matrix n n 𝕜} :
    IsSymmConferenceMatrix S ↔
      Sᵀ = S ∧ (∀ i, S i i = 0) ∧ (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) ∧
        S * S = ((Fintype.card n - 1 : ℕ) : 𝕜) • (1 : Matrix n n 𝕜) := Iff.rfl

/-- Every symmetric conference matrix is symmetric (`Matrix.IsSymm`). -/
theorem IsSymmConferenceMatrix.isSymm {𝕜 n : Type*} [Ring 𝕜] [Fintype n] [DecidableEq n]
    {S : Matrix n n 𝕜} (hS : IsSymmConferenceMatrix S) : S.IsSymm := hS.1

/-- Kronecker doubling of a real matrix `S : Matrix m m ℝ` via the two anticommuting symmetric
`2 × 2` blocks `[[1, 1], [1, -1]]` and `[[1, -1], [-1, -1]]`. -/
@[expose] def hadamardOfSymmConference {m : Type*} [DecidableEq m] (S : Matrix m m ℝ) :
    Matrix (m × Fin 2) (m × Fin 2) ℝ :=
  (1 : Matrix m m ℝ) ⊗ₖ (Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1) +
    S ⊗ₖ (Matrix.of fun (a b : Fin 2) ↦ if a = 0 ∧ b = 0 then (1 : ℝ) else -1)

theorem hadamardOfSymmConference_def {m : Type*} [DecidableEq m] (S : Matrix m m ℝ) :
    hadamardOfSymmConference S =
      (1 : Matrix m m ℝ) ⊗ₖ (Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1) +
        S ⊗ₖ (Matrix.of fun (a b : Fin 2) ↦ if a = 0 ∧ b = 0 then (1 : ℝ) else -1) := rfl

@[simp, grind =]
theorem hadamardOfSymmConference_apply {m : Type*} [DecidableEq m] (S : Matrix m m ℝ)
    (u v : m × Fin 2) :
    hadamardOfSymmConference S u v =
      (if u.1 = v.1 then (1 : ℝ) else 0) * (if u.2 = 1 ∧ v.2 = 1 then (-1 : ℝ) else 1) +
        S u.1 v.1 * (if u.2 = 0 ∧ v.2 = 0 then (1 : ℝ) else -1) := by
  simp [hadamardOfSymmConference_def, Matrix.one_apply]

private lemma fin2_blockA_transpose :
    (Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1)ᵀ =
      Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

private lemma fin2_blockB_transpose :
    (Matrix.of fun (a b : Fin 2) ↦ if a = 0 ∧ b = 0 then (1 : ℝ) else -1)ᵀ =
      Matrix.of fun (a b : Fin 2) ↦ if a = 0 ∧ b = 0 then (1 : ℝ) else -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

private lemma fin2_blockA_sq :
    (Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1) *
      (Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma fin2_blockB_sq :
    (Matrix.of fun (a b : Fin 2) ↦ if a = 0 ∧ b = 0 then (1 : ℝ) else -1) *
      (Matrix.of fun (a b : Fin 2) ↦ if a = 0 ∧ b = 0 then (1 : ℝ) else -1) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma fin2_blockA_anticomm_blockB :
    (Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1) *
      (Matrix.of fun (a b : Fin 2) ↦ if a = 0 ∧ b = 0 then (1 : ℝ) else -1) +
    (Matrix.of fun (a b : Fin 2) ↦ if a = 0 ∧ b = 0 then (1 : ℝ) else -1) *
      (Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1) = 0 := by
  ext a b
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> norm_num

/-- For any real symmetric conference matrix `S`, `Matrix.hadamardOfSymmConference S` is symmetric.
-/
theorem IsSymmConferenceMatrix.isSymm_hadamardOfSymmConference {m : Type*} [Fintype m]
    [DecidableEq m] {S : Matrix m m ℝ} (hS : IsSymmConferenceMatrix S) :
    (hadamardOfSymmConference S).IsSymm := by
  rw [Matrix.IsSymm, hadamardOfSymmConference_def, Matrix.transpose_add,
    ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    hS.isSymm.eq, fin2_blockA_transpose, fin2_blockB_transpose]

/-- **Kronecker doubling theorem**: if `S : Matrix m m ℝ` is a real symmetric conference matrix,
then `PaperLib.Matrix.hadamardOfSymmConference S` is a real Hadamard matrix of order
`2 * Fintype.card m`. -/
theorem IsSymmConferenceMatrix.isHadamard_hadamardOfSymmConference {m : Type*} [Fintype m]
    [DecidableEq m] {S : Matrix m m ℝ} (hS : IsSymmConferenceMatrix S) :
    (hadamardOfSymmConference S).IsHadamard := by
  obtain ⟨_, hdiag, hoff, hsq⟩ := isSymmConferenceMatrix_iff.mp hS
  rw [isHadamard_real_iff]
  refine ⟨fun u v ↦ ?_, ?_⟩
  · rw [hadamardOfSymmConference_apply]
    by_cases hij : u.1 = v.1
    · simp only [hij, ↓reduceIte, hdiag v.1, one_mul, zero_mul, add_zero]
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    · simp only [hij, ↓reduceIte, zero_mul, zero_add]
      rcases hoff u.1 v.1 hij with h | h <;> rw [h] <;> split_ifs <;> norm_num
  · by_cases hne : Nonempty m
    · have hpos : 1 ≤ Fintype.card m := Fintype.card_pos
      let A₀ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1
      let B₀ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun (a b : Fin 2) ↦ if a = 0 ∧ b = 0 then (1 : ℝ) else -1
      have hHsym : (hadamardOfSymmConference S)ᵀ = hadamardOfSymmConference S :=
        hS.isSymm_hadamardOfSymmConference
      rw [hHsym, hadamardOfSymmConference_def]
      change ((1 : Matrix m m ℝ) ⊗ₖ A₀ + S ⊗ₖ B₀) * ((1 : Matrix m m ℝ) ⊗ₖ A₀ + S ⊗ₖ B₀) = _
      calc
        ((1 : Matrix m m ℝ) ⊗ₖ A₀ + S ⊗ₖ B₀) * ((1 : Matrix m m ℝ) ⊗ₖ A₀ + S ⊗ₖ B₀)
          = ((1 : Matrix m m ℝ) * 1) ⊗ₖ (A₀ * A₀) +
              (((1 : Matrix m m ℝ) * S) ⊗ₖ (A₀ * B₀) + (S * 1) ⊗ₖ (B₀ * A₀)) +
              (S * S) ⊗ₖ (B₀ * B₀) := by
                rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
                  ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                  ← Matrix.mul_kronecker_mul]
                abel
        _ = (1 : Matrix m m ℝ) ⊗ₖ ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
              S ⊗ₖ (A₀ * B₀ + B₀ * A₀) +
              (((Fintype.card m - 1 : ℕ) : ℝ) • (1 : Matrix m m ℝ)) ⊗ₖ
                ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
                simp only [Matrix.mul_one, Matrix.one_mul]
                rw [← Matrix.kronecker_add, fin2_blockA_sq, fin2_blockB_sq, hsq]
        _ = (2 : ℝ) • (1 : Matrix (m × Fin 2) (m × Fin 2) ℝ) +
              (((Fintype.card m - 1 : ℕ) : ℝ) * 2) •
                (1 : Matrix (m × Fin 2) (m × Fin 2) ℝ) := by
                rw [fin2_blockA_anticomm_blockB, Matrix.kronecker_zero, add_zero,
                  Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
                  Matrix.one_kronecker_one, smul_smul]
        _ = (Fintype.card (m × Fin 2) : ℝ) • (1 : Matrix (m × Fin 2) (m × Fin 2) ℝ) := by
                rw [← add_smul, Fintype.card_prod, Fintype.card_fin]
                congr 1
                rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hpos, Nat.cast_one]
                ring
    · have : IsEmpty m := not_nonempty_iff.mp hne
      exact Subsingleton.elim _ _

end SymmConference

section PaleyTypeII

/-- The bordered **Paley symmetric conference matrix** of order `Fintype.card F + 1` on `Option F`
for a finite field `F`. -/
@[expose] noncomputable def paleySymmConferenceMatrix (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some x, some y => (quadraticChar F (x - y) : ℝ)

theorem paleySymmConferenceMatrix_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleySymmConferenceMatrix F =
      Matrix.of fun a b ↦ match a, b with
        | none, none => 0
        | none, some _ => 1
        | some _, none => 1
        | some x, some y => (quadraticChar F (x - y) : ℝ) := rfl

@[simp, grind =]
theorem paleySymmConferenceMatrix_none_none (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleySymmConferenceMatrix F none none = 0 := rfl

@[simp, grind =]
theorem paleySymmConferenceMatrix_none_some (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x : F) : paleySymmConferenceMatrix F none (some x) = 1 := rfl

@[simp, grind =]
theorem paleySymmConferenceMatrix_some_none (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x : F) : paleySymmConferenceMatrix F (some x) none = 1 := rfl

@[simp, grind =]
theorem paleySymmConferenceMatrix_some_some (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x y : F) :
    paleySymmConferenceMatrix F (some x) (some y) = (quadraticChar F (x - y) : ℝ) := rfl

/-- On `F × F`, `PaperLib.Matrix.paleySymmConferenceMatrix F` agrees with the negated Paley--Seidel
matrix `-FiniteField.paleySeidelMatrix F`. -/
theorem paleySymmConferenceMatrix_some_some_eq_neg_paleySeidelMatrix (F : Type*) [Field F]
    [Fintype F] [DecidableEq F] (x y : F) :
    paleySymmConferenceMatrix F (some x) (some y) = -FiniteField.paleySeidelMatrix F x y := by
  simp

/-- **Paley symmetric conference theorem**: for any finite field `F` with `Fintype.card F % 4 = 1`,
`PaperLib.Matrix.paleySymmConferenceMatrix F` is a real symmetric conference matrix of order
`Fintype.card F + 1`. -/
theorem isSymmConferenceMatrix_paleySymmConferenceMatrix {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 4 = 1) :
    IsSymmConferenceMatrix (paleySymmConferenceMatrix F) := by
  have hodd : ringChar F ≠ 2 := by
    intro h2
    have heven : Fintype.card F % 2 = 0 := FiniteField.even_card_of_char_two h2
    omega
  have hCsym : (FiniteField.paleySeidelMatrix F).IsSymm :=
    FiniteField.isSymm_paleySeidelMatrix hq
  have hCsq := FiniteField.paleySeidelMatrix_mul_self hq
  refine ⟨?_, fun a ↦ by cases a <;> simp, fun a b hab ↦ ?_, ?_⟩
  · ext a b
    cases a with
    | none => cases b <;> simp
    | some x => cases b with
      | none => simp
      | some y =>
        rw [Matrix.transpose_apply, paleySymmConferenceMatrix_some_some_eq_neg_paleySeidelMatrix,
          paleySymmConferenceMatrix_some_some_eq_neg_paleySeidelMatrix, hCsym.apply]
  · cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some _ => exact Or.inl rfl
    | some x =>
      cases b with
      | none => exact Or.inl rfl
      | some y =>
        have hne : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (congrArg some h)
        rcases quadraticChar_dichotomy hne with h | h <;> [left; right] <;> simp [h]
  · ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_option,
      Nat.add_sub_cancel]
    cases a with
    | none =>
      cases b with
      | none => simp [Fintype.sum_option]
      | some y =>
        rw [Fintype.sum_option]
        simp only [reduceCtorEq, ↓reduceIte, mul_zero, paleySymmConferenceMatrix_none_none,
          paleySymmConferenceMatrix_none_some, zero_mul, zero_add, one_mul,
          paleySymmConferenceMatrix_some_some_eq_neg_paleySeidelMatrix, Finset.sum_neg_distrib,
          FiniteField.sum_paleySeidelMatrix_col hodd y, neg_zero]
    | some x =>
      cases b with
      | none =>
        rw [Fintype.sum_option]
        simp only [reduceCtorEq, ↓reduceIte, mul_zero, paleySymmConferenceMatrix_some_none,
          paleySymmConferenceMatrix_none_none, mul_one, zero_add,
          paleySymmConferenceMatrix_some_some_eq_neg_paleySeidelMatrix, Finset.sum_neg_distrib,
          FiniteField.sum_paleySeidelMatrix_row hodd x, neg_zero]
      | some y =>
        rw [Fintype.sum_option]
        simp only [paleySymmConferenceMatrix_some_none, paleySymmConferenceMatrix_none_some,
          mul_one, paleySymmConferenceMatrix_some_some_eq_neg_paleySeidelMatrix, neg_mul_neg]
        have hxy_entry := congrFun (congrFun hCsq x) y
        rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul] at hxy_entry
        rw [hxy_entry]
        by_cases hxy : x = y
        · subst hxy
          simp
        · have hne : (some x : Option F) ≠ some y := fun h ↦ hxy (Option.some.inj h)
          simp [hxy, hne]

/-- **Paley Type II Hadamard matrix** on `Option F × Fin 2`, constructed by Kronecker doubling of
`PaperLib.Matrix.paleySymmConferenceMatrix F`. -/
@[expose] noncomputable def paleyHadamardTypeII (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F × Fin 2) (Option F × Fin 2) ℝ :=
  hadamardOfSymmConference (paleySymmConferenceMatrix F)

theorem paleyHadamardTypeII_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleyHadamardTypeII F = hadamardOfSymmConference (paleySymmConferenceMatrix F) := rfl

/-- When `Fintype.card F % 4 = 1`, `PaperLib.Matrix.paleyHadamardTypeII F` is symmetric. -/
theorem isSymm_paleyHadamardTypeII {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    (paleyHadamardTypeII F).IsSymm :=
  (isSymmConferenceMatrix_paleySymmConferenceMatrix hq).isSymm_hadamardOfSymmConference

/-- **Paley's Type II Hadamard theorem**: for any finite field `F` with `Fintype.card F % 4 = 1`,
`PaperLib.Matrix.paleyHadamardTypeII F` is a real Hadamard matrix of order
`2 * (Fintype.card F + 1)`. -/
theorem isHadamard_paleyHadamardTypeII {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    (paleyHadamardTypeII F).IsHadamard :=
  (isSymmConferenceMatrix_paleySymmConferenceMatrix hq).isHadamard_hadamardOfSymmConference

/-- Standard `Fin (2 * (Fintype.card F + 1))`-indexed **Paley Type II Hadamard matrix**, obtained
by reindexing `PaperLib.Matrix.paleyHadamardTypeII F` along
`Option F × Fin 2 ≃ Fin (2 * (Fintype.card F + 1))` and applying symmetric row-column sign
normalization at `(0, 0)`. -/
@[expose] noncomputable def paleyHadamardTypeIIFin (F : Type*) [Field F] [Fintype F] :
    Matrix (Fin (2 * (Fintype.card F + 1))) (Fin (2 * (Fintype.card F + 1))) ℝ :=
  let _ : DecidableEq F := Classical.decEq F
  let e : Option F × Fin 2 ≃ Fin (2 * (Fintype.card F + 1)) :=
    Fintype.equivFinOfCardEq (by simp [mul_comm])
  normalizeHadamardRowCol (Matrix.reindex e e (paleyHadamardTypeII F)) 0 0

theorem paleyHadamardTypeIIFin_def (F : Type*) [Field F] [Fintype F] :
    paleyHadamardTypeIIFin F =
      let _ : DecidableEq F := Classical.decEq F
      let e : Option F × Fin 2 ≃ Fin (2 * (Fintype.card F + 1)) :=
        Fintype.equivFinOfCardEq (by simp [mul_comm])
      normalizeHadamardRowCol (Matrix.reindex e e (paleyHadamardTypeII F)) 0 0 := rfl

private lemma isHadamard_paleyTypeIIReindex {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) :
    (let _ : DecidableEq F := Classical.decEq F
     let e : Option F × Fin 2 ≃ Fin (2 * (Fintype.card F + 1)) :=
       Fintype.equivFinOfCardEq (by simp [mul_comm])
     Matrix.reindex e e (paleyHadamardTypeII F)).IsHadamard := by
  let _ : DecidableEq F := Classical.decEq F
  let e : Option F × Fin 2 ≃ Fin (2 * (Fintype.card F + 1)) :=
    Fintype.equivFinOfCardEq (by simp [mul_comm])
  exact (isHadamard_paleyHadamardTypeII hq).reindex e e

/-- For any finite field `F` with `Fintype.card F % 4 = 1`,
`PaperLib.Matrix.paleyHadamardTypeIIFin F` is a real Hadamard matrix of order
`2 * (Fintype.card F + 1)`. -/
theorem isHadamard_paleyHadamardTypeIIFin {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) :
    (paleyHadamardTypeIIFin F).IsHadamard :=
  IsHadamard.normalizeHadamardRowCol (isHadamard_paleyTypeIIReindex hq) 0 0

/-- For any finite field `F` with `Fintype.card F % 4 = 1`,
`PaperLib.Matrix.paleyHadamardTypeIIFin F` is symmetric. -/
theorem isSymm_paleyHadamardTypeIIFin {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) :
    (paleyHadamardTypeIIFin F).IsSymm := by
  let _ : DecidableEq F := Classical.decEq F
  let e : Option F × Fin 2 ≃ Fin (2 * (Fintype.card F + 1)) :=
    Fintype.equivFinOfCardEq (by simp [mul_comm])
  have hsym : (Matrix.reindex e e (paleyHadamardTypeII F)).IsSymm := by
    ext i j
    simp [(isSymm_paleyHadamardTypeII hq).apply]
  exact IsSymm.normalizeHadamardRowCol_self hsym 0

/-- Every entry in column `0` of `PaperLib.Matrix.paleyHadamardTypeIIFin F` equals `1` when
`Fintype.card F % 4 = 1`. -/
theorem paleyHadamardTypeIIFin_col_zero {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) (i : Fin (2 * (Fintype.card F + 1))) :
    paleyHadamardTypeIIFin F i 0 = 1 :=
  IsHadamard.normalizeHadamardRowCol_col (isHadamard_paleyTypeIIReindex hq) 0 0 i

/-- Every entry in row `0` of `PaperLib.Matrix.paleyHadamardTypeIIFin F` equals `1` when
`Fintype.card F % 4 = 1`. -/
theorem paleyHadamardTypeIIFin_row_zero {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) (j : Fin (2 * (Fintype.card F + 1))) :
    paleyHadamardTypeIIFin F 0 j = 1 :=
  IsHadamard.normalizeHadamardRowCol_row (isHadamard_paleyTypeIIReindex hq) 0 0 j

end PaleyTypeII

/-! ### 5. Concrete `[Nontrivial]` and Obstruction Witnesses -/

section Witnesses

/-- Local primality witness `Fact (Nat.Prime 3)` providing `Field (ZMod 3)` for concrete Paley
Hadamard witnesses. -/
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Local primality witness `Fact (Nat.Prime 5)` providing `Field (ZMod 5)` for concrete Paley
Hadamard witnesses. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Local primality witness `Fact (Nat.Prime 7)` providing `Field (ZMod 7)` for concrete Paley
Hadamard witnesses. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Local primality witness `Fact (Nat.Prime 11)` providing `Field (ZMod 11)` for concrete Paley
Hadamard witnesses. -/
local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete Paley Type I Hadamard matrix of order `4` over `ZMod 3`. -/
theorem isHadamard_paleyTypeI_zmod_three :
    (paleyHadamardTypeI (ZMod 3)).IsHadamard :=
  isHadamard_paleyHadamardTypeI (ZMod 3) (by rw [ZMod.card 3])

/-- Concrete Paley Type I Hadamard matrix of order `8` over `ZMod 7`. -/
theorem isHadamard_paleyTypeI_zmod_seven :
    (paleyHadamardTypeI (ZMod 7)).IsHadamard :=
  isHadamard_paleyHadamardTypeI (ZMod 7) (by rw [ZMod.card 7])

/-- Concrete Paley Type I Hadamard matrix of order `12` over `ZMod 11`. -/
theorem isHadamard_paleyTypeI_zmod_eleven :
    (paleyHadamardTypeI (ZMod 11)).IsHadamard :=
  isHadamard_paleyHadamardTypeI (ZMod 11) (by rw [ZMod.card 11])

/-- Concrete symmetric Paley Type II Hadamard matrix of order `12` over `ZMod 5`. -/
theorem isHadamard_paleyTypeII_zmod_five :
    (paleyHadamardTypeII (ZMod 5)).IsHadamard ∧ (paleyHadamardTypeII (ZMod 5)).IsSymm :=
  ⟨isHadamard_paleyHadamardTypeII (by rw [ZMod.card 5]),
    isSymm_paleyHadamardTypeII (by rw [ZMod.card 5])⟩

/-- Existence of a column-normalized `4 × 4` real Hadamard matrix (from `ZMod 3`). -/
theorem exists_isHadamard_fin_four :
    ∃ H : Matrix (Fin 4) (Fin 4) ℝ, H.IsHadamard ∧ ∀ i, H i 0 = 1 := by
  have hcard : Fintype.card (ZMod 3) + 1 = 4 := by rw [ZMod.card 3]
  let e : Fin (Fintype.card (ZMod 3) + 1) ≃ Fin 4 := Fin.castOrderIso hcard |>.toEquiv
  refine ⟨Matrix.reindex e e (paleyHadamardTypeIFin (ZMod 3)),
    (isHadamard_paleyHadamardTypeIFin (by rw [ZMod.card 3])).reindex e e, fun i ↦ ?_⟩
  have h0 : e.symm 0 = 0 := by ext; simp [e]
  simpa [h0] using paleyHadamardTypeIFin_col_zero (F := ZMod 3) (by rw [ZMod.card 3]) (e.symm i)

/-- Existence of a column-normalized `8 × 8` real Hadamard matrix (from `ZMod 7`). -/
theorem exists_isHadamard_fin_eight :
    ∃ H : Matrix (Fin 8) (Fin 8) ℝ, H.IsHadamard ∧ ∀ i, H i 0 = 1 := by
  have hcard : Fintype.card (ZMod 7) + 1 = 8 := by rw [ZMod.card 7]
  let e : Fin (Fintype.card (ZMod 7) + 1) ≃ Fin 8 := Fin.castOrderIso hcard |>.toEquiv
  refine ⟨Matrix.reindex e e (paleyHadamardTypeIFin (ZMod 7)),
    (isHadamard_paleyHadamardTypeIFin (by rw [ZMod.card 7])).reindex e e, fun i ↦ ?_⟩
  have h0 : e.symm 0 = 0 := by ext; simp [e]
  simpa [h0] using paleyHadamardTypeIFin_col_zero (F := ZMod 7) (by rw [ZMod.card 7]) (e.symm i)

/-- Existence of a column-normalized `12 × 12` real Hadamard matrix (from `ZMod 11`). -/
theorem exists_isHadamard_fin_twelve :
    ∃ H : Matrix (Fin 12) (Fin 12) ℝ, H.IsHadamard ∧ ∀ i, H i 0 = 1 := by
  have hcard : Fintype.card (ZMod 11) + 1 = 12 := by rw [ZMod.card 11]
  let e : Fin (Fintype.card (ZMod 11) + 1) ≃ Fin 12 := Fin.castOrderIso hcard |>.toEquiv
  refine ⟨Matrix.reindex e e (paleyHadamardTypeIFin (ZMod 11)),
    (isHadamard_paleyHadamardTypeIFin (by rw [ZMod.card 11])).reindex e e, fun i ↦ ?_⟩
  have h0 : e.symm 0 = 0 := by ext; simp [e]
  simpa [h0] using paleyHadamardTypeIFin_col_zero (F := ZMod 11) (by rw [ZMod.card 11]) (e.symm i)

/-- Existence of a symmetric row-and-column-normalized `12 × 12` real Hadamard matrix (from
`ZMod 5` via Paley's Type II construction). -/
theorem exists_isSymm_isHadamard_fin_twelve :
    ∃ H : Matrix (Fin 12) (Fin 12) ℝ,
      H.IsHadamard ∧ H.IsSymm ∧ (∀ i, H i 0 = 1) ∧ (∀ j, H 0 j = 1) := by
  have hq : Fintype.card (ZMod 5) % 4 = 1 := by rw [ZMod.card 5]
  have hcard : 2 * (Fintype.card (ZMod 5) + 1) = 12 := by rw [ZMod.card 5]
  let e : Fin (2 * (Fintype.card (ZMod 5) + 1)) ≃ Fin 12 := Fin.castOrderIso hcard |>.toEquiv
  have h0 : e.symm 0 = 0 := by ext; simp [e]
  refine ⟨Matrix.reindex e e (paleyHadamardTypeIIFin (ZMod 5)),
    (isHadamard_paleyHadamardTypeIIFin hq).reindex e e,
    by ext i j; simp [(isSymm_paleyHadamardTypeIIFin hq).apply],
    fun i ↦ by simpa [h0] using paleyHadamardTypeIIFin_col_zero hq (e.symm i),
    fun j ↦ by simpa [h0] using paleyHadamardTypeIIFin_row_zero hq (e.symm j)⟩

/-- Negative symmetric-conference witness: `(1 : Matrix (Fin 4) (Fin 4) ℝ)` is not a symmetric
conference matrix because its diagonal entries are nonzero. -/
theorem not_isSymmConferenceMatrix_one_fin_four :
    ¬IsSymmConferenceMatrix (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rintro ⟨_, hdiag, _, _⟩
  have h0 := hdiag 0
  simp at h0

end Witnesses

end PaperLib.Matrix

end
