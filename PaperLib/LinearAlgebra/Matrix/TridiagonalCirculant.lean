/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# DFT Diagonalization of Periodic Tridiagonal Circulant and 2D Block-Circulant Matrices

Unitary discrete Fourier transform (DFT) diagonalization of general row-circulant matrices over
`ℂ`, exact determinant and characteristic polynomial formulas, 1D periodic tridiagonal circulant
matrices `Matrix.tridiagCirculant` (including symmetric cosine and antisymmetric sine spectra),
2D periodic block-circulant lattice matrices `Matrix.lattice2DMatrix` diagonalized by
`posDFTMatrix N ⊗ₖ posDFTMatrix M`, and low-dimensional concrete witnesses.

## Main declarations

1. **Unitary DFT diagonalization of row-circulant matrices**:
   - `Matrix.dftRoot`, `Matrix.dftRoot_pow_self`, `Matrix.isPrimitiveRoot_dftRoot`.
   - `Matrix.rowCirculantEigenvalues`, `Matrix.rowCirculantEigenvalues_apply`,
     `Matrix.rowCirculant_mul_posDFTMatrix`,
     `Matrix.posDFTMatrix_conjTranspose_mul_rowCirculant_mul_posDFTMatrix`,
     `Matrix.rowCirculant_eq_posDFTMatrix_mul_diagonal_mul_conjTranspose`,
     `Matrix.det_scalar_sub_rowCirculant`, `Matrix.charpoly_rowCirculant_eq_prod`,
     `Matrix.charpoly_map_ofReal_rowCirculant`, `Matrix.map_charpoly_rowCirculant`.
2. **1D periodic tridiagonal circulant matrices and spectra**:
   - `Matrix.tridiagCirculantRow`, `Matrix.tridiagCirculant`, `Matrix.map_tridiagCirculant`,
     `Matrix.isSymm_tridiagCirculant_of_eq`, `Matrix.isHermitian_tridiagCirculant_of_eq`,
     `Matrix.isHermitian_tridiagCirculant_ofReal_of_eq`.
   - Explicit entry formulas for `N = 1`, `N = 2`, and `3 ≤ N`.
   - `Matrix.tridiagCirculantEigenvalue`,
     `Matrix.rowCirculantEigenvalues_tridiagCirculantRow`,
     `Matrix.posDFTMatrix_conjTranspose_mul_tridiagCirculant_mul_posDFTMatrix`,
     `Matrix.det_scalar_sub_tridiagCirculant`, `Matrix.charpoly_tridiagCirculant`,
     `Matrix.charpoly_map_ofReal_tridiagCirculant`.
   - Symmetric and antisymmetric specializations: `Matrix.tridiagCirculantEigenvalue_symm`,
     `Matrix.tridiagCirculantEigenvalue_symm_neg`,
     `Matrix.tridiagCirculantEigenvalue_antisymm`,
     `Matrix.star_tridiagCirculantEigenvalue_ofReal`,
     `Matrix.star_tridiagCirculantEigenvalue_antisymm`,
     `Matrix.tridiagCirculantEigenvalue_antisymm_four_mul`.
3. **2D periodic block-circulant lattice matrices**:
   - `Matrix.lattice2DMatrix`, `Matrix.map_lattice2DMatrix`, `Matrix.isSymm_lattice2DMatrix`,
     `Matrix.isHermitian_lattice2DMatrix`, `Matrix.isHermitian_lattice2DMatrix_ofReal`,
     explicit 5-point stencil formulas for `3 ≤ N`, `3 ≤ M`.
   - `Matrix.posDFTMatrix_kronecker_mem_unitaryGroup`,
     `Matrix.posDFTMatrix_kronecker_conjTranspose_mul_lattice2DMatrix`,
     `Matrix.lattice2DMatrix_eq_posDFTMatrix_kronecker_mul_diagonal_mul_conjTranspose`,
     `Matrix.det_scalar_sub_lattice2DMatrix`, `Matrix.charpoly_lattice2DMatrix`,
     `Matrix.charpoly_map_ofReal_lattice2DMatrix`.
4. **Concrete witnesses**:
   - `Matrix.tridiagCirculant_fin_one_witness`, `Matrix.tridiagCirculant_fin_two_witness`,
     `Matrix.tridiagCirculant_fin_three_symm_witness`,
     `Matrix.tridiagCirculant_fin_three_antisymm_witness`,
     `Matrix.tridiagCirculant_fin_four_antisymm_witness`,
     `Matrix.lattice2DMatrix_fin_two_fin_three_witness`.
-/

@[expose] public section

open scoped BigOperators Kronecker Polynomial

namespace Matrix

/-! ### Section 1: Unitary DFT diagonalization, determinant, and charpoly of row-circulants -/

section RowCirculantDFT

/-- The canonical primitive `N`-th root of unity `exp (2πi / N)` used for the positive-phase
DFT matrix `Matrix.posDFTMatrix N`. -/
noncomputable def dftRoot (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

theorem dftRoot_def (N : ℕ) :
    dftRoot N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := rfl

/-- For `N ≠ 0`, `dftRoot N` is a primitive `N`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_dftRoot (N : ℕ) [NeZero N] : IsPrimitiveRoot (dftRoot N) N := by
  rw [dftRoot_def]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

/-- For `N ≠ 0`, `(dftRoot N) ^ N = 1`. -/
theorem dftRoot_pow_self (N : ℕ) [NeZero N] : dftRoot N ^ N = 1 :=
  (isPrimitiveRoot_dftRoot N).pow_eq_one

private lemma dftRoot_pow_mul_eq_exp (N : ℕ) (k j : ℕ) :
    (dftRoot N ^ k) ^ j =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) := by
  rw [dftRoot_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The `k`-th DFT eigenvalue `(circulantPoly a).eval (dftRoot n ^ (k : ℕ))` of the complex
row-circulant matrix `rowCirculant a`. -/
noncomputable def rowCirculantEigenvalues {n : ℕ} (a : Fin n → ℂ) (k : Fin n) : ℂ :=
  (Matrix.circulantPoly a).eval (dftRoot n ^ (k : ℕ))

theorem rowCirculantEigenvalues_def {n : ℕ} (a : Fin n → ℂ) (k : Fin n) :
    rowCirculantEigenvalues a k = (Matrix.circulantPoly a).eval (dftRoot n ^ (k : ℕ)) := rfl

@[simp, grind =]
theorem rowCirculantEigenvalues_apply {n : ℕ} (a : Fin n → ℂ) (k : Fin n) :
    rowCirculantEigenvalues a k =
      ∑ j : Fin n, a j * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ)) := by
  rw [rowCirculantEigenvalues_def, eval_circulantPoly]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dftRoot_pow_mul_eq_exp]

/-- Intertwining identity `rowCirculant a * posDFTMatrix N = posDFTMatrix N * D` where `D` is the
diagonal matrix of `rowCirculantEigenvalues a`. -/
theorem rowCirculant_mul_posDFTMatrix {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    rowCirculant a * posDFTMatrix N = posDFTMatrix N * diagonal (rowCirculantEigenvalues a) := by
  ext i k
  have hrN : (dftRoot N ^ (k : ℕ)) ^ N = 1 := by
    rw [← pow_mul, mul_comm (k : ℕ) N, pow_mul, dftRoot_pow_self N, one_pow]
  have heig := congrFun (rowCirculant_mulVec_pow hrN a) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, dftRoot_pow_mul_eq_exp] at heig
  have hcomm (j : Fin N) :
      2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) := by ring
  rw [Matrix.mul_apply, Matrix.mul_diagonal, posDFTMatrix_apply]
  simp_rw [posDFTMatrix_apply, hcomm, mul_left_comm (rowCirculant a i _) ((Real.sqrt N : ℂ)⁻¹),
    ← Finset.mul_sum]
  rw [heig, ← rowCirculantEigenvalues_def]
  ring

/-- Unitary DFT diagonalization of an arbitrary complex row-circulant matrix:
`(posDFTMatrix N)ᴴ * rowCirculant a * posDFTMatrix N = diagonal (rowCirculantEigenvalues a)`. -/
theorem posDFTMatrix_conjTranspose_mul_rowCirculant_mul_posDFTMatrix {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) :
    (posDFTMatrix N)ᴴ * rowCirculant a * posDFTMatrix N =
      diagonal (rowCirculantEigenvalues a) := by
  rw [Matrix.mul_assoc, rowCirculant_mul_posDFTMatrix, ← Matrix.mul_assoc,
    posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul]

/-- Spectral decomposition of a complex row-circulant matrix via `posDFTMatrix N`. -/
theorem rowCirculant_eq_posDFTMatrix_mul_diagonal_mul_conjTranspose {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) :
    rowCirculant a =
      posDFTMatrix N * diagonal (rowCirculantEigenvalues a) * (posDFTMatrix N)ᴴ := by
  calc
    rowCirculant a = rowCirculant a * (posDFTMatrix N * (posDFTMatrix N)ᴴ) := by
      rw [posDFTMatrix_mul_conjTranspose_self, Matrix.mul_one]
    _ = (rowCirculant a * posDFTMatrix N) * (posDFTMatrix N)ᴴ := by
      rw [Matrix.mul_assoc]
    _ = posDFTMatrix N * diagonal (rowCirculantEigenvalues a) * (posDFTMatrix N)ᴴ := by
      rw [rowCirculant_mul_posDFTMatrix]

/-- Determinant of the resolvent pencil `z • 1 - rowCirculant a` for any `N : ℕ`. -/
theorem det_scalar_sub_rowCirculant {N : ℕ} (a : Fin N → ℂ) (z : ℂ) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) - rowCirculant a).det =
      ∏ k : Fin N, (z - rowCirculantEigenvalues a k) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : NeZero N := ⟨hN.ne'⟩
    have hconj :
        (posDFTMatrix N)ᴴ * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - rowCirculant a) *
          posDFTMatrix N =
        diagonal (fun k : Fin N ↦ z - rowCirculantEigenvalues a k) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        posDFTMatrix_conjTranspose_mul_self,
        posDFTMatrix_conjTranspose_mul_rowCirculant_mul_posDFTMatrix]
      ext a b
      by_cases hab : a = b <;> simp [hab]
    have hdet := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm,
      ← Matrix.det_mul, posDFTMatrix_conjTranspose_mul_self, Matrix.det_one, one_mul] at hdet
    exact hdet

/-- Characteristic polynomial of an arbitrary complex row-circulant matrix. -/
theorem charpoly_rowCirculant_eq_prod {N : ℕ} (a : Fin N → ℂ) :
    (rowCirculant a).charpoly =
      ∏ k : Fin N, (Polynomial.X - Polynomial.C (rowCirculantEigenvalues a k)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : NeZero N := ⟨hN.ne'⟩
    rw [rowCirculant_eq_posDFTMatrix_mul_diagonal_mul_conjTranspose, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul,
      Matrix.charpoly_diagonal]

/-- Characteristic polynomial of the complexification `(rowCirculant a).map Complex.ofReal` of a
real row-circulant matrix. -/
theorem charpoly_map_ofReal_rowCirculant {N : ℕ} (a : Fin N → ℝ) :
    ((rowCirculant a).map Complex.ofReal).charpoly =
      ∏ k : Fin N,
        (Polynomial.X - Polynomial.C (rowCirculantEigenvalues (fun j ↦ (a j : ℂ)) k)) := by
  rw [map_rowCirculant]
  exact charpoly_rowCirculant_eq_prod (fun j ↦ (a j : ℂ))

/-- Complexified characteristic polynomial of a real row-circulant matrix. -/
theorem map_charpoly_rowCirculant {N : ℕ} (a : Fin N → ℝ) :
    (rowCirculant a).charpoly.map Complex.ofRealHom =
      ∏ k : Fin N,
        (Polynomial.X - Polynomial.C (rowCirculantEigenvalues (fun j ↦ (a j : ℂ)) k)) := by
  rw [← Matrix.charpoly_map]
  exact charpoly_map_ofReal_rowCirculant a

end RowCirculantDFT

/-! ### Section 2: 1D periodic tridiagonal circulant matrices and spectra -/

section TridiagCirculantDef

/-- First-row generator of the `N × N` periodic tridiagonal circulant matrix with subdiagonal
coefficient `a₀`, diagonal `a₁`, and superdiagonal `a₂`. Summing the three delta indicators
handles the wrap-around collisions at `N = 1` (`0 = 1 = -1`) and `N = 2` (`1 = -1`) uniformly. -/
def tridiagCirculantRow {R : Type*} [AddCommMonoid R] (N : ℕ) (a₀ a₁ a₂ : R) : Fin N → R :=
  fun k ↦
    have : NeZero N := k.neZero
    (if k = 0 then a₁ else 0) + (if k = 1 then a₂ else 0) + (if k = -1 then a₀ else 0)

theorem tridiagCirculantRow_def {R : Type*} [AddCommMonoid R] (N : ℕ) (a₀ a₁ a₂ : R) :
    tridiagCirculantRow N a₀ a₁ a₂ = fun k ↦
      have : NeZero N := k.neZero
      (if k = 0 then a₁ else 0) + (if k = 1 then a₂ else 0) + (if k = -1 then a₀ else 0) :=
  rfl

@[simp, grind =]
theorem tridiagCirculantRow_apply {R : Type*} [AddCommMonoid R] {N : ℕ} [NeZero N]
    (a₀ a₁ a₂ : R) (k : Fin N) :
    tridiagCirculantRow N a₀ a₁ a₂ k =
      (if k = 0 then a₁ else 0) + (if k = 1 then a₂ else 0) + (if k = -1 then a₀ else 0) :=
  rfl

/-- The `N × N` periodic tridiagonal circulant matrix over an additive commutative monoid `R`,
defined as `Matrix.rowCirculant (tridiagCirculantRow N a₀ a₁ a₂)`. -/
def tridiagCirculant {R : Type*} [AddCommMonoid R] (N : ℕ) (a₀ a₁ a₂ : R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.rowCirculant (tridiagCirculantRow N a₀ a₁ a₂)

theorem tridiagCirculant_def {R : Type*} [AddCommMonoid R] (N : ℕ) (a₀ a₁ a₂ : R) :
    tridiagCirculant N a₀ a₁ a₂ = Matrix.rowCirculant (tridiagCirculantRow N a₀ a₁ a₂) := rfl

@[simp, grind =]
theorem tridiagCirculant_apply {R : Type*} [AddCommMonoid R] (N : ℕ) (a₀ a₁ a₂ : R)
    (i j : Fin N) :
    tridiagCirculant N a₀ a₁ a₂ i j = tridiagCirculantRow N a₀ a₁ a₂ (j - i) := rfl

/-- Entrywise application of a ring homomorphism distributes over `tridiagCirculantRow`. -/
private lemma map_tridiagCirculantRow {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) {N : ℕ} [NeZero N] (a₀ a₁ a₂ : R) (k : Fin N) :
    f (tridiagCirculantRow N a₀ a₁ a₂ k) = tridiagCirculantRow N (f a₀) (f a₁) (f a₂) k := by
  simp only [tridiagCirculantRow_apply, map_add, apply_ite f, map_zero]

/-- Entrywise application of a ring homomorphism commutes with `Matrix.tridiagCirculant`. -/
theorem map_tridiagCirculant {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (N : ℕ) (a₀ a₁ a₂ : R) :
    (tridiagCirculant N a₀ a₁ a₂).map f = tridiagCirculant N (f a₀) (f a₁) (f a₂) := by
  ext i j
  have : NeZero N := i.neZero
  rw [map_apply, tridiagCirculant_apply, map_tridiagCirculantRow, tridiagCirculant_apply]

/-- When `a₀ = a₂`, `tridiagCirculant N a₀ a₁ a₂` is symmetric for every `N : ℕ`. -/
theorem isSymm_tridiagCirculant_of_eq {R : Type*} [AddCommMonoid R] {N : ℕ} {a₀ a₁ a₂ : R}
    (h : a₀ = a₂) : (tridiagCirculant N a₀ a₁ a₂).IsSymm := by
  subst h
  ext i j
  have : NeZero N := i.neZero
  simp only [transpose_apply, tridiagCirculant_apply, tridiagCirculantRow_apply]
  have h0' : i - j = 0 ↔ j - i = 0 := by rw [← neg_sub j i, neg_eq_zero]
  have h1' : i - j = 1 ↔ j - i = -1 := by rw [← neg_sub j i, neg_eq_iff_eq_neg]
  have hm1' : i - j = -1 ↔ j - i = 1 := by rw [← neg_sub j i, neg_inj]
  simp only [h0', h1', hm1']
  abel

/-- Over `ℝ`, `tridiagCirculant N a₀ a₁ a₂` is Hermitian whenever `a₀ = a₂`. -/
theorem isHermitian_tridiagCirculant_of_eq {N : ℕ} {a₀ a₁ a₂ : ℝ} (h : a₀ = a₂) :
    (tridiagCirculant N a₀ a₁ a₂).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_tridiagCirculant_of_eq h)

/-- Over `ℂ` with real coefficients and `a₀ = a₂`, `tridiagCirculant` is Hermitian. -/
theorem isHermitian_tridiagCirculant_ofReal_of_eq {N : ℕ} {a₀ a₁ a₂ : ℝ} (h : a₀ = a₂) :
    (tridiagCirculant N (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ)).IsHermitian := by
  have hmap :
      tridiagCirculant N (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ) =
        (tridiagCirculant N a₀ a₁ a₂).map Complex.ofRealHom :=
    (map_tridiagCirculant Complex.ofRealHom N a₀ a₁ a₂).symm
  rw [hmap]
  exact (isHermitian_tridiagCirculant_of_eq h).map _ fun x ↦ by simp

end TridiagCirculantDef

section TridiagCirculantEntries

variable {R : Type*} [AddCommMonoid R]

/-- For `N = 1`, the unique entry of `tridiagCirculant 1 a₀ a₁ a₂` sums all three parameters. -/
theorem tridiagCirculant_one_apply (a₀ a₁ a₂ : R) :
    tridiagCirculant 1 a₀ a₁ a₂ 0 0 = a₁ + a₂ + a₀ := by
  simp [Fin.eq_zero]

/-- `(0, 0)`-entry of `tridiagCirculant 2 a₀ a₁ a₂`. -/
theorem tridiagCirculant_two_zero_zero (a₀ a₁ a₂ : R) :
    tridiagCirculant 2 a₀ a₁ a₂ 0 0 = a₁ := by
  simp

/-- `(0, 1)`-entry of `tridiagCirculant 2 a₀ a₁ a₂`, where super- and subdiagonals merge. -/
theorem tridiagCirculant_two_zero_one (a₀ a₁ a₂ : R) :
    tridiagCirculant 2 a₀ a₁ a₂ 0 1 = a₂ + a₀ := by
  rw [tridiagCirculant_apply, tridiagCirculantRow_apply, show (1 : Fin 2) - 0 = 1 by decide,
    show (-1 : Fin 2) = 1 by decide]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, zero_add]

/-- `(1, 0)`-entry of `tridiagCirculant 2 a₀ a₁ a₂`, where super- and subdiagonals merge. -/
theorem tridiagCirculant_two_one_zero (a₀ a₁ a₂ : R) :
    tridiagCirculant 2 a₀ a₁ a₂ 1 0 = a₂ + a₀ := by
  rw [tridiagCirculant_apply, tridiagCirculantRow_apply, show (0 : Fin 2) - 1 = 1 by decide,
    show (-1 : Fin 2) = 1 by decide]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, zero_add]

/-- `(1, 1)`-entry of `tridiagCirculant 2 a₀ a₁ a₂`. -/
theorem tridiagCirculant_two_one_one (a₀ a₁ a₂ : R) :
    tridiagCirculant 2 a₀ a₁ a₂ 1 1 = a₁ := by
  simp

private lemma fin_zero_ne_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) : (0 : Fin N) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < N)] at hv

private lemma fin_zero_ne_neg_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) : (0 : Fin N) ≠ -1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_zero, Fin.val_neg', Fin.val_one' N, Nat.mod_eq_of_lt (by omega : 1 < N),
    Nat.mod_eq_of_lt (by omega : N - 1 < N)] at hv
  omega

private lemma fin_one_ne_neg_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) : (1 : Fin N) ≠ -1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_one' N, Fin.val_neg', Fin.val_one' N, Nat.mod_eq_of_lt (by omega : 1 < N),
    Nat.mod_eq_of_lt (by omega : N - 1 < N)] at hv
  omega

/-- Diagonal entry of `tridiagCirculant N a₀ a₁ a₂` for `2 ≤ N` (in particular for `3 ≤ N`). -/
theorem tridiagCirculant_apply_self {N : ℕ} (hN : 2 ≤ N) (a₀ a₁ a₂ : R) (i : Fin N) :
    tridiagCirculant N a₀ a₁ a₂ i i = a₁ := by
  have : NeZero N := ⟨by omega⟩
  simp [fin_zero_ne_one hN, fin_zero_ne_neg_one hN]

/-- Superdiagonal periodic entry `(i, i + 1)` of `tridiagCirculant N a₀ a₁ a₂` for `3 ≤ N`. -/
theorem tridiagCirculant_apply_add_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a₀ a₁ a₂ : R)
    (i : Fin N) :
    tridiagCirculant N a₀ a₁ a₂ i (i + 1) = a₂ := by
  simp [(fin_zero_ne_one (by omega : 2 ≤ N)).symm, fin_one_ne_neg_one hN]

/-- Subdiagonal periodic entry `(i, i - 1)` of `tridiagCirculant N a₀ a₁ a₂` for `3 ≤ N`. -/
theorem tridiagCirculant_apply_sub_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a₀ a₁ a₂ : R)
    (i : Fin N) :
    tridiagCirculant N a₀ a₁ a₂ i (i - 1) = a₀ := by
  simp [(fin_zero_ne_neg_one (by omega : 2 ≤ N)).symm, (fin_one_ne_neg_one hN).symm]

/-- Off-stencil entries of `tridiagCirculant N a₀ a₁ a₂` vanish whenever `j ∉ {i, i + 1, i - 1}`. -/
theorem tridiagCirculant_apply_of_ne {N : ℕ} [NeZero N] (a₀ a₁ a₂ : R) {i j : Fin N}
    (h0 : j ≠ i) (h1 : j ≠ i + 1) (h2 : j ≠ i - 1) :
    tridiagCirculant N a₀ a₁ a₂ i j = 0 := by
  have hs0 : j - i ≠ 0 := sub_ne_zero.mpr h0
  have hs1 : j - i ≠ 1 := fun h ↦ h1 (eq_add_of_sub_eq' h)
  have hs2 : j - i ≠ -1 := fun h ↦ h2 (by rw [sub_eq_add_neg]; exact eq_add_of_sub_eq' h)
  simp [hs0, hs1, hs2]

end TridiagCirculantEntries

section TridiagCirculantSpectral

/-- Closed-form `l`-th eigenvalue of `tridiagCirculant N a₀ a₁ a₂` over `ℂ`:
`a₁ + a₂ * exp (2πi l / N) + a₀ * exp (-2πi l / N)`. -/
noncomputable def tridiagCirculantEigenvalue (N : ℕ) (a₀ a₁ a₂ : ℂ) (l : Fin N) : ℂ :=
  a₁ + a₂ * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) +
    a₀ * Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ))

theorem tridiagCirculantEigenvalue_def (N : ℕ) (a₀ a₁ a₂ : ℂ) (l : Fin N) :
    tridiagCirculantEigenvalue N a₀ a₁ a₂ l =
      a₁ + a₂ * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) +
        a₀ * Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) := rfl

private lemma dftRoot_pow_fin_one {N : ℕ} [NeZero N] (l : Fin N) :
    (dftRoot N ^ (l : ℕ)) ^ ((1 : Fin N) : ℕ) =
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) := by
  rw [dftRoot_pow_mul_eq_exp, Fin.val_one' N]
  rcases eq_or_ne N 1 with rfl | hN1
  · have hl0 : l = 0 := Fin.eq_zero l
    simp [hl0]
  · have h1lt : 1 < N := lt_of_le_of_ne (NeZero.pos N) (Ne.symm hN1)
    rw [Nat.mod_eq_of_lt h1lt, Nat.cast_one, mul_one]

private lemma dftRoot_pow_fin_neg_one {N : ℕ} [NeZero N] (l : Fin N) :
    (dftRoot N ^ (l : ℕ)) ^ ((-1 : Fin N) : ℕ) =
      Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ))
  set w' : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ))
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hww' : w * w' = 1 := by
    rw [← Complex.exp_add, show 2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ) +
      -2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ) = 0 by ring, Complex.exp_zero]
  have hpowN : (dftRoot N ^ (l : ℕ)) ^ N = 1 := by
    rw [← pow_mul, mul_comm (l : ℕ) N, pow_mul, dftRoot_pow_self N, one_pow]
  have hadd : ((-1 : Fin N) : ℕ) + ((1 : Fin N) : ℕ) ≡ 0 [MOD N] := by
    change (((-1 : Fin N) : ℕ) + ((1 : Fin N) : ℕ)) % N = 0 % N
    rw [← Fin.val_add, neg_add_cancel, Fin.val_zero, Nat.zero_mod]
  have hprod :
      (dftRoot N ^ (l : ℕ)) ^ ((-1 : Fin N) : ℕ) * (dftRoot N ^ (l : ℕ)) ^ ((1 : Fin N) : ℕ) =
        1 := by
    rw [← pow_add]
    have hmod : ∀ m : ℕ, (dftRoot N ^ (l : ℕ)) ^ m = (dftRoot N ^ (l : ℕ)) ^ (m % N) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m N]
      rw [pow_add, pow_mul, hpowN, one_pow, one_mul]
    rw [hmod, show (((-1 : Fin N) : ℕ) + ((1 : Fin N) : ℕ)) % N = 0 from hadd, pow_zero]
  rw [dftRoot_pow_fin_one l] at hprod
  apply mul_right_cancel₀ hw_ne
  rw [hprod, mul_comm w' w, hww']

/-- Exact formula for `rowCirculantEigenvalues` on `tridiagCirculantRow`, valid for all `N ≥ 1`. -/
theorem rowCirculantEigenvalues_tridiagCirculantRow {N : ℕ} [NeZero N] (a₀ a₁ a₂ : ℂ)
    (l : Fin N) :
    rowCirculantEigenvalues (tridiagCirculantRow N a₀ a₁ a₂) l =
      tridiagCirculantEigenvalue N a₀ a₁ a₂ l := by
  rw [rowCirculantEigenvalues_def, eval_circulantPoly, tridiagCirculantEigenvalue_def]
  simp only [tridiagCirculantRow_apply, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h0 :
      ∑ k : Fin N, (if k = 0 then a₁ else 0) * (dftRoot N ^ (l : ℕ)) ^ (k : ℕ) = a₁ := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 :
      ∑ k : Fin N, (if k = 1 then a₂ else 0) * (dftRoot N ^ (l : ℕ)) ^ (k : ℕ) =
        a₂ * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) := by
    rw [Finset.sum_eq_single 1]
    · simp only [↓reduceIte, dftRoot_pow_fin_one l]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 :
      ∑ k : Fin N, (if k = -1 then a₀ else 0) * (dftRoot N ^ (l : ℕ)) ^ (k : ℕ) =
        a₀ * Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) := by
    rw [Finset.sum_eq_single (-1)]
    · simp only [↓reduceIte, dftRoot_pow_fin_neg_one l]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, h1, h2]

/-- Intertwining identity `tridiagCirculant N a₀ a₁ a₂ * posDFTMatrix N = posDFTMatrix N * D`. -/
theorem tridiagCirculant_mul_posDFTMatrix {N : ℕ} [NeZero N] (a₀ a₁ a₂ : ℂ) :
    tridiagCirculant N a₀ a₁ a₂ * posDFTMatrix N =
      posDFTMatrix N * diagonal (tridiagCirculantEigenvalue N a₀ a₁ a₂) := by
  rw [tridiagCirculant_def, rowCirculant_mul_posDFTMatrix]
  exact congrArg (posDFTMatrix N * diagonal ·)
    (funext fun l ↦ rowCirculantEigenvalues_tridiagCirculantRow a₀ a₁ a₂ l)

/-- Unitary DFT diagonalization of the 1D periodic tridiagonal circulant matrix. -/
theorem posDFTMatrix_conjTranspose_mul_tridiagCirculant_mul_posDFTMatrix {N : ℕ} [NeZero N]
    (a₀ a₁ a₂ : ℂ) :
    (posDFTMatrix N)ᴴ * tridiagCirculant N a₀ a₁ a₂ * posDFTMatrix N =
      diagonal (tridiagCirculantEigenvalue N a₀ a₁ a₂) := by
  rw [tridiagCirculant_def, posDFTMatrix_conjTranspose_mul_rowCirculant_mul_posDFTMatrix]
  exact congrArg diagonal (funext fun l ↦ rowCirculantEigenvalues_tridiagCirculantRow a₀ a₁ a₂ l)

/-- Spectral decomposition of `tridiagCirculant N a₀ a₁ a₂` via `posDFTMatrix N`. -/
theorem tridiagCirculant_eq_posDFTMatrix_mul_diagonal_mul_conjTranspose {N : ℕ} [NeZero N]
    (a₀ a₁ a₂ : ℂ) :
    tridiagCirculant N a₀ a₁ a₂ =
      posDFTMatrix N * diagonal (tridiagCirculantEigenvalue N a₀ a₁ a₂) * (posDFTMatrix N)ᴴ := by
  rw [tridiagCirculant_def, rowCirculant_eq_posDFTMatrix_mul_diagonal_mul_conjTranspose]
  exact congrArg (fun d ↦ posDFTMatrix N * diagonal d * (posDFTMatrix N)ᴴ)
    (funext fun l ↦ rowCirculantEigenvalues_tridiagCirculantRow a₀ a₁ a₂ l)

/-- Determinant of `z • 1 - tridiagCirculant N a₀ a₁ a₂` for any `N : ℕ`. -/
theorem det_scalar_sub_tridiagCirculant (N : ℕ) (a₀ a₁ a₂ z : ℂ) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) - tridiagCirculant N a₀ a₁ a₂).det =
      ∏ l : Fin N, (z - tridiagCirculantEigenvalue N a₀ a₁ a₂ l) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : NeZero N := ⟨hN.ne'⟩
    rw [tridiagCirculant_def, det_scalar_sub_rowCirculant]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [rowCirculantEigenvalues_tridiagCirculantRow]

/-- Characteristic polynomial of `tridiagCirculant N a₀ a₁ a₂` over `ℂ`. -/
theorem charpoly_tridiagCirculant (N : ℕ) (a₀ a₁ a₂ : ℂ) :
    (tridiagCirculant N a₀ a₁ a₂).charpoly =
      ∏ l : Fin N, (Polynomial.X - Polynomial.C (tridiagCirculantEigenvalue N a₀ a₁ a₂ l)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : NeZero N := ⟨hN.ne'⟩
    rw [tridiagCirculant_def, charpoly_rowCirculant_eq_prod]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [rowCirculantEigenvalues_tridiagCirculantRow]

/-- Characteristic polynomial of `(tridiagCirculant N a₀ a₁ a₂).map Complex.ofReal` for real
parameters. -/
theorem charpoly_map_ofReal_tridiagCirculant (N : ℕ) (a₀ a₁ a₂ : ℝ) :
    ((tridiagCirculant N a₀ a₁ a₂).map Complex.ofReal).charpoly =
      ∏ l : Fin N,
        (Polynomial.X - Polynomial.C (tridiagCirculantEigenvalue N a₀ a₁ a₂ l)) := by
  change ((tridiagCirculant N a₀ a₁ a₂).map Complex.ofRealHom).charpoly = _
  rw [map_tridiagCirculant]
  exact charpoly_tridiagCirculant N a₀ a₁ a₂

end TridiagCirculantSpectral

section SymmAndAntisymm

/-- Real cosine eigenvalue formula for a symmetric tridiagonal circulant matrix (`a₀ = a₂`). -/
theorem tridiagCirculantEigenvalue_symm (N : ℕ) (a₁ a₂ : ℝ) (l : Fin N) :
    tridiagCirculantEigenvalue N (a₂ : ℂ) (a₁ : ℂ) (a₂ : ℂ) l =
      ((a₁ + 2 * a₂ * Real.cos (2 * Real.pi * (l : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  let θ : ℝ := 2 * Real.pi * (l : ℝ) / (N : ℝ)
  have hp : 2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  have hm : -2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  rw [tridiagCirculantEigenvalue_def, hp, hm, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  dsimp only [θ]
  push_cast
  ring

/-- Index reflection invariance `λ_{-l} = λ_l` for symmetric tridiagonal circulants (`a₀ = a₂`). -/
theorem tridiagCirculantEigenvalue_symm_neg {N : ℕ} [NeZero N] (a₁ a₂ : ℂ) (l : Fin N) :
    tridiagCirculantEigenvalue N a₂ a₁ a₂ (-l) = tridiagCirculantEigenvalue N a₂ a₁ a₂ l := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [tridiagCirculantEigenvalue_def, tridiagCirculantEigenvalue_def]
  by_cases hl : (l : ℕ) = 0
  · obtain rfl : l = 0 := Fin.ext hl
    simp
  · have hval : (((-l : Fin N) : ℕ) : ℂ) = (N : ℂ) - (l : ℂ) := by
      rw [Fin.val_neg' l, Nat.mod_eq_of_lt (by omega), Nat.cast_sub l.isLt.le]
    have hexp1 :
        Complex.exp (2 * Real.pi * Complex.I * ((-l : Fin N) : ℂ) / (N : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) := by
      rw [hval, show 2 * Real.pi * Complex.I * ((N : ℂ) - (l : ℂ)) / (N : ℂ) =
        2 * Real.pi * Complex.I + (-2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) by
          field_simp [hNne]; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    have hexp2 :
        Complex.exp (-2 * Real.pi * Complex.I * ((-l : Fin N) : ℂ) / (N : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) := by
      rw [hval, show -2 * Real.pi * Complex.I * ((N : ℂ) - (l : ℂ)) / (N : ℂ) =
        -(2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ) by
          field_simp [hNne]; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]
    rw [hexp1, hexp2]
    ring

/-- Pure-imaginary sine eigenvalue formula for an antisymmetric off-diagonal tridiagonal circulant
matrix (`a₀ = -a₂`). -/
theorem tridiagCirculantEigenvalue_antisymm (N : ℕ) (a₁ a₂ : ℝ) (l : Fin N) :
    tridiagCirculantEigenvalue N (-a₂ : ℂ) (a₁ : ℂ) (a₂ : ℂ) l =
      (a₁ : ℂ) + Complex.I * ((2 * a₂ * Real.sin (2 * Real.pi * (l : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  let θ : ℝ := 2 * Real.pi * (l : ℝ) / (N : ℝ)
  have hp : 2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  have hm : -2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  rw [tridiagCirculantEigenvalue_def, hp, hm, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  dsimp only [θ]
  push_cast
  ring

private lemma conj_exp_neg_two_pi_I_fin {N : ℕ} [NeZero N] (l : Fin N) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((-l : Fin N) : ℂ) / (N : ℂ)) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← Complex.exp_conj, show starRingEnd ℂ (2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) =
      -2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ) by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring]
  by_cases hl : (l : ℕ) = 0
  · obtain rfl : l = 0 := Fin.ext hl
    simp
  · rw [show (((-l : Fin N) : ℕ) : ℂ) = (N : ℂ) - (l : ℂ) by
        rw [Fin.val_neg' l, Nat.mod_eq_of_lt (by omega), Nat.cast_sub l.isLt.le],
      show 2 * Real.pi * Complex.I * ((N : ℂ) - (l : ℂ)) / (N : ℂ) =
        -2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ) + 2 * Real.pi * Complex.I by
          field_simp [hNne]; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Conjugate symmetry `star (λ_l) = λ_{-l}` for any real-coefficient tridiagonal circulant
eigenvalue. -/
theorem star_tridiagCirculantEigenvalue_ofReal {N : ℕ} [NeZero N] (a₀ a₁ a₂ : ℝ) (l : Fin N) :
    star (tridiagCirculantEigenvalue N (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ) l) =
      tridiagCirculantEigenvalue N (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ) (-l) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [tridiagCirculantEigenvalue_def, tridiagCirculantEigenvalue_def, RCLike.star_def, map_add,
    map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    conj_exp_neg_two_pi_I_fin l]
  congr 2
  rw [← Complex.exp_conj, show starRingEnd ℂ (-2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ)) =
      2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ) by
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring]
  by_cases hl : (l : ℕ) = 0
  · obtain rfl : l = 0 := Fin.ext hl
    simp
  · rw [show (((-l : Fin N) : ℕ) : ℂ) = (N : ℂ) - (l : ℂ) by
        rw [Fin.val_neg' l, Nat.mod_eq_of_lt (by omega), Nat.cast_sub l.isLt.le],
      show -2 * Real.pi * Complex.I * ((N : ℂ) - (l : ℂ)) / (N : ℂ) =
        2 * Real.pi * Complex.I * (l : ℂ) / (N : ℂ) - 2 * Real.pi * Complex.I by
          field_simp [hNne]; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- Conjugate symmetry `star (λ_l) = λ_{-l}` in the antisymmetric off-diagonal case `a₀ = -a₂`. -/
theorem star_tridiagCirculantEigenvalue_antisymm {N : ℕ} [NeZero N] (a₁ a₂ : ℝ) (l : Fin N) :
    star (tridiagCirculantEigenvalue N (-a₂ : ℂ) (a₁ : ℂ) (a₂ : ℂ) l) =
      tridiagCirculantEigenvalue N (-a₂ : ℂ) (a₁ : ℂ) (a₂ : ℂ) (-l) := by
  simpa only [Complex.ofReal_neg] using
    star_tridiagCirculantEigenvalue_ofReal (-a₂) a₁ a₂ l

/-- Extremal antisymmetric eigenvalues at `l = K` and `l = 3 * K` when `N = 4 * K` (`K ≠ 0`):
`λ_K = a₁ + I * (2 * a₂)` and `λ_{3K} = a₁ - I * (2 * a₂)`. -/
theorem tridiagCirculantEigenvalue_antisymm_four_mul {K : ℕ} [NeZero K] (a₁ a₂ : ℝ) :
    tridiagCirculantEigenvalue (4 * K) (-a₂ : ℂ) (a₁ : ℂ) (a₂ : ℂ)
        ⟨K, by have := NeZero.pos K; omega⟩ =
      (a₁ : ℂ) + Complex.I * (2 * (a₂ : ℂ)) ∧
    tridiagCirculantEigenvalue (4 * K) (-a₂ : ℂ) (a₁ : ℂ) (a₂ : ℂ)
        ⟨3 * K, by have := NeZero.pos K; omega⟩ =
      (a₁ : ℂ) - Complex.I * (2 * (a₂ : ℂ)) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  constructor
  · rw [tridiagCirculantEigenvalue_antisymm]
    have hsin : Real.sin (2 * Real.pi * (K : ℝ) / ((4 * K : ℕ) : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (K : ℝ) / ((4 * K : ℕ) : ℝ) = Real.pi / 2 by
        push_cast; field_simp [hK]; ring]
      exact Real.sin_pi_div_two
    simp only [hsin, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  · rw [tridiagCirculantEigenvalue_antisymm]
    have hsin : Real.sin (2 * Real.pi * ((3 * K : ℕ) : ℝ) / ((4 * K : ℕ) : ℝ)) = -1 := by
      rw [show 2 * Real.pi * ((3 * K : ℕ) : ℝ) / ((4 * K : ℕ) : ℝ) = Real.pi + Real.pi / 2 by
        push_cast; field_simp [hK]; ring, Real.sin_add, Real.sin_pi, Real.cos_pi,
        Real.sin_pi_div_two]
      ring
    simp only [hsin, mul_neg, mul_one, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring

end SymmAndAntisymm

/-! ### Section 3: 2D periodic block-circulant lattice matrices -/

section Lattice2D

/-- The `(N * M) × (N * M)` 2D periodic block-circulant 5-point stencil lattice matrix
`tridiagCirculant N a₀ a₁ a₀ ⊗ₖ 1 + 1 ⊗ₖ tridiagCirculant M a₂ 0 a₂` over a ring `R`. -/
def lattice2DMatrix {R : Type*} [Ring R] (N M : ℕ) (a₀ a₁ a₂ : R) :
    Matrix (Fin N × Fin M) (Fin N × Fin M) R :=
  tridiagCirculant N a₀ a₁ a₀ ⊗ₖ (1 : Matrix (Fin M) (Fin M) R) +
    (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ tridiagCirculant M a₂ 0 a₂

theorem lattice2DMatrix_def {R : Type*} [Ring R] (N M : ℕ) (a₀ a₁ a₂ : R) :
    lattice2DMatrix N M a₀ a₁ a₂ =
      tridiagCirculant N a₀ a₁ a₀ ⊗ₖ (1 : Matrix (Fin M) (Fin M) R) +
        (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ tridiagCirculant M a₂ 0 a₂ := rfl

@[simp, grind =]
theorem lattice2DMatrix_apply {R : Type*} [Ring R] (N M : ℕ) (a₀ a₁ a₂ : R)
    (p q : Fin N × Fin M) :
    lattice2DMatrix N M a₀ a₁ a₂ p q =
      (if p.2 = q.2 then tridiagCirculantRow N a₀ a₁ a₀ (q.1 - p.1) else 0) +
        (if p.1 = q.1 then tridiagCirculantRow M a₂ 0 a₂ (q.2 - p.2) else 0) := by
  rw [lattice2DMatrix_def, Matrix.add_apply, Matrix.kronecker_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.one_apply, tridiagCirculant_apply, tridiagCirculant_apply]
  simp

/-- Entrywise application of a ring homomorphism commutes with `Matrix.lattice2DMatrix`. -/
theorem map_lattice2DMatrix {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (N M : ℕ)
    (a₀ a₁ a₂ : R) :
    (lattice2DMatrix N M a₀ a₁ a₂).map f = lattice2DMatrix N M (f a₀) (f a₁) (f a₂) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  have hN : NeZero N := i.neZero
  have hM : NeZero M := j.neZero
  simp only [map_apply, lattice2DMatrix_apply, map_add, apply_ite f, map_zero,
    map_tridiagCirculantRow]

/-- `lattice2DMatrix N M a₀ a₁ a₂` is symmetric over any ring `R`. -/
theorem isSymm_lattice2DMatrix {R : Type*} [Ring R] (N M : ℕ) (a₀ a₁ a₂ : R) :
    (lattice2DMatrix N M a₀ a₁ a₂).IsSymm := by
  rw [IsSymm, lattice2DMatrix_def, transpose_add, ← kroneckerMap_transpose,
    ← kroneckerMap_transpose, transpose_one, transpose_one,
    (isSymm_tridiagCirculant_of_eq (rfl : a₀ = a₀)).eq,
    (isSymm_tridiagCirculant_of_eq (rfl : a₂ = a₂)).eq]

/-- Over `ℝ`, `lattice2DMatrix N M a₀ a₁ a₂` is Hermitian. -/
theorem isHermitian_lattice2DMatrix (N M : ℕ) (a₀ a₁ a₂ : ℝ) :
    (lattice2DMatrix N M a₀ a₁ a₂).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_lattice2DMatrix N M a₀ a₁ a₂)

/-- Over `ℂ` with real parameters, `lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ)` is Hermitian. -/
theorem isHermitian_lattice2DMatrix_ofReal (N M : ℕ) (a₀ a₁ a₂ : ℝ) :
    (lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ)).IsHermitian := by
  change (lattice2DMatrix N M (Complex.ofRealHom a₀) (Complex.ofRealHom a₁)
    (Complex.ofRealHom a₂)).IsHermitian
  rw [← map_lattice2DMatrix Complex.ofRealHom]
  exact (isHermitian_lattice2DMatrix N M a₀ a₁ a₂).map _ fun x ↦ by simp

private lemma lattice2DMatrix_eq_tridiag_ite {R : Type*} [Ring R] (N M : ℕ) (a₀ a₁ a₂ : R)
    (i i' : Fin N) (j j' : Fin M) :
    lattice2DMatrix N M a₀ a₁ a₂ (i, j) (i', j') =
      (if j = j' then tridiagCirculant N a₀ a₁ a₀ i i' else 0) +
        (if i = i' then tridiagCirculant M a₂ 0 a₂ j j' else 0) :=
  lattice2DMatrix_apply N M a₀ a₁ a₂ (i, j) (i', j')

/-- Diagonal entry `((i, j), (i, j))` of `lattice2DMatrix N M a₀ a₁ a₂` for `2 ≤ N`, `2 ≤ M`
(in particular for `3 ≤ N`, `3 ≤ M`). -/
theorem lattice2DMatrix_apply_self {R : Type*} [Ring R] {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (a₀ a₁ a₂ : R) (i : Fin N) (j : Fin M) :
    lattice2DMatrix N M a₀ a₁ a₂ (i, j) (i, j) = a₁ := by
  rw [lattice2DMatrix_eq_tridiag_ite]
  simp only [↓reduceIte, tridiagCirculant_apply_self hN, tridiagCirculant_apply_self hM, add_zero]

/-- Periodic vertical neighbor entry `((i, j), (i + 1, j))` for `3 ≤ N`. -/
theorem lattice2DMatrix_apply_add_one_left {R : Type*} [Ring R] {N M : ℕ} [NeZero N] (hN : 3 ≤ N)
    (a₀ a₁ a₂ : R) (i : Fin N) (j : Fin M) :
    lattice2DMatrix N M a₀ a₁ a₂ (i, j) (i + 1, j) = a₀ := by
  have hne : i ≠ i + 1 := fun h ↦
    fin_zero_ne_one (by omega : 2 ≤ N) (by simpa using congrArg (· - i) h)
  rw [lattice2DMatrix_eq_tridiag_ite]
  simp only [↓reduceIte, hne, tridiagCirculant_apply_add_one hN, add_zero]

/-- Periodic vertical neighbor entry `((i, j), (i - 1, j))` for `3 ≤ N`. -/
theorem lattice2DMatrix_apply_sub_one_left {R : Type*} [Ring R] {N M : ℕ} [NeZero N] (hN : 3 ≤ N)
    (a₀ a₁ a₂ : R) (i : Fin N) (j : Fin M) :
    lattice2DMatrix N M a₀ a₁ a₂ (i, j) (i - 1, j) = a₀ := by
  have hne : i ≠ i - 1 := fun h ↦
    fin_zero_ne_neg_one (by omega : 2 ≤ N) (by simpa [sub_eq_add_neg] using congrArg (· - i) h)
  rw [lattice2DMatrix_eq_tridiag_ite]
  simp only [↓reduceIte, hne, tridiagCirculant_apply_sub_one hN, add_zero]

/-- Periodic horizontal neighbor entry `((i, j), (i, j + 1))` for `3 ≤ M`. -/
theorem lattice2DMatrix_apply_add_one_right {R : Type*} [Ring R] {N M : ℕ} [NeZero M] (hM : 3 ≤ M)
    (a₀ a₁ a₂ : R) (i : Fin N) (j : Fin M) :
    lattice2DMatrix N M a₀ a₁ a₂ (i, j) (i, j + 1) = a₂ := by
  have hne : j ≠ j + 1 := fun h ↦
    fin_zero_ne_one (by omega : 2 ≤ M) (by simpa using congrArg (· - j) h)
  rw [lattice2DMatrix_eq_tridiag_ite]
  simp only [↓reduceIte, hne, tridiagCirculant_apply_add_one hM, zero_add]

/-- Periodic horizontal neighbor entry `((i, j), (i, j - 1))` for `3 ≤ M`. -/
theorem lattice2DMatrix_apply_sub_one_right {R : Type*} [Ring R] {N M : ℕ} [NeZero M] (hM : 3 ≤ M)
    (a₀ a₁ a₂ : R) (i : Fin N) (j : Fin M) :
    lattice2DMatrix N M a₀ a₁ a₂ (i, j) (i, j - 1) = a₂ := by
  have hne : j ≠ j - 1 := fun h ↦
    fin_zero_ne_neg_one (by omega : 2 ≤ M) (by simpa [sub_eq_add_neg] using congrArg (· - j) h)
  rw [lattice2DMatrix_eq_tridiag_ite]
  simp only [↓reduceIte, hne, tridiagCirculant_apply_sub_one hM, zero_add]

/-- Off-stencil entries of `lattice2DMatrix N M a₀ a₁ a₂` vanish outside the 5-point stencil. -/
theorem lattice2DMatrix_apply_eq_zero {R : Type*} [Ring R] {N M : ℕ} [NeZero N] [NeZero M]
    (a₀ a₁ a₂ : R) {i i' : Fin N} {j j' : Fin M}
    (hN : j' = j → i' ≠ i ∧ i' ≠ i + 1 ∧ i' ≠ i - 1)
    (hM : i' = i → j' ≠ j ∧ j' ≠ j + 1 ∧ j' ≠ j - 1) :
    lattice2DMatrix N M a₀ a₁ a₂ (i, j) (i', j') = 0 := by
  rw [lattice2DMatrix_eq_tridiag_ite]
  have t1 : (if j = j' then tridiagCirculant N a₀ a₁ a₀ i i' else 0) = 0 := by
    split_ifs with hj
    · obtain ⟨h0, h1, h2⟩ := hN hj.symm
      exact tridiagCirculant_apply_of_ne a₀ a₁ a₀ h0 h1 h2
    · rfl
  have t2 : (if i = i' then tridiagCirculant M a₂ 0 a₂ j j' else 0) = 0 := by
    split_ifs with hi
    · obtain ⟨h0, h1, h2⟩ := hM hi.symm
      exact tridiagCirculant_apply_of_ne a₂ 0 a₂ h0 h1 h2
    · rfl
  rw [t1, t2, add_zero]

/-- Unitarity of the 2D DFT matrix `posDFTMatrix N ⊗ₖ posDFTMatrix M`. -/
theorem posDFTMatrix_kronecker_mem_unitaryGroup (N M : ℕ) [NeZero N] [NeZero M] :
    posDFTMatrix N ⊗ₖ posDFTMatrix M ∈ Matrix.unitaryGroup (Fin N × Fin M) ℂ :=
  Matrix.kronecker_mem_unitary (posDFTMatrix_mem_unitaryGroup N) (posDFTMatrix_mem_unitaryGroup M)

/-- Unitary 2D DFT diagonalization of the 2D periodic block-circulant lattice matrix. -/
theorem posDFTMatrix_kronecker_conjTranspose_mul_lattice2DMatrix (N M : ℕ) [NeZero N] [NeZero M]
    (a₀ a₁ a₂ : ℝ) :
    (posDFTMatrix N ⊗ₖ posDFTMatrix M)ᴴ * lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ) *
        (posDFTMatrix N ⊗ₖ posDFTMatrix M) =
      diagonal (fun p : Fin N × Fin M ↦
        (a₁ + 2 * a₀ * Real.cos (2 * Real.pi * (p.1 : ℝ) / N) +
          2 * a₂ * Real.cos (2 * Real.pi * (p.2 : ℝ) / M) : ℂ)) := by
  rw [conjTranspose_kronecker, lattice2DMatrix_def, Matrix.mul_add, Matrix.add_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, posDFTMatrix_conjTranspose_mul_self,
    posDFTMatrix_conjTranspose_mul_self,
    posDFTMatrix_conjTranspose_mul_tridiagCirculant_mul_posDFTMatrix,
    posDFTMatrix_conjTranspose_mul_tridiagCirculant_mul_posDFTMatrix,
    ← diagonal_one, ← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal,
    diagonal_add]
  refine congrArg diagonal (funext fun ⟨k, l⟩ ↦ ?_)
  simp only [mul_one, one_mul]
  rw [tridiagCirculantEigenvalue_symm N a₁ a₀ k, show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl,
    tridiagCirculantEigenvalue_symm M 0 a₂ l]
  push_cast
  ring

/-- Spectral decomposition of `lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ)` via
`posDFTMatrix N ⊗ₖ posDFTMatrix M`. -/
theorem lattice2DMatrix_eq_posDFTMatrix_kronecker_mul_diagonal_mul_conjTranspose (N M : ℕ)
    [NeZero N] [NeZero M] (a₀ a₁ a₂ : ℝ) :
    lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ) =
      (posDFTMatrix N ⊗ₖ posDFTMatrix M) *
        diagonal (fun p : Fin N × Fin M ↦
          (a₁ + 2 * a₀ * Real.cos (2 * Real.pi * (p.1 : ℝ) / N) +
            2 * a₂ * Real.cos (2 * Real.pi * (p.2 : ℝ) / M) : ℂ)) *
        (posDFTMatrix N ⊗ₖ posDFTMatrix M)ᴴ := by
  set U := posDFTMatrix N ⊗ₖ posDFTMatrix M
  have hU := posDFTMatrix_kronecker_mem_unitaryGroup N M
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hU)
  calc
    lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ)
        = (U * Uᴴ) * lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ) * (U * Uᴴ) := by
      rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ) * U) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun p : Fin N × Fin M ↦
          (a₁ + 2 * a₀ * Real.cos (2 * Real.pi * (p.1 : ℝ) / N) +
            2 * a₂ * Real.cos (2 * Real.pi * (p.2 : ℝ) / M) : ℂ)) * Uᴴ := by
      rw [posDFTMatrix_kronecker_conjTranspose_mul_lattice2DMatrix]

/-- Determinant of the resolvent pencil `z • 1 - lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ)`
for arbitrary `N M : ℕ`. -/
theorem det_scalar_sub_lattice2DMatrix (N M : ℕ) (a₀ a₁ a₂ : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) -
        lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ)).det =
      ∏ p : Fin N × Fin M,
        (z - (a₁ + 2 * a₀ * Real.cos (2 * Real.pi * (p.1 : ℝ) / N) +
          2 * a₂ * Real.cos (2 * Real.pi * (p.2 : ℝ) / M) : ℂ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  set U := posDFTMatrix N ⊗ₖ posDFTMatrix M
  have hUHU : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (posDFTMatrix_kronecker_mem_unitaryGroup N M)
  have hconj :
      Uᴴ * (z • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) -
        lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ)) * U =
      diagonal (fun p : Fin N × Fin M ↦
        z - (a₁ + 2 * a₀ * Real.cos (2 * Real.pi * (p.1 : ℝ) / N) +
          2 * a₂ * Real.cos (2 * Real.pi * (p.2 : ℝ) / M) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUHU,
      posDFTMatrix_kronecker_conjTranspose_mul_lattice2DMatrix]
    ext a b
    by_cases hab : a = b <;> simp [hab]
  have hdet := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, ← Matrix.det_mul, hUHU,
    Matrix.det_one, one_mul] at hdet
  exact hdet

/-- Characteristic polynomial of `lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ)`. -/
theorem charpoly_lattice2DMatrix (N M : ℕ) (a₀ a₁ a₂ : ℝ) :
    (lattice2DMatrix N M (a₀ : ℂ) (a₁ : ℂ) (a₂ : ℂ)).charpoly =
      ∏ p : Fin N × Fin M, (Polynomial.X - Polynomial.C
        (a₁ + 2 * a₀ * Real.cos (2 * Real.pi * (p.1 : ℝ) / N) +
          2 * a₂ * Real.cos (2 * Real.pi * (p.2 : ℝ) / M) : ℂ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  set U := posDFTMatrix N ⊗ₖ posDFTMatrix M
  have hUHU : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (posDFTMatrix_kronecker_mem_unitaryGroup N M)
  rw [lattice2DMatrix_eq_posDFTMatrix_kronecker_mul_diagonal_mul_conjTranspose,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUHU, Matrix.one_mul, Matrix.charpoly_diagonal]

/-- Characteristic polynomial of `(lattice2DMatrix N M a₀ a₁ a₂).map Complex.ofReal` for real
parameters. -/
theorem charpoly_map_ofReal_lattice2DMatrix (N M : ℕ) (a₀ a₁ a₂ : ℝ) :
    ((lattice2DMatrix N M a₀ a₁ a₂).map Complex.ofReal).charpoly =
      ∏ p : Fin N × Fin M, (Polynomial.X - Polynomial.C
        (a₁ + 2 * a₀ * Real.cos (2 * Real.pi * (p.1 : ℝ) / N) +
          2 * a₂ * Real.cos (2 * Real.pi * (p.2 : ℝ) / M) : ℂ)) := by
  change ((lattice2DMatrix N M a₀ a₁ a₂).map Complex.ofRealHom).charpoly = _
  rw [map_lattice2DMatrix]
  exact charpoly_lattice2DMatrix N M a₀ a₁ a₂

end Lattice2D

/-! ### Section 4: Concrete low-dimensional witnesses -/

section Witnesses

/-- Concrete `N = 1` witness (`a₀ = 2, a₁ = 5, a₂ = 3`): the `1 × 1` entry and eigenvalue both
equal `10`, `det = 10`, and `(12 • 1 - A).det = 2`. -/
theorem tridiagCirculant_fin_one_witness :
    let A : Matrix (Fin 1) (Fin 1) ℂ := tridiagCirculant 1 2 5 3
    A 0 0 = 10 ∧
      tridiagCirculantEigenvalue 1 2 5 3 0 = 10 ∧
      A.det = 10 ∧
      ((12 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - A).det = 2 := by
  intro A
  have h00 : A 0 0 = 10 := by
    change tridiagCirculant 1 (2 : ℂ) 5 3 0 0 = 10
    rw [tridiagCirculant_one_apply]
    norm_num
  have heig : tridiagCirculantEigenvalue 1 2 5 3 0 = 10 := by
    rw [tridiagCirculantEigenvalue_def]
    norm_num
  have hdet : A.det = 10 := by
    rw [Matrix.det_fin_one, h00]
  have hshift : ((12 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - A).det = 2 := by
    rw [det_scalar_sub_tridiagCirculant, Fin.prod_univ_one, heig]
    norm_num
  exact ⟨h00, heig, hdet, hshift⟩

/-- Concrete `N = 2` non-symmetric (`a₀ = 1, a₁ = 4, a₂ = 2`) witness: off-diagonals sum to `3`,
eigenvalues equal `7` and `1`, `det = 7`, and `(10 • 1 - A).det = 27`. -/
theorem tridiagCirculant_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := tridiagCirculant 2 1 4 2
    A 0 0 = 4 ∧ A 0 1 = 3 ∧ A 1 0 = 3 ∧ A 1 1 = 4 ∧
      tridiagCirculantEigenvalue 2 1 4 2 0 = 7 ∧
      tridiagCirculantEigenvalue 2 1 4 2 1 = 1 ∧
      A.det = 7 ∧
      ((10 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = 27 := by
  intro A
  have h00 : A 0 0 = 4 := tridiagCirculant_two_zero_zero 1 4 2
  have h01 : A 0 1 = 3 := by
    change tridiagCirculant 2 (1 : ℂ) 4 2 0 1 = 3
    rw [tridiagCirculant_two_zero_one]; norm_num
  have h10 : A 1 0 = 3 := by
    change tridiagCirculant 2 (1 : ℂ) 4 2 1 0 = 3
    rw [tridiagCirculant_two_one_zero]; norm_num
  have h11 : A 1 1 = 4 := tridiagCirculant_two_one_one 1 4 2
  have heig0 : tridiagCirculantEigenvalue 2 1 4 2 0 = 7 := by
    rw [tridiagCirculantEigenvalue_def]; norm_num
  have heig1 : tridiagCirculantEigenvalue 2 1 4 2 1 = 1 := by
    rw [tridiagCirculantEigenvalue_def]
    have hp : 2 * Real.pi * Complex.I * ((1 : Fin 2) : ℂ) / ((2 : ℕ) : ℂ) =
        Real.pi * Complex.I := by
      simp; ring
    have hm : -2 * Real.pi * Complex.I * ((1 : Fin 2) : ℂ) / ((2 : ℕ) : ℂ) =
        -(Real.pi * Complex.I) := by
      simp; ring
    rw [hp, hm, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hdet : A.det = 7 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]
    norm_num
  have hshift : ((10 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = 27 := by
    rw [det_scalar_sub_tridiagCirculant, Fin.prod_univ_two, heig0, heig1]
    norm_num
  exact ⟨h00, h01, h10, h11, heig0, heig1, hdet, hshift⟩

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi * (1 : ℝ) / (3 : ℝ)) = -(1 / 2) := by
  rw [show 2 * Real.pi * (1 : ℝ) / (3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (2 * Real.pi * (2 : ℝ) / (3 : ℝ)) = -(1 / 2) := by
  rw [show 2 * Real.pi * (2 : ℝ) / (3 : ℝ) = Real.pi + Real.pi / 3 by ring, Real.cos_add,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi * (1 : ℝ) / (3 : ℝ)) = √3 / 2 := by
  rw [show 2 * Real.pi * (1 : ℝ) / (3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (2 * Real.pi * (2 : ℝ) / (3 : ℝ)) = -(√3 / 2) := by
  rw [show 2 * Real.pi * (2 : ℝ) / (3 : ℝ) = Real.pi + Real.pi / 3 by ring, Real.sin_add,
    Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three]
  ring

/-- Concrete `N = 3` symmetric witness (`a₀ = 1, a₁ = 2, a₂ = 1`): symmetric matrix with
eigenvalues `4, 1, 1`, `det = 4`, and `(3 • 1 - A).det = -4`. -/
theorem tridiagCirculant_fin_three_symm_witness :
    let A : Matrix (Fin 3) (Fin 3) ℂ := tridiagCirculant 3 1 2 1
    A.IsSymm ∧
      tridiagCirculantEigenvalue 3 1 2 1 0 = 4 ∧
      tridiagCirculantEigenvalue 3 1 2 1 1 = 1 ∧
      tridiagCirculantEigenvalue 3 1 2 1 2 = 1 ∧
      A.det = 4 ∧
      ((3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A).det = -4 := by
  intro A
  have hsymm : A.IsSymm := isSymm_tridiagCirculant_of_eq rfl
  have heig0 : tridiagCirculantEigenvalue 3 1 2 1 0 = 4 := by
    have h := tridiagCirculantEigenvalue_symm 3 2 1 0
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at h
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, h]
    norm_num
  have heig1 : tridiagCirculantEigenvalue 3 1 2 1 1 = 1 := by
    have h := tridiagCirculantEigenvalue_symm 3 2 1 1
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, h]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [cos_two_pi_div_three]
    norm_num
  have heig2 : tridiagCirculantEigenvalue 3 1 2 1 2 = 1 := by
    have h := tridiagCirculantEigenvalue_symm 3 2 1 2
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, h,
      show ((2 : Fin 3) : ℝ) = 2 by norm_num, show ((3 : ℕ) : ℝ) = 3 by norm_num,
      cos_four_pi_div_three]
    norm_num
  have hdet : A.det = 4 := by
    have hdiag : ∀ i : Fin 3, A i i = 2 := tridiagCirculant_apply_self (by decide) 1 2 1
    have hsup : ∀ i : Fin 3, A i (i + 1) = 1 := tridiagCirculant_apply_add_one (by decide) 1 2 1
    have hsub : ∀ i : Fin 3, A i (i - 1) = 1 := tridiagCirculant_apply_sub_one (by decide) 1 2 1
    have h01 : A 0 1 = 1 := by rw [show (1 : Fin 3) = 0 + 1 by decide]; exact hsup 0
    have h02 : A 0 2 = 1 := by rw [show (2 : Fin 3) = 0 - 1 by decide]; exact hsub 0
    have h10 : A 1 0 = 1 := by rw [show (0 : Fin 3) = 1 - 1 by decide]; exact hsub 1
    have h12 : A 1 2 = 1 := by rw [show (2 : Fin 3) = 1 + 1 by decide]; exact hsup 1
    have h20 : A 2 0 = 1 := by rw [show (0 : Fin 3) = 2 + 1 by decide]; exact hsup 2
    have h21 : A 2 1 = 1 := by rw [show (1 : Fin 3) = 2 - 1 by decide]; exact hsub 2
    rw [Matrix.det_fin_three, hdiag 0, hdiag 1, hdiag 2, h01, h02, h10, h12, h20, h21]
    norm_num
  have hshift : ((3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A).det = -4 := by
    rw [det_scalar_sub_tridiagCirculant, Fin.prod_univ_three, heig0, heig1, heig2]
    norm_num
  exact ⟨hsymm, heig0, heig1, heig2, hdet, hshift⟩

/-- Concrete `N = 3` antisymmetric off-diagonal witness (`a₀ = -1, a₁ = 2, a₂ = 1`): eigenvalues
`2`, `2 + I * √3`, `2 - I * √3`, conjugate symmetry `star λ_1 = λ_2`, and `det = 14`. -/
theorem tridiagCirculant_fin_three_antisymm_witness :
    let A : Matrix (Fin 3) (Fin 3) ℂ := tridiagCirculant 3 (-1) 2 1
    tridiagCirculantEigenvalue 3 (-1) 2 1 0 = 2 ∧
      tridiagCirculantEigenvalue 3 (-1) 2 1 1 = 2 + Complex.I * (√3 : ℂ) ∧
      tridiagCirculantEigenvalue 3 (-1) 2 1 2 = 2 - Complex.I * (√3 : ℂ) ∧
      star (tridiagCirculantEigenvalue 3 (-1) 2 1 1) =
        tridiagCirculantEigenvalue 3 (-1) 2 1 2 ∧
      A.det = 14 := by
  intro A
  have heig0 : tridiagCirculantEigenvalue 3 (-1) 2 1 0 = 2 := by
    have h := tridiagCirculantEigenvalue_antisymm 3 2 1 0
    simpa using h
  have heig1 : tridiagCirculantEigenvalue 3 (-1) 2 1 1 = 2 + Complex.I * (√3 : ℂ) := by
    have h := tridiagCirculantEigenvalue_antisymm 3 2 1 1
    rw [show (-1 : ℂ) = (-(1 : ℝ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, h]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [sin_two_pi_div_three]
    push_cast
    ring
  have heig2 : tridiagCirculantEigenvalue 3 (-1) 2 1 2 = 2 - Complex.I * (√3 : ℂ) := by
    have h := tridiagCirculantEigenvalue_antisymm 3 2 1 2
    rw [show (-1 : ℂ) = (-(1 : ℝ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, h, show ((2 : Fin 3) : ℝ) = 2 by norm_num,
      show ((3 : ℕ) : ℝ) = 3 by norm_num, sin_four_pi_div_three]
    push_cast
    ring
  have hstar : star (tridiagCirculantEigenvalue 3 (-1) 2 1 1) =
      tridiagCirculantEigenvalue 3 (-1) 2 1 2 := by
    rw [show (2 : Fin 3) = -1 by decide]
    simpa using star_tridiagCirculantEigenvalue_antisymm 2 1 (1 : Fin 3)
  have hdet : A.det = 14 := by
    have hneg : A.det = (-1 : ℂ) ^ 3 * ((0 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A).det := by
      rw [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin]
      ring
    rw [hneg, det_scalar_sub_tridiagCirculant, Fin.prod_univ_three, heig0, heig1, heig2]
    have hsq : (√3 : ℂ) * (√3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    calc
      (-1 : ℂ) ^ 3 * ((0 - 2) * (0 - (2 + Complex.I * ↑√3)) * (0 - (2 - Complex.I * ↑√3))) =
          2 * (4 - Complex.I ^ 2 * ((√3 : ℂ) * (√3 : ℂ))) := by ring
      _ = 14 := by rw [Complex.I_sq, hsq]; norm_num
  exact ⟨heig0, heig1, heig2, hstar, hdet⟩

/-- Concrete `N = 4` (`K = 1`) extremal antisymmetric witness (`a₀ = -1, a₁ = 0, a₂ = 1`):
`λ_1 = 2 * I`, `λ_3 = -2 * I`, and `A.det = 0` (`λ_0 = 0`). -/
theorem tridiagCirculant_fin_four_antisymm_witness :
    let A : Matrix (Fin 4) (Fin 4) ℂ := tridiagCirculant 4 (-1) 0 1
    tridiagCirculantEigenvalue 4 (-1) 0 1 1 = 2 * Complex.I ∧
      tridiagCirculantEigenvalue 4 (-1) 0 1 3 = -(2 * Complex.I) ∧
      A.det = 0 := by
  intro A
  obtain ⟨h1, h3⟩ := tridiagCirculantEigenvalue_antisymm_four_mul (K := 1) (0 : ℝ) 1
  have h1' : tridiagCirculantEigenvalue 4 (-1) 0 1 1 = 2 * Complex.I := by
    simpa [mul_comm] using h1
  have h3' : tridiagCirculantEigenvalue 4 (-1) 0 1 3 = -(2 * Complex.I) := by
    simpa [mul_comm] using h3
  have h0 : tridiagCirculantEigenvalue 4 (-1) 0 1 0 = 0 := by
    simpa using tridiagCirculantEigenvalue_antisymm 4 0 1 0
  have hdet : A.det = 0 := by
    have hneg : A.det = (-1 : ℂ) ^ 4 * ((0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - A).det := by
      rw [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin]
      ring
    rw [hneg, det_scalar_sub_tridiagCirculant, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4))
      (by simp [h0]), mul_zero]
  exact ⟨h1', h3', hdet⟩

/-- Concrete `(N, M) = (2, 3)` 2D lattice witness (`a₀ = 1, a₁ = 5, a₂ = 1`): symmetric `6 × 6`
block-circulant matrix with eigenvalues `(9, 6, 6, 5, 2, 2)`, `det = 6480`, and
`(10 • 1 - L).det = 5120`. -/
theorem lattice2DMatrix_fin_two_fin_three_witness :
    let L : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := lattice2DMatrix 2 3 1 5 1
    L.IsSymm ∧
      ((posDFTMatrix 2 ⊗ₖ posDFTMatrix 3)ᴴ * L * (posDFTMatrix 2 ⊗ₖ posDFTMatrix 3))
        (0, 0) (0, 0) = 9 ∧
      ((posDFTMatrix 2 ⊗ₖ posDFTMatrix 3)ᴴ * L * (posDFTMatrix 2 ⊗ₖ posDFTMatrix 3))
        (0, 1) (0, 1) = 6 ∧
      ((posDFTMatrix 2 ⊗ₖ posDFTMatrix 3)ᴴ * L * (posDFTMatrix 2 ⊗ₖ posDFTMatrix 3))
        (1, 0) (1, 0) = 5 ∧
      ((posDFTMatrix 2 ⊗ₖ posDFTMatrix 3)ᴴ * L * (posDFTMatrix 2 ⊗ₖ posDFTMatrix 3))
        (1, 1) (1, 1) = 2 ∧
      L.det = 6480 ∧
      ((10 : ℂ) • (1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) - L).det = 5120 := by
  intro L
  have hsymm : L.IsSymm := isSymm_lattice2DMatrix 2 3 1 5 1
  have hL : L = lattice2DMatrix 2 3 ((1 : ℝ) : ℂ) ((5 : ℝ) : ℂ) ((1 : ℝ) : ℂ) := by
    simp [L]
  have hdiag := posDFTMatrix_kronecker_conjTranspose_mul_lattice2DMatrix 2 3 1 5 1
  have hcos1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    simpa using cos_two_pi_div_three
  have he00 :
      ((posDFTMatrix 2 ⊗ₖ posDFTMatrix 3)ᴴ * L * (posDFTMatrix 2 ⊗ₖ posDFTMatrix 3))
        (0, 0) (0, 0) = 9 := by
    rw [hL, hdiag, diagonal_apply_eq]
    norm_num
  have he01 :
      ((posDFTMatrix 2 ⊗ₖ posDFTMatrix 3)ᴴ * L * (posDFTMatrix 2 ⊗ₖ posDFTMatrix 3))
        (0, 1) (0, 1) = 6 := by
    rw [hL, hdiag, diagonal_apply_eq]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one,
      Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [hcos1]
    norm_num
  have he10 :
      ((posDFTMatrix 2 ⊗ₖ posDFTMatrix 3)ᴴ * L * (posDFTMatrix 2 ⊗ₖ posDFTMatrix 3))
        (1, 0) (1, 0) = 5 := by
    rw [hL, hdiag, diagonal_apply_eq]
    simp only [Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat, Fin.val_zero, Nat.cast_zero,
      mul_zero, zero_div, Real.cos_zero]
    rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]
    norm_num
  have he11 :
      ((posDFTMatrix 2 ⊗ₖ posDFTMatrix 3)ᴴ * L * (posDFTMatrix 2 ⊗ₖ posDFTMatrix 3))
        (1, 1) (1, 1) = 2 := by
    rw [hL, hdiag, diagonal_apply_eq]
    simp only [Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat]
    rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, hcos1]
    norm_num
  have hprod (z : ℂ) :
      (∏ p : Fin 2 × Fin 3,
        (z - ((5 : ℝ) + 2 * (1 : ℝ) * Real.cos (2 * Real.pi * (p.1 : ℝ) / ((2 : ℕ) : ℝ)) +
          2 * (1 : ℝ) * Real.cos (2 * Real.pi * (p.2 : ℝ) / ((3 : ℕ) : ℝ)) : ℂ))) =
      (z - 9) * (z - 6) * (z - 6) * (z - 5) * (z - 2) * (z - 2) := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero,
      zero_div, Real.cos_zero, mul_one]
    rw [show ((2 : Fin 3) : ℝ) = 2 by norm_num,
      show ((2 : ℕ) : ℝ) = 2 by norm_num, show ((3 : ℕ) : ℝ) = 3 by norm_num,
      show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, hcos1,
      show 2 * Real.pi * 2 / 3 = 2 * Real.pi * (2 : ℝ) / (3 : ℝ) by ring, cos_four_pi_div_three]
    norm_num
    ring
  have hdet : L.det = 6480 := by
    have hneg : L.det =
        (-1 : ℂ) ^ 6 * ((0 : ℂ) • (1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) - L).det := by
      rw [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      ring
    rw [hneg, hL, det_scalar_sub_lattice2DMatrix, hprod 0]
    norm_num
  have hshift :
      ((10 : ℂ) • (1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) - L).det = 5120 := by
    rw [hL, det_scalar_sub_lattice2DMatrix, hprod 10]
    norm_num
  exact ⟨hsymm, he00, he01, he10, he11, hdet, hshift⟩

end Witnesses

end Matrix
