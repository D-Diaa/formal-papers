/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Unreduced Jacobi Matrices, Rank-Nullity Bounds, and Staggered Bidiagonal Gram Spectra

This module develops finite-dimensional tridiagonal algebraic rules and unreduced Jacobi matrix
spectral theory over semirings, commutative rings, and fields, building on
`Matrix.tridiagonalMatrix` and `Matrix.IsTridiagonal`, together with parity-block reductions for
staggered bidiagonal Gram matrices:

1. **Algebraic API for `Matrix.tridiagonalMatrix`**:
   case-specific entry evaluation rules (`Matrix.tridiagonalMatrix_apply_diag`,
   `Matrix.tridiagonalMatrix_apply_superdiag`, `Matrix.tridiagonalMatrix_apply_subdiag`,
   `Matrix.tridiagonalMatrix_apply_of_two_le_dist`), addition, scalar multiplication, scalar shift
   `M - μ • 1`, entrywise zero-preserving map laws, and `Matrix.isTridiagonal_sub_smul_one`.
2. **Unreduced Jacobi matrices and rank-nullity bound (`Matrix.IsUnreducedJacobi`)**:
   typeclass `Matrix.IsUnreducedJacobi` extending `Matrix.IsTridiagonal` with unit superdiagonal
   and subdiagonal entries, constructors from `Matrix.tridiagonalMatrix` and nonzero off-diagonals
   over fields, and the Jacobi rank-nullity bound `Matrix.finrank_ker_sub_smul_one_le_one` proved
   via injectivity of coordinate-`0` evaluation along the superdiagonal.
3. **Diagonalizability vs. squarefree characteristic polynomials**:
   non-diagonalizability of unreduced Jacobi matrices at eigenvalues of root multiplicity `≥ 2`
   (`Matrix.not_isDiagonalizable_of_two_le_rootMultiplicity`), diagonalizability of arbitrary
   matrices whose characteristic polynomial is squarefree and splits
   (`Matrix.isDiagonalizable_of_squarefree_of_splits`), and the exact equivalence
   `M.IsDiagonalizable ↔ Squarefree M.charpoly` for unreduced Jacobi matrices over algebraically
   closed fields (`Matrix.isDiagonalizable_iff_squarefree_charpoly`).
4. **Staggered bidiagonal matrices and parity blocks**:
   `Matrix.staggeredBidiag`, `Matrix.staggeredEvenBlock`, and `Matrix.staggeredOddBlock`, explicit
   permutation similarity of `(staggeredBidiag (2 * M) u v)ᵀ * staggeredBidiag (2 * M) u v` to
   `Matrix.fromBlocks (staggeredEvenBlock M u v) 0 0 (staggeredOddBlock M u v)` via
   `Fin M ⊕ Fin M ≃ Fin (2 * M)`, reversal similarity of `staggeredOddBlock M u v` to
   `staggeredEvenBlock M v u` via `Fin.rev`, the resulting squarefree-charpoly diagonalizability
   characterization `Matrix.isDiagonalizable_staggeredBidiag_transpose_mul_iff`, and concrete
   `Fin 2`, `Fin 3`, and `Fin 4` witnesses over `ℚ` and `ℂ`.

## Main declarations

- `Matrix.tridiagonalMatrix_apply_diag`, `Matrix.tridiagonalMatrix_apply_superdiag`,
  `Matrix.tridiagonalMatrix_apply_subdiag`, `Matrix.tridiagonalMatrix_apply_of_two_le_dist`,
  `Matrix.tridiagonalMatrix_add`, `Matrix.tridiagonalMatrix_smul`,
  `Matrix.tridiagonalMatrix_sub_smul_one`, `Matrix.tridiagonalMatrix_map`,
  `Matrix.isTridiagonal_sub_smul_one`:
  algebraic and entrywise API for `Matrix.tridiagonalMatrix` and `Matrix.IsTridiagonal`.
- `Matrix.IsUnreducedJacobi`, `Matrix.isUnreducedJacobi_tridiagonalMatrix`,
  `Matrix.isUnreducedJacobi_of_ne_zero`, `Matrix.finrank_ker_sub_smul_one_le_one`:
  unreduced Jacobi class and eigenspace dimension bound.
- `Matrix.not_isDiagonalizable_of_two_le_rootMultiplicity`,
  `Matrix.isDiagonalizable_of_squarefree_of_splits`,
  `Matrix.isDiagonalizable_iff_squarefree_charpoly`:
  diagonalizability and squarefree characteristic polynomial theorems.
- `Matrix.staggeredBidiag`, `Matrix.staggeredEvenBlock`, `Matrix.staggeredOddBlock`,
  `Matrix.staggeredParityEquiv`, `Matrix.submatrix_staggeredBidiag_transpose_mul`,
  `Matrix.submatrix_staggeredOddBlock_rev`,
  `Matrix.isDiagonalizable_staggeredBidiag_transpose_mul_iff`:
  staggered bidiagonal matrices, parity-block reductions, and diagonalizability criterion.
-/

public section

open scoped BigOperators Polynomial

namespace Matrix

open PaperLib.Matrix (IsDiagonalizable isDiagonalizable_iff_exists_basis
  isDiagonalizable_submatrix_equiv_iff isDiagonalizable_fromBlocks_zero_iff)

/-! ### Algebraic API for `Matrix.tridiagonalMatrix` -/

section TridiagonalAPI

variable {R : Type*}

/-- Diagonal entry evaluation for `Matrix.tridiagonalMatrix`. -/
theorem tridiagonalMatrix_apply_diag [Zero R] (a b c : ℕ → R) {n : ℕ} (i : Fin n) :
    tridiagonalMatrix a b c n i i = b i := by
  simp [tridiagonalMatrix_apply]

/-- Superdiagonal entry evaluation for `Matrix.tridiagonalMatrix`. -/
theorem tridiagonalMatrix_apply_superdiag [Zero R] (a b c : ℕ → R) {n : ℕ} {i j : Fin n}
    (h : (i : ℕ) + 1 = j) : tridiagonalMatrix a b c n i j = c i := by
  have hij : (i : ℕ) ≠ j := by omega
  simp [tridiagonalMatrix_apply, hij, h]

/-- Subdiagonal entry evaluation for `Matrix.tridiagonalMatrix`. -/
theorem tridiagonalMatrix_apply_subdiag [Zero R] (a b c : ℕ → R) {n : ℕ} {i j : Fin n}
    (h : (j : ℕ) + 1 = i) : tridiagonalMatrix a b c n i j = a j := by
  rw [tridiagonalMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Off-band vanishing for `Matrix.tridiagonalMatrix`. -/
theorem tridiagonalMatrix_apply_of_two_le_dist [Zero R] (a b c : ℕ → R) {n : ℕ} {i j : Fin n}
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) : tridiagonalMatrix a b c n i j = 0 := by
  rw [tridiagonalMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

private lemma tridiagonalMatrix_ext_cases {n : ℕ} {P : Fin n → Fin n → Prop}
    (hdiag : ∀ i : Fin n, P i i) (hsup : ∀ i j : Fin n, (i : ℕ) + 1 = j → P i j)
    (hsub : ∀ i j : Fin n, (j : ℕ) + 1 = i → P i j)
    (hoff : ∀ i j : Fin n, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → P i j) (i j : Fin n) : P i j := by
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · by_cases h1 : (i : ℕ) + 1 = j
    · exact hsup i j h1
    · exact hoff i j (Or.inl (by omega))
  · obtain rfl : i = j := Fin.ext hij; exact hdiag i
  · by_cases h1 : (j : ℕ) + 1 = i
    · exact hsub i j h1
    · exact hoff i j (Or.inr (by omega))

/-- Entrywise addition of `Matrix.tridiagonalMatrix` adds their subdiagonal, diagonal, and
superdiagonal sequences. -/
theorem tridiagonalMatrix_add [AddZeroClass R] (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ → R) (n : ℕ) :
    tridiagonalMatrix a₁ b₁ c₁ n + tridiagonalMatrix a₂ b₂ c₂ n =
      tridiagonalMatrix (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) n := by
  ext i j
  rw [Matrix.add_apply]
  induction i, j using tridiagonalMatrix_ext_cases with
  | hdiag k =>
    rw [tridiagonalMatrix_apply_diag, tridiagonalMatrix_apply_diag, tridiagonalMatrix_apply_diag]
    rfl
  | hsup k l h =>
    rw [tridiagonalMatrix_apply_superdiag _ _ _ h, tridiagonalMatrix_apply_superdiag _ _ _ h,
      tridiagonalMatrix_apply_superdiag _ _ _ h]
    rfl
  | hsub k l h =>
    rw [tridiagonalMatrix_apply_subdiag _ _ _ h, tridiagonalMatrix_apply_subdiag _ _ _ h,
      tridiagonalMatrix_apply_subdiag _ _ _ h]
    rfl
  | hoff k l h =>
    rw [tridiagonalMatrix_apply_of_two_le_dist _ _ _ h,
      tridiagonalMatrix_apply_of_two_le_dist _ _ _ h,
      tridiagonalMatrix_apply_of_two_le_dist _ _ _ h, add_zero]

/-- Scalar multiplication scales the subdiagonal, diagonal, and superdiagonal sequences of
`Matrix.tridiagonalMatrix`. -/
theorem tridiagonalMatrix_smul {S : Type*} [Zero R] [SMulZeroClass S R]
    (s : S) (a b c : ℕ → R) (n : ℕ) :
    s • tridiagonalMatrix a b c n = tridiagonalMatrix (s • a) (s • b) (s • c) n := by
  ext i j
  rw [Matrix.smul_apply]
  induction i, j using tridiagonalMatrix_ext_cases with
  | hdiag k =>
    rw [tridiagonalMatrix_apply_diag, tridiagonalMatrix_apply_diag]
    rfl
  | hsup k l h =>
    rw [tridiagonalMatrix_apply_superdiag _ _ _ h, tridiagonalMatrix_apply_superdiag _ _ _ h]
    rfl
  | hsub k l h =>
    rw [tridiagonalMatrix_apply_subdiag _ _ _ h, tridiagonalMatrix_apply_subdiag _ _ _ h]
    rfl
  | hoff k l h =>
    rw [tridiagonalMatrix_apply_of_two_le_dist _ _ _ h,
      tridiagonalMatrix_apply_of_two_le_dist _ _ _ h, smul_zero]

/-- Subtracting `μ • 1` from `Matrix.tridiagonalMatrix a b c n` shifts the diagonal sequence `b`
by `- μ`. -/
theorem tridiagonalMatrix_sub_smul_one [Ring R] (a b c : ℕ → R) (n : ℕ) (μ : R) :
    tridiagonalMatrix a b c n - μ • (1 : Matrix (Fin n) (Fin n) R) =
      tridiagonalMatrix a (fun k ↦ b k - μ) c n := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply]
  induction i, j using tridiagonalMatrix_ext_cases with
  | hdiag k =>
    rw [tridiagonalMatrix_apply_diag, tridiagonalMatrix_apply_diag, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  | hsup k l h =>
    have hne : k ≠ l := Fin.ne_of_val_ne (by omega)
    rw [tridiagonalMatrix_apply_superdiag _ _ _ h, tridiagonalMatrix_apply_superdiag _ _ _ h,
      Matrix.one_apply_ne hne, smul_zero, sub_zero]
  | hsub k l h =>
    have hne : k ≠ l := Fin.ne_of_val_ne (by omega)
    rw [tridiagonalMatrix_apply_subdiag _ _ _ h, tridiagonalMatrix_apply_subdiag _ _ _ h,
      Matrix.one_apply_ne hne, smul_zero, sub_zero]
  | hoff k l h =>
    have hne : k ≠ l := Fin.ne_of_val_ne (by omega)
    rw [tridiagonalMatrix_apply_of_two_le_dist _ _ _ h,
      tridiagonalMatrix_apply_of_two_le_dist _ _ _ h, Matrix.one_apply_ne hne, smul_zero, sub_zero]

/-- Mapping a zero-preserving function `f` entrywise across `Matrix.tridiagonalMatrix a b c n`
yields `Matrix.tridiagonalMatrix (f ∘ a) (f ∘ b) (f ∘ c) n`. -/
theorem tridiagonalMatrix_map {S : Type*} [Zero R] [Zero S] {f : R → S} (hf : f 0 = 0)
    (a b c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a b c n).map f = tridiagonalMatrix (f ∘ a) (f ∘ b) (f ∘ c) n := by
  ext i j
  rw [Matrix.map_apply]
  induction i, j using tridiagonalMatrix_ext_cases with
  | hdiag k =>
    rw [tridiagonalMatrix_apply_diag, tridiagonalMatrix_apply_diag]
    rfl
  | hsup k l h =>
    rw [tridiagonalMatrix_apply_superdiag _ _ _ h, tridiagonalMatrix_apply_superdiag _ _ _ h]
    rfl
  | hsub k l h =>
    rw [tridiagonalMatrix_apply_subdiag _ _ _ h, tridiagonalMatrix_apply_subdiag _ _ _ h]
    rfl
  | hoff k l h =>
    rw [tridiagonalMatrix_apply_of_two_le_dist _ _ _ h,
      tridiagonalMatrix_apply_of_two_le_dist _ _ _ h, hf]

/-- Subtracting a scalar multiple of the identity preserves tridiagonality. -/
theorem isTridiagonal_sub_smul_one {n : ℕ} [Ring R] {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsTridiagonal) (μ : R) :
    (M - μ • (1 : Matrix (Fin n) (Fin n) R)).IsTridiagonal := by
  intro i j hij
  have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
  simp [hM i j hij, hne]

end TridiagonalAPI

/-! ### Unreduced Jacobi matrices and rank-nullity bound -/

section UnreducedJacobi

variable {R K : Type*}

/-- An `n × n` matrix `M` over a semiring `R` is an unreduced Jacobi matrix if it is tridiagonal
and every superdiagonal entry `M i (i + 1)` and subdiagonal entry `M (i + 1) i` (`i + 1 < n`) is
a unit in `R`. -/
class IsUnreducedJacobi {n : ℕ} [Semiring R] (M : Matrix (Fin n) (Fin n) R) : Prop where
  tridiagonal : M.IsTridiagonal
  isUnit_super_sub :
    ∀ i : ℕ, (h : i + 1 < n) →
      IsUnit (M ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩) ∧
        IsUnit (M ⟨i + 1, h⟩ ⟨i, Nat.lt_of_succ_lt h⟩)

/-- Every unreduced Jacobi matrix is tridiagonal. -/
theorem IsUnreducedJacobi.isTridiagonal {n : ℕ} [Semiring R] (M : Matrix (Fin n) (Fin n) R)
    [hM : IsUnreducedJacobi M] : M.IsTridiagonal :=
  hM.tridiagonal

/-- Every superdiagonal entry of an unreduced Jacobi matrix is a unit. -/
theorem IsUnreducedJacobi.isUnit_superdiag {n : ℕ} [Semiring R] (M : Matrix (Fin n) (Fin n) R)
    [hM : IsUnreducedJacobi M] {i : ℕ} (h : i + 1 < n) :
    IsUnit (M ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩) :=
  (hM.isUnit_super_sub i h).1

/-- Every subdiagonal entry of an unreduced Jacobi matrix is a unit. -/
theorem IsUnreducedJacobi.isUnit_subdiag {n : ℕ} [Semiring R] (M : Matrix (Fin n) (Fin n) R)
    [hM : IsUnreducedJacobi M] {i : ℕ} (h : i + 1 < n) :
    IsUnit (M ⟨i + 1, h⟩ ⟨i, Nat.lt_of_succ_lt h⟩) :=
  (hM.isUnit_super_sub i h).2

/-- `Matrix.tridiagonalMatrix a b c n` is an unreduced Jacobi matrix whenever `a i` (subdiagonal)
and `c i` (superdiagonal) are units for all `i + 1 < n`. -/
theorem isUnreducedJacobi_tridiagonalMatrix {n : ℕ} [Semiring R] {a b c : ℕ → R}
    (ha : ∀ i : ℕ, i + 1 < n → IsUnit (a i)) (hc : ∀ i : ℕ, i + 1 < n → IsUnit (c i)) :
    IsUnreducedJacobi (tridiagonalMatrix a b c n) where
  tridiagonal := isTridiagonal_tridiagonalMatrix a b c n
  isUnit_super_sub i h :=
    ⟨by rw [tridiagonalMatrix_apply_superdiag a b c rfl]; exact hc i h,
     by rw [tridiagonalMatrix_apply_subdiag a b c rfl]; exact ha i h⟩

/-- Over a field `K`, a tridiagonal matrix with nonzero superdiagonal and subdiagonal entries is an
unreduced Jacobi matrix. -/
theorem isUnreducedJacobi_of_ne_zero {n : ℕ} [Field K] {M : Matrix (Fin n) (Fin n) K}
    (htri : M.IsTridiagonal)
    (hsup : ∀ i : ℕ, (h : i + 1 < n) → M ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ ≠ 0)
    (hsub : ∀ i : ℕ, (h : i + 1 < n) → M ⟨i + 1, h⟩ ⟨i, Nat.lt_of_succ_lt h⟩ ≠ 0) :
    IsUnreducedJacobi M where
  tridiagonal := htri
  isUnit_super_sub i h := ⟨(hsup i h).isUnit, (hsub i h).isUnit⟩

/-- Subtracting a scalar multiple of the identity from an unreduced Jacobi matrix yields an
unreduced Jacobi matrix. -/
theorem IsUnreducedJacobi.sub_smul_one {n : ℕ} [Ring R] (M : Matrix (Fin n) (Fin n) R)
    [hM : IsUnreducedJacobi M] (μ : R) :
    IsUnreducedJacobi (M - μ • (1 : Matrix (Fin n) (Fin n) R)) where
  tridiagonal := isTridiagonal_sub_smul_one hM.tridiagonal μ
  isUnit_super_sub i h := by
    have hne1 : (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) ≠ ⟨i + 1, h⟩ :=
      Fin.ne_of_val_ne (by simp)
    have hne2 : (⟨i + 1, h⟩ : Fin n) ≠ ⟨i, Nat.lt_of_succ_lt h⟩ := hne1.symm
    simpa [hne1, hne2] using hM.isUnit_super_sub i h

private lemma eq_zero_of_mulVec_eq_zero_of_zero_apply {n : ℕ} [Field K]
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) [IsUnreducedJacobi N]
    {v : Fin (n + 1) → K} (hv : N *ᵥ v = 0) (hv0 : v ⟨0, Nat.zero_lt_succ n⟩ = 0) :
    v = 0 := by
  have hcoord : ∀ k : ℕ, (hk : k < n + 1) → v ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases k with _ | r
      · exact hv0
      · have hr : r < n + 1 := Nat.lt_of_succ_lt hk
        have hrow : (N *ᵥ v) ⟨r, hr⟩ = 0 := congrFun hv ⟨r, hr⟩
        rw [mulVec, dotProduct] at hrow
        have hsum : (∑ j : Fin (n + 1), N ⟨r, hr⟩ j * v j) =
            N ⟨r, hr⟩ ⟨r + 1, hk⟩ * v ⟨r + 1, hk⟩ := by
          refine Finset.sum_eq_single (⟨r + 1, hk⟩ : Fin (n + 1))
            (fun j _ hj ↦ ?_) (fun hmem ↦ ?_)
          · rcases lt_trichotomy j.1 (r + 1) with hjlt | hjeq | hjgt
            · have hvj : v j = 0 := ih j.1 hjlt j.2
              rw [hvj, mul_zero]
            · exact absurd (Fin.ext hjeq) hj
            · have hNj : N ⟨r, hr⟩ j = 0 :=
                IsUnreducedJacobi.isTridiagonal N ⟨r, hr⟩ j (Or.inl hjgt)
              rw [hNj, zero_mul]
          · exact absurd (Finset.mem_univ _) hmem
        rw [hsum] at hrow
        have hunit : N ⟨r, hr⟩ ⟨r + 1, hk⟩ ≠ 0 :=
          (IsUnreducedJacobi.isUnit_superdiag N hk).ne_zero
        exact (mul_eq_zero.mp hrow).resolve_left hunit
  ext ⟨k, hk⟩
  exact hcoord k hk

/-- **Jacobi rank-nullity bound**: for any unreduced Jacobi matrix `M : Matrix (Fin n) (Fin n) K`
over a field `K` and any scalar `μ : K`, the `μ`-eigenspace `ker (M - μ • 1)` has dimension at
most `1`. -/
theorem finrank_ker_sub_smul_one_le_one {n : ℕ} [Field K] (M : Matrix (Fin n) (Fin n) K)
    [hM : IsUnreducedJacobi M] (μ : K) :
    Module.finrank K (LinearMap.ker (M - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVecLin) ≤ 1 := by
  rcases n with _ | m
  · have hsub : Subsingleton (LinearMap.ker
        (M - μ • (1 : Matrix (Fin 0) (Fin 0) K)).mulVecLin) :=
      ⟨fun x y ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact zero_le_one
  · let N : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      M - μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    have hN : IsUnreducedJacobi N := IsUnreducedJacobi.sub_smul_one M μ
    let eval0 : LinearMap.ker N.mulVecLin →ₗ[K] K :=
      { toFun := fun v ↦ v.1 ⟨0, Nat.zero_lt_succ m⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective eval0 := by
      rw [injective_iff_map_eq_zero]
      intro v hv0
      have hv : N *ᵥ v.1 = 0 := LinearMap.mem_ker.mp v.2
      exact Subtype.ext (eq_zero_of_mulVec_eq_zero_of_zero_apply N hv hv0)
    calc
      Module.finrank K (LinearMap.ker N.mulVecLin) ≤ Module.finrank K K :=
        LinearMap.finrank_le_finrank_of_injective hinj
      _ = 1 := Module.finrank_self K

end UnreducedJacobi

/-! ### Diagonalizability vs. squarefree characteristic polynomials -/

section CharpolyDiagonalizable

variable {K : Type*}

/-- Over a field `K`, an unreduced Jacobi matrix `M : Matrix (Fin n) (Fin n) K` cannot be
diagonalizable if some scalar `μ : K` is a root of `M.charpoly` of multiplicity at least `2`. -/
theorem not_isDiagonalizable_of_two_le_rootMultiplicity {n : ℕ} [Field K]
    (M : Matrix (Fin n) (Fin n) K) [IsUnreducedJacobi M] {μ : K}
    (hmult : 2 ≤ M.charpoly.rootMultiplicity μ) :
    ¬IsDiagonalizable M := by
  intro hdiag
  let f : Module.End K (Fin n → K) := M.mulVecLin
  have hss : f.IsSemisimple := hdiag.isSemisimple
  have hmax : f.maxGenEigenspace μ = f.eigenspace μ :=
    hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  have hker : f.eigenspace μ =
      LinearMap.ker (M - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVecLin := by
    ext v
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
    simp [f, sub_eq_zero]
  have hle : Module.finrank K (f.maxGenEigenspace μ) ≤ 1 := by
    rw [hmax, hker]
    exact finrank_ker_sub_smul_one_le_one M μ
  have heq : Module.finrank K (f.maxGenEigenspace μ) = M.charpoly.rootMultiplicity μ := by
    rw [LinearMap.finrank_maxGenEigenspace_eq]
    exact congrArg (fun p ↦ p.rootMultiplicity μ) (Matrix.charpoly_mulVecLin M)
  omega

private lemma nodup_roots_of_rootMultiplicity_le_one {K : Type*} [Field K] (p : K[X])
    (h : ∀ μ : K, p.rootMultiplicity μ ≤ 1) : p.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro μ
  rw [Polynomial.count_roots]
  exact h μ

/-- Over any field `K`, if the characteristic polynomial of `M : Matrix (Fin n) (Fin n) K` is
squarefree and splits over `K`, then `M` is diagonalizable. -/
theorem isDiagonalizable_of_squarefree_of_splits {n : ℕ} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hsq : Squarefree M.charpoly) (hsplit : M.charpoly.Splits) :
    IsDiagonalizable M := by
  classical
  let f : Module.End K (Fin n → K) := M.mulVecLin
  let s : Finset K := M.charpoly.roots.toFinset
  have hnodup : M.charpoly.roots.Nodup := by
    refine nodup_roots_of_rootMultiplicity_le_one M.charpoly fun μ ↦ ?_
    by_contra hlt
    have h2 : 2 ≤ M.charpoly.rootMultiplicity μ := by omega
    have hdvd : (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C μ) ∣ M.charpoly :=
      dvd_trans ⟨(Polynomial.X - Polynomial.C μ) ^ (M.charpoly.rootMultiplicity μ - 2), by
        rw [← sq, ← pow_add, Nat.add_sub_of_le h2]⟩ (Polynomial.pow_rootMultiplicity_dvd _ _)
    exact Polynomial.not_isUnit_X_sub_C μ (hsq _ hdvd)
  have hcard : Fintype.card s = Module.finrank K (Fin n → K) := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Module.finrank_fin_fun]
  have heig : ∀ μ : s, ∃ v : Fin n → K, f.HasEigenvector μ.1 v := by
    intro μ
    have hroot : M.charpoly.IsRoot μ.1 :=
      (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp μ.2)
    have hval : f.HasEigenvalue μ.1 := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
      simpa [f, Matrix.charpoly_mulVecLin] using hroot
    exact hval.exists_hasEigenvector
  choose v hv using heig
  have hli : LinearIndependent K v :=
    f.eigenvectors_linearIndependent' (fun μ : s ↦ μ.1) Subtype.coe_injective v hv
  let b₀ : Module.Basis s K (Fin n → K) := basisOfLinearIndependentOfCardEqFinrank' v hli hcard
  let e : Fin n ≃ s := (Fintype.equivOfCardEq (by simpa using hcard)).symm
  let b : Module.Basis (Fin n) K (Fin n → K) := b₀.reindex e.symm
  refine (isDiagonalizable_iff_exists_basis M).mpr ⟨b, fun i ↦ (e i).1, fun i ↦ ?_⟩
  have hbi : b i = v (e i) := by simp [b, b₀, Module.Basis.reindex_apply]
  rw [hbi]
  exact (hv (e i)).apply_eq_smul

/-- Over an algebraically closed field `K`, an unreduced Jacobi matrix
`M : Matrix (Fin n) (Fin n) K` is diagonalizable if and only if its characteristic polynomial
`M.charpoly` is squarefree. -/
theorem isDiagonalizable_iff_squarefree_charpoly {n : ℕ} [Field K] [IsAlgClosed K]
    (M : Matrix (Fin n) (Fin n) K) [IsUnreducedJacobi M] :
    IsDiagonalizable M ↔ Squarefree M.charpoly := by
  classical
  refine ⟨fun hdiag ↦ ?_, fun hsq ↦
    isDiagonalizable_of_squarefree_of_splits M hsq (IsAlgClosed.splits M.charpoly)⟩
  have hnodup : M.charpoly.roots.Nodup := by
    refine nodup_roots_of_rootMultiplicity_le_one M.charpoly fun μ ↦ ?_
    by_contra hlt
    have h2 : 2 ≤ M.charpoly.rootMultiplicity μ := by omega
    exact not_isDiagonalizable_of_two_le_rootMultiplicity M h2 hdiag
  exact ((Polynomial.nodup_roots_iff_of_splits M.charpoly_monic.ne_zero
    (IsAlgClosed.splits M.charpoly)).mp hnodup).squarefree

end CharpolyDiagonalizable

/-! ### Staggered bidiagonal matrices and parity blocks -/

section StaggeredBidiag

variable {R K : Type*}

/-- The `n × n` staggered bidiagonal matrix with zero diagonal, superdiagonal `u`, and subdiagonal
`v`. -/
def staggeredBidiag (n : ℕ) [Zero R] (u v : R) : Matrix (Fin n) (Fin n) R :=
  tridiagonalMatrix (fun _ ↦ v) (fun _ ↦ 0) (fun _ ↦ u) n

/-- Definitional unfolding of `Matrix.staggeredBidiag`. -/
theorem staggeredBidiag_def (n : ℕ) [Zero R] (u v : R) :
    staggeredBidiag n u v = tridiagonalMatrix (fun _ ↦ v) (fun _ ↦ 0) (fun _ ↦ u) n := by
  rfl

@[simp, grind =]
theorem staggeredBidiag_apply_diag (n : ℕ) [Zero R] (u v : R) (i : Fin n) :
    staggeredBidiag n u v i i = 0 := by
  rw [staggeredBidiag_def, tridiagonalMatrix_apply_diag]

@[simp, grind =]
theorem staggeredBidiag_apply_superdiag (n : ℕ) [Zero R] (u v : R) {i j : Fin n}
    (h : (i : ℕ) + 1 = j) : staggeredBidiag n u v i j = u := by
  rw [staggeredBidiag_def, tridiagonalMatrix_apply_superdiag _ _ _ h]

@[simp, grind =]
theorem staggeredBidiag_apply_subdiag (n : ℕ) [Zero R] (u v : R) {i j : Fin n}
    (h : (j : ℕ) + 1 = i) : staggeredBidiag n u v i j = v := by
  rw [staggeredBidiag_def, tridiagonalMatrix_apply_subdiag _ _ _ h]

@[simp, grind =]
theorem staggeredBidiag_apply_of_two_le_dist (n : ℕ) [Zero R] (u v : R) {i j : Fin n}
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) : staggeredBidiag n u v i j = 0 := by
  rw [staggeredBidiag_def, tridiagonalMatrix_apply_of_two_le_dist _ _ _ h]

/-- The `M × M` even-site tridiagonal block arising from `(staggeredBidiag (2 * M) u v)ᵀ *
staggeredBidiag (2 * M) u v`, with diagonal `if k = 0 then v ^ 2 else u ^ 2 + v ^ 2` and
off-diagonals `u * v`. -/
def staggeredEvenBlock (M : ℕ) [Semiring R] (u v : R) : Matrix (Fin M) (Fin M) R :=
  tridiagonalMatrix (fun _ ↦ u * v) (fun k ↦ if k = 0 then v ^ 2 else u ^ 2 + v ^ 2)
    (fun _ ↦ u * v) M

/-- Definitional unfolding of `Matrix.staggeredEvenBlock`. -/
theorem staggeredEvenBlock_def (M : ℕ) [Semiring R] (u v : R) :
    staggeredEvenBlock M u v =
      tridiagonalMatrix (fun _ ↦ u * v) (fun k ↦ if k = 0 then v ^ 2 else u ^ 2 + v ^ 2)
        (fun _ ↦ u * v) M := by
  rfl

@[simp, grind =]
theorem staggeredEvenBlock_apply_diag (M : ℕ) [Semiring R] (u v : R) (i : Fin M) :
    staggeredEvenBlock M u v i i = if (i : ℕ) = 0 then v ^ 2 else u ^ 2 + v ^ 2 := by
  rw [staggeredEvenBlock_def, tridiagonalMatrix_apply_diag]

@[simp, grind =]
theorem staggeredEvenBlock_apply_superdiag (M : ℕ) [Semiring R] (u v : R) {i j : Fin M}
    (h : (i : ℕ) + 1 = j) : staggeredEvenBlock M u v i j = u * v := by
  rw [staggeredEvenBlock_def, tridiagonalMatrix_apply_superdiag _ _ _ h]

@[simp, grind =]
theorem staggeredEvenBlock_apply_subdiag (M : ℕ) [Semiring R] (u v : R) {i j : Fin M}
    (h : (j : ℕ) + 1 = i) : staggeredEvenBlock M u v i j = u * v := by
  rw [staggeredEvenBlock_def, tridiagonalMatrix_apply_subdiag _ _ _ h]

@[simp, grind =]
theorem staggeredEvenBlock_apply_of_two_le_dist (M : ℕ) [Semiring R] (u v : R) {i j : Fin M}
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) : staggeredEvenBlock M u v i j = 0 := by
  rw [staggeredEvenBlock_def, tridiagonalMatrix_apply_of_two_le_dist _ _ _ h]

/-- The `M × M` odd-site tridiagonal block arising from `(staggeredBidiag (2 * M) u v)ᵀ *
staggeredBidiag (2 * M) u v`, with diagonal `if k + 1 = M then u ^ 2 else u ^ 2 + v ^ 2` and
off-diagonals `u * v`. -/
def staggeredOddBlock (M : ℕ) [Semiring R] (u v : R) : Matrix (Fin M) (Fin M) R :=
  tridiagonalMatrix (fun _ ↦ u * v) (fun k ↦ if k + 1 = M then u ^ 2 else u ^ 2 + v ^ 2)
    (fun _ ↦ u * v) M

/-- Definitional unfolding of `Matrix.staggeredOddBlock`. -/
theorem staggeredOddBlock_def (M : ℕ) [Semiring R] (u v : R) :
    staggeredOddBlock M u v =
      tridiagonalMatrix (fun _ ↦ u * v) (fun k ↦ if k + 1 = M then u ^ 2 else u ^ 2 + v ^ 2)
        (fun _ ↦ u * v) M := by
  rfl

@[simp, grind =]
theorem staggeredOddBlock_apply_diag (M : ℕ) [Semiring R] (u v : R) (i : Fin M) :
    staggeredOddBlock M u v i i = if (i : ℕ) + 1 = M then u ^ 2 else u ^ 2 + v ^ 2 := by
  rw [staggeredOddBlock_def, tridiagonalMatrix_apply_diag]

@[simp, grind =]
theorem staggeredOddBlock_apply_superdiag (M : ℕ) [Semiring R] (u v : R) {i j : Fin M}
    (h : (i : ℕ) + 1 = j) : staggeredOddBlock M u v i j = u * v := by
  rw [staggeredOddBlock_def, tridiagonalMatrix_apply_superdiag _ _ _ h]

@[simp, grind =]
theorem staggeredOddBlock_apply_subdiag (M : ℕ) [Semiring R] (u v : R) {i j : Fin M}
    (h : (j : ℕ) + 1 = i) : staggeredOddBlock M u v i j = u * v := by
  rw [staggeredOddBlock_def, tridiagonalMatrix_apply_subdiag _ _ _ h]

@[simp, grind =]
theorem staggeredOddBlock_apply_of_two_le_dist (M : ℕ) [Semiring R] (u v : R) {i j : Fin M}
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) : staggeredOddBlock M u v i j = 0 := by
  rw [staggeredOddBlock_def, tridiagonalMatrix_apply_of_two_le_dist _ _ _ h]

/-- Over a field `K`, `Matrix.staggeredEvenBlock M u v` is an unreduced Jacobi matrix whenever
`u ≠ 0` and `v ≠ 0`. -/
theorem isUnreducedJacobi_staggeredEvenBlock (M : ℕ) [Field K] {u v : K} (hu : u ≠ 0)
    (hv : v ≠ 0) : IsUnreducedJacobi (staggeredEvenBlock M u v) := by
  rw [staggeredEvenBlock_def]
  exact isUnreducedJacobi_tridiagonalMatrix (fun _ _ ↦ (mul_ne_zero hu hv).isUnit)
    (fun _ _ ↦ (mul_ne_zero hu hv).isUnit)

/-- Over a field `K`, `Matrix.staggeredOddBlock M u v` is an unreduced Jacobi matrix whenever
`u ≠ 0` and `v ≠ 0`. -/
theorem isUnreducedJacobi_staggeredOddBlock (M : ℕ) [Field K] {u v : K} (hu : u ≠ 0)
    (hv : v ≠ 0) : IsUnreducedJacobi (staggeredOddBlock M u v) := by
  rw [staggeredOddBlock_def]
  exact isUnreducedJacobi_tridiagonalMatrix (fun _ _ ↦ (mul_ne_zero hu hv).isUnit)
    (fun _ _ ↦ (mul_ne_zero hu hv).isUnit)

/-- Explicit parity bijection `Fin M ⊕ Fin M ≃ Fin (2 * M)` mapping `Sum.inl k ↦ 2 * k` and
`Sum.inr k ↦ 2 * k + 1`. -/
def staggeredParityEquiv (M : ℕ) : Fin M ⊕ Fin M ≃ Fin (2 * M) where
  toFun
    | Sum.inl k => ⟨2 * k.1, by omega⟩
    | Sum.inr k => ⟨2 * k.1 + 1, by omega⟩
  invFun i :=
    if i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩ else Sum.inr ⟨i.1 / 2, by omega⟩
  left_inv x := by
    rcases x with k | k
    · simp only [Nat.mul_mod_right, ↓reduceIte, Sum.inl.injEq, Fin.ext_iff]; omega
    · simp only [Nat.mul_add_mod, Nat.mod_succ, one_ne_zero, ↓reduceIte, Sum.inr.injEq,
        Fin.ext_iff]; omega
  right_inv i := by
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceIte, Fin.ext_iff]; omega
    · simp only [h, ↓reduceIte, Fin.ext_iff]; omega

@[simp]
theorem staggeredParityEquiv_inl (M : ℕ) (k : Fin M) :
    (staggeredParityEquiv M (Sum.inl k) : ℕ) = 2 * k.1 := by simp [staggeredParityEquiv]

@[simp]
theorem staggeredParityEquiv_inr (M : ℕ) (k : Fin M) :
    (staggeredParityEquiv M (Sum.inr k) : ℕ) = 2 * k.1 + 1 := by simp [staggeredParityEquiv]

private lemma staggeredBidiag_eq_zero_of_ne {n : ℕ} [Zero R] (u v : R) (r c : ℕ)
    (hr : r < n) (hc : c < n) (h1 : r + 1 ≠ c) (h2 : c + 1 ≠ r) :
    staggeredBidiag n u v ⟨r, hr⟩ ⟨c, hc⟩ = 0 := by
  rcases lt_trichotomy r c with hlt | heq | hgt
  · exact staggeredBidiag_apply_of_two_le_dist n u v (Or.inl (by simp; omega))
  · subst heq; exact staggeredBidiag_apply_diag n u v ⟨r, hr⟩
  · exact staggeredBidiag_apply_of_two_le_dist n u v (Or.inr (by simp; omega))

private lemma sum_eq_add_of_ne {α A : Type*} [Fintype α] [AddCommMonoid A]
    (f : α → A) (a b : α) (hab : a ≠ b) (hzero : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x, f x = f a + f b := by
  classical
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, f x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    exact hzero x hx.2.1 hx.1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    hrest, add_zero]

private lemma staggeredBidiag_mul_parity_lt (M : ℕ) [CommRing R] (u v : R) (p : ℕ) (hp : p ≤ 1)
    {i j : Fin M} (hlt : i.1 < j.1) :
    (∑ r : Fin (2 * M),
        staggeredBidiag (2 * M) u v r ⟨2 * i.1 + p, by omega⟩ *
          staggeredBidiag (2 * M) u v r ⟨2 * j.1 + p, by omega⟩) =
      if i.1 + 1 = j.1 then u * v else 0 := by
  by_cases h1 : i.1 + 1 = j.1
  · split_ifs
    rw [Finset.sum_eq_single (⟨2 * i.1 + p + 1, by omega⟩ : Fin (2 * M))]
    · rw [staggeredBidiag_apply_subdiag _ _ _ (by simp),
        staggeredBidiag_apply_superdiag _ _ _ (by simp; omega), mul_comm]
    · intro r _ hr
      rcases r with ⟨rval, hrlt⟩
      have hrval : rval ≠ 2 * i.1 + p + 1 := fun h' ↦ hr (Fin.ext h')
      by_cases h' : rval + 1 = 2 * i.1 + p
      · rw [staggeredBidiag_eq_zero_of_ne u v rval (2 * j.1 + p) hrlt (by omega)
          (by omega) (by omega), mul_zero]
      · rw [staggeredBidiag_eq_zero_of_ne u v rval (2 * i.1 + p) hrlt (by omega)
          (by omega) (by omega), zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · split_ifs
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases r with ⟨rval, hrlt⟩
    by_cases h' : rval + 1 = 2 * i.1 + p ∨ (2 * i.1 + p) + 1 = rval
    · rw [staggeredBidiag_eq_zero_of_ne u v rval (2 * j.1 + p) hrlt (by omega)
        (by omega) (by omega), mul_zero]
    · rw [staggeredBidiag_eq_zero_of_ne u v rval (2 * i.1 + p) hrlt (by omega)
        (by omega) (by omega), zero_mul]

private lemma staggeredBidiag_mul_parity_ne (M : ℕ) [CommRing R] (u v : R) (p : ℕ) (hp : p ≤ 1)
    (d : ℕ → R) {i j : Fin M} (hij : i ≠ j) :
    (∑ r : Fin (2 * M),
        staggeredBidiag (2 * M) u v r ⟨2 * i.1 + p, by omega⟩ *
          staggeredBidiag (2 * M) u v r ⟨2 * j.1 + p, by omega⟩) =
      tridiagonalMatrix (fun _ ↦ u * v) d (fun _ ↦ u * v) M i j := by
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · rw [staggeredBidiag_mul_parity_lt M u v p hp hlt]
    by_cases h1 : i.1 + 1 = j.1
    · rw [tridiagonalMatrix_apply_superdiag _ _ _ h1]; split_ifs; rfl
    · rw [tridiagonalMatrix_apply_of_two_le_dist _ _ _ (Or.inl (by omega))]; split_ifs; rfl
  · exact absurd (Fin.ext heq) hij
  · have hcomm : (∑ r : Fin (2 * M),
        staggeredBidiag (2 * M) u v r ⟨2 * i.1 + p, by omega⟩ *
          staggeredBidiag (2 * M) u v r ⟨2 * j.1 + p, by omega⟩) =
        ∑ r : Fin (2 * M),
          staggeredBidiag (2 * M) u v r ⟨2 * j.1 + p, by omega⟩ *
            staggeredBidiag (2 * M) u v r ⟨2 * i.1 + p, by omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, staggeredBidiag_mul_parity_lt M u v p hp hgt]
    by_cases h1 : j.1 + 1 = i.1
    · rw [tridiagonalMatrix_apply_subdiag _ _ _ h1]; split_ifs; rfl
    · rw [tridiagonalMatrix_apply_of_two_le_dist _ _ _ (Or.inr (by omega))]; split_ifs; rfl

private lemma staggeredBidiag_mul_even_even (M : ℕ) [CommRing R] (u v : R) (i j : Fin M) :
    ((staggeredBidiag (2 * M) u v)ᵀ * staggeredBidiag (2 * M) u v)
        (staggeredParityEquiv M (Sum.inl i)) (staggeredParityEquiv M (Sum.inl j)) =
      staggeredEvenBlock M u v i j := by
  rw [Matrix.mul_apply]
  have hsum_eq : (∑ r : Fin (2 * M),
      (staggeredBidiag (2 * M) u v)ᵀ (staggeredParityEquiv M (Sum.inl i)) r *
        staggeredBidiag (2 * M) u v r (staggeredParityEquiv M (Sum.inl j))) =
      ∑ r : Fin (2 * M),
        staggeredBidiag (2 * M) u v r ⟨2 * i.1 + 0, by omega⟩ *
          staggeredBidiag (2 * M) u v r ⟨2 * j.1 + 0, by omega⟩ := rfl
  rw [hsum_eq]
  rcases eq_or_ne i j with rfl | hij
  · rw [staggeredEvenBlock_apply_diag]
    split_ifs with hk0
    · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 * M))]
      · rw [staggeredBidiag_apply_subdiag _ _ _ (by simp; omega), ← sq]
      · intro r _ hr
        rcases r with ⟨rval, hrlt⟩
        have hrval : rval ≠ 1 := fun h ↦ hr (Fin.ext h)
        rw [staggeredBidiag_eq_zero_of_ne u v rval (2 * i.1 + 0) hrlt (by omega)
          (by omega) (by omega), zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · let rM : Fin (2 * M) := ⟨2 * i.1 - 1, by omega⟩
      let rP : Fin (2 * M) := ⟨2 * i.1 + 1, by omega⟩
      rw [sum_eq_add_of_ne _ rM rP (Fin.ne_of_val_ne (by simp [rM, rP]))
        (fun r hrM hrP ↦ by
          rcases r with ⟨rval, hrlt⟩
          have hr1 : rval ≠ 2 * i.1 - 1 := fun h ↦ hrM (Fin.ext h)
          have hr2 : rval ≠ 2 * i.1 + 1 := fun h ↦ hrP (Fin.ext h)
          rw [staggeredBidiag_eq_zero_of_ne u v rval (2 * i.1 + 0) hrlt (by omega)
            (by omega) (by omega), zero_mul]),
        staggeredBidiag_apply_superdiag _ _ _ (by simp [rM]; omega),
        staggeredBidiag_apply_subdiag _ _ _ (by simp [rP]), ← sq, ← sq]
  · exact staggeredBidiag_mul_parity_ne M u v 0 (by omega) _ hij

private lemma staggeredBidiag_mul_odd_odd (M : ℕ) [CommRing R] (u v : R) (i j : Fin M) :
    ((staggeredBidiag (2 * M) u v)ᵀ * staggeredBidiag (2 * M) u v)
        (staggeredParityEquiv M (Sum.inr i)) (staggeredParityEquiv M (Sum.inr j)) =
      staggeredOddBlock M u v i j := by
  rw [Matrix.mul_apply]
  have hsum_eq : (∑ r : Fin (2 * M),
      (staggeredBidiag (2 * M) u v)ᵀ (staggeredParityEquiv M (Sum.inr i)) r *
        staggeredBidiag (2 * M) u v r (staggeredParityEquiv M (Sum.inr j))) =
      ∑ r : Fin (2 * M),
        staggeredBidiag (2 * M) u v r ⟨2 * i.1 + 1, by omega⟩ *
          staggeredBidiag (2 * M) u v r ⟨2 * j.1 + 1, by omega⟩ := rfl
  rw [hsum_eq]
  rcases eq_or_ne i j with rfl | hij
  · rw [staggeredOddBlock_apply_diag]
    split_ifs with hkM
    · rw [Finset.sum_eq_single (⟨2 * i.1, by omega⟩ : Fin (2 * M))]
      · rw [staggeredBidiag_apply_superdiag _ _ _ (by simp), ← sq]
      · intro r _ hr
        rcases r with ⟨rval, hrlt⟩
        have hrval : rval ≠ 2 * i.1 := fun h ↦ hr (Fin.ext h)
        rw [staggeredBidiag_eq_zero_of_ne u v rval (2 * i.1 + 1) hrlt (by omega)
          (by omega) (by omega), zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · let rM : Fin (2 * M) := ⟨2 * i.1, by omega⟩
      let rP : Fin (2 * M) := ⟨2 * i.1 + 2, by omega⟩
      rw [sum_eq_add_of_ne _ rM rP (Fin.ne_of_val_ne (by simp [rM, rP]))
        (fun r hrM hrP ↦ by
          rcases r with ⟨rval, hrlt⟩
          have hr1 : rval ≠ 2 * i.1 := fun h ↦ hrM (Fin.ext h)
          have hr2 : rval ≠ 2 * i.1 + 2 := fun h ↦ hrP (Fin.ext h)
          rw [staggeredBidiag_eq_zero_of_ne u v rval (2 * i.1 + 1) hrlt (by omega)
            (by omega) (by omega), zero_mul]),
        staggeredBidiag_apply_superdiag _ _ _ (by simp [rM]),
        staggeredBidiag_apply_subdiag _ _ _ (by simp [rP]), ← sq, ← sq]
  · exact staggeredBidiag_mul_parity_ne M u v 1 (by omega) _ hij

private lemma staggeredBidiag_mul_even_odd (M : ℕ) [CommRing R] (u v : R) (i j : Fin M) :
    ((staggeredBidiag (2 * M) u v)ᵀ * staggeredBidiag (2 * M) u v)
        (staggeredParityEquiv M (Sum.inl i)) (staggeredParityEquiv M (Sum.inr j)) = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rcases i with ⟨ival, hi⟩
  rcases j with ⟨jval, hj⟩
  rcases r with ⟨rval, hr⟩
  change staggeredBidiag (2 * M) u v ⟨rval, hr⟩ ⟨2 * ival, by omega⟩ *
    staggeredBidiag (2 * M) u v ⟨rval, hr⟩ ⟨2 * jval + 1, by omega⟩ = 0
  by_cases hpar : rval % 2 = 0
  · rw [staggeredBidiag_eq_zero_of_ne u v rval (2 * ival) hr (by omega)
      (by omega) (by omega), zero_mul]
  · rw [staggeredBidiag_eq_zero_of_ne u v rval (2 * jval + 1) hr (by omega)
      (by omega) (by omega), mul_zero]

/-- Reindexing `(staggeredBidiag (2 * M) u v)ᵀ * staggeredBidiag (2 * M) u v` along
`Matrix.staggeredParityEquiv M : Fin M ⊕ Fin M ≃ Fin (2 * M)` yields the two-block diagonal matrix
`Matrix.fromBlocks (staggeredEvenBlock M u v) 0 0 (staggeredOddBlock M u v)`. -/
theorem submatrix_staggeredBidiag_transpose_mul (M : ℕ) [CommRing R] (u v : R) :
    ((staggeredBidiag (2 * M) u v)ᵀ * staggeredBidiag (2 * M) u v).submatrix
        (staggeredParityEquiv M) (staggeredParityEquiv M) =
      Matrix.fromBlocks (staggeredEvenBlock M u v) 0 0 (staggeredOddBlock M u v) := by
  ext (i | i) (j | j)
  · exact staggeredBidiag_mul_even_even M u v i j
  · exact staggeredBidiag_mul_even_odd M u v i j
  · have hsymm : ((staggeredBidiag (2 * M) u v)ᵀ * staggeredBidiag (2 * M) u v).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_transpose]
    rw [Matrix.submatrix_apply, hsymm.apply]
    exact staggeredBidiag_mul_even_odd M u v j i
  · exact staggeredBidiag_mul_odd_odd M u v i j

/-- Reindexing `Matrix.staggeredOddBlock M u v` by order reversal `Fin.rev` yields
`Matrix.staggeredEvenBlock M v u`. -/
theorem submatrix_staggeredOddBlock_rev (M : ℕ) [CommRing R] (u v : R) :
    (staggeredOddBlock M u v).submatrix Fin.rev Fin.rev = staggeredEvenBlock M v u := by
  ext i j
  rw [Matrix.submatrix_apply]
  induction i, j using tridiagonalMatrix_ext_cases with
  | hdiag k =>
    rw [staggeredOddBlock_apply_diag, staggeredEvenBlock_apply_diag]
    have hrev : (Fin.rev k : ℕ) + 1 = M ↔ (k : ℕ) = 0 := by rw [Fin.val_rev]; omega
    by_cases hk : (k : ℕ) = 0
    · have hr : (Fin.rev k : ℕ) + 1 = M := hrev.mpr hk
      simp only [hr, ↓reduceIte, hk]
    · have hr : ¬((Fin.rev k : ℕ) + 1 = M) := fun h ↦ hk (hrev.mp h)
      simp only [hr, ↓reduceIte, hk, add_comm]
  | hsup k l h =>
    have hrev : (Fin.rev l : ℕ) + 1 = (Fin.rev k : ℕ) := by rw [Fin.val_rev, Fin.val_rev]; omega
    rw [staggeredOddBlock_apply_subdiag M u v hrev,
      staggeredEvenBlock_apply_superdiag M v u h, mul_comm]
  | hsub k l h =>
    have hrev : (Fin.rev k : ℕ) + 1 = (Fin.rev l : ℕ) := by rw [Fin.val_rev, Fin.val_rev]; omega
    rw [staggeredOddBlock_apply_superdiag M u v hrev,
      staggeredEvenBlock_apply_subdiag M v u h, mul_comm]
  | hoff k l h =>
    have hrev : (Fin.rev k : ℕ) + 1 < (Fin.rev l : ℕ) ∨
        (Fin.rev l : ℕ) + 1 < (Fin.rev k : ℕ) := by rw [Fin.val_rev, Fin.val_rev]; omega
    rw [staggeredOddBlock_apply_of_two_le_dist M u v hrev,
      staggeredEvenBlock_apply_of_two_le_dist M v u h]

/-- Over an algebraically closed field `K`, for `u ≠ 0` and `v ≠ 0`, the staggered bidiagonal Gram
matrix `(staggeredBidiag (2 * M) u v)ᵀ * staggeredBidiag (2 * M) u v` is diagonalizable if and
only if the characteristic polynomials of both `staggeredEvenBlock M u v` and
`staggeredEvenBlock M v u` are squarefree. -/
theorem isDiagonalizable_staggeredBidiag_transpose_mul_iff (M : ℕ) [Field K] [IsAlgClosed K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    IsDiagonalizable ((staggeredBidiag (2 * M) u v)ᵀ * staggeredBidiag (2 * M) u v) ↔
      Squarefree (staggeredEvenBlock M u v).charpoly ∧
        Squarefree (staggeredEvenBlock M v u).charpoly := by
  have heven := isUnreducedJacobi_staggeredEvenBlock M hu hv
  have hswap := isUnreducedJacobi_staggeredEvenBlock M hv hu
  rw [← isDiagonalizable_submatrix_equiv_iff _ (staggeredParityEquiv M),
    submatrix_staggeredBidiag_transpose_mul, isDiagonalizable_fromBlocks_zero_iff,
    ← isDiagonalizable_submatrix_equiv_iff (staggeredOddBlock M u v) Fin.revPerm]
  change IsDiagonalizable (staggeredEvenBlock M u v) ∧
      IsDiagonalizable ((staggeredOddBlock M u v).submatrix Fin.rev Fin.rev) ↔ _
  rw [submatrix_staggeredOddBlock_rev,
    isDiagonalizable_iff_squarefree_charpoly (staggeredEvenBlock M u v),
    isDiagonalizable_iff_squarefree_charpoly (staggeredEvenBlock M v u)]

end StaggeredBidiag

/-! ### Concrete `Fin 2`, `Fin 3`, and `Fin 4` witnesses over `ℚ` and `ℂ` -/

section Witnesses

/-- Positive `Fin 3` unreduced Jacobi witness over `ℚ`. -/
theorem isUnreducedJacobi_fin_three_rat :
    IsUnreducedJacobi
      (tridiagonalMatrix (fun _ ↦ (2 : ℚ)) (fun _ ↦ 1) (fun _ ↦ 1) 3) :=
  isUnreducedJacobi_tridiagonalMatrix (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)

/-- Negative `Fin 3` unreduced Jacobi witness over `ℚ`: a tridiagonal matrix with a zero
superdiagonal entry at `(1, 2)` fails `IsUnreducedJacobi`. -/
theorem not_isUnreducedJacobi_fin_three_rat :
    ¬IsUnreducedJacobi
      (tridiagonalMatrix (fun _ ↦ (1 : ℚ)) (fun i ↦ (i : ℚ) + 1)
        (fun i ↦ if i = 0 then 1 else 0) 3) := by
  intro h
  have hu : IsUnit (tridiagonalMatrix (fun _ ↦ (1 : ℚ)) (fun i ↦ (i : ℚ) + 1)
      (fun i ↦ if i = 0 then 1 else 0) 3 ⟨1, by omega⟩ ⟨2, by omega⟩) :=
    (h.isUnit_super_sub 1 (by omega)).1
  simp at hu

private lemma squarefree_finset_prod_X_sub_C {K : Type*} [Field K] (s : Finset K) :
    Squarefree (∏ c ∈ s, (Polynomial.X - Polynomial.C c)) := by
  classical
  exact Finset.squarefree_prod_of_pairwise_isCoprime
    (fun a _ b _ hab ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 (a - b) (sub_ne_zero.mpr hab))).isRelPrime)
    (fun c _ ↦ (Polynomial.irreducible_X_sub_C c).squarefree)

/-- Positive `Fin 3` diagonalizability witness over `ℚ`: the unreduced Jacobi matrix
`tridiagonalMatrix (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) 3` has characteristic polynomial
`(X - 1) * (X - 3) * (X + 1)`, which is squarefree and splits over `ℚ`, hence is diagonalizable
over `ℚ`. -/
theorem isDiagonalizable_tridiagonalMatrix_fin_three_rat :
    IsDiagonalizable (tridiagonalMatrix (fun _ ↦ (2 : ℚ)) (fun _ ↦ 1) (fun _ ↦ 1) 3) := by
  have hchar : (tridiagonalMatrix (fun _ ↦ (2 : ℚ)) (fun _ ↦ 1) (fun _ ↦ 1) 3).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) *
        (Polynomial.X - Polynomial.C (-1)) := by
    apply Polynomial.funext; intro z
    rw [Matrix.eval_charpoly, det_fin_three]
    have h02 : tridiagonalMatrix (fun _ ↦ (2 : ℚ)) (fun _ ↦ 1) (fun _ ↦ 1) 3 0 2 = 0 :=
      tridiagonalMatrix_apply_of_two_le_dist _ _ _ (Or.inl (by decide))
    have h20 : tridiagonalMatrix (fun _ ↦ (2 : ℚ)) (fun _ ↦ 1) (fun _ ↦ 1) 3 2 0 = 0 :=
      tridiagonalMatrix_apply_of_two_le_dist _ _ _ (Or.inr (by decide))
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
      zero_ne_one, Fin.reduceEq, one_ne_zero,
      tridiagonalMatrix_apply_diag, tridiagonalMatrix_apply_superdiag,
      tridiagonalMatrix_apply_subdiag, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, h02, h20,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hsq : Squarefree
      (tridiagonalMatrix (fun _ ↦ (2 : ℚ)) (fun _ ↦ 1) (fun _ ↦ 1) 3).charpoly := by
    have hprod : (tridiagonalMatrix (fun _ ↦ (2 : ℚ)) (fun _ ↦ 1) (fun _ ↦ 1) 3).charpoly =
        ∏ c ∈ ({1, 3, -1} : Finset ℚ), (Polynomial.X - Polynomial.C c) := by
      rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
        Finset.prod_singleton, hchar]; ring
    rw [hprod]; exact squarefree_finset_prod_X_sub_C {1, 3, -1}
  have hsplit :
      (tridiagonalMatrix (fun _ ↦ (2 : ℚ)) (fun _ ↦ 1) (fun _ ↦ 1) 3).charpoly.Splits := by
    rw [hchar]
    exact ((Polynomial.Splits.X_sub_C 1).mul (Polynomial.Splits.X_sub_C 3)).mul
      (Polynomial.Splits.X_sub_C (-1))
  exact isDiagonalizable_of_squarefree_of_splits _ hsq hsplit

/-- Positive `Fin 2` witness over `ℚ`: `staggeredEvenBlock 2 3 2` has characteristic polynomial
`(X - 1) * (X - 16)` and is diagonalizable over `ℚ`. -/
theorem isDiagonalizable_staggeredEvenBlock_fin_two_rat :
    IsDiagonalizable (staggeredEvenBlock 2 (3 : ℚ) 2) := by
  have hchar : (staggeredEvenBlock 2 (3 : ℚ) 2).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 16) := by
    apply Polynomial.funext; intro z
    rw [Matrix.eval_charpoly, det_fin_two]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
      zero_ne_one, staggeredEvenBlock_apply_diag, Fin.val_zero, Fin.val_one, one_ne_zero,
      staggeredEvenBlock_apply_superdiag, staggeredEvenBlock_apply_subdiag,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hsq : Squarefree (staggeredEvenBlock 2 (3 : ℚ) 2).charpoly := by
    have hprod : (staggeredEvenBlock 2 (3 : ℚ) 2).charpoly =
        ∏ c ∈ ({1, 16} : Finset ℚ), (Polynomial.X - Polynomial.C c) := by
      rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, hchar]
    rw [hprod]; exact squarefree_finset_prod_X_sub_C {1, 16}
  have hsplit : (staggeredEvenBlock 2 (3 : ℚ) 2).charpoly.Splits := by
    rw [hchar]; exact (Polynomial.Splits.X_sub_C 1).mul (Polynomial.Splits.X_sub_C 16)
  exact isDiagonalizable_of_squarefree_of_splits _ hsq hsplit

private lemma charpoly_staggeredEvenBlock_fin_two_complex :
    (staggeredEvenBlock 2 (2 * Complex.I) 1).charpoly =
      (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ 2 := by
  apply Polynomial.funext; intro z
  rw [Matrix.eval_charpoly, det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
    zero_ne_one, staggeredEvenBlock_apply_diag, Fin.val_zero, one_pow, Fin.val_one,
    one_ne_zero, staggeredEvenBlock_apply_superdiag, mul_one, staggeredEvenBlock_apply_subdiag,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring_nf; rw [Complex.I_sq]; ring

/-- Negative `Fin 2` witness over `ℂ`: `staggeredEvenBlock 2 (2 * Complex.I) 1` is an unreduced
complex symmetric Jacobi matrix whose characteristic polynomial `(X + 1) ^ 2` has root multiplicity
`2` at `-1`, so it is not diagonalizable over `ℂ`. -/
theorem not_isDiagonalizable_staggeredEvenBlock_fin_two_complex :
    ¬IsDiagonalizable (staggeredEvenBlock 2 (2 * Complex.I) 1) := by
  have hJ : IsUnreducedJacobi (staggeredEvenBlock 2 (2 * Complex.I) 1) :=
    isUnreducedJacobi_staggeredEvenBlock 2 (by norm_num [Complex.I_ne_zero]) one_ne_zero
  have hmult : 2 ≤ (staggeredEvenBlock 2 (2 * Complex.I) 1).charpoly.rootMultiplicity (-1) := by
    rw [charpoly_staggeredEvenBlock_fin_two_complex, Polynomial.rootMultiplicity_X_sub_C_pow]
  exact not_isDiagonalizable_of_two_le_rootMultiplicity (staggeredEvenBlock 2 (2 * Complex.I) 1)
    hmult

/-- Negative `Fin 4` witness over `ℂ`: `(staggeredBidiag 4 (2 * Complex.I) 1)ᵀ *
staggeredBidiag 4 (2 * Complex.I) 1` is not diagonalizable over `ℂ`. -/
theorem not_isDiagonalizable_staggeredBidiag_transpose_mul_fin_four_complex :
    ¬IsDiagonalizable
      ((staggeredBidiag 4 (2 * Complex.I) 1)ᵀ * staggeredBidiag 4 (2 * Complex.I) 1) := by
  rw [show (4 : ℕ) = 2 * 2 by rfl,
    isDiagonalizable_staggeredBidiag_transpose_mul_iff (K := ℂ) 2
      (by norm_num [Complex.I_ne_zero]) one_ne_zero]
  rintro ⟨hsq, _⟩
  rw [charpoly_staggeredEvenBlock_fin_two_complex, sq] at hsq
  exact Polynomial.not_isUnit_X_sub_C (-1 : ℂ) (hsq _ dvd_rfl)

/-- Positive `Fin 4` witness over `ℂ`: `(staggeredBidiag 4 1 1)ᵀ * staggeredBidiag 4 1 1` is
diagonalizable over `ℂ`. -/
theorem isDiagonalizable_staggeredBidiag_transpose_mul_fin_four_complex :
    IsDiagonalizable ((staggeredBidiag 4 (1 : ℂ) 1)ᵀ * staggeredBidiag 4 (1 : ℂ) 1) := by
  rw [show (4 : ℕ) = 2 * 2 by rfl,
    isDiagonalizable_staggeredBidiag_transpose_mul_iff (K := ℂ) 2 one_ne_zero one_ne_zero]
  have hchar : (staggeredEvenBlock 2 (1 : ℂ) 1).charpoly =
      Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + Polynomial.C 1 := by
    apply Polynomial.funext; intro z
    rw [Matrix.eval_charpoly, det_fin_two]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
      zero_ne_one, staggeredEvenBlock_apply_diag, Fin.val_zero, one_pow, Fin.val_one,
      one_ne_zero, staggeredEvenBlock_apply_superdiag, mul_one, staggeredEvenBlock_apply_subdiag,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hsq : Squarefree (staggeredEvenBlock 2 (1 : ℂ) 1).charpoly := by
    rw [hchar]; refine Polynomial.Separable.squarefree ?_
    rw [Polynomial.separable_def]
    refine ⟨-Polynomial.C (4 / 5 : ℂ),
      Polynomial.C (2 / 5 : ℂ) * Polynomial.X - Polynomial.C (3 / 5 : ℂ), ?_⟩
    have hderiv : Polynomial.derivative
        (Polynomial.X ^ 2 - Polynomial.C (3 : ℂ) * Polynomial.X + Polynomial.C 1) =
        Polynomial.C 2 * Polynomial.X - Polynomial.C 3 := by
      simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow,
        Nat.cast_ofNat, Polynomial.derivative_X, mul_one, Polynomial.derivative_C, zero_mul,
        add_zero, Polynomial.derivative_mul]; norm_num
    rw [hderiv]; apply Polynomial.funext; intro z
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]; ring
  exact ⟨hsq, hsq⟩

end Witnesses

end Matrix
