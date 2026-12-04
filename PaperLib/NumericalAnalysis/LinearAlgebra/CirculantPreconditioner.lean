/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Optimal Frobenius Circulant Preconditioners

This module develops Tony F. Chan's (1988) optimal Frobenius-norm circulant preconditioner $c(A)$
for square matrices `Matrix (Fin n) (Fin n) K`: the circulant submodule and its explicit linear
parameterization, algebraic equivariance and normality of Chan's cyclic-diagonal-averaging operator,
Frobenius orthogonal projection and unique global optimality over `RCLike` fields, Chan's two-term
Toeplitz formula, Loewner and positive-definiteness preservation via unitary cyclic shift averaging,
and Tikhonov-damped normal circulant preconditioning. All public declarations live in
`namespace PaperLib` (`PaperLib.Matrix.*`) and all results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Matrix.circulantLinearMap`: `R`-linear parameterization `(Fin n → R) →ₗ[R]
  Matrix (Fin n) (Fin n) R` sending `v ↦ Matrix.circulant v`.
- `PaperLib.Matrix.circulantSubmodule`: `R`-submodule of column-circulant `n × n` matrices.
- `PaperLib.Matrix.circulantLinearEquiv`: `R`-linear equivalence `(Fin n → R) ≃ₗ[R]
  circulantSubmodule R n` with zeroth-column inverse.
- `PaperLib.Matrix.chanCirculantVec`, `PaperLib.Matrix.chanCirculant`: Chan's cyclic-diagonal
  average vector and optimal circulant preconditioner `c(A)`.
- `PaperLib.Matrix.chanCirculantLinearMap`: `K`-linear endomorphism bundling `chanCirculant`.
- `PaperLib.Matrix.cyclicShiftMatrix`: cyclic down-shift permutation matrix `P_s`.

## Main results

- **Circulant subspace**: `PaperLib.Matrix.circulantLinearMap_injective`,
  `PaperLib.Matrix.mem_circulantSubmodule_iff_circulant_col_zero`,
  `PaperLib.Matrix.finrank_circulantSubmodule`, `PaperLib.Matrix.one_mem_circulantSubmodule`,
  `PaperLib.Matrix.mul_mem_circulantSubmodule`, `PaperLib.Matrix.transpose_mem_circulantSubmodule`,
  `PaperLib.Matrix.conjTranspose_mem_circulantSubmodule`,
  `PaperLib.Matrix.mul_comm_of_mem_circulantSubmodule`, `PaperLib.Matrix.isToeplitz_circulant`,
  `PaperLib.Matrix.isToeplitz_of_mem_circulantSubmodule`.
- **Chan's circulant operator**: `PaperLib.Matrix.chanCirculant_circulant`,
  `PaperLib.Matrix.chanCirculant_idem`, `PaperLib.Matrix.chanCirculant_eq_self_iff`,
  `PaperLib.Matrix.chanCirculant_diagonal`, `PaperLib.Matrix.chanCirculant_one`,
  `PaperLib.Matrix.trace_chanCirculant`, `PaperLib.Matrix.transpose_chanCirculant`,
  `PaperLib.Matrix.IsSymm.chanCirculant`, `PaperLib.Matrix.conjTranspose_chanCirculant`,
  `PaperLib.Matrix.IsHermitian.chanCirculant`, `PaperLib.Matrix.chanCirculant_mul_comm`,
  `PaperLib.Matrix.conjTranspose_chanCirculant_mul_self`.
- **Frobenius optimality**: `PaperLib.Matrix.frobenius_inner_circulant`,
  `PaperLib.Matrix.frobenius_norm_sq_circulant`,
  `PaperLib.Matrix.frobenius_inner_chanCirculant_circulant`,
  `PaperLib.Matrix.frobenius_inner_sub_chanCirculant_circulant`,
  `PaperLib.Matrix.frobenius_norm_sub_sq_of_mem_circulantSubmodule`,
  `PaperLib.Matrix.frobenius_norm_sub_circulant_sq`,
  `PaperLib.Matrix.frobenius_norm_sq_eq_chanCirculant_add_sub`,
  `PaperLib.Matrix.frobenius_norm_chanCirculant_le`,
  `PaperLib.Matrix.frobenius_norm_chanCirculant_eq_iff`,
  `PaperLib.Matrix.frobenius_norm_sub_chanCirculant_le_of_mem`,
  `PaperLib.Matrix.isLeast_frobenius_norm_sub_chanCirculant`,
  `PaperLib.Matrix.frobenius_norm_sub_le_chanCirculant_iff`,
  `PaperLib.Matrix.frobenius_norm_sub_eq_chanCirculant_iff`.
- **Toeplitz, positivity & Tikhonov**: `PaperLib.Matrix.chanCirculantVec_toeplitz`,
  `PaperLib.Matrix.chanCirculantVec_toeplitz_zero`, `PaperLib.Matrix.chanCirculant_toeplitz_diag`,
  `PaperLib.Matrix.chanCirculant_eq_smul_sum_cyclicShiftMatrix`,
  `PaperLib.Matrix.PosSemidef.chanCirculant`, `PaperLib.Matrix.chanCirculant_mono`,
  `PaperLib.Matrix.PosDef.chanCirculant`, `PaperLib.Matrix.PosDef.isUnit_chanCirculant`,
  `PaperLib.Matrix.chanCirculant_gram_add_smul_one_mem_circulantSubmodule`,
  `PaperLib.Matrix.posDef_conjTranspose_chanCirculant_mul_self_add_sq_smul_one`,
  `PaperLib.Matrix.isUnit_conjTranspose_chanCirculant_mul_self_add_sq_smul_one`.

## References

* T. F. Chan, *An Optimal Circulant Preconditioner for Toeplitz Systems*,
  SIAM J. Sci. Statist. Comput. (1988), doi:10.1137/0909051.
* M. K. Ng, *Iterative Methods for Toeplitz Systems*, Oxford University Press, 2004,
  doi:10.1093/oso/9780198504207.001.0001.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, Johns Hopkins University Press, 2013,
  doi:10.56021/9781421407944.

## Tags

circulant matrix, Toeplitz matrix, Chan preconditioner, Frobenius norm, positive definite,
Tikhonov regularization
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Circulant subspace and linear parameterization -/

section CirculantSubspaceDefs

/-- The `R`-linear parameterization `(Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R` sending
`v ↦ Matrix.circulant v`. -/
@[expose] def circulantLinearMap (R : Type*) [Semiring R] (n : ℕ) :
    (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := _root_.Matrix.circulant
  map_add' := _root_.Matrix.circulant_add
  map_smul' := _root_.Matrix.circulant_smul

/-- Definitional unfolding of `PaperLib.Matrix.circulantLinearMap` to `Matrix.circulant`. -/
theorem circulantLinearMap_def (R : Type*) [Semiring R] (n : ℕ) :
    ⇑(circulantLinearMap R n) = _root_.Matrix.circulant := rfl

/-- `circulantLinearMap R n` is injective for every semiring `R` and `n : ℕ`. -/
theorem circulantLinearMap_injective (R : Type*) [Semiring R] (n : ℕ) :
    Function.Injective (circulantLinearMap R n) := _root_.Matrix.Fin.circulant_injective n

/-- The `R`-submodule of `n × n` column-circulant matrices inside `Matrix (Fin n) (Fin n) R`. -/
@[expose] def circulantSubmodule (R : Type*) [Semiring R] (n : ℕ) :
    Submodule R (Matrix (Fin n) (Fin n) R) :=
  LinearMap.range (circulantLinearMap R n)

/-- Definitional characterization of `PaperLib.Matrix.circulantSubmodule` as the range of
`PaperLib.Matrix.circulantLinearMap`. -/
theorem circulantSubmodule_def (R : Type*) [Semiring R] (n : ℕ) :
    circulantSubmodule R n = LinearMap.range (circulantLinearMap R n) := rfl

/-- Explicit `R`-linear equivalence `(Fin n → R) ≃ₗ[R] circulantSubmodule R n` sending `v` to
`Matrix.circulant v` with zeroth-column extraction as its inverse. -/
@[expose] def circulantLinearEquiv (R : Type*) [Semiring R] (n : ℕ) :
    (Fin n → R) ≃ₗ[R] circulantSubmodule R n where
  toFun v := ⟨_root_.Matrix.circulant v, ⟨v, rfl⟩⟩
  invFun C i := C.1 i ⟨0, i.pos⟩
  map_add' v w := Subtype.ext (_root_.Matrix.circulant_add v w)
  map_smul' c v := Subtype.ext (_root_.Matrix.circulant_smul c v)
  left_inv v := by
    cases n with
    | zero => ext i; exact i.elim0
    | succ m =>
      ext i
      change v (i - 0) = v i
      exact congrArg v (sub_zero i)
  right_inv C := by
    rcases C with ⟨_, ⟨v, rfl⟩⟩
    cases n with
    | zero => apply Subtype.ext; ext i; exact i.elim0
    | succ m =>
      apply Subtype.ext
      ext i j
      change v ((i - j) - 0) = v (i - j)
      exact congrArg v (sub_zero (i - j))

/-- The identity matrix belongs to `circulantSubmodule R n`. -/
theorem one_mem_circulantSubmodule (R : Type*) [Semiring R] (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R) ∈ circulantSubmodule R n :=
  ⟨fun i ↦ ite (i.1 = 0) 1 0, _root_.Matrix.Fin.circulant_ite R n⟩

end CirculantSubspaceDefs

section CirculantSubspaceSemiring
variable {R : Type*} [Semiring R] {n : ℕ}

/-- Pointwise evaluation of `PaperLib.Matrix.circulantLinearMap`. -/
@[simp, grind =]
theorem circulantLinearMap_apply (v : Fin n → R) :
    circulantLinearMap R n v = _root_.Matrix.circulant v := rfl

/-- Existential membership characterization for `PaperLib.Matrix.circulantSubmodule`. -/
theorem mem_circulantSubmodule_iff {C : Matrix (Fin n) (Fin n) R} :
    C ∈ circulantSubmodule R n ↔ ∃ v : Fin n → R, _root_.Matrix.circulant v = C := Iff.rfl

/-- Every matrix `Matrix.circulant v` belongs to `circulantSubmodule R n`. -/
theorem circulant_mem_circulantSubmodule (v : Fin n → R) :
    _root_.Matrix.circulant v ∈ circulantSubmodule R n := ⟨v, rfl⟩

/-- For `n > 0`, `C ∈ circulantSubmodule R n` iff `C = Matrix.circulant (fun i ↦ C i 0)`. -/
theorem mem_circulantSubmodule_iff_circulant_col_zero [NeZero n] {C : Matrix (Fin n) (Fin n) R} :
    C ∈ circulantSubmodule R n ↔ _root_.Matrix.circulant (fun i ↦ C i 0) = C := by
  refine ⟨?_, fun h ↦ ⟨fun i ↦ C i 0, h⟩⟩
  rintro ⟨v, rfl⟩
  congr 1 with i
  exact _root_.Matrix.circulant_col_zero_eq v i

/-- Definitional expansion of `PaperLib.Matrix.circulantLinearEquiv` on a vector `v`. -/
theorem circulantLinearEquiv_def (v : Fin n → R) :
    circulantLinearEquiv R n v = ⟨_root_.Matrix.circulant v, ⟨v, rfl⟩⟩ := rfl

/-- Underlying matrix of `PaperLib.Matrix.circulantLinearEquiv R n v`. -/
@[simp, grind =]
theorem coe_circulantLinearEquiv_apply (v : Fin n → R) :
    (circulantLinearEquiv R n v : Matrix (Fin n) (Fin n) R) = _root_.Matrix.circulant v := rfl

/-- Zeroth-column recovery for `(PaperLib.Matrix.circulantLinearEquiv R n).symm`. -/
@[simp, grind =]
theorem circulantLinearEquiv_symm_apply [NeZero n] (C : circulantSubmodule R n) (i : Fin n) :
    (circulantLinearEquiv R n).symm C i = (C : Matrix (Fin n) (Fin n) R) i 0 := by
  change (C : Matrix (Fin n) (Fin n) R) i ⟨0, i.pos⟩ = (C : Matrix (Fin n) (Fin n) R) i 0
  congr 1

/-- The circulant submodule is closed under matrix multiplication. -/
theorem mul_mem_circulantSubmodule {A B : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ circulantSubmodule R n) (hB : B ∈ circulantSubmodule R n) :
    A * B ∈ circulantSubmodule R n := by
  rcases hA with ⟨v, rfl⟩
  rcases hB with ⟨w, rfl⟩
  exact ⟨_root_.Matrix.circulant v *ᵥ w, (_root_.Matrix.Fin.circulant_mul v w).symm⟩

/-- The circulant submodule is closed under matrix transposition. -/
theorem transpose_mem_circulantSubmodule {A : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ circulantSubmodule R n) : Aᵀ ∈ circulantSubmodule R n := by
  rcases hA with ⟨v, rfl⟩
  exact ⟨fun i ↦ v (-i), (_root_.Matrix.Fin.transpose_circulant v).symm⟩

/-- The circulant submodule is closed under conjugate transposition. -/
theorem conjTranspose_mem_circulantSubmodule [StarAddMonoid R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ circulantSubmodule R n) : Aᴴ ∈ circulantSubmodule R n := by
  rcases hA with ⟨v, rfl⟩
  exact ⟨star fun i ↦ v (-i), (_root_.Matrix.Fin.conjTranspose_circulant v).symm⟩

end CirculantSubspaceSemiring

section CirculantSubspaceExtra

/-- Over any commutative semiring, any two matrices in `circulantSubmodule R n` commute. -/
theorem mul_comm_of_mem_circulantSubmodule {R : Type*} [CommSemiring R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ circulantSubmodule R n) (hB : B ∈ circulantSubmodule R n) : A * B = B * A := by
  rcases hA with ⟨v, rfl⟩
  rcases hB with ⟨w, rfl⟩
  exact _root_.Matrix.Fin.circulant_mul_comm v w

/-- Every column-circulant matrix `Matrix.circulant v` is Toeplitz. -/
theorem isToeplitz_circulant {R : Type*} {n : ℕ} (v : Fin n → R) :
    (_root_.Matrix.circulant v).IsToeplitz := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ m =>
    intro i₁ j₁ i₂ j₂ h
    simp only [_root_.Matrix.circulant_apply]
    congr 1
    apply Fin.ext
    rw [Fin.val_sub, Fin.val_sub]
    congr 1
    omega

/-- Every matrix in `circulantSubmodule R n` is Toeplitz. -/
theorem isToeplitz_of_mem_circulantSubmodule {R : Type*} [Semiring R] {n : ℕ}
    {C : Matrix (Fin n) (Fin n) R} (hC : C ∈ circulantSubmodule R n) : C.IsToeplitz := by
  rcases hC with ⟨v, rfl⟩
  exact isToeplitz_circulant v

/-- Over any division ring `K`, `Module.finrank K (circulantSubmodule K n) = n`. -/
@[simp]
theorem finrank_circulantSubmodule (K : Type*) [DivisionRing K] (n : ℕ) :
    Module.finrank K (circulantSubmodule K n) = n := by
  rw [← (circulantLinearEquiv K n).finrank_eq, Module.finrank_fin_fun]

end CirculantSubspaceExtra

/-! ### 2. Chan's optimal circulant operator -/

section ChanCirculantBasic
variable {K : Type*} [Field K] {n : ℕ}

/-- Tony Chan's cyclic-diagonal-average vector `fun k ↦ (n : K)⁻¹ * ∑ j : Fin n, A (k + j) j`. -/
@[expose] def chanCirculantVec (A : Matrix (Fin n) (Fin n) K) : Fin n → K :=
  fun k ↦ (n : K)⁻¹ * ∑ j : Fin n, A (k + j) j

/-- Definitional formula for `PaperLib.Matrix.chanCirculantVec`. -/
theorem chanCirculantVec_def (A : Matrix (Fin n) (Fin n) K) :
    chanCirculantVec A = fun k ↦ (n : K)⁻¹ * ∑ j : Fin n, A (k + j) j := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.chanCirculantVec`. -/
@[grind =]
theorem chanCirculantVec_apply (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    chanCirculantVec A k = (n : K)⁻¹ * ∑ j : Fin n, A (k + j) j := rfl

/-- Tony Chan's optimal circulant matrix `c(A) = Matrix.circulant (chanCirculantVec A)`. -/
@[expose] def chanCirculant (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  _root_.Matrix.circulant (chanCirculantVec A)

/-- Definitional characterization of `PaperLib.Matrix.chanCirculant` via
`PaperLib.Matrix.chanCirculantVec`. -/
theorem chanCirculant_def (A : Matrix (Fin n) (Fin n) K) :
    chanCirculant A = _root_.Matrix.circulant (chanCirculantVec A) := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.chanCirculant`. -/
@[grind =]
theorem chanCirculant_apply (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    chanCirculant A i j = (n : K)⁻¹ * ∑ l : Fin n, A (i - j + l) l := rfl

/-- Entrywise identity expressing `chanCirculant A i j` via `chanCirculantVec A (i - j)`. -/
theorem chanCirculant_apply_eq_chanCirculantVec (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    chanCirculant A i j = chanCirculantVec A (i - j) := rfl

/-- Every Chan circulant matrix `chanCirculant A` belongs to `circulantSubmodule K n`. -/
theorem chanCirculant_mem_circulantSubmodule (A : Matrix (Fin n) (Fin n) K) :
    chanCirculant A ∈ circulantSubmodule K n := ⟨chanCirculantVec A, rfl⟩

/-- `chanCirculantVec 0 = 0`. -/
@[simp, grind =]
theorem chanCirculantVec_zero : chanCirculantVec (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  ext k; simp [chanCirculantVec_apply]

/-- `chanCirculant 0 = 0`. -/
@[simp, grind =]
theorem chanCirculant_zero : chanCirculant (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  rw [chanCirculant_def, chanCirculantVec_zero, _root_.Matrix.circulant_zero]

/-- Chan's cyclic-diagonal-average vector is additive. -/
theorem chanCirculantVec_add (A B : Matrix (Fin n) (Fin n) K) :
    chanCirculantVec (A + B) = chanCirculantVec A + chanCirculantVec B := by
  ext k; simp [chanCirculantVec_apply, Finset.sum_add_distrib, mul_add]

/-- Chan's circulant operator preserves matrix addition. -/
theorem chanCirculant_add (A B : Matrix (Fin n) (Fin n) K) :
    chanCirculant (A + B) = chanCirculant A + chanCirculant B := by
  simp only [chanCirculant_def, chanCirculantVec_add, _root_.Matrix.circulant_add]

/-- Chan's cyclic-diagonal-average vector preserves negation. -/
theorem chanCirculantVec_neg (A : Matrix (Fin n) (Fin n) K) :
    chanCirculantVec (-A) = -chanCirculantVec A := by
  ext k; simp [chanCirculantVec_apply, Finset.sum_neg_distrib]

/-- Chan's circulant operator preserves matrix negation. -/
theorem chanCirculant_neg (A : Matrix (Fin n) (Fin n) K) :
    chanCirculant (-A) = -chanCirculant A := by
  simp only [chanCirculant_def, chanCirculantVec_neg, _root_.Matrix.circulant_neg]

/-- Chan's cyclic-diagonal-average vector preserves subtraction. -/
theorem chanCirculantVec_sub (A B : Matrix (Fin n) (Fin n) K) :
    chanCirculantVec (A - B) = chanCirculantVec A - chanCirculantVec B := by
  ext k; simp [chanCirculantVec_apply, Finset.sum_sub_distrib, mul_sub]

/-- Chan's circulant operator preserves matrix subtraction. -/
theorem chanCirculant_sub (A B : Matrix (Fin n) (Fin n) K) :
    chanCirculant (A - B) = chanCirculant A - chanCirculant B := by
  simp only [chanCirculant_def, chanCirculantVec_sub, _root_.Matrix.circulant_sub]

/-- Chan's cyclic-diagonal-average vector commutes with scalar multiplication. -/
theorem chanCirculantVec_smul (c : K) (A : Matrix (Fin n) (Fin n) K) :
    chanCirculantVec (c • A) = c • chanCirculantVec A := by
  ext k
  simp only [chanCirculantVec_apply, _root_.Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- Chan's circulant operator commutes with scalar multiplication. -/
theorem chanCirculant_smul (c : K) (A : Matrix (Fin n) (Fin n) K) :
    chanCirculant (c • A) = c • chanCirculant A := by
  simp only [chanCirculant_def, chanCirculantVec_smul, _root_.Matrix.circulant_smul]

/-- For `n > 0` with `(n : K) ≠ 0`, `chanCirculant (diagonal d) = ((n : K)⁻¹ * ∑ i, d i) • 1`. -/
theorem chanCirculant_diagonal [NeZero n] [NeZero (n : K)] (d : Fin n → K) :
    chanCirculant (diagonal d) = ((n : K)⁻¹ * ∑ i : Fin n, d i) • 1 := by
  have hn : (n : K) ≠ 0 := NeZero.ne (n : K)
  have hvec : chanCirculantVec (diagonal d) =
      ((n : K)⁻¹ * ∑ i : Fin n, d i) • (Pi.single 0 (1 : K) : Fin n → K) := by
    ext k
    apply mul_left_cancel₀ hn
    rw [chanCirculantVec_apply, mul_inv_cancel_left₀ hn, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel_left₀ hn]
    by_cases hk : k = 0
    · subst hk; simp
    · have hsum : ∑ j : Fin n, diagonal d (k + j) j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ diagonal_apply_ne _ fun hkj ↦ hk (by
          simpa using congrArg (· - j) hkj)
      rw [hsum, Pi.single_eq_of_ne hk, mul_zero]
  rw [chanCirculant_def, hvec, _root_.Matrix.circulant_smul, _root_.Matrix.circulant_single_one]

/-- Chan's circulant operator commutes with matrix transposition. -/
theorem transpose_chanCirculant (A : Matrix (Fin n) (Fin n) K) :
    (chanCirculant A)ᵀ = chanCirculant Aᵀ := by
  cases n with
  | zero => ext i; exact i.elim0
  | succ m =>
    ext i j
    simp only [transpose_apply, chanCirculant_apply]
    refine congrArg (((m + 1 : ℕ) : K)⁻¹ * ·)
      (Fintype.sum_equiv (Equiv.addLeft (j - i)) _ _ ?_)
    intro l
    change A (j - i + l) l = A (j - i + l) (i - j + (j - i + l))
    congr 1
    abel

/-- If `A` is symmetric, then `chanCirculant A` is symmetric. -/
theorem IsSymm.chanCirculant {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) :
    (chanCirculant A).IsSymm := by
  rw [_root_.Matrix.IsSymm, transpose_chanCirculant, hA]

/-- Any two Chan circulant matrices commute under multiplication. -/
theorem chanCirculant_mul_comm (A B : Matrix (Fin n) (Fin n) K) :
    chanCirculant A * chanCirculant B = chanCirculant B * chanCirculant A :=
  _root_.Matrix.Fin.circulant_mul_comm (chanCirculantVec A) (chanCirculantVec B)

end ChanCirculantBasic

section ChanCirculantLinearMap

/-- Chan's circulant operator bundled as a `K`-linear endomorphism of `Matrix (Fin n) (Fin n) K`. -/
@[expose] def chanCirculantLinearMap (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun := chanCirculant
  map_add' := chanCirculant_add
  map_smul' := chanCirculant_smul

/-- Definitional unfolding of `PaperLib.Matrix.chanCirculantLinearMap` to
`PaperLib.Matrix.chanCirculant`. -/
theorem chanCirculantLinearMap_def (K : Type*) [Field K] (n : ℕ) :
    ⇑(chanCirculantLinearMap K n) = chanCirculant := rfl

/-- Pointwise evaluation of `PaperLib.Matrix.chanCirculantLinearMap`. -/
@[simp, grind =]
theorem chanCirculantLinearMap_apply {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : chanCirculantLinearMap K n A = chanCirculant A := rfl

end ChanCirculantLinearMap

section ChanCirculantStar
variable {K : Type*} [Field K] [StarRing K] {n : ℕ}

/-- Over any star-field, Chan's operator commutes with conjugate transposition. -/
theorem conjTranspose_chanCirculant (A : Matrix (Fin n) (Fin n) K) :
    (chanCirculant A)ᴴ = chanCirculant Aᴴ := by
  cases n with
  | zero => ext i; exact i.elim0
  | succ m =>
    ext i j
    simp only [conjTranspose_apply, chanCirculant_apply, star_mul, star_inv₀, star_natCast,
      star_sum]
    rw [mul_comm]
    refine congrArg (((m + 1 : ℕ) : K)⁻¹ * ·)
      (Fintype.sum_equiv (Equiv.addLeft (j - i)) _ _ ?_)
    intro l
    change star (A (j - i + l) l) = star (A (j - i + l) (i - j + (j - i + l)))
    congr 2
    abel

/-- If `A` is Hermitian, then `chanCirculant A` is Hermitian. -/
theorem IsHermitian.chanCirculant {A : Matrix (Fin n) (Fin n) K} (hA : A.IsHermitian) :
    (chanCirculant A).IsHermitian := by
  rw [_root_.Matrix.IsHermitian, conjTranspose_chanCirculant, hA]

/-- Every Chan circulant matrix is normal: `(chanCirculant A)ᴴ * chanCirculant A =
chanCirculant A * (chanCirculant A)ᴴ`. -/
theorem conjTranspose_chanCirculant_mul_self (A : Matrix (Fin n) (Fin n) K) :
    (chanCirculant A)ᴴ * chanCirculant A = chanCirculant A * (chanCirculant A)ᴴ := by
  rw [conjTranspose_chanCirculant, chanCirculant_mul_comm]

/-- `IsStarNormal` instance for `chanCirculant A` over any star-field `K`. -/
instance instIsStarNormalChanCirculant (A : Matrix (Fin n) (Fin n) K) :
    IsStarNormal (chanCirculant A) where
  star_comm_self := show star (chanCirculant A) * chanCirculant A =
      chanCirculant A * star (chanCirculant A) by
    simpa only [star_eq_conjTranspose] using conjTranspose_chanCirculant_mul_self A

end ChanCirculantStar

section ChanCirculantCharZero
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n]

/-- Over a characteristic-zero field and `n > 0`, `chanCirculantVec (Matrix.circulant v) = v`. -/
@[simp, grind =]
theorem chanCirculantVec_circulant (v : Fin n → K) :
    chanCirculantVec (_root_.Matrix.circulant v) = v := by
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext k
  simp [chanCirculantVec_apply, hn]

/-- Over a characteristic-zero field and `n > 0`, `chanCirculant (Matrix.circulant v) =
Matrix.circulant v`. -/
@[simp, grind =]
theorem chanCirculant_circulant (v : Fin n → K) :
    chanCirculant (_root_.Matrix.circulant v) = _root_.Matrix.circulant v := by
  rw [chanCirculant_def, chanCirculantVec_circulant]

/-- Over a characteristic-zero field and `n > 0`, `chanCirculant` fixes `circulantSubmodule K n`. -/
theorem chanCirculant_eq_self_of_mem_circulantSubmodule {C : Matrix (Fin n) (Fin n) K}
    (hC : C ∈ circulantSubmodule K n) : chanCirculant C = C := by
  rcases hC with ⟨v, rfl⟩
  exact chanCirculant_circulant v

/-- Over a characteristic-zero field and `n > 0`, `chanCirculant A = A ↔ A ∈
circulantSubmodule K n`. -/
theorem chanCirculant_eq_self_iff {A : Matrix (Fin n) (Fin n) K} :
    chanCirculant A = A ↔ A ∈ circulantSubmodule K n :=
  ⟨fun h ↦ h ▸ chanCirculant_mem_circulantSubmodule A,
    chanCirculant_eq_self_of_mem_circulantSubmodule⟩

/-- Over a characteristic-zero field and `n > 0`, `chanCirculant` is idempotent. -/
@[simp, grind =]
theorem chanCirculant_idem (A : Matrix (Fin n) (Fin n) K) :
    chanCirculant (chanCirculant A) = chanCirculant A :=
  chanCirculant_circulant (chanCirculantVec A)

/-- Over a characteristic-zero field and `n > 0`, `chanCirculant 1 = 1`. -/
@[simp, grind =]
theorem chanCirculant_one : chanCirculant (1 : Matrix (Fin n) (Fin n) K) = 1 :=
  chanCirculant_eq_self_of_mem_circulantSubmodule (one_mem_circulantSubmodule K n)

/-- Over a characteristic-zero field and `n > 0`, `(chanCirculant A).trace = A.trace`. -/
@[simp, grind =]
theorem trace_chanCirculant (A : Matrix (Fin n) (Fin n) K) :
    (chanCirculant A).trace = A.trace := by
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [_root_.Matrix.trace, _root_.Matrix.diag_apply, chanCirculant_apply, ← mul_assoc,
    mul_inv_cancel₀ hn]

end ChanCirculantCharZero

/-! ### 3. Frobenius orthogonal projection and unique global optimality -/

section FrobeniusOptimality
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]

/-- Reindexing formula for `⟪A, Matrix.circulant w⟫_𝕜` along cyclic diagonals. -/
theorem frobenius_inner_circulant_right (A : Matrix (Fin n) (Fin n) 𝕜) (w : Fin n → 𝕜) :
    ⟪A, _root_.Matrix.circulant w⟫_𝕜 = ∑ k : Fin n, (∑ j : Fin n, conj (A (k + j) j)) * w k := by
  rw [frobenius_inner_eq_sum_conj_mul, Finset.sum_comm]
  have hinner : ∀ j : Fin n, ∑ i : Fin n, conj (A i j) * _root_.Matrix.circulant w i j =
      ∑ k : Fin n, conj (A (k + j) j) * w k := fun j ↦ by
    refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun i ↦ ?_
    simp [sub_add_cancel]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm

/-- `⟪Matrix.circulant v, Matrix.circulant w⟫_𝕜 = (n : 𝕜) * ∑ k, conj (v k) * w k`. -/
theorem frobenius_inner_circulant (v w : Fin n → 𝕜) :
    ⟪_root_.Matrix.circulant v, _root_.Matrix.circulant w⟫_𝕜 =
      (n : 𝕜) * ∑ k : Fin n, conj (v k) * w k := by
  rw [frobenius_inner_circulant_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_assoc]

/-- The squared Frobenius norm of `Matrix.circulant v` equals `n * ∑ k, ‖v k‖ ^ 2`. -/
theorem frobenius_norm_sq_circulant (v : Fin n → 𝕜) :
    ‖_root_.Matrix.circulant v‖ ^ 2 = (n : ℝ) * ∑ k : Fin n, ‖v k‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (_root_.Matrix.circulant v)
  have hcast : (((n : ℝ) * ∑ k : Fin n, ‖v k‖ ^ 2 : ℝ) : 𝕜) =
      ((‖_root_.Matrix.circulant v‖ ^ 2 : ℝ) : 𝕜) := by
    push_cast
    rw [← h, frobenius_inner_circulant]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (RCLike.conj_mul (v k)).symm
  exact RCLike.ofReal_injective hcast.symm

/-- `⟪chanCirculant A, Matrix.circulant w⟫_𝕜 = ⟪A, Matrix.circulant w⟫_𝕜`. -/
theorem frobenius_inner_chanCirculant_circulant (A : Matrix (Fin n) (Fin n) 𝕜) (w : Fin n → 𝕜) :
    ⟪chanCirculant A, _root_.Matrix.circulant w⟫_𝕜 = ⟪A, _root_.Matrix.circulant w⟫_𝕜 := by
  have hn : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [chanCirculant_def, frobenius_inner_circulant, frobenius_inner_circulant_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [chanCirculantVec_apply, map_mul, map_inv₀, map_natCast, map_sum, ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul]

/-- **Frobenius orthogonality**: `A - chanCirculant A` is orthogonal to `Matrix.circulant w`. -/
theorem frobenius_inner_sub_chanCirculant_circulant (A : Matrix (Fin n) (Fin n) 𝕜)
    (w : Fin n → 𝕜) : ⟪A - chanCirculant A, _root_.Matrix.circulant w⟫_𝕜 = 0 := by
  rw [inner_sub_left, frobenius_inner_chanCirculant_circulant, sub_self]

/-- `A - chanCirculant A` is Frobenius-orthogonal on the left to `circulantSubmodule 𝕜 n`. -/
theorem frobenius_inner_sub_chanCirculant_of_mem (A : Matrix (Fin n) (Fin n) 𝕜)
    {C : Matrix (Fin n) (Fin n) 𝕜} (hC : C ∈ circulantSubmodule 𝕜 n) :
    ⟪A - chanCirculant A, C⟫_𝕜 = 0 := by
  rcases hC with ⟨w, rfl⟩
  exact frobenius_inner_sub_chanCirculant_circulant A w

/-- `A - chanCirculant A` is Frobenius-orthogonal on the right to `circulantSubmodule 𝕜 n`. -/
theorem frobenius_inner_of_mem_sub_chanCirculant (A : Matrix (Fin n) (Fin n) 𝕜)
    {C : Matrix (Fin n) (Fin n) 𝕜} (hC : C ∈ circulantSubmodule 𝕜 n) :
    ⟪C, A - chanCirculant A⟫_𝕜 = 0 :=
  inner_eq_zero_symm.mp (frobenius_inner_sub_chanCirculant_of_mem A hC)

/-- **Pythagorean Frobenius identity** over `circulantSubmodule 𝕜 n`. -/
theorem frobenius_norm_sub_sq_of_mem_circulantSubmodule (A : Matrix (Fin n) (Fin n) 𝕜)
    {C : Matrix (Fin n) (Fin n) 𝕜} (hC : C ∈ circulantSubmodule 𝕜 n) :
    ‖A - C‖ ^ 2 = ‖A - chanCirculant A‖ ^ 2 + ‖chanCirculant A - C‖ ^ 2 := by
  have hsplit : A - C = (A - chanCirculant A) + (chanCirculant A - C) := by abel
  have hmem : chanCirculant A - C ∈ circulantSubmodule 𝕜 n :=
    (circulantSubmodule 𝕜 n).sub_mem (chanCirculant_mem_circulantSubmodule A) hC
  rw [hsplit, sq, sq, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (A - chanCirculant A)
      (chanCirculant A - C) (frobenius_inner_sub_chanCirculant_of_mem A hmem)]

/-- **Pythagorean Frobenius identity** for `Matrix.circulant w`. -/
theorem frobenius_norm_sub_circulant_sq (A : Matrix (Fin n) (Fin n) 𝕜) (w : Fin n → 𝕜) :
    ‖A - _root_.Matrix.circulant w‖ ^ 2 =
      ‖A - chanCirculant A‖ ^ 2 + ‖chanCirculant A - _root_.Matrix.circulant w‖ ^ 2 :=
  frobenius_norm_sub_sq_of_mem_circulantSubmodule A (circulant_mem_circulantSubmodule w)

/-- **Orthogonal Frobenius norm decomposition**: `‖A‖ ^ 2 = ‖chanCirculant A‖ ^ 2 +
‖A - chanCirculant A‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_chanCirculant_add_sub (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖A‖ ^ 2 = ‖chanCirculant A‖ ^ 2 + ‖A - chanCirculant A‖ ^ 2 := by
  simpa only [sub_zero, add_comm] using
    frobenius_norm_sub_sq_of_mem_circulantSubmodule A (circulantSubmodule 𝕜 n).zero_mem

/-- **Frobenius contraction**: `‖chanCirculant A‖ ≤ ‖A‖`. -/
theorem frobenius_norm_chanCirculant_le (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖chanCirculant A‖ ≤ ‖A‖ := by
  have hsq : ‖chanCirculant A‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_chanCirculant_add_sub A]
    linarith [sq_nonneg ‖A - chanCirculant A‖]
  nlinarith [norm_nonneg (chanCirculant A), norm_nonneg A]

/-- `‖chanCirculant A‖ = ‖A‖` holds in the Frobenius norm iff `A ∈ circulantSubmodule 𝕜 n`. -/
theorem frobenius_norm_chanCirculant_eq_iff (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖chanCirculant A‖ = ‖A‖ ↔ A ∈ circulantSubmodule 𝕜 n := by
  refine ⟨fun heq ↦ ?_, fun hA ↦ by rw [chanCirculant_eq_self_of_mem_circulantSubmodule hA]⟩
  have hsq := frobenius_norm_sq_eq_chanCirculant_add_sub A
  rw [heq] at hsq
  have hsub : A - chanCirculant A = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  exact chanCirculant_eq_self_iff.mp (sub_eq_zero.mp hsub).symm

/-- Every `C ∈ circulantSubmodule 𝕜 n` satisfies `‖A - chanCirculant A‖ ≤ ‖A - C‖`. -/
theorem frobenius_norm_sub_chanCirculant_le_of_mem (A : Matrix (Fin n) (Fin n) 𝕜)
    {C : Matrix (Fin n) (Fin n) 𝕜} (hC : C ∈ circulantSubmodule 𝕜 n) :
    ‖A - chanCirculant A‖ ≤ ‖A - C‖ := by
  have hsq : ‖A - chanCirculant A‖ ^ 2 ≤ ‖A - C‖ ^ 2 := by
    rw [frobenius_norm_sub_sq_of_mem_circulantSubmodule A hC]
    linarith [sq_nonneg ‖chanCirculant A - C‖]
  nlinarith [norm_nonneg (A - chanCirculant A), norm_nonneg (A - C)]

/-- **Global Frobenius optimality**: `‖A - chanCirculant A‖` is the least element of
`(fun C ↦ ‖A - C‖) '' circulantSubmodule 𝕜 n`. -/
theorem isLeast_frobenius_norm_sub_chanCirculant (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsLeast ((fun C ↦ ‖A - C‖) '' (circulantSubmodule 𝕜 n : Set (Matrix (Fin n) (Fin n) 𝕜)))
      ‖A - chanCirculant A‖ :=
  ⟨⟨chanCirculant A, chanCirculant_mem_circulantSubmodule A, rfl⟩,
    by rintro _ ⟨C, hC, rfl⟩; exact frobenius_norm_sub_chanCirculant_le_of_mem A hC⟩

/-- **Uniqueness of the optimal Frobenius circulant preconditioner**: for
`C ∈ circulantSubmodule 𝕜 n`, `‖A - C‖ ≤ ‖A - chanCirculant A‖ ↔ C = chanCirculant A`. -/
theorem frobenius_norm_sub_le_chanCirculant_iff (A : Matrix (Fin n) (Fin n) 𝕜)
    {C : Matrix (Fin n) (Fin n) 𝕜} (hC : C ∈ circulantSubmodule 𝕜 n) :
    ‖A - C‖ ≤ ‖A - chanCirculant A‖ ↔ C = chanCirculant A := by
  refine ⟨fun hle ↦ ?_, fun h ↦ by rw [h]⟩
  have heq : ‖A - C‖ = ‖A - chanCirculant A‖ :=
    le_antisymm hle (frobenius_norm_sub_chanCirculant_le_of_mem A hC)
  have hpyth := frobenius_norm_sub_sq_of_mem_circulantSubmodule A hC
  rw [heq] at hpyth
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))).symm

/-- For `C ∈ circulantSubmodule 𝕜 n`, `‖A - C‖ = ‖A - chanCirculant A‖ ↔ C = chanCirculant A`. -/
theorem frobenius_norm_sub_eq_chanCirculant_iff (A : Matrix (Fin n) (Fin n) 𝕜)
    {C : Matrix (Fin n) (Fin n) 𝕜} (hC : C ∈ circulantSubmodule 𝕜 n) :
    ‖A - C‖ = ‖A - chanCirculant A‖ ↔ C = chanCirculant A :=
  ⟨fun h ↦ (frobenius_norm_sub_le_chanCirculant_iff A hC).mp h.le, fun h ↦ by rw [h]⟩

end FrobeniusOptimality

/-! ### 4. Toeplitz formula, cyclic shift averaging, positivity, and Tikhonov damping -/

section ToeplitzFormula

/-- **Chan's explicit two-term Toeplitz weight formula**: for any `toeplitz n t` over a field `K`
with `(n : K) ≠ 0` and `k : Fin n`, `chanCirculantVec (toeplitz n t) k = ((n - k) / n) * t (-k) +
(k / n) * t (n - k)`. -/
theorem chanCirculantVec_toeplitz {K : Type*} [Field K] {n : ℕ} [NeZero (n : K)]
    (t : ℤ → K) (k : Fin n) :
    chanCirculantVec (toeplitz n t) k =
      ((n - (k : ℕ) : ℕ) : K) / (n : K) * t (-(k : ℤ)) +
        ((k : ℕ) : K) / (n : K) * t ((n : ℤ) - (k : ℤ)) := by
  -- Step 1: Partition `Fin n` into non-wrapping indices `S₁` and wrap-around indices `S₂`.
  have hn : (n : K) ≠ 0 := NeZero.ne (n : K)
  have hk_lt : (k : ℕ) < n := k.isLt
  apply mul_left_cancel₀ hn
  rw [chanCirculantVec_apply, mul_inv_cancel_left₀ hn, mul_add,
    ← mul_assoc (n : K) _ (t _), ← mul_assoc (n : K) _ (t _),
    mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn]
  set S₁ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < n - (k : ℕ)
  set S₂ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ¬ (j : ℕ) < n - (k : ℕ)
  have hsplit : ∑ j : Fin n, toeplitz n t (k + j) j =
      (∑ j ∈ S₁, toeplitz n t (k + j) j) + ∑ j ∈ S₂, toeplitz n t (k + j) j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ (j : ℕ) < n - (k : ℕ))
      (fun j ↦ toeplitz n t (k + j) j)).symm
  -- Step 2: Evaluate `toeplitz n t (k + j) j` as a constant on each piece.
  have hS₁_val : ∀ j ∈ S₁, toeplitz n t (k + j) j = t (-(k : ℤ)) := fun j hj ↦ by
    have hj_lt : (j : ℕ) < n - (k : ℕ) := (Finset.mem_filter.mp hj).2
    have hval : ((k + j : Fin n) : ℕ) = (k : ℕ) + (j : ℕ) := by
      rw [Fin.val_add_eq_ite, ite_eq_right (by omega)]
    rw [toeplitz_apply]; congr 1; push_cast [hval]; ring
  have hS₂_val : ∀ j ∈ S₂, toeplitz n t (k + j) j = t ((n : ℤ) - (k : ℤ)) := fun j hj ↦ by
    have hj_ge : ¬ (j : ℕ) < n - (k : ℕ) := (Finset.mem_filter.mp hj).2
    have hadd_ge : n ≤ (k : ℕ) + (j : ℕ) := by omega
    have hval : ((k + j : Fin n) : ℕ) = (k : ℕ) + (j : ℕ) - n := by
      rw [Fin.val_add_eq_ite, ite_eq_left hadd_ge]
    have hcast : (((k + j : Fin n) : ℕ) : ℤ) = (k : ℤ) + (j : ℤ) - (n : ℤ) := by
      rw [hval, Int.ofNat_sub hadd_ge]; push_cast; rfl
    rw [toeplitz_apply]; congr 1; omega
  -- Step 3: Compute `S₁.card = n - k` and `S₂.card = k` and combine.
  have hcard₁ : S₁.card = n - (k : ℕ) := by
    have hbij : S₁.image Fin.val = Finset.range (n - (k : ℕ)) := by
      ext m
      simp only [S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injective S₁ Fin.val_injective, hbij, Finset.card_range]
  have hcard₂ : S₂.card = (k : ℕ) := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j : Fin n ↦ (j : ℕ) < n - (k : ℕ))
    rw [Finset.card_univ, Fintype.card_fin] at htot
    change S₁.card + S₂.card = n at htot
    omega
  rw [hsplit, Finset.sum_congr rfl hS₁_val, Finset.sum_congr rfl hS₂_val,
    Finset.sum_const, Finset.sum_const, hcard₁, hcard₂, nsmul_eq_mul, nsmul_eq_mul]

/-- Over a characteristic-zero field and `n > 0`, `chanCirculantVec (toeplitz n t) 0 = t 0`. -/
@[grind =]
theorem chanCirculantVec_toeplitz_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    (t : ℤ → K) : chanCirculantVec (toeplitz n t) 0 = t 0 := by
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [chanCirculantVec_toeplitz]
  simp [hn]

/-- Over a characteristic-zero field and `n > 0`, every diagonal entry of
`chanCirculant (toeplitz n t)` equals `t 0`. -/
theorem chanCirculant_toeplitz_diag {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    (t : ℤ → K) (i : Fin n) : chanCirculant (toeplitz n t) i i = t 0 := by
  rw [chanCirculant_apply_eq_chanCirculantVec, sub_self, chanCirculantVec_toeplitz_zero]

end ToeplitzFormula

section CyclicShiftAveraging

/-- The `n × n` cyclic down-shift permutation matrix `P_s = Matrix.circulant (Pi.single s 1)`. -/
@[expose] def cyclicShiftMatrix (R : Type*) [Zero R] [One R] {n : ℕ} (s : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  _root_.Matrix.circulant (Pi.single s 1)

/-- Definitional formula for `PaperLib.Matrix.cyclicShiftMatrix`. -/
theorem cyclicShiftMatrix_def (R : Type*) [Zero R] [One R] {n : ℕ} (s : Fin n) :
    cyclicShiftMatrix R s = _root_.Matrix.circulant (Pi.single s 1) := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.cyclicShiftMatrix`. -/
@[simp, grind =]
theorem cyclicShiftMatrix_apply {R : Type*} [Zero R] [One R] {n : ℕ} (s i j : Fin n) :
    cyclicShiftMatrix R s i j = if i - j = s then 1 else 0 := by
  simp [cyclicShiftMatrix, Pi.single_apply, eq_comm]

/-- Every cyclic shift matrix `cyclicShiftMatrix R s` belongs to `circulantSubmodule R n`. -/
theorem cyclicShiftMatrix_mem_circulantSubmodule {R : Type*} [Semiring R] {n : ℕ} (s : Fin n) :
    cyclicShiftMatrix R s ∈ circulantSubmodule R n := ⟨Pi.single s 1, rfl⟩

/-- Left unitarity: `(cyclicShiftMatrix R s)ᴴ * cyclicShiftMatrix R s = 1`. -/
@[simp, grind =]
theorem conjTranspose_cyclicShiftMatrix_mul_self {R : Type*} [Semiring R] [StarRing R]
    {n : ℕ} [NeZero n] (s : Fin n) : (cyclicShiftMatrix R s)ᴴ * cyclicShiftMatrix R s = 1 := by
  ext i j
  rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (s + i)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show s + i - j ≠ s from fun h ↦ hij (add_left_cancel (eq_add_of_sub_eq h))]
  · exact fun k _ hk ↦ by simp [show k - i ≠ s from fun h ↦ hk (eq_add_of_sub_eq h)]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Right unitarity: `cyclicShiftMatrix R s * (cyclicShiftMatrix R s)ᴴ = 1`. -/
@[simp, grind =]
theorem cyclicShiftMatrix_mul_conjTranspose_self {R : Type*} [Semiring R] [StarRing R]
    {n : ℕ} [NeZero n] (s : Fin n) : cyclicShiftMatrix R s * (cyclicShiftMatrix R s)ᴴ = 1 := by
  ext i j
  rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (i - s)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : j - (i - s) ≠ s := fun h ↦ hij (by
        have h' : j = s + (i - s) := eq_add_of_sub_eq h
        rw [add_sub_cancel] at h'
        exact h'.symm)
      simp [hij, hne]
  · intro k _ hk
    simp [show i - k ≠ s from fun h ↦ hk (by
      have h' : i = s + k := eq_add_of_sub_eq h
      rw [h', add_sub_cancel_left])]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Multiplication by `cyclicShiftMatrix R s` on vectors is injective. -/
theorem cyclicShiftMatrix_mulVec_injective {R : Type*} [Semiring R] [StarRing R]
    {n : ℕ} [NeZero n] (s : Fin n) : Function.Injective (cyclicShiftMatrix R s).mulVec :=
  fun _ _ hxy ↦ by
    have h := congrArg (cyclicShiftMatrix R s)ᴴ.mulVec hxy
    simpa only [mulVec_mulVec, conjTranspose_cyclicShiftMatrix_mul_self, one_mulVec] using h

/-- Entrywise cyclic shift congruence:
`((cyclicShiftMatrix R s)ᴴ * A * cyclicShiftMatrix R s) i j = A (s + i) (s + j)`. -/
@[simp, grind =]
theorem conjTranspose_cyclicShiftMatrix_mul_mul_apply {R : Type*} [Semiring R] [StarRing R]
    {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) R) (s i j : Fin n) :
    ((cyclicShiftMatrix R s)ᴴ * A * cyclicShiftMatrix R s) i j = A (s + i) (s + j) := by
  rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (s + j)]
  · simp only [cyclicShiftMatrix_apply, add_sub_cancel_right, ↓reduceIte, mul_one,
      _root_.Matrix.mul_apply]
    rw [Finset.sum_eq_single (s + i)]
    · simp
    · exact fun k _ hk ↦ by simp [show k - i ≠ s from fun h ↦ hk (eq_add_of_sub_eq h)]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · exact fun k _ hk ↦ by simp [show k - j ≠ s from fun h ↦ hk (eq_add_of_sub_eq h)]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- **Unitary cyclic shift averaging representation**: for `n > 0` over any star-field `K` with
`(n : K) ≠ 0`, `chanCirculant A = (n : K)⁻¹ • ∑ s : Fin n, (cyclicShiftMatrix K s)ᴴ * A *
cyclicShiftMatrix K s`. -/
theorem chanCirculant_eq_smul_sum_cyclicShiftMatrix {K : Type*} [Field K] [StarRing K]
    {n : ℕ} [NeZero n] [NeZero (n : K)] (A : Matrix (Fin n) (Fin n) K) :
    chanCirculant A =
      (n : K)⁻¹ • ∑ s : Fin n, (cyclicShiftMatrix K s)ᴴ * A * cyclicShiftMatrix K s := by
  have hn : (n : K) ≠ 0 := NeZero.ne (n : K)
  ext i j
  apply mul_left_cancel₀ hn
  simp only [chanCirculant_apply, _root_.Matrix.smul_apply, _root_.Matrix.sum_apply,
    conjTranspose_cyclicShiftMatrix_mul_mul_apply, smul_eq_mul, mul_inv_cancel_left₀ hn]
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun l ↦ ?_
  simp only [Equiv.subRight_apply]
  congr 1 <;> abel

end CyclicShiftAveraging

section PosDefAndTikhonov
open scoped ComplexOrder MatrixOrder

/-- **Positive-semidefiniteness preservation**: over `𝕜` (`ℝ` or `ℂ`) with `n > 0`, `A.PosSemidef`
implies `(chanCirculant A).PosSemidef`. -/
theorem PosSemidef.chanCirculant {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) : (chanCirculant A).PosSemidef := by
  rw [chanCirculant_eq_smul_sum_cyclicShiftMatrix]
  have hcast : ((n : 𝕜)⁻¹) • ∑ s : Fin n, (cyclicShiftMatrix 𝕜 s)ᴴ * A * cyclicShiftMatrix 𝕜 s =
      ((n : ℝ)⁻¹ : ℝ) • ∑ s : Fin n, (cyclicShiftMatrix 𝕜 s)ᴴ * A * cyclicShiftMatrix 𝕜 s := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    push_cast
    rfl
  rw [hcast]
  exact (posSemidef_sum Finset.univ fun s _ ↦
    hA.conjTranspose_mul_mul_same (cyclicShiftMatrix 𝕜 s)).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- **Loewner order monotonicity**: for `n > 0`, `A ≤ B` implies `chanCirculant A ≤
chanCirculant B`. -/
@[gcongr]
theorem chanCirculant_mono {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hAB : A ≤ B) : chanCirculant A ≤ chanCirculant B := by
  rw [_root_.Matrix.le_iff, ← chanCirculant_sub]
  exact PosSemidef.chanCirculant (_root_.Matrix.le_iff.mp hAB)

/-- **Positive-definiteness preservation**: over `𝕜` (`ℝ` or `ℂ`) with `n > 0`, `A.PosDef` implies
`(chanCirculant A).PosDef`. -/
theorem PosDef.chanCirculant {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) :
    (PaperLib.Matrix.chanCirculant A).PosDef := by
  rw [chanCirculant_eq_smul_sum_cyclicShiftMatrix]
  have hcast : ((n : 𝕜)⁻¹) • ∑ s : Fin n, (cyclicShiftMatrix 𝕜 s)ᴴ * A * cyclicShiftMatrix 𝕜 s =
      ((n : ℝ)⁻¹ : ℝ) • ∑ s : Fin n, (cyclicShiftMatrix 𝕜 s)ᴴ * A * cyclicShiftMatrix 𝕜 s := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    push_cast
    rfl
  rw [hcast]
  exact (posDef_sum Finset.univ_nonempty fun s _ ↦
    hA.conjTranspose_mul_mul_same (cyclicShiftMatrix_mulVec_injective s)).smul
    (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))

/-- Over `𝕜` (`ℝ` or `ℂ`) with `n > 0`, `A.PosDef` implies `IsUnit (chanCirculant A)`. -/
theorem PosDef.isUnit_chanCirculant {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) : IsUnit (PaperLib.Matrix.chanCirculant A) :=
  (PosDef.chanCirculant hA).isUnit

/-- `(chanCirculant A)ᴴ * chanCirculant A + μ • 1` lies in `circulantSubmodule 𝕜 n`. -/
theorem chanCirculant_gram_add_smul_one_mem_circulantSubmodule {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (μ : ℝ) :
    (chanCirculant A)ᴴ * chanCirculant A + μ • (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
      circulantSubmodule 𝕜 n := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact (circulantSubmodule 𝕜 n).add_mem
    (mul_mem_circulantSubmodule
      (conjTranspose_mem_circulantSubmodule (chanCirculant_mem_circulantSubmodule A))
      (chanCirculant_mem_circulantSubmodule A))
    ((circulantSubmodule 𝕜 n).smul_mem (μ : 𝕜) (one_mem_circulantSubmodule 𝕜 n))

/-- **Unconditional positive definiteness of the Tikhonov-damped normal circulant preconditioner**
`(chanCirculant A)ᴴ * chanCirculant A + (α ^ 2 : ℝ) • 1` for `α ≠ 0`. -/
theorem posDef_conjTranspose_chanCirculant_mul_self_add_sq_smul_one {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) {α : ℝ} (hα : α ≠ 0) :
    ((chanCirculant A)ᴴ * chanCirculant A + (α ^ 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) 𝕜)).PosDef :=
  _root_.Matrix.PosDef.posSemidef_add (posSemidef_conjTranspose_mul_self (chanCirculant A))
    (_root_.Matrix.PosDef.one.smul (sq_pos_of_ne_zero hα))

/-- The Tikhonov-damped normal circulant preconditioner is invertible (`IsUnit`) for `α ≠ 0`. -/
theorem isUnit_conjTranspose_chanCirculant_mul_self_add_sq_smul_one {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) {α : ℝ} (hα : α ≠ 0) :
    IsUnit ((chanCirculant A)ᴴ * chanCirculant A +
      (α ^ 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) 𝕜)) :=
  (posDef_conjTranspose_chanCirculant_mul_self_add_sq_smul_one A hα).isUnit

end PosDefAndTikhonov

/-! ### 5. Dimension-`2` separation and optimality witnesses (Private) -/

section Witnesses
open scoped Matrix.Norms.Frobenius

private theorem chanCirculant_fin2_noncirculant_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsToeplitz ∧ A ∉ circulantSubmodule ℝ 2 ∧ chanCirculant A ≠ A ∧
      ‖chanCirculant A‖ < ‖A‖ ∧ ‖A - chanCirculant A‖ < ‖A - 1‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := toeplitz 2 (fun d ↦ if d = 1 then (2 : ℝ) else 0)
  have hnot_mem : A ∉ circulantSubmodule ℝ 2 := fun hmem ↦ by
    have h01 := congrFun (congrFun (mem_circulantSubmodule_iff_circulant_col_zero.mp hmem) 0) 1
    simp [A, toeplitz_apply] at h01
  refine ⟨A, isToeplitz_toeplitz 2 _, hnot_mem,
    fun heq ↦ hnot_mem (chanCirculant_eq_self_iff.mp heq),
    lt_of_le_of_ne (frobenius_norm_chanCirculant_le A)
      fun heq ↦ hnot_mem ((frobenius_norm_chanCirculant_eq_iff A).mp heq), ?_⟩
  have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ circulantSubmodule ℝ 2 :=
    one_mem_circulantSubmodule ℝ 2
  refine lt_of_le_of_ne (frobenius_norm_sub_chanCirculant_le_of_mem A h1_mem) fun heq ↦ ?_
  have h1_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) = chanCirculant A :=
    (frobenius_norm_sub_eq_chanCirculant_iff A h1_mem).mp heq.symm
  have h00 := congrFun (congrFun h1_eq 0) 0
  rw [_root_.Matrix.one_apply_eq, chanCirculant_toeplitz_diag] at h00
  norm_num at h00

private theorem chanCirculant_fin2_circulant_posDef_witness :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ,
      C ∈ circulantSubmodule ℝ 2 ∧ chanCirculant C = C ∧ C.PosDef ∧ ∀ c : ℝ, C ≠ c • 1 := by
  let v : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 else 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.circulant v
  refine ⟨C, circulant_mem_circulantSubmodule v, chanCirculant_circulant v, ?_, ?_⟩
  · refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [isHermitian_iff_isSymm, _root_.Matrix.Fin.circulant_isSymm_iff]
      intro i
      fin_cases i <;> rfl
    · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i
        fin_cases i <;> simp [h]
      have hexpand : star x ⬝ᵥ (C *ᵥ x) = 2 * (x 0) ^ 2 + 2 * (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
        simp [C, v, mulVec, dotProduct, Fin.sum_univ_two]
        ring
      rw [hexpand]
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  · intro c hc
    have h10 := congrFun (congrFun hc 1) 0
    simp [C, v] at h10

private theorem chanCirculant_fin2_diagonal_posDef_witness :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.PosDef ∧ B ∉ circulantSubmodule ℝ 2 ∧ chanCirculant B = (2 : ℝ) • 1 ∧
      (chanCirculant B).PosDef := by
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hB_pos : B.PosDef := _root_.Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [d]
  refine ⟨B, hB_pos, ?_, ?_, PosDef.chanCirculant hB_pos⟩
  · intro hmem
    have h11 := congrFun (congrFun (mem_circulantSubmodule_iff_circulant_col_zero.mp hmem) 1) 1
    simp [B, d] at h11
  · rw [chanCirculant_diagonal]
    congr 1
    simp [d, Fin.sum_univ_two]
    norm_num

end Witnesses

end PaperLib.Matrix
