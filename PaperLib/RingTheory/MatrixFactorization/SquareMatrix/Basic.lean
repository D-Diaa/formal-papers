module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Square-Matrix Factorizations, Adjugate Factorizations, and Determinant Divisibility

This module defines square-matrix factorizations `(A, B)` of a potential `w : S` via the predicate
`Matrix.IsFactorization w A B` (`A * B = w • 1 ∧ B * A = w • 1`) over a semiring `S`, develops
its structural closure operations, proves Eisenbud's one-sided non-zerodivisor criterion together
with its zerodivisor counterexample, and establishes determinant multiplicativity, universal
Cramer--adjugate factorizations, prime/UFD determinant classifications, and the rank-two quadric
cone matrix factorization.

## Main declarations

* `Matrix.IsFactorization`: predicate `A * B = w • 1 ∧ B * A = w • 1` over `[Semiring S]`,
  with `Matrix.isFactorization_one_left`, `Matrix.isFactorization_one_right`,
  `Matrix.IsFactorization.symm`, `Matrix.isFactorization_comm`, `Matrix.IsFactorization.map`,
  `Matrix.IsFactorization.reindex`, `Matrix.IsFactorization.fromBlocks_zero`,
  `Matrix.IsFactorization.neg`, `Matrix.IsFactorization.neg_left`,
  `Matrix.IsFactorization.neg_right`, `Matrix.IsFactorization.transpose`,
  `Matrix.IsFactorization.transpose_symm`, and `Matrix.IsFactorization.conj_units`.
* `Matrix.isFactorization_iff_mul_eq_smul_one`,
  `Matrix.isFactorization_iff_mul_eq_smul_one_comm`,
  `Matrix.exists_mul_eq_zero_smul_one_and_not_isFactorization`.
* `Matrix.IsFactorization.det_mul_det`, `Matrix.IsFactorization.det_left_dvd_pow`,
  `Matrix.IsFactorization.det_right_dvd_pow`,
  `Matrix.IsFactorization.det_left_mem_nonZeroDivisors`,
  `Matrix.IsFactorization.det_right_mem_nonZeroDivisors`,
  `Matrix.IsFactorization.mulVecLin_left_injective`,
  `Matrix.IsFactorization.mulVecLin_right_injective`, `Matrix.isFactorization_adjugate`,
  `Matrix.isFactorization_adjugate_symm`,
  `Matrix.IsFactorization.exists_det_eq_unit_mul_pow_of_prime`,
  `Matrix.IsFactorization.exists_det_eq_unit_mul_pow_of_irreducible`.
* `Matrix.quadricMatrixA`, `Matrix.quadricMatrixB`, `Matrix.isFactorization_quadricMatrix`,
  `Matrix.det_quadricMatrixA`, `Matrix.det_quadricMatrixB`,
  `Matrix.not_isUnit_det_quadricMatrixA`, `Matrix.not_isUnit_det_quadricMatrixB`.
-/

public section

namespace Matrix

section Semiring

variable {S : Type*} [Semiring S] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An ordered pair of `ι × ι` matrices `(A, B)` over a semiring `S` is a square-matrix
factorization of `w : S` if both products `A * B` and `B * A` equal `w • 1`. -/
def IsFactorization (w : S) (A B : Matrix ι ι S) : Prop :=
  A * B = w • 1 ∧ B * A = w • 1

/-- Definitional equation for `Matrix.IsFactorization`. -/
theorem isFactorization_def (w : S) (A B : Matrix ι ι S) :
    IsFactorization w A B = (A * B = w • 1 ∧ B * A = w • 1) := (rfl)

/-- A pair `(A, B)` satisfies `IsFactorization w A B` iff `A * B = w • 1` and `B * A = w • 1`. -/
@[simp, grind =] theorem isFactorization_iff {w : S} {A B : Matrix ι ι S} :
    IsFactorization w A B ↔ A * B = w • 1 ∧ B * A = w • 1 := Iff.rfl

/-- Forward product identity `A * B = w • 1` extracted from `IsFactorization w A B`. -/
theorem IsFactorization.mul_eq_smul_one {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) : A * B = w • 1 := h.1

/-- Reverse product identity `B * A = w • 1` extracted from `IsFactorization w A B`. -/
theorem IsFactorization.mul_eq_smul_one_symm {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) : B * A = w • 1 := h.2

/-- Vector-action identity `A *ᵥ (B *ᵥ x) = w • x` for `IsFactorization w A B`. -/
theorem IsFactorization.mulVec_mulVec {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) (x : ι → S) : A *ᵥ (B *ᵥ x) = w • x := by
  rw [Matrix.mulVec_mulVec, h.mul_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Reverse vector-action identity `B *ᵥ (A *ᵥ x) = w • x` for `IsFactorization w A B`. -/
theorem IsFactorization.mulVec_mulVec_symm {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) (x : ι → S) : B *ᵥ (A *ᵥ x) = w • x := by
  rw [Matrix.mulVec_mulVec, h.mul_eq_smul_one_symm, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Trivial factorization `(1, w • 1)` of `w` over any semiring `S`. -/
theorem isFactorization_one_left (w : S) :
    IsFactorization w (1 : Matrix ι ι S) (w • 1) :=
  ⟨by simp, by simp⟩

/-- Trivial factorization `(w • 1, 1)` of `w` over any semiring `S`. -/
theorem isFactorization_one_right (w : S) :
    IsFactorization w (w • (1 : Matrix ι ι S)) 1 :=
  ⟨by simp, by simp⟩

/-- Swapping the two factors of a square-matrix factorization preserves the potential `w`. -/
theorem IsFactorization.symm {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) : IsFactorization w B A := ⟨h.2, h.1⟩

/-- Symmetry equivalence for `Matrix.IsFactorization`. -/
theorem isFactorization_comm {w : S} {A B : Matrix ι ι S} :
    IsFactorization w A B ↔ IsFactorization w B A :=
  ⟨IsFactorization.symm, IsFactorization.symm⟩

/-- Entrywise image of `IsFactorization w A B` along `φ : S →+* T`. -/
theorem IsFactorization.map {T : Type*} [Semiring T] {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) (φ : S →+* T) :
    IsFactorization (φ w) (A.map φ) (B.map φ) := by
  have h1 : (w • (1 : Matrix ι ι S)).map φ = φ w • (1 : Matrix ι ι T) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  exact ⟨by rw [← Matrix.map_mul, h.mul_eq_smul_one, h1],
    by rw [← Matrix.map_mul, h.mul_eq_smul_one_symm, h1]⟩

/-- Reindexing `IsFactorization w A B` along `e : ι ≃ κ`. -/
theorem IsFactorization.reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    {w : S} {A B : Matrix ι ι S} (h : IsFactorization w A B) (e : ι ≃ κ) :
    IsFactorization w (Matrix.reindex e e A) (Matrix.reindex e e B) :=
  ⟨by simpa [Matrix.reindex_apply, Matrix.submatrix_smul, Matrix.submatrix_one_equiv] using
      congrArg (Matrix.submatrix · e.symm e.symm) h.mul_eq_smul_one,
    by simpa [Matrix.reindex_apply, Matrix.submatrix_smul, Matrix.submatrix_one_equiv] using
      congrArg (Matrix.submatrix · e.symm e.symm) h.mul_eq_smul_one_symm⟩

/-- Block-diagonal sum `(fromBlocks A 0 0 A', fromBlocks B 0 0 B')` of factorizations of `w`. -/
theorem IsFactorization.fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {w : S} {A B : Matrix ι ι S} {A' B' : Matrix κ κ S}
    (h : IsFactorization w A B) (h' : IsFactorization w A' B') :
    IsFactorization w (Matrix.fromBlocks A 0 0 A') (Matrix.fromBlocks B 0 0 B') :=
  ⟨by rw [Matrix.fromBlocks_multiply]; simp [h.mul_eq_smul_one, h'.mul_eq_smul_one,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul],
   by rw [Matrix.fromBlocks_multiply]; simp [h.mul_eq_smul_one_symm, h'.mul_eq_smul_one_symm,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]⟩

end Semiring

section Ring

variable {S : Type*} [Ring S] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Negating both factors `(-A, -B)` preserves the potential `w`. -/
theorem IsFactorization.neg {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) : IsFactorization w (-A) (-B) := by simpa using h

/-- Negating the left factor `(-A, B)` negates the potential to `-w`. -/
theorem IsFactorization.neg_left {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) : IsFactorization (-w) (-A) B :=
  ⟨by rw [Matrix.neg_mul, h.mul_eq_smul_one, neg_smul],
    by rw [Matrix.mul_neg, h.mul_eq_smul_one_symm, neg_smul]⟩

/-- Negating the right factor `(A, -B)` negates the potential to `-w`. -/
theorem IsFactorization.neg_right {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) : IsFactorization (-w) A (-B) :=
  ⟨by rw [Matrix.mul_neg, h.mul_eq_smul_one, neg_smul],
    by rw [Matrix.neg_mul, h.mul_eq_smul_one_symm, neg_smul]⟩

end Ring

section CommSemiring

variable {S : Type*} [CommSemiring S] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transposed factorization `(Aᵀ, Bᵀ)` of `w` over a commutative semiring. -/
theorem IsFactorization.transpose {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) : IsFactorization w Aᵀ Bᵀ :=
  ⟨by rw [← Matrix.transpose_mul, h.mul_eq_smul_one_symm, Matrix.transpose_smul,
        Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, h.mul_eq_smul_one, Matrix.transpose_smul,
        Matrix.transpose_one]⟩

/-- Swapped transposed factorization `(Bᵀ, Aᵀ)` of `w` over a commutative semiring. -/
theorem IsFactorization.transpose_symm {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) : IsFactorization w Bᵀ Aᵀ := h.transpose.symm

/-- Invertible change of basis `(Q * A * P⁻¹, P * B * Q⁻¹)` for `P Q : (Matrix ι ι S)ˣ`. -/
theorem IsFactorization.conj_units {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) (P Q : (Matrix ι ι S)ˣ) :
    IsFactorization w (Q.val * A * P⁻¹.val) (P.val * B * Q⁻¹.val) :=
  ⟨by calc (Q.val * A * P⁻¹.val) * (P.val * B * Q⁻¹.val)
        = Q.val * (A * (P⁻¹.val * P.val) * B) * Q⁻¹.val := by simp [Matrix.mul_assoc]
      _ = w • 1 := by simp [h.mul_eq_smul_one],
   by calc (P.val * B * Q⁻¹.val) * (Q.val * A * P⁻¹.val)
        = P.val * (B * (Q⁻¹.val * Q.val) * A) * P⁻¹.val := by simp [Matrix.mul_assoc]
      _ = w • 1 := by simp [h.mul_eq_smul_one_symm]⟩

end CommSemiring

section CommRing

variable {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Eisenbud's one-sided criterion**: for `w ∈ nonZeroDivisors S`,
`IsFactorization w A B ↔ A * B = w • 1`. -/
theorem isFactorization_iff_mul_eq_smul_one {w : S} (hw : w ∈ nonZeroDivisors S)
    {A B : Matrix ι ι S} : IsFactorization w A B ↔ A * B = w • 1 :=
  ⟨IsFactorization.mul_eq_smul_one, fun h ↦ ⟨h, (Matrix.mul_eq_smul_one_comm hw).mp h⟩⟩

/-- **Eisenbud's one-sided criterion (commuted)**: for `w ∈ nonZeroDivisors S`,
`IsFactorization w A B ↔ B * A = w • 1`. -/
theorem isFactorization_iff_mul_eq_smul_one_comm {w : S} (hw : w ∈ nonZeroDivisors S)
    {A B : Matrix ι ι S} : IsFactorization w A B ↔ B * A = w • 1 :=
  ⟨IsFactorization.mul_eq_smul_one_symm,
    fun h ↦ ⟨(Matrix.mul_eq_smul_one_comm hw).mpr h, h⟩⟩

/-- Product of determinants `A.det * B.det = w ^ Fintype.card ι` for `IsFactorization w A B`. -/
theorem IsFactorization.det_mul_det {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) : A.det * B.det = w ^ Fintype.card ι := by
  rw [← Matrix.det_mul, h.mul_eq_smul_one, Matrix.det_smul, Matrix.det_one, mul_one]

/-- In any square-matrix factorization `(A, B)` of `w`, `A.det` divides `w ^ Fintype.card ι`. -/
theorem IsFactorization.det_left_dvd_pow {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) : A.det ∣ w ^ Fintype.card ι := ⟨B.det, h.det_mul_det.symm⟩

/-- In any square-matrix factorization `(A, B)` of `w`, `B.det` divides `w ^ Fintype.card ι`. -/
theorem IsFactorization.det_right_dvd_pow {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) : B.det ∣ w ^ Fintype.card ι := h.symm.det_left_dvd_pow

/-- When `w ∈ nonZeroDivisors S` and `(A, B)` factors `w`, `A.det` is a non-zerodivisor in `S`. -/
theorem IsFactorization.det_left_mem_nonZeroDivisors {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) (hw : w ∈ nonZeroDivisors S) : A.det ∈ nonZeroDivisors S :=
  (mul_mem_nonZeroDivisors.mp (h.det_mul_det.symm ▸ Submonoid.pow_mem _ hw _)).1

/-- When `w ∈ nonZeroDivisors S` and `(A, B)` factors `w`, `B.det` is a non-zerodivisor in `S`. -/
theorem IsFactorization.det_right_mem_nonZeroDivisors {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) (hw : w ∈ nonZeroDivisors S) : B.det ∈ nonZeroDivisors S :=
  h.symm.det_left_mem_nonZeroDivisors hw

/-- When `w ∈ nonZeroDivisors S` and `(A, B)` factors `w`, `A.mulVecLin` is injective. -/
theorem IsFactorization.mulVecLin_left_injective {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) (hw : w ∈ nonZeroDivisors S) :
    Function.Injective A.mulVecLin := by
  intro x y hxy
  have hwx : w • x = w • y := by
    rw [← h.mulVec_mulVec_symm x, ← h.mulVec_mulVec_symm y]; exact congrArg B.mulVec hxy
  ext i
  have hi : w * (x i - y i) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr (congrFun hwx i)
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hw).1 (x i - y i) hi)

/-- When `w ∈ nonZeroDivisors S` and `(A, B)` factors `w`, `B.mulVecLin` is injective. -/
theorem IsFactorization.mulVecLin_right_injective {w : S} {A B : Matrix ι ι S}
    (h : IsFactorization w A B) (hw : w ∈ nonZeroDivisors S) :
    Function.Injective B.mulVecLin := h.symm.mulVecLin_left_injective hw

/-- **Universal Cramer--adjugate factorization**: `(A, A.adjugate)` factors `A.det`. -/
theorem isFactorization_adjugate (A : Matrix ι ι S) : IsFactorization A.det A A.adjugate :=
  ⟨Matrix.mul_adjugate A, Matrix.adjugate_mul A⟩

/-- **Universal Cramer--adjugate factorization (swapped)**: `(A.adjugate, A)` factors `A.det`. -/
theorem isFactorization_adjugate_symm (A : Matrix ι ι S) : IsFactorization A.det A.adjugate A :=
  (isFactorization_adjugate A).symm

end CommRing

section DomainAndUFD

/-- **Prime Determinant Classification**: over a domain `S`, if `(A, B)` factors a prime `w`,
there exist `k ≤ Fintype.card ι` and `u v : Sˣ` (`u * v = 1`) with `A.det = u * w ^ k`,
`B.det = v * w ^ (Fintype.card ι - k)`, `k = 0 ↔ IsUnit A.det`, and
`k = Fintype.card ι ↔ IsUnit B.det`. -/
theorem IsFactorization.exists_det_eq_unit_mul_pow_of_prime
    {S : Type*} [CommRing S] [IsDomain S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : S} {A B : Matrix ι ι S} (h : IsFactorization w A B) (hw : Prime w) :
    ∃ k ≤ Fintype.card ι, ∃ u v : Sˣ,
      u * v = 1 ∧ A.det = (u : S) * w ^ k ∧ B.det = (v : S) * w ^ (Fintype.card ι - k) ∧
      (k = 0 ↔ IsUnit A.det) ∧ (k = Fintype.card ι ↔ IsUnit B.det) := by
  obtain ⟨k, hk, hAssoc⟩ := (dvd_prime_pow hw (Fintype.card ι)).mp h.det_left_dvd_pow
  obtain ⟨u, hu⟩ := hAssoc.symm
  have hAdet : A.det = (u : S) * w ^ k := by rw [← hu, mul_comm]
  have hBdet : B.det = (u⁻¹ : Sˣ) * w ^ (Fintype.card ι - k) := by
    have hmul : w ^ k * ((u : S) * B.det) = w ^ k * w ^ (Fintype.card ι - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk, ← h.det_mul_det, hAdet]
      ring
    have huB : (u : S) * B.det = w ^ (Fintype.card ι - k) :=
      mul_left_cancel₀ (pow_ne_zero k hw.ne_zero) hmul
    calc B.det = ((u⁻¹ : Sˣ) : S) * ((u : S) * B.det) := by rw [← mul_assoc]; simp
      _ = (u⁻¹ : Sˣ) * w ^ (Fintype.card ι - k) := by rw [huB]
  refine ⟨k, hk, u, u⁻¹, mul_inv_cancel u, hAdet, hBdet, ?_, ?_⟩
  · rw [hAdet, mul_comm, Units.isUnit_mul_units, isUnit_pow_iff_of_not_isUnit hw.not_isUnit,
      eq_comm]
  · rw [hBdet, mul_comm, Units.isUnit_mul_units, isUnit_pow_iff_of_not_isUnit hw.not_isUnit,
      Nat.sub_eq_zero_iff_le]
    exact ⟨fun hkn ↦ hkn ▸ le_rfl, fun hle ↦ le_antisymm hk hle⟩

/-- **Irreducible Determinant Classification over a UFD**: over a UFD `S`, if `(A, B)` factors an
irreducible `w`, there exist `k ≤ Fintype.card ι` and `u v : Sˣ` (`u * v = 1`) with
`A.det = u * w ^ k`, `B.det = v * w ^ (Fintype.card ι - k)`, and the unit characterizations. -/
theorem IsFactorization.exists_det_eq_unit_mul_pow_of_irreducible
    {S : Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : S} {A B : Matrix ι ι S} (h : IsFactorization w A B) (hw : Irreducible w) :
    ∃ k ≤ Fintype.card ι, ∃ u v : Sˣ,
      u * v = 1 ∧ A.det = (u : S) * w ^ k ∧ B.det = (v : S) * w ^ (Fintype.card ι - k) ∧
      (k = 0 ↔ IsUnit A.det) ∧ (k = Fintype.card ι ↔ IsUnit B.det) :=
  h.exists_det_eq_unit_mul_pow_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hw)

end DomainAndUFD

section ExamplesAndWitnesses

/-- Upper-right matrix unit `E₀₁` in `Matrix (Fin 2) (Fin 2) ℤ` for the `w = 0`
counterexample. -/
def zeroDivisorMatrixA : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Lower-right idempotent `E₁₁` in `Matrix (Fin 2) (Fin 2) ℤ` for the `w = 0`
counterexample. -/
def zeroDivisorMatrixB : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Definitional formula for `zeroDivisorMatrixA`. -/
theorem zeroDivisorMatrixA_def :
    zeroDivisorMatrixA =
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℤ) else 0) := (rfl)

/-- Definitional formula for `zeroDivisorMatrixB`. -/
theorem zeroDivisorMatrixB_def :
    zeroDivisorMatrixB =
      Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℤ) else 0) := (rfl)

/-- Entrywise evaluation of `zeroDivisorMatrixA`. -/
@[simp, grind =] theorem zeroDivisorMatrixA_apply (i j : Fin 2) :
    zeroDivisorMatrixA i j = if i = 0 ∧ j = 1 then 1 else 0 := (rfl)

/-- Entrywise evaluation of `zeroDivisorMatrixB`. -/
@[simp, grind =] theorem zeroDivisorMatrixB_apply (i j : Fin 2) :
    zeroDivisorMatrixB i j = if i = 1 ∧ j = 1 then 1 else 0 := (rfl)

/-- In one order, `zeroDivisorMatrixB * zeroDivisorMatrixA = (0 : ℤ) • 1`. -/
theorem zeroDivisorMatrixB_mul_zeroDivisorMatrixA :
    zeroDivisorMatrixB * zeroDivisorMatrixA = (0 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- In the opposite order, `zeroDivisorMatrixA * zeroDivisorMatrixB ≠ 0`. -/
theorem zeroDivisorMatrixA_mul_zeroDivisorMatrixB_ne_zero :
    zeroDivisorMatrixA * zeroDivisorMatrixB ≠ 0 := by
  intro h; have h01 := congrFun (congrFun h 0) 1; simp [Matrix.mul_apply] at h01

/-- `(zeroDivisorMatrixA, zeroDivisorMatrixB)` is not a square-matrix factorization of `0 : ℤ`. -/
theorem not_isFactorization_zeroDivisorMatrix :
    ¬ IsFactorization (0 : ℤ) zeroDivisorMatrixA zeroDivisorMatrixB := by
  rw [isFactorization_iff, zero_smul]
  rintro ⟨hAB, -⟩; exact zeroDivisorMatrixA_mul_zeroDivisorMatrixB_ne_zero hAB

/-- **Failure of one-sided symmetry at zerodivisors**: over `ℤ` at `w = 0`, there exist `2 × 2`
matrices `A` and `B` satisfying `B * A = (0 : ℤ) • 1` while `A * B ≠ 0` and
`¬ Matrix.IsFactorization 0 A B`. -/
theorem exists_mul_eq_zero_smul_one_and_not_isFactorization :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ,
      B * A = (0 : ℤ) • 1 ∧ A * B ≠ 0 ∧ ¬ IsFactorization 0 A B :=
  ⟨zeroDivisorMatrixA, zeroDivisorMatrixB, zeroDivisorMatrixB_mul_zeroDivisorMatrixA,
    zeroDivisorMatrixA_mul_zeroDivisorMatrixB_ne_zero, not_isFactorization_zeroDivisorMatrix⟩

/-- Non-vacuity witness: there exist non-unit `2 × 2` integer matrices factoring `2 : ℤ`. -/
theorem exists_isFactorization_fin_two_int :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ,
      IsFactorization 2 A B ∧ ¬ IsUnit A.det ∧ ¬ IsUnit B.det := by
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 0 else 1)
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 2)
  have hnot2 : ¬ IsUnit (2 : ℤ) := by rw [Int.isUnit_iff]; decide
  refine ⟨A, B, ⟨?_, ?_⟩,
    by simpa [A, Matrix.det_fin_two] using hnot2,
    by simpa [B, Matrix.det_fin_two] using hnot2⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply])

/-- Non-tautology witness: there exist `2 × 2` integer matrices that do not factor `2 : ℤ`. -/
theorem exists_not_isFactorization_fin_two_int :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsFactorization 2 A B := by
  refine ⟨1, 1, ?_⟩
  rw [isFactorization_iff]; rintro ⟨h, -⟩
  have h00 := congrFun (congrFun h 0) 0; simp at h00

/-- Even `2 × 2` factor `((X₀, X₂), (X₂, X₁))` of `X₀ X₁ - X₂²` over
`MvPolynomial (Fin 3) ℤ`. -/
noncomputable def quadricMatrixA : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) ℤ) :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then MvPolynomial.X 0 else MvPolynomial.X 2
    else if j = 0 then MvPolynomial.X 2 else MvPolynomial.X 1

/-- Odd `2 × 2` factor `((X₁, -X₂), (-X₂, X₀))` of `X₀ X₁ - X₂²` over
`MvPolynomial (Fin 3) ℤ`. -/
noncomputable def quadricMatrixB : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) ℤ) :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then MvPolynomial.X 1 else -MvPolynomial.X 2
    else if j = 0 then -MvPolynomial.X 2 else MvPolynomial.X 0

/-- Definitional formula for `quadricMatrixA`. -/
theorem quadricMatrixA_def :
    quadricMatrixA = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then if j = 0 then MvPolynomial.X 0 else MvPolynomial.X 2
      else if j = 0 then MvPolynomial.X 2 else MvPolynomial.X 1) := (rfl)

/-- Definitional formula for `quadricMatrixB`. -/
theorem quadricMatrixB_def :
    quadricMatrixB = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then if j = 0 then MvPolynomial.X 1 else -MvPolynomial.X 2
      else if j = 0 then -MvPolynomial.X 2 else MvPolynomial.X 0) := (rfl)

/-- Entrywise evaluation of `quadricMatrixA`. -/
@[simp, grind =] theorem quadricMatrixA_apply (i j : Fin 2) :
    quadricMatrixA i j = if i = 0 then if j = 0 then MvPolynomial.X 0 else MvPolynomial.X 2
      else if j = 0 then MvPolynomial.X 2 else MvPolynomial.X 1 := (rfl)

/-- Entrywise evaluation of `quadricMatrixB`. -/
@[simp, grind =] theorem quadricMatrixB_apply (i j : Fin 2) :
    quadricMatrixB i j = if i = 0 then if j = 0 then MvPolynomial.X 1 else -MvPolynomial.X 2
      else if j = 0 then -MvPolynomial.X 2 else MvPolynomial.X 0 := (rfl)

/-- `(quadricMatrixA, quadricMatrixB)` is a square-matrix factorization of the quadric cone
potential `X 0 * X 1 - X 2 ^ 2` over `MvPolynomial (Fin 3) ℤ`. -/
theorem isFactorization_quadricMatrix :
    IsFactorization
      (MvPolynomial.X (R := ℤ) (0 : Fin 3) * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2)
      quadricMatrixA quadricMatrixB := by
  refine ⟨?_, ?_⟩ <;>
    (apply Matrix.ext; intro i j;
     fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)

/-- The determinant of `quadricMatrixA` equals `X 0 * X 1 - X 2 ^ 2`. -/
@[simp, grind =] theorem det_quadricMatrixA :
    quadricMatrixA.det =
      MvPolynomial.X (R := ℤ) (0 : Fin 3) * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- The determinant of `quadricMatrixB` equals `X 0 * X 1 - X 2 ^ 2`. -/
@[simp, grind =] theorem det_quadricMatrixB :
    quadricMatrixB.det =
      MvPolynomial.X (R := ℤ) (0 : Fin 3) * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- `quadricMatrixA.det` is not a unit in `MvPolynomial (Fin 3) ℤ`. -/
theorem not_isUnit_det_quadricMatrixA : ¬ IsUnit quadricMatrixA.det := by
  intro hu
  have h0 : IsUnit (MvPolynomial.constantCoeff quadricMatrixA.det) :=
    hu.map MvPolynomial.constantCoeff
  rw [det_quadricMatrixA] at h0; simp at h0

/-- `quadricMatrixB.det` is not a unit in `MvPolynomial (Fin 3) ℤ`. -/
theorem not_isUnit_det_quadricMatrixB : ¬ IsUnit quadricMatrixB.det := by
  rw [det_quadricMatrixB, ← det_quadricMatrixA]; exact not_isUnit_det_quadricMatrixA

end ExamplesAndWitnesses

end Matrix
