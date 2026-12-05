module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Unit-Shift-Invertible Matrices and `GL_n(𝔽₂)` Classification

Theory of square matrices `A : Matrix n n R` such that both `A` and `A - 1` are invertible
(`Matrix.IsUnitShiftInvertible`), with structural closure properties, universal existence for all
`n ≠ 1` over arbitrary rings, and exact classification and cardinalities over `ZMod 2`.

## Main declarations

- General API (`Matrix`): `IsUnitShiftInvertible`, `isUnitShiftInvertible_def`,
  `isUnitShiftInvertible_iff`, `isUnitShiftInvertible_one_sub_iff`,
  `isUnitShiftInvertible_conj_iff`, `isUnitShiftInvertible_reindex_iff`,
  `isUnitShiftInvertible_fromBlocks_iff`, `isUnitShiftInvertible_fromBlocks`,
  `isUnitShiftInvertible_of_isEmpty`, `isUnitShiftInvertible_fin_zero`,
  `not_isUnitShiftInvertible_zero`, `not_isUnitShiftInvertible_one`, `glUnitShiftEquiv`,
  `card_gl_isUnit_sub_one`.
- Ring/field characterizations (`Matrix`): `isUnitShiftInvertible_iff_det`,
  `isUnitShiftInvertible_transpose_iff`, `isUnitShiftInvertible_iff_det_ne_zero`,
  `isUnitShiftInvertible_iff_no_fixed_point`.
- Witnesses & existence (`Matrix`): `unitShiftWitnessTwo`, `unitShiftWitnessThree`,
  `isUnitShiftInvertible_unitShiftWitnessTwo`, `isUnitShiftInvertible_unitShiftWitnessThree`,
  `exists_isUnitShiftInvertible`, `exists_gl_isUnit_sub_one`.
- `ZMod 2` classification & counts (`Matrix`): `not_isUnitShiftInvertible_zmodTwo_fin_one`,
  `exists_isUnitShiftInvertible_zmodTwo_iff`, `exists_gl_isUnit_sub_one_zmodTwo_iff`,
  `card_GL_zmodTwo`, `card_GL_zmodTwo_zero`, `card_GL_zmodTwo_one`, `card_GL_zmodTwo_two`,
  `card_GL_zmodTwo_three`, `isUnitShiftInvertible_fin_two_zmodTwo_iff`,
  `card_gl_isUnit_sub_one_zmodTwo_zero`, `card_gl_isUnit_sub_one_zmodTwo_one`,
  `card_gl_isUnit_sub_one_zmodTwo_two`, `card_gl_isUnit_sub_one_zmodTwo_three`.
-/

open scoped Matrix

namespace Matrix

section Ring

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Ring R]

/-- A square matrix `A : Matrix n n R` is *unit-shift-invertible* if both `A` and `A - 1` are
units in `Matrix n n R`. -/
@[expose]
public def IsUnitShiftInvertible (A : Matrix n n R) : Prop := IsUnit A ∧ IsUnit (A - 1)

/-- Definitional equation for `Matrix.IsUnitShiftInvertible`. -/
public theorem isUnitShiftInvertible_def (A : Matrix n n R) :
    IsUnitShiftInvertible A = (IsUnit A ∧ IsUnit (A - 1)) := rfl

@[simp, grind =]
public theorem isUnitShiftInvertible_iff {A : Matrix n n R} :
    IsUnitShiftInvertible A ↔ IsUnit A ∧ IsUnit (A - 1) := Iff.rfl

/-- Unit-shift invertibility is symmetric under `A ↦ 1 - A`. -/
public theorem isUnitShiftInvertible_one_sub_iff {A : Matrix n n R} :
    IsUnitShiftInvertible (1 - A) ↔ IsUnitShiftInvertible A := by
  have hneg : ∀ M : Matrix n n R, IsUnit (-M) ↔ IsUnit M :=
    fun M ↦ ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  have h1 : (1 - A : Matrix n n R) = -(A - 1) := by abel
  have h2 : (1 - A - 1 : Matrix n n R) = -A := by abel
  rw [isUnitShiftInvertible_iff, isUnitShiftInvertible_iff, h2, h1, hneg, hneg, and_comm]

/-- Unit-shift invertibility is invariant under conjugation by `GL n R`. -/
public theorem isUnitShiftInvertible_conj_iff (P : GL n R) (A : Matrix n n R) :
    IsUnitShiftInvertible (P.1 * A * P⁻¹.1) ↔ IsUnitShiftInvertible A := by
  have hsub : P.1 * A * P⁻¹.1 - 1 = P.1 * (A - 1) * P⁻¹.1 := by
    rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hmul : ∀ M : Matrix n n R, IsUnit (P.1 * M * P⁻¹.1) ↔ IsUnit M := fun M ↦
    ⟨fun h ↦ by simpa [mul_assoc, ← Units.val_mul] using (P⁻¹.isUnit.mul h).mul P.isUnit,
      fun h ↦ (P.isUnit.mul h).mul P⁻¹.isUnit⟩
  rw [isUnitShiftInvertible_iff, isUnitShiftInvertible_iff, hsub, hmul, hmul]

/-- Unit-shift invertibility is invariant under simultaneous row and column reindexing. -/
public theorem isUnitShiftInvertible_reindex_iff (e : m ≃ n) (A : Matrix m m R) :
    IsUnitShiftInvertible (A.reindex e e) ↔ IsUnitShiftInvertible A := by
  let f : Matrix m m R ≃+* Matrix n n R := reindexRingEquiv R e
  have hmap : ∀ M : Matrix m m R, IsUnit (f M) ↔ IsUnit M :=
    fun M ↦ ⟨fun h ↦ by simpa using h.map f.symm.toMonoidHom, fun h ↦ h.map f.toMonoidHom⟩
  change IsUnit (f A) ∧ IsUnit (f A - 1) ↔ IsUnit A ∧ IsUnit (A - 1)
  rw [← map_one f, ← map_sub f, hmap, hmap]

private lemma isUnit_fromBlocks_diag_iff (A : Matrix m m R) (B : Matrix n n R) :
    IsUnit (fromBlocks A 0 0 B) ↔ IsUnit A ∧ IsUnit B := by
  constructor
  · rintro ⟨U, hU⟩
    have hmul : fromBlocks A 0 0 B * U⁻¹.1 = fromBlocks 1 0 0 1 := by
      rw [← hU, Units.mul_inv, fromBlocks_one]
    have hmul' : U⁻¹.1 * fromBlocks A 0 0 B = fromBlocks 1 0 0 1 := by
      rw [← hU, Units.inv_mul, fromBlocks_one]
    rw [← fromBlocks_toBlocks U⁻¹.1, fromBlocks_multiply] at hmul hmul'
    exact ⟨⟨⟨A, U⁻¹.1.toBlocks₁₁,
        by simpa only [toBlocks_fromBlocks₁₁, Matrix.mul_zero, Matrix.zero_mul, add_zero] using
          congr_arg Matrix.toBlocks₁₁ hmul,
        by simpa only [toBlocks_fromBlocks₁₁, Matrix.mul_zero, Matrix.zero_mul, add_zero] using
          congr_arg Matrix.toBlocks₁₁ hmul'⟩, rfl⟩,
      ⟨⟨B, U⁻¹.1.toBlocks₂₂,
        by simpa only [toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul, zero_add] using
          congr_arg Matrix.toBlocks₂₂ hmul,
        by simpa only [toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul, zero_add] using
          congr_arg Matrix.toBlocks₂₂ hmul'⟩, rfl⟩⟩
  · rintro ⟨⟨UA, rfl⟩, ⟨UB, rfl⟩⟩
    refine ⟨⟨fromBlocks UA.1 0 0 UB.1, fromBlocks UA⁻¹.1 0 0 UB⁻¹.1, ?_, ?_⟩, rfl⟩ <;>
      simp [fromBlocks_multiply, ← fromBlocks_one]

/-- `fromBlocks A 0 0 B` is unit-shift-invertible iff both `A` and `B` are. -/
theorem isUnitShiftInvertible_fromBlocks_iff (A : Matrix m m R) (B : Matrix n n R) :
    IsUnitShiftInvertible (fromBlocks A 0 0 B) ↔
      IsUnitShiftInvertible A ∧ IsUnitShiftInvertible B := by
  have hsub : fromBlocks A 0 0 B - 1 = fromBlocks (A - 1) 0 0 (B - 1) := by
    rw [← fromBlocks_one]; ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [isUnitShiftInvertible_iff, hsub, isUnit_fromBlocks_diag_iff, isUnit_fromBlocks_diag_iff,
    isUnitShiftInvertible_iff, isUnitShiftInvertible_iff]; tauto

/-- Block-diagonal composition of unit-shift-invertible matrices. -/
theorem isUnitShiftInvertible_fromBlocks {A : Matrix m m R} {B : Matrix n n R}
    (hA : IsUnitShiftInvertible A) (hB : IsUnitShiftInvertible B) :
    IsUnitShiftInvertible (fromBlocks A 0 0 B) :=
  (isUnitShiftInvertible_fromBlocks_iff A B).2 ⟨hA, hB⟩

/-- Every `0 × 0` matrix is unit-shift-invertible. -/
theorem isUnitShiftInvertible_fin_zero (A : Matrix (Fin 0) (Fin 0) R) :
    IsUnitShiftInvertible A := by
  have h1 : A = 1 := Subsingleton.elim _ _
  have h2 : A - 1 = 1 := Subsingleton.elim _ _
  rw [isUnitShiftInvertible_iff, h2, h1]; exact ⟨isUnit_one, isUnit_one⟩

/-- Over a nontrivial ring and nonempty index type, `0` is not unit-shift-invertible. -/
theorem not_isUnitShiftInvertible_zero [Nonempty n] [Nontrivial R] :
    ¬ IsUnitShiftInvertible (0 : Matrix n n R) := fun h ↦ not_isUnit_zero h.1

/-- Over a nontrivial ring and nonempty index type, `1` is not unit-shift-invertible. -/
theorem not_isUnitShiftInvertible_one [Nonempty n] [Nontrivial R] :
    ¬ IsUnitShiftInvertible (1 : Matrix n n R) := fun h ↦
  not_isUnit_zero (show IsUnit (0 : Matrix n n R) by simpa using h.2)

/-- Equivalence between `{A : GL n R // IsUnit (A.1 - 1)}` and unit-shift-invertible matrices. -/
noncomputable def glUnitShiftEquiv :
    {A : GL n R // IsUnit (A.1 - 1)} ≃ {A : Matrix n n R // IsUnitShiftInvertible A} where
  toFun A := ⟨A.1.1, A.1.isUnit, A.2⟩
  invFun A := ⟨A.2.1.unit, by simpa using A.2.2⟩
  left_inv A := by ext; simp
  right_inv A := by ext; simp

@[simp]
theorem glUnitShiftEquiv_apply (A : {A : GL n R // IsUnit (A.1 - 1)}) :
    (glUnitShiftEquiv A).1 = A.1.1 := rfl

@[simp]
theorem glUnitShiftEquiv_symm_apply (A : {A : Matrix n n R // IsUnitShiftInvertible A}) :
    (glUnitShiftEquiv.symm A).1.1 = A.1 := by simp [glUnitShiftEquiv]

/-- Cardinality of `{A : GL n R // IsUnit (A.1 - 1)}` equals that of unit-shift-invertible
matrices in `Matrix n n R`. -/
theorem card_gl_isUnit_sub_one :
    Nat.card {A : GL n R // IsUnit (A.1 - 1)} =
      Nat.card {A : Matrix n n R // IsUnitShiftInvertible A} :=
  Nat.card_congr glUnitShiftEquiv

end Ring

section CommRingAndField

/-- Determinant characterization of unit-shift invertibility over a commutative ring. -/
theorem isUnitShiftInvertible_iff_det {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} :
    IsUnitShiftInvertible A ↔ IsUnit A.det ∧ IsUnit (A - 1).det := by
  rw [isUnitShiftInvertible_iff, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det]

/-- Unit-shift invertibility over a commutative ring is invariant under transposition. -/
theorem isUnitShiftInvertible_transpose_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} :
    IsUnitShiftInvertible Aᵀ ↔ IsUnitShiftInvertible A := by
  rw [isUnitShiftInvertible_iff_det, isUnitShiftInvertible_iff_det, det_transpose,
    show Aᵀ - 1 = (A - 1)ᵀ by simp, det_transpose]

/-- Determinant nonvanishing characterization of unit-shift invertibility over a field. -/
theorem isUnitShiftInvertible_iff_det_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n K} :
    IsUnitShiftInvertible A ↔ A.det ≠ 0 ∧ (A - 1).det ≠ 0 := by
  rw [isUnitShiftInvertible_iff_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero]

/-- Over a field, `A` is unit-shift-invertible iff `A` is invertible and fixes no nonzero vector. -/
theorem isUnitShiftInvertible_iff_no_fixed_point {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n K} :
    IsUnitShiftInvertible A ↔ IsUnit A ∧ ∀ v : n → K, v ≠ 0 → A.mulVec v ≠ v := by
  rw [isUnitShiftInvertible_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← mulVec_injective_iff_isUnit]
  refine ⟨fun hinj v hv hfix ↦ hv (hinj (by simp [sub_mulVec, hfix])), fun hfix u v huv ↦ ?_⟩
  by_contra hne
  have hsub : (A - 1).mulVec (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hsub
  exact hfix (u - v) (sub_ne_zero.2 hne) hsub

end CommRingAndField

section UniversalWitnesses

/-- Explicit `2 × 2` matrix `[[1, 1], [1, 0]]` over any ring `R`, satisfying `A * (A - 1) = 1`. -/
def unitShiftWitnessTwo (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i.val + j.val ≤ 1 then 1 else 0

/-- Definitional equation for `Matrix.unitShiftWitnessTwo`. -/
theorem unitShiftWitnessTwo_def (R : Type*) [Ring R] :
    unitShiftWitnessTwo R = Matrix.of fun i j ↦ if i.val + j.val ≤ 1 then 1 else 0 := rfl

@[simp, grind =]
theorem unitShiftWitnessTwo_apply (R : Type*) [Ring R] (i j : Fin 2) :
    unitShiftWitnessTwo R i j = if i.val + j.val ≤ 1 then 1 else 0 := rfl

/-- `Matrix.unitShiftWitnessTwo R` is unit-shift-invertible over every ring `R`. -/
theorem isUnitShiftInvertible_unitShiftWitnessTwo (R : Type*) [Ring R] :
    IsUnitShiftInvertible (unitShiftWitnessTwo R) := by
  have h1 : unitShiftWitnessTwo R * (unitShiftWitnessTwo R - 1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (unitShiftWitnessTwo R - 1) * unitShiftWitnessTwo R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨⟨⟨unitShiftWitnessTwo R, unitShiftWitnessTwo R - 1, h1, h2⟩, rfl⟩,
    ⟨⟨unitShiftWitnessTwo R - 1, unitShiftWitnessTwo R, h2, h1⟩, rfl⟩⟩

/-- Explicit `3 × 3` matrix `[[1, 1, 1], [1, 1, 0], [1, 0, 0]]` over any ring `R`. -/
def unitShiftWitnessThree (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if i.val + j.val ≤ 2 then 1 else 0

/-- Definitional equation for `Matrix.unitShiftWitnessThree`. -/
theorem unitShiftWitnessThree_def (R : Type*) [Ring R] :
    unitShiftWitnessThree R = Matrix.of fun i j ↦ if i.val + j.val ≤ 2 then 1 else 0 := rfl

@[simp, grind =]
theorem unitShiftWitnessThree_apply (R : Type*) [Ring R] (i j : Fin 3) :
    unitShiftWitnessThree R i j = if i.val + j.val ≤ 2 then 1 else 0 := rfl

/-- `Matrix.unitShiftWitnessThree R` is unit-shift-invertible over every ring `R`. -/
theorem isUnitShiftInvertible_unitShiftWitnessThree (R : Type*) [Ring R] :
    IsUnitShiftInvertible (unitShiftWitnessThree R) := by
  let B : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j ↦ match i, j with
    | 0, 2 => 1 | 1, 1 => 1 | 1, 2 => -1 | 2, 0 => 1 | 2, 1 => -1 | _, _ => 0
  let C : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1 | 2, 1 => 1 | 2, 2 => -1 | _, _ => 0
  have hAB : unitShiftWitnessThree R * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hBA : B * unitShiftWitnessThree R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hAC : (unitShiftWitnessThree R - 1) * C = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_three]
  have hCA : C * (unitShiftWitnessThree R - 1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨⟨⟨unitShiftWitnessThree R, B, hAB, hBA⟩, rfl⟩,
    ⟨⟨unitShiftWitnessThree R - 1, C, hAC, hCA⟩, rfl⟩⟩

/-- For every ring `R` and `n ≠ 1`, there exists a unit-shift-invertible `n × n` matrix over `R`. -/
theorem exists_isUnitShiftInvertible (R : Type*) [Ring R] {n : ℕ} (hn : n ≠ 1) :
    ∃ A : Matrix (Fin n) (Fin n) R, IsUnitShiftInvertible A := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨1, isUnitShiftInvertible_fin_zero 1⟩
    | 1 => exact absurd rfl hn
    | 2 => exact ⟨unitShiftWitnessTwo R, isUnitShiftInvertible_unitShiftWitnessTwo R⟩
    | 3 => exact ⟨unitShiftWitnessThree R, isUnitShiftInvertible_unitShiftWitnessThree R⟩
    | k + 4 =>
      obtain ⟨A, hA⟩ := ih (k + 2) (by omega) (by omega)
      exact ⟨(fromBlocks A 0 0 (unitShiftWitnessTwo R)).reindex finSumFinEquiv finSumFinEquiv,
        (isUnitShiftInvertible_reindex_iff finSumFinEquiv _).2
          (isUnitShiftInvertible_fromBlocks hA (isUnitShiftInvertible_unitShiftWitnessTwo R))⟩

/-- For every ring `R` and `n ≠ 1`, there exists `A : GL (Fin n) R` with `IsUnit (A.1 - 1)`. -/
theorem exists_gl_isUnit_sub_one (R : Type*) [Ring R] {n : ℕ} (hn : n ≠ 1) :
    ∃ A : GL (Fin n) R, IsUnit (A.1 - 1) := by
  obtain ⟨A, hA⟩ := exists_isUnitShiftInvertible R hn
  exact ⟨(glUnitShiftEquiv.symm ⟨A, hA⟩).1, (glUnitShiftEquiv.symm ⟨A, hA⟩).2⟩

end UniversalWitnesses

section ZModTwo

private lemma zmodTwo_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma zmodTwo_add_eq_zero_iff {x y : ZMod 2} : x + y = 0 ↔ x = y := by
  rcases zmodTwo_cases x with rfl | rfl <;> rcases zmodTwo_cases y with rfl | rfl <;> decide

private lemma zmodTwo_vec_add_eq_zero_iff {k : ℕ} {u v : Fin k → ZMod 2} : u + v = 0 ↔ u = v := by
  simp [funext_iff, zmodTwo_add_eq_zero_iff]

/-- Over `ZMod 2`, no `1 × 1` matrix is unit-shift-invertible. -/
theorem not_isUnitShiftInvertible_zmodTwo_fin_one (A : Matrix (Fin 1) (Fin 1) (ZMod 2)) :
    ¬ IsUnitShiftInvertible A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isUnitShiftInvertible_iff_det_ne_zero, det_fin_one, det_fin_one]
  rcases zmodTwo_cases (A 0 0) with h | h <;> simp [h]

/-- A unit-shift-invertible `n × n` matrix over `ZMod 2` exists iff `n ≠ 1`. -/
theorem exists_isUnitShiftInvertible_zmodTwo_iff (n : ℕ) :
    (∃ A : Matrix (Fin n) (Fin n) (ZMod 2), IsUnitShiftInvertible A) ↔ n ≠ 1 :=
  ⟨fun ⟨A, hA⟩ hn ↦ by subst hn; exact not_isUnitShiftInvertible_zmodTwo_fin_one A hA,
    exists_isUnitShiftInvertible (ZMod 2)⟩

/-- An element `A : GL (Fin n) (ZMod 2)` with `IsUnit (A.1 - 1)` exists iff `n ≠ 1`. -/
theorem exists_gl_isUnit_sub_one_zmodTwo_iff (n : ℕ) :
    (∃ A : GL (Fin n) (ZMod 2), IsUnit (A.1 - 1)) ↔ n ≠ 1 :=
  ⟨fun ⟨A, hA⟩ hn ↦ by subst hn; exact not_isUnitShiftInvertible_zmodTwo_fin_one A.1 ⟨A.isUnit, hA⟩,
    exists_gl_isUnit_sub_one (ZMod 2)⟩

/-- Cardinality formula for `GL (Fin n) (ZMod 2)`. -/
theorem card_GL_zmodTwo (n : ℕ) :
    Nat.card (GL (Fin n) (ZMod 2)) = ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [ZMod.card] using card_GL_field (𝔽 := ZMod 2) n

/-- `|GL_0(𝔽₂)| = 1`. -/
theorem card_GL_zmodTwo_zero : Nat.card (GL (Fin 0) (ZMod 2)) = 1 := by rw [card_GL_zmodTwo]; simp

/-- `|GL_1(𝔽₂)| = 1`. -/
theorem card_GL_zmodTwo_one : Nat.card (GL (Fin 1) (ZMod 2)) = 1 := by rw [card_GL_zmodTwo]; simp

/-- `|GL_2(𝔽₂)| = 6`. -/
theorem card_GL_zmodTwo_two : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
  rw [card_GL_zmodTwo, Fin.prod_univ_two]; norm_num

/-- `|GL_3(𝔽₂)| = 168`. -/
theorem card_GL_zmodTwo_three : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by
  rw [card_GL_zmodTwo, Fin.prod_univ_three]; norm_num

/-- For `n = 0`, the unique element of `GL (Fin 0) (ZMod 2)` satisfies `IsUnit (A.1 - 1)`. -/
theorem card_gl_isUnit_sub_one_zmodTwo_zero :
    Nat.card {A : GL (Fin 0) (ZMod 2) // IsUnit (A.1 - 1)} = 1 := by
  rw [card_gl_isUnit_sub_one]
  have : Unique {A : Matrix (Fin 0) (Fin 0) (ZMod 2) // IsUnitShiftInvertible A} :=
    ⟨⟨⟨1, isUnitShiftInvertible_fin_zero 1⟩⟩, fun x ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_unique

/-- For `n = 1`, no element of `GL (Fin 1) (ZMod 2)` satisfies `IsUnit (A.1 - 1)`. -/
theorem card_gl_isUnit_sub_one_zmodTwo_one :
    Nat.card {A : GL (Fin 1) (ZMod 2) // IsUnit (A.1 - 1)} = 0 := by
  classical
  rw [card_gl_isUnit_sub_one, Nat.card_eq_fintype_card]
  have : IsEmpty {A : Matrix (Fin 1) (Fin 1) (ZMod 2) // IsUnitShiftInvertible A} :=
    ⟨fun x ↦ not_isUnitShiftInvertible_zmodTwo_fin_one x.1 x.2⟩
  exact Fintype.card_eq_zero

/-- Explicit characterization of the two unit-shift-invertible `2 × 2` matrices over `ZMod 2`. -/
theorem isUnitShiftInvertible_fin_two_zmodTwo_iff (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    IsUnitShiftInvertible A ↔
      A = unitShiftWitnessTwo (ZMod 2) ∨ A = 1 - unitShiftWitnessTwo (ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hA
    rw [isUnitShiftInvertible_iff_det_ne_zero, det_fin_two, det_fin_two] at hA
    rcases zmodTwo_cases (A 0 0) with h00 | h00 <;>
      rcases zmodTwo_cases (A 0 1) with h01 | h01 <;>
      rcases zmodTwo_cases (A 1 0) with h10 | h10 <;>
      rcases zmodTwo_cases (A 1 1) with h11 | h11 <;>
      simp [h00, h01, h10, h11] at hA
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · rintro (rfl | rfl)
    · exact isUnitShiftInvertible_unitShiftWitnessTwo (ZMod 2)
    · exact isUnitShiftInvertible_one_sub_iff.2 (isUnitShiftInvertible_unitShiftWitnessTwo (ZMod 2))

/-- There are exactly `2` elements `A ∈ GL (Fin 2) (ZMod 2)` with `IsUnit (A.1 - 1)`. -/
theorem card_gl_isUnit_sub_one_zmodTwo_two :
    Nat.card {A : GL (Fin 2) (ZMod 2) // IsUnit (A.1 - 1)} = 2 := by
  rw [card_gl_isUnit_sub_one]
  have hne : unitShiftWitnessTwo (ZMod 2) ≠ 1 - unitShiftWitnessTwo (ZMod 2) := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp at h00
  let e : Bool ≃ {A : Matrix (Fin 2) (Fin 2) (ZMod 2) // IsUnitShiftInvertible A} :=
    { toFun := fun b ↦ if b then ⟨unitShiftWitnessTwo (ZMod 2),
          isUnitShiftInvertible_unitShiftWitnessTwo (ZMod 2)⟩
        else ⟨1 - unitShiftWitnessTwo (ZMod 2),
          isUnitShiftInvertible_one_sub_iff.2 (isUnitShiftInvertible_unitShiftWitnessTwo (ZMod 2))⟩
      invFun := fun A ↦ decide (A.1 = unitShiftWitnessTwo (ZMod 2))
      left_inv := fun b ↦ by cases b <;> simp [hne.symm]
      right_inv := fun A ↦ by
        rcases (isUnitShiftInvertible_fin_two_zmodTwo_iff A.1).1 A.2 with h | h <;>
          ext <;> simp [h, hne.symm] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private def e0Three : Fin 3 → ZMod 2 := Pi.single 0 1

private lemma e0Three_ne_zero : e0Three ≠ 0 := fun h ↦ by
  have h0 := congr_fun h 0; simp [e0Three] at h0

private def compThree (b : Bool) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => 1 | 1, 0 => 1 | 2, 1 => 1
    | 1, 2 => if b then 1 else 0 | 2, 2 => if b then 0 else 1 | _, _ => 0

private lemma isUnitShiftInvertible_compThree (b : Bool) :
    IsUnitShiftInvertible (compThree b) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isUnitShiftInvertible_iff_det_ne_zero, det_fin_three, det_fin_three]
  cases b <;> simp [compThree]

private def colsThree (v₁ v₂ : Fin 3 → ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ match j with | 0 => e0Three i | 1 => v₁ i | 2 => v₂ i

private lemma colsThree_col_zero (v₁ v₂ : Fin 3 → ZMod 2) : (colsThree v₁ v₂).col 0 = e0Three := rfl

private lemma colsThree_col_one (v₁ v₂ : Fin 3 → ZMod 2) : (colsThree v₁ v₂).col 1 = v₁ := rfl

private lemma colsThree_col_two (v₁ v₂ : Fin 3 → ZMod 2) : (colsThree v₁ v₂).col 2 = v₂ := rfl

private lemma colsThree_mulVec (v₁ v₂ x : Fin 3 → ZMod 2) :
    (colsThree v₁ v₂).mulVec x = x 0 • e0Three + x 1 • v₁ + x 2 • v₂ := by
  ext i; simp [colsThree, mulVec, dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]

private lemma isUnit_colsThree {v₁ v₂ : Fin 3 → ZMod 2}
    (hv₁₀ : v₁ ≠ 0) (hv₁e : v₁ ≠ e0Three)
    (hv₂₀ : v₂ ≠ 0) (hv₂e : v₂ ≠ e0Three) (hv₂₁ : v₂ ≠ v₁) (hv₂e₁ : v₂ ≠ e0Three + v₁) :
    IsUnit (colsThree v₁ v₂) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← mulVec_injective_iff_isUnit]; intro x y hxy
  have hsub : (colsThree v₁ v₂).mulVec (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  rw [colsThree_mulVec] at hsub
  have hxy0 : x - y = 0 := by
    rcases zmodTwo_cases ((x - y) 0) with h0 | h0 <;>
      rcases zmodTwo_cases ((x - y) 1) with h1 | h1 <;>
      rcases zmodTwo_cases ((x - y) 2) with h2 | h2
    · ext i; fin_cases i <;> simp [h0, h1, h2]
    all_goals simp_all [zmodTwo_vec_add_eq_zero_iff, e0Three_ne_zero, eq_comm]
  exact sub_eq_zero.1 hxy0

private lemma conj_col_of_mulVec {U : GL (Fin 3) (ZMod 2)} {A : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    {k : Fin 3} {y : Fin 3 → ZMod 2} (h : A.mulVec (U.1.col k) = U.1.mulVec y) :
    ∀ i, (U⁻¹.1 * A * U.1) i k = y i := fun i ↦ by
  have h1 : (U⁻¹.1 * A * U.1).mulVec (Pi.single k 1) = y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one, h, mulVec_mulVec,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  simpa [mulVec_single_one] using congr_fun h1 i

private lemma isUnitShiftInvertible_conj_inv {U : GL (Fin 3) (ZMod 2)}
    {A : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hA : IsUnitShiftInvertible A) :
    IsUnitShiftInvertible (U⁻¹.1 * A * U.1) := by
  have h := (isUnitShiftInvertible_conj_iff U⁻¹ A).2 hA; rwa [inv_inv] at h

private lemma cyclic_basis_fin_three {A : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hA : IsUnitShiftInvertible A) :
    A.mulVec e0Three ≠ 0 ∧ A.mulVec e0Three ≠ e0Three ∧ A.mulVec (A.mulVec e0Three) ≠ 0 ∧
    A.mulVec (A.mulVec e0Three) ≠ e0Three ∧ A.mulVec (A.mulVec e0Three) ≠ A.mulVec e0Three ∧
    A.mulVec (A.mulVec e0Three) ≠ e0Three + A.mulVec e0Three := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v₁ := A.mulVec e0Three; set v₂ := A.mulVec v₁
  obtain ⟨hAu, hfix⟩ := isUnitShiftInvertible_iff_no_fixed_point.1 hA
  have hinj : Function.Injective A.mulVec := mulVec_injective_iff_isUnit.2 hAu
  have hv₁₀ : v₁ ≠ 0 := fun h ↦ e0Three_ne_zero (hinj (by simpa [v₁] using h))
  have hv₁e : v₁ ≠ e0Three := hfix e0Three e0Three_ne_zero
  have hv₂₀ : v₂ ≠ 0 := fun h ↦ hv₁₀ (hinj (by simpa [v₂] using h))
  have hv₂₁ : v₂ ≠ v₁ := hfix v₁ hv₁₀
  have hv₂e : v₂ ≠ e0Three := fun h ↦
    hfix (e0Three + v₁) (fun h0 ↦ hv₁e (zmodTwo_vec_add_eq_zero_iff.1 h0).symm)
      (by rw [mulVec_add]; change v₁ + v₂ = e0Three + v₁; rw [h, add_comm])
  refine ⟨hv₁₀, hv₁e, hv₂₀, hv₂e, hv₂₁, fun h ↦ ?_⟩
  let S : Finset (Fin 3 → ZMod 2) := {0, e0Three, v₁, e0Three + v₁}
  have hcard : S.card < (Finset.univ : Finset (Fin 3 → ZMod 2)).card := by
    have hle : S.card ≤ 4 := le_trans (Finset.card_insert_le _ _)
      (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)) 1)
    have huniv : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by
      simp [Fintype.card_pi, ZMod.card]
    omega
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  obtain ⟨U, hU⟩ := isUnit_colsThree hv₁₀ hv₁e hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  set D := U⁻¹.1 * A * U.1
  have hD : IsUnitShiftInvertible D := isUnitShiftInvertible_conj_inv hA
  have hDcol0 : ∀ i, D i 0 = (Pi.single 1 1 : Fin 3 → ZMod 2) i := by
    dsimp only [D]
    exact conj_col_of_mulVec (U := U) (A := A) (k := 0) (y := Pi.single 1 1)
      (by rw [hU, colsThree_col_zero, colsThree_mulVec]; simp [v₁])
  have hDcol1 : ∀ i, D i 1 = (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ZMod 2) i := by
    dsimp only [D]
    exact conj_col_of_mulVec (U := U) (A := A) (k := 1) (y := Pi.single 0 1 + Pi.single 1 1)
      (by rw [hU, colsThree_col_one, colsThree_mulVec]; simpa [v₂] using h)
  rw [isUnitShiftInvertible_iff_det_ne_zero, det_fin_three, det_fin_three] at hD
  rcases hD with ⟨hDdet, hD1det⟩
  rcases zmodTwo_cases (D 2 2) with h22 | h22 <;> simp [hDcol0, hDcol1, h22] at hDdet hD1det

private lemma conj_eq_compThree {A : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hA : IsUnitShiftInvertible A) {U : GL (Fin 3) (ZMod 2)}
    (hU : U.1 = colsThree (A.mulVec e0Three) (A.mulVec (A.mulVec e0Three))) :
    U⁻¹.1 * A * U.1 = compThree
      (decide (A.mulVec (A.mulVec (A.mulVec e0Three)) = e0Three + A.mulVec e0Three)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := cyclic_basis_fin_three hA
  set B := U⁻¹.1 * A * U.1
  have hB : IsUnitShiftInvertible B := isUnitShiftInvertible_conj_inv hA
  have hBcol0 : ∀ i, B i 0 = (Pi.single 1 1 : Fin 3 → ZMod 2) i := by
    dsimp only [B]
    exact conj_col_of_mulVec (U := U) (A := A) (k := 0) (y := Pi.single 1 1)
      (by rw [hU, colsThree_col_zero, colsThree_mulVec]; simp)
  have hBcol1 : ∀ i, B i 1 = (Pi.single 2 1 : Fin 3 → ZMod 2) i := by
    dsimp only [B]
    exact conj_col_of_mulVec (U := U) (A := A) (k := 1) (y := Pi.single 2 1)
      (by rw [hU, colsThree_col_one, colsThree_mulVec]; simp)
  have hAv2 : A.mulVec (A.mulVec (A.mulVec e0Three)) = B 0 2 • e0Three +
      B 1 2 • A.mulVec e0Three + B 2 2 • A.mulVec (A.mulVec e0Three) := by
    have h1 : A.mulVec (U.1.col 2) = U.1.mulVec (B.col 2) := by
      rw [← mulVec_single_one, ← mulVec_single_one, mulVec_mulVec, mulVec_mulVec,
        ← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [hU, colsThree_col_two, colsThree_mulVec] at h1
    exact h1
  rw [isUnitShiftInvertible_iff_det_ne_zero, det_fin_three, det_fin_three] at hB
  rcases hB with ⟨hBdet, hB1det⟩
  rcases zmodTwo_cases (B 0 2) with h02 | h02 <;>
    rcases zmodTwo_cases (B 1 2) with h12 | h12 <;>
    rcases zmodTwo_cases (B 2 2) with h22 | h22 <;>
    simp [hBcol0, hBcol1, h02, h12, h22, zmodTwo_add_eq_zero_iff] at hBdet hB1det
  · have hneq : A.mulVec (A.mulVec (A.mulVec e0Three)) ≠ e0Three + A.mulVec e0Three := by
      rw [hAv2, h02, h12, h22]
      simp only [one_smul, zero_smul, add_zero]
      exact fun h ↦ hv.2.2.2.2.1 (add_left_cancel h)
    rw [decide_eq_false hneq]
    ext i j; fin_cases j
    · fin_cases i <;> simp [hBcol0, compThree]
    · fin_cases i <;> simp [hBcol1, compThree]
    · fin_cases i <;> simp [h02, h12, h22, compThree]
  · have heq : A.mulVec (A.mulVec (A.mulVec e0Three)) = e0Three + A.mulVec e0Three := by
      rw [hAv2, h02, h12, h22]
      simp only [one_smul, zero_smul, add_zero]
    rw [decide_eq_true heq]
    ext i j; fin_cases j
    · fin_cases i <;> simp [hBcol0, compThree]
    · fin_cases i <;> simp [hBcol1, compThree]
    · fin_cases i <;> simp [h02, h12, h22, compThree]

/-- There are exactly `48` elements `A ∈ GL (Fin 3) (ZMod 2)` with `IsUnit (A.1 - 1)`. -/
theorem card_gl_isUnit_sub_one_zmodTwo_three :
    Nat.card {A : GL (Fin 3) (ZMod 2) // IsUnit (A.1 - 1)} = 48 := by
  rw [card_gl_isUnit_sub_one]
  let V₁₂ := {p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) //
    p.1 ≠ 0 ∧ p.1 ≠ e0Three ∧ p.2 ≠ 0 ∧ p.2 ≠ e0Three ∧ p.2 ≠ p.1 ∧ p.2 ≠ e0Three + p.1}
  let build (p : V₁₂) (b : Bool) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    let hP := isUnit_colsThree p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    hP.unit.1 * compThree b * hP.unit⁻¹.1
  have hbuild_mulVec (p : V₁₂) (b : Bool) :
      (build p b).mulVec e0Three = p.1.1 ∧ (build p b).mulVec p.1.1 = p.1.2 ∧
      (build p b).mulVec p.1.2 = if b then e0Three + p.1.1 else e0Three + p.1.2 := by
    have hP := isUnit_colsThree p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    have hU : hP.unit.1 = colsThree p.1.1 p.1.2 := hP.unit_spec
    have hstep (k : Fin 3) : (build p b).mulVec (hP.unit.1.col k) =
        hP.unit.1.mulVec ((compThree b).col k) := by
      rw [← mulVec_single_one, ← mulVec_single_one]; dsimp only [build]
      rw [mulVec_mulVec, mul_assoc (hP.unit.1 * compThree b), ← Units.val_mul, inv_mul_cancel,
        Units.val_one, mul_one, ← mulVec_mulVec]
    refine ⟨by
        simpa [hU, colsThree_col_zero, colsThree_mulVec, compThree, Function.swap] using hstep 0,
      by
        simpa [hU, colsThree_col_one, colsThree_mulVec, compThree, Function.swap] using hstep 1,
      by
        cases b <;>
          simpa [hU, colsThree_col_two, colsThree_mulVec, compThree, Function.swap] using hstep 2⟩
  let e : {A : Matrix (Fin 3) (Fin 3) (ZMod 2) // IsUnitShiftInvertible A} ≃ V₁₂ × Bool :=
    { toFun := fun A ↦ (⟨(A.1.mulVec e0Three, A.1.mulVec (A.1.mulVec e0Three)),
          cyclic_basis_fin_three A.2⟩,
        decide (A.1.mulVec (A.1.mulVec (A.1.mulVec e0Three)) = e0Three + A.1.mulVec e0Three))
      invFun := fun pb ↦ ⟨build pb.1 pb.2,
        (isUnitShiftInvertible_conj_iff _ (compThree pb.2)).2
          (isUnitShiftInvertible_compThree pb.2)⟩
      left_inv := fun A ↦ by
        ext1; dsimp only [build]
        have h := cyclic_basis_fin_three A.2
        have hP := isUnit_colsThree h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
        rw [← conj_eq_compThree A.2 hP.unit_spec, ← mul_assoc, ← mul_assoc, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, one_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, mul_one]
      right_inv := fun ⟨p, b⟩ ↦ by
        obtain ⟨h0, h1, h2⟩ := hbuild_mulVec p b
        have hne : e0Three + p.1.2 ≠ e0Three + p.1.1 := fun h ↦ p.2.2.2.2.2.1 (add_left_cancel h)
        ext1
        · exact Subtype.ext (Prod.ext h0 (by dsimp only; rw [h0]; exact h1))
        · cases b <;> simp [h0, h1, h2, hne] }
  let V₁ := {v₁ : Fin 3 → ZMod 2 // v₁ ≠ 0 ∧ v₁ ≠ e0Three}
  let V₂ (v₁ : V₁) :=
    {v₂ : Fin 3 → ZMod 2 // v₂ ≠ 0 ∧ v₂ ≠ e0Three ∧ v₂ ≠ v₁.1 ∧ v₂ ≠ e0Three + v₁.1}
  let eV : V₁₂ ≃ (v₁ : V₁) × V₂ v₁ :=
    ⟨fun p ↦ ⟨⟨p.1.1, p.2.1, p.2.2.1⟩, ⟨p.1.2, p.2.2.2⟩⟩,
      fun q ↦ ⟨(q.1.1, q.2.1), q.1.2.1, q.1.2.2, q.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_congr eV, Fintype.card_sigma]
  have hcardV2 : ∀ v₁ : V₁, Fintype.card (V₂ v₁) = 4 := fun v₁ ↦ by
    let S : Finset (Fin 3 → ZMod 2) := {0, e0Three, v₁.1, e0Three + v₁.1}
    have hS : S.card = 4 := by
      have h3 : (0 : Fin 3 → ZMod 2) ≠ e0Three + v₁.1 :=
        fun h ↦ v₁.2.2 (zmodTwo_vec_add_eq_zero_iff.1 h.symm).symm
      simp [S, e0Three_ne_zero.symm, v₁.2.1.symm, h3, v₁.2.2.symm,
        show e0Three ≠ e0Three + v₁.1 from fun h ↦ v₁.2.1 (by simpa using h.symm),
        show v₁.1 ≠ e0Three + v₁.1 from fun h ↦ e0Three_ne_zero (by simpa using h.symm)]
    have hfilt : (Finset.univ.filter fun v₂ : Fin 3 → ZMod 2 ↦
        v₂ ≠ 0 ∧ v₂ ≠ e0Three ∧ v₂ ≠ v₁.1 ∧ v₂ ≠ e0Three + v₁.1) = Finset.univ \ S := by
      ext v₂; simp [S, not_or]
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ, hS]
    simp [Fintype.card_pi, ZMod.card]
  have hcardV1 : Fintype.card V₁ = 6 := by
    let S : Finset (Fin 3 → ZMod 2) := {0, e0Three}
    have hfilt : (Finset.univ.filter fun v₁ : Fin 3 → ZMod 2 ↦
        v₁ ≠ 0 ∧ v₁ ≠ e0Three) = Finset.univ \ S := by ext v₁; simp [S, not_or]
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ]
    simp [S, e0Three_ne_zero.symm, Fintype.card_pi, ZMod.card]
  simp [hcardV2, hcardV1]

end ZModTwo

end Matrix
