/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Dist
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp

/-!
# Tridiagonal Matrix Recurrences and Disjoint Adjacent-Transposition Matchings

This module develops general `n × n` tridiagonal matrices (`Matrix.tridiagBands`) and unit-skew
tridiagonal matrices (`Matrix.unitSkewTridiag`) over arbitrary commutative rings and fields,
together with their three-term determinant recurrences and Leibniz matching expansions:

1. **General and unit-skew tridiagonal matrices**: `Matrix.tridiagBands` (subdiagonal `a`, diagonal
   `b`, superdiagonal `c`) and `Matrix.unitSkewTridiag` (subdiagonal `1`, diagonal `β`,
   superdiagonal `-1`), with definitional equations, `@[simp, grind =]` entry formulas,
   transposition, and entrywise map functoriality.
2. **Three-term determinant recurrences**: low-order evaluations (`n = 0, 1, 2`), top-left Laplace
   expansion recurrences (`Matrix.det_tridiagBands_succ_succ`,
   `Matrix.det_unitSkewTridiag_succ_succ`), transposition and order-reversal (`Fin.revPerm`)
   symmetry, and bottom-right prefix recurrences (`Matrix.det_tridiagBands_castSucc`,
   `Matrix.det_unitSkewTridiag_castSucc`).
3. **Adjacent-transposition matchings and Leibniz expansions**: `Matrix.adjacentTransposition`,
   `Matrix.IsAdjacentMatching` (`∀ i, Nat.dist (σ i).1 i.1 ≤ 1`), involution and pairwise-disjoint
   adjacent-transposition list characterizations (`Matrix.isAdjacentMatching_involution`,
   `Matrix.isAdjacentMatching_iff_exists_disjoint_list`), exact sign formula
   (`Matrix.sign_of_isAdjacentMatching`), `Matrix.adjacentMatchingFinset`, the Leibniz matching
   formula `Matrix.det_unitSkewTridiag_eq_sum_adjacentMatching`, the cleared-denominator field
   matching formula `Matrix.prod_mul_det_unitSkewTridiag_eq_sum_adjacentMatching`, Fibonacci
   cardinality recurrence, and concrete `Fin 4` five-term witnesses
   (`Matrix.unitSkewTridiag_fin_four_witness`).

## Main declarations

- `Matrix.tridiagBands`, `Matrix.tridiagBands_def`, `Matrix.tridiagBands_apply_self`,
  `Matrix.tridiagBands_apply_succ_left`, `Matrix.tridiagBands_apply_succ_right`,
  `Matrix.tridiagBands_apply_eq_zero`, `Matrix.tridiagBands_transpose`, `Matrix.tridiagBands_map`
- `Matrix.unitSkewTridiag`, `Matrix.unitSkewTridiag_def`, `Matrix.unitSkewTridiag_apply_self`,
  `Matrix.unitSkewTridiag_apply_succ_left`, `Matrix.unitSkewTridiag_apply_succ_right`,
  `Matrix.unitSkewTridiag_apply_eq_zero`
- `Matrix.det_tridiagBands_zero`, `Matrix.det_tridiagBands_one`, `Matrix.det_tridiagBands_two`,
  `Matrix.det_unitSkewTridiag_zero`, `Matrix.det_unitSkewTridiag_one`,
  `Matrix.det_unitSkewTridiag_two`
- `Matrix.det_tridiagBands_succ_succ`, `Matrix.det_tridiagBands_add_three`,
  `Matrix.det_tridiagBands_castSucc`, `Matrix.det_tridiagBands_castSucc_add_three`,
  `Matrix.det_unitSkewTridiag_succ_succ`, `Matrix.det_unitSkewTridiag_castSucc`
- `Matrix.adjacentTransposition`, `Matrix.IsAdjacentMatching`,
  `Matrix.isAdjacentMatching_involution`, `Matrix.isAdjacentMatching_iff_exists_disjoint_list`,
  `Matrix.sign_of_isAdjacentMatching`, `Matrix.adjacentMatchingFinset`,
  `Matrix.mem_adjacentMatchingFinset`, `Matrix.adjacentMatchingFinset_zero`,
  `Matrix.adjacentMatchingFinset_one`, `Matrix.adjacentMatchingFinset_two`,
  `Matrix.card_adjacentMatchingFinset_four`
- `Matrix.det_unitSkewTridiag_eq_sum_adjacentMatching`,
  `Matrix.prod_mul_det_unitSkewTridiag_eq_sum_adjacentMatching`,
  `Matrix.unitSkewTridiag_fin_four_witness`
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Matrix

/-! ### 1. General tridiagonal and unit-skew tridiagonal matrices -/

section TridiagBasic

variable {R S : Type*}

/-- The `n × n` tridiagonal matrix with subdiagonal `a : Fin (n - 1) → R`, main diagonal
`b : Fin n → R`, and superdiagonal `c : Fin (n - 1) → R`. -/
def tridiagBands [Zero R] (n : ℕ) (a : Fin (n - 1) → R) (b : Fin n → R) (c : Fin (n - 1) → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if i = j then b i
    else if hsub : (j : ℕ) + 1 = (i : ℕ) then a ⟨j, by omega⟩
    else if hsup : (i : ℕ) + 1 = (j : ℕ) then c ⟨i, by omega⟩
    else 0

/-- Definitional equation for `Matrix.tridiagBands`. -/
theorem tridiagBands_def [Zero R] (n : ℕ) (a : Fin (n - 1) → R) (b : Fin n → R)
    (c : Fin (n - 1) → R) :
    tridiagBands n a b c = Matrix.of fun i j : Fin n ↦
      if i = j then b i
      else if hsub : (j : ℕ) + 1 = (i : ℕ) then a ⟨j, by omega⟩
      else if hsup : (i : ℕ) + 1 = (j : ℕ) then c ⟨i, by omega⟩
      else 0 := rfl

/-- Diagonal entry `(i, i)` of `Matrix.tridiagBands n a b c` equals `b i`. -/
@[simp, grind =]
theorem tridiagBands_apply_self [Zero R] (n : ℕ) (a : Fin (n - 1) → R) (b : Fin n → R)
    (c : Fin (n - 1) → R) (i : Fin n) :
    tridiagBands n a b c i i = b i := by
  rw [tridiagBands_def, Matrix.of_apply, ite_eq_left rfl]

/-- Subdiagonal entry `(i, j)` with `j + 1 = i` of `Matrix.tridiagBands n a b c` equals `a j`. -/
@[simp, grind =]
theorem tridiagBands_apply_succ_left [Zero R] (n : ℕ) (a : Fin (n - 1) → R) (b : Fin n → R)
    (c : Fin (n - 1) → R) {i j : Fin n} (h : (j : ℕ) + 1 = (i : ℕ)) :
    tridiagBands n a b c i j = a ⟨j, by omega⟩ := by
  have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
  rw [tridiagBands_def, Matrix.of_apply, ite_eq_right hne, dite_eq_left h]

/-- Superdiagonal entry `(i, j)` with `i + 1 = j` of `Matrix.tridiagBands n a b c` equals `c i`. -/
@[simp, grind =]
theorem tridiagBands_apply_succ_right [Zero R] (n : ℕ) (a : Fin (n - 1) → R) (b : Fin n → R)
    (c : Fin (n - 1) → R) {i j : Fin n} (h : (i : ℕ) + 1 = (j : ℕ)) :
    tridiagBands n a b c i j = c ⟨i, by omega⟩ := by
  have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
  have hsub : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
  rw [tridiagBands_def, Matrix.of_apply, ite_eq_right hne, dite_eq_right hsub, dite_eq_left h]

/-- Entries of `Matrix.tridiagBands n a b c` outside the diagonal and adjacent bands vanish. -/
@[simp, grind =]
theorem tridiagBands_apply_eq_zero [Zero R] (n : ℕ) (a : Fin (n - 1) → R) (b : Fin n → R)
    (c : Fin (n - 1) → R) {i j : Fin n}
    (h0 : i ≠ j) (h1 : (j : ℕ) + 1 ≠ (i : ℕ)) (h2 : (i : ℕ) + 1 ≠ (j : ℕ)) :
    tridiagBands n a b c i j = 0 := by
  rw [tridiagBands_def, Matrix.of_apply, ite_eq_right h0, dite_eq_right h1, dite_eq_right h2]

/-- Entries of `Matrix.tridiagBands n a b c` at index distance `> 1` vanish. -/
theorem tridiagBands_apply_of_nat_dist_gt_one [Zero R] (n : ℕ) (a : Fin (n - 1) → R) (b : Fin n → R)
    (c : Fin (n - 1) → R) {i j : Fin n} (h : 1 < Nat.dist (i : ℕ) (j : ℕ)) :
    tridiagBands n a b c i j = 0 := by
  refine tridiagBands_apply_eq_zero n a b c ?_ ?_ ?_
  · rintro rfl; simp at h
  · intro h1; rw [Nat.dist] at h; omega
  · intro h2; rw [Nat.dist] at h; omega

/-- Transposing `Matrix.tridiagBands n a b c` swaps the subdiagonal `a` and superdiagonal `c`. -/
@[simp, grind =]
theorem tridiagBands_transpose [Zero R] (n : ℕ) (a : Fin (n - 1) → R) (b : Fin n → R)
    (c : Fin (n - 1) → R) :
    (tridiagBands n a b c)ᵀ = tridiagBands n c b a := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases h0 : i = j
  · subst h0; simp
  · by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
    · rw [tridiagBands_apply_succ_right n a b c h1, tridiagBands_apply_succ_left n c b a h1]
    · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
      · rw [tridiagBands_apply_succ_left n a b c h2, tridiagBands_apply_succ_right n c b a h2]
      · rw [tridiagBands_apply_eq_zero n a b c (Ne.symm h0) h2 h1,
          tridiagBands_apply_eq_zero n c b a h0 h1 h2]

/-- Entrywise application of a zero-preserving map commutes with `Matrix.tridiagBands`. -/
theorem tridiagBands_map [Zero R] [Zero S] (n : ℕ) (a : Fin (n - 1) → R) (b : Fin n → R)
    (c : Fin (n - 1) → R) (f : R → S) (hf : f 0 = 0) :
    (tridiagBands n a b c).map f = tridiagBands n (f ∘ a) (f ∘ b) (f ∘ c) := by
  ext i j
  rw [Matrix.map_apply]
  by_cases h0 : i = j
  · subst h0; simp
  · by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
    · simp [h1]
    · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
      · simp [h2]
      · simp [h0, h1, h2, hf]

/-- Entrywise application of a ring homomorphism commutes with `Matrix.tridiagBands`. -/
@[simp, grind =]
theorem tridiagBands_map_ringHom [NonAssocSemiring R] [NonAssocSemiring S] (n : ℕ)
    (a : Fin (n - 1) → R) (b : Fin n → R) (c : Fin (n - 1) → R) (f : R →+* S) :
    (tridiagBands n a b c).map f = tridiagBands n (f ∘ a) (f ∘ b) (f ∘ c) :=
  tridiagBands_map n a b c f (map_zero f)

/-- The `n × n` unit-skew tridiagonal matrix with subdiagonal `1`, diagonal `β`, and
superdiagonal `-1`. -/
def unitSkewTridiag [Zero R] [One R] [Neg R] (n : ℕ) (β : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  tridiagBands n (fun _ ↦ 1) β (fun _ ↦ -1)

/-- Definitional equation for `Matrix.unitSkewTridiag`. -/
theorem unitSkewTridiag_def [Zero R] [One R] [Neg R] (n : ℕ) (β : Fin n → R) :
    unitSkewTridiag n β = tridiagBands n (fun _ ↦ 1) β (fun _ ↦ -1) := rfl

/-- Diagonal entry `(i, i)` of `Matrix.unitSkewTridiag n β` equals `β i`. -/
@[simp, grind =]
theorem unitSkewTridiag_apply_self [Zero R] [One R] [Neg R] (n : ℕ) (β : Fin n → R) (i : Fin n) :
    unitSkewTridiag n β i i = β i := by
  rw [unitSkewTridiag_def, tridiagBands_apply_self]

/-- Subdiagonal entry `(i, j)` with `j + 1 = i` of `Matrix.unitSkewTridiag n β` equals `1`. -/
@[simp, grind =]
theorem unitSkewTridiag_apply_succ_left [Zero R] [One R] [Neg R] (n : ℕ) (β : Fin n → R)
    {i j : Fin n} (h : (j : ℕ) + 1 = (i : ℕ)) :
    unitSkewTridiag n β i j = 1 := by
  rw [unitSkewTridiag_def, tridiagBands_apply_succ_left _ _ _ _ h]

/-- Superdiagonal entry `(i, j)` with `i + 1 = j` of `Matrix.unitSkewTridiag n β` equals `-1`. -/
@[simp, grind =]
theorem unitSkewTridiag_apply_succ_right [Zero R] [One R] [Neg R] (n : ℕ) (β : Fin n → R)
    {i j : Fin n} (h : (i : ℕ) + 1 = (j : ℕ)) :
    unitSkewTridiag n β i j = -1 := by
  rw [unitSkewTridiag_def, tridiagBands_apply_succ_right _ _ _ _ h]

/-- Entries of `Matrix.unitSkewTridiag n β` outside the diagonal and adjacent bands vanish. -/
@[simp, grind =]
theorem unitSkewTridiag_apply_eq_zero [Zero R] [One R] [Neg R] (n : ℕ) (β : Fin n → R)
    {i j : Fin n} (h0 : i ≠ j) (h1 : (j : ℕ) + 1 ≠ (i : ℕ)) (h2 : (i : ℕ) + 1 ≠ (j : ℕ)) :
    unitSkewTridiag n β i j = 0 := by
  rw [unitSkewTridiag_def, tridiagBands_apply_eq_zero _ _ _ _ h0 h1 h2]

/-- Entries of `Matrix.unitSkewTridiag n β` at index distance `> 1` vanish. -/
theorem unitSkewTridiag_apply_of_nat_dist_gt_one [Zero R] [One R] [Neg R] (n : ℕ) (β : Fin n → R)
    {i j : Fin n} (h : 1 < Nat.dist (i : ℕ) (j : ℕ)) :
    unitSkewTridiag n β i j = 0 :=
  tridiagBands_apply_of_nat_dist_gt_one n _ β _ h

/-- Entrywise application of a ring homomorphism commutes with `Matrix.unitSkewTridiag`. -/
@[simp, grind =]
theorem unitSkewTridiag_map_ringHom [NonAssocRing R] [NonAssocRing S] (n : ℕ) (β : Fin n → R)
    (f : R →+* S) :
    (unitSkewTridiag n β).map f = unitSkewTridiag n (f ∘ β) := by
  rw [unitSkewTridiag_def, tridiagBands_map_ringHom]
  congr 1 <;> funext _ <;> simp

end TridiagBasic

/-! ### 2. Three-term determinant recurrences -/

section TridiagRecurrence

variable {R : Type*} [CommRing R]

/-- Determinant of a `0 × 0` tridiagonal matrix is `1`. -/
theorem det_tridiagBands_zero (a : Fin 0 → R) (b : Fin 0 → R) (c : Fin 0 → R) :
    (tridiagBands 0 a b c).det = 1 :=
  Matrix.det_fin_zero

/-- Determinant of a `1 × 1` tridiagonal matrix is `b 0`. -/
theorem det_tridiagBands_one (a : Fin 0 → R) (b : Fin 1 → R) (c : Fin 0 → R) :
    (tridiagBands 1 a b c).det = b 0 := by
  rw [Matrix.det_fin_one, tridiagBands_apply_self]

/-- Determinant of a `2 × 2` tridiagonal matrix is `b 0 * b 1 - a 0 * c 0`. -/
theorem det_tridiagBands_two (a : Fin 1 → R) (b : Fin 2 → R) (c : Fin 1 → R) :
    (tridiagBands 2 a b c).det = b 0 * b 1 - a 0 * c 0 := by
  rw [Matrix.det_fin_two, tridiagBands_apply_self, tridiagBands_apply_self,
    tridiagBands_apply_succ_right 2 a b c (by simp), tridiagBands_apply_succ_left 2 a b c (by simp)]
  have h0 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 1) = 0 := rfl
  rw [h0]
  ring

/-- Determinant of a `0 × 0` unit-skew tridiagonal matrix is `1`. -/
theorem det_unitSkewTridiag_zero (β : Fin 0 → R) :
    (unitSkewTridiag 0 β).det = 1 :=
  Matrix.det_fin_zero

/-- Determinant of a `1 × 1` unit-skew tridiagonal matrix is `β 0`. -/
theorem det_unitSkewTridiag_one (β : Fin 1 → R) :
    (unitSkewTridiag 1 β).det = β 0 := by
  rw [unitSkewTridiag_def, det_tridiagBands_one]

/-- Determinant of a `2 × 2` unit-skew tridiagonal matrix is `β 0 * β 1 + 1`. -/
theorem det_unitSkewTridiag_two (β : Fin 2 → R) :
    (unitSkewTridiag 2 β).det = β 0 * β 1 + 1 := by
  rw [unitSkewTridiag_def, det_tridiagBands_two]
  ring

/-- Deleting row `0` and column `0` of `tridiagBands (n + 2) a b c` shifts the three diagonals by
`Fin.succ`. -/
theorem submatrix_succ_tridiagBands (n : ℕ) (a : Fin (n + 1) → R) (b : Fin (n + 2) → R)
    (c : Fin (n + 1) → R) :
    (tridiagBands (n + 2) a b c).submatrix Fin.succ Fin.succ =
      tridiagBands (n + 1) (a ∘ Fin.succ) (b ∘ Fin.succ) (c ∘ Fin.succ) := by
  ext i j
  rw [Matrix.submatrix_apply]
  by_cases h0 : i = j
  · subst h0; simp
  · by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
    · have h1' : (j.succ : ℕ) + 1 = (i.succ : ℕ) := by simp [h1]
      rw [tridiagBands_apply_succ_left _ _ _ _ h1', tridiagBands_apply_succ_left _ _ _ _ h1]
      rfl
    · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
      · have h2' : (i.succ : ℕ) + 1 = (j.succ : ℕ) := by simp [h2]
        rw [tridiagBands_apply_succ_right _ _ _ _ h2', tridiagBands_apply_succ_right _ _ _ _ h2]
        rfl
      · have h0' : i.succ ≠ j.succ := (Fin.succ_injective _).ne h0
        have h1' : (j.succ : ℕ) + 1 ≠ (i.succ : ℕ) := by simp [h1]
        have h2' : (i.succ : ℕ) + 1 ≠ (j.succ : ℕ) := by simp [h2]
        rw [tridiagBands_apply_eq_zero _ _ _ _ h0' h1' h2',
          tridiagBands_apply_eq_zero _ _ _ _ h0 h1 h2]

/-- Deleting the last row and last column of `tridiagBands (n + 2) a b c` restricts the three
diagonals along `Fin.castSucc`. -/
theorem submatrix_castSucc_tridiagBands (n : ℕ) (a : Fin (n + 1) → R) (b : Fin (n + 2) → R)
    (c : Fin (n + 1) → R) :
    (tridiagBands (n + 2) a b c).submatrix Fin.castSucc Fin.castSucc =
      tridiagBands (n + 1) (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (c ∘ Fin.castSucc) := by
  ext i j
  rw [Matrix.submatrix_apply]
  by_cases h0 : i = j
  · subst h0; simp
  · by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
    · have h1' : (j.castSucc : ℕ) + 1 = (i.castSucc : ℕ) := by simp [h1]
      rw [tridiagBands_apply_succ_left _ _ _ _ h1', tridiagBands_apply_succ_left _ _ _ _ h1]
      rfl
    · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
      · have h2' : (i.castSucc : ℕ) + 1 = (j.castSucc : ℕ) := by simp [h2]
        rw [tridiagBands_apply_succ_right _ _ _ _ h2', tridiagBands_apply_succ_right _ _ _ _ h2]
        rfl
      · have h0' : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective _).ne h0
        have h1' : (j.castSucc : ℕ) + 1 ≠ (i.castSucc : ℕ) := by simp [h1]
        have h2' : (i.castSucc : ℕ) + 1 ≠ (j.castSucc : ℕ) := by simp [h2]
        rw [tridiagBands_apply_eq_zero _ _ _ _ h0' h1' h2',
          tridiagBands_apply_eq_zero _ _ _ _ h0 h1 h2]

/-- **Top-left three-term determinant recurrence** for `(n + 2) × (n + 2)` tridiagonal matrices
over any commutative ring `R`. -/
theorem det_tridiagBands_succ_succ (n : ℕ) (a : Fin (n + 1) → R) (b : Fin (n + 2) → R)
    (c : Fin (n + 1) → R) :
    (tridiagBands (n + 2) a b c).det =
      b 0 * (tridiagBands (n + 1) (a ∘ Fin.succ) (b ∘ Fin.succ) (c ∘ Fin.succ)).det -
        a 0 * c 0 * (tridiagBands n (fun k ↦ a ⟨k.1 + 2, by omega⟩) (b ∘ Fin.succ ∘ Fin.succ)
          (fun k ↦ c ⟨k.1 + 2, by omega⟩)).det := by
  set M := tridiagBands (n + 2) a b c
  rw [Matrix.det_succ_row_zero M, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∀ j : Fin n,
      (-1 : R) ^ ((j.succ.succ : Fin (n + 2)) : ℕ) * M 0 j.succ.succ *
        (M.submatrix Fin.succ j.succ.succ.succAbove).det = 0 := fun j ↦ by
    have hzero : M 0 j.succ.succ = 0 :=
      tridiagBands_apply_eq_zero _ _ _ _ (Fin.ne_of_val_ne (by simp)) (by simp) (by simp)
    rw [hzero, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero (fun j _ ↦ htail j), add_zero]
  have hsub0 : (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
      (tridiagBands (n + 1) (a ∘ Fin.succ) (b ∘ Fin.succ) (c ∘ Fin.succ)).det := by
    rw [Fin.succAbove_zero, submatrix_succ_tridiagBands]
  have hsub1 : (M.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove).det =
      a 0 * (tridiagBands n (fun k ↦ a ⟨k.1 + 2, by omega⟩) (b ∘ Fin.succ ∘ Fin.succ)
        (fun k ↦ c ⟨k.1 + 2, by omega⟩)).det := by
    set N := M.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove
    have hsa0 : (Fin.succ (0 : Fin (n + 1))).succAbove (0 : Fin (n + 1)) = 0 := by
      simp [Fin.succAbove]
    rw [Matrix.det_succ_column_zero N, Fin.sum_univ_succ]
    have hcol : ∀ i : Fin n,
        (-1 : R) ^ (i.succ : ℕ) * N i.succ 0 *
          (N.submatrix i.succ.succAbove Fin.succ).det = 0 := fun i ↦ by
      have hzero : N i.succ 0 = 0 := by
        dsimp only [N, M]
        rw [Matrix.submatrix_apply, hsa0]
        exact tridiagBands_apply_eq_zero _ _ _ _ (Fin.succ_ne_zero _) (by simp) (by simp)
      rw [hzero, mul_zero, zero_mul]
    rw [Finset.sum_eq_zero (fun i _ ↦ hcol i), add_zero]
    have hN00 : N 0 0 = a 0 := by
      dsimp only [N, M]
      rw [Matrix.submatrix_apply, hsa0]
      exact tridiagBands_apply_succ_left _ _ _ _ (by simp)
    have hminor : N.submatrix (0 : Fin (n + 1)).succAbove Fin.succ =
        tridiagBands n (fun k ↦ a ⟨k.1 + 2, by omega⟩) (b ∘ Fin.succ ∘ Fin.succ)
          (fun k ↦ c ⟨k.1 + 2, by omega⟩) := by
      ext i j
      have hsaj : (Fin.succ (0 : Fin (n + 1))).succAbove j.succ = j.succ.succ :=
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val])
      dsimp only [N, M]
      rw [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.submatrix_apply, hsaj]
      by_cases h0 : i = j
      · subst h0; simp
      · by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
        · have h1' : (j.succ.succ : ℕ) + 1 = (i.succ.succ : ℕ) := by simp [h1]
          rw [tridiagBands_apply_succ_left _ _ _ _ h1', tridiagBands_apply_succ_left _ _ _ _ h1]
          rfl
        · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
          · have h2' : (i.succ.succ : ℕ) + 1 = (j.succ.succ : ℕ) := by simp [h2]
            rw [tridiagBands_apply_succ_right _ _ _ _ h2', tridiagBands_apply_succ_right _ _ _ _ h2]
            rfl
          · have h0' : i.succ.succ ≠ j.succ.succ :=
              ((Fin.succ_injective _).comp (Fin.succ_injective _)).ne h0
            have h1' : (j.succ.succ : ℕ) + 1 ≠ (i.succ.succ : ℕ) := by simp [h1]
            have h2' : (i.succ.succ : ℕ) + 1 ≠ (j.succ.succ : ℕ) := by simp [h2]
            rw [tridiagBands_apply_eq_zero _ _ _ _ h0' h1' h2',
              tridiagBands_apply_eq_zero _ _ _ _ h0 h1 h2]
    rw [hN00, hminor]
    simp
  have hM00 : M 0 0 = b 0 := tridiagBands_apply_self _ _ _ _ 0
  have hM01 : M 0 (Fin.succ 0) = c 0 := tridiagBands_apply_succ_right _ _ _ _ (by simp)
  rw [hsub0, hsub1, hM00, hM01]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_zero, pow_one, one_mul]
  ring

/-- Top-left three-term determinant recurrence for `(n + 3) × (n + 3)` tridiagonal matrices with
explicit `Fin.succ ∘ Fin.succ` indexing on all three diagonals. -/
theorem det_tridiagBands_add_three (n : ℕ) (a : Fin (n + 2) → R) (b : Fin (n + 3) → R)
    (c : Fin (n + 2) → R) :
    (tridiagBands (n + 3) a b c).det =
      b 0 * (tridiagBands (n + 2) (a ∘ Fin.succ) (b ∘ Fin.succ) (c ∘ Fin.succ)).det -
        a 0 * c 0 * (tridiagBands (n + 1) (a ∘ Fin.succ ∘ Fin.succ) (b ∘ Fin.succ ∘ Fin.succ)
          (c ∘ Fin.succ ∘ Fin.succ)).det :=
  det_tridiagBands_succ_succ (n + 1) a b c

/-- Transposition followed by simultaneous order-reversal `Fin.revPerm` reverses all three
diagonals of `Matrix.tridiagBands n a b c`. -/
theorem tridiagBands_transpose_submatrix_revPerm (n : ℕ) (a : Fin (n - 1) → R) (b : Fin n → R)
    (c : Fin (n - 1) → R) :
    ((tridiagBands n a b c)ᵀ).submatrix Fin.revPerm Fin.revPerm =
      tridiagBands n (a ∘ Fin.revPerm) (b ∘ Fin.revPerm) (c ∘ Fin.revPerm) := by
  ext i j
  rw [Matrix.submatrix_apply, tridiagBands_transpose]
  by_cases h0 : i = j
  · subst h0; simp
  · by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
    · have h1' : ((Fin.revPerm i : Fin n) : ℕ) + 1 = ((Fin.revPerm j : Fin n) : ℕ) := by
        simp only [Fin.revPerm_apply, Fin.val_rev]; omega
      rw [tridiagBands_apply_succ_right _ _ _ _ h1', tridiagBands_apply_succ_left _ _ _ _ h1]
      simp only [Function.comp_apply, Fin.revPerm_apply]
      congr 1; ext; simp only [Fin.val_rev]; omega
    · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
      · have h2' : ((Fin.revPerm j : Fin n) : ℕ) + 1 = ((Fin.revPerm i : Fin n) : ℕ) := by
          simp only [Fin.revPerm_apply, Fin.val_rev]; omega
        rw [tridiagBands_apply_succ_left _ _ _ _ h2', tridiagBands_apply_succ_right _ _ _ _ h2]
        simp only [Function.comp_apply, Fin.revPerm_apply]
        congr 1; ext; simp only [Fin.val_rev]; omega
      · have h0' : (Fin.revPerm i : Fin n) ≠ Fin.revPerm j :=
          Fin.revPerm.injective.ne h0
        have h1' : ((Fin.revPerm j : Fin n) : ℕ) + 1 ≠ ((Fin.revPerm i : Fin n) : ℕ) := by
          simp only [Fin.revPerm_apply, Fin.val_rev]; omega
        have h2' : ((Fin.revPerm i : Fin n) : ℕ) + 1 ≠ ((Fin.revPerm j : Fin n) : ℕ) := by
          simp only [Fin.revPerm_apply, Fin.val_rev]; omega
        rw [tridiagBands_apply_eq_zero _ _ _ _ h0' h1' h2',
          tridiagBands_apply_eq_zero _ _ _ _ h0 h1 h2]

/-- Order-reversal invariance of `Matrix.tridiagBands` determinants via transposition and
`Fin.revPerm`. -/
theorem det_tridiagBands_revPerm (n : ℕ) (a : Fin (n - 1) → R) (b : Fin n → R)
    (c : Fin (n - 1) → R) :
    (tridiagBands n a b c).det =
      (tridiagBands n (a ∘ Fin.revPerm) (b ∘ Fin.revPerm) (c ∘ Fin.revPerm)).det := by
  rw [← tridiagBands_transpose_submatrix_revPerm, Matrix.det_submatrix_equiv_self,
    Matrix.det_transpose]

/-- **Bottom-right (prefix) three-term determinant recurrence** for `(n + 2) × (n + 2)` tridiagonal
matrices over any commutative ring `R`, derived via transposition and `Fin.revPerm`. -/
theorem det_tridiagBands_castSucc (n : ℕ) (a : Fin (n + 1) → R) (b : Fin (n + 2) → R)
    (c : Fin (n + 1) → R) :
    (tridiagBands (n + 2) a b c).det =
      b (Fin.last (n + 1)) *
          (tridiagBands (n + 1) (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (c ∘ Fin.castSucc)).det -
        a (Fin.last n) * c (Fin.last n) *
          (tridiagBands n (fun k ↦ a ⟨k.1, by omega⟩) (b ∘ Fin.castSucc ∘ Fin.castSucc)
            (fun k ↦ c ⟨k.1, by omega⟩)).det := by
  rw [det_tridiagBands_revPerm, det_tridiagBands_succ_succ]
  have hb0 : (b ∘ Fin.revPerm) 0 = b (Fin.last (n + 1)) := by
    simp [Fin.revPerm_apply]
  have ha0 : (a ∘ Fin.revPerm) 0 = a (Fin.last n) := by
    simp [Fin.revPerm_apply]
  have hc0 : (c ∘ Fin.revPerm) 0 = c (Fin.last n) := by
    simp [Fin.revPerm_apply]
  have h1 : (tridiagBands (n + 1) ((a ∘ Fin.revPerm) ∘ Fin.succ) ((b ∘ Fin.revPerm) ∘ Fin.succ)
      ((c ∘ Fin.revPerm) ∘ Fin.succ)).det =
      (tridiagBands (n + 1) (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (c ∘ Fin.castSucc)).det := by
    rw [det_tridiagBands_revPerm (n + 1) (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (c ∘ Fin.castSucc)]
    refine congrArg Matrix.det ?_
    congr 1
    · funext k; exact congrArg a (Fin.ext (by simp [Fin.revPerm_apply]))
    · funext k; exact congrArg b (Fin.ext (by simp [Fin.revPerm_apply]))
    · funext k; exact congrArg c (Fin.ext (by simp [Fin.revPerm_apply]))
  have h2 : (tridiagBands n (fun k ↦ (a ∘ Fin.revPerm) ⟨k.1 + 2, by omega⟩)
      ((b ∘ Fin.revPerm) ∘ Fin.succ ∘ Fin.succ)
      (fun k ↦ (c ∘ Fin.revPerm) ⟨k.1 + 2, by omega⟩)).det =
      (tridiagBands n (fun k ↦ a ⟨k.1, by omega⟩) (b ∘ Fin.castSucc ∘ Fin.castSucc)
        (fun k ↦ c ⟨k.1, by omega⟩)).det := by
    rw [det_tridiagBands_revPerm n (fun k ↦ a ⟨k.1, by omega⟩) (b ∘ Fin.castSucc ∘ Fin.castSucc)
      (fun k ↦ c ⟨k.1, by omega⟩)]
    refine congrArg Matrix.det ?_
    congr 1
    · funext k; exact congrArg a (Fin.ext (by simp [Fin.revPerm_apply]; omega))
    · funext k; exact congrArg b (Fin.ext (by simp [Fin.revPerm_apply]))
    · funext k; exact congrArg c (Fin.ext (by simp [Fin.revPerm_apply]; omega))
  rw [hb0, ha0, hc0, h1, h2]

/-- Bottom-right three-term determinant recurrence for `(n + 3) × (n + 3)` tridiagonal matrices
with explicit `Fin.castSucc ∘ Fin.castSucc` indexing on all three diagonals. -/
theorem det_tridiagBands_castSucc_add_three (n : ℕ) (a : Fin (n + 2) → R) (b : Fin (n + 3) → R)
    (c : Fin (n + 2) → R) :
    (tridiagBands (n + 3) a b c).det =
      b (Fin.last (n + 2)) *
          (tridiagBands (n + 2) (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (c ∘ Fin.castSucc)).det -
        a (Fin.last (n + 1)) * c (Fin.last (n + 1)) *
          (tridiagBands (n + 1) (a ∘ Fin.castSucc ∘ Fin.castSucc) (b ∘ Fin.castSucc ∘ Fin.castSucc)
            (c ∘ Fin.castSucc ∘ Fin.castSucc)).det :=
  det_tridiagBands_castSucc (n + 1) a b c

/-- **Top-left three-term determinant recurrence** for unit-skew tridiagonal matrices
`Matrix.unitSkewTridiag`:
`det T_{n+2}(β) = β_0 det T_{n+1}(β ∘ succ) + det T_n(β ∘ succ ∘ succ)`. -/
theorem det_unitSkewTridiag_succ_succ (n : ℕ) (β : Fin (n + 2) → R) :
    (unitSkewTridiag (n + 2) β).det =
      β 0 * (unitSkewTridiag (n + 1) (β ∘ Fin.succ)).det +
        (unitSkewTridiag n (β ∘ Fin.succ ∘ Fin.succ)).det := by
  simp only [unitSkewTridiag_def, det_tridiagBands_succ_succ, Function.comp_def]
  ring

/-- **Bottom-right (prefix) three-term determinant recurrence** for unit-skew tridiagonal matrices
`Matrix.unitSkewTridiag`:
`det T_{n+2}(β) = β_{n+1} det T_{n+1}(β ∘ castSucc) + det T_n(β ∘ castSucc ∘ castSucc)`. -/
theorem det_unitSkewTridiag_castSucc (n : ℕ) (β : Fin (n + 2) → R) :
    (unitSkewTridiag (n + 2) β).det =
      β (Fin.last (n + 1)) * (unitSkewTridiag (n + 1) (β ∘ Fin.castSucc)).det +
        (unitSkewTridiag n (β ∘ Fin.castSucc ∘ Fin.castSucc)).det := by
  simp only [unitSkewTridiag_def, det_tridiagBands_castSucc, Function.comp_def]
  ring

end TridiagRecurrence

/-! ### 3. Disjoint adjacent-transposition permutations and Leibniz matching expansion -/

section AdjacentMatchings

/-- The adjacent transposition `(i, i + 1)` in `Equiv.Perm (Fin n)` for `i : Fin (n - 1)`. -/
def adjacentTransposition (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

/-- Definitional equation for `Matrix.adjacentTransposition`. -/
theorem adjacentTransposition_def (n : ℕ) (i : Fin (n - 1)) :
    adjacentTransposition n i = Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := rfl

/-- Every adjacent transposition is an involution. -/
@[simp]
theorem adjacentTransposition_mul_self (n : ℕ) (i : Fin (n - 1)) :
    adjacentTransposition n i * adjacentTransposition n i = 1 :=
  Equiv.swap_mul_self _ _

/-- Every adjacent transposition equals its own inverse. -/
@[simp]
theorem adjacentTransposition_inv (n : ℕ) (i : Fin (n - 1)) :
    (adjacentTransposition n i)⁻¹ = adjacentTransposition n i :=
  Equiv.swap_inv _ _

/-- Every adjacent transposition has sign `-1`. -/
@[simp]
theorem sign_adjacentTransposition (n : ℕ) (i : Fin (n - 1)) :
    Equiv.Perm.sign (adjacentTransposition n i) = -1 :=
  Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by simp))

/-- Action of `adjacentTransposition n i` on `i`. -/
@[simp]
theorem adjacentTransposition_apply_left (n : ℕ) (i : Fin (n - 1)) :
    adjacentTransposition n i ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ :=
  Equiv.swap_apply_left _ _

/-- Action of `adjacentTransposition n i` on `i + 1`. -/
@[simp]
theorem adjacentTransposition_apply_right (n : ℕ) (i : Fin (n - 1)) :
    adjacentTransposition n i ⟨i.1 + 1, by omega⟩ = ⟨i.1, by omega⟩ :=
  Equiv.swap_apply_right _ _

/-- Action of `adjacentTransposition n i` outside `{i, i + 1}` is trivial. -/
theorem adjacentTransposition_apply_of_ne {n : ℕ} (i : Fin (n - 1)) {x : Fin n}
    (h1 : x.1 ≠ i.1) (h2 : x.1 ≠ i.1 + 1) :
    adjacentTransposition n i x = x :=
  Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne h1) (Fin.ne_of_val_ne h2)

/-- `adjacentTransposition n` is injective. -/
theorem adjacentTransposition_injective (n : ℕ) :
    Function.Injective (adjacentTransposition n) := by
  intro i j hij
  have happ := DFunLike.congr_fun hij ⟨i.1, by omega⟩
  rw [adjacentTransposition_apply_left] at happ
  by_cases hi1 : i.1 = j.1
  · exact Fin.ext hi1
  · by_cases hi2 : i.1 = j.1 + 1
    · rw [show (⟨i.1, by omega⟩ : Fin n) = ⟨j.1 + 1, by omega⟩ from Fin.ext hi2,
        adjacentTransposition_apply_right] at happ
      rw [Fin.ext_iff] at happ; simp at happ; omega
    · rw [adjacentTransposition_apply_of_ne j hi1 hi2] at happ
      rw [Fin.ext_iff] at happ; simp at happ

private lemma nat_dist_le_one_iff (a b : ℕ) :
    Nat.dist a b ≤ 1 ↔ a = b ∨ a + 1 = b ∨ b + 1 = a := by
  rw [Nat.dist]; omega

private lemma one_lt_nat_dist_iff (a b : ℕ) :
    1 < Nat.dist a b ↔ a + 1 < b ∨ b + 1 < a := by
  rw [Nat.dist]; omega

/-- Two adjacent transpositions are disjoint permutations if and only if `1 < Nat.dist i.1 j.1`. -/
theorem disjoint_adjacentTransposition_iff (n : ℕ) (i j : Fin (n - 1)) :
    Equiv.Perm.Disjoint (adjacentTransposition n i) (adjacentTransposition n j) ↔
      1 < Nat.dist i.1 j.1 := by
  constructor
  · intro hdisj
    by_contra hle
    have hcases : i.1 = j.1 ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
      rw [one_lt_nat_dist_iff] at hle; omega
    rcases hcases with hij | hij | hji
    · have hij' : i = j := Fin.ext hij
      subst hij'
      rcases hdisj ⟨i.1, by omega⟩ with h | h <;>
        · rw [adjacentTransposition_apply_left] at h
          have hv := congrArg Fin.val h; simp at hv
    · have hpt : (⟨i.1 + 1, by omega⟩ : Fin n) = ⟨j.1, by omega⟩ := Fin.ext hij
      rcases hdisj ⟨j.1, by omega⟩ with h | h
      · rw [← hpt, adjacentTransposition_apply_right] at h
        have hv := congrArg Fin.val h; simp at hv
      · rw [adjacentTransposition_apply_left] at h
        have hv := congrArg Fin.val h; simp at hv
    · have hpt : (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨i.1, by omega⟩ := Fin.ext hji
      rcases hdisj ⟨i.1, by omega⟩ with h | h
      · rw [adjacentTransposition_apply_left] at h
        have hv := congrArg Fin.val h; simp at hv
      · rw [← hpt, adjacentTransposition_apply_right] at h
        have hv := congrArg Fin.val h; simp at hv
  · intro hdist x
    rw [one_lt_nat_dist_iff] at hdist
    by_cases hx1 : x.1 = i.1
    · right; exact adjacentTransposition_apply_of_ne j (by omega) (by omega)
    · by_cases hx2 : x.1 = i.1 + 1
      · right; exact adjacentTransposition_apply_of_ne j (by omega) (by omega)
      · left; exact adjacentTransposition_apply_of_ne i hx1 hx2

/-- Adjacent transpositions at index distance `> 1` commute. -/
theorem commute_adjacentTransposition_of_dist {n : ℕ} {i j : Fin (n - 1)}
    (h : 1 < Nat.dist i.1 j.1) :
    Commute (adjacentTransposition n i) (adjacentTransposition n j) :=
  ((disjoint_adjacentTransposition_iff n i j).mpr h).commute

/-- A permutation `σ : Equiv.Perm (Fin n)` is an *adjacent matching* if every index moves by
at most one position: `Nat.dist (σ i).1 i.1 ≤ 1` for all `i : Fin n`. -/
def IsAdjacentMatching (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, Nat.dist (σ i).1 i.1 ≤ 1

instance decidablePredIsAdjacentMatching (n : ℕ) :
    DecidablePred (IsAdjacentMatching n) :=
  fun _ ↦ Fintype.decidableForallFintype

/-- Definitional characterization of `Matrix.IsAdjacentMatching`. -/
theorem isAdjacentMatching_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsAdjacentMatching n σ ↔ ∀ i : Fin n, Nat.dist (σ i).1 i.1 ≤ 1 :=
  Iff.rfl

/-- The identity permutation is an adjacent matching. -/
theorem isAdjacentMatching_one (n : ℕ) : IsAdjacentMatching n 1 := fun i ↦ by simp

/-- Every adjacent transposition is an adjacent matching. -/
theorem isAdjacentMatching_adjacentTransposition (n : ℕ) (i : Fin (n - 1)) :
    IsAdjacentMatching n (adjacentTransposition n i) := by
  intro x
  by_cases h1 : x.1 = i.1
  · have hx : x = ⟨i.1, by omega⟩ := Fin.ext h1
    rw [hx, adjacentTransposition_apply_left]; simp [Nat.dist]
  · by_cases h2 : x.1 = i.1 + 1
    · have hx : x = ⟨i.1 + 1, by omega⟩ := Fin.ext h2
      rw [hx, adjacentTransposition_apply_right]; simp [Nat.dist]
    · rw [adjacentTransposition_apply_of_ne i h1 h2]; simp

/-- Every adjacent matching `σ : Equiv.Perm (Fin n)` is an involution: `σ * σ = 1`. -/
theorem isAdjacentMatching_involution {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsAdjacentMatching n σ) :
    σ * σ = 1 := by
  suffices hpt : ∀ k : ℕ, ∀ i : Fin n, i.1 ≤ k → σ (σ i) = i by
    ext i : 1
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact hpt i.1 i le_rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    have hi0 : i.1 = 0 := Nat.le_zero.mp hi
    have hdist := (nat_dist_le_one_iff _ _).mp (hσ i)
    have hle1 : (σ i).1 ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hfix : σ i = i := Fin.ext (by omega)
      rw [hfix, hfix]
    · set j := σ⁻¹ i
      have hj : σ j = i := σ.apply_symm_apply i
      have hjdist := (nat_dist_le_one_iff _ _).mp (hσ j)
      rw [hj, hi0] at hjdist
      have hjle : j.1 ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hjle with hj0 | hj1
      · have hji : j = i := Fin.ext (by omega)
        rw [hji] at hj
        rw [hj] at h1; omega
      · have hjeq : j = σ i := Fin.ext (by omega)
        rw [← hjeq, hj]
  | succ k ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hlt | heq
    · exact ih i (Nat.lt_succ_iff.mp hlt)
    · have hk_lt : k < n := by omega
      let i₀ : Fin n := ⟨k, hk_lt⟩
      have hi₀_val : i₀.1 = k := rfl
      have hi₀_inv : σ (σ i₀) = i₀ := ih i₀ le_rfl
      have hi₀_dist := (nat_dist_le_one_iff _ _).mp (hσ i₀)
      rw [hi₀_val] at hi₀_dist
      have hi₀_le : (σ i₀).1 ≤ k + 1 := by omega
      rcases Nat.lt_or_eq_of_le hi₀_le with hi₀_lt | hi₀_eq
      · have hprefix : ∀ m : Fin n, m.1 ≤ k → (σ m).1 ≤ k := by
          intro m hm
          have hmdist := (nat_dist_le_one_iff _ _).mp (hσ m)
          have hm_le : (σ m).1 ≤ k + 1 := by omega
          rcases Nat.lt_or_eq_of_le hm_le with hmlt | hmeq
          · exact Nat.lt_succ_iff.mp hmlt
          · exfalso
            have hmk : m.1 = k := by omega
            have hmi₀ : m = i₀ := Fin.ext hmk
            rw [hmi₀] at hmeq; omega
        set j := σ⁻¹ i
        have hj : σ j = i := σ.apply_symm_apply i
        have hj_gt : k < j.1 := by
          by_contra hjle
          have h1 := hprefix j (not_lt.mp hjle)
          rw [hj, heq] at h1; omega
        have hjdist := (nat_dist_le_one_iff _ _).mp (hσ j)
        rw [hj, heq] at hjdist
        have hj_le : j.1 ≤ k + 2 := by omega
        rcases Nat.lt_or_eq_of_le hj_le with hjlt2 | hjeq2
        · have hji : j = i := Fin.ext (by omega)
          rw [hji] at hj
          rw [hj, hj]
        · have hidist := (nat_dist_le_one_iff _ _).mp (hσ i)
          rw [heq] at hidist
          have hi_le2 : (σ i).1 ≤ k + 2 := by omega
          rcases Nat.lt_or_eq_of_le hi_le2 with hilt2 | hieq2
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hilt2) with hilt1 | hieq1
            · exfalso
              set S := Finset.univ.filter (fun x : Fin n ↦ x.1 ≤ k)
              have himg_sub : S.image σ ⊆ S := by
                intro y hy
                rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
                rw [Finset.mem_filter] at hx ⊢
                exact ⟨Finset.mem_univ _, hprefix x hx.2⟩
              have himg_eq : S.image σ = S :=
                Finset.eq_of_subset_of_card_le himg_sub
                  (by rw [Finset.card_image_of_injective S σ.injective])
              have hmem : σ i ∈ S.image σ := by
                rw [himg_eq, Finset.mem_filter]
                exact ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hilt1⟩
              rcases Finset.mem_image.mp hmem with ⟨x, hx, hx_eq⟩
              have hxi : x = i := σ.injective hx_eq
              rw [Finset.mem_filter, hxi, heq] at hx
              omega
            · exfalso
              have hii : σ i = i := Fin.ext (by omega)
              have hij : i = j := σ.injective (hii.trans hj.symm)
              have hval := congrArg Fin.val hij
              omega
          · have hij : σ i = j := Fin.ext (by omega)
            rw [hij, hj]
      · have hi₀i : σ i₀ = i := Fin.ext (by omega)
        rw [← hi₀i, hi₀_inv]

/-- Pointwise involution form of `Matrix.isAdjacentMatching_involution`. -/
theorem isAdjacentMatching_apply_apply {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsAdjacentMatching n σ) (i : Fin n) :
    σ (σ i) = i := by
  have h := DFunLike.congr_fun (isAdjacentMatching_involution hσ) i
  simpa using h

private lemma prod_adjacentTransposition_apply_left {n : ℕ} (L : List (Fin (n - 1)))
    (hL : L.Pairwise (fun i j ↦ 1 < Nat.dist i.1 j.1)) {k : Fin (n - 1)} (hk : k ∈ L) :
    (L.map (adjacentTransposition n)).prod ⟨k.1, by omega⟩ = ⟨k.1 + 1, by omega⟩ := by
  have hk_lt : k.1 + 1 < n := by have := k.isLt; omega
  induction L with
  | nil => simp at hk
  | cons m L ih =>
    have hm_lt : m.1 + 1 < n := by have := m.isLt; omega
    rw [List.pairwise_cons] at hL
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hk with rfl | hkL
    · have hdisj : Equiv.Perm.Disjoint (adjacentTransposition n k)
          (L.map (adjacentTransposition n)).prod :=
        Equiv.Perm.disjoint_prod_right _ fun ρ hρ ↦ by
          rcases List.mem_map.mp hρ with ⟨r, hr, rfl⟩
          exact (disjoint_adjacentTransposition_iff n k r).mpr (hL.1 r hr)
      have hne : adjacentTransposition n k ⟨k.1, by omega⟩ ≠ ⟨k.1, by omega⟩ := by
        rw [adjacentTransposition_apply_left]; exact Fin.ne_of_val_ne (by simp)
      rw [(hdisj ⟨k.1, by omega⟩).resolve_left hne, adjacentTransposition_apply_left]
    · have hdist := (one_lt_nat_dist_iff _ _).mp (hL.1 k hkL)
      rw [ih hL.2 hkL]
      exact adjacentTransposition_apply_of_ne m (by simp; omega) (by simp; omega)

private lemma prod_adjacentTransposition_apply_right {n : ℕ} (L : List (Fin (n - 1)))
    (hL : L.Pairwise (fun i j ↦ 1 < Nat.dist i.1 j.1)) {k : Fin (n - 1)} (hk : k ∈ L) :
    (L.map (adjacentTransposition n)).prod ⟨k.1 + 1, by omega⟩ = ⟨k.1, by omega⟩ := by
  have hk_lt : k.1 + 1 < n := by have := k.isLt; omega
  induction L with
  | nil => simp at hk
  | cons m L ih =>
    have hm_lt : m.1 + 1 < n := by have := m.isLt; omega
    rw [List.pairwise_cons] at hL
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hk with rfl | hkL
    · have hdisj : Equiv.Perm.Disjoint (adjacentTransposition n k)
          (L.map (adjacentTransposition n)).prod :=
        Equiv.Perm.disjoint_prod_right _ fun ρ hρ ↦ by
          rcases List.mem_map.mp hρ with ⟨r, hr, rfl⟩
          exact (disjoint_adjacentTransposition_iff n k r).mpr (hL.1 r hr)
      have hne : adjacentTransposition n k ⟨k.1 + 1, by omega⟩ ≠ ⟨k.1 + 1, by omega⟩ := by
        rw [adjacentTransposition_apply_right]; exact Fin.ne_of_val_ne (by simp)
      rw [(hdisj ⟨k.1 + 1, by omega⟩).resolve_left hne, adjacentTransposition_apply_right]
    · have hdist := (one_lt_nat_dist_iff _ _).mp (hL.1 k hkL)
      rw [ih hL.2 hkL]
      exact adjacentTransposition_apply_of_ne m (by simp; omega) (by simp; omega)

private lemma prod_adjacentTransposition_apply_of_not_mem {n : ℕ} (L : List (Fin (n - 1)))
    {z : Fin n} (hz : ∀ k ∈ L, z.1 ≠ k.1 ∧ z.1 ≠ k.1 + 1) :
    (L.map (adjacentTransposition n)).prod z = z := by
  induction L with
  | nil => simp
  | cons m L ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    have hm := hz m (List.mem_cons_self)
    rw [ih (fun k hk ↦ hz k (List.mem_cons_of_mem m hk)),
      adjacentTransposition_apply_of_ne m hm.1 hm.2]

private lemma isAdjacentMatching_of_disjoint_list {n : ℕ} (L : List (Fin (n - 1)))
    (hL : L.Pairwise (fun i j ↦ 1 < Nat.dist i.1 j.1)) :
    IsAdjacentMatching n (L.map (adjacentTransposition n)).prod := by
  intro z
  by_cases h1 : ∃ k ∈ L, z.1 = k.1
  · rcases h1 with ⟨k, hk, hzk⟩
    have hz : z = ⟨k.1, by omega⟩ := Fin.ext hzk
    rw [hz, prod_adjacentTransposition_apply_left L hL hk]
    simp [Nat.dist]
  · by_cases h2 : ∃ k ∈ L, z.1 = k.1 + 1
    · rcases h2 with ⟨k, hk, hzk⟩
      have hz : z = ⟨k.1 + 1, by omega⟩ := Fin.ext hzk
      rw [hz, prod_adjacentTransposition_apply_right L hL hk]
      simp [Nat.dist]
    · push Not at h1 h2
      rw [prod_adjacentTransposition_apply_of_not_mem L (fun k hk ↦ ⟨h1 k hk, h2 k hk⟩)]
      simp

private lemma card_filter_lt_of_disjoint_list {n : ℕ} (L : List (Fin (n - 1)))
    (hL : L.Pairwise (fun i j ↦ 1 < Nat.dist i.1 j.1)) :
    #{i : Fin n | i.1 < ((L.map (adjacentTransposition n)).prod i).1} = L.length := by
  induction L with
  | nil => simp
  | cons k L ih =>
    rw [List.pairwise_cons] at hL
    rw [List.map_cons, List.prod_cons, List.length_cons]
    set τ := (L.map (adjacentTransposition n)).prod
    have hdisj : Equiv.Perm.Disjoint (adjacentTransposition n k) τ :=
      Equiv.Perm.disjoint_prod_right _ fun ρ hρ ↦ by
        rcases List.mem_map.mp hρ with ⟨m, hm, rfl⟩
        exact (disjoint_adjacentTransposition_iff n k m).mpr (hL.1 m hm)
    let x₀ : Fin n := ⟨k.1, by omega⟩
    let x₁ : Fin n := ⟨k.1 + 1, by omega⟩
    have hx₀_app : adjacentTransposition n k x₀ = x₁ := adjacentTransposition_apply_left n k
    have hx₁_app : adjacentTransposition n k x₁ = x₀ := adjacentTransposition_apply_right n k
    have hx₀_ne : adjacentTransposition n k x₀ ≠ x₀ := by
      rw [hx₀_app]; exact Fin.ne_of_val_ne (by simp [x₀, x₁])
    have hx₁_ne : adjacentTransposition n k x₁ ≠ x₁ := by
      rw [hx₁_app]; exact Fin.ne_of_val_ne (by simp [x₀, x₁])
    have hτx₀ : τ x₀ = x₀ := (hdisj x₀).resolve_left hx₀_ne
    have hτx₁ : τ x₁ = x₁ := (hdisj x₁).resolve_left hx₁_ne
    have hfilt : Finset.univ.filter (fun i : Fin n ↦
        i.1 < ((adjacentTransposition n k * τ) i).1) =
        insert x₀ (Finset.univ.filter (fun i : Fin n ↦ i.1 < (τ i).1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [Equiv.Perm.mul_apply]
      by_cases hi0 : i = x₀
      · subst hi0; rw [hτx₀, hx₀_app]; simp [x₀, x₁]
      · by_cases hi1 : i = x₁
        · subst hi1; rw [hτx₁, hx₁_app]
          simp only [x₁, x₀, Fin.mk.injEq]
          omega
        · have hτi0 : (τ i).1 ≠ k.1 :=
            Fin.val_ne_of_ne (fun h ↦ hi0 (τ.injective (h.trans hτx₀.symm)))
          have hτi1 : (τ i).1 ≠ k.1 + 1 :=
            Fin.val_ne_of_ne (fun h ↦ hi1 (τ.injective (h.trans hτx₁.symm)))
          rw [adjacentTransposition_apply_of_ne k hτi0 hτi1]
          simp [hi0]
    have hx₀_not_mem : x₀ ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < (τ i).1) := by
      simp [hτx₀]
    rw [hfilt, Finset.card_insert_of_notMem hx₀_not_mem, ih hL.2]

/-- **Structure theorem for adjacent matchings**: a permutation `σ : Equiv.Perm (Fin n)`
satisfies `IsAdjacentMatching n σ` if and only if `σ` is the product of a list of pairwise
disjoint adjacent transpositions `(l, l + 1)`. -/
theorem isAdjacentMatching_iff_exists_disjoint_list (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsAdjacentMatching n σ ↔
      ∃ L : List (Fin (n - 1)),
        L.Pairwise (fun i j ↦ 1 < Nat.dist i.1 j.1) ∧
          σ = (L.map (adjacentTransposition n)).prod := by
  constructor
  · intro hσ
    have hinv := isAdjacentMatching_apply_apply hσ
    set S_lt := Finset.univ.filter (fun i : Fin n ↦ i.1 < (σ i).1)
    set L₀ := S_lt.sort (· ≤ ·)
    have hL₀_mem : ∀ i ∈ L₀, i ∈ S_lt := fun i hi ↦ (S_lt.mem_sort (· ≤ ·)).mp hi
    have hL₀_lt : ∀ i ∈ L₀, (σ i).1 = i.1 + 1 := by
      intro i hi
      have hiS := hL₀_mem i hi
      rw [Finset.mem_filter] at hiS
      have hdist := (nat_dist_le_one_iff _ _).mp (hσ i)
      omega
    let L : List (Fin (n - 1)) :=
      L₀.attach.map fun x ↦
        ⟨x.1.1, by
          have hlt := hL₀_lt x.1 x.2
          have hbound := (σ x.1).isLt
          omega⟩
    have hL_pair : L.Pairwise (fun i j ↦ 1 < Nat.dist i.1 j.1) := by
      have hsorted : L₀.Pairwise (· ≤ ·) := Finset.pairwise_sort S_lt (· ≤ ·)
      have hnodup : L₀.Nodup := Finset.sort_nodup S_lt (· ≤ ·)
      rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq
      simp only [L, List.length_map, List.length_attach] at hp hq
      simp only [L, List.getElem_map, List.getElem_attach]
      have hq_mem : L₀[q] ∈ S_lt := hL₀_mem L₀[q] (List.getElem_mem hq)
      have hle : L₀[p] ≤ L₀[q] := List.pairwise_iff_getElem.mp hsorted p q hp hq hpq
      have hne : L₀[p] ≠ L₀[q] := hnodup.getElem_inj_iff.not.mpr hpq.ne
      have hlt : (L₀[p] : ℕ) < (L₀[q] : ℕ) := lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
      have hp_succ := hL₀_lt L₀[p] (List.getElem_mem hp)
      rw [Finset.mem_filter] at hq_mem
      have hne_succ : (L₀[q] : ℕ) ≠ (L₀[p] : ℕ) + 1 := by
        intro heq
        have hq_eq : L₀[q] = σ L₀[p] := Fin.ext (by omega)
        have hσq : σ L₀[q] = L₀[p] := by rw [hq_eq, hinv]
        rw [hσq] at hq_mem
        omega
      rw [one_lt_nat_dist_iff]
      omega
    refine ⟨L, hL_pair, ?_⟩
    ext z : 1
    rcases lt_trichotomy z.1 (σ z).1 with hlt | heq | hgt
    · have hzS : z ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hzL₀ : z ∈ L₀ := (S_lt.mem_sort (· ≤ ·)).mpr hzS
      have hsucc : (σ z).1 = z.1 + 1 := hL₀_lt z hzL₀
      have hk_mem : (⟨z.1, by have := (σ z).isLt; omega⟩ : Fin (n - 1)) ∈ L := by
        rw [List.mem_map]
        exact ⟨⟨z, hzL₀⟩, List.mem_attach _ _, rfl⟩
      have hleft := prod_adjacentTransposition_apply_left L hL_pair hk_mem
      have hz_eq : (⟨z.1, by have := (σ z).isLt; omega⟩ : Fin n) = z := rfl
      rw [hz_eq] at hleft
      exact Fin.ext (by rw [hleft]; simp [hsucc])
    · have hfix : σ z = z := Fin.ext heq.symm
      have hnot := prod_adjacentTransposition_apply_of_not_mem L (z := z) fun k hk ↦ by
        rw [List.mem_map] at hk
        rcases hk with ⟨x, _, rfl⟩
        have hxS := hL₀_mem x.1 x.2
        rw [Finset.mem_filter] at hxS
        have hx_succ := hL₀_lt x.1 x.2
        constructor
        · intro hzk
          have hzx : z = x.1 := Fin.ext (by simpa using hzk)
          rw [← hzx, hfix] at hxS
          omega
        · intro hzk
          have hzσx : z = σ x.1 := Fin.ext (hzk.trans hx_succ.symm)
          have hσz : σ z = x.1 := by rw [hzσx, hinv]
          rw [hfix] at hσz
          omega
      exact hfix.trans hnot.symm
    · set w := σ z
      have hσw : σ w = z := hinv z
      have hwS : w ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hσw]; exact hgt⟩
      have hwL₀ : w ∈ L₀ := (S_lt.mem_sort (· ≤ ·)).mpr hwS
      have hsucc : z.1 = w.1 + 1 := by simpa [hσw] using hL₀_lt w hwL₀
      have hk_mem : (⟨w.1, by omega⟩ : Fin (n - 1)) ∈ L := by
        rw [List.mem_map]
        exact ⟨⟨w, hwL₀⟩, List.mem_attach _ _, rfl⟩
      have hright := prod_adjacentTransposition_apply_right L hL_pair hk_mem
      have hz_eq : z = ⟨w.1 + 1, by omega⟩ := Fin.ext hsucc
      rw [hz_eq]
      exact hright.symm
  · rintro ⟨L, hL, rfl⟩
    exact isAdjacentMatching_of_disjoint_list L hL

/-- Permutation-list form of `Matrix.isAdjacentMatching_iff_exists_disjoint_list`. -/
theorem isAdjacentMatching_iff_exists_disjoint_perm_list (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsAdjacentMatching n σ ↔
      ∃ L : List (Equiv.Perm (Fin n)),
        (∀ τ ∈ L, ∃ i : Fin (n - 1), τ = adjacentTransposition n i) ∧
          L.Pairwise Equiv.Perm.Disjoint ∧ σ = L.prod := by
  rw [isAdjacentMatching_iff_exists_disjoint_list]
  constructor
  · rintro ⟨L, hL, rfl⟩
    refine ⟨L.map (adjacentTransposition n), ?_, ?_, rfl⟩
    · intro τ hτ
      rcases List.mem_map.mp hτ with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    · rw [List.pairwise_map]
      exact hL.imp fun h ↦ (disjoint_adjacentTransposition_iff n _ _).mpr h
  · rintro ⟨L, hmem, hdisj, rfl⟩
    choose f hf using fun x : {τ : Equiv.Perm (Fin n) // τ ∈ L} ↦ hmem x.1 x.2
    refine ⟨L.attach.map f, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq
      simp only [List.length_map, List.length_attach] at hp hq
      simp only [List.getElem_map, List.getElem_attach]
      have hdisj_pq := List.pairwise_iff_getElem.mp hdisj p q hp hq hpq
      have hfp : L[p] = adjacentTransposition n (f ⟨L[p], List.getElem_mem hp⟩) :=
        hf ⟨L[p], List.getElem_mem hp⟩
      have hfq : L[q] = adjacentTransposition n (f ⟨L[q], List.getElem_mem hq⟩) :=
        hf ⟨L[q], List.getElem_mem hq⟩
      rw [hfp, hfq, disjoint_adjacentTransposition_iff] at hdisj_pq
      exact hdisj_pq
    · rw [List.map_map]
      have hmap : L.attach.map (adjacentTransposition n ∘ f) = L := by
        rw [List.ext_getElem_iff]
        refine ⟨by simp, fun p hp1 hp2 ↦ ?_⟩
        simp only [List.getElem_map, List.getElem_attach, Function.comp_apply]
        exact (hf ⟨L[p], List.getElem_mem hp2⟩).symm
      rw [hmap]

private lemma sign_prod_adjacentTransposition {n : ℕ} (L : List (Fin (n - 1))) :
    Equiv.Perm.sign (L.map (adjacentTransposition n)).prod = (-1 : ℤˣ) ^ L.length := by
  induction L with
  | nil => simp
  | cons k L ih => simp [ih, pow_succ]

/-- Exact sign formula for any adjacent matching `σ : Equiv.Perm (Fin n)`:
`Equiv.Perm.sign σ = (-1) ^ #{i : Fin n | i.1 < (σ i).1}`. -/
theorem sign_of_isAdjacentMatching {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsAdjacentMatching n σ) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ #{i : Fin n | i.1 < (σ i).1} := by
  obtain ⟨L, hL, rfl⟩ := (isAdjacentMatching_iff_exists_disjoint_list n σ).mp hσ
  rw [card_filter_lt_of_disjoint_list L hL, sign_prod_adjacentTransposition]

/-- The finite set of all adjacent-transposition matchings in `Equiv.Perm (Fin n)`. -/
def adjacentMatchingFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (IsAdjacentMatching n)

/-- Membership criterion for `Matrix.adjacentMatchingFinset`. -/
@[simp, grind =]
theorem mem_adjacentMatchingFinset {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ adjacentMatchingFinset n ↔ IsAdjacentMatching n σ :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- Explicit enumeration `adjacentMatchingFinset 0 = {1}`. -/
theorem adjacentMatchingFinset_zero :
    adjacentMatchingFinset 0 = {1} := by
  ext σ
  rw [mem_adjacentMatchingFinset, Finset.mem_singleton, Subsingleton.elim σ 1]
  simp [isAdjacentMatching_one]

/-- Explicit enumeration `adjacentMatchingFinset 1 = {1}`. -/
theorem adjacentMatchingFinset_one :
    adjacentMatchingFinset 1 = {1} := by
  ext σ
  rw [mem_adjacentMatchingFinset, Finset.mem_singleton, Subsingleton.elim σ 1]
  simp [isAdjacentMatching_one]

/-- Explicit enumeration `adjacentMatchingFinset 2 = {1, adjacentTransposition 2 0}`. -/
theorem adjacentMatchingFinset_two :
    adjacentMatchingFinset 2 = {1, adjacentTransposition 2 0} := by
  ext σ
  rw [mem_adjacentMatchingFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    have hlt0 : (σ 0 : ℕ) < 2 := (σ 0).isLt
    have hlt1 : (σ 1 : ℕ) < 2 := (σ 1).isLt
    have hne : (σ 1 : ℕ) ≠ (σ 0 : ℕ) := Fin.val_ne_of_ne (σ.injective.ne (by decide))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt0 with h0 | h0
    · have h0' : (σ 0 : ℕ) = 0 := Nat.lt_one_iff.mp h0
      have h1' : (σ 1 : ℕ) = 1 := by omega
      left
      ext i : 1
      rcases i with ⟨_ | k, hi⟩
      · exact Fin.ext h0'
      · have hk0 : k = 0 := by omega
        subst hk0
        exact Fin.ext h1'
    · have h1' : (σ 1 : ℕ) = 0 := by omega
      right
      ext i : 1
      rcases i with ⟨_ | k, hi⟩
      · exact Fin.ext h0
      · have hk0 : k = 0 := by omega
        subst hk0
        exact Fin.ext h1'
  · rintro (rfl | rfl)
    · exact isAdjacentMatching_one 2
    · exact isAdjacentMatching_adjacentTransposition 2 0

private lemma fin_univ_eq_union_three {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun i : Fin n ↦ σ i = i) ∪
        Finset.univ.filter (fun i : Fin n ↦ i.1 < (σ i).1) ∪
        Finset.univ.filter (fun i : Fin n ↦ (σ i).1 < i.1) := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
  rcases lt_trichotomy i.1 (σ i).1 with hlt | heq | hgt
  · exact Or.inl (Or.inr hlt)
  · exact Or.inl (Or.inl (Fin.ext heq.symm))
  · exact Or.inr hgt

private lemma disjoint_filter_eq_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Disjoint (Finset.univ.filter (fun i : Fin n ↦ σ i = i))
      (Finset.univ.filter (fun i : Fin n ↦ i.1 < (σ i).1)) := by
  rw [Finset.disjoint_filter]
  intro i _ h1 h2
  rw [h1] at h2
  omega

private lemma disjoint_filter_eq_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Disjoint (Finset.univ.filter (fun i : Fin n ↦ σ i = i))
      (Finset.univ.filter (fun i : Fin n ↦ (σ i).1 < i.1)) := by
  rw [Finset.disjoint_filter]
  intro i _ h1 h2
  rw [h1] at h2
  omega

private lemma disjoint_filter_lt_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Disjoint (Finset.univ.filter (fun i : Fin n ↦ i.1 < (σ i).1))
      (Finset.univ.filter (fun i : Fin n ↦ (σ i).1 < i.1)) := by
  rw [Finset.disjoint_filter]
  intro i _ h1 h2
  omega

private lemma prod_filter_gt_eq_prod_filter_lt {M : Type*} [CommMonoid M] {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (hσ : IsAdjacentMatching n σ) (g : Fin n → M) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (σ j).1 < j.1), g j) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < (σ i).1), g (σ i) := by
  symm
  refine Finset.prod_bij (fun i _ ↦ σ i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by rw [isAdjacentMatching_apply_apply hσ i]; exact hi.2⟩
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      isAdjacentMatching_apply_apply hσ j⟩
    rw [isAdjacentMatching_apply_apply hσ j]
    exact hj.2

/-- **Leibniz matching formula for unit-skew tridiagonal determinants**: over any commutative ring
`R`, `(unitSkewTridiag n β).det` equals the sum over `σ ∈ adjacentMatchingFinset n` of the product
of `β i` over fixed points `σ i = i`. -/
theorem det_unitSkewTridiag_eq_sum_adjacentMatching {R : Type*} [CommRing R] (n : ℕ)
    (β : Fin n → R) :
    (unitSkewTridiag n β).det =
      ∑ σ ∈ adjacentMatchingFinset n, ∏ i ∈ Finset.univ.filter (fun i ↦ σ i = i), β i := by
  rw [Matrix.det_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (IsAdjacentMatching n)]
  have hzero : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ¬IsAdjacentMatching n σ),
      Equiv.Perm.sign σ • ∏ i : Fin n, unitSkewTridiag n β (σ i) i = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [Finset.mem_filter] at hσ
    have hnot := hσ.2
    simp only [IsAdjacentMatching, not_forall, not_le] at hnot
    rcases hnot with ⟨i, hi⟩
    have hprod : (∏ j : Fin n, unitSkewTridiag n β (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (unitSkewTridiag_apply_of_nat_dist_gt_one n β hi)
    rw [hprod, smul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [mem_adjacentMatchingFinset] at hσ
  set S_eq := Finset.univ.filter (fun i : Fin n ↦ σ i = i)
  set S_lt := Finset.univ.filter (fun i : Fin n ↦ i.1 < (σ i).1)
  set S_gt := Finset.univ.filter (fun i : Fin n ↦ (σ i).1 < i.1)
  have huniv := fin_univ_eq_union_three σ
  have hprod_split : (∏ i : Fin n, unitSkewTridiag n β (σ i) i) =
      (∏ i ∈ S_eq, unitSkewTridiag n β (σ i) i) *
        (∏ i ∈ S_lt, unitSkewTridiag n β (σ i) i) *
        (∏ i ∈ S_gt, unitSkewTridiag n β (σ i) i) := by
    conv_lhs => rw [huniv]
    rw [Finset.prod_union (Finset.disjoint_union_left.mpr
      ⟨disjoint_filter_eq_gt σ, disjoint_filter_lt_gt σ⟩),
      Finset.prod_union (disjoint_filter_eq_lt σ)]
  have hp_eq : (∏ i ∈ S_eq, unitSkewTridiag n β (σ i) i) = ∏ i ∈ S_eq, β i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    rw [hi.2, unitSkewTridiag_apply_self]
  have hp_lt : (∏ i ∈ S_lt, unitSkewTridiag n β (σ i) i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    have hdist := (nat_dist_le_one_iff _ _).mp (hσ i)
    exact unitSkewTridiag_apply_succ_left n β (by omega)
  have hp_gt : (∏ i ∈ S_gt, unitSkewTridiag n β (σ i) i) = (-1 : R) ^ S_gt.card := by
    have hconst : (∏ i ∈ S_gt, unitSkewTridiag n β (σ i) i) = ∏ _i ∈ S_gt, (-1 : R) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hdist := (nat_dist_le_one_iff _ _).mp (hσ j)
      exact unitSkewTridiag_apply_succ_right n β (by omega)
    rw [hconst, Finset.prod_const]
  have hcard : S_gt.card = S_lt.card := by
    refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, by rw [isAdjacentMatching_apply_apply hσ j]; exact hj.2⟩
    · intro j₁ _ j₂ _ h
      exact σ.injective h
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        isAdjacentMatching_apply_apply hσ i⟩
      rw [isAdjacentMatching_apply_apply hσ i]
      exact hi.2
  rw [hprod_split, hp_eq, hp_lt, hp_gt, hcard, mul_one, sign_of_isAdjacentMatching hσ]
  have hsmul : ∀ (k : ℕ) (x : R), ((-1 : ℤˣ) ^ k) • x = (-1 : R) ^ k * x := by
    intro k x
    rw [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    simp
  rw [hsmul]
  calc (-1 : R) ^ S_lt.card * ((∏ i ∈ S_eq, β i) * (-1 : R) ^ S_lt.card)
      = (∏ i ∈ S_eq, β i) * ((-1 : R) ^ S_lt.card * (-1 : R) ^ S_lt.card) := by ring
    _ = (∏ i ∈ S_eq, β i) * ((-1 : R) * (-1 : R)) ^ S_lt.card := by rw [← mul_pow]
    _ = ∏ i ∈ S_eq, β i := by simp

/-- **Cleared-denominator polynomial matching formula**: over any field `F`, for `c d : Fin n → F`
with `∀ i, d i ≠ 0`, clearing denominators in `(unitSkewTridiag n (fun i ↦ c i / d i)).det` yields
the sum over `σ ∈ adjacentMatchingFinset n` of `∏_{σ i = i} c i * ∏_{i < σ i} d i * d (σ i)`. -/
theorem prod_mul_det_unitSkewTridiag_eq_sum_adjacentMatching {F : Type*} [Field F] (n : ℕ)
    (c d : Fin n → F) (hd : ∀ i, d i ≠ 0) :
    (∏ i, d i) * (unitSkewTridiag n (fun i ↦ c i / d i)).det =
      ∑ σ ∈ adjacentMatchingFinset n,
        (∏ i ∈ Finset.univ.filter (fun i ↦ σ i = i), c i) *
          (∏ i ∈ Finset.univ.filter (fun i ↦ i.1 < (σ i).1), d i * d (σ i)) := by
  rw [det_unitSkewTridiag_eq_sum_adjacentMatching, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [mem_adjacentMatchingFinset] at hσ
  set S_eq := Finset.univ.filter (fun i : Fin n ↦ σ i = i)
  set S_lt := Finset.univ.filter (fun i : Fin n ↦ i.1 < (σ i).1)
  set S_gt := Finset.univ.filter (fun i : Fin n ↦ (σ i).1 < i.1)
  have hd_split : (∏ i : Fin n, d i) =
      (∏ i ∈ S_eq, d i) * (∏ i ∈ S_lt, d i) * (∏ j ∈ S_gt, d j) := by
    conv_lhs => rw [fin_univ_eq_union_three σ]
    rw [Finset.prod_union (Finset.disjoint_union_left.mpr
      ⟨disjoint_filter_eq_gt σ, disjoint_filter_lt_gt σ⟩),
      Finset.prod_union (disjoint_filter_eq_lt σ)]
  have hcancel : (∏ i ∈ S_eq, d i) * (∏ i ∈ S_eq, c i / d i) = ∏ i ∈ S_eq, c i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ mul_div_cancel₀ (c i) (hd i)
  have hgt : (∏ j ∈ S_gt, d j) = ∏ i ∈ S_lt, d (σ i) :=
    prod_filter_gt_eq_prod_filter_lt hσ d
  have hpairs : (∏ i ∈ S_lt, d i) * (∏ i ∈ S_lt, d (σ i)) =
      ∏ i ∈ S_lt, d i * d (σ i) :=
    (Finset.prod_mul_distrib).symm
  calc (∏ i : Fin n, d i) * (∏ i ∈ S_eq, c i / d i)
      = ((∏ i ∈ S_eq, d i) * (∏ i ∈ S_lt, d i) * (∏ j ∈ S_gt, d j)) *
          (∏ i ∈ S_eq, c i / d i) := by rw [hd_split]
    _ = ((∏ i ∈ S_eq, d i) * (∏ i ∈ S_eq, c i / d i)) *
          ((∏ i ∈ S_lt, d i) * (∏ j ∈ S_gt, d j)) := by ring
    _ = (∏ i ∈ S_eq, c i) * (∏ i ∈ S_lt, d i * d (σ i)) := by
        rw [hcancel, hgt, hpairs]

/-- Fibonacci recurrence for the cardinality of `Matrix.adjacentMatchingFinset`:
`#(adjacentMatchingFinset (n + 2))` equals
`#(adjacentMatchingFinset (n + 1)) + #(adjacentMatchingFinset n)`. -/
theorem card_adjacentMatchingFinset_succ_succ (n : ℕ) :
    (adjacentMatchingFinset (n + 2)).card =
      (adjacentMatchingFinset (n + 1)).card + (adjacentMatchingFinset n).card := by
  have hcard : ∀ m : ℕ, (unitSkewTridiag m (fun _ ↦ (1 : ℤ))).det =
      ((adjacentMatchingFinset m).card : ℤ) := fun m ↦ by
    rw [det_unitSkewTridiag_eq_sum_adjacentMatching]
    simp
  have hrec := det_unitSkewTridiag_succ_succ n (fun _ ↦ (1 : ℤ))
  have h1 : ((fun _ : Fin (n + 2) ↦ (1 : ℤ)) ∘ Fin.succ) = fun _ ↦ 1 := rfl
  have h2 : ((fun _ : Fin (n + 2) ↦ (1 : ℤ)) ∘ Fin.succ ∘ Fin.succ) = fun _ ↦ 1 := rfl
  rw [h1, h2, hcard (n + 2), hcard (n + 1), hcard n] at hrec
  omega

/-- Cardinality of `adjacentMatchingFinset 4` is `5`. -/
theorem card_adjacentMatchingFinset_four :
    (adjacentMatchingFinset 4).card = 5 := by
  have h0 : (adjacentMatchingFinset 0).card = 1 := by
    rw [adjacentMatchingFinset_zero, Finset.card_singleton]
  have h1 : (adjacentMatchingFinset 1).card = 1 := by
    rw [adjacentMatchingFinset_one, Finset.card_singleton]
  have h2 : (adjacentMatchingFinset 2).card = 2 := by
    rw [card_adjacentMatchingFinset_succ_succ 0, h1, h0]
  have h3 : (adjacentMatchingFinset 3).card = 3 := by
    rw [card_adjacentMatchingFinset_succ_succ 1, h2, h1]
  rw [card_adjacentMatchingFinset_succ_succ 2, h3, h2]

/-! ### 4. Concrete `Fin 4` matching witness -/

section FinFourWitness

private lemma fin4_ne_of_apply {σ τ : Equiv.Perm (Fin 4)} (x : Fin 4) (hx : σ x ≠ τ x) :
    σ ≠ τ :=
  fun h ↦ hx (DFunLike.congr_fun h x)

/-- Explicit enumeration of the five adjacent matchings on `Fin 4`:
`{1, (0 1), (1 2), (2 3), (0 1)(2 3)}`. -/
theorem adjacentMatchingFinset_four :
    adjacentMatchingFinset 4 =
      {1, adjacentTransposition 4 0, adjacentTransposition 4 1, adjacentTransposition 4 2,
        adjacentTransposition 4 0 * adjacentTransposition 4 2} := by
  set s₀ := adjacentTransposition 4 0
  set s₁ := adjacentTransposition 4 1
  set s₂ := adjacentTransposition 4 2
  have hsub : {1, s₀, s₁, s₂, s₀ * s₂} ⊆ adjacentMatchingFinset 4 := by
    intro σ hσ
    rw [mem_adjacentMatchingFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl
    · exact isAdjacentMatching_one 4
    · exact isAdjacentMatching_adjacentTransposition 4 0
    · exact isAdjacentMatching_adjacentTransposition 4 1
    · exact isAdjacentMatching_adjacentTransposition 4 2
    · have hpair : ([0, 2] : List (Fin 3)).Pairwise (fun i j ↦ 1 < Nat.dist i.1 j.1) := by
        simp [Nat.dist]
      simpa [s₀, s₂] using
        isAdjacentMatching_of_disjoint_list (n := 4) ([0, 2] : List (Fin 3)) hpair
  have hne_1_s0 : (1 : Equiv.Perm (Fin 4)) ≠ s₀ := fin4_ne_of_apply 0 (by decide)
  have hne_1_s1 : (1 : Equiv.Perm (Fin 4)) ≠ s₁ := fin4_ne_of_apply 1 (by decide)
  have hne_1_s2 : (1 : Equiv.Perm (Fin 4)) ≠ s₂ := fin4_ne_of_apply 2 (by decide)
  have hne_1_s02 : (1 : Equiv.Perm (Fin 4)) ≠ s₀ * s₂ := fin4_ne_of_apply 0 (by decide)
  have hne_s0_s1 : s₀ ≠ s₁ := fin4_ne_of_apply 0 (by decide)
  have hne_s0_s2 : s₀ ≠ s₂ := fin4_ne_of_apply 0 (by decide)
  have hne_s0_s02 : s₀ ≠ s₀ * s₂ := fin4_ne_of_apply 2 (by decide)
  have hne_s1_s2 : s₁ ≠ s₂ := fin4_ne_of_apply 1 (by decide)
  have hne_s1_s02 : s₁ ≠ s₀ * s₂ := fin4_ne_of_apply 0 (by decide)
  have hne_s2_s02 : s₂ ≠ s₀ * s₂ := fin4_ne_of_apply 0 (by decide)
  have hcard5 : ({1, s₀, s₁, s₂, s₀ * s₂} : Finset (Equiv.Perm (Fin 4))).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_s2_s02]
    · simp [hne_s1_s2, hne_s1_s02]
    · simp [hne_s0_s1, hne_s0_s2, hne_s0_s02]
    · simp [hne_1_s0, hne_1_s1, hne_1_s2, hne_1_s02]
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_adjacentMatchingFinset_four, hcard5])).symm

/-- **Concrete `Fin 4` matching witness**: explicit 5-term expansion of `(unitSkewTridiag 4 β).det`
over any commutative ring `R`. -/
theorem unitSkewTridiag_fin_four_witness {R : Type*} [CommRing R] (β : Fin 4 → R) :
    (unitSkewTridiag 4 β).det =
      β 0 * β 1 * β 2 * β 3 + β 2 * β 3 + β 0 * β 3 + β 0 * β 1 + 1 := by
  rw [det_unitSkewTridiag_eq_sum_adjacentMatching, adjacentMatchingFinset_four]
  set s₀ := adjacentTransposition 4 0
  set s₁ := adjacentTransposition 4 1
  set s₂ := adjacentTransposition 4 2
  have hne_1_s0 : (1 : Equiv.Perm (Fin 4)) ≠ s₀ := fin4_ne_of_apply 0 (by decide)
  have hne_1_s1 : (1 : Equiv.Perm (Fin 4)) ≠ s₁ := fin4_ne_of_apply 1 (by decide)
  have hne_1_s2 : (1 : Equiv.Perm (Fin 4)) ≠ s₂ := fin4_ne_of_apply 2 (by decide)
  have hne_1_s02 : (1 : Equiv.Perm (Fin 4)) ≠ s₀ * s₂ := fin4_ne_of_apply 0 (by decide)
  have hne_s0_s1 : s₀ ≠ s₁ := fin4_ne_of_apply 0 (by decide)
  have hne_s0_s2 : s₀ ≠ s₂ := fin4_ne_of_apply 0 (by decide)
  have hne_s0_s02 : s₀ ≠ s₀ * s₂ := fin4_ne_of_apply 2 (by decide)
  have hne_s1_s2 : s₁ ≠ s₂ := fin4_ne_of_apply 1 (by decide)
  have hne_s1_s02 : s₁ ≠ s₀ * s₂ := fin4_ne_of_apply 0 (by decide)
  have hne_s2_s02 : s₂ ≠ s₀ * s₂ := fin4_ne_of_apply 0 (by decide)
  rw [Finset.sum_insert (by simp [hne_1_s0, hne_1_s1, hne_1_s2, hne_1_s02]),
    Finset.sum_insert (by simp [hne_s0_s1, hne_s0_s2, hne_s0_s02]),
    Finset.sum_insert (by simp [hne_s1_s2, hne_s1_s02]),
    Finset.sum_insert (by simp [hne_s2_s02]),
    Finset.sum_singleton]
  have hf1 : Finset.univ.filter (fun i : Fin 4 ↦ (1 : Equiv.Perm (Fin 4)) i = i) = Finset.univ := by
    decide
  have hfs0 : Finset.univ.filter (fun i : Fin 4 ↦ s₀ i = i) = {2, 3} := by
    decide
  have hfs1 : Finset.univ.filter (fun i : Fin 4 ↦ s₁ i = i) = {0, 3} := by
    decide
  have hfs2 : Finset.univ.filter (fun i : Fin 4 ↦ s₂ i = i) = {0, 1} := by
    decide
  have hfs02 : Finset.univ.filter (fun i : Fin 4 ↦ (s₀ * s₂) i = i) = ∅ := by
    decide
  rw [hf1, hfs0, hfs1, hfs2, hfs02]
  simp only [Fin.prod_univ_four, Finset.prod_empty]
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  ring

/-- Concrete `Fin 4` cleared-denominator 5-term witness over any field `F`. -/
theorem prod_mul_det_unitSkewTridiag_fin_four_witness {F : Type*} [Field F]
    (c d : Fin 4 → F) (hd : ∀ i, d i ≠ 0) :
    (d 0 * d 1 * d 2 * d 3) * (unitSkewTridiag 4 (fun i ↦ c i / d i)).det =
      c 0 * c 1 * c 2 * c 3 + d 0 * d 1 * c 2 * c 3 + c 0 * d 1 * d 2 * c 3 +
        c 0 * c 1 * d 2 * d 3 + d 0 * d 1 * d 2 * d 3 := by
  have h4 := unitSkewTridiag_fin_four_witness (fun i ↦ c i / d i)
  rw [h4]
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  have hd3 := hd 3
  field_simp

end FinFourWitness

end AdjacentMatchings

end Matrix
