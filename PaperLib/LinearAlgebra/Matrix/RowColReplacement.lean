/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Row and Column Replacement Determinant Identities

This module defines finite-set row and column replacement operations `Matrix.replaceRows` and
`Matrix.replaceCols` on matrices, equips them with a `@[simp]` simplification API, and proves
row/column-replacement determinant sum identities over arbitrary commutative rings under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Matrix.replaceRows`, `Matrix.replaceCols`: replace the rows (respectively, columns) indexed by
  a `Finset` with those of a second matrix.

## Main results

- `Matrix.replaceRows_apply`, `Matrix.replaceCols_apply`, `Matrix.replaceRows_empty`,
  `Matrix.replaceCols_empty`, `Matrix.replaceRows_self`, `Matrix.replaceCols_self`,
  `Matrix.replaceRows_singleton_eq_updateRow`, `Matrix.replaceCols_singleton_eq_updateCol`,
  `Matrix.transpose_replaceRows`, `Matrix.transpose_replaceCols`: `@[simp]` API for entrywise
  evaluation, empty, self, and singleton replacements, and transposition.
- `Matrix.sum_det_replaceRows_eq_sum_det_replaceCols`: equality of the sums of determinants over
  all `r`-element subsets of rows and `r`-element subsets of columns.
- `Matrix.sum_det_replaceRow_eq_sum_det_replaceCol`: single-row vs. single-column replacement
  determinant sum identity.
- `Matrix.sum_det_shiftRow`: sum of determinants obtained by shifting one row at a time in an
  `(n + 1) × (n + 2)` matrix equals the determinant obtained by shifting only the last column.
- `Matrix.sum_det_shiftRow_sub_rowScale`, `Matrix.sum_det_shiftRow_sub_colScale`: scaled
  row-perturbation and column-perturbation variants of the shifted-row determinant sum identity.
- `Matrix.det_eq_mul_det_init_of_last_row`: determinant factorization along a last row whose
  leading `n` entries vanish.
- `Matrix.sum_det_replace_fin2_witness`, `Matrix.sum_det_shiftRow_fin3_witness`,
  `Matrix.det_last_row_zero_fin3_witness`: concrete `2 × 2` and `3 × 3` matrix witnesses over `ℤ`
  constructed via `Matrix.of`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd edition, Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
- S. Lang, *Algebra*, 3rd edition, Graduate Texts in Mathematics **211**, Springer, New York, 2002,
  ISBN 978-0-387-95385-4, doi:10.1007/978-1-4613-0041-0.

## Tags

matrix, determinant, row replacement, column replacement, multilinearity
-/

public section

namespace Matrix

/-! ### 1. Row and column replacement operations and `@[simp]` API -/

section ReplaceAPI

/-- Replace the rows of `P` indexed by `K` with the corresponding rows of `Q`. -/
@[expose]
def replaceRows {m n R : Type*} (P Q : Matrix m n R) (K : Finset m)
    [DecidablePred (· ∈ K)] : Matrix m n R :=
  Matrix.of fun i j ↦ if i ∈ K then Q i j else P i j

/-- Replace the columns of `P` indexed by `K` with the corresponding columns of `Q`. -/
@[expose]
def replaceCols {m n R : Type*} (P Q : Matrix m n R) (K : Finset n)
    [DecidablePred (· ∈ K)] : Matrix m n R :=
  Matrix.of fun i j ↦ if j ∈ K then Q i j else P i j

/-- Entrywise evaluation of `Matrix.replaceRows`. -/
@[simp, grind =]
theorem replaceRows_apply {m n R : Type*} (P Q : Matrix m n R) (K : Finset m)
    [DecidablePred (· ∈ K)] (i : m) (j : n) :
    P.replaceRows Q K i j = if i ∈ K then Q i j else P i j :=
  rfl

/-- Entrywise evaluation of `Matrix.replaceCols`. -/
@[simp, grind =]
theorem replaceCols_apply {m n R : Type*} (P Q : Matrix m n R) (K : Finset n)
    [DecidablePred (· ∈ K)] (i : m) (j : n) :
    P.replaceCols Q K i j = if j ∈ K then Q i j else P i j :=
  rfl

/-- Replacing no rows leaves the matrix unchanged. -/
@[simp, grind =]
theorem replaceRows_empty {m n R : Type*} (P Q : Matrix m n R)
    [DecidablePred (· ∈ (∅ : Finset m))] :
    P.replaceRows Q ∅ = P := by
  ext i j
  simp

/-- Replacing no columns leaves the matrix unchanged. -/
@[simp, grind =]
theorem replaceCols_empty {m n R : Type*} (P Q : Matrix m n R)
    [DecidablePred (· ∈ (∅ : Finset n))] :
    P.replaceCols Q ∅ = P := by
  ext i j
  simp

/-- Replacing rows with the same matrix leaves it unchanged. -/
@[simp, grind =]
theorem replaceRows_self {m n R : Type*} (P : Matrix m n R) (K : Finset m)
    [DecidablePred (· ∈ K)] :
    P.replaceRows P K = P := by
  ext i j
  simp

/-- Replacing columns with the same matrix leaves it unchanged. -/
@[simp, grind =]
theorem replaceCols_self {m n R : Type*} (P : Matrix m n R) (K : Finset n)
    [DecidablePred (· ∈ K)] :
    P.replaceCols P K = P := by
  ext i j
  simp

/-- Replacing a singleton row set `{i}` agrees with `Matrix.updateRow`. -/
@[simp, grind =]
theorem replaceRows_singleton_eq_updateRow {m n R : Type*} [DecidableEq m]
    (P Q : Matrix m n R) (i : m) :
    P.replaceRows Q {i} = P.updateRow i (Q i) := by
  ext i' j
  by_cases h : i' = i <;> simp [updateRow_apply, h]

/-- Replacing a singleton column set `{j}` agrees with `Matrix.updateCol`. -/
@[simp, grind =]
theorem replaceCols_singleton_eq_updateCol {m n R : Type*} [DecidableEq n]
    (P Q : Matrix m n R) (j : n) :
    P.replaceCols Q {j} = P.updateCol j (fun i ↦ Q i j) := by
  ext i j'
  by_cases h : j' = j <;> simp [h]

/-- Transposing `P.replaceRows Q K` turns row replacement into column replacement. -/
@[simp, grind =]
theorem transpose_replaceRows {m n R : Type*} (P Q : Matrix m n R) (K : Finset m)
    [DecidablePred (· ∈ K)] :
    (P.replaceRows Q K)ᵀ = Pᵀ.replaceCols Qᵀ K :=
  rfl

/-- Transposing `P.replaceCols Q K` turns column replacement into row replacement. -/
@[simp, grind =]
theorem transpose_replaceCols {m n R : Type*} (P Q : Matrix m n R) (K : Finset n)
    [DecidablePred (· ∈ K)] :
    (P.replaceCols Q K)ᵀ = Pᵀ.replaceRows Qᵀ K :=
  rfl

end ReplaceAPI

/-! ### 2. Determinant sums under row and column replacement -/

section DeterminantSums

/-- Summing determinants over all `r`-element row-replacement subsets equals summing over all
`r`-element column-replacement subsets. -/
theorem sum_det_replaceRows_eq_sum_det_replaceCols {n : ℕ} {R : Type*} [CommRing R]
    (P Q : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    ∑ K ∈ Finset.powersetCard r Finset.univ, (P.replaceRows Q K).det =
      ∑ K ∈ Finset.powersetCard r Finset.univ, (P.replaceCols Q K).det := by
  simp_rw [Matrix.det_apply]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.powersetCard r Finset.univ)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Finset.sum_nbij (fun K ↦ K.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro K hK
    rw [Finset.mem_powersetCard] at hK ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hK.2]⟩
  · intro K₁ _ K₂ _ h
    exact Finset.map_injective σ.symm.toEmbedding h
  · intro K' hK'
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hK'
    refine ⟨K'.map σ.toEmbedding, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map, hK'.2]⟩, ?_⟩
    ext i
    simp
  · intro K _
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp

/-- Summing determinants over all single-row replacements equals summing over all single-column
replacements. -/
theorem sum_det_replaceRow_eq_sum_det_replaceCol {n : ℕ} {R : Type*} [CommRing R]
    (P Q : Matrix (Fin n) (Fin n) R) :
    ∑ k : Fin n, (P.updateRow k (Q k)).det =
      ∑ k : Fin n, (P.updateCol k (fun i ↦ Q i k)).det := by
  have h := sum_det_replaceRows_eq_sum_det_replaceCols P Q 1
  simpa [Finset.powersetCard_one] using h

/-- Summing the determinants obtained by shifting one row at a time in an `(n + 1) × (n + 2)`
array `u` equals the determinant obtained by shifting only the last column. -/
theorem sum_det_shiftRow {n : ℕ} {R : Type*} [CommRing R]
    (u : Fin (n + 1) → Fin (n + 2) → R) :
    ∑ k : Fin (n + 1),
      (Matrix.of fun i j : Fin (n + 1) ↦
        u i (if k = i then j.succ else j.castSucc)).det =
    (Matrix.of fun i j : Fin (n + 1) ↦
      u i (if Fin.last n = j then j.succ else j.castSucc)).det := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦ u i j.castSucc
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦ u i j.succ
  have hrow : ∀ k : Fin (n + 1),
      (Matrix.of fun i j : Fin (n + 1) ↦ u i (if k = i then j.succ else j.castSucc)) =
        P.updateRow k (Q k) := by
    intro k
    ext i j
    by_cases hik : i = k
    · subst hik
      simp [P, Q, updateRow_self]
    · have hki : k ≠ i := Ne.symm hik
      simp [P, updateRow_ne hik, hki]
  simp_rw [hrow, sum_det_replaceRow_eq_sum_det_replaceCol P Q]
  rw [Finset.sum_eq_single (Fin.last n)]
  · congr 1
    ext i j
    by_cases hjn : j = Fin.last n
    · subst hjn
      simp [P, Q, updateCol_self]
    · have hnj : Fin.last n ≠ j := Ne.symm hjn
      simp [P, updateCol_ne hjn, hnj]
  · intro k _ hk
    obtain ⟨m, rfl⟩ := Fin.eq_castSucc_of_ne_last hk
    refine det_zero_of_column_eq (Fin.castSucc_lt_succ (i := m)).ne fun i ↦ ?_
    rw [updateCol_self, updateCol_ne (Fin.castSucc_lt_succ (i := m)).ne']
    simp [P, Q, Fin.castSucc_succ]
  · simp

private lemma sum_det_shiftRow_sub {n : ℕ} {R : Type*} [CommRing R]
    (u : Fin (n + 1) → Fin (n + 2) → R)
    (D : Fin (n + 1) → Fin (n + 1) → R) :
    ∑ k : Fin (n + 1),
      (Matrix.of fun i j : Fin (n + 1) ↦
        u i (if k = i then j.succ else j.castSucc) -
          if k = i then D i j else 0).det =
    (Matrix.of fun i j : Fin (n + 1) ↦
      u i (if Fin.last n = j then j.succ else j.castSucc)).det -
    ∑ k : Fin (n + 1),
      ((Matrix.of fun i j : Fin (n + 1) ↦ u i j.castSucc).updateRow k (D k)).det := by
  let B : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    fun k ↦ Matrix.of fun i j ↦ u i (if k = i then j.succ else j.castSucc)
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j ↦ u i j.castSucc
  have hdet : ∀ k : Fin (n + 1),
      (Matrix.of fun i j : Fin (n + 1) ↦
        u i (if k = i then j.succ else j.castSucc) -
          if k = i then D i j else 0).det =
        (B k).det - (C.updateRow k (D k)).det := by
    intro k
    have hmat :
        (Matrix.of fun i j : Fin (n + 1) ↦
          u i (if k = i then j.succ else j.castSucc) -
            if k = i then D i j else 0) =
          (B k).updateRow k ((B k) k + (-1 : R) • D k) := by
      ext i j
      by_cases hik : i = k
      · subst hik
        simp [B, updateRow_self, sub_eq_add_neg]
      · have hki : k ≠ i := Ne.symm hik
        simp [B, updateRow_ne hik, hki]
    have hupd : (B k).updateRow k (D k) = C.updateRow k (D k) := by
      ext i j
      by_cases hik : i = k
      · subst hik
        simp [updateRow_self]
      · have hki : k ≠ i := Ne.symm hik
        simp [B, C, updateRow_ne hik, hki]
    rw [hmat, det_updateRow_add, det_updateRow_smul, updateRow_eq_self, hupd]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hdet k, Finset.sum_sub_distrib]
  dsimp only [B, C]
  rw [sum_det_shiftRow u]

/-- Row-scaled perturbation of `Matrix.sum_det_shiftRow`: subtracting `p k` times the unshifted
row `k` inside the `k`-th summand subtracts `(∑ k, p k)` times the unshifted determinant. -/
theorem sum_det_shiftRow_sub_rowScale {n : ℕ} {R : Type*} [CommRing R]
    (u : Fin (n + 1) → Fin (n + 2) → R) (p : Fin (n + 1) → R) :
    ∑ k : Fin (n + 1),
      (Matrix.of fun i j : Fin (n + 1) ↦
        u i (if k = i then j.succ else j.castSucc) -
          if k = i then p i * u i j.castSucc else 0).det =
    (Matrix.of fun i j : Fin (n + 1) ↦
      u i (if Fin.last n = j then j.succ else j.castSucc)).det -
    (∑ k : Fin (n + 1), p k) *
      (Matrix.of fun i j : Fin (n + 1) ↦ u i j.castSucc).det := by
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦ u i j.castSucc
  rw [sum_det_shiftRow_sub u (fun i j ↦ p i * u i j.castSucc), Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul :
      C.updateRow k (fun j ↦ p k * u k j.castSucc) = C.updateRow k (p k • C k) := by
    ext i j
    by_cases hik : i = k
    · subst hik
      simp [C, updateRow_self]
    · simp [updateRow_ne hik]
  rw [show (Matrix.of fun i j : Fin (n + 1) ↦ u i j.castSucc) = C from rfl, hsmul,
    det_updateRow_smul, updateRow_eq_self]

/-- Column-scaled perturbation of `Matrix.sum_det_shiftRow`: subtracting `p j` times entry `(k, j)`
of the unshifted matrix inside the `k`-th summand subtracts `(∑ k, p k)` times the unshifted
determinant. -/
theorem sum_det_shiftRow_sub_colScale {n : ℕ} {R : Type*} [CommRing R]
    (u : Fin (n + 1) → Fin (n + 2) → R) (p : Fin (n + 1) → R) :
    ∑ k : Fin (n + 1),
      (Matrix.of fun i j : Fin (n + 1) ↦
        u i (if k = i then j.succ else j.castSucc) -
          if k = i then p j * u i j.castSucc else 0).det =
    (Matrix.of fun i j : Fin (n + 1) ↦
      u i (if Fin.last n = j then j.succ else j.castSucc)).det -
    (∑ k : Fin (n + 1), p k) *
      (Matrix.of fun i j : Fin (n + 1) ↦ u i j.castSucc).det := by
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦ u i j.castSucc
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦ p j * u i j.castSucc
  rw [sum_det_shiftRow_sub u (fun i j ↦ p j * u i j.castSucc),
    show (Matrix.of fun i j : Fin (n + 1) ↦ u i j.castSucc) = C from rfl,
    show (fun k : Fin (n + 1) ↦ (C.updateRow k fun j ↦ p j * u k j.castSucc).det) =
      (fun k : Fin (n + 1) ↦ (C.updateRow k (D k)).det) from rfl,
    sum_det_replaceRow_eq_sum_det_replaceCol C D, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul : C.updateCol k (fun i ↦ D i k) = C.updateCol k (p k • fun i ↦ C i k) := by
    ext i j
    by_cases hjk : j = k
    · subst hjk
      simp [C, D, updateCol_self]
    · simp [updateCol_ne hjk]
  rw [hsmul, det_updateCol_smul, updateCol_eq_self]

/-- If the first `n` entries of the last row of an `(n + 1) × (n + 1)` matrix `A` vanish, then
`A.det` equals `A (Fin.last n) (Fin.last n)` times the leading `n × n` principal minor. -/
theorem det_eq_mul_det_init_of_last_row {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ j : Fin n, A (Fin.last n) j.castSucc = 0) :
    A.det = A (Fin.last n) (Fin.last n) * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_succ_row A (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · rw [Fin.succAbove_last, Fin.val_last, Even.neg_one_pow ⟨n, rfl⟩, one_mul]
  · intro j _ hj
    obtain ⟨m, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    rw [h m, mul_zero, zero_mul]
  · simp

end DeterminantSums

/-! ### 3. Concrete low-dimensional matrix witnesses -/

section Witnesses

/-- Concrete `2 × 2` non-vacuity witness over `ℤ` for
`Matrix.sum_det_replaceRows_eq_sum_det_replaceCols` and
`Matrix.sum_det_replaceRow_eq_sum_det_replaceCol`, exhibiting non-commuting matrices `P` and `Q`
whose individual row- and column-replacement determinants differ while their sums coincide. -/
theorem sum_det_replace_fin2_witness :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℤ,
      P * Q ≠ Q * P ∧
      (P.updateRow 0 (Q 0)).det ≠ (P.updateCol 0 (fun i ↦ Q i 0)).det ∧
      ∑ K ∈ Finset.powersetCard 1 Finset.univ, (P.replaceRows Q K).det =
        ∑ K ∈ Finset.powersetCard 1 Finset.univ, (P.replaceCols Q K).det ∧
      ∑ k : Fin 2, (P.updateRow k (Q k)).det =
        ∑ k : Fin 2, (P.updateCol k (fun i ↦ Q i k)).det := by
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 3
    | 1, 1 => 5
  let Q : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 4
    | 1, 1 => 3
  refine ⟨P, Q, ?_, ?_, sum_det_replaceRows_eq_sum_det_replaceCols P Q 1,
    sum_det_replaceRow_eq_sum_det_replaceCol P Q⟩
  · intro h
    have h00 : (P * Q) 0 0 = (Q * P) 0 0 := congrFun (congrFun h 0) 0
    revert h00
    decide
  · decide

/-- Concrete `3 × 3` non-vacuity witness over `ℤ` for `Matrix.sum_det_shiftRow`,
`Matrix.sum_det_shiftRow_sub_rowScale`, and `Matrix.sum_det_shiftRow_sub_colScale` with
non-vanishing off-diagonal entries and nonzero scaling weights. -/
theorem sum_det_shiftRow_fin3_witness :
    ∃ (u : Fin 3 → Fin 4 → ℤ) (p : Fin 3 → ℤ),
      (∑ k : Fin 3, p k) ≠ 0 ∧
      ∑ k : Fin 3,
        (Matrix.of fun i j : Fin 3 ↦
          u i (if k = i then j.succ else j.castSucc)).det =
      (Matrix.of fun i j : Fin 3 ↦
        u i (if Fin.last 2 = j then j.succ else j.castSucc)).det ∧
      ∑ k : Fin 3,
        (Matrix.of fun i j : Fin 3 ↦
          u i (if k = i then j.succ else j.castSucc) -
            if k = i then p i * u i j.castSucc else 0).det =
      (Matrix.of fun i j : Fin 3 ↦
        u i (if Fin.last 2 = j then j.succ else j.castSucc)).det -
      (∑ k : Fin 3, p k) *
        (Matrix.of fun i j : Fin 3 ↦ u i j.castSucc).det ∧
      ∑ k : Fin 3,
        (Matrix.of fun i j : Fin 3 ↦
          u i (if k = i then j.succ else j.castSucc) -
            if k = i then p j * u i j.castSucc else 0).det =
      (Matrix.of fun i j : Fin 3 ↦
        u i (if Fin.last 2 = j then j.succ else j.castSucc)).det -
      (∑ k : Fin 3, p k) *
        (Matrix.of fun i j : Fin 3 ↦ u i j.castSucc).det := by
  let u : Fin 3 → Fin 4 → ℤ := fun
    | 0, 0 => 1
    | 0, 1 => 2
    | 0, 2 => 0
    | 0, 3 => 3
    | 1, 0 => 4
    | 1, 1 => 1
    | 1, 2 => 5
    | 1, 3 => 2
    | 2, 0 => 2
    | 2, 1 => 3
    | 2, 2 => 1
    | 2, 3 => 6
  let p : Fin 3 → ℤ := fun
    | 0 => 2
    | 1 => -1
    | 2 => 3
  exact ⟨u, p, by decide, sum_det_shiftRow u, sum_det_shiftRow_sub_rowScale u p,
    sum_det_shiftRow_sub_colScale u p⟩

/-- Concrete `3 × 3` witness over `ℤ` for `Matrix.det_eq_mul_det_init_of_last_row` with nonzero
off-diagonal upper-triangular entries and nonzero corner determinant. -/
theorem det_last_row_zero_fin3_witness :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      A 0 1 ≠ 0 ∧
      (∀ j : Fin 2, A (Fin.last 2) j.castSucc = 0) ∧
      A.det = A (Fin.last 2) (Fin.last 2) * (A.submatrix Fin.castSucc Fin.castSucc).det ∧
      A.det = 35 := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun
    | 0, 0 => 2
    | 0, 1 => 3
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 1 => 5
    | 1, 2 => 4
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 5
  refine ⟨A, by decide, ?_, det_eq_mul_det_init_of_last_row A ?_, by decide⟩ <;>
    · intro j
      fin_cases j <;> rfl

end Witnesses

end Matrix
