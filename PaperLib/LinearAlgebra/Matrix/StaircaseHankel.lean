/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.PronyMethod.Hankel
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import PaperLib.LinearAlgebra.Matrix.PluckerDeterminants
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Fintype.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# Staircase Block Matrices, Block-Laplace Plücker, Corner Schur Complements, and Hankel Condensation

This module provides structural determinantal tools for staircase block matrices, generalized
row-deletion Plücker and Desnanot–Jacobi identities, block-Laplace Plücker decompositions,
corner Schur complements, and Hankel Desnanot–Jacobi recurrences over arbitrary commutative
rings and fields.

## Main declarations

* **Staircase block matrices and trailing submatrices**: `PaperLib.Matrix.staircaseMatrix`,
  `PaperLib.Matrix.staircaseFinMatrix`, `PaperLib.Matrix.maxTrailingSubmatrix`.
* **Row-deletion Plücker and general Desnanot–Jacobi**: `PaperLib.Matrix.rowPluckerAugment`,
  `PaperLib.Matrix.det_rowPlucker_four`, `PaperLib.Matrix.det_submatrix_plucker_four`,
  `PaperLib.Matrix.deleteTwoSubmatrix`, `PaperLib.Matrix.det_deleteTwo_desnanotJacobi`.
* **Block-Laplace Plücker identity**: `PaperLib.Matrix.vertStack`,
  `PaperLib.Matrix.det_blockLaplace`, `PaperLib.Matrix.det_blockLaplace_plucker`,
  `PaperLib.Matrix.det_submatrix_blockLaplace_plucker`.
* **Corner Schur complements and Hankel Desnanot–Jacobi**: `PaperLib.Matrix.leftCornerSchur`,
  `PaperLib.Matrix.rightCornerSchur`, `PaperLib.Matrix.det_leftCornerSchur`,
  `PaperLib.Matrix.det_rightCornerSchur`, `PaperLib.Matrix.det_hankel_desnanotJacobi`,
  `PaperLib.Matrix.signedHankelDet`, `PaperLib.Matrix.det_signedHankel_desnanotJacobi`.
-/

public section

noncomputable section

open Equiv Finset
open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Staircase block matrices and maximal trailing submatrices -/

section StaircaseBlock

/-- Staircase block matrix built from an `n × n` matrix `X`, block lengths `len : Fin p → ℕ`, and
block row selections `rows : (m : Fin p) → Fin (len m) → Fin n`. Block `m` occupies columns
`m, ..., m + n - 1` inside `Fin (n + (p - 1))`, with zeros outside. -/
def staircaseMatrix {n p : ℕ} {R : Type*} [Zero R] (X : Matrix (Fin n) (Fin n) R)
    (len : Fin p → ℕ) (rows : (m : Fin p) → Fin (len m) → Fin n) :
    Matrix ((m : Fin p) × Fin (len m)) (Fin (n + (p - 1))) R :=
  Matrix.of fun i j ↦
    if _ : i.1.1 ≤ j.1 ∧ j.1 < i.1.1 + n then X (rows i.1 i.2) ⟨j.1 - i.1.1, by omega⟩ else 0

theorem staircaseMatrix_def {n p : ℕ} {R : Type*} [Zero R] (X : Matrix (Fin n) (Fin n) R)
    (len : Fin p → ℕ) (rows : (m : Fin p) → Fin (len m) → Fin n) :
    staircaseMatrix X len rows = Matrix.of fun i j ↦
      if _ : i.1.1 ≤ j.1 ∧ j.1 < i.1.1 + n then
        X (rows i.1 i.2) ⟨j.1 - i.1.1, by omega⟩ else 0 := by rfl

@[simp, grind =] theorem staircaseMatrix_apply {n p : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) (len : Fin p → ℕ)
    (rows : (m : Fin p) → Fin (len m) → Fin n) (i : (m : Fin p) × Fin (len m))
    (j : Fin (n + (p - 1))) :
    staircaseMatrix X len rows i j =
      if _ : i.1.1 ≤ j.1 ∧ j.1 < i.1.1 + n then
        X (rows i.1 i.2) ⟨j.1 - i.1.1, by omega⟩ else 0 := by rfl

theorem staircaseMatrix_apply_of_mem {n p : ℕ} {R : Type*} [Zero R] (X : Matrix (Fin n) (Fin n) R)
    (len : Fin p → ℕ) (rows : (m : Fin p) → Fin (len m) → Fin n)
    (i : (m : Fin p) × Fin (len m)) (j : Fin (n + (p - 1)))
    (hi : i.1.1 ≤ j.1) (hj : j.1 < i.1.1 + n) :
    staircaseMatrix X len rows i j = X (rows i.1 i.2) ⟨j.1 - i.1.1, by omega⟩ := by simp [hi, hj]

theorem staircaseMatrix_apply_of_not_mem {n p : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) (len : Fin p → ℕ) (rows : (m : Fin p) → Fin (len m) → Fin n)
    (i : (m : Fin p) × Fin (len m)) (j : Fin (n + (p - 1)))
    (h : ¬ (i.1.1 ≤ j.1 ∧ j.1 < i.1.1 + n)) :
    staircaseMatrix X len rows i j = 0 := by simp [h]

/-- Lexicographically flattened `Fin`-indexed staircase block matrix of size
`(∑ m, len m) × (n + (p - 1))`. -/
def staircaseFinMatrix {n p : ℕ} {R : Type*} [Zero R] (X : Matrix (Fin n) (Fin n) R)
    (len : Fin p → ℕ) (rows : (m : Fin p) → Fin (len m) → Fin n) :
    Matrix (Fin (∑ m : Fin p, len m)) (Fin (n + (p - 1))) R :=
  (staircaseMatrix X len rows).submatrix finSigmaFinEquiv.symm id

theorem staircaseFinMatrix_def {n p : ℕ} {R : Type*} [Zero R] (X : Matrix (Fin n) (Fin n) R)
    (len : Fin p → ℕ) (rows : (m : Fin p) → Fin (len m) → Fin n) :
    staircaseFinMatrix X len rows =
      (staircaseMatrix X len rows).submatrix finSigmaFinEquiv.symm id := by rfl

@[simp, grind =] theorem staircaseFinMatrix_apply {n p : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) (len : Fin p → ℕ)
    (rows : (m : Fin p) → Fin (len m) → Fin n) (i : Fin (∑ m : Fin p, len m))
    (j : Fin (n + (p - 1))) :
    staircaseFinMatrix X len rows i j =
      staircaseMatrix X len rows (finSigmaFinEquiv.symm i) j := by rfl

theorem staircaseFinMatrix_finSigmaFinEquiv {n p : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) (len : Fin p → ℕ) (rows : (m : Fin p) → Fin (len m) → Fin n)
    (i : (m : Fin p) × Fin (len m)) (j : Fin (n + (p - 1))) :
    staircaseFinMatrix X len rows (finSigmaFinEquiv i) j = staircaseMatrix X len rows i j := by
  simp [staircaseFinMatrix_apply]

theorem staircaseMatrix_map {n p : ℕ} {R S : Type*} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (X : Matrix (Fin n) (Fin n) R) (len : Fin p → ℕ) (rows : (m : Fin p) → Fin (len m) → Fin n) :
    (staircaseMatrix X len rows).map f = staircaseMatrix (X.map f) len rows := by
  ext i j; by_cases h : i.1.1 ≤ j.1 ∧ j.1 < i.1.1 + n <;> simp [h, hf]

theorem staircaseFinMatrix_map {n p : ℕ} {R S : Type*} [Zero R] [Zero S] (f : R → S)
    (hf : f 0 = 0) (X : Matrix (Fin n) (Fin n) R) (len : Fin p → ℕ)
    (rows : (m : Fin p) → Fin (len m) → Fin n) :
    (staircaseFinMatrix X len rows).map f = staircaseFinMatrix (X.map f) len rows := by
  ext i j; simp only [map_apply, staircaseFinMatrix_apply, staircaseMatrix_apply]
  split_ifs <;> simp [hf]

/-- Prepending an empty `0`-length block to `staircaseMatrix` shifts columns right by `1`. -/
theorem staircaseMatrix_prependZero_succ {n p : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) (len : Fin p → ℕ) (rows : (m : Fin p) → Fin (len m) → Fin n)
    (rows' : (k : Fin (p + 1)) → Fin (Fin.cons (α := fun _ ↦ ℕ) 0 len k) → Fin n)
    (hrows' : ∀ (k : Fin p) (x : Fin (len k)),
      rows' k.succ (Fin.cast (Fin.cons_succ (α := fun _ ↦ ℕ) 0 len k).symm x) = rows k x)
    (m : Fin p) (r : Fin (len m)) (j : Fin (n + (p - 1))) :
    staircaseMatrix X (Fin.cons (α := fun _ ↦ ℕ) 0 len) rows'
        ⟨m.succ, Fin.cast (Fin.cons_succ (α := fun _ ↦ ℕ) 0 len m).symm r⟩
        (Fin.cast (by have := m.isLt; omega) j.succ) =
      staircaseMatrix X len rows ⟨m, r⟩ j := by
  simp only [staircaseMatrix_apply, Fin.val_cast, Fin.val_succ]
  by_cases h : m.1 ≤ j.1 ∧ j.1 < m.1 + n
  · have h' : m.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 < m.1 + 1 + n := by omega
    simp only [h, h', hrows' m r]; exact congrArg (X (rows m r)) (Fin.ext (by simp))
  · have h' : ¬ (m.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 < m.1 + 1 + n) := by omega
    simp only [h, h', ↓reduceDIte]

/-- The maximal `r × r` trailing square submatrix of an `r × c` matrix `M` (`r ≤ c`), keeping all
`r` rows and the last `r` columns `c - r, ..., c - 1`. -/
def maxTrailingSubmatrix {r c : ℕ} {R : Type*} (M : Matrix (Fin r) (Fin c) R)
    (hr : r ≤ c) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ M i ⟨c - r + j.1, by omega⟩

theorem maxTrailingSubmatrix_def {r c : ℕ} {R : Type*} (M : Matrix (Fin r) (Fin c) R)
    (hr : r ≤ c) :
    maxTrailingSubmatrix M hr = Matrix.of fun i j ↦ M i ⟨c - r + j.1, by omega⟩ := by rfl

@[simp, grind =] theorem maxTrailingSubmatrix_apply {r c : ℕ} {R : Type*}
    (M : Matrix (Fin r) (Fin c) R) (hr : r ≤ c) (i j : Fin r) :
    maxTrailingSubmatrix M hr i j = M i ⟨c - r + j.1, by omega⟩ := by rfl

@[simp] theorem maxTrailingSubmatrix_self {r : ℕ} {R : Type*} (M : Matrix (Fin r) (Fin r) R) :
    maxTrailingSubmatrix M le_rfl = M := by ext i j; simp

theorem maxTrailingSubmatrix_map {r c : ℕ} {R S : Type*} (f : R → S)
    (M : Matrix (Fin r) (Fin c) R) (hr : r ≤ c) :
    (maxTrailingSubmatrix M hr).map f = maxTrailingSubmatrix (M.map f) hr := by rfl

/-- Taking `maxTrailingSubmatrix` of the last `n - k` rows of a square `n × n` matrix `A` yields
`Matrix.trailingSubmatrix A hk`. -/
theorem maxTrailingSubmatrix_tailRows_eq_trailingSubmatrix {n k : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (hk : k ≤ n) :
    maxTrailingSubmatrix
        (Matrix.of fun (i : Fin (n - k)) (j : Fin n) ↦ A ⟨k + i.1, by omega⟩ j)
        (Nat.sub_le n k) = trailingSubmatrix A hk := by
  ext i j; simp only [maxTrailingSubmatrix_apply, of_apply, trailingSubmatrix_apply]
  exact congrArg (A ⟨k + i.1, by omega⟩) (Fin.ext (by dsimp; omega))

end StaircaseBlock

/-! ### 2. Row-deletion Plücker identity and general Desnanot–Jacobi condensation -/

section RowPluckerAndDesnanotJacobi

/-- Augment an `(n - 2) × n` matrix `M` (`2 ≤ n`) by appending two row vectors `a, b : Fin n → R`
at the bottom, forming `(pluckerAugment n Mᵀ a b hn)ᵀ`. -/
def rowPluckerAugment {R : Type*} (n : ℕ) (M : Matrix (Fin (n - 2)) (Fin n) R)
    (a b : Fin n → R) (hn : 2 ≤ n := by omega) : Matrix (Fin n) (Fin n) R :=
  (pluckerAugment n Mᵀ a b hn)ᵀ

theorem rowPluckerAugment_def {R : Type*} (n : ℕ) (M : Matrix (Fin (n - 2)) (Fin n) R)
    (a b : Fin n → R) (hn : 2 ≤ n := by omega) :
    rowPluckerAugment n M a b hn = (pluckerAugment n Mᵀ a b hn)ᵀ := by rfl

@[simp, grind =] theorem rowPluckerAugment_apply {R : Type*} (n : ℕ)
    (M : Matrix (Fin (n - 2)) (Fin n) R) (a b : Fin n → R) (hn : 2 ≤ n := by omega) (i j : Fin n) :
    rowPluckerAugment n M a b hn i j =
      Fin.append (fun k ↦ M k j) ![a j, b j] ((finCongr (by omega)).symm i) := by
  rw [rowPluckerAugment_def n M a b hn, transpose_apply]
  exact pluckerAugment_apply n Mᵀ a b hn j i

theorem det_rowPluckerAugment_swap {R : Type*} [CommRing R] (n : ℕ)
    (M : Matrix (Fin (n - 2)) (Fin n) R) (a b : Fin n → R) (hn : 2 ≤ n := by omega) :
    (rowPluckerAugment n M a b hn).det = -(rowPluckerAugment n M b a hn).det := by
  simp only [rowPluckerAugment_def, det_transpose]; exact det_pluckerAugment_swap n Mᵀ a b hn

theorem det_rowPluckerAugment_self {R : Type*} [CommRing R] (n : ℕ)
    (M : Matrix (Fin (n - 2)) (Fin n) R) (a : Fin n → R) (hn : 2 ≤ n := by omega) :
    (rowPluckerAugment n M a a hn).det = 0 := by
  simp only [rowPluckerAugment_def, det_transpose]; exact det_pluckerAugment_self n Mᵀ a hn

/-- **Four-row Grassmann–Plücker determinant identity.**
Dual to `_root_.Matrix.det_plucker_four`. -/
theorem det_rowPlucker_four {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin (n - 2)) (Fin n) R) (a b c d : Fin n → R) :
    (rowPluckerAugment n M a b hn).det * (rowPluckerAugment n M c d hn).det -
      (rowPluckerAugment n M a c hn).det * (rowPluckerAugment n M b d hn).det +
      (rowPluckerAugment n M a d hn).det * (rowPluckerAugment n M b c hn).det = 0 := by
  simp only [rowPluckerAugment_def, det_transpose]; exact det_plucker_four hn Mᵀ a b c d

/-- Submatrix four-row Grassmann–Plücker identity for `L : Matrix (Fin m) (Fin n) R`. -/
theorem det_submatrix_plucker_four {R : Type*} [CommRing R] {m n : ℕ} (hn : 2 ≤ n)
    (L : Matrix (Fin m) (Fin n) R) (base : Fin (n - 2) → Fin m) (r₁ r₂ r₃ r₄ : Fin m) :
    (rowPluckerAugment n (L.submatrix base id) (L r₁) (L r₂) hn).det *
        (rowPluckerAugment n (L.submatrix base id) (L r₃) (L r₄) hn).det -
      (rowPluckerAugment n (L.submatrix base id) (L r₁) (L r₃) hn).det *
        (rowPluckerAugment n (L.submatrix base id) (L r₂) (L r₄) hn).det +
      (rowPluckerAugment n (L.submatrix base id) (L r₁) (L r₄) hn).det *
        (rowPluckerAugment n (L.submatrix base id) (L r₂) (L r₃) hn).det = 0 :=
  det_rowPlucker_four hn (L.submatrix base id) (L r₁) (L r₂) (L r₃) (L r₄)

/-- The `m × m` submatrix of `A : Matrix (Fin (m + 2)) (Fin (m + 2)) R` obtained by deleting
ordered rows `r₁ < r₂` and ordered columns `c₁ < c₂`. -/
def deleteTwoSubmatrix {m : ℕ} {R : Type*} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    {r₁ r₂ c₁ c₂ : Fin (m + 2)} (hr : r₁ < r₂) (hc : c₁ < c₂) : Matrix (Fin m) (Fin m) R :=
  A.submatrix
    (r₂.succAbove ∘ (Fin.castLT r₁ (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ r₂.2))).succAbove)
    (c₂.succAbove ∘ (Fin.castLT c₁ (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ c₂.2))).succAbove)

theorem deleteTwoSubmatrix_def {m : ℕ} {R : Type*} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    {r₁ r₂ c₁ c₂ : Fin (m + 2)} (hr : r₁ < r₂) (hc : c₁ < c₂) :
    deleteTwoSubmatrix A hr hc = A.submatrix
      (r₂.succAbove ∘ (Fin.castLT r₁ (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ r₂.2))).succAbove)
      (c₂.succAbove ∘ (Fin.castLT c₁ (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ c₂.2))).succAbove) :=
  by rfl

@[simp, grind =] theorem deleteTwoSubmatrix_apply {m : ℕ} {R : Type*}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) {r₁ r₂ c₁ c₂ : Fin (m + 2)}
    (hr : r₁ < r₂) (hc : c₁ < c₂) (i j : Fin m) :
    deleteTwoSubmatrix A hr hc i j =
      A (r₂.succAbove
          ((Fin.castLT r₁ (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ r₂.2))).succAbove i))
        (c₂.succAbove
          ((Fin.castLT c₁ (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ c₂.2))).succAbove j)) := by rfl

@[simp] theorem deleteTwoSubmatrix_zero_last {m : ℕ} {R : Type*}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    deleteTwoSubmatrix A (Fin.last_pos : (0 : Fin (m + 2)) < Fin.last (m + 1))
        (Fin.last_pos : (0 : Fin (m + 2)) < Fin.last (m + 1)) = interiorCore A := by
  ext i j; simp [deleteTwoSubmatrix_apply, interiorCore_apply, Fin.succAbove_last]

private lemma succAbove_eq_ite {k : ℕ} (p : Fin (k + 1)) (i : Fin k) :
    p.succAbove i = if i.castSucc < p then i.castSucc else i.succ := by
  by_cases h : i.castSucc < p
  · simp [Fin.succAbove_of_castSucc_lt, h]
  · simp [Fin.succAbove_of_le_castSucc, not_lt.mp h, h]

private lemma cycleRange_inv_zero {m : ℕ} (k : Fin (m + 1)) : k.cycleRange⁻¹ 0 = k := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Fin.cycleRange_self k).symm

private lemma cycleRange_inv_succ {m : ℕ} (k : Fin (m + 1)) (x : Fin m) :
    k.cycleRange⁻¹ x.succ = k.succAbove x := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, succAbove_eq_ite]
  split_ifs with h
  · rw [Fin.cycleRange_of_lt h]; ext; simp
  · exact (Fin.cycleRange_of_gt (by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega)).symm

private def moveLastPerm {m : ℕ} (b : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  Fin.revPerm.permCongr b.rev.cycleRange⁻¹

private lemma sign_moveLastPerm {m : ℕ} (b : Fin (m + 1)) :
    Perm.sign (moveLastPerm b) = (-1) ^ (m - b.1) := by
  rw [moveLastPerm, Perm.sign_permCongr, Perm.sign_inv, Fin.sign_cycleRange, Fin.val_rev]
  congr 1; omega

private lemma moveLastPerm_castSucc {m : ℕ} (b : Fin (m + 1)) (x : Fin m) :
    moveLastPerm b x.castSucc = b.succAbove x := by
  have hrev : Fin.revPerm.symm x.castSucc = x.rev.succ := by
    ext; simp [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
  change Fin.revPerm (b.rev.cycleRange⁻¹ (Fin.revPerm.symm x.castSucc)) = b.succAbove x
  rw [hrev, cycleRange_inv_succ, succAbove_eq_ite, succAbove_eq_ite]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_rev] at *
  · omega
  · ext; simp [Fin.revPerm_apply, Fin.val_rev]; omega
  · ext; simp [Fin.revPerm_apply, Fin.val_rev]; omega
  · omega

private def moveEndsPerm {m : ℕ} {a b : Fin (m + 2)} (hab : a < b) : Perm (Fin (m + 2)) :=
  Perm.decomposeFin'Symm a (moveLastPerm ⟨b.1 - 1, by omega⟩)

private lemma succAbove_comm_of_lt {m : ℕ} {a b : Fin (m + 2)} (hab : a < b) (i : Fin m) :
    a.succAbove ((⟨b.1 - 1, by omega⟩ : Fin (m + 1)).succAbove i) =
      b.succAbove
        ((Fin.castLT a (Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.2))).succAbove i) := by
  simp only [succAbove_eq_ite, Fin.lt_def]; split_ifs <;> rw [Fin.ext_iff] <;> dsimp at * <;> omega

private lemma moveEndsPerm_comp_last_succAbove {m : ℕ} {a b : Fin (m + 2)} (hab : a < b) :
    (moveEndsPerm hab : Fin (m + 2) → Fin (m + 2)) ∘ (Fin.last (m + 1)).succAbove =
      b.succAbove ∘
        (⇑((Fin.castLT a (Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.2))).cycleRange⁻¹)) := by
  ext j; simp only [Function.comp_apply, Fin.succAbove_last]
  cases j using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, moveEndsPerm, Perm.decomposeFin'Symm_zero, cycleRange_inv_zero,
      succAbove_eq_ite]
    split_ifs with h
    · rfl
    · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_castLT] at h hab; omega
  | succ k =>
    rw [show k.succ.castSucc = k.castSucc.succ from rfl, moveEndsPerm,
      Perm.decomposeFin'Symm_succ, moveLastPerm_castSucc, cycleRange_inv_succ,
      succAbove_comm_of_lt hab]

private lemma det_submatrix_perm_perm {k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin k) (Fin k) R) (σ τ : Perm (Fin k)) :
    (M.submatrix σ τ).det = ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) * M.det := by
  rw [show M.submatrix σ τ = (M.submatrix id τ).submatrix σ id from rfl,
    Matrix.det_permute, Matrix.det_permute', mul_assoc]

private lemma int_units_neg_one_pow_cast {R : Type*} [Ring R] (k : ℕ) :
    ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : R) = (-1 : R) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Units.val_mul, Int.cast_mul, ih, pow_succ]; simp

private lemma det_submatrix_succAbove_perm {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (σr σc : Perm (Fin (m + 2)))
    (ir ic jr jc : Fin (m + 2)) (τr τc : Perm (Fin (m + 1))) (kr kc : ℕ)
    (hr : (σr : Fin (m + 2) → Fin (m + 2)) ∘ ir.succAbove = jr.succAbove ∘ τr)
    (hc : (σc : Fin (m + 2) → Fin (m + 2)) ∘ ic.succAbove = jc.succAbove ∘ τc)
    (hτr : ((Perm.sign τr : ℤ) : R) = (-1 : R) ^ kr)
    (hτc : ((Perm.sign τc : ℤ) : R) = (-1 : R) ^ kc) :
    ((A.submatrix σr σc).submatrix ir.succAbove ic.succAbove).det =
      (-1 : R) ^ kr * (-1 : R) ^ kc * (A.submatrix jr.succAbove jc.succAbove).det := by
  rw [submatrix_submatrix, hr, hc,
    show A.submatrix (jr.succAbove ∘ τr) (jc.succAbove ∘ τc) =
      (A.submatrix jr.succAbove jc.succAbove).submatrix τr τc from rfl,
    det_submatrix_perm_perm, hτr, hτc]

/-- **General Desnanot–Jacobi identity (arbitrary row and column pair deletions).** -/
theorem det_deleteTwo_desnanotJacobi {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) {r₁ r₂ c₁ c₂ : Fin (m + 2)}
    (hr : r₁ < r₂) (hc : c₁ < c₂) :
    A.det * (deleteTwoSubmatrix A hr hc).det =
      (A.submatrix r₁.succAbove c₁.succAbove).det * (A.submatrix r₂.succAbove c₂.succAbove).det -
        (A.submatrix r₁.succAbove c₂.succAbove).det *
          (A.submatrix r₂.succAbove c₁.succAbove).det := by
  let σr := moveEndsPerm hr; let σc := moveEndsPerm hc; let B := A.submatrix σr σc
  have hDJ := det_interiorCore_mul_det B
  have hcore : interiorCore B = deleteTwoSubmatrix A hr hc := by
    ext i j; simp only [interiorCore_apply, B, submatrix_apply, deleteTwoSubmatrix_apply, σr, σc,
      moveEndsPerm, Perm.decomposeFin'Symm_succ, moveLastPerm_castSucc]
    rw [succAbove_comm_of_lt hr, succAbove_comm_of_lt hc]
  have hsign (a b : Fin (m + 2)) (h : a < b) :
      ((Perm.sign (moveEndsPerm h) : ℤ) : R) = (-1 : R) ^ (a.1 + (m + 1 - b.1)) := by
    rw [moveEndsPerm, Perm.sign_decomposeFin'Symm, sign_moveLastPerm, ← pow_add,
      int_units_neg_one_pow_cast]; congr 1; dsimp; omega
  have hdetB : B.det =
      (-1 : R) ^ (r₁.1 + (m + 1 - r₂.1)) * (-1 : R) ^ (c₁.1 + (m + 1 - c₂.1)) * A.det := by
    rw [show B = A.submatrix σr σc from rfl, det_submatrix_perm_perm, hsign r₁ r₂ hr,
      hsign c₁ c₂ hc]
  let τr₁ := (Fin.castLT r₁ (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ r₂.2))).cycleRange⁻¹
  let τc₁ := (Fin.castLT c₁ (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ c₂.2))).cycleRange⁻¹
  let τr₂ := moveLastPerm (⟨r₂.1 - 1, by omega⟩ : Fin (m + 1))
  let τc₂ := moveLastPerm (⟨c₂.1 - 1, by omega⟩ : Fin (m + 1))
  have h0 (a b : Fin (m + 2)) (h : a < b) : (moveEndsPerm h : Fin (m + 2) → Fin (m + 2)) ∘
      (0 : Fin (m + 2)).succAbove = a.succAbove ∘ (⇑(moveLastPerm ⟨b.1 - 1, by omega⟩)) := by
    ext j; simp [moveEndsPerm, Perm.decomposeFin'Symm_succ]
  have hτr₁ : ((Perm.sign τr₁ : ℤ) : R) = (-1 : R) ^ r₁.1 := by
    rw [show τr₁ = _ from rfl, Perm.sign_inv, Fin.sign_cycleRange, int_units_neg_one_pow_cast]; rfl
  have hτc₁ : ((Perm.sign τc₁ : ℤ) : R) = (-1 : R) ^ c₁.1 := by
    rw [show τc₁ = _ from rfl, Perm.sign_inv, Fin.sign_cycleRange, int_units_neg_one_pow_cast]; rfl
  have hτr₂ : ((Perm.sign τr₂ : ℤ) : R) = (-1 : R) ^ (m + 1 - r₂.1) := by
    rw [show τr₂ = _ from rfl, sign_moveLastPerm, int_units_neg_one_pow_cast]; congr 1; dsimp; omega
  have hτc₂ : ((Perm.sign τc₂ : ℤ) : R) = (-1 : R) ^ (m + 1 - c₂.1) := by
    rw [show τc₂ = _ from rfl, sign_moveLastPerm, int_units_neg_one_pow_cast]; congr 1; dsimp; omega
  have hll := det_submatrix_succAbove_perm A σr σc (Fin.last (m + 1)) (Fin.last (m + 1)) r₂ c₂
    τr₁ τc₁ r₁.1 c₁.1 (moveEndsPerm_comp_last_succAbove hr) (moveEndsPerm_comp_last_succAbove hc)
    hτr₁ hτc₁
  have hzz := det_submatrix_succAbove_perm A σr σc 0 0 r₁ c₁ τr₂ τc₂ (m + 1 - r₂.1) (m + 1 - c₂.1)
    (h0 r₁ r₂ hr) (h0 c₁ c₂ hc) hτr₂ hτc₂
  have hlz := det_submatrix_succAbove_perm A σr σc (Fin.last (m + 1)) 0 r₂ c₁ τr₁ τc₂ r₁.1
    (m + 1 - c₂.1) (moveEndsPerm_comp_last_succAbove hr) (h0 c₁ c₂ hc) hτr₁ hτc₂
  have hzl := det_submatrix_succAbove_perm A σr σc 0 (Fin.last (m + 1)) r₁ c₂ τr₂ τc₁
    (m + 1 - r₂.1) c₁.1 (h0 r₁ r₂ hr) (moveEndsPerm_comp_last_succAbove hc) hτr₂ hτc₁
  rw [hcore, hdetB, show B.submatrix _ _ = _ from rfl] at hDJ; change _ = _ at hDJ
  rw [hll, hzz, hlz, hzl, pow_add (-1) r₁.1, pow_add (-1) c₁.1] at hDJ
  let s : R := (-1 : R) ^ (r₁.1 + (m + 1 - r₂.1) + (c₁.1 + (m + 1 - c₂.1)))
  have hs : s * s = 1 := by
    rw [show s = _ from rfl, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hK : s = (-1 : R) ^ r₁.1 * (-1 : R) ^ (m + 1 - r₂.1) *
      ((-1 : R) ^ c₁.1 * (-1 : R) ^ (m + 1 - c₂.1)) := by simp only [s, pow_add]
  have hDJ' : s * (A.det * (deleteTwoSubmatrix A hr hc).det) =
      s * ((A.submatrix r₁.succAbove c₁.succAbove).det * (A.submatrix r₂.succAbove c₂.succAbove).det
        - (A.submatrix r₁.succAbove c₂.succAbove).det *
            (A.submatrix r₂.succAbove c₁.succAbove).det) := by
    calc s * (A.det * (deleteTwoSubmatrix A hr hc).det)
        = (deleteTwoSubmatrix A hr hc).det * ((-1 : R) ^ r₁.1 * (-1 : R) ^ (m + 1 - r₂.1) *
            ((-1 : R) ^ c₁.1 * (-1 : R) ^ (m + 1 - c₂.1)) * A.det) := by rw [hK]; ring
      _ = _ := hDJ
      _ = _ := by rw [hK]; ring
  linear_combination (A.det * (deleteTwoSubmatrix A hr hc).det -
    ((A.submatrix r₁.succAbove c₁.succAbove).det * (A.submatrix r₂.succAbove c₂.succAbove).det -
      (A.submatrix r₁.succAbove c₂.succAbove).det *
        (A.submatrix r₂.succAbove c₁.succAbove).det)) * (-hs) + s * hDJ'

end RowPluckerAndDesnanotJacobi

/-! ### 3. Block-Laplace expansion and the block-Laplace Plücker identity -/

section BlockLaplacePlucker

/-- Vertical stacking of `A : Matrix (Fin r₁) (Fin c) R` above `B : Matrix (Fin r₂) (Fin c) R`. -/
def vertStack {r₁ r₂ c : ℕ} {R : Type*} (A : Matrix (Fin r₁) (Fin c) R)
    (B : Matrix (Fin r₂) (Fin c) R) : Matrix (Fin (r₁ + r₂)) (Fin c) R :=
  Matrix.of fun i j ↦ Fin.addCases (fun r ↦ A r j) (fun r ↦ B r j) i

theorem vertStack_def {r₁ r₂ c : ℕ} {R : Type*} (A : Matrix (Fin r₁) (Fin c) R)
    (B : Matrix (Fin r₂) (Fin c) R) :
    vertStack A B = Matrix.of fun i j ↦ Fin.addCases (fun r ↦ A r j) (fun r ↦ B r j) i := by rfl

@[simp, grind =] theorem vertStack_apply {r₁ r₂ c : ℕ} {R : Type*} (A : Matrix (Fin r₁) (Fin c) R)
    (B : Matrix (Fin r₂) (Fin c) R) (i : Fin (r₁ + r₂)) (j : Fin c) :
    vertStack A B i j = Fin.addCases (fun r ↦ A r j) (fun r ↦ B r j) i := by rfl

theorem vertStack_castAdd {r₁ r₂ c : ℕ} {R : Type*} (A : Matrix (Fin r₁) (Fin c) R)
    (B : Matrix (Fin r₂) (Fin c) R) (i : Fin r₁) (j : Fin c) :
    vertStack A B (Fin.castAdd r₂ i) j = A i j := by simp [vertStack_apply, Fin.addCases_left]

theorem vertStack_natAdd {r₁ r₂ c : ℕ} {R : Type*} (A : Matrix (Fin r₁) (Fin c) R)
    (B : Matrix (Fin r₂) (Fin c) R) (i : Fin r₂) (j : Fin c) :
    vertStack A B (Fin.natAdd r₁ i) j = B i j := by simp [vertStack_apply, Fin.addCases_right]

theorem vertStack_map {r₁ r₂ c : ℕ} {R S : Type*} (f : R → S) (A : Matrix (Fin r₁) (Fin c) R)
    (B : Matrix (Fin r₂) (Fin c) R) :
    (vertStack A B).map f = vertStack (A.map f) (B.map f) := by
  ext i j; cases i using Fin.addCases <;> simp

theorem vertStack_submatrix_right {r₁ r₂ c c' : ℕ} {R : Type*} (A : Matrix (Fin r₁) (Fin c) R)
    (B : Matrix (Fin r₂) (Fin c) R) (g : Fin c' → Fin c) :
    (vertStack A B).submatrix id g = vertStack (A.submatrix id g) (B.submatrix id g) := by
  ext i j; cases i using Fin.addCases <;> simp

private lemma compl_card_eq {k m : ℕ} {S : Finset (Fin (k + m))} (hS : S.card = k) :
    Sᶜ.card = m := by have hc := Finset.card_compl S; simp only [Fintype.card_fin] at hc; omega

private lemma compl_card_sub {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k) :
    Sᶜ.card = n - k := by have hc := Finset.card_compl S; simp only [Fintype.card_fin] at hc; omega

private lemma sum_fin_val (k : ℕ) : ∑ a : Fin k, (a : ℕ) = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]; simp [ih]

private lemma neg_one_pow_eq_of_add_even {R : Type*} [Ring R] {a b c : ℕ} (h : a + b = 2 * c) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  have h1 : (-1 : R) ^ a * (-1 : R) ^ b = 1 := by
    rw [← pow_add, h, pow_mul, neg_one_sq, one_pow]
  have h2 : (-1 : R) ^ b * (-1 : R) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : R) ^ a = (-1 : R) ^ a * ((-1 : R) ^ b * (-1 : R) ^ b) := by rw [h2, mul_one]
    _ = ((-1 : R) ^ a * (-1 : R) ^ b) * (-1 : R) ^ b := (mul_assoc _ _ _).symm
    _ = (-1 : R) ^ b := by rw [h1, one_mul]

private def finSumPerm {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n)) : Perm (Fin (m + n)) :=
  finSumFinEquiv.permCongr (α.sumCongr β)

private lemma sign_finSumPerm {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n)) :
    Perm.sign (finSumPerm α β) = Perm.sign α * Perm.sign β := by
  rw [finSumPerm, Perm.sign_permCongr, Perm.sign_sumCongr]

private lemma finSumPerm_apply_castAdd {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n))
    (i : Fin m) : finSumPerm α β (Fin.castAdd n i) = Fin.castAdd n (α i) := by
  change finSumFinEquiv ((α.sumCongr β) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))) = _
  rw [Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl]; rfl

private lemma finSumPerm_apply_natAdd {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n))
    (j : Fin n) : finSumPerm α β (Fin.natAdd m j) = Fin.natAdd m (β j) := by
  change finSumFinEquiv ((α.sumCongr β) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))) = _
  rw [Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inr]; rfl

private def shuffleOfSubset {k m : ℕ} (S : Finset (Fin (k + m))) (hS : S.card = k) :
    Perm (Fin (k + m)) :=
  (finSumFinEquiv.trans (finCongr rfl)).symm.trans (finSumEquivOfFinset hS (compl_card_eq hS))

private lemma shuffleOfSubset_castAdd {k m : ℕ} (S : Finset (Fin (k + m))) (hS : S.card = k)
    (i : Fin k) : shuffleOfSubset S hS (Fin.castAdd m i) = S.orderEmbOfFin hS i := by
  simp [shuffleOfSubset, finSumEquivOfFinset_inl]

private lemma shuffleOfSubset_natAdd {k m : ℕ} (S : Finset (Fin (k + m))) (hS : S.card = k)
    (j : Fin m) :
    shuffleOfSubset S hS (Fin.natAdd k j) = Sᶜ.orderEmbOfFin (compl_card_eq hS) j := by
  simp [shuffleOfSubset, finSumEquivOfFinset_inr]

private lemma sign_shuffleOfSubset_units :
    ∀ (k m : ℕ) (S : Finset (Fin (k + m))) (hS : S.card = k),
      Perm.sign (shuffleOfSubset S hS) = (-1 : ℤˣ) ^ (∑ s ∈ S, (s : ℕ) + k.choose 2)
  | 0, m, S, hS => by
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    have h1 : shuffleOfSubset S hS = 1 := by
      ext x
      have hx : x = Fin.natAdd 0 (finCongr (Nat.zero_add m) x) := Fin.ext (by simp)
      conv_lhs => rw [hx, shuffleOfSubset_natAdd]
      have hSc : Sᶜ = Finset.univ := by simp [hSe]
      have hEmb : ⇑(Sᶜ.orderEmbOfFin (compl_card_eq hS)) = ⇑(finCongr (Nat.zero_add m)).symm :=
        (Finset.orderEmbOfFin_unique (compl_card_eq hS) (fun j ↦ by simp [hSc])
          (fun _ _ h ↦ h)).symm
      rw [hEmb]; simp
    rw [h1]; simp [hSe]
  | k + 1, m, S, hS => by
    cases hkm : k + m with
    | zero =>
      have hk : k = 0 := by omega
      have hm : m = 0 := by omega
      subst hk hm
      have hS1 : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
      have h1 : shuffleOfSubset S hS = 1 := Equiv.ext fun x ↦ Fin.ext (by omega)
      rw [h1, Perm.sign_one, hS1]; decide
    | succ n =>
      let eAdd : Fin ((k + 1) + m) ≃ Fin (n + 2) := finCongr (by omega)
      let i₀ : Fin (n + 2) := eAdd (S.orderEmbOfFin hS 0)
      let S₁ : Finset (Fin (n + 2)) := S.map eAdd.toEmbedding
      have hS₁ : S₁.card = k + 1 := by simp [S₁, hS]
      let S' : Finset (Fin (k + m)) := Finset.univ.filter fun x ↦
        i₀.succAbove (finCongr hkm x) ∈ S₁
      let fSucc : Fin (k + m) → Fin (n + 2) := fun x ↦ i₀.succAbove (finCongr hkm x)
      have hfSucc_inj : Function.Injective fSucc :=
        i₀.succAbove_right_injective.comp (finCongr hkm).injective
      have hfSucc_mono : StrictMono fSucc := fun a b hab ↦
        Fin.strictMono_succAbove i₀ hab
      have hi₀_mem : i₀ ∈ S₁ := Finset.mem_map.mpr
        ⟨S.orderEmbOfFin hS 0, Finset.orderEmbOfFin_mem S hS 0, rfl⟩
      have hS'_map : S'.map ⟨fSucc, hfSucc_inj⟩ = S₁.erase i₀ := by
        ext y; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_erase, S', fSucc]
        refine ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨Fin.succAbove_ne i₀ _, hx⟩, ?_⟩
        rintro ⟨hne, hy⟩
        rcases Fin.exists_succAbove_eq hne with ⟨z, rfl⟩
        exact ⟨(finCongr hkm).symm z, by simpa using hy, by simp⟩
      have hS' : S'.card = k := by
        have hc := congrArg Finset.card hS'_map
        rw [Finset.card_map, Finset.card_erase_of_mem hi₀_mem, hS₁] at hc; omega
      have hi₀_lt : ∀ y ∈ S₁.erase i₀, i₀ < y := fun y hy ↦ by
        rcases Finset.mem_erase.mp hy with ⟨hne, hyS₁⟩
        rcases Finset.mem_map.mp hyS₁ with ⟨s, hs, rfl⟩
        have hmem : s ∈ Finset.map (S.orderEmbOfFin hS).toEmbedding Finset.univ := by
          rwa [Finset.map_orderEmbOfFin_univ]
        rcases Finset.mem_map.mp hmem with ⟨r, _, rfl⟩
        have hr0 : (0 : Fin (k + 1)) ≠ r := fun h0 ↦ hne (by subst h0; rfl)
        exact (S.orderEmbOfFin hS).strictMono (Fin.pos_of_ne_zero hr0.symm)
      have hEmbS : ∀ r : Fin k,
          fSucc (S'.orderEmbOfFin hS' r) = eAdd (S.orderEmbOfFin hS r.succ) := fun r ↦ by
        have h1 : ⇑((S₁.erase i₀).orderEmbOfFin (by
            rw [Finset.card_erase_of_mem hi₀_mem, hS₁]; omega)) =
            fSucc ∘ S'.orderEmbOfFin hS' :=
          (Finset.orderEmbOfFin_unique (by rw [Finset.card_erase_of_mem hi₀_mem, hS₁]; omega)
            (fun x ↦ by
              rw [← hS'_map]; exact Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem S' hS' x))
            (fun _ _ h ↦ hfSucc_mono ((S'.orderEmbOfFin hS').strictMono h))).symm
        have h2 : ⇑((S₁.erase i₀).orderEmbOfFin (by
            rw [Finset.card_erase_of_mem hi₀_mem, hS₁]; omega)) =
            fun r : Fin k ↦ eAdd (S.orderEmbOfFin hS r.succ) :=
          (Finset.orderEmbOfFin_unique (by rw [Finset.card_erase_of_mem hi₀_mem, hS₁]; omega)
            (fun x ↦ Finset.mem_erase.mpr ⟨fun h0 ↦ by
              have := eAdd.injective h0
              have := (S.orderEmbOfFin hS).injective this
              exact Fin.succ_ne_zero x this,
              Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem S hS x.succ)⟩)
            (fun a b hab ↦ (S.orderEmbOfFin hS).strictMono (Fin.succ_lt_succ_iff.mpr hab))).symm
        exact congrFun (h1.symm.trans h2) r
      have hEmbSc : ∀ j : Fin m,
          fSucc (S'ᶜ.orderEmbOfFin (compl_card_eq hS') j) =
            eAdd (Sᶜ.orderEmbOfFin (compl_card_eq hS) j) := fun j ↦ by
        have hS₁c : S₁ᶜ = Sᶜ.map eAdd.toEmbedding := by
          ext y; constructor
          · intro hy
            refine Finset.mem_map.mpr ⟨eAdd.symm y, Finset.mem_compl.mpr fun h ↦ ?_, by simp⟩
            exact Finset.mem_compl.mp hy (Finset.mem_map.mpr ⟨eAdd.symm y, h, by simp⟩)
          · intro hy; rcases Finset.mem_map.mp hy with ⟨s, hs, rfl⟩
            simp only [Finset.mem_compl, Finset.mem_map, S₁]
            rintro ⟨t, ht, hteq⟩; rw [eAdd.injective hteq] at ht
            exact Finset.mem_compl.mp hs ht
        have hcard : S₁ᶜ.card = m := by
          rw [hS₁c, Finset.card_map]; exact compl_card_eq hS
        have h1 : ⇑(S₁ᶜ.orderEmbOfFin hcard) =
            fSucc ∘ S'ᶜ.orderEmbOfFin (compl_card_eq hS') :=
          (Finset.orderEmbOfFin_unique hcard (fun x ↦
            Finset.mem_compl.mpr fun hmem ↦
              (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem S'ᶜ (compl_card_eq hS') x))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
            (fun _ _ h ↦ hfSucc_mono ((S'ᶜ.orderEmbOfFin _).strictMono h))).symm
        have h2 : ⇑(S₁ᶜ.orderEmbOfFin hcard) =
            eAdd ∘ Sᶜ.orderEmbOfFin (compl_card_eq hS) :=
          (Finset.orderEmbOfFin_unique hcard
            (fun x ↦ by rw [hS₁c]; exact Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem Sᶜ _ x))
            (fun _ _ h ↦ (Sᶜ.orderEmbOfFin _).strictMono h)).symm
        exact congrFun (h1.symm.trans h2) j
      have hPerm : eAdd.permCongr (shuffleOfSubset S hS) =
          Perm.decomposeFin'Symm i₀ ((finCongr hkm).permCongr (shuffleOfSubset S' hS')) := by
        refine Equiv.ext fun y ↦ ?_
        cases y using Fin.cases with
        | zero =>
          rw [Perm.decomposeFin'Symm_zero, Equiv.permCongr_apply]
          have h0 : eAdd.symm 0 = Fin.castAdd m 0 := Fin.ext (by simp [eAdd])
          rw [h0, shuffleOfSubset_castAdd]
        | succ y' =>
          rw [Perm.decomposeFin'Symm_succ, Equiv.permCongr_apply]
          cases hy_eq : (finCongr hkm).symm y' using Fin.addCases with
          | left r =>
            have hr : eAdd.symm y'.succ = Fin.castAdd m r.succ := by
              have hval : ((finCongr hkm).symm y').1 = r.1 := by rw [hy_eq]; rfl
              exact Fin.ext (by simp only [eAdd, finCongr_symm, finCongr_apply, Fin.val_cast,
                Fin.val_succ, Fin.val_castAdd] at hval ⊢; omega)
            have hy' : y' = finCongr hkm (Fin.castAdd m r) := (finCongr hkm).symm_apply_eq.mp hy_eq
            rw [hr, shuffleOfSubset_castAdd, hy', Equiv.permCongr_apply,
              Equiv.symm_apply_apply, shuffleOfSubset_castAdd]
            exact (hEmbS r).symm
          | right j =>
            have hj : eAdd.symm y'.succ = Fin.natAdd (k + 1) j := by
              have hval : ((finCongr hkm).symm y').1 = k + j.1 := by rw [hy_eq]; rfl
              exact Fin.ext (by simp only [eAdd, finCongr_symm, finCongr_apply, Fin.val_cast,
                Fin.val_succ, Fin.val_natAdd] at hval ⊢; omega)
            have hy' : y' = finCongr hkm (Fin.natAdd k j) := (finCongr hkm).symm_apply_eq.mp hy_eq
            rw [hj, shuffleOfSubset_natAdd, hy', Equiv.permCongr_apply,
              Equiv.symm_apply_apply, shuffleOfSubset_natAdd]
            exact (hEmbSc j).symm
      have hSign := congrArg Perm.sign hPerm
      rw [Perm.sign_permCongr, Perm.sign_decomposeFin'Symm, Perm.sign_permCongr,
        sign_shuffleOfSubset_units k m S' hS', ← pow_add] at hSign
      rw [hSign]
      have hSum : ∑ s ∈ S, (s : ℕ) = i₀.1 + ∑ x ∈ S', (x : ℕ) + k := by
        have hmap : ∑ s ∈ S, (s : ℕ) = ∑ t ∈ S₁, (t : ℕ) := by
          rw [Finset.sum_map]; rfl
        rw [hmap, ← Finset.add_sum_erase S₁ (fun t : Fin (n + 2) ↦ (t : ℕ)) hi₀_mem,
          ← hS'_map, Finset.sum_map]
        dsimp only [Function.Embedding.coeFn_mk]
        have hsucc : ∑ x ∈ S', (fSucc x : ℕ) = ∑ x ∈ S', ((x : ℕ) + 1) :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hmem : fSucc x ∈ S₁.erase i₀ := by
              rw [← hS'_map]; exact Finset.mem_map_of_mem _ hx
            have hlt := hi₀_lt _ hmem
            have hnot : ¬ (finCongr hkm x).castSucc < i₀ := fun hlt' ↦ by
              have hlt1 := hlt
              dsimp only [fSucc] at hlt1
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hlt1
              exact lt_asymm hlt1 hlt'
            change (i₀.succAbove (finCongr hkm x) : ℕ) = (x : ℕ) + 1
            rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hnot)]
            simp
        rw [hsucc, Finset.sum_add_distrib, Finset.sum_const, hS', smul_eq_mul, mul_one]; ring
      have hChoose : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hexp : ∑ s ∈ S, (s : ℕ) + (k + 1).choose 2 =
          (i₀.1 + (∑ x ∈ S', (x : ℕ) + k.choose 2)) + 2 * k := by omega
      rw [hexp, pow_add (-1 : ℤˣ) (i₀.1 + (∑ x ∈ S', (x : ℕ) + k.choose 2)) (2 * k),
        pow_mul (-1 : ℤˣ) 2 k, neg_one_sq, one_pow, mul_one]

private lemma sign_shuffleOfSubset {k m : ℕ} {R : Type*} [Ring R] (S : Finset (Fin (k + m)))
    (hS : S.card = k) :
    ((Perm.sign (shuffleOfSubset S hS) : ℤ) : R) = (-1 : R) ^ (∑ s ∈ S, (s : ℕ) + k.choose 2) := by
  rw [sign_shuffleOfSubset_units k m S hS, int_units_neg_one_pow_cast]

private lemma sign_finAddFlip_trans_finCongr (p d : ℕ) :
    Perm.sign (finAddFlip.trans (finCongr (Nat.add_comm d p))) = (-1 : ℤˣ) ^ (p * d) := by
  let fEmb : Fin p → Fin (p + d) := fun a ↦ ⟨d + a.1, by omega⟩
  let gEmb : Fin d → Fin (p + d) := fun b ↦ ⟨b.1, by omega⟩
  let S : Finset (Fin (p + d)) := Finset.univ.image fEmb
  have hf_inj : Function.Injective fEmb := fun a₁ a₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [fEmb] at this; omega)
  have hS : S.card = p := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hEmb : ⇑(S.orderEmbOfFin hS) = fEmb :=
    (Finset.orderEmbOfFin_unique hS (fun a ↦ Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (fun a₁ a₂ h ↦ by simp only [Fin.lt_def, fEmb] at h ⊢; omega)).symm
  have hEmbC : ⇑(Sᶜ.orderEmbOfFin (compl_card_eq hS)) = gEmb :=
    (Finset.orderEmbOfFin_unique (compl_card_eq hS) (fun b ↦ by
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, S]
      rintro ⟨a, ha⟩; have := congrArg Fin.val ha; simp [fEmb, gEmb] at this; omega)
      (fun b₁ b₂ h ↦ by simp only [Fin.lt_def, gEmb] at h ⊢; exact h)).symm
  have hEq : finAddFlip.trans (finCongr (Nat.add_comm d p)) = shuffleOfSubset S hS := by
    ext x; cases x using Fin.addCases with
    | left a =>
      rw [shuffleOfSubset_castAdd, Equiv.trans_apply, finAddFlip_apply_castAdd, hEmb]
      simp [fEmb, add_comm]
    | right b =>
      rw [shuffleOfSubset_natAdd, Equiv.trans_apply, finAddFlip_apply_natAdd, hEmbC]
      simp [gEmb]
  rw [hEq, sign_shuffleOfSubset_units]
  have hsum : ∑ s ∈ S, (s : ℕ) = p * d + p.choose 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    simp only [fEmb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, sum_fin_val]
  rw [hsum]
  have hexp : p * d + p.choose 2 + p.choose 2 = p * d + 2 * p.choose 2 := by ring
  rw [hexp, pow_add (-1 : ℤˣ) (p * d), pow_mul (-1 : ℤˣ) 2, neg_one_sq, one_pow, mul_one]

/-- **Block-Laplace determinant expansion** of a `(k + m) × (k + m)` matrix along its first `k`
columns. -/
theorem det_blockLaplace {k m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (k + m)) (Fin (k + m)) R) :
    M.det = ∑ S ∈ ((Finset.univ : Finset (Fin (k + m))).powersetCard k).attach,
      (-1 : R) ^ (∑ s ∈ S.1, (s : ℕ) + k.choose 2) *
        (M.submatrix (S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2) (Fin.castAdd m)).det *
        (M.submatrix (S.1ᶜ.orderEmbOfFin (by
          have hc := Finset.card_compl S.1; simp only [Fintype.card_fin] at hc
          have := (mem_powersetCard.mp S.2).2; omega)) (Fin.natAdd k)).det := by
  rw [Matrix.det_apply']
  let T := ((Finset.univ : Finset (Fin (k + m))).powersetCard k).attach
  let ϕ : (x : (_ : {s : Finset (Fin (k + m)) // s ∈ Finset.univ.powersetCard k}) ×
      (Perm (Fin k) × Perm (Fin m))) → Perm (Fin (k + m)) :=
    fun x ↦ shuffleOfSubset x.1.1 (mem_powersetCard.mp x.1.2).2 * finSumPerm x.2.1 x.2.2
  have hRHS : (∑ x ∈ T.sigma (fun _ ↦ (Finset.univ : Finset (Perm (Fin k) × Perm (Fin m)))),
        ((Perm.sign (ϕ x) : ℤ) : R) * ∏ i : Fin (k + m), M (ϕ x i) i) =
      ∑ S ∈ T, (-1 : R) ^ (∑ s ∈ S.1, (s : ℕ) + k.choose 2) *
        (M.submatrix (S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2) (Fin.castAdd m)).det *
        (M.submatrix (S.1ᶜ.orderEmbOfFin (compl_card_eq (mem_powersetCard.mp S.2).2))
          (Fin.natAdd k)).det := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hS : S.1.card = k := (mem_powersetCard.mp S.2).2
    rw [Matrix.det_apply', Matrix.det_apply']; simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [ϕ, Perm.sign_mul, sign_finSumPerm, Units.val_mul, Int.cast_mul,
      sign_shuffleOfSubset S.1 hS, Fin.prod_univ_add, Perm.mul_apply,
      finSumPerm_apply_castAdd, finSumPerm_apply_natAdd, shuffleOfSubset_castAdd,
      shuffleOfSubset_natAdd, submatrix_apply]; ring
  rw [← hRHS]
  refine (Finset.sum_bij (fun x _ ↦ ϕ x) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)).symm
  · rintro ⟨S₁, α₁, β₁⟩ _ ⟨S₂, α₂, β₂⟩ _ hEq
    have hset (S : {s : Finset (Fin (k + m)) // s ∈ Finset.univ.powersetCard k})
        (α : Perm (Fin k)) (β : Perm (Fin m)) :
        Finset.image (fun i : Fin k ↦ ϕ ⟨S, α, β⟩ (Fin.castAdd m i)) Finset.univ = S.1 := by
      ext z; simp only [ϕ, Finset.mem_image, Finset.mem_univ, true_and, Perm.mul_apply,
        finSumPerm_apply_castAdd, shuffleOfSubset_castAdd]
      refine ⟨by rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S.1 _ (α i), fun hz ↦ ?_⟩
      have hmem : z ∈ Finset.map (S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2).toEmbedding
          Finset.univ := by rwa [Finset.map_orderEmbOfFin_univ]
      rcases Finset.mem_map.mp hmem with ⟨a, _, rfl⟩; exact ⟨α⁻¹ a, by simp⟩
    have hS12 : S₁ = S₂ := Subtype.ext (by rw [← hset S₁ α₁ β₁, ← hset S₂ α₂ β₂, hEq])
    subst hS12; have hperm : finSumPerm α₁ β₁ = finSumPerm α₂ β₂ := mul_left_cancel hEq
    have hα : α₁ = α₂ := by
      ext i; have h0 := DFunLike.congr_fun hperm (Fin.castAdd m i)
      simp only [finSumPerm_apply_castAdd] at h0
      exact congrArg Fin.val (Fin.castAdd_injective k m h0)
    have hβ : β₁ = β₂ := by
      ext j; have h0 := DFunLike.congr_fun hperm (Fin.natAdd k j)
      simp only [finSumPerm_apply_natAdd] at h0
      exact congrArg Fin.val (Fin.natAdd_injective m k h0)
    simp [hα, hβ]
  · intro σ _
    let S : Finset (Fin (k + m)) :=
      Finset.image (fun i : Fin k ↦ σ (Fin.castAdd m i)) Finset.univ
    have hS : S.card = k := by
      dsimp only [S]; rw [Finset.card_image_of_injective _
        (fun a b h ↦ Fin.castAdd_injective k m (σ.injective h)), Finset.card_univ, Fintype.card_fin]
    let τ := shuffleOfSubset S hS; let ρ := τ⁻¹ * σ
    have hL : ∀ i : Fin k, (ρ (Fin.castAdd m i)).1 < k := fun i ↦ by
      have hmap : σ (Fin.castAdd m i) ∈
          Finset.map (S.orderEmbOfFin hS).toEmbedding Finset.univ := by
        rw [Finset.map_orderEmbOfFin_univ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rcases Finset.mem_map.mp hmap with ⟨a, _, ha⟩
      change (S.orderEmbOfFin hS) a = σ (Fin.castAdd m i) at ha
      have hρ : ρ (Fin.castAdd m i) = Fin.castAdd m a := by
        change τ⁻¹ (σ (Fin.castAdd m i)) = Fin.castAdd m a
        rw [Equiv.Perm.inv_def, ← ha, ← shuffleOfSubset_castAdd S hS a]; exact τ.symm_apply_apply _
      rw [hρ]; exact a.2
    have hR : ∀ j : Fin m, k ≤ (ρ (Fin.natAdd k j)).1 := fun j ↦ by
      by_contra hlt; push Not at hlt; let a : Fin k := ⟨(ρ (Fin.natAdd k j)).1, hlt⟩
      have hσ : σ (Fin.natAdd k j) = τ (Fin.castAdd m a) :=
        (by simp [ρ] : σ (Fin.natAdd k j) = τ (ρ (Fin.natAdd k j))).trans (congrArg τ (Fin.ext rfl))
      have hmem : σ (Fin.natAdd k j) ∈ S := by
        rw [hσ, shuffleOfSubset_castAdd]; exact Finset.orderEmbOfFin_mem S hS a
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      have hne := congrArg Fin.val (σ.injective hi); simp at hne; omega
    let fα : Fin k → Fin k := fun i ↦ ⟨(ρ (Fin.castAdd m i)).1, hL i⟩
    let fβ : Fin m → Fin m := fun j ↦ ⟨(ρ (Fin.natAdd k j)).1 - k, by have := hR j; omega⟩
    let α : Perm (Fin k) := Equiv.ofBijective fα ((Fintype.bijective_iff_injective_and_card fα).mpr
      ⟨fun _ _ h ↦ Fin.castAdd_injective k m (ρ.injective
        (Fin.ext (by simpa [fα] using congrArg Fin.val h))), rfl⟩)
    let β : Perm (Fin m) := Equiv.ofBijective fβ ((Fintype.bijective_iff_injective_and_card fβ).mpr
      ⟨fun j₁ j₂ h ↦ Fin.natAdd_injective m k (ρ.injective (Fin.ext (by
        have := congrArg Fin.val h; dsimp [fβ] at this
        have := hR j₁; have := hR j₂; omega))), rfl⟩)
    refine ⟨⟨⟨S, mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩, (α, β)⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
    have hρ : finSumPerm α β = ρ := by
      ext x; cases x using Fin.addCases with
      | left i => simp [α, fα, finSumPerm_apply_castAdd]
      | right j =>
        simp only [finSumPerm_apply_natAdd, Fin.val_natAdd]
        have := hR j; dsimp [β, fβ]; omega
    change τ * finSumPerm α β = σ; rw [hρ]; simp [ρ]

private def liftBlockSet {p d : ℕ} (S : Finset (Fin (p + d))) :
    Finset (Fin ((p + d) + (p + d))) :=
  Sᶜ.image (Fin.castAdd (p + d)) ∪
    Finset.univ.image (fun a : Fin p ↦ Fin.natAdd (p + d) (Fin.castAdd d a))

private lemma mem_liftBlockSet {p d : ℕ} (S : Finset (Fin (p + d)))
    (z : Fin ((p + d) + (p + d))) :
    z ∈ liftBlockSet S ↔ (∃ x ∈ Sᶜ, Fin.castAdd (p + d) x = z) ∨
      (∃ a : Fin p, Fin.natAdd (p + d) (Fin.castAdd d a) = z) := by simp [liftBlockSet]

private lemma liftBlockSet_disjoint {p d : ℕ} (S : Finset (Fin (p + d))) :
    Disjoint (Sᶜ.image (Fin.castAdd (p + d)))
      (Finset.univ.image (fun a : Fin p ↦ Fin.natAdd (p + d) (Fin.castAdd d a))) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨_, _, ha⟩
    have := congrArg Fin.val ha; simp at this; omega

private lemma liftBlockSet_card_eq {p d : ℕ} (S : Finset (Fin (p + d))) :
    (liftBlockSet S).card = Sᶜ.card + p := by
  rw [liftBlockSet, Finset.card_union_of_disjoint (liftBlockSet_disjoint S),
    Finset.card_image_of_injective _ (Fin.castAdd_injective (p + d) (p + d)),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.castAdd_injective p d
      (Fin.natAdd_injective (p + d) (p + d) h)), Finset.card_univ, Fintype.card_fin]

private lemma liftBlockSet_card {p d : ℕ} (S : Finset (Fin (p + d))) (hS : S.card = p) :
    (liftBlockSet S).card = p + d := by rw [liftBlockSet_card_eq, compl_card_eq hS, add_comm]

private lemma det_blockLaplace_plucker_add {p d : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin p) (Fin (p + d)) R) (B : Matrix (Fin (p + d)) (Fin (p + d)) R)
    (C : Matrix (Fin d) (Fin (p + d)) R) :
    ∑ S ∈ ((Finset.univ : Finset (Fin (p + d))).powersetCard p).attach,
        (-1 : R) ^ (∑ s ∈ S.1, (s : ℕ) + p.choose 2) *
          (vertStack A (B.submatrix (S.1ᶜ.orderEmbOfFin (compl_card_eq
            (mem_powersetCard.mp S.2).2)) id)).det *
          (vertStack (B.submatrix (S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2) id) C).det =
      B.det * (vertStack A C).det := by
  let q := p + d
  let M₀ : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) R :=
    fromBlocks B B (vertStack A (0 : Matrix (Fin d) (Fin q) R))
      (vertStack (0 : Matrix (Fin p) (Fin q) R) C)
  let M : Matrix (Fin (q + q)) (Fin (q + q)) R :=
    M₀.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hM_det : M.det = (-1 : R) ^ p * B.det * (vertStack A C).det := by
    have hShear : M₀ * blockUpperShear (-1 : Matrix (Fin q) (Fin q) R) =
        fromBlocks B 0 (vertStack A (0 : Matrix (Fin d) (Fin q) R)) (vertStack (-A) C) := by
      rw [blockUpperShear_def, fromBlocks_multiply]; congr 1
      · simp
      · simp
      · simp
      · simp only [Matrix.mul_neg, Matrix.mul_one]; ext i j; cases i using Fin.addCases <;> simp
    have hdiag : vertStack (-A) C =
        Matrix.diagonal (Fin.addCases (fun _ ↦ (-1 : R)) (fun _ ↦ (1 : R))) * vertStack A C := by
      ext i j; cases i using Fin.addCases <;> simp [Matrix.diagonal_mul]
    calc M.det = (M.submatrix finSumFinEquiv finSumFinEquiv).det :=
          (Matrix.det_submatrix_equiv_self finSumFinEquiv M).symm
      _ = M₀.det * (blockUpperShear (-1 : Matrix (Fin q) (Fin q) R)).det := by
          rw [show M.submatrix finSumFinEquiv finSumFinEquiv = M₀ from by ext i j; simp [M],
            det_blockUpperShear, mul_one]
      _ = (fromBlocks B 0 (vertStack A 0) (vertStack (-A) C)).det := by
          rw [← Matrix.det_mul, hShear]
      _ = B.det * (vertStack (-A) C).det := Matrix.det_fromBlocks_zero₁₂ _ _ _
      _ = B.det * ((-1 : R) ^ p * (vertStack A C).det) := by
          rw [hdiag, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_add]; simp
      _ = (-1 : R) ^ p * B.det * (vertStack A C).det := by ring
  rw [det_blockLaplace M] at hM_det
  let σFlip : Perm (Fin q) := finAddFlip.trans (finCongr (Nat.add_comm d p))
  have hLift_emb (S : Finset (Fin q)) (hS : S.card = p) :
      ⇑((liftBlockSet S).orderEmbOfFin (liftBlockSet_card S hS)) ∘ σFlip =
        Fin.addCases (fun a : Fin p ↦ Fin.natAdd q (Fin.castAdd d a))
          (fun b : Fin d ↦ Fin.castAdd q (Sᶜ.orderEmbOfFin (compl_card_eq hS) b)) := by
    have hEq : ⇑((liftBlockSet S).orderEmbOfFin (liftBlockSet_card S hS)) =
        (Fin.addCases (fun b : Fin d ↦ Fin.castAdd q (Sᶜ.orderEmbOfFin (compl_card_eq hS) b))
          (fun a : Fin p ↦ Fin.natAdd q (Fin.castAdd d a))) ∘ finCongr (Nat.add_comm p d) := by
      refine (Finset.orderEmbOfFin_unique (liftBlockSet_card S hS) (fun x ↦ ?_)
        (fun x y hxy ↦ ?_)).symm
      · simp only [Function.comp_apply]
        cases finCongr (Nat.add_comm p d) x using Fin.addCases with
        | left b =>
          rw [Fin.addCases_left]
          exact (mem_liftBlockSet S _).mpr (Or.inl ⟨_, Finset.orderEmbOfFin_mem Sᶜ _ b, rfl⟩)
        | right a => rw [Fin.addCases_right]; exact (mem_liftBlockSet S _).mpr (Or.inr ⟨a, rfl⟩)
      · simp only [Function.comp_apply]
        have hxy' : finCongr (Nat.add_comm p d) x < finCongr (Nat.add_comm p d) y := hxy
        generalize finCongr (Nat.add_comm p d) x = x' at hxy' ⊢
        generalize finCongr (Nat.add_comm p d) y = y' at hxy' ⊢
        cases x' using Fin.addCases with
        | left b => cases y' using Fin.addCases with
          | left b' =>
            have hb : b < b' := Fin.lt_def.mpr (by
              simp only [Fin.lt_def, Fin.val_castAdd] at hxy'; exact hxy')
            simpa only [Fin.addCases_left, Fin.lt_def, Fin.val_castAdd] using
              (Sᶜ.orderEmbOfFin (compl_card_eq hS)).strictMono hb
          | right a' => simp only [Fin.addCases_left, Fin.addCases_right, Fin.lt_def,
              Fin.val_castAdd, Fin.val_natAdd]; omega
        | right a => cases y' using Fin.addCases with
          | left b' =>
            exfalso; simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy'; omega
          | right a' => simp only [Fin.addCases_right, Fin.lt_def, Fin.val_natAdd,
              Fin.val_castAdd] at hxy' ⊢; omega
    ext x; rw [Function.comp_apply, hEq, Function.comp_apply]
    cases x using Fin.addCases with
    | left a =>
      have h1 : finCongr (Nat.add_comm p d) (σFlip (Fin.castAdd d a)) = Fin.natAdd d a := by
        change finCongr (Nat.add_comm p d) (finCongr (Nat.add_comm d p)
          (finAddFlip (Fin.castAdd d a))) = Fin.natAdd d a
        rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
        exact finAddFlip_apply_castAdd a d
      rw [h1, Fin.addCases_right, Fin.addCases_left]
    | right b =>
      have h1 : finCongr (Nat.add_comm p d) (σFlip (Fin.natAdd p b)) = Fin.castAdd p b := by
        change finCongr (Nat.add_comm p d) (finCongr (Nat.add_comm d p)
          (finAddFlip (Fin.natAdd p b))) = Fin.castAdd p b
        rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
        exact finAddFlip_apply_natAdd b p
      rw [h1, Fin.addCases_left, Fin.addCases_right]
  have hLiftC_emb (S : Finset (Fin q)) (hS : S.card = p) :
      ⇑((liftBlockSet S)ᶜ.orderEmbOfFin (compl_card_eq (liftBlockSet_card S hS))) =
        Fin.addCases (fun a : Fin p ↦ Fin.castAdd q (S.orderEmbOfFin hS a))
          (fun b : Fin d ↦ Fin.natAdd q (Fin.natAdd p b)) := by
    refine (Finset.orderEmbOfFin_unique (compl_card_eq (liftBlockSet_card S hS))
      (fun x ↦ ?_) (fun x y hxy ↦ ?_)).symm
    · cases x using Fin.addCases with
      | left a =>
        rw [Fin.addCases_left, Finset.mem_compl, mem_liftBlockSet]; push Not
        refine ⟨fun b hb hba ↦ ?_, fun _ hc ↦ by have := congrArg Fin.val hc; simp at this; omega⟩
        rw [Fin.castAdd_injective q q hba] at hb
        exact (Finset.mem_compl.mp hb) (Finset.orderEmbOfFin_mem S hS a)
      | right b =>
        rw [Fin.addCases_right, Finset.mem_compl, mem_liftBlockSet]; push Not
        exact ⟨fun _ _ h ↦ by have := congrArg Fin.val h; simp at this; omega,
          fun _ h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
    · cases x using Fin.addCases with
      | left a => cases y using Fin.addCases with
        | left a' =>
          have ha : a < a' := Fin.lt_def.mpr (by
            simp only [Fin.lt_def, Fin.val_castAdd] at hxy; exact hxy)
          simpa only [Fin.addCases_left, Fin.lt_def, Fin.val_castAdd] using
            (S.orderEmbOfFin hS).strictMono ha
        | right b' => simp only [Fin.addCases_left, Fin.addCases_right, Fin.lt_def,
            Fin.val_castAdd, Fin.val_natAdd]; omega
      | right b => cases y using Fin.addCases with
        | left a' => exfalso; simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy; omega
        | right b' => simp only [Fin.addCases_right, Fin.lt_def, Fin.val_natAdd] at hxy ⊢; omega
  have hM_cast (x y : Fin q) : M (Fin.castAdd q x) (Fin.castAdd q y) = B x y := by
    change M₀ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl x)))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl y))) = B x y
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  have hM_cast_nat (x y : Fin q) : M (Fin.castAdd q x) (Fin.natAdd q y) = B x y := by
    change M₀ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl x)))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr y))) = B x y
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  have hM_nat_cast (x y : Fin q) :
      M (Fin.natAdd q x) (Fin.castAdd q y) = vertStack A (0 : Matrix (Fin d) (Fin q) R) x y := by
    change M₀ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr x)))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl y))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  have hM_nat_nat (x y : Fin q) :
      M (Fin.natAdd q x) (Fin.natAdd q y) = vertStack (0 : Matrix (Fin p) (Fin q) R) C x y := by
    change M₀ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr x)))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr y))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  have hSubL (S : Finset (Fin q)) (hS : S.card = p) :
      (M.submatrix ((liftBlockSet S).orderEmbOfFin (liftBlockSet_card S hS)) (Fin.castAdd q)).det =
        (-1 : R) ^ (p * d) *
          (vertStack A (B.submatrix (Sᶜ.orderEmbOfFin (compl_card_eq hS)) id)).det := by
    have hEq : (M.submatrix ((liftBlockSet S).orderEmbOfFin (liftBlockSet_card S hS))
          (Fin.castAdd q)).submatrix σFlip id =
        vertStack A (B.submatrix (Sᶜ.orderEmbOfFin (compl_card_eq hS)) id) := by
      ext r c; simp only [submatrix_apply, id_eq]
      rw [show ((liftBlockSet S).orderEmbOfFin (liftBlockSet_card S hS)) (σFlip r) =
        Fin.addCases (fun a : Fin p ↦ Fin.natAdd q (Fin.castAdd d a))
          (fun b : Fin d ↦ Fin.castAdd q (Sᶜ.orderEmbOfFin (compl_card_eq hS) b)) r from
        congrFun (hLift_emb S hS) r]
      cases r using Fin.addCases with
      | left a => rw [Fin.addCases_left, hM_nat_cast, vertStack_castAdd, vertStack_castAdd]
      | right b => rw [Fin.addCases_right, hM_cast, vertStack_natAdd, submatrix_apply, id_eq]
    have hdet := congrArg Matrix.det hEq
    rw [Matrix.det_permute, show Perm.sign σFlip = (-1 : ℤˣ) ^ (p * d) from
      sign_finAddFlip_trans_finCongr p d, int_units_neg_one_pow_cast] at hdet
    have hsq : (-1 : R) ^ (p * d) * (-1 : R) ^ (p * d) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (-1 : R) ^ (p * d) * hdet +
      (M.submatrix ((liftBlockSet S).orderEmbOfFin (liftBlockSet_card S hS))
        (Fin.castAdd q)).det * (-hsq)
  have hSubR (S : Finset (Fin q)) (hS : S.card = p) :
      M.submatrix ((liftBlockSet S)ᶜ.orderEmbOfFin (compl_card_eq (liftBlockSet_card S hS)))
          (Fin.natAdd q) = vertStack (B.submatrix (S.orderEmbOfFin hS) id) C := by
    ext r c; simp only [submatrix_apply, hLiftC_emb S hS]
    cases r using Fin.addCases with
    | left a => rw [Fin.addCases_left, hM_cast_nat, vertStack_castAdd, submatrix_apply, id_eq]
    | right b => rw [Fin.addCases_right, hM_nat_nat, vertStack_natAdd, vertStack_natAdd]
  have hSum_lift (S : Finset (Fin q)) :
      ∑ t ∈ liftBlockSet S, (t : ℕ) = ∑ x ∈ Sᶜ, (x : ℕ) + p * q + p.choose 2 := by
    dsimp only [liftBlockSet]
    rw [Finset.sum_union (liftBlockSet_disjoint S),
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.castAdd_injective q q h),
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.castAdd_injective p d (Fin.natAdd_injective q q h))]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, sum_fin_val, add_assoc]
  have hTwo_p_choose : 2 * p.choose 2 + p = p * p := by
    have hmul : 2 * (p * (p - 1) / 2) = p * (p - 1) := by
      rcases Nat.even_mul_pred_self p with ⟨r, hr⟩; omega
    rw [Nat.choose_two_right p, hmul]; cases p <;> simp [Nat.mul_succ, add_comm]
  let f : {S : Finset (Fin q) // S ∈ Finset.univ.powersetCard p} → R := fun S ↦
    (-1 : R) ^ p * ((-1 : R) ^ (∑ s ∈ S.1, (s : ℕ) + p.choose 2) *
      (vertStack A (B.submatrix (S.1ᶜ.orderEmbOfFin (compl_card_eq
        (mem_powersetCard.mp S.2).2)) id)).det *
      (vertStack (B.submatrix (S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2) id) C).det)
  let g : {T : Finset (Fin (q + q)) // T ∈ Finset.univ.powersetCard q} → R := fun T ↦
    (-1 : R) ^ (∑ t ∈ T.1, (t : ℕ) + q.choose 2) *
      (M.submatrix (T.1.orderEmbOfFin (mem_powersetCard.mp T.2).2) (Fin.castAdd q)).det *
      (M.submatrix (T.1ᶜ.orderEmbOfFin (compl_card_eq (mem_powersetCard.mp T.2).2))
        (Fin.natAdd q)).det
  have hf_eq_g (S : {S : Finset (Fin q) // S ∈ Finset.univ.powersetCard p}) :
      f S = g ⟨liftBlockSet S.1, mem_powersetCard.mpr ⟨Finset.subset_univ _,
        liftBlockSet_card S.1 (mem_powersetCard.mp S.2).2⟩⟩ := by
    have hS := (mem_powersetCard.mp S.2).2; dsimp [f, g]
    rw [hSubL S.1 hS, hSubR S.1 hS, hSum_lift S.1]
    have hSign : (-1 : R) ^ (p + (∑ s ∈ S.1, (s : ℕ) + p.choose 2)) =
        (-1 : R) ^ ((∑ x ∈ S.1ᶜ, (x : ℕ) + p * q + p.choose 2 + q.choose 2) + p * d) := by
      refine neg_one_pow_eq_of_add_even (c := q.choose 2 + p * p + p * d) ?_
      have hsc : ∑ s ∈ S.1, (s : ℕ) + ∑ x ∈ S.1ᶜ, (x : ℕ) = q.choose 2 := by
        rw [Finset.sum_add_sum_compl, ← sum_fin_val q]
      have hq : q = p + d := rfl; nlinarith [hsc, hq, hTwo_p_choose]
    have hSign' : (-1 : R) ^ p * (-1 : R) ^ (∑ s ∈ S.1, (s : ℕ) + p.choose 2) =
        (-1 : R) ^ (∑ x ∈ S.1ᶜ, (x : ℕ) + p * q + p.choose 2 + q.choose 2) *
          (-1 : R) ^ (p * d) := by simpa only [← pow_add] using hSign
    linear_combination (vertStack A (B.submatrix (S.1ᶜ.orderEmbOfFin (compl_card_eq hS)) id)).det *
      (vertStack (B.submatrix (S.1.orderEmbOfFin hS) id) C).det * hSign'
  have hBij : ∑ S ∈ ((Finset.univ : Finset (Fin q)).powersetCard p).attach, f S =
      ∑ T ∈ ((Finset.univ : Finset (Fin (q + q))).powersetCard q).attach, g T := by
    refine Finset.sum_bij_ne_zero
      (fun S _ _ ↦ ⟨liftBlockSet S.1, mem_powersetCard.mpr ⟨Finset.subset_univ _,
        liftBlockSet_card S.1 (mem_powersetCard.mp S.2).2⟩⟩)
      (fun _ _ _ ↦ Finset.mem_attach _ _) ?_ ?_ (fun S _ _ ↦ hf_eq_g S)
    · intro S₁ _ _ S₂ _ _ hEq
      have h12 : liftBlockSet S₁.1 = liftBlockSet S₂.1 := congrArg Subtype.val hEq
      ext x
      have hx (S : Finset (Fin q)) : x ∉ S ↔ Fin.castAdd q x ∈ liftBlockSet S := by
        rw [mem_liftBlockSet]; simp only [Finset.mem_compl]
        exact ⟨fun h ↦ Or.inl ⟨x, h, rfl⟩, by
          rintro (⟨b, hb, hbx⟩ | ⟨a, ha⟩)
          · rwa [← Fin.castAdd_injective q q hbx]
          · have := congrArg Fin.val ha; simp at this; omega⟩
      have hx12 := hx S₁.1; have hx21 := hx S₂.1; rw [h12] at hx12; tauto
    · intro T _ hgT
      have hT := (mem_powersetCard.mp T.2).2
      have hnoC : ∀ b : Fin d, Fin.natAdd q (Fin.natAdd p b) ∉ T.1 := fun b hb ↦ by
        have hmap : Fin.natAdd q (Fin.natAdd p b) ∈
            Finset.map (T.1.orderEmbOfFin hT).toEmbedding Finset.univ := by
          rwa [Finset.map_orderEmbOfFin_univ]
        rcases Finset.mem_map.mp hmap with ⟨k, _, hk⟩
        change (T.1.orderEmbOfFin hT) k = Fin.natAdd q (Fin.natAdd p b) at hk
        exact hgT (by
          dsimp [g]
          rw [Matrix.det_eq_zero_of_row_eq_zero k (fun c ↦ by
            simp only [submatrix_apply, hk, hM_nat_cast, vertStack_natAdd]; rfl),
            mul_zero, zero_mul])
      have hallA : ∀ a : Fin p, Fin.natAdd q (Fin.castAdd d a) ∈ T.1 := fun a ↦ by
        by_contra hna
        have hmap : Fin.natAdd q (Fin.castAdd d a) ∈
            Finset.map (T.1ᶜ.orderEmbOfFin (compl_card_eq hT)).toEmbedding Finset.univ := by
          rw [Finset.map_orderEmbOfFin_univ]; exact Finset.mem_compl.mpr hna
        rcases Finset.mem_map.mp hmap with ⟨k, _, hk⟩
        change (T.1ᶜ.orderEmbOfFin (compl_card_eq hT)) k = Fin.natAdd q (Fin.castAdd d a) at hk
        have hzero :
            (M.submatrix (T.1ᶜ.orderEmbOfFin (compl_card_eq hT)) (Fin.natAdd q)).det = 0 :=
          Matrix.det_eq_zero_of_row_eq_zero k fun c ↦ by
            simp only [submatrix_apply, hk, hM_nat_nat, vertStack_castAdd]; rfl
        exact hgT (by simp [g, hzero])
      let S : Finset (Fin q) := Finset.univ.filter fun x ↦ Fin.castAdd q x ∉ T.1
      have hT_eq : liftBlockSet S = T.1 := by
        ext z; rw [mem_liftBlockSet]
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not, S]
        cases z using Fin.addCases with
        | left x =>
          refine ⟨(by
            rintro (⟨b, hb, hbx⟩ | ⟨a, ha⟩)
            · rwa [← Fin.castAdd_injective q q hbx]
            · have := congrArg Fin.val ha; simp at this; omega), fun hx ↦ Or.inl ⟨x, hx, rfl⟩⟩
        | right r => cases r using Fin.addCases with
          | left a => exact ⟨fun _ ↦ hallA a, fun _ ↦ Or.inr ⟨a, rfl⟩⟩
          | right b =>
            refine ⟨(by
              rintro (⟨_, _, hx⟩ | ⟨_, ha⟩) <;>
                (have := congrArg Fin.val ‹_›; simp at this; omega)),
              fun hb ↦ False.elim (hnoC b hb)⟩
      have hS_card : S.card = p := by
        have hTc : Sᶜ.card + p = T.1.card := by rw [← liftBlockSet_card_eq, hT_eq]
        have hcompl : S.card + Sᶜ.card = p + d := by simp [q]
        omega
      let S' : {S : Finset (Fin q) // S ∈ Finset.univ.powersetCard p} :=
        ⟨S, mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩⟩
      have hT' : ⟨liftBlockSet S'.1, mem_powersetCard.mpr ⟨Finset.subset_univ _,
          liftBlockSet_card S'.1 (mem_powersetCard.mp S'.2).2⟩⟩ = T := Subtype.ext hT_eq
      exact ⟨S', Finset.mem_attach _ _, by rw [hf_eq_g S', hT']; exact hgT, hT'⟩
  have hFinal : (-1 : R) ^ p *
        (∑ S ∈ ((Finset.univ : Finset (Fin q)).powersetCard p).attach,
          (-1 : R) ^ (∑ s ∈ S.1, (s : ℕ) + p.choose 2) *
            (vertStack A (B.submatrix (S.1ᶜ.orderEmbOfFin (compl_card_eq
              (mem_powersetCard.mp S.2).2)) id)).det *
            (vertStack (B.submatrix (S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2) id) C).det) =
      (-1 : R) ^ p * (B.det * (vertStack A C).det) := by
    rw [Finset.mul_sum]; exact hBij.trans (hM_det.trans (by ring))
  have hsq : (-1 : R) ^ p * (-1 : R) ^ p = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : R) ^ p * hFinal +
    (∑ S ∈ ((Finset.univ : Finset (Fin q)).powersetCard p).attach,
        (-1 : R) ^ (∑ s ∈ S.1, (s : ℕ) + p.choose 2) *
          (vertStack A (B.submatrix (S.1ᶜ.orderEmbOfFin (compl_card_eq
            (mem_powersetCard.mp S.2).2)) id)).det *
          (vertStack (B.submatrix (S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2) id) C).det -
      B.det * (vertStack A C).det) * (-hsq)

/-- **Block-Laplace Plücker identity.** For `p ≤ q`, `A : Matrix (Fin p) (Fin q) R`,
`B : Matrix (Fin q) (Fin q) R`, and `C : Matrix (Fin (q - p)) (Fin q) R`, the signed sum over all
`p`-element row subsets of `B` equals
`B.det * ((vertStack A C).submatrix (Fin.cast (Nat.add_sub_of_le hpq).symm) id).det`. -/
theorem det_blockLaplace_plucker {p q : ℕ} (hpq : p ≤ q) {R : Type*} [CommRing R]
    (A : Matrix (Fin p) (Fin q) R) (B : Matrix (Fin q) (Fin q) R)
    (C : Matrix (Fin (q - p)) (Fin q) R) :
    ∑ S ∈ ((Finset.univ : Finset (Fin q)).powersetCard p).attach,
        (-1 : R) ^ (∑ s ∈ S.1, (s : ℕ) + p.choose 2) *
          ((vertStack A (B.submatrix (S.1ᶜ.orderEmbOfFin (by
            rw [Finset.card_compl, Fintype.card_fin, (mem_powersetCard.mp S.2).2])) id)).submatrix
            (Fin.cast (Nat.add_sub_of_le hpq).symm) id).det *
          ((vertStack (B.submatrix (S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2) id) C).submatrix
            (Fin.cast (Nat.add_sub_of_le hpq).symm) id).det =
      B.det * ((vertStack A C).submatrix (Fin.cast (Nat.add_sub_of_le hpq).symm) id).det := by
  let e : Fin (p + (q - p)) ≃ Fin q := finCongr (Nat.add_sub_of_le hpq)
  let A' := A.submatrix id e; let B' := B.submatrix e e; let C' := C.submatrix id e
  have hadd := det_blockLaplace_plucker_add A' B' C'
  have hAC : (vertStack A' C').det =
      ((vertStack A C).submatrix (Fin.cast (Nat.add_sub_of_le hpq).symm) id).det := by
    rw [show vertStack A' C' = ((vertStack A C).submatrix
      (Fin.cast (Nat.add_sub_of_le hpq).symm) id).submatrix e e from by
      ext i j; cases i using Fin.addCases <;> simp [A', C', e], Matrix.det_submatrix_equiv_self e]
  rw [Matrix.det_submatrix_equiv_self e B, hAC] at hadd; rw [← hadd]
  refine Finset.sum_bij (fun S _ ↦ ⟨S.1.map e.symm.toEmbedding,
      mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [(mem_powersetCard.mp S.2).2]⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Finset.map_inj.mp (congrArg Subtype.val h)))
    (fun T _ ↦ ⟨⟨T.1.map e.toEmbedding, mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by simp [(mem_powersetCard.mp T.2).2]⟩⟩, Finset.mem_attach _ _,
      Subtype.ext (by ext x; simp [e])⟩)
    fun S _ ↦ ?_
  have hS := (mem_powersetCard.mp S.2).2
  have hS' : (S.1.map e.symm.toEmbedding).card = p := by simp [hS]
  have hEmb : ⇑((S.1.map e.symm.toEmbedding).orderEmbOfFin hS') =
      e.symm ∘ S.1.orderEmbOfFin hS :=
    (Finset.orderEmbOfFin_unique hS' (fun x ↦ by simp [Finset.orderEmbOfFin_mem])
      (fun _ _ hxy ↦ (S.1.orderEmbOfFin hS).strictMono hxy)).symm
  have hEmbC : ⇑((S.1.map e.symm.toEmbedding)ᶜ.orderEmbOfFin (compl_card_eq hS')) =
      e.symm ∘ S.1ᶜ.orderEmbOfFin (compl_card_sub hS) :=
    (Finset.orderEmbOfFin_unique (compl_card_eq hS') (fun x ↦ by
      simp only [Function.comp_apply, Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply]
      rintro ⟨y, hy, hyx⟩; rw [e.symm.injective hyx] at hy
      exact (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem S.1ᶜ _ x)) hy)
      (fun _ _ hxy ↦ (S.1ᶜ.orderEmbOfFin (compl_card_sub hS)).strictMono hxy)).symm
  have hsum : ∑ t ∈ S.1.map e.symm.toEmbedding, (t : ℕ) = ∑ s ∈ S.1, (s : ℕ) := by
    rw [Finset.sum_map]; rfl
  have h1 : ((vertStack A (B.submatrix (S.1ᶜ.orderEmbOfFin (by
        rw [Finset.card_compl, Fintype.card_fin, hS])) id)).submatrix
        (Fin.cast (Nat.add_sub_of_le hpq).symm) id).det =
      (vertStack A' (B'.submatrix ((S.1.map e.symm.toEmbedding)ᶜ.orderEmbOfFin
        (compl_card_eq hS')) id)).det := by
    rw [show vertStack A' (B'.submatrix ((S.1.map e.symm.toEmbedding)ᶜ.orderEmbOfFin
          (compl_card_eq hS')) id) =
        ((vertStack A (B.submatrix (S.1ᶜ.orderEmbOfFin (compl_card_sub hS)) id)).submatrix
          (Fin.cast (Nat.add_sub_of_le hpq).symm) id).submatrix e e from by
      ext i j; cases i using Fin.addCases with
      | left _ => simp [A', e]
      | right _ =>
        simp only [vertStack_natAdd, submatrix_apply, id_eq, B', Function.comp_apply, hEmbC]
        simp [e], Matrix.det_submatrix_equiv_self e]
  have h2 : ((vertStack (B.submatrix (S.1.orderEmbOfFin hS) id) C).submatrix
        (Fin.cast (Nat.add_sub_of_le hpq).symm) id).det =
      (vertStack (B'.submatrix ((S.1.map e.symm.toEmbedding).orderEmbOfFin hS') id) C').det := by
    rw [show vertStack (B'.submatrix ((S.1.map e.symm.toEmbedding).orderEmbOfFin hS') id) C' =
        ((vertStack (B.submatrix (S.1.orderEmbOfFin hS) id) C).submatrix
          (Fin.cast (Nat.add_sub_of_le hpq).symm) id).submatrix e e from by
      ext i j; cases i using Fin.addCases with
      | left _ =>
        simp only [vertStack_castAdd, submatrix_apply, id_eq, B', Function.comp_apply, hEmb]
        simp [e]
      | right _ => simp [C', e], Matrix.det_submatrix_equiv_self e]
  rw [hsum, h1, h2]

/-- Submatrix specialization of `PaperLib.Matrix.det_blockLaplace_plucker` for row index lists
`a : Fin p → Fin m`, `b : Fin q → Fin m`, `c : Fin (q - p) → Fin m`. -/
theorem det_submatrix_blockLaplace_plucker {m p q : ℕ} (hpq : p ≤ q) {R : Type*} [CommRing R]
    (L : Matrix (Fin m) (Fin q) R) (a : Fin p → Fin m) (b : Fin q → Fin m)
    (c : Fin (q - p) → Fin m) :
    ∑ S ∈ ((Finset.univ : Finset (Fin q)).powersetCard p).attach,
        (-1 : R) ^ (∑ s ∈ S.1, (s : ℕ) + p.choose 2) *
          ((vertStack (L.submatrix a id) (L.submatrix (b ∘ S.1ᶜ.orderEmbOfFin (by
            rw [Finset.card_compl, Fintype.card_fin, (mem_powersetCard.mp S.2).2])) id)).submatrix
            (Fin.cast (Nat.add_sub_of_le hpq).symm) id).det *
          ((vertStack (L.submatrix (b ∘ S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2) id)
            (L.submatrix c id)).submatrix
            (Fin.cast (Nat.add_sub_of_le hpq).symm) id).det =
      (L.submatrix b id).det *
        ((vertStack (L.submatrix a id) (L.submatrix c id)).submatrix
          (Fin.cast (Nat.add_sub_of_le hpq).symm) id).det := by
  simpa only [submatrix_submatrix, Function.id_comp] using
    det_blockLaplace_plucker hpq (L.submatrix a id) (L.submatrix b id) (L.submatrix c id)

end BlockLaplacePlucker

/-! ### 4. Corner Schur complements and Hankel Desnanot–Jacobi recurrences -/

section CornerSchurAndHankel

/-- Left-corner Schur complement of `X : Matrix (Fin (n + 1)) (Fin (n + 1)) K`, pivoting on
`X 0 (Fin.last n)`. -/
def leftCornerSchur {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    X i.succ j.castSucc - X i.succ (Fin.last n) * (X 0 (Fin.last n))⁻¹ * X 0 j.castSucc

theorem leftCornerSchur_def {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    leftCornerSchur X = Matrix.of fun i j ↦
      X i.succ j.castSucc - X i.succ (Fin.last n) * (X 0 (Fin.last n))⁻¹ * X 0 j.castSucc := by rfl

@[simp, grind =] theorem leftCornerSchur_apply {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin n) :
    leftCornerSchur X i j =
      X i.succ j.castSucc - X i.succ (Fin.last n) * (X 0 (Fin.last n))⁻¹ * X 0 j.castSucc := by rfl

/-- Right-corner Schur complement of `X : Matrix (Fin (n + 1)) (Fin (n + 1)) K`, pivoting on
`X (Fin.last n) 0`. -/
def rightCornerSchur {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    X i.castSucc j.succ - X i.castSucc 0 * (X (Fin.last n) 0)⁻¹ * X (Fin.last n) j.succ

theorem rightCornerSchur_def {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    rightCornerSchur X = Matrix.of fun i j ↦
      X i.castSucc j.succ - X i.castSucc 0 * (X (Fin.last n) 0)⁻¹ * X (Fin.last n) j.succ := by rfl

@[simp, grind =] theorem rightCornerSchur_apply {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin n) :
    rightCornerSchur X i j =
      X i.castSucc j.succ - X i.castSucc 0 * (X (Fin.last n) 0)⁻¹ * X (Fin.last n) j.succ := by rfl

@[simp] theorem leftCornerSchur_transpose {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (leftCornerSchur X)ᵀ = rightCornerSchur Xᵀ := by
  ext i j; simp [leftCornerSchur_apply, rightCornerSchur_apply]; ring

@[simp] theorem rightCornerSchur_transpose {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (rightCornerSchur X)ᵀ = leftCornerSchur Xᵀ := by
  ext i j; simp [leftCornerSchur_apply, rightCornerSchur_apply]; ring

/-- **Left-corner Schur complement determinant formula.** -/
theorem det_leftCornerSchur {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hX : X 0 (Fin.last n) ≠ 0) :
    (leftCornerSchur X).det = (-1 : K) ^ n * (X 0 (Fin.last n))⁻¹ * X.det := by
  let σ : Perm (Fin (n + 1)) := (Fin.last n).cycleRange⁻¹
  let Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K := X.submatrix id σ
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  have he_inl (a : Fin 1) : e (Sum.inl a) = 0 := Fin.ext (by simp [e, Fin.eq_zero a])
  have he_inr (i : Fin n) : e (Sum.inr i) = i.succ := Fin.ext (by simp [e])
  let A : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ X 0 (Fin.last n)
  let B : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j ↦ X 0 j.castSucc
  let C : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ ↦ X i.succ (Fin.last n)
  let D : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ X i.succ j.castSucc
  let G : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ (X 0 (Fin.last n))⁻¹
  have hY_blocks : Y.submatrix e e = fromBlocks A B C D := by
    ext r c; rcases r with r | r <;> rcases c with c | c <;>
      simp only [submatrix_apply, id_eq, Y, σ, he_inl, he_inr, cycleRange_inv_zero,
        cycleRange_inv_succ, Fin.succAbove_last, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, A, B, C, D, of_apply]
  have hCGA : C * G * A = C := by
    ext i j; simp [Matrix.mul_apply, A, C, G, inv_mul_cancel_right₀ hX]
  have hSchur : D - C * G * B = leftCornerSchur X := by
    ext i j; simp [Matrix.mul_apply, B, C, D, G, leftCornerSchur_apply]
  have hY_det : Y.det = X 0 (Fin.last n) * (leftCornerSchur X).det := by
    calc Y.det = (Y.submatrix e e).det := (Matrix.det_submatrix_equiv_self e Y).symm
      _ = (fromBlocks A B C D).det := by rw [hY_blocks]
      _ = A.det * (D - C * G * B).det := Matrix.det_fromBlocks_of_mul_eq_left B D hCGA
      _ = X 0 (Fin.last n) * (leftCornerSchur X).det := by rw [hSchur, Matrix.det_fin_one]; rfl
  have hY_det' : Y.det = (-1 : K) ^ n * X.det := by
    rw [show Y = X.submatrix id σ from rfl, Matrix.det_permute',
      show Perm.sign σ = (-1 : ℤˣ) ^ n from by simp [σ, Perm.sign_inv], int_units_neg_one_pow_cast]
  have hEq : X 0 (Fin.last n) * (leftCornerSchur X).det = (-1 : K) ^ n * X.det :=
    hY_det.symm.trans hY_det'
  calc (leftCornerSchur X).det
      = (X 0 (Fin.last n))⁻¹ * (X 0 (Fin.last n) * (leftCornerSchur X).det) := by
        rw [inv_mul_cancel_left₀ hX]
    _ = (X 0 (Fin.last n))⁻¹ * ((-1 : K) ^ n * X.det) := by rw [hEq]
    _ = (-1 : K) ^ n * (X 0 (Fin.last n))⁻¹ * X.det := by ring

/-- **Right-corner Schur complement determinant formula.** -/
theorem det_rightCornerSchur {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hX : X (Fin.last n) 0 ≠ 0) :
    (rightCornerSchur X).det = (-1 : K) ^ n * (X (Fin.last n) 0)⁻¹ * X.det := by
  have h := det_leftCornerSchur Xᵀ (by simpa using hX)
  rwa [← rightCornerSchur_transpose, det_transpose, det_transpose] at h

/-- **Hankel Desnanot–Jacobi recurrence** over any commutative ring `R`. -/
theorem det_hankel_desnanotJacobi {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) :
    (hankel (m + 1) (m + 1) b).det * (hankel (m + 1) (m + 1) (fun k ↦ b (k + 2))).det =
      (hankel m m (fun k ↦ b (k + 2))).det * (hankel (m + 2) (m + 2) b).det +
        (hankel (m + 1) (m + 1) (fun k ↦ b (k + 1))).det ^ 2 := by
  let H := hankel (m + 2) (m + 2) b
  have hcore : interiorCore H = hankel m m (fun k ↦ b (k + 2)) := by
    ext i j; simp [H, interiorCore_apply, hankel_apply]; congr 1; omega
  have h00 : H.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
      hankel (m + 1) (m + 1) b := by ext i j; simp [H, hankel_apply, Fin.succAbove_last]
  have h11 : H.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove =
      hankel (m + 1) (m + 1) (fun k ↦ b (k + 2)) := by
    ext i j; simp only [submatrix_apply, H, hankel_apply, Fin.zero_succAbove, Fin.val_succ]
    congr 1; omega
  have h01 : H.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove =
      hankel (m + 1) (m + 1) (fun k ↦ b (k + 1)) := by
    ext i j; simp only [submatrix_apply, H, hankel_apply, Fin.succAbove_last, Fin.zero_succAbove,
      Fin.val_castSucc, Fin.val_succ, Nat.add_assoc]
  have h10 : H.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove =
      hankel (m + 1) (m + 1) (fun k ↦ b (k + 1)) := by
    ext i j; simp [H, hankel_apply, Fin.succAbove_last]; congr 1; omega
  have hDJ := det_interiorCore_mul_det H
  rw [hcore, h00, h11, h01, h10] at hDJ; linear_combination -hDJ

/-- Signed Hankel determinant `(-1) ^ m * det (hankel m m b)`. -/
def signedHankelDet {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) : R :=
  (-1 : R) ^ m * (hankel m m b).det

theorem signedHankelDet_def {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) :
    signedHankelDet m b = (-1 : R) ^ m * (hankel m m b).det := by rfl

@[simp] theorem signedHankelDet_zero {R : Type*} [CommRing R] (b : ℕ → R) :
    signedHankelDet 0 b = 1 := by simp [signedHankelDet_def]

/-- **Toda-form Hankel Desnanot–Jacobi recurrence** for `PaperLib.Matrix.signedHankelDet`. -/
theorem det_signedHankel_desnanotJacobi {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) :
    signedHankelDet (m + 1) b * signedHankelDet (m + 1) (fun k ↦ b (k + 2)) =
      signedHankelDet m (fun k ↦ b (k + 2)) * signedHankelDet (m + 2) b +
        signedHankelDet (m + 1) (fun k ↦ b (k + 1)) ^ 2 := by
  have hsq (k : ℕ) : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hpow : (-1 : R) ^ m * (-1 : R) ^ (m + 2) = 1 := by
    rw [pow_add, neg_one_sq, mul_one, hsq m]
  simp only [signedHankelDet_def]
  linear_combination det_hankel_desnanotJacobi m b +
    (hankel (m + 1) (m + 1) b).det * (hankel (m + 1) (m + 1) (fun k ↦ b (k + 2))).det *
      hsq (m + 1) -
    (hankel m m (fun k ↦ b (k + 2))).det * (hankel (m + 2) (m + 2) b).det * hpow -
    (hankel (m + 1) (m + 1) (fun k ↦ b (k + 1))).det ^ 2 * hsq (m + 1)

end CornerSchurAndHankel

end PaperLib.Matrix
