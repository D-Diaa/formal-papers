module

/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Deletion
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Star.Basic

import Mathlib.Tactic.FinCases

/-!
# Affine Type $D_n^{(1)}$ Generalized Cartan, Coxeter Matrices, and TauCeti Bridges

Generalized Cartan matrices and Coxeter matrices of affine type $D_n^{(1)}$ ($n \ge 4$) in
Bourbaki node numbering, together with the central-star presentation of $D_4^{(1)}$, the
explicit node permutation identifying them, the Kac null-root weights, and explicit bridges to
upstream `TauCeti.AffineDynkinType.D` and `TauCeti.starCartanMatrix ![1, 1, 1, 1]`.

## Main declarations

* `AffineWeyl.affineCartanD`, `AffineWeyl.affineCartanD_diag`, `AffineWeyl.affineCartanD_isSymm`,
  `AffineWeyl.affineCartanD_offDiag_nonpos`, `AffineWeyl.affineCartanD_isSimplyLaced`,
  `AffineWeyl.affineCartanD_submatrix_succ`: generalized Cartan matrix of affine type $D_n^{(1)}$
  in Bourbaki node numbering (`0` attached to `2`, and `1, \dots, n` forming the $D_n$ diagram).
* `AffineWeyl.starCartanMatrix4`, `AffineWeyl.starEquiv4`,
  `AffineWeyl.starCartanMatrix4_eq_submatrix_affineCartanD`: central-star Cartan matrix of
  $D_4^{(1)}$ (central node `0`, outer leaves `1, 2, 3, 4`) and its identification with
  `AffineWeyl.affineCartanD 4` via `Equiv.swap 0 2`.
* `AffineWeyl.kacLabels4`, `AffineWeyl.kacLabelsD`,
  `AffineWeyl.starCartanMatrix4_mulVec_kacLabels4`,
  `AffineWeyl.vecMul_kacLabels4_starCartanMatrix4`,
  `AffineWeyl.affineCartanD_mulVec_kacLabelsD`,
  `AffineWeyl.vecMul_kacLabelsD_affineCartanD`: Kac null-root weights (`2` on interior nodes
  `2, \dots, n - 2` and `1` on the four leaf nodes `0, 1, n - 1, n`) and kernel identities.
* `AffineWeyl.coxeterMatrixD`, `AffineWeyl.starCoxeterMatrix4`,
  `AffineWeyl.starCoxeterMatrix4_eq_reindex`, `AffineWeyl.starCoxeterMatrix4_apply_self`,
  `AffineWeyl.starCoxeterMatrix4_apply_zero_succ`,
  `AffineWeyl.starCoxeterMatrix4_apply_succ_zero`,
  `AffineWeyl.starCoxeterMatrix4_apply_succ_succ`: affine type $D_n^{(1)}$ and central-star
  $D_4^{(1)}$ Coxeter matrices.
* `AffineWeyl.bourbakiEquivD`, `AffineWeyl.affineCartanD_eq_submatrix_affineDynkinType`,
  `AffineWeyl.marks_D_comp_bourbakiEquivD`,
  `AffineWeyl.starCartanMatrix4_eq_submatrix_affineDynkinType_D4`,
  `AffineWeyl.starIndexEquivD4`, `AffineWeyl.starCartanMatrix_one_four_eq_submatrix`:
  explicit relabelling bridges to `TauCeti.AffineDynkinType.D` and `TauCeti.starCartanMatrix`.
-/

@[expose] public section

open scoped Matrix

namespace AffineWeyl

/-! ### Generalized Cartan Matrices of Affine Type $D_n^{(1)}$ -/

/-- The generalized Cartan matrix of affine type $D_n^{(1)}$ ($n \ge 4$) in Bourbaki node
numbering, where `0` is the affine extension node attached to node `2` and `1, \dots, n` are the
finite $D_n$ nodes. For `n < 4`, off-diagonal entries default to `0`. -/
def affineCartanD (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if n < 4 then 0
    else if (i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) then -1
    else if (1 ≤ i.val ∧ i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨
      (1 ≤ j.val ∧ j.val + 1 = i.val ∧ i.val + 2 ≤ n) then -1
    else if (i.val + 2 = n ∧ (j.val + 1 = n ∨ j.val = n)) ∨
      (j.val + 2 = n ∧ (i.val + 1 = n ∨ i.val = n)) then -1
    else 0

/-- Definitional unfolding of `AffineWeyl.affineCartanD`. -/
theorem affineCartanD_def (n : ℕ) :
    affineCartanD n = Matrix.of fun i j : Fin (n + 1) ↦
      if i = j then 2
      else if n < 4 then 0
      else if (i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) then -1
      else if (1 ≤ i.val ∧ i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨
        (1 ≤ j.val ∧ j.val + 1 = i.val ∧ i.val + 2 ≤ n) then -1
      else if (i.val + 2 = n ∧ (j.val + 1 = n ∨ j.val = n)) ∨
        (j.val + 2 = n ∧ (i.val + 1 = n ∨ i.val = n)) then -1
      else 0 := rfl

/-- Entry formula for `AffineWeyl.affineCartanD`. -/
theorem affineCartanD_apply (n : ℕ) (i j : Fin (n + 1)) :
    affineCartanD n i j =
      if i = j then 2
      else if n < 4 then 0
      else if (i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) then -1
      else if (1 ≤ i.val ∧ i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨
        (1 ≤ j.val ∧ j.val + 1 = i.val ∧ i.val + 2 ≤ n) then -1
      else if (i.val + 2 = n ∧ (j.val + 1 = n ∨ j.val = n)) ∨
        (j.val + 2 = n ∧ (i.val + 1 = n ∨ i.val = n)) then -1
      else 0 := rfl

/-- Every diagonal entry of `AffineWeyl.affineCartanD n` is `2`. -/
@[simp]
theorem affineCartanD_diag (n : ℕ) (i : Fin (n + 1)) : affineCartanD n i i = 2 := by
  simp [affineCartanD]

/-- `AffineWeyl.affineCartanD n` equals its transpose. -/
@[simp]
theorem affineCartanD_transpose (n : ℕ) : (affineCartanD n)ᵀ = affineCartanD n := by
  ext i j
  simp only [affineCartanD, Matrix.transpose_apply, Matrix.of_apply]
  grind

/-- `AffineWeyl.affineCartanD n` is symmetric. -/
theorem affineCartanD_isSymm (n : ℕ) : (affineCartanD n).IsSymm :=
  affineCartanD_transpose n

/-- Every off-diagonal entry of `AffineWeyl.affineCartanD n` is nonpositive. -/
theorem affineCartanD_offDiag_nonpos (n : ℕ) (i j : Fin (n + 1)) (h : i ≠ j) :
    affineCartanD n i j ≤ 0 := by
  simp only [affineCartanD, Matrix.of_apply]
  split_ifs <;> lia

/-- `AffineWeyl.affineCartanD n` is simply laced (off-diagonal entries lie in `{0, -1}`). -/
theorem affineCartanD_isSimplyLaced (n : ℕ) : (affineCartanD n).IsSimplyLaced := by
  intro i j h
  simp only [affineCartanD, Matrix.of_apply]
  grind

/-- Deleting the affine node `0` from `AffineWeyl.affineCartanD n` (`4 ≤ n`) recovers Mathlib's
finite type-$D_n$ Cartan matrix `CartanMatrix.D n`. -/
theorem affineCartanD_submatrix_succ {n : ℕ} (hn : 4 ≤ n) :
    (affineCartanD n).submatrix Fin.succ Fin.succ = CartanMatrix.D n := by
  ext i j
  simp only [Matrix.submatrix_apply, affineCartanD, CartanMatrix.D, Matrix.of_apply,
    Fin.succ_inj, Fin.val_succ]
  have hn4 : ¬ n < 4 := by omega
  have hn2 : ¬ n ≤ 2 := by omega
  simp only [hn4, hn2, ↓reduceIte]
  grind

/-! ### Central-Star Cartan Matrix of $D_4^{(1)}$ -/

/-- The central-star generalized Cartan matrix of affine type $D_4^{(1)}$, where node `0` is the
central node and `1, 2, 3, 4` are the four outer leaf nodes. -/
def starCartanMatrix4 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2 else if i = 0 ∨ j = 0 then -1 else 0

/-- Definitional unfolding of `AffineWeyl.starCartanMatrix4`. -/
theorem starCartanMatrix4_def :
    starCartanMatrix4 = Matrix.of fun i j : Fin 5 ↦
      if i = j then 2 else if i = 0 ∨ j = 0 then -1 else 0 := rfl

/-- Entry formula for `AffineWeyl.starCartanMatrix4`. -/
theorem starCartanMatrix4_apply (i j : Fin 5) :
    starCartanMatrix4 i j = if i = j then 2 else if i = 0 ∨ j = 0 then -1 else 0 := rfl

/-- Diagonal entries of `AffineWeyl.starCartanMatrix4` equal `2`. -/
@[simp]
theorem starCartanMatrix4_diag (i : Fin 5) : starCartanMatrix4 i i = 2 := by
  simp [starCartanMatrix4]

/-- Entries of `AffineWeyl.starCartanMatrix4` between the center `0` and any leaf equal `-1`. -/
@[simp]
theorem starCartanMatrix4_zero_succ (i : Fin 4) : starCartanMatrix4 0 i.succ = -1 := by
  simp [starCartanMatrix4, (Fin.succ_ne_zero i).symm]

/-- Entries of `AffineWeyl.starCartanMatrix4` between any leaf and the center `0` equal `-1`. -/
@[simp]
theorem starCartanMatrix4_succ_zero (i : Fin 4) : starCartanMatrix4 i.succ 0 = -1 := by
  simp [starCartanMatrix4, Fin.succ_ne_zero i]

/-- Entries of `AffineWeyl.starCartanMatrix4` between distinct leaves equal `0`. -/
@[simp]
theorem starCartanMatrix4_succ_succ {i j : Fin 4} (hij : i ≠ j) :
    starCartanMatrix4 i.succ j.succ = 0 := by
  simp [starCartanMatrix4, hij, Fin.succ_ne_zero]

/-- `AffineWeyl.starCartanMatrix4` equals its transpose. -/
@[simp]
theorem starCartanMatrix4_transpose : starCartanMatrix4ᵀ = starCartanMatrix4 := by
  ext i j
  simp only [starCartanMatrix4, Matrix.transpose_apply, Matrix.of_apply]
  grind

/-- `AffineWeyl.starCartanMatrix4` is symmetric. -/
theorem starCartanMatrix4_isSymm : starCartanMatrix4.IsSymm :=
  starCartanMatrix4_transpose

/-- Every off-diagonal entry of `AffineWeyl.starCartanMatrix4` is nonpositive. -/
theorem starCartanMatrix4_offDiag_nonpos (i j : Fin 5) (h : i ≠ j) :
    starCartanMatrix4 i j ≤ 0 := by
  simp only [starCartanMatrix4, Matrix.of_apply]
  split_ifs <;> lia

/-- `AffineWeyl.starCartanMatrix4` is simply laced. -/
theorem starCartanMatrix4_isSimplyLaced : starCartanMatrix4.IsSimplyLaced := by
  intro i j _
  simp only [starCartanMatrix4, Matrix.of_apply]
  grind

/-- The explicit node permutation swapping `0` and `2`, identifying the Bourbaki numbering of
$D_4^{(1)}$ with the central-star numbering. -/
def starEquiv4 : Equiv.Perm (Fin 5) := Equiv.swap 0 2

/-- Definitional unfolding of `AffineWeyl.starEquiv4`. -/
theorem starEquiv4_def : starEquiv4 = Equiv.swap 0 2 := rfl

/-- `AffineWeyl.starEquiv4` is its own inverse. -/
@[simp]
theorem starEquiv4_symm : starEquiv4.symm = starEquiv4 :=
  Equiv.symm_swap 0 2

/-- Reindexing `AffineWeyl.affineCartanD 4` by `AffineWeyl.starEquiv4` yields
`AffineWeyl.starCartanMatrix4`. -/
theorem starCartanMatrix4_eq_submatrix_affineCartanD :
    starCartanMatrix4 = (affineCartanD 4).submatrix starEquiv4 starEquiv4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-! ### Kac Null-Root Weights -/

/-- Kac null-root weights `![2, 1, 1, 1, 1]` for the central-star numbering of $D_4^{(1)}$. -/
def kacLabels4 : Fin 5 → ℤ := ![2, 1, 1, 1, 1]

/-- Definitional unfolding of `AffineWeyl.kacLabels4`. -/
theorem kacLabels4_def : kacLabels4 = ![2, 1, 1, 1, 1] := rfl

/-- Kac null-root weights for affine type $D_n^{(1)}$ ($n \ge 4$) in Bourbaki numbering: `2` on
interior nodes `2, \dots, n - 2` and `1` on the four leaf nodes `0, 1, n - 1, n`. -/
def kacLabelsD (n : ℕ) : Fin (n + 1) → ℤ := fun i ↦
  if 2 ≤ i.val ∧ i.val + 2 ≤ n then 2 else 1

/-- Definitional unfolding of `AffineWeyl.kacLabelsD`. -/
theorem kacLabelsD_def (n : ℕ) :
    kacLabelsD n = fun i : Fin (n + 1) ↦ if 2 ≤ i.val ∧ i.val + 2 ≤ n then 2 else 1 := rfl

/-- Evaluation formula for `AffineWeyl.kacLabelsD`. -/
theorem kacLabelsD_apply (n : ℕ) (i : Fin (n + 1)) :
    kacLabelsD n i = if 2 ≤ i.val ∧ i.val + 2 ≤ n then 2 else 1 := rfl

/-- Precomposing `AffineWeyl.kacLabelsD 4` with `AffineWeyl.starEquiv4` gives
`AffineWeyl.kacLabels4`. -/
theorem kacLabelsD_comp_starEquiv4 : kacLabelsD 4 ∘ starEquiv4 = kacLabels4 := by
  ext i
  fin_cases i <;> decide

/-- `AffineWeyl.kacLabels4` is a right null vector of `AffineWeyl.starCartanMatrix4`. -/
theorem starCartanMatrix4_mulVec_kacLabels4 : starCartanMatrix4 *ᵥ kacLabels4 = 0 := by
  ext i
  fin_cases i <;> decide

/-- `AffineWeyl.kacLabels4` is a left null vector of `AffineWeyl.starCartanMatrix4`. -/
theorem vecMul_kacLabels4_starCartanMatrix4 : kacLabels4 ᵥ* starCartanMatrix4 = 0 := by
  ext i
  fin_cases i <;> decide

/-! ### Coxeter Matrices of Affine Type $D_n^{(1)}$ and Central-Star $D_4^{(1)}$ -/

/-- The Coxeter matrix of affine type $D_n^{(1)}$ ($n \ge 4$) in Bourbaki node numbering. -/
def coxeterMatrixD (n : ℕ) : CoxeterMatrix (Fin (n + 1)) where
  M := Matrix.of fun i j ↦
    if i = j then 1 else if affineCartanD n i j = -1 then 3 else 2
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm (a := j) (b := i),
      (affineCartanD_isSymm n).apply i j]
  diagonal i := by simp
  off_diagonal i j hij := by
    simp only [Matrix.of_apply, hij, ↓reduceIte]
    split_ifs <;> decide

/-- Entry formula for `AffineWeyl.coxeterMatrixD`. -/
theorem coxeterMatrixD_apply (n : ℕ) (i j : Fin (n + 1)) :
    coxeterMatrixD n i j =
      if i = j then 1 else if affineCartanD n i j = -1 then 3 else 2 := rfl

/-- The Coxeter matrix of affine type $D_4^{(1)}$ in central-star numbering (`0` central,
`1, 2, 3, 4` outer leaves). -/
def starCoxeterMatrix4 : CoxeterMatrix (Fin 5) where
  M := Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 ∨ j = 0 then 3 else 2
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    grind
  diagonal i := by simp
  off_diagonal i j hij := by
    simp only [Matrix.of_apply, hij, ↓reduceIte]
    split_ifs <;> decide

/-- Entry formula for `AffineWeyl.starCoxeterMatrix4`. -/
theorem starCoxeterMatrix4_apply (i j : Fin 5) :
    starCoxeterMatrix4 i j = if i = j then 1 else if i = 0 ∨ j = 0 then 3 else 2 := rfl

/-- Diagonal entries of `AffineWeyl.starCoxeterMatrix4` equal `1`. -/
theorem starCoxeterMatrix4_apply_self (i : Fin 5) : starCoxeterMatrix4 i i = 1 :=
  starCoxeterMatrix4.diagonal i

/-- Off-diagonal entries of `AffineWeyl.starCoxeterMatrix4` between `0` and `i.succ` equal `3`. -/
@[simp]
theorem starCoxeterMatrix4_apply_zero_succ (i : Fin 4) : starCoxeterMatrix4 0 i.succ = 3 := by
  simp [starCoxeterMatrix4_apply, (Fin.succ_ne_zero i).symm]

/-- Off-diagonal entries of `AffineWeyl.starCoxeterMatrix4` between `i.succ` and `0` equal `3`. -/
@[simp]
theorem starCoxeterMatrix4_apply_succ_zero (i : Fin 4) : starCoxeterMatrix4 i.succ 0 = 3 := by
  simp [starCoxeterMatrix4_apply, Fin.succ_ne_zero i]

/-- Off-diagonal entries of `AffineWeyl.starCoxeterMatrix4` between distinct leaves `i.succ` and
`j.succ` equal `2`. -/
@[simp]
theorem starCoxeterMatrix4_apply_succ_succ {i j : Fin 4} (hij : i ≠ j) :
    starCoxeterMatrix4 i.succ j.succ = 2 := by
  simp [starCoxeterMatrix4_apply, hij, Fin.succ_ne_zero]

/-- Reindexing `AffineWeyl.coxeterMatrixD 4` by `AffineWeyl.starEquiv4` gives
`AffineWeyl.starCoxeterMatrix4`. -/
theorem starCoxeterMatrix4_eq_reindex :
    starCoxeterMatrix4 = (coxeterMatrixD 4).reindex starEquiv4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> decide

/-! ### Bridges to Upstream `TauCeti` Affine $D_n$ and Star Cartan Matrices -/

private lemma bourbakiNode_D_val_fin {n : ℕ} (j : Fin n) :
    ((TauCeti.AffineDynkinType.D n).bourbakiNode ⟨j.val, j.isLt⟩ : ℕ) =
      if j.val = 0 then n - 1 else if j.val = n - 1 then n else j.val :=
  TauCeti.AffineDynkinType.bourbakiNode_D_val n ⟨j.val, j.isLt⟩

/-- Explicit equivalence between Bourbaki node numbering `Fin (n + 1)` for $D_n^{(1)}$ (`4 ≤ n`)
and `Fin (TauCeti.AffineDynkinType.D n).nodes`, sending `0 ↦ 0` and
`j.succ ↦ (TauCeti.AffineDynkinType.D n).bourbakiNode j` (specifically `0 ↦ 0`, `1 ↦ n - 1`,
`k ↦ k - 1` for `2 ≤ k ≤ n - 1`, and `n ↦ n`). -/
def bourbakiEquivD (n : ℕ) (hn : 4 ≤ n) :
    Fin (n + 1) ≃ Fin (TauCeti.AffineDynkinType.D n).nodes where
  toFun := Fin.cases 0 fun j ↦
    (TauCeti.AffineDynkinType.D n).bourbakiNode ⟨j.val, j.isLt⟩
  invFun x :=
    if h0 : (x : ℕ) = 0 then 0
    else (⟨if (x : ℕ) = n - 1 then 0 else if (x : ℕ) = n then n - 1 else (x : ℕ), by
      have hx : (x : ℕ) < n + 1 := x.isLt
      split_ifs <;> omega⟩ : Fin n).succ
  left_inv k := by
    refine Fin.cases rfl (fun j ↦ ?_) k
    have hj : (j : ℕ) < n := j.isLt
    have hval : ((Fin.cases (0 : Fin (TauCeti.AffineDynkinType.D n).nodes)
        (fun j : Fin n ↦ (TauCeti.AffineDynkinType.D n).bourbakiNode ⟨j.val, j.isLt⟩)
        j.succ : Fin (TauCeti.AffineDynkinType.D n).nodes) : ℕ) =
        if j.val = 0 then n - 1 else if j.val = n - 1 then n else j.val :=
      bourbakiNode_D_val_fin j
    dsimp only
    rw [Fin.ext_iff]
    split_ifs with h0 h1 hn_eq
    · rw [h0] at hval; exfalso; split_ifs at hval <;> omega
    · rw [h1] at hval; simp only [Fin.val_succ]; split_ifs at hval <;> omega
    · rw [hn_eq] at hval; simp only [Fin.val_succ]; split_ifs at hval <;> omega
    · simp only [Fin.val_succ]; split_ifs at hval <;> omega
  right_inv x := by
    have hx : (x : ℕ) < n + 1 := x.isLt
    dsimp only
    by_cases h0 : (x : ℕ) = 0
    · rw [dite_eq_left h0]
      dsimp only [Fin.cases_zero]
      exact Fin.ext h0.symm
    · rw [dite_eq_right h0]
      dsimp only [Fin.cases_succ]
      rw [Fin.ext_iff]
      let j : Fin n := ⟨if (x : ℕ) = n - 1 then 0 else if (x : ℕ) = n then n - 1 else (x : ℕ),
        by split_ifs <;> omega⟩
      have hval := bourbakiNode_D_val_fin j
      dsimp only [j] at hval
      rw [hval]
      split_ifs <;> omega

/-- `AffineWeyl.bourbakiEquivD` fixes `0`. -/
theorem bourbakiEquivD_zero (n : ℕ) (hn : 4 ≤ n) : bourbakiEquivD n hn 0 = 0 := rfl

/-- On nonzero nodes `j.succ`, `AffineWeyl.bourbakiEquivD` agrees with
`(TauCeti.AffineDynkinType.D n).bourbakiNode`. -/
theorem bourbakiEquivD_succ (n : ℕ) (hn : 4 ≤ n) (j : Fin n) :
    bourbakiEquivD n hn j.succ = (TauCeti.AffineDynkinType.D n).bourbakiNode ⟨j.val, j.isLt⟩ :=
  rfl

/-- Explicit index formula for `AffineWeyl.bourbakiEquivD n hn k`. -/
theorem bourbakiEquivD_val (n : ℕ) (hn : 4 ≤ n) (k : Fin (n + 1)) :
    (bourbakiEquivD n hn k : ℕ) =
      if k.val = 0 then 0
      else if k.val = 1 then n - 1
      else if k.val = n then n
      else k.val - 1 := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [bourbakiEquivD_zero]
    simp only [Fin.val_zero, ↓reduceIte]
  · rw [bourbakiEquivD_succ, bourbakiNode_D_val_fin]
    have hj : (j : ℕ) < n := j.isLt
    have hs : j.succ.val = j.val + 1 := Fin.val_succ j
    split_ifs <;> omega

private lemma affineCartanD_zero_succ_eq_tauCeti {n : ℕ} (hn : 4 ≤ n) (b : Fin n) :
    affineCartanD n 0 b.succ =
      (TauCeti.AffineDynkinType.D n).cartanMatrix 0
        ((TauCeti.AffineDynkinType.D n).bourbakiNode ⟨b.val, b.isLt⟩) := by
  have hb : b.val < n := b.isLt
  have hbv : b.succ.val = b.val + 1 := Fin.val_succ b
  have h0v : (0 : Fin (n + 1)).val = 0 := rfl
  have hne : (0 : Fin (n + 1)) ≠ b.succ := (Fin.succ_ne_zero b).symm
  have hn4 : ¬ n < 4 := by omega
  have hL : affineCartanD n 0 b.succ = if b.val = 1 then -1 else 0 := by
    rw [affineCartanD_apply, ite_eq_right hne, ite_eq_right hn4]
    split_ifs <;> omega
  have hneR : (0 : Fin (TauCeti.AffineDynkinType.D n).nodes) ≠
      (TauCeti.AffineDynkinType.D n).bourbakiNode ⟨b.val, b.isLt⟩ := by
    rw [← TauCeti.AffineDynkinType.affineNode_D n]
    exact (TauCeti.AffineDynkinType.bourbakiNode_ne_affineNode
      (TauCeti.AffineDynkinType.valid_D.mpr hn) ⟨b.val, b.isLt⟩).symm
  have hadj : (TauCeti.AffineDynkinType.D n).graph.Adj 0
      ((TauCeti.AffineDynkinType.D n).bourbakiNode ⟨b.val, b.isLt⟩) ↔ b.val = 1 := by
    have hD : (TauCeti.AffineDynkinType.D n).graph.Adj 0
        ((TauCeti.AffineDynkinType.D n).bourbakiNode ⟨b.val, b.isLt⟩) ↔ _ :=
      TauCeti.AffineDynkinType.graph_D_adj hn
    rw [hD, bourbakiNode_D_val_fin]
    have h0n : ((0 : Fin (TauCeti.AffineDynkinType.D n).nodes) : ℕ) = 0 := by simp
    rw [h0n]
    by_cases hb0 : b.val = 0
    · rw [ite_eq_left hb0]; omega
    · by_cases hblast : b.val = n - 1
      · rw [ite_eq_right hb0, ite_eq_left hblast]; omega
      · rw [ite_eq_right hb0, ite_eq_right hblast]; omega
  have hR : (TauCeti.AffineDynkinType.D n).cartanMatrix 0
      ((TauCeti.AffineDynkinType.D n).bourbakiNode ⟨b.val, b.isLt⟩) =
      if b.val = 1 then -1 else 0 := by
    rw [TauCeti.AffineDynkinType.cartanMatrix_apply (TauCeti.AffineDynkinType.isGraphical_D n),
      ite_eq_right hneR]
    simp only [hadj]
  exact hL.trans hR.symm

/-- Reindexing `(TauCeti.AffineDynkinType.D n).cartanMatrix` (`4 ≤ n`) along
`AffineWeyl.bourbakiEquivD n hn` recovers `AffineWeyl.affineCartanD n`. -/
theorem affineCartanD_eq_submatrix_affineDynkinType {n : ℕ} (hn : 4 ≤ n) :
    affineCartanD n =
      (TauCeti.AffineDynkinType.D n).cartanMatrix.submatrix
        (bourbakiEquivD n hn) (bourbakiEquivD n hn) := by
  ext i j
  rw [Matrix.submatrix_apply]
  refine Fin.cases (Fin.cases ?_ (fun b ↦ ?_) j) (fun a ↦ Fin.cases ?_ (fun b ↦ ?_) j) i
  · rw [bourbakiEquivD_zero, affineCartanD_diag,
      TauCeti.AffineDynkinType.cartanMatrix_apply_same]
  · rw [bourbakiEquivD_zero, bourbakiEquivD_succ]
    exact affineCartanD_zero_succ_eq_tauCeti hn b
  · rw [bourbakiEquivD_zero, bourbakiEquivD_succ, (affineCartanD_isSymm n).apply 0 a.succ,
      (TauCeti.AffineDynkinType.isSymm_cartanMatrix (TauCeti.AffineDynkinType.D n)).apply 0 _]
    exact affineCartanD_zero_succ_eq_tauCeti hn a
  · rw [bourbakiEquivD_succ, bourbakiEquivD_succ]
    have hL : affineCartanD n a.succ b.succ = CartanMatrix.D n a b :=
      congrFun (congrFun (affineCartanD_submatrix_succ hn) a) b
    have hsub : (TauCeti.AffineDynkinType.D n).cartanMatrix
        ((TauCeti.AffineDynkinType.D n).bourbakiNode ⟨a.val, a.isLt⟩)
        ((TauCeti.AffineDynkinType.D n).bourbakiNode ⟨b.val, b.isLt⟩) =
        (TauCeti.AffineDynkinType.D n).finiteType.cartanMatrix ⟨a.val, a.isLt⟩ ⟨b.val, b.isLt⟩ :=
      congrFun (congrFun (TauCeti.AffineDynkinType.cartanMatrix_submatrix_bourbakiNode
        (TauCeti.AffineDynkinType.valid_D.mpr hn)) ⟨a.val, a.isLt⟩) ⟨b.val, b.isLt⟩
    have hD : (TauCeti.AffineDynkinType.D n).finiteType.cartanMatrix
        ⟨a.val, a.isLt⟩ ⟨b.val, b.isLt⟩ = CartanMatrix.D n a b :=
      congrFun (congrFun (TauCeti.DynkinType.cartanMatrix_D n) a) b
    exact hL.trans (hsub.trans hD).symm

/-- Pulling `(TauCeti.AffineDynkinType.D n).marks` (`4 ≤ n`) back along
`AffineWeyl.bourbakiEquivD n hn` recovers `AffineWeyl.kacLabelsD n`. -/
theorem marks_D_comp_bourbakiEquivD {n : ℕ} (hn : 4 ≤ n) :
    (TauCeti.AffineDynkinType.D n).marks ∘ bourbakiEquivD n hn = kacLabelsD n := by
  ext k
  simp only [Function.comp_apply, TauCeti.AffineDynkinType.marks_D_apply, kacLabelsD_apply,
    bourbakiEquivD_val]
  have hk := k.isLt
  split_ifs <;> omega

/-- For `4 ≤ n`, `AffineWeyl.kacLabelsD n` is a right null vector of
`AffineWeyl.affineCartanD n`. -/
theorem affineCartanD_mulVec_kacLabelsD {n : ℕ} (hn : 4 ≤ n) :
    affineCartanD n *ᵥ kacLabelsD n = 0 := by
  ext i
  rw [affineCartanD_eq_submatrix_affineDynkinType hn, ← marks_D_comp_bourbakiEquivD hn]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, Pi.zero_apply]
  have hnull := congrFun
    (TauCeti.AffineDynkinType.cartanMatrix_mulVec_marks_eq_zero
      (TauCeti.AffineDynkinType.valid_D.mpr hn))
    (bourbakiEquivD n hn i)
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hnull
  have hsum : (∑ j : Fin (n + 1),
      (TauCeti.AffineDynkinType.D n).cartanMatrix (bourbakiEquivD n hn i) (bourbakiEquivD n hn j) *
        (TauCeti.AffineDynkinType.D n).marks (bourbakiEquivD n hn j)) =
      ∑ x : Fin (TauCeti.AffineDynkinType.D n).nodes,
        (TauCeti.AffineDynkinType.D n).cartanMatrix (bourbakiEquivD n hn i) x *
          (TauCeti.AffineDynkinType.D n).marks x :=
    Equiv.sum_comp (bourbakiEquivD n hn) fun x ↦
      (TauCeti.AffineDynkinType.D n).cartanMatrix (bourbakiEquivD n hn i) x *
        (TauCeti.AffineDynkinType.D n).marks x
  exact hsum.trans hnull

/-- For `4 ≤ n`, `AffineWeyl.kacLabelsD n` is a left null vector of
`AffineWeyl.affineCartanD n`. -/
theorem vecMul_kacLabelsD_affineCartanD {n : ℕ} (hn : 4 ≤ n) :
    kacLabelsD n ᵥ* affineCartanD n = 0 := by
  rw [← Matrix.mulVec_transpose, affineCartanD_transpose, affineCartanD_mulVec_kacLabelsD hn]

/-- Reindexing `(TauCeti.AffineDynkinType.D 4).cartanMatrix` by `Equiv.swap 0 1` yields
`AffineWeyl.starCartanMatrix4`. -/
theorem starCartanMatrix4_eq_submatrix_affineDynkinType_D4 :
    starCartanMatrix4 =
      (TauCeti.AffineDynkinType.D 4).cartanMatrix.submatrix
        (Equiv.swap (0 : Fin 5) 1) (Equiv.swap (0 : Fin 5) 1) := by
  ext i j
  change starCartanMatrix4 i j =
    (TauCeti.AffineDynkinType.D 4).cartanMatrix
      (Equiv.swap (0 : Fin 5) 1 i) (Equiv.swap (0 : Fin 5) 1 j)
  have hcm (a b : Fin 5) :=
    TauCeti.AffineDynkinType.cartanMatrix_apply (TauCeti.AffineDynkinType.isGraphical_D 4) a b
  have hadj (a b : Fin 5) :=
    TauCeti.AffineDynkinType.graph_D_adj (n := 4) (by decide) (i := a) (j := b)
  rw [hcm, starCartanMatrix4_apply]
  simp only [hadj]
  fin_cases i <;> fin_cases j <;> decide

private lemma starArmLen_eq_one (i : Fin 4) : (![1, 1, 1, 1] : Fin 4 → ℕ) i = 1 := by
  fin_cases i <;> rfl

/-- Equivalence between `TauCeti.StarIndex ![1, 1, 1, 1]` and `Fin 5` mapping the center `none`
to `0` and the four length-`1` leaf vertices `some ⟨i, _⟩` to `i.succ`. -/
def starIndexEquivD4 : TauCeti.StarIndex ![1, 1, 1, 1] ≃ Fin 5 where
  toFun
    | none => 0
    | some v => v.1.succ
  invFun := Fin.cases none fun i ↦ some ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩
  left_inv
    | none => rfl
    | some ⟨i, t⟩ => by
      have ht : t.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq t.isLt (starArmLen_eq_one i))
      simp only [Fin.cases_succ]
      congr 2
      exact Fin.ext ht.symm
  right_inv k := by
    refine Fin.cases rfl (fun i ↦ rfl) k

/-- `AffineWeyl.starIndexEquivD4` maps the center `none` to `0`. -/
@[simp]
theorem starIndexEquivD4_none : starIndexEquivD4 none = 0 := rfl

/-- `AffineWeyl.starIndexEquivD4` maps each arm vertex `some v` to `v.1.succ`. -/
@[simp]
theorem starIndexEquivD4_some (v : (i : Fin 4) × Fin ((![1, 1, 1, 1] : Fin 4 → ℕ) i)) :
    starIndexEquivD4 (some v) = v.1.succ := rfl

/-- The inverse of `AffineWeyl.starIndexEquivD4` maps `0` to `none`. -/
@[simp]
theorem starIndexEquivD4_symm_zero : starIndexEquivD4.symm 0 = none := rfl

/-- The inverse of `AffineWeyl.starIndexEquivD4` maps `i.succ` to `some ⟨i, 0⟩`. -/
@[simp]
theorem starIndexEquivD4_symm_succ (i : Fin 4) :
    starIndexEquivD4.symm i.succ =
      some ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩ := rfl

/-- `TauCeti.starCartanMatrix ![1, 1, 1, 1]` equals `AffineWeyl.starCartanMatrix4` reindexed
along `AffineWeyl.starIndexEquivD4`. -/
theorem starCartanMatrix_one_four_eq_submatrix :
    TauCeti.starCartanMatrix ![1, 1, 1, 1] =
      starCartanMatrix4.submatrix starIndexEquivD4 starIndexEquivD4 := by
  ext v w
  rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, t⟩
  · simp
  · have ht : t.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq t.isLt (starArmLen_eq_one j))
    simp [ht]
  · have hs : s.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq s.isLt (starArmLen_eq_one i))
    simp [hs]
  · have hs : s.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq s.isLt (starArmLen_eq_one i))
    have ht : t.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq t.isLt (starArmLen_eq_one j))
    rcases eq_or_ne i j with rfl | hij
    · simp [hs, ht]
    · simp [hij]

end AffineWeyl
