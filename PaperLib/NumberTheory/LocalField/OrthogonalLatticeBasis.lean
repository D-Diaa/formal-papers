/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.UltrametricOrthogonal
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Elementary Lattice Operations and Ultrametric Orthogonal Basis Change

Foundations (Lean with standard axioms) for elementary `R`-lattice operations on ultrametric
`N`-orthogonal bases over a non-Archimedean normed field `K` with closed unit-ball subring
`R = {x : K | ‖x‖ ≤ 1}`.

## Main declarations

- `Seminorm.ElemLatticeOp`, `Seminorm.ElemLatticeOp.apply`, `Seminorm.ElemLatticeOp.applyList`,
  `Seminorm.ElemLatticeOp.IsAdmissible`, `Seminorm.ElemLatticeOp.IsAdmissibleList`:
  elementary `R`-lattice operations (unit scaling, swapping, and off-diagonal shearing) and
  admissibility conditions.
- `Seminorm.ElemLatticeOp.matrix`, `Seminorm.ElemLatticeOp.invOp`,
  `Seminorm.ElemLatticeOp.dualOp`, `Seminorm.ElemLatticeOp.invList`:
  elementary transformation matrices, explicit inverses, and inverse-transpose dual operations.
- `Seminorm.IsUltrametricOrthogonal.elemLatticeOp`,
  `Seminorm.IsUltrametricOrthogonal.applyList`:
  admissible elementary `R`-lattice operations preserve `N`-orthogonality, `R`-span,
  `K`-linear independence, and (up to permutation) vector norms.
- `Seminorm.norm_eq_of_antitone_span_eq`,
  `Seminorm.IsUltrametricOrthogonal.exists_elemLatticeOp_list_eq`:
  sorted `N`-orthogonal bases of the same `R`-lattice have identical norm profiles and are
  connected by a finite admissible sequence of elementary `R`-lattice operations.
-/

public section

open scoped NNReal Matrix

namespace Seminorm

section ElementaryOperations

/-- Elementary `R`-lattice column operations on a family of `n` vectors over a subring
`R : Subring K`: scaling one vector by a unit of `R`, swapping two vectors, or adding an
`R`-multiple of one vector to a distinct vector. -/
inductive ElemLatticeOp {K : Type*} [Ring K] (n : ℕ) (R : Subring K) : Type _ where
  | scale (i : Fin n) (u : Rˣ) : ElemLatticeOp n R
  | swap (i j : Fin n) : ElemLatticeOp n R
  | shear (i j : Fin n) (hij : i ≠ j) (c : R) : ElemLatticeOp n R

namespace ElemLatticeOp

section VectorAction

variable {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {n : ℕ} {R : Subring K}

/-- Application of an elementary `R`-lattice operation `op` to a tuple `α : Fin n → V`. -/
def apply (op : ElemLatticeOp n R) (α : Fin n → V) : Fin n → V :=
  match op with
  | .scale i u => fun k ↦ if k = i then ((u : R) : K) • α i else α k
  | .swap i j => α ∘ Equiv.swap i j
  | .shear i j _ c => fun k ↦ if k = i then α i + (c : K) • α j else α k

/-- Function-level formula for `ElemLatticeOp.scale.apply`. -/
theorem apply_scale_def (i : Fin n) (u : Rˣ) (α : Fin n → V) :
    (ElemLatticeOp.scale i u).apply α = fun k ↦ if k = i then ((u : R) : K) • α i else α k := by
  unfold apply; rfl

/-- Pointwise formula for `ElemLatticeOp.scale.apply`. -/
@[simp]
theorem apply_scale_apply (i : Fin n) (u : Rˣ) (α : Fin n → V) (k : Fin n) :
    (ElemLatticeOp.scale i u).apply α k = if k = i then ((u : R) : K) • α i else α k := by
  unfold apply; rfl

/-- Function-level formula for `ElemLatticeOp.swap.apply`. -/
theorem apply_swap_def (R : Subring K) (i j : Fin n) (α : Fin n → V) :
    (ElemLatticeOp.swap (R := R) i j).apply α = α ∘ Equiv.swap i j := by
  unfold apply; rfl

/-- Pointwise formula for `ElemLatticeOp.swap.apply`. -/
@[simp]
theorem apply_swap_apply (R : Subring K) (i j : Fin n) (α : Fin n → V) (k : Fin n) :
    (ElemLatticeOp.swap (R := R) i j).apply α k = α (Equiv.swap i j k) := by
  unfold apply; rfl

/-- Function-level formula for `ElemLatticeOp.shear.apply`. -/
theorem apply_shear_def (i j : Fin n) (hij : i ≠ j) (c : R) (α : Fin n → V) :
    (ElemLatticeOp.shear i j hij c).apply α =
      fun k ↦ if k = i then α i + (c : K) • α j else α k := by
  unfold apply; rfl

/-- Pointwise formula for `ElemLatticeOp.shear.apply`. -/
@[simp]
theorem apply_shear_apply (i j : Fin n) (hij : i ≠ j) (c : R) (α : Fin n → V) (k : Fin n) :
    (ElemLatticeOp.shear i j hij c).apply α k =
      if k = i then α i + (c : K) • α j else α k := by
  unfold apply; rfl

/-- Sequential application of a list of elementary `R`-lattice operations from left to right. -/
def applyList (ops : List (ElemLatticeOp n R)) (α : Fin n → V) : Fin n → V :=
  match ops with
  | [] => α
  | op :: rest => applyList rest (op.apply α)

/-- Unfolding lemma for `ElemLatticeOp.applyList` on the empty list. -/
@[simp]
theorem applyList_nil (α : Fin n → V) :
    applyList ([] : List (ElemLatticeOp n R)) α = α := by
  conv_lhs => unfold applyList

/-- Unfolding lemma for `ElemLatticeOp.applyList` on a cons cell. -/
@[simp]
theorem applyList_cons (op : ElemLatticeOp n R) (rest : List (ElemLatticeOp n R))
    (α : Fin n → V) :
    applyList (op :: rest) α = applyList rest (op.apply α) := by
  conv_lhs => unfold applyList

/-- Composition formula for `ElemLatticeOp.applyList` over list concatenation. -/
@[simp]
theorem applyList_append (ops₁ ops₂ : List (ElemLatticeOp n R)) (α : Fin n → V) :
    applyList (ops₁ ++ ops₂) α = applyList ops₂ (applyList ops₁ α) := by
  induction ops₁ generalizing α with
  | nil => simp
  | cons op rest ih => simp [ih]

/-- Inverse elementary `R`-lattice operation of `op`. -/
def invOp (op : ElemLatticeOp n R) : ElemLatticeOp n R :=
  match op with
  | .scale i u => .scale i u⁻¹
  | .swap i j => .swap i j
  | .shear i j hij c => .shear i j hij (-c)

/-- Simplification of `ElemLatticeOp.invOp` on `scale`. -/
@[simp]
theorem invOp_scale (i : Fin n) (u : Rˣ) :
    (ElemLatticeOp.scale i u).invOp = ElemLatticeOp.scale i u⁻¹ := by
  unfold invOp; rfl

/-- Simplification of `ElemLatticeOp.invOp` on `swap`. -/
@[simp]
theorem invOp_swap (R : Subring K) (i j : Fin n) :
    (ElemLatticeOp.swap (R := R) i j).invOp = ElemLatticeOp.swap (R := R) i j := by
  unfold invOp; rfl

/-- Simplification of `ElemLatticeOp.invOp` on `shear`. -/
@[simp]
theorem invOp_shear (i j : Fin n) (hij : i ≠ j) (c : R) :
    (ElemLatticeOp.shear i j hij c).invOp = ElemLatticeOp.shear i j hij (-c) := by
  unfold invOp; rfl

/-- Applying `op.invOp` after `op` recovers the original tuple. -/
@[simp]
theorem invOp_apply_apply (op : ElemLatticeOp n R) (α : Fin n → V) :
    op.invOp.apply (op.apply α) = α := by
  cases op with
  | scale i u =>
    ext k; by_cases hki : k = i
    · subst hki
      simp only [invOp_scale, apply_scale_apply, ↓reduceIte, smul_smul]
      have hu : (((u⁻¹ : Rˣ) : R) : K) * ((u : R) : K) = 1 := by exact_mod_cast Units.inv_mul u
      rw [hu, one_smul]
    · simp [hki]
  | swap i j => ext k; simp
  | shear i j hij c =>
    ext k; by_cases hki : k = i
    · subst hki; simp [hij.symm]
    · simp [hki]

/-- Applying `op` after `op.invOp` recovers the original tuple. -/
@[simp]
theorem apply_invOp_apply (op : ElemLatticeOp n R) (α : Fin n → V) :
    op.apply (op.invOp.apply α) = α := by
  cases op with
  | scale i u =>
    ext k; by_cases hki : k = i
    · subst hki
      simp only [invOp_scale, apply_scale_apply, ↓reduceIte, smul_smul]
      have hu : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by exact_mod_cast Units.mul_inv u
      rw [hu, one_smul]
    · simp [hki]
  | swap i j => ext k; simp
  | shear i j hij c =>
    ext k; by_cases hki : k = i
    · subst hki; simp [hij.symm]
    · simp [hki]

/-- Reverse list of inverse elementary `R`-lattice operations. -/
def invList (ops : List (ElemLatticeOp n R)) : List (ElemLatticeOp n R) :=
  (ops.map invOp).reverse

/-- Unfolding lemma for `ElemLatticeOp.invList`. -/
theorem invList_def (ops : List (ElemLatticeOp n R)) :
    invList ops = (ops.map invOp).reverse := by
  unfold invList; rfl

/-- Applying `ElemLatticeOp.invList ops` after `ElemLatticeOp.applyList ops` recovers `α`. -/
@[simp]
theorem applyList_invList (ops : List (ElemLatticeOp n R)) (α : Fin n → V) :
    applyList (invList ops) (applyList ops α) = α := by
  induction ops generalizing α with
  | nil => simp [invList_def]
  | cons op rest ih =>
    rw [invList_def, List.map_cons, List.reverse_cons, applyList_append, applyList_cons,
      applyList_nil, ← invList_def, applyList_cons, ih (op.apply α), op.invOp_apply_apply]

/-- Inverse-transpose dual elementary operation of `op`: leaves `swap` fixed, inverts the unit in
`scale`, and maps `shear i j hij c` (`b_i ↦ b_i + c b_j`) to `shear j i hij.symm (-c)`
(`d_j ↦ d_j - c d_i`). -/
def dualOp (op : ElemLatticeOp n R) : ElemLatticeOp n R :=
  match op with
  | .scale i u => .scale i u⁻¹
  | .swap i j => .swap i j
  | .shear i j hij c => .shear j i hij.symm (-c)

/-- Simplification of `ElemLatticeOp.dualOp` on `scale`. -/
@[simp]
theorem dualOp_scale (i : Fin n) (u : Rˣ) :
    (ElemLatticeOp.scale i u).dualOp = ElemLatticeOp.scale i u⁻¹ := by
  unfold dualOp; rfl

/-- Simplification of `ElemLatticeOp.dualOp` on `swap`. -/
@[simp]
theorem dualOp_swap (R : Subring K) (i j : Fin n) :
    (ElemLatticeOp.swap (R := R) i j).dualOp = ElemLatticeOp.swap (R := R) i j := by
  unfold dualOp; rfl

/-- Simplification of `ElemLatticeOp.dualOp` on `shear`. -/
@[simp]
theorem dualOp_shear (i j : Fin n) (hij : i ≠ j) (c : R) :
    (ElemLatticeOp.shear i j hij c).dualOp = ElemLatticeOp.shear j i hij.symm (-c) := by
  unfold dualOp; rfl

end VectorAction

section AdmissibilityDefs

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V] {n : ℕ} {R : Subring K}

/-- Admissibility of an elementary `R`-lattice operation `op` for a tuple `α : Fin n → V` and
seminorm `N`: `scale` and `swap` are always admissible, while `shear i j hij c` requires
`N ((c : K) • α j) ≤ N (α i)`. -/
def IsAdmissible (N : Seminorm K V) (op : ElemLatticeOp n R) (α : Fin n → V) : Prop :=
  match op with
  | .scale _ _ => True
  | .swap _ _ => True
  | .shear i j _ c => N ((c : K) • α j) ≤ N (α i)

/-- Every `scale` operation is admissible. -/
@[simp]
theorem isAdmissible_scale (N : Seminorm K V) (i : Fin n) (u : Rˣ) (α : Fin n → V) :
    (ElemLatticeOp.scale i u).IsAdmissible N α := by
  unfold IsAdmissible; trivial

/-- Every `swap` operation is admissible. -/
@[simp]
theorem isAdmissible_swap (N : Seminorm K V) (R : Subring K) (i j : Fin n) (α : Fin n → V) :
    (ElemLatticeOp.swap (R := R) i j).IsAdmissible N α := by
  unfold IsAdmissible; trivial

/-- Admissibility characterization for `shear`. -/
@[simp]
theorem isAdmissible_shear_iff (N : Seminorm K V) (i j : Fin n) (hij : i ≠ j)
    (c : R) (α : Fin n → V) :
    (ElemLatticeOp.shear i j hij c).IsAdmissible N α ↔ N ((c : K) • α j) ≤ N (α i) := by
  unfold IsAdmissible; rfl

/-- Stepwise admissibility of a list of elementary `R`-lattice operations starting from `α`. -/
def IsAdmissibleList (N : Seminorm K V) (ops : List (ElemLatticeOp n R))
    (α : Fin n → V) : Prop :=
  match ops with
  | [] => True
  | op :: rest => op.IsAdmissible N α ∧ IsAdmissibleList N rest (op.apply α)

/-- The empty list of elementary operations is always admissible. -/
@[simp]
theorem isAdmissibleList_nil (N : Seminorm K V) (α : Fin n → V) :
    IsAdmissibleList N ([] : List (ElemLatticeOp n R)) α := by
  trivial

/-- Cons characterization of `ElemLatticeOp.IsAdmissibleList`. -/
@[simp]
theorem isAdmissibleList_cons (N : Seminorm K V) (op : ElemLatticeOp n R)
    (rest : List (ElemLatticeOp n R)) (α : Fin n → V) :
    IsAdmissibleList N (op :: rest) α ↔
      op.IsAdmissible N α ∧ IsAdmissibleList N rest (op.apply α) := by
  conv_lhs => unfold IsAdmissibleList

/-- Concatenation characterization of `ElemLatticeOp.IsAdmissibleList`. -/
@[simp]
theorem isAdmissibleList_append (N : Seminorm K V)
    (ops₁ ops₂ : List (ElemLatticeOp n R)) (α : Fin n → V) :
    IsAdmissibleList N (ops₁ ++ ops₂) α ↔
      IsAdmissibleList N ops₁ α ∧ IsAdmissibleList N ops₂ (applyList ops₁ α) := by
  induction ops₁ generalizing α with
  | nil => simp
  | cons op rest ih => simp [ih, and_assoc]

end AdmissibilityDefs

section MatrixRepresentation

variable {K : Type*} [CommRing K] {n : ℕ} {R : Subring K}

/-- Elementary column-transformation matrix over `K` associated with `op : ElemLatticeOp n R`. -/
def matrix (op : ElemLatticeOp n R) : Matrix (Fin n) (Fin n) K :=
  match op with
  | .scale i u => Matrix.rowScale i ((u : R) : K)
  | .swap i j => Matrix.swap K i j
  | .shear i j _ c => Matrix.transvection j i (c : K)

/-- Matrix of `ElemLatticeOp.scale`. -/
@[simp]
theorem matrix_scale (i : Fin n) (u : Rˣ) :
    (ElemLatticeOp.scale i u).matrix = Matrix.rowScale i ((u : R) : K) := by
  unfold matrix; rfl

/-- Matrix of `ElemLatticeOp.swap`. -/
@[simp]
theorem matrix_swap (R : Subring K) (i j : Fin n) :
    (ElemLatticeOp.swap (R := R) i j).matrix = Matrix.swap K i j := by
  unfold matrix; rfl

/-- Matrix of `ElemLatticeOp.shear`. -/
@[simp]
theorem matrix_shear (i j : Fin n) (hij : i ≠ j) (c : R) :
    (ElemLatticeOp.shear i j hij c).matrix = Matrix.transvection j i (c : K) := by
  unfold matrix; rfl

/-- Every entry of `op.matrix` lies in the subring `R`. -/
theorem matrix_mem_subring (op : ElemLatticeOp n R) (a b : Fin n) :
    op.matrix a b ∈ R := by
  cases op with
  | scale i u =>
    by_cases hab : a = b
    · subst hab; by_cases hai : a = i
      · subst hai; simp [(u : R).2]
      · simp [hai, R.one_mem]
    · simp [hab, R.zero_mem]
  | swap i j =>
    simp only [matrix_swap, Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    split_ifs <;> first | exact R.one_mem | exact R.zero_mem
  | shear i j hij c =>
    simp only [matrix_shear, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    refine R.add_mem ?_ ?_ <;> split_ifs
    · exact R.one_mem
    · exact R.zero_mem
    · exact c.2
    · exact R.zero_mem

/-- Every entry of the matrix product of a list of elementary operations lies in `R`. -/
theorem prod_matrix_mem_subring (ops : List (ElemLatticeOp n R)) (a b : Fin n) :
    (ops.map matrix).prod a b ∈ R := by
  induction ops generalizing a b with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> first | exact R.one_mem | exact R.zero_mem
  | cons op rest ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact R.sum_mem fun t _ ↦ R.mul_mem (op.matrix_mem_subring a t) (ih t b)

/-- Right-multiplying by `op.matrix` applies `op` to column vectors. -/
theorem apply_eq_sum_matrix {V : Type*} [AddCommGroup V] [Module K V]
    (op : ElemLatticeOp n R) (α : Fin n → V) (k : Fin n) :
    op.apply α k = ∑ i : Fin n, op.matrix i k • α i := by
  cases op with
  | scale i u =>
    simp only [apply_scale_apply, matrix_scale, Matrix.rowScale]
    rw [Finset.sum_eq_single k]
    · by_cases hki : k = i <;> simp [hki]
    · intro b _ hbk; simp [Matrix.diagonal_apply_ne _ hbk]
    · intro h; exact absurd (Finset.mem_univ k) h
  | swap i j =>
    simp only [apply_swap_apply, matrix_swap, Matrix.swap, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    rw [Finset.sum_eq_single (Equiv.swap i j k)]
    · simp
    · intro b _ hbk
      have hne : Equiv.swap i j b ≠ k := fun h ↦ hbk (by rw [← h, Equiv.swap_apply_self])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | shear i j hij c =>
    simp only [apply_shear_apply, matrix_shear, Matrix.transvection, Matrix.add_apply, add_smul]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ t : Fin n, (1 : Matrix (Fin n) (Fin n) K) t k • α t) = α k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Matrix.one_apply_ne hbk]
      · intro h; exact absurd (Finset.mem_univ k) h
    have h2 : (∑ t : Fin n, Matrix.single j i (c : K) t k • α t) =
        if k = i then (c : K) • α j else 0 := by
      by_cases hki : k = i
      · subst hki
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [Matrix.single_apply_of_row_ne hbj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki)]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single_apply_of_col_ne _ _ (Ne.symm hki)]
    rw [h1, h2]; by_cases hki : k = i <;> simp [hki]

/-- Column-matrix action of `op.matrix`: `(B * op.matrix) r k = op.apply (fun j i ↦ B i j) k r`. -/
theorem mul_matrix_apply {m : Type*} (B : Matrix m (Fin n) K)
    (op : ElemLatticeOp n R) (r : m) (k : Fin n) :
    (B * op.matrix) r k = op.apply (fun j i ↦ B i j) k r := by
  rw [Matrix.mul_apply, op.apply_eq_sum_matrix, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Sequential action of `ops` expressed via the product of elementary matrices. -/
theorem applyList_eq_sum_prod_matrix {V : Type*} [AddCommGroup V] [Module K V]
    (ops : List (ElemLatticeOp n R)) (α : Fin n → V) (k : Fin n) :
    applyList ops α k = ∑ i : Fin n, (ops.map matrix).prod i k • α i := by
  induction ops generalizing α k with
  | nil =>
    simp only [applyList_nil, List.map_nil, List.prod_nil]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Matrix.one_apply_ne hbk]
    · intro h; exact absurd (Finset.mem_univ k) h
  | cons op rest ih =>
    rw [applyList_cons, ih (op.apply α) k]
    simp_rw [op.apply_eq_sum_matrix α, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm]

/-- Column-matrix action of a list of elementary operations:
`(B * (ops.map ElemLatticeOp.matrix).prod) r k = ElemLatticeOp.applyList ops (fun j i ↦ B i j) k r`.
-/
theorem mul_prod_matrix_apply {m : Type*} (B : Matrix m (Fin n) K)
    (ops : List (ElemLatticeOp n R)) (r : m) (k : Fin n) :
    (B * (ops.map matrix).prod) r k = applyList ops (fun j i ↦ B i j) k r := by
  rw [Matrix.mul_apply, applyList_eq_sum_prod_matrix, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Right inverse identity `op.matrix * op.invOp.matrix = 1`. -/
@[simp]
theorem matrix_mul_invOp (op : ElemLatticeOp n R) :
    op.matrix * op.invOp.matrix = 1 := by
  cases op with
  | scale i u =>
    simp only [invOp_scale, matrix_scale, Matrix.rowScale_mul_rowScale]
    have hu : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by exact_mod_cast Units.mul_inv u
    rw [hu, Matrix.rowScale_one]
  | swap i j => simpa [invOp_swap, matrix_swap] using Matrix.swap_mul_self (R := K) i j
  | shear i j hij c =>
    simp only [invOp_shear, matrix_shear, Matrix.transvection_mul_transvection_same j i hij.symm]
    have hc : (c : K) + ((-c : R) : K) = 0 := by simp
    rw [hc, Matrix.transvection_zero]

/-- Left inverse identity `op.invOp.matrix * op.matrix = 1`. -/
@[simp]
theorem invOp_mul_matrix (op : ElemLatticeOp n R) :
    op.invOp.matrix * op.matrix = 1 := by
  cases op with
  | scale i u =>
    simp only [invOp_scale, matrix_scale, Matrix.rowScale_mul_rowScale]
    have hu : (((u⁻¹ : Rˣ) : R) : K) * ((u : R) : K) = 1 := by exact_mod_cast Units.inv_mul u
    rw [hu, Matrix.rowScale_one]
  | swap i j => simpa [invOp_swap, matrix_swap] using Matrix.swap_mul_self (R := K) i j
  | shear i j hij c =>
    simp only [invOp_shear, matrix_shear, Matrix.transvection_mul_transvection_same j i hij.symm]
    have hc : ((-c : R) : K) + (c : K) = 0 := by simp
    rw [hc, Matrix.transvection_zero]

/-- Every elementary operation matrix is a unit in `Matrix (Fin n) (Fin n) K`. -/
theorem isUnit_matrix (op : ElemLatticeOp n R) : IsUnit op.matrix :=
  ⟨⟨op.matrix, op.invOp.matrix, op.matrix_mul_invOp, op.invOp_mul_matrix⟩, rfl⟩

/-- Any product of elementary operation matrices is a unit. -/
theorem isUnit_prod_matrix (ops : List (ElemLatticeOp n R)) :
    IsUnit (ops.map matrix).prod := by
  induction ops with
  | nil => simp
  | cons op rest ih => simpa using op.isUnit_matrix.mul ih

/-- Explicit matrix inverse `(op.matrix)⁻¹ = op.invOp.matrix`. -/
@[simp]
theorem inv_matrix (op : ElemLatticeOp n R) : op.matrix⁻¹ = op.invOp.matrix :=
  Matrix.inv_eq_right_inv op.matrix_mul_invOp

/-- Matrix of `op.dualOp` equals `(op.invOp.matrix)ᵀ`. -/
theorem dualOp_matrix (op : ElemLatticeOp n R) :
    op.dualOp.matrix = op.invOp.matrixᵀ := by
  cases op with
  | scale i u => simp [dualOp_scale, invOp_scale, matrix_scale, Matrix.rowScale]
  | swap i j => simp [dualOp_swap, invOp_swap, matrix_swap]
  | shear i j hij c => simp [dualOp_shear, invOp_shear, matrix_shear, Matrix.transvection]

/-- Inverse-transpose of a single elementary operation matrix: `(op.matrix⁻¹)ᵀ = op.dualOp.matrix`.
-/
theorem inv_transpose_matrix (op : ElemLatticeOp n R) :
    (op.matrix⁻¹)ᵀ = op.dualOp.matrix := by
  rw [op.inv_matrix, op.dualOp_matrix]

/-- Inverse-transpose of a product of elementary operation matrices preserves list order:
`((ops.map matrix).prod⁻¹)ᵀ = (ops.map (fun op ↦ op.dualOp.matrix)).prod`. -/
@[simp]
theorem inv_transpose_prod_matrix (ops : List (ElemLatticeOp n R)) :
    ((ops.map matrix).prod⁻¹)ᵀ = (ops.map (fun op ↦ op.dualOp.matrix)).prod := by
  induction ops with
  | nil => simp
  | cons op rest ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_inv_rev, Matrix.transpose_mul,
      op.inv_transpose_matrix, ih]

end MatrixRepresentation

end ElemLatticeOp

end ElementaryOperations

section Preservation

private lemma shear_linear_sum_eq {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    {n : ℕ} {R : Subring K} (i j : Fin n) (hij : i ≠ j) (c : R) (α : Fin n → V) (x : Fin n → K) :
    (∑ t : Fin n, x t • (ElemLatticeOp.shear i j hij c).apply α t) =
      ∑ t : Fin n, (if t = j then x j + x i * (c : K) else x t) • α t := by
  classical
  let x' : Fin n → K := fun t ↦ if t = j then x j + x i * (c : K) else x t
  have h1 : (∑ t : Fin n, x t • (ElemLatticeOp.shear i j hij c).apply α t) =
      (∑ t : Fin n, x t • α t) + (x i * (c : K)) • α j := by
    have hterm : ∀ t : Fin n, x t • (ElemLatticeOp.shear i j hij c).apply α t =
        x t • α t + (if t = i then (x i * (c : K)) • α j else 0) := fun t ↦ by
      by_cases hti : t = i
      · subst hti; simp [smul_add, smul_smul]
      · simp [hti]
    simp_rw [hterm, Finset.sum_add_distrib]; simp
  have h2 : (∑ t : Fin n, x' t • α t) =
      (∑ t : Fin n, x t • α t) + (x i * (c : K)) • α j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun t ↦ x t • α t) (Finset.mem_univ j)]
    have hrest : (∑ t ∈ Finset.univ.erase j, x' t • α t) =
        ∑ t ∈ Finset.univ.erase j, x t • α t :=
      Finset.sum_congr rfl fun t ht ↦ by simp [x', Finset.ne_of_mem_erase ht]
    rw [hrest]; simp only [x', ↓reduceIte, add_smul]; abel
  exact h1.trans h2.symm

section AlgebraicPreservation

variable {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {n : ℕ} {R : Subring K}

private lemma span_apply_le (op : ElemLatticeOp n R) (α : Fin n → V) :
    Submodule.span R (Set.range (op.apply α)) ≤ Submodule.span R (Set.range α) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  cases op with
  | scale i u =>
    by_cases hki : k = i
    · subst hki; simp only [ElemLatticeOp.apply_scale_apply, ↓reduceIte]
      exact Submodule.smul_mem (Submodule.span R (Set.range α)) (u : R)
        (Submodule.subset_span ⟨k, rfl⟩)
    · simp only [ElemLatticeOp.apply_scale_apply, hki, ↓reduceIte]
      exact Submodule.subset_span ⟨k, rfl⟩
  | swap i j => exact Submodule.subset_span ⟨Equiv.swap i j k, rfl⟩
  | shear i j hij c =>
    by_cases hki : k = i
    · subst hki; simp only [ElemLatticeOp.apply_shear_apply, ↓reduceIte]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨k, rfl⟩)
        (Submodule.smul_mem (Submodule.span R (Set.range α)) c (Submodule.subset_span ⟨j, rfl⟩))
    · simp only [ElemLatticeOp.apply_shear_apply, hki, ↓reduceIte]
      exact Submodule.subset_span ⟨k, rfl⟩

/-- Every elementary `R`-lattice operation preserves the `R`-span of a vector family. -/
theorem ElemLatticeOp.span_apply_eq (op : ElemLatticeOp n R) (α : Fin n → V) :
    Submodule.span R (Set.range (op.apply α)) = Submodule.span R (Set.range α) :=
  le_antisymm (span_apply_le op α)
    (by simpa [ElemLatticeOp.apply_invOp_apply] using span_apply_le op.invOp (op.apply α))

/-- A list of elementary `R`-lattice operations preserves the `R`-span of a vector family. -/
theorem ElemLatticeOp.span_applyList_eq (ops : List (ElemLatticeOp n R)) (α : Fin n → V) :
    Submodule.span R (Set.range (ElemLatticeOp.applyList ops α)) =
      Submodule.span R (Set.range α) := by
  induction ops generalizing α with
  | nil => rfl
  | cons op rest ih => rw [ElemLatticeOp.applyList_cons, ih (op.apply α), op.span_apply_eq α]

/-- Every elementary `R`-lattice operation preserves `K`-linear independence. -/
theorem ElemLatticeOp.linearIndependent_apply (op : ElemLatticeOp n R) {α : Fin n → V}
    (hα : LinearIndependent K α) : LinearIndependent K (op.apply α) := by
  classical
  cases op with
  | scale i u =>
    refine Fintype.linearIndependent_iff.mpr fun x hx k ↦ ?_
    let x' : Fin n → K := fun t ↦ if t = i then x i * ((u : R) : K) else x t
    have hx' : (∑ t : Fin n, x' t • α t) = 0 := by
      rw [← hx]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hti : t = i
      · subst hti; simp [x', smul_smul]
      · simp [x', hti]
    have hcoeff := Fintype.linearIndependent_iff.mp hα x' hx' k
    by_cases hki : k = i
    · subst hki; simp only [x', ↓reduceIte] at hcoeff
      have hu : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by exact_mod_cast Units.mul_inv u
      simpa [mul_assoc, hu] using congrArg (· * (((u⁻¹ : Rˣ) : R) : K)) hcoeff
    · simpa [x', hki] using hcoeff
  | swap i j =>
    refine Fintype.linearIndependent_iff.mpr fun x hx k ↦ ?_
    have hsum : (∑ t : Fin n, x (Equiv.swap i j t) • α t) = 0 := by
      rw [← Equiv.sum_comp (Equiv.swap i j) (fun t ↦ x (Equiv.swap i j t) • α t)]
      simpa [ElemLatticeOp.apply_swap_apply] using hx
    simpa using Fintype.linearIndependent_iff.mp hα (fun t ↦ x (Equiv.swap i j t)) hsum
      (Equiv.swap i j k)
  | shear i j hij c =>
    refine Fintype.linearIndependent_iff.mpr fun x hx k ↦ ?_
    let x' : Fin n → K := fun t ↦ if t = j then x j + x i * (c : K) else x t
    have hx' : (∑ t : Fin n, x' t • α t) = 0 := by
      rw [← shear_linear_sum_eq i j hij c α x, hx]
    have hcoeff := Fintype.linearIndependent_iff.mp hα x' hx'
    have hxi : x i = 0 := by simpa [x', hij] using hcoeff i
    by_cases hkj : k = j
    · subst hkj; simpa [x', hxi] using hcoeff k
    · simpa [x', hkj] using hcoeff k

/-- A list of elementary `R`-lattice operations preserves `K`-linear independence. -/
theorem ElemLatticeOp.linearIndependent_applyList (ops : List (ElemLatticeOp n R))
    {α : Fin n → V} (hα : LinearIndependent K α) :
    LinearIndependent K (ElemLatticeOp.applyList ops α) := by
  induction ops generalizing α with
  | nil => exact hα
  | cons op rest ih =>
    rw [ElemLatticeOp.applyList_cons]
    exact ih (op.linearIndependent_apply hα)

end AlgebraicPreservation

section UltrametricPreservation

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V] {n : ℕ} {R : Subring K}

/-- Unit scaling preserves every vector norm when `R` is the unit ball `{x : K | ‖x‖ ≤ 1}`. -/
theorem ElemLatticeOp.norm_apply_scale (N : Seminorm K V)
    (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1) (i : Fin n) (u : Rˣ) (α : Fin n → V) (k : Fin n) :
    N ((ElemLatticeOp.scale i u).apply α k) = N (α k) := by
  by_cases hki : k = i
  · subst hki
    have hu1 : ‖((u : R) : K)‖ ≤ 1 := (hR _).mp (u : R).2
    have hu2 : ‖(((u⁻¹ : Rˣ) : R) : K)‖ ≤ 1 := (hR _).mp (u⁻¹ : Rˣ).1.2
    have hmul : ‖((u : R) : K)‖ * ‖(((u⁻¹ : Rˣ) : R) : K)‖ = 1 := by
      have hprod : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by exact_mod_cast Units.mul_inv u
      rw [← norm_mul, hprod, norm_one]
    have hnorm : ‖((u : R) : K)‖ = 1 := by
      nlinarith [norm_nonneg ((u : R) : K), norm_nonneg (((u⁻¹ : Rˣ) : R) : K)]
    simp [ElemLatticeOp.apply_scale_apply, map_smul_eq_mul, hnorm]
  · simp [hki]

/-- Swapping permutes vector norms by `Equiv.swap i j`. -/
theorem ElemLatticeOp.norm_apply_swap (N : Seminorm K V) (R : Subring K) (i j : Fin n)
    (α : Fin n → V) (k : Fin n) :
    N ((ElemLatticeOp.swap (R := R) i j).apply α k) = N (α (Equiv.swap i j k)) := by
  simp

/-- An admissible shear on an `N`-orthogonal family preserves every vector norm. -/
theorem ElemLatticeOp.norm_apply_shear {N : Seminorm K V} {α : Fin n → V}
    (hα : N.IsUltrametricOrthogonal α) {i j : Fin n} (hij : i ≠ j) {c : R}
    (hc : (ElemLatticeOp.shear i j hij c).IsAdmissible N α) (k : Fin n) :
    N ((ElemLatticeOp.shear i j hij c).apply α k) = N (α k) := by
  classical
  by_cases hki : k = i
  · subst hki
    let s : Finset (Fin n) := {k, j}
    let f : Fin n → K := fun t ↦ if t = k then 1 else if t = j then (c : K) else 0
    have hsum : (∑ t ∈ s, f t • α t) = α k + (c : K) • α j := by
      rw [Finset.sum_pair hij]; simp [f, hij.symm]
    have horth := hα s f
    rw [hsum] at horth
    have hsup : (s.sup (α := ℝ≥0) fun t ↦ (N (f t • α t)).toNNReal) = (N (α k)).toNNReal := by
      refine le_antisymm (Finset.sup_le fun t ht ↦ ?_) ?_
      · rcases Finset.mem_insert.mp ht with rfl | htj
        · simp [f]
        · have htk : t = j := Finset.mem_singleton.mp htj
          subst htk; simp only [f, hij.symm, ↓reduceIte]
          exact Real.toNNReal_le_toNNReal (by simpa using hc)
      · refine le_trans (le_of_eq (by simp [f]))
          (Finset.le_sup (f := fun t ↦ (N (f t • α t)).toNNReal) (Finset.mem_insert_self k {j}))
    simp only [ElemLatticeOp.apply_shear_apply, ↓reduceIte]
    rw [horth, hsup, Real.coe_toNNReal _ (apply_nonneg _ _)]
  · simp [hki]

/-- The inverse of an admissible elementary `R`-lattice operation on an `N`-orthogonal family is
admissible for the transformed family. -/
theorem ElemLatticeOp.IsAdmissible.invOp {N : Seminorm K V} {op : ElemLatticeOp n R}
    {α : Fin n → V} (hα : N.IsUltrametricOrthogonal α) (hop : op.IsAdmissible N α) :
    op.invOp.IsAdmissible N (op.apply α) := by
  cases op with
  | scale i u => simp
  | swap i j => simp
  | shear i j hij c =>
    have hnorm := ElemLatticeOp.norm_apply_shear hα hij hop i
    simp only [ElemLatticeOp.apply_shear_apply, ↓reduceIte] at hnorm
    rw [ElemLatticeOp.invOp_shear, ElemLatticeOp.isAdmissible_shear_iff]
    simp only [ElemLatticeOp.apply_shear_apply, hij.symm, ↓reduceIte]
    rw [hnorm]
    have hneg : ((-c : R) : K) = -(c : K) := rfl
    rw [hneg, neg_smul, map_neg_eq_map]
    simpa using hop

/-- Dual admissibility: if `b` and `d` satisfy paired norm duality `N (b k) * N' (d k) = 1`
for all `k` and `op` is `N`-admissible for `b`, then `op.dualOp` is `N'`-admissible for `d`. -/
theorem ElemLatticeOp.IsAdmissible.dualOp {W : Type*} [AddCommGroup W] [Module K W]
    {N : Seminorm K V} {N' : Seminorm K W} {op : ElemLatticeOp n R} {b : Fin n → V}
    {d : Fin n → W} (hop : op.IsAdmissible N b) (hpair : ∀ k : Fin n, N (b k) * N' (d k) = 1) :
    op.dualOp.IsAdmissible N' d := by
  cases op with
  | scale i u => simp
  | swap i j => simp
  | shear i j hij c =>
    rw [ElemLatticeOp.dualOp_shear, ElemLatticeOp.isAdmissible_shear_iff]
    have hneg : ((-c : R) : K) = -(c : K) := rfl
    rw [hneg, neg_smul, map_neg_eq_map, map_smul_eq_mul]
    have hadm : ‖(c : K)‖ * N (b j) ≤ N (b i) := by simpa [map_smul_eq_mul] using hop
    have hi_pos : 0 < N (b i) :=
      lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm fun h ↦ by have := hpair i; simp [h] at this)
    have hmul : ‖(c : K)‖ * N' (d i) * N (b i) ≤ N' (d j) * N (b i) := by
      calc
        ‖(c : K)‖ * N' (d i) * N (b i) = ‖(c : K)‖ * (N (b i) * N' (d i)) := by ring
        _ = ‖(c : K)‖ * (N (b j) * N' (d j)) := by rw [hpair i, hpair j]
        _ = (‖(c : K)‖ * N (b j)) * N' (d j) := by ring
        _ ≤ N (b i) * N' (d j) := mul_le_mul_of_nonneg_right hadm (apply_nonneg _ _)
        _ = N' (d j) * N (b i) := mul_comm _ _
    exact le_of_mul_le_mul_right hmul hi_pos

/-- Preservation of `N`-orthogonality: any admissible elementary `R`-lattice operation preserves
`N`-orthogonality under an ultrametric seminorm `N`. -/
theorem IsUltrametricOrthogonal.elemLatticeOp_apply {N : Seminorm K V}
    (hN_ultra : IsNonarchimedean N) {op : ElemLatticeOp n R} {α : Fin n → V}
    (hα : N.IsUltrametricOrthogonal α) (hop : op.IsAdmissible N α) :
    N.IsUltrametricOrthogonal (op.apply α) := by
  classical
  cases op with
  | scale i u =>
    have h := hα.smul (fun k ↦ if k = i then ((u : R) : K) else 1)
    have heq : (fun k ↦ (if k = i then ((u : R) : K) else 1) • α k) =
        (ElemLatticeOp.scale i u).apply α := by
      ext k; by_cases hki : k = i <;> simp [hki]
    rwa [heq] at h
  | swap i j => exact hα.comp_equiv (Equiv.swap i j)
  | shear i j hij c =>
    have hnorm : ∀ k, N ((ElemLatticeOp.shear i j hij c).apply α k) = N (α k) :=
      fun k ↦ ElemLatticeOp.norm_apply_shear hα hij hop k
    rw [isUltrametricOrthogonal_iff_univ]
    intro x
    let x' : Fin n → K := fun k ↦ if k = j then x j + x i * (c : K) else x k
    have hsum : (∑ k : Fin n, x k • (ElemLatticeOp.shear i j hij c).apply α k) =
        ∑ k : Fin n, x' k • α k :=
      shear_linear_sum_eq i j hij c α x
    have hadm : N ((c : K) • α j) ≤ N (α i) := by simpa using hop
    have hle_j : N (x' j • α j) ≤ max (N (x j • α j)) (N (x i • α i)) := by
      have hvec : x' j • α j = x j • α j + x i • ((c : K) • α j) := by
        simp [x', add_smul, smul_smul]
      rw [hvec]
      refine (hN_ultra _ _).trans (max_le_max (le_refl _) ?_)
      rw [map_smul_eq_mul, map_smul_eq_mul (f := N) (x i) (α i)]
      exact mul_le_mul_of_nonneg_left hadm (norm_nonneg (x i))
    have hge_j : N (x j • α j) ≤ max (N (x' j • α j)) (N (x' i • α i)) := by
      have hxi : x' i = x i := by simp [x', hij]
      have hvec : x j • α j = x' j • α j + (-(x' i)) • ((c : K) • α j) := by
        simp [x', hxi, add_smul, smul_smul]
      rw [hvec]
      refine (hN_ultra _ _).trans (max_le_max (le_refl _) ?_)
      rw [map_smul_eq_mul, norm_neg, map_smul_eq_mul (f := N) (x' i) (α i)]
      exact mul_le_mul_of_nonneg_left hadm (norm_nonneg (x' i))
    have hterm_eq : ∀ k, N (x k • (ElemLatticeOp.shear i j hij c).apply α k) = N (x k • α k) :=
      fun k ↦ by rw [map_smul_eq_mul, map_smul_eq_mul, hnorm k]
    have hsup : (Finset.univ.sup (α := ℝ≥0) fun k ↦ (N (x' k • α k)).toNNReal) =
        Finset.univ.sup (α := ℝ≥0) fun k ↦
          (N (x k • (ElemLatticeOp.shear i j hij c).apply α k)).toNNReal := by
      simp_rw [hterm_eq]
      refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (Finset.sup_le fun k _ ↦ ?_)
      · by_cases hkj : k = j
        · subst hkj
          rcases le_max_iff.mp hle_j with h | h
          · exact (Real.toNNReal_le_toNNReal h).trans
              (Finset.le_sup (f := fun t ↦ (N (x t • α t)).toNNReal) (Finset.mem_univ k))
          · exact (Real.toNNReal_le_toNNReal h).trans
              (Finset.le_sup (f := fun t ↦ (N (x t • α t)).toNNReal) (Finset.mem_univ i))
        · simp only [x', hkj, ↓reduceIte]
          exact Finset.le_sup (f := fun t ↦ (N (x t • α t)).toNNReal) (Finset.mem_univ k)
      · by_cases hkj : k = j
        · subst hkj
          rcases le_max_iff.mp hge_j with h | h
          · exact (Real.toNNReal_le_toNNReal h).trans
              (Finset.le_sup (f := fun t ↦ (N (x' t • α t)).toNNReal) (Finset.mem_univ k))
          · exact (Real.toNNReal_le_toNNReal h).trans
              (Finset.le_sup (f := fun t ↦ (N (x' t • α t)).toNNReal) (Finset.mem_univ i))
        · refine le_trans (le_of_eq (by simp [x', hkj]))
            (Finset.le_sup (f := fun t ↦ (N (x' t • α t)).toNNReal) (Finset.mem_univ k))
    rw [hsum, (isUltrametricOrthogonal_iff_univ N α).mp hα x', hsup]

/-- Bundled preservation of `N`-orthogonality, `R`-span, `K`-linear independence, and vector
norms up to permutation under a single admissible elementary `R`-lattice operation. -/
theorem IsUltrametricOrthogonal.elemLatticeOp {N : Seminorm K V}
    (hN_ultra : IsNonarchimedean N) (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    {op : ElemLatticeOp n R} {α : Fin n → V}
    (hα : N.IsUltrametricOrthogonal α) (hop : op.IsAdmissible N α) :
    N.IsUltrametricOrthogonal (op.apply α) ∧
      Submodule.span R (Set.range (op.apply α)) = Submodule.span R (Set.range α) ∧
      (LinearIndependent K α → LinearIndependent K (op.apply α)) ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n, N (op.apply α k) = N (α (σ k)) := by
  refine ⟨hα.elemLatticeOp_apply hN_ultra hop, op.span_apply_eq α,
    fun hli ↦ op.linearIndependent_apply hli, ?_⟩
  cases op with
  | scale i u => exact ⟨1, fun k ↦ ElemLatticeOp.norm_apply_scale N hR i u α k⟩
  | swap i j => exact ⟨Equiv.swap i j, fun k ↦ ElemLatticeOp.norm_apply_swap N R i j α k⟩
  | shear i j hij c => exact ⟨1, fun k ↦ ElemLatticeOp.norm_apply_shear hα hij hop k⟩

/-- List preservation of `N`-orthogonality under a finite admissible sequence of operations. -/
theorem IsUltrametricOrthogonal.applyList_orth {N : Seminorm K V}
    (hN_ultra : IsNonarchimedean N) {ops : List (ElemLatticeOp n R)} {α : Fin n → V}
    (hα : N.IsUltrametricOrthogonal α) (hops : ElemLatticeOp.IsAdmissibleList N ops α) :
    N.IsUltrametricOrthogonal (ElemLatticeOp.applyList ops α) := by
  induction ops generalizing α with
  | nil => exact hα
  | cons op rest ih =>
    rw [ElemLatticeOp.applyList_cons]
    rw [ElemLatticeOp.isAdmissibleList_cons] at hops
    exact ih (hα.elemLatticeOp_apply hN_ultra hops.1) hops.2

/-- Bundled preservation of `N`-orthogonality, `R`-span, `K`-linear independence, and vector
norms up to permutation under a finite admissible list of elementary `R`-lattice operations. -/
theorem IsUltrametricOrthogonal.applyList {N : Seminorm K V}
    (hN_ultra : IsNonarchimedean N) (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    {ops : List (ElemLatticeOp n R)} {α : Fin n → V}
    (hα : N.IsUltrametricOrthogonal α) (hops : ElemLatticeOp.IsAdmissibleList N ops α) :
    N.IsUltrametricOrthogonal (ElemLatticeOp.applyList ops α) ∧
      Submodule.span R (Set.range (ElemLatticeOp.applyList ops α)) =
        Submodule.span R (Set.range α) ∧
      (LinearIndependent K α → LinearIndependent K (ElemLatticeOp.applyList ops α)) ∧
      ∃ σ : Equiv.Perm (Fin n),
        ∀ k : Fin n, N (ElemLatticeOp.applyList ops α k) = N (α (σ k)) := by
  refine ⟨hα.applyList_orth hN_ultra hops, ElemLatticeOp.span_applyList_eq ops α,
    fun hli ↦ ElemLatticeOp.linearIndependent_applyList ops hli, ?_⟩
  induction ops generalizing α with
  | nil => exact ⟨1, fun _ ↦ rfl⟩
  | cons op rest ih =>
    rw [ElemLatticeOp.isAdmissibleList_cons] at hops
    have hstep := hα.elemLatticeOp hN_ultra hR hops.1
    obtain ⟨σ₁, hσ₁⟩ := hstep.2.2.2
    obtain ⟨σ₂, hσ₂⟩ := ih hstep.1 hops.2
    refine ⟨σ₁ * σ₂, fun k ↦ ?_⟩
    rw [ElemLatticeOp.applyList_cons, hσ₂ k, hσ₁ (σ₂ k), Equiv.Perm.mul_apply]

/-- Reversing and inverting an admissible list starting from an `N`-orthogonal family yields an
admissible list starting from the transformed family. -/
theorem ElemLatticeOp.isAdmissibleList_invList {N : Seminorm K V}
    (hN_ultra : IsNonarchimedean N) {ops : List (ElemLatticeOp n R)} {α : Fin n → V}
    (hα : N.IsUltrametricOrthogonal α) (hops : ElemLatticeOp.IsAdmissibleList N ops α) :
    ElemLatticeOp.IsAdmissibleList N (ElemLatticeOp.invList ops)
      (ElemLatticeOp.applyList ops α) := by
  induction ops generalizing α with
  | nil => simp [ElemLatticeOp.invList_def]
  | cons op rest ih =>
    rw [ElemLatticeOp.isAdmissibleList_cons] at hops
    rw [ElemLatticeOp.invList_def, List.map_cons, List.reverse_cons,
      ElemLatticeOp.isAdmissibleList_append, ← ElemLatticeOp.invList_def,
      ElemLatticeOp.applyList_cons]
    refine ⟨ih (hα.elemLatticeOp_apply hN_ultra hops.1) hops.2, ?_⟩
    rw [ElemLatticeOp.applyList_invList, ElemLatticeOp.isAdmissibleList_cons]
    exact ⟨hops.1.invOp hα, trivial⟩

/-- Dual list admissibility: if `b` and `d` are respectively `N`- and `N'`-orthogonal and
satisfy `N (b k) * N' (d k) = 1` for all `k`, then an `N`-admissible list `ops` on `b` maps via
`ElemLatticeOp.dualOp` to an `N'`-admissible list on `d`. -/
theorem ElemLatticeOp.isAdmissibleList_dualOp {W : Type*} [AddCommGroup W] [Module K W]
    {N : Seminorm K V} {N' : Seminorm K W} (hN_ultra : IsNonarchimedean N)
    (hN'_ultra : IsNonarchimedean N') (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    {ops : List (ElemLatticeOp n R)} {b : Fin n → V} {d : Fin n → W}
    (hb : N.IsUltrametricOrthogonal b) (hd : N'.IsUltrametricOrthogonal d)
    (hpair : ∀ k : Fin n, N (b k) * N' (d k) = 1)
    (hops : ElemLatticeOp.IsAdmissibleList N ops b) :
    ElemLatticeOp.IsAdmissibleList N' (ops.map ElemLatticeOp.dualOp) d := by
  induction ops generalizing b d with
  | nil => simp
  | cons op rest ih =>
    rw [ElemLatticeOp.isAdmissibleList_cons] at hops
    have hop_dual : op.dualOp.IsAdmissible N' d := hops.1.dualOp hpair
    have hb_next := hb.elemLatticeOp_apply hN_ultra hops.1
    have hd_next := hd.elemLatticeOp_apply hN'_ultra hop_dual
    have hpair_next : ∀ k : Fin n, N (op.apply b k) * N' (op.dualOp.apply d k) = 1 := by
      intro k
      cases op with
      | scale i u =>
        rw [ElemLatticeOp.dualOp_scale, ElemLatticeOp.norm_apply_scale N hR,
          ElemLatticeOp.norm_apply_scale N' hR]
        exact hpair k
      | swap i j =>
        rw [ElemLatticeOp.dualOp_swap, ElemLatticeOp.norm_apply_swap, ElemLatticeOp.norm_apply_swap]
        exact hpair (Equiv.swap i j k)
      | shear i j hij c =>
        rw [ElemLatticeOp.norm_apply_shear hb hij hops.1,
          ElemLatticeOp.dualOp_shear, ElemLatticeOp.norm_apply_shear hd hij.symm
            (by simpa [ElemLatticeOp.dualOp_shear] using hop_dual)]
        exact hpair k
    simp only [List.map_cons, ElemLatticeOp.isAdmissibleList_cons]
    exact ⟨hop_dual, ih hb_next hd_next hpair_next hops.2⟩

end UltrametricPreservation

end Preservation

section BasisChange

private lemma norm_le_of_antitone_span_le {K V : Type*} [NormedField K]
    [AddCommGroup V] [Module K V] {m : ℕ} {N : Seminorm K V} (hN_ultra : IsNonarchimedean N)
    {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    {α β : Fin m → V} (hβ_orth : N.IsUltrametricOrthogonal β)
    (hα_anti : Antitone (N ∘ α)) (hβ_anti : Antitone (N ∘ β))
    (hspan : Submodule.span R (Set.range β) ≤ Submodule.span R (Set.range α))
    (k : Fin m) : N (β k) ≤ N (α k) := by
  classical
  have hex : ∀ j : Fin m, ∃ r : Fin m → R, ∑ i : Fin m, (r i : K) • α i = β j := fun j ↦ by
    have hmem : β j ∈ Submodule.span R (Set.range α) := hspan (Submodule.subset_span ⟨j, rfl⟩)
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    exact hmem
  choose T_R hT_R using hex
  have hk_le : k.1 + 1 ≤ m := Nat.succ_le_of_lt k.2
  let L : (Fin (k.1 + 1) → K) →ₗ[K] (Fin k.1 → K) :=
    { toFun := fun d i ↦
        ∑ j : Fin (k.1 + 1), d j * (T_R (Fin.castLE hk_le j) ⟨i.1, Nat.lt_trans i.2 k.2⟩ : K)
      map_add' := fun _ _ ↦ by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c d ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hfin : Module.finrank K (Fin k.1 → K) < Module.finrank K (Fin (k.1 + 1) → K) := by simp
  obtain ⟨d, hd_mem, hd_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfin)
  have hd_eq : L d = 0 := LinearMap.mem_ker.mp hd_mem
  obtain ⟨j₀, _, hj₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (k.1 + 1))) (fun j ↦ ‖d j‖)
      Finset.univ_nonempty
  have hd_j₀_ne : d j₀ ≠ 0 := fun h0 ↦ hd_ne <| by
    ext j
    have hle := hj₀_max j (Finset.mem_univ j)
    rw [h0, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  let d' : Fin (k.1 + 1) → K := fun j ↦ d j / d j₀
  have hd'_j₀ : d' j₀ = 1 := div_self hd_j₀_ne
  have hd'_mem : ∀ j : Fin (k.1 + 1), d' j ∈ R := fun j ↦ by
    rw [hR, norm_div]
    exact (div_le_one (norm_pos_iff.mpr hd_j₀_ne)).mpr (hj₀_max j (Finset.mem_univ j))
  have hLd' : L d' = 0 := by
    have hd'_eq : d' = (d j₀)⁻¹ • d := by ext j; simp [d', div_eq_inv_mul]
    rw [hd'_eq, map_smul, hd_eq, smul_zero]
  let v : V := ∑ j : Fin (k.1 + 1), d' j • β (Fin.castLE hk_le j)
  let c : Fin m → K := fun t ↦ if ht : (t : ℕ) ≤ k.1 then d' ⟨t.1, Nat.lt_succ_of_le ht⟩ else 0
  have hv_β : v = ∑ t : Fin m, c t • β t := by
    have hsplit : (∑ t : Fin m, c t • β t) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ (t : ℕ) ≤ k.1), c t • β t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [c]
      split_ifs with ht <;> simp
    rw [hsplit]
    refine Finset.sum_bij (fun j _ ↦ Fin.castLE hk_le j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun t ht ↦ ⟨⟨t.1, Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ ?_)
    have hj_le : (Fin.castLE hk_le j : ℕ) ≤ k.1 := Nat.le_of_lt_succ j.2
    dsimp only [c]; split_ifs; rfl
  have hlow : N (β k) ≤ N v := by
    have hbound := hβ_orth.norm_smul_le_univ c (Fin.castLE hk_le j₀)
    rw [← hv_β] at hbound
    have hj₀_le : (Fin.castLE hk_le j₀ : ℕ) ≤ k.1 := Nat.le_of_lt_succ j₀.2
    have hc_j₀ : c (Fin.castLE hk_le j₀) = 1 := by
      dsimp only [c]; split_ifs; exact hd'_j₀
    rw [hc_j₀, one_smul] at hbound
    exact (hβ_anti (Fin.le_def.mpr hj₀_le)).trans hbound
  let a : Fin m → K := fun i ↦ ∑ j : Fin (k.1 + 1), d' j * (T_R (Fin.castLE hk_le j) i : K)
  have hv_α : v = ∑ i : Fin m, a i • α i := by
    calc
      v = ∑ j : Fin (k.1 + 1), d' j • ∑ i : Fin m, (T_R (Fin.castLE hk_le j) i : K) • α i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hT_R (Fin.castLE hk_le j)]
      _ = ∑ i : Fin m, a i • α i := by
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_smul]
  have ha_zero : ∀ i : Fin m, (i : ℕ) < k.1 → a i = 0 := fun i hi ↦ by
    simpa [L, a] using congrFun hLd' ⟨i.1, hi⟩
  have ha_mem : ∀ i : Fin m, a i ∈ R := fun i ↦
    R.sum_mem fun j _ ↦ R.mul_mem (hd'_mem j) (T_R (Fin.castLE hk_le j) i).2
  have hhigh : N v ≤ N (α k) := by
    rw [hv_α]
    refine (isNonarchimedean_sum_le hN_ultra Finset.univ (fun i ↦ a i • α i)).trans ?_
    rw [← Real.coe_toNNReal (N (α k)) (apply_nonneg _ _), NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    refine Real.toNNReal_le_toNNReal ?_
    by_cases hik : (i : ℕ) < k.1
    · rw [ha_zero i hik, zero_smul, map_zero]; exact apply_nonneg _ _
    · have hnorm_a : ‖a i‖ ≤ 1 := (hR _).mp (ha_mem i)
      rw [map_smul_eq_mul]
      calc
        ‖a i‖ * N (α i) ≤ 1 * N (α i) := mul_le_mul_of_nonneg_right hnorm_a (apply_nonneg _ _)
        _ = N (α i) := one_mul _
        _ ≤ N (α k) := hα_anti (Fin.le_def.mpr (not_lt.mp hik))
  exact hlow.trans hhigh

/-- Sorted `N`-orthogonal families spanning the same `R`-lattice have identical norm profiles. -/
theorem norm_eq_of_antitone_span_eq {K V : Type*} [NormedField K]
    [AddCommGroup V] [Module K V] {m : ℕ} {N : Seminorm K V} (hN_ultra : IsNonarchimedean N)
    {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    {α β : Fin m → V} (hα_orth : N.IsUltrametricOrthogonal α)
    (hβ_orth : N.IsUltrametricOrthogonal β)
    (hα_anti : Antitone (N ∘ α)) (hβ_anti : Antitone (N ∘ β))
    (hspan : Submodule.span R (Set.range α) = Submodule.span R (Set.range β))
    (k : Fin m) : N (α k) = N (β k) :=
  le_antisymm
    (norm_le_of_antitone_span_le hN_ultra hR hα_orth hβ_anti hα_anti hspan.le k)
    (norm_le_of_antitone_span_le hN_ultra hR hβ_orth hα_anti hβ_anti hspan.symm.le k)

private def Reach {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} (N : Seminorm K V) (R : Subring K) (α β : Fin m → V) : Prop :=
  ∃ ops : List (ElemLatticeOp m R),
    ElemLatticeOp.IsAdmissibleList N ops α ∧ ElemLatticeOp.applyList ops α = β

private lemma reach_refl {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} (N : Seminorm K V) (R : Subring K) (α : Fin m → V) : Reach N R α α :=
  ⟨[], trivial, rfl⟩

private lemma reach_trans {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} {N : Seminorm K V} {R : Subring K} {α β γ : Fin m → V}
    (h1 : Reach N R α β) (h2 : Reach N R β γ) : Reach N R α γ := by
  rcases h1 with ⟨ops₁, hops₁, rfl⟩; rcases h2 with ⟨ops₂, hops₂, rfl⟩
  exact ⟨ops₁ ++ ops₂, (ElemLatticeOp.isAdmissibleList_append N ops₁ ops₂ α).mpr ⟨hops₁, hops₂⟩,
    ElemLatticeOp.applyList_append ops₁ ops₂ α⟩

private lemma reach_single {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} {N : Seminorm K V} {R : Subring K} {α : Fin m → V}
    {op : ElemLatticeOp m R} (hop : op.IsAdmissible N α) : Reach N R α (op.apply α) :=
  ⟨[op], ⟨hop, trivial⟩, rfl⟩

private lemma reach_symm {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} {N : Seminorm K V} (hN_ultra : IsNonarchimedean N) {R : Subring K}
    {α β : Fin m → V} (hα : N.IsUltrametricOrthogonal α) (h : Reach N R α β) :
    Reach N R β α := by
  rcases h with ⟨ops, hops, rfl⟩
  exact ⟨ElemLatticeOp.invList ops, ElemLatticeOp.isAdmissibleList_invList hN_ultra hα hops,
    ElemLatticeOp.applyList_invList ops α⟩

private lemma reach_add_sum_finset {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} {N : Seminorm K V} {R : Subring K}
    (γ : Fin m → V) (hγ : N.IsUltrametricOrthogonal γ)
    (idx : Fin m) (s : Finset (Fin m)) (hidx : idx ∉ s) (c : Fin m → R)
    (hc : ∀ i ∈ s, N ((c i : K) • γ i) ≤ N (γ idx)) :
    ∃ ops : List (ElemLatticeOp m R),
      ElemLatticeOp.IsAdmissibleList N ops γ ∧
        ElemLatticeOp.applyList ops γ =
          fun t ↦ if t = idx then γ idx + ∑ i ∈ s, (c i : K) • γ i else γ t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[], trivial, ?_⟩
    ext t; by_cases ht : t = idx <;> simp [ht]
  | @insert a s ha ih =>
    have hidx_s : idx ∉ s := fun h ↦ hidx (Finset.mem_insert_of_mem h)
    have hne : idx ≠ a := fun h ↦ hidx (h ▸ Finset.mem_insert_self a s)
    obtain ⟨ops₁, hops₁, heq₁⟩ := ih hidx_s (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
    let γ₁ := ElemLatticeOp.applyList ops₁ γ
    have hγ₁_a : γ₁ a = γ a := by
      change ElemLatticeOp.applyList ops₁ γ a = γ a; rw [heq₁]; simp [hne.symm]
    have hγ₁_idx_eq : γ₁ idx = γ idx + ∑ i ∈ s, (c i : K) • γ i := by
      change ElemLatticeOp.applyList ops₁ γ idx = _; rw [heq₁]; simp
    have hγ₁_norm : N (γ₁ idx) = N (γ idx) := by
      let f : Fin m → K := fun i ↦ if i = idx then 1 else if i ∈ s then (c i : K) else 0
      have hsum : (∑ i ∈ insert idx s, f i • γ i) = γ₁ idx := by
        rw [Finset.sum_insert hidx_s, hγ₁_idx_eq]
        simp only [f, ↓reduceIte, one_smul]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by
          have hine : i ≠ idx := fun h ↦ hidx_s (h ▸ hi)
          simp [hine, hi]
      have horth := hγ (insert idx s) f
      rw [hsum] at horth
      have hsup : ((insert idx s).sup (α := ℝ≥0) fun i ↦ (N (f i • γ i)).toNNReal) =
          (N (γ idx)).toNNReal := by
        refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) ?_
        · rcases Finset.mem_insert.mp hi with rfl | his
          · simp [f]
          · have hine : i ≠ idx := fun h ↦ hidx_s (h ▸ his)
            simp only [f, hine, ↓reduceIte, his]
            exact Real.toNNReal_le_toNNReal (hc i (Finset.mem_insert_of_mem his))
        · refine le_trans (le_of_eq (by simp [f]))
            (Finset.le_sup (f := fun i ↦ (N (f i • γ i)).toNNReal) (Finset.mem_insert_self idx s))
      rw [horth, hsup, Real.coe_toNNReal _ (apply_nonneg _ _)]
    let op : ElemLatticeOp m R := ElemLatticeOp.shear idx a hne (c a)
    have hop : op.IsAdmissible N γ₁ := by
      rw [ElemLatticeOp.isAdmissible_shear_iff, hγ₁_a, hγ₁_norm]
      exact hc a (Finset.mem_insert_self a s)
    refine ⟨ops₁ ++ [op], (ElemLatticeOp.isAdmissibleList_append N ops₁ [op] γ).mpr
      ⟨hops₁, hop, trivial⟩, ?_⟩
    rw [ElemLatticeOp.applyList_append, ElemLatticeOp.applyList_cons, ElemLatticeOp.applyList_nil]
    ext t
    by_cases ht : t = idx
    · subst ht
      change op.apply γ₁ t = _
      simp [op, hγ₁_idx_eq, hγ₁_a, Finset.sum_insert ha]
      abel
    · change op.apply γ₁ t = _
      have hγ₁_t : γ₁ t = γ t := by
        change ElemLatticeOp.applyList ops₁ γ t = γ t; rw [heq₁]; simp [ht]
      simp [op, ht, hγ₁_t]

private lemma sort_antitone {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} (N : Seminorm K V) (R : Subring K) (α : Fin m → V) :
    ∀ k : ℕ, k ≤ m → ∃ β : Fin m → V, Reach N R α β ∧
      ∀ i j : Fin m, (i : ℕ) < k → i ≤ j → N (β j) ≤ N (β i)
  | 0, _ => ⟨α, reach_refl N R α, fun _ _ hi _ ↦ absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨β, hreach, hprefix⟩ := sort_antitone N R α k (Nat.le_of_succ_le hk)
    let S : Finset (Fin m) := Finset.univ.filter fun l : Fin m ↦ k ≤ (l : ℕ)
    have hSne : S.Nonempty := ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    obtain ⟨l₀, hl₀S, hl₀_max⟩ := Finset.exists_max_image S (fun l ↦ N (β l)) hSne
    have hl₀_ge : k ≤ (l₀ : ℕ) := (Finset.mem_filter.mp hl₀S).2
    let op := ElemLatticeOp.swap (R := R) ⟨k, hk⟩ l₀
    let β' := op.apply β
    refine ⟨β', reach_trans hreach (reach_single (ElemLatticeOp.isAdmissible_swap N R _ _ β)), ?_⟩
    intro i j hi hij
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
    · have hik_ne : i ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hik
      have hil₀_ne : i ≠ l₀ := fun h ↦ by subst h; omega
      have hβ'i : β' i = β i := by
        simp [β', op, Equiv.swap_apply_of_ne_of_ne hik_ne hil₀_ne]
      have hij' : i ≤ Equiv.swap ⟨k, hk⟩ l₀ j := by
        by_cases hjk : j = ⟨k, hk⟩
        · rw [hjk, Equiv.swap_apply_left]; exact Fin.le_def.mpr (le_trans hik.le hl₀_ge)
        · by_cases hjl₀ : j = l₀
          · rw [hjl₀, Equiv.swap_apply_right]; exact Fin.le_def.mpr hik.le
          · rw [Equiv.swap_apply_of_ne_of_ne hjk hjl₀]; exact hij
      rw [hβ'i]
      exact hprefix i (Equiv.swap ⟨k, hk⟩ l₀ j) hik hij'
    · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
      have hβ'i : β' i = β l₀ := by simp [β', op, hi_eq]
      have hj_swap : Equiv.swap ⟨k, hk⟩ l₀ j ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases hjk : j = ⟨k, hk⟩
        · rw [hjk, Equiv.swap_apply_left]; exact hl₀_ge
        · by_cases hjl₀ : j = l₀
          · rw [hjl₀, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hjk hjl₀]; exact hik ▸ Fin.le_def.mp hij
      rw [hβ'i]
      exact hl₀_max (Equiv.swap ⟨k, hk⟩ l₀ j) hj_swap

private lemma det_mem_subring {K : Type*} [CommRing K] {m : ℕ} {R : Subring K}
    (M : Matrix (Fin m) (Fin m) K) (hM : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_apply]
  refine R.sum_mem fun σ _ ↦ ?_
  have hprod : (∏ i : Fin m, M (σ i) i) ∈ R := R.prod_mem fun i _ ↦ hM (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simp [hs, hprod]
  · simp [hs, R.neg_mem hprod]

private lemma exists_pivot_unit_of_prefix_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {m : ℕ} {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    (T S : Matrix (Fin m) (Fin m) K) (hTS : T * S = 1)
    (hT_mem : ∀ i j, T i j ∈ R) (hS_mem : ∀ i j, S i j ∈ R)
    (k : ℕ) (hk : k < m)
    (hT_lt : ∀ i j : Fin m, (j : ℕ) < k → T i j = (1 : Matrix (Fin m) (Fin m) K) i j) :
    ∃ j₀ : Fin m, k ≤ (j₀ : ℕ) ∧ ‖T ⟨k, hk⟩ j₀‖ = 1 := by
  by_contra h
  push Not at h
  have hT_le : ‖T.det‖ ≤ 1 := (hR _).mp (det_mem_subring T hT_mem)
  have hS_le : ‖S.det‖ ≤ 1 := (hR _).mp (det_mem_subring S hS_mem)
  have hnorm_det : ‖T.det‖ = 1 := by
    have hmul : ‖T.det‖ * ‖S.det‖ = 1 := by
      rw [← norm_mul, ← Matrix.det_mul, hTS, Matrix.det_one, norm_one]
    nlinarith [norm_nonneg T.det, norm_nonneg S.det]
  have hterm_lt : ∀ σ : Equiv.Perm (Fin m), ‖T ⟨k, hk⟩ (σ.symm ⟨k, hk⟩)‖ < 1 ∨
      ∃ r : Fin m, T (σ r) r = 0 := by
    intro σ
    by_cases hfix : ∀ j : Fin m, (j : ℕ) < k → σ j = j
    · left
      have hj₀_ge : k ≤ (σ.symm ⟨k, hk⟩ : ℕ) := by
        by_contra hlt
        have heq := hfix (σ.symm ⟨k, hk⟩) (not_le.mp hlt)
        rw [σ.apply_symm_apply] at heq
        have : k = (σ.symm ⟨k, hk⟩ : ℕ) := congrArg Fin.val heq
        omega
      exact lt_of_le_of_ne ((hR _).mp (hT_mem _ _)) (h (σ.symm ⟨k, hk⟩) hj₀_ge)
    · right
      push Not at hfix
      obtain ⟨j, hj_lt, hj_ne⟩ := hfix
      exact ⟨j, by rw [hT_lt (σ j) j hj_lt, Matrix.one_apply_ne hj_ne]⟩
  have hsum_lt : ‖T.det‖ < 1 := by
    rw [Matrix.det_apply]
    have hle := isNonarchimedean_sum_le (N := normSeminorm K K)
      (fun x y ↦ IsUltrametricDist.norm_add_le_max x y) Finset.univ
      (fun σ : Equiv.Perm (Fin m) ↦ Equiv.Perm.sign σ • ∏ r : Fin m, T (σ r) r)
    simp only [coe_normSeminorm] at hle
    refine hle.trans_lt ?_
    rw [← Real.coe_toNNReal 1 zero_le_one, NNReal.coe_lt_coe,
      Finset.sup_lt_iff (Real.toNNReal_pos.mpr zero_lt_one)]
    intro σ _
    rw [Real.toNNReal_lt_toNNReal_iff zero_lt_one]
    have hsign : ‖Equiv.Perm.sign σ • ∏ r : Fin m, T (σ r) r‖ = ‖∏ r : Fin m, T (σ r) r‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign, norm_prod]
    rcases hterm_lt σ with hlt | ⟨r, hr0⟩
    · let j₀ := σ.symm ⟨k, hk⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ ‖T (σ r) r‖) (Finset.mem_univ j₀)]
      have h1 : ‖T (σ j₀) j₀‖ < 1 := by simpa [j₀] using hlt
      have h2 : (∏ r ∈ Finset.univ.erase j₀, ‖T (σ r) r‖) ≤ 1 :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun r _ ↦ (hR _).mp (hT_mem (σ r) r)).trans_eq (by simp)
      calc
        ‖T (σ j₀) j₀‖ * ∏ r ∈ Finset.univ.erase j₀, ‖T (σ r) r‖
            ≤ ‖T (σ j₀) j₀‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ < 1 := by simpa using h1
    · rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr0])]
      exact zero_lt_one
  exact (ne_of_lt hsum_lt) hnorm_det

private structure BasisStepInv {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    {m : ℕ} (N : Seminorm K V) (R : Subring K) (α₀ β₀ : Fin m → V) (k : ℕ)
    (α β : Fin m → V) : Prop where
  reach_α : Reach N R α₀ α
  reach_β : Reach N R β₀ β
  orth_α : N.IsUltrametricOrthogonal α
  orth_β : N.IsUltrametricOrthogonal β
  nz_α : ∀ i, α i ≠ 0
  nz_β : ∀ i, β i ≠ 0
  anti_α : Antitone (N ∘ α)
  anti_β : Antitone (N ∘ β)
  norm_eq : ∀ i, N (α i) = N (β i)
  span_eq : Submodule.span R (Set.range α) = Submodule.span R (Set.range β)
  prefix_eq : ∀ i : Fin m, (i : ℕ) < k → α i = β i

private lemma basisStepInv_step {K V : Type*} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup V] [Module K V] {m : ℕ} {N : Seminorm K V} (hN_pos : PaperLib.Seminorm.IsPosDef N)
    (hN_ultra : IsNonarchimedean N) {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    {α₀ β₀ : Fin m → V} (k : ℕ) (hk : k < m) {α β : Fin m → V}
    (hinv : BasisStepInv N R α₀ β₀ k α β) :
    ∃ α' β' : Fin m → V, BasisStepInv N R α₀ β₀ (k + 1) α' β' := by
  classical
  let k' : Fin m := ⟨k, hk⟩
  have hα_li : LinearIndependent K α := hinv.orth_α.linearIndependent hN_pos hinv.nz_α
  have hex_T : ∀ j : Fin m, ∃ r : Fin m → R, ∑ i : Fin m, (r i : K) • α i = β j := fun j ↦ by
    have hmem : β j ∈ Submodule.span R (Set.range α) :=
      hinv.span_eq ▸ Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    exact hmem
  have hex_S : ∀ i : Fin m, ∃ s : Fin m → R, ∑ j : Fin m, (s j : K) • β j = α i := fun i ↦ by
    have hmem : α i ∈ Submodule.span R (Set.range β) :=
      hinv.span_eq.symm ▸ Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    exact hmem
  choose T_R hT_R using hex_T
  choose S_R hS_R using hex_S
  let T : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ (T_R j i : K)
  let S : Matrix (Fin m) (Fin m) K := Matrix.of fun j i ↦ (S_R i j : K)
  have hTS : T * S = 1 := by
    ext i₀ i₁
    have hsum : (∑ i : Fin m, (T * S) i i₁ • α i) =
        ∑ i : Fin m, (1 : Matrix (Fin m) (Fin m) K) i i₁ • α i := by
      calc
        (∑ i : Fin m, (T * S) i i₁ • α i)
            = ∑ j : Fin m, (S_R i₁ j : K) • ∑ i : Fin m, (T_R j i : K) • α i := by
          simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          change ((T_R j i : K) * (S_R i₁ j : K)) • α i = ((S_R i₁ j : K) * (T_R j i : K)) • α i
          rw [mul_comm]
        _ = α i₁ := by simp_rw [hT_R, hS_R i₁]
        _ = ∑ i : Fin m, (1 : Matrix (Fin m) (Fin m) K) i i₁ • α i := by
          rw [Finset.sum_eq_single i₁]
          · simp
          · intro b _ hbi; simp [Matrix.one_apply_ne hbi]
          · intro h; exact absurd (Finset.mem_univ i₁) h
    exact sub_eq_zero.mp <| Fintype.linearIndependent_iff.mp hα_li
      (fun i ↦ (T * S) i i₁ - (1 : Matrix (Fin m) (Fin m) K) i i₁)
      (by simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]) i₀
  have hT_lt : ∀ i j : Fin m, (j : ℕ) < k → T i j = (1 : Matrix (Fin m) (Fin m) K) i j := by
    intro i j hj
    have hsum : (∑ t : Fin m, T t j • α t) =
        ∑ t : Fin m, (1 : Matrix (Fin m) (Fin m) K) t j • α t := by
      calc
        (∑ t : Fin m, T t j • α t) = β j := hT_R j
        _ = α j := (hinv.prefix_eq j hj).symm
        _ = ∑ t : Fin m, (1 : Matrix (Fin m) (Fin m) K) t j • α t := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; simp [Matrix.one_apply_ne hbj]
          · intro h; exact absurd (Finset.mem_univ j) h
    exact sub_eq_zero.mp <| Fintype.linearIndependent_iff.mp hα_li
      (fun t ↦ T t j - (1 : Matrix (Fin m) (Fin m) K) t j)
      (by simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]) i
  obtain ⟨j₀, hj₀_ge, hj₀_norm⟩ := exists_pivot_unit_of_prefix_one hR T S hTS
    (fun i j ↦ (T_R j i).2) (fun j i ↦ (S_R i j).2) k hk hT_lt
  have hβj₀_norm : N (β j₀) = N (α k') := by
    refine le_antisymm ?_ ?_
    · exact (hinv.anti_β (a := k') (b := j₀) (Fin.le_def.mpr hj₀_ge)).trans_eq
        (hinv.norm_eq k').symm
    · have hle := hinv.orth_α.norm_smul_le_univ (fun i ↦ (T_R j₀ i : K)) k'
      rw [hT_R j₀, map_smul_eq_mul] at hle
      change ‖T k' j₀‖ * N (α k') ≤ N (β j₀) at hle
      rwa [hj₀_norm, one_mul] at hle
  let op_swap := ElemLatticeOp.swap (R := R) k' j₀
  let β₁ := op_swap.apply β
  have hβ₁_norm : ∀ t : Fin m, N (β₁ t) = N (β t) := fun t ↦ by
    simp only [β₁, op_swap, ElemLatticeOp.apply_swap_apply]
    by_cases htk : t = k'
    · rw [htk, Equiv.swap_apply_left, hβj₀_norm, hinv.norm_eq k']
    · by_cases htj₀ : t = j₀
      · rw [htj₀, Equiv.swap_apply_right, hβj₀_norm, hinv.norm_eq k']
      · rw [Equiv.swap_apply_of_ne_of_ne htk htj₀]
  have hu_inv_mem : (T k' j₀)⁻¹ ∈ R := by rw [hR, norm_inv, hj₀_norm, inv_one]
  have hu_ne : T k' j₀ ≠ 0 := norm_pos_iff.mp (by rw [hj₀_norm]; exact zero_lt_one)
  let u : Rˣ :=
    { val := ⟨T k' j₀, (T_R j₀ k').2⟩
      inv := ⟨(T k' j₀)⁻¹, hu_inv_mem⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hu_ne)
      inv_val := Subtype.ext (inv_mul_cancel₀ hu_ne) }
  let op_scale := ElemLatticeOp.scale k' u⁻¹
  let β₂ := op_scale.apply β₁
  have hβ₁_orth : N.IsUltrametricOrthogonal β₁ :=
    hinv.orth_β.elemLatticeOp_apply hN_ultra (ElemLatticeOp.isAdmissible_swap N R _ _ β)
  have hβ₂_orth : N.IsUltrametricOrthogonal β₂ :=
    hβ₁_orth.elemLatticeOp_apply hN_ultra (ElemLatticeOp.isAdmissible_scale N k' u⁻¹ β₁)
  have hβ₂_norm : ∀ t : Fin m, N (β₂ t) = N (β t) := fun t ↦ by
    rw [ElemLatticeOp.norm_apply_scale N hR, hβ₁_norm t]
  have hβ₂_reach : Reach N R β₀ β₂ :=
    reach_trans hinv.reach_β (reach_trans (reach_single (ElemLatticeOp.isAdmissible_swap N R _ _ β))
      (reach_single (ElemLatticeOp.isAdmissible_scale N k' u⁻¹ β₁)))
  let r : Fin m → R := fun i ↦ u⁻¹ * T_R j₀ i
  have hr_k' : (r k' : K) = 1 := by
    have heq : T_R j₀ k' = (u : R) := Subtype.ext rfl
    change (((u⁻¹ : Rˣ) * T_R j₀ k' : R) : K) = 1
    rw [heq]; exact_mod_cast Units.inv_mul u
  have hβ₂_k'_exp : β₂ k' = ∑ i : Fin m, (r i : K) • α i := by
    have h1 : β₂ k' = (((u⁻¹ : Rˣ) : R) : K) • β j₀ := by simp [β₂, op_scale, β₁, op_swap]
    rw [h1, ← hT_R j₀, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; rfl
  have hβ₂_k'_split : β₂ k' = α k' + ∑ i ∈ Finset.univ.erase k', (r i : K) • α i := by
    rw [hβ₂_k'_exp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k'), hr_k', one_smul]
  have hr_adm : ∀ i ∈ Finset.univ.erase k', N ((r i : K) • α i) ≤ N (α k') := fun i _ ↦ by
    have hle := hinv.orth_α.norm_smul_le_univ (fun t ↦ (r t : K)) i
    rw [← hβ₂_k'_exp] at hle
    exact hle.trans (by rw [hβ₂_norm k', hinv.norm_eq k'])
  obtain ⟨ops_α, hops_α, hα₁_eq⟩ := reach_add_sum_finset α hinv.orth_α k'
    (Finset.univ.erase k') (Finset.notMem_erase k' Finset.univ) r hr_adm
  let α₁ := ElemLatticeOp.applyList ops_α α
  have hα₁_orth : N.IsUltrametricOrthogonal α₁ := hinv.orth_α.applyList_orth hN_ultra hops_α
  have hα₁_li : LinearIndependent K α₁ := ElemLatticeOp.linearIndependent_applyList ops_α hα_li
  have hβ₂_li : LinearIndependent K β₂ :=
    ElemLatticeOp.linearIndependent_apply op_scale
      (ElemLatticeOp.linearIndependent_apply op_swap
        (hinv.orth_β.linearIndependent hN_pos hinv.nz_β))
  have hα₁_k' : α₁ k' = β₂ k' := by
    change ElemLatticeOp.applyList ops_α α k' = β₂ k'
    rw [hα₁_eq]; simp [hβ₂_k'_split]
  have hα₁_norm : ∀ t : Fin m, N (α₁ t) = N (α t) := fun t ↦ by
    by_cases htk : t = k'
    · rw [htk, hα₁_k', hβ₂_norm k', hinv.norm_eq k']
    · have hne : α₁ t = α t := by
        change ElemLatticeOp.applyList ops_α α t = α t; rw [hα₁_eq]; simp [htk]
      rw [hne]
  have hspan' : Submodule.span R (Set.range α₁) = Submodule.span R (Set.range β₂) := by
    calc
      Submodule.span R (Set.range α₁) = Submodule.span R (Set.range α) :=
        ElemLatticeOp.span_applyList_eq ops_α α
      _ = Submodule.span R (Set.range β) := hinv.span_eq
      _ = Submodule.span R (Set.range β₁) := (op_swap.span_apply_eq β).symm
      _ = Submodule.span R (Set.range β₂) := (op_scale.span_apply_eq β₁).symm
  refine ⟨α₁, β₂,
    { reach_α := reach_trans hinv.reach_α ⟨ops_α, hops_α, rfl⟩
      reach_β := hβ₂_reach
      orth_α := hα₁_orth
      orth_β := hβ₂_orth
      nz_α := fun i ↦ hα₁_li.ne_zero i
      nz_β := fun i ↦ hβ₂_li.ne_zero i
      anti_α := fun i j hij ↦ by simpa [Function.comp_apply, hα₁_norm] using hinv.anti_α hij
      anti_β := fun i j hij ↦ by simpa [Function.comp_apply, hβ₂_norm] using hinv.anti_β hij
      norm_eq := fun i ↦ by rw [hα₁_norm i, hβ₂_norm i, hinv.norm_eq i]
      span_eq := hspan'
      prefix_eq := fun i hi ↦ ?_ }⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
  · have hik_ne : i ≠ k' := fun h ↦ by simp [h, k'] at hik
    have hij₀_ne : i ≠ j₀ := fun h ↦ by subst h; omega
    have hα₁_i : α₁ i = α i := by
      change ElemLatticeOp.applyList ops_α α i = α i; rw [hα₁_eq]; simp [hik_ne]
    have hβ₂_i : β₂ i = β i := by
      simp [β₂, op_scale, β₁, op_swap, hik_ne, Equiv.swap_apply_of_ne_of_ne hik_ne hij₀_ne]
    rw [hα₁_i, hβ₂_i]
    exact hinv.prefix_eq i hik
  · have hi_eq : i = k' := Fin.ext hik
    rw [hi_eq, hα₁_k']

private lemma basisStepInv_induction {K V : Type*} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup V] [Module K V] {m : ℕ} {N : Seminorm K V}
    (hN_pos : PaperLib.Seminorm.IsPosDef N)
    (hN_ultra : IsNonarchimedean N) {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    {α₀ β₀ : Fin m → V} (h0 : BasisStepInv N R α₀ β₀ 0 α₀ β₀) :
    ∀ k : ℕ, k ≤ m → ∃ α β : Fin m → V, BasisStepInv N R α₀ β₀ k α β
  | 0, _ => ⟨α₀, β₀, h0⟩
  | k + 1, hk => by
    obtain ⟨α, β, hinv⟩ := basisStepInv_induction hN_pos hN_ultra hR h0 k (Nat.le_of_succ_le hk)
    exact basisStepInv_step hN_pos hN_ultra hR k hk hinv

/-- Ultrametric orthogonal basis change: any two `N`-orthogonal families of nonzero vectors
generating the same `R`-lattice are connected by a finite admissible sequence of elementary
`R`-lattice operations. -/
theorem IsUltrametricOrthogonal.exists_elemLatticeOp_list_eq {K V : Type*} [NormedField K]
    [IsUltrametricDist K] [AddCommGroup V] [Module K V] {m : ℕ} {N : Seminorm K V}
    (hN_pos : PaperLib.Seminorm.IsPosDef N) (hN_ultra : IsNonarchimedean N)
    {R : Subring K} (hR : ∀ x : K, x ∈ R ↔ ‖x‖ ≤ 1)
    {α β : Fin m → V} (hα_orth : N.IsUltrametricOrthogonal α)
    (hβ_orth : N.IsUltrametricOrthogonal β)
    (hα_nz : ∀ i : Fin m, α i ≠ 0) (hβ_nz : ∀ i : Fin m, β i ≠ 0)
    (hspan : Submodule.span R (Set.range α) = Submodule.span R (Set.range β)) :
    ∃ ops : List (ElemLatticeOp m R),
      ElemLatticeOp.IsAdmissibleList N ops α ∧ ElemLatticeOp.applyList ops α = β := by
  obtain ⟨α₀, hreach_α, hα₀_prefix⟩ := sort_antitone N R α m le_rfl
  obtain ⟨β₀, hreach_β, hβ₀_prefix⟩ := sort_antitone N R β m le_rfl
  rcases hreach_α with ⟨ops_α, hops_α, rfl⟩
  rcases hreach_β with ⟨ops_β, hops_β, rfl⟩
  have hα₀_anti : Antitone (N ∘ ElemLatticeOp.applyList ops_α α) :=
    fun i j hij ↦ hα₀_prefix i j i.2 hij
  have hβ₀_anti : Antitone (N ∘ ElemLatticeOp.applyList ops_β β) :=
    fun i j hij ↦ hβ₀_prefix i j i.2 hij
  have hα₀_orth := hα_orth.applyList_orth hN_ultra hops_α
  have hβ₀_orth := hβ_orth.applyList_orth hN_ultra hops_β
  have hα₀_li := ElemLatticeOp.linearIndependent_applyList ops_α
    (hα_orth.linearIndependent hN_pos hα_nz)
  have hβ₀_li := ElemLatticeOp.linearIndependent_applyList ops_β
    (hβ_orth.linearIndependent hN_pos hβ_nz)
  have hspan₀ : Submodule.span R (Set.range (ElemLatticeOp.applyList ops_α α)) =
      Submodule.span R (Set.range (ElemLatticeOp.applyList ops_β β)) := by
    rw [ElemLatticeOp.span_applyList_eq, ElemLatticeOp.span_applyList_eq, hspan]
  have hnorm₀ : ∀ i : Fin m,
      N (ElemLatticeOp.applyList ops_α α i) = N (ElemLatticeOp.applyList ops_β β i) :=
    fun i ↦ norm_eq_of_antitone_span_eq hN_ultra hR hα₀_orth hβ₀_orth hα₀_anti hβ₀_anti hspan₀ i
  have h0 : BasisStepInv N R (ElemLatticeOp.applyList ops_α α)
      (ElemLatticeOp.applyList ops_β β) 0 (ElemLatticeOp.applyList ops_α α)
      (ElemLatticeOp.applyList ops_β β) :=
    { reach_α := reach_refl N R _
      reach_β := reach_refl N R _
      orth_α := hα₀_orth
      orth_β := hβ₀_orth
      nz_α := fun i ↦ hα₀_li.ne_zero i
      nz_β := fun i ↦ hβ₀_li.ne_zero i
      anti_α := hα₀_anti
      anti_β := hβ₀_anti
      norm_eq := hnorm₀
      span_eq := hspan₀
      prefix_eq := fun _ hi ↦ absurd hi (Nat.not_lt_zero _) }
  obtain ⟨α', β', hfin⟩ := basisStepInv_induction hN_pos hN_ultra hR h0 m le_rfl
  have heq : α' = β' := funext fun i ↦ hfin.prefix_eq i i.2
  have hreach_mid : Reach N R (ElemLatticeOp.applyList ops_α α) (ElemLatticeOp.applyList ops_β β) :=
    reach_trans (heq ▸ hfin.reach_α) (reach_symm hN_ultra hβ₀_orth hfin.reach_β)
  exact reach_trans ⟨ops_α, hops_α, rfl⟩
    (reach_trans hreach_mid (reach_symm hN_ultra hβ_orth ⟨ops_β, hops_β, rfl⟩))

end BasisChange

end Seminorm
