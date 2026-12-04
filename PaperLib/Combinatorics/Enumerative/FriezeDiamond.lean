/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.ConwayCoxeterFrieze.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unimodular Diamond Matrices and Ptolemy Minors of Conway–Coxeter Friezes

This module studies elementary `2 × 2` diamond matrices `diamondMatrix F i j` associated with
classical positive integral Conway–Coxeter frieze patterns
(`PaperLib.Combinatorics.ClassicalFrieze`), establishing their unimodularity, shift/reflection
covariance, Farey-fan ratio strict monotonicity, and Ptolemy minor positivity.

## Main definitions

- `PaperLib.Combinatorics.Enumerative.diamondMatrix`: the `2 × 2` integer matrix
  `[[W(i, j), W(i, j + 1)], [W(i + 1, j), W(i + 1, j + 1)]]` of a frieze pattern `F` (unfolded by
  `diamondMatrix_def` and entry lemmas `diamondMatrix_apply_zero_zero`,
  `diamondMatrix_apply_zero_one`, `diamondMatrix_apply_one_zero`, `diamondMatrix_apply_one_one`).

## Main results

- **Unimodularity and symmetries**: `det_diamondMatrix_eq_one`, `diamondMatrix_shift`,
  `diamondMatrix_reflect`, `det_diamondMatrix_reflect`, `classicalFrieze_mkStrip_eq_self`, and
  `classicalFrieze_mkStrip_diamond_det_one`.
- **Farey-fan monotonicity and Ptolemy minors**: `classicalFrieze_entry_prod_lt_diag_prod`,
  `classicalFrieze_ratio_strictMono`, `det_ptolemyMatrix_eq`, and
  `classicalFrieze_ptolemy_minor_nonneg`.

## References

- H. S. M. Coxeter, *Frieze patterns*, Acta Arithmetica 18 (1971), 297–310.
- J. H. Conway and H. S. M. Coxeter, *Triangulated polygons and frieze patterns*, The Mathematical
  Gazette 57 (1973), 87–94 and 175–183.
- S. Morier-Genoud, *Coxeter's frieze patterns at the crossroads of algebra, geometry and
  combinatorics*, Bulletin of the London Mathematical Society 47 (2015), 895–938.

## Tags

frieze pattern, Conway-Coxeter frieze, unimodular matrix, Ptolemy relation
-/

public section

namespace PaperLib.Combinatorics.Enumerative

open PaperLib

section FriezeDiamonds

/-- Elementary `2 × 2` diamond matrix `[[W(i, j), W(i, j + 1)], [W(i + 1, j), W(i + 1, j + 1)]]`
associated with a classical Conway–Coxeter frieze pattern `F : ClassicalFrieze m`. -/
def diamondMatrix {m : ℕ} (F : Combinatorics.ClassicalFrieze m) (i j : ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![F.entry i j, F.entry i (j + 1)], ![F.entry (i + 1) j, F.entry (i + 1) (j + 1)]]

/-- Definitional unfolding of `diamondMatrix`. -/
lemma diamondMatrix_def {m : ℕ} (F : Combinatorics.ClassicalFrieze m) (i j : ℤ) :
    diamondMatrix F i j =
      Matrix.of ![![F.entry i j, F.entry i (j + 1)],
        ![F.entry (i + 1) j, F.entry (i + 1) (j + 1)]] := by
  unfold diamondMatrix; rfl

/-- Top-left `(0, 0)` entry of `diamondMatrix F i j`. -/
@[simp] lemma diamondMatrix_apply_zero_zero {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    (i j : ℤ) : diamondMatrix F i j 0 0 = F.entry i j := by rw [diamondMatrix_def]; rfl

/-- Top-right `(0, 1)` entry of `diamondMatrix F i j`. -/
@[simp] lemma diamondMatrix_apply_zero_one {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    (i j : ℤ) : diamondMatrix F i j 0 1 = F.entry i (j + 1) := by rw [diamondMatrix_def]; rfl

/-- Bottom-left `(1, 0)` entry of `diamondMatrix F i j`. -/
@[simp] lemma diamondMatrix_apply_one_zero {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    (i j : ℤ) : diamondMatrix F i j 1 0 = F.entry (i + 1) j := by rw [diamondMatrix_def]; rfl

/-- Bottom-right `(1, 1)` entry of `diamondMatrix F i j`. -/
@[simp] lemma diamondMatrix_apply_one_one {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    (i j : ℤ) : diamondMatrix F i j 1 1 = F.entry (i + 1) (j + 1) := by rw [diamondMatrix_def]; rfl

/-- Every `2 × 2` diamond inside the interior strip `1 ≤ j - i ≤ m + 2` has determinant `1`. -/
theorem det_diamondMatrix_eq_one {m : ℕ} (F : Combinatorics.ClassicalFrieze m) {i j : ℤ}
    (h1 : 1 ≤ j - i) (h2 : j - i ≤ (m : ℤ) + 2) : (diamondMatrix F i j).det = 1 := by
  rw [Matrix.det_fin_two, diamondMatrix_apply_zero_zero, diamondMatrix_apply_one_one,
    diamondMatrix_apply_zero_one, diamondMatrix_apply_one_zero, mul_comm (F.entry i (j + 1))]
  exact F.diamond i j h1 h2

/-- Horizontal translation shifts the `diamondMatrix` indices cleanly. -/
theorem diamondMatrix_shift {m : ℕ} (F : Combinatorics.ClassicalFrieze m) (k i j : ℤ) :
    diamondMatrix (F.shift k) i j = diamondMatrix F (i + k) (j + k) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [add_right_comm]

/-- Vertical reflection conjugates `diamondMatrix` by transpose and antidiagonal swap. -/
theorem diamondMatrix_reflect {m : ℕ} (F : Combinatorics.ClassicalFrieze m) (i j : ℤ) :
    diamondMatrix F.reflect i j =
      !![0, 1; 1, 0] * (diamondMatrix F (-j - 1) (-i - 1)).transpose * !![0, 1; 1, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      show -(j + 1) = -j - 1 by ring, show -(i + 1) = -i - 1 by ring]

/-- Determinant invariance of `diamondMatrix` under reflection. -/
theorem det_diamondMatrix_reflect {m : ℕ} (F : Combinatorics.ClassicalFrieze m) (i j : ℤ) :
    (diamondMatrix F.reflect i j).det = (diamondMatrix F (-j - 1) (-i - 1)).det := by
  rw [diamondMatrix_reflect, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hj : (!![(0 : ℤ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
    simp [Matrix.det_fin_two_of]
  rw [hj]; ring

/-- Rebuilding a classical frieze pattern from its own entries via `ClassicalFrieze.mkStrip`
recovers the original pattern identically. -/
theorem classicalFrieze_mkStrip_eq_self {m : ℕ} (F : Combinatorics.ClassicalFrieze m) :
    Combinatorics.ClassicalFrieze.mkStrip m F.entry F.zero_top F.zero_bot F.one_top F.one_bot
        F.pos F.diamond = F :=
  Combinatorics.ClassicalFrieze.ext_strip fun _ _ hlo hhi ↦
    Combinatorics.ClassicalFrieze.mkStrip_apply_of_mem hlo hhi

/-- Every strip constructed by `ClassicalFrieze.mkStrip` has unimodular diamond determinant `1`
throughout `1 ≤ j - i ≤ m + 2`. -/
theorem classicalFrieze_mkStrip_diamond_det_one {m : ℕ} (W : ℤ → ℤ → ℤ)
    (h0 : ∀ i : ℤ, W i i = 0) (hbot : ∀ i : ℤ, W i (i + (m : ℤ) + 3) = 0)
    (h1 : ∀ i : ℤ, W i (i + 1) = 1) (hone : ∀ i : ℤ, W i (i + (m : ℤ) + 2) = 1)
    (hpos : ∀ i j : ℤ, 1 ≤ j - i → j - i ≤ (m : ℤ) + 2 → 0 < W i j)
    (hdia : ∀ i j : ℤ, 1 ≤ j - i → j - i ≤ (m : ℤ) + 2 →
      W i j * W (i + 1) (j + 1) - W (i + 1) j * W i (j + 1) = 1)
    {i j : ℤ} (hlo : 1 ≤ j - i) (hhi : j - i ≤ (m : ℤ) + 2) :
    (diamondMatrix (Combinatorics.ClassicalFrieze.mkStrip m W h0 hbot h1 hone hpos hdia) i j).det =
      1 :=
  det_diamondMatrix_eq_one _ hlo hhi

/-- Strict product inequality across every unimodular diamond in the interior strip. -/
theorem classicalFrieze_entry_prod_lt_diag_prod {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    {i j : ℤ} (h1 : 1 ≤ j - i) (h2 : j - i ≤ (m : ℤ) + 2) :
    F.entry (i + 1) j * F.entry i (j + 1) < F.entry i j * F.entry (i + 1) (j + 1) := by
  have hd := F.diamond i j h1 h2; linarith

/-- **Farey-Fan Slope Strict Monotonicity**: along row `i`, the rational ratio
`W(i + 1, j) / W(i, j)` increases strictly with `j` for `1 ≤ j - i ≤ m + 1`. -/
theorem classicalFrieze_ratio_strictMono {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    {i j : ℤ} (h1 : 1 ≤ j - i) (h2 : j - i ≤ (m : ℤ) + 1) :
    (F.entry (i + 1) j : ℚ) / (F.entry i j : ℚ) <
      (F.entry (i + 1) (j + 1) : ℚ) / (F.entry i (j + 1) : ℚ) := by
  have hpos0 : (0 : ℚ) < F.entry i j := by exact_mod_cast F.pos i j h1 (by omega)
  have hpos1 : (0 : ℚ) < F.entry i (j + 1) := by
    exact_mod_cast F.pos i (j + 1) (by omega) (by omega)
  have hlt : (F.entry (i + 1) j : ℚ) * F.entry i (j + 1) <
      (F.entry i j : ℚ) * F.entry (i + 1) (j + 1) := by
    exact_mod_cast classicalFrieze_entry_prod_lt_diag_prod F h1 (by omega)
  rw [div_lt_div_iff₀ hpos0 hpos1]; linarith

/-- **Ptolemy Minor Identity**: for `i ≤ j ≤ k ≤ l ≤ i + m + 3`, the `2 × 2` minor
`[[W(i, k), W(i, l)], [W(j, k), W(j, l)]]` has determinant `W(i, j) * W(k, l)`. -/
theorem det_ptolemyMatrix_eq {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    {i j k l : ℤ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hil : l ≤ i + (m : ℤ) + 3) :
    (Matrix.of ![![F.entry i k, F.entry i l], ![F.entry j k, F.entry j l]]).det =
      F.entry i j * F.entry k l := by
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp := F.ptolemy hij hjk hkl hil; linarith

/-- Every `2 × 2` Ptolemy minor `[[W(i, k), W(i, l)], [W(j, k), W(j, l)]]` with
`i ≤ j ≤ k ≤ l ≤ i + m + 3` is nonnegative. -/
theorem classicalFrieze_ptolemy_minor_nonneg {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    {i j k l : ℤ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hil : l ≤ i + (m : ℤ) + 3) :
    0 ≤ (Matrix.of ![![F.entry i k, F.entry i l], ![F.entry j k, F.entry j l]]).det := by
  rw [det_ptolemyMatrix_eq F hij hjk hkl hil]
  exact mul_nonneg (F.nonneg i j) (F.nonneg k l)

end FriezeDiamonds

end PaperLib.Combinatorics.Enumerative

end
