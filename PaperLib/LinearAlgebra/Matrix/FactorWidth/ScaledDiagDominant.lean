/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Optimization.Conic.SymmFrobenius

import PaperLib.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Matrix.Order

/-!
# Symmetric and Scaled Diagonally Dominant Matrices and the Factor-Width-Two Theorem

This module develops symmetric diagonal dominance (`PaperLib.Matrix.IsSymmDiagDominant`), scaled
diagonal dominance (`PaperLib.Matrix.IsScaledDiagDominant`), the Ostrowski comparison matrix
(`PaperLib.Matrix.ostrowskiComparison`), and the factor-width hierarchy
(`PaperLib.Matrix.HasFactorWidthLE`) over `ℝ`, culminating in the Boman–Chen–Parekh–Toledo theorem
equating scaled diagonally dominant matrices with factor-width-at-most-two matrices and their
`2 × 2` principal-pair cone decompositions.

## Main declarations

- `PaperLib.Matrix.IsSymmDiagDominant`, `PaperLib.Matrix.IsScaledDiagDominant`,
  `PaperLib.Matrix.ostrowskiComparison`, `PaperLib.Matrix.HasFactorWidthLE`,
  `PaperLib.Matrix.coordPairSelector`, `PaperLib.Matrix.isSymmDiagDominant_iff_isRowDiagDominant`,
  `PaperLib.Matrix.isClosed_setOf_isSymmDiagDominant`,
  `PaperLib.Matrix.exists_pos_forall_one_sub_smul_add_isSymmDiagDominant`,
  `PaperLib.Matrix.one_mem_interior_symmDiagDominant`,
  `PaperLib.Matrix.isSymmDiagDominant_diagonal_mul_diagonal_iff`,
  `PaperLib.Matrix.IsScaledDiagDominant.exists_pos_ostrowskiComparison_mulVec_nonneg`,
  `PaperLib.Matrix.IsSymmDiagDominant.isScaledDiagDominant`,
  `PaperLib.Matrix.IsSymmDiagDominant.posSemidef`,
  `PaperLib.Matrix.IsScaledDiagDominant.posSemidef`.
- `PaperLib.Matrix.HasFactorWidthLE.diag_nonneg_and_posSemidef_ostrowskiComparison`,
  `PaperLib.Matrix.IsSymm.isScaledDiagDominant_of_posSemidef_ostrowskiComparison`,
  `PaperLib.Matrix.isScaledDiagDominant_iff_hasFactorWidthLE_two`,
  `PaperLib.Matrix.isScaledDiagDominant_iff_exists_coordPairSelector_sum`,
  `PaperLib.Matrix.HasFactorWidthLE.smul`, `PaperLib.Matrix.HasFactorWidthLE.add`,
  `PaperLib.Matrix.HasFactorWidthLE.posSemidef`,
  `PaperLib.Matrix.HasFactorWidthLE.eq_zero_of_neg`,
  `PaperLib.Matrix.IsScaledDiagDominant.smul`, `PaperLib.Matrix.IsScaledDiagDominant.add`,
  `PaperLib.Matrix.IsScaledDiagDominant.eq_zero_of_neg`,
  `PaperLib.Matrix.not_exists_coordPairSelector_sum_one_fin_one`,
  `PaperLib.Matrix.isScaledDiagDominant_and_not_isSymmDiagDominant_fin_two`,
  `PaperLib.Matrix.posSemidef_and_not_isScaledDiagDominant_ones_fin_three`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN `978-0-521-54823-6`, DOI `10.1017/cbo9781139020411`.
- E. G. Boman, D. Chen, O. Parekh, and S. Toledo, *On factor width and symmetric H-matrices*,
  Linear Algebra Appl. **405** (2005), 239–248, DOI `10.1016/j.laa.2005.03.029`.
- A. A. Ahmadi and A. Majumdar, *DSOS and SDSOS Optimization: More Tractable Alternatives to Sum
  of Squares and Semidefinite Optimization*, SIAM J. Appl. Algebra Geom. **3** (2019), no. 2,
  193–230, DOI `10.1137/18m118935x`.
-/

public section
open scoped Matrix
namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Definitions: symmetric and scaled diagonal dominance, comparison matrix, factor width -/

section SymmAndScaledDefs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- A real square matrix `A : Matrix ι ι ℝ` is **symmetric diagonally dominant** (`A ∈ DD_ι`) if `A`
is symmetric and `(∑ j ∈ Finset.univ.erase i, |A i j|) ≤ A i i` for every `i : ι`. -/
@[expose] def IsSymmDiagDominant (A : Matrix ι ι ℝ) : Prop :=
  A.IsSymm ∧ ∀ i : ι, (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ A i i

/-- Definitional expansion of `PaperLib.Matrix.IsSymmDiagDominant`. -/
theorem isSymmDiagDominant_def (A : Matrix ι ι ℝ) :
    IsSymmDiagDominant A ↔ A.IsSymm ∧ ∀ i : ι, (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ A i i :=
  Iff.rfl

/-- Characterization of `PaperLib.Matrix.IsSymmDiagDominant` by symmetry and row off-diagonal
dominance. -/
@[grind =] theorem isSymmDiagDominant_iff {A : Matrix ι ι ℝ} :
    IsSymmDiagDominant A ↔ A.IsSymm ∧ ∀ i : ι, (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ A i i :=
  Iff.rfl

/-- Every symmetric diagonally dominant matrix is symmetric. -/
theorem IsSymmDiagDominant.isSymm {A : Matrix ι ι ℝ} (hA : IsSymmDiagDominant A) : A.IsSymm := hA.1

/-- Every symmetric diagonally dominant matrix has nonnegative diagonal entries. -/
theorem IsSymmDiagDominant.diag_nonneg {A : Matrix ι ι ℝ} (hA : IsSymmDiagDominant A) (i : ι) :
    0 ≤ A i i := (Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i j)).trans (hA.2 i)

/-- Bridge between `PaperLib.Matrix.IsSymmDiagDominant` and `Matrix.IsRowDiagDominant`: a real
matrix is symmetric diagonally dominant iff it is symmetric, has nonnegative diagonal, and is
weakly row diagonally dominant. -/
theorem isSymmDiagDominant_iff_isRowDiagDominant {A : Matrix ι ι ℝ} :
    IsSymmDiagDominant A ↔ A.IsSymm ∧ (∀ i, 0 ≤ A i i) ∧ A.IsRowDiagDominant := by
  refine ⟨fun h ↦ ⟨h.1, h.diag_nonneg, isRowDiagDominant_iff.mpr fun i ↦ ?_⟩,
    fun ⟨hsymm, hdiag, hdom⟩ ↦ ⟨hsymm, fun i ↦ ?_⟩⟩
  · rw [offDiagRowSum_def, Real.norm_eq_abs, abs_of_nonneg (h.diag_nonneg i)]
    simpa only [Real.norm_eq_abs] using h.2 i
  · have hi := isRowDiagDominant_iff.mp hdom i
    rw [offDiagRowSum_def, Real.norm_eq_abs, abs_of_nonneg (hdiag i)] at hi
    simpa only [Real.norm_eq_abs] using hi

/-- A real square matrix `A : Matrix ι ι ℝ` is **symmetric scaled diagonally dominant**
(`A ∈ SDD_ι`) if `A` is symmetric and `diagonal d * A * diagonal d` is symmetric diagonally
dominant for some strictly positive scaling vector `d : ι → ℝ`. -/
@[expose] def IsScaledDiagDominant (A : Matrix ι ι ℝ) : Prop :=
  A.IsSymm ∧
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ IsSymmDiagDominant (Matrix.diagonal d * A * Matrix.diagonal d)

/-- Definitional expansion of `PaperLib.Matrix.IsScaledDiagDominant`. -/
theorem isScaledDiagDominant_def (A : Matrix ι ι ℝ) :
    IsScaledDiagDominant A ↔ A.IsSymm ∧ ∃ d : ι → ℝ,
      (∀ i, 0 < d i) ∧ IsSymmDiagDominant (Matrix.diagonal d * A * Matrix.diagonal d) := Iff.rfl

/-- Characterization of `PaperLib.Matrix.IsScaledDiagDominant` by symmetry and positive diagonal
scaling. -/
@[grind =] theorem isScaledDiagDominant_iff {A : Matrix ι ι ℝ} :
    IsScaledDiagDominant A ↔ A.IsSymm ∧ ∃ d : ι → ℝ,
      (∀ i, 0 < d i) ∧ IsSymmDiagDominant (Matrix.diagonal d * A * Matrix.diagonal d) := Iff.rfl

/-- Every scaled diagonally dominant matrix is symmetric. -/
theorem IsScaledDiagDominant.isSymm {A : Matrix ι ι ℝ} (hA : IsScaledDiagDominant A) : A.IsSymm :=
  hA.1
end SymmAndScaledDefs

section OstrowskiDefs
variable {ι : Type*} [DecidableEq ι]
/-- The **Ostrowski comparison matrix** `𝓜(A)` of `A : Matrix ι ι ℝ`, with diagonal entries
`|A i i|` and off-diagonal entries `-|A i j|`. -/
@[expose] def ostrowskiComparison (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then |A i i| else -|A i j|

/-- Definitional expansion of `PaperLib.Matrix.ostrowskiComparison`. -/
theorem ostrowskiComparison_def (A : Matrix ι ι ℝ) :
    ostrowskiComparison A = Matrix.of fun i j ↦ if i = j then |A i i| else -|A i j| := rfl

/-- Entry `(i, j)` of `ostrowskiComparison A`. -/
@[simp, grind =] theorem ostrowskiComparison_apply (A : Matrix ι ι ℝ) (i j : ι) :
    ostrowskiComparison A i j = if i = j then |A i i| else -|A i j| := rfl

/-- Diagonal entry `(i, i)` of `ostrowskiComparison A` equals `|A i i|`. -/
theorem ostrowskiComparison_apply_self (A : Matrix ι ι ℝ) (i : ι) :
    ostrowskiComparison A i i = |A i i| := by simp

/-- Off-diagonal entry `(i, j)` (`i ≠ j`) of `ostrowskiComparison A` equals `-|A i j|`. -/
theorem ostrowskiComparison_apply_of_ne (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    ostrowskiComparison A i j = -|A i j| := by simp [hij]

/-- The Ostrowski comparison matrix of any real square matrix is a Z-matrix. -/
theorem isZMatrix_ostrowskiComparison (A : Matrix ι ι ℝ) : (ostrowskiComparison A).IsZMatrix := by
  rw [isZMatrix_iff]; intro i j hij; simp [hij]

/-- If `A` is symmetric, then its Ostrowski comparison matrix is symmetric. -/
theorem IsSymm.ostrowskiComparison {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (ostrowskiComparison A).IsSymm := by
  ext i j; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij, hij.symm, hA.apply j i]]
end OstrowskiDefs

section FactorWidthAndSelectorDefs
/-- A real square matrix `A : Matrix ι ι ℝ` has **factor width at most `k`** (`A ∈ 𝓕𝓦_k^ι`) if
`A = V * Vᵀ` for some `m : ℕ` and `V : Matrix ι (Fin m) ℝ` each column of which has support of
cardinality at most `k`. -/
@[expose] def HasFactorWidthLE {ι : Type*} (k : ℕ) (A : Matrix ι ι ℝ) : Prop :=
  ∃ (m : ℕ) (V : Matrix ι (Fin m) ℝ),
    A = V * Vᵀ ∧ ∀ r : Fin m,
      (Function.support fun i ↦ V i r).Finite ∧ (Function.support fun i ↦ V i r).ncard ≤ k

/-- Definitional expansion of `PaperLib.Matrix.HasFactorWidthLE`. -/
theorem hasFactorWidthLE_def {ι : Type*} (k : ℕ) (A : Matrix ι ι ℝ) :
    HasFactorWidthLE k A ↔ ∃ (m : ℕ) (V : Matrix ι (Fin m) ℝ),
      A = V * Vᵀ ∧ ∀ r : Fin m,
        (Function.support fun i ↦ V i r).Finite ∧
          (Function.support fun i ↦ V i r).ncard ≤ k := Iff.rfl

/-- Characterization of `PaperLib.Matrix.HasFactorWidthLE` via finite column supports of `Set.ncard
≤ k`. -/
@[grind =] theorem hasFactorWidthLE_iff {ι : Type*} {k : ℕ} {A : Matrix ι ι ℝ} :
    HasFactorWidthLE k A ↔ ∃ (m : ℕ) (V : Matrix ι (Fin m) ℝ),
      A = V * Vᵀ ∧ ∀ r : Fin m,
        (Function.support fun i ↦ V i r).Finite ∧
          (Function.support fun i ↦ V i r).ncard ≤ k := Iff.rfl

/-- On a finite index type, `PaperLib.Matrix.HasFactorWidthLE` is equivalent to `(Function.support
_).ncard ≤ k` for each column. -/
theorem hasFactorWidthLE_iff_ncard {ι : Type*} [Finite ι] {k : ℕ} {A : Matrix ι ι ℝ} :
    HasFactorWidthLE k A ↔ ∃ (m : ℕ) (V : Matrix ι (Fin m) ℝ),
      A = V * Vᵀ ∧ ∀ r : Fin m, (Function.support fun i ↦ V i r).ncard ≤ k :=
  exists_congr fun _ ↦ exists_congr fun V ↦ and_congr_right fun _ ↦ forall_congr' fun r ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨Set.toFinite (Function.support fun i ↦ V i r), h⟩⟩

/-- Finite-filter cardinality characterization of `PaperLib.Matrix.HasFactorWidthLE`:
`HasFactorWidthLE k A` holds iff `A = V * Vᵀ` with `(Finset.univ.filter fun i ↦ V i r ≠ 0).card
≤ k` for every column `r`. -/
theorem hasFactorWidthLE_iff_card_filter {ι : Type*} [Fintype ι] {k : ℕ} {A : Matrix ι ι ℝ} :
    HasFactorWidthLE k A ↔ ∃ (m : ℕ) (V : Matrix ι (Fin m) ℝ),
      A = V * Vᵀ ∧ ∀ r : Fin m, (Finset.univ.filter fun i ↦ V i r ≠ 0).card ≤ k := by
  rw [hasFactorWidthLE_iff_ncard]
  refine exists_congr fun m ↦ exists_congr fun V ↦ and_congr_right fun _ ↦ forall_congr' fun r ↦ ?_
  have hset : ((Finset.univ.filter fun i ↦ V i r ≠ 0 : Finset ι) : Set ι) =
      Function.support fun i ↦ V i r := by ext i; simp [Function.mem_support]
  rw [← hset, Set.ncard_coe_finset]

/-- The `2 × n` **coordinate-pair selector matrix** `E_{i j}` whose rows are `e_iᵀ` and `e_jᵀ`. -/
@[expose] def coordPairSelector {n : ℕ} (i j : Fin n) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun r q ↦ if r = 0 then (if q = i then 1 else 0) else (if q = j then 1 else 0)

/-- Definitional expansion of `PaperLib.Matrix.coordPairSelector`. -/
theorem coordPairSelector_def {n : ℕ} (i j : Fin n) :
    coordPairSelector i j =
      Matrix.of fun r q ↦ if r = 0 then (if q = i then 1 else 0) else (if q = j then 1 else 0) :=
  rfl

/-- Entry `(r, q)` of `Matrix.coordPairSelector i j`. -/
@[simp, grind =] theorem coordPairSelector_apply {n : ℕ} (i j : Fin n) (r : Fin 2) (q : Fin n) :
    coordPairSelector i j r q =
      if r = 0 then (if q = i then 1 else 0) else (if q = j then 1 else 0) := rfl

/-- For distinct coordinates `i ≠ j`, `coordPairSelector i j * (coordPairSelector i j)ᵀ = 1`. -/
theorem coordPairSelector_mul_transpose_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    coordPairSelector i j * (coordPairSelector i j)ᵀ = 1 := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, hij, hij.symm]
end FactorWidthAndSelectorDefs

/-! ### 2. Cone structure, interior perturbation, row scaling, and PSD inclusion -/

section ConeAndScaling
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
/-- The zero matrix is symmetric diagonally dominant. -/
theorem isSymmDiagDominant_zero : IsSymmDiagDominant (0 : Matrix ι ι ℝ) := by
  simp [isSymmDiagDominant_iff, Matrix.isSymm_zero]

/-- Nonnegative scalar multiplication preserves `PaperLib.Matrix.IsSymmDiagDominant`. -/
theorem IsSymmDiagDominant.smul {A : Matrix ι ι ℝ} (hA : IsSymmDiagDominant A) {c : ℝ}
    (hc : 0 ≤ c) : IsSymmDiagDominant (c • A) := by
  refine ⟨hA.1.smul c, fun i ↦ ?_⟩
  have hsum : (∑ j ∈ Finset.univ.erase i, |(c • A) i j|) =
      c * ∑ j ∈ Finset.univ.erase i, |A i j| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  rw [hsum, Matrix.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hA.2 i) hc

/-- Matrix addition preserves `PaperLib.Matrix.IsSymmDiagDominant`. -/
theorem IsSymmDiagDominant.add {A B : Matrix ι ι ℝ} (hA : IsSymmDiagDominant A)
    (hB : IsSymmDiagDominant B) : IsSymmDiagDominant (A + B) :=
  ⟨hA.1.add hB.1, fun i ↦ (Finset.sum_le_sum fun j _ ↦ abs_add_le (A i j) (B i j)).trans
    (Finset.sum_add_distrib.le.trans (add_le_add (hA.2 i) (hB.2 i)))⟩

/-- The set of symmetric diagonally dominant real matrices is closed in `Matrix ι ι ℝ`. -/
theorem isClosed_setOf_isSymmDiagDominant : IsClosed {A : Matrix ι ι ℝ | IsSymmDiagDominant A} := by
  have hEq : {A : Matrix ι ι ℝ | IsSymmDiagDominant A} = {A : Matrix ι ι ℝ | Aᵀ = A} ∩
      ⋂ i : ι, {A : Matrix ι ι ℝ | (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ A i i} := by
    ext A; simp [Set.mem_ofPred_eq, isSymmDiagDominant_iff, Matrix.IsSymm]
  rw [hEq]
  exact IsClosed.inter (isClosed_eq continuous_id.matrix_transpose continuous_id)
    (isClosed_iInter fun i ↦ isClosed_le
      (continuous_finsetSum _ fun j _ ↦ (continuous_id.matrix_elem i j).abs)
      (continuous_id.matrix_elem i i))

/-- Pointedness of `PaperLib.Matrix.IsSymmDiagDominant`: if both `A` and `-A` are symmetric
diagonally dominant, then `A = 0`. -/
theorem IsSymmDiagDominant.eq_zero_of_neg {A : Matrix ι ι ℝ} (hA : IsSymmDiagDominant A)
    (hneg : IsSymmDiagDominant (-A)) : A = 0 := by
  ext i j
  have hdiag0 : A i i = 0 := by
    have h1 := hA.diag_nonneg i; have h2 := hneg.diag_nonneg i
    simp only [Matrix.neg_apply] at h2; linarith
  rcases eq_or_ne i j with rfl | hij; · exact hdiag0
  have hsum_le : (∑ k ∈ Finset.univ.erase i, |A i k|) ≤ 0 := by simpa [hdiag0] using hA.2 i
  exact abs_nonpos_iff.mp ((Finset.single_le_sum (fun k _ ↦ abs_nonneg (A i k))
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).trans hsum_le)

/-- The identity matrix is symmetric diagonally dominant. -/
theorem isSymmDiagDominant_one : IsSymmDiagDominant (1 : Matrix ι ι ℝ) := by
  refine ⟨Matrix.isSymm_one, fun i ↦ ?_⟩
  rw [Finset.sum_eq_zero fun j hj ↦ by
    rw [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, abs_zero], Matrix.one_apply_eq]
  exact zero_le_one

/-- Along any symmetric direction `M`, convex perturbations `(1 - t) • 1 + t • M` remain symmetric
diagonally dominant on a nontrivial interval `t ∈ [0, lam0]` with `lam0 ∈ (0, 1]`. -/
theorem exists_pos_forall_one_sub_smul_add_isSymmDiagDominant {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    ∃ lam0 ∈ Set.Ioc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) lam0, IsSymmDiagDominant ((1 - t) • (1 : Matrix ι ι ℝ) + t • M) := by
  let f : ι → ℝ := fun k ↦ |M k k| + ∑ j ∈ Finset.univ.erase k, |M k j|
  have hf_nn : ∀ k : ι, 0 ≤ f k := fun _ ↦
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let ρ : ℝ := ∑ k : ι, f k
  have hρ_nn : 0 ≤ ρ := Finset.sum_nonneg fun k _ ↦ hf_nn k
  have hden_pos : 0 < 1 + ρ := by linarith
  refine ⟨(1 + ρ)⁻¹, ⟨inv_pos.mpr hden_pos, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
  rintro t ⟨ht0, ht_le⟩
  have ht_mul : t * (1 + ρ) ≤ 1 := (mul_le_mul_of_nonneg_right ht_le hden_pos.le).trans_eq
    (inv_mul_cancel₀ hden_pos.ne')
  refine ⟨(Matrix.isSymm_one.smul (1 - t)).add (hM.smul t), fun i ↦ ?_⟩
  have hi_le := Finset.single_le_sum (f := f) (fun k _ ↦ hf_nn k) (Finset.mem_univ i)
  have hoff : (∑ j ∈ Finset.univ.erase i, |((1 - t) • (1 : Matrix ι ι ℝ) + t • M) i j|) =
      t * ∑ j ∈ Finset.univ.erase i, |M i j| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, smul_eq_mul, mul_zero, zero_add,
        abs_mul, abs_of_nonneg ht0]
  rw [hoff]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]; dsimp only [f] at hi_le; nlinarith [neg_abs_le (M i i)]

/-- The identity matrix lies in the topological interior of the symmetric diagonally dominant cone
inside `Matrix.SymmFrobenius ι`. -/
theorem one_mem_interior_symmDiagDominant :
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix ι ι ℝ) Matrix.isSymm_one ∈
      interior {X : Matrix.SymmFrobenius ι | IsSymmDiagDominant X.toMatrix} := by
  let I_S := Matrix.SymmFrobenius.ofIsSymm (1 : Matrix ι ι ℝ) Matrix.isSymm_one
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  refine ⟨((Fintype.card ι : ℝ) + 1)⁻¹, inv_pos.mpr hcard_pos, fun X hX ↦ ?_⟩
  let H : Matrix.SymmFrobenius ι := X - I_S
  have hH_norm : ‖H‖ < ((Fintype.card ι : ℝ) + 1)⁻¹ := by
    simpa only [Metric.mem_ball, dist_eq_norm, H] using hX
  have hentry : ∀ a b : ι, |H.toMatrix a b| ≤ ‖H‖ := fun a b ↦ abs_le.mpr <|
    abs_le_of_sq_le_sq' (by
      rw [H.norm_sq_eq_sum_sq]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ a))) (norm_nonneg H)
  refine ⟨X.isSymm_toMatrix, fun i ↦ ?_⟩
  rw [show X.toMatrix = 1 + H.toMatrix by
    rw [show X = I_S + H by simp [H], map_add, Matrix.SymmFrobenius.toMatrix_ofIsSymm]]
  have hoff : (∑ j ∈ Finset.univ.erase i, |(1 + H.toMatrix) i j|) =
      ∑ j ∈ Finset.univ.erase i, |H.toMatrix i j| :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Matrix.add_apply, Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, zero_add]
  have hrow_sum : |H.toMatrix i i| + (∑ j ∈ Finset.univ.erase i, |H.toMatrix i j|) ≤ 1 := by
    rw [Finset.add_sum_erase _ (fun j ↦ |H.toMatrix i j|) (Finset.mem_univ i)]
    calc (∑ j : ι, |H.toMatrix i j|) ≤ ∑ _j : ι, ‖H‖ := Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (Fintype.card ι : ℝ) * ‖H‖ := by simp
      _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hH_norm.le (Nat.cast_nonneg _)
      _ ≤ ((Fintype.card ι : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hcard_pos.le)
      _ = 1 := mul_inv_cancel₀ hcard_pos.ne'
  rw [hoff, Matrix.add_apply, Matrix.one_apply_eq]; linarith [neg_abs_le (H.toMatrix i i)]

/-- Row-scaling characterization of `PaperLib.Matrix.IsSymmDiagDominant`: for strictly positive `d :
ι → ℝ`, `diagonal d * A * diagonal d` is symmetric diagonally dominant if and only if `A` is
symmetric and `(∑ j ∈ Finset.univ.erase i, |A i j| * d j) ≤ A i i * d i` for every `i : ι`. -/
theorem isSymmDiagDominant_diagonal_mul_diagonal_iff {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) :
    IsSymmDiagDominant (Matrix.diagonal d * A * Matrix.diagonal d) ↔
      A.IsSymm ∧ ∀ i : ι, (∑ j ∈ Finset.univ.erase i, |A i j| * d j) ≤ A i i * d i := by
  have hsymm_iff : (Matrix.diagonal d * A * Matrix.diagonal d).IsSymm ↔ A.IsSymm := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext i j; rw [Matrix.transpose_apply]; have hij := congr_fun₂ h i j
      simp only [Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
      exact mul_right_cancel₀ (mul_ne_zero (hd i).ne' (hd j).ne') (by linear_combination hij)
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, h.apply i j]
      ring
  rw [isSymmDiagDominant_iff, hsymm_iff]; refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hsum : (∑ j ∈ Finset.univ.erase i, |(Matrix.diagonal d * A * Matrix.diagonal d) i j|) =
      d i * ∑ j ∈ Finset.univ.erase i, |A i j| * d j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, abs_mul, abs_of_pos (hd i),
        abs_of_pos (hd j), mul_assoc]
  rw [hsum, show (Matrix.diagonal d * A * Matrix.diagonal d) i i = d i * (A i i * d i) by
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]]
  exact mul_le_mul_iff_of_pos_left (hd i)

/-- Every scaled diagonally dominant matrix has nonnegative diagonal entries. -/
theorem IsScaledDiagDominant.diag_nonneg {A : Matrix ι ι ℝ} (hA : IsScaledDiagDominant A)
    (i : ι) : 0 ≤ A i i := by
  obtain ⟨-, d, hd, hDAD⟩ := hA
  exact nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hd j).le).trans
      (((isSymmDiagDominant_diagonal_mul_diagonal_iff hd).mp hDAD).2 i)) (hd i)

/-- Every scaled diagonally dominant matrix `A` admits a strictly positive vector `d` such that
`0 ≤ ostrowskiComparison A *ᵥ d` entrywise. -/
theorem IsScaledDiagDominant.exists_pos_ostrowskiComparison_mulVec_nonneg {A : Matrix ι ι ℝ}
    (hA : IsScaledDiagDominant A) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ 0 ≤ ostrowskiComparison A *ᵥ d := by
  have hdiag := hA.diag_nonneg; obtain ⟨-, d, hd, hDAD⟩ := hA
  have hrow := ((isSymmDiagDominant_diagonal_mul_diagonal_iff hd).mp hDAD).2
  refine ⟨d, hd, fun i ↦ ?_⟩
  change 0 ≤ ∑ j : ι, ostrowskiComparison A i j * d j
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ostrowskiComparison A i j * d j)
    (Finset.mem_univ i), ostrowskiComparison_apply_self, abs_of_nonneg (hdiag i)]
  have hoff : (∑ j ∈ Finset.univ.erase i, ostrowskiComparison A i j * d j) =
      -∑ j ∈ Finset.univ.erase i, |A i j| * d j := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [ostrowskiComparison_apply_of_ne A (Finset.ne_of_mem_erase hj).symm, neg_mul]
  linarith [hrow i]

/-- Principal-submatrix inheritance for `PaperLib.Matrix.IsSymmDiagDominant` along an injective map.
-/
theorem IsSymmDiagDominant.submatrix_of_injective [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ}
    (hA : IsSymmDiagDominant A) {f : κ → ι} (hf : Function.Injective f) :
    IsSymmDiagDominant (A.submatrix f f) := by
  refine ⟨hA.1.submatrix f, fun a ↦ ?_⟩
  have hsub : (Finset.univ.erase a).map ⟨f, hf⟩ ⊆ Finset.univ.erase (f a) := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact Finset.mem_erase.mpr ⟨hf.ne (Finset.ne_of_mem_erase hb), Finset.mem_univ _⟩
  calc (∑ b ∈ Finset.univ.erase a, |(A.submatrix f f) a b|)
      = ∑ x ∈ (Finset.univ.erase a).map ⟨f, hf⟩, |A (f a) x| := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ x ∈ Finset.univ.erase (f a), |A (f a) x| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
    _ ≤ A (f a) (f a) := hA.2 (f a)

/-- Principal-submatrix inheritance for `PaperLib.Matrix.IsScaledDiagDominant` along an injective
map. -/
theorem IsScaledDiagDominant.submatrix_of_injective [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ}
    (hA : IsScaledDiagDominant A) {f : κ → ι} (hf : Function.Injective f) :
    IsScaledDiagDominant (A.submatrix f f) := by
  obtain ⟨hsymm, d, hd, hDAD⟩ := hA
  refine ⟨hsymm.submatrix f, fun a ↦ d (f a), fun a ↦ hd (f a), ?_⟩
  rw [show Matrix.diagonal (fun a ↦ d (f a)) * A.submatrix f f *
      Matrix.diagonal (fun a ↦ d (f a)) =
      (Matrix.diagonal d * A * Matrix.diagonal d).submatrix f f by
    ext a b; simp [Matrix.mul_diagonal, Matrix.diagonal_mul]]
  exact hDAD.submatrix_of_injective hf

/-- Every symmetric diagonally dominant matrix is scaled diagonally dominant (via `d = 1`). -/
theorem IsSymmDiagDominant.isScaledDiagDominant {A : Matrix ι ι ℝ} (hA : IsSymmDiagDominant A) :
    IsScaledDiagDominant A := ⟨hA.1, fun _ ↦ 1, fun _ ↦ one_pos, by simpa using hA⟩

/-- Every symmetric diagonally dominant real matrix is positive semidefinite. -/
theorem IsSymmDiagDominant.posSemidef {A : Matrix ι ι ℝ} (hA : IsSymmDiagDominant A) :
    A.PosSemidef := by
  obtain ⟨hsymm, hdiag, hdom⟩ := isSymmDiagDominant_iff_isRowDiagDominant.mp hA
  exact (Matrix.isHermitian_iff_isSymm.mpr hsymm).posSemidef_of_isRowDiagDominant
    (fun i ↦ by simpa using hdiag i) hdom

/-- Every scaled diagonally dominant real matrix is positive semidefinite. -/
theorem IsScaledDiagDominant.posSemidef {A : Matrix ι ι ℝ} (hA : IsScaledDiagDominant A) :
    A.PosSemidef := by
  obtain ⟨-, d, hd, hDAD⟩ := hA
  let Dinv : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (d i)⁻¹
  have hcongr : Dinvᴴ * (Matrix.diagonal d * A * Matrix.diagonal d) * Dinv = A := by
    rw [show Dinvᴴ = Dinv by simp [Dinv]]
    ext i j; simp only [Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
    calc (d i)⁻¹ * (d i * A i j * d j) * (d j)⁻¹
        = ((d i)⁻¹ * d i) * A i j * (d j * (d j)⁻¹) := by ring
      _ = A i j := by rw [inv_mul_cancel₀ (hd i).ne', mul_inv_cancel₀ (hd j).ne', one_mul, mul_one]
  rw [← hcongr]; exact hDAD.posSemidef.conjTranspose_mul_mul_same Dinv
end ConeAndScaling

/-! ### 3. Ostrowski comparison semidefiniteness and Perron–Frobenius component scaling -/

section OstrowskiPerronFrobenius
private lemma sq_sum_le_two_mul_sum_sq_of_card_filter_le_two {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hcard : (Finset.univ.filter fun i ↦ w i ≠ 0).card ≤ 2) :
    (∑ i : ι, w i) ^ 2 ≤ 2 * ∑ i : ι, w i ^ 2 := by
  let s : Finset ι := Finset.univ.filter fun i ↦ w i ≠ 0
  have hsum1 : (∑ i : ι, w i) = ∑ i ∈ s, 1 * w i := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hw : w i = 0 <;> simp [hw]
  have hsum2 : (∑ i : ι, w i ^ 2) = ∑ i ∈ s, w i ^ 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hw : w i = 0 <;> simp [hw]
  rw [hsum1, hsum2]
  exact (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ 1) w).trans <| by
    simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (s.card : ℝ) ≤ 2)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- If `A` has factor width at most `2`, then `A` has nonnegative diagonal entries and its Ostrowski
comparison matrix `ostrowskiComparison A` is positive semidefinite. -/
theorem HasFactorWidthLE.diag_nonneg_and_posSemidef_ostrowskiComparison {ι : Type*}
    [Finite ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : HasFactorWidthLE 2 A) :
    (∀ i, 0 ≤ A i i) ∧ (ostrowskiComparison A).PosSemidef := by
  let _ := Fintype.ofFinite ι
  obtain ⟨m, V, rfl, hsupp⟩ := hasFactorWidthLE_iff_card_filter.mp hA
  have hdiag : ∀ i : ι, 0 ≤ (V * Vᵀ) i i := fun i ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg (V i r)
  have hsymm : (V * Vᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨hdiag, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (IsSymm.ostrowskiComparison hsymm)) fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  let y : ι → ℝ := fun i ↦ |x i|
  have hstep1 : (∑ i : ι, ∑ j : ι, ostrowskiComparison (V * Vᵀ) i j * (y i * y j)) ≤
      ∑ i : ι, ∑ j : ι, x i * (ostrowskiComparison (V * Vᵀ) i j * x j) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      rcases eq_or_ne i j with rfl | hij
      · apply le_of_eq; rw [ostrowskiComparison_apply_self]
        have hx2 : y i * y i = x i * x i := by simp only [y, ← abs_mul, abs_mul_self]
        linear_combination |(V * Vᵀ) i i| * hx2
      · rw [ostrowskiComparison_apply_of_ne _ hij]
        have hxy : x i * x j ≤ y i * y j := by simpa only [y, abs_mul] using le_abs_self (x i * x j)
        nlinarith [abs_nonneg ((V * Vᵀ) i j)]
  have hstep2 : (∑ r : Fin m, ∑ i : ι, ∑ j : ι,
        (if i = j then (|V i r| * y i) ^ 2 else -((|V i r| * y i) * (|V j r| * y j)))) ≤
      ∑ i : ι, ∑ j : ι, ostrowskiComparison (V * Vᵀ) i j * (y i * y j) := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · apply le_of_eq
      rw [ostrowskiComparison_apply_self, abs_of_nonneg (hdiag i), Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [↓reduceIte, Matrix.transpose_apply]
      have hv : V i r * V i r = |V i r| ^ 2 := by rw [sq_abs]; ring
      linear_combination -(y i * y i * hv)
    · simp only [hij, ↓reduceIte, ostrowskiComparison_apply_of_ne _ hij]
      have habs : |(V * Vᵀ) i j| ≤ ∑ r : Fin m, |V i r| * |V j r| := by
        rw [Matrix.mul_apply]; exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ ↦ by rw [Matrix.transpose_apply, abs_mul])
      calc (∑ r : Fin m, -(|V i r| * y i * (|V j r| * y j)))
          = -(∑ r : Fin m, |V i r| * |V j r|) * (y i * y j) := by
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ (-|(V * Vᵀ) i j|) * (y i * y j) :=
            mul_le_mul_of_nonneg_right (neg_le_neg habs) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine le_trans (Finset.sum_nonneg fun r _ ↦ ?_) (hstep2.trans hstep1)
  let w : ι → ℝ := fun i ↦ |V i r| * y i
  have hw_card : (Finset.univ.filter fun i ↦ w i ≠ 0).card ≤ 2 :=
    (Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hi ⊢
      exact fun h0 ↦ hi (by simp [h0])).trans (hsupp r)
  have hid : (∑ i : ι, ∑ j : ι, (if i = j then w i ^ 2 else -(w i * w j))) =
      2 * (∑ i : ι, w i ^ 2) - (∑ i : ι, w i) ^ 2 := by
    have hsplit1 : (∑ i : ι, ∑ j : ι, (if i = j then w i ^ 2 else -(w i * w j))) =
        (∑ i : ι, w i ^ 2) - ∑ i : ι, ∑ j ∈ Finset.univ.erase i, w i * w j := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ if i = j then w i ^ 2 else -(w i * w j)) (Finset.mem_univ i),
        ← Finset.sum_neg_distrib]; simp only [↓reduceIte]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
    have hsplit2 : (∑ i : ι, w i) ^ 2 =
        (∑ i : ι, w i ^ 2) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, w i * w j := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w i * w j) (Finset.mem_univ i), sq]
    linarith
  rw [hid, sub_nonneg]; exact sq_sum_le_two_mul_sum_sq_of_card_filter_le_two hw_card

private lemma isScaledDiagDominant_of_ostrowskiComparison_mulVec_nonneg {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, 0 ≤ A i i)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (hMd : 0 ≤ ostrowskiComparison A *ᵥ d) :
    IsScaledDiagDominant A := by
  refine ⟨hA, d, hd, (isSymmDiagDominant_diagonal_mul_diagonal_iff hd).mpr ⟨hA, fun i ↦ ?_⟩⟩
  have hi : 0 ≤ ∑ j : ι, ostrowskiComparison A i j * d j := hMd i
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ostrowskiComparison A i j * d j)
    (Finset.mem_univ i), ostrowskiComparison_apply_self, abs_of_nonneg (hdiag i)] at hi
  have hoff : (∑ j ∈ Finset.univ.erase i, ostrowskiComparison A i j * d j) =
      -∑ j ∈ Finset.univ.erase i, |A i j| * d j := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [ostrowskiComparison_apply_of_ne A (Finset.ne_of_mem_erase hj).symm, neg_mul]
  linarith

/-- **Ostrowski–Perron–Frobenius scaling lemma**: if `A : Matrix ι ι ℝ` is symmetric, has
nonnegative diagonal entries, and has positive semidefinite Ostrowski comparison matrix, then there
exists a strictly positive vector `d : ι → ℝ` with `0 ≤ ostrowskiComparison A *ᵥ d`, and hence `A`
is scaled diagonally dominant. -/
theorem IsSymm.isScaledDiagDominant_of_posSemidef_ostrowskiComparison {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, 0 ≤ A i i)
    (hM : (PaperLib.Matrix.ostrowskiComparison A).PosSemidef) :
    (∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ 0 ≤ PaperLib.Matrix.ostrowskiComparison A *ᵥ d) ∧
      IsScaledDiagDominant A := by
  classical
  let adj : ι → ι → Prop := fun i j ↦ i ≠ j ∧ A i j ≠ 0
  have hadj_symm : ∀ {i j : ι}, adj i j → adj j i := fun {i j} ⟨hij, haij⟩ ↦
    ⟨hij.symm, fun hji ↦ haij ((hA.apply j i).trans hji)⟩
  have hrtg_symm : ∀ {i j : ι}, Relation.ReflTransGen adj i j → Relation.ReflTransGen adj j i := by
    intro i j h; induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hadj_symm hbc)).trans ih
  let s : Setoid ι := ⟨Relation.ReflTransGen adj, ⟨fun _ ↦ .refl, hrtg_symm, fun h1 h2 ↦
    h1.trans h2⟩⟩
  let C : Quotient s → Type _ := fun c ↦ {i : ι // Quotient.mk s i = c}
  let Mc : ∀ c : Quotient s, Matrix (C c) (C c) ℝ := fun c ↦
    (PaperLib.Matrix.ostrowskiComparison A).submatrix Subtype.val Subtype.val
  have hex_comp : ∀ c : Quotient s,
      ∃ dc : C c → ℝ, (∀ x : C c, 0 < dc x) ∧ 0 ≤ Mc c *ᵥ dc := fun c ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep c
    have hZc : (Mc (Quotient.mk s a)).IsZMatrix := by
      rw [isZMatrix_iff]; intro x y hxy; change PaperLib.Matrix.ostrowskiComparison A x.1 y.1 ≤ 0
      simp [show x.1 ≠ y.1 from fun h ↦ hxy (Subtype.ext h)]
    have hbirr : (Mc (Quotient.mk s a)).IsBlockIrreducible := by
      rw [isBlockIrreducible_iff, isBlockReducible_iff]; refine ⟨⟨⟨a, rfl⟩⟩, ?_⟩
      rintro ⟨t, ⟨y₀, hy₀⟩, ht_nu, hzero⟩
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : C (Quotient.mk s a), x₀ ∉ t := by
        by_contra hall; push Not at hall; exact ht_nu (Finset.eq_univ_iff_forall.mpr hall)
      have hstep : ∀ {u v : ι}, Relation.ReflTransGen adj u v →
          ∀ (hu : Quotient.mk s u = Quotient.mk s a) (hv : Quotient.mk s v = Quotient.mk s a),
          (⟨u, hu⟩ : C (Quotient.mk s a)) ∈ t → (⟨v, hv⟩ : C (Quotient.mk s a)) ∉ t → False := by
        intro u v huv; induction huv with
        | refl => exact fun _ _ hu_in hu_out ↦ hu_out hu_in
        | @tail b w _ hbw_adj ih =>
          intro hu hw hu_in hw_out
          have hb : Quotient.mk s b = Quotient.mk s a :=
            (Quotient.sound (Relation.ReflTransGen.single hbw_adj)).trans hw
          by_cases hb_in : (⟨b, hb⟩ : C (Quotient.mk s a)) ∈ t
          · have h0 : PaperLib.Matrix.ostrowskiComparison A w b = 0 :=
              hzero ⟨w, hw⟩ hw_out ⟨b, hb⟩ hb_in
            rw [ostrowskiComparison_apply_of_ne A hbw_adj.1.symm, neg_eq_zero, abs_eq_zero] at h0
            exact (hadj_symm hbw_adj).2 h0
          · exact ih hu hb hu_in hb_in
      exact hstep (Quotient.exact (y₀.2.trans x₀.2.symm)) y₀.2 x₀.2 hy₀ hx₀
    let μ : ℝ := 1 + ∑ x : C (Quotient.mk s a), |A x.1 x.1|
    have hμ : ∀ x : C (Quotient.mk s a), Mc (Quotient.mk s a) x x < μ := fun x ↦ by
      have hle := Finset.single_le_sum (f := fun y : C (Quotient.mk s a) ↦ |A y.1 y.1|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
      have hdiag_eq : Mc (Quotient.mk s a) x x = |A x.1 x.1| := by
        change PaperLib.Matrix.ostrowskiComparison A x.1 x.1 = |A x.1 x.1|; simp
      linarith
    obtain ⟨ρ, -, dc, hdc_pos, heig⟩ :=
      (hbirr.isIrreducible_smul_one_sub hZc hμ).exists_mulVec_eq_smul
    have hMc_eig : Mc (Quotient.mk s a) *ᵥ dc = (μ - ρ) • dc := by
      ext x; have hx := congr_fun heig x
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hx ⊢; linarith
    have hquad_nn := (hM.submatrix Subtype.val).dotProduct_mulVec_nonneg dc
    rw [hMc_eig, star_trivial, dotProduct_smul, smul_eq_mul] at hquad_nn
    have hμρ : 0 ≤ μ - ρ := nonneg_of_mul_nonneg_left hquad_nn
      (Finset.sum_pos (fun x _ ↦ mul_pos (hdc_pos x) (hdc_pos x)) ⟨⟨a, rfl⟩, Finset.mem_univ _⟩)
    exact ⟨dc, hdc_pos, fun x ↦ by rw [hMc_eig]; exact mul_nonneg hμρ (hdc_pos x).le⟩
  choose dComp hdComp_pos hdComp_nn using hex_comp
  let d : ι → ℝ := fun i ↦ dComp (Quotient.mk s i) ⟨i, rfl⟩
  have hd_pos : ∀ i : ι, 0 < d i := fun i ↦ hdComp_pos (Quotient.mk s i) ⟨i, rfl⟩
  have hd_eq : ∀ (k : ι) (c : Quotient s) (hk : Quotient.mk s k = c), d k = dComp c ⟨k, hk⟩ := by
    rintro k _ rfl; rfl
  have hMd : 0 ≤ PaperLib.Matrix.ostrowskiComparison A *ᵥ d := fun i ↦ by
    let c : Quotient s := Quotient.mk s i
    have hsum_eq : (PaperLib.Matrix.ostrowskiComparison A *ᵥ d) i = (Mc c *ᵥ dComp c) ⟨i, rfl⟩ := by
      simp only [Matrix.mulVec, dotProduct, Mc, Matrix.submatrix_apply]
      rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (C c)).map
        ⟨Subtype.val, Subtype.val_injective⟩))]
      · rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [Function.Embedding.coeFn_mk, hd_eq x.1 c x.2]
      · intro k _ hk_not
        have hkc : Quotient.mk s k ≠ c := fun hkc ↦
          hk_not (Finset.mem_map.mpr ⟨⟨k, hkc⟩, Finset.mem_univ _, rfl⟩)
        have hik : i ≠ k := fun hik ↦ hkc (hik ▸ rfl)
        have haik : A i k = 0 := by
          by_contra hne0
          exact hkc (Quotient.sound (Relation.ReflTransGen.single ⟨hik, hne0⟩)).symm
        rw [ostrowskiComparison_apply_of_ne A hik, haik, abs_zero, neg_zero, zero_mul]
    rw [hsum_eq]; exact hdComp_nn c ⟨i, rfl⟩
  exact ⟨⟨d, hd_pos, hMd⟩,
    isScaledDiagDominant_of_ostrowskiComparison_mulVec_nonneg hA hdiag hd_pos hMd⟩
end OstrowskiPerronFrobenius

/-! ### 4. Boman–Chen–Parekh–Toledo theorem and cone structure -/

section BomanTheorem

section FactorWidthCone
/-- The zero matrix has factor width at most `k` for every `k : ℕ`. -/
theorem hasFactorWidthLE_zero_matrix {ι : Type*} (k : ℕ) : HasFactorWidthLE k (0 : Matrix ι ι ℝ) :=
  ⟨0, 0, by ext i j; simp, fun r ↦ Fin.elim0 r⟩

/-- Nonnegative scalar multiplication preserves `Matrix.HasFactorWidthLE k`. -/
theorem HasFactorWidthLE.smul {ι : Type*} {k : ℕ} {A : Matrix ι ι ℝ} (hA : HasFactorWidthLE k A)
    {c : ℝ} (hc : 0 ≤ c) : HasFactorWidthLE k (c • A) := by
  obtain ⟨m, V, rfl, hsupp⟩ := hA
  refine ⟨m, Real.sqrt c • V, ?_, fun r ↦ ?_⟩
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc]
  · have hsub : (Function.support fun i ↦ (Real.sqrt c • V) i r) ⊆
        Function.support fun i ↦ V i r := fun i hi ↦ by
      simp only [Function.mem_support, Matrix.smul_apply, smul_eq_mul] at hi ⊢
      exact right_ne_zero_of_mul hi
    exact ⟨(hsupp r).1.subset hsub, (Set.ncard_le_ncard hsub (hsupp r).1).trans (hsupp r).2⟩

/-- Matrix addition preserves `Matrix.HasFactorWidthLE k` via horizontal concatenation. -/
theorem HasFactorWidthLE.add {ι : Type*} {k : ℕ} {A B : Matrix ι ι ℝ} (hA : HasFactorWidthLE k A)
    (hB : HasFactorWidthLE k B) : HasFactorWidthLE k (A + B) := by
  obtain ⟨m₁, V₁, rfl, h₁⟩ := hA; obtain ⟨m₂, V₂, rfl, h₂⟩ := hB
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
  let V : Matrix ι (Fin (m₁ + m₂)) ℝ :=
    Matrix.of fun i r ↦ Sum.elim (fun r₁ ↦ V₁ i r₁) (fun r₂ ↦ V₂ i r₂) (e.symm r)
  refine ⟨m₁ + m₂, V, ?_, fun r ↦ ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply]
    symm; rw [e.symm.sum_comp (fun s ↦ Sum.elim (fun r₁ ↦ V₁ i r₁) (fun r₂ ↦ V₂ i r₂) s *
      Sum.elim (fun r₁ ↦ V₁ j r₁) (fun r₂ ↦ V₂ j r₂) s), Fintype.sum_sum_type]; simp
  · rcases hr : e.symm r with r₁ | r₂ <;> [simpa [V, hr] using h₁ r₁; simpa [V, hr] using h₂ r₂]

/-- Finite sums preserve `Matrix.HasFactorWidthLE k`. -/
theorem hasFactorWidthLE_sum {ι α : Type*} {k : ℕ} (s : Finset α) (f : α → Matrix ι ι ℝ)
    (hf : ∀ a ∈ s, HasFactorWidthLE k (f a)) : HasFactorWidthLE k (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFactorWidthLE_zero_matrix (ι := ι) k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Every matrix of factor width at most `k` on a finite index type is positive semidefinite. -/
theorem HasFactorWidthLE.posSemidef {ι : Type*} [Finite ι] {k : ℕ} {A : Matrix ι ι ℝ}
    (hA : HasFactorWidthLE k A) : A.PosSemidef := by
  let _ := Fintype.ofFinite ι
  obtain ⟨m, V, rfl, -⟩ := hA; rw [show Vᵀ = Vᴴ by ext r i; simp]
  exact Matrix.posSemidef_self_mul_conjTranspose V

/-- Every matrix of factor width at most `k` is symmetric. -/
theorem HasFactorWidthLE.isSymm {ι : Type*} {k : ℕ} {A : Matrix ι ι ℝ}
    (hA : HasFactorWidthLE k A) : A.IsSymm := by
  obtain ⟨m, V, rfl, -⟩ := hA
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Pointedness of `Matrix.HasFactorWidthLE k`: if both `A` and `-A` have factor width at most `k`,
then `A = 0`. -/
theorem HasFactorWidthLE.eq_zero_of_neg {ι : Type*} [Finite ι] {k : ℕ} {A : Matrix ι ι ℝ}
    (hA : HasFactorWidthLE k A) (hneg : HasFactorWidthLE k (-A)) : A = 0 := by
  let _ := Fintype.ofFinite ι
  have htr_le : (A * A).trace ≤ 0 := by
    have hnn := hA.posSemidef.trace_mul_nonneg hneg.posSemidef
    rw [Matrix.mul_neg, Matrix.trace_neg] at hnn; linarith
  have htr_eq : (A * A).trace = ∑ i : ι, ∑ j : ι, A i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hA.isSymm.apply j i, sq]
  rw [htr_eq] at htr_le; ext i j
  exact sq_eq_zero_iff.mp <| le_antisymm
    ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans htr_le)) (sq_nonneg _)

/-- Diagonal congruence `diagonal s * A * diagonal s` preserves `Matrix.HasFactorWidthLE k`. -/
theorem HasFactorWidthLE.diagonal_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix ι ι ℝ} (hA : HasFactorWidthLE k A) (s : ι → ℝ) :
    HasFactorWidthLE k (Matrix.diagonal s * A * Matrix.diagonal s) := by
  obtain ⟨m, V, rfl, hsupp⟩ := hA
  refine ⟨m, Matrix.diagonal s * V, ?_, fun r ↦ ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · have hsub : (Function.support fun i ↦ (Matrix.diagonal s * V) i r) ⊆
        Function.support fun i ↦ V i r := fun i hi ↦ by
      simp only [Function.mem_support, Matrix.diagonal_mul] at hi ⊢; exact right_ne_zero_of_mul hi
    exact ⟨(hsupp r).1.subset hsub, (Set.ncard_le_ncard hsub (hsupp r).1).trans (hsupp r).2⟩

private lemma hasFactorWidthLE_vecMulVec_of_support_subset_pair {ι : Type*} [Finite ι] (u : ι → ℝ)
    (i j : ι) (hu : Function.support u ⊆ ({i, j} : Set ι)) :
    HasFactorWidthLE 2 (Matrix.vecMulVec u u) :=
  hasFactorWidthLE_iff_ncard.mpr
    ⟨1, Matrix.of fun a _ ↦ u a, by ext a b; simp [Matrix.mul_apply, Matrix.vecMulVec_apply],
      fun _ ↦ (Set.ncard_le_ncard hu).trans
        ((Set.ncard_insert_le i {j}).trans_eq (by rw [Set.ncard_singleton]))⟩
end FactorWidthCone

section Equivalence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Every symmetric diagonally dominant real matrix has factor width at most `2`. -/
theorem IsSymmDiagDominant.hasFactorWidthLE_two {B : Matrix ι ι ℝ} (hB : IsSymmDiagDominant B) :
    HasFactorWidthLE 2 B := by
  let r : ι → ℝ := fun i ↦ B i i - ∑ j ∈ Finset.univ.erase i, |B i j|
  have hr : ∀ i : ι, 0 ≤ r i := fun i ↦ sub_nonneg.mpr (hB.2 i)
  let σ : ι → ι → ℝ := fun i j ↦ if 0 ≤ B i j then 1 else -1
  have hσ_sq : ∀ i j : ι, σ i j * σ i j = 1 := fun i j ↦ by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_abs : ∀ i j : ι, |B i j| * σ i j = B i j := fun i j ↦ by
    dsimp only [σ]; split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · push Not at h; rw [abs_of_neg h]; ring
  let e : ι → ι → ℝ := fun i k ↦ if k = i then 1 else 0
  let v : ι → ι → ι → ℝ := fun i j k ↦ (if k = i then 1 else 0) + σ i j * (if k = j then 1 else 0)
  have hrow_off : ∀ {a b : ι}, a ≠ b →
      (∑ j ∈ Finset.univ.erase a, |B a j| / 2 * (v a j a * v a j b)) = B a b / 2 :=
    fun {a b} hab ↦ by
      rw [Finset.sum_eq_single b]
      · simp only [v, ↓reduceIte, hab, mul_zero, add_zero, hab.symm, zero_add, mul_one, one_mul]
        rw [div_mul_eq_mul_div, hσ_abs a b]
      · intro j _ hjb; simp [v, hab.symm, Ne.symm hjb]
      · intro hb_not; exact (hb_not (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)).elim
  have hB_eq : B = (∑ i : ι, r i • Matrix.vecMulVec (e i) (e i)) +
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (|B i j| / 2) • Matrix.vecMulVec (v i j) (v i j) := by
    ext p q
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    rcases eq_or_ne p q with rfl | hpq
    · have hdiag1 : (∑ i : ι, r i * (e i p * e i p)) = r p := by
        rw [Finset.sum_eq_single p]; · simp [e]
        · intro i _ hip; simp [e, Ne.symm hip]
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      have hdiag2 : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |B i j| / 2 * (v i j p * v i j p)) =
          ∑ j ∈ Finset.univ.erase p, |B p j| := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun i ↦ ∑ j ∈ Finset.univ.erase i, |B i j| / 2 * (v i j p * v i j p))
          (Finset.mem_univ p)]
        have hp_row : (∑ j ∈ Finset.univ.erase p, |B p j| / 2 * (v p j p * v p j p)) =
            ∑ j ∈ Finset.univ.erase p, |B p j| / 2 :=
          Finset.sum_congr rfl fun j hj ↦ by simp [v, (Finset.ne_of_mem_erase hj).symm]
        have hp_other : (∑ i ∈ Finset.univ.erase p,
              ∑ j ∈ Finset.univ.erase i, |B i j| / 2 * (v i j p * v i j p)) =
            ∑ i ∈ Finset.univ.erase p, |B p i| / 2 :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hip : i ≠ p := Finset.ne_of_mem_erase hi
            rw [Finset.sum_eq_single p]
            · simp only [v, hip.symm, ↓reduceIte, zero_add, mul_one]
              rw [← mul_assoc, mul_assoc (|B i p| / 2), hσ_sq i p, mul_one, hB.1.apply p i]
            · intro j _ hjp; simp [v, hip.symm, Ne.symm hjp]
            · intro hp_not; exact (hp_not (Finset.mem_erase.mpr ⟨hip.symm, Finset.mem_univ p⟩)).elim
        rw [hp_row, hp_other, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdiag1, hdiag2]; dsimp only [r]; ring
    · have hoff1 : (∑ i : ι, r i * (e i p * e i q)) = 0 := Finset.sum_eq_zero fun i _ ↦ by
        rcases eq_or_ne p i with rfl | hip <;> [simp [e, hpq.symm]; simp [e, hip]]
      have hoff2 : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |B i j| / 2 * (v i j p * v i j q)) =
          B p q := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun i ↦ ∑ j ∈ Finset.univ.erase i, |B i j| / 2 * (v i j p * v i j q))
          (Finset.mem_univ p), ← Finset.add_sum_erase (Finset.univ.erase p)
          (fun i ↦ ∑ j ∈ Finset.univ.erase i, |B i j| / 2 * (v i j p * v i j q))
          (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        have hq_row : (∑ j ∈ Finset.univ.erase q, |B q j| / 2 * (v q j p * v q j q)) =
            B p q / 2 := by
          simp_rw [mul_comm (v q _ p) (v q _ q)]; rw [hrow_off hpq.symm, hB.1.apply p q]
        have hrest : (∑ i ∈ (Finset.univ.erase p).erase q,
              ∑ j ∈ Finset.univ.erase i, |B i j| / 2 * (v i j p * v i j q)) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
            have hip : p ≠ i := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 h.symm
            have hiq : q ≠ i := fun h ↦ (Finset.mem_erase.mp hi).1 h.symm
            rcases eq_or_ne p j with rfl | hjp <;> [simp [v, hiq, hpq.symm]; simp [v, hip, hjp]]
        rw [hrow_off hpq, hq_row, hrest]; ring
      rw [hoff1, hoff2, zero_add]
  rw [hB_eq]
  refine HasFactorWidthLE.add
    (hasFactorWidthLE_sum Finset.univ _ fun i _ ↦
      (hasFactorWidthLE_vecMulVec_of_support_subset_pair (e i) i i fun x hx ↦ ?_).smul (hr i))
    (hasFactorWidthLE_sum Finset.univ _ fun i _ ↦
      hasFactorWidthLE_sum (Finset.univ.erase i) _ fun j _ ↦
        (hasFactorWidthLE_vecMulVec_of_support_subset_pair (v i j) i j fun x hx ↦ ?_).smul
          (div_nonneg (abs_nonneg _) zero_le_two))
  · rcases eq_or_ne x i with rfl | hxi; · simp
    · exfalso; apply hx; simp [e, hxi]
  · rcases eq_or_ne x i with rfl | hxi; · simp
    · rcases eq_or_ne x j with rfl | hxj; · simp
      · exfalso; apply hx; simp [v, hxi, hxj]

/-- **Boman–Chen–Parekh–Toledo theorem**: a real square matrix is symmetric scaled diagonally
dominant if and only if it has factor width at most `2`. -/
theorem isScaledDiagDominant_iff_hasFactorWidthLE_two {A : Matrix ι ι ℝ} :
    IsScaledDiagDominant A ↔ HasFactorWidthLE 2 A := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · obtain ⟨-, d, hd, hDAD⟩ := hA
    have hfw := hDAD.hasFactorWidthLE_two.diagonal_mul_diagonal fun i ↦ (d i)⁻¹
    have hcongr : Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Matrix.diagonal d * A * Matrix.diagonal d) *
        Matrix.diagonal (fun i ↦ (d i)⁻¹) = A := by
      ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      calc (d i)⁻¹ * (d i * A i j * d j) * (d j)⁻¹
          = ((d i)⁻¹ * d i) * A i j * (d j * (d j)⁻¹) := by ring
        _ = A i j := by
          rw [inv_mul_cancel₀ (hd i).ne', mul_inv_cancel₀ (hd j).ne', one_mul, mul_one]
    rwa [hcongr] at hfw
  · obtain ⟨hdiag, hM⟩ := hA.diag_nonneg_and_posSemidef_ostrowskiComparison
    exact (PaperLib.Matrix.IsSymm.isScaledDiagDominant_of_posSemidef_ostrowskiComparison
      hA.isSymm hdiag hM).2

/-- The zero matrix is scaled diagonally dominant. -/
theorem isScaledDiagDominant_zero : IsScaledDiagDominant (0 : Matrix ι ι ℝ) :=
  isSymmDiagDominant_zero.isScaledDiagDominant

/-- Nonnegative scalar multiplication preserves `PaperLib.Matrix.IsScaledDiagDominant`. -/
theorem IsScaledDiagDominant.smul {A : Matrix ι ι ℝ} (hA : IsScaledDiagDominant A) {c : ℝ}
    (hc : 0 ≤ c) : IsScaledDiagDominant (c • A) :=
  isScaledDiagDominant_iff_hasFactorWidthLE_two.mpr
    ((isScaledDiagDominant_iff_hasFactorWidthLE_two.mp hA).smul hc)

/-- Matrix addition preserves `PaperLib.Matrix.IsScaledDiagDominant`. -/
theorem IsScaledDiagDominant.add {A B : Matrix ι ι ℝ} (hA : IsScaledDiagDominant A)
    (hB : IsScaledDiagDominant B) : IsScaledDiagDominant (A + B) :=
  isScaledDiagDominant_iff_hasFactorWidthLE_two.mpr
    ((isScaledDiagDominant_iff_hasFactorWidthLE_two.mp hA).add
      (isScaledDiagDominant_iff_hasFactorWidthLE_two.mp hB))

/-- Pointedness of `PaperLib.Matrix.IsScaledDiagDominant`: if both `A` and `-A` are scaled
diagonally dominant, then `A = 0`. -/
theorem IsScaledDiagDominant.eq_zero_of_neg {A : Matrix ι ι ℝ} (hA : IsScaledDiagDominant A)
    (hneg : IsScaledDiagDominant (-A)) : A = 0 :=
  (isScaledDiagDominant_iff_hasFactorWidthLE_two.mp hA).eq_zero_of_neg
    (isScaledDiagDominant_iff_hasFactorWidthLE_two.mp hneg)

/-- The identity matrix is scaled diagonally dominant. -/
theorem isScaledDiagDominant_one : IsScaledDiagDominant (1 : Matrix ι ι ℝ) :=
  isSymmDiagDominant_one.isScaledDiagDominant
end Equivalence

section CoordPairSum
private lemma exists_lt_pair_superset_of_card_le_two {n : ℕ} (hn : 2 ≤ n) {s : Finset (Fin n)}
    (hs : s.card ≤ 2) : ∃ i j : Fin n, i < j ∧ s ⊆ ({i, j} : Finset (Fin n)) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ < i₁ := by change (0 : ℕ) < 1; omega
  rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2) with h0 | h1 | h2
  · obtain rfl := Finset.card_eq_zero.mp h0; exact ⟨i₀, i₁, hi₀₁, Finset.empty_subset _⟩
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    by_cases hp : p = i₀
    · rw [hp]; exact ⟨i₀, i₁, hi₀₁, Finset.singleton_subset_iff.mpr (by simp)⟩
    · exact ⟨i₀, p, Nat.pos_of_ne_zero fun hval ↦ hp (Fin.ext hval),
        Finset.singleton_subset_iff.mpr (by simp)⟩
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp h2
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact ⟨p, q, hlt, Finset.Subset.refl _⟩
    · exact ⟨q, p, hgt, fun x hx ↦ by
        simpa [Finset.mem_insert, Finset.mem_singleton, or_comm] using hx⟩

private lemma hasFactorWidthLE_two_coordPairSelector_conj {n : ℕ} (i j : Fin n)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosSemidef) :
    HasFactorWidthLE 2 ((coordPairSelector i j)ᵀ * P * coordPairSelector i j) := by
  open scoped MatrixOrder in
  let U : Matrix (Fin 2) (Fin 2) ℝ := CFC.sqrt P
  have hU_symm : Uᵀ = U :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).isHermitian
  have hUU : U * Uᵀ = P := by rw [hU_symm]; exact CFC.sqrt_mul_sqrt_self P hP.nonneg
  let W : Matrix (Fin n) (Fin 2) ℝ := (coordPairSelector i j)ᵀ * U
  refine hasFactorWidthLE_iff_ncard.mpr ⟨2, W, ?_, fun r ↦ ?_⟩
  · rw [← hUU]; simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  · have hsub : Function.support (fun q ↦ W q r) ⊆ ({i, j} : Set (Fin n)) := fun q hq ↦ by
      simp only [Function.mem_support, W, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply, coordPairSelector_apply] at hq
      rcases eq_or_ne q i with rfl | hqi; · simp
      · rcases eq_or_ne q j with rfl | hqj; · simp
        · exfalso; apply hq; simp [hqi, hqj]
    exact (Set.ncard_le_ncard hsub).trans
      ((Set.ncard_insert_le i {j}).trans_eq (by rw [Set.ncard_singleton]))

/-- **Principal-pair sum characterization of `SDD_n`** for `2 ≤ n`: a matrix
`A : Matrix (Fin n) (Fin n) ℝ` is scaled diagonally dominant if and only if it is a sum of lifted
`2 × 2` positive semidefinite matrices `(coordPairSelector i j)ᵀ * M i j * coordPairSelector i j`
over all strict coordinate pairs `i < j`. -/
theorem isScaledDiagDominant_iff_exists_coordPairSelector_sum {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} :
    IsScaledDiagDominant A ↔
      ∃ M : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i j, i < j → (M i j).PosSemidef) ∧
          A = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            (coordPairSelector i j)ᵀ * M i j * coordPairSelector i j := by
  rw [isScaledDiagDominant_iff_hasFactorWidthLE_two]
  refine ⟨fun hA ↦ ?_, ?_⟩
  · obtain ⟨m, V, rfl, hsupp⟩ := hasFactorWidthLE_iff_card_filter.mp hA
    choose idxI idxJ hlt hsub using fun r : Fin m ↦
      exists_lt_pair_superset_of_card_le_two hn (hsupp r)
    let u : Fin m → Fin 2 → ℝ := fun r a ↦ if a = 0 then V (idxI r) r else V (idxJ r) r
    let M : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
      ∑ r : Fin m, if i = idxI r ∧ j = idxJ r then Matrix.vecMulVec (u r) (u r) else 0
    have hM_psd : ∀ i j : Fin n, i < j → (M i j).PosSemidef := fun i j _ ↦ by
      classical
      dsimp only [M]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | insert r s hr ih =>
        rw [Finset.sum_insert hr]; refine Matrix.PosSemidef.add ?_ ih; split_ifs
        · simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (u r)
        · exact Matrix.PosSemidef.zero
    refine ⟨M, hM_psd, ?_⟩
    have hcol : ∀ r : Fin m,
        (coordPairSelector (idxI r) (idxJ r))ᵀ * Matrix.vecMulVec (u r) (u r) *
          coordPairSelector (idxI r) (idxJ r) =
          Matrix.vecMulVec (fun q ↦ V q r) (fun q ↦ V q r) := fun r ↦ by
      have hvec : ∀ q : Fin n,
          ∑ a : Fin 2, coordPairSelector (idxI r) (idxJ r) a q * u r a = V q r := fun q ↦ by
        rw [Fin.sum_univ_two]
        have hij : idxI r ≠ idxJ r := (hlt r).ne
        rcases eq_or_ne q (idxI r) with rfl | hqi; · simp [u, hij]
        · rcases eq_or_ne q (idxJ r) with rfl | hqj; · simp [u, hij.symm]
          · have hVq0 : V q r = 0 := by
              by_contra hne0
              have hmem := hsub r (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne0⟩)
              simp [hqi, hqj] at hmem
            simp [u, hqi, hqj, hVq0]
      ext p q; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
      calc (∑ b : Fin 2, (∑ a : Fin 2, coordPairSelector (idxI r) (idxJ r) a p *
            (u r a * u r b)) * coordPairSelector (idxI r) (idxJ r) b q)
          = (∑ a : Fin 2, coordPairSelector (idxI r) (idxJ r) a p * u r a) *
              (∑ b : Fin 2, coordPairSelector (idxI r) (idxJ r) b q * u r b) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
              rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = V p r * V q r := by rw [hvec p, hvec q]
    rw [show V * Vᵀ = ∑ r : Fin m, Matrix.vecMulVec (fun q ↦ V q r) (fun q ↦ V q r) by
      ext p q; simp [Matrix.mul_apply, Matrix.sum_apply]; rfl]
    calc (∑ r : Fin m, Matrix.vecMulVec (fun q ↦ V q r) (fun q ↦ V q r))
        = ∑ r : Fin m, ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            (coordPairSelector i j)ᵀ *
              (if i = idxI r ∧ j = idxJ r then Matrix.vecMulVec (u r) (u r) else 0) *
              coordPairSelector i j :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [← hcol r]; symm; rw [Finset.sum_eq_single (idxI r)]
            · rw [Finset.sum_eq_single (idxJ r)]
              · simp
              · intro j _ hj; simp [hj]
              · intro hj_not
                exact (hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt r⟩)).elim
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
            · intro hi_not; exact (hi_not (Finset.mem_univ _)).elim
      _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            (coordPairSelector i j)ᵀ * M i j * coordPairSelector i j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [M, Matrix.mul_sum, Matrix.sum_mul]
  · rintro ⟨M, hM, rfl⟩
    exact hasFactorWidthLE_sum Finset.univ _ fun i _ ↦
      hasFactorWidthLE_sum (Finset.univ.filter (i < ·)) _ fun j hj ↦
        hasFactorWidthLE_two_coordPairSelector_conj i j (hM i j (Finset.mem_filter.mp hj).2)
end CoordPairSum
end BomanTheorem

/-! ### 5. Sharpness and strict separation witnesses -/

section Witnesses
/-- At `n = 1`, the sum of lifted `2 × 2` blocks over all strict coordinate pairs `i < j` in
`Fin 1` is empty and therefore equals `0`. -/
theorem coordPairSelector_sum_fin_one_eq_zero (M : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ i : Fin 1, ∑ j ∈ Finset.univ.filter (i < ·),
      (coordPairSelector i j)ᵀ * M i j * coordPairSelector i j) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  fin_cases i; fin_cases j; exact (lt_irrefl (0 : Fin 1) (Finset.mem_filter.mp hj).2).elim

/-- Sharpness of `2 ≤ n` in the principal-pair sum characterization: on `Fin 1`, the `1 × 1`
identity matrix `(1 : Matrix (Fin 1) (Fin 1) ℝ)` belongs to `DD_1`, `SDD_1`, and `𝓕𝓦_2^1`, but
cannot be written as a sum over strict pairs `i < j`. -/
theorem not_exists_coordPairSelector_sum_one_fin_one :
    IsSymmDiagDominant (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      IsScaledDiagDominant (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      HasFactorWidthLE 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ¬ ∃ M : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ,
        (1 : Matrix (Fin 1) (Fin 1) ℝ) = ∑ i : Fin 1, ∑ j ∈ Finset.univ.filter (i < ·),
          (coordPairSelector i j)ᵀ * M i j * coordPairSelector i j := by
  refine ⟨isSymmDiagDominant_one, isScaledDiagDominant_one,
    isScaledDiagDominant_iff_hasFactorWidthLE_two.mp isScaledDiagDominant_one, ?_⟩
  rintro ⟨M, hEq⟩; rw [coordPairSelector_sum_fin_one_eq_zero M] at hEq
  exact one_ne_zero (show (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 0 by rw [hEq]; rfl)

/-- Strict separation `DD_2 ⊂ SDD_2`: the matrix `![![1, 2], ![2, 4]]` is scaled diagonally dominant
(via `D = diag(2, 1)`), but is not symmetric diagonally dominant. -/
theorem isScaledDiagDominant_and_not_isSymmDiagDominant_fin_two :
    IsScaledDiagDominant (Matrix.of ![![(1 : ℝ), 2], ![2, 4]]) ∧
      ¬ IsSymmDiagDominant (Matrix.of ![![(1 : ℝ), 2], ![2, 4]]) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, 4]]
  have hsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hd : ∀ i : Fin 2, 0 < ![(2 : ℝ), 1] i := Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  refine ⟨⟨hsymm, ![(2 : ℝ), 1], hd, (isSymmDiagDominant_diagonal_mul_diagonal_iff hd).mpr
    ⟨hsymm, Fin.forall_fin_two.mpr ⟨by rw [h0]; norm_num [A], by rw [h1]; norm_num [A]⟩⟩⟩,
    fun hdd ↦ by have h := hdd.2 0; rw [h0] at h; norm_num [A] at h⟩

/-- Existential witness for the strictness of `DD_2 ⊂ SDD_2`. -/
theorem exists_isScaledDiagDominant_and_not_isSymmDiagDominant_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsScaledDiagDominant A ∧ ¬ IsSymmDiagDominant A :=
  ⟨Matrix.of ![![(1 : ℝ), 2], ![2, 4]], isScaledDiagDominant_and_not_isSymmDiagDominant_fin_two⟩

/-- The `3 × 3` all-ones matrix is not scaled diagonally dominant. -/
theorem not_isScaledDiagDominant_ones_fin_three :
    ¬ IsScaledDiagDominant (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) := by
  intro hJ
  obtain ⟨d, hd, hMd⟩ := hJ.exists_pos_ostrowskiComparison_mulVec_nonneg
  have h0 := hMd 0; have h1 := hMd 1; have h2 := hMd 2
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    ostrowskiComparison_apply, Matrix.of_apply, abs_one] at h0 h1 h2
  norm_num [Fin.ext_iff] at h0 h1 h2; linarith [hd 0, hd 1, hd 2]

/-- Strict separation `SDD_3 ⊂ PSD_3`: the `3 × 3` all-ones matrix is positive semidefinite, yet
is not scaled diagonally dominant. -/
theorem posSemidef_and_not_isScaledDiagDominant_ones_fin_three :
    (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)).PosSemidef ∧
      ¬ IsScaledDiagDominant (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) := by
  refine ⟨?_, not_isScaledDiagDominant_ones_fin_three⟩
  rw [show (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) =
      Matrix.vecMulVec (fun _ : Fin 3 ↦ (1 : ℝ)) (star fun _ : Fin 3 ↦ (1 : ℝ)) by
    ext i j; simp [Matrix.vecMulVec_apply]]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Existential witness for the strictness of `SDD_3 ⊂ PSD_3`. -/
theorem exists_posSemidef_and_not_isScaledDiagDominant_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.PosSemidef ∧ ¬ IsScaledDiagDominant A :=
  ⟨Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ), posSemidef_and_not_isScaledDiagDominant_ones_fin_three⟩
end Witnesses
end PaperLib.Matrix
