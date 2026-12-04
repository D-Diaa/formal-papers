/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Edge-Deletion Weighted Energy of Complete Equipartite Graphs

This module analyzes the degree-based weighted adjacency spectrum and weighted energy of the
edge-deleted complete equipartite graph `completeEquipartiteMinusEdge t p` ($K_{p,\dots,p} - e$)
for $t \ge 3$ parts of size $p \ge 2$ and any symmetric degree weight function
$\phi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$.

Applying `Matrix.charpoly_blockEquitableMatrix` twice reduces the nontrivial spectrum to a
$5 \times 5$ equitable quotient matrix `multipartiteMinusEdgeQuotientFive`, which splits along
$W_- \oplus W_+$ into `multipartiteMinusEdgeTwoByTwo` and `multipartiteMinusEdgeThreeByThree`
(isospectral to the real symmetric matrix `symmMultipartiteMinusEdgeThreeByThree`). From this we
derive an explicit cubic spectral-energy lower bound, a master energy-increase criterion, and two
unconditional strict energy-increase theorems: the Akbari–Ghorbani–Oboudi theorem for ordinary
graph energy and the inverse sum indeg ($ISI$) weighted energy-increase theorem for
$(t - 1) p \ge 6$.

## Main declarations

- **Equitable quotient blocks and symmetrization**:
  `SimpleGraph.multipartiteMinusEdgeQuotientFive`,
  `SimpleGraph.multipartiteMinusEdgeQuotientFive_def`,
  `SimpleGraph.multipartiteMinusEdgeTwoByTwo`, `SimpleGraph.multipartiteMinusEdgeTwoByTwo_def`,
  `SimpleGraph.multipartiteMinusEdgeThreeByThree`,
  `SimpleGraph.multipartiteMinusEdgeThreeByThree_def`,
  `SimpleGraph.symmMultipartiteMinusEdgeThreeByThree`,
  `SimpleGraph.symmMultipartiteMinusEdgeThreeByThree_def`,
  `SimpleGraph.isSymm_symmMultipartiteMinusEdgeThreeByThree`,
  `SimpleGraph.isHermitian_symmMultipartiteMinusEdgeThreeByThree`,
  `SimpleGraph.charpoly_multipartiteMinusEdgeThreeByThree_eq_symm`,
  `SimpleGraph.charpoly_multipartiteMinusEdgeTwoByTwo`,
  `SimpleGraph.charpolyEnergy_multipartiteMinusEdgeTwoByTwo`,
  `SimpleGraph.charpoly_multipartiteMinusEdgeQuotientFive`.
- **Full spectrum and weighted energy of $K_{p,\dots,p} - e$**:
  `SimpleGraph.charpoly_weightedAdjMatrix_completeEquipartiteMinusEdge`,
  `SimpleGraph.weightedEnergy_completeEquipartiteMinusEdge`.
- **Cubic formula, energy lower bound, and master energy-increase criterion**:
  `SimpleGraph.charpoly_multipartiteMinusEdgeThreeByThree`,
  `SimpleGraph.two_mul_sub_trace_lt_charpolyEnergy_multipartiteMinusEdgeThreeByThree`,
  `SimpleGraph.weightedEnergy_completeEquipartiteGraph_lt_minusEdge_of_eval_neg`.
- **Unconditional edge-deletion energy-increase theorems**:
  `SimpleGraph.energy_completeEquipartiteGraph_lt_minusEdge`,
  `SimpleGraph.weightedEnergy_completeEquipartiteGraph_lt_minusEdge_isiWeight`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Five-Cell Equitable Quotient and $W_- \oplus W_+$ Block Decomposition -/

section QuotientMatrices

/-- The `5 × 5` equitable quotient matrix arising from the weighted adjacency matrix of
`completeEquipartiteMinusEdge t p` with endpoint-incident weight `a` and regular weight `b`. -/
def multipartiteMinusEdgeQuotientFive (t p : ℕ) (a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 3 | 1, 2 => a * ((p - 1 : ℕ) : ℝ)
    | 0, 4 | 1, 4 => a * ((t - 2 : ℕ) : ℝ) * (p : ℝ)
    | 2, 1 | 3, 0 | 4, 0 | 4, 1 => a
    | 2, 3 | 3, 2 | 4, 2 | 4, 3 => b * ((p - 1 : ℕ) : ℝ)
    | 2, 4 | 3, 4 => b * ((t - 2 : ℕ) : ℝ) * (p : ℝ)
    | 4, 4 => b * ((t - 3 : ℕ) : ℝ) * (p : ℝ)
    | _, _ => 0

/-- Definitional expansion of `SimpleGraph.multipartiteMinusEdgeQuotientFive`. -/
theorem multipartiteMinusEdgeQuotientFive_def (t p : ℕ) (a b : ℝ) :
    multipartiteMinusEdgeQuotientFive t p a b = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 3 | 1, 2 => a * ((p - 1 : ℕ) : ℝ)
      | 0, 4 | 1, 4 => a * ((t - 2 : ℕ) : ℝ) * (p : ℝ)
      | 2, 1 | 3, 0 | 4, 0 | 4, 1 => a
      | 2, 3 | 3, 2 | 4, 2 | 4, 3 => b * ((p - 1 : ℕ) : ℝ)
      | 2, 4 | 3, 4 => b * ((t - 2 : ℕ) : ℝ) * (p : ℝ)
      | 4, 4 => b * ((t - 3 : ℕ) : ℝ) * (p : ℝ)
      | _, _ => 0 := rfl

/-- The `2 × 2` antisymmetric quotient block of `multipartiteMinusEdgeQuotientFive`, given by
`Matrix.twoByTwoZeroDiag (-a * (p - 1)) (-a) (-b * (p - 1))`. -/
def multipartiteMinusEdgeTwoByTwo (p : ℕ) (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.twoByTwoZeroDiag (-a * ((p - 1 : ℕ) : ℝ)) (-a) (-b * ((p - 1 : ℕ) : ℝ))

/-- Definitional expansion of `SimpleGraph.multipartiteMinusEdgeTwoByTwo`. -/
theorem multipartiteMinusEdgeTwoByTwo_def (p : ℕ) (a b : ℝ) :
    multipartiteMinusEdgeTwoByTwo p a b =
      Matrix.twoByTwoZeroDiag (-a * ((p - 1 : ℕ) : ℝ)) (-a) (-b * ((p - 1 : ℕ) : ℝ)) := rfl

/-- The `3 × 3` symmetric-subspace quotient block of `multipartiteMinusEdgeQuotientFive`. -/
def multipartiteMinusEdgeThreeByThree (t p : ℕ) (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 1 => a * ((p - 1 : ℕ) : ℝ) | 0, 2 => a * ((t - 2 : ℕ) : ℝ) * (p : ℝ)
    | 1, 0 => a | 1, 1 => b * ((p - 1 : ℕ) : ℝ) | 1, 2 => b * ((t - 2 : ℕ) : ℝ) * (p : ℝ)
    | 2, 0 => 2 * a | 2, 1 => 2 * b * ((p - 1 : ℕ) : ℝ)
    | 2, 2 => b * ((t - 3 : ℕ) : ℝ) * (p : ℝ) | _, _ => 0

/-- Definitional expansion of `SimpleGraph.multipartiteMinusEdgeThreeByThree`. -/
theorem multipartiteMinusEdgeThreeByThree_def (t p : ℕ) (a b : ℝ) :
    multipartiteMinusEdgeThreeByThree t p a b = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 1 => a * ((p - 1 : ℕ) : ℝ) | 0, 2 => a * ((t - 2 : ℕ) : ℝ) * (p : ℝ)
      | 1, 0 => a | 1, 1 => b * ((p - 1 : ℕ) : ℝ) | 1, 2 => b * ((t - 2 : ℕ) : ℝ) * (p : ℝ)
      | 2, 0 => 2 * a | 2, 1 => 2 * b * ((p - 1 : ℕ) : ℝ)
      | 2, 2 => b * ((t - 3 : ℕ) : ℝ) * (p : ℝ) | _, _ => 0 := rfl

/-- The real symmetric `3 × 3` matrix diagonally similar to `multipartiteMinusEdgeThreeByThree`
via `diag(√2, √(2 (p - 1)), √((t - 2) p))`. -/
noncomputable def symmMultipartiteMinusEdgeThreeByThree (t p : ℕ) (a b : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 1 | 1, 0 => a * Real.sqrt ((p - 1 : ℕ) : ℝ)
    | 0, 2 | 2, 0 => a * Real.sqrt (2 * ((t - 2 : ℕ) : ℝ) * (p : ℝ))
    | 1, 1 => b * ((p - 1 : ℕ) : ℝ)
    | 1, 2 | 2, 1 => b * Real.sqrt (2 * ((p - 1 : ℕ) : ℝ) * ((t - 2 : ℕ) : ℝ) * (p : ℝ))
    | 2, 2 => b * ((t - 3 : ℕ) : ℝ) * (p : ℝ) | _, _ => 0

/-- Definitional expansion of `SimpleGraph.symmMultipartiteMinusEdgeThreeByThree`. -/
theorem symmMultipartiteMinusEdgeThreeByThree_def (t p : ℕ) (a b : ℝ) :
    symmMultipartiteMinusEdgeThreeByThree t p a b = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 1 | 1, 0 => a * Real.sqrt ((p - 1 : ℕ) : ℝ)
      | 0, 2 | 2, 0 => a * Real.sqrt (2 * ((t - 2 : ℕ) : ℝ) * (p : ℝ))
      | 1, 1 => b * ((p - 1 : ℕ) : ℝ)
      | 1, 2 | 2, 1 => b * Real.sqrt (2 * ((p - 1 : ℕ) : ℝ) * ((t - 2 : ℕ) : ℝ) * (p : ℝ))
      | 2, 2 => b * ((t - 3 : ℕ) : ℝ) * (p : ℝ) | _, _ => 0 := rfl

/-- `symmMultipartiteMinusEdgeThreeByThree t p a b` is symmetric. -/
@[simp]
theorem isSymm_symmMultipartiteMinusEdgeThreeByThree (t p : ℕ) (a b : ℝ) :
    (symmMultipartiteMinusEdgeThreeByThree t p a b).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `symmMultipartiteMinusEdgeThreeByThree t p a b` is real Hermitian. -/
theorem isHermitian_symmMultipartiteMinusEdgeThreeByThree (t p : ℕ) (a b : ℝ) :
    (symmMultipartiteMinusEdgeThreeByThree t p a b).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmMultipartiteMinusEdgeThreeByThree t p a b)

/-- The `3 × 3` quotient block `multipartiteMinusEdgeThreeByThree t p a b` has the same
characteristic polynomial as the real symmetric matrix
`symmMultipartiteMinusEdgeThreeByThree t p a b`. -/
theorem charpoly_multipartiteMinusEdgeThreeByThree_eq_symm (t p : ℕ) (a b : ℝ) :
    (multipartiteMinusEdgeThreeByThree t p a b).charpoly =
      (symmMultipartiteMinusEdgeThreeByThree t p a b).charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    multipartiteMinusEdgeThreeByThree_def, symmMultipartiteMinusEdgeThreeByThree_def,
    Matrix.of_apply, map_zero, sub_zero]
  set P1 : ℝ := ((p - 1 : ℕ) : ℝ)
  set T2P : ℝ := ((t - 2 : ℕ) : ℝ) * (p : ℝ)
  have hP1 : 0 ≤ P1 := Nat.cast_nonneg (p - 1)
  have hsq1 : Real.sqrt P1 * Real.sqrt P1 = P1 := Real.mul_self_sqrt hP1
  have hsq2 : Real.sqrt (2 * T2P) * Real.sqrt (2 * T2P) = 2 * T2P :=
    Real.mul_self_sqrt (by positivity)
  have hsq3 : Real.sqrt (2 * P1 * T2P) * Real.sqrt (2 * P1 * T2P) = 2 * P1 * T2P :=
    Real.mul_self_sqrt (by positivity)
  have hprod : Real.sqrt P1 * Real.sqrt (2 * P1 * T2P) * Real.sqrt (2 * T2P) = 2 * P1 * T2P := by
    rw [mul_right_comm, ← Real.sqrt_mul hP1, show P1 * (2 * T2P) = 2 * P1 * T2P by ring,
      mul_comm, hsq3]
  have hc1 : Polynomial.C (a * Real.sqrt P1) * Polynomial.C (a * Real.sqrt P1) =
      Polynomial.C (a * P1) * Polynomial.C a := by
    simp only [← map_mul]; congr 1; linear_combination a ^ 2 * hsq1
  have hc2 : Polynomial.C (a * Real.sqrt (2 * T2P)) * Polynomial.C (a * Real.sqrt (2 * T2P)) =
      Polynomial.C (a * ((t - 2 : ℕ) : ℝ) * (p : ℝ)) * Polynomial.C (2 * a) := by
    simp only [← map_mul]; congr 1; simp only [T2P] at hsq2 ⊢; linear_combination a ^ 2 * hsq2
  have hc3 : Polynomial.C (b * Real.sqrt (2 * P1 * T2P)) *
      Polynomial.C (b * Real.sqrt (2 * P1 * T2P)) =
      Polynomial.C (b * ((t - 2 : ℕ) : ℝ) * (p : ℝ)) * Polynomial.C (2 * b * P1) := by
    simp only [← map_mul]; congr 1; simp only [T2P] at hsq3 ⊢; linear_combination b ^ 2 * hsq3
  have hc4 : Polynomial.C (a * Real.sqrt P1) * Polynomial.C (b * Real.sqrt (2 * P1 * T2P)) *
      Polynomial.C (a * Real.sqrt (2 * T2P)) =
      Polynomial.C (a * P1) * Polynomial.C (b * ((t - 2 : ℕ) : ℝ) * (p : ℝ)) *
        Polynomial.C (2 * a) := by
    simp only [← map_mul]; congr 1; simp only [T2P] at hprod ⊢; linear_combination a ^ 2 * b * hprod
  have hc5 : Polynomial.C (a * Real.sqrt P1) * Polynomial.C (b * Real.sqrt (2 * P1 * T2P)) *
      Polynomial.C (a * Real.sqrt (2 * T2P)) =
      Polynomial.C (a * ((t - 2 : ℕ) : ℝ) * (p : ℝ)) * Polynomial.C a *
        Polynomial.C (2 * b * P1) := by
    simp only [← map_mul]; congr 1; simp only [T2P] at hprod ⊢; linear_combination a ^ 2 * b * hprod
  rw [show 2 * P1 * ((t - 2 : ℕ) : ℝ) * (p : ℝ) = 2 * P1 * T2P by simp [T2P]; ring,
    show 2 * ((t - 2 : ℕ) : ℝ) * (p : ℝ) = 2 * T2P by simp [T2P]; ring]
  linear_combination
    (Polynomial.X - Polynomial.C (b * ((t - 3 : ℕ) : ℝ) * (p : ℝ))) * hc1 +
    (Polynomial.X - Polynomial.C (b * P1)) * hc2 + Polynomial.X * hc3 + hc4 + hc5

/-- Explicit characteristic polynomial of `multipartiteMinusEdgeTwoByTwo p a b`. -/
theorem charpoly_multipartiteMinusEdgeTwoByTwo (p : ℕ) (a b : ℝ) :
    (multipartiteMinusEdgeTwoByTwo p a b).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (b * ((p - 1 : ℕ) : ℝ)) * Polynomial.X -
        Polynomial.C (a ^ 2 * ((p - 1 : ℕ) : ℝ)) := by
  rw [multipartiteMinusEdgeTwoByTwo_def, Matrix.charpoly_twoByTwoZeroDiag]
  have h1 : Polynomial.C (-b * ((p - 1 : ℕ) : ℝ)) = -Polynomial.C (b * ((p - 1 : ℕ) : ℝ)) := by
    rw [← map_neg]; congr 1; ring
  have h2 : (-a * ((p - 1 : ℕ) : ℝ)) * (-a) = a ^ 2 * ((p - 1 : ℕ) : ℝ) := by ring
  rw [h1, h2]; ring

/-- For `2 ≤ p` and `a ≠ 0`, the characteristic-polynomial energy of
`multipartiteMinusEdgeTwoByTwo p a b` equals
`√((b * (p - 1)) ^ 2 + 4 * a ^ 2 * (p - 1))`. -/
theorem charpolyEnergy_multipartiteMinusEdgeTwoByTwo {p : ℕ} (hp : 2 ≤ p) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) :
    (multipartiteMinusEdgeTwoByTwo p a b).charpolyEnergy =
      Real.sqrt ((b * ((p - 1 : ℕ) : ℝ)) ^ 2 + 4 * a ^ 2 * ((p - 1 : ℕ) : ℝ)) := by
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
  have hbc : 0 < (-a * ((p - 1 : ℕ) : ℝ)) * (-a) := by nlinarith [sq_pos_of_ne_zero ha]
  rw [multipartiteMinusEdgeTwoByTwo_def, Matrix.charpolyEnergy_twoByTwoZeroDiag hbc]
  congr 1; ring

private lemma quotientFive_mulVec (t p : ℕ) (a b : ℝ) (x : Fin 5 → ℝ) :
    (multipartiteMinusEdgeQuotientFive t p a b *ᵥ x) 0 =
      a * ((p - 1 : ℕ) : ℝ) * x 3 + a * ((t - 2 : ℕ) : ℝ) * (p : ℝ) * x 4 ∧
    (multipartiteMinusEdgeQuotientFive t p a b *ᵥ x) 1 =
      a * ((p - 1 : ℕ) : ℝ) * x 2 + a * ((t - 2 : ℕ) : ℝ) * (p : ℝ) * x 4 ∧
    (multipartiteMinusEdgeQuotientFive t p a b *ᵥ x) 2 =
      a * x 1 + b * ((p - 1 : ℕ) : ℝ) * x 3 + b * ((t - 2 : ℕ) : ℝ) * (p : ℝ) * x 4 ∧
    (multipartiteMinusEdgeQuotientFive t p a b *ᵥ x) 3 =
      a * x 0 + b * ((p - 1 : ℕ) : ℝ) * x 2 + b * ((t - 2 : ℕ) : ℝ) * (p : ℝ) * x 4 ∧
    (multipartiteMinusEdgeQuotientFive t p a b *ᵥ x) 4 =
      a * x 0 + a * x 1 + b * ((p - 1 : ℕ) : ℝ) * x 2 + b * ((p - 1 : ℕ) : ℝ) * x 3 +
        b * ((t - 3 : ℕ) : ℝ) * (p : ℝ) * x 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        multipartiteMinusEdgeQuotientFive_def, Matrix.of_apply]
      norm_num

private def quotientFiveAntiSubspace : Submodule ℝ (Fin 5 → ℝ) where
  carrier := {x | x 1 = -x 0 ∧ x 3 = -x 2 ∧ x 4 = 0}
  add_mem' hx hy := ⟨by simp [hx.1, hy.1]; ring, by simp [hx.2.1, hy.2.1]; ring,
    by simp [hx.2.2, hy.2.2]⟩
  zero_mem' := ⟨by simp, by simp, rfl⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩

private def quotientFiveSymmSubspace : Submodule ℝ (Fin 5 → ℝ) where
  carrier := {x | x 1 = x 0 ∧ x 3 = x 2}
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩

private lemma isCompl_quotientFiveSubspaces :
    IsCompl quotientFiveAntiSubspace quotientFiveSymmSubspace := by
  constructor
  · rw [Submodule.disjoint_def]; intro x hA hS; ext i; fin_cases i
    · exact show x 0 = 0 by linarith [hA.1, hS.1]
    · exact show x 1 = 0 by linarith [hA.1, hS.1]
    · exact show x 2 = 0 by linarith [hA.2.1, hS.2]
    · exact show x 3 = 0 by linarith [hA.2.1, hS.2]
    · exact hA.2.2
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    let y : Fin 5 → ℝ := fun i ↦ match i.val with
      | 0 => (x 0 - x 1) / 2 | 1 => (x 1 - x 0) / 2
      | 2 => (x 2 - x 3) / 2 | 3 => (x 3 - x 2) / 2 | _ => 0
    let z : Fin 5 → ℝ := fun i ↦ match i.val with
      | 0 | 1 => (x 0 + x 1) / 2 | 2 | 3 => (x 2 + x 3) / 2 | _ => x 4
    have hy : y ∈ quotientFiveAntiSubspace := by
      refine ⟨?_, ?_, rfl⟩ <;> · simp only [y]; norm_num; ring
    have hz : z ∈ quotientFiveSymmSubspace := ⟨by simp [z], by simp [z]⟩
    have hxy : x = y + z := by
      ext i; fin_cases i <;> simp only [Pi.add_apply, y, z] <;> norm_num <;> ring
    rw [hxy]; exact Submodule.add_mem_sup hy hz

private def quotientFiveAntiEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] quotientFiveAntiSubspace where
  toFun y := ⟨fun i ↦ match i.val with
      | 0 => y 0 | 1 => -y 0 | 2 => y 1 | 3 => -y 1 | _ => 0, ⟨rfl, rfl, rfl⟩⟩
  invFun x i := match i.val with | 0 => x.1 0 | _ => x.1 2
  map_add' _ _ := by
    apply Subtype.ext; funext i
    fin_cases i <;> simp only [Submodule.coe_add, Pi.add_apply] <;> ring
  map_smul' _ _ := by
    apply Subtype.ext; funext i
    fin_cases i <;>
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  left_inv _ := by funext i; fin_cases i <;> rfl
  right_inv x := by
    apply Subtype.ext; funext i
    fin_cases i <;> first | rfl | exact x.2.1.symm | exact x.2.2.1.symm | exact x.2.2.2.symm

private def quotientFiveSymmEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] quotientFiveSymmSubspace where
  toFun y := ⟨fun i ↦ match i.val with
      | 0 | 1 => y 0 | 2 | 3 => y 1 | _ => y 2, ⟨rfl, rfl⟩⟩
  invFun x i := match i.val with | 0 => x.1 0 | 1 => x.1 2 | _ => x.1 4
  map_add' _ _ := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  map_smul' _ _ := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  left_inv _ := by funext i; fin_cases i <;> rfl
  right_inv x := by
    apply Subtype.ext; funext i; fin_cases i <;> first | rfl | exact x.2.1.symm | exact x.2.2.symm

/-- The `5 × 5` equitable quotient characteristic polynomial factors along the $W_- \oplus W_+$
decomposition into the `2 × 2` antisymmetric and `3 × 3` symmetric quotient blocks. -/
theorem charpoly_multipartiteMinusEdgeQuotientFive (t p : ℕ) (a b : ℝ) :
    (multipartiteMinusEdgeQuotientFive t p a b).charpoly =
      (multipartiteMinusEdgeTwoByTwo p a b).charpoly *
        (multipartiteMinusEdgeThreeByThree t p a b).charpoly := by
  let Q := multipartiteMinusEdgeQuotientFive t p a b
  let M2 := multipartiteMinusEdgeTwoByTwo p a b
  let M3 := multipartiteMinusEdgeThreeByThree t p a b
  have hAInv : ∀ x ∈ quotientFiveAntiSubspace, Q.mulVecLin x ∈ quotientFiveAntiSubspace := by
    rintro x ⟨h1, h3, h4⟩
    obtain ⟨r0, r1, r2, r3, r4⟩ := quotientFive_mulVec t p a b x
    exact ⟨by simp only [Q, Matrix.mulVecLin_apply, r0, r1, h3, h4]; ring,
      by simp only [Q, Matrix.mulVecLin_apply, r2, r3, h1, h3, h4]; ring,
      by simp only [Q, Matrix.mulVecLin_apply, r4, h1, h3, h4]; ring⟩
  have hSInv : ∀ x ∈ quotientFiveSymmSubspace, Q.mulVecLin x ∈ quotientFiveSymmSubspace := by
    rintro x ⟨h1, h3⟩
    obtain ⟨r0, r1, r2, r3, _⟩ := quotientFive_mulVec t p a b x
    exact ⟨by simp only [Q, Matrix.mulVecLin_apply, r0, r1, h3],
      by simp only [Q, Matrix.mulVecLin_apply, r2, r3, h1, h3]⟩
  have hfactor :
      Q.charpoly =
        (Q.mulVecLin.restrict hAInv).charpoly * (Q.mulVecLin.restrict hSInv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin Q]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant Q.mulVecLin
      isCompl_quotientFiveSubspaces hAInv hSInv
  have hAnti : (Q.mulVecLin.restrict hAInv).charpoly = M2.charpoly := by
    have hconj : quotientFiveAntiEquiv.conj M2.mulVecLin = Q.mulVecLin.restrict hAInv := by
      apply LinearMap.ext; rintro ⟨x, h1, h3, h4⟩; apply Subtype.ext; funext i
      obtain ⟨r0, r1, r2, r3, r4⟩ := quotientFive_mulVec t p a b x
      fin_cases i
      · change (M2 *ᵥ fun j : Fin 2 ↦ match j.val with | 0 => x 0 | _ => x 2) 0 = (Q *ᵥ x) 0
        rw [r0, h3, h4]; simp [M2, multipartiteMinusEdgeTwoByTwo_def, Matrix.mulVec, dotProduct]
      · change -(M2 *ᵥ fun j : Fin 2 ↦ match j.val with | 0 => x 0 | _ => x 2) 0 = (Q *ᵥ x) 1
        rw [r1, h4]; simp [M2, multipartiteMinusEdgeTwoByTwo_def, Matrix.mulVec, dotProduct]
      · change (M2 *ᵥ fun j : Fin 2 ↦ match j.val with | 0 => x 0 | _ => x 2) 1 = (Q *ᵥ x) 2
        rw [r2, h1, h3, h4]; simp [M2, multipartiteMinusEdgeTwoByTwo_def, Matrix.mulVec, dotProduct]
      · change -(M2 *ᵥ fun j : Fin 2 ↦ match j.val with | 0 => x 0 | _ => x 2) 1 = (Q *ᵥ x) 3
        rw [r3, h4]; simp [M2, multipartiteMinusEdgeTwoByTwo_def, Matrix.mulVec, dotProduct]; ring
      · change (0 : ℝ) = (Q *ᵥ x) 4; rw [r4, h1, h3, h4]; ring
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin]
  have hSymm : (Q.mulVecLin.restrict hSInv).charpoly = M3.charpoly := by
    have hconj : quotientFiveSymmEquiv.conj M3.mulVecLin = Q.mulVecLin.restrict hSInv := by
      apply LinearMap.ext; rintro ⟨x, h1, h3⟩; apply Subtype.ext; funext i
      obtain ⟨r0, r1, r2, r3, r4⟩ := quotientFive_mulVec t p a b x
      let v : Fin 3 → ℝ := fun j ↦ match j.val with | 0 => x 0 | 1 => x 2 | _ => x 4
      have hv : (M3 *ᵥ v) 0 =
            a * ((p - 1 : ℕ) : ℝ) * x 2 + a * ((t - 2 : ℕ) : ℝ) * (p : ℝ) * x 4 ∧
          (M3 *ᵥ v) 1 =
            a * x 0 + b * ((p - 1 : ℕ) : ℝ) * x 2 + b * ((t - 2 : ℕ) : ℝ) * (p : ℝ) * x 4 ∧
          (M3 *ᵥ v) 2 =
            2 * a * x 0 + 2 * b * ((p - 1 : ℕ) : ℝ) * x 2 +
              b * ((t - 3 : ℕ) : ℝ) * (p : ℝ) * x 4 := by
        refine ⟨?_, ?_, ?_⟩ <;>
          · simp only [M3, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
              multipartiteMinusEdgeThreeByThree_def, Matrix.of_apply]; norm_num
      fin_cases i
      · change (M3 *ᵥ v) 0 = (Q *ᵥ x) 0; rw [hv.1, r0, h3]
      · change (M3 *ᵥ v) 0 = (Q *ᵥ x) 1; rw [hv.1, r1]
      · change (M3 *ᵥ v) 1 = (Q *ᵥ x) 2; rw [hv.2.1, r2, h1, h3]
      · change (M3 *ᵥ v) 1 = (Q *ᵥ x) 3; rw [hv.2.1, r3]
      · change (M3 *ᵥ v) 2 = (Q *ᵥ x) 4; rw [hv.2.2, r4, h1, h3]; ring
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin]
  rw [hfactor, hAnti, hSymm]

end QuotientMatrices

/-! ### 2. Full Weighted Spectrum and Energy of `completeEquipartiteMinusEdge t p` -/

section FullGraphSpectrum

private def minusEdgeBlockSize (t p : ℕ) : (Fin 4 ⊕ Fin (t - 2)) → ℕ
  | Sum.inl i => if i.val < 2 then 1 else p - 1
  | Sum.inr _ => p

private lemma minusEdgeBlockSize_pos {t p : ℕ} (hp : 2 ≤ p) (i : Fin 4 ⊕ Fin (t - 2)) :
    1 ≤ minusEdgeBlockSize t p i := by
  cases i with
  | inl j => simp only [minusEdgeBlockSize]; split_ifs <;> omega
  | inr _ => simp only [minusEdgeBlockSize]; omega

private def minusEdgeInterBlock (t : ℕ) (a b : ℝ) :
    Matrix (Fin 4 ⊕ Fin (t - 2)) (Fin 4 ⊕ Fin (t - 2)) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | Sum.inl i, Sum.inl j =>
      match i.val, j.val with
      | 0, 3 | 3, 0 | 1, 2 | 2, 1 => a
      | 2, 3 | 3, 2 => b
      | _, _ => 0
    | Sum.inl i, Sum.inr _ | Sum.inr _, Sum.inl i => if i.val < 2 then a else b
    | Sum.inr k, Sum.inr k' => if k = k' then 0 else b

private def minusEdgeBlockEquiv {t p : ℕ} (ht : 3 ≤ t) (hp : 2 ≤ p) :
    (Σ i : Fin 4 ⊕ Fin (t - 2), Fin (minusEdgeBlockSize t p i)) ≃ Fin t × Fin p where
  toFun
    | ⟨Sum.inl 0, _⟩ => (⟨0, by omega⟩, ⟨0, by omega⟩)
    | ⟨Sum.inl 1, _⟩ => (⟨1, by omega⟩, ⟨0, by omega⟩)
    | ⟨Sum.inl 2, j⟩ =>
      (⟨0, by omega⟩, ⟨j.val + 1, by have := j.isLt; simp [minusEdgeBlockSize] at this; omega⟩)
    | ⟨Sum.inl 3, j⟩ =>
      (⟨1, by omega⟩, ⟨j.val + 1, by have := j.isLt; simp [minusEdgeBlockSize] at this; omega⟩)
    | ⟨Sum.inr k, j⟩ => (⟨k.val + 2, by omega⟩, j)
  invFun u :=
    if h0 : u.1.val = 0 then
      if h2 : u.2.val = 0 then ⟨Sum.inl 0, ⟨0, by simp [minusEdgeBlockSize]⟩⟩
      else ⟨Sum.inl 2, ⟨u.2.val - 1, by simp [minusEdgeBlockSize]; omega⟩⟩
    else if h1 : u.1.val = 1 then
      if h2 : u.2.val = 0 then ⟨Sum.inl 1, ⟨0, by simp [minusEdgeBlockSize]⟩⟩
      else ⟨Sum.inl 3, ⟨u.2.val - 1, by simp [minusEdgeBlockSize]; omega⟩⟩
    else
      ⟨Sum.inr ⟨u.1.val - 2, by omega⟩, u.2⟩
  left_inv x := by
    rcases x with ⟨i, j⟩
    cases i with
    | inl r =>
      fin_cases r
      · have hj : j.val < 1 := by simpa [minusEdgeBlockSize] using j.isLt
        simp only [↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨rfl, Fin.ext (show 0 = j.val by omega)⟩
      · have hj : j.val < 1 := by simpa [minusEdgeBlockSize] using j.isLt
        simp only [Nat.one_ne_zero, ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨rfl, Fin.ext (show 0 = j.val by omega)⟩
      · simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨rfl, Fin.ext rfl⟩
      · simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨rfl, Fin.ext rfl⟩
    | inr k =>
      have h1 : k.val + 2 ≠ 1 := by omega
      simp [h1]
  right_inv u := by
    rcases u with ⟨i, j⟩
    by_cases h0 : i.val = 0
    · by_cases hj : j.val = 0
      · simp [h0, hj, Prod.ext_iff, Fin.ext_iff]
      · simp only [h0, hj, ↓reduceDIte]
        exact Prod.ext (Fin.ext h0.symm) (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)))
    · by_cases h1 : i.val = 1
      · by_cases hj : j.val = 0
        · simp [h1, hj, Prod.ext_iff, Fin.ext_iff]
        · simp only [h1, hj, ↓reduceDIte]
          exact Prod.ext (Fin.ext h1.symm) (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)))
      · simp only [h0, h1, ↓reduceDIte]
        exact Prod.ext (Fin.ext (Nat.sub_add_cancel (by omega : 2 ≤ i.val))) rfl

private lemma minusEdgeBlockEquiv_degree {t p : ℕ} (ht : 3 ≤ t) (hp : 2 ≤ p)
    (x : Σ i : Fin 4 ⊕ Fin (t - 2), Fin (minusEdgeBlockSize t p i)) :
    (completeEquipartiteMinusEdge t p).degree (minusEdgeBlockEquiv ht hp x) =
      match x.1 with
      | Sum.inl 0 | Sum.inl 1 => (t - 1) * p - 1
      | _ => (t - 1) * p := by
  have ht2 : 2 ≤ t := by omega
  have hp1 : 1 ≤ p := by omega
  rcases x with ⟨i, j⟩
  cases i with
  | inl r =>
    fin_cases r
    · exact degree_completeEquipartiteMinusEdge_fst_endpoint ht2 hp1
    · exact degree_completeEquipartiteMinusEdge_snd_endpoint ht2 hp1
    · exact degree_completeEquipartiteMinusEdge_of_ne ht2 hp1
        (by simp [minusEdgeBlockEquiv, Prod.ext_iff, Fin.ext_iff])
        (by simp [minusEdgeBlockEquiv, Prod.ext_iff, Fin.ext_iff])
    · exact degree_completeEquipartiteMinusEdge_of_ne ht2 hp1
        (by simp [minusEdgeBlockEquiv, Prod.ext_iff, Fin.ext_iff])
        (by simp [minusEdgeBlockEquiv, Prod.ext_iff, Fin.ext_iff])
  | inr k =>
    exact degree_completeEquipartiteMinusEdge_of_ne ht2 hp1
      (by simp [minusEdgeBlockEquiv, Prod.ext_iff, Fin.ext_iff])
      (by simp [minusEdgeBlockEquiv, Prod.ext_iff, Fin.ext_iff])

private lemma reindex_blockEquitableMatrix_eq_weightedAdjMatrix {t p : ℕ}
    (ht : 3 ≤ t) (hp : 2 ≤ p) (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    Matrix.reindex (minusEdgeBlockEquiv ht hp) (minusEdgeBlockEquiv ht hp)
        (Matrix.blockEquitableMatrix (minusEdgeBlockSize t p) (fun _ ↦ 0)
          (minusEdgeInterBlock t
            (φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))
            (φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)))) =
      (completeEquipartiteMinusEdge t p).weightedAdjMatrix φ := by
  set a := φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)
  set b := φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)
  apply Matrix.ext; intro u v
  obtain ⟨⟨ix, jx⟩, rfl⟩ := (minusEdgeBlockEquiv ht hp).surjective u
  obtain ⟨⟨iy, jy⟩, rfl⟩ := (minusEdgeBlockEquiv ht hp).surjective v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, weightedAdjMatrix_apply,
    minusEdgeBlockEquiv_degree ht hp ⟨ix, jx⟩, minusEdgeBlockEquiv_degree ht hp ⟨iy, jy⟩,
    Matrix.blockEquitableMatrix_apply]
  cases ix with
  | inl rx =>
    cases iy with
    | inl ry =>
      fin_cases rx <;> fin_cases ry <;>
        (dsimp [minusEdgeInterBlock];
          simp [minusEdgeBlockEquiv, completeEquipartiteMinusEdge_adj, a, b, hφ, Fin.ext_iff])
    | inr ky =>
      fin_cases rx <;>
        (dsimp [minusEdgeInterBlock];
          simp [minusEdgeBlockEquiv, completeEquipartiteMinusEdge_adj, a, b, Fin.ext_iff])
  | inr kx =>
    cases iy with
    | inl ry =>
      fin_cases ry <;>
        (dsimp [minusEdgeInterBlock];
          simp [minusEdgeBlockEquiv, completeEquipartiteMinusEdge_adj, a, b, hφ, Fin.ext_iff])
    | inr ky =>
      by_cases hkk : kx = ky
      · subst hkk; simp [minusEdgeBlockEquiv, completeEquipartiteMinusEdge_adj]
      · have hne : (⟨Sum.inr kx, jx⟩ :
            Σ i : Fin 4 ⊕ Fin (t - 2), Fin (minusEdgeBlockSize t p i)) ≠ ⟨Sum.inr ky, jy⟩ :=
          fun h ↦ hkk (Sum.inr.inj (congrArg Sigma.fst h))
        dsimp [minusEdgeInterBlock]
        simp [hne, hkk, Fin.val_ne_of_ne hkk, minusEdgeBlockEquiv,
          completeEquipartiteMinusEdge_adj, b, Fin.ext_iff]

private def quotientFiveBlockSize (t : ℕ) (i : Fin 5) : ℕ :=
  if i.val = 4 then t - 2 else 1

private def quotientFiveDiag (p : ℕ) (b : ℝ) (i : Fin 5) : ℝ :=
  if i.val = 4 then (p : ℝ) * b else 0

private def quotientFiveInter (p : ℕ) (a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 3 | 1, 2 => a * ((p - 1 : ℕ) : ℝ) | 0, 4 | 1, 4 => a * (p : ℝ)
    | 2, 1 | 3, 0 | 4, 0 | 4, 1 => a | 2, 3 | 3, 2 | 4, 2 | 4, 3 => b * ((p - 1 : ℕ) : ℝ)
    | 2, 4 | 3, 4 => b * (p : ℝ) | _, _ => 0

private def quotientFiveBlockEquiv (t : ℕ) :
    (Σ i : Fin 5, Fin (quotientFiveBlockSize t i)) ≃ Fin 4 ⊕ Fin (t - 2) where
  toFun
    | ⟨⟨0, _⟩, _⟩ => Sum.inl 0 | ⟨⟨1, _⟩, _⟩ => Sum.inl 1 | ⟨⟨2, _⟩, _⟩ => Sum.inl 2
    | ⟨⟨3, _⟩, _⟩ => Sum.inl 3 | ⟨⟨4, _⟩, k⟩ => Sum.inr k
  invFun
    | Sum.inl 0 => ⟨⟨0, by decide⟩, ⟨0, by simp [quotientFiveBlockSize]⟩⟩
    | Sum.inl 1 => ⟨⟨1, by decide⟩, ⟨0, by simp [quotientFiveBlockSize]⟩⟩
    | Sum.inl 2 => ⟨⟨2, by decide⟩, ⟨0, by simp [quotientFiveBlockSize]⟩⟩
    | Sum.inl 3 => ⟨⟨3, by decide⟩, ⟨0, by simp [quotientFiveBlockSize]⟩⟩
    | Sum.inr k => ⟨⟨4, by decide⟩, k⟩
  left_inv := fun ⟨i, j⟩ ↦ by
    fin_cases i <;>
      first
      | rfl
      | (dsimp only; exact Sigma.ext rfl (heq_of_eq (Fin.ext (show 0 = j.val by
          have := j.isLt; simp [quotientFiveBlockSize] at this; omega))))
  right_inv u := by cases u with | inl i => fin_cases i <;> rfl | inr _ => rfl

private lemma charpoly_minusEdgeQuotient {t p : ℕ} (ht : 3 ≤ t) (a b : ℝ) :
    (Matrix.blockEquitableQuotient (minusEdgeBlockSize t p) (fun _ ↦ 0)
        (minusEdgeInterBlock t a b)).charpoly =
      (multipartiteMinusEdgeQuotientFive t p a b).charpoly *
        (Polynomial.X + Polynomial.C ((p : ℝ) * b)) ^ (t - 3) := by
  have hp' : ∀ i : Fin 5, 1 ≤ quotientFiveBlockSize t i := fun i ↦ by
    fin_cases i <;> simp [quotientFiveBlockSize]; omega
  have hre :
      Matrix.reindex (quotientFiveBlockEquiv t) (quotientFiveBlockEquiv t)
          (Matrix.blockEquitableMatrix (quotientFiveBlockSize t) (quotientFiveDiag p b)
            (quotientFiveInter p a b)) =
        Matrix.blockEquitableQuotient (minusEdgeBlockSize t p) (fun _ ↦ 0)
          (minusEdgeInterBlock t a b) := by
    apply Matrix.ext; intro u v
    obtain ⟨⟨i, j⟩, rfl⟩ := (quotientFiveBlockEquiv t).surjective u
    obtain ⟨⟨i', j'⟩, rfl⟩ := (quotientFiveBlockEquiv t).surjective v
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.blockEquitableMatrix_apply,
      Matrix.blockEquitableQuotient_apply]
    fin_cases i <;> fin_cases i' <;>
      dsimp [quotientFiveBlockEquiv, quotientFiveDiag, quotientFiveInter,
        minusEdgeBlockSize, minusEdgeInterBlock] <;>
      first
      | (simp; done)
      | (norm_num; ring1)
      | (change Fin (t - 2) at j j'
         by_cases hjj : j = j'
         · subst hjj; simp
         · have hne : (⟨4, j⟩ : Σ i : Fin 5, Fin (quotientFiveBlockSize t i)) ≠ ⟨4, j'⟩ :=
             fun h ↦ hjj (eq_of_heq (Sigma.mk.inj h).2)
           simp [hjj, hne])
  have hquot :
      Matrix.blockEquitableQuotient (quotientFiveBlockSize t) (quotientFiveDiag p b)
          (quotientFiveInter p a b) =
        multipartiteMinusEdgeQuotientFive t p a b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.blockEquitableQuotient_apply, multipartiteMinusEdgeQuotientFive_def,
        quotientFiveBlockSize, quotientFiveDiag, quotientFiveInter, Matrix.of_apply] <;>
      norm_num <;>
      first | ring1 | (rw [Nat.sub_sub]; ring)
  rw [← hre, Matrix.charpoly_reindex, Matrix.charpoly_blockEquitableMatrix _ hp', hquot,
    Fin.prod_univ_five]
  simp only [quotientFiveBlockSize, quotientFiveDiag]
  norm_num
  left
  rw [Nat.sub_sub]

/-- **Weighted characteristic polynomial factorization of $K_{p,\dots,p} - e$**: for `3 ≤ t`,
`2 ≤ p`, and any symmetric degree weight `φ`, the characteristic polynomial of
`(completeEquipartiteMinusEdge t p).weightedAdjMatrix φ` factors into `X ^ (t * p - t - 2)`,
`(X + C (p * b)) ^ (t - 3)`, the `2 × 2` antisymmetric block, and the `3 × 3` symmetric block,
where `a = φ ((t - 1) * p - 1) ((t - 1) * p)` and `b = φ ((t - 1) * p) ((t - 1) * p)`. -/
theorem charpoly_weightedAdjMatrix_completeEquipartiteMinusEdge {t p : ℕ}
    (ht : 3 ≤ t) (hp : 2 ≤ p) (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    ((completeEquipartiteMinusEdge t p).weightedAdjMatrix φ).charpoly =
      Polynomial.X ^ (t * p - t - 2) *
        (Polynomial.X +
          Polynomial.C ((p : ℝ) * φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))) ^
          (t - 3) *
        (multipartiteMinusEdgeTwoByTwo p
          (φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))
          (φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))).charpoly *
        (multipartiteMinusEdgeThreeByThree t p
          (φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))
          (φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))).charpoly := by
  set a := φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)
  set b := φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)
  rw [← reindex_blockEquitableMatrix_eq_weightedAdjMatrix ht hp φ hφ, Matrix.charpoly_reindex,
    Matrix.charpoly_blockEquitableMatrix _ (minusEdgeBlockSize_pos hp),
    charpoly_minusEdgeQuotient ht a b, charpoly_multipartiteMinusEdgeQuotientFive t p a b]
  have hprod :
      ∏ i : Fin 4 ⊕ Fin (t - 2), (Polynomial.X + Polynomial.C (0 : ℝ)) ^
          (minusEdgeBlockSize t p i - 1) =
        Polynomial.X ^ (t * p - t - 2) := by
    simp only [map_zero, add_zero, Fintype.prod_sum_type, Fin.prod_univ_four, minusEdgeBlockSize,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
    norm_num
    congr 1
    have htp : t + 2 ≤ t * p := by nlinarith
    have htp1 : t ≤ t * p := by omega
    have htp2 : 2 ≤ t * p - t := by omega
    zify [ht, hp, show 2 ≤ t by omega, show 1 ≤ p by omega, show 1 ≤ p - 1 by omega, htp1, htp2]
    ring
  rw [hprod]; ring

/-- **Exact weighted energy decomposition of $K_{p,\dots,p} - e$**: for `3 ≤ t`, `2 ≤ p`, and any
symmetric degree weight `φ` with positive edge weights `a = φ ((t - 1) * p - 1) ((t - 1) * p) > 0`
and `b = φ ((t - 1) * p) ((t - 1) * p) > 0`, the weighted energy of
`completeEquipartiteMinusEdge t p` equals the sum of the `(t - 3)` repeated eigenvalues `p * b`,
the `2 × 2` block energy `√((b * (p - 1)) ^ 2 + 4 * a ^ 2 * (p - 1))`, and the `3 × 3` block
energy. -/
theorem weightedEnergy_completeEquipartiteMinusEdge {t p : ℕ} (ht : 3 ≤ t) (hp : 2 ≤ p)
    (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x)
    (ha : 0 < φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))
    (hb : 0 < φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)) :
    (completeEquipartiteMinusEdge t p).degreeWeightedEnergy φ =
      ((t - 3 : ℕ) : ℝ) * (p : ℝ) * φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ) +
        Real.sqrt
          ((φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) ^ 2 +
            4 * φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ) ^ 2 *
              ((p - 1 : ℕ) : ℝ)) +
        (multipartiteMinusEdgeThreeByThree t p
          (φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))
          (φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))).charpolyEnergy := by
  set a := φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)
  set b := φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)
  have hcp := charpoly_weightedAdjMatrix_completeEquipartiteMinusEdge ht hp φ hφ
  have h1 : Polynomial.X ^ (t * p - t - 2) ≠ (0 : ℝ[X]) :=
    (Polynomial.monic_X_pow (t * p - t - 2)).ne_zero
  have h2 : (Polynomial.X + Polynomial.C ((p : ℝ) * b)) ^ (t - 3) ≠ (0 : ℝ[X]) :=
    ((Polynomial.monic_X_add_C ((p : ℝ) * b)).pow (t - 3)).ne_zero
  have h3 : (multipartiteMinusEdgeTwoByTwo p a b).charpoly ≠ (0 : ℝ[X]) :=
    (multipartiteMinusEdgeTwoByTwo p a b).charpoly_monic.ne_zero
  have h4 : (multipartiteMinusEdgeThreeByThree t p a b).charpoly ≠ (0 : ℝ[X]) :=
    (multipartiteMinusEdgeThreeByThree t p a b).charpoly_monic.ne_zero
  have hzero : (((Polynomial.X : ℝ[X]) ^ (t * p - t - 2)).roots.map abs).sum = 0 := by
    rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.sum_nsmul]; simp
  rw [degreeWeightedEnergy_def,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul (mul_ne_zero (mul_ne_zero h1 h2) h3) h4 hcp,
    Matrix.sum_abs_roots_mul (mul_ne_zero h1 h2) h3,
    Matrix.sum_abs_roots_mul h1 h2, hzero, zero_add,
    Matrix.sum_map_abs_roots_X_add_C_pow,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg p) hb.le),
    ← Matrix.charpolyEnergy_def (multipartiteMinusEdgeTwoByTwo p a b),
    ← Matrix.charpolyEnergy_def (multipartiteMinusEdgeThreeByThree t p a b),
    charpolyEnergy_multipartiteMinusEdgeTwoByTwo hp ha.ne' b]
  ring

end FullGraphSpectrum

/-! ### 3. Cubic Formula, Spectral-Energy Lower Bound, and Master Criterion -/

section CubicLowerBound

/-- Explicit expanded cubic characteristic polynomial of `multipartiteMinusEdgeThreeByThree t p a b`
for `3 ≤ t` and `1 ≤ p`. -/
theorem charpoly_multipartiteMinusEdgeThreeByThree {t p : ℕ} (ht : 3 ≤ t) (hp : 1 ≤ p)
    (a b : ℝ) :
    (multipartiteMinusEdgeThreeByThree t p a b).charpoly =
      Polynomial.X ^ 3 -
        Polynomial.C (b * (((t - 2 : ℕ) : ℝ) * (p : ℝ) - 1)) * Polynomial.X ^ 2 -
        Polynomial.C
          (a ^ 2 * ((p - 1 : ℕ) : ℝ) +
            2 * a ^ 2 * ((t - 2 : ℕ) : ℝ) * (p : ℝ) +
            b ^ 2 * ((p - 1 : ℕ) : ℝ) * ((t - 1 : ℕ) : ℝ) * (p : ℝ)) * Polynomial.X -
        Polynomial.C
          (a ^ 2 * b * ((p - 1 : ℕ) : ℝ) * ((t - 1 : ℕ) : ℝ) * (p : ℝ)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    multipartiteMinusEdgeThreeByThree_def, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    map_zero, sub_zero]
  have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ t)]; norm_num
  have ht2 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ t)]; norm_num
  have ht3 : ((t - 3 : ℕ) : ℝ) = (t : ℝ) - 3 := by rw [Nat.cast_sub ht]; norm_num
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp]; norm_num
  simp only [ht1, ht2, ht3, hp1, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]; ring

/-- **Cubic spectral-energy lower bound**: for `3 ≤ t`, `2 ≤ p`, `0 < a`, `0 < b`, and any
`x ≥ 0` where `(multipartiteMinusEdgeThreeByThree t p a b).charpoly.eval x < 0`, the energy
satisfies
`2 * x - b * ((t - 2) * p - 1) < (multipartiteMinusEdgeThreeByThree t p a b).charpolyEnergy`. -/
theorem two_mul_sub_trace_lt_charpolyEnergy_multipartiteMinusEdgeThreeByThree {t p : ℕ}
    (ht : 3 ≤ t) (hp : 2 ≤ p) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (heval : (multipartiteMinusEdgeThreeByThree t p a b).charpoly.eval x < 0) :
    2 * x - b * (((t - 2 : ℕ) : ℝ) * (p : ℝ) - 1) <
      (multipartiteMinusEdgeThreeByThree t p a b).charpolyEnergy := by
  let M := multipartiteMinusEdgeThreeByThree t p a b
  let S := symmMultipartiteMinusEdgeThreeByThree t p a b
  have hS : S.IsHermitian := isHermitian_symmMultipartiteMinusEdgeThreeByThree t p a b
  let r₁ : ℝ := hS.eigenvalues₀ 0
  let r₂ : ℝ := hS.eigenvalues₀ 1
  let r₃ : ℝ := hS.eigenvalues₀ 2
  have h21 : r₂ ≤ r₁ := hS.eigenvalues₀_antitone (by decide : (0 : Fin 3) ≤ 1)
  have h32 : r₃ ≤ r₂ := hS.eigenvalues₀_antitone (by decide : (1 : Fin 3) ≤ 2)
  have hfac :
      M.charpoly =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃) := by
    have hprod :
        S.charpoly = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (hS.eigenvalues₀ i)) := by
      rw [hS.charpoly_eq]
      exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin 3)).symm _ _ fun _ ↦ rfl
    rw [charpoly_multipartiteMinusEdgeThreeByThree_eq_symm, hprod, Fin.prod_univ_three]; rfl
  have hexp :
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃) =
        Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃) * Polynomial.X ^ 2 +
          Polynomial.C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * Polynomial.X -
          Polynomial.C (r₁ * r₂ * r₃) := by
    simp only [map_add, map_mul]; ring
  have hpoly := hexp.symm.trans (hfac.symm.trans
    (charpoly_multipartiteMinusEdgeThreeByThree ht (by omega : 1 ≤ p) a b))
  have hcoeff (k : ℕ) := congrArg (fun q : ℝ[X] ↦ q.coeff k) hpoly
  have hvieta :
      r₁ + r₂ + r₃ = b * (((t - 2 : ℕ) : ℝ) * (p : ℝ) - 1) ∧
      r₁ * r₂ + r₁ * r₃ + r₂ * r₃ =
        -(a ^ 2 * ((p - 1 : ℕ) : ℝ) + 2 * a ^ 2 * ((t - 2 : ℕ) : ℝ) * (p : ℝ) +
          b ^ 2 * ((p - 1 : ℕ) : ℝ) * ((t - 1 : ℕ) : ℝ) * (p : ℝ)) ∧
      r₁ * r₂ * r₃ = a ^ 2 * b * ((p - 1 : ℕ) : ℝ) * ((t - 1 : ℕ) : ℝ) * (p : ℝ) := by
    have h2 := hcoeff 2; have h1 := hcoeff 1; have h0 := hcoeff 0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h2 h1 h0
    norm_num at h2 h1 h0
    exact ⟨by linarith, by linarith, by linarith⟩
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
  have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t - 1 by omega)
  have ht2_pos : (0 : ℝ) < ((t - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t - 2 by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hprod_pos : 0 < r₁ * r₂ * r₃ := by rw [hvieta.2.2]; positivity
  have hpair_neg : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ < 0 := by rw [hvieta.2.1]; nlinarith [
    show 0 < a ^ 2 * ((p - 1 : ℕ) : ℝ) + 2 * a ^ 2 * ((t - 2 : ℕ) : ℝ) * (p : ℝ) +
      b ^ 2 * ((p - 1 : ℕ) : ℝ) * ((t - 1 : ℕ) : ℝ) * (p : ℝ) by positivity]
  obtain ⟨hr₁, hr₂, hr₃⟩ := Matrix.cubic_root_signs_of_vieta h21 h32 hprod_pos hpair_neg
  have hxr₁ : x < r₁ := Matrix.lt_root_of_eval_cubic_neg hr₂ hr₃ hx (by rwa [← hfac])
  rw [Matrix.charpolyEnergy_eq_two_mul_sub_sum_of_charpoly_eq_cubic hfac hr₁.le hr₂.le hr₃.le,
    hvieta.1]; linarith

private lemma energy_completeEquipartiteGraph_eq {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p) :
    (completeEquipartiteGraph t p).energy = 2 * ((t - 1 : ℕ) : ℝ) * (p : ℝ) := by
  let e : (Σ _ : Fin t, Fin p) ≃ Fin t × Fin p := Equiv.sigmaEquivProd (Fin t) (Fin p)
  have hre :
      Matrix.reindex e e
          (Matrix.blockEquitableMatrix (fun _ : Fin t ↦ p) (fun _ ↦ 0)
            (Matrix.onesSubOne (Fin t) ℝ)) =
        (completeEquipartiteGraph t p).adjMatrix ℝ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij; by_cases hab : a = b <;> simp [e, adjMatrix_apply, hab]
    · have hne : (⟨i, a⟩ : Σ _ : Fin t, Fin p) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      simp [e, adjMatrix_apply, hij, hne]
  have hquot :
      Matrix.blockEquitableQuotient (fun _ : Fin t ↦ p) (fun _ ↦ 0)
          (Matrix.onesSubOne (Fin t) ℝ) =
        (p : ℝ) • Matrix.onesSubOne (Fin t) ℝ := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [energy_eq_charpolyEnergy, ← hre, Matrix.charpolyEnergy_reindex,
    Matrix.charpolyEnergy_blockEquitableMatrix _ (fun _ ↦ hp), hquot,
    Matrix.charpolyEnergy_smul_onesSubOne ht (p : ℝ), abs_of_nonneg (Nat.cast_nonneg p)]
  simp

/-- **Master edge-deletion energy-increase criterion** for complete equipartite graphs:
for `3 ≤ t`, `2 ≤ p`, a symmetric degree weight `φ` with positive edge weights
`a = φ ((t - 1) * p - 1) ((t - 1) * p)` and `b = φ ((t - 1) * p) ((t - 1) * p)`, if there exists
`x ≥ 0` satisfying the linear lower bound
`(2 * t - 1) * p * b - b - √((b * (p - 1)) ^ 2 + 4 * a ^ 2 * (p - 1)) ≤ 2 * x`
and evaluating the `3 × 3` quotient cubic strictly negatively, then deleting an edge from
`completeEquipartiteGraph t p` strictly increases its `φ`-weighted energy. -/
theorem weightedEnergy_completeEquipartiteGraph_lt_minusEdge_of_eval_neg {t p : ℕ}
    (ht : 3 ≤ t) (hp : 2 ≤ p) (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x)
    (ha : 0 < φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))
    (hb : 0 < φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))
    {x : ℝ} (hx : 0 ≤ x)
    (hle :
      ((2 * t - 1 : ℕ) : ℝ) * (p : ℝ) *
          φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ) -
        φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ) -
        Real.sqrt
          ((φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) ^ 2 +
            4 * φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ) ^ 2 *
              ((p - 1 : ℕ) : ℝ)) ≤ 2 * x)
    (heval :
      (multipartiteMinusEdgeThreeByThree t p
        (φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))
        (φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ))).charpoly.eval x < 0) :
    (completeEquipartiteGraph t p).degreeWeightedEnergy φ <
      (completeEquipartiteMinusEdge t p).degreeWeightedEnergy φ := by
  set a := φ (((t - 1) * p - 1 : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)
  set b := φ (((t - 1) * p : ℕ) : ℝ) (((t - 1) * p : ℕ) : ℝ)
  have hlhs :
      (completeEquipartiteGraph t p).degreeWeightedEnergy φ =
        b * (2 * ((t - 1 : ℕ) : ℝ) * (p : ℝ)) := by
    rw [weightedEnergy_eq_abs_mul_energy_of_isRegularOfDegree _ φ
        (isRegularOfDegree_completeEquipartiteGraph t p),
      abs_of_pos hb, energy_completeEquipartiteGraph_eq (by omega) (by omega)]
  have hrhs := weightedEnergy_completeEquipartiteMinusEdge ht hp φ hφ ha hb
  have hcub := two_mul_sub_trace_lt_charpolyEnergy_multipartiteMinusEdgeThreeByThree
    ht hp ha hb hx heval
  have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ t)]; norm_num
  have ht2 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ t)]; norm_num
  have ht3 : ((t - 3 : ℕ) : ℝ) = (t : ℝ) - 3 := by rw [Nat.cast_sub ht]; norm_num
  have h2t1 : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * t)]; push_cast; ring
  rw [hlhs, hrhs, ht1, ht3]; rw [ht2] at hcub; rw [h2t1] at hle; linarith

end CubicLowerBound

/-! ### 4. Unconditional Edge-Deletion Energy-Increase Theorems -/

section UnconditionalTheorems

/-- **Akbari–Ghorbani–Oboudi edge-deletion theorem**: for all `3 ≤ t` and `2 ≤ p`, deleting a
single edge from the complete equipartite graph $K_{p,\dots,p}$ strictly increases its ordinary
graph energy. -/
theorem energy_completeEquipartiteGraph_lt_minusEdge {t p : ℕ} (ht : 3 ≤ t) (hp : 2 ≤ p) :
    (completeEquipartiteGraph t p).energy < (completeEquipartiteMinusEdge t p).energy := by
  rw [← weightedEnergy_adjWeight_eq_energy, ← weightedEnergy_adjWeight_eq_energy]
  set d : ℝ := ((t - 1 : ℕ) : ℝ) * (p : ℝ)
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have ht1_ge : (2 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t - 1 by omega)
  have hd_ge : 4 ≤ d := by nlinarith
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
  have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ t)]; norm_num
  have ht2 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ t)]; norm_num
  have h2t1 : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * t)]; push_cast; ring
  refine weightedEnergy_completeEquipartiteGraph_lt_minusEdge_of_eval_neg ht hp adjWeight
    adjWeight_comm (adjWeight_pos _ _) (adjWeight_pos _ _) (x := d - 1 / 2) (by linarith) ?_ ?_
  · simp only [adjWeight_def, one_mul, one_pow, mul_one]
    have hsqrt : (p : ℝ) ≤ Real.sqrt (((p - 1 : ℕ) : ℝ) ^ 2 + 4 * ((p - 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (p : ℝ))]
      exact Real.sqrt_le_sqrt (by rw [hp1]; nlinarith)
    have hlin : ((2 * t - 1 : ℕ) : ℝ) * (p : ℝ) - 1 - (p : ℝ) = 2 * (d - 1 / 2) := by
      simp only [d, h2t1, ht1]; ring
    linarith
  · simp only [adjWeight_def]
    rw [charpoly_multipartiteMinusEdgeThreeByThree ht (by omega) 1 1]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, one_pow, one_mul, mul_one, ht1, ht2, hp1]
    have hd_t : ((t : ℝ) - 1) * (p : ℝ) = d := by rw [← ht1]
    have hexpand :
        (d - 1 / 2) ^ 3 - (((t : ℝ) - 2) * (p : ℝ) - 1) * (d - 1 / 2) ^ 2 -
            ((p : ℝ) - 1 + 2 * ((t : ℝ) - 2) * (p : ℝ) +
              ((p : ℝ) - 1) * ((t : ℝ) - 1) * (p : ℝ)) * (d - 1 / 2) -
            ((p : ℝ) - 1) * ((t : ℝ) - 1) * (p : ℝ) =
          -(1 / 2) * d * (d - 4) - (1 / 2) * (p : ℝ) * d - (1 / 4) * (p : ℝ) - 3 / 8 := by
      rw [← hd_t]; ring
    rw [hexpand]; nlinarith

/-- **Inverse sum indeg ($ISI$) edge-deletion theorem for complete equipartite graphs**: for all
`3 ≤ t` and `2 ≤ p` with `6 ≤ (t - 1) * p`, deleting a single edge from
`completeEquipartiteGraph t p` strictly increases its `isiWeight`-weighted energy. -/
theorem weightedEnergy_completeEquipartiteGraph_lt_minusEdge_isiWeight {t p : ℕ}
    (ht : 3 ≤ t) (hp : 2 ≤ p) (h6 : 6 ≤ (t - 1) * p) :
    (completeEquipartiteGraph t p).degreeWeightedEnergy isiWeight <
      (completeEquipartiteMinusEdge t p).degreeWeightedEnergy isiWeight := by
  set d : ℝ := (((t - 1) * p : ℕ) : ℝ)
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hd_ge : (6 : ℝ) ≤ d := by
    change (6 : ℝ) ≤ (((t - 1) * p : ℕ) : ℝ); exact_mod_cast h6
  have h2d1_pos : 0 < 2 * d - 1 := by linarith
  have hd_cast : (((t - 1) * p - 1 : ℕ) : ℝ) = d - 1 := by
    have h := Nat.cast_sub (R := ℝ) (show 1 ≤ (t - 1) * p by omega); simpa [d] using h
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
  have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ t)]; norm_num
  have ht2 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ t)]; norm_num
  have h2t1 : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * t)]; push_cast; ring
  have hd_t : ((t : ℝ) - 1) * (p : ℝ) = d := by rw [← ht1]; simp [d, Nat.cast_mul]
  set b : ℝ := d / 2
  set α : ℝ := (2 * d - 2) / (2 * d - 1)
  set a : ℝ := b * α
  have hb_pos : 0 < b := by positivity
  have ha_pos : 0 < a := mul_pos hb_pos (div_pos (by linarith) h2d1_pos)
  have hb_eq : isiWeight d d = b := isiWeight_self d
  have ha_eq : isiWeight (d - 1) d = a := by
    rw [isiWeight_def]; simp only [a, b, α, show (d - 1) + d = 2 * d - 1 by ring]
    field_simp [h2d1_pos.ne']
  refine weightedEnergy_completeEquipartiteGraph_lt_minusEdge_of_eval_neg ht hp isiWeight
    isiWeight_comm (by rw [hd_cast, ha_eq]; exact ha_pos) (by rw [hb_eq]; exact hb_pos)
    (x := b * (d - 1 / 2)) (mul_nonneg hb_pos.le (by linarith)) ?_ ?_
  · rw [hd_cast, ha_eq, hb_eq]
    have hsqrt :
        b * (p : ℝ) ≤
          Real.sqrt ((b * ((p - 1 : ℕ) : ℝ)) ^ 2 + 4 * a ^ 2 * ((p - 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_sq (mul_nonneg hb_pos.le (by linarith : (0 : ℝ) ≤ (p : ℝ)))]
      refine Real.sqrt_le_sqrt ?_; rw [hp1]
      have hα_lb : (10 : ℝ) / 11 ≤ α := by
        rw [div_le_div_iff₀ (by norm_num) h2d1_pos]; linarith
      have h4α : 3 < 4 * α ^ 2 := by nlinarith
      have hinner : 0 ≤ (4 * α ^ 2 - 2) * (p : ℝ) + (1 - 4 * α ^ 2) := by nlinarith
      have hdiff :
          (b * ((p : ℝ) - 1)) ^ 2 + 4 * a ^ 2 * ((p : ℝ) - 1) - (b * (p : ℝ)) ^ 2 =
            b ^ 2 * ((4 * α ^ 2 - 2) * (p : ℝ) + (1 - 4 * α ^ 2)) := by simp only [a]; ring
      nlinarith [sq_nonneg b]
    have hlin :
        ((2 * t - 1 : ℕ) : ℝ) * (p : ℝ) * b - b - b * (p : ℝ) = 2 * (b * (d - 1 / 2)) := by
      rw [h2t1]; nlinarith
    linarith
  · rw [hd_cast, ha_eq, hb_eq, charpoly_multipartiteMinusEdgeThreeByThree ht (by omega) a b]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, ht1, ht2, hp1]
    set P : ℝ := (-(1 / 2) * d ^ 2 - (1 / 2) * (p : ℝ) * d + 2 * d - (1 / 4) * (p : ℝ) - 3 / 8) +
      (1 - α ^ 2) * (2 * d ^ 2 - 3 * d + (1 / 2) * (p : ℝ) + 1 / 2)
    have hscale :
        (b * (d - 1 / 2)) ^ 3 - b * (((t : ℝ) - 2) * (p : ℝ) - 1) * (b * (d - 1 / 2)) ^ 2 -
            (a ^ 2 * ((p : ℝ) - 1) + 2 * a ^ 2 * ((t : ℝ) - 2) * (p : ℝ) +
              b ^ 2 * ((p : ℝ) - 1) * ((t : ℝ) - 1) * (p : ℝ)) * (b * (d - 1 / 2)) -
            a ^ 2 * b * ((p : ℝ) - 1) * ((t : ℝ) - 1) * (p : ℝ) = b ^ 3 * P := by
      simp only [a, P]; rw [← hd_t]; ring
    rw [hscale]
    refine mul_neg_of_pos_of_neg (pow_pos hb_pos 3) ?_
    have hden_pos : 0 < 8 * (2 * d - 1) ^ 2 := by positivity
    suffices hnum : 8 * (2 * d - 1) ^ 2 * P < 0 from neg_of_mul_neg_right hnum hden_pos.le
    set u : ℝ := d - 6
    have hu : 0 ≤ u := by linarith
    have hp2 : 0 ≤ (p : ℝ) - 2 := by linarith
    have hnum_eq :
        8 * (2 * d - 1) ^ 2 * P =
          -(16 * u ^ 4 + 272 * u ^ 3 + 1648 * u ^ 2 + 4068 * u + 3139) -
            ((p : ℝ) - 2) * (16 * u ^ 3 + 280 * u ^ 2 + 1612 * u + 3062) := by
      simp only [P, α]; rw [show d = u + 6 by simp [u]]
      have hne : 2 * (u + 6) - 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hnum_eq]
    have hA : 0 < 16 * u ^ 4 + 272 * u ^ 3 + 1648 * u ^ 2 + 4068 * u + 3139 := by positivity
    have hB : 0 ≤ ((p : ℝ) - 2) * (16 * u ^ 3 + 280 * u ^ 2 + 1612 * u + 3062) := by positivity
    linarith

end UnconditionalTheorems

end SimpleGraph
