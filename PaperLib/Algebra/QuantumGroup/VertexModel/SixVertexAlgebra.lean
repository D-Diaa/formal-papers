/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.VertexModel.InfiniteRow
public import PaperLib.Algebra.QuantumGroup.VertexModel.SixVertexWeights
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Six-Vertex Row Operators, Yang--Baxter Algebra, and Infinite-Volume Exchange

This module specializes the general vertex-model row transfer framework of
`PaperLib.Algebra.QuantumGroup.VertexModel.RowOperator` and
`PaperLib.Algebra.QuantumGroup.VertexModel.InfiniteRow` to the stochastic, dotted, and
infinite-spectral-parameter six-vertex models of
`PaperLib.Algebra.QuantumGroup.VertexModel.SixVertexWeights`.

## Main declarations

* `VertexModel.sixVertexRowOp`, `VertexModel.sixVertexDotRowOp`: finite-volume stochastic and
  dotted six-vertex row transfer matrices, together with frozen-boundary commutativity
  `VertexModel.sixVertexRowOp_comm`, `VertexModel.sixVertexDotRowOp_comm`, the finite-volume
  Yang--Baxter exchange relation `VertexModel.sixVertexRowOp_11_10`, and its dotted gauge
  counterpart `VertexModel.sixVertexDotRowOp_11_rowOp_10`.
* `VertexModel.sixVertexAOp`, `VertexModel.sixVertexCOp`, `VertexModel.sixVertexDDotOp`:
  infinite-volume row operators on `Combinatorics.BoundedString 1 →₀ K`, with finite-volume
  stabilization `VertexModel.sixVertexAOp_apply_single_eq_rowWeight`,
  `VertexModel.sixVertexCOp_apply_single_eq_rowWeight`,
  `VertexModel.sixVertexDDotOp_apply_single_eq_rowWeight`, commutativity
  `VertexModel.sixVertexAOp_comm`, `VertexModel.sixVertexCOp_comm`,
  `VertexModel.sixVertexDDotOp_comm`, and vacuum actions `VertexModel.sixVertexAOp_single_zero`,
  `VertexModel.sixVertexDDotOp_single_zero`.
* `VertexModel.sixVertexConvFactor`, `VertexModel.sixVertexRowOp_11_mul_dotRowOp_10_tail`,
  `VertexModel.sixVertex_DDot_C_hasSum_of_tail`, `VertexModel.sixVertex_DDot_C_comm_of_tail`,
  `VertexModel.sixVertex_DDot_C_comm`: exact tail factorization and infinite-volume exchange
  relation for `sixVertexDDotOp` and `sixVertexCOp` over `ℂ` under geometric tail decay.
* `VertexModel.sixVertexInftyRowOp`, `VertexModel.sixVertexInftyRowOp_indep`,
  `VertexModel.sixVertexInftyRowOp_qexchange`: spectral-parameter independence and $q$-exchange
  relation for the $y \to \infty$ degenerate six-vertex row operators.
-/

public section

open scoped BigOperators Topology

namespace VertexModel

/-! ### 1. Finite-volume six-vertex row operators and Yang--Baxter algebra -/

section FiniteRowAlgebra

variable {K : Type*} [Field K]

/-- Finite-volume stochastic six-vertex row transfer matrix of length `L` with left boundary `a`,
right boundary `b`, horizontal spectral parameter `x`, and column parameters `z`. -/
def sixVertexRowOp (q : K) (L : ℕ) (a b : Fin 2) (x : K) (z : Fin L → K) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) K :=
  (sixVertexWeights q).rowOp L a b x z

/-- Definitional unfolding of `sixVertexRowOp`. -/
theorem sixVertexRowOp_def (q : K) (L : ℕ) (a b : Fin 2) (x : K) (z : Fin L → K) :
    sixVertexRowOp q L a b x z = (sixVertexWeights q).rowOp L a b x z := by
  rfl

/-- Entrywise evaluation of `sixVertexRowOp`. -/
@[simp]
theorem sixVertexRowOp_apply (q : K) (L : ℕ) (a b : Fin 2) (x : K) (z : Fin L → K)
    (j i : Fin L → Fin 2) :
    sixVertexRowOp q L a b x z j i = (sixVertexWeights q).rowWeight L a b x z j i := by
  rw [sixVertexRowOp_def, VertexWeights.rowOp_apply]

/-- Finite-volume dotted (symmetric-gauge) six-vertex row transfer matrix of length `L` with left
boundary `a`, right boundary `b`, horizontal spectral parameter `x`, and column parameters `z`. -/
def sixVertexDotRowOp (q : K) (L : ℕ) (a b : Fin 2) (x : K) (z : Fin L → K) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) K :=
  (sixVertexDotWeights q).rowOp L a b x z

/-- Definitional unfolding of `sixVertexDotRowOp`. -/
theorem sixVertexDotRowOp_def (q : K) (L : ℕ) (a b : Fin 2) (x : K) (z : Fin L → K) :
    sixVertexDotRowOp q L a b x z = (sixVertexDotWeights q).rowOp L a b x z := by
  rfl

/-- Entrywise evaluation of `sixVertexDotRowOp`. -/
@[simp]
theorem sixVertexDotRowOp_apply (q : K) (L : ℕ) (a b : Fin 2) (x : K) (z : Fin L → K)
    (j i : Fin L → Fin 2) :
    sixVertexDotRowOp q L a b x z j i = (sixVertexDotWeights q).rowWeight L a b x z j i := by
  rw [sixVertexDotRowOp_def, VertexWeights.rowOp_apply]

private theorem sixVertexDotRowOp_eq_smul_sixVertexRowOp {q x : K} {L : ℕ} (a b : Fin 2)
    {z : Fin L → K} (hx : ∀ k : Fin L, x - z k ≠ 0) (hqx : ∀ k : Fin L, x - q * z k ≠ 0) :
    sixVertexDotRowOp q L a b x z =
      (∏ k : Fin L, (x - q * z k) / (x - z k)) • sixVertexRowOp q L a b x z := by
  rw [sixVertexDotRowOp_def, sixVertexRowOp_def]
  ext j i
  rw [VertexWeights.rowOp_apply, Matrix.smul_apply, VertexWeights.rowOp_apply, smul_eq_mul]
  have hwt :
      (sixVertexDotWeights q).rowMat L x z j i =
        (∏ k : Fin L, (x - q * z k) / (x - z k)) • (sixVertexWeights q).rowMat L x z j i := by
    induction L with
    | zero =>
      simp
    | succ L ih =>
      rw [VertexWeights.rowMat_succ, VertexWeights.rowMat_succ, Fin.prod_univ_succ]
      have hv :
          (sixVertexDotWeights q).vertexMat x (z 0) (j 0) (i 0) =
            ((x - q * z 0) / (x - z 0)) •
              (sixVertexWeights q).vertexMat x (z 0) (j 0) (i 0) := by
        ext r s
        simp [sixVertexDotWeights_weight_eq_mul (hx 0) (hqx 0)]
      rw [hv, ih (z := z ∘ Fin.succ) (fun k ↦ hx k.succ) (fun k ↦ hqx k.succ)
          (j ∘ Fin.succ) (i ∘ Fin.succ),
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rfl
  rw [VertexWeights.rowWeight_def, VertexWeights.rowWeight_def, hwt, Matrix.smul_apply,
    smul_eq_mul]

/-- Frozen-boundary commutativity of finite-volume stochastic six-vertex row operators. -/
theorem sixVertexRowOp_comm {q : K} {L : ℕ} (a b : Fin 2) {x y : K} {z : Fin L → K}
    (hxy : x - q * y ≠ 0) (hxz : ∀ k : Fin L, x - q * z k ≠ 0)
    (hyz : ∀ k : Fin L, y - q * z k ≠ 0) :
    sixVertexRowOp q L a b x z * sixVertexRowOp q L a b y z =
      sixVertexRowOp q L a b y z * sixVertexRowOp q L a b x z := by
  rw [sixVertexRowOp_def, sixVertexRowOp_def]
  have ha : (sixVertexWeights q).HasFrozenAt a x y := by
    fin_cases a
    · exact sixVertexWeights_hasFrozenAt_zero
    · exact sixVertexWeights_hasFrozenAt_one
  have hb : (sixVertexWeights q).HasFrozenAt b x y := by
    fin_cases b
    · exact sixVertexWeights_hasFrozenAt_zero
    · exact sixVertexWeights_hasFrozenAt_one
  exact VertexWeights.rowOp_comm_of_frozen
    (fun k ↦ sixVertexWeights_satisfiesYBEAt hxy (hxz k) (hyz k)) ha hb

/-- Frozen-boundary commutativity of finite-volume dotted six-vertex row operators. -/
theorem sixVertexDotRowOp_comm {q : K} {L : ℕ} (a b : Fin 2) {x y : K} {z : Fin L → K}
    (hxy : x - q * y ≠ 0) (hx : ∀ k : Fin L, x - z k ≠ 0) (hy : ∀ k : Fin L, y - z k ≠ 0)
    (hqx : ∀ k : Fin L, x - q * z k ≠ 0) (hqy : ∀ k : Fin L, y - q * z k ≠ 0) :
    sixVertexDotRowOp q L a b x z * sixVertexDotRowOp q L a b y z =
      sixVertexDotRowOp q L a b y z * sixVertexDotRowOp q L a b x z := by
  rw [sixVertexDotRowOp_eq_smul_sixVertexRowOp a b hx hqx,
    sixVertexDotRowOp_eq_smul_sixVertexRowOp a b hy hqy,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_comm (∏ k : Fin L, (x - q * z k) / (x - z k)),
    sixVertexRowOp_comm a b hxy hqx hqy]

/-- Finite-volume Yang--Baxter exchange relation between `sixVertexRowOp q L 1 1 x z` and
`sixVertexRowOp q L 1 0 y z`. -/
theorem sixVertexRowOp_11_10 {q : K} {L : ℕ} {x y : K} {z : Fin L → K}
    (hxy : x - q * y ≠ 0) (hxz : ∀ k : Fin L, x - q * z k ≠ 0)
    (hyz : ∀ k : Fin L, y - q * z k ≠ 0) :
    sixVertexRowOp q L 1 1 x z * sixVertexRowOp q L 1 0 y z =
      ((sixVertexWeights q).weight x y 0 1 0 1) •
          (sixVertexRowOp q L 1 0 y z * sixVertexRowOp q L 1 1 x z) +
        ((sixVertexWeights q).weight x y 1 0 0 1) •
          (sixVertexRowOp q L 1 1 y z * sixVertexRowOp q L 1 0 x z) := by
  simp_rw [sixVertexRowOp_def]
  have hrtt := VertexWeights.rowOp_rtt
    (fun k ↦ sixVertexWeights_satisfiesYBEAt hxy (hxz k) (hyz k)) 1 1 1 0
  have hlhs :
      (∑ c₁ : Fin 2, ∑ c₂ : Fin 2,
          (sixVertexWeights q).weight x y 1 1 c₂ c₁ •
            ((sixVertexWeights q).rowOp L c₁ 1 x z * (sixVertexWeights q).rowOp L c₂ 0 y z)) =
        (sixVertexWeights q).rowOp L 1 1 x z * (sixVertexWeights q).rowOp L 1 0 y z := by
    simp [Fin.sum_univ_two, sixVertexWeights_eq_zero_of_ne]
  have hrhs :
      (∑ c₁ : Fin 2, ∑ c₂ : Fin 2,
          (sixVertexWeights q).weight x y c₂ c₁ 0 1 •
            ((sixVertexWeights q).rowOp L 1 c₂ y z * (sixVertexWeights q).rowOp L 1 c₁ x z)) =
        ((sixVertexWeights q).weight x y 0 1 0 1) •
            ((sixVertexWeights q).rowOp L 1 0 y z * (sixVertexWeights q).rowOp L 1 1 x z) +
          ((sixVertexWeights q).weight x y 1 0 0 1) •
            ((sixVertexWeights q).rowOp L 1 1 y z * (sixVertexWeights q).rowOp L 1 0 x z) := by
    simp [Fin.sum_univ_two, sixVertexWeights_eq_zero_of_ne, add_comm]
  rw [← hlhs, hrtt, hrhs]

/-- Pre-limit finite-volume exchange relation between the dotted operator
`sixVertexDotRowOp q L 1 1 x z` and the stochastic operator `sixVertexRowOp q L 1 0 y z`. -/
theorem sixVertexDotRowOp_11_rowOp_10 {q : K} {L : ℕ} {x y : K} {z : Fin L → K}
    (hxy : x - q * y ≠ 0) (hx : ∀ k : Fin L, x - z k ≠ 0)
    (hqx : ∀ k : Fin L, x - q * z k ≠ 0) (hqy : ∀ k : Fin L, y - q * z k ≠ 0) :
    sixVertexDotRowOp q L 1 1 x z * sixVertexRowOp q L 1 0 y z =
      ((sixVertexWeights q).weight x y 0 1 0 1) •
          (sixVertexRowOp q L 1 0 y z * sixVertexDotRowOp q L 1 1 x z) +
        ((sixVertexWeights q).weight x y 1 0 0 1) •
          (sixVertexRowOp q L 1 1 y z * sixVertexDotRowOp q L 1 0 x z) := by
  rw [sixVertexDotRowOp_eq_smul_sixVertexRowOp 1 1 hx hqx,
    sixVertexDotRowOp_eq_smul_sixVertexRowOp 1 0 hx hqx,
    Matrix.smul_mul, sixVertexRowOp_11_10 hxy hqx hqy, smul_add,
    Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
    mul_comm ((sixVertexWeights q).weight x y 0 1 0 1),
    mul_comm ((sixVertexWeights q).weight x y 1 0 0 1)]

end FiniteRowAlgebra

/-! ### 2. Infinite-volume six-vertex row operators -/

section InfiniteRowAlgebra

variable {K : Type*} [Field K]

/-- Infinite-volume stochastic six-vertex operator `A(x)` (`a = 0, b = 0`) on finitely supported
linear combinations of `1`-strings. -/
noncomputable def sixVertexAOp (q x : K) (z : ℕ → K) :
    Module.End K (Combinatorics.BoundedString 1 →₀ K) :=
  (sixVertexWeights q).infRowOpRightZero 0 x z

/-- Definitional unfolding of `sixVertexAOp`. -/
theorem sixVertexAOp_def (q x : K) (z : ℕ → K) :
    sixVertexAOp q x z = (sixVertexWeights q).infRowOpRightZero 0 x z := by
  rfl

/-- Matrix-element evaluation of `sixVertexAOp` on basis elements. -/
@[simp]
theorem sixVertexAOp_apply_single (q x : K) (z : ℕ → K) (S T : Combinatorics.BoundedString 1) :
    (sixVertexAOp q x z (Finsupp.single S 1)) T =
      (sixVertexWeights q).infRowElem 0 0 x z T S := by
  rw [sixVertexAOp_def,
    VertexWeights.infRowOpRightZero_apply_single (sixVertexWeights_isConserving q)]

/-- Infinite-volume stochastic six-vertex creation operator `C(x)` (`a = 1, b = 0`) on finitely
supported linear combinations of `1`-strings. -/
noncomputable def sixVertexCOp (q x : K) (z : ℕ → K) :
    Module.End K (Combinatorics.BoundedString 1 →₀ K) :=
  (sixVertexWeights q).infRowOpRightZero 1 x z

/-- Definitional unfolding of `sixVertexCOp`. -/
theorem sixVertexCOp_def (q x : K) (z : ℕ → K) :
    sixVertexCOp q x z = (sixVertexWeights q).infRowOpRightZero 1 x z := by
  rfl

/-- Matrix-element evaluation of `sixVertexCOp` on basis elements. -/
@[simp]
theorem sixVertexCOp_apply_single (q x : K) (z : ℕ → K) (S T : Combinatorics.BoundedString 1) :
    (sixVertexCOp q x z (Finsupp.single S 1)) T =
      (sixVertexWeights q).infRowElem 1 0 x z T S := by
  rw [sixVertexCOp_def,
    VertexWeights.infRowOpRightZero_apply_single (sixVertexWeights_isConserving q)]

/-- Infinite-volume dotted dual six-vertex operator `Ḋ(x)` (`a = 1, b = 1`) on finitely supported
linear combinations of `1`-strings. -/
noncomputable def sixVertexDDotOp (q x : K) (z : ℕ → K) :
    Module.End K (Combinatorics.BoundedString 1 →₀ K) :=
  (sixVertexDotWeights q).infRowDualOpRightTop 1 x z

/-- Definitional unfolding of `sixVertexDDotOp`. -/
theorem sixVertexDDotOp_def (q x : K) (z : ℕ → K) :
    sixVertexDDotOp q x z = (sixVertexDotWeights q).infRowDualOpRightTop 1 x z := by
  rfl

/-- Matrix-element evaluation of `sixVertexDDotOp` on basis elements. -/
@[simp]
theorem sixVertexDDotOp_apply_single (q x : K) (z : ℕ → K) (T S : Combinatorics.BoundedString 1) :
    (sixVertexDDotOp q x z (Finsupp.single T 1)) S =
      (sixVertexDotWeights q).infRowElem 1 1 x z T S := by
  rw [sixVertexDDotOp_def,
    VertexWeights.infRowDualOpRightTop_apply_single (sixVertexDotWeights_isConserving q)]
  rfl

/-- Matrix-element stabilization of `sixVertexAOp`: for all truncation widths
`L ≥ max T.supportBound S.supportBound`, the finite-volume `(0, 0)` row weight equals the matrix
entry of `sixVertexAOp`. -/
theorem sixVertexAOp_apply_single_eq_rowWeight (q x : K) (z : ℕ → K)
    {T S : Combinatorics.BoundedString 1} {L : ℕ}
    (hL : max T.supportBound S.supportBound ≤ L) :
    (sixVertexWeights q).rowWeight L 0 0 x (fun k ↦ z k) (T.toFin L) (S.toFin L) =
      (sixVertexAOp q x z (Finsupp.single S 1)) T := by
  rw [sixVertexAOp_def,
    VertexWeights.infRowOpRightZero_apply_single (sixVertexWeights_isConserving q)]
  exact VertexWeights.rowWeight_eq_infRowElem_of_rightZero (sixVertexWeights_isConserving q)
    (fun k ↦ sixVertexWeights_0000 q x (z k)) hL

/-- Matrix-element stabilization of `sixVertexCOp`: for all truncation widths
`L ≥ max T.supportBound S.supportBound`, the finite-volume `(1, 0)` row weight equals the matrix
entry of `sixVertexCOp`. -/
theorem sixVertexCOp_apply_single_eq_rowWeight (q x : K) (z : ℕ → K)
    {T S : Combinatorics.BoundedString 1} {L : ℕ}
    (hL : max T.supportBound S.supportBound ≤ L) :
    (sixVertexWeights q).rowWeight L 1 0 x (fun k ↦ z k) (T.toFin L) (S.toFin L) =
      (sixVertexCOp q x z (Finsupp.single S 1)) T := by
  rw [sixVertexCOp_def,
    VertexWeights.infRowOpRightZero_apply_single (sixVertexWeights_isConserving q)]
  exact VertexWeights.rowWeight_eq_infRowElem_of_rightZero (sixVertexWeights_isConserving q)
    (fun k ↦ sixVertexWeights_0000 q x (z k)) hL

/-- Matrix-element stabilization of `sixVertexDDotOp`: for all truncation widths
`L ≥ max T.supportBound S.supportBound`, the finite-volume dotted `(1, 1)` row weight equals the
matrix entry of `sixVertexDDotOp`. -/
theorem sixVertexDDotOp_apply_single_eq_rowWeight (q x : K) (z : ℕ → K)
    {T S : Combinatorics.BoundedString 1} {L : ℕ}
    (hL : max T.supportBound S.supportBound ≤ L) :
    (sixVertexDotWeights q).rowWeight L 1 1 x (fun k ↦ z k) (T.toFin L) (S.toFin L) =
      (sixVertexDDotOp q x z (Finsupp.single T 1)) S := by
  rw [sixVertexDDotOp_def,
    VertexWeights.infRowDualOpRightTop_apply_single (sixVertexDotWeights_isConserving q)]
  exact VertexWeights.rowWeight_eq_infRowElem_of_rightTop (sixVertexDotWeights_isConserving q)
    (fun k ↦ sixVertexDotWeights_0101 q x (z k)) hL

/-- Commutativity of infinite-volume `sixVertexAOp` operators. -/
theorem sixVertexAOp_comm {q x y : K} {z : ℕ → K}
    (hxy : x - q * y ≠ 0) (hx : ∀ k : ℕ, x - q * z k ≠ 0) (hy : ∀ k : ℕ, y - q * z k ≠ 0) :
    sixVertexAOp q x z ∘ₗ sixVertexAOp q y z =
      sixVertexAOp q y z ∘ₗ sixVertexAOp q x z := by
  rw [sixVertexAOp_def, sixVertexAOp_def]
  exact VertexWeights.infRowOpRightZero_comm (sixVertexWeights_isConserving q)
    (fun k ↦ sixVertexWeights_0000 q x (z k)) (fun k ↦ sixVertexWeights_0000 q y (z k))
    (fun k ↦ sixVertexWeights_satisfiesYBEAt hxy (hx k) (hy k))
    sixVertexWeights_hasFrozenAt_zero sixVertexWeights_hasFrozenAt_zero

/-- Commutativity of infinite-volume `sixVertexCOp` operators. -/
theorem sixVertexCOp_comm {q x y : K} {z : ℕ → K}
    (hxy : x - q * y ≠ 0) (hx : ∀ k : ℕ, x - q * z k ≠ 0) (hy : ∀ k : ℕ, y - q * z k ≠ 0) :
    sixVertexCOp q x z ∘ₗ sixVertexCOp q y z =
      sixVertexCOp q y z ∘ₗ sixVertexCOp q x z := by
  rw [sixVertexCOp_def, sixVertexCOp_def]
  exact VertexWeights.infRowOpRightZero_comm (sixVertexWeights_isConserving q)
    (fun k ↦ sixVertexWeights_0000 q x (z k)) (fun k ↦ sixVertexWeights_0000 q y (z k))
    (fun k ↦ sixVertexWeights_satisfiesYBEAt hxy (hx k) (hy k))
    sixVertexWeights_hasFrozenAt_one sixVertexWeights_hasFrozenAt_zero

/-- Commutativity of infinite-volume `sixVertexDDotOp` operators. -/
theorem sixVertexDDotOp_comm {q x y : K} {z : ℕ → K}
    (hxy : x - q * y ≠ 0) (hx : ∀ k : ℕ, x - z k ≠ 0) (hy : ∀ k : ℕ, y - z k ≠ 0)
    (hqx : ∀ k : ℕ, x - q * z k ≠ 0) (hqy : ∀ k : ℕ, y - q * z k ≠ 0) :
    sixVertexDDotOp q x z ∘ₗ sixVertexDDotOp q y z =
      sixVertexDDotOp q y z ∘ₗ sixVertexDDotOp q x z := by
  refine Finsupp.lhom_ext' fun T ↦ LinearMap.ext_ring ?_
  ext S
  let L : ℕ := max T.supportBound S.supportBound
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, sixVertexDDotOp_def, sixVertexDDotOp_def]
  rw [VertexWeights.infRowDualOpRightTop_comp_apply_single (sixVertexDotWeights_isConserving q)
      (fun k ↦ sixVertexDotWeights_0101 q x (z k))
      (fun k ↦ sixVertexDotWeights_0101 q y (z k)) (le_refl L),
    VertexWeights.infRowDualOpRightTop_comp_apply_single (sixVertexDotWeights_isConserving q)
      (fun k ↦ sixVertexDotWeights_0101 q y (z k))
      (fun k ↦ sixVertexDotWeights_0101 q x (z k)) (le_refl L)]
  exact congr_fun (congr_fun
    (sixVertexDotRowOp_comm 1 1 hxy (fun k ↦ hx k) (fun k ↦ hy k)
      (fun k ↦ hqx k) (fun k ↦ hqy k)).symm (T.toFin L)) (S.toFin L)

/-- The vacuum string `0` is a fixed point of `sixVertexAOp q x z`. -/
theorem sixVertexAOp_single_zero (q x : K) (z : ℕ → K) :
    sixVertexAOp q x z (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  rw [sixVertexAOp_def]
  exact VertexWeights.infRowOpRightZero_single_zero (sixVertexWeights q) x z

/-- The vacuum string `0` is a fixed point of `sixVertexDDotOp q x z`. -/
theorem sixVertexDDotOp_single_zero (q x : K) (z : ℕ → K) :
    sixVertexDDotOp q x z (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  rw [sixVertexDDotOp_def]
  exact VertexWeights.infRowDualOpRightTop_single_zero (sixVertexDotWeights q) x z

end InfiniteRowAlgebra

/-! ### 3. Tail factorization and infinite-volume exchange relation -/

section TailFactorization

variable {K : Type*} [Field K]

/-- Single-column convergence factor governing the error term in the infinite-volume exchange
relation between `sixVertexDDotOp q x z` and `sixVertexCOp q y z`. -/
def sixVertexConvFactor (q x y z : K) : K :=
  ((x - q * z) / (x - z)) * ((y - z) / (y - q * z))

/-- Definitional unfolding of `sixVertexConvFactor`. -/
theorem sixVertexConvFactor_def (q x y z : K) :
    sixVertexConvFactor q x y z = ((x - q * z) / (x - z)) * ((y - z) / (y - q * z)) := by
  rfl

private theorem toFin_succ_comp_castSucc (n L : ℕ) (S : Combinatorics.BoundedString n) :
    S.toFin (L + 1) ∘ Fin.castSucc = S.toFin L := by
  funext k
  exact Fin.ext (by
    simp only [Function.comp_apply, Combinatorics.BoundedString.toFin_apply_val,
      Fin.val_castSucc])

private theorem toFin_last_eq_zero_of_le {n L : ℕ} {S : Combinatorics.BoundedString n}
    (hS : S.supportBound ≤ L) :
    S.toFin (L + 1) (Fin.last L) = 0 := by
  ext
  simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_last, Fin.val_zero]
  exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le hS

private theorem sixVertexRowOp_11_mul_dotRowOp_10_step {q x y : K} {z : ℕ → K}
    {S T : Combinatorics.BoundedString 1} {M : ℕ}
    (hSM : S.supportBound ≤ M) (hTM : T.supportBound ≤ M) :
    (sixVertexRowOp q (M + 1) 1 1 y (fun k ↦ z k) *
        sixVertexDotRowOp q (M + 1) 1 0 x (fun k ↦ z k))
        (S.toFin (M + 1)) (T.toFin (M + 1)) =
      (sixVertexRowOp q M 1 1 y (fun k ↦ z k) *
          sixVertexDotRowOp q M 1 0 x (fun k ↦ z k))
          (S.toFin M) (T.toFin M) *
        sixVertexConvFactor q x y (z M) := by
  rw [sixVertexRowOp_def, sixVertexDotRowOp_def, sixVertexRowOp_def, sixVertexDotRowOp_def,
    Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [VertexWeights.rowOp_apply]
  have hS : S.toFin (M + 1) (Fin.last M) = 0 := toFin_last_eq_zero_of_le hSM
  have hT : T.toFin (M + 1) (Fin.last M) = 0 := toFin_last_eq_zero_of_le hTM
  have hsum_eq :
      (∑ u : Fin (M + 1) → Fin 2,
        (sixVertexWeights q).rowWeight (M + 1) 1 1 y (fun k ↦ z k) (S.toFin (M + 1)) u *
          (sixVertexDotWeights q).rowWeight (M + 1) 1 0 x (fun k ↦ z k) u
            (T.toFin (M + 1))) =
      ∑ p : Fin 2 × (Fin M → Fin 2),
        (sixVertexWeights q).rowWeight (M + 1) 1 1 y (fun k ↦ z k) (S.toFin (M + 1))
            (Fin.snoc p.2 p.1) *
          (sixVertexDotWeights q).rowWeight (M + 1) 1 0 x (fun k ↦ z k)
            (Fin.snoc p.2 p.1) (T.toFin (M + 1)) :=
    (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (M + 1) ↦ Fin 2)) _ _ (fun _ ↦ rfl)).symm
  rw [hsum_eq, Fintype.sum_prod_type]
  have hsplit :
      ∀ b : Fin 2, ∀ u₀ : Fin M → Fin 2,
        (sixVertexWeights q).rowWeight (M + 1) 1 1 y (fun k ↦ z k)
            (S.toFin (M + 1)) (Fin.snoc u₀ b) *
          (sixVertexDotWeights q).rowWeight (M + 1) 1 0 x (fun k ↦ z k)
            (Fin.snoc u₀ b) (T.toFin (M + 1)) =
        if b = 0 then
          ((sixVertexWeights q).rowWeight M 1 1 y (fun k ↦ z k) (S.toFin M) u₀ *
            (sixVertexDotWeights q).rowWeight M 1 0 x (fun k ↦ z k) u₀ (T.toFin M)) *
            sixVertexConvFactor q x y (z M)
        else 0 := by
    intro b u₀
    set u : Fin (M + 1) → Fin 2 := Fin.snoc u₀ b
    have hu_cast : u ∘ Fin.castSucc = u₀ := by
      funext k
      simp [u]
    have hu_last : u (Fin.last M) = b := by
      simp [u]
    have hz_cast : (fun k : Fin (M + 1) ↦ z k) ∘ Fin.castSucc = fun k : Fin M ↦ z k := rfl
    have hS_cast : S.toFin (M + 1) ∘ Fin.castSucc = S.toFin M :=
      toFin_succ_comp_castSucc 1 M S
    have hT_cast : T.toFin (M + 1) ∘ Fin.castSucc = T.toFin M :=
      toFin_succ_comp_castSucc 1 M T
    change (sixVertexWeights q).rowWeight (M + 1) 1 1 y (fun k ↦ z k) (S.toFin (M + 1)) u *
        (sixVertexDotWeights q).rowWeight (M + 1) 1 0 x (fun k ↦ z k) u (T.toFin (M + 1)) = _
    rw [VertexWeights.rowWeight_snoc, VertexWeights.rowWeight_snoc, hS, hT, hu_last,
      hS_cast, hT_cast, hu_cast, hz_cast]
    simp only [Fin.val_last]
    fin_cases b
    · simp only [↓reduceIte, Fin.sum_univ_two, Fin.zero_eta]
      have h10 : (sixVertexWeights q).weight y (z M) 0 0 0 1 = 0 :=
        sixVertexWeights_eq_zero_of_ne q y (z M) (by decide)
      have h20 : (sixVertexDotWeights q).weight x (z M) 0 1 0 0 = 0 :=
        sixVertexDotWeights_eq_zero_of_ne q x (z M) (by decide)
      rw [h10, h20, mul_zero, zero_add, mul_zero, add_zero, sixVertexWeights_0101,
        sixVertexDotWeights_0000, sixVertexConvFactor_def]
      ring
    · simp only [one_ne_zero, ↓reduceIte, Fin.sum_univ_two, Fin.mk_one]
      have h1 : (sixVertexWeights q).weight y (z M) 0 0 1 1 = 0 :=
        sixVertexWeights_eq_zero_of_ne q y (z M) (by decide)
      have h2 : (sixVertexWeights q).weight y (z M) 0 1 1 1 = 0 :=
        sixVertexWeights_eq_zero_of_ne q y (z M) (by decide)
      rw [h1, h2, mul_zero, mul_zero, add_zero, zero_mul]
  simp_rw [hsplit]
  simp [Finset.sum_mul]

/-- Exact tail factorization for the finite-volume error term
`(sixVertexRowOp q L 1 1 y z * sixVertexDotRowOp q L 1 0 x z) (S.toFin L) (T.toFin L)` when
`max S.supportBound T.supportBound ≤ M ≤ L`. -/
theorem sixVertexRowOp_11_mul_dotRowOp_10_tail (q x y : K) (z : ℕ → K)
    {S T : Combinatorics.BoundedString 1} {M L : ℕ}
    (hSM : S.supportBound ≤ M) (hTM : T.supportBound ≤ M) (hML : M ≤ L) :
    (sixVertexRowOp q L 1 1 y (fun k ↦ z k) *
        sixVertexDotRowOp q L 1 0 x (fun k ↦ z k))
        (S.toFin L) (T.toFin L) =
      (sixVertexRowOp q M 1 1 y (fun k ↦ z k) *
          sixVertexDotRowOp q M 1 0 x (fun k ↦ z k))
          (S.toFin M) (T.toFin M) *
        ∏ k ∈ Finset.Ico M L, sixVertexConvFactor q x y (z k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hML
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hMd : M ≤ M + d := Nat.le_add_right M d
    rw [show M + (d + 1) = (M + d) + 1 from rfl,
      sixVertexRowOp_11_mul_dotRowOp_10_step (le_trans hSM hMd) (le_trans hTM hMd),
      ih hMd, Finset.prod_Ico_succ_top hMd, mul_assoc]

end TailFactorization

/-! ### 4. Infinite-volume exchange relation between `Ḋ(x)` and `C(y)` -/

section InfiniteExchange

private theorem rowWeight_rightOne_eq_zero_of_top_tail {K : Type*} [Semiring K]
    {w : VertexWeights 2 K} (hc : w.IsConserving) {L M : ℕ} (a : Fin 2) (x : K) (z : Fin L → K)
    (j i : Fin L → Fin 2)
    (hj : ∀ k : Fin L, M ≤ (k : ℕ) → j k = 0)
    (hi : ∃ k : Fin L, M ≤ (k : ℕ) ∧ i k ≠ 0) :
    w.rowWeight L a 1 x z j i = 0 := by
  induction L with
  | zero =>
    rcases hi with ⟨k, _, _⟩
    exact Fin.elim0 k
  | succ L ih =>
    rcases hi with ⟨k, hkM, hik⟩
    have hML : M ≤ L := by omega
    rw [VertexWeights.rowWeight_snoc]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hjL : j (Fin.last L) = 0 := hj (Fin.last L) (by simpa [Fin.val_last] using hML)
    by_cases hiL : i (Fin.last L) = 0
    · by_cases hc1 : c = 1
      · subst hc1
        have hk_lt : (k : ℕ) < L := by
          by_contra hge
          have hkeq : k = Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
          exact hik (hkeq ▸ hiL)
        have hzero :=
          ih (z ∘ Fin.castSucc) (j ∘ Fin.castSucc) (i ∘ Fin.castSucc)
            (fun r hr ↦ hj r.castSucc hr)
            ⟨⟨k, hk_lt⟩, hkM, by
              have hcast : (⟨k, hk_lt⟩ : Fin L).castSucc = k := Fin.ext rfl
              simpa [Function.comp, hcast] using hik⟩
        rw [hzero, zero_mul]
      · have hne :
            (j (Fin.last L) : ℕ) + (c : ℕ) ≠
              (i (Fin.last L) : ℕ) + ((1 : Fin 2) : ℕ) := by
          rw [hjL, hiL]
          have hc0 : c = 0 := by fin_cases c <;> simp_all
          rw [hc0]
          decide
        rw [hc.eq_zero_of_ne hne, mul_zero]
    · have hi1 : i (Fin.last L) = 1 := by
        generalize hy : i (Fin.last L) = y at hiL ⊢
        fin_cases y
        · exact absurd rfl hiL
        · rfl
      have hne :
          (j (Fin.last L) : ℕ) + (c : ℕ) ≠ (i (Fin.last L) : ℕ) + ((1 : Fin 2) : ℕ) := by
        rw [hjL, hi1]
        fin_cases c <;> decide
      rw [hc.eq_zero_of_ne hne, mul_zero]

private theorem rowWeight_rightOne_tail_zero_eq {K : Type*} [CommRing K]
    {w : VertexWeights 2 K} (hc : w.IsConserving) {L M : ℕ} (hML : M ≤ L) (a : Fin 2) (x : K)
    (z : ℕ → K) (j i : Fin L → Fin 2)
    (hj : ∀ k : Fin L, M ≤ (k : ℕ) → j k = 0)
    (hi : ∀ k : Fin L, M ≤ (k : ℕ) → i k = 0) :
    w.rowWeight L a 1 x (fun k ↦ z k) j i =
      w.rowWeight M a 1 x (fun k ↦ z k)
        (fun k ↦ j ⟨k, lt_of_lt_of_le k.2 hML⟩)
        (fun k ↦ i ⟨k, lt_of_lt_of_le k.2 hML⟩) *
        ∏ k ∈ Finset.Ico M L, w.weight x (z k) 0 1 0 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hML
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hMd : M ≤ M + d := Nat.le_add_right M d
    change w.rowWeight ((M + d) + 1) a 1 x (fun k ↦ z k) j i = _
    rw [VertexWeights.rowWeight_snoc, Finset.sum_eq_single (1 : Fin 2)]
    · have hjL : j (Fin.last (M + d)) = 0 := hj (Fin.last (M + d)) (by simp [hMd])
      have hiL : i (Fin.last (M + d)) = 0 := hi (Fin.last (M + d)) (by simp [hMd])
      rw [hjL, hiL]
      simp only [Fin.val_last]
      have hz_cast : (fun k : Fin (M + d + 1) ↦ z k) ∘ Fin.castSucc = fun k : Fin (M + d) ↦ z k :=
        rfl
      rw [hz_cast, ih hMd (j ∘ Fin.castSucc) (i ∘ Fin.castSucc)
          (fun r hr ↦ hj r.castSucc hr) (fun r hr ↦ hi r.castSucc hr)]
      have hprod :
          ∏ k ∈ Finset.Ico M (M + (d + 1)), w.weight x (z k) 0 1 0 1 =
            (∏ k ∈ Finset.Ico M (M + d), w.weight x (z k) 0 1 0 1) *
              w.weight x (z (M + d)) 0 1 0 1 := by
        rw [← Nat.add_assoc, Finset.prod_Ico_succ_top hMd]
      rw [hprod, ← mul_assoc]
      rfl
    · intro c _ hc1
      have hc0 : c = 0 := by fin_cases c <;> simp_all
      have hjL : j (Fin.last (M + d)) = 0 := hj (Fin.last (M + d)) (by simp [hMd])
      have hiL : i (Fin.last (M + d)) = 0 := hi (Fin.last (M + d)) (by simp [hMd])
      rw [hjL, hiL, hc0]
      rw [hc.eq_zero_of_ne (by decide), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ (1 : Fin 2)) h

private theorem rowWeight_rightZero_tail_zero_eq {K : Type*} [CommRing K]
    {w : VertexWeights 2 K} (hc : w.IsConserving) {L M : ℕ} (hML : M ≤ L) (a : Fin 2) (x : K)
    (z : ℕ → K) (j i : Fin L → Fin 2)
    (hj : ∀ k : Fin L, M ≤ (k : ℕ) → j k = 0)
    (hi : ∀ k : Fin L, M ≤ (k : ℕ) → i k = 0) :
    w.rowWeight L a 0 x (fun k ↦ z k) j i =
      w.rowWeight M a 0 x (fun k ↦ z k)
        (fun k ↦ j ⟨k, lt_of_lt_of_le k.2 hML⟩)
        (fun k ↦ i ⟨k, lt_of_lt_of_le k.2 hML⟩) *
        ∏ k ∈ Finset.Ico M L, w.weight x (z k) 0 0 0 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hML
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hMd : M ≤ M + d := Nat.le_add_right M d
    change w.rowWeight ((M + d) + 1) a 0 x (fun k ↦ z k) j i = _
    rw [VertexWeights.rowWeight_snoc, Finset.sum_eq_single (0 : Fin 2)]
    · have hjL : j (Fin.last (M + d)) = 0 := hj (Fin.last (M + d)) (by simp [hMd])
      have hiL : i (Fin.last (M + d)) = 0 := hi (Fin.last (M + d)) (by simp [hMd])
      rw [hjL, hiL]
      simp only [Fin.val_last]
      have hz_cast : (fun k : Fin (M + d + 1) ↦ z k) ∘ Fin.castSucc = fun k : Fin (M + d) ↦ z k :=
        rfl
      rw [hz_cast, ih hMd (j ∘ Fin.castSucc) (i ∘ Fin.castSucc)
          (fun r hr ↦ hj r.castSucc hr) (fun r hr ↦ hi r.castSucc hr)]
      have hprod :
          ∏ k ∈ Finset.Ico M (M + (d + 1)), w.weight x (z k) 0 0 0 0 =
            (∏ k ∈ Finset.Ico M (M + d), w.weight x (z k) 0 0 0 0) *
              w.weight x (z (M + d)) 0 0 0 0 := by
        rw [← Nat.add_assoc, Finset.prod_Ico_succ_top hMd]
      rw [hprod, ← mul_assoc]
      rfl
    · intro c _ hc0
      have hc1 : c = 1 := by fin_cases c <;> simp_all
      have hjL : j (Fin.last (M + d)) = 0 := hj (Fin.last (M + d)) (by simp [hMd])
      have hiL : i (Fin.last (M + d)) = 0 := hi (Fin.last (M + d)) (by simp [hMd])
      rw [hjL, hiL, hc1]
      rw [hc.eq_zero_of_ne (by decide), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ (0 : Fin 2)) h

private noncomputable def tailOne {M : ℕ}
    (U₀ : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M })
    (m : ℕ) (hm : M ≤ m) : Combinatorics.BoundedString 1 where
  toFinsupp := U₀.1.toFinsupp + Finsupp.single m 1
  le_bound i := by
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs with hi
    · subst hi
      have h0 : U₀.1 m = 0 := Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le
        (le_trans U₀.2 hm)
      rw [Combinatorics.BoundedString.toFinsupp_apply, h0, zero_add]
    · rw [add_zero]
      exact U₀.1.apply_le i

private theorem tailOne_apply {M : ℕ}
    (U₀ : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M })
    (m : ℕ) (hm : M ≤ m) (i : ℕ) :
    tailOne U₀ m hm i = if i = m then 1 else U₀.1 i := by
  change (U₀.1.toFinsupp + Finsupp.single m 1 : ℕ →₀ ℕ) i = _
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
    Combinatorics.BoundedString.toFinsupp_apply]
  by_cases hi : i = m
  · subst hi
    have h0 : U₀.1 i = 0 := Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le
      (le_trans U₀.2 hm)
    simp [h0]
  · simp [hi, Ne.symm hi]

private theorem tailOne_supportBound {M : ℕ}
    (U₀ : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M })
    (m : ℕ) (hm : M ≤ m) :
    (tailOne U₀ m hm).supportBound = m + 1 := by
  apply Nat.le_antisymm
  · rw [Combinatorics.BoundedString.supportBound_le_iff]
    intro i hi
    rw [tailOne_apply, ite_eq_right_iff.mpr (by omega)]
    exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le
      (le_trans U₀.2 (by omega))
  · have hne : tailOne U₀ m hm m ≠ 0 := by
      rw [tailOne_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      exact one_ne_zero
    exact Combinatorics.BoundedString.lt_supportBound_of_ne_zero hne

private theorem tailOne_injective (M : ℕ) :
    Function.Injective (fun p : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M } × ℕ ↦
      tailOne p.1 (M + p.2) (Nat.le_add_right M p.2)) := by
  rintro ⟨U₀, d₁⟩ ⟨V₀, d₂⟩ h
  have hsb := congrArg Combinatorics.BoundedString.supportBound h
  rw [tailOne_supportBound, tailOne_supportBound] at hsb
  have hd : d₁ = d₂ := by omega
  subst hd
  refine Prod.ext (Subtype.ext ?_) rfl
  ext i
  by_cases hi : i < M
  · have h1 := congrArg (fun S : Combinatorics.BoundedString 1 ↦ S i) h
    rw [tailOne_apply, tailOne_apply, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)] at h1
    exact h1
  · have hU : U₀.1 i = 0 :=
      Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le (le_trans U₀.2 (by omega))
    have hV : V₀.1 i = 0 :=
      Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le (le_trans V₀.2 (by omega))
    rw [hU, hV]

private theorem c_op_tail_vanish {K : Type*} [Field K] (q y : K) (z : ℕ → K)
    {S U : Combinatorics.BoundedString 1}
    (hSU : S.supportBound < U.supportBound)
    (hgap : ∃ k : ℕ, S.supportBound ≤ k ∧ k < U.supportBound - 1 ∧ U k ≠ 0) :
    (sixVertexCOp q y z (Finsupp.single U 1)) S = 0 := by
  set m := U.supportBound - 1
  have hm : U.supportBound = m + 1 := by omega
  have hSm : S.supportBound ≤ m := by omega
  have hmax : max S.supportBound U.supportBound ≤ m + 1 := by omega
  rw [← sixVertexCOp_apply_single_eq_rowWeight q y z hmax]
  rcases hgap with ⟨k, hkS, hkm, hkU⟩
  have hUlast : U.toFin (m + 1) (Fin.last m) = 1 := by
    have hne : U m ≠ 0 := by
      intro h0
      have hle : U.supportBound ≤ m := by
        rw [Combinatorics.BoundedString.supportBound_le_iff]
        intro i hi
        by_cases him : i = m
        · exact him ▸ h0
        · exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le (by omega)
      omega
    have hle1 : U m ≤ 1 := U.apply_le m
    have hm1 : U m = 1 := by omega
    ext
    simp [Combinatorics.BoundedString.toFin_apply_val, hm1]
  have hSlast : S.toFin (m + 1) (Fin.last m) = 0 := toFin_last_eq_zero_of_le hSm
  have hsnoc :
      (sixVertexWeights q).rowWeight (m + 1) 1 0 y (fun r ↦ z r)
          (S.toFin (m + 1)) (U.toFin (m + 1)) =
        (sixVertexWeights q).rowWeight m 1 1 y (fun r ↦ z r)
            (S.toFin m) (U.toFin m) *
          (sixVertexWeights q).weight y (z m) 0 1 1 0 := by
    rw [VertexWeights.rowWeight_snoc, Finset.sum_eq_single (1 : Fin 2)]
    · rw [hSlast, hUlast, toFin_succ_comp_castSucc, toFin_succ_comp_castSucc]
      simp only [Fin.val_last]
      rfl
    · intro c _ hc1
      have hc0 : c = 0 := by fin_cases c <;> simp_all
      rw [hSlast, hUlast, hc0, sixVertexWeights_eq_zero_of_ne q y _ (by decide), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ (1 : Fin 2)) h
  have hzero :
      (sixVertexWeights q).rowWeight m 1 1 y (fun r ↦ z r) (S.toFin m) (U.toFin m) = 0 := by
    refine rowWeight_rightOne_eq_zero_of_top_tail (sixVertexWeights_isConserving q) 1 y _ _ _
      ?_ ⟨⟨k, hkm⟩, hkS, ?_⟩
    · intro r hr
      ext
      simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_zero]
      exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le hr
    · intro h0
      have hv := congrArg Fin.val h0
      rw [Combinatorics.BoundedString.toFin_apply_val, Fin.val_zero] at hv
      exact hkU hv
  rw [hsnoc, hzero, zero_mul]

private theorem ddot_op_tail_vanish {K : Type*} [Field K] (q x : K) (z : ℕ → K)
    {T U : Combinatorics.BoundedString 1}
    (hTU : T.supportBound < U.supportBound)
    (hgap : ∃ k : ℕ, T.supportBound ≤ k ∧ k < U.supportBound - 1 ∧ U k ≠ 0) :
    (sixVertexDDotOp q x z (Finsupp.single U 1)) T = 0 := by
  set m := U.supportBound - 1
  have hm : U.supportBound = m + 1 := by omega
  have hTm : T.supportBound ≤ m := by omega
  have hmax : max U.supportBound T.supportBound ≤ m + 1 := by omega
  rw [← sixVertexDDotOp_apply_single_eq_rowWeight q x z hmax]
  rcases hgap with ⟨k, hkT, hkm, hkU⟩
  have hUlast : U.toFin (m + 1) (Fin.last m) = 1 := by
    have hne : U m ≠ 0 := by
      intro h0
      have hle : U.supportBound ≤ m := by
        rw [Combinatorics.BoundedString.supportBound_le_iff]
        intro i hi
        by_cases him : i = m
        · exact him ▸ h0
        · exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le (by omega)
      omega
    have hle1 : U m ≤ 1 := U.apply_le m
    have hm1 : U m = 1 := by omega
    ext
    simp [Combinatorics.BoundedString.toFin_apply_val, hm1]
  have hTlast : T.toFin (m + 1) (Fin.last m) = 0 := toFin_last_eq_zero_of_le hTm
  have hsnoc :
      (sixVertexDotWeights q).rowWeight (m + 1) 1 1 x (fun r ↦ z r)
          (U.toFin (m + 1)) (T.toFin (m + 1)) =
        (sixVertexDotWeights q).rowWeight m 1 0 x (fun r ↦ z r)
            (U.toFin m) (T.toFin m) *
          (sixVertexDotWeights q).weight x (z m) 1 0 0 1 := by
    rw [VertexWeights.rowWeight_snoc, Finset.sum_eq_single (0 : Fin 2)]
    · rw [hTlast, hUlast, toFin_succ_comp_castSucc, toFin_succ_comp_castSucc]
      simp only [Fin.val_last]
      rfl
    · intro c _ hc0
      have hc1 : c = 1 := by fin_cases c <;> simp_all
      rw [hTlast, hUlast, hc1, sixVertexDotWeights_eq_zero_of_ne q x _ (by decide), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ (0 : Fin 2)) h
  have hzero :
      (sixVertexDotWeights q).rowWeight m 1 0 x (fun r ↦ z r) (U.toFin m) (T.toFin m) = 0 := by
    refine VertexWeights.rowWeight_eq_zero_of_rightZero_tail (sixVertexDotWeights_isConserving q)
      1 x _ _ _ ?_ ⟨⟨k, hkm⟩, hkT, ?_⟩
    · intro r hr
      ext
      simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_zero]
      exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le hr
    · intro h0
      have hv := congrArg Fin.val h0
      rw [Combinatorics.BoundedString.toFin_apply_val, Fin.val_zero] at hv
      exact hkU hv
  rw [hsnoc, hzero, zero_mul]

private theorem term_tailOne_eval {K : Type*} [Field K] (q x y : K) (z : ℕ → K)
    {S T : Combinatorics.BoundedString 1}
    (U₀ : { U : Combinatorics.BoundedString 1 // U.supportBound ≤
      max S.supportBound T.supportBound })
    (d : ℕ) (hx : ∀ k : ℕ, x - z k ≠ 0) (hqy : ∀ k : ℕ, y - q * z k ≠ 0) :
    ((x - y) / (x - q * y)) *
        ((sixVertexCOp q y z (Finsupp.single (tailOne U₀ (max S.supportBound T.supportBound + d)
            (Nat.le_add_right _ d)) 1)) S *
          (sixVertexDDotOp q x z (Finsupp.single (tailOne U₀ (max S.supportBound T.supportBound + d)
            (Nat.le_add_right _ d)) 1)) T) =
      (((1 - q) * x / (x - q * y)) *
        ((sixVertexWeights q).rowWeight (max S.supportBound T.supportBound) 1 1 y
            (fun k ↦ z k) (S.toFin _) (U₀.1.toFin _) *
          (sixVertexDotWeights q).rowWeight (max S.supportBound T.supportBound) 1 0 x
            (fun k ↦ z k) (U₀.1.toFin _) (T.toFin _))) *
        (1 - sixVertexConvFactor q x y (z (max S.supportBound T.supportBound + d))) *
        ∏ k ∈ Finset.Ico (max S.supportBound T.supportBound) (max S.supportBound T.supportBound +
          d),
          sixVertexConvFactor q x y (z k) := by
  let M := max S.supportBound T.supportBound
  let m := M + d
  let U := tailOne U₀ m (Nat.le_add_right M d)
  have hm_ge : M ≤ m := Nat.le_add_right M d
  have hUm : U.supportBound = m + 1 := tailOne_supportBound U₀ m hm_ge
  have hSM : S.supportBound ≤ M := le_max_left _ _
  have hTM : T.supportBound ≤ M := le_max_right _ _
  have hS_le : S.supportBound ≤ m + 1 := by omega
  have hT_le : T.supportBound ≤ m + 1 := by omega
  have hC_rw :
      (sixVertexWeights q).rowWeight (m + 1) 1 0 y (fun k ↦ z k)
          (S.toFin (m + 1)) (U.toFin (m + 1)) =
        (sixVertexCOp q y z (Finsupp.single U 1)) S :=
    sixVertexCOp_apply_single_eq_rowWeight q y z (max_le hS_le (by omega))
  have hD_rw :
      (sixVertexDotWeights q).rowWeight (m + 1) 1 1 x (fun k ↦ z k)
          (U.toFin (m + 1)) (T.toFin (m + 1)) =
        (sixVertexDDotOp q x z (Finsupp.single U 1)) T :=
    sixVertexDDotOp_apply_single_eq_rowWeight q x z (max_le (by omega) hT_le)
  rw [← hC_rw, ← hD_rw]
  have hUlast : U.toFin (m + 1) (Fin.last m) = 1 := by
    ext
    simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_last, Fin.val_one]
    exact (tailOne_apply U₀ m hm_ge m).trans (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
  have hSlast : S.toFin (m + 1) (Fin.last m) = 0 :=
    toFin_last_eq_zero_of_le (le_trans (le_max_left _ _) hm_ge)
  have hTlast : T.toFin (m + 1) (Fin.last m) = 0 :=
    toFin_last_eq_zero_of_le (le_trans (le_max_right _ _) hm_ge)
  have hC_snoc :
      (sixVertexWeights q).rowWeight (m + 1) 1 0 y (fun k ↦ z k)
          (S.toFin (m + 1)) (U.toFin (m + 1)) =
        (sixVertexWeights q).rowWeight m 1 1 y (fun k ↦ z k)
            (S.toFin m) (U.toFin m) *
          ((1 - q) * z m / (y - q * z m)) := by
    rw [VertexWeights.rowWeight_snoc, Finset.sum_eq_single (1 : Fin 2)]
    · rw [hSlast, hUlast, toFin_succ_comp_castSucc, toFin_succ_comp_castSucc]
      simp only [Fin.val_last, sixVertexWeights_0110]
      rfl
    · intro c _ hc1
      have hc0 : c = 0 := by fin_cases c <;> simp_all
      rw [hSlast, hUlast, hc0, sixVertexWeights_eq_zero_of_ne q y _ (by decide), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ (1 : Fin 2)) h
  have hD_snoc :
      (sixVertexDotWeights q).rowWeight (m + 1) 1 1 x (fun k ↦ z k)
          (U.toFin (m + 1)) (T.toFin (m + 1)) =
        (sixVertexDotWeights q).rowWeight m 1 0 x (fun k ↦ z k)
            (U.toFin m) (T.toFin m) *
          ((1 - q) * x / (x - z m)) := by
    rw [VertexWeights.rowWeight_snoc, Finset.sum_eq_single (0 : Fin 2)]
    · rw [hTlast, hUlast, toFin_succ_comp_castSucc, toFin_succ_comp_castSucc]
      simp only [Fin.val_last, sixVertexDotWeights_1001]
      rfl
    · intro c _ hc0
      have hc1 : c = 1 := by fin_cases c <;> simp_all
      rw [hTlast, hUlast, hc1, sixVertexDotWeights_eq_zero_of_ne q x _ (by decide), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ (0 : Fin 2)) h
  have hU_tail : ∀ k : Fin m, M ≤ (k : ℕ) → U.toFin m k = 0 := by
    intro k hk
    ext
    simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_zero]
    rw [tailOne_apply, ite_eq_right_iff.mpr (by omega)]
    exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le (le_trans U₀.2 hk)
  have hS_tail : ∀ k : Fin m, M ≤ (k : ℕ) → S.toFin m k = 0 := by
    intro k hk
    ext
    simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_zero]
    exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le
      (le_trans (le_max_left _ _) hk)
  have hT_tail : ∀ k : Fin m, M ≤ (k : ℕ) → T.toFin m k = 0 := by
    intro k hk
    ext
    simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_zero]
    exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le
      (le_trans (le_max_right _ _) hk)
  have hC_tail := rowWeight_rightOne_tail_zero_eq (sixVertexWeights_isConserving q)
    hm_ge 1 y z (S.toFin m) (U.toFin m) hS_tail hU_tail
  have hD_tail := rowWeight_rightZero_tail_zero_eq (sixVertexDotWeights_isConserving q)
    hm_ge 1 x z (U.toFin m) (T.toFin m) hU_tail hT_tail
  have hU_head : (fun k : Fin M ↦ U.toFin m ⟨k, lt_of_lt_of_le k.2 hm_ge⟩) = U₀.1.toFin M := by
    funext k
    ext
    simp only [Combinatorics.BoundedString.toFin_apply_val]
    rw [tailOne_apply, ite_eq_right_iff.mpr (by omega)]
  have hS_head : (fun k : Fin M ↦ S.toFin m ⟨k, lt_of_lt_of_le k.2 hm_ge⟩) = S.toFin M := by
    funext k
    ext
    simp [Combinatorics.BoundedString.toFin_apply_val]
  have hT_head : (fun k : Fin M ↦ T.toFin m ⟨k, lt_of_lt_of_le k.2 hm_ge⟩) = T.toFin M := by
    funext k
    ext
    simp [Combinatorics.BoundedString.toFin_apply_val]
  rw [hU_head, hS_head] at hC_tail
  rw [hU_head, hT_head] at hD_tail
  simp only [sixVertexWeights_0101] at hC_tail
  simp only [sixVertexDotWeights_0000] at hD_tail
  rw [hC_snoc, hD_snoc, hC_tail, hD_tail]
  have hprod :
      (∏ k ∈ Finset.Ico M m, (y - z k) / (y - q * z k)) *
          (∏ k ∈ Finset.Ico M m, (x - q * z k) / (x - z k)) =
        ∏ k ∈ Finset.Ico M m, sixVertexConvFactor q x y (z k) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [sixVertexConvFactor_def, mul_comm]
  have hfac :
      ((x - y) / (x - q * y)) * (((1 - q) * z m / (y - q * z m)) * ((1 - q) * x / (x - z m))) =
        ((1 - q) * x / (x - q * y)) * (1 - sixVertexConvFactor q x y (z m)) := by
    rw [sixVertexConvFactor_def]
    have hxm : x - z m ≠ 0 := hx m
    have hym : y - q * z m ≠ 0 := hqy m
    field_simp [hxm, hym]
    ring
  calc
    ((x - y) / (x - q * y)) *
        (((sixVertexWeights q).rowWeight M 1 1 y (fun k ↦ z k) (S.toFin M) (U₀.1.toFin M) *
            ∏ k ∈ Finset.Ico M m, (y - z k) / (y - q * z k)) *
          ((1 - q) * z m / (y - q * z m)) *
          (((sixVertexDotWeights q).rowWeight M 1 0 x (fun k ↦ z k) (U₀.1.toFin M) (T.toFin M) *
            ∏ k ∈ Finset.Ico M m, (x - q * z k) / (x - z k)) *
          ((1 - q) * x / (x - z m))))
        = (((sixVertexWeights q).rowWeight M 1 1 y (fun k ↦ z k) (S.toFin M) (U₀.1.toFin M) *
            (sixVertexDotWeights q).rowWeight M 1 0 x (fun k ↦ z k) (U₀.1.toFin M) (T.toFin M)) *
            (((x - y) / (x - q * y)) *
              (((1 - q) * z m / (y - q * z m)) * ((1 - q) * x / (x - z m))))) *
            ((∏ k ∈ Finset.Ico M m, (y - z k) / (y - q * z k)) *
              (∏ k ∈ Finset.Ico M m, (x - q * z k) / (x - z k))) := by
          ring
    _ = (((1 - q) * x / (x - q * y)) *
          ((sixVertexWeights q).rowWeight M 1 1 y (fun k ↦ z k) (S.toFin M) (U₀.1.toFin M) *
            (sixVertexDotWeights q).rowWeight M 1 0 x (fun k ↦ z k) (U₀.1.toFin M) (T.toFin M))) *
          (1 - sixVertexConvFactor q x y (z m)) *
          ∏ k ∈ Finset.Ico M m, sixVertexConvFactor q x y (z k) := by
        rw [hfac, hprod]
        ring

private theorem sixVertex_DDot_C_finite_eq {K : Type*} [Field K] (q x y : K) (z : ℕ → K)
    (S T : Combinatorics.BoundedString 1) {L : ℕ}
    (hL : max S.supportBound T.supportBound ≤ L)
    (hxy : x - q * y ≠ 0) (hx : ∀ k : ℕ, x - z k ≠ 0)
    (hqx : ∀ k : ℕ, x - q * z k ≠ 0) (hqy : ∀ k : ℕ, y - q * z k ≠ 0) :
    (∑ U : { U : Combinatorics.BoundedString 1 //
          U.supportBound ≤ max S.supportBound T.supportBound },
        (sixVertexDDotOp q x z (Finsupp.single S 1)) U.1 *
          (sixVertexCOp q y z (Finsupp.single T 1)) U.1) =
      (∑ U : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ L },
        ((x - y) / (x - q * y)) *
          ((sixVertexCOp q y z (Finsupp.single U.1 1)) S *
            (sixVertexDDotOp q x z (Finsupp.single U.1 1)) T)) +
      ((1 - q) * x / (x - q * y)) *
        ((sixVertexRowOp q (max S.supportBound T.supportBound) 1 1 y (fun k ↦ z k) *
          sixVertexDotRowOp q (max S.supportBound T.supportBound) 1 0 x (fun k ↦ z k))
          (S.toFin _) (T.toFin _)) *
        ∏ k ∈ Finset.Ico (max S.supportBound T.supportBound) L,
          sixVertexConvFactor q x y (z k) := by
  set M := max S.supportBound T.supportBound
  have hrel := congr_fun (congr_fun
    (sixVertexDotRowOp_11_rowOp_10 (L := L) (z := fun k : Fin L ↦ z k)
      hxy (fun k ↦ hx k) (fun k ↦ hqx k) (fun k ↦ hqy k))
    (S.toFin L)) (T.toFin L)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    sixVertexWeights_0101, sixVertexWeights_1001] at hrel
  have hlhs :
      (sixVertexDotRowOp q L 1 1 x (fun k ↦ z k) *
          sixVertexRowOp q L 1 0 y (fun k ↦ z k)) (S.toFin L) (T.toFin L) =
        ∑ U : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M },
          (sixVertexDDotOp q x z (Finsupp.single S 1)) U.1 *
            (sixVertexCOp q y z (Finsupp.single T 1)) U.1 := by
    rw [Matrix.mul_apply,
      ← Fintype.sum_equiv (Combinatorics.BoundedString.equivFinBounded 1 L) _ _ (fun _ ↦ rfl)]
    have hL_sum :
        (∑ U : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ L },
          sixVertexDotRowOp q L 1 1 x (fun k ↦ z k) (S.toFin L)
              (Combinatorics.BoundedString.equivFinBounded 1 L U) *
            sixVertexRowOp q L 1 0 y (fun k ↦ z k)
              (Combinatorics.BoundedString.equivFinBounded 1 L U) (T.toFin L)) =
          ∑ U : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ L },
            (sixVertexDDotOp q x z (Finsupp.single S 1)) U.1 *
              (sixVertexCOp q y z (Finsupp.single T 1)) U.1 := by
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      simp only [Combinatorics.BoundedString.equivFinBounded_apply,
        sixVertexDotRowOp_def, sixVertexRowOp_def, VertexWeights.rowOp_apply]
      rw [sixVertexDDotOp_apply_single_eq_rowWeight q x z
          (max_le (le_trans (le_max_left _ _) hL) U.2),
        sixVertexCOp_apply_single_eq_rowWeight q y z
          (max_le U.2 (le_trans (le_max_right _ _) hL))]
    rw [hL_sum]
    symm
    refine Finset.sum_bij_ne_zero (fun U _ _ ↦ ⟨U.1, le_trans U.2 hL⟩) ?_ ?_ ?_ ?_
    · intro U _ _; exact Finset.mem_univ _
    · intro U₁ _ _ U₂ _ _ h
      exact Subtype.ext (congrArg
        (Subtype.val : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ L } → _) h)
    · intro V _ hV
      have hle : V.1.supportBound ≤ M := by
        by_contra hgt
        have hlt : M < V.1.supportBound := Nat.lt_of_not_ge hgt
        rcases lt_or_ge S.supportBound V.1.supportBound with hSV | hVS
        · have h0 : (sixVertexDDotOp q x z (Finsupp.single S 1)) V.1 = 0 := by
            rw [sixVertexDDotOp_def,
              VertexWeights.infRowDualOpRightTop_apply_single (sixVertexDotWeights_isConserving q)]
            exact VertexWeights.infRowElem_eq_zero_of_rightTop_gt
              (sixVertexDotWeights_isConserving q) 1 x z hSV
          exact hV (by rw [h0, zero_mul])
        · have hTV : T.supportBound < V.1.supportBound := by omega
          have h0 : (sixVertexCOp q y z (Finsupp.single T 1)) V.1 = 0 := by
            rw [sixVertexCOp_def,
              VertexWeights.infRowOpRightZero_apply_single (sixVertexWeights_isConserving q)]
            exact VertexWeights.infRowElem_eq_zero_of_rightZero_gt
              (sixVertexWeights_isConserving q) 1 y z hTV
          exact hV (by rw [h0, mul_zero])
      exact ⟨⟨V.1, hle⟩, Finset.mem_univ _, hV, rfl⟩
    · intro _ _ _; rfl
  have hrhs1 :
      ((x - y) / (x - q * y)) *
          ((sixVertexRowOp q L 1 0 y (fun k ↦ z k) *
              sixVertexDotRowOp q L 1 1 x (fun k ↦ z k)) (S.toFin L) (T.toFin L)) =
        ∑ U : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ L },
          ((x - y) / (x - q * y)) *
            ((sixVertexCOp q y z (Finsupp.single U.1 1)) S *
              (sixVertexDDotOp q x z (Finsupp.single U.1 1)) T) := by
    rw [Matrix.mul_apply,
      ← Fintype.sum_equiv (Combinatorics.BoundedString.equivFinBounded 1 L) _ _ (fun _ ↦ rfl),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    simp only [Combinatorics.BoundedString.equivFinBounded_apply,
      sixVertexRowOp_def, sixVertexDotRowOp_def, VertexWeights.rowOp_apply]
    rw [sixVertexCOp_apply_single_eq_rowWeight q y z
        (max_le (le_trans (le_max_left _ _) hL) U.2),
      sixVertexDDotOp_apply_single_eq_rowWeight q x z
        (max_le U.2 (le_trans (le_max_right _ _) hL))]
  have htail := sixVertexRowOp_11_mul_dotRowOp_10_tail q x y z
    (le_max_left S.supportBound T.supportBound) (le_max_right S.supportBound T.supportBound) hL
  rw [hlhs, hrhs1, htail] at hrel
  rw [hrel, mul_assoc]

private theorem norm_tail_prod_le {q x y : ℂ} {z : ℕ → ℂ} {K₀ : ℕ} {ε : ℝ}
    (hε : ∀ k ≥ K₀, ‖sixVertexConvFactor q x y (z k)‖ < ε) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n ≥ max M K₀,
        ‖∏ k ∈ Finset.Ico M n, sixVertexConvFactor q x y (z k)‖ ≤ C * ε ^ (n - max M K₀) := by
  set K₁ := max M K₀
  refine ⟨∏ k ∈ Finset.Ico M K₁, ‖sixVertexConvFactor q x y (z k)‖,
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _, fun n hn ↦ ?_⟩
  rw [← Finset.prod_Ico_consecutive (fun k ↦ sixVertexConvFactor q x y (z k))
    (le_max_left M K₀) hn, norm_mul, norm_prod, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  calc
    ∏ k ∈ Finset.Ico K₁ n, ‖sixVertexConvFactor q x y (z k)‖
        ≤ ∏ _ ∈ Finset.Ico K₁ n, ε := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          exact le_of_lt (hε k (le_trans (le_max_right M K₀) hk.1))
    _ = ε ^ (n - K₁) := by
          rw [Finset.prod_const, Nat.card_Ico]

/-- Summability (`HasSum`) form of the infinite-volume exchange relation between `sixVertexDDotOp`
and `sixVertexCOp` over `ℂ`, assuming uniform geometric decay of `sixVertexConvFactor` from some
column `K₀` onward. -/
theorem sixVertex_DDot_C_hasSum_of_tail (q x y : ℂ) (z : ℕ → ℂ)
    (S T : Combinatorics.BoundedString 1)
    (hxy : x - q * y ≠ 0) (hx : ∀ k : ℕ, x - z k ≠ 0)
    (hqx : ∀ k : ℕ, x - q * z k ≠ 0) (hqy : ∀ k : ℕ, y - q * z k ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧ ∀ k ≥ K₀, ‖sixVertexConvFactor q x y (z k)‖ < ε) :
    HasSum
      (fun U : Combinatorics.BoundedString 1 ↦
        ((x - y) / (x - q * y)) *
          ((sixVertexCOp q y z (Finsupp.single U 1)) S *
            (sixVertexDDotOp q x z (Finsupp.single U 1)) T))
      (∑ U : { U : Combinatorics.BoundedString 1 //
          U.supportBound ≤ max S.supportBound T.supportBound },
        (sixVertexDDotOp q x z (Finsupp.single S 1)) U.1 *
          (sixVertexCOp q y z (Finsupp.single T 1)) U.1) := by
  set M := max S.supportBound T.supportBound
  let g : Combinatorics.BoundedString 1 → ℂ := fun U ↦
    ((x - y) / (x - q * y)) *
      ((sixVertexCOp q y z (Finsupp.single U 1)) S *
        (sixVertexDDotOp q x z (Finsupp.single U 1)) T)
  let LHS : ℂ := ∑ U : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M },
    (sixVertexDDotOp q x z (Finsupp.single S 1)) U.1 *
      (sixVertexCOp q y z (Finsupp.single T 1)) U.1
  rcases htail with ⟨K₀, ε, hε1, hε⟩
  have hε_pos : 0 < ε := lt_of_le_of_lt (norm_nonneg _) (hε K₀ (le_refl K₀))
  have hε0 : 0 ≤ ε := le_of_lt hε_pos
  obtain ⟨C, hC0, hC⟩ := norm_tail_prod_le hε M
  set K₁ := max M K₀
  let fTail :
      { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M } × ℕ →
        Combinatorics.BoundedString 1 :=
    fun p ↦ tailOne p.1 (M + p.2) (Nat.le_add_right M p.2)
  have hfTail_inj : Function.Injective fTail := tailOne_injective M
  have hsum_tail_row :
      ∀ U₀ : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M },
        Summable (fun d : ℕ ↦ g (fTail (U₀, d))) := by
    intro U₀
    let A₀ : ℂ := ((1 - q) * x / (x - q * y)) *
      ((sixVertexWeights q).rowWeight M 1 1 y (fun k ↦ z k) (S.toFin M) (U₀.1.toFin M) *
        (sixVertexDotWeights q).rowWeight M 1 0 x (fun k ↦ z k) (U₀.1.toFin M) (T.toFin M))
    have hgeom : Summable (fun d : ℕ ↦ ‖A₀‖ * 2 * C * ε ^ (M + d - K₁)) := by
      have hshift :
          Summable (fun d : ℕ ↦ (‖A₀‖ * 2 * C) * ε ^ d) :=
        (summable_geometric_of_lt_one hε0 hε1).mul_left _
      refine (summable_nat_add_iff (K₁ - M)).mp ?_
      have heq :
          (fun d : ℕ ↦ ‖A₀‖ * 2 * C * ε ^ (M + (d + (K₁ - M)) - K₁)) =
            fun d : ℕ ↦ (‖A₀‖ * 2 * C) * ε ^ d := by
        funext d
        have hsub : M + (d + (K₁ - M)) - K₁ = d := by omega
        rw [hsub, mul_assoc]
      rw [heq]
      exact hshift
    refine Summable.of_norm_bounded_eventually_nat hgeom ?_
    rw [Filter.eventually_atTop]
    refine ⟨K₁ - M, fun d hd ↦ ?_⟩
    have hd_ge : M + d ≥ K₁ := by omega
    have hev := term_tailOne_eval q x y z U₀ d hx hqy
    dsimp only [g, fTail, A₀]
    rw [hev, norm_mul, norm_mul]
    have h1 : ‖1 - sixVertexConvFactor q x y (z (M + d))‖ ≤ 2 := by
      have hbd : ‖sixVertexConvFactor q x y (z (M + d))‖ ≤ 1 :=
        le_of_lt (lt_trans (hε (M + d) (le_trans (le_max_right M K₀) hd_ge)) hε1)
      calc
        ‖1 - sixVertexConvFactor q x y (z (M + d))‖
            ≤ ‖(1 : ℂ)‖ + ‖sixVertexConvFactor q x y (z (M + d))‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (by simp) hbd
        _ = 2 := by norm_num
    have h2 := hC (M + d) hd_ge
    calc
      ‖A₀‖ * ‖1 - sixVertexConvFactor q x y (z (M + d))‖ *
          ‖∏ k ∈ Finset.Ico M (M + d), sixVertexConvFactor q x y (z k)‖
          ≤ ‖A₀‖ * 2 * (C * ε ^ (M + d - K₁)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (by norm_num))
      _ = ‖A₀‖ * 2 * C * ε ^ (M + d - K₁) := by ring
  have hsum_range : Summable (Set.indicator (Set.range fTail) g) := by
    have hrow_ind :
        ∀ U₀ : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M },
          Summable (Set.indicator (Set.range (fun d : ℕ ↦ fTail (U₀, d))) g) := by
      intro U₀
      have hinj_row : Function.Injective (fun d : ℕ ↦ fTail (U₀, d)) :=
        fun d₁ d₂ hd ↦ congrArg Prod.snd (hfTail_inj hd)
      let e : ℕ ≃ Set.range (fun d : ℕ ↦ fTail (U₀, d)) :=
        Equiv.ofInjective (fun d : ℕ ↦ fTail (U₀, d)) hinj_row
      have hinj_on : Summable (fun U : Set.range (fun d : ℕ ↦ fTail (U₀, d)) ↦ g U.1) :=
        e.summable_iff.mp (hsum_tail_row U₀)
      exact (summable_subtype_iff_indicator).mp hinj_on
    have hind_sum :
        Set.indicator (Set.range fTail) g =
          fun U ↦ ∑ U₀ : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M },
            Set.indicator (Set.range (fun d : ℕ ↦ fTail (U₀, d))) g U := by
      funext U
      by_cases hU : U ∈ Set.range fTail
      · rcases hU with ⟨⟨V₀, d⟩, rfl⟩
        rw [Set.indicator_of_mem (Set.mem_range_self (V₀, d))]
        symm
        rw [Finset.sum_eq_single V₀]
        · rw [Set.indicator_of_mem (Set.mem_range_self d)]
        · intro U₀ _ hne
          rw [Set.indicator_of_notMem]
          rintro ⟨d', hd'⟩
          exact hne (congrArg Prod.fst (hfTail_inj hd'))
        · intro h
          exact absurd (Finset.mem_univ V₀) h
      · rw [Set.indicator_of_notMem hU]
        symm
        refine Finset.sum_eq_zero fun U₀ _ ↦ ?_
        rw [Set.indicator_of_notMem]
        rintro ⟨d, rfl⟩
        exact hU ⟨(U₀, d), rfl⟩
    rw [hind_sum]
    exact summable_sum fun U₀ _ ↦ hrow_ind U₀
  let s₀ : Finset (Combinatorics.BoundedString 1) :=
    Finset.univ.image
      (Subtype.val : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M } → _)
  have hsum_s₀ : Summable (Set.indicator (s₀ : Set (Combinatorics.BoundedString 1)) g) :=
    summable_of_ne_finset_zero (s := s₀) fun U hU ↦ Set.indicator_of_notMem hU g
  have hg_eq : g = Set.indicator (s₀ : Set _) g + Set.indicator (Set.range fTail) g := by
    funext U
    simp only [Pi.add_apply]
    by_cases hU0 : U.supportBound ≤ M
    · have hm0 : U ∈ (s₀ : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_univ (⟨U, hU0⟩ :
            { U : Combinatorics.BoundedString 1 // U.supportBound ≤ M })))
      have hm1 : U ∉ Set.range fTail := by
        rintro ⟨⟨U₀, d⟩, rfl⟩
        have hsb := tailOne_supportBound U₀ (M + d) (Nat.le_add_right M d)
        change (tailOne U₀ (M + d) _).supportBound ≤ M at hU0
        omega
      rw [Set.indicator_of_mem hm0, Set.indicator_of_notMem hm1, add_zero]
    · have hm0 : U ∉ (s₀ : Set _) := by
        intro hmem
        rw [Finset.mem_coe, Finset.mem_image] at hmem
        rcases hmem with ⟨V, _, rfl⟩
        exact hU0 V.2
      rw [Set.indicator_of_notMem hm0, zero_add]
      by_cases hm1 : U ∈ Set.range fTail
      · rw [Set.indicator_of_mem hm1]
      · rw [Set.indicator_of_notMem hm1]
        have hMlt : M < U.supportBound := Nat.lt_of_not_ge hU0
        have hgap : ∃ k : ℕ, M ≤ k ∧ k < U.supportBound - 1 ∧ U k ≠ 0 := by
          by_contra hnogap
          push Not at hnogap
          have hm_ge : M ≤ U.supportBound - 1 := by omega
          let U₀ : Combinatorics.BoundedString 1 := Combinatorics.BoundedString.ofFin (U.toFin M)
          have hU₀ : U₀.supportBound ≤ M := Combinatorics.BoundedString.supportBound_ofFin_le _
          have hUlast : U (U.supportBound - 1) = 1 := by
            have hne : U (U.supportBound - 1) ≠ 0 := by
              intro h0
              have hle : U.supportBound ≤ U.supportBound - 1 := by
                rw [Combinatorics.BoundedString.supportBound_le_iff]
                intro i hi
                by_cases him : i = U.supportBound - 1
                · exact him ▸ h0
                · exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le (by omega)
              omega
            have hle1 : U (U.supportBound - 1) ≤ 1 := U.apply_le _
            omega
          have hUeq :
              tailOne ⟨U₀, hU₀⟩ (M + (U.supportBound - 1 - M)) (Nat.le_add_right M _) = U := by
            ext i
            rw [tailOne_apply]
            have hadd : M + (U.supportBound - 1 - M) = U.supportBound - 1 := by omega
            rw [hadd]
            split_ifs with him
            · rw [him, hUlast]
            · by_cases hiM : i < M
              · simp [U₀, Combinatorics.BoundedString.ofFin_apply, hiM,
                  Combinatorics.BoundedString.toFin_apply_val]
              · have hi0 : U₀ i = 0 :=
                  Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le
                    (le_trans hU₀ (by omega))
                rw [hi0]
                by_cases hilt : i < U.supportBound - 1
                · exact (hnogap i (by omega) hilt).symm
                · exact (Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le
                    (by omega)).symm
          exact hm1 ⟨(⟨U₀, hU₀⟩, U.supportBound - 1 - M), hUeq⟩
        rcases hgap with ⟨k, hkM, hkm, hkU⟩
        rcases le_or_gt S.supportBound T.supportBound with hST | hTS
        · have hTU : T.supportBound < U.supportBound := by omega
          have hkT : T.supportBound ≤ k := by omega
          have h0 := ddot_op_tail_vanish q x z hTU ⟨k, hkT, hkm, hkU⟩
          simp only [g, h0, mul_zero]
        · have hSU : S.supportBound < U.supportBound := by omega
          have hkS : S.supportBound ≤ k := by omega
          have h0 := c_op_tail_vanish q y z hSU ⟨k, hkS, hkm, hkU⟩
          simp only [g, h0, zero_mul, mul_zero]
  have hsum_g : Summable g := hg_eq ▸ (hsum_s₀.add hsum_range)
  let s : ℕ → Finset (Combinatorics.BoundedString 1) :=
    fun L ↦ Finset.univ.image
      (Subtype.val : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ L } → _)
  have hs_tendsto : Filter.Tendsto s Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro t
    refine ⟨t.sup Combinatorics.BoundedString.supportBound, fun L hL U hU ↦ ?_⟩
    rw [Finset.mem_image]
    have hUL : U.supportBound ≤ L := le_trans (Finset.le_sup hU) hL
    exact ⟨⟨U, hUL⟩, Finset.mem_univ _, rfl⟩
  have ht1 : Filter.Tendsto (fun L ↦ ∑ U ∈ s L, g U) Filter.atTop (𝓝 (∑' U, g U)) :=
    hsum_g.hasSum.comp hs_tendsto
  let errM : ℂ := ((1 - q) * x / (x - q * y)) *
    ((sixVertexRowOp q M 1 1 y (fun k ↦ z k) *
      sixVertexDotRowOp q M 1 0 x (fun k ↦ z k)) (S.toFin M) (T.toFin M))
  have herr_tendsto :
      Filter.Tendsto
        (fun L : ℕ ↦ errM * ∏ k ∈ Finset.Ico M L, sixVertexConvFactor q x y (z k))
        Filter.atTop (𝓝 0) := by
    have hprod0 :
        Filter.Tendsto
          (fun L : ℕ ↦ ∏ k ∈ Finset.Ico M L, sixVertexConvFactor q x y (z k))
          Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (g := fun n : ℕ ↦ C * ε ^ (n - K₁))
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · rw [Filter.eventually_atTop]
        exact ⟨K₁, fun n hn ↦ hC n hn⟩
      · have hpow : Filter.Tendsto (fun n : ℕ ↦ C * ε ^ (n - K₁)) Filter.atTop (𝓝 (C * 0)) := by
          refine Filter.Tendsto.const_mul C ?_
          have h0 : Filter.Tendsto (fun n : ℕ ↦ ε ^ n) Filter.atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε1
          exact (Filter.tendsto_add_atTop_iff_nat K₁).mp (by
            simpa [Nat.add_sub_cancel] using h0)
        simpa using hpow
    simpa using Filter.Tendsto.const_mul errM hprod0
  have ht2 : Filter.Tendsto (fun L ↦ ∑ U ∈ s L, g U) Filter.atTop (𝓝 LHS) := by
    have heq :
        ∀ᶠ L in Filter.atTop,
          (∑ U ∈ s L, g U) =
            LHS - errM * ∏ k ∈ Finset.Ico M L, sixVertexConvFactor q x y (z k) := by
      rw [Filter.eventually_atTop]
      refine ⟨M, fun L hL ↦ ?_⟩
      have hs_eq :
          (∑ U ∈ s L, g U) =
            ∑ U : { U : Combinatorics.BoundedString 1 // U.supportBound ≤ L }, g U.1 := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Subtype.ext hab
      have hfin := sixVertex_DDot_C_finite_eq q x y z S T hL hxy hx hqx hqy
      change LHS = (∑ U : { U // U.supportBound ≤ L }, g U.1) +
        errM * ∏ k ∈ Finset.Ico M L, sixVertexConvFactor q x y (z k) at hfin
      rw [hs_eq]
      exact eq_sub_of_add_eq hfin.symm
    have hlim : Filter.Tendsto
        (fun L ↦ LHS - errM * ∏ k ∈ Finset.Ico M L, sixVertexConvFactor q x y (z k))
        Filter.atTop (𝓝 (LHS - 0)) := Filter.Tendsto.const_sub LHS herr_tendsto
    rw [sub_zero] at hlim
    exact hlim.congr' (heq.mono fun _ h ↦ h.symm)
  have htsum_eq : ∑' U, g U = LHS := tendsto_nhds_unique ht1 ht2
  have hres : HasSum g LHS := htsum_eq ▸ hsum_g.hasSum
  exact hres

/-- Infinite-volume `tsum` exchange relation between `sixVertexDDotOp q x z` and
`sixVertexCOp q y z` over `ℂ`, assuming uniform geometric decay of `sixVertexConvFactor` from some
column `K₀` onward. -/
theorem sixVertex_DDot_C_comm_of_tail (q x y : ℂ) (z : ℕ → ℂ)
    (S T : Combinatorics.BoundedString 1)
    (hxy : x - q * y ≠ 0) (hx : ∀ k : ℕ, x - z k ≠ 0)
    (hqx : ∀ k : ℕ, x - q * z k ≠ 0) (hqy : ∀ k : ℕ, y - q * z k ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧ ∀ k ≥ K₀, ‖sixVertexConvFactor q x y (z k)‖ < ε) :
    (∑ U : { U : Combinatorics.BoundedString 1 //
          U.supportBound ≤ max S.supportBound T.supportBound },
        (sixVertexDDotOp q x z (Finsupp.single S 1)) U.1 *
          (sixVertexCOp q y z (Finsupp.single T 1)) U.1) =
      ∑' U : Combinatorics.BoundedString 1,
        ((x - y) / (x - q * y)) *
          ((sixVertexCOp q y z (Finsupp.single U 1)) S *
            (sixVertexDDotOp q x z (Finsupp.single U 1)) T) :=
  (sixVertex_DDot_C_hasSum_of_tail q x y z S T hxy hx hqx hqy htail).tsum_eq.symm

/-- Infinite-volume exchange relation between `sixVertexDDotOp q x z` and `sixVertexCOp q y z`
over `ℂ`, under uniform geometric decay `‖sixVertexConvFactor q x y (z k)‖ < ε < 1` for all
columns `k`. -/
theorem sixVertex_DDot_C_comm (q x y : ℂ) (z : ℕ → ℂ)
    (S T : Combinatorics.BoundedString 1)
    (hxy : x - q * y ≠ 0) (hx : ∀ k : ℕ, x - z k ≠ 0)
    (hqx : ∀ k : ℕ, x - q * z k ≠ 0) (hqy : ∀ k : ℕ, y - q * z k ≠ 0)
    (hbound : ∃ ε : ℝ, ε < 1 ∧ ∀ k : ℕ, ‖sixVertexConvFactor q x y (z k)‖ < ε) :
    (∑ U : { U : Combinatorics.BoundedString 1 //
          U.supportBound ≤ max S.supportBound T.supportBound },
        (sixVertexDDotOp q x z (Finsupp.single S 1)) U.1 *
          (sixVertexCOp q y z (Finsupp.single T 1)) U.1) =
      ∑' U : Combinatorics.BoundedString 1,
        ((x - y) / (x - q * y)) *
          ((sixVertexCOp q y z (Finsupp.single U 1)) S *
            (sixVertexDDotOp q x z (Finsupp.single U 1)) T) :=
  let ⟨ε, hε1, hε⟩ := hbound
  sixVertex_DDot_C_comm_of_tail q x y z S T hxy hx hqx hqy ⟨0, ε, hε1, fun k _ ↦ hε k⟩

end InfiniteExchange

/-! ### 5. Infinite-spectral-parameter $q$-exchange relation -/

section InftyRowAlgebra

variable {K : Type*} [Field K]

/-- Finite-volume row transfer matrix for the $y \to \infty$ degenerate six-vertex weights
`sixVertexInftyWeights q`. -/
def sixVertexInftyRowOp (q : K) (L : ℕ) (a b : Fin 2) (x : K) (z : Fin L → K) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) K :=
  (sixVertexInftyWeights q).rowOp L a b x z

/-- Definitional unfolding of `sixVertexInftyRowOp`. -/
theorem sixVertexInftyRowOp_def (q : K) (L : ℕ) (a b : Fin 2) (x : K) (z : Fin L → K) :
    sixVertexInftyRowOp q L a b x z = (sixVertexInftyWeights q).rowOp L a b x z := by
  rfl

/-- Entrywise evaluation of `sixVertexInftyRowOp`. -/
@[simp]
theorem sixVertexInftyRowOp_apply (q : K) (L : ℕ) (a b : Fin 2) (x : K) (z : Fin L → K)
    (j i : Fin L → Fin 2) :
    sixVertexInftyRowOp q L a b x z j i = (sixVertexInftyWeights q).rowWeight L a b x z j i := by
  rw [sixVertexInftyRowOp_def, VertexWeights.rowOp_apply]

/-- `sixVertexInftyRowOp` is independent of the horizontal spectral parameter `x` and vertical
column parameters `z`. -/
theorem sixVertexInftyRowOp_indep (q : K) (L : ℕ) (a b : Fin 2) (x₁ x₂ : K)
    (z₁ z₂ : Fin L → K) :
    sixVertexInftyRowOp q L a b x₁ z₁ = sixVertexInftyRowOp q L a b x₂ z₂ := by
  rw [sixVertexInftyRowOp_def, sixVertexInftyRowOp_def]
  ext j i
  rw [VertexWeights.rowOp_apply, VertexWeights.rowOp_apply,
    VertexWeights.rowWeight_def, VertexWeights.rowWeight_def]
  have hmat :
      ∀ (M : ℕ) (z₁' z₂' : Fin M → K) (j' i' : Fin M → Fin 2),
        (sixVertexInftyWeights q).rowMat M x₁ z₁' j' i' =
          (sixVertexInftyWeights q).rowMat M x₂ z₂' j' i' := by
    intro M
    induction M with
    | zero =>
      intro _ _ _ _
      simp
    | succ M ih =>
      intro z₁' z₂' j' i'
      rw [VertexWeights.rowMat_succ, VertexWeights.rowMat_succ,
        ih (z₁' ∘ Fin.succ) (z₂' ∘ Fin.succ) (j' ∘ Fin.succ) (i' ∘ Fin.succ)]
      have hv :
          (sixVertexInftyWeights q).vertexMat x₁ (z₁' 0) (j' 0) (i' 0) =
            (sixVertexInftyWeights q).vertexMat x₂ (z₂' 0) (j' 0) (i' 0) := by
        ext r s
        simp [VertexWeights.vertexMat_apply, sixVertexInftyWeights_def]
      rw [hv]
  rw [hmat L z₁ z₂ j i]

/-- Finite-volume $q$-exchange relation for `sixVertexInftyRowOp` when `q ≠ 0`:
`q • (T_{1,1}^∞ * T_{1,0}^∞) = T_{1,0}^∞ * T_{1,1}^∞`. -/
theorem sixVertexInftyRowOp_qexchange {q : K} (hq : q ≠ 0) (L : ℕ) (x y : K)
    (z : Fin L → K) :
    q • (sixVertexInftyRowOp q L 1 1 x z * sixVertexInftyRowOp q L 1 0 y z) =
      sixVertexInftyRowOp q L 1 0 y z * sixVertexInftyRowOp q L 1 1 x z := by
  rw [sixVertexInftyRowOp_def, sixVertexInftyRowOp_def]
  have hrtt := VertexWeights.rowOp_rtt
    (fun k : Fin L ↦ sixVertexInftyWeights_satisfiesYBEAt (x := x) (y := y) (z := z k) hq)
    1 1 1 0
  have hlhs :
      (∑ c₁ : Fin 2, ∑ c₂ : Fin 2,
          (sixVertexInftyWeights q).weight x y 1 1 c₂ c₁ •
            ((sixVertexInftyWeights q).rowOp L c₁ 1 x z *
              (sixVertexInftyWeights q).rowOp L c₂ 0 y z)) =
        (sixVertexInftyWeights q).rowOp L 1 1 x z * (sixVertexInftyWeights q).rowOp L 1 0 y z := by
    simp [Fin.sum_univ_two, (sixVertexInftyWeights_isConserving q).eq_zero_of_ne]
  have hrhs :
      (∑ c₁ : Fin 2, ∑ c₂ : Fin 2,
          (sixVertexInftyWeights q).weight x y c₂ c₁ 0 1 •
            ((sixVertexInftyWeights q).rowOp L 1 c₂ y z *
              (sixVertexInftyWeights q).rowOp L 1 c₁ x z)) =
        (1 / q) • ((sixVertexInftyWeights q).rowOp L 1 0 y z *
          (sixVertexInftyWeights q).rowOp L 1 1 x z) := by
    simp [Fin.sum_univ_two, (sixVertexInftyWeights_isConserving q).eq_zero_of_ne, add_comm]
  rw [hlhs, hrhs] at hrtt
  have hqsmul := congrArg (q • ·) hrtt
  simpa [smul_smul, mul_inv_cancel₀ hq] using hqsmul

end InftyRowAlgebra

end VertexModel
