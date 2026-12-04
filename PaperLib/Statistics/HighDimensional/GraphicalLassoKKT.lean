/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Analysis.Matrix.SubmatrixNorms
public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.Statistics.HighDimensional.GraphicalLasso
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Graphical Lasso Convex Objective, Subdifferential KKT Theory, and Existence

Entrywise $\ell_\infty$ matrix norm compatibility algebra, Kronecker principal submatrix
invertibility, and convex optimization foundations for the Graphical Lasso estimator under
standard Lean axioms:

1. **Entrywise max norm & Kronecker helpers** (`\label{prop:stat-glasso-entrymax-kron}`):
   strict characterization, difference triangle inequality, compact closed $\ell_\infty$ balls,
   mixed $\ell_1$/$\ell_\infty$ product bounds, row/column sparsity bounds, positivity of
   `maxRowL1Norm` on positive-definite matrices, `(R ⊗ₖ R) *ᵥ Function.uncurry Δ =
   Function.uncurry (R * Δ * Rᵀ)`, and positive definiteness / invertibility of principal
   submatrices of `R ⊗ₖ R`.
2. **Graphical Lasso objective, KKT subdifferential, existence & uniqueness**
   (`\label{def:stat-glasso-obj-subgrad}`, `\label{thm:stat-glasso-kkt-opt}`,
   `\label{thm:stat-glasso-exist-kkt}`, `\label{prop:stat-glasso-fintwo-id}`):
   `Matrix.offDiagL1Norm`, `Matrix.graphicalLassoObj`, `Matrix.IsGraphicalLassoSubgrad`, global
   and restricted KKT strict sufficiency, identity-minimizer threshold, PSD coercivity, global and
   restricted existence/uniqueness, restricted KKT necessity, and a `Fin 2` minimizer check.

## Main declarations

- `Matrix.entryMaxNorm_mul_le_maxRowL1Norm_mul_entryMaxNorm`,
  `Matrix.entryMaxNorm_mul_le_entryMaxNorm_mul_maxColL1Norm`,
  `Matrix.maxRowL1Norm_le_rowSupportCard_mul_entryMaxNorm`, `Matrix.kronecker_mulVec_uncurry`,
  `Matrix.posDef_kronecker_submatrix`, `Matrix.isUnit_kronecker_submatrix`
- `Matrix.offDiagL1Norm`, `Matrix.graphicalLassoObj`, `Matrix.IsGraphicalLassoSubgrad`
- `Matrix.isMinOn_graphicalLassoObj_of_kkt`, `Matrix.isMinOn_graphicalLassoObj_restricted_of_kkt`,
  `Matrix.isMinOn_graphicalLassoObj_one_of_offDiag_le`
- `Matrix.existsUnique_isMinOn_graphicalLassoObj`,
  `Matrix.existsUnique_isMinOn_graphicalLassoObj_restricted`,
  `Matrix.exists_kkt_of_isMinOn_graphicalLassoObj_restricted`,
  `Matrix.graphicalLassoObj_one_finTwo_unique_min`
-/

public section
noncomputable section
open Filter Topology
open scoped Kronecker Matrix NNReal

namespace Matrix

/-! ### 1. Entrywise Max Norm Extensions, Mixed Matrix Bounds, and Kronecker Helpers -/

section EntryMaxAndKronecker

/-- Strict upper-bound characterization of `Matrix.entryMaxNorm`. -/
theorem entryMaxNorm_lt_iff {ι κ : Type*} [Finite ι] [Finite κ] (A : Matrix ι κ ℝ) {c : ℝ} :
    entryMaxNorm A < c ↔ 0 < c ∧ ∀ i j, |A i j| < c := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  refine ⟨fun h ↦ ⟨(entryMaxNorm_nonneg A).trans_lt h,
      fun i j ↦ (abs_entry_le_entryMaxNorm A i j).trans_lt h⟩, fun ⟨hc, hij⟩ ↦ ?_⟩
  rw [entryMaxNorm_def]
  refine NNReal.coe_lt_coe.mpr ((Finset.sup_lt_iff (show (0 : ℝ≥0) < ⟨c, hc.le⟩ from hc)).mpr
    fun p _ ↦ Subtype.mk_lt_mk.mpr (by simpa only [coe_nnNorm, Real.norm_eq_abs] using hij p.1 p.2))

/-- Difference triangle inequality for `Matrix.entryMaxNorm`. -/
theorem entryMaxNorm_sub_le {ι κ : Type*} [Finite ι] [Finite κ] (A B : Matrix ι κ ℝ) :
    entryMaxNorm (A - B) ≤ entryMaxNorm A + entryMaxNorm B := by
  simpa only [sub_eq_add_neg, entryMaxNorm_neg] using entryMaxNorm_add_le A (-B)

/-- Symmetry of `Matrix.entryMaxNorm` under subtraction. -/
theorem entryMaxNorm_sub_comm {ι κ : Type*} [Finite ι] [Finite κ] (A B : Matrix ι κ ℝ) :
    entryMaxNorm (A - B) = entryMaxNorm (B - A) := by rw [← entryMaxNorm_neg, neg_sub]

/-- Closed `entryMaxNorm`-balls in `Matrix ι κ ℝ` are compact. -/
theorem isCompact_closedBall_entryMaxNorm {ι κ : Type*} [Finite ι] [Finite κ]
    (A₀ : Matrix ι κ ℝ) (r : ℝ) :
    IsCompact {A : Matrix ι κ ℝ | entryMaxNorm (A - A₀) ≤ r} := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  have hcont : Continuous (fun A : Matrix ι κ ℝ ↦ entryMaxNorm (A - A₀)) :=
    continuous_entryMaxNorm.comp (by fun_prop)
  let bnd : ℝ := max (r + entryMaxNorm A₀) 0
  have hbox : IsCompact (Matrix.of ''
      (Set.univ.pi fun _ : ι ↦ Set.univ.pi fun _ : κ ↦ Set.Icc (-bnd) bnd)) :=
    (isCompact_univ_pi fun _ : ι ↦ isCompact_univ_pi fun _ : κ ↦ isCompact_Icc).image
      (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i))
  refine hbox.of_isClosed_subset (isClosed_le hcont continuous_const) fun A hA ↦
    ⟨fun i j ↦ A i j, fun i _ j _ ↦ abs_le.mp ?_, rfl⟩
  exact (( by simpa using abs_add_le (A i j - A₀ i j) (A₀ i j) :
    |A i j| ≤ |A i j - A₀ i j| + |A₀ i j|).trans (add_le_add
      ((abs_entry_le_entryMaxNorm (A - A₀) i j).trans hA)
      (abs_entry_le_entryMaxNorm A₀ i j))).trans (le_max_left _ _)

/-- Entrywise max norm is bounded above by the maximum row `ℓ¹` norm. -/
theorem entryMaxNorm_le_maxRowL1Norm {l m : Type*} [Fintype l] [Fintype m] (A : Matrix l m ℝ) :
    entryMaxNorm A ≤ maxRowL1Norm A := by
  rw [entryMaxNorm_le_iff]; refine ⟨maxRowL1Norm_nonneg A, fun i j ↦ ?_⟩
  have h1 : |A i j| ≤ rowL1Norm A i := by
    rw [rowL1Norm_def]
    simpa only [Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun k : m ↦ |A i k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  exact h1.trans (rowL1Norm_le_maxRowL1Norm A i)

/-- Entrywise max norm is bounded above by the maximum column `ℓ¹` norm. -/
theorem entryMaxNorm_le_maxColL1Norm {l m : Type*} [Fintype l] [Fintype m] (A : Matrix l m ℝ) :
    entryMaxNorm A ≤ maxColL1Norm A := by
  simpa only [entryMaxNorm_transpose, maxRowL1Norm_transpose] using entryMaxNorm_le_maxRowL1Norm Aᵀ

/-- Mixed matrix-product bound `‖A * B‖_∞ ≤ maxRowL1Norm A * ‖B‖_∞`. -/
theorem entryMaxNorm_mul_le_maxRowL1Norm_mul_entryMaxNorm {l m n : Type*}
    [Fintype l] [Fintype m] [Finite n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    entryMaxNorm (A * B) ≤ maxRowL1Norm A * entryMaxNorm B := by
  rw [entryMaxNorm_le_iff]
  refine ⟨mul_nonneg (maxRowL1Norm_nonneg A) (entryMaxNorm_nonneg B), fun i k ↦ ?_⟩
  calc |(A * B) i k| ≤ ∑ j : m, |A i j| * |B j k| := by
        rw [Matrix.mul_apply]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ (abs_mul _ _).le)
    _ ≤ ∑ j : m, |A i j| * entryMaxNorm B := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (abs_entry_le_entryMaxNorm B j k) (abs_nonneg _)
    _ = rowL1Norm A i * entryMaxNorm B := by simp [rowL1Norm_def, Finset.sum_mul]
    _ ≤ maxRowL1Norm A * entryMaxNorm B :=
        mul_le_mul_of_nonneg_right (rowL1Norm_le_maxRowL1Norm A i) (entryMaxNorm_nonneg B)

/-- Mixed matrix-product bound `‖A * B‖_∞ ≤ ‖A‖_∞ * maxColL1Norm B`. -/
theorem entryMaxNorm_mul_le_entryMaxNorm_mul_maxColL1Norm {l m n : Type*}
    [Finite l] [Fintype m] [Fintype n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    entryMaxNorm (A * B) ≤ entryMaxNorm A * maxColL1Norm B := by
  rw [← entryMaxNorm_transpose, transpose_mul]
  simpa only [maxRowL1Norm_transpose, entryMaxNorm_transpose, mul_comm] using
    entryMaxNorm_mul_le_maxRowL1Norm_mul_entryMaxNorm Bᵀ Aᵀ

/-- Row `ℓ¹` norm bound in terms of row support size `d` and `entryMaxNorm`. -/
theorem rowL1Norm_le_card_mul_entryMaxNorm {l m : Type*} [Finite l] [Fintype m]
    (Δ : Matrix l m ℝ) (i : l) {d : ℕ}
    (hs : ∃ s : Finset m, s.card ≤ d ∧ ∀ j : m, j ∉ s → Δ i j = 0) :
    rowL1Norm Δ i ≤ (d : ℝ) * entryMaxNorm Δ := by
  obtain ⟨s, hcard, hzero⟩ := hs
  calc rowL1Norm Δ i = ∑ j ∈ s, |Δ i j| := by
        simp only [rowL1Norm_def, Real.norm_eq_abs]
        exact (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [hzero j hj]).symm
    _ ≤ ∑ _j ∈ s, entryMaxNorm Δ := Finset.sum_le_sum fun j _ ↦ abs_entry_le_entryMaxNorm Δ i j
    _ ≤ (d : ℝ) * entryMaxNorm Δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (entryMaxNorm_nonneg Δ)

/-- Maximum row `ℓ¹` norm bound for matrices with at most `d` nonzeros per row. -/
theorem maxRowL1Norm_le_rowSupportCard_mul_entryMaxNorm {l m : Type*} [Fintype l] [Fintype m]
    (Δ : Matrix l m ℝ) {d : ℕ} (hs : ∀ i : l, ∃ s : Finset m, s.card ≤ d ∧ ∀ j ∉ s, Δ i j = 0) :
    maxRowL1Norm Δ ≤ (d : ℝ) * entryMaxNorm Δ :=
  (maxRowL1Norm_le_iff Δ).mpr ⟨mul_nonneg (Nat.cast_nonneg d) (entryMaxNorm_nonneg Δ),
    fun i ↦ rowL1Norm_le_card_mul_entryMaxNorm Δ i (hs i)⟩

/-- Column `ℓ¹` norm bound in terms of column support size `d` and `entryMaxNorm`. -/
theorem colL1Norm_le_card_mul_entryMaxNorm {l m : Type*} [Fintype l] [Finite m]
    (Δ : Matrix l m ℝ) (j : m) {d : ℕ} (hs : ∃ s : Finset l, s.card ≤ d ∧ ∀ i ∉ s, Δ i j = 0) :
    colL1Norm Δ j ≤ (d : ℝ) * entryMaxNorm Δ := by
  simpa only [← rowL1Norm_transpose, entryMaxNorm_transpose] using
    rowL1Norm_le_card_mul_entryMaxNorm Δᵀ j hs

/-- Maximum column `ℓ¹` norm bound for matrices with at most `d` nonzeros per column. -/
theorem maxColL1Norm_le_card_mul_entryMaxNorm {l m : Type*} [Fintype l] [Fintype m]
    (Δ : Matrix l m ℝ) {d : ℕ} (hs : ∀ j : m, ∃ s : Finset l, s.card ≤ d ∧ ∀ i ∉ s, Δ i j = 0) :
    maxColL1Norm Δ ≤ (d : ℝ) * entryMaxNorm Δ :=
  (maxColL1Norm_le_iff Δ).mpr ⟨mul_nonneg (Nat.cast_nonneg d) (entryMaxNorm_nonneg Δ),
    fun j ↦ colL1Norm_le_card_mul_entryMaxNorm Δ j (hs j)⟩

/-- Row `ℓ¹` sparsity bound from a pair finset `S_set` containing the support of `Δ`. -/
theorem maxRowL1Norm_le_of_support_subset {l m : Type*} [Fintype l] [Fintype m]
    [DecidableEq l] [DecidableEq m] (S_set : Finset (l × m)) (Δ : Matrix l m ℝ) {d : ℕ}
    (hdeg : ∀ i : l, (Finset.univ.filter fun j : m ↦ (i, j) ∈ S_set).card ≤ d)
    (hsupp : ∀ i j, (i, j) ∉ S_set → Δ i j = 0) :
    maxRowL1Norm Δ ≤ (d : ℝ) * entryMaxNorm Δ :=
  maxRowL1Norm_le_rowSupportCard_mul_entryMaxNorm Δ fun i ↦
    ⟨Finset.univ.filter fun j : m ↦ (i, j) ∈ S_set, hdeg i,
      fun j hj ↦ hsupp i j (by simpa using hj)⟩

/-- Positive-definite matrices over nonempty finite index types have `0 < maxRowL1Norm M`. -/
theorem maxRowL1Norm_pos_of_posDef {α : Type*} [Fintype α] [Nonempty α]
    {M : Matrix α α ℝ} (hM : M.PosDef) : 0 < maxRowL1Norm M := by
  obtain ⟨a⟩ := ‹Nonempty α›
  have h1 : |M a a| ≤ rowL1Norm M a := by
    rw [rowL1Norm_def]
    simpa only [Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun j : α ↦ |M a j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
  exact (hM.diag_pos (i := a)).trans_le
    ((le_abs_self _).trans (h1.trans (rowL1Norm_le_maxRowL1Norm M a)))

/-- Kronecker action `(R ⊗ₖ R) *ᵥ Function.uncurry Δ = Function.uncurry (R * Δ * Rᵀ)`. -/
theorem kronecker_mulVec_uncurry {ι : Type*} [Fintype ι] (R Δ : Matrix ι ι ℝ) :
    (R ⊗ₖ R) *ᵥ Function.uncurry Δ = Function.uncurry (R * Δ * Rᵀ) := by
  ext ⟨i, j⟩; simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ by
    dsimp only [Function.uncurry]; simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Principal submatrices of `R ⊗ₖ R` are positive definite whenever `R.PosDef`. -/
theorem posDef_kronecker_submatrix {ι : Type*} [Finite ι] {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (S : Set (ι × ι)) : ((R ⊗ₖ R).submatrix (Subtype.val : S → ι × ι) Subtype.val).PosDef :=
  (hR.kronecker hR).submatrix Subtype.coe_injective

/-- Principal submatrices of `R ⊗ₖ R` are invertible whenever `R.PosDef`. -/
theorem isUnit_kronecker_submatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R.PosDef) (S : Finset (ι × ι)) :
    IsUnit ((R ⊗ₖ R).submatrix (Subtype.val : ↥S → ι × ι) (Subtype.val : ↥S → ι × ι)) := by
  let _ := Fintype.ofFinite ι; exact (posDef_kronecker_submatrix hR (S : Set (ι × ι))).isUnit

end EntryMaxAndKronecker

/-! ### 2. Graphical Lasso Objective, KKT Optimality, Existence, and Uniqueness -/

section GraphicalLassoOptimality

/-- Difference triangle inequality for `Matrix.offDiagL1Norm`. -/
theorem offDiagL1Norm_sub_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    offDiagL1Norm (A - B) ≤ offDiagL1Norm A + offDiagL1Norm B := by
  simpa only [sub_eq_add_neg, offDiagL1Norm_neg] using offDiagL1Norm_add_le A (-B)

/-- Entrywise `ℓ₁` norm splits as diagonal `ℓ₁` sum plus `offDiagL1Norm`. -/
theorem entryL1Norm_eq_sum_diag_add_offDiagL1Norm {ι : Type*} [Fintype ι]
    (Θ : Matrix ι ι ℝ) : Θ.entryL1Norm = (∑ i : ι, |Θ i i|) + offDiagL1Norm Θ := by
  classical
  rw [entryL1Norm_def, offDiagL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    (Finset.add_sum_erase Finset.univ (fun j ↦ |Θ i j|) (Finset.mem_univ i)).symm

/-- `offDiagL1Norm Θ ≤ Θ.entryL1Norm`. -/
theorem offDiagL1Norm_le_entryL1Norm {ι : Type*} [Fintype ι] (Θ : Matrix ι ι ℝ) :
    offDiagL1Norm Θ ≤ Θ.entryL1Norm := by
  rw [entryL1Norm_eq_sum_diag_add_offDiagL1Norm]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- The Graphical Lasso convex objective `tr(S Θ) - log det(Θ) + γ ‖Θ‖_{1,off}`. -/
def graphicalLassoObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (γ : ℝ) (Θ : Matrix ι ι ℝ) : ℝ :=
  (S * Θ).trace - Real.log Θ.det + γ * offDiagL1Norm Θ

/-- Definitional expansion of `Matrix.graphicalLassoObj`. -/
theorem graphicalLassoObj_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (γ : ℝ) (Θ : Matrix ι ι ℝ) :
    graphicalLassoObj S γ Θ = (S * Θ).trace - Real.log Θ.det + γ * offDiagL1Norm Θ := by rfl

/-- Continuity of `Matrix.graphicalLassoObj S γ` on `{Θ | Θ.det ≠ 0}`. -/
theorem continuousOn_graphicalLassoObj_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (γ : ℝ) :
    ContinuousOn (graphicalLassoObj S γ) {Θ : Matrix ι ι ℝ | Θ.det ≠ 0} := by
  rw [funext (graphicalLassoObj_def S γ)]
  exact (((continuous_const.mul continuous_id).matrix_trace).continuousOn.sub
    (continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.log (continuous_id.matrix_det.comp continuous_subtype_val) fun x ↦ x.2))).add
    (continuous_const.mul continuous_offDiagL1Norm).continuousOn

/-- Strict convexity of `Matrix.graphicalLassoObj S γ` on `{Θ | Θ.PosDef}` for `0 ≤ γ`. -/
theorem strictConvexOn_graphicalLassoObj_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictConvexOn ℝ {Θ : Matrix ι ι ℝ | Θ.PosDef} (graphicalLassoObj S γ) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB hne a b ha hb hab ↦ ?_⟩
  have hlog := neg_log_det_convex_combination_lt hA hB hne ha hb hab
  have hpen := convexOn_offDiagL1Norm.2 (Set.mem_univ A) (Set.mem_univ B) ha.le hb.le hab
  have htr : (S * (a • A + b • B)).trace = a * (S * A).trace + b * (S * B).trace := by
    simp [mul_add, trace_add, trace_smul]
  simp only [graphicalLassoObj_def, smul_eq_mul] at hlog hpen ⊢; nlinarith

/-- Subgradient condition for `offDiagL1Norm` at `Θ`: `Z` vanishes on the diagonal, lies in
`[-1, 1]` off the diagonal, and equals `sign(Θ i j)` where `Θ i j ≠ 0`. -/
def IsGraphicalLassoSubgrad {ι : Type*} (Z Θ : Matrix ι ι ℝ) : Prop :=
  (∀ i : ι, Z i i = 0) ∧ (∀ i j : ι, i ≠ j → |Z i j| ≤ 1) ∧
    (∀ i j : ι, i ≠ j → Θ i j ≠ 0 → Z i j = if 0 < Θ i j then 1 else -1)

/-- Definitional expansion of `Matrix.IsGraphicalLassoSubgrad`. -/
theorem isGraphicalLassoSubgrad_def {ι : Type*} (Z Θ : Matrix ι ι ℝ) :
    IsGraphicalLassoSubgrad Z Θ = ((∀ i : ι, Z i i = 0) ∧ (∀ i j : ι, i ≠ j → |Z i j| ≤ 1) ∧
      (∀ i j : ι, i ≠ j → Θ i j ≠ 0 → Z i j = if 0 < Θ i j then 1 else -1)) := by rfl

/-- Equivalent characterization of `Matrix.IsGraphicalLassoSubgrad`. -/
@[simp, grind =] theorem isGraphicalLassoSubgrad_iff {ι : Type*} (Z Θ : Matrix ι ι ℝ) :
    IsGraphicalLassoSubgrad Z Θ ↔ (∀ i : ι, Z i i = 0) ∧ (∀ i j : ι, i ≠ j → |Z i j| ≤ 1) ∧
      (∀ i j : ι, i ≠ j → Θ i j ≠ 0 → Z i j = if 0 < Θ i j then 1 else -1) := by rfl

/-- Every `IsGraphicalLassoSubgrad Z Θ` has `entryMaxNorm Z ≤ 1`. -/
theorem IsGraphicalLassoSubgrad.entryMaxNorm_le_one {ι : Type*} [Finite ι]
    {Z Θ : Matrix ι ι ℝ} (hZ : IsGraphicalLassoSubgrad Z Θ) : entryMaxNorm Z ≤ 1 := by
  rw [entryMaxNorm_le_iff]; refine ⟨zero_le_one, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp [hZ.1 i]
  · exact hZ.2.1 i j hij

/-- Pairing `Z i j * Θ i j = |Θ i j|` on off-diagonal entries for `IsGraphicalLassoSubgrad Z Θ`. -/
theorem IsGraphicalLassoSubgrad.mul_eq_abs {ι : Type*} {Z Θ : Matrix ι ι ℝ}
    (hZ : IsGraphicalLassoSubgrad Z Θ) {i j : ι} (hij : i ≠ j) :
    Z i j * Θ i j = |Θ i j| := by
  by_cases h0 : Θ i j = 0
  · simp [h0]
  · rw [hZ.2.2 i j hij h0]
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · simp [hlt.not_gt, abs_of_neg hlt]
    · simp [hgt, abs_of_pos hgt]

private lemma trace_mul_eq_sum_swap {ι : Type*} [Fintype ι] (Z M : Matrix ι ι ℝ) :
    (Z * M).trace = ∑ i : ι, ∑ j : ι, Z i j * M j i := by simp [Matrix.trace, Matrix.mul_apply]

/-- Symmetric `Z` with `IsGraphicalLassoSubgrad Z Θ` has `(Z * Θ).trace = offDiagL1Norm Θ`. -/
theorem IsGraphicalLassoSubgrad.trace_mul_eq_offDiagL1Norm {ι : Type*} [Fintype ι]
    {Z Θ : Matrix ι ι ℝ} (hZsymm : Z.IsSymm) (hZ : IsGraphicalLassoSubgrad Z Θ) :
    (Z * Θ).trace = offDiagL1Norm Θ := by
  classical
  rw [trace_mul_eq_sum_swap, offDiagL1Norm_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hZ.1 j, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [hZsymm.apply j i, hZ.mul_eq_abs (Finset.ne_of_mem_erase hi).symm]

/-- Dual pairing bound `(Z * M).trace ≤ offDiagL1Norm M` for symmetric zero-diagonal `‖Z‖_∞ ≤ 1`. -/
theorem trace_mul_le_offDiagL1Norm {ι : Type*} [Fintype ι]
    {Z : Matrix ι ι ℝ} (hZsymm : Z.IsSymm)
    (hdiag : ∀ i : ι, Z i i = 0) (hoff : ∀ i j : ι, i ≠ j → |Z i j| ≤ 1) (M : Matrix ι ι ℝ) :
    (Z * M).trace ≤ offDiagL1Norm M := by
  classical
  rw [trace_mul_eq_sum_swap, offDiagL1Norm_def, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag j, zero_mul, zero_add]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [hZsymm.apply j i]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_of_le_one_left (abs_nonneg _) (hoff j i (Finset.ne_of_mem_erase hi).symm)))

private lemma strict_kkt_gap {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ : 0 ≤ γ)
    (Smat Θ₁ Θ₂ Z : Matrix ι ι ℝ) (hΘ₁ : Θ₁.PosDef) (hΘ₂ : Θ₂.PosDef) (hne : Θ₂ ≠ Θ₁)
    (hZsymm : Z.IsSymm) (hZ : IsGraphicalLassoSubgrad Z Θ₁)
    (htr : ((Smat - Θ₁⁻¹ + γ • Z) * (Θ₂ - Θ₁)).trace = 0) :
    graphicalLassoObj Smat γ Θ₁ < graphicalLassoObj Smat γ Θ₂ := by
  have hlog := log_det_lt_add_trace_mul_sub hΘ₁ hΘ₂ hne.symm
  have hsplit : ((Smat - Θ₁⁻¹ + γ • Z) * (Θ₂ - Θ₁)).trace =
      (Smat * (Θ₂ - Θ₁)).trace - (Θ₁⁻¹ * (Θ₂ - Θ₁)).trace + γ * (Z * (Θ₂ - Θ₁)).trace := by
    simp [sub_mul, add_mul, trace_sub, trace_add, trace_smul]
  have hZ₁ := hZ.trace_mul_eq_offDiagL1Norm hZsymm
  have hZ₂ := trace_mul_le_offDiagL1Norm hZsymm hZ.1 hZ.2.1 Θ₂
  have hZdiff : (Z * (Θ₂ - Θ₁)).trace = (Z * Θ₂).trace - (Z * Θ₁).trace := by
    rw [mul_sub, trace_sub]
  have hpen : 0 ≤ γ * (offDiagL1Norm Θ₂ - offDiagL1Norm Θ₁ - (Z * (Θ₂ - Θ₁)).trace) :=
    mul_nonneg hγ (by linarith)
  have hobj : graphicalLassoObj Smat γ Θ₂ - graphicalLassoObj Smat γ Θ₁ =
      (Smat * (Θ₂ - Θ₁)).trace - (Real.log Θ₂.det - Real.log Θ₁.det) +
        γ * (offDiagL1Norm Θ₂ - offDiagL1Norm Θ₁) := by
    simp only [graphicalLassoObj_def, mul_sub, trace_sub]; ring
  linarith

/-- **Global KKT strict optimality**: if `Θh.PosDef`, `Z.IsSymm`, `IsGraphicalLassoSubgrad Z Θh`,
`0 ≤ γ`, and `S - Θh⁻¹ + γ • Z = 0`, then `Θh` strictly minimizes `graphicalLassoObj S γ`. -/
theorem isMinOn_graphicalLassoObj_of_kkt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {Θh Z : Matrix ι ι ℝ} (hΘh : Θh.PosDef)
    (hZsymm : Z.IsSymm) (hZ : IsGraphicalLassoSubgrad Z Θh) (hkkt : S - Θh⁻¹ + γ • Z = 0) :
    ∀ Θ : Matrix ι ι ℝ, Θ.PosDef → Θ ≠ Θh →
      graphicalLassoObj S γ Θh < graphicalLassoObj S γ Θ :=
  fun Θ hΘ hne ↦ strict_kkt_gap hγ S Θh Θ Z hΘh hΘ hne hZsymm hZ
    (by rw [hkkt, zero_mul, trace_zero])

/-- **Edge-restricted KKT strict optimality** on a symmetric edge set `S_set`. -/
theorem isMinOn_graphicalLassoObj_restricted_of_kkt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_set : Finset (ι × ι)) (hSsymm : ∀ i j, (i, j) ∈ S_set → (j, i) ∈ S_set)
    {S : Matrix ι ι ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {Θt Zt : Matrix ι ι ℝ}
    (hΘt : Θt.PosDef) (hΘt_supp : ∀ i j, (i, j) ∉ S_set → Θt i j = 0)
    (hZsymm : Zt.IsSymm) (hZ : IsGraphicalLassoSubgrad Zt Θt)
    (hkkt : ∀ p ∈ S_set, (S - Θt⁻¹ + γ • Zt) p.1 p.2 = 0) :
    ∀ Θ : Matrix ι ι ℝ, Θ.PosDef → (∀ i j, (i, j) ∉ S_set → Θ i j = 0) → Θ ≠ Θt →
      graphicalLassoObj S γ Θt < graphicalLassoObj S γ Θ :=
  fun Θ hΘ hΘ_supp hne ↦ strict_kkt_gap hγ S Θt Θ Zt hΘt hΘ hne hZsymm hZ (by
    rw [trace_mul_eq_sum_swap]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (i, j) ∈ S_set
    · rw [hkkt (i, j) hij, zero_mul]
    · simp [hΘ_supp j i (fun h ↦ hij (hSsymm j i h)), hΘt_supp j i (fun h ↦ hij (hSsymm j i h))])

/-- **Identity-minimizer threshold for unit-diagonal matrices**: if `S` is symmetric with unit
diagonal and `|S i j| ≤ γ` off the diagonal (`0 ≤ γ`), then `1` strictly minimizes
`graphicalLassoObj S γ` over the positive-definite cone. -/
theorem isMinOn_graphicalLassoObj_one_of_offDiag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hSsymm : S.IsSymm) (hSdiag : ∀ i : ι, S i i = 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (hoff : ∀ i j : ι, i ≠ j → |S i j| ≤ γ) :
    ∀ Θ : Matrix ι ι ℝ, Θ.PosDef → Θ ≠ 1 →
      graphicalLassoObj S γ 1 < graphicalLassoObj S γ Θ := by
  let Z : Matrix ι ι ℝ := Matrix.of fun i j ↦
    if i = j then 0 else if γ = 0 then 0 else -S i j / γ
  have hZsymm : Z.IsSymm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Z]
    · simp only [transpose_apply, Z, of_apply, hij, Ne.symm hij, ↓reduceIte, hSsymm.apply i j]
  have hZsub : IsGraphicalLassoSubgrad Z (1 : Matrix ι ι ℝ) := by
    refine ⟨fun i ↦ by simp [Z], fun i j hij ↦ ?_, fun i j hij hne ↦
      False.elim (hne (Matrix.one_apply_ne hij))⟩
    simp only [Z, of_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    by_cases hγ0 : γ = 0
    · simp [hγ0]
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
      simpa only [hγ0, ↓reduceIte, abs_div, abs_neg, abs_of_pos hγpos, div_le_one hγpos] using
        hoff i j hij
  have hkkt : S - (1 : Matrix ι ι ℝ)⁻¹ + γ • Z = 0 := by
    rw [inv_one]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Z, of_apply,
      Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp [hSdiag i]
    · simp only [hij, ↓reduceIte, Matrix.one_apply_ne hij, sub_zero]
      by_cases hγ0 : γ = 0
      · subst hγ0; simp [abs_nonpos_iff.mp (hoff i j hij)]
      · simp only [hγ0, ↓reduceIte]; field_simp [hγ0]; ring
  exact isMinOn_graphicalLassoObj_of_kkt hγ PosDef.one hZsymm hZsub hkkt

private lemma isSymm_of_posDef {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian

private lemma isSymm_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) : A⁻¹.IsSymm := isSymm_of_posDef hA.inv

private lemma diag_nonneg_of_posSemidef {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (i : ι) : 0 ≤ A i i := by
  let _ := Fintype.ofFinite ι
  simpa using hA.diag_nonneg (i := i)

private lemma posSemidef_trace_mul_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  let U := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hBconj : (star U * B * U).PosSemidef := by
    simpa [star_eq_conjTranspose] using hB.conjTranspose_mul_mul_same U
  have htr : (A * B).trace = ∑ i : ι, hA.isHermitian.eigenvalues i * (star U * B * U) i i := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    calc ((U * diagonal hA.isHermitian.eigenvalues * star U) * B).trace
        = ((star U * B) * (U * diagonal hA.isHermitian.eigenvalues)).trace := by
            rw [mul_assoc, Matrix.trace_mul_comm]
      _ = (diagonal hA.isHermitian.eigenvalues * (star U * B * U)).trace := by
            rw [← mul_assoc, Matrix.trace_mul_comm]
      _ = ∑ i : ι, hA.isHermitian.eigenvalues i * (star U * B * U) i i := by
            simp [Matrix.trace, Matrix.diagonal_mul]
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hA.eigenvalues_nonneg i) (diag_nonneg_of_posSemidef hBconj i)

/-- Entrywise max norm of a real PSD matrix is bounded above by its trace. -/
theorem entryMaxNorm_le_trace_of_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : entryMaxNorm A ≤ A.trace := by
  classical
  rw [entryMaxNorm_le_iff]; refine ⟨hA.trace_nonneg, fun i j ↦ ?_⟩
  have hdiag := diag_nonneg_of_posSemidef hA
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg (hdiag i)]
    exact Finset.single_le_sum (fun r _ ↦ hdiag r) (Finset.mem_univ i)
  · have hsym : A j i = A i j := (isHermitian_iff_isSymm.mp hA.isHermitian).apply i j
    have heval : ∀ s : ℝ, 0 ≤ A i i + s ^ 2 * A j j + 2 * s * A i j := fun s ↦ by
      have h := hA.dotProduct_mulVec_nonneg (Pi.single i 1 + s • Pi.single j 1)
      rw [mulVec_add, mulVec_smul, mulVec_single_one, mulVec_single_one] at h
      simp only [star_trivial, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct,
        single_dotProduct, one_mul, col_apply, smul_eq_mul, hsym] at h
      linarith
    have h1 := heval 1; have h2 := heval (-1); norm_num at h1 h2
    have habs : 2 * |A i j| ≤ A i i + A j j := by
      rcases le_or_gt 0 (A i j) with hnn | hneg
      · rw [abs_of_nonneg hnn]; linarith
      · rw [abs_of_neg hneg]; linarith
    have hsum : A i i + A j j ≤ A.trace :=
      (Finset.sum_pair hij).symm.trans_le (Finset.sum_le_univ_sum_of_nonneg hdiag)
    linarith

/-- Positive homogeneity coercivity on the PSD cone: if `S.PosSemidef`, `∀ i, 0 < S i i`, and
`0 < γ`, then `∃ c > 0, ∀ A.PosSemidef, c * A.trace ≤ (S * A).trace + γ * offDiagL1Norm A`. -/
theorem exists_pos_coercive_graphicalLasso_of_posSemidef {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hSdiag : ∀ i : ι, 0 < S i i) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Matrix ι ι ℝ, A.PosSemidef →
      c * A.trace ≤ (S * A).trace + γ * offDiagL1Norm A := by
  classical
  by_cases hι : IsEmpty ι
  · exact ⟨1, one_pos, fun A _ ↦ by simp [Subsingleton.elim A 0]⟩
  rw [not_isEmpty_iff] at hι
  let K : Set (Matrix ι ι ℝ) := {A : Matrix ι ι ℝ | A.PosSemidef ∧ A.trace = 1}
  have hK_comp : IsCompact K := (isCompact_closedBall_entryMaxNorm 0 1).of_isClosed_subset
    (isClosed_setOfPred_posSemidef.inter (isClosed_eq continuous_id.matrix_trace continuous_const))
    fun A ⟨hApsd, hAtr⟩ ↦ by
      simpa only [Set.mem_ofPred_eq, sub_zero, hAtr] using entryMaxNorm_le_trace_of_posSemidef hApsd
  have hK_ne : K.Nonempty := ⟨(Fintype.card ι : ℝ)⁻¹ • 1,
    PosDef.one.posSemidef.smul (inv_nonneg.mpr (Nat.cast_nonneg _)), by
      rw [trace_smul, trace_one, smul_eq_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]⟩
  let f : Matrix ι ι ℝ → ℝ := fun A ↦ (S * A).trace + γ * offDiagL1Norm A
  obtain ⟨A₀, ⟨hA₀_psd, hA₀_tr⟩, hA₀_min⟩ := hK_comp.exists_isMinOn hK_ne
    ((((continuous_const.mul continuous_id).matrix_trace).add
      (continuous_const.mul continuous_offDiagL1Norm)).continuousOn : ContinuousOn f K)
  have hc_pos : 0 < f A₀ := by
    refine lt_of_le_of_ne (add_nonneg (posSemidef_trace_mul_nonneg hS hA₀_psd)
      (mul_nonneg hγ.le (offDiagL1Norm_nonneg A₀))) fun hzero ↦ ?_
    have htr0 : (S * A₀).trace = 0 := by
      linarith [posSemidef_trace_mul_nonneg hS hA₀_psd, mul_nonneg hγ.le (offDiagL1Norm_nonneg A₀)]
    have hoff0 : offDiagL1Norm A₀ = 0 :=
      (mul_eq_zero.mp (by dsimp [f] at hzero; linarith)).resolve_left hγ.ne'
    have hoff_row : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |A₀ i j| = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp
        (offDiagL1Norm_def A₀ ▸ hoff0) i (Finset.mem_univ i)
    have hoff_ij : ∀ i j : ι, i ≠ j → A₀ i j = 0 := fun i j hij ↦ abs_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
        (hoff_row i) j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have htr_eq : (S * A₀).trace = ∑ i : ι, S i i * A₀ i i :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_eq_single i (fun j _ hji ↦ by rw [hoff_ij j i hji, mul_zero])
          (fun h ↦ False.elim (h (Finset.mem_univ i)))
    have hdiag0 : ∀ i : ι, A₀ i i = 0 := fun i ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hSdiag k).le (diag_nonneg_of_posSemidef hA₀_psd k)).mp
          (htr_eq ▸ htr0) i (Finset.mem_univ i))).resolve_left (hSdiag i).ne'
    have htr_eq0 : A₀.trace = 0 := by simp [Matrix.trace, hdiag0]
    linarith
  refine ⟨f A₀, hc_pos, fun A hApsd ↦ ?_⟩
  by_cases hAtr0 : A.trace = 0
  · have hA0 : A = 0 := (entryMaxNorm_eq_zero_iff A).mp <| le_antisymm
      ((entryMaxNorm_le_trace_of_posSemidef hApsd).trans_eq hAtr0) (entryMaxNorm_nonneg A)
    subst hA0; simp [f]
  · have htr_pos : 0 < A.trace := lt_of_le_of_ne hApsd.trace_nonneg (Ne.symm hAtr0)
    have hle : f A₀ ≤ f (A.trace⁻¹ • A) := hA₀_min ⟨hApsd.smul (inv_nonneg.mpr htr_pos.le), by
      rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_pos.ne']⟩
    have hhom : f (A.trace⁻¹ • A) = A.trace⁻¹ * f A := by
      simp only [f, Matrix.mul_smul, trace_smul, offDiagL1Norm_smul,
        abs_of_pos (inv_pos.mpr htr_pos), smul_eq_mul]; ring
    rw [hhom, le_inv_mul_iff₀ htr_pos] at hle; simpa only [mul_comm] using hle

private lemma unique_of_strict_min_on {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {D : Set (Matrix ι ι ℝ)} (hD_conv : Convex ℝ D)
    {Θh : Matrix ι ι ℝ} (hΘh_mem : Θh ∈ D) (hΘh_pd : Θh.PosDef)
    (hΘh_opt : ∀ Θ ∈ D, Θ.PosDef → graphicalLassoObj S γ Θh ≤ graphicalLassoObj S γ Θ)
    {Θ : Matrix ι ι ℝ} (hΘ_mem : Θ ∈ D) (hΘ_pd : Θ.PosDef)
    (hΘ_opt : ∀ B ∈ D, B.PosDef → graphicalLassoObj S γ Θ ≤ graphicalLassoObj S γ B) :
    Θ = Θh := by
  by_contra hne
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hstrict := (strictConvexOn_graphicalLassoObj_posDef S hγ).2 hΘ_pd hΘh_pd hne
    hhalf hhalf (by norm_num)
  have h1 := hΘ_opt _ (hD_conv hΘ_mem hΘh_mem hhalf.le hhalf.le (by norm_num))
    ((hΘ_pd.smul hhalf).add (hΘh_pd.smul hhalf))
  have h2 := hΘ_opt Θh hΘh_mem hΘh_pd; have h3 := hΘh_opt Θ hΘ_mem hΘ_pd
  simp only [smul_eq_mul] at hstrict; linarith

/-- **General existence and uniqueness of Graphical Lasso minimizers** on any closed convex
set `D ⊆ Matrix ι ι ℝ` meeting the positive-definite cone. -/
theorem existsUnique_isMinOn_graphicalLassoObj_on {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Set (Matrix ι ι ℝ)} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hD_pd : ∃ Θ₀ ∈ D, Θ₀.PosDef) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hSdiag : ∀ i : ι, 0 < S i i) {γ : ℝ} (hγ : 0 < γ) :
    ∃! Θh : Matrix ι ι ℝ, Θh ∈ D ∧ Θh.PosDef ∧
      ∀ Θ ∈ D, Θ.PosDef → graphicalLassoObj S γ Θh ≤ graphicalLassoObj S γ Θ := by
  obtain ⟨Θ₀, hΘ₀_mem, hΘ₀_pd⟩ := hD_pd
  by_cases hι : IsEmpty ι
  · refine ⟨Θ₀, ⟨hΘ₀_mem, hΘ₀_pd, fun Θ _ _ ↦ le_of_eq (congrArg _ (Subsingleton.elim Θ₀ Θ))⟩,
      fun Θ _ ↦ Subsingleton.elim Θ Θ₀⟩
  obtain ⟨c, hc_pos, hc_coer⟩ := exists_pos_coercive_graphicalLasso_of_posSemidef hS hSdiag hγ
  let M₀ : ℝ := graphicalLassoObj S γ Θ₀
  let C₀ : ℝ := -((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) * Real.log (c / 2))
  let R : ℝ := 2 * max (M₀ + C₀) 0 / c
  have hbound_of_le : ∀ Θ : Matrix ι ι ℝ, Θ.PosDef → graphicalLassoObj S γ Θ ≤ M₀ →
      entryMaxNorm Θ ≤ R ∧ Real.exp (-M₀) ≤ Θ.det := fun Θ hΘ hle ↦ by
    have ht : 0 < c / 2 := half_pos hc_pos
    have h1 := log_det_le_trace_sub_card (hΘ.smul ht)
    rw [det_smul, trace_smul, smul_eq_mul, Real.log_mul (pow_pos ht _).ne' hΘ.det_pos.ne',
      Real.log_pow] at h1
    rw [graphicalLassoObj_def] at hle
    have hco := hc_coer Θ hΘ.posSemidef
    have hctr_nn : 0 ≤ c * Θ.trace := mul_nonneg hc_pos.le hΘ.posSemidef.trace_nonneg
    have htr_le : (c / 2) * Θ.trace ≤ M₀ + C₀ := by dsimp only [C₀]; linarith
    have hR : Θ.trace ≤ R := (mul_le_mul_iff_right₀ ht).mp
      ((htr_le.trans (le_max_left _ _)).trans_eq (by dsimp [R]; field_simp))
    exact ⟨(entryMaxNorm_le_trace_of_posSemidef hΘ.posSemidef).trans hR,
      by simpa only [Real.exp_log hΘ.det_pos] using
        Real.exp_le_exp.mpr (show -M₀ ≤ Real.log Θ.det by linarith)⟩
  let K : Set (Matrix ι ι ℝ) :=
    {Θ | entryMaxNorm (Θ - 0) ≤ R} ∩ (D ∩ {Θ | Θ.PosSemidef} ∩ {Θ | Real.exp (-M₀) ≤ Θ.det})
  have hK_comp : IsCompact K := (isCompact_closedBall_entryMaxNorm 0 R).inter_right
    ((hD_closed.inter isClosed_setOfPred_posSemidef).inter
      (isClosed_le continuous_const continuous_id.matrix_det))
  have hΘ₀_K : Θ₀ ∈ K := ⟨by simpa using (hbound_of_le Θ₀ hΘ₀_pd le_rfl).1,
    ⟨⟨hΘ₀_mem, hΘ₀_pd.posSemidef⟩, (hbound_of_le Θ₀ hΘ₀_pd le_rfl).2⟩⟩
  have hK_sub_det : K ⊆ {Θ : Matrix ι ι ℝ | Θ.det ≠ 0} := fun Θ hΘ ↦
    (lt_of_lt_of_le (Real.exp_pos (-M₀)) hΘ.2.2).ne'
  obtain ⟨Θh, hΘh_K, hΘh_min⟩ := hK_comp.exists_isMinOn ⟨Θ₀, hΘ₀_K⟩
    ((continuousOn_graphicalLassoObj_det_ne_zero S γ).mono hK_sub_det)
  have hΘh_pd : Θh.PosDef := hΘh_K.2.1.2.posDef_iff_det_ne_zero.mpr (hK_sub_det hΘh_K)
  have hmin_all : ∀ Θ ∈ D, Θ.PosDef → graphicalLassoObj S γ Θh ≤ graphicalLassoObj S γ Θ :=
    fun Θ hΘ_mem hΘ_pd ↦ by
      by_cases hcmp : graphicalLassoObj S γ Θ ≤ M₀
      · exact hΘh_min ⟨by simpa using (hbound_of_le Θ hΘ_pd hcmp).1,
          ⟨⟨hΘ_mem, hΘ_pd.posSemidef⟩, (hbound_of_le Θ hΘ_pd hcmp).2⟩⟩
      · exact (hΘh_min hΘ₀_K).trans (le_of_not_ge hcmp)
  exact ⟨Θh, ⟨hΘh_K.2.1.1, hΘh_pd, hmin_all⟩, fun Θ ⟨hΘ_mem, hΘ_pd, hΘ_opt⟩ ↦
    unique_of_strict_min_on hγ.le hD_conv hΘh_K.2.1.1 hΘh_pd hmin_all hΘ_mem hΘ_pd hΘ_opt⟩

/-- **Existence and uniqueness of the global Graphical Lasso minimizer**. -/
theorem existsUnique_isMinOn_graphicalLassoObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hSdiag : ∀ i : ι, 0 < S i i) {γ : ℝ} (hγ : 0 < γ) :
    ∃! Θh : Matrix ι ι ℝ, Θh.PosDef ∧
      ∀ Θ : Matrix ι ι ℝ, Θ.PosDef → graphicalLassoObj S γ Θh ≤ graphicalLassoObj S γ Θ := by
  obtain ⟨Θh, ⟨_, hpd, hmin⟩, huniq⟩ := existsUnique_isMinOn_graphicalLassoObj_on
    isClosed_univ convex_univ ⟨1, Set.mem_univ _, PosDef.one⟩ hS hSdiag hγ
  exact ⟨Θh, ⟨hpd, fun Θ hΘ ↦ hmin Θ (Set.mem_univ _) hΘ⟩,
    fun Θ ⟨hΘ_pd, hΘ_min⟩ ↦ huniq Θ ⟨Set.mem_univ _, hΘ_pd, fun B _ hB ↦ hΘ_min B hB⟩⟩

/-- **Existence and uniqueness of the edge-restricted Graphical Lasso minimizer**. -/
theorem existsUnique_isMinOn_graphicalLassoObj_restricted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_set : Finset (ι × ι)) (hSdiag_set : ∀ i : ι, (i, i) ∈ S_set) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hSdiag : ∀ i : ι, 0 < S i i) {γ : ℝ} (hγ : 0 < γ) :
    ∃! Θt : Matrix ι ι ℝ, (∀ i j, (i, j) ∉ S_set → Θt i j = 0) ∧ Θt.PosDef ∧
      ∀ Θ : Matrix ι ι ℝ, (∀ i j, (i, j) ∉ S_set → Θ i j = 0) → Θ.PosDef →
        graphicalLassoObj S γ Θt ≤ graphicalLassoObj S γ Θ := by
  let D : Set (Matrix ι ι ℝ) := {Θ | ∀ i j, (i, j) ∉ S_set → Θ i j = 0}
  have hD_closed : IsClosed D := by
    rw [show D = ⋂ p : {p : ι × ι // p ∉ S_set}, {Θ : Matrix ι ι ℝ | Θ p.1.1 p.1.2 = 0} by
      ext Θ; simp [D]]
    exact isClosed_iInter fun p ↦
      isClosed_eq ((continuous_apply p.1.2).comp (continuous_apply p.1.1)) continuous_const
  obtain ⟨Θt, h1, h2⟩ := existsUnique_isMinOn_graphicalLassoObj_on hD_closed
    (fun A hA B hB a b _ _ _ i j hij ↦ by simp [hA i j hij, hB i j hij])
    ⟨1, fun i j hij ↦ by
      by_cases h : i = j
      · subst h; exact False.elim (hij (hSdiag_set i))
      · simp [Matrix.one_apply_ne h], PosDef.one⟩ hS hSdiag hγ
  exact ⟨Θt, h1, fun Θ h ↦ h2 Θ h⟩

private lemma posDef_add_smul_near_zero {ι : Type*} [Finite ι] {Θ E : Matrix ι ι ℝ}
    (hΘ : Θ.PosDef) (hE : E.IsSymm) : ∀ᶠ t : ℝ in 𝓝 0, (Θ + t • E).PosDef := by
  let f : ℝ → selfAdjoint (Matrix ι ι ℝ) := fun t ↦
    ⟨Θ + t • E, isHermitian_iff_isSelfAdjoint.mp (hΘ.isHermitian.add
      (isHermitian_iff_isSymm.mpr (by rw [IsSymm, transpose_smul, hE.eq])))⟩
  exact (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage
    (continuous_induced_rng.mpr (by dsimp [f]; fun_prop) : Continuous f)).mem_nhds
      (by simpa [f] using hΘ)

private lemma trace_mul_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) : (M * Matrix.single i j (1 : ℝ)).trace = M j i := by
  rw [Matrix.trace, Finset.sum_eq_single j]
  · simp [Matrix.mul_apply, Matrix.single]
  · intro r _ hrj; simp [Matrix.mul_apply, Matrix.single, hrj.symm]
  · intro h; exact False.elim (h (Finset.mem_univ j))

private lemma offDiagL1Norm_eq_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    offDiagL1Norm M = ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2), |M p.1 p.2| := by
  rw [offDiagL1Norm_def,
    ← Finset.sum_sigma Finset.univ (fun i : ι ↦ Finset.univ.erase i) (fun x ↦ |M x.1 x.2|)]
  refine Finset.sum_nbij' (fun x ↦ (x.1, x.2)) (fun p ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_ <;>
    simp [ne_comm]

private lemma offDiagL1Norm_add_smul_single_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Θ : Matrix ι ι ℝ) (i : ι) (t : ℝ) :
    offDiagL1Norm (Θ + t • Matrix.single i i 1) = offDiagL1Norm Θ := by
  rw [offDiagL1Norm_eq_sum_filter, offDiagL1Norm_eq_sum_filter]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hp ↦ ?_
  by_cases hai : i = a
  · subst hai; simp [Matrix.single, (Finset.mem_filter.mp hp).2]
  · simp [Matrix.single, hai]

private lemma offDiagL1Norm_add_smul_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Θ : Matrix ι ι ℝ) (hΘ : Θ.IsSymm) {i j : ι} (hij : i ≠ j) (t : ℝ) :
    offDiagL1Norm (Θ + t • (Matrix.single i j 1 + Matrix.single j i 1)) =
      offDiagL1Norm Θ + 2 * (|Θ i j + t| - |Θ i j|) := by
  let E : Matrix ι ι ℝ := Matrix.single i j 1 + Matrix.single j i 1
  let F : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  have hE : ∀ a b : ι, E a b = if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0 := fun a b ↦ by
    dsimp [E]
    by_cases hai : i = a <;> by_cases hbj : j = b <;> by_cases haj : j = a <;>
      by_cases hbi : i = b <;> simp_all [Matrix.single, eq_comm]
  rw [offDiagL1Norm_eq_sum_filter, offDiagL1Norm_eq_sum_filter]
  have hp1 : (i, j) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hp2 : (j, i) ∈ F.erase (i, j) :=
    Finset.mem_erase.mpr ⟨by simp [hij], Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩⟩
  have hsplit : ∀ M : Matrix ι ι ℝ, ∑ p ∈ F, |M p.1 p.2| =
      |M i j| + |M j i| + ∑ p ∈ (F.erase (i, j)).erase (j, i), |M p.1 p.2| := fun M ↦ by
    rw [← Finset.add_sum_erase F _ hp1, ← Finset.add_sum_erase (F.erase (i, j)) _ hp2, add_assoc]
  have hrest : ∑ p ∈ (F.erase (i, j)).erase (j, i), |(Θ + t • E) p.1 p.2| =
      ∑ p ∈ (F.erase (i, j)).erase (j, i), |Θ p.1 p.2| :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hE0 : E p.1 p.2 = 0 := by
        rw [hE, ite_eq_right_iff]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact False.elim (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp) (Prod.ext h1 h2))
        · exact False.elim (Finset.ne_of_mem_erase hp (Prod.ext h1 h2))
      simp [Matrix.add_apply, Matrix.smul_apply, hE0]
  rw [hsplit (Θ + t • E), hsplit Θ, hrest]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hE, and_self, true_or, or_true,
    ↓reduceIte, mul_one, hΘ.apply i j]; ring

private lemma kkt_offDiag_bounds_of_isMinOn_restricted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_set : Finset (ι × ι)) (hSsymm : ∀ i j, (i, j) ∈ S_set → (j, i) ∈ S_set)
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) {γ : ℝ} {Θt : Matrix ι ι ℝ}
    (hΘt_pd : Θt.PosDef) (hΘt_supp : ∀ i j, (i, j) ∉ S_set → Θt i j = 0)
    (hmin : ∀ Θ : Matrix ι ι ℝ, (∀ i j, (i, j) ∉ S_set → Θ i j = 0) → Θ.PosDef →
      graphicalLassoObj S γ Θt ≤ graphicalLassoObj S γ Θ)
    {i j : ι} (hij : (i, j) ∈ S_set) (hne : i ≠ j) :
    (Θt i j ≠ 0 → (S - Θt⁻¹) i j + γ * (if 0 < Θt i j then 1 else -1) = 0) ∧
      (Θt i j = 0 → |(S - Θt⁻¹) i j| ≤ γ) := by
  let G : Matrix ι ι ℝ := S - Θt⁻¹
  let E : Matrix ι ι ℝ := Matrix.single i j 1 + Matrix.single j i 1
  have hΘt_symm := isSymm_of_posDef hΘt_pd; have hinv_symm := isSymm_inv hΘt_pd
  have hE_symm : E.IsSymm := by ext a b; simp [E, Matrix.single, and_comm, add_comm]
  have hE_supp : ∀ a b, (a, b) ∉ S_set → E a b = 0 := fun a b hab ↦ by
    simp only [E, Matrix.add_apply, single_apply]
    rw [ite_eq_right_iff.mpr (fun ⟨ha, hb⟩ ↦ False.elim (hab (ha ▸ hb ▸ hij))),
      ite_eq_right_iff.mpr (fun ⟨ha, hb⟩ ↦ False.elim (hab (ha ▸ hb ▸ hSsymm i j hij))), add_zero]
  have hE_tr : ∀ M : Matrix ι ι ℝ, M.IsSymm → (M * E).trace = 2 * M i j := fun M hMs ↦ by
    simp only [E, mul_add, trace_add, trace_mul_single_one, hMs.apply i j]; ring
  refine ⟨fun hval ↦ ?_, fun hval ↦ ?_⟩
  · let sgn : ℝ := if 0 < Θt i j then 1 else -1
    have hnhds_sgn : ∀ᶠ t : ℝ in 𝓝 0, |Θt i j + t| = sgn * (Θt i j + t) := by
      refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (abs_pos.mpr hval)) fun t ht ↦ ?_
      change |Θt i j + t| = sgn * (Θt i j + t)
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · rw [abs_of_neg (by linarith [(abs_lt.mp ht).2, abs_of_neg hlt])]
        simp only [sgn, hlt.not_gt, ↓reduceIte]; ring
      · rw [abs_of_pos (by linarith [(abs_lt.mp ht).1, abs_of_pos hgt])]
        simp only [sgn, hgt, ↓reduceIte]; ring
    have hlin : HasDerivAt (fun t : ℝ ↦ (S * Θt).trace + t * (2 * S i j)) (2 * S i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * S i j)).const_add (S * Θt).trace
    have hpen_in : HasDerivAt (fun t : ℝ ↦
        offDiagL1Norm Θt + 2 * (sgn * (Θt i j + t) - |Θt i j|)) (2 * sgn) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (Θt i j)).const_mul sgn).sub_const
        |Θt i j|).const_mul 2 |>.const_add (offDiagL1Norm Θt)
    have hloc : IsLocalMin (fun t : ℝ ↦ graphicalLassoObj S γ (Θt + t • E)) 0 :=
      (posDef_add_smul_near_zero hΘt_pd hE_symm).mono fun t ht ↦ by
        simpa using hmin (Θt + t • E) (fun a b hab ↦ by
          simp [Matrix.add_apply, Matrix.smul_apply, hΘt_supp a b hab, hE_supp a b hab]) ht
    have h0 := hloc.hasDerivAt_eq_zero (((hlin.sub
      (hasDerivAt_log_det_add_smul hΘt_pd E)).add (hpen_in.const_mul γ)).congr_of_eventuallyEq
        (hnhds_sgn.mono fun t ht ↦ by
          change graphicalLassoObj S γ (Θt + t • E) =
            ((S * Θt).trace + t * (2 * S i j)) - Real.log (Θt + t • E).det +
              γ * (offDiagL1Norm Θt + 2 * (sgn * (Θt i j + t) - |Θt i j|))
          rw [graphicalLassoObj_def, mul_add, mul_smul_comm, trace_add, trace_smul, smul_eq_mul,
            hE_tr S hS, offDiagL1Norm_add_smul_pair Θt hΘt_symm hne t, ht]))
    rw [hE_tr Θt⁻¹ hinv_symm] at h0; dsimp only [sgn] at h0 ⊢; rw [Matrix.sub_apply]; linarith
  · have hdir : ∀ s : ℝ, |s| = 1 → 0 ≤ 2 * s * G i j + 2 * γ := fun s hs ↦ by
      have hev0 : ∀ᶠ u : ℝ in 𝓝 (0 * s), (Θt + u • E).PosDef := by
        simpa only [zero_mul] using posDef_add_smul_near_zero hΘt_pd hE_symm
      have hev_pd : ∀ᶠ t : ℝ in 𝓝[>] 0, (Θt + (t * s) • E).PosDef :=
        nhdsWithin_le_nhds ((continuous_id'.mul continuous_const).continuousAt.eventually hev0)
      have hlog_dir : HasDerivAt (fun t : ℝ ↦ Real.log (Θt + (t * s) • E).det)
          (2 * s * Θt⁻¹ i j) 0 := ((hasDerivAt_log_det_add_smul hΘt_pd E).comp_of_eq 0
          (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const s)
          (zero_mul s).symm).congr_deriv (by rw [hE_tr Θt⁻¹ hinv_symm]; ring)
      have hlim_sub : Tendsto (fun t : ℝ ↦ 2 * s * S i j + 2 * γ -
          t⁻¹ * (Real.log (Θt + (t * s) • E).det - Real.log Θt.det))
          (𝓝[>] 0) (𝓝 (2 * s * G i j + 2 * γ)) := by
        rw [show 2 * s * G i j + 2 * γ = 2 * s * S i j + 2 * γ - 2 * s * Θt⁻¹ i j by
          dsimp only [G]; rw [Matrix.sub_apply]; ring]
        exact tendsto_const_nhds.sub (by
          simpa only [zero_add, zero_mul, zero_smul, add_zero, smul_eq_mul] using
            HasDerivAt.tendsto_slope_zero_right hlog_dir)
      refine ge_of_tendsto hlim_sub ?_
      filter_upwards [hev_pd, self_mem_nhdsWithin] with t ht_pd ht_pos
      have hmin_t := hmin (Θt + (t * s) • E) (fun a b hab ↦ by
        simp [Matrix.add_apply, Matrix.smul_apply, hΘt_supp a b hab, hE_supp a b hab]) ht_pd
      have hoff_t : offDiagL1Norm (Θt + (t * s) • E) - offDiagL1Norm Θt = 2 * t := by
        rw [offDiagL1Norm_add_smul_pair Θt hΘt_symm hne (t * s), hval, zero_add, abs_zero,
          sub_zero, abs_mul, hs, mul_one, abs_of_pos ht_pos]; ring
      have htr_t : (S * (Θt + (t * s) • E)).trace - (S * Θt).trace = 2 * t * s * S i j := by
        rw [mul_add, mul_smul_comm, trace_add, trace_smul, smul_eq_mul, hE_tr S hS]; ring
      have hpen_t : γ * offDiagL1Norm (Θt + (t * s) • E) - γ * offDiagL1Norm Θt = 2 * t * γ := by
        rw [← mul_sub, hoff_t]; ring
      have hdiff := sub_nonneg.mpr hmin_t; simp only [graphicalLassoObj_def] at hdiff
      have hmul := mul_nonneg (inv_pos.mpr ht_pos).le (show 0 ≤ t * (2 * s * S i j + 2 * γ) -
        (Real.log (Θt + (t * s) • E).det - Real.log Θt.det) by linarith)
      have heq : t⁻¹ * (t * (2 * s * S i j + 2 * γ) -
          (Real.log (Θt + (t * s) • E).det - Real.log Θt.det)) =
          2 * s * S i j + 2 * γ - t⁻¹ * (Real.log (Θt + (t * s) • E).det - Real.log Θt.det) := by
        field_simp [ht_pos.ne']
      linarith
    have hm := hdir (-1) (by norm_num); have hp := hdir 1 (by norm_num); norm_num at hm hp
    change |G i j| ≤ γ; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Restricted KKT necessity**: at any edge-restricted Graphical Lasso minimizer `Θt` on a
symmetric edge set `S_set` containing the diagonal (`S.IsSymm`, `0 ≤ γ`), there exists a symmetric
`S_set`-supported subgradient `Zt` satisfying `(S - Θt⁻¹ + γ • Zt) p.1 p.2 = 0` for `p ∈ S_set`. -/
theorem exists_kkt_of_isMinOn_graphicalLassoObj_restricted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_set : Finset (ι × ι)) (hSsymm : ∀ i j, (i, j) ∈ S_set → (j, i) ∈ S_set)
    (hSdiag : ∀ i : ι, (i, i) ∈ S_set) {S : Matrix ι ι ℝ} (hS : S.IsSymm) {γ : ℝ} (hγ : 0 ≤ γ)
    {Θt : Matrix ι ι ℝ} (hΘt_pd : Θt.PosDef) (hΘt_supp : ∀ i j, (i, j) ∉ S_set → Θt i j = 0)
    (hmin : ∀ Θ : Matrix ι ι ℝ, (∀ i j, (i, j) ∉ S_set → Θ i j = 0) → Θ.PosDef →
      graphicalLassoObj S γ Θt ≤ graphicalLassoObj S γ Θ) :
    ∃ Zt : Matrix ι ι ℝ, Zt.IsSymm ∧ (∀ i j, (i, j) ∉ S_set → Zt i j = 0) ∧
      IsGraphicalLassoSubgrad Zt Θt ∧ ∀ p ∈ S_set, (S - Θt⁻¹ + γ • Zt) p.1 p.2 = 0 := by
  let G : Matrix ι ι ℝ := S - Θt⁻¹
  have hΘt_symm := isSymm_of_posDef hΘt_pd; have hinv_symm := isSymm_inv hΘt_pd
  have hdiag : ∀ i : ι, G i i = 0 := fun i ↦ by
    let E : Matrix ι ι ℝ := Matrix.single i i 1
    have hE_symm : E.IsSymm := by ext a b; simp [E, Matrix.single, and_comm]
    have hE_supp : ∀ a b, (a, b) ∉ S_set → E a b = 0 := fun a b hab ↦ by
      by_cases hai : i = a
      · subst hai; simp [E, Matrix.single, show i ≠ b from fun hb ↦ hab (hb ▸ hSdiag i)]
      · simp [E, Matrix.single, hai]
    have hloc : IsLocalMin (fun t : ℝ ↦ graphicalLassoObj S γ (Θt + t • E)) 0 :=
      (posDef_add_smul_near_zero hΘt_pd hE_symm).mono fun t ht ↦ by
        simpa using hmin (Θt + t • E) (fun a b hab ↦ by
          simp [Matrix.add_apply, Matrix.smul_apply, hΘt_supp a b hab, hE_supp a b hab]) ht
    rw [show (fun t : ℝ ↦ graphicalLassoObj S γ (Θt + t • E)) =
        fun t : ℝ ↦ (S * Θt).trace + t * S i i - Real.log (Θt + t • E).det +
          γ * offDiagL1Norm Θt by
      ext t; simp only [graphicalLassoObj_def, mul_add, mul_smul_comm, trace_add, trace_smul,
        smul_eq_mul, trace_mul_single_one, E, offDiagL1Norm_add_smul_single_diag]] at hloc
    have hlin : HasDerivAt (fun t : ℝ ↦ (S * Θt).trace + t * S i i) (S i i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (S i i)).const_add (S * Θt).trace
    have h0 := hloc.hasDerivAt_eq_zero ((hlin.sub
      (hasDerivAt_log_det_add_smul hΘt_pd E)).add_const (γ * offDiagL1Norm Θt))
    simp only [trace_mul_single_one, E] at h0; dsimp only [G]; rw [Matrix.sub_apply]; linarith
  let Zt : Matrix ι ι ℝ := Matrix.of fun i j ↦
    if i = j then 0 else if (i, j) ∉ S_set then 0
    else if Θt i j ≠ 0 then (if 0 < Θt i j then 1 else -1) else if γ = 0 then 0 else -G i j / γ
  refine ⟨Zt, ?_, fun i j hij ↦ by by_cases heq : i = j <;> simp [Zt, heq, hij], ?_, ?_⟩
  · ext i j; simp only [transpose_apply, Zt, of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hmem_iff : ((j, i) ∈ S_set) = ((i, j) ∈ S_set) := propext ⟨hSsymm j i, hSsymm i j⟩
      have hG_symm : G j i = G i j := (hS.sub hinv_symm).apply i j
      simp only [hij, Ne.symm hij, ↓reduceIte, hmem_iff, hΘt_symm.apply i j, hG_symm]
  · refine ⟨fun i ↦ by simp [Zt], fun i j hij ↦ ?_, fun i j hij hval ↦ ?_⟩
    · simp only [Zt, of_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
      by_cases hmem : (i, j) ∈ S_set
      · simp only [hmem, not_true_eq_false, ↓reduceIte]
        by_cases hval : Θt i j = 0
        · simp only [hval, ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases hγ0 : γ = 0
          · simp [hγ0]
          · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
            simpa only [hγ0, ↓reduceIte, abs_div, abs_neg, abs_of_pos hγpos, div_le_one hγpos] using
              (kkt_offDiag_bounds_of_isMinOn_restricted S_set hSsymm hS hΘt_pd hΘt_supp hmin
                hmem hij).2 hval
        · simp only [hval, ne_eq, not_false_eq_true, ↓reduceIte]
          by_cases hpos : 0 < Θt i j <;> simp [hpos]
      · simp [hmem]
    · simp [Zt, hij, show (i, j) ∈ S_set by by_contra hnot; exact hval (hΘt_supp i j hnot), hval]
  · rintro ⟨i, j⟩ hij; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Zt, of_apply]
    by_cases heq : i = j
    · subst heq; simp only [↓reduceIte, mul_zero, add_zero]; exact hdiag i
    · simp only [heq, ↓reduceIte, hij, not_true_eq_false]
      have hkkt_ij := kkt_offDiag_bounds_of_isMinOn_restricted S_set hSsymm hS hΘt_pd hΘt_supp
        hmin hij heq
      by_cases hval : Θt i j = 0
      · simp only [hval, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hγ0 : γ = 0
        · simp only [hγ0, ↓reduceIte, mul_zero, add_zero]
          exact abs_nonpos_iff.mp (hγ0 ▸ hkkt_ij.2 hval)
        · simp only [hγ0, ↓reduceIte, G]; field_simp [hγ0]; ring
      · simp only [hval, ne_eq, not_false_eq_true, ↓reduceIte]; exact hkkt_ij.1 hval

/-- **Concrete `Fin 2` non-vacuity check**: for identity sample covariance `1` and `0 ≤ γ`,
`1 : Matrix (Fin 2) (Fin 2) ℝ` achieves objective value `2` and is the unique global minimizer. -/
theorem graphicalLassoObj_one_finTwo_unique_min {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      graphicalLassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) γ 1 = 2 ∧
      (∀ Θ : Matrix (Fin 2) (Fin 2) ℝ, Θ.PosDef → Θ ≠ 1 →
        graphicalLassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) γ 1 <
          graphicalLassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) γ Θ) ∧
      ∃! Θh : Matrix (Fin 2) (Fin 2) ℝ, Θh.PosDef ∧
        ∀ Θ : Matrix (Fin 2) (Fin 2) ℝ, Θ.PosDef →
          graphicalLassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) γ Θh ≤
            graphicalLassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) γ Θ := by
  have hstrict := isMinOn_graphicalLassoObj_one_of_offDiag_le (ι := Fin 2) isSymm_one
    (fun _ ↦ Matrix.one_apply_eq _) hγ (fun i j hij ↦ by simp [Matrix.one_apply_ne hij, hγ])
  have hval : graphicalLassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) γ 1 = 2 := by
    rw [graphicalLassoObj_def, mul_one, trace_one, Fintype.card_fin, Nat.cast_ofNat, det_one,
      Real.log_one, sub_zero, offDiagL1Norm_def,
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        simp [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm], mul_zero, add_zero]
  refine ⟨PosDef.one, hval, hstrict, ⟨1, ⟨PosDef.one, fun Θ hΘ ↦ ?_⟩, fun Θ ⟨hΘ_pd, hΘ_min⟩ ↦ ?_⟩⟩
  · by_cases heq : Θ = 1
    · subst heq; exact le_rfl
    · exact (hstrict Θ hΘ heq).le
  · by_contra hne; exact lt_irrefl _ ((hstrict Θ hΘ_pd hne).trans_le (hΘ_min 1 PosDef.one))

end GraphicalLassoOptimality

end Matrix
