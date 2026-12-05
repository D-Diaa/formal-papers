/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.FactorWidth.BlockPartition
public import PaperLib.LinearAlgebra.Matrix.FactorWidth.ScaledDiagDominant
public import PaperLib.Optimization.Conic.DiagDominantCone.Scaled

/-!
# Block Factor-Width-Two Cones, Exact Frobenius Duals, and the Partition Hierarchy

Building on `PaperLib.Matrix.BlockPartition`, `PaperLib.Matrix.IsScaledDiagDominant`,
`ProperCone.psdCone`, and `PaperLib.ProperCone.sddCone`, this module develops the $\alpha$-block
factor-width-two matrix cones $\mathcal{FW}^n_{\alpha, 2}$, their Frobenius dual cones
$(\mathcal{FW}^n_{\alpha, 2})^*$, and their basis-transformed families
$\mathcal{FW}^n_{\alpha, 2}(V)$ and $(\mathcal{FW}^n_{\alpha, 2}(V))^*$ over `ℝ`, culminating in
the Zheng–Sootla–Papachristodoulou primal–dual hierarchy and strict `Fin 4` cone separations.

## Main declarations

- `PaperLib.Matrix.BlockPairFamily`, `PaperLib.Matrix.BlockPartition.pairIndex`,
  `PaperLib.Matrix.BlockPartition.liftPairSum`, `PaperLib.Matrix.IsBlockFactorWidthTwo`,
  `PaperLib.Matrix.IsBlockFactorWidthTwoDual`, `PaperLib.Matrix.IsBlockFactorWidthTwoBasis`,
  `PaperLib.Matrix.IsBlockFactorWidthTwoBasisDual`.
- `PaperLib.Matrix.SymmFrobenius.norm_le_trace_of_posSemidef`,
  `PaperLib.Matrix.IsBlockFactorWidthTwo.mono`,
  `PaperLib.Matrix.isScaledDiagDominant_iff_isBlockFactorWidthTwo_unit`,
  `PaperLib.Matrix.IsScaledDiagDominant.isBlockFactorWidthTwo`,
  `PaperLib.Matrix.IsSymmDiagDominant.isBlockFactorWidthTwo`,
  `PaperLib.Matrix.isBlockFactorWidthTwo_one`.
- `PaperLib.Matrix.isClosed_setOf_isBlockFactorWidthTwo`,
  `PaperLib.Matrix.exists_pos_forall_one_sub_smul_add_isBlockFactorWidthTwo`,
  `PaperLib.Matrix.isBlockFactorWidthTwoDual_iff_forall_pairSelector_posSemidef`,
  `PaperLib.Matrix.isBlockFactorWidthTwoBasisDual_iff_forall_pairSelector_posSemidef`,
  `PaperLib.ProperCone.blockFactorWidthTwoCone`,
  `PaperLib.ProperCone.mem_sddCone_iff_isScaledDiagDominant`,
  `PaperLib.ProperCone.sddCone_eq_blockFactorWidthTwoCone_unit`,
  `PaperLib.ProperCone.blockFactorWidthTwoBasisCone`,
  `PaperLib.ProperCone.one_mem_interior_blockFactorWidthTwoCone`,
  `PaperLib.ProperCone.isRegular_blockFactorWidthTwoCone`,
  `PaperLib.ProperCone.mem_innerDual_blockFactorWidthTwoCone_iff`,
  `PaperLib.ProperCone.mem_innerDual_blockFactorWidthTwoBasisCone_iff`.
- `PaperLib.Matrix.isBlockFactorWidthTwo_twoBlock_iff_posSemidef`,
  `PaperLib.Matrix.isBlockFactorWidthTwoDual_twoBlock_iff_posSemidef`,
  `PaperLib.Matrix.zheng_blockFactorWidthTwo_hierarchy`,
  `PaperLib.ProperCone.zheng_blockFactorWidthTwoCone_hierarchy`,
  `PaperLib.Matrix.exists_strict_separation_blockFactorWidthTwo_fin_four`,
  `PaperLib.ProperCone.exists_strict_separation_blockFactorWidthTwoCone_fin_four`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN `978-0-521-54823-6`, DOI `10.1017/cbo9781139020411`.
- Y. Zheng, A. Sootla, and A. Papachristodoulou, *Block Factor-Width-Two Matrices and Their
  Applications to Semidefinite and Sum-of-Squares Optimization*, IEEE Trans. Automat. Control
  **67** (2022), no. 9, 4449–4464, DOI `10.1109/tac.2022.3151187`.
- Y. Zheng, G. Fantuzzi, and A. Papachristodoulou, *Chordal and factor-width decompositions
  for scalable semidefinite and polynomial optimization*, Annual Reviews in Control **52**
  (2021), 243–279, DOI `10.1016/j.arcontrol.2021.09.001`.
- A. A. Ahmadi and A. Majumdar, *DSOS and SDSOS Optimization: More Tractable Alternatives to Sum
  of Squares and Semidefinite Optimization*, SIAM J. Appl. Algebra Geom. **3** (2019), no. 2,
  193–230, DOI `10.1137/18m118935x`.
-/

public section
open scoped Matrix
namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Block factor-width-two predicates, dual cones, and basis transformations -/

section Defs
variable {n : ℕ}
/-- Dependent family of `(α.blockSize k + α.blockSize l)`-square real matrices for `α`. -/
abbrev BlockPairFamily (α : BlockPartition n) : Type :=
  ∀ k l : Fin α.numBlocks,
    Matrix (Fin (α.blockSize k + α.blockSize l)) (Fin (α.blockSize k + α.blockSize l)) ℝ

namespace BlockPartition
/-- Coordinate map `Fin (α.blockSize k + α.blockSize l) → Fin n` into blocks `k` and `l`. -/
@[expose] def pairIndex (α : BlockPartition n) (k l : Fin α.numBlocks)
    (r : Fin (α.blockSize k + α.blockSize l)) : Fin n :=
  match finSumFinEquiv.symm r with
  | Sum.inl u => α.coordEquiv ⟨k, u⟩
  | Sum.inr v => α.coordEquiv ⟨l, v⟩

theorem pairIndex_def (α : BlockPartition n) (k l : Fin α.numBlocks)
    (r : Fin (α.blockSize k + α.blockSize l)) :
    α.pairIndex k l r = match finSumFinEquiv.symm r with
      | Sum.inl u => α.coordEquiv ⟨k, u⟩
      | Sum.inr v => α.coordEquiv ⟨l, v⟩ := rfl

@[simp, grind =] theorem pairIndex_castAdd (α : BlockPartition n) (k l : Fin α.numBlocks)
    (u : Fin (α.blockSize k)) :
    α.pairIndex k l (Fin.castAdd (α.blockSize l) u) = α.coordEquiv ⟨k, u⟩ := by
  rw [← finSumFinEquiv_apply_left, pairIndex, Equiv.symm_apply_apply]

@[simp, grind =] theorem pairIndex_natAdd (α : BlockPartition n) (k l : Fin α.numBlocks)
    (v : Fin (α.blockSize l)) :
    α.pairIndex k l (Fin.natAdd (α.blockSize k) v) = α.coordEquiv ⟨l, v⟩ := by
  rw [← finSumFinEquiv_apply_right, pairIndex, Equiv.symm_apply_apply]

/-- Entry `(r, q)` of `α.pairSelector k l` is `1` when `α.pairIndex k l r = q` and `0` else. -/
theorem pairSelector_eq_ite_pairIndex (α : BlockPartition n) (k l : Fin α.numBlocks)
    (r : Fin (α.blockSize k + α.blockSize l)) (q : Fin n) :
    α.pairSelector k l r q = if α.pairIndex k l r = q then 1 else 0 := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r; rcases s with u | v
  · rw [α.pairSelector_finSumFinEquiv_inl, α.singleSelector_apply, finSumFinEquiv_apply_left,
      pairIndex_castAdd]
  · rw [α.pairSelector_finSumFinEquiv_inr, α.singleSelector_apply, finSumFinEquiv_apply_right,
      pairIndex_natAdd]

@[simp, grind =] theorem pairSelector_mul_mul_transpose (α : BlockPartition n)
    (k l : Fin α.numBlocks) (X : Matrix (Fin n) (Fin n) ℝ) :
    α.pairSelector k l * X * (α.pairSelector k l)ᵀ =
      X.submatrix (α.pairIndex k l) (α.pairIndex k l) := by
  ext r s; simp only [Matrix.mul_apply, Matrix.transpose_apply, pairSelector_eq_ite_pairIndex,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.submatrix_apply]

/-- Lifts `X : BlockPairFamily α` to `Matrix (Fin n) (Fin n) ℝ` via
`∑ k, ∑ l ∈ Finset.univ.filter (k < ·), (α.pairSelector k l)ᵀ * X k l * α.pairSelector k l`. -/
@[expose] def liftPairSum (α : BlockPartition n) (X : BlockPairFamily α) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin α.numBlocks, ∑ l ∈ Finset.univ.filter (k < ·),
    (α.pairSelector k l)ᵀ * X k l * α.pairSelector k l

theorem liftPairSum_def (α : BlockPartition n) (X : BlockPairFamily α) :
    α.liftPairSum X = ∑ k : Fin α.numBlocks, ∑ l ∈ Finset.univ.filter (k < ·),
      (α.pairSelector k l)ᵀ * X k l * α.pairSelector k l := rfl

@[simp, grind =] theorem liftPairSum_zero (α : BlockPartition n) : α.liftPairSum 0 = 0 := by
  simp [liftPairSum]

/-- Additivity of `Matrix.BlockPartition.liftPairSum`. -/
theorem liftPairSum_add (α : BlockPartition n) (X Y : BlockPairFamily α) :
    α.liftPairSum (X + Y) = α.liftPairSum X + α.liftPairSum Y := by
  simp only [liftPairSum, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Matrix.BlockPartition.liftPairSum`. -/
theorem liftPairSum_smul (α : BlockPartition n) (c : ℝ) (X : BlockPairFamily α) :
    α.liftPairSum (c • X) = c • α.liftPairSum X := by
  simp only [liftPairSum, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- `α.liftPairSum X` depends only on the strict upper-triangular block pairs `k < l`. -/
theorem liftPairSum_congr (α : BlockPartition n) {X Y : BlockPairFamily α}
    (h : ∀ k l : Fin α.numBlocks, k < l → X k l = Y k l) :
    α.liftPairSum X = α.liftPairSum Y :=
  Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l hl ↦ by
    rw [h k l (Finset.mem_filter.mp hl).2]

/-- Symmetry preservation for `Matrix.BlockPartition.liftPairSum`. -/
theorem isSymm_liftPairSum (α : BlockPartition n) {X : BlockPairFamily α}
    (hX : ∀ k l : Fin α.numBlocks, k < l → (X k l).IsSymm) : (α.liftPairSum X).IsSymm := by
  rw [Matrix.IsSymm, liftPairSum, Matrix.transpose_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    (hX k l (Finset.mem_filter.mp hl).2).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness preservation for `Matrix.BlockPartition.liftPairSum`. -/
theorem posSemidef_liftPairSum (α : BlockPartition n) {X : BlockPairFamily α}
    (hX : ∀ k l : Fin α.numBlocks, k < l → (X k l).PosSemidef) : (α.liftPairSum X).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ ↦
    Matrix.posSemidef_sum (Finset.univ.filter (k < ·)) fun l hl ↦ by
      rw [show (α.pairSelector k l)ᵀ = (α.pairSelector k l)ᴴ by ext; simp]
      exact (hX k l (Finset.mem_filter.mp hl).2).conjTranspose_mul_mul_same (α.pairSelector k l)

/-- Trace adjointness `tr(C * α.liftPairSum X) = ∑_{k < l} tr((E_{kl}^α C (E_{kl}^α)ᵀ) * X_{kl})`.
-/
theorem trace_mul_liftPairSum (α : BlockPartition n) (C : Matrix (Fin n) (Fin n) ℝ)
    (X : BlockPairFamily α) :
    (C * α.liftPairSum X).trace = ∑ k : Fin α.numBlocks, ∑ l ∈ Finset.univ.filter (k < ·),
      ((α.pairSelector k l * C * (α.pairSelector k l)ᵀ) * X k l).trace := by
  rw [liftPairSum, Matrix.mul_sum, Matrix.trace_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun l _ ↦ α.trace_mul_transpose_pairSelector_mul k l C (X k l)

/-- Right-multiplied trace adjointness for `Matrix.BlockPartition.liftPairSum`. -/
theorem trace_liftPairSum_mul (α : BlockPartition n) (X : BlockPairFamily α)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    (α.liftPairSum X * C).trace = ∑ k : Fin α.numBlocks, ∑ l ∈ Finset.univ.filter (k < ·),
      ((α.pairSelector k l * C * (α.pairSelector k l)ᵀ) * X k l).trace := by
  rw [Matrix.trace_mul_comm, α.trace_mul_liftPairSum]

/-- Exact trace identity `tr(α.liftPairSum X) = ∑_{k < l} tr(X_{kl})`. -/
theorem trace_liftPairSum (α : BlockPartition n) (X : BlockPairFamily α) :
    (α.liftPairSum X).trace =
      ∑ k : Fin α.numBlocks, ∑ l ∈ Finset.univ.filter (k < ·), (X k l).trace := by
  have h := α.trace_mul_liftPairSum 1 X; rw [Matrix.one_mul] at h; rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Matrix.mul_one, α.pairSelector_mul_transpose_self (Finset.mem_filter.mp hl).2.ne,
    Matrix.one_mul]

/-- Continuity of `α.liftPairSum` with respect to the entrywise product topologies. -/
theorem continuous_liftPairSum (α : BlockPartition n) :
    Continuous (α.liftPairSum : BlockPairFamily α → Matrix (Fin n) (Fin n) ℝ) := by
  unfold liftPairSum
  exact continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
    ((continuous_const.matrix_mul ((continuous_apply l).comp (continuous_apply k))).matrix_mul
      continuous_const)

@[simp] theorem liftPairSum_eq_zero_of_numBlocks_le_one {α : BlockPartition n}
    (h : α.numBlocks ≤ 1) (X : BlockPairFamily α) : α.liftPairSum X = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
  have hkl : k.1 < l.1 := (Finset.mem_filter.mp hl).2; omega
end BlockPartition

/-- Membership in the **$\alpha$-block factor-width-two cone** $\mathcal{FW}^n_{\alpha, 2}$. -/
@[expose] def IsBlockFactorWidthTwo (α : BlockPartition n) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ X : BlockPairFamily α, (∀ k l, k < l → (X k l).PosSemidef) ∧ A = α.liftPairSum X

theorem isBlockFactorWidthTwo_def (α : BlockPartition n) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsBlockFactorWidthTwo α A ↔
      ∃ X : BlockPairFamily α, (∀ k l, k < l → (X k l).PosSemidef) ∧ A = α.liftPairSum X := Iff.rfl

@[grind =] theorem isBlockFactorWidthTwo_iff {α : BlockPartition n} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsBlockFactorWidthTwo α A ↔
      ∃ X : BlockPairFamily α, (∀ k l, k < l → (X k l).PosSemidef) ∧ A = α.liftPairSum X := Iff.rfl

/-- Membership in the **Frobenius dual cone** $(\mathcal{FW}^n_{\alpha, 2})^*$. -/
@[expose] def IsBlockFactorWidthTwoDual (α : BlockPartition n) (X : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  X.IsSymm ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ, IsBlockFactorWidthTwo α A → 0 ≤ (A * X).trace

theorem isBlockFactorWidthTwoDual_def (α : BlockPartition n) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsBlockFactorWidthTwoDual α X ↔
      X.IsSymm ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ, IsBlockFactorWidthTwo α A → 0 ≤ (A * X).trace :=
  Iff.rfl

@[grind =] theorem isBlockFactorWidthTwoDual_iff {α : BlockPartition n}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    IsBlockFactorWidthTwoDual α X ↔
      X.IsSymm ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ, IsBlockFactorWidthTwo α A → 0 ≤ (A * X).trace :=
  Iff.rfl

/-- Every matrix in $(\mathcal{FW}^n_{\alpha, 2})^*$ is symmetric. -/
theorem IsBlockFactorWidthTwoDual.isSymm {α : BlockPartition n} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsBlockFactorWidthTwoDual α X) : X.IsSymm := hX.1

/-- Membership in the **basis-transformed block factor-width-two cone**
$\mathcal{FW}^n_{\alpha, 2}(V) = \{V^{\mathsf T} Q V \mid Q \in \mathcal{FW}^n_{\alpha, 2}\}$, with
`M` first so `IsBlockFactorWidthTwoBasis M α V` binds `M` as the cone element. -/
@[expose] def IsBlockFactorWidthTwoBasis (M : Matrix (Fin n) (Fin n) ℝ) (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsBlockFactorWidthTwo α Q ∧ M = Vᵀ * Q * V

theorem isBlockFactorWidthTwoBasis_def (M : Matrix (Fin n) (Fin n) ℝ) (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    IsBlockFactorWidthTwoBasis M α V ↔
      ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsBlockFactorWidthTwo α Q ∧ M = Vᵀ * Q * V := Iff.rfl

@[grind =] theorem isBlockFactorWidthTwoBasis_iff {M : Matrix (Fin n) (Fin n) ℝ}
    {α : BlockPartition n} {V : Matrix (Fin n) (Fin n) ℝ} :
    IsBlockFactorWidthTwoBasis M α V ↔
      ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsBlockFactorWidthTwo α Q ∧ M = Vᵀ * Q * V := Iff.rfl

/-- Characterization of `M.IsBlockFactorWidthTwoBasis α V` via `Vᵀ * α.liftPairSum X * V`. -/
theorem isBlockFactorWidthTwoBasis_iff_exists_liftPairSum {M : Matrix (Fin n) (Fin n) ℝ}
    {α : BlockPartition n} {V : Matrix (Fin n) (Fin n) ℝ} :
    IsBlockFactorWidthTwoBasis M α V ↔ ∃ X : BlockPairFamily α,
      (∀ k l, k < l → (X k l).PosSemidef) ∧ M = Vᵀ * α.liftPairSum X * V := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨X, hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩; exact ⟨α.liftPairSum X, ⟨X, hX, rfl⟩, rfl⟩

/-- Expanded block-pair sum characterization of `M.IsBlockFactorWidthTwoBasis α V`. -/
theorem isBlockFactorWidthTwoBasis_iff_exists_pairSelector_sum {M : Matrix (Fin n) (Fin n) ℝ}
    {α : BlockPartition n} {V : Matrix (Fin n) (Fin n) ℝ} :
    IsBlockFactorWidthTwoBasis M α V ↔ ∃ X : BlockPairFamily α,
      (∀ k l, k < l → (X k l).PosSemidef) ∧ M = ∑ k : Fin α.numBlocks,
        ∑ l ∈ Finset.univ.filter (k < ·), Vᵀ * (α.pairSelector k l)ᵀ * X k l *
          α.pairSelector k l * V := by
  rw [isBlockFactorWidthTwoBasis_iff_exists_liftPairSum]
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ ?_
  rw [BlockPartition.liftPairSum_def, Matrix.mul_sum, Matrix.sum_mul]
  refine eq_iff_eq_cancel_left.mpr (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by simp only [Matrix.mul_assoc]

@[simp, grind =] theorem isBlockFactorWidthTwoBasis_one {M : Matrix (Fin n) (Fin n) ℝ}
    {α : BlockPartition n} : IsBlockFactorWidthTwoBasis M α 1 ↔ IsBlockFactorWidthTwo α M := by
  simp [IsBlockFactorWidthTwoBasis]

/-- Membership in the **Frobenius dual** $(\mathcal{FW}^n_{\alpha, 2}(V))^*$. -/
@[expose] def IsBlockFactorWidthTwoBasisDual (X : Matrix (Fin n) (Fin n) ℝ) (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.IsSymm ∧ ∀ M : Matrix (Fin n) (Fin n) ℝ, IsBlockFactorWidthTwoBasis M α V → 0 ≤ (M * X).trace

theorem isBlockFactorWidthTwoBasisDual_def (X : Matrix (Fin n) (Fin n) ℝ) (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    IsBlockFactorWidthTwoBasisDual X α V ↔
      X.IsSymm ∧
        ∀ M : Matrix (Fin n) (Fin n) ℝ, IsBlockFactorWidthTwoBasis M α V → 0 ≤ (M * X).trace :=
  Iff.rfl

@[grind =] theorem isBlockFactorWidthTwoBasisDual_iff {X : Matrix (Fin n) (Fin n) ℝ}
    {α : BlockPartition n} {V : Matrix (Fin n) (Fin n) ℝ} :
    IsBlockFactorWidthTwoBasisDual X α V ↔
      X.IsSymm ∧
        ∀ M : Matrix (Fin n) (Fin n) ℝ, IsBlockFactorWidthTwoBasis M α V → 0 ≤ (M * X).trace :=
  Iff.rfl

/-- Every matrix in $(\mathcal{FW}^n_{\alpha, 2}(V))^*$ is symmetric. -/
theorem IsBlockFactorWidthTwoBasisDual.isSymm {X : Matrix (Fin n) (Fin n) ℝ}
    {α : BlockPartition n} {V : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsBlockFactorWidthTwoBasisDual X α V) : X.IsSymm := hX.1

@[simp, grind =] theorem isBlockFactorWidthTwoBasisDual_one {X : Matrix (Fin n) (Fin n) ℝ}
    {α : BlockPartition n} :
    IsBlockFactorWidthTwoBasisDual X α 1 ↔ IsBlockFactorWidthTwoDual α X := by
  simp [IsBlockFactorWidthTwoBasisDual, IsBlockFactorWidthTwoDual]
end Defs

/-! ### 2. Frobenius–trace bound and contiguous refinement monotonicity -/

section TraceAndRefinement
private lemma sq_apply_le_diag_mul_of_posSemidef {m : Type*} [Finite m]
    {X : Matrix m m ℝ} (hX : X.PosSemidef) (i j : m) : X i j ^ 2 ≤ X i i * X j j := by
  classical
  let _ := Fintype.ofFinite m
  rcases eq_or_ne i j with rfl | _
  · exact le_of_eq (sq (X i i))
  · have hsymm : X j i = X i j := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hX.1 i) j
    have hquad : ∀ t : ℝ, 0 ≤ X i i + 2 * t * X i j + t ^ 2 * X j j := fun t ↦ by
      let v : m → ℝ := fun k ↦ (if k = i then 1 else 0) + t * (if k = j then 1 else 0)
      have hv := hX.dotProduct_mulVec_nonneg v
      have hmv : ∀ k : m, (X *ᵥ v) k = X k i + t * X k j := fun k ↦ by
        simp only [Matrix.mulVec, dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have h1 : star v ⬝ᵥ (X *ᵥ v) = (∑ k : m, if k = i then X k i + t * X k j else 0) +
          ∑ k : m, if k = j then t * (X k i + t * X k j) else 0 := by
        simp only [star_trivial, dotProduct, hmv, v, add_mul, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;> split_ifs <;> ring
      rw [h1] at hv; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsymm] at hv
      linarith
    have hjj : 0 ≤ X j j := by
      have hj := hX.dotProduct_mulVec_nonneg (fun k : m ↦ if k = j then 1 else 0)
      simpa only [star_trivial, dotProduct, Matrix.mulVec, ite_mul, one_mul, zero_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hj
    rcases eq_or_lt_of_le hjj with hjj0 | hjj_pos
    · rw [← hjj0, mul_zero]; by_contra hne
      have hxij : X i j ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hbad := hquad (-(X i i + 1) / (2 * X i j))
      rw [← hjj0, mul_zero, add_zero] at hbad
      have hcalc : 2 * (-(X i i + 1) / (2 * X i j)) * X i j = -(X i i + 1) := by field_simp
      linarith
    · have hmul := mul_nonneg (hquad (-X i j / X j j)) hjj_pos.le
      have hident : (X i i + 2 * (-X i j / X j j) * X i j + (-X i j / X j j) ^ 2 * X j j) *
          X j j = X i i * X j j - X i j ^ 2 := by field_simp; ring
      linarith

/-- Entrywise Frobenius norm bound `|X.toMatrix i j| ≤ ‖X‖` on `Matrix.SymmFrobenius m`. -/
theorem SymmFrobenius.abs_toMatrix_apply_le_norm {m : Type*} [Fintype m]
    (X : SymmFrobenius m) (i j : m) : |X.toMatrix i j| ≤ ‖X‖ :=
  abs_le.mpr <| abs_le_of_sq_le_sq' (by
    rw [X.norm_sq_eq_sum_sq]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i))) (norm_nonneg X)

/-- **Frobenius–trace inequality** on `Matrix.SymmFrobenius m`: `‖X‖ ≤ X.toMatrix.trace` for PSD
`X`. -/
theorem SymmFrobenius.norm_le_trace_of_posSemidef {m : Type*} [Fintype m]
    {X : SymmFrobenius m} (hX : X.toMatrix.PosSemidef) : ‖X‖ ≤ X.toMatrix.trace := by
  have hsq : ‖X‖ ^ 2 ≤ X.toMatrix.trace ^ 2 := by
    rw [X.norm_sq_eq_sum_sq]
    calc ∑ i : m, ∑ j : m, X.toMatrix i j ^ 2
      _ ≤ ∑ i : m, ∑ j : m, X.toMatrix i i * X.toMatrix j j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            sq_apply_le_diag_mul_of_posSemidef hX i j
      _ = (∑ i : m, X.toMatrix i i) * ∑ j : m, X.toMatrix j j := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = X.toMatrix.trace ^ 2 := (sq X.toMatrix.trace).symm
  exact (abs_le_of_sq_le_sq' hsq hX.trace_nonneg).2

/-- Matrix-level Frobenius–trace bound for `X : Matrix m m ℝ` (`hX : X.PosSemidef`). -/
theorem PosSemidef.norm_ofIsSymm_le_trace {m : Type*} [Fintype m] {X : Matrix m m ℝ}
    (hX : X.PosSemidef) :
    ‖SymmFrobenius.ofIsSymm X (Matrix.isHermitian_iff_isSymm.mp hX.isHermitian)‖ ≤ X.trace :=
  SymmFrobenius.norm_le_trace_of_posSemidef (X := SymmFrobenius.ofIsSymm X _) hX

/-- **Contiguous refinement monotonicity**: if `α ≤ β` and `2 ≤ β.numBlocks`, then
$\mathcal{FW}^n_{\alpha, 2} \subseteq \mathcal{FW}^n_{\beta, 2}$. -/
theorem IsBlockFactorWidthTwo.mono {n : ℕ} {α β : BlockPartition n} (hαβ : α ≤ β)
    (hq : 2 ≤ β.numBlocks) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsBlockFactorWidthTwo α A) : IsBlockFactorWidthTwo β A := by
  obtain ⟨π, hmono, _, hsum⟩ := (α.refines_def β).mp (BlockPartition.le_def.mp hαβ)
  obtain ⟨X, hX, rfl⟩ := hA
  let b₀ : Fin β.numBlocks := ⟨0, by omega⟩; let b₁ : Fin β.numBlocks := ⟨1, by omega⟩
  have hb₀₁ : b₀ < b₁ := by change (0 : ℕ) < 1; omega
  let coarsePair : Fin α.numBlocks → Fin α.numBlocks → Fin β.numBlocks × Fin β.numBlocks :=
    fun i j ↦ if π i < π j then (π i, π j) else if π i = b₀ then (b₀, b₁) else (b₀, π i)
  have hcoarse : ∀ {i j : Fin α.numBlocks}, i < j → (coarsePair i j).1 < (coarsePair i j).2 ∧
      (π i = (coarsePair i j).1 ∨ π i = (coarsePair i j).2) ∧
      (π j = (coarsePair i j).1 ∨ π j = (coarsePair i j).2) := fun {i j} hij ↦ by
    by_cases hlt : π i < π j
    · simp [coarsePair, hlt]
    · have heq : π j = π i := le_antisymm (not_lt.mp hlt) (hmono hij.le)
      by_cases hi0 : π i = b₀
      · simp [coarsePair, hi0, heq, hb₀₁]
      · have hpos : b₀ < π i := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv))
        simp [coarsePair, hi0, heq, hpos]
  let F : ∀ (i j : Fin α.numBlocks) (k l : Fin β.numBlocks),
      Matrix (Fin (α.blockSize i + α.blockSize j)) (Fin (β.blockSize k + β.blockSize l)) ℝ :=
    fun i j k l ↦ α.pairSelector i j * (β.pairSelector k l)ᵀ
  let Y : BlockPairFamily β := fun k l ↦ ∑ i : Fin α.numBlocks, ∑ j ∈ Finset.univ.filter (i < ·),
    if coarsePair i j = (k, l) then (F i j k l)ᵀ * X i j * F i j k l else 0
  refine ⟨Y, fun k l _ ↦ Matrix.posSemidef_sum Finset.univ fun i _ ↦
    Matrix.posSemidef_sum (Finset.univ.filter (i < ·)) fun j hj ↦ ?_, ?_⟩
  · split_ifs
    · rw [show (F i j k l)ᵀ = (F i j k l)ᴴ by ext; simp]
      exact (hX i j (Finset.mem_filter.mp hj).2).conjTranspose_mul_mul_same (F i j k l)
    · exact Matrix.PosSemidef.zero
  · symm
    calc β.liftPairSum Y
      _ = ∑ k : Fin β.numBlocks, ∑ l ∈ Finset.univ.filter (k < ·),
            ∑ i : Fin α.numBlocks, ∑ j ∈ Finset.univ.filter (i < ·),
              if coarsePair i j = (k, l) then
                (β.pairSelector k l)ᵀ * ((F i j k l)ᵀ * X i j * F i j k l) * β.pairSelector k l
              else 0 := by
          rw [BlockPartition.liftPairSum_def]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          dsimp only [Y]; rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      _ = ∑ i : Fin α.numBlocks, ∑ j ∈ Finset.univ.filter (i < ·),
            ∑ k : Fin β.numBlocks, ∑ l ∈ Finset.univ.filter (k < ·),
              if coarsePair i j = (k, l) then
                (β.pairSelector k l)ᵀ * ((F i j k l)ᵀ * X i j * F i j k l) * β.pairSelector k l
              else 0 := by
          refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
            (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = α.liftPairSum X := by
          rw [BlockPartition.liftPairSum_def]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨hkl_lt, hpi, hpj⟩ := hcoarse (Finset.mem_filter.mp hj).2
          set k₀ := (coarsePair i j).1; set l₀ := (coarsePair i j).2
          rw [Finset.sum_eq_single k₀]
          · rw [Finset.sum_eq_single l₀]
            · rw [ite_eq_left_of_eq_true _ _ (eq_true (Prod.ext rfl rfl))]
              have habs : F i j k₀ l₀ * β.pairSelector k₀ l₀ = α.pairSelector i j :=
                BlockPartition.pairSelector_mul_transpose_pairSelector_mul_of_mem hmono hsum
                  hkl_lt.ne hpi hpj
              calc (β.pairSelector k₀ l₀)ᵀ * ((F i j k₀ l₀)ᵀ * X i j * F i j k₀ l₀) *
                    β.pairSelector k₀ l₀
                _ = (F i j k₀ l₀ * β.pairSelector k₀ l₀)ᵀ * X i j *
                      (F i j k₀ l₀ * β.pairSelector k₀ l₀) := by
                    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
                _ = (α.pairSelector i j)ᵀ * X i j * α.pairSelector i j := by rw [habs]
            · intro l _ hl_ne
              exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hl_ne (congrArg Prod.snd h).symm)
            · exact fun hl₀ ↦ False.elim (hl₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hkl_lt⟩))
          · intro k _ hk_ne
            exact Finset.sum_eq_zero fun l _ ↦
              ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk_ne (congrArg Prod.fst h).symm)
          · exact fun hk₀ ↦ False.elim (hk₀ (Finset.mem_univ k₀))

/-- Contravariance of `Matrix.IsBlockFactorWidthTwoDual` under contiguous block refinement. -/
theorem IsBlockFactorWidthTwoDual.anti {n : ℕ} {α β : BlockPartition n} (hαβ : α ≤ β)
    (hq : 2 ≤ β.numBlocks) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsBlockFactorWidthTwoDual β X) : IsBlockFactorWidthTwoDual α X :=
  ⟨hX.1, fun A hA ↦ hX.2 A (hA.mono hαβ hq)⟩

/-- Pair-block selectors of `BlockPartition.unit n` equal `Matrix.coordPairSelector`. -/
theorem BlockPartition.pairSelector_unit_eq_coordPairSelector (n : ℕ) (i j : Fin n) :
    (BlockPartition.unit n).pairSelector i j = coordPairSelector i j := by
  ext r q; rw [BlockPartition.pairSelector_unit_apply, coordPairSelector_apply]
  rcases eq_or_ne r 0 with rfl | hr <;> [simp [eq_comm]; simp [hr, eq_comm]]

/-- **Unit-partition characterization of `SDD_n`** (`2 ≤ n`). -/
theorem isScaledDiagDominant_iff_isBlockFactorWidthTwo_unit {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} :
    IsScaledDiagDominant A ↔ IsBlockFactorWidthTwo (BlockPartition.unit n) A := by
  rw [isScaledDiagDominant_iff_exists_coordPairSelector_sum hn, isBlockFactorWidthTwo_iff]
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_; rw [BlockPartition.liftPairSum_def]
  exact eq_iff_eq_cancel_left.mpr (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [BlockPartition.pairSelector_unit_eq_coordPairSelector])

/-- For `2 ≤ α.numBlocks`, every scaled diagonally dominant matrix lies in `FW_{α, 2}`. -/
theorem IsScaledDiagDominant.isBlockFactorWidthTwo {n : ℕ} {α : BlockPartition n}
    (hp : 2 ≤ α.numBlocks) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsScaledDiagDominant A) :
    IsBlockFactorWidthTwo α A :=
  ((isScaledDiagDominant_iff_isBlockFactorWidthTwo_unit (α.le_of_numBlocks_le hp)).mp hA).mono
    α.unit_le hp

/-- For `2 ≤ α.numBlocks`, every symmetric diagonally dominant matrix lies in `FW_{α, 2}`. -/
theorem IsSymmDiagDominant.isBlockFactorWidthTwo {n : ℕ} {α : BlockPartition n}
    (hp : 2 ≤ α.numBlocks) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSymmDiagDominant A) :
    IsBlockFactorWidthTwo α A := hA.isScaledDiagDominant.isBlockFactorWidthTwo hp

/-- For `2 ≤ α.numBlocks`, the identity matrix lies in $\mathcal{FW}^n_{\alpha, 2}$. -/
theorem isBlockFactorWidthTwo_one {n : ℕ} {α : BlockPartition n} (hp : 2 ≤ α.numBlocks) :
    IsBlockFactorWidthTwo α (1 : Matrix (Fin n) (Fin n) ℝ) :=
  isScaledDiagDominant_one.isBlockFactorWidthTwo hp

/-- For `2 ≤ α.numBlocks`, every Gram matrix `Vᵀ * V` lies in $\mathcal{FW}^n_{\alpha, 2}(V)$. -/
theorem transpose_mul_self_isBlockFactorWidthTwoBasis {n : ℕ} {α : BlockPartition n}
    (hp : 2 ≤ α.numBlocks) (V : Matrix (Fin n) (Fin n) ℝ) :
    IsBlockFactorWidthTwoBasis (Vᵀ * V) α V := ⟨1, isBlockFactorWidthTwo_one hp, by simp⟩

/-- When `α.numBlocks ≤ 1`, $\mathcal{FW}^n_{\alpha, 2}$ collapses to `{0}`. -/
theorem isBlockFactorWidthTwo_iff_eq_zero_of_numBlocks_le_one {n : ℕ} {α : BlockPartition n}
    (h : α.numBlocks ≤ 1) {A : Matrix (Fin n) (Fin n) ℝ} : IsBlockFactorWidthTwo α A ↔ A = 0 :=
  ⟨fun ⟨X, _, hA⟩ ↦ hA.trans (BlockPartition.liftPairSum_eq_zero_of_numBlocks_le_one h X),
    fun hA ↦ hA ▸ ⟨0, fun _ _ _ ↦ Matrix.PosSemidef.zero, α.liftPairSum_zero.symm⟩⟩
end TraceAndRefinement

/-! ### 3. Properness, interior perturbation, and exact Frobenius duality -/

section PropernessAndDuality
variable {n : ℕ}
/-- The zero matrix belongs to $\mathcal{FW}^n_{\alpha, 2}$ for every `α : BlockPartition n`. -/
theorem isBlockFactorWidthTwo_zero (α : BlockPartition n) :
    IsBlockFactorWidthTwo α (0 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨0, fun _ _ _ ↦ Matrix.PosSemidef.zero, α.liftPairSum_zero.symm⟩

/-- Nonnegative scalar multiplication preserves `Matrix.IsBlockFactorWidthTwo α`. -/
theorem IsBlockFactorWidthTwo.smul {α : BlockPartition n} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsBlockFactorWidthTwo α A) {c : ℝ} (hc : 0 ≤ c) : IsBlockFactorWidthTwo α (c • A) := by
  obtain ⟨X, hX, rfl⟩ := hA
  exact ⟨c • X, fun k l hkl ↦ (hX k l hkl).smul hc, (α.liftPairSum_smul c X).symm⟩

/-- Matrix addition preserves `Matrix.IsBlockFactorWidthTwo α`. -/
theorem IsBlockFactorWidthTwo.add {α : BlockPartition n} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsBlockFactorWidthTwo α A) (hB : IsBlockFactorWidthTwo α B) :
    IsBlockFactorWidthTwo α (A + B) := by
  obtain ⟨X, hX, rfl⟩ := hA; obtain ⟨Y, hY, rfl⟩ := hB
  exact ⟨X + Y, fun k l hkl ↦ (hX k l hkl).add (hY k l hkl), (α.liftPairSum_add X Y).symm⟩

/-- Every matrix in $\mathcal{FW}^n_{\alpha, 2}$ is positive semidefinite. -/
theorem IsBlockFactorWidthTwo.posSemidef {α : BlockPartition n} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsBlockFactorWidthTwo α A) : A.PosSemidef := by
  obtain ⟨X, hX, rfl⟩ := hA; exact α.posSemidef_liftPairSum hX

/-- Every matrix in $\mathcal{FW}^n_{\alpha, 2}$ is symmetric. -/
theorem IsBlockFactorWidthTwo.isSymm {α : BlockPartition n} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsBlockFactorWidthTwo α A) : A.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hA.posSemidef.isHermitian

/-- Pointedness of $\mathcal{FW}^n_{\alpha, 2}$: `A, -A ∈ FW_{α, 2}` implies `A = 0`. -/
theorem IsBlockFactorWidthTwo.eq_zero_of_neg {α : BlockPartition n}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsBlockFactorWidthTwo α A)
    (hneg : IsBlockFactorWidthTwo α (-A)) : A = 0 := by
  let As : SymmFrobenius (Fin n) := SymmFrobenius.ofIsSymm A hA.isSymm
  have h1 : As ∈ ProperCone.psdCone (Fin n) := ProperCone.mem_psdCone_iff.mpr hA.posSemidef
  have h2 : -As ∈ ProperCone.psdCone (Fin n) := by
    rw [ProperCone.mem_psdCone_iff, map_neg]; exact hneg.posSemidef
  exact SymmFrobenius.toMatrix_eq_zero_iff.mpr (ProperCone.isSalient_psdCone (Fin n) h1 h2)

/-- Strict-pair trace bound `(X k₀ l₀).trace ≤ (α.liftPairSum X).trace` for PSD summands. -/
theorem BlockPartition.trace_apply_le_trace_liftPairSum (α : BlockPartition n)
    {X : BlockPairFamily α} (hX : ∀ k l, k < l → (X k l).PosSemidef)
    {k₀ l₀ : Fin α.numBlocks} (hkl : k₀ < l₀) : (X k₀ l₀).trace ≤ (α.liftPairSum X).trace := by
  rw [α.trace_liftPairSum X]
  exact (Finset.single_le_sum (fun l hl ↦ (hX k₀ l (Finset.mem_filter.mp hl).2).trace_nonneg)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hkl⟩)).trans <| Finset.single_le_sum
      (fun k _ ↦ Finset.sum_nonneg fun l hl ↦ (hX k l (Finset.mem_filter.mp hl).2).trace_nonneg)
      (Finset.mem_univ k₀)

/-- Componentwise Frobenius–trace bound `‖X k₀ l₀‖_F ≤ tr(X k₀ l₀) ≤ tr(α.liftPairSum X)`. -/
theorem BlockPartition.norm_ofIsSymm_le_trace_liftPairSum (α : BlockPartition n)
    {X : BlockPairFamily α} (hX : ∀ k l, k < l → (X k l).PosSemidef)
    {k₀ l₀ : Fin α.numBlocks} (hkl : k₀ < l₀) :
    ‖SymmFrobenius.ofIsSymm (X k₀ l₀)
        (Matrix.isHermitian_iff_isSymm.mp (hX k₀ l₀ hkl).isHermitian)‖ ≤ (X k₀ l₀).trace ∧
      (X k₀ l₀).trace ≤ (α.liftPairSum X).trace :=
  ⟨PosSemidef.norm_ofIsSymm_le_trace (hX k₀ l₀ hkl), α.trace_apply_le_trace_liftPairSum hX hkl⟩

/-- Closedness of `{A | A.IsBlockFactorWidthTwo α}` in `Matrix (Fin n) (Fin n) ℝ` via trace-bounded
compactness of the positive semidefinite block-pair summands. -/
theorem isClosed_setOf_isBlockFactorWidthTwo (α : BlockPartition n) :
    IsClosed {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwo α A} := by
  rw [← closure_subset_iff_isClosed]; intro A₀ hA₀
  let R : ℝ := |A₀.trace| + 1
  have hR_nonneg : 0 ≤ R := by positivity
  let Box : Set (BlockPairFamily α) := Set.pi Set.univ fun k ↦ Set.pi Set.univ fun l ↦
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  have hBox_comp : IsCompact Box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let P : Set (BlockPairFamily α) :=
    ⋂ k : Fin α.numBlocks, ⋂ l : Fin α.numBlocks, {X : BlockPairFamily α | (X k l).PosSemidef}
  have hP_closed : IsClosed P := isClosed_iInter fun k ↦ isClosed_iInter fun l ↦ by
    have hproj : Continuous (fun X : BlockPairFamily α ↦ X k l) :=
      (continuous_apply l).comp (continuous_apply k)
    exact isClosed_setOfPred_posSemidef.preimage hproj
  let C : Set (Matrix (Fin n) (Fin n) ℝ) := α.liftPairSum '' (Box ∩ P)
  have hC_closed : IsClosed C :=
    ((hBox_comp.inter_right hP_closed).image α.continuous_liftPairSum).isClosed
  have hC_sub : C ⊆ {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwo α A} := by
    rintro _ ⟨X, ⟨-, hXP⟩, rfl⟩
    exact ⟨X, fun k l _ ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hXP k) l, rfl⟩
  refine hC_sub (hC_closed.closure_subset (mem_closure_iff.mpr fun V hV hA₀V ↦ ?_))
  let U : Set (Matrix (Fin n) (Fin n) ℝ) := {B | B.trace < R}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i))
      continuous_const
  have hA₀U : A₀ ∈ U := by change A₀.trace < |A₀.trace| + 1; linarith [le_abs_self A₀.trace]
  obtain ⟨B, ⟨⟨hBV, hBU⟩, ⟨X, hX, rfl⟩⟩⟩ :=
    mem_closure_iff.mp hA₀ (V ∩ U) (hV.inter hU_open) ⟨hA₀V, hA₀U⟩
  let X' : BlockPairFamily α := fun k l ↦ if k < l then X k l else 0
  refine ⟨α.liftPairSum X, hBV, X', ⟨?_, ?_⟩, α.liftPairSum_congr fun k l hkl ↦ by simp [X', hkl]⟩
  · intro k _ l _ r _ s _; dsimp only [X']; split_ifs with hkl
    · let Xsymm := SymmFrobenius.ofIsSymm (X k l)
        (Matrix.isHermitian_iff_isSymm.mp (hX k l hkl).isHermitian)
      have h1 : |X k l r s| ≤ ‖Xsymm‖ := SymmFrobenius.abs_toMatrix_apply_le_norm Xsymm r s
      have ⟨h2, h3⟩ := α.norm_ofIsSymm_le_trace_liftPairSum hX hkl
      have h4 : (α.liftPairSum X).trace < R := hBU
      exact abs_le.mp (by linarith)
    · exact ⟨neg_nonpos.mpr hR_nonneg, hR_nonneg⟩
  · refine Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun l ↦ ?_
    change (if k < l then X k l else 0).PosSemidef
    split_ifs with hkl <;> [exact hX k l hkl; exact Matrix.PosSemidef.zero]

/-- Closedness of `{A : Matrix (Fin n) (Fin n) ℝ | A.IsScaledDiagDominant}` for every `n : ℕ`. -/
theorem isClosed_setOf_isScaledDiagDominant (n : ℕ) :
    IsClosed {A : Matrix (Fin n) (Fin n) ℝ | IsScaledDiagDominant A} := by
  by_cases hn : 2 ≤ n
  · rw [show {A : Matrix (Fin n) (Fin n) ℝ | IsScaledDiagDominant A} =
        {A | IsBlockFactorWidthTwo (BlockPartition.unit n) A} by
      ext A; exact isScaledDiagDominant_iff_isBlockFactorWidthTwo_unit hn]
    exact isClosed_setOf_isBlockFactorWidthTwo (BlockPartition.unit n)
  · rw [show {A : Matrix (Fin n) (Fin n) ℝ | IsScaledDiagDominant A} =
        {A | IsSymmDiagDominant A} by
      ext A; refine ⟨fun hA ↦ ⟨hA.isSymm, fun i ↦ ?_⟩, fun hA ↦ hA.isScaledDiagDominant⟩
      have hempty : Finset.univ.erase i = ∅ := by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
          iff_false, not_ne_iff]; omega
      rw [hempty, Finset.sum_empty]; exact hA.diag_nonneg i]
    exact isClosed_setOf_isSymmDiagDominant

/-- For `2 ≤ α.numBlocks` and symmetric `M`, `(1 - t) • 1 + t • M ∈ FW_{α, 2}` on `[0, lam0]`. -/
theorem exists_pos_forall_one_sub_smul_add_isBlockFactorWidthTwo {α : BlockPartition n}
    (hp : 2 ≤ α.numBlocks) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    ∃ lam0 ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) lam0,
      IsBlockFactorWidthTwo α ((1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • M) := by
  obtain ⟨lam0, hlam0, hdd⟩ := exists_pos_forall_one_sub_smul_add_isSymmDiagDominant hM
  exact ⟨lam0, hlam0, fun t ht ↦ (hdd t ht).isBlockFactorWidthTwo hp⟩

/-- Strict `(0, 1)` perturbation corollary for `Matrix.IsBlockFactorWidthTwo`. -/
theorem exists_mem_Ioo_one_sub_smul_add_isBlockFactorWidthTwo {α : BlockPartition n}
    (hp : 2 ≤ α.numBlocks) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      IsBlockFactorWidthTwo α ((1 - lam) • (1 : Matrix (Fin n) (Fin n) ℝ) + lam • M) := by
  obtain ⟨lam0, ⟨hpos, hle1⟩, hall⟩ :=
    exists_pos_forall_one_sub_smul_add_isBlockFactorWidthTwo hp hM
  exact ⟨lam0 / 2, ⟨by linarith, by linarith⟩, hall (lam0 / 2) ⟨by linarith, by linarith⟩⟩

/-- Zero matrix membership in $\mathcal{FW}^n_{\alpha, 2}(V)$ for arbitrary `V`. -/
theorem isBlockFactorWidthTwoBasis_zero (α : BlockPartition n) (V : Matrix (Fin n) (Fin n) ℝ) :
    IsBlockFactorWidthTwoBasis (0 : Matrix (Fin n) (Fin n) ℝ) α V :=
  ⟨0, isBlockFactorWidthTwo_zero α, by simp⟩

/-- Nonnegative scalar multiplication preserves `Matrix.IsBlockFactorWidthTwoBasis`. -/
theorem IsBlockFactorWidthTwoBasis.smul {M : Matrix (Fin n) (Fin n) ℝ} {α : BlockPartition n}
    {V : Matrix (Fin n) (Fin n) ℝ} (hM : IsBlockFactorWidthTwoBasis M α V) {c : ℝ} (hc : 0 ≤ c) :
    IsBlockFactorWidthTwoBasis (c • M) α V := by
  obtain ⟨Q, hQ, rfl⟩ := hM; exact ⟨c • Q, hQ.smul hc, by simp⟩

/-- Matrix addition preserves `Matrix.IsBlockFactorWidthTwoBasis`. -/
theorem IsBlockFactorWidthTwoBasis.add {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} {α : BlockPartition n}
    {V : Matrix (Fin n) (Fin n) ℝ} (h₁ : IsBlockFactorWidthTwoBasis M₁ α V)
    (h₂ : IsBlockFactorWidthTwoBasis M₂ α V) : IsBlockFactorWidthTwoBasis (M₁ + M₂) α V := by
  obtain ⟨Q₁, hQ₁, rfl⟩ := h₁; obtain ⟨Q₂, hQ₂, rfl⟩ := h₂
  exact ⟨Q₁ + Q₂, hQ₁.add hQ₂, by simp [Matrix.mul_add, Matrix.add_mul]⟩

/-- Every matrix in $\mathcal{FW}^n_{\alpha, 2}(V)$ is positive semidefinite. -/
theorem IsBlockFactorWidthTwoBasis.posSemidef {M : Matrix (Fin n) (Fin n) ℝ}
    {α : BlockPartition n} {V : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsBlockFactorWidthTwoBasis M α V) : M.PosSemidef := by
  obtain ⟨Q, hQ, rfl⟩ := hM; rw [show Vᵀ = Vᴴ by ext; simp]
  exact hQ.posSemidef.conjTranspose_mul_mul_same V

/-- Every matrix in $\mathcal{FW}^n_{\alpha, 2}(V)$ is symmetric. -/
theorem IsBlockFactorWidthTwoBasis.isSymm {M : Matrix (Fin n) (Fin n) ℝ} {α : BlockPartition n}
    {V : Matrix (Fin n) (Fin n) ℝ} (hM : IsBlockFactorWidthTwoBasis M α V) : M.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hM.posSemidef.isHermitian

/-- Pointedness of $\mathcal{FW}^n_{\alpha, 2}(V)$ for arbitrary `V`. -/
theorem IsBlockFactorWidthTwoBasis.eq_zero_of_neg {M : Matrix (Fin n) (Fin n) ℝ}
    {α : BlockPartition n} {V : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsBlockFactorWidthTwoBasis M α V)
    (hneg : IsBlockFactorWidthTwoBasis (-M) α V) : M = 0 := by
  let Ms : SymmFrobenius (Fin n) := SymmFrobenius.ofIsSymm M hM.isSymm
  have h1 : Ms ∈ ProperCone.psdCone (Fin n) := ProperCone.mem_psdCone_iff.mpr hM.posSemidef
  have h2 : -Ms ∈ ProperCone.psdCone (Fin n) := by
    rw [ProperCone.mem_psdCone_iff, map_neg]; exact hneg.posSemidef
  exact SymmFrobenius.toMatrix_eq_zero_iff.mpr (ProperCone.isSalient_psdCone (Fin n) h1 h2)

/-- Trace pairing identity for basis-transformed lifted sums. -/
theorem BlockPartition.trace_congr_liftPairSum_mul (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) (Y : BlockPairFamily α) (X : Matrix (Fin n) (Fin n) ℝ) :
    ((Vᵀ * α.liftPairSum Y * V) * X).trace = ∑ k : Fin α.numBlocks,
      ∑ l ∈ Finset.univ.filter (k < ·),
        ((α.pairSelector k l * V * X * Vᵀ * (α.pairSelector k l)ᵀ) * Y k l).trace := by
  have hcyc : ((Vᵀ * α.liftPairSum Y * V) * X).trace = ((V * X * Vᵀ) * α.liftPairSum Y).trace := by
    rw [Matrix.mul_assoc (Vᵀ * α.liftPairSum Y) V X,
      Matrix.mul_assoc Vᵀ (α.liftPairSum Y) (V * X),
      Matrix.trace_mul_comm Vᵀ (α.liftPairSum Y * (V * X)),
      Matrix.mul_assoc (α.liftPairSum Y) (V * X) Vᵀ,
      Matrix.trace_mul_comm (α.liftPairSum Y) (V * X * Vᵀ), Matrix.mul_assoc V X Vᵀ]
  rw [hcyc, α.trace_mul_liftPairSum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    simp only [Matrix.mul_assoc]

/-- **Exact Frobenius dual characterization of $(\mathcal{FW}^n_{\alpha, 2}(V))^*$**. -/
theorem isBlockFactorWidthTwoBasisDual_iff_forall_pairSelector_posSemidef {α : BlockPartition n}
    {V X : Matrix (Fin n) (Fin n) ℝ} :
    IsBlockFactorWidthTwoBasisDual X α V ↔ X.IsSymm ∧ ∀ k l : Fin α.numBlocks, k < l →
      (α.pairSelector k l * V * X * Vᵀ * (α.pairSelector k l)ᵀ).PosSemidef := by
  refine ⟨fun ⟨hX, hdual⟩ ↦ ⟨hX, fun k₀ l₀ hkl₀ ↦ ?_⟩, fun ⟨hX, hblk⟩ ↦ ⟨hX, fun M hM ↦ ?_⟩⟩
  · set B := α.pairSelector k₀ l₀ * V * X * Vᵀ * (α.pairSelector k₀ l₀)ᵀ
    have hB_symm : B.IsSymm := by
      rw [Matrix.IsSymm]
      simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, hX.eq, Matrix.mul_assoc]
    refine hB_symm.posSemidef_iff_forall_trace_mul_nonneg.mpr fun Z hZ ↦ ?_
    let Y : BlockPairFamily α := fun k l ↦ if h : k = k₀ ∧ l = l₀ then h.1 ▸ h.2 ▸ Z else 0
    have hY_psd : ∀ k l, k < l → (Y k l).PosSemidef := fun k l _ ↦ by
      dsimp only [Y]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact hZ
      · exact Matrix.PosSemidef.zero
    have hnn := hdual _ (isBlockFactorWidthTwoBasis_iff_exists_liftPairSum.mpr ⟨Y, hY_psd, rfl⟩)
    rw [α.trace_congr_liftPairSum_mul, Finset.sum_eq_single k₀] at hnn
    · rw [Finset.sum_eq_single l₀] at hnn
      · simpa only [Y, and_self, ↓reduceDIte] using hnn
      · intro l _ hl; simp [Y, hl]
      · exact fun hl₀ ↦ False.elim (hl₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hkl₀⟩))
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ ↦ by simp [Y, hk]
    · exact fun hk₀ ↦ False.elim (hk₀ (Finset.mem_univ k₀))
  · obtain ⟨Y, hY, rfl⟩ := isBlockFactorWidthTwoBasis_iff_exists_liftPairSum.mp hM
    rw [α.trace_congr_liftPairSum_mul]
    exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l hl ↦
      (hblk k l (Finset.mem_filter.mp hl).2).trace_mul_nonneg (hY k l (Finset.mem_filter.mp hl).2)

/-- **Exact Frobenius dual characterization of $(\mathcal{FW}^n_{\alpha, 2})^*$**. -/
theorem isBlockFactorWidthTwoDual_iff_forall_pairSelector_posSemidef {α : BlockPartition n}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    IsBlockFactorWidthTwoDual α X ↔ X.IsSymm ∧ ∀ k l : Fin α.numBlocks, k < l →
      (α.pairSelector k l * X * (α.pairSelector k l)ᵀ).PosSemidef := by
  rw [← isBlockFactorWidthTwoBasisDual_one,
    isBlockFactorWidthTwoBasisDual_iff_forall_pairSelector_posSemidef]; simp

/-- Every positive semidefinite matrix belongs to $(\mathcal{FW}^n_{\alpha, 2}(V))^*$. -/
theorem PosSemidef.isBlockFactorWidthTwoBasisDual {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (α : BlockPartition n) (V : Matrix (Fin n) (Fin n) ℝ) :
    IsBlockFactorWidthTwoBasisDual X α V :=
  ⟨Matrix.isHermitian_iff_isSymm.mp hX.isHermitian,
    fun _ hM ↦ hM.posSemidef.trace_mul_nonneg hX⟩

/-- Every positive semidefinite matrix belongs to $(\mathcal{FW}^n_{\alpha, 2})^*$. -/
theorem PosSemidef.isBlockFactorWidthTwoDual {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (α : BlockPartition n) : IsBlockFactorWidthTwoDual α X :=
  isBlockFactorWidthTwoBasisDual_one.mp (PosSemidef.isBlockFactorWidthTwoBasisDual hX α 1)

/-- Continuous `ℝ`-linear congruence map `Q ↦ Vᵀ * Q * V` on `Matrix.SymmFrobenius m`. -/
@[expose] noncomputable def SymmFrobenius.congrCLM {m : Type*} [Fintype m] (V : Matrix m m ℝ) :
    SymmFrobenius m →L[ℝ] SymmFrobenius m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Q ↦ SymmFrobenius.ofIsSymm (Vᵀ * Q.toMatrix * V) <| by
        rw [Matrix.IsSymm]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
          Q.transpose_toMatrix, Matrix.mul_assoc]
      map_add' := fun _ _ ↦
        SymmFrobenius.toMatrix_injective (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun _ _ ↦ SymmFrobenius.toMatrix_injective (by simp) }

@[simp, grind =] theorem SymmFrobenius.toMatrix_congrCLM {m : Type*} [Fintype m]
    (V : Matrix m m ℝ) (Q : SymmFrobenius m) :
    (SymmFrobenius.congrCLM V Q).toMatrix = Vᵀ * Q.toMatrix * V := rfl

@[simp] theorem SymmFrobenius.congrCLM_one {m : Type*} [Fintype m] [DecidableEq m] :
    SymmFrobenius.congrCLM (1 : Matrix m m ℝ) = ContinuousLinearMap.id ℝ (SymmFrobenius m) := by
  ext Q i j; simp

/-- Composition compatibility `congrCLM V₂ (congrCLM V₁ Q) = congrCLM (V₁ * V₂) Q`. -/
theorem SymmFrobenius.congrCLM_mul {m : Type*} [Fintype m] (V₁ V₂ : Matrix m m ℝ)
    (Q : SymmFrobenius m) :
    SymmFrobenius.congrCLM V₂ (SymmFrobenius.congrCLM V₁ Q) =
      SymmFrobenius.congrCLM (V₁ * V₂) Q :=
  SymmFrobenius.toMatrix_injective (by simp only [toMatrix_congrCLM, Matrix.transpose_mul,
    Matrix.mul_assoc])
end PropernessAndDuality
end PaperLib.Matrix

namespace PaperLib.ConvexCone

open _root_.ConvexCone _root_.Matrix
open PaperLib.Matrix
/-- Pointed convex cone $\mathcal{FW}^n_{\alpha, 2}(V)$ in `Matrix.SymmFrobenius (Fin n)`. -/
@[expose] def blockFactorWidthTwoBasisCone {n : ℕ} (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) : ConvexCone ℝ (Matrix.SymmFrobenius (Fin n)) where
  carrier := {M | IsBlockFactorWidthTwoBasis M.toMatrix α V}
  smul_mem' c hc {_} hM := by simp only [Set.mem_ofPred_eq, map_smul] at hM ⊢; exact hM.smul hc.le
  add_mem' {_} h₁ {_} h₂ := by simp only [Set.mem_ofPred_eq, map_add] at h₁ h₂ ⊢; exact h₁.add h₂

lemma blockFactorWidthTwoBasisCone_def {n : ℕ} (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    (blockFactorWidthTwoBasisCone α V : Set (Matrix.SymmFrobenius (Fin n))) =
      {M | IsBlockFactorWidthTwoBasis M.toMatrix α V} := rfl

@[simp, grind =] lemma mem_blockFactorWidthTwoBasisCone_iff {n : ℕ} {α : BlockPartition n}
    {V : Matrix (Fin n) (Fin n) ℝ} {M : Matrix.SymmFrobenius (Fin n)} :
    M ∈ blockFactorWidthTwoBasisCone α V ↔ IsBlockFactorWidthTwoBasis M.toMatrix α V := .rfl

/-- `ConvexCone.blockFactorWidthTwoBasisCone α V` is salient for every `V`. -/
theorem salient_blockFactorWidthTwoBasisCone {n : ℕ} (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) : (blockFactorWidthTwoBasisCone α V).Salient :=
  fun _ hM hne hneg ↦ hne <| Matrix.SymmFrobenius.toMatrix_eq_zero_iff.mp <|
    hM.eq_zero_of_neg (by simpa only [mem_blockFactorWidthTwoBasisCone_iff, map_neg] using hneg)
end PaperLib.ConvexCone

namespace PaperLib.ProperCone

open _root_.ProperCone _root_.Matrix
open PaperLib.Matrix
section BlockCones
variable {n : ℕ}
/-- The $\alpha$-block factor-width-two proper cone $\mathcal{FW}^n_{\alpha, 2}$ in
`Matrix.SymmFrobenius (Fin n)`. -/
@[expose] def blockFactorWidthTwoCone (α : BlockPartition n) :
    ProperCone ℝ (Matrix.SymmFrobenius (Fin n)) where
  carrier := {X | IsBlockFactorWidthTwo α X.toMatrix}
  add_mem' {_ _} hX hY := by simp only [Set.mem_ofPred_eq, map_add] at hX hY ⊢; exact hX.add hY
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact isBlockFactorWidthTwo_zero α
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change IsBlockFactorWidthTwo α ((c : ℝ) • X).toMatrix; rw [map_smul]; exact hX.smul c.2
  isClosed' := (isClosed_setOf_isBlockFactorWidthTwo α).preimage
    Matrix.SymmFrobenius.continuous_toMatrix

lemma blockFactorWidthTwoCone_def (α : BlockPartition n) :
    (blockFactorWidthTwoCone α : Set (Matrix.SymmFrobenius (Fin n))) =
      {X | IsBlockFactorWidthTwo α X.toMatrix} := rfl

@[simp, grind =] lemma mem_blockFactorWidthTwoCone_iff {α : BlockPartition n}
    {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ blockFactorWidthTwoCone α ↔ IsBlockFactorWidthTwo α X.toMatrix := .rfl

/-- Inclusion `ProperCone.blockFactorWidthTwoCone α ≤ ProperCone.psdCone (Fin n)`. -/
theorem blockFactorWidthTwoCone_le_psdCone (α : BlockPartition n) :
    blockFactorWidthTwoCone α ≤ psdCone (Fin n) := fun _ hX ↦ hX.posSemidef

/-- Monotonicity of `ProperCone.blockFactorWidthTwoCone` along `α ≤ β` (`2 ≤ β.numBlocks`). -/
theorem blockFactorWidthTwoCone_mono {α β : BlockPartition n} (hαβ : α ≤ β)
    (hq : 2 ≤ β.numBlocks) : blockFactorWidthTwoCone α ≤ blockFactorWidthTwoCone β :=
  fun _ hX ↦ hX.mono hαβ hq

/-- `ProperCone.blockFactorWidthTwoCone α` is salient (pointed) for every `α`. -/
theorem isSalient_blockFactorWidthTwoCone (α : BlockPartition n) :
    (blockFactorWidthTwoCone α).IsSalient :=
  (isSalient_psdCone (Fin n)).anti (blockFactorWidthTwoCone_le_psdCone α)

/-- For `2 ≤ α.numBlocks`, the identity matrix lies in `interior (blockFactorWidthTwoCone α)`. -/
theorem one_mem_interior_blockFactorWidthTwoCone {α : BlockPartition n}
    (hp : 2 ≤ α.numBlocks) :
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin n) (Fin n) ℝ) Matrix.isSymm_one ∈
      interior (blockFactorWidthTwoCone α : Set (Matrix.SymmFrobenius (Fin n))) :=
  interior_mono (show {X : Matrix.SymmFrobenius (Fin n) | IsSymmDiagDominant X.toMatrix} ⊆ _ from
    fun _ hX ↦ hX.isBlockFactorWidthTwo hp) one_mem_interior_symmDiagDominant

/-- Whenever `2 ≤ α.numBlocks`, `ProperCone.blockFactorWidthTwoCone α` is solid. -/
theorem isSolid_blockFactorWidthTwoCone {α : BlockPartition n} (hp : 2 ≤ α.numBlocks) :
    (blockFactorWidthTwoCone α).IsSolid := ⟨_, one_mem_interior_blockFactorWidthTwoCone hp⟩

/-- Whenever `2 ≤ α.numBlocks`, `ProperCone.blockFactorWidthTwoCone α` is regular. -/
theorem isRegular_blockFactorWidthTwoCone {α : BlockPartition n} (hp : 2 ≤ α.numBlocks) :
    (blockFactorWidthTwoCone α).IsRegular :=
  ⟨isSalient_blockFactorWidthTwoCone α, isSolid_blockFactorWidthTwoCone hp⟩

/-- Membership in `ProperCone.innerDual (blockFactorWidthTwoCone α)` coincides with
`IsBlockFactorWidthTwoDual α`. -/
theorem mem_innerDual_blockFactorWidthTwoCone_iff {α : BlockPartition n}
    {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ _root_.ProperCone.innerDual
        (blockFactorWidthTwoCone α : Set (Matrix.SymmFrobenius (Fin n))) ↔
      IsBlockFactorWidthTwoDual α X.toMatrix := by
  rw [mem_innerDual, isBlockFactorWidthTwoDual_iff]
  refine ⟨fun h ↦ ⟨X.isSymm_toMatrix, fun A hA ↦ ?_⟩, fun ⟨_, h⟩ A hA ↦ ?_⟩
  · have hAs : 0 ≤ inner ℝ (Matrix.SymmFrobenius.ofIsSymm A hA.isSymm) X :=
      h (mem_blockFactorWidthTwoCone_iff.mpr hA)
    rwa [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hAs
  · rw [Matrix.SymmFrobenius.inner_eq_trace_mul]; exact h A.toMatrix hA

/-- Principal-pair PSD characterization of
`_root_.ProperCone.innerDual (blockFactorWidthTwoCone α)`. -/
theorem mem_innerDual_blockFactorWidthTwoCone_iff_forall_pairSelector_posSemidef
    {α : BlockPartition n} {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ _root_.ProperCone.innerDual
        (blockFactorWidthTwoCone α : Set (Matrix.SymmFrobenius (Fin n))) ↔
      ∀ k l : Fin α.numBlocks, k < l →
        (α.pairSelector k l * X.toMatrix * (α.pairSelector k l)ᵀ).PosSemidef := by
  rw [mem_innerDual_blockFactorWidthTwoCone_iff,
    isBlockFactorWidthTwoDual_iff_forall_pairSelector_posSemidef]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨X.isSymm_toMatrix, h⟩⟩

private lemma isScaledDiagDominant_of_mem_psdCone_of_support {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix.SymmFrobenius ι} (hM : M ∈ psdCone ι) (a b : ι)
    (hsupp : ∀ k l : ι, ((k ≠ a ∧ k ≠ b) ∨ (l ≠ a ∧ l ≠ b)) → M.toMatrix k l = 0) :
    IsScaledDiagDominant M.toMatrix := by
  obtain ⟨hdiag, hminor⟩ := mem_sddDualCone_iff.mp (psdCone_le_sddDualCone hM)
  have hoff_not_ab : ∀ i j : ι, j ≠ i → (i ≠ a ∧ i ≠ b ∨ j ≠ a ∧ j ≠ b) →
      M.toMatrix i j = 0 := fun i j _ h ↦ hsupp i j h
  rcases eq_or_ne a b with rfl | hab
  · refine IsSymmDiagDominant.isScaledDiagDominant ⟨M.isSymm_toMatrix, fun i ↦ ?_⟩
    rw [Finset.sum_eq_zero fun j hj ↦ by
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      by_cases hia : i = a
      · subst i; rw [hoff_not_ab a j hji (.inr ⟨hji, hji⟩), abs_zero]
      · rw [hoff_not_ab i j hji (.inl ⟨hia, hia⟩), abs_zero]]
    exact hdiag i
  · by_cases ha0 : M.toMatrix a a = 0
    · have hab0 : M.toMatrix a b = 0 := sq_eq_zero_iff.mp <| le_antisymm
        (by simpa [ha0] using hminor a b) (sq_nonneg _)
      refine IsSymmDiagDominant.isScaledDiagDominant ⟨M.isSymm_toMatrix, fun i ↦ ?_⟩
      rw [Finset.sum_eq_zero fun j hj ↦ by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        by_cases hia : i = a
        · subst i
          by_cases hjb : j = b
          · subst j; rw [hab0, abs_zero]
          · rw [hoff_not_ab a j hji (.inr ⟨hji, hjb⟩), abs_zero]
        · by_cases hib : i = b
          · subst i
            by_cases hja : j = a
            · subst j; rw [M.toMatrix_apply_comm b a, hab0, abs_zero]
            · rw [hoff_not_ab b j hji (.inr ⟨hja, hji⟩), abs_zero]
          · rw [hoff_not_ab i j hji (.inl ⟨hia, hib⟩), abs_zero]]
      exact hdiag i
    · by_cases hb0 : M.toMatrix b b = 0
      · have hab0 : M.toMatrix a b = 0 := sq_eq_zero_iff.mp <| le_antisymm
          (by simpa [hb0] using hminor a b) (sq_nonneg _)
        refine IsSymmDiagDominant.isScaledDiagDominant ⟨M.isSymm_toMatrix, fun i ↦ ?_⟩
        rw [Finset.sum_eq_zero fun j hj ↦ by
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          by_cases hia : i = a
          · subst i
            by_cases hjb : j = b
            · subst j; rw [hab0, abs_zero]
            · rw [hoff_not_ab a j hji (.inr ⟨hji, hjb⟩), abs_zero]
          · by_cases hib : i = b
            · subst i
              by_cases hja : j = a
              · subst j; rw [M.toMatrix_apply_comm b a, hab0, abs_zero]
              · rw [hoff_not_ab b j hji (.inr ⟨hja, hji⟩), abs_zero]
            · rw [hoff_not_ab i j hji (.inl ⟨hia, hib⟩), abs_zero]]
        exact hdiag i
      · have haa : 0 < M.toMatrix a a := lt_of_le_of_ne (hdiag a) (Ne.symm ha0)
        have hbb : 0 < M.toMatrix b b := lt_of_le_of_ne (hdiag b) (Ne.symm hb0)
        let d : ι → ℝ := fun k ↦
          if k = a then √(M.toMatrix b b) else if k = b then √(M.toMatrix a a) else 1
        have hd : ∀ k : ι, 0 < d k := fun k ↦ by dsimp [d]; split_ifs <;> positivity
        have hab_le : |M.toMatrix a b| ≤ √(M.toMatrix a a) * √(M.toMatrix b b) := by
          rw [← Real.sqrt_mul haa.le]; exact Real.abs_le_sqrt (hminor a b)
        refine isScaledDiagDominant_iff.mpr ⟨M.isSymm_toMatrix, d, hd,
          (isSymmDiagDominant_diagonal_mul_diagonal_iff hd).mpr
            ⟨M.isSymm_toMatrix, fun i ↦ ?_⟩⟩
        by_cases hia : i = a
        · subst i
          have hsum : (∑ j ∈ Finset.univ.erase a, |M.toMatrix a j| * d j) =
              |M.toMatrix a b| * d b := by
            refine Finset.sum_eq_single b (fun j hj hjb ↦ ?_) (fun hb_not ↦
              (hb_not (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)).elim)
            have hja : j ≠ a := Finset.ne_of_mem_erase hj
            rw [hoff_not_ab a j hja (.inr ⟨hja, hjb⟩), abs_zero, zero_mul]
          rw [hsum]; simp only [d, ↓reduceIte, hab.symm]
          calc |M.toMatrix a b| * √(M.toMatrix a a)
              ≤ (√(M.toMatrix a a) * √(M.toMatrix b b)) * √(M.toMatrix a a) :=
                mul_le_mul_of_nonneg_right hab_le (Real.sqrt_nonneg _)
            _ = (√(M.toMatrix a a) * √(M.toMatrix a a)) * √(M.toMatrix b b) := by ring
            _ = M.toMatrix a a * √(M.toMatrix b b) := by rw [Real.mul_self_sqrt haa.le]
        · by_cases hib : i = b
          · subst i
            have hsum : (∑ j ∈ Finset.univ.erase b, |M.toMatrix b j| * d j) =
                |M.toMatrix b a| * d a := by
              refine Finset.sum_eq_single a (fun j hj hja ↦ ?_) (fun ha_not ↦
                (ha_not (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)).elim)
              have hjb : j ≠ b := Finset.ne_of_mem_erase hj
              rw [hoff_not_ab b j hjb (.inr ⟨hja, hjb⟩), abs_zero, zero_mul]
            rw [hsum, M.toMatrix_apply_comm b a]; simp only [d, ↓reduceIte, hab.symm]
            calc |M.toMatrix a b| * √(M.toMatrix b b)
                ≤ (√(M.toMatrix a a) * √(M.toMatrix b b)) * √(M.toMatrix b b) :=
                  mul_le_mul_of_nonneg_right hab_le (Real.sqrt_nonneg _)
              _ = (√(M.toMatrix b b) * √(M.toMatrix b b)) * √(M.toMatrix a a) := by ring
              _ = M.toMatrix b b * √(M.toMatrix a a) := by rw [Real.mul_self_sqrt hbb.le]
          · rw [Finset.sum_eq_zero fun j hj ↦ by
              rw [hoff_not_ab i j (Finset.ne_of_mem_erase hj) (.inl ⟨hia, hib⟩),
                abs_zero, zero_mul]]
            rw [hsupp i i (.inl ⟨hia, hib⟩), zero_mul]

/-- Membership in `ProperCone.sddCone ι` coincides with `Matrix.IsScaledDiagDominant` on
`X.toMatrix`. -/
theorem mem_sddCone_iff_isScaledDiagDominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix.SymmFrobenius ι} :
    X ∈ sddCone ι ↔ IsScaledDiagDominant X.toMatrix := by
  refine ⟨?_, fun hX ↦ ?_⟩
  · rintro ⟨M, hM, rfl⟩
    rw [map_sum]
    exact Finset.sum_induction (fun p ↦ (M p).toMatrix) IsScaledDiagDominant
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) isScaledDiagDominant_zero
      fun p _ ↦ isScaledDiagDominant_of_mem_psdCone_of_support (hM p).1 p.1 p.2 (hM p).2
  · by_cases hempty : IsEmpty ι
    · have : Subsingleton (Matrix.SymmFrobenius ι) :=
        Matrix.SymmFrobenius.toMatrix_injective.subsingleton
      exact Subsingleton.elim X 0 ▸ (sddCone ι).zero_mem
    · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hempty
      obtain ⟨m, V, hXV, hsupp⟩ := hasFactorWidthLE_iff_card_filter.mp
        (isScaledDiagDominant_iff_hasFactorWidthLE_two.mp hX)
      have hp_ex : ∀ r : Fin m, ∃ p : ι × ι, ∀ i : ι, V i r ≠ 0 → i = p.1 ∨ i = p.2 := fun r ↦ by
        let sr : Finset ι := Finset.univ.filter fun i ↦ V i r ≠ 0
        have hcard : sr.card ≤ 2 := hsupp r
        rcases (by omega : sr.card = 0 ∨ sr.card = 1 ∨ sr.card = 2) with h0 | h1 | h2
        · refine ⟨(i₀, i₀), fun i hi ↦ False.elim ?_⟩
          have hmem : i ∈ sr := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [Finset.card_eq_zero.mp h0] at hmem
          exact Finset.notMem_empty i hmem
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
          refine ⟨(a, a), fun i hi ↦ .inl ?_⟩
          have hmem : i ∈ sr := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          exact Finset.mem_singleton.mp (ha ▸ hmem)
        · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
          refine ⟨(a, b), fun i hi ↦ ?_⟩
          have hmem : i ∈ sr := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          simpa only [Finset.mem_insert, Finset.mem_singleton] using
            (hab ▸ hmem : i ∈ ({a, b} : Finset ι))
      choose pOf hpOf using hp_ex
      let N : Fin m → Matrix.SymmFrobenius ι :=
        fun r ↦ Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 fun i ↦ V i r)
      let M : ι × ι → Matrix.SymmFrobenius ι :=
        fun p ↦ ∑ r ∈ Finset.univ.filter (pOf · = p), N r
      rw [mem_sddCone_iff]
      refine ⟨M, fun p ↦ ⟨Submodule.sum_mem (psdCone ι).toPointedCone
        fun r _ ↦ outerSelf_mem_psdCone _, fun k l hkl ↦ ?_⟩, ?_⟩
      · rw [map_sum, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hp_eq : pOf r = p := (Finset.mem_filter.mp hr).2
        rw [Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
        change V k r * V l r = 0
        rcases hkl with ⟨hk1, hk2⟩ | ⟨hl1, hl2⟩
        · have hVk0 : V k r = 0 := by
            by_contra hne
            rcases hpOf r k hne with h1 | h2
            · exact hk1 (hp_eq ▸ h1)
            · exact hk2 (hp_eq ▸ h2)
          rw [hVk0, zero_mul]
        · have hVl0 : V l r = 0 := by
            by_contra hne
            rcases hpOf r l hne with h1 | h2
            · exact hl1 (hp_eq ▸ h1)
            · exact hl2 (hp_eq ▸ h2)
          rw [hVl0, mul_zero]
      · have hfib : (∑ p : ι × ι, M p) = ∑ r : Fin m, N r :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) N
        rw [hfib]
        apply Matrix.SymmFrobenius.toMatrix_injective
        rw [hXV, map_sum]
        ext i j
        simp [N, Matrix.sum_apply, Matrix.mul_apply]

/-- For `2 ≤ n`, `sddCone (Fin n) = blockFactorWidthTwoCone (BlockPartition.unit n)`. -/
theorem sddCone_eq_blockFactorWidthTwoCone_unit {n : ℕ} (hn : 2 ≤ n) :
    sddCone (Fin n) = blockFactorWidthTwoCone (BlockPartition.unit n) := by
  ext X
  exact mem_sddCone_iff_isScaledDiagDominant.trans
    (isScaledDiagDominant_iff_isBlockFactorWidthTwo_unit hn)

private noncomputable def congrHomeomorph (u : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    Matrix.SymmFrobenius (Fin n) ≃ₜ Matrix.SymmFrobenius (Fin n) where
  toFun := PaperLib.Matrix.SymmFrobenius.congrCLM (u : Matrix (Fin n) (Fin n) ℝ)
  invFun := PaperLib.Matrix.SymmFrobenius.congrCLM (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ)
  left_inv Q := by
    rw [PaperLib.Matrix.SymmFrobenius.congrCLM_mul, u.mul_inv,
      PaperLib.Matrix.SymmFrobenius.congrCLM_one,
      ContinuousLinearMap.id_apply]
  right_inv Q := by
    rw [PaperLib.Matrix.SymmFrobenius.congrCLM_mul, u.inv_mul,
      PaperLib.Matrix.SymmFrobenius.congrCLM_one,
      ContinuousLinearMap.id_apply]
  continuous_toFun :=
    (PaperLib.Matrix.SymmFrobenius.congrCLM (u : Matrix (Fin n) (Fin n) ℝ)).continuous
  continuous_invFun :=
    (PaperLib.Matrix.SymmFrobenius.congrCLM (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ)).continuous

/-- Basis-transformed proper cone $\mathcal{FW}^n_{\alpha, 2}(V)$ in `Matrix.SymmFrobenius (Fin n)`
for invertible `V` (`hV : IsUnit V`). -/
@[expose] noncomputable def blockFactorWidthTwoBasisCone (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) (hV : IsUnit V) :
    ProperCone ℝ (Matrix.SymmFrobenius (Fin n)) where
  carrier := {M | IsBlockFactorWidthTwoBasis M.toMatrix α V}
  add_mem' {_ _} h₁ h₂ := by simp only [Set.mem_ofPred_eq, map_add] at h₁ h₂ ⊢; exact h₁.add h₂
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]; exact isBlockFactorWidthTwoBasis_zero α V
  smul_mem' c {M} hM := by
    simp only [Set.mem_ofPred_eq] at hM ⊢
    change IsBlockFactorWidthTwoBasis ((c : ℝ) • M).toMatrix α V; rw [map_smul]; exact hM.smul c.2
  isClosed' := by
    obtain ⟨u, rfl⟩ := hV
    have hEq : {M : Matrix.SymmFrobenius (Fin n) |
          IsBlockFactorWidthTwoBasis M.toMatrix α (u : Matrix (Fin n) (Fin n) ℝ)} =
        (congrHomeomorph u).symm ⁻¹'
          (blockFactorWidthTwoCone α : Set (Matrix.SymmFrobenius (Fin n))) := by
      ext M; refine ⟨?_, fun h ↦ ⟨((congrHomeomorph u).symm M).toMatrix, h, ?_⟩⟩
      · rintro ⟨Q, hQ, hMQ⟩
        have hM : congrHomeomorph u (Matrix.SymmFrobenius.ofIsSymm Q hQ.isSymm) = M :=
          Matrix.SymmFrobenius.toMatrix_injective hMQ.symm
        simpa only [← hM, Homeomorph.symm_apply_apply, Set.mem_preimage, SetLike.mem_coe,
          mem_blockFactorWidthTwoCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm] using hQ
      · exact congrArg Matrix.SymmFrobenius.toMatrix ((congrHomeomorph u).apply_symm_apply M).symm
    rw [hEq]
    exact (blockFactorWidthTwoCone α).isClosed.preimage (congrHomeomorph u).symm.continuous

lemma blockFactorWidthTwoBasisCone_def (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) (hV : IsUnit V) :
    (blockFactorWidthTwoBasisCone α V hV : Set (Matrix.SymmFrobenius (Fin n))) =
      {M | IsBlockFactorWidthTwoBasis M.toMatrix α V} := rfl

@[simp, grind =] lemma mem_blockFactorWidthTwoBasisCone_iff {α : BlockPartition n}
    {V : Matrix (Fin n) (Fin n) ℝ} {hV : IsUnit V} {M : Matrix.SymmFrobenius (Fin n)} :
    M ∈ blockFactorWidthTwoBasisCone α V hV ↔ IsBlockFactorWidthTwoBasis M.toMatrix α V := .rfl

/-- Inclusion `ProperCone.blockFactorWidthTwoBasisCone α V hV ≤ ProperCone.psdCone (Fin n)`. -/
theorem blockFactorWidthTwoBasisCone_le_psdCone (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) (hV : IsUnit V) :
    blockFactorWidthTwoBasisCone α V hV ≤ psdCone (Fin n) := fun _ hM ↦ hM.posSemidef

/-- `ProperCone.blockFactorWidthTwoBasisCone α V hV` is salient for invertible `V`. -/
theorem isSalient_blockFactorWidthTwoBasisCone (α : BlockPartition n)
    (V : Matrix (Fin n) (Fin n) ℝ) (hV : IsUnit V) :
    (blockFactorWidthTwoBasisCone α V hV).IsSalient :=
  (isSalient_psdCone (Fin n)).anti (blockFactorWidthTwoBasisCone_le_psdCone α V hV)

/-- Whenever `2 ≤ α.numBlocks` and `IsUnit V`, `blockFactorWidthTwoBasisCone α V hV` is regular. -/
theorem isRegular_blockFactorWidthTwoBasisCone {α : BlockPartition n}
    (hp : 2 ≤ α.numBlocks) {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsUnit V) :
    (blockFactorWidthTwoBasisCone α V hV).IsRegular := by
  refine ⟨isSalient_blockFactorWidthTwoBasisCone α V hV, ?_⟩; obtain ⟨u, rfl⟩ := hV
  have himg : congrHomeomorph u '' (blockFactorWidthTwoCone α : Set _) ⊆
      (blockFactorWidthTwoBasisCone α (u : Matrix (Fin n) (Fin n) ℝ) u.isUnit : Set _) := by
    rintro _ ⟨Q, hQ, rfl⟩; exact ⟨Q.toMatrix, hQ, rfl⟩
  refine ⟨congrHomeomorph u (Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one),
    interior_mono himg ?_⟩
  rw [← (congrHomeomorph u).image_interior]
  exact ⟨_, one_mem_interior_blockFactorWidthTwoCone hp, rfl⟩

/-- Membership in `ProperCone.innerDual (blockFactorWidthTwoBasisCone α V hV)` coincides with
`IsBlockFactorWidthTwoBasisDual α V`. -/
theorem mem_innerDual_blockFactorWidthTwoBasisCone_iff {α : BlockPartition n}
    {V : Matrix (Fin n) (Fin n) ℝ} {hV : IsUnit V} {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ _root_.ProperCone.innerDual
        (blockFactorWidthTwoBasisCone α V hV : Set (Matrix.SymmFrobenius (Fin n))) ↔
      IsBlockFactorWidthTwoBasisDual X.toMatrix α V := by
  rw [mem_innerDual, isBlockFactorWidthTwoBasisDual_iff]
  refine ⟨fun h ↦ ⟨X.isSymm_toMatrix, fun M hM ↦ ?_⟩, fun ⟨_, h⟩ M hM ↦ ?_⟩
  · have hMs : 0 ≤ inner ℝ (Matrix.SymmFrobenius.ofIsSymm M hM.isSymm) X :=
      h (mem_blockFactorWidthTwoBasisCone_iff.mpr hM)
    rwa [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hMs
  · rw [Matrix.SymmFrobenius.inner_eq_trace_mul]; exact h M.toMatrix hM
end BlockCones
end PaperLib.ProperCone

/-! ### 4. Zheng–Sootla–Papachristodoulou primal–dual partition hierarchy -/

namespace PaperLib.Matrix

open _root_.Matrix
section Hierarchy
/-- Whenever `γ.numBlocks = 2`, $\mathcal{FW}^n_{\gamma, 2} = \mathbb{S}^n_+$. -/
theorem isBlockFactorWidthTwo_iff_posSemidef_of_numBlocks_eq_two {n : ℕ} {γ : BlockPartition n}
    (hγ : γ.numBlocks = 2) {A : Matrix (Fin n) (Fin n) ℝ} :
    IsBlockFactorWidthTwo γ A ↔ A.PosSemidef := by
  refine ⟨fun hA ↦ hA.posSemidef, fun hA ↦ ?_⟩
  let i₀ : Fin γ.numBlocks := ⟨0, by omega⟩; let i₁ : Fin γ.numBlocks := ⟨1, by omega⟩
  have hi₀₁ : i₀ < i₁ := by change (0 : ℕ) < 1; omega
  let X : BlockPairFamily γ := fun k l ↦ γ.pairSelector k l * A * (γ.pairSelector k l)ᵀ
  refine ⟨X, fun k l _ ↦ by
    dsimp only [X]; rw [BlockPartition.pairSelector_mul_mul_transpose]; exact hA.submatrix _, ?_⟩
  have hsum_two : ∀ f : Fin γ.numBlocks → Matrix (Fin n) (Fin n) ℝ, (∑ k, f k) = f i₀ + f i₁ := by
    intro f
    have huniv : (Finset.univ : Finset (Fin γ.numBlocks)) = {i₀, i₁} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Fin.ext_iff, i₀, i₁]; omega
    rw [huniv, Finset.sum_pair hi₀₁.ne]
  have hproj : (γ.pairSelector i₀ i₁)ᵀ * γ.pairSelector i₀ i₁ = 1 := by
    rw [γ.transpose_pairSelector_mul_self i₀ i₁,
      ← hsum_two (fun i ↦ (γ.singleSelector i)ᵀ * γ.singleSelector i)]
    exact γ.sum_transpose_singleSelector_mul_self
  have hlift : γ.liftPairSum X = (γ.pairSelector i₀ i₁)ᵀ * X i₀ i₁ * γ.pairSelector i₀ i₁ := by
    rw [BlockPartition.liftPairSum_def, hsum_two]
    have hf₀ : Finset.univ.filter (i₀ < ·) = {i₁} := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.lt_def, Fin.ext_iff, i₀, i₁]; omega
    have hf₁ : Finset.univ.filter (i₁ < ·) = ∅ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, Fin.lt_def, i₁]; omega
    rw [hf₀, hf₁, Finset.sum_singleton, Finset.sum_empty, add_zero]
  rw [hlift]; calc A
    _ = ((γ.pairSelector i₀ i₁)ᵀ * γ.pairSelector i₀ i₁) * A *
          ((γ.pairSelector i₀ i₁)ᵀ * γ.pairSelector i₀ i₁) := by rw [hproj]; simp
    _ = (γ.pairSelector i₀ i₁)ᵀ * (γ.pairSelector i₀ i₁ * A * (γ.pairSelector i₀ i₁)ᵀ) *
          γ.pairSelector i₀ i₁ := by simp only [Matrix.mul_assoc]

/-- **Two-block collapse**: for `γ = (γ₁, γ₂)`, $\mathcal{FW}^n_{\gamma, 2} = \mathbb{S}^n_+$. -/
@[simp, grind =] theorem isBlockFactorWidthTwo_twoBlock_iff_posSemidef {n γ₁ γ₂ : ℕ}
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (hsum : γ₁ + γ₂ = n) {A : Matrix (Fin n) (Fin n) ℝ} :
    IsBlockFactorWidthTwo (BlockPartition.twoBlock γ₁ γ₂ h₁ h₂ hsum) A ↔ A.PosSemidef :=
  isBlockFactorWidthTwo_iff_posSemidef_of_numBlocks_eq_two
    (BlockPartition.numBlocks_twoBlock γ₁ γ₂ h₁ h₂ hsum)

/-- Dual two-block collapse: for `γ = (γ₁, γ₂)`, $(\mathcal{FW}^n_{\gamma, 2})^* = \mathbb{S}^n_+$.
-/
@[simp, grind =] theorem isBlockFactorWidthTwoDual_twoBlock_iff_posSemidef {n γ₁ γ₂ : ℕ}
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (hsum : γ₁ + γ₂ = n) {X : Matrix (Fin n) (Fin n) ℝ} :
    IsBlockFactorWidthTwoDual (BlockPartition.twoBlock γ₁ γ₂ h₁ h₂ hsum) X ↔ X.PosSemidef := by
  refine ⟨fun ⟨hX, hdual⟩ ↦ hX.posSemidef_iff_forall_trace_mul_nonneg.mpr fun B hB ↦ ?_,
    fun hX ↦ PosSemidef.isBlockFactorWidthTwoDual hX _⟩
  rw [Matrix.trace_mul_comm]
  exact hdual B ((isBlockFactorWidthTwo_twoBlock_iff_posSemidef h₁ h₂ hsum).mpr hB)

/-- **Zheng–Sootla–Papachristodoulou Hierarchy Theorem**: for `1ₙ ≤ α ≤ β ≤ γ = (γ₁, γ₂)`, the
primal and Frobenius dual cones form a nested inner–outer approximation hierarchy around `PSD_n`. -/
theorem zheng_blockFactorWidthTwo_hierarchy {n γ₁ γ₂ : ℕ} {α β : BlockPartition n}
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (hsum : γ₁ + γ₂ = n)
    (hαβ : α ≤ β) (hβγ : β ≤ BlockPartition.twoBlock γ₁ γ₂ h₁ h₂ hsum) :
    let γ := BlockPartition.twoBlock γ₁ γ₂ h₁ h₂ hsum
    {A : Matrix (Fin n) (Fin n) ℝ | IsScaledDiagDominant A} =
        {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwo (BlockPartition.unit n) A} ∧
      {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwo (BlockPartition.unit n) A} ⊆
        {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwo α A} ∧
      {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwo α A} ⊆
        {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwo β A} ∧
      {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwo β A} ⊆
        {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwo γ A} ∧
      {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwo γ A} =
        {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef} ∧
      {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef} =
        {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwoDual γ A} ∧
      {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwoDual γ A} ⊆
        {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwoDual β A} ∧
      {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwoDual β A} ⊆
        {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwoDual α A} ∧
      {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwoDual α A} ⊆
        {A : Matrix (Fin n) (Fin n) ℝ | IsBlockFactorWidthTwoDual (BlockPartition.unit n) A} := by
  intro γ; have hn : 2 ≤ n := by omega
  have hγ2 : 2 ≤ γ.numBlocks := (BlockPartition.numBlocks_twoBlock γ₁ γ₂ h₁ h₂ hsum).symm.le
  have hβ2 : 2 ≤ β.numBlocks := hγ2.trans (BlockPartition.numBlocks_anti_of_le hβγ)
  have hα2 : 2 ≤ α.numBlocks := hβ2.trans (BlockPartition.numBlocks_anti_of_le hαβ)
  refine ⟨?_, fun _ hA ↦ hA.mono α.unit_le hα2, fun _ hA ↦ hA.mono hαβ hβ2,
    fun _ hA ↦ hA.mono hβγ hγ2, ?_, ?_, fun _ hX ↦ hX.anti hβγ hγ2,
    fun _ hX ↦ hX.anti hαβ hβ2, fun _ hX ↦ hX.anti α.unit_le hα2⟩
  · ext A; exact isScaledDiagDominant_iff_isBlockFactorWidthTwo_unit hn
  · ext A; exact isBlockFactorWidthTwo_twoBlock_iff_posSemidef h₁ h₂ hsum
  · ext A; exact (isBlockFactorWidthTwoDual_twoBlock_iff_posSemidef h₁ h₂ hsum).symm
end Hierarchy
end PaperLib.Matrix

namespace PaperLib.ProperCone

open _root_.ProperCone _root_.Matrix
open PaperLib.Matrix
/-- Bundled `ProperCone` form of the **Zheng–Sootla–Papachristodoulou Hierarchy Theorem**. -/
theorem zheng_blockFactorWidthTwoCone_hierarchy {n γ₁ γ₂ : ℕ} {α β : BlockPartition n}
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (hsum : γ₁ + γ₂ = n)
    (hαβ : α ≤ β) (hβγ : β ≤ BlockPartition.twoBlock γ₁ γ₂ h₁ h₂ hsum) :
    let γ := BlockPartition.twoBlock γ₁ γ₂ h₁ h₂ hsum
    sddCone (Fin n) = blockFactorWidthTwoCone (BlockPartition.unit n) ∧
      blockFactorWidthTwoCone (BlockPartition.unit n) ≤ blockFactorWidthTwoCone α ∧
      blockFactorWidthTwoCone α ≤ blockFactorWidthTwoCone β ∧
      blockFactorWidthTwoCone β ≤ blockFactorWidthTwoCone γ ∧
      blockFactorWidthTwoCone γ = psdCone (Fin n) ∧
      psdCone (Fin n) =
        _root_.ProperCone.innerDual
          (blockFactorWidthTwoCone γ : Set (Matrix.SymmFrobenius (Fin n))) ∧
      _root_.ProperCone.innerDual (blockFactorWidthTwoCone γ : Set (Matrix.SymmFrobenius (Fin n))) ≤
        _root_.ProperCone.innerDual
          (blockFactorWidthTwoCone β : Set (Matrix.SymmFrobenius (Fin n))) ∧
      _root_.ProperCone.innerDual (blockFactorWidthTwoCone β : Set (Matrix.SymmFrobenius (Fin n))) ≤
        _root_.ProperCone.innerDual
          (blockFactorWidthTwoCone α : Set (Matrix.SymmFrobenius (Fin n))) ∧
      _root_.ProperCone.innerDual (blockFactorWidthTwoCone α : Set (Matrix.SymmFrobenius (Fin n))) ≤
        _root_.ProperCone.innerDual (sddCone (Fin n) : Set (Matrix.SymmFrobenius (Fin n))) := by
  intro γ; have hn : 2 ≤ n := by omega
  have hγ2 : 2 ≤ γ.numBlocks :=
    (BlockPartition.numBlocks_twoBlock γ₁ γ₂ h₁ h₂ hsum).symm.le
  have hβ2 : 2 ≤ β.numBlocks := hγ2.trans (BlockPartition.numBlocks_anti_of_le hβγ)
  have hα2 : 2 ≤ α.numBlocks := hβ2.trans (BlockPartition.numBlocks_anti_of_le hαβ)
  have hγ_psd : blockFactorWidthTwoCone γ = psdCone (Fin n) := by
    ext X; exact isBlockFactorWidthTwo_twoBlock_iff_posSemidef h₁ h₂ hsum
  have hsdd := sddCone_eq_blockFactorWidthTwoCone_unit hn
  have h1 := blockFactorWidthTwoCone_mono α.unit_le hα2
  have h2 := blockFactorWidthTwoCone_mono hαβ hβ2
  have h3 := blockFactorWidthTwoCone_mono hβγ hγ2
  refine ⟨hsdd, h1, h2, h3, hγ_psd, by rw [hγ_psd, innerDual_psdCone],
    fun _ hy _ hx ↦ hy (h3 hx), fun _ hy _ hx ↦ hy (h2 hx), ?_⟩
  rw [hsdd]; exact fun _ hy _ hx ↦ hy (h1 hx)
end PaperLib.ProperCone

/-! ### 5. Strict four-dimensional separation witnesses -/

namespace PaperLib

open _root_.Matrix _root_.ProperCone
open PaperLib.Matrix PaperLib.ProperCone

@[instance_reducible] private def fourDimPart211 : BlockPartition 4 :=
  BlockPartition.ofFnEq (fun i : Fin 3 ↦ if i = 0 then 2 else 1) (by decide) (by decide)

@[instance_reducible] private def fourDimPart22 : BlockPartition 4 :=
  BlockPartition.twoBlock 2 2 (by decide) (by decide) (by decide)

private def onesThreeZeroFour : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.1 < 3 ∧ j.1 < 3 then 1 else 0

private def onesFour : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 1

private def dualWitnessFour : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(1 : ℝ), 1, -1, -1], ![1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, -1, -1, 1]]

private lemma fourDimPart211_coordEquiv_vals :
    fourDimPart211.coordEquiv ⟨0, ⟨0, by decide⟩⟩ = 0 ∧
      fourDimPart211.coordEquiv ⟨0, ⟨1, by decide⟩⟩ = 1 ∧
      fourDimPart211.coordEquiv ⟨1, ⟨0, by decide⟩⟩ = 2 ∧
      fourDimPart211.coordEquiv ⟨2, ⟨0, by decide⟩⟩ = 3 := by
  have hoff0 : fourDimPart211.offset (0 : Fin 3).castSucc = 0 := fourDimPart211.offset_zero
  have hoff1 : fourDimPart211.offset (1 : Fin 3).castSucc = 2 := by
    have h := fourDimPart211.offset_castSucc_add_blockSize 0
    rw [hoff0, zero_add] at h; exact h.symm
  have hoff2 : fourDimPart211.offset (2 : Fin 3).castSucc = 3 := by
    have h := fourDimPart211.offset_castSucc_add_blockSize 1; rw [hoff1] at h; exact h.symm
  exact ⟨by ext; rw [BlockPartition.val_coordEquiv_apply, hoff0]; rfl,
    by ext; rw [BlockPartition.val_coordEquiv_apply, hoff0]; rfl,
    by ext; rw [BlockPartition.val_coordEquiv_apply, hoff1]; rfl,
    by ext; rw [BlockPartition.val_coordEquiv_apply, hoff2]; rfl⟩

private lemma fourDimPart211_pairIndex_01 : fourDimPart211.pairIndex 0 1 = Fin.castSucc := by
  obtain ⟨h00, h01, h10, -⟩ := fourDimPart211_coordEquiv_vals; funext r; fin_cases r
  · exact (fourDimPart211.pairIndex_castAdd 0 1 ⟨0, by decide⟩).trans h00
  · exact (fourDimPart211.pairIndex_castAdd 0 1 ⟨1, by decide⟩).trans h01
  · exact (fourDimPart211.pairIndex_natAdd 0 1 ⟨0, by decide⟩).trans h10

private lemma fourDimPart211_pairIndex_02 : fourDimPart211.pairIndex 0 2 = ![0, 1, 3] := by
  obtain ⟨h00, h01, -, h20⟩ := fourDimPart211_coordEquiv_vals; funext r; fin_cases r
  · exact (fourDimPart211.pairIndex_castAdd 0 2 ⟨0, by decide⟩).trans h00
  · exact (fourDimPart211.pairIndex_castAdd 0 2 ⟨1, by decide⟩).trans h01
  · exact (fourDimPart211.pairIndex_natAdd 0 2 ⟨0, by decide⟩).trans h20

private lemma fourDimPart211_pairIndex_12 : fourDimPart211.pairIndex 1 2 = ![2, 3] := by
  obtain ⟨-, -, h10, h20⟩ := fourDimPart211_coordEquiv_vals; funext r; fin_cases r
  · exact (fourDimPart211.pairIndex_castAdd 1 2 ⟨0, by decide⟩).trans h10
  · exact (fourDimPart211.pairIndex_natAdd 1 2 ⟨0, by decide⟩).trans h20

private lemma strict_separation_fourDimPart211 :
    BlockPartition.unit 4 < fourDimPart211 ∧ fourDimPart211 < fourDimPart22 ∧
      IsBlockFactorWidthTwo fourDimPart211 onesThreeZeroFour ∧
      ¬ IsScaledDiagDominant onesThreeZeroFour ∧
      IsBlockFactorWidthTwoDual fourDimPart211 dualWitnessFour ∧
      (onesFour * dualWitnessFour).trace = -4 ∧ onesFour.PosSemidef ∧
      ¬ IsBlockFactorWidthTwo fourDimPart211 onesFour ∧
      {A : Matrix (Fin 4) (Fin 4) ℝ | IsScaledDiagDominant A} ⊂
        {A : Matrix (Fin 4) (Fin 4) ℝ | IsBlockFactorWidthTwo fourDimPart211 A} ∧
      {A : Matrix (Fin 4) (Fin 4) ℝ | IsBlockFactorWidthTwo fourDimPart211 A} ⊂
        {A : Matrix (Fin 4) (Fin 4) ℝ | A.PosSemidef} := by
  have hlt1 : BlockPartition.unit 4 < fourDimPart211 :=
    lt_of_le_of_ne fourDimPart211.unit_le fun h ↦ by
      have hn := congrArg BlockPartition.numBlocks h; norm_num [fourDimPart211] at hn
  have hle2 : fourDimPart211 ≤ fourDimPart22 :=
    BlockPartition.le_def.mpr <| BlockPartition.Refines.of_monotone_of_sum_eq
      (![0, 1, 1] : Fin 3 → Fin 2) (by decide) (fun k ↦ by fin_cases k <;> decide)
  have hlt2 : fourDimPart211 < fourDimPart22 :=
    lt_of_le_of_ne hle2 fun h ↦ by
      have hn := congrArg BlockPartition.numBlocks h
      norm_num [fourDimPart211, fourDimPart22] at hn
  have hJ3_fw : IsBlockFactorWidthTwo fourDimPart211 onesThreeZeroFour := by
    let X : BlockPairFamily fourDimPart211 := fun k l ↦
      if k = 0 ∧ l = 1 then Matrix.of (fun _ _ ↦ 1) else 0
    refine ⟨X, fun k l _ ↦ by
      dsimp only [X]; split_ifs
      · rw [show Matrix.of (fun _ _ ↦ (1 : ℝ)) =
            Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (star fun _ ↦ (1 : ℝ)) by
          ext; simp [Matrix.vecMulVec_apply]]
        exact Matrix.posSemidef_vecMulVec_self_star _
      · exact Matrix.PosSemidef.zero, ?_⟩
    have hsum : fourDimPart211.liftPairSum X =
        (fourDimPart211.pairSelector 0 1)ᵀ * X 0 1 * fourDimPart211.pairSelector 0 1 := by
      rw [BlockPartition.liftPairSum_def]
      change (∑ k : Fin 3, ∑ l ∈ Finset.univ.filter (k < ·),
        (fourDimPart211.pairSelector k l)ᵀ * X k l * fourDimPart211.pairSelector k l) = _
      rw [Fin.sum_univ_three]
      have hf0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
      have hf1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
      have hf2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide
      rw [hf0, hf1, hf2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
      simp [X]
    rw [hsum, show X 0 1 = Matrix.of (fun _ _ ↦ (1 : ℝ)) by simp [X]]; ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_one,
      BlockPartition.pairSelector_eq_ite_pairIndex, fourDimPart211_pairIndex_01,
      onesThreeZeroFour]
    change (if p.1 < 3 ∧ q.1 < 3 then (1 : ℝ) else 0) =
      ∑ r : Fin 3, (∑ s : Fin 3, if s.castSucc = p then (1 : ℝ) else 0) *
        (if r.castSucc = q then 1 else 0)
    simp only [Fin.sum_univ_three]; fin_cases p <;> fin_cases q <;> norm_num
  have hJ3_not_sdd : ¬ IsScaledDiagDominant onesThreeZeroFour := fun hsdd ↦ by
    have hsub := hsdd.submatrix_of_injective (Fin.castSucc_injective 3)
    rw [show onesThreeZeroFour.submatrix Fin.castSucc Fin.castSucc =
        Matrix.of (fun _ _ : Fin 3 ↦ (1 : ℝ)) by
      ext a b; simp [onesThreeZeroFour, Fin.val_castSucc, a.isLt, b.isLt]] at hsub
    exact not_isScaledDiagDominant_ones_fin_three hsub
  have hW4_dual : IsBlockFactorWidthTwoDual fourDimPart211 dualWitnessFour := by
    rw [isBlockFactorWidthTwoDual_iff_forall_pairSelector_posSemidef]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, ?_⟩
    change ∀ k l : Fin 3, k < l → _; intro k l hkl
    rw [BlockPartition.pairSelector_mul_mul_transpose]
    fin_cases k <;> fin_cases l <;> try (exfalso; simp at hkl; done)
    · change (dualWitnessFour.submatrix (fourDimPart211.pairIndex 0 1)
          (fourDimPart211.pairIndex 0 1)).PosSemidef
      rw [fourDimPart211_pairIndex_01, show dualWitnessFour.submatrix Fin.castSucc Fin.castSucc =
        Matrix.vecMulVec ![(1 : ℝ), 1, -1] (star ![(1 : ℝ), 1, -1]) by
          ext r s; fin_cases r <;> fin_cases s <;>
            norm_num [dualWitnessFour, Matrix.vecMulVec_apply]]
      exact Matrix.posSemidef_vecMulVec_self_star _
    · change (dualWitnessFour.submatrix (fourDimPart211.pairIndex 0 2)
          (fourDimPart211.pairIndex 0 2)).PosSemidef
      rw [fourDimPart211_pairIndex_02, show dualWitnessFour.submatrix ![0, 1, 3] ![0, 1, 3] =
        Matrix.vecMulVec ![(1 : ℝ), 1, -1] (star ![(1 : ℝ), 1, -1]) by
          ext r s; fin_cases r <;> fin_cases s <;>
            norm_num [dualWitnessFour, Matrix.vecMulVec_apply]]
      exact Matrix.posSemidef_vecMulVec_self_star _
    · change (dualWitnessFour.submatrix (fourDimPart211.pairIndex 1 2)
          (fourDimPart211.pairIndex 1 2)).PosSemidef
      rw [fourDimPart211_pairIndex_12, show dualWitnessFour.submatrix ![2, 3] ![2, 3] =
        Matrix.vecMulVec ![(1 : ℝ), -1] (star ![(1 : ℝ), -1]) by
          ext r s; fin_cases r <;> fin_cases s <;>
            norm_num [dualWitnessFour, Matrix.vecMulVec_apply]]
      exact Matrix.posSemidef_vecMulVec_self_star _
  have htr : (onesFour * dualWitnessFour).trace = -4 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four, onesFour,
      dualWitnessFour, Matrix.of_apply]; norm_num
  have hJ4_psd : onesFour.PosSemidef := by
    rw [show onesFour = Matrix.vecMulVec (fun _ : Fin 4 ↦ (1 : ℝ))
          (star fun _ : Fin 4 ↦ (1 : ℝ)) by ext; simp [onesFour, Matrix.vecMulVec_apply]]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hJ4_not_fw : ¬ IsBlockFactorWidthTwo fourDimPart211 onesFour := fun hfw ↦ by
    have hnn := hW4_dual.2 onesFour hfw; linarith
  exact ⟨hlt1, hlt2, hJ3_fw, hJ3_not_sdd, hW4_dual, htr, hJ4_psd, hJ4_not_fw,
    ⟨fun _ hA ↦ hA.isBlockFactorWidthTwo (by decide), fun hsub ↦ hJ3_not_sdd (hsub hJ3_fw)⟩,
    ⟨fun _ hA ↦ hA.posSemidef, fun hsub ↦ hJ4_not_fw (hsub hJ4_psd)⟩⟩

namespace Matrix
/-- **Strict four-dimensional separation**: there exists an ordered positive block partition `α` of
`4` strictly between `1₄` and `(2, 2)` for which `SDD_4 ⊂ FW^4_{α, 2} ⊂ PSD_4`. -/
theorem exists_strict_separation_blockFactorWidthTwo_fin_four :
    ∃ α : BlockPartition 4,
      BlockPartition.unit 4 < α ∧
        α < BlockPartition.twoBlock 2 2 (by decide) (by decide) (by decide) ∧
        {A : Matrix (Fin 4) (Fin 4) ℝ | IsScaledDiagDominant A} ⊂
          {A : Matrix (Fin 4) (Fin 4) ℝ | IsBlockFactorWidthTwo α A} ∧
        {A : Matrix (Fin 4) (Fin 4) ℝ | IsBlockFactorWidthTwo α A} ⊂
          {A : Matrix (Fin 4) (Fin 4) ℝ | A.PosSemidef} := by
  obtain ⟨hlt1, hlt2, -, -, -, -, -, -, hsub1, hsub2⟩ := strict_separation_fourDimPart211
  exact ⟨fourDimPart211, hlt1, hlt2, hsub1, hsub2⟩
end Matrix

namespace ProperCone
/-- Bundled `ProperCone` strict separation: there exists an ordered positive block partition `α` of
`4` such that `sddCone (Fin 4) < blockFactorWidthTwoCone α < psdCone (Fin 4)`. -/
theorem exists_strict_separation_blockFactorWidthTwoCone_fin_four :
    ∃ α : BlockPartition 4,
      sddCone (Fin 4) < blockFactorWidthTwoCone α ∧
        blockFactorWidthTwoCone α < psdCone (Fin 4) := by
  obtain ⟨-, -, hJ3_fw, hJ3_not_sdd, -, -, hJ4_psd, hJ4_not_fw, -, -⟩ :=
    strict_separation_fourDimPart211
  refine ⟨fourDimPart211,
    lt_of_le_of_ne
      (fun _ hA ↦ (mem_sddCone_iff_isScaledDiagDominant.mp hA).isBlockFactorWidthTwo (by decide))
      fun hEq ↦ ?_,
    lt_of_le_of_ne (blockFactorWidthTwoCone_le_psdCone fourDimPart211) fun hEq ↦ ?_⟩
  · let J3s := Matrix.SymmFrobenius.ofIsSymm onesThreeZeroFour hJ3_fw.isSymm
    have hmem : J3s ∈ blockFactorWidthTwoCone fourDimPart211 := hJ3_fw
    rw [← hEq, mem_sddCone_iff_isScaledDiagDominant] at hmem
    exact hJ3_not_sdd hmem
  · let J4s := Matrix.SymmFrobenius.ofIsSymm onesFour
      (Matrix.isHermitian_iff_isSymm.mp hJ4_psd.isHermitian)
    have hmem : J4s ∈ psdCone (Fin 4) := hJ4_psd
    rw [← hEq] at hmem; exact hJ4_not_fw hmem
end ProperCone

end PaperLib
