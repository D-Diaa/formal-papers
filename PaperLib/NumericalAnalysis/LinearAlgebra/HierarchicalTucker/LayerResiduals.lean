module

public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.NumericalAnalysis.LinearAlgebra.HierarchicalTucker.DimTree
import PaperLib.NumericalAnalysis.LinearAlgebra.HierarchicalTucker.FrobTruncatedSVD

/-!
# Multi-Mode Pythagorean Inequality and HT Layerwise Telescoping Residual Bounds

This module develops batched mode unfoldings (`PaperLib.HierarchicalTucker.batchedModeUnfold`),
the multi-mode Pythagorean projection inequality
(`sq_frobeniusNorm_sub_transpose_modeKronOp_mul_le`,
`twoMode_sq_frobeniusNorm_sub_kronecker_mul_le`), layerwise HT residual lists and contracted
intermediate tensors (`HTBasisTree.layerResiduals`, `HTBasisTree.layerContracted`), telescoping
Frobenius error bounds (`HTBasisTree.sq_frobeniusNorm_sub_basisMat_proj_le`,
`HTBasisTree.sq_frobeniusNorm_sub_kronecker_basisMat_proj_le`), and sharp `2 × 2` witnesses inside
`namespace PaperLib.HierarchicalTucker`.

## Main definitions

* `PaperLib.HierarchicalTucker.batchedModeUnfold`,
  `PaperLib.HierarchicalTucker.flattenLeft`, `PaperLib.HierarchicalTucker.flattenRight`.
* `PaperLib.HierarchicalTucker.HTBasisTree.layerResiduals`,
  `PaperLib.HierarchicalTucker.HTBasisTree.layerContracted`.

## Main results

* `PaperLib.HierarchicalTucker.frobeniusNorm_batchedModeUnfold`,
  `PaperLib.HierarchicalTucker.sq_frobeniusNorm_sub_transpose_modeKronOp_mul_le`.
* `PaperLib.HierarchicalTucker.frobeniusNorm_flattenLeft`,
  `PaperLib.HierarchicalTucker.frobeniusNorm_flattenRight`,
  `PaperLib.HierarchicalTucker.twoMode_sq_frobeniusNorm_sub_kronecker_mul_le`.
* `PaperLib.HierarchicalTucker.HTBasisTree.length_layerResiduals`,
  `PaperLib.HierarchicalTucker.HTBasisTree.sq_frobeniusNorm_sub_transpose_layerMat_succ_mul_le`,
  `PaperLib.HierarchicalTucker.HTBasisTree.sq_frobeniusNorm_sub_transpose_layerMat_mul_le`.
* `PaperLib.HierarchicalTucker.HTBasisTree.layerContracted_zero`,
  `PaperLib.HierarchicalTucker.HTBasisTree.layerContracted_one_node`,
  `PaperLib.HierarchicalTucker.HTBasisTree.sq_frobeniusNorm_sub_basisMat_proj_le`,
  `PaperLib.HierarchicalTucker.HTBasisTree.sq_frobeniusNorm_sub_kronecker_basisMat_proj_le`.

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer, 2012.
  `doi:10.1007/978-3-642-28027-6`
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013. `doi:10.56021/9781421407944`
* L. Grasedyck, *Hierarchical Singular Value Decomposition of Tensors*, SIAM J. Matrix Anal.
  Appl. 31 (2010), 2029–2054. `doi:10.1137/090764189`
* J. Ballani, L. Grasedyck, and M. Kluge, *Black box approximation of tensors in hierarchical
  Tucker format*, Linear Algebra Appl. 438 (2013), 639–657. `doi:10.1016/j.laa.2011.08.010`
-/

public section

namespace PaperLib.HierarchicalTucker

open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius Kronecker

section MultiModePythagoras

/-- Batched mode-`k` unfolding of `C : Matrix ((j : ι) → Θ j) β R`. -/
def batchedModeUnfold {ι : Type*} [DecidableEq ι] {Θ : ι → Type*} {β R : Type*} (k : ι)
    (C : Matrix ((j : ι) → Θ j) β R) :
    Matrix (Θ k) (((j : {j : ι // j ≠ k}) → Θ j) × β) R :=
  Matrix.of fun ik restb ↦ C ((Equiv.piSplitAt k Θ).symm (ik, restb.1)) restb.2

@[simp, grind =] theorem batchedModeUnfold_apply {ι : Type*} [DecidableEq ι] {Θ : ι → Type*}
    {β R : Type*} (k : ι) (C : Matrix ((j : ι) → Θ j) β R) (ik : Θ k)
    (restb : ((j : {j : ι // j ≠ k}) → Θ j) × β) :
    batchedModeUnfold k C ik restb = C ((Equiv.piSplitAt k Θ).symm (ik, restb.1)) restb.2 := by
  rw [batchedModeUnfold]; rfl

/-- `PaperLib.HierarchicalTucker.batchedModeUnfold` preserves the Frobenius norm. -/
theorem frobeniusNorm_batchedModeUnfold {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*}
    [∀ j, Fintype (Θ j)] {β : Type*} [Fintype β] (k : ι)
    (C : Matrix ((j : ι) → Θ j) β ℝ) : ‖batchedModeUnfold k C‖ = ‖C‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      ← (Equiv.piSplitAt k Θ).symm.sum_comp (fun θ ↦ ∑ b : β, C θ b * C θ b),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ik _ ↦ ?_
    exact Fintype.sum_prod_type _

private lemma prefixProjMatrix_succ_apply {d : ℕ} {Θ α : Fin d → Type*}
    [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (α k)]
    (U : (k : Fin d) → Matrix (Θ k) (α k) ℝ) {s : ℕ} (hs : s < d)
    (X : ((k : Fin d) → Θ k) → ℝ) :
    Matrix.multilinearContract (Matrix.prefixProjMatrix U (s + 1)) X =
      Matrix.modeEndo ⟨s, hs⟩ (U ⟨s, hs⟩ * (U ⟨s, hs⟩)ᵀ)
        (Matrix.multilinearContract (Matrix.prefixProjMatrix U s) X) := by
  rw [Matrix.modeEndo_def, Matrix.multilinearContract_multilinearContract]
  congr 1; funext k; by_cases hk : k = ⟨s, hs⟩
  · subst hk; simp
  · rw [Matrix.singleModeEndo_ne _ _ hk, Matrix.one_mul]
    by_cases hlt : k.1 < s
    · rw [Matrix.prefixProjMatrix_of_lt U hlt, Matrix.prefixProjMatrix_of_lt U (by omega)]
    · rw [Matrix.prefixProjMatrix_of_le U (Nat.le_of_not_lt hlt),
        Matrix.prefixProjMatrix_of_le U (by have : k.1 ≠ s := fun h ↦ hk (Fin.ext h); omega)]

private lemma sq_frobeniusNorm_multilinearContract_prefixProjMatrix_le {d : ℕ} {Θ α : Fin d → Type*}
    [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {U : (k : Fin d) → Matrix (Θ k) (α k) ℝ} (hU : ∀ k, (U k).IsOrthonormalCols)
    (s : ℕ) (hs : s ≤ d) (X : ((k : Fin d) → Θ k) → ℝ) :
    Matrix.frobeniusNorm (Matrix.multilinearContract (Matrix.prefixProjMatrix U s) X) ^ 2 ≤
      Matrix.frobeniusNorm X ^ 2 := by
  induction s with
  | zero =>
      rw [show Matrix.prefixProjMatrix U 0 = fun _ ↦ 1 from
        funext fun _ ↦ Matrix.prefixProjMatrix_of_le U (Nat.zero_le _),
        Matrix.multilinearContract_one]
  | succ s ih =>
      rw [prefixProjMatrix_succ_apply U hs X]
      exact (Matrix.sq_frobeniusNorm_modeEndo_le ⟨s, hs⟩ (hU ⟨s, hs⟩) _).trans
        (ih (Nat.le_of_succ_le hs))

private lemma permuteModes_multilinearContract {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {Θ : ι → Type*} [∀ k, Fintype (Θ k)] (e : ι' ≃ ι)
    (M : (k : ι) → Matrix (Θ k) (Θ k) ℝ) (X : ((k : ι) → Θ k) → ℝ) :
    Matrix.permuteModes ℝ e (Matrix.multilinearContract M X) =
      Matrix.multilinearContract (fun k' ↦ M (e k')) (Matrix.permuteModes ℝ e X) := by
  ext θ'; simp only [Matrix.permuteModes_apply, Matrix.multilinearContract_apply]
  rw [← (Equiv.piCongrLeft Θ e).sum_comp]; refine Finset.sum_congr rfl fun η' _ ↦ ?_
  rw [← e.prod_comp]; congr 1; exact Finset.prod_congr rfl fun k' _ ↦ by
    rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]

private lemma permuteModes_modeEndo {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {Θ : ι → Type*} [∀ k, Fintype (Θ k)]
    [∀ k, DecidableEq (Θ k)] (e : ι' ≃ ι) (k' : ι')
    (P : Matrix (Θ (e k')) (Θ (e k')) ℝ) (X : ((k : ι) → Θ k) → ℝ) :
    Matrix.permuteModes ℝ e (Matrix.modeEndo (e k') P X) =
      Matrix.modeEndo k' P (Matrix.permuteModes ℝ e X) := by
  rw [Matrix.modeEndo_def, Matrix.modeEndo_def, permuteModes_multilinearContract]
  congr 1; funext j'; by_cases hj : j' = k'
  · subst hj; simp
  · simp [hj, e.injective.ne hj]

private lemma sq_frobeniusNorm_sub_multilinearContract_proj_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Θ α : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)]
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {U : (k : ι) → Matrix (Θ k) (α k) ℝ} (hU : ∀ k, (U k).IsOrthonormalCols)
    (X : ((k : ι) → Θ k) → ℝ) :
    Matrix.frobeniusNorm (X - Matrix.multilinearContract (fun k ↦ U k * (U k)ᵀ) X) ^ 2 ≤
      ∑ k : ι, Matrix.frobeniusNorm (X - Matrix.modeEndo k (U k * (U k)ᵀ) X) ^ 2 := by
  let e := (Fintype.equivFin ι).symm
  let U' : (k' : Fin (Fintype.card ι)) → Matrix (Θ (e k')) (α (e k')) ℝ := fun k' ↦ U (e k')
  let Xe := Matrix.permuteModes ℝ e X
  have hL : Matrix.frobeniusNorm (X - Matrix.multilinearContract (fun k ↦ U k * (U k)ᵀ) X) =
      Matrix.frobeniusNorm (Xe - Matrix.multilinearContract (fun k' ↦ U' k' * (U' k')ᵀ) Xe) := by
    rw [← Matrix.frobeniusNorm_permuteModes e, map_sub, permuteModes_multilinearContract]
  have hR : ∑ k : ι, Matrix.frobeniusNorm (X - Matrix.modeEndo k (U k * (U k)ᵀ) X) ^ 2 =
      ∑ k' : Fin (Fintype.card ι),
        Matrix.frobeniusNorm (Xe - Matrix.modeEndo k' (U' k' * (U' k')ᵀ) Xe) ^ 2 := by
    rw [← e.sum_comp]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [← Matrix.frobeniusNorm_permuteModes e, map_sub, permuteModes_modeEndo]
  rw [hL, hR, Matrix.sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum (fun k' ↦ hU (e k'))]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcomm : Matrix.modeEndo k (U' k * (U' k)ᵀ)
      (Matrix.multilinearContract (Matrix.prefixProjMatrix U' k.1) Xe) =
      Matrix.multilinearContract (Matrix.prefixProjMatrix U' k.1)
        (Matrix.modeEndo k (U' k * (U' k)ᵀ) Xe) := by
    rw [Matrix.modeEndo_def, Matrix.modeEndo_def, Matrix.multilinearContract_multilinearContract,
      Matrix.multilinearContract_multilinearContract]
    congr 1; funext j; by_cases hj : j = k
    · subst hj; simp
    · rw [Matrix.singleModeEndo_ne _ _ hj, Matrix.one_mul, Matrix.mul_one]
  rw [hcomm, ← Matrix.multilinearContract_sub]
  exact sq_frobeniusNorm_multilinearContract_prefixProjMatrix_le (fun k' ↦ hU (e k')) k.1 k.2.le _

private lemma sq_frobeniusNorm_sub_modeEndo_eq_batchedModeUnfold {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Θ : ι → Type*} [∀ j, Fintype (Θ j)] [∀ j, DecidableEq (Θ j)]
    {β : Type*} [Fintype β] (k : ι) (P : Matrix (Θ k) (Θ k) ℝ)
    (C : Matrix ((j : ι) → Θ j) β ℝ) :
    ‖(1 - P) * batchedModeUnfold k C‖ ^ 2 =
      ∑ b : β, Matrix.frobeniusNorm
        ((fun θ ↦ C θ b) - Matrix.modeEndo k P (fun θ ↦ C θ b)) ^ 2 := by
  have happly : ∀ (ik : Θ k) (rest : (j : {j : ι // j ≠ k}) → Θ j) (b : β),
      (batchedModeUnfold k C - P * batchedModeUnfold k C) ik (rest, b) =
        ((fun θ ↦ C θ b) - Matrix.modeEndo k P (fun θ ↦ C θ b))
          ((Equiv.piSplitAt k Θ).symm (ik, rest)) := by
    intro ik rest b
    rw [Matrix.sub_apply, batchedModeUnfold_apply, Pi.sub_apply, Matrix.modeEndo_apply]
    simp only [Equiv.piSplitAt, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    congr 1; rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1; rw [batchedModeUnfold_apply]; congr 1
    funext j; by_cases hj : j = k
    · subst hj; simp
    · simp [Equiv.piSplitAt, hj]
  rw [Matrix.sub_mul, Matrix.one_mul, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [Fintype.sum_prod_type, happly, ← sq]
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
    ← (Equiv.piSplitAt k Θ).symm.sum_comp (fun θ ↦ _), Fintype.sum_prod_type]
  simp_rw [sq]

/-- **Multi-mode Pythagorean projection inequality**. -/
theorem sq_frobeniusNorm_sub_transpose_modeKronOp_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ α : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] {β : Type*} [Fintype β]
    {U : (k : ι) → Matrix (Θ k) (α k) ℝ} (hU : ∀ k, (U k).IsOrthonormalCols)
    (C : Matrix ((k : ι) → Θ k) β ℝ) :
    ‖C‖ ^ 2 - ‖(Matrix.modeKronOp U)ᵀ * C‖ ^ 2 =
        ‖C - (Matrix.modeKronOp U * (Matrix.modeKronOp U)ᵀ) * C‖ ^ 2 ∧
      ‖C‖ ^ 2 - ‖(Matrix.modeKronOp U)ᵀ * C‖ ^ 2 ≤
        ∑ k : ι, ‖(1 - U k * (U k)ᵀ) * batchedModeUnfold k C‖ ^ 2 := by
  have heq : ‖C‖ ^ 2 - ‖(Matrix.modeKronOp U)ᵀ * C‖ ^ 2 =
      ‖C - (Matrix.modeKronOp U * (Matrix.modeKronOp U)ᵀ) * C‖ ^ 2 := by
    rw [← PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq
        (Matrix.IsOrthonormalCols.modeKronOp hU) C,
      Matrix.sub_mul, Matrix.one_mul]
  refine ⟨heq, heq.trans_le ?_⟩
  have hprod : Matrix.modeKronOp U * (Matrix.modeKronOp U)ᵀ =
      Matrix.modeKronOp (fun k ↦ U k * (U k)ᵀ) := by
    rw [Matrix.modeKronOp_transpose, Matrix.modeKronOp_mul]
  have hC : ‖C - (Matrix.modeKronOp U * (Matrix.modeKronOp U)ᵀ) * C‖ ^ 2 =
      ∑ b : β, Matrix.frobeniusNorm ((fun θ ↦ C θ b) -
        Matrix.multilinearContract (fun k ↦ U k * (U k)ᵀ) (fun θ ↦ C θ b)) ^ 2 := by
    rw [hprod, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    have hmul : (Matrix.modeKronOp (fun k ↦ U k * (U k)ᵀ) * C) θ b =
        Matrix.multilinearContract (fun k ↦ U k * (U k)ᵀ) (fun θ' ↦ C θ' b) θ := by
      rw [← Matrix.modeKronOp_mulVec]; rfl
    rw [Matrix.sub_apply, hmul, Pi.sub_apply, ← sq]
  rw [hC]
  calc ∑ b : β, Matrix.frobeniusNorm ((fun θ ↦ C θ b) -
          Matrix.multilinearContract (fun k ↦ U k * (U k)ᵀ) (fun θ ↦ C θ b)) ^ 2
      ≤ ∑ b : β, ∑ k : ι, Matrix.frobeniusNorm
          ((fun θ ↦ C θ b) - Matrix.modeEndo k (U k * (U k)ᵀ) (fun θ ↦ C θ b)) ^ 2 :=
        Finset.sum_le_sum fun b _ ↦ sq_frobeniusNorm_sub_multilinearContract_proj_le hU _
    _ = ∑ k : ι, ∑ b : β, Matrix.frobeniusNorm
          ((fun θ ↦ C θ b) - Matrix.modeEndo k (U k * (U k)ᵀ) (fun θ ↦ C θ b)) ^ 2 :=
        Finset.sum_comm
    _ = ∑ k : ι, ‖(1 - U k * (U k)ᵀ) * batchedModeUnfold k C‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦
          (sq_frobeniusNorm_sub_modeEndo_eq_batchedModeUnfold k (U k * (U k)ᵀ) C).symm

/-- Left-mode unfolding of a paired-row matrix `C : Matrix (m₁ × m₂) β R` to
`Matrix m₁ (m₂ × β) R`. -/
def flattenLeft {m₁ m₂ β R : Type*} (C : Matrix (m₁ × m₂) β R) : Matrix m₁ (m₂ × β) R :=
  Matrix.of fun i₁ jb ↦ C (i₁, jb.1) jb.2

@[simp, grind =] theorem flattenLeft_apply {m₁ m₂ β R : Type*} (C : Matrix (m₁ × m₂) β R)
    (i₁ : m₁) (jb : m₂ × β) : flattenLeft C i₁ jb = C (i₁, jb.1) jb.2 := by
  rw [flattenLeft]; rfl

/-- Right-mode unfolding of a paired-row matrix `C : Matrix (m₁ × m₂) β R` to
`Matrix m₂ (m₁ × β) R`. -/
def flattenRight {m₁ m₂ β R : Type*} (C : Matrix (m₁ × m₂) β R) : Matrix m₂ (m₁ × β) R :=
  Matrix.of fun i₂ ib ↦ C (ib.1, i₂) ib.2

@[simp, grind =] theorem flattenRight_apply {m₁ m₂ β R : Type*} (C : Matrix (m₁ × m₂) β R)
    (i₂ : m₂) (ib : m₁ × β) : flattenRight C i₂ ib = C (ib.1, i₂) ib.2 := by
  rw [flattenRight]; rfl

/-- `PaperLib.HierarchicalTucker.flattenLeft` preserves the Frobenius norm. -/
theorem frobeniusNorm_flattenLeft {m₁ m₂ β : Type*} [Fintype m₁] [Fintype m₂] [Fintype β]
    (C : Matrix (m₁ × m₂) β ℝ) : ‖flattenLeft C‖ = ‖C‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    exact Fintype.sum_prod_type _

/-- `PaperLib.HierarchicalTucker.flattenRight` preserves the Frobenius norm. -/
theorem frobeniusNorm_flattenRight {m₁ m₂ β : Type*} [Fintype m₁] [Fintype m₂] [Fintype β]
    (C : Matrix (m₁ × m₂) β ℝ) : ‖flattenRight C‖ = ‖C‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Fintype.sum_prod_type]
    symm
    calc ∑ i₁ : m₁, ∑ i₂ : m₂, ∑ b : β, C (i₁, i₂) b * C (i₁, i₂) b
        = ∑ i₂ : m₂, ∑ i₁ : m₁, ∑ b : β, C (i₁, i₂) b * C (i₁, i₂) b := Finset.sum_comm
      _ = ∑ i₂ : m₂, ∑ ib : m₁ × β, C (ib.1, i₂) ib.2 * C (ib.1, i₂) ib.2 :=
          Finset.sum_congr rfl fun i₂ _ ↦
            (Fintype.sum_prod_type fun ib : m₁ × β ↦ C (ib.1, i₂) ib.2 * C (ib.1, i₂) ib.2).symm

private lemma frobenius_norm_submatrix_equiv_pair {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] (e₁ : α' ≃ α) (e₂ : β' ≃ β) (A : Matrix α β ℝ) :
    ‖A.submatrix e₁ e₂‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      ← e₁.sum_comp (fun i ↦ ∑ j : β, A i j * A i j)]
    exact Finset.sum_congr rfl fun i _ ↦ e₂.sum_comp (fun j ↦ A (e₁ i) j * A (e₁ i) j)

universe u₁ u₂ u₃ u₄ u₅ in
/-- **Two-mode Pythagorean projection inequality**: specialized from
`sq_frobeniusNorm_sub_transpose_modeKronOp_mul_le` at `ι = Fin 2` across arbitrary universes. -/
theorem twoMode_sq_frobeniusNorm_sub_kronecker_mul_le {m₁ : Type u₁} {m₂ : Type u₂}
    {r₁ : Type u₃} {r₂ : Type u₄} {β : Type u₅}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂] [Fintype β]
    {U₁ : Matrix m₁ r₁ ℝ} {U₂ : Matrix m₂ r₂ ℝ}
    (hU₁ : U₁.IsOrthonormalCols) (hU₂ : U₂.IsOrthonormalCols) (C : Matrix (m₁ × m₂) β ℝ) :
    ‖C‖ ^ 2 - ‖(U₁ ⊗ₖ U₂)ᵀ * C‖ ^ 2 ≤
      ‖(1 - U₁ * U₁ᵀ) * flattenLeft C‖ ^ 2 + ‖(1 - U₂ * U₂ᵀ) * flattenRight C‖ ^ 2 := by
  let M₁ := ULift.{max u₂ u₃ u₄} m₁; let M₂ := ULift.{max u₁ u₃ u₄} m₂
  let R₁ := ULift.{max u₁ u₂ u₄} r₁; let R₂ := ULift.{max u₁ u₂ u₃} r₂
  let Θ : Fin 2 → Type (max u₁ u₂ u₃ u₄) := fun k ↦ match k with | 0 => M₁ | 1 => M₂
  let α : Fin 2 → Type (max u₁ u₂ u₃ u₄) := fun k ↦ match k with | 0 => R₁ | 1 => R₂
  let _ : ∀ k, Fintype (Θ k) := fun k ↦ match k with
    | 0 => inferInstanceAs (Fintype M₁) | 1 => inferInstanceAs (Fintype M₂)
  let _ : ∀ k, DecidableEq (Θ k) := fun k ↦ match k with
    | 0 => inferInstanceAs (DecidableEq M₁) | 1 => inferInstanceAs (DecidableEq M₂)
  let _ : ∀ k, Fintype (α k) := fun k ↦ match k with
    | 0 => inferInstanceAs (Fintype R₁) | 1 => inferInstanceAs (Fintype R₂)
  let _ : ∀ k, DecidableEq (α k) := fun k ↦ match k with
    | 0 => inferInstanceAs (DecidableEq R₁) | 1 => inferInstanceAs (DecidableEq R₂)
  let eΘ : ((k : Fin 2) → Θ k) ≃ m₁ × m₂ :=
    ⟨fun f ↦ ((f 0).down, (f 1).down),
      fun p k ↦ match k with | 0 => ⟨p.1⟩ | 1 => ⟨p.2⟩,
      fun f ↦ funext fun k ↦ by fin_cases k <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let eα : ((k : Fin 2) → α k) ≃ r₁ × r₂ :=
    ⟨fun f ↦ ((f 0).down, (f 1).down),
      fun p k ↦ match k with | 0 => ⟨p.1⟩ | 1 => ⟨p.2⟩,
      fun f ↦ funext fun k ↦ by fin_cases k <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let U₁' : Matrix (Θ 0) (α 0) ℝ := U₁.submatrix ULift.down ULift.down
  let U₂' : Matrix (Θ 1) (α 1) ℝ := U₂.submatrix ULift.down ULift.down
  let U : (k : Fin 2) → Matrix (Θ k) (α k) ℝ := fun k ↦ match k with | 0 => U₁' | 1 => U₂'
  let C' : Matrix ((k : Fin 2) → Θ k) β ℝ := C.submatrix eΘ id
  have hU₀ : (U 0).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext ⟨a⟩ ⟨b⟩
    have h1 := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU₁) a) b
    simp only [U, U₁', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, ULift.ext_iff] at h1 ⊢
    rw [← h1]
    exact Fintype.sum_equiv (Equiv.ulift (α := m₁)) _ _ fun _ ↦ rfl
  have hU₁' : (U 1).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext ⟨a⟩ ⟨b⟩
    have h1 := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU₂) a) b
    simp only [U, U₂', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, ULift.ext_iff] at h1 ⊢
    rw [← h1]
    exact Fintype.sum_equiv (Equiv.ulift (α := m₂)) _ _ fun _ ↦ rfl
  have hbound := (sq_frobeniusNorm_sub_transpose_modeKronOp_mul_le (U := U)
    (fun k ↦ by fin_cases k <;> [exact hU₀; exact hU₁']) C').2
  have hkron : (Matrix.modeKronOp U)ᵀ * C' =
      ((U₁ ⊗ₖ U₂)ᵀ * C).submatrix eα (Equiv.refl β) := by
    ext f b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Equiv.refl_apply, Matrix.modeKronOp_apply, C']
    rw [← eΘ.sum_comp]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Fin.prod_univ_two]; rfl
  let e₀ : ((j : {j : Fin 2 // j ≠ 0}) → Θ j) ≃ m₂ :=
    ⟨fun rest ↦ (rest ⟨1, by decide⟩).down,
      fun y ⟨⟨j, hlt⟩, hj⟩ ↦ match j, hlt, hj with
        | 0, _, h => absurd rfl h | 1, _, _ => ⟨y⟩ | _ + 2, hlt, _ => absurd hlt (by omega),
      fun rest ↦ funext fun ⟨⟨j, _⟩, hj⟩ ↦ by
        rcases j with _ | _ | k <;> [exact absurd rfl hj; rfl; omega],
      fun _ ↦ rfl⟩
  let e₁ : ((j : {j : Fin 2 // j ≠ 1}) → Θ j) ≃ m₁ :=
    ⟨fun rest ↦ (rest ⟨0, by decide⟩).down,
      fun x ⟨⟨j, hlt⟩, hj⟩ ↦ match j, hlt, hj with
        | 0, _, _ => ⟨x⟩ | 1, _, h => absurd rfl h | _ + 2, hlt, _ => absurd hlt (by omega),
      fun rest ↦ funext fun ⟨⟨j, _⟩, hj⟩ ↦ by
        rcases j with _ | _ | k <;> [rfl; exact absurd rfl hj; omega],
      fun _ ↦ rfl⟩
  have hmat0 : (1 - U 0 * (U 0)ᵀ) * batchedModeUnfold 0 C' =
      ((1 - U₁ * U₁ᵀ) * flattenLeft C).submatrix
        (Equiv.ulift (α := m₁)) (e₀.prodCongr (Equiv.refl β)) := by
    ext ⟨i⟩ ⟨rest, b⟩
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.submatrix_apply,
      Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    simp only [batchedModeUnfold_apply, C', flattenLeft_apply, Equiv.ulift_apply,
      Equiv.prodCongr_apply]
    congr 1; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Fintype.sum_equiv (Equiv.ulift (α := m₁)) _ _ fun ⟨s⟩ ↦ ?_
    simp only [batchedModeUnfold_apply, flattenLeft_apply, Equiv.ulift_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.ulift (α := r₁)) _ _ fun ⟨a⟩ ↦ ?_
    rfl
  have hmat1 : (1 - U 1 * (U 1)ᵀ) * batchedModeUnfold 1 C' =
      ((1 - U₂ * U₂ᵀ) * flattenRight C).submatrix
        (Equiv.ulift (α := m₂)) (e₁.prodCongr (Equiv.refl β)) := by
    ext ⟨j⟩ ⟨rest, b⟩
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.submatrix_apply,
      Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    simp only [batchedModeUnfold_apply, C', flattenRight_apply, Equiv.ulift_apply,
      Equiv.prodCongr_apply]
    congr 1; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Fintype.sum_equiv (Equiv.ulift (α := m₂)) _ _ fun ⟨s⟩ ↦ ?_
    simp only [batchedModeUnfold_apply, flattenRight_apply, Equiv.ulift_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.ulift (α := r₂)) _ _ fun ⟨a⟩ ↦ ?_
    rfl
  rw [Fin.sum_univ_two] at hbound
  have hC' : ‖C'‖ = ‖C‖ := frobenius_norm_submatrix_equiv_pair eΘ (Equiv.refl β) C
  have hkron_norm : ‖(Matrix.modeKronOp U)ᵀ * C'‖ = ‖(U₁ ⊗ₖ U₂)ᵀ * C‖ := by
    rw [hkron]; exact frobenius_norm_submatrix_equiv_pair eα (Equiv.refl β) _
  have hmode0 : ‖(1 - U 0 * (U 0)ᵀ) * batchedModeUnfold 0 C'‖ =
      ‖(1 - U₁ * U₁ᵀ) * flattenLeft C‖ := by
    rw [hmat0]
    exact frobenius_norm_submatrix_equiv_pair Equiv.ulift (e₀.prodCongr (Equiv.refl β)) _
  have hmode1 : ‖(1 - U 1 * (U 1)ᵀ) * batchedModeUnfold 1 C'‖ =
      ‖(1 - U₂ * U₂ᵀ) * flattenRight C‖ := by
    rw [hmat1]
    exact frobenius_norm_submatrix_equiv_pair Equiv.ulift (e₁.prodCongr (Equiv.refl β)) _
  rw [hC', hkron_norm, hmode0, hmode1] at hbound
  exact hbound

end MultiModePythagoras

namespace HTBasisTree

section LayerTelescoping

variable {d : ℕ} {n : Fin d → ℕ}

/-- List of per-node orthogonal projection residuals at layer `k` of `B : HTBasisTree n rt`. -/
noncomputable def layerResiduals : (k : ℕ) → {t : DimTree (Fin d)} → {rt : RankTree t} →
    HTBasisTree n rt → {β : Type*} → [Fintype β] → Matrix (rt.LayerIndex n (k + 1)) β ℝ →
    List ℝ
  | 0, _, _, .leaf mat, _, _, C => [‖(1 - mat * matᵀ) * C‖]
  | _ + 1, _, _, .leaf _, _, _, _ => []
  | 0, _, _, .node _ _ mat, _, _, C => [‖(1 - mat * matᵀ) * C‖]
  | k + 1, _, _, .node left right _, _, _, C =>
      left.layerResiduals k (flattenLeft C) ++ right.layerResiduals k (flattenRight C)

@[simp, grind =] theorem layerResiduals_leaf_zero {a : Fin d} {rk : ℕ}
    (mat : Matrix (Fin (n a)) (Fin rk) ℝ) {β : Type*} [Fintype β]
    (C : Matrix (Fin (n a)) β ℝ) :
    (HTBasisTree.leaf (n := n) mat).layerResiduals 0 C = [‖(1 - mat * matᵀ) * C‖] := by
  rw [layerResiduals]

@[simp, grind =] theorem layerResiduals_leaf_succ {a : Fin d} {rk : ℕ}
    (mat : Matrix (Fin (n a)) (Fin rk) ℝ) (k : ℕ) {β : Type*} [Fintype β]
    (C : Matrix (Fin (n a)) β ℝ) :
    (HTBasisTree.leaf (n := n) mat).layerResiduals (k + 1) C = [] := by
  rw [layerResiduals]

@[simp, grind =] theorem layerResiduals_node_zero {l r : DimTree (Fin d)} {rk : ℕ}
    {rl : RankTree l} {rr : RankTree r} (left : HTBasisTree n rl) (right : HTBasisTree n rr)
    (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ) {β : Type*} [Fintype β]
    (C : Matrix (Fin rl.rootRank × Fin rr.rootRank) β ℝ) :
    (HTBasisTree.node left right mat).layerResiduals 0 C = [‖(1 - mat * matᵀ) * C‖] := by
  rw [layerResiduals]

@[simp, grind =] theorem layerResiduals_node_succ {l r : DimTree (Fin d)} {rk : ℕ}
    {rl : RankTree l} {rr : RankTree r} (left : HTBasisTree n rl) (right : HTBasisTree n rr)
    (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ) (k : ℕ) {β : Type*} [Fintype β]
    (C : Matrix (rl.LayerIndex n (k + 1) × rr.LayerIndex n (k + 1)) β ℝ) :
    (HTBasisTree.node left right mat).layerResiduals (k + 1) C =
      left.layerResiduals k (flattenLeft C) ++ right.layerResiduals k (flattenRight C) := by
  rw [layerResiduals]

/-- The length of `B.layerResiduals k C` equals `t.layerNodeCount k`. -/
theorem length_layerResiduals {t : DimTree (Fin d)} {rt : RankTree t} (B : HTBasisTree n rt)
    (k : ℕ) {β : Type*} [Fintype β] (C : Matrix (rt.LayerIndex n (k + 1)) β ℝ) :
    (B.layerResiduals k C).length = t.layerNodeCount k := by
  induction B generalizing k β with
  | leaf mat => cases k <;> simp
  | node left right mat ihl ihr =>
      cases k with
      | zero => simp
      | succ k => rw [layerResiduals_node_succ, List.length_append, ihl, ihr]; rfl

private lemma sq_frobeniusNorm_sub_transpose_layerMat_mul_aux {t : DimTree (Fin d)}
    {rt : RankTree t} (B : HTBasisTree n rt) (hB : B.IsOrthonormal) (k : ℕ) {β : Type*}
    [Fintype β] (C : Matrix (rt.LayerIndex n (k + 1)) β ℝ) :
    ‖C‖ ^ 2 - ‖(B.layerMat k)ᵀ * C‖ ^ 2 ≤ ((B.layerResiduals k C).map (· ^ 2)).sum := by
  induction B generalizing k β with
  | leaf mat =>
      cases k with
      | zero =>
          rw [layerMat_leaf_zero, layerResiduals_leaf_zero, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          exact (PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq hB C).symm.le
      | succ k =>
          rw [layerMat_leaf_succ, layerResiduals_leaf_succ, Matrix.transpose_one, Matrix.one_mul,
            sub_self, List.map_nil, List.sum_nil]
  | node left right mat ihl ihr =>
      rcases hB with ⟨hl, hr, hmat⟩
      cases k with
      | zero =>
          rw [layerMat_node_zero, layerResiduals_node_zero, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          exact (PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq hmat C).symm.le
      | succ k =>
          rw [layerMat_node_succ, layerResiduals_node_succ, List.map_append, List.sum_append]
          have h2 := twoMode_sq_frobeniusNorm_sub_kronecker_mul_le
            (left.isOrthonormalCols_layerMat hl k) (right.isOrthonormalCols_layerMat hr k) C
          rw [PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq
                (left.isOrthonormalCols_layerMat hl k),
              PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq
                (right.isOrthonormalCols_layerMat hr k)] at h2
          exact h2.trans (add_le_add (ihl hl k _) (ihr hr k _))

/-- Layer-`(k + 1)` drop in squared Frobenius norm for an internal node bounded by squared node
residuals. -/
theorem sq_frobeniusNorm_sub_transpose_layerMat_succ_mul_le {l r : DimTree (Fin d)}
    {rk : ℕ} {rl : RankTree l} {rr : RankTree r} {left : HTBasisTree n rl}
    {right : HTBasisTree n rr} (hleft : left.IsOrthonormal) (hright : right.IsOrthonormal)
    (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ) (k : ℕ) {β : Type*} [Fintype β]
    (C : Matrix ((RankTree.node rk rl rr).LayerIndex n (k + 2)) β ℝ) :
    ‖C‖ ^ 2 - ‖((HTBasisTree.node left right mat).layerMat (k + 1))ᵀ * C‖ ^ 2 ≤
      (((HTBasisTree.node left right mat).layerResiduals (k + 1) C).map (· ^ 2)).sum := by
  rw [layerMat_node_succ, layerResiduals_node_succ, List.map_append, List.sum_append]
  have h2 := twoMode_sq_frobeniusNorm_sub_kronecker_mul_le
    (left.isOrthonormalCols_layerMat hleft k) (right.isOrthonormalCols_layerMat hright k) C
  rw [PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq
        (left.isOrthonormalCols_layerMat hleft k),
      PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq
        (right.isOrthonormalCols_layerMat hright k)] at h2
  exact h2.trans (add_le_add (sq_frobeniusNorm_sub_transpose_layerMat_mul_aux left hleft k _)
    (sq_frobeniusNorm_sub_transpose_layerMat_mul_aux right hright k _))

/-- Layer-`k` drop in squared Frobenius norm for any orthonormal `HTBasisTree` bounded by squared
node residuals. -/
theorem sq_frobeniusNorm_sub_transpose_layerMat_mul_le {t : DimTree (Fin d)}
    {rt : RankTree t} {B : HTBasisTree n rt} (hB : B.IsOrthonormal) (k : ℕ) {β : Type*}
    [Fintype β] (C : Matrix (rt.LayerIndex n (k + 1)) β ℝ) :
    ‖C‖ ^ 2 - ‖(B.layerMat k)ᵀ * C‖ ^ 2 ≤ ((B.layerResiduals k C).map (· ^ 2)).sum :=
  sq_frobeniusNorm_sub_transpose_layerMat_mul_aux B hB k C

/-- Layerwise contracted tensor `B.layerContracted Y k`. -/
def layerContracted {t : DimTree (Fin d)} {rt : RankTree t} (B : HTBasisTree n rt)
    {β : Type*} (Y : Matrix (t.Index n) β ℝ) (k : ℕ) : Matrix (rt.LayerIndex n k) β ℝ :=
  if hk : t.depth < k then Y.submatrix (rt.layerIndexEquivOfDepthLt n hk) id
  else (B.layerMat k)ᵀ * B.layerContracted Y (k + 1)
termination_by t.depth + 1 - k

/-- Evaluating `B.layerContracted Y k` beyond `t.depth`. -/
theorem layerContracted_of_depth_lt {t : DimTree (Fin d)} {rt : RankTree t} (B : HTBasisTree n rt)
    {β : Type*} (Y : Matrix (t.Index n) β ℝ) {k : ℕ} (hk : t.depth < k) :
    B.layerContracted Y k = Y.submatrix (rt.layerIndexEquivOfDepthLt n hk) id := by
  rw [layerContracted, dite_eq_left hk]

/-- Recurrence relation for `B.layerContracted Y k` at `k ≤ t.depth`. -/
theorem layerContracted_of_le_depth {t : DimTree (Fin d)} {rt : RankTree t} (B : HTBasisTree n rt)
    {β : Type*} (Y : Matrix (t.Index n) β ℝ) {k : ℕ} (hk : k ≤ t.depth) :
    B.layerContracted Y k = (B.layerMat k)ᵀ * B.layerContracted Y (k + 1) := by
  rw [layerContracted, dite_eq_right (not_lt.mpr hk)]

private lemma submatrix_equiv_transpose_mul_submatrix_equiv {α α' γ δ : Type*}
    [Fintype α] [Fintype α'] (e : α' ≃ α) (A : Matrix α γ ℝ) (B : Matrix α δ ℝ) :
    (A.submatrix e id)ᵀ * B.submatrix e id = Aᵀ * B := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact e.sum_comp fun a ↦ A a i * B a j

/-- At layer `0`, `B.layerContracted Y 0` equals `B.basisMatᵀ * Y`. -/
theorem layerContracted_zero {t : DimTree (Fin d)} {rt : RankTree t} (B : HTBasisTree n rt)
    {β : Type*} (Y : Matrix (t.Index n) β ℝ) : B.layerContracted Y 0 = B.basisMatᵀ * Y := by
  have hinv : ∀ k ≤ t.depth + 1,
      (B.layerProd k)ᵀ * B.layerContracted Y k = B.layerContracted Y 0 := by
    intro k hk; induction k with
    | zero => rw [layerProd_zero, Matrix.transpose_one, Matrix.one_mul]
    | succ k ih =>
        rw [layerProd_succ, Matrix.transpose_mul, Matrix.mul_assoc,
          ← layerContracted_of_le_depth B Y (Nat.le_of_succ_le_succ hk)]
        exact ih (Nat.le_of_succ_le hk)
  rw [← hinv (t.depth + 1) le_rfl, layerContracted_of_depth_lt B Y (Nat.lt_succ_self t.depth)]
  have hprod : B.layerProd (t.depth + 1) =
      B.basisMat.submatrix (rt.layerIndexEquivOfDepthLt n (Nat.lt_succ_self t.depth)) id := by
    rw [← B.prod_layerMat_eq_basisMat]
    ext i j; simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  rw [hprod, submatrix_equiv_transpose_mul_submatrix_equiv]

/-- At layer `1` of an internal node, `layerContracted Y 1` equals
`(left.basisMat ⊗ₖ right.basisMat)ᵀ * Y`. -/
theorem layerContracted_one_node {l r : DimTree (Fin d)} {rk : ℕ}
    {rl : RankTree l} {rr : RankTree r} (left : HTBasisTree n rl) (right : HTBasisTree n rr)
    (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ)
    {β : Type*} (Y : Matrix ((DimTree.node l r).Index n) β ℝ) :
    (HTBasisTree.node left right mat).layerContracted Y 1 =
      (left.basisMat ⊗ₖ right.basisMat)ᵀ * Y := by
  let B := HTBasisTree.node left right mat
  have hinv : ∀ k ≤ (DimTree.node l r).depth,
      (B.layerTailProd k)ᵀ * B.layerContracted Y (k + 1) = B.layerContracted Y 1 := by
    intro k hk; induction k with
    | zero => rw [layerTailProd_zero, Matrix.transpose_one, Matrix.one_mul]
    | succ k ih =>
        rw [layerTailProd_succ, Matrix.transpose_mul, Matrix.mul_assoc,
          ← layerContracted_of_le_depth B Y hk]
        exact ih (Nat.le_of_succ_le hk)
  rw [← hinv (DimTree.node l r).depth le_rfl,
    layerContracted_of_depth_lt B Y (Nat.lt_succ_self (DimTree.node l r).depth)]
  have htail : B.layerTailProd (DimTree.node l r).depth =
      (left.basisMat ⊗ₖ right.basisMat).submatrix
        ((RankTree.node rk rl rr).layerIndexEquivOfDepthLt n
          (Nat.lt_succ_self (DimTree.node l r).depth)) id := by
    dsimp only [B]; rw [← prod_layerMat_node_tail_eq_kronecker left right mat]
    ext i j; simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  rw [htail, submatrix_equiv_transpose_mul_submatrix_equiv]

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) (a s : ℕ) :
    ∑ k ∈ Finset.Ico a (a + s), (f (k + 1) - f k) = f (a + s) - f a := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega), ih]; ring

/-- **Full-tree layerwise telescoping residual bound**. -/
theorem sq_frobeniusNorm_sub_basisMat_proj_le {t : DimTree (Fin d)}
    {rt : RankTree t} {B : HTBasisTree n rt} (hB : B.IsOrthonormal) {β : Type*} [Fintype β]
    (Y : Matrix (t.Index n) β ℝ) :
    ‖Y - B.basisMat * (B.basisMatᵀ * Y)‖ ^ 2 =
        ∑ k ∈ Finset.range (t.depth + 1),
          (‖B.layerContracted Y (k + 1)‖ ^ 2 - ‖B.layerContracted Y k‖ ^ 2) ∧
      ‖Y - B.basisMat * (B.basisMatᵀ * Y)‖ ^ 2 ≤
        ∑ k ∈ Finset.range (t.depth + 1),
          ((B.layerResiduals k (B.layerContracted Y (k + 1))).map (· ^ 2)).sum := by
  have hproj : ‖Y - B.basisMat * (B.basisMatᵀ * Y)‖ ^ 2 = ‖Y‖ ^ 2 - ‖B.basisMatᵀ * Y‖ ^ 2 := by
    rw [← PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq (isOrthonormalCols_basisMat hB) Y,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have htop : ‖B.layerContracted Y (t.depth + 1)‖ = ‖Y‖ := by
    rw [layerContracted_of_depth_lt B Y (Nat.lt_succ_self t.depth)]
    exact frobenius_norm_submatrix_equiv_pair _ (Equiv.refl _) Y
  have htele : ‖Y‖ ^ 2 - ‖B.basisMatᵀ * Y‖ ^ 2 =
      ∑ k ∈ Finset.range (t.depth + 1),
        (‖B.layerContracted Y (k + 1)‖ ^ 2 - ‖B.layerContracted Y k‖ ^ 2) := by
    rw [← Nat.Ico_zero_eq_range, ← zero_add (t.depth + 1),
      sum_Ico_sub_eq (fun k ↦ ‖B.layerContracted Y k‖ ^ 2) 0 (t.depth + 1),
      zero_add, htop, layerContracted_zero]
  refine ⟨hproj.trans htele, (hproj.trans htele).trans_le (Finset.sum_le_sum fun k hk ↦ ?_)⟩
  rw [layerContracted_of_le_depth B Y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  exact sq_frobeniusNorm_sub_transpose_layerMat_mul_le hB k (B.layerContracted Y (k + 1))

/-- **Child-pair layerwise telescoping residual bound** across positive layers `1 ≤ k ≤ depth`. -/
theorem sq_frobeniusNorm_sub_kronecker_basisMat_proj_le {l r : DimTree (Fin d)}
    {rk : ℕ} {rl : RankTree l} {rr : RankTree r} {Bl : HTBasisTree n rl} {Br : HTBasisTree n rr}
    (hBl : Bl.IsOrthonormal) (hBr : Br.IsOrthonormal)
    (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ)
    {β : Type*} [Fintype β] (Y : Matrix ((DimTree.node l r).Index n) β ℝ) :
    let B := HTBasisTree.node Bl Br mat
    ‖Y - (Bl.basisMat ⊗ₖ Br.basisMat) * ((Bl.basisMat ⊗ₖ Br.basisMat)ᵀ * Y)‖ ^ 2 =
        ∑ k ∈ Finset.Icc 1 (DimTree.node l r).depth,
          (‖B.layerContracted Y (k + 1)‖ ^ 2 - ‖B.layerContracted Y k‖ ^ 2) ∧
      ‖Y - (Bl.basisMat ⊗ₖ Br.basisMat) * ((Bl.basisMat ⊗ₖ Br.basisMat)ᵀ * Y)‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 (DimTree.node l r).depth,
          ((B.layerResiduals k (B.layerContracted Y (k + 1))).map (· ^ 2)).sum := by
  intro B
  have hkron : (Bl.basisMat ⊗ₖ Br.basisMat).IsOrthonormalCols :=
    (isOrthonormalCols_basisMat hBl).kronecker (isOrthonormalCols_basisMat hBr)
  have hproj : ‖Y - (Bl.basisMat ⊗ₖ Br.basisMat) * ((Bl.basisMat ⊗ₖ Br.basisMat)ᵀ * Y)‖ ^ 2 =
      ‖Y‖ ^ 2 - ‖(Bl.basisMat ⊗ₖ Br.basisMat)ᵀ * Y‖ ^ 2 := by
    rw [← PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq hkron Y, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc]
  have htop : ‖B.layerContracted Y ((DimTree.node l r).depth + 1)‖ = ‖Y‖ := by
    rw [layerContracted_of_depth_lt B Y (Nat.lt_succ_self (DimTree.node l r).depth)]
    exact frobenius_norm_submatrix_equiv_pair _ (Equiv.refl _) Y
  have htele : ‖Y‖ ^ 2 - ‖(Bl.basisMat ⊗ₖ Br.basisMat)ᵀ * Y‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 (DimTree.node l r).depth,
        (‖B.layerContracted Y (k + 1)‖ ^ 2 - ‖B.layerContracted Y k‖ ^ 2) := by
    rw [show Finset.Icc 1 (DimTree.node l r).depth =
        Finset.Ico 1 (1 + (DimTree.node l r).depth) from by ext; simp; omega,
      sum_Ico_sub_eq (fun k ↦ ‖B.layerContracted Y k‖ ^ 2) 1 (DimTree.node l r).depth,
      add_comm 1 _, htop, layerContracted_one_node]
  refine ⟨hproj.trans htele, (hproj.trans htele).trans_le (Finset.sum_le_sum fun k hk ↦ ?_)⟩
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_le⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [layerContracted_of_le_depth B Y hk_le]
  exact sq_frobeniusNorm_sub_transpose_layerMat_succ_mul_le hBl hBr mat j _

end LayerTelescoping

end HTBasisTree

section Witnesses

/-- `2 × 2` test tensor achieving equality in the two-mode Pythagorean inequality. -/
private def witnessTwoModeEqMat : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ :=
  Matrix.of fun ij _ ↦ if ij = (1, 1) then 0 else 1

/-- `2 × 2` identity tensor achieving strict inequality in the two-mode Pythagorean inequality. -/
private def witnessTwoModeStrictMat : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ :=
  Matrix.of fun ij _ ↦ if ij.1 = ij.2 then 1 else 0

/-- Equality and strict-inequality sharpness witnesses for
`twoMode_sq_frobeniusNorm_sub_kronecker_mul_le`. -/
private theorem exists_twoMode_sq_frobeniusNorm_witnesses :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    U.IsOrthonormalCols ∧
      (‖witnessTwoModeEqMat‖ ^ 2 - ‖(U ⊗ₖ U)ᵀ * witnessTwoModeEqMat‖ ^ 2 =
          ‖(1 - U * Uᵀ) * flattenLeft witnessTwoModeEqMat‖ ^ 2 +
            ‖(1 - U * Uᵀ) * flattenRight witnessTwoModeEqMat‖ ^ 2 ∧
        ‖witnessTwoModeEqMat‖ ^ 2 - ‖(U ⊗ₖ U)ᵀ * witnessTwoModeEqMat‖ ^ 2 = 2) ∧
      (‖witnessTwoModeStrictMat‖ ^ 2 - ‖(U ⊗ₖ U)ᵀ * witnessTwoModeStrictMat‖ ^ 2 <
          ‖(1 - U * Uᵀ) * flattenLeft witnessTwoModeStrictMat‖ ^ 2 +
            ‖(1 - U * Uᵀ) * flattenRight witnessTwoModeStrictMat‖ ^ 2 ∧
        ‖witnessTwoModeStrictMat‖ ^ 2 - ‖(U ⊗ₖ U)ᵀ * witnessTwoModeStrictMat‖ ^ 2 = 1) := by
  intro U
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply]
  have hsq : ∀ {α₁ α₂ : Type} [Fintype α₁] [Fintype α₂] (M : Matrix α₁ α₂ ℝ),
      ‖M‖ ^ 2 = ∑ i, ∑ j, M i j * M i j := fun M ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hC1 : ‖witnessTwoModeEqMat‖ ^ 2 = 3 := by
    rw [hsq, Fintype.sum_prod_type]
    simp only [witnessTwoModeEqMat, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton,
      Matrix.of_apply, Fin.isValue, ↓reduceIte]
    norm_num
  have hK1 : ‖(U ⊗ₖ U)ᵀ * witnessTwoModeEqMat‖ ^ 2 = 1 := by
    rw [hsq]; simp [U, witnessTwoModeEqMat, Matrix.mul_apply, Fintype.sum_prod_type]
  have hL1 : ‖(1 - U * Uᵀ) * flattenLeft witnessTwoModeEqMat‖ ^ 2 = 1 := by
    rw [hsq]; simp [U, witnessTwoModeEqMat, Matrix.mul_apply, Fintype.sum_prod_type]
  have hR1 : ‖(1 - U * Uᵀ) * flattenRight witnessTwoModeEqMat‖ ^ 2 = 1 := by
    rw [hsq]; simp [U, witnessTwoModeEqMat, Matrix.mul_apply, Fintype.sum_prod_type]
  have hC2 : ‖witnessTwoModeStrictMat‖ ^ 2 = 2 := by
    rw [hsq, Fintype.sum_prod_type]; simp [witnessTwoModeStrictMat]
  have hK2 : ‖(U ⊗ₖ U)ᵀ * witnessTwoModeStrictMat‖ ^ 2 = 1 := by
    rw [hsq]; simp [U, witnessTwoModeStrictMat, Matrix.mul_apply, Fintype.sum_prod_type]
  have hL2 : ‖(1 - U * Uᵀ) * flattenLeft witnessTwoModeStrictMat‖ ^ 2 = 1 := by
    rw [hsq]; simp [U, witnessTwoModeStrictMat, Matrix.mul_apply, Fintype.sum_prod_type]
  have hR2 : ‖(1 - U * Uᵀ) * flattenRight witnessTwoModeStrictMat‖ ^ 2 = 1 := by
    rw [hsq]; simp [U, witnessTwoModeStrictMat, Matrix.mul_apply, Fintype.sum_prod_type]
  exact ⟨hU, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Witnesses

end PaperLib.HierarchicalTucker
