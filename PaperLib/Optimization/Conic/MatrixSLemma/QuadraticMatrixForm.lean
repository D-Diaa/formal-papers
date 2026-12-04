module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Optimization.Conic.YakubovichSLemma
import TauCeti.Analysis.Matrix.PosDef

/-!
# Quadratic Matrix Inequalities, Spectrahedral Solution Sets, and Strict Scalar S-Lemma

For finite index types `k` and `n`, a real symmetric block matrix
`M : Matrix (k ⊕ n) (k ⊕ n) ℝ` defines an inhomogeneous quadratic matrix function on
`Z : Matrix n k ℝ` via
$$\mathrm{qmiEval}(M, Z) = \begin{bmatrix} I_k \\ Z \end{bmatrix}^{\!\top} M
  \begin{bmatrix} I_k \\ Z \end{bmatrix}
  = M_{11} + M_{12} Z + Z^{\top} M_{21} + Z^{\top} M_{22} Z.$$
This module develops the foundational algebra, topology, Schur-complement dualities, subspace
range reductions, and scalar strict S-lemma infrastructure underlying matrix S-lemmas.

## Main definitions

* `PaperLib.Optimization.MatrixSLemma.qmiEval`: inhomogeneous quadratic matrix evaluation
  `(fromRows 1 Z)ᵀ * M * fromRows 1 Z`.
* `PaperLib.Optimization.MatrixSLemma.qmiSet`: non-strict QMI solution set
  `{Z | (qmiEval N Z).PosSemidef}`.
* `PaperLib.Optimization.MatrixSLemma.strictQmiSet`: strict QMI solution set
  `{Z | (qmiEval N Z).PosDef}`.
* `PaperLib.Optimization.MatrixSLemma.IsEntrywiseBounded`: uniform entrywise boundedness of a set
  of real matrices.

## Main results

* `PaperLib.Optimization.MatrixSLemma.isClosed_qmiSet`,
  `PaperLib.Optimization.MatrixSLemma.isOpen_strictQmiSet`,
  `PaperLib.Optimization.MatrixSLemma.convex_qmiSet`,
  `PaperLib.Optimization.MatrixSLemma.isCompact_qmiSet_of_neg_toBlocks₂₂_posDef`: topological and
  convexity properties of QMI solution sets.
* `PaperLib.Optimization.MatrixSLemma.posDef_fromBlocks_iff_of_posDef₁₁`,
  `PaperLib.Optimization.MatrixSLemma.posDef_fromBlocks_iff_of_posDef₂₂`,
  `PaperLib.Optimization.MatrixSLemma.posSemidef_fromBlocks_iff_of_posDef₁₁`,
  `PaperLib.Optimization.MatrixSLemma.posSemidef_fromBlocks_iff_of_posDef₂₂`,
  `PaperLib.Optimization.MatrixSLemma.posSemidef_qmiEval_diag_iff_fromBlocks`,
  `PaperLib.Optimization.MatrixSLemma.posSemidef_qmiEval_diag_iff_dual`: block Schur complements
  and primal-dual diagonal QMI equivalences.
* `PaperLib.Optimization.MatrixSLemma.posSemidef_qmiEval_subspace_of_eq`,
  `PaperLib.Optimization.MatrixSLemma.exists_qmiEval_subspace_iff`: subspace range QMI reduction.
* `PaperLib.Optimization.MatrixSLemma.sLemma_homog_pos_imp_nonneg_iff`: strict-hypothesis
  homogeneous scalar S-lemma under Slater's condition.

## References

* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, doi:10.1137/1.9781611970777.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* I. Pólik and T. Terlaky, *A Survey of the S-Lemma*, SIAM Review **49** (2007), no. 3, 371–418,
  doi:10.1137/s003614450444614x.
* H. J. van Waarde, M. K. Camlibel, J. Eising, and H. L. Trentelman, *Quadratic Matrix
  Inequalities with Applications to Data-Based Control*, SIAM J. Control Optim. **61** (2023),
  no. 4, 2251–2281, doi:10.1137/22m1486807.
-/

public section

open Set Matrix
open scoped Matrix MatrixOrder

namespace PaperLib.Optimization.MatrixSLemma

/-! ### Quadratic Matrix Evaluation -/

section QmiEval

variable {k n : Type*}

/-- Evaluation of the inhomogeneous quadratic matrix form
`(fromRows 1 Z)ᵀ * M * fromRows 1 Z : Matrix k k ℝ` associated with a partitioned matrix
`M : Matrix (k ⊕ n) (k ⊕ n) ℝ` at `Z : Matrix n k ℝ`. -/
def qmiEval [Fintype k] [DecidableEq k] [Fintype n]
    (M : Matrix (k ⊕ n) (k ⊕ n) ℝ) (Z : Matrix n k ℝ) : Matrix k k ℝ :=
  (fromRows (1 : Matrix k k ℝ) Z)ᵀ * M * fromRows (1 : Matrix k k ℝ) Z

/-- Definitional expansion of `PaperLib.Optimization.MatrixSLemma.qmiEval`. -/
theorem qmiEval_def [Fintype k] [DecidableEq k] [Fintype n]
    (M : Matrix (k ⊕ n) (k ⊕ n) ℝ) (Z : Matrix n k ℝ) :
    qmiEval M Z = (fromRows (1 : Matrix k k ℝ) Z)ᵀ * M * fromRows (1 : Matrix k k ℝ) Z := by
  rfl

/-- Evaluating `qmiEval` on the zero block matrix yields `0`. -/
@[simp]
theorem qmiEval_zero_left [Fintype k] [DecidableEq k] [Fintype n] (Z : Matrix n k ℝ) :
    qmiEval (0 : Matrix (k ⊕ n) (k ⊕ n) ℝ) Z = 0 := by
  simp [qmiEval_def]

/-- Linearity of `qmiEval` in the matrix argument under addition. -/
theorem qmiEval_add_left [Fintype k] [DecidableEq k] [Fintype n]
    (M₁ M₂ : Matrix (k ⊕ n) (k ⊕ n) ℝ) (Z : Matrix n k ℝ) :
    qmiEval (M₁ + M₂) Z = qmiEval M₁ Z + qmiEval M₂ Z := by
  simp only [qmiEval_def, Matrix.mul_add, Matrix.add_mul]

/-- Linearity of `qmiEval` in the matrix argument under subtraction. -/
theorem qmiEval_sub_left [Fintype k] [DecidableEq k] [Fintype n]
    (M₁ M₂ : Matrix (k ⊕ n) (k ⊕ n) ℝ) (Z : Matrix n k ℝ) :
    qmiEval (M₁ - M₂) Z = qmiEval M₁ Z - qmiEval M₂ Z := by
  simp only [qmiEval_def, Matrix.mul_sub, Matrix.sub_mul]

/-- Linearity of `qmiEval` in the matrix argument under negation. -/
theorem qmiEval_neg_left [Fintype k] [DecidableEq k] [Fintype n]
    (M : Matrix (k ⊕ n) (k ⊕ n) ℝ) (Z : Matrix n k ℝ) :
    qmiEval (-M) Z = -qmiEval M Z := by
  simp [qmiEval_def]

/-- Linearity of `qmiEval` in the matrix argument under real scalar multiplication. -/
theorem qmiEval_smul_left [Fintype k] [DecidableEq k] [Fintype n]
    (c : ℝ) (M : Matrix (k ⊕ n) (k ⊕ n) ℝ) (Z : Matrix n k ℝ) :
    qmiEval (c • M) Z = c • qmiEval M Z := by
  simp [qmiEval_def]

/-- Explicit expansion of `qmiEval (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) Z` into four block products. -/
theorem qmiEval_fromBlocks [Fintype k] [DecidableEq k] [Fintype n]
    (M₁₁ : Matrix k k ℝ) (M₁₂ : Matrix k n ℝ) (M₂₁ : Matrix n k ℝ) (M₂₂ : Matrix n n ℝ)
    (Z : Matrix n k ℝ) :
    qmiEval (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) Z =
      M₁₁ + M₁₂ * Z + Zᵀ * M₂₁ + Zᵀ * M₂₂ * Z := by
  rw [qmiEval_def, transpose_fromRows, transpose_one, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul]
  abel_nf

/-- Block expansion of `qmiEval M Z` in terms of `toBlocks₁₁`, `toBlocks₁₂`, `toBlocks₂₁`,
and `toBlocks₂₂`. -/
theorem qmiEval_eq_toBlocks [Fintype k] [DecidableEq k] [Fintype n]
    (M : Matrix (k ⊕ n) (k ⊕ n) ℝ) (Z : Matrix n k ℝ) :
    qmiEval M Z =
      M.toBlocks₁₁ + M.toBlocks₁₂ * Z + Zᵀ * M.toBlocks₂₁ + Zᵀ * M.toBlocks₂₂ * Z := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  exact qmiEval_fromBlocks _ _ _ _ Z

/-- Evaluating `qmiEval M` at `Z = 0` recovers the top-left block `M.toBlocks₁₁`. -/
@[simp]
theorem qmiEval_zero_right [Fintype k] [DecidableEq k] [Fintype n]
    (M : Matrix (k ⊕ n) (k ⊕ n) ℝ) :
    qmiEval M 0 = M.toBlocks₁₁ := by
  simp [qmiEval_eq_toBlocks]

/-- Evaluating `qmiEval (1 : Matrix (k ⊕ n) (k ⊕ n) ℝ) Z` yields `1 + Zᵀ * Z`. -/
theorem qmiEval_one_left [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (Z : Matrix n k ℝ) :
    qmiEval (1 : Matrix (k ⊕ n) (k ⊕ n) ℝ) Z = 1 + Zᵀ * Z := by
  rw [← fromBlocks_one, qmiEval_fromBlocks]
  simp

/-- Symmetry of `M` implies symmetry of `qmiEval M Z`. -/
theorem IsSymm.qmiEval [Fintype k] [DecidableEq k] [Fintype n]
    {M : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.IsSymm) (Z : Matrix n k ℝ) :
    (qmiEval M Z).IsSymm := by
  rw [Matrix.IsSymm, qmiEval_def, transpose_mul, transpose_mul, transpose_transpose, hM.eq,
    Matrix.mul_assoc]

private lemma isHermitian_of_isSymm_real {m : Type*} {A : Matrix m m ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact hA.eq

/-- Quadratic-form identity relating `y ⬝ᵥ qmiEval M Z *ᵥ y` to the lifted vector
`fromRows 1 Z *ᵥ y`. -/
theorem dotProduct_qmiEval_mulVec [Fintype k] [DecidableEq k] [Fintype n]
    (M : Matrix (k ⊕ n) (k ⊕ n) ℝ) (Z : Matrix n k ℝ) (y : k → ℝ) :
    y ⬝ᵥ qmiEval M Z *ᵥ y =
      (fromRows (1 : Matrix k k ℝ) Z *ᵥ y) ⬝ᵥ M *ᵥ (fromRows (1 : Matrix k k ℝ) Z *ᵥ y) := by
  rw [qmiEval_def, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ← mulVec_mulVec]

/-- Continuity of `Z ↦ qmiEval M Z`. -/
theorem continuous_qmiEval [Fintype k] [DecidableEq k] [Fintype n]
    (M : Matrix (k ⊕ n) (k ⊕ n) ℝ) :
    Continuous (qmiEval M) := by
  have hrow : Continuous (fun Z : Matrix n k ℝ ↦ fromRows (1 : Matrix k k ℝ) Z) := by
    refine continuous_matrix fun i j ↦ ?_
    cases i with
    | inl i₁ => simpa [fromRows_apply_inl] using continuous_const
    | inr i₂ =>
      change Continuous fun Z : Matrix n k ℝ ↦ Z i₂ j
      exact (continuous_apply j).comp (continuous_apply i₂)
  exact (hrow.matrix_transpose.matrix_mul continuous_const).matrix_mul hrow

/-- Positive semidefiniteness of `M` implies positive semidefiniteness of `qmiEval M Z`. -/
theorem PosSemidef.qmiEval [Fintype k] [DecidableEq k] [Fintype n]
    {M : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.PosSemidef) (Z : Matrix n k ℝ) :
    (qmiEval M Z).PosSemidef := by
  rw [qmiEval_def]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hM.conjTranspose_mul_mul_same (fromRows (1 : Matrix k k ℝ) Z)

/-- Congruence `Bᵀ * M * B` preserves positive definiteness whenever `B.mulVec` is injective. -/
theorem PosDef.transpose_mul_mul [Fintype k] [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosDef) {B : Matrix n k ℝ} (hB : Function.Injective B.mulVec) :
    (Bᵀ * M * B).PosDef := by
  have hM_symm : M.IsSymm := by
    have h := hM.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm_real (by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM_symm.eq,
      Matrix.mul_assoc]), fun y hy ↦ ?_⟩
  have hBy : B *ᵥ y ≠ 0 := fun h0 ↦ hy (hB (by simpa using h0))
  have hid : star y ⬝ᵥ (Bᵀ * M * B) *ᵥ y = (B *ᵥ y) ⬝ᵥ M *ᵥ (B *ᵥ y) := by
    have hstar : star y = y := rfl
    rw [hstar, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      ← mulVec_mulVec]
  rw [hid]
  exact hM.dotProduct_mulVec_pos hBy

/-- Positive definiteness of `M` implies positive definiteness of `qmiEval M Z` since
`fromRows 1 Z` has injective `mulVec`. -/
theorem PosDef.qmiEval [Fintype k] [DecidableEq k] [Fintype n]
    {M : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.PosDef) (Z : Matrix n k ℝ) :
    (qmiEval M Z).PosDef := by
  have hinj : Function.Injective (fromRows (1 : Matrix k k ℝ) Z).mulVec := by
    intro u v huv
    ext j
    have h := congrFun huv (Sum.inl j)
    simpa [fromRows_mulVec, one_mulVec] using h
  exact PosDef.transpose_mul_mul hM hinj

end QmiEval

/-! ### Solution Sets of Quadratic Matrix Inequalities -/

section QmiSet

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n]

/-- The non-strict quadratic matrix inequality solution set
`{Z : Matrix n k ℝ | (qmiEval N Z).PosSemidef}`. -/
def qmiSet (N : Matrix (k ⊕ n) (k ⊕ n) ℝ) : Set (Matrix n k ℝ) :=
  {Z | (qmiEval N Z).PosSemidef}

/-- Definitional expansion of `Matrix.qmiSet`. -/
theorem qmiSet_def (N : Matrix (k ⊕ n) (k ⊕ n) ℝ) :
    qmiSet N = {Z | (qmiEval N Z).PosSemidef} := by
  rfl

/-- Membership characterization for `Matrix.qmiSet`. -/
@[simp]
theorem mem_qmiSet_iff {N : Matrix (k ⊕ n) (k ⊕ n) ℝ} {Z : Matrix n k ℝ} :
    Z ∈ qmiSet N ↔ (qmiEval N Z).PosSemidef := by
  rfl

/-- The strict quadratic matrix inequality solution set
`{Z : Matrix n k ℝ | (qmiEval N Z).PosDef}`. -/
def strictQmiSet (N : Matrix (k ⊕ n) (k ⊕ n) ℝ) : Set (Matrix n k ℝ) :=
  {Z | (qmiEval N Z).PosDef}

/-- Definitional expansion of `Matrix.strictQmiSet`. -/
theorem strictQmiSet_def (N : Matrix (k ⊕ n) (k ⊕ n) ℝ) :
    strictQmiSet N = {Z | (qmiEval N Z).PosDef} := by
  rfl

/-- Membership characterization for `Matrix.strictQmiSet`. -/
@[simp]
theorem mem_strictQmiSet_iff {N : Matrix (k ⊕ n) (k ⊕ n) ℝ} {Z : Matrix n k ℝ} :
    Z ∈ strictQmiSet N ↔ (qmiEval N Z).PosDef := by
  rfl

/-- Every strict QMI solution belongs to the non-strict QMI solution set. -/
theorem strictQmiSet_subset_qmiSet (N : Matrix (k ⊕ n) (k ⊕ n) ℝ) :
    strictQmiSet N ⊆ qmiSet N :=
  fun _ hZ ↦ hZ.posSemidef

/-- Entrywise boundedness predicate for a set of real `m × l` matrices
(`∃ R, ∀ Z ∈ S, ∀ i j, |Z i j| ≤ R`), independent of any choice of scoped matrix norm. -/
def IsEntrywiseBounded {m l : Type*} (S : Set (Matrix m l ℝ)) : Prop :=
  ∃ R : ℝ, ∀ Z ∈ S, ∀ i j, |Z i j| ≤ R

/-- Definitional expansion of `Matrix.IsEntrywiseBounded`. -/
theorem isEntrywiseBounded_def {m l : Type*} (S : Set (Matrix m l ℝ)) :
    IsEntrywiseBounded S ↔ ∃ R : ℝ, ∀ Z ∈ S, ∀ i j, |Z i j| ≤ R := by
  rfl

private lemma continuous_sum_finset {X α : Type*} [TopologicalSpace X]
    (s : Finset α) {g : α → X → ℝ} (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous (fun x ↦ ∑ a ∈ s, g a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    have ha : Continuous (g a) := hg a (Finset.mem_insert_self a t)
    have ht : Continuous (fun x ↦ ∑ b ∈ t, g b x) :=
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert hat]
    exact ha.add ht

/-- Any closed entrywise-bounded set of real matrices is compact. -/
theorem IsEntrywiseBounded.isCompact {m l : Type*}
    {S : Set (Matrix m l ℝ)} (hS_closed : IsClosed S) (hS_bdd : IsEntrywiseBounded S) :
    IsCompact S := by
  obtain ⟨R, hR⟩ := hS_bdd
  let B : Set (m → l → ℝ) := Set.pi univ fun _ ↦ Set.pi univ fun _ ↦ Set.Icc (-|R|) |R|
  have hB_comp : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous (Matrix.of : (m → l → ℝ) → Matrix m l ℝ) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  refine (hB_comp.image hcont).of_isClosed_subset hS_closed fun Z hZ ↦ ?_
  refine ⟨fun i j ↦ Z i j, fun i _ j _ ↦ ?_, rfl⟩
  exact abs_le.mp ((hR Z hZ i j).trans (le_abs_self R))

/-- Every compact set of real matrices is entrywise bounded. -/
theorem isEntrywiseBounded_of_isCompact {m l : Type*} [Finite m] [Finite l]
    {S : Set (Matrix m l ℝ)} (hS : IsCompact S) :
    IsEntrywiseBounded S := by
  cases nonempty_fintype m
  cases nonempty_fintype l
  by_cases hne : S.Nonempty
  · let φ : Matrix m l ℝ → ℝ := fun Z ↦ ∑ i : m, ∑ j : l, |Z i j|
    have hφ_cont : Continuous φ :=
      continuous_sum_finset Finset.univ fun i _ ↦
        continuous_sum_finset Finset.univ fun j _ ↦
          continuous_abs.comp ((continuous_apply j).comp (continuous_apply i))
    obtain ⟨Z₀, _, hmax⟩ := hS.exists_isMaxOn hne hφ_cont.continuousOn
    refine ⟨φ Z₀, fun Z hZ i j ↦ ?_⟩
    have h1 : |Z i j| ≤ ∑ j' : l, |Z i j'| :=
      Finset.single_le_sum (f := fun j' : l ↦ |Z i j'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : l, |Z i j'| ≤ φ Z :=
      Finset.single_le_sum (f := fun i' : m ↦ ∑ j' : l, |Z i' j'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact (h1.trans h2).trans (hmax hZ)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, by simp [hne]⟩

/-- For a symmetric matrix `N`, the solution set `qmiSet N` is closed. -/
theorem isClosed_qmiSet {N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hN : N.IsSymm) :
    IsClosed (qmiSet N) := by
  have heq : qmiSet N = ⋂ y : k → ℝ, {Z : Matrix n k ℝ | 0 ≤ y ⬝ᵥ qmiEval N Z *ᵥ y} := by
    ext Z
    simp only [mem_qmiSet_iff, mem_iInter]
    change (qmiEval N Z).PosSemidef ↔ ∀ y : k → ℝ, 0 ≤ y ⬝ᵥ qmiEval N Z *ᵥ y
    rw [posSemidef_iff_dotProduct_mulVec]
    exact ⟨fun h y ↦ h.2 y,
      fun h ↦ ⟨isHermitian_of_isSymm_real (IsSymm.qmiEval hN Z), fun y ↦ h y⟩⟩
  rw [heq]
  refine isClosed_iInter fun y ↦ isClosed_le continuous_const ?_
  exact continuous_const.dotProduct ((continuous_qmiEval N).matrix_mulVec continuous_const)

/-- For a symmetric matrix `N`, `qmiSet N` is compact if and only if it is entrywise bounded. -/
theorem isCompact_qmiSet_iff_isEntrywiseBounded {N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hN : N.IsSymm) :
    IsCompact (qmiSet N) ↔ IsEntrywiseBounded (qmiSet N) :=
  ⟨fun h ↦ isEntrywiseBounded_of_isCompact h, fun h ↦ h.isCompact (isClosed_qmiSet hN)⟩

/-- For a symmetric matrix `N`, the strict solution set `strictQmiSet N` is open. -/
theorem isOpen_strictQmiSet {N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hN : N.IsSymm) :
    IsOpen (strictQmiSet N) := by
  let f : Matrix n k ℝ → selfAdjoint (Matrix k k ℝ) := fun Z ↦
    ⟨qmiEval N Z, by rw [selfAdjoint.mem_iff, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, (IsSymm.qmiEval hN Z).eq]⟩
  have hf : Continuous f := Continuous.subtype_mk (continuous_qmiEval N) _
  exact hf.isOpen_preimage _ Matrix.isOpen_setOfPred_posDef_selfAdjoint

/-- When `N` is symmetric and `-N.toBlocks₂₂` is positive semidefinite, `qmiSet N` is convex. -/
theorem convex_qmiSet {N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hN : N.IsSymm)
    (hN₂₂ : (-N.toBlocks₂₂).PosSemidef) :
    Convex ℝ (qmiSet N) := by
  intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb hab
  rw [mem_qmiSet_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm_real (IsSymm.qmiEval hN _), fun y ↦ ?_⟩
  have hstar : star y = y := rfl
  rw [hstar, dotProduct_qmiEval_mulVec]
  let v₁ : k ⊕ n → ℝ := fromRows (1 : Matrix k k ℝ) Z₁ *ᵥ y
  let v₂ : k ⊕ n → ℝ := fromRows (1 : Matrix k k ℝ) Z₂ *ᵥ y
  have hv_comb : fromRows (1 : Matrix k k ℝ) (a • Z₁ + b • Z₂) *ᵥ y = a • v₁ + b • v₂ := by
    ext (i | r)
    · simp only [v₁, v₂, fromRows_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
        Sum.elim_inl, smul_eq_mul]
      linarith [congrArg (· * y i) hab]
    · simp [v₁, v₂, fromRows_mulVec, add_mulVec, smul_mulVec]
  have hsymm_dot : v₂ ⬝ᵥ N *ᵥ v₁ = v₁ ⬝ᵥ N *ᵥ v₂ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hN.eq, dotProduct_comm]
  have hquad_id : (a • v₁ + b • v₂) ⬝ᵥ N *ᵥ (a • v₁ + b • v₂) =
      a * (v₁ ⬝ᵥ N *ᵥ v₁) + b * (v₂ ⬝ᵥ N *ᵥ v₂) -
        a * b * ((v₁ - v₂) ⬝ᵥ N *ᵥ (v₁ - v₂)) := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct,
      smul_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hsymm_dot]
    ring
  have hdiff_block : (v₁ - v₂) ⬝ᵥ N *ᵥ (v₁ - v₂) =
      -((Z₁ *ᵥ y - Z₂ *ᵥ y) ⬝ᵥ (-N.toBlocks₂₂) *ᵥ (Z₁ *ᵥ y - Z₂ *ᵥ y)) := by
    have hv_diff : v₁ - v₂ = Sum.elim (0 : k → ℝ) (Z₁ *ᵥ y - Z₂ *ᵥ y) := by
      ext (i | r) <;> simp [v₁, v₂, fromRows_mulVec]
    rw [hv_diff]
    conv_lhs => rw [← fromBlocks_toBlocks N]
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add,
      sumElim_dotProduct_sumElim, zero_dotProduct, neg_mulVec, dotProduct_neg, neg_neg]
  rw [hv_comb, hquad_id, hdiff_block]
  have h1 : 0 ≤ v₁ ⬝ᵥ N *ᵥ v₁ := by
    rw [← dotProduct_qmiEval_mulVec]; exact hZ₁.dotProduct_mulVec_nonneg y
  have h2 : 0 ≤ v₂ ⬝ᵥ N *ᵥ v₂ := by
    rw [← dotProduct_qmiEval_mulVec]; exact hZ₂.dotProduct_mulVec_nonneg y
  have h3 : 0 ≤ (Z₁ *ᵥ y - Z₂ *ᵥ y) ⬝ᵥ (-N.toBlocks₂₂) *ᵥ (Z₁ *ᵥ y - Z₂ *ᵥ y) :=
    hN₂₂.dotProduct_mulVec_nonneg _
  nlinarith [mul_nonneg ha hb]

private lemma exists_pos_coercive_of_posDef {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v := by
  classical
  by_cases hne : Nonempty n
  · let S : Set (EuclideanSpace ℝ n) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have i₀ : n := Classical.arbitrary n
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i₀ 1, by simp [S]⟩
    let e := EuclideanSpace.equiv n ℝ
    let φ : EuclideanSpace ℝ n → ℝ := fun u ↦ (e u) ⬝ᵥ Q *ᵥ (e u)
    have hφ_cont : Continuous φ :=
      e.continuous.dotProduct (continuous_const.matrix_mulVec e.continuous)
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hφ_cont.continuousOn
    have hu₀_ne : e u₀ ≠ 0 := by
      intro h0
      have hn : ‖u₀‖ = 1 := by simpa [S] using hu₀S
      have h0' : u₀ = 0 := e.injective (by simpa using h0)
      simp [h0'] at hn
    refine ⟨φ u₀, hQ.dotProduct_mulVec_pos hu₀_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · let vE : EuclideanSpace ℝ n := e.symm v
      have hv_norm_pos : 0 < ‖vE‖ := norm_pos_iff.mpr (by
        intro h0; exact hv (by simpa [vE] using congrArg e h0))
      have hv_norm_sq : ‖vE‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
        simp [vE, e, dotProduct, sq]
      let u : EuclideanSpace ℝ n := ‖vE‖⁻¹ • vE
      have huS : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hv_norm_pos.ne']
      have hle : φ u₀ ≤ φ u := hu₀_min huS
      have hφu : φ u = (‖vE‖ ^ 2)⁻¹ * (v ⬝ᵥ Q *ᵥ v) := by
        change (‖vE‖⁻¹ • v) ⬝ᵥ Q *ᵥ (‖vE‖⁻¹ • v) = _
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hφu, hv_norm_sq] at hle
      have hvv_pos : 0 < v ⬝ᵥ v := by linarith [hv_norm_sq, sq_pos_of_pos hv_norm_pos]
      exact (le_inv_mul_iff₀' hvv_pos).mp hle
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact ⟨1, zero_lt_one, fun v ↦ by simp [dotProduct]⟩

/-- When `N` is symmetric and `-N.toBlocks₂₂` is positive definite, the QMI solution set
`qmiSet N` is entrywise bounded. -/
theorem isEntrywiseBounded_qmiSet_of_neg_toBlocks₂₂_posDef
    {N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hN : N.IsSymm) (hN₂₂ : (-N.toBlocks₂₂).PosDef) :
    IsEntrywiseBounded (qmiSet N) := by
  obtain ⟨c, hc_pos, hcoer⟩ := exists_pos_coercive_of_posDef hN₂₂
  have h21 : N.toBlocks₂₁ = N.toBlocks₁₂ᵀ := by
    ext i j
    simpa [toBlocks₂₁, toBlocks₁₂] using congrFun (congrFun hN.eq (Sum.inl j)) (Sum.inr i)
  let A : ℝ := ∑ j : k, |N.toBlocks₁₁ j j|
  let B : ℝ := 2 * ∑ j : k, ∑ i : n, |N.toBlocks₁₂ j i|
  let R : ℝ := (B + Real.sqrt (B ^ 2 + 4 * c * A)) / c + 1
  refine ⟨R, fun Z hZ i j₀ ↦ ?_⟩
  let u : n → ℝ := fun r ↦ Z r j₀
  have hu_mulVec : Z *ᵥ Pi.single j₀ 1 = u := by
    ext r
    simp [u, mulVec, dotProduct, Pi.single_apply]
  have hdiag : 0 ≤ (Pi.single j₀ 1) ⬝ᵥ qmiEval N Z *ᵥ (Pi.single j₀ 1) :=
    hZ.dotProduct_mulVec_nonneg (Pi.single j₀ 1)
  have hexp : (Pi.single j₀ 1) ⬝ᵥ qmiEval N Z *ᵥ (Pi.single j₀ 1) =
      N.toBlocks₁₁ j₀ j₀ + 2 * (∑ r : n, N.toBlocks₁₂ j₀ r * u r) -
        u ⬝ᵥ (-N.toBlocks₂₂) *ᵥ u := by
    rw [dotProduct_qmiEval_mulVec]
    have hfr : fromRows (1 : Matrix k k ℝ) Z *ᵥ Pi.single j₀ 1 =
        Sum.elim (Pi.single j₀ (1 : ℝ)) u := by
      rw [fromRows_mulVec, one_mulVec, hu_mulVec]
    rw [hfr]
    conv_lhs => rw [← fromBlocks_toBlocks N]
    rw [h21, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
    have h11 : (Pi.single j₀ (1 : ℝ)) ⬝ᵥ N.toBlocks₁₁ *ᵥ (Pi.single j₀ 1) =
        N.toBlocks₁₁ j₀ j₀ := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have h12 : (Pi.single j₀ (1 : ℝ)) ⬝ᵥ N.toBlocks₁₂ *ᵥ u =
        ∑ r : n, N.toBlocks₁₂ j₀ r * u r := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have h21_eq : u ⬝ᵥ N.toBlocks₁₂ᵀ *ᵥ (Pi.single j₀ (1 : ℝ)) =
        ∑ r : n, N.toBlocks₁₂ j₀ r * u r := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
      exact h12
    have h22 : u ⬝ᵥ N.toBlocks₂₂ *ᵥ u = -(u ⬝ᵥ (-N.toBlocks₂₂) *ᵥ u) := by
      rw [neg_mulVec, dotProduct_neg, neg_neg]
    linarith
  have hcol : c * (u ⬝ᵥ u) ≤ N.toBlocks₁₁ j₀ j₀ + 2 * ∑ r : n, N.toBlocks₁₂ j₀ r * u r := by
    linarith [hcoer u]
  let S_j : ℝ := Real.sqrt (u ⬝ᵥ u)
  have hvv_nonneg : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _
  have hZij_le : |Z i j₀| ≤ S_j := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hmem : u i * u i ≤ ∑ r : n, u r * u r :=
      Finset.single_le_sum (f := fun r : n ↦ u r * u r)
        (fun r _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    simpa [u, sq, dotProduct] using hmem
  have hSj_sq : S_j ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hvv_nonneg
  have hlin_bound : 2 * ∑ r : n, N.toBlocks₁₂ j₀ r * u r ≤ B * S_j := by
    have h1 : ∑ r : n, N.toBlocks₁₂ j₀ r * u r ≤
        (∑ r : n, |N.toBlocks₁₂ j₀ r|) * S_j := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      calc N.toBlocks₁₂ j₀ r * u r ≤ |N.toBlocks₁₂ j₀ r * u r| := le_abs_self _
        _ = |N.toBlocks₁₂ j₀ r| * |u r| := abs_mul _ _
        _ ≤ |N.toBlocks₁₂ j₀ r| * S_j := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← Real.sqrt_sq_eq_abs]
          refine Real.sqrt_le_sqrt ?_
          have hmem : u r * u r ≤ ∑ r' : n, u r' * u r' :=
            Finset.single_le_sum (f := fun r' : n ↦ u r' * u r')
              (fun r' _ ↦ mul_self_nonneg _) (Finset.mem_univ r)
          simpa [sq, dotProduct] using hmem
    have h2 : ∑ r : n, |N.toBlocks₁₂ j₀ r| ≤ ∑ j : k, ∑ r : n, |N.toBlocks₁₂ j r| :=
      Finset.single_le_sum (f := fun j : k ↦ ∑ r : n, |N.toBlocks₁₂ j r|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)
    dsimp [B]
    nlinarith [Real.sqrt_nonneg (u ⬝ᵥ u)]
  have hA_bound : N.toBlocks₁₁ j₀ j₀ ≤ A := by
    calc N.toBlocks₁₁ j₀ j₀ ≤ |N.toBlocks₁₁ j₀ j₀| := le_abs_self _
      _ ≤ A := Finset.single_le_sum (f := fun j : k ↦ |N.toBlocks₁₁ j j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)
  have hquad : c * S_j ^ 2 ≤ A + B * S_j := by nlinarith
  have hSj_le_R : S_j ≤ R := by
    have hcomp : (2 * c * S_j - B) ^ 2 ≤ B ^ 2 + 4 * c * A := by nlinarith
    have hsqrt : 2 * c * S_j - B ≤ Real.sqrt (B ^ 2 + 4 * c * A) := by
      calc 2 * c * S_j - B ≤ |2 * c * S_j - B| := le_abs_self _
        _ = Real.sqrt ((2 * c * S_j - B) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (B ^ 2 + 4 * c * A) := Real.sqrt_le_sqrt hcomp
    have hdiv : S_j ≤ (B + Real.sqrt (B ^ 2 + 4 * c * A)) / c := by
      rw [le_div_iff₀ hc_pos]
      have hSj_nn : 0 ≤ S_j := Real.sqrt_nonneg (u ⬝ᵥ u)
      nlinarith
    dsimp [R]; linarith
  exact hZij_le.trans hSj_le_R

/-- When `N` is symmetric and `-N.toBlocks₂₂` is positive definite, `qmiSet N` is compact. -/
theorem isCompact_qmiSet_of_neg_toBlocks₂₂_posDef
    {N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hN : N.IsSymm) (hN₂₂ : (-N.toBlocks₂₂).PosDef) :
    IsCompact (qmiSet N) :=
  (isEntrywiseBounded_qmiSet_of_neg_toBlocks₂₂_posDef hN hN₂₂).isCompact (isClosed_qmiSet hN)

end QmiSet

/-! ### Positive-Definite and Positive-Semidefinite Block Schur Complements -/

section SchurComplements

variable {m n : Type*}

/-- **Positive-definite block Schur complement (top-left pivot)**: for positive definite
`A : Matrix m m ℝ`, `(fromBlocks A B Bᵀ D).PosDef` holds if and only if `(D - Bᵀ * A⁻¹ * B).PosDef`.
-/
theorem posDef_fromBlocks_iff_of_posDef₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  have h := neg_fromBlocks_posDef_iff_of_posDef₁₁ hA (-B) (-D)
  have h1 : -fromBlocks (-A) (-B) (-B)ᵀ (-D) = fromBlocks A B Bᵀ D := by
    simp [fromBlocks_neg]
  have h2 : -(-D + (-B)ᵀ * A⁻¹ * (-B)) = D - Bᵀ * A⁻¹ * B := by
    simp [sub_eq_add_neg, add_comm]
  rwa [h1, h2] at h

/-- **Positive-definite block Schur complement (bottom-right pivot)**: for positive definite
`D : Matrix n n ℝ`, `(fromBlocks A B Bᵀ D).PosDef` holds if and only if `(A - B * D⁻¹ * Bᵀ).PosDef`.
-/
theorem posDef_fromBlocks_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  have h := neg_fromBlocks_posDef_iff_of_posDef₂₂ (-A) (-B) hD
  have h1 : -fromBlocks (-A) (-B) (-B)ᵀ (-D) = fromBlocks A B Bᵀ D := by
    simp [fromBlocks_neg]
  have h2 : -(-A + (-B) * D⁻¹ * (-B)ᵀ) = A - B * D⁻¹ * Bᵀ := by
    simp [sub_eq_add_neg, add_comm]
  rwa [h1, h2] at h

/-- **Positive-semidefinite block Schur complement (top-left pivot)**: for positive definite
`A : Matrix m m ℝ`, `(fromBlocks A B Bᵀ D).PosSemidef` holds if and only if
`(D - Bᵀ * A⁻¹ * B).PosSemidef`. -/
theorem posSemidef_fromBlocks_iff_of_posDef₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (fromBlocks A B Bᵀ D).PosSemidef ↔ (D - Bᵀ * A⁻¹ * B).PosSemidef := by
  have h := fromBlocks_le_zero_iff_of_posDef₁₁ hA (-B) (-D)
  rw [Matrix.le_iff, zero_sub, Matrix.le_iff, zero_sub] at h
  have h1 : -fromBlocks (-A) (-B) (-B)ᵀ (-D) = fromBlocks A B Bᵀ D := by
    simp [fromBlocks_neg]
  have h2 : -(-D + (-B)ᵀ * A⁻¹ * (-B)) = D - Bᵀ * A⁻¹ * B := by
    simp [sub_eq_add_neg, add_comm]
  rwa [h1, h2] at h

/-- **Positive-semidefinite block Schur complement (bottom-right pivot)**: for positive definite
`D : Matrix n n ℝ`, `(fromBlocks A B Bᵀ D).PosSemidef` holds if and only if
`(A - B * D⁻¹ * Bᵀ).PosSemidef`. -/
theorem posSemidef_fromBlocks_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  have h := fromBlocks_le_zero_iff_of_posDef₂₂ (-A) (-B) hD
  rw [Matrix.le_iff, zero_sub, Matrix.le_iff, zero_sub] at h
  have h1 : -fromBlocks (-A) (-B) (-B)ᵀ (-D) = fromBlocks A B Bᵀ D := by
    simp [fromBlocks_neg]
  have h2 : -(-A + (-B) * D⁻¹ * (-B)ᵀ) = A - B * D⁻¹ * Bᵀ := by
    simp [sub_eq_add_neg, add_comm]
  rwa [h1, h2] at h

private lemma neg_inv_eq_inv_neg [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit (-A)) : -A⁻¹ = (-A)⁻¹ := by
  have hA_unit : IsUnit A := by
    rw [← neg_neg A]
    exact hA.neg
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA_unit
  exact (inv_eq_right_inv (by rw [neg_mul_neg]; exact mul_nonsing_inv A hdet)).symm

/-- **Block-diagonal QMI Schur lift**: when `(-Φ₂₂).PosDef`, the quadratic matrix inequality
`qmiEval (fromBlocks Φ₁₁ 0 0 Φ₂₂) Wᵀ ≥ 0` is equivalent to the block LMI
`(fromBlocks Φ₁₁ W Wᵀ (-Φ₂₂⁻¹)).PosSemidef`. -/
theorem posSemidef_qmiEval_diag_iff_fromBlocks [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (Φ₁₁ : Matrix m m ℝ) {Φ₂₂ : Matrix n n ℝ} (hΦ₂₂ : (-Φ₂₂).PosDef)
    (W : Matrix m n ℝ) :
    (qmiEval (fromBlocks Φ₁₁ 0 0 Φ₂₂) Wᵀ).PosSemidef ↔
      (fromBlocks Φ₁₁ W Wᵀ (-Φ₂₂⁻¹)).PosSemidef := by
  have hneg_inv : -Φ₂₂⁻¹ = (-Φ₂₂)⁻¹ := neg_inv_eq_inv_neg hΦ₂₂.isUnit
  have hinv_eq : (-Φ₂₂⁻¹)⁻¹ = -Φ₂₂ := by
    rw [hneg_inv]
    exact nonsing_inv_nonsing_inv (-Φ₂₂) ((isUnit_iff_isUnit_det (-Φ₂₂)).mp hΦ₂₂.isUnit)
  have hinv_pd : (-Φ₂₂⁻¹).PosDef := by
    rw [hneg_inv]
    exact hΦ₂₂.inv
  rw [posSemidef_fromBlocks_iff_of_posDef₂₂ Φ₁₁ W hinv_pd, hinv_eq, qmiEval_fromBlocks]
  simp [Matrix.mul_neg, sub_neg_eq_add]

/-- **Dual diagonal QMI equivalence**: when `Φ₁₁.PosDef` and `(-Φ₂₂).PosDef`,
`(qmiEval (fromBlocks Φ₁₁ 0 0 Φ₂₂) Wᵀ).PosSemidef` holds if and only if
`(-Φ₂₂⁻¹ - Wᵀ * Φ₁₁⁻¹ * W).PosSemidef`. -/
theorem posSemidef_qmiEval_diag_iff_dual [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {Φ₁₁ : Matrix m m ℝ} (hΦ₁₁ : Φ₁₁.PosDef) {Φ₂₂ : Matrix n n ℝ} (hΦ₂₂ : (-Φ₂₂).PosDef)
    (W : Matrix m n ℝ) :
    (qmiEval (fromBlocks Φ₁₁ 0 0 Φ₂₂) Wᵀ).PosSemidef ↔
      (-Φ₂₂⁻¹ - Wᵀ * Φ₁₁⁻¹ * W).PosSemidef := by
  rw [posSemidef_qmiEval_diag_iff_fromBlocks Φ₁₁ hΦ₂₂ W,
    posSemidef_fromBlocks_iff_of_posDef₁₁ hΦ₁₁ W (-Φ₂₂⁻¹)]

end SchurComplements

/-! ### Subspace Range Reduction for Quadratic Matrix Inequalities -/

section SubspaceRange

variable {n r T : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype T]

/-- Pushforward of a QMI along a linear subspace factor `W = E * W₀`: for any `E : Matrix n r ℝ`,
if `qmiEval (fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂) W₀ᵀ` is positive semidefinite, then
`qmiEval (fromBlocks (E * Φ₁₁ * Eᵀ) (E * Φ₁₂) (Φ₁₂ᵀ * Eᵀ) Φ₂₂) (E * W₀)ᵀ` is positive
semidefinite. -/
theorem posSemidef_qmiEval_subspace_of_eq (E : Matrix n r ℝ) (Φ₁₁ : Matrix r r ℝ)
    (Φ₁₂ : Matrix r T ℝ) (Φ₂₂ : Matrix T T ℝ) (W₀ : Matrix r T ℝ)
    (hW₀ : (qmiEval (fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂) W₀ᵀ).PosSemidef) :
    (qmiEval (fromBlocks (E * Φ₁₁ * Eᵀ) (E * Φ₁₂) (Φ₁₂ᵀ * Eᵀ) Φ₂₂) (E * W₀)ᵀ).PosSemidef := by
  have hid : qmiEval (fromBlocks (E * Φ₁₁ * Eᵀ) (E * Φ₁₂) (Φ₁₂ᵀ * Eᵀ) Φ₂₂) (E * W₀)ᵀ =
      E * qmiEval (fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂) W₀ᵀ * Eᵀ := by
    rw [qmiEval_fromBlocks, qmiEval_fromBlocks]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
  rw [hid]
  simpa [conjTranspose_eq_transpose_of_trivial] using hW₀.mul_mul_conjTranspose_same E

/-- **Subspace QMI equivalence under full column rank**: when `E : Matrix n r ℝ` has injective
`mulVec` and `(-Φ₂₂).PosDef` with `Φ₁₁.IsSymm`, a matrix `W : Matrix n T ℝ` admits a
factorization `W = E * W₀` satisfying `(qmiEval (fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂) W₀ᵀ).PosSemidef`
if and only if `(qmiEval (fromBlocks (E * Φ₁₁ * Eᵀ) (E * Φ₁₂) (Φ₁₂ᵀ * Eᵀ) Φ₂₂) Wᵀ).PosSemidef`.
-/
theorem exists_qmiEval_subspace_iff {E : Matrix n r ℝ} (hE : Function.Injective E.mulVec)
    {Φ₁₁ : Matrix r r ℝ} (hΦ₁₁ : Φ₁₁.IsSymm) (Φ₁₂ : Matrix r T ℝ) {Φ₂₂ : Matrix T T ℝ}
    (hΦ₂₂ : (-Φ₂₂).PosDef) (W : Matrix n T ℝ) :
    (∃ W₀ : Matrix r T ℝ, W = E * W₀ ∧
        (qmiEval (fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂) W₀ᵀ).PosSemidef) ↔
      (qmiEval (fromBlocks (E * Φ₁₁ * Eᵀ) (E * Φ₁₂) (Φ₁₂ᵀ * Eᵀ) Φ₂₂) Wᵀ).PosSemidef := by
  classical
  refine ⟨fun ⟨W₀, hW, hpsd⟩ ↦ hW ▸ posSemidef_qmiEval_subspace_of_eq E Φ₁₁ Φ₁₂ Φ₂₂ W₀ hpsd,
    fun hpsd ↦ ?_⟩
  have hker : ∀ x : n → ℝ, Eᵀ *ᵥ x = 0 → Wᵀ *ᵥ x = 0 := by
    intro x hx
    have h0 : 0 ≤ x ⬝ᵥ (qmiEval (fromBlocks (E * Φ₁₁ * Eᵀ) (E * Φ₁₂) (Φ₁₂ᵀ * Eᵀ) Φ₂₂) Wᵀ) *ᵥ x :=
      hpsd.dotProduct_mulVec_nonneg x
    have hxE : x ᵥ* E = 0 := by rw [← mulVec_transpose]; exact hx
    have h1 : x ⬝ᵥ (E * Φ₁₁ * Eᵀ) *ᵥ x = 0 := by
      rw [dotProduct_mulVec, ← vecMul_vecMul, ← vecMul_vecMul, hxE, zero_vecMul, zero_vecMul,
        zero_dotProduct]
    have h2 : x ⬝ᵥ ((E * Φ₁₂) * Wᵀ) *ᵥ x = 0 := by
      rw [dotProduct_mulVec, ← vecMul_vecMul, ← vecMul_vecMul, hxE, zero_vecMul, zero_vecMul,
        zero_dotProduct]
    have h3 : x ⬝ᵥ (W * (Φ₁₂ᵀ * Eᵀ)) *ᵥ x = 0 := by
      rw [← Matrix.mul_assoc, ← mulVec_mulVec, hx, mulVec_zero, dotProduct_zero]
    have h4 : x ⬝ᵥ (W * Φ₂₂ * Wᵀ) *ᵥ x = -((Wᵀ *ᵥ x) ⬝ᵥ (-Φ₂₂) *ᵥ (Wᵀ *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        ← mulVec_mulVec, neg_mulVec, dotProduct_neg, neg_neg]
    rw [qmiEval_fromBlocks] at h0
    simp only [add_mulVec, dotProduct_add, transpose_transpose] at h0
    rw [h1, h2, h3, h4] at h0
    by_contra hne
    have hpos : 0 < (Wᵀ *ᵥ x) ⬝ᵥ (-Φ₂₂) *ᵥ (Wᵀ *ᵥ x) := hΦ₂₂.dotProduct_mulVec_pos hne
    linarith
  let G : Matrix r r ℝ := Eᵀ * E
  have hG : G.PosDef := by
    simpa [G, Matrix.one_mul] using PosDef.transpose_mul_mul (PosDef.one (n := n) (R := ℝ)) hE
  have hG_det : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  let W₀ : Matrix r T ℝ := G⁻¹ * Eᵀ * W
  have hW_eq : W = E * W₀ := by
    have hcol : ∀ t : T, (W - E * W₀) *ᵥ Pi.single t 1 = 0 := fun t ↦ by
      let v : n → ℝ := (W - E * W₀) *ᵥ Pi.single t 1
      have hEv : Eᵀ *ᵥ v = 0 := by
        dsimp [v, W₀]
        rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc]
        change (Eᵀ * W - G * G⁻¹ * Eᵀ * W) *ᵥ Pi.single t 1 = 0
        rw [mul_nonsing_inv G hG_det, Matrix.one_mul, sub_self, zero_mulVec]
      have hWv : Wᵀ *ᵥ v = 0 := hker v hEv
      have hEW₀v : (E * W₀)ᵀ *ᵥ v = 0 := by
        rw [transpose_mul, ← mulVec_mulVec, hEv, mulVec_zero]
      have hvv : v ⬝ᵥ v = 0 := by
        calc v ⬝ᵥ v = v ⬝ᵥ (W - E * W₀) *ᵥ Pi.single t 1 := rfl
          _ = ((W - E * W₀)ᵀ *ᵥ v) ⬝ᵥ Pi.single t 1 := by
              rw [dotProduct_mulVec, ← mulVec_transpose]
          _ = 0 := by rw [transpose_sub, sub_mulVec, hWv, hEW₀v, sub_self, zero_dotProduct]
      exact dotProduct_self_eq_zero.mp hvv
    ext i t
    have ht : ((W - E * W₀) *ᵥ Pi.single t 1) i = 0 := congrFun (hcol t) i
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at ht
    exact sub_eq_zero.mp ht
  refine ⟨W₀, hW_eq, ?_⟩
  have hΦ_symm : (fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂).IsSymm := by
    have hΦ₂₂_symm : Φ₂₂.IsSymm := by
      have h := hΦ₂₂.isHermitian
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
      exact (Matrix.IsSymm.ext_iff.mpr fun i j ↦ neg_inj.mp (congrFun (congrFun h i) j))
    rw [Matrix.IsSymm, fromBlocks_transpose, hΦ₁₁.eq, hΦ₂₂_symm.eq, transpose_transpose]
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm_real (IsSymm.qmiEval hΦ_symm W₀ᵀ), fun y ↦ ?_⟩
  have hstar : star y = y := rfl
  rw [hstar]
  let x : n → ℝ := E *ᵥ (G⁻¹ *ᵥ y)
  have hEx : Eᵀ *ᵥ x = y := by
    dsimp [x]
    rw [mulVec_mulVec, mulVec_mulVec]
    change (G * G⁻¹) *ᵥ y = y
    rw [mul_nonsing_inv G hG_det, one_mulVec]
  have hid : E * qmiEval (fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂) W₀ᵀ * Eᵀ =
      qmiEval (fromBlocks (E * Φ₁₁ * Eᵀ) (E * Φ₁₂) (Φ₁₂ᵀ * Eᵀ) Φ₂₂) Wᵀ := by
    rw [hW_eq, qmiEval_fromBlocks, qmiEval_fromBlocks]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
  have hx_nonneg : 0 ≤ x ⬝ᵥ (E * qmiEval (fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂) W₀ᵀ * Eᵀ) *ᵥ x := by
    rw [hid]
    exact hpsd.dotProduct_mulVec_nonneg x
  have hx_eq : x ⬝ᵥ (E * qmiEval (fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂) W₀ᵀ * Eᵀ) *ᵥ x =
      y ⬝ᵥ qmiEval (fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂) W₀ᵀ *ᵥ y := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_mulVec, hEx]
  linarith

end SubspaceRange

/-! ### Strict Scalar Homogeneous S-Lemma -/

section StrictScalarSLemma

variable {n : Type*} [Fintype n]

/-- **Strict homogeneous scalar $\mathcal{S}$-lemma**: for symmetric real matrices `M` and `N`
satisfying Slater strict feasibility `∃ x₀, 0 < x₀ ⬝ᵥ N *ᵥ x₀`, the strict-to-nonstrict implication
`∀ x, 0 < x ⬝ᵥ N *ᵥ x → 0 ≤ x ⬝ᵥ M *ᵥ x` holds if and only if there exists `α ≥ 0` such that
`(M - α • N).PosSemidef`. -/
theorem sLemma_homog_pos_imp_nonneg_iff {M N : Matrix n n ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (hSlater : ∃ x₀ : n → ℝ, 0 < x₀ ⬝ᵥ N *ᵥ x₀) :
    (∀ x : n → ℝ, 0 < x ⬝ᵥ N *ᵥ x → 0 ≤ x ⬝ᵥ M *ᵥ x) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  refine ⟨fun himp ↦ ?_, fun ⟨α, hα, hpsd⟩ x hx ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hSlater
    have himp_le : ∀ x : n → ℝ, x ⬝ᵥ (-N) *ᵥ x ≤ 0 → x ⬝ᵥ (-M) *ᵥ x ≤ 0 := by
      intro x hx_neg
      rw [neg_mulVec, dotProduct_neg, neg_nonpos] at hx_neg ⊢
      let bN : ℝ := x ⬝ᵥ N *ᵥ x₀
      let σ : ℝ := if 0 ≤ bN then 1 else -1
      have hσ_sq : σ ^ 2 = 1 := by by_cases h : 0 ≤ bN <;> simp [σ, h]
      have hσ_bN : 0 ≤ σ * bN := by by_cases h : 0 ≤ bN <;> simp [σ, h]; linarith
      by_contra! hM_neg
      let bM : ℝ := σ * (x ⬝ᵥ M *ᵥ x₀)
      let cM : ℝ := x₀ ⬝ᵥ M *ᵥ x₀
      let D : ℝ := 2 * |bM| + |cM| + 1
      let ε : ℝ := min 1 (-(x ⬝ᵥ M *ᵥ x) / (2 * D))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
      have hε_le_one : ε ≤ 1 := min_le_left _ _
      have hε_bound : ε * D ≤ -(x ⬝ᵥ M *ᵥ x) / 2 := by
        have hle : ε ≤ -(x ⬝ᵥ M *ᵥ x) / (2 * D) := min_le_right _ _
        have hD_pos : 0 < D := by positivity
        calc ε * D ≤ (-(x ⬝ᵥ M *ᵥ x) / (2 * D)) * D := mul_le_mul_of_nonneg_right hle hD_pos.le
          _ = -(x ⬝ᵥ M *ᵥ x) / 2 := by field_simp [hD_pos.ne']
      have hquad_symm : ∀ (Q : Matrix n n ℝ), Q.IsSymm → ∀ t : ℝ,
          (x + t • x₀) ⬝ᵥ Q *ᵥ (x + t • x₀) =
            x ⬝ᵥ Q *ᵥ x + 2 * t * (x ⬝ᵥ Q *ᵥ x₀) + t ^ 2 * (x₀ ⬝ᵥ Q *ᵥ x₀) := by
        intro Q hQ t
        have hcomm : x₀ ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ x₀ := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]
        simp only [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
          dotProduct_smul, smul_eq_mul, hcomm]
        ring
      have hN_pos : 0 < (x + (σ * ε) • x₀) ⬝ᵥ N *ᵥ (x + (σ * ε) • x₀) := by
        rw [hquad_symm N hN (σ * ε)]
        have h1 : (σ * ε) ^ 2 = ε ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
        have h2 : 2 * (σ * ε) * (x ⬝ᵥ N *ᵥ x₀) = 2 * ε * (σ * bN) := by dsimp [bN]; ring
        rw [h1, h2]
        nlinarith [sq_pos_of_pos hε_pos]
      have hM_nonneg := himp (x + (σ * ε) • x₀) hN_pos
      rw [hquad_symm M hM (σ * ε)] at hM_nonneg
      have h1 : (σ * ε) ^ 2 = ε ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
      have h2 : 2 * (σ * ε) * (x ⬝ᵥ M *ᵥ x₀) = 2 * ε * bM := by dsimp [bM]; ring
      rw [h1, h2] at hM_nonneg
      have hbM : 2 * ε * bM ≤ 2 * ε * |bM| :=
        mul_le_mul_of_nonneg_left (le_abs_self bM) (by positivity)
      have hcM : ε ^ 2 * cM ≤ ε * |cM| := by
        have hsq_le : ε ^ 2 ≤ ε := by nlinarith
        calc ε ^ 2 * cM ≤ ε ^ 2 * |cM| := mul_le_mul_of_nonneg_left (le_abs_self cM) (sq_nonneg ε)
          _ ≤ ε * |cM| := mul_le_mul_of_nonneg_right hsq_le (abs_nonneg cM)
      linarith [show 2 * ε * bM + ε ^ 2 * cM ≤ ε * D by dsimp [D]; linarith]
    have hSlater_neg : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ (-N) *ᵥ x₀ < 0 :=
      ⟨x₀, by rw [neg_mulVec, dotProduct_neg]; linarith⟩
    obtain ⟨α, hα, hle⟩ := (sLemma_homog_forall_iff hM.neg hN.neg hSlater_neg).mp himp_le
    refine ⟨α, hα, ?_⟩
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm_real (hM.sub (hN.smul α)), fun x ↦ ?_⟩
    have hstar : star x = x := rfl
    rw [hstar, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hx' := hle x
    simp only [neg_mulVec, dotProduct_neg] at hx'
    linarith
  · have h : 0 ≤ x ⬝ᵥ (M - α • N) *ᵥ x := hpsd.dotProduct_mulVec_nonneg x
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
    nlinarith [mul_nonneg hα hx.le]

/-- Concrete `Fin 2` non-vacuity witness for `sLemma_homog_pos_imp_nonneg_iff`. -/
private theorem exists_strictScalarSLemma_witness_fin_two :
    ∃ (M N : Matrix (Fin 2) (Fin 2) ℝ),
      M.IsSymm ∧ N.IsSymm ∧ (∃ x₀ : Fin 2 → ℝ, 0 < x₀ ⬝ᵥ N *ᵥ x₀) ∧
      (∀ x : Fin 2 → ℝ, 0 < x ⬝ᵥ N *ᵥ x → 0 ≤ x ⬝ᵥ M *ᵥ x) ∧
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, -1]
  let N : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  have hM : M.IsSymm := isSymm_diagonal _
  have hN : N.IsSymm := isSymm_diagonal _
  have hSlater : ∃ x₀ : Fin 2 → ℝ, 0 < x₀ ⬝ᵥ N *ᵥ x₀ :=
    ⟨![1, 0], by simp [N, dotProduct, Fin.sum_univ_two, mulVec]⟩
  have hpsd : (M - (1 : ℝ) • N).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm_real (hM.sub (hN.smul 1)), fun x ↦ ?_⟩
    have hstar : star x = x := rfl
    rw [hstar, sub_mulVec, one_smul, dotProduct_sub]
    simp only [M, N, dotProduct, Fin.sum_univ_two, mulVec_diagonal, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0)]
  have himp : ∀ x : Fin 2 → ℝ, 0 < x ⬝ᵥ N *ᵥ x → 0 ≤ x ⬝ᵥ M *ᵥ x :=
    (sLemma_homog_pos_imp_nonneg_iff hM hN hSlater).mpr ⟨1, zero_le_one, hpsd⟩
  exact ⟨M, N, hM, hN, hSlater, himp, 1, zero_le_one, hpsd⟩

end StrictScalarSLemma

end PaperLib.Optimization.MatrixSLemma
