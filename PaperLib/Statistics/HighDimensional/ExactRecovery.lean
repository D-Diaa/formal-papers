module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Optimization.Conic.NonnegativeLeastSquares
public import PaperLib.Optimization.LinearProgramming.ExactRegularization
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Hull

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.RCLike.Basic
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Exact Sparse Recovery, Tropp's ERC, Candès RIP Uniqueness, and Positive Row Span

This module develops deterministic exact-recovery guarantees for $\ell_0$ minimization, Basis
Pursuit ($\ell_1$ minimization, `LinearProgramming.IsBasisPursuitMin`), and Non-Negative Least
Squares (NNLS) over finite index types under standard Lean axioms:

1. **$\ell_0$ pseudonorm and optimization predicates**: `Matrix.vecL0Norm` and `Matrix.IsL0Min`,
   together with scaling, triangle, and sparsity equivalences, integrated with
   `LinearProgramming.IsBasisPursuitMin` from
   `PaperLib.Optimization.LinearProgramming.ExactRegularization`.
2. **Tropp's Exact Recovery Condition (ERC)**: `Matrix.HasExactRecoveryCondition`, strict $\ell_1$
   optimality and uniqueness of Basis Pursuit
   (`Matrix.HasExactRecoveryCondition.isBasisPursuitMin_unique`), and column-diagonal-dominance
   coherence sufficient conditions (`Matrix.HasExactRecoveryCondition.of_colCoherence`,
   `Matrix.HasExactRecoveryCondition.of_mutualCoherence_lt`).
3. **Noiseless Candès RIP uniqueness**: exact $\ell_0$ uniqueness for $\delta_{2s} < 1$
   (`Matrix.IsRestrictedIsometry.isL0Min_unique_of_lt_one`) and simultaneous Basis Pursuit /
   $\ell_0$ uniqueness for $\delta_{2s} < \sqrt{2} - 1$
   (`Matrix.IsRestrictedIsometry.isBasisPursuitMin_unique_of_lt_sqrt_two_sub_one`), with scaled
   counterparts.
4. **Wang–Tang positive row-span condition ($\mathcal{M}^+$) and NNLS uniqueness necessity**:
   `Matrix.HasPositiveRowSpan`, equivalence with trivial nonnegative kernel via Gordan's
   alternative (`Matrix.hasPositiveRowSpan_iff_forall_nonneg_mulVec_eq_zero`), convex-hull column
   separation (`Matrix.hasPositiveRowSpan_iff_not_mem_convexHull_cols`,
   `Matrix.hasPositiveRowSpan_iff_zero_notMem_convexHull_range_col`), and necessity for NNLS
   solution uniqueness (`Matrix.hasPositiveRowSpan_of_existsUnique_nnls`,
   `Matrix.hasPositiveRowSpan_of_subsingleton_nnls`).
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` and `Fin 3` matrices demonstrating
   strict ERC recovery, boundary failure at $\ell_1$-norm equal to `1`, RIP recovery and
   collinearity failure, and underdetermined $\mathcal{M}^+$ vs full-row-rank $\neg \mathcal{M}^+$.

## Main declarations

- `Matrix.vecL0Norm`, `Matrix.IsL0Min`, `Matrix.isSparseVec_iff_vecL0Norm_le`.
- `Matrix.HasExactRecoveryCondition`, `Matrix.HasExactRecoveryCondition.isBasisPursuitMin_unique`,
  `Matrix.HasExactRecoveryCondition.existsUnique_isBasisPursuitMin`,
  `Matrix.HasExactRecoveryCondition.of_sum_inv_colNorm_lt`,
  `Matrix.HasExactRecoveryCondition.of_colCoherence`,
  `Matrix.HasExactRecoveryCondition.of_mutualCoherence_lt`.
- `Matrix.IsRestrictedIsometry.isL0Min_unique_of_lt_one`,
  `Matrix.IsRestrictedIsometry.isBasisPursuitMin_unique_of_lt_sqrt_two_sub_one`,
  `Matrix.IsScaledRestrictedIsometry.isL0Min_unique_of_lt_one`,
  `Matrix.IsScaledRestrictedIsometry.isBasisPursuitMin_unique_of_lt_sqrt_two_sub_one`.
- `Matrix.HasPositiveRowSpan`, `Matrix.hasPositiveRowSpan_iff_forall_nonneg_mulVec_eq_zero`,
  `Matrix.hasPositiveRowSpan_iff_not_mem_convexHull_cols`,
  `Matrix.hasPositiveRowSpan_iff_zero_notMem_convexHull_range_col`,
  `Matrix.hasPositiveRowSpan_of_existsUnique_nnls`,
  `Matrix.hasPositiveRowSpan_of_subsingleton_nnls`,
  `Matrix.hasPositiveRowSpan_of_forall_nnls_unique`,
  `Matrix.existsUnique_nnls_zero_iff_hasPositiveRowSpan`.
-/

public section

open scoped InnerProductSpace

namespace Matrix

open PaperLib.Matrix

/-! ### 1. $\ell_0$ pseudonorm, $\ell_0$ minimization, and Basis Pursuit -/

section L0AndBasisPursuit

variable {m n : Type*} [Fintype n]

/-- Coordinate $\ell_0$ pseudonorm $\|x\|_0 = |\mathrm{supp}(x)|$, counting the nonzero entries of
$x \in \mathbb{R}^n$. -/
noncomputable def vecL0Norm (x : n → ℝ) : ℕ := (sparseSupport x).card

/-- Definitional unfolding of `Matrix.vecL0Norm`. -/
lemma vecL0Norm_def (x : n → ℝ) : vecL0Norm x = (sparseSupport x).card := by rfl

/-- The $\ell_0$ pseudonorm of the zero vector is `0`. -/
@[simp, grind =] lemma vecL0Norm_zero : vecL0Norm (0 : n → ℝ) = 0 := by
  rw [vecL0Norm_def, sparseSupport_zero, Finset.card_empty]

/-- Negation preserves the $\ell_0$ pseudonorm. -/
@[simp, grind =] lemma vecL0Norm_neg (x : n → ℝ) : vecL0Norm (-x) = vecL0Norm x := by
  rw [vecL0Norm_def, sparseSupport_neg, vecL0Norm_def]

/-- Scaling by a nonzero real number preserves the $\ell_0$ pseudonorm. -/
lemma vecL0Norm_smul {c : ℝ} (hc : c ≠ 0) (x : n → ℝ) :
    vecL0Norm (c • x) = vecL0Norm x := by
  rw [vecL0Norm_def, vecL0Norm_def]
  congr 1
  ext j
  simp [mem_sparseSupport_iff, hc]

/-- Scalar multiplication never increases the $\ell_0$ pseudonorm. -/
lemma vecL0Norm_smul_le (c : ℝ) (x : n → ℝ) : vecL0Norm (c • x) ≤ vecL0Norm x := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (vecL0Norm_smul hc x).le

/-- The $\ell_0$ pseudonorm vanishes if and only if the vector is zero. -/
@[simp, grind =] lemma vecL0Norm_eq_zero_iff {x : n → ℝ} : vecL0Norm x = 0 ↔ x = 0 := by
  rw [vecL0Norm_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp_rw [mem_sparseSupport_iff, not_not, funext_iff, Pi.zero_apply]

/-- A vector is $s$-sparse if and only if its $\ell_0$ pseudonorm is at most $s$. -/
lemma isSparseVec_iff_vecL0Norm_le {s : ℕ} {x : n → ℝ} :
    IsSparseVec s x ↔ vecL0Norm x ≤ s :=
  isSparseVec_iff_card_sparseSupport_le

/-- If $x$ vanishes outside $S$, then $\|x\|_0 \le |S|$. -/
lemma vecL0Norm_le_of_support_subset {S : Finset n} {x : n → ℝ} (hx : ∀ j ∉ S, x j = 0) :
    vecL0Norm x ≤ S.card := by
  rw [vecL0Norm_def]
  exact Finset.card_le_card fun j hj ↦ by
    by_contra hjS
    exact (mem_sparseSupport_iff.mp hj) (hx j hjS)

/-- Subadditivity of the $\ell_0$ pseudonorm: $\|x + y\|_0 \le \|x\|_0 + \|y\|_0$. -/
lemma vecL0Norm_add_le (x y : n → ℝ) : vecL0Norm (x + y) ≤ vecL0Norm x + vecL0Norm y := by
  classical
  rw [vecL0Norm_def, vecL0Norm_def, vecL0Norm_def]
  refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
  rw [mem_sparseSupport_iff, Pi.add_apply] at hj
  rw [Finset.mem_union, mem_sparseSupport_iff, mem_sparseSupport_iff]
  by_contra h
  push Not at h
  exact hj (by rw [h.1, h.2, add_zero])

/-- Subadditivity of the $\ell_0$ pseudonorm under subtraction:
$\|x - y\|_0 \le \|x\|_0 + \|y\|_0$. -/
lemma vecL0Norm_sub_le (x y : n → ℝ) : vecL0Norm (x - y) ≤ vecL0Norm x + vecL0Norm y := by
  simpa only [sub_eq_add_neg, vecL0Norm_neg] using vecL0Norm_add_le x (-y)

/-- Optimality predicate for $\ell_0$ minimization: $x$ solves $Ax = b$ and achieves the minimum
support cardinality among all solutions of $Ay = b$. -/
def IsL0Min (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  A *ᵥ x = b ∧ ∀ y : n → ℝ, A *ᵥ y = b → vecL0Norm x ≤ vecL0Norm y

/-- Definitional unfolding of `Matrix.IsL0Min`. -/
lemma isL0Min_def (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    A.IsL0Min b x = (A *ᵥ x = b ∧ ∀ y : n → ℝ, A *ᵥ y = b → vecL0Norm x ≤ vecL0Norm y) := by rfl

/-- Characterization of `Matrix.IsL0Min`. -/
lemma isL0Min_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    A.IsL0Min b x ↔ A *ᵥ x = b ∧ ∀ y : n → ℝ, A *ᵥ y = b → vecL0Norm x ≤ vecL0Norm y := by rfl

/-- Feasibility projection of `Matrix.IsL0Min`. -/
lemma IsL0Min.mulVec_eq {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} (h : A.IsL0Min b x) :
    A *ᵥ x = b := h.1

/-- Optimality projection of `Matrix.IsL0Min`. -/
lemma IsL0Min.vecL0Norm_le {A : Matrix m n ℝ} {b : m → ℝ} {x y : n → ℝ} (h : A.IsL0Min b x)
    (hy : A *ᵥ y = b) : vecL0Norm x ≤ vecL0Norm y := h.2 y hy

end L0AndBasisPursuit

/-! ### 2. Tropp's Exact Recovery Condition (ERC) and coherence criteria -/

section ExactRecoveryCondition

variable {m n : Type*} [Fintype m]

/-- Tropp's Exact Recovery Condition (ERC) for a column subset $S \subseteq n$: the columns
indexed by $S$ are linearly independent and $\|(A_S)^+ a_i\|_1 < 1$ for every $i \notin S$. -/
def HasExactRecoveryCondition (A : Matrix m n ℝ) (S : Finset n) : Prop :=
  LinearIndependent ℝ (fun j : S ↦ A.col j.1) ∧
    ∀ i ∉ S, vecL1Norm ((A.submatrix id (Subtype.val : S → n)).pinv *ᵥ A.col i) < 1

/-- Definitional unfolding of `Matrix.HasExactRecoveryCondition`. -/
lemma hasExactRecoveryCondition_def (A : Matrix m n ℝ) (S : Finset n) :
    A.HasExactRecoveryCondition S =
      (LinearIndependent ℝ (fun j : S ↦ A.col j.1) ∧
        ∀ i ∉ S, vecL1Norm ((A.submatrix id (Subtype.val : S → n)).pinv *ᵥ A.col i) < 1) := by
  rfl

/-- Characterization of `Matrix.HasExactRecoveryCondition`. -/
lemma hasExactRecoveryCondition_iff {A : Matrix m n ℝ} {S : Finset n} :
    A.HasExactRecoveryCondition S ↔
      LinearIndependent ℝ (fun j : S ↦ A.col j.1) ∧
        ∀ i ∉ S, vecL1Norm ((A.submatrix id (Subtype.val : S → n)).pinv *ᵥ A.col i) < 1 := by
  rfl

/-- Linear independence of the columns indexed by $S$ from `Matrix.HasExactRecoveryCondition`. -/
lemma HasExactRecoveryCondition.linearIndependent {A : Matrix m n ℝ} {S : Finset n}
    (h : A.HasExactRecoveryCondition S) : LinearIndependent ℝ (fun j : S ↦ A.col j.1) := h.1

/-- Strict dual-certificate $\ell_1$ bound for off-support columns from
`Matrix.HasExactRecoveryCondition`. -/
lemma HasExactRecoveryCondition.lt_one_of_notMem {A : Matrix m n ℝ} {S : Finset n}
    (h : A.HasExactRecoveryCondition S) {i : n} (hi : i ∉ S) :
    vecL1Norm ((A.submatrix id (Subtype.val : S → n)).pinv *ᵥ A.col i) < 1 := h.2 i hi

/-- The empty subset always satisfies `Matrix.HasExactRecoveryCondition`. -/
theorem hasExactRecoveryCondition_empty (A : Matrix m n ℝ) :
    A.HasExactRecoveryCondition (∅ : Finset n) := by
  refine ⟨linearIndependent_empty_type, fun i _ ↦ ?_⟩
  have hempty : (Finset.univ : Finset (∅ : Finset n)) = ∅ := Finset.univ_eq_empty
  rw [vecL1Norm_def, hempty, Finset.sum_empty]
  exact zero_lt_one

omit [Fintype m] in
private lemma mulVec_eq_submatrix_add_compl [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (S : Finset n) (v : n → ℝ) :
    A *ᵥ v = (A.submatrix id (Subtype.val : S → n)) *ᵥ (fun j : S ↦ v j.1) +
      ∑ i ∈ Sᶜ, v i • A.col i := by
  ext r
  simp only [Pi.add_apply, mulVec, dotProduct, submatrix_apply, id_eq, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, col_apply]
  rw [← Finset.sum_add_sum_compl S (fun j ↦ A r j * v j),
    ← Finset.sum_coe_sort S (fun j ↦ A r j * v j)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma mulVec_sum_smul {p q : Type*} [Fintype p] (B : Matrix q p ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → ℝ) (g : ι → p → ℝ) :
    B *ᵥ (∑ i ∈ s, f i • g i) = ∑ i ∈ s, f i • (B *ᵥ g i) := by
  change B.mulVecLin (∑ i ∈ s, f i • g i) = ∑ i ∈ s, f i • B.mulVecLin (g i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul B.mulVecLin (f i) (g i)

private lemma vecL1Norm_sum_le {q : Type*} [Fintype q] {ι : Type*} (s : Finset ι)
    (f : ι → q → ℝ) : vecL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (vecL1Norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Strict Basis Pursuit separation under Tropp's ERC**: if `A` satisfies ERC on `S`, `x` is
supported on `S` with `A *ᵥ x = b`, and `y ≠ x` also satisfies `A *ᵥ y = b`, then
`vecL1Norm x < vecL1Norm y`. -/
theorem HasExactRecoveryCondition.vecL1Norm_lt [Fintype n] {A : Matrix m n ℝ} {S : Finset n}
    (hERC : A.HasExactRecoveryCondition S) {b : m → ℝ} {x y : n → ℝ}
    (hx : A *ᵥ x = b) (hxS : ∀ j ∉ S, x j = 0) (hy : A *ᵥ y = b) (hne : y ≠ x) :
    vecL1Norm x < vecL1Norm y := by
  classical
  let A_S : Matrix m S ℝ := A.submatrix id (Subtype.val : S → n)
  have hinj : Function.Injective A_S.mulVec :=
    (linearIndependent_transpose_iff_mulVec_injective A_S).mp hERC.linearIndependent
  have hpinv : A_S.pinv * A_S = 1 := pinv_mul_self_eq_one_of_mulVec_injective hinj
  have hdiff0 : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, hx, hy, sub_self]
  have hsplit := mulVec_eq_submatrix_add_compl A S (x - y)
  simp only [Pi.sub_apply] at hsplit
  have hcompl : ∑ i ∈ Sᶜ, (x i - y i) • A.col i = -∑ i ∈ Sᶜ, y i • A.col i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hxS i (Finset.mem_compl.mp hi), zero_sub, neg_smul]
  have hAS_eq : A_S *ᵥ (fun j : S ↦ x j.1 - y j.1) = ∑ i ∈ Sᶜ, y i • A.col i := by
    rw [hdiff0, hcompl] at hsplit
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hsplit.symm)
  have hcoord : (fun j : S ↦ x j.1 - y j.1) = ∑ i ∈ Sᶜ, y i • (A_S.pinv *ᵥ A.col i) := by
    have hmul := congrArg (A_S.pinv *ᵥ ·) hAS_eq
    rwa [mulVec_mulVec, hpinv, one_mulVec, mulVec_sum_smul] at hmul
  have hl1_diff : vecL1NormOn S (x - y) ≤
      ∑ i ∈ Sᶜ, |y i| * vecL1Norm (A_S.pinv *ᵥ A.col i) := by
    have hOn : vecL1NormOn S (x - y) = vecL1Norm (fun j : S ↦ x j.1 - y j.1) := by
      rw [vecL1NormOn_def, vecL1Norm_def, ← Finset.sum_coe_sort S (fun j ↦ |(x - y) j|)]
      rfl
    rw [hOn, hcoord]
    refine (vecL1Norm_sum_le Sᶜ fun i ↦ y i • (A_S.pinv *ᵥ A.col i)).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ (vecL1Norm_smul (y i) _).le
  have hcompl_ne : ∃ i₀ ∈ Sᶜ, y i₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hsum0 : ∑ i ∈ Sᶜ, y i • A.col i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_smul]
    rw [hsum0] at hAS_eq
    have hsub0 : (fun j : S ↦ x j.1 - y j.1) = 0 := hinj (hAS_eq.trans (mulVec_zero _).symm)
    refine hne (funext fun j ↦ ?_)
    by_cases hj : j ∈ S
    · exact (sub_eq_zero.mp (congrFun hsub0 ⟨j, hj⟩)).symm
    · rw [hxS j hj, hzero j (Finset.mem_compl.mpr hj)]
  obtain ⟨i₀, hi₀, hyi₀⟩ := hcompl_ne
  have hlt : ∑ i ∈ Sᶜ, |y i| * vecL1Norm (A_S.pinv *ᵥ A.col i) < vecL1NormCompl S y := by
    rw [vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormOn_def]
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
    · have h1 := (hERC.lt_one_of_notMem (Finset.mem_compl.mp hi)).le
      exact mul_le_of_le_one_right (abs_nonneg _) h1
    · exact mul_lt_of_lt_one_right (abs_pos.mpr hyi₀)
        (hERC.lt_one_of_notMem (Finset.mem_compl.mp hi₀))
  have hrev : vecL1NormOn S x - vecL1NormOn S y ≤ vecL1NormOn S (x - y) :=
    vecL1NormOn_sub_le S x y
  rw [vecL1Norm_eq_vecL1NormOn_of_support_subset hxS, ← vecL1NormOn_add_vecL1NormCompl S y]
  linarith

/-- **Tropp's Basis Pursuit optimality**: under ERC on `S`, any solution `x` of `A *ᵥ x = b`
vanishing outside `S` is a Basis Pursuit minimizer. -/
theorem HasExactRecoveryCondition.isBasisPursuitMin [Fintype n] {A : Matrix m n ℝ} {S : Finset n}
    (hERC : A.HasExactRecoveryCondition S) {b : m → ℝ} {x : n → ℝ}
    (hx : A *ᵥ x = b) (hxS : ∀ j ∉ S, x j = 0) :
    LinearProgramming.IsBasisPursuitMin A b x := by
  refine ⟨hx, fun y hy ↦ ?_⟩
  by_cases hyx : y = x
  · rw [hyx]
  · exact (hERC.vecL1Norm_lt hx hxS hy hyx).le

/-- **Tropp's ERC exact recovery theorem**: if `A` satisfies ERC on `S`, `A *ᵥ x = b`, and `x`
vanishes outside `S`, then `x` is the unique Basis Pursuit minimizer of `A *ᵥ y = b`. -/
theorem HasExactRecoveryCondition.isBasisPursuitMin_unique [Fintype n] {A : Matrix m n ℝ}
    {S : Finset n} (hERC : A.HasExactRecoveryCondition S) {b : m → ℝ} {x : n → ℝ}
    (hx : A *ᵥ x = b) (hxS : ∀ j ∉ S, x j = 0) :
    LinearProgramming.IsBasisPursuitMin A b x ∧
      ∀ y : n → ℝ, LinearProgramming.IsBasisPursuitMin A b y → y = x := by
  refine ⟨hERC.isBasisPursuitMin hx hxS, fun y hy ↦ ?_⟩
  by_contra hne
  have hlt := hERC.vecL1Norm_lt hx hxS hy.mulVec_eq hne
  have hle := hy.vecL1Norm_le hx
  linarith

/-- Existence-and-uniqueness corollary of Tropp's ERC exact recovery theorem. -/
theorem HasExactRecoveryCondition.existsUnique_isBasisPursuitMin [Fintype n] {A : Matrix m n ℝ}
    {S : Finset n} (hERC : A.HasExactRecoveryCondition S) {b : m → ℝ} {x : n → ℝ}
    (hx : A *ᵥ x = b) (hxS : ∀ j ∉ S, x j = 0) :
    ∃! z : n → ℝ, LinearProgramming.IsBasisPursuitMin A b z :=
  let ⟨hxBP, huniq⟩ := hERC.isBasisPursuitMin_unique hx hxS
  ⟨x, hxBP, huniq⟩

/-- **Weighted column-coherence criterion for Tropp's ERC** (via scaled diagonal dominance on
`A_Sᵀ * A_S` and Varah's `ℓ_∞` bound): if all columns in `S` are nonzero,
`((S.card : ℝ) - 1) * A.mutualCoherence < 1`, and for every `i ∉ S`,
`A.mutualCoherence * (‖A.colEuclidean i‖ * ∑ j ∈ S, ‖A.colEuclidean j‖⁻¹) +
((S.card : ℝ) - 1) * A.mutualCoherence < 1`, then `A.HasExactRecoveryCondition S`. -/
theorem HasExactRecoveryCondition.of_sum_inv_colNorm_lt {A : Matrix m n ℝ} {S : Finset n}
    (hnz : ∀ j ∈ S, A.colEuclidean j ≠ 0)
    (hdom : ((S.card : ℝ) - 1) * A.mutualCoherence < 1)
    (hcoh : ∀ i ∉ S,
      A.mutualCoherence * (‖A.colEuclidean i‖ * ∑ j ∈ S, ‖A.colEuclidean j‖⁻¹) +
        ((S.card : ℝ) - 1) * A.mutualCoherence < 1) :
    A.HasExactRecoveryCondition S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact hasExactRecoveryCondition_empty A
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hSne
  let A_S : Matrix m S ℝ := A.submatrix id (Subtype.val : S → n)
  let d : S → ℝ := fun j ↦ ‖A.colEuclidean j.1‖
  let dInv : S → ℝ := fun j ↦ (d j)⁻¹
  have hd_pos : ∀ j : S, 0 < d j := fun j ↦ norm_pos_iff.mpr (hnz j.1 j.2)
  have hd_ne : ∀ j : S, d j ≠ 0 := fun j ↦ (hd_pos j).ne'
  let D : Matrix S S ℝ := diagonal d
  let U_S : Matrix m S ℝ := A_S * diagonal dInv
  let M : Matrix S S ℝ := U_Sᵀ * U_S
  have hD_unit : IsUnit D := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun j ↦
    isUnit_iff_ne_zero.mpr (hd_ne j))
  have hD_det : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD_unit
  have hD_inv : D⁻¹ = diagonal dInv := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    have h1 : (fun j : S ↦ d j * dInv j) = fun _ ↦ 1 :=
      funext fun j ↦ mul_inv_cancel₀ (hd_ne j)
    rw [h1, diagonal_one]
  have hAS_eq : A_S = U_S * D := by
    rw [Matrix.mul_assoc, diagonal_mul_diagonal]
    have h1 : (fun j : S ↦ dInv j * d j) = fun _ ↦ 1 :=
      funext fun j ↦ inv_mul_cancel₀ (hd_ne j)
    rw [h1, diagonal_one, Matrix.mul_one]
  have hUS_entry : ∀ (r : m) (j : S), U_S r j = A r j.1 * dInv j := fun r j ↦ by
    simp [U_S, A_S, mul_diagonal]
  have hM_entry : ∀ j k : S,
      M j k = ⟪A.colEuclidean j.1, A.colEuclidean k.1⟫_ℝ * (dInv j * dInv k) := fun j k ↦ by
    have hinner : ⟪A.colEuclidean j.1, A.colEuclidean k.1⟫_ℝ = ∑ r : m, A r j.1 * A r k.1 := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [colEuclidean_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner, Finset.sum_mul]
    simp only [M, Matrix.mul_apply, transpose_apply, hUS_entry]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hM_diag : ∀ j : S, M j j = 1 := fun j ↦ by
    rw [hM_entry j j, real_inner_self_eq_norm_sq]
    change (d j) ^ 2 * ((d j)⁻¹ * (d j)⁻¹) = 1
    field_simp [hd_ne j]
  have hM_off : ∀ j k : S, j ≠ k → |M j k| ≤ A.mutualCoherence := fun j k hjk ↦ by
    have hjk' : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
    rw [hM_entry j k, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hd_pos j)),
      abs_of_pos (inv_pos.mpr (hd_pos k))]
    have hinner := abs_inner_colEuclidean_le_mutualCoherence A hjk'
    change |⟪A.colEuclidean j.1, A.colEuclidean k.1⟫_ℝ| ≤ A.mutualCoherence * d j * d k at hinner
    calc |⟪A.colEuclidean j.1, A.colEuclidean k.1⟫_ℝ| * ((d j)⁻¹ * (d k)⁻¹)
      _ ≤ (A.mutualCoherence * d j * d k) * ((d j)⁻¹ * (d k)⁻¹) :=
          mul_le_mul_of_nonneg_right hinner (by positivity)
      _ = A.mutualCoherence := by field_simp [hd_ne j, hd_ne k]
  let δ : ℝ := 1 - ((S.card : ℝ) - 1) * A.mutualCoherence
  have hδ : 0 < δ := sub_pos.mpr hdom
  have hM_margin : ∀ j : S, δ ≤ M.rowDomMargin j := fun j ↦ by
    rw [rowDomMargin_def, hM_diag j, norm_one, offDiagRowSum_def]
    have hcard_erase : ((Finset.univ : Finset S).erase j).card = S.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_coe]
    have hoff_le : ∑ k ∈ (Finset.univ : Finset S).erase j, ‖M j k‖ ≤
        ((S.card : ℝ) - 1) * A.mutualCoherence := by
      calc ∑ k ∈ (Finset.univ : Finset S).erase j, ‖M j k‖
        _ ≤ ∑ _k ∈ (Finset.univ : Finset S).erase j, A.mutualCoherence :=
            Finset.sum_le_sum fun k hk ↦ hM_off j k (Finset.ne_of_mem_erase hk).symm
        _ = (((Finset.univ : Finset S).erase j).card : ℝ) * A.mutualCoherence := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((S.card : ℝ) - 1) * A.mutualCoherence := by
            rw [hcard_erase, Nat.cast_sub hS_pos, Nat.cast_one]
    dsimp only [δ]
    linarith
  have hM_unit : IsUnit M := isUnit_of_pos_le_rowDomMargin hδ hM_margin
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM_unit
  have hGram_eq : A_Sᵀ * A_S = D * M * D := by
    calc A_Sᵀ * A_S
      _ = (U_S * D)ᵀ * (U_S * D) := by rw [hAS_eq]
      _ = (D * U_Sᵀ) * (U_S * D) := by rw [transpose_mul, diagonal_transpose]
      _ = D * M * D := by simp only [Matrix.mul_assoc, M]
  have hGram_unit : IsUnit (A_Sᴴ * A_S) := by
    rw [conjTranspose_eq_transpose_of_trivial, hGram_eq]
    exact (hD_unit.mul hM_unit).mul hD_unit
  have hli : LinearIndependent ℝ (fun j : S ↦ A.col j.1) :=
    (isUnit_conjTranspose_mul_self_iff_linearIndependent_transpose A_S).mp hGram_unit
  have hinj : Function.Injective A_S.mulVec :=
    (linearIndependent_transpose_iff_mulVec_injective A_S).mp hli
  have hpinv_eq : A_S.pinv = diagonal dInv * M⁻¹ * U_Sᵀ := by
    rw [pinv_eq_of_mulVec_injective hinj, conjTranspose_eq_transpose_of_trivial]
    have hGram_inv : (A_Sᵀ * A_S)⁻¹ = diagonal dInv * M⁻¹ * diagonal dInv := by
      rw [← hD_inv]
      refine inv_eq_right_inv ?_
      rw [hGram_eq]
      calc (D * M * D) * (D⁻¹ * M⁻¹ * D⁻¹)
        _ = D * M * ((D * D⁻¹) * M⁻¹) * D⁻¹ := by simp only [Matrix.mul_assoc]
        _ = D * (M * M⁻¹) * D⁻¹ := by
            rw [D.mul_nonsing_inv hD_det, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = D * D⁻¹ := by rw [M.mul_nonsing_inv hM_det, Matrix.mul_one]
        _ = 1 := D.mul_nonsing_inv hD_det
    rw [hGram_inv, hAS_eq, transpose_mul, diagonal_transpose]
    calc (diagonal dInv * M⁻¹ * diagonal dInv) * (D * U_Sᵀ)
      _ = diagonal dInv * M⁻¹ * ((D⁻¹ * D) * U_Sᵀ) := by
          rw [← hD_inv]; simp only [Matrix.mul_assoc]
      _ = diagonal dInv * M⁻¹ * U_Sᵀ := by
          rw [D.nonsing_inv_mul hD_det, Matrix.one_mul]
  refine ⟨hli, fun i hi ↦ ?_⟩
  let v : S → ℝ := U_Sᵀ *ᵥ A.col i
  have hv_norm : ‖v‖ ≤ A.mutualCoherence * ‖A.colEuclidean i‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mutualCoherence_nonneg A)
      (norm_nonneg _))).mpr fun j ↦ ?_
    have hne_ji : j.1 ≠ i := fun h ↦ hi (h ▸ j.2)
    have hvj : v j = ⟪A.colEuclidean j.1, A.colEuclidean i⟫_ℝ * dInv j := by
      have hinner : ⟪A.colEuclidean j.1, A.colEuclidean i⟫_ℝ = ∑ r : m, A r j.1 * A r i := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by
          simp only [colEuclidean_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hinner, Finset.sum_mul]
      simp only [v, mulVec, dotProduct, transpose_apply, hUS_entry, col_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hvj, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hd_pos j))]
    have hinner := abs_inner_colEuclidean_le_mutualCoherence A hne_ji
    change |⟪A.colEuclidean j.1, A.colEuclidean i⟫_ℝ| ≤
      A.mutualCoherence * d j * ‖A.colEuclidean i‖ at hinner
    calc |⟪A.colEuclidean j.1, A.colEuclidean i⟫_ℝ| * dInv j
      _ ≤ (A.mutualCoherence * d j * ‖A.colEuclidean i‖) * dInv j :=
          mul_le_mul_of_nonneg_right hinner (inv_pos.mpr (hd_pos j)).le
      _ = A.mutualCoherence * ‖A.colEuclidean i‖ := by
          change _ * (d j)⁻¹ = _; field_simp [hd_ne j]
  have hMv_norm : ‖M⁻¹ *ᵥ v‖ ≤ δ⁻¹ * (A.mutualCoherence * ‖A.colEuclidean i‖) :=
    (norm_inv_mulVec_le_of_pos_le_rowDomMargin hδ hM_margin v).trans
      (mul_le_mul_of_nonneg_left hv_norm (inv_nonneg.mpr hδ.le))
  have hcol_le : vecL1Norm (A_S.pinv *ᵥ A.col i) ≤
      (δ⁻¹ * (A.mutualCoherence * ‖A.colEuclidean i‖)) * ∑ j ∈ S, ‖A.colEuclidean j‖⁻¹ := by
    have hsplit : A_S.pinv *ᵥ A.col i = diagonal dInv *ᵥ (M⁻¹ *ᵥ v) := by
      rw [hpinv_eq, mulVec_mulVec, mulVec_mulVec]
    rw [hsplit, vecL1Norm_def, ← Finset.sum_coe_sort S fun j ↦ ‖A.colEuclidean j‖⁻¹,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mulVec_diagonal, abs_mul, abs_of_pos (inv_pos.mpr (hd_pos j))]
    have hle := (norm_le_pi_norm (M⁻¹ *ᵥ v) j).trans hMv_norm
    rw [Real.norm_eq_abs] at hle
    calc dInv j * |(M⁻¹ *ᵥ v) j|
      _ ≤ dInv j * (δ⁻¹ * (A.mutualCoherence * ‖A.colEuclidean i‖)) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr (hd_pos j)).le
      _ = δ⁻¹ * (A.mutualCoherence * ‖A.colEuclidean i‖) * ‖A.colEuclidean j‖⁻¹ := by
          change (d j)⁻¹ * _ = _; ring
  refine hcol_le.trans_lt ?_
  rw [mul_assoc, inv_mul_lt_iff₀ hδ]
  simpa only [mul_one, mul_assoc, δ] using lt_sub_iff_add_lt.mpr (hcoh i hi)

/-- **Uniform lower-norm column-coherence criterion for Tropp's ERC**: if every column in `S` has
Euclidean norm at least `cMin > 0`, `((S.card : ℝ) - 1) * A.mutualCoherence < 1`, and
`((S.card : ℝ) * (‖A.colEuclidean i‖ / cMin) + ((S.card : ℝ) - 1)) * A.mutualCoherence < 1`
for every `i ∉ S`, then `A.HasExactRecoveryCondition S`. -/
theorem HasExactRecoveryCondition.of_colCoherence {A : Matrix m n ℝ} {S : Finset n} {cMin : ℝ}
    (hcMin : 0 < cMin) (hS_norm : ∀ j ∈ S, cMin ≤ ‖A.colEuclidean j‖)
    (hdom : ((S.card : ℝ) - 1) * A.mutualCoherence < 1)
    (hcoh : ∀ i ∉ S,
      ((S.card : ℝ) * (‖A.colEuclidean i‖ / cMin) + ((S.card : ℝ) - 1)) *
        A.mutualCoherence < 1) :
    A.HasExactRecoveryCondition S := by
  refine HasExactRecoveryCondition.of_sum_inv_colNorm_lt
    (fun j hj ↦ norm_pos_iff.mp (hcMin.trans_le (hS_norm j hj))) hdom fun i hi ↦ ?_
  have hsum_inv : ∑ j ∈ S, ‖A.colEuclidean j‖⁻¹ ≤ (S.card : ℝ) * cMin⁻¹ := by
    calc ∑ j ∈ S, ‖A.colEuclidean j‖⁻¹
      _ ≤ ∑ _j ∈ S, cMin⁻¹ :=
          Finset.sum_le_sum fun j hj ↦ (inv_le_inv₀ (hcMin.trans_le (hS_norm j hj)) hcMin).mpr
            (hS_norm j hj)
      _ = (S.card : ℝ) * cMin⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hle : A.mutualCoherence * (‖A.colEuclidean i‖ * ∑ j ∈ S, ‖A.colEuclidean j‖⁻¹) ≤
      (S.card : ℝ) * (‖A.colEuclidean i‖ / cMin) * A.mutualCoherence := by
    calc A.mutualCoherence * (‖A.colEuclidean i‖ * ∑ j ∈ S, ‖A.colEuclidean j‖⁻¹)
      _ ≤ A.mutualCoherence * (‖A.colEuclidean i‖ * ((S.card : ℝ) * cMin⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_inv (norm_nonneg _))
            (mutualCoherence_nonneg A)
      _ = (S.card : ℝ) * (‖A.colEuclidean i‖ / cMin) * A.mutualCoherence := by
          rw [div_eq_mul_inv]; ring
  have hgoal := hcoh i hi
  rw [add_mul] at hgoal
  linarith

/-- **Tropp's equal-norm mutual coherence condition for ERC**: if `A` has equal positive column
norms, `S.card ≤ s`, and `(2 * (s : ℝ) - 1) * A.mutualCoherence < 1`, then
`A.HasExactRecoveryCondition S`. -/
theorem HasExactRecoveryCondition.of_mutualCoherence_lt {A : Matrix m n ℝ} {S : Finset n} {s : ℕ}
    (hnorm : ∃ c : ℝ, 0 < c ∧ ∀ j : n, ‖A.colEuclidean j‖ = c)
    (hS : S.card ≤ s) (hcoh : (2 * (s : ℝ) - 1) * A.mutualCoherence < 1) :
    A.HasExactRecoveryCondition S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact hasExactRecoveryCondition_empty A
  obtain ⟨c, hc_pos, hc_eq⟩ := hnorm
  have hS_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSne
  have hS_le : (S.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hS
  have hμ : 0 ≤ A.mutualCoherence := mutualCoherence_nonneg A
  have hdom : ((S.card : ℝ) - 1) * A.mutualCoherence < 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hμ).trans_lt hcoh
  refine HasExactRecoveryCondition.of_colCoherence hc_pos (fun j _ ↦ (hc_eq j).ge) hdom fun i _ ↦ ?_
  rw [hc_eq i, div_self hc_pos.ne', mul_one]
  exact (mul_le_mul_of_nonneg_right (by linarith) hμ).trans_lt hcoh

end ExactRecoveryCondition

/-! ### 3. Noiseless Candès RIP uniqueness for $\ell_0$ and Basis Pursuit -/

section NoiselessRIPUniqueness

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Injectivity on sparse vectors under $\delta_{2s} < 1$**: if `A.IsRestrictedIsometry (2 * s) δ`
with `δ < 1`, then two $s$-sparse vectors sharing the same image `A *ᵥ x = A *ᵥ y` coincide. -/
theorem IsRestrictedIsometry.eq_of_mulVec_eq_of_vecL0Norm_le {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry (2 * s) δ) (hδ : δ < 1) {x y : n → ℝ}
    (hxy : A *ᵥ x = A *ᵥ y) (hx : vecL0Norm x ≤ s) (hy : vecL0Norm y ≤ s) : y = x := by
  have hsp : IsSparseVec (2 * s) (x - y) :=
    isSparseVec_iff_vecL0Norm_le.mpr ((vecL0Norm_sub_le x y).trans (by omega))
  have hlow := hA.lower_bound hsp
  have hAx : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  rw [hAx, vecL2NormSq_zero] at hlow
  have hsq0 : vecL2NormSq (x - y) = 0 := by nlinarith [vecL2NormSq_nonneg (x - y)]
  exact (sub_eq_zero.mp (vecL2NormSq_eq_zero_iff.mp hsq0)).symm

/-- **Noiseless RIP $\ell_0$ uniqueness**: if `A.IsRestrictedIsometry (2 * s) δ` with `δ < 1`,
`A *ᵥ x = b`, and `vecL0Norm x ≤ s`, then `x` is the unique $\ell_0$ minimizer of `A *ᵥ y = b`. -/
theorem IsRestrictedIsometry.isL0Min_unique_of_lt_one {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry (2 * s) δ) (hδ : δ < 1) {b : m → ℝ} {x : n → ℝ}
    (hx : A *ᵥ x = b) (hxs : vecL0Norm x ≤ s) :
    A.IsL0Min b x ∧ ∀ y : n → ℝ, A.IsL0Min b y → y = x := by
  have hxMin : A.IsL0Min b x := by
    refine ⟨hx, fun y hy ↦ ?_⟩
    by_cases hys : vecL0Norm y ≤ s
    · rw [hA.eq_of_mulVec_eq_of_vecL0Norm_le hδ (hx.trans hy.symm) hxs hys]
    · exact hxs.trans (Nat.le_of_not_ge hys)
  refine ⟨hxMin, fun y hy ↦ ?_⟩
  exact hA.eq_of_mulVec_eq_of_vecL0Norm_le hδ (hx.trans hy.mulVec_eq.symm) hxs
    ((hy.vecL0Norm_le hx).trans hxs)

/-- Existence-and-uniqueness corollary for noiseless RIP $\ell_0$ recovery. -/
theorem IsRestrictedIsometry.existsUnique_isL0Min_of_lt_one {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry (2 * s) δ) (hδ : δ < 1) {b : m → ℝ} {x : n → ℝ}
    (hx : A *ᵥ x = b) (hxs : vecL0Norm x ≤ s) :
    ∃! z : n → ℝ, A.IsL0Min b z :=
  let ⟨hxMin, huniq⟩ := hA.isL0Min_unique_of_lt_one hδ hx hxs
  ⟨x, hxMin, huniq⟩

/-- **Noiseless Candès $\ell_1$ uniqueness**: if `A.IsRestrictedIsometry (2 * s) δ` with
`δ < Real.sqrt 2 - 1`, `A *ᵥ x = b`, and `vecL0Norm x ≤ s`, then any `y` with `A *ᵥ y = b` and
`vecL1Norm y ≤ vecL1Norm x` equals `x`. -/
theorem IsRestrictedIsometry.eq_of_vecL1Norm_le_of_lt_sqrt_two_sub_one {A : Matrix m n ℝ}
    {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry (2 * s) δ)
    (hδ : δ < Real.sqrt 2 - 1) {b : m → ℝ} {x y : n → ℝ}
    (hx : A *ᵥ x = b) (hxs : vecL0Norm x ≤ s) (hy : A *ᵥ y = b)
    (hl1 : vecL1Norm y ≤ vecL1Norm x) : y = x := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hx0 : x = 0 := vecL0Norm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hxs)
    rw [hx0] at hl1 ⊢
    rw [vecL1Norm_zero] at hl1
    exact vecL1Norm_eq_zero_iff.mp (le_antisymm hl1 (vecL1Norm_nonneg y))
  have hbest : vecL1Norm (x - bestSparseApprox s x) = 0 := by
    refine le_antisymm ?_ (vecL1Norm_nonneg _)
    calc vecL1Norm (x - bestSparseApprox s x)
      _ ≤ vecL1Norm (x - x) :=
          vecL1Norm_sub_bestSparseApprox_le_of_isSparseVec x (isSparseVec_iff_vecL0Norm_le.mpr hxs)
      _ = 0 := by rw [sub_self, vecL1Norm_zero]
  have hcandes := hA.vecL2Norm_sub_le_candes (y := b) (η := 0) hs hδ
    (by rw [hx, sub_self, vecL2Norm_zero]) (by rw [hy, sub_self, vecL2Norm_zero]) hl1
  rw [hbest, mul_zero, mul_zero, add_zero] at hcandes
  have hnorm0 : vecL2Norm (x - y) = 0 := le_antisymm hcandes (vecL2Norm_nonneg _)
  exact (sub_eq_zero.mp (vecL2Norm_eq_zero_iff.mp hnorm0)).symm

/-- Strict $\ell_1$ separation under noiseless Candès RIP ($\delta_{2s} < \sqrt{2} - 1$). -/
theorem IsRestrictedIsometry.vecL1Norm_lt_of_lt_sqrt_two_sub_one {A : Matrix m n ℝ}
    {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry (2 * s) δ)
    (hδ : δ < Real.sqrt 2 - 1) {b : m → ℝ} {x y : n → ℝ}
    (hx : A *ᵥ x = b) (hxs : vecL0Norm x ≤ s) (hy : A *ᵥ y = b) (hne : y ≠ x) :
    vecL1Norm x < vecL1Norm y := by
  by_contra hle
  push Not at hle
  exact hne (hA.eq_of_vecL1Norm_le_of_lt_sqrt_two_sub_one hδ hx hxs hy hle)

/-- **Noiseless Candès RIP exact recovery theorem**: if `A.IsRestrictedIsometry (2 * s) δ` with
`δ < Real.sqrt 2 - 1`, `A *ᵥ x = b`, and `vecL0Norm x ≤ s`, then `x` is simultaneously the unique
Basis Pursuit minimizer and the unique $\ell_0$ minimizer of `A *ᵥ y = b`. -/
theorem IsRestrictedIsometry.isBasisPursuitMin_unique_of_lt_sqrt_two_sub_one {A : Matrix m n ℝ}
    {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry (2 * s) δ)
    (hδ : δ < Real.sqrt 2 - 1) {b : m → ℝ} {x : n → ℝ}
    (hx : A *ᵥ x = b) (hxs : vecL0Norm x ≤ s) :
    (LinearProgramming.IsBasisPursuitMin A b x ∧
        ∀ y : n → ℝ, LinearProgramming.IsBasisPursuitMin A b y → y = x) ∧
      (A.IsL0Min b x ∧ ∀ y : n → ℝ, A.IsL0Min b y → y = x) := by
  have hδ1 : δ < 1 := by
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  refine ⟨⟨⟨hx, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩, hA.isL0Min_unique_of_lt_one hδ1 hx hxs⟩
  · by_cases hyx : y = x
    · rw [hyx]
    · exact (hA.vecL1Norm_lt_of_lt_sqrt_two_sub_one hδ hx hxs hy hyx).le
  · exact hA.eq_of_vecL1Norm_le_of_lt_sqrt_two_sub_one hδ hx hxs hy.mulVec_eq
      (hy.vecL1Norm_le hx)

omit [Fintype m] in
private lemma smul_mulVec_iff_of_ne_zero {A : Matrix m n ℝ} {c : ℝ} (hc : c ≠ 0)
    (z : n → ℝ) (b : m → ℝ) : (c • A) *ᵥ z = c • b ↔ A *ᵥ z = b := by
  have hsmul : (c • A) *ᵥ z = c • (A *ᵥ z) := by
    ext i
    simp only [mulVec, dotProduct, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hsmul, smul_right_inj hc]

/-- Scaled noiseless RIP $\ell_0$ uniqueness for `Matrix.IsScaledRestrictedIsometry`. -/
theorem IsScaledRestrictedIsometry.isL0Min_unique_of_lt_one {A : Matrix m n ℝ} {C : ℝ} {s : ℕ}
    {δ : ℝ} (hA : A.IsScaledRestrictedIsometry C (2 * s) δ) (hδ : δ < 1) {b : m → ℝ}
    {x : n → ℝ} (hx : A *ᵥ x = b) (hxs : vecL0Norm x ≤ s) :
    A.IsL0Min b x ∧ ∀ y : n → ℝ, A.IsL0Min b y → y = x := by
  have hc : (Real.sqrt C)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hA.scale_pos).ne'
  have hres := hA.isRestrictedIsometry_inv_sqrt.isL0Min_unique_of_lt_one hδ
    (b := (Real.sqrt C)⁻¹ • b) ((smul_mulVec_iff_of_ne_zero hc x b).mpr hx) hxs
  refine ⟨⟨hx, fun y hy ↦ hres.1.vecL0Norm_le ((smul_mulVec_iff_of_ne_zero hc y b).mpr hy)⟩,
    fun y hy ↦ hres.2 y ⟨(smul_mulVec_iff_of_ne_zero hc y b).mpr hy.mulVec_eq,
      fun z hz ↦ hy.vecL0Norm_le ((smul_mulVec_iff_of_ne_zero hc z b).mp hz)⟩⟩

/-- Scaled noiseless Candès RIP uniqueness for `Matrix.IsScaledRestrictedIsometry`. -/
theorem IsScaledRestrictedIsometry.isBasisPursuitMin_unique_of_lt_sqrt_two_sub_one
    {A : Matrix m n ℝ} {C : ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsScaledRestrictedIsometry C (2 * s) δ)
    (hδ : δ < Real.sqrt 2 - 1) {b : m → ℝ} {x : n → ℝ}
    (hx : A *ᵥ x = b) (hxs : vecL0Norm x ≤ s) :
    (LinearProgramming.IsBasisPursuitMin A b x ∧
        ∀ y : n → ℝ, LinearProgramming.IsBasisPursuitMin A b y → y = x) ∧
      (A.IsL0Min b x ∧ ∀ y : n → ℝ, A.IsL0Min b y → y = x) := by
  have hc : (Real.sqrt C)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hA.scale_pos).ne'
  obtain ⟨⟨hBP, hBPu⟩, ⟨hL0, hL0u⟩⟩ :=
    hA.isRestrictedIsometry_inv_sqrt.isBasisPursuitMin_unique_of_lt_sqrt_two_sub_one hδ
      (b := (Real.sqrt C)⁻¹ • b) ((smul_mulVec_iff_of_ne_zero hc x b).mpr hx) hxs
  refine ⟨⟨⟨hx, fun y hy ↦ hBP.vecL1Norm_le ((smul_mulVec_iff_of_ne_zero hc y b).mpr hy)⟩,
    fun y hy ↦ hBPu y ⟨(smul_mulVec_iff_of_ne_zero hc y b).mpr hy.mulVec_eq,
      fun z hz ↦ hy.vecL1Norm_le ((smul_mulVec_iff_of_ne_zero hc z b).mp hz)⟩⟩,
    ⟨⟨hx, fun y hy ↦ hL0.vecL0Norm_le ((smul_mulVec_iff_of_ne_zero hc y b).mpr hy)⟩,
    fun y hy ↦ hL0u y ⟨(smul_mulVec_iff_of_ne_zero hc y b).mpr hy.mulVec_eq,
      fun z hz ↦ hy.vecL0Norm_le ((smul_mulVec_iff_of_ne_zero hc z b).mp hz)⟩⟩⟩

end NoiselessRIPUniqueness

/-! ### 4. Wang–Tang $\mathcal{M}^+$ positive row-span equivalence and NNLS uniqueness -/

section PositiveRowSpanAndNNLS

variable {m n : Type*} [Fintype m]

/-- The Wang–Tang $\mathcal{M}^+$ condition (`HasPositiveRowSpan`): the row space of $A$
contains a strictly positive vector, i.e., there exists $h \in \mathbb{R}^m$ with
$(A^\top h)_j > 0$ for every column $j \in n$. -/
def HasPositiveRowSpan (A : Matrix m n ℝ) : Prop :=
  ∃ h : m → ℝ, ∀ j : n, 0 < (Aᵀ *ᵥ h) j

/-- Definitional unfolding of `Matrix.HasPositiveRowSpan`. -/
lemma hasPositiveRowSpan_def (A : Matrix m n ℝ) :
    A.HasPositiveRowSpan = ∃ h : m → ℝ, ∀ j : n, 0 < (Aᵀ *ᵥ h) j := by rfl

/-- Characterization of `Matrix.HasPositiveRowSpan`. -/
lemma hasPositiveRowSpan_iff {A : Matrix m n ℝ} :
    A.HasPositiveRowSpan ↔ ∃ h : m → ℝ, ∀ j : n, 0 < (Aᵀ *ᵥ h) j := by rfl

omit [Fintype m] in
private lemma mulVec_eq_sum_col [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) :
    A *ᵥ x = ∑ j : n, x j • A.col j := by
  ext i
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply,
    mul_comm]

/-- **Gordan / Wang–Tang $\mathcal{M}^+$ equivalence**: a matrix `A` has positive row span if and
only if no nonzero nonnegative vector lies in its right kernel (`∀ x ≥ 0, A *ᵥ x = 0 → x = 0`). -/
theorem hasPositiveRowSpan_iff_forall_nonneg_mulVec_eq_zero [Fintype n] (A : Matrix m n ℝ) :
    A.HasPositiveRowSpan ↔ ∀ x : n → ℝ, 0 ≤ x → A *ᵥ x = 0 → x = 0 := by
  classical
  have hdual : A.HasPositiveRowSpan ↔
      ∃ y : Module.Dual ℝ (m → ℝ), ∀ j : n, 0 < y (A.col j) := by
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨∑ i : m, h i • LinearMap.proj i, fun j ↦ ?_⟩
      have heq : (∑ i : m, h i • LinearMap.proj (R := ℝ) i) (A.col j) = (Aᵀ *ᵥ h) j := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
          smul_eq_mul, col_apply, mulVec, dotProduct, transpose_apply, mul_comm]
      simpa only [heq] using hh j
    · rintro ⟨y, hy⟩
      refine ⟨fun i ↦ y (Pi.single i 1), fun j ↦ ?_⟩
      have hcol : A.col j = ∑ i : m, A i j • Pi.single i (1 : ℝ) := by
        ext r
        simp [col_apply, Pi.single_apply]
      have hy_eq : y (A.col j) = (Aᵀ *ᵥ fun i ↦ y (Pi.single i 1)) j := by
        conv_lhs => rw [hcol, map_sum]
        simp only [map_smul, smul_eq_mul, mulVec, dotProduct, transpose_apply]
      simpa only [hy_eq] using hy j
  rw [hdual, TauCeti.exists_forall_dual_pos_iff (K := ℝ) A.col]
  simp_rw [← mulVec_eq_sum_col]

/-- **Simplex / convex-hull column separation equivalence**: `A` has positive row span if and only
if no convex combination of its columns vanishes (`A *ᵥ lam ≠ 0`). -/
theorem hasPositiveRowSpan_iff_not_mem_convexHull_cols [Fintype n] (A : Matrix m n ℝ) :
    A.HasPositiveRowSpan ↔
      ∀ lam : n → ℝ, (∀ j : n, 0 ≤ lam j) → ∑ j : n, lam j = 1 → A *ᵥ lam ≠ 0 := by
  rw [hasPositiveRowSpan_iff_forall_nonneg_mulVec_eq_zero]
  refine ⟨fun h lam hlam_nn hlam_sum hAlam ↦ ?_, fun h x hx_nn hAx ↦ ?_⟩
  · have hlam0 : lam = 0 := h lam hlam_nn hAlam
    simp [hlam0] at hlam_sum
  · by_contra hx0
    obtain ⟨j₀, hj₀⟩ : ∃ j : n, x j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx0 (funext hall)
    have hsum_pos : 0 < ∑ j : n, x j :=
      Finset.sum_pos' (fun j _ ↦ hx_nn j)
        ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (hx_nn j₀) (Ne.symm hj₀)⟩
    let lam : n → ℝ := fun j ↦ x j / ∑ k : n, x k
    refine h lam (fun j ↦ div_nonneg (hx_nn j) hsum_pos.le) ?_ ?_
    · rw [← Finset.sum_div, div_self hsum_pos.ne']
    · have hlam_smul : lam = (∑ k : n, x k)⁻¹ • x := by
        ext j
        simp [lam, div_eq_inv_mul]
      rw [hlam_smul, mulVec_smul, hAx, smul_zero]

/-- **Mathlib convex-hull characterization of `Matrix.HasPositiveRowSpan`**: for finite column
index type `n`, `A` has positive row span if and only if `0 ∉ convexHull ℝ (Set.range A.col)`. -/
theorem hasPositiveRowSpan_iff_zero_notMem_convexHull_range_col [Finite n]
    (A : Matrix m n ℝ) :
    A.HasPositiveRowSpan ↔ (0 : m → ℝ) ∉ convexHull ℝ (Set.range A.col) := by
  let _ := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hE | hN
  · constructor
    · intro _
      have hempty : Set.range A.col = ∅ := Set.range_eq_empty _
      simp [hempty]
    · intro _
      exact ⟨0, fun j ↦ hE.elim j⟩
  rw [hasPositiveRowSpan_iff_not_mem_convexHull_cols]
  constructor
  · intro h hmem
    rw [convexHull_eq] at hmem
    obtain ⟨ι, t, w, z, hw_nn, hw_sum, hz_rng, hcm⟩ := hmem
    classical
    let idx : ι → n := fun i ↦ if hi : i ∈ t then (hz_rng i hi).choose else Classical.arbitrary n
    have hidx : ∀ i ∈ t, A.col (idx i) = z i := fun i hi ↦ by
      dsimp only [idx]
      rw [dite_eq_left hi]
      exact (hz_rng i hi).choose_spec
    let lam : n → ℝ := fun j ↦ ∑ i ∈ t.filter (fun i ↦ idx i = j), w i
    have hlam_nn : ∀ j : n, 0 ≤ lam j := fun j ↦
      Finset.sum_nonneg fun i hi ↦ hw_nn i (Finset.mem_filter.mp hi).1
    have hlam_sum : ∑ j : n, lam j = 1 := by
      have hpart := Finset.sum_fiberwise t idx w
      simpa only [lam, hw_sum] using hpart
    have hAlam : A *ᵥ lam = 0 := by
      rw [mulVec_eq_sum_col]
      have hfib : ∑ j : n, lam j • A.col j = ∑ i ∈ t, w i • A.col (idx i) := by
        have hpart := Finset.sum_fiberwise t idx (fun i ↦ w i • A.col (idx i))
        rw [← hpart]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hfib]
      have hcm_eq : ∑ i ∈ t, w i • A.col (idx i) = t.centerMass w z := by
        rw [Finset.centerMass, hw_sum, inv_one, one_smul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hidx i hi]
      exact hcm_eq.trans hcm
    exact h lam hlam_nn hlam_sum hAlam
  · intro hnot lam hlam_nn hlam_sum hAlam
    apply hnot
    have hcm : Finset.univ.centerMass lam A.col = 0 := by
      rw [Finset.centerMass, hlam_sum, inv_one, one_smul, ← mulVec_eq_sum_col, hAlam]
    rw [← hcm]
    exact Finset.univ.centerMass_mem_convexHull (fun j _ ↦ hlam_nn j)
      (by rw [hlam_sum]; exact zero_lt_one) (fun j _ ↦ ⟨j, rfl⟩)

/-- **NNLS uniqueness necessity (single right-hand side)**: if for some `b` the NNLS problem
`NNLS.IsPrimalOptimal A b` has a unique solution, then `A.HasPositiveRowSpan`. -/
theorem hasPositiveRowSpan_of_existsUnique_nnls [Fintype n] {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} (huniq : ∃! x : EuclideanSpace ℝ n, NNLS.IsPrimalOptimal A b x) :
    A.HasPositiveRowSpan := by
  rw [hasPositiveRowSpan_iff_forall_nonneg_mulVec_eq_zero]
  obtain ⟨x, hxOpt, hxUniq⟩ := huniq
  intro z hz_nn hAz
  let y : EuclideanSpace ℝ n := x + WithLp.toLp 2 z
  have hy_nn : y ∈ ProperCone.nonnegOrthant n := fun j ↦ add_nonneg (hxOpt.1 j) (hz_nn j)
  have hAy : A *ᵥ y.ofLp = A *ᵥ x.ofLp := by
    change A *ᵥ (x.ofLp + z) = A *ᵥ x.ofLp
    rw [mulVec_add, hAz, add_zero]
  have hyOpt : NNLS.IsPrimalOptimal A b y := ⟨hy_nn, fun w hw ↦ by
    rw [NNLS.primalObj_def, hAy, ← NNLS.primalObj_def]
    exact hxOpt.2 w hw⟩
  have hyx : y = x := hxUniq y hyOpt
  exact funext fun j ↦ by
    have hj := congrFun (congrArg WithLp.ofLp hyx) j
    simpa [y] using hj

/-- **NNLS uniqueness necessity from at-most-one optimal solution**: using unconditional NNLS
attainment (`NNLS.exists_isPrimalOptimal`), uniqueness of optimal points for a fixed `b` implies
`A.HasPositiveRowSpan`. -/
theorem hasPositiveRowSpan_of_subsingleton_nnls [Fintype n] {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m}
    (hsub : ∀ x y : EuclideanSpace ℝ n,
      NNLS.IsPrimalOptimal A b x → NNLS.IsPrimalOptimal A b y → x = y) :
    A.HasPositiveRowSpan := by
  obtain ⟨x, hx⟩ := NNLS.exists_isPrimalOptimal A b
  exact hasPositiveRowSpan_of_existsUnique_nnls ⟨x, hx, fun y hy ↦ hsub y x hy hx⟩

/-- **Wang–Tang universal NNLS uniqueness necessity**: if NNLS admits at most one primal optimal
solution for every right-hand side `b`, then `A.HasPositiveRowSpan`. -/
theorem hasPositiveRowSpan_of_forall_nnls_unique [Fintype n] {A : Matrix m n ℝ}
    (huniq : ∀ b : EuclideanSpace ℝ m, ∀ x y : EuclideanSpace ℝ n,
      NNLS.IsPrimalOptimal A b x → NNLS.IsPrimalOptimal A b y → x = y) :
    A.HasPositiveRowSpan :=
  hasPositiveRowSpan_of_subsingleton_nnls (huniq 0)

/-- At `b = 0`, uniqueness of the NNLS minimizer is equivalent to `A.HasPositiveRowSpan`. -/
theorem existsUnique_nnls_zero_iff_hasPositiveRowSpan [Fintype n] (A : Matrix m n ℝ) :
    (∃! x : EuclideanSpace ℝ n, NNLS.IsPrimalOptimal A 0 x) ↔ A.HasPositiveRowSpan := by
  refine ⟨hasPositiveRowSpan_of_existsUnique_nnls, fun hPos ↦ ?_⟩
  have h0Opt : NNLS.IsPrimalOptimal A 0 0 :=
    ⟨(ProperCone.nonnegOrthant n).zero_mem, fun y _ ↦ by
      rw [NNLS.primalObj_def, NNLS.primalObj_def, WithLp.ofLp_zero, mulVec_zero,
        WithLp.toLp_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (by positivity) (sq_nonneg _)⟩
  refine ⟨0, h0Opt, fun x hx ↦ ?_⟩
  have hobj : NNLS.primalObj A 0 x ≤ 0 := by
    have hle := hx.2 0 h0Opt.1
    simpa [NNLS.primalObj_def] using hle
  rw [NNLS.primalObj_def, sub_zero] at hobj
  have hnorm0 : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ = 0 := by
    nlinarith [sq_nonneg ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖, norm_nonneg (WithLp.toLp 2 (A *ᵥ x.ofLp))]
  have hAx0 : A *ᵥ x.ofLp = 0 := by
    have h0 := norm_eq_zero.mp hnorm0
    exact congrArg WithLp.ofLp h0
  have hx0 : x.ofLp = 0 := (hasPositiveRowSpan_iff_forall_nonneg_mulVec_eq_zero A).mp hPos
    x.ofLp (fun j ↦ hx.1 j) hAx0
  exact WithLp.ofLp_injective 2 hx0

end PositiveRowSpanAndNNLS

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

private noncomputable def witnessErcMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 / 3
                | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 / 3

private noncomputable def witnessBoundaryMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 / 2
                | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 / 2

private def witnessCollinearMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
                | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0

private def witnessPosRowSpanMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1
                | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2

private def witnessNegRowSpanMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 0
                | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1

private lemma witnessErcSubmatrix_isOrthonormalCols :
    (witnessErcMatrix.submatrix id
      (Subtype.val : ({0, 1} : Finset (Fin 3)) → Fin 3)).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  ext ⟨j, hj⟩ ⟨k, hk⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp [witnessErcMatrix]

private lemma finset01_univ :
    (Finset.univ : Finset ({0, 1} : Finset (Fin 3))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  ext ⟨j, hj⟩
  fin_cases j <;> simp_all

/-- Concrete `2 × 3` positive witness for Tropp's ERC and unique Basis Pursuit recovery. -/
theorem exists_hasExactRecoveryCondition_and_unique_bp_fin2_fin3 :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (S : Finset (Fin 3)) (b : Fin 2 → ℝ) (x : Fin 3 → ℝ),
      A.HasExactRecoveryCondition S ∧
      LinearProgramming.IsBasisPursuitMin A b x ∧
      (∀ y : Fin 3 → ℝ, LinearProgramming.IsBasisPursuitMin A b y → y = x) := by
  let S : Finset (Fin 3) := {0, 1}
  let A_S := witnessErcMatrix.submatrix id (Subtype.val : S → Fin 3)
  have hOT : A_Sᵀ * A_S = 1 := isOrthonormalCols_iff.mp witnessErcSubmatrix_isOrthonormalCols
  have hGram_unit : IsUnit (A_Sᴴ * A_S) := by
    rw [conjTranspose_eq_transpose_of_trivial, hOT]
    exact isUnit_one
  have hli : LinearIndependent ℝ (fun j : S ↦ witnessErcMatrix.col j.1) :=
    (isUnit_conjTranspose_mul_self_iff_linearIndependent_transpose A_S).mp hGram_unit
  have hinj : Function.Injective A_S.mulVec :=
    (linearIndependent_transpose_iff_mulVec_injective A_S).mp hli
  have hpinv : A_S.pinv = A_Sᵀ := by
    rw [pinv_eq_of_mulVec_injective hinj, conjTranspose_eq_transpose_of_trivial, hOT, inv_one,
      Matrix.one_mul]
  have hERC : witnessErcMatrix.HasExactRecoveryCondition S := by
    refine ⟨hli, fun i hi ↦ ?_⟩
    have hi2 : i = 2 := by fin_cases i <;> simp_all [S]
    subst hi2
    rw [hpinv, vecL1Norm_def, finset01_univ,
      Finset.sum_pair (by decide : (⟨0, by decide⟩ : S) ≠ ⟨1, by decide⟩)]
    have h0 : |(A_Sᵀ *ᵥ witnessErcMatrix.col 2) ⟨0, by decide⟩| = 1 / 3 := by
      simp [A_S, witnessErcMatrix, mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : |(A_Sᵀ *ᵥ witnessErcMatrix.col 2) ⟨1, by decide⟩| = 1 / 3 := by
      simp [A_S, witnessErcMatrix, mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]
    norm_num
  let x : Fin 3 → ℝ := ![1, 2, 0]
  have hxS : ∀ j ∉ S, x j = 0 := fun j hj ↦ by fin_cases j <;> simp_all [S, x]
  obtain ⟨hBP, huniq⟩ := hERC.isBasisPursuitMin_unique rfl hxS
  exact ⟨witnessErcMatrix, S, witnessErcMatrix *ᵥ x, x, hERC, hBP, huniq⟩

/-- Boundary sharpness witness for Tropp's ERC on `Fin 2 × Fin 3`: when the dual-certificate
$\ell_1$ norm hits `1`, ERC fails and Basis Pursuit admits two distinct optimal solutions. -/
theorem exists_not_hasExactRecoveryCondition_boundary_fin2_fin3 :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (S : Finset (Fin 3)) (b : Fin 2 → ℝ) (x y : Fin 3 → ℝ),
      ¬ A.HasExactRecoveryCondition S ∧
      x ≠ y ∧ LinearProgramming.IsBasisPursuitMin A b x ∧
      LinearProgramming.IsBasisPursuitMin A b y := by
  let S : Finset (Fin 3) := {0, 1}
  let A_S := witnessBoundaryMatrix.submatrix id (Subtype.val : S → Fin 3)
  have hOT : A_Sᵀ * A_S = 1 := by
    ext ⟨j, hj⟩ ⟨k, hk⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj hk
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> simp [A_S, witnessBoundaryMatrix]
  have hinj : Function.Injective A_S.mulVec := by
    rw [← linearIndependent_transpose_iff_mulVec_injective,
      ← isUnit_conjTranspose_mul_self_iff_linearIndependent_transpose,
      conjTranspose_eq_transpose_of_trivial, hOT]
    exact isUnit_one
  have hpinv : A_S.pinv = A_Sᵀ := by
    rw [pinv_eq_of_mulVec_injective hinj, conjTranspose_eq_transpose_of_trivial, hOT, inv_one,
      Matrix.one_mul]
  have hnotERC : ¬ witnessBoundaryMatrix.HasExactRecoveryCondition S := by
    intro hERC
    have hlt := hERC.lt_one_of_notMem (i := 2) (by simp [S])
    rw [hpinv, vecL1Norm_def, finset01_univ,
      Finset.sum_pair (by decide : (⟨0, by decide⟩ : S) ≠ ⟨1, by decide⟩)] at hlt
    have h0 : |(A_Sᵀ *ᵥ witnessBoundaryMatrix.col 2) ⟨0, by decide⟩| = 1 / 2 := by
      simp [A_S, witnessBoundaryMatrix, mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : |(A_Sᵀ *ᵥ witnessBoundaryMatrix.col 2) ⟨1, by decide⟩| = 1 / 2 := by
      simp [A_S, witnessBoundaryMatrix, mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1] at hlt
    norm_num at hlt
  let b : Fin 2 → ℝ := ![1, 1]
  let x : Fin 3 → ℝ := ![1, 1, 0]
  let y : Fin 3 → ℝ := ![0, 0, 2]
  have hsolve : ∀ z : Fin 3 → ℝ, witnessBoundaryMatrix *ᵥ z = b → 2 ≤ vecL1Norm z := fun z hz ↦ by
    have hz0 := congrFun hz 0
    have hz1 := congrFun hz 1
    simp only [witnessBoundaryMatrix, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, b,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hz0 hz1
    have hsum : z 0 + z 1 + z 2 = 2 := by linarith
    have hl1 : vecL1Norm z = |z 0| + |z 1| + |z 2| := by
      rw [vecL1Norm_def, Fin.sum_univ_three]
    linarith [le_abs_self (z 0), le_abs_self (z 1), le_abs_self (z 2)]
  have hx_mul : witnessBoundaryMatrix *ᵥ x = b := by
    ext i; fin_cases i <;>
      simp [witnessBoundaryMatrix, x, b, mulVec, dotProduct, Fin.sum_univ_three]
  have hy_mul : witnessBoundaryMatrix *ᵥ y = b := by
    ext i; fin_cases i <;>
      simp [witnessBoundaryMatrix, y, b, mulVec, dotProduct, Fin.sum_univ_three]
  have hx_l1 : vecL1Norm x = 2 := by
    rw [vecL1Norm_def, Fin.sum_univ_three]
    norm_num [x]
  have hy_l1 : vecL1Norm y = 2 := by
    rw [vecL1Norm_def, Fin.sum_univ_three]
    norm_num [y]
  have hxy : x ≠ y := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [x, y] at h0
  exact ⟨witnessBoundaryMatrix, S, b, x, y, hnotERC, hxy,
    ⟨hx_mul, fun z hz ↦ hx_l1 ▸ hsolve z hz⟩, ⟨hy_mul, fun z hz ↦ hy_l1 ▸ hsolve z hz⟩⟩

/-- Concrete `Fin 2` positive witness for Candès noiseless RIP recovery
(`LinearProgramming.IsBasisPursuitMin` and `Matrix.IsL0Min`) together with a `Fin 2 × Fin 3`
collinearity failure witness. -/
theorem exists_rip_recovery_and_nonunique_l0_witness :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : Fin 2 → ℝ),
      A.IsRestrictedIsometry (2 * 1) 0 ∧
      (LinearProgramming.IsBasisPursuitMin A b x ∧
        ∀ y, LinearProgramming.IsBasisPursuitMin A b y → y = x) ∧
      (A.IsL0Min b x ∧ ∀ y, A.IsL0Min b y → y = x)) ∧
    (∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 2 → ℝ) (x y : Fin 3 → ℝ),
      ¬ A.IsRestrictedIsometry (2 * 1) (1 / 2) ∧
      x ≠ y ∧ A.IsL0Min b x ∧ A.IsL0Min b y) := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : Fin 2 → ℝ := ![3, 0]
    let b : Fin 2 → ℝ := A *ᵥ x
    have hRIP : A.IsRestrictedIsometry (2 * 1) 0 :=
      isOrthonormalCols_one.isRestrictedIsometry (2 * 1) le_rfl
    have hxs : vecL0Norm x ≤ 1 :=
      vecL0Norm_le_of_support_subset (S := {0}) fun j hj ↦ by fin_cases j <;> simp_all [x]
    have hrec := hRIP.isBasisPursuitMin_unique_of_lt_sqrt_two_sub_one
      (by have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          linarith) rfl hxs
    exact ⟨A, b, x, hRIP, hrec.1, hrec.2⟩
  · let b : Fin 2 → ℝ := ![1, 0]
    let x : Fin 3 → ℝ := ![1, 0, 0]
    let y : Fin 3 → ℝ := ![0, 0, 1]
    have hnotRIP : ¬ witnessCollinearMatrix.IsRestrictedIsometry (2 * 1) (1 / 2) := by
      intro hRIP
      let v : Fin 3 → ℝ := ![1, 0, -1]
      have hv_sp : IsSparseVec (2 * 1) v :=
        ⟨{0, 2}, by decide, fun j hj ↦ by fin_cases j <;> simp_all [v]⟩
      have hlow := hRIP.lower_bound hv_sp
      have hAv : witnessCollinearMatrix *ᵥ v = 0 := by
        ext i; fin_cases i <;>
          simp [witnessCollinearMatrix, v, mulVec, dotProduct, Fin.sum_univ_three]
      have hv_sq : vecL2NormSq v = 2 := by
        rw [vecL2NormSq_def, Fin.sum_univ_three]
        norm_num [v]
      rw [hAv, vecL2NormSq_zero, hv_sq] at hlow
      norm_num at hlow
    have hmin_ge : ∀ z : Fin 3 → ℝ, witnessCollinearMatrix *ᵥ z = b → 1 ≤ vecL0Norm z :=
      fun z hz ↦ by
        by_contra hlt
        have hz0 : vecL0Norm z = 0 := by omega
        have hzeq : z = 0 := vecL0Norm_eq_zero_iff.mp hz0
        rw [hzeq, mulVec_zero] at hz
        have h0 := congrFun hz 0
        norm_num [b] at h0
    have hx_mul : witnessCollinearMatrix *ᵥ x = b := by
      ext i; fin_cases i <;>
        simp [witnessCollinearMatrix, x, b, mulVec, dotProduct, Fin.sum_univ_three]
    have hy_mul : witnessCollinearMatrix *ᵥ y = b := by
      ext i; fin_cases i <;>
        simp [witnessCollinearMatrix, y, b, mulVec, dotProduct, Fin.sum_univ_three]
    have hx_l0 : vecL0Norm x ≤ 1 :=
      vecL0Norm_le_of_support_subset (S := {0}) fun j hj ↦ by fin_cases j <;> simp_all [x]
    have hy_l0 : vecL0Norm y ≤ 1 :=
      vecL0Norm_le_of_support_subset (S := {2}) fun j hj ↦ by fin_cases j <;> simp_all [y]
    have hxy : x ≠ y := fun h ↦ by
      have h0 := congrFun h 0
      norm_num [x, y] at h0
    exact ⟨witnessCollinearMatrix, b, x, y, hnotRIP, hxy,
      ⟨hx_mul, fun z hz ↦ hx_l0.trans (hmin_ge z hz)⟩,
      ⟨hy_mul, fun z hz ↦ hy_l0.trans (hmin_ge z hz)⟩⟩

/-- Concrete `2 × 3` underdetermined witness satisfying `Matrix.HasPositiveRowSpan` despite a
nontrivial right kernel, paired with a full-row-rank `2 × 3` matrix failing
`Matrix.HasPositiveRowSpan` and NNLS solution uniqueness. -/
theorem exists_hasPositiveRowSpan_and_not_fin2_fin3 :
    (∃ A : Matrix (Fin 2) (Fin 3) ℝ,
      A.HasPositiveRowSpan ∧ (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ A *ᵥ v = 0)) ∧
    (∃ A : Matrix (Fin 2) (Fin 3) ℝ,
      A.rank = 2 ∧ ¬ A.HasPositiveRowSpan ∧
      ∃ x y : EuclideanSpace ℝ (Fin 3), x ≠ y ∧
        NNLS.IsPrimalOptimal A 0 x ∧ NNLS.IsPrimalOptimal A 0 y) := by
  refine ⟨⟨witnessPosRowSpanMatrix, ⟨![1, 0], fun j ↦ ?_⟩,
      ⟨![1, -2, 1], fun h ↦ by have h0 := congrFun h 0; norm_num at h0, by
        ext i; fin_cases i <;>
          simp [witnessPosRowSpanMatrix, mulVec, dotProduct, Fin.sum_univ_three]; norm_num⟩⟩,
      ?_⟩
  · fin_cases j <;>
      simp [witnessPosRowSpanMatrix, mulVec, dotProduct, Fin.sum_univ_two]
  · have hrank : witnessNegRowSpanMatrix.rank = 2 := by
      have hsurj : Function.Surjective witnessNegRowSpanMatrix.mulVecLin := fun b ↦
        ⟨![b 0, 0, b 1], by
          ext i; fin_cases i <;>
            simp [witnessNegRowSpanMatrix, mulVec, dotProduct, Fin.sum_univ_three]⟩
      refine le_antisymm (by simpa using witnessNegRowSpanMatrix.rank_le_card_height) ?_
      rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi]
      decide
    let z : Fin 3 → ℝ := ![1, 1, 0]
    have hz_ne : z ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      norm_num [z] at h0
    have hz_nn : (0 : Fin 3 → ℝ) ≤ z := fun j ↦ by fin_cases j <;> norm_num [z]
    have hz_ker : witnessNegRowSpanMatrix *ᵥ z = 0 := by
      ext i; fin_cases i <;>
        simp [witnessNegRowSpanMatrix, z, mulVec, dotProduct, Fin.sum_univ_three]
    have hnot : ¬ witnessNegRowSpanMatrix.HasPositiveRowSpan := fun hPos ↦
      hz_ne ((hasPositiveRowSpan_iff_forall_nonneg_mulVec_eq_zero _).mp hPos z hz_nn hz_ker)
    let x : EuclideanSpace ℝ (Fin 3) := 0
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 z
    have hxy : x ≠ y := fun h ↦ hz_ne (by
      ext j
      have hj := congrFun (congrArg WithLp.ofLp h) j
      simpa [x, y] using hj.symm)
    have hxOpt : NNLS.IsPrimalOptimal witnessNegRowSpanMatrix 0 x :=
      ⟨(ProperCone.nonnegOrthant (Fin 3)).zero_mem, fun w _ ↦ by
        rw [NNLS.primalObj_def, NNLS.primalObj_def, WithLp.ofLp_zero, mulVec_zero,
          WithLp.toLp_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact mul_nonneg (by positivity) (sq_nonneg _)⟩
    have hyOpt : NNLS.IsPrimalOptimal witnessNegRowSpanMatrix 0 y :=
      ⟨fun j ↦ hz_nn j, fun w _ ↦ by
        rw [NNLS.primalObj_def, NNLS.primalObj_def]
        have hy_ker : witnessNegRowSpanMatrix *ᵥ y.ofLp = 0 := hz_ker
        rw [hy_ker, WithLp.toLp_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact mul_nonneg (by positivity) (sq_nonneg _)⟩
    exact ⟨witnessNegRowSpanMatrix, hrank, hnot, x, y, hxy, hxOpt, hyOpt⟩

end Witnesses

end Matrix
