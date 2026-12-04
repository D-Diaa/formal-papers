module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Analysis.Convex.Majorization
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan

import TauCeti.Analysis.InnerProductSpace.FanDominance
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Matrix Weak Majorization, Ky Fan Dominance, and Majorization Balls

This module develops **weak majorization** (`Matrix.IsWeaklyMajorizedBy`, $A \prec_w B$) for
rectangular and square matrices over an `RCLike` field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$),
defined directly via prefix sums of `LinearMap.singularValues` of `Matrix.toEuclideanLin` and
linked to `TauCeti.IsWeaklyMajorizedBy` and `TauCeti.UnitarilyInvariantSeminorm`:

1. **Definition, preorder, and symmetries**: `Matrix.IsWeaklyMajorizedBy` works across arbitrary
   finite dimensions `(m × n)` and `(m' × n')`, forms a preorder invariant under negation, conjugate
   transposition, and two-sided unitary multiplication, and respects scalar domination.
2. **Singular-value tuple bridge and Fan dominance**: equivalence with
   `TauCeti.IsWeaklyMajorizedBy` on finite zero-padded singular-value tuples, equivalence with
   simultaneous domination across all Ky Fan norms `TauCeti.UnitarilyInvariantSeminorm.kyFan`,
   and Ky Fan dominance for every `TauCeti.UnitarilyInvariantSeminorm`.
3. **Subadditivity and Schatten / operator norm consequences**: Ky Fan sum subadditivity,
   weak-majorization bounds for sums and convex combinations, cross-dimension monotonicity of
   `Matrix.schattenNorm` for `1 ≤ p`, and monotonicity of the Euclidean operator norm.
4. **Majorization balls and variance bodies**: convexity, central symmetry, and closedness of
   matrix majorization balls `{A | A ≺w V}` and linear-slice variance bodies
   `{x : ι → ℝ | (∑ i, (x i : 𝕜) • B i) ≺w V}`.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses separating weak
   majorization from pointwise singular-value dominance, showing strictness (non-antisymmetry), and
   separating operator-norm dominance (`k = 1`) from weak majorization (failure at `k = 2`).

## Main declarations

* `Matrix.IsWeaklyMajorizedBy`, `Matrix.isWeaklyMajorizedBy_def`,
  `Matrix.isWeaklyMajorizedBy_iff`, `Matrix.IsWeaklyMajorizedBy.prefixSum_singularValues_le`,
  `Matrix.IsWeaklyMajorizedBy.kyFanSum_le`, `Matrix.IsWeaklyMajorizedBy.refl`,
  `Matrix.IsWeaklyMajorizedBy.trans`, `Matrix.isWeaklyMajorizedBy_zero_left`,
  `Matrix.isWeaklyMajorizedBy_zero_right_iff`.
* `Matrix.IsWeaklyMajorizedBy.smul`, `Matrix.IsWeaklyMajorizedBy.smul_of_norm_le`,
  `Matrix.isWeaklyMajorizedBy_neg_left_iff`, `Matrix.isWeaklyMajorizedBy_neg_right_iff`,
  `Matrix.IsWeaklyMajorizedBy.neg_left`, `Matrix.IsWeaklyMajorizedBy.neg_right`,
  `Matrix.isWeaklyMajorizedBy_conjTranspose_left_iff`,
  `Matrix.isWeaklyMajorizedBy_conjTranspose_right_iff`,
  `Matrix.IsWeaklyMajorizedBy.conjTranspose_left`,
  `Matrix.IsWeaklyMajorizedBy.conjTranspose_right`,
  `Matrix.isWeaklyMajorizedBy_unitary_mul_left_iff`,
  `Matrix.isWeaklyMajorizedBy_mul_unitary_left_iff`,
  `Matrix.isWeaklyMajorizedBy_unitary_mul_right_iff`,
  `Matrix.isWeaklyMajorizedBy_mul_unitary_right_iff`.
* `Matrix.isWeaklyMajorizedBy_iff_singularValues_tuple`,
  `Matrix.isWeaklyMajorizedBy_iff_singularValues_tuple_same`,
  `Matrix.isWeaklyMajorizedBy_iff_tauCeti`, `Matrix.isWeaklyMajorizedBy_iff_tauCeti_same`,
  `Matrix.isWeaklyMajorizedBy_iff_forall_kyFan`,
  `Matrix.IsWeaklyMajorizedBy.unitarilyInvariantSeminorm_le`,
  `Matrix.isWeaklyMajorizedBy_iff_forall_unitarilyInvariantSeminorm`.
* `Matrix.IsWeaklyMajorizedBy.kyFanSum_add_le`, `Matrix.IsWeaklyMajorizedBy.add_singularValues`,
  `Matrix.IsWeaklyMajorizedBy.add_le_smul`, `Matrix.IsWeaklyMajorizedBy.add_le_two_smul`,
  `Matrix.IsWeaklyMajorizedBy.smul_add_smul`,
  `Matrix.IsWeaklyMajorizedBy.schattenNorm_le`, `Matrix.IsWeaklyMajorizedBy.l2_opNorm_le`.
* `Matrix.convex_setOfPred_isWeaklyMajorizedBy_left`,
  `Matrix.neg_mem_setOfPred_isWeaklyMajorizedBy_left`,
  `Matrix.convex_setOfPred_isWeaklyMajorizedBy_sum_smul`,
  `Matrix.isClosed_setOfPred_isWeaklyMajorizedBy_sum_smul`,
  `Matrix.neg_mem_setOfPred_isWeaklyMajorizedBy_sum_smul`.
* `Matrix.exists_isWeaklyMajorizedBy_not_reverse_fin_two`,
  `Matrix.exists_opNorm_le_not_isWeaklyMajorizedBy_fin_two`.
-/

public section

noncomputable section

open Finset Module
open scoped BigOperators Matrix.Norms.L2Operator ENNReal ComplexOrder MatrixOrder

namespace Matrix

/-! ### Definition, Preorder, and Symmetries -/

section Basic

variable {𝕜 m n m' n' : Type*} [RCLike 𝕜]
  [Fintype m] [Fintype n] [DecidableEq n]
  [Fintype m'] [Fintype n'] [DecidableEq n']

/-- **Matrix weak majorization** ($A \prec_w B$): for every $k \in \mathbb{N}$, the sum of the $k$
largest singular values of `A.toEuclideanLin` is at most the corresponding sum for `B`. Comparing
prefix sums directly supports both square and rectangular matrices across distinct index types. -/
def IsWeaklyMajorizedBy (A : Matrix m n 𝕜) (B : Matrix m' n' 𝕜) : Prop :=
  ∀ k : ℕ,
    ∑ i ∈ Finset.range k, A.toEuclideanLin.singularValues i ≤
      ∑ i ∈ Finset.range k, B.toEuclideanLin.singularValues i

/-- Definitional unfolding of `Matrix.IsWeaklyMajorizedBy`. -/
theorem isWeaklyMajorizedBy_def (A : Matrix m n 𝕜) (B : Matrix m' n' 𝕜) :
    IsWeaklyMajorizedBy A B =
      (∀ k : ℕ,
        ∑ i ∈ Finset.range k, A.toEuclideanLin.singularValues i ≤
          ∑ i ∈ Finset.range k, B.toEuclideanLin.singularValues i) := by
  rfl

/-- Characterization of `Matrix.IsWeaklyMajorizedBy`. -/
theorem isWeaklyMajorizedBy_iff {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} :
    IsWeaklyMajorizedBy A B ↔
      ∀ k : ℕ,
        ∑ i ∈ Finset.range k, A.toEuclideanLin.singularValues i ≤
          ∑ i ∈ Finset.range k, B.toEuclideanLin.singularValues i :=
  Iff.rfl

/-- Extract the prefix sum inequality on singular values from `Matrix.IsWeaklyMajorizedBy`. -/
theorem IsWeaklyMajorizedBy.prefixSum_singularValues_le
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} (h : IsWeaklyMajorizedBy A B) (k : ℕ) :
    ∑ i ∈ Finset.range k, A.toEuclideanLin.singularValues i ≤
      ∑ i ∈ Finset.range k, B.toEuclideanLin.singularValues i :=
  h k

/-- Extract the Ky Fan `k`-sum inequality
`A.toEuclideanLin.kyFanSum k ≤ B.toEuclideanLin.kyFanSum k` from `Matrix.IsWeaklyMajorizedBy`. -/
theorem IsWeaklyMajorizedBy.kyFanSum_le
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} (h : IsWeaklyMajorizedBy A B) (k : ℕ) :
    A.toEuclideanLin.kyFanSum k ≤ B.toEuclideanLin.kyFanSum k := by
  simpa only [LinearMap.kyFanSum_def] using h k

/-- Reflexivity of matrix weak majorization. -/
theorem IsWeaklyMajorizedBy.refl (A : Matrix m n 𝕜) : IsWeaklyMajorizedBy A A :=
  fun _ ↦ le_rfl

/-- Transitivity of matrix weak majorization across arbitrary dimensions. -/
@[trans]
theorem IsWeaklyMajorizedBy.trans
    {m'' n'' : Type*} [Fintype m''] [Fintype n''] [DecidableEq n'']
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} {C : Matrix m'' n'' 𝕜}
    (hAB : IsWeaklyMajorizedBy A B) (hBC : IsWeaklyMajorizedBy B C) :
    IsWeaklyMajorizedBy A C :=
  fun k ↦ (hAB k).trans (hBC k)

/-- The zero matrix is weakly majorized by every matrix. -/
@[simp]
theorem isWeaklyMajorizedBy_zero_left (B : Matrix m' n' 𝕜) :
    IsWeaklyMajorizedBy (0 : Matrix m n 𝕜) B := by
  intro k
  simp only [map_zero, LinearMap.singularValues_zero, Finsupp.coe_zero, Pi.zero_apply,
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun i _ ↦ B.toEuclideanLin.singularValues_nonneg i

/-- Any matrix weakly majorized by the zero matrix is zero. -/
theorem IsWeaklyMajorizedBy.eq_zero_of_zero_right
    {A : Matrix m n 𝕜} (h : IsWeaklyMajorizedBy A (0 : Matrix m' n' 𝕜)) : A = 0 := by
  have h0 : A.toEuclideanLin.singularValues 0 ≤ 0 := by
    simpa [LinearMap.singularValues_zero] using h 1
  have hs0 : A.toEuclideanLin.singularValues 0 = 0 :=
    le_antisymm h0 (A.toEuclideanLin.singularValues_nonneg 0)
  have hall : A.toEuclideanLin.singularValues = 0 := by
    ext i
    exact le_antisymm
      ((A.toEuclideanLin.singularValues_antitone (Nat.zero_le i)).trans_eq hs0)
      (A.toEuclideanLin.singularValues_nonneg i)
  exact toEuclideanLin.map_eq_zero_iff.mp (A.toEuclideanLin.singularValues_eq_zero_iff.mp hall)

/-- A matrix is weakly majorized by `0` if and only if it is `0`. -/
@[simp]
theorem isWeaklyMajorizedBy_zero_right_iff {A : Matrix m n 𝕜} :
    IsWeaklyMajorizedBy A (0 : Matrix m' n' 𝕜) ↔ A = 0 :=
  ⟨fun h ↦ h.eq_zero_of_zero_right, fun h ↦ h ▸ isWeaklyMajorizedBy_zero_left 0⟩

/-- Scalar multiplication by `c : 𝕜` preserves matrix weak majorization. -/
theorem IsWeaklyMajorizedBy.smul {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜}
    (h : IsWeaklyMajorizedBy A B) (c : 𝕜) :
    IsWeaklyMajorizedBy (c • A) (c • B) := by
  intro k
  simp only [map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h k) (norm_nonneg c)

/-- Weak majorization is preserved under scalar multiplication with dominated scalar norms. -/
theorem IsWeaklyMajorizedBy.smul_of_norm_le {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜}
    (h : IsWeaklyMajorizedBy A B) {a b : 𝕜} (hab : ‖a‖ ≤ ‖b‖) :
    IsWeaklyMajorizedBy (a • A) (b • B) := by
  intro k
  simp only [map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  exact mul_le_mul hab (h k)
    (Finset.sum_nonneg fun i _ ↦ A.toEuclideanLin.singularValues_nonneg i) (norm_nonneg b)

private lemma singularValues_neg_toEuclideanLin (A : Matrix m n 𝕜) :
    (-A).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  rw [map_neg, ← neg_one_smul 𝕜 A.toEuclideanLin, LinearMap.singularValues_smul, norm_neg,
    norm_one, one_smul]

/-- Negating the left matrix leaves `IsWeaklyMajorizedBy` unchanged. -/
@[simp]
theorem isWeaklyMajorizedBy_neg_left_iff {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} :
    IsWeaklyMajorizedBy (-A) B ↔ IsWeaklyMajorizedBy A B := by
  simp only [isWeaklyMajorizedBy_iff, singularValues_neg_toEuclideanLin]

/-- Negating the right matrix leaves `IsWeaklyMajorizedBy` unchanged. -/
@[simp]
theorem isWeaklyMajorizedBy_neg_right_iff {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} :
    IsWeaklyMajorizedBy A (-B) ↔ IsWeaklyMajorizedBy A B := by
  simp only [isWeaklyMajorizedBy_iff, singularValues_neg_toEuclideanLin]

/-- Negating the left matrix preserves `IsWeaklyMajorizedBy`. -/
theorem IsWeaklyMajorizedBy.neg_left {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜}
    (h : IsWeaklyMajorizedBy A B) : IsWeaklyMajorizedBy (-A) B :=
  isWeaklyMajorizedBy_neg_left_iff.mpr h

/-- Negating the right matrix preserves `IsWeaklyMajorizedBy`. -/
theorem IsWeaklyMajorizedBy.neg_right {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜}
    (h : IsWeaklyMajorizedBy A B) : IsWeaklyMajorizedBy A (-B) :=
  isWeaklyMajorizedBy_neg_right_iff.mpr h

/-- Conjugate transposition on the left leaves `IsWeaklyMajorizedBy` unchanged. -/
@[simp]
theorem isWeaklyMajorizedBy_conjTranspose_left_iff [DecidableEq m]
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} :
    IsWeaklyMajorizedBy Aᴴ B ↔ IsWeaklyMajorizedBy A B := by
  simp only [isWeaklyMajorizedBy_iff, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

/-- Conjugate transposition on the right leaves `IsWeaklyMajorizedBy` unchanged. -/
@[simp]
theorem isWeaklyMajorizedBy_conjTranspose_right_iff [DecidableEq m']
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} :
    IsWeaklyMajorizedBy A Bᴴ ↔ IsWeaklyMajorizedBy A B := by
  simp only [isWeaklyMajorizedBy_iff, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

/-- Conjugate transposition on the left preserves `IsWeaklyMajorizedBy`. -/
theorem IsWeaklyMajorizedBy.conjTranspose_left [DecidableEq m]
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜}
    (h : IsWeaklyMajorizedBy A B) : IsWeaklyMajorizedBy Aᴴ B :=
  isWeaklyMajorizedBy_conjTranspose_left_iff.mpr h

/-- Conjugate transposition on the right preserves `IsWeaklyMajorizedBy`. -/
theorem IsWeaklyMajorizedBy.conjTranspose_right [DecidableEq m']
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜}
    (h : IsWeaklyMajorizedBy A B) : IsWeaklyMajorizedBy A Bᴴ :=
  isWeaklyMajorizedBy_conjTranspose_right_iff.mpr h

/-- Left multiplication of the left argument by a unitary matrix preserves weak majorization. -/
@[simp]
theorem isWeaklyMajorizedBy_unitary_mul_left_iff [DecidableEq m]
    (U : unitaryGroup m 𝕜) {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} :
    IsWeaklyMajorizedBy ((U : Matrix m m 𝕜) * A) B ↔ IsWeaklyMajorizedBy A B := by
  classical
  simp only [isWeaklyMajorizedBy_iff, singularValues_toEuclideanLin_unitary_mul]

/-- Right multiplication of the left argument by a unitary matrix preserves weak majorization. -/
@[simp]
theorem isWeaklyMajorizedBy_mul_unitary_left_iff
    {A : Matrix m n 𝕜} (U : unitaryGroup n 𝕜) {B : Matrix m' n' 𝕜} :
    IsWeaklyMajorizedBy (A * (U : Matrix n n 𝕜)) B ↔ IsWeaklyMajorizedBy A B := by
  simp only [isWeaklyMajorizedBy_iff, singularValues_toEuclideanLin_mul_unitary]

/-- Left multiplication of the right argument by a unitary matrix preserves weak majorization. -/
@[simp]
theorem isWeaklyMajorizedBy_unitary_mul_right_iff [DecidableEq m']
    {A : Matrix m n 𝕜} (U : unitaryGroup m' 𝕜) {B : Matrix m' n' 𝕜} :
    IsWeaklyMajorizedBy A ((U : Matrix m' m' 𝕜) * B) ↔ IsWeaklyMajorizedBy A B := by
  classical
  simp only [isWeaklyMajorizedBy_iff, singularValues_toEuclideanLin_unitary_mul]

/-- Right multiplication of the right argument by a unitary matrix preserves weak majorization. -/
@[simp]
theorem isWeaklyMajorizedBy_mul_unitary_right_iff
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} (U : unitaryGroup n' 𝕜) :
    IsWeaklyMajorizedBy A (B * (U : Matrix n' n' 𝕜)) ↔ IsWeaklyMajorizedBy A B := by
  simp only [isWeaklyMajorizedBy_iff, singularValues_toEuclideanLin_mul_unitary]

end Basic

/-! ### Singular-Value Tuple Bridge, Ky Fan Norms, and Fan Dominance -/

section FanDominance

variable {𝕜 m n m' n' : Type*} [RCLike 𝕜]
  [Fintype m] [Fintype n] [DecidableEq n]
  [Fintype m'] [Fintype n'] [DecidableEq n']

private lemma singularValues_toEuclideanLin_eq_zero_of_min_le
    (A : Matrix m n 𝕜) {i : ℕ} (hi : min (Fintype.card m) (Fintype.card n) ≤ i) :
    A.toEuclideanLin.singularValues i = 0 := by
  rcases le_or_gt (Fintype.card m) (Fintype.card n) with hmn | hnm
  · have him : Fintype.card m ≤ i := (min_eq_left hmn).symm ▸ hi
    exact A.toEuclideanLin.singularValues_of_finrank_le_right (by rwa [finrank_euclideanSpace])
  · have hin : Fintype.card n ≤ i := (min_eq_right hnm.le).symm ▸ hi
    exact A.toEuclideanLin.singularValues_of_finrank_le (by rwa [finrank_euclideanSpace])

private lemma sum_range_singularValues_eq_sum_min
    (A : Matrix m n 𝕜) {r : ℕ} (hr : min (Fintype.card m) (Fintype.card n) ≤ r) (k : ℕ) :
    ∑ i ∈ Finset.range (min k r), A.toEuclideanLin.singularValues i =
      ∑ i ∈ Finset.range k, A.toEuclideanLin.singularValues i := by
  rcases le_or_gt k r with hkr | hrk
  · rw [min_eq_left hkr]
  · rw [min_eq_right hrk.le]
    refine Finset.sum_subset (Finset.range_subset_range.mpr hrk.le) fun i hik hi ↦ ?_
    simp only [Finset.mem_range, not_lt] at hik hi
    exact singularValues_toEuclideanLin_eq_zero_of_min_le A (hr.trans hi)

/-- Equivalence between `Matrix.IsWeaklyMajorizedBy A B` and weak majorization on `Fin r` tuples
of singular values whenever `r` dominates the matrix ranks `min (Fintype.card m) (Fintype.card n)`
and `min (Fintype.card m') (Fintype.card n')`. -/
theorem isWeaklyMajorizedBy_iff_singularValues_tuple {r : ℕ}
    (hr : min (Fintype.card m) (Fintype.card n) ≤ r)
    (hr' : min (Fintype.card m') (Fintype.card n') ≤ r)
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} :
    IsWeaklyMajorizedBy A B ↔
      TauCeti.IsWeaklyMajorizedBy
        (fun i : Fin r ↦ A.toEuclideanLin.singularValues i)
        (fun i : Fin r ↦ B.toEuclideanLin.singularValues i) := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ A.toEuclideanLin.singularValues_antitone hij,
      fun i j hij ↦ B.toEuclideanLin.singularValues_antitone hij,
      fun i ↦ A.toEuclideanLin.singularValues_nonneg i,
      fun i ↦ B.toEuclideanLin.singularValues_nonneg i, fun k ↦ ?_⟩
    rw [TauCeti.prefixSum_eq_sum_range, TauCeti.prefixSum_eq_sum_range,
      sum_range_singularValues_eq_sum_min A hr k, sum_range_singularValues_eq_sum_min B hr' k]
    exact h k
  · intro h k
    have hk := h.prefixSum_le k
    rw [TauCeti.prefixSum_eq_sum_range, TauCeti.prefixSum_eq_sum_range,
      sum_range_singularValues_eq_sum_min A hr k,
      sum_range_singularValues_eq_sum_min B hr' k] at hk
    exact hk

/-- Same-dimension equivalence between `Matrix.IsWeaklyMajorizedBy A B` and weak majorization on
`Fin (Fintype.card n)` singular-value tuples. -/
theorem isWeaklyMajorizedBy_iff_singularValues_tuple_same {A B : Matrix m n 𝕜} :
    IsWeaklyMajorizedBy A B ↔
      TauCeti.IsWeaklyMajorizedBy
        (fun i : Fin (Fintype.card n) ↦ A.toEuclideanLin.singularValues i)
        (fun i : Fin (Fintype.card n) ↦ B.toEuclideanLin.singularValues i) :=
  isWeaklyMajorizedBy_iff_singularValues_tuple (min_le_right _ _) (min_le_right _ _)

/-- Backwards-compatible alias for `Matrix.isWeaklyMajorizedBy_iff_singularValues_tuple`. -/
theorem isWeaklyMajorizedBy_iff_tauCeti {r : ℕ}
    (hr : min (Fintype.card m) (Fintype.card n) ≤ r)
    (hr' : min (Fintype.card m') (Fintype.card n') ≤ r)
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} :
    IsWeaklyMajorizedBy A B ↔
      TauCeti.IsWeaklyMajorizedBy
        (fun i : Fin r ↦ A.toEuclideanLin.singularValues i)
        (fun i : Fin r ↦ B.toEuclideanLin.singularValues i) :=
  isWeaklyMajorizedBy_iff_singularValues_tuple hr hr'

/-- Backwards-compatible alias for `Matrix.isWeaklyMajorizedBy_iff_singularValues_tuple_same`. -/
theorem isWeaklyMajorizedBy_iff_tauCeti_same {A B : Matrix m n 𝕜} :
    IsWeaklyMajorizedBy A B ↔
      TauCeti.IsWeaklyMajorizedBy
        (fun i : Fin (Fintype.card n) ↦ A.toEuclideanLin.singularValues i)
        (fun i : Fin (Fintype.card n) ↦ B.toEuclideanLin.singularValues i) :=
  isWeaklyMajorizedBy_iff_singularValues_tuple_same

/-- **Ky Fan norm characterization of weak majorization**: `A ≺_w B` holds if and only if every Ky
Fan `k`-norm of `A.toEuclideanLin` is at most that of `B.toEuclideanLin`. -/
theorem isWeaklyMajorizedBy_iff_forall_kyFan {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} :
    IsWeaklyMajorizedBy A B ↔
      ∀ k : ℕ,
        TauCeti.UnitarilyInvariantSeminorm.kyFan
          𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) k A.toEuclideanLin ≤
          TauCeti.UnitarilyInvariantSeminorm.kyFan
            𝕜 (EuclideanSpace 𝕜 n') (EuclideanSpace 𝕜 m') k B.toEuclideanLin := by
  simp only [TauCeti.UnitarilyInvariantSeminorm.kyFan_apply, LinearMap.kyFanSum_def,
    isWeaklyMajorizedBy_iff]

/-- **Fan dominance for matrices**: if `A ≺_w B` for same-size matrices `A, B : Matrix m n 𝕜`, then
`N A.toEuclideanLin ≤ N B.toEuclideanLin` for every unitarily invariant seminorm `N`. -/
theorem IsWeaklyMajorizedBy.unitarilyInvariantSeminorm_le
    {A B : Matrix m n 𝕜} (h : IsWeaklyMajorizedBy A B)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)) :
    N A.toEuclideanLin ≤ N B.toEuclideanLin :=
  N.map_le_of_kyFanSum_le fun k ↦ h.kyFanSum_le k

/-- **Fan dominance equivalence**: two same-size matrices satisfy `A ≺_w B` if and only if
`N A.toEuclideanLin ≤ N B.toEuclideanLin` for every unitarily invariant seminorm `N`. -/
theorem isWeaklyMajorizedBy_iff_forall_unitarilyInvariantSeminorm {A B : Matrix m n 𝕜} :
    IsWeaklyMajorizedBy A B ↔
      ∀ N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m),
        N A.toEuclideanLin ≤ N B.toEuclideanLin :=
  ⟨fun h N ↦ h.unitarilyInvariantSeminorm_le N, fun h ↦
    isWeaklyMajorizedBy_iff_forall_kyFan.mpr fun k ↦
      h (TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) k)⟩

end FanDominance

/-! ### Subadditivity, Schatten Norms, and Operator Norm -/

section SubadditivityAndNorms

variable {𝕜 m n m₁ n₁ m₂ n₂ m' n' : Type*} [RCLike 𝕜]
  [Fintype m] [Fintype n] [DecidableEq n]
  [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
  [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
  [Fintype m'] [Fintype n'] [DecidableEq n']

/-- Ky Fan sum triangle inequality under weak majorization: if `A₁ ≺_w B₁` and `A₂ ≺_w B₂`, then
every Ky Fan `k`-sum of `A₁ + A₂` is at most the sum of those of `B₁` and `B₂`. -/
theorem IsWeaklyMajorizedBy.kyFanSum_add_le
    {A₁ A₂ : Matrix m n 𝕜} {B₁ : Matrix m₁ n₁ 𝕜} {B₂ : Matrix m₂ n₂ 𝕜}
    (h₁ : IsWeaklyMajorizedBy A₁ B₁) (h₂ : IsWeaklyMajorizedBy A₂ B₂) (k : ℕ) :
    (A₁ + A₂).toEuclideanLin.kyFanSum k ≤
      B₁.toEuclideanLin.kyFanSum k + B₂.toEuclideanLin.kyFanSum k := by
  rw [map_add]
  exact (LinearMap.kyFanSum_add_le A₁.toEuclideanLin A₂.toEuclideanLin k).trans
    (add_le_add (h₁.kyFanSum_le k) (h₂.kyFanSum_le k))

/-- Singular-value tuple subadditivity under weak majorization: if `A₁ ≺_w B₁` and `A₂ ≺_w B₂`,
then the singular values of `A₁ + A₂` are weakly majorized by the coordinatewise sum of the
singular values of `B₁` and `B₂`. -/
theorem IsWeaklyMajorizedBy.add_singularValues
    {A₁ A₂ : Matrix m n 𝕜} {B₁ : Matrix m₁ n₁ 𝕜} {B₂ : Matrix m₂ n₂ 𝕜}
    (h₁ : IsWeaklyMajorizedBy A₁ B₁) (h₂ : IsWeaklyMajorizedBy A₂ B₂) (r : ℕ) :
    TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin r ↦ (A₁ + A₂).toEuclideanLin.singularValues i)
      (fun i : Fin r ↦
        B₁.toEuclideanLin.singularValues i + B₂.toEuclideanLin.singularValues i) := by
  refine ⟨fun _ _ hij ↦ (A₁ + A₂).toEuclideanLin.singularValues_antitone hij,
    fun _ _ hij ↦ add_le_add
      (B₁.toEuclideanLin.singularValues_antitone hij)
      (B₂.toEuclideanLin.singularValues_antitone hij),
    fun _ ↦ (A₁ + A₂).toEuclideanLin.singularValues_nonneg _,
    fun _ ↦ add_nonneg (B₁.toEuclideanLin.singularValues_nonneg _)
      (B₂.toEuclideanLin.singularValues_nonneg _), fun k ↦ ?_⟩
  rw [TauCeti.prefixSum_eq_sum_range k (fun i ↦ (A₁ + A₂).toEuclideanLin.singularValues i),
    TauCeti.prefixSum_eq_sum_range k
      (fun i ↦ B₁.toEuclideanLin.singularValues i + B₂.toEuclideanLin.singularValues i),
    Finset.sum_add_distrib]
  simpa only [LinearMap.kyFanSum_def] using h₁.kyFanSum_add_le h₂ (min k r)

/-- If `A₁ ≺_w (c₁ : 𝕜) • B` and `A₂ ≺_w (c₂ : 𝕜) • B` with `0 ≤ c₁, c₂`, then
`A₁ + A₂ ≺_w ((c₁ + c₂ : ℝ) : 𝕜) • B`. -/
theorem IsWeaklyMajorizedBy.add_le_smul
    {A₁ A₂ : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : IsWeaklyMajorizedBy A₁ ((c₁ : 𝕜) • B))
    (h₂ : IsWeaklyMajorizedBy A₂ ((c₂ : 𝕜) • B)) :
    IsWeaklyMajorizedBy (A₁ + A₂) (((c₁ + c₂ : ℝ) : 𝕜) • B) := by
  intro k
  have hsum := h₁.kyFanSum_add_le h₂ k
  simp only [LinearMap.kyFanSum_def, map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply,
    smul_eq_mul, ← Finset.mul_sum, RCLike.norm_ofReal, abs_of_nonneg hc₁, abs_of_nonneg hc₂,
    abs_of_nonneg (add_nonneg hc₁ hc₂)] at hsum ⊢
  linarith

/-- If `A₁ ≺_w B` and `A₂ ≺_w B`, then `A₁ + A₂ ≺_w (2 : 𝕜) • B`. -/
theorem IsWeaklyMajorizedBy.add_le_two_smul
    {A₁ A₂ : Matrix m n 𝕜} {B : Matrix m' n' 𝕜}
    (h₁ : IsWeaklyMajorizedBy A₁ B) (h₂ : IsWeaklyMajorizedBy A₂ B) :
    IsWeaklyMajorizedBy (A₁ + A₂) ((2 : 𝕜) • B) := by
  have h₁' : IsWeaklyMajorizedBy A₁ (((1 : ℝ) : 𝕜) • B) := by
    rwa [RCLike.ofReal_one, one_smul]
  have h₂' : IsWeaklyMajorizedBy A₂ (((1 : ℝ) : 𝕜) • B) := by
    rwa [RCLike.ofReal_one, one_smul]
  have h := IsWeaklyMajorizedBy.add_le_smul zero_le_one zero_le_one h₁' h₂'
  rwa [one_add_one_eq_two, RCLike.ofReal_ofNat] at h

/-- Linear combinations in a majorization ball: if `A₁ ≺_w B`, `A₂ ≺_w B`, and `‖a‖ + ‖b‖ ≤ c`
with `c : ℝ`, then `a • A₁ + b • A₂ ≺_w (c : 𝕜) • B`. In particular, for `0 ≤ a, b` with
`a + b = 1`, `(a : 𝕜) • A₁ + (b : 𝕜) • A₂ ≺_w B`. -/
theorem IsWeaklyMajorizedBy.smul_add_smul
    {A₁ A₂ : Matrix m n 𝕜} {B : Matrix m' n' 𝕜}
    (h₁ : IsWeaklyMajorizedBy A₁ B) (h₂ : IsWeaklyMajorizedBy A₂ B)
    {a b : 𝕜} {c : ℝ} (hcab : ‖a‖ + ‖b‖ ≤ c) :
    IsWeaklyMajorizedBy (a • A₁ + b • A₂) ((c : 𝕜) • B) := by
  have ha : IsWeaklyMajorizedBy (a • A₁) ((‖a‖ : 𝕜) • B) :=
    h₁.smul_of_norm_le (by simp only [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg a), le_rfl])
  have hb : IsWeaklyMajorizedBy (b • A₂) ((‖b‖ : 𝕜) • B) :=
    h₂.smul_of_norm_le (by simp only [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg b), le_rfl])
  have hsum := ha.add_le_smul (norm_nonneg a) (norm_nonneg b) hb
  refine hsum.trans (isWeaklyMajorizedBy_iff.mpr fun k ↦ ?_)
  simp only [map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, RCLike.norm_ofReal,
    abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)),
    abs_of_nonneg ((add_nonneg (norm_nonneg a) (norm_nonneg b)).trans hcab)]
  exact mul_le_mul_of_nonneg_right hcab
    (Finset.sum_nonneg fun i _ ↦ B.toEuclideanLin.singularValues_nonneg i)

private lemma normSeminorm_piLp_singularValues_eq_schattenNorm
    {m₀ n₀ : Type*} [Fintype m₀] [Fintype n₀] [DecidableEq n₀]
    (X : Matrix m₀ n₀ 𝕜) {r : ℕ} (hcard : Fintype.card n₀ ≤ r)
    {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ((normSeminorm ℝ (PiLp (ENNReal.ofReal p) fun _ : Fin r ↦ ℝ)).comp
      (WithLp.linearEquiv (ENNReal.ofReal p) ℝ (Fin r → ℝ)).symm.toLinearMap)
      (fun i : Fin r ↦ X.toEuclideanLin.singularValues i) = schattenNorm p X := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hpe_pos : 0 < (ENNReal.ofReal p).toReal := hp_toReal.symm ▸ hp_pos
  rw [Seminorm.comp_apply, coe_normSeminorm, LinearEquiv.coe_coe,
    WithLp.coe_symm_linearEquiv, PiLp.norm_eq_sum hpe_pos, hp_toReal, schattenNorm_def]
  congr 1
  trans ∑ i : Fin r, X.toEuclideanLin.singularValues i ^ p
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ‖X.toEuclideanLin.singularValues x‖ ^ p = X.toEuclideanLin.singularValues x ^ p
    rw [Real.norm_of_nonneg (X.toEuclideanLin.singularValues_nonneg x)]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ X.toEuclideanLin.singularValues j ^ p),
    Fin.sum_univ_eq_sum_range (fun j ↦ X.toEuclideanLin.singularValues j ^ p)]
  refine (Finset.sum_subset (f := fun j ↦ X.toEuclideanLin.singularValues j ^ p)
    (Finset.range_subset_range.mpr hcard) fun i _ hi₂ ↦ ?_).symm
  simp only [Finset.mem_range, not_lt] at hi₂
  rw [X.toEuclideanLin.singularValues_of_finrank_le (by rwa [finrank_euclideanSpace]),
    Real.zero_rpow hp_pos.ne']

/-- **Cross-dimension monotonicity of Schatten norms under weak majorization**: for any `1 ≤ p`,
`A ≺_w B` implies `Matrix.schattenNorm p A ≤ Matrix.schattenNorm p B`. -/
theorem IsWeaklyMajorizedBy.schattenNorm_le
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} (h : IsWeaklyMajorizedBy A B)
    {p : ℝ} (hp : 1 ≤ p) :
    schattenNorm p A ≤ schattenNorm p B := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have htau : TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin (max (Fintype.card n) (Fintype.card n')) ↦
        A.toEuclideanLin.singularValues i)
      (fun i : Fin (max (Fintype.card n) (Fintype.card n')) ↦
        B.toEuclideanLin.singularValues i) :=
    (isWeaklyMajorizedBy_iff_singularValues_tuple
      ((min_le_right _ _).trans (le_max_left _ _))
      ((min_le_right _ _).trans (le_max_right _ _))).mp h
  have hle := htau.apply_le
    (Seminorm.isSymmetricGauge_piLp (ι := Fin (max (Fintype.card n) (Fintype.card n')))
      (ENNReal.ofReal p))
  rwa [normSeminorm_piLp_singularValues_eq_schattenNorm A (le_max_left _ _) hp,
    normSeminorm_piLp_singularValues_eq_schattenNorm B (le_max_right _ _) hp] at hle

/-- **Cross-dimension monotonicity of the Euclidean operator norm under weak majorization**:
`A ≺_w B` implies `‖A‖ ≤ ‖B‖`. -/
theorem IsWeaklyMajorizedBy.l2_opNorm_le
    {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} (h : IsWeaklyMajorizedBy A B) :
    ‖A‖ ≤ ‖B‖ := by
  have h1 := h 1
  simp only [Finset.range_one, Finset.sum_singleton] at h1
  simpa only [l2_opNorm_def, LinearEquiv.trans_apply,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero] using h1

end SubadditivityAndNorms

/-! ### Majorization Balls and Variance Bodies -/

section MajorizationBodies

variable {𝕜 m n m' n' ι : Type*} [RCLike 𝕜]
  [Fintype m] [Fintype n] [DecidableEq n]
  [Fintype m'] [Fintype n'] [DecidableEq n']

/-- Any matrix weak-majorization ball `{A : Matrix m n 𝕜 | IsWeaklyMajorizedBy A V}` is convex. -/
theorem convex_setOfPred_isWeaklyMajorizedBy_left (V : Matrix m' n' 𝕜) :
    Convex ℝ {A : Matrix m n 𝕜 | IsWeaklyMajorizedBy A V} := by
  intro A₁ hA₁ A₂ hA₂ a b ha hb hab
  have hsmul := IsWeaklyMajorizedBy.smul_add_smul hA₁ hA₂
    (a := (a : 𝕜)) (b := (b : 𝕜)) (c := 1)
    (by simp only [RCLike.norm_ofReal, abs_of_nonneg ha, abs_of_nonneg hb, hab, le_rfl])
  rw [RCLike.ofReal_one, one_smul] at hsmul
  rw [Set.mem_ofPred_eq, RCLike.real_smul_eq_coe_smul (K := 𝕜),
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact hsmul

/-- Any matrix weak-majorization ball `{A : Matrix m n 𝕜 | IsWeaklyMajorizedBy A V}` is centrally
symmetric (`A ∈ S → -A ∈ S`). -/
theorem neg_mem_setOfPred_isWeaklyMajorizedBy_left {V : Matrix m' n' 𝕜}
    {A : Matrix m n 𝕜} (hA : A ∈ {X : Matrix m n 𝕜 | IsWeaklyMajorizedBy X V}) :
    -A ∈ {X : Matrix m n 𝕜 | IsWeaklyMajorizedBy X V} :=
  IsWeaklyMajorizedBy.neg_left hA

/-- For any family `B : ι → Matrix m n 𝕜` (`[Fintype ι]`) and dominating matrix
`V : Matrix m' n' 𝕜`, the variance body
`{x : ι → ℝ | IsWeaklyMajorizedBy (∑ i, (x i : 𝕜) • B i) V}` is convex. -/
theorem convex_setOfPred_isWeaklyMajorizedBy_sum_smul [Fintype ι]
    (B : ι → Matrix m n 𝕜) (V : Matrix m' n' 𝕜) :
    Convex ℝ {x : ι → ℝ | IsWeaklyMajorizedBy (∑ i, (x i : 𝕜) • B i) V} := by
  intro x hx y hy a b ha hb hab
  change IsWeaklyMajorizedBy (∑ i, ((a * x i + b * y i : ℝ) : 𝕜) • B i) V
  have hlin : ∑ i : ι, ((a * x i + b * y i : ℝ) : 𝕜) • B i =
      (a : 𝕜) • (∑ i, (x i : 𝕜) • B i) + (b : 𝕜) • (∑ i, (y i : 𝕜) • B i) := by
    simp only [Finset.smul_sum, smul_smul, RCLike.ofReal_add, RCLike.ofReal_mul, add_smul,
      Finset.sum_add_distrib]
  rw [hlin]
  have hconv := (convex_setOfPred_isWeaklyMajorizedBy_left V) hx hy ha hb hab
  rwa [Set.mem_ofPred_eq, RCLike.real_smul_eq_coe_smul (K := 𝕜),
    RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hconv

/-- Central symmetry of the variance body
`{x : ι → ℝ | IsWeaklyMajorizedBy (∑ i, (x i : 𝕜) • B i) V}` (`x ∈ S → -x ∈ S`). -/
theorem neg_mem_setOfPred_isWeaklyMajorizedBy_sum_smul [Fintype ι]
    {B : ι → Matrix m n 𝕜} {V : Matrix m' n' 𝕜}
    {x : ι → ℝ} (hx : x ∈ {y : ι → ℝ | IsWeaklyMajorizedBy (∑ i, (y i : 𝕜) • B i) V}) :
    -x ∈ {y : ι → ℝ | IsWeaklyMajorizedBy (∑ i, (y i : 𝕜) • B i) V} := by
  change IsWeaklyMajorizedBy (∑ i, ((-x i : ℝ) : 𝕜) • B i) V
  have hneg : ∑ i : ι, ((-x i : ℝ) : 𝕜) • B i = -∑ i, (x i : 𝕜) • B i := by
    simp only [RCLike.ofReal_neg, neg_smul, Finset.sum_neg_distrib]
  rw [hneg]
  exact IsWeaklyMajorizedBy.neg_left hx

/-- Closedness of the variance body
`{x : ι → ℝ | IsWeaklyMajorizedBy (∑ i, (x i : 𝕜) • B i) V}` in `ι → ℝ`. -/
theorem isClosed_setOfPred_isWeaklyMajorizedBy_sum_smul [Fintype ι]
    (B : ι → Matrix m n 𝕜) (V : Matrix m' n' 𝕜) :
    IsClosed {x : ι → ℝ | IsWeaklyMajorizedBy (∑ i, (x i : 𝕜) • B i) V} := by
  have heq : {x : ι → ℝ | IsWeaklyMajorizedBy (∑ i, (x i : 𝕜) • B i) V} =
      ⋂ k : ℕ, {x : ι → ℝ |
        (∑ i, (x i : 𝕜) • B i).toEuclideanLin.kyFanSum k ≤ V.toEuclideanLin.kyFanSum k} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, isWeaklyMajorizedBy_iff, LinearMap.kyFanSum_def]
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
  let T : (ι → ℝ) → EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m :=
    fun x ↦ (∑ i, (x i : 𝕜) • B i).toEuclideanLin
  let C : ℝ := (k : ℝ) * ∑ i : ι, ‖LinearMap.toContinuousLinearMap (B i).toEuclideanLin‖
  have hC_nn : 0 ≤ C := mul_nonneg (Nat.cast_nonneg k) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hLip : ∀ x y : ι → ℝ, |(T x).kyFanSum k - (T y).kyFanSum k| ≤ C * dist x y := by
    intro x y
    have hTsub : LinearMap.toContinuousLinearMap (T x - T y) =
        ∑ i : ι, ((x i - y i : ℝ) : 𝕜) •
          LinearMap.toContinuousLinearMap (B i).toEuclideanLin := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [LinearMap.coe_toContinuousLinearMap', T, map_sum, map_smul,
        sum_apply, smul_apply, ← Finset.sum_sub_distrib, ← sub_smul, RCLike.ofReal_sub]
    have hnorm_sub : ‖LinearMap.toContinuousLinearMap (T x - T y)‖ ≤
        (∑ i : ι, ‖LinearMap.toContinuousLinearMap (B i).toEuclideanLin‖) * dist x y := by
      calc ‖LinearMap.toContinuousLinearMap (T x - T y)‖
          ≤ ∑ i : ι,
              ‖((x i - y i : ℝ) : 𝕜) • LinearMap.toContinuousLinearMap (B i).toEuclideanLin‖ := by
            rw [hTsub]; exact norm_sum_le _ _
        _ = ∑ i : ι, |x i - y i| * ‖LinearMap.toContinuousLinearMap (B i).toEuclideanLin‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, RCLike.norm_ofReal]
        _ ≤ ∑ i : ι, dist x y * ‖LinearMap.toContinuousLinearMap (B i).toEuclideanLin‖ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [← Real.dist_eq]
            exact dist_le_pi_dist x y i
        _ = (∑ i : ι, ‖LinearMap.toContinuousLinearMap (B i).toEuclideanLin‖) * dist x y := by
            rw [← Finset.mul_sum, mul_comm]
    calc |(T x).kyFanSum k - (T y).kyFanSum k|
        = |∑ j ∈ Finset.range k, ((T x).singularValues j - (T y).singularValues j)| := by
          simp only [LinearMap.kyFanSum_def, Finset.sum_sub_distrib]
      _ ≤ ∑ j ∈ Finset.range k, |(T x).singularValues j - (T y).singularValues j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, ‖LinearMap.toContinuousLinearMap (T x - T y)‖ :=
          Finset.sum_le_sum fun j _ ↦
            LinearMap.abs_singularValues_sub_singularValues_le (T x) (T y) j
      _ = (k : ℝ) * ‖LinearMap.toContinuousLinearMap (T x - T y)‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * dist x y := by
          dsimp only [C]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hnorm_sub (Nat.cast_nonneg k)
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  calc |(T y).kyFanSum k - (T x).kyFanSum k|
      ≤ C * dist y x := hLip y x
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hy.le hC_nn
    _ = (C / (C + 1)) * ε := by ring
    _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hε
    _ = ε := one_mul ε

end MajorizationBodies

/-! ### Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma posSemidef_diagonal_ofReal_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagonal ![((a : ℝ) : 𝕜), ((b : ℝ) : 𝕜)]).PosSemidef :=
  posSemidef_diagonal_iff.mpr fun i ↦ by
    fin_cases i
    · exact RCLike.nonneg_iff.mpr ⟨by simpa using ha, by simp⟩
    · exact RCLike.nonneg_iff.mpr ⟨by simpa using hb, by simp⟩

private lemma singularValues_diagonal_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    let M : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((a : ℝ) : 𝕜), ((b : ℝ) : 𝕜)]
    M.toEuclideanLin.singularValues 0 = a ∧ M.toEuclideanLin.singularValues 1 = b := by
  intro M
  have hM_psd : M.PosSemidef := posSemidef_diagonal_ofReal_fin_two ha hb
  have hs0 : M.toEuclideanLin.singularValues 0 = a := by
    rw [← M.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero,
      ← LinearEquiv.trans_apply, ← l2_opNorm_def M, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg ha).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [abs_of_nonneg, ha, hb, hba]
    · simpa [abs_of_nonneg ha] using norm_le_pi_norm ![((a : ℝ) : 𝕜), ((b : ℝ) : 𝕜)] 0
  have hsum : M.toEuclideanLin.singularValues 0 + M.toEuclideanLin.singularValues 1 = a + b := by
    have h1 := schattenNorm_one M
    have h2 : schattenNorm 1 M = RCLike.re (CFC.abs M).trace := by
      rw [schattenNorm_eq_re_trace_rpow]; simp [CFC.rpow_one]
    rw [h1, Fin.sum_univ_eq_sum_range, Fintype.card_fin, Finset.sum_range_succ,
      Finset.sum_range_one] at h2
    rw [abs_of_posSemidef hM_psd] at h2
    simpa [M, Matrix.trace, Fin.sum_univ_two] using h2
  exact ⟨hs0, by linarith⟩

private lemma isWeaklyMajorizedBy_fin_two_of_singularValues
    {A B : Matrix (Fin 2) (Fin 2) 𝕜}
    (h1 : A.toEuclideanLin.singularValues 0 ≤ B.toEuclideanLin.singularValues 0)
    (h2 : A.toEuclideanLin.singularValues 0 + A.toEuclideanLin.singularValues 1 ≤
      B.toEuclideanLin.singularValues 0 + B.toEuclideanLin.singularValues 1) :
    IsWeaklyMajorizedBy A B := by
  rw [isWeaklyMajorizedBy_iff]
  intro k
  have hzero (M : Matrix (Fin 2) (Fin 2) 𝕜) {i : ℕ} (hi : 2 ≤ i) :
      M.toEuclideanLin.singularValues i = 0 :=
    M.toEuclideanLin.singularValues_of_finrank_le
      (by rwa [finrank_euclideanSpace, Fintype.card_fin])
  have hsum_ge (M : Matrix (Fin 2) (Fin 2) 𝕜) {m : ℕ} (hm : 2 ≤ m) :
      ∑ i ∈ Finset.range m, M.toEuclideanLin.singularValues i =
        M.toEuclideanLin.singularValues 0 + M.toEuclideanLin.singularValues 1 := by
    have hsub : ∑ i ∈ Finset.range m, M.toEuclideanLin.singularValues i =
        ∑ i ∈ Finset.range 2, M.toEuclideanLin.singularValues i := by
      symm
      refine Finset.sum_subset (Finset.range_subset_range.mpr hm) fun i _ hi ↦ ?_
      simp only [Finset.mem_range, not_lt] at hi
      exact hzero M hi
    rw [hsub, Finset.sum_range_succ, Finset.sum_range_one]
  rcases k with _ | _ | k
  · simp
  · simpa [Finset.sum_range_one] using h1
  · rw [hsum_ge A (by omega), hsum_ge B (by omega)]
    exact h2

/-- **Strict weak majorization witness on `Fin 2`**: `A = diag(1, 1)` is weakly majorized by
`B = diag(2, 0)` even though `σ₁(A) = 1 > 0 = σ₁(B)`, while `B` is not weakly majorized by `A`
(showing non-antisymmetry and strict separation from pointwise singular-value dominance). -/
theorem exists_isWeaklyMajorizedBy_not_reverse_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 1]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 0]
    IsWeaklyMajorizedBy A B ∧
      ¬ IsWeaklyMajorizedBy B A ∧
      B.toEuclideanLin.singularValues 1 < A.toEuclideanLin.singularValues 1 ∧
      ‖A‖ < ‖B‖ ∧
      schattenNorm 1 A = schattenNorm 1 B := by
  intro A B
  have hA_eq : A = diagonal ![((1 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB_eq : B = diagonal ![((2 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, RCLike.ofReal_ofNat]
  obtain ⟨hAs0, hAs1⟩ :=
    singularValues_diagonal_fin_two (𝕜 := 𝕜) (a := 1) (b := 1) zero_le_one zero_le_one le_rfl
  obtain ⟨hBs0, hBs1⟩ :=
    singularValues_diagonal_fin_two (𝕜 := 𝕜) (a := 2) (b := 0) (by norm_num) le_rfl (by norm_num)
  rw [← hA_eq] at hAs0 hAs1
  rw [← hB_eq] at hBs0 hBs1
  have hAB : IsWeaklyMajorizedBy A B :=
    isWeaklyMajorizedBy_fin_two_of_singularValues (by linarith) (by linarith)
  have hnotBA : ¬ IsWeaklyMajorizedBy B A := fun h ↦ by
    have h1 : B.toEuclideanLin.singularValues 0 ≤ A.toEuclideanLin.singularValues 0 := by
      simpa using h.prefixSum_singularValues_le 1
    linarith
  have hnormA : ‖A‖ = 1 := by
    rw [l2_opNorm_def A, LinearEquiv.trans_apply,
      A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero, hAs0]
  have hnormB : ‖B‖ = 2 := by
    rw [l2_opNorm_def B, LinearEquiv.trans_apply,
      B.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero, hBs0]
  have hschA : schattenNorm 1 A = 2 := by
    rw [schattenNorm_one, Fin.sum_univ_eq_sum_range, Fintype.card_fin, Finset.sum_range_succ,
      Finset.sum_range_one, hAs0, hAs1]
    norm_num
  have hschB : schattenNorm 1 B = 2 := by
    rw [schattenNorm_one, Fin.sum_univ_eq_sum_range, Fintype.card_fin, Finset.sum_range_succ,
      Finset.sum_range_one, hBs0, hBs1]
    norm_num
  exact ⟨hAB, hnotBA, by linarith, by linarith, by linarith⟩

/-- **Sharpness witness at `k = 2` on `Fin 2`**: `A = diag(2, 2)` and `B = diag(2, 1)` satisfy
`‖A‖ ≤ ‖B‖` (the `k = 1` Ky Fan inequality) yet `¬ IsWeaklyMajorizedBy A B` because the `k = 2`
Ky Fan sum fails (`2 + 2 > 2 + 1`). -/
theorem exists_opNorm_le_not_isWeaklyMajorizedBy_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 2]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 1]
    ‖A‖ ≤ ‖B‖ ∧ ¬ IsWeaklyMajorizedBy A B := by
  intro A B
  have hA_eq : A = diagonal ![((2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, RCLike.ofReal_ofNat]
  have hB_eq : B = diagonal ![((2 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, RCLike.ofReal_ofNat]
  obtain ⟨hAs0, hAs1⟩ :=
    singularValues_diagonal_fin_two (𝕜 := 𝕜) (a := 2) (b := 2) (by norm_num) (by norm_num) le_rfl
  obtain ⟨hBs0, hBs1⟩ :=
    singularValues_diagonal_fin_two (𝕜 := 𝕜) (a := 2) (b := 1) (by norm_num) zero_le_one
      (by norm_num)
  rw [← hA_eq] at hAs0 hAs1
  rw [← hB_eq] at hBs0 hBs1
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [l2_opNorm_def A, LinearEquiv.trans_apply,
      A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero,
      l2_opNorm_def B, LinearEquiv.trans_apply,
      B.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero,
      hAs0, hBs0]
  · have h2 := h.prefixSum_singularValues_le 2
    rw [Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one] at h2
    linarith

end Witnesses

end Matrix
