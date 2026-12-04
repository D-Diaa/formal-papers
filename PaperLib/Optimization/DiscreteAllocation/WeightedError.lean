module

public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Site and Global L1 Allocation Error, WMAPE Bounds, and Epigraph Linearization

Reusable matrix-error and forecast-accuracy infrastructure for discrete-allocation and
multi-period planning problems over finite index sets `I` (items/recipes) and `J`
(sites/facilities). Using `PaperLib.UnitCommitment.rowSum` and
`PaperLib.UnitCommitment.grandSum` from
`PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum`, this module formalizes
site-level and global L1 discrepancies, Weighted Mean Absolute Percentage Error (WMAPE), the exact
equality and strict-gap characterization between global and site WMAPE, multi-period proxy
telescoping bounds, and the standard mixed-integer linear programming (MILP) epigraph linearization
of the site L1 discrepancy.

## Main declarations

- **Site and global L1 allocation discrepancies**: `Optimization.siteL1Diff`,
  `Optimization.globalL1Diff`, metric-like properties (`siteL1Diff_nonneg`, `siteL1Diff_self`,
  `siteL1Diff_symm`, `siteL1Diff_triangle`, `siteL1Diff_eq_zero_iff`, `globalL1Diff_nonneg`,
  `globalL1Diff_self`, `globalL1Diff_symm`, `globalL1Diff_triangle`, `globalL1Diff_eq_zero_iff`),
  the row-wise aggregation bound `Optimization.globalL1Diff_le_siteL1Diff`, the exact
  same-sign equality characterization `Optimization.globalL1Diff_eq_siteL1Diff_iff`, and the
  strict gap criterion `Optimization.globalL1Diff_lt_siteL1Diff_of_opposite_sign`.
- **WMAPE metrics and guarded comparison**: `Optimization.wmapeVec`, `Optimization.wmapeSite`,
  `Optimization.wmapeGlobal`, `Optimization.wmapeGlobal_eq_globalL1Diff_div`,
  `Optimization.wmapeSite_nonneg`, `Optimization.wmapeGlobal_nonneg`,
  `Optimization.wmapeGlobal_le_wmapeSite`, `Optimization.wmapeGlobal_eq_wmapeSite_iff`,
  `Optimization.wmapeGlobal_lt_wmapeSite_of_opposite_sign`, `Optimization.wmapeSite_eq_zero_iff`,
  `Optimization.wmapeGlobal_eq_zero_iff`, and positive-scale invariance (`wmapeSite_smul_pos`,
  `wmapeGlobal_smul_pos`).
- **Multi-period proxy telescoping**: `Optimization.siteL1Diff_telescope`,
  `Optimization.globalL1Diff_telescope`, `Optimization.wmapeSite_telescope_of_const_grandSum`,
  `Optimization.wmapeGlobal_telescope_of_const_grandSum`, and cumulative area-under-the-curve
  bounds (`sum_wmapeSite_le_weighted_consecutive_of_const_grandSum`).
- **L1 epigraph linearization**: `Optimization.IsSiteDiffEpigraph`,
  `Optimization.isSiteDiffEpigraph_iff_abs_le`,
  `Optimization.siteL1Diff_le_grandSum_of_isSiteDiffEpigraph`,
  `Optimization.isSiteDiffEpigraph_abs`, `Optimization.grandSum_abs_sub_eq_siteL1Diff`,
  `Optimization.siteL1Diff_eq_grandSum_iff_of_isSiteDiffEpigraph`,
  `Optimization.isLeast_grandSum_isSiteDiffEpigraph`,
  `Optimization.isGLB_grandSum_isSiteDiffEpigraph`, and `Optimization.convex_isSiteDiffEpigraph`.
- **Non-vacuity and sharpness witnesses on `Fin 2 × Fin 2`**:
  `Optimization.exists_fin2_wmapeGlobal_lt_wmapeSite`,
  `Optimization.exists_fin2_wmapeGlobal_eq_wmapeSite`,
  `Optimization.exists_fin2_wmapeSite_lt_wmapeGlobal_of_grandSum_neg`,
  `Optimization.exists_fin2_grandSum_zero_opposite_sign`,
  `Optimization.exists_fin2_epigraph_tight_and_strict`, and
  `Optimization.exists_fin2_telescope_strict`.
-/

@[expose] public section

open scoped Matrix

namespace Optimization

/-! ### Site-level and global L1 allocation discrepancies -/

section L1Discrepancy

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Site-level L1 discrepancy between two allocation matrices `a, b : Matrix I J ℝ`, defined as
the grand sum of entrywise absolute differences `∑ i, ∑ j, |a i j - b i j|`. -/
noncomputable def siteL1Diff (a b : Matrix I J ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, |a i j - b i j|

/-- Definitional expansion of `siteL1Diff`. -/
lemma siteL1Diff_def (a b : Matrix I J ℝ) :
    siteL1Diff a b = ∑ i : I, ∑ j : J, |a i j - b i j| := rfl

/-- Site-level L1 discrepancy is always nonnegative. -/
theorem siteL1Diff_nonneg (a b : Matrix I J ℝ) : 0 ≤ siteL1Diff a b :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Site-level L1 discrepancy of a matrix with itself vanishes. -/
@[simp, grind =]
lemma siteL1Diff_self (a : Matrix I J ℝ) : siteL1Diff a a = 0 := by
  simp [siteL1Diff_def]

/-- Site-level L1 discrepancy is symmetric in its two matrix arguments. -/
theorem siteL1Diff_symm (a b : Matrix I J ℝ) : siteL1Diff a b = siteL1Diff b a := by
  simp only [siteL1Diff_def, abs_sub_comm]

/-- Triangle inequality for site-level L1 discrepancy. -/
theorem siteL1Diff_triangle (a b c : Matrix I J ℝ) :
    siteL1Diff a c ≤ siteL1Diff a b + siteL1Diff b c := by
  simp only [siteL1Diff_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact abs_sub_le (a i j) (b i j) (c i j)

/-- Site-level L1 discrepancy vanishes if and only if the two matrices are identical. -/
@[simp, grind =]
lemma siteL1Diff_eq_zero_iff (a b : Matrix I J ℝ) : siteL1Diff a b = 0 ↔ a = b := by
  constructor
  · intro h
    rw [siteL1Diff_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)] at h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg _)).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sub_eq_zero.mp (abs_eq_zero.mp hi)
  · rintro rfl
    exact siteL1Diff_self a

/-- Site-level L1 discrepancy is strictly positive if and only if the matrices differ. -/
theorem siteL1Diff_pos_iff (a b : Matrix I J ℝ) : 0 < siteL1Diff a b ↔ a ≠ b := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [siteL1Diff_nonneg a b, siteL1Diff_eq_zero_iff]

/-- Every entrywise absolute difference is bounded above by the site-level L1 discrepancy. -/
theorem abs_sub_le_siteL1Diff (a b : Matrix I J ℝ) (i : I) (j : J) :
    |a i j - b i j| ≤ siteL1Diff a b := by
  rw [siteL1Diff_def]
  have hj : |a i j - b i j| ≤ ∑ j' : J, |a i j' - b i j'| :=
    Finset.single_le_sum (f := fun j' ↦ |a i j' - b i j'|)
      (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)
  exact hj.trans (Finset.single_le_sum (f := fun i' ↦ ∑ j' : J, |a i' j' - b i' j'|)
    (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- Transposition preserves site-level L1 discrepancy. -/
@[simp]
lemma siteL1Diff_transpose (a b : Matrix I J ℝ) :
    siteL1Diff aᵀ bᵀ = siteL1Diff a b := by
  simp only [siteL1Diff_def, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Site-level L1 discrepancy is invariant under left matrix translation. -/
@[simp]
lemma siteL1Diff_add_left (c a b : Matrix I J ℝ) :
    siteL1Diff (c + a) (c + b) = siteL1Diff a b := by
  simp [siteL1Diff_def]

/-- Site-level L1 discrepancy is invariant under right matrix translation. -/
@[simp]
lemma siteL1Diff_add_right (a b c : Matrix I J ℝ) :
    siteL1Diff (a + c) (b + c) = siteL1Diff a b := by
  simp [siteL1Diff_def]

/-- Site-level L1 discrepancy is invariant under simultaneous negation. -/
@[simp]
lemma siteL1Diff_neg (a b : Matrix I J ℝ) : siteL1Diff (-a) (-b) = siteL1Diff a b := by
  simp only [siteL1Diff_def, Matrix.neg_apply, neg_sub_neg, abs_sub_comm]

/-- Site-level L1 discrepancy is positively homogeneous of degree `1` under scalar scaling. -/
theorem siteL1Diff_smul (c : ℝ) (a b : Matrix I J ℝ) :
    siteL1Diff (c • a) (c • b) = |c| * siteL1Diff a b := by
  simp only [siteL1Diff_def, Matrix.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
    Finset.mul_sum]

/-- Global L1 discrepancy between two allocation matrices `a, b : Matrix I J ℝ`, defined as the
L1 norm of the difference of their row-sum vectors `∑ i, |rowSum a i - rowSum b i|`. -/
noncomputable def globalL1Diff (a b : Matrix I J ℝ) : ℝ :=
  ∑ i : I, |PaperLib.UnitCommitment.rowSum a i - PaperLib.UnitCommitment.rowSum b i|

/-- Definitional expansion of `globalL1Diff`. -/
lemma globalL1Diff_def (a b : Matrix I J ℝ) :
    globalL1Diff a b =
      ∑ i : I, |PaperLib.UnitCommitment.rowSum a i - PaperLib.UnitCommitment.rowSum b i| := rfl

/-- Row-sum expansion of `globalL1Diff` as a sum of absolute row-wise net discrepancies. -/
theorem globalL1Diff_eq_sum_abs_sum_sub (a b : Matrix I J ℝ) :
    globalL1Diff a b = ∑ i : I, |∑ j : J, (a i j - b i j)| := by
  simp only [globalL1Diff_def, PaperLib.UnitCommitment.rowSum_apply, Finset.sum_sub_distrib]

/-- Global L1 discrepancy is always nonnegative. -/
theorem globalL1Diff_nonneg (a b : Matrix I J ℝ) : 0 ≤ globalL1Diff a b :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Global L1 discrepancy of a matrix with itself vanishes. -/
@[simp, grind =]
lemma globalL1Diff_self (a : Matrix I J ℝ) : globalL1Diff a a = 0 := by
  simp [globalL1Diff_def]

/-- Global L1 discrepancy is symmetric in its two matrix arguments. -/
theorem globalL1Diff_symm (a b : Matrix I J ℝ) : globalL1Diff a b = globalL1Diff b a := by
  simp only [globalL1Diff_def, abs_sub_comm]

/-- Triangle inequality for global L1 discrepancy. -/
theorem globalL1Diff_triangle (a b c : Matrix I J ℝ) :
    globalL1Diff a c ≤ globalL1Diff a b + globalL1Diff b c := by
  simp only [globalL1Diff_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact abs_sub_le (PaperLib.UnitCommitment.rowSum a i) (PaperLib.UnitCommitment.rowSum b i)
    (PaperLib.UnitCommitment.rowSum c i)

/-- Global L1 discrepancy vanishes if and only if the two matrices have identical row sums. -/
@[simp, grind =]
lemma globalL1Diff_eq_zero_iff (a b : Matrix I J ℝ) :
    globalL1Diff a b = 0 ↔ PaperLib.UnitCommitment.rowSum a = PaperLib.UnitCommitment.rowSum b := by
  constructor
  · intro h
    rw [globalL1Diff_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg _)] at h
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (h i (Finset.mem_univ i)))
  · intro h
    rw [globalL1Diff_def, h]
    simp

/-- Global L1 discrepancy is strictly positive if and only if the row-sum vectors differ. -/
theorem globalL1Diff_pos_iff (a b : Matrix I J ℝ) :
    0 < globalL1Diff a b ↔ PaperLib.UnitCommitment.rowSum a ≠ PaperLib.UnitCommitment.rowSum b := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [globalL1Diff_nonneg a b, globalL1Diff_eq_zero_iff]

/-- Global L1 discrepancy is invariant under left matrix translation. -/
@[simp]
lemma globalL1Diff_add_left (c a b : Matrix I J ℝ) :
    globalL1Diff (c + a) (c + b) = globalL1Diff a b := by
  simp only [globalL1Diff_def, PaperLib.UnitCommitment.rowSum_add, Pi.add_apply,
    add_sub_add_left_eq_sub]

/-- Global L1 discrepancy is invariant under right matrix translation. -/
@[simp]
lemma globalL1Diff_add_right (a b c : Matrix I J ℝ) :
    globalL1Diff (a + c) (b + c) = globalL1Diff a b := by
  simp only [globalL1Diff_def, PaperLib.UnitCommitment.rowSum_add, Pi.add_apply,
    add_sub_add_right_eq_sub]

/-- Global L1 discrepancy is invariant under simultaneous negation. -/
@[simp]
lemma globalL1Diff_neg (a b : Matrix I J ℝ) :
    globalL1Diff (-a) (-b) = globalL1Diff a b := by
  simp only [globalL1Diff_def, PaperLib.UnitCommitment.rowSum_neg, Pi.neg_apply, neg_sub_neg,
    abs_sub_comm]

/-- Global L1 discrepancy is positively homogeneous of degree `1` under scalar scaling. -/
theorem globalL1Diff_smul (c : ℝ) (a b : Matrix I J ℝ) :
    globalL1Diff (c • a) (c • b) = |c| * globalL1Diff a b := by
  simp only [globalL1Diff_def, PaperLib.UnitCommitment.rowSum_smul, Pi.smul_apply, smul_eq_mul,
    ← mul_sub, abs_mul, Finset.mul_sum]

/-- Global L1 discrepancy never exceeds site-level L1 discrepancy. -/
theorem globalL1Diff_le_siteL1Diff (a b : Matrix I J ℝ) :
    globalL1Diff a b ≤ siteL1Diff a b := by
  rw [globalL1Diff_eq_sum_abs_sum_sub, siteL1Diff_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _

private lemma abs_sum_eq_sum_abs_iff_same_sign (f : J → ℝ) :
    |∑ j : J, f j| = ∑ j : J, |f j| ↔ (∀ j : J, 0 ≤ f j) ∨ (∀ j : J, f j ≤ 0) := by
  constructor
  · intro h
    rcases le_total 0 (∑ j : J, f j) with hsum | hsum
    · left
      rw [abs_of_nonneg hsum] at h
      have hdiff : ∑ j : J, (|f j| - f j) = 0 := by
        rw [Finset.sum_sub_distrib, h, sub_self]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sub_nonneg.mpr (le_abs_self (f j)))).mp hdiff
      intro j
      have hj : |f j| = f j := sub_eq_zero.mp (h0 j (Finset.mem_univ j))
      rw [← hj]
      exact abs_nonneg (f j)
    · right
      rw [abs_of_nonpos hsum] at h
      have hdiff : ∑ j : J, (|f j| + f j) = 0 := by
        rw [Finset.sum_add_distrib, ← h, neg_add_cancel]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ by linarith [neg_le_abs (f j)])).mp hdiff
      intro j
      have hj : |f j| + f j = 0 := h0 j (Finset.mem_univ j)
      linarith [abs_nonneg (f j)]
  · rintro (hpos | hneg)
    · rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hpos j)]
      refine Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (hpos j)).symm
    · rw [abs_of_nonpos (Finset.sum_nonpos fun j _ ↦ hneg j), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ (abs_of_nonpos (hneg j)).symm

/-- Exact equality characterization: `globalL1Diff a b = siteL1Diff a b` holds if and only if
within every row `i`, all entrywise discrepancies `a i j - b i j` share the same sign (all `≥ 0`
or all `≤ 0`). -/
theorem globalL1Diff_eq_siteL1Diff_iff (a b : Matrix I J ℝ) :
    globalL1Diff a b = siteL1Diff a b ↔
      ∀ i : I, (∀ j : J, 0 ≤ a i j - b i j) ∨ (∀ j : J, a i j - b i j ≤ 0) := by
  rw [globalL1Diff_eq_sum_abs_sum_sub, siteL1Diff_def]
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun i ↦ abs_sum_eq_sum_abs_iff_same_sign (fun j ↦ a i j - b i j)

/-- Strict inequality characterization: `globalL1Diff a b < siteL1Diff a b` holds if and only if
some row `i` exhibits both a strictly positive and a strictly negative entrywise discrepancy. -/
theorem globalL1Diff_lt_siteL1Diff_iff (a b : Matrix I J ℝ) :
    globalL1Diff a b < siteL1Diff a b ↔
      ∃ i : I, (∃ j₁ : J, 0 < a i j₁ - b i j₁) ∧ (∃ j₂ : J, a i j₂ - b i j₂ < 0) := by
  rw [lt_iff_le_and_ne, and_iff_right (globalL1Diff_le_siteL1Diff a b), ne_eq,
    globalL1Diff_eq_siteL1Diff_iff]
  push Not
  simp only [and_comm]

/-- Opposite-sign strict gap: whenever some row `i` has both a strictly positive discrepancy at `j₁`
and a strictly negative discrepancy at `j₂`, `globalL1Diff a b < siteL1Diff a b`. -/
theorem globalL1Diff_lt_siteL1Diff_of_opposite_sign {a b : Matrix I J ℝ}
    {i : I} {j₁ j₂ : J} (hpos : 0 < a i j₁ - b i j₁) (hneg : a i j₂ - b i j₂ < 0) :
    globalL1Diff a b < siteL1Diff a b :=
  (globalL1Diff_lt_siteL1Diff_iff a b).mpr ⟨i, ⟨j₁, hpos⟩, ⟨j₂, hneg⟩⟩

end L1Discrepancy

/-! ### Weighted Mean Absolute Percentage Error (WMAPE) -/

section Wmape

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Weighted Mean Absolute Percentage Error (WMAPE) of a prediction vector `pred` relative to an
actual vector `actual`, defined as `(∑ i, |actual i - pred i|) / ∑ i, actual i`. -/
noncomputable def wmapeVec (actual pred : I → ℝ) : ℝ :=
  (∑ i : I, |actual i - pred i|) / ∑ i : I, actual i

/-- Definitional expansion of `wmapeVec`. -/
lemma wmapeVec_def (actual pred : I → ℝ) :
    wmapeVec actual pred = (∑ i : I, |actual i - pred i|) / ∑ i : I, actual i := rfl

/-- Vector WMAPE vanishes when the prediction matches the actual vector. -/
@[simp, grind =]
lemma wmapeVec_self (actual : I → ℝ) : wmapeVec actual actual = 0 := by
  simp [wmapeVec_def]

/-- Vector WMAPE is nonnegative whenever the total actual volume `∑ i, actual i` is nonnegative. -/
theorem wmapeVec_nonneg {actual pred : I → ℝ} (ha : 0 ≤ ∑ i : I, actual i) :
    0 ≤ wmapeVec actual pred :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ha

/-- Under strictly positive total actual volume `0 < ∑ i, actual i`, `wmapeVec actual pred = 0`
holds if and only if `actual = pred`. -/
theorem wmapeVec_eq_zero_iff {actual pred : I → ℝ} (ha : 0 < ∑ i : I, actual i) :
    wmapeVec actual pred = 0 ↔ actual = pred := by
  rw [wmapeVec_def, div_eq_zero_iff, or_iff_left ha.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero, funext_iff]

/-- Under strictly positive total actual volume `0 < ∑ i, actual i`, `0 < wmapeVec actual pred`
holds if and only if `actual ≠ pred`. -/
theorem wmapeVec_pos_iff {actual pred : I → ℝ} (ha : 0 < ∑ i : I, actual i) :
    0 < wmapeVec actual pred ↔ actual ≠ pred := by
  rw [lt_iff_le_and_ne, and_iff_right (wmapeVec_nonneg ha.le), ne_comm, ne_eq,
    wmapeVec_eq_zero_iff ha]

/-- Vector WMAPE is invariant under positive scalar multiplication of both vectors. -/
theorem wmapeVec_smul_pos {c : ℝ} (hc : 0 < c) (actual pred : I → ℝ) :
    wmapeVec (c • actual) (c • pred) = wmapeVec actual pred := by
  simp only [wmapeVec_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc,
    ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

/-- Site-level WMAPE of allocation matrix `b` relative to `a`, defined as
`siteL1Diff a b / PaperLib.UnitCommitment.grandSum a`. -/
noncomputable def wmapeSite (a b : Matrix I J ℝ) : ℝ :=
  siteL1Diff a b / PaperLib.UnitCommitment.grandSum a

/-- Definitional expansion of `wmapeSite`. -/
lemma wmapeSite_def (a b : Matrix I J ℝ) :
    wmapeSite a b = siteL1Diff a b / PaperLib.UnitCommitment.grandSum a := rfl

/-- Global WMAPE of allocation matrix `b` relative to `a`, defined as the vector WMAPE of their
row-sum vectors `wmapeVec (PaperLib.UnitCommitment.rowSum a) (PaperLib.UnitCommitment.rowSum b)`.
-/
noncomputable def wmapeGlobal (a b : Matrix I J ℝ) : ℝ :=
  wmapeVec (PaperLib.UnitCommitment.rowSum a) (PaperLib.UnitCommitment.rowSum b)

/-- Definitional expansion of `wmapeGlobal`. -/
lemma wmapeGlobal_def (a b : Matrix I J ℝ) :
    wmapeGlobal a b =
      wmapeVec (PaperLib.UnitCommitment.rowSum a) (PaperLib.UnitCommitment.rowSum b) := rfl

/-- Expression of `wmapeGlobal a b` as `globalL1Diff a b / PaperLib.UnitCommitment.grandSum a`. -/
theorem wmapeGlobal_eq_globalL1Diff_div (a b : Matrix I J ℝ) :
    wmapeGlobal a b = globalL1Diff a b / PaperLib.UnitCommitment.grandSum a := by
  rw [wmapeGlobal_def, wmapeVec_def, globalL1Diff_def,
    PaperLib.UnitCommitment.grandSum_eq_sum_rowSum]

/-- Site-level WMAPE vanishes when the two allocation matrices coincide. -/
@[simp, grind =]
lemma wmapeSite_self (a : Matrix I J ℝ) : wmapeSite a a = 0 := by
  simp [wmapeSite_def]

/-- Global WMAPE vanishes when the two allocation matrices coincide. -/
@[simp, grind =]
lemma wmapeGlobal_self (a : Matrix I J ℝ) : wmapeGlobal a a = 0 := by
  simp [wmapeGlobal_def]

/-- Site-level WMAPE is nonnegative whenever `0 ≤ PaperLib.UnitCommitment.grandSum a`. -/
theorem wmapeSite_nonneg {a b : Matrix I J ℝ} (ha : 0 ≤ PaperLib.UnitCommitment.grandSum a) :
    0 ≤ wmapeSite a b :=
  div_nonneg (siteL1Diff_nonneg a b) ha

/-- Global WMAPE is nonnegative whenever `0 ≤ PaperLib.UnitCommitment.grandSum a`. -/
theorem wmapeGlobal_nonneg {a b : Matrix I J ℝ} (ha : 0 ≤ PaperLib.UnitCommitment.grandSum a) :
    0 ≤ wmapeGlobal a b := by
  rw [wmapeGlobal_eq_globalL1Diff_div]
  exact div_nonneg (globalL1Diff_nonneg a b) ha

/-- Under `0 < PaperLib.UnitCommitment.grandSum a`, site-level WMAPE vanishes if and only if
`a = b`. -/
theorem wmapeSite_eq_zero_iff {a b : Matrix I J ℝ}
    (ha : 0 < PaperLib.UnitCommitment.grandSum a) :
    wmapeSite a b = 0 ↔ a = b := by
  rw [wmapeSite_def, div_eq_zero_iff, or_iff_left ha.ne', siteL1Diff_eq_zero_iff]

/-- Under `0 < PaperLib.UnitCommitment.grandSum a`, site-level WMAPE is strictly positive if and
only if `a ≠ b`. -/
theorem wmapeSite_pos_iff {a b : Matrix I J ℝ} (ha : 0 < PaperLib.UnitCommitment.grandSum a) :
    0 < wmapeSite a b ↔ a ≠ b := by
  rw [lt_iff_le_and_ne, and_iff_right (wmapeSite_nonneg ha.le), ne_comm, ne_eq,
    wmapeSite_eq_zero_iff ha]

/-- Under `0 < PaperLib.UnitCommitment.grandSum a`, global WMAPE vanishes if and only if the
row-sum vectors of `a` and `b` coincide. -/
theorem wmapeGlobal_eq_zero_iff {a b : Matrix I J ℝ}
    (ha : 0 < PaperLib.UnitCommitment.grandSum a) :
    wmapeGlobal a b = 0 ↔ PaperLib.UnitCommitment.rowSum a = PaperLib.UnitCommitment.rowSum b := by
  rw [wmapeGlobal_eq_globalL1Diff_div, div_eq_zero_iff, or_iff_left ha.ne',
    globalL1Diff_eq_zero_iff]

/-- Under `0 < PaperLib.UnitCommitment.grandSum a`, global WMAPE is strictly positive if and only if
the row-sum vectors differ. -/
theorem wmapeGlobal_pos_iff {a b : Matrix I J ℝ} (ha : 0 < PaperLib.UnitCommitment.grandSum a) :
    0 < wmapeGlobal a b ↔ PaperLib.UnitCommitment.rowSum a ≠ PaperLib.UnitCommitment.rowSum b := by
  rw [lt_iff_le_and_ne, and_iff_right (wmapeGlobal_nonneg ha.le), ne_comm, ne_eq,
    wmapeGlobal_eq_zero_iff ha]

/-- Site-level WMAPE is invariant under positive scalar multiplication of both matrices. -/
theorem wmapeSite_smul_pos {c : ℝ} (hc : 0 < c) (a b : Matrix I J ℝ) :
    wmapeSite (c • a) (c • b) = wmapeSite a b := by
  rw [wmapeSite_def, wmapeSite_def, siteL1Diff_smul, abs_of_pos hc,
    PaperLib.UnitCommitment.grandSum_smul, smul_eq_mul]
  exact mul_div_mul_left _ _ hc.ne'

/-- Global WMAPE is invariant under positive scalar multiplication of both matrices. -/
theorem wmapeGlobal_smul_pos {c : ℝ} (hc : 0 < c) (a b : Matrix I J ℝ) :
    wmapeGlobal (c • a) (c • b) = wmapeGlobal a b := by
  rw [wmapeGlobal_def, wmapeGlobal_def, PaperLib.UnitCommitment.rowSum_smul,
    PaperLib.UnitCommitment.rowSum_smul]
  exact wmapeVec_smul_pos hc _ _

/-- **Global-versus-site WMAPE bound**: whenever the total actual allocation
`PaperLib.UnitCommitment.grandSum a` is nonnegative, `wmapeGlobal a b ≤ wmapeSite a b`. -/
theorem wmapeGlobal_le_wmapeSite {a b : Matrix I J ℝ}
    (ha : 0 ≤ PaperLib.UnitCommitment.grandSum a) :
    wmapeGlobal a b ≤ wmapeSite a b := by
  rw [wmapeGlobal_eq_globalL1Diff_div, wmapeSite_def]
  exact div_le_div_of_nonneg_right (globalL1Diff_le_siteL1Diff a b) ha

/-- Global-versus-site WMAPE bound for entrywise nonnegative matrices `a`. -/
theorem wmapeGlobal_le_wmapeSite_of_nonneg {a b : Matrix I J ℝ} (ha : ∀ i j, 0 ≤ a i j) :
    wmapeGlobal a b ≤ wmapeSite a b :=
  wmapeGlobal_le_wmapeSite (PaperLib.UnitCommitment.grandSum_nonneg ha)

/-- **Exact WMAPE equality characterization**: under `0 < PaperLib.UnitCommitment.grandSum a`,
`wmapeGlobal a b = wmapeSite a b` holds if and only if within every row `i`, all entrywise
discrepancies `a i j - b i j` share the same sign. -/
theorem wmapeGlobal_eq_wmapeSite_iff {a b : Matrix I J ℝ}
    (ha : 0 < PaperLib.UnitCommitment.grandSum a) :
    wmapeGlobal a b = wmapeSite a b ↔
      ∀ i : I, (∀ j : J, 0 ≤ a i j - b i j) ∨ (∀ j : J, a i j - b i j ≤ 0) := by
  rw [wmapeGlobal_eq_globalL1Diff_div, wmapeSite_def, div_left_inj₀ ha.ne']
  exact globalL1Diff_eq_siteL1Diff_iff a b

/-- Under `0 < PaperLib.UnitCommitment.grandSum a`, `wmapeGlobal a b < wmapeSite a b` holds if and
only if some row `i` has both a strictly positive and a strictly negative discrepancy. -/
theorem wmapeGlobal_lt_wmapeSite_iff {a b : Matrix I J ℝ}
    (ha : 0 < PaperLib.UnitCommitment.grandSum a) :
    wmapeGlobal a b < wmapeSite a b ↔
      ∃ i : I, (∃ j₁ : J, 0 < a i j₁ - b i j₁) ∧ (∃ j₂ : J, a i j₂ - b i j₂ < 0) := by
  rw [wmapeGlobal_eq_globalL1Diff_div, wmapeSite_def, div_lt_div_iff_of_pos_right ha]
  exact globalL1Diff_lt_siteL1Diff_iff a b

/-- Opposite-sign strict WMAPE gap: under `0 < PaperLib.UnitCommitment.grandSum a`, if some row `i`
exhibits opposite-sign discrepancies, then `wmapeGlobal a b < wmapeSite a b`. -/
theorem wmapeGlobal_lt_wmapeSite_of_opposite_sign {a b : Matrix I J ℝ}
    (ha : 0 < PaperLib.UnitCommitment.grandSum a) {i : I} {j₁ j₂ : J}
    (hpos : 0 < a i j₁ - b i j₁) (hneg : a i j₂ - b i j₂ < 0) :
    wmapeGlobal a b < wmapeSite a b :=
  (wmapeGlobal_lt_wmapeSite_iff ha).mpr ⟨i, ⟨j₁, hpos⟩, ⟨j₂, hneg⟩⟩

end Wmape

/-! ### Multi-period proxy telescoping bounds -/

section Telescoping

variable {I J : Type*} [Fintype I] [Fintype J]

private lemma metric_telescope {α : Type*} (d : α → α → ℝ)
    (hself : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (a : ℕ → α) {s t : ℕ} (hst : s ≤ t) :
    d (a t) (a s) ≤ ∑ k ∈ Finset.Ico s t, d (a (k + 1)) (a k) := by
  induction t, hst using Nat.le_induction with
  | base => simp [hself]
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    exact (htri (a (m + 1)) (a m) (a s)).trans (by linarith)

/-- **Multi-period site L1 telescoping bound**: for `s ≤ t`, the site L1 discrepancy between period
`t` and period `s` is at most the sum of consecutive-period site L1 discrepancies over `s ≤ k < t`.
-/
theorem siteL1Diff_telescope (a : ℕ → Matrix I J ℝ) {s t : ℕ} (hst : s ≤ t) :
    siteL1Diff (a t) (a s) ≤ ∑ k ∈ Finset.Ico s t, siteL1Diff (a (k + 1)) (a k) :=
  metric_telescope siteL1Diff siteL1Diff_self siteL1Diff_triangle a hst

/-- **Multi-period global L1 telescoping bound**: for `s ≤ t`, the global L1 discrepancy between
period `t` and period `s` is at most the sum of consecutive-period global L1 discrepancies. -/
theorem globalL1Diff_telescope (a : ℕ → Matrix I J ℝ) {s t : ℕ} (hst : s ≤ t) :
    globalL1Diff (a t) (a s) ≤ ∑ k ∈ Finset.Ico s t, globalL1Diff (a (k + 1)) (a k) :=
  metric_telescope globalL1Diff globalL1Diff_self globalL1Diff_triangle a hst

/-- **Proxy WMAPE telescoping bound**: when every period `k` shares a constant nonnegative grand
sum `D ≥ 0`, the site WMAPE between period `t` and period `s` (`s ≤ t`) is bounded by the sum of
consecutive-period site WMAPEs over `s ≤ k < t`. -/
theorem wmapeSite_telescope_of_const_grandSum (a : ℕ → Matrix I J ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hconst : ∀ k, PaperLib.UnitCommitment.grandSum (a k) = D) {s t : ℕ} (hst : s ≤ t) :
    wmapeSite (a t) (a s) ≤ ∑ k ∈ Finset.Ico s t, wmapeSite (a (k + 1)) (a k) := by
  simp only [wmapeSite_def, hconst, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (siteL1Diff_telescope a hst) hD

/-- Global WMAPE telescoping bound under constant nonnegative grand sum `D ≥ 0`. -/
theorem wmapeGlobal_telescope_of_const_grandSum (a : ℕ → Matrix I J ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hconst : ∀ k, PaperLib.UnitCommitment.grandSum (a k) = D) {s t : ℕ} (hst : s ≤ t) :
    wmapeGlobal (a t) (a s) ≤ ∑ k ∈ Finset.Ico s t, wmapeGlobal (a (k + 1)) (a k) := by
  simp only [wmapeGlobal_eq_globalL1Diff_div, hconst, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (globalL1Diff_telescope a hst) hD

private lemma sum_range_sum_Ico_eq (f : ℕ → ℝ) (t : ℕ) :
    ∑ s ∈ Finset.range t, ∑ k ∈ Finset.Ico s t, f k =
      ∑ k ∈ Finset.range t, (k + 1 : ℝ) * f k := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hIco : Finset.Ico n (n + 1) = {n} := Nat.Ico_succ_singleton n
    rw [hIco, Finset.sum_singleton]
    have hsplit : ∑ s ∈ Finset.range n, ∑ k ∈ Finset.Ico s (n + 1), f k =
        (∑ s ∈ Finset.range n, ∑ k ∈ Finset.Ico s n, f k) +
          ∑ _s ∈ Finset.range n, f n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.sum_Ico_succ_top (Finset.mem_range.mp hs).le]
    rw [hsplit, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- **Cumulative site L1 area bound**: summing the discrepancy against final period `t` over all
earlier periods `s < t` is bounded by the `(k + 1)`-weighted sum of consecutive-period site L1
steps. -/
theorem sum_siteL1Diff_le_weighted_consecutive (a : ℕ → Matrix I J ℝ) (t : ℕ) :
    ∑ s ∈ Finset.range t, siteL1Diff (a t) (a s) ≤
      ∑ k ∈ Finset.range t, (k + 1 : ℝ) * siteL1Diff (a (k + 1)) (a k) := by
  calc
    ∑ s ∈ Finset.range t, siteL1Diff (a t) (a s)
        ≤ ∑ s ∈ Finset.range t, ∑ k ∈ Finset.Ico s t, siteL1Diff (a (k + 1)) (a k) :=
          Finset.sum_le_sum fun s hs ↦ siteL1Diff_telescope a (Finset.mem_range.mp hs).le
    _ = ∑ k ∈ Finset.range t, (k + 1 : ℝ) * siteL1Diff (a (k + 1)) (a k) :=
          sum_range_sum_Ico_eq (fun k ↦ siteL1Diff (a (k + 1)) (a k)) t

/-- **Cumulative WMAPE area bound**: under constant nonnegative grand sum `D ≥ 0`, summing the
site WMAPE relative to final period `t` over all `s < t` is bounded by the `(k + 1)`-weighted sum
of consecutive-period proxy WMAPEs. -/
theorem sum_wmapeSite_le_weighted_consecutive_of_const_grandSum (a : ℕ → Matrix I J ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hconst : ∀ k, PaperLib.UnitCommitment.grandSum (a k) = D) (t : ℕ) :
    ∑ s ∈ Finset.range t, wmapeSite (a t) (a s) ≤
      ∑ k ∈ Finset.range t, (k + 1 : ℝ) * wmapeSite (a (k + 1)) (a k) := by
  calc
    ∑ s ∈ Finset.range t, wmapeSite (a t) (a s)
        ≤ ∑ s ∈ Finset.range t, ∑ k ∈ Finset.Ico s t, wmapeSite (a (k + 1)) (a k) :=
          Finset.sum_le_sum fun s hs ↦
            wmapeSite_telescope_of_const_grandSum a hD hconst (Finset.mem_range.mp hs).le
    _ = ∑ k ∈ Finset.range t, (k + 1 : ℝ) * wmapeSite (a (k + 1)) (a k) :=
          sum_range_sum_Ico_eq (fun k ↦ wmapeSite (a (k + 1)) (a k)) t

end Telescoping

/-! ### L1 epigraph linearization -/

section EpigraphLinearization

section EpigraphEntrywise

variable {I J : Type*}

/-- Linear epigraph feasibility predicate for `siteL1Diff a b`: matrix `d : Matrix I J ℝ` bounds
both `a i j - b i j` and `-(a i j - b i j)` at every `(i, j)`. -/
def IsSiteDiffEpigraph (a b d : Matrix I J ℝ) : Prop :=
  ∀ i j, a i j - b i j ≤ d i j ∧ -(a i j - b i j) ≤ d i j

/-- Definitional expansion of `IsSiteDiffEpigraph`. -/
lemma isSiteDiffEpigraph_def (a b d : Matrix I J ℝ) :
    IsSiteDiffEpigraph a b d =
      (∀ i j, a i j - b i j ≤ d i j ∧ -(a i j - b i j) ≤ d i j) := rfl

/-- Logical equivalence unfolding `IsSiteDiffEpigraph`. -/
@[simp, grind =]
lemma isSiteDiffEpigraph_iff (a b d : Matrix I J ℝ) :
    IsSiteDiffEpigraph a b d ↔
      ∀ i j, a i j - b i j ≤ d i j ∧ -(a i j - b i j) ≤ d i j := Iff.rfl

/-- Entrywise absolute-value characterization of `IsSiteDiffEpigraph`. -/
theorem isSiteDiffEpigraph_iff_abs_le (a b d : Matrix I J ℝ) :
    IsSiteDiffEpigraph a b d ↔ ∀ i j, |a i j - b i j| ≤ d i j := by
  refine forall₂_congr fun i j ↦ ?_
  rw [abs_le]
  constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- Every entry of an epigraph-feasible matrix `d` is nonnegative. -/
theorem IsSiteDiffEpigraph.nonneg {a b d : Matrix I J ℝ}
    (hd : IsSiteDiffEpigraph a b d) (i : I) (j : J) : 0 ≤ d i j := by
  have h := (isSiteDiffEpigraph_iff_abs_le a b d).mp hd i j
  exact (abs_nonneg _).trans h

/-- Epigraph feasibility is upward closed under entrywise inequality on `d`. -/
theorem IsSiteDiffEpigraph.mono {a b d₁ d₂ : Matrix I J ℝ}
    (hd₁ : IsSiteDiffEpigraph a b d₁) (hle : ∀ i j, d₁ i j ≤ d₂ i j) :
    IsSiteDiffEpigraph a b d₂ :=
  (isSiteDiffEpigraph_iff_abs_le a b d₂).mpr fun i j ↦
    ((isSiteDiffEpigraph_iff_abs_le a b d₁).mp hd₁ i j).trans (hle i j)

/-- Symmetry of `IsSiteDiffEpigraph` in `a` and `b`. -/
theorem isSiteDiffEpigraph_symm (a b d : Matrix I J ℝ) :
    IsSiteDiffEpigraph a b d ↔ IsSiteDiffEpigraph b a d := by
  simp only [isSiteDiffEpigraph_iff_abs_le, abs_sub_comm]

/-- The matrix of entrywise absolute differences `Matrix.of fun i j ↦ |a i j - b i j|` is
epigraph-feasible. -/
theorem isSiteDiffEpigraph_abs (a b : Matrix I J ℝ) :
    IsSiteDiffEpigraph a b (Matrix.of fun i j ↦ |a i j - b i j|) :=
  fun i j ↦ ⟨le_abs_self (a i j - b i j), neg_le_abs (a i j - b i j)⟩

/-- Polyhedral convexity of the epigraph set `{(a, b, d) | IsSiteDiffEpigraph a b d}`. -/
theorem convex_isSiteDiffEpigraph :
    Convex ℝ
      {p : Matrix I J ℝ × Matrix I J ℝ × Matrix I J ℝ |
        IsSiteDiffEpigraph p.1 p.2.1 p.2.2} := by
  rintro ⟨a₁, b₁, d₁⟩ h₁ ⟨a₂, b₂, d₂⟩ h₂ u v hu hv _ i j
  change IsSiteDiffEpigraph a₁ b₁ d₁ at h₁
  change IsSiteDiffEpigraph a₂ b₂ d₂ at h₂
  change (u • a₁ + v • a₂) i j - (u • b₁ + v • b₂) i j ≤ (u • d₁ + v • d₂) i j ∧
    -((u • a₁ + v • a₂) i j - (u • b₁ + v • b₂) i j) ≤ (u • d₁ + v • d₂) i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 := h₁ i j
  have h2 := h₂ i j
  constructor
  · nlinarith
  · nlinarith

end EpigraphEntrywise

section EpigraphSum

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The grand sum of the entrywise absolute-difference matrix equals `siteL1Diff a b`. -/
theorem grandSum_abs_sub_eq_siteL1Diff (a b : Matrix I J ℝ) :
    PaperLib.UnitCommitment.grandSum (Matrix.of fun i j ↦ |a i j - b i j|) = siteL1Diff a b := by
  rw [PaperLib.UnitCommitment.grandSum_def, siteL1Diff_def]
  simp

/-- Any epigraph-feasible matrix `d` bounds `siteL1Diff a b` from above by
`PaperLib.UnitCommitment.grandSum d`. -/
theorem siteL1Diff_le_grandSum_of_isSiteDiffEpigraph {a b d : Matrix I J ℝ}
    (hd : IsSiteDiffEpigraph a b d) :
    siteL1Diff a b ≤ PaperLib.UnitCommitment.grandSum d := by
  rw [siteL1Diff_def, PaperLib.UnitCommitment.grandSum_def]
  have habs := (isSiteDiffEpigraph_iff_abs_le a b d).mp hd
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ habs i j

/-- Under `0 ≤ PaperLib.UnitCommitment.grandSum a`, any epigraph-feasible matrix `d` gives an upper
bound `wmapeSite a b ≤ PaperLib.UnitCommitment.grandSum d / PaperLib.UnitCommitment.grandSum a`. -/
theorem wmapeSite_le_grandSum_div_of_isSiteDiffEpigraph {a b d : Matrix I J ℝ}
    (ha : 0 ≤ PaperLib.UnitCommitment.grandSum a) (hd : IsSiteDiffEpigraph a b d) :
    wmapeSite a b ≤ PaperLib.UnitCommitment.grandSum d / PaperLib.UnitCommitment.grandSum a :=
  div_le_div_of_nonneg_right (siteL1Diff_le_grandSum_of_isSiteDiffEpigraph hd) ha

/-- An epigraph-feasible matrix `d` attains `PaperLib.UnitCommitment.grandSum d = siteL1Diff a b`
if and only if every entry of `d` is tight (`d i j = |a i j - b i j|`). -/
theorem siteL1Diff_eq_grandSum_iff_of_isSiteDiffEpigraph {a b d : Matrix I J ℝ}
    (hd : IsSiteDiffEpigraph a b d) :
    siteL1Diff a b = PaperLib.UnitCommitment.grandSum d ↔ ∀ i j, d i j = |a i j - b i j| := by
  have habs := (isSiteDiffEpigraph_iff_abs_le a b d).mp hd
  rw [siteL1Diff_def, PaperLib.UnitCommitment.grandSum_def]
  rw [Finset.sum_eq_sum_iff_of_le fun i _ ↦ Finset.sum_le_sum fun j _ ↦ habs i j]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h i j
    have hi := (Finset.sum_eq_sum_iff_of_le fun j' _ ↦ habs i j').mp (h i) j (Finset.mem_univ j)
    exact hi.symm
  · intro h i
    refine Finset.sum_congr rfl fun j _ ↦ (h i j).symm

/-- Attainment of the minimum epigraph objective: `siteL1Diff a b` is the least element of
`PaperLib.UnitCommitment.grandSum '' {d | IsSiteDiffEpigraph a b d}`. -/
theorem isLeast_grandSum_isSiteDiffEpigraph (a b : Matrix I J ℝ) :
    IsLeast (PaperLib.UnitCommitment.grandSum '' {d : Matrix I J ℝ | IsSiteDiffEpigraph a b d})
      (siteL1Diff a b) := by
  refine ⟨⟨Matrix.of fun i j ↦ |a i j - b i j|, isSiteDiffEpigraph_abs a b,
    grandSum_abs_sub_eq_siteL1Diff a b⟩, ?_⟩
  rintro s ⟨d, hd, rfl⟩
  exact siteL1Diff_le_grandSum_of_isSiteDiffEpigraph hd

/-- **Exact epigraph LP reformulation**: `siteL1Diff a b` is the greatest lower bound of
`PaperLib.UnitCommitment.grandSum d` over all matrices `d` satisfying `IsSiteDiffEpigraph a b d`.
-/
theorem isGLB_grandSum_isSiteDiffEpigraph (a b : Matrix I J ℝ) :
    IsGLB (PaperLib.UnitCommitment.grandSum '' {d : Matrix I J ℝ | IsSiteDiffEpigraph a b d})
      (siteL1Diff a b) :=
  (isLeast_grandSum_isSiteDiffEpigraph a b).isGLB

/-- Infimum representation of `siteL1Diff a b` over all epigraph-feasible matrices `d`. -/
theorem sInf_grandSum_isSiteDiffEpigraph (a b : Matrix I J ℝ) :
    sInf (PaperLib.UnitCommitment.grandSum '' {d : Matrix I J ℝ | IsSiteDiffEpigraph a b d}) =
      siteL1Diff a b :=
  (isGLB_grandSum_isSiteDiffEpigraph a b).csInf_eq
    ⟨siteL1Diff a b, ⟨_, isSiteDiffEpigraph_abs a b, grandSum_abs_sub_eq_siteL1Diff a b⟩⟩

end EpigraphSum

end EpigraphLinearization

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 × Fin 2` -/

section Witnesses

private def mat2 (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a₀₀ else a₀₁) else (if j = 0 then a₁₀ else a₁₁)

private lemma grandSum_mat2 (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ) :
    PaperLib.UnitCommitment.grandSum (mat2 a₀₀ a₀₁ a₁₀ a₁₁) = (a₀₀ + a₀₁) + (a₁₀ + a₁₁) := by
  rw [PaperLib.UnitCommitment.grandSum_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [mat2]

private lemma siteL1Diff_mat2 (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℝ) :
    siteL1Diff (mat2 a₀₀ a₀₁ a₁₀ a₁₁) (mat2 b₀₀ b₀₁ b₁₀ b₁₁) =
      (|a₀₀ - b₀₀| + |a₀₁ - b₀₁|) + (|a₁₀ - b₁₀| + |a₁₁ - b₁₁|) := by
  rw [siteL1Diff_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [mat2]

private lemma globalL1Diff_mat2 (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℝ) :
    globalL1Diff (mat2 a₀₀ a₀₁ a₁₀ a₁₁) (mat2 b₀₀ b₀₁ b₁₀ b₁₁) =
      |(a₀₀ + a₀₁) - (b₀₀ + b₀₁)| + |(a₁₀ + a₁₁) - (b₁₀ + b₁₁)| := by
  rw [globalL1Diff_def, Fin.sum_univ_two]
  simp [PaperLib.UnitCommitment.rowSum_apply, Fin.sum_univ_two, mat2]

private lemma mat2_nonneg_of {a₀₀ a₀₁ a₁₀ a₁₁ : ℝ}
    (h₀₀ : 0 ≤ a₀₀) (h₀₁ : 0 ≤ a₀₁) (h₁₀ : 0 ≤ a₁₀) (h₁₁ : 0 ≤ a₁₁) :
    ∀ i j, 0 ≤ mat2 a₀₀ a₀₁ a₁₀ a₁₁ i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat2, h₀₀, h₀₁, h₁₀, h₁₁]

/-- Non-vacuous strict-gap witness on `Fin 2 × Fin 2`: nonnegative allocations `a, b` with
opposite-sign discrepancies in row `0` yield `0 < wmapeGlobal a b < wmapeSite a b`. -/
theorem exists_fin2_wmapeGlobal_lt_wmapeSite :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 ≤ a i j) ∧ (∀ i j, 0 ≤ b i j) ∧
        0 < PaperLib.UnitCommitment.grandSum a ∧
        0 < wmapeGlobal a b ∧ wmapeGlobal a b < wmapeSite a b := by
  refine ⟨mat2 2 0 1 1, mat2 0 1 1 1, mat2_nonneg_of (by norm_num) le_rfl (by norm_num)
    (by norm_num), mat2_nonneg_of le_rfl (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [grandSum_mat2]; norm_num
  · rw [wmapeGlobal_eq_globalL1Diff_div, globalL1Diff_mat2, grandSum_mat2]; norm_num
  · rw [wmapeGlobal_eq_globalL1Diff_div, wmapeSite_def, globalL1Diff_mat2, siteL1Diff_mat2,
      grandSum_mat2]
    norm_num

/-- Non-vacuous equality witness on `Fin 2 × Fin 2`: nonnegative allocations `a, b` with same-sign
discrepancies in every row satisfy `0 < wmapeGlobal a b = wmapeSite a b`. -/
theorem exists_fin2_wmapeGlobal_eq_wmapeSite :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 ≤ a i j) ∧ (∀ i j, 0 ≤ b i j) ∧
        0 < PaperLib.UnitCommitment.grandSum a ∧
        0 < wmapeGlobal a b ∧ wmapeGlobal a b = wmapeSite a b := by
  refine ⟨mat2 2 1 1 0, mat2 1 0 1 0, mat2_nonneg_of (by norm_num) (by norm_num) (by norm_num)
    le_rfl, mat2_nonneg_of (by norm_num) le_rfl (by norm_num) le_rfl, ?_, ?_, ?_⟩
  · rw [grandSum_mat2]; norm_num
  · rw [wmapeGlobal_eq_globalL1Diff_div, globalL1Diff_mat2, grandSum_mat2]; norm_num
  · rw [wmapeGlobal_eq_globalL1Diff_div, wmapeSite_def, globalL1Diff_mat2, siteL1Diff_mat2,
      grandSum_mat2]
    norm_num

/-- Sharpness witness for `0 ≤ PaperLib.UnitCommitment.grandSum a`: when
`PaperLib.UnitCommitment.grandSum a < 0`, reallocation across sites can reverse the inequality to
`wmapeSite a b < wmapeGlobal a b`. -/
theorem exists_fin2_wmapeSite_lt_wmapeGlobal_of_grandSum_neg :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℝ,
      PaperLib.UnitCommitment.grandSum a < 0 ∧ wmapeSite a b < wmapeGlobal a b := by
  refine ⟨mat2 1 (-2) 0 0, mat2 0 0 0 0, ?_, ?_⟩
  · rw [grandSum_mat2]; norm_num
  · rw [wmapeSite_def, wmapeGlobal_eq_globalL1Diff_div, siteL1Diff_mat2, globalL1Diff_mat2,
      grandSum_mat2]
    norm_num

/-- Sharpness witness for `0 < PaperLib.UnitCommitment.grandSum a`: when
`PaperLib.UnitCommitment.grandSum a = 0`, Lean's totalized division makes `wmapeSite a b = 0` and
`wmapeGlobal a b = wmapeSite a b` hold even though `a ≠ b` and row `0` has opposite-sign
discrepancies. -/
theorem exists_fin2_grandSum_zero_opposite_sign :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℝ,
      PaperLib.UnitCommitment.grandSum a = 0 ∧ a ≠ b ∧
        (∃ i j₁ j₂, 0 < a i j₁ - b i j₁ ∧ a i j₂ - b i j₂ < 0) ∧
        wmapeSite a b = 0 ∧ wmapeGlobal a b = wmapeSite a b := by
  refine ⟨mat2 1 (-1) 0 0, mat2 0 0 0 0, ?_, ?_, ⟨0, 0, 1, ?_, ?_⟩, ?_, ?_⟩
  · rw [grandSum_mat2]; norm_num
  · intro h
    have h00 : mat2 1 (-1) 0 0 0 0 = mat2 0 0 0 0 0 0 := congrFun (congrFun h 0) 0
    simp [mat2] at h00
  · simp [mat2]
  · simp [mat2]
  · rw [wmapeSite_def, grandSum_mat2]; norm_num
  · rw [wmapeGlobal_eq_globalL1Diff_div, wmapeSite_def, grandSum_mat2]; norm_num

/-- Non-vacuous tight and strictly slack epigraph witnesses on `Fin 2 × Fin 2`. -/
theorem exists_fin2_epigraph_tight_and_strict :
    ∃ a b dTight dSlack : Matrix (Fin 2) (Fin 2) ℝ,
      IsSiteDiffEpigraph a b dTight ∧ PaperLib.UnitCommitment.grandSum dTight = siteL1Diff a b ∧
      IsSiteDiffEpigraph a b dSlack ∧ siteL1Diff a b < PaperLib.UnitCommitment.grandSum dSlack := by
  refine ⟨mat2 2 0 1 1, mat2 0 1 1 1, mat2 2 1 0 0, mat2 3 1 0 0, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [mat2]
  · rw [grandSum_mat2, siteL1Diff_mat2]; norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [mat2]; norm_num
  · rw [grandSum_mat2, siteL1Diff_mat2]; norm_num

/-- Non-vacuous multi-period proxy telescoping witness on `Fin 2 × Fin 2` with constant grand sum
`4`, exhibiting strict inequality `0 < wmapeSite (a 2) (a 0) < ∑ k ∈ Finset.Ico 0 2, ...`. -/
theorem exists_fin2_telescope_strict :
    ∃ a : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ k, PaperLib.UnitCommitment.grandSum (a k) = 4) ∧
      0 < wmapeSite (a 2) (a 0) ∧
      wmapeSite (a 2) (a 0) < ∑ k ∈ Finset.Ico 0 2, wmapeSite (a (k + 1)) (a k) := by
  let a : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ match k with
    | 0 => mat2 2 0 1 1
    | 1 => mat2 0 2 1 1
    | _ => mat2 1 1 2 0
  refine ⟨a, fun k ↦ ?_, ?_, ?_⟩
  · cases k with
    | zero => rw [show a 0 = mat2 2 0 1 1 from rfl, grandSum_mat2]; norm_num
    | succ k' =>
      cases k' with
      | zero => rw [show a 1 = mat2 0 2 1 1 from rfl, grandSum_mat2]; norm_num
      | succ k'' => rw [show a (k'' + 2) = mat2 1 1 2 0 from rfl, grandSum_mat2]; norm_num
  · rw [wmapeSite_def, show a 0 = mat2 2 0 1 1 from rfl, show a 2 = mat2 1 1 2 0 from rfl,
      siteL1Diff_mat2, grandSum_mat2]
    norm_num
  · have hIco : Finset.Ico 0 2 = {0, 1} := by decide
    rw [hIco, Finset.sum_pair (by decide)]
    have ha0 : a 0 = mat2 2 0 1 1 := rfl
    have ha1 : a 1 = mat2 0 2 1 1 := rfl
    have ha2 : a 2 = mat2 1 1 2 0 := rfl
    simp only [wmapeSite_def, ha0, ha1, ha2, siteL1Diff_mat2, grandSum_mat2]
    norm_num

end Witnesses

end Optimization
