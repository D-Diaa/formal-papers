module

public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Convex.Jensen

/-!
# Bipartite Capacity-Constrained Sub-Stochastic Assignment Polytopes

Polyhedral and Birkhoff–von Neumann integrality theory under standard Lean axioms for bipartite
capacity-constrained sub-stochastic assignment polytopes over `Fin N → Fin K → ℝ`:

1. **Sub-stochastic and binary assignment sets**:
   - `Optimization.subStochasticSet`: matrices `w : Fin N → Fin K → ℝ` with entries in `[0, 1]`,
     column sums `∑ n, w n k ≤ 1`, and row sums `∑ k, w n k ≤ Kbar`.
   - `Optimization.binaryAssignmentSet`: `{0, 1}`-valued matrices satisfying the same column and
     row capacity inequalities.
   - Membership characterizations (`mem_subStochasticSet_iff`, `mem_binaryAssignmentSet_iff`),
     inclusion, zero membership, nonemptiness, convexity (`convex_subStochasticSet`), closedness,
     sup-norm unit-ball containment, compactness (`isCompact_subStochasticSet`), and finiteness of
     binary assignments (`finite_binaryAssignmentSet`).
2. **Birkhoff–von Neumann representation and extreme points**:
   - `Optimization.subStochasticSet_subset_convexHull_binary`: every sub-stochastic capacity-bounded
     matrix lies in the real convex hull of `binaryAssignmentSet N K Kbar`, proved by embedding into
     doubly stochastic matrices on `(Fin N × Fin Kbar) ⊕ Fin K` and applying Birkhoff's theorem
     (`exists_eq_sum_perm_of_mem_doublyStochastic`).
   - `Optimization.convexHull_binaryAssignmentSet_eq_subStochasticSet`: exact convex-hull
     identification `convexHull ℝ (binaryAssignmentSet N K Kbar) = subStochasticSet N K Kbar`.
   - `Optimization.extremePoints_subStochasticSet`: characterization of the extreme points of
     `subStochasticSet N K Kbar` as `binaryAssignmentSet N K Kbar`.
3. **Linear optimization attainment and exact binary integrality**:
   - `Optimization.exists_isMaxOn_subStochasticSet` and
     `Optimization.exists_isMinOn_subStochasticSet`: attainment of linear objectives over
     `subStochasticSet N K Kbar`.
   - `Optimization.exists_binary_isMaxOn_subStochasticSet` and
     `Optimization.exists_binary_isMinOn_subStochasticSet`: exact binary LP attainment over the
     sub-stochastic relaxation.
4. **Non-vacuity and fractional midpoint witnesses**:
   - Concrete `N = 2, K = 2, Kbar = 1` half-integral matrix `fun _ _ ↦ (1 / 2 : ℝ)` establishing
     strict inclusion `binaryAssignmentSet 2 2 1 ⊂ subStochasticSet 2 2 1` and explicit midpoint
     representation by two binary schedules, together with a rectangular `N = 3, K = 2, Kbar = 1`
     fractional witness.

## Main declarations

- `Optimization.subStochasticSet`, `Optimization.subStochasticSet_def`,
  `Optimization.mem_subStochasticSet_iff`, `Optimization.binaryAssignmentSet`,
  `Optimization.binaryAssignmentSet_def`, `Optimization.mem_binaryAssignmentSet_iff`,
  `Optimization.binaryAssignmentSet_subset_subStochasticSet`,
  `Optimization.zero_mem_subStochasticSet`, `Optimization.zero_mem_binaryAssignmentSet`,
  `Optimization.subStochasticSet_nonempty`, `Optimization.binaryAssignmentSet_nonempty`,
  `Optimization.convex_subStochasticSet`, `Optimization.subStochasticSet_subset_closedBall`,
  `Optimization.isClosed_subStochasticSet`, `Optimization.isCompact_subStochasticSet`,
  `Optimization.finite_binaryAssignmentSet`.
- `Optimization.subStochasticSet_subset_convexHull_binary`,
  `Optimization.convexHull_binaryAssignmentSet_eq_subStochasticSet`,
  `Optimization.extremePoints_subStochasticSet`.
- `Optimization.exists_isMaxOn_subStochasticSet`,
  `Optimization.exists_binary_isMaxOn_subStochasticSet`,
  `Optimization.exists_isMinOn_subStochasticSet`,
  `Optimization.exists_binary_isMinOn_subStochasticSet`.
- `Optimization.half_mem_subStochasticSet_two_two_one`,
  `Optimization.half_notMem_binaryAssignmentSet_two_two_one`,
  `Optimization.binaryAssignmentSet_ssubset_subStochasticSet_two_two_one`,
  `Optimization.half_eq_midpoint_binary_two_two_one`,
  `Optimization.third_mem_subStochasticSet_three_two_one`,
  `Optimization.third_notMem_binaryAssignmentSet_three_two_one`.
-/

public section

namespace Optimization

open Finset Matrix

section Polytope

/-- Bipartite capacity-constrained sub-stochastic assignment polytope: matrices
`w : Fin N → Fin K → ℝ` with entries in `[0, 1]`, column sums at most `1`, and row sums at most
`Kbar`. -/
def subStochasticSet (N K Kbar : ℕ) : Set (Fin N → Fin K → ℝ) :=
  {w | (∀ n k, 0 ≤ w n k ∧ w n k ≤ 1) ∧
    (∀ k, ∑ n, w n k ≤ 1) ∧ (∀ n, ∑ k, w n k ≤ Kbar)}

/-- Definitional unfolding of `subStochasticSet`. -/
theorem subStochasticSet_def (N K Kbar : ℕ) :
    subStochasticSet N K Kbar =
      {w : Fin N → Fin K → ℝ | (∀ n k, 0 ≤ w n k ∧ w n k ≤ 1) ∧
        (∀ k, ∑ n, w n k ≤ 1) ∧ (∀ n, ∑ k, w n k ≤ Kbar)} := by
  rfl

/-- Membership characterization for `subStochasticSet`. -/
@[simp, grind =]
theorem mem_subStochasticSet_iff {N K Kbar : ℕ} {w : Fin N → Fin K → ℝ} :
    w ∈ subStochasticSet N K Kbar ↔
      (∀ n k, 0 ≤ w n k ∧ w n k ≤ 1) ∧
        (∀ k, ∑ n, w n k ≤ 1) ∧ (∀ n, ∑ k, w n k ≤ Kbar) := by
  rfl

/-- Bipartite capacity-constrained binary assignment set: `{0, 1}`-valued matrices
`w : Fin N → Fin K → ℝ` with column sums at most `1` and row sums at most `Kbar`. -/
def binaryAssignmentSet (N K Kbar : ℕ) : Set (Fin N → Fin K → ℝ) :=
  {w | (∀ n k, w n k = 0 ∨ w n k = 1) ∧
    (∀ k, ∑ n, w n k ≤ 1) ∧ (∀ n, ∑ k, w n k ≤ Kbar)}

/-- Definitional unfolding of `binaryAssignmentSet`. -/
theorem binaryAssignmentSet_def (N K Kbar : ℕ) :
    binaryAssignmentSet N K Kbar =
      {w : Fin N → Fin K → ℝ | (∀ n k, w n k = 0 ∨ w n k = 1) ∧
        (∀ k, ∑ n, w n k ≤ 1) ∧ (∀ n, ∑ k, w n k ≤ Kbar)} := by
  rfl

/-- Membership characterization for `binaryAssignmentSet`. -/
@[simp, grind =]
theorem mem_binaryAssignmentSet_iff {N K Kbar : ℕ} {w : Fin N → Fin K → ℝ} :
    w ∈ binaryAssignmentSet N K Kbar ↔
      (∀ n k, w n k = 0 ∨ w n k = 1) ∧
        (∀ k, ∑ n, w n k ≤ 1) ∧ (∀ n, ∑ k, w n k ≤ Kbar) := by
  rfl

/-- Every binary capacity-constrained assignment lies in `subStochasticSet N K Kbar`. -/
theorem binaryAssignmentSet_subset_subStochasticSet (N K Kbar : ℕ) :
    binaryAssignmentSet N K Kbar ⊆ subStochasticSet N K Kbar := by
  intro w hw
  rw [mem_binaryAssignmentSet_iff] at hw
  rw [mem_subStochasticSet_iff]
  rcases hw with ⟨hbin, hcol, hrow⟩
  refine ⟨fun n k ↦ ?_, hcol, hrow⟩
  rcases hbin n k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The zero matrix belongs to `binaryAssignmentSet N K Kbar`. -/
theorem zero_mem_binaryAssignmentSet (N K Kbar : ℕ) :
    (0 : Fin N → Fin K → ℝ) ∈ binaryAssignmentSet N K Kbar := by
  simp

/-- The zero matrix belongs to `subStochasticSet N K Kbar`. -/
theorem zero_mem_subStochasticSet (N K Kbar : ℕ) :
    (0 : Fin N → Fin K → ℝ) ∈ subStochasticSet N K Kbar :=
  binaryAssignmentSet_subset_subStochasticSet N K Kbar
    (zero_mem_binaryAssignmentSet N K Kbar)

/-- `binaryAssignmentSet N K Kbar` is nonempty. -/
theorem binaryAssignmentSet_nonempty (N K Kbar : ℕ) :
    (binaryAssignmentSet N K Kbar).Nonempty :=
  ⟨0, zero_mem_binaryAssignmentSet N K Kbar⟩

/-- `subStochasticSet N K Kbar` is nonempty. -/
theorem subStochasticSet_nonempty (N K Kbar : ℕ) :
    (subStochasticSet N K Kbar).Nonempty :=
  ⟨0, zero_mem_subStochasticSet N K Kbar⟩

/-- `subStochasticSet N K Kbar` is convex over `ℝ`. -/
theorem convex_subStochasticSet (N K Kbar : ℕ) :
    Convex ℝ (subStochasticSet N K Kbar) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_subStochasticSet_iff] at hw₁ hw₂ ⊢
  rcases hw₁ with ⟨h01₁, hcol₁, hrow₁⟩
  rcases hw₂ with ⟨h01₂, hcol₂, hrow₂⟩
  refine ⟨fun n k ↦ ⟨?_, ?_⟩, fun k ↦ ?_, fun n ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (h01₁ n k).1) (mul_nonneg hb (h01₂ n k).1)
  · calc
      a * w₁ n k + b * w₂ n k ≤ a * 1 + b * 1 := by
        gcongr
        · exact (h01₁ n k).2
        · exact (h01₂ n k).2
      _ = 1 := by simp [hab]
  · calc
      ∑ n, (a * w₁ n k + b * w₂ n k)
          = a * ∑ n, w₁ n k + b * ∑ n, w₂ n k := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by
            gcongr
            · exact hcol₁ k
            · exact hcol₂ k
      _ = 1 := by simp [hab]
  · calc
      ∑ k, (a * w₁ n k + b * w₂ n k)
          = a * ∑ k, w₁ n k + b * ∑ k, w₂ n k := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ a * (Kbar : ℝ) + b * (Kbar : ℝ) := by
            gcongr
            · exact hrow₁ n
            · exact hrow₂ n
      _ = (Kbar : ℝ) := by
            rw [← add_mul, hab, one_mul]

/-- Every element of `subStochasticSet N K Kbar` lies in the unit closed ball around `0` in the
sup norm on `Fin N → Fin K → ℝ`. -/
theorem subStochasticSet_subset_closedBall (N K Kbar : ℕ) :
    subStochasticSet N K Kbar ⊆ Metric.closedBall (0 : Fin N → Fin K → ℝ) 1 := by
  intro w hw
  rw [mem_subStochasticSet_iff] at hw
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro n
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hw.1 n k).1], (hw.1 n k).2⟩

/-- `subStochasticSet N K Kbar` is closed in `Fin N → Fin K → ℝ`. -/
theorem isClosed_subStochasticSet (N K Kbar : ℕ) :
    IsClosed (subStochasticSet N K Kbar) := by
  have hEq : subStochasticSet N K Kbar =
      (⋂ n : Fin N, ⋂ k : Fin K, {w : Fin N → Fin K → ℝ | 0 ≤ w n k}) ∩
      (⋂ n : Fin N, ⋂ k : Fin K, {w : Fin N → Fin K → ℝ | w n k ≤ 1}) ∩
      (⋂ k : Fin K, {w : Fin N → Fin K → ℝ | ∑ n, w n k ≤ 1}) ∩
      (⋂ n : Fin N, {w : Fin N → Fin K → ℝ | ∑ k, w n k ≤ (Kbar : ℝ)}) := by
    ext w
    simp only [mem_subStochasticSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, forall_and]
    tauto
  rw [hEq]
  refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_)
  · exact isClosed_iInter fun n ↦ isClosed_iInter fun k ↦
      isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun n ↦ isClosed_iInter fun k ↦
      isClosed_le (by fun_prop) continuous_const
  · exact isClosed_iInter fun k ↦
      isClosed_le (by fun_prop) continuous_const
  · exact isClosed_iInter fun n ↦
      isClosed_le (by fun_prop) continuous_const

/-- `subStochasticSet N K Kbar` is compact in `Fin N → Fin K → ℝ`. -/
theorem isCompact_subStochasticSet (N K Kbar : ℕ) :
    IsCompact (subStochasticSet N K Kbar) :=
  (isCompact_closedBall (0 : Fin N → Fin K → ℝ) 1).of_isClosed_subset
    (isClosed_subStochasticSet N K Kbar)
    (subStochasticSet_subset_closedBall N K Kbar)

/-- `binaryAssignmentSet N K Kbar` is finite. -/
theorem finite_binaryAssignmentSet (N K Kbar : ℕ) :
    (binaryAssignmentSet N K Kbar).Finite := by
  have hpi : {w : Fin N → Fin K → ℝ | ∀ n k, w n k ∈ ({0, 1} : Set ℝ)}.Finite :=
    Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦
      (Set.finite_singleton (1 : ℝ)).insert 0
  exact hpi.subset fun w hw n k ↦ (mem_binaryAssignmentSet_iff.mp hw).1 n k

end Polytope

section Birkhoff

private noncomputable def birkhoffLift {N K Kbar : ℕ} (w : Fin N → Fin K → ℝ) :
    Matrix ((Fin N × Fin Kbar) ⊕ Fin K) ((Fin N × Fin Kbar) ⊕ Fin K) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl (n, r), Sum.inl (n', r') =>
        if (n, r) = (n', r') then 1 - (∑ k, w n k) / (Kbar : ℝ) else 0
    | Sum.inl (n, _), Sum.inr k => w n k / (Kbar : ℝ)
    | Sum.inr k, Sum.inl (n, _) => w n k / (Kbar : ℝ)
    | Sum.inr k, Sum.inr k' =>
        if k = k' then 1 - ∑ n, w n k else 0

private lemma birkhoffLift_mem_doublyStochastic {N K Kbar : ℕ} (hKbar : 0 < Kbar)
    {w : Fin N → Fin K → ℝ} (hw : w ∈ subStochasticSet N K Kbar) :
    birkhoffLift w ∈ doublyStochastic ℝ ((Fin N × Fin Kbar) ⊕ Fin K) := by
  rw [mem_subStochasticSet_iff] at hw
  have hKpos : (0 : ℝ) < Kbar := Nat.cast_pos.mpr hKbar
  have hKne : (Kbar : ℝ) ≠ 0 := hKpos.ne'
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨n, r⟩ | k) (⟨n', r'⟩ | k') <;> simp only [birkhoffLift, Matrix.of_apply]
    · split_ifs
      · exact sub_nonneg.mpr ((div_le_one hKpos).mpr (hw.2.2 n))
      · exact le_rfl
    · exact div_nonneg (hw.1 n k').1 hKpos.le
    · exact div_nonneg (hw.1 n' k).1 hKpos.le
    · split_ifs
      · exact sub_nonneg.mpr (hw.2.1 k)
      · exact le_rfl
  · rintro (⟨n, r⟩ | k)
    · rw [Fintype.sum_sum_type]
      simp only [birkhoffLift, Matrix.of_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_div, sub_add_cancel]
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [birkhoffLift, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hKne, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, add_sub_cancel]
  · rintro (⟨n', r'⟩ | k')
    · rw [Fintype.sum_sum_type]
      simp only [birkhoffLift, Matrix.of_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_div, sub_add_cancel]
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [birkhoffLift, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hKne, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, add_sub_cancel]

private noncomputable def permAssignment {N K : ℕ} (Kbar : ℕ)
    (σ : Equiv.Perm ((Fin N × Fin Kbar) ⊕ Fin K)) : Fin N → Fin K → ℝ :=
  fun n k ↦ ∑ r : Fin Kbar, σ.permMatrix ℝ (Sum.inl (n, r)) (Sum.inr k)

private lemma permAssignment_mem_binaryAssignmentSet (N K Kbar : ℕ)
    (σ : Equiv.Perm ((Fin N × Fin Kbar) ⊕ Fin K)) :
    permAssignment Kbar σ ∈ binaryAssignmentSet N K Kbar := by
  have hP : σ.permMatrix ℝ ∈ doublyStochastic ℝ ((Fin N × Fin Kbar) ⊕ Fin K) :=
    permMatrix_mem_doublyStochastic
  rw [mem_binaryAssignmentSet_iff]
  refine ⟨fun n k ↦ ?_, fun k ↦ ?_, fun n ↦ ?_⟩
  · have hsum : permAssignment Kbar σ n k =
        ((Finset.univ.filter fun r : Fin Kbar ↦ σ (Sum.inl (n, r)) = Sum.inr k).card : ℝ) := by
      simp [permAssignment, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun r : Fin Kbar ↦
        σ (Sum.inl (n, r)) = Sum.inr k).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have hinj := σ.injective (hr₁.trans hr₂.symm)
      exact (Prod.ext_iff.mp (Sum.inl.inj hinj)).2
    rw [hsum]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · left
      simp [h0]
    · right
      simp [h1]
  · calc
      ∑ n : Fin N, permAssignment Kbar σ n k
          = ∑ nr : Fin N × Fin Kbar, σ.permMatrix ℝ (Sum.inl nr) (Sum.inr k) :=
            (Fintype.sum_prod_type fun nr : Fin N × Fin Kbar ↦
              σ.permMatrix ℝ (Sum.inl nr) (Sum.inr k)).symm
      _ ≤ (∑ nr : Fin N × Fin Kbar, σ.permMatrix ℝ (Sum.inl nr) (Sum.inr k)) +
            ∑ k' : Fin K, σ.permMatrix ℝ (Sum.inr k') (Sum.inr k) :=
            le_add_of_nonneg_right (Finset.sum_nonneg fun k' _ ↦
              nonneg_of_mem_doublyStochastic hP)
      _ = ∑ i : (Fin N × Fin Kbar) ⊕ Fin K, σ.permMatrix ℝ i (Sum.inr k) :=
            (Fintype.sum_sum_type fun i : (Fin N × Fin Kbar) ⊕ Fin K ↦
              σ.permMatrix ℝ i (Sum.inr k)).symm
      _ = 1 := sum_col_of_mem_doublyStochastic hP (Sum.inr k)
  · have hrow : ∀ r : Fin Kbar,
        ∑ k : Fin K, σ.permMatrix ℝ (Sum.inl (n, r)) (Sum.inr k) ≤ 1 := by
      intro r
      calc
        ∑ k : Fin K, σ.permMatrix ℝ (Sum.inl (n, r)) (Sum.inr k)
            ≤ (∑ nr' : Fin N × Fin Kbar, σ.permMatrix ℝ (Sum.inl (n, r)) (Sum.inl nr')) +
              ∑ k : Fin K, σ.permMatrix ℝ (Sum.inl (n, r)) (Sum.inr k) :=
              le_add_of_nonneg_left (Finset.sum_nonneg fun nr' _ ↦
                nonneg_of_mem_doublyStochastic hP)
        _ = ∑ j : (Fin N × Fin Kbar) ⊕ Fin K, σ.permMatrix ℝ (Sum.inl (n, r)) j :=
              (Fintype.sum_sum_type fun j : (Fin N × Fin Kbar) ⊕ Fin K ↦
                σ.permMatrix ℝ (Sum.inl (n, r)) j).symm
        _ = 1 := sum_row_of_mem_doublyStochastic hP (Sum.inl (n, r))
    calc
      ∑ k : Fin K, permAssignment Kbar σ n k
          = ∑ r : Fin Kbar, ∑ k : Fin K, σ.permMatrix ℝ (Sum.inl (n, r)) (Sum.inr k) :=
            Finset.sum_comm
      _ ≤ ∑ _r : Fin Kbar, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ hrow r
      _ = (Kbar : ℝ) := by simp

/-- **Birkhoff convex-hull representation**: every capacity-constrained sub-stochastic assignment
matrix lies in the real convex hull of `binaryAssignmentSet N K Kbar`. -/
theorem subStochasticSet_subset_convexHull_binary (N K Kbar : ℕ) :
    subStochasticSet N K Kbar ⊆ convexHull ℝ (binaryAssignmentSet N K Kbar) := by
  intro w hw
  rcases Nat.eq_zero_or_pos Kbar with rfl | hKbar
  · rw [mem_subStochasticSet_iff] at hw
    have hw0 : w = 0 := by
      ext n k
      have hsum : ∑ k' : Fin K, w n k' = 0 :=
        le_antisymm (by simpa using hw.2.2 n)
          (Finset.sum_nonneg fun k' _ ↦ (hw.1 n k').1)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ (hw.1 n k').1).mp hsum
        k (Finset.mem_univ k)
    rw [hw0]
    exact subset_convexHull ℝ _ (zero_mem_binaryAssignmentSet N K 0)
  · obtain ⟨c, hc0, hc1, hsum⟩ :=
      exists_eq_sum_perm_of_mem_doublyStochastic
        (birkhoffLift_mem_doublyStochastic hKbar hw)
    have hKne : (Kbar : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKbar).ne'
    have hweq : ∑ σ, c σ • permAssignment Kbar σ = w := by
      ext n k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, permAssignment, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hblock : ∀ r : Fin Kbar,
          (∑ σ : Equiv.Perm ((Fin N × Fin Kbar) ⊕ Fin K),
            c σ * σ.permMatrix ℝ (Sum.inl (n, r)) (Sum.inr k)) =
          w n k / (Kbar : ℝ) := by
        intro r
        have hentry := congr_fun (congr_fun hsum (Sum.inl (n, r))) (Sum.inr k)
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, birkhoffLift] using hentry
      simp_rw [hblock]
      simp [mul_div_cancel₀ _ hKne]
    exact mem_convexHull_of_exists_fintype c (permAssignment Kbar) hc0 hc1
      (permAssignment_mem_binaryAssignmentSet N K Kbar) hweq

/-- The real convex hull of `binaryAssignmentSet N K Kbar` equals `subStochasticSet N K Kbar`. -/
theorem convexHull_binaryAssignmentSet_eq_subStochasticSet (N K Kbar : ℕ) :
    convexHull ℝ (binaryAssignmentSet N K Kbar) = subStochasticSet N K Kbar :=
  Set.Subset.antisymm
    (convexHull_min (binaryAssignmentSet_subset_subStochasticSet N K Kbar)
      (convex_subStochasticSet N K Kbar))
    (subStochasticSet_subset_convexHull_binary N K Kbar)

/-- The extreme points of `subStochasticSet N K Kbar` are precisely
`binaryAssignmentSet N K Kbar`. -/
theorem extremePoints_subStochasticSet (N K Kbar : ℕ) :
    Set.extremePoints ℝ (subStochasticSet N K Kbar) = binaryAssignmentSet N K Kbar := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← convexHull_binaryAssignmentSet_eq_subStochasticSet]
    exact extremePoints_convexHull_subset
  · intro w hw
    refine ⟨binaryAssignmentSet_subset_subStochasticSet N K Kbar hw,
      fun w₁ hw₁ w₂ hw₂ hseg ↦ ?_⟩
    rw [mem_binaryAssignmentSet_iff] at hw
    rw [mem_subStochasticSet_iff] at hw₁ hw₂
    rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
    ext n k
    rcases hw.1 n k with h0 | h1
    · have hcomb : a * w₁ n k + b * w₂ n k = 0 := by simpa using h0
      have ha_prod : a * w₁ n k = 0 :=
        le_antisymm (by linarith [mul_nonneg hb.le (hw₂.1 n k).1])
          (mul_nonneg ha.le (hw₁.1 n k).1)
      have hw₁0 : w₁ n k = 0 := (mul_eq_zero.mp ha_prod).resolve_left ha.ne'
      simp [hw₁0, h0]
    · have hcomb : a * (1 - w₁ n k) + b * (1 - w₂ n k) = 0 := by
        have h1' : a * w₁ n k + b * w₂ n k = 1 := by simpa using h1
        linarith
      have h1w₁ : 0 ≤ 1 - w₁ n k := sub_nonneg.mpr (hw₁.1 n k).2
      have h1w₂ : 0 ≤ 1 - w₂ n k := sub_nonneg.mpr (hw₂.1 n k).2
      have ha_prod : a * (1 - w₁ n k) = 0 :=
        le_antisymm (by linarith [mul_nonneg hb.le h1w₂]) (mul_nonneg ha.le h1w₁)
      have hw₁1 : w₁ n k = 1 := by
        linarith [(mul_eq_zero.mp ha_prod).resolve_left ha.ne']
      simp [hw₁1, h1]

end Birkhoff

section LinearOptimization

/-- Any linear objective `fun w ↦ ∑ n, ∑ k, w n k * c n k` attains its maximum on
`subStochasticSet N K Kbar`. -/
theorem exists_isMaxOn_subStochasticSet (N K Kbar : ℕ) (c : Fin N → Fin K → ℝ) :
    ∃ w ∈ subStochasticSet N K Kbar,
      IsMaxOn (fun w ↦ ∑ n, ∑ k, w n k * c n k) (subStochasticSet N K Kbar) w := by
  have hcont : Continuous (fun w : Fin N → Fin K → ℝ ↦ ∑ n, ∑ k, w n k * c n k) := by
    fun_prop
  exact (isCompact_subStochasticSet N K Kbar).exists_isMaxOn
    (subStochasticSet_nonempty N K Kbar) hcont.continuousOn

/-- **Exact binary LP attainment (maximization)**: for any weight matrix `c : Fin N → Fin K → ℝ`,
there exists a binary assignment `wb ∈ binaryAssignmentSet N K Kbar` that maximizes
`fun w ↦ ∑ n, ∑ k, w n k * c n k` over `subStochasticSet N K Kbar`. -/
theorem exists_binary_isMaxOn_subStochasticSet (N K Kbar : ℕ) (c : Fin N → Fin K → ℝ) :
    ∃ wb ∈ binaryAssignmentSet N K Kbar,
      IsMaxOn (fun w ↦ ∑ n, ∑ k, w n k * c n k) (subStochasticSet N K Kbar) wb := by
  obtain ⟨wStar, hwStar, hwMax⟩ := exists_isMaxOn_subStochasticSet N K Kbar c
  have hconv : ConvexOn ℝ Set.univ (fun w : Fin N → Fin K → ℝ ↦ ∑ n, ∑ k, w n k * c n k) := by
    refine ⟨convex_univ, fun w₁ _ w₂ _ a b _ _ _ ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, le_rfl]
  obtain ⟨wb, hwb, hle⟩ := hconv.exists_ge_of_mem_convexHull (Set.subset_univ _)
    (subStochasticSet_subset_convexHull_binary N K Kbar hwStar)
  exact ⟨wb, hwb, fun w hw ↦ (hwMax hw).trans hle⟩

/-- Any linear objective `fun w ↦ ∑ n, ∑ k, w n k * c n k` attains its minimum on
`subStochasticSet N K Kbar`. -/
theorem exists_isMinOn_subStochasticSet (N K Kbar : ℕ) (c : Fin N → Fin K → ℝ) :
    ∃ w ∈ subStochasticSet N K Kbar,
      IsMinOn (fun w ↦ ∑ n, ∑ k, w n k * c n k) (subStochasticSet N K Kbar) w := by
  have hcont : Continuous (fun w : Fin N → Fin K → ℝ ↦ ∑ n, ∑ k, w n k * c n k) := by
    fun_prop
  exact (isCompact_subStochasticSet N K Kbar).exists_isMinOn
    (subStochasticSet_nonempty N K Kbar) hcont.continuousOn

/-- **Exact binary LP attainment (minimization)**: for any weight matrix `c : Fin N → Fin K → ℝ`,
there exists a binary assignment `wb ∈ binaryAssignmentSet N K Kbar` that minimizes
`fun w ↦ ∑ n, ∑ k, w n k * c n k` over `subStochasticSet N K Kbar`. -/
theorem exists_binary_isMinOn_subStochasticSet (N K Kbar : ℕ) (c : Fin N → Fin K → ℝ) :
    ∃ wb ∈ binaryAssignmentSet N K Kbar,
      IsMinOn (fun w ↦ ∑ n, ∑ k, w n k * c n k) (subStochasticSet N K Kbar) wb := by
  obtain ⟨wb, hwb, hmax⟩ := exists_binary_isMaxOn_subStochasticSet N K Kbar (-c)
  refine ⟨wb, hwb, fun w hw ↦ ?_⟩
  have hle : ∑ n, ∑ k, w n k * (-c n k) ≤ ∑ n, ∑ k, wb n k * (-c n k) := hmax hw
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hle
  exact hle

end LinearOptimization

section Witnesses

/-- The half-integral `2 × 2` matrix `fun _ _ ↦ (1 / 2 : ℝ)` belongs to
`subStochasticSet 2 2 1`. -/
theorem half_mem_subStochasticSet_two_two_one :
    (fun _ _ ↦ (1 / 2 : ℝ)) ∈ subStochasticSet 2 2 1 := by
  rw [mem_subStochasticSet_iff]
  refine ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · norm_num
  · norm_num

/-- The half-integral `2 × 2` matrix `fun _ _ ↦ (1 / 2 : ℝ)` does not belong to
`binaryAssignmentSet 2 2 1`. -/
theorem half_notMem_binaryAssignmentSet_two_two_one :
    (fun _ _ ↦ (1 / 2 : ℝ)) ∉ binaryAssignmentSet 2 2 1 := by
  rw [mem_binaryAssignmentSet_iff]
  rintro ⟨hbin, -, -⟩
  rcases hbin 0 0 with h0 | h1
  · norm_num at h0
  · norm_num at h1

/-- Strict inclusion `binaryAssignmentSet 2 2 1 ⊂ subStochasticSet 2 2 1`. -/
theorem binaryAssignmentSet_ssubset_subStochasticSet_two_two_one :
    binaryAssignmentSet 2 2 1 ⊂ subStochasticSet 2 2 1 :=
  (Set.ssubset_iff_of_subset (binaryAssignmentSet_subset_subStochasticSet 2 2 1)).mpr
    ⟨fun _ _ ↦ (1 / 2 : ℝ), half_mem_subStochasticSet_two_two_one,
      half_notMem_binaryAssignmentSet_two_two_one⟩

/-- The half-integral matrix `fun _ _ ↦ (1 / 2 : ℝ)` is the explicit midpoint of two binary
schedules in `binaryAssignmentSet 2 2 1`. -/
theorem half_eq_midpoint_binary_two_two_one :
    ∃ w₀ ∈ binaryAssignmentSet 2 2 1, ∃ w₁ ∈ binaryAssignmentSet 2 2 1,
      (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ = (fun _ _ ↦ (1 / 2 : ℝ)) := by
  let w₀ : Fin 2 → Fin 2 → ℝ := fun n k ↦ if n = k then 1 else 0
  let w₁ : Fin 2 → Fin 2 → ℝ := fun n k ↦ if n ≠ k then 1 else 0
  refine ⟨w₀, ?_, w₁, ?_, ?_⟩
  · rw [mem_binaryAssignmentSet_iff]
    refine ⟨fun n k ↦ ?_, fun k ↦ ?_, fun n ↦ ?_⟩
    · by_cases h : n = k <;> simp [w₀, h]
    · fin_cases k <;> simp [w₀]
    · fin_cases n <;> simp [w₀]
  · rw [mem_binaryAssignmentSet_iff]
    refine ⟨fun n k ↦ ?_, fun k ↦ ?_, fun n ↦ ?_⟩
    · by_cases h : n = k <;> simp [w₁, h]
    · fin_cases k <;> simp [w₁]
    · fin_cases n <;> simp [w₁]
  · ext n k
    fin_cases n <;> fin_cases k <;> simp [w₀, w₁]

/-- The rectangular `3 × 2` fractional matrix `fun _ _ ↦ (1 / 3 : ℝ)` belongs to
`subStochasticSet 3 2 1`. -/
theorem third_mem_subStochasticSet_three_two_one :
    (fun _ _ ↦ (1 / 3 : ℝ)) ∈ subStochasticSet 3 2 1 := by
  rw [mem_subStochasticSet_iff]
  refine ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · norm_num
  · norm_num

/-- The rectangular `3 × 2` fractional matrix `fun _ _ ↦ (1 / 3 : ℝ)` does not belong to
`binaryAssignmentSet 3 2 1`. -/
theorem third_notMem_binaryAssignmentSet_three_two_one :
    (fun _ _ ↦ (1 / 3 : ℝ)) ∉ binaryAssignmentSet 3 2 1 := by
  rw [mem_binaryAssignmentSet_iff]
  rintro ⟨hbin, -, -⟩
  rcases hbin 0 0 with h0 | h1
  · norm_num at h0
  · norm_num at h1

end Witnesses

end Optimization
