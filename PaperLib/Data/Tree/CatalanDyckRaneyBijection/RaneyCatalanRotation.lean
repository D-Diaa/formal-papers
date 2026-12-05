module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Logic.Relation
public import TauCeti.Combinatorics.NoncrossingPartition.Basic

import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Raney's Cycle Lemma, Catalan Bijections, and Binary Tree Rotation Distance

This module develops four parts of Catalan combinatorics on binary trees, Dyck words,
ballot paths, and noncrossing partitions:

1. **Raney's Combinatorial Cycle Lemma** (`raneyCycleLemma_uniquePositivePrefixShift`):
   for every `m > 0` and integer sequence `x : Fin m → ℤ` with `∑ i, x i = 1`, there exists a
   unique cyclic shift `k : Fin m` all of whose nonempty prefix sums are strictly positive,
   characterized as the rightmost global minimizer of the prefix-sum profile of `x`.

2. **Raney Catalan Enumeration & Explicit Bijections**:
   - Cyclic orbit counting (`raneyOrbitEquiv`) proves that `raneyBallotPaths n` has cardinality
     `(2 * n).choose n / (n + 1)`.
   - Explicit bijections connect `raneyBallotPaths n` to `{p : DyckWord // p.semilength = n}`
     (`raneyBallotPathsEquivDyckWord`) and `BinaryTree.treesOfNumNodesEq n`
     (`raneyBallotPathsEquivBinaryTree`), yielding `binaryTreesSizeN_card_eq_catalan`.
   - An explicit recursive bijection `binaryTreeEquivNoncrossingPartition` identifies
     `BinaryTree.treesOfNumNodesEq n` with
     `TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))` via the decomposition at
     `x = max (P.1.part 0)` on `Fin (n + 1)`.

3. **Tree Rotations, Tamari Partial Order, and Rotation Diameter**:
   - Single right-rotation (`RightRotStep`), left-rotation (`LeftRotStep`), undirected adjacency
     (`RotationAdj`), and `k`-step rotation reachability (`RotDistLe`) on `BinaryTree Unit`.
   - Strict decrease of `leftSubtreePotential` yields well-foundedness, acyclicity, and
     antisymmetry of the Tamari order `TamariLe`.
   - Right-spine canonicalization (`rightRotDistLe_rightSpine`) yields the Sleator–Tarjan–Thurston
     diameter bound `sleatorTarjanThurston_rotationDiameter_le_twoN` (`≤ 2 * n - 2`).

4. **Small-Size Examples**:
   Concrete calculations for `n = 3` (`catalan 3 = 5`), a length-`5` Raney shift, the 5-vertex
   Tamari rotation pentagon, and `binaryTreeEquivNoncrossingPartition` on `rightSpine`.
-/

namespace Data.WContainerTreeWilf

open Finset

public section

/-! ### Section 1: Cyclic Shifts, Prefix Sums, and Raney's Cycle Lemma -/

/-- Cyclic shift of a finite integer sequence `x : Fin m → ℤ` by `k : Fin m`. -/
def cyclicShift {m : ℕ} (x : Fin m → ℤ) (k : Fin m) : Fin m → ℤ := fun i => x (i + k)

/-- Unapplied definitional equation for `cyclicShift`. -/
theorem cyclicShift_def {m : ℕ} (x : Fin m → ℤ) (k : Fin m) :
    cyclicShift x k = fun i => x (i + k) := by rfl

/-- Evaluation of `cyclicShift` at an index `i`. -/
@[simp] theorem cyclicShift_apply {m : ℕ} (x : Fin m → ℤ) (k i : Fin m) :
    cyclicShift x k i = x (i + k) := by rfl

/-- Shifting by `0` leaves a sequence unchanged. -/
@[simp] theorem cyclicShift_zero {m : ℕ} [NeZero m] (x : Fin m → ℤ) :
    cyclicShift x 0 = x := by funext i; simp [cyclicShift_apply]

/-- Composing two cyclic shifts adds the shift amounts modulo `m`. -/
@[simp] theorem cyclicShift_cyclicShift {m : ℕ} [NeZero m] (x : Fin m → ℤ) (k l : Fin m) :
    cyclicShift (cyclicShift x k) l = cyclicShift x (l + k) := by
  funext i; simp [cyclicShift_apply, add_assoc]

/-- The sum of all entries of a sequence is invariant under cyclic shifts. -/
theorem sum_cyclicShift {m : ℕ} [NeZero m] (x : Fin m → ℤ) (k : Fin m) :
    ∑ i : Fin m, cyclicShift x k i = ∑ i : Fin m, x i := by
  simpa [cyclicShift_apply] using Equiv.sum_comp (Equiv.addRight k) x

/-- The `r`-th prefix sum of `x : Fin m → ℤ`, summing over all `i : Fin m` with `i.1 < r`. -/
def prefixSum {m : ℕ} (x : Fin m → ℤ) (r : ℕ) : ℤ :=
  ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 < r), x i

/-- Unapplied definitional equation for `prefixSum`. -/
theorem prefixSum_def {m : ℕ} (x : Fin m → ℤ) :
    prefixSum x = fun r =>
      ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 < r), x i := by rfl

/-- The empty prefix sum is `0`. -/
@[simp] theorem prefixSum_zero {m : ℕ} (x : Fin m → ℤ) : prefixSum x 0 = 0 := by simp [prefixSum]

/-- The full prefix sum equals the total sum of `x`. -/
theorem prefixSum_full {m : ℕ} (x : Fin m → ℤ) : prefixSum x m = ∑ i : Fin m, x i := by
  unfold prefixSum; congr 1; ext i; simp

/-- Adding one more term to a prefix sum. -/
theorem prefixSum_succ {m : ℕ} (x : Fin m → ℤ) {r : ℕ} (hr : r < m) :
    prefixSum x (r + 1) = prefixSum x r + x ⟨r, hr⟩ := by
  unfold prefixSum
  have hsub : (Finset.univ : Finset (Fin m)).filter (fun i => i.1 < r + 1) =
      insert ⟨r, hr⟩ ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 < r)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [hsub, Finset.sum_insert, add_comm]; simp

private lemma prefixSum_split_le {m : ℕ} (x : Fin m → ℤ) {a b : ℕ} (hab : a ≤ b) :
    prefixSum x b = prefixSum x a +
      ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => a ≤ i.1 ∧ i.1 < b), x i := by
  unfold prefixSum
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
  congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; omega

private lemma fin_add_val_of_lt {m : ℕ} (i k : Fin m) (h : i.1 + k.1 < m) :
    (i + k).1 = i.1 + k.1 := Nat.mod_eq_of_lt h

private lemma fin_add_val_of_ge {m : ℕ} (i k : Fin m) (h : m ≤ i.1 + k.1) :
    (i + k).1 = i.1 + k.1 - m := by
  change (i.1 + k.1) % m = i.1 + k.1 - m
  rw [← Nat.mod_eq_of_lt (show i.1 + k.1 - m < m by omega)]
  conv_lhs => rw [show i.1 + k.1 = (i.1 + k.1 - m) + m by omega]
  exact Nat.add_mod_right _ m

/-- Prefix sum of a cyclic shift when `k.1 + r ≤ m` (no wrap-around). -/
theorem prefixSum_cyclicShift_of_le {m : ℕ} (x : Fin m → ℤ)
    (k : Fin m) {r : ℕ} (hr : k.1 + r ≤ m) :
    prefixSum (cyclicShift x k) r = prefixSum x (k.1 + r) - prefixSum x k.1 := by
  have hsplit := prefixSum_split_le x (Nat.le_add_right k.1 r)
  suffices h : prefixSum (cyclicShift x k) r =
      ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => k.1 ≤ j.1 ∧ j.1 < k.1 + r), x j by
    linarith
  unfold prefixSum
  refine Finset.sum_bij (fun i _ => i + k)
    (fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rw [fin_add_val_of_lt i k (by omega)]; omega)
    (fun _ _ _ _ h => add_right_cancel h)
    (fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj
      refine ⟨⟨j.1 - k.1, by omega⟩, by simp only [mem_filter, mem_univ, true_and]; omega, ?_⟩
      apply Fin.ext; rw [fin_add_val_of_lt ⟨j.1 - k.1, by omega⟩ k (by dsimp only; omega)]
      dsimp only; omega)
    (fun _ _ => rfl)

/-- Prefix sum of a cyclic shift when `m < k.1 + r` and `r ≤ m` (wrap-around). -/
theorem prefixSum_cyclicShift_of_gt {m : ℕ} (x : Fin m → ℤ)
    (k : Fin m) {r : ℕ} (hrm : r ≤ m) (hgt : m < k.1 + r) :
    prefixSum (cyclicShift x k) r =
      (∑ i : Fin m, x i) - prefixSum x k.1 + prefixSum x (k.1 + r - m) := by
  have h1 := prefixSum_split_le (cyclicShift x k) (a := m - k.1) (b := r) (by omega)
  have h2 : prefixSum (cyclicShift x k) (m - k.1) = (∑ i : Fin m, x i) - prefixSum x k.1 := by
    rw [prefixSum_cyclicShift_of_le x k (by omega), show k.1 + (m - k.1) = m by omega,
      prefixSum_full]
  have h3 : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => m - k.1 ≤ i.1 ∧ i.1 < r),
      cyclicShift x k i = prefixSum x (k.1 + r - m) := by
    unfold prefixSum
    refine Finset.sum_bij (fun i _ => i + k)
      (fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        rw [fin_add_val_of_ge i k (by omega)]; omega)
      (fun _ _ _ _ h => add_right_cancel h)
      (fun j hj => by
        simp only [mem_filter, mem_univ, true_and] at hj
        refine ⟨⟨j.1 + m - k.1, by omega⟩, by simp only [mem_filter, mem_univ, true_and]; omega, ?_⟩
        apply Fin.ext; rw [fin_add_val_of_ge ⟨j.1 + m - k.1, by omega⟩ k (by dsimp only; omega)]
        dsimp only; omega)
      (fun _ _ => rfl)
  linarith

/-- Predicate asserting that all nonempty prefix sums of `x : Fin m → ℤ` are strictly positive. -/
def HasPositivePrefixSums {m : ℕ} (x : Fin m → ℤ) : Prop :=
  ∀ r : Fin m, 0 < prefixSum x (r.1 + 1)

/-- Characterization of `HasPositivePrefixSums` via natural-number bounds `1 ≤ r ≤ m`. -/
theorem hasPositivePrefixSums_iff {m : ℕ} (x : Fin m → ℤ) :
    HasPositivePrefixSums x ↔ ∀ r : ℕ, 1 ≤ r → r ≤ m → 0 < prefixSum x r :=
  ⟨fun h r h1 hrm => by simpa [show r - 1 + 1 = r by omega] using h ⟨r - 1, by omega⟩,
   fun h r => h (r.1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) r.2⟩

/-- When `∑ i, x i = 1`, strict positivity of proper nonempty prefix sums (`1 ≤ r < m`)
is equivalent to strict positivity of all nonempty prefix sums (`1 ≤ r ≤ m`). -/
theorem hasPositivePrefixSums_iff_lt {m : ℕ} (x : Fin m → ℤ) (hsum : ∑ i : Fin m, x i = 1) :
    HasPositivePrefixSums x ↔ ∀ r : ℕ, 1 ≤ r → r < m → 0 < prefixSum x r := by
  rw [hasPositivePrefixSums_iff]
  refine ⟨fun h r h1 hlt => h r h1 (le_of_lt hlt), fun h r h1 hle => ?_⟩
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact h r h1 hlt
  · rw [prefixSum_full, hsum]; omega

private lemma cyclicShift_posPrefix_iff_rightmostMin {m : ℕ} (hm : 0 < m)
    (x : Fin m → ℤ) (hsum : ∑ i : Fin m, x i = 1) (k : Fin m) :
    HasPositivePrefixSums (cyclicShift x k) ↔
      (∀ j : Fin m, j < k → prefixSum x k.1 ≤ prefixSum x j.1) ∧
      (∀ j : Fin m, k < j → prefixSum x k.1 < prefixSum x j.1) := by
  rw [hasPositivePrefixSums_iff]
  constructor
  · intro hpos
    refine ⟨fun j hjk => ?_, fun j hkj => ?_⟩
    · have hstep := hpos (m - k.1 + j.1) (by omega) (by omega)
      by_cases hj0 : j.1 = 0
      · rw [show m - k.1 + j.1 = m - k.1 by omega, prefixSum_cyclicShift_of_le x k (by omega),
          show k.1 + (m - k.1) = m by omega, prefixSum_full, hsum] at hstep
        rw [hj0, prefixSum_zero]; omega
      · rw [prefixSum_cyclicShift_of_gt x k (by omega) (by omega), hsum,
          show k.1 + (m - k.1 + j.1) - m = j.1 by omega] at hstep; omega
    · have hstep := hpos (j.1 - k.1) (by omega) (by omega)
      rw [prefixSum_cyclicShift_of_le x k (by omega),
        show k.1 + (j.1 - k.1) = j.1 by omega] at hstep
      omega
  · rintro ⟨hle, hlt⟩ r h1 hrm
    by_cases hkr : k.1 + r < m
    · rw [prefixSum_cyclicShift_of_le x k (le_of_lt hkr)]
      have hgt := hlt ⟨k.1 + r, hkr⟩ (Fin.mk_lt_mk.mpr (by omega)); dsimp only at hgt; omega
    · by_cases heq : k.1 + r = m
      · rw [prefixSum_cyclicShift_of_le x k (le_of_eq heq), heq, prefixSum_full, hsum]
        by_cases hk0 : k.1 = 0
        · rw [hk0, prefixSum_zero]; omega
        · have h0 := hle ⟨0, hm⟩ (Fin.mk_lt_mk.mpr (by omega))
          dsimp only at h0; rw [prefixSum_zero] at h0; omega
      · rw [prefixSum_cyclicShift_of_gt x k hrm (by omega), hsum]
        rcases eq_or_lt_of_le hrm with hrm_eq | hlt_m
        · rw [show k.1 + r - m = k.1 by omega]; omega
        · have hj := hle ⟨k.1 + r - m, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          dsimp only at hj; omega

/-- **Raney's Combinatorial Cycle Lemma**: for every `m > 0` and integer sequence `x : Fin m → ℤ`
with total sum `1`, there exists a unique cyclic shift `k : Fin m` all of whose nonempty prefix
sums are strictly positive. -/
theorem raneyCycleLemma_uniquePositivePrefixShift {m : ℕ} (hm : 0 < m)
    (x : Fin m → ℤ) (hsum : ∑ i : Fin m, x i = 1) :
    ∃! k : Fin m, ∀ r : ℕ, 1 ≤ r → r ≤ m →
      0 < ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 < r), x (i + k) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let f : Fin m → ℤ := fun j => prefixSum x j.1
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin m)) f Finset.univ_nonempty
  let S : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun j => f j = f j₀)
  have hS : S.Nonempty := ⟨j₀, by simp [S]⟩
  let k₀ : Fin m := S.max' hS
  have hk₀_val : f k₀ = f j₀ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hk₀_pos : HasPositivePrefixSums (cyclicShift x k₀) := by
    rw [cyclicShift_posPrefix_iff_rightmostMin hm x hsum k₀]
    refine ⟨fun j _ => by change f k₀ ≤ f j; rw [hk₀_val]; exact hj₀ j (Finset.mem_univ j),
      fun j hkj => ?_⟩
    change f k₀ < f j
    rcases lt_or_eq_of_le (show f k₀ ≤ f j by rw [hk₀_val]; exact hj₀ j (Finset.mem_univ j))
      with hlt | heq
    · exact hlt
    · exact absurd hkj (not_lt_of_ge (Finset.le_max' S j
        (by simp only [S, mem_filter, mem_univ, true_and]; rw [← heq, hk₀_val])))
  refine ⟨k₀, (hasPositivePrefixSums_iff (cyclicShift x k₀)).mp hk₀_pos, fun k hk => ?_⟩
  obtain ⟨hk_le, hk_lt⟩ := (cyclicShift_posPrefix_iff_rightmostMin hm x hsum k).mp
    ((hasPositivePrefixSums_iff (cyclicShift x k)).mpr hk)
  obtain ⟨hk₀_le, hk₀_lt⟩ := (cyclicShift_posPrefix_iff_rightmostMin hm x hsum k₀).mp hk₀_pos
  rcases lt_trichotomy k k₀ with hlt | rfl | hgt
  · have := hk_lt k₀ hlt; have := hk₀_le k hlt; omega
  · rfl
  · have := hk₀_lt k hgt; have := hk_le k₀ hgt; omega

/-- Reformulation of Raney's Cycle Lemma using `HasPositivePrefixSums` and `cyclicShift`. -/
theorem raneyCycleLemma_hasPositivePrefixSums_unique {m : ℕ} (hm : 0 < m)
    (x : Fin m → ℤ) (hsum : ∑ i : Fin m, x i = 1) :
    ∃! k : Fin m, HasPositivePrefixSums (cyclicShift x k) := by
  obtain ⟨k, hk, huniq⟩ := raneyCycleLemma_uniquePositivePrefixShift hm x hsum
  exact ⟨k, (hasPositivePrefixSums_iff (cyclicShift x k)).mpr hk,
    fun k' hk' => huniq k' ((hasPositivePrefixSums_iff (cyclicShift x k')).mp hk')⟩

/-! ### Section 2: Raney Ballot Paths, Orbit Counting, and Dyck/Tree Bijections -/

/-- A sequence taking values solely in `{+1, -1}`. -/
def IsUnitStepSeq {m : ℕ} (x : Fin m → ℤ) : Prop := ∀ i : Fin m, x i = 1 ∨ x i = -1

/-- Unfolding equivalence for `IsUnitStepSeq`. -/
theorem isUnitStepSeq_iff {m : ℕ} (x : Fin m → ℤ) :
    IsUnitStepSeq x ↔ ∀ i : Fin m, x i = 1 ∨ x i = -1 := Iff.rfl

/-- Indicator sequence sending elements of `S` to `+1` and its complement to `-1`. -/
def stepSeqOfFinset {m : ℕ} (S : Finset (Fin m)) : Fin m → ℤ := fun i => if i ∈ S then 1 else -1

/-- Evaluation of `stepSeqOfFinset`. -/
@[simp] theorem stepSeqOfFinset_apply {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    stepSeqOfFinset S i = if i ∈ S then 1 else -1 := by rfl

private lemma stepSeqOfFinset_injective (m : ℕ) :
    Function.Injective (stepSeqOfFinset (m := m)) := fun S T hST => by
  ext i; have hi := congrFun hST i; simp only [stepSeqOfFinset_apply] at hi
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp [h1, h2] at hi ⊢

private lemma sum_stepSeqOfFinset {m : ℕ} (S : Finset (Fin m)) :
    ∑ i : Fin m, stepSeqOfFinset S i = 2 * (S.card : ℤ) - (m : ℤ) := by
  have hcard : #{i : Fin m | i ∉ S} = m - S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i => i ∈ S)
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
      Fintype.card_fin] at h; omega
  have hle : S.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  simp only [stepSeqOfFinset_apply, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
    mul_neg, Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]; omega

/-- The finite set of all length-`(2 * n + 1)` `{+1, -1}`-sequences summing to `+1`. -/
def ballotSeqs (n : ℕ) : Finset (Fin (2 * n + 1) → ℤ) :=
  ((Finset.univ : Finset (Fin (2 * n + 1))).powersetCard (n + 1)).image stepSeqOfFinset

/-- Membership characterization for `ballotSeqs n`. -/
@[simp] theorem mem_ballotSeqs {n : ℕ} {x : Fin (2 * n + 1) → ℤ} :
    x ∈ ballotSeqs n ↔ IsUnitStepSeq x ∧ ∑ i : Fin (2 * n + 1), x i = 1 := by
  unfold ballotSeqs
  simp only [mem_image, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨S, hcard, rfl⟩
    exact ⟨fun i => by by_cases hi : i ∈ S <;> simp [stepSeqOfFinset_apply, hi],
      by rw [sum_stepSeqOfFinset, hcard]; push_cast; ring⟩
  · rintro ⟨hunit, hsum⟩
    let S : Finset (Fin (2 * n + 1)) := Finset.univ.filter (fun i => x i = 1)
    have hxeq : stepSeqOfFinset S = x := by
      funext i; rcases hunit i with h | h <;> simp [stepSeqOfFinset_apply, S, h]
    have hsum' := sum_stepSeqOfFinset S; rw [hxeq, hsum] at hsum'
    exact ⟨S, by omega, hxeq⟩

/-- Cardinality of `ballotSeqs n`: there are `Nat.choose (2 * n + 1) (n + 1)` ballot sequences. -/
theorem card_ballotSeqs (n : ℕ) : (ballotSeqs n).card = (2 * n + 1).choose (n + 1) := by
  unfold ballotSeqs
  rw [Finset.card_image_of_injective _ (stepSeqOfFinset_injective (2 * n + 1)),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The finite set of Raney ballot paths of semilength `n`: length-`(2 * n + 1)`
`{+1, -1}`-sequences summing to `+1` with all nonempty prefix sums strictly positive. -/
def raneyBallotPaths (n : ℕ) : Finset (Fin (2 * n + 1) → ℤ) :=
  (ballotSeqs n).filter (fun x => ∀ r : Fin (2 * n + 1), 0 < prefixSum x (r.1 + 1))

/-- Membership characterization for `raneyBallotPaths n`. -/
@[simp] theorem mem_raneyBallotPaths {n : ℕ} {x : Fin (2 * n + 1) → ℤ} :
    x ∈ raneyBallotPaths n ↔
      IsUnitStepSeq x ∧ ∑ i : Fin (2 * n + 1), x i = 1 ∧ HasPositivePrefixSums x := by
  unfold raneyBallotPaths HasPositivePrefixSums; simp only [mem_filter, mem_ballotSeqs, and_assoc]

/-- **Raney Orbit Bijection**: every sequence in `ballotSeqs n` is uniquely a cyclic shift of a
unique Raney ballot path in `raneyBallotPaths n`. -/
noncomputable def raneyOrbitEquiv (n : ℕ) :
    raneyBallotPaths n × Fin (2 * n + 1) ≃ ballotSeqs n where
  toFun pk :=
    let hp := mem_raneyBallotPaths.mp pk.1.2
    ⟨cyclicShift pk.1.1 pk.2,
      mem_ballotSeqs.mpr ⟨fun i => hp.1 (i + pk.2), by rw [sum_cyclicShift, hp.2.1]⟩⟩
  invFun x :=
    let hx := mem_ballotSeqs.mp x.2
    let huniq := raneyCycleLemma_hasPositivePrefixSums_unique (Nat.succ_pos (2 * n)) x.1 hx.2
    let k₀ : Fin (2 * n + 1) := Classical.choose huniq
    (⟨cyclicShift x.1 k₀, mem_raneyBallotPaths.mpr
      ⟨fun i => hx.1 (i + k₀), by rw [sum_cyclicShift, hx.2], (Classical.choose_spec huniq).1⟩⟩,
      -k₀)
  left_inv pk := by
    rcases pk with ⟨⟨p, hp⟩, k⟩
    have hp' := mem_raneyBallotPaths.mp hp
    let huniq := raneyCycleLemma_hasPositivePrefixSums_unique (Nat.succ_pos (2 * n))
      (cyclicShift p k) (by rw [sum_cyclicShift, hp'.2.1])
    have hk_neg : Classical.choose huniq = -k :=
      ((Classical.choose_spec huniq).2 (-k)
        (by simpa [cyclicShift_cyclicShift, neg_add_cancel] using hp'.2.2)).symm
    apply Prod.ext
    · apply Subtype.ext; dsimp only
      rw [hk_neg, cyclicShift_cyclicShift, neg_add_cancel, cyclicShift_zero]
    · dsimp only; rw [hk_neg, neg_neg]
  right_inv x := by
    apply Subtype.ext; dsimp only; rw [cyclicShift_cyclicShift, neg_add_cancel, cyclicShift_zero]

/-- Orbit counting identity:
`(raneyBallotPaths n).card * (2 * n + 1) = (2 * n + 1).choose (n + 1)`. -/
theorem raneyBallotPaths_card_mul (n : ℕ) :
    (raneyBallotPaths n).card * (2 * n + 1) = (2 * n + 1).choose (n + 1) := by
  simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, card_ballotSeqs] using
    Fintype.card_congr (raneyOrbitEquiv n)

/-- Raney's Catalan formula: `(n + 1) * #(raneyBallotPaths n) = (2 * n).choose n`. -/
theorem raneyBallotPaths_card_mul_succ (n : ℕ) :
    (n + 1) * (raneyBallotPaths n).card = (2 * n).choose n := by
  have hchoose : (2 * n + 1) * (2 * n).choose n = (2 * n + 1).choose (n + 1) * (n + 1) := by
    simpa [mul_comm] using Nat.add_one_mul_choose_eq (2 * n) n
  have horb := raneyBallotPaths_card_mul n
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2 * n)) <| by
    calc (2 * n + 1) * ((n + 1) * (raneyBallotPaths n).card)
        = ((raneyBallotPaths n).card * (2 * n + 1)) * (n + 1) := by ring
      _ = (2 * n + 1).choose (n + 1) * (n + 1) := by rw [horb]
      _ = (2 * n + 1) * (2 * n).choose n := hchoose.symm

/-- **Raney's Enumeration Theorem**: the number of Raney ballot paths of semilength `n` equals
`(2 * n).choose n / (n + 1)`. -/
theorem raneyBallotPaths_card_eq_choose_div (n : ℕ) :
    (raneyBallotPaths n).card = (2 * n).choose n / (n + 1) := by
  rw [← raneyBallotPaths_card_mul_succ n, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]

private def stepToInt : DyckStep → ℤ | .U => 1 | .D => -1

private def intToStep (z : ℤ) : DyckStep := if z = 1 then .U else .D

private lemma intToStep_stepToInt (s : DyckStep) : intToStep (stepToInt s) = s := by cases s <;> rfl

private lemma stepToInt_intToStep {z : ℤ} (hz : z = 1 ∨ z = -1) :
    stepToInt (intToStep z) = z := by rcases hz with rfl | rfl <;> rfl

private lemma raney_head_eq_one {n : ℕ} {x : Fin (2 * n + 1) → ℤ} (hx : x ∈ raneyBallotPaths n) :
    x 0 = 1 := by
  have hx' := mem_raneyBallotPaths.mp hx
  have hpos : 0 < prefixSum x 1 := hx'.2.2 ⟨0, Nat.succ_pos (2 * n)⟩
  rw [prefixSum_succ x (Nat.succ_pos (2 * n)), prefixSum_zero, zero_add] at hpos
  rcases hx'.1 0 with h1 | hm1
  · exact h1
  · exfalso; change 0 < x 0 at hpos; omega

private lemma prefixSum_ofFn_list {m : ℕ} (L : List DyckStep) (hL : L.length = m) (r : ℕ)
    (hr : r ≤ m) :
    prefixSum (fun i : Fin m => stepToInt (L[i.1]'(by omega))) r =
      ((L.take r).count DyckStep.U : ℤ) - ((L.take r).count DyckStep.D : ℤ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prefixSum_succ _ (by omega), ih (by omega),
      List.take_succ_eq_append_getElem (by omega), List.count_append, List.count_append]
    cases L[r]'(by omega) <;> simp [stepToInt] <;> ring

private lemma prefixSum_cons_one {n : ℕ} (x : Fin (2 * n + 1) → ℤ) (hx0 : x 0 = 1) (r : ℕ)
    (hr : r ≤ 2 * n) :
    prefixSum x (r + 1) = 1 + prefixSum (fun j : Fin (2 * n) => x j.succ) r := by
  induction r with
  | zero =>
    rw [prefixSum_succ x (Nat.succ_pos (2 * n)), prefixSum_zero, prefixSum_zero]
    change 0 + x 0 = 1 + 0; rw [hx0]; ring
  | succ r ih =>
    rw [prefixSum_succ x (by omega), ih (by omega), prefixSum_succ _ (by omega)]
    have hfin : (⟨r + 1, by omega⟩ : Fin (2 * n + 1)) = (⟨r, by omega⟩ : Fin (2 * n)).succ := rfl
    rw [hfin]; ring

private def dyckWordOfRaney {n : ℕ} (x : raneyBallotPaths n) :
    {p : DyckWord // p.semilength = n} :=
  let hx := mem_raneyBallotPaths.mp x.2
  let L : List DyckStep := List.ofFn (fun j : Fin (2 * n) => intToStep (x.1 j.succ))
  have hlen : L.length = 2 * n := List.length_ofFn
  have hpref : ∀ r : ℕ, r ≤ 2 * n →
      prefixSum x.1 (r + 1) =
        1 + ((L.take r).count DyckStep.U : ℤ) - ((L.take r).count DyckStep.D : ℤ) := by
    intro r hr
    rw [prefixSum_cons_one x.1 (raney_head_eq_one x.2) r hr]
    have heq : (fun j : Fin (2 * n) => x.1 j.succ) =
        (fun j : Fin (2 * n) => stepToInt (L[j.1]'(by omega))) := by
      funext j; simp only [L, List.getElem_ofFn]; exact (stepToInt_intToStep (hx.1 j.succ)).symm
    rw [heq, prefixSum_ofFn_list L hlen r hr]; ring
  have hcount_eq : L.count DyckStep.U = L.count DyckStep.D := by
    have hfull := hpref (2 * n) (le_refl _)
    rw [prefixSum_full, hx.2.1, List.take_of_length_le (by omega)] at hfull; omega
  have hcount_le : ∀ i : ℕ, (L.take i).count DyckStep.D ≤ (L.take i).count DyckStep.U := fun i => by
    by_cases hi : i ≤ 2 * n
    · have hpos : 0 < prefixSum x.1 (i + 1) := hx.2.2 ⟨i, by omega⟩
      rw [hpref i hi] at hpos; omega
    · rw [List.take_of_length_le (by omega), hcount_eq]
  ⟨⟨L, hcount_eq, hcount_le⟩, by
    have h2 : 2 * (⟨L, hcount_eq, hcount_le⟩ : DyckWord).semilength = 2 * n := by
      rw [DyckWord.two_mul_semilength_eq_length]; exact hlen
    omega⟩

private def raneyOfDyckWord {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    raneyBallotPaths n :=
  have hlen : p.1.toList.length = 2 * n := by rw [← DyckWord.two_mul_semilength_eq_length, p.2]
  let x : Fin (2 * n + 1) → ℤ :=
    Fin.cons 1 (fun j : Fin (2 * n) => stepToInt (p.1.toList[j.1]'(by omega)))
  have hpref : ∀ r : ℕ, r ≤ 2 * n →
      prefixSum x (r + 1) =
        1 + ((p.1.toList.take r).count DyckStep.U : ℤ) -
          ((p.1.toList.take r).count DyckStep.D : ℤ) := fun r hr => by
    rw [prefixSum_cons_one x rfl r hr]
    have hfun : (fun j : Fin (2 * n) => x j.succ) =
        (fun j : Fin (2 * n) => stepToInt (p.1.toList[j.1]'(by omega))) := by funext j; simp [x]
    rw [hfun, prefixSum_ofFn_list p.1.toList hlen r hr]; ring
  ⟨x, mem_raneyBallotPaths.mpr
    ⟨fun i => Fin.cases (Or.inl rfl)
        (fun j => by
          simp only [x, Fin.cons_succ]
          cases p.1.toList[j.1]'(by omega) <;> simp [stepToInt]) i,
     by rw [← prefixSum_full, hpref (2 * n) (le_refl _), List.take_of_length_le (by omega),
          p.1.count_U_eq_count_D]; ring,
     fun r => by rw [hpref r.1 (by omega)]; have := p.1.count_D_le_count_U r.1; omega⟩⟩

/-- Explicit bijection between Raney ballot paths of semilength `n` and Dyck words of
semilength `n`, obtained by deleting/prepending the initial `+1` step. -/
def raneyBallotPathsEquivDyckWord (n : ℕ) :
    raneyBallotPaths n ≃ {p : DyckWord // p.semilength = n} where
  toFun := dyckWordOfRaney
  invFun := raneyOfDyckWord
  left_inv x := by
    apply Subtype.ext; funext i
    refine Fin.cases (raney_head_eq_one x.2).symm (fun j => ?_) i
    dsimp only [raneyOfDyckWord, dyckWordOfRaney]
    simp only [Fin.cons_succ, List.getElem_ofFn]
    exact stepToInt_intToStep ((mem_raneyBallotPaths.mp x.2).1 j.succ)
  right_inv p := by
    apply Subtype.ext; apply DyckWord.ext
    have hlen : p.1.toList.length = 2 * n := by rw [← DyckWord.two_mul_semilength_eq_length, p.2]
    dsimp only [dyckWordOfRaney, raneyOfDyckWord]
    refine List.ext_getElem (by simp [hlen]) fun i _ _ => ?_
    simp only [List.getElem_ofFn, Fin.cons_succ]; exact intToStep_stepToInt _

/-- Explicit bijection between Raney ballot paths of semilength `n` and `n`-node binary trees,
obtained by composing `raneyBallotPathsEquivDyckWord` with Mathlib's `DyckWord`–`BinaryTree`
equivalence. -/
def raneyBallotPathsEquivBinaryTree (n : ℕ) :
    raneyBallotPaths n ≃ BinaryTree.treesOfNumNodesEq n :=
  (raneyBallotPathsEquivDyckWord n).trans (DyckWord.equivTreesOfNumNodesEq n)

/-- **Catalan Enumeration of Binary Trees via Raney's Cycle Lemma**:
the number of `n`-node binary trees equals both `(2 * n).choose n / (n + 1)` (derived from
Raney's orbit counting bijection) and `catalan n`. -/
theorem binaryTreesSizeN_card_eq_catalan (n : ℕ) :
    (BinaryTree.treesOfNumNodesEq n).card = (2 * n).choose n / (n + 1) ∧
    (BinaryTree.treesOfNumNodesEq n).card = catalan n := by
  have hraney : (BinaryTree.treesOfNumNodesEq n).card = (raneyBallotPaths n).card := by
    simpa [Fintype.card_coe] using Fintype.card_congr (raneyBallotPathsEquivBinaryTree n).symm
  exact ⟨by rw [hraney, raneyBallotPaths_card_eq_choose_div],
    BinaryTree.treesOfNumNodesEq_card_eq_catalan n⟩

/-! ### Section 3: Explicit Constructive Bijection to Noncrossing Partitions -/

/-- Recursive decomposition of `(n + 1)`-node binary trees into a split index `k : Fin (n + 1)`
and a pair of subtrees of sizes `k.1` and `n - k.1`. -/
def binaryTreeSplitEquiv (n : ℕ) :
    BinaryTree.treesOfNumNodesEq (n + 1) ≃
      Σ k : Fin (n + 1),
        BinaryTree.treesOfNumNodesEq k.1 × BinaryTree.treesOfNumNodesEq (n - k.1) where
  toFun t :=
    match ht_eq : t.1 with
    | .nil =>
      absurd (by simpa [ht_eq] using BinaryTree.mem_treesOfNumNodesEq.mp t.2)
        (Nat.zero_ne_add_one n)
    | .node () l r =>
      have hsum : l.numNodes + r.numNodes = n := by
        have h := BinaryTree.mem_treesOfNumNodesEq.mp t.2
        rw [ht_eq] at h; simp only [BinaryTree.numNodes] at h; omega
      ⟨⟨l.numNodes, by omega⟩,
        (⟨l, BinaryTree.mem_treesOfNumNodesEq.mpr rfl⟩,
         ⟨r, BinaryTree.mem_treesOfNumNodesEq.mpr (by dsimp only; omega)⟩)⟩
  invFun p :=
    ⟨BinaryTree.node () p.2.1.1 p.2.2.1, by
      rw [BinaryTree.mem_treesOfNumNodesEq]
      have h1 := BinaryTree.mem_treesOfNumNodesEq.mp p.2.1.2
      have h2 := BinaryTree.mem_treesOfNumNodesEq.mp p.2.2.2
      simp only [BinaryTree.numNodes, h1, h2]; omega⟩
  left_inv t := by
    rcases t with ⟨t, ht⟩
    cases t with
    | nil => exact absurd (BinaryTree.mem_treesOfNumNodesEq.mp ht) (Nat.zero_ne_add_one n)
    | node u l r => cases u; rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨l, hl⟩, ⟨r, hr⟩⟩
    have hl' : l.numNodes = k := BinaryTree.mem_treesOfNumNodesEq.mp hl
    subst hl'; rfl

private def finIioOrderIso {n : ℕ} (x : Fin (n + 1)) :
    ↥(Finset.univ : Finset (Fin x.1)) ≃o ↥(Finset.Iio x) where
  toFun i := ⟨⟨i.1.1, by omega⟩, Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr i.1.2)⟩
  invFun y := ⟨⟨y.1.1, Fin.lt_def.mp (Finset.mem_Iio.mp y.2)⟩, Finset.mem_univ _⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := by intro _ _; rfl

private def finIoiOrderIso {n : ℕ} (x : Fin (n + 1)) :
    ↥(Finset.univ : Finset (Fin (n - x.1))) ≃o ↥(Finset.Ioi x) where
  toFun j := ⟨⟨x.1 + 1 + j.1.1, by omega⟩, Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (by omega))⟩
  invFun y := ⟨⟨y.1.1 - (x.1 + 1), by have hy := Finset.mem_Ioi.mp y.2; omega⟩, Finset.mem_univ _⟩
  left_inv _ := by ext; dsimp only; omega
  right_inv y := by ext; have hy := Finset.mem_Ioi.mp y.2; dsimp only; omega
  map_rel_iff' := by intro a b; change x.1 + 1 + a.1.1 ≤ x.1 + 1 + b.1.1 ↔ a.1.1 ≤ b.1.1; omega

private lemma iic_union_ioi_eq_univ {n : ℕ} (x : Fin (n + 1)) :
    Finset.Iic x ∪ Finset.Ioi x = (Finset.univ : Finset (Fin (n + 1))) := by
  ext y; simp only [mem_union, mem_Iic, mem_Ioi, mem_univ, iff_true]; exact le_or_gt y x

private lemma iic_lt_ioi {n : ℕ} (x : Fin (n + 1)) :
    ∀ a ∈ Finset.Iic x, ∀ b ∈ Finset.Ioi x, a < b := fun _ ha _ hb =>
  lt_of_le_of_lt (Finset.mem_Iic.mp ha) (Finset.mem_Ioi.mp hb)

private lemma part_copy_eq {α : Type*} [DecidableEq α] {s t : Finset α}
    (P : Finpartition s) (h : s = t) (a : α) : (P.copy h).part a = P.part a := by subst h; rfl

private lemma isNoncrossing_copy {α : Type*} [LinearOrder α] {s t : Finset α}
    {P : Finpartition s} (hP : P.IsNoncrossing) (h : s = t) : (P.copy h).IsNoncrossing := by
  subst h; exact hP

private lemma ncp_part_subset_Iio_of_lt {n : ℕ}
    (P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (n + 1))))
    {x a : Fin (n + 1)} (hx : x ∈ P.1.part 0) (hmax : ∀ y ∈ P.1.part 0, y ≤ x)
    (ha : a < x) (ha0 : a ∉ P.1.part 0) : P.1.part a ⊆ Finset.Iio x := fun d hd => by
  rw [Finset.mem_Iio]; by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hxd
  · have h1 := P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ a)) hd
    have h2 := P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ 0)) hx
    exact ha0 (by rw [← h2, h1]; exact P.1.mem_part_self.mpr (Finset.mem_univ a))
  · have h0a : (0 : Fin (n + 1)) < a := (eq_or_lt_of_le (Fin.zero_le a)).resolve_left
      (fun h0 => ha0 (h0 ▸ P.1.mem_part_self.mpr (Finset.mem_univ 0)))
    have hnc := P.2.part_eq_part (Finset.mem_univ 0) (Finset.mem_univ a)
      (P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ 0)) hx).symm
      (P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ a)) hd).symm h0a ha hxd
    exact not_lt_of_ge (hmax d (by rw [hnc]; exact hd)) hxd

private lemma ncp_part_subset_Ioi_of_gt {n : ℕ}
    (P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (n + 1))))
    {x b : Fin (n + 1)} (hx : x ∈ P.1.part 0) (hmax : ∀ y ∈ P.1.part 0, y ≤ x)
    (hb : x < b) : P.1.part b ⊆ Finset.Ioi x := fun a ha => by
  rw [Finset.mem_Ioi]; by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hax
  · have hx0 := P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ 0)) hx
    exact not_lt_of_ge (hmax b (hx0 ▸ Finpartition.mem_part_comm.mp ha)) hb
  · rcases eq_or_lt_of_le (Fin.zero_le a) with h0 | h0a
    · subst h0; exact not_lt_of_ge (hmax b (Finpartition.mem_part_comm.mp ha)) hb
    · have hab := P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ b)) ha
      have hnc := P.2.part_eq_part (Finset.mem_univ 0) (Finset.mem_univ a)
        (P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ 0)) hx).symm hab h0a hax hb
      exact not_lt_of_ge (hmax b (by rw [hnc, hab]; exact P.1.mem_part_self.mpr (mem_univ b))) hb

private def adjoinMaxToZeroBlock {n : ℕ} {x : Fin (n + 1)} (hx : 0 < x)
    (L : TauCeti.NoncrossingPartition (Finset.Iio x)) :
    TauCeti.NoncrossingPartition (Finset.Iic x) := by
  have h0_mem : (0 : Fin (n + 1)) ∈ Finset.Iio x := Finset.mem_Iio.mpr hx
  let B₀ := L.1.part 0
  have hB₀_mem : B₀ ∈ L.1.parts := L.1.part_mem.mpr h0_mem
  have hx_not_mem : ∀ B ∈ L.1.parts, x ∉ B := fun B hB hxB =>
    lt_irrefl x (Finset.mem_Iio.mp (L.1.le hB hxB))
  let P : Finpartition (Finset.Iic x) :=
    { parts := insert (insert x B₀) (L.1.parts.erase B₀)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        simp only [mem_coe, mem_insert, mem_erase] at hA hB
        dsimp only [Function.onFun, id_eq]
        rcases hA with rfl | ⟨hAne, hAmem⟩ <;> rcases hB with rfl | ⟨hBne, hBmem⟩
        · exact absurd rfl hAB
        · exact Finset.disjoint_insert_left.mpr
            ⟨hx_not_mem B hBmem, L.1.disjoint hB₀_mem hBmem hBne.symm⟩
        · exact Finset.disjoint_insert_right.mpr
            ⟨hx_not_mem A hAmem, L.1.disjoint hAmem hB₀_mem hAne⟩
        · exact L.1.disjoint hAmem hBmem hAB
      sup_parts := by
        rw [Finset.sup_insert]
        have hsup : (insert B₀ (L.1.parts.erase B₀)).sup id = Finset.Iio x := by
          rw [Finset.insert_erase hB₀_mem, L.1.sup_parts]
        rw [Finset.sup_insert] at hsup
        ext y
        have hy : y ∈ B₀ ∨ y ∈ (L.1.parts.erase B₀).sup id ↔ y < x := by
          simpa [Finset.mem_union, Finset.mem_Iio] using Finset.ext_iff.mp hsup y
        simp only [id_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_Iic]
        refine ⟨by rintro ((rfl | h) | h)
                   · exact le_rfl
                   · exact le_of_lt (hy.mp (Or.inl h))
                   · exact le_of_lt (hy.mp (Or.inr h)), fun hle => ?_⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl (Or.inl rfl)
        · exact (hy.mpr hlt).elim (fun h => Or.inl (Or.inr h)) Or.inr
      bot_notMem := by
        simp only [Finset.bot_eq_empty, mem_insert, mem_erase, not_or]
        exact ⟨(Finset.insert_ne_empty x B₀).symm, fun h => L.1.bot_notMem h.2⟩ }
  refine ⟨P, Finpartition.isNoncrossing_iff.mpr fun A hA B hB a ha b hb c hc d hd hab hbc hcd => ?_⟩
  have hd_le : d ≤ x := Finset.mem_Iic.mp (P.le hB hd)
  have hc_lt : c < x := lt_of_lt_of_le hcd hd_le
  have hb_lt : b < x := lt_trans hbc hc_lt
  have ha_lt : a < x := lt_trans hab hb_lt
  simp only [P, mem_insert, mem_erase] at hA hB
  rcases hA with rfl | ⟨hAne, hAmem⟩ <;> rcases hB with rfl | ⟨hBne, hBmem⟩
  · rfl
  · exact absurd ((Finpartition.isNoncrossing_iff.mp L.2) B₀ hB₀_mem B hBmem a
      ((Finset.mem_insert.mp ha).resolve_left (ne_of_lt ha_lt)) b hb c
      ((Finset.mem_insert.mp hc).resolve_left (ne_of_lt hc_lt)) d hd hab hbc hcd).symm hBne
  · have hb' : b ∈ B₀ := (Finset.mem_insert.mp hb).resolve_left (ne_of_lt hb_lt)
    rcases eq_or_lt_of_le hd_le with rfl | hdx
    · rcases eq_or_lt_of_le (Fin.zero_le a) with h0a | h0a
      · subst h0a
        exact absurd (L.1.mem_part_self.mpr h0_mem)
          (Finset.disjoint_left.mp (L.1.disjoint hAmem hB₀_mem hAne) ha)
      · exact absurd ((Finpartition.isNoncrossing_iff.mp L.2) B₀ hB₀_mem A hAmem
          0 (L.1.mem_part_self.mpr h0_mem) a ha b hb' c hc h0a hab hbc).symm hAne
    · exact absurd ((Finpartition.isNoncrossing_iff.mp L.2) A hAmem B₀ hB₀_mem a ha b hb' c hc d
        ((Finset.mem_insert.mp hd).resolve_left (ne_of_lt hdx)) hab hbc hcd) hAne
  · exact (Finpartition.isNoncrossing_iff.mp L.2) A hAmem B hBmem a ha b hb c hc d hd hab hbc hcd

private lemma part_adjoinMaxToZeroBlock_zero {n : ℕ} {x : Fin (n + 1)} (hx : 0 < x)
    (L : TauCeti.NoncrossingPartition (Finset.Iio x)) :
    (adjoinMaxToZeroBlock hx L).1.part 0 = insert x (L.1.part 0) :=
  (adjoinMaxToZeroBlock hx L).1.part_eq_of_mem (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (L.1.mem_part_self.mpr (Finset.mem_Iio.mpr hx)))

private lemma part_adjoinMaxToZeroBlock_of_lt {n : ℕ} {x : Fin (n + 1)} (hx : 0 < x)
    (L : TauCeti.NoncrossingPartition (Finset.Iio x)) {a : Fin (n + 1)} (ha : a < x) :
    (adjoinMaxToZeroBlock hx L).1.part a =
      if a ∈ L.1.part 0 then insert x (L.1.part 0) else L.1.part a := by
  split_ifs with ha0
  · exact (adjoinMaxToZeroBlock hx L).1.part_eq_of_mem (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem ha0)
  · have hne : L.1.part a ≠ L.1.part 0 := fun h =>
      ha0 (h ▸ L.1.mem_part_self.mpr (Finset.mem_Iio.mpr ha))
    exact (adjoinMaxToZeroBlock hx L).1.part_eq_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, L.1.part_mem.mpr (mem_Iio.mpr ha)⟩))
      (L.1.mem_part_self.mpr (Finset.mem_Iio.mpr ha))

private lemma part_adjoinMaxToZeroBlock_self {n : ℕ} {x : Fin (n + 1)} (hx : 0 < x)
    (L : TauCeti.NoncrossingPartition (Finset.Iio x)) :
    (adjoinMaxToZeroBlock hx L).1.part x = insert x (L.1.part 0) :=
  (adjoinMaxToZeroBlock hx L).1.part_eq_of_mem (Finset.mem_insert_self _ _) (mem_insert_self x _)

private def combineNCP {n : ℕ} (x : Fin (n + 1))
    (L : TauCeti.NoncrossingPartition (Finset.Iio x))
    (R : TauCeti.NoncrossingPartition (Finset.Ioi x)) :
    TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (n + 1))) :=
  let L' : TauCeti.NoncrossingPartition (Finset.Iic x) :=
    if hx : 0 < x then adjoinMaxToZeroBlock hx L else ⊤
  ⟨(PaperLib.Finpartition.juxtapose
      (PaperLib.Finpartition.disjoint_of_forall_lt (iic_lt_ioi x)) L'.1 R.1).copy
      (iic_union_ioi_eq_univ x),
    isNoncrossing_copy
      (PaperLib.Finpartition.IsNoncrossing.juxtapose (iic_lt_ioi x) L'.2 R.2) _⟩

private lemma part_combineNCP_of_gt {n : ℕ} (x : Fin (n + 1))
    (L : TauCeti.NoncrossingPartition (Finset.Iio x))
    (R : TauCeti.NoncrossingPartition (Finset.Ioi x)) {b : Fin (n + 1)} (hb : x < b) :
    (combineNCP x L R).1.part b = R.1.part b := by
  unfold combineNCP; dsimp only
  rw [part_copy_eq,
    PaperLib.Finpartition.part_juxtapose_of_mem_right _ _ _ (Finset.mem_Ioi.mpr hb)]

private lemma part_combineNCP_zero {n : ℕ} (x : Fin (n + 1))
    (L : TauCeti.NoncrossingPartition (Finset.Iio x))
    (R : TauCeti.NoncrossingPartition (Finset.Ioi x)) :
    (combineNCP x L R).1.part 0 = if 0 < x then insert x (L.1.part 0) else {0} := by
  unfold combineNCP; dsimp only
  rw [part_copy_eq,
    PaperLib.Finpartition.part_juxtapose_of_mem_left _ _ _ (mem_Iic.mpr (Fin.zero_le x))]
  split_ifs with hx
  · exact part_adjoinMaxToZeroBlock_zero hx L
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hx) (Fin.zero_le x)
    rw [TauCeti.NoncrossingPartition.coe_top,
      Finpartition.part_top (mem_Iic.mpr (Fin.zero_le x)), hx0]
    ext y; simp only [mem_Iic, mem_singleton]
    exact ⟨fun h => le_antisymm h (Fin.zero_le y), fun h => h ▸ le_rfl⟩

private lemma part_combineNCP_of_lt {n : ℕ} {x : Fin (n + 1)} (hx : 0 < x)
    (L : TauCeti.NoncrossingPartition (Finset.Iio x))
    (R : TauCeti.NoncrossingPartition (Finset.Ioi x)) {a : Fin (n + 1)} (ha : a < x) :
    (combineNCP x L R).1.part a =
      if a ∈ L.1.part 0 then insert x (L.1.part 0) else L.1.part a := by
  unfold combineNCP; dsimp only
  rw [part_copy_eq,
    PaperLib.Finpartition.part_juxtapose_of_mem_left _ _ _ (mem_Iic.mpr (le_of_lt ha))]
  simp only [hx, ↓reduceDIte]; exact part_adjoinMaxToZeroBlock_of_lt hx L ha

private lemma part_combineNCP_self {n : ℕ} {x : Fin (n + 1)} (hx : 0 < x)
    (L : TauCeti.NoncrossingPartition (Finset.Iio x))
    (R : TauCeti.NoncrossingPartition (Finset.Ioi x)) :
    (combineNCP x L R).1.part x = insert x (L.1.part 0) := by
  unfold combineNCP; dsimp only
  rw [part_copy_eq,
    PaperLib.Finpartition.part_juxtapose_of_mem_left _ _ _ (mem_Iic.mpr le_rfl)]
  simp only [hx, ↓reduceDIte]; exact part_adjoinMaxToZeroBlock_self hx L

private lemma insert_part_zero_inter_Iio {n : ℕ}
    (P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (n + 1))))
    {x : Fin (n + 1)} (hx : x ∈ P.1.part 0) (hmax : ∀ y ∈ P.1.part 0, y ≤ x) :
    insert x (P.1.part 0 ∩ Finset.Iio x) = P.1.part 0 := by
  ext y; simp only [mem_insert, mem_inter, mem_Iio]
  exact ⟨fun h => h.elim (fun h => h ▸ hx) (fun h => h.1),
    fun hy => (eq_or_lt_of_le (hmax y hy)).elim Or.inl (fun hlt => Or.inr ⟨hy, hlt⟩)⟩

private def zeroPartMax {n : ℕ}
    (P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (n + 1)))) : Fin (n + 1) :=
  (P.1.part 0).max' ⟨0, P.1.mem_part_self.mpr (Finset.mem_univ 0)⟩

private def ncpSplitIntervalEquiv (n : ℕ) :
    TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (n + 1))) ≃
      Σ x : Fin (n + 1),
        TauCeti.NoncrossingPartition (Finset.Iio x) ×
          TauCeti.NoncrossingPartition (Finset.Ioi x) where
  toFun P := ⟨zeroPartMax P, (⟨P.1.restrict (subset_univ _), P.2.restrict _⟩,
      ⟨P.1.restrict (subset_univ _), P.2.restrict _⟩)⟩
  invFun p := combineNCP p.1 p.2.1 p.2.2
  left_inv P := by
    apply Subtype.ext; apply Finpartition.ext_of_part; intro a _; dsimp only
    let x := zeroPartMax P
    have hx_mem : x ∈ P.1.part 0 := Finset.max'_mem (P.1.part 0) _
    have hmax : ∀ y ∈ P.1.part 0, y ≤ x := fun y hy => Finset.le_max' (P.1.part 0) y hy
    rcases lt_trichotomy a x with hlt | hax | hgt
    · have hx : 0 < x := lt_of_le_of_lt (Fin.zero_le a) hlt
      rw [part_combineNCP_of_lt hx _ _ hlt, Finpartition.part_restrict _ _ (mem_Iio.mpr hx),
        Finpartition.part_restrict _ _ (mem_Iio.mpr hlt)]
      split_ifs with ha0
      · rw [insert_part_zero_inter_Iio P hx_mem hmax]
        exact (P.1.part_eq_of_mem (P.1.part_mem.mpr (mem_univ 0)) (mem_inter.mp ha0).1).symm
      · exact Finset.inter_eq_left.mpr (ncp_part_subset_Iio_of_lt P hx_mem hmax hlt
          fun h => ha0 (mem_inter.mpr ⟨h, mem_Iio.mpr hlt⟩))
    · subst hax
      rcases eq_or_lt_of_le (Fin.zero_le x) with h0x | hx
      · have hzero : x = 0 := h0x.symm
        have hpt : (combineNCP x ⟨P.1.restrict (subset_univ _), P.2.restrict _⟩
            ⟨P.1.restrict (subset_univ _), P.2.restrict _⟩).1.part x =
          (combineNCP x ⟨P.1.restrict (subset_univ _), P.2.restrict _⟩
            ⟨P.1.restrict (subset_univ _), P.2.restrict _⟩).1.part 0 := congrArg _ hzero
        rw [hpt, part_combineNCP_zero,
          ite_eq_right_iff.mpr (fun h => absurd (hzero ▸ h) (lt_irrefl 0)), hzero]
        ext y; simp only [mem_singleton]
        exact ⟨fun h => by rw [h]; exact P.1.mem_part_self.mpr (mem_univ (0 : Fin (n + 1))),
          fun hy => le_antisymm (hzero ▸ hmax y hy) (Fin.zero_le y)⟩
      · rw [part_combineNCP_self hx, Finpartition.part_restrict _ _ (mem_Iio.mpr hx),
          insert_part_zero_inter_Iio P hx_mem hmax]
        exact (P.1.part_eq_of_mem (P.1.part_mem.mpr (mem_univ 0)) hx_mem).symm
    · rw [part_combineNCP_of_gt _ _ _ hgt, Finpartition.part_restrict _ _ (mem_Ioi.mpr hgt)]
      exact Finset.inter_eq_left.mpr (ncp_part_subset_Ioi_of_gt P hx_mem hmax hgt)
  right_inv p := by
    rcases p with ⟨x, L, R⟩
    have hmax_eq : zeroPartMax (combineNCP x L R) = x := by
      unfold zeroPartMax
      apply le_antisymm
      · apply Finset.max'_le; intro y hy; rw [part_combineNCP_zero] at hy
        split_ifs at hy with hx
        · exact (mem_insert.mp hy).elim (fun h => h ▸ le_rfl)
            (fun hyL => le_of_lt (mem_Iio.mp (L.1.le (L.1.part_mem.mpr (mem_Iio.mpr hx)) hyL)))
        · rw [mem_singleton.mp hy, le_antisymm (not_lt.mp hx) (Fin.zero_le x)]
      · apply Finset.le_max'; rw [part_combineNCP_zero]
        split_ifs with hx
        · exact mem_insert_self x _
        · simp [le_antisymm (not_lt.mp hx) (Fin.zero_le x)]
    dsimp only; generalize hq : zeroPartMax (combineNCP x L R) = y at hmax_eq ⊢
    subst hmax_eq; congr 1; apply Prod.ext
    · apply Subtype.ext; apply Finpartition.ext_of_part; intro a ha
      have hlt : a < y := mem_Iio.mp ha
      have hx : 0 < y := lt_of_le_of_lt (Fin.zero_le a) hlt
      rw [Finpartition.part_restrict _ _ ha, part_combineNCP_of_lt hx L R hlt]
      split_ifs with ha0
      · have hpart := L.1.part_eq_of_mem (L.1.part_mem.mpr (mem_Iio.mpr hx)) ha0
        ext z; simp only [mem_inter, mem_insert, mem_Iio]
        refine ⟨?_, fun hz => ⟨Or.inr (hpart ▸ hz), mem_Iio.mp (L.1.le (L.1.part_mem.mpr ha) hz)⟩⟩
        rintro ⟨rfl | hz, hzlt⟩
        · exact absurd hzlt (lt_irrefl _)
        · exact hpart.symm ▸ hz
      · exact Finset.inter_eq_left.mpr (L.1.le (L.1.part_mem.mpr ha))
    · apply Subtype.ext; apply Finpartition.ext_of_part; intro b hb
      rw [Finpartition.part_restrict _ _ hb, part_combineNCP_of_gt y L R (mem_Ioi.mp hb)]
      exact Finset.inter_eq_left.mpr (R.1.le (R.1.part_mem.mpr hb))

/-- Recursive decomposition of noncrossing partitions on `Fin (n + 1)` via
`x = max (P.1.part 0)`. -/
def ncpSplitEquiv (n : ℕ) :
    TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (n + 1))) ≃
      Σ k : Fin (n + 1),
        TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin k.1)) ×
          TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (n - k.1))) :=
  (ncpSplitIntervalEquiv n).trans
    (Equiv.sigmaCongrRight fun k =>
      (PaperLib.NoncrossingPartition.mapOrderIso (finIioOrderIso k)).symm.toEquiv.prodCongr
        (PaperLib.NoncrossingPartition.mapOrderIso (finIoiOrderIso k)).symm.toEquiv)

private def binaryTreeEquivNCPAux :
    ∀ n : ℕ, BinaryTree.treesOfNumNodesEq n ≃
      TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n)) :=
  Nat.strongRec fun n ih =>
    match n with
    | 0 =>
      { toFun := fun _ => ⊥
        invFun := fun _ => ⟨BinaryTree.nil, by simp⟩
        left_inv := fun ⟨t, ht⟩ => by
          apply Subtype.ext
          rw [BinaryTree.treesOfNumNodesEq_zero, Finset.mem_singleton] at ht
          exact ht.symm
        right_inv := fun P =>
          (TauCeti.NoncrossingPartition.eq_bot_of_eq_empty (by simp) P).symm }
    | m + 1 =>
      (binaryTreeSplitEquiv m).trans
        ((Equiv.sigmaCongrRight fun (k : Fin (m + 1)) =>
          (ih k.1 k.2).prodCongr (ih (m - k.1) (by omega))).trans
          (ncpSplitEquiv m).symm)

/-- **Explicit Constructive Bijection between Binary Trees and Noncrossing Partitions**:
matches `BinaryTree.treesOfNumNodesEq n` with
`TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))` by strong recursion via the
root-left/right decomposition on trees and the `x = max (P.1.part 0)` decomposition on
noncrossing partitions. -/
def binaryTreeEquivNoncrossingPartition (n : ℕ) :
    BinaryTree.treesOfNumNodesEq n ≃
      TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n)) :=
  binaryTreeEquivNCPAux n

/-- On `n = 0`, `binaryTreeEquivNoncrossingPartition` maps the empty tree to `⊥`. -/
@[simp]
theorem binaryTreeEquivNoncrossingPartition_zero :
    binaryTreeEquivNoncrossingPartition 0 ⟨BinaryTree.nil, by simp⟩ = ⊥ := by
  unfold binaryTreeEquivNoncrossingPartition binaryTreeEquivNCPAux
  rw [Nat.strongRec]
  rfl

/-- Recursive characterization of `binaryTreeEquivNoncrossingPartition` on a nonempty tree
`node () l r`. -/
theorem binaryTreeEquivNoncrossingPartition_node {n : ℕ}
    {l r : BinaryTree Unit} (hsum : l.numNodes + r.numNodes = n) :
    binaryTreeEquivNoncrossingPartition (n + 1)
      ⟨BinaryTree.node () l r, by
        rw [BinaryTree.mem_treesOfNumNodesEq]; simp [BinaryTree.numNodes, hsum]⟩ =
      (ncpSplitEquiv n).symm
        ⟨⟨l.numNodes, by omega⟩,
          (binaryTreeEquivNoncrossingPartition l.numNodes
              ⟨l, BinaryTree.mem_treesOfNumNodesEq.mpr rfl⟩,
           binaryTreeEquivNoncrossingPartition (n - l.numNodes)
              ⟨r, BinaryTree.mem_treesOfNumNodesEq.mpr (by omega)⟩)⟩ := by
  conv_lhs => unfold binaryTreeEquivNoncrossingPartition binaryTreeEquivNCPAux; rw [Nat.strongRec]
  rfl

/-- Cardinality consequence of `binaryTreeEquivNoncrossingPartition`. -/
theorem card_noncrossingPartition_eq_binaryTrees_card (n : ℕ) :
    Fintype.card (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) =
      (BinaryTree.treesOfNumNodesEq n).card := by
  simpa [Fintype.card_coe] using Fintype.card_congr (binaryTreeEquivNoncrossingPartition n).symm

/-! ### Section 4: Binary Tree Rotations, Tamari Order, and Rotation Diameter -/

/-- A single right-rotation step `(a △ b) △ c ↦ a △ (b △ c)` inside any subtree of a
`BinaryTree Unit`. -/
inductive RightRotStep : BinaryTree Unit → BinaryTree Unit → Prop
  | root (a b c : BinaryTree Unit) :
      RightRotStep (BinaryTree.node () (BinaryTree.node () a b) c)
        (BinaryTree.node () a (BinaryTree.node () b c))
  | left {l l' : BinaryTree Unit} (r : BinaryTree Unit) :
      RightRotStep l l' → RightRotStep (BinaryTree.node () l r) (BinaryTree.node () l' r)
  | right (l : BinaryTree Unit) {r r' : BinaryTree Unit} :
      RightRotStep r r' → RightRotStep (BinaryTree.node () l r) (BinaryTree.node () l r')

/-- A single left-rotation step: the exact converse of `RightRotStep`. -/
def LeftRotStep (t₁ t₂ : BinaryTree Unit) : Prop := RightRotStep t₂ t₁

/-- Definitional equivalence for `LeftRotStep`. -/
@[simp] theorem leftRotStep_iff (t₁ t₂ : BinaryTree Unit) :
    LeftRotStep t₁ t₂ ↔ RightRotStep t₂ t₁ := by rfl

/-- Undirected single-rotation adjacency between two binary trees. -/
def RotationAdj (t₁ t₂ : BinaryTree Unit) : Prop := RightRotStep t₁ t₂ ∨ LeftRotStep t₁ t₂

/-- Definitional equivalence for `RotationAdj`. -/
@[simp] theorem rotationAdj_iff (t₁ t₂ : BinaryTree Unit) :
    RotationAdj t₁ t₂ ↔ RightRotStep t₁ t₂ ∨ RightRotStep t₂ t₁ := by rfl

/-- Undirected rotation adjacency is symmetric. -/
theorem rotationAdj_symm {t₁ t₂ : BinaryTree Unit} (h : RotationAdj t₁ t₂) :
    RotationAdj t₂ t₁ := h.symm

/-- Every right-rotation preserves the number of nodes. -/
theorem rightRotStep_numNodes {t₁ t₂ : BinaryTree Unit} (h : RightRotStep t₁ t₂) :
    t₁.numNodes = t₂.numNodes := by
  induction h with
  | root _ _ _ => simp only [BinaryTree.numNodes]; omega
  | left _ _ ih | right _ _ ih => simp only [BinaryTree.numNodes, ih]

/-- Every undirected rotation step preserves the number of nodes. -/
theorem rotationAdj_numNodes {t₁ t₂ : BinaryTree Unit} (h : RotationAdj t₁ t₂) :
    t₁.numNodes = t₂.numNodes :=
      h.elim rightRotStep_numNodes (fun h => (rightRotStep_numNodes h).symm)

/-- Reachability within at most `k` right-rotation steps. -/
inductive RightRotDistLe : BinaryTree Unit → BinaryTree Unit → ℕ → Prop
  | refl (t : BinaryTree Unit) (k : ℕ) : RightRotDistLe t t k
  | step {t₁ t₂ t₃ : BinaryTree Unit} {k : ℕ} :
      RightRotStep t₁ t₂ → RightRotDistLe t₂ t₃ k → RightRotDistLe t₁ t₃ (k + 1)

/-- Reachability within at most `k` undirected rotation steps. -/
inductive RotDistLe : BinaryTree Unit → BinaryTree Unit → ℕ → Prop
  | refl (t : BinaryTree Unit) (k : ℕ) : RotDistLe t t k
  | step {t₁ t₂ t₃ : BinaryTree Unit} {k : ℕ} :
      RotationAdj t₁ t₂ → RotDistLe t₂ t₃ k → RotDistLe t₁ t₃ (k + 1)

/-- Monotonicity of `RotDistLe` in the step bound. -/
theorem rotDistLe_mono {t₁ t₂ : BinaryTree Unit} {k m : ℕ} (hkm : k ≤ m)
    (h : RotDistLe t₁ t₂ k) : RotDistLe t₁ t₂ m := by
  induction h generalizing m with
  | refl t _ => exact RotDistLe.refl t m
  | step hadj _ ih =>
    cases m with
    | zero => omega
    | succ m' => exact RotDistLe.step hadj (ih (Nat.le_of_succ_le_succ hkm))

/-- Zero-step rotation reachability is equality. -/
@[simp] theorem rotDistLe_zero_iff (t₁ t₂ : BinaryTree Unit) : RotDistLe t₁ t₂ 0 ↔ t₁ = t₂ :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ RotDistLe.refl t₁ 0⟩

/-- A single rotation step yields rotation distance at most `1`. -/
theorem rotDistLe_of_adj {t₁ t₂ : BinaryTree Unit} (h : RotationAdj t₁ t₂) :
    RotDistLe t₁ t₂ 1 := RotDistLe.step h (RotDistLe.refl t₂ 0)

/-- Every right-rotation path is an undirected rotation path of the same length bound. -/
theorem rotDistLe_of_rightRotDistLe {t₁ t₂ : BinaryTree Unit} {k : ℕ}
    (h : RightRotDistLe t₁ t₂ k) : RotDistLe t₁ t₂ k := by
  induction h with
  | refl t k => exact RotDistLe.refl t k
  | step hs _ ih => exact RotDistLe.step (Or.inl hs) ih

/-- Transitivity (triangle inequality) for `RotDistLe`. -/
theorem rotDistLe_trans {t₁ t₂ t₃ : BinaryTree Unit} {k₁ k₂ : ℕ}
    (h₁ : RotDistLe t₁ t₂ k₁) (h₂ : RotDistLe t₂ t₃ k₂) : RotDistLe t₁ t₃ (k₁ + k₂) := by
  induction h₁ with
  | refl _ k => exact rotDistLe_mono (Nat.le_add_left k₂ k) h₂
  | step hadj _ ih => rw [Nat.succ_add]; exact RotDistLe.step hadj (ih h₂)

/-- Symmetry of `k`-step rotation reachability. -/
theorem rotDistLe_symm {t₁ t₂ : BinaryTree Unit} {k : ℕ} (h : RotDistLe t₁ t₂ k) :
    RotDistLe t₂ t₁ k := by
  induction h with
  | refl t k => exact RotDistLe.refl t k
  | step hadj _ ih => exact rotDistLe_trans ih (rotDistLe_of_adj (rotationAdj_symm hadj))

/-- Rotation reachability preserves the node count. -/
theorem rotDistLe_numNodes {t₁ t₂ : BinaryTree Unit} {k : ℕ} (h : RotDistLe t₁ t₂ k) :
    t₁.numNodes = t₂.numNodes := by
  induction h with
  | refl _ _ => rfl
  | step hadj _ ih => exact (rotationAdj_numNodes hadj).trans ih

private theorem rightRotDistLe_right (l : BinaryTree Unit) {r r' : BinaryTree Unit} {k : ℕ}
    (h : RightRotDistLe r r' k) :
    RightRotDistLe (BinaryTree.node () l r) (BinaryTree.node () l r') k := by
  induction h with
  | refl _ k => exact RightRotDistLe.refl _ k
  | step hs _ ih => exact RightRotDistLe.step (RightRotStep.right l hs) ih

/-- Total left-subtree-size potential on `BinaryTree Unit`, summed over all internal nodes. -/
def leftSubtreePotential : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => l.numNodes + leftSubtreePotential l + leftSubtreePotential r

/-- Value of `leftSubtreePotential` on `.nil`. -/
@[simp] theorem leftSubtreePotential_nil : leftSubtreePotential .nil = 0 := by rfl

/-- Value of `leftSubtreePotential` on a node. -/
@[simp] theorem leftSubtreePotential_node (l r : BinaryTree Unit) :
    leftSubtreePotential (BinaryTree.node () l r) =
      l.numNodes + leftSubtreePotential l + leftSubtreePotential r := by rfl

/-- Every single right-rotation strictly decreases `leftSubtreePotential`. -/
theorem leftSubtreePotential_lt_of_rightRotStep {t₁ t₂ : BinaryTree Unit}
    (h : RightRotStep t₁ t₂) : leftSubtreePotential t₂ < leftSubtreePotential t₁ := by
  induction h with
  | root _ _ _ => simp only [leftSubtreePotential_node, BinaryTree.numNodes]; omega
  | left _ hs ih => simp only [leftSubtreePotential_node, rightRotStep_numNodes hs]; omega
  | right _ _ ih => simp only [leftSubtreePotential_node]; omega

/-- The converse of `RightRotStep` is well-founded (every right-rotation sequence terminates). -/
theorem rightRotStep_wf : WellFounded (fun t₂ t₁ : BinaryTree Unit => RightRotStep t₁ t₂) :=
  Subrelation.wf leftSubtreePotential_lt_of_rightRotStep
    (InvImage.wf leftSubtreePotential wellFounded_lt)

/-- Positive-length chains of right-rotations strictly decrease `leftSubtreePotential`. -/
theorem leftSubtreePotential_lt_of_transGen {t₁ t₂ : BinaryTree Unit}
    (h : Relation.TransGen RightRotStep t₁ t₂)
      : leftSubtreePotential t₂ < leftSubtreePotential t₁ := by
  induction h with
  | single hs => exact leftSubtreePotential_lt_of_rightRotStep hs
  | tail _ hs ih => exact lt_trans (leftSubtreePotential_lt_of_rightRotStep hs) ih

/-- Right-rotation is strictly acyclic: no tree reaches itself in one or more right-rotations. -/
theorem rightRotStep_acyclic (t : BinaryTree Unit) : ¬ Relation.TransGen RightRotStep t t :=
  fun h => lt_irrefl _ (leftSubtreePotential_lt_of_transGen h)

/-- The **Tamari partial order** on `BinaryTree Unit`, defined as the reflexive-transitive closure
of single right-rotations. -/
def TamariLe (t₁ t₂ : BinaryTree Unit) : Prop := Relation.ReflTransGen RightRotStep t₁ t₂

/-- Unfolding characterization of `TamariLe`. -/
theorem tamariLe_def (t₁ t₂ : BinaryTree Unit) :
    TamariLe t₁ t₂ ↔ Relation.ReflTransGen RightRotStep t₁ t₂ := Iff.rfl

/-- A single right-rotation step implies `TamariLe`. -/
theorem tamariLe_of_rightRotStep {t₁ t₂ : BinaryTree Unit} (h : RightRotStep t₁ t₂) :
    TamariLe t₁ t₂ := Relation.ReflTransGen.single h

/-- The Tamari order preserves node counts. -/
theorem tamariLe_numNodes {t₁ t₂ : BinaryTree Unit} (h : TamariLe t₁ t₂) :
    t₁.numNodes = t₂.numNodes := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (rightRotStep_numNodes hs)

/-- Reflexivity of the Tamari order. -/
theorem tamariLe_refl (t : BinaryTree Unit) : TamariLe t t := Relation.ReflTransGen.refl

/-- Transitivity of the Tamari order. -/
theorem tamariLe_trans {t₁ t₂ t₃ : BinaryTree Unit} (h₁ : TamariLe t₁ t₂) (h₂ : TamariLe t₂ t₃) :
    TamariLe t₁ t₃ := Relation.ReflTransGen.trans h₁ h₂

/-- Antisymmetry of the Tamari order, deduced from strict decrease of `leftSubtreePotential`. -/
theorem tamariLe_antisymm {t₁ t₂ : BinaryTree Unit} (h₁ : TamariLe t₁ t₂) (h₂ : TamariLe t₂ t₁) :
    t₁ = t₂ := by
  by_contra hne
  exact rightRotStep_acyclic t₁ (Relation.TransGen.trans
    ((Relation.reflTransGen_iff_eq_or_transGen.mp h₁).resolve_left (Ne.symm hne))
    ((Relation.reflTransGen_iff_eq_or_transGen.mp h₂).resolve_left hne))

/-- The canonical `n`-node right-spine (right comb) binary tree. -/
def rightSpine : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .node () .nil (rightSpine n)

/-- The `0`-node right spine is `.nil`. -/
@[simp] theorem rightSpine_zero : rightSpine 0 = .nil := by rfl

/-- Recursive step for `rightSpine`. -/
@[simp] theorem rightSpine_succ (n : ℕ) : rightSpine (n + 1) = .node () .nil (rightSpine n) := by
  rfl

/-- The `n`-node right spine has `n` nodes. -/
@[simp] theorem numNodes_rightSpine (n : ℕ) : (rightSpine n).numNodes = n := by
  induction n with | zero => rfl | succ _ ih => simp [BinaryTree.numNodes, ih]

/-- Membership of `rightSpine n` in `BinaryTree.treesOfNumNodesEq n`. -/
theorem rightSpine_mem_treesOfNumNodesEq (n : ℕ) :
    rightSpine n ∈ BinaryTree.treesOfNumNodesEq n := by
  rw [BinaryTree.mem_treesOfNumNodesEq, numNodes_rightSpine]

/-- Length of the right spine of a binary tree (number of nodes along the rightmost path). -/
def rightSpineLen : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ _ r => rightSpineLen r + 1

/-- Right-spine length of `.nil`. -/
@[simp] theorem rightSpineLen_nil : rightSpineLen .nil = 0 := by rfl

/-- Right-spine length of a node. -/
@[simp] theorem rightSpineLen_node (l r : BinaryTree Unit) :
    rightSpineLen (BinaryTree.node () l r) = rightSpineLen r + 1 := by rfl

/-- Right-spine length never exceeds the total number of nodes. -/
theorem rightSpineLen_le_numNodes (t : BinaryTree Unit) : rightSpineLen t ≤ t.numNodes := by
  induction t with
  | nil => simp
  | node u _ _ _ ihr => cases u; simp only [rightSpineLen_node, BinaryTree.numNodes]; omega

/-- Every nonempty binary tree has right-spine length at least `1`. -/
theorem rightSpineLen_pos_of_ne_nil {t : BinaryTree Unit} (ht : t ≠ .nil) :
    1 ≤ rightSpineLen t := by
  cases t with | nil => exact absurd rfl ht | node u _ _ => cases u; simp

/-- A binary tree equals the canonical right spine of its size iff `rightSpineLen t = t.numNodes`.
-/
theorem rightSpineLen_eq_numNodes_iff (t : BinaryTree Unit) :
    rightSpineLen t = t.numNodes ↔ t = rightSpine t.numNodes := by
  induction t with
  | nil => simp
  | node u l r _ ihr =>
    cases u
    refine ⟨fun h => ?_, fun h => by rw [h]; clear h; induction (BinaryTree.node () l r).numNodes
      with | zero => rfl | succ _ ih => simp [ih]⟩
    simp only [rightSpineLen_node, BinaryTree.numNodes] at h
    have hle := rightSpineLen_le_numNodes r
    have hl : l = .nil := by
      cases l with | nil => rfl | node _ _ _ => simp [BinaryTree.numNodes] at h; omega
    subst hl; simp only [BinaryTree.numNodes, zero_add, rightSpine_succ]
    exact congrArg (BinaryTree.node () .nil) (ihr.mp (by omega))

/-- **Right-Spine Canonicalization**: every binary tree `t` reaches `rightSpine t.numNodes` in
`t.numNodes - rightSpineLen t` right-rotation steps. -/
theorem rightRotDistLe_rightSpine (t : BinaryTree Unit) :
    RightRotDistLe t (rightSpine t.numNodes) (t.numNodes - rightSpineLen t) := by
  suffices h : ∀ k : ℕ, ∀ t : BinaryTree Unit,
      t.numNodes - rightSpineLen t = k → RightRotDistLe t (rightSpine t.numNodes) k from h _ t rfl
  intro k; induction k with
  | zero =>
    intro t hk
    have hle := rightSpineLen_le_numNodes t
    rw [← (rightSpineLen_eq_numNodes_iff t).mp (by omega)]; exact RightRotDistLe.refl t 0
  | succ k ih =>
    intro t hk; induction t with
    | nil => simp at hk
    | node u l r _ ihr =>
      cases u; cases l with
      | nil =>
        have hstep := ihr (by simp only [BinaryTree.numNodes, rightSpineLen_node] at hk; omega)
        simpa [BinaryTree.numNodes, rightSpine_succ] using rightRotDistLe_right .nil hstep
      | node v a b =>
        cases v
        let t' : BinaryTree Unit := BinaryTree.node () a (BinaryTree.node () b r)
        have hrot : RightRotStep (BinaryTree.node () (BinaryTree.node () a b) r) t' :=
          RightRotStep.root a b r
        have hrest := ih t' (by
          have := rightSpineLen_le_numNodes r
          simp only [t', BinaryTree.numNodes, rightSpineLen_node] at hk ⊢; omega)
        rw [(rightRotStep_numNodes hrot).symm] at hrest
        exact RightRotDistLe.step hrot hrest

/-- Every `n`-node binary tree reaches `rightSpine n` in at most `n - 1` rotation steps. -/
theorem rotDistLe_rightSpine_le {n : ℕ} {t : BinaryTree Unit}
    (ht : t ∈ BinaryTree.treesOfNumNodesEq n) : RotDistLe t (rightSpine n) (n - 1) := by
  have hnum : t.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp ht
  have hbase := rotDistLe_of_rightRotDistLe (rightRotDistLe_rightSpine t)
  rw [hnum] at hbase
  cases n with
  | zero => simpa using hbase
  | succ m =>
    have hne : t ≠ .nil := fun h => by subst h; simp at hnum
    exact rotDistLe_mono (by have := rightSpineLen_pos_of_ne_nil hne; omega) hbase

/-- **Sleator–Tarjan–Thurston Rotation Diameter Bound**: any two `n`-node binary trees lie at
rotation distance at most `2 * n - 2`. -/
theorem sleatorTarjanThurston_rotationDiameter_le_twoN (n : ℕ)
    {t₁ t₂ : BinaryTree Unit}
    (h₁ : t₁ ∈ BinaryTree.treesOfNumNodesEq n)
    (h₂ : t₂ ∈ BinaryTree.treesOfNumNodesEq n) :
    RotDistLe t₁ t₂ (2 * n - 2) := by
  rw [show 2 * n - 2 = (n - 1) + (n - 1) by omega]
  exact rotDistLe_trans (rotDistLe_rightSpine_le h₁) (rotDistLe_symm (rotDistLe_rightSpine_le h₂))

/-- Corollary of the Sleator–Tarjan–Thurston bound: rotation diameter is at most `2 * n`. -/
theorem sleatorTarjanThurston_rotationDiameter_le_twoN_mul (n : ℕ)
    {t₁ t₂ : BinaryTree Unit}
    (h₁ : t₁ ∈ BinaryTree.treesOfNumNodesEq n)
    (h₂ : t₂ ∈ BinaryTree.treesOfNumNodesEq n) : RotDistLe t₁ t₂ (2 * n) :=
  rotDistLe_mono (by omega) (sleatorTarjanThurston_rotationDiameter_le_twoN n h₁ h₂)

/-! ### Section 5: Non-Degenerate Concrete Witnesses -/

private lemma ncpSplitIntervalEquiv_symm_bot (n : ℕ) :
    (ncpSplitIntervalEquiv n).symm ⟨(0 : Fin (n + 1)), (⊥, ⊥)⟩ = ⊥ := by
  apply Subtype.ext; apply Finpartition.ext_of_part; intro a _
  rw [TauCeti.NoncrossingPartition.coe_bot, Finpartition.part_bot (Finset.mem_univ a)]
  change (combineNCP (0 : Fin (n + 1)) ⊥ ⊥).1.part a = {a}
  rcases eq_or_lt_of_le (Fin.zero_le a) with h0 | hpos
  · subst h0; rw [part_combineNCP_zero]; simp
  · rw [part_combineNCP_of_gt 0 ⊥ ⊥ hpos, TauCeti.NoncrossingPartition.coe_bot,
      Finpartition.part_bot (Finset.mem_Ioi.mpr hpos)]

private lemma ncpSplitEquiv_symm_bot_zero (n : ℕ) :
    (ncpSplitEquiv n).symm ⟨(0 : Fin (n + 1)), (⊥, ⊥)⟩ = ⊥ := by
  unfold ncpSplitEquiv
  rw [Equiv.symm_trans_apply, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, OrderIso.toEquiv_symm, Equiv.symm_symm,
    OrderIso.coe_toEquiv, Prod.map_apply, map_bot]
  exact ncpSplitIntervalEquiv_symm_bot n

/-- The right spine `rightSpine n` corresponds to the discrete partition `⊥` under
`binaryTreeEquivNoncrossingPartition`. -/
@[simp] theorem binaryTreeEquivNoncrossingPartition_rightSpine (n : ℕ) :
    binaryTreeEquivNoncrossingPartition n
      ⟨rightSpine n, rightSpine_mem_treesOfNumNodesEq n⟩ = ⊥ := by
  induction n with
  | zero => exact binaryTreeEquivNoncrossingPartition_zero
  | succ n ih =>
    have hstep := binaryTreeEquivNoncrossingPartition_node
      (n := n) (l := .nil) (r := rightSpine n) (by simp)
    have hrew : (⟨rightSpine (n + 1), rightSpine_mem_treesOfNumNodesEq (n + 1)⟩ :
        BinaryTree.treesOfNumNodesEq (n + 1)) =
      ⟨BinaryTree.node () .nil (rightSpine n), by rw [BinaryTree.mem_treesOfNumNodesEq]; simp⟩ :=
      Subtype.ext (rightSpine_succ n)
    rw [hrew, hstep]
    change (ncpSplitEquiv n).symm ⟨(0 : Fin (n + 1)),
      (binaryTreeEquivNoncrossingPartition 0 ⟨(.nil : BinaryTree Unit), by simp⟩,
       binaryTreeEquivNoncrossingPartition n ⟨rightSpine n, rightSpine_mem_treesOfNumNodesEq n⟩)⟩ =
         ⊥
    rw [binaryTreeEquivNoncrossingPartition_zero, ih]; exact ncpSplitEquiv_symm_bot_zero n

/-- Inverse characterization on `⊥`: `binaryTreeEquivNoncrossingPartition.symm ⊥ = rightSpine n`. -/
@[simp] theorem binaryTreeEquivNoncrossingPartition_symm_bot (n : ℕ) :
    (binaryTreeEquivNoncrossingPartition n).symm ⊥ =
      ⟨rightSpine n, rightSpine_mem_treesOfNumNodesEq n⟩ := by
  rw [Equiv.symm_apply_eq]; exact (binaryTreeEquivNoncrossingPartition_rightSpine n).symm

/-- Concrete `n = 3` Catalan enumeration witness: there are exactly `5` binary trees of size `3`,
matching `(2 * 3).choose 3 / (3 + 1) = 5` and `Fintype.card (NoncrossingPartition (Fin 3)) = 5`. -/
theorem catalan_three_trees_witness :
    (BinaryTree.treesOfNumNodesEq 3).card = 5 ∧
    (2 * 3).choose 3 / (3 + 1) = 5 ∧
    Fintype.card (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 3))) = 5 := by
  have h := binaryTreesSizeN_card_eq_catalan 3
  have hncp := card_noncrossingPartition_eq_binaryTrees_card 3
  exact ⟨by rw [h.2, catalan_three], by decide, by rw [hncp, h.2, catalan_three]⟩

/-- Concrete length-`5` Raney Cycle Lemma witness: for `x = (-1, -1, 1, 1, 1)` (sum `1`),
`k = 2` is the unique cyclic shift whose nonempty prefix sums are strictly positive. -/
theorem raneyShift_witness_five :
    let x : Fin 5 → ℤ := fun i => if i.1 < 2 then -1 else 1
    IsUnitStepSeq x ∧
    (∑ i : Fin 5, x i = 1) ∧
    HasPositivePrefixSums (cyclicShift x (2 : Fin 5)) ∧
    ∀ k : Fin 5, HasPositivePrefixSums (cyclicShift x k) → k = (2 : Fin 5) := by
  intro x
  have hunit : IsUnitStepSeq x := fun i => by dsimp only [x]; split_ifs <;> simp
  have hsum : ∑ i : Fin 5, x i = 1 := by decide
  have hpos : HasPositivePrefixSums (cyclicShift x (2 : Fin 5)) :=
    fun r => by fin_cases r <;> decide
  refine ⟨hunit, hsum, hpos, fun k hk => ?_⟩
  obtain ⟨_, _, huniq⟩ := raneyCycleLemma_hasPositivePrefixSums_unique (by omega : 0 < 5) x hsum
  exact (huniq k hk).trans (huniq 2 hpos).symm

/-- Concrete `n = 3` Tamari rotation pentagon witness: the 5 distinct 3-node binary trees form a
5-cycle of single rotations (`t₀ → t₁ → t₂` and `t₀ → t₃ → t₄ → t₂` via right-rotations). -/
theorem rotationPentagon_witness_three :
    let leaf : BinaryTree Unit := .node () .nil .nil
    let t₀ : BinaryTree Unit := .node () (.node () leaf .nil) .nil
    let t₁ : BinaryTree Unit := .node () leaf (.node () .nil .nil)
    let t₂ : BinaryTree Unit := rightSpine 3
    let t₃ : BinaryTree Unit := .node () (.node () .nil leaf) .nil
    let t₄ : BinaryTree Unit := .node () .nil (.node () leaf .nil)
    t₀ ∈ BinaryTree.treesOfNumNodesEq 3 ∧ t₁ ∈ BinaryTree.treesOfNumNodesEq 3 ∧
    t₂ ∈ BinaryTree.treesOfNumNodesEq 3 ∧ t₃ ∈ BinaryTree.treesOfNumNodesEq 3 ∧
    t₄ ∈ BinaryTree.treesOfNumNodesEq 3 ∧
    RightRotStep t₀ t₁ ∧ LeftRotStep t₁ t₀ ∧ RightRotStep t₁ t₂ ∧ RightRotStep t₀ t₃ ∧
    RightRotStep t₃ t₄ ∧ RightRotStep t₄ t₂ ∧
    RightRotDistLe t₀ t₂ 2 ∧ TamariLe t₀ t₂ ∧ RotDistLe t₀ t₂ 2 ∧
    t₀ ≠ t₁ ∧ t₁ ≠ t₂ ∧ t₀ ≠ t₃ ∧ t₃ ≠ t₄ ∧ t₄ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₁ ≠ t₄ := by
  intro leaf t₀ t₁ t₂ t₃ t₄
  have h01 : RightRotStep t₀ t₁ := RightRotStep.root leaf .nil .nil
  have h12 : RightRotStep t₁ t₂ := RightRotStep.root .nil .nil (.node () .nil .nil)
  exact ⟨BinaryTree.mem_treesOfNumNodesEq.mpr rfl, BinaryTree.mem_treesOfNumNodesEq.mpr rfl,
    rightSpine_mem_treesOfNumNodesEq 3, BinaryTree.mem_treesOfNumNodesEq.mpr rfl,
    BinaryTree.mem_treesOfNumNodesEq.mpr rfl, h01, h01, h12,
    RightRotStep.left .nil (RightRotStep.root .nil .nil .nil), RightRotStep.root .nil leaf .nil,
    RightRotStep.right .nil (RightRotStep.root .nil .nil .nil),
    RightRotDistLe.step h01 (RightRotDistLe.step h12 (RightRotDistLe.refl t₂ 0)),
    tamariLe_trans (tamariLe_of_rightRotStep h01) (tamariLe_of_rightRotStep h12),
    RotDistLe.step (Or.inl h01) (rotDistLe_of_adj (Or.inl h12)),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end

end Data.WContainerTreeWilf
