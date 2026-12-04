/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Darboux Integration on Closed Real Intervals

This module develops textbook one-dimensional Darboux integration theory on closed real intervals
`[a, b]` (following Spivak, *Calculus*, Ch. 13, and Rudin, *Principles of Mathematical Analysis*,
Ch. 6) under standard Lean axioms.

Finite partitions of `[a, b]` are modeled as finite sets of subdivision points containing the
endpoints `a` and `b` and contained in `Set.Icc a b`, ordered by refinement (`P ≤ Q ↔ P.points ⊆
Q.points`). Sorting the points yields strictly increasing nodes `P.point i` and consecutive
subintervals `P.subinterval i = Set.Icc (P.point i.castSucc) (P.point i.succ)`, from which the
upper and lower Darboux sums, upper and lower Darboux integrals, and Darboux integrability are
defined. We establish additivity under interval concatenation (`IntervalPartition.append`),
monotonicity under single-point insertion and general refinement, cross-partition comparison via
common refinements, Darboux's integrability criterion, and concrete integrability and
non-integrability witnesses (constant functions and the Dirichlet indicator function on `[0, 1]`).

## Main declarations

* `Real.IntervalPartition`: finite partition of `[a, b]` with constructors `singleton`, `pair`,
  `insert`, `union`, `append`, refinement partial order, sorted nodes `point`, and subintervals
  `subinterval`.
* `Real.upperDarbouxSum`, `Real.lowerDarbouxSum`: upper and lower Darboux sums of `f : ℝ → ℝ`
  with respect to a partition, with `singleton`, `pair`, `append`, single-point refinement,
  general refinement monotonicity, and cross-partition comparison theorems.
* `Real.upperDarbouxIntegral`, `Real.lowerDarbouxIntegral`, `Real.IsDarbouxIntegrable`: upper
  and lower Darboux integrals and Darboux integrability on `[a, b]`.
* `Real.isDarbouxIntegrable_iff_darboux_criterion`: Darboux's criterion characterizing
  integrability of a bounded function via arbitrarily small upper-minus-lower Darboux gaps.
* `Real.isDarbouxIntegrable_const`, `Real.upperDarbouxIntegral_const`,
  `Real.lowerDarbouxIntegral_const`: integrability and integral values for constant functions.
* `Real.not_isDarbouxIntegrable_dirichlet`, `Real.upperDarbouxIntegral_dirichlet`,
  `Real.lowerDarbouxIntegral_dirichlet`: boundedness and non-integrability of the Dirichlet
  indicator function on `[0, 1]`.
-/

public section

namespace Real

/-! ### Finite partitions of a closed real interval -/

/-- A finite partition of the closed real interval `[a, b]`, represented by its finite set of
subdivision points containing both endpoints `a` and `b` and contained in `[a, b]`. -/
@[ext]
structure IntervalPartition (a b : ℝ) where
  /-- The finite set of subdivision points of the partition. -/
  points : Finset ℝ
  /-- The left endpoint belongs to the partition. -/
  left_mem : a ∈ points
  /-- The right endpoint belongs to the partition. -/
  right_mem : b ∈ points
  /-- Every subdivision point lies in `[a, b]`. -/
  subset_Icc : ∀ x ∈ points, x ∈ Set.Icc a b

namespace IntervalPartition

/-- Every partition of `[a, b]` witnesses `a ≤ b`. -/
theorem left_le_right {a b : ℝ} (P : IntervalPartition a b) : a ≤ b :=
  (P.subset_Icc a P.left_mem).2

/-- The trivial one-point partition `{a}` of the degenerate interval `[a, a]`. -/
def singleton (a : ℝ) : IntervalPartition a a where
  points := {a}
  left_mem := Finset.mem_singleton_self a
  right_mem := Finset.mem_singleton_self a
  subset_Icc x hx := by
    rw [Finset.mem_singleton.mp hx]
    exact Set.left_mem_Icc.mpr le_rfl

/-- The subdivision points of `IntervalPartition.singleton a` are `{a}`. -/
@[simp]
theorem points_singleton (a : ℝ) : (singleton a).points = {a} := by rfl

/-- The two-endpoint partition `{a, b}` of `[a, b]` for `a ≤ b`. -/
noncomputable def pair {a b : ℝ} (hab : a ≤ b) : IntervalPartition a b where
  points := {a, b}
  left_mem := Finset.mem_insert_self a {b}
  right_mem := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  subset_Icc x hx := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Set.left_mem_Icc.mpr hab
    · rw [Finset.mem_singleton.mp hx']
      exact Set.right_mem_Icc.mpr hab

/-- The subdivision points of `IntervalPartition.pair hab` are `{a, b}`. -/
@[simp]
theorem points_pair {a b : ℝ} (hab : a ≤ b) : (pair hab).points = {a, b} := by rfl

/-- Refining a partition of `[a, b]` by inserting a point `c ∈ [a, b]`. -/
noncomputable def insert {a b : ℝ} (P : IntervalPartition a b) {c : ℝ} (hc : c ∈ Set.Icc a b) :
    IntervalPartition a b where
  points := Insert.insert c P.points
  left_mem := Finset.mem_insert_of_mem P.left_mem
  right_mem := Finset.mem_insert_of_mem P.right_mem
  subset_Icc x hx := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hc
    · exact P.subset_Icc x hx'

/-- The subdivision points of `P.insert hc` are `Insert.insert c P.points`. -/
@[simp]
theorem points_insert {a b : ℝ} (P : IntervalPartition a b) {c : ℝ} (hc : c ∈ Set.Icc a b) :
    (P.insert hc).points = Insert.insert c P.points := by rfl

/-- The common refinement of two partitions of `[a, b]`, formed by taking the union of their
subdivision points. -/
noncomputable def union {a b : ℝ} (P Q : IntervalPartition a b) : IntervalPartition a b where
  points := P.points ∪ Q.points
  left_mem := Finset.mem_union_left Q.points P.left_mem
  right_mem := Finset.mem_union_left Q.points P.right_mem
  subset_Icc x hx := by
    rcases Finset.mem_union.mp hx with hxP | hxQ
    · exact P.subset_Icc x hxP
    · exact Q.subset_Icc x hxQ

/-- The subdivision points of `P.union Q` are `P.points ∪ Q.points`. -/
@[simp]
theorem points_union {a b : ℝ} (P Q : IntervalPartition a b) :
    (P.union Q).points = P.points ∪ Q.points := by rfl

/-- Concatenating a partition of `[a, c]` with a partition of `[c, b]` to obtain a partition of
`[a, b]`. -/
noncomputable def append {a c b : ℝ} (P : IntervalPartition a c) (Q : IntervalPartition c b) :
    IntervalPartition a b where
  points := P.points ∪ Q.points
  left_mem := Finset.mem_union_left Q.points P.left_mem
  right_mem := Finset.mem_union_right P.points Q.right_mem
  subset_Icc x hx := by
    rcases Finset.mem_union.mp hx with hxP | hxQ
    · have h := P.subset_Icc x hxP
      exact ⟨h.1, h.2.trans Q.left_le_right⟩
    · have h := Q.subset_Icc x hxQ
      exact ⟨P.left_le_right.trans h.1, h.2⟩

/-- The subdivision points of `P.append Q` are `P.points ∪ Q.points`. -/
@[simp]
theorem points_append {a c b : ℝ} (P : IntervalPartition a c) (Q : IntervalPartition c b) :
    (P.append Q).points = P.points ∪ Q.points := by rfl

/-- Partitions of `[a, b]` are partially ordered by refinement (`P ≤ Q ↔ P.points ⊆ Q.points`). -/
instance instPartialOrderIntervalPartition {a b : ℝ} : PartialOrder (IntervalPartition a b) where
  le P Q := P.points ⊆ Q.points
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h₁ h₂ := IntervalPartition.ext (Finset.Subset.antisymm h₁ h₂)

/-- Refinement order on partitions is inclusion of subdivision point sets. -/
@[simp]
theorem le_iff {a b : ℝ} {P Q : IntervalPartition a b} : P ≤ Q ↔ P.points ⊆ Q.points := by rfl

/-- The common refinement `P.union Q` refines `P`. -/
theorem le_union_left {a b : ℝ} (P Q : IntervalPartition a b) : P ≤ P.union Q := by
  rw [le_iff, points_union]
  exact Finset.subset_union_left

/-- The common refinement `P.union Q` refines `Q`. -/
theorem le_union_right {a b : ℝ} (P Q : IntervalPartition a b) : Q ≤ P.union Q := by
  rw [le_iff, points_union]
  exact Finset.subset_union_right

/-- Inserting a point refines the partition. -/
theorem le_insert {a b : ℝ} (P : IntervalPartition a b) {c : ℝ} (hc : c ∈ Set.Icc a b) :
    P ≤ P.insert hc := by
  rw [le_iff, points_insert]
  exact Finset.subset_insert c P.points

/-- The number of subintervals determined by a partition `P`, equal to `P.points.card - 1`. -/
def length {a b : ℝ} (P : IntervalPartition a b) : ℕ :=
  P.points.card - 1

/-- Definitional formula for `IntervalPartition.length`. -/
theorem length_def {a b : ℝ} (P : IntervalPartition a b) : P.length = P.points.card - 1 := by rfl

/-- Every partition has at least one subdivision point. -/
theorem card_pos {a b : ℝ} (P : IntervalPartition a b) : 0 < P.points.card :=
  Finset.card_pos.mpr ⟨a, P.left_mem⟩

/-- The number of subdivision points equals `P.length + 1`. -/
theorem length_add_one {a b : ℝ} (P : IntervalPartition a b) : P.length + 1 = P.points.card :=
  Nat.sub_add_cancel P.card_pos

/-- The trivial partition `singleton a` has length `0`. -/
@[simp]
theorem length_singleton (a : ℝ) : (singleton a).length = 0 := by
  rw [length_def, points_singleton, Finset.card_singleton]

/-- For `a < b`, the two-endpoint partition `pair hab.le` has length `1`. -/
theorem length_pair {a b : ℝ} (hab : a < b) : (pair hab.le).length = 1 := by
  rw [length_def, points_pair, Finset.card_pair hab.ne]

/-- The `i`-th subdivision point of `P` in strictly increasing order. -/
noncomputable def point {a b : ℝ} (P : IntervalPartition a b) (i : Fin (P.length + 1)) : ℝ :=
  P.points.orderEmbOfFin P.length_add_one.symm i

/-- Definitional formula for `IntervalPartition.point`. -/
theorem point_def {a b : ℝ} (P : IntervalPartition a b) (i : Fin (P.length + 1)) :
    P.point i = P.points.orderEmbOfFin P.length_add_one.symm i := by rfl

/-- The sorted subdivision points of a partition are strictly increasing. -/
theorem point_strictMono {a b : ℝ} (P : IntervalPartition a b) : StrictMono P.point :=
  (P.points.orderEmbOfFin P.length_add_one.symm).strictMono

/-- Every sorted node `P.point i` belongs to `P.points`. -/
theorem point_mem {a b : ℝ} (P : IntervalPartition a b) (i : Fin (P.length + 1)) :
    P.point i ∈ P.points :=
  Finset.orderEmbOfFin_mem P.points P.length_add_one.symm i

/-- Every sorted node `P.point i` lies in `[a, b]`. -/
theorem point_mem_Icc {a b : ℝ} (P : IntervalPartition a b) (i : Fin (P.length + 1)) :
    P.point i ∈ Set.Icc a b :=
  P.subset_Icc _ (P.point_mem i)

/-- The initial node of any partition of `[a, b]` is `a`. -/
@[simp]
theorem point_zero {a b : ℝ} (P : IntervalPartition a b) : P.point 0 = a := by
  have hmem : a ∈ Set.range (P.points.orderEmbOfFin P.length_add_one.symm) := by
    rw [Finset.range_orderEmbOfFin]
    exact P.left_mem
  rcases hmem with ⟨i, hi⟩
  refine le_antisymm ?_ (P.point_mem_Icc 0).1
  calc P.point 0 ≤ P.point i := P.point_strictMono.monotone (Fin.zero_le i)
    _ = a := hi

/-- The final node of any partition of `[a, b]` is `b`. -/
@[simp]
theorem point_last {a b : ℝ} (P : IntervalPartition a b) : P.point (Fin.last P.length) = b := by
  have hmem : b ∈ Set.range (P.points.orderEmbOfFin P.length_add_one.symm) := by
    rw [Finset.range_orderEmbOfFin]
    exact P.right_mem
  rcases hmem with ⟨i, hi⟩
  refine le_antisymm (P.point_mem_Icc (Fin.last P.length)).2 ?_
  calc b = P.point i := hi.symm
    _ ≤ P.point (Fin.last P.length) := P.point_strictMono.monotone (Fin.le_last i)

/-- Consecutive sorted nodes satisfy `P.point i.castSucc < P.point i.succ`. -/
theorem point_castSucc_lt_succ {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.length) :
    P.point i.castSucc < P.point i.succ :=
  P.point_strictMono i.castSucc_lt_succ

/-- The `i`-th closed subinterval `[P.point i.castSucc, P.point i.succ]` of the partition `P`. -/
noncomputable def subinterval {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.length) : Set ℝ :=
  Set.Icc (P.point i.castSucc) (P.point i.succ)

/-- Definitional characterization of `IntervalPartition.subinterval`. -/
theorem subinterval_def {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.length) :
    P.subinterval i = Set.Icc (P.point i.castSucc) (P.point i.succ) := by rfl

/-- Every closed subinterval `[P.point i.castSucc, P.point i.succ]` is contained in `[a, b]`. -/
theorem subinterval_subset_Icc {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.length) :
    Set.Icc (P.point i.castSucc) (P.point i.succ) ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (P.point_mem_Icc i.castSucc).1 (P.point_mem_Icc i.succ).2

/-- Every subinterval of a partition is nonempty. -/
theorem subinterval_nonempty {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.length) :
    (P.subinterval i).Nonempty :=
  Set.nonempty_Icc.mpr (P.point_castSucc_lt_succ i).le

private theorem fin_sum_sub_telescope :
    ∀ {n : ℕ} (g : Fin (n + 1) → ℝ),
      ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub_telescope (fun i : Fin (n + 1) ↦ g i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last] at ih ⊢
    linarith

/-- The sum of the lengths of all subintervals of a partition of `[a, b]` equals `b - a`. -/
theorem sum_subinterval_length {a b : ℝ} (P : IntervalPartition a b) :
    ∑ i : Fin P.length, (P.point i.succ - P.point i.castSucc) = b - a := by
  rw [fin_sum_sub_telescope P.point, P.point_last, P.point_zero]

/-- Concatenating partitions of `[a, c]` and `[c, b]` adds their lengths. -/
theorem length_append {a c b : ℝ} (P : IntervalPartition a c) (Q : IntervalPartition c b) :
    (P.append Q).length = P.length + Q.length := by
  have hinter : P.points ∩ Q.points = {c} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxP, hxQ⟩
      exact le_antisymm (P.subset_Icc x hxP).2 (Q.subset_Icc x hxQ).1
    · rintro rfl
      exact ⟨P.right_mem, Q.left_mem⟩
  have hcard := Finset.card_union_add_card_inter P.points Q.points
  rw [hinter, Finset.card_singleton, ← points_append, ← (P.append Q).length_add_one,
    ← P.length_add_one, ← Q.length_add_one] at hcard
  omega

end IntervalPartition

/-! ### Upper and lower Darboux sums -/

/-- The upper Darboux sum of `f : ℝ → ℝ` with respect to a partition `P` of `[a, b]`. -/
noncomputable def upperDarbouxSum (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.length, (P.point i.succ - P.point i.castSucc) * sSup (f '' P.subinterval i)

/-- The lower Darboux sum of `f : ℝ → ℝ` with respect to a partition `P` of `[a, b]`. -/
noncomputable def lowerDarbouxSum (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.length, (P.point i.succ - P.point i.castSucc) * sInf (f '' P.subinterval i)

/-- Definitional formula for `upperDarbouxSum`. -/
theorem upperDarbouxSum_def (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) :
    upperDarbouxSum f P =
      ∑ i : Fin P.length, (P.point i.succ - P.point i.castSucc) * sSup (f '' P.subinterval i) := by
  rfl

/-- Definitional formula for `lowerDarbouxSum`. -/
theorem lowerDarbouxSum_def (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) :
    lowerDarbouxSum f P =
      ∑ i : Fin P.length, (P.point i.succ - P.point i.castSucc) * sInf (f '' P.subinterval i) := by
  rfl

/-- The upper Darboux sum over the degenerate singleton partition vanishes. -/
@[simp]
theorem upperDarbouxSum_singleton (f : ℝ → ℝ) (a : ℝ) :
    upperDarbouxSum f (IntervalPartition.singleton a) = 0 := by
  rw [upperDarbouxSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : (IntervalPartition.singleton a).length = 0 := IntervalPartition.length_singleton a
  exact (Nat.not_lt_zero i.val (h0 ▸ i.isLt)).elim

/-- The lower Darboux sum over the degenerate singleton partition vanishes. -/
@[simp]
theorem lowerDarbouxSum_singleton (f : ℝ → ℝ) (a : ℝ) :
    lowerDarbouxSum f (IntervalPartition.singleton a) = 0 := by
  rw [lowerDarbouxSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : (IntervalPartition.singleton a).length = 0 := IntervalPartition.length_singleton a
  exact (Nat.not_lt_zero i.val (h0 ▸ i.isLt)).elim

private theorem sum_pair_eq {a b : ℝ} (hab : a < b) (G : ℝ → ℝ → ℝ) :
    ∑ i : Fin (IntervalPartition.pair hab.le).length,
      G ((IntervalPartition.pair hab.le).point i.castSucc)
        ((IntervalPartition.pair hab.le).point i.succ) = G a b := by
  set P := IntervalPartition.pair hab.le
  have hlen : P.length = 1 := IntervalPartition.length_pair hab
  let i₀ : Fin P.length := ⟨0, by omega⟩
  rw [Finset.sum_eq_single i₀]
  · have hc : i₀.castSucc = 0 := by
      ext
      rfl
    have hs : i₀.succ = Fin.last P.length := by
      ext
      simp [i₀, hlen]
    rw [hc, hs, P.point_zero, P.point_last]
  · intro i _ hi
    exfalso
    apply hi
    ext
    omega
  · intro h
    exact (h (Finset.mem_univ i₀)).elim

/-- For `a < b`, the upper Darboux sum over the two-endpoint partition `{a, b}` equals
`(b - a) * sSup (f '' Set.Icc a b)`. -/
theorem upperDarbouxSum_pair {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    upperDarbouxSum f (IntervalPartition.pair hab.le) = (b - a) * sSup (f '' Set.Icc a b) := by
  rw [upperDarbouxSum_def]
  simpa [IntervalPartition.subinterval_def] using
    sum_pair_eq hab (fun u v ↦ (v - u) * sSup (f '' Set.Icc u v))

/-- For `a < b`, the lower Darboux sum over the two-endpoint partition `{a, b}` equals
`(b - a) * sInf (f '' Set.Icc a b)`. -/
theorem lowerDarbouxSum_pair {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    lowerDarbouxSum f (IntervalPartition.pair hab.le) = (b - a) * sInf (f '' Set.Icc a b) := by
  rw [lowerDarbouxSum_def]
  simpa [IntervalPartition.subinterval_def] using
    sum_pair_eq hab (fun u v ↦ (v - u) * sInf (f '' Set.Icc u v))

/-- For any `a ≤ b`, the upper Darboux sum over `IntervalPartition.pair hab` equals
`(b - a) * sSup (f '' Set.Icc a b)`. -/
theorem upperDarbouxSum_pair_of_le {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    upperDarbouxSum f (IntervalPartition.pair hab) = (b - a) * sSup (f '' Set.Icc a b) := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact upperDarbouxSum_pair hlt f
  · have hpair : IntervalPartition.pair le_rfl = IntervalPartition.singleton a := by
      ext x
      simp
    rw [hpair, upperDarbouxSum_singleton, sub_self, zero_mul]

/-- For any `a ≤ b`, the lower Darboux sum over `IntervalPartition.pair hab` equals
`(b - a) * sInf (f '' Set.Icc a b)`. -/
theorem lowerDarbouxSum_pair_of_le {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    lowerDarbouxSum f (IntervalPartition.pair hab) = (b - a) * sInf (f '' Set.Icc a b) := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact lowerDarbouxSum_pair hlt f
  · have hpair : IntervalPartition.pair le_rfl = IntervalPartition.singleton a := by
      ext x
      simp
    rw [hpair, lowerDarbouxSum_singleton, sub_self, zero_mul]

private theorem sum_append_eq {a c b : ℝ} (P : IntervalPartition a c) (Q : IntervalPartition c b)
    (G : ℝ → ℝ → ℝ) :
    ∑ i : Fin (P.append Q).length,
      G ((P.append Q).point i.castSucc) ((P.append Q).point i.succ) =
      (∑ i : Fin P.length, G (P.point i.castSucc) (P.point i.succ)) +
      (∑ j : Fin Q.length, G (Q.point j.castSucc) (Q.point j.succ)) := by
  set R := P.append Q
  have hlen : R.length = P.length + Q.length := P.length_append Q
  have hcard : R.points.card = P.length + Q.length + 1 := by
    rw [← R.length_add_one, hlen]
  let φ : Fin (P.length + Q.length + 1) → ℝ := fun i ↦
    if h : i.val ≤ P.length then P.point ⟨i.val, by omega⟩
    else Q.point ⟨i.val - P.length, by omega⟩
  have hφ_mem : ∀ i, φ i ∈ R.points := by
    intro i
    dsimp only [φ]
    rw [IntervalPartition.points_append]
    split_ifs with h
    · exact Finset.mem_union_left Q.points (P.point_mem _)
    · exact Finset.mem_union_right P.points (Q.point_mem _)
  have hφ_mono : StrictMono φ := by
    intro i₁ i₂ hlt
    dsimp only [φ]
    split_ifs with h₁ h₂ h₂
    · exact P.point_strictMono (Fin.mk_lt_mk.mpr hlt)
    · have hle : P.point ⟨i₁.val, by omega⟩ ≤ P.point (Fin.last P.length) :=
        P.point_strictMono.monotone (Fin.le_last _)
      have h0lt : (0 : Fin (Q.length + 1)) < ⟨i₂.val - P.length, by omega⟩ := by
        simp only [Fin.lt_def, Fin.val_zero]
        omega
      have hltQ : Q.point 0 < Q.point ⟨i₂.val - P.length, by omega⟩ :=
        Q.point_strictMono h0lt
      rw [P.point_last] at hle
      rw [Q.point_zero] at hltQ
      exact lt_of_le_of_lt hle hltQ
    · omega
    · exact Q.point_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hφ_eq : φ = R.points.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard hφ_mem hφ_mono
  have hR_eq : ∀ (i : Fin (R.length + 1)) (j : Fin (P.length + Q.length + 1)),
      i.val = j.val → R.point i = φ j := by
    intro i j hij
    rw [R.point_def, hφ_eq]
    exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := R.points)).mpr hij
  have hφ_left : ∀ (i : Fin (P.length + 1)), φ ⟨i.val, by omega⟩ = P.point i := by
    intro i
    dsimp only [φ]
    split_ifs with h
    · congr 1
    · omega
  have hφ_right : ∀ (j : Fin (Q.length + 1)), φ ⟨P.length + j.val, by omega⟩ = Q.point j := by
    intro j
    dsimp only [φ]
    split_ifs with h
    · have hj0 : j.val = 0 := by omega
      have hj : j = 0 := Fin.ext hj0
      have hlast : (⟨P.length + j.val, by omega⟩ : Fin (P.length + 1)) = Fin.last P.length := by
        ext
        simp [hj0]
      rw [hlast, hj, P.point_last, Q.point_zero]
    · congr 1
      ext
      dsimp only
      omega
  have hsumR : ∑ i : Fin R.length, G (R.point i.castSucc) (R.point i.succ) =
      ∑ i : Fin (P.length + Q.length), G (φ i.castSucc) (φ i.succ) := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
    rw [hR_eq i.castSucc (finCongr hlen i).castSucc (by simp),
      hR_eq i.succ (finCongr hlen i).succ (by simp)]
  rw [hsumR, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : φ (Fin.castAdd Q.length i).castSucc = P.point i.castSucc := by
      have hEq : (Fin.castAdd Q.length i).castSucc = ⟨i.castSucc.val, by omega⟩ := by
        ext
        simp
      rw [hEq, hφ_left]
    have h2 : φ (Fin.castAdd Q.length i).succ = P.point i.succ := by
      have hEq : (Fin.castAdd Q.length i).succ = ⟨i.succ.val, by omega⟩ := by
        ext
        simp
      rw [hEq, hφ_left]
    rw [h1, h2]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : φ (Fin.natAdd P.length j).castSucc = Q.point j.castSucc := by
      have hEq : (Fin.natAdd P.length j).castSucc = ⟨P.length + j.castSucc.val, by omega⟩ := by
        ext
        simp
      rw [hEq, hφ_right]
    have h2 : φ (Fin.natAdd P.length j).succ = Q.point j.succ := by
      have hEq : (Fin.natAdd P.length j).succ = ⟨P.length + j.succ.val, by omega⟩ := by
        ext
        simp [Nat.add_assoc]
      rw [hEq, hφ_right]
    rw [h1, h2]

/-- The upper Darboux sum is additive under concatenation of partitions on adjacent intervals. -/
theorem upperDarbouxSum_append (f : ℝ → ℝ) {a c b : ℝ} (P : IntervalPartition a c)
    (Q : IntervalPartition c b) :
    upperDarbouxSum f (P.append Q) = upperDarbouxSum f P + upperDarbouxSum f Q := by
  simp only [upperDarbouxSum_def, IntervalPartition.subinterval_def]
  exact sum_append_eq P Q (fun u v ↦ (v - u) * sSup (f '' Set.Icc u v))

/-- The lower Darboux sum is additive under concatenation of partitions on adjacent intervals. -/
theorem lowerDarbouxSum_append (f : ℝ → ℝ) {a c b : ℝ} (P : IntervalPartition a c)
    (Q : IntervalPartition c b) :
    lowerDarbouxSum f (P.append Q) = lowerDarbouxSum f P + lowerDarbouxSum f Q := by
  simp only [lowerDarbouxSum_def, IntervalPartition.subinterval_def]
  exact sum_append_eq P Q (fun u v ↦ (v - u) * sInf (f '' Set.Icc u v))

/-- For any bounded function on `[a, b]` and any partition `P`, the lower Darboux sum does not
exceed the upper Darboux sum. -/
theorem lowerDarbouxSum_le_upperDarbouxSum {f : ℝ → ℝ} {a b : ℝ}
    (hba : BddAbove (f '' Set.Icc a b)) (hbb : BddBelow (f '' Set.Icc a b))
    (P : IntervalPartition a b) :
    lowerDarbouxSum f P ≤ upperDarbouxSum f P := by
  rw [lowerDarbouxSum_def, upperDarbouxSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : P.subinterval i ⊆ Set.Icc a b := P.subinterval_subset_Icc i
  rcases (P.subinterval_nonempty i).image f with ⟨y, hy⟩
  have hle : sInf (f '' P.subinterval i) ≤ sSup (f '' P.subinterval i) :=
    (csInf_le (hbb.mono (Set.image_mono hsub)) hy).trans
      (le_csSup (hba.mono (Set.image_mono hsub)) hy)
  exact mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (P.point_castSucc_lt_succ i).le)

private theorem sum_insert_of_not_mem {a b : ℝ} (P : IntervalPartition a b) {c : ℝ}
    (hc : c ∈ Set.Icc a b) (hnot : c ∉ P.points) (G : ℝ → ℝ → ℝ) :
    ∃ k : Fin P.length, P.point k.castSucc < c ∧ c < P.point k.succ ∧
      (∑ j : Fin (P.insert hc).length,
        G ((P.insert hc).point j.castSucc) ((P.insert hc).point j.succ)) +
        G (P.point k.castSucc) (P.point k.succ) =
        (∑ i : Fin P.length, G (P.point i.castSucc) (P.point i.succ)) +
          G (P.point k.castSucc) c + G c (P.point k.succ) := by
  have hac : a < c := lt_of_le_of_ne hc.1 (fun h ↦ hnot (h ▸ P.left_mem))
  have hcb : c < b := lt_of_le_of_ne hc.2 (fun h ↦ hnot (h.symm ▸ P.right_mem))
  let S : Finset (Fin (P.length + 1)) := Finset.univ.filter (fun i ↦ P.point i < c)
  have h0S : (0 : Fin (P.length + 1)) ∈ S := by
    simp [S, hac]
  let i₀ : Fin (P.length + 1) := S.max' ⟨0, h0S⟩
  have hi₀_lt : P.point i₀ < c := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  have hi₀_ne_last : i₀ ≠ Fin.last P.length := by
    intro h
    rw [h, P.point_last] at hi₀_lt
    linarith
  have hi₀_val_lt : i₀.val < P.length := by
    have hle := i₀.isLt
    have hne : i₀.val ≠ P.length := fun h ↦ hi₀_ne_last (by ext; simpa using h)
    omega
  let k : Fin P.length := ⟨i₀.val, hi₀_val_lt⟩
  have hk_cast : k.castSucc = i₀ := by ext; rfl
  have hk_lt_c : P.point k.castSucc < c := hk_cast.symm ▸ hi₀_lt
  have hc_lt_k : c < P.point k.succ := by
    have hnotS : k.succ ∉ S := by
      intro hmem
      have hle : k.succ ≤ i₀ := S.le_max' k.succ hmem
      have hlt : i₀ < k.succ := by
        rw [← hk_cast]
        exact k.castSucc_lt_succ
      exact not_lt_of_ge hle hlt
    have hge : c ≤ P.point k.succ := by
      simpa [S] using hnotS
    exact lt_of_le_of_ne hge (fun h ↦ hnot (h ▸ P.point_mem k.succ))
  refine ⟨k, hk_lt_c, hc_lt_k, ?_⟩
  set Q := P.insert hc
  have hcard : Q.points.card = P.length + 1 + 1 := by
    rw [IntervalPartition.points_insert, Finset.card_insert_of_notMem hnot, ← P.length_add_one]
  have hlen : Q.length = P.length + 1 := by
    have := Q.length_add_one
    omega
  let ψ : Fin (P.length + 1 + 1) → ℝ := fun j ↦
    if hj : j.val ≤ k.val then P.point ⟨j.val, by omega⟩
    else if j.val = k.val + 1 then c
    else P.point ⟨j.val - 1, by omega⟩
  have hψ_lt : ∀ (j : Fin (P.length + 1 + 1)) (hj : j.val ≤ k.val),
      ψ j = P.point ⟨j.val, by omega⟩ := by
    intro j hj
    dsimp only [ψ]
    split_ifs
    rfl
  have hψ_mid : ∀ (j : Fin (P.length + 1 + 1)), j.val = k.val + 1 → ψ j = c := by
    intro j hj
    dsimp only [ψ]
    split_ifs <;> first | rfl | omega
  have hψ_gt : ∀ (j : Fin (P.length + 1 + 1)) (hj : k.val + 1 < j.val),
      ψ j = P.point ⟨j.val - 1, by omega⟩ := by
    intro j hj
    dsimp only [ψ]
    split_ifs <;> first | rfl | omega
  have hψ_mem : ∀ j, ψ j ∈ Q.points := by
    intro j
    dsimp only [ψ]
    rw [IntervalPartition.points_insert]
    split_ifs with h₁ h₂
    · exact Finset.mem_insert_of_mem (P.point_mem _)
    · exact Finset.mem_insert_self c P.points
    · exact Finset.mem_insert_of_mem (P.point_mem _)
  have hψ_mono : StrictMono ψ := by
    intro j₁ j₂ hlt
    dsimp only [ψ]
    split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
    · exact P.point_strictMono (Fin.mk_lt_mk.mpr hlt)
    · have hle : (⟨j₁.val, by omega⟩ : Fin (P.length + 1)) ≤ k.castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc]
        omega
      exact lt_of_le_of_lt (P.point_strictMono.monotone hle) hk_lt_c
    · exact P.point_strictMono (Fin.mk_lt_mk.mpr (by omega))
    · omega
    · omega
    · have hle : k.succ ≤ (⟨j₂.val - 1, by omega⟩ : Fin (P.length + 1)) := by
        simp only [Fin.le_def, Fin.val_succ]
        omega
      exact lt_of_lt_of_le hc_lt_k (P.point_strictMono.monotone hle)
    · omega
    · omega
    · exact P.point_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hψ_eq : ψ = Q.points.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard hψ_mem hψ_mono
  have hQ_eq : ∀ (j : Fin (Q.length + 1)) (j' : Fin (P.length + 1 + 1)),
      j.val = j'.val → Q.point j = ψ j' := by
    intro j j' hjj'
    rw [Q.point_def, hψ_eq]
    exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := Q.points)).mpr hjj'
  have hsumQ :
      ∑ j : Fin Q.length, G (Q.point j.castSucc) (Q.point j.succ) =
        ∑ j : Fin (P.length + 1), G (ψ j.castSucc) (ψ j.succ) := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
    rw [hQ_eq j.castSucc (finCongr hlen j).castSucc (by simp),
      hQ_eq j.succ (finCongr hlen j).succ (by simp)]
  rw [hsumQ, Fin.sum_univ_succAbove _ k.succ]
  have hterm_succ : G (ψ k.succ.castSucc) (ψ k.succ.succ) = G c (P.point k.succ) := by
    have h1 : ψ k.succ.castSucc = c := hψ_mid _ (by simp)
    have h2 : ψ k.succ.succ = P.point k.succ := by
      rw [hψ_gt _ (by simp)]
      congr 1
    rw [h1, h2]
  rw [hterm_succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hterm_k : G (ψ (k.succ.succAbove k).castSucc) (ψ (k.succ.succAbove k).succ) =
      G (P.point k.castSucc) c := by
    have habove : k.succ.succAbove k = k.castSucc :=
      Fin.succAbove_of_castSucc_lt k.succ k k.castSucc_lt_succ
    rw [habove]
    have h1 : ψ k.castSucc.castSucc = P.point k.castSucc := by
      rw [hψ_lt _ (by simp)]
      congr 1
    have h2 : ψ k.castSucc.succ = c := hψ_mid _ (by simp)
    rw [h1, h2]
  rw [hterm_k]
  have herase :
      ∑ i ∈ Finset.univ.erase k,
        G (ψ (k.succ.succAbove i).castSucc) (ψ (k.succ.succAbove i).succ) =
      ∑ i ∈ Finset.univ.erase k, G (P.point i.castSucc) (P.point i.succ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have habove : k.succ.succAbove i = i.castSucc := by
        refine Fin.succAbove_of_castSucc_lt k.succ i ?_
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [habove]
      have h1 : ψ i.castSucc.castSucc = P.point i.castSucc := by
        rw [hψ_lt _ (by simp; omega)]
        congr 1
      have h2 : ψ i.castSucc.succ = P.point i.succ := by
        rw [hψ_lt _ (by simp; omega)]
        congr 1
      rw [h1, h2]
    · have habove : k.succ.succAbove i = i.succ := by
        refine Fin.succAbove_of_le_castSucc k.succ i ?_
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [habove]
      have h1 : ψ i.succ.castSucc = P.point i.castSucc := by
        rw [hψ_gt _ (by simp; omega)]
        congr 1
      have h2 : ψ i.succ.succ = P.point i.succ := by
        rw [hψ_gt _ (by simp; omega)]
        congr 1
      rw [h1, h2]
  rw [herase]
  have hsumP :
      ∑ i : Fin P.length, G (P.point i.castSucc) (P.point i.succ) =
        G (P.point k.castSucc) (P.point k.succ) +
          ∑ i ∈ Finset.univ.erase k, G (P.point i.castSucc) (P.point i.succ) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  linarith

/-- Inserting a subdivision point into a partition does not increase the upper Darboux sum. -/
theorem upperDarbouxSum_insert_le {f : ℝ → ℝ} {a b : ℝ} (hba : BddAbove (f '' Set.Icc a b))
    (P : IntervalPartition a b) {c : ℝ} (hc : c ∈ Set.Icc a b) :
    upperDarbouxSum f (P.insert hc) ≤ upperDarbouxSum f P := by
  by_cases hmem : c ∈ P.points
  · have hEq : P.insert hc = P := by
      ext x
      rw [IntervalPartition.points_insert, Finset.insert_eq_of_mem hmem]
    rw [hEq]
  · simp only [upperDarbouxSum_def, IntervalPartition.subinterval_def]
    rcases sum_insert_of_not_mem P hc hmem
      (fun u v ↦ (v - u) * sSup (f '' Set.Icc u v)) with ⟨k, hlt1, hlt2, hsum⟩
    have hba_k : BddAbove (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) :=
      hba.mono (Set.image_mono (P.subinterval_subset_Icc k))
    have hle1 : sSup (f '' Set.Icc (P.point k.castSucc) c) ≤
        sSup (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) :=
      csSup_le_csSup hba_k ((Set.nonempty_Icc.mpr hlt1.le).image f)
        (Set.image_mono (Set.Icc_subset_Icc_right hlt2.le))
    have hle2 : sSup (f '' Set.Icc c (P.point k.succ)) ≤
        sSup (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) :=
      csSup_le_csSup hba_k ((Set.nonempty_Icc.mpr hlt2.le).image f)
        (Set.image_mono (Set.Icc_subset_Icc_left hlt1.le))
    have hm1 := mul_le_mul_of_nonneg_left hle1 (sub_nonneg.mpr hlt1.le)
    have hm2 := mul_le_mul_of_nonneg_left hle2 (sub_nonneg.mpr hlt2.le)
    have hsplit :
        (c - P.point k.castSucc) * sSup (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) +
          (P.point k.succ - c) * sSup (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) =
        (P.point k.succ - P.point k.castSucc) *
          sSup (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) := by
      ring
    linarith

/-- Inserting a subdivision point into a partition does not decrease the lower Darboux sum. -/
theorem lowerDarbouxSum_le_insert {f : ℝ → ℝ} {a b : ℝ} (hbb : BddBelow (f '' Set.Icc a b))
    (P : IntervalPartition a b) {c : ℝ} (hc : c ∈ Set.Icc a b) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum f (P.insert hc) := by
  by_cases hmem : c ∈ P.points
  · have hEq : P.insert hc = P := by
      ext x
      rw [IntervalPartition.points_insert, Finset.insert_eq_of_mem hmem]
    rw [hEq]
  · simp only [lowerDarbouxSum_def, IntervalPartition.subinterval_def]
    rcases sum_insert_of_not_mem P hc hmem
      (fun u v ↦ (v - u) * sInf (f '' Set.Icc u v)) with ⟨k, hlt1, hlt2, hsum⟩
    have hbb_k : BddBelow (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) :=
      hbb.mono (Set.image_mono (P.subinterval_subset_Icc k))
    have hle1 : sInf (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) ≤
        sInf (f '' Set.Icc (P.point k.castSucc) c) :=
      csInf_le_csInf hbb_k ((Set.nonempty_Icc.mpr hlt1.le).image f)
        (Set.image_mono (Set.Icc_subset_Icc_right hlt2.le))
    have hle2 : sInf (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) ≤
        sInf (f '' Set.Icc c (P.point k.succ)) :=
      csInf_le_csInf hbb_k ((Set.nonempty_Icc.mpr hlt2.le).image f)
        (Set.image_mono (Set.Icc_subset_Icc_left hlt1.le))
    have hm1 := mul_le_mul_of_nonneg_left hle1 (sub_nonneg.mpr hlt1.le)
    have hm2 := mul_le_mul_of_nonneg_left hle2 (sub_nonneg.mpr hlt2.le)
    have hsplit :
        (c - P.point k.castSucc) * sInf (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) +
          (P.point k.succ - c) * sInf (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) =
        (P.point k.succ - P.point k.castSucc) *
          sInf (f '' Set.Icc (P.point k.castSucc) (P.point k.succ)) := by
      ring
    linarith

private theorem upperDarbouxSum_union_finset_le {f : ℝ → ℝ} {a b : ℝ}
    (hba : BddAbove (f '' Set.Icc a b)) :
    ∀ (S : Finset ℝ) (P Q : IntervalPartition a b),
      (∀ x ∈ S, x ∈ Set.Icc a b) → Q.points = P.points ∪ S →
      upperDarbouxSum f Q ≤ upperDarbouxSum f P := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro P Q _ hQ
    have hEq : Q = P := by
      ext x
      simp [hQ]
    rw [hEq]
  | insert c S _ ih =>
    intro P Q hS hQ
    have hc : c ∈ Set.Icc a b := hS c (Finset.mem_insert_self c S)
    have hQ' : Q.points = (P.insert hc).points ∪ S := by
      rw [hQ, IntervalPartition.points_insert, Finset.union_insert, Finset.insert_union]
    exact (ih (P.insert hc) Q (fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)) hQ').trans
      (upperDarbouxSum_insert_le hba P hc)

private theorem lowerDarbouxSum_le_union_finset {f : ℝ → ℝ} {a b : ℝ}
    (hbb : BddBelow (f '' Set.Icc a b)) :
    ∀ (S : Finset ℝ) (P Q : IntervalPartition a b),
      (∀ x ∈ S, x ∈ Set.Icc a b) → Q.points = P.points ∪ S →
      lowerDarbouxSum f P ≤ lowerDarbouxSum f Q := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro P Q _ hQ
    have hEq : Q = P := by
      ext x
      simp [hQ]
    rw [hEq]
  | insert c S _ ih =>
    intro P Q hS hQ
    have hc : c ∈ Set.Icc a b := hS c (Finset.mem_insert_self c S)
    have hQ' : Q.points = (P.insert hc).points ∪ S := by
      rw [hQ, IntervalPartition.points_insert, Finset.union_insert, Finset.insert_union]
    exact (lowerDarbouxSum_le_insert hbb P hc).trans
      (ih (P.insert hc) Q (fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)) hQ')

/-- Refining a partition does not increase the upper Darboux sum. -/
theorem upperDarbouxSum_le_of_le {f : ℝ → ℝ} {a b : ℝ} (hba : BddAbove (f '' Set.Icc a b))
    {P Q : IntervalPartition a b} (hPQ : P ≤ Q) :
    upperDarbouxSum f Q ≤ upperDarbouxSum f P :=
  upperDarbouxSum_union_finset_le hba Q.points P Q Q.subset_Icc
    (Finset.union_eq_right.mpr hPQ).symm

/-- Refining a partition does not decrease the lower Darboux sum. -/
theorem lowerDarbouxSum_le_of_le {f : ℝ → ℝ} {a b : ℝ} (hbb : BddBelow (f '' Set.Icc a b))
    {P Q : IntervalPartition a b} (hPQ : P ≤ Q) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum f Q :=
  lowerDarbouxSum_le_union_finset hbb Q.points P Q Q.subset_Icc
    (Finset.union_eq_right.mpr hPQ).symm

/-- For any bounded function on `[a, b]` and any two partitions `P` and `Q`, the lower Darboux
sum of `P` does not exceed the upper Darboux sum of `Q`. -/
theorem lowerDarbouxSum_le_upperDarbouxSum_of_any {f : ℝ → ℝ} {a b : ℝ}
    (hba : BddAbove (f '' Set.Icc a b)) (hbb : BddBelow (f '' Set.Icc a b))
    (P Q : IntervalPartition a b) :
    lowerDarbouxSum f P ≤ upperDarbouxSum f Q :=
  calc lowerDarbouxSum f P ≤ lowerDarbouxSum f (P.union Q) :=
        lowerDarbouxSum_le_of_le hbb (P.le_union_left Q)
    _ ≤ upperDarbouxSum f (P.union Q) := lowerDarbouxSum_le_upperDarbouxSum hba hbb (P.union Q)
    _ ≤ upperDarbouxSum f Q := upperDarbouxSum_le_of_le hba (P.le_union_right Q)

/-! ### Upper and lower Darboux integrals and Darboux's criterion -/

/-- The upper Darboux integral of `f` on `[a, b]`, defined as the infimum of all upper Darboux
sums over finite partitions of `[a, b]`. -/
noncomputable def upperDarbouxIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ P : IntervalPartition a b, upperDarbouxSum f P = x}

/-- The lower Darboux integral of `f` on `[a, b]`, defined as the supremum of all lower Darboux
sums over finite partitions of `[a, b]`. -/
noncomputable def lowerDarbouxIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ P : IntervalPartition a b, lowerDarbouxSum f P = x}

/-- Definitional formula for `upperDarbouxIntegral`. -/
theorem upperDarbouxIntegral_def (f : ℝ → ℝ) (a b : ℝ) :
    upperDarbouxIntegral f a b =
      sInf {x : ℝ | ∃ P : IntervalPartition a b, upperDarbouxSum f P = x} := by
  rfl

/-- Definitional formula for `lowerDarbouxIntegral`. -/
theorem lowerDarbouxIntegral_def (f : ℝ → ℝ) (a b : ℝ) :
    lowerDarbouxIntegral f a b =
      sSup {x : ℝ | ∃ P : IntervalPartition a b, lowerDarbouxSum f P = x} := by
  rfl

/-- A function `f : ℝ → ℝ` is Darboux integrable on `[a, b]` if `a ≤ b`, `f` is bounded on `[a, b]`,
and its lower and upper Darboux integrals agree. -/
def IsDarbouxIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ BddAbove (f '' Set.Icc a b) ∧ BddBelow (f '' Set.Icc a b) ∧
    lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b

/-- Characterization of `IsDarbouxIntegrable`. -/
@[simp]
theorem isDarbouxIntegrable_iff {f : ℝ → ℝ} {a b : ℝ} :
    IsDarbouxIntegrable f a b ↔
      a ≤ b ∧ BddAbove (f '' Set.Icc a b) ∧ BddBelow (f '' Set.Icc a b) ∧
        lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b := by
  rfl

/-- No function is Darboux integrable on an inverted interval `[a, b]` with `b < a`. -/
theorem not_isDarbouxIntegrable_of_gt {f : ℝ → ℝ} {a b : ℝ} (hba : b < a) :
    ¬ IsDarbouxIntegrable f a b :=
  fun h ↦ not_le_of_gt hba h.1

/-- The upper Darboux integral does not exceed the upper Darboux sum of any partition. -/
theorem upperDarbouxIntegral_le_upperDarbouxSum {f : ℝ → ℝ} {a b : ℝ}
    (hba : BddAbove (f '' Set.Icc a b)) (hbb : BddBelow (f '' Set.Icc a b))
    (P : IntervalPartition a b) :
    upperDarbouxIntegral f a b ≤ upperDarbouxSum f P := by
  rw [upperDarbouxIntegral_def]
  refine csInf_le ⟨lowerDarbouxSum f P, ?_⟩ ⟨P, rfl⟩
  rintro x ⟨Q, rfl⟩
  exact lowerDarbouxSum_le_upperDarbouxSum_of_any hba hbb P Q

/-- The lower Darboux sum of any partition does not exceed the lower Darboux integral. -/
theorem lowerDarbouxSum_le_lowerDarbouxIntegral {f : ℝ → ℝ} {a b : ℝ}
    (hba : BddAbove (f '' Set.Icc a b)) (hbb : BddBelow (f '' Set.Icc a b))
    (P : IntervalPartition a b) :
    lowerDarbouxSum f P ≤ lowerDarbouxIntegral f a b := by
  rw [lowerDarbouxIntegral_def]
  refine le_csSup ⟨upperDarbouxSum f P, ?_⟩ ⟨P, rfl⟩
  rintro x ⟨Q, rfl⟩
  exact lowerDarbouxSum_le_upperDarbouxSum_of_any hba hbb Q P

/-- For any bounded function on `[a, b]` with `a ≤ b`, the lower Darboux integral does not exceed
the upper Darboux integral. -/
theorem lowerDarbouxIntegral_le_upperDarbouxIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hba : BddAbove (f '' Set.Icc a b)) (hbb : BddBelow (f '' Set.Icc a b)) :
    lowerDarbouxIntegral f a b ≤ upperDarbouxIntegral f a b := by
  rw [lowerDarbouxIntegral_def, upperDarbouxIntegral_def]
  have hneL : {x : ℝ | ∃ P : IntervalPartition a b, lowerDarbouxSum f P = x}.Nonempty :=
    ⟨lowerDarbouxSum f (IntervalPartition.pair hab), IntervalPartition.pair hab, rfl⟩
  have hneU : {x : ℝ | ∃ P : IntervalPartition a b, upperDarbouxSum f P = x}.Nonempty :=
    ⟨upperDarbouxSum f (IntervalPartition.pair hab), IntervalPartition.pair hab, rfl⟩
  refine csSup_le hneL ?_
  rintro x ⟨P, rfl⟩
  refine le_csInf hneU ?_
  rintro y ⟨Q, rfl⟩
  exact lowerDarbouxSum_le_upperDarbouxSum_of_any hba hbb P Q

/-- Darboux's integrability criterion: a bounded function on `[a, b]` (`a ≤ b`) is Darboux
integrable if and only if for every `ε > 0` there exists a partition `P` of `[a, b]` whose upper
and lower Darboux sums differ by less than `ε`. -/
theorem isDarbouxIntegrable_iff_darboux_criterion {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hba : BddAbove (f '' Set.Icc a b)) (hbb : BddBelow (f '' Set.Icc a b)) :
    IsDarbouxIntegrable f a b ↔
      ∀ ε > 0, ∃ P : IntervalPartition a b, upperDarbouxSum f P - lowerDarbouxSum f P < ε := by
  constructor
  · intro hInt ε hε
    have heq : lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b := hInt.2.2.2
    have hneU : {x : ℝ | ∃ P : IntervalPartition a b, upperDarbouxSum f P = x}.Nonempty :=
      ⟨upperDarbouxSum f (IntervalPartition.pair hab), IntervalPartition.pair hab, rfl⟩
    have hneL : {x : ℝ | ∃ P : IntervalPartition a b, lowerDarbouxSum f P = x}.Nonempty :=
      ⟨lowerDarbouxSum f (IntervalPartition.pair hab), IntervalPartition.pair hab, rfl⟩
    have hU : upperDarbouxIntegral f a b < upperDarbouxIntegral f a b + ε / 2 := by linarith
    have hL : lowerDarbouxIntegral f a b - ε / 2 < lowerDarbouxIntegral f a b := by linarith
    rw [upperDarbouxIntegral_def] at hU
    rcases exists_lt_of_csInf_lt hneU hU with ⟨x₁, ⟨P₁, rfl⟩, hx₁⟩
    rw [lowerDarbouxIntegral_def] at hL
    rcases exists_lt_of_lt_csSup hneL hL with ⟨x₂, ⟨P₂, rfl⟩, hx₂⟩
    rw [← upperDarbouxIntegral_def] at hx₁
    rw [← lowerDarbouxIntegral_def] at hx₂
    refine ⟨P₁.union P₂, ?_⟩
    have hle1 : upperDarbouxSum f (P₁.union P₂) ≤ upperDarbouxSum f P₁ :=
      upperDarbouxSum_le_of_le hba (P₁.le_union_left P₂)
    have hle2 : lowerDarbouxSum f P₂ ≤ lowerDarbouxSum f (P₁.union P₂) :=
      lowerDarbouxSum_le_of_le hbb (P₁.le_union_right P₂)
    linarith
  · intro hcrit
    refine ⟨hab, hba, hbb,
      le_antisymm (lowerDarbouxIntegral_le_upperDarbouxIntegral hab hba hbb) ?_⟩
    by_contra hlt
    push Not at hlt
    set ε := upperDarbouxIntegral f a b - lowerDarbouxIntegral f a b
    have hε : 0 < ε := sub_pos.mpr hlt
    rcases hcrit ε hε with ⟨P, hP⟩
    have h1 := upperDarbouxIntegral_le_upperDarbouxSum hba hbb P
    have h2 := lowerDarbouxSum_le_lowerDarbouxIntegral hba hbb P
    linarith

/-! ### Concrete integrability and non-integrability witnesses -/

/-- Every upper Darboux sum of a constant function `c` on `[a, b]` equals `c * (b - a)`. -/
theorem upperDarbouxSum_const (c : ℝ) {a b : ℝ} (P : IntervalPartition a b) :
    upperDarbouxSum (fun _ ↦ c) P = c * (b - a) := by
  rw [upperDarbouxSum_def]
  have hterm : ∀ i : Fin P.length,
      (P.point i.succ - P.point i.castSucc) * sSup ((fun _ ↦ c) '' P.subinterval i) =
        (P.point i.succ - P.point i.castSucc) * c := by
    intro i
    rw [Set.Nonempty.image_const (P.subinterval_nonempty i), csSup_singleton]
  simp_rw [hterm]
  rw [← Finset.sum_mul, P.sum_subinterval_length, mul_comm]

/-- Every lower Darboux sum of a constant function `c` on `[a, b]` equals `c * (b - a)`. -/
theorem lowerDarbouxSum_const (c : ℝ) {a b : ℝ} (P : IntervalPartition a b) :
    lowerDarbouxSum (fun _ ↦ c) P = c * (b - a) := by
  rw [lowerDarbouxSum_def]
  have hterm : ∀ i : Fin P.length,
      (P.point i.succ - P.point i.castSucc) * sInf ((fun _ ↦ c) '' P.subinterval i) =
        (P.point i.succ - P.point i.castSucc) * c := by
    intro i
    rw [Set.Nonempty.image_const (P.subinterval_nonempty i), csInf_singleton]
  simp_rw [hterm]
  rw [← Finset.sum_mul, P.sum_subinterval_length, mul_comm]

/-- The upper Darboux integral of a constant function `c` on `[a, b]` (`a ≤ b`) is
`c * (b - a)`. -/
theorem upperDarbouxIntegral_const (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    upperDarbouxIntegral (fun _ ↦ c) a b = c * (b - a) := by
  rw [upperDarbouxIntegral_def]
  have hset : {x : ℝ | ∃ P : IntervalPartition a b, upperDarbouxSum (fun _ ↦ c) P = x} =
      {c * (b - a)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, rfl⟩
      exact upperDarbouxSum_const c P
    · rintro rfl
      exact ⟨IntervalPartition.pair hab, upperDarbouxSum_const c _⟩
  rw [hset, csInf_singleton]

/-- The lower Darboux integral of a constant function `c` on `[a, b]` (`a ≤ b`) is
`c * (b - a)`. -/
theorem lowerDarbouxIntegral_const (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    lowerDarbouxIntegral (fun _ ↦ c) a b = c * (b - a) := by
  rw [lowerDarbouxIntegral_def]
  have hset : {x : ℝ | ∃ P : IntervalPartition a b, lowerDarbouxSum (fun _ ↦ c) P = x} =
      {c * (b - a)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, rfl⟩
      exact lowerDarbouxSum_const c P
    · rintro rfl
      exact ⟨IntervalPartition.pair hab, lowerDarbouxSum_const c _⟩
  rw [hset, csSup_singleton]

/-- Every constant function is Darboux integrable on `[a, b]` whenever `a ≤ b`. -/
theorem isDarbouxIntegrable_const (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    IsDarbouxIntegrable (fun _ ↦ c) a b := by
  refine ⟨hab, ⟨c, ?_⟩, ⟨c, ?_⟩, ?_⟩
  · rintro _ ⟨_, _, rfl⟩
    exact le_rfl
  · rintro _ ⟨_, _, rfl⟩
    exact le_rfl
  · rw [lowerDarbouxIntegral_const c hab, upperDarbouxIntegral_const c hab]

/-- The Dirichlet indicator function is bounded above by `1` on every closed interval `[a, b]`. -/
theorem bddAbove_image_dirichlet_Icc (a b : ℝ) :
    BddAbove
      ((fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) ''
        Set.Icc a b) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  dsimp only
  split_ifs <;> norm_num

/-- The Dirichlet indicator function is bounded below by `0` on every closed interval `[a, b]`. -/
theorem bddBelow_image_dirichlet_Icc (a b : ℝ) :
    BddBelow
      ((fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) ''
        Set.Icc a b) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  dsimp only
  split_ifs <;> norm_num

/-- Every upper Darboux sum of the Dirichlet indicator function on `[a, b]` equals `b - a`. -/
theorem upperDarbouxSum_dirichlet {a b : ℝ} (P : IntervalPartition a b) :
    upperDarbouxSum
      (fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) P = b - a := by
  rw [upperDarbouxSum_def]
  have hterm : ∀ i : Fin P.length,
      (P.point i.succ - P.point i.castSucc) *
        sSup ((fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) ''
          P.subinterval i) =
      P.point i.succ - P.point i.castSucc := by
    intro i
    have hsup :
        sSup ((fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) ''
          P.subinterval i) = 1 := by
      rcases exists_rat_btwn (P.point_castSucc_lt_succ i) with ⟨q, hq1, hq2⟩
      have h1mem : (1 : ℝ) ∈
          (fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) ''
            P.subinterval i := by
        refine ⟨(q : ℝ), ⟨hq1.le, hq2.le⟩, ?_⟩
        dsimp only
        split_ifs with h
        · rfl
        · exact (h ⟨q, rfl⟩).elim
      refine le_antisymm ?_ (le_csSup (bddAbove_image_dirichlet_Icc _ _) h1mem)
      refine csSup_le ⟨1, h1mem⟩ ?_
      rintro _ ⟨x, _, rfl⟩
      dsimp only
      split_ifs <;> norm_num
    rw [hsup, mul_one]
  simp_rw [hterm]
  exact P.sum_subinterval_length

/-- Every lower Darboux sum of the Dirichlet indicator function on `[a, b]` equals `0`. -/
theorem lowerDarbouxSum_dirichlet {a b : ℝ} (P : IntervalPartition a b) :
    lowerDarbouxSum
      (fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) P = 0 := by
  rw [lowerDarbouxSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hinf :
      sInf ((fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) ''
        P.subinterval i) = 0 := by
    rcases exists_irrational_btwn (P.point_castSucc_lt_succ i) with ⟨r, hirr, hr1, hr2⟩
    have h0mem : (0 : ℝ) ∈
        (fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) ''
          P.subinterval i := by
      refine ⟨r, ⟨hr1.le, hr2.le⟩, ?_⟩
      dsimp only
      split_ifs with h
      · exact (hirr h).elim
      · rfl
    refine le_antisymm (csInf_le (bddBelow_image_dirichlet_Icc _ _) h0mem) ?_
    refine le_csInf ⟨0, h0mem⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    dsimp only
    split_ifs <;> norm_num
  rw [hinf, mul_zero]

/-- The upper Darboux integral of the Dirichlet indicator function on `[0, 1]` equals `1`. -/
theorem upperDarbouxIntegral_dirichlet :
    upperDarbouxIntegral
      (fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) 0 1 = 1 := by
  rw [upperDarbouxIntegral_def]
  have hset :
      {x : ℝ | ∃ P : IntervalPartition 0 1,
        upperDarbouxSum
          (fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) P = x} =
      {1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, rfl⟩
      rw [upperDarbouxSum_dirichlet P]
      norm_num
    · rintro rfl
      refine ⟨IntervalPartition.pair (by norm_num : (0 : ℝ) ≤ 1), ?_⟩
      rw [upperDarbouxSum_dirichlet]
      norm_num
  rw [hset, csInf_singleton]

/-- The lower Darboux integral of the Dirichlet indicator function on `[0, 1]` equals `0`. -/
theorem lowerDarbouxIntegral_dirichlet :
    lowerDarbouxIntegral
      (fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) 0 1 = 0 := by
  rw [lowerDarbouxIntegral_def]
  have hset :
      {x : ℝ | ∃ P : IntervalPartition 0 1,
        lowerDarbouxSum
          (fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) P = x} =
      {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, rfl⟩
      exact lowerDarbouxSum_dirichlet P
    · rintro rfl
      exact ⟨IntervalPartition.pair (by norm_num : (0 : ℝ) ≤ 1), lowerDarbouxSum_dirichlet _⟩
  rw [hset, csSup_singleton]

/-- The Dirichlet indicator function on `[0, 1]` is bounded yet fails to be Darboux integrable
(its lower Darboux integral is `0` while its upper Darboux integral is `1`). -/
theorem not_isDarbouxIntegrable_dirichlet :
    ¬ IsDarbouxIntegrable
      (fun x : ℝ ↦ @ite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _) 1 0) 0 1 := by
  intro hInt
  have heq := hInt.2.2.2
  rw [lowerDarbouxIntegral_dirichlet, upperDarbouxIntegral_dirichlet] at heq
  norm_num at heq

end Real
