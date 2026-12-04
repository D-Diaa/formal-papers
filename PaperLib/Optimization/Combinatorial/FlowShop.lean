/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import PaperLib.Optimization.Scheduling.SingleMachine

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Permutation Flow Shop Scheduling and Grid Precedence

Reusable theory for deterministic non-preemptive permutation flow-shop scheduling
($F_m \mid \mathrm{prmu} \mid \gamma$) over linearly ordered abelian monoids and groups. Each
job `j : Fin n` visits machines `0, ..., m - 1` in fixed machine order with processing time
`p j k : R`, and all machines process the jobs in the same permutation order
`π : Equiv.Perm (Fin n)`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `FlowShop.PrecStep`: directed precedence step relation on the `n × m` operation grid
  `Fin n × Fin m`.
- `FlowShop.gridPredMax`: maximum of the at most two grid predecessors of `(j, k)`.
- `FlowShop.completionTime`, `FlowShop.permCompletionTime`, `FlowShop.makespan`: classical
  dynamic-programming completion-time table and makespan `C_{\max}(\pi)`.
- `FlowShop.IsSchedule`: feasibility predicate for a completion-time table `T` under `(p, π)`.
- `FlowShop.maxLateness`, `FlowShop.doubleMaxLateness`, `FlowShop.totalTardiness`,
  `FlowShop.maxTardiness`, `FlowShop.doubleMaxTardiness`, `FlowShop.tardyCount`,
  `FlowShop.weightedTardiness`: standard flow-shop due-date objectives.
- `FlowShop.HasDiffBound`: two-dimensional grid marginal-difference lower-bound predicate.

## Main results

- `FlowShop.precStep_acyclic`, `FlowShop.precStep_unique_start`, `FlowShop.precStep_unique_end`:
  acyclicity and unique source/sink properties of the precedence grid digraph.
- `FlowShop.completionTime_eq_gridPredMax_add`, `FlowShop.completionTime_nonneg`,
  `FlowShop.completionTime_mono_machine`, `FlowShop.completionTime_mono_job`,
  `FlowShop.completionTime_mono`: uniform recurrence, nonnegativity, and coordinatewise
  monotonicity of the DP table.
- `FlowShop.isSchedule_permCompletionTime`, `FlowShop.permCompletionTime_le_of_isSchedule`,
  `FlowShop.exists_optimal_perm_makespan`: DP schedule feasibility, componentwise minimality among
  all feasible schedules, and existence of a makespan-optimal permutation.
- `FlowShop.doubleMaxLateness_eq_maxLateness`, `FlowShop.doubleMaxTardiness_eq_maxTardiness`:
  collapse of machine-indexed double maxima to last-machine maxima under machine monotonicity.
- `FlowShop.hasDiffBound_completionTime`, `FlowShop.grid_telescope_le`,
  `FlowShop.grid_telescope_last_le`: two-dimensional grid telescoping lower bounds.
- `FlowShop.witness_perm_fin2_fin3`, `FlowShop.witness_telescope_equality_and_strict_fin2_fin3`,
  `FlowShop.witness_not_isSchedule_fin2_fin3`: concrete `2 × 3` optimality, sharpness, and
  infeasibility witnesses.

## References

* M. L. Pinedo, *Scheduling: Theory, Algorithms, and Systems*, 5th ed., Springer, Cham, 2016,
  ISBN 978-3-319-26578-0.
* S. M. Johnson, "Optimal two- and three-stage production schedules with setup times included",
  *Naval Research Logistics Quarterly* 1(1) (1954), 61–68, DOI `10.1002/nav.3800010110`.
* R. L. Graham, E. L. Lawler, J. K. Lenstra, and A. H. G. Rinnooy Kan, "Optimization and
  approximation in deterministic sequencing and scheduling: a survey", *Annals of Discrete
  Mathematics* 5 (1979), 287–326, DOI `10.1016/S0167-5060(08)70356-X`.
-/

public section

namespace FlowShop

/-! ### Precedence grid digraph -/

section PrecGrid

/-- Directed precedence step on the `n × m` operation grid `Fin n × Fin m`: either advancing one
job position on the same machine `(j, k) → (j + 1, k)` or advancing one machine for the same job
position `(j, k) → (j, k + 1)`. -/
@[expose] def PrecStep (n m : ℕ) (a b : Fin n × Fin m) : Prop :=
  (a.1.1 + 1 = b.1.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ a.2.1 + 1 = b.2.1)

lemma precStep_def (n m : ℕ) (a b : Fin n × Fin m) :
    PrecStep n m a b =
      ((a.1.1 + 1 = b.1.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ a.2.1 + 1 = b.2.1)) := rfl

@[simp, grind =] lemma precStep_iff (n m : ℕ) (a b : Fin n × Fin m) :
    PrecStep n m a b ↔
      (a.1.1 + 1 = b.1.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ a.2.1 + 1 = b.2.1) := Iff.rfl

/-- Decidable instance for the precedence step relation `PrecStep`. -/
instance instDecidableRelPrecStep (n m : ℕ) : DecidableRel (PrecStep n m) :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

/-- Every precedence step strictly increases the coordinate index sum `a.1.1 + a.2.1` by `1`. -/
theorem precStep_sum_lt {n m : ℕ} {a b : Fin n × Fin m} (h : PrecStep n m a b) :
    a.1.1 + a.2.1 < b.1.1 + b.2.1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h2' : a.2.1 = b.2.1 := congrArg Fin.val h2; omega
  · have h1' : a.1.1 = b.1.1 := congrArg Fin.val h1; omega

/-- Every nonempty directed walk in `PrecStep n m` strictly increases `a.1.1 + a.2.1`. -/
theorem transGen_precStep_sum_lt {n m : ℕ} {a b : Fin n × Fin m}
    (h : Relation.TransGen (PrecStep n m) a b) : a.1.1 + a.2.1 < b.1.1 + b.2.1 := by
  induction h with
  | single hab => exact precStep_sum_lt hab
  | tail _ hbc ih => exact ih.trans (precStep_sum_lt hbc)

/-- The precedence grid digraph `(Fin n × Fin m, PrecStep n m)` is acyclic. -/
theorem precStep_acyclic (n m : ℕ) (x : Fin n × Fin m) :
    ¬ Relation.TransGen (PrecStep n m) x x :=
  fun h ↦ (transGen_precStep_sum_lt h).false

/-- When `0 < n` and `0 < m`, `(0, 0)` has no incoming precedence step. -/
theorem precStep_no_in_zero {n m : ℕ} [NeZero n] [NeZero m] (a : Fin n × Fin m) :
    ¬ PrecStep n m a (0, 0) := by
  rintro (⟨h, _⟩ | ⟨_, h⟩) <;> simp at h

/-- When `0 < n` and `0 < m`, `(0, 0)` is the unique source (vertex with no incoming step). -/
theorem precStep_unique_start {n m : ℕ} [NeZero n] [NeZero m] (b : Fin n × Fin m)
    (h : ∀ a, ¬ PrecStep n m a b) : b = (0, 0) := by
  refine Prod.ext ?_ ?_
  · by_contra hne
    have h2 : b.1.1 ≠ 0 := fun heq ↦ hne (Fin.ext (by simp [heq]))
    exact h (⟨b.1.1 - 1, by omega⟩, b.2)
      (Or.inl ⟨Nat.sub_add_cancel (Nat.pos_of_ne_zero h2), rfl⟩)
  · by_contra hne
    have h2 : b.2.1 ≠ 0 := fun heq ↦ hne (Fin.ext (by simp [heq]))
    exact h (b.1, ⟨b.2.1 - 1, by omega⟩)
      (Or.inr ⟨rfl, Nat.sub_add_cancel (Nat.pos_of_ne_zero h2)⟩)

/-- When `n = n' + 1` and `m = m' + 1`, `(Fin.last n', Fin.last m')` has no outgoing step. -/
theorem precStep_no_out_last {n m : ℕ} (b : Fin (n + 1) × Fin (m + 1)) :
    ¬ PrecStep (n + 1) (m + 1) (Fin.last n, Fin.last m) b := by
  rintro (⟨h, _⟩ | ⟨_, h⟩) <;> simp [Fin.last] at h <;> omega

/-- When `0 < n` and `0 < m`, `(⊤, ⊤)` is the unique sink (vertex with no outgoing step). -/
theorem precStep_unique_end {n m : ℕ} [NeZero n] [NeZero m] (a : Fin n × Fin m)
    (h : ∀ b, ¬ PrecStep n m a b) : a = (⊤, ⊤) := by
  refine Prod.ext ?_ ?_
  · by_contra hne
    have h2 : a.1.1 ≠ n - 1 := fun heq ↦ hne (Fin.ext (heq.trans (Fin.val_top n).symm))
    exact h (⟨a.1.1 + 1, by omega⟩, a.2) (Or.inl ⟨rfl, rfl⟩)
  · by_contra hne
    have h2 : a.2.1 ≠ m - 1 := fun heq ↦ hne (Fin.ext (heq.trans (Fin.val_top m).symm))
    exact h (a.1, ⟨a.2.1 + 1, by omega⟩) (Or.inr ⟨rfl, rfl⟩)

end PrecGrid

/-! ### Predecessor maximum and classical completion-time DP -/

section GridPredMax

variable {α : Type*} [Zero α] [Max α] {n m : ℕ}

/-- Maximum of the at most two grid predecessors of `(j, k)`: `0` at `(0, 0)`, `f 0 k` at
`(0, k + 1)`, `f j 0` at `(j + 1, 0)`, and `max (f (j + 1) k) (f j (k + 1))` at
`(j + 1, k + 1)`. -/
@[expose] def gridPredMax (f : Fin n → Fin m → α) : Fin n → Fin m → α
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, hj⟩, ⟨k + 1, hk⟩ => f ⟨0, hj⟩ ⟨k, Nat.lt_of_succ_lt hk⟩
  | ⟨j + 1, hj⟩, ⟨0, hk⟩ => f ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨0, hk⟩
  | ⟨j + 1, hj⟩, ⟨k + 1, hk⟩ =>
      max (f ⟨j + 1, hj⟩ ⟨k, Nat.lt_of_succ_lt hk⟩) (f ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨k + 1, hk⟩)

lemma gridPredMax_def (f : Fin n → Fin m → α) (j : Fin n) (k : Fin m) :
    gridPredMax f j k =
      match j, k with
      | ⟨0, _⟩, ⟨0, _⟩ => 0
      | ⟨0, hj⟩, ⟨k' + 1, hk⟩ => f ⟨0, hj⟩ ⟨k', Nat.lt_of_succ_lt hk⟩
      | ⟨j' + 1, hj⟩, ⟨0, hk⟩ => f ⟨j', Nat.lt_of_succ_lt hj⟩ ⟨0, hk⟩
      | ⟨j' + 1, hj⟩, ⟨k' + 1, hk⟩ =>
          max (f ⟨j' + 1, hj⟩ ⟨k', Nat.lt_of_succ_lt hk⟩)
            (f ⟨j', Nat.lt_of_succ_lt hj⟩ ⟨k' + 1, hk⟩) := by
  cases j with | mk j hj => cases k with | mk k hk => cases j <;> cases k <;> rfl

@[simp, grind =] lemma gridPredMax_zero_zero [NeZero n] [NeZero m] (f : Fin n → Fin m → α) :
    gridPredMax f 0 0 = 0 := by
  have hn : (0 : Fin n) = ⟨0, NeZero.pos n⟩ := rfl
  have hm : (0 : Fin m) = ⟨0, NeZero.pos m⟩ := rfl
  rw [hn, hm, gridPredMax]

@[simp, grind =] lemma gridPredMax_zero_succ [NeZero n] (f : Fin n → Fin m → α)
    (k : ℕ) (hk : k + 1 < m) :
    gridPredMax f 0 ⟨k + 1, hk⟩ = f 0 ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  have hn : (0 : Fin n) = ⟨0, NeZero.pos n⟩ := rfl
  rw [hn, gridPredMax]

@[simp, grind =] lemma gridPredMax_succ_zero [NeZero m] (f : Fin n → Fin m → α)
    (j : ℕ) (hj : j + 1 < n) :
    gridPredMax f ⟨j + 1, hj⟩ 0 = f ⟨j, Nat.lt_of_succ_lt hj⟩ 0 := by
  have hm : (0 : Fin m) = ⟨0, NeZero.pos m⟩ := rfl
  rw [hm, gridPredMax]

@[simp, grind =] lemma gridPredMax_succ_succ (f : Fin n → Fin m → α)
    (j : ℕ) (hj : j + 1 < n) (k : ℕ) (hk : k + 1 < m) :
    gridPredMax f ⟨j + 1, hj⟩ ⟨k + 1, hk⟩ =
      max (f ⟨j + 1, hj⟩ ⟨k, Nat.lt_of_succ_lt hk⟩) (f ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨k + 1, hk⟩) :=
  rfl

end GridPredMax

/-- Pointwise monotonicity of `FlowShop.gridPredMax`. -/
theorem gridPredMax_mono {α : Type*} [Zero α] [LinearOrder α] {n m : ℕ}
    {f g : Fin n → Fin m → α} (hfg : ∀ j k, f j k ≤ g j k) (j : Fin n) (k : Fin m) :
    gridPredMax f j k ≤ gridPredMax g j k := by
  cases j with | mk j hj => cases k with | mk k hk =>
  cases j <;> cases k
  · exact le_rfl
  · exact hfg _ _
  · exact hfg _ _
  · exact max_le_max (hfg _ _) (hfg _ _)

section CompletionTime

variable {R : Type*} [AddCommMonoid R] [LinearOrder R] {n m : ℕ}

/-- Classical flow-shop dynamic-programming completion time `C(j, k)` for processing-time
matrix `p : Fin n → Fin m → R`: defined recursively along the diagonal `j.1 + k.1`, matching
`p 0 0` at `(0, 0)` and `gridPredMax (completionTime p) j k + p j k` elsewhere. -/
@[expose] def completionTime (p : Fin n → Fin m → R) (j : Fin n) (k : Fin m) : R :=
  match j, k with
  | ⟨0, hj⟩, ⟨0, hk⟩ => p ⟨0, hj⟩ ⟨0, hk⟩
  | ⟨0, hj⟩, ⟨k' + 1, hk⟩ =>
      completionTime p ⟨0, hj⟩ ⟨k', Nat.lt_of_succ_lt hk⟩ + p ⟨0, hj⟩ ⟨k' + 1, hk⟩
  | ⟨j' + 1, hj⟩, ⟨0, hk⟩ =>
      completionTime p ⟨j', Nat.lt_of_succ_lt hj⟩ ⟨0, hk⟩ + p ⟨j' + 1, hj⟩ ⟨0, hk⟩
  | ⟨j' + 1, hj⟩, ⟨k' + 1, hk⟩ =>
      max (completionTime p ⟨j' + 1, hj⟩ ⟨k', Nat.lt_of_succ_lt hk⟩)
        (completionTime p ⟨j', Nat.lt_of_succ_lt hj⟩ ⟨k' + 1, hk⟩) + p ⟨j' + 1, hj⟩ ⟨k' + 1, hk⟩
termination_by j.1 + k.1

lemma completionTime_def (p : Fin n → Fin m → R) (j : Fin n) (k : Fin m) :
    completionTime p j k =
      match j, k with
      | ⟨0, hj⟩, ⟨0, hk⟩ => p ⟨0, hj⟩ ⟨0, hk⟩
      | ⟨0, hj⟩, ⟨k' + 1, hk⟩ =>
          completionTime p ⟨0, hj⟩ ⟨k', Nat.lt_of_succ_lt hk⟩ + p ⟨0, hj⟩ ⟨k' + 1, hk⟩
      | ⟨j' + 1, hj⟩, ⟨0, hk⟩ =>
          completionTime p ⟨j', Nat.lt_of_succ_lt hj⟩ ⟨0, hk⟩ + p ⟨j' + 1, hj⟩ ⟨0, hk⟩
      | ⟨j' + 1, hj⟩, ⟨k' + 1, hk⟩ =>
          max (completionTime p ⟨j' + 1, hj⟩ ⟨k', Nat.lt_of_succ_lt hk⟩)
            (completionTime p ⟨j', Nat.lt_of_succ_lt hj⟩ ⟨k' + 1, hk⟩) +
            p ⟨j' + 1, hj⟩ ⟨k' + 1, hk⟩ := by
  cases j with | mk j hj => cases k with | mk k hk =>
  cases j <;> cases k <;> simp [completionTime]

@[simp, grind =] lemma completionTime_zero_zero [NeZero n] [NeZero m] (p : Fin n → Fin m → R) :
    completionTime p 0 0 = p 0 0 := by
  have hn : (0 : Fin n) = ⟨0, NeZero.pos n⟩ := rfl
  have hm : (0 : Fin m) = ⟨0, NeZero.pos m⟩ := rfl
  rw [hn, hm, completionTime]

@[simp, grind =] lemma completionTime_zero_succ [NeZero n] (p : Fin n → Fin m → R)
    (k : ℕ) (hk : k + 1 < m) :
    completionTime p 0 ⟨k + 1, hk⟩ =
      completionTime p 0 ⟨k, Nat.lt_of_succ_lt hk⟩ + p 0 ⟨k + 1, hk⟩ := by
  have hn : (0 : Fin n) = ⟨0, NeZero.pos n⟩ := rfl
  rw [hn, completionTime]

@[simp, grind =] lemma completionTime_succ_zero [NeZero m] (p : Fin n → Fin m → R)
    (j : ℕ) (hj : j + 1 < n) :
    completionTime p ⟨j + 1, hj⟩ 0 =
      completionTime p ⟨j, Nat.lt_of_succ_lt hj⟩ 0 + p ⟨j + 1, hj⟩ 0 := by
  have hm : (0 : Fin m) = ⟨0, NeZero.pos m⟩ := rfl
  rw [hm, completionTime]

@[simp, grind =] lemma completionTime_succ_succ (p : Fin n → Fin m → R)
    (j : ℕ) (hj : j + 1 < n) (k : ℕ) (hk : k + 1 < m) :
    completionTime p ⟨j + 1, hj⟩ ⟨k + 1, hk⟩ =
      max (completionTime p ⟨j + 1, hj⟩ ⟨k, Nat.lt_of_succ_lt hk⟩)
        (completionTime p ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨k + 1, hk⟩) +
        p ⟨j + 1, hj⟩ ⟨k + 1, hk⟩ := by
  rw [completionTime]

/-- Uniform recurrence relating `completionTime` to `gridPredMax`. -/
theorem completionTime_eq_gridPredMax_add (p : Fin n → Fin m → R) (j : Fin n) (k : Fin m) :
    completionTime p j k = gridPredMax (completionTime p) j k + p j k := by
  cases j with | mk j hj => cases k with | mk k hk =>
  cases j <;> cases k
  · rw [completionTime, gridPredMax, zero_add]
  · rw [completionTime, gridPredMax]
  · rw [completionTime, gridPredMax]
  · rw [completionTime, gridPredMax]

section Ordered

variable [IsOrderedAddMonoid R]

/-- Under nonnegative processing times, every completion time is nonnegative. -/
theorem completionTime_nonneg {p : Fin n → Fin m → R} (hp : ∀ j k, 0 ≤ p j k) (j : Fin n)
    (k : Fin m) : 0 ≤ completionTime p j k := by
  have haux : ∀ s : ℕ, ∀ j : Fin n, ∀ k : Fin m, j.1 + k.1 = s → 0 ≤ completionTime p j k := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro j k hsum
      cases j with | mk j hj => cases k with | mk k hk =>
      cases j with
      | zero =>
        cases k with
        | zero => rw [completionTime]; exact hp _ _
        | succ k =>
          rw [completionTime]
          have hprev := ih k (by simp only at hsum; omega)
            ⟨0, hj⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ (Nat.zero_add k)
          exact add_nonneg hprev (hp _ _)
      | succ j =>
        cases k with
        | zero =>
          rw [completionTime]
          have hprev := ih j (by simp only at hsum; omega)
            ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨0, hk⟩ (Nat.add_zero j)
          exact add_nonneg hprev (hp _ _)
        | succ k =>
          rw [completionTime]
          have hprev := ih ((j + 1) + k) (by simp only at hsum; omega)
            ⟨j + 1, hj⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ rfl
          exact add_nonneg (le_max_of_le_left hprev) (hp _ _)
  exact haux (j.1 + k.1) j k rfl

/-- Under nonnegative processing times, the predecessor maximum never exceeds completion time. -/
theorem gridPredMax_le_completionTime {p : Fin n → Fin m → R} (hp : ∀ j k, 0 ≤ p j k)
    (j : Fin n) (k : Fin m) :
    gridPredMax (completionTime p) j k ≤ completionTime p j k := by
  rw [completionTime_eq_gridPredMax_add]
  exact le_add_of_nonneg_right (hp j k)

/-- Under nonnegative processing times, completion time is monotone in machine index. -/
theorem completionTime_mono_machine {p : Fin n → Fin m → R} (hp : ∀ j k, 0 ≤ p j k) (j : Fin n) :
    Monotone (completionTime p j) := by
  intro k₁ k₂ hk
  have hstep : ∀ d : ℕ, ∀ (hd : k₁.1 + d < m),
      completionTime p j k₁ ≤ completionTime p j ⟨k₁.1 + d, hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd; have h : (⟨k₁.1 + 0, hd⟩ : Fin m) = k₁ := Fin.ext (Nat.add_zero _); rw [h]
    | succ d ih =>
      intro hd
      have hd' : k₁.1 + d < m := Nat.lt_of_succ_lt hd
      refine (ih hd').trans ?_
      cases j with | mk j hj => cases j with
      | zero =>
        change completionTime p ⟨0, hj⟩ ⟨k₁.1 + d, hd'⟩ ≤
          completionTime p ⟨0, hj⟩ ⟨(k₁.1 + d) + 1, hd⟩
        rw [completionTime]
        exact le_add_of_nonneg_right (hp _ _)
      | succ j =>
        change completionTime p ⟨j + 1, hj⟩ ⟨k₁.1 + d, hd'⟩ ≤
          completionTime p ⟨j + 1, hj⟩ ⟨(k₁.1 + d) + 1, hd⟩
        rw [completionTime]
        exact (le_max_left _ _).trans (le_add_of_nonneg_right (hp _ _))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have hq : k₂ = ⟨k₁.1 + d, by omega⟩ := Fin.ext (by omega)
  rw [hq]; exact hstep d (by omega)

/-- Under nonnegative processing times, completion time is monotone in job position. -/
theorem completionTime_mono_job {p : Fin n → Fin m → R} (hp : ∀ j k, 0 ≤ p j k) (k : Fin m) :
    Monotone (fun j ↦ completionTime p j k) := by
  intro j₁ j₂ hj
  have hstep : ∀ d : ℕ, ∀ (hd : j₁.1 + d < n),
      completionTime p j₁ k ≤ completionTime p ⟨j₁.1 + d, hd⟩ k := by
    intro d
    induction d with
    | zero =>
      intro hd; have h : (⟨j₁.1 + 0, hd⟩ : Fin n) = j₁ := Fin.ext (Nat.add_zero _); rw [h]
    | succ d ih =>
      intro hd
      have hd' : j₁.1 + d < n := Nat.lt_of_succ_lt hd
      refine (ih hd').trans ?_
      cases k with | mk k hk => cases k with
      | zero =>
        change completionTime p ⟨j₁.1 + d, hd'⟩ ⟨0, hk⟩ ≤
          completionTime p ⟨(j₁.1 + d) + 1, hd⟩ ⟨0, hk⟩
        rw [completionTime]
        exact le_add_of_nonneg_right (hp _ _)
      | succ k =>
        change completionTime p ⟨j₁.1 + d, hd'⟩ ⟨k + 1, hk⟩ ≤
          completionTime p ⟨(j₁.1 + d) + 1, hd⟩ ⟨k + 1, hk⟩
        rw [completionTime]
        exact (le_max_right _ _).trans (le_add_of_nonneg_right (hp _ _))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  have hq : j₂ = ⟨j₁.1 + d, by omega⟩ := Fin.ext (by omega)
  rw [hq]; exact hstep d (by omega)

/-- Under nonnegative processing times, `completionTime p` is jointly monotone in job and machine
indices. -/
theorem completionTime_mono {p : Fin n → Fin m → R} (hp : ∀ j k, 0 ≤ p j k)
    {j₁ j₂ : Fin n} {k₁ k₂ : Fin m} (hj : j₁ ≤ j₂) (hk : k₁ ≤ k₂) :
    completionTime p j₁ k₁ ≤ completionTime p j₂ k₂ :=
  (completionTime_mono_machine hp j₁ hk).trans (completionTime_mono_job hp k₂ hj)

end Ordered

/-- Completion time of the job at position `α` on machine `k` under permutation `π`. -/
@[expose] def permCompletionTime (p : Fin n → Fin m → R) (π : Equiv.Perm (Fin n)) (α : Fin n)
    (k : Fin m) : R :=
  completionTime (fun a b ↦ p (π a) b) α k

lemma permCompletionTime_def (p : Fin n → Fin m → R) (π : Equiv.Perm (Fin n)) (α : Fin n)
    (k : Fin m) :
    permCompletionTime p π α k = completionTime (fun a b ↦ p (π a) b) α k := rfl

@[simp, grind =] lemma permCompletionTime_apply (p : Fin n → Fin m → R) (π : Equiv.Perm (Fin n))
    (α : Fin n) (k : Fin m) :
    permCompletionTime p π α k = completionTime (fun a b ↦ p (π a) b) α k := rfl

/-- Makespan `C_{\max}(π)` of permutation `π` when `n > 0` and `m > 0`, i.e., the completion time
of the last job position `⊤` on the last machine `⊤`. -/
@[expose] def makespan [NeZero n] [NeZero m] (p : Fin n → Fin m → R) (π : Equiv.Perm (Fin n)) : R :=
  permCompletionTime p π ⊤ ⊤

lemma makespan_def [NeZero n] [NeZero m] (p : Fin n → Fin m → R) (π : Equiv.Perm (Fin n)) :
    makespan p π = permCompletionTime p π ⊤ ⊤ := rfl

@[simp, grind =] lemma makespan_apply [NeZero n] [NeZero m] (p : Fin n → Fin m → R)
    (π : Equiv.Perm (Fin n)) :
    makespan p π = permCompletionTime p π ⊤ ⊤ := rfl

end CompletionTime

/-! ### Schedule feasibility and DP optimality -/

section Schedule

variable {R : Type*}

/-- A completion-time table `T : Fin n → Fin m → R` is a feasible flow-shop schedule for
processing times `p` and job permutation `π` if every operation finishes no earlier than its
processing time, consecutive machines satisfy `T α k + p (π α) (k + 1) ≤ T α (k + 1)`, and
consecutive jobs satisfy `T α k + p (π (α + 1)) k ≤ T (α + 1) k`. -/
@[expose] def IsSchedule [Add R] [LE R] {n m : ℕ} (p : Fin n → Fin m → R) (π : Equiv.Perm (Fin n))
    (T : Fin n → Fin m → R) : Prop :=
  (∀ α k, p (π α) k ≤ T α k) ∧
    (∀ α (k : ℕ) (hk : k + 1 < m),
      T α ⟨k, Nat.lt_of_succ_lt hk⟩ + p (π α) ⟨k + 1, hk⟩ ≤ T α ⟨k + 1, hk⟩) ∧
    (∀ (α : ℕ) (hα : α + 1 < n) k,
      T ⟨α, Nat.lt_of_succ_lt hα⟩ k + p (π ⟨α + 1, hα⟩) k ≤ T ⟨α + 1, hα⟩ k)

lemma isSchedule_def [Add R] [LE R] {n m : ℕ} (p : Fin n → Fin m → R) (π : Equiv.Perm (Fin n))
    (T : Fin n → Fin m → R) :
    IsSchedule p π T =
      ((∀ α k, p (π α) k ≤ T α k) ∧
        (∀ α (k : ℕ) (hk : k + 1 < m),
          T α ⟨k, Nat.lt_of_succ_lt hk⟩ + p (π α) ⟨k + 1, hk⟩ ≤ T α ⟨k + 1, hk⟩) ∧
        (∀ (α : ℕ) (hα : α + 1 < n) k,
          T ⟨α, Nat.lt_of_succ_lt hα⟩ k + p (π ⟨α + 1, hα⟩) k ≤ T ⟨α + 1, hα⟩ k)) := rfl

@[simp, grind =] lemma isSchedule_iff [Add R] [LE R] {n m : ℕ} (p : Fin n → Fin m → R)
    (π : Equiv.Perm (Fin n)) (T : Fin n → Fin m → R) :
    IsSchedule p π T ↔
      (∀ α k, p (π α) k ≤ T α k) ∧
        (∀ α (k : ℕ) (hk : k + 1 < m),
          T α ⟨k, Nat.lt_of_succ_lt hk⟩ + p (π α) ⟨k + 1, hk⟩ ≤ T α ⟨k + 1, hk⟩) ∧
        (∀ (α : ℕ) (hα : α + 1 < n) k,
          T ⟨α, Nat.lt_of_succ_lt hα⟩ k + p (π ⟨α + 1, hα⟩) k ≤ T ⟨α + 1, hα⟩ k) := Iff.rfl

section DPFeasible

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Under nonnegative processing times, `permCompletionTime p π` is a feasible schedule. -/
theorem isSchedule_permCompletionTime {n m : ℕ} {p : Fin n → Fin m → R} (hp : ∀ j k, 0 ≤ p j k)
    (π : Equiv.Perm (Fin n)) : IsSchedule p π (permCompletionTime p π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α k
    have hnonneg : 0 ≤ gridPredMax (completionTime (fun a b ↦ p (π a) b)) α k := by
      cases α with | mk α hα => cases k with | mk k hk =>
      cases α with
      | zero =>
        cases k with
        | zero => exact le_rfl
        | succ k =>
          rw [gridPredMax]
          exact completionTime_nonneg (fun a b ↦ hp (π a) b) _ _
      | succ α =>
        cases k with
        | zero =>
          rw [gridPredMax]
          exact completionTime_nonneg (fun a b ↦ hp (π a) b) _ _
        | succ k =>
          rw [gridPredMax]
          exact le_max_of_le_left (completionTime_nonneg (fun a b ↦ hp (π a) b) _ _)
    rw [permCompletionTime_apply, completionTime_eq_gridPredMax_add]
    exact le_add_of_nonneg_left hnonneg
  · intro α k hk
    cases α with | mk α hα =>
    cases α
    · rw [permCompletionTime_apply, permCompletionTime_apply, completionTime]
    · rw [permCompletionTime_apply, permCompletionTime_apply, completionTime]
      exact add_le_add_left (le_max_left _ _) _
  · intro α hα k
    cases k with | mk k hk =>
    cases k
    · rw [permCompletionTime_apply, permCompletionTime_apply, completionTime]
    · rw [permCompletionTime_apply, permCompletionTime_apply, completionTime]
      exact add_le_add_left (le_max_right _ _) _

/-- Every feasible schedule `T` for `(p, π)` dominates `permCompletionTime p π` componentwise. -/
theorem permCompletionTime_le_of_isSchedule {n m : ℕ} {p : Fin n → Fin m → R}
    {π : Equiv.Perm (Fin n)} {T : Fin n → Fin m → R} (hT : IsSchedule p π T) :
    ∀ α k, permCompletionTime p π α k ≤ T α k := by
  rcases hT with ⟨h0, hmach, hjob⟩
  have haux : ∀ s : ℕ, ∀ α : Fin n, ∀ k : Fin m, α.1 + k.1 = s →
      permCompletionTime p π α k ≤ T α k := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro α k hsum
      cases α with | mk α hα => cases k with | mk k hk =>
      cases α with
      | zero =>
        cases k with
        | zero => rw [permCompletionTime_apply, completionTime]; exact h0 _ _
        | succ k =>
          rw [permCompletionTime_apply, completionTime]
          have hprev := ih k (by simp only at hsum; omega)
            ⟨0, hα⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ (Nat.zero_add k)
          exact (add_le_add_left hprev _).trans (hmach _ k hk)
      | succ α =>
        cases k with
        | zero =>
          rw [permCompletionTime_apply, completionTime]
          have hprev := ih α (by simp only at hsum; omega)
            ⟨α, Nat.lt_of_succ_lt hα⟩ ⟨0, hk⟩ (Nat.add_zero α)
          exact (add_le_add_left hprev _).trans (hjob α hα _)
        | succ k =>
          rw [permCompletionTime_apply, completionTime]
          have hprev1 := ih ((α + 1) + k) (by simp only at hsum; omega)
            ⟨α + 1, hα⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ rfl
          have hprev2 := ih (α + (k + 1)) (by simp only at hsum; omega)
            ⟨α, Nat.lt_of_succ_lt hα⟩ ⟨k + 1, hk⟩ rfl
          rw [max_add]
          exact max_le
            ((add_le_add_left hprev1 _).trans (hmach _ k hk))
            ((add_le_add_left hprev2 _).trans (hjob α hα _))
  intro α k
  exact haux (α.1 + k.1) α k rfl

end DPFeasible

/-- Because `Equiv.Perm (Fin n)` is finite and nonempty, every nonempty flow-shop instance admits a
makespan-minimizing permutation `π*`. -/
theorem exists_optimal_perm_makespan [AddCommMonoid R] [LinearOrder R] {n m : ℕ}
    [NeZero n] [NeZero m] (p : Fin n → Fin m → R) :
    ∃ πStar : Equiv.Perm (Fin n), ∀ π : Equiv.Perm (Fin n), makespan p πStar ≤ makespan p π := by
  obtain ⟨πStar, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n))) (makespan p)
      Finset.univ_nonempty
  exact ⟨πStar, fun π ↦ hmin π (Finset.mem_univ π)⟩

end Schedule

/-! ### Objective functions and machine-monotonicity collapse -/

section Objectives

/-- Maximum lateness `L_{\max} = \max_j (C_{j, m - 1} - d_j)` of a completion-time table `C`
relative to due dates `d`. -/
@[expose] def maxLateness {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ}
    [NeZero n] [NeZero m] (C : Fin n → Fin m → R) (d : Fin n → R) : R :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ C j ⊤ - d j)

lemma maxLateness_def {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ} [NeZero n] [NeZero m]
    (C : Fin n → Fin m → R) (d : Fin n → R) :
    maxLateness C d = Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ C j ⊤ - d j) := rfl

@[simp, grind =] lemma maxLateness_apply {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ}
    [NeZero n] [NeZero m] (C : Fin n → Fin m → R) (d : Fin n → R) :
    maxLateness C d = Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ C j ⊤ - d j) := rfl

/-- Double-maximum lateness `\max_{j, k} (C_{j, k} - d_j)` over all jobs and machines. -/
@[expose] def doubleMaxLateness {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ}
    [NeZero n] [NeZero m] (C : Fin n → Fin m → R) (d : Fin n → R) : R :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : Fin n × Fin m ↦ C x.1 x.2 - d x.1)

lemma doubleMaxLateness_def {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ}
    [NeZero n] [NeZero m] (C : Fin n → Fin m → R) (d : Fin n → R) :
    doubleMaxLateness C d =
      Finset.univ.sup' Finset.univ_nonempty (fun x : Fin n × Fin m ↦ C x.1 x.2 - d x.1) := rfl

@[simp, grind =] lemma doubleMaxLateness_apply {R : Type*} [AddCommGroup R] [LinearOrder R]
    {n m : ℕ} [NeZero n] [NeZero m] (C : Fin n → Fin m → R) (d : Fin n → R) :
    doubleMaxLateness C d =
      Finset.univ.sup' Finset.univ_nonempty (fun x : Fin n × Fin m ↦ C x.1 x.2 - d x.1) := rfl

/-- Total tardiness `\sum_j \max(0, C_{j, m - 1} - d_j)` using `Scheduling.tardiness`. -/
@[expose] def totalTardiness {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ} [NeZero m]
    (C : Fin n → Fin m → R) (d : Fin n → R) : R :=
  ∑ j : Fin n, Scheduling.tardiness (d j) (C j ⊤)

lemma totalTardiness_def {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ} [NeZero m]
    (C : Fin n → Fin m → R) (d : Fin n → R) :
    totalTardiness C d = ∑ j : Fin n, Scheduling.tardiness (d j) (C j ⊤) := rfl

@[simp, grind =] lemma totalTardiness_apply {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ}
    [NeZero m] (C : Fin n → Fin m → R) (d : Fin n → R) :
    totalTardiness C d = ∑ j : Fin n, Scheduling.tardiness (d j) (C j ⊤) := rfl

/-- Maximum tardiness `T_{\max} = \max_j \max(0, C_{j, m - 1} - d_j)` using
`Scheduling.tardiness`. -/
@[expose] def maxTardiness {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ}
    [NeZero n] [NeZero m] (C : Fin n → Fin m → R) (d : Fin n → R) : R :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ Scheduling.tardiness (d j) (C j ⊤))

lemma maxTardiness_def {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ} [NeZero n] [NeZero m]
    (C : Fin n → Fin m → R) (d : Fin n → R) :
    maxTardiness C d =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ Scheduling.tardiness (d j) (C j ⊤)) := rfl

@[simp, grind =] lemma maxTardiness_apply {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ}
    [NeZero n] [NeZero m] (C : Fin n → Fin m → R) (d : Fin n → R) :
    maxTardiness C d =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ Scheduling.tardiness (d j) (C j ⊤)) := rfl

/-- Double-maximum tardiness `\max_{j, k} \max(0, C_{j, k} - d_j)` over all jobs and machines. -/
@[expose] def doubleMaxTardiness {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ}
    [NeZero n] [NeZero m] (C : Fin n → Fin m → R) (d : Fin n → R) : R :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun x : Fin n × Fin m ↦ Scheduling.tardiness (d x.1) (C x.1 x.2))

lemma doubleMaxTardiness_def {R : Type*} [AddCommGroup R] [LinearOrder R] {n m : ℕ}
    [NeZero n] [NeZero m] (C : Fin n → Fin m → R) (d : Fin n → R) :
    doubleMaxTardiness C d =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : Fin n × Fin m ↦ Scheduling.tardiness (d x.1) (C x.1 x.2)) := rfl

@[simp, grind =] lemma doubleMaxTardiness_apply {R : Type*} [AddCommGroup R] [LinearOrder R]
    {n m : ℕ} [NeZero n] [NeZero m] (C : Fin n → Fin m → R) (d : Fin n → R) :
    doubleMaxTardiness C d =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : Fin n × Fin m ↦ Scheduling.tardiness (d x.1) (C x.1 x.2)) := rfl

/-- Number of tardy jobs `\sum_j \mathbf{1}_{C_{j, m - 1} > d_j}` in `ℕ`. -/
@[expose] def tardyCount {R : Type*} [LinearOrder R] {n m : ℕ} [NeZero m]
    (C : Fin n → Fin m → R) (d : Fin n → R) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦ d j < C j ⊤)).card

lemma tardyCount_def {R : Type*} [LinearOrder R] {n m : ℕ} [NeZero m]
    (C : Fin n → Fin m → R) (d : Fin n → R) :
    tardyCount C d = (Finset.univ.filter (fun j : Fin n ↦ d j < C j ⊤)).card := rfl

@[simp, grind =] lemma tardyCount_apply {R : Type*} [LinearOrder R] {n m : ℕ} [NeZero m]
    (C : Fin n → Fin m → R) (d : Fin n → R) :
    tardyCount C d = (Finset.univ.filter (fun j : Fin n ↦ d j < C j ⊤)).card := rfl

/-- Total weighted tardiness `\sum_j w_j \max(0, C_{j, m - 1} - d_j)`. -/
@[expose] def weightedTardiness {R : Type*} [AddCommGroup R] [Mul R] [LinearOrder R] {n m : ℕ}
    [NeZero m] (C : Fin n → Fin m → R) (w d : Fin n → R) : R :=
  ∑ j : Fin n, w j * Scheduling.tardiness (d j) (C j ⊤)

lemma weightedTardiness_def {R : Type*} [AddCommGroup R] [Mul R] [LinearOrder R] {n m : ℕ}
    [NeZero m] (C : Fin n → Fin m → R) (w d : Fin n → R) :
    weightedTardiness C w d = ∑ j : Fin n, w j * Scheduling.tardiness (d j) (C j ⊤) := rfl

@[simp, grind =] lemma weightedTardiness_apply {R : Type*} [AddCommGroup R] [Mul R] [LinearOrder R]
    {n m : ℕ} [NeZero m] (C : Fin n → Fin m → R) (w d : Fin n → R) :
    weightedTardiness C w d = ∑ j : Fin n, w j * Scheduling.tardiness (d j) (C j ⊤) := rfl

private lemma double_sup'_eq_sup'_top {R : Type*} [LinearOrder R] {n m : ℕ} [NeZero n] [NeZero m]
    (h : Fin n → Fin m → R) (hmono : ∀ j k₁ k₂, k₁ ≤ k₂ → h j k₁ ≤ h j k₂) :
    Finset.univ.sup' Finset.univ_nonempty (fun x : Fin n × Fin m ↦ h x.1 x.2) =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ h j ⊤) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    exact (hmono x.1 x.2 ⊤ le_top).trans
      (Finset.le_sup' (fun j : Fin n ↦ h j ⊤) (Finset.mem_univ x.1))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    exact Finset.le_sup' (fun x : Fin n × Fin m ↦ h x.1 x.2) (Finset.mem_univ (j, ⊤))

/-- When `C` is monotone in machine index, double-maximum lateness collapses to `maxLateness`. -/
theorem doubleMaxLateness_eq_maxLateness {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n m : ℕ} [NeZero n] [NeZero m] (C : Fin n → Fin m → R)
    (d : Fin n → R) (hmono : ∀ j k₁ k₂, k₁ ≤ k₂ → C j k₁ ≤ C j k₂) :
    doubleMaxLateness C d = maxLateness C d := by
  rw [doubleMaxLateness_apply, maxLateness_apply]
  exact double_sup'_eq_sup'_top (fun j k ↦ C j k - d j)
    fun j k₁ k₂ hk ↦ sub_le_sub_right (hmono j k₁ k₂ hk) (d j)

/-- When `C` is monotone in machine index, double-maximum tardiness collapses to `maxTardiness`. -/
theorem doubleMaxTardiness_eq_maxTardiness {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n m : ℕ} [NeZero n] [NeZero m] (C : Fin n → Fin m → R)
    (d : Fin n → R) (hmono : ∀ j k₁ k₂, k₁ ≤ k₂ → C j k₁ ≤ C j k₂) :
    doubleMaxTardiness C d = maxTardiness C d := by
  rw [doubleMaxTardiness_apply, maxTardiness_apply]
  exact double_sup'_eq_sup'_top (fun j k ↦ Scheduling.tardiness (d j) (C j k))
    fun j k₁ k₂ hk ↦ Scheduling.tardiness_mono (d j) (hmono j k₁ k₂ hk)

end Objectives

/-! ### 2D grid marginal-difference bounds and telescoping lower bound -/

section GridTelescope

/-- Marginal-difference lower-bound predicate on an `n × m` table `f : Fin n → Fin m → R` with
step increments `ρ : Fin n → Fin m → R`: every horizontal machine step satisfies
`f j k + ρ j (k + 1) ≤ f j (k + 1)` and every vertical job step satisfies
`f j k + ρ (j + 1) k ≤ f (j + 1) k`. -/
@[expose] def HasDiffBound {R : Type*} [Add R] [LE R] {n m : ℕ} (f ρ : Fin n → Fin m → R) : Prop :=
  (∀ j (k : ℕ) (hk : k + 1 < m),
      f j ⟨k, Nat.lt_of_succ_lt hk⟩ + ρ j ⟨k + 1, hk⟩ ≤ f j ⟨k + 1, hk⟩) ∧
    (∀ (j : ℕ) (hj : j + 1 < n) k,
      f ⟨j, Nat.lt_of_succ_lt hj⟩ k + ρ ⟨j + 1, hj⟩ k ≤ f ⟨j + 1, hj⟩ k)

lemma hasDiffBound_def {R : Type*} [Add R] [LE R] {n m : ℕ} (f ρ : Fin n → Fin m → R) :
    HasDiffBound f ρ =
      ((∀ j (k : ℕ) (hk : k + 1 < m),
          f j ⟨k, Nat.lt_of_succ_lt hk⟩ + ρ j ⟨k + 1, hk⟩ ≤ f j ⟨k + 1, hk⟩) ∧
        (∀ (j : ℕ) (hj : j + 1 < n) k,
          f ⟨j, Nat.lt_of_succ_lt hj⟩ k + ρ ⟨j + 1, hj⟩ k ≤ f ⟨j + 1, hj⟩ k)) := rfl

@[simp, grind =] lemma hasDiffBound_iff {R : Type*} [Add R] [LE R] {n m : ℕ}
    (f ρ : Fin n → Fin m → R) :
    HasDiffBound f ρ ↔
      (∀ j (k : ℕ) (hk : k + 1 < m),
          f j ⟨k, Nat.lt_of_succ_lt hk⟩ + ρ j ⟨k + 1, hk⟩ ≤ f j ⟨k + 1, hk⟩) ∧
        (∀ (j : ℕ) (hj : j + 1 < n) k,
          f ⟨j, Nat.lt_of_succ_lt hj⟩ k + ρ ⟨j + 1, hj⟩ k ≤ f ⟨j + 1, hj⟩ k) := Iff.rfl

/-- Classical `completionTime p` satisfies `HasDiffBound` with step increments `ρ = p`. -/
theorem hasDiffBound_completionTime {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n m : ℕ} (p : Fin n → Fin m → R) :
    HasDiffBound (completionTime p) p := by
  refine ⟨?_, ?_⟩
  · intro j k hk
    cases j with | mk j hj => cases j with
    | zero => rw [completionTime]
    | succ j => rw [completionTime]; exact add_le_add_left (le_max_left _ _) _
  · intro j hj k
    cases k with | mk k hk => cases k with
    | zero => rw [completionTime]
    | succ k => rw [completionTime]; exact add_le_add_left (le_max_right _ _) _

private lemma telescope_chain_le {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {m : ℕ} [NeZero m] (g ρ : Fin m → R)
    (hg : ∀ (k : ℕ) (hk : k + 1 < m),
      g ⟨k, Nat.lt_of_succ_lt hk⟩ + ρ ⟨k + 1, hk⟩ ≤ g ⟨k + 1, hk⟩)
    (k : Fin m) :
    g k + ∑ i ∈ Finset.univ.filter (k < ·), ρ i ≤ g ⊤ := by
  have haux : ∀ d : ℕ, ∀ (hd : k.1 + d < m),
      g k + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k < i ∧ i.1 ≤ k.1 + d), ρ i ≤
        g ⟨k.1 + d, hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hfilt : Finset.univ.filter (fun i : Fin m ↦ k < i ∧ i.1 ≤ k.1 + 0) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, Fin.lt_def]
        omega
      rw [hfilt, Finset.sum_empty, add_zero]
      have hkeq : (⟨k.1 + 0, hd⟩ : Fin m) = k := Fin.ext (Nat.add_zero _)
      rw [hkeq]
    | succ d ih =>
      intro hd
      have hd' : k.1 + d < m := Nat.lt_of_succ_lt hd
      let idx : Fin m := ⟨k.1 + d + 1, hd⟩
      have hfilt :
          Finset.univ.filter (fun i : Fin m ↦ k < i ∧ i.1 ≤ k.1 + (d + 1)) =
            insert idx (Finset.univ.filter (fun i : Fin m ↦ k < i ∧ i.1 ≤ k.1 + d)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          Fin.lt_def]
        dsimp [idx]
        omega
      have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin m ↦ k < i ∧ i.1 ≤ k.1 + d) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le, idx]
        intro _; omega
      rw [hfilt, Finset.sum_insert hnotmem]
      have h1 :
          g k + (ρ idx +
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k < i ∧ i.1 ≤ k.1 + d), ρ i) =
            (g k + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k < i ∧ i.1 ≤ k.1 + d), ρ i) +
              ρ idx := by
        ac_rfl
      rw [h1]
      exact (add_le_add_left (ih hd') (ρ idx)).trans (hg (k.1 + d) hd)
  have hk_le : k.1 ≤ m - 1 := Nat.le_pred_of_lt k.isLt
  have htop_lt : k.1 + (m - 1 - k.1) < m := by omega
  have htop_eq : (⟨k.1 + (m - 1 - k.1), htop_lt⟩ : Fin m) = ⊤ :=
    Fin.ext (by simp [Fin.val_top]; omega)
  have hfilt_eq :
      Finset.univ.filter (fun i : Fin m ↦ k < i ∧ i.1 ≤ k.1 + (m - 1 - k.1)) =
        Finset.univ.filter (k < ·) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ h.1
    · intro h; have hi_lt := i.isLt; exact ⟨h, by omega⟩
  simpa only [htop_eq, hfilt_eq] using haux (m - 1 - k.1) htop_lt

/-- Two-dimensional grid telescoping bound: under `HasDiffBound f ρ`, moving horizontally from
`(α, k)` to `(α, ⊤)` and then vertically to `(⊤, ⊤)` gives
`f α k + ∑_{i > k} ρ α i + ∑_{i > α} ρ i ⊤ ≤ f ⊤ ⊤`. -/
theorem grid_telescope_le {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {n m : ℕ} [NeZero n] [NeZero m] {f ρ : Fin n → Fin m → R} (hf : HasDiffBound f ρ)
    (α : Fin n) (k : Fin m) :
    f α k + (∑ i ∈ Finset.univ.filter (k < ·), ρ α i) +
        (∑ i ∈ Finset.univ.filter (α < ·), ρ i ⊤) ≤
      f ⊤ ⊤ := by
  have hrow := telescope_chain_le (f α) (ρ α) (hf.1 α) k
  have hcol := telescope_chain_le (fun j ↦ f j ⊤) (fun j ↦ ρ j ⊤)
    (fun j hj ↦ hf.2 j hj ⊤) α
  exact (add_le_add_left hrow _).trans hcol

/-- Specialization of `FlowShop.grid_telescope_le` at the last machine `k = ⊤`. -/
theorem grid_telescope_last_le {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {n m : ℕ} [NeZero n] [NeZero m] {f ρ : Fin n → Fin m → R} (hf : HasDiffBound f ρ)
    (α : Fin n) :
    f α ⊤ + ∑ i ∈ Finset.univ.filter (α < ·), ρ i ⊤ ≤ f ⊤ ⊤ := by
  have h := grid_telescope_le hf α ⊤
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ (⊤ : Fin m) < i) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; exact not_lt.mpr le_top
  simpa [hfilt] using h

end GridTelescope

/-! ### Concrete non-vacuity and sharpness witnesses on `n = 2, m = 3` -/

section Witnesses

private def witnessP : Fin 2 → Fin 3 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 4
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 3
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 2

private lemma witnessP_nonneg : ∀ j k, 0 ≤ witnessP j k := fun _ _ ↦ Nat.zero_le _

private lemma perm_fin2_cases (π : Equiv.Perm (Fin 2)) :
    π = Equiv.refl (Fin 2) ∨ π = Equiv.swap 0 1 := by
  have hne : (π 1).1 ≠ (π 0).1 := fun h ↦ π.injective.ne (by decide) (Fin.ext h)
  have h0lt : (π 0).1 < 2 := (π 0).isLt
  have h1lt : (π 1).1 < 2 := (π 1).isLt
  have hcases : ((π 0).1 = 0 ∧ (π 1).1 = 1) ∨ ((π 0).1 = 1 ∧ (π 1).1 = 0) := by omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]

private lemma completionTime_fin2_fin3 (q : Fin 2 → Fin 3 → ℕ) :
    completionTime q 0 0 = q 0 0 ∧
      completionTime q 1 2 =
        max (max (q 0 0 + q 1 0) (q 0 0 + q 0 1) + q 1 1) (q 0 0 + q 0 1 + q 0 2) + q 1 2 := by
  have h00 : completionTime q 0 0 = q 0 0 := completionTime_zero_zero q
  have h01 : completionTime q 0 1 = q 0 0 + q 0 1 := by
    change completionTime q 0 ⟨0 + 1, by decide⟩ = _
    rw [completionTime_zero_succ]; change completionTime q 0 0 + _ = _; rw [h00]; rfl
  have h02 : completionTime q 0 2 = q 0 0 + q 0 1 + q 0 2 := by
    change completionTime q 0 ⟨1 + 1, by decide⟩ = _
    rw [completionTime_zero_succ]; change completionTime q 0 1 + _ = _; rw [h01]; rfl
  have h10 : completionTime q 1 0 = q 0 0 + q 1 0 := by
    change completionTime q ⟨0 + 1, by decide⟩ 0 = _
    rw [completionTime_succ_zero]; change completionTime q 0 0 + _ = _; rw [h00]; rfl
  have h11 : completionTime q 1 1 = max (q 0 0 + q 1 0) (q 0 0 + q 0 1) + q 1 1 := by
    change completionTime q ⟨0 + 1, by decide⟩ ⟨0 + 1, by decide⟩ = _
    rw [completionTime_succ_succ]
    change max (completionTime q 1 0) (completionTime q 0 1) + _ = _
    rw [h10, h01]; rfl
  have h12 : completionTime q 1 2 =
      max (max (q 0 0 + q 1 0) (q 0 0 + q 0 1) + q 1 1) (q 0 0 + q 0 1 + q 0 2) + q 1 2 := by
    change completionTime q ⟨0 + 1, by decide⟩ ⟨1 + 1, by decide⟩ = _
    rw [completionTime_succ_succ]
    change max (completionTime q 1 1) (completionTime q 0 2) + _ = _
    rw [h11, h02]; rfl
  exact ⟨h00, h12⟩

private lemma makespan_witness_id : makespan witnessP (Equiv.refl (Fin 2)) = 9 := by
  have h := (completionTime_fin2_fin3 witnessP).2
  change completionTime witnessP (⊤ : Fin 2) (⊤ : Fin 3) = _ at h
  change completionTime (fun a b ↦ witnessP ((Equiv.refl (Fin 2)) a) b) (⊤ : Fin 2) (⊤ : Fin 3) = 9
  simp only [Equiv.refl_apply] at *; rw [h]; decide

private lemma makespan_witness_swap : makespan witnessP (Equiv.swap 0 1) = 10 := by
  have h := (completionTime_fin2_fin3 (fun a b ↦ witnessP (Equiv.swap 0 1 a) b)).2
  change completionTime (fun a b ↦ witnessP (Equiv.swap 0 1 a) b) (⊤ : Fin 2) (⊤ : Fin 3) = _ at h
  change permCompletionTime witnessP (Equiv.swap 0 1) (⊤ : Fin 2) (⊤ : Fin 3) = 10
  rw [permCompletionTime_apply, h]; decide

/-- Concrete non-vacuity and optimality witness on `n = 2, m = 3` (`ℕ`): `Equiv.refl (Fin 2)`
is a strictly optimal permutation with `makespan = 9 < 10`, and `permCompletionTime` is a feasible
schedule. -/
theorem witness_perm_fin2_fin3 :
    ∃ (p : Fin 2 → Fin 3 → ℕ) (πStar πBad : Equiv.Perm (Fin 2)),
      IsSchedule p πStar (permCompletionTime p πStar) ∧
      makespan p πStar = 9 ∧
      makespan p πBad = 10 ∧
      ∀ π, makespan p πStar ≤ makespan p π := by
  refine ⟨witnessP, Equiv.refl (Fin 2), Equiv.swap 0 1,
    isSchedule_permCompletionTime witnessP_nonneg _, makespan_witness_id, makespan_witness_swap, ?_⟩
  intro π
  rcases perm_fin2_cases π with rfl | rfl
  · exact le_rfl
  · rw [makespan_witness_id, makespan_witness_swap]; decide

/-- Concrete sharpness witness for `FlowShop.grid_telescope_le` on `n = 2, m = 3`: equality holds
at `(0, 0)` for `witnessP` (`2 + (4 + 1) + 2 = 9`), whereas strict inequality holds at `(0, 0)` for
the swapped matrix (`3 + (1 + 2) + 1 = 7 < 10`). -/
theorem witness_telescope_equality_and_strict_fin2_fin3 :
    ∃ (p : Fin 2 → Fin 3 → ℕ),
      (completionTime p 0 0 +
        (∑ i ∈ Finset.univ.filter ((0 : Fin 3) < ·), p 0 i) +
        (∑ i ∈ Finset.univ.filter ((0 : Fin 2) < ·), p i ⊤) =
          completionTime p ⊤ ⊤) ∧
      (completionTime (fun a b ↦ p (Equiv.swap 0 1 a) b) 0 0 +
        (∑ i ∈ Finset.univ.filter ((0 : Fin 3) < ·), p (Equiv.swap 0 1 0) i) +
        (∑ i ∈ Finset.univ.filter ((0 : Fin 2) < ·), p (Equiv.swap 0 1 i) ⊤) <
          completionTime (fun a b ↦ p (Equiv.swap 0 1 a) b) ⊤ ⊤) := by
  refine ⟨witnessP, ?_, ?_⟩
  · have h00 : completionTime witnessP 0 0 = 2 := (completionTime_fin2_fin3 witnessP).1
    have h12 : completionTime witnessP ⊤ ⊤ = 9 := makespan_witness_id
    have hsum1 : ∑ i ∈ Finset.univ.filter ((0 : Fin 3) < ·), witnessP 0 i = 5 := by decide
    have hsum2 : ∑ i ∈ Finset.univ.filter ((0 : Fin 2) < ·), witnessP i ⊤ = 2 := by decide
    rw [h00, h12, hsum1, hsum2]
  · have h00 : completionTime (fun a b ↦ witnessP (Equiv.swap 0 1 a) b) 0 0 = 3 :=
      (completionTime_fin2_fin3 (fun a b ↦ witnessP (Equiv.swap 0 1 a) b)).1
    have h12 : completionTime (fun a b ↦ witnessP (Equiv.swap 0 1 a) b) ⊤ ⊤ = 10 :=
      makespan_witness_swap
    have hsum1 :
        ∑ i ∈ Finset.univ.filter ((0 : Fin 3) < ·), witnessP (Equiv.swap 0 1 0) i = 3 := by
      decide
    have hsum2 :
        ∑ i ∈ Finset.univ.filter ((0 : Fin 2) < ·), witnessP (Equiv.swap 0 1 i) ⊤ = 1 := by
      decide
    rw [h00, h12, hsum1, hsum2]
    decide

/-- Concrete negative witness on `n = 2, m = 3`: a table `T` satisfying operation lower bounds and
job precedence that fails `IsSchedule` because machine precedence fails between machines `0` and `1`
for job position `0`. -/
theorem witness_not_isSchedule_fin2_fin3 :
    ∃ (p : Fin 2 → Fin 3 → ℕ) (π : Equiv.Perm (Fin 2)) (T : Fin 2 → Fin 3 → ℕ),
      (∀ α k, p (π α) k ≤ T α k) ∧
      (∀ (α : ℕ) (hα : α + 1 < 2) k,
        T ⟨α, Nat.lt_of_succ_lt hα⟩ k + p (π ⟨α + 1, hα⟩) k ≤ T ⟨α + 1, hα⟩ k) ∧
      ¬ IsSchedule p π T := by
  let T : Fin 2 → Fin 3 → ℕ := fun α k ↦ if α = 0 then (if k = 0 then 2 else 4) else 10
  refine ⟨witnessP, Equiv.refl (Fin 2), T, ?_, ?_, ?_⟩
  · intro α k; fin_cases α <;> fin_cases k <;> simp [T, witnessP]
  · intro α hα k
    have hα0 : α = 0 := by omega
    subst hα0
    fin_cases k <;> simp [T, witnessP]
  · intro hsched
    have hfail := hsched.2.1 0 0 (by decide)
    simp [T, witnessP] at hfail

end Witnesses

end FlowShop
