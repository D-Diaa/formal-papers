module

public import PaperLib.Optimization.Scheduling.SingleMachine
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Count
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Linarith

/-!
# Single-Machine Permutation Scheduling with Release Dates and Chain Precedences

This module extends `PaperLib.Optimization.Scheduling.SingleMachine` to single-machine
non-preemptive permutation scheduling with job release dates and chain precedence constraints
($1 \mid r_j \mid \gamma$ and $1 \mid \text{chains}, p_j = p, r_j \mid \gamma$) over arbitrary
linearly ordered abelian monoids and groups:

1. **Release-date schedule recurrences**: earliest-start schedule start times
   (`releaseStartTimesAux`, `releaseStartTimes`), completion times
   (`releaseCompletionTimesAux`, `releaseCompletionTimes`), makespan (`releaseMakespanAux`,
   `releaseMakespan`), total completion time (`releaseTotalCompletionTimeAux`,
   `releaseTotalCompletionTime`), total weighted completion time
   (`releaseTotalWeightedCompletionTimeAux`, `releaseTotalWeightedCompletionTime`), total
   tardiness (`releaseTotalTardinessAux`, `releaseTotalTardiness`), and total weighted tardiness
   (`releaseTotalWeightedTardinessAux`, `releaseTotalWeightedTardiness`), with `_def`/`_nil`/
   `_cons`/`_append` identities and initial-time monotonicity lemmas.
2. **Chain precedences and non-decreasing release-date optimality**: chain order preservation
   (`IsChainOrdered`), chain-monotone release dates (`IsChainMonotone`), stable release-date
   insertion sorting (`stableReleaseSort`), pointwise completion-time dominance for equal
   processing times (`releaseCompletionTimes_forall₂_le_of_pairwise`), and global optimality of
   `stableReleaseSort` for $1 \mid \text{chains}, p_j = p, r_j \mid \sum C_j$ under chain-monotone
   release dates (`stableReleaseSort_optimal_for_chains`).
3. **Active-schedule completion-time grid**: the finite candidate completion-time set
   $\Theta = \{r_i + l \cdot p \mid i \in J,\, 1 \le l \le |J|\}$ (`completionTimeGrid`) with
   cardinality bound $|\Theta| \le |J|^2$ (`card_completionTimeGrid_le`) and membership of every
   completion time in any active permutation schedule
   (`mem_completionTimeGrid_of_mem_releaseCompletionTimes`).
4. **Non-vacuity and sharpness witnesses**: a finite witness on `Fin 2` demonstrating that
   chain-monotone release dates are necessary for a chain-feasible schedule to process jobs in
   non-decreasing order of release dates.

## Main declarations

- **Schedule recurrences**: `Scheduling.releaseStartTimesAux`, `Scheduling.releaseStartTimes`,
  `Scheduling.releaseCompletionTimesAux`, `Scheduling.releaseCompletionTimes`,
  `Scheduling.releaseMakespanAux`, `Scheduling.releaseMakespan`,
  `Scheduling.releaseTotalCompletionTimeAux`, `Scheduling.releaseTotalCompletionTime`,
  `Scheduling.releaseTotalWeightedCompletionTimeAux`,
  `Scheduling.releaseTotalWeightedCompletionTime`, `Scheduling.releaseTotalTardinessAux`,
  `Scheduling.releaseTotalTardiness`, `Scheduling.releaseTotalWeightedTardinessAux`,
  `Scheduling.releaseTotalWeightedTardiness`.
- **Monotonicity**: `Scheduling.releaseMakespanAux_mono_start`,
  `Scheduling.releaseCompletionTimesAux_forall₂_le`,
  `Scheduling.releaseTotalCompletionTimeAux_mono_start`,
  `Scheduling.releaseTotalWeightedCompletionTimeAux_mono_start`,
  `Scheduling.releaseTotalTardinessAux_mono_start`,
  `Scheduling.releaseTotalWeightedTardinessAux_mono_start`.
- **Chains & release-date sorting**: `Scheduling.IsChainOrdered`, `Scheduling.IsChainMonotone`,
  `Scheduling.stableReleaseInsert`, `Scheduling.stableReleaseSort`,
  `Scheduling.stableReleaseSort_perm`, `Scheduling.stableReleaseSort_pairwise`,
  `Scheduling.isChainOrdered_stableReleaseSort_of_isChainMonotone`,
  `Scheduling.releaseCompletionTimes_forall₂_le_of_pairwise`,
  `Scheduling.releaseTotalCompletionTime_le_of_pairwise`,
  `Scheduling.stableReleaseSort_optimal_for_chains`.
- **Completion-time grid**: `Scheduling.completionTimeGrid`,
  `Scheduling.card_completionTimeGrid_le`,
  `Scheduling.mem_completionTimeGrid_of_mem_releaseCompletionTimes`.
- **Sharpness witness**: `Scheduling.exists_chain_decreasing_release_no_sorted_schedule`.
-/

public section

namespace Scheduling

/-! ### Release-date schedule recurrences -/

section Recurrences

variable {J R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Earliest start times of a job list `π` starting from machine availability time `t`, where
each job `j` has processing time `p j` and release date `r j`. -/
@[expose] def releaseStartTimesAux (p r : J → R) (t : R) : List J → List R
  | [] => []
  | j :: js => max t (r j) :: releaseStartTimesAux p r (max t (r j) + p j) js

/-- Earliest start times of a job list `π` starting from time `0` with release dates `r`. -/
@[expose] def releaseStartTimes (p r : J → R) (π : List J) : List R :=
  releaseStartTimesAux p r 0 π

lemma releaseStartTimes_def (p r : J → R) (π : List J) :
    releaseStartTimes p r π = releaseStartTimesAux p r 0 π := rfl

@[simp, grind =] lemma releaseStartTimesAux_nil (p r : J → R) (t : R) :
    releaseStartTimesAux p r t [] = [] := rfl

@[simp, grind =] lemma releaseStartTimesAux_cons (p r : J → R) (t : R) (j : J) (js : List J) :
    releaseStartTimesAux p r t (j :: js) =
      max t (r j) :: releaseStartTimesAux p r (max t (r j) + p j) js := rfl

@[simp, grind =] lemma releaseStartTimes_nil (p r : J → R) :
    releaseStartTimes p r [] = [] := rfl

@[simp, grind =] lemma releaseStartTimes_cons (p r : J → R) (j : J) (js : List J) :
    releaseStartTimes p r (j :: js) =
      max 0 (r j) :: releaseStartTimesAux p r (max 0 (r j) + p j) js := rfl

/-- Completion times of a job list `π` starting from machine availability time `t` with
processing times `p` and release dates `r`. -/
@[expose] def releaseCompletionTimesAux (p r : J → R) (t : R) : List J → List R
  | [] => []
  | j :: js => (max t (r j) + p j) :: releaseCompletionTimesAux p r (max t (r j) + p j) js

/-- Completion times of a job list `π` starting from time `0` with release dates `r`. -/
@[expose] def releaseCompletionTimes (p r : J → R) (π : List J) : List R :=
  releaseCompletionTimesAux p r 0 π

lemma releaseCompletionTimes_def (p r : J → R) (π : List J) :
    releaseCompletionTimes p r π = releaseCompletionTimesAux p r 0 π := rfl

@[simp, grind =] lemma releaseCompletionTimesAux_nil (p r : J → R) (t : R) :
    releaseCompletionTimesAux p r t [] = [] := rfl

@[simp, grind =] lemma releaseCompletionTimesAux_cons (p r : J → R) (t : R) (j : J) (js : List J) :
    releaseCompletionTimesAux p r t (j :: js) =
      (max t (r j) + p j) :: releaseCompletionTimesAux p r (max t (r j) + p j) js := rfl

@[simp, grind =] lemma releaseCompletionTimes_nil (p r : J → R) :
    releaseCompletionTimes p r [] = [] := rfl

@[simp, grind =] lemma releaseCompletionTimes_cons (p r : J → R) (j : J) (js : List J) :
    releaseCompletionTimes p r (j :: js) =
      (max 0 (r j) + p j) :: releaseCompletionTimesAux p r (max 0 (r j) + p j) js := rfl

/-- Length of `releaseStartTimesAux` equals the length of the job list. -/
@[simp] theorem length_releaseStartTimesAux (p r : J → R) (t : R) (π : List J) :
    (releaseStartTimesAux p r t π).length = π.length := by
  induction π generalizing t with
  | nil => rfl
  | cons j js ih => simp [ih]

/-- Length of `releaseCompletionTimesAux` equals the length of the job list. -/
@[simp] theorem length_releaseCompletionTimesAux (p r : J → R) (t : R) (π : List J) :
    (releaseCompletionTimesAux p r t π).length = π.length := by
  induction π generalizing t with
  | nil => rfl
  | cons j js ih => simp [ih]

/-- Makespan of a job list `π` starting from availability time `t` with release dates `r`. -/
@[expose] def releaseMakespanAux (p r : J → R) (t : R) : List J → R
  | [] => t
  | j :: js => releaseMakespanAux p r (max t (r j) + p j) js

/-- Makespan of a job list `π` starting from time `0` with release dates `r`. -/
@[expose] def releaseMakespan (p r : J → R) (π : List J) : R :=
  releaseMakespanAux p r 0 π

lemma releaseMakespan_def (p r : J → R) (π : List J) :
    releaseMakespan p r π = releaseMakespanAux p r 0 π := rfl

@[simp, grind =] lemma releaseMakespanAux_nil (p r : J → R) (t : R) :
    releaseMakespanAux p r t [] = t := rfl

@[simp, grind =] lemma releaseMakespanAux_cons (p r : J → R) (t : R) (j : J) (js : List J) :
    releaseMakespanAux p r t (j :: js) = releaseMakespanAux p r (max t (r j) + p j) js := rfl

@[simp, grind =] lemma releaseMakespan_nil (p r : J → R) :
    releaseMakespan p r [] = 0 := rfl

@[simp, grind =] lemma releaseMakespan_cons (p r : J → R) (j : J) (js : List J) :
    releaseMakespan p r (j :: js) = releaseMakespanAux p r (max 0 (r j) + p j) js := rfl

/-- Concatenation law for `releaseMakespanAux`. -/
theorem releaseMakespanAux_append (p r : J → R) (t : R) (π₁ π₂ : List J) :
    releaseMakespanAux p r t (π₁ ++ π₂) =
      releaseMakespanAux p r (releaseMakespanAux p r t π₁) π₂ := by
  induction π₁ generalizing t with
  | nil => rfl
  | cons j js ih => exact ih (max t (r j) + p j)

/-- Concatenation law for `releaseCompletionTimesAux`. -/
theorem releaseCompletionTimesAux_append (p r : J → R) (t : R) (π₁ π₂ : List J) :
    releaseCompletionTimesAux p r t (π₁ ++ π₂) =
      releaseCompletionTimesAux p r t π₁ ++
        releaseCompletionTimesAux p r (releaseMakespanAux p r t π₁) π₂ := by
  induction π₁ generalizing t with
  | nil => rfl
  | cons j js ih => simp [ih]

/-- Total completion time `∑ C_j` starting from availability time `t` with release dates `r`. -/
@[expose] def releaseTotalCompletionTimeAux (p r : J → R) (t : R) : List J → R
  | [] => 0
  | j :: js =>
      (max t (r j) + p j) + releaseTotalCompletionTimeAux p r (max t (r j) + p j) js

/-- Total completion time `∑ C_j` starting from time `0` with release dates `r`. -/
@[expose] def releaseTotalCompletionTime (p r : J → R) (π : List J) : R :=
  releaseTotalCompletionTimeAux p r 0 π

lemma releaseTotalCompletionTime_def (p r : J → R) (π : List J) :
    releaseTotalCompletionTime p r π = releaseTotalCompletionTimeAux p r 0 π := rfl

@[simp, grind =] lemma releaseTotalCompletionTimeAux_nil (p r : J → R) (t : R) :
    releaseTotalCompletionTimeAux p r t [] = 0 := rfl

@[simp, grind =] lemma releaseTotalCompletionTimeAux_cons (p r : J → R) (t : R) (j : J)
    (js : List J) :
    releaseTotalCompletionTimeAux p r t (j :: js) =
      (max t (r j) + p j) + releaseTotalCompletionTimeAux p r (max t (r j) + p j) js := rfl

@[simp, grind =] lemma releaseTotalCompletionTime_nil (p r : J → R) :
    releaseTotalCompletionTime p r [] = 0 := rfl

@[simp, grind =] lemma releaseTotalCompletionTime_cons (p r : J → R) (j : J) (js : List J) :
    releaseTotalCompletionTime p r (j :: js) =
      (max 0 (r j) + p j) + releaseTotalCompletionTimeAux p r (max 0 (r j) + p j) js := rfl

/-- Concatenation law for `releaseTotalCompletionTimeAux`. -/
theorem releaseTotalCompletionTimeAux_append (p r : J → R) (t : R) (π₁ π₂ : List J) :
    releaseTotalCompletionTimeAux p r t (π₁ ++ π₂) =
      releaseTotalCompletionTimeAux p r t π₁ +
        releaseTotalCompletionTimeAux p r (releaseMakespanAux p r t π₁) π₂ := by
  induction π₁ generalizing t with
  | nil => simp
  | cons j js ih => simp [ih, add_assoc]

/-- `releaseTotalCompletionTimeAux` equals the sum of `releaseCompletionTimesAux`. -/
theorem releaseTotalCompletionTimeAux_eq_sum (p r : J → R) (t : R) (π : List J) :
    releaseTotalCompletionTimeAux p r t π = (releaseCompletionTimesAux p r t π).sum := by
  induction π generalizing t with
  | nil => rfl
  | cons j js ih => simp [ih]

/-- `releaseTotalCompletionTime` equals the sum of `releaseCompletionTimes`. -/
theorem releaseTotalCompletionTime_eq_sum (p r : J → R) (π : List J) :
    releaseTotalCompletionTime p r π = (releaseCompletionTimes p r π).sum :=
  releaseTotalCompletionTimeAux_eq_sum p r 0 π

end Recurrences

section WeightedCompletion

variable {J R : Type*} [Semiring R] [LinearOrder R]

/-- Total weighted completion time `∑ w_j C_j` starting from availability time `t`. -/
@[expose] def releaseTotalWeightedCompletionTimeAux (p r w : J → R) (t : R) : List J → R
  | [] => 0
  | j :: js =>
      w j * (max t (r j) + p j) +
        releaseTotalWeightedCompletionTimeAux p r w (max t (r j) + p j) js

/-- Total weighted completion time `∑ w_j C_j` starting from time `0`. -/
@[expose] def releaseTotalWeightedCompletionTime (p r w : J → R) (π : List J) : R :=
  releaseTotalWeightedCompletionTimeAux p r w 0 π

lemma releaseTotalWeightedCompletionTime_def (p r w : J → R) (π : List J) :
    releaseTotalWeightedCompletionTime p r w π =
      releaseTotalWeightedCompletionTimeAux p r w 0 π := rfl

@[simp, grind =] lemma releaseTotalWeightedCompletionTimeAux_nil (p r w : J → R) (t : R) :
    releaseTotalWeightedCompletionTimeAux p r w t [] = 0 := rfl

@[simp, grind =] lemma releaseTotalWeightedCompletionTimeAux_cons (p r w : J → R) (t : R)
    (j : J) (js : List J) :
    releaseTotalWeightedCompletionTimeAux p r w t (j :: js) =
      w j * (max t (r j) + p j) +
        releaseTotalWeightedCompletionTimeAux p r w (max t (r j) + p j) js := rfl

@[simp, grind =] lemma releaseTotalWeightedCompletionTime_nil (p r w : J → R) :
    releaseTotalWeightedCompletionTime p r w [] = 0 := rfl

@[simp, grind =] lemma releaseTotalWeightedCompletionTime_cons (p r w : J → R)
    (j : J) (js : List J) :
    releaseTotalWeightedCompletionTime p r w (j :: js) =
      w j * (max 0 (r j) + p j) +
        releaseTotalWeightedCompletionTimeAux p r w (max 0 (r j) + p j) js := rfl

/-- Concatenation law for `releaseTotalWeightedCompletionTimeAux`. -/
theorem releaseTotalWeightedCompletionTimeAux_append (p r w : J → R) (t : R) (π₁ π₂ : List J) :
    releaseTotalWeightedCompletionTimeAux p r w t (π₁ ++ π₂) =
      releaseTotalWeightedCompletionTimeAux p r w t π₁ +
        releaseTotalWeightedCompletionTimeAux p r w (releaseMakespanAux p r t π₁) π₂ := by
  induction π₁ generalizing t with
  | nil => simp
  | cons j js ih => simp [ih, add_assoc]

end WeightedCompletion

/-! ### Tardiness and weighted tardiness with release dates -/

section Tardiness

variable {J R : Type*} [AddCommGroup R] [LinearOrder R]

/-- Total tardiness `∑ max 0 (C_j - d_j)` starting from availability time `t`. -/
@[expose] def releaseTotalTardinessAux (p r d : J → R) (t : R) : List J → R
  | [] => 0
  | j :: js =>
      tardiness (d j) (max t (r j) + p j) +
        releaseTotalTardinessAux p r d (max t (r j) + p j) js

/-- Total tardiness `∑ max 0 (C_j - d_j)` starting from time `0`. -/
@[expose] def releaseTotalTardiness (p r d : J → R) (π : List J) : R :=
  releaseTotalTardinessAux p r d 0 π

lemma releaseTotalTardiness_def (p r d : J → R) (π : List J) :
    releaseTotalTardiness p r d π = releaseTotalTardinessAux p r d 0 π := rfl

@[simp, grind =] lemma releaseTotalTardinessAux_nil (p r d : J → R) (t : R) :
    releaseTotalTardinessAux p r d t [] = 0 := rfl

@[simp, grind =] lemma releaseTotalTardinessAux_cons (p r d : J → R) (t : R) (j : J)
    (js : List J) :
    releaseTotalTardinessAux p r d t (j :: js) =
      tardiness (d j) (max t (r j) + p j) +
        releaseTotalTardinessAux p r d (max t (r j) + p j) js := rfl

@[simp, grind =] lemma releaseTotalTardiness_nil (p r d : J → R) :
    releaseTotalTardiness p r d [] = 0 := rfl

@[simp, grind =] lemma releaseTotalTardiness_cons (p r d : J → R) (j : J) (js : List J) :
    releaseTotalTardiness p r d (j :: js) =
      tardiness (d j) (max 0 (r j) + p j) +
        releaseTotalTardinessAux p r d (max 0 (r j) + p j) js := rfl

/-- Concatenation law for `releaseTotalTardinessAux`. -/
theorem releaseTotalTardinessAux_append (p r d : J → R) (t : R) (π₁ π₂ : List J) :
    releaseTotalTardinessAux p r d t (π₁ ++ π₂) =
      releaseTotalTardinessAux p r d t π₁ +
        releaseTotalTardinessAux p r d (releaseMakespanAux p r t π₁) π₂ := by
  induction π₁ generalizing t with
  | nil => simp
  | cons j js ih => simp [ih, add_assoc]

end Tardiness

section WeightedTardiness

variable {J R : Type*} [Ring R] [LinearOrder R]

/-- Total weighted tardiness `∑ w_j max 0 (C_j - d_j)` starting from availability time `t`. -/
@[expose] def releaseTotalWeightedTardinessAux (p r d w : J → R) (t : R) : List J → R
  | [] => 0
  | j :: js =>
      w j * tardiness (d j) (max t (r j) + p j) +
        releaseTotalWeightedTardinessAux p r d w (max t (r j) + p j) js

/-- Total weighted tardiness `∑ w_j max 0 (C_j - d_j)` starting from time `0`. -/
@[expose] def releaseTotalWeightedTardiness (p r d w : J → R) (π : List J) : R :=
  releaseTotalWeightedTardinessAux p r d w 0 π

lemma releaseTotalWeightedTardiness_def (p r d w : J → R) (π : List J) :
    releaseTotalWeightedTardiness p r d w π = releaseTotalWeightedTardinessAux p r d w 0 π := rfl

@[simp, grind =] lemma releaseTotalWeightedTardinessAux_nil (p r d w : J → R) (t : R) :
    releaseTotalWeightedTardinessAux p r d w t [] = 0 := rfl

@[simp, grind =] lemma releaseTotalWeightedTardinessAux_cons (p r d w : J → R) (t : R)
    (j : J) (js : List J) :
    releaseTotalWeightedTardinessAux p r d w t (j :: js) =
      w j * tardiness (d j) (max t (r j) + p j) +
        releaseTotalWeightedTardinessAux p r d w (max t (r j) + p j) js := rfl

@[simp, grind =] lemma releaseTotalWeightedTardiness_nil (p r d w : J → R) :
    releaseTotalWeightedTardiness p r d w [] = 0 := rfl

@[simp, grind =] lemma releaseTotalWeightedTardiness_cons (p r d w : J → R)
    (j : J) (js : List J) :
    releaseTotalWeightedTardiness p r d w (j :: js) =
      w j * tardiness (d j) (max 0 (r j) + p j) +
        releaseTotalWeightedTardinessAux p r d w (max 0 (r j) + p j) js := rfl

/-- Concatenation law for `releaseTotalWeightedTardinessAux`. -/
theorem releaseTotalWeightedTardinessAux_append (p r d w : J → R) (t : R) (π₁ π₂ : List J) :
    releaseTotalWeightedTardinessAux p r d w t (π₁ ++ π₂) =
      releaseTotalWeightedTardinessAux p r d w t π₁ +
        releaseTotalWeightedTardinessAux p r d w (releaseMakespanAux p r t π₁) π₂ := by
  induction π₁ generalizing t with
  | nil => simp
  | cons j js ih => simp [ih, add_assoc]

end WeightedTardiness

/-! ### Initial-time monotonicity (Bellman dominance foundation) -/

section Monotonicity

variable {J R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- `releaseMakespanAux` is bounded below by the initial availability time `t` when processing
times are nonnegative. -/
theorem le_releaseMakespanAux (p r : J → R) {π : List J} (t : R) (hp : ∀ j ∈ π, 0 ≤ p j) :
    t ≤ releaseMakespanAux p r t π := by
  induction π generalizing t with
  | nil => exact le_rfl
  | cons j js ih =>
      simp only [releaseMakespanAux_cons]
      have h1 : t ≤ max t (r j) + p j :=
        le_trans (le_max_left t (r j)) (le_add_of_nonneg_right (hp j List.mem_cons_self))
      exact le_trans h1 (ih _ fun k hk ↦ hp k (List.mem_cons_of_mem j hk))

/-- `releaseMakespanAux` is monotone nondecreasing in the initial availability time `t`. -/
theorem releaseMakespanAux_mono_start (p r : J → R) (π : List J) {t₁ t₂ : R} (ht : t₁ ≤ t₂) :
    releaseMakespanAux p r t₁ π ≤ releaseMakespanAux p r t₂ π := by
  induction π generalizing t₁ t₂ with
  | nil => exact ht
  | cons j js ih =>
      simp only [releaseMakespanAux_cons]
      exact ih (add_le_add_left (max_le_max_right (r j) ht) (p j))

/-- Every completion time in `releaseCompletionTimesAux` is monotone in `t`. -/
theorem releaseCompletionTimesAux_forall₂_le (p r : J → R) (π : List J) {t₁ t₂ : R}
    (ht : t₁ ≤ t₂) :
    List.Forall₂ (· ≤ ·)
      (releaseCompletionTimesAux p r t₁ π)
      (releaseCompletionTimesAux p r t₂ π) := by
  induction π generalizing t₁ t₂ with
  | nil => exact List.Forall₂.nil
  | cons j js ih =>
      simp only [releaseCompletionTimesAux_cons]
      have hstep : max t₁ (r j) + p j ≤ max t₂ (r j) + p j :=
        add_le_add_left (max_le_max_right (r j) ht) (p j)
      exact List.Forall₂.cons hstep (ih hstep)

/-- `releaseTotalCompletionTimeAux` is monotone nondecreasing in `t`. -/
theorem releaseTotalCompletionTimeAux_mono_start (p r : J → R) (π : List J) {t₁ t₂ : R}
    (ht : t₁ ≤ t₂) :
    releaseTotalCompletionTimeAux p r t₁ π ≤ releaseTotalCompletionTimeAux p r t₂ π := by
  induction π generalizing t₁ t₂ with
  | nil => exact le_rfl
  | cons j js ih =>
      simp only [releaseTotalCompletionTimeAux_cons]
      have hstep : max t₁ (r j) + p j ≤ max t₂ (r j) + p j :=
        add_le_add_left (max_le_max_right (r j) ht) (p j)
      exact add_le_add hstep (ih hstep)

end Monotonicity

section MonotonicityGroup

variable {J R : Type*}

/-- `releaseTotalWeightedCompletionTimeAux` is monotone in `t` when weights are nonnegative. -/
theorem releaseTotalWeightedCompletionTimeAux_mono_start [Semiring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [PosMulMono R] (p r w : J → R) {π : List J}
    (hw : ∀ j ∈ π, 0 ≤ w j) {t₁ t₂ : R} (ht : t₁ ≤ t₂) :
    releaseTotalWeightedCompletionTimeAux p r w t₁ π ≤
      releaseTotalWeightedCompletionTimeAux p r w t₂ π := by
  induction π generalizing t₁ t₂ with
  | nil => exact le_rfl
  | cons j js ih =>
      simp only [releaseTotalWeightedCompletionTimeAux_cons]
      have hstep : max t₁ (r j) + p j ≤ max t₂ (r j) + p j :=
        add_le_add_left (max_le_max_right (r j) ht) (p j)
      have hwj : 0 ≤ w j := hw j List.mem_cons_self
      exact add_le_add
        (mul_le_mul_of_nonneg_left hstep hwj)
        (ih (fun k hk ↦ hw k (List.mem_cons_of_mem j hk)) hstep)

/-- `releaseTotalTardinessAux` is monotone nondecreasing in `t`. -/
theorem releaseTotalTardinessAux_mono_start [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p r d : J → R) (π : List J) {t₁ t₂ : R} (ht : t₁ ≤ t₂) :
    releaseTotalTardinessAux p r d t₁ π ≤ releaseTotalTardinessAux p r d t₂ π := by
  induction π generalizing t₁ t₂ with
  | nil => exact le_rfl
  | cons j js ih =>
      simp only [releaseTotalTardinessAux_cons]
      have hstep : max t₁ (r j) + p j ≤ max t₂ (r j) + p j :=
        add_le_add_left (max_le_max_right (r j) ht) (p j)
      exact add_le_add (tardiness_mono (d j) hstep) (ih hstep)

/-- `releaseTotalWeightedTardinessAux` is monotone in `t` when weights are nonnegative. -/
theorem releaseTotalWeightedTardinessAux_mono_start [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [PosMulMono R] (p r d w : J → R) {π : List J}
    (hw : ∀ j ∈ π, 0 ≤ w j) {t₁ t₂ : R} (ht : t₁ ≤ t₂) :
    releaseTotalWeightedTardinessAux p r d w t₁ π ≤
      releaseTotalWeightedTardinessAux p r d w t₂ π := by
  induction π generalizing t₁ t₂ with
  | nil => exact le_rfl
  | cons j js ih =>
      simp only [releaseTotalWeightedTardinessAux_cons]
      have hstep : max t₁ (r j) + p j ≤ max t₂ (r j) + p j :=
        add_le_add_left (max_le_max_right (r j) ht) (p j)
      have hwj : 0 ≤ w j := hw j List.mem_cons_self
      exact add_le_add
        (mul_le_mul_of_nonneg_left (tardiness_mono (d j) hstep) hwj)
        (ih (fun k hk ↦ hw k (List.mem_cons_of_mem j hk)) hstep)

end MonotonicityGroup

/-! ### Chain precedences and equal-processing-time release-date sorting optimality -/

section ChainSorting

variable {J R : Type*}

/-- A job sequence `π` respects a chain `c` if `c` occurs as a subsequence of `π`. -/
@[expose] def IsChainOrdered (c π : List J) : Prop :=
  c.Sublist π

lemma isChainOrdered_def (c π : List J) : IsChainOrdered c π = c.Sublist π := rfl

@[simp, grind =] lemma isChainOrdered_iff (c π : List J) : IsChainOrdered c π ↔ c.Sublist π :=
  Iff.rfl

/-- Release dates `r` are nondecreasing along a chain `c`. -/
@[expose] def IsChainMonotone [Preorder R] (r : J → R) (c : List J) : Prop :=
  c.Pairwise (fun a b ↦ r a ≤ r b)

lemma isChainMonotone_def [Preorder R] (r : J → R) (c : List J) :
    IsChainMonotone r c = c.Pairwise (fun a b ↦ r a ≤ r b) := rfl

@[simp, grind =] lemma isChainMonotone_iff [Preorder R] (r : J → R) (c : List J) :
    IsChainMonotone r c ↔ c.Pairwise (fun a b ↦ r a ≤ r b) := Iff.rfl

section StableSort

variable [LinearOrder R]

/-- Stable insertion of job `x` into a release-date-sorted list `ys`, placing `x` before any
element `y` with `r x ≤ r y` so relative order on equal release dates is preserved. -/
@[expose] def stableReleaseInsert (r : J → R) (x : J) : List J → List J
  | [] => [x]
  | y :: ys => if r x ≤ r y then x :: y :: ys else y :: stableReleaseInsert r x ys

/-- Stable insertion sort of `jobs` in nondecreasing order of release dates `r`. -/
@[expose] def stableReleaseSort (r : J → R) : List J → List J
  | [] => []
  | x :: xs => stableReleaseInsert r x (stableReleaseSort r xs)

@[simp] lemma stableReleaseInsert_nil (r : J → R) (x : J) :
    stableReleaseInsert r x [] = [x] := rfl

@[simp] lemma stableReleaseSort_nil (r : J → R) :
    stableReleaseSort r [] = [] := rfl

@[simp] lemma stableReleaseSort_cons (r : J → R) (x : J) (xs : List J) :
    stableReleaseSort r (x :: xs) = stableReleaseInsert r x (stableReleaseSort r xs) := rfl

/-- `stableReleaseInsert r x ys` is a permutation of `x :: ys`. -/
theorem stableReleaseInsert_perm (r : J → R) (x : J) (ys : List J) :
    (stableReleaseInsert r x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
      simp only [stableReleaseInsert]
      split_ifs
      · exact List.Perm.refl _
      · exact (ih.cons y).trans (List.Perm.swap x y ys)

/-- `stableReleaseSort r jobs` is a permutation of `jobs`. -/
theorem stableReleaseSort_perm (r : J → R) (jobs : List J) :
    (stableReleaseSort r jobs).Perm jobs := by
  induction jobs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (stableReleaseInsert_perm r x _).trans (ih.cons x)

/-- `ys` is a sublist of `stableReleaseInsert r x ys`. -/
theorem sublist_stableReleaseInsert (r : J → R) (x : J) (ys : List J) :
    ys.Sublist (stableReleaseInsert r x ys) := by
  induction ys with
  | nil =>
      simp only [stableReleaseInsert_nil]
      exact List.Sublist.cons x List.Sublist.slnil
  | cons y ys ih =>
      simp only [stableReleaseInsert]
      split_ifs
      · exact List.Sublist.cons x (List.Sublist.refl _)
      · exact List.Sublist.cons_cons y ih

/-- If `x :: c` is release-date-monotone (`r x ≤ r z` for all `z ∈ c`) and `c.Sublist ys`, then
`(x :: c).Sublist (stableReleaseInsert r x ys)`. -/
theorem cons_sublist_stableReleaseInsert (r : J → R) {x : J} {c ys : List J}
    (hx : ∀ z ∈ c, r x ≤ r z) (hc : c.Sublist ys) :
    (x :: c).Sublist (stableReleaseInsert r x ys) := by
  induction hc with
  | slnil =>
      simp only [stableReleaseInsert_nil]
      exact List.Sublist.cons_cons x List.Sublist.slnil
  | cons y hsub ih =>
      simp only [stableReleaseInsert]
      split_ifs
      · exact List.Sublist.cons_cons x (List.Sublist.cons y hsub)
      · exact List.Sublist.cons y (ih hx)
  | cons_cons a hsub ih =>
      simp only [stableReleaseInsert]
      have hxa : r x ≤ r a := hx a List.mem_cons_self
      split_ifs
      exact List.Sublist.cons_cons x (List.Sublist.cons_cons a hsub)

/-- Stability: if `c.Sublist jobs` and release dates are nondecreasing along `c`, then `c` remains
a sublist of `stableReleaseSort r jobs`. -/
theorem isChainOrdered_stableReleaseSort_of_isChainMonotone (r : J → R) {c jobs : List J}
    (hsub : c.Sublist jobs) (hmono : IsChainMonotone r c) :
    IsChainOrdered c (stableReleaseSort r jobs) := by
  rw [isChainOrdered_iff]
  induction hsub with
  | slnil => exact List.Sublist.slnil
  | cons x h ih =>
      simp only [stableReleaseSort_cons]
      exact (ih hmono).trans (sublist_stableReleaseInsert r x _)
  | cons_cons x h ih =>
      simp only [stableReleaseSort_cons]
      rw [isChainMonotone_iff, List.pairwise_cons] at hmono
      exact cons_sublist_stableReleaseInsert r hmono.1 (ih hmono.2)

private theorem mem_stableReleaseInsert_iff (r : J → R) (x z : J) (ys : List J) :
    z ∈ stableReleaseInsert r x ys ↔ z = x ∨ z ∈ ys := by
  rw [(stableReleaseInsert_perm r x ys).mem_iff, List.mem_cons]

/-- `stableReleaseInsert` preserves pairwise release-date monotonicity. -/
theorem pairwise_stableReleaseInsert (r : J → R) (x : J) {ys : List J}
    (hys : ys.Pairwise (fun a b ↦ r a ≤ r b)) :
    (stableReleaseInsert r x ys).Pairwise (fun a b ↦ r a ≤ r b) := by
  induction ys with
  | nil => exact List.pairwise_singleton _ x
  | cons y ys ih =>
      simp only [stableReleaseInsert]
      split_ifs with hxy
      · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hys⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxy
        · exact le_trans hxy ((List.pairwise_cons.mp hys).1 z hz')
      · have hyx : r y ≤ r x := le_of_not_ge hxy
        refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih (List.pairwise_cons.mp hys).2⟩
        rcases (mem_stableReleaseInsert_iff r x z ys).mp hz with rfl | hz'
        · exact hyx
        · exact (List.pairwise_cons.mp hys).1 z hz'

/-- `stableReleaseSort r jobs` is pairwise ordered by nondecreasing release dates. -/
theorem stableReleaseSort_pairwise (r : J → R) (jobs : List J) :
    (stableReleaseSort r jobs).Pairwise (fun a b ↦ r a ≤ r b) := by
  induction jobs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact pairwise_stableReleaseInsert r x ih

end StableSort

section EqualProcessingOptimality

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

omit [AddCommMonoid R] [IsOrderedAddMonoid R] in
private theorem release_le_getElem_of_pairwise {r : J → R} {π : List J}
    (hsort : π.Pairwise (fun a b ↦ r a ≤ r b)) {m i : ℕ} (hmi : m ≤ i) (hi : i < π.length) :
    r (π[m]) ≤ r (π[i]) := by
  rcases Nat.eq_or_lt_of_le hmi with rfl | hlt
  · exact le_rfl
  · exact List.Pairwise.rel_get_of_lt hsort hlt

omit [AddCommMonoid R] [IsOrderedAddMonoid R] in
private theorem exists_release_ge_of_sorted_perm {r : J → R} {π₁ π₂ : List J}
    (hperm : π₁.Perm π₂) (hsort : π₁.Pairwise (fun a b ↦ r a ≤ r b))
    {m : ℕ} (hm : m < π₁.length) :
    ∃ k ≤ m, ∃ hk : k < π₂.length, r (π₁[m]) ≤ r (π₂[k]) := by
  classical
  by_contra hnone
  push Not at hnone
  let P : J → Bool := fun z ↦ decide (r z < r (π₁[m]))
  have hP_take : ∀ z ∈ π₂.take (m + 1), P z = true := by
    intro z hz
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.length_take] at hk_lt
    have hk_le : k ≤ m := by omega
    have hk_len : k < π₂.length := by omega
    simpa [P] using hnone k hk_le hk_len
  have htake_filter : (π₂.take (m + 1)).filter P = π₂.take (m + 1) :=
    List.filter_eq_self.mpr hP_take
  have hsub_take : (π₂.take (m + 1)).Sublist π₂ := List.take_sublist (m + 1) π₂
  have hlen1 : m + 1 ≤ (π₂.filter P).length := by
    have hlen_take : (π₂.take (m + 1)).length = m + 1 := by
      rw [List.length_take, ← hperm.length_eq]
      omega
    calc
      m + 1 = (π₂.take (m + 1)).length := hlen_take.symm
      _ = ((π₂.take (m + 1)).filter P).length := by rw [htake_filter]
      _ ≤ (π₂.filter P).length := (hsub_take.filter P).length_le
  have hdrop_filter : (π₁.drop m).filter P = [] := by
    rw [List.filter_eq_nil_iff]
    intro z hz
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.length_drop] at hi_lt
    have hmi : m ≤ m + i := by omega
    have hi_len : m + i < π₁.length := by omega
    have hle : r (π₁[m]) ≤ r (π₁[m + i]) := release_le_getElem_of_pairwise hsort hmi hi_len
    simp [P, not_lt.mpr hle]
  have hlen2 : (π₁.filter P).length ≤ m := by
    have hsplit : π₁ = π₁.take m ++ π₁.drop m := (List.take_append_drop m π₁).symm
    calc
      (π₁.filter P).length = ((π₁.take m ++ π₁.drop m).filter P).length := by
        conv_lhs => rw [hsplit]
      _ = ((π₁.take m).filter P).length + ((π₁.drop m).filter P).length := by
        rw [List.filter_append, List.length_append]
      _ = ((π₁.take m).filter P).length := by rw [hdrop_filter, List.length_nil, add_zero]
      _ ≤ (π₁.take m).length := List.length_filter_le P (π₁.take m)
      _ ≤ m := List.length_take_le m π₁
  have hperm_filter : (π₁.filter P).length = (π₂.filter P).length :=
    (hperm.filter P).length_eq
  omega

private theorem releaseCompletionTimesAux_head_le_getElem (p r : J → R) (t : R) (π : List J)
    (hp : ∀ j ∈ π, 0 ≤ p j) (i : ℕ) (hi : i < (releaseCompletionTimesAux p r t π).length) :
    ∀ h0 : 0 < (releaseCompletionTimesAux p r t π).length,
      (releaseCompletionTimesAux p r t π)[0] ≤ (releaseCompletionTimesAux p r t π)[i] := by
  induction π generalizing t i with
  | nil => simp at hi
  | cons j js ih =>
      intro _
      cases i with
      | zero => exact le_rfl
      | succ k =>
          simp only [releaseCompletionTimesAux_cons, List.getElem_cons_succ, List.getElem_cons_zero]
          have hk : k < (releaseCompletionTimesAux p r (max t (r j) + p j) js).length := by
            simpa using hi
          have h0' : 0 < (releaseCompletionTimesAux p r (max t (r j) + p j) js).length := by omega
          cases js with
          | nil => simp at hk
          | cons j₂ js₂ =>
              have hstep : max t (r j) + p j ≤
                  (releaseCompletionTimesAux p r (max t (r j) + p j) (j₂ :: js₂))[0] := by
                simp only [releaseCompletionTimesAux_cons, List.getElem_cons_zero]
                exact le_trans (le_max_left _ _)
                  (le_add_of_nonneg_right (hp j₂ (List.mem_cons_of_mem j List.mem_cons_self)))
              exact le_trans hstep
                (ih (max t (r j) + p j) (fun z hz ↦ hp z (List.mem_cons_of_mem j hz)) k hk h0')

/-- In any schedule with nonnegative processing times, completion times along the list are
monotone nondecreasing. -/
theorem releaseCompletionTimesAux_pairwise_le (p r : J → R) (t : R) (π : List J)
    (hp : ∀ j ∈ π, 0 ≤ p j) :
    (releaseCompletionTimesAux p r t π).Pairwise (· ≤ ·) := by
  induction π generalizing t with
  | nil => exact List.Pairwise.nil
  | cons j js ih =>
      simp only [releaseCompletionTimesAux_cons, List.pairwise_cons]
      refine ⟨fun c hc ↦ ?_, ih _ fun z hz ↦ hp z (List.mem_cons_of_mem j hz)⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      cases js with
      | nil => simp at hi
      | cons j₂ js₂ =>
          have h0 : 0 < (releaseCompletionTimesAux p r (max t (r j) + p j) (j₂ :: js₂)).length := by
            simp
          have hstep : max t (r j) + p j ≤
              (releaseCompletionTimesAux p r (max t (r j) + p j) (j₂ :: js₂))[0] := by
            simp only [releaseCompletionTimesAux_cons, List.getElem_cons_zero]
            exact le_trans (le_max_left _ _)
              (le_add_of_nonneg_right (hp j₂ (List.mem_cons_of_mem j List.mem_cons_self)))
          exact le_trans hstep
            (releaseCompletionTimesAux_head_le_getElem p r (max t (r j) + p j) (j₂ :: js₂)
              (fun z hz ↦ hp z (List.mem_cons_of_mem j hz)) i hi h0)

omit [IsOrderedAddMonoid R] in
private theorem getElem_releaseCompletionTimes_eq (p r : J → R) (t : R) (π : List J)
    (k : ℕ) (hk : k < π.length) :
    (releaseCompletionTimesAux p r t π)[k]'(by simp [hk]) =
      max (if _ : k = 0 then t
           else (releaseCompletionTimesAux p r t π)[k - 1]'(by simp; omega))
          (r (π[k])) + p (π[k]) := by
  induction π generalizing t k with
  | nil => simp at hk
  | cons j js ih =>
      cases k with
      | zero => simp
      | succ k' =>
          simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Nat.add_sub_cancel]
          cases k' with
          | zero =>
              have hk0 : 0 < js.length := by simpa using hk
              simpa using ih (max t (r j) + p j) 0 hk0
          | succ k'' =>
              have hk'' : k'' + 1 < js.length := by simpa using hk
              simpa using ih (max t (r j) + p j) (k'' + 1) hk''

/-- Pointwise completion-time dominance: for equal processing times `constP ≥ 0`, a permutation `π₁`
sorted in nondecreasing order of `r` completes every `m`-th job no later than the `m`-th job of
any permutation `π₂`. -/
theorem releaseCompletionTimes_forall₂_le_of_pairwise {r : J → R} {constP : R}
    (hp : 0 ≤ constP) {π₁ π₂ : List J}
    (hperm : π₁.Perm π₂) (hsort : π₁.Pairwise (fun a b ↦ r a ≤ r b)) :
    List.Forall₂ (· ≤ ·)
      (releaseCompletionTimes (fun _ ↦ constP) r π₁)
      (releaseCompletionTimes (fun _ ↦ constP) r π₂) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [releaseCompletionTimes_def, hperm.length_eq], fun m hm₁ hm₂ ↦ ?_⟩
  simp only [List.get_eq_getElem]
  induction m with
  | zero =>
      have hm₁0 : 0 < π₁.length := by
        simpa [releaseCompletionTimes_def] using hm₁
      have hm₂0 : 0 < π₂.length := by
        simpa [releaseCompletionTimes_def] using hm₂
      obtain ⟨k, hk_le, hk_len, hrk⟩ := exists_release_ge_of_sorted_perm hperm hsort hm₁0
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [releaseCompletionTimes_def]
      rw [getElem_releaseCompletionTimes_eq _ r 0 π₁ 0 hm₁0,
        getElem_releaseCompletionTimes_eq _ r 0 π₂ 0 hm₂0]
      simp only [↓reduceDIte]
      exact add_le_add_left (max_le_max_left 0 hrk) constP
  | succ m' ih =>
      have hm₁s : m' + 1 < π₁.length := by
        simpa [releaseCompletionTimes_def] using hm₁
      have hm₂s : m' + 1 < π₂.length := by
        simpa [releaseCompletionTimes_def] using hm₂
      have hm'_len₁ : m' < π₁.length := by omega
      have hm'_len₂ : m' < π₂.length := by omega
      have hprev : (releaseCompletionTimesAux (fun _ ↦ constP) r 0 π₁)[m']'(by simp [hm'_len₁]) ≤
          (releaseCompletionTimesAux (fun _ ↦ constP) r 0 π₂)[m']'(by simp [hm'_len₂]) := by
        simpa [releaseCompletionTimes_def] using
          ih (by simp [releaseCompletionTimes_def, hm'_len₁])
             (by simp [releaseCompletionTimes_def, hm'_len₂])
      obtain ⟨k, hk_le, hk_len, hrk⟩ := exists_release_ge_of_sorted_perm hperm hsort hm₁s
      have hpair₂ := releaseCompletionTimesAux_pairwise_le (fun _ ↦ constP) r 0 π₂
        (fun _ _ ↦ hp)
      have hck_le_cm :
          (releaseCompletionTimesAux (fun _ ↦ constP) r 0 π₂)[k]'(by simp [hk_len]) ≤
          (releaseCompletionTimesAux (fun _ ↦ constP) r 0 π₂)[m' + 1]'(by simp [hm₂s]) := by
        rcases Nat.eq_or_lt_of_le hk_le with rfl | hlt
        · exact le_rfl
        · exact List.Pairwise.rel_get_of_lt hpair₂ hlt
      have hr_le_cm₂ :
          r (π₁[m' + 1]) + constP ≤
            (releaseCompletionTimesAux (fun _ ↦ constP) r 0 π₂)[m' + 1]'(by simp [hm₂s]) := by
        rw [getElem_releaseCompletionTimes_eq (fun _ ↦ constP) r 0 π₂ k hk_len] at hck_le_cm
        have hstep : r (π₁[m' + 1]) + constP ≤
            max (if _ : k = 0 then 0
                 else (releaseCompletionTimesAux (fun _ ↦ constP) r 0 π₂)[k - 1]'(by simp; omega))
                (r (π₂[k])) + constP :=
          add_le_add_left (le_trans hrk (le_max_right _ _)) constP
        exact le_trans hstep hck_le_cm
      simp only [releaseCompletionTimes_def]
      rw [getElem_releaseCompletionTimes_eq (fun _ ↦ constP) r 0 π₁ (m' + 1) hm₁s,
        getElem_releaseCompletionTimes_eq (fun _ ↦ constP) r 0 π₂ (m' + 1) hm₂s]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rw [getElem_releaseCompletionTimes_eq (fun _ ↦ constP) r 0 π₂ (m' + 1) hm₂s] at hr_le_cm₂
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel] at hr_le_cm₂
      have hprev_le_cm₂ :
          (releaseCompletionTimesAux (fun _ ↦ constP) r 0 π₁)[m']'(by simp [hm'_len₁]) + constP ≤
            max ((releaseCompletionTimesAux (fun _ ↦ constP) r 0 π₂)[m']'(by simp [hm'_len₂]))
                (r (π₂[m' + 1])) + constP :=
        add_le_add_left (le_trans hprev (le_max_left _ _)) constP
      rw [← max_add_add_right]
      exact max_le hprev_le_cm₂ hr_le_cm₂

/-- Total completion time dominance for equal processing times and sorted release dates. -/
theorem releaseTotalCompletionTime_le_of_pairwise {r : J → R} {constP : R}
    (hp : 0 ≤ constP) {π₁ π₂ : List J}
    (hperm : π₁.Perm π₂) (hsort : π₁.Pairwise (fun a b ↦ r a ≤ r b)) :
    releaseTotalCompletionTime (fun _ ↦ constP) r π₁ ≤
      releaseTotalCompletionTime (fun _ ↦ constP) r π₂ := by
  rw [releaseTotalCompletionTime_eq_sum, releaseTotalCompletionTime_eq_sum]
  exact (releaseCompletionTimes_forall₂_le_of_pairwise hp hperm hsort).sum_le_sum

/-- Optimality of `stableReleaseSort` for $1 \mid \text{chains}, p_j = p, r_j \mid \sum C_j$
when release dates are nondecreasing along every chain. -/
theorem stableReleaseSort_optimal_for_chains
    {ι : Type*} (chains : ι → List J) (r : J → R) {constP : R}
    (hp : 0 ≤ constP) (jobs : List J)
    (hsub : ∀ i, (chains i).Sublist jobs) (hmono : ∀ i, IsChainMonotone r (chains i)) :
    (stableReleaseSort r jobs).Perm jobs ∧
      (∀ i, IsChainOrdered (chains i) (stableReleaseSort r jobs)) ∧
      ∀ π : List J, π.Perm jobs → (∀ i, IsChainOrdered (chains i) π) →
        releaseTotalCompletionTime (fun _ ↦ constP) r (stableReleaseSort r jobs) ≤
          releaseTotalCompletionTime (fun _ ↦ constP) r π := by
  have hperm := stableReleaseSort_perm r jobs
  refine ⟨hperm, fun i ↦ isChainOrdered_stableReleaseSort_of_isChainMonotone r (hsub i) (hmono i),
    fun π hπ _ ↦ ?_⟩
  exact releaseTotalCompletionTime_le_of_pairwise hp (hperm.trans hπ.symm)
    (stableReleaseSort_pairwise r jobs)

end EqualProcessingOptimality

end ChainSorting

/-! ### Active-schedule completion-time grid -/

section CompletionGrid

variable {J R : Type*} [AddCommMonoid R] [DecidableEq R]

/-- The finite candidate completion-time set
$\Theta = \{r_i + l \cdot p \mid i \in \text{jobs},\, 1 \le l \le |\text{jobs}|\}$. -/
@[expose] def completionTimeGrid (r : J → R) (p : R) (jobs : Finset J) : Finset R :=
  (jobs ×ˢ Finset.Icc 1 jobs.card).image (fun q ↦ r q.1 + q.2 • p)

lemma completionTimeGrid_def (r : J → R) (p : R) (jobs : Finset J) :
    completionTimeGrid r p jobs =
      (jobs ×ˢ Finset.Icc 1 jobs.card).image (fun q ↦ r q.1 + q.2 • p) := rfl

lemma mem_completionTimeGrid_iff {r : J → R} {p : R} {jobs : Finset J} {t : R} :
    t ∈ completionTimeGrid r p jobs ↔
      ∃ i ∈ jobs, ∃ l ∈ Finset.Icc 1 jobs.card, r i + l • p = t := by
  simp only [completionTimeGrid, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Cardinality bound $|\Theta| \le |J|^2$. -/
theorem card_completionTimeGrid_le (r : J → R) (p : R) (jobs : Finset J) :
    (completionTimeGrid r p jobs).card ≤ jobs.card ^ 2 := by
  calc
    (completionTimeGrid r p jobs).card ≤ (jobs ×ˢ Finset.Icc 1 jobs.card).card :=
      Finset.card_image_le
    _ = jobs.card * (Finset.Icc 1 jobs.card).card := Finset.card_product _ _
    _ = jobs.card * jobs.card := by simp [Nat.card_Icc]
    _ = jobs.card ^ 2 := (sq jobs.card).symm

section Membership

variable [LinearOrder R]

private theorem mem_completionTimeGrid_aux {r : J → R} {p : R} {jobs : Finset J}
    {t : R} {l₀ : ℕ}
    (ht : (t = 0 ∧ l₀ = 0) ∨ ∃ i ∈ jobs, ∃ l : ℕ, 1 ≤ l ∧ l ≤ l₀ ∧ t = r i + l • p)
    {π : List J} (hπ_mem : ∀ j ∈ π, j ∈ jobs) (hr : ∀ j ∈ π, 0 ≤ r j)
    (hlen : l₀ + π.length ≤ jobs.card) :
    ∀ c ∈ releaseCompletionTimesAux (fun _ ↦ p) r t π, c ∈ completionTimeGrid r p jobs := by
  induction π generalizing t l₀ with
  | nil => intro c hc; simp at hc
  | cons j js ih =>
      intro c hc
      simp only [releaseCompletionTimesAux_cons, List.mem_cons] at hc
      have hj_mem : j ∈ jobs := hπ_mem j List.mem_cons_self
      have hrj : 0 ≤ r j := hr j List.mem_cons_self
      have hlen' : l₀ + 1 + js.length ≤ jobs.card := by
        simpa [Nat.add_assoc, Nat.add_comm 1] using hlen
      have hstep : ∃ i ∈ jobs, ∃ l : ℕ, 1 ≤ l ∧ l ≤ l₀ + 1 ∧
          max t (r j) + p = r i + l • p := by
        rcases le_total t (r j) with hle | hle
        · rw [max_eq_right hle]
          refine ⟨j, hj_mem, 1, le_rfl, by omega, ?_⟩
          rw [one_nsmul]
        · rw [max_eq_left hle]
          rcases ht with ⟨rfl, rfl⟩ | ⟨i, hi, l, hl1, hl_le, rfl⟩
          · refine ⟨j, hj_mem, 1, le_rfl, by omega, ?_⟩
            rw [le_antisymm hle hrj, one_nsmul]
          · refine ⟨i, hi, l + 1, by omega, by omega, ?_⟩
            rw [succ_nsmul, add_assoc]
      rcases hstep with ⟨i, hi, l, hl1, hl_le, heq⟩
      rcases hc with rfl | hc'
      · rw [mem_completionTimeGrid_iff]
        exact ⟨i, hi, l, Finset.mem_Icc.mpr ⟨hl1, by omega⟩, heq.symm⟩
      · exact ih (Or.inr ⟨i, hi, l, hl1, hl_le, heq⟩)
          (fun z hz ↦ hπ_mem z (List.mem_cons_of_mem j hz))
          (fun z hz ↦ hr z (List.mem_cons_of_mem j hz)) hlen' c hc'

/-- Every completion time in an active single-machine schedule with equal processing times `p` and
nonnegative release dates `r` lies in `completionTimeGrid r p jobs`. -/
theorem mem_completionTimeGrid_of_mem_releaseCompletionTimes {r : J → R} {p : R}
    {jobs : Finset J} {π : List J} (hπ_mem : ∀ j ∈ π, j ∈ jobs) (hr : ∀ j ∈ π, 0 ≤ r j)
    (hlen : π.length ≤ jobs.card) :
    ∀ c ∈ releaseCompletionTimes (fun _ ↦ p) r π, c ∈ completionTimeGrid r p jobs :=
  mem_completionTimeGrid_aux (Or.inl ⟨rfl, rfl⟩) hπ_mem hr (by simpa using hlen)

end Membership

end CompletionGrid

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- When release dates decrease along a chain `[0, 1]` on `Fin 2`, no chain-feasible permutation
can process jobs in nondecreasing order of release dates. -/
theorem exists_chain_decreasing_release_no_sorted_schedule :
    ∃ (r : Fin 2 → ℕ) (c : List (Fin 2)),
      c = [(0 : Fin 2), 1] ∧ ¬ IsChainMonotone r c ∧
      ∀ π : List (Fin 2), π.Perm [(0 : Fin 2), 1] → IsChainOrdered c π →
        ¬ π.Pairwise (fun a b ↦ r a ≤ r b) := by
  refine ⟨![10, 0], [(0 : Fin 2), 1], rfl, ?_, fun π hperm hord hsort ↦ ?_⟩
  · simp [IsChainMonotone]
  · rw [isChainOrdered_iff] at hord
    have heq : [(0 : Fin 2), 1] = π :=
      hord.eq_of_length (by simpa using hperm.length_eq.symm)
    subst heq
    simp at hsort

end Witnesses

end Scheduling
