module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Monoid.Defs

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Abel

/-!
# Single-Machine Non-Preemptive Permutation Scheduling

This module develops foundational theory for single-machine non-preemptive permutation scheduling
without idle time over arbitrary linearly ordered abelian monoids and groups: single-job
tardiness, start times, completion times, makespan (`C_{\max}`), total completion time
(`\sum C_j`), total tardiness (`\sum T_j`), the Earliest Due Date (EDD) ordering predicate and
sorting procedure, the precedence relation along a job sequence, Emmons's pairwise exchange
dominance inequality, and Pinedo's dominance theorem for total tardiness minimization.

## Main declarations

- **Single-job tardiness**: `Scheduling.tardiness`, together with `Scheduling.tardiness_def`,
  `Scheduling.tardiness_apply`, `Scheduling.tardiness_nonneg`,
  `Scheduling.tardiness_eq_zero_of_le`, `Scheduling.tardiness_eq_zero_iff`,
  `Scheduling.tardiness_eq_sub_of_le`, `Scheduling.tardiness_mono`,
  `Scheduling.tardiness_anti_dueDate`, `Scheduling.tardiness_zero_eq_of_nonneg`, and the two-job
  rearrangement inequality `Scheduling.tardiness_add_tardiness_le_swap`.
- **Sequence schedule objectives**: `Scheduling.startTimesAux`, `Scheduling.startTimes`,
  `Scheduling.completionTimesAux`, `Scheduling.completionTimes`, `Scheduling.makespanAux`,
  `Scheduling.makespan`, `Scheduling.totalCompletionTimeAux`, `Scheduling.totalCompletionTime`,
  `Scheduling.tardinessesAux`, `Scheduling.tardinesses`, `Scheduling.totalTardinessAux`, and
  `Scheduling.totalTardiness`, with `_def`/`_nil`/`_cons`/`_append` equations, permutation
  invariance `Scheduling.makespan_perm`, shortest-processing-time swap
  `Scheduling.totalCompletionTime_swap_le`, monotonicity in the initial start time
  `Scheduling.totalTardinessAux_mono_start`, and the zero-due-date specialization
  `Scheduling.totalTardiness_zero_eq_totalCompletionTime`.
- **Earliest Due Date (EDD) rule**: `Scheduling.IsEDD` and `Scheduling.eddSort`, with
  `Scheduling.eddSort_perm`, `Scheduling.length_eddSort`, `Scheduling.mem_eddSort`,
  `Scheduling.nodup_eddSort_iff`, `Scheduling.isEDD_eddSort`, and uniqueness under strictly
  increasing due dates `Scheduling.eddSort_eq_of_strict_pairwise`.
- **Precedence and total-tardiness dominance**: `Scheduling.Precedes`,
  `Scheduling.IsMinTotalTardiness`, `Scheduling.precedes_or_precedes`,
  `Scheduling.precedes_xor_of_nodup`, `Scheduling.exists_isMinTotalTardiness`, the pairwise
  exchange inequality `Scheduling.totalTardiness_exchange_le_of_le_of_le`, and the dominance
  theorems `Scheduling.exists_isMinTotalTardiness_precedes_of_le_of_le` and
  `Scheduling.exists_isMinTotalTardiness_precedes_not_precedes_of_nodup`.
- **Non-vacuity and non-tautology witnesses**: positive and negative witnesses on `Fin 2` and `ℤ`
  for `Scheduling.IsEDD`, `Scheduling.Precedes`, and `Scheduling.IsMinTotalTardiness`.
-/

@[expose] public section

namespace Scheduling

/-! ### Single-job tardiness -/

section Tardiness

variable {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- The tardiness `max 0 (C - d)` of a job with due date `d` and completion time `C`. -/
def tardiness (d C : R) : R := max 0 (C - d)

lemma tardiness_def (d C : R) : tardiness d C = max 0 (C - d) := rfl

@[simp, grind =] lemma tardiness_apply (d C : R) : tardiness d C = max 0 (C - d) := rfl

/-- Single-job tardiness is always nonnegative. -/
theorem tardiness_nonneg (d C : R) : 0 ≤ tardiness d C := le_max_left 0 (C - d)

section Ordered

variable [IsOrderedAddMonoid R]

/-- A job completing on or before its due date has zero tardiness. -/
theorem tardiness_eq_zero_of_le {d C : R} (h : C ≤ d) : tardiness d C = 0 := by
  rw [tardiness_apply, max_eq_left (sub_nonpos.mpr h)]

/-- Single-job tardiness vanishes if and only if completion occurs on or before the due date. -/
theorem tardiness_eq_zero_iff {d C : R} : tardiness d C = 0 ↔ C ≤ d := by
  rw [tardiness_apply, max_eq_left_iff, sub_nonpos]

/-- A job completing on or after its due date has tardiness equal to `C - d`. -/
theorem tardiness_eq_sub_of_le {d C : R} (h : d ≤ C) : tardiness d C = C - d := by
  rw [tardiness_apply, max_eq_right (sub_nonneg.mpr h)]

/-- Single-job tardiness is monotone in the completion time `C`. -/
theorem tardiness_mono (d : R) : Monotone (tardiness d) := fun _ _ h ↦ by
  rw [tardiness_apply, tardiness_apply]
  exact max_le_max_left 0 (sub_le_sub_right h d)

/-- Single-job tardiness is antitone in the due date `d`. -/
theorem tardiness_anti_dueDate (C : R) : Antitone (fun d ↦ tardiness d C) := fun _ _ h ↦ by
  dsimp only
  rw [tardiness_apply, tardiness_apply]
  exact max_le_max_left 0 (sub_le_sub_left h C)

/-- When the due date is `0` and the completion time `C` is nonnegative, tardiness equals `C`. -/
theorem tardiness_zero_eq_of_nonneg {C : R} (hC : 0 ≤ C) : tardiness 0 C = C := by
  rw [tardiness_eq_sub_of_le hC, sub_zero]

/-- Two-job tardiness rearrangement inequality: pairing the earlier due date `d₁ ≤ d₂` with the
earlier completion time `C₁ ≤ C₂` never increases the sum of tardinesses. -/
theorem tardiness_add_tardiness_le_swap {d₁ d₂ C₁ C₂ : R} (hd : d₁ ≤ d₂) (hC : C₁ ≤ C₂) :
    tardiness d₁ C₁ + tardiness d₂ C₂ ≤ tardiness d₂ C₁ + tardiness d₁ C₂ := by
  rw [tardiness_apply, tardiness_apply, tardiness_apply, tardiness_apply]
  have h1 := le_max_left (0 : R) (C₁ - d₂)
  have h2 := le_max_right (0 : R) (C₁ - d₂)
  have h3 := le_max_left (0 : R) (C₂ - d₁)
  have h4 := le_max_right (0 : R) (C₂ - d₁)
  rcases max_choice 0 (C₁ - d₁) with hA | hA <;>
    rcases max_choice 0 (C₂ - d₂) with hB | hB
  · rw [hA, hB]; exact add_le_add h1 h3
  · rw [hA, hB]; exact add_le_add h1 ((sub_le_sub_left hd C₂).trans h4)
  · rw [hA, hB, add_zero]
    exact le_add_of_nonneg_of_le h1 ((sub_le_sub_right hC d₁).trans h4)
  · rw [hA, hB]
    have heq : (C₁ - d₁) + (C₂ - d₂) = (C₁ - d₂) + (C₂ - d₁) := by abel
    rw [heq]; exact add_le_add h2 h4

end Ordered

end Tardiness

/-! ### Start times, completion times, makespan, and total completion time -/

section MonoidObjectives

variable {J R : Type*} [AddCommMonoid R]

/-- Start times of jobs in `π` processed consecutively without idle time starting at time `t`. -/
def startTimesAux (p : J → R) (t : R) : List J → List R
  | [] => []
  | j :: js => t :: startTimesAux p (t + p j) js

@[simp, grind =] lemma startTimesAux_nil (p : J → R) (t : R) : startTimesAux p t [] = [] := rfl

@[simp, grind =] lemma startTimesAux_cons (p : J → R) (t : R) (j : J) (js : List J) :
    startTimesAux p t (j :: js) = t :: startTimesAux p (t + p j) js := rfl

/-- Start times of jobs in `π` processed consecutively starting at time `0`. -/
def startTimes (p : J → R) (π : List J) : List R := startTimesAux p 0 π

lemma startTimes_def (p : J → R) (π : List J) : startTimes p π = startTimesAux p 0 π := rfl

@[simp, grind =] lemma startTimes_nil (p : J → R) : startTimes p [] = [] := rfl

@[simp, grind =] lemma startTimes_cons (p : J → R) (j : J) (js : List J) :
    startTimes p (j :: js) = 0 :: startTimesAux p (p j) js := by
  rw [startTimes_def, startTimesAux_cons, zero_add]

@[simp, grind =] theorem length_startTimesAux (p : J → R) (t : R) (π : List J) :
    (startTimesAux p t π).length = π.length := by
  induction π generalizing t <;> simp [*]

@[simp, grind =] theorem length_startTimes (p : J → R) (π : List J) :
    (startTimes p π).length = π.length := length_startTimesAux p 0 π

/-- Completion times of jobs in `π` processed consecutively without idle time starting at `t`. -/
def completionTimesAux (p : J → R) (t : R) : List J → List R
  | [] => []
  | j :: js => (t + p j) :: completionTimesAux p (t + p j) js

@[simp, grind =] lemma completionTimesAux_nil (p : J → R) (t : R) :
    completionTimesAux p t [] = [] := rfl

@[simp, grind =] lemma completionTimesAux_cons (p : J → R) (t : R) (j : J) (js : List J) :
    completionTimesAux p t (j :: js) = (t + p j) :: completionTimesAux p (t + p j) js := rfl

/-- Completion times of jobs in `π` processed consecutively starting at time `0`. -/
def completionTimes (p : J → R) (π : List J) : List R := completionTimesAux p 0 π

lemma completionTimes_def (p : J → R) (π : List J) :
    completionTimes p π = completionTimesAux p 0 π := rfl

@[simp, grind =] lemma completionTimes_nil (p : J → R) : completionTimes p [] = [] := rfl

@[simp, grind =] lemma completionTimes_cons (p : J → R) (j : J) (js : List J) :
    completionTimes p (j :: js) = p j :: completionTimesAux p (p j) js := by
  rw [completionTimes_def, completionTimesAux_cons, zero_add]

@[simp, grind =] theorem length_completionTimesAux (p : J → R) (t : R) (π : List J) :
    (completionTimesAux p t π).length = π.length := by
  induction π generalizing t <;> simp [*]

@[simp, grind =] theorem length_completionTimes (p : J → R) (π : List J) :
    (completionTimes p π).length = π.length := length_completionTimesAux p 0 π

/-- Completion time of the last job in `π` when processing starts at time `t` (or `t` if `π` is
empty). -/
def makespanAux (p : J → R) (t : R) : List J → R
  | [] => t
  | j :: js => makespanAux p (t + p j) js

@[simp, grind =] lemma makespanAux_nil (p : J → R) (t : R) : makespanAux p t [] = t := rfl

@[simp, grind =] lemma makespanAux_cons (p : J → R) (t : R) (j : J) (js : List J) :
    makespanAux p t (j :: js) = makespanAux p (t + p j) js := rfl

/-- Makespan `C_{\max}` of a job sequence `π` starting at time `0`. -/
def makespan (p : J → R) (π : List J) : R := makespanAux p 0 π

lemma makespan_def (p : J → R) (π : List J) : makespan p π = makespanAux p 0 π := rfl

@[simp, grind =] lemma makespan_nil (p : J → R) : makespan p [] = 0 := rfl

/-- `makespanAux p t π` equals `t` plus the sum of processing times in `π`. -/
theorem makespanAux_eq_add_sum (p : J → R) (t : R) (π : List J) :
    makespanAux p t π = t + (π.map p).sum := by
  induction π generalizing t <;> simp [add_assoc, *]

/-- The makespan of `π` equals the sum of the processing times of its jobs. -/
theorem makespan_eq_sum (p : J → R) (π : List J) : makespan p π = (π.map p).sum := by
  rw [makespan_def, makespanAux_eq_add_sum, zero_add]

@[simp, grind =] theorem makespan_cons (p : J → R) (j : J) (js : List J) :
    makespan p (j :: js) = p j + makespan p js := by
  rw [makespan_eq_sum, makespan_eq_sum, List.map_cons, List.sum_cons]

/-- Concatenation law for `Scheduling.makespanAux`. -/
theorem makespanAux_append (p : J → R) (t : R) (π₁ π₂ : List J) :
    makespanAux p t (π₁ ++ π₂) = makespanAux p (makespanAux p t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [*]

/-- Makespan is additive under list concatenation. -/
theorem makespan_append (p : J → R) (π₁ π₂ : List J) :
    makespan p (π₁ ++ π₂) = makespan p π₁ + makespan p π₂ := by
  rw [makespan_eq_sum, makespan_eq_sum, makespan_eq_sum, List.map_append, List.sum_append]

/-- Single-machine makespan is invariant under job permutations. -/
theorem makespan_perm (p : J → R) {π₁ π₂ : List J} (h : π₁.Perm π₂) :
    makespan p π₁ = makespan p π₂ := by
  rw [makespan_eq_sum, makespan_eq_sum]
  exact (h.map p).sum_eq

/-- Concatenation law for `Scheduling.startTimesAux`. -/
theorem startTimesAux_append (p : J → R) (t : R) (π₁ π₂ : List J) :
    startTimesAux p t (π₁ ++ π₂) =
      startTimesAux p t π₁ ++ startTimesAux p (makespanAux p t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [*]

/-- Concatenation law for `Scheduling.completionTimesAux`. -/
theorem completionTimesAux_append (p : J → R) (t : R) (π₁ π₂ : List J) :
    completionTimesAux p t (π₁ ++ π₂) =
      completionTimesAux p t π₁ ++ completionTimesAux p (makespanAux p t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [*]

/-- Sum of completion times of jobs in `π` processed consecutively starting at time `t`. -/
def totalCompletionTimeAux (p : J → R) (t : R) : List J → R
  | [] => 0
  | j :: js => (t + p j) + totalCompletionTimeAux p (t + p j) js

@[simp, grind =] lemma totalCompletionTimeAux_nil (p : J → R) (t : R) :
    totalCompletionTimeAux p t [] = 0 := rfl

@[simp, grind =] lemma totalCompletionTimeAux_cons (p : J → R) (t : R) (j : J) (js : List J) :
    totalCompletionTimeAux p t (j :: js) =
      (t + p j) + totalCompletionTimeAux p (t + p j) js := rfl

/-- Total completion time `\sum C_j` of a job sequence `π` starting at time `0`. -/
def totalCompletionTime (p : J → R) (π : List J) : R := totalCompletionTimeAux p 0 π

lemma totalCompletionTime_def (p : J → R) (π : List J) :
    totalCompletionTime p π = totalCompletionTimeAux p 0 π := rfl

@[simp, grind =] lemma totalCompletionTime_nil (p : J → R) : totalCompletionTime p [] = 0 := rfl

@[simp, grind =] lemma totalCompletionTime_cons (p : J → R) (j : J) (js : List J) :
    totalCompletionTime p (j :: js) = p j + totalCompletionTimeAux p (p j) js := by
  rw [totalCompletionTime_def, totalCompletionTimeAux_cons, zero_add]

/-- Concatenation law for `Scheduling.totalCompletionTimeAux`. -/
theorem totalCompletionTimeAux_append (p : J → R) (t : R) (π₁ π₂ : List J) :
    totalCompletionTimeAux p t (π₁ ++ π₂) =
      totalCompletionTimeAux p t π₁ + totalCompletionTimeAux p (makespanAux p t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [add_assoc, *]

/-- Concatenation law for `Scheduling.totalCompletionTime`. -/
theorem totalCompletionTime_append (p : J → R) (π₁ π₂ : List J) :
    totalCompletionTime p (π₁ ++ π₂) =
      totalCompletionTime p π₁ + totalCompletionTimeAux p (makespan p π₁) π₂ :=
  totalCompletionTimeAux_append p 0 π₁ π₂

/-- `totalCompletionTimeAux` equals the sum of `completionTimesAux`. -/
theorem totalCompletionTimeAux_eq_sum_completionTimesAux (p : J → R) (t : R) (π : List J) :
    totalCompletionTimeAux p t π = (completionTimesAux p t π).sum := by
  induction π generalizing t <;> simp [*]

/-- `totalCompletionTime` equals the sum of `completionTimes`. -/
theorem totalCompletionTime_eq_sum_completionTimes (p : J → R) (π : List J) :
    totalCompletionTime p π = (completionTimes p π).sum :=
  totalCompletionTimeAux_eq_sum_completionTimesAux p 0 π

section OrderedMonoid

variable [Preorder R] [IsOrderedAddMonoid R]

/-- With nonnegative processing times, `makespanAux p t π` is at least `t`. -/
theorem le_makespanAux {p : J → R} {π : List J} (t : R) (hp : ∀ j ∈ π, 0 ≤ p j) :
    t ≤ makespanAux p t π := by
  rw [makespanAux_eq_add_sum]
  exact le_add_of_nonneg_right (List.sum_nonneg (by simpa using hp))

/-- With nonnegative processing times, makespan is nonnegative. -/
theorem makespan_nonneg {p : J → R} {π : List J} (hp : ∀ j ∈ π, 0 ≤ p j) :
    0 ≤ makespan p π := le_makespanAux 0 hp

/-- Shortest Processing Time (SPT) adjacent exchange: placing the shorter job first among two
adjacent jobs cannot increase total completion time. -/
theorem totalCompletionTime_swap_le {p : J → R} {l₁ l₃ : List J} {j k : J} (hpjk : p j ≤ p k) :
    totalCompletionTime p (l₁ ++ [j, k] ++ l₃) ≤
      totalCompletionTime p (l₁ ++ [k, j] ++ l₃) := by
  simp only [List.append_assoc, List.cons_append, List.nil_append, totalCompletionTime_append,
    totalCompletionTimeAux_cons]
  have hmk : makespan p l₁ + p j + p k = makespan p l₁ + p k + p j := by ac_rfl
  rw [hmk]
  exact add_le_add_right (add_le_add_left (add_le_add_right hpjk _) _) _

end OrderedMonoid

end MonoidObjectives

/-! ### Tardiness lists and total tardiness -/

section TotalTardiness

variable {J R : Type*} [AddCommGroup R] [LinearOrder R]

/-- Tardiness values of jobs in `π` processed consecutively without idle time starting at `t`. -/
def tardinessesAux (p d : J → R) (t : R) : List J → List R
  | [] => []
  | j :: js => tardiness (d j) (t + p j) :: tardinessesAux p d (t + p j) js

@[simp, grind =] lemma tardinessesAux_nil (p d : J → R) (t : R) :
    tardinessesAux p d t [] = [] := rfl

@[simp, grind =] lemma tardinessesAux_cons (p d : J → R) (t : R) (j : J) (js : List J) :
    tardinessesAux p d t (j :: js) =
      tardiness (d j) (t + p j) :: tardinessesAux p d (t + p j) js := rfl

/-- Tardiness values of jobs in `π` processed consecutively starting at time `0`. -/
def tardinesses (p d : J → R) (π : List J) : List R := tardinessesAux p d 0 π

lemma tardinesses_def (p d : J → R) (π : List J) :
    tardinesses p d π = tardinessesAux p d 0 π := rfl

@[simp, grind =] lemma tardinesses_nil (p d : J → R) : tardinesses p d [] = [] := rfl

@[simp, grind =] lemma tardinesses_cons (p d : J → R) (j : J) (js : List J) :
    tardinesses p d (j :: js) = tardiness (d j) (p j) :: tardinessesAux p d (p j) js := by
  rw [tardinesses_def, tardinessesAux_cons, zero_add]

@[simp, grind =] theorem length_tardinessesAux (p d : J → R) (t : R) (π : List J) :
    (tardinessesAux p d t π).length = π.length := by
  induction π generalizing t <;> simp [*]

@[simp, grind =] theorem length_tardinesses (p d : J → R) (π : List J) :
    (tardinesses p d π).length = π.length := length_tardinessesAux p d 0 π

/-- Concatenation law for `Scheduling.tardinessesAux`. -/
theorem tardinessesAux_append (p d : J → R) (t : R) (π₁ π₂ : List J) :
    tardinessesAux p d t (π₁ ++ π₂) =
      tardinessesAux p d t π₁ ++ tardinessesAux p d (makespanAux p t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [*]

/-- Total tardiness of jobs in `π` processed consecutively without idle time starting at `t`. -/
def totalTardinessAux (p d : J → R) (t : R) : List J → R
  | [] => 0
  | j :: js => tardiness (d j) (t + p j) + totalTardinessAux p d (t + p j) js

@[simp, grind =] lemma totalTardinessAux_nil (p d : J → R) (t : R) :
    totalTardinessAux p d t [] = 0 := rfl

@[simp, grind =] lemma totalTardinessAux_cons (p d : J → R) (t : R) (j : J) (js : List J) :
    totalTardinessAux p d t (j :: js) =
      tardiness (d j) (t + p j) + totalTardinessAux p d (t + p j) js := rfl

/-- Total tardiness `\sum T_j` of a job sequence `π` starting at time `0`. -/
def totalTardiness (p d : J → R) (π : List J) : R := totalTardinessAux p d 0 π

lemma totalTardiness_def (p d : J → R) (π : List J) :
    totalTardiness p d π = totalTardinessAux p d 0 π := rfl

@[simp, grind =] lemma totalTardiness_nil (p d : J → R) : totalTardiness p d [] = 0 := rfl

@[simp, grind =] lemma totalTardiness_cons (p d : J → R) (j : J) (js : List J) :
    totalTardiness p d (j :: js) = tardiness (d j) (p j) + totalTardinessAux p d (p j) js := by
  rw [totalTardiness_def, totalTardinessAux_cons, zero_add]

/-- Concatenation law for `Scheduling.totalTardinessAux`. -/
theorem totalTardinessAux_append (p d : J → R) (t : R) (π₁ π₂ : List J) :
    totalTardinessAux p d t (π₁ ++ π₂) =
      totalTardinessAux p d t π₁ + totalTardinessAux p d (makespanAux p t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [add_assoc, *]

/-- Concatenation law for `Scheduling.totalTardiness`. -/
theorem totalTardiness_append (p d : J → R) (π₁ π₂ : List J) :
    totalTardiness p d (π₁ ++ π₂) =
      totalTardiness p d π₁ + totalTardinessAux p d (makespan p π₁) π₂ :=
  totalTardinessAux_append p d 0 π₁ π₂

/-- `totalTardinessAux` equals the sum of `tardinessesAux`. -/
theorem totalTardinessAux_eq_sum_tardinessesAux (p d : J → R) (t : R) (π : List J) :
    totalTardinessAux p d t π = (tardinessesAux p d t π).sum := by
  induction π generalizing t <;> simp [*]

/-- `totalTardiness` equals the sum of `tardinesses`. -/
theorem totalTardiness_eq_sum_tardinesses (p d : J → R) (π : List J) :
    totalTardiness p d π = (tardinesses p d π).sum :=
  totalTardinessAux_eq_sum_tardinessesAux p d 0 π

section OrderedGroup

variable [IsOrderedAddMonoid R]

/-- `totalTardinessAux` is always nonnegative. -/
theorem totalTardinessAux_nonneg (p d : J → R) (t : R) (π : List J) :
    0 ≤ totalTardinessAux p d t π := by
  induction π generalizing t with
  | nil => exact le_rfl
  | cons j js ih => rw [totalTardinessAux_cons]; exact add_nonneg (tardiness_nonneg _ _) (ih _)

/-- Total tardiness is always nonnegative. -/
theorem totalTardiness_nonneg (p d : J → R) (π : List J) : 0 ≤ totalTardiness p d π :=
  totalTardinessAux_nonneg p d 0 π

/-- `totalTardinessAux` is monotone in the initial start time `t`. -/
theorem totalTardinessAux_mono_start (p d : J → R) (π : List J) :
    Monotone (fun t ↦ totalTardinessAux p d t π) := fun t₁ t₂ h ↦ by
  dsimp only
  induction π generalizing t₁ t₂ with
  | nil => exact le_rfl
  | cons j js ih =>
    rw [totalTardinessAux_cons, totalTardinessAux_cons]
    have hj : t₁ + p j ≤ t₂ + p j := add_le_add_left h (p j)
    exact add_le_add (tardiness_mono (d j) hj) (ih (t₁ + p j) (t₂ + p j) hj)

/-- When all due dates are `0`, the initial time is nonnegative, and all processing times are
nonnegative, `totalTardinessAux` coincides with `totalCompletionTimeAux`. -/
theorem totalTardinessAux_zero_eq_totalCompletionTimeAux {p : J → R} {t : R} {π : List J}
    (ht : 0 ≤ t) (hp : ∀ j ∈ π, 0 ≤ p j) :
    totalTardinessAux p (fun _ ↦ 0) t π = totalCompletionTimeAux p t π := by
  induction π generalizing t with
  | nil => rfl
  | cons j js ih =>
    rw [totalTardinessAux_cons, totalCompletionTimeAux_cons]
    have ht' : 0 ≤ t + p j := add_nonneg ht (hp j List.mem_cons_self)
    rw [tardiness_zero_eq_of_nonneg ht', ih ht' (fun x hx ↦ hp x (List.mem_cons_of_mem j hx))]

/-- When all due dates are `0` and all processing times are nonnegative, total tardiness equals
total completion time. -/
theorem totalTardiness_zero_eq_totalCompletionTime {p : J → R} {π : List J}
    (hp : ∀ j ∈ π, 0 ≤ p j) :
    totalTardiness p (fun _ ↦ 0) π = totalCompletionTime p π :=
  totalTardinessAux_zero_eq_totalCompletionTimeAux le_rfl hp

end OrderedGroup

end TotalTardiness

/-! ### Earliest Due Date (EDD) rule -/

section EDD

variable {J R : Type*}

section LE

variable [LE R]

/-- A job sequence `π` follows the Earliest Due Date (EDD) rule if due dates are pairwise
nondecreasing along `π`. -/
def IsEDD (d : J → R) (π : List J) : Prop := π.Pairwise (fun i j ↦ d i ≤ d j)

lemma isEDD_def (d : J → R) (π : List J) :
    IsEDD d π = π.Pairwise (fun i j ↦ d i ≤ d j) := rfl

@[simp, grind =] lemma isEDD_iff {d : J → R} {π : List J} :
    IsEDD d π ↔ π.Pairwise (fun i j ↦ d i ≤ d j) := Iff.rfl

/-- Recursive characterization of `Scheduling.IsEDD` on a `cons` list. -/
theorem isEDD_cons_iff {d : J → R} {j : J} {js : List J} :
    IsEDD d (j :: js) ↔ (∀ k ∈ js, d j ≤ d k) ∧ IsEDD d js := List.pairwise_cons

/-- Any sublist of an EDD sequence is in EDD order. -/
theorem IsEDD.sublist {d : J → R} {π₁ π₂ : List J} (hsub : π₁.Sublist π₂) (h : IsEDD d π₂) :
    IsEDD d π₁ := List.Pairwise.sublist hsub h

end LE

section EDDSort

variable [LE R] [DecidableRel (α := R) (· ≤ ·)]

/-- Sort a job list into Earliest Due Date (EDD) order via merge sort. -/
def eddSort (d : J → R) (jobs : List J) : List J :=
  jobs.mergeSort (fun i j ↦ decide (d i ≤ d j))

lemma eddSort_def (d : J → R) (jobs : List J) :
    eddSort d jobs = jobs.mergeSort (fun i j ↦ decide (d i ≤ d j)) := rfl

@[simp, grind =] lemma eddSort_nil (d : J → R) : eddSort d [] = [] := by
  rw [eddSort_def, List.mergeSort_nil]

@[simp, grind =] lemma eddSort_singleton (d : J → R) (j : J) : eddSort d [j] = [j] := by
  rw [eddSort_def, List.mergeSort_singleton]

/-- `eddSort d jobs` is always a permutation of `jobs`. -/
theorem eddSort_perm (d : J → R) (jobs : List J) : (eddSort d jobs).Perm jobs :=
  List.mergeSort_perm jobs _

@[simp, grind =] theorem length_eddSort (d : J → R) (jobs : List J) :
    (eddSort d jobs).length = jobs.length := (eddSort_perm d jobs).length_eq

@[simp, grind =] theorem mem_eddSort {d : J → R} {jobs : List J} {j : J} :
    j ∈ eddSort d jobs ↔ j ∈ jobs := (eddSort_perm d jobs).mem_iff

/-- `eddSort` preserves duplicate-freeness. -/
theorem nodup_eddSort_iff {d : J → R} {jobs : List J} : (eddSort d jobs).Nodup ↔ jobs.Nodup :=
  (eddSort_perm d jobs).nodup_iff

end EDDSort

section LinearEDD

variable [LinearOrder R]

/-- Over a linear order, `eddSort d jobs` is always in EDD order. -/
theorem isEDD_eddSort (d : J → R) (jobs : List J) : IsEDD d (eddSort d jobs) := by
  rw [isEDD_iff, eddSort_def]
  have h := List.pairwise_mergeSort (le := fun i j ↦ decide (d i ≤ d j))
    (fun _ _ _ hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (d a) (d b))
    jobs
  exact h.imp fun hab ↦ of_decide_eq_true hab

private lemma eq_of_pairwise_lt_of_eq {d : J → R} {l : List J}
    (hstrict : l.Pairwise (fun i j ↦ d i < d j)) :
    ∀ {a b : J}, a ∈ l → b ∈ l → d a = d b → a = b := by
  induction l with
  | nil => intro _ _ ha; exact (List.not_mem_nil ha).elim
  | cons x xs ih =>
    rw [List.pairwise_cons] at hstrict
    intro a b ha hb hEq
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hEq (ne_of_lt (hstrict.1 b hb'))
    · exact absurd hEq.symm (ne_of_lt (hstrict.1 a ha'))
    · exact ih hstrict.2 ha' hb' hEq

/-- If a permutation `target` of `π` has strictly increasing due dates, then any EDD permutation
`π` of `target` must equal `target`. -/
theorem IsEDD.eq_of_perm_of_strict_pairwise {d : J → R} {π target : List J}
    (hEDD : IsEDD d π) (hperm : π.Perm target)
    (hstrict : target.Pairwise (fun i j ↦ d i < d j)) : π = target := by
  refine hperm.eq_of_pairwise (fun a b ha hb hab hba ↦ ?_) hEDD (hstrict.imp fun h ↦ le_of_lt h)
  exact eq_of_pairwise_lt_of_eq hstrict (hperm.subset ha) hb (le_antisymm hab hba)

/-- Uniqueness of `eddSort`: if `target` is a permutation of `jobs` with strictly increasing due
dates, then `eddSort d jobs = target`. -/
theorem eddSort_eq_of_strict_pairwise {d : J → R} {jobs target : List J}
    (hperm : target.Perm jobs) (hstrict : target.Pairwise (fun i j ↦ d i < d j)) :
    eddSort d jobs = target :=
  (isEDD_eddSort d jobs).eq_of_perm_of_strict_pairwise
    ((eddSort_perm d jobs).trans hperm.symm) hstrict

end LinearEDD

end EDD

/-! ### Precedence relation and Pinedo dominance for total tardiness -/

section Precedes

variable {J : Type*}

/-- Job `j` precedes job `k` in the sequence `π` if `π` decomposes as
`l₁ ++ [j] ++ l₂ ++ [k] ++ l₃`. -/
def Precedes (π : List J) (j k : J) : Prop :=
  ∃ l₁ l₂ l₃ : List J, π = l₁ ++ [j] ++ l₂ ++ [k] ++ l₃

lemma precedes_def (π : List J) (j k : J) :
    Precedes π j k = (∃ l₁ l₂ l₃ : List J, π = l₁ ++ [j] ++ l₂ ++ [k] ++ l₃) := rfl

@[simp, grind =] lemma precedes_iff {π : List J} {j k : J} :
    Precedes π j k ↔ ∃ l₁ l₂ l₃ : List J, π = l₁ ++ [j] ++ l₂ ++ [k] ++ l₃ := Iff.rfl

/-- No job precedes another in the empty sequence. -/
theorem not_precedes_nil (j k : J) : ¬ Precedes ([] : List J) j k := by
  rintro ⟨l₁, l₂, l₃, h⟩; have := congrArg List.length h; simp at this

/-- If `j` precedes `k` in `π`, then `j` belongs to `π`. -/
theorem Precedes.mem_left {π : List J} {j k : J} (h : Precedes π j k) : j ∈ π := by
  rcases h with ⟨l₁, l₂, l₃, rfl⟩; simp

/-- If `j` precedes `k` in `π`, then `k` belongs to `π`. -/
theorem Precedes.mem_right {π : List J} {j k : J} (h : Precedes π j k) : k ∈ π := by
  rcases h with ⟨l₁, l₂, l₃, rfl⟩; simp

/-- Recursive characterization of `Scheduling.Precedes` on a `cons` list. -/
theorem precedes_cons_iff {a : J} {xs : List J} {j k : J} :
    Precedes (a :: xs) j k ↔ (a = j ∧ k ∈ xs) ∨ Precedes xs j k := by
  constructor
  · rintro ⟨l₁, l₂, l₃, h⟩
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inl ⟨h.1, h.2 ▸ by simp⟩
    | cons b l₁' =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨l₁', l₂, l₃, h.2⟩
  · rintro (⟨rfl, hk⟩ | ⟨l₁, l₂, l₃, rfl⟩)
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hk
      exact ⟨[], l₂, l₃, by simp⟩
    · exact ⟨a :: l₁, l₂, l₃, by simp⟩

/-- In a duplicate-free sequence, precedence is asymmetric. -/
theorem Precedes.not_symm_of_nodup {π : List J} {j k : J} (hnodup : π.Nodup)
    (h : Precedes π j k) : ¬ Precedes π k j := by
  induction π with
  | nil => exact (not_precedes_nil j k h).elim
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hnodup
    intro h'
    rcases precedes_cons_iff.mp h with ⟨rfl, hk⟩ | hjk <;>
      rcases precedes_cons_iff.mp h' with ⟨hka, hj⟩ | hkj
    · exact ha (hka ▸ hj)
    · exact ha hkj.mem_right
    · exact ha (hka ▸ hjk.mem_right)
    · exact ih hxs hjk hkj

/-- For any two distinct jobs occurring in `π`, one precedes the other. -/
theorem precedes_or_precedes {π : List J} {j k : J} (hj : j ∈ π) (hk : k ∈ π) (hjk : j ≠ k) :
    Precedes π j k ∨ Precedes π k j := by
  induction π with
  | nil => exact (List.not_mem_nil hj).elim
  | cons a xs ih =>
    rcases List.mem_cons.mp hj with rfl | hj' <;> rcases List.mem_cons.mp hk with hka | hk'
    · exact (hjk hka.symm).elim
    · exact Or.inl (precedes_cons_iff.mpr (Or.inl ⟨rfl, hk'⟩))
    · exact Or.inr (precedes_cons_iff.mpr (Or.inl ⟨hka.symm, hj'⟩))
    · exact (ih hj' hk').imp (fun h ↦ precedes_cons_iff.mpr (Or.inr h))
        (fun h ↦ precedes_cons_iff.mpr (Or.inr h))

/-- For any two distinct jobs in a duplicate-free sequence `π`, exactly one precedes the other. -/
theorem precedes_xor_of_nodup {π : List J} {j k : J} (hnodup : π.Nodup) (hj : j ∈ π)
    (hk : k ∈ π) (hjk : j ≠ k) :
    (Precedes π j k ∧ ¬ Precedes π k j) ∨ (Precedes π k j ∧ ¬ Precedes π j k) :=
  (precedes_or_precedes hj hk hjk).imp
    (fun h ↦ ⟨h, h.not_symm_of_nodup hnodup⟩) (fun h ↦ ⟨h, h.not_symm_of_nodup hnodup⟩)

end Precedes

private lemma exists_min_of_nonempty_list {α R : Type*} [LinearOrder R] (f : α → R) :
    ∀ {L : List α}, L ≠ [] → ∃ x ∈ L, ∀ y ∈ L, f x ≤ f y
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_cons_self, fun _ hy ↦ by rw [List.mem_singleton.mp hy]⟩
  | a :: b :: t, _ => by
    obtain ⟨x, hxmem, hxmin⟩ := exists_min_of_nonempty_list f (List.cons_ne_nil b t)
    rcases le_total (f a) (f x) with hax | hxa
    · exact ⟨a, List.mem_cons_self, fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ hax.trans (hxmin y h))⟩
    · exact ⟨x, List.mem_cons_of_mem a hxmem, fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hxa) (fun h ↦ hxmin y h)⟩

section Dominance

variable {J R : Type*} [AddCommGroup R] [LinearOrder R]

/-- A job sequence `π` minimizes total tardiness among all permutations of `jobs`. -/
def IsMinTotalTardiness (p d : J → R) (jobs π : List J) : Prop :=
  π.Perm jobs ∧ ∀ σ : List J, σ.Perm jobs → totalTardiness p d π ≤ totalTardiness p d σ

lemma isMinTotalTardiness_def (p d : J → R) (jobs π : List J) :
    IsMinTotalTardiness p d jobs π =
      (π.Perm jobs ∧
        ∀ σ : List J, σ.Perm jobs → totalTardiness p d π ≤ totalTardiness p d σ) := rfl

@[simp, grind =] lemma isMinTotalTardiness_iff {p d : J → R} {jobs π : List J} :
    IsMinTotalTardiness p d jobs π ↔
      π.Perm jobs ∧
        ∀ σ : List J, σ.Perm jobs → totalTardiness p d π ≤ totalTardiness p d σ := Iff.rfl

/-- Any permutation of `jobs` with total tardiness no larger than a minimizer is also a minimizer.
-/
theorem IsMinTotalTardiness.of_perm_of_le {p d : J → R} {jobs π π' : List J}
    (h : IsMinTotalTardiness p d jobs π) (hperm : π'.Perm jobs)
    (hle : totalTardiness p d π' ≤ totalTardiness p d π) :
    IsMinTotalTardiness p d jobs π' := ⟨hperm, fun σ hσ ↦ hle.trans (h.2 σ hσ)⟩

/-- Every finite job list admits a permutation minimizing total tardiness. -/
theorem exists_isMinTotalTardiness (p d : J → R) (jobs : List J) :
    ∃ π : List J, IsMinTotalTardiness p d jobs π := by
  have hne : jobs.permutations ≠ [] :=
    List.ne_nil_of_mem (List.mem_permutations.mpr (List.Perm.refl jobs))
  obtain ⟨π, hπmem, hπmin⟩ := exists_min_of_nonempty_list (totalTardiness p d) hne
  exact ⟨π, List.mem_permutations.mp hπmem,
    fun σ hσ ↦ hπmin σ (List.mem_permutations.mpr hσ)⟩

section OrderedDominance

variable [IsOrderedAddMonoid R]

/-- Emmons pairwise exchange inequality from an arbitrary start time `t`: exchanging `k` and `j`
when `0 ≤ p j`, all intermediate jobs in `l₂` have nonnegative processing times, `p j ≤ p k`, and
`d j ≤ d k` cannot increase total tardiness. -/
theorem totalTardinessAux_exchange_le_of_le_of_le {p d : J → R} {t : R} {l₁ l₂ l₃ : List J}
    {j k : J} (hpj : 0 ≤ p j) (hpl₂ : ∀ x ∈ l₂, 0 ≤ p x) (hpjk : p j ≤ p k)
    (hdjk : d j ≤ d k) :
    totalTardinessAux p d t (l₁ ++ [j] ++ l₂ ++ [k] ++ l₃) ≤
      totalTardinessAux p d t (l₁ ++ [k] ++ l₂ ++ [j] ++ l₃) := by
  set t₀ : R := makespanAux p t l₁
  set S₂ : R := (l₂.map p).sum
  have hS₂ : 0 ≤ S₂ := List.sum_nonneg (by simpa using hpl₂)
  simp only [List.append_assoc, List.singleton_append, totalTardinessAux_append,
    totalTardinessAux_cons]
  have hmk₁ : makespanAux p t₀ (j :: l₂) = t₀ + p j + S₂ := by
    rw [makespanAux_cons, makespanAux_eq_add_sum]
  have hmk₂ : makespanAux p t₀ (k :: l₂) = t₀ + p k + S₂ := by
    rw [makespanAux_cons, makespanAux_eq_add_sum]
  have hC₂_eq : t₀ + p j + S₂ + p k = t₀ + p k + S₂ + p j := by abel
  rw [hmk₁, hmk₂, hC₂_eq]
  have hC₁ : t₀ + p j ≤ t₀ + p k := add_le_add_right hpjk t₀
  have hC₁₂ : t₀ + p k ≤ t₀ + p k + S₂ + p j := by
    rw [add_assoc]; exact le_add_of_nonneg_right (add_nonneg hS₂ hpj)
  have hjk :
      tardiness (d j) (t₀ + p j) + tardiness (d k) (t₀ + p k + S₂ + p j) ≤
        tardiness (d k) (t₀ + p k) + tardiness (d j) (t₀ + p k + S₂ + p j) :=
    (add_le_add_left (tardiness_mono (d j) hC₁) _).trans
      (tardiness_add_tardiness_le_swap hdjk hC₁₂)
  have hstep := add_le_add_left (add_le_add hjk (totalTardinessAux_mono_start p d l₂ hC₁))
    (totalTardinessAux p d (t₀ + p k + S₂ + p j) l₃)
  refine add_le_add_right ?_ _
  convert hstep using 1 <;> abel

/-- Emmons pairwise exchange inequality for total tardiness: if all processing times are
nonnegative, `p j ≤ p k`, and `d j ≤ d k`, then moving `j` before `k` by exchanging their
positions cannot increase total tardiness. -/
theorem totalTardiness_exchange_le_of_le_of_le {p d : J → R} {l₁ l₂ l₃ : List J} {j k : J}
    (hp : ∀ x ∈ l₁ ++ [k] ++ l₂ ++ [j] ++ l₃, 0 ≤ p x) (hpjk : p j ≤ p k)
    (hdjk : d j ≤ d k) :
    totalTardiness p d (l₁ ++ [j] ++ l₂ ++ [k] ++ l₃) ≤
      totalTardiness p d (l₁ ++ [k] ++ l₂ ++ [j] ++ l₃) :=
  totalTardinessAux_exchange_le_of_le_of_le
    (hp j (by simp)) (fun x hx ↦ hp x (by simp [hx])) hpjk hdjk

private lemma perm_swap_positions (l₁ l₂ l₃ : List J) (j k : J) :
    (l₁ ++ [j] ++ l₂ ++ [k] ++ l₃).Perm (l₁ ++ [k] ++ l₂ ++ [j] ++ l₃) := by
  simp only [List.append_assoc, List.singleton_append]
  exact List.Perm.append_left l₁ <|
    (List.Perm.cons j List.perm_middle).trans <|
      (List.Perm.swap k j (l₂ ++ l₃)).trans (List.Perm.cons k List.perm_middle.symm)

/-- Pinedo total-tardiness dominance theorem (Emmons rule): if `j ≠ k` are jobs in `jobs` with
nonnegative processing times satisfying `p j ≤ p k` and `d j ≤ d k`, then there exists a
total-tardiness-minimizing permutation `π` of `jobs` in which `j` precedes `k`. -/
theorem exists_isMinTotalTardiness_precedes_of_le_of_le {p d : J → R} {jobs : List J} {j k : J}
    (hj : j ∈ jobs) (hk : k ∈ jobs) (hjk : j ≠ k) (hp : ∀ x ∈ jobs, 0 ≤ p x)
    (hpjk : p j ≤ p k) (hdjk : d j ≤ d k) :
    ∃ π : List J, IsMinTotalTardiness p d jobs π ∧ Precedes π j k := by
  obtain ⟨π, hmin⟩ := exists_isMinTotalTardiness p d jobs
  rcases precedes_or_precedes (hmin.1.mem_iff.mpr hj) (hmin.1.mem_iff.mpr hk) hjk with
    hprec | ⟨l₁, l₂, l₃, hπ⟩
  · exact ⟨π, hmin, hprec⟩
  · refine ⟨l₁ ++ [j] ++ l₂ ++ [k] ++ l₃, ?_, ⟨l₁, l₂, l₃, rfl⟩⟩
    have hperm' : (l₁ ++ [j] ++ l₂ ++ [k] ++ l₃).Perm jobs :=
      (perm_swap_positions l₁ l₂ l₃ j k).trans (hπ ▸ hmin.1)
    have hle : totalTardiness p d (l₁ ++ [j] ++ l₂ ++ [k] ++ l₃) ≤ totalTardiness p d π := by
      rw [hπ]
      exact totalTardiness_exchange_le_of_le_of_le
        (fun x hx ↦ hp x (hmin.1.subset (hπ ▸ hx))) hpjk hdjk
    exact hmin.of_perm_of_le hperm' hle

/-- Duplicate-free refinement of Pinedo's dominance theorem: when `jobs` has no duplicates, the
total-tardiness-minimizing permutation `π` satisfies `Precedes π j k` and `¬ Precedes π k j`. -/
theorem exists_isMinTotalTardiness_precedes_not_precedes_of_nodup {p d : J → R} {jobs : List J}
    {j k : J} (hnodup : jobs.Nodup) (hj : j ∈ jobs) (hk : k ∈ jobs) (hjk : j ≠ k)
    (hp : ∀ x ∈ jobs, 0 ≤ p x) (hpjk : p j ≤ p k) (hdjk : d j ≤ d k) :
    ∃ π : List J, IsMinTotalTardiness p d jobs π ∧ Precedes π j k ∧ ¬ Precedes π k j := by
  obtain ⟨π, hmin, hprec⟩ :=
    exists_isMinTotalTardiness_precedes_of_le_of_le hj hk hjk hp hpjk hdjk
  exact ⟨π, hmin, hprec, hprec.not_symm_of_nodup (hmin.1.nodup_iff.mpr hnodup)⟩

end OrderedDominance

end Dominance

/-! ### Non-vacuity and non-tautology witnesses on `Fin 2` and `ℤ` -/

section Witnesses

/-- Positive witness for `Scheduling.IsEDD` on `Fin 2` with integer due dates. -/
theorem exists_isEDD_fin2 : ∃ (d : Fin 2 → ℤ) (π : List (Fin 2)), IsEDD d π :=
  ⟨fun i ↦ if i = 0 then 3 else 4, [0, 1], by simp⟩

/-- Negative witness for `Scheduling.IsEDD` on `Fin 2` with integer due dates. -/
theorem exists_not_isEDD_fin2 : ∃ (d : Fin 2 → ℤ) (π : List (Fin 2)), ¬ IsEDD d π :=
  ⟨fun i ↦ if i = 0 then 3 else 4, [1, 0], by simp⟩

/-- Positive witness for `Scheduling.Precedes` on `Fin 2`. -/
theorem exists_precedes_fin2 : ∃ (π : List (Fin 2)) (j k : Fin 2), Precedes π j k :=
  ⟨[0, 1], 0, 1, [], [], [], rfl⟩

/-- Negative witness for `Scheduling.Precedes` on `Fin 2` with distinct jobs occurring in `π`. -/
theorem exists_not_precedes_fin2 :
    ∃ (π : List (Fin 2)) (j k : Fin 2), j ∈ π ∧ k ∈ π ∧ j ≠ k ∧ ¬ Precedes π j k :=
  ⟨[0, 1], 1, 0, by simp, by simp, by decide,
    Precedes.not_symm_of_nodup (by decide) ⟨[], [], [], rfl⟩⟩

private lemma perm_fin2_cases {σ : List (Fin 2)} (h : σ.Perm [0, 1]) :
    σ = [0, 1] ∨ σ = [1, 0] := by
  match σ, h.length_eq with
  | [a, b], _ =>
    have hab : a ≠ b := by simpa using h.nodup_iff.mpr (by decide)
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact (hab rfl).elim
    | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr rfl

/-- Positive witness for `Scheduling.IsMinTotalTardiness` on `Fin 2` with integer processing times
and due dates. -/
theorem exists_isMinTotalTardiness_fin2 :
    ∃ (p d : Fin 2 → ℤ) (jobs π : List (Fin 2)), IsMinTotalTardiness p d jobs π := by
  let p : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 5
  let d : Fin 2 → ℤ := fun i ↦ if i = 0 then 3 else 4
  refine ⟨p, d, [0, 1], [0, 1], List.Perm.refl _, fun σ hσ ↦ ?_⟩
  rcases perm_fin2_cases hσ with rfl | rfl
  · exact le_rfl
  · simp [p, d]

/-- Negative witness for `Scheduling.IsMinTotalTardiness` on `Fin 2`: a strictly suboptimal
permutation of `[0, 1]` for integer processing times and due dates. -/
theorem exists_not_isMinTotalTardiness_fin2 :
    ∃ (p d : Fin 2 → ℤ) (jobs π : List (Fin 2)),
      π.Perm jobs ∧ ¬ IsMinTotalTardiness p d jobs π := by
  let p : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 5
  let d : Fin 2 → ℤ := fun i ↦ if i = 0 then 3 else 4
  refine ⟨p, d, [0, 1], [1, 0], List.Perm.swap 0 1 [], fun hmin ↦ ?_⟩
  have hle : totalTardiness p d [1, 0] ≤ totalTardiness p d [0, 1] := hmin.2 _ (List.Perm.refl _)
  simp [p, d] at hle

end Witnesses

end Scheduling
