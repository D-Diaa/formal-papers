module

public import PaperLib.Optimization.Scheduling.SingleMachine
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Defs

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Permutation

/-!
# Single-Machine Step-Deteriorating Scheduling

Foundational theory for single-machine non-preemptive scheduling with step-deteriorating
processing times over linearly ordered abelian monoids and groups. Each job `j` has basic
processing time `a j`, penalty `b j`, and threshold `h j`; starting at time `s`, its processing
time is `a j` if `s ≤ h j` and `a j + b j` otherwise.

## Main declarations

- **Step-deteriorating processing time**: `Scheduling.stepProcTime` with `_def`, `_apply`,
  `stepProcTime_of_le`, `stepProcTime_of_gt`, `stepProcTime_zero_penalty`, `stepProcTime_mono`,
  `le_stepProcTime`, `stepProcTime_le_add`, `stepProcTime_nonneg`, `stepProcTime_pos`, and
  `stepProcTime_natCast`.
- **Recursive no-idle schedules**: `Scheduling.stepStartTimesAux`, `Scheduling.stepStartTimes`,
  `Scheduling.stepCompletionTimesAux`, `Scheduling.stepCompletionTimes`,
  `Scheduling.stepMakespanAux`, `Scheduling.stepMakespan`, `Scheduling.stepTotalCompletionTimeAux`,
  `Scheduling.stepTotalCompletionTime`, `Scheduling.stepTardinessesAux`,
  `Scheduling.stepTardinesses`, `Scheduling.stepTotalTardinessAux`, and
  `Scheduling.stepTotalTardiness`, with `_def`/`_nil`/`_cons`/`_append` laws, `zipWith`/sum
  formulas, positional `getElem` recurrences, start-time monotonicity, makespan bounds,
  zero-due-date collapse, and `ℕ`-to-`ℤ` cast invariance.
- **Left-shift dominance & optimality**: `Scheduling.stepStartTimesAux_le_of_chain`,
  `Scheduling.stepCompletionTimesAux_le_of_chain`,
  `Scheduling.stepTotalCompletionTimeAux_le_of_chain`,
  `Scheduling.stepTotalTardinessAux_le_of_chain`, `Scheduling.stepTotalTardiness_le_of_chain`,
  `Scheduling.IsMinStepTotalTardiness`, and `Scheduling.exists_isMinStepTotalTardiness`.
- **Binary-encoded decision languages**: `Scheduling.StepDetSymbol`, `Scheduling.encodeNatBin`,
  `Scheduling.encodeIntBin`, `Scheduling.StepDetCompletionDecision`,
  `Scheduling.StepDetTardinessDecision`, `Scheduling.stepDetCompletionLanguage`,
  `Scheduling.stepDetTardinessLanguage`, `Scheduling.encodeStepDetCompletion`,
  `Scheduling.encodeStepDetTardiness`, injectivity theorems, and two-job non-degeneracy witnesses.
-/

@[expose] public section

namespace Scheduling

/-! ### Step-deteriorating processing time -/

section StepProcTime

variable {J R : Type*}

/-- Step-deteriorating processing time of job `j` starting at `s`: `a j` if `s ≤ h j`, else
`a j + b j`. -/
def stepProcTime [Add R] [LinearOrder R] (a b h : J → R) (j : J) (s : R) : R :=
  if s ≤ h j then a j else a j + b j

lemma stepProcTime_def [Add R] [LinearOrder R] (a b h : J → R) (j : J) (s : R) :
    stepProcTime a b h j s = if s ≤ h j then a j else a j + b j := rfl

@[simp, grind =] lemma stepProcTime_apply [Add R] [LinearOrder R] (a b h : J → R) (j : J) (s : R) :
    stepProcTime a b h j s = if s ≤ h j then a j else a j + b j := rfl

theorem stepProcTime_of_le [Add R] [LinearOrder R] {a b h : J → R} {j : J} {s : R} (hs : s ≤ h j) :
    stepProcTime a b h j s = a j := by simp [stepProcTime_apply, hs]

theorem stepProcTime_of_gt [Add R] [LinearOrder R] {a b h : J → R} {j : J} {s : R} (hs : h j < s) :
    stepProcTime a b h j s = a j + b j := by simp [stepProcTime_apply, not_le.mpr hs]

theorem stepProcTime_zero_penalty [AddCommMonoid R] [LinearOrder R] (a h : J → R) (j : J) (s : R) :
    stepProcTime a (fun _ ↦ 0) h j s = a j := by rw [stepProcTime_apply, add_zero, ite_self]

/-- Under `0 ≤ b j`, `stepProcTime a b h j` is monotone in start time. -/
theorem stepProcTime_mono [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a b h : J → R} {j : J} (hb : 0 ≤ b j) : Monotone (stepProcTime a b h j) := fun _ _ hs ↦ by
  rw [stepProcTime_apply, stepProcTime_apply]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact le_add_of_nonneg_right hb
  · exact (h₁ (hs.trans h₂)).elim
  · exact le_rfl

/-- Under `0 ≤ b j`, actual processing time is at least the basic processing time `a j`. -/
theorem le_stepProcTime [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a b h : J → R} {j : J} (hb : 0 ≤ b j) (s : R) : a j ≤ stepProcTime a b h j s := by
  rw [stepProcTime_apply]; split_ifs
  · exact le_rfl
  · exact le_add_of_nonneg_right hb

/-- Under `0 ≤ b j`, actual processing time is at most `a j + b j`. -/
theorem stepProcTime_le_add [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a b h : J → R} {j : J} (hb : 0 ≤ b j) (s : R) : stepProcTime a b h j s ≤ a j + b j := by
  rw [stepProcTime_apply]; split_ifs
  · exact le_add_of_nonneg_right hb
  · exact le_rfl

/-- Under `0 ≤ a j` and `0 ≤ b j`, `stepProcTime a b h j s` is nonnegative. -/
theorem stepProcTime_nonneg [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a b h : J → R} {j : J} (ha : 0 ≤ a j) (hb : 0 ≤ b j) (s : R) :
    0 ≤ stepProcTime a b h j s := ha.trans (le_stepProcTime hb s)

/-- Under `0 < a j` and `0 ≤ b j`, `stepProcTime a b h j s` is strictly positive. -/
theorem stepProcTime_pos [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a b h : J → R} {j : J} (ha : 0 < a j) (hb : 0 ≤ b j) (s : R) :
    0 < stepProcTime a b h j s := lt_of_lt_of_le ha (le_stepProcTime hb s)

/-- Casting `ℕ`-valued parameters and start time to `ℤ` commutes with `stepProcTime`. -/
theorem stepProcTime_natCast (a b h : J → ℕ) (j : J) (s : ℕ) :
    ((stepProcTime a b h j s : ℕ) : ℤ) =
      stepProcTime (fun k ↦ (a k : ℤ)) (fun k ↦ (b k : ℤ)) (fun k ↦ (h k : ℤ)) j (s : ℤ) := by
  rw [stepProcTime_apply, stepProcTime_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (Int.ofNat_le.mpr h₁)).elim
  · exact (h₁ (Int.ofNat_le.mp h₂)).elim
  · exact Nat.cast_add (a j) (b j)

end StepProcTime

/-! ### Recursive no-idle step-deteriorating schedules -/

section StepMonoidObjectives

variable {J R : Type*} [AddCommMonoid R] [LinearOrder R]

section MonoidDefs

variable (a b h : J → R)

/-- Start times of jobs in `π` processed consecutively without idle time starting at `t`. -/
def stepStartTimesAux (t : R) : List J → List R
  | [] => []
  | j :: js => t :: stepStartTimesAux (t + stepProcTime a b h j t) js

/-- Start times of jobs in `π` processed consecutively starting at time `0`. -/
def stepStartTimes (π : List J) : List R := stepStartTimesAux a b h 0 π

@[simp, grind =] lemma stepStartTimesAux_nil (t : R) : stepStartTimesAux a b h t [] = [] := rfl

@[simp, grind =] lemma stepStartTimesAux_cons (t : R) (j : J) (js : List J) :
    stepStartTimesAux a b h t (j :: js) =
      t :: stepStartTimesAux a b h (t + stepProcTime a b h j t) js := rfl

lemma stepStartTimes_def (π : List J) : stepStartTimes a b h π = stepStartTimesAux a b h 0 π := rfl

@[simp, grind =] lemma stepStartTimes_nil : stepStartTimes a b h [] = [] := rfl

@[simp, grind =] lemma stepStartTimes_cons (j : J) (js : List J) :
    stepStartTimes a b h (j :: js) = 0 :: stepStartTimesAux a b h (stepProcTime a b h j 0) js := by
  rw [stepStartTimes_def, stepStartTimesAux_cons, zero_add]

@[simp, grind =] theorem length_stepStartTimesAux (t : R) (π : List J) :
    (stepStartTimesAux a b h t π).length = π.length := by induction π generalizing t <;> simp [*]

@[simp, grind =] theorem length_stepStartTimes (π : List J) :
    (stepStartTimes a b h π).length = π.length := length_stepStartTimesAux a b h 0 π

/-- Completion times of jobs in `π` processed consecutively without idle time starting at `t`. -/
def stepCompletionTimesAux (t : R) : List J → List R
  | [] => []
  | j :: js =>
      (t + stepProcTime a b h j t) :: stepCompletionTimesAux (t + stepProcTime a b h j t) js

/-- Completion times of jobs in `π` processed consecutively starting at time `0`. -/
def stepCompletionTimes (π : List J) : List R := stepCompletionTimesAux a b h 0 π

@[simp, grind =] lemma stepCompletionTimesAux_nil (t : R) :
    stepCompletionTimesAux a b h t [] = [] := rfl

@[simp, grind =] lemma stepCompletionTimesAux_cons (t : R) (j : J) (js : List J) :
    stepCompletionTimesAux a b h t (j :: js) =
      (t + stepProcTime a b h j t) ::
        stepCompletionTimesAux a b h (t + stepProcTime a b h j t) js := rfl

lemma stepCompletionTimes_def (π : List J) :
    stepCompletionTimes a b h π = stepCompletionTimesAux a b h 0 π := rfl

@[simp, grind =] lemma stepCompletionTimes_nil : stepCompletionTimes a b h [] = [] := rfl

@[simp, grind =] lemma stepCompletionTimes_cons (j : J) (js : List J) :
    stepCompletionTimes a b h (j :: js) =
      stepProcTime a b h j 0 :: stepCompletionTimesAux a b h (stepProcTime a b h j 0) js := by
  rw [stepCompletionTimes_def, stepCompletionTimesAux_cons, zero_add]

@[simp, grind =] theorem length_stepCompletionTimesAux (t : R) (π : List J) :
    (stepCompletionTimesAux a b h t π).length = π.length := by
  induction π generalizing t <;> simp [*]

@[simp, grind =] theorem length_stepCompletionTimes (π : List J) :
    (stepCompletionTimes a b h π).length = π.length := length_stepCompletionTimesAux a b h 0 π

/-- Completion time of the last job in `π` starting at `t` (or `t` if `π` is empty). -/
def stepMakespanAux (t : R) : List J → R
  | [] => t
  | j :: js => stepMakespanAux (t + stepProcTime a b h j t) js

/-- Step-deteriorating makespan of a job sequence `π` starting at time `0`. -/
def stepMakespan (π : List J) : R := stepMakespanAux a b h 0 π

@[simp, grind =] lemma stepMakespanAux_nil (t : R) : stepMakespanAux a b h t [] = t := rfl

@[simp, grind =] lemma stepMakespanAux_cons (t : R) (j : J) (js : List J) :
    stepMakespanAux a b h t (j :: js) = stepMakespanAux a b h (t + stepProcTime a b h j t) js := rfl

lemma stepMakespan_def (π : List J) : stepMakespan a b h π = stepMakespanAux a b h 0 π := rfl

@[simp, grind =] lemma stepMakespan_nil : stepMakespan a b h [] = 0 := rfl

@[simp, grind =] lemma stepMakespan_cons (j : J) (js : List J) :
    stepMakespan a b h (j :: js) = stepMakespanAux a b h (stepProcTime a b h j 0) js := by
  rw [stepMakespan_def, stepMakespanAux_cons, zero_add]

/-- Sum of completion times of jobs in `π` processed consecutively starting at time `t`. -/
def stepTotalCompletionTimeAux (t : R) : List J → R
  | [] => 0
  | j :: js =>
      (t + stepProcTime a b h j t) + stepTotalCompletionTimeAux (t + stepProcTime a b h j t) js

/-- Step-deteriorating total completion time `\sum C_j` of a job sequence `π` starting at `0`. -/
def stepTotalCompletionTime (π : List J) : R := stepTotalCompletionTimeAux a b h 0 π

@[simp, grind =] lemma stepTotalCompletionTimeAux_nil (t : R) :
    stepTotalCompletionTimeAux a b h t [] = 0 := rfl

@[simp, grind =] lemma stepTotalCompletionTimeAux_cons (t : R) (j : J) (js : List J) :
    stepTotalCompletionTimeAux a b h t (j :: js) =
      (t + stepProcTime a b h j t) +
        stepTotalCompletionTimeAux a b h (t + stepProcTime a b h j t) js := rfl

lemma stepTotalCompletionTime_def (π : List J) :
    stepTotalCompletionTime a b h π = stepTotalCompletionTimeAux a b h 0 π := rfl

@[simp, grind =] lemma stepTotalCompletionTime_nil : stepTotalCompletionTime a b h [] = 0 := rfl

@[simp, grind =] lemma stepTotalCompletionTime_cons (j : J) (js : List J) :
    stepTotalCompletionTime a b h (j :: js) =
      stepProcTime a b h j 0 + stepTotalCompletionTimeAux a b h (stepProcTime a b h j 0) js := by
  rw [stepTotalCompletionTime_def, stepTotalCompletionTimeAux_cons, zero_add]

/-- Concatenating two schedules threads the intermediate makespan into `stepMakespanAux`. -/
theorem stepMakespanAux_append (t : R) (π₁ π₂ : List J) :
    stepMakespanAux a b h t (π₁ ++ π₂) =
      stepMakespanAux a b h (stepMakespanAux a b h t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [*]

/-- Concatenating two schedules threads the intermediate makespan into `stepStartTimesAux`. -/
theorem stepStartTimesAux_append (t : R) (π₁ π₂ : List J) :
    stepStartTimesAux a b h t (π₁ ++ π₂) =
      stepStartTimesAux a b h t π₁ ++ stepStartTimesAux a b h (stepMakespanAux a b h t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [*]

/-- Concatenating two schedules threads the intermediate makespan into `stepCompletionTimesAux`. -/
theorem stepCompletionTimesAux_append (t : R) (π₁ π₂ : List J) :
    stepCompletionTimesAux a b h t (π₁ ++ π₂) =
      stepCompletionTimesAux a b h t π₁ ++
        stepCompletionTimesAux a b h (stepMakespanAux a b h t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [*]

/-- Total completion time decomposes additively across list concatenation. -/
theorem stepTotalCompletionTimeAux_append (t : R) (π₁ π₂ : List J) :
    stepTotalCompletionTimeAux a b h t (π₁ ++ π₂) =
      stepTotalCompletionTimeAux a b h t π₁ +
        stepTotalCompletionTimeAux a b h (stepMakespanAux a b h t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [add_assoc, *]

/-- Zero-start total completion time decomposes additively across list concatenation. -/
theorem stepTotalCompletionTime_append (π₁ π₂ : List J) :
    stepTotalCompletionTime a b h (π₁ ++ π₂) =
      stepTotalCompletionTime a b h π₁ +
        stepTotalCompletionTimeAux a b h (stepMakespan a b h π₁) π₂ :=
  stepTotalCompletionTimeAux_append a b h 0 π₁ π₂

/-- `stepCompletionTimesAux` is obtained via `List.zipWith` from `stepStartTimesAux`. -/
theorem stepCompletionTimesAux_eq_zipWith_stepStartTimesAux (t : R) (π : List J) :
    stepCompletionTimesAux a b h t π =
      List.zipWith (fun j s ↦ s + stepProcTime a b h j s) π (stepStartTimesAux a b h t π) := by
  induction π generalizing t <;> simp [*]

/-- Zero-start `stepCompletionTimes` is obtained via `List.zipWith` from `stepStartTimes`. -/
theorem stepCompletionTimes_eq_zipWith_stepStartTimes (π : List J) :
    stepCompletionTimes a b h π =
      List.zipWith (fun j s ↦ s + stepProcTime a b h j s) π (stepStartTimes a b h π) :=
  stepCompletionTimesAux_eq_zipWith_stepStartTimesAux a b h 0 π

/-- `stepTotalCompletionTimeAux` equals the sum of `stepCompletionTimesAux`. -/
theorem stepTotalCompletionTimeAux_eq_sum_stepCompletionTimesAux (t : R) (π : List J) :
    stepTotalCompletionTimeAux a b h t π = (stepCompletionTimesAux a b h t π).sum := by
  induction π generalizing t <;> simp [*]

/-- Zero-start `stepTotalCompletionTime` equals the sum of `stepCompletionTimes`. -/
theorem stepTotalCompletionTime_eq_sum_stepCompletionTimes (π : List J) :
    stepTotalCompletionTime a b h π = (stepCompletionTimes a b h π).sum :=
  stepTotalCompletionTimeAux_eq_sum_stepCompletionTimesAux a b h 0 π

/-- The first job in a nonempty sequence starts at the initial time `t`. -/
theorem getElem_stepStartTimesAux_zero (t : R) (π : List J) (hi : 0 < π.length) :
    (stepStartTimesAux a b h t π)[0]'(by simpa) = t := by
  cases π with | nil => simp at hi | cons _ _ => rfl

/-- The `i`-th completion time equals the `i`-th start time plus its processing time. -/
theorem getElem_stepCompletionTimesAux_eq (t : R) (π : List J) {i : ℕ} (hi : i < π.length) :
    (stepCompletionTimesAux a b h t π)[i]'(by simpa) =
      (stepStartTimesAux a b h t π)[i]'(by simpa) +
        stepProcTime a b h π[i] ((stepStartTimesAux a b h t π)[i]'(by simpa)) := by
  induction π generalizing t i with
  | nil => simp at hi
  | cons j js ih => cases i with
    | zero => simp
    | succ i => exact ih (t + stepProcTime a b h j t) (Nat.lt_of_succ_lt_succ hi)

/-- In a no-idle schedule, job `i + 1` starts at the completion time of job `i`. -/
theorem getElem_stepStartTimesAux_succ (t : R) (π : List J) {i : ℕ} (hi : i + 1 < π.length) :
    (stepStartTimesAux a b h t π)[i + 1]'(by simpa) =
      (stepCompletionTimesAux a b h t π)[i]'(by simp; omega) := by
  induction π generalizing t i with
  | nil => simp at hi
  | cons j js ih => cases i with
    | zero => cases js with | nil => simp at hi | cons _ _ => simp
    | succ i => exact ih (t + stepProcTime a b h j t) (Nat.lt_of_succ_lt_succ hi)

/-- The `i`-th start time equals the makespan of the length-`i` prefix `π.take i`. -/
theorem getElem_stepStartTimesAux_eq_stepMakespanAux_take (t : R) (π : List J)
    {i : ℕ} (hi : i < π.length) :
    (stepStartTimesAux a b h t π)[i]'(by simpa) = stepMakespanAux a b h t (π.take i) := by
  induction π generalizing t i with
  | nil => simp at hi
  | cons j js ih => cases i with
    | zero => simp
    | succ i => exact ih (t + stepProcTime a b h j t) (Nat.lt_of_succ_lt_succ hi)

end MonoidDefs

section OrderedMonoid
variable [IsOrderedAddMonoid R]

/-- With nonnegative basic times and penalties, `stepMakespanAux` is at least `t`. -/
theorem le_stepMakespanAux {a b h : J → R} {π : List J} (t : R)
    (ha : ∀ j ∈ π, 0 ≤ a j) (hb : ∀ j ∈ π, 0 ≤ b j) : t ≤ stepMakespanAux a b h t π := by
  induction π generalizing t with
  | nil => exact le_rfl
  | cons j js ih =>
    have hp := stepProcTime_nonneg (h := h) (ha j List.mem_cons_self) (hb j List.mem_cons_self) t
    exact (le_add_of_nonneg_right hp).trans (ih _ (fun x hx ↦ ha x (List.mem_cons_of_mem j hx))
      (fun x hx ↦ hb x (List.mem_cons_of_mem j hx)))

/-- Under nonnegative penalties, `stepMakespanAux` is monotone in the initial start time `t`. -/
theorem stepMakespanAux_mono_start {a b h : J → R} {π : List J} (hb : ∀ j ∈ π, 0 ≤ b j) :
    Monotone (fun t ↦ stepMakespanAux a b h t π) := fun t₁ t₂ ht ↦ by
  induction π generalizing t₁ t₂ with
  | nil => exact ht
  | cons j js ih =>
    have hstep := add_le_add ht (stepProcTime_mono (a := a) (h := h) (hb j List.mem_cons_self) ht)
    exact ih (fun x hx ↦ hb x (List.mem_cons_of_mem j hx)) _ _ hstep

/-- Under nonnegative penalties, `stepTotalCompletionTimeAux` is monotone in start time `t`. -/
theorem stepTotalCompletionTimeAux_mono_start {a b h : J → R} {π : List J}
    (hb : ∀ j ∈ π, 0 ≤ b j) :
    Monotone (fun t ↦ stepTotalCompletionTimeAux a b h t π) := fun t₁ t₂ ht ↦ by
  induction π generalizing t₁ t₂ with
  | nil => exact le_rfl
  | cons j js ih =>
    have hstep := add_le_add ht (stepProcTime_mono (a := a) (h := h) (hb j List.mem_cons_self) ht)
    exact add_le_add hstep (ih (fun x hx ↦ hb x (List.mem_cons_of_mem j hx)) _ _ hstep)

/-- Under nonnegative penalties, every positional start time is monotone in initial time `t`. -/
theorem getElem_stepStartTimesAux_le_getElem_stepStartTimesAux {a b h : J → R} {t₁ t₂ : R}
    {π : List J} (hb : ∀ j ∈ π, 0 ≤ b j) (ht : t₁ ≤ t₂) {i : ℕ} (hi : i < π.length) :
    (stepStartTimesAux a b h t₁ π)[i]'(by simpa) ≤
      (stepStartTimesAux a b h t₂ π)[i]'(by simpa) := by
  rw [getElem_stepStartTimesAux_eq_stepMakespanAux_take (hi := hi),
    getElem_stepStartTimesAux_eq_stepMakespanAux_take (hi := hi)]
  exact stepMakespanAux_mono_start (fun j hj ↦ hb j (List.mem_of_mem_take hj)) ht

/-- Upper bound on step-deteriorating makespan: every job takes at most `a j + b j`. -/
theorem stepMakespanAux_le_add_sum {a b h : J → R} (t : R) {π : List J} (hb : ∀ j ∈ π, 0 ≤ b j) :
    stepMakespanAux a b h t π ≤ t + (π.map (fun j ↦ a j + b j)).sum := by
  induction π generalizing t with
  | nil => simp
  | cons j js ih =>
    rw [stepMakespanAux_cons, List.map_cons, List.sum_cons, ← add_assoc]
    have hb' : ∀ x ∈ js, 0 ≤ b x := fun x hx ↦ hb x (List.mem_cons_of_mem j hx)
    exact (stepMakespanAux_mono_start hb' (add_le_add_right
      (stepProcTime_le_add (a := a) (h := h) (hb j List.mem_cons_self) t) t)).trans
      (ih (t + (a j + b j)) hb')

/-- Lower bound on step-deteriorating makespan: it is at least the undeteriorated makespan. -/
theorem makespanAux_le_stepMakespanAux {a b h : J → R} (t : R) {π : List J}
    (hb : ∀ j ∈ π, 0 ≤ b j) : makespanAux a t π ≤ stepMakespanAux a b h t π := by
  induction π generalizing t with
  | nil => exact le_rfl
  | cons j js ih =>
    have hb' : ∀ x ∈ js, 0 ≤ b x := fun x hx ↦ hb x (List.mem_cons_of_mem j hx)
    exact (ih (t + a j) hb').trans (stepMakespanAux_mono_start hb'
      (add_le_add_right (le_stepProcTime (a := a) (h := h) (hb j List.mem_cons_self) t) t))
end OrderedMonoid

end StepMonoidObjectives

/-- Casting `ℕ`-valued parameters to `ℤ` commutes with `stepTotalCompletionTimeAux`. -/
theorem stepTotalCompletionTimeAux_natCast {J : Type*} (a b h : J → ℕ) (t : ℕ) (π : List J) :
    ((stepTotalCompletionTimeAux a b h t π : ℕ) : ℤ) =
      stepTotalCompletionTimeAux (fun j ↦ (a j : ℤ)) (fun j ↦ (b j : ℤ)) (fun j ↦ (h j : ℤ))
        (t : ℤ) π := by
  induction π generalizing t with
  | nil => rfl
  | cons j js ih =>
    rw [stepTotalCompletionTimeAux_cons, stepTotalCompletionTimeAux_cons, Nat.cast_add, ih,
      Nat.cast_add, stepProcTime_natCast]

/-- Casting `ℕ`-valued parameters to `ℤ` commutes with `stepTotalCompletionTime`. -/
theorem stepTotalCompletionTime_natCast {J : Type*} (a b h : J → ℕ) (π : List J) :
    ((stepTotalCompletionTime a b h π : ℕ) : ℤ) =
      stepTotalCompletionTime (fun j ↦ (a j : ℤ)) (fun j ↦ (b j : ℤ)) (fun j ↦ (h j : ℤ)) π := by
  simpa [stepTotalCompletionTime_def] using stepTotalCompletionTimeAux_natCast a b h 0 π

/-! ### Step-deteriorating tardiness lists and total tardiness -/

section StepTotalTardiness

variable {J R : Type*} [AddCommGroup R] [LinearOrder R]

section TardinessDefs

variable (a b h d : J → R)

/-- Tardiness values of jobs in `π` processed consecutively without idle time starting at `t`. -/
def stepTardinessesAux (t : R) : List J → List R
  | [] => []
  | j :: js =>
      tardiness (d j) (t + stepProcTime a b h j t) ::
        stepTardinessesAux (t + stepProcTime a b h j t) js

/-- Tardiness values of jobs in `π` processed consecutively starting at time `0`. -/
def stepTardinesses (π : List J) : List R := stepTardinessesAux a b h d 0 π

@[simp, grind =] lemma stepTardinessesAux_nil (t : R) :
    stepTardinessesAux a b h d t [] = [] := rfl

@[simp, grind =] lemma stepTardinessesAux_cons (t : R) (j : J) (js : List J) :
    stepTardinessesAux a b h d t (j :: js) =
      tardiness (d j) (t + stepProcTime a b h j t) ::
        stepTardinessesAux a b h d (t + stepProcTime a b h j t) js := rfl

lemma stepTardinesses_def (π : List J) :
    stepTardinesses a b h d π = stepTardinessesAux a b h d 0 π := rfl

@[simp, grind =] lemma stepTardinesses_nil : stepTardinesses a b h d [] = [] := rfl

@[simp, grind =] lemma stepTardinesses_cons (j : J) (js : List J) :
    stepTardinesses a b h d (j :: js) =
      tardiness (d j) (stepProcTime a b h j 0) ::
        stepTardinessesAux a b h d (stepProcTime a b h j 0) js := by
  rw [stepTardinesses_def, stepTardinessesAux_cons, zero_add]

@[simp, grind =] theorem length_stepTardinessesAux (t : R) (π : List J) :
    (stepTardinessesAux a b h d t π).length = π.length := by
  induction π generalizing t <;> simp [*]

@[simp, grind =] theorem length_stepTardinesses (π : List J) :
    (stepTardinesses a b h d π).length = π.length := length_stepTardinessesAux a b h d 0 π

theorem stepTardinessesAux_append (t : R) (π₁ π₂ : List J) :
    stepTardinessesAux a b h d t (π₁ ++ π₂) =
      stepTardinessesAux a b h d t π₁ ++
        stepTardinessesAux a b h d (stepMakespanAux a b h t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [*]

/-- Total tardiness of jobs in `π` processed consecutively without idle time starting at `t`. -/
def stepTotalTardinessAux (t : R) : List J → R
  | [] => 0
  | j :: js =>
      tardiness (d j) (t + stepProcTime a b h j t) +
        stepTotalTardinessAux (t + stepProcTime a b h j t) js

/-- Step-deteriorating total tardiness `\sum T_j` of a job sequence `π` starting at time `0`. -/
def stepTotalTardiness (π : List J) : R := stepTotalTardinessAux a b h d 0 π

@[simp, grind =] lemma stepTotalTardinessAux_nil (t : R) :
    stepTotalTardinessAux a b h d t [] = 0 := rfl

@[simp, grind =] lemma stepTotalTardinessAux_cons (t : R) (j : J) (js : List J) :
    stepTotalTardinessAux a b h d t (j :: js) =
      tardiness (d j) (t + stepProcTime a b h j t) +
        stepTotalTardinessAux a b h d (t + stepProcTime a b h j t) js := rfl

lemma stepTotalTardiness_def (π : List J) :
    stepTotalTardiness a b h d π = stepTotalTardinessAux a b h d 0 π := rfl

@[simp, grind =] lemma stepTotalTardiness_nil : stepTotalTardiness a b h d [] = 0 := rfl

@[simp, grind =] lemma stepTotalTardiness_cons (j : J) (js : List J) :
    stepTotalTardiness a b h d (j :: js) =
      tardiness (d j) (stepProcTime a b h j 0) +
        stepTotalTardinessAux a b h d (stepProcTime a b h j 0) js := by
  rw [stepTotalTardiness_def, stepTotalTardinessAux_cons, zero_add]

/-- Total tardiness decomposes additively across list concatenation. -/
theorem stepTotalTardinessAux_append (t : R) (π₁ π₂ : List J) :
    stepTotalTardinessAux a b h d t (π₁ ++ π₂) =
      stepTotalTardinessAux a b h d t π₁ +
        stepTotalTardinessAux a b h d (stepMakespanAux a b h t π₁) π₂ := by
  induction π₁ generalizing t <;> simp [add_assoc, *]

/-- Zero-start total tardiness decomposes additively across list concatenation. -/
theorem stepTotalTardiness_append (π₁ π₂ : List J) :
    stepTotalTardiness a b h d (π₁ ++ π₂) =
      stepTotalTardiness a b h d π₁ +
        stepTotalTardinessAux a b h d (stepMakespan a b h π₁) π₂ :=
  stepTotalTardinessAux_append a b h d 0 π₁ π₂

/-- `stepTotalTardinessAux` equals the sum of `stepTardinessesAux`. -/
theorem stepTotalTardinessAux_eq_sum_stepTardinessesAux (t : R) (π : List J) :
    stepTotalTardinessAux a b h d t π = (stepTardinessesAux a b h d t π).sum := by
  induction π generalizing t <;> simp [*]

/-- Zero-start `stepTotalTardiness` equals the sum of `stepTardinesses`. -/
theorem stepTotalTardiness_eq_sum_stepTardinesses (π : List J) :
    stepTotalTardiness a b h d π = (stepTardinesses a b h d π).sum :=
  stepTotalTardinessAux_eq_sum_stepTardinessesAux a b h d 0 π

end TardinessDefs

section OrderedGroup

variable [IsOrderedAddMonoid R]

/-- Shifted step-deteriorating total tardiness is always nonnegative. -/
theorem stepTotalTardinessAux_nonneg (a b h d : J → R) (t : R) (π : List J) :
    0 ≤ stepTotalTardinessAux a b h d t π := by
  induction π generalizing t with
  | nil => exact le_rfl
  | cons j js ih => rw [stepTotalTardinessAux_cons]; exact add_nonneg (tardiness_nonneg _ _) (ih _)

/-- Zero-start step-deteriorating total tardiness is always nonnegative. -/
theorem stepTotalTardiness_nonneg (a b h d : J → R) (π : List J) :
    0 ≤ stepTotalTardiness a b h d π := stepTotalTardinessAux_nonneg a b h d 0 π

/-- Under nonnegative penalties, `stepTotalTardinessAux` is monotone in the initial time `t`. -/
theorem stepTotalTardinessAux_mono_start {a b h d : J → R} {π : List J} (hb : ∀ j ∈ π, 0 ≤ b j) :
    Monotone (fun t ↦ stepTotalTardinessAux a b h d t π) := fun t₁ t₂ ht ↦ by
  dsimp only
  induction π generalizing t₁ t₂ with
  | nil => exact le_rfl
  | cons j js ih =>
    rw [stepTotalTardinessAux_cons, stepTotalTardinessAux_cons]
    have hstep := add_le_add ht (stepProcTime_mono (a := a) (h := h) (hb j List.mem_cons_self) ht)
    exact add_le_add (tardiness_mono (d j) hstep)
      (ih (fun x hx ↦ hb x (List.mem_cons_of_mem j hx)) _ _ hstep)

/-- Zero-due-date collapse: when `d ≡ 0`, `0 ≤ t`, `0 ≤ a`, and `0 ≤ b`, `stepTotalTardinessAux`
coincides with `stepTotalCompletionTimeAux`. -/
theorem stepTotalTardinessAux_zero_eq_stepTotalCompletionTimeAux {a b h : J → R} {t : R}
    {π : List J} (ht : 0 ≤ t) (ha : ∀ j ∈ π, 0 ≤ a j) (hb : ∀ j ∈ π, 0 ≤ b j) :
    stepTotalTardinessAux a b h (fun _ ↦ 0) t π = stepTotalCompletionTimeAux a b h t π := by
  induction π generalizing t with
  | nil => rfl
  | cons j js ih =>
    rw [stepTotalTardinessAux_cons, stepTotalCompletionTimeAux_cons]
    have ht' := add_nonneg ht
      (stepProcTime_nonneg (h := h) (ha j List.mem_cons_self) (hb j List.mem_cons_self) t)
    rw [tardiness_zero_eq_of_nonneg ht',
      ih ht' (fun x hx ↦ ha x (List.mem_cons_of_mem j hx))
        (fun x hx ↦ hb x (List.mem_cons_of_mem j hx))]

/-- Zero-due-date collapse for `stepTotalTardiness`. -/
theorem stepTotalTardiness_zero_eq_stepTotalCompletionTime {a b h : J → R} {π : List J}
    (ha : ∀ j ∈ π, 0 ≤ a j) (hb : ∀ j ∈ π, 0 ≤ b j) :
    stepTotalTardiness a b h (fun _ ↦ 0) π = stepTotalCompletionTime a b h π :=
  stepTotalTardinessAux_zero_eq_stepTotalCompletionTimeAux le_rfl ha hb

end OrderedGroup

end StepTotalTardiness

/-! ### Left-shift dominance and existence of optimal permutations -/

section LeftShiftAndOptimality

variable {J R : Type*}

section MonoidChain
variable [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Left-shift dominance for start times along any feasible start-time chain. -/
theorem stepStartTimesAux_le_of_chain {a b h : J → R} {t : R} {π : List J} {s : J → R}
    (hb : ∀ j ∈ π, 0 ≤ b j) (h0 : ∀ hne : 0 < π.length, t ≤ s π[0])
    (hchain : ∀ (i : ℕ) (hi : i + 1 < π.length),
      s π[i] + stepProcTime a b h π[i] (s π[i]) ≤ s π[i + 1])
    {i : ℕ} (hi : i < π.length) : (stepStartTimesAux a b h t π)[i]'(by simpa) ≤ s π[i] := by
  induction i with
  | zero => rw [getElem_stepStartTimesAux_zero a b h t π hi]; exact h0 hi
  | succ i ih =>
    have hi' : i < π.length := Nat.lt_of_succ_lt hi
    rw [getElem_stepStartTimesAux_succ a b h t π hi,
      getElem_stepCompletionTimesAux_eq a b h t π hi']
    exact (add_le_add (ih hi') (stepProcTime_mono (a := a) (h := h)
      (hb π[i] (List.getElem_mem hi')) (ih hi'))).trans (hchain i hi)

/-- Left-shift dominance for completion times along any feasible start-time chain. -/
theorem stepCompletionTimesAux_le_of_chain {a b h : J → R} {t : R} {π : List J} {s : J → R}
    (hb : ∀ j ∈ π, 0 ≤ b j) (h0 : ∀ hne : 0 < π.length, t ≤ s π[0])
    (hchain : ∀ (i : ℕ) (hi : i + 1 < π.length),
      s π[i] + stepProcTime a b h π[i] (s π[i]) ≤ s π[i + 1])
    {i : ℕ} (hi : i < π.length) :
    (stepCompletionTimesAux a b h t π)[i]'(by simpa) ≤
      s π[i] + stepProcTime a b h π[i] (s π[i]) := by
  rw [getElem_stepCompletionTimesAux_eq a b h t π hi]
  have hs := stepStartTimesAux_le_of_chain hb h0 hchain hi
  exact add_le_add hs (stepProcTime_mono (a := a) (h := h) (hb π[i] (List.getElem_mem hi)) hs)

/-- Left-shift dominance for total completion time along any feasible start-time chain. -/
theorem stepTotalCompletionTimeAux_le_of_chain {a b h : J → R} {t : R} {π : List J} {s : J → R}
    (hb : ∀ j ∈ π, 0 ≤ b j) (h0 : ∀ hne : 0 < π.length, t ≤ s π[0])
    (hchain : ∀ (i : ℕ) (hi : i + 1 < π.length),
      s π[i] + stepProcTime a b h π[i] (s π[i]) ≤ s π[i + 1]) :
    stepTotalCompletionTimeAux a b h t π ≤
      (π.map (fun j ↦ s j + stepProcTime a b h j (s j))).sum := by
  induction π generalizing t with
  | nil => simp
  | cons j js ih =>
    rw [stepTotalCompletionTimeAux_cons, List.map_cons, List.sum_cons]
    have ht0 : t ≤ s j := h0 (Nat.succ_pos _)
    have hc := add_le_add ht0 (stepProcTime_mono (a := a) (h := h) (hb j List.mem_cons_self) ht0)
    exact add_le_add hc (ih (fun x hx ↦ hb x (List.mem_cons_of_mem j hx))
      (fun hne ↦ hc.trans (hchain 0 (Nat.succ_lt_succ hne)))
      (fun i hi ↦ hchain (i + 1) (Nat.succ_lt_succ hi)))
end MonoidChain

private lemma exists_min_of_nonempty_list {α : Type*} [LinearOrder R] (f : α → R) :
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

section GroupChain
variable [AddCommGroup R] [LinearOrder R]

/-- Left-shift dominance for total tardiness along any feasible start-time chain. -/
theorem stepTotalTardinessAux_le_of_chain [IsOrderedAddMonoid R]
    {a b h d : J → R} {t : R} {π : List J} {s : J → R}
    (hb : ∀ j ∈ π, 0 ≤ b j) (h0 : ∀ hne : 0 < π.length, t ≤ s π[0])
    (hchain : ∀ (i : ℕ) (hi : i + 1 < π.length),
      s π[i] + stepProcTime a b h π[i] (s π[i]) ≤ s π[i + 1]) :
    stepTotalTardinessAux a b h d t π ≤
      (π.map (fun j ↦ tardiness (d j) (s j + stepProcTime a b h j (s j)))).sum := by
  induction π generalizing t with
  | nil => simp
  | cons j js ih =>
    rw [stepTotalTardinessAux_cons, List.map_cons, List.sum_cons]
    have ht0 : t ≤ s j := h0 (Nat.succ_pos _)
    have hc := add_le_add ht0 (stepProcTime_mono (a := a) (h := h) (hb j List.mem_cons_self) ht0)
    exact add_le_add (tardiness_mono (d j) hc) (ih (fun x hx ↦ hb x (List.mem_cons_of_mem j hx))
      (fun hne ↦ hc.trans (hchain 0 (Nat.succ_lt_succ hne)))
      (fun i hi ↦ hchain (i + 1) (Nat.succ_lt_succ hi)))

/-- Zero-start left-shift dominance: under `0 ≤ b j`, any non-overlapping start-time chain
starting at `≥ 0` has total tardiness at least `stepTotalTardiness a b h d π`. -/
theorem stepTotalTardiness_le_of_chain [IsOrderedAddMonoid R]
    {a b h d : J → R} {π : List J} {s : J → R}
    (hb : ∀ j ∈ π, 0 ≤ b j) (h0 : ∀ hne : 0 < π.length, (0 : R) ≤ s π[0])
    (hchain : ∀ (i : ℕ) (hi : i + 1 < π.length),
      s π[i] + stepProcTime a b h π[i] (s π[i]) ≤ s π[i + 1]) :
    stepTotalTardiness a b h d π ≤
      (π.map (fun j ↦ tardiness (d j) (s j + stepProcTime a b h j (s j)))).sum :=
  stepTotalTardinessAux_le_of_chain hb h0 hchain

/-- A job sequence `π` minimizes step-deteriorating total tardiness among permutations of `jobs`. -/
def IsMinStepTotalTardiness (a b h d : J → R) (jobs π : List J) : Prop :=
  π.Perm jobs ∧
    ∀ σ : List J, σ.Perm jobs → stepTotalTardiness a b h d π ≤ stepTotalTardiness a b h d σ

lemma isMinStepTotalTardiness_def (a b h d : J → R) (jobs π : List J) :
    IsMinStepTotalTardiness a b h d jobs π = (π.Perm jobs ∧ ∀ σ : List J, σ.Perm jobs →
      stepTotalTardiness a b h d π ≤ stepTotalTardiness a b h d σ) := rfl

@[simp, grind =] lemma isMinStepTotalTardiness_iff {a b h d : J → R} {jobs π : List J} :
    IsMinStepTotalTardiness a b h d jobs π ↔ (π.Perm jobs ∧ ∀ σ : List J, σ.Perm jobs →
      stepTotalTardiness a b h d π ≤ stepTotalTardiness a b h d σ) := Iff.rfl

theorem IsMinStepTotalTardiness.of_perm_of_le {a b h d : J → R} {jobs π π' : List J}
    (hmin : IsMinStepTotalTardiness a b h d jobs π) (hperm : π'.Perm jobs)
    (hle : stepTotalTardiness a b h d π' ≤ stepTotalTardiness a b h d π) :
    IsMinStepTotalTardiness a b h d jobs π' := ⟨hperm, fun σ hσ ↦ hle.trans (hmin.2 σ hσ)⟩

/-- Every finite job list admits a permutation minimizing step-deteriorating total tardiness. -/
theorem exists_isMinStepTotalTardiness (a b h d : J → R) (jobs : List J) :
    ∃ π : List J, IsMinStepTotalTardiness a b h d jobs π := by
  have hne : jobs.permutations ≠ [] :=
    List.ne_nil_of_mem (List.mem_permutations.mpr (List.Perm.refl jobs))
  obtain ⟨π, hπmem, hπmin⟩ := exists_min_of_nonempty_list (stepTotalTardiness a b h d) hne
  exact ⟨π, List.mem_permutations.mp hπmem, fun σ hσ ↦ hπmin σ (List.mem_permutations.mpr hσ)⟩
end GroupChain

end LeftShiftAndOptimality

/-! ### Canonical binary-encoded decision instances and languages -/

section DecisionEncoding

/-- Six-symbol finite alphabet for binary encodings of step-deteriorating scheduling instances. -/
inductive StepDetSymbol
  | bit0 | bit1 | negSign | fieldSep | jobSep | threshSep
deriving DecidableEq, Repr

/-- Explicit equivalence witnessing `Fintype StepDetSymbol`. -/
def stepDetSymbolEquivFin6 : Fin 6 ≃ StepDetSymbol where
  toFun
    | ⟨0, _⟩ => .bit0 | ⟨1, _⟩ => .bit1 | ⟨2, _⟩ => .negSign
    | ⟨3, _⟩ => .fieldSep | ⟨4, _⟩ => .jobSep | ⟨5, _⟩ => .threshSep
  invFun
    | .bit0 => 0 | .bit1 => 1 | .negSign => 2
    | .fieldSep => 3 | .jobSep => 4 | .threshSep => 5
  left_inv | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  right_inv x := by cases x <;> rfl

instance : Fintype StepDetSymbol := Fintype.ofEquiv (Fin 6) stepDetSymbolEquivFin6

/-- Binary encoding of a natural number over `StepDetSymbol` (`0` encoded as `[.bit0]`). -/
def encodeNatBin (n : ℕ) : List StepDetSymbol :=
  if n = 0 then [.bit0] else (Nat.digits 2 n).map (fun d ↦ if d = 0 then .bit0 else .bit1)

lemma encodeNatBin_def (n : ℕ) : encodeNatBin n = if n = 0 then [.bit0]
    else (Nat.digits 2 n).map (fun d ↦ if d = 0 then .bit0 else .bit1) := rfl

@[simp, grind =] lemma encodeNatBin_zero : encodeNatBin 0 = [.bit0] := rfl

theorem mem_encodeNatBin_eq_bit {n : ℕ} {c : StepDetSymbol} (hc : c ∈ encodeNatBin n) :
    c = .bit0 ∨ c = .bit1 := by
  rw [encodeNatBin_def] at hc; split_ifs at hc with h0
  · exact Or.inl (List.mem_singleton.mp hc)
  · rcases List.mem_map.mp hc with ⟨d, _, rfl⟩; split_ifs <;> simp

theorem negSign_notMem_encodeNatBin (n : ℕ) : StepDetSymbol.negSign ∉ encodeNatBin n :=
  fun h ↦ by rcases mem_encodeNatBin_eq_bit h with h' | h' <;> cases h'

theorem fieldSep_notMem_encodeNatBin (n : ℕ) : StepDetSymbol.fieldSep ∉ encodeNatBin n :=
  fun h ↦ by rcases mem_encodeNatBin_eq_bit h with h' | h' <;> cases h'

theorem jobSep_notMem_encodeNatBin (n : ℕ) : StepDetSymbol.jobSep ∉ encodeNatBin n :=
  fun h ↦ by rcases mem_encodeNatBin_eq_bit h with h' | h' <;> cases h'

theorem threshSep_notMem_encodeNatBin (n : ℕ) : StepDetSymbol.threshSep ∉ encodeNatBin n :=
  fun h ↦ by rcases mem_encodeNatBin_eq_bit h with h' | h' <;> cases h'

private lemma encodeNatBin_eq_bit0_iff {n : ℕ} : encodeNatBin n = [.bit0] ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hn; simp only [encodeNatBin_def, hn, ↓reduceIte] at h
  cases hd : Nat.digits 2 n with
  | nil => exact Nat.digits_ne_nil_iff_ne_zero.mpr hn hd
  | cons d ds =>
    rw [hd] at h; simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at h
    have hd_eq : d = 0 := by have h0 := h.1; split_ifs at h0 with hc; exact hc
    have hof := Nat.ofDigits_digits 2 n; rw [hd, hd_eq, h.2] at hof; simp at hof; exact hn hof.symm

private lemma list_map_bit_eq_of_lt_two {l₁ l₂ : List ℕ}
    (h₁ : ∀ d ∈ l₁, d < 2) (h₂ : ∀ d ∈ l₂, d < 2)
    (heq : l₁.map (fun d ↦ if d = 0 then StepDetSymbol.bit0 else .bit1) =
      l₂.map (fun d ↦ if d = 0 then StepDetSymbol.bit0 else .bit1)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons _ _ => simp at heq
  | cons x xs ih => cases l₂ with
    | nil => simp at heq
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at heq
      have hx := h₁ x List.mem_cons_self; have hy := h₂ y List.mem_cons_self
      have hxy : x = y := by have hh := heq.1; split_ifs at hh with hx0 hy0 hy0 <;> omega
      rw [hxy, ih (fun d hd ↦ h₁ d (List.mem_cons_of_mem x hd))
        (fun d hd ↦ h₂ d (List.mem_cons_of_mem y hd)) heq.2]

/-- The binary natural-number encoding `encodeNatBin` is injective. -/
theorem encodeNatBin_injective : Function.Injective encodeNatBin := by
  intro m n heq
  by_cases hm : m = 0
  · subst hm; exact (encodeNatBin_eq_bit0_iff.mp heq.symm).symm
  · by_cases hn : n = 0
    · subst hn; exact encodeNatBin_eq_bit0_iff.mp heq
    · simp only [encodeNatBin_def, hm, hn, ↓reduceIte] at heq
      exact Nat.digits.injective 2 (list_map_bit_eq_of_lt_two
        (fun _ hd ↦ Nat.digits_lt_base (by decide) hd)
        (fun _ hd ↦ Nat.digits_lt_base (by decide) hd) heq)

/-- Signed binary encoding of an integer over `StepDetSymbol`. -/
def encodeIntBin : ℤ → List StepDetSymbol
  | Int.ofNat n => encodeNatBin n
  | Int.negSucc n => .negSign :: encodeNatBin (n + 1)

@[simp, grind =] lemma encodeIntBin_zero : encodeIntBin 0 = [.bit0] := rfl

@[simp, grind =] lemma encodeIntBin_natCast (n : ℕ) : encodeIntBin (n : ℤ) = encodeNatBin n := rfl

@[simp, grind =] lemma encodeIntBin_negSucc (n : ℕ) :
    encodeIntBin (Int.negSucc n) = .negSign :: encodeNatBin (n + 1) := rfl

private theorem notMem_encodeIntBin_of_sep {c : StepDetSymbol} (hneg : c ≠ .negSign)
    (hnat : ∀ n, c ∉ encodeNatBin n) (z : ℤ) : c ∉ encodeIntBin z := by
  cases z with
  | ofNat n => exact hnat n
  | negSucc n => simp only [encodeIntBin_negSucc, List.mem_cons, hneg, false_or]; exact hnat (n + 1)

theorem fieldSep_notMem_encodeIntBin (z : ℤ) : StepDetSymbol.fieldSep ∉ encodeIntBin z :=
  notMem_encodeIntBin_of_sep (by decide) fieldSep_notMem_encodeNatBin z

theorem jobSep_notMem_encodeIntBin (z : ℤ) : StepDetSymbol.jobSep ∉ encodeIntBin z :=
  notMem_encodeIntBin_of_sep (by decide) jobSep_notMem_encodeNatBin z

theorem threshSep_notMem_encodeIntBin (z : ℤ) : StepDetSymbol.threshSep ∉ encodeIntBin z :=
  notMem_encodeIntBin_of_sep (by decide) threshSep_notMem_encodeNatBin z

/-- The signed binary integer encoding `encodeIntBin` is injective. -/
theorem encodeIntBin_injective : Function.Injective encodeIntBin := by
  intro x y heq
  cases x with
  | ofNat m => cases y with
    | ofNat n => exact congrArg Int.ofNat (encodeNatBin_injective heq)
    | negSucc n =>
      dsimp only [encodeIntBin] at heq
      exact (negSign_notMem_encodeNatBin m (heq ▸ List.mem_cons_self)).elim
  | negSucc m => cases y with
    | ofNat n =>
      dsimp only [encodeIntBin] at heq
      exact (negSign_notMem_encodeNatBin n (heq.symm ▸ List.mem_cons_self)).elim
    | negSucc n =>
      simp only [encodeIntBin_negSucc, List.cons.injEq, true_and] at heq
      exact congrArg Int.negSucc (Nat.succ.inj (encodeNatBin_injective heq))

/-- Decision instance for single-machine step-deteriorating total completion time. -/
@[ext] structure StepDetCompletionDecision where
  /-- Job triples `(a_j, b_j, h_j)` (basic time, penalty, threshold). -/
  jobs : List (ℕ × ℕ × ℕ)
  /-- Target upper bound on total completion time. -/
  threshold : ℕ
deriving DecidableEq

/-- Decision instance for single-machine step-deteriorating total tardiness. -/
@[ext] structure StepDetTardinessDecision where
  /-- Job quadruples `(a_j, b_j, h_j, d_j)` (basic time, penalty, threshold, due date). -/
  jobs : List (ℤ × ℤ × ℤ × ℤ)
  /-- Target upper bound on total tardiness. -/
  threshold : ℤ
deriving DecidableEq

/-- Decision language for single-machine step-deteriorating total completion time. -/
def stepDetCompletionLanguage : Set StepDetCompletionDecision :=
  {inst | ∃ π : List (Fin inst.jobs.length), π.Perm (List.finRange inst.jobs.length) ∧
    stepTotalCompletionTime (fun j ↦ (inst.jobs[j]).1) (fun j ↦ (inst.jobs[j]).2.1)
      (fun j ↦ (inst.jobs[j]).2.2) π ≤ inst.threshold}

lemma stepDetCompletionLanguage_def : stepDetCompletionLanguage =
    {inst : StepDetCompletionDecision | ∃ π : List (Fin inst.jobs.length),
      π.Perm (List.finRange inst.jobs.length) ∧
      stepTotalCompletionTime (fun j ↦ (inst.jobs[j]).1) (fun j ↦ (inst.jobs[j]).2.1)
        (fun j ↦ (inst.jobs[j]).2.2) π ≤ inst.threshold} := rfl

@[simp, grind =] lemma mem_stepDetCompletionLanguage_iff {inst : StepDetCompletionDecision} :
    inst ∈ stepDetCompletionLanguage ↔ ∃ π : List (Fin inst.jobs.length),
      π.Perm (List.finRange inst.jobs.length) ∧
      stepTotalCompletionTime (fun j ↦ (inst.jobs[j]).1) (fun j ↦ (inst.jobs[j]).2.1)
        (fun j ↦ (inst.jobs[j]).2.2) π ≤ inst.threshold := Iff.rfl

/-- Decision language for single-machine step-deteriorating total tardiness. -/
def stepDetTardinessLanguage : Set StepDetTardinessDecision :=
  {inst | ∃ π : List (Fin inst.jobs.length), π.Perm (List.finRange inst.jobs.length) ∧
    stepTotalTardiness (fun j ↦ (inst.jobs[j]).1) (fun j ↦ (inst.jobs[j]).2.1)
      (fun j ↦ (inst.jobs[j]).2.2.1) (fun j ↦ (inst.jobs[j]).2.2.2) π ≤ inst.threshold}

lemma stepDetTardinessLanguage_def : stepDetTardinessLanguage =
    {inst : StepDetTardinessDecision | ∃ π : List (Fin inst.jobs.length),
      π.Perm (List.finRange inst.jobs.length) ∧
      stepTotalTardiness (fun j ↦ (inst.jobs[j]).1) (fun j ↦ (inst.jobs[j]).2.1)
        (fun j ↦ (inst.jobs[j]).2.2.1) (fun j ↦ (inst.jobs[j]).2.2.2) π ≤ inst.threshold} := rfl

@[simp, grind =] lemma mem_stepDetTardinessLanguage_iff {inst : StepDetTardinessDecision} :
    inst ∈ stepDetTardinessLanguage ↔ ∃ π : List (Fin inst.jobs.length),
      π.Perm (List.finRange inst.jobs.length) ∧
      stepTotalTardiness (fun j ↦ (inst.jobs[j]).1) (fun j ↦ (inst.jobs[j]).2.1)
        (fun j ↦ (inst.jobs[j]).2.2.1) (fun j ↦ (inst.jobs[j]).2.2.2) π ≤ inst.threshold := Iff.rfl

/-- Canonical binary encoding of `StepDetCompletionDecision` over `StepDetSymbol`. -/
def encodeStepDetCompletion (inst : StepDetCompletionDecision) : List StepDetSymbol :=
  inst.jobs.flatMap (fun t ↦ encodeNatBin t.1 ++ [.fieldSep] ++ encodeNatBin t.2.1 ++
    [.fieldSep] ++ encodeNatBin t.2.2 ++ [.jobSep]) ++ [.threshSep] ++ encodeNatBin inst.threshold

lemma encodeStepDetCompletion_def (inst : StepDetCompletionDecision) :
    encodeStepDetCompletion inst = inst.jobs.flatMap (fun t ↦ encodeNatBin t.1 ++ [.fieldSep] ++
      encodeNatBin t.2.1 ++ [.fieldSep] ++ encodeNatBin t.2.2 ++ [.jobSep]) ++
      [.threshSep] ++ encodeNatBin inst.threshold := rfl

/-- Canonical binary encoding of `StepDetTardinessDecision` over `StepDetSymbol`. -/
def encodeStepDetTardiness (inst : StepDetTardinessDecision) : List StepDetSymbol :=
  inst.jobs.flatMap (fun t ↦ encodeIntBin t.1 ++ [.fieldSep] ++ encodeIntBin t.2.1 ++
    [.fieldSep] ++ encodeIntBin t.2.2.1 ++ [.fieldSep] ++ encodeIntBin t.2.2.2 ++ [.jobSep]) ++
    [.threshSep] ++ encodeIntBin inst.threshold

lemma encodeStepDetTardiness_def (inst : StepDetTardinessDecision) :
    encodeStepDetTardiness inst = inst.jobs.flatMap (fun t ↦ encodeIntBin t.1 ++ [.fieldSep] ++
      encodeIntBin t.2.1 ++ [.fieldSep] ++ encodeIntBin t.2.2.1 ++ [.fieldSep] ++
      encodeIntBin t.2.2.2 ++ [.jobSep]) ++ [.threshSep] ++ encodeIntBin inst.threshold := rfl

private lemma append_cons_eq_iff_of_notMem {α : Type*} {sep : α} {a₁ a₂ b₁ b₂ : List α}
    (h₁ : sep ∉ a₁) (h₂ : sep ∉ a₂) (heq : a₁ ++ sep :: b₁ = a₂ ++ sep :: b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil => cases a₂ with
    | nil => simpa using heq
    | cons _ _ => simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                  exact (h₂ (by simp [heq.1])).elim
  | cons x xs ih => cases a₂ with
    | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
             exact (h₁ (by simp [heq.1])).elim
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨hxy, hbb⟩ := ih (fun m ↦ h₁ (List.mem_cons_of_mem x m))
        (fun m ↦ h₂ (List.mem_cons_of_mem y m)) heq.2
      exact ⟨by rw [heq.1, hxy], hbb⟩

private lemma flatMap_thresh_injective {α γ : Type*} {f : α → List StepDetSymbol}
    {g : γ → List StepDetSymbol} (hjob : ∀ x, StepDetSymbol.jobSep ∉ f x)
    (hth : ∀ x, StepDetSymbol.threshSep ∉ f x) (hf : Function.Injective f)
    (hg : Function.Injective g) {js₁ js₂ : List α} {k₁ k₂ : γ}
    (heq : js₁.flatMap (fun x ↦ f x ++ [.jobSep]) ++ [.threshSep] ++ g k₁ =
      js₂.flatMap (fun x ↦ f x ++ [.jobSep]) ++ [.threshSep] ++ g k₂) :
    js₁ = js₂ ∧ k₁ = k₂ := by
  have hno_th : ∀ l : List α,
      StepDetSymbol.threshSep ∉ l.flatMap (fun x ↦ f x ++ [.jobSep]) := fun l hm ↦ by
    rcases List.mem_flatMap.mp hm with ⟨x, _, hx⟩
    rcases List.mem_append.mp hx with h | h
    · exact hth x h
    · simp at h
  rw [List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append] at heq
  obtain ⟨hjs, hk⟩ := append_cons_eq_iff_of_notMem (hno_th js₁) (hno_th js₂) heq
  refine ⟨?_, hg hk⟩; clear heq hk
  induction js₁ generalizing js₂ with
  | nil => cases js₂ with | nil => rfl | cons _ _ => have := congrArg List.length hjs; simp at this
  | cons x₁ xs₁ ih => cases js₂ with
    | nil => have := congrArg List.length hjs; simp at this
    | cons x₂ xs₂ =>
      rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.singleton_append,
        List.append_assoc, List.singleton_append] at hjs
      obtain ⟨hfx, htail⟩ := append_cons_eq_iff_of_notMem (hjob x₁) (hjob x₂) hjs
      rw [hf hfx, ih htail]

/-- The binary encoding `encodeStepDetCompletion` is injective. -/
theorem encodeStepDetCompletion_injective : Function.Injective encodeStepDetCompletion := by
  let f : ℕ × ℕ × ℕ → List StepDetSymbol := fun t ↦
    encodeNatBin t.1 ++ [.fieldSep] ++ encodeNatBin t.2.1 ++ [.fieldSep] ++ encodeNatBin t.2.2
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ heq
    simp only [f, List.append_assoc, List.singleton_append] at heq
    obtain ⟨ha, r1⟩ := append_cons_eq_iff_of_notMem
      (fieldSep_notMem_encodeNatBin a₁) (fieldSep_notMem_encodeNatBin a₂) heq
    obtain ⟨hb, hh⟩ := append_cons_eq_iff_of_notMem
      (fieldSep_notMem_encodeNatBin b₁) (fieldSep_notMem_encodeNatBin b₂) r1
    rw [encodeNatBin_injective ha, encodeNatBin_injective hb, encodeNatBin_injective hh]
  intro inst₁ inst₂ heq
  have hsep : ∀ s, (∀ n, s ∉ encodeNatBin n) → s ≠ .fieldSep → ∀ t, s ∉ f t := fun s hs hne t m ↦ by
    simp only [f, List.mem_append, List.mem_singleton, hne, or_false] at m
    rcases m with (h | h) | h <;> exact hs _ h
  obtain ⟨hjs, hth⟩ := flatMap_thresh_injective (f := f) (g := encodeNatBin)
    (hsep .jobSep jobSep_notMem_encodeNatBin (by decide))
    (hsep .threshSep threshSep_notMem_encodeNatBin (by decide)) hf_inj encodeNatBin_injective heq
  exact StepDetCompletionDecision.ext hjs hth

/-- The binary encoding `encodeStepDetTardiness` is injective. -/
theorem encodeStepDetTardiness_injective : Function.Injective encodeStepDetTardiness := by
  let f : ℤ × ℤ × ℤ × ℤ → List StepDetSymbol := fun t ↦
    encodeIntBin t.1 ++ [.fieldSep] ++ encodeIntBin t.2.1 ++ [.fieldSep] ++
      encodeIntBin t.2.2.1 ++ [.fieldSep] ++ encodeIntBin t.2.2.2
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁, h₁, d₁⟩ ⟨a₂, b₂, h₂, d₂⟩ heq
    simp only [f, List.append_assoc, List.singleton_append] at heq
    obtain ⟨ha, r1⟩ := append_cons_eq_iff_of_notMem
      (fieldSep_notMem_encodeIntBin a₁) (fieldSep_notMem_encodeIntBin a₂) heq
    obtain ⟨hb, r2⟩ := append_cons_eq_iff_of_notMem
      (fieldSep_notMem_encodeIntBin b₁) (fieldSep_notMem_encodeIntBin b₂) r1
    obtain ⟨hh, hd⟩ := append_cons_eq_iff_of_notMem
      (fieldSep_notMem_encodeIntBin h₁) (fieldSep_notMem_encodeIntBin h₂) r2
    rw [encodeIntBin_injective ha, encodeIntBin_injective hb,
      encodeIntBin_injective hh, encodeIntBin_injective hd]
  intro inst₁ inst₂ heq
  have hsep : ∀ s, (∀ z, s ∉ encodeIntBin z) → s ≠ .fieldSep → ∀ t, s ∉ f t := fun s hs hne t m ↦ by
    simp only [f, List.mem_append, List.mem_singleton, hne, or_false] at m
    rcases m with ((h | h) | h) | h <;> exact hs _ h
  obtain ⟨hjs, hth⟩ := flatMap_thresh_injective (f := f) (g := encodeIntBin)
    (hsep .jobSep jobSep_notMem_encodeIntBin (by decide))
    (hsep .threshSep threshSep_notMem_encodeIntBin (by decide)) hf_inj encodeIntBin_injective heq
  exact StepDetTardinessDecision.ext hjs hth

end DecisionEncoding

/-! ### Non-vacuity and non-tautology witnesses on nontrivial two-job instances -/

section Witnesses

private lemma perm_fin2_cases {σ : List (Fin 2)} (h : σ.Perm [0, 1]) :
    σ = [0, 1] ∨ σ = [1, 0] := by
  match σ, h.length_eq with
  | [a, b], _ =>
    have hab : a ≠ b := by simpa using h.nodup_iff.mpr (by decide)
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact (hab rfl).elim
    | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl rfl | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr rfl

/-- Concrete 2-job yes-instance of `stepDetCompletionLanguage` at threshold `8`. -/
theorem mem_stepDetCompletionLanguage_two_eight :
    (⟨[(2, 4, 1), (3, 1, 1)], 8⟩ : StepDetCompletionDecision) ∈ stepDetCompletionLanguage :=
  ⟨[0, 1], List.Perm.refl _, by decide⟩

/-- Concrete 2-job no-instance of `stepDetCompletionLanguage` at threshold `7`. -/
theorem not_mem_stepDetCompletionLanguage_two_seven :
    (⟨[(2, 4, 1), (3, 1, 1)], 7⟩ : StepDetCompletionDecision) ∉ stepDetCompletionLanguage := by
  rintro ⟨π, hperm, hle⟩; rcases perm_fin2_cases hperm with rfl | rfl <;> simp at hle

/-- The step-deteriorating total-completion-time decision language is nonempty. -/
theorem stepDetCompletionLanguage_ne_empty : stepDetCompletionLanguage ≠ ∅ := fun h ↦ by
  have hm := mem_stepDetCompletionLanguage_two_eight; rw [h] at hm; exact hm

/-- The step-deteriorating total-completion-time decision language is not universal. -/
theorem stepDetCompletionLanguage_ne_univ : stepDetCompletionLanguage ≠ Set.univ := fun h ↦
  not_mem_stepDetCompletionLanguage_two_seven (by rw [h]; trivial)

/-- Concrete 2-job yes-instance of `stepDetTardinessLanguage` at threshold `1`. -/
theorem mem_stepDetTardinessLanguage_two_one :
    (⟨[(2, 4, 1, 3), (3, 1, 1, 5)], 1⟩ : StepDetTardinessDecision) ∈ stepDetTardinessLanguage :=
  ⟨[0, 1], List.Perm.refl _, by decide⟩

/-- Concrete 2-job no-instance of `stepDetTardinessLanguage` at threshold `0`. -/
theorem not_mem_stepDetTardinessLanguage_two_zero :
    (⟨[(2, 4, 1, 3), (3, 1, 1, 5)], 0⟩ : StepDetTardinessDecision) ∉ stepDetTardinessLanguage := by
  rintro ⟨π, hperm, hle⟩; rcases perm_fin2_cases hperm with rfl | rfl <;> simp at hle

/-- The step-deteriorating total-tardiness decision language is nonempty. -/
theorem stepDetTardinessLanguage_ne_empty : stepDetTardinessLanguage ≠ ∅ := fun h ↦ by
  have hm := mem_stepDetTardinessLanguage_two_one; rw [h] at hm; exact hm

/-- The step-deteriorating total-tardiness decision language is not universal. -/
theorem stepDetTardinessLanguage_ne_univ : stepDetTardinessLanguage ≠ Set.univ := fun h ↦
  not_mem_stepDetTardinessLanguage_two_zero (by rw [h]; trivial)

/-- Positive witness for `Scheduling.IsMinStepTotalTardiness` on `Fin 2`. -/
theorem exists_isMinStepTotalTardiness_fin2 :
    ∃ (a b h d : Fin 2 → ℤ) (jobs π : List (Fin 2)), IsMinStepTotalTardiness a b h d jobs π := by
  refine ⟨fun i ↦ if i = 0 then 2 else 3, fun i ↦ if i = 0 then 4 else 1, fun _ ↦ 1,
    fun i ↦ if i = 0 then 3 else 5, [0, 1], [0, 1], List.Perm.refl _, fun σ hσ ↦ ?_⟩
  rcases perm_fin2_cases hσ with rfl | rfl
  · exact le_rfl
  · simp

/-- Negative witness for `Scheduling.IsMinStepTotalTardiness` on `Fin 2`. -/
theorem exists_not_isMinStepTotalTardiness_fin2 :
    ∃ (a b h d : Fin 2 → ℤ) (jobs π : List (Fin 2)),
      π.Perm jobs ∧ ¬ IsMinStepTotalTardiness a b h d jobs π := by
  refine ⟨fun i ↦ if i = 0 then 2 else 3, fun i ↦ if i = 0 then 4 else 1, fun _ ↦ 1,
    fun i ↦ if i = 0 then 3 else 5, [0, 1], [1, 0], List.Perm.swap 0 1 [], fun hmin ↦ ?_⟩
  have hle := hmin.2 [0, 1] (List.Perm.refl _); simp at hle

end Witnesses

end Scheduling
