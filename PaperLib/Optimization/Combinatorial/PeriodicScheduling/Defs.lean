/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Task Families, Modulo-Period Arithmetic, and Assignments

Core definitions and `@[simp]`/`@[ext]` APIs for periodic task families over an arbitrary finite
index type `ι` and real period `T > 0`:

1. **Modulo-period arithmetic (`PaperLib.Optimization.PeriodicScheduling.modPeriod`)**: canonical
   reduction of real timestamps into `[0, T)` with periodicity, shift, and difference identities.
2. **Periodic tasks and transitions (`PaperLib.Optimization.PeriodicScheduling.PeriodicTask`)**:
   $T$-periodic open task intervals `(a_i, b_i)_T` (including wrap-around tasks with `a_i > b_i`),
   durations `c(i) = [b_i - a_i]_T ∈ (0, T)`, pairwise transition times
   `c_{ij} = [a_j - b_i]_T ∈ [0, T)`, and $T$-periodic closed transition intervals `[b_i, a_j]_T`.
3. **Periodic task families (`PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily`)**:
   active task count `activeTaskCount`, system load `systemLoad`, permutation-based periodic
   assignments `σ : Equiv.Perm ι`, total task duration `totalTaskDuration`, transition cost
   `assignmentCost`, active transition count `activeTransitionCount`, worker count `workerCount`,
   and fairness `IsFairAssignment`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Optimization.PeriodicScheduling.modPeriod`
- `PaperLib.Optimization.PeriodicScheduling.PeriodicTask`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTask.duration`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTask.memOpen`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTask.transitionTime`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTask.memClosedTransition`
- `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.activeTaskCount`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.systemLoad`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.totalTaskDuration`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.assignmentCost`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.activeTransitionCount`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.workerCount`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.IsOptimalPAP`,
  `PaperLib.Optimization.PeriodicScheduling.IsFairAssignment`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.IsOptimalFPAP`

## Main results

- `PaperLib.Optimization.PeriodicScheduling.modPeriod_nonneg`,
  `PaperLib.Optimization.PeriodicScheduling.modPeriod_lt`,
  `PaperLib.Optimization.PeriodicScheduling.modPeriod_add_int_mul`,
  `PaperLib.Optimization.PeriodicScheduling.modPeriod_eq_zero_iff`,
  `PaperLib.Optimization.PeriodicScheduling.modPeriod_sub_eq_zero_iff`
- `PaperLib.Optimization.PeriodicScheduling.PeriodicTask.duration_pos`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTask.duration_lt`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTask.memOpen_iff`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTask.memClosedTransition_iff`
- `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.activeTaskCount_le_systemLoad`
- `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.exists_activeTaskCount_eq_systemLoad`
- `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.isOptimalPAP_iff`,
  `PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily.isOptimalFPAP_iff`

## References

- Paolo Serafini and Walter Ukovich, *A Mathematical Model for Periodic Scheduling Problems*,
  SIAM Journal on Discrete Mathematics, 1989, DOI `10.1137/0402049`.
- Amotz Bar-Noy, Randeep Bhatia, Joseph Naor, and Baruch Schieber, *Minimizing Service and
  Operation Costs of Periodic Scheduling*, Mathematics of Operations Research, 2002,
  DOI `10.1287/moor.27.3.518.314`.
- Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Springer, 2014,
  DOI `10.1007/978-3-319-11008-0`.
- George L. Nemhauser and Laurence A. Wolsey, *Integer and Combinatorial Optimization*,
  John Wiley & Sons, 1988, DOI `10.1002/9781118627372`.
-/

public section

open Finset Function

namespace PaperLib.Optimization.PeriodicScheduling

/-! ### 1. Modulo-Period Arithmetic -/

section ModPeriod

/-- Canonical reduction of a real timestamp `x` modulo `T` into `[0, T)`. -/
noncomputable def modPeriod (T x : ℝ) : ℝ :=
  x - T * ⌊x / T⌋

/-- Definitional unfolding of `modPeriod`. -/
lemma modPeriod_def (T x : ℝ) : modPeriod T x = x - T * ⌊x / T⌋ := by rfl

@[simp]
lemma modPeriod_zero_left (x : ℝ) : modPeriod 0 x = x := by
  simp [modPeriod]

lemma modPeriod_nonneg {T : ℝ} (hT : 0 < T) (x : ℝ) : 0 ≤ modPeriod T x := by
  rw [modPeriod_def]
  have hle : (⌊x / T⌋ : ℝ) ≤ x / T := Int.floor_le (x / T)
  have hmul : T * (⌊x / T⌋ : ℝ) ≤ x := by
    have := mul_le_mul_of_nonneg_left hle hT.le
    rwa [mul_div_cancel₀ _ hT.ne'] at this
  linarith

lemma modPeriod_lt {T : ℝ} (hT : 0 < T) (x : ℝ) : modPeriod T x < T := by
  rw [modPeriod_def]
  have hlt : x / T < (⌊x / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / T)
  have hmul : x < T * ((⌊x / T⌋ : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_left hlt hT
    rwa [mul_div_cancel₀ _ hT.ne'] at this
  linarith

lemma mem_Ico_modPeriod {T : ℝ} (hT : 0 < T) (x : ℝ) : modPeriod T x ∈ Set.Ico 0 T :=
  ⟨modPeriod_nonneg hT x, modPeriod_lt hT x⟩

lemma modPeriod_eq_self {T x : ℝ} (hx0 : 0 ≤ x) (hxT : x < T) : modPeriod T x = x := by
  have hT : 0 < T := lt_of_le_of_lt hx0 hxT
  have hfl : ⌊x / T⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx0 hT.le, (div_lt_one hT).mpr hxT⟩
  simp [modPeriod, hfl]

@[simp]
lemma modPeriod_add_int_mul {T : ℝ} (hT : 0 < T) (x : ℝ) (k : ℤ) :
    modPeriod T (x + k * T) = modPeriod T x := by
  rw [modPeriod_def, modPeriod_def]
  have hdiv : (x + (k : ℝ) * T) / T = x / T + (k : ℝ) := by
    rw [add_div, mul_div_cancel_right₀ _ hT.ne']
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

@[simp]
lemma modPeriod_int_mul_add {T : ℝ} (hT : 0 < T) (k : ℤ) (x : ℝ) :
    modPeriod T (k * T + x) = modPeriod T x := by
  rw [add_comm, modPeriod_add_int_mul hT]

@[simp]
lemma modPeriod_sub_int_mul {T : ℝ} (hT : 0 < T) (x : ℝ) (k : ℤ) :
    modPeriod T (x - k * T) = modPeriod T x := by
  have h : x - (k : ℝ) * T = x + ((-k : ℤ) : ℝ) * T := by push_cast; ring
  rw [h, modPeriod_add_int_mul hT]

@[simp]
lemma modPeriod_add_nat_mul {T : ℝ} (hT : 0 < T) (x : ℝ) (k : ℕ) :
    modPeriod T (x + k * T) = modPeriod T x := by
  simpa using modPeriod_add_int_mul hT x (k : ℤ)

@[simp]
lemma modPeriod_sub_nat_mul {T : ℝ} (hT : 0 < T) (x : ℝ) (k : ℕ) :
    modPeriod T (x - k * T) = modPeriod T x := by
  simpa using modPeriod_sub_int_mul hT x (k : ℤ)

@[simp]
lemma modPeriod_self {T : ℝ} (hT : 0 < T) : modPeriod T T = 0 := by
  have h : modPeriod T (((1 : ℤ) : ℝ) * T + 0) = modPeriod T 0 :=
    modPeriod_int_mul_add hT 1 0
  have h1 : ((1 : ℤ) : ℝ) * T + 0 = T := by ring
  rw [h1] at h
  simpa [modPeriod] using h

@[simp]
lemma modPeriod_zero_right (T : ℝ) : modPeriod T 0 = 0 := by
  simp [modPeriod]

@[simp]
lemma modPeriod_modPeriod {T : ℝ} (hT : 0 < T) (x : ℝ) :
    modPeriod T (modPeriod T x) = modPeriod T x :=
  modPeriod_eq_self (modPeriod_nonneg hT x) (modPeriod_lt hT x)

lemma modPeriod_eq_add_of_neg {T x : ℝ} (hT : 0 < T) (hx1 : -T ≤ x) (hx2 : x < 0) :
    modPeriod T x = x + T := by
  have h1 : x + T = x + ((1 : ℤ) : ℝ) * T := by ring
  rw [← modPeriod_add_int_mul hT x 1, ← h1]
  exact modPeriod_eq_self (by linarith) (by linarith)

lemma modPeriod_eq_sub_of_le {T x : ℝ} (hT : 0 < T) (hx1 : T ≤ x) (hx2 : x < 2 * T) :
    modPeriod T x = x - T := by
  have h1 : x - T = x - ((1 : ℤ) : ℝ) * T := by ring
  rw [← modPeriod_sub_int_mul hT x 1, ← h1]
  exact modPeriod_eq_self (by linarith) (by linarith)

lemma modPeriod_sub_modPeriod_left {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    modPeriod T (modPeriod T x - y) = modPeriod T (x - y) := by
  rw [modPeriod_def T x]
  have h : x - T * ↑⌊x / T⌋ - y = (x - y) - (⌊x / T⌋ : ℝ) * T := by ring
  rw [h, modPeriod_sub_int_mul hT]

lemma modPeriod_sub_modPeriod_right {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    modPeriod T (x - modPeriod T y) = modPeriod T (x - y) := by
  rw [modPeriod_def T y]
  have h : x - (y - T * ↑⌊y / T⌋) = (x - y) + (⌊y / T⌋ : ℝ) * T := by ring
  rw [h, modPeriod_add_int_mul hT]

lemma modPeriod_add_modPeriod_left {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    modPeriod T (modPeriod T x + y) = modPeriod T (x + y) := by
  rw [modPeriod_def T x]
  have h : x - T * ↑⌊x / T⌋ + y = (x + y) - (⌊x / T⌋ : ℝ) * T := by ring
  rw [h, modPeriod_sub_int_mul hT]

lemma modPeriod_add_modPeriod_right {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    modPeriod T (x + modPeriod T y) = modPeriod T (x + y) := by
  rw [add_comm, modPeriod_add_modPeriod_left hT, add_comm]

lemma modPeriod_eq_zero_iff {T : ℝ} (hT : 0 < T) (x : ℝ) :
    modPeriod T x = 0 ↔ ∃ k : ℤ, x = k * T := by
  constructor
  · intro h
    refine ⟨⌊x / T⌋, ?_⟩
    rw [modPeriod_def, sub_eq_zero] at h
    linarith
  · rintro ⟨k, rfl⟩
    simpa using modPeriod_int_mul_add hT k 0

lemma modPeriod_sub_eq_zero_iff {T x y : ℝ} (hT : 0 < T)
    (hx0 : 0 ≤ x) (hxT : x < T) (hy0 : 0 ≤ y) (hyT : y < T) :
    modPeriod T (x - y) = 0 ↔ x = y := by
  rw [modPeriod_eq_zero_iff hT]
  constructor
  · rintro ⟨k, hk⟩
    have hlt1 : -T < x - y := by linarith
    have hlt2 : x - y < T := by linarith
    rw [hk] at hlt1 hlt2
    have hk1 : -1 < k := by
      by_contra h
      push Not at h
      have hle : (k : ℝ) * T ≤ ((-1 : ℤ) : ℝ) * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) hT.le
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hle
      linarith
    have hk2 : k < 1 := by
      by_contra h
      push Not at h
      have hle : ((1 : ℤ) : ℝ) * T ≤ (k : ℝ) * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) hT.le
      simp only [Int.cast_one, one_mul] at hle
      linarith
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  · rintro rfl
    exact ⟨0, by ring⟩

end ModPeriod

/-! ### 2. Periodic Tasks and Transitions -/

section PeriodicTask

/-- A $T$-periodic open-interval task `(startTime, endTime)` with endpoints in `[0, T)` and
positive duration (`startTime ≠ endTime`). Wrap-around tasks (`startTime > endTime`) are
permitted. -/
@[ext]
structure PeriodicTask (T : ℝ) where
  /-- Start time `a_i ∈ [0, T)`. -/
  startTime : ℝ
  /-- End time `b_i ∈ [0, T)`. -/
  endTime : ℝ
  /-- Nonnegativity of start time. -/
  startTime_nonneg : 0 ≤ startTime
  /-- Upper bound `startTime < T`. -/
  startTime_lt : startTime < T
  /-- Nonnegativity of end time. -/
  endTime_nonneg : 0 ≤ endTime
  /-- Upper bound `endTime < T`. -/
  endTime_lt : endTime < T
  /-- Non-degeneracy: start and end times are distinct modulo `T`. -/
  ne_endTime : startTime ≠ endTime

variable {T : ℝ}

lemma PeriodicTask.period_pos (τ : PeriodicTask T) : 0 < T :=
  lt_of_le_of_lt τ.startTime_nonneg τ.startTime_lt

/-- Duration `c(τ) = [b - a]_T ∈ (0, T)` of a periodic task `τ`. -/
noncomputable def PeriodicTask.duration (τ : PeriodicTask T) : ℝ :=
  modPeriod T (τ.endTime - τ.startTime)

/-- Definitional unfolding of `PeriodicTask.duration`. -/
lemma PeriodicTask.duration_def (τ : PeriodicTask T) :
    τ.duration = modPeriod T (τ.endTime - τ.startTime) := by rfl

lemma PeriodicTask.duration_eq_sub_of_lt (τ : PeriodicTask T) (h : τ.startTime < τ.endTime) :
    τ.duration = τ.endTime - τ.startTime :=
  modPeriod_eq_self (sub_nonneg.mpr h.le) (by linarith [τ.startTime_nonneg, τ.endTime_lt])

lemma PeriodicTask.duration_eq_sub_add_of_gt (τ : PeriodicTask T) (h : τ.endTime < τ.startTime) :
    τ.duration = τ.endTime - τ.startTime + T :=
  modPeriod_eq_add_of_neg τ.period_pos
    (by linarith [τ.endTime_nonneg, τ.startTime_lt]) (sub_neg.mpr h)

lemma PeriodicTask.duration_pos (τ : PeriodicTask T) : 0 < τ.duration := by
  rcases lt_trichotomy τ.startTime τ.endTime with h | h | h
  · rw [τ.duration_eq_sub_of_lt h]; linarith
  · exact absurd h τ.ne_endTime
  · rw [τ.duration_eq_sub_add_of_gt h]; linarith [τ.endTime_nonneg, τ.startTime_lt]

lemma PeriodicTask.duration_lt (τ : PeriodicTask T) : τ.duration < T :=
  modPeriod_lt τ.period_pos _

/-- Membership of timestamp `t` in the $T$-periodic open interval `(a_i, b_i)_T`. -/
def PeriodicTask.memOpen (τ : PeriodicTask T) (t : ℝ) : Prop :=
  0 < modPeriod T (t - τ.startTime) ∧ modPeriod T (t - τ.startTime) < τ.duration

/-- Definitional unfolding of `PeriodicTask.memOpen`. -/
lemma PeriodicTask.memOpen_def (τ : PeriodicTask T) (t : ℝ) :
    τ.memOpen t = (0 < modPeriod T (t - τ.startTime) ∧
      modPeriod T (t - τ.startTime) < τ.duration) := by rfl

@[grind =]
lemma PeriodicTask.memOpen_iff (τ : PeriodicTask T) (t : ℝ) :
    τ.memOpen t ↔ 0 < modPeriod T (t - τ.startTime) ∧
      modPeriod T (t - τ.startTime) < τ.duration := by rfl

@[simp]
lemma PeriodicTask.memOpen_add_int_mul (τ : PeriodicTask T) (t : ℝ) (k : ℤ) :
    τ.memOpen (t + k * T) ↔ τ.memOpen t := by
  have h : t + (k : ℝ) * T - τ.startTime = (t - τ.startTime) + (k : ℝ) * T := by ring
  simp only [PeriodicTask.memOpen_iff, h, modPeriod_add_int_mul τ.period_pos]

@[simp]
lemma PeriodicTask.memOpen_modPeriod (τ : PeriodicTask T) (t : ℝ) :
    τ.memOpen (modPeriod T t) ↔ τ.memOpen t := by
  simp only [PeriodicTask.memOpen_iff, modPeriod_sub_modPeriod_left τ.period_pos]

lemma PeriodicTask.not_memOpen_startTime (τ : PeriodicTask T) : ¬ τ.memOpen τ.startTime := by
  simp [PeriodicTask.memOpen_iff]

lemma PeriodicTask.not_memOpen_endTime (τ : PeriodicTask T) : ¬ τ.memOpen τ.endTime := by
  simp [PeriodicTask.memOpen_iff, PeriodicTask.duration_def]

lemma PeriodicTask.memOpen_iff_of_lt (τ : PeriodicTask T) (h : τ.startTime < τ.endTime)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    τ.memOpen t ↔ τ.startTime < t ∧ t < τ.endTime := by
  rw [τ.memOpen_iff, τ.duration_eq_sub_of_lt h]
  by_cases hst : τ.startTime ≤ t
  · rw [modPeriod_eq_self (sub_nonneg.mpr hst) (by linarith [τ.startTime_nonneg])]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · push Not at hst
    rw [modPeriod_eq_add_of_neg τ.period_pos
      (by linarith [τ.startTime_lt]) (sub_neg.mpr hst)]
    constructor
    · rintro ⟨_, h2⟩; exfalso; linarith [τ.endTime_lt]
    · rintro ⟨h1, _⟩; exfalso; linarith

lemma PeriodicTask.memOpen_iff_of_gt (τ : PeriodicTask T) (h : τ.endTime < τ.startTime)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    τ.memOpen t ↔ t < τ.endTime ∨ τ.startTime < t := by
  rw [τ.memOpen_iff, τ.duration_eq_sub_add_of_gt h]
  by_cases hst : τ.startTime ≤ t
  · rw [modPeriod_eq_self (sub_nonneg.mpr hst) (by linarith [τ.startTime_nonneg])]
    constructor
    · rintro ⟨h1, _⟩; exact Or.inr (by linarith)
    · rintro (h1 | h1)
      · exfalso; linarith
      · exact ⟨by linarith, by linarith [τ.endTime_nonneg]⟩
  · push Not at hst
    rw [modPeriod_eq_add_of_neg τ.period_pos
      (by linarith [τ.startTime_lt]) (sub_neg.mpr hst)]
    constructor
    · rintro ⟨_, h2⟩; exact Or.inl (by linarith)
    · rintro (h1 | h1)
      · exact ⟨by linarith [τ.startTime_lt], by linarith⟩
      · exfalso; linarith

/-- Transition duration `c_{τ₁, τ₂} = [a₂ - b₁]_T ∈ [0, T)` from `τ₁` to `τ₂`. -/
noncomputable def PeriodicTask.transitionTime (τ₁ τ₂ : PeriodicTask T) : ℝ :=
  modPeriod T (τ₂.startTime - τ₁.endTime)

/-- Definitional unfolding of `PeriodicTask.transitionTime`. -/
lemma PeriodicTask.transitionTime_def (τ₁ τ₂ : PeriodicTask T) :
    τ₁.transitionTime τ₂ = modPeriod T (τ₂.startTime - τ₁.endTime) := by rfl

lemma PeriodicTask.transitionTime_nonneg (τ₁ τ₂ : PeriodicTask T) :
    0 ≤ τ₁.transitionTime τ₂ :=
  modPeriod_nonneg τ₁.period_pos _

lemma PeriodicTask.transitionTime_lt (τ₁ τ₂ : PeriodicTask T) :
    τ₁.transitionTime τ₂ < T :=
  modPeriod_lt τ₁.period_pos _

lemma PeriodicTask.transitionTime_eq_sub_of_le (τ₁ τ₂ : PeriodicTask T)
    (h : τ₁.endTime ≤ τ₂.startTime) :
    τ₁.transitionTime τ₂ = τ₂.startTime - τ₁.endTime :=
  modPeriod_eq_self (sub_nonneg.mpr h) (by linarith [τ₁.endTime_nonneg, τ₂.startTime_lt])

lemma PeriodicTask.transitionTime_eq_sub_add_of_gt (τ₁ τ₂ : PeriodicTask T)
    (h : τ₂.startTime < τ₁.endTime) :
    τ₁.transitionTime τ₂ = τ₂.startTime - τ₁.endTime + T :=
  modPeriod_eq_add_of_neg τ₁.period_pos
    (by linarith [τ₂.startTime_nonneg, τ₁.endTime_lt]) (sub_neg.mpr h)

/-- Membership of timestamp `t` in the $T$-periodic closed transition interval `[b₁, a₂]_T`. -/
def PeriodicTask.memClosedTransition (τ₁ τ₂ : PeriodicTask T) (t : ℝ) : Prop :=
  modPeriod T (t - τ₁.endTime) ≤ τ₁.transitionTime τ₂

/-- Definitional unfolding of `PeriodicTask.memClosedTransition`. -/
lemma PeriodicTask.memClosedTransition_def (τ₁ τ₂ : PeriodicTask T) (t : ℝ) :
    τ₁.memClosedTransition τ₂ t =
      (modPeriod T (t - τ₁.endTime) ≤ τ₁.transitionTime τ₂) := by rfl

@[grind =]
lemma PeriodicTask.memClosedTransition_iff (τ₁ τ₂ : PeriodicTask T) (t : ℝ) :
    τ₁.memClosedTransition τ₂ t ↔
      modPeriod T (t - τ₁.endTime) ≤ τ₁.transitionTime τ₂ := by rfl

@[simp]
lemma PeriodicTask.memClosedTransition_add_int_mul (τ₁ τ₂ : PeriodicTask T) (t : ℝ) (k : ℤ) :
    τ₁.memClosedTransition τ₂ (t + k * T) ↔ τ₁.memClosedTransition τ₂ t := by
  have h : t + (k : ℝ) * T - τ₁.endTime = (t - τ₁.endTime) + (k : ℝ) * T := by ring
  simp only [PeriodicTask.memClosedTransition_iff, h, modPeriod_add_int_mul τ₁.period_pos]

@[simp]
lemma PeriodicTask.memClosedTransition_modPeriod (τ₁ τ₂ : PeriodicTask T) (t : ℝ) :
    τ₁.memClosedTransition τ₂ (modPeriod T t) ↔ τ₁.memClosedTransition τ₂ t := by
  simp only [PeriodicTask.memClosedTransition_iff, modPeriod_sub_modPeriod_left τ₁.period_pos]

@[simp]
lemma PeriodicTask.memClosedTransition_endTime (τ₁ τ₂ : PeriodicTask T) :
    τ₁.memClosedTransition τ₂ τ₁.endTime := by
  simp [PeriodicTask.memClosedTransition_iff, τ₁.transitionTime_nonneg τ₂]

@[simp]
lemma PeriodicTask.memClosedTransition_startTime (τ₁ τ₂ : PeriodicTask T) :
    τ₁.memClosedTransition τ₂ τ₂.startTime := by
  simp [PeriodicTask.memClosedTransition_iff, PeriodicTask.transitionTime_def]

lemma PeriodicTask.memClosedTransition_iff_of_le (τ₁ τ₂ : PeriodicTask T)
    (h : τ₁.endTime ≤ τ₂.startTime) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    τ₁.memClosedTransition τ₂ t ↔ τ₁.endTime ≤ t ∧ t ≤ τ₂.startTime := by
  rw [τ₁.memClosedTransition_iff, τ₁.transitionTime_eq_sub_of_le τ₂ h]
  by_cases hbt : τ₁.endTime ≤ t
  · rw [modPeriod_eq_self (sub_nonneg.mpr hbt) (by linarith [τ₁.endTime_nonneg])]
    exact ⟨fun _ ↦ ⟨hbt, by linarith⟩, fun ⟨_, _⟩ ↦ by linarith⟩
  · push Not at hbt
    rw [modPeriod_eq_add_of_neg τ₁.period_pos
      (by linarith [τ₁.endTime_lt]) (sub_neg.mpr hbt)]
    constructor
    · intro hle; exfalso; linarith [τ₂.startTime_lt]
    · rintro ⟨h1, _⟩; exfalso; linarith

lemma PeriodicTask.memClosedTransition_iff_of_gt (τ₁ τ₂ : PeriodicTask T)
    (h : τ₂.startTime < τ₁.endTime) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    τ₁.memClosedTransition τ₂ t ↔ t ≤ τ₂.startTime ∨ τ₁.endTime ≤ t := by
  rw [τ₁.memClosedTransition_iff, τ₁.transitionTime_eq_sub_add_of_gt τ₂ h]
  by_cases hbt : τ₁.endTime ≤ t
  · rw [modPeriod_eq_self (sub_nonneg.mpr hbt) (by linarith [τ₁.endTime_nonneg])]
    exact ⟨fun _ ↦ Or.inr hbt, fun _ ↦ by linarith [τ₂.startTime_nonneg]⟩
  · push Not at hbt
    rw [modPeriod_eq_add_of_neg τ₁.period_pos
      (by linarith [τ₁.endTime_lt]) (sub_neg.mpr hbt)]
    constructor
    · intro hle; exact Or.inl (by linarith)
    · rintro (hle | hle)
      · linarith
      · exfalso; linarith

end PeriodicTask

/-! ### 3. Periodic Task Families and Assignments -/

section PeriodicTaskFamily

/-- A periodic task family consists of a positive period `T` and a family of `T`-periodic open
tasks indexed by `ι`. -/
@[ext]
structure PeriodicTaskFamily (ι : Type*) where
  /-- Schedule period `T > 0`. -/
  period : ℝ
  /-- Positivity of the period. -/
  period_pos : 0 < period
  /-- Task specification for each index `i : ι`. -/
  task : ι → PeriodicTask period

/-- A permutation `σ` is a fair (single-cycle Hamiltonian) periodic assignment if every task can
reach every other task by iterating `σ`. -/
def IsFairAssignment {ι : Type*} (σ : Equiv.Perm ι) : Prop :=
  ∀ x y : ι, ∃ k : ℕ, (σ ^ k) x = y

/-- Definitional unfolding of `IsFairAssignment`. -/
lemma isFairAssignment_def {ι : Type*} (σ : Equiv.Perm ι) :
    IsFairAssignment σ = ∀ x y : ι, ∃ k : ℕ, (σ ^ k) x = y := by rfl

@[grind =]
lemma isFairAssignment_iff {ι : Type*} (σ : Equiv.Perm ι) :
    IsFairAssignment σ ↔ ∀ x y : ι, ∃ k : ℕ, (σ ^ k) x = y := by rfl

private lemma permCongr_pow {ι ι' : Type*} (e : ι ≃ ι') (σ : Equiv.Perm ι) (k : ℕ) :
    (e.permCongr σ) ^ k = e.permCongr (σ ^ k) := by
  ext x
  induction k generalizing x with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

@[simp]
lemma isFairAssignment_congr {ι ι' : Type*} (e : ι ≃ ι') (σ : Equiv.Perm ι) :
    IsFairAssignment (e.permCongr σ) ↔ IsFairAssignment σ := by
  simp only [isFairAssignment_iff]
  constructor
  · intro h x y
    obtain ⟨k, hk⟩ := h (e x) (e y)
    refine ⟨k, e.injective ?_⟩
    simpa [permCongr_pow] using hk
  · intro h x' y'
    obtain ⟨k, hk⟩ := h (e.symm x') (e.symm y')
    refine ⟨k, ?_⟩
    simp [permCongr_pow, hk]

lemma isFairAssignment_of_subsingleton {ι : Type*} [Subsingleton ι] (σ : Equiv.Perm ι) :
    IsFairAssignment σ :=
  fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩

variable {ι : Type*} [Fintype ι]

namespace PeriodicTaskFamily

/-- Number of active tasks intersecting time `t`. -/
noncomputable def activeTaskCount (fam : PeriodicTaskFamily ι) (t : ℝ) : ℕ := by
  classical
  exact #{i : ι | (fam.task i).memOpen t}

/-- Definitional unfolding of `activeTaskCount`. -/
lemma activeTaskCount_def (fam : PeriodicTaskFamily ι) (t : ℝ) :
    fam.activeTaskCount t =
      @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).memOpen t)
        (Classical.decPred _) Finset.univ) := by rfl

lemma activeTaskCount_eq_sum (fam : PeriodicTaskFamily ι) (t : ℝ) :
    (fam.activeTaskCount t : ℝ) =
      ∑ i : ι, @ite ℝ ((fam.task i).memOpen t) (Classical.propDecidable _) 1 0 := by
  classical
  rw [activeTaskCount_def, Finset.card_filter]
  push_cast
  simp

@[simp]
lemma activeTaskCount_add_int_mul (fam : PeriodicTaskFamily ι) (t : ℝ) (k : ℤ) :
    fam.activeTaskCount (t + k * fam.period) = fam.activeTaskCount t := by
  classical
  simp only [activeTaskCount_def, PeriodicTask.memOpen_add_int_mul]

@[simp]
lemma activeTaskCount_modPeriod (fam : PeriodicTaskFamily ι) (t : ℝ) :
    fam.activeTaskCount (modPeriod fam.period t) = fam.activeTaskCount t := by
  classical
  simp only [activeTaskCount_def, PeriodicTask.memOpen_modPeriod]

lemma activeTaskCount_le_card (fam : PeriodicTaskFamily ι) (t : ℝ) :
    fam.activeTaskCount t ≤ Fintype.card ι := by
  classical
  rw [activeTaskCount_def]
  exact Finset.card_filter_le _ _

/-- Peak simultaneous task load `L = max_{t ∈ [0, T)} I(t)`. -/
noncomputable def systemLoad (fam : PeriodicTaskFamily ι) : ℕ :=
  sSup (Set.range fam.activeTaskCount)

/-- Definitional unfolding of `systemLoad`. -/
lemma systemLoad_def (fam : PeriodicTaskFamily ι) :
    fam.systemLoad = sSup (Set.range fam.activeTaskCount) := by rfl

lemma bddAbove_range_activeTaskCount (fam : PeriodicTaskFamily ι) :
    BddAbove (Set.range fam.activeTaskCount) :=
  ⟨Fintype.card ι, fun _ ⟨t, ht⟩ ↦ ht ▸ fam.activeTaskCount_le_card t⟩

lemma activeTaskCount_le_systemLoad (fam : PeriodicTaskFamily ι) (t : ℝ) :
    fam.activeTaskCount t ≤ fam.systemLoad :=
  le_csSup fam.bddAbove_range_activeTaskCount ⟨t, rfl⟩

lemma exists_activeTaskCount_eq_systemLoad (fam : PeriodicTaskFamily ι) :
    ∃ t ∈ Set.Ico 0 fam.period, fam.activeTaskCount t = fam.systemLoad := by
  have hne : (Set.range fam.activeTaskCount).Nonempty := ⟨fam.activeTaskCount 0, 0, rfl⟩
  obtain ⟨t, ht⟩ := Nat.sSup_mem hne fam.bddAbove_range_activeTaskCount
  refine ⟨modPeriod fam.period t, mem_Ico_modPeriod fam.period_pos t, ?_⟩
  rw [fam.activeTaskCount_modPeriod, ht, systemLoad_def]

/-- Total task duration `c(I) = ∑ i, c(i)`. -/
noncomputable def totalTaskDuration (fam : PeriodicTaskFamily ι) : ℝ :=
  ∑ i : ι, (fam.task i).duration

/-- Definitional unfolding of `totalTaskDuration`. -/
lemma totalTaskDuration_def (fam : PeriodicTaskFamily ι) :
    fam.totalTaskDuration = ∑ i : ι, (fam.task i).duration := by rfl

/-- Total transition duration `c(σ) = ∑ i, c_{i, σ i}` of a periodic assignment `σ`. -/
noncomputable def assignmentCost (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) : ℝ :=
  ∑ i : ι, (fam.task i).transitionTime (fam.task (σ i))

/-- Definitional unfolding of `assignmentCost`. -/
lemma assignmentCost_def (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) :
    fam.assignmentCost σ = ∑ i : ι, (fam.task i).transitionTime (fam.task (σ i)) := by rfl

lemma assignmentCost_nonneg (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) :
    0 ≤ fam.assignmentCost σ :=
  Finset.sum_nonneg fun i _ ↦ (fam.task i).transitionTime_nonneg (fam.task (σ i))

/-- Number of active transition arcs `[b_i, a_{σ i}]_T` intersecting time `t`. -/
noncomputable def activeTransitionCount (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι)
    (t : ℝ) : ℕ := by
  classical
  exact #{i : ι | (fam.task i).memClosedTransition (fam.task (σ i)) t}

/-- Definitional unfolding of `activeTransitionCount`. -/
lemma activeTransitionCount_def (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) (t : ℝ) :
    fam.activeTransitionCount σ t =
      @Finset.card ι (@Finset.filter ι
        (fun i ↦ (fam.task i).memClosedTransition (fam.task (σ i)) t)
        (Classical.decPred _) Finset.univ) := by rfl

lemma activeTransitionCount_eq_sum (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) (t : ℝ) :
    (fam.activeTransitionCount σ t : ℝ) =
      ∑ i : ι, @ite ℝ ((fam.task i).memClosedTransition (fam.task (σ i)) t)
        (Classical.propDecidable _) 1 0 := by
  classical
  rw [activeTransitionCount_def, Finset.card_filter]
  push_cast
  simp

@[simp]
lemma activeTransitionCount_add_int_mul (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι)
    (t : ℝ) (k : ℤ) :
    fam.activeTransitionCount σ (t + k * fam.period) = fam.activeTransitionCount σ t := by
  classical
  simp only [activeTransitionCount_def, PeriodicTask.memClosedTransition_add_int_mul]

@[simp]
lemma activeTransitionCount_modPeriod (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) (t : ℝ) :
    fam.activeTransitionCount σ (modPeriod fam.period t) = fam.activeTransitionCount σ t := by
  classical
  simp only [activeTransitionCount_def, PeriodicTask.memClosedTransition_modPeriod]

/-- Number of workers required to operate periodic assignment `σ`. -/
noncomputable def workerCount (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) : ℕ :=
  fam.activeTaskCount 0 + fam.activeTransitionCount σ 0

/-- Definitional unfolding of `workerCount`. -/
lemma workerCount_def (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) :
    fam.workerCount σ = fam.activeTaskCount 0 + fam.activeTransitionCount σ 0 := by rfl

/-- A periodic assignment `σ` is optimal for PAP if it minimizes total transition cost. -/
def IsOptimalPAP (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) : Prop :=
  ∀ τ : Equiv.Perm ι, fam.assignmentCost σ ≤ fam.assignmentCost τ

/-- Definitional unfolding of `PeriodicTaskFamily.IsOptimalPAP`. -/
lemma isOptimalPAP_def (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) :
    fam.IsOptimalPAP σ = ∀ τ : Equiv.Perm ι, fam.assignmentCost σ ≤ fam.assignmentCost τ := by rfl

@[grind =]
lemma isOptimalPAP_iff (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) :
    fam.IsOptimalPAP σ ↔ ∀ τ : Equiv.Perm ι, fam.assignmentCost σ ≤ fam.assignmentCost τ := by rfl

/-- A periodic assignment `σ` is optimal for FPAP if it is fair and minimizes total transition cost
among all fair assignments. -/
def IsOptimalFPAP (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) : Prop :=
  IsFairAssignment σ ∧ ∀ τ : Equiv.Perm ι, IsFairAssignment τ →
    fam.assignmentCost σ ≤ fam.assignmentCost τ

/-- Definitional unfolding of `PeriodicTaskFamily.IsOptimalFPAP`. -/
lemma isOptimalFPAP_def (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) :
    fam.IsOptimalFPAP σ = (IsFairAssignment σ ∧
      ∀ τ : Equiv.Perm ι, IsFairAssignment τ →
        fam.assignmentCost σ ≤ fam.assignmentCost τ) := by rfl

@[grind =]
lemma isOptimalFPAP_iff (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) :
    fam.IsOptimalFPAP σ ↔ IsFairAssignment σ ∧
      ∀ τ : Equiv.Perm ι, IsFairAssignment τ →
        fam.assignmentCost σ ≤ fam.assignmentCost τ := by rfl

end PeriodicTaskFamily

end PeriodicTaskFamily

end PaperLib.Optimization.PeriodicScheduling
