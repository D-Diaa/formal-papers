module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identical Parallel Machine Makespan Scheduling

Foundational theory for deterministic non-preemptive scheduling on `m` identical parallel machines
($P_m \parallel C_{\max}$): machine load vectors, parallel makespan, optimal parallel makespan,
fiber nonemptiness of optimal assignments (existential for arbitrary `m`, universal for `m = 2`
under strictly positive durations, and sharp at `m = 3`), the two-machine binary indicator bridge,
Graham's deterministic minimum-load list scheduling algorithm, coordinatewise monotonicity of sorted
machine loads along list schedules, Graham's non-idling and `(2 - 1 / m)` bounds, and exact
list-scheduling realizability of `optParallelMakespan`.

## Main declarations

- **Machine loads and parallel makespan**: `Scheduling.machineLoad`, `Scheduling.parallelMakespan`,
  `Scheduling.sum_machineLoad_eq_sum`, `Scheduling.machineLoad_mono`, `Scheduling.machineLoad_smul`,
  `Scheduling.le_machineLoad_of_nonneg`, `Scheduling.machineLoad_le_parallelMakespan`,
  `Scheduling.parallelMakespan_le_iff`, `Scheduling.exists_machineLoad_eq_parallelMakespan`,
  `Scheduling.sum_le_nsmul_parallelMakespan`, `Scheduling.sum_div_le_parallelMakespan`,
  `Scheduling.le_parallelMakespan_of_nonneg`, `Scheduling.parallelMakespan_mono`,
  `Scheduling.parallelMakespan_mul_nonneg`.
- **Optimal parallel makespan, nonempty fibers, and two-machine binary bridge**:
  `Scheduling.optParallelMakespan`, `Scheduling.optParallelMakespan_le_parallelMakespan`,
  `Scheduling.le_optParallelMakespan_iff`,
  `Scheduling.exists_parallelMakespan_eq_optParallelMakespan`,
  `Scheduling.sum_div_le_optParallelMakespan`, `Scheduling.le_optParallelMakespan_of_nonneg`,
  `Scheduling.optParallelMakespan_mono`, `Scheduling.optParallelMakespan_mul_nonneg`,
  `Scheduling.parallelMakespan_mul_eq_optParallelMakespan`,
  `Scheduling.exists_parallelMakespan_eq_optParallelMakespan_and_nonempty_fibers`,
  `Scheduling.nonempty_fiber_of_parallelMakespan_eq_optParallelMakespan`,
  `Scheduling.assignOfBinary`, `Scheduling.binaryOfAssign`,
  `Scheduling.machineLoad_assignOfBinary_zero`, `Scheduling.machineLoad_assignOfBinary_one`,
  `Scheduling.parallelMakespan_assignOfBinary`,
  `Scheduling.max_sum_binaryOfAssign_eq_parallelMakespan`.
- **Deterministic Graham list scheduling, monotonicity, and non-idling bounds**:
  `Scheduling.listMinMachine`, `Scheduling.loads_listMinMachine_eq_inf'`,
  `Scheduling.loads_listMinMachine_le`, `Scheduling.le_of_loads_eq_loads_listMinMachine`,
  `Scheduling.listScheduleStep`, `Scheduling.listScheduleLoadsAux`, `Scheduling.listScheduleLoads`,
  `Scheduling.listScheduleAssign`, `Scheduling.listScheduleMakespan`,
  `Scheduling.machineLoad_listScheduleAssign_eq_listScheduleLoads`,
  `Scheduling.parallelMakespan_listScheduleAssign_eq`,
  `Scheduling.forall₂_le_mergeSort_listScheduleLoads`, `Scheduling.listScheduleMakespan_mono`,
  `Scheduling.inf'_listScheduleLoads_mono`, `Scheduling.parallelMakespan_le_sum_erase_div_add`,
  `Scheduling.parallelMakespan_two_le_sum_div_two_add_half`,
  `Scheduling.exists_job_listScheduleMakespan_le`,
  `Scheduling.listScheduleMakespan_le_two_sub_inv_mul_optParallelMakespan`.
- **Exact optimality realizability and concrete benchmark witnesses**:
  `Scheduling.exists_list_listScheduleMakespan_eq_optParallelMakespan`,
  `Scheduling.exists_perm_listScheduleMakespan_eq_optParallelMakespan`,
  `Scheduling.fin3_m3_empty_fiber_witness`, `Scheduling.fin4_listSchedule_witness`,
  `Scheduling.fin3_graham_tight_witness`.
-/

@[expose] public section

namespace Scheduling

/-! ### Machine loads and parallel makespan ($P_m \parallel C_{\max}$) -/

section MachineLoad
variable {α R : Type*} [Fintype α]

section AddCommMonoid
variable [AddCommMonoid R] {m : ℕ}

/-- Total processing load assigned to machine `j : Fin m` under assignment `σ : α → Fin m` and job
processing times `d : α → R`. -/
def machineLoad (d : α → R) (σ : α → Fin m) (j : Fin m) : R :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ σ i = j), d i
lemma machineLoad_def (d : α → R) (σ : α → Fin m) (j : Fin m) :
    machineLoad d σ j = ∑ i ∈ Finset.univ.filter (fun i ↦ σ i = j), d i := rfl
@[simp, grind =] lemma machineLoad_apply (d : α → R) (σ : α → Fin m) (j : Fin m) :
    machineLoad d σ j = ∑ i ∈ Finset.univ.filter (fun i ↦ σ i = j), d i := rfl

/-- Zero processing times yield zero load on every machine. -/
theorem machineLoad_zero (σ : α → Fin m) (j : Fin m) : machineLoad (0 : α → R) σ j = 0 := by simp

/-- Machine loads are additive in the processing-time vector. -/
theorem machineLoad_add (d₁ d₂ : α → R) (σ : α → Fin m) (j : Fin m) :
    machineLoad (fun i ↦ d₁ i + d₂ i) σ j = machineLoad d₁ σ j + machineLoad d₂ σ j := by
  simp [Finset.sum_add_distrib]

/-- Conservation of total work: summing `machineLoad d σ j` over all `m` machines recovers the sum
of all job processing times. -/
theorem sum_machineLoad_eq_sum (d : α → R) (σ : α → Fin m) :
    ∑ j : Fin m, machineLoad d σ j = ∑ i : α, d i :=
  Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) d

/-- Machine loads commute with scalar multiplication over any semiring module action. -/
theorem machineLoad_smul {S : Type*} [Semiring S] [Module S R] (c : S) (d : α → R)
    (σ : α → Fin m) (j : Fin m) :
    machineLoad (fun i ↦ c • d i) σ j = c • machineLoad d σ j := by simp [Finset.smul_sum]

/-- Permuting machine labels via `π : Equiv.Perm (Fin m)` permutes `machineLoad` by `π.symm`. -/
theorem machineLoad_comp_perm (d : α → R) (σ : α → Fin m) (π : Equiv.Perm (Fin m)) (j : Fin m) :
    machineLoad d (fun i ↦ π (σ i)) j = machineLoad d σ (π.symm j) := by
  simp only [machineLoad_apply]; congr 1; ext i; simp [π.eq_symm_apply]
end AddCommMonoid

/-- Machine loads commute with left multiplication by a scalar in a semiring. -/
theorem machineLoad_const_mul [Semiring R] {m : ℕ} (c : R) (d : α → R) (σ : α → Fin m)
    (j : Fin m) : machineLoad (fun i ↦ c * d i) σ j = c * machineLoad d σ j :=
  machineLoad_smul c d σ j

section OrderedAddCommMonoid
variable [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R] {m : ℕ}

/-- Pointwise monotonicity of `machineLoad` in the processing-time vector `d`. -/
theorem machineLoad_mono {d₁ d₂ : α → R} (h : ∀ i, d₁ i ≤ d₂ i) (σ : α → Fin m) (j : Fin m) :
    machineLoad d₁ σ j ≤ machineLoad d₂ σ j := Finset.sum_le_sum fun i _ ↦ h i

/-- Nonnegative job durations produce nonnegative machine loads. -/
theorem machineLoad_nonneg {d : α → R} (hd : ∀ i, 0 ≤ d i) (σ : α → Fin m) (j : Fin m) :
    0 ≤ machineLoad d σ j := Finset.sum_nonneg fun i _ ↦ hd i

/-- Under nonnegative durations, every job's processing time is bounded above by the load of the
machine to which it is assigned. -/
theorem le_machineLoad_of_nonneg {d : α → R} (hd : ∀ k, 0 ≤ d k) (σ : α → Fin m) (i : α) :
    d i ≤ machineLoad d σ (σ i) :=
  Finset.single_le_sum (fun k _ ↦ hd k) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
end OrderedAddCommMonoid

/-- Reassigning a single job `i₀` from `σ i₀` to `j' ≠ σ i₀` updates machine loads by `+ d i₀` on
`j'` and `- d i₀` on `σ i₀`. -/
theorem machineLoad_update_of_ne [DecidableEq α] [AddCommGroup R] {m : ℕ} (d : α → R)
    (σ : α → Fin m) (i₀ : α) {j' : Fin m} (hne : j' ≠ σ i₀) (k : Fin m) :
    machineLoad d (Function.update σ i₀ j') k =
      if k = j' then machineLoad d σ j' + d i₀
      else if k = σ i₀ then machineLoad d σ (σ i₀) - d i₀
      else machineLoad d σ k := by
  simp only [machineLoad_apply]; split_ifs with hkj' hkσ
  · subst hkj'
    have hnotmem : i₀ ∉ Finset.univ.filter (fun i ↦ σ i = k) := by simp [hne.symm]
    have hfilt : Finset.univ.filter (fun i ↦ Function.update σ i₀ k i = k) =
        insert i₀ (Finset.univ.filter (fun i ↦ σ i = k)) := by
      ext i; by_cases hi : i = i₀ <;> simp [hi]
    rw [hfilt, Finset.sum_insert hnotmem, add_comm]
  · subst hkσ
    have hfilt : Finset.univ.filter (fun i ↦ Function.update σ i₀ j' i = σ i₀) =
        (Finset.univ.filter (fun i ↦ σ i = σ i₀)).erase i₀ := by
      ext i; by_cases hi : i = i₀ <;> simp [hi, hne]
    rw [hfilt, eq_sub_iff_add_eq, add_comm, Finset.add_sum_erase _ _ (by simp)]
  · congr 1; ext i; by_cases hi : i = i₀ <;> simp [hi, Ne.symm hkj', Ne.symm hkσ]
end MachineLoad

section ParallelMakespan
variable {α R : Type*} [Fintype α]

section LinearOrder
variable [AddCommMonoid R] [LinearOrder R] {m : ℕ} [NeZero m]

/-- Makespan `C_{\max}` of a deterministic parallel-machine assignment `σ : α → Fin m` (`m ≥ 1`),
defined as the maximum load across all `m` machines. -/
def parallelMakespan (d : α → R) (σ : α → Fin m) : R :=
  Finset.univ.sup' Finset.univ_nonempty (machineLoad d σ)
lemma parallelMakespan_def (d : α → R) (σ : α → Fin m) :
    parallelMakespan d σ = Finset.univ.sup' Finset.univ_nonempty (machineLoad d σ) := rfl

/-- Every machine's load is at most `parallelMakespan d σ`. -/
theorem machineLoad_le_parallelMakespan (d : α → R) (σ : α → Fin m) (j : Fin m) :
    machineLoad d σ j ≤ parallelMakespan d σ := Finset.le_sup' (machineLoad d σ) (Finset.mem_univ j)
/-- `parallelMakespan d σ ≤ B` holds if and only if every machine has load at most `B`. -/
theorem parallelMakespan_le_iff {d : α → R} {σ : α → Fin m} {B : R} :
    parallelMakespan d σ ≤ B ↔ ∀ j : Fin m, machineLoad d σ j ≤ B := by simp [parallelMakespan_def]

/-- `B ≤ parallelMakespan d σ` holds if and only if some machine has load at least `B`. -/
theorem le_parallelMakespan_iff {d : α → R} {σ : α → Fin m} {B : R} :
    B ≤ parallelMakespan d σ ↔ ∃ j : Fin m, B ≤ machineLoad d σ j := by simp [parallelMakespan_def]

/-- Some machine `j : Fin m` attains `machineLoad d σ j = parallelMakespan d σ`. -/
theorem exists_machineLoad_eq_parallelMakespan (d : α → R) (σ : α → Fin m) :
    ∃ j : Fin m, machineLoad d σ j = parallelMakespan d σ :=
  let ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (machineLoad d σ); ⟨j, hj.symm⟩

/-- `parallelMakespan` is invariant under permuting machine indices. -/
theorem parallelMakespan_comp_perm (d : α → R) (σ : α → Fin m) (π : Equiv.Perm (Fin m)) :
    parallelMakespan d (fun i ↦ π (σ i)) = parallelMakespan d σ := by
  refine le_antisymm (parallelMakespan_le_iff.mpr fun j ↦ ?_)
    (parallelMakespan_le_iff.mpr fun j ↦ ?_)
  · rw [machineLoad_comp_perm]; exact machineLoad_le_parallelMakespan d σ (π.symm j)
  · have h := machineLoad_le_parallelMakespan d (fun i ↦ π (σ i)) (π j)
    rwa [machineLoad_comp_perm, Equiv.symm_apply_apply] at h

section Ordered
variable [IsOrderedAddMonoid R]

/-- Under nonnegative durations, `parallelMakespan` is nonnegative. -/
theorem parallelMakespan_nonneg {d : α → R} (hd : ∀ i, 0 ≤ d i) (σ : α → Fin m) :
    0 ≤ parallelMakespan d σ :=
  (machineLoad_nonneg hd σ 0).trans (machineLoad_le_parallelMakespan d σ 0)

/-- Total processing work is at most `m • parallelMakespan d σ`. -/
theorem sum_le_nsmul_parallelMakespan (d : α → R) (σ : α → Fin m) :
    ∑ i : α, d i ≤ m • parallelMakespan d σ := by
  rw [← sum_machineLoad_eq_sum d σ]
  exact (Finset.sum_le_sum fun j _ ↦ machineLoad_le_parallelMakespan d σ j).trans_eq (by simp)

/-- Single-job lower bound: when all job durations are nonnegative, every single job duration is at
most `parallelMakespan d σ`. -/
theorem le_parallelMakespan_of_nonneg {d : α → R} (hd : ∀ k, 0 ≤ d k) (σ : α → Fin m) (i : α) :
    d i ≤ parallelMakespan d σ :=
  (le_machineLoad_of_nonneg hd σ i).trans (machineLoad_le_parallelMakespan d σ (σ i))

/-- Pointwise monotonicity of `parallelMakespan` in the processing-time vector `d`. -/
theorem parallelMakespan_mono {d₁ d₂ : α → R} (h : ∀ i, d₁ i ≤ d₂ i) (σ : α → Fin m) :
    parallelMakespan d₁ σ ≤ parallelMakespan d₂ σ :=
  parallelMakespan_le_iff.mpr fun j ↦
    (machineLoad_mono h σ j).trans (machineLoad_le_parallelMakespan d₂ σ j)
end Ordered
end LinearOrder

/-- On two machines, `parallelMakespan d σ` equals `max (machineLoad d σ 0) (machineLoad d σ 1)`. -/
theorem parallelMakespan_two_eq_max [AddCommMonoid R] [LinearOrder R] (d : α → R)
    (σ : α → Fin 2) : parallelMakespan d σ = max (machineLoad d σ 0) (machineLoad d σ 1) :=
  le_antisymm (parallelMakespan_le_iff.mpr (Fin.forall_fin_two.mpr
    ⟨le_max_left _ _, le_max_right _ _⟩))
    (max_le (machineLoad_le_parallelMakespan d σ 0) (machineLoad_le_parallelMakespan d σ 1))

/-- Average-load lower bound: `(∑ i, d i) / m ≤ parallelMakespan d σ` over `ℝ`. -/
theorem sum_div_le_parallelMakespan {m : ℕ} [NeZero m] (d : α → ℝ) (σ : α → Fin m) :
    (∑ i : α, d i) / (m : ℝ) ≤ parallelMakespan d σ := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos m))]
  have h := sum_le_nsmul_parallelMakespan d σ; rwa [nsmul_eq_mul, mul_comm] at h

/-- Nonnegative scalar homogeneity of `parallelMakespan` over `ℝ` for `0 ≤ c`. -/
theorem parallelMakespan_mul_nonneg {m : ℕ} [NeZero m] {c : ℝ} (hc : 0 ≤ c) (d : α → ℝ)
    (σ : α → Fin m) : parallelMakespan (fun i ↦ c * d i) σ = c * parallelMakespan d σ := by
  refine le_antisymm (parallelMakespan_le_iff.mpr fun j ↦ ?_) ?_
  · rw [machineLoad_const_mul]
    exact mul_le_mul_of_nonneg_left (machineLoad_le_parallelMakespan d σ j) hc
  · obtain ⟨j, hj⟩ := exists_machineLoad_eq_parallelMakespan d σ
    rw [← hj, ← machineLoad_const_mul]; exact machineLoad_le_parallelMakespan _ σ j
end ParallelMakespan

/-! ### Optimal parallel makespan, fiber nonemptiness, and two-machine binary bridge -/

section OptParallelMakespan
variable {α R : Type*} [Fintype α] [DecidableEq α]

section LinearOrder
variable [AddCommMonoid R] [LinearOrder R]

/-- Optimal deterministic parallel-machine makespan `C_{\max}^*` on `m` identical machines
(`m ≥ 1`), defined as the minimum of `parallelMakespan d σ` over all `σ : α → Fin m`. -/
def optParallelMakespan (m : ℕ) [NeZero m] (d : α → R) : R :=
  Finset.univ.inf' Finset.univ_nonempty (parallelMakespan (m := m) d)
lemma optParallelMakespan_def (m : ℕ) [NeZero m] (d : α → R) :
    optParallelMakespan m d =
      Finset.univ.inf' Finset.univ_nonempty (parallelMakespan (m := m) d) := rfl

/-- The optimal parallel makespan bounds below the makespan of every assignment `σ : α → Fin m`. -/
theorem optParallelMakespan_le_parallelMakespan {m : ℕ} [NeZero m] (d : α → R) (σ : α → Fin m) :
    optParallelMakespan m d ≤ parallelMakespan d σ :=
  Finset.inf'_le (parallelMakespan d) (Finset.mem_univ σ)
/-- `B ≤ optParallelMakespan m d` holds if and only if every assignment has makespan `≥ B`. -/
theorem le_optParallelMakespan_iff {m : ℕ} [NeZero m] {d : α → R} {B : R} :
    B ≤ optParallelMakespan m d ↔ ∀ σ : α → Fin m, B ≤ parallelMakespan d σ := by
  simp [optParallelMakespan_def]

/-- `optParallelMakespan m d ≤ B` holds if and only if some assignment achieves makespan `≤ B`. -/
theorem optParallelMakespan_le_iff {m : ℕ} [NeZero m] {d : α → R} {B : R} :
    optParallelMakespan m d ≤ B ↔ ∃ σ : α → Fin m, parallelMakespan d σ ≤ B := by
  simp [optParallelMakespan_def]

/-- Existence of an optimal deterministic parallel-machine assignment achieving
`optParallelMakespan m d`. -/
theorem exists_parallelMakespan_eq_optParallelMakespan (m : ℕ) [NeZero m] (d : α → R) :
    ∃ σ : α → Fin m, parallelMakespan d σ = optParallelMakespan m d :=
  let ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (parallelMakespan (m := m) d)
  ⟨σ, hσ.symm⟩

section Ordered
variable [IsOrderedAddMonoid R]

/-- Under nonnegative durations, `optParallelMakespan m d` is nonnegative. -/
theorem optParallelMakespan_nonneg (m : ℕ) [NeZero m] {d : α → R} (hd : ∀ i, 0 ≤ d i) :
    0 ≤ optParallelMakespan m d :=
  le_optParallelMakespan_iff.mpr fun σ ↦ parallelMakespan_nonneg hd σ

/-- Total processing work is bounded above by `m • optParallelMakespan m d`. -/
theorem sum_le_nsmul_optParallelMakespan (m : ℕ) [NeZero m] (d : α → R) :
    ∑ i : α, d i ≤ m • optParallelMakespan m d :=
  let ⟨σ, hσ⟩ := exists_parallelMakespan_eq_optParallelMakespan m d
  hσ ▸ sum_le_nsmul_parallelMakespan d σ

/-- Single-job lower bound for `optParallelMakespan`: when all durations are nonnegative, every job
duration satisfies `d i ≤ optParallelMakespan m d`. -/
theorem le_optParallelMakespan_of_nonneg (m : ℕ) [NeZero m] {d : α → R} (hd : ∀ k, 0 ≤ d k)
    (i : α) : d i ≤ optParallelMakespan m d :=
  le_optParallelMakespan_iff.mpr fun σ ↦ le_parallelMakespan_of_nonneg hd σ i

/-- Pointwise monotonicity of `optParallelMakespan` in the processing-time vector `d`. -/
theorem optParallelMakespan_mono (m : ℕ) [NeZero m] {d₁ d₂ : α → R} (h : ∀ i, d₁ i ≤ d₂ i) :
    optParallelMakespan m d₁ ≤ optParallelMakespan m d₂ :=
  le_optParallelMakespan_iff.mpr fun σ ↦
    (optParallelMakespan_le_parallelMakespan d₁ σ).trans (parallelMakespan_mono h σ)
end Ordered
end LinearOrder

/-- Average-load lower bound for `optParallelMakespan`: `(∑ i, d i) / m ≤ optParallelMakespan m d`.
-/
theorem sum_div_le_optParallelMakespan (m : ℕ) [NeZero m] (d : α → ℝ) :
    (∑ i : α, d i) / (m : ℝ) ≤ optParallelMakespan m d :=
  le_optParallelMakespan_iff.mpr fun σ ↦ sum_div_le_parallelMakespan d σ

/-- Nonnegative scalar homogeneity of `optParallelMakespan` over `ℝ`: for `0 ≤ c`, scaling all
durations by `c` scales the optimal parallel makespan by `c`. -/
theorem optParallelMakespan_mul_nonneg (m : ℕ) [NeZero m] {c : ℝ} (hc : 0 ≤ c) (d : α → ℝ) :
    optParallelMakespan m (fun i ↦ c * d i) = c * optParallelMakespan m d := by
  refine le_antisymm ?_ (le_optParallelMakespan_iff.mpr fun σ ↦ ?_)
  · obtain ⟨σ, hσ⟩ := exists_parallelMakespan_eq_optParallelMakespan m d
    exact (optParallelMakespan_le_parallelMakespan _ σ).trans_eq
      ((parallelMakespan_mul_nonneg hc d σ).trans (by rw [hσ]))
  · rw [parallelMakespan_mul_nonneg hc d σ]
    exact mul_le_mul_of_nonneg_left (optParallelMakespan_le_parallelMakespan d σ) hc

/-- Optimality preservation under nonnegative scaling: if `σ` achieves `optParallelMakespan m d` and
`0 ≤ c`, then `σ` also achieves `optParallelMakespan m (fun i ↦ c * d i)`. -/
theorem parallelMakespan_mul_eq_optParallelMakespan {m : ℕ} [NeZero m] {c : ℝ} (hc : 0 ≤ c)
    {d : α → ℝ} {σ : α → Fin m} (hσ : parallelMakespan d σ = optParallelMakespan m d) :
    parallelMakespan (fun i ↦ c * d i) σ = optParallelMakespan m (fun i ↦ c * d i) := by
  rw [parallelMakespan_mul_nonneg hc d σ, optParallelMakespan_mul_nonneg m hc d, hσ]

section NonemptyFibers
variable [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Existential nonempty-fiber theorem for arbitrary `m ≥ 1`: whenever `m ≤ Fintype.card α` and all
processing times are nonnegative, there exists an optimal assignment `σ : α → Fin m` achieving
`optParallelMakespan m d` whose every machine fiber is nonempty. -/
theorem exists_parallelMakespan_eq_optParallelMakespan_and_nonempty_fibers
    (m : ℕ) [NeZero m] {d : α → R} (hcard : m ≤ Fintype.card α) (hd : ∀ i, 0 ≤ d i) :
    ∃ σ : α → Fin m, parallelMakespan d σ = optParallelMakespan m d ∧
      ∀ j : Fin m, (Finset.univ.filter (fun i ↦ σ i = j)).Nonempty := by
  let optSet : Finset (α → Fin m) :=
    Finset.univ.filter (fun σ ↦ parallelMakespan d σ = optParallelMakespan m d)
  have hoptNe : optSet.Nonempty := by
    obtain ⟨σ₀, hσ₀⟩ := exists_parallelMakespan_eq_optParallelMakespan m d
    exact ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, hσ₀⟩⟩
  let active (σ : α → Fin m) : Finset (Fin m) :=
    Finset.univ.filter (fun j ↦ (Finset.univ.filter (fun i ↦ σ i = j)).Nonempty)
  obtain ⟨σ, hσmem, hσmax⟩ := Finset.exists_max_image optSet (fun σ ↦ (active σ).card) hoptNe
  have hσopt : parallelMakespan d σ = optParallelMakespan m d := (Finset.mem_filter.mp hσmem).2
  refine ⟨σ, hσopt, fun j₀ ↦ by_contra fun hj₀ ↦ ?_⟩
  rw [Finset.not_nonempty_iff_eq_empty] at hj₀
  have hex_two : ∃ k₁ : Fin m, 1 < (Finset.univ.filter (fun i ↦ σ i = k₁)).card := by
    by_contra! hall
    have hsum := sum_machineLoad_eq_sum (fun _ : α ↦ (1 : ℕ)) σ
    simp only [machineLoad_apply, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum
    have hle : ∑ k : Fin m, (Finset.univ.filter (fun i ↦ σ i = k)).card ≤ m - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, Finset.card_empty, zero_add]
      refine (Finset.sum_le_sum fun k _ ↦ hall k).trans_eq ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have := NeZero.pos m; omega
  obtain ⟨k₁, hk₁⟩ := hex_two
  obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := Finset.one_lt_card.mp hk₁
  have hσi₁ : σ i₁ = k₁ := (Finset.mem_filter.mp hi₁).2
  have hσi₂ : σ i₂ = k₁ := (Finset.mem_filter.mp hi₂).2
  have hne_jk : j₀ ≠ k₁ := fun h ↦ Finset.notMem_empty i₁ (hj₀ ▸ h ▸ hi₁)
  let σ' : α → Fin m := Function.update σ i₁ j₀
  have hσ'le : parallelMakespan d σ' ≤ parallelMakespan d σ := by
    refine parallelMakespan_le_iff.mpr fun k ↦ ?_
    rw [machineLoad_update_of_ne d σ i₁ (hσi₁ ▸ hne_jk) k]
    split_ifs with hkj₀ hkσ
    · have hj₀0 : machineLoad d σ j₀ = 0 := by simp [machineLoad_apply, hj₀]
      rw [hj₀0, zero_add]; exact le_parallelMakespan_of_nonneg hd σ i₁
    · exact (sub_le_self _ (hd i₁)).trans (machineLoad_le_parallelMakespan d σ (σ i₁))
    · exact machineLoad_le_parallelMakespan d σ k
  have hσ'opt : parallelMakespan d σ' = optParallelMakespan m d :=
    le_antisymm (hσ'le.trans_eq hσopt) (optParallelMakespan_le_parallelMakespan d σ')
  have hsub : active σ ⊂ active σ' := Finset.ssubset_iff_of_subset
    (fun k hk ↦ by
      obtain ⟨_, x, hx⟩ := Finset.mem_filter.mp hk
      have hσx : σ x = k := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      by_cases hkx : k = k₁
      · subst hkx
        exact ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, by simp [σ', hi₁₂.symm, hσi₂]⟩⟩
      · have hxi₁ : x ≠ i₁ := fun hEq ↦ hkx (hσx.symm.trans (hEq ▸ hσi₁))
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [σ', hxi₁, hσx]⟩⟩) |>.mpr
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ⟨i₁, by simp [σ']⟩⟩, by simp [active, hj₀]⟩
  exact ((Finset.card_lt_card hsub).trans_le
    (hσmax σ' (Finset.mem_filter.mpr ⟨Finset.mem_univ σ', hσ'opt⟩))).false

/-- Universal nonempty-fiber theorem on two machines: whenever `2 ≤ Fintype.card α` and all job
processing times are strictly positive, *every* optimal assignment `σ : α → Fin 2` achieving
`optParallelMakespan 2 d` assigns at least one job to each of the two machines. -/
theorem nonempty_fiber_of_parallelMakespan_eq_optParallelMakespan
    {d : α → R} {σ : α → Fin 2} (hcard : 2 ≤ Fintype.card α) (hd : ∀ i, 0 < d i)
    (hopt : parallelMakespan d σ = optParallelMakespan 2 d) (j : Fin 2) :
    (Finset.univ.filter (fun i ↦ σ i = j)).Nonempty := by
  by_contra hj; rw [Finset.not_nonempty_iff_eq_empty] at hj
  let j' : Fin 2 := 1 - j
  have hsum_eq : machineLoad d σ j' = ∑ i : α, d i := by
    rw [machineLoad_apply]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hnotj : σ i ≠ j := fun hEq ↦
      Finset.notMem_empty i (hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq⟩)
    fin_cases j <;> revert hnotj <;> generalize σ i = x <;> fin_cases x <;> decide
  have htot_le : ∑ i : α, d i ≤ parallelMakespan d σ :=
    hsum_eq ▸ machineLoad_le_parallelMakespan d σ j'
  obtain ⟨i₀, _, i₁, _, hi₀₁⟩ :=
    Finset.one_lt_card.mp (show 1 < (Finset.univ : Finset α).card by rw [Finset.card_univ]; omega)
  let τ : α → Fin 2 := fun i ↦ if i = i₀ then 0 else 1
  have hτ0 : machineLoad d τ 0 < ∑ i : α, d i := by
    have hfilt : Finset.univ.filter (fun i ↦ τ i = 0) = {i₀} := by ext i; simp [τ]
    rw [machineLoad_apply, hfilt, Finset.sum_singleton,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact lt_add_of_pos_right (d i₀) (lt_of_lt_of_le (hd i₁)
      (Finset.single_le_sum (fun k _ ↦ (hd k).le)
        (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)))
  have hτ1 : machineLoad d τ 1 < ∑ i : α, d i := by
    have h1eq : machineLoad d τ 1 = ∑ i ∈ Finset.univ.erase i₀, d i := by
      rw [machineLoad_apply]; congr 1; ext i; simp [τ]
    rw [h1eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; exact lt_add_of_pos_left _ (hd i₀)
  have hτlt : parallelMakespan d τ < ∑ i : α, d i :=
    (parallelMakespan_two_eq_max d τ).trans_lt (max_lt hτ0 hτ1)
  exact (hτlt.trans_le (htot_le.trans (hopt.trans_le
    (optParallelMakespan_le_parallelMakespan d τ)))).false
end NonemptyFibers
end OptParallelMakespan

section TwoMachineBinaryBridge
variable {α : Type*}

/-- Map a scalar indicator vector `x : α → ℝ` to a two-machine assignment sending `x i = 1` to
machine `0` and `x i ≠ 1` to machine `1`. -/
noncomputable def assignOfBinary (x : α → ℝ) : α → Fin 2 := fun i ↦ if x i = 1 then 0 else 1
lemma assignOfBinary_def (x : α → ℝ) :
    assignOfBinary x = fun i ↦ if x i = 1 then 0 else 1 := rfl
@[simp, grind =] lemma assignOfBinary_apply (x : α → ℝ) (i : α) :
    assignOfBinary x i = if x i = 1 then 0 else 1 := rfl

/-- Map a two-machine assignment `σ : α → Fin 2` to its `{0, 1}`-valued machine-`0` indicator vector
`α → ℝ`. -/
noncomputable def binaryOfAssign (σ : α → Fin 2) : α → ℝ := fun i ↦ if σ i = 0 then 1 else 0
lemma binaryOfAssign_def (σ : α → Fin 2) :
    binaryOfAssign σ = fun i ↦ if σ i = 0 then 1 else 0 := rfl
@[simp, grind =] lemma binaryOfAssign_apply (σ : α → Fin 2) (i : α) :
    binaryOfAssign σ i = if σ i = 0 then 1 else 0 := rfl

/-- Every coordinate of `binaryOfAssign σ` satisfies `Optimization.IsBinary`. -/
theorem isBinary_binaryOfAssign (σ : α → Fin 2) (i : α) :
    Optimization.IsBinary (binaryOfAssign σ i) := Optimization.isBinary_ite (σ i = 0)
@[simp] theorem assignOfBinary_binaryOfAssign (σ : α → Fin 2) :
    assignOfBinary (binaryOfAssign σ) = σ := by
  funext i; rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with h | h <;> simp [h]

/-- On binary vectors `x : α → ℝ`, `binaryOfAssign` is a left inverse to `assignOfBinary`. -/
theorem binaryOfAssign_assignOfBinary {x : α → ℝ} (hx : ∀ i, Optimization.IsBinary (x i)) :
    binaryOfAssign (assignOfBinary x) = x := by funext i; rcases hx i with hi | hi <;> simp [hi]

section Fintype
variable [Fintype α]

/-- For binary `x : α → ℝ`, the load on machine `0` under `assignOfBinary x` equals
`∑ i, x i * d i`. -/
theorem machineLoad_assignOfBinary_zero {x : α → ℝ} (hx : ∀ i, Optimization.IsBinary (x i))
    (d : α → ℝ) : machineLoad d (assignOfBinary x) 0 = ∑ i : α, x i * d i := by
  rw [machineLoad_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rcases hx i with hi | hi <;> simp [hi]

/-- For binary `x : α → ℝ`, the load on machine `1` under `assignOfBinary x` equals
`∑ i, (1 - x i) * d i`. -/
theorem machineLoad_assignOfBinary_one {x : α → ℝ} (hx : ∀ i, Optimization.IsBinary (x i))
    (d : α → ℝ) : machineLoad d (assignOfBinary x) 1 = ∑ i : α, (1 - x i) * d i := by
  rw [machineLoad_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rcases hx i with hi | hi <;> simp [hi]

/-- For binary `x : α → ℝ`, the parallel makespan of `assignOfBinary x` equals
`max (∑ i, x i * d i) (∑ i, (1 - x i) * d i)`. -/
theorem parallelMakespan_assignOfBinary {x : α → ℝ} (hx : ∀ i, Optimization.IsBinary (x i))
    (d : α → ℝ) : parallelMakespan d (assignOfBinary x) =
      max (∑ i : α, x i * d i) (∑ i : α, (1 - x i) * d i) := by
  rw [parallelMakespan_two_eq_max, machineLoad_assignOfBinary_zero hx,
    machineLoad_assignOfBinary_one hx]

/-- Load of machine `0` expressed via `binaryOfAssign σ`. -/
theorem sum_binaryOfAssign_mul_eq_machineLoad_zero (d : α → ℝ) (σ : α → Fin 2) :
    ∑ i : α, binaryOfAssign σ i * d i = machineLoad d σ 0 := by
  have h := machineLoad_assignOfBinary_zero (isBinary_binaryOfAssign σ) d
  rwa [assignOfBinary_binaryOfAssign, eq_comm] at h

/-- Load of machine `1` expressed via `1 - binaryOfAssign σ`. -/
theorem sum_one_sub_binaryOfAssign_mul_eq_machineLoad_one (d : α → ℝ) (σ : α → Fin 2) :
    ∑ i : α, (1 - binaryOfAssign σ i) * d i = machineLoad d σ 1 := by
  have h := machineLoad_assignOfBinary_one (isBinary_binaryOfAssign σ) d
  rwa [assignOfBinary_binaryOfAssign, eq_comm] at h

/-- Reciprocal two-machine binary identity: for every `σ : α → Fin 2`, the maximum of the two
indicator-weighted sums equals `parallelMakespan d σ`. -/
theorem max_sum_binaryOfAssign_eq_parallelMakespan (d : α → ℝ) (σ : α → Fin 2) :
    max (∑ i : α, binaryOfAssign σ i * d i) (∑ i : α, (1 - binaryOfAssign σ i) * d i) =
      parallelMakespan d σ := by
  rw [sum_binaryOfAssign_mul_eq_machineLoad_zero,
    sum_one_sub_binaryOfAssign_mul_eq_machineLoad_one, parallelMakespan_two_eq_max]

/-- Every binary vector `x : α → ℝ` yields an upper bound on `optParallelMakespan 2 d`. -/
theorem optParallelMakespan_two_le_max_of_isBinary [DecidableEq α] {x : α → ℝ}
    (hx : ∀ i, Optimization.IsBinary (x i)) (d : α → ℝ) :
    optParallelMakespan 2 d ≤ max (∑ i : α, x i * d i) (∑ i : α, (1 - x i) * d i) :=
  (parallelMakespan_assignOfBinary hx d) ▸ optParallelMakespan_le_parallelMakespan d _

/-- There exists a binary vector `x : α → ℝ` whose two-branch linear load maximum equals
`optParallelMakespan 2 d`. -/
theorem exists_isBinary_max_eq_optParallelMakespan_two [DecidableEq α] (d : α → ℝ) :
    ∃ x : α → ℝ, (∀ i, Optimization.IsBinary (x i)) ∧
      max (∑ i : α, x i * d i) (∑ i : α, (1 - x i) * d i) = optParallelMakespan 2 d :=
  let ⟨σ, hσ⟩ := exists_parallelMakespan_eq_optParallelMakespan 2 d
  ⟨binaryOfAssign σ, isBinary_binaryOfAssign σ,
    (max_sum_binaryOfAssign_eq_parallelMakespan d σ).trans hσ⟩
end Fintype
end TwoMachineBinaryBridge

/-! ### Deterministic Graham list scheduling -/

section ListMinMachine
variable {R : Type*} [LinearOrder R]

/-- Smallest machine index `j : Fin m` achieving the minimum current load `loads j`. -/
def listMinMachine (m : ℕ) [NeZero m] (loads : Fin m → R) : Fin m :=
  let minVal := Finset.univ.inf' Finset.univ_nonempty loads
  have hne : (Finset.univ.filter (fun j : Fin m ↦ loads j = minVal)).Nonempty :=
    let ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty loads
    ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩⟩
  (Finset.univ.filter (fun j : Fin m ↦ loads j = minVal)).min' hne

/-- `listMinMachine m loads` attains the minimum value of `loads` over `Fin m`. -/
theorem loads_listMinMachine_eq_inf' (m : ℕ) [NeZero m] (loads : Fin m → R) :
    loads (listMinMachine m loads) = Finset.univ.inf' Finset.univ_nonempty loads := by
  let S : Finset (Fin m) :=
    Finset.univ.filter (fun j : Fin m ↦ loads j = Finset.univ.inf' Finset.univ_nonempty loads)
  exact (Finset.mem_filter.mp (Finset.min'_mem S _)).2

/-- `loads (listMinMachine m loads)` bounds below `loads j` for every machine `j : Fin m`. -/
theorem loads_listMinMachine_le (m : ℕ) [NeZero m] (loads : Fin m → R) (j : Fin m) :
    loads (listMinMachine m loads) ≤ loads j := by
  rw [loads_listMinMachine_eq_inf' m loads]; exact Finset.inf'_le loads (Finset.mem_univ j)

/-- Index-minimality tie-breaker: any machine `j` whose load equals `loads (listMinMachine m loads)`
satisfies `listMinMachine m loads ≤ j`. -/
theorem le_of_loads_eq_loads_listMinMachine {m : ℕ} [NeZero m] {loads : Fin m → R} {j : Fin m}
    (hj : loads j = loads (listMinMachine m loads)) : listMinMachine m loads ≤ j := by
  rw [loads_listMinMachine_eq_inf' m loads] at hj
  let S : Finset (Fin m) :=
    Finset.univ.filter (fun k : Fin m ↦ loads k = Finset.univ.inf' Finset.univ_nonempty loads)
  exact Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Unique characterization of `listMinMachine m loads` by load minimality and smallest-index
tie-breaking. -/
theorem eq_listMinMachine_iff {m : ℕ} [NeZero m] {loads : Fin m → R} {j : Fin m} :
    j = listMinMachine m loads ↔
      (∀ k : Fin m, loads j ≤ loads k) ∧ (∀ k : Fin m, loads k = loads j → j ≤ k) := by
  refine ⟨?_, fun ⟨hle, hidx⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨loads_listMinMachine_le m loads, fun _ hk ↦ le_of_loads_eq_loads_listMinMachine hk⟩
  · have heq := le_antisymm (hle _) (loads_listMinMachine_le m loads j)
    exact le_antisymm (hidx _ heq.symm) (le_of_loads_eq_loads_listMinMachine heq)

/-- On two machines, `listMinMachine 2 loads` selects `0` if `loads 0 ≤ loads 1` and `1` otherwise.
-/
theorem listMinMachine_two_eq (loads : Fin 2 → R) :
    listMinMachine 2 loads = if loads 0 ≤ loads 1 then 0 else 1 := by
  rw [eq_comm, eq_listMinMachine_iff]; split_ifs with h01
  · exact ⟨Fin.forall_fin_two.mpr ⟨le_rfl, h01⟩, fun k _ ↦ Fin.zero_le k⟩
  · have h10 : loads 1 < loads 0 := not_le.mp h01
    exact ⟨Fin.forall_fin_two.mpr ⟨h10.le, le_rfl⟩,
      Fin.forall_fin_two.mpr ⟨fun h ↦ absurd h h10.ne', fun _ ↦ le_rfl⟩⟩

@[simp] theorem listMinMachine_zero [Zero R] (m : ℕ) [NeZero m] :
    listMinMachine m (0 : Fin m → R) = 0 := by
  rw [eq_comm, eq_listMinMachine_iff]; exact ⟨fun _ ↦ le_rfl, fun k _ ↦ Fin.zero_le k⟩
end ListMinMachine

section ListScheduleDefs
variable {α R : Type*}
section Add
variable [Add R] [LinearOrder R]
/-- Single-job Graham list-scheduling load update: place job `a` on `listMinMachine m loads` and add
`d a` to that machine's load. -/
def listScheduleStep (m : ℕ) [NeZero m] (d : α → R) (loads : Fin m → R) (a : α) : Fin m → R :=
  Function.update loads (listMinMachine m loads) (loads (listMinMachine m loads) + d a)
lemma listScheduleStep_def (m : ℕ) [NeZero m] (d : α → R) (loads : Fin m → R) (a : α) :
    listScheduleStep m d loads a =
      Function.update loads (listMinMachine m loads) (loads (listMinMachine m loads) + d a) := rfl
/-- Machine load vector after executing Graham's list scheduling on `L : List α` from initial loads
`loads`. -/
def listScheduleLoadsAux (m : ℕ) [NeZero m] (d : α → R) (loads : Fin m → R) (L : List α) :
    Fin m → R := L.foldl (listScheduleStep m d) loads
lemma listScheduleLoadsAux_def (m : ℕ) [NeZero m] (d : α → R) (loads : Fin m → R) (L : List α) :
    listScheduleLoadsAux m d loads L = L.foldl (listScheduleStep m d) loads := rfl
@[simp, grind =] lemma listScheduleLoadsAux_nil (m : ℕ) [NeZero m] (d : α → R) (loads : Fin m → R) :
    listScheduleLoadsAux m d loads [] = loads := rfl
@[simp, grind =] lemma listScheduleLoadsAux_cons (m : ℕ) [NeZero m] (d : α → R) (loads : Fin m → R)
    (a : α) (L : List α) : listScheduleLoadsAux m d loads (a :: L) =
      listScheduleLoadsAux m d (listScheduleStep m d loads a) L := rfl
/-- Concatenation law for `listScheduleLoadsAux`. -/
theorem listScheduleLoadsAux_append (m : ℕ) [NeZero m] (d : α → R) (loads : Fin m → R)
    (L₁ L₂ : List α) : listScheduleLoadsAux m d loads (L₁ ++ L₂) =
      listScheduleLoadsAux m d (listScheduleLoadsAux m d loads L₁) L₂ := List.foldl_append
end Add

section AddZeroClass
variable [AddZeroClass R] [LinearOrder R]
/-- Machine load vector produced by Graham's list scheduling on `L : List α` starting from zero
loads. -/
def listScheduleLoads (m : ℕ) [NeZero m] (d : α → R) (L : List α) : Fin m → R :=
  listScheduleLoadsAux m d 0 L
lemma listScheduleLoads_def (m : ℕ) [NeZero m] (d : α → R) (L : List α) :
    listScheduleLoads m d L = listScheduleLoadsAux m d 0 L := rfl
@[simp, grind =] lemma listScheduleLoads_nil (m : ℕ) [NeZero m] (d : α → R) :
    listScheduleLoads m d ([] : List α) = 0 := rfl
/-- Updating `listScheduleLoads` upon appending a single job `a`. -/
theorem listScheduleLoads_concat (m : ℕ) [NeZero m] (d : α → R) (L : List α) (a : α) :
    listScheduleLoads m d (L ++ [a]) = listScheduleStep m d (listScheduleLoads m d L) a := by
  rw [listScheduleLoads_def, listScheduleLoadsAux_append]; rfl
/-- Zero-duration jobs leave `listScheduleStep` unchanged. -/
theorem listScheduleStep_of_eq_zero {m : ℕ} [NeZero m] {d : α → R} (loads : Fin m → R) {a : α}
    (ha : d a = 0) : listScheduleStep m d loads a = loads := by
  rw [listScheduleStep_def, ha, add_zero, Function.update_eq_self]
/-- Lists consisting solely of zero-duration jobs leave initial machine loads unchanged. -/
theorem listScheduleLoadsAux_of_forall_eq_zero {m : ℕ} [NeZero m] {d : α → R} (loads : Fin m → R)
    {L : List α} (hL : ∀ a ∈ L, d a = 0) : listScheduleLoadsAux m d loads L = loads := by
  induction L generalizing loads with
  | nil => rfl
  | cons a as ih =>
    rw [listScheduleLoadsAux_cons, listScheduleStep_of_eq_zero loads (hL a List.mem_cons_self)]
    exact ih loads fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
/-- Makespan produced by Graham's list scheduling on `L : List α`, defined as the maximum entry of
`listScheduleLoads m d L`. -/
def listScheduleMakespan (m : ℕ) [NeZero m] (d : α → R) (L : List α) : R :=
  Finset.univ.sup' Finset.univ_nonempty (listScheduleLoads m d L)
lemma listScheduleMakespan_def (m : ℕ) [NeZero m] (d : α → R) (L : List α) :
    listScheduleMakespan m d L =
      Finset.univ.sup' Finset.univ_nonempty (listScheduleLoads m d L) := rfl
@[simp, grind =] lemma listScheduleMakespan_nil (m : ℕ) [NeZero m] (d : α → R) :
    listScheduleMakespan m d ([] : List α) = 0 := by simp [listScheduleMakespan_def]
/-- Machine assignment `α → Fin m` produced by Graham's list scheduling along `L : List α`
(defaulting to machine `0` for jobs not occurring in `L`). -/
def listScheduleAssign [DecidableEq α] (m : ℕ) [NeZero m] (d : α → R) (L : List α) : α → Fin m :=
  (L.foldl (fun (st : (Fin m → R) × (α → Fin m)) a ↦
    (listScheduleStep m d st.1 a, Function.update st.2 a (listMinMachine m st.1)))
    (0, fun _ ↦ 0)).2
private lemma foldl_state_fst [DecidableEq α] (m : ℕ) [NeZero m] (d : α → R)
    (loads : Fin m → R) (σ : α → Fin m) (L : List α) :
    (L.foldl (fun (st : (Fin m → R) × (α → Fin m)) a ↦
      (listScheduleStep m d st.1 a, Function.update st.2 a (listMinMachine m st.1)))
      (loads, σ)).1 = listScheduleLoadsAux m d loads L := by
  induction L generalizing loads σ with | nil => rfl | cons _ _ ih => exact ih _ _
lemma listScheduleAssign_concat [DecidableEq α] (m : ℕ) [NeZero m] (d : α → R) (L : List α)
    (a : α) : listScheduleAssign m d (L ++ [a]) = Function.update (listScheduleAssign m d L) a
      (listMinMachine m (listScheduleLoads m d L)) := by
  unfold listScheduleAssign
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_state_fst, ← listScheduleLoads_def]
end AddZeroClass
end ListScheduleDefs

section ListScheduleConsistency
variable {α R : Type*} [DecidableEq α] [AddCommMonoid R] [LinearOrder R]
/-- Along any duplicate-free list `L : List α`, the partial sum of `d` over jobs in `L` assigned to
machine `j` by `listScheduleAssign m d L` equals `listScheduleLoads m d L j`. -/
theorem sum_toFinset_filter_listScheduleAssign_eq (m : ℕ) [NeZero m] (d : α → R) {L : List α}
    (hnodup : L.Nodup) (j : Fin m) :
    ∑ i ∈ L.toFinset.filter (fun i ↦ listScheduleAssign m d L i = j), d i =
      listScheduleLoads m d L j := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L a ih =>
    obtain ⟨hL, _, hdisj⟩ := List.nodup_append.mp hnodup
    have ha_not_mem : a ∉ L := fun ha ↦ hdisj a ha a (List.mem_singleton.mpr rfl) rfl
    have htoFin : (L ++ [a]).toFinset = insert a L.toFinset := by ext x; simp
    rw [htoFin, listScheduleAssign_concat, listScheduleLoads_concat, listScheduleStep_def]
    set loads := listScheduleLoads m d L; set σ := listScheduleAssign m d L
    set j₀ := listMinMachine m loads
    by_cases hjj₀ : j = j₀
    · rw [← hjj₀]
      have hfilt : (insert a L.toFinset).filter (fun i ↦ Function.update σ a j i = j) =
          insert a (L.toFinset.filter (fun i ↦ σ i = j)) := by
        ext i; by_cases hia : i = a <;> simp [hia]
      have ha_not_filt : a ∉ L.toFinset.filter (fun i ↦ σ i = j) :=
        fun h ↦ ha_not_mem (List.mem_toFinset.mp (Finset.mem_of_mem_filter a h))
      rw [hfilt, Finset.sum_insert ha_not_filt, ih hL, Function.update_self, add_comm]
    · have hfilt : (insert a L.toFinset).filter (fun i ↦ Function.update σ a j₀ i = j) =
          L.toFinset.filter (fun i ↦ σ i = j) := by
        ext i; by_cases hia : i = a <;> simp [hia, ha_not_mem, Ne.symm hjj₀]
      rw [hfilt, ih hL, Function.update_of_ne hjj₀]
/-- When `L` is a duplicate-free enumeration of `α`, the machine loads of `listScheduleAssign m d L`
coincide with `listScheduleLoads m d L`. -/
theorem machineLoad_listScheduleAssign_eq_listScheduleLoads [Fintype α] (m : ℕ) [NeZero m]
    (d : α → R) {L : List α} (hnodup : L.Nodup) (hmem : ∀ i : α, i ∈ L) (j : Fin m) :
    machineLoad d (listScheduleAssign m d L) j = listScheduleLoads m d L j := by
  have huniv : L.toFinset = Finset.univ := by ext i; simp [hmem i]
  rw [machineLoad_apply, ← huniv]; exact sum_toFinset_filter_listScheduleAssign_eq m d hnodup j
/-- When `L` is a duplicate-free enumeration of `α`, `parallelMakespan d (listScheduleAssign m d L)`
equals `listScheduleMakespan m d L`. -/
theorem parallelMakespan_listScheduleAssign_eq [Fintype α] (m : ℕ) [NeZero m] (d : α → R)
    {L : List α} (hnodup : L.Nodup) (hmem : ∀ i : α, i ∈ L) :
    parallelMakespan d (listScheduleAssign m d L) = listScheduleMakespan m d L := by
  rw [parallelMakespan_def, listScheduleMakespan_def,
    funext (machineLoad_listScheduleAssign_eq_listScheduleLoads m d hnodup hmem)]
/-- Every duplicate-free enumeration `L` of `α` yields a list-scheduling makespan at least
`optParallelMakespan m d`. -/
theorem optParallelMakespan_le_listScheduleMakespan [Fintype α] (m : ℕ) [NeZero m] (d : α → R)
    {L : List α} (hnodup : L.Nodup) (hmem : ∀ i : α, i ∈ L) :
    optParallelMakespan m d ≤ listScheduleMakespan m d L :=
  (parallelMakespan_listScheduleAssign_eq m d hnodup hmem) ▸
    optParallelMakespan_le_parallelMakespan d (listScheduleAssign m d L)
end ListScheduleConsistency

/-! ### Sorted-load and makespan monotonicity for list scheduling -/

section SortedLoadMonotonicity
private lemma pairwise_le_mergeSort {R : Type*} [LinearOrder R] (l : List R) :
    (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun x y : R ↦ decide (x ≤ y))
    (fun _ _ _ hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b) l).imp
    fun hab ↦ of_decide_eq_true hab

private lemma countP_le_of_forall₂ {R : Type*} [Preorder R] {u v : List R}
    (huv : List.Forall₂ (· ≤ ·) u v) (p : R → Bool)
    (hanti : ∀ {a b : R}, a ≤ b → p b = true → p a = true) : v.countP p ≤ u.countP p := by
  induction huv with
  | nil => exact le_rfl
  | @cons a b _ _ hab _ ih =>
    rw [List.countP_cons, List.countP_cons]; cases hpb : p b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact ih.trans (Nat.le_add_right _ _)
    · rw [hanti hab hpb]; simp only [↓reduceIte]; exact Nat.add_le_add_right ih 1

private lemma le_countP_of_pairwise_le {R : Type*} [LinearOrder R] :
    ∀ {s : List R}, s.Pairwise (· ≤ ·) → ∀ {i : ℕ} (hi : i < s.length),
      i + 1 ≤ s.countP (fun x ↦ decide (x ≤ s[i]))
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => by rw [List.countP_cons]; simp
  | x :: xs, hs, i + 1, hi => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    have hxxs : x ≤ xs[i] := hx xs[i] (List.getElem_mem hi')
    have ih := le_countP_of_pairwise_le hxs hi'
    rw [List.getElem_cons_succ, List.countP_cons, decide_eq_true hxxs]
    simp only [↓reduceIte]; omega

private lemma countP_le_of_pairwise_le_of_lt {R : Type*} [LinearOrder R] {θ : R} :
    ∀ {s : List R}, s.Pairwise (· ≤ ·) → ∀ {i : ℕ} (hi : i < s.length),
      θ < s[i] → s.countP (fun x ↦ decide (x ≤ θ)) ≤ i
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hs, 0, _, hθ => by
    obtain ⟨hx, _⟩ := List.pairwise_cons.mp hs
    have hzero : (x :: xs).countP (fun y ↦ decide (y ≤ θ)) = 0 :=
      List.countP_eq_zero.mpr fun y hy ↦ by
        simp only [decide_eq_true_eq, not_le]
        exact (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hθ) (fun h ↦ hθ.trans_le (hx y h))
    omega
  | _ :: xs, hs, i + 1, hi, hθ => by
    obtain ⟨_, hxs⟩ := List.pairwise_cons.mp hs
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    rw [List.getElem_cons_succ] at hθ
    have ih := countP_le_of_pairwise_le_of_lt hxs hi' hθ
    rw [List.countP_cons]; split_ifs <;> omega

/-- Sorting preserves entrywise `≤` (`List.Forall₂ (· ≤ ·)`) over any linear order. -/
theorem forall₂_le_mergeSort {R : Type*} [LinearOrder R] {u v : List R}
    (huv : List.Forall₂ (· ≤ ·) u v) :
    List.Forall₂ (· ≤ ·) (u.mergeSort (· ≤ ·)) (v.mergeSort (· ≤ ·)) := by
  set u' := u.mergeSort (· ≤ ·); set v' := v.mergeSort (· ≤ ·)
  have hpu : u'.Perm u := List.mergeSort_perm u (· ≤ ·)
  have hpv : v'.Perm v := List.mergeSort_perm v (· ≤ ·)
  rw [List.forall₂_iff_get]
  refine ⟨by rw [hpu.length_eq, hpv.length_eq, huv.length_eq], fun i hi₁ hi₂ ↦ ?_⟩
  change u'[i] ≤ v'[i]; refine le_of_not_gt fun hlt ↦ ?_
  let p : R → Bool := fun x ↦ decide (x ≤ v'[i])
  have hc1 : i + 1 ≤ v'.countP p := le_countP_of_pairwise_le (pairwise_le_mergeSort v) hi₂
  have hc2 : v'.countP p = v.countP p := hpv.countP_eq p
  have hc3 : v.countP p ≤ u.countP p := countP_le_of_forall₂ huv p fun {a b} hab hpb ↦ by
    simp only [p, decide_eq_true_eq] at hpb ⊢; exact hab.trans hpb
  have hc4 : u.countP p = u'.countP p := hpu.symm.countP_eq p
  have hc5 : u'.countP p ≤ i := countP_le_of_pairwise_le_of_lt (pairwise_le_mergeSort u) hi₁ hlt
  omega

private lemma exists_mem_ge_of_forall₂ {R : Type*} [Preorder R] {u v : List R}
    (h : List.Forall₂ (· ≤ ·) u v) {x : R} (hx : x ∈ u) : ∃ y ∈ v, x ≤ y := by
  induction h with
  | nil => cases hx
  | @cons a b _ _ hab _ ih =>
    exact (List.mem_cons.mp hx).elim (fun hEq ↦ ⟨b, List.mem_cons_self, hEq ▸ hab⟩)
      fun hm ↦ let ⟨y, hy, hxy⟩ := ih hm; ⟨y, List.mem_cons_of_mem b hy, hxy⟩

private lemma exists_mem_le_of_forall₂ {R : Type*} [Preorder R] {u v : List R}
    (h : List.Forall₂ (· ≤ ·) u v) {y : R} (hy : y ∈ v) : ∃ x ∈ u, x ≤ y := by
  induction h with
  | nil => cases hy
  | @cons a b _ _ hab _ ih =>
    exact (List.mem_cons.mp hy).elim (fun hEq ↦ ⟨a, List.mem_cons_self, hEq ▸ hab⟩)
      fun hm ↦ let ⟨x, hx, hxy⟩ := ih hm; ⟨x, List.mem_cons_of_mem a hx, hxy⟩

private lemma not_mem_erase_of_nodup {α : Type*} [DecidableEq α] {x : α} :
    ∀ {l : List α}, l.Nodup → x ∉ l.erase x
  | [], _ => by simp
  | y :: ys, hl => by
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hl
    by_cases hxy : y = x
    · subst hxy; simpa [List.erase_cons_head] using hy
    · rw [List.erase_cons_tail (by simp [hxy])]
      exact fun hm ↦ (List.mem_cons.mp hm).elim (fun h ↦ hxy h.symm) (not_mem_erase_of_nodup hys)

private lemma head_mergeSort_eq_loads_listMinMachine {R : Type*} [LinearOrder R] (m : ℕ) [NeZero m]
    (loads : Fin m → R) {x : R} {xs : List R}
    (hs : (List.ofFn loads).mergeSort (· ≤ ·) = x :: xs) : x = loads (listMinMachine m loads) := by
  have hperm : (x :: xs).Perm (List.ofFn loads) := hs ▸ List.mergeSort_perm _ _
  obtain ⟨hx, _⟩ := List.pairwise_cons.mp (hs ▸ pairwise_le_mergeSort (List.ofFn loads))
  have hjmem : loads (listMinMachine m loads) ∈ x :: xs :=
    hperm.mem_iff.mpr (List.mem_ofFn.mpr ⟨_, rfl⟩)
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp (hperm.subset List.mem_cons_self)
  exact le_antisymm ((List.mem_cons.mp hjmem).elim (fun h ↦ h.symm.le) (hx _))
    (hk ▸ loads_listMinMachine_le m loads k)

private lemma perm_ofFn_listScheduleStep {α R : Type*} [Add R] [LinearOrder R] (m : ℕ) [NeZero m]
    (d : α → R) (loads : Fin m → R) (a : α) :
    (List.ofFn (listScheduleStep m d loads a)).Perm
      ((loads (listMinMachine m loads) + d a) :: ((List.ofFn loads).mergeSort (· ≤ ·)).tail) := by
  set s := (List.ofFn loads).mergeSort (· ≤ ·); set j₀ := listMinMachine m loads
  have hperm : s.Perm (List.ofFn loads) := List.mergeSort_perm _ _
  have hs_cons : s = loads j₀ :: s.tail := by
    cases hs : s with
    | nil =>
      have h0 : 0 < s.length := by rw [hperm.length_eq, List.length_ofFn]; exact NeZero.pos m
      simp [hs] at h0
    | cons x xs => simp [j₀, head_mergeSort_eq_loads_listMinMachine m loads hs]
  have hfin_perm : (List.finRange m).Perm (j₀ :: (List.finRange m).erase j₀) :=
    List.perm_cons_erase (List.mem_finRange j₀)
  have htail_perm : s.tail.Perm (((List.finRange m).erase j₀).map loads) :=
    ((hs_cons ▸ hperm).trans ((List.ofFn_eq_map (f := loads)) ▸ hfin_perm.map loads)).cons_inv
  have hmap_upd : ((List.finRange m).erase j₀).map (listScheduleStep m d loads a) =
      ((List.finRange m).erase j₀).map loads :=
    List.map_congr_left fun k hk ↦ by
      have hkne : k ≠ j₀ := fun hEq ↦ not_mem_erase_of_nodup (List.nodup_finRange m) (hEq ▸ hk)
      simp [listScheduleStep_def, j₀, hkne]
  rw [List.ofFn_eq_map]; refine (hfin_perm.map (listScheduleStep m d loads a)).trans ?_
  rw [List.map_cons, hmap_upd, listScheduleStep_def, Function.update_self]
  exact List.Perm.cons _ htail_perm.symm

section OrderedMonoid
variable {α R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Sorted-load monotonicity along `listScheduleLoadsAux`: if `loads₁` and `loads₂` have entrywise
ordered sorted load lists and `d₁ a ≤ d₂ a` for all `a ∈ L`, then the resulting sorted load lists
after executing `L` remain entrywise ordered. -/
theorem forall₂_le_mergeSort_listScheduleLoadsAux (m : ℕ) [NeZero m] {d₁ d₂ : α → R}
    {loads₁ loads₂ : Fin m → R} {L : List α}
    (hloads : List.Forall₂ (· ≤ ·)
      ((List.ofFn loads₁).mergeSort (· ≤ ·)) ((List.ofFn loads₂).mergeSort (· ≤ ·)))
    (hd : ∀ a ∈ L, d₁ a ≤ d₂ a) :
    List.Forall₂ (· ≤ ·) ((List.ofFn (listScheduleLoadsAux m d₁ loads₁ L)).mergeSort (· ≤ ·))
      ((List.ofFn (listScheduleLoadsAux m d₂ loads₂ L)).mergeSort (· ≤ ·)) := by
  induction L generalizing loads₁ loads₂ with
  | nil => exact hloads
  | cons a as ih =>
    rw [listScheduleLoadsAux_cons, listScheduleLoadsAux_cons]
    refine ih ?_ (fun x hx ↦ hd x (List.mem_cons_of_mem a hx))
    have heq (d' : α → R) (ld : Fin m → R) :
        (List.ofFn (listScheduleStep m d' ld a)).mergeSort (· ≤ ·) =
          ((ld (listMinMachine m ld) + d' a) ::
            ((List.ofFn ld).mergeSort (· ≤ ·)).tail).mergeSort (· ≤ ·) :=
      ((List.mergeSort_perm _ _).trans ((perm_ofFn_listScheduleStep m d' ld a).trans
        (List.mergeSort_perm _ _).symm)).eq_of_pairwise
        (fun _ _ _ _ hab hba ↦ le_antisymm hab hba)
        (pairwise_le_mergeSort _) (pairwise_le_mergeSort _)
    rw [heq d₁ loads₁, heq d₂ loads₂]; refine forall₂_le_mergeSort ?_
    cases hs₁ : (List.ofFn loads₁).mergeSort (· ≤ ·) with
    | nil =>
      have h0 : 0 < ((List.ofFn loads₁).mergeSort (· ≤ ·)).length := by
        rw [(List.mergeSort_perm _ _).length_eq, List.length_ofFn]; exact NeZero.pos m
      simp [hs₁] at h0
    | cons x₁ xs₁ =>
      cases hs₂ : (List.ofFn loads₂).mergeSort (· ≤ ·) with
      | nil => rw [hs₁, hs₂] at hloads; cases hloads
      | cons x₂ xs₂ =>
        obtain ⟨hx₁₂, hxs₁₂⟩ := List.forall₂_cons.mp (hs₁ ▸ hs₂ ▸ hloads)
        rw [← head_mergeSort_eq_loads_listMinMachine m loads₁ hs₁,
          ← head_mergeSort_eq_loads_listMinMachine m loads₂ hs₂]
        exact List.Forall₂.cons (add_le_add hx₁₂ (hd a List.mem_cons_self)) hxs₁₂

/-- Sorted-load monotonicity of Graham's list scheduling: if `d₁ a ≤ d₂ a` for every `a ∈ L`, then
the sorted list of machine loads under `d₁` is coordinatewise bounded above by that under `d₂`. -/
theorem forall₂_le_mergeSort_listScheduleLoads (m : ℕ) [NeZero m] {d₁ d₂ : α → R} {L : List α}
    (hd : ∀ a ∈ L, d₁ a ≤ d₂ a) :
    List.Forall₂ (· ≤ ·) ((List.ofFn (listScheduleLoads m d₁ L)).mergeSort (· ≤ ·))
      ((List.ofFn (listScheduleLoads m d₂ L)).mergeSort (· ≤ ·)) :=
  forall₂_le_mergeSort_listScheduleLoadsAux m (List.forall₂_refl _) hd

/-- Makespan monotonicity of Graham's list scheduling: increasing job durations along `L` can never
decrease `listScheduleMakespan m d L`. -/
theorem listScheduleMakespan_mono (m : ℕ) [NeZero m] {d₁ d₂ : α → R} {L : List α}
    (hd : ∀ a ∈ L, d₁ a ≤ d₂ a) : listScheduleMakespan m d₁ L ≤ listScheduleMakespan m d₂ L := by
  rw [listScheduleMakespan_def, listScheduleMakespan_def, Finset.sup'_le_iff]; intro j _
  have hj : listScheduleLoads m d₁ L j ∈ (List.ofFn (listScheduleLoads m d₁ L)).mergeSort (· ≤ ·) :=
    (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
  obtain ⟨y, hy, hle⟩ := exists_mem_ge_of_forall₂ (forall₂_le_mergeSort_listScheduleLoads m hd) hj
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ((List.mergeSort_perm _ _).subset hy)
  exact hle.trans (Finset.le_sup' _ (Finset.mem_univ k))

/-- Minimum-load (next-job start-time) monotonicity of Graham's list scheduling: increasing job
durations along `L` can never decrease the minimum machine load. -/
theorem inf'_listScheduleLoads_mono (m : ℕ) [NeZero m] {d₁ d₂ : α → R} {L : List α}
    (hd : ∀ a ∈ L, d₁ a ≤ d₂ a) :
    Finset.univ.inf' Finset.univ_nonempty (listScheduleLoads m d₁ L) ≤
      Finset.univ.inf' Finset.univ_nonempty (listScheduleLoads m d₂ L) := by
  rw [Finset.le_inf'_iff]; intro k _
  have hk : listScheduleLoads m d₂ L k ∈ (List.ofFn (listScheduleLoads m d₂ L)).mergeSort (· ≤ ·) :=
    (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)
  obtain ⟨x, hx, hle⟩ := exists_mem_le_of_forall₂ (forall₂_le_mergeSort_listScheduleLoads m hd) hk
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ((List.mergeSort_perm _ _).subset hx)
  exact (Finset.inf'_le _ (Finset.mem_univ j)).trans hle
end OrderedMonoid
end SortedLoadMonotonicity

/-! ### Graham's non-idling and `(2 - 1 / m)` bounds -/

section GrahamBounds
/-- General non-idling parallel-makespan bound: if job `i` starts at time `s` such that
`parallelMakespan d σ ≤ s + d i`, every other machine `j ≠ σ i` has load at least `s`, and machine
`σ i` has load at least `s + d i`, then `parallelMakespan d σ ≤ (∑ k ≠ i, d k) / m + d i`. -/
theorem parallelMakespan_le_sum_erase_div_add {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    [NeZero m] {d : α → ℝ} {σ : α → Fin m} {i : α} {s : ℝ}
    (hC : parallelMakespan d σ ≤ s + d i) (hidle : ∀ j : Fin m, j ≠ σ i → s ≤ machineLoad d σ j)
    (hown : s + d i ≤ machineLoad d σ (σ i)) :
    parallelMakespan d σ ≤ (∑ k ∈ Finset.univ.erase i, d k) / (m : ℝ) + d i := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hms : (m : ℝ) * s ≤ ∑ k ∈ Finset.univ.erase i, d k := by
    have hsum_j : ∑ j : Fin m, s ≤ (∑ j : Fin m, machineLoad d σ j) - d i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ i)),
        ← Finset.add_sum_erase _ (machineLoad d σ) (Finset.mem_univ (σ i))]
      have hrest : ∑ _ ∈ Finset.univ.erase (σ i), s ≤
          ∑ j ∈ Finset.univ.erase (σ i), machineLoad d σ j :=
        Finset.sum_le_sum fun j hj ↦ hidle j (Finset.ne_of_mem_erase hj)
      linarith
    have hsum_m : ∑ _ : Fin m, s = (m : ℝ) * s := by simp
    have hsum_i : (∑ k : α, d k) - d i = ∑ k ∈ Finset.univ.erase i, d k := by
      linarith [Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)]
    rwa [hsum_m, sum_machineLoad_eq_sum, hsum_i] at hsum_j
  linarith [(le_div_iff₀ hm).mpr (mul_comm (m : ℝ) s ▸ hms)]

/-- Two-machine specialization of `parallelMakespan_le_sum_erase_div_add` (requiring no
`[DecidableEq α]`): under the non-idling condition at `(i, s)`,
`parallelMakespan d σ ≤ (∑ k, d k) / 2 + d i / 2`. -/
theorem parallelMakespan_two_le_sum_div_two_add_half {α : Type*} [Fintype α] {d : α → ℝ}
    {σ : α → Fin 2} {i : α} {s : ℝ} (hC : parallelMakespan d σ ≤ s + d i)
    (hidle : ∀ j : Fin 2, j ≠ σ i → s ≤ machineLoad d σ j)
    (hown : s + d i ≤ machineLoad d σ (σ i)) :
    parallelMakespan d σ ≤ (∑ k : α, d k) / 2 + d i / 2 := by
  have htot := sum_machineLoad_eq_sum d σ; rw [Fin.sum_univ_two] at htot
  have h2s : 2 * s + d i ≤ ∑ k : α, d k := by
    rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with h0 | h1
    · rw [h0] at hown hidle; linarith [hidle 1 (by decide)]
    · rw [h1] at hown hidle; linarith [hidle 0 (by decide)]
  linarith

private lemma listScheduleLoads_le_step {α R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] (m : ℕ) [NeZero m] {d : α → R} (loads : Fin m → R) {a : α}
    (ha : 0 ≤ d a) (j : Fin m) : loads j ≤ listScheduleStep m d loads a j := by
  rw [listScheduleStep_def]; by_cases hj : j = listMinMachine m loads
  · subst hj; rw [Function.update_self]; exact le_add_of_nonneg_right ha
  · rw [Function.update_of_ne hj]

private lemma exists_mem_nonidling_of_nodup {α : Type*} [DecidableEq α] (m : ℕ) [NeZero m]
    {d : α → ℝ} : ∀ {L : List α}, L.Nodup → L ≠ [] → (∀ k ∈ L, 0 ≤ d k) →
      ∃ i ∈ L, ∃ s : ℝ, listScheduleMakespan m d L ≤ s + d i ∧
        (∀ j : Fin m, s ≤ listScheduleLoads m d L j) ∧
        s + d i ≤ listScheduleLoads m d L (listScheduleAssign m d L i) := by
  intro L hnodup hne hd; induction L using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton L a ih =>
    obtain ⟨hL_nodup, _, hdisj⟩ := List.nodup_append.mp hnodup
    have ha_not_mem : a ∉ L := fun ha ↦ hdisj a ha a (List.mem_singleton.mpr rfl) rfl
    have hda : 0 ≤ d a := hd a (by simp)
    by_cases hLnil : L = []
    · subst hLnil; simp only [List.nil_append]
      have hloads : listScheduleLoads m d [a] = Function.update (0 : Fin m → ℝ) 0 (0 + d a) := by
        simpa [listScheduleStep_def] using listScheduleLoads_concat m d [] a
      have hσ : listScheduleAssign m d [a] a = 0 := by
        simpa using congrFun (listScheduleAssign_concat m d [] a) a
      refine ⟨a, List.mem_singleton.mpr rfl, 0,
        (listScheduleMakespan_def m d [a]).trans_le (Finset.sup'_le _ _ fun j _ ↦ ?_),
        fun j ↦ ?_, by rw [hσ, hloads, Function.update_self]⟩
      · rw [hloads]; rcases eq_or_ne j 0 with rfl | hj0; · simp
        simp [hj0, hda]
      · rw [hloads]; rcases eq_or_ne j 0 with rfl | hj0; · simp [hda]
        simp [hj0]
    · obtain ⟨i', hi'L, s', hC', hidle', hown'⟩ :=
        ih hL_nodup hLnil (fun k hk ↦ hd k (List.mem_append_left [a] hk))
      set loads' := listScheduleLoads m d L; set j_a := listMinMachine m loads'
      have hle_loads : ∀ j : Fin m, loads' j ≤ listScheduleLoads m d (L ++ [a]) j := fun j ↦ by
        rw [listScheduleLoads_concat]; exact listScheduleLoads_le_step m loads' hda j
      rcases le_total (loads' j_a + d a) (s' + d i') with hcase | hcase
      · refine ⟨i', List.mem_append_left [a] hi'L, s',
          (listScheduleMakespan_def m d _).trans_le (Finset.sup'_le _ _ fun j _ ↦ ?_),
          fun j ↦ (hidle' j).trans (hle_loads j), ?_⟩
        · rw [listScheduleLoads_concat, listScheduleStep_def]; by_cases hjj : j = j_a
          · subst hjj; rw [Function.update_self]; exact hcase
          · rw [Function.update_of_ne hjj]
            exact (Finset.le_sup' loads' (Finset.mem_univ j)).trans hC'
        · have hi'ne : i' ≠ a := fun hEq ↦ ha_not_mem (hEq ▸ hi'L)
          rw [listScheduleAssign_concat, Function.update_of_ne hi'ne]
          exact hown'.trans (hle_loads _)
      · refine ⟨a, List.mem_append_right L (List.mem_singleton.mpr rfl), loads' j_a,
          (listScheduleMakespan_def m d _).trans_le (Finset.sup'_le _ _ fun j _ ↦ ?_),
          fun j ↦ (loads_listMinMachine_le m loads' j).trans (hle_loads j), ?_⟩
        · rw [listScheduleLoads_concat, listScheduleStep_def]; by_cases hjj : j = j_a
          · subst hjj; rw [Function.update_self]
          · rw [Function.update_of_ne hjj]
            exact ((Finset.le_sup' loads' (Finset.mem_univ j)).trans hC').trans hcase
        · rw [listScheduleAssign_concat, Function.update_self, listScheduleLoads_concat,
            listScheduleStep_def, Function.update_self]
/-- Graham's single-job non-idling bound for list scheduling: for any nonempty finite job type `α`,
duplicate-free enumeration `L` of `α`, and nonnegative durations `d : α → ℝ`, there exists a job `i`
with `listScheduleMakespan m d L ≤ (∑ k ≠ i, d k) / m + d i`. -/
theorem exists_job_listScheduleMakespan_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (m : ℕ) [NeZero m] {d : α → ℝ} {L : List α} (hnodup : L.Nodup) (hmem : ∀ k : α, k ∈ L)
    (hd : ∀ k : α, 0 ≤ d k) :
    ∃ i : α, listScheduleMakespan m d L ≤ (∑ k ∈ Finset.univ.erase i, d k) / (m : ℝ) + d i := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  obtain ⟨i, _, s, hC, hidle, hown⟩ :=
    exists_mem_nonidling_of_nodup m hnodup (List.ne_nil_of_mem (hmem x₀)) (fun k _ ↦ hd k)
  have hloads := machineLoad_listScheduleAssign_eq_listScheduleLoads m d hnodup hmem
  have hmk := parallelMakespan_listScheduleAssign_eq m d hnodup hmem
  exact ⟨i, hmk ▸ parallelMakespan_le_sum_erase_div_add (hmk ▸ hC)
    (fun j _ ↦ (hidle j).trans_eq (hloads j).symm) (hown.trans_eq (hloads _).symm)⟩
/-- Graham's `(2 - 1 / m)` list-scheduling approximation theorem: for any finite job type `α`,
duplicate-free enumeration `L` of `α`, and nonnegative durations `d : α → ℝ`,
`listScheduleMakespan m d L ≤ (2 - 1 / m) * optParallelMakespan m d`. -/
theorem listScheduleMakespan_le_two_sub_inv_mul_optParallelMakespan {α : Type*} [Fintype α]
    [DecidableEq α] (m : ℕ) [NeZero m] {d : α → ℝ} {L : List α} (hnodup : L.Nodup)
    (hmem : ∀ k : α, k ∈ L) (hd : ∀ k : α, 0 ≤ d k) :
    listScheduleMakespan m d L ≤ (2 - 1 / (m : ℝ)) * optParallelMakespan m d := by
  by_cases hα : Nonempty α
  · obtain ⟨i, hi⟩ := exists_job_listScheduleMakespan_le m hnodup hmem hd
    have hinv_le : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr (NeZero.pos m))
      (Nat.cast_pos.mpr (NeZero.pos m)).le
    have herase : ∑ k ∈ Finset.univ.erase i, d k = (∑ k : α, d k) - d i := by
      linarith [Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)]
    have hmul : (1 - 1 / (m : ℝ)) * d i ≤ (1 - 1 / (m : ℝ)) * optParallelMakespan m d :=
      mul_le_mul_of_nonneg_left (le_optParallelMakespan_of_nonneg m hd i) (by linarith)
    calc listScheduleMakespan m d L
        ≤ ((∑ k : α, d k) - d i) / (m : ℝ) + d i := herase ▸ hi
      _ = (∑ k : α, d k) / (m : ℝ) + (1 - 1 / (m : ℝ)) * d i := by ring
      _ ≤ optParallelMakespan m d + (1 - 1 / (m : ℝ)) * optParallelMakespan m d :=
          add_le_add (sum_div_le_optParallelMakespan m d) hmul
      _ = (2 - 1 / (m : ℝ)) * optParallelMakespan m d := by ring
  · rw [not_nonempty_iff] at hα
    have hLnil : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun x _ ↦ hα.false x
    obtain ⟨σ, hσ⟩ := exists_parallelMakespan_eq_optParallelMakespan m d
    have hopt0 : optParallelMakespan m d = 0 := hσ.symm.trans <| le_antisymm
      (Finset.sup'_le _ _ fun _ _ ↦ by simp [machineLoad_apply])
      (Finset.le_sup'_of_le _ (Finset.mem_univ 0) (by simp [machineLoad_apply]))
    simp [hLnil, hopt0]
end GrahamBounds

/-! ### List-scheduling realizability of `optParallelMakespan` -/

section ListScheduleRealizability
private lemma pairwise_lt_of_pairwise_le_of_nodup {α β : Type*} [LinearOrder β] {f : α → β}
    {L : List α} (hpair : L.Pairwise (fun x y ↦ f x ≤ f y)) (hnodup : L.Nodup)
    (hinj : ∀ {x y : α}, x ∈ L → y ∈ L → f x = f y → x = y) : L.Pairwise (fun x y ↦ f x < f y) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    obtain ⟨ha_le, has_le⟩ := List.pairwise_cons.mp hpair
    obtain ⟨ha_not, has_nodup⟩ := List.nodup_cons.mp hnodup
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ lt_of_le_of_ne (ha_le b hb) fun hEq ↦ ha_not
      (hinj List.mem_cons_self (List.mem_cons_of_mem a hb) hEq ▸ hb),
      ih has_le has_nodup fun hx hy hEq ↦
        hinj (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hEq⟩
private lemma sum_two_diff {m : ℕ} (f g : Fin m → ℝ) {r k : Fin m} (hrk : r ≠ k)
    (hrest : ∀ j : Fin m, j ≠ r → j ≠ k → f j = g j) :
    ∑ j : Fin m, f j - ∑ j : Fin m, g j = (f r + f k) - (g r + g k) := by
  have hsplit (h : Fin m → ℝ) :
      ∑ j : Fin m, h j = h r + (h k + ∑ j ∈ (Finset.univ.erase r).erase k, h j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrk.symm, Finset.mem_univ k⟩)]
  have heq : ∑ j ∈ (Finset.univ.erase r).erase k, f j = ∑ j ∈ (Finset.univ.erase r).erase k, g j :=
    Finset.sum_congr rfl fun j hj ↦ hrest j
      (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
  rw [hsplit f, hsplit g, heq]; ring
private lemma sum_pos_fiber_eq_machineLoad {α : Type*} [Fintype α] {m : ℕ} {d : α → ℝ}
    (hd : ∀ i, 0 ≤ d i) (σ : α → Fin m) (r : Fin m) :
    ∑ x ∈ (Finset.univ.filter (fun i : α ↦ 0 < d i)).filter (fun x ↦ σ x = r), d x =
      machineLoad d σ r := by
  classical
  rw [machineLoad_apply]
  refine Finset.sum_subset (fun x hx ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩) fun x hx hnot ↦ ?_
  exact le_antisymm (not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp⟩, (Finset.mem_filter.mp hx).2⟩)) (hd x)
private lemma fiber_prefix_mono {α : Type*} {N m : ℕ} {P : Finset α} {d : α → ℝ}
    (hd : ∀ i, 0 ≤ d i) (σ : α → Fin m) (e : α ≃ Fin N) {x y : α}
    (hxP : x ∈ P) (hσxy : σ x = σ y) (hexy : e x < e y) :
    (∑ z ∈ P.filter (fun z ↦ σ z = σ x ∧ e z < e x), d z) + d x ≤
      ∑ z ∈ P.filter (fun z ↦ σ z = σ y ∧ e z < e y), d z := by
  classical
  have hx_mem : x ∈ P.filter (fun z ↦ σ z = σ y ∧ e z < e y) :=
    Finset.mem_filter.mpr ⟨hxP, hσxy, hexy⟩
  rw [← Finset.add_sum_erase _ _ hx_mem, add_comm]
  refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_)
    fun z _ _ ↦ hd z) (d x)
  obtain ⟨hzP, hzσ, hze⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_erase.mpr ⟨fun hEq ↦ (hEq ▸ hze).false,
    Finset.mem_filter.mpr ⟨hzP, hzσ.trans hσxy, hze.trans hexy⟩⟩
private lemma sum_downward_cut_dichotomy {α : Type*} {N m : ℕ} {P : Finset α} {σ : α → Fin m}
    {e : α ≃ Fin N} {d s : α → ℝ}
    (hs_def : ∀ i, s i = ∑ x ∈ P.filter (fun x ↦ σ x = σ i ∧ e x < e i), d x)
    (hs_strict : ∀ {x y : α}, x ∈ P → σ x = σ y → e x < e y → s x < s y)
    (q : Fin m) (pred : ℝ → Prop) [DecidablePred pred]
    (hmono_pred : ∀ {u v : ℝ}, u ≤ v → pred v → pred u) :
    let Pq := P.filter (fun x ↦ σ x = q); let Sq := Pq.filter (fun x ↦ pred (s x))
    Sq = Pq ∨ ∃ y ∈ Pq, ¬ pred (s y) ∧ ∑ x ∈ Sq, d x = s y := by
  classical
  intro Pq Sq; by_cases hrem : (Pq \ Sq).Nonempty
  · obtain ⟨y, hy_mem, hy_min⟩ := Finset.exists_min_image (Pq \ Sq) e hrem
    obtain ⟨hyPq, hy_not⟩ := Finset.mem_sdiff.mp hy_mem
    obtain ⟨hyP, hyσ⟩ := Finset.mem_filter.mp hyPq
    have hnot_pred : ¬ pred (s y) := fun hp ↦ hy_not (Finset.mem_filter.mpr ⟨hyPq, hp⟩)
    have hSq_eq : Sq = P.filter (fun x ↦ σ x = σ y ∧ e x < e y) := by
      ext x; simp only [Sq, Pq, Finset.mem_filter, hyσ]
      refine ⟨fun ⟨⟨hxP, hxσ⟩, hpx⟩ ↦ ⟨hxP, hxσ, by_contra fun hge ↦ ?_⟩,
        fun ⟨hxP, hxσ, hlt_e⟩ ↦ ⟨⟨hxP, hxσ⟩, by_contra fun hnpx ↦ (hlt_e.trans_le (hy_min x
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxP, hxσ⟩,
            fun hm ↦ hnpx (Finset.mem_filter.mp hm).2⟩))).false⟩⟩
      exact (eq_or_lt_of_le (not_lt.mp hge)).elim (fun heq ↦ hnot_pred (e.injective heq ▸ hpx))
        fun hgt ↦ hnot_pred (hmono_pred (hs_strict hyP (hyσ.trans hxσ.symm) hgt).le hpx)
    exact Or.inr ⟨y, hyPq, hnot_pred, by rw [hSq_eq, hs_def y]⟩
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
    exact Or.inl (le_antisymm (Finset.filter_subset _ _) hrem)
private lemma exists_lex_opt_assign {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ) [NeZero m]
    (d : α → ℝ) : ∃ σ : α → Fin m, parallelMakespan d σ = optParallelMakespan m d ∧
      (∀ τ : α → Fin m, parallelMakespan d τ ≤ parallelMakespan d σ →
        ∑ j : Fin m, (machineLoad d σ j) ^ 2 ≤ ∑ j : Fin m, (machineLoad d τ j) ^ 2) ∧
      (∀ {r k : Fin m}, r < k → machineLoad d σ k ≤ machineLoad d σ r) := by
  let obj (σ : α → Fin m) : ℝ ×ₗ (ℝ ×ₗ ℝ) := toLex (parallelMakespan d σ,
    toLex (∑ j : Fin m, (machineLoad d σ j) ^ 2, ∑ j : Fin m, (j.val : ℝ) * machineLoad d σ j))
  obtain ⟨σ, _, hσmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (α → Fin m)) obj Finset.univ_nonempty
  have hσ_le : ∀ τ : α → Fin m, obj σ ≤ obj τ := fun τ ↦ hσmin τ (Finset.mem_univ τ)
  have hσ_opt : parallelMakespan d σ = optParallelMakespan m d :=
    le_antisymm (le_optParallelMakespan_iff.mpr fun τ ↦
      (Prod.Lex.le_iff.mp (hσ_le τ)).elim le_of_lt (fun h ↦ h.1.le))
      (optParallelMakespan_le_parallelMakespan d σ)
  refine ⟨σ, hσ_opt, fun τ hτ ↦ ?_, fun {r k} hrk ↦ ?_⟩
  · have hτeq := le_antisymm hτ (hσ_opt.symm ▸ optParallelMakespan_le_parallelMakespan d τ)
    exact (Prod.Lex.le_iff.mp (hσ_le τ)).elim (fun hlt ↦ absurd hτeq hlt.ne')
      fun ⟨_, hrest⟩ ↦ (Prod.Lex.le_iff.mp hrest).elim le_of_lt (fun h ↦ h.1.le)
  · by_contra hlt_load; rw [not_le] at hlt_load
    let π : Equiv.Perm (Fin m) := Equiv.swap r k; let τ : α → Fin m := fun i ↦ π (σ i)
    have hτ_mk : parallelMakespan d τ = parallelMakespan d σ := parallelMakespan_comp_perm d σ π
    have hτ_sq : ∑ j : Fin m, (machineLoad d τ j) ^ 2 = ∑ j : Fin m, (machineLoad d σ j) ^ 2 := by
      simp only [τ, machineLoad_comp_perm]; exact Equiv.sum_comp π.symm (fun j ↦ _ ^ 2)
    have hdiff := sum_two_diff (fun j ↦ (j.val : ℝ) * machineLoad d τ j)
      (fun j ↦ (j.val : ℝ) * machineLoad d σ j) hrk.ne fun j hjr hjk ↦ by
        dsimp only [τ, π]
        rw [machineLoad_comp_perm, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hjr hjk]
    have hτr : machineLoad d τ r = machineLoad d σ k := by
      dsimp only [τ, π]; rw [machineLoad_comp_perm, Equiv.symm_swap, Equiv.swap_apply_left]
    have hτk : machineLoad d τ k = machineLoad d σ r := by
      dsimp only [τ, π]; rw [machineLoad_comp_perm, Equiv.symm_swap, Equiv.swap_apply_right]
    have hrk_real : (r.val : ℝ) < (k.val : ℝ) := Nat.cast_lt.mpr hrk
    rcases Prod.Lex.le_iff.mp (hσ_le τ) with h1 | ⟨_, h2⟩
    · exact absurd hτ_mk h1.ne'
    · rcases Prod.Lex.le_iff.mp h2 with h2lt | ⟨_, h3⟩
      · exact absurd hτ_sq h2lt.ne'
      · dsimp only [obj] at h3; simp only [ofLex_toLex] at h3; rw [hτr, hτk] at hdiff; nlinarith
private lemma fiber_start_le_all_loads {α : Type*} [Fintype α] {m : ℕ} [NeZero m] {d : α → ℝ}
    (hd : ∀ i, 0 ≤ d i) {σ : α → Fin m}
    (hσ_sq : ∀ τ : α → Fin m, parallelMakespan d τ ≤ parallelMakespan d σ →
      ∑ j : Fin m, (machineLoad d σ j) ^ 2 ≤ ∑ j : Fin m, (machineLoad d τ j) ^ 2)
    (e : α ≃ Fin (Fintype.card α)) :
    let P := Finset.univ.filter (fun i : α ↦ 0 < d i)
    let s (i : α) := ∑ x ∈ P.filter (fun x ↦ σ x = σ i ∧ e x < e i), d x
    ∀ {i : α}, i ∈ P → ∀ j' : Fin m, s i ≤ machineLoad d σ j' := by
  classical
  intro P s i hiP j'; by_contra hlt; rw [not_le] at hlt
  let Pk : Finset α := P.filter (fun x ↦ σ x = σ i)
  obtain ⟨ilast, hilast_mem, hilast_max⟩ :=
    Finset.exists_max_image Pk e ⟨i, Finset.mem_filter.mpr ⟨hiP, rfl⟩⟩
  obtain ⟨hilastP, hilast_σ⟩ := Finset.mem_filter.mp hilast_mem
  have hsilast_eq : s ilast + d ilast = machineLoad d σ (σ i) := by
    rw [← sum_pos_fiber_eq_machineLoad hd σ (σ i), ← Finset.add_sum_erase _ _ hilast_mem, add_comm]
    congr 1; dsimp only [s]; rw [hilast_σ]; congr 1; ext x
    simp only [Pk, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hxP, hxσ, hlt_e⟩ ↦ ⟨fun hEq ↦ (hEq ▸ hlt_e).false, hxP, hxσ⟩,
      fun ⟨hne_x, hxP, hxσ⟩ ↦ ⟨hxP, hxσ,
        lt_of_le_of_ne (hilast_max x (Finset.mem_filter.mpr ⟨hxP, hxσ⟩)) (e.injective.ne hne_x)⟩⟩
  have hsi_le_silast : s i ≤ s ilast :=
    (lt_or_eq_of_le (hilast_max i (Finset.mem_filter.mpr ⟨hiP, rfl⟩))).elim
      (fun hlt_e ↦ by linarith [fiber_prefix_mono hd σ e hiP hilast_σ.symm hlt_e,
        (Finset.mem_filter.mp hiP).2])
      fun heq_e ↦ by rw [e.injective heq_e]
  have hd_ilast_pos : 0 < d ilast := (Finset.mem_filter.mp hilastP).2
  have hj'_lt : machineLoad d σ j' + d ilast < machineLoad d σ (σ i) := by linarith
  have hj'ne : j' ≠ σ ilast := by rw [hilast_σ]; rintro rfl; linarith
  let τ : α → Fin m := Function.update σ ilast j'
  have hτ_mk : parallelMakespan d τ ≤ parallelMakespan d σ := parallelMakespan_le_iff.mpr fun r ↦ by
    rw [machineLoad_update_of_ne d σ ilast hj'ne r]; split_ifs with hrj' hrσ
    · exact hj'_lt.le.trans (machineLoad_le_parallelMakespan d σ (σ i))
    · rw [hilast_σ]; exact (sub_le_self _ hd_ilast_pos.le).trans
        (machineLoad_le_parallelMakespan d σ (σ i))
    · exact machineLoad_le_parallelMakespan d σ r
  have hsq_le := hσ_sq τ hτ_mk
  have hdiff := sum_two_diff (fun r ↦ (machineLoad d τ r) ^ 2)
    (fun r ↦ (machineLoad d σ r) ^ 2) hj'ne fun r hrj' hrσ ↦ by
      dsimp only [τ]; rw [machineLoad_update_of_ne d σ ilast hj'ne r]; simp [hrj', hrσ]
  have hτ_j' : machineLoad d τ j' = machineLoad d σ j' + d ilast := by
    dsimp only [τ]; rw [machineLoad_update_of_ne d σ ilast hj'ne j']; simp
  have hτ_k : machineLoad d τ (σ ilast) = machineLoad d σ (σ ilast) - d ilast := by
    dsimp only [τ]; rw [machineLoad_update_of_ne d σ ilast hj'ne (σ ilast)]; simp [hj'ne.symm]
  rw [hτ_j', hτ_k, hilast_σ] at hdiff; nlinarith

/-- Exact realizability of `optParallelMakespan` by Graham's list scheduling: for every finite job
type `α`, `m ≥ 1`, and nonnegative processing times `d : α → ℝ`, there exists a duplicate-free
enumeration `L` of `α` with `listScheduleMakespan m d L = optParallelMakespan m d`. -/
theorem exists_list_listScheduleMakespan_eq_optParallelMakespan {α : Type*} [Fintype α]
    [DecidableEq α] (m : ℕ) [NeZero m] {d : α → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∃ L : List α, L.Nodup ∧ (∀ i : α, i ∈ L) ∧
      listScheduleMakespan m d L = optParallelMakespan m d := by
  obtain ⟨σ, hσ_opt, hσ_sq, hσ_anti⟩ := exists_lex_opt_assign m d
  let P := Finset.univ.filter (fun i : α ↦ 0 < d i)
  let Z := Finset.univ.filter (fun i : α ↦ d i = 0)
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let s (i : α) : ℝ := ∑ x ∈ P.filter (fun x ↦ σ x = σ i ∧ e x < e i), d x
  have hs_strict : ∀ {x y : α}, x ∈ P → σ x = σ y → e x < e y → s x < s y := fun hxP hσxy hexy ↦ by
    linarith [fiber_prefix_mono hd σ e hxP hσxy hexy, (Finset.mem_filter.mp hxP).2]
  have hs_add_le_load : ∀ {i : α}, i ∈ P → s i + d i ≤ machineLoad d σ (σ i) := fun {i} hiP ↦ by
    have hi_mem : i ∈ P.filter (fun x ↦ σ x = σ i) := Finset.mem_filter.mpr ⟨hiP, rfl⟩
    rw [← sum_pos_fiber_eq_machineLoad hd σ (σ i), ← Finset.add_sum_erase _ _ hi_mem, add_comm]
    refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_)
      fun z _ _ ↦ hd z) (d i)
    obtain ⟨hxP, hxσ, hxe⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨fun hEq ↦ (hEq ▸ hxe).false, Finset.mem_filter.mpr ⟨hxP, hxσ⟩⟩
  have hs_le_all : ∀ {i : α}, i ∈ P → ∀ j' : Fin m, s i ≤ machineLoad d σ j' :=
    fiber_start_le_all_loads hd hσ_sq e
  let key (x : α) : ℝ ×ₗ Fin m := toLex (s x, σ x)
  have hkey_inj : ∀ {x y : α}, x ∈ P → y ∈ P → key x = key y → x = y := fun {x y} hxP hyP hEq ↦ by
    obtain ⟨hs_eq, hσ_eq⟩ := Prod.mk.inj (ofLex_inj.mp hEq)
    rcases lt_trichotomy (e x) (e y) with hlt | heq | hgt
    · linarith [hs_strict hxP hσ_eq hlt]
    · exact e.injective heq
    · linarith [hs_strict hyP hσ_eq.symm hgt]
  let LP : List α := P.toList.mergeSort (fun x y ↦ decide (key x ≤ key y))
  have hLP_perm : LP.Perm P.toList := List.mergeSort_perm _ _
  have hLP_nodup : LP.Nodup := hLP_perm.nodup_iff.mpr (Finset.nodup_toList P)
  have hLP_mem : ∀ x : α, x ∈ LP ↔ x ∈ P := fun x ↦ hLP_perm.mem_iff.trans Finset.mem_toList
  have hLP_lt : LP.Pairwise (fun x y ↦ key x < key y) :=
    pairwise_lt_of_pairwise_le_of_nodup
      ((List.pairwise_mergeSort (le := fun x y : α ↦ decide (key x ≤ key y))
        (fun _ _ _ hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
        (fun a b ↦ by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (key a) (key b))
        P.toList).imp fun hab ↦ of_decide_eq_true hab) hLP_nodup
      fun hx hy hEq ↦ hkey_inj ((hLP_mem _).mp hx) ((hLP_mem _).mp hy) hEq
  have hsim : ∀ (L₂ L₁ : List α), L₁ ++ L₂ = LP →
      (∀ r : Fin m, listScheduleLoads m d L₁ r =
        ∑ x ∈ L₁.toFinset.filter (fun x ↦ σ x = r), d x) →
      ∀ r : Fin m, listScheduleLoads m d LP r =
        ∑ x ∈ LP.toFinset.filter (fun x ↦ σ x = r), d x := by
    intro L₂; induction L₂ with
    | nil => intro L₁ hEq hinv; rw [List.append_nil] at hEq; subst hEq; exact hinv
    | cons i L₂' ih =>
      intro L₁ hEq hinv
      have hpair_split := List.pairwise_append.mp (hEq ▸ hLP_lt)
      obtain ⟨hi_lt_L₂', _⟩ := List.pairwise_cons.mp hpair_split.2.1
      have hiP : i ∈ P := (hLP_mem i).mp (hEq ▸ List.mem_append_right L₁ List.mem_cons_self)
      have hL₁_fin : L₁.toFinset = P.filter (fun x ↦ key x < key i) := by
        ext x; simp only [List.mem_toFinset, Finset.mem_filter]
        refine ⟨fun hx ↦ ⟨(hLP_mem x).mp (hEq ▸ List.mem_append_left _ hx),
          hpair_split.2.2 x hx i List.mem_cons_self⟩, fun ⟨hxP, hkx⟩ ↦ ?_⟩
        rcases List.mem_append.mp (hEq ▸ (hLP_mem x).mpr hxP) with hx₁ | hx₂
        · exact hx₁
        · exact (List.mem_cons.mp hx₂).elim (fun h ↦ absurd (h ▸ hkx) (lt_irrefl _))
            fun hx₂' ↦ absurd (hkx.trans (hi_lt_L₂' x hx₂')) (lt_irrefl _)
      set curLoad := listScheduleLoads m d L₁
      have hcur : ∀ q : Fin m, curLoad q =
          ∑ x ∈ P.filter (fun x ↦ key x < key i ∧ σ x = q), d x := fun q ↦ by
        rw [hinv q, hL₁_fin, Finset.filter_filter]
      have hcur_own : curLoad (σ i) = s i := by
        rw [hcur (σ i)]; dsimp only [s]; congr 1; ext x
        simp only [Finset.mem_filter, key, Prod.Lex.lt_iff, ofLex_toLex]
        refine ⟨fun ⟨hxP, hlex, hxσ⟩ ↦ ⟨hxP, hxσ, ?_⟩,
          fun ⟨hxP, hxσ, hlt_e⟩ ↦ ⟨hxP, Or.inl (hs_strict hxP hxσ hlt_e), hxσ⟩⟩
        refine hlex.elim (fun hslt ↦ by_contra fun hge ↦ ?_) fun ⟨_, hσlt⟩ ↦ absurd hxσ hσlt.ne
        exact (eq_or_lt_of_le (not_lt.mp hge)).elim (fun heq ↦ hslt.ne (by rw [e.injective heq]))
          fun hgt ↦ by linarith [hs_strict hiP hxσ.symm hgt]
      have hcur_gt : ∀ q : Fin m, σ i < q → s i ≤ curLoad q := by
        intro q hq; rw [hcur q]
        have hfilt : P.filter (fun x ↦ key x < key i ∧ σ x = q) =
            (P.filter (fun x ↦ σ x = q)).filter (fun x ↦ s x < s i) := by
          ext x; simp only [Finset.mem_filter, key, Prod.Lex.lt_iff, ofLex_toLex]
          exact ⟨fun ⟨hxP, hslt, hxσ⟩ ↦ ⟨⟨hxP, hxσ⟩,
            hslt.elim id fun h ↦ absurd (hxσ ▸ h.2) (not_lt_of_gt hq)⟩,
            fun ⟨⟨hxP, hxσ⟩, hslt⟩ ↦ ⟨hxP, Or.inl hslt, hxσ⟩⟩
        rw [hfilt]
        rcases sum_downward_cut_dichotomy (fun _ ↦ rfl) hs_strict q (· < s i)
            (fun huv hv ↦ huv.trans_lt hv) with heq | ⟨_, _, hny, hsum⟩
        · rw [heq, sum_pos_fiber_eq_machineLoad hd σ q]; exact hs_le_all hiP q
        · rw [hsum]; exact not_lt.mp hny
      have hcur_lt : ∀ q : Fin m, q < σ i → s i < curLoad q := by
        intro q hq; rw [hcur q]
        have hfilt : P.filter (fun x ↦ key x < key i ∧ σ x = q) =
            (P.filter (fun x ↦ σ x = q)).filter (fun x ↦ s x ≤ s i) := by
          ext x; simp only [Finset.mem_filter, key, Prod.Lex.lt_iff, ofLex_toLex]
          exact ⟨fun ⟨hxP, hslt, hxσ⟩ ↦ ⟨⟨hxP, hxσ⟩, hslt.elim le_of_lt fun h ↦ h.1.le⟩,
            fun ⟨⟨hxP, hxσ⟩, hsle⟩ ↦
              ⟨hxP, (lt_or_eq_of_le hsle).imp id fun hseq ↦ ⟨hseq, hxσ ▸ hq⟩, hxσ⟩⟩
        rw [hfilt]
        rcases sum_downward_cut_dichotomy (fun _ ↦ rfl) hs_strict q (· ≤ s i)
            (fun huv hv ↦ huv.trans hv) with heq | ⟨_, _, hny, hsum⟩
        · rw [heq, sum_pos_fiber_eq_machineLoad hd σ q]
          linarith [hσ_anti hq, hs_add_le_load hiP, (Finset.mem_filter.mp hiP).2]
        · rw [hsum]; exact not_le.mp hny
      have hmin_eq : listMinMachine m curLoad = σ i := by
        rw [eq_comm, eq_listMinMachine_iff]; refine ⟨fun q ↦ ?_, fun q hqeq ↦ ?_⟩
        · rcases lt_trichotomy q (σ i) with hlt | rfl | hgt
          · rw [hcur_own]; exact (hcur_lt q hlt).le
          · exact le_rfl
          · rw [hcur_own]; exact hcur_gt q hgt
        · rw [hcur_own] at hqeq; by_contra! hlt_q; exact (hcur_lt q hlt_q).ne' hqeq
      refine ih (L₁ ++ [i]) (by simpa using hEq) fun r ↦ ?_
      have hi_not : i ∉ L₁.toFinset := by rw [hL₁_fin]; simp
      have htoFin : (L₁ ++ [i]).toFinset = insert i L₁.toFinset := by ext x; simp
      rw [listScheduleLoads_concat, listScheduleStep_def, hmin_eq, htoFin]
      rcases eq_or_ne r (σ i) with rfl | hrσ
      · have hfilt_ins : (insert i L₁.toFinset).filter (fun x ↦ σ x = σ i) =
            insert i (L₁.toFinset.filter (fun x ↦ σ x = σ i)) := by
          ext x; by_cases hxi : x = i <;> simp [hxi]
        have hi_not_filt : i ∉ L₁.toFinset.filter (fun x ↦ σ x = σ i) :=
          fun hm ↦ hi_not (Finset.mem_of_mem_filter i hm)
        rw [Function.update_self, hfilt_ins, Finset.sum_insert hi_not_filt, ← hinv (σ i), add_comm]
      · have hfilt_same : (insert i L₁.toFinset).filter (fun x ↦ σ x = r) =
            L₁.toFinset.filter (fun x ↦ σ x = r) := by
          ext x; by_cases hxi : x = i <;> simp [hxi, Ne.symm hrσ]
        rw [Function.update_of_ne hrσ, hfilt_same]; exact hinv r
  have hLP_loads : listScheduleLoads m d LP = machineLoad d σ := by
    ext r; have htoFin_LP : LP.toFinset = P := by ext x; simp [hLP_mem]
    rw [hsim LP [] rfl (by simp), htoFin_LP, sum_pos_fiber_eq_machineLoad hd σ r]
  let L : List α := Z.toList ++ LP
  have hL_nodup : L.Nodup := List.nodup_append.mpr ⟨Finset.nodup_toList Z, hLP_nodup,
    fun x hxZ y hyLP hxy ↦ by
      subst hxy; linarith [(Finset.mem_filter.mp (Finset.mem_toList.mp hxZ)).2,
        (Finset.mem_filter.mp ((hLP_mem x).mp hyLP)).2]⟩
  have hL_mem : ∀ x : α, x ∈ L := fun x ↦ List.mem_append.mpr <| (eq_or_lt_of_le (hd x)).imp
    (fun hx0 ↦ Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0.symm⟩))
    (fun hxpos ↦ (hLP_mem x).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxpos⟩))
  have hLZ_zero : listScheduleLoads m d Z.toList = 0 :=
    listScheduleLoadsAux_of_forall_eq_zero 0 fun x hx ↦
      (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  have hL_loads : listScheduleLoads m d L = machineLoad d σ := by
    rw [listScheduleLoads_def, listScheduleLoadsAux_append, ← listScheduleLoads_def, hLZ_zero,
      ← listScheduleLoads_def, hLP_loads]
  exact ⟨L, hL_nodup, hL_mem, by
    rw [listScheduleMakespan_def, hL_loads, ← parallelMakespan_def, hσ_opt]⟩

/-- Permutation corollary on `Fin n`: for `m ≥ 1` and nonnegative `d : Fin n → ℝ`, there exists a
job permutation `π : Equiv.Perm (Fin n)` such that `listScheduleMakespan m d (List.ofFn π)` achieves
`optParallelMakespan m d`. -/
theorem exists_perm_listScheduleMakespan_eq_optParallelMakespan (m n : ℕ) [NeZero m]
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∃ π : Equiv.Perm (Fin n), listScheduleMakespan m d (List.ofFn π) = optParallelMakespan m d := by
  obtain ⟨L, hnodup, hmem, hopt⟩ := exists_list_listScheduleMakespan_eq_optParallelMakespan m hd
  have hperm : L.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange n)).mpr fun i ↦ by simp [hmem i]
  have hlen : L.length = n := by rw [hperm.length_eq, List.length_finRange]
  let f : Fin n → Fin n := fun k ↦ L[k.val]'(k.isLt.trans_eq hlen.symm)
  have hinj_get : Function.Injective L.get := List.nodup_iff_injective_get.mp hnodup
  have hinj : Function.Injective f := fun a b hab ↦
    Fin.ext (Fin.mk.inj (hinj_get (a₁ := ⟨a.val, a.isLt.trans_eq hlen.symm⟩)
      (a₂ := ⟨b.val, b.isLt.trans_eq hlen.symm⟩) hab))
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hofFn : List.ofFn π = L :=
    List.ext_getElem (by rw [List.length_ofFn, hlen]) fun k _ _ ↦ by simp [π, f]
  exact ⟨π, hofFn.symm ▸ hopt⟩
end ListScheduleRealizability

/-! ### Non-vacuity and sharpness benchmark witnesses -/

section Witnesses
private lemma sup'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm ?_
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  rw [Finset.sup'_le_iff]; intro j _; fin_cases j <;> simp

/-- Three-machine sharpness counterexample (`m = 3`, `n = 3`) showing that universal fiber
nonemptiness (`nonempty_fiber_of_parallelMakespan_eq_optParallelMakespan`) genuinely requires
`m = 2`: on `d = ![1, 1, 10]`, every duration is strictly positive and `3 ≤ Fintype.card (Fin 3)`,
yet `σ = ![0, 0, 2]` achieves `optParallelMakespan 3 d = 10` while leaving machine `1`'s fiber
empty. -/
theorem fin3_m3_empty_fiber_witness :
    let d : Fin 3 → ℝ := ![1, 1, 10]; let σ : Fin 3 → Fin 3 := ![0, 0, 2]
    (∀ i : Fin 3, 0 < d i) ∧ optParallelMakespan 3 d = 10 ∧
      parallelMakespan d σ = optParallelMakespan 3 d ∧
      Finset.univ.filter (fun i : Fin 3 ↦ σ i = 1) = ∅ := by
  dsimp only; set d : Fin 3 → ℝ := ![1, 1, 10]; set σ : Fin 3 → Fin 3 := ![0, 0, 2]
  have hd_pos : ∀ i : Fin 3, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hσ_mk : parallelMakespan d σ = 10 := by
    refine le_antisymm (parallelMakespan_le_iff.mpr fun j ↦ ?_) ?_
    · rw [machineLoad_apply, Finset.sum_filter, Fin.sum_univ_three]; fin_cases j <;> norm_num [d, σ]
    · have h2 : machineLoad d σ 2 = 10 := by
        rw [machineLoad_apply, Finset.sum_filter, Fin.sum_univ_three]; norm_num [d, σ]
      linarith [machineLoad_le_parallelMakespan d σ 2]
  have hopt : optParallelMakespan 3 d = 10 :=
    le_antisymm ((optParallelMakespan_le_parallelMakespan d σ).trans_eq hσ_mk)
      (by simpa [d] using le_optParallelMakespan_of_nonneg 3 (fun k ↦ (hd_pos k).le) (2 : Fin 3))
  refine ⟨hd_pos, hopt, hσ_mk.trans hopt.symm, ?_⟩; ext i; fin_cases i <;> simp [σ]

/-- Four-job two-machine list-scheduling benchmark (`d = ![1, 2, 2, 3]`): the optimal makespan is
`4`, the suboptimal list order `[0, 1, 2, 3]` yields `listScheduleMakespan = 5 > 4`, and the LPT
order `[3, 1, 2, 0]` achieves the exact optimum `4`. -/
theorem fin4_listSchedule_witness :
    let d : Fin 4 → ℝ := ![1, 2, 2, 3]
    optParallelMakespan 2 d = 4 ∧ listScheduleMakespan 2 d [0, 1, 2, 3] = 5 ∧
      listScheduleMakespan 2 d [3, 1, 2, 0] = 4 := by
  dsimp only; set d : Fin 4 → ℝ := ![1, 2, 2, 3]; set σ₀ : Fin 4 → Fin 2 := ![0, 1, 1, 0]
  have hopt : optParallelMakespan 2 d = 4 := by
    refine le_antisymm ((optParallelMakespan_le_parallelMakespan d σ₀).trans ?_) ?_
    · rw [parallelMakespan_two_eq_max, machineLoad_apply, machineLoad_apply, Finset.sum_filter,
        Finset.sum_filter, Fin.sum_univ_four, Fin.sum_univ_four]; norm_num [d, σ₀]
    · have : ∑ i : Fin 4, d i = 8 := by simp [d, Fin.sum_univ_four]; norm_num
      linarith [sum_div_le_optParallelMakespan 2 d]
  refine ⟨hopt, ?_, ?_⟩ <;>
    { rw [listScheduleMakespan_def, sup'_fin_two]
      simp only [listScheduleLoads_def, listScheduleLoadsAux_cons, listScheduleLoadsAux_nil,
        listScheduleStep_def, listMinMachine_two_eq, d]; norm_num }

/-- Tightness witness for Graham's `(2 - 1 / m)` bound at `m = 2`: on `d = ![1, 1, 2]`,
`optParallelMakespan 2 d = 2` while `listScheduleMakespan 2 d [0, 1, 2] = 3`, attaining
`(2 - 1 / 2) * optParallelMakespan 2 d` with exact equality. -/
theorem fin3_graham_tight_witness :
    let d : Fin 3 → ℝ := ![1, 1, 2]
    optParallelMakespan 2 d = 2 ∧ listScheduleMakespan 2 d [0, 1, 2] = 3 ∧
      listScheduleMakespan 2 d [0, 1, 2] = (2 - 1 / (2 : ℝ)) * optParallelMakespan 2 d := by
  dsimp only; set d : Fin 3 → ℝ := ![1, 1, 2]; set σ₀ : Fin 3 → Fin 2 := ![0, 0, 1]
  have hopt : optParallelMakespan 2 d = 2 := by
    refine le_antisymm ((optParallelMakespan_le_parallelMakespan d σ₀).trans ?_) ?_
    · rw [parallelMakespan_two_eq_max, machineLoad_apply, machineLoad_apply, Finset.sum_filter,
        Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [d, σ₀]
    · have : ∑ i : Fin 3, d i = 4 := by simp [d, Fin.sum_univ_three]; norm_num
      linarith [sum_div_le_optParallelMakespan 2 d]
  have hlist : listScheduleMakespan 2 d [0, 1, 2] = 3 := by
    rw [listScheduleMakespan_def, sup'_fin_two]
    simp only [listScheduleLoads_def, listScheduleLoadsAux_cons, listScheduleLoadsAux_nil,
      listScheduleStep_def, listMinMachine_two_eq, d]; norm_num
  refine ⟨hopt, hlist, ?_⟩; rw [hlist, hopt]; norm_num
end Witnesses
end Scheduling
