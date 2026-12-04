/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Combinatorial.PeriodicScheduling.Defs

import PaperLib.Optimization.Combinatorial.PeriodicScheduling.Basic

/-!
# Time-Shift Invariance and the Shift-Sort-and-Match Algorithm

Cyclic time-shift invariance and the `O(n log n)` Shift-Sort-and-Match construction for the
Periodic Assignment Problem (`PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily`):

1. **Time-shift invariance (`PeriodicTask.shift`, `PeriodicTaskFamily.shift`)**: translating all
   task endpoints cyclically by `δ : ℝ` preserves task durations, pairwise transition times,
   assignment costs, worker counts, and PAP/FPAP optimality while translating active counts by `δ`.
2. **Boundary positivity at maximal load**: shifting to a maximizer `t*` of active load ensures
   `activeTaskCount 0 = systemLoad` and guarantees that no task starts or ends at `0`.
3. **Shift-Sort-and-Match (`PeriodicTaskFamily.shiftSortAndMatch`)**: sorting all `2n` shifted
   endpoints with end events placed before start events at equal timestamps and matching via a
   LIFO stack produces a periodic assignment attaining `workerCount σ = systemLoad`.
4. **Unconditional PAP characterization (`PeriodicTaskFamily.pap_optimality_tfae`)**: removes the
   existence assumption from `PeriodicTaskFamily.pap_optimality_tfae_of_exists`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

In `PaperLib.Optimization.PeriodicScheduling`:

- `PeriodicTask.shift`
- `PeriodicTaskFamily.shift`
- `PeriodicTaskFamily.shiftSortAndMatch`

## Main results

In `PaperLib.Optimization.PeriodicScheduling`:

- `PeriodicTaskFamily.exists_shift_activeTaskCount_eq_systemLoad`
- `PeriodicTaskFamily.shiftSortAndMatch_spec`
- `PeriodicTaskFamily.workerCount_shiftSortAndMatch`
- `PeriodicTaskFamily.isOptimalPAP_shiftSortAndMatch`
- `PeriodicTaskFamily.exists_workerCount_eq_systemLoad`
- `PeriodicTaskFamily.pap_optimality_tfae`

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

/-! ### 1. Cyclic Time-Shift Invariance -/

section ShiftInvariance

variable {T : ℝ}

/-- Cyclically shift a `T`-periodic task backward by `δ` modulo `T`. -/
noncomputable def PeriodicTask.shift (τ : PeriodicTask T) (δ : ℝ) : PeriodicTask T where
  startTime := modPeriod T (τ.startTime - δ)
  endTime := modPeriod T (τ.endTime - δ)
  startTime_nonneg := modPeriod_nonneg τ.period_pos _
  startTime_lt := modPeriod_lt τ.period_pos _
  endTime_nonneg := modPeriod_nonneg τ.period_pos _
  endTime_lt := modPeriod_lt τ.period_pos _
  ne_endTime := by
    intro h
    have hT := τ.period_pos
    have hsub : modPeriod T ((τ.startTime - δ) - (τ.endTime - δ)) = 0 := by
      rw [← modPeriod_sub_modPeriod_left hT, ← modPeriod_sub_modPeriod_right hT, h, sub_self,
        modPeriod_zero_right]
    have hsimp : (τ.startTime - δ) - (τ.endTime - δ) = τ.startTime - τ.endTime := by ring
    rw [hsimp, modPeriod_sub_eq_zero_iff hT τ.startTime_nonneg τ.startTime_lt
      τ.endTime_nonneg τ.endTime_lt] at hsub
    exact τ.ne_endTime hsub

@[simp]
lemma PeriodicTask.shift_startTime (τ : PeriodicTask T) (δ : ℝ) :
    (τ.shift δ).startTime = modPeriod T (τ.startTime - δ) := by rfl

@[simp]
lemma PeriodicTask.shift_endTime (τ : PeriodicTask T) (δ : ℝ) :
    (τ.shift δ).endTime = modPeriod T (τ.endTime - δ) := by rfl

/-- Definitional unfolding of `PeriodicTask.shift`. -/
lemma PeriodicTask.shift_def (τ : PeriodicTask T) (δ : ℝ) :
    τ.shift δ =
      { startTime := modPeriod T (τ.startTime - δ)
        endTime := modPeriod T (τ.endTime - δ)
        startTime_nonneg := modPeriod_nonneg τ.period_pos _
        startTime_lt := modPeriod_lt τ.period_pos _
        endTime_nonneg := modPeriod_nonneg τ.period_pos _
        endTime_lt := modPeriod_lt τ.period_pos _
        ne_endTime := by
          rw [← PeriodicTask.shift_startTime, ← PeriodicTask.shift_endTime]
          exact (τ.shift δ).ne_endTime } := by rfl

@[simp]
lemma PeriodicTask.shift_duration (τ : PeriodicTask T) (δ : ℝ) :
    (τ.shift δ).duration = τ.duration := by
  have hT := τ.period_pos
  rw [PeriodicTask.duration_def, PeriodicTask.duration_def,
    PeriodicTask.shift_endTime, PeriodicTask.shift_startTime,
    modPeriod_sub_modPeriod_left hT, modPeriod_sub_modPeriod_right hT]
  have heq : (τ.endTime - δ) - (τ.startTime - δ) = τ.endTime - τ.startTime := by ring
  rw [heq]

@[simp]
lemma PeriodicTask.shift_transitionTime (τ₁ τ₂ : PeriodicTask T) (δ : ℝ) :
    (τ₁.shift δ).transitionTime (τ₂.shift δ) = τ₁.transitionTime τ₂ := by
  have hT := τ₁.period_pos
  rw [PeriodicTask.transitionTime_def, PeriodicTask.transitionTime_def,
    PeriodicTask.shift_startTime, PeriodicTask.shift_endTime,
    modPeriod_sub_modPeriod_left hT, modPeriod_sub_modPeriod_right hT]
  have heq : (τ₂.startTime - δ) - (τ₁.endTime - δ) = τ₂.startTime - τ₁.endTime := by ring
  rw [heq]

@[simp]
lemma PeriodicTask.shift_memOpen (τ : PeriodicTask T) (δ t : ℝ) :
    (τ.shift δ).memOpen t ↔ τ.memOpen (t + δ) := by
  have hT := τ.period_pos
  rw [PeriodicTask.memOpen_iff, PeriodicTask.memOpen_iff,
    PeriodicTask.shift_startTime, PeriodicTask.shift_duration,
    modPeriod_sub_modPeriod_right hT]
  have heq : t - (τ.startTime - δ) = (t + δ) - τ.startTime := by ring
  rw [heq]

@[simp]
lemma PeriodicTask.shift_memClosedTransition (τ₁ τ₂ : PeriodicTask T) (δ t : ℝ) :
    (τ₁.shift δ).memClosedTransition (τ₂.shift δ) t ↔
      τ₁.memClosedTransition τ₂ (t + δ) := by
  have hT := τ₁.period_pos
  rw [PeriodicTask.memClosedTransition_iff, PeriodicTask.memClosedTransition_iff,
    PeriodicTask.shift_endTime, PeriodicTask.shift_transitionTime,
    modPeriod_sub_modPeriod_right hT]
  have heq : t - (τ₁.endTime - δ) = (t + δ) - τ₁.endTime := by ring
  rw [heq]

/-- Cyclically shift all tasks in a periodic task family backward by `δ`. -/
@[expose] noncomputable def PeriodicTaskFamily.shift {ι : Type*} (fam : PeriodicTaskFamily ι)
    (δ : ℝ) : PeriodicTaskFamily ι where
  period := fam.period
  period_pos := fam.period_pos
  task i := (fam.task i).shift δ

/-- Definitional unfolding of `PeriodicTaskFamily.shift`. -/
lemma PeriodicTaskFamily.shift_def {ι : Type*} (fam : PeriodicTaskFamily ι) (δ : ℝ) :
    fam.shift δ =
      { period := fam.period
        period_pos := fam.period_pos
        task := fun i ↦ (fam.task i).shift δ } := by rfl

@[simp]
lemma PeriodicTaskFamily.shift_period {ι : Type*} (fam : PeriodicTaskFamily ι) (δ : ℝ) :
    (fam.shift δ).period = fam.period := by rfl

@[simp]
lemma PeriodicTaskFamily.shift_task {ι : Type*} (fam : PeriodicTaskFamily ι) (δ : ℝ) (i : ι) :
    (fam.shift δ).task i = (fam.task i).shift δ := by rfl

variable {ι : Type*} [Fintype ι]

@[simp]
lemma PeriodicTaskFamily.shift_activeTaskCount (fam : PeriodicTaskFamily ι) (δ t : ℝ) :
    (fam.shift δ).activeTaskCount t = fam.activeTaskCount (t + δ) := by
  classical
  rw [PeriodicTaskFamily.activeTaskCount_def, PeriodicTaskFamily.activeTaskCount_def]
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter, and_congr_right_iff]
  intro _
  exact (fam.task i).shift_memOpen δ t

@[simp]
lemma PeriodicTaskFamily.shift_systemLoad (fam : PeriodicTaskFamily ι) (δ : ℝ) :
    (fam.shift δ).systemLoad = fam.systemLoad := by
  rw [PeriodicTaskFamily.systemLoad_def, PeriodicTaskFamily.systemLoad_def]
  congr 1
  ext n
  simp only [Set.mem_range, PeriodicTaskFamily.shift_activeTaskCount]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t + δ, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t - δ, by simpa using ht⟩⟩

@[simp]
lemma PeriodicTaskFamily.shift_totalTaskDuration (fam : PeriodicTaskFamily ι) (δ : ℝ) :
    (fam.shift δ).totalTaskDuration = fam.totalTaskDuration := by
  rw [PeriodicTaskFamily.totalTaskDuration_def, PeriodicTaskFamily.totalTaskDuration_def]
  exact Finset.sum_congr rfl fun i _ ↦ (fam.task i).shift_duration δ

@[simp]
lemma PeriodicTaskFamily.shift_assignmentCost (fam : PeriodicTaskFamily ι) (δ : ℝ)
    (σ : Equiv.Perm ι) :
    (fam.shift δ).assignmentCost σ = fam.assignmentCost σ := by
  rw [PeriodicTaskFamily.assignmentCost_def, PeriodicTaskFamily.assignmentCost_def]
  exact Finset.sum_congr rfl fun i _ ↦ (fam.task i).shift_transitionTime (fam.task (σ i)) δ

@[simp]
lemma PeriodicTaskFamily.shift_activeTransitionCount (fam : PeriodicTaskFamily ι) (δ : ℝ)
    (σ : Equiv.Perm ι) (t : ℝ) :
    (fam.shift δ).activeTransitionCount σ t = fam.activeTransitionCount σ (t + δ) := by
  classical
  rw [PeriodicTaskFamily.activeTransitionCount_def, PeriodicTaskFamily.activeTransitionCount_def]
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter, and_congr_right_iff]
  intro _
  exact (fam.task i).shift_memClosedTransition (fam.task (σ i)) δ t

@[simp]
lemma PeriodicTaskFamily.shift_workerCount (fam : PeriodicTaskFamily ι) (δ : ℝ)
    (σ : Equiv.Perm ι) :
    (fam.shift δ).workerCount σ = fam.workerCount σ := by
  have h1 := (fam.shift δ).workerCount_conservation σ
  have h2 := fam.workerCount_conservation σ
  rw [fam.shift_period, fam.shift_totalTaskDuration, fam.shift_assignmentCost] at h1
  have hmul : ((fam.shift δ).workerCount σ : ℝ) * fam.period =
      (fam.workerCount σ : ℝ) * fam.period := by linarith
  exact Nat.cast_injective (mul_right_cancel₀ fam.period_pos.ne' hmul)

@[simp]
lemma PeriodicTaskFamily.shift_isOptimalPAP (fam : PeriodicTaskFamily ι) (δ : ℝ)
    (σ : Equiv.Perm ι) :
    (fam.shift δ).IsOptimalPAP σ ↔ fam.IsOptimalPAP σ := by
  simp [PeriodicTaskFamily.isOptimalPAP_iff]

@[simp]
lemma PeriodicTaskFamily.shift_isOptimalFPAP (fam : PeriodicTaskFamily ι) (δ : ℝ)
    (σ : Equiv.Perm ι) :
    (fam.shift δ).IsOptimalFPAP σ ↔ fam.IsOptimalFPAP σ := by
  simp [PeriodicTaskFamily.isOptimalFPAP_iff]

/-- Every periodic task family admits a cyclic shift placing maximum load at time `0`. -/
theorem PeriodicTaskFamily.exists_shift_activeTaskCount_eq_systemLoad
    (fam : PeriodicTaskFamily ι) :
    ∃ δ : ℝ, (fam.shift δ).activeTaskCount 0 = fam.systemLoad := by
  obtain ⟨t, _, ht⟩ := fam.exists_activeTaskCount_eq_systemLoad
  refine ⟨t, ?_⟩
  simpa using ht

end ShiftInvariance

/-! ### 2. Boundary Positivity at Maximal Load -/

section BoundaryPositivity

private lemma memOpen_zero_iff_endTime_lt {T : ℝ} (τ : PeriodicTask T)
    (ha : τ.startTime ≠ 0) (hb : τ.endTime ≠ 0) :
    τ.memOpen 0 ↔ τ.endTime < τ.startTime := by
  have hT := τ.period_pos
  have ha_pos : 0 < τ.startTime := lt_of_le_of_ne τ.startTime_nonneg ha.symm
  have hb_pos : 0 < τ.endTime := lt_of_le_of_ne τ.endTime_nonneg hb.symm
  rw [τ.memOpen_iff, zero_sub, modPeriod_eq_add_of_neg hT (by linarith [τ.startTime_lt])
    (neg_neg_of_pos ha_pos)]
  rcases lt_trichotomy τ.startTime τ.endTime with hlt | heq | hgt
  · rw [τ.duration_eq_sub_of_lt hlt]
    constructor
    · rintro ⟨_, h2⟩; exfalso; linarith [τ.endTime_lt]
    · intro h; exfalso; linarith
  · exact absurd heq τ.ne_endTime
  · rw [τ.duration_eq_sub_add_of_gt hgt]
    exact ⟨fun _ ↦ hgt, fun _ ↦ ⟨by linarith [τ.startTime_lt], by linarith⟩⟩

private lemma startTime_pos_of_activeTaskCount_zero_eq_systemLoad
    {ι : Type*} [Fintype ι] (fam : PeriodicTaskFamily ι)
    (hload : fam.activeTaskCount 0 = fam.systemLoad) (i₀ : ι) :
    0 < (fam.task i₀).startTime := by
  classical
  by_contra hle
  push Not at hle
  have ha0 : (fam.task i₀).startTime = 0 := le_antisymm hle (fam.task i₀).startTime_nonneg
  have hb0 : 0 < (fam.task i₀).endTime :=
    lt_of_le_of_ne (fam.task i₀).endTime_nonneg (ha0 ▸ (fam.task i₀).ne_endTime)
  let posPts : Finset ℝ :=
    ({fam.period} : Finset ℝ) ∪
      (Finset.univ.image (fun i ↦ (fam.task i).startTime) |>.filter (0 < ·)) ∪
      (Finset.univ.image (fun i ↦ (fam.task i).endTime) |>.filter (0 < ·))
  have hpos_mem : fam.period ∈ posPts := by simp [posPts]
  have hpos_all : ∀ x ∈ posPts, 0 < x := by
    intro x hx
    simp only [posPts, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (rfl | ⟨⟨_, rfl⟩, hpos⟩) | ⟨⟨_, rfl⟩, hpos⟩
    · exact fam.period_pos
    · exact hpos
    · exact hpos
  let ε : ℝ := posPts.min' ⟨fam.period, hpos_mem⟩ / 2
  have hε_pos : 0 < ε := half_pos (hpos_all _ (Finset.min'_mem posPts ⟨fam.period, hpos_mem⟩))
  have hε_lt : ∀ x ∈ posPts, ε < x := fun x hx ↦
    lt_of_lt_of_le (half_lt_self (hpos_all _ (Finset.min'_mem posPts _)))
      (Finset.min'_le posPts x hx)
  have hε_T : ε < fam.period := hε_lt fam.period hpos_mem
  have hi₀_mem : (fam.task i₀).memOpen ε := by
    rw [(fam.task i₀).memOpen_iff_of_lt (ha0 ▸ hb0) hε_pos.le hε_T]
    refine ⟨by linarith, hε_lt _ ?_⟩
    simp only [posPts, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact Or.inr ⟨⟨i₀, rfl⟩, hb0⟩
  have hi₀_not : ¬ (fam.task i₀).memOpen 0 := by
    simpa [ha0] using (fam.task i₀).not_memOpen_startTime
  have hsub : Finset.univ.filter (fun i ↦ (fam.task i).memOpen 0) ⊂
      Finset.univ.filter (fun i ↦ (fam.task i).memOpen ε) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_mem⟩,
        fun h ↦ hi₀_not (Finset.mem_filter.mp h).2⟩
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have ha_ne : (fam.task i).startTime ≠ 0 :=
        fun h ↦ (fam.task i).not_memOpen_startTime (h ▸ hi.2)
      have hb_ne : (fam.task i).endTime ≠ 0 :=
        fun h ↦ (fam.task i).not_memOpen_endTime (h ▸ hi.2)
      have hgt : (fam.task i).endTime < (fam.task i).startTime :=
        (memOpen_zero_iff_endTime_lt (fam.task i) ha_ne hb_ne).mp hi.2
      rw [(fam.task i).memOpen_iff_of_gt hgt hε_pos.le hε_T]
      have hb_pos : 0 < (fam.task i).endTime :=
        lt_of_le_of_ne (fam.task i).endTime_nonneg hb_ne.symm
      refine Or.inl (hε_lt _ ?_)
      simp only [posPts, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact Or.inr ⟨⟨i, rfl⟩, hb_pos⟩
  have hcard : fam.activeTaskCount 0 < fam.activeTaskCount ε := by
    rw [fam.activeTaskCount_def, fam.activeTaskCount_def]
    exact Finset.card_lt_card hsub
  have hle_load := fam.activeTaskCount_le_systemLoad ε
  omega

private lemma endTime_pos_of_activeTaskCount_zero_eq_systemLoad
    {ι : Type*} [Fintype ι] (fam : PeriodicTaskFamily ι)
    (hload : fam.activeTaskCount 0 = fam.systemLoad) (i₀ : ι) :
    0 < (fam.task i₀).endTime := by
  classical
  by_contra hle
  push Not at hle
  have hb0 : (fam.task i₀).endTime = 0 := le_antisymm hle (fam.task i₀).endTime_nonneg
  have ha0 : 0 < (fam.task i₀).startTime :=
    lt_of_le_of_ne (fam.task i₀).startTime_nonneg (hb0 ▸ (fam.task i₀).ne_endTime.symm)
  let posPts : Finset ℝ :=
    ({fam.period} : Finset ℝ) ∪
      Finset.univ.image (fun i ↦ fam.period - (fam.task i).startTime) ∪
      Finset.univ.image (fun i ↦ fam.period - (fam.task i).endTime)
  have hpos_mem : fam.period ∈ posPts := by simp [posPts]
  have hpos_all : ∀ x ∈ posPts, 0 < x := by
    intro x hx
    simp only [posPts, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hx with (rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact fam.period_pos
    · exact sub_pos.mpr (fam.task i).startTime_lt
    · exact sub_pos.mpr (fam.task i).endTime_lt
  let ε : ℝ := posPts.min' ⟨fam.period, hpos_mem⟩ / 2
  have hε_pos : 0 < ε := half_pos (hpos_all _ (Finset.min'_mem posPts ⟨fam.period, hpos_mem⟩))
  have hε_lt : ∀ x ∈ posPts, ε < x := fun x hx ↦
    lt_of_lt_of_le (half_lt_self (hpos_all _ (Finset.min'_mem posPts _)))
      (Finset.min'_le posPts x hx)
  have hε_T : ε < fam.period := hε_lt fam.period hpos_mem
  let t : ℝ := fam.period - ε
  have ht0 : 0 ≤ t := by linarith
  have htT : t < fam.period := by linarith
  have hi₀_mem : (fam.task i₀).memOpen t := by
    rw [(fam.task i₀).memOpen_iff_of_gt (hb0 ▸ ha0) ht0 htT]
    refine Or.inr ?_
    have hlt : ε < fam.period - (fam.task i₀).startTime := by
      refine hε_lt _ ?_
      simp only [posPts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨i₀, rfl⟩)
    linarith
  have hi₀_not : ¬ (fam.task i₀).memOpen 0 := by
    simpa [hb0] using (fam.task i₀).not_memOpen_endTime
  have hsub : Finset.univ.filter (fun i ↦ (fam.task i).memOpen 0) ⊂
      Finset.univ.filter (fun i ↦ (fam.task i).memOpen t) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_mem⟩,
        fun h ↦ hi₀_not (Finset.mem_filter.mp h).2⟩
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have ha_ne : (fam.task i).startTime ≠ 0 :=
        fun h ↦ (fam.task i).not_memOpen_startTime (h ▸ hi.2)
      have hb_ne : (fam.task i).endTime ≠ 0 :=
        fun h ↦ (fam.task i).not_memOpen_endTime (h ▸ hi.2)
      have hgt : (fam.task i).endTime < (fam.task i).startTime :=
        (memOpen_zero_iff_endTime_lt (fam.task i) ha_ne hb_ne).mp hi.2
      rw [(fam.task i).memOpen_iff_of_gt hgt ht0 htT]
      refine Or.inr ?_
      have hlt : ε < fam.period - (fam.task i).startTime := by
        refine hε_lt _ ?_
        simp only [posPts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨i, rfl⟩)
      linarith
  have hcard : fam.activeTaskCount 0 < fam.activeTaskCount t := by
    rw [fam.activeTaskCount_def, fam.activeTaskCount_def]
    exact Finset.card_lt_card hsub
  have hle_load := fam.activeTaskCount_le_systemLoad t
  omega

end BoundaryPositivity

/-! ### 3. Shift-Sort-and-Match Stack Construction -/

section ShiftSortMatch

private lemma activeTaskCount_add_eps_sub_zero {ι : Type*} [Fintype ι]
    (fam : PeriodicTaskFamily ι)
    (ha_pos : ∀ i : ι, 0 < (fam.task i).startTime)
    (hb_pos : ∀ i : ι, 0 < (fam.task i).endTime)
    {x : ℝ} (hx0 : 0 < x) (hxT : x < fam.period) :
    ∃ t ∈ Set.Ioo x fam.period,
      (fam.activeTaskCount t : ℤ) - (fam.activeTaskCount 0 : ℤ) =
        (#(Finset.univ.filter (fun i ↦ (fam.task i).startTime ≤ x)) : ℤ) -
        (#(Finset.univ.filter (fun i ↦ (fam.task i).endTime ≤ x)) : ℤ) := by
  classical
  let posPts : Finset ℝ :=
    ({fam.period - x} : Finset ℝ) ∪
      (Finset.univ.image (fun i ↦ (fam.task i).startTime - x) |>.filter (0 < ·)) ∪
      (Finset.univ.image (fun i ↦ (fam.task i).endTime - x) |>.filter (0 < ·))
  have hpos_mem : fam.period - x ∈ posPts := by simp [posPts]
  have hpos_all : ∀ d ∈ posPts, 0 < d := by
    intro d hd
    simp only [posPts, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_image, Finset.mem_univ, true_and] at hd
    rcases hd with (rfl | ⟨⟨_, rfl⟩, hpos⟩) | ⟨⟨_, rfl⟩, hpos⟩
    · exact sub_pos.mpr hxT
    · exact hpos
    · exact hpos
  let ε : ℝ := posPts.min' ⟨fam.period - x, hpos_mem⟩ / 2
  have hε_pos : 0 < ε := half_pos (hpos_all _ (Finset.min'_mem posPts ⟨fam.period - x, hpos_mem⟩))
  have hε_lt : ∀ d ∈ posPts, ε < d := fun d hd ↦
    lt_of_lt_of_le (half_lt_self (hpos_all _ (Finset.min'_mem posPts _)))
      (Finset.min'_le posPts d hd)
  let t : ℝ := x + ε
  have ht_x : x < t := by linarith
  have ht_T : t < fam.period := by
    have hlt := hε_lt (fam.period - x) hpos_mem
    linarith
  have ht0 : 0 ≤ t := by linarith
  refine ⟨t, ⟨ht_x, ht_T⟩, ?_⟩
  have hpt : ∀ i : ι,
      (@ite ℤ ((fam.task i).memOpen t) (Classical.propDecidable _) 1 0) -
      (@ite ℤ ((fam.task i).memOpen 0) (Classical.propDecidable _) 1 0) =
      (@ite ℤ ((fam.task i).startTime ≤ x) (Classical.propDecidable _) 1 0) -
      (@ite ℤ ((fam.task i).endTime ≤ x) (Classical.propDecidable _) 1 0) := by
    intro i
    have ha_iff : (fam.task i).startTime < t ↔ (fam.task i).startTime ≤ x := by
      constructor
      · intro hlt
        by_contra hnot
        push Not at hnot
        have hd : ε < (fam.task i).startTime - x := by
          refine hε_lt _ ?_
          simp only [posPts, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact Or.inl (Or.inr ⟨⟨i, rfl⟩, sub_pos.mpr hnot⟩)
        linarith
      · intro hle; linarith
    have hb_iff : t < (fam.task i).endTime ↔ x < (fam.task i).endTime := by
      constructor
      · intro hlt; linarith
      · intro hgt
        have hd : ε < (fam.task i).endTime - x := by
          refine hε_lt _ ?_
          simp only [posPts, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨⟨i, rfl⟩, sub_pos.mpr hgt⟩
        linarith
    rcases lt_trichotomy (fam.task i).startTime (fam.task i).endTime with hlt | heq | hgt
    · have h0 : ¬ (fam.task i).memOpen 0 := by
        rw [memOpen_zero_iff_endTime_lt (fam.task i) (ha_pos i).ne' (hb_pos i).ne']
        exact not_lt.mpr hlt.le
      rw [(fam.task i).memOpen_iff_of_lt hlt ht0 ht_T, ha_iff, hb_iff]
      by_cases ha : (fam.task i).startTime ≤ x <;> by_cases hb : (fam.task i).endTime ≤ x
      · have hnot : ¬ x < (fam.task i).endTime := not_lt.mpr hb
        simp [h0, ha, hb, hnot]
      · have hlt_b : x < (fam.task i).endTime := not_le.mp hb
        simp [h0, ha, hb, hlt_b]
      · exfalso; linarith
      · have hlt_b : x < (fam.task i).endTime := not_le.mp hb
        simp [h0, ha, hb, hlt_b]
    · exact absurd heq (fam.task i).ne_endTime
    · have h0 : (fam.task i).memOpen 0 :=
        (memOpen_zero_iff_endTime_lt (fam.task i) (ha_pos i).ne' (hb_pos i).ne').mpr hgt
      rw [(fam.task i).memOpen_iff_of_gt hgt ht0 ht_T, hb_iff, ha_iff]
      by_cases ha : (fam.task i).startTime ≤ x <;> by_cases hb : (fam.task i).endTime ≤ x
      · have hnot : ¬ x < (fam.task i).endTime := not_lt.mpr hb
        simp [h0, ha, hb, hnot]
      · exfalso; linarith
      · have hnot : ¬ x < (fam.task i).endTime := not_lt.mpr hb
        simp [h0, ha, hb, hnot]
      · have hlt_b : x < (fam.task i).endTime := not_le.mp hb
        simp [h0, ha, hb, hlt_b]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl (fun i _ ↦ hpt i)
  simp only [Finset.sum_sub_distrib] at hsum
  simp_rw [fam.activeTaskCount_def, Finset.card_filter]
  push_cast
  convert hsum

private lemma card_start_le_card_end_of_activeTaskCount_zero_eq_systemLoad
    {ι : Type*} [Fintype ι] (fam : PeriodicTaskFamily ι)
    (hload : fam.activeTaskCount 0 = fam.systemLoad) (x : ℝ) :
    @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).startTime ≤ x)
      (Classical.decPred _) Finset.univ) ≤
    @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).endTime ≤ x)
      (Classical.decPred _) Finset.univ) := by
  classical
  rcases le_or_gt x 0 with hx0 | hx0
  · have h1 : (Finset.univ.filter (fun i : ι ↦ (fam.task i).startTime ≤ x)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hle
      have hpos := startTime_pos_of_activeTaskCount_zero_eq_systemLoad fam hload i
      linarith
    convert Nat.zero_le _
    rw [Finset.card_eq_zero]
    convert h1
  · rcases lt_or_ge x fam.period with hxT | hxT
    · have ha_pos := startTime_pos_of_activeTaskCount_zero_eq_systemLoad fam hload
      have hb_pos := endTime_pos_of_activeTaskCount_zero_eq_systemLoad fam hload
      obtain ⟨t, _, hdiff⟩ := activeTaskCount_add_eps_sub_zero fam ha_pos hb_pos hx0 hxT
      have hle_load : fam.activeTaskCount t ≤ fam.systemLoad := fam.activeTaskCount_le_systemLoad t
      have hle_int : (fam.activeTaskCount t : ℤ) - (fam.activeTaskCount 0 : ℤ) ≤ 0 := by omega
      have hle_cards : (#(Finset.univ.filter (fun i ↦ (fam.task i).startTime ≤ x)) : ℤ) ≤
          (#(Finset.univ.filter (fun i ↦ (fam.task i).endTime ≤ x)) : ℤ) := by
        linarith only [hdiff, hle_int]
      have hnat : #(Finset.univ.filter (fun i ↦ (fam.task i).startTime ≤ x)) ≤
          #(Finset.univ.filter (fun i ↦ (fam.task i).endTime ≤ x)) := Int.ofNat_le.mp hle_cards
      convert hnat
    · have h1 : (Finset.univ.filter (fun i : ι ↦ (fam.task i).startTime ≤ x)) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro i _
        exact le_trans (fam.task i).startTime_lt.le hxT
      have h2 : (Finset.univ.filter (fun i : ι ↦ (fam.task i).endTime ≤ x)) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro i _
        exact le_trans (fam.task i).endTime_lt.le hxT
      have hc1 : @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).startTime ≤ x)
          (Classical.decPred _) Finset.univ) = Fintype.card ι := by
        trans (Finset.univ.filter (fun i : ι ↦ (fam.task i).startTime ≤ x)).card
        · congr 1
        · rw [h1, Finset.card_univ]
      have hc2 : @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).endTime ≤ x)
          (Classical.decPred _) Finset.univ) = Fintype.card ι := by
        trans (Finset.univ.filter (fun i : ι ↦ (fam.task i).endTime ≤ x)).card
        · congr 1
        · rw [h2, Finset.card_univ]
      rw [hc1, hc2]

private lemma card_start_lt_card_end_lt_of_activeTaskCount_zero_eq_systemLoad
    {ι : Type*} [Fintype ι] (fam : PeriodicTaskFamily ι)
    (hload : fam.activeTaskCount 0 = fam.systemLoad) (x : ℝ) :
    @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).startTime < x)
      (Classical.decPred _) Finset.univ) ≤
    @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).endTime < x)
      (Classical.decPred _) Finset.univ) := by
  classical
  let posPts : Finset ℝ :=
    ({(1 : ℝ)} : Finset ℝ) ∪
      (Finset.univ.image (fun i ↦ x - (fam.task i).startTime) |>.filter (0 < ·)) ∪
      (Finset.univ.image (fun i ↦ x - (fam.task i).endTime) |>.filter (0 < ·))
  have hpos_mem : (1 : ℝ) ∈ posPts := by simp [posPts]
  have hpos_all : ∀ d ∈ posPts, 0 < d := by
    intro d hd
    simp only [posPts, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_image, Finset.mem_univ, true_and] at hd
    rcases hd with (rfl | ⟨⟨_, rfl⟩, hpos⟩) | ⟨⟨_, rfl⟩, hpos⟩
    · exact zero_lt_one
    · exact hpos
    · exact hpos
  let ε : ℝ := posPts.min' ⟨1, hpos_mem⟩ / 2
  have hε_pos : 0 < ε := half_pos (hpos_all _ (Finset.min'_mem posPts ⟨1, hpos_mem⟩))
  have hε_lt : ∀ d ∈ posPts, ε < d := fun d hd ↦
    lt_of_lt_of_le (half_lt_self (hpos_all _ (Finset.min'_mem posPts _)))
      (Finset.min'_le posPts d hd)
  let x' : ℝ := x - ε
  have ha_eq : @Finset.filter ι (fun i ↦ (fam.task i).startTime < x)
      (Classical.decPred _) Finset.univ =
      @Finset.filter ι (fun i ↦ (fam.task i).startTime ≤ x')
      (Classical.decPred _) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      have hd : ε < x - (fam.task i).startTime := by
        refine hε_lt _ ?_
        simp only [posPts, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨⟨i, rfl⟩, sub_pos.mpr hlt⟩)
      linarith
    · intro hle; linarith
  have hb_eq : @Finset.filter ι (fun i ↦ (fam.task i).endTime < x)
      (Classical.decPred _) Finset.univ =
      @Finset.filter ι (fun i ↦ (fam.task i).endTime ≤ x')
      (Classical.decPred _) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      have hd : ε < x - (fam.task i).endTime := by
        refine hε_lt _ ?_
        simp only [posPts, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨⟨i, rfl⟩, sub_pos.mpr hlt⟩
      linarith
    · intro hle; linarith
  rw [ha_eq, hb_eq]
  exact card_start_le_card_end_of_activeTaskCount_zero_eq_systemLoad fam hload x'

private structure SchedEvent (ι : Type*) where
  time : ℝ
  isStart : Bool
  task : ι

private def schedEventKey {ι : Type*} (idx : ι → ℕ) (e : SchedEvent ι) : ℝ ×ₗ Bool ×ₗ ℕ :=
  toLex (e.time, toLex (e.isStart, idx e.task))

private def matchEventsAux {ι : Type*} :
    List (SchedEvent ι) → List ι → List (ι × ι) → List (ι × ι)
  | [], _, acc => acc
  | e :: rest, stack, acc =>
    if e.isStart then
      match stack with
      | [] => matchEventsAux rest [] acc
      | i :: s => matchEventsAux rest s ((i, e.task) :: acc)
    else
      matchEventsAux rest (e.task :: stack) acc

private lemma matchEventsAux_spec {ι : Type*} (endTime startTime : ι → ℝ) :
    ∀ (l : List (SchedEvent ι)) (stack : List ι) (acc : List (ι × ι)),
      (∀ e ∈ l, e.isStart = false → endTime e.task = e.time) →
      (∀ e ∈ l, e.isStart = true → startTime e.task = e.time) →
      (∀ i ∈ stack, ∀ e ∈ l, endTime i ≤ e.time) →
      (∀ p ∈ acc, endTime p.1 ≤ startTime p.2) →
      (∀ p : List (SchedEvent ι), p <+: l →
        (p.filter (fun e ↦ !e.isStart)).length + stack.length ≥
          (p.filter (fun e ↦ e.isStart)).length) →
      (l.filter (fun e ↦ !e.isStart)).length + stack.length =
        (l.filter (fun e ↦ e.isStart)).length →
      List.Pairwise (fun e₁ e₂ : SchedEvent ι ↦ e₁.time ≤ e₂.time) l →
      (∀ p ∈ matchEventsAux l stack acc, endTime p.1 ≤ startTime p.2) ∧
        List.Perm ((matchEventsAux l stack acc).map Prod.fst)
          ((stack ++ (l.filter (fun e ↦ !e.isStart)).map SchedEvent.task) ++ acc.map Prod.fst) ∧
        List.Perm ((matchEventsAux l stack acc).map Prod.snd)
          ((l.filter (fun e ↦ e.isStart)).map SchedEvent.task ++ acc.map Prod.snd) := by
  intro l
  induction l with
  | nil =>
    intro stack acc _ _ _ hacc _ hbal _
    simp only [List.filter_nil, List.length_nil, zero_add] at hbal
    have hstack : stack = [] := List.eq_nil_of_length_eq_zero hbal
    subst hstack
    simpa [matchEventsAux] using hacc
  | cons e rest ih =>
    intro stack acc hend hstart hstack_le hacc hpref hbal hsorted
    have hend_rest : ∀ e' ∈ rest, e'.isStart = false → endTime e'.task = e'.time :=
      fun e' he' ↦ hend e' (List.mem_cons_of_mem e he')
    have hstart_rest : ∀ e' ∈ rest, e'.isStart = true → startTime e'.task = e'.time :=
      fun e' he' ↦ hstart e' (List.mem_cons_of_mem e he')
    have hsorted_rest : List.Pairwise (fun e₁ e₂ : SchedEvent ι ↦ e₁.time ≤ e₂.time) rest :=
      (List.pairwise_cons.mp hsorted).2
    have he_le_rest : ∀ e' ∈ rest, e.time ≤ e'.time := (List.pairwise_cons.mp hsorted).1
    cases he_flag : e.isStart
    · simp only [matchEventsAux, he_flag, Bool.false_eq_true, ↓reduceIte]
      have hstack_le' : ∀ i ∈ e.task :: stack, ∀ e' ∈ rest, endTime i ≤ e'.time := by
        intro i hi e' he'
        rcases List.mem_cons.mp hi with rfl | hi_s
        · rw [hend e List.mem_cons_self he_flag]
          exact he_le_rest e' he'
        · exact hstack_le i hi_s e' (List.mem_cons_of_mem e he')
      have hpref' : ∀ p : List (SchedEvent ι), p <+: rest →
          (p.filter (fun e' ↦ !e'.isStart)).length + (e.task :: stack).length ≥
            (p.filter (fun e' ↦ e'.isStart)).length := by
        intro p hp
        have h := hpref (e :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
        simp only [List.filter_cons, he_flag, Bool.not_false, ↓reduceIte,
          Bool.false_eq_true, List.length_cons] at h ⊢
        omega
      have hbal' : (rest.filter (fun e' ↦ !e'.isStart)).length + (e.task :: stack).length =
          (rest.filter (fun e' ↦ e'.isStart)).length := by
        simp only [List.filter_cons, he_flag, Bool.not_false, ↓reduceIte,
          Bool.false_eq_true, List.length_cons] at hbal ⊢
        omega
      obtain ⟨h1, h2, h3⟩ :=
        ih (e.task :: stack) acc hend_rest hstart_rest hstack_le' hacc hpref' hbal' hsorted_rest
      refine ⟨h1, ?_, ?_⟩
      · simp only [List.filter_cons, he_flag, Bool.not_false, ↓reduceIte, List.map_cons]
        have hmid : List.Perm
            (((e.task :: stack) ++ (rest.filter (fun e' ↦ !e'.isStart)).map SchedEvent.task) ++
              acc.map Prod.fst)
            ((stack ++ e.task :: (rest.filter (fun e' ↦ !e'.isStart)).map SchedEvent.task) ++
              acc.map Prod.fst) :=
          List.Perm.append_right (acc.map Prod.fst) List.perm_middle.symm
        exact h2.trans hmid
      · simp only [List.filter_cons, he_flag, Bool.false_eq_true, ↓reduceIte]
        exact h3
    · simp only [matchEventsAux, he_flag, ↓reduceIte]
      have hhead : ([e].filter (fun e' ↦ !e'.isStart)).length + stack.length ≥
          ([e].filter (fun e' ↦ e'.isStart)).length :=
        hpref [e] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
      simp only [List.filter_cons, he_flag, Bool.not_true, Bool.false_eq_true, List.filter_nil,
        List.length_nil, zero_add, ↓reduceIte, List.length_cons] at hhead
      rcases stack with _ | ⟨i, s⟩
      · simp at hhead
      · have hi_le : endTime i ≤ startTime e.task := by
          rw [hstart e List.mem_cons_self he_flag]
          exact hstack_le i List.mem_cons_self e List.mem_cons_self
        have hacc' : ∀ p ∈ (i, e.task) :: acc, endTime p.1 ≤ startTime p.2 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp_acc
          · exact hi_le
          · exact hacc p hp_acc
        have hstack_le' : ∀ i' ∈ s, ∀ e' ∈ rest, endTime i' ≤ e'.time :=
          fun i' hi' e' he' ↦ hstack_le i' (List.mem_cons_of_mem i hi') e'
            (List.mem_cons_of_mem e he')
        have hpref' : ∀ p : List (SchedEvent ι), p <+: rest →
            (p.filter (fun e' ↦ !e'.isStart)).length + s.length ≥
              (p.filter (fun e' ↦ e'.isStart)).length := by
          intro p hp
          have h := hpref (e :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
          simp only [List.filter_cons, he_flag, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at h ⊢
          omega
        have hbal' : (rest.filter (fun e' ↦ !e'.isStart)).length + s.length =
            (rest.filter (fun e' ↦ e'.isStart)).length := by
          simp only [List.filter_cons, he_flag, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at hbal ⊢
          omega
        obtain ⟨h1, h2, h3⟩ :=
          ih s ((i, e.task) :: acc) hend_rest hstart_rest hstack_le' hacc' hpref' hbal' hsorted_rest
        refine ⟨h1, ?_, ?_⟩
        · simp only [List.filter_cons, he_flag, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.map_cons] at h2 ⊢
          exact h2.trans List.perm_middle
        · simp only [List.filter_cons, he_flag, ↓reduceIte, List.map_cons] at h3 ⊢
          exact h3.trans List.perm_middle

private lemma eq_of_mem_of_nodup_map_snd {α β : Type*} :
    ∀ {l : List (α × β)}, (l.map Prod.snd).Nodup →
      ∀ {a₁ a₂ : α} {b : β}, (a₁, b) ∈ l → (a₂, b) ∈ l → a₁ = a₂
  | [], _, _, _, _, h1, _ => absurd h1 List.not_mem_nil
  | (a, b') :: t, hnodup, a₁, a₂, b, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · exact (Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
      exact absurd (List.mem_map.mpr ⟨(a₂, b), h2', rfl⟩) hnodup.1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
      exact absurd (List.mem_map.mpr ⟨(a₁, b), h1', rfl⟩) hnodup.1
    · exact eq_of_mem_of_nodup_map_snd hnodup.2 h1' h2'

private lemma perm_of_pair_list {ι : Type*} [Fintype ι]
    (pairs : List (ι × ι))
    (hfst : List.Perm (pairs.map Prod.fst) Finset.univ.toList)
    (hsnd : List.Perm (pairs.map Prod.snd) Finset.univ.toList) :
    ∃ σ : Equiv.Perm ι, ∀ i : ι, (i, σ i) ∈ pairs := by
  classical
  have hnodup_snd : (pairs.map Prod.snd).Nodup := hsnd.nodup_iff.mpr (Finset.nodup_toList _)
  have hex : ∀ i : ι, ∃ j : ι, (i, j) ∈ pairs := by
    intro i
    have hi : i ∈ pairs.map Prod.fst := hfst.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ i))
    obtain ⟨⟨i', j⟩, hij, rfl⟩ := List.mem_map.mp hi
    exact ⟨j, hij⟩
  choose f hf using hex
  have hinj : Injective f := by
    intro i₁ i₂ heq
    have hp1 := hf i₁
    have hp2 := hf i₂
    rw [heq] at hp1
    exact eq_of_mem_of_nodup_map_snd hnodup_snd hp1 hp2
  let σ : Equiv.Perm ι := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, rfl⟩)
  exact ⟨σ, hf⟩

end ShiftSortMatch

/-- Existence of a maximal-load shift and stack-matched permutation for `fam`. -/
private lemma exists_shiftSortAndMatch {ι : Type*} [Fintype ι]
    (fam : PeriodicTaskFamily ι) :
    ∃ σ : Equiv.Perm ι, ∃ δ : ℝ,
      (fam.shift δ).activeTaskCount 0 = fam.systemLoad ∧
        ∀ i : ι, ((fam.shift δ).task i).endTime ≤ ((fam.shift δ).task (σ i)).startTime := by
  classical
  let δ := Classical.choose fam.exists_shift_activeTaskCount_eq_systemLoad
  let fam' := fam.shift δ
  let idx : ι → ℕ := fun i ↦ (Fintype.equivFin ι i).1
  let key : SchedEvent ι → ℝ ×ₗ Bool ×ₗ ℕ := schedEventKey idx
  let rawEvents : List (SchedEvent ι) :=
    Finset.univ.toList.flatMap fun i ↦
      [⟨(fam'.task i).endTime, false, i⟩, ⟨(fam'.task i).startTime, true, i⟩]
  let sorted : List (SchedEvent ι) :=
    rawEvents.mergeSort (fun e₁ e₂ ↦ decide (key e₁ ≤ key e₂))
  let pairs := matchEventsAux sorted [] []
  have hload : fam'.activeTaskCount 0 = fam.systemLoad :=
    Classical.choose_spec fam.exists_shift_activeTaskCount_eq_systemLoad
  have hload' : fam'.activeTaskCount 0 = fam'.systemLoad := by
    rw [hload, fam.shift_systemLoad]
  have hle_total : ∀ e₁ e₂ : SchedEvent ι,
      (decide (key e₁ ≤ key e₂) || decide (key e₂ ≤ key e₁)) = true := by
    intro e₁ e₂
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hle_trans : ∀ e₁ e₂ e₃ : SchedEvent ι,
      decide (key e₁ ≤ key e₂) = true → decide (key e₂ ≤ key e₃) = true →
        decide (key e₁ ≤ key e₃) = true := by
    intro e₁ e₂ e₃ h1 h2
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    exact le_trans h1 h2
  have hperm_sorted : List.Perm sorted rawEvents := List.mergeSort_perm rawEvents _
  have hpairwise_sorted : List.Pairwise (fun e₁ e₂ : SchedEvent ι ↦ key e₁ ≤ key e₂) sorted := by
    simpa [decide_eq_true_eq] using List.pairwise_mergeSort hle_trans hle_total rawEvents
  have hsorted_time : List.Pairwise (fun e₁ e₂ : SchedEvent ι ↦ e₁.time ≤ e₂.time) sorted :=
    hpairwise_sorted.imp (fun h ↦ (Prod.Lex.toLex_le_toLex.mp h).elim le_of_lt (fun h' ↦ h'.1.le))
  have hraw_nodup : rawEvents.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      intro heq
      exact Bool.false_ne_true (congrArg SchedEvent.isStart heq)
    · refine (Finset.nodup_toList _).imp_of_mem ?_
      intro i₁ _ _ _ hne
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro e h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · exact hne (congrArg SchedEvent.task h2)
      · exact Bool.false_ne_true (congrArg SchedEvent.isStart h2)
      · exact Bool.false_ne_true (congrArg SchedEvent.isStart h2).symm
      · exact hne (congrArg SchedEvent.task h2)
  have hsorted_nodup : sorted.Nodup := hperm_sorted.nodup_iff.mpr hraw_nodup
  have hend_raw : ∀ e ∈ rawEvents, e.isStart = false → (fam'.task e.task).endTime = e.time := by
    intro e he hflag
    rw [List.mem_flatMap] at he
    obtain ⟨i, _, hi⟩ := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rfl
    · simp at hflag
  have hstart_raw : ∀ e ∈ rawEvents, e.isStart = true → (fam'.task e.task).startTime = e.time := by
    intro e he hflag
    rw [List.mem_flatMap] at he
    obtain ⟨i, _, hi⟩ := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simp at hflag
    · rfl
  have hend : ∀ e ∈ sorted, e.isStart = false → (fam'.task e.task).endTime = e.time :=
    fun e he ↦ hend_raw e (hperm_sorted.mem_iff.mp he)
  have hstart : ∀ e ∈ sorted, e.isStart = true → (fam'.task e.task).startTime = e.time :=
    fun e he ↦ hstart_raw e (hperm_sorted.mem_iff.mp he)
  have hfilter_end_raw :
      (rawEvents.filter (fun e ↦ !e.isStart)).map SchedEvent.task = Finset.univ.toList := by
    rw [List.filter_flatMap, List.map_flatMap]
    simp only [List.filter_cons, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      List.filter_nil, List.map_cons, ↓reduceIte]
    exact List.flatMap_singleton' _
  have hfilter_start_raw :
      (rawEvents.filter (fun e ↦ e.isStart)).map SchedEvent.task = Finset.univ.toList := by
    rw [List.filter_flatMap, List.map_flatMap]
    simp only [List.filter_cons, Bool.false_eq_true, List.filter_nil,
      List.map_cons, ↓reduceIte]
    exact List.flatMap_singleton' _
  have hfilter_end :
      List.Perm ((sorted.filter (fun e ↦ !e.isStart)).map SchedEvent.task) Finset.univ.toList :=
    ((hperm_sorted.filter _).map _).trans (by rw [hfilter_end_raw])
  have hfilter_start :
      List.Perm ((sorted.filter (fun e ↦ e.isStart)).map SchedEvent.task) Finset.univ.toList :=
    ((hperm_sorted.filter _).map _).trans (by rw [hfilter_start_raw])
  have hbal : (sorted.filter (fun e ↦ !e.isStart)).length + ([] : List ι).length =
      (sorted.filter (fun e ↦ e.isStart)).length := by
    have h1 := hfilter_end.length_eq
    have h2 := hfilter_start.length_eq
    simp only [List.length_map, List.length_nil, add_zero] at h1 h2 ⊢
    omega
  have hpref : ∀ p : List (SchedEvent ι), p <+: sorted →
      (p.filter (fun e ↦ !e.isStart)).length + ([] : List ι).length ≥
        (p.filter (fun e ↦ e.isStart)).length := by
    intro p hp
    simp only [List.length_nil, add_zero]
    rcases p with _ | ⟨hd, tl⟩
    · simp
    · have hne : hd :: tl ≠ [] := List.cons_ne_nil hd tl
      obtain ⟨q, hq⟩ := hp
      have hlast_mem : (hd :: tl).getLast hne ∈ sorted :=
        hq ▸ List.mem_append_left q (List.getLast_mem hne)
      let e₀ := (hd :: tl).getLast hne
      let x := e₀.time
      have hp_eq : hd :: tl = (hd :: tl).dropLast ++ [e₀] :=
        (List.dropLast_append_getLast hne).symm
      have hpw : List.Pairwise (fun e₁ e₂ : SchedEvent ι ↦ key e₁ ≤ key e₂)
          (((hd :: tl).dropLast ++ [e₀]) ++ q) := by
        rw [← hp_eq, hq]
        exact hpairwise_sorted
      rw [List.append_assoc, List.pairwise_append] at hpw
      have hp_le : ∀ e ∈ hd :: tl, key e ≤ key e₀ := by
        intro e he
        have he' : e ∈ (hd :: tl).dropLast ++ [e₀] := hp_eq ▸ he
        rw [List.mem_append, List.mem_singleton] at he'
        rcases he' with he_drop | rfl
        · exact hpw.2.2 e he_drop e₀ List.mem_cons_self
        · exact le_rfl
      have he₀_le_q : ∀ ev ∈ q, key e₀ ≤ key ev := (List.pairwise_cons.mp hpw.2.1).1
      have hnodup_p : (hd :: tl).Nodup :=
        (hq ▸ hsorted_nodup).sublist (List.sublist_append_left (hd :: tl) q)
      have hstart_nodup :
          (((hd :: tl).filter (fun e ↦ e.isStart)).map SchedEvent.task).Nodup := by
        refine (hnodup_p.filter _).map_on ?_
        intro e₁ he₁ e₂ he₂ heq
        rw [List.mem_filter] at he₁ he₂
        have hf1 : e₁.isStart = true := of_decide_eq_true he₁.2
        have hf2 : e₂.isStart = true := of_decide_eq_true he₂.2
        have ht1 := hstart e₁ (hq ▸ List.mem_append_left q he₁.1) hf1
        have ht2 := hstart e₂ (hq ▸ List.mem_append_left q he₂.1) hf2
        cases e₁; cases e₂
        simp only at heq ht1 ht2 hf1 hf2
        subst heq; subst hf1; subst hf2
        rw [← ht1, ← ht2]
      cases he₀_flag : e₀.isStart
      · have hstart_sub : ((hd :: tl).filter (fun e ↦ e.isStart)).map SchedEvent.task ⊆
            (Finset.univ.filter (fun i : ι ↦ (fam'.task i).startTime < x)).toList := by
          intro i hi
          rw [List.mem_map] at hi
          obtain ⟨e, he, rfl⟩ := hi
          rw [List.mem_filter] at he
          have he_flag : e.isStart = true := of_decide_eq_true he.2
          have hst : (fam'.task e.task).startTime = e.time :=
            hstart e (hq ▸ List.mem_append_left q he.1) he_flag
          have hle_k := hp_le e he.1
          have hle_time : e.time ≤ x :=
            (Prod.Lex.toLex_le_toLex.mp hle_k).elim le_of_lt (fun h' ↦ h'.1.le)
          have hne_time : e.time ≠ x := by
            intro heq_t
            have hlt_k : key e₀ < key e :=
              Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨heq_t.symm,
                Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by simp [he₀_flag, he_flag]))⟩)
            exact not_lt_of_ge hle_k hlt_k
          rw [Finset.mem_toList, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hst ▸ lt_of_le_of_ne hle_time hne_time⟩
        have hstart_le : ((hd :: tl).filter (fun e ↦ e.isStart)).length ≤
            @Finset.card ι (@Finset.filter ι (fun i ↦ (fam'.task i).startTime < x)
              (Classical.decPred _) Finset.univ) := by
          have hle := hstart_nodup.length_le_of_subset hstart_sub
          rw [List.length_map, Finset.length_toList] at hle
          convert hle
        have hend_sub :
            (Finset.univ.filter (fun i : ι ↦ (fam'.task i).endTime < x)).toList ⊆
            ((hd :: tl).filter (fun e ↦ !e.isStart)).map SchedEvent.task := by
          intro i hi
          rw [Finset.mem_toList, Finset.mem_filter] at hi
          let ev : SchedEvent ι := ⟨(fam'.task i).endTime, false, i⟩
          have hev_raw : ev ∈ rawEvents := by
            rw [List.mem_flatMap]
            exact ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), List.mem_cons_self⟩
          have hev_sorted : ev ∈ sorted := hperm_sorted.mem_iff.mpr hev_raw
          have hev_p : ev ∈ hd :: tl := by
            rw [← hq, List.mem_append] at hev_sorted
            rcases hev_sorted with h | h
            · exact h
            · exfalso
              have hlt_k : key ev < key e₀ := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hi.2)
              exact not_lt_of_ge (he₀_le_q ev h) hlt_k
          exact List.mem_map.mpr
            ⟨ev, List.mem_filter.mpr ⟨hev_p, by simp [ev]⟩, rfl⟩
        have he₀_mem_end :
            e₀.task ∈ ((hd :: tl).filter (fun e ↦ !e.isStart)).map SchedEvent.task :=
          List.mem_map.mpr
            ⟨e₀, List.mem_filter.mpr ⟨List.getLast_mem hne, by simp [he₀_flag]⟩, rfl⟩
        have he₀_not_lt :
            e₀.task ∉ (Finset.univ.filter (fun i : ι ↦ (fam'.task i).endTime < x)).toList := by
          rw [Finset.mem_toList, Finset.mem_filter]
          rintro ⟨_, hlt⟩
          have heq_x : (fam'.task e₀.task).endTime = x := hend e₀ hlast_mem he₀_flag
          linarith
        have hend_nodup_cons : List.Nodup
            (e₀.task :: (Finset.univ.filter (fun i : ι ↦ (fam'.task i).endTime < x)).toList) :=
          List.nodup_cons.mpr ⟨he₀_not_lt, Finset.nodup_toList _⟩
        have hend_sub_cons :
            e₀.task :: (Finset.univ.filter (fun i : ι ↦ (fam'.task i).endTime < x)).toList ⊆
            ((hd :: tl).filter (fun e ↦ !e.isStart)).map SchedEvent.task := by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi_tl
          · exact he₀_mem_end
          · exact hend_sub hi_tl
        have hend_le : @Finset.card ι (@Finset.filter ι (fun i ↦ (fam'.task i).endTime < x)
            (Classical.decPred _) Finset.univ) + 1 ≤
            ((hd :: tl).filter (fun e ↦ !e.isStart)).length := by
          have hle := hend_nodup_cons.length_le_of_subset hend_sub_cons
          rw [List.length_cons, List.length_map, Finset.length_toList] at hle
          convert hle
        have hmid := card_start_lt_card_end_lt_of_activeTaskCount_zero_eq_systemLoad fam' hload' x
        omega
      · have hstart_sub : ((hd :: tl).filter (fun e ↦ e.isStart)).map SchedEvent.task ⊆
            (Finset.univ.filter (fun i : ι ↦ (fam'.task i).startTime ≤ x)).toList := by
          intro i hi
          rw [List.mem_map] at hi
          obtain ⟨e, he, rfl⟩ := hi
          rw [List.mem_filter] at he
          have hst : (fam'.task e.task).startTime = e.time :=
            hstart e (hq ▸ List.mem_append_left q he.1) (of_decide_eq_true he.2)
          have hle_time : e.time ≤ x :=
            (Prod.Lex.toLex_le_toLex.mp (hp_le e he.1)).elim le_of_lt (fun h' ↦ h'.1.le)
          rw [Finset.mem_toList, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hst ▸ hle_time⟩
        have hstart_le : ((hd :: tl).filter (fun e ↦ e.isStart)).length ≤
            @Finset.card ι (@Finset.filter ι (fun i ↦ (fam'.task i).startTime ≤ x)
              (Classical.decPred _) Finset.univ) := by
          have hle := hstart_nodup.length_le_of_subset hstart_sub
          rw [List.length_map, Finset.length_toList] at hle
          convert hle
        have hend_sub :
            (Finset.univ.filter (fun i : ι ↦ (fam'.task i).endTime ≤ x)).toList ⊆
            ((hd :: tl).filter (fun e ↦ !e.isStart)).map SchedEvent.task := by
          intro i hi
          rw [Finset.mem_toList, Finset.mem_filter] at hi
          let ev : SchedEvent ι := ⟨(fam'.task i).endTime, false, i⟩
          have hev_raw : ev ∈ rawEvents := by
            rw [List.mem_flatMap]
            exact ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), List.mem_cons_self⟩
          have hev_sorted : ev ∈ sorted := hperm_sorted.mem_iff.mpr hev_raw
          have hev_p : ev ∈ hd :: tl := by
            rw [← hq, List.mem_append] at hev_sorted
            rcases hev_sorted with h | h
            · exact h
            · exfalso
              have he₀_le : key e₀ ≤ key ev := he₀_le_q ev h
              rcases lt_or_eq_of_le hi.2 with hlt_t | heq_t
              · exact not_lt_of_ge he₀_le (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt_t))
              · have hlt_k : key ev < key e₀ := Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨heq_t,
                  Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by simp [ev, he₀_flag]))⟩)
                exact not_lt_of_ge he₀_le hlt_k
          exact List.mem_map.mpr
            ⟨ev, List.mem_filter.mpr ⟨hev_p, by simp [ev]⟩, rfl⟩
        have hend_nodup :
            ((Finset.univ.filter (fun i : ι ↦ (fam'.task i).endTime ≤ x)).toList).Nodup :=
          Finset.nodup_toList _
        have hend_le : @Finset.card ι (@Finset.filter ι (fun i ↦ (fam'.task i).endTime ≤ x)
            (Classical.decPred _) Finset.univ) ≤
            ((hd :: tl).filter (fun e ↦ !e.isStart)).length := by
          have hle := hend_nodup.length_le_of_subset hend_sub
          rw [List.length_map, Finset.length_toList] at hle
          convert hle
        have hmid := card_start_le_card_end_of_activeTaskCount_zero_eq_systemLoad fam' hload' x
        omega
  obtain ⟨hpairs, hfst, hsnd⟩ := matchEventsAux_spec
    (fun i ↦ (fam'.task i).endTime) (fun i ↦ (fam'.task i).startTime)
    sorted [] [] hend hstart (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) hpref hbal hsorted_time
  simp only [List.nil_append, List.map_nil, List.append_nil] at hfst hsnd
  obtain ⟨σ, hσ⟩ := perm_of_pair_list pairs (hfst.trans hfilter_end) (hsnd.trans hfilter_start)
  exact ⟨σ, δ, hload, fun i ↦ hpairs (i, σ i) (hσ i)⟩

section ShiftSortMatchTheorems

/-- Shift-Sort-and-Match assignment: shifts `fam` so maximum load sits at `0`, sorts all `2n`
task endpoints (placing ends before starts at ties), and matches ends to starts via a stack. -/
noncomputable def PeriodicTaskFamily.shiftSortAndMatch {ι : Type*} [Fintype ι]
    (fam : PeriodicTaskFamily ι) : Equiv.Perm ι :=
  Classical.choose (exists_shiftSortAndMatch fam)

/-- In some maximal-load shift of `fam`, `fam.shiftSortAndMatch` matches every task's end
time to a not-earlier start time. -/
theorem PeriodicTaskFamily.shiftSortAndMatch_spec {ι : Type*} [Fintype ι]
    (fam : PeriodicTaskFamily ι) :
    ∃ δ : ℝ, (fam.shift δ).activeTaskCount 0 = fam.systemLoad ∧
      ∀ i : ι, ((fam.shift δ).task i).endTime ≤
        ((fam.shift δ).task (fam.shiftSortAndMatch i)).startTime :=
  Classical.choose_spec (exists_shiftSortAndMatch fam)

/-- In any maximal-load shift of `fam`, every `L`-worker assignment has all transition intervals
non-wrapping inside `(0, T)`. -/
theorem PeriodicTaskFamily.endTime_le_startTime_of_workerCount_eq_systemLoad
    {ι : Type*} [Fintype ι] (fam : PeriodicTaskFamily ι)
    {δ : ℝ} (hload : (fam.shift δ).activeTaskCount 0 = fam.systemLoad)
    {σ : Equiv.Perm ι} (hσ : fam.workerCount σ = fam.systemLoad) (i : ι) :
    0 < ((fam.shift δ).task i).endTime ∧
      ((fam.shift δ).task i).endTime ≤ ((fam.shift δ).task (σ i)).startTime := by
  classical
  let fam' := fam.shift δ
  have hload' : fam'.activeTaskCount 0 = fam'.systemLoad := by
    simpa [fam', fam.shift_systemLoad] using hload
  have hb_pos : 0 < (fam'.task i).endTime :=
    endTime_pos_of_activeTaskCount_zero_eq_systemLoad fam' hload' i
  refine ⟨hb_pos, ?_⟩
  have hw_eq : fam'.workerCount σ = fam'.systemLoad := by
    simpa [fam', fam.shift_workerCount, fam.shift_systemLoad] using hσ
  have htr_zero : fam'.activeTransitionCount σ 0 = 0 := by
    have hw_def := fam'.workerCount_def σ
    omega
  have hnot_mem : ¬ (fam'.task i).memClosedTransition (fam'.task (σ i)) 0 := by
    intro hmem
    rw [fam'.activeTransitionCount_def, Finset.card_eq_zero] at htr_zero
    have htr_empty : ∀ x ∈ (Finset.univ : Finset ι),
        ¬ (fam'.task x).memClosedTransition (fam'.task (σ x)) 0 :=
      Finset.filter_eq_empty_iff.mp htr_zero
    exact htr_empty i (Finset.mem_univ i) hmem
  by_contra hlt
  push Not at hlt
  have hmem : (fam'.task i).memClosedTransition (fam'.task (σ i)) 0 := by
    rw [(fam'.task i).memClosedTransition_iff_of_gt (fam'.task (σ i)) hlt
      le_rfl fam'.period_pos]
    exact Or.inl (fam'.task (σ i)).startTime_nonneg
  exact hnot_mem hmem

/-- `PeriodicTaskFamily.shiftSortAndMatch` uses exactly `fam.systemLoad` workers. -/
theorem PeriodicTaskFamily.workerCount_shiftSortAndMatch {ι : Type*} [Fintype ι]
    (fam : PeriodicTaskFamily ι) :
    fam.workerCount fam.shiftSortAndMatch = fam.systemLoad := by
  classical
  obtain ⟨δ, hload, hle⟩ := fam.shiftSortAndMatch_spec
  let σ := fam.shiftSortAndMatch
  let fam' := fam.shift δ
  have hle' : ∀ k : ι, (fam'.task k).endTime ≤ (fam'.task (σ k)).startTime := fun k ↦ hle k
  have hload' : fam'.activeTaskCount 0 = fam'.systemLoad := by
    simpa [fam', fam.shift_systemLoad] using hload
  have htr_zero : fam'.activeTransitionCount σ 0 = 0 := by
    rw [fam'.activeTransitionCount_def, Finset.card_eq_zero]
    rw [Finset.filter_eq_empty_iff]
    intro i _ hmem
    have hb_pos : 0 < (fam'.task i).endTime :=
      endTime_pos_of_activeTaskCount_zero_eq_systemLoad fam' hload' i
    rw [(fam'.task i).memClosedTransition_iff_of_le (fam'.task (σ i)) (hle' i)
      le_rfl fam'.period_pos] at hmem
    linarith
  have hw' : fam'.workerCount σ = fam.systemLoad := by
    rw [fam'.workerCount_def, htr_zero, add_zero, hload]
  simpa [fam', fam.shift_workerCount] using hw'

/-- `PeriodicTaskFamily.shiftSortAndMatch` is an optimal solution to PAP. -/
theorem PeriodicTaskFamily.isOptimalPAP_shiftSortAndMatch {ι : Type*} [Fintype ι]
    (fam : PeriodicTaskFamily ι) :
    fam.IsOptimalPAP fam.shiftSortAndMatch :=
  fam.isOptimalPAP_of_workerCount_eq_systemLoad fam.workerCount_shiftSortAndMatch

/-- Every periodic task family admits a periodic assignment using `fam.systemLoad` workers. -/
theorem PeriodicTaskFamily.exists_workerCount_eq_systemLoad {ι : Type*} [Fintype ι]
    (fam : PeriodicTaskFamily ι) :
    ∃ σ : Equiv.Perm ι, fam.workerCount σ = fam.systemLoad :=
  ⟨fam.shiftSortAndMatch, fam.workerCount_shiftSortAndMatch⟩

/-- Unconditional four-way characterization of PAP optimality. -/
theorem PeriodicTaskFamily.pap_optimality_tfae {ι : Type*} [Fintype ι]
    (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) :
    List.TFAE [
      fam.IsOptimalPAP σ,
      fam.totalTaskDuration + fam.assignmentCost σ = (fam.systemLoad : ℝ) * fam.period,
      ∀ t ∈ Set.Ico 0 fam.period,
        fam.activeTaskCount t + fam.activeTransitionCount σ t = fam.systemLoad,
      ∃ t ∈ Set.Ico 0 fam.period, fam.activeTransitionCount σ t = 0
    ] :=
  fam.pap_optimality_tfae_of_exists fam.exists_workerCount_eq_systemLoad σ

end ShiftSortMatchTheorems

end PaperLib.Optimization.PeriodicScheduling
