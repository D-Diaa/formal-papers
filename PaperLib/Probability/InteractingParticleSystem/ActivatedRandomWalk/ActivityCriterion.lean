/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.InfiniteVolume
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.TrackedWalk
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Rolla's Finite-Volume Sleeping Activity Criterion for Activated Random Walk on `ℤ^d`

This module completes the Layer 3 Activated Random Walk (ARW) infrastructure on `ℤ^d` by connecting
synchronous parallel toppling (`SynchronousToppling`), the infinite-volume odometer and ergodic
framework (`InfiniteVolume`), and the tracked-particle Pólya escape-mass bound (`TrackedWalk`) to
establish Rolla's finite-volume sleeping activity criterion and universal critical-density bounds
in dimensions `1 ≤ d ≤ 2` (`[NeZero d]`, `d ≤ 2`).

## Main declarations

- **Synchronous-vs-infinite-volume odometer identity & terminal sleep field**:
  - `syncFlatOdom_le_infiniteFlatOdometer`, `syncMoveOdom_le_infiniteMoveOdometer`
  - `exists_syncFlatOdom_eq_infiniteFlatOdometer_of_fixatesLocally`
  - `iSup_syncFlatOdom_eq_infiniteFlatOdometer`
  - `terminalSleepInd`, `terminalSleepInd_def`, `terminalSleepInd_le_one_of_fixatesLocally`,
    `terminalSleepInd_shift`, `measurable_terminalSleepInd`
  - `particleCount_syncConfig_eventually_eq`, `terminalSleepInd_eq_sleepField_of_box_odometer_eq`
- **Mass-transport lower bound (`1 ≤ d ≤ 2`)**:
  - `integral_terminalSleepInd_ge_density_of_fixatesLocally`: if an ergodic initial law `ν` of
    density `ζ` fixates locally almost surely under `ν ⊗ ℙ_λ` in dimension `1 ≤ d ≤ 2`, then
    `ζ ≤ ∫ terminalSleepInd d q.1 q.2 0 ∂(ν ⊗ ℙ_λ)`.
- **Finite-volume sleeping activity criterion & universal bounds (`1 ≤ d ≤ 2`)**:
  - `staysActive_ae_of_sleeping_density_lt`: if `ℙ_λ(S(B_N) ≥ ρ |B_N|) ≤ b_N → 0` uniformly in
    `η₀` (eventually in `N`), then every ergodic initial law of density `ζ > ρ` stays active a.s.
  - `arwCriticalDensity_le_of_sleeping_density_lt`
  - `arwCriticalDensity_le_of_exp_tail`
  - `staysActive_ae_of_gt_one`: every ergodic initial law of density `ζ > 1` stays active a.s.
  - `arwCriticalDensity_le_one`: `arwCriticalDensity d lam ≤ 1` for all `1 ≤ d ≤ 2`, `lam : ℝ`.
  - `staysActive_ae_of_arwCriticalDensity_lt_dim`: unconditional supercriticality above
    `arwCriticalDensity d lam` for `1 ≤ d ≤ 2`.
- **Non-vacuity witnesses**:
  - `exists_nontrivial_arw_activityCriterion_witness`: explicit `d = 2` positive activity witness
    (constant density `2 > 1` stays active a.s.) and negative fixation witness (density `0`
    fixates locally a.s.).
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Synchronous-vs-infinite-volume odometer identity and terminal sleep field -/

section SynchronousVsInfinite

variable {d : ℕ}

private lemma toppleOn_round_step_particleCount {V : Type*} [DecidableEq V] {ω : ARWStack V}
    {Λ : Finset V} {u₀ : V → ℕ} {η : V → ARWState} {x : V} {γ : List V} (hxγ : x ∉ γ)
    (hxact : (η x).IsActive) (hod_x : wordOdom γ x = 0)
    (hx_still_act : (toppleOnFrom Λ ω u₀ η γ x).IsActive)
    (hcntγ : ∀ z ∈ Λ, (toppleOnFrom Λ ω u₀ η γ z).particleCount =
      (η z).particleCount -
        (if z ∈ γ ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) ≠ .sleep then 1 else 0) +
      (γ.countP fun y ↦ flatInstr (ω.move y) (ω.sleep y) (u₀ y) = .move z)) :
    ∀ z ∈ Λ, (toppleOnFrom Λ ω u₀ η (x :: γ) z).particleCount =
      (η z).particleCount -
        (if z ∈ x :: γ ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) ≠ .sleep then 1 else 0) +
      ((x :: γ).countP fun y ↦ flatInstr (ω.move y) (ω.sleep y) (u₀ y) = .move z) := by
  intro z hz
  rw [toppleOnFrom_cons, restrictConfig_apply, ite_eq_left hz, hod_x, add_zero]
  cases hfi : flatInstr (ω.move x) (ω.sleep x) (u₀ x) with
  | sleep =>
    rw [applyInstr_sleep, particleCount_sleepTrans, hcntγ z hz, List.countP_cons, hfi]
    simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
    by_cases hzx : z = x
    · subst hzx; simp [hxγ, hfi]
    · simp [hzx]
  | move w =>
    rw [applyInstr_move, moveTrans_apply]
    have hx_pos : 1 ≤ (toppleOnFrom Λ ω u₀ η γ x).particleCount := by
      rcases ARWState.isActive_iff_exists.mp hx_still_act with ⟨n, hn⟩; rw [hn]; simp
    have hpc_step : (if z = w then
          (if w = x then (toppleOnFrom Λ ω u₀ η γ x).subActive
            else toppleOnFrom Λ ω u₀ η γ w).addActive
        else if z = x then (toppleOnFrom Λ ω u₀ η γ x).subActive
          else toppleOnFrom Λ ω u₀ η γ z).particleCount =
        (toppleOnFrom Λ ω u₀ η γ z).particleCount - (if z = x then 1 else 0) +
          (if w = z then 1 else 0) := by
      by_cases hzw : z = w <;> by_cases hzx : z = x
      · subst hzw; subst hzx
        simp [ARWState.particleCount_addActive, ARWState.particleCount_subActive hx_still_act]
      · subst hzw; simp [hzx, ARWState.particleCount_addActive]
      · subst hzx; simp [hzw, Ne.symm hzw, ARWState.particleCount_subActive hx_still_act]
      · simp [hzw, hzx, Ne.symm hzw]
    rw [hpc_step, hcntγ z hz, List.countP_cons, hfi]
    simp only [ARWInstr.move.injEq]
    by_cases hzx : z = x
    · subst hzx
      have hne_sleep : flatInstr (ω.move z) (ω.sleep z) (u₀ z) ≠ .sleep := by rw [hfi]; simp
      have hη_pos : 1 ≤ (η z).particleCount := by
        rcases ARWState.isActive_iff_exists.mp hxact with ⟨n, hn⟩; rw [hn]; simp
      have h1 : (z ∈ γ ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) ≠ .sleep) = False :=
        propext ⟨fun h ↦ hxγ h.1, False.elim⟩
      have h2 : (z ∈ z :: γ ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) ≠ .sleep) = True :=
        propext ⟨fun _ ↦ trivial, fun _ ↦ ⟨List.mem_cons_self, hne_sleep⟩⟩
      simp only [h1, h2, ↓reduceIte, Nat.sub_zero]
      by_cases hwz : w = z <;> simp [hwz] <;> omega
    · rw [ite_eq_right hzx, Nat.sub_zero]
      have hmem_iff : (z ∈ x :: γ ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) ≠ .sleep) ↔
          (z ∈ γ ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) ≠ .sleep) := by simp [hzx]
      by_cases hcond : z ∈ γ ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) ≠ .sleep
      · rw [ite_eq_left (hmem_iff.mpr hcond), ite_eq_left hcond]
        by_cases hwz : w = z <;> simp [hwz, add_assoc]
      · rw [ite_eq_right (mt hmem_iff.mp hcond), ite_eq_right hcond]
        by_cases hwz : w = z <;> simp [hwz, add_assoc]

private lemma toppleOn_round_step_sleepy {V : Type*} [DecidableEq V] {ω : ARWStack V}
    {Λ : Finset V} {u₀ : V → ℕ} {η : V → ARWState} {x : V} {γ : List V} (hxγ : x ∉ γ)
    (hxact : (η x).IsActive) (hod_x : wordOdom γ x = 0)
    (hx_still_act : (toppleOnFrom Λ ω u₀ η γ x).IsActive)
    (hcntγ : ∀ z ∈ Λ, (toppleOnFrom Λ ω u₀ η γ z).particleCount =
      (η z).particleCount -
        (if z ∈ γ ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) ≠ .sleep then 1 else 0) +
      (γ.countP fun y ↦ flatInstr (ω.move y) (ω.sleep y) (u₀ y) = .move z))
    (hslγ : ∀ z ∈ Λ, toppleOnFrom Λ ω u₀ η γ z = .sleepy ↔
      ((γ.countP fun y ↦ flatInstr (ω.move y) (ω.sleep y) (u₀ y) = .move z) = 0 ∧
       ((z ∈ γ ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) = .sleep ∧ (η z).particleCount = 1) ∨
        (z ∉ γ ∧ η z = .sleepy)))) :
    ∀ z ∈ Λ, toppleOnFrom Λ ω u₀ η (x :: γ) z = .sleepy ↔
      (((x :: γ).countP fun y ↦ flatInstr (ω.move y) (ω.sleep y) (u₀ y) = .move z) = 0 ∧
       ((z ∈ x :: γ ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) = .sleep ∧ (η z).particleCount = 1) ∨
        (z ∉ x :: γ ∧ η z = .sleepy))) := by
  intro z hz
  rw [toppleOnFrom_cons, restrictConfig_apply, ite_eq_left hz, hod_x, add_zero, List.countP_cons]
  cases hfi : flatInstr (ω.move x) (ω.sleep x) (u₀ x) with
  | sleep =>
    rw [applyInstr_sleep, sleepTrans_apply]
    simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
    by_cases hzx : z = x
    · subst hzx
      have hst_iff : (if z = z ∧ toppleOnFrom Λ ω u₀ η γ z = .active 0
          then ARWState.sleepy else toppleOnFrom Λ ω u₀ η γ z) = .sleepy ↔
          (toppleOnFrom Λ ω u₀ η γ z).particleCount = 1 := by
        cases hst : toppleOnFrom Λ ω u₀ η γ z with
        | zero => simp | sleepy => simp | active n => cases n <;> simp
      have hcntz := hcntγ z hz
      rw [ite_eq_right (fun h ↦ hxγ h.1), Nat.sub_zero] at hcntz
      have hη_pos : 1 ≤ (η z).particleCount := by
        rcases ARWState.isActive_iff_exists.mp hxact with ⟨n, hn⟩; rw [hn]; simp
      rw [hst_iff, hcntz]
      constructor
      · intro h1
        have hc0 : (γ.countP fun y ↦ flatInstr (ω.move y) (ω.sleep y) (u₀ y) = .move z) = 0 := by
          omega
        exact ⟨hc0, Or.inl ⟨List.mem_cons_self, hfi, by omega⟩⟩
      · rintro ⟨hc0, ⟨_, _, hη1⟩ | ⟨hnot, _⟩⟩
        · omega
        · exact absurd List.mem_cons_self hnot
    · rw [ite_eq_right (fun h ↦ hzx h.1), hslγ z hz]; simp [hzx]
  | move w =>
    rw [applyInstr_move, moveTrans_apply]
    simp only [ARWInstr.move.injEq]
    by_cases hzw : z = w
    · subst hzw; simp only [↓reduceIte, decide_true]
      have hne_sl : ∀ s : ARWState, s.addActive ≠ .sleepy := fun s ↦ by cases s <;> simp
      exact ⟨fun h ↦ absurd h (hne_sl _), fun ⟨h0, _⟩ ↦ by omega⟩
    · have hne_wz : w ≠ z := Ne.symm hzw
      simp only [hzw, hne_wz, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      by_cases hzx : z = x
      · subst hzx; rw [ite_eq_left rfl]
        have hne_sl : (toppleOnFrom Λ ω u₀ η γ z).subActive ≠ .sleepy := by
          cases hst : toppleOnFrom Λ ω u₀ η γ z with
          | zero => simp
          | sleepy => rw [hst] at hx_still_act; exact absurd hx_still_act (by simp)
          | active n => cases n <;> simp
        refine ⟨fun h ↦ absurd h hne_sl, ?_⟩
        rintro ⟨_, ⟨_, hsp, _⟩ | ⟨hnot, _⟩⟩
        · rw [hfi] at hsp; exact absurd hsp (by simp)
        · exact absurd List.mem_cons_self hnot
      · rw [ite_eq_right hzx, hslγ z hz]; simp [hzx]

private lemma toppleOn_round_step {V : Type*} [DecidableEq V] {ω : ARWStack V} (Λ : Finset V)
    (u₀ : V → ℕ) (η : V → ARWState) (L : List V) (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ Λ)
    (hact : ∀ x ∈ L, (η x).IsActive) :
    IsLegalSeqFrom Λ ω u₀ η L ∧
    (∀ z, wordOdom L z = if z ∈ L then 1 else 0) ∧
    (∀ z ∈ Λ,
      (toppleOnFrom Λ ω u₀ η L z).particleCount =
        (η z).particleCount -
          (if z ∈ L ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) ≠ .sleep then 1 else 0) +
        (L.countP fun y ↦ flatInstr (ω.move y) (ω.sleep y) (u₀ y) = .move z)) ∧
    (∀ z ∈ Λ,
      toppleOnFrom Λ ω u₀ η L z = .sleepy ↔
        ((L.countP fun y ↦ flatInstr (ω.move y) (ω.sleep y) (u₀ y) = .move z) = 0 ∧
         ((z ∈ L ∧ flatInstr (ω.move z) (ω.sleep z) (u₀ z) = .sleep ∧ (η z).particleCount = 1) ∨
          (z ∉ L ∧ η z = .sleepy)))) := by
  induction L with
  | nil =>
    refine ⟨trivial, fun z ↦ by simp [wordOdom_nil], fun z hz ↦ by
      simp [toppleOnFrom_nil, restrictConfig_apply, hz], fun z hz ↦ by
      simp [toppleOnFrom_nil, restrictConfig_apply, hz]⟩
  | cons x γ ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hxΛ : x ∈ Λ := hsub x List.mem_cons_self
    have hxact : (η x).IsActive := hact x List.mem_cons_self
    rcases ih hnd'.2 (fun y hy ↦ hsub y (List.mem_cons_of_mem x hy))
        (fun y hy ↦ hact y (List.mem_cons_of_mem x hy)) with ⟨hlegγ, hodγ, hcntγ, hslγ⟩
    have hod_x : wordOdom γ x = 0 := by rw [hodγ x, ite_eq_right hnd'.1]
    have hx_still_act : (toppleOnFrom Λ ω u₀ η γ x).IsActive := by
      by_contra hna
      have hpc0 : (toppleOnFrom Λ ω u₀ η γ x).particleCount = 0 ∨
          toppleOnFrom Λ ω u₀ η γ x = .sleepy := by
        cases hst : toppleOnFrom Λ ω u₀ η γ x with
        | zero => exact Or.inl rfl | sleepy => exact Or.inr rfl
        | active _ => rw [hst] at hna; exact absurd rfl hna
      have hpc_ge : 1 ≤ (η x).particleCount := by
        rcases ARWState.isActive_iff_exists.mp hxact with ⟨n, hn⟩; rw [hn]; simp
      have hcntx := hcntγ x hxΛ
      rw [ite_eq_right (fun h ↦ hnd'.1 h.1), Nat.sub_zero] at hcntx
      rcases hpc0 with h0 | hs
      · omega
      · rcases ((hslγ x hxΛ).mp hs).2 with ⟨hmem, _, _⟩ | ⟨_, hηs⟩
        · exact hnd'.1 hmem
        · rw [hηs] at hxact; exact absurd hxact (by simp)
    have hod' : ∀ z, wordOdom (x :: γ) z = if z ∈ x :: γ then 1 else 0 := fun z ↦ by
      rw [wordOdom_cons, hodγ z]
      by_cases hzx : z = x
      · subst hzx; simp [hnd'.1]
      · simp [hzx, Ne.symm hzx]
    exact ⟨⟨hlegγ, hxΛ, hx_still_act⟩, hod',
      toppleOn_round_step_particleCount hnd'.1 hxact hod_x hx_still_act hcntγ,
      toppleOn_round_step_sleepy hnd'.1 hxact hod_x hx_still_act hcntγ hslγ⟩

private lemma exists_legalSeq_agree_sync {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hω : ∀ x k, ω.move x k ∈ latticeNeighbors d x) (R T : ℕ) :
    ∃ α : List (Fin d → ℤ),
      IsLegalSeq (latticeBox d (R + T)) ω (initConfig η₀) α ∧
      (∀ z ∈ latticeBox d R, wordOdom α z = syncFlatOdom d η₀ ω T z) ∧
      (∀ z ∈ latticeBox d R, toppleOn (latticeBox d (R + T)) ω (initConfig η₀) α z =
        syncConfig d η₀ ω T z) := by
  induction T generalizing R with
  | zero =>
    refine ⟨[], trivial, fun z _ ↦ by simp [wordOdom_nil], fun z hz ↦ ?_⟩
    rw [toppleOn_nil, restrictConfig_apply, ite_eq_left (by simpa using hz), syncConfig_zero,
      initConfig_apply]
  | succ T ih =>
    rcases ih (R + 1) with ⟨α, hα_leg, hα_od, hα_cfg⟩
    have hR : R + 1 + T = R + (T + 1) := by omega
    rw [hR] at hα_leg hα_cfg
    let Λ := latticeBox d (R + (T + 1))
    let S : Finset (Fin d → ℤ) :=
      (latticeBox d (R + 1)).filter (fun x ↦ (syncConfig d η₀ ω T x).IsActive)
    let L : List (Fin d → ℤ) := S.toList
    have hnd : L.Nodup := S.nodup_toList
    have hsub : ∀ x ∈ L, x ∈ Λ := fun x hx ↦
      latticeBox_mono (by omega) (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1
    have hact : ∀ x ∈ L, (toppleOn Λ ω (initConfig η₀) α x).IsActive := fun x hx ↦ by
      have hxf := Finset.mem_filter.mp (Finset.mem_toList.mp hx)
      rw [hα_cfg x hxf.1]; exact hxf.2
    have hstep := toppleOn_round_step (ω := ω) Λ (wordOdom α)
      (toppleOn Λ ω (initConfig η₀) α) L hnd hsub hact
    rcases hstep with ⟨hL_leg, hL_od, hL_cnt, hL_sl⟩
    refine ⟨L ++ α, ?_, ?_, ?_⟩
    · rw [← isLegalSeqFrom_zero, isLegalSeqFrom_append]
      exact ⟨(isLegalSeqFrom_zero _ _ _ _).mpr hα_leg, by
        simpa [toppleOnFrom_zero] using hL_leg⟩
    · intro z hz
      have hz1 : z ∈ latticeBox d (R + 1) := latticeBox_mono (by omega) hz
      rw [wordOdom_append, hL_od z, hα_od z hz1, syncFlatOdom_succ]
      have hmem : z ∈ L ↔ (syncConfig d η₀ ω T z).IsActive := by simp [L, S, hz1]
      by_cases ha : (syncConfig d η₀ ω T z).IsActive
      · rw [ite_eq_left (hmem.mpr ha), ite_eq_left ha, add_comm]
      · rw [ite_eq_right (mt hmem.mp ha), ite_eq_right ha, zero_add]
    · intro z hz
      have hz1 : z ∈ latticeBox d (R + 1) := latticeBox_mono (by omega) hz
      have hzΛ : z ∈ Λ := latticeBox_mono (by omega) hz
      rw [← toppleOnFrom_zero, toppleOnFrom_append]
      simp only [toppleOnFrom_zero, Pi.zero_apply, zero_add]
      have hcount_eq : (L.countP fun y ↦
            flatInstr (ω.move y) (ω.sleep y) (wordOdom α y) = .move z) =
          syncInCount d η₀ ω T z := by
        rw [List.countP_eq_length_filter, syncInCount_def]
        have hfin : (L.filter fun y ↦
              decide (flatInstr (ω.move y) (ω.sleep y) (wordOdom α y) = .move z)).toFinset =
            (latticeNeighbors d z).filter (fun y ↦
              (syncConfig d η₀ ω T y).IsActive ∧ syncInstr d η₀ ω T y = .move z) := by
          ext y
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
            L, Finset.mem_toList, S]
          constructor
          · rintro ⟨⟨hy1, hya⟩, hfi⟩
            rw [hα_od y hy1] at hfi
            have hyz : y ∈ latticeNeighbors d z := by
              have hm := ((flatInstr_eq_move_iff _ _ _ _).mp hfi).2
              exact latticeNeighbors_symm.mp (hm ▸ hω y _)
            exact ⟨hyz, hya, by rwa [syncInstr_def]⟩
          · rintro ⟨hyz, hya, hsi⟩
            have hy1 : y ∈ latticeBox d (R + 1) := by
              rw [mem_latticeBox_iff] at hz ⊢
              have hn := siteInfNorm_le_add_one_of_mem_latticeNeighbors hyz; omega
            rw [syncInstr_def] at hsi
            exact ⟨⟨hy1, hya⟩, by rwa [hα_od y hy1]⟩
        rw [← hfin, List.toFinset_card_of_nodup (hnd.filter _)]
      have hpc_eq :
          (toppleOnFrom Λ ω (wordOdom α) (toppleOn Λ ω (initConfig η₀) α) L z).particleCount =
            (syncConfig d η₀ ω (T + 1) z).particleCount := by
        rw [hL_cnt z hzΛ, hα_cfg z hz1, hα_od z hz1, hcount_eq, particleCount_syncConfig_succ]
        have hcond_iff : (z ∈ L ∧
            flatInstr (ω.move z) (ω.sleep z) (syncFlatOdom d η₀ ω T z) ≠ .sleep) ↔
            syncMoves d η₀ ω T z := by
          rw [syncMoves_def, syncInstr_def]; simp [L, S, hz1]
        by_cases hm : syncMoves d η₀ ω T z
        · rw [ite_eq_left (hcond_iff.mpr hm), ite_eq_left hm]
        · rw [ite_eq_right (mt hcond_iff.mp hm), ite_eq_right hm]
      have hsl_iff :
          toppleOnFrom Λ ω (wordOdom α) (toppleOn Λ ω (initConfig η₀) α) L z = .sleepy ↔
            syncConfig d η₀ ω (T + 1) z = .sleepy := by
        rw [hL_sl z hzΛ, hcount_eq, hα_cfg z hz1, hα_od z hz1, syncConfig_succ]
        dsimp only
        have hpc1_of : syncInCount d η₀ ω T z = 0 →
            ((syncConfig d η₀ ω T z).IsActive ∧
                flatInstr (ω.move z) (ω.sleep z) (syncFlatOdom d η₀ ω T z) = .sleep ∧
                (syncConfig d η₀ ω T z).particleCount = 1 ∨
              ¬ (syncConfig d η₀ ω T z).IsActive ∧ syncConfig d η₀ ω T z = .sleepy) →
            (syncConfig d η₀ ω T z).particleCount -
              (if syncMoves d η₀ ω T z then 1 else 0) + syncInCount d η₀ ω T z = 1 := by
          rintro hin (⟨_, hsp, hpc1⟩ | ⟨hna, hsp⟩)
          · have hnm : ¬ syncMoves d η₀ ω T z := fun h ↦ h.2 (by rwa [syncInstr_def])
            rw [ite_eq_right hnm, hin]; omega
          · have hnm : ¬ syncMoves d η₀ ω T z := fun h ↦ hna h.1
            rw [ite_eq_right hnm, hin, hsp]; rfl
        simp only [L, Finset.mem_toList, S, Finset.mem_filter, hz1, true_and]
        constructor
        · rintro ⟨hin, hdisj⟩
          have hcnt1 := hpc1_of hin hdisj
          rw [ite_eq_right (by omega), ite_eq_left]
          refine ⟨hcnt1, hin, ?_⟩
          rcases hdisj with ⟨ha, hsp, _⟩ | ⟨_, hsp⟩
          · exact Or.inr ⟨ha, by rwa [syncInstr_def]⟩
          · exact Or.inl hsp
        · intro hs
          set cnt := (syncConfig d η₀ ω T z).particleCount -
            (if syncMoves d η₀ ω T z then 1 else 0) + syncInCount d η₀ ω T z
          have hofNat_ne : ∀ n, ARWState.ofNat n ≠ .sleepy := fun n ↦ by cases n <;> simp
          change (if cnt = 0 then ARWState.zero
            else if cnt = 1 ∧ syncInCount d η₀ ω T z = 0 ∧
              (syncConfig d η₀ ω T z = .sleepy ∨
                ((syncConfig d η₀ ω T z).IsActive ∧ syncInstr d η₀ ω T z = .sleep))
              then .sleepy else ARWState.ofNat cnt) = .sleepy at hs
          by_cases h0 : cnt = 0
          · rw [ite_eq_left h0] at hs; exact absurd hs (by simp)
          · rw [ite_eq_right h0] at hs
            by_cases h1 : cnt = 1 ∧ syncInCount d η₀ ω T z = 0 ∧
                (syncConfig d η₀ ω T z = .sleepy ∨
                  ((syncConfig d η₀ ω T z).IsActive ∧ syncInstr d η₀ ω T z = .sleep))
            · refine ⟨h1.2.1, ?_⟩
              rcases h1.2.2 with hsp | ⟨ha, hsp⟩
              · exact Or.inr ⟨by rw [hsp]; simp, hsp⟩
              · have hnm : ¬ syncMoves d η₀ ω T z := fun h ↦ h.2 hsp
                have hcnt1 := h1.1
                dsimp only [cnt] at hcnt1
                rw [ite_eq_right hnm, h1.2.1, Nat.sub_zero, add_zero] at hcnt1
                exact Or.inl ⟨ha, by rwa [← syncInstr_def], hcnt1⟩
            · rw [ite_eq_right h1] at hs; exact absurd hs (hofNat_ne cnt)
      change toppleOnFrom Λ ω (wordOdom α) (toppleOn Λ ω (initConfig η₀) α) L z =
        syncConfig d η₀ ω (T + 1) z
      cases h1 : toppleOnFrom Λ ω (wordOdom α) (toppleOn Λ ω (initConfig η₀) α) L z <;>
        cases h2 : syncConfig d η₀ ω (T + 1) z
      · rfl
      · rw [h1, h2] at hpc_eq; simp at hpc_eq
      · rw [h1, h2] at hpc_eq; simp at hpc_eq
      · rw [h1, h2] at hpc_eq; simp at hpc_eq
      · rfl
      · rw [h1, h2] at hsl_iff; exact absurd (hsl_iff.mp rfl) (by simp)
      · rw [h1, h2] at hpc_eq; simp at hpc_eq
      · rw [h1, h2] at hsl_iff; exact absurd (hsl_iff.mpr rfl) (by simp)
      · rw [h1, h2] at hpc_eq; simp only [ARWState.particleCount_active] at hpc_eq; congr 1; omega

/-- Synchronous flat odometer is bounded above by `infiniteFlatOdometer` for nearest-neighbor
stacks. -/
theorem syncFlatOdom_le_infiniteFlatOdometer {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hω : ∀ x k, ω.move x k ∈ latticeNeighbors d x) (t : ℕ) (x : Fin d → ℤ) :
    (syncFlatOdom d η₀ ω t x : ℕ∞) ≤ infiniteFlatOdometer d η₀ ω x := by
  let R := siteInfNorm x
  rcases exists_legalSeq_agree_sync (η₀ := η₀) hω R t with ⟨α, hα, hod, _⟩
  rw [← hod x (mem_latticeBox_iff.mpr le_rfl)]
  exact (le_iSup₂ (f := fun β _ ↦ (wordOdom β x : ℕ∞)) α hα).trans
    (le_iSup (fun n ↦ leastActionFlatOdometer (latticeBox d n) (initConfig η₀) ω x) (R + t))

/-- Synchronous movement odometer is bounded above by `infiniteMoveOdometer` for nearest-neighbor
stacks. -/
theorem syncMoveOdom_le_infiniteMoveOdometer {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hω : ∀ x k, ω.move x k ∈ latticeNeighbors d x) (t : ℕ) (x : Fin d → ℤ) :
    (syncMoveOdom d η₀ ω t x : ℕ∞) ≤ infiniteMoveOdometer d η₀ ω x := by
  let R := siteInfNorm x
  rcases exists_legalSeq_agree_sync (η₀ := η₀) hω R t with ⟨α, hα, hod, _⟩
  rw [syncMoveOdom_def, ← hod x (mem_latticeBox_iff.mpr le_rfl)]
  exact (le_iSup₂ (f := fun β _ ↦ (blockIndex (ω.sleep x) (wordOdom β x) : ℕ∞)) α hα).trans
    (le_iSup (fun n ↦ leastActionMoveOdometer (latticeBox d n) (initConfig η₀) ω x) (R + t))

private lemma exists_syncFlatOdom_eventually_const_of_lt_top {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} (hω : ∀ x k, ω.move x k ∈ latticeNeighbors d x) {z : Fin d → ℤ}
    (hfin : infiniteFlatOdometer d η₀ ω z < ⊤) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, syncFlatOdom d η₀ ω t z = syncFlatOdom d η₀ ω t₀ z := by
  let U := (infiniteFlatOdometer d η₀ ω z).toNat
  have hU : infiniteFlatOdometer d η₀ ω z = (U : ℕ∞) := (ENat.natCast_toNat hfin.ne).symm
  have hle (t : ℕ) : syncFlatOdom d η₀ ω t z ≤ U := ENat.natCast_le_natCast.mp <| by
    rw [← hU]; exact syncFlatOdom_le_infiniteFlatOdometer hω t z
  have hne : (Set.range (fun t ↦ syncFlatOdom d η₀ ω t z)).Nonempty := ⟨_, 0, rfl⟩
  have hbdd : BddAbove (Set.range (fun t ↦ syncFlatOdom d η₀ ω t z)) :=
    ⟨U, by rintro _ ⟨t, rfl⟩; exact hle t⟩
  rcases Nat.sSup_mem hne hbdd with ⟨t₀, ht₀⟩
  have hle_t₀ (t : ℕ) : syncFlatOdom d η₀ ω t z ≤ syncFlatOdom d η₀ ω t₀ z := by
    have h1 : syncFlatOdom d η₀ ω t z ≤ sSup (Set.range (fun s ↦ syncFlatOdom d η₀ ω s z)) :=
      le_csSup hbdd ⟨t, rfl⟩
    exact h1.trans_eq ht₀.symm
  exact ⟨t₀, fun t ht ↦ le_antisymm (hle_t₀ t) (syncFlatOdom_mono d η₀ ω z ht)⟩

/-- Under local fixation, synchronous toppling stabilizes on every finite box `latticeBox d N` in
finitely many rounds, attaining `infiniteFlatOdometer` on every `z ∈ latticeBox d N`. -/
theorem exists_syncFlatOdom_eq_infiniteFlatOdometer_of_fixatesLocally {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} (hω : ∀ x k, ω.move x k ∈ latticeNeighbors d x)
    (hfix : FixatesLocally d η₀ ω) (N : ℕ) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ z ∈ latticeBox d N,
      (syncFlatOdom d η₀ ω t z : ℕ∞) = infiniteFlatOdometer d η₀ ω z := by
  have hfin (z : Fin d → ℤ) : infiniteFlatOdometer d η₀ ω z < ⊤ :=
    (infiniteMoveOdometer_lt_top_iff_infiniteFlatOdometer_lt_top η₀ ω z).mp (hfix z)
  choose M_of hM_of using fun z : Fin d → ℤ ↦ exists_leastActionFlatOdometer_eq_of_lt_top (hfin z)
  let M : ℕ := max N ((latticeBox d N).sup M_of)
  choose t_of ht_of using fun z : Fin d → ℤ ↦
    exists_syncFlatOdom_eventually_const_of_lt_top hω (hfin z)
  let T₀ : ℕ := (latticeBox d M).sup t_of
  refine ⟨T₀, fun t ht z hz ↦ le_antisymm (syncFlatOdom_le_infiniteFlatOdometer hω t z) ?_⟩
  have hzM : z ∈ latticeBox d M := latticeBox_mono (le_max_left _ _) hz
  have hM_ge : M_of z ≤ M := (Finset.le_sup (f := M_of) hz).trans (le_max_right _ _)
  rw [← hM_of z M hM_ge, leastActionFlatOdometer_def]
  rcases exists_legalSeq_agree_sync (η₀ := η₀) hω M t with ⟨β, hβ_leg, hβ_od, hβ_cfg⟩
  have hstabM : IsStableOn (latticeBox d M)
      (toppleOn (latticeBox d (M + t)) ω (initConfig η₀) β) := fun w hw ha ↦ by
    rw [hβ_cfg w hw] at ha
    have hstep : syncFlatOdom d η₀ ω (t + 1) w = syncFlatOdom d η₀ ω t w + 1 := by
      rw [syncFlatOdom_succ, ite_eq_left ha]
    have ht_w : t_of w ≤ t := (Finset.le_sup (f := t_of) hw).trans ht
    have h1 := ht_of w t ht_w
    have h2 := ht_of w (t + 1) (ht_w.trans (Nat.le_succ t))
    omega
  refine iSup₂_le fun α hα ↦ ?_
  rw [← hβ_od z hzM, ENat.natCast_le_natCast]
  exact wordOdom_le_of_isLegalSeq_of_isStableOn_sub (latticeBox_mono (Nat.le_add_right M t)) ω
    (restrictConfig_mono (latticeBox_mono (Nat.le_add_right M t)) le_rfl) hα hβ_leg hstabM z

private lemma wordOdom_le_syncFlatOdom {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hω : ∀ x k, ω.move x k ∈ latticeNeighbors d x) {N : ℕ} {α : List (Fin d → ℤ)}
    (hα : IsLegalSeq (latticeBox d N) ω (initConfig η₀) α) (z : Fin d → ℤ) :
    wordOdom α z ≤ syncFlatOdom d η₀ ω α.length z := by
  induction α generalizing z with
  | nil => simp
  | cons x γ ih =>
    rcases hα with ⟨hγ, hxN, hxact⟩
    simp only [List.length_cons]
    by_cases hzx : z = x
    · subst hzx; rw [wordOdom_cons_self]
      by_cases hlt : wordOdom γ z < syncFlatOdom d η₀ ω γ.length z
      · exact (Nat.succ_le_of_lt hlt).trans (syncFlatOdom_mono d η₀ ω z (Nat.le_succ _))
      · have heq : wordOdom γ z = syncFlatOdom d η₀ ω γ.length z :=
          le_antisymm (ih hγ z) (Nat.le_of_not_lt hlt)
        let R := max N (siteInfNorm z)
        rcases exists_legalSeq_agree_sync (η₀ := η₀) hω R γ.length
          with ⟨β, hβ_leg, hβ_od, hβ_cfg⟩
        have hsub : latticeBox d N ⊆ latticeBox d (R + γ.length) :=
          latticeBox_mono (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
        have hzR : z ∈ latticeBox d R := mem_latticeBox_iff.mpr (le_max_right _ _)
        have hact_s : (syncConfig d η₀ ω γ.length z).IsActive := by
          rw [← hβ_cfg z hzR]
          refine isActive_of_wordOdom_le_of_wordOdom_eq hsub ω
            (restrictConfig_mono hsub le_rfl) hγ hβ_leg (fun w ↦ ?_) hxN
            (by rw [hβ_od z hzR, heq]) hxact
          by_cases hw : w ∈ latticeBox d R
          · rw [hβ_od w hw]; exact ih hγ w
          · have hwN : w ∉ latticeBox d N := fun h ↦ hw (latticeBox_mono (le_max_left _ _) h)
            have hwγ : w ∉ γ := fun h ↦ hwN (mem_of_isLegalSeq hγ h)
            rw [(wordOdom_eq_zero_iff γ w).mpr hwγ]; exact Nat.zero_le _
        rw [syncFlatOdom_succ, ite_eq_left hact_s, heq]
    · rw [wordOdom_cons_of_ne (Ne.symm hzx)]
      exact (ih hγ z).trans (syncFlatOdom_mono d η₀ ω z (Nat.le_succ _))

/-- Unconditional synchronous flat-odometer supremum identity: for any nearest-neighbor stack `ω`
and initial configuration `η₀`, `⨆ t, syncFlatOdom d η₀ ω t x = infiniteFlatOdometer d η₀ ω x`. -/
theorem iSup_syncFlatOdom_eq_infiniteFlatOdometer {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} (hω : ∀ x k, ω.move x k ∈ latticeNeighbors d x) (x : Fin d → ℤ) :
    (⨆ t : ℕ, (syncFlatOdom d η₀ ω t x : ℕ∞)) = infiniteFlatOdometer d η₀ ω x := by
  refine le_antisymm (iSup_le fun t ↦ syncFlatOdom_le_infiniteFlatOdometer hω t x) ?_
  rw [infiniteFlatOdometer_def]
  exact iSup_le fun N ↦ iSup₂_le fun α hα ↦
    (ENat.natCast_le_natCast.mpr (wordOdom_le_syncFlatOdom hω hα x)).trans
      (le_iSup (fun t ↦ (syncFlatOdom d η₀ ω t x : ℕ∞)) α.length)

/-- Terminal infinite-volume sleeping indicator at site `x`, defined from the infinite-volume
movement odometer via interior mass balance. -/
noncomputable def terminalSleepInd (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) : ℕ :=
  η₀ x + (∑ y ∈ latticeNeighbors d x,
    stepCount ω.move y x (infiniteMoveOdometer d η₀ ω y).toNat) -
    (infiniteMoveOdometer d η₀ ω x).toNat

/-- Definitional expansion of `terminalSleepInd`. -/
theorem terminalSleepInd_def (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    terminalSleepInd d η₀ ω x =
      η₀ x + (∑ y ∈ latticeNeighbors d x,
        stepCount ω.move y x (infiniteMoveOdometer d η₀ ω y).toNat) -
        (infiniteMoveOdometer d η₀ ω x).toNat := rfl

/-- Translation equivariance of `terminalSleepInd`. -/
theorem terminalSleepInd_shift (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    terminalSleepInd d (latticeShift h η₀) (arwLatticeShift h ω) x =
      terminalSleepInd d η₀ ω (x + h) := by
  simp only [terminalSleepInd_def, latticeShift_apply, infiniteMoveOdometer_shift]
  congr 1; congr 1
  have hnb : latticeNeighbors d (x + h) = (latticeNeighbors d x).image (· + h) := by
    ext y; simp only [Finset.mem_image, mem_latticeNeighbors_iff]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨x + PaperLib.ProbabilityTheory.latticeSignedBasis d p, ⟨p, rfl⟩, by
        rw [← hp]; abel⟩
    · rintro ⟨u, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, by abel⟩
  rw [hnb, Finset.sum_image (fun a _ b _ hab ↦ add_right_cancel hab)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsc : ∀ m, stepCount (arwLatticeShift h ω).move y x m = stepCount ω.move (y + h) (x + h) m :=
    fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [stepCount_succ, stepCount_succ, ih, arwLatticeShift_move]
        have hiff : ω.move (y + h) m - h = x ↔ ω.move (y + h) m = x + h :=
          ⟨fun e ↦ by rw [← e, sub_add_cancel], fun e ↦ sub_eq_iff_eq_add.mpr e⟩
        by_cases hc : ω.move (y + h) m = x + h
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  exact hsc _

/-- Joint measurability of `terminalSleepInd` on `((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)`. -/
@[fun_prop] theorem measurable_terminalSleepInd (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      terminalSleepInd d q.1 q.2 x) := by
  have hm_eta : Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ q.1 x) :=
    (measurable_pi_apply x).comp measurable_fst
  have hm_mo (y : Fin d → ℤ) : Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      (infiniteMoveOdometer d q.1 q.2 y).toNat) :=
    Measurable.of_discrete.comp (measurable_infiniteMoveOdometer y)
  have hm_sc (y : Fin d → ℤ) : Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      stepCount q.2.move y x (infiniteMoveOdometer d q.1 q.2 y).toNat) := by
    intro s _
    have hpre : (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
        stepCount q.2.move y x (infiniteMoveOdometer d q.1 q.2 y).toNat) ⁻¹' s =
        ⋃ m : ℕ, ((fun q ↦ (infiniteMoveOdometer d q.1 q.2 y).toNat) ⁻¹' {m}) ∩
          ((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
            stepCount q.2.move y x m) ⁻¹' s) := by
      ext q; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ ↦ hm ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦ (hm_mo y (measurableSet_singleton m)).inter
      (((measurable_stepCount y x m).comp measurable_snd) MeasurableSet.of_discrete)
  have hfun : (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ terminalSleepInd d q.1 q.2 x) =
      fun q ↦ q.1 x + (∑ y ∈ latticeNeighbors d x,
        stepCount q.2.move y x (infiniteMoveOdometer d q.1 q.2 y).toNat) -
        (infiniteMoveOdometer d q.1 q.2 x).toNat := funext fun q ↦ terminalSleepInd_def d q.1 q.2 x
  rw [hfun]
  exact (hm_eta.add (Finset.measurable_sum _ fun y _ ↦ hm_sc y)).sub (hm_mo x)

/-- Under local fixation, for every site `x`, `(syncConfig d η₀ ω t x).particleCount` is eventually
constant and equal to `terminalSleepInd d η₀ ω x ≤ 1`. -/
theorem particleCount_syncConfig_eventually_eq {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hω : ∀ z k, ω.move z k ∈ latticeNeighbors d z) (hfix : FixatesLocally d η₀ ω)
    (x : Fin d → ℤ) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      (syncConfig d η₀ ω t x).particleCount = terminalSleepInd d η₀ ω x ∧
        terminalSleepInd d η₀ ω x ≤ 1 := by
  let R := siteInfNorm x + 1
  rcases exists_syncFlatOdom_eq_infiniteFlatOdometer_of_fixatesLocally hω hfix R with ⟨T₀, hT₀⟩
  have hfin (z : Fin d → ℤ) : infiniteFlatOdometer d η₀ ω z < ⊤ :=
    (infiniteMoveOdometer_lt_top_iff_infiniteFlatOdometer_lt_top η₀ ω z).mp (hfix z)
  have hmo (t : ℕ) (ht : T₀ ≤ t) (z : Fin d → ℤ) (hz : z ∈ latticeBox d R) :
      syncMoveOdom d η₀ ω t z = (infiniteMoveOdometer d η₀ ω z).toNat := by
    have hfl : syncFlatOdom d η₀ ω t z = (infiniteFlatOdometer d η₀ ω z).toNat := by
      have h := hT₀ t ht z hz
      exact (congrArg ENat.toNat h).trans rfl
    rw [syncMoveOdom_def, hfl, infiniteMoveOdometer_toNat_eq_blockIndex (hfin z)]
  have hxR : x ∈ latticeBox d R := mem_latticeBox_iff.mpr (by omega)
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have hbal := sync_mass_balance d η₀ ω t x
  have hsum : ∑ y ∈ latticeNeighbors d x, stepCount ω.move y x (syncMoveOdom d η₀ ω t y) =
      ∑ y ∈ latticeNeighbors d x, stepCount ω.move y x (infiniteMoveOdometer d η₀ ω y).toNat :=
    Finset.sum_congr rfl fun y hy ↦ by
      have hyR : y ∈ latticeBox d R := by
        rw [mem_latticeBox_iff]; have := siteInfNorm_le_add_one_of_mem_latticeNeighbors hy; omega
      rw [hmo t ht y hyR]
  have hmx := hmo t ht x hxR
  have hnot_act : ¬ (syncConfig d η₀ ω t x).IsActive := fun ha ↦ by
    have h1 := hT₀ t ht x hxR
    have h2 := hT₀ (t + 1) (ht.trans (Nat.le_succ t)) x hxR
    have h3 : syncFlatOdom d η₀ ω (t + 1) x = syncFlatOdom d η₀ ω t x + 1 := by
      rw [syncFlatOdom_succ, ite_eq_left ha]
    have h4 : syncFlatOdom d η₀ ω t x = syncFlatOdom d η₀ ω (t + 1) x :=
      ENat.natCast_inj.mp (h1.trans h2.symm)
    omega
  have hpc_le : (syncConfig d η₀ ω t x).particleCount ≤ 1 := by
    cases hst : syncConfig d η₀ ω t x with
    | zero => simp
    | sleepy => simp
    | active _ => rw [hst] at hnot_act; exact absurd rfl hnot_act
  have heq : (syncConfig d η₀ ω t x).particleCount = terminalSleepInd d η₀ ω x := by
    rw [terminalSleepInd_def]; omega
  exact ⟨heq, heq ▸ hpc_le⟩

/-- Under local fixation, `terminalSleepInd d η₀ ω x ≤ 1` for every site `x`. -/
theorem terminalSleepInd_le_one_of_fixatesLocally {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hω : ∀ z k, ω.move z k ∈ latticeNeighbors d z) (hfix : FixatesLocally d η₀ ω)
    (x : Fin d → ℤ) : terminalSleepInd d η₀ ω x ≤ 1 :=
  (Exists.choose_spec (particleCount_syncConfig_eventually_eq hω hfix x) _ le_rfl).2

/-- Coupling `terminalSleepInd` with finite-volume `sleepField`: if `x` and all its neighbors lie
inside `latticeBox d N` and their finite-box flat odometers already match `infiniteFlatOdometer`,
then `terminalSleepInd d η₀ ω x = sleepField (latticeBox d N) η₀ ω x`. -/
theorem terminalSleepInd_eq_sleepField_of_box_odometer_eq {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} (hω : ∀ z k, ω.move z k ∈ latticeNeighbors d z)
    (hfix : FixatesLocally d η₀ ω) {N : ℕ} (hstab : StabilizesOn (latticeBox d N) ω (initConfig η₀))
    {x : Fin d → ℤ} (hx : x ∈ latticeBox d N) (hnb : ∀ y ∈ latticeNeighbors d x, y ∈ latticeBox d N)
    (hod_x : leastActionFlatOdometer (latticeBox d N) (initConfig η₀) ω x =
      infiniteFlatOdometer d η₀ ω x)
    (hod_nb : ∀ y ∈ latticeNeighbors d x,
      leastActionFlatOdometer (latticeBox d N) (initConfig η₀) ω y =
        infiniteFlatOdometer d η₀ ω y) :
    terminalSleepInd d η₀ ω x = sleepField (latticeBox d N) η₀ ω x := by
  have hfin (z : Fin d → ℤ) : infiniteFlatOdometer d η₀ ω z < ⊤ :=
    (infiniteMoveOdometer_lt_top_iff_infiniteFlatOdometer_lt_top η₀ ω z).mp (hfix z)
  rcases hstab with ⟨β, hβ⟩
  have hmo_eq (z : Fin d → ℤ)
      (hz : leastActionFlatOdometer (latticeBox d N) (initConfig η₀) ω z =
        infiniteFlatOdometer d η₀ ω z) :
      moveOdometer (latticeBox d N) η₀ ω z = (infiniteMoveOdometer d η₀ ω z).toNat := by
    rw [moveOdometer_eq_of_isStabilizingSeq hβ z, infiniteMoveOdometer_toNat_eq_blockIndex (hfin z)]
    have hfl : wordOdom β z = (infiniteFlatOdometer d η₀ ω z).toNat := by
      have h := (leastActionFlatOdometer_eq_of_isStabilizingSeq hβ z).symm.trans hz
      exact (congrArg ENat.toNat h).trans rfl
    rw [hfl]
  have hmb := mass_balance_interior (adj := latticeNeighbors d) ⟨β, hβ⟩ (fun z _ k ↦ hω z k) hx
  have hflt : (latticeBox d N).filter (fun y ↦ x ∈ latticeNeighbors d y) =
      latticeNeighbors d x := by
    ext y; simp only [Finset.mem_filter, latticeNeighbors_symm]
    exact ⟨fun h ↦ h.2, fun hy ↦ ⟨hnb y hy, hy⟩⟩
  rw [hflt] at hmb
  rw [terminalSleepInd_def]
  have hsum :
      ∑ y ∈ latticeNeighbors d x, stepCount ω.move y x (infiniteMoveOdometer d η₀ ω y).toNat =
      ∑ y ∈ latticeNeighbors d x, stepCount ω.move y x (moveOdometer (latticeBox d N) η₀ ω y) :=
    Finset.sum_congr rfl fun y hy ↦ by rw [hmo_eq y (hod_nb y hy)]
  rw [hsum, ← hmo_eq x hod_x]; omega

end SynchronousVsInfinite

/-! ### 2. Mass-transport lower bound in dimensions `1 ≤ d ≤ 2` -/

section MassTransport

variable {d : ℕ}

private lemma measurable_fracMass_prod (t : ℕ) (x y : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ fracMass d q.1 q.2 t x y) := by
  let R := siteInfNorm y
  let B := latticeBox d (R + t)
  let proj : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) →
      (↥B → ℕ) × (↥B × Fin t → Fin d → ℤ) × (↥B × Fin t → ℕ) :=
    fun q ↦ (fun z ↦ q.1 z.val, fun p ↦ q.2.move p.1.val p.2.val, fun p ↦ q.2.sleep p.1.val p.2.val)
  have hproj : Measurable proj :=
    (Measurable.of_eval fun z : ↥B ↦ (measurable_pi_apply z.val).comp measurable_fst).prodMk
    ((Measurable.of_eval fun p : ↥B × Fin t ↦
      (measurable_pi_apply p.2.val).comp
        ((measurable_pi_apply p.1.val).comp (measurable_move.comp measurable_snd))).prodMk
    (Measurable.of_eval fun p : ↥B × Fin t ↦
      (measurable_pi_apply p.2.val).comp
        ((measurable_pi_apply p.1.val).comp (measurable_sleep.comp measurable_snd))))
  let extQ : (↥B → ℕ) × (↥B × Fin t → Fin d → ℤ) × (↥B × Fin t → ℕ) →
      ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) := fun v ↦
    (fun z ↦ if hz : z ∈ B then v.1 ⟨z, hz⟩ else 0,
     ⟨fun z k ↦ if hz : z ∈ B then if hk : k < t then v.2.1 (⟨z, hz⟩, ⟨k, hk⟩) else 0 else 0,
      fun z k ↦ if hz : z ∈ B then if hk : k < t then v.2.2 (⟨z, hz⟩, ⟨k, hk⟩) else 0 else 0⟩)
  have hfact : (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ fracMass d q.1 q.2 t x y) =
      (fun v ↦ fracMass d (extQ v).1 (extQ v).2 t x y) ∘ proj := funext fun q ↦
    fracMass_eq_of_eq_on_box d (R := R) (t := t) (fun z hz ↦ by simp [extQ, proj, B, hz])
      (fun z hz k hk ↦ by simp [extQ, proj, B, hz, hk])
      (fun z hz k hk ↦ by simp [extQ, proj, B, hz, hk])
      t le_rfl x y (mem_latticeBox_iff.mpr (by omega))
  rw [hfact]
  exact Measurable.of_discrete.comp hproj

private lemma fracMass_le_eval (t : ℕ) (x y : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
    {ω : ARWStack (Fin d → ℤ)} (hω : ∀ z k, ω.move z k ∈ latticeNeighbors d z) :
    fracMass d η₀ ω t x y ≤ (η₀ x : ℝ) := by
  by_cases hy : y ∈ (latticeBox d t).image (· + x)
  · calc fracMass d η₀ ω t x y
        ≤ ∑ z ∈ (latticeBox d t).image (· + x), fracMass d η₀ ω t x z :=
          Finset.single_le_sum (f := fun z ↦ fracMass d η₀ ω t x z)
            (fun _ _ ↦ fracMass_nonneg d η₀ ω t x _) hy
      _ = (η₀ x : ℝ) := sum_fracMass_origin d η₀ ω hω t x
  · have hgt : t < siteInfNorm (y - x) := by
      by_contra hle; push Not at hle
      exact hy (Finset.mem_image.mpr ⟨y - x, mem_latticeBox_iff.mpr hle, sub_add_cancel y x⟩)
    rw [fracMass_eq_zero_of_siteInfNorm_sub_gt d η₀ ω t hgt]; exact Nat.cast_nonneg _

private noncomputable def limFracMass (d : ℕ) (x y : Fin d → ℤ)
    (q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) : ℝ :=
  ENNReal.toReal (limsup (fun t : ℕ ↦ ENNReal.ofReal (fracMass d q.1 q.2 t x y)) atTop)

private lemma ae_tendsto_fracMass_limFracMass [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)}
    (hfix : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ∀ x y : Fin d → ℤ,
      Tendsto (fun t ↦ fracMass d q.1 q.2 t x y) atTop (𝓝 (limFracMass d x y q)) := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have hω_ae : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam),
      ∀ z k, q.2.move z k ∈ latticeNeighbors d z :=
    QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := ν))
      (ae_forall_move_mem_adj (latticeNeighbors_nonempty d) lam)
  filter_upwards [hω_ae, hfix] with q hω hfq x y
  rcases exists_syncFlatOdom_eq_infiniteFlatOdometer_of_fixatesLocally hω hfq
    (siteInfNorm y + 1) with ⟨T₀, hT₀⟩
  have hconst : ∀ t ≥ T₀, fracMass d q.1 q.2 t x y = fracMass d q.1 q.2 T₀ x y :=
    fracMass_const_after_stabilize d q.1 q.2 x y fun s hs z hz ↦ by
      have hzB : z ∈ latticeBox d (siteInfNorm y + 1) := by
        rcases Finset.mem_insert.mp hz with rfl | hnb
        · exact mem_latticeBox_iff.mpr (by omega)
        · rw [mem_latticeBox_iff]
          have := siteInfNorm_le_add_one_of_mem_latticeNeighbors hnb; omega
      exact ENat.natCast_inj.mp
        ((hT₀ (s + 1) (hs.trans (Nat.le_succ s)) z hzB).trans (hT₀ s hs z hzB).symm)
  have hlim_ev : (fun t ↦ ENNReal.ofReal (fracMass d q.1 q.2 t x y)) =ᶠ[atTop]
      fun _ ↦ ENNReal.ofReal (fracMass d q.1 q.2 T₀ x y) :=
    (eventually_ge_atTop T₀).mono fun t ht ↦ by dsimp only; rw [hconst t ht]
  have hlim_eq : limFracMass d x y q = fracMass d q.1 q.2 T₀ x y := by
    dsimp only [limFracMass]
    rw [limsup_congr hlim_ev, limsup_const, ENNReal.toReal_ofReal (fracMass_nonneg _ _ _ _ _ _)]
  rw [hlim_eq]
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop T₀).mono fun t ht ↦ (hconst t ht).symm)

private lemma integrable_eval_prod_of_ergodic [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (x : Fin d → ℤ) :
    Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ (q.1 x : ℝ))
      (ν.prod (arwStackMeasure (latticeNeighbors d) lam)) := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have h1 : Integrable (fun η : (Fin d → ℤ) → ℕ ↦ (η x : ℝ)) ν := by
    have hmp := hν.1.isLatticeShiftInvariant x
    have hm : AEStronglyMeasurable (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ))
        (ν.map (latticeShift x)) := by rw [hmp.map_eq]; exact hν.2.1.aestronglyMeasurable
    rw [show (fun η : (Fin d → ℤ) → ℕ ↦ (η x : ℝ)) =
        (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) ∘ latticeShift x by ext η; simp]
    exact (integrable_map_measure hm hmp.measurable.aemeasurable).mp
      (by rw [hmp.map_eq]; exact hν.2.1)
  exact h1.comp_fst (arwStackMeasure (latticeNeighbors d) lam)

private lemma ae_forall_move_mem_adj_prod [NeZero d] (lam : ℝ)
    (ν : Measure ((Fin d → ℤ) → ℕ)) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam),
      ∀ z k, q.2.move z k ∈ latticeNeighbors d z :=
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := ν))
    (ae_forall_move_mem_adj (latticeNeighbors_nonempty d) lam)

private lemma integral_sum_limFracMass_le_terminalSleepInd [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hfix : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2)
    (R : ℕ) :
    ∑ y ∈ latticeBox d R,
        ∫ q, limFracMass d 0 y q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) ≤
      ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ)
        ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) := by
  have _ := hν.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
  have hω_ae := ae_forall_move_mem_adj_prod lam ν
  have hf_tendsto := ae_tendsto_fracMass_limFracMass lam hfix
  have hfLim_meas (x y : Fin d → ℤ) : Measurable (limFracMass d x y) :=
    ENNReal.measurable_toReal.comp
      (Measurable.limsup fun t ↦ ENNReal.measurable_ofReal.comp (measurable_fracMass_prod t x y))
  have hfLim_int (x y : Fin d → ℤ) : Integrable (limFracMass d x y) P :=
    (integrable_eval_prod_of_ergodic lam hν x).mono' (hfLim_meas x y).aestronglyMeasurable
      (by filter_upwards [hω_ae, hf_tendsto] with q hω ht
          rw [Real.norm_eq_abs,
            abs_of_nonneg (show 0 ≤ limFracMass d x y q from ENNReal.toReal_nonneg)]
          exact le_of_tendsto (ht x y) (Eventually.of_forall fun t ↦ fracMass_le_eval t x y q.1 hω))
  have hshift_eq (y : Fin d → ℤ) :
      ∫ q, limFracMass d 0 y q ∂P = ∫ q, limFracMass d (-y) 0 q ∂P := by
    have hmp := measurePreserving_arwProdShift hν.1.isLatticeShiftInvariant lam (-y)
    have h1 := integral_map_of_stronglyMeasurable (μ := P) hmp.measurable
      (hfLim_meas 0 y).stronglyMeasurable
    change ∫ q, limFracMass d 0 y q ∂P.map (arwProdShift (-y)) =
        ∫ q, limFracMass d 0 y (arwProdShift (-y) q) ∂P at h1
    rw [hmp.map_eq] at h1; rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun ⟨η, ω⟩ ↦ ?_)
    dsimp only [limFracMass]; rw [arwProdShift_apply]
    have hsh : ∀ t, fracMass d (latticeShift (-y) η) (arwLatticeShift (-y) ω) t 0 y =
        fracMass d η ω t (-y) 0 := fun t ↦ by
      rw [latticeShift_def, fracMass_shift, zero_add, add_neg_cancel]
    simp_rw [hsh]
  have hts_int : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      (terminalSleepInd d q.1 q.2 0 : ℝ)) P :=
    (integrable_const (1 : ℝ)).mono'
      (Measurable.of_discrete.comp (measurable_terminalSleepInd 0)).aestronglyMeasurable
      (by filter_upwards [hω_ae, hfix] with q hω hfq
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast terminalSleepInd_le_one_of_fixatesLocally hω hfq 0)
  have hreidx : ∑ y ∈ latticeBox d R, ∫ q, limFracMass d 0 y q ∂P =
      ∑ x ∈ latticeBox d R, ∫ q, limFracMass d x 0 q ∂P := by
    calc ∑ y ∈ latticeBox d R, ∫ q, limFracMass d 0 y q ∂P
        = ∑ y ∈ latticeBox d R, ∫ q, limFracMass d (-y) 0 q ∂P :=
          Finset.sum_congr rfl fun y _ ↦ hshift_eq y
      _ = ∑ x ∈ latticeBox d R, ∫ q, limFracMass d x 0 q ∂P :=
          Finset.sum_nbij (fun y ↦ -y)
            (fun y hy ↦ by rw [mem_latticeBox_iff] at hy ⊢; simpa using hy)
            (fun _ _ _ _ h ↦ neg_injective h)
            (fun x hx ↦ ⟨-x, by rw [Finset.mem_coe, mem_latticeBox_iff] at hx ⊢; simpa using hx,
              neg_neg x⟩) (fun _ _ ↦ rfl)
  rw [hreidx, ← integral_finsetSum _ fun x _ ↦ hfLim_int x 0]
  refine integral_mono_ae (integrable_finsetSum _ fun x _ ↦ hfLim_int x 0) hts_int ?_
  filter_upwards [hω_ae, hfix, hf_tendsto] with q hω hfq ht
  rcases particleCount_syncConfig_eventually_eq hω hfq 0 with ⟨T₁, hT₁⟩
  refine le_of_tendsto (tendsto_finsetSum _ fun x _ ↦ ht x 0)
    ((eventually_ge_atTop (max R T₁)).mono fun t ht' ↦ ?_)
  have hle_t : ∑ x ∈ latticeBox d R, fracMass d q.1 q.2 t x 0 ≤
      ∑ x ∈ (latticeBox d t).image (· + (0 : Fin d → ℤ)), fracMass d q.1 q.2 t x 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx ↦ Finset.mem_image.mpr ⟨x, latticeBox_mono (le_trans (le_max_left R T₁) ht') hx,
        add_zero x⟩)
      (fun _ _ _ ↦ fracMass_nonneg _ _ _ _ _ _)
  rw [sum_fracMass_target d q.1 q.2 t 0, (hT₁ t (le_trans (le_max_right R T₁) ht')).1] at hle_t
  exact hle_t

private lemma integral_sum_fracMass_outside_prod_le [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (L R t : ℕ) :
    ∫ q, (∑ y ∈ latticeBox d t \ latticeBox d R, fracMass d q.1 q.2 t 0 y)
        ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) ≤
      (∫ q, (if (L : ℕ∞) < infiniteMoveOdometer d q.1 q.2 0 then (q.1 0 : ℝ) else 0)
        ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam)) +
      ζ * (dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L} := by
  have _ := hν.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let μ := arwStackMeasure (latticeNeighbors d) lam
  let P := ν.prod μ
  let gL : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) → ℝ := fun q ↦
    if (L : ℕ∞) < infiniteMoveOdometer d q.1 q.2 0 then (q.1 0 : ℝ) else 0
  have hω_ae : ∀ᵐ q ∂P, ∀ z k, q.2.move z k ∈ latticeNeighbors d z :=
    QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := ν))
      (ae_forall_move_mem_adj (latticeNeighbors_nonempty d) lam)
  have hη0_int := integrable_eval_prod_of_ergodic lam hν 0
  have hgL_meas : Measurable gL := Measurable.ite
    (measurable_infiniteMoveOdometer 0
      (MeasurableSet.of_discrete : MeasurableSet {a | (L : ℕ∞) < a}))
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      ((measurable_pi_apply 0).comp measurable_fst)) measurable_const
  have hgL_int : Integrable gL P := hη0_int.mono' hgL_meas.aestronglyMeasurable
    (Eventually.of_forall fun q ↦ by dsimp only [gL]; split_ifs <;> simp)
  have hout_int : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      ∑ y ∈ latticeBox d t \ latticeBox d R, fracMass d q.1 q.2 t 0 y) P :=
    integrable_finsetSum _ fun y _ ↦
      hη0_int.mono' (measurable_fracMass_prod t 0 y).aestronglyMeasurable
        (hω_ae.mono fun q hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (fracMass_nonneg _ _ _ _ _ _)]
          exact fracMass_le_eval t 0 y q.1 hω)
  rw [integral_prod _ hout_int, integral_prod _ hgL_int]
  have hrhs_int : Integrable (fun η : (Fin d → ℤ) → ℕ ↦
      (∫ ω, gL (η, ω) ∂μ) +
        (η 0 : ℝ) * (dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L}) ν :=
    hgL_int.integral_prod_left.add (hν.2.1.mul_const _)
  have hpt : ∀ η : (Fin d → ℤ) → ℕ,
      (∫ ω, (∑ y ∈ latticeBox d t \ latticeBox d R, fracMass d η ω t 0 y) ∂μ) ≤
        (∫ ω, gL (η, ω) ∂μ) +
          (η 0 : ℝ) * (dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L} := fun η ↦ by
    refine (integral_sum_fracMass_outside_le lam η L R t).trans (add_le_add_left ?_ _)
    have hsub_ev : ∀ᵐ ω ∂μ,
        ({ω' | L < syncMoveOdom d η ω' t 0}.indicator (fun _ ↦ (η 0 : ℝ)) ω) ≤ gL (η, ω) := by
      filter_upwards [ae_forall_move_mem_adj (latticeNeighbors_nonempty d) lam] with ω hω
      dsimp only [gL]
      by_cases h1 : L < syncMoveOdom d η ω t 0
      · have h2 : (L : ℕ∞) < infiniteMoveOdometer d η ω 0 :=
          lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr h1)
            (syncMoveOdom_le_infiniteMoveOdometer hω t 0)
        rw [Set.indicator_of_mem h1, ite_eq_left h2]
      · rw [Set.indicator_of_notMem h1]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
    have hEm : MeasurableSet {ω' : ARWStack (Fin d → ℤ) | L < syncMoveOdom d η ω' t 0} :=
      (measurable_syncMoveOdom η t 0) (MeasurableSet.of_discrete : MeasurableSet {m | L < m})
    have hgL_η_int : Integrable (fun ω ↦ gL (η, ω)) μ :=
      (integrable_const (η 0 : ℝ)).mono'
        (hgL_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by dsimp only [gL]; split_ifs <;> simp)
    calc (η 0 : ℝ) * μ.real {ω' | L < syncMoveOdom d η ω' t 0}
        = ∫ ω, {ω' | L < syncMoveOdom d η ω' t 0}.indicator (fun _ ↦ (η 0 : ℝ)) ω ∂μ := by
          rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, gL (η, ω) ∂μ :=
          integral_mono_ae ((integrable_const _).indicator hEm) hgL_η_int hsub_ev
  calc ∫ η, (∫ ω, (∑ y ∈ latticeBox d t \ latticeBox d R, fracMass d η ω t 0 y) ∂μ) ∂ν
      ≤ ∫ η, ((∫ ω, gL (η, ω) ∂μ) +
          (η 0 : ℝ) * (dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L}) ∂ν :=
        integral_mono hout_int.integral_prod_left hrhs_int hpt
    _ = (∫ η, (∫ ω, gL (η, ω) ∂μ) ∂ν) +
          ζ * (dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L} := by
        rw [integral_add hgL_int.integral_prod_left (hν.2.1.mul_const _),
          integral_mul_const, hν.2.2]

/-- **Mass-transport lower bound in dimensions `1 ≤ d ≤ 2`**: if an ergodic initial law `ν` of
density `ζ` fixates locally almost surely under `ν ⊗ ℙ_λ`, then
`ζ ≤ ∫ terminalSleepInd d q.1 q.2 0 ∂(ν ⊗ ℙ_λ)`. -/
theorem integral_terminalSleepInd_ge_density_of_fixatesLocally [NeZero d] (hd : d ≤ 2) (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hfix : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) :
    ζ ≤ ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ)
        ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) := by
  have _ := hν.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
  have hω_ae := ae_forall_move_mem_adj_prod lam ν
  have hf_tendsto := ae_tendsto_fracMass_limFracMass lam hfix
  have hη0_int := integrable_eval_prod_of_ergodic lam hν 0
  suffices hlow : ∀ ε > 0, ζ - ε ≤ ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P by
    by_contra hlt; push Not at hlt
    have := hlow ((ζ - ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P) / 2) (by linarith); linarith
  intro ε hε
  let gL (L : ℕ) (q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) : ℝ :=
    if (L : ℕ∞) < infiniteMoveOdometer d q.1 q.2 0 then (q.1 0 : ℝ) else 0
  have hgL_meas (L : ℕ) : Measurable (gL L) := Measurable.ite
    (measurable_infiniteMoveOdometer 0
      (MeasurableSet.of_discrete : MeasurableSet {a | (L : ℕ∞) < a}))
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      ((measurable_pi_apply 0).comp measurable_fst)) measurable_const
  have hgL_tendsto : Tendsto (fun L ↦ ∫ q, gL L q ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _q, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_of_dominated_convergence (fun q ↦ (q.1 0 : ℝ))
      (fun L ↦ (hgL_meas L).aestronglyMeasurable) hη0_int
      (fun L ↦ Eventually.of_forall fun q ↦ by dsimp only [gL]; split_ifs <;> simp) ?_
    filter_upwards [hfix] with q hfq
    let M₀ := (infiniteMoveOdometer d q.1 q.2 0).toNat
    have hM₀ : infiniteMoveOdometer d q.1 q.2 0 = (M₀ : ℕ∞) := (ENat.natCast_toNat (hfq 0).ne).symm
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop M₀).mono fun L hL ↦ by
      dsimp only [gL]; rw [hM₀]
      exact (ite_eq_right (by rw [ENat.natCast_lt_natCast]; omega)).symm)
  obtain ⟨L, hL⟩ := ((tendsto_order.mp hgL_tendsto).2 (ε / 2) (by linarith)).exists
  have hwalk_lim : Tendsto (fun R : ℕ ↦
      ζ * (dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L}) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_measureReal_dirWalkZeroVisits_le hd L).const_mul ζ
  obtain ⟨R, hR⟩ := ((tendsto_order.mp hwalk_lim).2 (ε / 2) (by linarith)).exists
  have hstep_t (t : ℕ) (ht : R ≤ t) :
      ζ - ε ≤ ∑ y ∈ latticeBox d R, ∫ q, fracMass d q.1 q.2 t 0 y ∂P := by
    have hft_int (y : Fin d → ℤ) :
        Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
          fracMass d q.1 q.2 t 0 y) P :=
      hη0_int.mono' (measurable_fracMass_prod t 0 y).aestronglyMeasurable
        (hω_ae.mono fun q hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (fracMass_nonneg _ _ _ _ _ _)]
          exact fracMass_le_eval t 0 y q.1 hω)
    have hsplit : ∀ᵐ q ∂P, (q.1 0 : ℝ) =
        (∑ y ∈ latticeBox d R, fracMass d q.1 q.2 t 0 y) +
        (∑ y ∈ latticeBox d t \ latticeBox d R, fracMass d q.1 q.2 t 0 y) := by
      filter_upwards [hω_ae] with q hω
      have htot := sum_fracMass_origin d q.1 q.2 hω t 0
      rw [show (latticeBox d t).image (· + (0 : Fin d → ℤ)) = latticeBox d t by ext z; simp] at htot
      rw [add_comm, Finset.sum_sdiff (latticeBox_mono ht), htot]
    have hζ_eq : ∫ q, (q.1 0 : ℝ) ∂P = ζ := by
      rw [integral_prod _ hη0_int]; simp_rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact hν.2.2
    have hsum_eq : ζ = (∑ y ∈ latticeBox d R, ∫ q, fracMass d q.1 q.2 t 0 y ∂P) +
        ∫ q, (∑ y ∈ latticeBox d t \ latticeBox d R, fracMass d q.1 q.2 t 0 y) ∂P := by
      rw [← hζ_eq, integral_congr_ae hsplit,
        integral_add (integrable_finsetSum _ fun y _ ↦ hft_int y)
          (integrable_finsetSum _ fun y _ ↦ hft_int y),
        integral_finsetSum _ fun y _ ↦ hft_int y]
    have hout_bound := integral_sum_fracMass_outside_prod_le lam hν L R t
    linarith
  have hlim_BR : Tendsto (fun t ↦ ∑ y ∈ latticeBox d R, ∫ q, fracMass d q.1 q.2 t 0 y ∂P) atTop
      (𝓝 (∑ y ∈ latticeBox d R, ∫ q, limFracMass d 0 y q ∂P)) :=
    tendsto_finsetSum _ fun y _ ↦ tendsto_integral_of_dominated_convergence (fun q ↦ (q.1 0 : ℝ))
      (fun t ↦ (measurable_fracMass_prod t 0 y).aestronglyMeasurable) hη0_int
      (fun t ↦ hω_ae.mono fun q hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (fracMass_nonneg _ _ _ _ _ _)]
        exact fracMass_le_eval t 0 y q.1 hω)
      (hf_tendsto.mono fun q hq ↦ hq 0 y)
  exact (ge_of_tendsto hlim_BR ((eventually_ge_atTop R).mono hstep_t)).trans
    (integral_sum_limFracMass_le_terminalSleepInd lam hν hfix R)

end MassTransport

/-! ### 3. Rolla's finite-volume sleeping activity criterion and universal bounds (`1 ≤ d ≤ 2`) -/

section ActivityCriterion

variable {d : ℕ}

private lemma tendsto_box_boundary_ratio (d K : ℕ) :
    Tendsto (fun N : ℕ ↦
        (((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ)) / ((latticeBox d N).card : ℝ))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ ↦
      ((2 * ((N - K - 1 : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ d) atTop (𝓝 ((1 : ℝ) ^ d)) := by
    refine Tendsto.pow ?_ d
    have hlin : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (2 * ((K + 1 : ℕ) : ℝ)) / (2 * (N : ℝ) + 1))
        atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      exact ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
    rw [sub_zero] at hlin
    refine hlin.congr' ((eventually_ge_atTop (K + 1)).mono fun N hN ↦ ?_)
    dsimp only
    have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hsub : ((N - K - 1 : ℕ) : ℝ) = (N : ℝ) - ((K + 1 : ℕ) : ℝ) := by
      have : N - K - 1 = N - (K + 1) := by omega
      rw [this, Nat.cast_sub hN]
    rw [hsub]; field_simp [hpos.ne']; push_cast; ring
  rw [one_pow] at hlim
  have hlim0 : Tendsto (fun N : ℕ ↦
      (1 : ℝ) - ((2 * ((N - K - 1 : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ d) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  refine hlim0.congr' ((eventually_ge_atTop (K + 1)).mono fun N hN ↦ ?_)
  dsimp only
  have hsub : latticeBox d (N - K - 1) ⊆ latticeBox d N := latticeBox_mono (by omega)
  have hcard_pos : (0 : ℝ) < ((latticeBox d N).card : ℝ) :=
    Nat.cast_pos.mpr (latticeBox_nonempty d N).card_pos
  rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), sub_div,
    div_self hcard_pos.ne', card_latticeBox, card_latticeBox]
  push_cast; rw [div_pow]

private lemma integral_totalSleepingCount_prod_le [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} [IsProbabilityMeasure ν] {ρ b : ℝ} (hρ : 0 ≤ ρ) (N : ℕ)
    (htailN : ∀ η₀ : (Fin d → ℤ) → ℕ,
      (arwStackMeasure (latticeNeighbors d) lam).real
        {ω | ρ * ((latticeBox d N).card : ℝ) ≤ (totalSleepingCount (latticeBox d N) η₀ ω : ℝ)} ≤
        b) :
    ∫ q, (totalSleepingCount (latticeBox d N) q.1 q.2 : ℝ)
        ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) ≤
      (ρ + b) * ((latticeBox d N).card : ℝ) := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let μ := arwStackMeasure (latticeNeighbors d) lam
  have hS_int : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      (totalSleepingCount (latticeBox d N) q.1 q.2 : ℝ)) (ν.prod μ) :=
    (integrable_const ((latticeBox d N).card : ℝ)).mono'
      (Measurable.of_discrete.comp (measurable_totalSleepingCount_prod _)).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast totalSleepingCount_le_card _ _ _)
  rw [integral_prod _ hS_int]
  have hpt_η : ∀ η₀ : (Fin d → ℤ) → ℕ,
      (∫ ω, (totalSleepingCount (latticeBox d N) η₀ ω : ℝ) ∂μ) ≤
        (ρ + b) * ((latticeBox d N).card : ℝ) := fun η₀ ↦ by
    let A : Set (ARWStack (Fin d → ℤ)) :=
      {ω | ρ * ((latticeBox d N).card : ℝ) ≤ (totalSleepingCount (latticeBox d N) η₀ ω : ℝ)}
    have hAm : MeasurableSet A := measurableSet_le measurable_const
      (Measurable.of_discrete.comp (measurable_totalSleepingCount (latticeBox d N) η₀))
    have hle_ω : ∀ ω, (totalSleepingCount (latticeBox d N) η₀ ω : ℝ) ≤
        ρ * ((latticeBox d N).card : ℝ) +
          A.indicator (fun _ ↦ ((latticeBox d N).card : ℝ)) ω := fun ω ↦ by
      by_cases hA : ω ∈ A
      · rw [Set.indicator_of_mem hA]
        have hle : (totalSleepingCount (latticeBox d N) η₀ ω : ℝ) ≤ ((latticeBox d N).card : ℝ) :=
          by exact_mod_cast totalSleepingCount_le_card _ _ _
        have hρc : 0 ≤ ρ * ((latticeBox d N).card : ℝ) := mul_nonneg hρ (Nat.cast_nonneg _)
        linarith
      · rw [Set.indicator_of_notMem hA, add_zero]; exact le_of_not_ge hA
    have hS_η_int : Integrable (fun ω ↦ (totalSleepingCount (latticeBox d N) η₀ ω : ℝ)) μ :=
      (integrable_const ((latticeBox d N).card : ℝ)).mono'
        (Measurable.of_discrete.comp
          (measurable_totalSleepingCount (latticeBox d N) η₀)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast totalSleepingCount_le_card _ _ _)
    calc ∫ ω, (totalSleepingCount (latticeBox d N) η₀ ω : ℝ) ∂μ
        ≤ ∫ ω, (ρ * ((latticeBox d N).card : ℝ) +
            A.indicator (fun _ ↦ ((latticeBox d N).card : ℝ)) ω) ∂μ :=
          integral_mono hS_η_int
            ((integrable_const _).add ((integrable_const _).indicator hAm)) hle_ω
      _ = ρ * ((latticeBox d N).card : ℝ) + μ.real A * ((latticeBox d N).card : ℝ) := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hAm),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_indicator_const _ hAm, smul_eq_mul]
      _ ≤ (ρ + b) * ((latticeBox d N).card : ℝ) := by
          rw [add_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_right (htailN η₀) (Nat.cast_nonneg _)) _
  calc ∫ η₀, (∫ ω, (totalSleepingCount (latticeBox d N) η₀ ω : ℝ) ∂μ) ∂ν
      ≤ ∫ _η₀, ((ρ + b) * ((latticeBox d N).card : ℝ)) ∂ν :=
        integral_mono hS_int.integral_prod_left (integrable_const _) hpt_η
    _ = (ρ + b) * ((latticeBox d N).card : ℝ) := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integral_badBoxOdom_sum_le [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    {K N : ℕ} (hNK : K + 1 ≤ N) :
    ∫ q, (∑ x ∈ latticeBox d (N - K - 1),
        ∑ y ∈ insert x (latticeNeighbors d x),
          ({q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) |
            leastActionFlatOdometer (latticeBox d N) (initConfig q.1) q.2 y ≠
              infiniteFlatOdometer d q.1 q.2 y}).indicator (fun _ ↦ (1 : ℝ)) q)
      ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) ≤
      ((latticeBox d N).card : ℝ) * (((2 * d + 1 : ℕ) : ℝ) *
        (ν.prod (arwStackMeasure (latticeNeighbors d) lam)).real
          {q | leastActionFlatOdometer (latticeBox d K) (initConfig q.1) q.2 0 ≠
            infiniteFlatOdometer d q.1 q.2 0}) := by
  have _ := hν.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
  let EbadK : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | leastActionFlatOdometer (latticeBox d K) (initConfig q.1) q.2 0 ≠
      infiniteFlatOdometer d q.1 q.2 0}
  let EbadAt (y : Fin d → ℤ) : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | leastActionFlatOdometer (latticeBox d N) (initConfig q.1) q.2 y ≠
      infiniteFlatOdometer d q.1 q.2 y}
  have hEbadK_meas : MeasurableSet EbadK :=
    ((measurable_leastActionFlatOdometer_prod (latticeBox d K) 0).prodMk
      (measurable_infiniteFlatOdometer 0))
      (MeasurableSet.of_discrete : MeasurableSet {p : ℕ∞ × ℕ∞ | p.1 ≠ p.2})
  have hEbadAt_meas (y : Fin d → ℤ) : MeasurableSet (EbadAt y) :=
    ((measurable_leastActionFlatOdometer_prod (latticeBox d N) y).prodMk
      (measurable_infiniteFlatOdometer y))
      (MeasurableSet.of_discrete : MeasurableSet {p : ℕ∞ × ℕ∞ | p.1 ≠ p.2})
  have hEbadAt_le (y : Fin d → ℤ) (hy : y ∈ latticeBox d (N - K)) :
      P.real (EbadAt y) ≤ P.real EbadK := by
    have hsub : EbadAt y ⊆ arwProdShift y ⁻¹' EbadK := fun ⟨η, ω⟩ hq hEq ↦ by
      apply hq
      have hEq' : leastActionFlatOdometer ((latticeBox d K).image (· + y)) (initConfig η) ω y =
          infiniteFlatOdometer d η ω y := by
        simpa only [EbadK, Set.mem_preimage, Set.mem_ofPred_eq, arwProdShift_apply,
          leastActionFlatOdometer_shift, infiniteFlatOdometer_shift, zero_add, not_not] using hEq
      have hbox_sub : (latticeBox d K).image (· + y) ⊆ latticeBox d N := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
        rw [mem_latticeBox_iff, siteInfNorm_le_iff] at hu hy ⊢; intro i
        have := hu i; have := hy i; have := Int.natAbs_add_le (u i) (y i)
        dsimp only [Pi.add_apply]; omega
      exact le_antisymm
        (le_iSup (fun n ↦ leastActionFlatOdometer (latticeBox d n) (initConfig η) ω y) N)
        (hEq' ▸ leastActionFlatOdometer_mono hbox_sub (restrictConfig_mono hbox_sub le_rfl) ω y)
    have hmp := measurePreserving_arwProdShift hν.1.isLatticeShiftInvariant lam y
    calc P.real (EbadAt y) ≤ P.real (arwProdShift y ⁻¹' EbadK) := measureReal_mono hsub
      _ = P.real EbadK := by
          rw [measureReal_def, hmp.measure_preimage hEbadK_meas.nullMeasurableSet, measureReal_def]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun y _ ↦
    (integrable_const (1 : ℝ)).indicator (hEbadAt_meas y)]
  have hterm (x : Fin d → ℤ) (hx : x ∈ latticeBox d (N - K - 1)) :
      ∫ q, (∑ y ∈ insert x (latticeNeighbors d x),
          (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q) ∂P ≤
        ((2 * d + 1 : ℕ) : ℝ) * P.real EbadK := by
    rw [integral_finsetSum _ fun y _ ↦ (integrable_const (1 : ℝ)).indicator (hEbadAt_meas y)]
    calc ∑ y ∈ insert x (latticeNeighbors d x), ∫ q, (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q ∂P
        = ∑ y ∈ insert x (latticeNeighbors d x), P.real (EbadAt y) :=
          Finset.sum_congr rfl fun y _ ↦ integral_indicator_one (hEbadAt_meas y)
      _ ≤ ∑ _y ∈ insert x (latticeNeighbors d x), P.real EbadK :=
          Finset.sum_le_sum fun y hy ↦ hEbadAt_le y (by
            rcases Finset.mem_insert.mp hy with rfl | hnb
            · exact latticeBox_mono (by omega) hx
            · rw [mem_latticeBox_iff] at hx ⊢
              have := siteInfNorm_le_add_one_of_mem_latticeNeighbors hnb; omega)
      _ = ((2 * d + 1 : ℕ) : ℝ) * P.real EbadK := by
          rw [Finset.sum_const, nsmul_eq_mul,
            Finset.card_insert_of_notMem (self_not_mem_latticeNeighbors x), card_latticeNeighbors]
  calc ∑ x ∈ latticeBox d (N - K - 1),
          ∫ q, (∑ y ∈ insert x (latticeNeighbors d x),
            (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q) ∂P
      ≤ ((latticeBox d (N - K - 1)).card : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * P.real EbadK) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ ((latticeBox d N).card : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * P.real EbadK) :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card (latticeBox_mono (by omega))))
          (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)

private lemma integral_terminalSleepInd_le_of_box_tail [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hfix : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2)
    {ρ b : ℝ} (hρ : 0 ≤ ρ) {K N : ℕ} (hNK : K + 1 ≤ N)
    (htailN : ∀ η₀ : (Fin d → ℤ) → ℕ,
      (arwStackMeasure (latticeNeighbors d) lam).real
        {ω | ρ * ((latticeBox d N).card : ℝ) ≤ (totalSleepingCount (latticeBox d N) η₀ ω : ℝ)} ≤
        b) :
    ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) ≤
      ρ + b + (((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) /
        ((latticeBox d N).card : ℝ)) + ((2 * d + 1 : ℕ) : ℝ) *
        (ν.prod (arwStackMeasure (latticeNeighbors d) lam)).real
          {q | leastActionFlatOdometer (latticeBox d K) (initConfig q.1) q.2 0 ≠
            infiniteFlatOdometer d q.1 q.2 0} := by
  have _ := hν.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
  have hω_ae := ae_forall_move_mem_adj_prod lam ν
  have hcard_pos : (0 : ℝ) < ((latticeBox d N).card : ℝ) :=
    Nat.cast_pos.mpr (latticeBox_nonempty d N).card_pos
  have hts_int (x : Fin d → ℤ) : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      (terminalSleepInd d q.1 q.2 x : ℝ)) P :=
    (integrable_const (1 : ℝ)).mono'
      (Measurable.of_discrete.comp (measurable_terminalSleepInd x)).aestronglyMeasurable
      (by filter_upwards [hω_ae, hfix] with q hω hfq
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast terminalSleepInd_le_one_of_fixatesLocally hω hfq x)
  have hts_eval (x : Fin d → ℤ) :
      ∫ q, (terminalSleepInd d q.1 q.2 x : ℝ) ∂P = ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P := by
    have hmp := measurePreserving_arwProdShift hν.1.isLatticeShiftInvariant lam x
    have h1 := integral_map_of_stronglyMeasurable (μ := P) hmp.measurable
      ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_terminalSleepInd 0)).stronglyMeasurable
    change ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P.map (arwProdShift x) =
        ∫ q, (terminalSleepInd d (arwProdShift x q).1 (arwProdShift x q).2 0 : ℝ) ∂P at h1
    rw [hmp.map_eq] at h1; rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun ⟨η, ω⟩ ↦ by
      dsimp only; rw [arwProdShift_apply, terminalSleepInd_shift, zero_add])
  let EbadK : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | leastActionFlatOdometer (latticeBox d K) (initConfig q.1) q.2 0 ≠
      infiniteFlatOdometer d q.1 q.2 0}
  let EbadAt (y : Fin d → ℤ) : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | leastActionFlatOdometer (latticeBox d N) (initConfig q.1) q.2 y ≠
      infiniteFlatOdometer d q.1 q.2 y}
  have hEbadAt_meas (y : Fin d → ℤ) : MeasurableSet (EbadAt y) :=
    ((measurable_leastActionFlatOdometer_prod (latticeBox d N) y).prodMk
      (measurable_infiniteFlatOdometer y))
      (MeasurableSet.of_discrete : MeasurableSet {p : ℕ∞ × ℕ∞ | p.1 ≠ p.2})
  have hstabN_ae : ∀ᵐ q ∂P, StabilizesOn (latticeBox d N) q.2 (initConfig q.1) := by
    filter_upwards [hω_ae, QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := ν))
      (ae_forall_tendsto_stepCount_latticeNeighbors d lam)] with q hω htend
    exact stabilizesOn_of_tendsto_stepCount (hasEscapePaths_latticeBox d N) q.1
      (fun x _ k ↦ hω x k) (fun x _ y hy ↦ htend x y hy)
  have hinner_cmp : ∀ᵐ q ∂P, ∑ x ∈ latticeBox d (N - K - 1), (terminalSleepInd d q.1 q.2 x : ℝ) ≤
      (totalSleepingCount (latticeBox d N) q.1 q.2 : ℝ) +
      ∑ x ∈ latticeBox d (N - K - 1),
        ∑ y ∈ insert x (latticeNeighbors d x), (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q := by
    filter_upwards [hω_ae, hfix, hstabN_ae] with q hω hfq hst
    have hsubN : latticeBox d (N - K - 1) ⊆ latticeBox d N := latticeBox_mono (by omega)
    rw [totalSleepingCount_def, Nat.cast_sum]
    refine le_trans ?_ (add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg hsubN
      fun _ _ _ ↦ Nat.cast_nonneg _) _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    by_cases hgood : ∀ y ∈ insert x (latticeNeighbors d x), q ∉ EbadAt y
    · rw [terminalSleepInd_eq_sleepField_of_box_odometer_eq hω hfq hst (hsubN hx)
        (fun y hy ↦ by
          rw [mem_latticeBox_iff] at hx ⊢
          have := siteInfNorm_le_add_one_of_mem_latticeNeighbors hy; omega)
        (not_not.mp (hgood x (Finset.mem_insert_self _ _)))
        (fun y hy ↦ not_not.mp (hgood y (Finset.mem_insert_of_mem hy)))]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) q)
    · push Not at hgood; rcases hgood with ⟨y₀, hy₀, hbad⟩
      have h1 : (1 : ℝ) ≤ ∑ y ∈ insert x (latticeNeighbors d x),
          (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q := by
        calc (1 : ℝ) = (EbadAt y₀).indicator (fun _ ↦ (1 : ℝ)) q := by
              rw [Set.indicator_of_mem hbad]
          _ ≤ ∑ y ∈ insert x (latticeNeighbors d x), (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q :=
              Finset.single_le_sum (f := fun y ↦ (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q)
                (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) q) hy₀
      have hts1 : (terminalSleepInd d q.1 q.2 x : ℝ) ≤ 1 := by
        exact_mod_cast terminalSleepInd_le_one_of_fixatesLocally hω hfq x
      have hsf0 : (0 : ℝ) ≤ (sleepField (latticeBox d N) q.1 q.2 x : ℝ) := Nat.cast_nonneg _
      linarith
  have hS_int : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      (totalSleepingCount (latticeBox d N) q.1 q.2 : ℝ)) P :=
    (integrable_const ((latticeBox d N).card : ℝ)).mono'
      (Measurable.of_discrete.comp (measurable_totalSleepingCount_prod _)).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast totalSleepingCount_le_card _ _ _)
  have hind_sum_int : Integrable (fun q ↦ ∑ x ∈ latticeBox d (N - K - 1),
      ∑ y ∈ insert x (latticeNeighbors d x), (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q) P :=
    integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun y _ ↦
      (integrable_const (1 : ℝ)).indicator (hEbadAt_meas y)
  have hsum_bad := integral_badBoxOdom_sum_le lam hν hNK
  have hS_exp := integral_totalSleepingCount_prod_le lam (ν := ν) hρ N htailN
  have hmain : ((latticeBox d (N - K - 1)).card : ℝ) *
        ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤
      (∫ q, (totalSleepingCount (latticeBox d N) q.1 q.2 : ℝ) ∂P) +
      ∫ q, (∑ x ∈ latticeBox d (N - K - 1),
        ∑ y ∈ insert x (latticeNeighbors d x), (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q) ∂P := by
    have hLHS_eq : ∫ q, (∑ x ∈ latticeBox d (N - K - 1), (terminalSleepInd d q.1 q.2 x : ℝ)) ∂P =
        ((latticeBox d (N - K - 1)).card : ℝ) * ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P := by
      rw [integral_finsetSum _ fun x _ ↦ hts_int x]; simp [hts_eval]
    rw [← hLHS_eq, ← integral_add hS_int hind_sum_int]
    exact integral_mono_ae (integrable_finsetSum _ fun x _ ↦ hts_int x)
      (hS_int.add hind_sum_int) hinner_cmp
  have hts_le1 : ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤ 1 := by
    calc ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P
        ≤ ∫ _q, (1 : ℝ) ∂P := integral_mono_ae (hts_int 0) (integrable_const 1)
          (by filter_upwards [hω_ae, hfix] with q hω hfq
              exact_mod_cast terminalSleepInd_le_one_of_fixatesLocally hω hfq 0)
      _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hcard_diff : ((latticeBox d N).card : ℝ) = ((latticeBox d (N - K - 1)).card : ℝ) +
      ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) := by
    have hsub : latticeBox d (N - K - 1) ⊆ latticeBox d N := latticeBox_mono (by omega)
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]; ring
  have hmul : ((latticeBox d N).card : ℝ) * ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤
      (ρ + b) * ((latticeBox d N).card : ℝ) +
      ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) +
      ((latticeBox d N).card : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * P.real EbadK) := by
    have hbd : ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) *
        ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤
        ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hts_le1 (Nat.cast_nonneg _)
    calc ((latticeBox d N).card : ℝ) * ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P
        = ((latticeBox d (N - K - 1)).card : ℝ) * ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P +
          ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) *
            ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P := by rw [hcard_diff, add_mul]
      _ ≤ (ρ + b) * ((latticeBox d N).card : ℝ) +
          ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) +
          ((latticeBox d N).card : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * P.real EbadK) := by linarith
  calc ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P
      ≤ ((ρ + b) * ((latticeBox d N).card : ℝ) +
          ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) +
          ((latticeBox d N).card : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * P.real EbadK)) /
        ((latticeBox d N).card : ℝ) := (le_div_iff₀' hcard_pos).mpr hmul
    _ = ρ + b + (((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) /
          ((latticeBox d N).card : ℝ)) + ((2 * d + 1 : ℕ) : ℝ) * P.real EbadK := by
        field_simp [hcard_pos.ne']

/-- **Rolla's finite-volume sleeping activity criterion (`1 ≤ d ≤ 2`)**: if `ρ ≥ 0` and there is a
vanishing sequence `b N → 0` such that eventually for all `N` and all initial configurations `η₀`,
`ℙ_λ(S(B_N) ≥ ρ |B_N|) ≤ b N`, then every ergodic initial law `ν` of density `ζ > ρ` stays active
almost surely under `ν ⊗ ℙ_λ`. -/
theorem staysActive_ae_of_sleeping_density_lt [NeZero d] (hd : d ≤ 2) (lam : ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (htail : ∀ᶠ N : ℕ in atTop, ∀ η₀ : (Fin d → ℤ) → ℕ,
      (arwStackMeasure (latticeNeighbors d) lam).real
        {ω | ρ * ((latticeBox d N).card : ℝ) ≤ (totalSleepingCount (latticeBox d N) η₀ ω : ℝ)} ≤
        b N)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hζ : ρ < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 := by
  have _ := hν.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
  by_contra hnot_act
  have hfix : ∀ᵐ q ∂P, FixatesLocally d q.1 q.2 :=
    (staysActive_ae_or_fixatesLocally_ae hν.1 lam).resolve_left hnot_act
  have hlower := integral_terminalSleepInd_ge_density_of_fixatesLocally hd lam hν hfix
  let Ebad (K : ℕ) : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | leastActionFlatOdometer (latticeBox d K) (initConfig q.1) q.2 0 ≠
      infiniteFlatOdometer d q.1 q.2 0}
  have hEbad_meas (K : ℕ) : MeasurableSet (Ebad K) :=
    ((measurable_leastActionFlatOdometer_prod (latticeBox d K) 0).prodMk
      (measurable_infiniteFlatOdometer 0))
      (MeasurableSet.of_discrete : MeasurableSet {p : ℕ∞ × ℕ∞ | p.1 ≠ p.2})
  have hEbad_anti : Antitone Ebad := fun K₁ K₂ hK q hq hEq ↦ hq <| le_antisymm
    (le_iSup (fun n ↦ leastActionFlatOdometer (latticeBox d n) (initConfig q.1) q.2 0) K₂)
    (hEq ▸ leastActionFlatOdometer_mono (latticeBox_mono hK)
      (restrictConfig_mono (latticeBox_mono hK) le_rfl) q.2 0)
  have hEbad_inter : P (⋂ K, Ebad K) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hfix] with q hfq hmem
    rcases exists_leastActionFlatOdometer_eq_of_lt_top
      ((infiniteMoveOdometer_lt_top_iff_infiniteFlatOdometer_lt_top q.1 q.2 0).mp (hfq 0))
      with ⟨K₀, hK₀⟩
    exact Set.mem_iInter.mp hmem K₀ (hK₀ K₀ le_rfl)
  have hEbad_lim : Tendsto (fun K : ℕ ↦ P.real (Ebad K)) atTop (𝓝 0) := by
    have ht_enn : Tendsto (fun K ↦ P (Ebad K)) atTop (𝓝 0) := by
      rw [← hEbad_inter]
      exact tendsto_measure_iInter_atTop (fun K ↦ (hEbad_meas K).nullMeasurableSet)
        hEbad_anti ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, ENNReal.toReal_zero, ← measureReal_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht_enn
  have hbound_K (K : ℕ) :
      ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤
        ρ + ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K) := by
    have hN_bound : ∀ᶠ N : ℕ in atTop,
        ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤
          ρ + b N + (((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) /
            ((latticeBox d N).card : ℝ)) + ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K) := by
      filter_upwards [htail, eventually_ge_atTop (K + 1)] with N htailN hNK
      exact integral_terminalSleepInd_le_of_box_tail lam hν hfix hρ hNK htailN
    have hrhs_lim : Tendsto (fun N : ℕ ↦
        ρ + b N + (((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) /
          ((latticeBox d N).card : ℝ)) + ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K))
        atTop (𝓝 (ρ + ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K))) := by
      have h1 := ((tendsto_const_nhds (x := ρ)).add hb).add (tendsto_box_boundary_ratio d K)
      simpa [add_zero] using h1.add
        (tendsto_const_nhds (x := ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K)))
    exact ge_of_tendsto hrhs_lim hN_bound
  have hlim_K : Tendsto (fun K : ℕ ↦ ρ + ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K)) atTop (𝓝 ρ) := by
    simpa [mul_zero, add_zero] using
      (tendsto_const_nhds (x := ρ)).add (hEbad_lim.const_mul ((2 * d + 1 : ℕ) : ℝ))
  have hfinal : ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤ ρ :=
    ge_of_tendsto hlim_K (Eventually.of_forall hbound_K)
  linarith

/-- Critical-density upper bound from Rolla's finite-volume sleeping criterion (`1 ≤ d ≤ 2`). -/
theorem arwCriticalDensity_le_of_sleeping_density_lt [NeZero d] (hd : d ≤ 2) (lam : ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (htail : ∀ᶠ N : ℕ in atTop, ∀ η₀ : (Fin d → ℤ) → ℕ,
      (arwStackMeasure (latticeNeighbors d) lam).real
        {ω | ρ * ((latticeBox d N).card : ℝ) ≤ (totalSleepingCount (latticeBox d N) η₀ ω : ℝ)} ≤
        b N) :
    arwCriticalDensity d lam ≤ ρ :=
  arwCriticalDensity_le_of_forall_staysActive d lam hρ fun _ _ hν hζ ↦
    staysActive_ae_of_sleeping_density_lt hd lam hρ hb htail hν hζ

/-- Critical-density upper bound from an exponential finite-volume sleeping tail (`1 ≤ d ≤ 2`). -/
theorem arwCriticalDensity_le_of_exp_tail [NeZero d] (hd : d ≤ 2) (lam : ℝ)
    {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < c) {N₀ : ℕ}
    (htail : ∀ N ≥ N₀, ∀ η₀ : (Fin d → ℤ) → ℕ,
      (arwStackMeasure (latticeNeighbors d) lam).real
        {ω | ρ * ((latticeBox d N).card : ℝ) ≤ (totalSleepingCount (latticeBox d N) η₀ ω : ℝ)} ≤
        Real.exp (-c * (N : ℝ))) :
    arwCriticalDensity d lam ≤ ρ := by
  have hb : Tendsto (fun N : ℕ ↦ Real.exp (-c * (N : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc))).congr
      fun N ↦ by simp [neg_mul]
  exact arwCriticalDensity_le_of_sleeping_density_lt hd lam hρ hb
    ((eventually_ge_atTop N₀).mono htail)

/-- **Universal supercriticality above density `1` (`1 ≤ d ≤ 2`)**: for every `lam : ℝ`, every
ergodic initial law of density `ζ > 1` stays active almost surely. -/
theorem staysActive_ae_of_gt_one [NeZero d] (hd : d ≤ 2) (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hζ : 1 < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 := by
  let ρ : ℝ := (1 + ζ) / 2
  have hρ_gt1 : 1 < ρ := by dsimp only [ρ]; linarith
  refine staysActive_ae_of_sleeping_density_lt hd lam (by linarith) (b := fun _ ↦ 0)
    tendsto_const_nhds (Eventually.of_forall fun N η₀ ↦ ?_) hν (by linarith)
  have hempty : {ω : ARWStack (Fin d → ℤ) |
      ρ * ((latticeBox d N).card : ℝ) ≤ (totalSleepingCount (latticeBox d N) η₀ ω : ℝ)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hcast : (totalSleepingCount (latticeBox d N) η₀ ω : ℝ) ≤ ((latticeBox d N).card : ℝ) := by
      exact_mod_cast totalSleepingCount_le_card (latticeBox d N) η₀ ω
    have hcard_pos : (0 : ℝ) < ((latticeBox d N).card : ℝ) :=
      Nat.cast_pos.mpr (latticeBox_nonempty d N).card_pos
    exact hcast.trans_lt (lt_mul_of_one_lt_left hcard_pos hρ_gt1)
  rw [hempty, measureReal_empty]

/-- **Universal critical-density upper bound (`1 ≤ d ≤ 2`)**: `arwCriticalDensity d lam ≤ 1` for
all `lam : ℝ`. -/
theorem arwCriticalDensity_le_one [NeZero d] (hd : d ≤ 2) (lam : ℝ) :
    arwCriticalDensity d lam ≤ 1 :=
  arwCriticalDensity_le_of_forall_staysActive d lam zero_le_one fun _ _ hν hζ ↦
    staysActive_ae_of_gt_one hd lam hν hζ

/-- Unconditional supercriticality above `arwCriticalDensity d lam` for `1 ≤ d ≤ 2`: every ergodic
initial law of density `ζ > arwCriticalDensity d lam` stays active almost surely. -/
theorem staysActive_ae_of_arwCriticalDensity_lt_dim [NeZero d] (hd : d ≤ 2) (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hζ : arwCriticalDensity d lam < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 :=
  staysActive_ae_of_arwCriticalDensity_lt d lam
    ⟨1, zero_le_one, fun _ _ hν' hζ' ↦ staysActive_ae_of_gt_one hd lam hν' hζ'⟩ hν hζ

end ActivityCriterion

/-! ### 4. Non-vacuity positive and negative witnesses in dimension `2` -/

section Witness

/-- Non-vacuity witness for `ActivityCriterion` on `ℤ^2` at `lam = 1`: `arwCriticalDensity 2 1`
lies in `[0, 1]`, the constant density-`2` law stays active almost surely, and the constant
density-`0` law fixates locally almost surely. -/
theorem exists_nontrivial_arw_activityCriterion_witness :
    0 ≤ arwCriticalDensity 2 1 ∧ arwCriticalDensity 2 1 ≤ 1 ∧
      (∀ᵐ q ∂(Measure.dirac (fun _ : Fin 2 → ℤ ↦ (2 : ℕ))).prod
          (arwStackMeasure (latticeNeighbors 2) 1), StaysActive 2 q.1 q.2) ∧
      (∀ᵐ q ∂(Measure.dirac (fun _ : Fin 2 → ℤ ↦ (0 : ℕ))).prod
          (arwStackMeasure (latticeNeighbors 2) 1), FixatesLocally 2 q.1 q.2) := by
  have h2 : IsErgodicInitialLawOfDensity 2 (Measure.dirac (fun _ : Fin 2 → ℤ ↦ (2 : ℕ))) 2 := by
    simpa using isErgodicInitialLawOfDensity_dirac_const 2 2
  have h0 : IsErgodicInitialLawOfDensity 2 (Measure.dirac (fun _ : Fin 2 → ℤ ↦ (0 : ℕ))) 0 := by
    simpa using isErgodicInitialLawOfDensity_dirac_const 2 0
  exact ⟨arwCriticalDensity_nonneg 2 1, arwCriticalDensity_le_one (by decide) 1,
    staysActive_ae_of_gt_one (by decide) 1 h2 (by norm_num),
    fixatesLocally_ae_of_density_zero h0 1⟩

end Witness

end ProbabilityTheory
