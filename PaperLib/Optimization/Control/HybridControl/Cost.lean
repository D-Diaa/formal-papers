/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.HybridControl.Trajectory

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Hybrid Optimal Control Exit Times and Discounted Cost Functionals

Guarded `WithTop ℝ` target-exit times and discounted running-plus-switching cost functionals for
deterministic continuous-time hybrid optimal control, built on `PaperLib.Dynamics.hybridTrajFrom`
and `PaperLib.Dynamics.activeMode` from `PaperLib.Optimization.Control.HybridControl.Trajectory`.

## Main declarations

* `PaperLib.Dynamics.exitTime`, `PaperLib.Dynamics.exitTime_def`,
  `PaperLib.Dynamics.exitTime_eq_top_iff`, `PaperLib.Dynamics.exitTime_nonneg`,
  `PaperLib.Dynamics.exitTime_le_of_mem`, `PaperLib.Dynamics.exitTime_eq_zero_of_mem`,
  `PaperLib.Dynamics.not_mem_exit_of_lt`, `PaperLib.Dynamics.mem_target_of_exitTime_eq_coe`,
  `PaperLib.Dynamics.exitTime_congr_on`, `PaperLib.Dynamics.exitTime_cons_zero`,
  `PaperLib.Dynamics.exitTime_split`, `PaperLib.Dynamics.exitTime_splice`: guarded `WithTop ℝ`
  exit times with right-continuous attainment on closed targets and splitting/splicing identities.
* `PaperLib.Dynamics.runningCostIntegral`, `PaperLib.Dynamics.switchingCostSum`,
  `PaperLib.Dynamics.hybridCost`, `PaperLib.Dynamics.runningCostIntegral_def`,
  `PaperLib.Dynamics.runningCostIntegral_top`, `PaperLib.Dynamics.runningCostIntegral_coe`,
  `PaperLib.Dynamics.switchingCostSum_def`, `PaperLib.Dynamics.switchingCostSum_nil`,
  `PaperLib.Dynamics.switchingCostSum_cons`, `PaperLib.Dynamics.hybridCost_def`,
  `PaperLib.Dynamics.hybridCost_eq`: discounted running-cost integrals, switching-cost sums, and
  total hybrid objective functionals.
* `PaperLib.Dynamics.integrableOn_exp_neg_mul_Ioi`, `PaperLib.Dynamics.integral_exp_neg_Ioi`,
  `PaperLib.Dynamics.runningCostIntegral_nonneg`, `PaperLib.Dynamics.runningCostIntegral_le`,
  `PaperLib.Dynamics.switchingCostSum_nonneg`, `PaperLib.Dynamics.hybridCost_nonneg`,
  `PaperLib.Dynamics.hybridCost_nil_le`, `PaperLib.Dynamics.hybridCost_cons_zero`,
  `PaperLib.Dynamics.hybridCost_split`, `PaperLib.Dynamics.hybridCost_splice`: integrability,
  nonnegativity, upper bounds (`M_ℓ / λ`), jump equations, and splitting/splicing identities.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Dynamics

/-! ### Guarded `WithTop ℝ` exit times -/

section ExitTime

variable {E Q : Type*}

/-- First time `t ≥ 0` at which `y t ∈ target` and `activeMode q₀ σ t = qTerm`, valued in
`WithTop ℝ` (`⊤` when the exit condition is never reached). -/
noncomputable def exitTime (target : Set E) (qTerm q₀ : Q) (y : ℝ → E)
    (σ : List (ℝ × Q)) : WithTop ℝ :=
  let _ := Classical.propDecidable
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ y t ∈ target ∧ activeMode q₀ σ t = qTerm}
  if _ : S.Nonempty then ((sInf S : ℝ) : WithTop ℝ) else (⊤ : WithTop ℝ)

/-- Definitional unfolding of `PaperLib.Dynamics.exitTime`. -/
theorem exitTime_def (target : Set E) (qTerm q₀ : Q) (y : ℝ → E) (σ : List (ℝ × Q)) :
    exitTime target qTerm q₀ y σ =
      let _ := Classical.propDecidable
      let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ y t ∈ target ∧ activeMode q₀ σ t = qTerm}
      if _ : S.Nonempty then ((sInf S : ℝ) : WithTop ℝ) else (⊤ : WithTop ℝ) := by
  rw [exitTime]

@[grind =]
theorem exitTime_eq_top_iff {target : Set E} {qTerm q₀ : Q} {y : ℝ → E} {σ : List (ℝ × Q)} :
    exitTime target qTerm q₀ y σ = ⊤ ↔
      ¬ ∃ t : ℝ, 0 ≤ t ∧ y t ∈ target ∧ activeMode q₀ σ t = qTerm := by
  classical
  rw [exitTime_def]
  dsimp only
  split_ifs with h
  · exact ⟨fun h' ↦ absurd h' WithTop.coe_ne_top, fun hn ↦ False.elim (hn h)⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- `PaperLib.Dynamics.exitTime` is always nonnegative in `WithTop ℝ`. -/
theorem exitTime_nonneg (target : Set E) (qTerm q₀ : Q) (y : ℝ → E) (σ : List (ℝ × Q)) :
    (0 : WithTop ℝ) ≤ exitTime target qTerm q₀ y σ := by
  classical
  rw [exitTime_def]
  dsimp only
  split_ifs with h
  · exact WithTop.coe_le_coe.mpr (le_csInf h fun _ ht ↦ ht.1)
  · exact le_top

/-- If `0 ≤ t`, `y t ∈ target`, and `activeMode q₀ σ t = qTerm`, then `exitTime ≤ t`. -/
theorem exitTime_le_of_mem {target : Set E} {qTerm q₀ : Q} {y : ℝ → E} {σ : List (ℝ × Q)}
    {t : ℝ} (ht₀ : 0 ≤ t) (hyt : y t ∈ target) (hqt : activeMode q₀ σ t = qTerm) :
    exitTime target qTerm q₀ y σ ≤ (t : WithTop ℝ) := by
  classical
  rw [exitTime_def]
  dsimp only
  have hne : ({s : ℝ | 0 ≤ s ∧ y s ∈ target ∧ activeMode q₀ σ s = qTerm}).Nonempty :=
    ⟨t, ht₀, hyt, hqt⟩
  split_ifs
  rw [WithTop.coe_le_coe]
  exact csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨ht₀, hyt, hqt⟩

/-- If `y 0 ∈ target` and `activeMode q₀ σ 0 = qTerm`, then `exitTime = 0`. -/
theorem exitTime_eq_zero_of_mem {target : Set E} {qTerm q₀ : Q} {y : ℝ → E} {σ : List (ℝ × Q)}
    (hy0 : y 0 ∈ target) (hq0 : activeMode q₀ σ 0 = qTerm) :
    exitTime target qTerm q₀ y σ = 0 :=
  le_antisymm (exitTime_le_of_mem le_rfl hy0 hq0) (exitTime_nonneg target qTerm q₀ y σ)

/-- Before `exitTime`, the exit condition never holds. -/
theorem not_mem_exit_of_lt {target : Set E} {qTerm q₀ : Q} {y : ℝ → E} {σ : List (ℝ × Q)}
    {s : ℝ} (hs₀ : 0 ≤ s) (hlt : (s : WithTop ℝ) < exitTime target qTerm q₀ y σ) :
    ¬ (y s ∈ target ∧ activeMode q₀ σ s = qTerm) := fun ⟨hyt, hqt⟩ ↦
  not_le_of_gt hlt (exitTime_le_of_mem hs₀ hyt hqt)

/-- `PaperLib.Dynamics.exitTime` depends only on the values of `y` on `[0, ∞)`. -/
theorem exitTime_congr_on {target : Set E} {qTerm q₀ : Q} {y₁ y₂ : ℝ → E} {σ : List (ℝ × Q)}
    (heq : EqOn y₁ y₂ (Ici 0)) :
    exitTime target qTerm q₀ y₁ σ = exitTime target qTerm q₀ y₂ σ := by
  classical
  have hset : {t : ℝ | 0 ≤ t ∧ y₁ t ∈ target ∧ activeMode q₀ σ t = qTerm} =
      {t : ℝ | 0 ≤ t ∧ y₂ t ∈ target ∧ activeMode q₀ σ t = qTerm} := by
    ext t
    exact and_congr_right fun ht ↦ by rw [heq ht]
  rw [exitTime_def, exitTime_def]
  dsimp only
  simp_rw [hset]

/-- Immediate switch at `t = 0`: `exitTime` along `(0, q') :: σ'` equals `exitTime` along `σ'`
from `q'`. -/
theorem exitTime_cons_zero (target : Set E) (qTerm q₀ q' : Q) (y : ℝ → E)
    (σ' : List (ℝ × Q)) :
    exitTime target qTerm q₀ y ((0, q') :: σ') = exitTime target qTerm q' y σ' := by
  classical
  have hset : {t : ℝ | 0 ≤ t ∧ y t ∈ target ∧ activeMode q₀ ((0, q') :: σ') t = qTerm} =
      {t : ℝ | 0 ≤ t ∧ y t ∈ target ∧ activeMode q' σ' t = qTerm} := by
    ext t
    refine and_congr_right fun ht ↦ ?_
    simp [activeMode_cons, ht]
  rw [exitTime_def, exitTime_def]
  dsimp only
  simp_rw [hset]

private lemma exitTime_shift_image {target : Set E} {qTerm q₁ q₂ : Q} {y₁ y₂ : ℝ → E}
    {σ₁ σ₂ : List (ℝ × Q)} {t : ℝ} (_ht : 0 ≤ t)
    (hset : {s : ℝ | 0 ≤ s ∧ y₁ s ∈ target ∧ activeMode q₁ σ₁ s = qTerm} =
      (fun u ↦ t + u) '' {u : ℝ | 0 ≤ u ∧ y₂ u ∈ target ∧ activeMode q₂ σ₂ u = qTerm}) :
    exitTime target qTerm q₁ y₁ σ₁ = (t : WithTop ℝ) + exitTime target qTerm q₂ y₂ σ₂ := by
  classical
  let S₁ : Set ℝ := {s : ℝ | 0 ≤ s ∧ y₁ s ∈ target ∧ activeMode q₁ σ₁ s = qTerm}
  let S₂ : Set ℝ := {u : ℝ | 0 ≤ u ∧ y₂ u ∈ target ∧ activeMode q₂ σ₂ u = qTerm}
  change (let _ := Classical.propDecidable; if _ : S₁.Nonempty then ((sInf S₁ : ℝ) : WithTop ℝ)
    else ⊤) = (t : WithTop ℝ) + (let _ := Classical.propDecidable
    if _ : S₂.Nonempty then ((sInf S₂ : ℝ) : WithTop ℝ) else ⊤)
  dsimp only
  by_cases h₁ : S₁.Nonempty <;> by_cases h₂ : S₂.Nonempty
  · simp only [h₁, h₂, ↓reduceDIte, ← WithTop.coe_add, WithTop.coe_eq_coe]
    have hbdd₁ : BddBelow S₁ := ⟨0, fun _ hs ↦ hs.1⟩
    have hbdd₂ : BddBelow S₂ := ⟨0, fun _ hu ↦ hu.1⟩
    refine le_antisymm ?_ ?_
    · rw [← sub_le_iff_le_add']
      refine le_csInf h₂ fun u hu ↦ sub_le_iff_le_add'.mpr ?_
      have hmem : t + u ∈ S₁ := by change t + u ∈ {s : ℝ | _}; rw [hset]; exact ⟨u, hu, rfl⟩
      exact csInf_le hbdd₁ hmem
    · refine le_csInf h₁ fun s hs ↦ ?_
      have hmem : s ∈ (fun u ↦ t + u) '' S₂ := by
        rw [← hset]; exact hs
      rcases hmem with ⟨u, hu, rfl⟩
      exact add_le_add_right (csInf_le hbdd₂ hu) t
  · exact False.elim (h₂ (by
      rcases h₁ with ⟨s, hs⟩
      have hmem : s ∈ (fun u ↦ t + u) '' S₂ := by
        rw [← hset]; exact hs
      rcases hmem with ⟨u, hu, _⟩
      exact ⟨u, hu⟩))
  · exact False.elim (h₁ (by
      rcases h₂ with ⟨u, hu⟩
      exact ⟨t + u, by change t + u ∈ {s : ℝ | _}; rw [hset]; exact ⟨u, hu, rfl⟩⟩))
  · simp [h₁, h₂]

/-- **Exit-time splitting identity**: if `0 ≤ t ≤ exitTime target qTerm q₀ y σ` and `σ` is
permitted from `0, q₀`, then `exitTime` decomposes as `t + exitTime` on the shifted suffix. -/
theorem exitTime_split {P : Q → Set Q} {target : Set E} {qTerm q₀ : Q} {y : ℝ → E}
    {σ : List (ℝ × Q)} (hσ : IsPermittedSchedule P 0 q₀ σ) {t : ℝ} (ht : 0 ≤ t)
    (hle : (t : WithTop ℝ) ≤ exitTime target qTerm q₀ y σ) :
    exitTime target qTerm q₀ y σ =
      (t : WithTop ℝ) +
        exitTime target qTerm (activeMode q₀ σ t) (fun u ↦ y (t + u)) (suffixSchedule t σ) := by
  refine exitTime_shift_image ht ?_
  ext s
  constructor
  · intro hs
    have hts : t ≤ s := by
      by_contra hlt
      have hs_lt : (s : WithTop ℝ) < (t : WithTop ℝ) := WithTop.coe_lt_coe.mpr (lt_of_not_ge hlt)
      exact not_mem_exit_of_lt hs.1 (hs_lt.trans_le hle) hs.2
    refine ⟨s - t, ⟨sub_nonneg.mpr hts, ?_, ?_⟩, add_sub_cancel t s⟩
    · simpa [add_sub_cancel] using hs.2.1
    · rw [activeMode_suffixSchedule hσ t (sub_nonneg.mpr hts), add_sub_cancel]
      exact hs.2.2
  · rintro ⟨u, hu, rfl⟩
    refine ⟨ht.trans (le_add_of_nonneg_right hu.1), hu.2.1, ?_⟩
    rw [← activeMode_suffixSchedule hσ t hu.1]
    exact hu.2.2

/-- **Exit-time splicing identity**: splicing `(y₁, σ₁)` on `[0, t)` (with no prior exit) and
`(y₂, σ₂)` on `[t, ∞)` gives `exitTime = t + exitTime₂`. -/
theorem exitTime_splice {P : Q → Set Q} {target : Set E} {qTerm q₀ : Q} {y y₁ y₂ : ℝ → E}
    {σ₁ σ₂ : List (ℝ × Q)} (_hσ₁ : IsPermittedSchedule P 0 q₀ σ₁)
    (hσ₂ : IsPermittedSchedule P 0 (finalMode q₀ σ₁) σ₂)
    {t : ℝ} (ht : 0 ≤ t) (h₁_le : ∀ p ∈ σ₁, p.1 ≤ t)
    (hy₁ : EqOn y y₁ (Ico 0 t)) (hy₂ : ∀ u, 0 ≤ u → y (t + u) = y₂ u)
    (hno : ∀ s ∈ Ico 0 t, ¬ (y₁ s ∈ target ∧ activeMode q₀ σ₁ s = qTerm)) :
    exitTime target qTerm q₀ y (σ₁ ++ σ₂.map fun p ↦ (t + p.1, p.2)) =
      (t : WithTop ℝ) + exitTime target qTerm (finalMode q₀ σ₁) y₂ σ₂ := by
  refine exitTime_shift_image ht ?_
  have h₂_nonneg : ∀ p ∈ σ₂, 0 ≤ p.1 := fun p hp ↦ hσ₂.le_of_mem hp
  ext s
  constructor
  · intro hs
    have hts : t ≤ s := by
      by_contra hlt
      have hst : s < t := lt_of_not_ge hlt
      have hs_mem : s ∈ Ico 0 t := ⟨hs.1, hst⟩
      apply hno s hs_mem
      refine ⟨hy₁ hs_mem ▸ hs.2.1, ?_⟩
      rw [← activeMode_splice_lt h₂_nonneg hst]
      exact hs.2.2
    refine ⟨s - t, ⟨sub_nonneg.mpr hts, ?_, ?_⟩, add_sub_cancel t s⟩
    · rw [← hy₂ (s - t) (sub_nonneg.mpr hts), add_sub_cancel]
      exact hs.2.1
    · rw [← activeMode_splice_ge h₁_le (sub_nonneg.mpr hts), add_sub_cancel]
      exact hs.2.2
  · rintro ⟨u, hu, rfl⟩
    refine ⟨ht.trans (le_add_of_nonneg_right hu.1), ?_, ?_⟩
    · rw [hy₂ u hu.1]; exact hu.2.1
    · rw [activeMode_splice_ge h₁_le hu.1]; exact hu.2.2

/-- **Right-continuous exit attainment**: if `target` is closed, `y` is continuous on `[0, ∞)`, and
`exitTime = (T : WithTop ℝ)`, then `0 ≤ T`, `y T ∈ target`, and `activeMode q₀ σ T = qTerm`. -/
theorem mem_target_of_exitTime_eq_coe [TopologicalSpace E] {target : Set E} {qTerm q₀ : Q}
    {y : ℝ → E} {σ : List (ℝ × Q)} {T : ℝ} (hclosed : IsClosed target)
    (hy : ContinuousOn y (Ici 0))
    (hτ : exitTime target qTerm q₀ y σ = (T : WithTop ℝ)) :
    0 ≤ T ∧ y T ∈ target ∧ activeMode q₀ σ T = qTerm := by
  classical
  have hT₀ : 0 ≤ T := by
    have hnn := exitTime_nonneg target qTerm q₀ y σ
    rw [hτ] at hnn
    exact WithTop.coe_le_coe.mp hnn
  rw [exitTime_def] at hτ
  dsimp only at hτ
  split_ifs at hτ with hS
  · set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ y t ∈ target ∧ activeMode q₀ σ t = qTerm}
    have hTs : sInf S = T := WithTop.coe_injective hτ
    have hbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    obtain ⟨δ, hδ, hconst⟩ := activeMode_local_right_const q₀ σ T
    have hqT : activeMode q₀ σ T = qTerm := by
      have hlt_inf : sInf S < T + δ := by rw [hTs]; exact lt_add_of_pos_right T hδ
      obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := (csInf_lt_iff hbdd hS).mp hlt_inf
      have ht₁_le : T ≤ t₁ := hTs ▸ csInf_le hbdd ht₁_mem
      rw [← hconst t₁ ⟨ht₁_le, ht₁_lt⟩]
      exact ht₁_mem.2.2
    have hex : ∀ n : ℕ, ∃ t_n : ℝ, t_n ∈ S ∧ t_n < T + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos one_pos hden
      exact (csInf_lt_iff hbdd hS).mp (hTs ▸ lt_add_of_pos_right T hpos)
    choose t_seq ht_mem ht_lt using hex
    have ht_ge : ∀ n : ℕ, T ≤ t_seq n := fun n ↦ hTs ▸ csInf_le hbdd (ht_mem n)
    have ht_lim : Tendsto t_seq atTop (𝓝 T) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by
          simpa using (tendsto_const_nhds (x := T)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)))
        ht_ge (fun n ↦ (ht_lt n).le)
    have ht_within : Tendsto t_seq atTop (𝓝[Ici 0] T) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t_seq ht_lim
        (Eventually.of_forall fun n ↦ hT₀.trans (ht_ge n))
    have hyT : y T ∈ target :=
      hclosed.mem_of_tendsto ((hy T hT₀).tendsto.comp ht_within)
        (Eventually.of_forall fun n ↦ (ht_mem n).2.1)
    exact ⟨hT₀, hyT, hqT⟩
  · exact absurd hτ WithTop.top_ne_coe

end ExitTime

/-! ### Discounted running-plus-switching cost functionals -/

section CostDefs

variable {E Q : Type*}

/-- Discounted running-cost integral up to guarded exit time `τ : WithTop ℝ`:
if `τ = ⊤`, integrates over `Ioi 0`; if `τ = (T : ℝ)`, integrates over `0..T`. -/
noncomputable def runningCostIntegral (y : ℝ → E) (ℓ : E → ℝ) (lam : ℝ) : WithTop ℝ → ℝ
  | ⊤ => ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * ℓ (y s)
  | (T : ℝ) => ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) * ℓ (y s)

/-- Definitional unfolding of `PaperLib.Dynamics.runningCostIntegral`. -/
theorem runningCostIntegral_def (y : ℝ → E) (ℓ : E → ℝ) (lam : ℝ) (τ : WithTop ℝ) :
    runningCostIntegral y ℓ lam τ = match τ with
      | ⊤ => ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * ℓ (y s)
      | (T : ℝ) => ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) * ℓ (y s) := by
  cases τ <;> rfl

@[simp, grind =]
theorem runningCostIntegral_top (y : ℝ → E) (ℓ : E → ℝ) (lam : ℝ) :
    runningCostIntegral y ℓ lam ⊤ = ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * ℓ (y s) := by
  rw [runningCostIntegral_def]

@[simp, grind =]
theorem runningCostIntegral_coe (y : ℝ → E) (ℓ : E → ℝ) (lam T : ℝ) :
    runningCostIntegral y ℓ lam (T : WithTop ℝ) =
      ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) * ℓ (y s) := by
  rw [runningCostIntegral_def]

/-- Discounted switching-cost sum over all switches occurring at times `≤ τ`. -/
noncomputable def switchingCostSum (y : ℝ → E) (C : E → Q → Q → ℝ) (lam : ℝ) (τ : WithTop ℝ) :
    Q → List (ℝ × Q) → ℝ
  | _, [] => 0
  | q, (s, q') :: σ' =>
      let _ := Classical.propDecidable
      (if (s : WithTop ℝ) ≤ τ then Real.exp (-lam * s) * C (y s) q q' else 0) +
        switchingCostSum y C lam τ q' σ'

/-- Definitional unfolding of `PaperLib.Dynamics.switchingCostSum`. -/
theorem switchingCostSum_def (y : ℝ → E) (C : E → Q → Q → ℝ) (lam : ℝ) (τ : WithTop ℝ)
    (q₀ : Q) (σ : List (ℝ × Q)) :
    switchingCostSum y C lam τ q₀ σ = match σ with
      | [] => 0
      | (s, q') :: σ' =>
          let _ := Classical.propDecidable
          (if (s : WithTop ℝ) ≤ τ then Real.exp (-lam * s) * C (y s) q₀ q' else 0) +
            switchingCostSum y C lam τ q' σ' := by
  cases σ <;> rfl

@[simp, grind =]
theorem switchingCostSum_nil (y : ℝ → E) (C : E → Q → Q → ℝ) (lam : ℝ) (τ : WithTop ℝ)
    (q₀ : Q) : switchingCostSum y C lam τ q₀ [] = 0 := by
  rw [switchingCostSum_def]

@[simp, grind =]
theorem switchingCostSum_cons (y : ℝ → E) (C : E → Q → Q → ℝ) (lam : ℝ) (τ : WithTop ℝ)
    (q₀ : Q) (s : ℝ) (q' : Q) (σ' : List (ℝ × Q)) :
    switchingCostSum y C lam τ q₀ ((s, q') :: σ') =
      let _ := Classical.propDecidable
      (if (s : WithTop ℝ) ≤ τ then Real.exp (-lam * s) * C (y s) q₀ q' else 0) +
        switchingCostSum y C lam τ q' σ' := by
  rw [switchingCostSum_def]

/-- Nonnegativity of `PaperLib.Dynamics.runningCostIntegral` when `0 ≤ ℓ` and `0 ≤ τ`. -/
theorem runningCostIntegral_nonneg {y : ℝ → E} {ℓ : E → ℝ} {lam : ℝ} {τ : WithTop ℝ}
    (hτ : (0 : WithTop ℝ) ≤ τ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) :
    0 ≤ runningCostIntegral y ℓ lam τ := by
  cases τ with
  | top =>
      rw [runningCostIntegral_top]
      exact setIntegral_nonneg measurableSet_Ioi fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (hℓ_nonneg _)
  | coe T =>
      have hT : 0 ≤ T := WithTop.coe_le_coe.mp hτ
      rw [runningCostIntegral_coe]
      exact intervalIntegral.integral_nonneg hT fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (hℓ_nonneg _)

/-- Nonnegativity of `PaperLib.Dynamics.switchingCostSum` when `0 ≤ C`. -/
theorem switchingCostSum_nonneg (y : ℝ → E) {C : E → Q → Q → ℝ}
    (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂) (lam : ℝ) (τ : WithTop ℝ) (q₀ : Q)
    (σ : List (ℝ × Q)) : 0 ≤ switchingCostSum y C lam τ q₀ σ := by
  induction σ generalizing q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [switchingCostSum_cons]
      refine add_nonneg ?_ (ih q')
      split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (hC_nonneg _ _ _)
      · exact le_rfl

private lemma runningCostIntegral_congr_on {y₁ y₂ : ℝ → E} {ℓ : E → ℝ} {lam : ℝ} {τ : WithTop ℝ}
    (hτ : (0 : WithTop ℝ) ≤ τ) (heq : EqOn y₁ y₂ (Ici 0)) :
    runningCostIntegral y₁ ℓ lam τ = runningCostIntegral y₂ ℓ lam τ := by
  cases τ with
  | top =>
      simp only [runningCostIntegral_top]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [heq hs.le]
  | coe T =>
      have hT : 0 ≤ T := WithTop.coe_le_coe.mp hτ
      simp only [runningCostIntegral_coe, intervalIntegral.integral_of_le hT]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [heq hs.1.le]

private lemma switchingCostSum_congr_on {y₁ y₂ : ℝ → E} {C : E → Q → Q → ℝ} {lam : ℝ}
    {τ : WithTop ℝ} {P : Q → Set Q} {t₀ : ℝ} {q₀ : Q} {σ : List (ℝ × Q)}
    (ht₀ : 0 ≤ t₀) (hσ : IsPermittedSchedule P t₀ q₀ σ) (heq : EqOn y₁ y₂ (Ici 0)) :
    switchingCostSum y₁ C lam τ q₀ σ = switchingCostSum y₂ C lam τ q₀ σ := by
  induction σ generalizing t₀ q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at hσ
      simp only [switchingCostSum_cons]
      have hs0 : s ∈ Ici 0 := ht₀.trans hσ.1
      rw [heq hs0, ih hs0 hσ.2.2]

end CostDefs

section HybridCost

variable {E A Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Total discounted hybrid objective functional combining running cost up to `exitTime` and
switching costs along `σ`. -/
noncomputable def hybridCost (target : Set E) (qTerm : Q) (f : E → A → Q → E)
    (α : ℝ → A) (q₀ : Q) (x₀ : E) (σ : List (ℝ × Q)) (ℓ : E → ℝ)
    (C : E → Q → Q → ℝ) (lam : ℝ) : ℝ :=
  let y := hybridTrajFrom f α q₀ x₀ 0 σ
  let τ := exitTime target qTerm q₀ y σ
  runningCostIntegral y ℓ lam τ + switchingCostSum y C lam τ q₀ σ

/-- Definitional unfolding of `PaperLib.Dynamics.hybridCost`. -/
theorem hybridCost_def (target : Set E) (qTerm : Q) (f : E → A → Q → E) (α : ℝ → A)
    (q₀ : Q) (x₀ : E) (σ : List (ℝ × Q)) (ℓ : E → ℝ) (C : E → Q → Q → ℝ) (lam : ℝ) :
    hybridCost target qTerm f α q₀ x₀ σ ℓ C lam =
      let y := hybridTrajFrom f α q₀ x₀ 0 σ
      let τ := exitTime target qTerm q₀ y σ
      runningCostIntegral y ℓ lam τ + switchingCostSum y C lam τ q₀ σ := by
  rw [hybridCost]

@[simp, grind =]
theorem hybridCost_eq (target : Set E) (qTerm : Q) (f : E → A → Q → E) (α : ℝ → A)
    (q₀ : Q) (x₀ : E) (σ : List (ℝ × Q)) (ℓ : E → ℝ) (C : E → Q → Q → ℝ) (lam : ℝ) :
    hybridCost target qTerm f α q₀ x₀ σ ℓ C lam =
      runningCostIntegral (hybridTrajFrom f α q₀ x₀ 0 σ) ℓ lam
        (exitTime target qTerm q₀ (hybridTrajFrom f α q₀ x₀ 0 σ) σ) +
      switchingCostSum (hybridTrajFrom f α q₀ x₀ 0 σ) C lam
        (exitTime target qTerm q₀ (hybridTrajFrom f α q₀ x₀ 0 σ) σ) q₀ σ := by
  rw [hybridCost_def]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Integrability on `Ioi 0` of `s ↦ exp (-lam * s) * ℓ (y s)` for `0 < lam` and bounded
measurable nonnegative running cost `ℓ`. -/
theorem integrableOn_exp_neg_mul_Ioi {y : ℝ → E} {ℓ : E → ℝ} {lam M_ℓ : ℝ} (hlam : 0 < lam)
    (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ)
    (hy : ContinuousOn y (Ici 0)) :
    IntegrableOn (fun s ↦ Real.exp (-lam * s) * ℓ (y s)) (Ioi 0) := by
  have hy_meas : AEStronglyMeasurable y (volume.restrict (Ioi 0)) :=
    (hy.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hℓ_asm : AEStronglyMeasurable (fun s ↦ ℓ (y s)) (volume.restrict (Ioi 0)) :=
    (hℓ_meas.comp_aemeasurable hy_meas.aemeasurable).aestronglyMeasurable
  have hexp_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-lam * s)) (volume.restrict (Ioi 0)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
  have hprod_asm : AEStronglyMeasurable (fun s ↦ Real.exp (-lam * s) * ℓ (y s))
      (volume.restrict (Ioi 0)) := hexp_meas.mul hℓ_asm
  have hdom : IntegrableOn (fun s ↦ M_ℓ * Real.exp (-lam * s)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hlam).const_mul M_ℓ
  refine hdom.mono' hprod_asm (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hℓ_nonneg _)]
  calc Real.exp (-lam * s) * ℓ (y s)
      ≤ Real.exp (-lam * s) * M_ℓ := mul_le_mul_of_nonneg_left (hℓ_bound _) (Real.exp_pos _).le
    _ = M_ℓ * Real.exp (-lam * s) := mul_comm _ _

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Interval integrability on `0..T` (`0 ≤ T`) of `s ↦ exp (-lam * s) * ℓ (y s)`. -/
theorem intervalIntegrable_exp_neg_mul {y : ℝ → E} {ℓ : E → ℝ} {lam M_ℓ T : ℝ} (hlam : 0 < lam)
    (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ)
    (hy : ContinuousOn y (Ici 0)) (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * ℓ (y s)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (integrableOn_exp_neg_mul_Ioi hlam hℓ_meas hℓ_nonneg hℓ_bound hy).mono_set
    Ioc_subset_Ioi_self

/-- Exact improper integral `∫ s in Ioi 0, exp (-lam * s) = lam⁻¹` for `0 < lam`. -/
theorem integral_exp_neg_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) = lam⁻¹ := by
  let F : ℝ → ℝ := fun s ↦ -Real.exp (-lam * s) / lam
  have hderiv : ∀ s : ℝ, HasDerivAt F (Real.exp (-lam * s)) s := fun s ↦ by
    have hd : HasDerivAt (fun x ↦ -lam * x) (-lam) s := by
      simpa using (hasDerivAt_id s).const_mul (-lam)
    have he := hd.exp.neg.div_const lam
    convert he using 1
    field_simp [hlam.ne']
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hmul : Tendsto (fun s : ℝ ↦ -lam * s) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hlam)
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-lam * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa [F] using hexp.neg.div_const lam
  have hint := exp_neg_integrableOn_Ioi 0 hlam
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ hderiv s) hint hlim]
  simp [F, sub_eq_add_neg, neg_div]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Upper bound `runningCostIntegral y ℓ lam τ ≤ M_ℓ / lam` when `0 < lam`, `0 ≤ ℓ ≤ M_ℓ`,
and `0 ≤ τ`. -/
theorem runningCostIntegral_le {y : ℝ → E} {ℓ : E → ℝ} {lam M_ℓ : ℝ} {τ : WithTop ℝ}
    (hlam : 0 < lam) (hτ : (0 : WithTop ℝ) ≤ τ) (hℓ_meas : Measurable ℓ)
    (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ)
    (hy : ContinuousOn y (Ici 0)) :
    runningCostIntegral y ℓ lam τ ≤ M_ℓ / lam := by
  have hint_full := integrableOn_exp_neg_mul_Ioi hlam hℓ_meas hℓ_nonneg hℓ_bound hy
  have hint_exp := exp_neg_integrableOn_Ioi 0 hlam
  have hle_Ioi : ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * ℓ (y s) ≤ M_ℓ / lam := by
    calc ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * ℓ (y s)
        ≤ ∫ s in Ioi (0 : ℝ), M_ℓ * Real.exp (-lam * s) := by
          refine setIntegral_mono_on hint_full (hint_exp.const_mul M_ℓ) measurableSet_Ioi
            fun s _ ↦ ?_
          rw [mul_comm M_ℓ]
          exact mul_le_mul_of_nonneg_left (hℓ_bound _) (Real.exp_pos _).le
      _ = M_ℓ * ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) := integral_const_mul M_ℓ _
      _ = M_ℓ / lam := by rw [integral_exp_neg_Ioi hlam, div_eq_mul_inv]
  cases τ with
  | top => simpa [runningCostIntegral_top] using hle_Ioi
  | coe T =>
      have hT : 0 ≤ T := WithTop.coe_le_coe.mp hτ
      rw [runningCostIntegral_coe, intervalIntegral.integral_of_le hT]
      refine le_trans ?_ hle_Ioi
      exact setIntegral_mono_set hint_full
        (Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (hℓ_nonneg _))
        (Eventually.of_forall fun s hs ↦ hs.1)

/-- Nonnegativity of `PaperLib.Dynamics.hybridCost` under `0 ≤ ℓ` and `0 ≤ C`. -/
theorem hybridCost_nonneg (target : Set E) (qTerm : Q) (f : E → A → Q → E) (α : ℝ → A)
    (q₀ : Q) (x₀ : E) (σ : List (ℝ × Q)) {ℓ : E → ℝ} {C : E → Q → Q → ℝ}
    (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) (hC_nonneg : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂) (lam : ℝ) :
    0 ≤ hybridCost target qTerm f α q₀ x₀ σ ℓ C lam := by
  rw [hybridCost_eq]
  exact add_nonneg (runningCostIntegral_nonneg (exitTime_nonneg _ _ _ _ _) hℓ_nonneg)
    (switchingCostSum_nonneg _ hC_nonneg _ _ _ _)

/-- Discounted running-cost upper bound `hybridCost ... [] ... ≤ M_ℓ / lam` for `0 < lam`. -/
theorem hybridCost_nil_le (target : Set E) (qTerm : Q) {f : E → A → Q → E} {M_f L_f : ℝ}
    (hL₀ : 0 ≤ L_f) (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q₀ : Q) (x₀ : E) {ℓ : E → ℝ} (C : E → Q → Q → ℝ)
    {lam M_ℓ : ℝ} (hlam : 0 < lam) (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ) :
    hybridCost target qTerm f α q₀ x₀ [] ℓ C lam ≤ M_ℓ / lam := by
  rw [hybridCost_eq, switchingCostSum_nil, add_zero]
  have hy := continuousOn_hybridTrajFrom hL₀ hf_cont hf_bound hf_lip hα
    (P := fun _ ↦ Set.univ) (q₀ := q₀) (t₀ := 0) (σ := []) (by simp) x₀
  exact runningCostIntegral_le hlam (exitTime_nonneg _ _ _ _ _) hℓ_meas hℓ_nonneg hℓ_bound hy

/-- **Immediate-jump cost identity**: prepending a zero-time switch `(0, q')` adds `C x₀ q₀ q'`. -/
theorem hybridCost_cons_zero {P : Q → Set Q} (target : Set E) (qTerm : Q) {f : E → A → Q → E}
    (α : ℝ → A) (q₀ q' : Q) (x₀ : E) {σ' : List (ℝ × Q)}
    (hσ' : IsPermittedSchedule P 0 q' σ') (ℓ : E → ℝ) (C : E → Q → Q → ℝ) (lam : ℝ) :
    hybridCost target qTerm f α q₀ x₀ ((0, q') :: σ') ℓ C lam =
      C x₀ q₀ q' + hybridCost target qTerm f α q' x₀ σ' ℓ C lam := by
  classical
  have hy_eq : EqOn (hybridTrajFrom f α q₀ x₀ 0 ((0, q') :: σ'))
      (hybridTrajFrom f α q' x₀ 0 σ') (Ici 0) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [hybridTrajFrom_cons]
      dsimp only
      simp only [le_rfl, ↓reduceIte, flowSegment_self, hybridTrajFrom_self hσ']
    · rw [hybridTrajFrom_cons]
      dsimp only
      simp only [not_le.mpr hu_pos, ↓reduceIte, flowSegment_self]
  have hτ : exitTime target qTerm q₀ (hybridTrajFrom f α q₀ x₀ 0 ((0, q') :: σ'))
      ((0, q') :: σ') = exitTime target qTerm q' (hybridTrajFrom f α q' x₀ 0 σ') σ' := by
    rw [exitTime_cons_zero]
    exact exitTime_congr_on hy_eq
  rw [hybridCost_eq, hybridCost_eq, hτ, runningCostIntegral_congr_on (exitTime_nonneg _ _ _ _ _)
    hy_eq, switchingCostSum_cons]
  have h0τ : ((0 : ℝ) : WithTop ℝ) ≤ exitTime target qTerm q'
      (hybridTrajFrom f α q' x₀ 0 σ') σ' := exitTime_nonneg _ _ _ _ _
  have hx0 : hybridTrajFrom f α q₀ x₀ 0 ((0, q') :: σ') 0 = x₀ := by
    rw [hybridTrajFrom_cons]; dsimp only; simp
  dsimp only
  simp only [h0τ, ↓reduceIte, mul_zero, Real.exp_zero, one_mul, hx0,
    switchingCostSum_congr_on le_rfl hσ' hy_eq]
  ring

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma runningCostIntegral_split {y : ℝ → E} {ℓ : E → ℝ} {lam M_ℓ t : ℝ} {τ τ' : WithTop ℝ}
    (hlam : 0 < lam) (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ) (hy : ContinuousOn y (Ici 0)) (ht : 0 ≤ t)
    (hτ_eq : τ = (t : WithTop ℝ) + τ') (hτ' : (0 : WithTop ℝ) ≤ τ') :
    runningCostIntegral y ℓ lam τ =
      (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y s)) +
        Real.exp (-lam * t) * runningCostIntegral (fun u ↦ y (t + u)) ℓ lam τ' := by
  have hint_full := integrableOn_exp_neg_mul_Ioi hlam hℓ_meas hℓ_nonneg hℓ_bound hy
  cases τ' with
  | top =>
      simp only [WithTop.add_top] at hτ_eq
      subst hτ_eq
      simp only [runningCostIntegral_top]
      have hunion : Ioc (0 : ℝ) t ∪ Ioi t = Ioi 0 := Ioc_union_Ioi_eq_Ioi ht
      have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioi t) := Ioc_disjoint_Ioi_same
      have h1 : IntegrableOn (fun s ↦ Real.exp (-lam * s) * ℓ (y s)) (Ioc 0 t) :=
        hint_full.mono_set Ioc_subset_Ioi_self
      have h2 : IntegrableOn (fun s ↦ Real.exp (-lam * s) * ℓ (y s)) (Ioi t) :=
        hint_full.mono_set (Ioi_subset_Ioi ht)
      conv_lhs => rw [← hunion]
      rw [setIntegral_union hdisj measurableSet_Ioi h1 h2, ← intervalIntegral.integral_of_le ht]
      congr 1
      have himg : (fun u ↦ t + u) '' Ioi (0 : ℝ) = Ioi t := by
        ext s
        simp only [Set.mem_image, Set.mem_Ioi]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ by linarith, fun hs ↦ ⟨s - t, sub_pos.mpr hs, add_sub_cancel t s⟩⟩
      have hpres := (measurePreserving_add_left volume t).setIntegral_image_emb
        (measurableEmbedding_addLeft t) (fun s ↦ Real.exp (-lam * s) * ℓ (y s)) (Ioi 0)
      rw [himg] at hpres
      rw [hpres]
      have hfactor : (fun u : ℝ ↦ Real.exp (-lam * (t + u)) * ℓ (y (t + u))) =
          fun u ↦ Real.exp (-lam * t) * (Real.exp (-lam * u) * ℓ (y (t + u))) := by
        ext u; rw [mul_add, Real.exp_add, mul_assoc]
      rw [hfactor, integral_const_mul]
  | coe T' =>
      have hT' : 0 ≤ T' := WithTop.coe_le_coe.mp hτ'
      rw [← WithTop.coe_add] at hτ_eq
      subst hτ_eq
      simp only [runningCostIntegral_coe]
      have hi1 : IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * ℓ (y s)) volume 0 t :=
        intervalIntegrable_exp_neg_mul hlam hℓ_meas hℓ_nonneg hℓ_bound hy ht
      have hi2 : IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * ℓ (y s)) volume t (t + T') :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_add_of_nonneg_right hT')).mpr
          (hint_full.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht)))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      congr 1
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun s ↦ Real.exp (-lam * s) * ℓ (y s)) t (a := 0) (b := T')
      rw [add_zero] at hcomp
      rw [← hcomp]
      have hfactor : (fun u : ℝ ↦ Real.exp (-lam * (t + u)) * ℓ (y (t + u))) =
          fun u ↦ Real.exp (-lam * t) * (Real.exp (-lam * u) * ℓ (y (t + u))) := by
        ext u; rw [mul_add, Real.exp_add, mul_assoc]
      rw [hfactor, intervalIntegral.integral_const_mul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma switchingCostSum_split {P : Q → Set Q} {y : ℝ → E} {C : E → Q → Q → ℝ}
    {lam t : ℝ} {τ τ' : WithTop ℝ} {t₀ : ℝ} {q₀ : Q} {σ : List (ℝ × Q)}
    (hσ : IsPermittedSchedule P t₀ q₀ σ) (_ht₀ : t₀ ≤ t) (_ht : 0 ≤ t)
    (hτ_eq : τ = (t : WithTop ℝ) + τ') (hτ' : (0 : WithTop ℝ) ≤ τ') :
    switchingCostSum y C lam τ q₀ σ =
      switchingCostSum y C lam (t : WithTop ℝ) q₀ (prefixSchedule t σ) +
        Real.exp (-lam * t) *
          switchingCostSum (fun u ↦ y (t + u)) C lam τ' (activeMode q₀ σ t)
            (suffixSchedule t σ) := by
  induction σ generalizing t₀ q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at hσ
      rw [prefixSchedule_cons, suffixSchedule_cons, activeMode_cons]
      dsimp only
      by_cases hst : s ≤ t
      · simp only [hst, ↓reduceIte, switchingCostSum_cons]
        have hsτ : (s : WithTop ℝ) ≤ τ := by
          have hs_t : (s : WithTop ℝ) ≤ (t : WithTop ℝ) := WithTop.coe_le_coe.mpr hst
          have ht_τ : (t : WithTop ℝ) ≤ τ := by rw [hτ_eq]; exact le_add_of_nonneg_right hτ'
          exact hs_t.trans ht_τ
        simp only [hsτ, WithTop.coe_le_coe.mpr hst, ↓reduceIte, ih hσ.2.2 hst]
        ring
      · have hts : t < s := lt_of_not_ge hst
        simp only [hst, ↓reduceIte, switchingCostSum_nil, zero_add, switchingCostSum_cons]
        rw [suffixSchedule_eq_map_sub_of_lt hσ.2.2 hts]
        have h_tail : ∀ (q₁ : Q) (t₁ : ℝ) (σ₁ : List (ℝ × Q)),
            IsPermittedSchedule P t₁ q₁ σ₁ → t < t₁ →
            switchingCostSum y C lam τ q₁ σ₁ =
              Real.exp (-lam * t) *
                switchingCostSum (fun u ↦ y (t + u)) C lam τ' q₁
                  (σ₁.map fun p ↦ (p.1 - t, p.2)) := by
          intro q₁ t₁ σ₁ hσ₁ ht₁
          induction σ₁ generalizing q₁ t₁ with
          | nil => simp
          | cons r σ₁' ih₁ =>
              classical
              rcases r with ⟨u, q''⟩
              rw [isPermittedSchedule_cons] at hσ₁
              simp only [List.map_cons, switchingCostSum_cons]
              have h_le : (u : WithTop ℝ) ≤ τ ↔ ((u - t : ℝ) : WithTop ℝ) ≤ τ' := by
                rw [hτ_eq]
                cases τ' with
                | top => simp
                | coe T' =>
                    rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
                    exact sub_le_iff_le_add'.symm
              rw [ih₁ q'' u hσ₁.2.2 (ht₁.trans_le hσ₁.1)]
              by_cases huτ : (u : WithTop ℝ) ≤ τ
              · have huτ' : ((u - t : ℝ) : WithTop ℝ) ≤ τ' := h_le.mp huτ
                simp only [huτ, huτ', ↓reduceIte, add_sub_cancel]
                have hexp : Real.exp (-lam * u) =
                    Real.exp (-lam * t) * Real.exp (-lam * (u - t)) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [hexp]; ring
              · have huτ' : ¬ ((u - t : ℝ) : WithTop ℝ) ≤ τ' := fun h ↦ huτ (h_le.mpr h)
                simp only [huτ, huτ', ↓reduceIte]; ring
        have h_head : (s : WithTop ℝ) ≤ τ ↔ ((s - t : ℝ) : WithTop ℝ) ≤ τ' := by
          rw [hτ_eq]
          cases τ' with
          | top => simp
          | coe T' =>
              rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
              exact sub_le_iff_le_add'.symm
        rw [h_tail q' s σ' hσ.2.2 hts]
        by_cases hsτ : (s : WithTop ℝ) ≤ τ
        · have hsτ' : ((s - t : ℝ) : WithTop ℝ) ≤ τ' := h_head.mp hsτ
          simp only [hsτ, hsτ', ↓reduceIte, add_sub_cancel]
          have hexp : Real.exp (-lam * s) =
              Real.exp (-lam * t) * Real.exp (-lam * (s - t)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
        · have hsτ' : ¬ ((s - t : ℝ) : WithTop ℝ) ≤ τ' := fun h ↦ hsτ (h_head.mpr h)
          simp only [hsτ, hsτ', ↓reduceIte]; ring

/-- **Dynamic-programming cost splitting identity**: if `0 ≤ t ≤ exitTime` along `(α, σ)`,
then `hybridCost` splits into running-plus-switching cost on `[0, t]` plus
`exp (-lam * t)` times `hybridCost` on the time-shifted suffix from `(activeMode q₀ σ t, y t)`. -/
theorem hybridCost_split {P : Q → Set Q} (target : Set E) (qTerm : Q) {f : E → A → Q → E}
    {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) {q₀ : Q} {x₀ : E} {σ : List (ℝ × Q)}
    (hσ : IsPermittedSchedule P 0 q₀ σ) {ℓ : E → ℝ} (C : E → Q → Q → ℝ) {lam M_ℓ t : ℝ}
    (hlam : 0 < lam) (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ) (ht : 0 ≤ t)
    (hle : (t : WithTop ℝ) ≤ exitTime target qTerm q₀ (hybridTrajFrom f α q₀ x₀ 0 σ) σ) :
    let y := hybridTrajFrom f α q₀ x₀ 0 σ
    hybridCost target qTerm f α q₀ x₀ σ ℓ C lam =
      (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y s)) +
        switchingCostSum y C lam (t : WithTop ℝ) q₀ (prefixSchedule t σ) +
        Real.exp (-lam * t) *
          hybridCost target qTerm f (fun r ↦ α (t + r)) (activeMode q₀ σ t) (y t)
            (suffixSchedule t σ) ℓ C lam := by
  intro y
  have hy_cont := continuousOn_hybridTrajFrom hL₀ hf_cont hf_bound hf_lip hα hσ x₀
  have hy_split : EqOn (fun u ↦ y (t + u))
      (hybridTrajFrom f (fun r ↦ α (t + r)) (activeMode q₀ σ t) (y t) 0
        (suffixSchedule t σ)) (Ici 0) :=
    fun u hu ↦ hybridTrajFrom_split hL₀ hf_cont hf_bound hf_lip hα hσ ht hu
  have hτ_split := exitTime_split hσ ht hle (target := target) (qTerm := qTerm)
  have hτ_tail : exitTime target qTerm (activeMode q₀ σ t) (fun u ↦ y (t + u))
      (suffixSchedule t σ) =
      exitTime target qTerm (activeMode q₀ σ t)
        (hybridTrajFrom f (fun r ↦ α (t + r)) (activeMode q₀ σ t) (y t) 0
          (suffixSchedule t σ)) (suffixSchedule t σ) :=
    exitTime_congr_on hy_split
  rw [hτ_tail] at hτ_split
  set τ' := exitTime target qTerm (activeMode q₀ σ t)
    (hybridTrajFrom f (fun r ↦ α (t + r)) (activeMode q₀ σ t) (y t) 0
      (suffixSchedule t σ)) (suffixSchedule t σ)
  have hτ'_nn : (0 : WithTop ℝ) ≤ τ' := exitTime_nonneg _ _ _ _ _
  have hrun := runningCostIntegral_split hlam hℓ_meas hℓ_nonneg hℓ_bound hy_cont ht hτ_split hτ'_nn
  have hsw := switchingCostSum_split (y := y) (C := C) (lam := lam) hσ ht ht hτ_split hτ'_nn
  rw [hybridCost_eq, hybridCost_eq, hrun, hsw,
    runningCostIntegral_congr_on hτ'_nn hy_split,
    switchingCostSum_congr_on le_rfl hσ.suffixSchedule hy_split]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma switchingCostSum_splice {P : Q → Set Q} {y y₁ y₂ : ℝ → E} {C : E → Q → Q → ℝ}
    {lam t : ℝ} {τ τ₂ : WithTop ℝ} {t₀ : ℝ} {q₀ : Q} {σ₁ σ₂ : List (ℝ × Q)}
    (ht₀ : 0 ≤ t₀) (hσ₁ : IsPermittedSchedule P t₀ q₀ σ₁)
    (h₁_le : ∀ p ∈ σ₁, p.1 ≤ t) (_ht : 0 ≤ t)
    (hy₁ : EqOn y y₁ (Ico 0 t)) (hyt : y t = y₁ t)
    (hy₂ : ∀ u, 0 ≤ u → y (t + u) = y₂ u)
    (hσ₂ : IsPermittedSchedule P 0 (finalMode q₀ σ₁) σ₂)
    (hτ_eq : τ = (t : WithTop ℝ) + τ₂) (hτ₂ : (0 : WithTop ℝ) ≤ τ₂) :
    switchingCostSum y C lam τ q₀ (σ₁ ++ σ₂.map fun p ↦ (t + p.1, p.2)) =
      switchingCostSum y₁ C lam (t : WithTop ℝ) q₀ σ₁ +
        Real.exp (-lam * t) * switchingCostSum y₂ C lam τ₂ (finalMode q₀ σ₁) σ₂ := by
  have h_tail : ∀ (q₁ : Q) (r₀ : ℝ) (σ : List (ℝ × Q)),
      IsPermittedSchedule P r₀ q₁ σ → 0 ≤ r₀ →
      switchingCostSum y C lam τ q₁ (σ.map fun p ↦ (t + p.1, p.2)) =
        Real.exp (-lam * t) * switchingCostSum y₂ C lam τ₂ q₁ σ := by
    intro q₁ r₀ σ hσ hr₀
    induction σ generalizing q₁ r₀ with
    | nil => simp
    | cons p σ' ih =>
        classical
        rcases p with ⟨u, q'⟩
        rw [isPermittedSchedule_cons] at hσ
        simp only [List.map_cons, switchingCostSum_cons]
        have hu0 : 0 ≤ u := hr₀.trans hσ.1
        have h_le : ((t + u : ℝ) : WithTop ℝ) ≤ τ ↔ (u : WithTop ℝ) ≤ τ₂ := by
          rw [hτ_eq]
          cases τ₂ with
          | top => simp
          | coe T₂ =>
              rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
              exact add_le_add_iff_left t
        rw [ih q' u hσ.2.2 hu0, hy₂ u hu0]
        by_cases huτ₂ : (u : WithTop ℝ) ≤ τ₂
        · simp only [h_le.mpr huτ₂, huτ₂, ↓reduceIte]
          have hexp : Real.exp (-lam * (t + u)) =
              Real.exp (-lam * t) * Real.exp (-lam * u) := by
            rw [mul_add, Real.exp_add]
          rw [hexp]; ring
        · have huτ : ¬ ((t + u : ℝ) : WithTop ℝ) ≤ τ := fun h ↦ huτ₂ (h_le.mp h)
          simp only [huτ, huτ₂, ↓reduceIte]; ring
  induction σ₁ generalizing t₀ q₀ with
  | nil =>
      simp only [List.nil_append, finalMode_nil, switchingCostSum_nil, zero_add]
      rw [finalMode_nil] at hσ₂
      exact h_tail q₀ 0 σ₂ hσ₂ le_rfl
  | cons p σ₁' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at hσ₁
      simp only [List.cons_append, switchingCostSum_cons, finalMode_cons]
      have hs_le : s ≤ t := h₁_le (s, q') List.mem_cons_self
      have hs0 : 0 ≤ s := ht₀.trans hσ₁.1
      have hys : y s = y₁ s := by
        rcases eq_or_lt_of_le hs_le with rfl | hlt
        · exact hyt
        · exact hy₁ ⟨hs0, hlt⟩
      have hsτ : (s : WithTop ℝ) ≤ τ := by
        have hs_t : (s : WithTop ℝ) ≤ (t : WithTop ℝ) := WithTop.coe_le_coe.mpr hs_le
        have ht_τ : (t : WithTop ℝ) ≤ τ := by rw [hτ_eq]; exact le_add_of_nonneg_right hτ₂
        exact hs_t.trans ht_τ
      rw [finalMode_cons] at hσ₂
      simp only [hsτ, WithTop.coe_le_coe.mpr hs_le, ↓reduceIte, hys,
        ih hs0 hσ₁.2.2 (fun r hr ↦ h₁_le r (List.mem_cons_of_mem _ hr)) hσ₂]
      ring

/-- **Dynamic-programming cost splicing identity**: splicing `(α₁, σ₁)` up to `t` (with no
exit on `[0, t)`) and `(α₂, σ₂)` from `(finalMode q₀ σ₁, y₁ t)` gives `hybridCost = prefix +
exp (-lam * t) * suffix`. -/
theorem hybridCost_splice {P : Q → Set Q} (target : Set E) (qTerm : Q) {f : E → A → Q → E}
    {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂) {q₀ : Q} {x₀ : E}
    {σ₁ σ₂ : List (ℝ × Q)} (hσ₁ : IsPermittedSchedule P 0 q₀ σ₁)
    (hσ₂ : IsPermittedSchedule P 0 (finalMode q₀ σ₁) σ₂)
    {ℓ : E → ℝ} (C : E → Q → Q → ℝ) {lam M_ℓ t : ℝ}
    (hlam : 0 < lam) (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ) (ht : 0 ≤ t) (h₁_le : ∀ p ∈ σ₁, p.1 ≤ t)
    (hno : ∀ s ∈ Ico 0 t, ¬ (hybridTrajFrom f α₁ q₀ x₀ 0 σ₁ s ∈ target ∧
      activeMode q₀ σ₁ s = qTerm)) :
    let α : ℝ → A := fun r ↦ if r < t then α₁ r else α₂ (r - t)
    let σ := σ₁ ++ σ₂.map fun p ↦ (t + p.1, p.2)
    let y₁ := hybridTrajFrom f α₁ q₀ x₀ 0 σ₁
    hybridCost target qTerm f α q₀ x₀ σ ℓ C lam =
      (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y₁ s)) +
        switchingCostSum y₁ C lam (t : WithTop ℝ) q₀ σ₁ +
        Real.exp (-lam * t) *
          hybridCost target qTerm f α₂ (finalMode q₀ σ₁) (y₁ t) σ₂ ℓ C lam := by
  intro α σ y₁
  have hα : Measurable α :=
    Measurable.ite measurableSet_Iio hα₁ (hα₂.comp (measurable_id.sub measurable_const))
  have hσ : IsPermittedSchedule P 0 q₀ σ :=
    hσ₁.append ht h₁_le (by simpa using hσ₂.map_add)
  have hy_cont := continuousOn_hybridTrajFrom hL₀ hf_cont hf_bound hf_lip hα hσ x₀
  have hy₁_eq : EqOn (hybridTrajFrom f α q₀ x₀ 0 σ) y₁ (Ico 0 t) :=
    fun s hs ↦ hybridTrajFrom_splice_le hL₀ hf_cont hf_bound hf_lip hα₁ hα₂ hσ₁ hσ₂ h₁_le
      (Ico_subset_Icc_self hs)
  have hyt : hybridTrajFrom f α q₀ x₀ 0 σ t = y₁ t :=
    hybridTrajFrom_splice_le hL₀ hf_cont hf_bound hf_lip hα₁ hα₂ hσ₁ hσ₂ h₁_le
      ⟨ht, le_rfl⟩
  have hy₂_eq : ∀ u, 0 ≤ u → hybridTrajFrom f α q₀ x₀ 0 σ (t + u) =
      hybridTrajFrom f α₂ (finalMode q₀ σ₁) (y₁ t) 0 σ₂ u :=
    fun u hu ↦ hybridTrajFrom_splice_ge hL₀ hf_cont hf_bound hf_lip hα₁ hα₂ hσ₁ hσ₂ h₁_le ht hu
  have hτ_eq := exitTime_splice hσ₁ hσ₂ ht h₁_le hy₁_eq hy₂_eq hno (target := target)
    (qTerm := qTerm)
  set τ₂ := exitTime target qTerm (finalMode q₀ σ₁)
    (hybridTrajFrom f α₂ (finalMode q₀ σ₁) (y₁ t) 0 σ₂) σ₂
  have hτ₂_nn : (0 : WithTop ℝ) ≤ τ₂ := exitTime_nonneg _ _ _ _ _
  have hrun := runningCostIntegral_split hlam hℓ_meas hℓ_nonneg hℓ_bound hy_cont ht hτ_eq hτ₂_nn
  have hint_eq : ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (hybridTrajFrom f α q₀ x₀ 0 σ s) =
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y₁ s) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hs_ne hs
    rw [uIoc_of_le ht] at hs
    have hslt : s < t := lt_of_le_of_ne hs.2 hs_ne
    rw [hy₁_eq ⟨hs.1.le, hslt⟩]
  have hrun_tail : runningCostIntegral
      (fun u ↦ hybridTrajFrom f α q₀ x₀ 0 σ (t + u)) ℓ lam τ₂ =
      runningCostIntegral (hybridTrajFrom f α₂ (finalMode q₀ σ₁) (y₁ t) 0 σ₂) ℓ lam τ₂ :=
    runningCostIntegral_congr_on hτ₂_nn (fun u hu ↦ hy₂_eq u hu)
  have hsw := switchingCostSum_splice (C := C) (lam := lam)
    le_rfl hσ₁ h₁_le ht hy₁_eq hyt hy₂_eq hσ₂ hτ_eq hτ₂_nn
  rw [hybridCost_eq, hybridCost_eq, hrun, hint_eq, hrun_tail, hsw]
  ring

end HybridCost

end PaperLib.Dynamics
