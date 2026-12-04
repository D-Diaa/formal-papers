/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Combinatorial.PeriodicScheduling.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Worker Conservation, Integral Identities, and Optimality Criteria for PAP

Continuous-time conservation laws, Lebesgue interval integral identities, and optimality
characterizations for periodic task families
(`PaperLib.Optimization.PeriodicScheduling.PeriodicTaskFamily`):

1. **Worker conservation (`PeriodicTaskFamily.workerCount_conservation`)**: for every periodic
   assignment `σ : Equiv.Perm ι`, the sum `fam.activeTaskCount t + fam.activeTransitionCount σ t`
   is constant in `t` and equals `fam.workerCount σ`, satisfying
   `fam.workerCount σ * fam.period = fam.totalTaskDuration + fam.assignmentCost σ` and
   `fam.systemLoad ≤ fam.workerCount σ`.
2. **Integral identities (`PeriodicTaskFamily.intervalIntegral_activeTaskCount`,
   `PeriodicTaskFamily.intervalIntegral_activeTransitionCount`)**: the Lebesgue integrals of
   `fam.activeTaskCount` and `fam.activeTransitionCount σ` over `[0, fam.period]` equal
   `fam.totalTaskDuration` and `fam.assignmentCost σ`.
3. **Conditional PAP optimality (`PeriodicTaskFamily.pap_optimality_tfae_of_exists`)**: whenever an
   `L`-worker assignment exists, optimality for PAP is equivalent to `c(I) + c(σ) = L * T`, to
   `I(t) + M_σ(t) = L` for all `t ∈ [0, T)`, and to `M_σ(t') = 0` for some `t' ∈ [0, T)`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

In `PaperLib.Optimization.PeriodicScheduling`:

- `PeriodicTaskFamily.workerCount_conservation`
- `PeriodicTaskFamily.workerCount_mul_period`
- `PeriodicTaskFamily.activeTaskCount_add_activeTransitionCount`
- `PeriodicTaskFamily.systemLoad_le_workerCount`
- `PeriodicTaskFamily.intervalIntegral_activeTaskCount`
- `PeriodicTaskFamily.intervalIntegral_activeTransitionCount`
- `PeriodicTaskFamily.isOptimalPAP_of_workerCount_eq_systemLoad`
- `PeriodicTaskFamily.pap_optimality_tfae_of_exists`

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

/-! ### 1. Worker Conservation Along Cycles -/

section Conservation

private lemma memOpen_iff_exists_mem_Ioo {T : ℝ} (τ : PeriodicTask T) {u v : ℝ}
    (hu : modPeriod T u = τ.startTime) (hv : v = u + τ.duration) (t : ℝ) :
    (τ.memOpen t ↔ ∃ q : ℤ, t + q * T ∈ Set.Ioo u v) ∧
      ∀ q₁ q₂ : ℤ, t + q₁ * T ∈ Set.Ioo u v → t + q₂ * T ∈ Set.Ioo u v → q₁ = q₂ := by
  have hT : 0 < T := τ.period_pos
  have hdur_lt : τ.duration < T := τ.duration_lt
  have hsub : modPeriod T (t - u) = modPeriod T (t - τ.startTime) := by
    rw [← hu, modPeriod_sub_modPeriod_right hT]
  refine ⟨?_, ?_⟩
  · constructor
    · intro ht
      rw [τ.memOpen_iff, ← hsub] at ht
      refine ⟨-⌊(t - u) / T⌋, ?_⟩
      have hfl : t + ((-⌊(t - u) / T⌋ : ℤ) : ℝ) * T - u = modPeriod T (t - u) := by
        rw [modPeriod_def]; push_cast; ring
      rw [hv]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨q, hq1, hq2⟩
      rw [hv] at hq2
      have h0 : 0 < t + (q : ℝ) * T - u := by linarith
      have hlt : t + (q : ℝ) * T - u < τ.duration := by linarith
      have heq : modPeriod T (t - τ.startTime) = t + (q : ℝ) * T - u := by
        rw [← hsub, ← modPeriod_add_int_mul hT (t - u) q]
        have hadd : t - u + (q : ℝ) * T = t + (q : ℝ) * T - u := by ring
        rw [hadd]
        exact modPeriod_eq_self h0.le (lt_trans hlt hdur_lt)
      rw [τ.memOpen_iff, heq]
      exact ⟨h0, hlt⟩
  · intro q₁ q₂ h1 h2
    rw [Set.mem_Ioo, hv] at h1 h2
    by_contra hne
    rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
    · have hle : (q₁ : ℝ) + 1 ≤ q₂ := by exact_mod_cast Int.add_one_le_of_lt hlt
      have hmul : ((q₁ : ℝ) + 1) * T ≤ (q₂ : ℝ) * T := mul_le_mul_of_nonneg_right hle hT.le
      rw [add_mul, one_mul] at hmul
      linarith
    · exact hne heq
    · have hle : (q₂ : ℝ) + 1 ≤ q₁ := by exact_mod_cast Int.add_one_le_of_lt hgt
      have hmul : ((q₂ : ℝ) + 1) * T ≤ (q₁ : ℝ) * T := mul_le_mul_of_nonneg_right hle hT.le
      rw [add_mul, one_mul] at hmul
      linarith

private lemma memClosedTransition_iff_exists_mem_Icc {T : ℝ} (τ₁ τ₂ : PeriodicTask T) {v u' : ℝ}
    (hv : modPeriod T v = τ₁.endTime) (hu' : u' = v + τ₁.transitionTime τ₂) (t : ℝ) :
    (τ₁.memClosedTransition τ₂ t ↔ ∃ q : ℤ, t + q * T ∈ Set.Icc v u') ∧
      ∀ q₁ q₂ : ℤ, t + q₁ * T ∈ Set.Icc v u' → t + q₂ * T ∈ Set.Icc v u' → q₁ = q₂ := by
  have hT : 0 < T := τ₁.period_pos
  have htr_lt : τ₁.transitionTime τ₂ < T := τ₁.transitionTime_lt τ₂
  have hsub : modPeriod T (t - v) = modPeriod T (t - τ₁.endTime) := by
    rw [← hv, modPeriod_sub_modPeriod_right hT]
  refine ⟨?_, ?_⟩
  · constructor
    · intro ht
      rw [τ₁.memClosedTransition_iff, ← hsub] at ht
      refine ⟨-⌊(t - v) / T⌋, ?_⟩
      have hfl : t + ((-⌊(t - v) / T⌋ : ℤ) : ℝ) * T - v = modPeriod T (t - v) := by
        rw [modPeriod_def]; push_cast; ring
      have hnonneg := modPeriod_nonneg hT (t - v)
      rw [hu']
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨q, hq1, hq2⟩
      rw [hu'] at hq2
      have h0 : 0 ≤ t + (q : ℝ) * T - v := by linarith
      have hle : t + (q : ℝ) * T - v ≤ τ₁.transitionTime τ₂ := by linarith
      have heq : modPeriod T (t - τ₁.endTime) = t + (q : ℝ) * T - v := by
        rw [← hsub, ← modPeriod_add_int_mul hT (t - v) q]
        have hadd : t - v + (q : ℝ) * T = t + (q : ℝ) * T - v := by ring
        rw [hadd]
        exact modPeriod_eq_self h0 (lt_of_le_of_lt hle htr_lt)
      rw [τ₁.memClosedTransition_iff, heq]
      exact hle
  · intro q₁ q₂ h1 h2
    rw [Set.mem_Icc, hu'] at h1 h2
    by_contra hne
    rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
    · have hle : (q₁ : ℝ) + 1 ≤ q₂ := by exact_mod_cast Int.add_one_le_of_lt hlt
      have hmul : ((q₁ : ℝ) + 1) * T ≤ (q₂ : ℝ) * T := mul_le_mul_of_nonneg_right hle hT.le
      rw [add_mul, one_mul] at hmul
      linarith
    · exact hne heq
    · have hle : (q₂ : ℝ) + 1 ≤ q₁ := by exact_mod_cast Int.add_one_le_of_lt hgt
      have hmul : ((q₂ : ℝ) + 1) * T ≤ (q₁ : ℝ) * T := mul_le_mul_of_nonneg_right hle hT.le
      rw [add_mul, one_mul] at hmul
      linarith

private lemma modPeriod_add_duration {T : ℝ} (τ : PeriodicTask T) {u : ℝ}
    (hu : modPeriod T u = τ.startTime) :
    modPeriod T (u + τ.duration) = τ.endTime := by
  have hT : 0 < T := τ.period_pos
  rw [← modPeriod_add_modPeriod_left hT, hu, PeriodicTask.duration_def,
    modPeriod_add_modPeriod_right hT]
  have heq : τ.startTime + (τ.endTime - τ.startTime) = τ.endTime := by ring
  rw [heq]
  exact modPeriod_eq_self τ.endTime_nonneg τ.endTime_lt

private lemma modPeriod_add_transitionTime {T : ℝ} (τ₁ τ₂ : PeriodicTask T) {v : ℝ}
    (hv : modPeriod T v = τ₁.endTime) :
    modPeriod T (v + τ₁.transitionTime τ₂) = τ₂.startTime := by
  have hT : 0 < T := τ₁.period_pos
  rw [← modPeriod_add_modPeriod_left hT, hv, PeriodicTask.transitionTime_def,
    modPeriod_add_modPeriod_right hT]
  have heq : τ₁.endTime + (τ₂.startTime - τ₁.endTime) = τ₂.startTime := by ring
  rw [heq]
  exact modPeriod_eq_self τ₂.startTime_nonneg τ₂.startTime_lt

private lemma card_filter_mem_Ioc_mul {T A t : ℝ} (hT : 0 < T) (w : ℕ) :
    ∃ M : ℤ,
      (∀ q : ℤ, t + (q : ℝ) * T ∈ Set.Ioc A (A + w * T) → q ∈ Finset.Icc (-M) M) ∧
      ((Finset.Icc (-M) M).filter
        (fun q : ℤ ↦ t + (q : ℝ) * T ∈ Set.Ioc A (A + w * T))).card = w := by
  classical
  let q₀ : ℤ := ⌊(A - t) / T⌋
  let M : ℤ := |q₀| + (w : ℤ) + 1
  have hiff : ∀ q : ℤ, t + (q : ℝ) * T ∈ Set.Ioc A (A + w * T) ↔ q ∈ Finset.Ioc q₀ (q₀ + w) := by
    intro q
    rw [Set.mem_Ioc, Finset.mem_Ioc]
    have hiff1 : A < t + (q : ℝ) * T ↔ q₀ < q := by
      have h1 : A < t + (q : ℝ) * T ↔ (A - t) / T < (q : ℝ) := by
        rw [div_lt_iff₀ hT]; constructor <;> intro h <;> linarith
      rw [h1, Int.floor_lt]
    have hiff2 : t + (q : ℝ) * T ≤ A + (w : ℝ) * T ↔ q ≤ q₀ + (w : ℤ) := by
      have h2 : t + (q : ℝ) * T ≤ A + (w : ℝ) * T ↔
          ((q - (w : ℤ) : ℤ) : ℝ) ≤ (A - t) / T := by
        rw [le_div_iff₀ hT]
        push_cast
        constructor <;> intro h <;> linarith
      rw [h2, ← Int.le_floor]
      omega
    exact and_congr hiff1 hiff2
  have hmem : ∀ q : ℤ, t + (q : ℝ) * T ∈ Set.Ioc A (A + w * T) → q ∈ Finset.Icc (-M) M := by
    intro q hq
    rw [hiff, Finset.mem_Ioc] at hq
    rw [Finset.mem_Icc]
    have habs1 : -|q₀| ≤ q₀ := neg_abs_le q₀
    have habs2 : q₀ ≤ |q₀| := le_abs_self q₀
    omega
  refine ⟨M, hmem, ?_⟩
  have hsub : (Finset.Icc (-M) M).filter
      (fun q : ℤ ↦ t + (q : ℝ) * T ∈ Set.Ioc A (A + w * T)) =
      Finset.Ioc q₀ (q₀ + (w : ℤ)) := by
    ext q
    rw [Finset.mem_filter]
    exact ⟨fun ⟨_, hq⟩ ↦ (hiff q).mp hq, fun hq ↦ ⟨hmem q ((hiff q).mpr hq), (hiff q).mpr hq⟩⟩
  rw [hsub, Int.card_Ioc]
  omega

private lemma card_filter_mem_interval_eq_ite (S : Finset ℤ)
    (P : Prop) [Decidable P] (A B : ℝ) (I : Set ℝ)
    (hiff : P ↔ ∃ q : ℤ, A + (q : ℝ) * B ∈ I)
    (huniq : ∀ q₁ q₂ : ℤ, A + (q₁ : ℝ) * B ∈ I → A + (q₂ : ℝ) * B ∈ I → q₁ = q₂)
    (hmem : ∀ q : ℤ, A + (q : ℝ) * B ∈ I → q ∈ S) :
    (if P then (1 : ℕ) else 0) =
      @Finset.card ℤ (@Finset.filter ℤ (fun q : ℤ ↦ A + (q : ℝ) * B ∈ I)
        (Classical.decPred _) S) := by
  classical
  by_cases hP : P
  · obtain ⟨q, hq⟩ := hiff.mp hP
    have heq : @Finset.filter ℤ (fun q : ℤ ↦ A + (q : ℝ) * B ∈ I)
        (Classical.decPred _) S = {q} := by
      ext q'
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hq'⟩ ↦ huniq q' q hq' hq, fun h ↦ h ▸ ⟨hmem q hq, hq⟩⟩
    simp only [heq, Finset.card_singleton, hP, ↓reduceIte]
  · have heq : @Finset.filter ℤ (fun q : ℤ ↦ A + (q : ℝ) * B ∈ I)
        (Classical.decPred _) S = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q _ hq
      exact hP (hiff.mpr ⟨q, hq⟩)
    simp only [heq, Finset.card_empty, hP, ↓reduceIte]

private lemma exists_cycle_period_of_perm {ι : Type*} [Finite ι]
    (σ : Equiv.Perm ι) (x₀ : ι) :
    ∃ k : ℕ, 0 < k ∧ (σ ^ k) x₀ = x₀ ∧
      ∀ m₁ m₂ : ℕ, m₁ < k → m₂ < k → (σ ^ m₁) x₀ = (σ ^ m₂) x₀ → m₁ = m₂ := by
  have hex : ∃ k : ℕ, 0 < k ∧ (σ ^ k) x₀ = x₀ := by
    have hinj : ¬ Function.Injective (fun m : ℕ ↦ (σ ^ m) x₀) :=
      not_injective_infinite_finite _
    rw [Function.Injective] at hinj
    push Not at hinj
    rcases hinj with ⟨m₁, m₂, heq, hne⟩
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · refine ⟨m₂ - m₁, Nat.sub_pos_of_lt hlt, ?_⟩
      have hmul : (σ ^ m₁) ((σ ^ (m₂ - m₁)) x₀) = (σ ^ m₁) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
      exact (σ ^ m₁).injective hmul
    · exact absurd rfl hne
    · refine ⟨m₁ - m₂, Nat.sub_pos_of_lt hgt, ?_⟩
      have hmul : (σ ^ m₂) ((σ ^ (m₁ - m₂)) x₀) = (σ ^ m₂) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, ← heq]
      exact (σ ^ m₂).injective hmul
  classical
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  refine ⟨k, hk_spec.1, hk_spec.2, fun m₁ m₂ hm₁ hm₂ heq ↦ ?_⟩
  by_contra hne
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have hpos : 0 < m₂ - m₁ := Nat.sub_pos_of_lt hlt
    have hlt_k : m₂ - m₁ < k := by omega
    have hpow : (σ ^ (m₂ - m₁)) x₀ = x₀ := by
      have hmul : (σ ^ m₁) ((σ ^ (m₂ - m₁)) x₀) = (σ ^ m₁) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
      exact (σ ^ m₁).injective hmul
    exact Nat.find_min hex hlt_k ⟨hpos, hpow⟩
  · exact hne rfl
  · have hpos : 0 < m₁ - m₂ := Nat.sub_pos_of_lt hgt
    have hlt_k : m₁ - m₂ < k := by omega
    have hpow : (σ ^ (m₁ - m₂)) x₀ = x₀ := by
      have hmul : (σ ^ m₂) ((σ ^ (m₁ - m₂)) x₀) = (σ ^ m₂) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, ← heq]
      exact (σ ^ m₂).injective hmul
    exact Nat.find_min hex hlt_k ⟨hpos, hpow⟩

private lemma cycle_chain_partition (u v : ℕ → ℝ)
    (huv : ∀ m : ℕ, u m < v m) (hvu : ∀ m : ℕ, v m ≤ u (m + 1)) (k : ℕ) :
    u 0 ≤ u k ∧
      (∀ t : ℝ, t ∈ Set.Ioc (u 0) (u k) ↔
        ∃ m ∈ Finset.range k,
          t ∈ Set.Ioo (u m) (v m) ∨ t ∈ Set.Icc (v m) (u (m + 1))) ∧
      (∀ m : ℕ, Disjoint (Set.Ioo (u m) (v m)) (Set.Icc (v m) (u (m + 1)))) ∧
      (∀ m₁ m₂ : ℕ, m₁ < m₂ →
        Disjoint (Set.Ioo (u m₁) (v m₁) ∪ Set.Icc (v m₁) (u (m₁ + 1)))
          (Set.Ioo (u m₂) (v m₂) ∪ Set.Icc (v m₂) (u (m₂ + 1)))) := by
  have hmono : ∀ a b : ℕ, a ≤ b → u a ≤ u b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step b _ ih => exact le_trans ih (le_trans (huv b).le (hvu b))
  have hdisj1 : ∀ m : ℕ, Disjoint (Set.Ioo (u m) (v m)) (Set.Icc (v m) (u (m + 1))) := by
    intro m
    rw [Set.disjoint_left]
    intro t ⟨_, ht1⟩ ⟨ht2, _⟩
    linarith
  have hdisj2 : ∀ m₁ m₂ : ℕ, m₁ < m₂ →
      Disjoint (Set.Ioo (u m₁) (v m₁) ∪ Set.Icc (v m₁) (u (m₁ + 1)))
        (Set.Ioo (u m₂) (v m₂) ∪ Set.Icc (v m₂) (u (m₂ + 1))) := by
    intro m₁ m₂ hlt
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have hle1 : t ≤ u (m₁ + 1) := by
      rcases ht1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact le_trans h.le (hvu m₁)
      · exact h
    have hgt2 : u m₂ < t := by
      rcases ht2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact lt_of_lt_of_le (huv m₂) h
    have hum : u (m₁ + 1) ≤ u m₂ := hmono (m₁ + 1) m₂ hlt
    linarith
  refine ⟨hmono 0 k (Nat.zero_le k), ?_, hdisj1, hdisj2⟩
  intro t
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · rintro ⟨ht0, htk⟩
      rcases le_or_gt t (u k) with hle | hgt
      · obtain ⟨m, hm, hmem⟩ := ih.mp ⟨ht0, hle⟩
        exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)), hmem⟩
      · refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩
        rcases lt_or_ge t (v k) with hlt_v | hge_v
        · exact Or.inl ⟨hgt, hlt_v⟩
        · exact Or.inr ⟨hge_v, htk⟩
    · rintro ⟨m, hm, hmem⟩
      rw [Finset.mem_range, Nat.lt_succ_iff_lt_or_eq] at hm
      rcases hm with hm | rfl
      · obtain ⟨ht0, htk⟩ := ih.mpr ⟨m, Finset.mem_range.mpr hm, hmem⟩
        exact ⟨ht0, le_trans htk (le_trans (huv k).le (hvu k))⟩
      · have huk : u 0 ≤ u m := hmono 0 m (Nat.zero_le m)
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_le_of_lt huk h1, le_trans h2.le (hvu m)⟩
        · exact ⟨lt_of_le_of_lt huk (lt_of_lt_of_le (huv m) h1), h2⟩

private lemma cycle_telescope (u v : ℕ → ℝ) (k : ℕ) :
    u k - u 0 = ∑ m ∈ Finset.range k, ((v m - u m) + (u (m + 1) - v m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

private lemma single_cycle_conservation {ι : Type*} [Finite ι]
    (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) (x₀ : ι) :
    ∃ c : Finset ι, x₀ ∈ c ∧ (∀ i ∈ c, ∃ m : ℕ, (σ ^ m) x₀ = i) ∧ (∀ i ∈ c, σ i ∈ c) ∧
      ∃ w : ℕ, 0 < w ∧
        (w : ℝ) * fam.period =
          ∑ i ∈ c, (fam.task i).duration +
            ∑ i ∈ c, (fam.task i).transitionTime (fam.task (σ i)) ∧
        ∀ t : ℝ,
          @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).memOpen t)
            (Classical.decPred _) c) +
          @Finset.card ι (@Finset.filter ι
            (fun i ↦ (fam.task i).memClosedTransition (fam.task (σ i)) t)
            (Classical.decPred _) c) = w := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, hk_pos, hk_eq, hk_inj⟩ := exists_cycle_period_of_perm σ x₀
  let c : Finset ι := (Finset.range k).image (fun m ↦ (σ ^ m) x₀)
  have hx₀_mem : x₀ ∈ c := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, by simp⟩
  have horb : ∀ i ∈ c, ∃ m : ℕ, (σ ^ m) x₀ = i := by
    intro i hi
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨m, rfl⟩
  have hinv : ∀ i ∈ c, σ i ∈ c := by
    intro i hi
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hm
    by_cases hm1 : m + 1 < k
    · exact Finset.mem_image.mpr ⟨m + 1, Finset.mem_range.mpr hm1, by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']⟩
    · have hmk : m + 1 = k := by omega
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hmk, hk_eq]
      rfl
  let u : ℕ → ℝ := fun m ↦ Nat.recOn m (fam.task x₀).startTime fun m um ↦
    (um + (fam.task ((σ ^ m) x₀)).duration) +
      (fam.task ((σ ^ m) x₀)).transitionTime (fam.task ((σ ^ (m + 1)) x₀))
  let v : ℕ → ℝ := fun m ↦ u m + (fam.task ((σ ^ m) x₀)).duration
  have hu_mod : ∀ m : ℕ, modPeriod fam.period (u m) = (fam.task ((σ ^ m) x₀)).startTime := by
    intro m
    induction m with
    | zero =>
      simp [u, modPeriod_eq_self (fam.task x₀).startTime_nonneg (fam.task x₀).startTime_lt]
    | succ m ih =>
      have hv_mod : modPeriod fam.period (v m) = (fam.task ((σ ^ m) x₀)).endTime :=
        modPeriod_add_duration (fam.task ((σ ^ m) x₀)) ih
      exact modPeriod_add_transitionTime
        (fam.task ((σ ^ m) x₀)) (fam.task ((σ ^ (m + 1)) x₀)) hv_mod
  have hv_mod : ∀ m : ℕ, modPeriod fam.period (v m) = (fam.task ((σ ^ m) x₀)).endTime :=
    fun m ↦ modPeriod_add_duration (fam.task ((σ ^ m) x₀)) (hu_mod m)
  have huk_mod : modPeriod fam.period (u k - u 0) = 0 := by
    have hu0 : u 0 = (fam.task x₀).startTime := rfl
    rw [← modPeriod_sub_modPeriod_left fam.period_pos, hu_mod k, hk_eq]
    have h0 : (fam.task x₀).startTime - u 0 = 0 := by rw [hu0, sub_self]
    rw [h0, modPeriod_zero_right]
  obtain ⟨w_int, hw_int⟩ := (modPeriod_eq_zero_iff fam.period_pos (u k - u 0)).mp huk_mod
  have huv : ∀ m : ℕ, u m < v m := fun m ↦ by
    dsimp [v]; linarith [(fam.task ((σ ^ m) x₀)).duration_pos]
  have hvu : ∀ m : ℕ, v m ≤ u (m + 1) := fun m ↦ by
    dsimp [u, v]
    linarith [(fam.task ((σ ^ m) x₀)).transitionTime_nonneg (fam.task ((σ ^ (m + 1)) x₀))]
  obtain ⟨_, hpart, hdisj1, hdisj2⟩ := cycle_chain_partition u v huv hvu k
  have huk_lt : u 0 < u k := by
    have h01 : u 0 < u 1 := lt_of_lt_of_le (huv 0) (hvu 0)
    obtain ⟨u1_le_uk, _⟩ := cycle_chain_partition (fun m ↦ u (m + 1)) (fun m ↦ v (m + 1))
      (fun m ↦ huv (m + 1)) (fun m ↦ hvu (m + 1)) (k - 1)
    simp only [Nat.sub_add_cancel hk_pos, zero_add] at u1_le_uk
    linarith
  have hw_pos : 0 < w_int := by
    by_contra h
    push Not at h
    have hle : (w_int : ℝ) * fam.period ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) fam.period_pos.le
    linarith
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hw_pos.le
  have hw_nat_pos : 0 < w := by omega
  have hsum_dur : ∑ i ∈ c, (fam.task i).duration =
      ∑ m ∈ Finset.range k, (fam.task ((σ ^ m) x₀)).duration := by
    rw [Finset.sum_image]
    intro m₁ hm₁ m₂ hm₂ heq
    exact hk_inj m₁ m₂ (Finset.mem_range.mp hm₁) (Finset.mem_range.mp hm₂) heq
  have hsum_tr : ∑ i ∈ c, (fam.task i).transitionTime (fam.task (σ i)) =
      ∑ m ∈ Finset.range k,
        (fam.task ((σ ^ m) x₀)).transitionTime (fam.task ((σ ^ (m + 1)) x₀)) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · intro m₁ hm₁ m₂ hm₂ heq
      exact hk_inj m₁ m₂ (Finset.mem_range.mp hm₁) (Finset.mem_range.mp hm₂) heq
  have hdiff_eq : u k - u 0 =
      ∑ m ∈ Finset.range k, ((fam.task ((σ ^ m) x₀)).duration +
        (fam.task ((σ ^ m) x₀)).transitionTime (fam.task ((σ ^ (m + 1)) x₀))) := by
    rw [cycle_telescope u v k]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hv_eq : v m - u m = (fam.task ((σ ^ m) x₀)).duration := by dsimp [v]; ring
    have hu_eq : u (m + 1) - v m =
        (fam.task ((σ ^ m) x₀)).transitionTime (fam.task ((σ ^ (m + 1)) x₀)) := by
      dsimp [u, v]; ring
    rw [hv_eq, hu_eq]
  have huk_eq : u k = u 0 + (w : ℝ) * fam.period := by
    have hw_real : u k - u 0 = (w : ℝ) * fam.period := by simpa using hw_int
    linarith
  refine ⟨c, hx₀_mem, horb, hinv, w, hw_nat_pos, ?_, ?_⟩
  · have hw_real : (w : ℝ) * fam.period = u k - u 0 := by simpa using hw_int.symm
    rw [hw_real, hdiff_eq, Finset.sum_add_distrib, hsum_dur, hsum_tr]
  · intro t
    obtain ⟨M, hM_mem, hM_card⟩ := card_filter_mem_Ioc_mul fam.period_pos (A := u 0) (t := t) w
    let S : Finset ℤ := Finset.Icc (-M) M
    have h_open : ∀ m ∈ Finset.range k,
        (if (fam.task ((σ ^ m) x₀)).memOpen t then 1 else 0) =
          @Finset.card ℤ (@Finset.filter ℤ
            (fun q : ℤ ↦ t + (q : ℝ) * fam.period ∈ Set.Ioo (u m) (v m))
            (Classical.decPred _) S) := by
      intro m hm
      obtain ⟨hiff, huniq⟩ := memOpen_iff_exists_mem_Ioo
        (fam.task ((σ ^ m) x₀)) (hu_mod m) (rfl : v m = u m + (fam.task ((σ ^ m) x₀)).duration) t
      exact card_filter_mem_interval_eq_ite S ((fam.task ((σ ^ m) x₀)).memOpen t)
        t fam.period (Set.Ioo (u m) (v m)) hiff huniq
        (fun q hq ↦ hM_mem q (huk_eq ▸ (hpart _).mpr ⟨m, hm, Or.inl hq⟩))
    have h_tr : ∀ m ∈ Finset.range k,
        (if (fam.task ((σ ^ m) x₀)).memClosedTransition (fam.task ((σ ^ (m + 1)) x₀)) t
          then 1 else 0) =
          @Finset.card ℤ (@Finset.filter ℤ
            (fun q : ℤ ↦ t + (q : ℝ) * fam.period ∈ Set.Icc (v m) (u (m + 1)))
            (Classical.decPred _) S) := by
      intro m hm
      have hu_step : u (m + 1) = v m +
          (fam.task ((σ ^ m) x₀)).transitionTime (fam.task ((σ ^ (m + 1)) x₀)) := rfl
      obtain ⟨hiff, huniq⟩ := memClosedTransition_iff_exists_mem_Icc
        (fam.task ((σ ^ m) x₀)) (fam.task ((σ ^ (m + 1)) x₀)) (hv_mod m) hu_step t
      exact card_filter_mem_interval_eq_ite S
        ((fam.task ((σ ^ m) x₀)).memClosedTransition (fam.task ((σ ^ (m + 1)) x₀)) t)
        t fam.period (Set.Icc (v m) (u (m + 1))) hiff huniq
        (fun q hq ↦ hM_mem q (huk_eq ▸ (hpart _).mpr ⟨m, hm, Or.inr hq⟩))
    have hcard_c1 : @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).memOpen t)
        (Classical.decPred _) c) =
        ∑ m ∈ Finset.range k, if (fam.task ((σ ^ m) x₀)).memOpen t then 1 else 0 := by
      rw [Finset.card_filter, Finset.sum_image]
      intro m₁ hm₁ m₂ hm₂ heq
      exact hk_inj m₁ m₂ (Finset.mem_range.mp hm₁) (Finset.mem_range.mp hm₂) heq
    have hcard_c2 : @Finset.card ι (@Finset.filter ι
        (fun i ↦ (fam.task i).memClosedTransition (fam.task (σ i)) t)
        (Classical.decPred _) c) =
        ∑ m ∈ Finset.range k,
          if (fam.task ((σ ^ m) x₀)).memClosedTransition (fam.task ((σ ^ (m + 1)) x₀)) t
          then 1 else 0 := by
      rw [Finset.card_filter, Finset.sum_image]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [← Equiv.Perm.mul_apply, ← pow_succ']
      · intro m₁ hm₁ m₂ hm₂ heq
        exact hk_inj m₁ m₂ (Finset.mem_range.mp hm₁) (Finset.mem_range.mp hm₂) heq
    rw [hcard_c1, hcard_c2, Finset.sum_congr rfl h_open, Finset.sum_congr rfl h_tr,
      ← Finset.sum_add_distrib]
    have h_union_step : ∀ m : ℕ,
        @Finset.card ℤ (@Finset.filter ℤ
          (fun q : ℤ ↦ t + (q : ℝ) * fam.period ∈ Set.Ioo (u m) (v m))
          (Classical.decPred _) S) +
          @Finset.card ℤ (@Finset.filter ℤ
            (fun q : ℤ ↦ t + (q : ℝ) * fam.period ∈ Set.Icc (v m) (u (m + 1)))
            (Classical.decPred _) S) =
          @Finset.card ℤ (@Finset.filter ℤ
            (fun q : ℤ ↦ t + (q : ℝ) * fam.period ∈
              Set.Ioo (u m) (v m) ∪ Set.Icc (v m) (u (m + 1)))
            (Classical.decPred _) S) := by
      intro m
      have hd : Disjoint
          (@Finset.filter ℤ (fun q : ℤ ↦ t + (q : ℝ) * fam.period ∈ Set.Ioo (u m) (v m))
            (Classical.decPred _) S)
          (@Finset.filter ℤ (fun q : ℤ ↦ t + (q : ℝ) * fam.period ∈ Set.Icc (v m) (u (m + 1)))
            (Classical.decPred _) S) := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        rw [@Finset.mem_filter ℤ _ (Classical.decPred _) S q] at h1 h2
        exact Set.disjoint_left.mp (hdisj1 m) h1.2 h2.2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Set.mem_union]
      tauto
    simp_rw [h_union_step]
    rw [← Finset.card_biUnion]
    · have hfilter_eq : (Finset.range k).biUnion (fun m ↦
          @Finset.filter ℤ (fun q : ℤ ↦
            t + (q : ℝ) * fam.period ∈ Set.Ioo (u m) (v m) ∪ Set.Icc (v m) (u (m + 1)))
            (Classical.decPred _) S) =
          @Finset.filter ℤ (fun q : ℤ ↦
            t + (q : ℝ) * fam.period ∈ Set.Ioc (u 0) (u 0 + w * fam.period))
            (Classical.decPred _) S := by
        ext q
        rw [Finset.mem_biUnion, @Finset.mem_filter ℤ _ (Classical.decPred _) S q]
        simp only [Finset.mem_filter, ← huk_eq, hpart]
        exact ⟨fun ⟨m, hm, hqS, hmem⟩ ↦ ⟨hqS, m, hm, hmem⟩,
          fun ⟨hqS, m, hm, hmem⟩ ↦ ⟨m, hm, hqS, hmem⟩⟩
      rw [hfilter_eq]
      convert hM_card
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q h1 h2
      rw [@Finset.mem_filter ℤ _ (Classical.decPred _) S q] at h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Set.disjoint_left.mp (hdisj2 m₁ m₂ hlt) h1.2 h2.2
      · exact Set.disjoint_left.mp (hdisj2 m₂ m₁ hgt) h2.2 h1.2

private lemma finset_conservation {ι : Type*} [Finite ι]
    (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) :
    ∀ s : Finset ι, (∀ i ∈ s, σ i ∈ s) →
      ∃ w : ℕ,
        (w : ℝ) * fam.period =
          ∑ i ∈ s, (fam.task i).duration +
            ∑ i ∈ s, (fam.task i).transitionTime (fam.task (σ i)) ∧
        ∀ t : ℝ,
          @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).memOpen t)
            (Classical.decPred _) s) +
          @Finset.card ι (@Finset.filter ι
            (fun i ↦ (fam.task i).memClosedTransition (fam.task (σ i)) t)
            (Classical.decPred _) s) = w := by
  classical
  have := Fintype.ofFinite ι
  intro s
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, by simp, fun t ↦ by simp⟩
    · obtain ⟨c, hx₀_c, hc_orb, hc_inv, w₁, _, hw₁_sum, hw₁_pt⟩ :=
        single_cycle_conservation fam σ x₀
      have horb_s : ∀ m : ℕ, (σ ^ m) x₀ ∈ s := fun m ↦
        Nat.recOn m hx₀ fun m ihm ↦ by
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hs _ ihm
      have hc_sub : c ⊆ s := by
        intro i hi
        obtain ⟨m, rfl⟩ := hc_orb i hi
        exact horb_s m
      have hsc_inv : ∀ i ∈ s \ c, σ i ∈ s \ c := by
        intro i hi
        rw [Finset.mem_sdiff] at hi ⊢
        refine ⟨hs i hi.1, fun hσi ↦ hi.2 ?_⟩
        have himg_sub : c.image σ ⊆ c := Finset.image_subset_iff.mpr hc_inv
        have himg_eq : c.image σ = c :=
          Finset.eq_of_subset_of_card_le himg_sub
            (by rw [Finset.card_image_of_injective c σ.injective])
        have hmem_img : σ i ∈ c.image σ := by rw [himg_eq]; exact hσi
        obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hmem_img
        exact σ.injective hij ▸ hj
      have hcard_lt : (s \ c).card < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr ?_)
        exact ⟨x₀, hx₀, fun h ↦ (Finset.mem_sdiff.mp h).2 hx₀_c⟩
      obtain ⟨w₂, hw₂_sum, hw₂_pt⟩ := ih (s \ c).card hcard_lt (s \ c) rfl hsc_inv
      refine ⟨w₁ + w₂, ?_, fun t ↦ ?_⟩
      · have hsplit_dur : ∑ i ∈ s, (fam.task i).duration =
            ∑ i ∈ c, (fam.task i).duration + ∑ i ∈ s \ c, (fam.task i).duration := by
          rw [← Finset.sum_sdiff hc_sub, add_comm]
        have hsplit_tr : ∑ i ∈ s, (fam.task i).transitionTime (fam.task (σ i)) =
            ∑ i ∈ c, (fam.task i).transitionTime (fam.task (σ i)) +
              ∑ i ∈ s \ c, (fam.task i).transitionTime (fam.task (σ i)) := by
          rw [← Finset.sum_sdiff hc_sub, add_comm]
        push_cast
        linarith
      · have hdisj : Disjoint c (s \ c) := Finset.disjoint_sdiff
        have hunion : c ∪ (s \ c) = s := Finset.union_sdiff_of_subset hc_sub
        have hd1 : Disjoint
            (@Finset.filter ι (fun i ↦ (fam.task i).memOpen t) (Classical.decPred _) c)
            (@Finset.filter ι (fun i ↦ (fam.task i).memOpen t) (Classical.decPred _) (s \ c)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          rw [Finset.mem_filter] at hi1 hi2
          exact Finset.disjoint_left.mp hdisj hi1.1 hi2.1
        have h1 : @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).memOpen t)
            (Classical.decPred _) s) =
            @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).memOpen t)
              (Classical.decPred _) c) +
            @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).memOpen t)
              (Classical.decPred _) (s \ c)) := by
          rw [← Finset.card_union_of_disjoint hd1]
          congr 1
          rw [← Finset.filter_union, hunion]
        have hd2 : Disjoint
            (@Finset.filter ι (fun i ↦ (fam.task i).memClosedTransition (fam.task (σ i)) t)
              (Classical.decPred _) c)
            (@Finset.filter ι (fun i ↦ (fam.task i).memClosedTransition (fam.task (σ i)) t)
              (Classical.decPred _) (s \ c)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          rw [Finset.mem_filter] at hi1 hi2
          exact Finset.disjoint_left.mp hdisj hi1.1 hi2.1
        have h2 : @Finset.card ι (@Finset.filter ι
            (fun i ↦ (fam.task i).memClosedTransition (fam.task (σ i)) t)
            (Classical.decPred _) s) =
            @Finset.card ι (@Finset.filter ι
              (fun i ↦ (fam.task i).memClosedTransition (fam.task (σ i)) t)
              (Classical.decPred _) c) +
            @Finset.card ι (@Finset.filter ι
              (fun i ↦ (fam.task i).memClosedTransition (fam.task (σ i)) t)
              (Classical.decPred _) (s \ c)) := by
          rw [← Finset.card_union_of_disjoint hd2]
          congr 1
          rw [← Finset.filter_union, hunion]
        have hp1 : @Finset.card ι (@Finset.filter ι (fun i ↦ (fam.task i).memOpen t)
            (Classical.decPred _) c) +
            @Finset.card ι (@Finset.filter ι
              (fun i ↦ (fam.task i).memClosedTransition (fam.task (σ i)) t)
              (Classical.decPred _) c) = w₁ := by
          convert hw₁_pt t
        have hp2 := hw₂_pt t
        omega

variable {ι : Type*} [Fintype ι]

/-- **Worker Conservation Law**: for every periodic assignment `σ`, the sum of active tasks and
active transition arcs is constant in time and equals `fam.workerCount σ`, and
`fam.workerCount σ * fam.period = fam.totalTaskDuration + fam.assignmentCost σ`. -/
theorem PeriodicTaskFamily.workerCount_conservation (fam : PeriodicTaskFamily ι)
    (σ : Equiv.Perm ι) :
    (fam.workerCount σ : ℝ) * fam.period = fam.totalTaskDuration + fam.assignmentCost σ ∧
      (∀ t : ℝ, fam.activeTaskCount t + fam.activeTransitionCount σ t = fam.workerCount σ) ∧
      fam.systemLoad ≤ fam.workerCount σ := by
  classical
  obtain ⟨w, hw_sum, hw_pt⟩ := finset_conservation fam σ Finset.univ (fun i _ ↦ Finset.mem_univ _)
  have hpt : ∀ t : ℝ, fam.activeTaskCount t + fam.activeTransitionCount σ t = w := by
    intro t
    have h := hw_pt t
    rwa [← PeriodicTaskFamily.activeTaskCount_def, ← PeriodicTaskFamily.activeTransitionCount_def]
      at h
  have hw_eq : fam.workerCount σ = w := by
    rw [PeriodicTaskFamily.workerCount_def]
    exact hpt 0
  rw [hw_eq]
  refine ⟨?_, hpt, ?_⟩
  · rw [PeriodicTaskFamily.totalTaskDuration_def, PeriodicTaskFamily.assignmentCost_def]
    exact hw_sum
  · obtain ⟨t, _, ht⟩ := fam.exists_activeTaskCount_eq_systemLoad
    have hpt_t := hpt t
    omega

/-- Total duration of tasks and transition arcs in `σ` equals `fam.workerCount σ * fam.period`. -/
theorem PeriodicTaskFamily.workerCount_mul_period (fam : PeriodicTaskFamily ι) (σ : Equiv.Perm ι) :
    (fam.workerCount σ : ℝ) * fam.period = fam.totalTaskDuration + fam.assignmentCost σ :=
  (fam.workerCount_conservation σ).1

/-- Pointwise conservation of active tasks and active transitions for any periodic assignment. -/
theorem PeriodicTaskFamily.activeTaskCount_add_activeTransitionCount (fam : PeriodicTaskFamily ι)
    (σ : Equiv.Perm ι) (t : ℝ) :
    fam.activeTaskCount t + fam.activeTransitionCount σ t = fam.workerCount σ :=
  (fam.workerCount_conservation σ).2.1 t

/-- System load lower-bounds the worker count of every periodic assignment. -/
theorem PeriodicTaskFamily.systemLoad_le_workerCount (fam : PeriodicTaskFamily ι)
    (σ : Equiv.Perm ι) :
    fam.systemLoad ≤ fam.workerCount σ :=
  (fam.workerCount_conservation σ).2.2

end Conservation

/-! ### 2. Integral Identities and Conditional PAP Optimality -/

section Optimality

private lemma integral_indicator_Ioo_subset {T a b : ℝ} (hT : 0 < T) (hab : a ≤ b)
    (ha0 : 0 ≤ a) (hbT : b ≤ T) :
    (∫ t in (0 : ℝ)..T, Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)) t) = b - a := by
  have hsub : Set.Ioo a b ⊆ Set.Ioc 0 T :=
    fun x hx ↦ ⟨lt_of_le_of_lt ha0 hx.1, le_trans hx.2.le hbT⟩
  rw [intervalIntegral.integral_of_le hT.le,
    MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Ioo,
    MeasureTheory.measureReal_restrict_apply measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left hsub, Real.volume_real_Ioo_of_le hab, smul_eq_mul, mul_one]

private lemma ae_ite_eq_split_Ioo {T x y : ℝ} (hT : 0 < T)
    (P : ℝ → Prop) [DecidablePred P]
    (h1 : x < y → ∀ t : ℝ, 0 < t → t < T → t ≠ x → t ≠ y → (P t ↔ x < t ∧ t < y))
    (h2 : y < x → ∀ t : ℝ, 0 < t → t < T → t ≠ x → t ≠ y → (P t ↔ t < y ∨ x < t))
    (h3 : x = y → ∀ t : ℝ, 0 < t → t < T → t ≠ x → ¬ P t) :
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) T →
      (if P t then (1 : ℝ) else 0) =
        if x < y then
          Set.indicator (Set.Ioo x y) (fun _ ↦ (1 : ℝ)) t
        else if y < x then
          Set.indicator (Set.Ioo 0 y) (fun _ ↦ (1 : ℝ)) t +
            Set.indicator (Set.Ioo x T) (fun _ ↦ (1 : ℝ)) t
        else 0 := by
  have h_exc : (({T, x, y} : Finset ℝ) : Set ℝ)ᶜ ∈
      MeasureTheory.ae MeasureTheory.volume := by
    rw [MeasureTheory.compl_mem_ae_iff]
    exact Set.Finite.measure_zero (Set.toFinite _) MeasureTheory.volume
  filter_upwards [h_exc] with t ht_exc ht_uIoc
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at ht_exc
  rcases ht_exc with ⟨htT_ne, htx_ne, hty_ne⟩
  rw [Set.uIoc_of_le hT.le] at ht_uIoc
  have ht0 : 0 < t := ht_uIoc.1
  have htT : t < T := lt_of_le_of_ne ht_uIoc.2 htT_ne
  rcases lt_trichotomy x y with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte, h1 hlt t ht0 htT htx_ne hty_ne]
    by_cases hmem : x < t ∧ t < y
    · simp [hmem, Set.indicator_of_mem]
    · simp [hmem, Set.indicator_of_notMem]
  · have hn1 : ¬ x < y := by simp [heq]
    have hn2 : ¬ y < x := by simp [heq]
    simp only [hn1, hn2, ↓reduceIte, h3 heq t ht0 htT htx_ne]
  · have hn1 : ¬ x < y := not_lt.mpr hgt.le
    simp only [hn1, hgt, ↓reduceIte, h2 hgt t ht0 htT htx_ne hty_ne]
    by_cases ha : t < y <;> by_cases hb : x < t
    · exfalso; linarith
    · have hm1 : t ∈ Set.Ioo 0 y := ⟨ht0, ha⟩
      have hm2 : t ∉ Set.Ioo x T := fun h ↦ hb h.1
      simp [ha, Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2]
    · have hm2 : t ∈ Set.Ioo x T := ⟨hb, htT⟩
      simp [ha, hb, Set.indicator_of_mem hm2]
    · simp [ha, hb]

private lemma integrable_indicator_Ioo (a b : ℝ) :
    MeasureTheory.Integrable (Set.indicator (Set.Ioo a b) (fun _ ↦ (1 : ℝ)))
      MeasureTheory.volume :=
  (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).mpr
    (MeasureTheory.integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne)

private lemma intervalIntegrable_ite_split_Ioo {T x y : ℝ} (hT : 0 < T)
    (P : ℝ → Prop) [DecidablePred P]
    (h1 : x < y → ∀ t : ℝ, 0 < t → t < T → t ≠ x → t ≠ y → (P t ↔ x < t ∧ t < y))
    (h2 : y < x → ∀ t : ℝ, 0 < t → t < T → t ≠ x → t ≠ y → (P t ↔ t < y ∨ x < t))
    (h3 : x = y → ∀ t : ℝ, 0 < t → t < T → t ≠ x → ¬ P t) :
    IntervalIntegrable (fun t ↦ if P t then (1 : ℝ) else 0) MeasureTheory.volume 0 T := by
  have hae : (fun t ↦
      if x < y then Set.indicator (Set.Ioo x y) (fun _ ↦ (1 : ℝ)) t
      else if y < x then Set.indicator (Set.Ioo 0 y) (fun _ ↦ (1 : ℝ)) t +
        Set.indicator (Set.Ioo x T) (fun _ ↦ (1 : ℝ)) t
      else 0) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 T)]
      (fun t ↦ if P t then (1 : ℝ) else 0) := by
    change ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 T)), _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_ite_eq_split_Ioo hT P h1 h2 h3] with t ht_eq ht_mem
    exact (ht_eq (Set.uIoc_of_le hT.le ▸ ht_mem)).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  refine (MeasureTheory.integrable_congr hae).mp ?_
  rcases lt_trichotomy x y with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte]
    exact (integrable_indicator_Ioo x y).integrableOn
  · have hn1 : ¬ x < y := by simp [heq]
    have hn2 : ¬ y < x := by simp [heq]
    simp only [hn1, hn2, ↓reduceIte]
    exact MeasureTheory.integrableOn_zero
  · have hn1 : ¬ x < y := not_lt.mpr hgt.le
    simp only [hn1, hgt, ↓reduceIte]
    exact ((integrable_indicator_Ioo 0 y).add (integrable_indicator_Ioo x T)).integrableOn

private lemma intervalIntegral_ite_split_Ioo {T x y : ℝ} (hT : 0 < T)
    (hx0 : 0 ≤ x) (hxT : x ≤ T) (hy0 : 0 ≤ y) (hyT : y ≤ T)
    (P : ℝ → Prop) [DecidablePred P]
    (h1 : x < y → ∀ t : ℝ, 0 < t → t < T → t ≠ x → t ≠ y → (P t ↔ x < t ∧ t < y))
    (h2 : y < x → ∀ t : ℝ, 0 < t → t < T → t ≠ x → t ≠ y → (P t ↔ t < y ∨ x < t))
    (h3 : x = y → ∀ t : ℝ, 0 < t → t < T → t ≠ x → ¬ P t) :
    (∫ t in (0 : ℝ)..T, if P t then (1 : ℝ) else 0) =
      if x < y then y - x else if y < x then y - x + T else 0 := by
  rw [intervalIntegral.integral_congr_ae (ae_ite_eq_split_Ioo hT P h1 h2 h3)]
  rcases lt_trichotomy x y with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte]
    exact integral_indicator_Ioo_subset hT hlt.le hx0 hyT
  · have hn1 : ¬ x < y := by simp [heq]
    have hn2 : ¬ y < x := by simp [heq]
    simp only [hn1, hn2, ↓reduceIte, intervalIntegral.integral_zero]
  · have hn1 : ¬ x < y := not_lt.mpr hgt.le
    simp only [hn1, hgt, ↓reduceIte]
    rw [intervalIntegral.integral_add]
    · rw [integral_indicator_Ioo_subset hT hy0 le_rfl hyT,
        integral_indicator_Ioo_subset hT hxT hx0 le_rfl]
      ring
    · exact (integrable_indicator_Ioo 0 y).intervalIntegrable
    · exact (integrable_indicator_Ioo x T).intervalIntegrable

private lemma intervalIntegral_ite_memOpen {T : ℝ} (τ : PeriodicTask T) :
    (∫ t in (0 : ℝ)..T, @ite ℝ (τ.memOpen t) (Classical.propDecidable _) 1 0) = τ.duration := by
  classical
  have h1 : τ.startTime < τ.endTime →
      ∀ t : ℝ, 0 < t → t < T → t ≠ τ.startTime → t ≠ τ.endTime →
        (τ.memOpen t ↔ τ.startTime < t ∧ t < τ.endTime) :=
    fun hlt _ ht0 htT _ _ ↦ τ.memOpen_iff_of_lt hlt ht0.le htT
  have h2 : τ.endTime < τ.startTime →
      ∀ t : ℝ, 0 < t → t < T → t ≠ τ.startTime → t ≠ τ.endTime →
        (τ.memOpen t ↔ t < τ.endTime ∨ τ.startTime < t) :=
    fun hgt _ ht0 htT _ _ ↦ τ.memOpen_iff_of_gt hgt ht0.le htT
  have h3 : τ.startTime = τ.endTime → ∀ t : ℝ, 0 < t → t < T → t ≠ τ.startTime → ¬ τ.memOpen t :=
    fun heq ↦ absurd heq τ.ne_endTime
  rw [intervalIntegral_ite_split_Ioo τ.period_pos
    τ.startTime_nonneg τ.startTime_lt.le τ.endTime_nonneg τ.endTime_lt.le τ.memOpen h1 h2 h3]
  rcases lt_trichotomy τ.startTime τ.endTime with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte]
    exact (τ.duration_eq_sub_of_lt hlt).symm
  · exact absurd heq τ.ne_endTime
  · have hn : ¬ τ.startTime < τ.endTime := not_lt.mpr hgt.le
    simp only [hn, hgt, ↓reduceIte]
    exact (τ.duration_eq_sub_add_of_gt hgt).symm

private lemma intervalIntegral_ite_memClosedTransition {T : ℝ} (τ₁ τ₂ : PeriodicTask T) :
    (∫ t in (0 : ℝ)..T,
      @ite ℝ (τ₁.memClosedTransition τ₂ t) (Classical.propDecidable _) 1 0) =
      τ₁.transitionTime τ₂ := by
  classical
  have h1 : τ₁.endTime < τ₂.startTime →
      ∀ t : ℝ, 0 < t → t < T → t ≠ τ₁.endTime → t ≠ τ₂.startTime →
        (τ₁.memClosedTransition τ₂ t ↔ τ₁.endTime < t ∧ t < τ₂.startTime) := by
    intro hlt t ht0 htT htb hta
    rw [τ₁.memClosedTransition_iff_of_le τ₂ hlt.le ht0.le htT]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨lt_of_le_of_ne a htb.symm, lt_of_le_of_ne b hta⟩,
      fun ⟨a, b⟩ ↦ ⟨a.le, b.le⟩⟩
  have h2 : τ₂.startTime < τ₁.endTime →
      ∀ t : ℝ, 0 < t → t < T → t ≠ τ₁.endTime → t ≠ τ₂.startTime →
        (τ₁.memClosedTransition τ₂ t ↔ t < τ₂.startTime ∨ τ₁.endTime < t) := by
    intro hgt t ht0 htT htb hta
    rw [τ₁.memClosedTransition_iff_of_gt τ₂ hgt ht0.le htT]
    exact ⟨Or.imp (fun h ↦ lt_of_le_of_ne h hta) (fun h ↦ lt_of_le_of_ne h htb.symm),
      Or.imp le_of_lt le_of_lt⟩
  have h3 : τ₁.endTime = τ₂.startTime →
      ∀ t : ℝ, 0 < t → t < T → t ≠ τ₁.endTime → ¬ τ₁.memClosedTransition τ₂ t := by
    intro heq t ht0 htT htb hmem
    rw [τ₁.memClosedTransition_iff_of_le τ₂ heq.le ht0.le htT, ← heq] at hmem
    exact htb (le_antisymm hmem.2 hmem.1)
  rw [intervalIntegral_ite_split_Ioo τ₁.period_pos
    τ₁.endTime_nonneg τ₁.endTime_lt.le τ₂.startTime_nonneg τ₂.startTime_lt.le
    (τ₁.memClosedTransition τ₂) h1 h2 h3]
  rcases lt_trichotomy τ₁.endTime τ₂.startTime with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte]
    exact (τ₁.transitionTime_eq_sub_of_le τ₂ hlt.le).symm
  · have hn1 : ¬ τ₁.endTime < τ₂.startTime := by simp [heq]
    have hn2 : ¬ τ₂.startTime < τ₁.endTime := by simp [heq]
    simp only [hn1, hn2, ↓reduceIte]
    rw [τ₁.transitionTime_eq_sub_of_le τ₂ heq.le, heq, sub_self]
  · have hn1 : ¬ τ₁.endTime < τ₂.startTime := not_lt.mpr hgt.le
    simp only [hn1, hgt, ↓reduceIte]
    exact (τ₁.transitionTime_eq_sub_add_of_gt τ₂ hgt).symm

private lemma intervalIntegrable_ite_memOpen {T : ℝ} (τ : PeriodicTask T) :
    IntervalIntegrable
      (fun t ↦ @ite ℝ (τ.memOpen t) (Classical.propDecidable _) 1 0)
      MeasureTheory.volume 0 T := by
  classical
  exact intervalIntegrable_ite_split_Ioo (x := τ.startTime) (y := τ.endTime) τ.period_pos τ.memOpen
    (fun hlt _ ht0 htT _ _ ↦ τ.memOpen_iff_of_lt hlt ht0.le htT)
    (fun hgt _ ht0 htT _ _ ↦ τ.memOpen_iff_of_gt hgt ht0.le htT)
    (fun heq ↦ absurd heq τ.ne_endTime)

private lemma intervalIntegrable_ite_memClosedTransition {T : ℝ} (τ₁ τ₂ : PeriodicTask T) :
    IntervalIntegrable
      (fun t ↦ @ite ℝ (τ₁.memClosedTransition τ₂ t) (Classical.propDecidable _) 1 0)
      MeasureTheory.volume 0 T := by
  classical
  refine intervalIntegrable_ite_split_Ioo (x := τ₁.endTime) (y := τ₂.startTime)
    τ₁.period_pos (τ₁.memClosedTransition τ₂) ?_ ?_ ?_
  · intro hlt t ht0 htT htb hta
    rw [τ₁.memClosedTransition_iff_of_le τ₂ hlt.le ht0.le htT]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨lt_of_le_of_ne a htb.symm, lt_of_le_of_ne b hta⟩,
      fun ⟨a, b⟩ ↦ ⟨a.le, b.le⟩⟩
  · intro hgt t ht0 htT htb hta
    rw [τ₁.memClosedTransition_iff_of_gt τ₂ hgt ht0.le htT]
    exact ⟨Or.imp (fun h ↦ lt_of_le_of_ne h hta) (fun h ↦ lt_of_le_of_ne h htb.symm),
      Or.imp le_of_lt le_of_lt⟩
  · intro heq t ht0 htT htb hmem
    rw [τ₁.memClosedTransition_iff_of_le τ₂ heq.le ht0.le htT, ← heq] at hmem
    exact htb (le_antisymm hmem.2 hmem.1)

variable {ι : Type*} [Fintype ι]

/-- Integral of active task count over one period equals total task duration. -/
theorem PeriodicTaskFamily.intervalIntegral_activeTaskCount (fam : PeriodicTaskFamily ι) :
    (∫ t in (0 : ℝ)..fam.period, (fam.activeTaskCount t : ℝ)) = fam.totalTaskDuration := by
  simp_rw [fam.activeTaskCount_eq_sum]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ intervalIntegrable_ite_memOpen (fam.task i)]
  rw [fam.totalTaskDuration_def]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral_ite_memOpen (fam.task i)

/-- Integral of active transition count over one period equals total transition cost. -/
theorem PeriodicTaskFamily.intervalIntegral_activeTransitionCount (fam : PeriodicTaskFamily ι)
    (σ : Equiv.Perm ι) :
    (∫ t in (0 : ℝ)..fam.period, (fam.activeTransitionCount σ t : ℝ)) = fam.assignmentCost σ := by
  simp_rw [fam.activeTransitionCount_eq_sum]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    intervalIntegrable_ite_memClosedTransition (fam.task i) (fam.task (σ i))]
  rw [fam.assignmentCost_def]
  exact Finset.sum_congr rfl fun i _ ↦
    intervalIntegral_ite_memClosedTransition (fam.task i) (fam.task (σ i))

/-- Every periodic assignment attaining `workerCount σ = systemLoad` is optimal for PAP. -/
theorem PeriodicTaskFamily.isOptimalPAP_of_workerCount_eq_systemLoad (fam : PeriodicTaskFamily ι)
    {σ : Equiv.Perm ι} (hσ : fam.workerCount σ = fam.systemLoad) :
    fam.IsOptimalPAP σ := by
  rw [PeriodicTaskFamily.isOptimalPAP_iff]
  intro τ
  have h1 := fam.workerCount_mul_period σ
  have h2 := fam.workerCount_mul_period τ
  have hle : (fam.workerCount σ : ℝ) ≤ fam.workerCount τ := by
    exact_mod_cast (hσ ▸ fam.systemLoad_le_workerCount τ)
  have hmul : (fam.workerCount σ : ℝ) * fam.period ≤ (fam.workerCount τ : ℝ) * fam.period :=
    mul_le_mul_of_nonneg_right hle fam.period_pos.le
  linarith

/-- Four-way characterization of PAP optimality whenever an `L`-worker assignment exists. -/
theorem PeriodicTaskFamily.pap_optimality_tfae_of_exists (fam : PeriodicTaskFamily ι)
    (hex : ∃ σ₀ : Equiv.Perm ι, fam.workerCount σ₀ = fam.systemLoad)
    (σ : Equiv.Perm ι) :
    List.TFAE [
      fam.IsOptimalPAP σ,
      fam.totalTaskDuration + fam.assignmentCost σ = (fam.systemLoad : ℝ) * fam.period,
      ∀ t ∈ Set.Ico 0 fam.period,
        fam.activeTaskCount t + fam.activeTransitionCount σ t = fam.systemLoad,
      ∃ t ∈ Set.Ico 0 fam.period, fam.activeTransitionCount σ t = 0
    ] := by
  have h23 : (fam.totalTaskDuration + fam.assignmentCost σ = (fam.systemLoad : ℝ) * fam.period) ↔
      (∀ t ∈ Set.Ico 0 fam.period,
        fam.activeTaskCount t + fam.activeTransitionCount σ t = fam.systemLoad) := by
    rw [← fam.workerCount_mul_period σ, mul_comm _ fam.period, mul_comm _ fam.period,
      mul_right_inj' fam.period_pos.ne', Nat.cast_inj]
    constructor
    · intro hw t _
      rw [fam.activeTaskCount_add_activeTransitionCount σ t, hw]
    · intro hforall
      have h0 := hforall 0 ⟨le_rfl, fam.period_pos⟩
      rwa [← fam.workerCount_def σ] at h0
  have h34 : (∀ t ∈ Set.Ico 0 fam.period,
      fam.activeTaskCount t + fam.activeTransitionCount σ t = fam.systemLoad) ↔
      (∃ t ∈ Set.Ico 0 fam.period, fam.activeTransitionCount σ t = 0) := by
    constructor
    · intro hforall
      obtain ⟨t, ht, hload⟩ := fam.exists_activeTaskCount_eq_systemLoad
      have hsum := hforall t ht
      exact ⟨t, ht, by omega⟩
    · rintro ⟨t', _, htr⟩ t _
      have hsum' := fam.activeTaskCount_add_activeTransitionCount σ t'
      have hle1 : fam.workerCount σ ≤ fam.systemLoad := by
        have := fam.activeTaskCount_le_systemLoad t'
        omega
      have hle2 : fam.systemLoad ≤ fam.workerCount σ := fam.systemLoad_le_workerCount σ
      rw [fam.activeTaskCount_add_activeTransitionCount σ t]
      omega
  have h12 : fam.IsOptimalPAP σ ↔
      fam.totalTaskDuration + fam.assignmentCost σ = (fam.systemLoad : ℝ) * fam.period := by
    constructor
    · intro hopt
      obtain ⟨σ₀, hσ₀⟩ := hex
      have hle_cost : fam.assignmentCost σ ≤ fam.assignmentCost σ₀ :=
        (fam.isOptimalPAP_iff σ).mp hopt σ₀
      have h0_eq : fam.totalTaskDuration + fam.assignmentCost σ₀ =
          (fam.systemLoad : ℝ) * fam.period := by
        rw [← fam.workerCount_mul_period σ₀, hσ₀]
      have hle_w : (fam.workerCount σ : ℝ) * fam.period ≤ (fam.systemLoad : ℝ) * fam.period := by
        rw [fam.workerCount_mul_period σ]
        linarith
      have hle_nat : fam.workerCount σ ≤ fam.systemLoad := by
        exact_mod_cast (le_of_mul_le_mul_right hle_w fam.period_pos)
      have hge_nat : fam.systemLoad ≤ fam.workerCount σ := fam.systemLoad_le_workerCount σ
      rw [← fam.workerCount_mul_period σ]
      congr 1
      exact_mod_cast le_antisymm hle_nat hge_nat
    · intro heq
      have hw : fam.workerCount σ = fam.systemLoad := by
        rw [← fam.workerCount_mul_period σ, mul_comm _ fam.period, mul_comm _ fam.period,
          mul_right_inj' fam.period_pos.ne', Nat.cast_inj] at heq
        exact heq
      exact fam.isOptimalPAP_of_workerCount_eq_systemLoad hw
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

end Optimality

end PaperLib.Optimization.PeriodicScheduling
