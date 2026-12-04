/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Impulsive Time Sequences and Uniformly Almost Periodic Difference Families

This module develops the theory of bi-infinite impulsive time sequences `t : ℤ → ℝ` with positive
infimum gap, their associated interval-index map, uniformly almost periodic difference families,
the Samoilenko–Perestyuk linear drift characterization, the repaired interval-shift lemma (with a
counterexample showing that a single-gap bound is insufficient), exponential impulse-kernel sum
bounds, and concrete positive and negative witnesses.

## Main declarations

* `ODE.IsImpulsiveTimeSeq` (`_def`, `_iff`, `.strictMono`, `.tendsto_atTop`, `.tendsto_atBot`),
  `ODE.isImpulsiveTimeSeq_of_gap_lower_bound`: bi-infinite strictly increasing sequences diverging
  at `±∞` with positive infimum step.
* `ODE.impulseGapInf` (`_def`, `impulseGapInf_pos`, `impulseGapInf_le`,
  `mul_impulseGapInf_le_sub`) and `ODE.impulseGapSup` (`_def`, `le_impulseGapSup`,
  `sub_le_mul_impulseGapSup`): lower and upper step bounds and telescoping estimates.
* `ODE.existsUnique_impulseIndex`, `ODE.impulseIndex` (`_spec`, `t_impulseIndex_lt`,
  `le_t_impulseIndex_succ`, `impulseIndex_eq_iff`, `impulseIndex_t_eq`, `impulseIndex_mono`,
  `impulseIndex_of_Ioc`): the unique index `n : ℤ` with `t n < u ≤ t (n + 1)`.
* `ODE.IsUniformlyAlmostPeriodicDiffs` (`_def`, `_iff`, `isUniformlyAlmostPeriodicDiffs_iff_lt`),
  `ODE.IsImpulsiveTimeSeq.bddAbove_gap_of_isUniformlyAlmostPeriodicDiffs`: uniformly almost
  periodic difference families and upper boundedness of consecutive gaps.
* `ODE.IsImpulsiveTimeSeq.exists_drift_sub_linear_of_isUniformlyAlmostPeriodicDiffs`,
  `ODE.isUniformlyAlmostPeriodicDiffs_of_drift_sub_linear`: the Samoilenko–Perestyuk equivalence
  between uniformly almost periodic differences and linear drift plus almost periodic remainder.
* `ODE.shift_mem_Ioo_impulse`, `ODE.not_shift_mem_Ioo_impulse_single_gap`: repaired two-endpoint
  interval-shift lemma and explicit counterexample showing that controlling only one endpoint gap
  fails even for periodic-difference impulsive sequences.
* `ODE.summable_exp_neg_impulse`, `ODE.tsum_exp_neg_impulse_le`,
  `ODE.summable_integral_exp_neg_impulse`, `ODE.tsum_integral_exp_neg_impulse_le`: exponential
  decay series bounds over past impulse times and their symmetric `ε`-neighborhoods.
* Concrete witnesses: `ODE.isImpulsiveTimeSeq_intCast`,
  `ODE.isUniformlyAlmostPeriodicDiffs_intCast`, `ODE.altImpulseSeq`,
  `ODE.isImpulsiveTimeSeq_altImpulseSeq`, `ODE.isUniformlyAlmostPeriodicDiffs_altImpulseSeq`,
  `ODE.quasiperiodicImpulseSeq`, `ODE.isImpulsiveTimeSeq_quasiperiodicImpulseSeq`,
  `ODE.isUniformlyAlmostPeriodicDiffs_quasiperiodicImpulseSeq`,
  `ODE.isImpulsiveTimeSeq_add_arctan`, `ODE.not_isUniformlyAlmostPeriodicDiffs_add_arctan`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ODE

/-! ### Impulsive Time Sequences and Step Bounds -/

section ImpulsiveTimeSeq

/-- A bi-infinite sequence `t : ℤ → ℝ` is an impulsive time sequence if it is strictly increasing,
diverges to `+∞` and `-∞` at `±∞`, and has strictly positive infimum consecutive gap. -/
def IsImpulsiveTimeSeq (t : ℤ → ℝ) : Prop :=
  StrictMono t ∧ Tendsto t atTop atTop ∧ Tendsto t atBot atBot ∧
    0 < sInf (Set.range fun k : ℤ ↦ t (k + 1) - t k)

/-- Definitional unfolding of `ODE.IsImpulsiveTimeSeq`. -/
theorem isImpulsiveTimeSeq_def (t : ℤ → ℝ) :
    IsImpulsiveTimeSeq t =
      (StrictMono t ∧ Tendsto t atTop atTop ∧ Tendsto t atBot atBot ∧
        0 < sInf (Set.range fun k : ℤ ↦ t (k + 1) - t k)) :=
  rfl

@[grind =] theorem isImpulsiveTimeSeq_iff {t : ℤ → ℝ} :
    IsImpulsiveTimeSeq t ↔
      StrictMono t ∧ Tendsto t atTop atTop ∧ Tendsto t atBot atBot ∧
        0 < sInf (Set.range fun k : ℤ ↦ t (k + 1) - t k) :=
  Iff.rfl

/-- An impulsive time sequence is strictly increasing. -/
theorem IsImpulsiveTimeSeq.strictMono {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) :
    StrictMono t :=
  ht.1

/-- An impulsive time sequence diverges to `+∞` as `k → +∞`. -/
theorem IsImpulsiveTimeSeq.tendsto_atTop {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) :
    Tendsto t atTop atTop :=
  ht.2.1

/-- An impulsive time sequence diverges to `-∞` as `k → -∞`. -/
theorem IsImpulsiveTimeSeq.tendsto_atBot {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) :
    Tendsto t atBot atBot :=
  ht.2.2.1

/-- Infimum of the consecutive gaps `t (k + 1) - t k` of a sequence `t : ℤ → ℝ`. -/
noncomputable def impulseGapInf (t : ℤ → ℝ) : ℝ :=
  sInf (Set.range fun k : ℤ ↦ t (k + 1) - t k)

/-- Definitional unfolding of `ODE.impulseGapInf`. -/
theorem impulseGapInf_def (t : ℤ → ℝ) :
    impulseGapInf t = sInf (Set.range fun k : ℤ ↦ t (k + 1) - t k) :=
  rfl

/-- Supremum of the consecutive gaps `t (k + 1) - t k` of a sequence `t : ℤ → ℝ`. -/
noncomputable def impulseGapSup (t : ℤ → ℝ) : ℝ :=
  sSup (Set.range fun k : ℤ ↦ t (k + 1) - t k)

/-- Definitional unfolding of `ODE.impulseGapSup`. -/
theorem impulseGapSup_def (t : ℤ → ℝ) :
    impulseGapSup t = sSup (Set.range fun k : ℤ ↦ t (k + 1) - t k) :=
  rfl

private lemma bddBelow_gap_of_strictMono {t : ℤ → ℝ} (ht : StrictMono t) :
    BddBelow (Set.range fun k : ℤ ↦ t (k + 1) - t k) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact le_of_lt (sub_pos.mpr (ht (lt_add_one k)))

/-- The infimum consecutive gap of an impulsive time sequence is strictly positive. -/
theorem impulseGapInf_pos {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) :
    0 < impulseGapInf t :=
  ht.2.2.2

/-- Every consecutive gap of an impulsive time sequence is bounded below by `impulseGapInf t`. -/
theorem impulseGapInf_le {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) (k : ℤ) :
    impulseGapInf t ≤ t (k + 1) - t k :=
  csInf_le (bddBelow_gap_of_strictMono ht.strictMono) ⟨k, rfl⟩

/-- When the consecutive gaps are bounded above, every gap is bounded above by `impulseGapSup t`. -/
theorem le_impulseGapSup {t : ℤ → ℝ}
    (hb : BddAbove (Set.range fun k : ℤ ↦ t (k + 1) - t k)) (k : ℤ) :
    t (k + 1) - t k ≤ impulseGapSup t :=
  le_csSup hb ⟨k, rfl⟩

private lemma nat_mul_le_sub_of_step_le {t : ℤ → ℝ} {c : ℝ}
    (hstep : ∀ k : ℤ, c ≤ t (k + 1) - t k) (k : ℤ) (m : ℕ) :
    (m : ℝ) * c ≤ t (k + (m : ℤ)) - t k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hstep (k + (m : ℤ))
    have h2 : k + ((m + 1 : ℕ) : ℤ) = k + (m : ℤ) + 1 := by omega
    rw [h2]
    push_cast
    linarith

private lemma mul_le_sub_of_step_le {t : ℤ → ℝ} {c : ℝ}
    (hstep : ∀ k : ℤ, c ≤ t (k + 1) - t k) {k n : ℤ} (hkn : k ≤ n) :
    ((n : ℝ) - k) * c ≤ t n - t k := by
  have h := nat_mul_le_sub_of_step_le hstep k (n - k).toNat
  have h1 : k + ((n - k).toNat : ℤ) = n := by omega
  have h2 : (((n - k).toNat : ℕ) : ℝ) = (n : ℝ) - k := by
    have hz : ((n - k).toNat : ℤ) = n - k := Int.toNat_of_nonneg (by omega)
    exact_mod_cast hz
  rwa [h1, h2] at h

/-- Lower linear growth bound across `n - k` steps of an impulsive time sequence. -/
theorem mul_impulseGapInf_le_sub {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {k n : ℤ} (hkn : k ≤ n) :
    ((n : ℝ) - k) * impulseGapInf t ≤ t n - t k :=
  mul_le_sub_of_step_le (impulseGapInf_le ht) hkn

/-- Upper linear growth bound across `n - k` steps when consecutive gaps are bounded above. -/
theorem sub_le_mul_impulseGapSup {t : ℤ → ℝ}
    (hb : BddAbove (Set.range fun k : ℤ ↦ t (k + 1) - t k)) {k n : ℤ} (hkn : k ≤ n) :
    t n - t k ≤ ((n : ℝ) - k) * impulseGapSup t := by
  have hstep : ∀ j : ℤ, -impulseGapSup t ≤ (-t (j + 1)) - (-t j) := fun j ↦ by
    linarith [le_impulseGapSup hb j]
  have h := mul_le_sub_of_step_le (t := fun j ↦ -t j) hstep hkn
  linarith

/-- A sequence with a uniform strictly positive lower bound on consecutive gaps is an impulsive
time sequence. -/
theorem isImpulsiveTimeSeq_of_gap_lower_bound {t : ℤ → ℝ} {η : ℝ} (hη : 0 < η)
    (hgap : ∀ k : ℤ, η ≤ t (k + 1) - t k) :
    IsImpulsiveTimeSeq t := by
  have hmono : StrictMono t := by
    intro a b hab
    have h := mul_le_sub_of_step_le hgap (le_of_lt hab)
    have hpos : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (Int.cast_lt.mpr hab)
    linarith [mul_pos hpos hη]
  have htop : Tendsto t atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_gt ((b - t 0) / η)
    refine ⟨(M : ℤ), fun n hn ↦ ?_⟩
    have h0n : (0 : ℤ) ≤ n := le_trans (Int.natCast_nonneg M) hn
    have h1 := mul_le_sub_of_step_le hgap h0n
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : b - t 0 < (M : ℝ) * η := (div_lt_iff₀ hη).mp hM
    have h3 : (M : ℝ) * η ≤ (n : ℝ) * η := mul_le_mul_of_nonneg_right hMn hη.le
    simp only [Int.cast_zero, sub_zero] at h1
    linarith
  have hbot : Tendsto t atBot atBot := by
    rw [tendsto_atBot_atBot]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_gt ((t 0 - b) / η)
    refine ⟨-(M : ℤ), fun n hn ↦ ?_⟩
    have hn0 : n ≤ 0 := le_trans hn (neg_nonpos.mpr (Int.natCast_nonneg M))
    have h1 := mul_le_sub_of_step_le hgap hn0
    have hMn : (M : ℝ) ≤ -(n : ℝ) := by
      have : (M : ℤ) ≤ -n := by omega
      exact_mod_cast this
    have h2 : t 0 - b < (M : ℝ) * η := (div_lt_iff₀ hη).mp hM
    have h3 : (M : ℝ) * η ≤ (-(n : ℝ)) * η := mul_le_mul_of_nonneg_right hMn hη.le
    simp only [Int.cast_zero, zero_sub] at h1
    linarith
  have hinf : 0 < sInf (Set.range fun k : ℤ ↦ t (k + 1) - t k) := by
    refine lt_of_lt_of_le hη (le_csInf ⟨t 1 - t 0, 0, rfl⟩ ?_)
    rintro _ ⟨k, rfl⟩
    exact hgap k
  exact ⟨hmono, htop, hbot, hinf⟩

end ImpulsiveTimeSeq

/-! ### Unique Impulsive Interval Index -/

section ImpulseIndex

/-- Every real number `u` lies in a unique half-open impulsive interval `(t n, t (n + 1)]`. -/
theorem existsUnique_impulseIndex {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) (u : ℝ) :
    ∃! n : ℤ, t n < u ∧ u ≤ t (n + 1) := by
  classical
  obtain ⟨a, ha⟩ := (tendsto_atBot_atBot.mp ht.tendsto_atBot) (u - 1)
  obtain ⟨b, hb⟩ := (tendsto_atTop_atTop.mp ht.tendsto_atTop) u
  have hau : t a < u := lt_of_le_of_lt (ha a le_rfl) (by linarith)
  have hub : u ≤ t b := hb b le_rfl
  have hab : a < b := ht.strictMono.lt_iff_lt.mp (lt_of_lt_of_le hau hub)
  have hex : ∃ m : ℕ, u ≤ t (a + (m : ℤ)) :=
    ⟨(b - a).toNat, by rwa [show a + ((b - a).toNat : ℤ) = b by omega]⟩
  let m₀ := Nat.find hex
  have hm₀_spec : u ≤ t (a + (m₀ : ℤ)) := Nat.find_spec hex
  have hm₀_ne : m₀ ≠ 0 := by
    intro h0
    have : u ≤ t a := by simpa [h0] using hm₀_spec
    linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
  have hnot : ¬ u ≤ t (a + (r : ℤ)) := Nat.find_min hex (by omega)
  refine ⟨a + (r : ℤ), ⟨lt_of_not_ge hnot, ?_⟩, ?_⟩
  · simpa [hr, add_assoc] using hm₀_spec
  · intro n ⟨hnl, hnu⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : n + 1 ≤ a + (r : ℤ) := by omega
      have h2 : t (n + 1) ≤ t (a + (r : ℤ)) := ht.strictMono.monotone h1
      linarith [lt_of_not_ge hnot]
    · have h1 : a + (r : ℤ) + 1 ≤ n := by omega
      have h2 : t (a + (r : ℤ) + 1) ≤ t n := ht.strictMono.monotone h1
      have h3 : u ≤ t (a + (r : ℤ) + 1) := by simpa [hr, add_assoc] using hm₀_spec
      linarith

/-- Unique index `n : ℤ` such that `t n < u ≤ t (n + 1)` for an impulsive time sequence `t`
(defaulting to `0` if `t` is not an impulsive time sequence). -/
noncomputable def impulseIndex (t : ℤ → ℝ) (u : ℝ) : ℤ :=
  @dite _ (IsImpulsiveTimeSeq t) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_impulseIndex h u).exists) (fun _ ↦ 0)

/-- Specification of `ODE.impulseIndex`: `t (impulseIndex t u) < u ≤ t (impulseIndex t u + 1)`. -/
theorem impulseIndex_spec {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) (u : ℝ) :
    t (impulseIndex t u) < u ∧ u ≤ t (impulseIndex t u + 1) := by
  rw [impulseIndex, dite_eq_left_of_eq_true (eq_true ht)]
  exact Classical.choose_spec (existsUnique_impulseIndex ht u).exists

/-- Strict lower endpoint inequality `t (impulseIndex t u) < u`. -/
theorem t_impulseIndex_lt {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) (u : ℝ) :
    t (impulseIndex t u) < u :=
  (impulseIndex_spec ht u).1

/-- Upper endpoint inequality `u ≤ t (impulseIndex t u + 1)`. -/
theorem le_t_impulseIndex_succ {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) (u : ℝ) :
    u ≤ t (impulseIndex t u + 1) :=
  (impulseIndex_spec ht u).2

/-- Characterization of `ODE.impulseIndex` by the unique half-open interval `(t n, t (n + 1)]`. -/
theorem impulseIndex_eq_iff {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) {u : ℝ} {n : ℤ} :
    impulseIndex t u = n ↔ t n < u ∧ u ≤ t (n + 1) := by
  constructor
  · rintro rfl
    exact impulseIndex_spec ht u
  · intro hn
    exact (existsUnique_impulseIndex ht u).unique (impulseIndex_spec ht u) hn

/-- At an impulse point `t k`, the interval index is `k - 1` since `t (k - 1) < t k ≤ t k`. -/
@[simp] theorem impulseIndex_t_eq {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) (k : ℤ) :
    impulseIndex t (t k) = k - 1 := by
  rw [impulseIndex_eq_iff ht]
  exact ⟨ht.strictMono (by omega), by simp⟩

/-- The impulsive interval index is monotone in `u`. -/
theorem impulseIndex_mono {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) :
    Monotone (impulseIndex t) := by
  intro u v huv
  by_contra hnot
  have hlt : impulseIndex t v + 1 ≤ impulseIndex t u := by omega
  have h1 : t (impulseIndex t v + 1) ≤ t (impulseIndex t u) := ht.strictMono.monotone hlt
  linarith [le_t_impulseIndex_succ ht v, t_impulseIndex_lt ht u]

/-- Membership `u ∈ Set.Ioc (t n) (t (n + 1))` determines `impulseIndex t u = n`. -/
theorem impulseIndex_of_Ioc {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) {u : ℝ} {n : ℤ}
    (hu : u ∈ Set.Ioc (t n) (t (n + 1))) :
    impulseIndex t u = n :=
  (impulseIndex_eq_iff ht).mpr hu

end ImpulseIndex

/-! ### Uniformly Almost Periodic Difference Families and Linear Drift -/

section UniformlyAlmostPeriodicDiffs

/-- The family of difference sequences `{k ↦ t (k + j) - t k}_{j ∈ ℤ}` is uniformly almost
periodic: for every `ε > 0`, there is a syndeticity length `N > 0` such that every integer
interval `[a, a + N]` contains a common `ε`-almost period `q` for all `j` and `k`. -/
def IsUniformlyAlmostPeriodicDiffs (t : ℤ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ q ∈ Set.Icc a (a + N),
    ∀ j k : ℤ, |(t (k + q + j) - t (k + q)) - (t (k + j) - t k)| ≤ ε

/-- Definitional unfolding of `ODE.IsUniformlyAlmostPeriodicDiffs`. -/
theorem isUniformlyAlmostPeriodicDiffs_def (t : ℤ → ℝ) :
    IsUniformlyAlmostPeriodicDiffs t =
      (∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ q ∈ Set.Icc a (a + N),
        ∀ j k : ℤ, |(t (k + q + j) - t (k + q)) - (t (k + j) - t k)| ≤ ε) :=
  rfl

@[simp, grind =] theorem isUniformlyAlmostPeriodicDiffs_iff {t : ℤ → ℝ} :
    IsUniformlyAlmostPeriodicDiffs t ↔
      ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ q ∈ Set.Icc a (a + N),
        ∀ j k : ℤ, |(t (k + q + j) - t (k + q)) - (t (k + j) - t k)| ≤ ε :=
  Iff.rfl

/-- Strict-inequality characterization of `ODE.IsUniformlyAlmostPeriodicDiffs`. -/
theorem isUniformlyAlmostPeriodicDiffs_iff_lt {t : ℤ → ℝ} :
    IsUniformlyAlmostPeriodicDiffs t ↔
      ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ q ∈ Set.Icc a (a + N),
        ∀ j k : ℤ, |(t (k + q + j) - t (k + q)) - (t (k + j) - t k)| < ε := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN, hq⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, hN, fun a ↦ ?_⟩
    obtain ⟨q, hqmem, hqb⟩ := hq a
    exact ⟨q, hqmem, fun j k ↦ lt_of_le_of_lt (hqb j k) (half_lt_self hε)⟩
  · intro h ε hε
    obtain ⟨N, hN, hq⟩ := h ε hε
    refine ⟨N, hN, fun a ↦ ?_⟩
    obtain ⟨q, hqmem, hqb⟩ := hq a
    exact ⟨q, hqmem, fun j k ↦ le_of_lt (hqb j k)⟩

/-- Uniformly almost periodic differences of an impulsive time sequence have bounded consecutive
gaps. -/
theorem IsImpulsiveTimeSeq.bddAbove_gap_of_isUniformlyAlmostPeriodicDiffs
    {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    (huap : IsUniformlyAlmostPeriodicDiffs t) :
    BddAbove (Set.range fun k : ℤ ↦ t (k + 1) - t k) := by
  obtain ⟨N, _, hq⟩ := huap 1 zero_lt_one
  refine ⟨t ((N : ℤ) + 1) - t 0 + 1, ?_⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨q, ⟨hqa, hqb⟩, hdiff⟩ := hq (-k)
  have hm0 : (0 : ℤ) ≤ k + q := by omega
  have hmN : k + q + 1 ≤ (N : ℤ) + 1 := by omega
  have h1 : t 0 ≤ t (k + q) := ht.strictMono.monotone hm0
  have h2 : t (k + q + 1) ≤ t ((N : ℤ) + 1) := ht.strictMono.monotone hmN
  have h3 := (abs_le.mp (hdiff 1 k)).1
  linarith

private lemma sum_range_shift_sub (t : ℤ → ℝ) (p L : ℕ) :
    ∑ m ∈ Finset.range L, (t ((m : ℤ) + (p : ℤ)) - t (m : ℤ)) =
      ∑ r ∈ Finset.range p, (t ((L : ℤ) + (r : ℤ)) - t (r : ℤ)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hsplit :
        ∑ m ∈ Finset.range L, (t ((m : ℤ) + ((p + 1 : ℕ) : ℤ)) - t (m : ℤ)) =
          ∑ m ∈ Finset.range L,
            ((t ((m : ℤ) + (p : ℤ) + 1) - t ((m : ℤ) + (p : ℤ))) +
              (t ((m : ℤ) + (p : ℤ)) - t (m : ℤ))) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have : (m : ℤ) + ((p + 1 : ℕ) : ℤ) = (m : ℤ) + (p : ℤ) + 1 := by omega
      rw [this]
      ring
    rw [hsplit, Finset.sum_add_distrib, ih, Finset.sum_range_succ, add_comm]
    congr 1
    have htel := Finset.sum_range_sub (fun m : ℕ ↦ t ((m : ℤ) + (p : ℤ))) L
    simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using htel

private lemma quasimorphism_mul_bound {f : ℤ → ℝ} {M : ℝ}
    (hf0 : f 0 = 0) (hadd : ∀ a b : ℤ, |f (a + b) - f a - f b| ≤ M)
    (m : ℕ) (a : ℤ) :
    |f ((m : ℤ) * a) - (m : ℝ) * f a| ≤ (m : ℝ) * M := by
  induction m with
  | zero => simp [hf0]
  | succ m ih =>
    have h1 : (((m + 1 : ℕ) : ℤ)) * a = (m : ℤ) * a + a := by push_cast; ring
    have h2 : f ((m : ℤ) * a + a) - ((m + 1 : ℕ) : ℝ) * f a =
        (f ((m : ℤ) * a + a) - f ((m : ℤ) * a) - f a) +
          (f ((m : ℤ) * a) - (m : ℝ) * f a) := by
      push_cast; ring
    rw [h1, h2]
    calc
      |(f ((m : ℤ) * a + a) - f ((m : ℤ) * a) - f a) +
          (f ((m : ℤ) * a) - (m : ℝ) * f a)|
          ≤ |f ((m : ℤ) * a + a) - f ((m : ℤ) * a) - f a| +
            |f ((m : ℤ) * a) - (m : ℝ) * f a| := abs_add_le _ _
      _ ≤ M + (m : ℝ) * M := add_le_add (hadd ((m : ℤ) * a) a) ih
      _ = ((m + 1 : ℕ) : ℝ) * M := by push_cast; ring

private lemma tendsto_shift_div_of_tendsto_div {t : ℤ → ℝ} {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (t (n : ℤ) - t 0) / (n : ℝ)) atTop (𝓝 c)) (r : ℕ) :
    Tendsto (fun L : ℕ ↦ (t ((L : ℤ) + (r : ℤ)) - t (r : ℤ)) / (L : ℝ)) atTop (𝓝 c) := by
  have h1 : Tendsto (fun L : ℕ ↦ (t ((L + r : ℕ) : ℤ) - t 0) / ((L + r : ℕ) : ℝ))
      atTop (𝓝 c) :=
    hc.comp (tendsto_add_atTop_nat r)
  have h2 : Tendsto (fun L : ℕ ↦ (1 : ℝ) + (r : ℝ) / (L : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have h3 : Tendsto (fun L : ℕ ↦ (t (r : ℤ) - t 0) / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcomb : Tendsto
      (fun L : ℕ ↦ ((1 : ℝ) + (r : ℝ) / (L : ℝ)) *
        ((t ((L + r : ℕ) : ℤ) - t 0) / ((L + r : ℕ) : ℝ)) -
          (t (r : ℤ) - t 0) / (L : ℝ))
      atTop (𝓝 ((1 + 0) * c - 0)) :=
    (h2.mul h1).sub h3
  rw [add_zero, one_mul, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLrpos : (0 : ℝ) < ((L + r : ℕ) : ℝ) := by positivity
  have hcast : ((L + r : ℕ) : ℤ) = (L : ℤ) + (r : ℤ) := by omega
  rw [hcast]
  have hLr : ((L + r : ℕ) : ℝ) = (L : ℝ) + (r : ℝ) := by push_cast; ring
  rw [hLr]
  field_simp [hLpos.ne', (by linarith [hLrpos] : (L : ℝ) + (r : ℝ) ≠ 0)]
  ring

private lemma tendsto_sum_range_div {t : ℤ → ℝ} {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (t (n : ℤ) - t 0) / (n : ℝ)) atTop (𝓝 c)) (p : ℕ) :
    Tendsto (fun L : ℕ ↦ ∑ r ∈ Finset.range p, (t ((L : ℤ) + (r : ℤ)) - t (r : ℤ)) / (L : ℝ))
      atTop (𝓝 ((p : ℝ) * c)) := by
  induction p with
  | zero =>
    simp
  | succ p ih =>
    have hadd := ih.add (tendsto_shift_div_of_tendsto_div hc p)
    have hval : (p : ℝ) * c + c = ((p + 1 : ℕ) : ℝ) * c := by push_cast; ring
    rw [hval] at hadd
    exact hadd.congr fun L ↦ (Finset.sum_range_succ _ p).symm

private lemma abs_sub_drift_le_of_nat_period {t : ℤ → ℝ} {c ε : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (t (n : ℤ) - t 0) / (n : ℝ)) atTop (𝓝 c))
    {p : ℕ} (hp : ∀ j k : ℤ, |(t (k + (p : ℤ) + j) - t (k + (p : ℤ))) - (t (k + j) - t k)| ≤ ε)
    (k : ℤ) :
    |(t (k + (p : ℤ)) - t k) - c * (p : ℝ)| ≤ ε := by
  have hlim : Tendsto
      (fun L : ℕ ↦ (∑ m ∈ Finset.range L, (t ((m : ℤ) + (p : ℤ)) - t (m : ℤ))) / (L : ℝ))
      atTop (𝓝 ((p : ℝ) * c)) := by
    refine (tendsto_sum_range_div hc p).congr fun L ↦ ?_
    rw [sum_range_shift_sub, Finset.sum_div]
  have hlim_abs : Tendsto
      (fun L : ℕ ↦
        |(∑ m ∈ Finset.range L, (t ((m : ℤ) + (p : ℤ)) - t (m : ℤ))) / (L : ℝ) -
          (t (k + (p : ℤ)) - t k)|)
      atTop (𝓝 |(p : ℝ) * c - (t (k + (p : ℤ)) - t k)|) :=
    (hlim.sub tendsto_const_nhds).abs
  have hle : |(p : ℝ) * c - (t (k + (p : ℤ)) - t k)| ≤ ε := by
    refine le_of_tendsto hlim_abs ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hrew : (∑ m ∈ Finset.range L, (t ((m : ℤ) + (p : ℤ)) - t (m : ℤ))) / (L : ℝ) -
        (t (k + (p : ℤ)) - t k) =
        (∑ m ∈ Finset.range L,
          ((t ((m : ℤ) + (p : ℤ)) - t (m : ℤ)) - (t (k + (p : ℤ)) - t k))) / (L : ℝ) := by
      rw [Finset.sum_sub_distrib (g := fun _ ↦ t (k + (p : ℤ)) - t k), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hLpos.ne']
    rw [hrew, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
    calc
      |∑ m ∈ Finset.range L,
          ((t ((m : ℤ) + (p : ℤ)) - t (m : ℤ)) - (t (k + (p : ℤ)) - t k))|
          ≤ ∑ m ∈ Finset.range L,
            |(t ((m : ℤ) + (p : ℤ)) - t (m : ℤ)) - (t (k + (p : ℤ)) - t k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range L, ε := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hspec := hp ((m : ℤ) - k) k
        have heq : (t ((m : ℤ) + (p : ℤ)) - t (m : ℤ)) - (t (k + (p : ℤ)) - t k) =
            (t (k + (p : ℤ) + ((m : ℤ) - k)) - t (k + (p : ℤ))) -
              (t (k + ((m : ℤ) - k)) - t k) := by
          have ha : k + (p : ℤ) + ((m : ℤ) - k) = (m : ℤ) + (p : ℤ) := by omega
          have hb : k + ((m : ℤ) - k) = (m : ℤ) := by omega
          rw [ha, hb]
          ring
        rwa [heq]
      _ = ε * (L : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  rw [abs_sub_comm, mul_comm] at hle
  exact hle

private lemma cauchySeq_quasimorphism_div {f : ℤ → ℝ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hf0 : f 0 = 0) (hadd : ∀ a b : ℤ, |f (a + b) - f a - f b| ≤ M) :
    CauchySeq (fun n : ℕ ↦ f (n : ℤ) / (n : ℝ)) := by
  have hmul := quasimorphism_mul_bound hf0 hadd
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max K 1, fun m hm n hn ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast le_trans (le_max_right K 1) hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_trans (le_max_right K 1) hn
  have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hm_pos hn_pos
  have hdiv : ∀ (a b : ℕ) (ha : (0 : ℝ) < (a : ℝ)) (hb : (0 : ℝ) < (b : ℝ)),
      |f ((a : ℤ) * (b : ℤ)) / ((a : ℝ) * (b : ℝ)) - f (b : ℤ) / (b : ℝ)| ≤ M / (b : ℝ) := by
    intro a b ha hb
    have hab : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos ha hb
    have heq : f ((a : ℤ) * (b : ℤ)) / ((a : ℝ) * (b : ℝ)) - f (b : ℤ) / (b : ℝ) =
        (f ((a : ℤ) * (b : ℤ)) - (a : ℝ) * f (b : ℤ)) / ((a : ℝ) * (b : ℝ)) := by
      field_simp [ha.ne', hb.ne']
    rw [heq, abs_div, abs_of_pos hab, div_le_div_iff₀ hab hb]
    calc
      |f ((a : ℤ) * (b : ℤ)) - (a : ℝ) * f (b : ℤ)| * (b : ℝ)
          ≤ ((a : ℝ) * M) * (b : ℝ) := mul_le_mul_of_nonneg_right (hmul a (b : ℤ)) hb.le
      _ = M * ((a : ℝ) * (b : ℝ)) := by ring
  have h1 := hdiv m n hm_pos hn_pos
  have h2 : |f ((m : ℤ) * (n : ℤ)) / ((m : ℝ) * (n : ℝ)) - f (m : ℤ) / (m : ℝ)| ≤ M / (m : ℝ) := by
    simpa [mul_comm] using hdiv n m hn_pos hm_pos
  have hKlt : 2 * M < ε * (max K 1 : ℝ) := by
    have hK' : (K : ℝ) ≤ (max K 1 : ℝ) := by exact_mod_cast le_max_left K 1
    linarith [(div_lt_iff₀ hε).mp hK, mul_le_mul_of_nonneg_right hK' hε.le]
  have hMdivm : M / (m : ℝ) ≤ M / (max K 1 : ℝ) :=
    div_le_div_of_nonneg_left hM_nn (by positivity) (by exact_mod_cast hm)
  have hMdivn : M / (n : ℝ) ≤ M / (max K 1 : ℝ) :=
    div_le_div_of_nonneg_left hM_nn (by positivity) (by exact_mod_cast hn)
  rw [Real.dist_eq]
  calc
    |f (m : ℤ) / (m : ℝ) - f (n : ℤ) / (n : ℝ)|
        = |(f ((m : ℤ) * (n : ℤ)) / ((m : ℝ) * (n : ℝ)) - f (n : ℤ) / (n : ℝ)) -
            (f ((m : ℤ) * (n : ℤ)) / ((m : ℝ) * (n : ℝ)) - f (m : ℤ) / (m : ℝ))| := by ring_nf
    _ ≤ |f ((m : ℤ) * (n : ℤ)) / ((m : ℝ) * (n : ℝ)) - f (n : ℤ) / (n : ℝ)| +
        |f ((m : ℤ) * (n : ℤ)) / ((m : ℝ) * (n : ℝ)) - f (m : ℤ) / (m : ℝ)| := abs_sub _ _
    _ ≤ M / (n : ℝ) + M / (m : ℝ) := add_le_add h1 h2
    _ ≤ M / (max K 1 : ℝ) + M / (max K 1 : ℝ) := add_le_add hMdivn hMdivm
    _ = 2 * M / (max K 1 : ℝ) := by ring
    _ < ε := (div_lt_iff₀ (by positivity)).mpr hKlt

/-- **Samoilenko–Perestyuk drift decomposition**: if an impulsive time sequence has uniformly
almost periodic differences, there exists a drift rate `c ∈ [impulseGapInf t, impulseGapSup t]`
(with `0 < c`) such that `k ↦ t k - c * k` is almost periodic. -/
theorem IsImpulsiveTimeSeq.exists_drift_sub_linear_of_isUniformlyAlmostPeriodicDiffs
    {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    (huap : IsUniformlyAlmostPeriodicDiffs t) :
    ∃ c : ℝ, 0 < c ∧ impulseGapInf t ≤ c ∧ c ≤ impulseGapSup t ∧
      ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ q ∈ Set.Icc a (a + N),
        ∀ k : ℤ, |(t (k + q) - c * (k + q : ℝ)) - (t k - c * (k : ℝ))| ≤ ε := by
  have hb := ht.bddAbove_gap_of_isUniformlyAlmostPeriodicDiffs huap
  set η := impulseGapInf t
  set ηBar := impulseGapSup t
  have hη_le_ηBar : η ≤ ηBar := le_trans (impulseGapInf_le ht 0) (le_impulseGapSup hb 0)
  obtain ⟨N₀, _, hq₀⟩ := huap 1 zero_lt_one
  set f : ℤ → ℝ := fun j ↦ t j - t 0
  set M : ℝ := 1 + (N₀ : ℝ) * (ηBar - η)
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ (N₀ : ℝ) * (ηBar - η) := mul_nonneg (Nat.cast_nonneg N₀) (sub_nonneg.mpr hη_le_ηBar)
    linarith
  have hquasi : ∀ k j : ℤ, |(t (k + j) - t k) - f j| ≤ M := by
    intro k j
    obtain ⟨q, ⟨hqa, hqb⟩, hdiff⟩ := hq₀ (-k)
    set r : ℤ := k + q
    have hr0 : 0 ≤ r := by omega
    have hrN : r ≤ (N₀ : ℤ) := by omega
    have hstep1 : |(t (k + j) - t k) - (t (r + j) - t r)| ≤ 1 := by
      rw [abs_sub_comm]
      exact hdiff j k
    have hlow1 := mul_impulseGapInf_le_sub ht (k := j) (n := r + j) (by omega)
    have hup1 := sub_le_mul_impulseGapSup hb (k := j) (n := r + j) (by omega)
    have hlow2 := mul_impulseGapInf_le_sub ht (k := 0) (n := r) hr0
    have hup2 := sub_le_mul_impulseGapSup hb (k := 0) (n := r) hr0
    have hcast1 : ((r + j : ℤ) : ℝ) - (j : ℝ) = (r : ℝ) := by push_cast; ring
    have hcast2 : (r : ℝ) - ((0 : ℤ) : ℝ) = (r : ℝ) := by simp
    rw [hcast1] at hlow1 hup1
    rw [hcast2] at hlow2 hup2
    have hstep2 : |(t (r + j) - t r) - f j| ≤ (N₀ : ℝ) * (ηBar - η) := by
      have heq : (t (r + j) - t r) - f j = (t (r + j) - t j) - (t r - t 0) := by
        simp only [f]; ring
      rw [heq, abs_le]
      have hrN' : (r : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hrN
      have hprod : (r : ℝ) * (ηBar - η) ≤ (N₀ : ℝ) * (ηBar - η) :=
        mul_le_mul_of_nonneg_right hrN' (sub_nonneg.mpr hη_le_ηBar)
      constructor <;> linarith
    calc
      |(t (k + j) - t k) - f j|
          = |((t (k + j) - t k) - (t (r + j) - t r)) + ((t (r + j) - t r) - f j)| := by ring_nf
      _ ≤ |(t (k + j) - t k) - (t (r + j) - t r)| + |(t (r + j) - t r) - f j| := abs_add_le _ _
      _ ≤ 1 + (N₀ : ℝ) * (ηBar - η) := add_le_add hstep1 hstep2
  have hadd : ∀ a b : ℤ, |f (a + b) - f a - f b| ≤ M := fun a b ↦ by
    have heq : f (a + b) - f a - f b = (t (a + b) - t a) - f b := by simp only [f]; ring
    rw [heq]
    exact hquasi a b
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_quasimorphism_div hM_nn (by simp [f]) hadd)
  have hη_le_c : η ≤ c := by
    refine ge_of_tendsto hc ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlow := mul_impulseGapInf_le_sub ht (k := 0) (n := (n : ℤ)) (Int.natCast_nonneg n)
    simp only [Int.cast_zero, sub_zero, Int.cast_natCast] at hlow
    exact (le_div_iff₀ hn_pos).mpr (by linarith)
  have hc_le_ηBar : c ≤ ηBar := by
    refine le_of_tendsto hc ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hup := sub_le_mul_impulseGapSup hb (k := 0) (n := (n : ℤ)) (Int.natCast_nonneg n)
    simp only [Int.cast_zero, sub_zero, Int.cast_natCast] at hup
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  refine ⟨c, lt_of_lt_of_le (impulseGapInf_pos ht) hη_le_c, hη_le_c, hc_le_ηBar, ?_⟩
  intro ε hε
  obtain ⟨N, hN, hq⟩ := huap ε hε
  refine ⟨N, hN, fun a ↦ ?_⟩
  obtain ⟨q, hqmem, hqdiff⟩ := hq a
  refine ⟨q, hqmem, fun k ↦ ?_⟩
  have heq_goal : (t (k + q) - c * (k + q : ℝ)) - (t k - c * (k : ℝ)) =
      (t (k + q) - t k) - c * (q : ℝ) := by ring
  rw [heq_goal]
  rcases le_or_gt 0 q with hq0 | hq0
  · have hqnat : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
    have hqcast : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast hqnat
    rw [← hqcast]
    have hnat := abs_sub_drift_le_of_nat_period hc (p := q.toNat) (by simpa [hqnat] using hqdiff) k
    simpa [hqnat] using hnat
  · set p : ℕ := (-q).toNat
    have hp : (p : ℤ) = -q := Int.toNat_of_nonneg (by omega)
    have hpcast : (p : ℝ) = -(q : ℝ) := by exact_mod_cast hp
    have hneg_diff :
        ∀ j m : ℤ, |(t (m + (p : ℤ) + j) - t (m + (p : ℤ))) - (t (m + j) - t m)| ≤ ε := by
      intro j m
      have hspec := hqdiff j (m + (p : ℤ))
      have h1 : m + (p : ℤ) + q = m := by omega
      rw [h1, abs_sub_comm] at hspec
      exact hspec
    have hnat := abs_sub_drift_le_of_nat_period hc hneg_diff (k + q)
    have h1 : k + q + (p : ℤ) = k := by omega
    rw [h1, hpcast] at hnat
    have h2 : (t k - t (k + q)) - c * -(q : ℝ) = -((t (k + q) - t k) - c * (q : ℝ)) := by ring
    rwa [h2, abs_neg] at hnat

/-- Converse of the Samoilenko–Perestyuk decomposition: if `k ↦ t k - c * k` is almost periodic
for some `c : ℝ`, then the difference family of `t` is uniformly almost periodic. -/
theorem isUniformlyAlmostPeriodicDiffs_of_drift_sub_linear {t : ℤ → ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ q ∈ Set.Icc a (a + N),
      ∀ k : ℤ, |(t (k + q) - c * (k + q : ℝ)) - (t k - c * (k : ℝ))| ≤ ε) :
    IsUniformlyAlmostPeriodicDiffs t := by
  intro ε hε
  obtain ⟨N, hN, hq⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, hN, fun a ↦ ?_⟩
  obtain ⟨q, hqmem, hqb⟩ := hq a
  refine ⟨q, hqmem, fun j k ↦ ?_⟩
  have h1 := hqb (k + j)
  have h2 := hqb k
  have heq : (t (k + q + j) - t (k + q)) - (t (k + j) - t k) =
      ((t (k + j + q) - c * ((k + j : ℤ) + q : ℝ)) - (t (k + j) - c * ((k + j : ℤ) : ℝ))) -
        ((t (k + q) - c * (k + q : ℝ)) - (t k - c * (k : ℝ))) := by
    have : k + q + j = k + j + q := by omega
    rw [this]
    push_cast
    ring
  rw [heq]
  calc
    |((t (k + j + q) - c * ((k + j : ℤ) + q : ℝ)) - (t (k + j) - c * ((k + j : ℤ) : ℝ))) -
        ((t (k + q) - c * (k + q : ℝ)) - (t k - c * (k : ℝ)))|
        ≤ |(t (k + j + q) - c * ((k + j : ℤ) + q : ℝ)) - (t (k + j) - c * ((k + j : ℤ) : ℝ))| +
          |(t (k + q) - c * (k + q : ℝ)) - (t k - c * (k : ℝ))| := abs_sub _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (by simpa [Int.cast_add] using h1) h2
    _ = ε := add_halves ε

end UniformlyAlmostPeriodicDiffs

/-! ### Repaired Interval-Shift Lemma -/

section ShiftInterval

/-- **Repaired interval-shift lemma**: if `u ∈ (t (k - 1), t k)` stays at distance strictly
greater than `ε` from all impulse points and both endpoint differences `t (k + p) - t k` and
`t (k - 1 + p) - t (k - 1)` lie within `ε₁ < ε` of `ω`, then `u + ω ∈ (t (k + p - 1), t (k + p))`.
-/
theorem shift_mem_Ioo_impulse {t : ℤ → ℝ} {ε ε₁ ω u : ℝ} {k p : ℤ}
    (hε : ε₁ < ε)
    (hk : |(t (k + p) - t k) - ω| < ε₁)
    (hk1 : |(t (k - 1 + p) - t (k - 1)) - ω| < ε₁)
    (hsep : ∀ i : ℤ, ε < |u - t i|)
    (hu : t (k - 1) < u ∧ u < t k) :
    t (k + p - 1) < u + ω ∧ u + ω < t (k + p) := by
  have hsep_left : ε < u - t (k - 1) := by
    have h := hsep (k - 1)
    rwa [abs_of_pos (sub_pos.mpr hu.1)] at h
  have hsep_right : ε < t k - u := by
    have h := hsep k
    rwa [abs_of_neg (sub_neg.mpr hu.2), neg_sub] at h
  have hidx : k - 1 + p = k + p - 1 := by omega
  rw [hidx] at hk1
  have h1 := (abs_lt.mp hk1).2
  have h2 := (abs_lt.mp hk).1
  exact ⟨by linarith, by linarith⟩

end ShiftInterval

/-! ### Exponential Impulse-Kernel Series Bounds -/

section ExponentialImpulseSums

private lemma exp_neg_impulse_summable_and_le {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {α : ℝ} (hα : 0 < α) (u : ℝ) :
    Summable (fun k : ℤ ↦ if t k < u then Real.exp (-α * (u - t k)) else 0) ∧
      (∑' k : ℤ, if t k < u then Real.exp (-α * (u - t k)) else 0) ≤
        1 / (1 - Real.exp (-α * impulseGapInf t)) := by
  set n : ℤ := impulseIndex t u
  set η : ℝ := impulseGapInf t
  set r : ℝ := Real.exp (-α * η)
  set f : ℤ → ℝ := fun k ↦ if t k < u then Real.exp (-α * (u - t k)) else 0
  set φ : ℕ → ℤ := fun m ↦ n - (m : ℤ)
  have hη : 0 < η := impulseGapInf_pos ht
  have hr_nn : 0 ≤ r := Real.exp_nonneg _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ by
    dsimp only [φ] at h
    omega
  have hsupp : ∀ k : ℤ, k ∉ Set.range φ → f k = 0 := by
    intro k hk
    have hgt : n < k := by
      by_contra hle
      push Not at hle
      exact hk ⟨(n - k).toNat, by dsimp only [φ]; omega⟩
    have hnot : ¬ t k < u := by
      have h1 : n + 1 ≤ k := by omega
      have h2 : t (n + 1) ≤ t k := ht.strictMono.monotone h1
      linarith [le_t_impulseIndex_succ ht u]
    simp [f, hnot]
  have hsupp_sub : Function.support f ⊆ Set.range φ := fun k hk ↦ by
    by_contra hnot
    exact hk (hsupp k hnot)
  have hdom : ∀ m : ℕ, f (φ m) ≤ r ^ m := by
    intro m
    have hle : φ m ≤ n := by dsimp only [φ]; omega
    have hlt : t (φ m) < u := lt_of_le_of_lt (ht.strictMono.monotone hle) (t_impulseIndex_lt ht u)
    have hgap := mul_impulseGapInf_le_sub ht hle
    have hcast : (n : ℝ) - ((φ m : ℤ) : ℝ) = (m : ℝ) := by
      dsimp only [φ]
      push_cast
      ring
    rw [hcast] at hgap
    have hu_sub : (m : ℝ) * η ≤ u - t (φ m) := by linarith [t_impulseIndex_lt ht u]
    have hexp_pow : r ^ m = Real.exp (-α * ((m : ℝ) * η)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hf_eq : f (φ m) = Real.exp (-α * (u - t (φ m))) :=
      ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
    rw [hf_eq, hexp_pow]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hf_nn : ∀ m : ℕ, 0 ≤ f (φ m) := fun m ↦ by
    dsimp only [f]
    split_ifs
    · exact Real.exp_nonneg _
    · exact le_rfl
  have hgeom : Summable (fun m : ℕ ↦ r ^ m) := summable_geometric_of_lt_one hr_nn hr_lt
  have hsum_comp : Summable (f ∘ φ) := Summable.of_nonneg_of_le hf_nn hdom hgeom
  have hsum : Summable f := (hφ_inj.summable_iff hsupp).mp hsum_comp
  refine ⟨hsum, ?_⟩
  have htsum_eq : ∑' m : ℕ, f (φ m) = ∑' k : ℤ, f k := hφ_inj.tsum_eq hsupp_sub
  rw [← htsum_eq]
  calc
    ∑' m : ℕ, f (φ m) ≤ ∑' m : ℕ, r ^ m := hsum_comp.tsum_le_tsum hdom hgeom
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr_nn hr_lt
    _ = 1 / (1 - r) := one_div (1 - r) |>.symm

/-- Summability of the exponentially weighted sum over past impulse times `t k < u`. -/
theorem summable_exp_neg_impulse {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {α : ℝ} (hα : 0 < α) (u : ℝ) :
    Summable fun k : ℤ ↦ if t k < u then Real.exp (-α * (u - t k)) else 0 :=
  (exp_neg_impulse_summable_and_le ht hα u).1

/-- Geometric-series upper bound for the exponentially weighted sum over past impulse times. -/
theorem tsum_exp_neg_impulse_le {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {α : ℝ} (hα : 0 < α) (u : ℝ) :
    (∑' k : ℤ, if t k < u then Real.exp (-α * (u - t k)) else 0) ≤
      1 / (1 - Real.exp (-α * impulseGapInf t)) :=
  (exp_neg_impulse_summable_and_le ht hα u).2

private lemma integral_exp_neg_impulse_eq (α u a ε : ℝ) :
    (∫ s in (a - ε)..(a + ε), Real.exp (-α * (u - s))) =
      Real.exp (-α * (u - a)) * ∫ r in (-ε)..ε, Real.exp (α * r) := by
  have hcomp :
      (∫ s in (a - ε)..(a + ε), Real.exp (-α * (u - s))) =
        ∫ r in (-ε)..ε, Real.exp (-α * (u - (r + a))) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun s : ℝ ↦ Real.exp (-α * (u - s))) a (a := -ε) (b := ε)
    simpa [sub_eq_add_neg, add_comm] using h.symm
  rw [hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Summability of the exponentially weighted integrals over `ε`-neighborhoods of past impulse
times `t k < u`. -/
theorem summable_integral_exp_neg_impulse {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {α : ℝ} (hα : 0 < α) (ε u : ℝ) :
    Summable fun k : ℤ ↦
      if t k < u then ∫ s in (t k - ε)..(t k + ε), Real.exp (-α * (u - s)) else 0 := by
  have hbase := (summable_exp_neg_impulse ht hα u).mul_right (∫ r in (-ε)..ε, Real.exp (α * r))
  refine hbase.congr fun k ↦ ?_
  split_ifs
  · exact (integral_exp_neg_impulse_eq α u (t k) ε).symm
  · simp

/-- Upper bound for the sum of exponentially weighted integrals over `ε`-neighborhoods of past
impulse times when `0 < ε < impulseGapInf t / 2`. -/
theorem tsum_integral_exp_neg_impulse_le {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hε_lt : ε < impulseGapInf t / 2) (u : ℝ) :
    (∑' k : ℤ, if t k < u then ∫ s in (t k - ε)..(t k + ε), Real.exp (-α * (u - s)) else 0) ≤
      2 * Real.exp (α * impulseGapInf t / 2) * ε / (1 - Real.exp (-α * impulseGapInf t)) := by
  set C : ℝ := ∫ r in (-ε)..ε, Real.exp (α * r)
  have hC_nn : 0 ≤ C :=
    intervalIntegral.integral_nonneg (by linarith) fun r _ ↦ Real.exp_nonneg _
  have hC_le : C ≤ 2 * Real.exp (α * impulseGapInf t / 2) * ε := by
    have hcont : Continuous (fun r : ℝ ↦ Real.exp (α * r)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := -ε) (b := ε) (by linarith)
      (hcont.intervalIntegrable _ _) intervalIntegrable_const
      (f := fun r : ℝ ↦ Real.exp (α * r))
      (g := fun _ ↦ Real.exp (α * impulseGapInf t / 2))
      (fun r hr ↦ Real.exp_le_exp.mpr (by nlinarith [hr.2]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hfact :
      (∑' k : ℤ, if t k < u then ∫ s in (t k - ε)..(t k + ε), Real.exp (-α * (u - s)) else 0) =
        (∑' k : ℤ, if t k < u then Real.exp (-α * (u - t k)) else 0) * C := by
    rw [← tsum_mul_right]
    congr 1
    ext k
    split_ifs
    · exact integral_exp_neg_impulse_eq α u (t k) ε
    · simp
  have hsum_nn : 0 ≤ ∑' k : ℤ, if t k < u then Real.exp (-α * (u - t k)) else 0 :=
    tsum_nonneg fun k ↦ by split_ifs <;> positivity
  have hdenom_pos : 0 < 1 - Real.exp (-α * impulseGapInf t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [impulseGapInf_pos ht]))
  rw [hfact]
  calc
    (∑' k : ℤ, if t k < u then Real.exp (-α * (u - t k)) else 0) * C
        ≤ (1 / (1 - Real.exp (-α * impulseGapInf t))) *
            (2 * Real.exp (α * impulseGapInf t / 2) * ε) :=
      mul_le_mul (tsum_exp_neg_impulse_le ht hα u) hC_le hC_nn (by positivity)
    _ = 2 * Real.exp (α * impulseGapInf t / 2) * ε / (1 - Real.exp (-α * impulseGapInf t)) := by
      ring

end ExponentialImpulseSums

/-! ### Positive Witnesses, Counterexample, and Negative Witness -/

section Witnesses

/-- The integer sequence `k ↦ (k : ℝ)` is an impulsive time sequence. -/
theorem isImpulsiveTimeSeq_intCast :
    IsImpulsiveTimeSeq (fun k : ℤ ↦ (k : ℝ)) :=
  isImpulsiveTimeSeq_of_gap_lower_bound zero_lt_one fun k ↦ by push_cast; linarith

/-- The integer sequence `k ↦ (k : ℝ)` has uniformly almost periodic differences. -/
theorem isUniformlyAlmostPeriodicDiffs_intCast :
    IsUniformlyAlmostPeriodicDiffs (fun k : ℤ ↦ (k : ℝ)) := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun a ↦ ⟨a, ⟨le_rfl, by omega⟩, fun j k ↦ ?_⟩⟩
  have hzero : (((k + a + j : ℤ) : ℝ) - ((k + a : ℤ) : ℝ)) -
      (((k + j : ℤ) : ℝ) - (k : ℝ)) = 0 := by push_cast; ring
  rw [hzero, abs_zero]
  exact le_of_lt hε

/-- Alternating-gap impulsive time sequence with `t (2m) = 2m` and `t (2m + 1) = 2m + 1 / 5`. -/
noncomputable def altImpulseSeq (k : ℤ) : ℝ :=
  if Even k then (k : ℝ) else ((k - 1 : ℤ) : ℝ) + (1 / 5 : ℝ)

/-- Definitional unfolding of `ODE.altImpulseSeq`. -/
theorem altImpulseSeq_def (k : ℤ) :
    altImpulseSeq k = if Even k then (k : ℝ) else ((k - 1 : ℤ) : ℝ) + (1 / 5 : ℝ) :=
  rfl

@[simp] theorem altImpulseSeq_zero : altImpulseSeq 0 = 0 := by
  simp [altImpulseSeq_def]

@[simp] theorem altImpulseSeq_two_mul (m : ℤ) : altImpulseSeq (2 * m) = 2 * (m : ℝ) := by
  have hev : Even (2 * m) := ⟨m, by ring⟩
  rw [altImpulseSeq_def, ite_eq_left_iff.mpr fun h ↦ (h hev).elim]
  push_cast
  ring

@[simp] theorem altImpulseSeq_two_mul_add_one (m : ℤ) :
    altImpulseSeq (2 * m + 1) = 2 * (m : ℝ) + (1 / 5 : ℝ) := by
  have hodd : ¬ Even (2 * m + 1) := by
    rw [Int.even_add]
    have hev : Even (2 * m) := ⟨m, by ring⟩
    have hn1 : ¬ Even (1 : ℤ) := by decide
    simp [hev, hn1]
  rw [altImpulseSeq_def, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim]
  push_cast
  ring

private lemma altImpulseSeq_add_even {k q : ℤ} (hq : Even q) :
    altImpulseSeq (k + q) = altImpulseSeq k + (q : ℝ) := by
  have hev : Even (k + q) ↔ Even k := by
    rw [Int.even_add]
    simp [hq]
  simp only [altImpulseSeq_def, hev]
  split_ifs <;> push_cast <;> ring

/-- `ODE.altImpulseSeq` is an impulsive time sequence (gaps alternate between `1 / 5` and `9 / 5`).
-/
theorem isImpulsiveTimeSeq_altImpulseSeq :
    IsImpulsiveTimeSeq altImpulseSeq := by
  refine isImpulsiveTimeSeq_of_gap_lower_bound (η := 1 / 5) (by norm_num) fun k ↦ ?_
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by
      rw [Int.even_add]
      simp [hk]
    have h0 : altImpulseSeq k = (k : ℝ) := ite_eq_left_iff.mpr fun h ↦ (h hk).elim
    have h1 : altImpulseSeq (k + 1) = ((k + 1 - 1 : ℤ) : ℝ) + (1 / 5 : ℝ) :=
      ite_eq_right_iff.mpr fun h ↦ (hk1 h).elim
    rw [h0, h1]
    push_cast
    linarith
  · have hk1 : Even (k + 1) := by
      rw [Int.even_add]
      simp [hk]
    have h0 : altImpulseSeq k = ((k - 1 : ℤ) : ℝ) + (1 / 5 : ℝ) :=
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim
    have h1 : altImpulseSeq (k + 1) = ((k + 1 : ℤ) : ℝ) :=
      ite_eq_left_iff.mpr fun h ↦ (h hk1).elim
    rw [h0, h1]
    push_cast
    linarith

/-- `ODE.altImpulseSeq` has uniformly almost periodic differences (with period `2`). -/
theorem isUniformlyAlmostPeriodicDiffs_altImpulseSeq :
    IsUniformlyAlmostPeriodicDiffs altImpulseSeq := by
  intro ε hε
  refine ⟨2, by decide, fun a ↦ ?_⟩
  by_cases ha : Even a
  · refine ⟨a, ⟨le_rfl, by omega⟩, fun j k ↦ ?_⟩
    have h1 : altImpulseSeq (k + a + j) = altImpulseSeq (k + j) + (a : ℝ) := by
      rw [show k + a + j = k + j + a by omega]
      exact altImpulseSeq_add_even ha
    have h2 : altImpulseSeq (k + a) = altImpulseSeq k + (a : ℝ) := altImpulseSeq_add_even ha
    rw [h1, h2]
    have : (altImpulseSeq (k + j) + (a : ℝ) - (altImpulseSeq k + (a : ℝ))) -
        (altImpulseSeq (k + j) - altImpulseSeq k) = 0 := by ring
    rw [this, abs_zero]
    exact le_of_lt hε
  · have ha1 : Even (a + 1) := by rw [Int.even_add]; simp [ha]
    refine ⟨a + 1, ⟨by omega, by omega⟩, fun j k ↦ ?_⟩
    have h1 : altImpulseSeq (k + (a + 1) + j) = altImpulseSeq (k + j) + ((a + 1 : ℤ) : ℝ) := by
      rw [show k + (a + 1) + j = k + j + (a + 1) by omega]
      exact altImpulseSeq_add_even ha1
    have h2 : altImpulseSeq (k + (a + 1)) = altImpulseSeq k + ((a + 1 : ℤ) : ℝ) :=
      altImpulseSeq_add_even ha1
    rw [h1, h2]
    have : (altImpulseSeq (k + j) + ((a + 1 : ℤ) : ℝ) -
        (altImpulseSeq k + ((a + 1 : ℤ) : ℝ))) -
        (altImpulseSeq (k + j) - altImpulseSeq k) = 0 := by ring
    rw [this, abs_zero]
    exact le_of_lt hε

/-- **Counterexample to the single-gap interval-shift statement**: even for an impulsive time
sequence with uniformly almost periodic differences (`ODE.altImpulseSeq`), controlling only
`|(t (k + p) - t k) - ω| < ε₁` (without the `k - 1` endpoint condition) does not guarantee
`t (k + p - 1) < u + ω < t (k + p)`. -/
theorem not_shift_mem_Ioo_impulse_single_gap :
    ∃ (t : ℤ → ℝ) (ε ε₁ ω u : ℝ) (k p : ℤ),
      IsImpulsiveTimeSeq t ∧ IsUniformlyAlmostPeriodicDiffs t ∧
      0 < ε₁ ∧ ε₁ < ε ∧
      |(t (k + p) - t k) - ω| < ε₁ ∧
      (∀ i : ℤ, ε < |u - t i|) ∧
      t (k - 1) < u ∧ u < t k ∧
      ¬ (t (k + p - 1) < u + ω ∧ u + ω < t (k + p)) := by
  refine ⟨altImpulseSeq, 1 / 2, 1 / 10, 1 / 5, -1, 0, 1,
    isImpulsiveTimeSeq_altImpulseSeq, isUniformlyAlmostPeriodicDiffs_altImpulseSeq,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : altImpulseSeq 0 = 0 := by simp [altImpulseSeq_def]
    have h1 : altImpulseSeq 1 = 1 / 5 := by
      have : ¬ Even (1 : ℤ) := by decide
      simp [altImpulseSeq_def, this]
    norm_num [h0, h1]
  · intro i
    have h0 : altImpulseSeq 0 = 0 := by simp [altImpulseSeq_def]
    have hm1 : altImpulseSeq (-1) = -9 / 5 := by
      have : ¬ Even (-1 : ℤ) := by decide
      simp [altImpulseSeq_def, this]
      norm_num
    rcases le_or_gt 0 i with hi | hi
    · have hti : 0 ≤ altImpulseSeq i := by
        simpa [h0] using isImpulsiveTimeSeq_altImpulseSeq.strictMono.monotone hi
      rw [abs_of_neg (by linarith)]
      linarith
    · have hi1 : i ≤ -1 := by omega
      have hti : altImpulseSeq i ≤ -9 / 5 := by
        simpa [hm1] using isImpulsiveTimeSeq_altImpulseSeq.strictMono.monotone hi1
      rw [abs_of_pos (by linarith)]
      linarith
  · have hm1 : altImpulseSeq (-1) = -9 / 5 := by
      have : ¬ Even (-1 : ℤ) := by decide
      simp [altImpulseSeq_def, this]
      norm_num
    rw [zero_sub, hm1]
    norm_num
  · have h0 : altImpulseSeq 0 = 0 := by simp [altImpulseSeq_def]
    linarith
  · intro ⟨hleft, _⟩
    have h0 : altImpulseSeq 0 = 0 := by simp [altImpulseSeq_def]
    norm_num [h0] at hleft

/-- Quasiperiodic impulsive time sequence `k ↦ k + (1 / 4) * sin k`. -/
noncomputable def quasiperiodicImpulseSeq (k : ℤ) : ℝ :=
  (k : ℝ) + (1 / 4 : ℝ) * Real.sin (k : ℝ)

/-- Definitional unfolding of `ODE.quasiperiodicImpulseSeq`. -/
theorem quasiperiodicImpulseSeq_def (k : ℤ) :
    quasiperiodicImpulseSeq k = (k : ℝ) + (1 / 4 : ℝ) * Real.sin (k : ℝ) :=
  rfl

@[simp] theorem quasiperiodicImpulseSeq_zero : quasiperiodicImpulseSeq 0 = 0 := by
  simp [quasiperiodicImpulseSeq_def]

/-- `ODE.quasiperiodicImpulseSeq` is an impulsive time sequence (consecutive gaps are at least
`1 / 2`). -/
theorem isImpulsiveTimeSeq_quasiperiodicImpulseSeq :
    IsImpulsiveTimeSeq quasiperiodicImpulseSeq := by
  refine isImpulsiveTimeSeq_of_gap_lower_bound (η := 1 / 2) (by norm_num) fun k ↦ ?_
  simp only [quasiperiodicImpulseSeq_def, Int.cast_add, Int.cast_one]
  linarith [Real.neg_one_le_sin ((k : ℝ) + 1), Real.sin_le_one (k : ℝ)]

private lemma exists_rel_dense_mod_two_pi {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ q ∈ Set.Icc a (a + N),
      ∃ m : ℤ, |(q : ℝ) - 2 * Real.pi * (m : ℝ)| ≤ δ := by
  classical
  set P : ℝ := 2 * Real.pi
  have hP : 0 < P := mul_pos two_pos Real.pi_pos
  set M : ℕ := Nat.floor (P / δ) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_cast : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hPM_le : P / (M : ℝ) ≤ δ := by
    have hlt : P / δ < (M : ℝ) := by
      simpa [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (P / δ)
    exact (div_le_iff₀ hM_cast).mpr (le_of_lt (by
      have := (div_lt_iff₀ hδ).mp hlt
      linarith))
  set r : ℤ → ℝ := fun z ↦ (z : ℝ) - P * (⌊(z : ℝ) / P⌋ : ℝ)
  have hr_nn : ∀ z : ℤ, 0 ≤ r z := fun z ↦ by
    dsimp only [r]
    have := (le_div_iff₀ hP).mp (Int.floor_le ((z : ℝ) / P))
    linarith
  have hr_lt : ∀ z : ℤ, r z < P := fun z ↦ by
    dsimp only [r]
    have := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one ((z : ℝ) / P))
    linarith
  have hb_lt : ∀ z : ℤ, ⌊(M : ℝ) * r z / P⌋.toNat < M := fun z ↦ by
    have hnn : 0 ≤ ⌊(M : ℝ) * r z / P⌋ := Int.floor_nonneg.mpr (by positivity [hr_nn z])
    have hlt : (M : ℝ) * r z / P < (M : ℝ) :=
      (div_lt_iff₀ hP).mpr (mul_lt_mul_of_pos_left (hr_lt z) hM_cast)
    have hfloor_lt : ⌊(M : ℝ) * r z / P⌋ < (M : ℤ) := by
      exact_mod_cast (lt_of_le_of_lt (Int.floor_le _) hlt)
    omega
  set b : ℤ → Fin M := fun z ↦ ⟨⌊(M : ℝ) * r z / P⌋.toNat, hb_lt z⟩
  have hb_eq_bound : ∀ z₁ z₂ : ℤ, b z₁ = b z₂ → |r z₁ - r z₂| ≤ P / (M : ℝ) := by
    intro z₁ z₂ hbe
    have hnn₁ : 0 ≤ ⌊(M : ℝ) * r z₁ / P⌋ := Int.floor_nonneg.mpr (by positivity [hr_nn z₁])
    have hnn₂ : 0 ≤ ⌊(M : ℝ) * r z₂ / P⌋ := Int.floor_nonneg.mpr (by positivity [hr_nn z₂])
    have hfl : ⌊(M : ℝ) * r z₁ / P⌋ = ⌊(M : ℝ) * r z₂ / P⌋ := by
      have hval : (b z₁).val = (b z₂).val := congrArg Fin.val hbe
      dsimp only [b] at hval
      omega
    have h1l := Int.floor_le ((M : ℝ) * r z₁ / P)
    have h1u := Int.lt_floor_add_one ((M : ℝ) * r z₁ / P)
    have h2l := Int.floor_le ((M : ℝ) * r z₂ / P)
    have h2u := Int.lt_floor_add_one ((M : ℝ) * r z₂ / P)
    rw [hfl] at h1l h1u
    have habs : |(M : ℝ) * r z₁ / P - (M : ℝ) * r z₂ / P| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hfact : (M : ℝ) * r z₁ / P - (M : ℝ) * r z₂ / P = ((M : ℝ) / P) * (r z₁ - r z₂) := by
      ring
    rw [hfact, abs_mul, abs_of_pos (div_pos hM_cast hP)] at habs
    have hle : |r z₁ - r z₂| ≤ 1 / ((M : ℝ) / P) :=
      (le_div_iff₀ (div_pos hM_cast hP)).mpr (by rwa [mul_comm])
    simpa [one_div_div] using hle
  set pick : Fin M → ℤ := fun i ↦ if h : ∃ z : ℤ, b z = i then h.choose else 0
  set R : ℕ := Finset.univ.sup fun i : Fin M ↦ (pick i).natAbs
  refine ⟨2 * R + 1, Nat.succ_pos _, fun a ↦ ?_⟩
  set x : ℤ := a + (R : ℤ)
  have hex : ∃ z : ℤ, b z = b x := ⟨x, rfl⟩
  set z₀ : ℤ := pick (b x)
  have hz₀_b : b z₀ = b x := by
    dsimp only [z₀, pick]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  have hz₀_abs : z₀.natAbs ≤ R := Finset.le_sup (f := fun i : Fin M ↦ (pick i).natAbs)
    (Finset.mem_univ (b x))
  refine ⟨x - z₀, ⟨by omega, by omega⟩,
    ⌊(x : ℝ) / P⌋ - ⌊(z₀ : ℝ) / P⌋, ?_⟩
  have heq : ((x - z₀ : ℤ) : ℝ) - P * ((⌊(x : ℝ) / P⌋ - ⌊(z₀ : ℝ) / P⌋ : ℤ) : ℝ) =
      r x - r z₀ := by
    dsimp only [r]
    push_cast
    ring
  rw [heq]
  exact le_trans (hb_eq_bound x z₀ hz₀_b.symm) hPM_le

/-- `ODE.quasiperiodicImpulseSeq` has uniformly almost periodic differences. -/
theorem isUniformlyAlmostPeriodicDiffs_quasiperiodicImpulseSeq :
    IsUniformlyAlmostPeriodicDiffs quasiperiodicImpulseSeq := by
  refine isUniformlyAlmostPeriodicDiffs_of_drift_sub_linear (c := 1) ?_
  intro ε hε
  obtain ⟨N, hN, hq⟩ := exists_rel_dense_mod_two_pi (δ := 4 * ε) (by linarith)
  refine ⟨N, hN, fun a ↦ ?_⟩
  obtain ⟨q, hqmem, m, hm⟩ := hq a
  refine ⟨q, hqmem, fun k ↦ ?_⟩
  simp only [quasiperiodicImpulseSeq_def, one_mul]
  have heq : ((k + q : ℤ) + (1 / 4 : ℝ) * Real.sin ((k + q : ℤ) : ℝ) - ((k : ℝ) + (q : ℝ))) -
      ((k : ℝ) + (1 / 4 : ℝ) * Real.sin (k : ℝ) - (k : ℝ)) =
      (1 / 4 : ℝ) * (Real.sin ((k : ℝ) + ((q : ℝ) - 2 * Real.pi * (m : ℝ))) -
        Real.sin (k : ℝ)) := by
    have hper : Real.sin ((k + q : ℤ) : ℝ) =
        Real.sin ((k : ℝ) + ((q : ℝ) - 2 * Real.pi * (m : ℝ))) := by
      have harg : ((k + q : ℤ) : ℝ) =
          ((k : ℝ) + ((q : ℝ) - 2 * Real.pi * (m : ℝ))) + (m : ℤ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [harg, Real.sin_add_int_mul_two_pi]
    rw [hper]
    push_cast
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hlip : |Real.sin ((k : ℝ) + ((q : ℝ) - 2 * Real.pi * (m : ℝ))) - Real.sin (k : ℝ)| ≤
      |(q : ℝ) - 2 * Real.pi * (m : ℝ)| := by
    simpa [add_sub_cancel_left] using
      Real.abs_sin_sub_sin_le ((k : ℝ) + ((q : ℝ) - 2 * Real.pi * (m : ℝ))) (k : ℝ)
  linarith

/-- The sequence `k ↦ k + arctan k` is an impulsive time sequence (gaps are at least `1`). -/
theorem isImpulsiveTimeSeq_add_arctan :
    IsImpulsiveTimeSeq (fun k : ℤ ↦ (k : ℝ) + Real.arctan (k : ℝ)) :=
  isImpulsiveTimeSeq_of_gap_lower_bound zero_lt_one fun k ↦ by
    have hlt : Real.arctan (k : ℝ) < Real.arctan ((k + 1 : ℤ) : ℝ) :=
      Real.arctan_strictMono (by push_cast; linarith)
    push_cast at hlt ⊢
    linarith

/-- Negative witness: `k ↦ k + arctan k` is an impulsive time sequence whose difference family is
not uniformly almost periodic. -/
theorem not_isUniformlyAlmostPeriodicDiffs_add_arctan :
    ¬ IsUniformlyAlmostPeriodicDiffs (fun k : ℤ ↦ (k : ℝ) + Real.arctan (k : ℝ)) := by
  intro huap
  obtain ⟨N, _, hq⟩ := huap (1 / 4) (by norm_num)
  have hlim : Tendsto (fun n : ℤ ↦ Real.arctan ((n + 1 : ℤ) : ℝ) - Real.arctan (n : ℝ))
      atTop (𝓝 (Real.pi / 2 - Real.pi / 2)) := by
    have h1 : Tendsto (fun n : ℤ ↦ Real.arctan (n : ℝ)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_intCast_atTop_atTop
    have h2 : Tendsto (fun n : ℤ ↦ Real.arctan ((n + 1 : ℤ) : ℝ)) atTop (𝓝 (Real.pi / 2)) :=
      h1.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    exact h2.sub h1
  rw [sub_self] at hlim
  have hev : ∀ᶠ n : ℤ in atTop, |Real.arctan ((n + 1 : ℤ) : ℝ) - Real.arctan (n : ℝ)| < 1 / 4 := by
    have h := (Metric.tendsto_atTop.mp hlim) (1 / 4) (by norm_num)
    obtain ⟨A, hA⟩ := h
    filter_upwards [eventually_ge_atTop A] with n hn
    simpa [Real.dist_eq] using hA n hn
  obtain ⟨A, hA⟩ := eventually_atTop.mp hev
  obtain ⟨q, ⟨hqa, _⟩, hdiff⟩ := hq A
  have hspec := hdiff 1 0
  have hsmall := hA q hqa
  have hrew : ((((0 + q + 1 : ℤ) : ℝ) + Real.arctan ((0 + q + 1 : ℤ) : ℝ)) -
      (((0 + q : ℤ) : ℝ) + Real.arctan ((0 + q : ℤ) : ℝ))) -
      ((((0 + 1 : ℤ) : ℝ) + Real.arctan ((0 + 1 : ℤ) : ℝ)) -
        (((0 : ℤ) : ℝ) + Real.arctan ((0 : ℤ) : ℝ))) =
      (Real.arctan ((q + 1 : ℤ) : ℝ) - Real.arctan (q : ℝ)) - Real.pi / 4 := by
    simp only [zero_add, Int.cast_one, Int.cast_zero, Real.arctan_one, Real.arctan_zero]
    push_cast
    ring
  rw [hrew] at hspec
  have h1 := (abs_le.mp hspec).1
  have h2 := (abs_lt.mp hsmall).2
  linarith [Real.pi_gt_three]

end Witnesses

end ODE
