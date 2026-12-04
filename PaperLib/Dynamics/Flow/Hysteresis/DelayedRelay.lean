/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Delayed Relay Hysteresis Operators

This module develops the analytical theory of Visintin's binary delayed relay (two-threshold
thermostat) hysteresis operator (*Differential Models of Hysteresis*, Springer, 1994, Chapter IV,
§1). Given thresholds $\rho_1, \rho_2 \in \mathbb{R}$, an initial branch $w_0 \in \mathrm{Bool}$,
and a scalar input signal $u : \mathbb{R} \to \mathbb{R}$, `PaperLib.Dynamics.relayHitSet` records
all instants $\tau \in [0, t]$ with $u(\tau) \le \rho_1$ or $\rho_2 \le u(\tau)$, and
`PaperLib.Dynamics.delayedRelay` selects the active branch at time $t$ from the supremum of prior
threshold hits (defaulting to $w_0$ when no threshold has been reached on $[0, t]$).

## Main declarations

- `PaperLib.Dynamics.relayHitSet`, `PaperLib.Dynamics.delayedRelay`,
  `PaperLib.Dynamics.symmetricRelay`, `PaperLib.Dynamics.relaySelect`,
  `PaperLib.Dynamics.isCompact_relayHitSet`, `PaperLib.Dynamics.sSup_mem_relayHitSet`:
  threshold-hitting set on $[0, t]$, binary delayed relay, symmetric specialization
  $(-\varepsilon, \varepsilon)$, two-branch selector, compactness, and supremum attainment.
- `PaperLib.Dynamics.delayedRelay_of_neg`, `PaperLib.Dynamics.delayedRelay_zero_of_mem_Ioo`,
  `PaperLib.Dynamics.delayedRelay_zero_of_le_left`,
  `PaperLib.Dynamics.delayedRelay_zero_of_right_le`,
  `PaperLib.Dynamics.delayedRelay_eq_false_of_le_left`,
  `PaperLib.Dynamics.delayedRelay_eq_true_of_right_le`,
  `PaperLib.Dynamics.delayedRelay_eq_false_of_forall_lt`,
  `PaperLib.Dynamics.delayedRelay_eq_true_of_forall_gt`: initial-time trichotomy, immediate
  threshold forcing, and one-sided branch invariance.
- `PaperLib.Dynamics.delayedRelay_congr`, `PaperLib.Dynamics.delayedRelay_eq_of_mem_Ioo_on_Ioc`,
  `PaperLib.Dynamics.symmetricRelay_eq_of_abs_lt_on_Ioc`: Volterra causality and deadzone
  constancy.
- `PaperLib.Dynamics.delayedRelay_add`, `PaperLib.Dynamics.symmetricRelay_add`,
  `PaperLib.Dynamics.delayedRelay_comp_monotone`,
  `PaperLib.Dynamics.symmetricRelay_comp_monotone`: concatenation semigroup law and
  rate-independence.
- `PaperLib.Dynamics.delayedRelay_mono`, `PaperLib.Dynamics.relaySelect_mono`,
  `PaperLib.Dynamics.delayedRelay_neg`, `PaperLib.Dynamics.symmetricRelay_neg`: order
  monotonicity and reflection duality.
- `PaperLib.Dynamics.continuousWithinAt_Ici_delayedRelay`,
  `PaperLib.Dynamics.alternating_delayedRelay_chain_bound`,
  `PaperLib.Dynamics.exists_finset_locallyConstant_delayedRelay`,
  `PaperLib.Dynamics.measurableSet_delayedRelay_eq_true_inter_Icc`,
  `PaperLib.Dynamics.aestronglyMeasurable_ite_delayedRelay_uIoc`,
  `PaperLib.Dynamics.intervalIntegrable_ite_delayedRelay`: càdlàg right-continuity, uniform
  alternating-chain bound, finite jump set, Borel measurability, and Bochner interval
  integrability.
- `PaperLib.Dynamics.not_exists_memoryless_delayedRelay`,
  `PaperLib.Dynamics.not_exists_memoryless_symmetricRelay`: non-existence of memoryless
  Nemytskii representations.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace PaperLib.Dynamics

/-! ### 1. Threshold-hitting set, core definitions, and evaluation API -/

/-- Set of threshold-hitting instants in `[0, t]` where `u τ ≤ ρ₁` or `ρ₂ ≤ u τ`. -/
@[expose] def relayHitSet (ρ₁ ρ₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {τ ∈ Set.Icc 0 t | u τ ≤ ρ₁ ∨ ρ₂ ≤ u τ}

/-- Visintin's binary delayed relay hysteresis operator (`false` = lower branch, `true` = upper
branch) with thresholds `ρ₁, ρ₂`, initial branch `w₀ : Bool`, and input `u : ℝ → ℝ`. -/
noncomputable def delayedRelay (ρ₁ ρ₂ : ℝ) (w₀ : Bool) (u : ℝ → ℝ) (t : ℝ) : Bool := by
  classical
  exact if (relayHitSet ρ₁ ρ₂ u t).Nonempty then decide (ρ₂ ≤ u (sSup (relayHitSet ρ₁ ρ₂ u t)))
  else w₀

/-- Symmetric delayed relay operator with thresholds `-ε` and `ε`. -/
@[expose] noncomputable def symmetricRelay (ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ) (t : ℝ) : Bool :=
  delayedRelay (-ε) ε w₀ u t

/-- Two-branch selector controlled by `PaperLib.Dynamics.delayedRelay`. -/
@[expose] noncomputable def relaySelect {α : Type*} (ρ₁ ρ₂ : ℝ) (w₀ : Bool) (y₁ y₂ : α)
    (u : ℝ → ℝ) (t : ℝ) : α :=
  if delayedRelay ρ₁ ρ₂ w₀ u t then y₂ else y₁

lemma relayHitSet_def (ρ₁ ρ₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    relayHitSet ρ₁ ρ₂ u t = {τ ∈ Set.Icc 0 t | u τ ≤ ρ₁ ∨ ρ₂ ≤ u τ} := rfl

@[grind =]
lemma mem_relayHitSet_iff {ρ₁ ρ₂ : ℝ} {u : ℝ → ℝ} {t τ : ℝ} :
    τ ∈ relayHitSet ρ₁ ρ₂ u t ↔ (0 ≤ τ ∧ τ ≤ t) ∧ (u τ ≤ ρ₁ ∨ ρ₂ ≤ u τ) := Iff.rfl

lemma relayHitSet_subset_Icc (ρ₁ ρ₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    relayHitSet ρ₁ ρ₂ u t ⊆ Set.Icc 0 t := fun _ hτ ↦ hτ.1

lemma bddBelow_relayHitSet (ρ₁ ρ₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) : BddBelow (relayHitSet ρ₁ ρ₂ u t) :=
  bddBelow_Icc.mono (relayHitSet_subset_Icc ρ₁ ρ₂ u t)

lemma bddAbove_relayHitSet (ρ₁ ρ₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) : BddAbove (relayHitSet ρ₁ ρ₂ u t) :=
  bddAbove_Icc.mono (relayHitSet_subset_Icc ρ₁ ρ₂ u t)

lemma nonneg_of_relayHitSet_nonempty {ρ₁ ρ₂ : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hne : (relayHitSet ρ₁ ρ₂ u t).Nonempty) : 0 ≤ t :=
  let ⟨_, hτ⟩ := hne; hτ.1.1.trans hτ.1.2

/-- Whenever `relayHitSet ρ₁ ρ₂ u t` is nonempty, its supremum lies in `Set.Icc 0 t`. -/
lemma sSup_relayHitSet_mem_Icc {ρ₁ ρ₂ : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hne : (relayHitSet ρ₁ ρ₂ u t).Nonempty) : sSup (relayHitSet ρ₁ ρ₂ u t) ∈ Set.Icc 0 t :=
  let ⟨τ₀, hτ₀⟩ := hne
  ⟨hτ₀.1.1.trans (le_csSup (bddAbove_relayHitSet ρ₁ ρ₂ u t) hτ₀),
    csSup_le ⟨τ₀, hτ₀⟩ fun _ hτ ↦ hτ.1.2⟩

/-- Monotonicity of `relayHitSet` with respect to the horizon `t`. -/
lemma relayHitSet_mono_time {ρ₁ ρ₂ : ℝ} {u : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) :
    relayHitSet ρ₁ ρ₂ u s ⊆ relayHitSet ρ₁ ρ₂ u t := fun _ hτ ↦ ⟨⟨hτ.1.1, hτ.1.2.trans hst⟩, hτ.2⟩

lemma delayedRelay_def (ρ₁ ρ₂ : ℝ) (w₀ : Bool) (u : ℝ → ℝ) (t : ℝ) :
    delayedRelay ρ₁ ρ₂ w₀ u t =
      @ite Bool (relayHitSet ρ₁ ρ₂ u t).Nonempty (Classical.propDecidable _)
        (decide (ρ₂ ≤ u (sSup (relayHitSet ρ₁ ρ₂ u t)))) w₀ := by unfold delayedRelay; congr

@[simp, grind =]
lemma delayedRelay_of_nonempty {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {t : ℝ}
    (h : (relayHitSet ρ₁ ρ₂ u t).Nonempty) :
    delayedRelay ρ₁ ρ₂ w₀ u t = decide (ρ₂ ≤ u (sSup (relayHitSet ρ₁ ρ₂ u t))) := by
  rw [delayedRelay_def]; simp [h]

@[simp, grind =]
lemma delayedRelay_of_not_nonempty {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {t : ℝ}
    (h : ¬ (relayHitSet ρ₁ ρ₂ u t).Nonempty) : delayedRelay ρ₁ ρ₂ w₀ u t = w₀ := by
  rw [delayedRelay_def]; simp [h]

lemma delayedRelay_of_eq_empty {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {t : ℝ}
    (h : relayHitSet ρ₁ ρ₂ u t = ∅) : delayedRelay ρ₁ ρ₂ w₀ u t = w₀ :=
  delayedRelay_of_not_nonempty (by simp [h])

lemma delayedRelay_eq_true_iff {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {t : ℝ} :
    delayedRelay ρ₁ ρ₂ w₀ u t = true ↔
      ((relayHitSet ρ₁ ρ₂ u t).Nonempty ∧ ρ₂ ≤ u (sSup (relayHitSet ρ₁ ρ₂ u t))) ∨
        (¬ (relayHitSet ρ₁ ρ₂ u t).Nonempty ∧ w₀ = true) := by
  by_cases h : (relayHitSet ρ₁ ρ₂ u t).Nonempty <;> simp [h]

lemma delayedRelay_eq_false_iff {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {t : ℝ} :
    delayedRelay ρ₁ ρ₂ w₀ u t = false ↔
      ((relayHitSet ρ₁ ρ₂ u t).Nonempty ∧ u (sSup (relayHitSet ρ₁ ρ₂ u t)) < ρ₂) ∨
        (¬ (relayHitSet ρ₁ ρ₂ u t).Nonempty ∧ w₀ = false) := by
  by_cases h : (relayHitSet ρ₁ ρ₂ u t).Nonempty <;> simp [h]

lemma symmetricRelay_def (ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ) (t : ℝ) :
    symmetricRelay ε w₀ u t = delayedRelay (-ε) ε w₀ u t := rfl

@[grind =]
lemma symmetricRelay_apply (ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ) (t : ℝ) :
    symmetricRelay ε w₀ u t = delayedRelay (-ε) ε w₀ u t := rfl

lemma relaySelect_def {α : Type*} (ρ₁ ρ₂ : ℝ) (w₀ : Bool) (y₁ y₂ : α) (u : ℝ → ℝ) (t : ℝ) :
    relaySelect ρ₁ ρ₂ w₀ y₁ y₂ u t = if delayedRelay ρ₁ ρ₂ w₀ u t then y₂ else y₁ := rfl

@[grind =]
lemma relaySelect_apply {α : Type*} (ρ₁ ρ₂ : ℝ) (w₀ : Bool) (y₁ y₂ : α) (u : ℝ → ℝ) (t : ℝ) :
    relaySelect ρ₁ ρ₂ w₀ y₁ y₂ u t = if delayedRelay ρ₁ ρ₂ w₀ u t then y₂ else y₁ := rfl

lemma relaySelect_of_eq_true {α : Type*} {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {y₁ y₂ : α} {u : ℝ → ℝ} {t : ℝ}
    (h : delayedRelay ρ₁ ρ₂ w₀ u t = true) : relaySelect ρ₁ ρ₂ w₀ y₁ y₂ u t = y₂ := by
  simp [relaySelect_apply, h]

lemma relaySelect_of_eq_false {α : Type*} {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {y₁ y₂ : α} {u : ℝ → ℝ} {t : ℝ}
    (h : delayedRelay ρ₁ ρ₂ w₀ u t = false) : relaySelect ρ₁ ρ₂ w₀ y₁ y₂ u t = y₁ := by
  simp [relaySelect_apply, h]

lemma relaySelect_self {α : Type*} (ρ₁ ρ₂ : ℝ) (w₀ : Bool) (y : α) (u : ℝ → ℝ) (t : ℝ) :
    relaySelect ρ₁ ρ₂ w₀ y y u t = y := by simp [relaySelect_apply]

lemma relaySelect_mem_pair {α : Type*} (ρ₁ ρ₂ : ℝ) (w₀ : Bool) (y₁ y₂ : α) (u : ℝ → ℝ) (t : ℝ) :
    relaySelect ρ₁ ρ₂ w₀ y₁ y₂ u t = y₁ ∨ relaySelect ρ₁ ρ₂ w₀ y₁ y₂ u t = y₂ := by
  rw [relaySelect_apply]; cases delayedRelay ρ₁ ρ₂ w₀ u t <;> simp

/-! ### 2. Compactness and supremum attainment -/

/-- If `u` is continuous on `[0, t]`, then `relayHitSet ρ₁ ρ₂ u t` is closed. -/
theorem isClosed_relayHitSet {ρ₁ ρ₂ : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 t)) : IsClosed (relayHitSet ρ₁ ρ₂ u t) := by
  have heq : relayHitSet ρ₁ ρ₂ u t = Set.Icc 0 t ∩ u ⁻¹' (Set.Iic ρ₁ ∪ Set.Ici ρ₂) := by
    ext τ; simp [mem_relayHitSet_iff]
  exact heq ▸ hu.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic.union isClosed_Ici)

/-- If `u` is continuous on `[0, t]`, then `relayHitSet ρ₁ ρ₂ u t` is compact. -/
theorem isCompact_relayHitSet {ρ₁ ρ₂ : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 t)) : IsCompact (relayHitSet ρ₁ ρ₂ u t) :=
  isCompact_Icc.of_isClosed_subset (isClosed_relayHitSet hu) (relayHitSet_subset_Icc ρ₁ ρ₂ u t)

/-- If `u` is continuous on `[0, t]` and `relayHitSet ρ₁ ρ₂ u t` is nonempty, its supremum is
attained in `relayHitSet ρ₁ ρ₂ u t`. -/
theorem sSup_mem_relayHitSet {ρ₁ ρ₂ : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 t)) (hne : (relayHitSet ρ₁ ρ₂ u t).Nonempty) :
    sSup (relayHitSet ρ₁ ρ₂ u t) ∈ relayHitSet ρ₁ ρ₂ u t :=
  (isCompact_relayHitSet hu).sSup_mem hne

/-! ### 3. Initial-time trichotomy, threshold forcing, and one-sided invariance -/

@[simp, grind =]
lemma relayHitSet_of_neg {ρ₁ ρ₂ : ℝ} {u : ℝ → ℝ} {t : ℝ} (ht : t < 0) :
    relayHitSet ρ₁ ρ₂ u t = ∅ := by
  ext τ; simp only [mem_relayHitSet_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨h0, hτt⟩, -⟩; linarith

/-- For `t < 0`, `delayedRelay ρ₁ ρ₂ w₀ u t` evaluates to `w₀`. -/
theorem delayedRelay_of_neg {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {t : ℝ} (ht : t < 0) :
    delayedRelay ρ₁ ρ₂ w₀ u t = w₀ := delayedRelay_of_eq_empty (relayHitSet_of_neg ht)

/-- For `t < 0`, `symmetricRelay ε w₀ u t` evaluates to `w₀`. -/
theorem symmetricRelay_of_neg {ε : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {t : ℝ} (ht : t < 0) :
    symmetricRelay ε w₀ u t = w₀ := delayedRelay_of_neg ht

/-- At `t = 0`, if `u 0 ∈ (ρ₁, ρ₂)`, the hitting set is empty. -/
lemma relayHitSet_zero_of_mem_Ioo {ρ₁ ρ₂ : ℝ} {u : ℝ → ℝ} (hu : u 0 ∈ Set.Ioo ρ₁ ρ₂) :
    relayHitSet ρ₁ ρ₂ u 0 = ∅ := by
  ext τ; simp only [mem_relayHitSet_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨h0, hτ0⟩, hhit⟩
  obtain rfl : τ = 0 := le_antisymm hτ0 h0
  rcases hhit with h₁ | h₂ <;> linarith [hu.1, hu.2]

/-- Initial-time deadzone evaluation: if `ρ₁ < u 0 < ρ₂`, then `delayedRelay ρ₁ ρ₂ w₀ u 0 = w₀`. -/
theorem delayedRelay_zero_of_mem_Ioo {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u : ℝ → ℝ}
    (hu : u 0 ∈ Set.Ioo ρ₁ ρ₂) : delayedRelay ρ₁ ρ₂ w₀ u 0 = w₀ :=
  delayedRelay_of_eq_empty (relayHitSet_zero_of_mem_Ioo hu)

/-- Immediate lower-threshold forcing: if `ρ₁ < ρ₂`, `0 ≤ t`, and `u t ≤ ρ₁`, then
`delayedRelay ρ₁ ρ₂ w₀ u t = false`. -/
theorem delayedRelay_eq_false_of_le_left {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool) {u : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hu : u t ≤ ρ₁) : delayedRelay ρ₁ ρ₂ w₀ u t = false := by
  have ht_mem : t ∈ relayHitSet ρ₁ ρ₂ u t := ⟨⟨ht, le_rfl⟩, Or.inl hu⟩
  have hsup : sSup (relayHitSet ρ₁ ρ₂ u t) = t :=
    le_antisymm (csSup_le ⟨t, ht_mem⟩ fun _ hτ ↦ hτ.1.2)
      (le_csSup (bddAbove_relayHitSet ρ₁ ρ₂ u t) ht_mem)
  rw [delayedRelay_of_nonempty ⟨t, ht_mem⟩, hsup, decide_eq_false_iff_not]; linarith

/-- Immediate upper-threshold forcing: if `0 ≤ t` and `ρ₂ ≤ u t`, then
`delayedRelay ρ₁ ρ₂ w₀ u t = true`. -/
theorem delayedRelay_eq_true_of_right_le (ρ₁ : ℝ) {ρ₂ : ℝ} (w₀ : Bool) {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : ρ₂ ≤ u t) : delayedRelay ρ₁ ρ₂ w₀ u t = true := by
  have ht_mem : t ∈ relayHitSet ρ₁ ρ₂ u t := ⟨⟨ht, le_rfl⟩, Or.inr hu⟩
  have hsup : sSup (relayHitSet ρ₁ ρ₂ u t) = t :=
    le_antisymm (csSup_le ⟨t, ht_mem⟩ fun _ hτ ↦ hτ.1.2)
      (le_csSup (bddAbove_relayHitSet ρ₁ ρ₂ u t) ht_mem)
  rw [delayedRelay_of_nonempty ⟨t, ht_mem⟩, hsup, decide_eq_true_eq]; exact hu

/-- Initial-time lower-threshold evaluation: if `ρ₁ < ρ₂` and `u 0 ≤ ρ₁`, then
`delayedRelay ρ₁ ρ₂ w₀ u 0 = false`. -/
theorem delayedRelay_zero_of_le_left {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool) {u : ℝ → ℝ}
    (hu : u 0 ≤ ρ₁) : delayedRelay ρ₁ ρ₂ w₀ u 0 = false :=
  delayedRelay_eq_false_of_le_left hρ w₀ le_rfl hu

/-- Initial-time upper-threshold evaluation: if `ρ₂ ≤ u 0`, then
`delayedRelay ρ₁ ρ₂ w₀ u 0 = true`. -/
theorem delayedRelay_zero_of_right_le (ρ₁ : ℝ) {ρ₂ : ℝ} (w₀ : Bool) {u : ℝ → ℝ} (hu : ρ₂ ≤ u 0) :
    delayedRelay ρ₁ ρ₂ w₀ u 0 = true :=
  delayedRelay_eq_true_of_right_le ρ₁ w₀ le_rfl hu

/-- Symmetric initial-time deadzone evaluation: if `|u 0| < ε`, then
`symmetricRelay ε w₀ u 0 = w₀`. -/
theorem symmetricRelay_zero_of_abs_lt {ε : ℝ} {w₀ : Bool} {u : ℝ → ℝ} (hu : |u 0| < ε) :
    symmetricRelay ε w₀ u 0 = w₀ := delayedRelay_zero_of_mem_Ioo (abs_lt.mp hu)

/-- Symmetric lower-threshold forcing: if `0 < ε`, `0 ≤ t`, and `u t ≤ -ε`, then
`symmetricRelay ε w₀ u t = false`. -/
theorem symmetricRelay_eq_false_of_le_neg {ε : ℝ} (hε : 0 < ε) (w₀ : Bool) {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : u t ≤ -ε) : symmetricRelay ε w₀ u t = false :=
  delayedRelay_eq_false_of_le_left (by linarith) w₀ ht hu

/-- Symmetric upper-threshold forcing: if `0 ≤ t` and `ε ≤ u t`, then
`symmetricRelay ε w₀ u t = true`. -/
theorem symmetricRelay_eq_true_of_le {ε : ℝ} (w₀ : Bool) {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : ε ≤ u t) : symmetricRelay ε w₀ u t = true :=
  delayedRelay_eq_true_of_right_le (-ε) w₀ ht hu

/-- One-sided lower-branch invariance: if `w₀ = false` and `u τ < ρ₂` for all `τ ∈ [0, t]`, then
`delayedRelay ρ₁ ρ₂ w₀ u t = false`. -/
theorem delayedRelay_eq_false_of_forall_lt {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {t : ℝ}
    (hw₀ : w₀ = false) (hu : ∀ τ ∈ Set.Icc 0 t, u τ < ρ₂) :
    delayedRelay ρ₁ ρ₂ w₀ u t = false := by
  by_cases hne : (relayHitSet ρ₁ ρ₂ u t).Nonempty
  · rw [delayedRelay_of_nonempty hne, decide_eq_false_iff_not, not_le]
    exact hu _ (sSup_relayHitSet_mem_Icc hne)
  · rw [delayedRelay_of_not_nonempty hne, hw₀]

/-- One-sided upper-branch invariance: if `w₀ = true`, `u` is continuous on `[0, t]`, and
`ρ₁ < u τ` for all `τ ∈ [0, t]`, then `delayedRelay ρ₁ ρ₂ w₀ u t = true`. -/
theorem delayedRelay_eq_true_of_forall_gt {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {t : ℝ}
    (hw₀ : w₀ = true) (hu_cont : ContinuousOn u (Set.Icc 0 t))
    (hu : ∀ τ ∈ Set.Icc 0 t, ρ₁ < u τ) : delayedRelay ρ₁ ρ₂ w₀ u t = true := by
  by_cases hne : (relayHitSet ρ₁ ρ₂ u t).Nonempty
  · have hmem := sSup_mem_relayHitSet hu_cont hne
    rw [delayedRelay_of_nonempty hne, decide_eq_true_eq]
    exact hmem.2.resolve_left (not_le_of_gt (hu _ hmem.1))
  · rw [delayedRelay_of_not_nonempty hne, hw₀]

/-! ### 4. Volterra causality and strict deadzone constancy -/

/-- Volterra causality of `relayHitSet` on `[0, t]`. -/
theorem relayHitSet_congr {ρ₁ ρ₂ : ℝ} {u₁ u₂ : ℝ → ℝ} {t : ℝ}
    (h : Set.EqOn u₁ u₂ (Set.Icc 0 t)) : relayHitSet ρ₁ ρ₂ u₁ t = relayHitSet ρ₁ ρ₂ u₂ t := by
  ext τ; exact and_congr_right fun hτ ↦ by rw [h hτ]

/-- Volterra causality of `delayedRelay`: inputs agreeing on `[0, t]` produce equal outputs at
`t`. -/
theorem delayedRelay_congr {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u₁ u₂ : ℝ → ℝ} {t : ℝ}
    (h : Set.EqOn u₁ u₂ (Set.Icc 0 t)) :
    delayedRelay ρ₁ ρ₂ w₀ u₁ t = delayedRelay ρ₁ ρ₂ w₀ u₂ t := by
  have hset := relayHitSet_congr (ρ₁ := ρ₁) (ρ₂ := ρ₂) h
  by_cases hne : (relayHitSet ρ₁ ρ₂ u₁ t).Nonempty
  · have hne₂ : (relayHitSet ρ₁ ρ₂ u₂ t).Nonempty := hset ▸ hne
    rw [delayedRelay_of_nonempty hne, delayedRelay_of_nonempty hne₂, hset,
      h (sSup_relayHitSet_mem_Icc hne₂)]
  · rw [delayedRelay_of_not_nonempty hne, delayedRelay_of_not_nonempty (hset ▸ hne)]

/-- Volterra causality of `symmetricRelay` on `[0, t]`. -/
theorem symmetricRelay_congr {ε : ℝ} {w₀ : Bool} {u₁ u₂ : ℝ → ℝ} {t : ℝ}
    (h : Set.EqOn u₁ u₂ (Set.Icc 0 t)) :
    symmetricRelay ε w₀ u₁ t = symmetricRelay ε w₀ u₂ t := delayedRelay_congr h

/-- Volterra causality of `relaySelect` on `[0, t]`. -/
theorem relaySelect_congr {α : Type*} {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {y₁ y₂ : α} {u₁ u₂ : ℝ → ℝ}
    {t : ℝ} (h : Set.EqOn u₁ u₂ (Set.Icc 0 t)) :
    relaySelect ρ₁ ρ₂ w₀ y₁ y₂ u₁ t = relaySelect ρ₁ ρ₂ w₀ y₁ y₂ u₂ t := by
  simp [relaySelect_apply, delayedRelay_congr h]

/-- If `u` stays strictly inside `(ρ₁, ρ₂)` on `(a, b]` with `a ≤ b`, then
`relayHitSet ρ₁ ρ₂ u b = relayHitSet ρ₁ ρ₂ u a`. -/
theorem relayHitSet_eq_of_mem_Ioo_on_Ioc {ρ₁ ρ₂ : ℝ} {u : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : ∀ τ ∈ Set.Ioc a b, ρ₁ < u τ ∧ u τ < ρ₂) :
    relayHitSet ρ₁ ρ₂ u b = relayHitSet ρ₁ ρ₂ u a := by
  refine Subset.antisymm (fun τ hτ ↦ ⟨⟨hτ.1.1, ?_⟩, hτ.2⟩) (relayHitSet_mono_time hab)
  by_contra! haτ
  obtain ⟨h₁, h₂⟩ := hu τ ⟨haτ, hτ.1.2⟩
  rcases hτ.2 with hle | hge <;> linarith

/-- Deadzone constancy of `delayedRelay`: if `a ≤ b` and `ρ₁ < u τ < ρ₂` for all `τ ∈ (a, b]`,
then `delayedRelay ρ₁ ρ₂ w₀ u b = delayedRelay ρ₁ ρ₂ w₀ u a`. -/
theorem delayedRelay_eq_of_mem_Ioo_on_Ioc {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : ∀ τ ∈ Set.Ioc a b, ρ₁ < u τ ∧ u τ < ρ₂) :
    delayedRelay ρ₁ ρ₂ w₀ u b = delayedRelay ρ₁ ρ₂ w₀ u a := by
  have hset := relayHitSet_eq_of_mem_Ioo_on_Ioc hab hu
  by_cases hne : (relayHitSet ρ₁ ρ₂ u a).Nonempty
  · rw [delayedRelay_of_nonempty (hset.symm ▸ hne), delayedRelay_of_nonempty hne, hset]
  · rw [delayedRelay_of_not_nonempty (hset.symm ▸ hne), delayedRelay_of_not_nonempty hne]

/-- Deadzone constancy across `[a, b]`: if `ρ₁ < u τ < ρ₂` for all `τ ∈ (a, b]`, then
`delayedRelay ρ₁ ρ₂ w₀ u t = delayedRelay ρ₁ ρ₂ w₀ u a` for every `t ∈ [a, b]`. -/
theorem delayedRelay_eq_on_Icc_of_mem_Ioo_on_Ioc {ρ₁ ρ₂ : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ τ ∈ Set.Ioc a b, ρ₁ < u τ ∧ u τ < ρ₂) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    delayedRelay ρ₁ ρ₂ w₀ u t = delayedRelay ρ₁ ρ₂ w₀ u a :=
  delayedRelay_eq_of_mem_Ioo_on_Ioc ht.1 fun τ hτ ↦ hu τ ⟨hτ.1, hτ.2.trans ht.2⟩

/-- Symmetric deadzone constancy: if `a ≤ b` and `|u τ| < ε` for all `τ ∈ (a, b]`, then
`symmetricRelay ε w₀ u b = symmetricRelay ε w₀ u a`. -/
theorem symmetricRelay_eq_of_abs_lt_on_Ioc {ε : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : ∀ τ ∈ Set.Ioc a b, |u τ| < ε) :
    symmetricRelay ε w₀ u b = symmetricRelay ε w₀ u a :=
  delayedRelay_eq_of_mem_Ioo_on_Ioc hab fun τ hτ ↦ abs_lt.mp (hu τ hτ)

/-- Symmetric deadzone constancy across `[a, b]`: if `|u τ| < ε` on `(a, b]`, then
`symmetricRelay ε w₀ u t = symmetricRelay ε w₀ u a` for all `t ∈ [a, b]`. -/
theorem symmetricRelay_eq_on_Icc_of_abs_lt_on_Ioc {ε : ℝ} {w₀ : Bool} {u : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ τ ∈ Set.Ioc a b, |u τ| < ε) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    symmetricRelay ε w₀ u t = symmetricRelay ε w₀ u a :=
  symmetricRelay_eq_of_abs_lt_on_Ioc ht.1 fun τ hτ ↦ hu τ ⟨hτ.1, hτ.2.trans ht.2⟩

/-! ### 5. Concatenation semigroup law and rate-independence -/

/-- Exact time-shift concatenation semigroup law for `PaperLib.Dynamics.delayedRelay`: for `0 ≤ t₁`
and `0 ≤ s`, evolving up to `t₁ + s` equals evolving over `s` from `delayedRelay ρ₁ ρ₂ w₀ u t₁`
under the shifted input `r ↦ u (t₁ + r)`. -/
theorem delayedRelay_add {ρ₁ ρ₂ : ℝ} (w₀ : Bool) (u : ℝ → ℝ) {t₁ s : ℝ}
    (ht₁ : 0 ≤ t₁) (hs : 0 ≤ s) :
    delayedRelay ρ₁ ρ₂ w₀ u (t₁ + s) =
      delayedRelay ρ₁ ρ₂ (delayedRelay ρ₁ ρ₂ w₀ u t₁) (fun r ↦ u (t₁ + r)) s := by
  by_cases hB : (relayHitSet ρ₁ ρ₂ (fun r ↦ u (t₁ + r)) s).Nonempty
  · rcases hB with ⟨r₀, hr₀⟩
    have hC : (relayHitSet ρ₁ ρ₂ u (t₁ + s)).Nonempty :=
      ⟨t₁ + r₀, ⟨by linarith [hr₀.1.1], by linarith [hr₀.1.2]⟩, hr₀.2⟩
    have hsup : sSup (relayHitSet ρ₁ ρ₂ u (t₁ + s)) =
        t₁ + sSup (relayHitSet ρ₁ ρ₂ (fun r ↦ u (t₁ + r)) s) := by
      apply le_antisymm
      · refine csSup_le hC fun τ hτ ↦ ?_
        by_cases hτt₁ : τ ≤ t₁
        · linarith [hr₀.1.1.trans (le_csSup (bddAbove_relayHitSet ρ₁ ρ₂ _ s) hr₀)]
        · push Not at hτt₁
          have hmemB : τ - t₁ ∈ relayHitSet ρ₁ ρ₂ (fun r ↦ u (t₁ + r)) s :=
            ⟨⟨by linarith, by linarith [hτ.1.2]⟩, by simpa [add_sub_cancel] using hτ.2⟩
          linarith [le_csSup (bddAbove_relayHitSet ρ₁ ρ₂ _ s) hmemB]
      · have hle_sub : sSup (relayHitSet ρ₁ ρ₂ (fun r ↦ u (t₁ + r)) s) ≤
            sSup (relayHitSet ρ₁ ρ₂ u (t₁ + s)) - t₁ := by
          refine csSup_le ⟨r₀, hr₀⟩ fun r hr ↦ ?_
          have hrC : t₁ + r ∈ relayHitSet ρ₁ ρ₂ u (t₁ + s) :=
            ⟨⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩, hr.2⟩
          linarith [le_csSup (bddAbove_relayHitSet ρ₁ ρ₂ u (t₁ + s)) hrC]
        linarith
    rw [delayedRelay_of_nonempty hC, delayedRelay_of_nonempty ⟨r₀, hr₀⟩, hsup]
  · rw [delayedRelay_of_not_nonempty hB]
    have hCA : relayHitSet ρ₁ ρ₂ u (t₁ + s) = relayHitSet ρ₁ ρ₂ u t₁ := by
      refine Subset.antisymm (fun τ hτ ↦ ⟨⟨hτ.1.1, ?_⟩, hτ.2⟩)
        (relayHitSet_mono_time (by linarith))
      by_contra! hlt
      exact hB ⟨τ - t₁, ⟨⟨by linarith, by linarith [hτ.1.2]⟩, by simpa [add_sub_cancel] using hτ.2⟩⟩
    by_cases hA : (relayHitSet ρ₁ ρ₂ u t₁).Nonempty
    · rw [delayedRelay_of_nonempty (hCA.symm ▸ hA), delayedRelay_of_nonempty hA, hCA]
    · rw [delayedRelay_of_not_nonempty (hCA.symm ▸ hA), delayedRelay_of_not_nonempty hA]

/-- Semigroup concatenation law for `PaperLib.Dynamics.symmetricRelay`. -/
theorem symmetricRelay_add {ε : ℝ} (w₀ : Bool) (u : ℝ → ℝ) {t₁ s : ℝ}
    (ht₁ : 0 ≤ t₁) (hs : 0 ≤ s) :
    symmetricRelay ε w₀ u (t₁ + s) =
      symmetricRelay ε (symmetricRelay ε w₀ u t₁) (fun r ↦ u (t₁ + r)) s :=
  delayedRelay_add w₀ u ht₁ hs

/-- Semigroup concatenation law for `PaperLib.Dynamics.relaySelect`. -/
theorem relaySelect_add {α : Type*} {ρ₁ ρ₂ : ℝ} (w₀ : Bool) (y₁ y₂ : α) (u : ℝ → ℝ) {t₁ s : ℝ}
    (ht₁ : 0 ≤ t₁) (hs : 0 ≤ s) :
    relaySelect ρ₁ ρ₂ w₀ y₁ y₂ u (t₁ + s) =
      relaySelect ρ₁ ρ₂ (delayedRelay ρ₁ ρ₂ w₀ u t₁) y₁ y₂ (fun r ↦ u (t₁ + r)) s := by
  simp [relaySelect_apply, delayedRelay_add w₀ u ht₁ hs]

/-- Rate-independence of `PaperLib.Dynamics.delayedRelay`: for any continuous monotone
non-decreasing time reparametrization `φ` on `[0, S]` with `φ 0 = 0`, reparametrizing the input
preserves the relay output at every `s ∈ [0, S]`. -/
theorem delayedRelay_comp_monotone {ρ₁ ρ₂ : ℝ} (w₀ : Bool) (u : ℝ → ℝ) {φ : ℝ → ℝ} {S s : ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 S)) (hφ_mono : MonotoneOn φ (Set.Icc 0 S))
    (hφ0 : φ 0 = 0) (hs : s ∈ Set.Icc 0 S) :
    delayedRelay ρ₁ ρ₂ w₀ (u ∘ φ) s = delayedRelay ρ₁ ρ₂ w₀ u (φ s) := by
  have hs_sub : Set.Icc 0 s ⊆ Set.Icc 0 S := fun r hr ↦ ⟨hr.1, hr.2.trans hs.2⟩
  have hφ_cont_s : ContinuousOn φ (Set.Icc 0 s) := hφ_cont.mono hs_sub
  have himg_Icc : φ '' Set.Icc 0 s = Set.Icc 0 (φ s) := by
    refine Subset.antisymm ?_ (by simpa [hφ0] using intermediate_value_Icc hs.1 hφ_cont_s)
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨hφ0 ▸ hφ_mono ⟨le_rfl, hs.1.trans hs.2⟩ (hs_sub hr) hr.1,
      hφ_mono (hs_sub hr) hs hr.2⟩
  have himg_hit : φ '' relayHitSet ρ₁ ρ₂ (u ∘ φ) s = relayHitSet ρ₁ ρ₂ u (φ s) := by
    ext τ
    refine ⟨fun ⟨r, hr, hEq⟩ ↦ hEq ▸ ⟨himg_Icc ▸ mem_image_of_mem φ hr.1, hr.2⟩, fun hτ ↦ ?_⟩
    rcases (himg_Icc.symm ▸ hτ.1 : τ ∈ φ '' Set.Icc 0 s) with ⟨r, hr, rfl⟩
    exact ⟨r, ⟨hr, hτ.2⟩, rfl⟩
  by_cases hH₁ : (relayHitSet ρ₁ ρ₂ (u ∘ φ) s).Nonempty
  · have hH₂ : (relayHitSet ρ₁ ρ₂ u (φ s)).Nonempty := himg_hit ▸ hH₁.image φ
    have hsup : φ (sSup (relayHitSet ρ₁ ρ₂ (u ∘ φ) s)) = sSup (relayHitSet ρ₁ ρ₂ u (φ s)) := by
      have hr_mem : sSup (relayHitSet ρ₁ ρ₂ (u ∘ φ) s) ∈ Set.Icc 0 s :=
        sSup_relayHitSet_mem_Icc hH₁
      apply le_antisymm
      · by_contra! hlt
        have hnhds : {r | sSup (relayHitSet ρ₁ ρ₂ u (φ s)) < φ r} ∈
            𝓝[Set.Icc 0 s] (sSup (relayHitSet ρ₁ ρ₂ (u ∘ φ) s)) :=
          (hφ_cont_s _ hr_mem).eventually (isOpen_Ioi.mem_nhds hlt)
        rw [Metric.mem_nhdsWithin_iff] at hnhds
        rcases hnhds with ⟨δ, hδ_pos, hball⟩
        obtain ⟨r, hrH₁, hr_gt⟩ := exists_lt_of_lt_csSup hH₁ (sub_lt_self _ hδ_pos)
        have hr_le := le_csSup (bddAbove_relayHitSet ρ₁ ρ₂ (u ∘ φ) s) hrH₁
        have hdist : r ∈ Metric.ball (sSup (relayHitSet ρ₁ ρ₂ (u ∘ φ) s)) δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
        have hφr_mem : φ r ∈ relayHitSet ρ₁ ρ₂ u (φ s) := himg_hit ▸ mem_image_of_mem φ hrH₁
        exact not_lt_of_ge (le_csSup (bddAbove_relayHitSet ρ₁ ρ₂ u (φ s)) hφr_mem)
          (hball ⟨hdist, hrH₁.1⟩)
      · refine csSup_le hH₂ ?_
        rw [← himg_hit]
        rintro _ ⟨r, hr, rfl⟩
        exact hφ_mono (hs_sub hr.1) (hs_sub hr_mem)
          (le_csSup (bddAbove_relayHitSet ρ₁ ρ₂ (u ∘ φ) s) hr)
    rw [delayedRelay_of_nonempty hH₁, delayedRelay_of_nonempty hH₂, Function.comp_apply, hsup]
  · have hH₂ : ¬ (relayHitSet ρ₁ ρ₂ u (φ s)).Nonempty := by
      rw [← himg_hit, image_nonempty]; exact hH₁
    rw [delayedRelay_of_not_nonempty hH₁, delayedRelay_of_not_nonempty hH₂]

/-- Rate-independence of `PaperLib.Dynamics.symmetricRelay`. -/
theorem symmetricRelay_comp_monotone {ε : ℝ} (w₀ : Bool) (u : ℝ → ℝ) {φ : ℝ → ℝ} {S s : ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 S)) (hφ_mono : MonotoneOn φ (Set.Icc 0 S))
    (hφ0 : φ 0 = 0) (hs : s ∈ Set.Icc 0 S) :
    symmetricRelay ε w₀ (u ∘ φ) s = symmetricRelay ε w₀ u (φ s) :=
  delayedRelay_comp_monotone w₀ u hφ_cont hφ_mono hφ0 hs

/-- Rate-independence of `PaperLib.Dynamics.relaySelect`. -/
theorem relaySelect_comp_monotone {α : Type*} {ρ₁ ρ₂ : ℝ} (w₀ : Bool) (y₁ y₂ : α) (u : ℝ → ℝ)
    {φ : ℝ → ℝ} {S s : ℝ} (hφ_cont : ContinuousOn φ (Set.Icc 0 S))
    (hφ_mono : MonotoneOn φ (Set.Icc 0 S)) (hφ0 : φ 0 = 0) (hs : s ∈ Set.Icc 0 S) :
    relaySelect ρ₁ ρ₂ w₀ y₁ y₂ (u ∘ φ) s = relaySelect ρ₁ ρ₂ w₀ y₁ y₂ u (φ s) := by
  simp [relaySelect_apply, delayedRelay_comp_monotone w₀ u hφ_cont hφ_mono hφ0 hs]

/-! ### 6. Order monotonicity and reflection duality -/

/-- Order monotonicity of `PaperLib.Dynamics.delayedRelay` with respect to `(u, w₀)`: if `ρ₁ < ρ₂`,
`w₀₁ ≤ w₀₂`, `u₂` is continuous on `[0, t]`, and `u₁ ≤ u₂` on `[0, t]`, then
`delayedRelay ρ₁ ρ₂ w₀₁ u₁ t ≤ delayedRelay ρ₁ ρ₂ w₀₂ u₂ t`. -/
theorem delayedRelay_mono {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) {w₀₁ w₀₂ : Bool} (hw₀ : w₀₁ ≤ w₀₂)
    {u₁ u₂ : ℝ → ℝ} {t : ℝ} (hu₂ : ContinuousOn u₂ (Set.Icc 0 t))
    (hu : ∀ τ ∈ Set.Icc 0 t, u₁ τ ≤ u₂ τ) :
    delayedRelay ρ₁ ρ₂ w₀₁ u₁ t ≤ delayedRelay ρ₁ ρ₂ w₀₂ u₂ t := by
  rw [Bool.le_iff_imp]; intro h₁
  by_cases hH₁ : (relayHitSet ρ₁ ρ₂ u₁ t).Nonempty
  · rw [delayedRelay_of_nonempty hH₁, decide_eq_true_eq] at h₁
    set τ₁ := sSup (relayHitSet ρ₁ ρ₂ u₁ t)
    have hτ₁_Icc : τ₁ ∈ Set.Icc 0 t := sSup_relayHitSet_mem_Icc hH₁
    have hτ₁_H₂ : τ₁ ∈ relayHitSet ρ₁ ρ₂ u₂ t := ⟨hτ₁_Icc, Or.inr (h₁.trans (hu τ₁ hτ₁_Icc))⟩
    have hH₂ : (relayHitSet ρ₁ ρ₂ u₂ t).Nonempty := ⟨τ₁, hτ₁_H₂⟩
    have hτ₂_mem := sSup_mem_relayHitSet hu₂ hH₂
    rw [delayedRelay_of_nonempty hH₂, decide_eq_true_eq]
    rcases hτ₂_mem.2 with h₂_left | h₂_right
    · exfalso
      have hτ₂_H₁ : sSup (relayHitSet ρ₁ ρ₂ u₂ t) ∈ relayHitSet ρ₁ ρ₂ u₁ t :=
        ⟨hτ₂_mem.1, Or.inl ((hu _ hτ₂_mem.1).trans h₂_left)⟩
      have heq : τ₁ = sSup (relayHitSet ρ₁ ρ₂ u₂ t) :=
        le_antisymm (le_csSup (bddAbove_relayHitSet ρ₁ ρ₂ u₂ t) hτ₁_H₂)
          (le_csSup (bddAbove_relayHitSet ρ₁ ρ₂ u₁ t) hτ₂_H₁)
      have hu_tau₁ : u₁ τ₁ ≤ ρ₁ := heq ▸ (hu _ hτ₂_mem.1).trans h₂_left
      linarith
    · exact h₂_right
  · rw [delayedRelay_of_not_nonempty hH₁] at h₁
    apply delayedRelay_eq_true_of_forall_gt (Bool.le_iff_imp.mp hw₀ h₁) hu₂
    intro τ hτ
    have hnot : ¬ (u₁ τ ≤ ρ₁ ∨ ρ₂ ≤ u₁ τ) := fun hm ↦ hH₁ ⟨τ, hτ, hm⟩
    push Not at hnot
    exact hnot.1.trans_le (hu τ hτ)

/-- Order monotonicity of `PaperLib.Dynamics.symmetricRelay` for `0 < ε`. -/
theorem symmetricRelay_mono {ε : ℝ} (hε : 0 < ε) {w₀₁ w₀₂ : Bool} (hw₀ : w₀₁ ≤ w₀₂)
    {u₁ u₂ : ℝ → ℝ} {t : ℝ} (hu₂ : ContinuousOn u₂ (Set.Icc 0 t))
    (hu : ∀ τ ∈ Set.Icc 0 t, u₁ τ ≤ u₂ τ) :
    symmetricRelay ε w₀₁ u₁ t ≤ symmetricRelay ε w₀₂ u₂ t :=
  delayedRelay_mono (by linarith) hw₀ hu₂ hu

/-- Order monotonicity of `PaperLib.Dynamics.relaySelect` when `y₁ ≤ y₂` in a preorder. -/
theorem relaySelect_mono {α : Type*} [Preorder α] {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂)
    {w₀₁ w₀₂ : Bool} (hw₀ : w₀₁ ≤ w₀₂) {y₁ y₂ : α} (hy : y₁ ≤ y₂)
    {u₁ u₂ : ℝ → ℝ} {t : ℝ} (hu₂ : ContinuousOn u₂ (Set.Icc 0 t))
    (hu : ∀ τ ∈ Set.Icc 0 t, u₁ τ ≤ u₂ τ) :
    relaySelect ρ₁ ρ₂ w₀₁ y₁ y₂ u₁ t ≤ relaySelect ρ₁ ρ₂ w₀₂ y₁ y₂ u₂ t := by
  have hmono := delayedRelay_mono hρ hw₀ hu₂ hu
  rw [relaySelect_apply, relaySelect_apply]
  cases h₁ : delayedRelay ρ₁ ρ₂ w₀₁ u₁ t <;> cases h₂ : delayedRelay ρ₁ ρ₂ w₀₂ u₂ t
  · simp
  · simpa using hy
  · rw [h₁, h₂] at hmono; exact absurd hmono (by decide)
  · simp

/-- Symmetry of `relayHitSet` under simultaneous sign reflection of input and thresholds. -/
lemma relayHitSet_neg (ρ₁ ρ₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    relayHitSet (-ρ₂) (-ρ₁) (-u) t = relayHitSet ρ₁ ρ₂ u t := by
  ext τ; simp only [mem_relayHitSet_iff, Pi.neg_apply, neg_le_neg_iff, or_comm]

/-- Reflection duality for `PaperLib.Dynamics.delayedRelay`: for `ρ₁ < ρ₂` and `u` continuous on
`[0, t]`, `delayedRelay (-ρ₂) (-ρ₁) (!w₀) (-u) t = !(delayedRelay ρ₁ ρ₂ w₀ u t)`. -/
theorem delayedRelay_neg {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool) {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 t)) :
    delayedRelay (-ρ₂) (-ρ₁) (!w₀) (-u) t = !(delayedRelay ρ₁ ρ₂ w₀ u t) := by
  have hset := relayHitSet_neg ρ₁ ρ₂ u t
  by_cases hne : (relayHitSet ρ₁ ρ₂ u t).Nonempty
  · have hne_neg : (relayHitSet (-ρ₂) (-ρ₁) (-u) t).Nonempty := hset.symm ▸ hne
    have hmem := sSup_mem_relayHitSet hu hne
    rw [delayedRelay_of_nonempty hne_neg, delayedRelay_of_nonempty hne, hset]
    rcases hmem.2 with h₁ | h₂
    · have hn₂ : ¬ (ρ₂ ≤ u (sSup (relayHitSet ρ₁ ρ₂ u t))) := not_le_of_gt (h₁.trans_lt hρ)
      have hn₁ : -ρ₁ ≤ (-u) (sSup (relayHitSet ρ₁ ρ₂ u t)) := by simp [h₁]
      rw [decide_eq_true hn₁, decide_eq_false hn₂]; rfl
    · have hp₁ : ¬ (-ρ₁ ≤ (-u) (sSup (relayHitSet ρ₁ ρ₂ u t))) := by
        simp only [Pi.neg_apply, neg_le_neg_iff, not_le]; exact hρ.trans_le h₂
      rw [decide_eq_false hp₁, decide_eq_true h₂]; rfl
  · rw [delayedRelay_of_not_nonempty (hset.symm ▸ hne), delayedRelay_of_not_nonempty hne]

/-- Reflection duality for `PaperLib.Dynamics.symmetricRelay` when `0 < ε` and `u` is continuous on
`[0, t]`. -/
theorem symmetricRelay_neg {ε : ℝ} (hε : 0 < ε) (w₀ : Bool) {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 t)) :
    symmetricRelay ε (!w₀) (-u) t = !(symmetricRelay ε w₀ u t) := by
  simpa [symmetricRelay_apply, neg_neg] using delayedRelay_neg (by linarith : -ε < ε) w₀ hu

/-! ### 7. Càdlàg regularity, finite switching bounds, and Bochner integrability -/

private lemma exists_right_step_of_eventually {T t : ℝ} (ht : t ∈ Set.Ico 0 T) {P : ℝ → Prop}
    (hev : ∀ᶠ x in 𝓝[Set.Icc 0 T] t, P x) :
    ∃ δ > 0, t + δ ≤ T ∧ ∀ τ ∈ Set.Icc t (t + δ), P τ := by
  have hmem : {x | P x} ∈ 𝓝[Set.Icc 0 T] t := hev
  rw [Metric.mem_nhdsWithin_iff] at hmem
  rcases hmem with ⟨η, hη_pos, hball⟩
  refine ⟨min (η / 2) (T - t), lt_min (half_pos hη_pos) (sub_pos.mpr ht.2),
    by linarith [min_le_right (η / 2) (T - t)], fun τ hτ ↦ hball ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
    linarith [hτ.2, min_le_left (η / 2) (T - t)]
  · exact ⟨ht.1.trans hτ.1, hτ.2.trans (by linarith [min_le_right (η / 2) (T - t)])⟩

/-- Right-local constancy of `PaperLib.Dynamics.delayedRelay` at every `t ∈ [0, T)` for continuous
`u` on `[0, T]` and `ρ₁ < ρ₂`. -/
theorem exists_Icc_delayedRelay_eq_of_mem_Ico {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool)
    {u : ℝ → ℝ} {T t : ℝ} (hu : ContinuousOn u (Set.Icc 0 T)) (ht : t ∈ Set.Ico 0 T) :
    ∃ δ > 0, t + δ ≤ T ∧
      ∀ s ∈ Set.Icc t (t + δ), delayedRelay ρ₁ ρ₂ w₀ u s = delayedRelay ρ₁ ρ₂ w₀ u t := by
  have hcont_t := hu t ⟨ht.1, ht.2.le⟩
  by_cases hleft : u t ≤ ρ₁
  · obtain ⟨δ, hδ, hδT, hP⟩ := exists_right_step_of_eventually ht
      (hcont_t.eventually (isOpen_Iio.mem_nhds (hleft.trans_lt hρ)))
    refine ⟨δ, hδ, hδT, fun s hs ↦ ?_⟩
    rw [show s = t + (s - t) from (add_sub_cancel t s).symm,
      delayedRelay_add w₀ u ht.1 (sub_nonneg.mpr hs.1),
      delayedRelay_eq_false_of_le_left hρ w₀ ht.1 hleft]
    exact delayedRelay_eq_false_of_forall_lt rfl
      fun r hr ↦ hP (t + r) ⟨by linarith [hr.1], by linarith [hr.2, hs.2]⟩
  · push Not at hleft
    by_cases hright : ρ₂ ≤ u t
    · obtain ⟨δ, hδ, hδT, hP⟩ := exists_right_step_of_eventually ht
        (hcont_t.eventually (isOpen_Ioi.mem_nhds (hρ.trans_le hright)))
      refine ⟨δ, hδ, hδT, fun s hs ↦ ?_⟩
      rw [show s = t + (s - t) from (add_sub_cancel t s).symm,
        delayedRelay_add w₀ u ht.1 (sub_nonneg.mpr hs.1),
        delayedRelay_eq_true_of_right_le ρ₁ w₀ ht.1 hright]
      have hu_shift : ContinuousOn (fun r ↦ u (t + r)) (Set.Icc 0 (s - t)) :=
        hu.comp (continuous_const.add continuous_id).continuousOn
          fun r hr ↦ ⟨by linarith [ht.1, hr.1], by linarith [hr.2, hs.2, hδT]⟩
      exact delayedRelay_eq_true_of_forall_gt rfl hu_shift
        fun r hr ↦ hP (t + r) ⟨by linarith [hr.1], by linarith [hr.2, hs.2]⟩
    · push Not at hright
      obtain ⟨δ, hδ, hδT, hP⟩ := exists_right_step_of_eventually ht
        (hcont_t.eventually (isOpen_Ioo.mem_nhds ⟨hleft, hright⟩))
      exact ⟨δ, hδ, hδT, fun s hs ↦ delayedRelay_eq_of_mem_Ioo_on_Ioc hs.1
        fun τ hτ ↦ hP τ ⟨hτ.1.le, hτ.2.trans hs.2⟩⟩

/-- Right-neighborhood eventual constancy (`𝓝[Set.Ici t] t`) of `PaperLib.Dynamics.delayedRelay`
at every `t ∈ [0, T)`. -/
theorem eventuallyEq_nhdsWithin_Ici_delayedRelay {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool)
    {u : ℝ → ℝ} {T t : ℝ} (hu : ContinuousOn u (Set.Icc 0 T)) (ht : t ∈ Set.Ico 0 T) :
    delayedRelay ρ₁ ρ₂ w₀ u =ᶠ[𝓝[Set.Ici t] t] fun _ ↦ delayedRelay ρ₁ ρ₂ w₀ u t := by
  obtain ⟨δ, hδ_pos, _, hconst⟩ := exists_Icc_delayedRelay_eq_of_mem_Ico hρ w₀ hu ht
  exact Filter.eventually_of_mem (Icc_mem_nhdsGE (by linarith : t < t + δ)) hconst

/-- Càdlàg right-continuity of `PaperLib.Dynamics.delayedRelay` on `[0, T)`. -/
theorem continuousWithinAt_Ici_delayedRelay {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool)
    {u : ℝ → ℝ} {T t : ℝ} (hu : ContinuousOn u (Set.Icc 0 T)) (ht : t ∈ Set.Ico 0 T) :
    ContinuousWithinAt (delayedRelay ρ₁ ρ₂ w₀ u) (Set.Ici t) t :=
  continuousWithinAt_const.congr_of_eventuallyEq
    (eventuallyEq_nhdsWithin_Ici_delayedRelay hρ w₀ hu ht) rfl

private lemma exists_hit_of_delayedRelay_switch {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool)
    {u : ℝ → ℝ} {T a b : ℝ} (hu : ContinuousOn u (Set.Icc 0 T))
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a < b)
    (hsw : delayedRelay ρ₁ ρ₂ w₀ u a ≠ delayedRelay ρ₁ ρ₂ w₀ u b) :
    ∃ s ∈ Set.Ioc a b, if delayedRelay ρ₁ ρ₂ w₀ u b then ρ₂ ≤ u s else u s ≤ ρ₁ := by
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hb_eq : b = a + (b - a) := (add_sub_cancel a b).symm
  cases hwb : delayedRelay ρ₁ ρ₂ w₀ u b
  · have hwa : delayedRelay ρ₁ ρ₂ w₀ u a = true := by
      cases hwa' : delayedRelay ρ₁ ρ₂ w₀ u a; · exact absurd (hwa'.trans hwb.symm) hsw
      rfl
    have hua_gt : ρ₁ < u a := by_contra fun hle ↦ Bool.noConfusion
      (hwa.symm.trans (delayedRelay_eq_false_of_le_left hρ w₀ ha.1 (not_lt.mp hle)))
    by_contra! hall
    have hu_shift : ContinuousOn (fun r ↦ u (a + r)) (Set.Icc 0 (b - a)) :=
      hu.comp (continuous_const.add continuous_id).continuousOn
        fun r hr ↦ ⟨by linarith [ha.1, hr.1], by linarith [hb.2, hr.2]⟩
    have htrue : delayedRelay ρ₁ ρ₂ w₀ u b = true := by
      rw [hb_eq, delayedRelay_add w₀ u ha.1 hsub, hwa]
      refine delayedRelay_eq_true_of_forall_gt rfl hu_shift fun r hr ↦ ?_
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos; · simpa using hua_gt
      simpa using hall (a + r) ⟨by linarith, by linarith [hr.2]⟩
    exact Bool.noConfusion (hwb.symm.trans htrue)
  · have hwa : delayedRelay ρ₁ ρ₂ w₀ u a = false := by
      cases hwa' : delayedRelay ρ₁ ρ₂ w₀ u a; · rfl
      exact absurd (hwa'.trans hwb.symm) hsw
    have hua_lt : u a < ρ₂ := by_contra fun hge ↦ Bool.noConfusion
      (hwa.symm.trans (delayedRelay_eq_true_of_right_le ρ₁ w₀ ha.1 (not_lt.mp hge)))
    by_contra! hall
    have hfalse : delayedRelay ρ₁ ρ₂ w₀ u b = false := by
      rw [hb_eq, delayedRelay_add w₀ u ha.1 hsub, hwa]
      refine delayedRelay_eq_false_of_forall_lt rfl fun r hr ↦ ?_
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos; · simpa using hua_lt
      simpa using hall (a + r) ⟨by linarith, by linarith [hr.2]⟩
    exact Bool.noConfusion (hwb.symm.trans hfalse)

private lemma step_sum_le_of_gap_fin {n : ℕ} {s : Fin (n + 1) → ℝ} {δ : ℝ}
    (hgap : ∀ i : Fin n, δ ≤ s i.succ - s i.castSucc) :
    (n : ℝ) * δ ≤ s (Fin.last n) - s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (s := fun i ↦ s i.castSucc) fun i ↦ hgap i.castSucc
    have h₂ := hgap (Fin.last n)
    simp only [Fin.castSucc_zero, Fin.succ_last] at h₁ h₂
    push_cast; linarith

/-- Uniform modulus bound on alternating switching chains: if `ρ₁ < ρ₂`, `u` is continuous on
`[0, T]`, and `δ > 0` satisfies `|x - y| < δ → |u x - u y| < ρ₂ - ρ₁` on `[0, T]`, then any
strictly increasing chain `t : Fin (m + 1) → ℝ` in `[0, T]` along which `delayedRelay` alternates
satisfies `((m - 1 : ℕ) : ℝ) * δ ≤ T` and `m ≤ Nat.floor (T / δ) + 1`. -/
theorem alternating_delayedRelay_chain_bound {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool)
    {u : ℝ → ℝ} {T δ : ℝ} (hu : ContinuousOn u (Set.Icc 0 T)) (hδ : 0 < δ)
    (hosc : ∀ x ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc 0 T, |x - y| < δ → |u x - u y| < ρ₂ - ρ₁)
    {m : ℕ} {t : Fin (m + 1) → ℝ} (ht_mono : StrictMono t)
    (ht_mem : ∀ i : Fin (m + 1), t i ∈ Set.Icc 0 T)
    (halt : ∀ i : Fin m,
      delayedRelay ρ₁ ρ₂ w₀ u (t i.castSucc) ≠ delayedRelay ρ₁ ρ₂ w₀ u (t i.succ)) :
    ((m - 1 : ℕ) : ℝ) * δ ≤ T ∧ m ≤ Nat.floor (T / δ) + 1 := by
  have hT_nonneg : 0 ≤ T := (ht_mem 0).1.trans (ht_mem 0).2
  rcases m with _ | _ | k
  · simp [hT_nonneg]
  · simp [hT_nonneg]
  · classical
    have hex (i : Fin (k + 2)) :
        ∃ s ∈ Set.Ioc (t i.castSucc) (t i.succ),
          if delayedRelay ρ₁ ρ₂ w₀ u (t i.succ) then ρ₂ ≤ u s else u s ≤ ρ₁ :=
      exists_hit_of_delayedRelay_switch hρ w₀ hu (ht_mem i.castSucc) (ht_mem i.succ)
        (ht_mono Fin.castSucc_lt_succ) (halt i)
    choose s hs_Ioc hs_val using hex
    have hs_Icc (i : Fin (k + 2)) : s i ∈ Set.Icc 0 T :=
      ⟨(ht_mem i.castSucc).1.trans (hs_Ioc i).1.le, (hs_Ioc i).2.trans (ht_mem i.succ).2⟩
    have hgap (j : Fin (k + 1)) : δ ≤ s j.succ - s j.castSucc := by
      have hsucc_eq : j.castSucc.succ = j.succ.castSucc := by ext; simp
      have hs₁_lt_s₂ : s j.castSucc < s j.succ :=
        (hs_Ioc j.castSucc).2.trans_lt (hsucc_eq ▸ (hs_Ioc j.succ).1)
      have hsw_succ : delayedRelay ρ₁ ρ₂ w₀ u (t j.castSucc.succ) ≠
          delayedRelay ρ₁ ρ₂ w₀ u (t j.succ.succ) := by rw [hsucc_eq]; exact halt j.succ
      have hu_diff : ρ₂ - ρ₁ ≤ |u (s j.succ) - u (s j.castSucc)| := by
        have hv₁ := hs_val j.castSucc; have hv₂ := hs_val j.succ
        cases hb₁ : delayedRelay ρ₁ ρ₂ w₀ u (t j.castSucc.succ) <;>
          cases hb₂ : delayedRelay ρ₁ ρ₂ w₀ u (t j.succ.succ)
        · exact absurd (hb₁.trans hb₂.symm) hsw_succ
        · rw [hb₁] at hv₁; rw [hb₂] at hv₂; simp only [Bool.false_eq_true, ↓reduceIte] at hv₁ hv₂
          rw [abs_of_nonneg (by linarith)]; linarith
        · rw [hb₁] at hv₁; rw [hb₂] at hv₂; simp only [Bool.false_eq_true, ↓reduceIte] at hv₁ hv₂
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · exact absurd (hb₁.trans hb₂.symm) hsw_succ
      by_contra! hlt_δ
      have habs_lt : |s j.succ - s j.castSucc| < δ := by
        rw [abs_of_pos (sub_pos.mpr hs₁_lt_s₂)]; exact hlt_δ
      linarith [hosc (s j.succ) (hs_Icc j.succ) (s j.castSucc) (hs_Icc j.castSucc) habs_lt]
    have hsum := step_sum_le_of_gap_fin hgap
    have hmul_le : (((k + 2 - 1 : ℕ) : ℝ)) * δ ≤ T := by
      rw [show (k + 2 - 1 : ℕ) = k + 1 by omega]
      linarith [(hs_Icc 0).1, (hs_Icc (Fin.last (k + 1))).2]
    refine ⟨hmul_le, ?_⟩
    have hk_div : ((k + 1 : ℕ) : ℝ) ≤ T / δ := by rw [le_div_iff₀ hδ]; simpa using hmul_le
    have hk_floor : k + 1 ≤ Nat.floor (T / δ) := Nat.le_floor (by exact_mod_cast hk_div)
    omega

/-- Every continuous input on `[0, T]` admits a uniform finite upper bound on the number of switches
along any alternating chain of `PaperLib.Dynamics.delayedRelay` (with `ρ₁ < ρ₂`). -/
theorem exists_bound_alternating_delayedRelay_chain {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool)
    {u : ℝ → ℝ} {T : ℝ} (hu : ContinuousOn u (Set.Icc 0 T)) :
    ∃ N : ℕ, ∀ (m : ℕ) (t : Fin (m + 1) → ℝ), StrictMono t →
      (∀ i, t i ∈ Set.Icc 0 T) →
      (∀ i : Fin m,
        delayedRelay ρ₁ ρ₂ w₀ u (t i.castSucc) ≠ delayedRelay ρ₁ ρ₂ w₀ u (t i.succ)) →
      m ≤ N := by
  obtain ⟨δ, hδ_pos, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hu) (ρ₂ - ρ₁) (sub_pos.mpr hρ)
  refine ⟨Nat.floor (T / δ) + 1, fun m t ht_mono ht_mem halt ↦
    (alternating_delayedRelay_chain_bound hρ w₀ hu hδ_pos ?_ ht_mono ht_mem halt).2⟩
  intro x hx y hy hxy
  simpa [Real.dist_eq] using hosc x hx y hy hxy

/-- Finite jump-set theorem: for `ρ₁ < ρ₂` and `u` continuous on `[0, T]`, there exists a finite set
`F : Finset ℝ` contained in `[0, T]` outside which `delayedRelay ρ₁ ρ₂ w₀ u` is locally constant at
every interior point `t ∈ (0, T) \ F`. -/
theorem exists_finset_locallyConstant_delayedRelay {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool)
    {u : ℝ → ℝ} {T : ℝ} (hu : ContinuousOn u (Set.Icc 0 T)) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Set.Icc 0 T ∧
      ∀ t ∈ Set.Ioo 0 T \ (F : Set ℝ),
        delayedRelay ρ₁ ρ₂ w₀ u =ᶠ[𝓝 t] fun _ ↦ delayedRelay ρ₁ ρ₂ w₀ u t := by
  classical
  set w := delayedRelay ρ₁ ρ₂ w₀ u
  set J : Set ℝ := {t ∈ Set.Ioo 0 T | ¬ (w =ᶠ[𝓝 t] fun _ ↦ w t)}
  have hJ_fin : J.Finite := by
    by_contra hJ_inf
    rw [Set.not_finite] at hJ_inf
    obtain ⟨N, hN_bound⟩ := exists_bound_alternating_delayedRelay_chain hρ w₀ hu
    obtain ⟨S, hSJ, hScard⟩ := hJ_inf.exists_subset_card_eq (N + 2)
    let xEmb := S.orderEmbOfFin hScard
    let x : Fin (N + 2) → ℝ := fun k ↦ xEmb k
    have hx_mono : StrictMono x := xEmb.strictMono
    have hx_J (k : Fin (N + 2)) : x k ∈ J := hSJ (S.orderEmbOfFin_mem hScard k)
    let xPad : ℕ → ℝ | 0 => 0 | j + 1 => if hj : j < N + 2 then x ⟨j, hj⟩ else T
    have hxPad_step (j : ℕ) (hj : j < N + 3) : xPad j < xPad (j + 1) := by
      rcases j with _ | m
      · have h0 : 0 < N + 2 := by omega
        simpa [xPad, h0] using (hx_J ⟨0, h0⟩).1.1
      · have hm : m < N + 2 := by omega
        simp only [xPad, hm, ↓reduceDIte]; split_ifs with hm1
        · exact hx_mono (by rw [Fin.lt_def]; dsimp; omega)
        · exact (hx_J ⟨m, hm⟩).1.2
    let L : Fin (N + 2) → ℝ := fun k ↦ (xPad k.val + xPad (k.val + 1)) / 2
    let R : Fin (N + 2) → ℝ := fun k ↦ (xPad (k.val + 1) + xPad (k.val + 2)) / 2
    have hxPad_mid (k : Fin (N + 2)) : xPad (k.val + 1) = x k := by simp [xPad, k.isLt]
    have hLx (k : Fin (N + 2)) : L k < x k := by
      have hlt := hxPad_step k.val (by omega); dsimp [L]; linarith [hxPad_mid k]
    have hxR (k : Fin (N + 2)) : x k < R k := by
      have hlt := hxPad_step (k.val + 1) (by omega); dsimp [R]; linarith [hxPad_mid k]
    have hL_nonneg (k : Fin (N + 2)) : 0 ≤ L k := by
      have h0 : 0 ≤ xPad k.val := by
        rcases k with ⟨_ | m, hk⟩; · exact le_rfl
        have hm : m < N + 2 := by omega
        simpa [xPad, hm] using (hx_J ⟨m, hm⟩).1.1.le
      dsimp [L]; linarith [hxPad_mid k, (hx_J k).1.1]
    have hR_le_T (k : Fin (N + 2)) : R k ≤ T := by
      have hT : xPad (k.val + 2) ≤ T := by
        change (if hj : k.val + 1 < N + 2 then x ⟨k.val + 1, hj⟩ else T) ≤ T
        split_ifs with hj; · exact (hx_J ⟨k.val + 1, hj⟩).1.2.le
        exact le_rfl
      dsimp [R]; linarith [hxPad_mid k, (hx_J k).1.2]
    have hy_ex (k : Fin (N + 2)) : ∃ y ∈ Set.Ioo (L k) (R k), w y ≠ w (x k) :=
      by_contra fun hall ↦ (hx_J k).2
        (Filter.eventually_of_mem (Ioo_mem_nhds (hLx k) (hxR k)) (by push Not at hall; exact hall))
    choose y hy_mem hy_ne using hy_ex
    let z : Fin (N + 2) → ℝ := fun k ↦ if w (x k) = decide (Even k.val) then x k else y k
    have hz_Ioo (k : Fin (N + 2)) : z k ∈ Set.Ioo (L k) (R k) := by
      dsimp [z]; split_ifs; · exact ⟨hLx k, hxR k⟩
      exact hy_mem k
    have hz_Icc (k : Fin (N + 2)) : z k ∈ Set.Icc 0 T :=
      ⟨(hL_nonneg k).trans (hz_Ioo k).1.le, (hz_Ioo k).2.le.trans (hR_le_T k)⟩
    have hz_val (k : Fin (N + 2)) : w (z k) = decide (Even k.val) := by
      dsimp [z]; split_ifs with hwk; · exact hwk
      have hne_yk := hy_ne k
      cases hwx : w (x k) <;> cases hwy : w (y k) <;> cases hd : decide (Even k.val) <;> simp_all
    have hz_step (i : Fin (N + 1)) : z i.castSucc < z i.succ := by
      have hRL : R i.castSucc = L i.succ := by
        simp [R, L, Fin.val_castSucc, Fin.val_succ, add_assoc]
      exact (hz_Ioo i.castSucc).2.trans (hRL.trans_lt (hz_Ioo i.succ).1)
    have hz_mono : StrictMono z := Fin.strictMono_iff_lt_succ.mpr hz_step
    have hz_alt (i : Fin (N + 1)) : w (z i.castSucc) ≠ w (z i.succ) := by
      rw [hz_val i.castSucc, hz_val i.succ, Fin.val_castSucc, Fin.val_succ]; intro heq
      have hiff : Even i.val ↔ Even (i.val + 1) := by simpa [decide_eq_decide] using heq
      rw [Nat.even_add_one] at hiff; exact not_iff_self hiff.symm
    exact absurd (hN_bound (N + 1) z hz_mono hz_Icc hz_alt) (by omega)
  refine ⟨hJ_fin.toFinset, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]; exact fun _ ht ↦ ⟨ht.1.1.le, ht.1.2.le⟩
  · rw [Set.Finite.coe_toFinset]; exact fun _ ht ↦ by_contra fun hnot ↦ ht.2 ⟨ht.1, hnot⟩

/-- Borel measurability of the upper-branch set `{t ∈ [0, T] | delayedRelay ρ₁ ρ₂ w₀ u t = true}`
for continuous `u` on `[0, T]` and `ρ₁ < ρ₂`. -/
theorem measurableSet_delayedRelay_eq_true_inter_Icc {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool)
    {u : ℝ → ℝ} {T : ℝ} (hu : ContinuousOn u (Set.Icc 0 T)) :
    MeasurableSet {t ∈ Set.Icc 0 T | delayedRelay ρ₁ ρ₂ w₀ u t = true} := by
  obtain ⟨F, _, hloc⟩ := exists_finset_locallyConstant_delayedRelay hρ w₀ hu
  set U : Set ℝ := Set.Ioo 0 T \ (F : Set ℝ)
  set S : Set ℝ := {t ∈ Set.Icc 0 T | delayedRelay ρ₁ ρ₂ w₀ u t = true}
  have hU_open : IsOpen U := isOpen_Ioo.sdiff F.finite_toSet.isClosed
  have hSU_open : IsOpen (S ∩ U) := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨htS, htU⟩
    filter_upwards [hU_open.mem_nhds htU, hloc t htU] with s hsU hsw
    exact ⟨⟨⟨hsU.1.1.le, hsU.1.2.le⟩, hsw.trans htS.2⟩, hsU⟩
  have hSdiff_sub : S \ U ⊆ ({0, T} : Set ℝ) ∪ (F : Set ℝ) := by
    intro t ⟨htS, htU⟩
    by_cases ht_Ioo : t ∈ Set.Ioo 0 T
    · exact Or.inr (by_contra fun htF ↦ htU ⟨ht_Ioo, htF⟩)
    · refine Or.inl ?_
      rcases eq_or_lt_of_le htS.1.1 with rfl | hpos; · exact Or.inl rfl
      rcases eq_or_lt_of_le htS.1.2 with rfl | hltT; · exact Or.inr rfl
      exact absurd ⟨hpos, hltT⟩ ht_Ioo
  have hSdiff_fin : (S \ U).Finite :=
    ((Set.finite_singleton T |>.insert 0).union F.finite_toSet).subset hSdiff_sub
  rw [(Set.inter_union_sdiff S U).symm]
  exact hSU_open.measurableSet.union hSdiff_fin.measurableSet

/-- Almost-everywhere strong measurability on `[0, T]` of a vector field switched by
`PaperLib.Dynamics.delayedRelay` between two maps continuous on `[0, T]`. -/
theorem aestronglyMeasurable_ite_delayedRelay_Icc {E : Type*} [NormedAddCommGroup E]
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool) {u : ℝ → ℝ} {T : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) {g₁ g₂ : ℝ → E}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T)) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun t ↦ if delayedRelay ρ₁ ρ₂ w₀ u t then g₂ t else g₁ t)
      (μ.restrict (Set.Icc 0 T)) := by
  classical
  set S : Set ℝ := {t ∈ Set.Icc 0 T | delayedRelay ρ₁ ρ₂ w₀ u t = true}
  have hS_meas : MeasurableSet S := measurableSet_delayedRelay_eq_true_inter_Icc hρ w₀ hu
  have hg₁_m : AEStronglyMeasurable g₁ (μ.restrict (Set.Icc 0 T)) :=
    hg₁.aestronglyMeasurable measurableSet_Icc
  have hg₂_m : AEStronglyMeasurable g₂ (μ.restrict (Set.Icc 0 T)) :=
    hg₂.aestronglyMeasurable measurableSet_Icc
  have hpw : AEStronglyMeasurable (Set.piecewise S g₂ g₁) (μ.restrict (Set.Icc 0 T)) :=
    AEStronglyMeasurable.piecewise hS_meas.nullMeasurableSet
      (hg₂_m.mono_measure Measure.restrict_le_self)
      (hg₁_m.mono_measure Measure.restrict_le_self)
  refine hpw.congr (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
  by_cases hw : delayedRelay ρ₁ ρ₂ w₀ u t = true
  · have htS : t ∈ S := ⟨ht, hw⟩; simp [Set.piecewise, htS, hw]
  · have htS : t ∉ S := fun h ↦ hw h.2; simp [Set.piecewise, htS, hw]

/-- Almost-everywhere strong measurability on `Set.uIoc a b` (`a, b ∈ [0, T]`) of a vector field
switched by `PaperLib.Dynamics.delayedRelay`. -/
theorem aestronglyMeasurable_ite_delayedRelay_uIoc {E : Type*} [NormedAddCommGroup E]
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool) {u : ℝ → ℝ} {T a b : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) {g₁ g₂ : ℝ → E}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T))
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun t ↦ if delayedRelay ρ₁ ρ₂ w₀ u t then g₂ t else g₁ t)
      (μ.restrict (Set.uIoc a b)) :=
  (aestronglyMeasurable_ite_delayedRelay_Icc hρ w₀ hu hg₁ hg₂ μ).mono_set
    (Set.uIoc_subset_uIcc.trans (Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)))

/-- Bochner `IntervalIntegrable` property on `a..b` (`a, b ∈ [0, T]`) of a vector field switched
by `PaperLib.Dynamics.delayedRelay` between two maps continuous on `[0, T]`. -/
theorem intervalIntegrable_ite_delayedRelay {E : Type*} [NormedAddCommGroup E]
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool) {u : ℝ → ℝ} {T a b : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) {g₁ g₂ : ℝ → E}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T))
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    IntervalIntegrable (fun t ↦ if delayedRelay ρ₁ ρ₂ w₀ u t then g₂ t else g₁ t) μ a b := by
  rw [intervalIntegrable_iff]
  have hsub : Set.uIoc a b ⊆ Set.Icc 0 T :=
    Set.uIoc_subset_uIcc.trans (Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2))
  refine ((hg₁.integrableOn_Icc.mono_set hsub).norm.add
    (hg₂.integrableOn_Icc.mono_set hsub).norm).mono'
    (aestronglyMeasurable_ite_delayedRelay_uIoc hρ w₀ hu hg₁ hg₂ ha hb μ)
    (Eventually.of_forall fun t ↦ ?_)
  cases delayedRelay ρ₁ ρ₂ w₀ u t <;> simp [norm_nonneg]

/-- Specialization of `PaperLib.Dynamics.intervalIntegrable_ite_delayedRelay` to globally
continuous branch functions `g₁, g₂ : ℝ → E`. -/
theorem intervalIntegrable_ite_delayedRelay_of_continuous {E : Type*} [NormedAddCommGroup E]
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool) {u : ℝ → ℝ} {T a b : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) {g₁ g₂ : ℝ → E}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    IntervalIntegrable (fun t ↦ if delayedRelay ρ₁ ρ₂ w₀ u t then g₂ t else g₁ t) μ a b :=
  intervalIntegrable_ite_delayedRelay hρ w₀ hu hg₁.continuousOn hg₂.continuousOn ha hb μ

/-- Bochner `IntervalIntegrable` property of `fun t ↦ relaySelect ρ₁ ρ₂ w₀ (g₁ t) (g₂ t) u t` on
`a..b` (`a, b ∈ [0, T]`). -/
theorem intervalIntegrable_relaySelect {E : Type*} [NormedAddCommGroup E]
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool) {u : ℝ → ℝ} {T a b : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) {g₁ g₂ : ℝ → E}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T))
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    IntervalIntegrable (fun t ↦ relaySelect ρ₁ ρ₂ w₀ (g₁ t) (g₂ t) u t) μ a b :=
  intervalIntegrable_ite_delayedRelay hρ w₀ hu hg₁ hg₂ ha hb μ

/-! ### 8. Hysteresis memory loop and non-existence of memoryless representations -/

/-- Explicit hysteresis memory loop for `PaperLib.Dynamics.delayedRelay`: for any `ρ₁ < ρ₂` and
initial branch `w₀`, there exist a continuous input `u : ℝ → ℝ` and instants `0 ≤ t₁ < t₂` with
`u t₁ = u t₂`, `delayedRelay ρ₁ ρ₂ w₀ u t₁ = false`, and `delayedRelay ρ₁ ρ₂ w₀ u t₂ = true`. -/
private theorem witness_delayedRelay_hysteresis_loop {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool) :
    ∃ u : ℝ → ℝ, Continuous u ∧ ∃ t₁ ≥ 0, ∃ t₂ > t₁, u t₁ = u t₂ ∧
      delayedRelay ρ₁ ρ₂ w₀ u t₁ = false ∧ delayedRelay ρ₁ ρ₂ w₀ u t₂ = true := by
  let c : ℝ := (ρ₁ + ρ₂) / 2
  let ε : ℝ := (ρ₂ - ρ₁) / 2
  let u : ℝ → ℝ := fun t ↦ c + ε * (1 - |t - 2|)
  refine ⟨u, by fun_prop, 1, by norm_num, 3, by norm_num, by dsimp [u]; norm_num, ?_, ?_⟩
  · have hw0 : delayedRelay ρ₁ ρ₂ w₀ u 0 = false := by
      apply delayedRelay_zero_of_le_left hρ w₀; dsimp [u, c, ε]; norm_num; linarith
    refine (delayedRelay_eq_of_mem_Ioo_on_Ioc (by norm_num) fun τ hτ ↦ ?_).trans hw0
    have habs : |τ - 2| = 2 - τ := by rw [abs_of_neg (by linarith [hτ.2])]; ring
    dsimp [u, c, ε]; rw [habs]; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  · have hw2 : delayedRelay ρ₁ ρ₂ w₀ u 2 = true := by
      apply delayedRelay_eq_true_of_right_le ρ₁ w₀ (by norm_num)
      dsimp [u, c, ε]; norm_num; linarith
    refine (delayedRelay_eq_of_mem_Ioo_on_Ioc (by norm_num) fun τ hτ ↦ ?_).trans hw2
    have habs : |τ - 2| = τ - 2 := abs_of_pos (by linarith [hτ.1])
    dsimp [u, c, ε]; rw [habs]; exact ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩

/-- Explicit hysteresis memory loop for `PaperLib.Dynamics.symmetricRelay` when `0 < ε`. -/
private theorem witness_symmetricRelay_hysteresis_loop {ε : ℝ} (hε : 0 < ε) (w₀ : Bool) :
    ∃ u : ℝ → ℝ, Continuous u ∧ ∃ t₁ ≥ 0, ∃ t₂ > t₁, u t₁ = u t₂ ∧
      symmetricRelay ε w₀ u t₁ = false ∧ symmetricRelay ε w₀ u t₂ = true := by
  simpa [symmetricRelay_apply] using
    witness_delayedRelay_hysteresis_loop (by linarith : -ε < ε) w₀

/-- No memoryless Nemytskii function `g : ℝ → Bool` can represent
`PaperLib.Dynamics.delayedRelay ρ₁ ρ₂ w₀` on continuous inputs over `[0, ∞)` when `ρ₁ < ρ₂`. -/
theorem not_exists_memoryless_delayedRelay {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) (w₀ : Bool) :
    ¬ ∃ g : ℝ → Bool, ∀ u : ℝ → ℝ, Continuous u → ∀ t ≥ 0,
      delayedRelay ρ₁ ρ₂ w₀ u t = g (u t) := by
  rintro ⟨g, hg⟩
  obtain ⟨u, hu_cont, t₁, ht₁, t₂, ht₂_gt, hu_eq, hw₁, hw₂⟩ :=
    witness_delayedRelay_hysteresis_loop hρ w₀
  have h₁ := (hg u hu_cont t₁ ht₁).symm.trans hw₁
  have h₂ := (hg u hu_cont t₂ (ht₁.trans ht₂_gt.le)).symm.trans hw₂
  rw [hu_eq] at h₁
  exact Bool.noConfusion (h₁.symm.trans h₂)

/-- No memoryless Nemytskii function `g : ℝ → Bool` can represent
`PaperLib.Dynamics.symmetricRelay ε w₀` on continuous inputs over `[0, ∞)` when `0 < ε`. -/
theorem not_exists_memoryless_symmetricRelay {ε : ℝ} (hε : 0 < ε) (w₀ : Bool) :
    ¬ ∃ g : ℝ → Bool, ∀ u : ℝ → ℝ, Continuous u → ∀ t ≥ 0,
      symmetricRelay ε w₀ u t = g (u t) := by
  rintro ⟨g, hg⟩
  exact not_exists_memoryless_delayedRelay (by linarith : -ε < ε) w₀
    ⟨g, fun u hu t ht ↦ hg u hu t ht⟩

end PaperLib.Dynamics
