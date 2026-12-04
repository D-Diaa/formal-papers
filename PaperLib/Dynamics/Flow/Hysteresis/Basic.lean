/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Non-Ideal Relays, Borel Measurability, and Preisach State Spaces

Foundational theory of delayed (non-ideal / lazy-switch) relay operators, compatibility
constraints, continuous-time semigroup and rate-independence laws, Borel measurability of relay
switch loci on continuous inputs, the Preisach triangle, admissible bounded positive probability
densities, and compatible $L^1(\Pi)$ Preisach state spaces in `namespace PaperLib.Dynamics`:

1. **Non-ideal relay operator**: `PaperLib.Dynamics.IsRelayCompatible`,
   `PaperLib.Dynamics.relayResetZero`, `PaperLib.Dynamics.relayResetOne`, and
   `PaperLib.Dynamics.relayEval`, together with disjointness of reset loci for `α₁ < α₂`,
   `{0, 1}`-valuedness, compatibility propagation along arbitrary inputs, Volterra causality on
   `[0, t]`, monotonicity in both initial state and input, threshold-shift monotonicity, the
   continuous-time semigroup property for continuous inputs, and rate independence under continuous
   nondecreasing reparameterizations.
2. **Piecewise constancy & finite switching**: `PaperLib.Dynamics.relayEval` is locally constant on
   intervals `(t₀, t₁]` staying inside `(α₁, α₂)` and admits an explicit upper bound on
   alternating switch chains along any continuous input on `[0, T]`.
3. **Borel measurability of relay reset loci**: for any continuous input `u` on `[0, t]`,
   the reset sets `{α | α.1 < α.2 ∧ PaperLib.Dynamics.relayResetZero α.1 α.2 u t}` and
   `{α | α.1 < α.2 ∧ PaperLib.Dynamics.relayResetOne α.1 α.2 u t}` are countable unions of closed
   `Prod.fst`-projections of closed subsets of `(ℝ × ℝ) × Icc 0 t` and hence Borel
   `MeasurableSet`s in `ℝ × ℝ`.
4. **Preisach domains, densities, and `L¹` state spaces**: `PaperLib.Dynamics.unitPreisachDomain`,
   `PaperLib.Dynamics.IsPreisachDensity`, `PaperLib.Dynamics.densitySup`,
   `PaperLib.Dynamics.IsPreisachState`, and the canonical Banach-subspace predicate
   `PaperLib.Dynamics.IsPreisachStateLp` on `MeasureTheory.Lp ℝ 1 (volume.restrict P)`, plus
   concrete uniform-density and discontinuous counterexample witnesses.

## Main declarations

* `PaperLib.Dynamics.IsRelayCompatible`, `PaperLib.Dynamics.isRelayCompatible_def`,
  `PaperLib.Dynamics.isRelayCompatible_iff`.
* `PaperLib.Dynamics.relayResetZero`, `PaperLib.Dynamics.relayResetOne`,
  `PaperLib.Dynamics.relayEval`, `PaperLib.Dynamics.relayEval_def`,
  `PaperLib.Dynamics.relayEval_zero`, `PaperLib.Dynamics.isRelayCompatible_relayEval`,
  `PaperLib.Dynamics.relayEval_congr`, `PaperLib.Dynamics.relayEval_mono`,
  `PaperLib.Dynamics.relayEval_mono_thresholds`, `PaperLib.Dynamics.relayEval_le_shift`,
  `PaperLib.Dynamics.relayEval_semigroup`, `PaperLib.Dynamics.relayEval_comp_monotoneOn`,
  `PaperLib.Dynamics.relayEval_constOn_of_mem_Ioo`,
  `PaperLib.Dynamics.relayEval_alternating_card_le`.
* `PaperLib.Dynamics.measurableSet_relayResetZero_inter_lt`,
  `PaperLib.Dynamics.measurableSet_relayResetOne_inter_lt`,
  `PaperLib.Dynamics.measurable_indicator_relayEval`.
* `PaperLib.Dynamics.unitPreisachDomain`, `PaperLib.Dynamics.unitPreisachDomain_def`,
  `PaperLib.Dynamics.mem_unitPreisachDomain_iff`,
  `PaperLib.Dynamics.measurableSet_unitPreisachDomain`,
  `PaperLib.Dynamics.volume_unitPreisachDomain`,
  `PaperLib.Dynamics.isFiniteMeasure_unitPreisachDomain`.
* `PaperLib.Dynamics.IsPreisachDensity`, `PaperLib.Dynamics.isPreisachDensity_def`,
  `PaperLib.Dynamics.isPreisachDensity_iff`, `PaperLib.Dynamics.densitySup`,
  `PaperLib.Dynamics.IsPreisachState`, `PaperLib.Dynamics.isPreisachState_def`,
  `PaperLib.Dynamics.isPreisachState_iff`, `PaperLib.Dynamics.IsPreisachStateLp`,
  `PaperLib.Dynamics.isPreisachStateLp_def`, `PaperLib.Dynamics.isPreisachStateLp_iff`,
  `PaperLib.Dynamics.IsPreisachState.toLp`.
* Witnesses: `PaperLib.Dynamics.uniformUnitDensity`,
  `PaperLib.Dynamics.isPreisachDensity_uniformUnitDensity`,
  `PaperLib.Dynamics.not_relayEval_semigroup_of_discontinuous`.
-/

public section

open Filter MeasureTheory Set Topology

namespace PaperLib.Dynamics

/-! ### 1. Compatibility and the Non-Ideal Relay Operator -/

section Relay

/-- Instantaneous **compatibility constraint** for a non-ideal relay with thresholds `α₁, α₂`,
scalar input value `u₀`, and binary state `r₀ ∈ {0, 1}`: `r₀ = 0` whenever `u₀ ≤ α₁`, and
`r₀ = 1` whenever `α₂ ≤ u₀`. -/
@[expose]
def IsRelayCompatible (α₁ α₂ u₀ r₀ : ℝ) : Prop :=
  (r₀ = 0 ∨ r₀ = 1) ∧ (u₀ ≤ α₁ → r₀ = 0) ∧ (α₂ ≤ u₀ → r₀ = 1)

/-- Explicit defining formula for `PaperLib.Dynamics.IsRelayCompatible`. -/
theorem isRelayCompatible_def (α₁ α₂ u₀ r₀ : ℝ) :
    IsRelayCompatible α₁ α₂ u₀ r₀ =
      ((r₀ = 0 ∨ r₀ = 1) ∧ (u₀ ≤ α₁ → r₀ = 0) ∧ (α₂ ≤ u₀ → r₀ = 1)) := rfl

/-- Equational characterization of `PaperLib.Dynamics.IsRelayCompatible`. -/
@[grind =]
theorem isRelayCompatible_iff {α₁ α₂ u₀ r₀ : ℝ} :
    IsRelayCompatible α₁ α₂ u₀ r₀ ↔
      (r₀ = 0 ∨ r₀ = 1) ∧ (u₀ ≤ α₁ → r₀ = 0) ∧ (α₂ ≤ u₀ → r₀ = 1) := Iff.rfl

namespace IsRelayCompatible

/-- A compatible relay state takes values in `{0, 1}`. -/
theorem zero_or_one {α₁ α₂ u₀ r₀ : ℝ} (h : IsRelayCompatible α₁ α₂ u₀ r₀) :
    r₀ = 0 ∨ r₀ = 1 := h.1

/-- A compatible relay state lies in `[0, 1]`. -/
theorem mem_Icc {α₁ α₂ u₀ r₀ : ℝ} (h : IsRelayCompatible α₁ α₂ u₀ r₀) :
    r₀ ∈ Icc (0 : ℝ) 1 := by
  rcases h.1 with rfl | rfl <;> norm_num

/-- Lower threshold compatibility: if `u₀ ≤ α₁`, then `r₀ = 0`. -/
theorem eq_zero_of_le {α₁ α₂ u₀ r₀ : ℝ} (h : IsRelayCompatible α₁ α₂ u₀ r₀) (hu : u₀ ≤ α₁) :
    r₀ = 0 := h.2.1 hu

/-- Upper threshold compatibility: if `α₂ ≤ u₀`, then `r₀ = 1`. -/
theorem eq_one_of_le {α₁ α₂ u₀ r₀ : ℝ} (h : IsRelayCompatible α₁ α₂ u₀ r₀) (hu : α₂ ≤ u₀) :
    r₀ = 1 := h.2.2 hu

end IsRelayCompatible

/-- `r₀ = 0` is compatible whenever `u₀ < α₂`. -/
theorem isRelayCompatible_zero_of_lt {α₁ α₂ u₀ : ℝ} (hu : u₀ < α₂) :
    IsRelayCompatible α₁ α₂ u₀ 0 :=
  ⟨Or.inl rfl, fun _ ↦ rfl, fun hle ↦ (not_le_of_gt hu hle).elim⟩

/-- `r₀ = 1` is compatible whenever `α₁ < u₀`. -/
theorem isRelayCompatible_one_of_gt {α₁ α₂ u₀ : ℝ} (hu : α₁ < u₀) :
    IsRelayCompatible α₁ α₂ u₀ 1 :=
  ⟨Or.inr rfl, fun hle ↦ (not_le_of_gt hu hle).elim, fun _ ↦ rfl⟩

/-- When `α₁ < u₀ < α₂`, both `0` and `1` are compatible relay states. -/
theorem isRelayCompatible_of_mem_Ioo {α₁ α₂ u₀ r₀ : ℝ} (hmem : u₀ ∈ Ioo α₁ α₂)
    (hr₀ : r₀ = 0 ∨ r₀ = 1) : IsRelayCompatible α₁ α₂ u₀ r₀ :=
  ⟨hr₀, fun hle ↦ (not_le_of_gt hmem.1 hle).elim, fun hle ↦ (not_le_of_gt hmem.2 hle).elim⟩

/-- Every threshold pair `(α₁, α₂)` with `α₁ < α₂` and input value `u₀` admits a compatible
relay state. -/
theorem exists_isRelayCompatible {α₁ α₂ u₀ : ℝ} (hα : α₁ < α₂) :
    ∃ r₀, IsRelayCompatible α₁ α₂ u₀ r₀ := by
  by_cases hu : u₀ < α₂
  · exact ⟨0, isRelayCompatible_zero_of_lt hu⟩
  · exact ⟨1, isRelayCompatible_one_of_gt (lt_of_lt_of_le hα (not_lt.mp hu))⟩

/-- Lower reset condition on `[0, t]`: `u` visits `≤ α₁` at some `t₁ ∈ [0, t]` and remains
strictly below `α₂` on `(t₁, t]`. -/
@[expose]
def relayResetZero (α₁ α₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ t₁ ∈ Icc 0 t, u t₁ ≤ α₁ ∧ ∀ τ ∈ Ioc t₁ t, u τ < α₂

/-- Defining equality for `PaperLib.Dynamics.relayResetZero`. -/
theorem relayResetZero_def (α₁ α₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    relayResetZero α₁ α₂ u t =
      (∃ t₁ ∈ Icc 0 t, u t₁ ≤ α₁ ∧ ∀ τ ∈ Ioc t₁ t, u τ < α₂) := rfl

/-- Upper reset condition on `[0, t]`: `u` visits `≥ α₂` at some `t₁ ∈ [0, t]` and remains
strictly above `α₁` on `(t₁, t]`. -/
@[expose]
def relayResetOne (α₁ α₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ t₁ ∈ Icc 0 t, α₂ ≤ u t₁ ∧ ∀ τ ∈ Ioc t₁ t, α₁ < u τ

/-- Defining equality for `PaperLib.Dynamics.relayResetOne`. -/
theorem relayResetOne_def (α₁ α₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    relayResetOne α₁ α₂ u t =
      (∃ t₁ ∈ Icc 0 t, α₂ ≤ u t₁ ∧ ∀ τ ∈ Ioc t₁ t, α₁ < u τ) := rfl

/-- When `α₁ < α₂`, `relayResetZero` and `relayResetOne` are mutually exclusive. -/
theorem relayResetZero.not_relayResetOne {α₁ α₂ : ℝ} {u : ℝ → ℝ} {t : ℝ} (hα : α₁ < α₂)
    (h0 : relayResetZero α₁ α₂ u t) : ¬ relayResetOne α₁ α₂ u t := by
  intro h1
  rcases h0 with ⟨t₀, ht₀, hu₀, hlt⟩
  rcases h1 with ⟨t₁, ht₁, hu₁, hgt⟩
  rcases lt_trichotomy t₀ t₁ with hlt_t | rfl | hgt_t
  · exact not_lt_of_ge hu₁ (hlt t₁ ⟨hlt_t, ht₁.2⟩)
  · linarith
  · exact not_lt_of_ge hu₀ (hgt t₀ ⟨hgt_t, ht₀.2⟩)

/-- **Non-ideal relay operator**: returns `0` under `relayResetZero`, `1` under `relayResetOne`,
and `r₀` when neither threshold reset occurred on `[0, t]`. -/
noncomputable def relayEval (α₁ α₂ r₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if relayResetZero α₁ α₂ u t then 0
    else if relayResetOne α₁ α₂ u t then 1 else r₀

/-- Defining equality for `PaperLib.Dynamics.relayEval`. -/
theorem relayEval_def (α₁ α₂ r₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    relayEval α₁ α₂ r₀ u t = by
      classical
      exact if relayResetZero α₁ α₂ u t then 0
        else if relayResetOne α₁ α₂ u t then 1 else r₀ := by
  unfold relayEval
  rfl

/-- Evaluation of `relayEval` under the lower reset condition. -/
theorem relayEval_of_resetZero {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (h : relayResetZero α₁ α₂ u t) : relayEval α₁ α₂ r₀ u t = 0 := by
  classical simp [relayEval_def, h]

/-- Evaluation of `relayEval` under the upper reset condition when `α₁ < α₂`. -/
theorem relayEval_of_resetOne {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {t : ℝ} (hα : α₁ < α₂)
    (h : relayResetOne α₁ α₂ u t) : relayEval α₁ α₂ r₀ u t = 1 := by
  classical
  have h0 : ¬ relayResetZero α₁ α₂ u t := fun h0 ↦ h0.not_relayResetOne hα h
  simp [relayEval_def, h0, h]

/-- Evaluation of `relayEval` when neither reset condition holds on `[0, t]`. -/
theorem relayEval_of_not_reset {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (h0 : ¬ relayResetZero α₁ α₂ u t) (h1 : ¬ relayResetOne α₁ α₂ u t) :
    relayEval α₁ α₂ r₀ u t = r₀ := by
  classical simp [relayEval_def, h0, h1]

/-- For `t < 0`, `[0, t]` is empty, so `relayEval` returns `r₀`. -/
@[simp]
theorem relayEval_of_neg {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {t : ℝ} (ht : t < 0) :
    relayEval α₁ α₂ r₀ u t = r₀ := by
  refine relayEval_of_not_reset ?_ ?_
  · rintro ⟨t₁, ht₁, _⟩; linarith [ht₁.1, ht₁.2]
  · rintro ⟨t₁, ht₁, _⟩; linarith [ht₁.1, ht₁.2]

/-- At `t = 0`, compatibility of `(r₀, u 0)` gives `relayEval α₁ α₂ r₀ u 0 = r₀`. -/
theorem relayEval_zero {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} (hc : IsRelayCompatible α₁ α₂ (u 0) r₀) :
    relayEval α₁ α₂ r₀ u 0 = r₀ := by
  classical
  rw [relayEval_def]
  split_ifs with h0 h1
  · rcases h0 with ⟨t₁, ht₁, hu, _⟩
    have ht1 : t₁ = 0 := le_antisymm ht₁.2 ht₁.1
    exact (hc.eq_zero_of_le (ht1 ▸ hu)).symm
  · rcases h1 with ⟨t₁, ht₁, hu, _⟩
    have ht1 : t₁ = 0 := le_antisymm ht₁.2 ht₁.1
    exact (hc.eq_one_of_le (ht1 ▸ hu)).symm
  · rfl

/-- If `r₀ ∈ {0, 1}`, then `relayEval α₁ α₂ r₀ u t ∈ {0, 1}`. -/
theorem relayEval_zero_or_one {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {t : ℝ} (hr₀ : r₀ = 0 ∨ r₀ = 1) :
    relayEval α₁ α₂ r₀ u t = 0 ∨ relayEval α₁ α₂ r₀ u t = 1 := by
  classical
  rw [relayEval_def]
  split_ifs <;> simp [hr₀]

/-- If `r₀ ∈ [0, 1]`, then `relayEval α₁ α₂ r₀ u t ∈ [0, 1]`. -/
theorem relayEval_mem_Icc {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {t : ℝ} (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) :
    relayEval α₁ α₂ r₀ u t ∈ Icc (0 : ℝ) 1 := by
  classical
  rw [relayEval_def]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hr₀

/-- Instantaneous lower threshold rule at `t ≥ 0`: `u t ≤ α₁ → relayEval α₁ α₂ r₀ u t = 0`. -/
theorem relayEval_eq_zero_of_le {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : u t ≤ α₁) : relayEval α₁ α₂ r₀ u t = 0 :=
  relayEval_of_resetZero ⟨t, ⟨ht, le_rfl⟩, hu, fun _ hτ ↦ (not_le_of_gt hτ.1 hτ.2).elim⟩

/-- Instantaneous upper threshold rule at `t ≥ 0` (`α₁ < α₂`):
`α₂ ≤ u t → relayEval α₁ α₂ r₀ u t = 1`. -/
theorem relayEval_eq_one_of_le {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {t : ℝ} (hα : α₁ < α₂) (ht : 0 ≤ t)
    (hu : α₂ ≤ u t) : relayEval α₁ α₂ r₀ u t = 1 :=
  relayEval_of_resetOne hα ⟨t, ⟨ht, le_rfl⟩, hu, fun _ hτ ↦ (not_le_of_gt hτ.1 hτ.2).elim⟩

/-- Compatibility propagation: for `α₁ < α₂`, `t ≥ 0`, and compatible `(r₀, u 0)`,
`(relayEval α₁ α₂ r₀ u t, u t)` is compatible. -/
theorem isRelayCompatible_relayEval {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {t : ℝ} (hα : α₁ < α₂)
    (ht : 0 ≤ t) (hc : IsRelayCompatible α₁ α₂ (u 0) r₀) :
    IsRelayCompatible α₁ α₂ (u t) (relayEval α₁ α₂ r₀ u t) :=
  ⟨relayEval_zero_or_one hc.zero_or_one,
    fun hu ↦ relayEval_eq_zero_of_le ht hu,
    fun hu ↦ relayEval_eq_one_of_le hα ht hu⟩

/-- **Volterra causality**: `relayEval α₁ α₂ r₀ u t` depends only on `u` restricted to `[0, t]`. -/
theorem relayEval_congr {α₁ α₂ r₀ : ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (huv : ∀ τ ∈ Icc 0 t, u τ = v τ) :
    relayEval α₁ α₂ r₀ u t = relayEval α₁ α₂ r₀ v t := by
  classical
  have h0 : relayResetZero α₁ α₂ u t ↔ relayResetZero α₁ α₂ v t := by
    constructor <;> rintro ⟨t₁, ht₁, hu, hlt⟩ <;> refine ⟨t₁, ht₁, ?_, fun τ hτ ↦ ?_⟩
    · rwa [← huv t₁ ht₁]
    · rw [← huv τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩]; exact hlt τ hτ
    · rwa [huv t₁ ht₁]
    · rw [huv τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩]; exact hlt τ hτ
  have h1 : relayResetOne α₁ α₂ u t ↔ relayResetOne α₁ α₂ v t := by
    constructor <;> rintro ⟨t₁, ht₁, hu, hgt⟩ <;> refine ⟨t₁, ht₁, ?_, fun τ hτ ↦ ?_⟩
    · rwa [← huv t₁ ht₁]
    · rw [← huv τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩]; exact hgt τ hτ
    · rwa [huv t₁ ht₁]
    · rw [huv τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩]; exact hgt τ hτ
  simp only [relayEval_def, h0, h1]

/-- **Monotonicity** in initial state and pointwise input on `[0, t]`. -/
theorem relayEval_mono {α₁ α₂ r₀ r₁ : ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hr : r₀ ≤ r₁) (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Icc (0 : ℝ) 1)
    (huv : ∀ τ ∈ Icc 0 t, u τ ≤ v τ) :
    relayEval α₁ α₂ r₀ u t ≤ relayEval α₁ α₂ r₁ v t := by
  classical
  have hz_v_imp_u : relayResetZero α₁ α₂ v t → relayResetZero α₁ α₂ u t := by
    rintro ⟨t₁, ht₁, hv, hlt⟩
    exact ⟨t₁, ht₁, (huv t₁ ht₁).trans hv, fun τ hτ ↦
      (huv τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩).trans_lt (hlt τ hτ)⟩
  have ho_u_imp_v : relayResetOne α₁ α₂ u t → relayResetOne α₁ α₂ v t := by
    rintro ⟨t₁, ht₁, hu, hgt⟩
    exact ⟨t₁, ht₁, hu.trans (huv t₁ ht₁), fun τ hτ ↦
      (hgt τ hτ).trans_le (huv τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩)⟩
  rw [relayEval_def, relayEval_def]
  by_cases h0u : relayResetZero α₁ α₂ u t <;>
    by_cases h0v : relayResetZero α₁ α₂ v t <;>
    by_cases h1u : relayResetOne α₁ α₂ u t <;>
    by_cases h1v : relayResetOne α₁ α₂ v t <;>
    simp only [h0u, h0v, h1u, h1v, ↓reduceIte] <;>
    first
    | exact le_rfl
    | exact zero_le_one
    | exact hr₁.1
    | exact hr₀.2
    | exact hr
    | exact (h0u (hz_v_imp_u h0v)).elim
    | exact (h1v (ho_u_imp_v h1u)).elim

/-- **Threshold shift monotonicity**: lowering thresholds does not decrease the relay state. -/
theorem relayEval_mono_thresholds {α₁ α₂ β₁ β₂ r₀ : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (h₁ : β₁ ≤ α₁) (h₂ : β₂ ≤ α₂) (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) :
    relayEval α₁ α₂ r₀ u t ≤ relayEval β₁ β₂ r₀ u t := by
  classical
  have hz_β_imp_α : relayResetZero β₁ β₂ u t → relayResetZero α₁ α₂ u t := by
    rintro ⟨t₁, ht₁, hle, hlt⟩
    exact ⟨t₁, ht₁, hle.trans h₁, fun τ hτ ↦ (hlt τ hτ).trans_le h₂⟩
  have ho_α_imp_β : relayResetOne α₁ α₂ u t → relayResetOne β₁ β₂ u t := by
    rintro ⟨t₁, ht₁, hge, hgt⟩
    exact ⟨t₁, ht₁, h₂.trans hge, fun τ hτ ↦ h₁.trans_lt (hgt τ hτ)⟩
  rw [relayEval_def, relayEval_def]
  by_cases h0α : relayResetZero α₁ α₂ u t <;>
    by_cases h0β : relayResetZero β₁ β₂ u t <;>
    by_cases h1α : relayResetOne α₁ α₂ u t <;>
    by_cases h1β : relayResetOne β₁ β₂ u t <;>
    simp only [h0α, h0β, h1α, h1β, ↓reduceIte] <;>
    first
    | exact le_rfl
    | exact zero_le_one
    | exact hr₀.1
    | exact hr₀.2
    | exact (h0α (hz_β_imp_α h0β)).elim
    | exact (h1β (ho_α_imp_β h1α)).elim

/-- **Input-threshold shift lemma**: shifting thresholds down by `δ` allows comparison with a
pointwise lower input within `δ`. -/
theorem relayEval_le_shift {α₁ α₂ r₀ δ : ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (huv : ∀ τ ∈ Icc 0 t, u τ - δ ≤ v τ) (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) :
    relayEval α₁ α₂ r₀ u t ≤ relayEval (α₁ - δ) (α₂ - δ) r₀ v t := by
  classical
  have hz_shift : relayResetZero (α₁ - δ) (α₂ - δ) v t → relayResetZero α₁ α₂ u t := by
    rintro ⟨t₁, ht₁, hv, hlt⟩
    refine ⟨t₁, ht₁, ?_, fun τ hτ ↦ ?_⟩
    · linarith [huv t₁ ht₁]
    · linarith [huv τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩, hlt τ hτ]
  have ho_shift : relayResetOne α₁ α₂ u t → relayResetOne (α₁ - δ) (α₂ - δ) v t := by
    rintro ⟨t₁, ht₁, hu, hgt⟩
    refine ⟨t₁, ht₁, ?_, fun τ hτ ↦ ?_⟩
    · linarith [huv t₁ ht₁]
    · linarith [huv τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩, hgt τ hτ]
  rw [relayEval_def, relayEval_def]
  by_cases h0u : relayResetZero α₁ α₂ u t <;>
    by_cases h0v : relayResetZero (α₁ - δ) (α₂ - δ) v t <;>
    by_cases h1u : relayResetOne α₁ α₂ u t <;>
    by_cases h1v : relayResetOne (α₁ - δ) (α₂ - δ) v t <;>
    simp only [h0u, h0v, h1u, h1v, ↓reduceIte] <;>
    first
    | exact le_rfl
    | exact zero_le_one
    | exact hr₀.1
    | exact hr₀.2
    | exact (h0u (hz_shift h0v)).elim
    | exact (h1v (ho_shift h1u)).elim

/-- When `u` is continuous on `[0, t]` and neither `relayResetZero` nor `relayResetOne` holds on
`[0, t]`, `u` stays strictly inside `(α₁, α₂)` throughout `[0, t]`. -/
theorem mem_Ioo_of_not_reset {α₁ α₂ : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Icc 0 t))
    (h0 : ¬ relayResetZero α₁ α₂ u t) (h1 : ¬ relayResetOne α₁ α₂ u t) :
    ∀ τ ∈ Icc 0 t, u τ ∈ Ioo α₁ α₂ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨τ₀, hτ₀, hbad⟩
  have hcont : Continuous (fun τ : Icc 0 t ↦ u τ) := continuousOn_iff_continuous_domRestrict.mp hu
  have hK_closed : IsClosed {τ : Icc 0 t | u τ ≤ α₁ ∨ α₂ ≤ u τ} :=
    (isClosed_Iic.preimage hcont).union (isClosed_Ici.preimage hcont)
  have hK_ne : ({τ : Icc 0 t | u τ ≤ α₁ ∨ α₂ ≤ u τ}).Nonempty := by
    refine ⟨⟨τ₀, hτ₀⟩, ?_⟩
    by_cases hle : u τ₀ ≤ α₁
    · exact Or.inl hle
    · exact Or.inr (not_lt.mp fun hlt ↦ hbad ⟨not_le.mp hle, hlt⟩)
  let K : Set ℝ := Subtype.val '' {τ : Icc 0 t | u τ ≤ α₁ ∨ α₂ ≤ u τ}
  have hK_comp : IsCompact K := hK_closed.isCompact.image continuous_subtype_val
  have hK_ne' : K.Nonempty := hK_ne.image _
  obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ := hK_comp.exists_isMaxOn hK_ne' continuousOn_id
  rcases ht_max_mem with ⟨⟨t_m, ht_m⟩, hmem_m, rfl⟩
  rcases hmem_m with hle | hge
  · refine h0 ⟨t_m, ht_m, hle, fun τ hτ ↦ ?_⟩
    by_contra hnot_lt
    have hmem : τ ∈ K := ⟨⟨τ, ⟨ht_m.1.trans hτ.1.le, hτ.2⟩⟩, Or.inr (not_lt.mp hnot_lt), rfl⟩
    exact not_lt_of_ge (ht_max_ge hmem) hτ.1
  · refine h1 ⟨t_m, ht_m, hge, fun τ hτ ↦ ?_⟩
    by_contra hnot_gt
    have hmem : τ ∈ K := ⟨⟨τ, ⟨ht_m.1.trans hτ.1.le, hτ.2⟩⟩, Or.inl (not_lt.mp hnot_gt), rfl⟩
    exact not_lt_of_ge (ht_max_ge hmem) hτ.1

/-- **Semigroup property**: for `α₁ < α₂`, `0 ≤ s ≤ t`, and continuous `u` on `[0, t]`, restarting
the relay at time `s` from `relayEval α₁ α₂ r₀ u s` reproduces `relayEval α₁ α₂ r₀ u t`. -/
theorem relayEval_semigroup {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {s t : ℝ}
    (hα : α₁ < α₂) (hs : 0 ≤ s) (hst : s ≤ t) (hu : ContinuousOn u (Icc 0 t)) :
    relayEval α₁ α₂ (relayEval α₁ α₂ r₀ u s) (fun τ ↦ u (s + τ)) (t - s) =
      relayEval α₁ α₂ r₀ u t := by
  by_cases h0t : relayResetZero α₁ α₂ u t
  · rw [relayEval_of_resetZero h0t]
    rcases h0t with ⟨t₁, ht₁, hu₁, hlt⟩
    by_cases hst1 : s ≤ t₁
    · exact relayEval_of_resetZero ⟨t₁ - s, ⟨sub_nonneg.mpr hst1, sub_le_sub_right ht₁.2 s⟩,
        by simpa [add_sub_cancel] using hu₁, fun τ hτ ↦
          hlt (s + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
    · have ht1s : t₁ < s := not_le.mp hst1
      have h0s : relayResetZero α₁ α₂ u s :=
        ⟨t₁, ⟨ht₁.1, ht1s.le⟩, hu₁, fun τ hτ ↦ hlt τ ⟨hτ.1, hτ.2.trans hst⟩⟩
      have h1_not : ¬ relayResetOne α₁ α₂ (fun τ ↦ u (s + τ)) (t - s) := by
        rintro ⟨t₂, ht₂, hu₂, _⟩
        have ht₂_lt := hlt (s + t₂) ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
        linarith
      by_cases h0_sub : relayResetZero α₁ α₂ (fun τ ↦ u (s + τ)) (t - s)
      · exact relayEval_of_resetZero h0_sub
      · rw [relayEval_of_not_reset h0_sub h1_not, relayEval_of_resetZero h0s]
  · by_cases h1t : relayResetOne α₁ α₂ u t
    · rw [relayEval_of_resetOne hα h1t]
      rcases h1t with ⟨t₁, ht₁, hu₁, hgt⟩
      by_cases hst1 : s ≤ t₁
      · exact relayEval_of_resetOne hα ⟨t₁ - s, ⟨sub_nonneg.mpr hst1, sub_le_sub_right ht₁.2 s⟩,
          by simpa [add_sub_cancel] using hu₁, fun τ hτ ↦
            hgt (s + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
      · have ht1s : t₁ < s := not_le.mp hst1
        have h1s : relayResetOne α₁ α₂ u s :=
          ⟨t₁, ⟨ht₁.1, ht1s.le⟩, hu₁, fun τ hτ ↦ hgt τ ⟨hτ.1, hτ.2.trans hst⟩⟩
        have h0_not : ¬ relayResetZero α₁ α₂ (fun τ ↦ u (s + τ)) (t - s) := by
          rintro ⟨t₂, ht₂, hu₂, _⟩
          have ht₂_gt := hgt (s + t₂) ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
          linarith
        by_cases h1_sub : relayResetOne α₁ α₂ (fun τ ↦ u (s + τ)) (t - s)
        · exact relayEval_of_resetOne hα h1_sub
        · rw [relayEval_of_not_reset h0_not h1_sub, relayEval_of_resetOne hα h1s]
    · have hmid := mem_Ioo_of_not_reset hu h0t h1t
      have h0s : ¬ relayResetZero α₁ α₂ u s := by
        rintro ⟨t₁, ht₁, hu₁, _⟩
        exact not_le_of_gt (hmid t₁ ⟨ht₁.1, ht₁.2.trans hst⟩).1 hu₁
      have h1s : ¬ relayResetOne α₁ α₂ u s := by
        rintro ⟨t₁, ht₁, hu₁, _⟩
        exact not_le_of_gt (hmid t₁ ⟨ht₁.1, ht₁.2.trans hst⟩).2 hu₁
      have hn0 : ¬ relayResetZero α₁ α₂ (fun τ ↦ u (s + τ)) (t - s) := by
        rintro ⟨t₂, ht₂, hu₂, _⟩
        exact not_le_of_gt (hmid (s + t₂) ⟨add_nonneg hs ht₂.1, by linarith [ht₂.2]⟩).1 hu₂
      have hn1 : ¬ relayResetOne α₁ α₂ (fun τ ↦ u (s + τ)) (t - s) := by
        rintro ⟨t₂, ht₂, hu₂, _⟩
        exact not_le_of_gt (hmid (s + t₂) ⟨add_nonneg hs ht₂.1, by linarith [ht₂.2]⟩).2 hu₂
      rw [relayEval_of_not_reset h0t h1t, relayEval_of_not_reset hn0 hn1,
        relayEval_of_not_reset h0s h1s]

/-- **Rate independence**: composing with any continuous nondecreasing time reparameterization `φ`
with `φ 0 = 0` leaves the relay state invariant at `φ t`. -/
theorem relayEval_comp_monotoneOn {α₁ α₂ r₀ : ℝ} {u φ : ℝ → ℝ} {t : ℝ} (hα : α₁ < α₂)
    (ht : 0 ≤ t) (hφ_zero : φ 0 = 0) (hφ_mono : MonotoneOn φ (Icc 0 t))
    (hφ_cont : ContinuousOn φ (Icc 0 t)) :
    relayEval α₁ α₂ r₀ (u ∘ φ) t = relayEval α₁ α₂ r₀ u (φ t) := by
  classical
  have hφ_img : φ '' Icc 0 t = Icc 0 (φ t) := by
    refine Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · rcases hy with ⟨τ, hτ, rfl⟩
      exact ⟨hφ_zero ▸ hφ_mono ⟨le_rfl, ht⟩ hτ hτ.1, hφ_mono hτ ⟨ht, le_rfl⟩ hτ.2⟩
    · rw [← hφ_zero] at hy
      exact intermediate_value_Icc ht hφ_cont hy
  have h0 : relayResetZero α₁ α₂ (u ∘ φ) t ↔ relayResetZero α₁ α₂ u (φ t) := by
    constructor
    · rintro ⟨t₁, ht₁, hu₁, hlt⟩
      have hφt₁ : φ t₁ ∈ Icc 0 (φ t) := hφ_img ▸ mem_image_of_mem φ ht₁
      refine ⟨φ t₁, hφt₁, hu₁, fun y hy ↦ ?_⟩
      have hy_mem : y ∈ φ '' Icc 0 t := by
        rw [hφ_img]
        exact ⟨hφt₁.1.trans hy.1.le, hy.2⟩
      obtain ⟨τ, hτ, rfl⟩ := hy_mem
      have ht₁τ : t₁ < τ := by
        by_contra hnot
        exact not_lt_of_ge (hφ_mono hτ ht₁ (not_lt.mp hnot)) hy.1
      exact hlt τ ⟨ht₁τ, hτ.2⟩
    · rintro ⟨y₁, hy₁, hu₁, hlt⟩
      obtain ⟨t₁, ht₁, rfl⟩ := hφ_img ▸ hy₁
      refine ⟨t₁, ht₁, hu₁, fun τ hτ ↦ ?_⟩
      have hφτ_ge : φ t₁ ≤ φ τ := hφ_mono ht₁ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩ hτ.1.le
      rcases eq_or_lt_of_le hφτ_ge with heq | hlt_φ
      · simp only [Function.comp_apply, ← heq]
        exact hu₁.trans_lt hα
      · exact hlt (φ τ) ⟨hlt_φ, hφ_mono ⟨ht₁.1.trans hτ.1.le, hτ.2⟩ ⟨ht, le_rfl⟩ hτ.2⟩
  have h1 : relayResetOne α₁ α₂ (u ∘ φ) t ↔ relayResetOne α₁ α₂ u (φ t) := by
    constructor
    · rintro ⟨t₁, ht₁, hu₁, hgt⟩
      have hφt₁ : φ t₁ ∈ Icc 0 (φ t) := hφ_img ▸ mem_image_of_mem φ ht₁
      refine ⟨φ t₁, hφt₁, hu₁, fun y hy ↦ ?_⟩
      have hy_mem : y ∈ φ '' Icc 0 t := by
        rw [hφ_img]
        exact ⟨hφt₁.1.trans hy.1.le, hy.2⟩
      obtain ⟨τ, hτ, rfl⟩ := hy_mem
      have ht₁τ : t₁ < τ := by
        by_contra hnot
        exact not_lt_of_ge (hφ_mono hτ ht₁ (not_lt.mp hnot)) hy.1
      exact hgt τ ⟨ht₁τ, hτ.2⟩
    · rintro ⟨y₁, hy₁, hu₁, hgt⟩
      obtain ⟨t₁, ht₁, rfl⟩ := hφ_img ▸ hy₁
      refine ⟨t₁, ht₁, hu₁, fun τ hτ ↦ ?_⟩
      have hφτ_ge : φ t₁ ≤ φ τ := hφ_mono ht₁ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩ hτ.1.le
      rcases eq_or_lt_of_le hφτ_ge with heq | hlt_φ
      · simp only [Function.comp_apply, ← heq]
        exact hα.trans_le hu₁
      · exact hgt (φ τ) ⟨hlt_φ, hφ_mono ⟨ht₁.1.trans hτ.1.le, hτ.2⟩ ⟨ht, le_rfl⟩ hτ.2⟩
  simp only [relayEval_def, h0, h1]

/-! ### 2. Piecewise Constancy and Finite Switching -/

/-- If `u` remains strictly inside `(α₁, α₂)` throughout `(t₀, t₁]`, then `relayEval` is constant
on `[t₀, t₁]`. -/
theorem relayEval_constOn_of_mem_Ioo {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hα : α₁ < α₂) (ht₀ : 0 ≤ t₀) (hu : ContinuousOn u (Icc 0 t₁))
    (hmid : ∀ τ ∈ Ioc t₀ t₁, u τ ∈ Ioo α₁ α₂) :
    ∀ t ∈ Icc t₀ t₁, relayEval α₁ α₂ r₀ u t = relayEval α₁ α₂ r₀ u t₀ := by
  intro t ht
  rw [← relayEval_semigroup hα ht₀ ht.1 (hu.mono (Icc_subset_Icc_right ht.2))]
  by_cases h0 : relayResetZero α₁ α₂ (fun τ ↦ u (t₀ + τ)) (t - t₀)
  · rcases h0 with ⟨τ₁, hτ₁, hu₁, _⟩
    rcases eq_or_lt_of_le hτ₁.1 with hzero | _
    · have hu0 : u t₀ ≤ α₁ := by simpa [← hzero] using hu₁
      rw [relayEval_eq_zero_of_le ht₀ hu0, relayEval_of_resetZero ⟨τ₁, hτ₁, hu₁, fun τ hτ ↦
        (hmid (t₀ + τ) ⟨by linarith [hτ.1, hzero], by linarith [hτ.2, ht.2]⟩).2⟩]
    · exact (not_le_of_gt (hmid (t₀ + τ₁) ⟨by linarith, by linarith [hτ₁.2, ht.2]⟩).1 hu₁).elim
  · by_cases h1 : relayResetOne α₁ α₂ (fun τ ↦ u (t₀ + τ)) (t - t₀)
    · rcases h1 with ⟨τ₁, hτ₁, hu₁, _⟩
      rcases eq_or_lt_of_le hτ₁.1 with hzero | _
      · have hu0 : α₂ ≤ u t₀ := by simpa [← hzero] using hu₁
        rw [relayEval_eq_one_of_le hα ht₀ hu0, relayEval_of_resetOne hα ⟨τ₁, hτ₁, hu₁,
          fun τ hτ ↦ (hmid (t₀ + τ) ⟨by linarith [hτ.1, hzero], by linarith [hτ.2, ht.2]⟩).1⟩]
      · exact (not_le_of_gt (hmid (t₀ + τ₁) ⟨by linarith, by linarith [hτ₁.2, ht.2]⟩).2 hu₁).elim
    · exact relayEval_of_not_reset h0 h1

private lemma exists_visit_of_relayEval_ne {α₁ α₂ r₀ : ℝ} {u : ℝ → ℝ} {a b : ℝ}
    (hα : α₁ < α₂) (ha : 0 ≤ a) (hab : a ≤ b) (hu : ContinuousOn u (Icc 0 b))
    (hne : relayEval α₁ α₂ r₀ u b ≠ relayEval α₁ α₂ r₀ u a) :
    (∃ τ ∈ Ioc a b, u τ ≤ α₁ ∨ α₂ ≤ u τ) ∧
      (relayEval α₁ α₂ r₀ u a = 0 → relayEval α₁ α₂ r₀ u b = 1 → ∃ τ ∈ Ioc a b, α₂ ≤ u τ) ∧
      (relayEval α₁ α₂ r₀ u a = 1 → relayEval α₁ α₂ r₀ u b = 0 → ∃ τ ∈ Ioc a b, u τ ≤ α₁) := by
  have h1 : ∃ τ ∈ Ioc a b, u τ ≤ α₁ ∨ α₂ ≤ u τ := by
    by_contra hnot
    push Not at hnot
    exact hne (relayEval_constOn_of_mem_Ioo hα ha hu (fun τ hτ ↦ hnot τ hτ) b ⟨hab, le_rfl⟩)
  refine ⟨h1, ?_, ?_⟩
  · intro ha0 hb1
    rw [← relayEval_semigroup hα ha hab hu, ha0] at hb1
    by_cases hr1 : relayResetOne α₁ α₂ (fun τ ↦ u (a + τ)) (b - a)
    · rcases hr1 with ⟨τ, hτ, huτ, _⟩
      rcases eq_or_lt_of_le hτ.1 with hzero | _
      · have hle : α₂ ≤ u a := by simpa [← hzero] using huτ
        have : relayEval α₁ α₂ r₀ u a = 1 := relayEval_eq_one_of_le hα ha hle
        linarith
      · exact ⟨a + τ, ⟨by linarith, by linarith [hτ.2]⟩, huτ⟩
    · by_cases hr0 : relayResetZero α₁ α₂ (fun τ ↦ u (a + τ)) (b - a)
      · rw [relayEval_of_resetZero hr0] at hb1; norm_num at hb1
      · rw [relayEval_of_not_reset hr0 hr1] at hb1; norm_num at hb1
  · intro ha1 hb0
    rw [← relayEval_semigroup hα ha hab hu, ha1] at hb0
    by_cases hr0 : relayResetZero α₁ α₂ (fun τ ↦ u (a + τ)) (b - a)
    · rcases hr0 with ⟨τ, hτ, huτ, _⟩
      rcases eq_or_lt_of_le hτ.1 with hzero | _
      · have hle : u a ≤ α₁ := by simpa [← hzero] using huτ
        have : relayEval α₁ α₂ r₀ u a = 0 := relayEval_eq_zero_of_le ha hle
        linarith
      · exact ⟨a + τ, ⟨by linarith, by linarith [hτ.2]⟩, huτ⟩
    · by_cases hr1 : relayResetOne α₁ α₂ (fun τ ↦ u (a + τ)) (b - a)
      · rw [relayEval_of_resetOne hα hr1] at hb0; norm_num at hb0
      · rw [relayEval_of_not_reset hr0 hr1] at hb0; norm_num at hb0

/-- **Finite switching property**: along a continuous input `u` on `[0, T]`, any strictly
increasing sequence of times on which the relay state alternates between `0` and `1` has bounded
cardinality. -/
theorem relayEval_alternating_card_le {α₁ α₂ r₀ T : ℝ} {u : ℝ → ℝ} (hα : α₁ < α₂)
    (hu : ContinuousOn u (Icc 0 T)) (hr₀ : r₀ = 0 ∨ r₀ = 1) :
    ∃ N : ℕ, ∀ (n : ℕ) (τ : Fin (n + 1) → ℝ),
      0 ≤ τ 0 → StrictMono τ → τ ⟨n, Nat.lt_succ_self n⟩ ≤ T →
      (∀ i : Fin n, relayEval α₁ α₂ r₀ u (τ i.succ) ≠ relayEval α₁ α₂ r₀ u (τ i.castSucc)) →
      n ≤ N := by
  have hunif : UniformContinuousOn u (Icc 0 T) := isCompact_Icc.uniformContinuousOn_of_continuous hu
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (α₂ - α₁) (sub_pos.mpr hα)
  refine ⟨2 * Nat.ceil (T / δ) + 2, fun n τ hτ0 hτ_mono hτn halt ↦ ?_⟩
  by_cases hn2 : n ≤ 2
  · omega
  · have hpair : ∀ (k : ℕ) (hk : 2 * k + 2 ≤ n),
        δ ≤ τ ⟨2 * k + 2, by omega⟩ - τ ⟨2 * k, by omega⟩ := by
      intro k hk
      let i0 : Fin (n + 1) := ⟨2 * k, by omega⟩
      let i1 : Fin (n + 1) := ⟨2 * k + 1, by omega⟩
      let i2 : Fin (n + 1) := ⟨2 * k + 2, by omega⟩
      have h01 : τ i0 < τ i1 := hτ_mono (Fin.mk_lt_mk.mpr (by omega))
      have h12 : τ i1 < τ i2 := hτ_mono (Fin.mk_lt_mk.mpr (by omega))
      have hi0_ge : 0 ≤ τ i0 := hτ0.trans (hτ_mono.monotone (Nat.zero_le _))
      have hi1_ge : 0 ≤ τ i1 := hi0_ge.trans h01.le
      have hi1_le : τ i1 ≤ T := (hτ_mono.monotone (by simp [i1, Fin.le_def]; omega)).trans hτn
      have hi2_le : τ i2 ≤ T := (hτ_mono.monotone (by simp [i2, Fin.le_def]; omega)).trans hτn
      have hne01 : relayEval α₁ α₂ r₀ u (τ i1) ≠ relayEval α₁ α₂ r₀ u (τ i0) :=
        halt ⟨2 * k, by omega⟩
      have hne12 : relayEval α₁ α₂ r₀ u (τ i2) ≠ relayEval α₁ α₂ r₀ u (τ i1) :=
        halt ⟨2 * k + 1, by omega⟩
      have hv0 := relayEval_zero_or_one (α₁ := α₁) (α₂ := α₂) (u := u) (t := τ i0) hr₀
      have hv1 := relayEval_zero_or_one (α₁ := α₁) (α₂ := α₂) (u := u) (t := τ i1) hr₀
      have hv2 := relayEval_zero_or_one (α₁ := α₁) (α₂ := α₂) (u := u) (t := τ i2) hr₀
      have hp01 := exists_visit_of_relayEval_ne hα hi0_ge h01.le
        (hu.mono (Icc_subset_Icc_right hi1_le)) hne01
      have hp12 := exists_visit_of_relayEval_ne hα hi1_ge h12.le
        (hu.mono (Icc_subset_Icc_right hi2_le)) hne12
      have hgap : ∀ {s₁ s₂ : ℝ},
          s₁ ∈ Ioc (τ i0) (τ i1) → s₂ ∈ Ioc (τ i1) (τ i2) → α₂ - α₁ ≤ |u s₁ - u s₂| →
          δ ≤ τ i2 - τ i0 := by
        intro s₁ s₂ hs₁ hs₂ hdu_ge
        by_contra hltδ
        have hlt_dist : dist s₁ s₂ < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith [hs₁.2, hs₂.1])]
          linarith [hs₁.1, hs₂.2, not_le.mp hltδ]
        have hdu := hδ s₁ ⟨hi0_ge.trans hs₁.1.le, hs₁.2.trans hi1_le⟩
          s₂ ⟨hi1_ge.trans hs₂.1.le, hs₂.2.trans hi2_le⟩ hlt_dist
        rw [Real.dist_eq] at hdu
        linarith
      rcases hv0 with hv0 | hv0 <;> rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2
      · exact (hne01 (hv1.trans hv0.symm)).elim
      · exact (hne01 (hv1.trans hv0.symm)).elim
      · obtain ⟨s₁, hs₁, hus₁⟩ := hp01.2.1 hv0 hv1
        obtain ⟨s₂, hs₂, hus₂⟩ := hp12.2.2 hv1 hv2
        exact hgap hs₁ hs₂ (by rw [abs_of_pos (by linarith)]; linarith)
      · exact (hne12 (hv2.trans hv1.symm)).elim
      · exact (hne12 (hv2.trans hv1.symm)).elim
      · obtain ⟨s₁, hs₁, hus₁⟩ := hp01.2.2 hv0 hv1
        obtain ⟨s₂, hs₂, hus₂⟩ := hp12.2.1 hv1 hv2
        exact hgap hs₁ hs₂ (by rw [abs_of_neg (by linarith)]; linarith)
      · exact (hne01 (hv1.trans hv0.symm)).elim
      · exact (hne01 (hv1.trans hv0.symm)).elim
    let m := n / 2
    have hm_sum : (m : ℝ) * δ ≤ T := by
      have htele : ∀ (j : ℕ) (hj : 2 * j ≤ n),
          (j : ℝ) * δ ≤ τ ⟨2 * j, by omega⟩ - τ 0 := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          have hj' : 2 * j ≤ n := by omega
          have hstep := hpair j hj
          have hprev := ih hj'
          have hidx : (⟨2 * j + 2, by omega⟩ : Fin (n + 1)) = ⟨2 * (j + 1), by omega⟩ :=
            Fin.ext (by ring)
          calc ((j + 1 : ℕ) : ℝ) * δ = (j : ℝ) * δ + δ := by push_cast; ring
            _ ≤ (τ ⟨2 * j, by omega⟩ - τ 0) +
                (τ ⟨2 * j + 2, by omega⟩ - τ ⟨2 * j, by omega⟩) := add_le_add hprev hstep
            _ = τ ⟨2 * (j + 1), by omega⟩ - τ 0 := by rw [← hidx]; ring
      have hm2 : 2 * m ≤ n := Nat.mul_div_le n 2
      have hle := htele m hm2
      have hτm : τ ⟨2 * m, by omega⟩ ≤ T :=
        (hτ_mono.monotone (by simp [Fin.le_def]; omega)).trans hτn
      linarith
    have hm_ceil : (m : ℝ) ≤ (Nat.ceil (T / δ) : ℝ) :=
      (le_div_iff₀ hδ_pos).mpr hm_sum |>.trans (Nat.le_ceil _)
    have hm_nat : m ≤ Nat.ceil (T / δ) := Nat.cast_le.mp hm_ceil
    omega

end Relay

/-! ### 3. Borel Measurability of Relay Reset Loci -/

section Measurability

private lemma relayResetZero_iff_closed_union {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Icc 0 t)) {α : ℝ × ℝ} (hα : α.1 < α.2) :
    relayResetZero α.1 α.2 u t ↔
      ∃ n : ℕ, ∃ t₁ : Icc 0 t,
        u t₁.1 ≤ α.1 ∧ ∀ τ : ℝ, t₁.1 ≤ τ → τ ≤ t → u τ ≤ α.2 - 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨t₁, ht₁, hu₁, hlt⟩
    have hcomp : IsCompact (Icc t₁ t) := isCompact_Icc
    have hne : (Icc t₁ t).Nonempty := ⟨t₁, left_mem_Icc.mpr ht₁.2⟩
    have hcont_sub : ContinuousOn u (Icc t₁ t) := hu.mono (Icc_subset_Icc_left ht₁.1)
    obtain ⟨τ_max, hτ_max_mem, hτ_max⟩ := hcomp.exists_isMaxOn hne hcont_sub
    have hmax_lt : u τ_max < α.2 := by
      rcases eq_or_lt_of_le hτ_max_mem.1 with rfl | hgt
      · exact hu₁.trans_lt hα
      · exact hlt τ_max ⟨hgt, hτ_max_mem.2⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hmax_lt)
    refine ⟨n, ⟨t₁, ht₁⟩, hu₁, fun τ h₁ h₂ ↦ ?_⟩
    have hle : u τ ≤ u τ_max := hτ_max ⟨h₁, h₂⟩
    linarith
  · rintro ⟨n, ⟨t₁, ht₁⟩, hu₁, hle⟩
    refine ⟨t₁, ht₁, hu₁, fun τ hτ ↦ ?_⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith [hle τ hτ.1.le hτ.2]

private lemma relayResetOne_iff_closed_union {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Icc 0 t)) {α : ℝ × ℝ} (hα : α.1 < α.2) :
    relayResetOne α.1 α.2 u t ↔
      ∃ n : ℕ, ∃ t₁ : Icc 0 t,
        α.2 ≤ u t₁.1 ∧ ∀ τ : ℝ, t₁.1 ≤ τ → τ ≤ t → α.1 + 1 / ((n : ℝ) + 1) ≤ u τ := by
  constructor
  · rintro ⟨t₁, ht₁, hu₁, hgt⟩
    have hcomp : IsCompact (Icc t₁ t) := isCompact_Icc
    have hne : (Icc t₁ t).Nonempty := ⟨t₁, left_mem_Icc.mpr ht₁.2⟩
    have hcont_sub : ContinuousOn u (Icc t₁ t) := hu.mono (Icc_subset_Icc_left ht₁.1)
    obtain ⟨τ_min, hτ_min_mem, hτ_min⟩ := hcomp.exists_isMinOn hne hcont_sub
    have hmin_gt : α.1 < u τ_min := by
      rcases eq_or_lt_of_le hτ_min_mem.1 with rfl | hlt
      · exact hα.trans_le hu₁
      · exact hgt τ_min ⟨hlt, hτ_min_mem.2⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hmin_gt)
    refine ⟨n, ⟨t₁, ht₁⟩, hu₁, fun τ h₁ h₂ ↦ ?_⟩
    have hge : u τ_min ≤ u τ := hτ_min ⟨h₁, h₂⟩
    linarith
  · rintro ⟨n, ⟨t₁, ht₁⟩, hu₁, hge⟩
    refine ⟨t₁, ht₁, hu₁, fun τ hτ ↦ ?_⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith [hge τ hτ.1.le hτ.2]

/-- Borel measurability of the lower reset locus intersected with `{α | α.1 < α.2}` for any
continuous input `u` on `[0, t]`. -/
theorem measurableSet_relayResetZero_inter_lt {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Icc 0 t)) :
    MeasurableSet {α : ℝ × ℝ | α.1 < α.2 ∧ relayResetZero α.1 α.2 u t} := by
  let C : ℕ → Set (ℝ × ℝ) := fun n ↦
    Prod.fst '' {p : (ℝ × ℝ) × Icc 0 t |
      u p.2.1 ≤ p.1.1 ∧ ∀ τ : ℝ, p.2.1 ≤ τ → τ ≤ t → u τ ≤ p.1.2 - 1 / ((n : ℝ) + 1)}
  have heq : {α : ℝ × ℝ | α.1 < α.2 ∧ relayResetZero α.1 α.2 u t} =
      {α : ℝ × ℝ | α.1 < α.2} ∩ ⋃ n : ℕ, C n := by
    ext α
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, C, mem_image]
    constructor
    · rintro ⟨hα, h0⟩
      refine ⟨hα, ?_⟩
      obtain ⟨n, t₁, hu₁, hle⟩ := (relayResetZero_iff_closed_union hu hα).mp h0
      exact ⟨n, (α, t₁), ⟨hu₁, hle⟩, rfl⟩
    · rintro ⟨hα, n, ⟨β, t₁⟩, ⟨hu₁, hle⟩, hfst⟩
      dsimp only at hfst
      subst hfst
      exact ⟨hα, (relayResetZero_iff_closed_union hu hα).mpr ⟨n, t₁, hu₁, hle⟩⟩
  rw [heq]
  refine (isOpen_lt continuous_fst continuous_snd).measurableSet.inter
    (MeasurableSet.iUnion fun n ↦ ?_)
  have hS_closed : IsClosed {p : (ℝ × ℝ) × Icc 0 t |
      u p.2.1 ≤ p.1.1 ∧ ∀ τ : ℝ, p.2.1 ≤ τ → τ ≤ t → u τ ≤ p.1.2 - 1 / ((n : ℝ) + 1)} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨⟨α₁, α₂⟩, ⟨t₁, ht₁⟩⟩ hp
    simp only [mem_compl_iff, mem_ofPred_eq, not_and, not_forall, not_le] at hp
    have hu_cont : Continuous (fun s : Icc 0 t ↦ u s.1) :=
      continuousOn_iff_continuous_domRestrict.mp hu
    by_cases h1 : α₁ < u t₁
    · have ho : IsOpen {p : (ℝ × ℝ) × Icc 0 t | p.1.1 < u p.2.1} :=
        isOpen_lt (continuous_fst.comp continuous_fst) (hu_cont.comp continuous_snd)
      exact Filter.mem_of_superset (ho.mem_nhds h1) fun q hq hbad ↦
        (not_le_of_gt hq hbad.1).elim
    · push Not at h1
      obtain ⟨τ, hτ1, hτ2, hτ_lt⟩ := hp h1
      rcases eq_or_lt_of_le hτ1 with rfl | hτ1_lt
      · have ho : IsOpen {p : (ℝ × ℝ) × Icc 0 t | p.1.2 - 1 / ((n : ℝ) + 1) < u p.2.1} :=
          isOpen_lt ((continuous_snd.comp continuous_fst).sub continuous_const)
            (hu_cont.comp continuous_snd)
        refine Filter.mem_of_superset (ho.mem_nhds hτ_lt) fun q hq ⟨_, hq2⟩ ↦ ?_
        exact not_le_of_gt hq (hq2 q.2.1 le_rfl q.2.2.2)
      · have ho : IsOpen {p : (ℝ × ℝ) × Icc 0 t |
            p.2.1 < τ ∧ p.1.2 - 1 / ((n : ℝ) + 1) < u τ} :=
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).inter
            (isOpen_lt ((continuous_snd.comp continuous_fst).sub continuous_const) continuous_const)
        refine Filter.mem_of_superset (ho.mem_nhds ⟨hτ1_lt, hτ_lt⟩) fun q hq ⟨_, hq2⟩ ↦ ?_
        exact not_le_of_gt hq.2 (hq2 τ hq.1.le hτ2)
  exact (isClosedMap_fst_of_compactSpace _ hS_closed).measurableSet

/-- Borel measurability of the upper reset locus intersected with `{α | α.1 < α.2}` for any
continuous input `u` on `[0, t]`. -/
theorem measurableSet_relayResetOne_inter_lt {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Icc 0 t)) :
    MeasurableSet {α : ℝ × ℝ | α.1 < α.2 ∧ relayResetOne α.1 α.2 u t} := by
  let C : ℕ → Set (ℝ × ℝ) := fun n ↦
    Prod.fst '' {p : (ℝ × ℝ) × Icc 0 t |
      p.1.2 ≤ u p.2.1 ∧ ∀ τ : ℝ, p.2.1 ≤ τ → τ ≤ t → p.1.1 + 1 / ((n : ℝ) + 1) ≤ u τ}
  have heq : {α : ℝ × ℝ | α.1 < α.2 ∧ relayResetOne α.1 α.2 u t} =
      {α : ℝ × ℝ | α.1 < α.2} ∩ ⋃ n : ℕ, C n := by
    ext α
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, C, mem_image]
    constructor
    · rintro ⟨hα, h1⟩
      refine ⟨hα, ?_⟩
      obtain ⟨n, t₁, hu₁, hge⟩ := (relayResetOne_iff_closed_union hu hα).mp h1
      exact ⟨n, (α, t₁), ⟨hu₁, hge⟩, rfl⟩
    · rintro ⟨hα, n, ⟨β, t₁⟩, ⟨hu₁, hge⟩, hfst⟩
      dsimp only at hfst
      subst hfst
      exact ⟨hα, (relayResetOne_iff_closed_union hu hα).mpr ⟨n, t₁, hu₁, hge⟩⟩
  rw [heq]
  refine (isOpen_lt continuous_fst continuous_snd).measurableSet.inter
    (MeasurableSet.iUnion fun n ↦ ?_)
  have hS_closed : IsClosed {p : (ℝ × ℝ) × Icc 0 t |
      p.1.2 ≤ u p.2.1 ∧ ∀ τ : ℝ, p.2.1 ≤ τ → τ ≤ t → p.1.1 + 1 / ((n : ℝ) + 1) ≤ u τ} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨⟨α₁, α₂⟩, ⟨t₁, ht₁⟩⟩ hp
    simp only [mem_compl_iff, mem_ofPred_eq, not_and, not_forall, not_le] at hp
    have hu_cont : Continuous (fun s : Icc 0 t ↦ u s.1) :=
      continuousOn_iff_continuous_domRestrict.mp hu
    by_cases h1 : u t₁ < α₂
    · have ho : IsOpen {p : (ℝ × ℝ) × Icc 0 t | u p.2.1 < p.1.2} :=
        isOpen_lt (hu_cont.comp continuous_snd) (continuous_snd.comp continuous_fst)
      exact Filter.mem_of_superset (ho.mem_nhds h1) fun q hq hbad ↦
        (not_le_of_gt hq hbad.1).elim
    · push Not at h1
      obtain ⟨τ, hτ1, hτ2, hτ_lt⟩ := hp h1
      rcases eq_or_lt_of_le hτ1 with rfl | hτ1_lt
      · have ho : IsOpen {p : (ℝ × ℝ) × Icc 0 t | u p.2.1 < p.1.1 + 1 / ((n : ℝ) + 1)} :=
          isOpen_lt (hu_cont.comp continuous_snd)
            ((continuous_fst.comp continuous_fst).add continuous_const)
        refine Filter.mem_of_superset (ho.mem_nhds hτ_lt) fun q hq ⟨_, hq2⟩ ↦ ?_
        exact not_le_of_gt hq (hq2 q.2.1 le_rfl q.2.2.2)
      · have ho : IsOpen {p : (ℝ × ℝ) × Icc 0 t |
            p.2.1 < τ ∧ u τ < p.1.1 + 1 / ((n : ℝ) + 1)} :=
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).inter
            (isOpen_lt continuous_const ((continuous_fst.comp continuous_fst).add continuous_const))
        refine Filter.mem_of_superset (ho.mem_nhds ⟨hτ1_lt, hτ_lt⟩) fun q hq ⟨_, hq2⟩ ↦ ?_
        exact not_le_of_gt hq.2 (hq2 τ hq.1.le hτ2)
  exact (isClosedMap_fst_of_compactSpace _ hS_closed).measurableSet

/-- For any measurable `P ⊆ {α | α.1 < α.2}`, measurable initial state `r₀`, and continuous
input `u` on `[0, t]`, `P.indicator (fun α ↦ relayEval α.1 α.2 (r₀ α) u t)` is measurable. -/
theorem measurable_indicator_relayEval {P : Set (ℝ × ℝ)} (hP_meas : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) {r₀ : ℝ × ℝ → ℝ} (hr₀ : Measurable r₀)
    {u : ℝ → ℝ} {t : ℝ} (hu : ContinuousOn u (Icc 0 t)) :
    Measurable (P.indicator fun α ↦ relayEval α.1 α.2 (r₀ α) u t) := by
  classical
  let S0 : Set (ℝ × ℝ) := P ∩ {α | α.1 < α.2 ∧ relayResetZero α.1 α.2 u t}
  let S1 : Set (ℝ × ℝ) := P ∩ {α | α.1 < α.2 ∧ relayResetOne α.1 α.2 u t}
  have hS0 : MeasurableSet S0 := hP_meas.inter (measurableSet_relayResetZero_inter_lt hu)
  have hS1 : MeasurableSet S1 := hP_meas.inter (measurableSet_relayResetOne_inter_lt hu)
  have heq : (P.indicator fun α ↦ relayEval α.1 α.2 (r₀ α) u t) =
      fun α ↦ if α ∈ S0 then 0 else if α ∈ S1 then 1 else P.indicator r₀ α := by
    ext α
    by_cases hα : α ∈ P
    · simp only [indicator_of_mem hα, S0, S1, mem_inter_iff, mem_ofPred_eq, hα, true_and,
        hP_lt α hα, relayEval_def]
    · simp [S0, S1, hα]
  rw [heq]
  exact Measurable.ite hS0 measurable_const
    (Measurable.ite hS1 measurable_const (hr₀.indicator hP_meas))

end Measurability

/-! ### 4. Preisach Domains, Densities, and `L¹` State Spaces -/

section PreisachDomain

/-- Canonical **unit Preisach triangle** `{(α₁, α₂) ∈ ℝ × ℝ | 0 ≤ α₁ ∧ α₁ < α₂ ∧ α₂ ≤ 1}`. -/
@[expose]
def unitPreisachDomain : Set (ℝ × ℝ) :=
  {α | 0 ≤ α.1 ∧ α.1 < α.2 ∧ α.2 ≤ 1}

/-- Defining equality for `PaperLib.Dynamics.unitPreisachDomain`. -/
theorem unitPreisachDomain_def :
    unitPreisachDomain = {α : ℝ × ℝ | 0 ≤ α.1 ∧ α.1 < α.2 ∧ α.2 ≤ 1} := rfl

/-- Membership characterization for `PaperLib.Dynamics.unitPreisachDomain`. -/
@[grind =]
theorem mem_unitPreisachDomain_iff {α : ℝ × ℝ} :
    α ∈ unitPreisachDomain ↔ 0 ≤ α.1 ∧ α.1 < α.2 ∧ α.2 ≤ 1 := Iff.rfl

/-- `PaperLib.Dynamics.unitPreisachDomain` is Borel measurable. -/
theorem measurableSet_unitPreisachDomain : MeasurableSet unitPreisachDomain :=
  (isClosed_le continuous_const continuous_fst).measurableSet.inter
    ((isOpen_lt continuous_fst continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd continuous_const).measurableSet)

/-- `PaperLib.Dynamics.unitPreisachDomain` lies inside `[0, 1] × [0, 1]`. -/
theorem unitPreisachDomain_subset_Icc :
    unitPreisachDomain ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  intro α hα
  exact ⟨⟨hα.1, hα.2.1.le.trans hα.2.2⟩, ⟨hα.1.trans hα.2.1.le, hα.2.2⟩⟩

/-- `PaperLib.Dynamics.unitPreisachDomain` is nonempty (contains `(1/4, 3/4)`). -/
theorem unitPreisachDomain_nonempty : unitPreisachDomain.Nonempty :=
  ⟨(1 / 4, 3 / 4), by rw [mem_unitPreisachDomain_iff]; norm_num⟩

private lemma volume_unitSquare_eq_one : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

/-- `volume.restrict unitPreisachDomain` is a finite measure (bounded by area `1`). -/
theorem volume_unitPreisachDomain_le_one : volume unitPreisachDomain ≤ 1 :=
  (measure_mono unitPreisachDomain_subset_Icc).trans volume_unitSquare_eq_one.le

/-- Finite measure instance for `volume.restrict unitPreisachDomain`. -/
instance isFiniteMeasure_unitPreisachDomain :
    IsFiniteMeasure (volume.restrict unitPreisachDomain) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_unitPreisachDomain_le_one.trans_lt (by simp)⟩

/-- Exact area of the unit Preisach triangle: `∫ α in unitPreisachDomain, (1 : ℝ) = 1 / 2`. -/
theorem integral_one_unitPreisachDomain : ∫ _ in unitPreisachDomain, (1 : ℝ) = 1 / 2 := by
  have hbox_lt_top : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [volume_unitSquare_eq_one]; exact ENNReal.one_ne_top
  have hint_prod : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (Icc 0 1 ×ˢ Icc 0 1) volume :=
    integrableOn_const hbox_lt_top
  have hint : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) unitPreisachDomain volume :=
    hint_prod.mono_set unitPreisachDomain_subset_Icc
  let g : ℝ → ℝ → ℝ := fun α₁ α₂ ↦ unitPreisachDomain.indicator (fun _ ↦ (1 : ℝ)) (α₁, α₂)
  have hg : Function.uncurry g = unitPreisachDomain.indicator fun _ : ℝ × ℝ ↦ (1 : ℝ) := by
    ext ⟨α₁, α₂⟩; rfl
  have hind : (∫ _ in unitPreisachDomain, (1 : ℝ)) =
      ∫ α₂ : ℝ, ∫ α₁ : ℝ, g α₁ α₂ := by
    rw [← integral_indicator measurableSet_unitPreisachDomain]
    have hprod_int : Integrable (Function.uncurry g) (volume.prod volume) := by
      rw [hg, ← Measure.volume_eq_prod]
      exact (integrable_indicator_iff measurableSet_unitPreisachDomain).mpr hint
    rw [Measure.volume_eq_prod, ← hg]
    exact integral_prod_symm _ hprod_int
  rw [hind]
  have hinner : ∀ α₂ : ℝ, (∫ α₁ : ℝ, g α₁ α₂) = (Icc (0 : ℝ) 1).indicator id α₂ := by
    intro α₂
    by_cases hα₂ : α₂ ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hα₂, id_eq]
      have hset : (fun α₁ ↦ g α₁ α₂) = (Ico 0 α₂).indicator (fun _ ↦ 1) := by
        ext α₁
        simp only [g, indicator, mem_unitPreisachDomain_iff, mem_Ico]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 ⟨h1.1, h1.2.1⟩
        · exfalso; exact h1 ⟨h2.1, h2.2, hα₂.2⟩
        · rfl
      rw [hset, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hα₂.1]
    · rw [indicator_of_notMem hα₂]
      have hzero : (fun α₁ ↦ g α₁ α₂) = 0 := by
        ext α₁
        simp only [g, Pi.zero_apply, indicator, mem_unitPreisachDomain_iff]
        split_ifs with h1
        · exfalso; exact hα₂ ⟨h1.1.trans h1.2.1.le, h1.2.2⟩
        · rfl
      simp [hzero]
  simp_rw [hinner, integral_indicator measurableSet_Icc]
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]
  change ∫ x in (0 : ℝ)..1, x = 1 / 2
  rw [integral_id]
  norm_num

/-- Exact Lebesgue measure of `PaperLib.Dynamics.unitPreisachDomain` is `ENNReal.ofReal (1 / 2)`.
-/
theorem volume_unitPreisachDomain :
    volume unitPreisachDomain = ENNReal.ofReal (1 / 2) := by
  have hne_top : volume unitPreisachDomain ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top volume_unitPreisachDomain_le_one
  have hreal : (volume unitPreisachDomain).toReal = 1 / 2 := by
    simpa [measureReal_def, setIntegral_const, smul_eq_mul, mul_one] using
      integral_one_unitPreisachDomain
  rw [← ENNReal.ofReal_toReal hne_top, hreal]

/-- An admissible **Preisach probability density** on a Borel subset `P ⊆ {α.1 < α.2}`:
`q` is Borel measurable, strictly positive on `P`, uniformly bounded above on `P`, and satisfies
`∫ α in P, q α = 1`. -/
@[expose]
def IsPreisachDensity (P : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ) : Prop :=
  MeasurableSet P ∧ (∀ α ∈ P, α.1 < α.2) ∧ Measurable q ∧ (∀ α ∈ P, 0 < q α) ∧
    (∃ M, ∀ α ∈ P, q α ≤ M) ∧ ∫ α in P, q α = 1

/-- Explicit defining formula for `PaperLib.Dynamics.IsPreisachDensity`. -/
theorem isPreisachDensity_def (P : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ) :
    IsPreisachDensity P q = (MeasurableSet P ∧ (∀ α ∈ P, α.1 < α.2) ∧ Measurable q ∧
      (∀ α ∈ P, 0 < q α) ∧ (∃ M, ∀ α ∈ P, q α ≤ M) ∧ ∫ α in P, q α = 1) := rfl

/-- Equational characterization of `PaperLib.Dynamics.IsPreisachDensity`. -/
@[grind =]
theorem isPreisachDensity_iff {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} :
    IsPreisachDensity P q ↔ MeasurableSet P ∧ (∀ α ∈ P, α.1 < α.2) ∧ Measurable q ∧
      (∀ α ∈ P, 0 < q α) ∧ (∃ M, ∀ α ∈ P, q α ≤ M) ∧ ∫ α in P, q α = 1 := Iff.rfl

/-- Essential upper bound `sup_{α ∈ P} q α` (well-behaved on `IsPreisachDensity` domains). -/
@[expose]
noncomputable def densitySup (P : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ) : ℝ :=
  sSup (q '' P)

/-- Defining equality for `PaperLib.Dynamics.densitySup`. -/
theorem densitySup_def (P : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ) :
    densitySup P q = sSup (q '' P) := rfl

namespace IsPreisachDensity

/-- Borel measurability of the domain `P`. -/
theorem measurableSet {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q) :
    MeasurableSet P := hq.1

/-- Every threshold pair in `P` satisfies `α.1 < α.2`. -/
theorem lt {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q)
    {α : ℝ × ℝ} (hα : α ∈ P) : α.1 < α.2 := hq.2.1 α hα

/-- Borel measurability of `q`. -/
theorem measurable {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q) :
    Measurable q := hq.2.2.1

/-- Strict positivity of `q` on `P`. -/
theorem pos {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q)
    {α : ℝ × ℝ} (hα : α ∈ P) : 0 < q α := hq.2.2.2.1 α hα

/-- Nonnegativity of `q` on `P`. -/
theorem nonneg {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q)
    {α : ℝ × ℝ} (hα : α ∈ P) : 0 ≤ q α := (hq.pos hα).le

/-- Uniform upper bound existence on `P`. -/
theorem exists_bound {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q) :
    ∃ M, ∀ α ∈ P, q α ≤ M := hq.2.2.2.2.1

/-- Probability mass normalization `∫ α in P, q α = 1`. -/
theorem integral_eq_one {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q) :
    ∫ α in P, q α = 1 := hq.2.2.2.2.2

/-- Normalization `∫_P q = 1` automatically forces `P.Nonempty` (since integral over `∅` is `0`). -/
theorem nonempty {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q) :
    P.Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have := hq.integral_eq_one
  simp [hempty] at this

/-- Integrability of `q` on `P` (automatic from `∫_P q = 1 ≠ 0`). -/
theorem integrableOn {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q) :
    IntegrableOn q P volume := by
  by_contra hnot
  have := hq.integral_eq_one
  rw [MeasureTheory.integral_undef hnot] at this
  norm_num at this

/-- Upper boundedness of `q '' P`. -/
theorem bddAbove_image {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q) :
    BddAbove (q '' P) := by
  obtain ⟨M, hM⟩ := hq.exists_bound
  exact ⟨M, by rintro _ ⟨α, hα, rfl⟩; exact hM α hα⟩

/-- Pointwise bound by `densitySup`. -/
theorem le_densitySup {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q)
    {α : ℝ × ℝ} (hα : α ∈ P) : q α ≤ densitySup P q :=
  le_csSup hq.bddAbove_image (mem_image_of_mem q hα)

/-- Positivity of `densitySup`. -/
theorem densitySup_pos {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q) :
    0 < densitySup P q := by
  obtain ⟨α, hα⟩ := hq.nonempty
  exact (hq.pos hα).trans_le (hq.le_densitySup hα)

end IsPreisachDensity

/-- Pointwise-compatible **Preisach state function** on `P` at input value `u₀`: measurable
and satisfying `IsRelayCompatible α.1 α.2 u₀ (r α)` for all `α ∈ P`. -/
@[expose]
def IsPreisachState (P : Set (ℝ × ℝ)) (u₀ : ℝ) (r : ℝ × ℝ → ℝ) : Prop :=
  Measurable r ∧ ∀ α ∈ P, IsRelayCompatible α.1 α.2 u₀ (r α)

/-- Defining equality for `PaperLib.Dynamics.IsPreisachState`. -/
theorem isPreisachState_def (P : Set (ℝ × ℝ)) (u₀ : ℝ) (r : ℝ × ℝ → ℝ) :
    IsPreisachState P u₀ r = (Measurable r ∧ ∀ α ∈ P, IsRelayCompatible α.1 α.2 u₀ (r α)) := rfl

/-- Equational characterization of `PaperLib.Dynamics.IsPreisachState`. -/
@[grind =]
theorem isPreisachState_iff {P : Set (ℝ × ℝ)} {u₀ : ℝ} {r : ℝ × ℝ → ℝ} :
    IsPreisachState P u₀ r ↔ Measurable r ∧ ∀ α ∈ P, IsRelayCompatible α.1 α.2 u₀ (r α) := Iff.rfl

/-- Canonical **`L¹(P)` Preisach state predicate** inside the Mathlib Banach space
`MeasureTheory.Lp ℝ 1 (volume.restrict P)`: holds when `r` is compatible `a.e.` on `P`. -/
@[expose]
def IsPreisachStateLp (P : Set (ℝ × ℝ)) (u₀ : ℝ)
    (r : MeasureTheory.Lp ℝ 1 (volume.restrict P)) : Prop :=
  ∀ᵐ α ∂(volume.restrict P), IsRelayCompatible α.1 α.2 u₀ (r α)

/-- Defining equality for `PaperLib.Dynamics.IsPreisachStateLp`. -/
theorem isPreisachStateLp_def (P : Set (ℝ × ℝ)) (u₀ : ℝ)
    (r : MeasureTheory.Lp ℝ 1 (volume.restrict P)) :
    IsPreisachStateLp P u₀ r =
      (∀ᵐ α ∂(volume.restrict P), IsRelayCompatible α.1 α.2 u₀ (r α)) := rfl

/-- Equational characterization of `PaperLib.Dynamics.IsPreisachStateLp`. -/
@[grind =]
theorem isPreisachStateLp_iff {P : Set (ℝ × ℝ)} {u₀ : ℝ}
    {r : MeasureTheory.Lp ℝ 1 (volume.restrict P)} :
    IsPreisachStateLp P u₀ r ↔
      ∀ᵐ α ∂(volume.restrict P), IsRelayCompatible α.1 α.2 u₀ (r α) := Iff.rfl

/-- Any pointwise compatible `IsPreisachState` on a measurable finite-measure domain `P` lies
in `MemLp r 1 (volume.restrict P)`. -/
theorem IsPreisachState.memLp {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    [IsFiniteMeasure (volume.restrict P)]
    {u₀ : ℝ} {r : ℝ × ℝ → ℝ} (hr : IsPreisachState P u₀ r) :
    MemLp r 1 (volume.restrict P) := by
  refine MemLp.of_bound hr.1.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem hP] with α hα
  rw [Real.norm_eq_abs]
  rcases (hr.2 α hα).zero_or_one with h | h <;> simp [h]

/-- Canonical element of `MeasureTheory.Lp ℝ 1 (volume.restrict P)` defined by a pointwise
compatible `IsPreisachState`. -/
@[expose]
noncomputable def IsPreisachState.toLp {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    [IsFiniteMeasure (volume.restrict P)]
    {u₀ : ℝ} {r : ℝ × ℝ → ℝ} (hr : IsPreisachState P u₀ r) :
    MeasureTheory.Lp ℝ 1 (volume.restrict P) :=
  (hr.memLp hP).toLp r

/-- Almost-everywhere equality between `hr.toLp hP` and `r` on `volume.restrict P`. -/
theorem IsPreisachState.coeFn_toLp {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    [IsFiniteMeasure (volume.restrict P)]
    {u₀ : ℝ} {r : ℝ × ℝ → ℝ} (hr : IsPreisachState P u₀ r) :
    (hr.toLp hP : ℝ × ℝ → ℝ) =ᵐ[volume.restrict P] r :=
  MemLp.coeFn_toLp (hr.memLp hP)

/-- The canonical `Lp` element of a pointwise `IsPreisachState` satisfies `IsPreisachStateLp`. -/
theorem isPreisachStateLp_toLp {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    [IsFiniteMeasure (volume.restrict P)]
    {u₀ : ℝ} {r : ℝ × ℝ → ℝ} (hr : IsPreisachState P u₀ r) :
    IsPreisachStateLp P u₀ (hr.toLp hP) := by
  rw [isPreisachStateLp_iff]
  filter_upwards [ae_restrict_mem hP, hr.coeFn_toLp hP] with α hα heq
  rw [heq]
  exact hr.2 α hα

end PreisachDomain

/-! ### 5. Benchmark Witnesses and Counterexamples -/

section Witnesses

/-- Uniform probability density `q ≡ 2` on `unitPreisachDomain` (since `area(P) = 1 / 2`). -/
@[expose]
def uniformUnitDensity (_α : ℝ × ℝ) : ℝ := 2

/-- Defining equality for `PaperLib.Dynamics.uniformUnitDensity`. -/
theorem uniformUnitDensity_def (α : ℝ × ℝ) : uniformUnitDensity α = 2 := rfl

/-- `PaperLib.Dynamics.uniformUnitDensity` is a genuine `IsPreisachDensity` on
`unitPreisachDomain`. -/
theorem isPreisachDensity_uniformUnitDensity :
    IsPreisachDensity unitPreisachDomain uniformUnitDensity := by
  refine ⟨measurableSet_unitPreisachDomain, fun α hα ↦ hα.2.1, measurable_const,
    fun _ _ ↦ by norm_num [uniformUnitDensity_def],
    ⟨2, fun _ _ ↦ by norm_num [uniformUnitDensity_def]⟩, ?_⟩
  simp only [uniformUnitDensity_def]
  have hint : ∫ _ in unitPreisachDomain, (2 : ℝ) = ∫ _ in unitPreisachDomain, (2 : ℝ) * 1 := by
    simp
  rw [hint, MeasureTheory.integral_const_mul, integral_one_unitPreisachDomain]
  norm_num

/-- Discontinuous counterexample showing `relayEval_semigroup` genuinely requires continuity of the
input: infinitely fast `{0, 1}` oscillation strictly below `t = 1` prevents any last visit at
`t = 1`, while resetting the relay to `0` at `s = 1 / 2`. -/
theorem not_relayEval_semigroup_of_discontinuous :
    ∃ (α₁ α₂ r₀ s t : ℝ) (u : ℝ → ℝ),
      α₁ < α₂ ∧ 0 ≤ s ∧ s ≤ t ∧ IsRelayCompatible α₁ α₂ (u 0) r₀ ∧
      relayEval α₁ α₂ (relayEval α₁ α₂ r₀ u s) (fun τ ↦ u (s + τ)) (t - s) ≠
        relayEval α₁ α₂ r₀ u t := by
  let u : ℝ → ℝ := fun τ ↦
    if 1 ≤ τ then 1 / 2 else if ⌊1 / (1 - τ)⌋₊ % 2 = 0 then 0 else 1
  have hu_one : u 1 = 1 / 2 := by simp [u]
  have hu_zero : u 0 = 1 := by simp [u]
  have hu_at_half : u (1 / 2) = 0 := by norm_num [u]
  have hu_node : ∀ n : ℕ, 0 < n → u (1 - 1 / (n : ℝ)) = if n % 2 = 0 then 0 else 1 := by
    intro n hn
    have hne0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hlt1 : 1 - 1 / (n : ℝ) < 1 := by
      have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      linarith
    have hinv : 1 / (1 - (1 - 1 / (n : ℝ))) = (n : ℝ) := by
      field_simp
      ring
    dsimp [u]
    simp only [hlt1.not_ge, ↓reduceIte, hinv, Nat.floor_natCast]
  have hno_z : ∀ {s₀ : ℝ}, 0 ≤ s₀ →
      ¬ relayResetZero (1 / 4) (3 / 4) (fun τ ↦ u (s₀ + τ)) (1 - s₀) := by
    intro s₀ _ ⟨t₁, ht₁, hu₁, hlt⟩
    have ht1_lt : s₀ + t₁ < 1 := by
      rcases lt_or_eq_of_le (by linarith [ht₁.2] : s₀ + t₁ ≤ 1) with hlt1 | heq1
      · exact hlt1
      · have : u (s₀ + t₁) = 1 / 2 := by rw [heq1, hu_one]
        linarith
    let k : ℕ := ⌊1 / (1 - (s₀ + t₁))⌋₊ + 1
    let n : ℕ := 2 * k + 1
    have hn_pos : 0 < n := by omega
    have hn_real_gt : 1 / (1 - (s₀ + t₁)) < (n : ℝ) := by
      have hk_gt : 1 / (1 - (s₀ + t₁)) < (k : ℝ) := by
        simpa [k] using Nat.lt_floor_add_one (1 / (1 - (s₀ + t₁)))
      have hk_le_n : (k : ℝ) < (n : ℝ) := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast [n]
        linarith
      exact hk_gt.trans hk_le_n
    have hdiv_lt : 1 / (n : ℝ) < 1 - (s₀ + t₁) := by
      have hsub_pos : 0 < 1 - (s₀ + t₁) := sub_pos.mpr ht1_lt
      have hinv_lt : (n : ℝ)⁻¹ < 1 - (s₀ + t₁) :=
        inv_lt_of_inv_lt₀ hsub_pos (by simpa [one_div] using hn_real_gt)
      simpa [one_div] using hinv_lt
    let τ_w := 1 - 1 / (n : ℝ) - s₀
    have hτw_mem : τ_w ∈ Ioc t₁ (1 - s₀) := by
      refine ⟨by dsimp [τ_w]; linarith, ?_⟩
      dsimp [τ_w]
      have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      linarith
    have hbad := hlt τ_w hτw_mem
    have hu_w : u (s₀ + τ_w) = 1 := by
      have heq : s₀ + τ_w = 1 - 1 / (n : ℝ) := by dsimp [τ_w]; ring
      rw [heq, hu_node n hn_pos]
      have hmod : n % 2 ≠ 0 := by omega
      simp [hmod]
    linarith
  have hno_o : ∀ {s₀ : ℝ}, 0 ≤ s₀ →
      ¬ relayResetOne (1 / 4) (3 / 4) (fun τ ↦ u (s₀ + τ)) (1 - s₀) := by
    intro s₀ _ ⟨t₁, ht₁, hu₁, hgt⟩
    have ht1_lt : s₀ + t₁ < 1 := by
      rcases lt_or_eq_of_le (by linarith [ht₁.2] : s₀ + t₁ ≤ 1) with hlt1 | heq1
      · exact hlt1
      · have : u (s₀ + t₁) = 1 / 2 := by rw [heq1, hu_one]
        linarith
    let k : ℕ := ⌊1 / (1 - (s₀ + t₁))⌋₊ + 1
    let n : ℕ := 2 * k
    have hn_pos : 0 < n := by omega
    have hn_real_gt : 1 / (1 - (s₀ + t₁)) < (n : ℝ) := by
      have hk_gt : 1 / (1 - (s₀ + t₁)) < (k : ℝ) := by
        simpa [k] using Nat.lt_floor_add_one (1 / (1 - (s₀ + t₁)))
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast [n]
        linarith
      exact hk_gt.trans_le hk_le_n
    have hdiv_lt : 1 / (n : ℝ) < 1 - (s₀ + t₁) := by
      have hsub_pos : 0 < 1 - (s₀ + t₁) := sub_pos.mpr ht1_lt
      have hinv_lt : (n : ℝ)⁻¹ < 1 - (s₀ + t₁) :=
        inv_lt_of_inv_lt₀ hsub_pos (by simpa [one_div] using hn_real_gt)
      simpa [one_div] using hinv_lt
    let τ_w := 1 - 1 / (n : ℝ) - s₀
    have hτw_mem : τ_w ∈ Ioc t₁ (1 - s₀) := by
      refine ⟨by dsimp [τ_w]; linarith, ?_⟩
      dsimp [τ_w]
      have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      linarith
    have hbad := hgt τ_w hτw_mem
    have hu_w : u (s₀ + τ_w) = 0 := by
      have heq : s₀ + τ_w = 1 - 1 / (n : ℝ) := by dsimp [τ_w]; ring
      rw [heq, hu_node n hn_pos]
      have hmod : n % 2 = 0 := by omega
      simp [hmod]
    linarith
  refine ⟨1 / 4, 3 / 4, 1, 1 / 2, 1, u, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hu_zero]
    exact isRelayCompatible_one_of_gt (by norm_num)
  · have hs_eval : relayEval (1 / 4) (3 / 4) 1 u (1 / 2) = 0 :=
      relayEval_eq_zero_of_le (by norm_num) (by rw [hu_at_half]; norm_num)
    have hlhs : relayEval (1 / 4) (3 / 4) (relayEval (1 / 4) (3 / 4) 1 u (1 / 2))
        (fun τ ↦ u (1 / 2 + τ)) (1 - 1 / 2) = 0 := by
      rw [hs_eval, relayEval_of_not_reset (hno_z (by norm_num)) (hno_o (by norm_num))]
    have hrhs : relayEval (1 / 4) (3 / 4) 1 u 1 = 1 := by
      have hz0 : ¬ relayResetZero (1 / 4) (3 / 4) u 1 := by
        simpa using hno_z (le_rfl (a := (0 : ℝ)))
      have ho0 : ¬ relayResetOne (1 / 4) (3 / 4) u 1 := by
        simpa using hno_o (le_rfl (a := (0 : ℝ)))
      exact relayEval_of_not_reset hz0 ho0
    rw [hlhs, hrhs]
    norm_num

end Witnesses

end PaperLib.Dynamics
