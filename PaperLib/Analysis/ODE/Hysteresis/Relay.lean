/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hysteresis Operators, Ideal Relays, and Periodic Stieltjes Signed Area

Foundational predicates of scalar hysteresis theory (admissible time transformations, Volterra
causality, rate independence, and hysteresis operators) and the counterclockwise and clockwise ideal
relay operators `PaperLib.Hysteresis.relayCCW` and `PaperLib.Hysteresis.relayCW`.

## Main declarations

* `PaperLib.Hysteresis.IsTimeTransformation`, `PaperLib.Hysteresis.IsCausal`,
  `PaperLib.Hysteresis.IsRateIndependentContinuous`, `PaperLib.Hysteresis.IsRateIndependent`,
  `PaperLib.Hysteresis.IsHysteresisOperator`
* `PaperLib.Hysteresis.relaySwitchSet`, `PaperLib.Hysteresis.relayCCW`,
  `PaperLib.Hysteresis.relayCW`, `PaperLib.Hysteresis.relayCCW_neg`
* `PaperLib.Hysteresis.relayCCW_eventuallyEq_nhdsLT`, `PaperLib.Hysteresis.relayCCW_tendsto_left`,
  `PaperLib.Hysteresis.aestronglyMeasurable_relayCCW`,
  `PaperLib.Hysteresis.intervalIntegrable_relayCCW_mul_deriv`
* `PaperLib.Hysteresis.relayCCW_eq_of_eqOn`, `PaperLib.Hysteresis.relayCCW_comp_timeTransformation`,
  `PaperLib.Hysteresis.isHysteresisOperator_relayCCW`,
  `PaperLib.Hysteresis.isHysteresisOperator_relayCW`
* `PaperLib.Hysteresis.relayCCW_periodic_of_periodic`,
  `PaperLib.Hysteresis.relayCCW_const_of_not_both`
* `PaperLib.Hysteresis.relayCCW_integral_deriv_eq_of_monotone_period`,
  `PaperLib.Hysteresis.relayCW_integral_deriv_eq_of_monotone_period`
-/

public section

namespace PaperLib.Hysteresis

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Time transformations, causality, rate independence, and hysteresis operators -/

/-- An admissible time transformation on `[0, ∞)`: continuous and nondecreasing on `[0, ∞)`,
fixing `0`, and diverging to `+∞`. -/
def IsTimeTransformation (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ φ 0 = 0 ∧ Tendsto φ atTop atTop

theorem isTimeTransformation_def (φ : ℝ → ℝ) :
    IsTimeTransformation φ =
      (ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ φ 0 = 0 ∧ Tendsto φ atTop atTop) := by rfl

theorem isTimeTransformation_iff (φ : ℝ → ℝ) :
    IsTimeTransformation φ ↔
      ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ φ 0 = 0 ∧ Tendsto φ atTop atTop := by
  exact Iff.rfl

theorem IsTimeTransformation.continuousOn {φ : ℝ → ℝ} (hφ : IsTimeTransformation φ) :
    ContinuousOn φ (Ici 0) := by exact hφ.1

theorem IsTimeTransformation.monotoneOn {φ : ℝ → ℝ} (hφ : IsTimeTransformation φ) :
    MonotoneOn φ (Ici 0) := by exact hφ.2.1

theorem IsTimeTransformation.map_zero {φ : ℝ → ℝ} (hφ : IsTimeTransformation φ) :
    φ 0 = 0 := by exact hφ.2.2.1

theorem IsTimeTransformation.tendsto_atTop {φ : ℝ → ℝ} (hφ : IsTimeTransformation φ) :
    Tendsto φ atTop atTop := by exact hφ.2.2.2

/-- Every admissible time transformation maps `[0, ∞)` into `[0, ∞)`. -/
theorem IsTimeTransformation.nonneg {φ : ℝ → ℝ} (hφ : IsTimeTransformation φ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ φ t := by
  rw [← hφ.map_zero]
  exact hφ.monotoneOn (le_refl 0) ht ht

/-- An admissible time transformation maps each compact interval `[0, t]` onto `[0, φ t]`. -/
theorem IsTimeTransformation.image_Icc {φ : ℝ → ℝ} (hφ : IsTimeTransformation φ) {t : ℝ}
    (ht : 0 ≤ t) : φ '' Icc 0 t = Icc 0 (φ t) := by
  apply Subset.antisymm
  · rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
    exact ⟨hφ.nonneg hs0, hφ.monotoneOn hs0 ht hst⟩
  · have h := intermediate_value_Icc ht (hφ.continuousOn.mono fun _ hx ↦ hx.1)
    rwa [hφ.map_zero] at h

/-- The identity map is an admissible time transformation. -/
theorem IsTimeTransformation.id : IsTimeTransformation id := by
  exact ⟨continuousOn_id, monotoneOn_id, rfl, tendsto_id⟩

/-- Admissible time transformations are closed under composition. -/
theorem IsTimeTransformation.comp {φ ψ : ℝ → ℝ} (hφ : IsTimeTransformation φ)
    (hψ : IsTimeTransformation ψ) : IsTimeTransformation (φ ∘ ψ) := by
  refine ⟨hφ.continuousOn.comp hψ.continuousOn fun t ht ↦ hψ.nonneg ht,
    fun s hs t ht hst ↦ hφ.monotoneOn (hψ.nonneg hs) (hψ.nonneg ht) (hψ.monotoneOn hs ht hst),
    by simp [Function.comp_apply, hψ.map_zero, hφ.map_zero],
    hφ.tendsto_atTop.comp hψ.tendsto_atTop⟩

/-- A function absolutely continuous on `[0, T]` for every `T ≥ 0` is continuous on `[0, ∞)`. -/
theorem continuousOn_Ici_of_forall_absolutelyContinuousOnInterval {u : ℝ → ℝ}
    (hu : ∀ T ≥ 0, AbsolutelyContinuousOnInterval u 0 T) : ContinuousOn u (Ici 0) := by
  intro t ht
  have hcont : ContinuousOn u (Icc 0 (t + 1)) := by
    have h := (hu (t + 1) (by linarith [mem_Ici.mp ht])).continuousOn
    rwa [uIcc_of_le (by linarith [mem_Ici.mp ht])] at h
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [mem_nhdsWithin]
    exact ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s ⟨hs1, hs0⟩ ↦ ⟨hs0, le_of_lt hs1⟩⟩
  exact (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Rate independence of `Φ` on continuous inputs on `[0, ∞)`. -/
def IsRateIndependentContinuous (Φ : (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ u, ContinuousOn u (Ici 0) → ∀ φ, IsTimeTransformation φ → ∀ t ≥ 0, Φ (u ∘ φ) t = Φ u (φ t)

theorem isRateIndependentContinuous_def (Φ : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsRateIndependentContinuous Φ =
      (∀ u, ContinuousOn u (Ici 0) → ∀ φ, IsTimeTransformation φ → ∀ t ≥ 0,
        Φ (u ∘ φ) t = Φ u (φ t)) := by rfl

theorem isRateIndependentContinuous_iff (Φ : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsRateIndependentContinuous Φ ↔
      ∀ u, ContinuousOn u (Ici 0) → ∀ φ, IsTimeTransformation φ → ∀ t ≥ 0,
        Φ (u ∘ φ) t = Φ u (φ t) := by exact Iff.rfl

/-- Rate independence of `Φ` on locally absolutely continuous inputs on `[0, ∞)`. -/
def IsRateIndependent (Φ : (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ u, (∀ T ≥ 0, AbsolutelyContinuousOnInterval u 0 T) →
    ∀ φ, IsTimeTransformation φ → ∀ t ≥ 0, Φ (u ∘ φ) t = Φ u (φ t)

theorem isRateIndependent_def (Φ : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsRateIndependent Φ =
      (∀ u, (∀ T ≥ 0, AbsolutelyContinuousOnInterval u 0 T) →
        ∀ φ, IsTimeTransformation φ → ∀ t ≥ 0, Φ (u ∘ φ) t = Φ u (φ t)) := by rfl

theorem isRateIndependent_iff (Φ : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsRateIndependent Φ ↔
      ∀ u, (∀ T ≥ 0, AbsolutelyContinuousOnInterval u 0 T) →
        ∀ φ, IsTimeTransformation φ → ∀ t ≥ 0, Φ (u ∘ φ) t = Φ u (φ t) := by exact Iff.rfl

/-- Rate independence on continuous inputs implies rate independence on locally AC inputs. -/
theorem IsRateIndependentContinuous.isRateIndependent {Φ : (ℝ → ℝ) → (ℝ → ℝ)}
    (hΦ : IsRateIndependentContinuous Φ) : IsRateIndependent Φ := by
  exact fun u hu φ hφ t ht ↦
    hΦ u (continuousOn_Ici_of_forall_absolutelyContinuousOnInterval hu) φ hφ t ht

/-- Pointwise negation preserves rate independence. -/
theorem IsRateIndependent.neg {Φ : (ℝ → ℝ) → (ℝ → ℝ)} (hΦ : IsRateIndependent Φ) :
    IsRateIndependent (fun u t ↦ -Φ u t) := by
  exact fun u hu φ hφ t ht ↦ congrArg Neg.neg (hΦ u hu φ hφ t ht)

/-- Volterra causality of `Φ` on locally absolutely continuous inputs on `[0, ∞)`. -/
def IsCausal (Φ : (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ τ > 0, ∀ u₁ u₂,
    (∀ T ≥ 0, AbsolutelyContinuousOnInterval u₁ 0 T) →
    (∀ T ≥ 0, AbsolutelyContinuousOnInterval u₂ 0 T) →
    (∀ t ∈ Icc 0 τ, u₁ t = u₂ t) →
    ∀ t ∈ Icc 0 τ, Φ u₁ t = Φ u₂ t

theorem isCausal_def (Φ : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsCausal Φ =
      (∀ τ > 0, ∀ u₁ u₂,
        (∀ T ≥ 0, AbsolutelyContinuousOnInterval u₁ 0 T) →
        (∀ T ≥ 0, AbsolutelyContinuousOnInterval u₂ 0 T) →
        (∀ t ∈ Icc 0 τ, u₁ t = u₂ t) →
        ∀ t ∈ Icc 0 τ, Φ u₁ t = Φ u₂ t) := by rfl

theorem isCausal_iff (Φ : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsCausal Φ ↔
      ∀ τ > 0, ∀ u₁ u₂,
        (∀ T ≥ 0, AbsolutelyContinuousOnInterval u₁ 0 T) →
        (∀ T ≥ 0, AbsolutelyContinuousOnInterval u₂ 0 T) →
        (∀ t ∈ Icc 0 τ, u₁ t = u₂ t) →
        ∀ t ∈ Icc 0 τ, Φ u₁ t = Φ u₂ t := by exact Iff.rfl

/-- Pointwise negation preserves Volterra causality. -/
theorem IsCausal.neg {Φ : (ℝ → ℝ) → (ℝ → ℝ)} (hΦ : IsCausal Φ) :
    IsCausal (fun u t ↦ -Φ u t) := by
  exact fun τ hτ u₁ u₂ hu₁ hu₂ heq t ht ↦ congrArg Neg.neg (hΦ τ hτ u₁ u₂ hu₁ hu₂ heq t ht)

/-- A scalar hysteresis operator: both Volterra causal and rate independent. -/
def IsHysteresisOperator (Φ : (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  IsCausal Φ ∧ IsRateIndependent Φ

theorem isHysteresisOperator_def (Φ : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsHysteresisOperator Φ = (IsCausal Φ ∧ IsRateIndependent Φ) := by rfl

@[simp]
theorem isHysteresisOperator_iff (Φ : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsHysteresisOperator Φ ↔ IsCausal Φ ∧ IsRateIndependent Φ := by exact Iff.rfl

theorem IsHysteresisOperator.isCausal {Φ : (ℝ → ℝ) → (ℝ → ℝ)}
    (hΦ : IsHysteresisOperator Φ) : IsCausal Φ := by exact hΦ.1

theorem IsHysteresisOperator.isRateIndependent {Φ : (ℝ → ℝ) → (ℝ → ℝ)}
    (hΦ : IsHysteresisOperator Φ) : IsRateIndependent Φ := by exact hΦ.2

/-- Pointwise negation preserves the hysteresis-operator property. -/
theorem IsHysteresisOperator.neg {Φ : (ℝ → ℝ) → (ℝ → ℝ)} (hΦ : IsHysteresisOperator Φ) :
    IsHysteresisOperator (fun u t ↦ -Φ u t) := by exact ⟨hΦ.1.neg, hΦ.2.neg⟩

/-! ### 2. Relay switching sets, ideal relay operators, and negation symmetry -/

/-- The set of times in `[0, t]` at which `u` exits the closed threshold band `[β, α]`. -/
def relaySwitchSet (α β : ℝ) (u : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {s ∈ Icc 0 t | α < u s ∨ u s < β}

theorem relaySwitchSet_def (α β : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    relaySwitchSet α β u t = {s ∈ Icc 0 t | α < u s ∨ u s < β} := by rfl

@[simp]
theorem mem_relaySwitchSet {α β : ℝ} {u : ℝ → ℝ} {t s : ℝ} :
    s ∈ relaySwitchSet α β u t ↔ s ∈ Icc 0 t ∧ (α < u s ∨ u s < β) := by exact Iff.rfl

private lemma relaySwitchSet_bddAbove (α β : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    BddAbove (relaySwitchSet α β u t) :=
  ⟨t, fun _ hs ↦ hs.1.2⟩

private lemma sSup_relaySwitchSet_mem_Icc {α β : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hne : (relaySwitchSet α β u t).Nonempty) :
    sSup (relaySwitchSet α β u t) ∈ Icc 0 t := by
  rcases hne with ⟨s₀, hs₀⟩
  exact ⟨le_trans hs₀.1.1 (le_csSup (relaySwitchSet_bddAbove α β u t) hs₀),
    csSup_le ⟨s₀, hs₀⟩ fun _ hs ↦ hs.1.2⟩

private lemma mem_closed_of_mem_closure_of_continuousOn {u : ℝ → ℝ} {A C : Set ℝ} {x : ℝ}
    (hu : ContinuousOn u (Ici 0)) (hx0 : 0 ≤ x) (hx : x ∈ closure A) (hA : A ⊆ Ici 0)
    (hC : IsClosed C) (hmap : ∀ r ∈ A, u r ∈ C) : u x ∈ C := by
  have hcont : ContinuousWithinAt u A x := (hu x hx0).mono hA
  refine (hC.closure_subset_iff.mpr ?_) (hcont.mem_closure_image hx)
  rintro _ ⟨r, hr, rfl⟩
  exact hmap r hr

/-- The counterclockwise ideal relay operator with upper threshold `α`, lower threshold `β`,
and initial state `r₀`. -/
noncomputable def relayCCW (α β : ℝ) (u : ℝ → ℝ) (r₀ : ℝ) (t : ℝ) : ℝ := by
  classical
  exact if α < u t then 1
    else if u t < β then -1
    else if (relaySwitchSet α β u t).Nonempty then
      if α ≤ u (sSup (relaySwitchSet α β u t)) then 1 else -1
    else r₀

/-- The clockwise ideal relay operator, defined as the negation of `relayCCW`. -/
noncomputable def relayCW (α β : ℝ) (u : ℝ → ℝ) (r₀ : ℝ) (t : ℝ) : ℝ :=
  -relayCCW α β u r₀ t

@[simp]
theorem relayCW_apply (α β : ℝ) (u : ℝ → ℝ) (r₀ : ℝ) (t : ℝ) :
    relayCW α β u r₀ t = -relayCCW α β u r₀ t := by rfl

/-- `relayCCW` is the negation of `relayCW`. -/
theorem relayCCW_eq_neg_relayCW (α β : ℝ) (u : ℝ → ℝ) (r₀ : ℝ) (t : ℝ) :
    relayCCW α β u r₀ t = -relayCW α β u r₀ t := by simp

/-- Above the upper threshold `α`, `relayCCW` equals `1`. -/
theorem relayCCW_of_gt {α β : ℝ} {u : ℝ → ℝ} {r₀ t : ℝ} (h : α < u t) :
    relayCCW α β u r₀ t = 1 := by
  classical
  simp [relayCCW, h]

/-- Below the lower threshold `β` (when `u t ≤ α`), `relayCCW` equals `-1`. -/
theorem relayCCW_of_not_gt_of_lt {α β : ℝ} {u : ℝ → ℝ} {r₀ t : ℝ} (h1 : ¬ α < u t)
    (h2 : u t < β) : relayCCW α β u r₀ t = -1 := by
  classical
  simp [relayCCW, h1, h2]

/-- Below the lower threshold `β` (with `β ≤ α`), `relayCCW` equals `-1`. -/
theorem relayCCW_of_lt {α β : ℝ} (hβα : β ≤ α) {u : ℝ → ℝ} {r₀ t : ℝ} (h : u t < β) :
    relayCCW α β u r₀ t = -1 :=
  relayCCW_of_not_gt_of_lt (not_lt.mpr (le_trans (le_of_lt h) hβα)) h

/-- Inside `[β, α]` with nonempty switching set, `relayCCW` is decided by `α ≤ u (sSup S)`. -/
theorem relayCCW_of_mem_Icc_nonempty {α β : ℝ} {u : ℝ → ℝ} {r₀ t : ℝ} (h1 : ¬ α < u t)
    (h2 : ¬ u t < β) (hne : (relaySwitchSet α β u t).Nonempty) :
    relayCCW α β u r₀ t = if α ≤ u (sSup (relaySwitchSet α β u t)) then 1 else -1 := by
  classical
  simp [relayCCW, h1, h2, hne]

/-- Inside `[β, α]` with empty switching set, `relayCCW` equals `r₀`. -/
theorem relayCCW_of_mem_Icc_empty {α β : ℝ} {u : ℝ → ℝ} {r₀ t : ℝ} (h1 : ¬ α < u t)
    (h2 : ¬ u t < β) (hempty : ¬ (relaySwitchSet α β u t).Nonempty) :
    relayCCW α β u r₀ t = r₀ := by
  classical
  simp [relayCCW, h1, h2, hempty]

/-- At `t = 0`, if `u 0 ∈ [β, α]`, then `relayCCW` takes its initial value `r₀`. -/
theorem relayCCW_zero_of_mem_Icc {α β : ℝ} {u : ℝ → ℝ} {r₀ : ℝ} (h : u 0 ∈ Icc β α) :
    relayCCW α β u r₀ 0 = r₀ := by
  have h1 : ¬ α < u 0 := not_lt.mpr h.2
  have h2 : ¬ u 0 < β := not_lt.mpr h.1
  refine relayCCW_of_mem_Icc_empty h1 h2 ?_
  rintro ⟨s, ⟨hs0, hs1⟩, hsw⟩
  have hs : s = 0 := le_antisymm hs1 hs0
  subst hs
  exact hsw.elim h1 h2

/-- When `r₀ ∈ {1, -1}`, `relayCCW` takes values in `{1, -1}`. -/
theorem relayCCW_mem_pair {α β : ℝ} {u : ℝ → ℝ} {r₀ : ℝ} (hr₀ : r₀ = 1 ∨ r₀ = -1) (t : ℝ) :
    relayCCW α β u r₀ t = 1 ∨ relayCCW α β u r₀ t = -1 := by
  classical
  unfold relayCCW
  split_ifs <;> simp [hr₀]

/-- The output of `relayCCW` is bounded in magnitude by `max 1 |r₀|`. -/
theorem abs_relayCCW_le (α β : ℝ) (u : ℝ → ℝ) (r₀ t : ℝ) :
    |relayCCW α β u r₀ t| ≤ max 1 |r₀| := by
  classical
  unfold relayCCW
  split_ifs <;> simp

/-- When `|r₀| ≤ 1`, `relayCCW` has absolute value at most `1`. -/
theorem abs_relayCCW_le_one {α β : ℝ} {u : ℝ → ℝ} {r₀ : ℝ} (hr₀ : |r₀| ≤ 1) (t : ℝ) :
    |relayCCW α β u r₀ t| ≤ 1 :=
  (abs_relayCCW_le α β u r₀ t).trans_eq (max_eq_left hr₀)

/-- Above the upper threshold `α`, `relayCW` equals `-1`. -/
theorem relayCW_of_gt {α β : ℝ} {u : ℝ → ℝ} {r₀ t : ℝ} (h : α < u t) :
    relayCW α β u r₀ t = -1 := by simp [relayCCW_of_gt h]

/-- Below the lower threshold `β` (with `β ≤ α`), `relayCW` equals `1`. -/
theorem relayCW_of_lt {α β : ℝ} (hβα : β ≤ α) {u : ℝ → ℝ} {r₀ t : ℝ} (h : u t < β) :
    relayCW α β u r₀ t = 1 := by simp [relayCCW_of_lt hβα h]

/-- At `t = 0`, if `u 0 ∈ [β, α]`, then `relayCW` equals `-r₀`. -/
theorem relayCW_zero_of_mem_Icc {α β : ℝ} {u : ℝ → ℝ} {r₀ : ℝ} (h : u 0 ∈ Icc β α) :
    relayCW α β u r₀ 0 = -r₀ := by simp [relayCCW_zero_of_mem_Icc h]

/-- When `r₀ ∈ {1, -1}`, `relayCW` takes values in `{1, -1}`. -/
theorem relayCW_mem_pair {α β : ℝ} {u : ℝ → ℝ} {r₀ : ℝ} (hr₀ : r₀ = 1 ∨ r₀ = -1) (t : ℝ) :
    relayCW α β u r₀ t = 1 ∨ relayCW α β u r₀ t = -1 := by
  rcases relayCCW_mem_pair (α := α) (β := β) (u := u) hr₀ t with h | h <;> simp [h]

/-- When `|r₀| ≤ 1`, `relayCW` has absolute value at most `1`. -/
theorem abs_relayCW_le_one {α β : ℝ} {u : ℝ → ℝ} {r₀ : ℝ} (hr₀ : |r₀| ≤ 1) (t : ℝ) :
    |relayCW α β u r₀ t| ≤ 1 := by
  simpa using abs_relayCCW_le_one (α := α) (β := β) (u := u) hr₀ t

/-- Sign-reflection symmetry of `relayCCW` for continuous inputs on `[0, ∞)` when `β < α`. -/
theorem relayCCW_neg {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (r₀ t : ℝ) : relayCCW (-β) (-α) (-u) (-r₀) t = -relayCCW α β u r₀ t := by
  have hS : relaySwitchSet (-β) (-α) (-u) t = relaySwitchSet α β u t := by
    ext s
    simp only [mem_relaySwitchSet, Pi.neg_apply, neg_lt_neg_iff]
    exact and_congr_right fun _ ↦ or_comm
  by_cases hgt : α < u t
  · have hlt' : (-u) t < -α := neg_lt_neg hgt
    rw [relayCCW_of_gt hgt, relayCCW_of_lt (neg_le_neg (le_of_lt hβα)) hlt']
  · by_cases hlt : u t < β
    · have hgt' : -β < (-u) t := neg_lt_neg hlt
      rw [relayCCW_of_lt (le_of_lt hβα) hlt, relayCCW_of_gt hgt', neg_neg]
    · have h1' : ¬ -β < (-u) t := by simpa [Pi.neg_apply] using hlt
      have h2' : ¬ (-u) t < -α := by simpa [Pi.neg_apply] using hgt
      by_cases hne : (relaySwitchSet α β u t).Nonempty
      · rw [relayCCW_of_mem_Icc_nonempty h1' h2' (hS ▸ hne),
          relayCCW_of_mem_Icc_nonempty hgt hlt hne, hS]
        have hmem : u (sSup (relaySwitchSet α β u t)) ∈ Ici α ∪ Iic β :=
          mem_closed_of_mem_closure_of_continuousOn hu (sSup_relaySwitchSet_mem_Icc hne).1
            (csSup_mem_closure hne (relaySwitchSet_bddAbove α β u t)) (fun _ hr ↦ hr.1.1)
            (isClosed_Ici.union isClosed_Iic) fun _ hr ↦
              hr.2.elim (fun h ↦ Or.inl (le_of_lt h)) (fun h ↦ Or.inr (le_of_lt h))
        rcases hmem with hge | hle
        · have hge' : α ≤ u (sSup (relaySwitchSet α β u t)) := mem_Ici.mp hge
          have hnot : ¬ u (sSup (relaySwitchSet α β u t)) ≤ β :=
            not_le.mpr (lt_of_lt_of_le hβα hge')
          simp [Pi.neg_apply, hge', hnot]
        · have hle' : u (sSup (relaySwitchSet α β u t)) ≤ β := mem_Iic.mp hle
          have hnot : ¬ α ≤ u (sSup (relaySwitchSet α β u t)) :=
            not_le.mpr (lt_of_le_of_lt hle' hβα)
          simp [Pi.neg_apply, hle', hnot]
      · rw [relayCCW_of_mem_Icc_empty h1' h2' (hS ▸ hne), relayCCW_of_mem_Icc_empty hgt hlt hne]

/-! ### 3. Left-continuity, measurability, and interval integrability -/

private lemma relayCCW_eq_of_no_switch {α β : ℝ} {u : ℝ → ℝ} {r₀ a t : ℝ} (hat : a ≤ t)
    (hno : ∀ r ∈ Icc a t, ¬ α < u r ∧ ¬ u r < β) {s : ℝ} (hs : s ∈ Icc a t) :
    relayCCW α β u r₀ s = relayCCW α β u r₀ t := by
  have hst : relaySwitchSet α β u s = relaySwitchSet α β u t := by
    ext r
    simp only [mem_relaySwitchSet, mem_Icc]
    refine ⟨fun ⟨⟨hr0, hrs⟩, hsw⟩ ↦ ⟨⟨hr0, le_trans hrs hs.2⟩, hsw⟩, fun ⟨⟨hr0, hrt⟩, hsw⟩ ↦
      ⟨⟨hr0, ?_⟩, hsw⟩⟩
    by_contra hlt
    exact hsw.elim (hno r ⟨le_trans hs.1 (le_of_not_ge hlt), hrt⟩).1
      (hno r ⟨le_trans hs.1 (le_of_not_ge hlt), hrt⟩).2
  have hs' := hno s hs
  have ht' := hno t ⟨hat, le_rfl⟩
  by_cases hne : (relaySwitchSet α β u t).Nonempty
  · rw [relayCCW_of_mem_Icc_nonempty hs'.1 hs'.2 (hst ▸ hne),
      relayCCW_of_mem_Icc_nonempty ht'.1 ht'.2 hne, hst]
  · rw [relayCCW_of_mem_Icc_empty hs'.1 hs'.2 (hst ▸ hne),
      relayCCW_of_mem_Icc_empty ht'.1 ht'.2 hne]

private lemma exists_Icc_subset_Ici_of_continuousOn_lt {u : ℝ → ℝ} {t c : ℝ}
    (hu : ContinuousOn u (Ici 0)) (ht : 0 < t) (h : c < u t) :
    ∃ a, 0 ≤ a ∧ a < t ∧ ∀ s ∈ Icc a t, c < u s := by
  have hmem : {s | c < u s} ∈ 𝓝[Ici 0] t :=
    (hu t (le_of_lt ht)).preimage_mem_nhdsWithin (Ioi_mem_nhds h)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
  obtain ⟨U, hU, hsub⟩ := hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨max 0 (t - ε / 2), le_max_left _ _, max_lt ht (by linarith), fun s hs ↦ hsub ⟨?_, ?_⟩⟩
  · refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : t - ε / 2 ≤ s := le_trans (le_max_right _ _) hs.1
    constructor <;> linarith [hs.2]
  · exact le_trans (le_max_left _ _) hs.1

private lemma exists_Icc_subset_Ici_of_continuousOn_gt {u : ℝ → ℝ} {t c : ℝ}
    (hu : ContinuousOn u (Ici 0)) (ht : 0 < t) (h : u t < c) :
    ∃ a, 0 ≤ a ∧ a < t ∧ ∀ s ∈ Icc a t, u s < c := by
  obtain ⟨a, ha0, hat, hIcc⟩ := exists_Icc_subset_Ici_of_continuousOn_lt hu.neg ht (neg_lt_neg h)
  exact ⟨a, ha0, hat, fun s hs ↦ neg_lt_neg_iff.mp (hIcc s hs)⟩

private lemma relayCCW_eventuallyEq_nhdsLT_of_eq_beta {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (r₀ : ℝ) {t : ℝ} (ht : 0 < t) (hut : u t = β) :
    ∀ᶠ s in 𝓝[<] t, relayCCW α β u r₀ s = relayCCW α β u r₀ t := by
  obtain ⟨a, ha0, hat, hhi⟩ := exists_Icc_subset_Ici_of_continuousOn_gt hu ht (hut ▸ hβα)
  by_cases hex : ∃ s₀ ∈ Ico a t, u s₀ < β
  · obtain ⟨s₀, ⟨hs₀a, hs₀t⟩, hs₀lt⟩ := hex
    have hval : ∀ s ∈ Icc s₀ t, relayCCW α β u r₀ s = -1 := by
      intro s hs
      have hnotα : ¬ α < u s := not_lt.mpr (le_of_lt (hhi s ⟨le_trans hs₀a hs.1, hs.2⟩))
      by_cases hsβ : u s < β
      · exact relayCCW_of_lt (le_of_lt hβα) hsβ
      · have hmem : s₀ ∈ relaySwitchSet α β u s := ⟨⟨le_trans ha0 hs₀a, hs.1⟩, Or.inr hs₀lt⟩
        have hne : (relaySwitchSet α β u s).Nonempty := ⟨s₀, hmem⟩
        have hsSup : u (sSup (relaySwitchSet α β u s)) < α :=
          hhi _ ⟨le_trans hs₀a (le_csSup (relaySwitchSet_bddAbove α β u s) hmem),
            le_trans (csSup_le hne fun _ hr ↦ hr.1.2) hs.2⟩
        rw [relayCCW_of_mem_Icc_nonempty hnotα hsβ hne]
        simp [not_le.mpr hsSup]
    filter_upwards [Ioo_mem_nhdsLT hs₀t] with s hs
    rw [hval s ⟨le_of_lt hs.1, le_of_lt hs.2⟩, hval t ⟨le_of_lt hs₀t, le_rfl⟩]
  · push Not at hex
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    refine relayCCW_eq_of_no_switch (le_of_lt hat) ?_ ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    intro r hr
    refine ⟨not_lt.mpr (le_of_lt (hhi r hr)), not_lt.mpr ?_⟩
    rcases eq_or_lt_of_le hr.2 with rfl | hrt
    · exact le_of_eq hut.symm
    · exact hex r ⟨hr.1, hrt⟩

/-- For a continuous input on `[0, ∞)` and `β < α`, `relayCCW` is eventually constant on the
left neighborhood `𝓝[<] t` of every `t > 0`. -/
theorem relayCCW_eventuallyEq_nhdsLT {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (r₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ s in 𝓝[<] t, relayCCW α β u r₀ s = relayCCW α β u r₀ t := by
  by_cases hgt : α < u t
  · obtain ⟨a, _, hat, hIcc⟩ := exists_Icc_subset_Ici_of_continuousOn_lt hu ht hgt
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    rw [relayCCW_of_gt (hIcc s ⟨le_of_lt hs.1, le_of_lt hs.2⟩), relayCCW_of_gt hgt]
  · by_cases hlt : u t < β
    · obtain ⟨a, _, hat, hIcc⟩ := exists_Icc_subset_Ici_of_continuousOn_gt hu ht hlt
      filter_upwards [Ioo_mem_nhdsLT hat] with s hs
      rw [relayCCW_of_lt (le_of_lt hβα) (hIcc s ⟨le_of_lt hs.1, le_of_lt hs.2⟩),
        relayCCW_of_lt (le_of_lt hβα) hlt]
    · push Not at hgt hlt
      by_cases hltα : u t < α
      · by_cases hgtβ : β < u t
        · obtain ⟨a₁, _, ha₁t, hIcc₁⟩ := exists_Icc_subset_Ici_of_continuousOn_gt hu ht hltα
          obtain ⟨a₂, _, ha₂t, hIcc₂⟩ := exists_Icc_subset_Ici_of_continuousOn_lt hu ht hgtβ
          have hat : max a₁ a₂ < t := max_lt ha₁t ha₂t
          filter_upwards [Ioo_mem_nhdsLT hat] with s hs
          refine relayCCW_eq_of_no_switch (le_of_lt hat) ?_ ⟨le_of_lt hs.1, le_of_lt hs.2⟩
          intro r hr
          exact ⟨not_lt.mpr (le_of_lt (hIcc₁ r ⟨le_trans (le_max_left _ _) hr.1, hr.2⟩)),
            not_lt.mpr (le_of_lt (hIcc₂ r ⟨le_trans (le_max_right _ _) hr.1, hr.2⟩))⟩
        · exact relayCCW_eventuallyEq_nhdsLT_of_eq_beta hβα hu r₀ ht
            (le_antisymm (le_of_not_gt hgtβ) hlt)
      · have hut : (-u) t = -α := by simp [Pi.neg_apply, le_antisymm hgt (le_of_not_gt hltα)]
        filter_upwards [relayCCW_eventuallyEq_nhdsLT_of_eq_beta (neg_lt_neg hβα) hu.neg (-r₀)
          ht hut] with s hs
        rw [relayCCW_neg hβα hu, relayCCW_neg hβα hu] at hs
        exact neg_inj.mp hs

/-- For a continuous input on `[0, ∞)` and `β < α`, `relayCCW` is left-continuous at `t > 0`. -/
theorem relayCCW_tendsto_left {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (r₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (relayCCW α β u r₀) (𝓝[<] t) (𝓝 (relayCCW α β u r₀ t)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [relayCCW_eventuallyEq_nhdsLT hβα hu r₀ ht] with s hs
  exact hs.symm

/-- For a continuous input on `[0, ∞)` and `β < α`, `relayCW` is left-continuous at `t > 0`. -/
theorem relayCW_tendsto_left {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (r₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (relayCW α β u r₀) (𝓝[<] t) (𝓝 (relayCW α β u r₀ t)) :=
  (relayCCW_tendsto_left hβα hu r₀ ht).neg

private lemma measurableSet_of_forall_exists_Ioo_subset {S : Set ℝ}
    (hS : ∀ t ∈ S, ∃ a < t, Ioo a t ⊆ S) : MeasurableSet S := by
  set D : Set ℝ := S \ interior S
  have hD_count : D.Countable := by
    have hchoose : ∀ x : D, ∃ q : ℚ, (q : ℝ) < x.1 ∧
        ∃ a < (q : ℝ), Ioo a x.1 ⊆ interior S := by
      intro x
      obtain ⟨a, hax, hsub⟩ := hS x.1 x.2.1
      obtain ⟨q, haq, hqx⟩ := exists_rat_btwn hax
      exact ⟨q, hqx, a, haq, interior_maximal hsub isOpen_Ioo⟩
    choose q hqx a haq hsub using hchoose
    have hinj : Function.Injective q := by
      intro x y hxy
      by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
      · have hle : x.1 ≤ a y := le_of_not_gt fun hax ↦ x.2.2 (hsub y ⟨hax, hlt⟩)
        have hqlt : (q x : ℝ) < (q y : ℝ) := by linarith [hqx x, haq y, hle]
        exact lt_irrefl _ (hxy ▸ hqlt)
      · have hle : y.1 ≤ a x := le_of_not_gt fun hay ↦ y.2.2 (hsub x ⟨hay, hgt⟩)
        have hqlt : (q y : ℝ) < (q x : ℝ) := by linarith [hqx y, haq x, hle]
        exact lt_irrefl _ (hxy ▸ hqlt)
    exact Set.countable_coe_iff.mp hinj.countable
  have hEq : S = interior S ∪ D := (union_sdiff_cancel interior_subset).symm
  rw [hEq]
  exact isOpen_interior.measurableSet.union hD_count.measurableSet

private lemma measurableSet_relayCCW_eq_on_Ioi {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (r₀ c : ℝ) :
    MeasurableSet {t ∈ Ioi 0 | relayCCW α β u r₀ t = c} := by
  refine measurableSet_of_forall_exists_Ioo_subset fun t ⟨ht, htc⟩ ↦ ?_
  have hev := relayCCW_eventuallyEq_nhdsLT hβα hu r₀ ht
  rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hev
  obtain ⟨U, hU, hsub⟩ := hev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨max 0 (t - ε), max_lt ht (by linarith), fun s hs ↦ ?_⟩
  refine ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, (hsub ⟨hball ?_, hs.2⟩).trans htc⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have h1 : t - ε < s := lt_of_le_of_lt (le_max_right _ _) hs.1
  constructor <;> linarith [hs.2]

private lemma measurableSet_ite_empty {P : Prop} [Decidable P] {S : Set ℝ}
    (hS : MeasurableSet S) : MeasurableSet (if P then S else ∅) := by
  split_ifs
  · exact hS
  · exact MeasurableSet.empty

/-- For a continuous input on `[0, ∞)` and `β < α`, `relayCCW` is a.e. strongly measurable on
`[0, ∞)`. -/
theorem aestronglyMeasurable_relayCCW {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (r₀ : ℝ) :
    AEStronglyMeasurable (relayCCW α β u r₀) (volume.restrict (Ici 0)) := by
  classical
  have hind : Measurable (Set.indicator (Ici 0) (relayCCW α β u r₀)) := by
    intro A _
    set vals : Finset ℝ := {1, -1, r₀}
    have hEq : Set.indicator (Ici 0) (relayCCW α β u r₀) ⁻¹' A =
        ((if (0 : ℝ) ∈ A then (Ici 0)ᶜ else ∅) ∪
         (if relayCCW α β u r₀ 0 ∈ A then {0} else ∅)) ∪
        ⋃ c ∈ vals, if c ∈ A then {t ∈ Ioi 0 | relayCCW α β u r₀ t = c} else ∅ := by
      ext t
      by_cases ht0 : t < 0
      · have hnot : t ∉ Ici 0 := not_le.mpr ht0
        simp only [mem_preimage, Set.indicator_of_notMem hnot, mem_union, mem_iUnion]
        refine ⟨fun h ↦ Or.inl (Or.inl (by simp [h, ht0])), ?_⟩
        rintro ((h | h) | ⟨c, _, hc⟩)
        · split_ifs at h with h0 <;> [exact h0; exact h.elim]
        · split_ifs at h <;> [exact (ne_of_lt ht0 h).elim; exact h.elim]
        · split_ifs at hc <;> [exact (not_lt.mpr (le_of_lt ht0) hc.1).elim; exact hc.elim]
      · push Not at ht0
        rcases eq_or_lt_of_le ht0 with rfl | htpos
        · have hmem0 : (0 : ℝ) ∈ Ici 0 := le_refl 0
          simp only [mem_preimage, Set.indicator_of_mem hmem0, mem_union, mem_iUnion]
          refine ⟨fun h ↦ Or.inl (Or.inr (by simp [h])), ?_⟩
          rintro ((h | h) | ⟨c, _, hc⟩)
          · split_ifs at h <;> [exact (h hmem0).elim; exact h.elim]
          · split_ifs at h with h0 <;> [exact h0; exact h.elim]
          · split_ifs at hc <;> [exact (lt_irrefl (0 : ℝ) hc.1).elim; exact hc.elim]
        · have hmem : t ∈ Ici 0 := le_of_lt htpos
          have hval : relayCCW α β u r₀ t ∈ vals := by
            unfold relayCCW; split_ifs <;> simp [vals]
          simp only [mem_preimage, Set.indicator_of_mem hmem, mem_union, mem_iUnion]
          refine ⟨fun h ↦ Or.inr ⟨relayCCW α β u r₀ t, hval, by simp [h, htpos]⟩, ?_⟩
          rintro ((h | h) | ⟨c, _, hc⟩)
          · split_ifs at h <;> [exact (h hmem).elim; exact h.elim]
          · split_ifs at h <;> [exact (ne_of_gt htpos h).elim; exact h.elim]
          · split_ifs at hc with hcA <;> [exact hc.2.symm ▸ hcA; exact hc.elim]
    rw [hEq]
    refine ((measurableSet_ite_empty measurableSet_Ici.compl).union
      (measurableSet_ite_empty (measurableSet_singleton 0))).union ?_
    exact Finset.measurableSet_biUnion vals fun c _ ↦
      measurableSet_ite_empty (measurableSet_relayCCW_eq_on_Ioi hβα hu r₀ c)
  refine hind.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact Set.indicator_of_mem ht _

/-- For a continuous input on `[0, ∞)` and `β < α`, `relayCW` is a.e. strongly measurable on
`[0, ∞)`. -/
theorem aestronglyMeasurable_relayCW {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (r₀ : ℝ) :
    AEStronglyMeasurable (relayCW α β u r₀) (volume.restrict (Ici 0)) :=
  (aestronglyMeasurable_relayCCW hβα hu r₀).neg

/-- For a continuous input on `[0, ∞)` that is AC on `[a, b] ⊆ [0, ∞)`, `relayCCW * deriv u`
is interval integrable on `[a, b]`. -/
theorem intervalIntegrable_relayCCW_mul_deriv {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (r₀ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu_ac : AbsolutelyContinuousOnInterval u a b) :
    IntervalIntegrable (fun t ↦ relayCCW α β u r₀ t * deriv u t) volume a b := by
  have hd : IntervalIntegrable (deriv u) volume a b := hu_ac.intervalIntegrable_deriv
  have hsub : Ioc a b ⊆ Ici 0 := fun _ ht ↦ le_trans ha (le_of_lt ht.1)
  have hmeas : AEStronglyMeasurable (relayCCW α β u r₀) (volume.restrict (Ioc a b)) :=
    (aestronglyMeasurable_relayCCW hβα hu r₀).mono_measure (Measure.restrict_mono hsub le_rfl)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hd ⊢
  refine Integrable.mono' (hd.norm.const_mul (max 1 |r₀|)) (hmeas.mul hd.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_relayCCW_le α β u r₀ t) (abs_nonneg _)

/-- For a continuous input on `[0, ∞)` that is AC on `[a, b] ⊆ [0, ∞)`, `relayCW * deriv u`
is interval integrable on `[a, b]`. -/
theorem intervalIntegrable_relayCW_mul_deriv {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (r₀ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu_ac : AbsolutelyContinuousOnInterval u a b) :
    IntervalIntegrable (fun t ↦ relayCW α β u r₀ t * deriv u t) volume a b := by
  have h := (intervalIntegrable_relayCCW_mul_deriv hβα hu r₀ ha hab hu_ac).neg
  have hEq : (fun t ↦ relayCW α β u r₀ t * deriv u t) =
      -(fun t ↦ relayCCW α β u r₀ t * deriv u t) := by
    ext t; simp [relayCW_apply, neg_mul]
  rwa [hEq]

/-! ### 4. Causality, rate independence, and the hysteresis-operator property -/

/-- Volterra causality of `relayCCW`: inputs agreeing on `[0, τ]` yield equal outputs. -/
theorem relayCCW_eq_of_eqOn {α β : ℝ} {u₁ u₂ : ℝ → ℝ} {r₀ τ t : ℝ}
    (heq : ∀ s ∈ Icc 0 τ, u₁ s = u₂ s) (ht : t ∈ Icc 0 τ) :
    relayCCW α β u₁ r₀ t = relayCCW α β u₂ r₀ t := by
  have hS : relaySwitchSet α β u₁ t = relaySwitchSet α β u₂ t := by
    ext s
    simp only [mem_relaySwitchSet]
    exact and_congr_right fun hs ↦ by rw [heq s ⟨hs.1, le_trans hs.2 ht.2⟩]
  have hut : u₁ t = u₂ t := heq t ht
  by_cases hgt : α < u₂ t
  · rw [relayCCW_of_gt (hut.symm ▸ hgt), relayCCW_of_gt hgt]
  · by_cases hlt : u₂ t < β
    · rw [relayCCW_of_not_gt_of_lt (hut.symm ▸ hgt) (hut.symm ▸ hlt),
        relayCCW_of_not_gt_of_lt hgt hlt]
    · by_cases hne : (relaySwitchSet α β u₂ t).Nonempty
      · rw [relayCCW_of_mem_Icc_nonempty (hut.symm ▸ hgt) (hut.symm ▸ hlt) (hS.symm ▸ hne),
          relayCCW_of_mem_Icc_nonempty hgt hlt hne, hS]
        have hsSup := sSup_relaySwitchSet_mem_Icc hne
        rw [heq _ ⟨hsSup.1, le_trans hsSup.2 ht.2⟩]
      · rw [relayCCW_of_mem_Icc_empty (hut.symm ▸ hgt) (hut.symm ▸ hlt) (hS.symm ▸ hne),
          relayCCW_of_mem_Icc_empty hgt hlt hne]

/-- Volterra causality of `relayCW`: inputs agreeing on `[0, τ]` yield equal outputs. -/
theorem relayCW_eq_of_eqOn {α β : ℝ} {u₁ u₂ : ℝ → ℝ} {r₀ τ t : ℝ}
    (heq : ∀ s ∈ Icc 0 τ, u₁ s = u₂ s) (ht : t ∈ Icc 0 τ) :
    relayCW α β u₁ r₀ t = relayCW α β u₂ r₀ t :=
  congrArg Neg.neg (relayCCW_eq_of_eqOn heq ht)

/-- Rate independence of `relayCCW`: `relayCCW` commutes with every time transformation `φ`. -/
theorem relayCCW_comp_timeTransformation (α β : ℝ) (u : ℝ → ℝ) (r₀ : ℝ) {φ : ℝ → ℝ}
    (hφ : IsTimeTransformation φ) {t : ℝ} (ht : 0 ≤ t) :
    relayCCW α β (u ∘ φ) r₀ t = relayCCW α β u r₀ (φ t) := by
  have himg : φ '' relaySwitchSet α β (u ∘ φ) t = relaySwitchSet α β u (φ t) := by
    ext r
    refine ⟨fun ⟨s, ⟨hs, hsw⟩, hsr⟩ ↦ hsr ▸ ⟨⟨hφ.nonneg hs.1, hφ.monotoneOn hs.1 ht hs.2⟩, hsw⟩,
      fun ⟨hr, hsw⟩ ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := (hφ.image_Icc ht).symm ▸ hr
    exact ⟨s, ⟨hs, hsw⟩, rfl⟩
  have hne_iff : (relaySwitchSet α β (u ∘ φ) t).Nonempty ↔
      (relaySwitchSet α β u (φ t)).Nonempty := by rw [← himg]; exact image_nonempty.symm
  by_cases hgt : α < u (φ t)
  · rw [relayCCW_of_gt (u := u ∘ φ) hgt, relayCCW_of_gt (u := u) hgt]
  · by_cases hlt : u (φ t) < β
    · rw [relayCCW_of_not_gt_of_lt (u := u ∘ φ) hgt hlt,
        relayCCW_of_not_gt_of_lt (u := u) hgt hlt]
    · by_cases hne : (relaySwitchSet α β u (φ t)).Nonempty
      · have hne1 : (relaySwitchSet α β (u ∘ φ) t).Nonempty := hne_iff.mpr hne
        rw [relayCCW_of_mem_Icc_nonempty (u := u ∘ φ) hgt hlt hne1,
          relayCCW_of_mem_Icc_nonempty (u := u) hgt hlt hne]
        set s₁ := sSup (relaySwitchSet α β (u ∘ φ) t)
        set s₂ := sSup (relaySwitchSet α β u (φ t))
        have hs₁_mem : s₁ ∈ Icc 0 t := sSup_relaySwitchSet_mem_Icc hne1
        have hle1 : s₂ ≤ φ s₁ := csSup_le hne fun r hr ↦ by
          obtain ⟨s, hs, rfl⟩ := himg ▸ hr
          exact hφ.monotoneOn hs.1.1 hs₁_mem.1
            (le_csSup (relaySwitchSet_bddAbove α β (u ∘ φ) t) hs)
        have hle2 : φ s₁ ≤ s₂ :=
          mem_closed_of_mem_closure_of_continuousOn hφ.continuousOn hs₁_mem.1
            (csSup_mem_closure hne1 (relaySwitchSet_bddAbove α β (u ∘ φ) t))
            (fun _ hs ↦ hs.1.1) isClosed_Iic fun r hr ↦
              le_csSup (relaySwitchSet_bddAbove α β u (φ t)) (himg ▸ mem_image_of_mem φ hr)
        simp only [Function.comp_apply, le_antisymm hle2 hle1]
      · have hempty1 : ¬ (relaySwitchSet α β (u ∘ φ) t).Nonempty := fun h ↦ hne (hne_iff.mp h)
        rw [relayCCW_of_mem_Icc_empty (u := u ∘ φ) hgt hlt hempty1,
          relayCCW_of_mem_Icc_empty (u := u) hgt hlt hne]

/-- Rate independence of `relayCW`: `relayCW` commutes with every time transformation `φ`. -/
theorem relayCW_comp_timeTransformation (α β : ℝ) (u : ℝ → ℝ) (r₀ : ℝ) {φ : ℝ → ℝ}
    (hφ : IsTimeTransformation φ) {t : ℝ} (ht : 0 ≤ t) :
    relayCW α β (u ∘ φ) r₀ t = relayCW α β u r₀ (φ t) :=
  congrArg Neg.neg (relayCCW_comp_timeTransformation α β u r₀ hφ ht)

/-- `relayCCW` is Volterra causal. -/
theorem isCausal_relayCCW (α β r₀ : ℝ) : IsCausal (fun u ↦ relayCCW α β u r₀) := by
  exact fun _ _ _ _ _ _ heq _ ht ↦ relayCCW_eq_of_eqOn heq ht

/-- `relayCCW` is rate independent on all continuous inputs on `[0, ∞)`. -/
theorem isRateIndependentContinuous_relayCCW (α β r₀ : ℝ) :
    IsRateIndependentContinuous (fun u ↦ relayCCW α β u r₀) := by
  exact fun u _ _ hφ _ ht ↦ relayCCW_comp_timeTransformation α β u r₀ hφ ht

/-- `relayCCW` is rate independent on locally absolutely continuous inputs on `[0, ∞)`. -/
theorem isRateIndependent_relayCCW (α β r₀ : ℝ) :
    IsRateIndependent (fun u ↦ relayCCW α β u r₀) :=
  (isRateIndependentContinuous_relayCCW α β r₀).isRateIndependent

/-- `relayCCW` is a hysteresis operator. -/
theorem isHysteresisOperator_relayCCW (α β r₀ : ℝ) :
    IsHysteresisOperator (fun u ↦ relayCCW α β u r₀) := by
  exact ⟨isCausal_relayCCW α β r₀, isRateIndependent_relayCCW α β r₀⟩

/-- `relayCW` is Volterra causal. -/
theorem isCausal_relayCW (α β r₀ : ℝ) : IsCausal (fun u ↦ relayCW α β u r₀) :=
  (isCausal_relayCCW α β r₀).neg

/-- `relayCW` is rate independent on all continuous inputs on `[0, ∞)`. -/
theorem isRateIndependentContinuous_relayCW (α β r₀ : ℝ) :
    IsRateIndependentContinuous (fun u ↦ relayCW α β u r₀) := by
  exact fun u _ _ hφ _ ht ↦ relayCW_comp_timeTransformation α β u r₀ hφ ht

/-- `relayCW` is rate independent on locally absolutely continuous inputs on `[0, ∞)`. -/
theorem isRateIndependent_relayCW (α β r₀ : ℝ) :
    IsRateIndependent (fun u ↦ relayCW α β u r₀) :=
  (isRateIndependent_relayCCW α β r₀).neg

/-- `relayCW` is a hysteresis operator. -/
theorem isHysteresisOperator_relayCW (α β r₀ : ℝ) :
    IsHysteresisOperator (fun u ↦ relayCW α β u r₀) :=
  (isHysteresisOperator_relayCCW α β r₀).neg

/-! ### 5. Periodicity after one period and constant-output degeneracy -/

private lemma periodic_add_nat_mul {u : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ≥ 0, u (t + T) = u t) {t : ℝ} (ht : 0 ≤ t) :
    ∀ n : ℕ, u (t + n * T) = u t
  | 0 => by simp
  | n + 1 => by
    have h1 : t + ((n + 1 : ℕ) : ℝ) * T = (t + n * T) + T := by push_cast; ring
    rw [h1, hu (t + n * T) (by positivity), periodic_add_nat_mul hT hu ht n]

private lemma exists_mem_Icc_periodic_eq {u : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ∀ t ≥ 0, u (t + T) = u t) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ∃ t ∈ Icc a (a + T), u t = u s := by
  by_cases hsa : a ≤ s
  · set n : ℕ := ⌊(s - a) / T⌋₊
    have hn_le : (n : ℝ) * T ≤ s - a :=
      (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hsa) (le_of_lt hT)))
    have hlt_n : s - a < ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
    refine ⟨s - n * T, ⟨by linarith, by linarith⟩, ?_⟩
    exact (periodic_add_nat_mul (le_of_lt hT) hu (by linarith) n).symm.trans
      (congrArg u (sub_add_cancel s _))
  · push Not at hsa
    set m : ℕ := ⌊(a - s) / T⌋₊
    have hm_le : (m : ℝ) * T ≤ a - s :=
      (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (le_of_lt hsa)) (le_of_lt hT)))
    have hlt_m : a - s < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
    have ht_eq : s + ((m + 1 : ℕ) : ℝ) * T = s + ((m : ℝ) + 1) * T := by push_cast; ring
    exact ⟨s + ((m + 1 : ℕ) : ℝ) * T, ⟨by linarith, by linarith⟩,
      periodic_add_nat_mul (le_of_lt hT) hu hs (m + 1)⟩

/-- For a `T`-periodic input on `[0, ∞)` (`T ≥ 0`), `relayCCW` is `T`-periodic for `t ≥ T`. -/
theorem relayCCW_periodic_of_periodic {α β T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ}
    (hu : ∀ t ≥ 0, u (t + T) = u t) (r₀ : ℝ) {t : ℝ} (ht : T ≤ t) :
    relayCCW α β u r₀ (t + T) = relayCCW α β u r₀ t := by
  have hut : u (t + T) = u t := hu t (le_trans hT ht)
  have hne_iff : (relaySwitchSet α β u (t + T)).Nonempty ↔
      (relaySwitchSet α β u t).Nonempty := by
    refine ⟨fun ⟨s, ⟨hs0, hst⟩, hsw⟩ ↦ ?_, fun ⟨s, ⟨hs0, hst⟩, hsw⟩ ↦ ⟨s, ⟨hs0, by linarith⟩, hsw⟩⟩
    by_cases hle : s ≤ t
    · exact ⟨s, ⟨hs0, hle⟩, hsw⟩
    · have hsT : 0 ≤ s - T := by linarith
      refine ⟨s - T, ⟨hsT, by linarith⟩, ?_⟩
      rw [← hu (s - T) hsT, sub_add_cancel]; exact hsw
  by_cases hgt : α < u t
  · rw [relayCCW_of_gt (hut ▸ hgt), relayCCW_of_gt hgt]
  · by_cases hlt : u t < β
    · rw [relayCCW_of_not_gt_of_lt (hut ▸ hgt) (hut ▸ hlt), relayCCW_of_not_gt_of_lt hgt hlt]
    · by_cases hne : (relaySwitchSet α β u t).Nonempty
      · have hne2 : (relaySwitchSet α β u (t + T)).Nonempty := hne_iff.mpr hne
        rw [relayCCW_of_mem_Icc_nonempty (hut ▸ hgt) (hut ▸ hlt) hne2,
          relayCCW_of_mem_Icc_nonempty hgt hlt hne]
        set s₁ := sSup (relaySwitchSet α β u t)
        set s₂ := sSup (relaySwitchSet α β u (t + T))
        have hs₁0 : 0 ≤ s₁ := (sSup_relaySwitchSet_mem_Icc hne).1
        have hle1 : s₁ + T ≤ s₂ := by
          have hsub : s₁ ≤ s₂ - T := csSup_le hne fun s hs ↦ by
            have hmem : s + T ∈ relaySwitchSet α β u (t + T) :=
              ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, by rw [hu s hs.1.1]; exact hs.2⟩
            linarith [le_csSup (relaySwitchSet_bddAbove α β u (t + T)) hmem]
          linarith
        have hle2 : s₂ ≤ s₁ + T := csSup_le hne2 fun r hr ↦ by
          by_cases hrT : r ≤ T
          · linarith
          · have hr0 : 0 ≤ r - T := by linarith
            have hmem : r - T ∈ relaySwitchSet α β u t :=
              ⟨⟨hr0, by linarith [hr.1.2]⟩, by rw [← hu (r - T) hr0, sub_add_cancel]; exact hr.2⟩
            linarith [le_csSup (relaySwitchSet_bddAbove α β u t) hmem]
        rw [le_antisymm hle2 hle1, hu s₁ hs₁0]
      · have hempty2 : ¬ (relaySwitchSet α β u (t + T)).Nonempty := fun h ↦ hne (hne_iff.mp h)
        rw [relayCCW_of_mem_Icc_empty (hut ▸ hgt) (hut ▸ hlt) hempty2,
          relayCCW_of_mem_Icc_empty hgt hlt hne]

/-- For a `T`-periodic input on `[0, ∞)` (`T ≥ 0`), `relayCW` is `T`-periodic for `t ≥ T`. -/
theorem relayCW_periodic_of_periodic {α β T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ}
    (hu : ∀ t ≥ 0, u (t + T) = u t) (r₀ : ℝ) {t : ℝ} (ht : T ≤ t) :
    relayCW α β u r₀ (t + T) = relayCW α β u r₀ t :=
  congrArg Neg.neg (relayCCW_periodic_of_periodic hT hu r₀ ht)

private lemma relayCCW_const_of_le_alpha {α β T : ℝ} (hβα : β < α) (hT : 0 < T) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_per : ∀ t ≥ 0, u (t + T) = u t)
    (hle : ∀ t ∈ Icc 0 T, u t ≤ α) (r₀ : ℝ) :
    ∀ t ≥ T, relayCCW α β u r₀ t = relayCCW α β u r₀ T := by
  have hle_all : ∀ s ≥ 0, u s ≤ α := fun s hs ↦ by
    obtain ⟨r, hr, heq⟩ := exists_mem_Icc_periodic_eq hT hu_per le_rfl hs
    rw [zero_add] at hr; exact heq ▸ hle r hr
  by_cases hex : ∃ s₀ ∈ Icc 0 T, u s₀ < β
  · obtain ⟨s₀, hs₀, hs₀lt⟩ := hex
    have hval : ∀ t ≥ T, relayCCW α β u r₀ t = -1 := fun t ht ↦ by
      have hnotα : ¬ α < u t := not_lt.mpr (hle_all t (le_trans (le_of_lt hT) ht))
      by_cases hlt : u t < β
      · exact relayCCW_of_lt (le_of_lt hβα) hlt
      · have hne : (relaySwitchSet α β u t).Nonempty :=
          ⟨s₀, ⟨hs₀.1, le_trans hs₀.2 ht⟩, Or.inr hs₀lt⟩
        have hsStar_le : u (sSup (relaySwitchSet α β u t)) ≤ β :=
          mem_closed_of_mem_closure_of_continuousOn hu_cont (sSup_relaySwitchSet_mem_Icc hne).1
            (csSup_mem_closure hne (relaySwitchSet_bddAbove α β u t)) (fun _ hr ↦ hr.1.1)
            isClosed_Iic fun r hr ↦ le_of_lt (hr.2.resolve_left (not_lt.mpr (hle_all r hr.1.1)))
        rw [relayCCW_of_mem_Icc_nonempty hnotα hlt hne]
        simp [not_le.mpr (lt_of_le_of_lt hsStar_le hβα)]
    exact fun t ht ↦ by rw [hval t ht, hval T le_rfl]
  · push Not at hex
    have hge_all : ∀ s ≥ 0, β ≤ u s := fun s hs ↦ by
      obtain ⟨r, hr, heq⟩ := exists_mem_Icc_periodic_eq hT hu_per le_rfl hs
      rw [zero_add] at hr; exact heq ▸ hex r hr
    have hval : ∀ t ≥ 0, relayCCW α β u r₀ t = r₀ := fun t ht ↦
      relayCCW_of_mem_Icc_empty (not_lt.mpr (hle_all t ht)) (not_lt.mpr (hge_all t ht))
        fun ⟨s, hs, hsw⟩ ↦ hsw.elim (not_lt.mpr (hle_all s hs.1)) (not_lt.mpr (hge_all s hs.1))
    exact fun t ht ↦ by rw [hval t (le_trans (le_of_lt hT) ht), hval T (le_of_lt hT)]

/-- If a continuous `T`-periodic input on `[0, ∞)` fails to cross at least one of the two
thresholds `α` and `β` on `[0, T]`, then `relayCCW` is constant on `[T, ∞)`. -/
theorem relayCCW_const_of_not_both {α β T : ℝ} (hβα : β < α) (hT : 0 < T) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_per : ∀ t ≥ 0, u (t + T) = u t)
    (hnot : (∀ t ∈ Icc 0 T, u t ≤ α) ∨ (∀ t ∈ Icc 0 T, β ≤ u t)) (r₀ : ℝ) :
    ∀ t ≥ T, relayCCW α β u r₀ t = relayCCW α β u r₀ T := by
  rcases hnot with hle | hge
  · exact relayCCW_const_of_le_alpha hβα hT hu_cont hu_per hle r₀
  · intro t ht
    have hneg := relayCCW_const_of_le_alpha (neg_lt_neg hβα) hT hu_cont.neg
      (fun s hs ↦ by simp [Pi.neg_apply, hu_per s hs])
      (fun s hs ↦ by simpa [Pi.neg_apply] using hge s hs) (-r₀) t ht
    rw [relayCCW_neg hβα hu_cont, relayCCW_neg hβα hu_cont] at hneg
    exact neg_inj.mp hneg

/-- If a continuous `T`-periodic input on `[0, ∞)` fails to cross at least one of the two
thresholds `α` and `β` on `[0, T]`, then `relayCW` is constant on `[T, ∞)`. -/
theorem relayCW_const_of_not_both {α β T : ℝ} (hβα : β < α) (hT : 0 < T) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_per : ∀ t ≥ 0, u (t + T) = u t)
    (hnot : (∀ t ∈ Icc 0 T, u t ≤ α) ∨ (∀ t ∈ Icc 0 T, β ≤ u t)) (r₀ : ℝ) :
    ∀ t ≥ T, relayCW α β u r₀ t = relayCW α β u r₀ T :=
  fun t ht ↦ congrArg Neg.neg (relayCCW_const_of_not_both hβα hT hu_cont hu_per hnot r₀ t ht)

/-! ### 6. Stieltjes signed area on a monotone-partitioned period -/

private lemma sSup_inter_Ioi_eq {S : Set ℝ} {a : ℝ} (hne : S.Nonempty) (hbdd : BddAbove S)
    (hgt : a < sSup S) : (S ∩ Ioi a).Nonempty ∧ sSup (S ∩ Ioi a) = sSup S := by
  have hne' : (S ∩ Ioi a).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    refine not_le_of_gt hgt (csSup_le hne fun r hr ↦ ?_)
    by_contra hlt; push Not at hlt
    have hmem : r ∈ S ∩ Ioi a := ⟨hr, hlt⟩
    rw [hempty] at hmem
    exact hmem
  refine ⟨hne', le_antisymm (csSup_le_csSup hbdd hne' inter_subset_left) ?_⟩
  refine csSup_le hne fun r hr ↦ ?_
  by_cases hra : a < r
  · exact le_csSup (hbdd.mono inter_subset_left) ⟨hr, hra⟩
  · obtain ⟨r', hr'⟩ := hne'
    exact le_trans (le_trans (le_of_not_gt hra) (le_of_lt hr'.2))
      (le_csSup (hbdd.mono inter_subset_left) hr')

private lemma relayCCW_integral_ascending {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (r₀ : ℝ) {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hu_ac : AbsolutelyContinuousOnInterval u t₁ t₂) (hu_mono : MonotoneOn u (Icc t₁ t₂))
    (hmin : u t₁ < β) (hmax : α < u t₂) :
    ∫ t in t₁..t₂, relayCCW α β u r₀ t * deriv u t = u t₂ + u t₁ - 2 * α := by
  set A : Set ℝ := {t ∈ Icc t₁ t₂ | α < u t}
  have hA_ne : A.Nonempty := ⟨t₂, ⟨ht₁₂, le_rfl⟩, hmax⟩
  have hA_bdd : BddBelow A := ⟨t₁, fun _ h ↦ h.1.1⟩
  set τ₁ := sInf A
  have hτ₁_ge : t₁ ≤ τ₁ := le_csInf hA_ne fun _ h ↦ h.1.1
  have hτ₁_le : τ₁ ≤ t₂ := csInf_le hA_bdd ⟨⟨ht₁₂, le_rfl⟩, hmax⟩
  have hu_ge_α : α ≤ u τ₁ :=
    mem_closed_of_mem_closure_of_continuousOn hu_cont (le_trans ht₁0 hτ₁_ge)
      (csInf_mem_closure hA_ne hA_bdd) (fun _ hr ↦ le_trans ht₁0 hr.1.1) isClosed_Ici
      fun _ hr ↦ le_of_lt hr.2
  have ht₁_lt_τ₁ : t₁ < τ₁ := lt_of_le_of_ne hτ₁_ge fun heq ↦ by rw [← heq] at hu_ge_α; linarith
  have hle_α_before : ∀ t ∈ Ico t₁ τ₁, u t ≤ α := fun t ht ↦ by
    by_contra hgt; push Not at hgt
    exact not_le_of_gt ht.2 (csInf_le hA_bdd ⟨⟨ht.1, le_trans (le_of_lt ht.2) hτ₁_le⟩, hgt⟩)
  have huτ₁ : u τ₁ = α := by
    refine le_antisymm ?_ hu_ge_α
    have hclos : τ₁ ∈ closure (Ico t₁ τ₁) := by
      rw [closure_Ico (ne_of_lt ht₁_lt_τ₁)]; exact right_mem_Icc.mpr (le_of_lt ht₁_lt_τ₁)
    exact mem_closed_of_mem_closure_of_continuousOn hu_cont (le_trans ht₁0 hτ₁_ge) hclos
      (fun _ hr ↦ le_trans ht₁0 hr.1) isClosed_Iic hle_α_before
  have hneg_on : ∀ t ∈ Icc t₁ τ₁, relayCCW α β u r₀ t = -1 := fun t ht ↦ by
    have hut_le : u t ≤ α := (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ le_of_eq huτ₁)
      fun hlt ↦ hle_α_before t ⟨ht.1, hlt⟩
    have hnotα : ¬ α < u t := not_lt.mpr hut_le
    by_cases hltβ : u t < β
    · exact relayCCW_of_lt (le_of_lt hβα) hltβ
    · have hne : (relaySwitchSet α β u t).Nonempty := ⟨t₁, ⟨ht₁0, ht.1⟩, Or.inr hmin⟩
      have hsStar_ge : t₁ ≤ sSup (relaySwitchSet α β u t) :=
        le_csSup (relaySwitchSet_bddAbove α β u t) ⟨⟨ht₁0, ht.1⟩, Or.inr hmin⟩
      have hu_sStar_lt : u (sSup (relaySwitchSet α β u t)) < α := by
        rcases eq_or_lt_of_le hsStar_ge with heq | hgt
        · rw [← heq]; exact lt_trans hmin hβα
        · obtain ⟨hS'_ne, hS'_eq⟩ := sSup_inter_Ioi_eq hne (relaySwitchSet_bddAbove α β u t) hgt
          have hclos : sSup (relaySwitchSet α β u t) ∈ closure (relaySwitchSet α β u t ∩ Ioi t₁) :=
            hS'_eq ▸ csSup_mem_closure hS'_ne
              ((relaySwitchSet_bddAbove α β u t).mono inter_subset_left)
          have hleβ : u (sSup (relaySwitchSet α β u t)) ≤ β :=
            mem_closed_of_mem_closure_of_continuousOn hu_cont (le_trans ht₁0 hsStar_ge) hclos
              (fun _ hr ↦ hr.1.1.1) isClosed_Iic fun r ⟨hr, hrt₁⟩ ↦ by
                have hr_le_α : u r ≤ α :=
                  (eq_or_lt_of_le (le_trans hr.1.2 ht.2)).elim (fun h ↦ h ▸ le_of_eq huτ₁)
                    fun hlt' ↦ hle_α_before r ⟨le_of_lt hrt₁, hlt'⟩
                exact le_of_lt (hr.2.resolve_left (not_lt.mpr hr_le_α))
          exact lt_of_le_of_lt hleβ hβα
      rw [relayCCW_of_mem_Icc_nonempty hnotα hltβ hne]
      simp [not_le.mpr hu_sStar_lt]
  have hpos_on : ∀ t ∈ Ioc τ₁ t₂, relayCCW α β u r₀ t = 1 := fun t ht ↦ by
    have hex : ∃ s ∈ A, s < t := by
      by_contra hall; push Not at hall
      exact not_le_of_gt ht.1 (le_csInf hA_ne hall)
    obtain ⟨s, hsA, hst⟩ := hex
    exact relayCCW_of_gt (lt_of_lt_of_le hsA.2
      (hu_mono hsA.1 ⟨le_trans hτ₁_ge (le_of_lt ht.1), ht.2⟩ (le_of_lt hst)))
  have hu_ac₁ : AbsolutelyContinuousOnInterval u t₁ τ₁ :=
    hu_ac.mono (by rw [uIcc_of_le hτ₁_ge, uIcc_of_le ht₁₂]; exact Icc_subset_Icc_right hτ₁_le)
  have hu_ac₂ : AbsolutelyContinuousOnInterval u τ₁ t₂ :=
    hu_ac.mono (by rw [uIcc_of_le hτ₁_le, uIcc_of_le ht₁₂]; exact Icc_subset_Icc_left hτ₁_ge)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_relayCCW_mul_deriv hβα hu_cont r₀ ht₁0 hτ₁_ge hu_ac₁)
    (intervalIntegrable_relayCCW_mul_deriv hβα hu_cont r₀ (le_trans ht₁0 hτ₁_ge) hτ₁_le hu_ac₂)]
  have hI₁ : ∫ t in t₁..τ₁, relayCCW α β u r₀ t * deriv u t = -(α - u t₁) := by
    calc ∫ t in t₁..τ₁, relayCCW α β u r₀ t * deriv u t
        = ∫ t in t₁..τ₁, (-1 : ℝ) * deriv u t := intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le hτ₁_ge] at ht; rw [hneg_on t ht]
      _ = -(u τ₁ - u t₁) := by simp [intervalIntegral.integral_neg, hu_ac₁.integral_deriv_eq_sub]
      _ = -(α - u t₁) := by rw [huτ₁]
  have hI₂ : ∫ t in τ₁..t₂, relayCCW α β u r₀ t * deriv u t = u t₂ - α := by
    calc ∫ t in τ₁..t₂, relayCCW α β u r₀ t * deriv u t
        = ∫ t in τ₁..t₂, (1 : ℝ) * deriv u t := intervalIntegral.integral_congr_ae <| by
            filter_upwards with t ht; rw [uIoc_of_le hτ₁_le] at ht; rw [hpos_on t ht]
      _ = u t₂ - α := by simp [hu_ac₂.integral_deriv_eq_sub, huτ₁]
  rw [hI₁, hI₂]; ring

private lemma relayCCW_integral_descending {α β : ℝ} (hβα : β < α) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (r₀ : ℝ) {t₂ t₃ : ℝ} (ht₂0 : 0 ≤ t₂) (ht₂₃ : t₂ ≤ t₃)
    (hu_ac : AbsolutelyContinuousOnInterval u t₂ t₃) (hu_anti : AntitoneOn u (Icc t₂ t₃))
    (hmax : α < u t₂) (hmin : u t₃ < β) :
    ∫ t in t₂..t₃, relayCCW α β u r₀ t * deriv u t = 2 * β - u t₂ - u t₃ := by
  have hEq : (fun t ↦ relayCCW α β u r₀ t * deriv u t) =
      fun t ↦ relayCCW (-β) (-α) (-u) (-r₀) t * deriv (-u) t := by
    ext t; rw [relayCCW_neg hβα hu_cont, deriv.neg', neg_mul_neg]
  rw [hEq, relayCCW_integral_ascending (neg_lt_neg hβα) hu_cont.neg (-r₀) ht₂0 ht₂₃ hu_ac.neg
    hu_anti.neg (neg_lt_neg hmax) (neg_lt_neg hmin)]
  simp only [Pi.neg_apply]; ring

/-- **Stieltjes signed area of the counterclockwise ideal relay**: on a monotone-partitioned
period `[t₁, t₁ + T]` (`t₁ ≥ T > 0`), `-∫ t in t₁..(t₁ + T), relayCCW α β u r₀ t * deriv u t`
equals `2 * (α - β)` if `u t₁ < β ∧ α < u t₂`, and `0` otherwise. -/
theorem relayCCW_integral_deriv_eq_of_monotone_period {α β T t₁ t₂ : ℝ} (hβα : β < α)
    (hT : 0 < T) (ht₁ : T ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₁ + T) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_ac : AbsolutelyContinuousOnInterval u t₁ (t₁ + T))
    (hu_per : ∀ t ≥ 0, u (t + T) = u t) (hu_mono : MonotoneOn u (Icc t₁ t₂))
    (hu_anti : AntitoneOn u (Icc t₂ (t₁ + T))) (r₀ : ℝ) :
    -∫ t in t₁..(t₁ + T), relayCCW α β u r₀ t * deriv u t =
      if u t₁ < β ∧ α < u t₂ then 2 * (α - β) else 0 := by
  have ht₁0 : 0 ≤ t₁ := le_trans (le_of_lt hT) ht₁
  have ht₁T : t₁ ≤ t₁ + T := by linarith
  have hu_end : u (t₁ + T) = u t₁ := hu_per t₁ ht₁0
  split_ifs with hcross
  · have hu_ac₁ : AbsolutelyContinuousOnInterval u t₁ t₂ :=
      hu_ac.mono (by rw [uIcc_of_le ht₁₂, uIcc_of_le ht₁T]; exact Icc_subset_Icc_right ht₂₃)
    have hu_ac₂ : AbsolutelyContinuousOnInterval u t₂ (t₁ + T) :=
      hu_ac.mono (by rw [uIcc_of_le ht₂₃, uIcc_of_le ht₁T]; exact Icc_subset_Icc_left ht₁₂)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_relayCCW_mul_deriv hβα hu_cont r₀ ht₁0 ht₁₂ hu_ac₁)
      (intervalIntegrable_relayCCW_mul_deriv hβα hu_cont r₀ (le_trans ht₁0 ht₁₂) ht₂₃ hu_ac₂),
      relayCCW_integral_ascending hβα hu_cont r₀ ht₁0 ht₁₂ hu_ac₁ hu_mono hcross.1 hcross.2,
      relayCCW_integral_descending hβα hu_cont r₀ (le_trans ht₁0 ht₁₂) ht₂₃ hu_ac₂ hu_anti
        hcross.2 (hu_end.symm ▸ hcross.1), hu_end]
    ring
  · have hbounds : ∀ t ∈ Icc t₁ (t₁ + T), u t₁ ≤ u t ∧ u t ≤ u t₂ := fun t ht ↦ by
      by_cases hle : t ≤ t₂
      · exact ⟨hu_mono (left_mem_Icc.mpr ht₁₂) ⟨ht.1, hle⟩ ht.1,
          hu_mono ⟨ht.1, hle⟩ (right_mem_Icc.mpr ht₁₂) hle⟩
      · have hge : t₂ ≤ t := le_of_not_ge hle
        exact ⟨hu_end ▸ hu_anti ⟨hge, ht.2⟩ (right_mem_Icc.mpr ht₂₃) ht.2,
          hu_anti (left_mem_Icc.mpr ht₂₃) ⟨hge, ht.2⟩ hge⟩
    have hnot_both : (∀ s ∈ Icc 0 T, u s ≤ α) ∨ (∀ s ∈ Icc 0 T, β ≤ u s) := by
      by_cases h1 : u t₁ < β
      · refine Or.inl fun s hs ↦ ?_
        obtain ⟨t, ht, heq⟩ := exists_mem_Icc_periodic_eq hT hu_per ht₁0 hs.1
        exact heq ▸ le_trans (hbounds t ht).2 (le_of_not_gt fun h ↦ hcross ⟨h1, h⟩)
      · refine Or.inr fun s hs ↦ ?_
        obtain ⟨t, ht, heq⟩ := exists_mem_Icc_periodic_eq hT hu_per ht₁0 hs.1
        exact heq ▸ le_trans (le_of_not_gt h1) (hbounds t ht).1
    have hconst := relayCCW_const_of_not_both hβα hT hu_cont hu_per hnot_both r₀
    have hI : ∫ t in t₁..(t₁ + T), relayCCW α β u r₀ t * deriv u t = 0 := by
      calc ∫ t in t₁..(t₁ + T), relayCCW α β u r₀ t * deriv u t
          = ∫ t in t₁..(t₁ + T), relayCCW α β u r₀ T * deriv u t :=
              intervalIntegral.integral_congr fun t ht ↦ by
                rw [uIcc_of_le ht₁T] at ht; rw [hconst t (le_trans ht₁ ht.1)]
        _ = relayCCW α β u r₀ T * (u (t₁ + T) - u t₁) := by
              rw [intervalIntegral.integral_const_mul, hu_ac.integral_deriv_eq_sub]
        _ = 0 := by rw [hu_end, sub_self, mul_zero]
    rw [hI, neg_zero]

/-- **Stieltjes signed area of the clockwise ideal relay**: on a monotone-partitioned period
`[t₁, t₁ + T]` (`t₁ ≥ T > 0`), `-∫ t in t₁..(t₁ + T), relayCW α β u r₀ t * deriv u t`
equals `-2 * (α - β)` if `u t₁ < β ∧ α < u t₂`, and `0` otherwise. -/
theorem relayCW_integral_deriv_eq_of_monotone_period {α β T t₁ t₂ : ℝ} (hβα : β < α)
    (hT : 0 < T) (ht₁ : T ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₁ + T) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_ac : AbsolutelyContinuousOnInterval u t₁ (t₁ + T))
    (hu_per : ∀ t ≥ 0, u (t + T) = u t) (hu_mono : MonotoneOn u (Icc t₁ t₂))
    (hu_anti : AntitoneOn u (Icc t₂ (t₁ + T))) (r₀ : ℝ) :
    -∫ t in t₁..(t₁ + T), relayCW α β u r₀ t * deriv u t =
      if u t₁ < β ∧ α < u t₂ then -2 * (α - β) else 0 := by
  have h := relayCCW_integral_deriv_eq_of_monotone_period hβα hT ht₁ ht₁₂ ht₂₃
    hu_cont hu_ac hu_per hu_mono hu_anti r₀
  have hneg : ∫ t in t₁..(t₁ + T), relayCW α β u r₀ t * deriv u t =
      -∫ t in t₁..(t₁ + T), relayCCW α β u r₀ t * deriv u t := by
    simp [relayCW_apply, neg_mul, intervalIntegral.integral_neg]
  rw [hneg]
  split_ifs at h ⊢ <;> linarith

end PaperLib.Hysteresis

end
