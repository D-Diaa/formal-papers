/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.FilippovPontryagin
public import PaperLib.Optimization.DynamicProgramming.DiscreteBellman

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Infinite-Horizon Discounted Optimal Control and Dynamic Programming

Infinite-horizon admissible controls, Carathéodory trajectories with time-shifting and
concatenation, global existence, uniqueness, and Grönwall stability, continuous-time discounted
cost and value functions (with an exact zero-order-hold discretization bridge to discrete-time
`Dynamics.discountedCost`), the Dynamic Programming Principle, and global uniform continuity and
Lipschitz regularity of the discounted value function, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Optimization.IsInfiniteHorizonControl`, `Optimization.IsDiscountedTrajectory`:
  infinite-horizon admissible controls and global Carathéodory trajectories with shift and
  concatenation closures.
* `Optimization.existsUnique_discountedTrajectory`,
  `Optimization.discountedTrajectory_gronwall_sub`,
  `Optimization.norm_discountedTrajectory_sub_initial_le`: global well-posedness and stability.
* `Optimization.continuousDiscountedCost`, `Optimization.continuousDiscountedCost_zeroOrderHold_eq`,
  `Optimization.discountedCost` (compatibility alias), `Optimization.discountedValue`,
  `Optimization.discountedCost_eq_add_tail`, `Optimization.abs_discountedCost_le`,
  `Optimization.abs_discountedValue_le`: continuous-time discounted objective, zero-order-hold
  bridge to `Dynamics.discountedCost`, and uniform bounds.
* `Optimization.discountedValue_eq_dpp`, `Optimization.discountedValue_le_add_discountedValue`:
  Dynamic Programming Principle.
* `Optimization.uniformContinuous_discountedValue`, `Optimization.lipschitz_discountedValue_of_gt`:
  global uniform continuity for all `r > 0` and global Lipschitz regularity when `L_f < r`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology

universe u v

namespace Optimization

section Helpers

private lemma aestronglyMeasurable_comp_add_left {U : Type v} [TopologicalSpace U]
    {u : ℝ → U} {s a b : ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Icc (s + a) (s + b)))) :
    AEStronglyMeasurable (fun τ ↦ u (s + τ)) (volume.restrict (Icc a b)) := by
  rcases hu with ⟨g, hg_sm, h_eq⟩
  refine ⟨fun τ ↦ g (s + τ), hg_sm.comp_measurable (measurable_const_add s), ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Icc).mp h_eq)] with τ hτ hm
  exact hτ ⟨by linarith [hm.1], by linarith [hm.2]⟩

private lemma absolutelyContinuousOnInterval_comp_add_left {E : Type u} [PseudoMetricSpace E]
    {x : ℝ → E} {a b s : ℝ} (hx : AbsolutelyContinuousOnInterval x (s + a) (s + b)) :
    AbsolutelyContinuousOnInterval (fun τ ↦ x (s + τ)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hx ⊢
  intro ε hε; obtain ⟨δ, hδ, hx_bd⟩ := hx ε hε; refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ (s + (E.2 i).1, s + (E.2 i).2))
  have hm : ∀ {w : ℝ}, w ∈ uIcc a b → s + w ∈ uIcc (s + a) (s + b) := fun hw ↦ by
    rcases mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [mem_uIcc] <;>
      [left; right] <;> exact ⟨add_le_add_right h1 s, add_le_add_right h2 s⟩
  have hE' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (s + a) (s + b) := by
    refine ⟨fun i hi ↦ ⟨hm (hE.1 i hi).1, hm (hE.1 i hi).2⟩, fun i hi j hj hij ↦
      disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_⟩
    have hsub : ∀ {w₁ w₂ : ℝ}, r ∈ uIoc (s + w₁) (s + w₂) → r - s ∈ uIoc w₁ w₂ := fun hr ↦ by
      rcases mem_uIoc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [mem_uIoc] <;>
        [left; right] <;> exact ⟨by linarith, by linarith⟩
    exact (disjoint_left.mp (hE.2 hi hj hij)) (hsub hr₁) (hsub hr₂)
  simpa [E'] using hx_bd E' hE' (by simpa [E', dist_add_left] using hlen)

private lemma integral_const_mul_exp_le {C r T : ℝ} (hC : 0 ≤ C) (hr : 0 < r) :
    (∫ s in (0 : ℝ)..T, C * Real.exp (-r * s)) ≤ C / r := by
  rw [intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul (neg_ne_zero.mpr hr.ne'),
    mul_zero, Real.exp_zero]
  have h1 := div_le_div_of_nonneg_right
    (by linarith [Real.exp_pos (-r * T)] : 1 - Real.exp (-r * T) ≤ 1) hr.le
  calc C * ((Real.exp (-r * T) - 1) / -r) = C * ((1 - Real.exp (-r * T)) / r) := by ring
    _ ≤ C * (1 / r) := mul_le_mul_of_nonneg_left h1 hC
    _ = C / r := by ring

end Helpers

section ControlsAndTrajectories

variable {E : Type u} {U : Type v}

/-- A control `u : ℝ → U` is an **infinite-horizon admissible control** for `Ω ⊆ U` if its
restriction to every finite interval `[0, T]` (`0 ≤ T`) satisfies `IsAdmissibleControl Ω 0 T u`. -/
def IsInfiniteHorizonControl [TopologicalSpace U] (Ω : Set U) (u : ℝ → U) : Prop :=
  ∀ T : ℝ, 0 ≤ T → IsAdmissibleControl Ω 0 T u

/-- Definitional unfolding of `Optimization.IsInfiniteHorizonControl`. -/
theorem isInfiniteHorizonControl_def [TopologicalSpace U] (Ω : Set U) (u : ℝ → U) :
    IsInfiniteHorizonControl Ω u = (∀ T : ℝ, 0 ≤ T → IsAdmissibleControl Ω 0 T u) := by
  rw [IsInfiniteHorizonControl]

/-- Characterization of `Optimization.IsInfiniteHorizonControl`. -/
@[simp, grind =]
theorem isInfiniteHorizonControl_iff [TopologicalSpace U] {Ω : Set U} {u : ℝ → U} :
    IsInfiniteHorizonControl Ω u ↔ ∀ T : ℝ, 0 ≤ T → IsAdmissibleControl Ω 0 T u := by
  rw [isInfiniteHorizonControl_def]

namespace IsInfiniteHorizonControl

variable [TopologicalSpace U] {Ω : Set U} {u : ℝ → U}

/-- Restrict an infinite-horizon control to `[0, T]` (`0 ≤ T`). -/
theorem isAdmissibleControl (hu : IsInfiniteHorizonControl Ω u) {T : ℝ} (hT : 0 ≤ T) :
    IsAdmissibleControl Ω 0 T u := (isInfiniteHorizonControl_iff.mp hu) T hT

/-- Restrict an infinite-horizon control to any interval `[a, b]` with `0 ≤ a`. -/
theorem isAdmissibleControl_on (hu : IsInfiniteHorizonControl Ω u) {a b : ℝ} (ha : 0 ≤ a) :
    IsAdmissibleControl Ω a b u := by
  by_cases hab : a ≤ b
  · exact (hu.isAdmissibleControl (ha.trans hab)).mono (Icc_subset_Icc_left ha)
  · simp [isAdmissibleControl_iff, Icc_eq_empty hab]

/-- Extract `AEStronglyMeasurable` on `[0, T]` (`0 ≤ T`) from `IsInfiniteHorizonControl`. -/
theorem aestronglyMeasurable (hu : IsInfiniteHorizonControl Ω u) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable u (volume.restrict (Icc 0 T)) :=
  (hu.isAdmissibleControl hT).aestronglyMeasurable

/-- Extract pointwise constraint membership on `[0, ∞)` from `IsInfiniteHorizonControl`. -/
theorem mem (hu : IsInfiniteHorizonControl Ω u) {t : ℝ} (ht : 0 ≤ t) : u t ∈ Ω :=
  (hu.isAdmissibleControl ht).mem ⟨ht, le_rfl⟩

/-- Every constant control valued in `Ω` is an infinite-horizon admissible control. -/
theorem const (Ω : Set U) {u₀ : U} (hu₀ : u₀ ∈ Ω) : IsInfiniteHorizonControl Ω (fun _ ↦ u₀) :=
  isInfiniteHorizonControl_iff.mpr fun T _ ↦ IsAdmissibleControl.const Ω 0 T hu₀

/-- Time-shift invariance: for `0 ≤ s`, `τ ↦ u (s + τ)` is infinite-horizon admissible. -/
theorem shift (hu : IsInfiniteHorizonControl Ω u) {s : ℝ} (hs : 0 ≤ s) :
    IsInfiniteHorizonControl Ω (fun τ ↦ u (s + τ)) :=
  isInfiniteHorizonControl_iff.mpr fun T hT ↦ isAdmissibleControl_iff.mpr
    ⟨aestronglyMeasurable_comp_add_left (a := 0) (b := T) (by simpa [add_zero] using
      ((hu.isAdmissibleControl (add_nonneg hs hT)).mono
        (Icc_subset_Icc_left hs : Icc s (s + T) ⊆ Icc 0 (s + T))).aestronglyMeasurable),
      fun _ hτ ↦ hu.mem (add_nonneg hs hτ.1)⟩

/-- Concatenation of two infinite-horizon admissible controls at switching time `t ≥ 0`. -/
theorem concat {u₁ u₂ : ℝ → U} {t : ℝ} (ht : 0 ≤ t)
    (hu₁ : IsInfiniteHorizonControl Ω u₁) (hu₂ : IsInfiniteHorizonControl Ω u₂) :
    IsInfiniteHorizonControl Ω (fun τ ↦ if τ < t then u₁ τ else u₂ (τ - t)) := by
  refine isInfiniteHorizonControl_iff.mpr fun T hT ↦ isAdmissibleControl_iff.mpr ⟨?_, ?_⟩
  · change AEStronglyMeasurable ((Iio t).piecewise u₁ fun τ ↦ u₂ (τ - t)) _
    refine AEStronglyMeasurable.piecewise measurableSet_Iio.nullMeasurableSet
      ((hu₁.aestronglyMeasurable hT).mono_measure Measure.restrict_le_self) ?_
    rw [Measure.restrict_restrict measurableSet_Iio.compl, compl_Iio]
    by_cases htT : t ≤ T
    · rw [show Ici t ∩ Icc 0 T = Icc t T from ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩,
        fun h ↦ ⟨h.1, ht.trans h.1, h.2⟩⟩, show (fun τ ↦ u₂ (τ - t)) =
        fun τ ↦ u₂ (-t + τ) from funext fun _ ↦ by ring_nf]
      exact aestronglyMeasurable_comp_add_left (s := -t) (a := t) (b := T)
        (by convert hu₂.aestronglyMeasurable (sub_nonneg.mpr htT) using 2
            simp only [neg_add_cancel, neg_add_eq_sub])
    · rw [show Ici t ∩ Icc 0 T = ∅ from eq_empty_of_forall_notMem fun _ h ↦ htT (h.1.trans h.2.2)]
      simp
  · intro τ hτ; by_cases hlt : τ < t <;>
      simp [hlt, hu₁.mem hτ.1, fun h ↦ hu₂.mem (sub_nonneg.mpr (not_lt.mp h))]

end IsInfiniteHorizonControl

/-- A pair `(x, u)` is a **Carathéodory infinite-horizon trajectory** for `(Ω, f)` starting at
`x₀` if `u` is an `IsInfiniteHorizonControl` for `Ω`, `x 0 = x₀`, and on every `[0, T]` (`0 ≤ T`),
`x` is absolutely continuous, `t ↦ f (x t) (u t)` is interval integrable, and
`HasDerivAt x (f (x t) (u t)) t` holds a.e. on `[0, T]`. -/
def IsDiscountedTrajectory [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
    (Ω : Set U) (f : E → U → E) (x₀ : E) (x : ℝ → E) (u : ℝ → U) : Prop :=
  IsInfiniteHorizonControl Ω u ∧ x 0 = x₀ ∧ ∀ T : ℝ, 0 ≤ T →
    AbsolutelyContinuousOnInterval x 0 T ∧
    IntervalIntegrable (fun t ↦ f (x t) (u t)) volume 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (f (x t) (u t)) t

/-- Definitional unfolding of `Optimization.IsDiscountedTrajectory`. -/
theorem isDiscountedTrajectory_def [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
    (Ω : Set U) (f : E → U → E) (x₀ : E) (x : ℝ → E) (u : ℝ → U) :
    IsDiscountedTrajectory Ω f x₀ x u =
      (IsInfiniteHorizonControl Ω u ∧ x 0 = x₀ ∧ ∀ T : ℝ, 0 ≤ T →
        AbsolutelyContinuousOnInterval x 0 T ∧
        IntervalIntegrable (fun t ↦ f (x t) (u t)) volume 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (f (x t) (u t)) t) := by
  rw [IsDiscountedTrajectory]

/-- Characterization of `Optimization.IsDiscountedTrajectory`. -/
@[simp, grind =]
theorem isDiscountedTrajectory_iff [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
    {Ω : Set U} {f : E → U → E} {x₀ : E} {x : ℝ → E} {u : ℝ → U} :
    IsDiscountedTrajectory Ω f x₀ x u ↔
      IsInfiniteHorizonControl Ω u ∧ x 0 = x₀ ∧ ∀ T : ℝ, 0 ≤ T →
        AbsolutelyContinuousOnInterval x 0 T ∧
        IntervalIntegrable (fun t ↦ f (x t) (u t)) volume 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (f (x t) (u t)) t := by
  rw [isDiscountedTrajectory_def]

namespace IsDiscountedTrajectory

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
  {Ω : Set U} {f : E → U → E} {x₀ : E} {x : ℝ → E} {u : ℝ → U}

/-- Extract `IsInfiniteHorizonControl` from `IsDiscountedTrajectory`. -/
theorem isInfiniteHorizonControl (hx : IsDiscountedTrajectory Ω f x₀ x u) :
    IsInfiniteHorizonControl Ω u := (isDiscountedTrajectory_iff.mp hx).1

/-- Extract the initial condition `x 0 = x₀` from `IsDiscountedTrajectory`. -/
theorem initial (hx : IsDiscountedTrajectory Ω f x₀ x u) : x 0 = x₀ :=
  (isDiscountedTrajectory_iff.mp hx).2.1

/-- Extract interval absolute continuity on `[0, T]` (`0 ≤ T`). -/
theorem absolutelyContinuousOnInterval (hx : IsDiscountedTrajectory Ω f x₀ x u) {T : ℝ}
    (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval x 0 T :=
  ((isDiscountedTrajectory_iff.mp hx).2.2 T hT).1

/-- Extract continuity on `[0, T]` (`0 ≤ T`). -/
theorem continuousOn (hx : IsDiscountedTrajectory Ω f x₀ x u) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn x (Icc 0 T) :=
  (uIcc_of_le hT) ▸ (hx.absolutelyContinuousOnInterval hT).continuousOn

/-- Extract continuity on `[0, ∞)` from `IsDiscountedTrajectory`. -/
theorem continuousOn_Ici (hx : IsDiscountedTrajectory Ω f x₀ x u) : ContinuousOn x (Ici 0) :=
  fun t ht ↦ ((hx.continuousOn (by linarith [mem_Ici.mp ht] : 0 ≤ t + 1)) t
    ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩)

/-- Extract dynamics interval integrability on `[0, T]` (`0 ≤ T`). -/
theorem intervalIntegrable_dynamics (hx : IsDiscountedTrajectory Ω f x₀ x u) {T : ℝ}
    (hT : 0 ≤ T) : IntervalIntegrable (fun t ↦ f (x t) (u t)) volume 0 T :=
  ((isDiscountedTrajectory_iff.mp hx).2.2 T hT).2.1

/-- Extract a.e. `HasDerivAt` along `[0, T]` (`0 ≤ T`). -/
theorem ae_hasDerivAt (hx : IsDiscountedTrajectory Ω f x₀ x u) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (f (x t) (u t)) t :=
  ((isDiscountedTrajectory_iff.mp hx).2.2 T hT).2.2

/-- Integral representation along any `IsDiscountedTrajectory` in a Banach space. -/
theorem eq_add_intervalIntegral [CompleteSpace E] (hx : IsDiscountedTrajectory Ω f x₀ x u)
    {t : ℝ} (ht : 0 ≤ t) : x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s) (u s) := by
  have hc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp
      (hx.intervalIntegrable_dynamics ht))).mp
    ⟨hx.absolutelyContinuousOnInterval ht, hx.ae_hasDerivAt ht⟩
  rw [← hx.initial]; exact hc t ⟨ht, le_rfl⟩

/-- Time-shift invariance: for `0 ≤ s`, `(τ ↦ x (s + τ), τ ↦ u (s + τ))` solves from `x s`. -/
theorem shift (hx : IsDiscountedTrajectory Ω f x₀ x u) {s : ℝ} (hs : 0 ≤ s) :
    IsDiscountedTrajectory Ω f (x s) (fun τ ↦ x (s + τ)) (fun τ ↦ u (s + τ)) := by
  refine isDiscountedTrajectory_iff.mpr ⟨hx.isInfiniteHorizonControl.shift hs, by simp,
    fun T hT ↦ ?_⟩
  have hsT : 0 ≤ s + T := add_nonneg hs hT
  have hsub : uIcc s (s + T) ⊆ uIcc 0 (s + T) := by
    rw [uIcc_of_le (by linarith : s ≤ s + T), uIcc_of_le hsT]; exact Icc_subset_Icc_left hs
  refine ⟨absolutelyContinuousOnInterval_comp_add_left (a := 0) (b := T) (s := s)
      (by simpa [add_zero] using (hx.absolutelyContinuousOnInterval hsT).mono hsub),
    by simpa [add_zero] using ((hx.intervalIntegrable_dynamics hsT).mono_set hsub).comp_add_left s,
    ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Icc).mp (hx.ae_hasDerivAt hsT))] with τ hτ hm
  simpa only [Function.comp_def, add_zero, one_smul] using
    (hτ ⟨add_nonneg hs hm.1, add_le_add_right hm.2 s⟩).scomp τ ((hasDerivAt_id τ).const_add s)

/-- Concatenation of two infinite-horizon trajectories at `t ≥ 0` matching `x₂ 0 = x₁ t`. -/
theorem concat {x₁ x₂ : ℝ → E} {u₁ u₂ : ℝ → U} {t : ℝ} (ht : 0 ≤ t)
    (hx₁ : IsDiscountedTrajectory Ω f x₀ x₁ u₁)
    (hx₂ : IsDiscountedTrajectory Ω f (x₁ t) x₂ u₂) :
    IsDiscountedTrajectory Ω f x₀ (fun τ ↦ if τ ≤ t then x₁ τ else x₂ (τ - t))
      (fun τ ↦ if τ < t then u₁ τ else u₂ (τ - t)) := by
  let xc : ℝ → E := fun τ ↦ if τ ≤ t then x₁ τ else x₂ (τ - t)
  let uc : ℝ → U := fun τ ↦ if τ < t then u₁ τ else u₂ (τ - t)
  have hxc_le : ∀ {τ}, τ ≤ t → xc τ = x₁ τ := fun h ↦ ite_eq_left_iff.mpr fun n ↦ (n h).elim
  have hxc_gt : ∀ {τ}, t < τ → xc τ = x₂ (τ - t) :=
    fun h ↦ ite_eq_right_iff.mpr fun n ↦ (not_le.mpr h n).elim
  have huc_lt : ∀ {τ}, τ < t → uc τ = u₁ τ := fun h ↦ ite_eq_left_iff.mpr fun n ↦ (n h).elim
  have huc_ge : ∀ {τ}, t ≤ τ → uc τ = u₂ (τ - t) :=
    fun h ↦ ite_eq_right_iff.mpr fun n ↦ (not_lt.mpr h n).elim
  have hxc_right : EqOn xc (fun τ ↦ x₂ (τ - t)) (Ici t) := fun τ hτ ↦
    (mem_Ici.mp hτ).eq_or_lt.elim (fun h ↦ by simpa [h, hx₂.initial] using hxc_le le_rfl) hxc_gt
  refine isDiscountedTrajectory_iff.mpr ⟨hx₁.isInfiniteHorizonControl.concat ht
      hx₂.isInfiniteHorizonControl, by simp [ht, hx₁.initial], fun T hT ↦ ⟨?_, ?_, ?_⟩⟩
  · rcases le_or_gt T t with hTt | htT
    · exact (hx₁.absolutelyContinuousOnInterval hT).congr
        fun τ hτ ↦ (hxc_le ((uIcc_of_le hT ▸ hτ).2.trans hTt)).symm
    · rw [TauCeti.absolutelyContinuousOnInterval_iff_and (c := t)
        (uIcc_of_le hT ▸ ⟨ht, htT.le⟩)]
      refine ⟨(hx₁.absolutelyContinuousOnInterval ht).congr
          (fun τ hτ ↦ (hxc_le (uIcc_of_le ht ▸ hτ).2).symm),
        (absolutelyContinuousOnInterval_comp_add_left (x := x₂) (a := t) (b := T) (s := -t)
          (by simpa [neg_add_cancel, neg_add_eq_sub] using
            hx₂.absolutelyContinuousOnInterval (sub_nonneg.mpr htT.le))).congr fun τ hτ ↦ ?_⟩
      dsimp only; rw [show -t + τ = τ - t by ring]
      exact (hxc_right (uIcc_of_le htT.le ▸ hτ).1).symm
  · have hcongr : ∀ {S : ℝ} (hS : 0 ≤ S), S ≤ t →
        IntervalIntegrable (fun τ ↦ f (xc τ) (uc τ)) volume 0 S := fun hS hSt ↦ by
      refine (hx₁.intervalIntegrable_dynamics hS).congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hS]
      filter_upwards [show ∀ᵐ τ : ℝ, τ ≠ t by simp [ae_iff, measure_singleton]] with τ hτ hm
      have hlt : τ < t := lt_of_le_of_ne (hm.2.trans hSt) hτ; rw [hxc_le hlt.le, huc_lt hlt]
    rcases le_or_gt T t with hTt | htT
    · exact hcongr hT hTt
    · have hii := (hx₂.intervalIntegrable_dynamics (sub_nonneg.mpr htT.le)).comp_sub_right t
      simp only [zero_add, sub_add_cancel] at hii
      refine (hcongr ht le_rfl).trans (hii.congr_ae ?_)
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le htT.le]
      exact Eventually.of_forall fun τ hτ ↦ by rw [hxc_gt hτ.1, huc_ge hτ.1.le]
  · rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ a : ℝ, ∀ᵐ τ : ℝ, τ ≠ a := fun a ↦ by simp [ae_iff, measure_singleton]
    have hd₂ : ∀ᵐ τ ∂volume, (-t + τ) ∈ Icc 0 (max 0 (T - t)) →
        HasDerivAt x₂ (f (x₂ (-t + τ)) (u₂ (-t + τ))) (-t + τ) :=
      (measurePreserving_add_left (volume : Measure ℝ) (-t)).quasiMeasurePreserving.ae <|
        (ae_restrict_iff' measurableSet_Icc).mp (hx₂.ae_hasDerivAt (le_max_left _ _))
    filter_upwards [hne 0, hne t, hne T,
      (ae_restrict_iff' measurableSet_Icc).mp (hx₁.ae_hasDerivAt (le_min hT ht)), hd₂] with
      τ hτ0 hτt hτT h1 h2 hτm
    change HasDerivAt xc (f (xc τ) (uc τ)) τ
    by_cases hlt : τ < t
    · rw [hxc_le hlt.le, huc_lt hlt]
      exact (h1 ⟨hτm.1, le_min hτm.2 hlt.le⟩).congr_of_eventuallyEq (eventually_of_mem
        (Ioo_mem_nhds (lt_of_le_of_ne hτm.1 hτ0.symm) hlt) fun s hs ↦ hxc_le hs.2.le)
    · have hgt : t < τ := lt_of_le_of_ne (not_lt.mp hlt) hτt.symm
      have hshift : HasDerivAt (fun s ↦ x₂ (s - t)) (f (x₂ (τ - t)) (u₂ (τ - t))) τ := by
        simpa only [Function.comp_def, sub_eq_neg_add, one_smul] using
          (h2 ⟨by linarith, le_max_of_le_right (by linarith [hτm.2])⟩).scomp τ
            ((hasDerivAt_id τ).const_add (-t))
      rw [hxc_gt hgt, huc_ge hgt.le]; exact hshift.congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hgt (lt_of_le_of_ne hτm.2 hτT)) fun s hs ↦ hxc_gt hs.1)

end IsDiscountedTrajectory

end ControlsAndTrajectories

section ExistenceAndStability

variable {E : Type u} {U : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace U]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma caratheodory_autonomous {Ω : Set U} {f : E → U → E} {u : ℝ → U}
    (hu : IsInfiniteHorizonControl Ω u) (hf_cont : Continuous (Function.uncurry f))
    {L_f M_f : ℝ} (hL_f : 0 ≤ L_f)
    (hf_lip : ∀ x y : E, ∀ v ∈ Ω, ‖f x v - f y v‖ ≤ L_f * ‖x - y‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f) {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) 0 T (fun _ ↦ L_f) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  have hm : ∀ z : E, AEStronglyMeasurable (fun t ↦ f z (u t)) (volume.restrict (Icc 0 T)) :=
    fun z ↦ (hf_cont.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
      (hu.aestronglyMeasurable hT)
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hL_f, hm,
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M_f)).mono' (hm 0) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hf_zero (u t) (hu.mem ht.1)
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun t ht x y ↦ hf_lip x y (u t) (hu.mem ht.1)

/-- **Existence and uniqueness of infinite-horizon Carathéodory trajectories** for jointly
continuous dynamics `f` that are uniformly Lipschitz in `x` and bounded at `0` for `v ∈ Ω`. -/
theorem existsUnique_discountedTrajectory {Ω : Set U} {f : E → U → E} {u : ℝ → U}
    (hu : IsInfiniteHorizonControl Ω u) (hf_cont : Continuous (Function.uncurry f))
    {L_f M_f : ℝ} (hL_f : 0 ≤ L_f)
    (hf_lip : ∀ x y : E, ∀ v ∈ Ω, ‖f x v - f y v‖ ≤ L_f * ‖x - y‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f) (x₀ : E) :
    ∃ x : ℝ → E, IsDiscountedTrajectory Ω f x₀ x u ∧
      ∀ y : ℝ → E, IsDiscountedTrajectory Ω f x₀ y u → EqOn y x (Ici 0) := by
  let hcar : ∀ N : ℕ, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) 0 N (fun _ ↦ L_f) :=
    fun N ↦ caratheodory_autonomous hu hf_cont hL_f hf_lip hf_zero (Nat.cast_nonneg N)
  let sol : ℕ → ℝ → E := fun N ↦ (hcar N).forwardSol x₀
  have hcompat : ∀ {M N : ℕ}, M ≤ N → EqOn (sol N) (sol M) (Icc 0 (M : ℝ)) := fun hMN ↦
    (hcar _).eqOn_forwardSol_of_eq_add_intervalIntegral
      (((hcar _).continuousOn_forwardSol x₀).mono (Icc_subset_Icc_right (Nat.cast_le.mpr hMN)))
      (fun t ht ↦ (hcar _).forwardSol_eq_add_intervalIntegral x₀ t
        ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hMN)⟩)
  let x : ℝ → E := fun t ↦ sol (Nat.floor (max t 0) + 1) t
  have hx_eq : ∀ {N : ℕ} {t : ℝ}, 0 ≤ t → t < (N : ℝ) → x t = sol N t := fun {N t} ht0 htN ↦
    (hcompat (by rw [max_eq_left ht0]; exact (Nat.floor_lt ht0).mpr htN)
      ⟨ht0, by rw [max_eq_left ht0]; push_cast; exact (Nat.lt_floor_add_one t).le⟩).symm
  refine ⟨x, isDiscountedTrajectory_iff.mpr ⟨hu, ?_, fun T hT ↦ ?_⟩, fun y hy t ht ↦ ?_⟩
  · rw [hx_eq (N := 1) (t := 0) le_rfl (by norm_num)]; exact (hcar 1).forwardSol_initial x₀
  · set N : ℕ := Nat.floor T + 1
    have hTN : T < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one T
    have hsub : Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) (N : ℝ) := Icc_subset_Icc_right hTN.le
    have heq : EqOn x (sol N) (Icc 0 T) := fun t ht ↦ hx_eq ht.1 (ht.2.trans_lt hTN)
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    refine ⟨(((hcar N).absolutelyContinuousOnInterval_forwardSol x₀).mono
        (uIcc_of_le hT ▸ uIcc_of_le hN_nn ▸ hsub)).congr (uIcc_of_le hT ▸ heq.symm), ?_, ?_⟩
    · refine (((intervalIntegrable_iff_integrableOn_Icc_of_le hN_nn).mpr ((hcar N).integrableOn_comp
        ((hcar N).continuousOn_forwardSol x₀))).mono_set (uIcc_of_le hT ▸ uIcc_of_le hN_nn ▸
          hsub)).congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hT]
      exact Eventually.of_forall fun t ht ↦ by rw [heq (Ioc_subset_Icc_self ht)]
    · rw [ae_restrict_iff' measurableSet_Icc]
      have hne : ∀ a : ℝ, ∀ᵐ t : ℝ, t ≠ a := fun a ↦ by simp [ae_iff, measure_singleton]
      filter_upwards [hne 0, hne T, (ae_restrict_iff' measurableSet_Icc).mp
        ((hcar N).ae_hasDerivAt_forwardSol x₀)] with t ht0 htT hdt htm
      have hdt' : HasDerivAt (sol N) (f (x t) (u t)) t := by rw [heq htm]; exact hdt (hsub htm)
      exact hdt'.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds
        (lt_of_le_of_ne htm.1 ht0.symm) (lt_of_le_of_ne htm.2 htT)) fun s hs ↦
          heq (Ioo_subset_Icc_self hs))
  · set N : ℕ := Nat.floor t + 1
    have htN : t < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one t
    exact ((hcar N).eqOn_forwardSol_of_eq_add_intervalIntegral (hy.continuousOn (Nat.cast_nonneg _))
      (fun s hs ↦ hy.eq_add_intervalIntegral hs.1) ⟨mem_Ici.mp ht, htN.le⟩).trans
      (hx_eq (mem_Ici.mp ht) htN).symm

/-- **Infinite-horizon Grönwall separation bound**: two `IsDiscountedTrajectory` solutions driven
by the same control `u` separate at most exponentially at rate `L_f`. -/
theorem discountedTrajectory_gronwall_sub {Ω : Set U} {f : E → U → E}
    {x₀ y₀ : E} {x y : ℝ → E} {u : ℝ → U}
    (hx : IsDiscountedTrajectory Ω f x₀ x u) (hy : IsDiscountedTrajectory Ω f y₀ y u)
    {L_f : ℝ} (hL_f : 0 ≤ L_f)
    (hf_lip : ∀ a b : E, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - y t‖ ≤ Real.exp (L_f * t) * ‖x₀ - y₀‖ := by
  have hu_cont : ContinuousOn (fun s ↦ ‖x s - y s‖) (Icc 0 t) :=
    ((hx.continuousOn ht).sub (hy.continuousOn ht)).norm
  have hle : ∀ s ∈ Icc (0 : ℝ) t,
      ‖x s - y s‖ ≤ ‖x₀ - y₀‖ + ∫ τ in (0 : ℝ)..s, L_f * ‖x τ - y τ‖ := fun s hs ↦ by
    have hfx := hx.intervalIntegrable_dynamics hs.1; have hfy := hy.intervalIntegrable_dynamics hs.1
    have h3 : (∫ τ in (0 : ℝ)..s, ‖f (x τ) (u τ) - f (y τ) (u τ)‖) ≤
        ∫ τ in (0 : ℝ)..s, L_f * ‖x τ - y τ‖ :=
      intervalIntegral.integral_mono_on hs.1 (hfx.sub hfy).norm
        (((continuousOn_const (c := L_f)).mul (hu_cont.mono
          (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1)
        fun τ hτ ↦ hf_lip (x τ) (y τ) (u τ) (hx.isInfiniteHorizonControl.mem hτ.1)
    rw [show x s - y s = (x₀ - y₀) + ∫ τ in (0 : ℝ)..s, (f (x τ) (u τ) - f (y τ) (u τ)) by
      rw [hx.eq_add_intervalIntegral hs.1, hy.eq_add_intervalIntegral hs.1, add_sub_add_comm,
        intervalIntegral.integral_sub hfx hfy]]
    exact (norm_add_le _ _).trans (add_le_add_right
      ((intervalIntegral.norm_integral_le_integral_norm hs.1).trans h3) _)
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm, sub_zero] using
    ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hL_f)
      hle t ⟨ht, le_rfl⟩

/-- **Uniform drift displacement bound**: if `‖f y v‖ ≤ M_f` for all `y` and `v ∈ Ω`, then any
discounted trajectory starting at `x₀` satisfies `‖x t - x₀‖ ≤ M_f * t` for `0 ≤ t`. -/
theorem norm_discountedTrajectory_sub_initial_le {Ω : Set U} {f : E → U → E}
    {x₀ : E} {x : ℝ → E} {u : ℝ → U} (hx : IsDiscountedTrajectory Ω f x₀ x u)
    {M_f : ℝ} (hf_bdd : ∀ y : E, ∀ v ∈ Ω, ‖f y v‖ ≤ M_f) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - x₀‖ ≤ M_f * t := by
  rw [show x t - x₀ = ∫ s in (0 : ℝ)..t, f (x s) (u s) by rw [hx.eq_add_intervalIntegral ht]; abel]
  have hmono := intervalIntegral.integral_mono_on ht (hx.intervalIntegrable_dynamics ht).norm
    intervalIntegrable_const fun s hs ↦ hf_bdd (x s) (u s) (hx.isInfiniteHorizonControl.mem hs.1)
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm, sub_zero] using
    (intervalIntegral.norm_integral_le_integral_norm ht).trans hmono

end ExistenceAndStability

section CostAndValue

variable {E : Type u} {U : Type v}

/-- The **continuous-time infinite-horizon discounted cost** of `(x, u)` with running cost `L`
and discount rate `r`: `∫ t in Set.Ici 0, Real.exp (-r * t) * L (x t) (u t)`.

Unlike the discrete-time geometric series `Dynamics.discountedCost` in
`PaperLib.Optimization.DynamicProgramming.DiscreteBellman` (which sums
`β ^ n * c (x n) (u n)` along `PaperLib.Dynamics.stateRollout`), this functional integrates an
exponentially discounted running cost over `[0, ∞)` along a continuous-time trajectory-control
pair `(x, u)`. See `Optimization.continuousDiscountedCost_zeroOrderHold_eq` for the exact
zero-order-hold discretization bridge relating the two notions. -/
def continuousDiscountedCost (L : E → U → ℝ) (r : ℝ) (x : ℝ → E) (u : ℝ → U) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), Real.exp (-r * t) * L (x t) (u t)

/-- Definitional unfolding of `Optimization.continuousDiscountedCost`. -/
theorem continuousDiscountedCost_def (L : E → U → ℝ) (r : ℝ) (x : ℝ → E) (u : ℝ → U) :
    continuousDiscountedCost L r x u =
      ∫ t in Set.Ici (0 : ℝ), Real.exp (-r * t) * L (x t) (u t) := by
  rw [continuousDiscountedCost]

/-- Application form of `Optimization.continuousDiscountedCost`. -/
@[simp, grind =]
theorem continuousDiscountedCost_apply (L : E → U → ℝ) (r : ℝ) (x : ℝ → E) (u : ℝ → U) :
    continuousDiscountedCost L r x u =
      ∫ t in Set.Ici (0 : ℝ), Real.exp (-r * t) * L (x t) (u t) := by
  rw [continuousDiscountedCost_def]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `Optimization.continuousDiscountedCost`. -/
abbrev discountedCost (L : E → U → ℝ) (r : ℝ) (x : ℝ → E) (u : ℝ → U) : ℝ :=
  continuousDiscountedCost L r x u

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Optimization.continuousDiscountedCost_def`. -/
theorem discountedCost_def (L : E → U → ℝ) (r : ℝ) (x : ℝ → E) (u : ℝ → U) :
    discountedCost L r x u = ∫ t in Set.Ici (0 : ℝ), Real.exp (-r * t) * L (x t) (u t) :=
  continuousDiscountedCost_def L r x u

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Optimization.continuousDiscountedCost_apply`. -/
theorem discountedCost_apply (L : E → U → ℝ) (r : ℝ) (x : ℝ → E) (u : ℝ → U) :
    discountedCost L r x u = ∫ t in Set.Ici (0 : ℝ), Real.exp (-r * t) * L (x t) (u t) :=
  continuousDiscountedCost_apply L r x u

/-- **Zero-order-hold discretization bridge** between continuous-time
`Optimization.continuousDiscountedCost` and discrete-time `Dynamics.discountedCost`:
evaluating `continuousDiscountedCost` along the piecewise-constant zero-order-hold lift
`t ↦ (PaperLib.Dynamics.stateRollout (fun _ ↦ f) x₀ u ⌊t / h⌋₊, u ⌊t / h⌋₊)` of step size `h > 0`
equals `((1 - Real.exp (-r * h)) / r) * Dynamics.discountedCost f L (Real.exp (-r * h)) x₀ u`
for every discount rate `r > 0` and uniformly bounded stage cost `L`. -/
theorem continuousDiscountedCost_zeroOrderHold_eq {f : E → U → E} {L : E → U → ℝ}
    {r h M_L : ℝ} (hr : 0 < r) (hh : 0 < h) (hL_bdd : ∀ y : E, ∀ v : U, |L y v| ≤ M_L)
    (x₀ : E) (u : ℕ → U) :
    continuousDiscountedCost L r
      (fun t ↦ PaperLib.Dynamics.stateRollout (fun _ ↦ f) x₀ u ⌊t / h⌋₊)
      (fun t ↦ u ⌊t / h⌋₊) =
      ((1 - Real.exp (-r * h)) / r) *
        Dynamics.discountedCost f L (Real.exp (-r * h)) x₀ u := by
  let s : ℕ → Set ℝ := fun n ↦ Ico ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)
  let c : ℕ → ℝ := fun n ↦ L (PaperLib.Dynamics.stateRollout (fun _ ↦ f) x₀ u n) (u n)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-r * t) *
    L (PaperLib.Dynamics.stateRollout (fun _ ↦ f) x₀ u ⌊t / h⌋₊) (u ⌊t / h⌋₊)
  have hUnion : Ici (0 : ℝ) = ⋃ n : ℕ, s n := by
    ext t; simp only [mem_Ici, mem_iUnion, mem_Ico, s]
    refine ⟨fun ht ↦ ⟨⌊t / h⌋₊, ?_, ?_⟩, fun ⟨n, hn, _⟩ ↦
      (mul_nonneg (Nat.cast_nonneg n) hh.le).trans hn⟩
    · exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))
    · have hlt : t / h < ((⌊t / h⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one (t / h)
      exact (div_lt_iff₀ hh).mp hlt
  have hmeas : ∀ n : ℕ, MeasurableSet (s n) := fun _ ↦ measurableSet_Ico
  have hdisj : Pairwise (Disjoint on s) := fun m n hmn ↦ by
    refine disjoint_left.mpr fun t htm htn ↦ ?_
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : ((m + 1 : ℕ) : ℝ) * h ≤ (n : ℝ) * h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hh.le
      exact not_lt_of_ge (hle.trans htn.1) htm.2
    · have hle : ((n + 1 : ℕ) : ℝ) * h ≤ (m : ℝ) * h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgt) hh.le
      exact not_lt_of_ge (hle.trans htm.1) htn.2
  have hfloor : ∀ {n : ℕ} {t : ℝ}, t ∈ s n → ⌊t / h⌋₊ = n := fun {n t} ht ↦ by
    have hnn : 0 ≤ t / h := div_nonneg ((mul_nonneg (Nat.cast_nonneg n) hh.le).trans ht.1) hh.le
    rw [Nat.floor_eq_iff hnn]
    exact ⟨(le_div_iff₀ hh).mpr ht.1,
      by rw [← Nat.cast_succ]; exact (div_lt_iff₀ hh).mpr ht.2⟩
  have hcongr : ∀ n : ℕ, EqOn g (fun t ↦ Real.exp (-r * t) * c n) (s n) := fun n t ht ↦ by
    simp only [g, c, hfloor ht]
  have hexp_int : ∀ n : ℕ, (∫ t in s n, Real.exp (-r * t)) =
      ((1 - Real.exp (-r * h)) / r) * (Real.exp (-r * h)) ^ n := fun n ↦ by
    have hle : (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hh.le
    rw [show s n = Ico ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) from rfl,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      TauCeti.integral_exp_mul (neg_ne_zero.mpr hr.ne')]
    have h1 : Real.exp (-r * ((n : ℝ) * h)) = (Real.exp (-r * h)) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-r * (((n + 1 : ℕ) : ℝ) * h)) =
        (Real.exp (-r * h)) ^ n * Real.exp (-r * h) := by
      rw [show -r * (((n + 1 : ℕ) : ℝ) * h) = -r * ((n : ℝ) * h) + (-r * h) by push_cast; ring,
        Real.exp_add, h1]
    rw [h1, h2]; field_simp [hr.ne']; ring
  have hint_s : ∀ n : ℕ, IntegrableOn g (s n) := fun n ↦ by
    have hc_int : IntegrableOn (fun t ↦ Real.exp (-r * t) * c n) (s n) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
    exact hc_int.congr_fun (hcongr n).symm (hmeas n)
  have hpiece : ∀ n : ℕ, (∫ t in s n, g t) =
      ((1 - Real.exp (-r * h)) / r) * ((Real.exp (-r * h)) ^ n * c n) := fun n ↦ by
    rw [setIntegral_congr_fun (hmeas n) (hcongr n), integral_mul_const, hexp_int n]; ring
  have hnorm_le : ∀ n : ℕ, (∫ t in s n, ‖g t‖) ≤
      (M_L * ((1 - Real.exp (-r * h)) / r)) * (Real.exp (-r * h)) ^ n := fun n ↦ by
    have hnorm_eq : (∫ t in s n, ‖g t‖) =
        |c n| * (((1 - Real.exp (-r * h)) / r) * (Real.exp (-r * h)) ^ n) := by
      rw [setIntegral_congr_fun (hmeas n) fun t ht ↦ by
          rw [hcongr n ht, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)],
        integral_mul_const, hexp_int n, mul_comm]
    rw [hnorm_eq]
    have hfac_nn : 0 ≤ ((1 - Real.exp (-r * h)) / r) * (Real.exp (-r * h)) ^ n := by
      have h1 : Real.exp (-r * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr h1) hr.le) (pow_nonneg (Real.exp_pos _).le n)
    exact (mul_le_mul_of_nonneg_right (hL_bdd _ _) hfac_nn).trans_eq (by ring)
  have hβ0 : 0 ≤ Real.exp (-r * h) := (Real.exp_pos _).le
  have hβ1 : Real.exp (-r * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsum_norm : Summable fun n : ℕ ↦ ∫ t in s n, ‖g t‖ :=
    Summable.of_nonneg_of_le
      (fun n ↦ setIntegral_nonneg (hmeas n) fun _ _ ↦ norm_nonneg _) hnorm_le
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_left (M_L * ((1 - Real.exp (-r * h)) / r)))
  have hint_all : IntegrableOn g (⋃ n, s n) :=
    integrableOn_iUnion_of_summable_integral_norm hint_s hsum_norm
  rw [continuousDiscountedCost_apply]
  change (∫ t in Ici (0 : ℝ), g t) = _
  rw [hUnion, integral_iUnion hmeas hdisj hint_all]
  simp_rw [hpiece, tsum_mul_left, Dynamics.discountedCost_apply, c]

/-- The **infinite-horizon discounted value function** at initial state `x₀`. -/
def discountedValue [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
    (Ω : Set U) (f : E → U → E) (L : E → U → ℝ) (r : ℝ) (x₀ : E) : ℝ :=
  sInf { J : ℝ | ∃ x u, IsDiscountedTrajectory Ω f x₀ x u ∧ continuousDiscountedCost L r x u = J }

/-- Definitional unfolding of `Optimization.discountedValue`. -/
theorem discountedValue_def [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
    (Ω : Set U) (f : E → U → E) (L : E → U → ℝ) (r : ℝ) (x₀ : E) :
    discountedValue Ω f L r x₀ =
      sInf { J : ℝ |
        ∃ x u, IsDiscountedTrajectory Ω f x₀ x u ∧ continuousDiscountedCost L r x u = J } := by
  rw [discountedValue]

/-- Application form of `Optimization.discountedValue`. -/
@[simp, grind =]
theorem discountedValue_apply [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
    (Ω : Set U) (f : E → U → E) (L : E → U → ℝ) (r : ℝ) (x₀ : E) :
    discountedValue Ω f L r x₀ =
      sInf { J : ℝ |
        ∃ x u, IsDiscountedTrajectory Ω f x₀ x u ∧ continuousDiscountedCost L r x u = J } := by
  rw [discountedValue_def]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]

/-- Integrability on `[0, ∞)` of `t ↦ e^{-rt} L(x(t), u(t))` along any trajectory. -/
theorem integrableOn_exp_mul_runningCost {Ω : Set U} {f : E → U → E} {L : E → U → ℝ}
    {r M_L : ℝ} (hr : 0 < r) (hL_cont : Continuous (Function.uncurry L))
    (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L)
    {x₀ : E} {x : ℝ → E} {u : ℝ → U} (hx : IsDiscountedTrajectory Ω f x₀ x u) :
    IntegrableOn (fun t ↦ Real.exp (-r * t) * L (x t) (u t)) (Ici 0) := by
  have hsm : AEStronglyMeasurable (fun t ↦ L (x t) (u t)) (volume.restrict (Ici 0)) := by
    rw [show Ici (0 : ℝ) = ⋃ n : ℕ, Icc (0 : ℝ) (n : ℝ) from by ext t; simp [exists_nat_ge],
      aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ hL_cont.comp_aestronglyMeasurable₂
      ((hx.continuousOn (Nat.cast_nonneg n)).aestronglyMeasurable measurableSet_Icc)
      (hx.isInfiniteHorizonControl.aestronglyMeasurable (Nat.cast_nonneg n))
  refine (((integrableOn_Ici_iff_integrableOn_Ioi).mpr ((integrableOn_exp_mul_Ioi
    (neg_lt_zero.mpr hr) 0).const_mul M_L)).mono' (((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable).mul hsm) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hL_bdd _ _ (hx.isInfiniteHorizonControl.mem ht))
    (Real.exp_pos _).le

/-- Interval integrability on `[0, t]` (`0 ≤ t`) of `s ↦ e^{-rs} L(x(s), u(s))`. -/
theorem intervalIntegrable_exp_mul_runningCost {Ω : Set U} {f : E → U → E} {L : E → U → ℝ}
    {r M_L t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hL_cont : Continuous (Function.uncurry L))
    (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L)
    {x₀ : E} {x : ℝ → E} {u : ℝ → U} (hx : IsDiscountedTrajectory Ω f x₀ x u) :
    IntervalIntegrable (fun s ↦ Real.exp (-r * s) * L (x s) (u s)) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    ((integrableOn_exp_mul_runningCost hr hL_cont hL_bdd hx).mono_set
      (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))

/-- Tail bound: for `T ≥ 0`, `|∫ t in Ici T, e^{-rt} L(x(t), u(t))| ≤ (M_L / r) e^{-r T}`. -/
theorem abs_discountedCost_tail_le {Ω : Set U} {f : E → U → E} {L : E → U → ℝ}
    {r M_L T : ℝ} (hr : 0 < r) (hL_cont : Continuous (Function.uncurry L))
    (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L)
    {x₀ : E} {x : ℝ → E} {u : ℝ → U} (hx : IsDiscountedTrajectory Ω f x₀ x u) (hT : 0 ≤ T) :
    |∫ t in Ici T, Real.exp (-r * t) * L (x t) (u t)| ≤ (M_L / r) * Real.exp (-r * T) := by
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    ((integrableOn_exp_mul_runningCost hr hL_cont hL_bdd hx).mono_set
      (Ici_subset_Ici.mpr hT)).norm ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) T).const_mul M_L))
    measurableSet_Ici fun t ht ↦ ?_).trans_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hL_bdd _ _ (hx.isInfiniteHorizonControl.mem (hT.trans ht))) (Real.exp_pos _).le
  · rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hr) T]; field_simp [hr.ne']

/-- Uniform discounted cost bound `|continuousDiscountedCost L r x u| ≤ M_L / r`. -/
theorem abs_discountedCost_le {Ω : Set U} {f : E → U → E} {L : E → U → ℝ}
    {r M_L : ℝ} (hr : 0 < r) (hL_cont : Continuous (Function.uncurry L))
    (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L)
    {x₀ : E} {x : ℝ → E} {u : ℝ → U} (hx : IsDiscountedTrajectory Ω f x₀ x u) :
    |continuousDiscountedCost L r x u| ≤ M_L / r := by
  simpa using abs_discountedCost_tail_le hr hL_cont hL_bdd hx le_rfl

/-- Discounted cost Bellman splitting identity at horizon `t ≥ 0`. -/
theorem discountedCost_eq_add_tail {Ω : Set U} {f : E → U → E} {L : E → U → ℝ}
    {r M_L t : ℝ} (hr : 0 < r) (hL_cont : Continuous (Function.uncurry L))
    (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L)
    {x₀ : E} {x : ℝ → E} {u : ℝ → U} (hx : IsDiscountedTrajectory Ω f x₀ x u) (ht : 0 ≤ t) :
    continuousDiscountedCost L r x u =
      (∫ s in (0 : ℝ)..t, Real.exp (-r * s) * L (x s) (u s)) +
        Real.exp (-r * t) *
          continuousDiscountedCost L r (fun τ ↦ x (t + τ)) (fun τ ↦ u (t + τ)) := by
  have hint0 := integrableOn_exp_mul_runningCost hr hL_cont hL_bdd hx
  have hsplit := intervalIntegral.integral_Ici_sub_Ici' hint0
    (hint0.mono_set (Ici_subset_Ici.mpr ht))
  have him : (fun τ : ℝ ↦ t + τ) '' Ioi 0 = Ioi t :=
    ext fun s ↦ ⟨by rintro ⟨τ, hτ, rfl⟩; exact lt_add_of_pos_right t (mem_Ioi.mp hτ),
      fun hs ↦ ⟨s - t, sub_pos.mpr (mem_Ioi.mp hs), by ring⟩⟩
  have hshift : (∫ s in Ici t, Real.exp (-r * s) * L (x s) (u s)) =
      Real.exp (-r * t) *
        continuousDiscountedCost L r (fun τ ↦ x (t + τ)) (fun τ ↦ u (t + τ)) := by
    rw [continuousDiscountedCost_apply, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
      ← him, (measurePreserving_add_left (volume : Measure ℝ) t).setIntegral_image_emb
        (measurableEmbedding_addLeft t), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by rw [mul_add, Real.exp_add]; ring
  rw [continuousDiscountedCost_apply]; linarith

/-- Lower boundedness of the trajectory-cost set defining `discountedValue`. -/
theorem discountedValue_bddBelow {Ω : Set U} (f : E → U → E) {L : E → U → ℝ}
    {r M_L : ℝ} (hr : 0 < r) (hL_cont : Continuous (Function.uncurry L))
    (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L) (x₀ : E) :
    BddBelow { J : ℝ |
      ∃ x u, IsDiscountedTrajectory Ω f x₀ x u ∧ continuousDiscountedCost L r x u = J } :=
  ⟨-(M_L / r), fun _ ⟨_, _, hx, hJ⟩ ↦
    hJ ▸ (abs_le.mp (abs_discountedCost_le hr hL_cont hL_bdd hx)).1⟩

/-- Any admissible trajectory upper-bounds `discountedValue`. -/
theorem discountedValue_le_of_isDiscountedTrajectory {Ω : Set U} {f : E → U → E} {L : E → U → ℝ}
    {r M_L : ℝ} (hr : 0 < r) (hL_cont : Continuous (Function.uncurry L))
    (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L)
    {x₀ : E} {x : ℝ → E} {u : ℝ → U} (hx : IsDiscountedTrajectory Ω f x₀ x u) :
    discountedValue Ω f L r x₀ ≤ continuousDiscountedCost L r x u :=
  discountedValue_apply Ω f L r x₀ ▸
    csInf_le (discountedValue_bddBelow f hr hL_cont hL_bdd x₀) ⟨x, u, hx, rfl⟩

/-- Uniform bound `|discountedValue Ω f L r x₀| ≤ M_L / r` when `Ω` is nonempty. -/
theorem abs_discountedValue_le [CompleteSpace E] {Ω : Set U} (hΩ : Ω.Nonempty)
    {f : E → U → E} {L : E → U → ℝ} {r L_f M_f M_L : ℝ} (hr : 0 < r)
    (hf_cont : Continuous (Function.uncurry f)) (hL_cont : Continuous (Function.uncurry L))
    (hL_f : 0 ≤ L_f) (hf_lip : ∀ a b : E, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f) (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L) (x₀ : E) :
    |discountedValue Ω f L r x₀| ≤ M_L / r := by
  rcases id hΩ with ⟨u₀, hu₀⟩
  obtain ⟨x, hx, _⟩ := existsUnique_discountedTrajectory (IsInfiniteHorizonControl.const Ω hu₀)
    hf_cont hL_f hf_lip hf_zero x₀
  rw [discountedValue_apply, abs_le]
  exact ⟨le_csInf ⟨_, x, _, hx, rfl⟩ fun _ ⟨_, _, hx', hJ⟩ ↦
      hJ ▸ (abs_le.mp (abs_discountedCost_le hr hL_cont hL_bdd hx')).1,
    (csInf_le (discountedValue_bddBelow f hr hL_cont hL_bdd x₀) ⟨x, _, hx, rfl⟩).trans
      (abs_le.mp (abs_discountedCost_le hr hL_cont hL_bdd hx)).2⟩

private lemma dpp_set_bddBelow [CompleteSpace E] {Ω : Set U} (hΩ : Ω.Nonempty)
    {f : E → U → E} {L : E → U → ℝ} {r L_f M_f M_L t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hf_cont : Continuous (Function.uncurry f)) (hL_cont : Continuous (Function.uncurry L))
    (hL_f : 0 ≤ L_f) (hf_lip : ∀ a b : E, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f) (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L) (x₀ : E) :
    BddBelow { c : ℝ | ∃ x u, IsDiscountedTrajectory Ω f x₀ x u ∧
      c = (∫ s in (0 : ℝ)..t, Real.exp (-r * s) * L (x s) (u s)) +
        Real.exp (-r * t) * discountedValue Ω f L r (x t) } := by
  refine ⟨-(M_L / r + M_L / r), ?_⟩; rintro c ⟨x, u, hx, rfl⟩; rcases id hΩ with ⟨u₀, hu₀⟩
  have hM_nn : 0 ≤ M_L := (abs_nonneg _).trans (hL_bdd 0 u₀ hu₀)
  have hint_bd : |∫ s in (0 : ℝ)..t, Real.exp (-r * s) * L (x s) (u s)| ≤ M_L / r := by
    refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    refine (intervalIntegral.integral_mono_on ht (intervalIntegrable_exp_mul_runningCost hr ht
      hL_cont hL_bdd hx).norm (((continuous_const (y := M_L)).mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t) fun s hs ↦ ?_).trans
      (integral_const_mul_exp_le hM_nn hr)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hL_bdd _ _ (hx.isInfiniteHorizonControl.mem hs.1))
      (Real.exp_pos _).le
  have hV_bd := abs_discountedValue_le hΩ hr hf_cont hL_cont hL_f hf_lip hf_zero hL_bdd (x t)
  have hV_mul : |Real.exp (-r * t) * discountedValue Ω f L r (x t)| ≤ M_L / r := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) hV_bd (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  linarith [(abs_le.mp hint_bd).1, (abs_le.mp hV_mul).1]

/-- **Dynamic Programming Principle (Bellman optimality principle)** for `discountedValue`. -/
theorem discountedValue_eq_dpp [CompleteSpace E] {Ω : Set U} (hΩ : Ω.Nonempty)
    {f : E → U → E} {L : E → U → ℝ} {r L_f M_f M_L t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hf_cont : Continuous (Function.uncurry f)) (hL_cont : Continuous (Function.uncurry L))
    (hL_f : 0 ≤ L_f) (hf_lip : ∀ a b : E, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f) (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L) (x₀ : E) :
    discountedValue Ω f L r x₀ =
      sInf { c : ℝ | ∃ x u, IsDiscountedTrajectory Ω f x₀ x u ∧
        c = (∫ s in (0 : ℝ)..t, Real.exp (-r * s) * L (x s) (u s)) +
          Real.exp (-r * t) * discountedValue Ω f L r (x t) } := by
  rcases id hΩ with ⟨u₀, hu₀⟩
  obtain ⟨x_ref, hx_ref, _⟩ := existsUnique_discountedTrajectory
    (IsInfiniteHorizonControl.const Ω hu₀) hf_cont hL_f hf_lip hf_zero x₀
  have hS_bdd := dpp_set_bddBelow hΩ hr ht hf_cont hL_cont hL_f hf_lip hf_zero hL_bdd x₀
  refine le_antisymm (le_csInf ⟨_, x_ref, _, hx_ref, rfl⟩ fun c ⟨x, u, hx, hc⟩ ↦ ?_) ?_
  · subst hc; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x_t, hx_t, _⟩ := existsUnique_discountedTrajectory
      (IsInfiniteHorizonControl.const Ω hu₀) hf_cont hL_f hf_lip hf_zero (x t)
    obtain ⟨_, ⟨x₂, u₂, hx₂, rfl⟩, hJ₂_lt⟩ := exists_lt_of_csInf_lt
      (⟨continuousDiscountedCost L r x_t _, x_t, _, hx_t, rfl⟩ : { J : ℝ | ∃ x' u',
        IsDiscountedTrajectory Ω f (x t) x' u' ∧ continuousDiscountedCost L r x' u' = J }.Nonempty)
      (b := discountedValue Ω f L r (x t) + ε) (by rw [← discountedValue_apply]; linarith)
    have hV_le := discountedValue_le_of_isDiscountedTrajectory hr hL_cont hL_bdd (hx.concat ht hx₂)
    have hcost_split := discountedCost_eq_add_tail hr hL_cont hL_bdd (hx.concat ht hx₂) ht
    have hint_eq : (∫ s in (0 : ℝ)..t, Real.exp (-r * s) *
        L (if s ≤ t then x s else x₂ (s - t)) (if s < t then u s else u₂ (s - t))) =
        ∫ s in (0 : ℝ)..t, Real.exp (-r * s) * L (x s) (u s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ s : ℝ, s ≠ t by simp [ae_iff, measure_singleton]] with s hs hsi
      have hlt : s < t := lt_of_le_of_ne (uIoc_of_le ht ▸ hsi).2 hs; simp [hlt, hlt.le]
    have htail_eq :
        continuousDiscountedCost L r (fun τ ↦ if t + τ ≤ t then x (t + τ) else x₂ (t + τ - t))
          (fun τ ↦ if t + τ < t then u (t + τ) else u₂ (t + τ - t)) =
          continuousDiscountedCost L r x₂ u₂ := by
      rw [continuousDiscountedCost_apply, continuousDiscountedCost_apply,
        integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      have hτp := mem_Ioi.mp hτ
      simp [show ¬ (t + τ ≤ t) by linarith, show ¬ (t + τ < t) by linarith]
    rw [hint_eq, htail_eq] at hcost_split
    have hmul := mul_le_mul_of_nonneg_left hJ₂_lt.le (Real.exp_pos (-r * t)).le
    rw [mul_add] at hmul
    have hε_le : Real.exp (-r * t) * ε ≤ ε :=
      mul_le_of_le_one_left hε.le (Real.exp_le_one_iff.mpr (by nlinarith))
    linarith
  · rw [discountedValue_apply]
    refine le_csInf ⟨continuousDiscountedCost L r x_ref _, x_ref, _, hx_ref, rfl⟩
      fun J ⟨x, u, hx, _⟩ ↦ ?_
    have hS_le := csInf_le hS_bdd ⟨x, u, hx, rfl⟩
    have hV_tail := discountedValue_le_of_isDiscountedTrajectory hr hL_cont hL_bdd (hx.shift ht)
    have hsplit := discountedCost_eq_add_tail hr hL_cont hL_bdd hx ht
    have hmul := mul_le_mul_of_nonneg_left hV_tail (Real.exp_pos (-r * t)).le; linarith

/-- Pointwise DPP inequality along any single admissible trajectory at horizon `t ≥ 0`. -/
theorem discountedValue_le_add_discountedValue [CompleteSpace E] {Ω : Set U} (hΩ : Ω.Nonempty)
    {f : E → U → E} {L : E → U → ℝ} {r L_f M_f M_L t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hf_cont : Continuous (Function.uncurry f)) (hL_cont : Continuous (Function.uncurry L))
    (hL_f : 0 ≤ L_f) (hf_lip : ∀ a b : E, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f) (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L)
    {x₀ : E} {x : ℝ → E} {u : ℝ → U} (hx : IsDiscountedTrajectory Ω f x₀ x u) :
    discountedValue Ω f L r x₀ ≤
      (∫ s in (0 : ℝ)..t, Real.exp (-r * s) * L (x s) (u s)) +
        Real.exp (-r * t) * discountedValue Ω f L r (x t) := by
  rw [discountedValue_eq_dpp hΩ hr ht hf_cont hL_cont hL_f hf_lip hf_zero hL_bdd x₀]
  exact csInf_le (dpp_set_bddBelow hΩ hr ht hf_cont hL_cont hL_f hf_lip hf_zero hL_bdd x₀)
    ⟨x, u, hx, rfl⟩

private lemma discountedValue_sub_le_of_traj_bound [CompleteSpace E] {Ω : Set U} (hΩ : Ω.Nonempty)
    {f : E → U → E} {L : E → U → ℝ} {r L_f M_f M_L : ℝ} (hr : 0 < r)
    (hf_cont : Continuous (Function.uncurry f)) (hL_cont : Continuous (Function.uncurry L))
    (hL_f : 0 ≤ L_f) (hf_lip : ∀ a b : E, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f) (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L)
    {a b : E} {B : ℝ} (hB : ∀ x u, IsDiscountedTrajectory Ω f b x u →
      ∃ y, IsDiscountedTrajectory Ω f a y u ∧
        continuousDiscountedCost L r y u - continuousDiscountedCost L r x u ≤ B) :
    discountedValue Ω f L r a - discountedValue Ω f L r b ≤ B := by
  rcases id hΩ with ⟨u₀, hu₀⟩
  obtain ⟨x_ref, hx_ref, _⟩ := existsUnique_discountedTrajectory
    (IsInfiniteHorizonControl.const Ω hu₀) hf_cont hL_f hf_lip hf_zero b
  have hbd : discountedValue Ω f L r a - B ≤ discountedValue Ω f L r b := by
    rw [discountedValue_apply (x₀ := b)]
    refine le_csInf ⟨_, x_ref, _, hx_ref, rfl⟩ fun _ ⟨x, u, hx, hJ⟩ ↦ ?_
    obtain ⟨y, hy, hcost⟩ := hB x u hx
    linarith [discountedValue_le_of_isDiscountedTrajectory hr hL_cont hL_bdd hy]
  linarith

private lemma discounted_integrand_sub_le [CompleteSpace E] {Ω : Set U} {f : E → U → E}
    {L : E → U → ℝ} {r L_f C_L : ℝ} (hL_f : 0 ≤ L_f) (hC_L : 0 ≤ C_L)
    (hf_lip : ∀ a b : E, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hL_lip : ∀ a b : E, ∀ v ∈ Ω, |L a v - L b v| ≤ C_L * ‖a - b‖)
    {a b : E} {x y : ℝ → E} {u : ℝ → U}
    (hy : IsDiscountedTrajectory Ω f a y u) (hx : IsDiscountedTrajectory Ω f b x u)
    {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-r * s) * L (y s) (u s) - Real.exp (-r * s) * L (x s) (u s) ≤
      C_L * ‖a - b‖ * Real.exp (-r * s) * Real.exp (L_f * s) := by
  have hgron := discountedTrajectory_gronwall_sub hy hx hL_f hf_lip hs
  have hL_d := (abs_le.mp (hL_lip (y s) (x s) (u s) (hx.isInfiniteHorizonControl.mem hs))).2
  have h1 : L (y s) (u s) - L (x s) (u s) ≤ C_L * ‖a - b‖ * Real.exp (L_f * s) :=
    hL_d.trans ((mul_le_mul_of_nonneg_left hgron hC_L).trans_eq (by ring))
  rw [← mul_sub]; exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)

/-- **Global uniform continuity of the discounted value function** for any discount rate `r > 0`
and arbitrary Lipschitz rate `L_f ≥ 0` (via finite-horizon truncation at `T` and Grönwall). -/
theorem uniformContinuous_discountedValue [CompleteSpace E] {Ω : Set U} (hΩ : Ω.Nonempty)
    {f : E → U → E} {L : E → U → ℝ} {r L_f M_f C_L M_L : ℝ} (hr : 0 < r)
    (hf_cont : Continuous (Function.uncurry f)) (hL_cont : Continuous (Function.uncurry L))
    (hL_f : 0 ≤ L_f) (hf_lip : ∀ a b : E, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f) (hC_L : 0 ≤ C_L)
    (hL_lip : ∀ a b : E, ∀ v ∈ Ω, |L a v - L b v| ≤ C_L * ‖a - b‖)
    (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L) :
    UniformContinuous (discountedValue Ω f L r) := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  have htail_tend : Tendsto (fun T : ℝ ↦ 2 * ((M_L / r) * Real.exp (-r * T))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hr) tendsto_id))).const_mul 2
  obtain ⟨T, hT_lt, hT_nn⟩ := ((htail_tend.eventually (Iio_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop (0 : ℝ))).exists
  let K : ℝ := (C_L * Real.exp (L_f * T)) / r + 1; have hK_pos : 0 < K := by positivity
  have hhalf : ∀ a b : E, discountedValue Ω f L r a - discountedValue Ω f L r b ≤
      2 * ((M_L / r) * Real.exp (-r * T)) + K * ‖a - b‖ := fun a b ↦
    discountedValue_sub_le_of_traj_bound hΩ hr hf_cont hL_cont hL_f hf_lip hf_zero hL_bdd
      fun x u hx ↦ by
      obtain ⟨y, hy, _⟩ := existsUnique_discountedTrajectory hx.isInfiniteHorizonControl hf_cont
        hL_f hf_lip hf_zero a
      have hy_s := discountedCost_eq_add_tail hr hL_cont hL_bdd hy hT_nn
      have hx_s := discountedCost_eq_add_tail hr hL_cont hL_bdd hx hT_nn
      have htail : Real.exp (-r * T) * continuousDiscountedCost L r (fun τ ↦ y (T + τ))
            (fun τ ↦ u (T + τ)) -
          Real.exp (-r * T) * continuousDiscountedCost L r (fun τ ↦ x (T + τ))
            (fun τ ↦ u (T + τ)) ≤ 2 * ((M_L / r) * Real.exp (-r * T)) := by
        nlinarith [(abs_le.mp (abs_discountedCost_le hr hL_cont hL_bdd (hy.shift hT_nn))).2,
          (abs_le.mp (abs_discountedCost_le hr hL_cont hL_bdd (hx.shift hT_nn))).1,
          Real.exp_pos (-r * T)]
      have hint_y := intervalIntegrable_exp_mul_runningCost hr hT_nn hL_cont hL_bdd hy
      have hint_x := intervalIntegrable_exp_mul_runningCost hr hT_nn hL_cont hL_bdd hx
      let D : ℝ := C_L * Real.exp (L_f * T) * ‖a - b‖
      have hhead : (∫ s in (0 : ℝ)..T, Real.exp (-r * s) * L (y s) (u s)) -
          (∫ s in (0 : ℝ)..T, Real.exp (-r * s) * L (x s) (u s)) ≤
            ((C_L * Real.exp (L_f * T)) / r) * ‖a - b‖ := by
        rw [← intervalIntegral.integral_sub hint_y hint_x]
        refine (intervalIntegral.integral_mono_on hT_nn (hint_y.sub hint_x)
          (((continuous_const (y := D)).mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 T) fun s hs ↦ ?_).trans
          ((integral_const_mul_exp_le (by positivity) hr).trans_eq (by ring))
        have hexp_s : Real.exp (L_f * s) ≤ Real.exp (L_f * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL_f)
        calc Real.exp (-r * s) * L (y s) (u s) - Real.exp (-r * s) * L (x s) (u s)
            ≤ C_L * ‖a - b‖ * Real.exp (-r * s) * Real.exp (L_f * s) :=
              discounted_integrand_sub_le hL_f hC_L hf_lip hL_lip hy hx hs.1
          _ ≤ C_L * ‖a - b‖ * Real.exp (-r * s) * Real.exp (L_f * T) :=
              mul_le_mul_of_nonneg_left hexp_s (by positivity)
          _ = D * Real.exp (-r * s) := by dsimp [D]; ring
      have hK_le : ((C_L * Real.exp (L_f * T)) / r) * ‖a - b‖ ≤ K * ‖a - b‖ := by
        dsimp only [K]; nlinarith [norm_nonneg (a - b)]
      exact ⟨y, hy, by linarith⟩
  refine ⟨(ε / 2) / K, div_pos (half_pos hε) hK_pos, fun {x₀ y₀} hxy ↦ ?_⟩
  have h1 := hhalf x₀ y₀; have h2 := hhalf y₀ x₀; rw [norm_sub_rev] at h2
  have hKn : K * ‖x₀ - y₀‖ < ε / 2 := (mul_lt_mul_of_pos_left (dist_eq_norm x₀ y₀ ▸ hxy)
    hK_pos).trans_eq (mul_div_cancel₀ _ hK_pos.ne')
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Global Lipschitz regularity of the discounted value function** when `L_f < r`. -/
theorem lipschitz_discountedValue_of_gt [CompleteSpace E] {Ω : Set U} (hΩ : Ω.Nonempty)
    {f : E → U → E} {L : E → U → ℝ} {r L_f M_f C_L M_L : ℝ} (hL_f : 0 ≤ L_f) (hLr : L_f < r)
    (hf_cont : Continuous (Function.uncurry f)) (hL_cont : Continuous (Function.uncurry L))
    (hf_lip : ∀ a b : E, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f)
    (hC_L : 0 ≤ C_L) (hL_lip : ∀ a b : E, ∀ v ∈ Ω, |L a v - L b v| ≤ C_L * ‖a - b‖)
    (hL_bdd : ∀ y : E, ∀ v ∈ Ω, |L y v| ≤ M_L) (x₀ y₀ : E) :
    |discountedValue Ω f L r x₀ - discountedValue Ω f L r y₀| ≤
      (C_L / (r - L_f)) * ‖x₀ - y₀‖ := by
  have hr : 0 < r := hL_f.trans_lt hLr; have hgap : 0 < r - L_f := sub_pos.mpr hLr
  have hhalf : ∀ a b : E, discountedValue Ω f L r a - discountedValue Ω f L r b ≤
      (C_L / (r - L_f)) * ‖a - b‖ := fun a b ↦
    discountedValue_sub_le_of_traj_bound hΩ hr hf_cont hL_cont hL_f hf_lip hf_zero hL_bdd
      fun x u hx ↦ by
      obtain ⟨y, hy, _⟩ := existsUnique_discountedTrajectory hx.isInfiniteHorizonControl hf_cont
        hL_f hf_lip hf_zero a
      have hint_y := integrableOn_exp_mul_runningCost hr hL_cont hL_bdd hy
      have hint_x := integrableOn_exp_mul_runningCost hr hL_cont hL_bdd hx
      refine ⟨y, hy, ?_⟩
      rw [continuousDiscountedCost_apply, continuousDiscountedCost_apply,
        ← integral_sub hint_y hint_x]
      refine (setIntegral_mono_on (hint_y.sub hint_x) ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hgap) 0).const_mul (C_L * ‖a - b‖)))
        measurableSet_Ici fun t ht ↦ ?_).trans_eq ?_
      · have hexp : Real.exp (-r * t) * Real.exp (L_f * t) = Real.exp (-(r - L_f) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have hsub := discounted_integrand_sub_le (r := r) hL_f hC_L hf_lip hL_lip hy hx
          (mem_Ici.mp ht)
        rw [mul_assoc (C_L * ‖a - b‖), hexp] at hsub
        exact hsub
      · rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
          integral_exp_mul_Ioi (neg_lt_zero.mpr hgap) 0, mul_zero, Real.exp_zero]
        field_simp [hgap.ne']
  have h1 := hhalf x₀ y₀; have h2 := hhalf y₀ x₀; rw [norm_sub_rev] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CostAndValue

end Optimization
