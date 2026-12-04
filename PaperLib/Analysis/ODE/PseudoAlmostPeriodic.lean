/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AlmostPeriodic.Bohr
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Pseudo Almost Periodic Functions, Banach Completeness, Algebra, and Composition

This module develops the theory of **pseudo almost periodic functions** (`PAP(ℝ, E)`) and
**uniform pseudo almost periodic functions** (`PAP_U(ℝ × Ω; F)`) on the real line into normed
spaces, following Chuanyi Zhang (*Almost Periodic Type Functions and Ergodicity*, Springer, 2003)
and Cieutat–Fatajou–N'Guérékata (*Applicable Analysis* 89, 2010), building on
`ODE.IsBohrAlmostPeriodic` and its vector-space/translation closure from
`PaperLib.Analysis.AlmostPeriodic.Bohr`.

## Main declarations

* `ODE.IsErgodicPerturbation`, `ODE.isErgodicPerturbation_def`, `ODE.isErgodicPerturbation_iff`,
  `ODE.isErgodicPerturbation_zero`, `ODE.tendsto_ergodicMean_zero_of_bound`,
  `ODE.isErgodicPerturbation_of_tendsto_cocompact`,
  `ODE.isErgodicPerturbation_of_tendsto_atTop_atBot`: continuous bounded functions `h : ℝ → E`
  with vanishing ergodic mean `(2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖ → 0` as `T → ∞`.
* `ODE.IsPseudoAlmostPeriodic`, `ODE.isPseudoAlmostPeriodic_def`, `ODE.isPseudoAlmostPeriodic_iff`,
  `ODE.isPseudoAlmostPeriodic_const`, `ODE.IsBohrAlmostPeriodic.isPseudoAlmostPeriodic`,
  `ODE.IsErgodicPerturbation.isPseudoAlmostPeriodic`, `ODE.IsBohrAlmostPeriodic.comp_sub_right`,
  `ODE.IsBohrAlmostPeriodic.comp_neg`, `ODE.IsErgodicPerturbation.comp_neg`,
  `ODE.IsPseudoAlmostPeriodic.comp_neg`:
  decomposition `f = g + h` into a Bohr almost periodic part `g` and an ergodic perturbation `h`,
  with vector-space, translation, and time-reflection invariance.
* `ODE.IsBohrAlmostPeriodic.norm_le_norm_add_ergodic`,
  `ODE.IsPseudoAlmostPeriodic.unique_decomposition`,
  `ODE.isBohrAlmostPeriodic_of_tendstoUniformly`, `ODE.isErgodicPerturbation_of_tendstoUniformly`,
  `ODE.isPseudoAlmostPeriodic_of_tendstoUniformly`: uniqueness of decomposition and completeness
  under uniform limits.
* `ODE.IsPseudoAlmostPeriodic.smul_fun`, `ODE.IsPseudoAlmostPeriodic.mul`,
  `ODE.le_bohr_of_le_add_ergodic`, `ODE.IsPseudoAlmostPeriodic.inv_of_pos_inf`,
  `ODE.IsPseudoAlmostPeriodic.div_of_pos_inf`: algebraic, order-bound persistence, and quotient
  closure.
* `ODE.IsUniformPseudoAlmostPeriodic`, `ODE.isUniformPseudoAlmostPeriodic_def`,
  `ODE.isUniformPseudoAlmostPeriodic_iff`,
  `ODE.IsUniformPseudoAlmostPeriodic.comp_pseudoAlmostPeriodic`,
  `ODE.IsPseudoAlmostPeriodic.comp_sub_delay`: Nemytskii and delay composition theorems.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace ODE

/-! ### Definitions and Basic API -/

section Definitions

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A function `h : ℝ → E` is an **ergodic perturbation** (`PAP_0(ℝ, E)`) if it is continuous,
has bounded range, and satisfies `(2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖ → 0` as `T → +∞`. -/
def IsErgodicPerturbation (h : ℝ → E) : Prop :=
  Continuous h ∧ Bornology.IsBounded (range h) ∧
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖) atTop (𝓝 0)

/-- Definitional unfolding of `ODE.IsErgodicPerturbation`. -/
theorem isErgodicPerturbation_def (h : ℝ → E) :
    IsErgodicPerturbation h = (Continuous h ∧ Bornology.IsBounded (range h) ∧
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖) atTop (𝓝 0)) := by rfl

/-- Characterization of `ODE.IsErgodicPerturbation`. -/
@[grind =] theorem isErgodicPerturbation_iff {h : ℝ → E} :
    IsErgodicPerturbation h ↔ Continuous h ∧ Bornology.IsBounded (range h) ∧
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖) atTop (𝓝 0) := by rfl

/-- A function `f : ℝ → E` is **pseudo almost periodic** (`PAP(ℝ, E)`) if `f = g + h` for a Bohr
almost periodic function `g` and an ergodic perturbation `h`. -/
def IsPseudoAlmostPeriodic (f : ℝ → E) : Prop :=
  ∃ g h : ℝ → E, IsBohrAlmostPeriodic g ∧ IsErgodicPerturbation h ∧ f = g + h

/-- Definitional unfolding of `ODE.IsPseudoAlmostPeriodic`. -/
theorem isPseudoAlmostPeriodic_def (f : ℝ → E) :
    IsPseudoAlmostPeriodic f =
      (∃ g h : ℝ → E, IsBohrAlmostPeriodic g ∧ IsErgodicPerturbation h ∧ f = g + h) := by rfl

/-- Characterization of `ODE.IsPseudoAlmostPeriodic`. -/
@[grind =] theorem isPseudoAlmostPeriodic_iff {f : ℝ → E} :
    IsPseudoAlmostPeriodic f ↔
      ∃ g h : ℝ → E, IsBohrAlmostPeriodic g ∧ IsErgodicPerturbation h ∧ f = g + h := by rfl

/-- A parameter-dependent map `f : ℝ → E → F` is **uniformly pseudo almost periodic** on `Ω`
(`PAP_U(ℝ × Ω; F)`) if `uncurry f` is continuous on `ℝ × Ω`, `t ↦ f t x` is pseudo almost
periodic for every `x ∈ Ω`, and `x ↦ f t x` is uniformly continuous on every compact `K ⊆ Ω`
uniformly in `t ∈ ℝ`. -/
def IsUniformPseudoAlmostPeriodic (f : ℝ → E → F) (Ω : Set E) : Prop :=
  ContinuousOn (Function.uncurry f) (univ ×ˢ Ω) ∧
    (∀ x ∈ Ω, IsPseudoAlmostPeriodic (fun t ↦ f t x)) ∧
    ∀ K ⊆ Ω, IsCompact K → ∀ ε > 0, ∃ δ > 0,
      ∀ t : ℝ, ∀ x₁ ∈ K, ∀ x₂ ∈ K, ‖x₁ - x₂‖ ≤ δ → ‖f t x₁ - f t x₂‖ ≤ ε

/-- Definitional unfolding of `ODE.IsUniformPseudoAlmostPeriodic`. -/
theorem isUniformPseudoAlmostPeriodic_def (f : ℝ → E → F) (Ω : Set E) :
    IsUniformPseudoAlmostPeriodic f Ω =
      (ContinuousOn (Function.uncurry f) (univ ×ˢ Ω) ∧
        (∀ x ∈ Ω, IsPseudoAlmostPeriodic (fun t ↦ f t x)) ∧
        ∀ K ⊆ Ω, IsCompact K → ∀ ε > 0, ∃ δ > 0,
          ∀ t : ℝ, ∀ x₁ ∈ K, ∀ x₂ ∈ K, ‖x₁ - x₂‖ ≤ δ → ‖f t x₁ - f t x₂‖ ≤ ε) := by rfl

/-- Characterization of `ODE.IsUniformPseudoAlmostPeriodic`. -/
@[grind =] theorem isUniformPseudoAlmostPeriodic_iff {f : ℝ → E → F} {Ω : Set E} :
    IsUniformPseudoAlmostPeriodic f Ω ↔
      ContinuousOn (Function.uncurry f) (univ ×ˢ Ω) ∧
        (∀ x ∈ Ω, IsPseudoAlmostPeriodic (fun t ↦ f t x)) ∧
        ∀ K ⊆ Ω, IsCompact K → ∀ ε > 0, ∃ δ > 0,
          ∀ t : ℝ, ∀ x₁ ∈ K, ∀ x₂ ∈ K, ‖x₁ - x₂‖ ≤ δ → ‖f t x₁ - f t x₂‖ ≤ ε := by rfl

/-- The zero function is an ergodic perturbation. -/
@[simp] theorem isErgodicPerturbation_zero : IsErgodicPerturbation (0 : ℝ → E) :=
  ⟨continuous_zero, by simp, by
    simpa only [Pi.zero_apply, norm_zero, intervalIntegral.integral_zero, mul_zero] using
      tendsto_const_nhds⟩

/-- Every Bohr almost periodic function is pseudo almost periodic. -/
theorem IsBohrAlmostPeriodic.isPseudoAlmostPeriodic {g : ℝ → E} (hg : IsBohrAlmostPeriodic g) :
    IsPseudoAlmostPeriodic g :=
  ⟨g, 0, hg, isErgodicPerturbation_zero, (add_zero g).symm⟩

/-- Every ergodic perturbation is pseudo almost periodic. -/
theorem IsErgodicPerturbation.isPseudoAlmostPeriodic {h : ℝ → E} (hh : IsErgodicPerturbation h) :
    IsPseudoAlmostPeriodic h :=
  ⟨0, h, isBohrAlmostPeriodic_const (0 : E), hh, (zero_add h).symm⟩

/-- Constant functions are pseudo almost periodic. -/
@[simp] theorem isPseudoAlmostPeriodic_const (c : E) :
    IsPseudoAlmostPeriodic (fun _ : ℝ ↦ c) :=
  (isBohrAlmostPeriodic_const c).isPseudoAlmostPeriodic

/-- The zero function is pseudo almost periodic. -/
@[simp] theorem isPseudoAlmostPeriodic_zero : IsPseudoAlmostPeriodic (0 : ℝ → E) :=
  isPseudoAlmostPeriodic_const 0

/-- Every pseudo almost periodic function is continuous. -/
theorem IsPseudoAlmostPeriodic.continuous {f : ℝ → E} (hf : IsPseudoAlmostPeriodic f) :
    Continuous f := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  exact (isBohrAlmostPeriodic_iff.1 hg).1.add hh.1

/-- Every pseudo almost periodic function has bounded range. -/
theorem IsPseudoAlmostPeriodic.isBounded_range {f : ℝ → E} (hf : IsPseudoAlmostPeriodic f) :
    Bornology.IsBounded (range f) := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 hg.isBounded_range
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hh.2.1
  exact isBounded_iff_forall_norm_le.2 ⟨M₁ + M₂, by
    rintro _ ⟨t, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hM₁ _ ⟨t, rfl⟩) (hM₂ _ ⟨t, rfl⟩))⟩

end Definitions

/-! ### Vector-Space Closure, Translation Invariance, and Vanishing at Infinity -/

section VectorSpaceAndShift

section BohrSubShift

variable {E : Type*} [NormedAddCommGroup E]

/-- Left-shifted time-translation invariance of Bohr almost periodicity. -/
theorem IsBohrAlmostPeriodic.comp_sub_right {g : ℝ → E}
    (hg : IsBohrAlmostPeriodic g) (s : ℝ) : IsBohrAlmostPeriodic (fun t ↦ g (t - s)) := by
  simpa only [sub_eq_add_neg] using hg.comp_add_right (-s)

/-- Time-reflection invariance of Bohr almost periodicity (`t ↦ g (-t)`). -/
theorem IsBohrAlmostPeriodic.comp_neg {g : ℝ → E}
    (hg : IsBohrAlmostPeriodic g) : IsBohrAlmostPeriodic (fun t ↦ g (-t)) := by
  simpa only [neg_one_mul] using hg.comp_mul_left (-1)

end BohrSubShift

section ErgodicAndPAPOps

variable {E : Type*} [NormedAddCommGroup E]

/-- Comparison criterion for ergodic means: if `h : ℝ → E` is continuous, `‖h t‖ ≤ g t` for all
`t : ℝ` with `g : ℝ → ℝ` continuous, and the symmetric ergodic mean of `g` tends to `0`, then the
symmetric ergodic mean of `‖h‖` tends to `0`. -/
theorem tendsto_ergodicMean_zero_of_bound {h : ℝ → E} (hh_cont : Continuous h)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hbound : ∀ t : ℝ, ‖h t‖ ≤ g t)
    (htend : Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, g t) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hnn : 0 ≤ ∫ t in (-T)..T, ‖h t‖ :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
    exact mul_nonneg (inv_nonneg.2 (by linarith)) hnn
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hmono : (∫ t in (-T)..T, ‖h t‖) ≤ ∫ t in (-T)..T, g t :=
      intervalIntegral.integral_mono_on (by linarith) (hh_cont.norm.intervalIntegrable (-T) T)
        (hg_cont.intervalIntegrable (-T) T) fun t _ ↦ hbound t
    exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 (by linarith))

/-- Sum of two ergodic perturbations is an ergodic perturbation. -/
theorem IsErgodicPerturbation.add {h₁ h₂ : ℝ → E}
    (hh₁ : IsErgodicPerturbation h₁) (hh₂ : IsErgodicPerturbation h₂) :
    IsErgodicPerturbation (h₁ + h₂) := by
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 hh₁.2.1
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hh₂.2.1
  refine ⟨hh₁.1.add hh₂.1, isBounded_iff_forall_norm_le.2 ⟨M₁ + M₂, by
    rintro _ ⟨t, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hM₁ _ ⟨t, rfl⟩) (hM₂ _ ⟨t, rfl⟩))⟩, ?_⟩
  refine tendsto_ergodicMean_zero_of_bound (hh₁.1.add hh₂.1) (hh₁.1.norm.add hh₂.1.norm)
    (fun t ↦ norm_add_le (h₁ t) (h₂ t)) ?_
  have hsum : Tendsto (fun T : ℝ ↦ ((2 * T)⁻¹ * ∫ t in (-T)..T, ‖h₁ t‖) +
      ((2 * T)⁻¹ * ∫ t in (-T)..T, ‖h₂ t‖)) atTop (𝓝 (0 + 0)) := hh₁.2.2.add hh₂.2.2
  rw [add_zero] at hsum
  refine hsum.congr fun T ↦ ?_
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (hh₁.1.norm.intervalIntegrable (-T) T)
    (hh₂.1.norm.intervalIntegrable (-T) T), mul_add]

/-- Scalar multiple of an ergodic perturbation is an ergodic perturbation. -/
theorem IsErgodicPerturbation.smul [NormedSpace ℝ E] (c : ℝ) {h : ℝ → E}
    (hh : IsErgodicPerturbation h) : IsErgodicPerturbation (c • h) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hh.2.1
  refine ⟨hh.1.const_smul c, isBounded_iff_forall_norm_le.2 ⟨|c| * M, by
    rintro _ ⟨t, rfl⟩
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (hM _ ⟨t, rfl⟩) (abs_nonneg c)⟩, ?_⟩
  have hlim : Tendsto (fun T : ℝ ↦ |c| * ((2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖)) atTop (𝓝 (|c| * 0)) :=
    hh.2.2.const_mul |c|
  rw [mul_zero] at hlim
  refine hlim.congr fun T ↦ ?_
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, intervalIntegral.integral_const_mul]
  ring

/-- Negation of an ergodic perturbation is an ergodic perturbation. -/
theorem IsErgodicPerturbation.neg [NormedSpace ℝ E] {h : ℝ → E} (hh : IsErgodicPerturbation h) :
    IsErgodicPerturbation (-h) := by
  simpa using hh.smul (-1 : ℝ)

/-- Difference of two ergodic perturbations is an ergodic perturbation. -/
theorem IsErgodicPerturbation.sub [NormedSpace ℝ E] {h₁ h₂ : ℝ → E}
    (hh₁ : IsErgodicPerturbation h₁) (hh₂ : IsErgodicPerturbation h₂) :
    IsErgodicPerturbation (h₁ - h₂) := by
  rw [sub_eq_add_neg]; exact hh₁.add hh₂.neg

/-- Time-translation invariance of ergodic perturbations (`t ↦ h (t + s)`). -/
theorem IsErgodicPerturbation.comp_add_right {h : ℝ → E}
    (hh : IsErgodicPerturbation h) (s : ℝ) : IsErgodicPerturbation (fun t ↦ h (t + s)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hh.2.1
  have hM_nn : 0 ≤ M := (norm_nonneg (h 0)).trans (hM _ ⟨0, rfl⟩)
  refine ⟨hh.1.comp (continuous_id.add continuous_const),
    isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨t, rfl⟩; exact hM _ ⟨t + s, rfl⟩⟩, ?_⟩
  have hlim : Tendsto (fun T : ℝ ↦ ((2 * T)⁻¹ * ∫ u in (-T)..T, ‖h u‖) + |s| * M / T)
      atTop (𝓝 (0 + 0)) :=
    hh.2.2.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact mul_nonneg (inv_nonneg.2 (by linarith))
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
  · filter_upwards [eventually_gt_atTop (max 0 |s|)] with T hT
    have hT0 : 0 < T := (le_max_left 0 |s|).trans_lt hT
    have hTs : |s| < T := (le_max_right 0 |s|).trans_lt hT
    have hs_le := abs_le.1 (le_refl |s|)
    have hshift : (∫ t in (-T)..T, ‖h (t + s)‖) = ∫ u in (-T + s)..(T + s), ‖h u‖ :=
      intervalIntegral.integral_comp_add_right (fun u ↦ ‖h u‖) s
    have hsub_int : (∫ u in (-T + s)..(T + s), ‖h u‖) ≤ ∫ u in (-T - |s|)..(T + |s|), ‖h u‖ := by
      have ha1 : (∫ u in (-T - |s|)..(-T + s), ‖h u‖) + (∫ u in (-T + s)..(T + s), ‖h u‖) =
          ∫ u in (-T - |s|)..(T + s), ‖h u‖ :=
        intervalIntegral.integral_add_adjacent_intervals
          (hh.1.norm.intervalIntegrable (-T - |s|) (-T + s))
          (hh.1.norm.intervalIntegrable (-T + s) (T + s))
      have ha2 : (∫ u in (-T - |s|)..(T + s), ‖h u‖) + (∫ u in (T + s)..(T + |s|), ‖h u‖) =
          ∫ u in (-T - |s|)..(T + |s|), ‖h u‖ :=
        intervalIntegral.integral_add_adjacent_intervals
          (hh.1.norm.intervalIntegrable (-T - |s|) (T + s))
          (hh.1.norm.intervalIntegrable (T + s) (T + |s|))
      have hn1 : 0 ≤ ∫ u in (-T - |s|)..(-T + s), ‖h u‖ :=
        intervalIntegral.integral_nonneg (by linarith [hs_le.1]) fun _ _ ↦ norm_nonneg _
      have hn2 : 0 ≤ ∫ u in (T + s)..(T + |s|), ‖h u‖ :=
        intervalIntegral.integral_nonneg (by linarith [hs_le.2]) fun _ _ ↦ norm_nonneg _
      linarith
    have hsplit : (∫ u in (-T - |s|)..(T + |s|), ‖h u‖) =
        ((∫ u in (-T - |s|)..(-T), ‖h u‖) + ∫ u in (-T)..T, ‖h u‖) +
          ∫ u in T..(T + |s|), ‖h u‖ := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hh.1.norm.intervalIntegrable (-T - |s|) (-T))
          (hh.1.norm.intervalIntegrable (-T) T),
        intervalIntegral.integral_add_adjacent_intervals
          (hh.1.norm.intervalIntegrable (-T - |s|) T)
          (hh.1.norm.intervalIntegrable T (T + |s|))]
    have hleft : (∫ u in (-T - |s|)..(-T), ‖h u‖) ≤ |s| * M := by
      have hmono : (∫ u in (-T - |s|)..(-T), ‖h u‖) ≤ ∫ _ in (-T - |s|)..(-T), M :=
        intervalIntegral.integral_mono_on (by linarith [abs_nonneg s])
          (hh.1.norm.intervalIntegrable (-T - |s|) (-T)) intervalIntegrable_const
          (fun u _ ↦ hM _ ⟨u, rfl⟩)
      simpa using hmono
    have hright : (∫ u in T..(T + |s|), ‖h u‖) ≤ |s| * M := by
      have hmono : (∫ u in T..(T + |s|), ‖h u‖) ≤ ∫ _ in T..(T + |s|), M :=
        intervalIntegral.integral_mono_on (by linarith [abs_nonneg s])
          (hh.1.norm.intervalIntegrable T (T + |s|)) intervalIntegrable_const
          (fun u _ ↦ hM _ ⟨u, rfl⟩)
      simpa using hmono
    rw [hshift]
    calc (2 * T)⁻¹ * ∫ u in (-T + s)..(T + s), ‖h u‖
        ≤ (2 * T)⁻¹ * ((∫ u in (-T)..T, ‖h u‖) + 2 * (|s| * M)) := by
          gcongr; linarith
      _ = ((2 * T)⁻¹ * ∫ u in (-T)..T, ‖h u‖) + |s| * M / T := by
          field_simp

/-- Left-shifted time-translation invariance of ergodic perturbations (`t ↦ h (t - s)`). -/
theorem IsErgodicPerturbation.comp_sub_right {h : ℝ → E}
    (hh : IsErgodicPerturbation h) (s : ℝ) : IsErgodicPerturbation (fun t ↦ h (t - s)) := by
  simpa only [sub_eq_add_neg] using hh.comp_add_right (-s)

/-- Time-reflection invariance of ergodic perturbations (`t ↦ h (-t)`). -/
theorem IsErgodicPerturbation.comp_neg {h : ℝ → E}
    (hh : IsErgodicPerturbation h) : IsErgodicPerturbation (fun t ↦ h (-t)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hh.2.1
  refine ⟨hh.1.comp continuous_neg,
    isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨t, rfl⟩; exact hM _ ⟨-t, rfl⟩⟩, ?_⟩
  refine hh.2.2.congr fun T ↦ ?_
  congr 1
  simpa only [neg_neg] using
    (intervalIntegral.integral_comp_neg (fun u ↦ ‖h u‖) (a := -T) (b := T)).symm

/-- Sum of two pseudo almost periodic functions is pseudo almost periodic. -/
theorem IsPseudoAlmostPeriodic.add {f₁ f₂ : ℝ → E}
    (hf₁ : IsPseudoAlmostPeriodic f₁) (hf₂ : IsPseudoAlmostPeriodic f₂) :
    IsPseudoAlmostPeriodic (f₁ + f₂) := by
  obtain ⟨g₁, h₁, hg₁, hh₁, rfl⟩ := hf₁
  obtain ⟨g₂, h₂, hg₂, hh₂, rfl⟩ := hf₂
  exact ⟨g₁ + g₂, h₁ + h₂, hg₁.add hg₂, hh₁.add hh₂, by abel⟩

/-- Scalar multiple of a pseudo almost periodic function is pseudo almost periodic. -/
theorem IsPseudoAlmostPeriodic.smul [NormedSpace ℝ E] (c : ℝ) {f : ℝ → E}
    (hf : IsPseudoAlmostPeriodic f) : IsPseudoAlmostPeriodic (c • f) := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  exact ⟨c • g, c • h, hg.smul c, hh.smul c, smul_add c g h⟩

/-- Negation of a pseudo almost periodic function is pseudo almost periodic. -/
theorem IsPseudoAlmostPeriodic.neg [NormedSpace ℝ E] {f : ℝ → E} (hf : IsPseudoAlmostPeriodic f) :
    IsPseudoAlmostPeriodic (-f) := by
  simpa using hf.smul (-1 : ℝ)

/-- Difference of two pseudo almost periodic functions is pseudo almost periodic. -/
theorem IsPseudoAlmostPeriodic.sub [NormedSpace ℝ E] {f₁ f₂ : ℝ → E}
    (hf₁ : IsPseudoAlmostPeriodic f₁) (hf₂ : IsPseudoAlmostPeriodic f₂) :
    IsPseudoAlmostPeriodic (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact hf₁.add hf₂.neg

/-- Time-translation invariance of pseudo almost periodicity (`t ↦ f (t + s)`). -/
theorem IsPseudoAlmostPeriodic.comp_add_right {f : ℝ → E}
    (hf : IsPseudoAlmostPeriodic f) (s : ℝ) : IsPseudoAlmostPeriodic (fun t ↦ f (t + s)) := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  exact ⟨fun t ↦ g (t + s), fun t ↦ h (t + s), hg.comp_add_right s, hh.comp_add_right s, rfl⟩

/-- Left-shifted time-translation invariance of pseudo almost periodicity (`t ↦ f (t - s)`). -/
theorem IsPseudoAlmostPeriodic.comp_sub_right {f : ℝ → E}
    (hf : IsPseudoAlmostPeriodic f) (s : ℝ) : IsPseudoAlmostPeriodic (fun t ↦ f (t - s)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add_right (-s)

/-- Time-reflection invariance of pseudo almost periodicity (`t ↦ f (-t)`). -/
theorem IsPseudoAlmostPeriodic.comp_neg {f : ℝ → E}
    (hf : IsPseudoAlmostPeriodic f) : IsPseudoAlmostPeriodic (fun t ↦ f (-t)) := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  exact ⟨fun t ↦ g (-t), fun t ↦ h (-t), hg.comp_neg, hh.comp_neg, rfl⟩

/-- Any continuous function vanishing at both `±∞` (`cocompact ℝ`) is an ergodic perturbation. -/
theorem isErgodicPerturbation_of_tendsto_cocompact {h : ℝ → E} (hh_cont : Continuous h)
    (htend : Tendsto h (cocompact ℝ) (𝓝 0)) : IsErgodicPerturbation h := by
  have hnorm : Tendsto (fun t ↦ ‖h t‖) (cocompact ℝ) (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.1 htend)
  obtain ⟨K₁, hK₁_cpt, hK₁⟩ :=
    (hasBasis_cocompact.tendsto_iff (Metric.nhds_basis_ball)).1 hnorm 1 zero_lt_one
  obtain ⟨r₁, hr₁⟩ := hK₁_cpt.isBounded.subset_closedBall (0 : ℝ)
  let R₀ : ℝ := max r₁ 0
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_Icc (a := -R₀) (b := R₀)).image hh_cont).isBounded.subset_closedBall 0
  have hbdd : Bornology.IsBounded (range h) := isBounded_iff_forall_norm_le.2 ⟨max M₀ 1, by
    rintro _ ⟨t, rfl⟩
    by_cases ht : |t| ≤ R₀
    · have htIcc : t ∈ Icc (-R₀) R₀ := abs_le.1 ht
      have hle : ‖h t‖ ≤ M₀ := by
        simpa [Metric.mem_closedBall] using hM₀ ⟨t, htIcc, rfl⟩
      exact hle.trans (le_max_left _ _)
    · push Not at ht
      have htK : t ∉ K₁ := fun hmem ↦ by
        have := Metric.mem_closedBall.1 (hr₁ hmem)
        rw [Real.dist_eq, sub_zero] at this
        linarith [le_max_left r₁ 0]
      have hlt : ‖h t‖ < 1 := by
        simpa [Metric.mem_ball] using hK₁ t htK
      exact hlt.le.trans (le_max_right _ _)⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbdd
  have hM_nn : 0 ≤ M := (norm_nonneg (h 0)).trans (hM _ ⟨0, rfl⟩)
  refine ⟨hh_cont, hbdd, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨K₂, hK₂_cpt, hK₂⟩ :=
    (hasBasis_cocompact.tendsto_iff (Metric.nhds_basis_ball)).1 hnorm (ε / 2) (by positivity)
  obtain ⟨r₂, hr₂⟩ := hK₂_cpt.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max r₂ 1 + 1
  have hR_pos : 0 < R := by have := le_max_right r₂ 1; linarith
  refine ⟨max R (2 * R * M / ε + 1), fun T hT ↦ ?_⟩
  have hTR : R ≤ T := (le_max_left _ _).trans hT
  have hT_pos : 0 < T := hR_pos.trans_le hTR
  have hT_large : 2 * R * M / ε < T := by linarith [(le_max_right R (2 * R * M / ε + 1)).trans hT]
  have hout (t : ℝ) (ht : R ≤ |t|) : ‖h t‖ ≤ ε / 2 := by
    have htK : t ∉ K₂ := fun hmem ↦ by
      have := Metric.mem_closedBall.1 (hr₂ hmem)
      rw [Real.dist_eq, sub_zero] at this
      have := le_max_left r₂ 1
      dsimp only [R] at ht
      linarith
    have hlt : ‖h t‖ < ε / 2 := by simpa [Metric.mem_ball] using hK₂ t htK
    exact hlt.le
  have hsplit : (∫ t in (-T)..T, ‖h t‖) =
      ((∫ t in (-T)..(-R), ‖h t‖) + ∫ t in (-R)..R, ‖h t‖) + ∫ t in R..T, ‖h t‖ := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.norm.intervalIntegrable (-T) (-R)) (hh_cont.norm.intervalIntegrable (-R) R),
      intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.norm.intervalIntegrable (-T) R) (hh_cont.norm.intervalIntegrable R T)]
  have h1 : (∫ t in (-T)..(-R), ‖h t‖) ≤ (T - R) * (ε / 2) := by
    have hmono : (∫ t in (-T)..(-R), ‖h t‖) ≤ ∫ _ in (-T)..(-R), (ε / 2) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hh_cont.norm.intervalIntegrable (-T) (-R)) intervalIntegrable_const
        fun t ht ↦ hout t (by
          rw [abs_of_nonpos (by linarith [(mem_Icc.1 ht).2])]; linarith [(mem_Icc.1 ht).2])
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, add_comm] at hmono
    linarith
  have h2 : (∫ t in (-R)..R, ‖h t‖) ≤ 2 * R * M := by
    have hmono : (∫ t in (-R)..R, ‖h t‖) ≤ ∫ _ in (-R)..R, M :=
      intervalIntegral.integral_mono_on (by linarith)
        (hh_cont.norm.intervalIntegrable (-R) R) intervalIntegrable_const
        fun t _ ↦ hM _ ⟨t, rfl⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have h3 : (∫ t in R..T, ‖h t‖) ≤ (T - R) * (ε / 2) := by
    have hmono : (∫ t in R..T, ‖h t‖) ≤ ∫ _ in R..T, (ε / 2) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hh_cont.norm.intervalIntegrable R T) intervalIntegrable_const
        fun t ht ↦ hout t (by
          rw [abs_of_nonneg (by linarith [(mem_Icc.1 ht).1])]; linarith [(mem_Icc.1 ht).1])
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hnn : 0 ≤ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖ :=
    mul_nonneg (inv_nonneg.2 (by linarith))
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  calc (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖
      ≤ (2 * T)⁻¹ * ((T - R) * ε + 2 * R * M) := by gcongr; linarith
    _ < (2 * T)⁻¹ * (T * ε + T * ε) := by
        have h1' : (T - R) * ε ≤ T * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
        have h2' : 2 * R * M < T * ε := (div_lt_iff₀ hε).1 hT_large
        exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ε := by field_simp; ring

/-- Any continuous function vanishing at both `+∞` and `-∞` is an ergodic perturbation. -/
theorem isErgodicPerturbation_of_tendsto_atTop_atBot {h : ℝ → E} (hh_cont : Continuous h)
    (htop : Tendsto h atTop (𝓝 0)) (hbot : Tendsto h atBot (𝓝 0)) :
    IsErgodicPerturbation h := by
  refine isErgodicPerturbation_of_tendsto_cocompact hh_cont ?_
  rw [cocompact_eq_atBot_atTop]
  exact hbot.sup htop

end ErgodicAndPAPOps

end VectorSpaceAndShift

/-! ### Uniqueness of Decomposition and Banach Completeness -/

section UniquenessAndBanach

variable {E : Type*} [NormedAddCommGroup E]

/-- Common relative-density separation criterion: if `h : ℝ → E` is continuous and `‖h t‖ ≥ η > 0`
on an interval of length `2 * δ > 0` inside every `[k * P, (k + 1) * P - 2 * δ]` (`k : ℤ`), then its
ergodic mean cannot converge to `0`. -/
private lemma not_tendsto_ergodicMean_zero_of_relDense {h : ℝ → E} (hh_cont : Continuous h)
    {δ η P : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hP : 0 < P)
    (hrel : ∀ k : ℤ, ∃ c ∈ Icc ((k : ℝ) * P) (((k + 1 : ℤ) : ℝ) * P - 2 * δ),
      ∀ t ∈ Icc c (c + 2 * δ), η ≤ ‖h t‖) :
    ¬ Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖) atTop (𝓝 0) := by
  choose c hc_mem hc_low using hrel
  have hseg (k : ℤ) : 2 * δ * η ≤ ∫ t in ((k : ℝ) * P)..((k + 1 : ℤ) * P), ‖h t‖ := by
    have h1 : 2 * δ * η ≤ ∫ t in (c k)..(c k + 2 * δ), ‖h t‖ := by
      have hmono : (∫ _ in (c k)..(c k + 2 * δ), η) ≤ ∫ t in (c k)..(c k + 2 * δ), ‖h t‖ :=
        intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const (hh_cont.norm.intervalIntegrable (c k) (c k + 2 * δ))
          (fun t ht ↦ hc_low k t ht)
      simpa [add_sub_cancel_left] using hmono
    have ha1 : (∫ t in ((k : ℝ) * P)..(c k), ‖h t‖) + (∫ t in (c k)..(c k + 2 * δ), ‖h t‖) =
        ∫ t in ((k : ℝ) * P)..(c k + 2 * δ), ‖h t‖ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.norm.intervalIntegrable ((k : ℝ) * P) (c k))
        (hh_cont.norm.intervalIntegrable (c k) (c k + 2 * δ))
    have ha2 : (∫ t in ((k : ℝ) * P)..(c k + 2 * δ), ‖h t‖) +
          (∫ t in (c k + 2 * δ)..(((k + 1 : ℤ) : ℝ) * P), ‖h t‖) =
        ∫ t in ((k : ℝ) * P)..(((k + 1 : ℤ) : ℝ) * P), ‖h t‖ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.norm.intervalIntegrable ((k : ℝ) * P) (c k + 2 * δ))
        (hh_cont.norm.intervalIntegrable (c k + 2 * δ) (((k + 1 : ℤ) : ℝ) * P))
    have hn1 : 0 ≤ ∫ t in ((k : ℝ) * P)..(c k), ‖h t‖ :=
      intervalIntegral.integral_nonneg (hc_mem k).1 fun _ _ ↦ norm_nonneg _
    have hn2 : 0 ≤ ∫ t in (c k + 2 * δ)..(((k + 1 : ℤ) : ℝ) * P), ‖h t‖ :=
      intervalIntegral.integral_nonneg (by linarith [(hc_mem k).2]) fun _ _ ↦ norm_nonneg _
    linarith
  intro htend
  let c₀ : ℝ := δ * η / P
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 htend c₀ (by positivity)
  let N : ℕ := max 1 (⌈(R + 1) / P⌉.toNat + 1)
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T : ℝ := (N : ℝ) * P
  have hTR : R ≤ T := by
    have h1 : (R + 1) / P ≤ (⌈(R + 1) / P⌉ : ℝ) := Int.le_ceil _
    have h2 : (⌈(R + 1) / P⌉ : ℝ) ≤ (⌈(R + 1) / P⌉.toNat : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    have h3 : (⌈(R + 1) / P⌉.toNat : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_max_right 1 (⌈(R + 1) / P⌉.toNat + 1)
    have := (div_le_iff₀ hP).1 (by linarith : (R + 1) / P ≤ (N : ℝ)); linarith
  have hsum_int : ∀ m : ℕ, (2 * m : ℝ) * (2 * δ * η) ≤
      ∫ t in ((-(m : ℤ) : ℝ) * P)..((m : ℝ) * P), ‖h t‖ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hl : ∫ t in ((-((m + 1 : ℕ) : ℤ) : ℝ) * P)..((-(m : ℤ) : ℝ) * P), ‖h t‖ ≥
          2 * δ * η := by
        simpa [Nat.cast_succ, neg_add_rev, add_comm] using hseg (-(m + 1 : ℕ))
      have hr : ∫ t in ((m : ℝ) * P)..(((m + 1 : ℕ) : ℝ) * P), ‖h t‖ ≥ 2 * δ * η := by
        simpa [Nat.cast_succ] using hseg m
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (-((m + 1 : ℕ) : ℤ) : ℝ) * P) (b := (-(m : ℤ) : ℝ) * P)
        (c := (m : ℝ) * P)
        (hh_cont.norm.intervalIntegrable _ _) (hh_cont.norm.intervalIntegrable _ _)
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (-((m + 1 : ℕ) : ℤ) : ℝ) * P) (b := (m : ℝ) * P)
        (c := ((m + 1 : ℕ) : ℝ) * P)
        (hh_cont.norm.intervalIntegrable _ _) (hh_cont.norm.intervalIntegrable _ _)
      push_cast at hl hr hadj1 hadj2 ih ⊢; linarith
  have htotal : (2 * (N : ℝ)) * (2 * δ * η) ≤ ∫ t in (-T)..T, ‖h t‖ := by
    simpa [T, Int.cast_natCast, neg_mul] using hsum_int N
  have hmean_ge : c₀ ≤ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖ := by
    have hT_pos : 0 < T := by positivity
    have h1 : (2 * (N : ℝ)) * (2 * δ * η) / (2 * T) ≤ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖ := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left htotal (by positivity)
    have h2 : c₀ ≤ (2 * (N : ℝ)) * (2 * δ * η) / (2 * T) := by
      dsimp only [c₀, T]; rw [div_le_div_iff₀ hP (by positivity)]
      have hpos : 0 ≤ (N : ℝ) * δ * η * P := by positivity
      linarith
    exact h2.trans h1
  have hT_pos : 0 < T := by positivity
  have hlt_c₀ := hR T hTR
  have hnn : 0 ≤ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖ :=
    mul_nonneg (inv_nonneg.2 (by linarith))
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt_c₀
  linarith

/-- Helper constructing the relative-density intervals around translates of `t₀`. -/
private lemma exists_relDense_shift {g : ℝ → E} (hg : IsBohrAlmostPeriodic g) (t₀ : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (δ P : ℝ), 0 < δ ∧ 0 < P ∧
      ∀ k : ℤ, ∃ c ∈ Icc ((k : ℝ) * P) (((k + 1 : ℤ) : ℝ) * P - 2 * δ),
        ∀ t ∈ Icc c (c + 2 * δ), ‖g t - g t₀‖ ≤ 2 * η := by
  obtain ⟨hg_cont, hg_rel⟩ := isBohrAlmostPeriodic_iff.1 hg
  obtain ⟨δ₀, hδ₀, hδg⟩ := Metric.continuous_iff.1 hg_cont t₀ η hη
  let δ : ℝ := δ₀ / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨L, hL, hrel⟩ := hg_rel η hη
  refine ⟨δ, L + 2 * δ, hδ, by linarith, fun k ↦ ?_⟩
  obtain ⟨τ, hτ, hd⟩ := hrel ((k : ℝ) * (L + 2 * δ) - t₀)
  have hτ1 : (k : ℝ) * (L + 2 * δ) - t₀ ≤ τ := (mem_Icc.1 hτ).1
  have hτ2 : τ ≤ (k : ℝ) * (L + 2 * δ) - t₀ + L := (mem_Icc.1 hτ).2
  refine ⟨t₀ + τ, ⟨by linarith, by push_cast; linarith⟩, fun t ht ↦ ?_⟩
  let u : ℝ := t - τ
  have hu_dist : dist u t₀ < δ₀ := by
    rw [Real.dist_eq, abs_lt]
    dsimp only [u, δ] at ht ⊢
    exact ⟨by linarith [(mem_Icc.1 ht).1], by linarith [(mem_Icc.1 ht).2]⟩
  have hgu : ‖g u - g t₀‖ ≤ η := by rw [← dist_eq_norm]; exact (hδg u hu_dist).le
  have hgt : ‖g t - g u‖ ≤ η := by simpa only [u, sub_add_cancel] using hd u
  calc ‖g t - g t₀‖ ≤ ‖g t - g u‖ + ‖g u - g t₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * η := by linarith

/-- **Supremum norm inequality for `PAP = AP ⊕ PAP_0`** (Chuanyi Zhang 2003, Prop. 2.3):
for `g` Bohr almost periodic and `h` an ergodic perturbation,
`‖g t‖ ≤ ⨆ s, ‖g s + h s‖` for all `t : ℝ`. -/
theorem IsBohrAlmostPeriodic.norm_le_norm_add_ergodic {g h : ℝ → E}
    (hg : IsBohrAlmostPeriodic g) (hh : IsErgodicPerturbation h) (t₀ : ℝ) :
    ‖g t₀‖ ≤ ⨆ s : ℝ, ‖g s + h s‖ := by
  let M : ℝ := ⨆ s : ℝ, ‖g s + h s‖
  have hbdd : BddAbove (range fun s : ℝ ↦ ‖g s + h s‖) := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1
      (hg.isPseudoAlmostPeriodic.add hh.isPseudoAlmostPeriodic).isBounded_range
    exact ⟨B, by rintro _ ⟨s, rfl⟩; exact hB _ ⟨s, rfl⟩⟩
  by_contra hlt; push Not at hlt
  let η : ℝ := (‖g t₀‖ - M) / 3
  have hη : 0 < η := by dsimp only [η, M]; linarith
  obtain ⟨δ, P, hδ, hP, hshift⟩ := exists_relDense_shift hg t₀ hη
  refine not_tendsto_ergodicMean_zero_of_relDense hh.1 hδ hη hP (fun k ↦ ?_) hh.2.2
  obtain ⟨c, hc_mem, hc_close⟩ := hshift k
  refine ⟨c, hc_mem, fun t ht ↦ ?_⟩
  have hgt_ge : M + η ≤ ‖g t‖ := by
    have : ‖g t₀‖ ≤ ‖g t‖ + ‖g t - g t₀‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (g t) (g t - g t₀)
    have hclose := hc_close t ht
    dsimp only [η] at hclose ⊢
    linarith
  have htri : ‖g t‖ ≤ ‖g t + h t‖ + ‖h t‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (g t + h t) (h t)
  have hleM : ‖g t + h t‖ ≤ M := le_ciSup hbdd t
  linarith

/-- **Uniqueness of the pseudo almost periodic decomposition**: if `g₁ + h₁ = g₂ + h₂` with
`g₁, g₂` Bohr almost periodic and `h₁, h₂` ergodic perturbations, then `g₁ = g₂` and `h₁ = h₂`. -/
theorem IsPseudoAlmostPeriodic.unique_decomposition [NormedSpace ℝ E] {g₁ h₁ g₂ h₂ : ℝ → E}
    (hg₁ : IsBohrAlmostPeriodic g₁) (hh₁ : IsErgodicPerturbation h₁)
    (hg₂ : IsBohrAlmostPeriodic g₂) (hh₂ : IsErgodicPerturbation h₂)
    (heq : g₁ + h₁ = g₂ + h₂) : g₁ = g₂ ∧ h₁ = h₂ := by
  have hg_diff : IsBohrAlmostPeriodic (g₁ - g₂) := hg₁.sub hg₂
  have hh_diff : IsErgodicPerturbation (h₁ - h₂) := hh₁.sub hh₂
  have hsum_zero : ∀ s : ℝ, (g₁ - g₂) s + (h₁ - h₂) s = 0 := fun s ↦ by
    have hpt : (g₁ + h₁) s = (g₂ + h₂) s := congrFun heq s
    simp only [Pi.add_apply, Pi.sub_apply] at hpt ⊢
    calc (g₁ s - g₂ s) + (h₁ s - h₂ s) = (g₁ s + h₁ s) - (g₂ s + h₂ s) := by abel
      _ = 0 := sub_eq_zero.2 hpt
  have hg_eq : g₁ = g₂ := by
    funext t
    have hle := hg_diff.norm_le_norm_add_ergodic hh_diff t
    simp only [hsum_zero, norm_zero, ciSup_const] at hle
    simpa [sub_eq_zero] using norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
  refine ⟨hg_eq, ?_⟩
  subst hg_eq
  exact add_left_cancel heq

/-- Uniform limits of Bohr almost periodic functions are Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_of_tendstoUniformly {F : ℕ → ℝ → E} {f : ℝ → E}
    (hF : ∀ n : ℕ, IsBohrAlmostPeriodic (F n)) (hunif : TendstoUniformly F f atTop) :
    IsBohrAlmostPeriodic f := by
  refine isBohrAlmostPeriodic_iff.2
    ⟨hunif.continuous
      (Filter.Eventually.of_forall fun n ↦ (isBohrAlmostPeriodic_iff.1 (hF n)).1).frequently,
      fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ :=
    (Metric.tendstoUniformly_iff.1 hunif (ε / 3) (by positivity)).exists_forall_of_atTop
  obtain ⟨L, hL, hrel⟩ := (isBohrAlmostPeriodic_iff.1 (hF N)).2 (ε / 3) (by positivity)
  refine ⟨L, hL, fun a ↦ ?_⟩
  obtain ⟨τ, hτ, hd⟩ := hrel a
  refine ⟨τ, hτ, fun t ↦ ?_⟩
  have h1 : ‖f (t + τ) - F N (t + τ)‖ ≤ ε / 3 := by
    rw [← dist_eq_norm]; exact (hN N le_rfl (t + τ)).le
  have h2 : ‖f t - F N t‖ ≤ ε / 3 := by
    rw [← dist_eq_norm]; exact (hN N le_rfl t).le
  calc ‖f (t + τ) - f t‖ ≤ ‖f (t + τ) - F N (t + τ)‖ + ‖F N (t + τ) - f t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖f (t + τ) - F N (t + τ)‖ + ‖F N (t + τ) - F N t‖ + ‖F N t - f t‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (F N (t + τ)) (F N t) (f t)
        linarith
    _ = ‖f (t + τ) - F N (t + τ)‖ + ‖F N (t + τ) - F N t‖ + ‖f t - F N t‖ := by
        rw [norm_sub_rev (F N t)]
    _ ≤ ε := by linarith [hd t]

/-- Uniform limits of ergodic perturbations are ergodic perturbations. -/
theorem isErgodicPerturbation_of_tendstoUniformly {H : ℕ → ℝ → E} {h : ℝ → E}
    (hH : ∀ n : ℕ, IsErgodicPerturbation (H n)) (hunif : TendstoUniformly H h atTop) :
    IsErgodicPerturbation h := by
  have hh_cont : Continuous h :=
    hunif.continuous (Filter.Eventually.of_forall fun n ↦ (hH n).1).frequently
  obtain ⟨N₀, hN₀⟩ := (Metric.tendstoUniformly_iff.1 hunif 1 zero_lt_one).exists_forall_of_atTop
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.1 (hH N₀).2.1
  have hbdd : Bornology.IsBounded (range h) := isBounded_iff_forall_norm_le.2 ⟨M₀ + 1, by
    rintro _ ⟨t, rfl⟩
    have h1 : ‖h t - H N₀ t‖ ≤ 1 := by rw [← dist_eq_norm]; exact (hN₀ N₀ le_rfl t).le
    calc ‖h t‖ ≤ ‖h t - H N₀ t‖ + ‖H N₀ t‖ := by
          simpa only [sub_add_cancel] using norm_add_le (h t - H N₀ t) (H N₀ t)
      _ ≤ M₀ + 1 := by linarith [hM₀ _ ⟨t, rfl⟩]⟩
  refine ⟨hh_cont, hbdd, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ :=
    (Metric.tendstoUniformly_iff.1 hunif (ε / 2) (by positivity)).exists_forall_of_atTop
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1 (hH N).2.2 (ε / 2) (by positivity)
  refine ⟨max R₀ 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hT)
  have hmean_N : (2 * T)⁻¹ * ∫ t in (-T)..T, ‖H N t‖ < ε / 2 := by
    have := hR₀ T ((le_max_left R₀ 1).trans hT)
    have hnn : 0 ≤ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖H N t‖ :=
      mul_nonneg (inv_nonneg.2 (by linarith))
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
  have hmono : (∫ t in (-T)..T, ‖h t‖) ≤ ∫ t in (-T)..T, (‖H N t‖ + ε / 2) :=
    intervalIntegral.integral_mono_on (by linarith)
      (hh_cont.norm.intervalIntegrable (-T) T)
      (((hH N).1.norm.add continuous_const).intervalIntegrable (-T) T)
      fun t _ ↦ by
        have h1 : ‖h t - H N t‖ ≤ ε / 2 := by rw [← dist_eq_norm]; exact (hN N le_rfl t).le
        calc ‖h t‖ ≤ ‖h t - H N t‖ + ‖H N t‖ := by
              simpa only [sub_add_cancel] using norm_add_le (h t - H N t) (H N t)
          _ ≤ ‖H N t‖ + ε / 2 := by linarith
  have hnn : 0 ≤ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖ :=
    mul_nonneg (inv_nonneg.2 (by linarith))
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hint_add : (∫ t in (-T)..T, (‖H N t‖ + ε / 2)) =
      (∫ t in (-T)..T, ‖H N t‖) + 2 * T * (ε / 2) := by
    rw [intervalIntegral.integral_add ((hH N).1.norm.intervalIntegrable (-T) T)
      intervalIntegrable_const]
    simp [sub_neg_eq_add, two_mul]; ring
  calc (2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖
      ≤ (2 * T)⁻¹ * ((∫ t in (-T)..T, ‖H N t‖) + 2 * T * (ε / 2)) := by
        gcongr; linarith
    _ = ((2 * T)⁻¹ * ∫ t in (-T)..T, ‖H N t‖) + ε / 2 := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
    _ < ε := by linarith

/-- **Banach completeness of `PAP(ℝ, E)`** (Chuanyi Zhang 2003, Prop. 2.3): uniform limits of
pseudo almost periodic functions into a Banach space are pseudo almost periodic. -/
theorem isPseudoAlmostPeriodic_of_tendstoUniformly [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℕ → ℝ → E} {f : ℝ → E}
    (hF : ∀ n : ℕ, IsPseudoAlmostPeriodic (F n)) (hunif : TendstoUniformly F f atTop) :
    IsPseudoAlmostPeriodic f := by
  choose G H hG hH hF_eq using hF
  have hG_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t : ℝ, dist (G m t) (G n t) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (Metric.tendstoUniformly_iff.1 hunif (ε / 3) (by positivity)).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn t ↦ ?_⟩
    have hsub_eq : ∀ s : ℝ, (G m - G n) s + (H m - H n) s = (F m - F n) s := fun s ↦ by
      have h1 := congrFun (hF_eq m) s
      have h2 := congrFun (hF_eq n) s
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
      rw [h1, h2]; abel
    have hsup_le : (⨆ s : ℝ, ‖(G m - G n) s + (H m - H n) s‖) ≤ 2 * (ε / 3) := by
      simp_rw [hsub_eq]
      refine ciSup_le fun s ↦ ?_
      have h1 : ‖f s - F m s‖ < ε / 3 := by rw [← dist_eq_norm]; exact hN m hm s
      have h2 : ‖f s - F n s‖ < ε / 3 := by rw [← dist_eq_norm]; exact hN n hn s
      calc ‖(F m - F n) s‖ ≤ ‖F m s - f s‖ + ‖f s - F n s‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖f s - F m s‖ + ‖f s - F n s‖ := by rw [norm_sub_rev (F m s)]
        _ ≤ 2 * (ε / 3) := by linarith
    have hle := ((hG m).sub (hG n)).norm_le_norm_add_ergodic ((hH m).sub (hH n)) t
    rw [dist_eq_norm]
    exact hle.trans_lt (hsup_le.trans_lt (by linarith))
  have hpt_cauchy (t : ℝ) : CauchySeq (fun n ↦ G n t) :=
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hG_cauchy ε hε
      exact ⟨N, fun m hm n hn ↦ hN m hm n hn t⟩
  choose g hg_lim using fun t ↦ cauchySeq_tendsto_of_complete (hpt_cauchy t)
  have hG_unif : TendstoUniformly G g atTop := Metric.tendstoUniformly_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hG_cauchy (ε / 2) (by positivity)
    refine Filter.eventually_atTop.2 ⟨N, fun n hn t ↦ ?_⟩
    have hle : dist (g t) (G n t) ≤ ε / 2 :=
      le_of_tendsto ((hg_lim t).dist (tendsto_const_nhds (x := G n t)))
        (Filter.eventually_atTop.2 ⟨N, fun m hm ↦ (hN m hm n hn t).le⟩)
    exact hle.trans_lt (by linarith)
  have hH_unif : TendstoUniformly H (f - g) atTop := Metric.tendstoUniformly_iff.2 fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ :=
      (Metric.tendstoUniformly_iff.1 hunif (ε / 2) (by positivity)).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ :=
      (Metric.tendstoUniformly_iff.1 hG_unif (ε / 2) (by positivity)).exists_forall_of_atTop
    refine Filter.eventually_atTop.2 ⟨max N₁ N₂, fun n hn t ↦ ?_⟩
    have hHn : H n t = F n t - G n t := by
      have hpt : F n t = G n t + H n t := congrFun (hF_eq n) t
      exact eq_sub_of_add_eq' hpt.symm
    rw [dist_eq_norm, Pi.sub_apply, hHn]
    have h1 : ‖f t - F n t‖ < ε / 2 := by
      rw [← dist_eq_norm]; exact hN₁ n ((le_max_left _ _).trans hn) t
    have h2 : ‖g t - G n t‖ < ε / 2 := by
      rw [← dist_eq_norm]; exact hN₂ n ((le_max_right _ _).trans hn) t
    calc ‖f t - g t - (F n t - G n t)‖ = ‖(f t - F n t) - (g t - G n t)‖ := by congr 1; abel
      _ ≤ ‖f t - F n t‖ + ‖g t - G n t‖ := norm_sub_le _ _
      _ < ε := by linarith
  exact ⟨g, f - g, isBohrAlmostPeriodic_of_tendstoUniformly hG hG_unif,
    isErgodicPerturbation_of_tendstoUniformly hH hH_unif, (add_sub_cancel g f).symm⟩

end UniquenessAndBanach

/-! ### Algebraic and Quotient Closure -/

section AlgebraAndQuotient

private lemma isBohrAlmostPeriodic_comp_uniformContinuousOn {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {g : ℝ → E} (hg : IsBohrAlmostPeriodic g)
    {S : Set E} (hS : range g ⊆ S) {Φ : E → F} (hΦ : UniformContinuousOn Φ S) :
    IsBohrAlmostPeriodic (fun t ↦ Φ (g t)) := by
  obtain ⟨hg_cont, hg_rel⟩ := isBohrAlmostPeriodic_iff.1 hg
  refine isBohrAlmostPeriodic_iff.2
    ⟨hΦ.continuousOn.comp_continuous hg_cont (fun t ↦ hS ⟨t, rfl⟩), fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.uniformContinuousOn_iff.1 hΦ ε hε
  obtain ⟨L, hL, hrel⟩ := hg_rel (δ / 2) (half_pos hδ)
  refine ⟨L, hL, fun a ↦ ?_⟩
  obtain ⟨τ, hτ, hd⟩ := hrel a
  refine ⟨τ, hτ, fun t ↦ ?_⟩
  rw [← dist_eq_norm]
  refine (hδΦ _ (hS ⟨t + τ, rfl⟩) _ (hS ⟨t, rfl⟩) ?_).le
  rw [dist_eq_norm]
  exact (hd t).trans_lt (half_lt_self hδ)

private lemma isErgodicPerturbation_smul_of_bdd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b : ℝ → ℝ} (hb_cont : Continuous b) (hb_bdd : Bornology.IsBounded (range b))
    {h : ℝ → E} (hh : IsErgodicPerturbation h) : IsErgodicPerturbation (fun t ↦ b t • h t) := by
  obtain ⟨Mb, hMb⟩ := isBounded_iff_forall_norm_le.1 hb_bdd
  obtain ⟨Mh, hMh⟩ := isBounded_iff_forall_norm_le.1 hh.2.1
  have hMb_nn : 0 ≤ Mb := (norm_nonneg (b 0)).trans (hMb _ ⟨0, rfl⟩)
  refine ⟨hb_cont.smul hh.1, isBounded_iff_forall_norm_le.2 ⟨Mb * Mh, by
    rintro _ ⟨t, rfl⟩
    rw [norm_smul]
    exact mul_le_mul (hMb _ ⟨t, rfl⟩) (hMh _ ⟨t, rfl⟩) (norm_nonneg _) hMb_nn⟩, ?_⟩
  refine tendsto_ergodicMean_zero_of_bound (hb_cont.smul hh.1) (continuous_const.mul hh.1.norm)
    (fun t ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMb _ ⟨t, rfl⟩) (norm_nonneg _)) ?_
  have hlim : Tendsto (fun T : ℝ ↦ Mb * ((2 * T)⁻¹ * ∫ t in (-T)..T, ‖h t‖)) atTop (𝓝 (Mb * 0)) :=
    hh.2.2.const_mul Mb
  rw [mul_zero] at hlim
  refine hlim.congr fun T ↦ ?_
  simp only [Pi.mul_apply]
  rw [intervalIntegral.integral_const_mul]; ring

/-- **Pointwise scalar product closure of `PAP`** (Chuanyi Zhang 2003, Prop. 2.3(2)):
if `c : ℝ → ℝ` and `f : ℝ → E` are pseudo almost periodic, then `t ↦ c t • f t` is pseudo almost
periodic. -/
theorem IsPseudoAlmostPeriodic.smul_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → ℝ} {f : ℝ → E} (hc : IsPseudoAlmostPeriodic c) (hf : IsPseudoAlmostPeriodic f) :
    IsPseudoAlmostPeriodic (fun t ↦ c t • f t) := by
  obtain ⟨c₁, c₀, hc₁, hc₀, rfl⟩ := hc
  obtain ⟨f₁, f₀, hf₁, hf₀, rfl⟩ := hf
  obtain ⟨Mc, hMc⟩ := isBounded_iff_forall_norm_le.1 hc₁.isBounded_range
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.1 hf₁.isBounded_range
  have hMc_nn : 0 ≤ Mc := (norm_nonneg (c₁ 0)).trans (hMc _ ⟨0, rfl⟩)
  have hMf_nn : 0 ≤ Mf := (norm_nonneg (f₁ 0)).trans (hMf _ ⟨0, rfl⟩)
  let K : Set (ℝ × E) := closedBall 0 Mc ×ˢ closedBall 0 Mf
  have hK_uc : UniformContinuousOn (fun p : ℝ × E ↦ p.1 • p.2) K := by
    refine Metric.uniformContinuousOn_iff.2 fun ε hε ↦ ?_
    let B : ℝ := Mc + Mf + 1
    refine ⟨ε / B, by positivity, fun p hp q hq hpq ↦ ?_⟩
    rw [dist_eq_norm] at hpq ⊢
    have hp1 : |p.1| ≤ Mc := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.1 (mem_prod.1 hp).1
    have hq2 : ‖q.2‖ ≤ Mf := by
      simpa using Metric.mem_closedBall.1 (mem_prod.1 hq).2
    have hd1 : |p.1 - q.1| < ε / B := (le_max_left _ _).trans_lt hpq
    have hd2 : ‖p.2 - q.2‖ < ε / B := (le_max_right _ _).trans_lt hpq
    calc ‖p.1 • p.2 - q.1 • q.2‖
        ≤ ‖p.1 • (p.2 - q.2)‖ + ‖(p.1 - q.1) • q.2‖ := by
          rw [show p.1 • p.2 - q.1 • q.2 = p.1 • (p.2 - q.2) + (p.1 - q.1) • q.2 by
            rw [smul_sub, sub_smul]; abel]
          exact norm_add_le _ _
      _ = |p.1| * ‖p.2 - q.2‖ + |p.1 - q.1| * ‖q.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ Mc * (ε / B) + (ε / B) * Mf := by gcongr
      _ < ε := by
          have : Mc * (ε / B) + (ε / B) * Mf = (Mc + Mf) / B * ε := by ring
          rw [this]; nlinarith [show (Mc + Mf) / B < 1 by rw [div_lt_one (by positivity)]; linarith]
  have hbohr : IsBohrAlmostPeriodic (fun t ↦ c₁ t • f₁ t) :=
    isBohrAlmostPeriodic_comp_uniformContinuousOn (hc₁.prod hf₁)
      (fun _ ⟨t, ht⟩ ↦ ht ▸ ⟨Metric.mem_closedBall.2 (by simpa using hMc _ ⟨t, rfl⟩),
        Metric.mem_closedBall.2 (by simpa using hMf _ ⟨t, rfl⟩)⟩) hK_uc
  have herg1 : IsErgodicPerturbation (fun t ↦ c₁ t • f₀ t) :=
    isErgodicPerturbation_smul_of_bdd (isBohrAlmostPeriodic_iff.1 hc₁).1 hc₁.isBounded_range hf₀
  have herg2 : IsErgodicPerturbation (fun t ↦ c₀ t • f₁ t) := by
    obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.1 hc₀.2.1
    refine ⟨hc₀.1.smul (isBohrAlmostPeriodic_iff.1 hf₁).1,
      isBounded_iff_forall_norm_le.2 ⟨M₀ * Mf, by
        rintro _ ⟨t, rfl⟩; rw [norm_smul]; exact mul_le_mul (hM₀ _ ⟨t, rfl⟩) (hMf _ ⟨t, rfl⟩)
          (norm_nonneg _) ((norm_nonneg (c₀ 0)).trans (hM₀ _ ⟨0, rfl⟩))⟩, ?_⟩
    refine tendsto_ergodicMean_zero_of_bound (hc₀.1.smul (isBohrAlmostPeriodic_iff.1 hf₁).1)
      (continuous_const.mul hc₀.1.norm)
      (fun t ↦ by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hMf _ ⟨t, rfl⟩) (norm_nonneg _)) ?_
    have hlim : Tendsto (fun T : ℝ ↦ Mf * ((2 * T)⁻¹ * ∫ t in (-T)..T, ‖c₀ t‖))
        atTop (𝓝 (Mf * 0)) := hc₀.2.2.const_mul Mf
    rw [mul_zero] at hlim
    refine hlim.congr fun T ↦ ?_
    simp only [Pi.mul_apply]
    rw [intervalIntegral.integral_const_mul]; ring
  have herg3 : IsErgodicPerturbation (fun t ↦ c₀ t • f₀ t) :=
    isErgodicPerturbation_smul_of_bdd hc₀.1 hc₀.2.1 hf₀
  have hdecomp : (fun t ↦ (c₁ + c₀) t • (f₁ + f₀) t) =
      (fun t ↦ c₁ t • f₁ t) + ((fun t ↦ c₁ t • f₀ t) +
        ((fun t ↦ c₀ t • f₁ t) + (fun t ↦ c₀ t • f₀ t))) := by
    ext t; simp only [Pi.add_apply, add_smul, smul_add]; abel
  rw [hdecomp]
  exact hbohr.isPseudoAlmostPeriodic.add
    (herg1.add (herg2.add herg3)).isPseudoAlmostPeriodic

/-- Pointwise product of two real pseudo almost periodic functions is pseudo almost periodic. -/
theorem IsPseudoAlmostPeriodic.mul {f g : ℝ → ℝ}
    (hf : IsPseudoAlmostPeriodic f) (hg : IsPseudoAlmostPeriodic g) :
    IsPseudoAlmostPeriodic (fun t ↦ f t * g t) :=
  hf.smul_fun hg

/-- If `g₁ + g₀` (`g₁` Bohr almost periodic, `g₀` ergodic perturbation) satisfies
`c ≤ |g₁ t + g₀ t|` for all `t`, then `c ≤ |g₁ t|` for all `t`. -/
private lemma le_abs_bohr_of_le_abs_add_ergodic {g₁ g₀ : ℝ → ℝ}
    (hg₁ : IsBohrAlmostPeriodic g₁) (hg₀ : IsErgodicPerturbation g₀)
    {c : ℝ} (hc : ∀ t : ℝ, c ≤ |g₁ t + g₀ t|) (t₀ : ℝ) : c ≤ |g₁ t₀| := by
  by_contra hlt; push Not at hlt
  let η : ℝ := (c - |g₁ t₀|) / 3
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨δ, P, hδ, hP, hshift⟩ := exists_relDense_shift hg₁ t₀ hη
  refine not_tendsto_ergodicMean_zero_of_relDense hg₀.1 hδ hη hP (fun k ↦ ?_) hg₀.2.2
  obtain ⟨a, ha_mem, ha_close⟩ := hshift k
  refine ⟨a, ha_mem, fun t ht ↦ ?_⟩
  have habs : |g₁ t| ≤ |g₁ t₀| + 2 * η := by
    have : |g₁ t| ≤ |g₁ t - g₁ t₀| + |g₁ t₀| := by
      simpa [sub_add_cancel] using abs_add_le (g₁ t - g₁ t₀) (g₁ t₀)
    have hclose : ‖g₁ t - g₁ t₀‖ ≤ 2 * η := ha_close t ht
    rw [Real.norm_eq_abs] at hclose
    linarith
  rw [Real.norm_eq_abs]
  have hct := hc t
  have htri := abs_add_le (g₁ t) (g₀ t)
  simp only [η] at habs ⊢
  linarith

/-- Lower-bound persistence for the Bohr almost periodic part: if `g₁` is Bohr almost periodic,
`g₀` is an ergodic perturbation, and `c ≤ g₁ t + g₀ t` for all `t : ℝ`, then `c ≤ g₁ t` for all
`t : ℝ`. -/
theorem le_bohr_of_le_add_ergodic {g₁ g₀ : ℝ → ℝ}
    (hg₁ : IsBohrAlmostPeriodic g₁) (hg₀ : IsErgodicPerturbation g₀)
    {c : ℝ} (hc : ∀ t : ℝ, c ≤ g₁ t + g₀ t) (t₀ : ℝ) : c ≤ g₁ t₀ := by
  by_contra hlt; push Not at hlt
  let η : ℝ := (c - g₁ t₀) / 3
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨δ, P, hδ, hP, hshift⟩ := exists_relDense_shift hg₁ t₀ hη
  refine not_tendsto_ergodicMean_zero_of_relDense hg₀.1 hδ hη hP (fun k ↦ ?_) hg₀.2.2
  obtain ⟨a, ha_mem, ha_close⟩ := hshift k
  refine ⟨a, ha_mem, fun t ht ↦ ?_⟩
  have hclose : g₁ t ≤ g₁ t₀ + 2 * η := by
    have := le_abs_self (g₁ t - g₁ t₀)
    have hcl : ‖g₁ t - g₁ t₀‖ ≤ 2 * η := ha_close t ht
    rw [Real.norm_eq_abs] at hcl
    linarith
  have hct := hc t
  have hpos : η ≤ g₀ t := by simp only [η] at hclose ⊢; linarith
  rw [Real.norm_eq_abs]
  exact hpos.trans (le_abs_self _)

/-- **Reciprocal closure of `PAP`** (Chuanyi Zhang 2003, Prop. 2.3(2)): if `g : ℝ → ℝ` is pseudo
almost periodic and bounded away from zero (`∃ c > 0, ∀ t, c ≤ |g t|`), then `t ↦ (g t)⁻¹` is
pseudo almost periodic. -/
theorem IsPseudoAlmostPeriodic.inv_of_pos_inf {g : ℝ → ℝ}
    (hg : IsPseudoAlmostPeriodic g) (hinf : ∃ c > 0, ∀ t : ℝ, c ≤ |g t|) :
    IsPseudoAlmostPeriodic (fun t ↦ (g t)⁻¹) := by
  obtain ⟨c, hc, hgc⟩ := hinf
  obtain ⟨g₁, g₀, hg₁, hg₀, rfl⟩ := hg
  have hg₁_inf : ∀ t : ℝ, c ≤ |g₁ t| := le_abs_bohr_of_le_abs_add_ergodic hg₁ hg₀ hgc
  have hS_uc : UniformContinuousOn (fun x : ℝ ↦ x⁻¹) {x : ℝ | c ≤ |x|} := by
    refine Metric.uniformContinuousOn_iff.2 fun ε hε ↦ ?_
    refine ⟨ε * c ^ 2, by positivity, fun x hx y hy hxy ↦ ?_⟩
    have hx_le : c ≤ |x| := hx
    have hy_le : c ≤ |y| := hy
    have hx0 : x ≠ 0 := abs_pos.1 (hc.trans_le hx_le)
    have hy0 : y ≠ 0 := abs_pos.1 (hc.trans_le hy_le)
    rw [Real.dist_eq] at hxy ⊢
    rw [inv_sub_inv hx0 hy0, abs_div, abs_mul, abs_sub_comm]
    have hprod : c ^ 2 ≤ |x| * |y| := by
      simpa [sq] using mul_le_mul hx_le hy_le hc.le (abs_nonneg _)
    calc |x - y| / (|x| * |y|) ≤ |x - y| / c ^ 2 := by gcongr
      _ < (ε * c ^ 2) / c ^ 2 := div_lt_div_of_pos_right hxy (by positivity)
      _ = ε := mul_div_cancel_right₀ ε (by positivity)
  have hbohr : IsBohrAlmostPeriodic (fun t ↦ (g₁ t)⁻¹) :=
    isBohrAlmostPeriodic_comp_uniformContinuousOn hg₁ (fun _ ⟨t, ht⟩ ↦ ht ▸ hg₁_inf t) hS_uc
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.1 hg₀.2.1
  have hrem_cont : Continuous (fun t ↦ -g₀ t / (g₁ t * (g₁ t + g₀ t))) := by
    refine hg₀.1.neg.div ((isBohrAlmostPeriodic_iff.1 hg₁).1.mul
      ((isBohrAlmostPeriodic_iff.1 hg₁).1.add hg₀.1)) fun t ↦ mul_ne_zero ?_ ?_
    · exact abs_pos.1 (hc.trans_le (hg₁_inf t))
    · exact abs_pos.1 (hc.trans_le (hgc t))
  have hrem_bound (t : ℝ) : ‖-g₀ t / (g₁ t * (g₁ t + g₀ t))‖ ≤ (c ^ 2)⁻¹ * ‖g₀ t‖ := by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, Real.norm_eq_abs]
    have hprod : c ^ 2 ≤ |g₁ t| * |g₁ t + g₀ t| := by
      simpa [sq] using mul_le_mul (hg₁_inf t) (hgc t) hc.le (abs_nonneg _)
    calc |g₀ t| / (|g₁ t| * |g₁ t + g₀ t|) ≤ |g₀ t| / c ^ 2 := by gcongr
      _ = (c ^ 2)⁻¹ * |g₀ t| := by rw [div_eq_inv_mul]
  have herg : IsErgodicPerturbation (fun t ↦ -g₀ t / (g₁ t * (g₁ t + g₀ t))) := by
    refine ⟨hrem_cont, isBounded_iff_forall_norm_le.2 ⟨(c ^ 2)⁻¹ * M₀, by
      rintro _ ⟨t, rfl⟩
      exact (hrem_bound t).trans (mul_le_mul_of_nonneg_left (hM₀ _ ⟨t, rfl⟩) (by positivity))⟩, ?_⟩
    refine tendsto_ergodicMean_zero_of_bound hrem_cont (continuous_const.mul hg₀.1.norm)
      hrem_bound ?_
    have hlim : Tendsto (fun T : ℝ ↦ (c ^ 2)⁻¹ * ((2 * T)⁻¹ * ∫ t in (-T)..T, ‖g₀ t‖))
        atTop (𝓝 ((c ^ 2)⁻¹ * 0)) := hg₀.2.2.const_mul _
    rw [mul_zero] at hlim
    refine hlim.congr fun T ↦ ?_
    simp only [Pi.mul_apply]
    rw [intervalIntegral.integral_const_mul]; ring
  have hdecomp : (fun t ↦ ((g₁ + g₀) t)⁻¹) =
      (fun t ↦ (g₁ t)⁻¹) + (fun t ↦ -g₀ t / (g₁ t * (g₁ t + g₀ t))) := by
    ext t
    have h1 : g₁ t ≠ 0 := abs_pos.1 (hc.trans_le (hg₁_inf t))
    have h2 : g₁ t + g₀ t ≠ 0 := abs_pos.1 (hc.trans_le (hgc t))
    simp only [Pi.add_apply]
    field_simp
    ring
  rw [hdecomp]
  exact hbohr.isPseudoAlmostPeriodic.add herg.isPseudoAlmostPeriodic

/-- **Quotient closure of `PAP`** (Chuanyi Zhang 2003, Prop. 2.3(2)): if `f, g : ℝ → ℝ` are
pseudo almost periodic and `∃ c > 0, ∀ t, c ≤ |g t|`, then `t ↦ f t / g t` is pseudo almost
periodic. -/
theorem IsPseudoAlmostPeriodic.div_of_pos_inf {f g : ℝ → ℝ}
    (hf : IsPseudoAlmostPeriodic f) (hg : IsPseudoAlmostPeriodic g)
    (hinf : ∃ c > 0, ∀ t : ℝ, c ≤ |g t|) :
    IsPseudoAlmostPeriodic (fun t ↦ f t / g t) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv_of_pos_inf hinf)

end AlgebraAndQuotient

/-! ### Nemytskii Composition and Delay Composition -/

section Composition

private lemma range_bohrPart_subset_closure_range {E : Type*} [NormedAddCommGroup E]
    {v w : ℝ → E} (hv : IsBohrAlmostPeriodic v)
    (hw : IsErgodicPerturbation w) : range v ⊆ closure (range (v + w)) := by
  rintro _ ⟨t₀, rfl⟩
  by_contra hnot
  have hpos : 0 < Metric.infDist (v t₀) (closure (range (v + w))) :=
    (isClosed_closure.notMem_iff_infDist_pos (s := closure (range (v + w)))
      ⟨(v + w) 0, subset_closure ⟨0, rfl⟩⟩).1 hnot
  let η : ℝ := Metric.infDist (v t₀) (closure (range (v + w))) / 3
  have hη : 0 < η := by positivity
  obtain ⟨δ, P, hδ, hP, hshift⟩ := exists_relDense_shift hv t₀ hη
  refine not_tendsto_ergodicMean_zero_of_relDense hw.1 hδ hη hP (fun k ↦ ?_) hw.2.2
  obtain ⟨c, hc_mem, hc_close⟩ := hshift k
  refine ⟨c, hc_mem, fun t ht ↦ ?_⟩
  have hdist_vw : 3 * η ≤ ‖(v t + w t) - v t₀‖ := by
    rw [← dist_eq_norm, dist_comm]
    have := Metric.infDist_le_dist_of_mem (x := v t₀) (s := closure (range (v + w)))
      (subset_closure ⟨t, rfl⟩)
    simp only [Pi.add_apply] at this
    dsimp only [η]
    linarith
  have htri : ‖(v t + w t) - v t₀‖ ≤ ‖v t - v t₀‖ + ‖w t‖ := by
    calc ‖(v t + w t) - v t₀‖ = ‖(v t - v t₀) + w t‖ := by congr 1; abel
      _ ≤ ‖v t - v t₀‖ + ‖w t‖ := norm_add_le _ _
  have hclose := hc_close t ht
  linarith

private lemma totallyBounded_range_of_bohr {E : Type*} [NormedAddCommGroup E]
    {v : ℝ → E} (hv : IsBohrAlmostPeriodic v) : TotallyBounded (range v) := by
  refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
  classical
  obtain ⟨S, hS⟩ := hv.exists_finset_approx_translate (ε / 2) (half_pos hε)
  refine ⟨(S.image v : Set E), Finset.finite_toSet _, ?_⟩
  rintro _ ⟨r, rfl⟩
  obtain ⟨s, hsS, hd⟩ := hS r
  refine mem_iUnion₂.2 ⟨v s, Finset.mem_coe.2 (Finset.mem_image_of_mem v hsS), ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (by simpa only [zero_add] using hd 0 : ‖v r - v s‖ ≤ ε / 2).trans_lt (half_lt_self hε)

private lemma uniformEquicontinuous_of_isCompact_bohrClosure
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℝ → E → F} {Ω K : Set E}
    (hf_eq : ∀ L ⊆ Ω, IsCompact L → ∀ ε > 0, ∃ δ > 0,
      ∀ t : ℝ, ∀ x₁ ∈ L, ∀ x₂ ∈ L, ‖x₁ - x₂‖ ≤ δ → ‖f t x₁ - f t x₂‖ ≤ ε)
    (hK_sub : K ⊆ Ω) (hK_cpt : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Ω, ∀ y ∈ K, ‖x - y‖ ≤ δ → ‖f t x - f t y‖ ≤ ε := by
  by_contra hnot
  push Not at hnot
  choose t x hx y hy hxy hgt using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨y₀, hy₀K, φ, hφ_mono, hy_tend⟩ := hK_cpt.isSeqCompact hy
  have hdiff_tend : Tendsto (fun k : ℕ ↦ x (φ k) - y (φ k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    refine (hxy (φ k)).trans ?_
    have hk : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hx_tend : Tendsto (x ∘ φ) atTop (𝓝 y₀) := by
    simpa only [Function.comp_def, add_zero, add_sub_cancel] using hy_tend.add hdiff_tend
  let L : Set E := insert y₀ (range (x ∘ φ)) ∪ insert y₀ (range (y ∘ φ))
  have hL_cpt : IsCompact L :=
    hx_tend.isCompact_insert_range.union hy_tend.isCompact_insert_range
  have hL_sub : L ⊆ Ω := by
    rintro z (hz | hz)
    · rcases mem_insert_iff.1 hz with rfl | ⟨k, rfl⟩
      · exact hK_sub hy₀K
      · exact hx (φ k)
    · rcases mem_insert_iff.1 hz with rfl | ⟨k, rfl⟩
      · exact hK_sub hy₀K
      · exact hK_sub (hy (φ k))
  obtain ⟨δ, hδ, hδL⟩ := hf_eq L hL_sub hL_cpt ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hdistN : ‖x (φ N) - y (φ N)‖ ≤ δ := by
    refine (hxy (φ N)).trans ?_
    have h1 : (N : ℝ) ≤ (φ N : ℝ) := by exact_mod_cast hφ_mono.id_le N
    have h2 : 1 / ((N : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ).1 hN
      linarith
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans h2.le
  have hxL : x (φ N) ∈ L := Or.inl (mem_insert_of_mem _ ⟨N, rfl⟩)
  have hyL : y (φ N) ∈ L := Or.inr (mem_insert_of_mem _ ⟨N, rfl⟩)
  exact (hgt (φ N)).not_ge (hδL (t (φ N)) (x (φ N)) hxL (y (φ N)) hyL hdistN)

/-- **Nemytskii composition theorem for `PAP_U(ℝ × Ω; F)`** (Cieutat, Fatajou, N'Guérékata 2010,
Theorem 2.17): if `E` and `F` are Banach spaces, `f : ℝ → E → F` is uniformly pseudo almost
periodic on a closed set `Ω`, maps `ℝ × B` to bounded sets for every bounded `B ⊆ Ω`, and
`u : ℝ → E` is pseudo almost periodic with `range u ⊆ Ω`, then `t ↦ f t (u t)` is pseudo almost
periodic. -/
theorem IsUniformPseudoAlmostPeriodic.comp_pseudoAlmostPeriodic
    {E F : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → E → F} {Ω : Set E} (hf : IsUniformPseudoAlmostPeriodic f Ω)
    (hΩ : IsClosed Ω)
    (hbdd : ∀ B ⊆ Ω, Bornology.IsBounded B →
      Bornology.IsBounded (Function.uncurry f '' (univ ×ˢ B)))
    {u : ℝ → E} (hu : IsPseudoAlmostPeriodic u) (huΩ : range u ⊆ Ω) :
    IsPseudoAlmostPeriodic (fun t ↦ f t (u t)) := by
  let B : Set E := closure (range u)
  have hB_sub : B ⊆ Ω := hΩ.closure_subset_iff.2 huΩ
  have hB_bdd : Bornology.IsBounded B := hu.isBounded_range.closure
  obtain ⟨v, w, hv, hw, huvw⟩ := hu
  have hu_mem (t : ℝ) : u t ∈ B := subset_closure ⟨t, rfl⟩
  have hv_mem_B (t : ℝ) : v t ∈ B := by
    have hsub := range_bohrPart_subset_closure_range hv hw ⟨t, rfl⟩
    rwa [← huvw] at hsub
  let K : Set E := closure (range v)
  have hK_cpt : IsCompact K :=
    isCompact_iff_totallyBounded_isComplete.2
      ⟨(totallyBounded_range_of_bohr hv).closure, isClosed_closure.isComplete⟩
  have hK_sub : K ⊆ Ω :=
    hΩ.closure_subset_iff.2 fun _ ⟨t, ht⟩ ↦ ht ▸ hB_sub (hv_mem_B t)
  have hv_mem (t : ℝ) : v t ∈ K := subset_closure ⟨t, rfl⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hbdd B hB_sub hB_bdd)
  have hM_nn : 0 ≤ M :=
    (norm_nonneg (f 0 (u 0))).trans (hM _ ⟨(0, u 0), ⟨mem_univ 0, hu_mem 0⟩, rfl⟩)
  have hfv_pap : IsPseudoAlmostPeriodic (fun t ↦ f t (v t)) := by
    have happrox (n : ℕ) : ∃ F_n : ℝ → F, IsPseudoAlmostPeriodic F_n ∧
        ∀ t : ℝ, dist (f t (v t)) (F_n t) < (1 : ℝ) / ((n : ℝ) + 1) := by
      let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
      obtain ⟨δ, hδ, hδf⟩ := hf.2.2 K hK_sub hK_cpt (ε / 2) (by positivity)
      obtain ⟨s, hs⟩ := (isCompact_iff_isCompact_univ.1 hK_cpt).elim_nhds_subcover
        (fun x : K ↦ Metric.ball x δ) (fun x _ ↦ Metric.ball_mem_nhds x hδ)
      let φ : K → E → ℝ := fun x y ↦ max 0 (δ - dist y x.1)
      have hφ_cont (x : K) : Continuous (φ x) :=
        continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
      have hsum_cont : Continuous (fun y : E ↦ ∑ z ∈ s, φ z y) := by
        classical
        refine Finset.induction_on s continuous_zero fun z s' hzs' ih ↦ ?_
        have hstep : Continuous (fun y : E ↦ φ z y + ∑ w ∈ s', φ w y) := (hφ_cont z).add ih
        simpa only [Finset.sum_insert hzs'] using hstep
      have hS_pos (y : E) (hy : y ∈ K) : 0 < ∑ x ∈ s, φ x y := by
        obtain ⟨x₀, hx₀s, hyx₀⟩ := mem_iUnion₂.1 (hs.2 (mem_univ (⟨y, hy⟩ : K)))
        have hlt : dist y x₀.1 < δ := by simpa [Metric.mem_ball, Subtype.dist_eq] using hyx₀
        have hpos₀ : 0 < φ x₀ y := lt_max_of_lt_right (sub_pos.2 hlt)
        exact hpos₀.trans_le
          (Finset.single_le_sum (f := fun x : K ↦ φ x y) (fun x _ ↦ le_max_left 0 _) hx₀s)
      let ψ : K → E → ℝ := fun x y ↦ φ x y / ∑ z ∈ s, φ z y
      have hψ_contOn (x : K) : ContinuousOn (ψ x) K :=
        (hφ_cont x).continuousOn.div hsum_cont.continuousOn fun y hy ↦ (hS_pos y hy).ne'
      have hψ_bohr (x : K) : IsBohrAlmostPeriodic (fun t ↦ ψ x (v t)) :=
        isBohrAlmostPeriodic_comp_uniformContinuousOn hv (fun _ ⟨t, ht⟩ ↦ ht ▸ hv_mem t)
          (hK_cpt.uniformContinuousOn_of_continuous (hψ_contOn x))
      refine ⟨fun t ↦ ∑ x ∈ s, ψ x (v t) • f t x.1, ?_, fun t ↦ ?_⟩
      · classical
        refine Finset.induction_on s (by simp)
          fun x s' hxs' ih ↦ ?_
        have hstep :=
          ((hψ_bohr x).isPseudoAlmostPeriodic.smul_fun (hf.2.1 x.1 (hK_sub x.2))).add ih
        convert hstep using 1
        ext t
        exact Finset.sum_insert hxs'
      · have hsum_one : ∑ x ∈ s, ψ x (v t) = 1 := by
          simp only [ψ, ← Finset.sum_div]
          exact div_self (hS_pos (v t) (hv_mem t)).ne'
        have hrewrite : f t (v t) - ∑ x ∈ s, ψ x (v t) • f t x.1 =
            ∑ x ∈ s, ψ x (v t) • (f t (v t) - f t x.1) := by
          calc f t (v t) - ∑ x ∈ s, ψ x (v t) • f t x.1
              = (∑ x ∈ s, ψ x (v t)) • f t (v t) - ∑ x ∈ s, ψ x (v t) • f t x.1 := by
                  rw [hsum_one, one_smul]
            _ = ∑ x ∈ s, (ψ x (v t) • f t (v t) - ψ x (v t) • f t x.1) := by
                  rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            _ = ∑ x ∈ s, ψ x (v t) • (f t (v t) - f t x.1) := by
                  refine Finset.sum_congr rfl fun x _ ↦ (smul_sub _ _ _).symm
        rw [dist_eq_norm, hrewrite]
        have hterm (x : K) (_ : x ∈ s) :
            ‖ψ x (v t) • (f t (v t) - f t x.1)‖ ≤ ψ x (v t) * (ε / 2) := by
          have hψ_nn : 0 ≤ ψ x (v t) := div_nonneg (le_max_left 0 _) (hS_pos (v t) (hv_mem t)).le
          rw [norm_smul, Real.norm_of_nonneg hψ_nn]
          by_cases hφ0 : φ x (v t) = 0
          · simp [ψ, hφ0]
          · have hφ_pos : 0 < φ x (v t) := lt_of_le_of_ne (le_max_left 0 _) (Ne.symm hφ0)
            have hdist_le : ‖v t - x.1‖ ≤ δ := by
              have : 0 < δ - dist (v t) x.1 := by simpa [φ, lt_max_iff] using hφ_pos
              rw [← dist_eq_norm]; linarith
            exact mul_le_mul_of_nonneg_left (hδf t (v t) (hv_mem t) x.1 x.2 hdist_le) hψ_nn
        calc ‖∑ x ∈ s, ψ x (v t) • (f t (v t) - f t x.1)‖
            ≤ ∑ x ∈ s, ‖ψ x (v t) • (f t (v t) - f t x.1)‖ := norm_sum_le _ _
          _ ≤ ∑ x ∈ s, ψ x (v t) * (ε / 2) := Finset.sum_le_sum hterm
          _ = (∑ x ∈ s, ψ x (v t)) * (ε / 2) := (Finset.sum_mul _ _ _).symm
          _ = ε / 2 := by rw [hsum_one, one_mul]
          _ < ε := half_lt_self (by positivity)
    choose F_n hF_pap hF_dist using happrox
    refine isPseudoAlmostPeriodic_of_tendstoUniformly hF_pap
      (Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine Filter.eventually_atTop.2 ⟨N, fun n hn t ↦ ?_⟩
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have := (div_lt_iff₀ hε).1 hN
      nlinarith
    exact (hF_dist n t).trans h1
  let r : ℝ → F := fun t ↦ f t (u t) - f t (v t)
  have hu_cont : Continuous u := huvw ▸ (isBohrAlmostPeriodic_iff.1 hv).1.add hw.1
  have hr_cont : Continuous r :=
    (hf.1.comp_continuous (continuous_id.prodMk hu_cont)
      fun t ↦ ⟨mem_univ t, huΩ ⟨t, rfl⟩⟩).sub
      (hf.1.comp_continuous (continuous_id.prodMk (isBohrAlmostPeriodic_iff.1 hv).1)
        fun t ↦ ⟨mem_univ t, hK_sub (hv_mem t)⟩)
  have hr_bdd : Bornology.IsBounded (range r) := isBounded_iff_forall_norm_le.2 ⟨2 * M, by
    rintro _ ⟨t, rfl⟩
    calc ‖r t‖ ≤ ‖f t (u t)‖ + ‖f t (v t)‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM _ ⟨(t, u t), mk_mem_prod (mem_univ t) (hu_mem t), rfl⟩)
          (hM _ ⟨(t, v t), mk_mem_prod (mem_univ t) (hv_mem_B t), rfl⟩)
      _ = 2 * M := (two_mul M).symm⟩
  have hr_erg : IsErgodicPerturbation r := by
    refine ⟨hr_cont, hr_bdd, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδf⟩ := uniformEquicontinuous_of_isCompact_bohrClosure hf.2.2 hK_sub hK_cpt
      (by positivity : 0 < ε / 2)
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1 hw.2.2 (ε * δ / (4 * (M + 1))) (by positivity)
    refine ⟨max R₀ 1, fun T hT ↦ ?_⟩
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hT)
    have hw_mean : (2 * T)⁻¹ * ∫ t in (-T)..T, ‖w t‖ < ε * δ / (4 * (M + 1)) := by
      have := hR₀ T ((le_max_left R₀ 1).trans hT)
      have hnn : 0 ≤ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖w t‖ :=
        mul_nonneg (inv_nonneg.2 (by linarith))
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
    have hpt (t : ℝ) : ‖r t‖ ≤ ε / 2 + (2 * (M + 1) / δ) * ‖w t‖ := by
      by_cases hwt : ‖w t‖ ≤ δ
      · have hdiff : u t - v t = w t := by
          have hpt' : u t = (v + w) t := congrFun huvw t
          simp only [Pi.add_apply] at hpt'
          exact sub_eq_of_eq_add' hpt'
        have h1 : ‖r t‖ ≤ ε / 2 := hδf t (u t) (huΩ ⟨t, rfl⟩) (v t) (hv_mem t) (by rwa [hdiff])
        have h2 : 0 ≤ (2 * (M + 1) / δ) * ‖w t‖ := by positivity
        linarith
      · push Not at hwt
        have h1 : ‖r t‖ ≤ 2 * (M + 1) := by
          calc ‖r t‖ ≤ ‖f t (u t)‖ + ‖f t (v t)‖ := norm_sub_le _ _
            _ ≤ M + M := add_le_add (hM _ ⟨(t, u t), mk_mem_prod (mem_univ t) (hu_mem t), rfl⟩)
                (hM _ ⟨(t, v t), mk_mem_prod (mem_univ t) (hv_mem_B t), rfl⟩)
            _ ≤ 2 * (M + 1) := by linarith
        have h2 : 2 * (M + 1) ≤ (2 * (M + 1) / δ) * ‖w t‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          nlinarith
        linarith
    have hmono : (∫ t in (-T)..T, ‖r t‖) ≤ ∫ t in (-T)..T, (ε / 2 + (2 * (M + 1) / δ) * ‖w t‖) :=
      intervalIntegral.integral_mono_on (by linarith) (hr_cont.norm.intervalIntegrable (-T) T)
        ((continuous_const.add (continuous_const.mul hw.1.norm)).intervalIntegrable (-T) T)
        fun t _ ↦ hpt t
    have hint_rhs : (∫ t in (-T)..T, (ε / 2 + (2 * (M + 1) / δ) * ‖w t‖)) =
        2 * T * (ε / 2) + (2 * (M + 1) / δ) * ∫ t in (-T)..T, ‖w t‖ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hw.1.norm.const_mul _).intervalIntegrable (-T) T), intervalIntegral.integral_const_mul]
      simp [sub_neg_eq_add, two_mul]; ring
    have hnn : 0 ≤ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖r t‖ :=
      mul_nonneg (inv_nonneg.2 (by linarith))
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    calc (2 * T)⁻¹ * ∫ t in (-T)..T, ‖r t‖
        ≤ (2 * T)⁻¹ * (2 * T * (ε / 2) + (2 * (M + 1) / δ) * ∫ t in (-T)..T, ‖w t‖) := by
          gcongr; linarith
      _ = ε / 2 + (2 * (M + 1) / δ) * ((2 * T)⁻¹ * ∫ t in (-T)..T, ‖w t‖) := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]; ring
      _ < ε / 2 + (2 * (M + 1) / δ) * (ε * δ / (4 * (M + 1))) := by gcongr
      _ = ε := by field_simp; ring
  have hdecomp : (fun t ↦ f t (u t)) = (fun t ↦ f t (v t)) + r := by
    ext t; simp [r]
  rw [hdecomp]
  exact hfv_pap.add hr_erg.isPseudoAlmostPeriodic

/-- **Delay composition theorem for `PAP`**: if `ψ : ℝ → ℝ` is pseudo almost periodic and
uniformly continuous, and `τ : ℝ → ℝ` is pseudo almost periodic, then `t ↦ ψ (t - τ t)` is pseudo
almost periodic. -/
theorem IsPseudoAlmostPeriodic.comp_sub_delay
    {ψ τ : ℝ → ℝ} (hψ : IsPseudoAlmostPeriodic ψ) (hψ_uc : UniformContinuous ψ)
    (hτ : IsPseudoAlmostPeriodic τ) :
    IsPseudoAlmostPeriodic (fun t ↦ ψ (t - τ t)) := by
  let h : ℝ → ℝ → ℝ := fun t z ↦ ψ (t - z)
  have hh_unif : IsUniformPseudoAlmostPeriodic h univ := by
    refine ⟨((IsPseudoAlmostPeriodic.continuous hψ).comp
      (continuous_fst.sub continuous_snd)).continuousOn,
      fun z _ ↦ hψ.comp_sub_right z, fun _ _ _ ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδψ⟩ := Metric.uniformContinuous_iff.1 hψ_uc ε hε
    refine ⟨δ / 2, by positivity, fun t z₁ _ z₂ _ hz ↦ ?_⟩
    rw [← dist_eq_norm]
    refine (hδψ ?_).le
    rw [Real.dist_eq, show (t - z₁) - (t - z₂) = -(z₁ - z₂) by ring, abs_neg]
    rw [Real.norm_eq_abs] at hz
    linarith
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hψ.isBounded_range
  refine hh_unif.comp_pseudoAlmostPeriodic isClosed_univ (fun _ _ _ ↦ ?_) hτ (subset_univ _)
  refine isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩
  rintro _ ⟨⟨t, z⟩, _, rfl⟩
  exact hM _ ⟨t - z, rfl⟩

end Composition

end ODE
