/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Topological.Unpredictable
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponentially Filtered Unpredictable Functions and Expanding Horseshoe Coding

This module constructs piecewise-smooth, globally Lipschitz, bounded, unpredictable functions in
Banach spaces via exponential convolution filtering of discrete unpredictable sequences, and proves
general contracting two-branch horseshoe coding and iterate-2 orbit lifting theorems yielding
two-sided unpredictable orbits.

## Main declarations

* `Dynamics.stepOfSeq` (`_def`, `_int`, `_eq_of_mem_Ico`), `Dynamics.expFilteredStep` (`_def`,
  `_zero`), `Dynamics.integrableOn_expFilteredStep`, `Dynamics.norm_expFilteredStep_le`,
  `Dynamics.expFilteredStep_mem_Icc_of_mem_Icc`, `Dynamics.isBounded_range_expFilteredStep`,
  `Dynamics.expFilteredStep_comp_add_int`, `Dynamics.hasDerivAt_expFilteredStep_of_mem_Ioo`,
  `Dynamics.lipschitzWith_expFilteredStep`, `Dynamics.uniformContinuous_expFilteredStep`,
  `Dynamics.continuous_expFilteredStep`, `Dynamics.isPoissonStableAlong_expFilteredStep`,
  `Dynamics.hasUnpredictabilityPropertyAlong_expFilteredStep`,
  `Dynamics.isUnpredictable_expFilteredStep`.
* `Dynamics.exists_twoSided_orbit_unpredictable_of_twoBranch_expanding`,
  `Dynamics.exists_twoSided_orbit_unpredictable_of_iterate_two`.
-/

public section

namespace Dynamics

open Filter Set MeasureTheory
open scoped Topology

/-! ### Piecewise-Constant Step Function and Exponential Filter -/

section StepAndFilter

/-- Piecewise-constant step function on `ℝ` associated with a two-sided sequence `ψ : ℤ → α`,
defined by `t ↦ ψ ⌊t⌋`. -/
noncomputable def stepOfSeq {α : Type*} (ψ : ℤ → α) (t : ℝ) : α :=
  ψ ⌊t⌋

/-- Definitional unfolding of `Dynamics.stepOfSeq`. -/
theorem stepOfSeq_def {α : Type*} (ψ : ℤ → α) (t : ℝ) :
    stepOfSeq ψ t = ψ ⌊t⌋ := by rfl

/-- `Dynamics.stepOfSeq` agrees with `ψ` at every integer point. -/
@[simp] theorem stepOfSeq_int {α : Type*} (ψ : ℤ → α) (n : ℤ) :
    stepOfSeq ψ (n : ℝ) = ψ n := by
  rw [stepOfSeq_def, Int.floor_intCast]

/-- On each half-open unit interval `[n, n + 1)`, `Dynamics.stepOfSeq ψ` takes the constant value
`ψ n`. -/
theorem stepOfSeq_eq_of_mem_Ico {α : Type*} (ψ : ℤ → α) {n : ℤ} {t : ℝ}
    (ht : t ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1)) :
    stepOfSeq ψ t = ψ n := by
  rw [stepOfSeq_def, Int.floor_eq_iff.mpr ht]

/-- Exponentially filtered continuous-time function associated with decay rate `α : ℝ` and
two-sided sequence `ψ : ℤ → E`:
`t ↦ ∫ s in Set.Iic t, Real.exp (-α * (t - s)) • stepOfSeq ψ s`. -/
noncomputable def expFilteredStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (ψ : ℤ → E) (t : ℝ) : E :=
  ∫ s in Set.Iic t, Real.exp (-α * (t - s)) • stepOfSeq ψ s

/-- Definitional unfolding of `Dynamics.expFilteredStep`. -/
theorem expFilteredStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (ψ : ℤ → E) (t : ℝ) :
    expFilteredStep α ψ t = ∫ s in Set.Iic t, Real.exp (-α * (t - s)) • stepOfSeq ψ s := by rfl

/-- Filtering the zero sequence yields `0`. -/
@[simp] theorem expFilteredStep_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α t : ℝ) : expFilteredStep α (fun _ : ℤ ↦ (0 : E)) t = 0 := by
  simp only [expFilteredStep_def, stepOfSeq_def, smul_zero, integral_zero]

private lemma stronglyMeasurable_stepOfSeq {E : Type*} [TopologicalSpace E] (ψ : ℤ → E) :
    StronglyMeasurable (stepOfSeq ψ) :=
  (StronglyMeasurable.of_discrete (f := ψ)).comp_measurable Int.measurable_floor

private lemma exp_neg_mul_sub_eq (α t s : ℝ) :
    Real.exp (-α * (t - s)) = Real.exp (-α * t) * Real.exp (α * s) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma integrableOn_exp_neg_sub_Iic {α : ℝ} (hα : 0 < α) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-α * (t - s))) (Set.Iic t) := by
  simp_rw [exp_neg_mul_sub_eq]
  exact (integrableOn_exp_mul_Iic hα t).const_mul (Real.exp (-α * t))

private lemma integral_exp_neg_sub_Iic {α : ℝ} (hα : 0 < α) (t : ℝ) :
    ∫ s in Set.Iic t, Real.exp (-α * (t - s)) = 1 / α := by
  simp_rw [exp_neg_mul_sub_eq]
  rw [integral_const_mul, integral_exp_mul_Iic hα t, ← mul_div_assoc, ← Real.exp_add,
    show -α * t + α * t = 0 by ring, Real.exp_zero]

private lemma integrableOn_exp_mul_stepOfSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α M : ℝ} {ψ : ℤ → E} (hα : 0 < α) (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (α * s) • stepOfSeq ψ s) (Set.Iic t) := by
  have hmeas : StronglyMeasurable fun s : ℝ ↦ Real.exp (α * s) • stepOfSeq ψ s :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (α * s)).stronglyMeasurable.smul
      (stronglyMeasurable_stepOfSeq ψ)
  refine ((integrableOn_exp_mul_Iic hα t).const_mul M).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with s
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hψ ⌊s⌋) (Real.exp_pos _).le

private lemma expFilteredStep_eq_smul_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) (ψ : ℤ → E) (t : ℝ) :
    expFilteredStep α ψ t =
      Real.exp (-α * t) • ∫ s in Set.Iic t, Real.exp (α * s) • stepOfSeq ψ s := by
  rw [expFilteredStep_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
  rw [smul_smul, ← exp_neg_mul_sub_eq]

private lemma setIntegral_comp_add_right_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t d : ℝ) :
    (∫ s in Set.Iic t, f (s + d)) = ∫ s in Set.Iic (t + d), f s := by
  have hA : MeasurableEmbedding fun s : ℝ ↦ s + d :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hpre : (fun s : ℝ ↦ s + d) ⁻¹' Set.Iic (t + d) = Set.Iic t := by
    ext s; simp only [Set.mem_preimage, Set.mem_Iic, add_le_add_iff_right]
  calc
    (∫ s in Set.Iic t, f (s + d))
        = ∫ s in (fun s : ℝ ↦ s + d) ⁻¹' Set.Iic (t + d), f (s + d) := by rw [hpre]
    _ = ∫ s in Set.Iic (t + d), f s ∂Measure.map (fun s ↦ s + d) volume :=
        (hA.setIntegral_map f (Set.Iic (t + d))).symm
    _ = ∫ s in Set.Iic (t + d), f s := by rw [map_add_right_eq_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `α > 0` and a norm-bounded sequence `ψ : ℤ → E`, the exponential-filter integrand is
integrable on `(-∞, t]` for every `t : ℝ`. -/
theorem integrableOn_expFilteredStep {α M : ℝ} {ψ : ℤ → E} (hα : 0 < α)
    (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) (t : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-α * (t - s)) • stepOfSeq ψ s) (Set.Iic t) := by
  have hmeas : StronglyMeasurable fun s : ℝ ↦ Real.exp (-α * (t - s)) • stepOfSeq ψ s :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-α * (t - s))).stronglyMeasurable.smul
      (stronglyMeasurable_stepOfSeq ψ)
  refine ((integrableOn_exp_neg_sub_Iic hα t).const_mul M).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with s
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hψ ⌊s⌋) (Real.exp_pos _).le

/-- Uniform norm bound `‖expFilteredStep α ψ t‖ ≤ M / α` for `α > 0` and `‖ψ i‖ ≤ M`. -/
theorem norm_expFilteredStep_le {α M : ℝ} {ψ : ℤ → E} (hα : 0 < α)
    (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) (t : ℝ) :
    ‖expFilteredStep α ψ t‖ ≤ M / α := by
  rw [expFilteredStep_def]
  have hle : ‖∫ s in Set.Iic t, Real.exp (-α * (t - s)) • stepOfSeq ψ s‖ ≤
      ∫ s in Set.Iic t, M * Real.exp (-α * (t - s)) := by
    refine norm_integral_le_of_norm_le ((integrableOn_exp_neg_sub_Iic hα t).const_mul M) ?_
    filter_upwards with s
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ ⌊s⌋) (Real.exp_pos _).le
  calc
    ‖∫ s in Set.Iic t, Real.exp (-α * (t - s)) • stepOfSeq ψ s‖
        ≤ ∫ s in Set.Iic t, M * Real.exp (-α * (t - s)) := hle
    _ = M * ∫ s in Set.Iic t, Real.exp (-α * (t - s)) := integral_const_mul M _
    _ = M / α := by rw [integral_exp_neg_sub_Iic hα t]; ring

/-- If a real sequence `ψ : ℤ → ℝ` takes values in `[a, b]` and `α > 0`, then `expFilteredStep α ψ`
takes values in `[a / α, b / α]`. -/
theorem expFilteredStep_mem_Icc_of_mem_Icc {α a b : ℝ} {ψ : ℤ → ℝ} (hα : 0 < α)
    (hψ : ∀ i : ℤ, ψ i ∈ Set.Icc a b) (t : ℝ) :
    expFilteredStep α ψ t ∈ Set.Icc (a / α) (b / α) := by
  have hbound : ∀ i : ℤ, ‖ψ i‖ ≤ max |a| |b| := fun i ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hψ i).1, neg_abs_le a, le_max_left |a| |b|],
      by linarith [(hψ i).2, le_abs_self b, le_max_right |a| |b|]⟩
  have hint := integrableOn_expFilteredStep hα hbound t
  rw [expFilteredStep_def]
  refine ⟨?_, ?_⟩
  · have hlo := setIntegral_mono_on ((integrableOn_exp_neg_sub_Iic hα t).mul_const a) hint
      measurableSet_Iic fun s _ ↦ mul_le_mul_of_nonneg_left (hψ ⌊s⌋).1 (Real.exp_pos _).le
    rwa [integral_mul_const, integral_exp_neg_sub_Iic hα t, one_div_mul_eq_div] at hlo
  · have hhi := setIntegral_mono_on hint ((integrableOn_exp_neg_sub_Iic hα t).mul_const b)
      measurableSet_Iic fun s _ ↦ mul_le_mul_of_nonneg_left (hψ ⌊s⌋).2 (Real.exp_pos _).le
    rwa [integral_mul_const, integral_exp_neg_sub_Iic hα t, one_div_mul_eq_div] at hhi

/-- For `α > 0` and a norm-bounded sequence `ψ : ℤ → E`, `expFilteredStep α ψ` has bounded range. -/
theorem isBounded_range_expFilteredStep {α M : ℝ} {ψ : ℤ → E} (hα : 0 < α)
    (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) :
    Bornology.IsBounded (Set.range (expFilteredStep α ψ)) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  refine ⟨M / α, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_expFilteredStep_le hα hψ t

/-- Shifting the argument of `Dynamics.expFilteredStep` by an integer `k` shifts the sequence `ψ`
by `k`. -/
theorem expFilteredStep_comp_add_int (α : ℝ) (ψ : ℤ → E) (t : ℝ) (k : ℤ) :
    expFilteredStep α ψ (t + (k : ℝ)) = expFilteredStep α (fun i ↦ ψ (i + k)) t := by
  rw [expFilteredStep_def, expFilteredStep_def, ← setIntegral_comp_add_right_Iic _ t (k : ℝ)]
  refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
  rw [stepOfSeq_def, stepOfSeq_def, Int.floor_add_intCast,
    show t + (k : ℝ) - (s + (k : ℝ)) = t - s by ring]

private lemma norm_expFilteredStep_sub_le_of_le {α M : ℝ} {ψ : ℤ → E} (hα : 0 < α)
    (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    ‖expFilteredStep α ψ t₂ - expFilteredStep α ψ t₁‖ ≤ 2 * M * (t₂ - t₁) := by
  set g : ℝ → E := fun s ↦ Real.exp (α * s) • stepOfSeq ψ s
  have hdiff_int : (∫ s in Set.Iic t₂, g s) =
      (∫ s in Set.Iic t₁, g s) + ∫ s in t₁..t₂, g s :=
    eq_add_of_sub_eq' (intervalIntegral.integral_Iic_sub_Iic
      (integrableOn_exp_mul_stepOfSeq hα hψ t₁) (integrableOn_exp_mul_stepOfSeq hα hψ t₂))
  have hsplit : expFilteredStep α ψ t₂ - expFilteredStep α ψ t₁ =
      (Real.exp (-α * (t₂ - t₁)) - 1) • expFilteredStep α ψ t₁ +
        ∫ s in t₁..t₂, Real.exp (-α * (t₂ - s)) • stepOfSeq ψ s := by
    rw [expFilteredStep_eq_smul_integral α ψ t₂, hdiff_int, smul_add,
      ← intervalIntegral.integral_smul]
    have h1 : Real.exp (-α * t₂) • ∫ s in Set.Iic t₁, g s =
        Real.exp (-α * (t₂ - t₁)) • expFilteredStep α ψ t₁ := by
      rw [expFilteredStep_eq_smul_integral α ψ t₁, smul_smul, ← Real.exp_add]; congr 2; ring
    have h2 : (∫ s in t₁..t₂, Real.exp (-α * t₂) • g s) =
        ∫ s in t₁..t₂, Real.exp (-α * (t₂ - s)) • stepOfSeq ψ s :=
      intervalIntegral.integral_congr fun s _ ↦ by
        simp only [g, smul_smul, ← exp_neg_mul_sub_eq]
    rw [h1, h2, sub_smul, one_smul, add_sub_right_comm]
  rw [hsplit]
  have hu_nn : 0 ≤ α * (t₂ - t₁) := mul_nonneg hα.le (sub_nonneg.mpr hle)
  have hexp_abs : |Real.exp (-α * (t₂ - t₁)) - 1| ≤ α * (t₂ - t₁) := by
    have hle1 : Real.exp (-α * (t₂ - t₁)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hge1 : 1 - α * (t₂ - t₁) ≤ Real.exp (-α * (t₂ - t₁)) := by
      linarith [Real.add_one_le_exp (-α * (t₂ - t₁))]
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]; linarith
  have hterm1 : ‖(Real.exp (-α * (t₂ - t₁)) - 1) • expFilteredStep α ψ t₁‖ ≤ M * (t₂ - t₁) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hprod := mul_le_mul hexp_abs (norm_expFilteredStep_le hα hψ t₁) (norm_nonneg _) hu_nn
    have hcancel : α * (t₂ - t₁) * (M / α) = M * (t₂ - t₁) := by field_simp
    linarith
  have hterm2 : ‖∫ s in t₁..t₂, Real.exp (-α * (t₂ - s)) • stepOfSeq ψ s‖ ≤ M * (t₂ - t₁) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := t₁) (b := t₂) (f := fun s ↦ Real.exp (-α * (t₂ - s)) • stepOfSeq ψ s) fun s hs ↦ by
        rw [Set.uIoc_of_le hle] at hs
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-α * (t₂ - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
        exact (mul_le_of_le_one_left (norm_nonneg _) hexp_le).trans (hψ ⌊s⌋)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at h
  linarith [norm_add_le ((Real.exp (-α * (t₂ - t₁)) - 1) • expFilteredStep α ψ t₁)
    (∫ s in t₁..t₂, Real.exp (-α * (t₂ - s)) • stepOfSeq ψ s)]

private lemma norm_expFilteredStep_sub_le {α M : ℝ} {ψ : ℤ → E} (hα : 0 < α)
    (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) (t₁ t₂ : ℝ) :
    ‖expFilteredStep α ψ t₂ - expFilteredStep α ψ t₁‖ ≤ 2 * M * |t₂ - t₁| := by
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact norm_expFilteredStep_sub_le_of_le hα hψ hle
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact norm_expFilteredStep_sub_le_of_le hα hψ hle

/-- For `α > 0` and `‖ψ i‖ ≤ M`, `Dynamics.expFilteredStep α ψ` is globally `(2 * M)`-Lipschitz. -/
theorem lipschitzWith_expFilteredStep {α M : ℝ} {ψ : ℤ → E} (hα : 0 < α)
    (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) :
    LipschitzWith (Real.toNNReal (2 * M)) (expFilteredStep α ψ) := by
  have hM : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hψ 0)
  refine LipschitzWith.of_dist_le_mul fun t₂ t₁ ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by linarith)]
  exact norm_expFilteredStep_sub_le hα hψ t₁ t₂

/-- For `α > 0` and a norm-bounded sequence `ψ`, `Dynamics.expFilteredStep α ψ` is uniformly
continuous. -/
theorem uniformContinuous_expFilteredStep {α M : ℝ} {ψ : ℤ → E} (hα : 0 < α)
    (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) :
    UniformContinuous (expFilteredStep α ψ) :=
  (lipschitzWith_expFilteredStep hα hψ).uniformContinuous

/-- For `α > 0` and a norm-bounded sequence `ψ`, `Dynamics.expFilteredStep α ψ` is continuous. -/
theorem continuous_expFilteredStep {α M : ℝ} {ψ : ℤ → E} (hα : 0 < α)
    (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) :
    Continuous (expFilteredStep α ψ) :=
  (uniformContinuous_expFilteredStep hα hψ).continuous

/-- On every open unit interval `(n, n + 1)`, `Dynamics.expFilteredStep α ψ` is differentiable with
derivative `-α • expFilteredStep α ψ t + ψ n`. -/
theorem hasDerivAt_expFilteredStep_of_mem_Ioo [CompleteSpace E] {α M : ℝ} {ψ : ℤ → E}
    (hα : 0 < α) (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) {n : ℤ} {t : ℝ}
    (ht : t ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :
    HasDerivAt (expFilteredStep α ψ) (-α • expFilteredStep α ψ t + ψ n) t := by
  set g : ℝ → E := fun s ↦ Real.exp (α * s) • stepOfSeq ψ s
  have hrepr : expFilteredStep α ψ = fun x : ℝ ↦
      Real.exp (-α * x) • ((∫ s in Set.Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..x, g s) := by
    ext x; rw [expFilteredStep_eq_smul_integral α ψ x]
    congr 1
    exact eq_add_of_sub_eq' (intervalIntegral.integral_Iic_sub_Iic
      (integrableOn_exp_mul_stepOfSeq hα hψ 0) (integrableOn_exp_mul_stepOfSeq hα hψ x))
  have hg_int : IntervalIntegrable g volume 0 t := by
    have h0 := integrableOn_exp_mul_stepOfSeq hα hψ (max 0 t)
    exact ⟨h0.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr (le_max_right 0 t))),
      h0.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr (le_max_left 0 t)))⟩
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (α * s)).stronglyMeasurable.smul
      (stronglyMeasurable_stepOfSeq ψ)).stronglyMeasurableAtFilter
  have hg_cont : ContinuousAt g t := by
    have heq : g =ᶠ[𝓝 t] fun s : ℝ ↦ Real.exp (α * s) • ψ n := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [g, stepOfSeq_eq_of_mem_Ico ψ ⟨hs.1.le, hs.2⟩]
    exact ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (α * s) • ψ n).continuousAt).congr
      heq.symm
  have hF_deriv : HasDerivAt (fun x : ℝ ↦ (∫ s in Set.Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..x, g s)
      (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_cont).const_add _
  have hexp_deriv : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x)) (-α * Real.exp (-α * t)) t := by
    have hd := ((hasDerivAt_id t).const_mul (-α)).exp
    have hfn : (fun x : ℝ ↦ Real.exp (-α * id x)) = fun x : ℝ ↦ Real.exp (-α * x) := rfl
    rw [hfn] at hd
    exact hd.congr_deriv (by simp only [id_eq]; ring)
  rw [hrepr]
  refine (hexp_deriv.smul hF_deriv).congr_deriv ?_
  dsimp only
  have hgt : Real.exp (-α * t) • g t = ψ n := by
    simp only [g, stepOfSeq_eq_of_mem_Ico ψ ⟨ht.1.le, ht.2⟩, smul_smul, ← Real.exp_add,
      show -α * t + α * t = 0 by ring, Real.exp_zero, one_smul]
  rw [hgt, mul_smul, add_comm]

/-- Exponential filtering transfers discrete Poisson stability along `p : ℕ → ℤ` to continuous-time
Poisson stability along `n ↦ (p n : ℝ)`. -/
theorem isPoissonStableAlong_expFilteredStep {α M : ℝ} {ψ : ℤ → E} {p : ℕ → ℤ}
    (hα : 0 < α) (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) (hp : IsPoissonStableSeqAlong ψ p) :
    IsPoissonStableAlong (expFilteredStep α ψ) (fun n ↦ (p n : ℝ)) := by
  obtain ⟨hp_tend, hp_ps⟩ := isPoissonStableSeqAlong_iff.mp hp
  have hM : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hψ 0)
  rw [isPoissonStableAlong_iff_forall_Icc]
  refine ⟨tendsto_intCast_atTop_atTop.comp hp_tend, fun a b ↦
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  have hlim_tail : Tendsto (fun R : ℝ ↦ ((2 * M + 1) / α) * Real.exp (-α * R)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul ((2 * M + 1) / α)
  obtain ⟨R, hR_nn, hR_lt⟩ : ∃ R : ℝ, 0 ≤ R ∧ ((2 * M + 1) / α) * Real.exp (-α * R) < ε / 2 :=
    ((eventually_ge_atTop (0 : ℝ)).and
      ((tendsto_order.mp hlim_tail).2 (ε / 2) (half_pos hε))).exists
  set L : ℝ := a - R; set S : Finset ℤ := Finset.Icc ⌊L⌋ ⌊b⌋
  have hfin : ∀ᶠ n in atTop, ∀ i ∈ S, ‖ψ (i + p n) - ψ i‖ < α * ε / 2 :=
    S.eventually_all.mpr fun i _ ↦
      let ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hp_ps i) (α * ε / 2) (by positivity)
      eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa only [dist_eq_norm] using hN n hn⟩
  filter_upwards [hfin] with n hn t ht
  rw [dist_comm, dist_eq_norm, expFilteredStep_comp_add_int, expFilteredStep_def,
    expFilteredStep_def]
  have hint1 := integrableOn_expFilteredStep hα (fun i ↦ hψ (i + p n)) t
  have hint2 := integrableOn_expFilteredStep hα hψ t
  set h : ℝ → E := fun s ↦ Real.exp (-α * (t - s)) •
    (stepOfSeq (fun i ↦ ψ (i + p n)) s - stepOfSeq ψ s)
  have hfun_eq : ∀ s : ℝ, Real.exp (-α * (t - s)) • stepOfSeq (fun i ↦ ψ (i + p n)) s -
      Real.exp (-α * (t - s)) • stepOfSeq ψ s = h s := fun s ↦ by simp only [h, smul_sub]
  have hh_int : IntegrableOn h (Set.Iic t) :=
    (hint1.sub hint2).congr_fun (fun s _ ↦ hfun_eq s) measurableSet_Iic
  have hLt : L ≤ t := by linarith [ht.1]
  rw [← integral_sub hint1 hint2, setIntegral_congr_fun measurableSet_Iic fun s _ ↦ hfun_eq s,
    ← Set.Iic_union_Ioc_eq_Iic hLt,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hh_int.mono_set (Set.Iic_subset_Iic.mpr hLt)) (hh_int.mono_set Set.Ioc_subset_Iic_self)]
  have htail_bound : ‖∫ s in Set.Iic L, h s‖ < ε / 2 := by
    have hnorm_le : ‖∫ s in Set.Iic L, h s‖ ≤
        ∫ s in Set.Iic L, (2 * M) * Real.exp (-α * (t - s)) := by
      refine norm_integral_le_of_norm_le
        (IntegrableOn.mono_set ((integrableOn_exp_neg_sub_Iic hα t).const_mul (2 * M))
          (Set.Iic_subset_Iic.mpr hLt)) (Eventually.of_forall fun s ↦ ?_)
      simp only [h, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), stepOfSeq_def,
        mul_comm (2 * M)]
      exact mul_le_mul_of_nonneg_left
        (by linarith [norm_sub_le (ψ (⌊s⌋ + p n)) (ψ ⌊s⌋), hψ (⌊s⌋ + p n), hψ ⌊s⌋])
        (Real.exp_pos _).le
    have hval : ∫ s in Set.Iic L, (2 * M) * Real.exp (-α * (t - s)) =
        (2 * M / α) * Real.exp (-α * (t - L)) := by
      simp_rw [exp_neg_mul_sub_eq, ← mul_assoc]
      rw [integral_const_mul, integral_exp_mul_Iic hα L]; ring
    have h1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [ht.1] : -α * (t - L) ≤ -α * R))
      (div_nonneg (by linarith : 0 ≤ 2 * M) hα.le)
    have hM_lt := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith : 2 * M < 2 * M + 1)
      hα) (Real.exp_pos (-α * R))
    linarith
  have hmain_bound : ‖∫ s in Set.Ioc L t, h s‖ ≤ ε / 2 := by
    have hnorm_le : ‖∫ s in Set.Ioc L t, h s‖ ≤
        ∫ s in Set.Ioc L t, (α * ε / 2) * Real.exp (-α * (t - s)) := by
      refine norm_integral_le_of_norm_le
        (IntegrableOn.mono_set ((integrableOn_exp_neg_sub_Iic hα t).const_mul (α * ε / 2))
          Set.Ioc_subset_Iic_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [h, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), stepOfSeq_def,
        mul_comm (α * ε / 2)]
      exact mul_le_mul_of_nonneg_left
        (hn ⌊s⌋ (Finset.mem_Icc.mpr ⟨Int.floor_mono hs.1.le, Int.floor_mono (hs.2.trans ht.2)⟩)).le
        (Real.exp_pos _).le
    have hmono := setIntegral_mono_set (s := Set.Ioc L t)
      ((integrableOn_exp_neg_sub_Iic hα t).const_mul (α * ε / 2))
      (Eventually.of_forall fun s ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
      (Eventually.of_forall Set.Ioc_subset_Iic_self)
    have hrhs : ∫ s in Set.Iic t, (α * ε / 2) * Real.exp (-α * (t - s)) = ε / 2 := by
      rw [integral_const_mul, integral_exp_neg_sub_Iic hα t]; field_simp
    linarith
  linarith [norm_add_le (∫ s in Set.Iic L, h s) (∫ s in Set.Ioc L t, h s)]

/-- Exponential filtering transfers the discrete unpredictability separation property along
`p : ℕ → ℤ` to the continuous-time unpredictability separation property along `n ↦ (p n : ℝ)`. -/
theorem hasUnpredictabilityPropertyAlong_expFilteredStep [CompleteSpace E] {α M : ℝ} {ψ : ℤ → E}
    {p : ℕ → ℤ} (hα : 0 < α) (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M)
    (hp : HasUnpredictabilityPropertySeqAlong ψ p) :
    HasUnpredictabilityPropertyAlong (expFilteredStep α ψ) (fun n ↦ (p n : ℝ)) := by
  have hM : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hψ 0)
  obtain ⟨ε, hε, r, hr_tend, hr⟩ := hasUnpredictabilityPropertySeqAlong_iff.mp hp
  let u : ℕ → ℝ → E := fun n τ ↦ expFilteredStep α ψ (τ + (p n : ℝ)) - expFilteredStep α ψ τ
  have hu_cont : ∀ n : ℕ, Continuous (u n) := fun n ↦
    ((continuous_expFilteredStep hα hψ).comp (continuous_id.add continuous_const)).sub
      (continuous_expFilteredStep hα hψ)
  have hu_lip : ∀ n : ℕ, ∀ τ₁ τ₂ : ℝ, ‖u n τ₁ - u n τ₂‖ ≤ 4 * M * |τ₁ - τ₂| := fun n τ₁ τ₂ ↦ by
    have h1 := norm_expFilteredStep_sub_le hα hψ (τ₂ + (p n : ℝ)) (τ₁ + (p n : ℝ))
    have h2 := norm_expFilteredStep_sub_le hα hψ τ₂ τ₁
    rw [show u n τ₁ - u n τ₂ =
      (expFilteredStep α ψ (τ₁ + (p n : ℝ)) - expFilteredStep α ψ (τ₂ + (p n : ℝ))) -
        (expFilteredStep α ψ τ₁ - expFilteredStep α ψ τ₂) by simp only [u]; abel,
      show |(τ₁ + (p n : ℝ)) - (τ₂ + (p n : ℝ))| = |τ₁ - τ₂| by ring_nf] at *
    linarith [norm_sub_le
      (expFilteredStep α ψ (τ₁ + (p n : ℝ)) - expFilteredStep α ψ (τ₂ + (p n : ℝ)))
      (expFilteredStep α ψ τ₁ - expFilteredStep α ψ τ₂)]
  have hex_max : ∀ n : ℕ, ∃ s : ℝ, s ∈ Set.Icc ((r n : ℝ) + 1 / 4) ((r n : ℝ) + 3 / 4) ∧
      ε / (4 + α) ≤ ‖u n s‖ := by
    intro n
    set a : ℝ := (r n : ℝ) + 1 / 4 with ha_def; set b : ℝ := (r n : ℝ) + 3 / 4 with hb_def
    have hab : a ≤ b := by linarith [ha_def, hb_def]
    obtain ⟨s, hs_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨a, le_rfl, hab⟩ (hu_cont n).norm.continuousOn
    refine ⟨s, hs_mem, ?_⟩
    set d : E := ψ (r n + p n) - ψ (r n)
    have hu_deriv : ∀ τ ∈ Set.uIcc a b, HasDerivAt (u n) (-α • u n τ + d) τ := fun τ hτ ↦ by
      rw [Set.uIcc_of_le hab] at hτ
      have hτ_oo : τ ∈ Set.Ioo (r n : ℝ) ((r n : ℝ) + 1) :=
        ⟨by linarith [hτ.1, ha_def], by linarith [hτ.2, hb_def]⟩
      have hd1 : HasDerivAt (fun x ↦ expFilteredStep α ψ (x + (p n : ℝ)))
          (-α • expFilteredStep α ψ (τ + (p n : ℝ)) + ψ (r n + p n)) τ := by
        rw [show (fun x ↦ expFilteredStep α ψ (x + (p n : ℝ))) =
          expFilteredStep α (fun i ↦ ψ (i + p n)) from
          funext fun x ↦ expFilteredStep_comp_add_int α ψ x (p n)]
        simpa only [← expFilteredStep_comp_add_int α ψ τ (p n)] using
          hasDerivAt_expFilteredStep_of_mem_Ioo hα (fun i ↦ hψ (i + p n)) hτ_oo
      exact (hd1.sub (hasDerivAt_expFilteredStep_of_mem_Ioo hα hψ hτ_oo)).congr_deriv
        (by simp only [u, d, smul_sub]; abel)
    have hftc : (∫ τ in a..b, (-α • u n τ + d)) = u n b - u n a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hu_deriv
        ((((hu_cont n).const_smul (-α)).add continuous_const).intervalIntegrable a b)
    have hsplit_int : (∫ τ in a..b, (-α • u n τ + d)) =
        -α • (∫ τ in a..b, u n τ) + (1 / 2 : ℝ) • d := by
      have hc1 : Continuous fun τ : ℝ ↦ -α • u n τ := continuous_const.smul (hu_cont n)
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable a b)
            (continuous_const.intervalIntegrable a b),
          intervalIntegral.integral_smul, intervalIntegral.integral_const,
          show b - a = 1 / 2 by simp only [a, b]; ring]
    have hd_eq : (1 / 2 : ℝ) • d = (u n b - u n a) + α • ∫ τ in a..b, u n τ := by
      rw [← hftc, hsplit_int, neg_smul]; abel
    have hS_int : ‖∫ τ in a..b, u n τ‖ ≤ ‖u n s‖ * (1 / 2) := by
      simpa only [show b - a = 1 / 2 by simp only [a, b]; ring,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u n s‖)
          (a := a) (b := b) (f := u n) fun τ hτ ↦ by
            rw [Set.uIoc_of_le hab] at hτ; exact hs_max ⟨hτ.1.le, hτ.2⟩
    have hnorm_half : (1 / 2 : ℝ) * ε ≤ ‖(u n b - u n a) + α • ∫ τ in a..b, u n τ‖ := by
      rw [← hd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [show ε ≤ ‖d‖ by simpa only [d, dist_eq_norm] using hr n]
    have h3 : ‖α • ∫ τ in a..b, u n τ‖ ≤ α * (‖u n s‖ * (1 / 2)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left hS_int hα.le
    exact (div_le_iff₀ (by linarith : (0 : ℝ) < 4 + α)).mpr
      (by linarith [norm_add_le (u n b - u n a) (α • ∫ τ in a..b, u n τ),
        norm_sub_le (u n b) (u n a),
        show ‖u n a‖ ≤ ‖u n s‖ from hs_max ⟨le_rfl, hab⟩,
        show ‖u n b‖ ≤ ‖u n s‖ from hs_max ⟨hab, le_rfl⟩])
  choose s hs_mem hs_lb using hex_max
  set ε' : ℝ := ε / (2 * (4 + α)); set δ : ℝ := ε / (2 * (4 + α) * (4 * M + 1))
  have hε' : 0 < ε' := div_pos hε (by linarith); have hδ : 0 < δ := div_pos hε (by positivity)
  have hs_tend : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp only [Function.comp_apply]; linarith [(hs_mem n).1])
      (tendsto_intCast_atTop_atTop.comp hr_tend)
  rw [hasUnpredictabilityPropertyAlong_iff]
  refine ⟨ε', hε', δ, hδ, s, hs_tend, fun n τ hτ ↦ ?_⟩
  rw [dist_eq_norm]
  have hτ_abs : |τ - s n| ≤ δ := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hdiff_le : ‖u n τ - u n (s n)‖ ≤ ε' :=
    (hu_lip n τ (s n)).trans <| (mul_le_mul_of_nonneg_left hτ_abs (by linarith)).trans <|
      (mul_le_mul_of_nonneg_right (by linarith : 4 * M ≤ 4 * M + 1) hδ.le).trans_eq
        (by simp only [ε', δ]; field_simp)
  have htri : ‖u n (s n)‖ ≤ ‖u n τ‖ + ‖u n τ - u n (s n)‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (u n τ) (u n τ - u n (s n))
  have h2 : 2 * ε' = ε / (4 + α) := by simp only [ε']; field_simp
  change ε' ≤ ‖u n τ‖; linarith [hs_lb n]

/-- Exponential filtering with any decay rate `α > 0` transfers discrete unpredictability of a
norm-bounded sequence `ψ : ℤ → E` in a Banach space to continuous-time unpredictability of
`Dynamics.expFilteredStep α ψ`. -/
theorem isUnpredictable_expFilteredStep [CompleteSpace E] {α M : ℝ} {ψ : ℤ → E}
    (hα : 0 < α) (hψ : ∀ i : ℤ, ‖ψ i‖ ≤ M) (h_unp : IsUnpredictableSeq ψ) :
    IsUnpredictable (expFilteredStep α ψ) := by
  obtain ⟨p, hps, hunp⟩ := isUnpredictableSeq_iff.mp h_unp
  exact isUnpredictable_iff.mpr ⟨fun n ↦ (p n : ℝ),
    isPoissonStableAlong_expFilteredStep hα hψ hps,
    hasUnpredictabilityPropertyAlong_expFilteredStep hα hψ hunp⟩

end StepAndFilter

/-! ### Contracting Two-Branch Horseshoe Coding and Iterate-2 Orbit Lift -/

section TwoBranchHorseshoe

private def iterBranch (g : Bool → ℝ → ℝ) (σ : ℤ → Bool) : ℕ → ℤ → ℝ → ℝ
  | 0, _, x => x
  | N + 1, k, x => g (σ k) (iterBranch g σ N (k + 1) x)

private lemma lt_two_pow_two_mul_int (k : ℕ) : (k : ℤ) < (2 : ℤ) ^ (2 * k) := by
  have hnat : k < 2 ^ (2 * k) :=
    (Nat.le_mul_of_pos_left k (by decide)).trans_lt Nat.lt_two_pow_self
  exact_mod_cast hnat

/-- **Contracting two-branch horseshoe coding for unpredictable orbits**: if a continuous map
`F : ℝ → ℝ` has two separated closed subintervals `I₀ = [a₀, b₀]` and `I₁ = [a₁, b₁]`
(`a₀ < b₀ < a₁ < b₁`), each covering `J = [a₀, b₁]` and expanding distances by a factor `c > 1`,
then `F` admits a two-sided unpredictable orbit `y : ℤ → ℝ` contained in `J`. -/
theorem exists_twoSided_orbit_unpredictable_of_twoBranch_expanding {F : ℝ → ℝ} {a₀ b₀ a₁ b₁ c : ℝ}
    (hF : Continuous F) (ha₀b₀ : a₀ < b₀) (hb₀a₁ : b₀ < a₁) (ha₁b₁ : a₁ < b₁) (hc : 1 < c)
    (hcov₀ : Set.Icc a₀ b₁ ⊆ F '' Set.Icc a₀ b₀)
    (hexp₀ : ∀ x ∈ Set.Icc a₀ b₀, ∀ y ∈ Set.Icc a₀ b₀, c * |x - y| ≤ |F x - F y|)
    (hcov₁ : Set.Icc a₀ b₁ ⊆ F '' Set.Icc a₁ b₁)
    (hexp₁ : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₁ b₁, c * |x - y| ≤ |F x - F y|) :
    ∃ y : ℤ → ℝ, (∀ k : ℤ, y k ∈ Set.Icc a₀ b₁) ∧ (∀ k : ℤ, F (y k) = y (k + 1)) ∧
      IsUnpredictableSeq y := by
  classical
  set I₀ : Set ℝ := Set.Icc a₀ b₀; set I₁ : Set ℝ := Set.Icc a₁ b₁; set J : Set ℝ := Set.Icc a₀ b₁
  have hc_pos : 0 < c := by linarith
  have hcinv_nn : 0 ≤ c⁻¹ := inv_nonneg.mpr hc_pos.le
  have hcinv_lt : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  have hI₀J : I₀ ⊆ J := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hI₁J : I₁ ⊆ J := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  let g : Bool → ℝ → ℝ := fun b x ↦
    if hx : x ∈ J then
      if b then Classical.choose (hcov₁ hx) else Classical.choose (hcov₀ hx)
    else a₀
  have hg_mem_branch : ∀ b x, x ∈ J → g b x ∈ if b then I₁ else I₀ := fun b x hx ↦ by
    cases b <;> simp only [g, hx, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    · exact (Classical.choose_spec (hcov₀ hx)).1
    · exact (Classical.choose_spec (hcov₁ hx)).1
  have hg_mem_J : ∀ b x, x ∈ J → g b x ∈ J := fun b x hx ↦ by
    have h := hg_mem_branch b x hx; cases b <;> [exact hI₀J h; exact hI₁J h]
  have hg_right_inv : ∀ b x, x ∈ J → F (g b x) = x := fun b x hx ↦ by
    cases b <;> simp only [g, hx, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    · exact (Classical.choose_spec (hcov₀ hx)).2
    · exact (Classical.choose_spec (hcov₁ hx)).2
  have hg_contract : ∀ b x y, x ∈ J → y ∈ J → |g b x - g b y| ≤ c⁻¹ * |x - y| := by
    intro b x y hx hy
    rw [inv_mul_eq_div]; refine (le_div_iff₀' hc_pos).mpr ?_
    conv_rhs => rw [← hg_right_inv b x hx, ← hg_right_inv b y hy]
    cases b
    · exact hexp₀ _ (hg_mem_branch false x hx) _ (hg_mem_branch false y hy)
    · exact hexp₁ _ (hg_mem_branch true x hx) _ (hg_mem_branch true y hy)
  set σ : ℤ → Bool := unpredictableBoolSeq
  have hiter_J : ∀ N k x, x ∈ J → iterBranch g σ N k x ∈ J := by
    intro N; induction N with
    | zero => exact fun _ _ hx ↦ hx
    | succ N ih => exact fun k x hx ↦ hg_mem_J _ _ (ih (k + 1) x hx)
  have hiter_contract : ∀ N k x y, x ∈ J → y ∈ J →
      |iterBranch g σ N k x - iterBranch g σ N k y| ≤ (c⁻¹) ^ N * |x - y| := by
    intro N; induction N with
    | zero => intro _ x y _ _; simp only [iterBranch, pow_zero, one_mul, le_refl]
    | succ N ih =>
      intro k x y hx hy
      have h1 := hg_contract (σ k) (iterBranch g σ N (k + 1) x) (iterBranch g σ N (k + 1) y)
        (hiter_J N (k + 1) x hx) (hiter_J N (k + 1) y hy)
      exact h1.trans <| (mul_le_mul_of_nonneg_left (ih (k + 1) x y hx hy) hcinv_nn).trans_eq
        (by rw [pow_succ']; ring)
  let approx : ℕ → ℤ → ℝ := fun N k ↦ iterBranch g σ N k a₀
  have ha₀_J : a₀ ∈ J := ⟨le_rfl, by linarith⟩
  have happrox_J : ∀ N k, approx N k ∈ J := fun N k ↦ hiter_J N k a₀ ha₀_J
  have happrox_branch : ∀ N k, approx (N + 1) k ∈ if σ k then I₁ else I₀ :=
    fun N k ↦ hg_mem_branch (σ k) (approx N (k + 1)) (happrox_J N (k + 1))
  have happrox_add : ∀ N m k, approx (N + m) k = iterBranch g σ N k (approx m (k + N)) := by
    intro N; induction N with
    | zero => intro m k; simp only [approx, iterBranch, zero_add, Nat.cast_zero, add_zero]
    | succ N ih =>
      intro m k; rw [show N + 1 + m = (N + m) + 1 by omega]
      change g (σ k) (approx (N + m) (k + 1)) =
        g (σ k) (iterBranch g σ N (k + 1) (approx m (k + ((N + 1 : ℕ) : ℤ))))
      rw [ih m (k + 1), show k + 1 + (N : ℤ) = k + ((N + 1 : ℕ) : ℤ) by push_cast; ring]
  have happrox_dist : ∀ N m k, |approx (N + m) k - approx N k| ≤ (c⁻¹) ^ N * (b₁ - a₀) := by
    intro N m k; rw [happrox_add N m k]; have hm := happrox_J m (k + N)
    exact (hiter_contract N k (approx m (k + N)) a₀ hm ha₀_J).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hm.1)]; linarith [hm.2])
        (pow_nonneg hcinv_nn N))
  have happrox_agree : ∀ N k₁ k₂, (∀ j : ℕ, j < N → σ (k₁ + j) = σ (k₂ + j)) →
      approx N k₁ = approx N k₂ := by
    intro N; induction N with
    | zero => intro _ _ _; rfl
    | succ N ih =>
      intro k₁ k₂ hσ
      change g (σ k₁) (approx N (k₁ + 1)) = g (σ k₂) (approx N (k₂ + 1))
      rw [show σ k₁ = σ k₂ by simpa only [Nat.cast_zero, add_zero] using hσ 0 (Nat.succ_pos N),
        ih (k₁ + 1) (k₂ + 1) fun j hj ↦ by
          simpa only [show k₁ + 1 + (j : ℤ) = k₁ + ((j + 1 : ℕ) : ℤ) by push_cast; ring,
            show k₂ + 1 + (j : ℤ) = k₂ + ((j + 1 : ℕ) : ℤ) by push_cast; ring] using
            hσ (j + 1) (Nat.succ_lt_succ hj)]
  have hlim_pow : Tendsto (fun N : ℕ ↦ (c⁻¹) ^ N * (b₁ - a₀)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hcinv_nn hcinv_lt).mul_const (b₁ - a₀)
  have hcauchy : ∀ k : ℤ, CauchySeq (fun N ↦ approx N k) := fun k ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_pow).2 (ε / 2) (half_pos hε))
      refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
      have h1 : |approx m₁ k - approx N k| ≤ (c⁻¹) ^ N * (b₁ - a₀) := by
        simpa only [Nat.add_sub_of_le hm₁] using happrox_dist N (m₁ - N) k
      have h2 : |approx m₂ k - approx N k| ≤ (c⁻¹) ^ N * (b₁ - a₀) := by
        simpa only [Nat.add_sub_of_le hm₂] using happrox_dist N (m₂ - N) k
      rw [Real.dist_eq, show approx m₁ k - approx m₂ k =
        (approx m₁ k - approx N k) - (approx m₂ k - approx N k) by ring]
      linarith [abs_sub (approx m₁ k - approx N k) (approx m₂ k - approx N k), hN N le_rfl]
  choose y hy_tend using fun k ↦ cauchySeq_tendsto_of_complete (hcauchy k)
  have hy_branch : ∀ k : ℤ, y k ∈ if σ k then I₁ else I₀ := fun k ↦
    (by cases σ k <;> exact isClosed_Icc : IsClosed (if σ k then I₁ else I₀)).mem_of_tendsto
      ((hy_tend k).comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun N ↦ happrox_branch N k)
  have hy_J : ∀ k : ℤ, y k ∈ J := fun k ↦ by
    have h := hy_branch k
    rcases hσ : σ k with _ | _ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at h
    · exact hI₀J h
    · exact hI₁J h
  have hy_orb : ∀ k : ℤ, F (y k) = y (k + 1) := fun k ↦ by
    have hF_tend : Tendsto (fun N ↦ F (approx (N + 1) k)) atTop (𝓝 (F (y k))) :=
      (hF.tendsto (y k)).comp ((hy_tend k).comp (tendsto_add_atTop_nat 1))
    rw [show (fun N ↦ F (approx (N + 1) k)) = fun N ↦ approx N (k + 1) from
      funext fun N ↦ hg_right_inv (σ k) (approx N (k + 1)) (happrox_J N (k + 1))] at hF_tend
    exact tendsto_nhds_unique hF_tend (hy_tend (k + 1))
  have hy_approx_dist : ∀ N k, |y k - approx N k| ≤ (c⁻¹) ^ N * (b₁ - a₀) := fun N k ↦
    le_of_tendsto ((((hy_tend k).comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds).abs)
      (Eventually.of_forall fun m ↦ by
        dsimp only [Function.comp_apply]; rw [Nat.add_comm]; exact happrox_dist N m k)
  have hpow_tend : Tendsto (fun m : ℕ ↦ (2 : ℤ) ^ (2 * m)) atTop atTop :=
    (isPoissonStableSeqAlong_iff.mp isPoissonStableSeqAlong_unpredictableZeroOneSeq).1
  refine ⟨y, hy_J, hy_orb, isUnpredictableSeq_iff.mpr ⟨fun m ↦ (2 : ℤ) ^ (2 * m), ?_, ?_⟩⟩
  · refine isPoissonStableSeqAlong_iff.mpr ⟨hpow_tend, fun i ↦
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_pow).2 (ε / 2) (half_pos hε))
    refine ⟨i.natAbs + N, fun m hm ↦ ?_⟩
    have hag : approx N (i + (2 : ℤ) ^ (2 * m)) = approx N i :=
      happrox_agree N _ _ fun j hj ↦ by
        rw [show i + (2 : ℤ) ^ (2 * m) + (j : ℤ) = (i + (j : ℤ)) + (2 : ℤ) ^ (2 * m) by ring]
        refine unpredictableBoolSeq_add_pow_four_eq ?_
        have hab := abs_add_le i (j : ℤ); rw [abs_of_nonneg (Int.natCast_nonneg j)] at hab
        have h2 : (i.natAbs : ℤ) + (j : ℤ) < (m : ℤ) := by omega
        linarith [lt_two_pow_two_mul_int m, show |i| = (i.natAbs : ℤ) by rw [Int.natCast_natAbs]]
    rw [Real.dist_eq, show y (i + (2 : ℤ) ^ (2 * m)) - y i =
      (y (i + (2 : ℤ) ^ (2 * m)) - approx N (i + (2 : ℤ) ^ (2 * m))) - (y i - approx N i) by
        rw [hag]; ring]
    linarith [abs_sub (y (i + (2 : ℤ) ^ (2 * m)) - approx N (i + (2 : ℤ) ^ (2 * m)))
        (y i - approx N i),
      hy_approx_dist N (i + (2 : ℤ) ^ (2 * m)), hy_approx_dist N i, hN N le_rfl]
  · refine hasUnpredictabilityPropertySeqAlong_iff.mpr
      ⟨a₁ - b₀, sub_pos.mpr hb₀a₁, fun m ↦ (2 : ℤ) ^ (2 * m), hpow_tend, fun m ↦ ?_⟩
    have h1 := hy_branch ((2 : ℤ) ^ (2 * m))
    simp only [show σ ((2 : ℤ) ^ (2 * m)) = true from unpredictableBoolSeq_pow_four m,
      ↓reduceIte] at h1
    have h2 := hy_branch ((2 : ℤ) ^ (2 * m) + (2 : ℤ) ^ (2 * m))
    simp only [show σ ((2 : ℤ) ^ (2 * m) + (2 : ℤ) ^ (2 * m)) = false from
      unpredictableBoolSeq_two_mul_pow_four m, Bool.false_eq_true, ↓reduceIte] at h2
    rw [Real.dist_eq, abs_of_neg (by linarith [h1.1, h2.2])]; linarith [h1.1, h2.2]

/-- **Iterate-2 orbit lift**: given a continuous map `f : X → X` preserving `S ⊆ X` and a
two-sided unpredictable orbit `y : ℤ → X` of `f ∘ f` contained in `S`, interleaving `y` and
`f ∘ y` produces a two-sided unpredictable orbit `ψ : ℤ → X` of `f` contained in `S`. -/
theorem exists_twoSided_orbit_unpredictable_of_iterate_two {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (hf : Continuous f) {S : Set X} (hfS : Set.MapsTo f S S) {y : ℤ → X}
    (hyS : ∀ k : ℤ, y k ∈ S) (hy_orb : ∀ k : ℤ, f (f (y k)) = y (k + 1))
    (hy_unp : IsUnpredictableSeq y) :
    ∃ ψ : ℤ → X, (∀ n : ℤ, ψ n ∈ S) ∧ (∀ n : ℤ, ψ (n + 1) = f (ψ n)) ∧ IsUnpredictableSeq ψ := by
  classical
  let ψ : ℤ → X := fun n ↦ if Even n then y (n / 2) else f (y ((n - 1) / 2))
  have hψ_even : ∀ k : ℤ, ψ (2 * k) = y k := fun k ↦ by
    simp only [ψ, even_two, Even.mul_right, ↓reduceIte, Int.mul_ediv_cancel_left _ two_ne_zero]
  have hψ_odd : ∀ k : ℤ, ψ (2 * k + 1) = f (y k) := fun k ↦ by
    have hnot : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
    simp only [ψ, hnot, ↓reduceIte, add_sub_cancel_right, Int.mul_ediv_cancel_left _ two_ne_zero]
  have hψ_mem : ∀ n : ℤ, ψ n ∈ S := fun n ↦ by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, hψ_even]; exact hyS k
    · rw [hψ_odd]; exact hfS (hyS k)
  have hψ_orb : ∀ n : ℤ, ψ (n + 1) = f (ψ n) := fun n ↦ by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, hψ_odd, hψ_even]
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hψ_even, hψ_odd, hy_orb]
  obtain ⟨p, hp_ps_raw, hp_unp_raw⟩ := isUnpredictableSeq_iff.mp hy_unp
  obtain ⟨hp_tend, hp_ps⟩ := isPoissonStableSeqAlong_iff.mp hp_ps_raw
  obtain ⟨ε, hε, r, hr_tend, hr⟩ := hasUnpredictabilityPropertySeqAlong_iff.mp hp_unp_raw
  have h2tend : ∀ {q : ℕ → ℤ}, Tendsto q atTop atTop → Tendsto (fun k ↦ 2 * q k) atTop atTop :=
    fun hq ↦ tendsto_atTop_atTop.mpr fun b ↦
      let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hq (max b 0)
      ⟨N, fun k hk ↦ by linarith [hN k hk, le_max_left b 0, le_max_right b 0]⟩
  refine ⟨ψ, hψ_mem, hψ_orb, isUnpredictableSeq_iff.mpr ⟨fun k ↦ 2 * p k,
    isPoissonStableSeqAlong_iff.mpr ⟨h2tend hp_tend, fun i ↦ ?_⟩,
    hasUnpredictabilityPropertySeqAlong_iff.mpr ⟨ε, hε, fun k ↦ 2 * r k, h2tend hr_tend,
      fun k ↦ ?_⟩⟩⟩
  · rcases Int.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hfn : (fun k ↦ ψ (m + m + 2 * p k)) = fun k ↦ y (m + p k) :=
        funext fun k ↦ by rw [show m + m + 2 * p k = 2 * (m + p k) by ring, hψ_even]
      rw [hfn, ← two_mul, hψ_even]; exact hp_ps m
    · have hfn : (fun k ↦ ψ (2 * m + 1 + 2 * p k)) = fun k ↦ f (y (m + p k)) :=
        funext fun k ↦ by rw [show 2 * m + 1 + 2 * p k = 2 * (m + p k) + 1 by ring, hψ_odd]
      rw [hfn, hψ_odd]; exact (hf.tendsto (y m)).comp (hp_ps m)
  · rw [show 2 * r k + 2 * p k = 2 * (r k + p k) by ring, hψ_even, hψ_even]; exact hr k

end TwoBranchHorseshoe

end Dynamics
