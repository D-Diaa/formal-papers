/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MellinTransform.Differential
public import Mathlib.Topology.Order.LeftRightLim

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise Smooth Functions with Isolated Jump Singularities on `ℝ` and `(0, ∞)`

This module provides the foundational definitions and regularity APIs for piecewise `C¹` and
piecewise smooth functions with isolated jump singularities on `ℝ` and `(0, ∞)`:

1. **Symmetric one-sided limit averages**: `MeasureTheory.symmLimAvg` evaluates
   `(f(x⁺) + f(x⁻)) / 2` using Mathlib's `Function.rightLim` and `Function.leftLim`, with
   continuity-point evaluation, linear/multiplicative rules, and invariance under `x ↦ exp (a * x)`
   for every `a ≠ 0` (including order-reversing `a < 0`).
2. **Closed discrete sets in `ℝ`**: equivalence between `IsClosed E ∧ DiscreteTopology E` and
   local finiteness `∀ a b, (E ∩ Set.Icc a b).Finite`, one-sided gap extraction, measure-zero
   vanishing, and `ℤ`-periodic translates of finite sets.
3. **Piecewise `C¹` and piecewise smooth functions on `ℝ` and `(0, ∞)`**:
   `MeasureTheory.IsPiecewiseC1Real`, `MeasureTheory.IsPiecewiseSmoothReal`,
   `MeasureTheory.IsPiecewiseC1Pos`, and `MeasureTheory.IsPiecewiseSmoothPos`, together with
   compact-interval boundedness, interval integrability, local one-sided Lipschitz/MVT bounds,
   local integrability on `(0, ∞)`, and logarithmic pullback `u ↦ φ (Real.exp u)` matching
   `eulerHomogOp^[k]` with `iteratedDeriv k`.

## Main declarations

* `MeasureTheory.symmLimAvg`, `MeasureTheory.symmLimAvg_eq_of_continuousAt`,
  `MeasureTheory.symmLimAvg_comp_exp`, `MeasureTheory.symmLimAvg_comp_exp_mul`.
* `MeasureTheory.isClosed_and_discrete_iff_finite_inter_Icc`,
  `MeasureTheory.exists_Ioc_disjoint_of_finite_inter_Icc`,
  `MeasureTheory.exists_Ico_disjoint_of_finite_inter_Icc`,
  `MeasureTheory.finite_inter_Icc_zshift`.
* `MeasureTheory.IsPiecewiseC1Real`, `MeasureTheory.IsPiecewiseSmoothReal`,
  `MeasureTheory.IsPiecewiseC1Pos`, `MeasureTheory.IsPiecewiseSmoothPos`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace MeasureTheory

/-! ### 1. Symmetric One-Sided Limit Averages -/

section SymmLimAvg

/-- The symmetric average `(f(x⁺) + f(x⁻)) / 2` of the right and left limits of `f : ℝ → ℂ` at
`x : ℝ`. -/
def symmLimAvg (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (rightLim f x + leftLim f x) / 2

/-- Function-level definitional formula for `MeasureTheory.symmLimAvg`. -/
theorem symmLimAvg_def (f : ℝ → ℂ) :
    symmLimAvg f = fun x ↦ (rightLim f x + leftLim f x) / 2 := by rfl

/-- Pointwise evaluation formula for `MeasureTheory.symmLimAvg`. -/
@[simp, grind =]
theorem symmLimAvg_apply (f : ℝ → ℂ) (x : ℝ) :
    symmLimAvg f x = (rightLim f x + leftLim f x) / 2 := by rfl

/-- Evaluation of `symmLimAvg` from explicit right and left limits. -/
theorem symmLimAvg_eq_of_tendsto {f : ℝ → ℂ} {x : ℝ} {lR lL : ℂ}
    (hR : Tendsto f (𝓝[>] x) (𝓝 lR)) (hL : Tendsto f (𝓝[<] x) (𝓝 lL)) :
    symmLimAvg f x = (lR + lL) / 2 := by
  rw [symmLimAvg_apply, rightLim_eq_of_tendsto hR, leftLim_eq_of_tendsto hL]

/-- At a point of continuity of `f`, `symmLimAvg f x = f x`. -/
theorem symmLimAvg_eq_of_continuousAt {f : ℝ → ℂ} {x : ℝ} (hf : ContinuousAt f x) :
    symmLimAvg f x = f x := by
  rw [symmLimAvg_apply, hf.continuousWithinAt.rightLim_eq, hf.continuousWithinAt.leftLim_eq]
  ring

/-- Right limit of `u ↦ g u * f u` when `g` is continuous at `x` and `f` has a right limit. -/
theorem rightLim_mul_of_continuousAt {g f : ℝ → ℂ} {x : ℝ} (hg : ContinuousAt g x)
    (hf : ∃ l, Tendsto f (𝓝[>] x) (𝓝 l)) :
    rightLim (fun u ↦ g u * f u) x = g x * rightLim f x := by
  have h1 : Tendsto f (𝓝[>] x) (𝓝 (rightLim f x)) := tendsto_rightLim_of_tendsto hf
  exact rightLim_eq_of_tendsto ((hg.tendsto.mono_left nhdsWithin_le_nhds).mul h1)

/-- Left limit of `u ↦ g u * f u` when `g` is continuous at `x` and `f` has a left limit. -/
theorem leftLim_mul_of_continuousAt {g f : ℝ → ℂ} {x : ℝ} (hg : ContinuousAt g x)
    (hf : ∃ l, Tendsto f (𝓝[<] x) (𝓝 l)) :
    leftLim (fun u ↦ g u * f u) x = g x * leftLim f x := by
  have h1 : Tendsto f (𝓝[<] x) (𝓝 (leftLim f x)) := tendsto_leftLim_of_tendsto hf
  exact leftLim_eq_of_tendsto ((hg.tendsto.mono_left nhdsWithin_le_nhds).mul h1)

/-- `symmLimAvg` pulls out a factor `g` that is continuous at `x` when `f` has both one-sided
limits at `x`. -/
theorem symmLimAvg_mul_of_continuousAt {g f : ℝ → ℂ} {x : ℝ} (hg : ContinuousAt g x)
    (hR : ∃ l, Tendsto f (𝓝[>] x) (𝓝 l)) (hL : ∃ l, Tendsto f (𝓝[<] x) (𝓝 l)) :
    symmLimAvg (fun u ↦ g u * f u) x = g x * symmLimAvg f x := by
  rw [symmLimAvg_apply, rightLim_mul_of_continuousAt hg hR, leftLim_mul_of_continuousAt hg hL,
    symmLimAvg_apply]
  ring

/-- Right limit under translation `u ↦ f (u + c)`. -/
theorem rightLim_comp_add_right (f : ℝ → ℂ) (x c : ℝ) :
    rightLim (fun u ↦ f (u + c)) x = rightLim f (x + c) := by
  by_cases h : ∃ l, Tendsto f (𝓝[>] (x + c)) (𝓝 l)
  · have hmap : Tendsto (fun u : ℝ ↦ u + c) (𝓝[>] x) (𝓝[>] (x + c)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.add continuous_const).tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : x < u)
      change x + c < u + c; linarith
    exact rightLim_eq_of_tendsto ((tendsto_rightLim_of_tendsto h).comp hmap)
  · have h' : ¬ ∃ l, Tendsto (fun u ↦ f (u + c)) (𝓝[>] x) (𝓝 l) := by
      rintro ⟨l, hl⟩
      apply h
      refine ⟨l, ?_⟩
      have hmap : Tendsto (fun u : ℝ ↦ u - c) (𝓝[>] (x + c)) (𝓝[>] x) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Tendsto (fun u : ℝ ↦ u - c) (𝓝 (x + c)) (𝓝 (x + c - c)) :=
            (continuous_id.sub continuous_const).tendsto (x + c)
          rw [add_sub_cancel_right] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u (hu : x + c < u)
          change x < u - c; linarith
      exact (hl.comp hmap).congr fun u ↦ by dsimp only [Function.comp_apply]; rw [sub_add_cancel]
    rw [rightLim_eq_of_not_tendsto _ h', rightLim_eq_of_not_tendsto _ h]

/-- Left limit under translation `u ↦ f (u + c)`. -/
theorem leftLim_comp_add_right (f : ℝ → ℂ) (x c : ℝ) :
    leftLim (fun u ↦ f (u + c)) x = leftLim f (x + c) := by
  by_cases h : ∃ l, Tendsto f (𝓝[<] (x + c)) (𝓝 l)
  · have hmap : Tendsto (fun u : ℝ ↦ u + c) (𝓝[<] x) (𝓝[<] (x + c)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.add continuous_const).tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : u < x)
      change u + c < x + c; linarith
    exact leftLim_eq_of_tendsto ((tendsto_leftLim_of_tendsto h).comp hmap)
  · have h' : ¬ ∃ l, Tendsto (fun u ↦ f (u + c)) (𝓝[<] x) (𝓝 l) := by
      rintro ⟨l, hl⟩
      apply h
      refine ⟨l, ?_⟩
      have hmap : Tendsto (fun u : ℝ ↦ u - c) (𝓝[<] (x + c)) (𝓝[<] x) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Tendsto (fun u : ℝ ↦ u - c) (𝓝 (x + c)) (𝓝 (x + c - c)) :=
            (continuous_id.sub continuous_const).tendsto (x + c)
          rw [add_sub_cancel_right] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u (hu : u < x + c)
          change u - c < x; linarith
      exact (hl.comp hmap).congr fun u ↦ by dsimp only [Function.comp_apply]; rw [sub_add_cancel]
    rw [leftLim_eq_of_not_tendsto _ h', leftLim_eq_of_not_tendsto _ h]

/-- `symmLimAvg` commutes with additive translations. -/
theorem symmLimAvg_comp_add_right (f : ℝ → ℂ) (x c : ℝ) :
    symmLimAvg (fun u ↦ f (u + c)) x = symmLimAvg f (x + c) := by
  rw [symmLimAvg_apply, rightLim_comp_add_right, leftLim_comp_add_right, symmLimAvg_apply]

/-- `Real.exp` maps `𝓝[>] x` to `𝓝[>] (Real.exp x)`. -/
theorem tendsto_exp_nhdsGT (x : ℝ) :
    Tendsto Real.exp (𝓝[>] x) (𝓝[>] (Real.exp x)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Real.continuous_exp.tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using Real.exp_lt_exp.mpr hu

/-- `Real.exp` maps `𝓝[<] x` to `𝓝[<] (Real.exp x)`. -/
theorem tendsto_exp_nhdsLT (x : ℝ) :
    Tendsto Real.exp (𝓝[<] x) (𝓝[<] (Real.exp x)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Real.continuous_exp.tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using Real.exp_lt_exp.mpr hu

/-- `Real.log` maps `𝓝[>] t` to `𝓝[>] (Real.log t)` for `0 < t`. -/
theorem tendsto_log_nhdsGT {t : ℝ} (ht : 0 < t) :
    Tendsto Real.log (𝓝[>] t) (𝓝[>] (Real.log t)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Real.continuousAt_log ht.ne').tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
  exact Real.log_lt_log ht hu

/-- `Real.log` maps `𝓝[<] t` to `𝓝[<] (Real.log t)` for `0 < t`. -/
theorem tendsto_log_nhdsLT {t : ℝ} (ht : 0 < t) :
    Tendsto Real.log (𝓝[<] t) (𝓝[<] (Real.log t)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Real.continuousAt_log ht.ne').tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  exact Real.log_lt_log hu.1 hu.2

/-- Equivalence of right-limit convergence under `Real.exp`. -/
theorem tendsto_comp_exp_nhdsGT_iff {f : ℝ → ℂ} {x : ℝ} {l : ℂ} :
    Tendsto (fun u ↦ f (Real.exp u)) (𝓝[>] x) (𝓝 l) ↔
      Tendsto f (𝓝[>] (Real.exp x)) (𝓝 l) := by
  constructor
  · intro h
    have hlog : Tendsto Real.log (𝓝[>] (Real.exp x)) (𝓝[>] x) := by
      simpa [Real.log_exp] using tendsto_log_nhdsGT (Real.exp_pos x)
    refine (h.comp hlog).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : Real.exp x < u)
    dsimp only [Function.comp_apply]
    rw [Real.exp_log ((Real.exp_pos x).trans hu)]
  · intro h
    exact h.comp (tendsto_exp_nhdsGT x)

/-- Equivalence of left-limit convergence under `Real.exp`. -/
theorem tendsto_comp_exp_nhdsLT_iff {f : ℝ → ℂ} {x : ℝ} {l : ℂ} :
    Tendsto (fun u ↦ f (Real.exp u)) (𝓝[<] x) (𝓝 l) ↔
      Tendsto f (𝓝[<] (Real.exp x)) (𝓝 l) := by
  constructor
  · intro h
    have hlog : Tendsto Real.log (𝓝[<] (Real.exp x)) (𝓝[<] x) := by
      simpa [Real.log_exp] using tendsto_log_nhdsLT (Real.exp_pos x)
    refine (h.comp hlog).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (Real.exp_pos x)] with u hu
    dsimp only [Function.comp_apply]
    rw [Real.exp_log hu.1]
  · intro h
    exact h.comp (tendsto_exp_nhdsLT x)

/-- Right limit commutes with `Real.exp`. -/
theorem rightLim_comp_exp (f : ℝ → ℂ) (x : ℝ) :
    rightLim (fun u ↦ f (Real.exp u)) x = rightLim f (Real.exp x) := by
  by_cases h : ∃ l, Tendsto f (𝓝[>] (Real.exp x)) (𝓝 l)
  · exact rightLim_eq_of_tendsto (tendsto_comp_exp_nhdsGT_iff.mpr (tendsto_rightLim_of_tendsto h))
  · have h' : ¬ ∃ l, Tendsto (fun u ↦ f (Real.exp u)) (𝓝[>] x) (𝓝 l) :=
      fun ⟨l, hl⟩ ↦ h ⟨l, tendsto_comp_exp_nhdsGT_iff.mp hl⟩
    rw [rightLim_eq_of_not_tendsto _ h', rightLim_eq_of_not_tendsto _ h]

/-- Left limit commutes with `Real.exp`. -/
theorem leftLim_comp_exp (f : ℝ → ℂ) (x : ℝ) :
    leftLim (fun u ↦ f (Real.exp u)) x = leftLim f (Real.exp x) := by
  by_cases h : ∃ l, Tendsto f (𝓝[<] (Real.exp x)) (𝓝 l)
  · exact leftLim_eq_of_tendsto (tendsto_comp_exp_nhdsLT_iff.mpr (tendsto_leftLim_of_tendsto h))
  · have h' : ¬ ∃ l, Tendsto (fun u ↦ f (Real.exp u)) (𝓝[<] x) (𝓝 l) :=
      fun ⟨l, hl⟩ ↦ h ⟨l, tendsto_comp_exp_nhdsLT_iff.mp hl⟩
    rw [leftLim_eq_of_not_tendsto _ h', leftLim_eq_of_not_tendsto _ h]

/-- `symmLimAvg` commutes with `Real.exp`. -/
theorem symmLimAvg_comp_exp (f : ℝ → ℂ) (x : ℝ) :
    symmLimAvg (fun u ↦ f (Real.exp u)) x = symmLimAvg f (Real.exp x) := by
  rw [symmLimAvg_apply, rightLim_comp_exp, leftLim_comp_exp, symmLimAvg_apply]

/-- Scaling by `a > 0` maps `𝓝[>] x` to `𝓝[>] (a * x)`. -/
theorem tendsto_mul_left_nhdsGT_of_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Tendsto (fun u ↦ a * u) (𝓝[>] x) (𝓝[>] (a * x)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_const.mul continuous_id).tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : x < u)
  exact mul_lt_mul_of_pos_left hu ha

/-- Scaling by `a > 0` maps `𝓝[<] x` to `𝓝[<] (a * x)`. -/
theorem tendsto_mul_left_nhdsLT_of_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Tendsto (fun u ↦ a * u) (𝓝[<] x) (𝓝[<] (a * x)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_const.mul continuous_id).tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u < x)
  exact mul_lt_mul_of_pos_left hu ha

/-- Scaling by `a < 0` maps `𝓝[>] x` to `𝓝[<] (a * x)`. -/
theorem tendsto_mul_left_nhdsGT_of_neg {a : ℝ} (ha : a < 0) (x : ℝ) :
    Tendsto (fun u ↦ a * u) (𝓝[>] x) (𝓝[<] (a * x)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_const.mul continuous_id).tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : x < u)
  exact mul_lt_mul_of_neg_left hu ha

/-- Scaling by `a < 0` maps `𝓝[<] x` to `𝓝[>] (a * x)`. -/
theorem tendsto_mul_left_nhdsLT_of_neg {a : ℝ} (ha : a < 0) (x : ℝ) :
    Tendsto (fun u ↦ a * u) (𝓝[<] x) (𝓝[>] (a * x)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_const.mul continuous_id).tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u < x)
  exact mul_lt_mul_of_neg_left hu ha

/-- `symmLimAvg` is invariant under `u ↦ a * u` for every nonzero `a : ℝ` (for `a < 0` the left
and right limits swap, preserving their average). -/
theorem symmLimAvg_comp_mul_left (f : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    symmLimAvg (fun u ↦ f (a * u)) x = symmLimAvg f (a * x) := by
  rcases ha.lt_or_gt with hneg | hpos
  · have hR : rightLim (fun u ↦ f (a * u)) x = leftLim f (a * x) := by
      by_cases h : ∃ l, Tendsto f (𝓝[<] (a * x)) (𝓝 l)
      · exact rightLim_eq_of_tendsto
          ((tendsto_leftLim_of_tendsto h).comp (tendsto_mul_left_nhdsGT_of_neg hneg x))
      · have h' : ¬ ∃ l, Tendsto (fun u ↦ f (a * u)) (𝓝[>] x) (𝓝 l) := by
          rintro ⟨l, hl⟩
          apply h
          refine ⟨l, ?_⟩
          have hsc : Tendsto (fun u : ℝ ↦ a⁻¹ * u) (𝓝[<] (a * x)) (𝓝[>] x) := by
            simpa [inv_mul_cancel_left₀ ha] using
              tendsto_mul_left_nhdsLT_of_neg (inv_lt_zero.mpr hneg) (a * x)
          exact (hl.comp hsc).congr fun u ↦ by
            dsimp only [Function.comp_apply]; rw [mul_inv_cancel_left₀ ha]
        rw [rightLim_eq_of_not_tendsto _ h', leftLim_eq_of_not_tendsto _ h]
    have hL : leftLim (fun u ↦ f (a * u)) x = rightLim f (a * x) := by
      by_cases h : ∃ l, Tendsto f (𝓝[>] (a * x)) (𝓝 l)
      · exact leftLim_eq_of_tendsto
          ((tendsto_rightLim_of_tendsto h).comp (tendsto_mul_left_nhdsLT_of_neg hneg x))
      · have h' : ¬ ∃ l, Tendsto (fun u ↦ f (a * u)) (𝓝[<] x) (𝓝 l) := by
          rintro ⟨l, hl⟩
          apply h
          refine ⟨l, ?_⟩
          have hsc : Tendsto (fun u : ℝ ↦ a⁻¹ * u) (𝓝[>] (a * x)) (𝓝[<] x) := by
            simpa [inv_mul_cancel_left₀ ha] using
              tendsto_mul_left_nhdsGT_of_neg (inv_lt_zero.mpr hneg) (a * x)
          exact (hl.comp hsc).congr fun u ↦ by
            dsimp only [Function.comp_apply]; rw [mul_inv_cancel_left₀ ha]
        rw [leftLim_eq_of_not_tendsto _ h', rightLim_eq_of_not_tendsto _ h]
    rw [symmLimAvg_apply, hR, hL, add_comm, symmLimAvg_apply]
  · have hR : rightLim (fun u ↦ f (a * u)) x = rightLim f (a * x) := by
      by_cases h : ∃ l, Tendsto f (𝓝[>] (a * x)) (𝓝 l)
      · exact rightLim_eq_of_tendsto
          ((tendsto_rightLim_of_tendsto h).comp (tendsto_mul_left_nhdsGT_of_pos hpos x))
      · have h' : ¬ ∃ l, Tendsto (fun u ↦ f (a * u)) (𝓝[>] x) (𝓝 l) := by
          rintro ⟨l, hl⟩
          apply h
          refine ⟨l, ?_⟩
          have hsc : Tendsto (fun u : ℝ ↦ a⁻¹ * u) (𝓝[>] (a * x)) (𝓝[>] x) := by
            simpa [inv_mul_cancel_left₀ ha] using
              tendsto_mul_left_nhdsGT_of_pos (inv_pos.mpr hpos) (a * x)
          exact (hl.comp hsc).congr fun u ↦ by
            dsimp only [Function.comp_apply]; rw [mul_inv_cancel_left₀ ha]
        rw [rightLim_eq_of_not_tendsto _ h', rightLim_eq_of_not_tendsto _ h]
    have hL : leftLim (fun u ↦ f (a * u)) x = leftLim f (a * x) := by
      by_cases h : ∃ l, Tendsto f (𝓝[<] (a * x)) (𝓝 l)
      · exact leftLim_eq_of_tendsto
          ((tendsto_leftLim_of_tendsto h).comp (tendsto_mul_left_nhdsLT_of_pos hpos x))
      · have h' : ¬ ∃ l, Tendsto (fun u ↦ f (a * u)) (𝓝[<] x) (𝓝 l) := by
          rintro ⟨l, hl⟩
          apply h
          refine ⟨l, ?_⟩
          have hsc : Tendsto (fun u : ℝ ↦ a⁻¹ * u) (𝓝[<] (a * x)) (𝓝[<] x) := by
            simpa [inv_mul_cancel_left₀ ha] using
              tendsto_mul_left_nhdsLT_of_pos (inv_pos.mpr hpos) (a * x)
          exact (hl.comp hsc).congr fun u ↦ by
            dsimp only [Function.comp_apply]; rw [mul_inv_cancel_left₀ ha]
        rw [leftLim_eq_of_not_tendsto _ h', leftLim_eq_of_not_tendsto _ h]
    rw [symmLimAvg_apply, hR, hL, symmLimAvg_apply]

/-- `symmLimAvg` is invariant under `u ↦ Real.exp (a * u)` for every nonzero `a : ℝ`. -/
theorem symmLimAvg_comp_exp_mul (f : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    symmLimAvg (fun u ↦ f (Real.exp (a * u))) x = symmLimAvg f (Real.exp (a * x)) := by
  have h1 := symmLimAvg_comp_mul_left (fun v ↦ f (Real.exp v)) ha x
  exact h1.trans (symmLimAvg_comp_exp f (a * x))

end SymmLimAvg

/-! ### 2. Closed Discrete Subsets of `ℝ` -/

section ClosedDiscrete

/-- A subset `E ⊆ ℝ` is closed and discrete if and only if its intersection with every compact
interval `[a, b]` is finite. -/
theorem isClosed_and_discrete_iff_finite_inter_Icc (E : Set ℝ) :
    (IsClosed E ∧ DiscreteTopology E) ↔ ∀ a b : ℝ, (E ∩ Icc a b).Finite := by
  constructor
  · rintro ⟨hclosed, hdisc⟩ a b
    have hcomp : IsCompact (E ∩ Icc a b) := isCompact_Icc.inter_left hclosed
    have hopen_pt : ∀ x ∈ E ∩ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ E ∩ U = {x} := by
      rintro x ⟨hxE, _⟩
      have hopen : IsOpen ({⟨x, hxE⟩} : Set E) := isOpen_discrete _
      rw [isOpen_induced_iff] at hopen
      obtain ⟨U, hUopen, hUeq⟩ := hopen
      refine ⟨U, hUopen, ?_, ?_⟩
      · have : (⟨x, hxE⟩ : E) ∈ Subtype.val ⁻¹' U := by rw [hUeq]; exact mem_singleton _
        exact this
      · ext y
        simp only [mem_inter_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hyE, hyU⟩
          have : (⟨y, hyE⟩ : E) ∈ Subtype.val ⁻¹' U := hyU
          rw [hUeq, mem_singleton_iff] at this
          exact congrArg Subtype.val this
        · rintro hy
          rw [hy]
          refine ⟨hxE, ?_⟩
          have : (⟨x, hxE⟩ : E) ∈ Subtype.val ⁻¹' U := by rw [hUeq]; exact mem_singleton _
          exact this
    choose U hUopen hxU hEU using hopen_pt
    have hcov : E ∩ Icc a b ⊆ ⋃ x : ↑(E ∩ Icc a b), U x.1 x.2 := fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩
    obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun x : ↑(E ∩ Icc a b) ↦ U x.1 x.2)
      (fun x ↦ hUopen x.1 x.2) hcov
    have hsub : E ∩ Icc a b ⊆ ↑(s.image Subtype.val) := by
      intro y hy
      obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (hs hy)
      have hyx : y = x.1 := by
        have : y ∈ E ∩ U x.1 x.2 := ⟨hy.1, hyU⟩
        rwa [hEU x.1 x.2, mem_singleton_iff] at this
      rw [hyx]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
    exact (s.image Subtype.val).finite_toSet.subset hsub
  · intro hfin
    constructor
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro x hx
      have hf : (E ∩ Icc (x - 1) (x + 1)).Finite := hfin (x - 1) (x + 1)
      have hsub_closed : IsClosed (E ∩ Icc (x - 1) (x + 1)) := hf.isClosed
      have hnot : x ∉ E ∩ Icc (x - 1) (x + 1) := fun h ↦ hx h.1
      obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hsub_closed.isOpen_compl x hnot
      refine ⟨min r 1, lt_min hrpos one_pos, fun y hy ↦ ?_⟩
      intro hyE
      have hy1 : y ∈ Icc (x - 1) (x + 1) := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have hlt : |y - x| < 1 := hy.trans_le (min_le_right _ _)
        exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hyr : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball] at hy ⊢
        exact hy.trans_le (min_le_left _ _)
      exact hrball hyr ⟨hyE, hy1⟩
    · rw [discreteTopology_iff_isOpen_singleton]
      intro ⟨x, hxE⟩
      have hf : ((E \ {x}) ∩ Icc (x - 1) (x + 1)).Finite :=
        (hfin (x - 1) (x + 1)).subset (inter_subset_inter_left _ sdiff_subset)
      have hnot : x ∉ (E \ {x}) ∩ Icc (x - 1) (x + 1) := fun h ↦ h.1.2 rfl
      obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hf.isClosed.isOpen_compl x hnot
      rw [isOpen_induced_iff]
      refine ⟨Metric.ball x (min r 1), Metric.isOpen_ball, ?_⟩
      ext ⟨y, hyE⟩
      simp only [mem_preimage, Metric.mem_ball, mem_singleton_iff, Subtype.mk.injEq]
      constructor
      · intro hy
        by_contra hne
        have hy1 : y ∈ Icc (x - 1) (x + 1) := by
          rw [Real.dist_eq] at hy
          have hlt : |y - x| < 1 := hy.trans_le (min_le_right _ _)
          exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
        have hyr : y ∈ Metric.ball x r := hy.trans_le (min_le_left _ _)
        exact hrball hyr ⟨⟨hyE, hne⟩, hy1⟩
      · rintro rfl
        simpa using lt_min hrpos one_pos

/-- Right gap lemma: if `E ∩ [x, x + r]` is finite and `r > 0`, there is `δ ∈ (0, r)` such that
`(x, x + δ]` is disjoint from `E`. -/
theorem exists_Ioc_disjoint_of_finite_inter_Icc {E : Set ℝ} {x r : ℝ} (hr : 0 < r)
    (hfin : (E ∩ Icc x (x + r)).Finite) :
    ∃ δ ∈ Ioo 0 r, Disjoint E (Ioc x (x + δ)) := by
  classical
  set S : Finset ℝ := (hfin.subset (inter_subset_inter_right E Ioc_subset_Icc_self)).toFinset
  by_cases hne : S.Nonempty
  · set m : ℝ := S.min' hne
    have hm_mem : m ∈ E ∩ Ioc x (x + r) := by
      have := S.min'_mem hne
      rwa [Finite.mem_toFinset] at this
    have hxm : x < m := hm_mem.2.1
    have hmr : m ≤ x + r := hm_mem.2.2
    refine ⟨(m - x) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Set.disjoint_left]
    intro y hyE hyI
    have hyS : y ∈ S := by
      rw [Finite.mem_toFinset]
      exact ⟨hyE, hyI.1, by linarith [hyI.2]⟩
    have hmy : m ≤ y := S.min'_le y hyS
    linarith [hyI.2]
  · refine ⟨r / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Set.disjoint_left]
    intro y hyE hyI
    have hyS : y ∈ S := by
      rw [Finite.mem_toFinset]
      exact ⟨hyE, hyI.1, by linarith [hyI.2]⟩
    exact hne ⟨y, hyS⟩

/-- Left gap lemma: if `E ∩ [x - r, x]` is finite and `r > 0`, there is `δ ∈ (0, r)` such that
`[x - δ, x)` is disjoint from `E`. -/
theorem exists_Ico_disjoint_of_finite_inter_Icc {E : Set ℝ} {x r : ℝ} (hr : 0 < r)
    (hfin : (E ∩ Icc (x - r) x).Finite) :
    ∃ δ ∈ Ioo 0 r, Disjoint E (Ico (x - δ) x) := by
  classical
  set S : Finset ℝ := (hfin.subset (inter_subset_inter_right E Ico_subset_Icc_self)).toFinset
  by_cases hne : S.Nonempty
  · set M : ℝ := S.max' hne
    have hM_mem : M ∈ E ∩ Ico (x - r) x := by
      have := S.max'_mem hne
      rwa [Finite.mem_toFinset] at this
    have hMx : M < x := hM_mem.2.2
    have hrM : x - r ≤ M := hM_mem.2.1
    refine ⟨(x - M) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Set.disjoint_left]
    intro y hyE hyI
    have hyS : y ∈ S := by
      rw [Finite.mem_toFinset]
      exact ⟨hyE, by linarith [hyI.1], hyI.2⟩
    have hyM : y ≤ M := S.le_max' y hyS
    linarith [hyI.1]
  · refine ⟨r / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Set.disjoint_left]
    intro y hyE hyI
    have hyS : y ∈ S := by
      rw [Finite.mem_toFinset]
      exact ⟨hyE, by linarith [hyI.1], hyI.2⟩
    exact hne ⟨y, hyS⟩

/-- Every finite subset of `ℝ` has finite intersection with every closed interval. -/
theorem finite_inter_Icc_of_finite {E : Set ℝ} (hE : E.Finite) (a b : ℝ) :
    (E ∩ Icc a b).Finite :=
  hE.subset inter_subset_left

/-- The `ℤ`-periodic translates of a finite set `E ⊆ ℝ` meet every compact interval `[a, b]` in
a finite set. -/
theorem finite_inter_Icc_zshift {E : Set ℝ} (hE : E.Finite) (a b : ℝ) :
    ({x : ℝ | ∃ e ∈ E, ∃ m : ℤ, x = e + m} ∩ Icc a b).Finite := by
  have hsub : {x : ℝ | ∃ e ∈ E, ∃ m : ℤ, x = e + m} ∩ Icc a b ⊆
      ⋃ e ∈ E, ((fun m : ℤ ↦ e + m) '' {m : ℤ | a - e ≤ m ∧ (m : ℝ) ≤ b - e}) := by
    rintro x ⟨⟨e, he, m, rfl⟩, hax, hxb⟩
    refine mem_biUnion he ⟨m, ⟨by linarith, by linarith⟩, rfl⟩
  refine (hE.biUnion fun e _ ↦ ?_).subset hsub
  have hIcc : ({m : ℤ | a - e ≤ m ∧ (m : ℝ) ≤ b - e}).Finite := by
    refine (Set.finite_Icc ⌈a - e⌉ ⌊b - e⌋).subset fun m hm ↦ ?_
    exact ⟨Int.ceil_le.mpr hm.1, Int.le_floor.mpr hm.2⟩
  exact hIcc.image _

/-- Any locally finite subset of `ℝ` is countable and therefore has Lebesgue measure zero. -/
theorem volume_eq_zero_of_finite_inter_Icc {E : Set ℝ}
    (hfin : ∀ a b : ℝ, (E ∩ Icc a b).Finite) : volume E = 0 := by
  have hcount : E.Countable := by
    have hcov : E = ⋃ n : ℕ, (E ∩ Icc (-(n : ℝ)) n) := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_Icc]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge |x|
        exact ⟨n, hx, by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩
      · rintro ⟨_, hx, _⟩; exact hx
    rw [hcov]
    exact countable_iUnion fun n ↦ (hfin _ _).countable
  exact hcount.measure_zero volume

end ClosedDiscrete

/-! ### 3. Piecewise `C¹` and Piecewise Smooth Functions on `ℝ` and `(0, ∞)` -/

section PiecewiseReal

/-- A function `f : ℝ → ℂ` is piecewise `C¹` with singularity set `E ⊆ ℝ` if `E` is locally
finite (equivalently closed and discrete), `f` is `C¹` on `Eᶜ`, and both `f` and `deriv f` have
finite right and left limits at every `x ∈ E`. -/
structure IsPiecewiseC1Real (f : ℝ → ℂ) (E : Set ℝ) : Prop where
  /-- `E` meets every compact interval in a finite set. -/
  finite_inter_Icc : ∀ a b : ℝ, (E ∩ Icc a b).Finite
  /-- `f` is continuously differentiable on the open complement `Eᶜ`. -/
  contDiffOn : ContDiffOn ℝ 1 f Eᶜ
  /-- `f` has a finite right limit at every `x ∈ E`. -/
  hasRightLim : ∀ x ∈ E, ∃ l, Tendsto f (𝓝[>] x) (𝓝 l)
  /-- `f` has a finite left limit at every `x ∈ E`. -/
  hasLeftLim : ∀ x ∈ E, ∃ l, Tendsto f (𝓝[<] x) (𝓝 l)
  /-- `deriv f` has a finite right limit at every `x ∈ E`. -/
  hasRightLim_deriv : ∀ x ∈ E, ∃ l, Tendsto (deriv f) (𝓝[>] x) (𝓝 l)
  /-- `deriv f` has a finite left limit at every `x ∈ E`. -/
  hasLeftLim_deriv : ∀ x ∈ E, ∃ l, Tendsto (deriv f) (𝓝[<] x) (𝓝 l)

/-- A function `f : ℝ → ℂ` is piecewise smooth with singularity set `E ⊆ ℝ` if `E` is locally
finite (equivalently closed and discrete), `f` is `C^∞` on `Eᶜ`, and every iterated derivative
`iteratedDeriv k f` has finite right and left limits at every `x ∈ E`. -/
structure IsPiecewiseSmoothReal (f : ℝ → ℂ) (E : Set ℝ) : Prop where
  /-- `E` meets every compact interval in a finite set. -/
  finite_inter_Icc : ∀ a b : ℝ, (E ∩ Icc a b).Finite
  /-- `f` is smooth on the open complement `Eᶜ`. -/
  contDiffOn : ContDiffOn ℝ ∞ f Eᶜ
  /-- Every iterated derivative has a finite right limit at every `x ∈ E`. -/
  hasRightLim_iteratedDeriv : ∀ k : ℕ, ∀ x ∈ E, ∃ l, Tendsto (iteratedDeriv k f) (𝓝[>] x) (𝓝 l)
  /-- Every iterated derivative has a finite left limit at every `x ∈ E`. -/
  hasLeftLim_iteratedDeriv : ∀ k : ℕ, ∀ x ∈ E, ∃ l, Tendsto (iteratedDeriv k f) (𝓝[<] x) (𝓝 l)

/-- Every piecewise smooth function on `ℝ` is piecewise `C¹`. -/
theorem IsPiecewiseSmoothReal.toPiecewiseC1Real {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseSmoothReal f E) : IsPiecewiseC1Real f E where
  finite_inter_Icc := hf.finite_inter_Icc
  contDiffOn := hf.contDiffOn.of_le (by simp)
  hasRightLim x hx := by simpa [iteratedDeriv_zero] using hf.hasRightLim_iteratedDeriv 0 x hx
  hasLeftLim x hx := by simpa [iteratedDeriv_zero] using hf.hasLeftLim_iteratedDeriv 0 x hx
  hasRightLim_deriv x hx := by simpa [iteratedDeriv_one] using hf.hasRightLim_iteratedDeriv 1 x hx
  hasLeftLim_deriv x hx := by simpa [iteratedDeriv_one] using hf.hasLeftLim_iteratedDeriv 1 x hx

/-- The complement of the singularity set of a piecewise `C¹` function is open. -/
theorem IsPiecewiseC1Real.isOpen_compl {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) : IsOpen Eᶜ :=
  ((isClosed_and_discrete_iff_finite_inter_Icc E).mpr hf.finite_inter_Icc).1.isOpen_compl

/-- A piecewise `C¹` function is continuous at every point outside `E`. -/
theorem IsPiecewiseC1Real.continuousAt_of_notMem {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) {x : ℝ} (hx : x ∉ E) : ContinuousAt f x :=
  hf.contDiffOn.continuousOn.continuousAt (hf.isOpen_compl.mem_nhds hx)

/-- A piecewise `C¹` function is differentiable at every `x ∉ E`. -/
theorem IsPiecewiseC1Real.differentiableAt_of_notMem {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) {x : ℝ} (hx : x ∉ E) : DifferentiableAt ℝ f x :=
  (hf.contDiffOn.differentiableOn one_ne_zero).differentiableAt (hf.isOpen_compl.mem_nhds hx)

/-- The derivative of a piecewise `C¹` function is continuous at every `x ∉ E`. -/
theorem IsPiecewiseC1Real.continuousAt_deriv_of_notMem {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) {x : ℝ} (hx : x ∉ E) : ContinuousAt (deriv f) x := by
  have hcont : ContinuousOn (deriv f) Eᶜ :=
    hf.contDiffOn.continuousOn_deriv_of_isOpen hf.isOpen_compl le_rfl
  exact hcont.continuousAt (hf.isOpen_compl.mem_nhds hx)

/-- A piecewise `C¹` function has a finite right limit at every `x : ℝ`. -/
theorem IsPiecewiseC1Real.hasRightLim_all {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) (x : ℝ) : ∃ l, Tendsto f (𝓝[>] x) (𝓝 l) := by
  by_cases hx : x ∈ E
  · exact hf.hasRightLim x hx
  · exact ⟨f x, (hf.continuousAt_of_notMem hx).tendsto.mono_left nhdsWithin_le_nhds⟩

/-- A piecewise `C¹` function has a finite left limit at every `x : ℝ`. -/
theorem IsPiecewiseC1Real.hasLeftLim_all {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) (x : ℝ) : ∃ l, Tendsto f (𝓝[<] x) (𝓝 l) := by
  by_cases hx : x ∈ E
  · exact hf.hasLeftLim x hx
  · exact ⟨f x, (hf.continuousAt_of_notMem hx).tendsto.mono_left nhdsWithin_le_nhds⟩

/-- The derivative of a piecewise `C¹` function has a finite right limit at every `x : ℝ`. -/
theorem IsPiecewiseC1Real.hasRightLim_deriv_all {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) (x : ℝ) : ∃ l, Tendsto (deriv f) (𝓝[>] x) (𝓝 l) := by
  by_cases hx : x ∈ E
  · exact hf.hasRightLim_deriv x hx
  · exact ⟨deriv f x, (hf.continuousAt_deriv_of_notMem hx).tendsto.mono_left nhdsWithin_le_nhds⟩

/-- The derivative of a piecewise `C¹` function has a finite left limit at every `x : ℝ`. -/
theorem IsPiecewiseC1Real.hasLeftLim_deriv_all {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) (x : ℝ) : ∃ l, Tendsto (deriv f) (𝓝[<] x) (𝓝 l) := by
  by_cases hx : x ∈ E
  · exact hf.hasLeftLim_deriv x hx
  · exact ⟨deriv f x, (hf.continuousAt_deriv_of_notMem hx).tendsto.mono_left nhdsWithin_le_nhds⟩

/-- Any function on `ℝ` with both one-sided limits everywhere is bounded on every compact interval
`[a, b]`. -/
theorem exists_norm_le_on_Icc_of_oneSidedLims {g : ℝ → ℂ}
    (hR : ∀ x : ℝ, ∃ l, Tendsto g (𝓝[>] x) (𝓝 l))
    (hL : ∀ x : ℝ, ∃ l, Tendsto g (𝓝[<] x) (𝓝 l)) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, ‖g x‖ ≤ M := by
  have hloc : ∀ x ∈ Icc a b, ∃ ε > 0, ∃ M ≥ 0, ∀ y ∈ Ioo (x - ε) (x + ε), ‖g y‖ ≤ M := by
    intro x _
    obtain ⟨lR, hlR⟩ := hR x
    obtain ⟨lL, hlL⟩ := hL x
    have hR_ev : ∀ᶠ y in 𝓝[>] x, ‖g y‖ ≤ ‖lR‖ + 1 := by
      filter_upwards [hlR (Metric.ball_mem_nhds lR zero_lt_one)] with y hy
      have hy' : ‖g y - lR‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have := norm_sub_norm_le (g y) lR
      linarith
    have hL_ev : ∀ᶠ y in 𝓝[<] x, ‖g y‖ ≤ ‖lL‖ + 1 := by
      filter_upwards [hlL (Metric.ball_mem_nhds lL zero_lt_one)] with y hy
      have hy' : ‖g y - lL‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have := norm_sub_norm_le (g y) lL
      linarith
    obtain ⟨δR, hδR, hRsub⟩ := (Metric.nhdsWithin_basis_ball (x := x) (s := Ioi x)).mem_iff.mp hR_ev
    obtain ⟨δL, hδL, hLsub⟩ := (Metric.nhdsWithin_basis_ball (x := x) (s := Iio x)).mem_iff.mp hL_ev
    refine ⟨min δR δL, lt_min hδR hδL, max ‖g x‖ (max (‖lR‖ + 1) (‖lL‖ + 1)),
      le_trans (norm_nonneg _) (le_max_left _ _), fun y hy ↦ ?_⟩
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have hyL : y ∈ Metric.ball x δL ∩ Iio x := by
        refine ⟨?_, hlt⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1, min_le_right δR δL], by linarith⟩
      exact (hLsub hyL).trans (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_max_left _ _
    · have hyR : y ∈ Metric.ball x δR ∩ Ioi x := by
        refine ⟨?_, hgt⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [hy.2, min_le_left δR δL]⟩
      exact (hRsub hyR).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  choose ε hε M hM hbound using hloc
  have hcov : Icc a b ⊆ ⋃ x : Icc a b, Ioo (x.1 - ε x.1 x.2) (x.1 + ε x.1 x.2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, by linarith [hε x hx], by linarith [hε x hx]⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Icc a b ↦ Ioo (x.1 - ε x.1 x.2) (x.1 + ε x.1 x.2))
    (fun _ ↦ isOpen_Ioo) hcov
  refine ⟨∑ x ∈ s, M x.1 x.2, Finset.sum_nonneg fun x _ ↦ hM x.1 x.2, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hs hy)
  exact (hbound x.1 x.2 y hyx).trans
    (Finset.single_le_sum (fun z _ ↦ hM z.1 z.2) hx)

/-- A piecewise `C¹` function is bounded on every compact interval `[a, b]`. -/
theorem IsPiecewiseC1Real.exists_norm_le_on_Icc {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, ‖f x‖ ≤ M :=
  exists_norm_le_on_Icc_of_oneSidedLims hf.hasRightLim_all hf.hasLeftLim_all a b

/-- The derivative of a piecewise `C¹` function is bounded on every compact interval `[a, b]`. -/
theorem IsPiecewiseC1Real.exists_norm_deriv_le_on_Icc {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, ‖deriv f x‖ ≤ M :=
  exists_norm_le_on_Icc_of_oneSidedLims hf.hasRightLim_deriv_all hf.hasLeftLim_deriv_all a b

/-- A function continuous outside a locally finite set `E` is `AEStronglyMeasurable` on `ℝ`. -/
theorem aestronglyMeasurable_of_continuousOn_compl {g : ℝ → ℂ} {E : Set ℝ}
    (hfin : ∀ a b : ℝ, (E ∩ Icc a b).Finite) (hcont : ContinuousOn g Eᶜ) :
    AEStronglyMeasurable g volume := by
  have hmeas_zero : volume E = 0 := volume_eq_zero_of_finite_inter_Icc hfin
  have hopen : IsOpen Eᶜ := ((isClosed_and_discrete_iff_finite_inter_Icc E).mpr hfin).1.isOpen_compl
  have hrest : AEStronglyMeasurable g (volume.restrict Eᶜ) :=
    hcont.aestronglyMeasurable hopen.measurableSet
  have hae : ∀ᵐ x ∂volume, x ∈ Eᶜ := ae_iff.mpr (by simpa using hmeas_zero)
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at hrest

/-- A piecewise `C¹` function is `AEStronglyMeasurable` on `ℝ`. -/
theorem IsPiecewiseC1Real.aestronglyMeasurable {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) : AEStronglyMeasurable f volume :=
  aestronglyMeasurable_of_continuousOn_compl hf.finite_inter_Icc hf.contDiffOn.continuousOn

/-- The derivative of a piecewise `C¹` function is `AEStronglyMeasurable` on `ℝ`. -/
theorem IsPiecewiseC1Real.aestronglyMeasurable_deriv {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) : AEStronglyMeasurable (deriv f) volume :=
  aestronglyMeasurable_of_continuousOn_compl hf.finite_inter_Icc
    (hf.contDiffOn.continuousOn_deriv_of_isOpen hf.isOpen_compl le_rfl)

private theorem intervalIntegrable_of_aestronglyMeasurable_bdd {g : ℝ → ℂ}
    (hmeas : AEStronglyMeasurable g volume)
    (hbdd : ∀ c d : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc c d, ‖g x‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  obtain ⟨M, _, hM⟩ := hbdd (min a b) (max a b)
  have hint : IntegrableOn g (Icc (min a b) (max a b)) volume := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hmeas.restrict M ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hM x hx
  rw [intervalIntegrable_iff]
  exact hint.mono_set (Ioc_subset_Icc_self)

/-- A piecewise `C¹` function is interval-integrable on every interval `a..b`. -/
theorem IsPiecewiseC1Real.intervalIntegrable {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_of_aestronglyMeasurable_bdd hf.aestronglyMeasurable
    hf.exists_norm_le_on_Icc a b

/-- The derivative of a piecewise `C¹` function is interval-integrable on every `a..b`. -/
theorem IsPiecewiseC1Real.intervalIntegrable_deriv {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) (a b : ℝ) : IntervalIntegrable (deriv f) volume a b :=
  intervalIntegrable_of_aestronglyMeasurable_bdd hf.aestronglyMeasurable_deriv
    hf.exists_norm_deriv_le_on_Icc a b

/-- Local right-sided linear bound for a piecewise `C¹` function: for any `x : ℝ` and `r > 0`,
there exist `δ ∈ (0, r)` and `M ≥ 0` such that `‖f (x + u) - rightLim f x‖ ≤ M * u` for all
`u ∈ (0, δ]`. -/
theorem IsPiecewiseC1Real.exists_norm_sub_rightLim_le_mul {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∃ M ≥ 0, ∀ u ∈ Ioc 0 δ, ‖f (x + u) - rightLim f x‖ ≤ M * u := by
  obtain ⟨δ, hδ, hdisj⟩ :=
    exists_Ioc_disjoint_of_finite_inter_Icc hr (hf.finite_inter_Icc x (x + r))
  obtain ⟨M, hM0, hM⟩ := hf.exists_norm_deriv_le_on_Icc x (x + δ)
  refine ⟨δ, hδ, M, hM0, fun u hu ↦ ?_⟩
  have hR : Tendsto f (𝓝[>] x) (𝓝 (rightLim f x)) :=
    tendsto_rightLim_of_tendsto (hf.hasRightLim_all x)
  have hdiff : ∀ t ∈ Ioc x (x + δ), DifferentiableAt ℝ f t := fun t ht ↦
    hf.differentiableAt_of_notMem (Set.disjoint_right.mp hdisj ht)
  have hstep : ∀ ε ∈ Ioo 0 u, ‖f (x + u) - f (x + ε)‖ ≤ M * (u - ε) := by
    intro ε hε
    have hsub : Icc (x + ε) (x + u) ⊆ Ioc x (x + δ) := fun t ht ↦
      ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hu.2]⟩
    have hconv : Convex ℝ (Icc (x + ε) (x + u)) := convex_Icc _ _
    have hdiffAt : ∀ t ∈ Icc (x + ε) (x + u), DifferentiableAt ℝ f t :=
      fun t ht ↦ hdiff t (hsub ht)
    have hbound : ∀ t ∈ Icc (x + ε) (x + u), ‖deriv f t‖ ≤ M := fun t ht ↦
      hM t ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hu.2]⟩
    have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le hdiffAt hbound
      (left_mem_Icc.mpr (by linarith [hε.2])) (right_mem_Icc.mpr (by linarith [hε.2]))
    have hsub_eq : ‖(x + u) - (x + ε)‖ = u - ε := by
      rw [show (x + u) - (x + ε) = u - ε by ring, Real.norm_of_nonneg (by linarith [hε.2])]
    rwa [hsub_eq] at hmvt
  have hlimL : Tendsto (fun ε : ℝ ↦ ‖f (x + u) - f (x + ε)‖) (𝓝[>] 0)
      (𝓝 ‖f (x + u) - rightLim f x‖) := by
    have hshift : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝[>] 0) (𝓝[>] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝 0) (𝓝 (x + 0)) :=
          (continuous_const.add continuous_id).tendsto 0
        rw [add_zero] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); change x < x + ε; linarith
    exact ((tendsto_const_nhds.sub (hR.comp hshift)).norm)
  have hlimR : Tendsto (fun ε : ℝ ↦ M * (u - ε)) (𝓝[>] 0) (𝓝 (M * u)) := by
    have hc : Tendsto (fun ε : ℝ ↦ M * (u - ε)) (𝓝 0) (𝓝 (M * (u - 0))) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0
    rw [sub_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlimL hlimR
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hu.1) hstep)

/-- Local left-sided linear bound for a piecewise `C¹` function: for any `x : ℝ` and `r > 0`,
there exist `δ ∈ (0, r)` and `M ≥ 0` such that `‖f (x + u) - leftLim f x‖ ≤ M * (-u)` for all
`u ∈ [-δ, 0)`. -/
theorem IsPiecewiseC1Real.exists_norm_sub_leftLim_le_mul {f : ℝ → ℂ} {E : Set ℝ}
    (hf : IsPiecewiseC1Real f E) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∃ M ≥ 0, ∀ u ∈ Ico (-δ) 0, ‖f (x + u) - leftLim f x‖ ≤ M * (-u) := by
  obtain ⟨δ, hδ, hdisj⟩ :=
    exists_Ico_disjoint_of_finite_inter_Icc hr (hf.finite_inter_Icc (x - r) x)
  obtain ⟨M, hM0, hM⟩ := hf.exists_norm_deriv_le_on_Icc (x - δ) x
  refine ⟨δ, hδ, M, hM0, fun u hu ↦ ?_⟩
  have hL : Tendsto f (𝓝[<] x) (𝓝 (leftLim f x)) :=
    tendsto_leftLim_of_tendsto (hf.hasLeftLim_all x)
  have hdiff : ∀ t ∈ Ico (x - δ) x, DifferentiableAt ℝ f t := fun t ht ↦
    hf.differentiableAt_of_notMem (Set.disjoint_right.mp hdisj ht)
  have hstep : ∀ ε ∈ Ioo 0 (-u), ‖f (x + u) - f (x - ε)‖ ≤ M * (-u - ε) := by
    intro ε hε
    have hsub : Icc (x + u) (x - ε) ⊆ Ico (x - δ) x := fun t ht ↦
      ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hε.1]⟩
    have hconv : Convex ℝ (Icc (x + u) (x - ε)) := convex_Icc _ _
    have hdiffAt : ∀ t ∈ Icc (x + u) (x - ε), DifferentiableAt ℝ f t :=
      fun t ht ↦ hdiff t (hsub ht)
    have hbound : ∀ t ∈ Icc (x + u) (x - ε), ‖deriv f t‖ ≤ M := fun t ht ↦
      hM t ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hε.1]⟩
    have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le hdiffAt hbound
      (right_mem_Icc.mpr (by linarith [hε.2])) (left_mem_Icc.mpr (by linarith [hε.2]))
    have hsub_eq : ‖(x + u) - (x - ε)‖ = -u - ε := by
      rw [show (x + u) - (x - ε) = -(-u - ε) by ring, norm_neg,
        Real.norm_of_nonneg (by linarith [hε.2])]
    rwa [hsub_eq] at hmvt
  have hlimL : Tendsto (fun ε : ℝ ↦ ‖f (x + u) - f (x - ε)‖) (𝓝[>] 0)
      (𝓝 ‖f (x + u) - leftLim f x‖) := by
    have hshift : Tendsto (fun ε : ℝ ↦ x - ε) (𝓝[>] 0) (𝓝[<] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Tendsto (fun ε : ℝ ↦ x - ε) (𝓝 0) (𝓝 (x - 0)) :=
          (continuous_const.sub continuous_id).tendsto 0
        rw [sub_zero] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); change x - ε < x; linarith
    exact ((tendsto_const_nhds.sub (hL.comp hshift)).norm)
  have hlimR : Tendsto (fun ε : ℝ ↦ M * (-u - ε)) (𝓝[>] 0) (𝓝 (M * (-u))) := by
    have hc : Tendsto (fun ε : ℝ ↦ M * (-u - ε)) (𝓝 0) (𝓝 (M * (-u - 0))) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0
    rw [sub_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlimL hlimR
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (neg_pos.mpr hu.2)) hstep)

end PiecewiseReal

section PiecewisePos

/-- A function `φ : ℝ → ℂ` is piecewise `C¹` on `(0, ∞)` with finitely many isolated jump
singularities `S ⊂ (0, ∞)` if `φ` is `C¹` on `(0, ∞) \ S` and both `φ` and `eulerHomogOp φ`
have finite right and left limits at every `t ∈ S`. -/
structure IsPiecewiseC1Pos (φ : ℝ → ℂ) (S : Finset ℝ) : Prop where
  /-- Every singularity lies in `(0, ∞)`. -/
  pos : ∀ t ∈ S, 0 < t
  /-- `φ` is `C¹` away from `S` on `(0, ∞)`. -/
  contDiffOn : ContDiffOn ℝ 1 φ (Ioi 0 \ (S : Set ℝ))
  /-- `φ` has a finite right limit at every `t ∈ S`. -/
  hasRightLim : ∀ t ∈ S, ∃ l, Tendsto φ (𝓝[>] t) (𝓝 l)
  /-- `φ` has a finite left limit at every `t ∈ S`. -/
  hasLeftLim : ∀ t ∈ S, ∃ l, Tendsto φ (𝓝[<] t) (𝓝 l)
  /-- `eulerHomogOp φ` has a finite right limit at every `t ∈ S`. -/
  hasRightLim_euler : ∀ t ∈ S, ∃ l, Tendsto (eulerHomogOp φ) (𝓝[>] t) (𝓝 l)
  /-- `eulerHomogOp φ` has a finite left limit at every `t ∈ S`. -/
  hasLeftLim_euler : ∀ t ∈ S, ∃ l, Tendsto (eulerHomogOp φ) (𝓝[<] t) (𝓝 l)

/-- A function `φ : ℝ → ℂ` is piecewise smooth on `(0, ∞)` with finitely many isolated jump
singularities `S ⊂ (0, ∞)` if `φ` is `C^∞` on `(0, ∞) \ S` and every Euler iterate
`eulerHomogOp^[k] φ` has finite right and left limits at every `t ∈ S`. -/
structure IsPiecewiseSmoothPos (φ : ℝ → ℂ) (S : Finset ℝ) : Prop where
  /-- Every singularity lies in `(0, ∞)`. -/
  pos : ∀ t ∈ S, 0 < t
  /-- `φ` is smooth away from `S` on `(0, ∞)`. -/
  contDiffOn : ContDiffOn ℝ ∞ φ (Ioi 0 \ (S : Set ℝ))
  /-- Every Euler iterate has a finite right limit at every `t ∈ S`. -/
  hasRightLim_eulerIter : ∀ k : ℕ, ∀ t ∈ S, ∃ l, Tendsto (eulerHomogOp^[k] φ) (𝓝[>] t) (𝓝 l)
  /-- Every Euler iterate has a finite left limit at every `t ∈ S`. -/
  hasLeftLim_eulerIter : ∀ k : ℕ, ∀ t ∈ S, ∃ l, Tendsto (eulerHomogOp^[k] φ) (𝓝[<] t) (𝓝 l)

/-- Every piecewise smooth function on `(0, ∞)` is piecewise `C¹` on `(0, ∞)`. -/
theorem IsPiecewiseSmoothPos.toPiecewiseC1Pos {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseSmoothPos φ S) : IsPiecewiseC1Pos φ S where
  pos := hφ.pos
  contDiffOn := hφ.contDiffOn.of_le (by simp)
  hasRightLim t ht := by simpa using hφ.hasRightLim_eulerIter 0 t ht
  hasLeftLim t ht := by simpa using hφ.hasLeftLim_eulerIter 0 t ht
  hasRightLim_euler t ht := by simpa using hφ.hasRightLim_eulerIter 1 t ht
  hasLeftLim_euler t ht := by simpa using hφ.hasLeftLim_eulerIter 1 t ht

/-- On an open set `U ⊆ ℝ` where `φ` is differentiable at `Real.exp u`,
`deriv (fun v ↦ φ (Real.exp v)) u = eulerHomogOp φ (Real.exp u)`. -/
theorem deriv_comp_exp_eq_eulerHomogOp {φ : ℝ → ℂ} {u : ℝ}
    (hdiff : DifferentiableAt ℝ φ (Real.exp u)) :
    deriv (fun v ↦ φ (Real.exp v)) u = eulerHomogOp φ (Real.exp u) := by
  have h1 : HasDerivAt (fun v ↦ φ (Real.exp v)) (Real.exp u • deriv φ (Real.exp u)) u :=
    hdiff.hasDerivAt.scomp u (Real.hasDerivAt_exp u)
  rw [h1.deriv, eulerHomogOp_apply]

/-- The image of an open subset of `ℝ` under `Real.exp` is open. -/
theorem isOpen_exp_image {U : Set ℝ} (hU : IsOpen U) : IsOpen (Real.exp '' U) := by
  have heq : Real.exp '' U = Ioi 0 ∩ Real.log ⁻¹' U := by
    ext t
    simp only [mem_image, mem_inter_iff, mem_Ioi, mem_preimage]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.exp_pos u, by rwa [Real.log_exp]⟩
    · rintro ⟨ht0, htU⟩
      exact ⟨Real.log t, htU, Real.exp_log ht0⟩
  rw [heq]
  have hcont : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ (ne_of_gt ht)
  exact hcont.isOpen_inter_preimage isOpen_Ioi hU

/-- Iterated derivative of `u ↦ φ (Real.exp u)` equals `(eulerHomogOp^[k] φ) (Real.exp u)` on any
open set `U ⊆ ℝ` where `φ` is `C^k` on `Real.exp '' U`. -/
theorem iteratedDeriv_comp_exp_eq_eulerHomogOp_iterate {φ : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) :
    ∀ k : ℕ, ContDiffOn ℝ (k : ℕ∞) φ (Real.exp '' U) →
      ∀ u ∈ U, iteratedDeriv k (fun v ↦ φ (Real.exp v)) u = (eulerHomogOp^[k] φ) (Real.exp u) := by
  intro k
  induction k generalizing φ with
  | zero =>
    intro _ u _
    simp
  | succ k ih =>
    intro hφ u hu
    have hexp_open : IsOpen (Real.exp '' U) := isOpen_exp_image hU
    have hdiff1 : ∀ v ∈ U, DifferentiableAt ℝ φ (Real.exp v) := fun v hv ↦
      (hφ.differentiableOn (by simp)).differentiableAt
        (hexp_open.mem_nhds (mem_image_of_mem Real.exp hv))
    have hderiv_eq :
        EqOn (deriv (fun v ↦ φ (Real.exp v))) (fun v ↦ eulerHomogOp φ (Real.exp v)) U :=
      fun v hv ↦ deriv_comp_exp_eq_eulerHomogOp (hdiff1 v hv)
    have hcont_euler : ContDiffOn ℝ (k : ℕ∞) (eulerHomogOp φ) (Real.exp '' U) := by
      have hderiv_cont : ContDiffOn ℝ (k : ℕ∞) (deriv φ) (Real.exp '' U) := by
        have h1 : ContDiffOn ℝ ((k : ℕ∞) + 1) φ (Real.exp '' U) := by
          simpa [Nat.cast_add, Nat.cast_one] using hφ
        exact h1.deriv_of_isOpen hexp_open (by simp)
      rw [eulerHomogOp_def]
      exact contDiffOn_id.smul hderiv_cont
    rw [iteratedDeriv_succ', eulerHomogOp_iterate_succ']
    have hcongr : iteratedDeriv k (deriv (fun v ↦ φ (Real.exp v))) u =
        iteratedDeriv k (fun v ↦ eulerHomogOp φ (Real.exp v)) u :=
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hu) hderiv_eq).iteratedDeriv_eq k
    rw [hcongr]
    exact ih hcont_euler u hu

/-- The logarithmic pullback `u ↦ φ (Real.exp u)` of a piecewise `C¹` function on `(0, ∞)` is
piecewise `C¹` on `ℝ` with finite singularity set `Real.log '' S`. -/
theorem IsPiecewiseC1Pos.comp_exp {φ : ℝ → ℂ} {S : Finset ℝ} (hφ : IsPiecewiseC1Pos φ S) :
    IsPiecewiseC1Real (fun u ↦ φ (Real.exp u)) (Real.log '' (S : Set ℝ)) := by
  have hfin : (Real.log '' (S : Set ℝ)).Finite := S.finite_toSet.image Real.log
  have hopen_pos : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) :=
    isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have hmaps : MapsTo Real.exp (Real.log '' (S : Set ℝ))ᶜ (Ioi (0 : ℝ) \ (S : Set ℝ)) := by
    intro u hu
    refine ⟨Real.exp_pos u, fun hmem ↦ hu ?_⟩
    exact ⟨Real.exp u, hmem, Real.log_exp u⟩
  have hderiv_eq : ∀ u ∈ (Real.log '' (S : Set ℝ))ᶜ,
      deriv (fun v ↦ φ (Real.exp v)) u = eulerHomogOp φ (Real.exp u) := by
    intro u hu
    have hdiff : DifferentiableAt ℝ φ (Real.exp u) :=
      (hφ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (hopen_pos.mem_nhds (hmaps hu))
    exact deriv_comp_exp_eq_eulerHomogOp hdiff
  refine
    { finite_inter_Icc := finite_inter_Icc_of_finite hfin
      contDiffOn := hφ.contDiffOn.comp Real.contDiff_exp.contDiffOn hmaps
      hasRightLim := ?_
      hasLeftLim := ?_
      hasRightLim_deriv := ?_
      hasLeftLim_deriv := ?_ }
  · rintro _ ⟨t, htS, rfl⟩
    obtain ⟨l, hl⟩ := hφ.hasRightLim t htS
    refine ⟨l, tendsto_comp_exp_nhdsGT_iff.mpr ?_⟩
    rwa [Real.exp_log (hφ.pos t htS)]
  · rintro _ ⟨t, htS, rfl⟩
    obtain ⟨l, hl⟩ := hφ.hasLeftLim t htS
    refine ⟨l, tendsto_comp_exp_nhdsLT_iff.mpr ?_⟩
    rwa [Real.exp_log (hφ.pos t htS)]
  · rintro _ ⟨t, htS, rfl⟩
    obtain ⟨l, hl⟩ := hφ.hasRightLim_euler t htS
    refine ⟨l, ?_⟩
    have hl' : Tendsto (fun u ↦ eulerHomogOp φ (Real.exp u)) (𝓝[>] (Real.log t)) (𝓝 l) := by
      refine tendsto_comp_exp_nhdsGT_iff.mpr ?_
      rwa [Real.exp_log (hφ.pos t htS)]
    obtain ⟨δ, hδ, hdisj⟩ := exists_Ioc_disjoint_of_finite_inter_Icc zero_lt_one
      (finite_inter_Icc_of_finite hfin (Real.log t) (Real.log t + 1))
    refine hl'.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (lt_add_of_pos_right (Real.log t) hδ.1)] with u hu
    exact (hderiv_eq u (Set.disjoint_right.mp hdisj hu)).symm
  · rintro _ ⟨t, htS, rfl⟩
    obtain ⟨l, hl⟩ := hφ.hasLeftLim_euler t htS
    refine ⟨l, ?_⟩
    have hl' : Tendsto (fun u ↦ eulerHomogOp φ (Real.exp u)) (𝓝[<] (Real.log t)) (𝓝 l) := by
      refine tendsto_comp_exp_nhdsLT_iff.mpr ?_
      rwa [Real.exp_log (hφ.pos t htS)]
    obtain ⟨δ, hδ, hdisj⟩ := exists_Ico_disjoint_of_finite_inter_Icc zero_lt_one
      (finite_inter_Icc_of_finite hfin (Real.log t - 1) (Real.log t))
    refine hl'.congr' ?_
    filter_upwards [Ico_mem_nhdsLT (sub_lt_self (Real.log t) hδ.1)] with u hu
    exact (hderiv_eq u (Set.disjoint_right.mp hdisj hu)).symm

/-- The logarithmic pullback `u ↦ φ (Real.exp u)` of a piecewise smooth function on `(0, ∞)` is
piecewise smooth on `ℝ` with finite singularity set `Real.log '' S`. -/
theorem IsPiecewiseSmoothPos.comp_exp {φ : ℝ → ℂ} {S : Finset ℝ} (hφ : IsPiecewiseSmoothPos φ S) :
    IsPiecewiseSmoothReal (fun u ↦ φ (Real.exp u)) (Real.log '' (S : Set ℝ)) := by
  have hfin : (Real.log '' (S : Set ℝ)).Finite := S.finite_toSet.image Real.log
  have hopen_compl : IsOpen (Real.log '' (S : Set ℝ))ᶜ := hfin.isClosed.isOpen_compl
  have hmaps : MapsTo Real.exp (Real.log '' (S : Set ℝ))ᶜ (Ioi (0 : ℝ) \ (S : Set ℝ)) := by
    intro u hu
    refine ⟨Real.exp_pos u, fun hmem ↦ hu ?_⟩
    exact ⟨Real.exp u, hmem, Real.log_exp u⟩
  have hiter_eq : ∀ k : ℕ, ∀ u ∈ (Real.log '' (S : Set ℝ))ᶜ,
      iteratedDeriv k (fun v ↦ φ (Real.exp v)) u = (eulerHomogOp^[k] φ) (Real.exp u) := by
    intro k u hu
    refine iteratedDeriv_comp_exp_eq_eulerHomogOp_iterate hopen_compl k ?_ u hu
    exact (hφ.contDiffOn.of_le (by simp)).mono (image_subset_iff.mpr hmaps)
  refine
    { finite_inter_Icc := finite_inter_Icc_of_finite hfin
      contDiffOn := hφ.contDiffOn.comp Real.contDiff_exp.contDiffOn hmaps
      hasRightLim_iteratedDeriv := ?_
      hasLeftLim_iteratedDeriv := ?_ }
  · rintro k _ ⟨t, htS, rfl⟩
    obtain ⟨l, hl⟩ := hφ.hasRightLim_eulerIter k t htS
    refine ⟨l, ?_⟩
    have hl' : Tendsto (fun u ↦ (eulerHomogOp^[k] φ) (Real.exp u)) (𝓝[>] (Real.log t)) (𝓝 l) := by
      refine tendsto_comp_exp_nhdsGT_iff.mpr ?_
      rwa [Real.exp_log (hφ.pos t htS)]
    obtain ⟨δ, hδ, hdisj⟩ := exists_Ioc_disjoint_of_finite_inter_Icc zero_lt_one
      (finite_inter_Icc_of_finite hfin (Real.log t) (Real.log t + 1))
    refine hl'.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (lt_add_of_pos_right (Real.log t) hδ.1)] with u hu
    exact (hiter_eq k u (Set.disjoint_right.mp hdisj hu)).symm
  · rintro k _ ⟨t, htS, rfl⟩
    obtain ⟨l, hl⟩ := hφ.hasLeftLim_eulerIter k t htS
    refine ⟨l, ?_⟩
    have hl' : Tendsto (fun u ↦ (eulerHomogOp^[k] φ) (Real.exp u)) (𝓝[<] (Real.log t)) (𝓝 l) := by
      refine tendsto_comp_exp_nhdsLT_iff.mpr ?_
      rwa [Real.exp_log (hφ.pos t htS)]
    obtain ⟨δ, hδ, hdisj⟩ := exists_Ico_disjoint_of_finite_inter_Icc zero_lt_one
      (finite_inter_Icc_of_finite hfin (Real.log t - 1) (Real.log t))
    refine hl'.congr' ?_
    filter_upwards [Ico_mem_nhdsLT (sub_lt_self (Real.log t) hδ.1)] with u hu
    exact (hiter_eq k u (Set.disjoint_right.mp hdisj hu)).symm

/-- A piecewise `C¹` function on `(0, ∞)` is `AEStronglyMeasurable` on `(0, ∞)`. -/
theorem IsPiecewiseC1Pos.aestronglyMeasurable_Ioi {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) : AEStronglyMeasurable φ (volume.restrict (Ioi 0)) := by
  have hopen : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) :=
    isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have hvolS : volume (S : Set ℝ) = 0 := S.finite_toSet.countable.measure_zero volume
  have hrest : AEStronglyMeasurable φ (volume.restrict (Ioi (0 : ℝ) \ (S : Set ℝ))) :=
    hφ.contDiffOn.continuousOn.aestronglyMeasurable hopen.measurableSet
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), x ∈ (S : Set ℝ)ᶜ :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa using hvolS))
  have hmeq : volume.restrict (Ioi (0 : ℝ) \ (S : Set ℝ)) = volume.restrict (Ioi (0 : ℝ)) := by
    rw [sdiff_eq, inter_comm, ← Measure.restrict_restrict S.finite_toSet.measurableSet.compl,
      Measure.restrict_eq_self_of_ae_mem hae]
  rwa [hmeq] at hrest

/-- `eulerHomogOp φ` is `AEStronglyMeasurable` on `(0, ∞)` for piecewise `C¹` `φ`. -/
theorem IsPiecewiseC1Pos.aestronglyMeasurable_euler_Ioi {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) :
    AEStronglyMeasurable (eulerHomogOp φ) (volume.restrict (Ioi 0)) := by
  have hopen : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) :=
    isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have hvolS : volume (S : Set ℝ) = 0 := S.finite_toSet.countable.measure_zero volume
  have hcont_euler : ContinuousOn (eulerHomogOp φ) (Ioi (0 : ℝ) \ (S : Set ℝ)) := by
    rw [eulerHomogOp_def]
    exact continuousOn_id.smul (hφ.contDiffOn.continuousOn_deriv_of_isOpen hopen le_rfl)
  have hrest : AEStronglyMeasurable (eulerHomogOp φ)
      (volume.restrict (Ioi (0 : ℝ) \ (S : Set ℝ))) :=
    hcont_euler.aestronglyMeasurable hopen.measurableSet
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), x ∈ (S : Set ℝ)ᶜ :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa using hvolS))
  have hmeq : volume.restrict (Ioi (0 : ℝ) \ (S : Set ℝ)) = volume.restrict (Ioi (0 : ℝ)) := by
    rw [sdiff_eq, inter_comm, ← Measure.restrict_restrict S.finite_toSet.measurableSet.compl,
      Measure.restrict_eq_self_of_ae_mem hae]
  rwa [hmeq] at hrest

/-- A piecewise `C¹` function on `(0, ∞)` is locally integrable on `(0, ∞)`. -/
theorem IsPiecewiseC1Pos.locallyIntegrableOn {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) : LocallyIntegrableOn φ (Ioi 0) := by
  have hcomp := hφ.comp_exp
  intro t (ht : 0 < t)
  refine ⟨Icc (t / 2) (2 * t), nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  obtain ⟨M, _, hM⟩ := hcomp.exists_norm_le_on_Icc (Real.log (t / 2)) (Real.log (2 * t))
  have hsub : Icc (t / 2) (2 * t) ⊆ Ioi 0 := fun x hx ↦ show 0 < x by linarith [hx.1]
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (hφ.aestronglyMeasurable_Ioi.mono_measure (Measure.restrict_mono hsub le_rfl)) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hxpos : 0 < x := hsub hx
  have hlog : Real.log x ∈ Icc (Real.log (t / 2)) (Real.log (2 * t)) :=
    ⟨Real.log_le_log (by linarith) hx.1, Real.log_le_log hxpos hx.2⟩
  simpa [Real.exp_log hxpos] using hM (Real.log x) hlog

/-- `eulerHomogOp φ` is locally integrable on `(0, ∞)` for piecewise `C¹` `φ`. -/
theorem IsPiecewiseC1Pos.locallyIntegrableOn_euler {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) : LocallyIntegrableOn (eulerHomogOp φ) (Ioi 0) := by
  have hcomp := hφ.comp_exp
  have hopen_pos : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) :=
    isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have hvolS : volume (S : Set ℝ) = 0 := S.finite_toSet.countable.measure_zero volume
  intro t (ht : 0 < t)
  refine ⟨Icc (t / 2) (2 * t), nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  obtain ⟨M, _, hM⟩ := hcomp.exists_norm_deriv_le_on_Icc (Real.log (t / 2)) (Real.log (2 * t))
  have hsub : Icc (t / 2) (2 * t) ⊆ Ioi 0 := fun x hx ↦ show 0 < x by linarith [hx.1]
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (hφ.aestronglyMeasurable_euler_Ioi.mono_measure (Measure.restrict_mono hsub le_rfl)) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hvolS)] with x hx hxS
  have hxpos : 0 < x := hsub hx
  have hdiff : DifferentiableAt ℝ φ x :=
    (hφ.contDiffOn.differentiableOn one_ne_zero).differentiableAt (hopen_pos.mem_nhds ⟨hxpos, hxS⟩)
  have heq : deriv (fun v ↦ φ (Real.exp v)) (Real.log x) = eulerHomogOp φ x := by
    simpa [Real.exp_log hxpos] using
      deriv_comp_exp_eq_eulerHomogOp (φ := φ) (u := Real.log x) (by rwa [Real.exp_log hxpos])
  have hlog : Real.log x ∈ Icc (Real.log (t / 2)) (Real.log (2 * t)) :=
    ⟨Real.log_le_log (by linarith) hx.1, Real.log_le_log hxpos hx.2⟩
  rw [← heq]
  exact hM (Real.log x) hlog

end PiecewisePos

end MeasureTheory
