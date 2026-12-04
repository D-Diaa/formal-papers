/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionSpace.GeneralizedOrlicz.PhiFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Regularity Conditions, Scaling Indices, and Witnesses for Generalized $\Phi$-Functions

This module develops regularity and growth conditions for generalized $\Phi$-functions on a
measurable or pseudometric measure space, together with concrete examples and separation witnesses:
1. Boundedness and continuity conditions `(A0)` (`HasA0`), weak `(A0)` (`HasWeakA0`,
   `HasWeakA0Alt`), `(A1)` (`HasA1`), and `(A2)` (`HasA2`), plus the linear lower bound under
   weak `(A0)`.
2. Quantitative scaling indices `(aInc)_p` (`HasAIncWith`, `HasAInc`, `HasPhiInc`, `HasAIncSome`)
   and `(aDec)_q` (`HasADecWith`, `HasADec`, `HasPhiDec`, `HasADecSome`), with scaling and
   $\Delta_2$-doubling estimates.
3. Concrete witnesses: constant exponent `powerPhi`, double phase `doublePhasePhi`, the
   barrier `juustiBarrierPhi`, and the singular weak $\Phi$-function `juustiSingularPhi`.

## Main definitions

* `PaperLib.MeasureTheory.GeneralizedOrlicz.HasA0`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.HasWeakA0`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.HasWeakA0Alt`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.HasA1`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.HasA2`.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.HasAIncWith`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.HasAInc`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.HasPhiInc`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.HasAIncSome`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.HasADecWith`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.HasADec`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.HasPhiDec`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.HasADecSome`.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.powerPhi`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.doublePhasePhi`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.juustiBarrierPhi`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.juustiSingularPhi`.

## Main results

* `PaperLib.MeasureTheory.GeneralizedOrlicz.hasWeakA0_iff_hasWeakA0Alt`: equivalence of the
  one-parameter and two-parameter formulations of weak `(A0)` for weak $\Phi$-functions.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.IsWeakPhiFunctionOnWith.le_mul_phiExt_add_of_one_le`:
  linear lower growth bound under weak `(A0)`.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.HasADecWith.add_le`: quantitative $\Delta_2$-doubling
  estimate under `(aDec)_q`.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.not_hasADecSome_juustiBarrierPhi` and
  `PaperLib.MeasureTheory.GeneralizedOrlicz.not_hasWeakA0_juustiSingularPhi`: separation witnesses
  showing independence of `(aDec)` and weak `(A0)`.

## References

* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Lecture Notes in
  Mathematics 2236, Springer, 2019, doi:10.1007/978-3-030-15100-3.
* J. Musielak, *Orlicz Spaces and Modular Spaces*, Lecture Notes in Mathematics 1034, Springer,
  1983, doi:10.1007/bfb0072210.
* P. A. Hästö, *The maximal operator on generalized Orlicz spaces*, J. Funct. Anal. 269 (2015),
  4038–4048, doi:10.1016/j.jfa.2015.10.002.
* L. Diening, *Maximal function on Musielak–Orlicz spaces and generalized Lebesgue spaces*,
  Bull. Sci. Math. 129 (2005), 657–700, doi:10.1016/j.bulsci.2003.10.003.
* X. Fan and C.-X. Guan, *Uniform convexity of Musielak–Orlicz–Sobolev spaces and applications*,
  Nonlinear Anal. 73 (2010), 163–175, doi:10.1016/j.na.2010.03.009.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory.GeneralizedOrlicz

section RegularityConditions

variable {α : Type*} [MeasurableSpace α]

/-- Condition `(A0)`: there exists `β ∈ (0, 1)` such that `φ x β ≤ 1 ≤ φ x β⁻¹` for
`μ`-almost every `x ∈ Ω`. -/
@[expose] def HasA0 (μ : Measure α) (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ β : ℝ≥0, 0 < β ∧ β < 1 ∧ ∀ᵐ x ∂(μ.restrict Ω), φ x β ≤ 1 ∧ 1 ≤ φ x β⁻¹

/-- Weak `(A0)` condition: there exists `β > 0` such that `1 ≤ φ x β` for
`μ`-almost every `x ∈ Ω`. -/
@[expose] def HasWeakA0 (μ : Measure α) (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ β : ℝ≥0, 0 < β ∧ ∀ᵐ x ∂(μ.restrict Ω), 1 ≤ φ x β

/-- Equivalent two-parameter form of weak `(A0)`: there exist `β > 0` and `δ > 0` such that
`δ ≤ φ x β` for `μ`-almost every `x ∈ Ω`. -/
@[expose] def HasWeakA0Alt (μ : Measure α) (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ β δ : ℝ≥0, 0 < β ∧ 0 < δ ∧ ∀ᵐ x ∂(μ.restrict Ω), (δ : ℝ≥0∞) ≤ φ x β

@[grind =] theorem hasA0_iff {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasA0 μ Ω φ ↔ ∃ β : ℝ≥0, 0 < β ∧ β < 1 ∧
      ∀ᵐ x ∂(μ.restrict Ω), φ x β ≤ 1 ∧ 1 ≤ φ x β⁻¹ := Iff.rfl

@[grind =] theorem hasWeakA0_iff {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasWeakA0 μ Ω φ ↔ ∃ β : ℝ≥0, 0 < β ∧ ∀ᵐ x ∂(μ.restrict Ω), 1 ≤ φ x β := Iff.rfl

@[grind =] theorem hasWeakA0Alt_iff {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasWeakA0Alt μ Ω φ ↔ ∃ β δ : ℝ≥0, 0 < β ∧ 0 < δ ∧
      ∀ᵐ x ∂(μ.restrict Ω), (δ : ℝ≥0∞) ≤ φ x β := Iff.rfl

/-- Condition `(A0)` implies the weak `(A0)` condition. -/
theorem HasWeakA0.of_hasA0 {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : HasA0 μ Ω φ) : HasWeakA0 μ Ω φ := by
  obtain ⟨β, hβ0, _, hβ⟩ := h
  exact ⟨β⁻¹, inv_pos.2 hβ0, hβ.mono fun _ hx ↦ hx.2⟩

/-- For any weak `Φ`-function `φ ∈ Φ_w(Ω)` on a measurable set `Ω`,
`HasWeakA0` is equivalent to `HasWeakA0Alt`. -/
theorem hasWeakA0_iff_hasWeakA0Alt {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) :
    HasWeakA0 μ Ω φ ↔ HasWeakA0Alt μ Ω φ := by
  constructor
  · rintro ⟨β, hβ0, hβ⟩
    exact ⟨β, 1, hβ0, zero_lt_one, hβ⟩
  · rintro ⟨β, δ, hβ0, hδ0, hbd⟩
    rcases le_or_gt 1 δ with h1δ | hδ1
    · exact ⟨β, hβ0, hbd.mono fun _ hx ↦ (ENNReal.coe_le_coe.2 h1δ).trans hx⟩
    · have hL0 : 0 < L := zero_lt_one.trans_le hφ.one_le
      let t : ℝ≥0 := L * β / δ
      have ht0 : 0 < t := div_pos (mul_pos hL0 hβ0) hδ0
      have hβt : β ≤ t := by
        refine (le_div_iff₀ hδ0).2 ?_
        have h1 : β * δ ≤ β * 1 := mul_le_mul_of_nonneg_left hδ1.le zero_le
        have h2 : β ≤ L * β := le_mul_of_one_le_left zero_le hφ.one_le
        simpa only [mul_one] using h1.trans (by simpa only [mul_one] using h2)
      refine ⟨t, ht0, ?_⟩
      filter_upwards [hbd, ae_restrict_mem hΩ] with x hx hmem
      have hinc := hφ.aInc_one hmem hβ0 hβt
      have hdiv : (δ : ℝ≥0∞) / (β : ℝ≥0∞) ≤ φ x β / (β : ℝ≥0∞) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hx bot_le
      have hchain : (δ : ℝ≥0∞) / (β : ℝ≥0∞) ≤ (L : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞)) :=
        hdiv.trans hinc
      have ht0' : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ht0.ne'
      have hβ0' : (β : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hβ0.ne'
      have hL0' : (L : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hL0.ne'
      have heq : (δ : ℝ≥0∞) * (t : ℝ≥0∞) = (L : ℝ≥0∞) * (β : ℝ≥0∞) := by
        rw [← ENNReal.coe_mul, ← ENNReal.coe_mul]
        congr 1
        dsimp [t]
        field_simp [hδ0.ne']
      have hcancel : (L : ℝ≥0∞) * (β : ℝ≥0∞) ≤ (L : ℝ≥0∞) * (β : ℝ≥0∞) * φ x t := by
        calc (L : ℝ≥0∞) * (β : ℝ≥0∞)
            = (t : ℝ≥0∞) * (δ : ℝ≥0∞) := by rw [← heq, mul_comm]
          _ = (t : ℝ≥0∞) * ((β : ℝ≥0∞) * ((δ : ℝ≥0∞) / (β : ℝ≥0∞))) := by
              rw [ENNReal.mul_div_cancel hβ0' ENNReal.coe_ne_top]
          _ ≤ (t : ℝ≥0∞) * ((β : ℝ≥0∞) * ((L : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hchain zero_le) zero_le
          _ = (L : ℝ≥0∞) * (β : ℝ≥0∞) * ((t : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞))) := by
              simp only [div_eq_mul_inv]; ring
          _ = (L : ℝ≥0∞) * (β : ℝ≥0∞) * φ x t := by
              rw [ENNReal.mul_div_cancel ht0' ENNReal.coe_ne_top]
      have hLB0 : (L : ℝ≥0∞) * (β : ℝ≥0∞) ≠ 0 := mul_ne_zero hL0' hβ0'
      have hLBtop : (L : ℝ≥0∞) * (β : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
      exact (ENNReal.mul_le_mul_iff_right hLB0 hLBtop).1 (by simpa [mul_one] using hcancel)

/-- Lower linear growth bound under weak `(A0)`:
if `φ ∈ Φ_w(Ω)` and `1 ≤ φ x β` (`0 < β`), then `t ≤ (L * β) * phiExt φ x t + β` for every
`t : ℝ≥0∞`. -/
theorem IsWeakPhiFunctionOnWith.le_mul_phiExt_add_of_one_le {Ω : Set α} {L β : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) {x : α} (hx : x ∈ Ω)
    (hβ0 : 0 < β) (hxβ : 1 ≤ φ x β) (t : ℝ≥0∞) :
    t ≤ ((L * β : ℝ≥0) : ℝ≥0∞) * phiExt φ x t + (β : ℝ≥0∞) := by
  cases t with
  | top =>
    have hLβ0 : ((L * β : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 (mul_pos (zero_lt_one.trans_le hφ.one_le) hβ0).ne'
    rw [hφ.phiExt_top hx, ENNReal.mul_top hLβ0, top_add]
  | coe r =>
    rw [hφ.phiExt_coe hx r]
    rcases le_or_gt r β with hrβ | hβr
    · exact (ENNReal.coe_le_coe.2 hrβ).trans le_add_self
    · have hinc := hφ.aInc_one hx hβ0 hβr.le
      have hr0' : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (hβ0.trans hβr).ne'
      have hβ0' : (β : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hβ0.ne'
      have hβinv : (β : ℝ≥0∞)⁻¹ ≤ φ x β / (β : ℝ≥0∞) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hxβ bot_le
      have h1 : (β : ℝ≥0∞)⁻¹ ≤ (L : ℝ≥0∞) * (φ x r / (r : ℝ≥0∞)) := hβinv.trans hinc
      have h2 : (r : ℝ≥0∞) ≤ ((L * β : ℝ≥0) : ℝ≥0∞) * φ x r := by
        rw [ENNReal.coe_mul]
        calc (r : ℝ≥0∞)
            = (r : ℝ≥0∞) * ((β : ℝ≥0∞) * (β : ℝ≥0∞)⁻¹) := by
              rw [ENNReal.mul_inv_cancel hβ0' ENNReal.coe_ne_top, mul_one]
          _ ≤ (r : ℝ≥0∞) * ((β : ℝ≥0∞) * ((L : ℝ≥0∞) * (φ x r / (r : ℝ≥0∞)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 zero_le) zero_le
          _ = (L : ℝ≥0∞) * (β : ℝ≥0∞) * ((r : ℝ≥0∞) * (φ x r / (r : ℝ≥0∞))) := by ring
          _ = (L : ℝ≥0∞) * (β : ℝ≥0∞) * φ x r := by
              rw [ENNReal.mul_div_cancel hr0' ENNReal.coe_ne_top]
      exact h2.trans le_self_add

/-- Condition `(A1)` on a pseudometric measure space: there exists `β ∈ (0, 1)` such that for
every open ball `B = Metric.ball z r` (`r > 0`), for `μ`-a.e. `x, y ∈ B ∩ Ω` and every
`τ ∈ [1, (μ B)⁻¹]`, `β * φ⁻¹(x, τ) ≤ φ⁻¹(y, τ)`. -/
@[expose] def HasA1 {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (Ω : Set E) (φ : E → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ β : ℝ≥0, 0 < β ∧ β < 1 ∧
    ∀ (z : E) (r : ℝ), 0 < r →
      ∀ᵐ x ∂(μ.restrict (Metric.ball z r ∩ Ω)),
        ∀ᵐ y ∂(μ.restrict (Metric.ball z r ∩ Ω)),
          ∀ τ : ℝ≥0∞, 1 ≤ τ → τ ≤ (μ (Metric.ball z r))⁻¹ →
            (β : ℝ≥0∞) * phiLeftInv φ x τ ≤ phiLeftInv φ y τ

/-- Condition `(A2)`: for every `s > 0`, there exist `β ∈ (0, 1]` and
`h ∈ L¹(μ.restrict Ω) ∩ L^∞(μ.restrict Ω)` such that `β * φ⁻¹(x, τ) ≤ φ⁻¹(y, τ)` for a.e.
`x, y ∈ Ω` and every `τ ∈ [h(x) + h(y), s]`. -/
@[expose] def HasA2 (μ : Measure α) (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∀ s : ℝ≥0, 0 < s →
    ∃ β : ℝ≥0, 0 < β ∧ β ≤ 1 ∧
      ∃ h : α → ℝ, MemLp h 1 (μ.restrict Ω) ∧ MemLp h ⊤ (μ.restrict Ω) ∧
        ∀ᵐ x ∂(μ.restrict Ω), ∀ᵐ y ∂(μ.restrict Ω),
          ∀ τ : ℝ≥0∞, ENNReal.ofReal (h x + h y) ≤ τ → τ ≤ (s : ℝ≥0∞) →
            (β : ℝ≥0∞) * phiLeftInv φ x τ ≤ phiLeftInv φ y τ

/-- `(aInc)_p` on `Ω` with explicit constant `L ≥ 1`. -/
@[expose] def HasAIncWith {α : Type*} (Ω : Set α) (p : ℝ) (L : ℝ≥0)
    (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  1 ≤ L ∧ ∀ x ∈ Ω, ∀ ⦃a b : ℝ≥0⦄, 0 < a → a ≤ b →
    φ x a / (a : ℝ≥0∞) ^ p ≤ (L : ℝ≥0∞) * (φ x b / (b : ℝ≥0∞) ^ p)

/-- `(aInc)_p` on `Ω` (`∃ L ≥ 1, HasAIncWith Ω p L φ`). -/
@[expose] def HasAInc {α : Type*} (Ω : Set α) (p : ℝ) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ L : ℝ≥0, HasAIncWith Ω p L φ

/-- `(Inc)_p` on `Ω` (`HasAIncWith Ω p 1 φ`). -/
@[expose] def HasPhiInc {α : Type*} (Ω : Set α) (p : ℝ) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  HasAIncWith Ω p 1 φ

/-- `(aInc)` on `Ω`: satisfies `(aInc)_p` for some `p > 1`. -/
@[expose] def HasAIncSome {α : Type*} (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ p : ℝ, 1 < p ∧ HasAInc Ω p φ

/-- `(aDec)_q` on `Ω` with explicit constant `L ≥ 1`. -/
@[expose] def HasADecWith {α : Type*} (Ω : Set α) (q : ℝ) (L : ℝ≥0)
    (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  1 ≤ L ∧ ∀ x ∈ Ω, ∀ ⦃a b : ℝ≥0⦄, 0 < a → a ≤ b →
    φ x b / (b : ℝ≥0∞) ^ q ≤ (L : ℝ≥0∞) * (φ x a / (a : ℝ≥0∞) ^ q)

/-- `(aDec)_q` on `Ω` (`∃ L ≥ 1, HasADecWith Ω q L φ`). -/
@[expose] def HasADec {α : Type*} (Ω : Set α) (q : ℝ) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ L : ℝ≥0, HasADecWith Ω q L φ

/-- `(Dec)_q` on `Ω` (`HasADecWith Ω q 1 φ`). -/
@[expose] def HasPhiDec {α : Type*} (Ω : Set α) (q : ℝ) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  HasADecWith Ω q 1 φ

/-- `(aDec)` on `Ω`: satisfies `(aDec)_q` for some `q > 1`. -/
@[expose] def HasADecSome {α : Type*} (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ q : ℝ, 1 < q ∧ HasADec Ω q φ

end RegularityConditions

section ScalingLemmas

variable {α : Type*}

@[grind =] theorem hasAIncWith_iff {Ω : Set α} {p : ℝ} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasAIncWith Ω p L φ ↔
      1 ≤ L ∧ ∀ x ∈ Ω, ∀ ⦃a b : ℝ≥0⦄, 0 < a → a ≤ b →
        φ x a / (a : ℝ≥0∞) ^ p ≤ (L : ℝ≥0∞) * (φ x b / (b : ℝ≥0∞) ^ p) := Iff.rfl

@[grind =] theorem hasADecWith_iff {Ω : Set α} {q : ℝ} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasADecWith Ω q L φ ↔
      1 ≤ L ∧ ∀ x ∈ Ω, ∀ ⦃a b : ℝ≥0⦄, 0 < a → a ≤ b →
        φ x b / (b : ℝ≥0∞) ^ q ≤ (L : ℝ≥0∞) * (φ x a / (a : ℝ≥0∞) ^ q) := Iff.rfl

theorem IsWeakPhiFunctionOnWith.hasAIncWith_one [MeasurableSpace α] {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (h : IsWeakPhiFunctionOnWith Ω L φ) : HasAIncWith Ω 1 L φ :=
  ⟨h.one_le, fun x hx a b ha hab ↦ by simpa using h.aInc_one hx ha hab⟩

/-- Scaling up under `(aDec)_q` (`0 ≤ q`): `φ x (λ * t) ≤ L * λ ^ q * φ x t` for `1 ≤ λ`. -/
theorem HasADecWith.mul_le_of_one_le {Ω : Set α} {q : ℝ} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : HasADecWith Ω q L φ) (hq : 0 ≤ q) (hzero : ∀ x ∈ Ω, φ x 0 = 0)
    {x : α} (hx : x ∈ Ω) {lam : ℝ≥0} (hlam : 1 ≤ lam) (t : ℝ≥0) :
    φ x (lam * t) ≤ (L : ℝ≥0∞) * (lam : ℝ≥0∞) ^ q * φ x t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [hzero x hx]
  have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
  have hle : t ≤ lam * t := le_mul_of_one_le_left zero_le hlam
  have hdec := h.2 x hx ht_pos hle
  have hlt0 : ((lam * t : ℝ≥0) : ℝ≥0∞) ^ q ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 (mul_pos (zero_lt_one.trans_le hlam) ht_pos))
      ENNReal.coe_ne_top).ne'
  have hlt_top : ((lam * t : ℝ≥0) : ℝ≥0∞) ^ q ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hq ENNReal.coe_ne_top
  rw [ENNReal.div_le_iff hlt0 hlt_top] at hdec
  refine hdec.trans_eq ?_
  have ht0' : (t : ℝ≥0∞) ^ q ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 ht_pos) ENNReal.coe_ne_top).ne'
  have ht_top : (t : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq ENNReal.coe_ne_top
  have hrearr :
      (L : ℝ≥0∞) * (φ x t / (t : ℝ≥0∞) ^ q) * ((lam : ℝ≥0∞) ^ q * (t : ℝ≥0∞) ^ q) =
        (L : ℝ≥0∞) * (lam : ℝ≥0∞) ^ q * ((φ x t / (t : ℝ≥0∞) ^ q) * (t : ℝ≥0∞) ^ q) := by
    ring
  rw [ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hq, hrearr,
    ENNReal.div_mul_cancel ht0' ht_top]

/-- Extended-nonnegative scaling up under `(aDec)_q` (`0 ≤ q`):
`phiExt φ x (lam * u) ≤ K * lam ^ q * phiExt φ x u` for `1 ≤ lam` and `u : ℝ≥0∞`. -/
theorem HasADecWith.phiExt_mul_le_of_one_le [MeasurableSpace α] {Ω : Set α} {q : ℝ} {K L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (h : HasADecWith Ω q K φ) (hq : 0 ≤ q)
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) {x : α} (hx : x ∈ Ω) {lam : ℝ≥0} (hlam : 1 ≤ lam)
    (u : ℝ≥0∞) :
    phiExt φ x ((lam : ℝ≥0∞) * u) ≤ (K : ℝ≥0∞) * (lam : ℝ≥0∞) ^ q * phiExt φ x u := by
  cases u with
  | top =>
    have hlam_pos : (0 : ℝ≥0∞) < lam := ENNReal.coe_pos.2 (zero_lt_one.trans_le hlam)
    rw [ENNReal.mul_top hlam_pos.ne', hφ.phiExt_top hx,
      ENNReal.mul_top (mul_ne_zero (ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le h.1).ne')
        (ENNReal.rpow_pos hlam_pos ENNReal.coe_ne_top).ne')]
  | coe r =>
    rw [← ENNReal.coe_mul, hφ.phiExt_coe hx, hφ.phiExt_coe hx]
    exact h.mul_le_of_one_le hq (fun _ hx' ↦ hφ.map_zero hx') hx hlam r

/-- Doubling under `(aDec)_q` (`0 ≤ q`): `φ x (a + b) ≤ L * 2 ^ q * (φ x a + φ x b)`. -/
theorem HasADecWith.add_le {Ω : Set α} {q : ℝ} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : HasADecWith Ω q L φ) (hq : 0 ≤ q) (hmono : ∀ x ∈ Ω, Monotone (φ x))
    (hzero : ∀ x ∈ Ω, φ x 0 = 0) {x : α} (hx : x ∈ Ω) (a b : ℝ≥0) :
    φ x (a + b) ≤ (L : ℝ≥0∞) * (2 : ℝ≥0∞) ^ q * (φ x a + φ x b) := by
  have hmax : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
  calc φ x (a + b) ≤ φ x (2 * max a b) := hmono x hx hmax
    _ ≤ (L : ℝ≥0∞) * (2 : ℝ≥0∞) ^ q * φ x (max a b) := by
        simpa using h.mul_le_of_one_le hq hzero hx (by norm_num : (1 : ℝ≥0) ≤ 2) (max a b)
    _ ≤ (L : ℝ≥0∞) * (2 : ℝ≥0∞) ^ q * (φ x a + φ x b) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rcases max_cases a b with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
        · exact le_self_add
        · exact le_add_self

end ScalingLemmas

section Witnesses

variable {α : Type*}

/-- Constant-exponent generalized $\Phi$-function `powerPhi p x t = t ^ p`. -/
def powerPhi (p : ℝ) : α → ℝ≥0 → ℝ≥0∞ :=
  fun _ t ↦ (t : ℝ≥0∞) ^ p

theorem powerPhi_def (p : ℝ) :
    (powerPhi p : α → ℝ≥0 → ℝ≥0∞) = fun (_ : α) (t : ℝ≥0) ↦ (t : ℝ≥0∞) ^ p := by
  funext x t; unfold powerPhi; rfl

@[simp, grind =] theorem powerPhi_apply (p : ℝ) (x : α) (t : ℝ≥0) :
    powerPhi p x t = (t : ℝ≥0∞) ^ p := by
  unfold powerPhi; rfl

/-- For `1 ≤ p`, `powerPhi p` is a convex left-continuous $\Phi$-function everywhere (`Φ_c`). -/
theorem isConvexPhiFunction_powerPhi [MeasurableSpace α] {p : ℝ} (hp : 1 ≤ p) :
    IsConvexPhiFunction (α := α) (powerPhi p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine isConvexPhiFunctionOn_of_convex
    (fun f hf ↦ (ENNReal.continuous_rpow_const (y := p)).measurable.comp
      (hf.comp measurable_subtype_coe).coe_nnreal_ennreal)
    (fun _ _ _ _ h ↦ ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 h) hp0.le)
    (fun _ _ ↦ by simp [ENNReal.zero_rpow_of_pos hp0])
    (fun _ _ ↦ by
      have ht : Continuous (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p) :=
        ENNReal.continuous_rpow_const.comp ENNReal.continuous_coe
      rw [powerPhi_def]
      simpa [ENNReal.zero_rpow_of_pos hp0] using
        (ht.continuousAt (x := (0 : ℝ≥0))).tendsto.mono_left nhdsWithin_le_nhds)
    (fun _ _ ↦ by
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      let R : ℝ≥0 := (M + 1) ^ (1 / p) + 1
      refine (eventually_ge_atTop R).mono fun t ht ↦ ?_
      have hM1 : ((M + 1 : ℝ≥0) : ℝ≥0∞) ≤ (t : ℝ≥0∞) ^ p := by
        have hbase : ((M + 1 : ℝ≥0) : ℝ) ^ (1 / p) ≤ (t : ℝ) := by
          have : (M + 1 : ℝ≥0) ^ (1 / p) ≤ R := le_self_add
          exact_mod_cast this.trans ht
        have hpow : (((M + 1 : ℝ≥0) : ℝ) ^ (1 / p)) ^ p ≤ (t : ℝ) ^ p :=
          Real.rpow_le_rpow (by positivity) hbase hp0.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
        have hpow_enn : ((M + 1 : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal ((t : ℝ) ^ p) := by
          simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hpow
        have htp : ENNReal.ofReal ((t : ℝ) ^ p) = (t : ℝ≥0∞) ^ p := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg t) hp0.le,
            ENNReal.ofReal_coe_nnreal]
        exact hpow_enn.trans_eq htp
      exact (ENNReal.coe_lt_coe.2 (lt_add_one M)).trans_le hM1)
    (fun _ _ a b t₁ t₂ ht ↦ by
      have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ p) := convexOn_rpow hp
      have hmem1 : (a : ℝ) ∈ Ici (0 : ℝ) := NNReal.coe_nonneg a
      have hmem2 : (b : ℝ) ∈ Ici (0 : ℝ) := NNReal.coe_nonneg b
      have hcomb := hconv.2 hmem1 hmem2 (NNReal.coe_nonneg t₁) (NNReal.coe_nonneg t₂)
        (by exact_mod_cast ht)
      dsimp only [smul_eq_mul] at hcomb
      have hlhs : ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞) ^ p =
          ENNReal.ofReal (((t₁ : ℝ) * a + (t₂ : ℝ) * b) ^ p) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
        have harg : ENNReal.ofReal ((t₁ : ℝ) * a + (t₂ : ℝ) * b) =
            ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          push_cast; rfl
        rw [harg]
      have hrhs : ENNReal.ofReal ((t₁ : ℝ) * (a : ℝ) ^ p + (t₂ : ℝ) * (b : ℝ) ^ p) =
          (t₁ : ℝ≥0∞) * (a : ℝ≥0∞) ^ p + (t₂ : ℝ≥0∞) * (b : ℝ≥0∞) ^ p := by
        rw [ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg hmem1 _))
          (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg hmem2 _)),
          ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_mul (NNReal.coe_nonneg _),
          ← ENNReal.ofReal_rpow_of_nonneg hmem1 hp0.le,
          ← ENNReal.ofReal_rpow_of_nonneg hmem2 hp0.le,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]
      rw [powerPhi_apply, powerPhi_apply, powerPhi_apply, hlhs, ← hrhs]
      exact ENNReal.ofReal_le_ofReal hcomb)
    (fun _ _ t ↦ (ENNReal.continuous_rpow_const.comp ENNReal.continuous_coe).continuousWithinAt)

/-- `powerPhi p` satisfies `(A0)` on any `Ω : Set α` for `0 ≤ p`. -/
theorem hasA0_powerPhi [MeasurableSpace α] (μ : Measure α) (Ω : Set α) {p : ℝ} (hp : 0 ≤ p) :
    HasA0 μ Ω (powerPhi p) := by
  refine ⟨1 / 2, by norm_num, by norm_num, Eventually.of_forall fun _ ↦ ?_⟩
  rw [powerPhi_apply, powerPhi_apply]
  refine ⟨ENNReal.rpow_le_one (by norm_num) hp, ?_⟩
  rcases eq_or_lt_of_le hp with rfl | hp0
  · simp
  · exact ENNReal.one_le_rpow (by norm_num) hp0

/-- `powerPhi p` satisfies `(Inc)_p` on any `Ω : Set α`. -/
theorem hasPhiInc_powerPhi (Ω : Set α) (p : ℝ) :
    HasPhiInc (α := α) Ω p (powerPhi p) := by
  refine ⟨le_rfl, fun _ _ a b ha hab ↦ ?_⟩
  have ha0 : (a : ℝ≥0∞) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 ha) ENNReal.coe_ne_top).ne'
  have ha_top : (a : ℝ≥0∞) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.coe_ne_zero.2 ha.ne') ENNReal.coe_ne_top
  have hb_pos : 0 < b := ha.trans_le hab
  have hb0 : (b : ℝ≥0∞) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 hb_pos) ENNReal.coe_ne_top).ne'
  have hb_top : (b : ℝ≥0∞) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.coe_ne_zero.2 hb_pos.ne') ENNReal.coe_ne_top
  simp [powerPhi_apply, ENNReal.div_self ha0 ha_top, ENNReal.div_self hb0 hb_top]

/-- `powerPhi p` satisfies `(Dec)_p` on any `Ω : Set α`. -/
theorem hasPhiDec_powerPhi (Ω : Set α) (p : ℝ) :
    HasPhiDec (α := α) Ω p (powerPhi p) := by
  refine ⟨le_rfl, fun _ _ a b ha hab ↦ ?_⟩
  have ha0 : (a : ℝ≥0∞) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 ha) ENNReal.coe_ne_top).ne'
  have ha_top : (a : ℝ≥0∞) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.coe_ne_zero.2 ha.ne') ENNReal.coe_ne_top
  have hb_pos : 0 < b := ha.trans_le hab
  have hb0 : (b : ℝ≥0∞) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 hb_pos) ENNReal.coe_ne_top).ne'
  have hb_top : (b : ℝ≥0∞) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.coe_ne_zero.2 hb_pos.ne') ENNReal.coe_ne_top
  simp [powerPhi_apply, ENNReal.div_self ha0 ha_top, ENNReal.div_self hb0 hb_top]

/-- `powerPhi p` satisfies `(A1)` on any pseudometric measure space. -/
theorem hasA1_powerPhi {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (Ω : Set E) (p : ℝ) :
    HasA1 μ Ω (powerPhi p) :=
  ⟨1 / 2, by norm_num, by norm_num, fun _ _ _ ↦
    Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ τ _ _ ↦ by
      simp only [phiLeftInv_apply, powerPhi_apply]
      calc (((1 / 2 : ℝ≥0) : ℝ≥0∞)) * ⨅ (t : ℝ≥0) (_ : τ ≤ (t : ℝ≥0∞) ^ p), (t : ℝ≥0∞)
          ≤ 1 * ⨅ (t : ℝ≥0) (_ : τ ≤ (t : ℝ≥0∞) ^ p), (t : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_right (by norm_num) zero_le
        _ = ⨅ (t : ℝ≥0) (_ : τ ≤ (t : ℝ≥0∞) ^ p), (t : ℝ≥0∞) := one_mul _⟩

/-- `powerPhi p` satisfies `(A2)` on any measurable set. -/
theorem hasA2_powerPhi [MeasurableSpace α] (μ : Measure α) (Ω : Set α) (p : ℝ) :
    HasA2 μ Ω (powerPhi p) :=
  fun _ _ ↦ ⟨1, zero_lt_one, le_rfl, 0, MemLp.zero, MemLp.zero,
    Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ τ _ _ ↦ by
      simp [phiLeftInv_apply, powerPhi_apply]⟩

/-- Double-phase generalized $\Phi$-function `doublePhasePhi p q a x t = t ^ p + a x * t ^ q`. -/
def doublePhasePhi (p q : ℝ) (a : α → ℝ≥0) : α → ℝ≥0 → ℝ≥0∞ :=
  fun x t ↦ (t : ℝ≥0∞) ^ p + (a x : ℝ≥0∞) * (t : ℝ≥0∞) ^ q

theorem doublePhasePhi_def (p q : ℝ) (a : α → ℝ≥0) :
    doublePhasePhi p q a = fun (x : α) (t : ℝ≥0) ↦
      (t : ℝ≥0∞) ^ p + (a x : ℝ≥0∞) * (t : ℝ≥0∞) ^ q := by
  funext x t; unfold doublePhasePhi; rfl

@[simp, grind =] theorem doublePhasePhi_apply (p q : ℝ) (a : α → ℝ≥0) (x : α) (t : ℝ≥0) :
    doublePhasePhi p q a x t = (t : ℝ≥0∞) ^ p + (a x : ℝ≥0∞) * (t : ℝ≥0∞) ^ q := by
  unfold doublePhasePhi; rfl

/-- For `1 ≤ p ≤ q` and measurable `a : α → ℝ≥0`, `doublePhasePhi p q a` is a convex
left-continuous $\Phi$-function (`Φ_c`). -/
theorem isConvexPhiFunction_doublePhasePhi [MeasurableSpace α] {p q : ℝ} (hp : 1 ≤ p)
    (hpq : p ≤ q) {a : α → ℝ≥0} (ha : Measurable a) :
    IsConvexPhiFunction (doublePhasePhi p q a) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq : 1 ≤ q := hp.trans hpq
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp_conv := isConvexPhiFunction_powerPhi (α := α) hp
  have hq_conv := isConvexPhiFunction_powerPhi (α := α) hq
  refine isConvexPhiFunctionOn_of_convex
    (fun f hf ↦ ((ENNReal.continuous_rpow_const (y := p)).measurable.comp
      (hf.comp measurable_subtype_coe).coe_nnreal_ennreal).add
        (((ha.comp measurable_subtype_coe).coe_nnreal_ennreal).mul
          ((ENNReal.continuous_rpow_const (y := q)).measurable.comp
            (hf.comp measurable_subtype_coe).coe_nnreal_ennreal)))
    (fun x _ c d hcd ↦ add_le_add
      (hp_conv.isWeakPhiFunctionOnWith.monotone (x := x) trivial hcd)
      (mul_le_mul_of_nonneg_left
        (hq_conv.isWeakPhiFunctionOnWith.monotone (x := x) trivial hcd) zero_le))
    (fun x _ ↦ by simp [ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos hq0])
    (fun x _ ↦ by
      have ht1 := hp_conv.isWeakPhiFunctionOnWith.tendsto_zero (x := x) trivial
      have ht2 : Tendsto (fun t ↦ (a x : ℝ≥0∞) * powerPhi q x t) (𝓝[>] 0)
          (𝓝 ((a x : ℝ≥0∞) * 0)) :=
        ENNReal.Tendsto.const_mul (hq_conv.isWeakPhiFunctionOnWith.tendsto_zero (x := x) trivial)
          (Or.inr ENNReal.coe_ne_top)
      change Tendsto (fun t ↦ powerPhi p x t + (a x : ℝ≥0∞) * powerPhi q x t) (𝓝[>] 0) (𝓝 0)
      simpa only [mul_zero, add_zero] using ht1.add ht2)
    (fun x _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hp_conv.isWeakPhiFunctionOnWith.tendsto_top (x := x) trivial) tendsto_const_nhds
      (fun _ ↦ le_self_add) (fun _ ↦ le_top))
    (fun x _ u v t₁ t₂ ht ↦ by
      have hu1 := hp_conv.convex_le (x := x) trivial (a := u) (b := v) ht
      have hu2 := hq_conv.convex_le (x := x) trivial (a := u) (b := v) ht
      calc doublePhasePhi p q a x (t₁ * u + t₂ * v)
          ≤ ((t₁ : ℝ≥0∞) * (u : ℝ≥0∞) ^ p + (t₂ : ℝ≥0∞) * (v : ℝ≥0∞) ^ p) +
              (a x : ℝ≥0∞) * ((t₁ : ℝ≥0∞) * (u : ℝ≥0∞) ^ q + (t₂ : ℝ≥0∞) * (v : ℝ≥0∞) ^ q) :=
            add_le_add hu1 (mul_le_mul_of_nonneg_left hu2 zero_le)
        _ = (t₁ : ℝ≥0∞) * doublePhasePhi p q a x u + (t₂ : ℝ≥0∞) * doublePhasePhi p q a x v := by
            simp [doublePhasePhi]; ring)
    (fun x _ t ↦ (hp_conv.continuousWithinAt_Iic (x := x) trivial t).add
      (ENNReal.Tendsto.const_mul (hq_conv.continuousWithinAt_Iic (x := x) trivial t)
        (Or.inr ENNReal.coe_ne_top)))

/-- `doublePhasePhi p q a` satisfies `(Inc)_p` on `Ω` for `p ≤ q`. -/
theorem hasPhiInc_doublePhasePhi (Ω : Set α) {p q : ℝ} (hpq : p ≤ q) (a : α → ℝ≥0) :
    HasPhiInc (α := α) Ω p (doublePhasePhi p q a) := by
  refine ⟨le_rfl, fun x hx s t hs hst ↦ ?_⟩
  rw [ENNReal.coe_one, one_mul, doublePhasePhi_apply, doublePhasePhi_apply,
    ENNReal.add_div, ENNReal.add_div]
  have hp_inc := (hasPhiInc_powerPhi Ω p).2 x hx hs hst
  rw [ENNReal.coe_one, one_mul, powerPhi_apply, powerPhi_apply] at hp_inc
  refine add_le_add hp_inc ?_
  have hs0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hs.ne'
  have ht0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (hs.trans_le hst).ne'
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← ENNReal.rpow_sub _ _ hs0 ENNReal.coe_ne_top,
    ← ENNReal.rpow_sub _ _ ht0 ENNReal.coe_ne_top]
  exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 hst) (sub_nonneg.2 hpq)

/-- `doublePhasePhi p q a` satisfies `(Dec)_q` on `Ω` for `p ≤ q`. -/
theorem hasPhiDec_doublePhasePhi (Ω : Set α) {p q : ℝ} (hpq : p ≤ q) (a : α → ℝ≥0) :
    HasPhiDec (α := α) Ω q (doublePhasePhi p q a) := by
  refine ⟨le_rfl, fun x hx s t hs hst ↦ ?_⟩
  rw [ENNReal.coe_one, one_mul, doublePhasePhi_apply, doublePhasePhi_apply,
    ENNReal.add_div, ENNReal.add_div]
  refine add_le_add ?_ ?_
  · have ht_pos : 0 < t := hs.trans_le hst
    rw [← ENNReal.rpow_sub _ _ (ENNReal.coe_ne_zero.2 ht_pos.ne') ENNReal.coe_ne_top,
      ← ENNReal.rpow_sub _ _ (ENNReal.coe_ne_zero.2 hs.ne') ENNReal.coe_ne_top]
    rw [← ENNReal.inv_le_inv]
    have hsl : ((s : ℝ≥0∞) ^ (p - q))⁻¹ = (s : ℝ≥0∞) ^ (q - p) := by
      rw [← ENNReal.rpow_neg, neg_sub]
    have htl : ((t : ℝ≥0∞) ^ (p - q))⁻¹ = (t : ℝ≥0∞) ^ (q - p) := by
      rw [← ENNReal.rpow_neg, neg_sub]
    rw [hsl, htl]
    exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 hst) (sub_nonneg.2 hpq)
  · have hq_dec := (hasPhiDec_powerPhi Ω q).2 x hx hs hst
    rw [ENNReal.coe_one, one_mul, powerPhi_apply, powerPhi_apply] at hq_dec
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq_dec zero_le

/-- Barrier $\Phi$-function `juustiBarrierPhi x t = max 0 (t - 1)` separating
norm-modulus vanishing from modular-modulus vanishing. -/
def juustiBarrierPhi : α → ℝ≥0 → ℝ≥0∞ :=
  fun _ t ↦ if t ≤ 1 then 0 else (t : ℝ≥0∞) - 1

theorem juustiBarrierPhi_def :
    (juustiBarrierPhi : α → ℝ≥0 → ℝ≥0∞) =
      fun (_ : α) (t : ℝ≥0) ↦ if t ≤ 1 then 0 else (t : ℝ≥0∞) - 1 := by
  funext x t; unfold juustiBarrierPhi; rfl

@[simp, grind =] theorem juustiBarrierPhi_apply (x : α) (t : ℝ≥0) :
    juustiBarrierPhi x t = if t ≤ 1 then 0 else (t : ℝ≥0∞) - 1 := by
  unfold juustiBarrierPhi; rfl

/-- `juustiBarrierPhi` is a convex left-continuous $\Phi$-function (`Φ_c`). -/
theorem isConvexPhiFunction_juustiBarrierPhi [MeasurableSpace α] :
    IsConvexPhiFunction (α := α) juustiBarrierPhi := by
  have heq : ∀ x : α, ∀ t : ℝ≥0, juustiBarrierPhi x t = (t : ℝ≥0∞) - 1 := fun x t ↦ by
    dsimp only [juustiBarrierPhi]
    split_ifs with h
    · exact (tsub_eq_zero_of_le (ENNReal.coe_le_one_iff.2 h)).symm
    · rfl
  have heq_nn : ∀ x : α, juustiBarrierPhi x = fun t : ℝ≥0 ↦ ((t - 1 : ℝ≥0) : ℝ≥0∞) := fun x ↦ by
    funext t
    rw [heq x t, ENNReal.coe_sub, ENNReal.coe_one]
  refine isConvexPhiFunctionOn_of_convex ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro f hf
    simp_rw [heq]
    exact ((hf.comp measurable_subtype_coe).coe_nnreal_ennreal.sub measurable_const)
  · intro x _ a b hab
    simp_rw [heq]; exact tsub_le_tsub_right (ENNReal.coe_le_coe.2 hab) 1
  · intro x _; simp [juustiBarrierPhi]
  · intro x _
    have hmem : Iic (1 : ℝ≥0) ∈ 𝓝 (0 : ℝ≥0) := Iic_mem_nhds zero_lt_one
    exact tendsto_const_nhds.congr'
      (Eventually.mono (nhdsWithin_le_nhds hmem) fun t (ht : t ≤ 1) ↦ by
        simp [juustiBarrierPhi, ht])
  · intro x _
    rw [show juustiBarrierPhi x = fun t : ℝ≥0 ↦ (t : ℝ≥0∞) - 1 from funext (heq x)]
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    refine (eventually_ge_atTop (M + 2)).mono fun t ht ↦ ?_
    rw [lt_tsub_iff_right, ← ENNReal.coe_one, ← ENNReal.coe_add, ENNReal.coe_lt_coe]
    have hle : M + 1 + 1 ≤ t := by simpa [add_assoc, one_add_one_eq_two] using ht
    exact (lt_add_one (M + 1)).trans_le hle
  · intro x _ a b t₁ t₂ ht
    simp_rw [heq]
    refine tsub_le_iff_right.2 ?_
    have hmul : ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞) =
        (t₁ : ℝ≥0∞) * a + (t₂ : ℝ≥0∞) * b := by push_cast; rfl
    have h1 : (1 : ℝ≥0∞) = (t₁ : ℝ≥0∞) * 1 + (t₂ : ℝ≥0∞) * 1 := by
      rw [← add_mul, ← ENNReal.coe_add, ht, ENNReal.coe_one, one_mul]
    rw [hmul]
    calc (t₁ : ℝ≥0∞) * a + (t₂ : ℝ≥0∞) * b
        ≤ (t₁ : ℝ≥0∞) * (((a : ℝ≥0∞) - 1) + 1) + (t₂ : ℝ≥0∞) * (((b : ℝ≥0∞) - 1) + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left le_tsub_add zero_le)
            (mul_le_mul_of_nonneg_left le_tsub_add zero_le)
      _ = ((t₁ : ℝ≥0∞) * ((a : ℝ≥0∞) - 1) + (t₂ : ℝ≥0∞) * ((b : ℝ≥0∞) - 1)) +
            ((t₁ : ℝ≥0∞) * 1 + (t₂ : ℝ≥0∞) * 1) := by ring
      _ = (t₁ : ℝ≥0∞) * ((a : ℝ≥0∞) - 1) + (t₂ : ℝ≥0∞) * ((b : ℝ≥0∞) - 1) + 1 := by rw [← h1]
  · intro x _ t
    rw [heq_nn x]
    exact (ENNReal.continuous_coe.comp (continuous_id.sub continuous_const)).continuousWithinAt

/-- `juustiBarrierPhi` satisfies `(A0)`. -/
theorem hasA0_juustiBarrierPhi [MeasurableSpace α] (μ : Measure α) (Ω : Set α) :
    HasA0 μ Ω juustiBarrierPhi :=
  ⟨1 / 2, by norm_num, by norm_num, Eventually.of_forall fun _ ↦
    ⟨by norm_num [juustiBarrierPhi], by
      have h2 : ¬ ((1 / 2 : ℝ≥0)⁻¹ ≤ 1) := by norm_num
      have hval : ((1 / 2 : ℝ≥0)⁻¹ : ℝ≥0) = 2 := by norm_num
      have h2_sub : ((2 : ℝ≥0) : ℝ≥0∞) - 1 = 1 := by
        rw [ENNReal.coe_ofNat, ← one_add_one_eq_two,
          ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
      rw [juustiBarrierPhi_apply, ite_eq_right_iff.2 (fun h ↦ (h2 h).elim), hval, h2_sub]⟩⟩

/-- `juustiBarrierPhi` fails `(aDec)` (`¬ HasADecSome`), witnessing that `(aDec)` is independent
of `IsConvexPhiFunction` and `(A0)`. -/
theorem not_hasADecSome_juustiBarrierPhi [Nonempty α] :
    ¬ HasADecSome (α := α) univ juustiBarrierPhi := by
  rintro ⟨q, hq1, L, hL1, hdec⟩
  obtain ⟨x⟩ := ‹Nonempty α›
  let n : ℕ := Nat.ceil ((L : ℝ) * (2 : ℝ) ^ q) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a : ℝ≥0 := 1 + ((n : ℝ≥0) + 1)⁻¹
  have ha1 : 1 < a := lt_add_of_pos_right 1 (inv_pos.2 (by positivity))
  have ha2 : a ≤ 2 := by
    have hinv : ((n : ℝ≥0) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 n)
    calc a = 1 + ((n : ℝ≥0) + 1)⁻¹ := rfl
      _ ≤ 1 + 1 := add_le_add le_rfl hinv
      _ = 2 := one_add_one_eq_two
  have hbound := hdec x trivial (zero_lt_one.trans ha1) ha2
  have hnot_a : ¬ a ≤ 1 := not_le_of_gt ha1
  have hnot_2 : ¬ (2 : ℝ≥0) ≤ 1 := by norm_num
  simp only [juustiBarrierPhi_apply, hnot_a, hnot_2, ↓reduceIte] at hbound
  have ha_sub : (a : ℝ≥0∞) - 1 = (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
    congr 1
    exact add_tsub_cancel_left 1 ((n : ℝ≥0) + 1)⁻¹
  have h2_sub : ((2 : ℝ≥0) : ℝ≥0∞) - 1 = 1 := by
    rw [ENNReal.coe_ofNat, ← one_add_one_eq_two, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  rw [h2_sub, ha_sub] at hbound
  have haq : (1 : ℝ≥0∞) ≤ (a : ℝ≥0∞) ^ q :=
    ENNReal.one_le_rpow (ENNReal.coe_le_coe.2 ha1.le) (zero_lt_one.trans hq1)
  have h1 : (((2⁻¹ : ℝ≥0) ^ q : ℝ≥0) : ℝ≥0∞) ≤
      ((L * ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    have hdiv_le : (((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞)) / (a : ℝ≥0∞) ^ q ≤
        ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le haq)
    calc (((2⁻¹ : ℝ≥0) ^ q : ℝ≥0) : ℝ≥0∞)
        = (2⁻¹ : ℝ≥0∞) ^ q := by
            rw [ENNReal.coe_rpow_of_nonneg _ (zero_le_one.trans hq1.le),
              ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
      _ = 1 / (2 : ℝ≥0∞) ^ q := by rw [one_div, ENNReal.inv_rpow]
      _ ≤ (L : ℝ≥0∞) * ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) / (a : ℝ≥0∞) ^ q) := hbound
      _ ≤ (L : ℝ≥0∞) * (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) :=
          mul_le_mul_of_nonneg_left hdiv_le zero_le
      _ = ((L * ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_mul]
  have hL_lt : (L : ℝ) * (((n : ℝ) + 1)⁻¹) < (2 : ℝ)⁻¹ ^ q := by
    have hceil : (L : ℝ) * (2 : ℝ) ^ q < (n : ℝ) + 1 := by
      have hc : (L : ℝ) * (2 : ℝ) ^ q ≤ Nat.ceil ((L : ℝ) * (2 : ℝ) ^ q) := Nat.le_ceil _
      have hc1 : (Nat.ceil ((L : ℝ) * (2 : ℝ) ^ q) : ℝ) < (n : ℝ) + 1 := by
        dsimp [n]; push_cast; linarith
      exact hc.trans_lt hc1
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    calc (L : ℝ) * (((n : ℝ) + 1)⁻¹) = (L : ℝ) / ((n : ℝ) + 1) := by rw [div_eq_mul_inv]
      _ < ((2 : ℝ) ^ q)⁻¹ := by
          rw [inv_eq_one_div, div_lt_div_iff₀ hn_pos h2q_pos, one_mul]
          exact hceil
      _ = (2 : ℝ)⁻¹ ^ q := (Real.inv_rpow (by positivity) q).symm
  have hlt_nn : L * ((n : ℝ≥0) + 1)⁻¹ < (2⁻¹ : ℝ≥0) ^ q := by
    exact_mod_cast hL_lt
  exact (ENNReal.coe_lt_coe.2 hlt_nn).not_ge h1

/-- Singular weak $\Phi$-function on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`):
$\phi(x, t) = t$ if $x_0 = 0$, $0$ if $x_0 \ne 0$ and $t \le |x_0|^{-1}$, and $t$ if $x_0 \ne 0$
and $t > |x_0|^{-1}$. -/
def juustiSingularPhi (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) : ℝ≥0∞ :=
  if x 0 = 0 then (t : ℝ≥0∞) else if (t : ℝ) ≤ |x 0|⁻¹ then 0 else (t : ℝ≥0∞)

theorem juustiSingularPhi_def :
    juustiSingularPhi = fun (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) ↦
      if x 0 = 0 then (t : ℝ≥0∞) else if (t : ℝ) ≤ |x 0|⁻¹ then 0 else (t : ℝ≥0∞) := by
  funext x t; unfold juustiSingularPhi; rfl

@[simp, grind =] theorem juustiSingularPhi_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    juustiSingularPhi x t =
      if x 0 = 0 then (t : ℝ≥0∞) else if (t : ℝ) ≤ |x 0|⁻¹ then 0 else (t : ℝ≥0∞) := by
  unfold juustiSingularPhi; rfl

/-- `juustiSingularPhi` is a weak $\Phi$-function (`Φ_w(ℝ²)`) with constant `L = 1`. -/
theorem isWeakPhiFunctionWith_juustiSingularPhi :
    IsWeakPhiFunctionWith 1 juustiSingularPhi := by
  refine isWeakPhiFunctionOnWith_of_continuousWithinAt_Iic le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t
    have hx0_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
    have hx0_sub : Measurable (fun x : (univ : Set (EuclideanSpace ℝ (Fin 2))) ↦ x.1 0) :=
      hx0_meas.comp measurable_subtype_coe
    refine Measurable.ite (measurableSet_eq_fun hx0_sub measurable_const) measurable_const ?_
    refine Measurable.ite
      (measurableSet_le measurable_const ((continuous_abs.measurable.comp hx0_sub).inv))
      measurable_const measurable_const
  · intro x _ a b hab
    by_cases hx : x 0 = 0
    · simp [juustiSingularPhi, hx, ENNReal.coe_le_coe.2 hab]
    · simp only [juustiSingularPhi, hx, ↓reduceIte]
      split_ifs with ha hb hb
      · exact bot_le
      · exact bot_le
      · exact absurd (le_trans (NNReal.coe_le_coe.2 hab) hb) ha
      · exact ENNReal.coe_le_coe.2 hab
  · intro x _
    by_cases hx : x 0 = 0
    · simp [juustiSingularPhi, hx]
    · simp [juustiSingularPhi, hx, inv_nonneg.2 (abs_nonneg (x 0))]
  · intro x _
    by_cases hx : x 0 = 0
    · have hcoe : (fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) = juustiSingularPhi x := funext fun s ↦ by
        simp [juustiSingularPhi, hx]
      rw [← hcoe]
      exact ENNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have hpos : 0 < |x 0|⁻¹ := inv_pos.2 (abs_pos.2 hx)
      have hmem : Iic (⟨|x 0|⁻¹, hpos.le⟩ : ℝ≥0) ∈ 𝓝 (0 : ℝ≥0) := Iic_mem_nhds hpos
      exact tendsto_const_nhds.congr'
        (Eventually.mono (nhdsWithin_le_nhds hmem) fun t (ht : (t : ℝ) ≤ |x 0|⁻¹) ↦ by
          simp [juustiSingularPhi, hx, ht])
  · intro x _
    by_cases hx : x 0 = 0
    · have hcoe : (fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) = juustiSingularPhi x := funext fun s ↦ by
        simp [juustiSingularPhi, hx]
      rw [← hcoe]
      exact ENNReal.tendsto_coe_nhds_top.2 tendsto_id
    · have hev : ∀ᶠ t : ℝ≥0 in atTop, (t : ℝ≥0∞) = juustiSingularPhi x t := by
        obtain ⟨N, hN⟩ := exists_nat_gt |x 0|⁻¹
        refine (eventually_ge_atTop (N : ℝ≥0)).mono fun t ht ↦ ?_
        have hgt : |x 0|⁻¹ < (t : ℝ) := hN.trans_le (by exact_mod_cast ht)
        simp [juustiSingularPhi, hx, not_le.2 hgt]
      exact (ENNReal.tendsto_coe_nhds_top.2 tendsto_id).congr' hev
  · intro x _ t
    by_cases hx : x 0 = 0
    · have hcoe : (fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) = juustiSingularPhi x := funext fun s ↦ by
        simp [juustiSingularPhi, hx]
      rw [← hcoe]
      exact ENNReal.continuous_coe.continuousWithinAt
    · by_cases ht : (t : ℝ) ≤ |x 0|⁻¹
      · have hconst : ∀ s ∈ Iic t, juustiSingularPhi x s = 0 := fun s hs ↦ by
          simp [juustiSingularPhi, hx, (NNReal.coe_le_coe.2 hs).trans ht]
        exact continuousWithinAt_const.congr hconst (hconst t le_rfl)
      · have hopen : Ioi (⟨|x 0|⁻¹, inv_nonneg.2 (abs_nonneg (x 0))⟩ : ℝ≥0) ∈ 𝓝 t :=
          isOpen_Ioi.mem_nhds (not_le.1 ht)
        have hloc : (fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) =ᶠ[𝓝[≤] t] juustiSingularPhi x :=
          Eventually.mono (nhdsWithin_le_nhds hopen) fun s hs ↦ by
            simp [juustiSingularPhi, hx, not_le.2 (show |x 0|⁻¹ < (s : ℝ) from hs)]
        exact (ENNReal.continuous_coe.continuousWithinAt).congr_of_eventuallyEq hloc.symm
          (by simp [juustiSingularPhi, hx, ht])
  · intro x _ a b ha hab
    rw [ENNReal.coe_one, one_mul]
    have ha0' : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
    have hb0' : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (ha.trans_le hab).ne'
    by_cases hx : x 0 = 0
    · simp [juustiSingularPhi, hx, ENNReal.div_self ha0' ENNReal.coe_ne_top,
        ENNReal.div_self hb0' ENNReal.coe_ne_top]
    · simp only [juustiSingularPhi, hx, ↓reduceIte]
      split_ifs with ha' hb' hb'
      · simp
      · simp
      · exact absurd ((NNReal.coe_le_coe.2 hab).trans hb') ha'
      · rw [ENNReal.div_self ha0' ENNReal.coe_ne_top, ENNReal.div_self hb0' ENNReal.coe_ne_top]

/-- `juustiSingularPhi` fails the weak `(A0)` condition (`¬ HasWeakA0 volume univ`). -/
theorem not_hasWeakA0_juustiSingularPhi :
    ¬ HasWeakA0 volume univ juustiSingularPhi := by
  rintro ⟨β, hβ0, hβ⟩
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 < x 0 ∧ x 0 < (β : ℝ)⁻¹ ∧ 0 < x 1 ∧ x 1 < 1}
  have hS_eq : S = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Ioo 0 (β : ℝ)⁻¹ ∩
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Ioo 0 1 := by
    ext x; simp [S, and_assoc]
  have hS_open : IsOpen S := by
    rw [hS_eq]
    exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))
  let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![min ((β : ℝ)⁻¹ / 2) (1 / 2), 1 / 2]
  have hx₀ : x₀ ∈ S := by
    have hinv : 0 < (β : ℝ)⁻¹ := inv_pos.2 hβ0
    have hx₀0 : x₀ 0 = min ((β : ℝ)⁻¹ / 2) (1 / 2) := rfl
    have hx₀1 : x₀ 1 = 1 / 2 := rfl
    rw [mem_ofPred_eq, hx₀0, hx₀1]
    exact ⟨lt_min (half_pos hinv) (by norm_num), (min_le_left _ _).trans_lt (half_lt_self hinv),
      by norm_num, by norm_num⟩
  have hS_pos : volume S ≠ 0 := (hS_open.measure_pos volume ⟨x₀, hx₀⟩).ne'
  rw [Measure.restrict_univ] at hβ
  have hbad : ∀ x ∈ S, ¬ 1 ≤ juustiSingularPhi x β := by
    intro x hx
    have hx0 : x 0 ≠ 0 := hx.1.ne'
    have hlt : (β : ℝ) < |x 0|⁻¹ := by
      rw [abs_of_pos hx.1]
      exact (lt_inv_comm₀ hx.1 hβ0).1 hx.2.1
    simp [juustiSingularPhi, hx0, hlt.le]
  exact hS_pos (measure_mono_null (fun x hx ↦ hbad x hx) (ae_iff.1 hβ))

end Witnesses

end PaperLib.MeasureTheory.GeneralizedOrlicz
