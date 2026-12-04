/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SublinearExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sublinear Expectation Spaces, Bounded Lipschitz Independence, and Coordinate Filtrations

This module provides a self-contained textbook foundation for Peng's sublinear expectation spaces
`(Ω, ℋ, 𝔼̂)` with bounded-Lipschitz closure `C_{b,Lip}`, symmetric coordinatewise clamping on
`ℝ^n`, norm completeness and `L^r` extension to `C_{Lip}(ℝ^n)`, identical distribution and
sequential independence under `C_{b,Lip}` test functions, and the canonical Borel coordinate
filtration on `ℝ^n`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Probability.Martingale.IsLipschitzWith`,
  `PaperLib.Probability.Martingale.IsLipschitz`,
  `PaperLib.Probability.Martingale.IsBoundedLipschitz`,
  `PaperLib.Probability.Martingale.IsBoundedLipschitz.toBoundedContinuousFunction`: Lipschitz and
  bounded Lipschitz function predicates on pseudometric spaces and bundling into `X →ᵇ ℝ`.
* `PaperLib.Probability.Martingale.clampReal`, `PaperLib.Probability.Martingale.clampFin`:
  symmetric truncation onto `[-N, N]` and `[-N, N]^n`.
* `PaperLib.Probability.Martingale.SublinearExpectationSpace`,
  `PaperLib.Probability.Martingale.IsSublinearExpectationSpace`,
  `PaperLib.Probability.Martingale.IsSublinearExpectationSpace.unitRV`,
  `PaperLib.Probability.Martingale.IsComplete`: sublinear expectation spaces `(Ω, ℋ, 𝔼̂)` closed
  under `C_{b,Lip}(ℝ^n)` and norm/dominated completeness.
* `PaperLib.Probability.Martingale.IdenticallyDistributed`,
  `PaperLib.Probability.Martingale.IsIndependentOf`,
  `PaperLib.Probability.Martingale.IsSeqIndependent`: identical distribution and Peng sequential
  independence via `C_{b,Lip}` test functions.
* `PaperLib.Probability.Martingale.coordRV`, `PaperLib.Probability.Martingale.coordProj`,
  `PaperLib.Probability.Martingale.coordFiltration`: canonical coordinate random variables, prefix
  projections, and Borel coordinate filtration on `ℝ^n`.

## Main results

* `PaperLib.Probability.Martingale.isLipschitzWith_iff_lipschitzWith`,
  `PaperLib.Probability.Martingale.IsBoundedLipschitz.continuous`,
  `PaperLib.Probability.Martingale.IsBoundedLipschitz.measurable`,
  `PaperLib.Probability.Martingale.IsBoundedLipschitz.add`,
  `PaperLib.Probability.Martingale.IsBoundedLipschitz.mul`,
  `PaperLib.Probability.Martingale.IsBoundedLipschitz.max_const`,
  `PaperLib.Probability.Martingale.IsBoundedLipschitz.min_const`,
  `PaperLib.Probability.Martingale.IsBoundedLipschitz.slice_right`,
  `PaperLib.Probability.Martingale.IsBoundedLipschitz.slice_left`: bridge to `LipschitzWith`,
  regularity, and algebraic/lattice/slicing stability of `C_{Lip}` and `C_{b,Lip}`.
* `PaperLib.Probability.Martingale.abs_clampReal_sub_clampReal_le`,
  `PaperLib.Probability.Martingale.abs_clampReal_sub_self_le_rpow_div`,
  `PaperLib.Probability.Martingale.dist_clampFin_le`,
  `PaperLib.Probability.Martingale.dist_clampFin_self_le_sum_rpow_div`,
  `PaperLib.Probability.Martingale.isBoundedLipschitz_comp_clampFin`: `1`-Lipschitz stability,
  `L^r` (`r > 1`) truncation error bounds, and bounded-Lipschitz clamping of `C_{Lip}(ℝ^n)`.
* `PaperLib.Probability.Martingale.IsSublinearExpectationSpace.isSublinearExpectation`,
  `PaperLib.Probability.Martingale.IsSublinearExpectationSpace.abs_expect_sub_le`,
  `PaperLib.Probability.Martingale.IsSublinearExpectationSpace.isBoundedLipschitz_iteratedSlice`,
  `PaperLib.Probability.Martingale.IsComplete.comp_lipschitz_mem`,
  `PaperLib.Probability.Martingale.IsComplete.comp_lipschitz_one_mem`: bridge to axiomatic
  sublinear expectations, iterated slice stability, and `L^r`-dominated extension to `C_{Lip}`.
* `PaperLib.Probability.Martingale.isIndependentOf_zero`,
  `PaperLib.Probability.Martingale.isIndependentOf_const_right`,
  `PaperLib.Probability.Martingale.IsSeqIndependent.isIndependentOf`: empty-prefix, constant, and
  index-`0` sequential independence properties.
* `PaperLib.Probability.Martingale.coordFiltration_zero_eq_bot`,
  `PaperLib.Probability.Martingale.coordFiltration_eq_iSup`,
  `PaperLib.Probability.Martingale.measurableSet_coordFiltration_iff`: characterization of the
  canonical Borel coordinate filtration on `ℝ^n`.

## References

* S. Peng, *Nonlinear Expectations and Stochastic Calculus under Uncertainty* (2019), Probability
  Theory and Stochastic Modelling 95, Chapter 1, doi:10.1007/978-3-662-59903-7, ISBN
  978-3-662-59901-3.
* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, Chapters 3 and 9, doi:10.1007/978-3-030-61871-1, ISBN
  978-3-030-61871-1.

## Tags

sublinear expectation, bounded Lipschitz, clamping, sequential independence, coordinate filtration
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.Probability.Martingale

/-! ### 1. Lipschitz and bounded Lipschitz functions on pseudometric spaces -/

section LipschitzSpaces

/-- `φ : X → ℝ` is `L`-Lipschitz with nonnegative constant `L : ℝ`. -/
def IsLipschitzWith {X : Type*} [PseudoMetricSpace X] (L : ℝ) (φ : X → ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y : X, |φ x - φ y| ≤ L * dist x y

/-- Definitional unfolding of `IsLipschitzWith`. -/
theorem isLipschitzWith_def {X : Type*} [PseudoMetricSpace X] (L : ℝ) (φ : X → ℝ) :
    IsLipschitzWith L φ = (0 ≤ L ∧ ∀ x y : X, |φ x - φ y| ≤ L * dist x y) := by rfl

/-- Characterization of `IsLipschitzWith`. -/
theorem isLipschitzWith_iff {X : Type*} [PseudoMetricSpace X] {L : ℝ} {φ : X → ℝ} :
    IsLipschitzWith L φ ↔ 0 ≤ L ∧ ∀ x y : X, |φ x - φ y| ≤ L * dist x y := by rfl

/-- Equivalence between `IsLipschitzWith L φ` and Mathlib's `0 ≤ L ∧ LipschitzWith L.toNNReal φ`. -/
theorem isLipschitzWith_iff_lipschitzWith {X : Type*} [PseudoMetricSpace X] {L : ℝ}
    {φ : X → ℝ} :
    IsLipschitzWith L φ ↔ 0 ≤ L ∧ LipschitzWith L.toNNReal φ := by
  constructor
  · rintro ⟨hL, hlip⟩
    refine ⟨hL, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    simpa only [Real.dist_eq, Real.coe_toNNReal L hL] using hlip x y
  · rintro ⟨hL, hlip⟩
    refine ⟨hL, fun x y ↦ ?_⟩
    simpa only [Real.dist_eq, Real.coe_toNNReal L hL] using hlip.dist_le_mul x y

/-- Convert `IsLipschitzWith L φ` to Mathlib's `LipschitzWith L.toNNReal φ`. -/
theorem IsLipschitzWith.lipschitzWith {X : Type*} [PseudoMetricSpace X] {L : ℝ} {φ : X → ℝ}
    (hφ : IsLipschitzWith L φ) : LipschitzWith L.toNNReal φ :=
  (isLipschitzWith_iff_lipschitzWith.mp hφ).2

/-- Every Mathlib `LipschitzWith K φ` map satisfies `IsLipschitzWith (K : ℝ) φ`. -/
theorem lipschitzWith_isLipschitzWith {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} {φ : X → ℝ}
    (hφ : LipschitzWith K φ) : IsLipschitzWith (K : ℝ) φ :=
  ⟨K.coe_nonneg, fun x y ↦ by simpa only [Real.dist_eq] using hφ.dist_le_mul x y⟩

/-- `φ : X → ℝ` is globally Lipschitz (`φ ∈ C_{Lip}(X)`). -/
def IsLipschitz {X : Type*} [PseudoMetricSpace X] (φ : X → ℝ) : Prop :=
  ∃ L : ℝ, IsLipschitzWith L φ

/-- Definitional unfolding of `IsLipschitz`. -/
theorem isLipschitz_def {X : Type*} [PseudoMetricSpace X] (φ : X → ℝ) :
    IsLipschitz φ = (∃ L : ℝ, IsLipschitzWith L φ) := by rfl

/-- Characterization of `IsLipschitz`. -/
theorem isLipschitz_iff {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ} :
    IsLipschitz φ ↔ ∃ L : ℝ, IsLipschitzWith L φ := by rfl

/-- Characterization of `IsLipschitz` via Mathlib's `LipschitzWith`. -/
theorem isLipschitz_iff_exists_lipschitzWith {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ} :
    IsLipschitz φ ↔ ∃ K : ℝ≥0, LipschitzWith K φ :=
  ⟨fun ⟨_, hL⟩ ↦ ⟨_, hL.lipschitzWith⟩, fun ⟨K, hK⟩ ↦ ⟨K, lipschitzWith_isLipschitzWith hK⟩⟩

/-- `φ : X → ℝ` is uniformly bounded and globally Lipschitz (`φ ∈ C_{b,Lip}(X)`). -/
def IsBoundedLipschitz {X : Type*} [PseudoMetricSpace X] (φ : X → ℝ) : Prop :=
  (∃ B : ℝ, ∀ x : X, |φ x| ≤ B) ∧ IsLipschitz φ

/-- Definitional unfolding of `IsBoundedLipschitz`. -/
theorem isBoundedLipschitz_def {X : Type*} [PseudoMetricSpace X] (φ : X → ℝ) :
    IsBoundedLipschitz φ = ((∃ B : ℝ, ∀ x : X, |φ x| ≤ B) ∧ IsLipschitz φ) := by rfl

/-- Characterization of `IsBoundedLipschitz`. -/
theorem isBoundedLipschitz_iff {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ} :
    IsBoundedLipschitz φ ↔ (∃ B : ℝ, ∀ x : X, |φ x| ≤ B) ∧ IsLipschitz φ := by rfl

/-- Every bounded Lipschitz function is Lipschitz. -/
theorem IsBoundedLipschitz.isLipschitz {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) : IsLipschitz φ := hφ.2

/-- Every `L`-Lipschitz function is continuous. -/
@[fun_prop]
theorem IsLipschitzWith.continuous {X : Type*} [PseudoMetricSpace X] {L : ℝ} {φ : X → ℝ}
    (hφ : IsLipschitzWith L φ) : Continuous φ :=
  hφ.lipschitzWith.continuous

/-- Every Lipschitz function is continuous. -/
@[fun_prop]
theorem IsLipschitz.continuous {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsLipschitz φ) : Continuous φ :=
  let ⟨_, hL⟩ := hφ; hL.continuous

/-- Every bounded Lipschitz function is continuous. -/
@[fun_prop]
theorem IsBoundedLipschitz.continuous {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) : Continuous φ :=
  hφ.isLipschitz.continuous

/-- Every `L`-Lipschitz function is measurable for any `OpensMeasurableSpace`. -/
@[fun_prop]
theorem IsLipschitzWith.measurable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {L : ℝ} {φ : X → ℝ} (hφ : IsLipschitzWith L φ) : Measurable φ :=
  hφ.continuous.measurable

/-- Every Lipschitz function is measurable for any `OpensMeasurableSpace`. -/
@[fun_prop]
theorem IsLipschitz.measurable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {φ : X → ℝ} (hφ : IsLipschitz φ) : Measurable φ :=
  hφ.continuous.measurable

/-- Every bounded Lipschitz function is measurable for any `OpensMeasurableSpace`. -/
@[fun_prop]
theorem IsBoundedLipschitz.measurable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {φ : X → ℝ} (hφ : IsBoundedLipschitz φ) : Measurable φ :=
  hφ.continuous.measurable

/-- Bundle a bounded Lipschitz function as a `BoundedContinuousFunction`. -/
def IsBoundedLipschitz.toBoundedContinuousFunction {X : Type*} [PseudoMetricSpace X]
    {φ : X → ℝ} (hφ : IsBoundedLipschitz φ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.continuous (max hφ.1.choose 0)
    fun x ↦ (Real.norm_eq_abs (φ x)).trans_le ((hφ.1.choose_spec x).trans (le_max_left _ _))

/-- Definitional unfolding of `IsBoundedLipschitz.toBoundedContinuousFunction`. -/
theorem IsBoundedLipschitz.toBoundedContinuousFunction_def {X : Type*} [PseudoMetricSpace X]
    {φ : X → ℝ} (hφ : IsBoundedLipschitz φ) :
    (hφ.toBoundedContinuousFunction : X → ℝ) = φ := by rfl

/-- Pointwise evaluation of `IsBoundedLipschitz.toBoundedContinuousFunction`. -/
@[simp]
theorem IsBoundedLipschitz.toBoundedContinuousFunction_apply
    {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ} (hφ : IsBoundedLipschitz φ) (x : X) :
    hφ.toBoundedContinuousFunction x = φ x := by rfl

/-- Constant functions are bounded Lipschitz. -/
theorem isBoundedLipschitz_const {X : Type*} [PseudoMetricSpace X] (c : ℝ) :
    IsBoundedLipschitz (fun _ : X ↦ c) :=
  ⟨⟨|c|, fun _ ↦ le_rfl⟩, ⟨0, le_rfl, fun _ _ ↦ by simp⟩⟩

/-- Constant functions are Lipschitz. -/
theorem isLipschitz_const {X : Type*} [PseudoMetricSpace X] (c : ℝ) :
    IsLipschitz (fun _ : X ↦ c) :=
  (isBoundedLipschitz_const c).isLipschitz

/-- Scalar multiples of Lipschitz functions are Lipschitz. -/
theorem IsLipschitz.const_mul {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsLipschitz φ) (c : ℝ) : IsLipschitz (fun x ↦ c * φ x) := by
  obtain ⟨L, hL0, hL⟩ := hφ
  refine ⟨|c| * L, by positivity, fun x y ↦ ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL x y) (abs_nonneg c)

/-- Scalar multiples of bounded Lipschitz functions are bounded Lipschitz. -/
theorem IsBoundedLipschitz.const_mul {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (c : ℝ) : IsBoundedLipschitz (fun x ↦ c * φ x) := by
  obtain ⟨⟨B, hB⟩, hL⟩ := hφ
  refine ⟨⟨|c| * B, fun x ↦ ?_⟩, hL.const_mul c⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg c)

/-- Negations of Lipschitz functions are Lipschitz. -/
theorem IsLipschitz.neg {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsLipschitz φ) : IsLipschitz (fun x ↦ -φ x) := by
  simpa only [neg_one_mul] using hφ.const_mul (-1)

/-- Sums of Lipschitz functions are Lipschitz. -/
theorem IsLipschitz.add {X : Type*} [PseudoMetricSpace X] {φ ψ : X → ℝ}
    (hφ : IsLipschitz φ) (hψ : IsLipschitz ψ) : IsLipschitz (fun x ↦ φ x + ψ x) := by
  obtain ⟨L₁, hL₁0, hL₁⟩ := hφ
  obtain ⟨L₂, hL₂0, hL₂⟩ := hψ
  refine ⟨L₁ + L₂, by positivity, fun x y ↦ ?_⟩
  rw [show φ x + ψ x - (φ y + ψ y) = (φ x - φ y) + (ψ x - ψ y) by ring]
  calc |(φ x - φ y) + (ψ x - ψ y)| ≤ |φ x - φ y| + |ψ x - ψ y| := abs_add_le _ _
    _ ≤ L₁ * dist x y + L₂ * dist x y := add_le_add (hL₁ x y) (hL₂ x y)
    _ = (L₁ + L₂) * dist x y := by ring

/-- Differences of Lipschitz functions are Lipschitz. -/
theorem IsLipschitz.sub {X : Type*} [PseudoMetricSpace X] {φ ψ : X → ℝ}
    (hφ : IsLipschitz φ) (hψ : IsLipschitz ψ) : IsLipschitz (fun x ↦ φ x - ψ x) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Absolute values of Lipschitz functions are Lipschitz. -/
theorem IsLipschitz.abs {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsLipschitz φ) : IsLipschitz (fun x ↦ |φ x|) :=
  let ⟨L, hL0, hL⟩ := hφ
  ⟨L, hL0, fun x y ↦ (abs_abs_sub_abs_le_abs_sub (φ x) (φ y)).trans (hL x y)⟩

/-- Sums of bounded Lipschitz functions are bounded Lipschitz. -/
theorem IsBoundedLipschitz.add {X : Type*} [PseudoMetricSpace X] {φ ψ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (hψ : IsBoundedLipschitz ψ) :
    IsBoundedLipschitz (fun x ↦ φ x + ψ x) := by
  obtain ⟨⟨B₁, hB₁⟩, hL₁⟩ := hφ
  obtain ⟨⟨B₂, hB₂⟩, hL₂⟩ := hψ
  exact ⟨⟨B₁ + B₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (hB₁ x) (hB₂ x))⟩, hL₁.add hL₂⟩

/-- Negations of bounded Lipschitz functions are bounded Lipschitz. -/
theorem IsBoundedLipschitz.neg {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) : IsBoundedLipschitz (fun x ↦ -φ x) := by
  simpa only [neg_one_mul] using hφ.const_mul (-1)

/-- Differences of bounded Lipschitz functions are bounded Lipschitz. -/
theorem IsBoundedLipschitz.sub {X : Type*} [PseudoMetricSpace X] {φ ψ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (hψ : IsBoundedLipschitz ψ) :
    IsBoundedLipschitz (fun x ↦ φ x - ψ x) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Absolute values of bounded Lipschitz functions are bounded Lipschitz. -/
theorem IsBoundedLipschitz.abs {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) : IsBoundedLipschitz (fun x ↦ |φ x|) :=
  ⟨⟨hφ.1.choose, fun x ↦ by simpa only [abs_abs] using hφ.1.choose_spec x⟩, hφ.2.abs⟩

/-- Products of bounded Lipschitz functions are bounded Lipschitz. -/
theorem IsBoundedLipschitz.mul {X : Type*} [PseudoMetricSpace X] {φ ψ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (hψ : IsBoundedLipschitz ψ) :
    IsBoundedLipschitz (fun x ↦ φ x * ψ x) := by
  obtain ⟨⟨B₁, hB₁⟩, ⟨L₁, hL₁0, hL₁⟩⟩ := hφ
  obtain ⟨⟨B₂, hB₂⟩, ⟨L₂, hL₂0, hL₂⟩⟩ := hψ
  let M₁ : ℝ := max B₁ 0
  let M₂ : ℝ := max B₂ 0
  have hM₁0 : 0 ≤ M₁ := le_max_right _ _
  have hM₂0 : 0 ≤ M₂ := le_max_right _ _
  refine ⟨⟨M₁ * M₂, fun x ↦ ?_⟩, ⟨M₂ * L₁ + M₁ * L₂, by positivity, fun x y ↦ ?_⟩⟩
  · rw [abs_mul]
    exact mul_le_mul ((hB₁ x).trans (le_max_left _ _)) ((hB₂ x).trans (le_max_left _ _))
      (abs_nonneg _) hM₁0
  · rw [show φ x * ψ x - φ y * ψ y = (φ x - φ y) * ψ x + φ y * (ψ x - ψ y) by ring]
    calc |(φ x - φ y) * ψ x + φ y * (ψ x - ψ y)|
        ≤ |(φ x - φ y) * ψ x| + |φ y * (ψ x - ψ y)| := abs_add_le _ _
      _ = |φ x - φ y| * |ψ x| + |φ y| * |ψ x - ψ y| := by rw [abs_mul, abs_mul]
      _ ≤ (L₁ * dist x y) * M₂ + M₁ * (L₂ * dist x y) :=
          add_le_add
            (mul_le_mul (hL₁ x y) ((hB₂ x).trans (le_max_left _ _)) (abs_nonneg _) (by positivity))
            (mul_le_mul ((hB₁ y).trans (le_max_left _ _)) (hL₂ x y) (abs_nonneg _) hM₁0)
      _ = (M₂ * L₁ + M₁ * L₂) * dist x y := by ring

/-- Pointwise `max` with a constant preserves bounded Lipschitz functions. -/
theorem IsBoundedLipschitz.max_const {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (c : ℝ) : IsBoundedLipschitz (fun x ↦ max (φ x) c) := by
  obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
  refine ⟨⟨max B |c|, fun x ↦ ?_⟩, ⟨L, hL0, fun x y ↦ ?_⟩⟩
  · rcases le_total (φ x) c with h | h
    · simp only [max_eq_right h, le_max_right]
    · simp only [max_eq_left h]; exact (hB x).trans (le_max_left _ _)
  · exact (abs_max_sub_max_le_abs (φ x) (φ y) c).trans (hL x y)

/-- Pointwise `min` with a constant preserves bounded Lipschitz functions. -/
theorem IsBoundedLipschitz.min_const {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (c : ℝ) : IsBoundedLipschitz (fun x ↦ min (φ x) c) := by
  obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
  refine ⟨⟨max B |c|, fun x ↦ ?_⟩, ⟨L, hL0, fun x y ↦ ?_⟩⟩
  · rcases le_total (φ x) c with h | h
    · simp only [min_eq_left h]; exact (hB x).trans (le_max_left _ _)
    · simp only [min_eq_right h, le_max_right]
  · have hmin : |min (φ x) c - min (φ y) c| ≤ |φ x - φ y| := by
      simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (φ x - φ y))] using
        abs_min_sub_min_le_max (φ x) c (φ y) c
    exact hmin.trans (hL x y)

/-- Slicing `φ : X × Y → ℝ` along the second coordinate preserves `IsBoundedLipschitz`. -/
theorem IsBoundedLipschitz.slice_right {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {φ : X × Y → ℝ} (hφ : IsBoundedLipschitz φ) (x : X) :
    IsBoundedLipschitz (fun y : Y ↦ φ (x, y)) := by
  obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
  refine ⟨⟨B, fun y ↦ hB (x, y)⟩, ⟨L, hL0, fun y₁ y₂ ↦ ?_⟩⟩
  calc |φ (x, y₁) - φ (x, y₂)| ≤ L * dist (x, y₁) (x, y₂) := hL (x, y₁) (x, y₂)
    _ = L * dist y₁ y₂ := by simp

/-- Slicing `φ : X × Y → ℝ` along the first coordinate preserves `IsBoundedLipschitz`. -/
theorem IsBoundedLipschitz.slice_left {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {φ : X × Y → ℝ} (hφ : IsBoundedLipschitz φ) (y : Y) :
    IsBoundedLipschitz (fun x : X ↦ φ (x, y)) := by
  obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
  refine ⟨⟨B, fun x ↦ hB (x, y)⟩, ⟨L, hL0, fun x₁ x₂ ↦ ?_⟩⟩
  calc |φ (x₁, y) - φ (x₂, y)| ≤ L * dist (x₁, y) (x₂, y) := hL (x₁, y) (x₂, y)
    _ = L * dist x₁ x₂ := by simp

/-- Precomposing an `L`-Lipschitz function on `ℝ` with the `i`-th coordinate projection on `ℝ^n`
preserves `IsLipschitzWith L`. -/
theorem IsLipschitzWith.comp_eval {n : ℕ} (i : Fin n) {L : ℝ} {φ : ℝ → ℝ}
    (hφ : IsLipschitzWith L φ) : IsLipschitzWith L (fun v : Fin n → ℝ ↦ φ (v i)) :=
  ⟨hφ.1, fun u v ↦ (hφ.2 (u i) (v i)).trans (mul_le_mul_of_nonneg_left
    (by simpa only [Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (u - v) i)
    hφ.1)⟩

/-- Precomposing a Lipschitz function on `ℝ` with the `i`-th coordinate projection on `ℝ^n`
preserves `IsLipschitz`. -/
theorem IsLipschitz.comp_eval {n : ℕ} (i : Fin n) {φ : ℝ → ℝ} (hφ : IsLipschitz φ) :
    IsLipschitz (fun v : Fin n → ℝ ↦ φ (v i)) :=
  let ⟨L, hL⟩ := hφ; ⟨L, hL.comp_eval i⟩

/-- Precomposing a bounded Lipschitz function on `ℝ` with the `i`-th coordinate projection on `ℝ^n`
preserves `IsBoundedLipschitz`. -/
theorem IsBoundedLipschitz.comp_eval {n : ℕ} (i : Fin n) {φ : ℝ → ℝ}
    (hφ : IsBoundedLipschitz φ) : IsBoundedLipschitz (fun v : Fin n → ℝ ↦ φ (v i)) :=
  ⟨⟨hφ.1.choose, fun v ↦ hφ.1.choose_spec (v i)⟩, hφ.2.comp_eval i⟩

end LipschitzSpaces

/-! ### 2. Symmetric real and coordinatewise vector clamping onto `[-N, N]^n` -/

section Clamping

/-- Symmetric real clamping `clampReal N x = max (-N) (min N x)` onto `[-N, N]`. -/
def clampReal (N x : ℝ) : ℝ := max (-N) (min N x)

/-- Definitional unfolding of `clampReal`. -/
theorem clampReal_def (N x : ℝ) : clampReal N x = max (-N) (min N x) := by rfl

/-- Pointwise evaluation of `clampReal`. -/
theorem clampReal_apply (N x : ℝ) : clampReal N x = max (-N) (min N x) := by rfl

/-- On `|x| ≤ N`, `clampReal N x = x`. -/
theorem clampReal_eq_self {N x : ℝ} (hx : |x| ≤ N) : clampReal N x = x := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  rw [clampReal_apply, min_eq_right hhi, max_eq_right hlo]

/-- For `0 ≤ N`, `|clampReal N x| ≤ N`. -/
theorem abs_clampReal_le {N : ℝ} (hN : 0 ≤ N) (x : ℝ) : |clampReal N x| ≤ N := by
  rw [clampReal_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- `clampReal N` is `1`-Lipschitz on `ℝ`. -/
theorem abs_clampReal_sub_clampReal_le (N x y : ℝ) :
    |clampReal N x - clampReal N y| ≤ |x - y| := by
  rw [clampReal_apply, clampReal_apply]
  have h1 : |max (-N) (min N x) - max (-N) (min N y)| ≤ |min N x - min N y| := by
    simpa only [max_comm (-N)] using abs_max_sub_max_le_abs (min N x) (min N y) (-N)
  have h2 : |min N x - min N y| ≤ |x - y| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] using
      abs_min_sub_min_le_max N x N y
  exact h1.trans h2

/-- For `0 ≤ N`, `|clampReal N x - x| ≤ |x|`. -/
theorem abs_clampReal_sub_self_le {N : ℝ} (hN : 0 ≤ N) (x : ℝ) : |clampReal N x - x| ≤ |x| := by
  rcases le_or_gt |x| N with hx | hx
  · rw [clampReal_eq_self hx, sub_self, abs_zero]
    exact abs_nonneg x
  · rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx ⊢
      rw [clampReal_apply, min_eq_left hx.le, max_eq_right (by linarith),
        abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_nonpos hx0] at hx ⊢
      rw [clampReal_apply, min_eq_right (by linarith), max_eq_left (by linarith),
        abs_of_nonneg (by linarith)]
      linarith

/-- Power truncation bound: for `0 < N` and `1 < r`,
`|clampReal N x - x| ≤ |x| ^ r / N ^ (r - 1)`. -/
theorem abs_clampReal_sub_self_le_rpow_div {N r : ℝ} (hN : 0 < N) (hr : 1 < r) (x : ℝ) :
    |clampReal N x - x| ≤ |x| ^ r / N ^ (r - 1) := by
  rcases le_or_gt |x| N with hx | hx
  · rw [clampReal_eq_self hx, sub_self, abs_zero]
    positivity
  · have hx_pos : 0 < |x| := hN.trans hx
    have h1 : (1 : ℝ) ≤ (|x| / N) ^ (r - 1) :=
      Real.one_le_rpow ((one_le_div hN).mpr hx.le) (by linarith)
    calc |clampReal N x - x| ≤ |x| := abs_clampReal_sub_self_le hN.le x
      _ = |x| * 1 := (mul_one _).symm
      _ ≤ |x| * (|x| / N) ^ (r - 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
      _ = |x| * (|x| ^ (r - 1) / N ^ (r - 1)) := by
          rw [Real.div_rpow (abs_nonneg x) hN.le]
      _ = (|x| ^ (1 : ℝ) * |x| ^ (r - 1)) / N ^ (r - 1) := by
          rw [Real.rpow_one]; ring
      _ = |x| ^ r / N ^ (r - 1) := by
          rw [← Real.rpow_add hx_pos, show (1 : ℝ) + (r - 1) = r by ring]

/-- Coordinatewise clamping `clampFin N x` on `Fin n → ℝ`. -/
def clampFin {n : ℕ} (N : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ clampReal N (x i)

/-- Definitional unfolding of `clampFin`. -/
theorem clampFin_def {n : ℕ} (N : ℝ) (x : Fin n → ℝ) :
    clampFin N x = fun i ↦ clampReal N (x i) := by rfl

/-- Pointwise evaluation of `clampFin`. -/
@[simp]
theorem clampFin_apply {n : ℕ} (N : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    clampFin N x i = clampReal N (x i) := by rfl

/-- `clampFin N` is `1`-Lipschitz on `Fin n → ℝ`. -/
theorem dist_clampFin_le {n : ℕ} (N : ℝ) (x y : Fin n → ℝ) :
    dist (clampFin N x) (clampFin N y) ≤ dist x y := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg dist_nonneg]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, clampFin_apply, clampFin_apply]
  exact (abs_clampReal_sub_clampReal_le N (x i) (y i)).trans
    (by simpa only [Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (x - y) i)

/-- Truncation distance `dist (clampFin N x) x` bounded by the `L^r` coordinate sum. -/
theorem dist_clampFin_self_le_sum_rpow_div {n : ℕ} {N r : ℝ} (hN : 0 < N) (hr : 1 < r)
    (x : Fin n → ℝ) :
    dist (clampFin N x) x ≤ (∑ i : Fin n, |x i| ^ r) / N ^ (r - 1) := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, clampFin_apply]
  exact (abs_clampReal_sub_self_le_rpow_div hN hr (x i)).trans
    (div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) r) (Finset.mem_univ i))
      (by positivity))

/-- Postcomposing any `L`-Lipschitz function on `Fin n → ℝ` with `clampFin N` (`0 ≤ N`) produces a
bounded Lipschitz function. -/
theorem isBoundedLipschitz_comp_clampFin {n : ℕ} {L N : ℝ} (hN : 0 ≤ N)
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsLipschitzWith L φ) :
    IsBoundedLipschitz (fun x : Fin n → ℝ ↦ φ (clampFin N x)) := by
  refine ⟨⟨|φ 0| + L * N, fun x ↦ ?_⟩, ⟨L, hφ.1, fun x y ↦ ?_⟩⟩
  · have hdist : dist (clampFin N x) 0 ≤ N := by
      rw [dist_eq_norm, sub_zero, pi_norm_le_iff_of_nonneg hN]
      intro i
      rw [Real.norm_eq_abs, clampFin_apply]
      exact abs_clampReal_le hN (x i)
    calc |φ (clampFin N x)|
        = |(φ (clampFin N x) - φ 0) + φ 0| := by ring_nf
      _ ≤ |φ (clampFin N x) - φ 0| + |φ 0| := abs_add_le _ _
      _ ≤ L * dist (clampFin N x) 0 + |φ 0| := add_le_add (hφ.2 _ _) le_rfl
      _ ≤ L * N + |φ 0| := add_le_add (mul_le_mul_of_nonneg_left hdist hφ.1) le_rfl
      _ = |φ 0| + L * N := add_comm _ _
  · exact (hφ.2 (clampFin N x) (clampFin N y)).trans
      (mul_le_mul_of_nonneg_left (dist_clampFin_le N x y) hφ.1)

end Clamping

/-! ### 3. Sublinear expectation spaces and norm completeness -/

section SublinearExpectationSpaces

/-- Carrier and expectation functional of a sublinear expectation space `(Ω, ℋ, 𝔼̂)`. -/
@[ext]
structure SublinearExpectationSpace (Ω : Type*) where
  /-- Linear space `ℋ` of random variables on `Ω`. -/
  carrier : Submodule ℝ (Ω → ℝ)
  /-- Sublinear expectation functional `𝔼̂ : ℋ → ℝ`. -/
  expect : carrier → ℝ

/-- Inhabited instance on `SublinearExpectationSpace Ω` via the zero functional on `⊥`. -/
instance instInhabitedSublinearExpectationSpace {Ω : Type*} :
    Inhabited (SublinearExpectationSpace Ω) :=
  ⟨⟨⊥, 0⟩⟩

/-- Axioms for a sublinear expectation space `(Ω, ℋ, 𝔼̂)` closed under `C_{b,Lip}(ℝ^n)`. -/
def IsSublinearExpectationSpace {Ω : Type*} (S : SublinearExpectationSpace Ω) : Prop :=
  (∀ c : ℝ, (fun _ : Ω ↦ c) ∈ S.carrier) ∧
  (∀ {X : Ω → ℝ}, X ∈ S.carrier → (fun ω ↦ |X ω|) ∈ S.carrier) ∧
  (∀ {n : ℕ} {φ : (Fin n → ℝ) → ℝ}, IsBoundedLipschitz φ →
    ∀ {X : Fin n → Ω → ℝ}, (∀ i, X i ∈ S.carrier) →
      (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier) ∧
  (∀ {X Y : S.carrier}, (∀ ω, X.1 ω ≤ Y.1 ω) → S.expect X ≤ S.expect Y) ∧
  (∀ (c : ℝ) (hc : (fun _ : Ω ↦ c) ∈ S.carrier), S.expect ⟨fun _ ↦ c, hc⟩ = c) ∧
  (∀ X Y : S.carrier, S.expect (X + Y) ≤ S.expect X + S.expect Y) ∧
  (∀ {c : ℝ}, 0 ≤ c → ∀ X : S.carrier, S.expect (c • X) = c * S.expect X)

/-- Definitional unfolding of `IsSublinearExpectationSpace`. -/
theorem isSublinearExpectationSpace_def {Ω : Type*} (S : SublinearExpectationSpace Ω) :
    IsSublinearExpectationSpace S =
      ((∀ c : ℝ, (fun _ : Ω ↦ c) ∈ S.carrier) ∧
      (∀ {X : Ω → ℝ}, X ∈ S.carrier → (fun ω ↦ |X ω|) ∈ S.carrier) ∧
      (∀ {n : ℕ} {φ : (Fin n → ℝ) → ℝ}, IsBoundedLipschitz φ →
        ∀ {X : Fin n → Ω → ℝ}, (∀ i, X i ∈ S.carrier) →
          (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier) ∧
      (∀ {X Y : S.carrier}, (∀ ω, X.1 ω ≤ Y.1 ω) → S.expect X ≤ S.expect Y) ∧
      (∀ (c : ℝ) (hc : (fun _ : Ω ↦ c) ∈ S.carrier), S.expect ⟨fun _ ↦ c, hc⟩ = c) ∧
      (∀ X Y : S.carrier, S.expect (X + Y) ≤ S.expect X + S.expect Y) ∧
      (∀ {c : ℝ}, 0 ≤ c → ∀ X : S.carrier, S.expect (c • X) = c * S.expect X)) := by rfl

/-- Characterization of `IsSublinearExpectationSpace`. -/
theorem isSublinearExpectationSpace_iff {Ω : Type*}
    {S : SublinearExpectationSpace Ω} :
    IsSublinearExpectationSpace S ↔
      (∀ c : ℝ, (fun _ : Ω ↦ c) ∈ S.carrier) ∧
      (∀ {X : Ω → ℝ}, X ∈ S.carrier → (fun ω ↦ |X ω|) ∈ S.carrier) ∧
      (∀ {n : ℕ} {φ : (Fin n → ℝ) → ℝ}, IsBoundedLipschitz φ →
        ∀ {X : Fin n → Ω → ℝ}, (∀ i, X i ∈ S.carrier) →
          (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier) ∧
      (∀ {X Y : S.carrier}, (∀ ω, X.1 ω ≤ Y.1 ω) → S.expect X ≤ S.expect Y) ∧
      (∀ (c : ℝ) (hc : (fun _ : Ω ↦ c) ∈ S.carrier), S.expect ⟨fun _ ↦ c, hc⟩ = c) ∧
      (∀ X Y : S.carrier, S.expect (X + Y) ≤ S.expect X + S.expect Y) ∧
      (∀ {c : ℝ}, 0 ≤ c → ∀ X : S.carrier, S.expect (c • X) = c * S.expect X) := by rfl

namespace IsSublinearExpectationSpace

variable {Ω : Type*} {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
include hS

/-- Constant functions belong to `S.carrier`. -/
theorem const_mem (c : ℝ) : (fun _ : Ω ↦ c) ∈ S.carrier := hS.1 c

/-- Pointwise absolute values belong to `S.carrier`. -/
theorem abs_mem {X : Ω → ℝ} (hX : X ∈ S.carrier) : (fun ω ↦ |X ω|) ∈ S.carrier := hS.2.1 hX

/-- Closure under `C_{b,Lip}(ℝ^n)` composition. -/
theorem comp_mem {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : IsBoundedLipschitz φ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier) :
    (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier := hS.2.2.1 hφ hX

/-- Closure under unary `C_{b,Lip}(ℝ)` composition. -/
theorem comp_one_mem {φ : ℝ → ℝ} (hφ : IsBoundedLipschitz φ) {X : Ω → ℝ}
    (hX : X ∈ S.carrier) : (fun ω ↦ φ (X ω)) ∈ S.carrier :=
  hS.comp_mem (hφ.comp_eval (n := 1) 0) (X := fun _ : Fin 1 ↦ X) fun _ ↦ hX

/-- Monotonicity of `S.expect` under pointwise inequality. -/
theorem mono {X Y : S.carrier} (hXY : ∀ ω, X.1 ω ≤ Y.1 ω) : S.expect X ≤ S.expect Y :=
  hS.2.2.2.1 hXY

/-- Monotonicity of `S.expect` in the order on `S.carrier`. -/
@[gcongr]
theorem expect_mono {X Y : S.carrier} (hXY : X ≤ Y) : S.expect X ≤ S.expect Y :=
  hS.mono hXY

/-- Constant preservation of `S.expect`. -/
theorem expect_const (c : ℝ) (hc : (fun _ : Ω ↦ c) ∈ S.carrier := hS.const_mem c) :
    S.expect ⟨fun _ ↦ c, hc⟩ = c := hS.2.2.2.2.1 c hc

/-- Subadditivity of `S.expect`. -/
theorem add_le (X Y : S.carrier) : S.expect (X + Y) ≤ S.expect X + S.expect Y :=
  hS.2.2.2.2.2.1 X Y

/-- Positive homogeneity of `S.expect`. -/
theorem smul_eq (c : ℝ) (hc : 0 ≤ c) (X : S.carrier) : S.expect (c • X) = c * S.expect X :=
  hS.2.2.2.2.2.2 hc X

/-- Distinguished unit random variable `ω ↦ 1` in `S.carrier`. -/
def unitRV : S.carrier := ⟨fun _ ↦ 1, hS.const_mem 1⟩

/-- Definitional unfolding of `unitRV`. -/
theorem unitRV_def : hS.unitRV = ⟨fun _ ↦ 1, hS.const_mem 1⟩ := by rfl

/-- Pointwise evaluation of `unitRV`. -/
@[simp]
theorem unitRV_apply (ω : Ω) : hS.unitRV.1 ω = 1 := by rfl

/-- Bridge to `ProbabilityTheory.IsSublinearExpectation` on `S.carrier`. -/
theorem isSublinearExpectation :
    ProbabilityTheory.IsSublinearExpectation hS.unitRV S.expect := by
  rw [ProbabilityTheory.isSublinearExpectation_iff, ProbabilityTheory.isNonlinearExpectation_iff,
    Subadditive.isSublinear_iff]
  refine ⟨⟨fun _ _ hxy ↦ hS.mono hxy, fun c ↦ ?_⟩, hS.add_le, fun {_} X hc ↦ hS.smul_eq _ hc X⟩
  have h : c • hS.unitRV = ⟨fun _ ↦ c, hS.const_mem c⟩ := by ext ω; simp
  rw [h, hS.expect_const]

/-- `S.expect 0 = 0`. -/
@[simp]
theorem expect_zero : S.expect 0 = 0 := hS.isSublinearExpectation.map_zero

/-- `S.expect unitRV = 1`. -/
@[simp]
theorem expect_unitRV : S.expect hS.unitRV = 1 := hS.isSublinearExpectation.map_unit

/-- Cash-additivity `S.expect (X + c • unitRV) = S.expect X + c`. -/
theorem expect_add_const (X : S.carrier) (c : ℝ) :
    S.expect (X + c • hS.unitRV) = S.expect X + c :=
  hS.isSublinearExpectation.map_add_smul X c

/-- Cash-subtractivity `S.expect (X - c • unitRV) = S.expect X - c`. -/
theorem expect_sub_const (X : S.carrier) (c : ℝ) :
    S.expect (X - c • hS.unitRV) = S.expect X - c :=
  hS.isSublinearExpectation.map_sub_smul X c

/-- Lower expectation is at most upper expectation: `-S.expect (-X) ≤ S.expect X`. -/
theorem neg_expect_neg_le (X : S.carrier) : -S.expect (-X) ≤ S.expect X := by
  have h := hS.add_le X (-X)
  rw [add_neg_cancel, hS.expect_zero] at h
  linarith

/-- Modulus bound `|S.expect X| ≤ S.expect |X|`. -/
theorem abs_expect_le_abs (X : S.carrier) :
    |S.expect X| ≤ S.expect ⟨fun ω ↦ |X.1 ω|, hS.abs_mem X.2⟩ := by
  let absX : S.carrier := ⟨fun ω ↦ |X.1 ω|, hS.abs_mem X.2⟩
  exact abs_le.mpr ⟨by linarith [hS.mono (X := -absX) (Y := X) fun ω ↦ neg_abs_le (X.1 ω),
    hS.neg_expect_neg_le absX], hS.mono fun ω ↦ le_abs_self (X.1 ω)⟩

/-- Difference modulus bound `|S.expect X - S.expect Y| ≤ S.expect |X - Y|`. -/
theorem abs_expect_sub_le (X Y : S.carrier) :
    |S.expect X - S.expect Y| ≤ S.expect ⟨fun ω ↦ |X.1 ω - Y.1 ω|, hS.abs_mem (X - Y).2⟩ := by
  rw [abs_le]
  let absDiff : S.carrier := ⟨fun ω ↦ |X.1 ω - Y.1 ω|, hS.abs_mem (X - Y).2⟩
  have h1 : S.expect X ≤ S.expect Y + S.expect absDiff := by
    refine (hS.mono (Y := Y + absDiff) fun ω ↦ ?_).trans (hS.add_le Y absDiff)
    simp only [absDiff, Submodule.coe_add, Pi.add_apply]
    linarith [le_abs_self (X.1 ω - Y.1 ω)]
  have h2 : S.expect Y ≤ S.expect X + S.expect absDiff := by
    refine (hS.mono (Y := X + absDiff) fun ω ↦ ?_).trans (hS.add_le X absDiff)
    simp only [absDiff, Submodule.coe_add, Pi.add_apply]
    linarith [neg_le_abs (X.1 ω - Y.1 ω)]
  exact ⟨by linarith, by linarith⟩

private lemma expect_iteratedSlice_le {k : ℕ} {φ : (Fin k → ℝ) × ℝ → ℝ}
    (hφ : IsBoundedLipschitz φ) {Z : Ω → ℝ} (hZ : Z ∈ S.carrier)
    {L : ℝ} (hL : IsLipschitzWith L φ) (x y : Fin k → ℝ) :
    S.expect ⟨fun ω ↦ φ (x, Z ω), hS.comp_one_mem (hφ.slice_right x) hZ⟩ -
        S.expect ⟨fun ω ↦ φ (y, Z ω), hS.comp_one_mem (hφ.slice_right y) hZ⟩ ≤
      L * dist x y := by
  have hpt : ∀ ω, φ (x, Z ω) ≤ φ (y, Z ω) + L * dist x y := fun ω ↦ by
    have hxy := (le_abs_self _).trans (hL.2 (x, Z ω) (y, Z ω))
    have hdist : dist (x, Z ω) (y, Z ω) = dist x y := by simp
    rw [hdist] at hxy
    linarith
  have hmono := (hS.mono
    (X := ⟨fun ω ↦ φ (x, Z ω), hS.comp_one_mem (hφ.slice_right x) hZ⟩)
    (Y := ⟨fun ω ↦ φ (y, Z ω), hS.comp_one_mem (hφ.slice_right y) hZ⟩ +
      (L * dist x y) • hS.unitRV)
    fun ω ↦ by simpa using hpt ω).trans_eq (hS.expect_add_const _ _)
  linarith

/-- Slicing `φ ∈ C_{b,Lip}(ℝ^k × ℝ)` along `Z ∈ S.carrier` yields a function in `C_{b,Lip}(ℝ^k)`. -/
theorem isBoundedLipschitz_iteratedSlice {k : ℕ} (φ : (Fin k → ℝ) × ℝ → ℝ)
    (hφ : IsBoundedLipschitz φ) {Z : Ω → ℝ} (hZ : Z ∈ S.carrier) :
    IsBoundedLipschitz (fun x : Fin k → ℝ ↦
      S.expect ⟨fun ω ↦ φ (x, Z ω), hS.comp_one_mem (hφ.slice_right x) hZ⟩) := by
  have hφ₀ : IsBoundedLipschitz φ := hφ
  obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
  refine ⟨⟨B, fun x ↦ ?_⟩, ⟨L, hL0, fun x y ↦ abs_le.mpr ?_⟩⟩
  · refine (hS.abs_expect_le_abs _).trans ?_
    exact (hS.mono (Y := B • hS.unitRV) fun ω ↦ by simpa using hB (x, Z ω)).trans_eq
      (by have h : B • hS.unitRV = ⟨fun _ ↦ B, hS.const_mem B⟩ := by ext ω; simp
          rw [h, hS.expect_const])
  · have hyx := hS.expect_iteratedSlice_le hφ₀ hZ ⟨hL0, hL⟩ y x
    rw [dist_comm y x] at hyx
    exact ⟨by linarith, hS.expect_iteratedSlice_le hφ₀ hZ ⟨hL0, hL⟩ x y⟩

end IsSublinearExpectationSpace

/-- Completeness of `(Ω, ℋ, 𝔼̂)`: sequential Cauchy completeness under `𝔼̂[|·|]` together with
norm-dominated closure in `Ω → ℝ`. -/
def IsComplete {Ω : Type*} (S : SublinearExpectationSpace Ω) : Prop :=
  (∀ u : ℕ → S.carrier,
    (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      ∃ hmn : (fun ω ↦ |(u m).1 ω - (u n).1 ω|) ∈ S.carrier,
        S.expect ⟨fun ω ↦ |(u m).1 ω - (u n).1 ω|, hmn⟩ < ε) →
    ∃ limit : S.carrier, ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ hn : (fun ω ↦ |(u n).1 ω - limit.1 ω|) ∈ S.carrier,
        S.expect ⟨fun ω ↦ |(u n).1 ω - limit.1 ω|, hn⟩ < ε) ∧
  (∀ Y : Ω → ℝ,
    (∀ ε > 0, ∃ U ∈ S.carrier, ∃ Z : Ω → ℝ, ∃ hZ : Z ∈ S.carrier,
      (∀ ω, |U ω - Y ω| ≤ Z ω) ∧ S.expect ⟨Z, hZ⟩ < ε) →
    Y ∈ S.carrier)

/-- Definitional unfolding of `IsComplete`. -/
theorem isComplete_def {Ω : Type*} (S : SublinearExpectationSpace Ω) :
    IsComplete S =
      ((∀ u : ℕ → S.carrier,
        (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
          ∃ hmn : (fun ω ↦ |(u m).1 ω - (u n).1 ω|) ∈ S.carrier,
            S.expect ⟨fun ω ↦ |(u m).1 ω - (u n).1 ω|, hmn⟩ < ε) →
        ∃ limit : S.carrier, ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∃ hn : (fun ω ↦ |(u n).1 ω - limit.1 ω|) ∈ S.carrier,
            S.expect ⟨fun ω ↦ |(u n).1 ω - limit.1 ω|, hn⟩ < ε) ∧
      (∀ Y : Ω → ℝ,
        (∀ ε > 0, ∃ U ∈ S.carrier, ∃ Z : Ω → ℝ, ∃ hZ : Z ∈ S.carrier,
          (∀ ω, |U ω - Y ω| ≤ Z ω) ∧ S.expect ⟨Z, hZ⟩ < ε) →
        Y ∈ S.carrier)) := by rfl

/-- Characterization of `IsComplete`. -/
theorem isComplete_iff {Ω : Type*} {S : SublinearExpectationSpace Ω} :
    IsComplete S ↔
      (∀ u : ℕ → S.carrier,
        (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
          ∃ hmn : (fun ω ↦ |(u m).1 ω - (u n).1 ω|) ∈ S.carrier,
            S.expect ⟨fun ω ↦ |(u m).1 ω - (u n).1 ω|, hmn⟩ < ε) →
        ∃ limit : S.carrier, ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∃ hn : (fun ω ↦ |(u n).1 ω - limit.1 ω|) ∈ S.carrier,
            S.expect ⟨fun ω ↦ |(u n).1 ω - limit.1 ω|, hn⟩ < ε) ∧
      (∀ Y : Ω → ℝ,
        (∀ ε > 0, ∃ U ∈ S.carrier, ∃ Z : Ω → ℝ, ∃ hZ : Z ∈ S.carrier,
          (∀ ω, |U ω - Y ω| ≤ Z ω) ∧ S.expect ⟨Z, hZ⟩ < ε) →
        Y ∈ S.carrier) := by rfl

/-- In a complete sublinear expectation space, if `X_1, …, X_n ∈ ℋ` have finite `r`-th absolute
moments (`r > 1`), then `φ(X_1, …, X_n) ∈ ℋ` for every `φ ∈ C_{Lip}(ℝ^n)`. -/
theorem IsComplete.comp_lipschitz_mem {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) (hcomp : IsComplete S) {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier) {r : ℝ} (hr : 1 < r)
    (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsLipschitz φ) :
    (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier := by
  obtain ⟨L, hL0, hL⟩ := hφ
  have hφ_lip : IsLipschitzWith L φ := ⟨hL0, hL⟩
  refine hcomp.2 _ fun ε hε ↦ ?_
  let sumPow : S.carrier := ∑ i : Fin n, ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩
  have hsumPow_nn : 0 ≤ S.expect sumPow := by
    have h0 : (0 : S.carrier) ≤ sumPow := fun ω ↦ by
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, sumPow, Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (X i ω)) r
    simpa only [hS.expect_zero] using hS.mono h0
  let M : ℝ := L * (S.expect sumPow + 1)
  have hM_nn : 0 ≤ M := mul_nonneg hL0 (by linarith)
  let N : ℝ := max 1 ((2 * M / ε) ^ (1 / (r - 1)))
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφN : IsBoundedLipschitz (fun x : Fin n → ℝ ↦ φ (clampFin N x)) :=
    isBoundedLipschitz_comp_clampFin hN_pos.le hφ_lip
  refine ⟨fun ω ↦ φ (clampFin N (fun i ↦ X i ω)), hS.comp_mem hφN hX,
    (L / N ^ (r - 1)) • sumPow.1, S.carrier.smul_mem _ sumPow.2, fun ω ↦ ?_, ?_⟩
  · calc |φ (clampFin N (fun i ↦ X i ω)) - φ (fun i ↦ X i ω)|
        ≤ L * dist (clampFin N (fun i ↦ X i ω)) (fun i ↦ X i ω) := hL _ _
      _ ≤ L * ((∑ i : Fin n, |X i ω| ^ r) / N ^ (r - 1)) :=
          mul_le_mul_of_nonneg_left (dist_clampFin_self_le_sum_rpow_div hN_pos hr _) hL0
      _ = ((L / N ^ (r - 1)) • sumPow.1) ω := by
          simp only [sumPow, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, Finset.sum_apply]
          ring
  · have hcoe : (⟨(L / N ^ (r - 1)) • sumPow.1, S.carrier.smul_mem _ sumPow.2⟩ : S.carrier) =
        (L / N ^ (r - 1)) • sumPow := by rfl
    rw [hcoe, hS.smul_eq _ (by positivity)]
    have hr1 : 0 < r - 1 := by linarith
    have hNr : 2 * M / ε ≤ N ^ (r - 1) := by
      calc 2 * M / ε = ((2 * M / ε) ^ (1 / (r - 1))) ^ (r - 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1.ne', Real.rpow_one]
        _ ≤ N ^ (r - 1) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hr1.le
    calc (L / N ^ (r - 1)) * S.expect sumPow
        ≤ (L / N ^ (r - 1)) * (S.expect sumPow + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = M / N ^ (r - 1) := by simp only [M]; ring
      _ ≤ M / (2 * M / ε) := by
          rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
          · rw [← hM0, zero_div, zero_div]
          · exact div_le_div_of_nonneg_left hM_nn (by positivity) hNr
      _ ≤ ε / 2 := by
          rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
          · rw [← hM0, zero_div]; exact div_nonneg hε.le zero_le_two
          · rw [div_div_eq_mul_div, mul_comm M ε, mul_div_mul_right _ _ hM_pos.ne']
      _ < ε := by linarith

/-- Unary specialization of `IsComplete.comp_lipschitz_mem` for `φ ∈ C_{Lip}(ℝ)`. -/
theorem IsComplete.comp_lipschitz_one_mem {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) (hcomp : IsComplete S)
    {X : Ω → ℝ} (hX : X ∈ S.carrier) {r : ℝ} (hr : 1 < r)
    (hXr : (fun ω ↦ |X ω| ^ r) ∈ S.carrier) {φ : ℝ → ℝ} (hφ : IsLipschitz φ) :
    (fun ω ↦ φ (X ω)) ∈ S.carrier :=
  hcomp.comp_lipschitz_mem hS (X := fun _ : Fin 1 ↦ X) (fun _ ↦ hX) hr (fun _ ↦ hXr)
    (hφ.comp_eval (n := 1) 0)

end SublinearExpectationSpaces

/-! ### 4. Identical distribution, independence, and coordinate filtration -/

section IndependenceAndFiltration

/-- Two random variables `X, Y` on `(Ω, ℋ, 𝔼̂)` are identically distributed (`X =^d Y`) if
`𝔼̂[φ(X)] = 𝔼̂[φ(Y)]` for all `φ ∈ C_{b,Lip}(ℝ)`. -/
def IdenticallyDistributed {Ω : Type*} (S : SublinearExpectationSpace Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, IsBoundedLipschitz φ →
    ∀ (hX : (fun ω ↦ φ (X ω)) ∈ S.carrier) (hY : (fun ω ↦ φ (Y ω)) ∈ S.carrier),
      S.expect ⟨fun ω ↦ φ (X ω), hX⟩ = S.expect ⟨fun ω ↦ φ (Y ω), hY⟩

/-- Definitional unfolding of `IdenticallyDistributed`. -/
theorem identicallyDistributed_def {Ω : Type*} (S : SublinearExpectationSpace Ω) (X Y : Ω → ℝ) :
    IdenticallyDistributed S X Y =
      (∀ φ : ℝ → ℝ, IsBoundedLipschitz φ →
        ∀ (hX : (fun ω ↦ φ (X ω)) ∈ S.carrier) (hY : (fun ω ↦ φ (Y ω)) ∈ S.carrier),
          S.expect ⟨fun ω ↦ φ (X ω), hX⟩ = S.expect ⟨fun ω ↦ φ (Y ω), hY⟩) := by rfl

/-- Characterization of `IdenticallyDistributed`. -/
theorem identicallyDistributed_iff {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X Y : Ω → ℝ} :
    IdenticallyDistributed S X Y ↔
      ∀ φ : ℝ → ℝ, IsBoundedLipschitz φ →
        ∀ (hX : (fun ω ↦ φ (X ω)) ∈ S.carrier) (hY : (fun ω ↦ φ (Y ω)) ∈ S.carrier),
          S.expect ⟨fun ω ↦ φ (X ω), hX⟩ = S.expect ⟨fun ω ↦ φ (Y ω), hY⟩ := by rfl

/-- Reflexivity of `IdenticallyDistributed`. -/
protected theorem IdenticallyDistributed.refl {Ω : Type*} (S : SublinearExpectationSpace Ω)
    (X : Ω → ℝ) : IdenticallyDistributed S X X :=
  fun _ _ _ _ ↦ rfl

/-- Symmetry of `IdenticallyDistributed`. -/
theorem IdenticallyDistributed.symm {Ω : Type*} {S : SublinearExpectationSpace Ω} {X Y : Ω → ℝ}
    (h : IdenticallyDistributed S X Y) : IdenticallyDistributed S Y X :=
  fun φ hφ hY hX ↦ (h φ hφ hX hY).symm

/-- Transitivity of `IdenticallyDistributed` for `Y ∈ S.carrier`. -/
theorem IsSublinearExpectationSpace.identicallyDistributed_trans {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S) {X Y Z : Ω → ℝ}
    (hY : Y ∈ S.carrier) (hXY : IdenticallyDistributed S X Y)
    (hYZ : IdenticallyDistributed S Y Z) : IdenticallyDistributed S X Z :=
  fun φ hφ hX hZ ↦
    (hXY φ hφ hX (hS.comp_one_mem hφ hY)).trans (hYZ φ hφ (hS.comp_one_mem hφ hY) hZ)

/-- `Z` is independent of `Y : Ω → Fin k → ℝ` under `(Ω, ℋ, 𝔼̂)` (`C_{b,Lip}` product test
characterization). -/
def IsIndependentOf {Ω : Type*} {k : ℕ} (S : SublinearExpectationSpace Ω)
    (Y : Ω → Fin k → ℝ) (Z : Ω → ℝ) : Prop :=
  ∀ (φ : (Fin k → ℝ) × ℝ → ℝ), IsBoundedLipschitz φ →
    ∃ (hSlice : ∀ x : Fin k → ℝ, (fun ω ↦ φ (x, Z ω)) ∈ S.carrier)
      (hJoint : (fun ω ↦ φ (Y ω, Z ω)) ∈ S.carrier)
      (hIter : (fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩) ∈ S.carrier),
      S.expect ⟨fun ω ↦ φ (Y ω, Z ω), hJoint⟩ =
        S.expect ⟨fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩, hIter⟩

/-- Definitional unfolding of `IsIndependentOf`. -/
theorem isIndependentOf_def {Ω : Type*} {k : ℕ} (S : SublinearExpectationSpace Ω)
    (Y : Ω → Fin k → ℝ) (Z : Ω → ℝ) :
    IsIndependentOf S Y Z =
      (∀ (φ : (Fin k → ℝ) × ℝ → ℝ), IsBoundedLipschitz φ →
        ∃ (hSlice : ∀ x : Fin k → ℝ, (fun ω ↦ φ (x, Z ω)) ∈ S.carrier)
          (hJoint : (fun ω ↦ φ (Y ω, Z ω)) ∈ S.carrier)
          (hIter : (fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩) ∈ S.carrier),
          S.expect ⟨fun ω ↦ φ (Y ω, Z ω), hJoint⟩ =
            S.expect ⟨fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩, hIter⟩) := by rfl

/-- Characterization of `IsIndependentOf`. -/
theorem isIndependentOf_iff {Ω : Type*} {k : ℕ}
    {S : SublinearExpectationSpace Ω} {Y : Ω → Fin k → ℝ} {Z : Ω → ℝ} :
    IsIndependentOf S Y Z ↔
      ∀ (φ : (Fin k → ℝ) × ℝ → ℝ), IsBoundedLipschitz φ →
        ∃ (hSlice : ∀ x : Fin k → ℝ, (fun ω ↦ φ (x, Z ω)) ∈ S.carrier)
          (hJoint : (fun ω ↦ φ (Y ω, Z ω)) ∈ S.carrier)
          (hIter : (fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩) ∈ S.carrier),
          S.expect ⟨fun ω ↦ φ (Y ω, Z ω), hJoint⟩ =
            S.expect ⟨fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩, hIter⟩ :=
  Iff.rfl

/-- Every random variable `Z ∈ ℋ` is independent of any empty-tuple variable `Y : Ω → Fin 0 → ℝ`. -/
theorem isIndependentOf_zero {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) (Y : Ω → Fin 0 → ℝ) {Z : Ω → ℝ}
    (hZ : Z ∈ S.carrier) : IsIndependentOf S Y Z := by
  intro φ hφ
  let x₀ : Fin 0 → ℝ := Fin.elim0
  have hY : ∀ ω, Y ω = x₀ := fun ω ↦ Subsingleton.elim _ _
  have hSlice : ∀ x : Fin 0 → ℝ, (fun ω ↦ φ (x, Z ω)) ∈ S.carrier :=
    fun x ↦ hS.comp_one_mem (hφ.slice_right x) hZ
  have hJoint : (fun ω ↦ φ (Y ω, Z ω)) ∈ S.carrier := by
    simpa only [hY] using hSlice x₀
  let c : ℝ := S.expect ⟨fun ω' ↦ φ (x₀, Z ω'), hSlice x₀⟩
  have hIter_eq : (fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩) =
      fun _ ↦ c := by
    ext ω; congr 1; ext ω'; rw [hY ω]
  have hIter : (fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩) ∈ S.carrier := by
    rw [hIter_eq]; exact hS.const_mem c
  refine ⟨hSlice, hJoint, hIter, ?_⟩
  have h1 : (⟨fun ω ↦ φ (Y ω, Z ω), hJoint⟩ : S.carrier) =
      ⟨fun ω' ↦ φ (x₀, Z ω'), hSlice x₀⟩ := by ext ω; simp [hY ω]
  have h2 : (⟨fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩, hIter⟩ : S.carrier) =
      ⟨fun _ ↦ c, hS.const_mem c⟩ := by ext ω; simp [hY ω, c]
  rw [h1, h2, hS.expect_const]

/-- Any constant variable `ω ↦ c` is independent of any tuple `Y : Ω → Fin k → ℝ` with coordinates
in `S.carrier`. -/
theorem isIndependentOf_const_right {Ω : Type*} {k : ℕ} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {Y : Ω → Fin k → ℝ}
    (hY : ∀ i : Fin k, (fun ω ↦ Y ω i) ∈ S.carrier) (c : ℝ) :
    IsIndependentOf S Y (fun _ ↦ c) := by
  intro φ hφ
  have hSlice : ∀ x : Fin k → ℝ, (fun _ : Ω ↦ φ (x, c)) ∈ S.carrier :=
    fun x ↦ hS.const_mem (φ (x, c))
  have hJoint : (fun ω ↦ φ (Y ω, c)) ∈ S.carrier :=
    hS.comp_mem (hφ.slice_left c) hY
  have hIter_eq : (fun ω ↦ S.expect ⟨fun _ ↦ φ (Y ω, c), hSlice (Y ω)⟩) =
      fun ω ↦ φ (Y ω, c) := by
    ext ω; exact hS.expect_const (φ (Y ω, c)) (hSlice (Y ω))
  have hIter : (fun ω ↦ S.expect ⟨fun _ ↦ φ (Y ω, c), hSlice (Y ω)⟩) ∈ S.carrier := by
    rw [hIter_eq]; exact hJoint
  refine ⟨hSlice, hJoint, hIter, ?_⟩
  congr 1; ext ω; exact (congrFun hIter_eq ω).symm

/-- Sequential independence of a sequence `{X_n}_{n ≥ 0}` under `(Ω, ℋ, 𝔼̂)`: for every `n ≥ 1`,
`X_n` is independent of `(X_0, …, X_{n-1})`. -/
def IsSeqIndependent {Ω : Type*} (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsIndependentOf S (fun ω (i : Fin n) ↦ X i.val ω) (X n)

/-- Definitional unfolding of `IsSeqIndependent`. -/
theorem isSeqIndependent_def {Ω : Type*} (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ) :
    IsSeqIndependent S X =
      (∀ n : ℕ, 1 ≤ n → IsIndependentOf S (fun ω (i : Fin n) ↦ X i.val ω) (X n)) := by rfl

/-- Characterization of `IsSeqIndependent`. -/
theorem isSeqIndependent_iff {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X : ℕ → Ω → ℝ} :
    IsSeqIndependent S X ↔
      ∀ n : ℕ, 1 ≤ n → IsIndependentOf S (fun ω (i : Fin n) ↦ X i.val ω) (X n) := by rfl

/-- For any `n : ℕ` (including `n = 0`), `X n` is independent of `(X 0, …, X (n - 1))`. -/
theorem IsSeqIndependent.isIndependentOf {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {X : ℕ → Ω → ℝ} (hX_mem : ∀ i, X i ∈ S.carrier)
    (hX_ind : IsSeqIndependent S X) (n : ℕ) :
    IsIndependentOf S (fun ω (i : Fin n) ↦ X i.val ω) (X n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isIndependentOf_zero hS _ (hX_mem 0)
  · exact hX_ind n hn

/-- Canonical `i`-th coordinate random variable `X̃_i(x) = x_i` on `ℝ^n`. -/
def coordRV (n : ℕ) (i : Fin n) (x : Fin n → ℝ) : ℝ := x i

/-- Definitional unfolding of `coordRV`. -/
theorem coordRV_def (n : ℕ) (i : Fin n) (x : Fin n → ℝ) : coordRV n i x = x i := by rfl

/-- Pointwise evaluation of `coordRV`. -/
theorem coordRV_apply (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    coordRV n i x = x i := by rfl

/-- `coordRV n i` is Borel measurable. -/
@[fun_prop]
theorem measurable_coordRV (n : ℕ) (i : Fin n) : Measurable (coordRV n i) :=
  (continuous_apply i).measurable

/-- Prefix coordinate projection `ℝ^n → ℝ^{min k n}`. -/
def coordProj (n k : ℕ) (x : Fin n → ℝ) : Fin (min k n) → ℝ :=
  fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (min_le_right k n)⟩

/-- Definitional unfolding of `coordProj`. -/
theorem coordProj_def (n k : ℕ) (x : Fin n → ℝ) :
    coordProj n k x = fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (min_le_right k n)⟩ := by rfl

/-- Pointwise evaluation of `coordProj`. -/
@[simp]
theorem coordProj_apply (n k : ℕ) (x : Fin n → ℝ) (i : Fin (min k n)) :
    coordProj n k x i = x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (min_le_right k n)⟩ := by rfl

/-- `coordProj n k` is Borel measurable. -/
@[fun_prop]
theorem measurable_coordProj (n k : ℕ) : Measurable (coordProj n k) :=
  (continuous_pi fun i ↦
    continuous_apply (⟨i.val, Nat.lt_of_lt_of_le i.isLt (min_le_right k n)⟩ : Fin n)).measurable

/-- Canonical coordinate filtration `ℱ_k = σ(X̃_1, …, X̃_k)` (`ℱ_0 = {∅, ℝ^n}`) on `ℝ^n`. -/
def coordFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin n → ℝ)) where
  seq k := MeasurableSpace.comap (coordProj n k) inferInstance
  mono' j k hjk := by
    let restrict : (Fin (min k n) → ℝ) → (Fin (min j n) → ℝ) :=
      fun y i ↦ y ⟨i.val, Nat.lt_of_lt_of_le i.isLt (min_le_min_right n hjk)⟩
    have hcomp : coordProj n j = restrict ∘ coordProj n k := by ext x i; rfl
    change MeasurableSpace.comap (coordProj n j) inferInstance ≤
      MeasurableSpace.comap (coordProj n k) inferInstance
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (continuous_pi fun i ↦ continuous_apply _).measurable.comap_le
  le' k := (measurable_coordProj n k).comap_le

/-- Definitional unfolding of `coordFiltration`. -/
theorem coordFiltration_def (n k : ℕ) :
    coordFiltration n k = MeasurableSpace.comap (coordProj n k) inferInstance := by rfl

/-- At `k = 0`, `coordFiltration n 0 = ⊥` (`{∅, ℝ^n}`). -/
theorem coordFiltration_zero_eq_bot (n : ℕ) : coordFiltration n 0 = ⊥ := by
  rw [coordFiltration_def]
  refine le_antisymm ?_ bot_le
  rintro s ⟨t, _, rfl⟩
  have hsub : Subsingleton (Fin (min 0 n) → ℝ) :=
    ⟨fun x y ↦ funext fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_min n) i)⟩
  rcases Set.eq_empty_or_nonempty t with rfl | ⟨y₀, hy₀⟩
  · simp
  · have ht : t = Set.univ := Set.eq_univ_of_forall fun y ↦ (Subsingleton.elim y y₀).symm ▸ hy₀
    rw [ht]; simp

/-- `coordFiltration n k` equals `⨆ i : Fin (min k n), σ(X̃_i)`. -/
theorem coordFiltration_eq_iSup (n k : ℕ) :
    coordFiltration n k =
      ⨆ i : Fin (min k n),
        MeasurableSpace.comap
          (coordRV n ⟨i.val, Nat.lt_of_lt_of_le i.isLt (min_le_right k n)⟩) inferInstance := by
  rw [coordFiltration_def]
  have hpi : (inferInstance : MeasurableSpace (Fin (min k n) → ℝ)) =
      ⨆ i : Fin (min k n), MeasurableSpace.comap (fun y : Fin (min k n) → ℝ ↦ y i) inferInstance :=
    rfl
  rw [hpi, MeasurableSpace.comap_iSup]
  refine iSup_congr fun i ↦ ?_
  rw [MeasurableSpace.comap_comp]
  rfl

/-- Characterization of `coordFiltration n k`-measurable sets as Borel preimages under
`coordProj n k` (`{A × ℝ^{n-k} : A ∈ ℬ(ℝ^k)}`). -/
theorem measurableSet_coordFiltration_iff (n k : ℕ) {B : Set (Fin n → ℝ)} :
    MeasurableSet[coordFiltration n k] B ↔
      ∃ A : Set (Fin (min k n) → ℝ), MeasurableSet A ∧ B = coordProj n k ⁻¹' A := by
  rw [coordFiltration_def, MeasurableSpace.measurableSet_comap]
  exact ⟨fun ⟨A, hA, hB⟩ ↦ ⟨A, hA, hB.symm⟩, fun ⟨A, hA, hB⟩ ↦ ⟨A, hA, hB.symm⟩⟩

/-- Every coordinate variable `coordRV n i` with `i < k` is `coordFiltration n k`-measurable. -/
theorem measurable_coordFiltration_coordRV {n k : ℕ} (i : Fin n) (hik : i.val < k) :
    Measurable[coordFiltration n k] (coordRV n i) := by
  rw [coordFiltration_eq_iSup]
  let idx : Fin (min k n) := ⟨i.val, lt_min hik i.isLt⟩
  refine measurable_iff_comap_le.mpr (le_iSup (fun j : Fin (min k n) ↦
    MeasurableSpace.comap
      (coordRV n ⟨j.val, Nat.lt_of_lt_of_le j.isLt (min_le_right k n)⟩) inferInstance) idx)

end IndependenceAndFiltration

section Examples

/-! ### Non-degenerate joint inhabitation witness -/

example :
    ∃ (S : SublinearExpectationSpace (Bool × Bool))
      (X : S.carrier) (Y : Bool × Bool → ℝ) (Z : ℕ → (Bool × Bool) → ℝ),
      IsSublinearExpectationSpace S ∧
      IsComplete S ∧
      -S.expect (-X) < S.expect X ∧
      IsIndependentOf S (fun ω (_ : Fin 1) ↦ X.1 ω) Y ∧
      IsSeqIndependent S Z := by
  let expectFn : (Bool × Bool → ℝ) → ℝ := fun f ↦
    max ((f (false, false) + f (false, true)) / 2) ((f (true, false) + f (true, true)) / 2)
  let S : SublinearExpectationSpace (Bool × Bool) :=
    { carrier := ⊤
      expect := fun f ↦ expectFn f.1 }
  have hS : IsSublinearExpectationSpace S := by
    refine ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ _ ↦ trivial, ?_, ?_, ?_, ?_⟩
    · intro f g hfg
      exact max_le_max (div_le_div_of_nonneg_right (add_le_add (hfg _) (hfg _)) zero_le_two)
        (div_le_div_of_nonneg_right (add_le_add (hfg _) (hfg _)) zero_le_two)
    · intro c _
      simp [S, expectFn]
    · intro f g
      dsimp only [S, expectFn, Submodule.coe_add, Pi.add_apply]
      rw [max_le_iff]
      constructor
      · calc (f.1 (false, false) + g.1 (false, false) +
              (f.1 (false, true) + g.1 (false, true))) / 2
            = (f.1 (false, false) + f.1 (false, true)) / 2 +
              (g.1 (false, false) + g.1 (false, true)) / 2 := by ring
          _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
      · calc (f.1 (true, false) + g.1 (true, false) +
              (f.1 (true, true) + g.1 (true, true))) / 2
            = (f.1 (true, false) + f.1 (true, true)) / 2 +
              (g.1 (true, false) + g.1 (true, true)) / 2 := by ring
          _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)
    · intro c hc f
      dsimp only [S, expectFn, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [show (c * f.1 (false, false) + c * f.1 (false, true)) / 2 =
            c * ((f.1 (false, false) + f.1 (false, true)) / 2) by ring,
        show (c * f.1 (true, false) + c * f.1 (true, true)) / 2 =
            c * ((f.1 (true, false) + f.1 (true, true)) / 2) by ring,
        ← mul_max_of_nonneg _ _ hc]
  have hcomp : IsComplete S := by
    refine ⟨fun u hu ↦ ?_, fun _ _ ↦ trivial⟩
    have hpt : ∀ ω : Bool × Bool, ∃ l : ℝ, Tendsto (fun n ↦ (u n).1 ω) atTop (𝓝 l) := by
      intro ω
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      obtain ⟨N, hN⟩ := hu (ε / 2) (by linarith)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      obtain ⟨hmn, hlt⟩ := hN m n hm hn
      have hω : |(u m).1 ω - (u n).1 ω| ≤ 2 * S.expect ⟨_, hmn⟩ := by
        rcases ω with ⟨b₁, b₂⟩
        cases b₁ <;> cases b₂ <;> dsimp only [S, expectFn]
        · linarith [le_max_left ((|(u m).1 (false, false) - (u n).1 (false, false)| +
              |(u m).1 (false, true) - (u n).1 (false, true)|) / 2)
            ((|(u m).1 (true, false) - (u n).1 (true, false)| +
              |(u m).1 (true, true) - (u n).1 (true, true)|) / 2),
            abs_nonneg ((u m).1 (false, true) - (u n).1 (false, true))]
        · linarith [le_max_left ((|(u m).1 (false, false) - (u n).1 (false, false)| +
              |(u m).1 (false, true) - (u n).1 (false, true)|) / 2)
            ((|(u m).1 (true, false) - (u n).1 (true, false)| +
              |(u m).1 (true, true) - (u n).1 (true, true)|) / 2),
            abs_nonneg ((u m).1 (false, false) - (u n).1 (false, false))]
        · linarith [le_max_right ((|(u m).1 (false, false) - (u n).1 (false, false)| +
              |(u m).1 (false, true) - (u n).1 (false, true)|) / 2)
            ((|(u m).1 (true, false) - (u n).1 (true, false)| +
              |(u m).1 (true, true) - (u n).1 (true, true)|) / 2),
            abs_nonneg ((u m).1 (true, true) - (u n).1 (true, true))]
        · linarith [le_max_right ((|(u m).1 (false, false) - (u n).1 (false, false)| +
              |(u m).1 (false, true) - (u n).1 (false, true)|) / 2)
            ((|(u m).1 (true, false) - (u n).1 (true, false)| +
              |(u m).1 (true, true) - (u n).1 (true, true)|) / 2),
            abs_nonneg ((u m).1 (true, false) - (u n).1 (true, false))]
      rw [Real.dist_eq]; linarith
    choose lim hlim using hpt
    refine ⟨⟨lim, trivial⟩, fun ε hε ↦ ?_⟩
    have hball : ∀ ω : Bool × Bool, ∃ N : ℕ, ∀ n ≥ N, |(u n).1 ω - lim ω| < ε := by
      intro ω
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim ω) ε hε
      exact ⟨N, fun n hn ↦ by simpa only [Real.dist_eq] using hN n hn⟩
    choose N_ω hN_ω using hball
    let N : ℕ := max (max (N_ω (false, false)) (N_ω (false, true)))
      (max (N_ω (true, false)) (N_ω (true, true)))
    refine ⟨N, fun n hn ↦ ⟨trivial, ?_⟩⟩
    have hlt (b₁ b₂ : Bool) : |(u n).1 (b₁, b₂) - lim (b₁, b₂)| < ε := by
      apply hN_ω (b₁, b₂)
      cases b₁ <;> cases b₂ <;> omega
    dsimp only [S, expectFn]
    exact max_lt (by linarith [hlt false false, hlt false true])
      (by linarith [hlt true false, hlt true true])
  let Xfn : Bool × Bool → ℝ := fun ω ↦ if ω.1 then 1 else 0
  let X : S.carrier := ⟨Xfn, trivial⟩
  let Y : Bool × Bool → ℝ := fun ω ↦ if ω.2 then 1 else 0
  let Z : ℕ → (Bool × Bool) → ℝ := fun n ω ↦ match n with | 0 => Xfn ω | 1 => Y ω | _ + 2 => 0
  have hXY : IsIndependentOf S (fun ω (_ : Fin 1) ↦ X.1 ω) Y := by
    intro φ _
    refine ⟨fun _ ↦ trivial, trivial, trivial, ?_⟩
    dsimp only [S, expectFn, X]
    have h0 : (φ (fun _ ↦ 0, Y (false, false)) + φ (fun _ ↦ 0, Y (false, true))) / 2 =
        (φ (fun _ ↦ 0, 0) + φ (fun _ ↦ 0, 1)) / 2 := by simp [Y]
    have h1 : (φ (fun _ ↦ 1, Y (true, false)) + φ (fun _ ↦ 1, Y (true, true))) / 2 =
        (φ (fun _ ↦ 1, 0) + φ (fun _ ↦ 1, 1)) / 2 := by simp [Y]
    simp [Xfn, Y, max_self]
  refine ⟨S, X, Y, Z, hS, hcomp, ?_, hXY, fun n hn ↦ ?_⟩
  · dsimp only [S, expectFn, X, Xfn]; norm_num
  · rcases n with _ | _ | k
    · omega
    · simpa [Z, X] using hXY
    · exact isIndependentOf_const_right hS (fun _ ↦ trivial) 0

end Examples

end PaperLib.Probability.Martingale

end

end
