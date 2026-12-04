/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Fractional.DinkelbachMin
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dinkelbach's Parametric Method for Nonlinear Fractional Programming

Universe-polymorphic formalization of Dinkelbach's parametric transformation, optimality
equivalence, convex value-function calculus, iterative ratio ascent, geometric/superlinear
contraction, and approximate stopping bounds for nonlinear fractional maximization
(Jagannathan 1966; Dinkelbach 1967; Schaible 1976) under standard Lean axioms:

1. **Core definitions & sign calculus**: `PaperLib.Optimization.dinkelbachAux`,
   `PaperLib.Optimization.dinkelbachOptVal` (building on
   `PaperLib.Optimization.dinkelbachRatio` from `PaperLib.Optimization.Fractional.DinkelbachMin`),
   factorization `N x - μ * D x = D x * (N x / D x - μ)`, sign equivalences, and concavity
   (`PaperLib.Optimization.concaveOn_dinkelbachAux`).
2. **Optimality equivalence**: `PaperLib.Optimization.isMaxOn_dinkelbachRatio_iff`,
   `PaperLib.Optimization.isGreatest_dinkelbachRatio_image_iff`, and
   `PaperLib.Optimization.isMaxOn_dinkelbachRatio_iff_of_isGreatest`.
3. **Parametric value function**: `PaperLib.Optimization.bddAbove_dinkelbachAux_of_bdd`,
   `PaperLib.Optimization.bddAbove_dinkelbachAux_of_isCompact`,
   `PaperLib.Optimization.exists_isMaxOn_dinkelbachAux_of_isCompact`,
   `PaperLib.Optimization.convexOn_univ_dinkelbachOptVal`,
   `PaperLib.Optimization.dinkelbachOptVal_le_sub_mul_of_le`,
   `PaperLib.Optimization.antitone_dinkelbachOptVal`,
   `PaperLib.Optimization.strictAnti_dinkelbachOptVal_of_pos_inf`,
   `PaperLib.Optimization.sub_mul_le_dinkelbachOptVal_of_le`,
   `PaperLib.Optimization.abs_dinkelbachOptVal_sub_le`,
   `PaperLib.Optimization.continuous_dinkelbachOptVal`, and the sign trichotomy
   (`PaperLib.Optimization.dinkelbachOptVal_eq_zero_of_isGreatest`,
   `PaperLib.Optimization.dinkelbachOptVal_pos_iff`,
   `PaperLib.Optimization.dinkelbachOptVal_neg_iff`,
   `PaperLib.Optimization.dinkelbachOptVal_eq_zero_iff`).
4. **Iterative algorithm & stopping**: `PaperLib.Optimization.dinkelbachStep_le`,
   `PaperLib.Optimization.dinkelbachStep_lt`, `PaperLib.Optimization.monotone_dinkelbach_iterates`,
   `PaperLib.Optimization.dinkelbach_contraction_step`,
   `PaperLib.Optimization.dinkelbach_gap_le_geom`,
   `PaperLib.Optimization.tendsto_dinkelbach_iterates`,
   `PaperLib.Optimization.tendsto_dinkelbach_superlinear`,
   `PaperLib.Optimization.dinkelbach_suboptimality_param_le`, and
   `PaperLib.Optimization.dinkelbach_suboptimality_le`.
5. **Sharpness counterexample**: `PaperLib.Optimization.dinkelbach_neg_denom_counterexample`
   (together with a closed-form concave-over-convex benchmark example).
-/

public section

open Filter Set Topology

namespace PaperLib.Optimization

section CoreDefs
variable {α : Type*}

/-- Dinkelbach parametric auxiliary objective `x ↦ N x - μ * D x` at parameter `μ : ℝ`. -/
noncomputable def dinkelbachAux (N D : α → ℝ) (μ : ℝ) (x : α) : ℝ := N x - μ * D x

theorem dinkelbachAux_def (N D : α → ℝ) (μ : ℝ) :
    dinkelbachAux N D μ = fun x ↦ N x - μ * D x := by rfl

@[simp, grind =] theorem dinkelbachAux_apply (N D : α → ℝ) (μ : ℝ) (x : α) :
    dinkelbachAux N D μ x = N x - μ * D x := by rfl

/-- Dinkelbach parametric optimal value function `F(μ) = sup_{x ∈ S} (N x - μ * D x)`. -/
noncomputable def dinkelbachOptVal (S : Set α) (N D : α → ℝ) (μ : ℝ) : ℝ :=
  sSup ((dinkelbachAux N D μ) '' S)

theorem dinkelbachOptVal_def (S : Set α) (N D : α → ℝ) :
    dinkelbachOptVal S N D = fun μ ↦ sSup ((dinkelbachAux N D μ) '' S) := by rfl

@[simp, grind =] theorem dinkelbachOptVal_apply (S : Set α) (N D : α → ℝ) (μ : ℝ) :
    dinkelbachOptVal S N D μ = sSup ((dinkelbachAux N D μ) '' S) := by rfl

/-- Exact factorization `N x - μ * D x = D x * (N x / D x - μ)` whenever `D x ≠ 0`. -/
theorem dinkelbachAux_eq_mul_sub_dinkelbachRatio {N D : α → ℝ} {μ : ℝ} {x : α} (hD : D x ≠ 0) :
    dinkelbachAux N D μ x = D x * (dinkelbachRatio N D x - μ) := by
  rw [dinkelbachAux_apply, dinkelbachRatio_apply, mul_sub, mul_div_cancel₀ _ hD, mul_comm]

/-- Evaluating `dinkelbachAux` at a point's own ratio `μ = N x / D x` vanishes when `D x ≠ 0`. -/
theorem dinkelbachAux_self_dinkelbachRatio {N D : α → ℝ} {x : α} (hD : D x ≠ 0) :
    dinkelbachAux N D (dinkelbachRatio N D x) x = 0 := by
  rw [dinkelbachAux_eq_mul_sub_dinkelbachRatio hD, sub_self, mul_zero]

/-- For positive denominator `D x`, `N x - μ * D x` is nonpositive iff `N x / D x ≤ μ`. -/
theorem dinkelbachAux_nonpos_iff {N D : α → ℝ} {μ : ℝ} {x : α} (hD : 0 < D x) :
    dinkelbachAux N D μ x ≤ 0 ↔ dinkelbachRatio N D x ≤ μ := by
  rw [dinkelbachAux_eq_mul_sub_dinkelbachRatio hD.ne', ← mul_zero (D x),
    mul_le_mul_iff_of_pos_left hD, sub_nonpos]

/-- For positive denominator `D x`, `N x - μ * D x` is negative iff `N x / D x < μ`. -/
theorem dinkelbachAux_lt_zero_iff {N D : α → ℝ} {μ : ℝ} {x : α} (hD : 0 < D x) :
    dinkelbachAux N D μ x < 0 ↔ dinkelbachRatio N D x < μ := by
  rw [dinkelbachAux_eq_mul_sub_dinkelbachRatio hD.ne', ← mul_zero (D x),
    mul_lt_mul_iff_of_pos_left hD, sub_neg]

/-- For positive denominator `D x`, `N x - μ * D x` is nonnegative iff `μ ≤ N x / D x`. -/
theorem dinkelbachAux_nonneg_iff {N D : α → ℝ} {μ : ℝ} {x : α} (hD : 0 < D x) :
    0 ≤ dinkelbachAux N D μ x ↔ μ ≤ dinkelbachRatio N D x := by
  rw [← not_lt, dinkelbachAux_lt_zero_iff hD, not_lt]

/-- For positive denominator `D x`, `N x - μ * D x` is positive iff `μ < N x / D x`. -/
theorem dinkelbachAux_pos_iff {N D : α → ℝ} {μ : ℝ} {x : α} (hD : 0 < D x) :
    0 < dinkelbachAux N D μ x ↔ μ < dinkelbachRatio N D x := by
  rw [← not_le, dinkelbachAux_nonpos_iff hD, not_le]

/-- For nonzero denominator `D x`, `N x - μ * D x` vanishes iff `N x / D x = μ`. -/
theorem dinkelbachAux_eq_zero_iff {N D : α → ℝ} {μ : ℝ} {x : α} (hD : D x ≠ 0) :
    dinkelbachAux N D μ x = 0 ↔ dinkelbachRatio N D x = μ := by
  rw [dinkelbachAux_eq_mul_sub_dinkelbachRatio hD, mul_eq_zero, or_iff_right hD, sub_eq_zero]

/-- On a convex set `S`, if `N` is concave, `D` is convex, and `μ` is nonnegative, then the
parametric auxiliary objective `dinkelbachAux N D μ` is concave on `S`. -/
theorem concaveOn_dinkelbachAux {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {N D : E → ℝ} {μ : ℝ} (hN : ConcaveOn ℝ S N) (hD : ConvexOn ℝ S D)
    (hμ : 0 ≤ μ) : ConcaveOn ℝ S (dinkelbachAux N D μ) := by
  rw [dinkelbachAux_def]; exact hN.sub (hD.smul hμ)

end CoreDefs

section OptimalityEquivalence
variable {α : Type*}

/-- **Dinkelbach's pointwise optimality equivalence**: under positive `D` on `S`, `xStar ∈ S`
maximizes `N / D` on `S` with optimal ratio `μStar` iff `xStar` maximizes `N - μStar * D` on `S`
with optimal auxiliary value zero. -/
theorem isMaxOn_dinkelbachRatio_iff {S : Set α} {N D : α → ℝ} (hD : ∀ x ∈ S, 0 < D x)
    {xStar : α} (hxStar : xStar ∈ S) {μStar : ℝ} :
    (IsMaxOn (dinkelbachRatio N D) S xStar ∧ dinkelbachRatio N D xStar = μStar) ↔
      (IsMaxOn (dinkelbachAux N D μStar) S xStar ∧ dinkelbachAux N D μStar xStar = 0) := by
  simp only [isMaxOn_iff]; constructor
  · rintro ⟨hmax, hμ⟩
    have hzero := (dinkelbachAux_eq_zero_iff (hD xStar hxStar).ne').mpr hμ
    refine ⟨fun x hx ↦ ?_, hzero⟩
    rw [hzero, dinkelbachAux_nonpos_iff (hD x hx), ← hμ]; exact hmax x hx
  · rintro ⟨hmax, hzero⟩
    have hμ := (dinkelbachAux_eq_zero_iff (hD xStar hxStar).ne').mp hzero
    refine ⟨fun x hx ↦ ?_, hμ⟩
    rw [hμ, ← dinkelbachAux_nonpos_iff (hD x hx), ← hzero]; exact hmax x hx

/-- **Dinkelbach's greatest-value characterization**: `μStar` is the greatest value of
`dinkelbachRatio N D` on `S` iff some `xStar ∈ S` maximizes `dinkelbachAux N D μStar` on `S`
with auxiliary value zero. -/
theorem isGreatest_dinkelbachRatio_image_iff {S : Set α} {N D : α → ℝ}
    (hD : ∀ x ∈ S, 0 < D x) {μStar : ℝ} :
    IsGreatest ((dinkelbachRatio N D) '' S) μStar ↔
      ∃ xStar ∈ S, IsMaxOn (dinkelbachAux N D μStar) S xStar ∧
        dinkelbachAux N D μStar xStar = 0 := by
  constructor
  · rintro ⟨⟨xStar, hxStar, hμ⟩, hup⟩
    have hmax : IsMaxOn (dinkelbachRatio N D) S xStar :=
      isMaxOn_iff.mpr fun x hx ↦ hμ.symm ▸ hup ⟨x, hx, rfl⟩
    exact ⟨xStar, hxStar, (isMaxOn_dinkelbachRatio_iff hD hxStar).mp ⟨hmax, hμ⟩⟩
  · rintro ⟨xStar, hxStar, hAux⟩
    obtain ⟨hmax, hμ⟩ := (isMaxOn_dinkelbachRatio_iff hD hxStar).mpr hAux
    exact ⟨⟨xStar, hxStar, hμ⟩, by rintro _ ⟨x, hx, rfl⟩; exact (hmax hx).trans_eq hμ⟩

/-- **Argmax equivalence at the optimal parameter**: when `μStar` is the greatest ratio on `S`,
a feasible point `x ∈ S` maximizes `dinkelbachRatio N D` on `S` iff it maximizes
`dinkelbachAux N D μStar` on `S`. -/
theorem isMaxOn_dinkelbachRatio_iff_of_isGreatest {S : Set α} {N D : α → ℝ}
    (hD : ∀ x ∈ S, 0 < D x) {μStar : ℝ} (hGreat : IsGreatest ((dinkelbachRatio N D) '' S) μStar)
    {x : α} (hx : x ∈ S) :
    IsMaxOn (dinkelbachRatio N D) S x ↔ IsMaxOn (dinkelbachAux N D μStar) S x := by
  obtain ⟨xStar, hxStar, hAuxMax, hAuxZero⟩ := (isGreatest_dinkelbachRatio_image_iff hD).mp hGreat
  obtain ⟨_, hRatioStar⟩ := (isMaxOn_dinkelbachRatio_iff hD hxStar).mpr ⟨hAuxMax, hAuxZero⟩
  refine ⟨fun hmax ↦ ?_, fun hmax ↦ ?_⟩
  · have heq := le_antisymm (hGreat.2 ⟨x, hx, rfl⟩) (hRatioStar ▸ hmax hxStar)
    exact ((isMaxOn_dinkelbachRatio_iff hD hx).mp ⟨hmax, heq⟩).1
  · have heq := le_antisymm (hAuxZero ▸ hAuxMax hx) (hAuxZero ▸ hmax hxStar)
    exact ((isMaxOn_dinkelbachRatio_iff hD hx).mpr ⟨hmax, heq⟩).1

end OptimalityEquivalence

section ParametricValueFunction
variable {α : Type*}

/-- If `N` is bounded above on `S` and `D` is bounded both below and above on `S`, then
`(dinkelbachAux N D μ) '' S` is bounded above for every `μ : ℝ`. -/
theorem bddAbove_dinkelbachAux_of_bdd {S : Set α} {N D : α → ℝ}
    (hN : BddAbove (N '' S)) (hD_low : BddBelow (D '' S)) (hD_up : BddAbove (D '' S))
    (μ : ℝ) : BddAbove ((dinkelbachAux N D μ) '' S) := by
  rcases hN, hD_low, hD_up with ⟨⟨nMax, hnMax⟩, ⟨dMin, hdMin⟩, ⟨dMax, hdMax⟩⟩
  rcases le_or_gt 0 μ with hμ | hμ
  · refine ⟨nMax - μ * dMin, ?_⟩; rintro _ ⟨x, hx, rfl⟩; rw [dinkelbachAux_apply]
    linarith [hnMax ⟨x, hx, rfl⟩, mul_le_mul_of_nonneg_left (hdMin ⟨x, hx, rfl⟩) hμ]
  · refine ⟨nMax - μ * dMax, ?_⟩; rintro _ ⟨x, hx, rfl⟩; rw [dinkelbachAux_apply]
    nlinarith [hnMax ⟨x, hx, rfl⟩, hdMax ⟨x, hx, rfl⟩]

/-- On a compact set `S` with continuous `N` and `D`, `(dinkelbachAux N D μ) '' S` is bounded
above for every `μ : ℝ`. -/
theorem bddAbove_dinkelbachAux_of_isCompact [TopologicalSpace α] {S : Set α}
    (hS : IsCompact S) {N D : α → ℝ} (hN : ContinuousOn N S) (hD : ContinuousOn D S)
    (μ : ℝ) : BddAbove ((dinkelbachAux N D μ) '' S) := by
  rw [dinkelbachAux_def]; exact hS.bddAbove_image (hN.sub (continuousOn_const.mul hD))

/-- On a nonempty compact set `S` with continuous `N` and `D`, every parametric subproblem
`dinkelbachAux N D μ` attains a global maximizer on `S`. -/
theorem exists_isMaxOn_dinkelbachAux_of_isCompact [TopologicalSpace α] {S : Set α}
    (hS : IsCompact S) (hne : S.Nonempty) {N D : α → ℝ}
    (hN : ContinuousOn N S) (hD : ContinuousOn D S) (μ : ℝ) :
    ∃ xStar ∈ S, IsMaxOn (dinkelbachAux N D μ) S xStar := by
  rw [dinkelbachAux_def]; exact hS.exists_isMaxOn hne (hN.sub (continuousOn_const.mul hD))

/-- Pointwise supremum of affine functions: `dinkelbachOptVal S N D` is convex on `Set.univ`. -/
theorem convexOn_univ_dinkelbachOptVal {S : Set α} (hne : S.Nonempty) {N D : α → ℝ}
    (hbdd : ∀ μ, BddAbove ((dinkelbachAux N D μ) '' S)) :
    ConvexOn ℝ Set.univ (dinkelbachOptVal S N D) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, dinkelbachOptVal_apply]
  refine csSup_le (hne.image _) ?_; rintro _ ⟨x, hx, rfl⟩
  have hid : dinkelbachAux N D (a * μ₁ + b * μ₂) x =
      a * dinkelbachAux N D μ₁ x + b * dinkelbachAux N D μ₂ x := by
    simp only [dinkelbachAux_apply]; linear_combination -N x * hab
  rw [hid]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup (hbdd μ₁) ⟨x, hx, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd μ₂) ⟨x, hx, rfl⟩) hb)

/-- Upper difference bound: if `dMin ≤ D x` on `S` and `μ₁ ≤ μ₂`, then
`F(μ₂) ≤ F(μ₁) - (μ₂ - μ₁) * dMin`. -/
theorem dinkelbachOptVal_le_sub_mul_of_le {S : Set α} (hne : S.Nonempty) {N D : α → ℝ}
    {μ₁ μ₂ dMin : ℝ} (hbdd : BddAbove ((dinkelbachAux N D μ₁) '' S))
    (hdMin : ∀ x ∈ S, dMin ≤ D x) (hμ : μ₁ ≤ μ₂) :
    dinkelbachOptVal S N D μ₂ ≤ dinkelbachOptVal S N D μ₁ - (μ₂ - μ₁) * dMin := by
  rw [dinkelbachOptVal_apply, dinkelbachOptVal_apply]
  refine csSup_le (hne.image _) ?_; rintro _ ⟨x, hx, rfl⟩
  have h1 := le_csSup hbdd ⟨x, hx, rfl⟩
  have hmul := mul_le_mul_of_nonneg_left (hdMin x hx) (sub_nonneg.mpr hμ)
  simp only [dinkelbachAux_apply] at h1 ⊢; linarith

/-- When `D` is nonnegative on `S`, `dinkelbachOptVal S N D` is antitone. -/
theorem antitone_dinkelbachOptVal {S : Set α} (hne : S.Nonempty) {N D : α → ℝ}
    (hbdd : ∀ μ, BddAbove ((dinkelbachAux N D μ) '' S)) (hD : ∀ x ∈ S, 0 ≤ D x) :
    Antitone (dinkelbachOptVal S N D) := fun _ _ hμ ↦ by
  linarith [dinkelbachOptVal_le_sub_mul_of_le hne (hbdd _) hD hμ]

/-- When `D` has a positive lower bound on `S`, `dinkelbachOptVal S N D` is strictly antitone. -/
theorem strictAnti_dinkelbachOptVal_of_pos_inf {S : Set α} (hne : S.Nonempty) {N D : α → ℝ}
    (hbdd : ∀ μ, BddAbove ((dinkelbachAux N D μ) '' S))
    (hd : ∃ dMin > 0, ∀ x ∈ S, dMin ≤ D x) :
    StrictAnti (dinkelbachOptVal S N D) := by
  rcases hd with ⟨dMin, hdMin_pos, hdMin⟩
  exact fun μ₁ μ₂ hμ ↦ by
    linarith [dinkelbachOptVal_le_sub_mul_of_le hne (hbdd μ₁) hdMin hμ.le,
      mul_pos (sub_pos.mpr hμ) hdMin_pos]

/-- Lower difference bound: if `D x ≤ dMax` on `S` and `μ₁ ≤ μ₂`, then
`F(μ₁) - (μ₂ - μ₁) * dMax ≤ F(μ₂)`. -/
theorem sub_mul_le_dinkelbachOptVal_of_le {S : Set α} (hne : S.Nonempty) {N D : α → ℝ}
    {μ₁ μ₂ dMax : ℝ} (hbdd : BddAbove ((dinkelbachAux N D μ₂) '' S))
    (hdMax : ∀ x ∈ S, D x ≤ dMax) (hμ : μ₁ ≤ μ₂) :
    dinkelbachOptVal S N D μ₁ - (μ₂ - μ₁) * dMax ≤ dinkelbachOptVal S N D μ₂ := by
  rw [sub_le_iff_le_add, dinkelbachOptVal_apply, dinkelbachOptVal_apply]
  refine csSup_le (hne.image _) ?_; rintro _ ⟨x, hx, rfl⟩
  have h2 := le_csSup hbdd ⟨x, hx, rfl⟩
  have hmul := mul_le_mul_of_nonneg_left (hdMax x hx) (sub_nonneg.mpr hμ)
  simp only [dinkelbachAux_apply] at h2 ⊢; linarith

/-- Global Lipschitz bound `|F(μ₁) - F(μ₂)| ≤ dMax * |μ₁ - μ₂|` when `0 ≤ D x ≤ dMax` on `S`. -/
theorem abs_dinkelbachOptVal_sub_le {S : Set α} (hne : S.Nonempty) {N D : α → ℝ}
    (hbdd : ∀ μ, BddAbove ((dinkelbachAux N D μ) '' S)) (hD0 : ∀ x ∈ S, 0 ≤ D x)
    {dMax : ℝ} (hdMax : ∀ x ∈ S, D x ≤ dMax) (μ₁ μ₂ : ℝ) :
    |dinkelbachOptVal S N D μ₁ - dinkelbachOptVal S N D μ₂| ≤ dMax * |μ₁ - μ₂| := by
  rcases le_total μ₁ μ₂ with hμ | hμ
  · have hup := antitone_dinkelbachOptVal hne hbdd hD0 hμ
    have hlow := sub_mul_le_dinkelbachOptVal_of_le hne (hbdd μ₂) hdMax hμ
    rw [abs_of_nonpos (sub_nonpos.mpr hμ)]; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have hup := antitone_dinkelbachOptVal hne hbdd hD0 hμ
    have hlow := sub_mul_le_dinkelbachOptVal_of_le hne (hbdd μ₁) hdMax hμ
    rw [abs_of_nonneg (sub_nonneg.mpr hμ)]; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Continuity of `dinkelbachOptVal S N D` when `D` is nonnegative and bounded above on `S`. -/
theorem continuous_dinkelbachOptVal {S : Set α} (hne : S.Nonempty) {N D : α → ℝ}
    (hbdd : ∀ μ, BddAbove ((dinkelbachAux N D μ) '' S)) (hD0 : ∀ x ∈ S, 0 ≤ D x)
    (hdMax : BddAbove (D '' S)) :
    Continuous (dinkelbachOptVal S N D) := by
  rcases hdMax, hne with ⟨⟨dMax, hdMax⟩, ⟨x₀, hx₀⟩⟩
  have hdMax_ub : ∀ x ∈ S, D x ≤ dMax := fun x hx ↦ hdMax ⟨x, hx, rfl⟩
  have hdMax0 : 0 ≤ dMax := (hD0 x₀ hx₀).trans (hdMax_ub x₀ hx₀)
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal dMax) fun μ₁ μ₂ ↦ ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal dMax hdMax0]
  exact abs_dinkelbachOptVal_sub_le ⟨x₀, hx₀⟩ hbdd hD0 hdMax_ub μ₁ μ₂

/-- At the optimal ratio `μStar`, the Dinkelbach value function vanishes. -/
theorem dinkelbachOptVal_eq_zero_of_isGreatest {S : Set α} {N D : α → ℝ}
    (hD : ∀ x ∈ S, 0 < D x) {μStar : ℝ}
    (hGreat : IsGreatest ((dinkelbachRatio N D) '' S) μStar) :
    dinkelbachOptVal S N D μStar = 0 := by
  obtain ⟨xStar, hxStar, hmax, hzero⟩ := (isGreatest_dinkelbachRatio_image_iff hD).mp hGreat
  have hGreatAux : IsGreatest ((dinkelbachAux N D μStar) '' S) 0 :=
    ⟨⟨xStar, hxStar, hzero⟩, by rintro _ ⟨x, hx, rfl⟩; exact hzero ▸ hmax hx⟩
  rw [dinkelbachOptVal_apply]; exact hGreatAux.csSup_eq

/-- Positive-value regime of the sign trichotomy: `F(μ) > 0` iff `μ < μStar`. -/
theorem dinkelbachOptVal_pos_iff {S : Set α} {N D : α → ℝ} {μ μStar : ℝ}
    (hbdd : BddAbove ((dinkelbachAux N D μ) '' S)) (hD : ∀ x ∈ S, 0 < D x)
    (hGreat : IsGreatest ((dinkelbachRatio N D) '' S) μStar) :
    0 < dinkelbachOptVal S N D μ ↔ μ < μStar := by
  rcases hGreat.1 with ⟨xStar, hxStar, hRatioStar⟩
  constructor
  · intro hpos; by_contra! hle
    have hne : ((dinkelbachAux N D μ) '' S).Nonempty := ⟨_, ⟨xStar, hxStar, rfl⟩⟩
    have hle0 : dinkelbachOptVal S N D μ ≤ 0 := csSup_le hne <| by
      rintro _ ⟨x, hx, rfl⟩
      exact (dinkelbachAux_nonpos_iff (hD x hx)).mpr ((hGreat.2 ⟨x, hx, rfl⟩).trans hle)
    linarith
  · intro hlt
    have hxPos : 0 < dinkelbachAux N D μ xStar :=
      (dinkelbachAux_pos_iff (hD xStar hxStar)).mpr (hRatioStar.symm ▸ hlt)
    exact hxPos.trans_le (le_csSup hbdd ⟨xStar, hxStar, rfl⟩)

/-- Negative-value regime of the sign trichotomy under `0 < dMin ≤ D x`: `F(μ) < 0` iff
`μStar < μ`. -/
theorem dinkelbachOptVal_neg_iff {S : Set α} {N D : α → ℝ} {μ μStar dMin : ℝ}
    (hbdd : BddAbove ((dinkelbachAux N D μ) '' S)) (hdMin : 0 < dMin)
    (hD : ∀ x ∈ S, dMin ≤ D x) (hGreat : IsGreatest ((dinkelbachRatio N D) '' S) μStar) :
    dinkelbachOptVal S N D μ < 0 ↔ μStar < μ := by
  have hDpos : ∀ x ∈ S, 0 < D x := fun x hx ↦ hdMin.trans_le (hD x hx)
  rcases hGreat.1 with ⟨xStar, hxStar, hRatioStar⟩
  constructor
  · intro hneg; by_contra! hle; rw [dinkelbachOptVal_apply] at hneg
    have hxNonneg : 0 ≤ dinkelbachAux N D μ xStar :=
      (dinkelbachAux_nonneg_iff (hDpos xStar hxStar)).mpr (hRatioStar.symm ▸ hle)
    linarith [hxNonneg.trans (le_csSup hbdd ⟨xStar, hxStar, rfl⟩)]
  · intro hlt
    have hne : ((dinkelbachAux N D μ) '' S).Nonempty := ⟨_, ⟨xStar, hxStar, rfl⟩⟩
    have hsup : dinkelbachOptVal S N D μ ≤ dMin * (μStar - μ) := csSup_le hne <| by
      rintro _ ⟨x, hx, rfl⟩
      rw [dinkelbachAux_eq_mul_sub_dinkelbachRatio (hDpos x hx).ne']
      have h1 := mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hGreat.2 ⟨x, hx, rfl⟩) μ) (hDpos x hx).le
      exact h1.trans (mul_le_mul_of_nonpos_right (hD x hx) (sub_nonpos.mpr hlt.le))
    exact hsup.trans_lt (mul_neg_of_pos_of_neg hdMin (sub_neg.mpr hlt))

/-- Root uniqueness in the sign trichotomy under `0 < dMin ≤ D x`: `F(μ) = 0` iff `μ = μStar`. -/
theorem dinkelbachOptVal_eq_zero_iff {S : Set α} {N D : α → ℝ} {μ μStar dMin : ℝ}
    (hbdd : BddAbove ((dinkelbachAux N D μ) '' S)) (hdMin : 0 < dMin)
    (hD : ∀ x ∈ S, dMin ≤ D x) (hGreat : IsGreatest ((dinkelbachRatio N D) '' S) μStar) :
    dinkelbachOptVal S N D μ = 0 ↔ μ = μStar := by
  have hDpos : ∀ x ∈ S, 0 < D x := fun x hx ↦ hdMin.trans_le (hD x hx)
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ dinkelbachOptVal_eq_zero_of_isGreatest hDpos hGreat⟩
  have hnp : ¬ μ < μStar := fun h ↦ by
    linarith [(dinkelbachOptVal_pos_iff hbdd hDpos hGreat).mpr h]
  have hnn : ¬ μStar < μ := fun h ↦ by
    linarith [(dinkelbachOptVal_neg_iff hbdd hdMin hD hGreat).mpr h]
  exact le_antisymm (not_lt.mp hnn) (not_lt.mp hnp)

end ParametricValueFunction

section IterativeAlgorithm
variable {α : Type*}

/-- Single-step ratio improvement: if `D x` is positive, `μNext = N x / D x`, and
`dinkelbachAux N D μ x` is nonnegative, then `μ ≤ μNext`. -/
theorem dinkelbachStep_le {N D : α → ℝ} {μ μNext : ℝ} {x : α} (hD : 0 < D x)
    (hNext : μNext = dinkelbachRatio N D x) (hAux : 0 ≤ dinkelbachAux N D μ x) : μ ≤ μNext :=
  hNext ▸ (dinkelbachAux_nonneg_iff hD).mp hAux

/-- Strict single-step ratio improvement: if `D x` is positive, `μNext = N x / D x`, and
`dinkelbachAux N D μ x` is positive, then `μ < μNext`. -/
theorem dinkelbachStep_lt {N D : α → ℝ} {μ μNext : ℝ} {x : α} (hD : 0 < D x)
    (hNext : μNext = dinkelbachRatio N D x) (hAux : 0 < dinkelbachAux N D μ x) : μ < μNext :=
  hNext ▸ (dinkelbachAux_pos_iff hD).mp hAux

/-- **Monotone ratio ascent of Dinkelbach iterates** (including approximate improving inner
steps): if `μ (l + 1) = dinkelbachRatio N D (x l)`, `dinkelbachAux N D (μ 0) (x 0)` is
nonnegative, and each step improves the current auxiliary objective over the previous iterate,
then `μ` is monotone. -/
theorem monotone_dinkelbach_iterates {S : Set α} {N D : α → ℝ} (hD : ∀ y ∈ S, 0 < D y)
    {x : ℕ → α} {μ : ℕ → ℝ} (hx : ∀ l, x l ∈ S)
    (hμ : ∀ l, μ (l + 1) = dinkelbachRatio N D (x l))
    (h0 : 0 ≤ dinkelbachAux N D (μ 0) (x 0))
    (hImp : ∀ l,
      dinkelbachAux N D (μ (l + 1)) (x l) ≤ dinkelbachAux N D (μ (l + 1)) (x (l + 1))) :
    Monotone μ := monotone_nat_of_le_succ fun l ↦ by
  cases l with
  | zero => exact dinkelbachStep_le (hD (x 0) (hx 0)) (hμ 0) h0
  | succ k =>
      have hZero : dinkelbachAux N D (μ (k + 1)) (x k) = 0 :=
        hμ k ▸ dinkelbachAux_self_dinkelbachRatio (hD (x k) (hx k)).ne'
      exact dinkelbachStep_le (hD (x (k + 1)) (hx (k + 1))) (hμ (k + 1)) (hZero ▸ hImp k)

/-- **Exact single-step Dinkelbach contraction**: if `x` maximizes `dinkelbachAux N D μ` on `S`,
`μNext = dinkelbachRatio N D x`, and `xStar ∈ S` has ratio `μStar = dinkelbachRatio N D xStar`,
then `μStar - μNext ≤ (1 - D xStar / D x) * (μStar - μ)`. -/
theorem dinkelbach_contraction_step {S : Set α} {N D : α → ℝ} {μ μNext μStar : ℝ}
    {x xStar : α} (hxStar : xStar ∈ S) (hμStar : dinkelbachRatio N D xStar = μStar)
    (hDx : 0 < D x) (hDxStar : D xStar ≠ 0) (hmax : IsMaxOn (dinkelbachAux N D μ) S x)
    (hNext : μNext = dinkelbachRatio N D x) :
    μStar - μNext ≤ (1 - D xStar / D x) * (μStar - μ) := by
  have hle : dinkelbachAux N D μ xStar ≤ dinkelbachAux N D μ x := hmax hxStar
  rw [dinkelbachAux_eq_mul_sub_dinkelbachRatio hDxStar, hμStar,
    dinkelbachAux_eq_mul_sub_dinkelbachRatio hDx.ne', ← hNext] at hle
  have hdiv : D xStar / D x * (μStar - μ) ≤ μNext - μ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hDx, mul_comm (μNext - μ)]; exact hle
  linarith

/-- **Geometric error bound for exact Dinkelbach iterates**: under `0 < dMin ≤ D y ≤ dMax` on
`S` and `μ 0 ≤ μStar`, every iterate satisfies `0 ≤ μStar - μ l` and
`μStar - μ l ≤ (1 - dMin / dMax) ^ l * (μStar - μ 0)`. -/
theorem dinkelbach_gap_le_geom {S : Set α} {N D : α → ℝ} {dMin dMax μStar : ℝ}
    (hdMin : 0 < dMin) (hD_low : ∀ y ∈ S, dMin ≤ D y) (hD_up : ∀ y ∈ S, D y ≤ dMax)
    {xStar : α} (hxStar : xStar ∈ S) (hRatioMax : IsMaxOn (dinkelbachRatio N D) S xStar)
    (hμStar : dinkelbachRatio N D xStar = μStar)
    {x : ℕ → α} {μ : ℕ → ℝ} (hx : ∀ l, x l ∈ S)
    (hμ : ∀ l, μ (l + 1) = dinkelbachRatio N D (x l))
    (hmax : ∀ l, IsMaxOn (dinkelbachAux N D (μ l)) S (x l))
    (hμ0 : μ 0 ≤ μStar) (l : ℕ) :
    0 ≤ μStar - μ l ∧ μStar - μ l ≤ (1 - dMin / dMax) ^ l * (μStar - μ 0) := by
  have hGap0 : ∀ k, 0 ≤ μStar - μ k := fun k ↦ by
    cases k with
    | zero => exact sub_nonneg.mpr hμ0
    | succ m => exact sub_nonneg.mpr (hμ m ▸ hμStar ▸ hRatioMax (hx m))
  refine ⟨hGap0 l, ?_⟩
  induction l with
  | zero => simp
  | succ k ih =>
      have hDxStar : 0 < D xStar := hdMin.trans_le (hD_low xStar hxStar)
      have hDxk : 0 < D (x k) := hdMin.trans_le (hD_low (x k) (hx k))
      have hdMax : 0 < dMax := hDxStar.trans_le (hD_up xStar hxStar)
      have hStep := dinkelbach_contraction_step hxStar hμStar hDxk hDxStar.ne' (hmax k) (hμ k)
      have hFrac : dMin / dMax ≤ D xStar / D (x k) :=
        (div_le_div_of_nonneg_right (hD_low xStar hxStar) hdMax.le).trans
          (div_le_div_of_nonneg_left hDxStar.le hDxk (hD_up (x k) (hx k)))
      have hRate0 : 0 ≤ 1 - dMin / dMax := by
        linarith [(div_le_one hdMax).mpr ((hD_low xStar hxStar).trans (hD_up xStar hxStar))]
      calc
        μStar - μ (k + 1) ≤ (1 - dMin / dMax) * (μStar - μ k) :=
          hStep.trans (mul_le_mul_of_nonneg_right (by linarith) (hGap0 k))
        _ ≤ (1 - dMin / dMax) * ((1 - dMin / dMax) ^ k * (μStar - μ 0)) :=
          mul_le_mul_of_nonneg_left ih hRate0
        _ = (1 - dMin / dMax) ^ (k + 1) * (μStar - μ 0) := by rw [pow_succ', mul_assoc]

/-- **Convergence of exact Dinkelbach iterates**: under `0 < dMin ≤ D y ≤ dMax` on `S` and
`μ 0 ≤ μStar`, the ratio sequence `μ` converges to `μStar`. -/
theorem tendsto_dinkelbach_iterates {S : Set α} {N D : α → ℝ} {dMin dMax μStar : ℝ}
    (hdMin : 0 < dMin) (hD_low : ∀ y ∈ S, dMin ≤ D y) (hD_up : ∀ y ∈ S, D y ≤ dMax)
    {xStar : α} (hxStar : xStar ∈ S) (hRatioMax : IsMaxOn (dinkelbachRatio N D) S xStar)
    (hμStar : dinkelbachRatio N D xStar = μStar)
    {x : ℕ → α} {μ : ℕ → ℝ} (hx : ∀ l, x l ∈ S)
    (hμ : ∀ l, μ (l + 1) = dinkelbachRatio N D (x l))
    (hmax : ∀ l, IsMaxOn (dinkelbachAux N D (μ l)) S (x l))
    (hμ0 : μ 0 ≤ μStar) :
    Tendsto μ atTop (𝓝 μStar) := by
  have hdMax : 0 < dMax := (hdMin.trans_le (hD_low xStar hxStar)).trans_le (hD_up xStar hxStar)
  have hRate0 : 0 ≤ 1 - dMin / dMax := by
    linarith [(div_le_one hdMax).mpr ((hD_low xStar hxStar).trans (hD_up xStar hxStar))]
  have hRate1 : 1 - dMin / dMax < 1 := sub_lt_self 1 (div_pos hdMin hdMax)
  have hGeom : Tendsto (fun l : ℕ ↦ (1 - dMin / dMax) ^ l * (μStar - μ 0)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hRate0 hRate1).mul_const (μStar - μ 0)
  have hBnd := fun l ↦ dinkelbach_gap_le_geom hdMin hD_low hD_up hxStar hRatioMax hμStar
    hx hμ hmax hμ0 l
  have hGap : Tendsto (fun l ↦ μStar - μ l) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGeom
      (fun l ↦ (hBnd l).1) (fun l ↦ (hBnd l).2)
  simpa [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := μStar)).sub hGap

/-- **Superlinear error-ratio decay**: if `D (x l)` converges to `D xStar` and `μ l < μStar` for
every iterate, then `(μStar - μ (l + 1)) / (μStar - μ l)` converges to zero. -/
theorem tendsto_dinkelbach_superlinear {S : Set α} {N D : α → ℝ} {μStar : ℝ}
    (hD : ∀ y ∈ S, 0 < D y) {xStar : α} (hxStar : xStar ∈ S)
    (hRatioMax : IsMaxOn (dinkelbachRatio N D) S xStar)
    (hμStar : dinkelbachRatio N D xStar = μStar)
    {x : ℕ → α} {μ : ℕ → ℝ} (hx : ∀ l, x l ∈ S)
    (hμ : ∀ l, μ (l + 1) = dinkelbachRatio N D (x l))
    (hmax : ∀ l, IsMaxOn (dinkelbachAux N D (μ l)) S (x l))
    (hStrict : ∀ l, μ l < μStar)
    (hDconv : Tendsto (fun l ↦ D (x l)) atTop (𝓝 (D xStar))) :
    Tendsto (fun l ↦ (μStar - μ (l + 1)) / (μStar - μ l)) atTop (𝓝 0) := by
  have hDxStar : D xStar ≠ 0 := (hD xStar hxStar).ne'
  have hUpper : Tendsto (fun l ↦ 1 - D xStar / D (x l)) atTop (𝓝 0) := by
    have hDiv := (tendsto_const_nhds (x := D xStar)).div hDconv hDxStar
    rw [div_self hDxStar] at hDiv
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hDiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper ?_ ?_
  · exact fun l ↦ div_nonneg (sub_nonneg.mpr (hμ l ▸ hμStar ▸ hRatioMax (hx l)))
      (sub_pos.mpr (hStrict l)).le
  · exact fun l ↦ (div_le_iff₀ (sub_pos.mpr (hStrict l))).mpr
      (dinkelbach_contraction_step hxStar hμStar (hD (x l) (hx l)) hDxStar (hmax l) (hμ l))

/-- **Parametric `ε`-residual suboptimality bound**: if `dinkelbachAux N D μ y ≤ ε` on `S` with
nonnegative `ε` and `0 < dMin ≤ D y` on `S`, then `dinkelbachRatio N D y - μ ≤ ε / dMin` for
every `y ∈ S`. -/
theorem dinkelbach_suboptimality_param_le {S : Set α} {N D : α → ℝ} {μ ε dMin : ℝ}
    (hε : 0 ≤ ε) (hdMin : 0 < dMin) (hD : ∀ y ∈ S, dMin ≤ D y)
    (hRes : ∀ y ∈ S, dinkelbachAux N D μ y ≤ ε) {y : α} (hy : y ∈ S) :
    dinkelbachRatio N D y - μ ≤ ε / dMin := by
  have hDy : 0 < D y := hdMin.trans_le (hD y hy)
  have hAux := hRes y hy
  rw [dinkelbachAux_eq_mul_sub_dinkelbachRatio hDy.ne', mul_comm] at hAux
  exact ((le_div_iff₀ hDy).mpr hAux).trans (div_le_div_of_nonneg_left hε hdMin (hD y hy))

/-- **Iterate `ε`-stopping suboptimality bound**: if `xHat ∈ S` satisfies
`0 ≤ dinkelbachAux N D μ xHat`, every `y ∈ S` satisfies `dinkelbachAux N D μ y ≤ ε`, and
`0 < dMin ≤ D y` on `S`, then `dinkelbachRatio N D y - dinkelbachRatio N D xHat ≤ ε / dMin` for
every `y ∈ S`. -/
theorem dinkelbach_suboptimality_le {S : Set α} {N D : α → ℝ} {μ ε dMin : ℝ}
    {xHat : α} (hxHat : xHat ∈ S) (hImprove : 0 ≤ dinkelbachAux N D μ xHat)
    (hdMin : 0 < dMin) (hD : ∀ y ∈ S, dMin ≤ D y)
    (hRes : ∀ y ∈ S, dinkelbachAux N D μ y ≤ ε) {y : α} (hy : y ∈ S) :
    dinkelbachRatio N D y - dinkelbachRatio N D xHat ≤ ε / dMin := by
  have hParam := dinkelbach_suboptimality_param_le
    (hImprove.trans (hRes xHat hxHat)) hdMin hD hRes hy
  linarith [(dinkelbachAux_nonneg_iff (hdMin.trans_le (hD xHat hxHat))).mp hImprove]

end IterativeAlgorithm

section Witnesses

-- **Closed-form concave-over-convex fractional benchmark**: for `N x = 2 * x - x ^ 2 / 2` and
-- `D x = 1 + x` on `S = Set.Icc 0 3`, the optimal point is the interior irrational maximizer
-- `xStar = √5 - 1` with optimal ratio `μStar = 3 - √5`, `dinkelbachAux N D μStar` is concave on
-- `S`, `dinkelbachOptVal S N D μStar` vanishes, and one exact Dinkelbach step from `x₀ = 0` moves
-- to `x₁ = 2` with strict ratio ascent.
example :
    let S : Set ℝ := Set.Icc 0 3
    let N : ℝ → ℝ := fun x ↦ 2 * x - x ^ 2 / 2
    let D : ℝ → ℝ := fun x ↦ 1 + x
    let xStar : ℝ := Real.sqrt 5 - 1
    let μStar : ℝ := 3 - Real.sqrt 5
    ConcaveOn ℝ S (dinkelbachAux N D μStar) ∧ xStar ∈ S ∧
      IsGreatest ((dinkelbachRatio N D) '' S) μStar ∧
      IsMaxOn (dinkelbachRatio N D) S xStar ∧ dinkelbachOptVal S N D μStar = 0 ∧
      (IsMaxOn (dinkelbachAux N D (dinkelbachRatio N D 0)) S 2 ∧
        dinkelbachRatio N D 0 < dinkelbachRatio N D 2 ∧
        dinkelbachRatio N D 2 < μStar) := by
  dsimp only
  have hSqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hSqrt5_gt2 : 2 < Real.sqrt 5 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hSqrt5_lt73 : Real.sqrt 5 < 7 / 3 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hxStar_mem : Real.sqrt 5 - 1 ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have hDpos : ∀ x ∈ Set.Icc (0 : ℝ) 3, 0 < 1 + x := fun x hx ↦ by linarith [hx.1]
  have hConcN : ConcaveOn ℝ (Set.Icc (0 : ℝ) 3) (fun x ↦ 2 * x - x ^ 2 / 2) := by
    refine ⟨convex_Icc 0 3, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    have hdiff : (2 * (a * x + b * y) - (a * x + b * y) ^ 2 / 2) -
        (a * (2 * x - x ^ 2 / 2) + b * (2 * y - y ^ 2 / 2)) = a * b * (x - y) ^ 2 / 2 := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq; ring
    linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity]
  have hConvD : ConvexOn ℝ (Set.Icc (0 : ℝ) 3) (fun x ↦ 1 + x) :=
    ⟨convex_Icc 0 3, fun x _ y _ a b _ _ hab ↦ by simp only [smul_eq_mul]; linarith⟩
  have hSqId : ∀ x : ℝ,
      dinkelbachAux (fun y ↦ 2 * y - y ^ 2 / 2) (fun y ↦ 1 + y) (3 - Real.sqrt 5) x =
        -(1 / 2 : ℝ) * (x - (Real.sqrt 5 - 1)) ^ 2 := fun x ↦ by
    rw [dinkelbachAux_apply]; linear_combination (1 / 2 : ℝ) * hSqrt5_sq
  have hAuxZero : dinkelbachAux (fun y ↦ 2 * y - y ^ 2 / 2) (fun y ↦ 1 + y)
      (3 - Real.sqrt 5) (Real.sqrt 5 - 1) = 0 := by rw [hSqId]; ring
  have hAuxMax : IsMaxOn
      (dinkelbachAux (fun y ↦ 2 * y - y ^ 2 / 2) (fun y ↦ 1 + y) (3 - Real.sqrt 5))
      (Set.Icc (0 : ℝ) 3) (Real.sqrt 5 - 1) := isMaxOn_iff.mpr fun x _ ↦ by
    rw [hSqId x, hAuxZero]; nlinarith [sq_nonneg (x - (Real.sqrt 5 - 1))]
  have hGreat : IsGreatest
      ((dinkelbachRatio (fun y ↦ 2 * y - y ^ 2 / 2) (fun y ↦ 1 + y)) '' Set.Icc 0 3)
      (3 - Real.sqrt 5) :=
    (isGreatest_dinkelbachRatio_image_iff hDpos).mpr
      ⟨Real.sqrt 5 - 1, hxStar_mem, hAuxMax, hAuxZero⟩
  have hStepMax : IsMaxOn
      (dinkelbachAux (fun y ↦ 2 * y - y ^ 2 / 2) (fun y ↦ 1 + y)
        (dinkelbachRatio (fun y ↦ 2 * y - y ^ 2 / 2) (fun y ↦ 1 + y) 0))
      (Set.Icc (0 : ℝ) 3) 2 := isMaxOn_iff.mpr fun x _ ↦ by
    simp only [dinkelbachRatio_apply, dinkelbachAux_apply]
    have h0 : (2 * (0 : ℝ) - 0 ^ 2 / 2) / (1 + 0) = 0 := by norm_num
    rw [h0]; nlinarith [sq_nonneg (x - 2)]
  refine ⟨concaveOn_dinkelbachAux hConcN hConvD (by linarith), hxStar_mem, hGreat,
    ((isMaxOn_dinkelbachRatio_iff hDpos hxStar_mem).mpr ⟨hAuxMax, hAuxZero⟩).1,
    dinkelbachOptVal_eq_zero_of_isGreatest hDpos hGreat, hStepMax,
    by simp only [dinkelbachRatio_apply]; norm_num,
    by simp only [dinkelbachRatio_apply]; linarith⟩

/-- **Sharpness of strict denominator positivity**: on `S = Set.Icc (-2) (-1)` with constant
positive numerator and negative denominator `D x = x`, the denominator is everywhere nonzero and
`xStar = -2` maximizes `N x / D x` on `S`, yet `xStar` fails to maximize `dinkelbachAux N D μStar`
on `S` and `dinkelbachOptVal S N D μStar` is strictly positive. -/
theorem dinkelbach_neg_denom_counterexample :
    let S : Set ℝ := Set.Icc (-2) (-1)
    let N : ℝ → ℝ := fun _ ↦ 1
    let D : ℝ → ℝ := fun x ↦ x
    (∀ x ∈ S, D x ≠ 0) ∧ IsMaxOn (dinkelbachRatio N D) S (-2) ∧
      dinkelbachRatio N D (-2) = -1 / 2 ∧ ¬ IsMaxOn (dinkelbachAux N D (-1 / 2)) S (-2) ∧
      dinkelbachOptVal S N D (-1 / 2) = 1 / 2 := by
  dsimp only
  refine ⟨fun x hx ↦ by linarith [hx.2], isMaxOn_iff.mpr fun x hx ↦ ?_,
    by simp only [dinkelbachRatio_apply]; norm_num, ?_, ?_⟩
  · simp only [dinkelbachRatio_apply]
    have hle : (1 : ℝ) / 2 ≤ 1 / (-x) :=
      one_div_le_one_div_of_le (by linarith [hx.2]) (by linarith [hx.1])
    linarith [show (1 : ℝ) / x = -(1 / (-x)) by ring]
  · intro hmax
    have hle := isMaxOn_iff.mp hmax (-1) ⟨by norm_num, by norm_num⟩
    simp only [dinkelbachAux_apply] at hle; norm_num at hle
  · have hGreatAux : IsGreatest
        ((dinkelbachAux (fun _ ↦ 1) (fun x ↦ x) (-1 / 2)) '' Set.Icc (-2) (-1)) (1 / 2) :=
      ⟨⟨-1, ⟨by norm_num, by norm_num⟩, by simp only [dinkelbachAux_apply]; norm_num⟩,
        by rintro _ ⟨x, hx, rfl⟩; simp only [dinkelbachAux_apply]; linarith [hx.2]⟩
    rw [dinkelbachOptVal_apply]; exact hGreatAux.csSup_eq

end Witnesses

end PaperLib.Optimization
