/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Trigonometric Control Regularization and Secant Barrier Penalties

This module develops the analytical and variational foundations of the unified trigonometrization
method for continuous-time optimal control problems with box-constrained scalar controls
`v ∈ [uMin, uMax]` and normalized strict interior state constraints `|g(x)| < 1`, directly on
canonical `Mathlib` real and Hilbert-space carriers under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Affine-sine box parameterization**: midpoint `Dynamics.trigControlMid`, half-width
  `Dynamics.trigControlHalfWidth`, and smooth surjective affine-sine parameterization
  `Dynamics.trigBoxMap` mapping unconstrained angles `u ∈ ℝ` onto `[uMin, uMax]`, together with
  derivatives, `C^n` smoothness, `2π`-periodicity, and inverse-cosine realization inside `[-1, 1]`.
- **Trigonometrically regularized Hamiltonian minimization**: scalar control objective
  `Dynamics.trigControlObjective` (`H1 * (c0 + c1 * sin u) + eps * cos u`), positive and negative
  stationary angle branches `Dynamics.trigStationaryPos` and `Dynamics.trigStationaryNeg`, exact
  first-order stationarity characterization (`eps ≠ 0`), global Cauchy–Schwarz / phase-shift
  envelope (`0 < eps`), `2πℤ`-uniqueness of global minimizers, Hilbert-space minimization of
  `Dynamics.pontryaginHamiltonian`, and `eps → 0⁺` bang-bang smoothing limits.
- **Secant barrier penalty**: normalized secant penalty `Dynamics.secantBarrier`
  (`(cos (π / 2 * a))⁻¹`), positivity and `≥ 1` coercivity on `|a| < 1`, strict monotonicity on
  `[0, 1)`, chain-rule derivatives, `C^n` smoothness, boundary blow-up to `+∞` as `a → 1⁻` and
  `a → (-1)⁺`, and concrete benchmark and domain-sharpness evaluations.

## Main definitions

- `Dynamics.trigControlMid`, `Dynamics.trigControlHalfWidth`, `Dynamics.trigBoxMap`: affine-sine
  box parameterization mapping `ℝ` onto `[uMin, uMax]`.
- `Dynamics.trigControlObjective`, `Dynamics.trigStationaryPos`, `Dynamics.trigStationaryNeg`:
  cosine-regularized scalar control objective and stationary angle branches.
- `Dynamics.secantBarrier`: normalized secant state-constraint barrier penalty.

## Main results

- `Dynamics.trigBoxMap_mem_Icc`, `Dynamics.range_trigBoxMap`, `Dynamics.hasDerivAt_trigBoxMap`,
  `Dynamics.contDiff_trigBoxMap`, `Dynamics.cos_arccos_trigBoxMap`,
  `Dynamics.arccos_trigBoxMap_mem_Icc`: range, calculus, and inverse-cosine properties of
  `Dynamics.trigBoxMap`.
- `Dynamics.deriv_trigControlObjective_eq_zero_iff`,
  `Dynamics.stationary_trigControlObjective_iff_exists_int`,
  `Dynamics.stationary_trigControlObjective_mem_Ico_iff`,
  `Dynamics.trigControlObjective_trigStationaryNeg_le`,
  `Dynamics.le_trigControlObjective_trigStationaryPos`,
  `Dynamics.isMinOn_trigControlObjective_univ`, `Dynamics.trigControlObjective_eq_min_iff`,
  `Dynamics.isMinOn_pontryaginHamiltonian_trigBoxMap`: critical-point classification, global
  phase-shift envelope, and control-affine Pontryagin Hamiltonian minimization.
- `Dynamics.trigBoxMap_trigStationaryNeg`, `Dynamics.trigBoxMap_trigStationaryNeg_mem_Ioo`,
  `Dynamics.trigBoxMap_trigStationaryNeg_zero_switching`,
  `Dynamics.tendsto_trigBoxMap_trigStationaryNeg_pos`,
  `Dynamics.tendsto_trigBoxMap_trigStationaryNeg_neg`: interior physical control formula,
  switching-surface midpoint, and `eps → 0⁺` bang-bang homotopy limits.
- `Dynamics.secantBarrier_pos`, `Dynamics.one_le_secantBarrier`,
  `Dynamics.secantBarrier_eq_one_iff`, `Dynamics.strictMonoOn_secantBarrier`,
  `Dynamics.hasDerivAt_secantBarrier`, `Dynamics.hasDerivAt_mul_secantBarrier_comp`,
  `Dynamics.contDiffAt_secantBarrier`, `Dynamics.tendsto_secantBarrier_left_one`,
  `Dynamics.tendsto_secantBarrier_right_neg_one`: secant state-constraint barrier calculus and
  boundary blow-up.

## Implementation notes

## References

- L. S. Pontryagin, V. G. Boltyanskii, R. V. Gamkrelidze, and E. F. Mishchenko,
  *The Mathematical Theory of Optimal Processes*, Interscience / John Wiley & Sons, 1962.
- A. V. Fiacco and G. P. McCormick, *Nonlinear Programming: Sequential Unconstrained Minimization
  Techniques*, John Wiley & Sons, 1968.
-/

public section

open Filter Set
open scoped Topology

noncomputable section

namespace Dynamics

/-! ### Affine-sine control box parameterization -/

section TrigBoxMap

/-- Midpoint `(uMax + uMin) / 2` of the scalar control box `[uMin, uMax]`. -/
@[expose] def trigControlMid (uMin uMax : ℝ) : ℝ :=
  (uMax + uMin) / 2

/-- Definitional unfolding of `Dynamics.trigControlMid`. -/
lemma trigControlMid_def : trigControlMid = fun uMin uMax ↦ (uMax + uMin) / 2 :=
  rfl

/-- Evaluation of `Dynamics.trigControlMid`. -/
@[simp, grind =]
lemma trigControlMid_apply (uMin uMax : ℝ) :
    trigControlMid uMin uMax = (uMax + uMin) / 2 :=
  rfl

/-- Half-width `(uMax - uMin) / 2` of the scalar control box `[uMin, uMax]`. -/
@[expose] def trigControlHalfWidth (uMin uMax : ℝ) : ℝ :=
  (uMax - uMin) / 2

/-- Definitional unfolding of `Dynamics.trigControlHalfWidth`. -/
lemma trigControlHalfWidth_def : trigControlHalfWidth = fun uMin uMax ↦ (uMax - uMin) / 2 :=
  rfl

/-- Evaluation of `Dynamics.trigControlHalfWidth`. -/
@[simp, grind =]
lemma trigControlHalfWidth_apply (uMin uMax : ℝ) :
    trigControlHalfWidth uMin uMax = (uMax - uMin) / 2 :=
  rfl

/-- When `uMin ≤ uMax`, the control box half-width `trigControlHalfWidth uMin uMax` is
nonnegative. -/
theorem trigControlHalfWidth_nonneg {uMin uMax : ℝ} (hlu : uMin ≤ uMax) :
    0 ≤ trigControlHalfWidth uMin uMax := by
  rw [trigControlHalfWidth_apply]
  linarith

/-- When `uMin < uMax`, the control box half-width `trigControlHalfWidth uMin uMax` is strictly
positive. -/
theorem trigControlHalfWidth_pos {uMin uMax : ℝ} (hlu : uMin < uMax) :
    0 < trigControlHalfWidth uMin uMax := by
  rw [trigControlHalfWidth_apply]
  linarith

/-- **Affine-sine control box parameterization** mapping an unconstrained angular control `u : ℝ`
into `[uMin, uMax]` via `trigControlMid uMin uMax + trigControlHalfWidth uMin uMax * sin u`. -/
@[expose] def trigBoxMap (uMin uMax u : ℝ) : ℝ :=
  trigControlMid uMin uMax + trigControlHalfWidth uMin uMax * Real.sin u

/-- Definitional unfolding of `Dynamics.trigBoxMap`. -/
lemma trigBoxMap_def (uMin uMax : ℝ) :
    trigBoxMap uMin uMax =
      fun u ↦ trigControlMid uMin uMax + trigControlHalfWidth uMin uMax * Real.sin u :=
  rfl

/-- Pointwise evaluation of `Dynamics.trigBoxMap`. -/
@[simp, grind =]
lemma trigBoxMap_apply (uMin uMax u : ℝ) :
    trigBoxMap uMin uMax u =
      trigControlMid uMin uMax + trigControlHalfWidth uMin uMax * Real.sin u :=
  rfl

/-- At `u = 0`, `trigBoxMap uMin uMax 0` evaluates to the box midpoint. -/
@[simp high]
theorem trigBoxMap_zero (uMin uMax : ℝ) :
    trigBoxMap uMin uMax 0 = trigControlMid uMin uMax := by
  rw [trigBoxMap_apply, Real.sin_zero, mul_zero, add_zero]

/-- At `u = π`, `trigBoxMap uMin uMax π` evaluates to the box midpoint. -/
@[simp high]
theorem trigBoxMap_pi (uMin uMax : ℝ) :
    trigBoxMap uMin uMax Real.pi = trigControlMid uMin uMax := by
  rw [trigBoxMap_apply, Real.sin_pi, mul_zero, add_zero]

/-- At `u = π / 2`, `trigBoxMap uMin uMax (π / 2)` attains the upper bound `uMax`. -/
@[simp high]
theorem trigBoxMap_pi_div_two (uMin uMax : ℝ) :
    trigBoxMap uMin uMax (Real.pi / 2) = uMax := by
  rw [trigBoxMap_apply, trigControlMid_apply, trigControlHalfWidth_apply, Real.sin_pi_div_two]
  ring

/-- At `u = -(π / 2)`, `trigBoxMap uMin uMax (-(π / 2))` attains the lower bound `uMin`. -/
@[simp high]
theorem trigBoxMap_neg_pi_div_two (uMin uMax : ℝ) :
    trigBoxMap uMin uMax (-(Real.pi / 2)) = uMin := by
  rw [trigBoxMap_apply, trigControlMid_apply, trigControlHalfWidth_apply, Real.sin_neg,
    Real.sin_pi_div_two]
  ring

/-- `2π`-periodicity of `Dynamics.trigBoxMap` in the angular control argument. -/
theorem trigBoxMap_add_two_pi (uMin uMax u : ℝ) :
    trigBoxMap uMin uMax (u + 2 * Real.pi) = trigBoxMap uMin uMax u := by
  rw [trigBoxMap_apply, trigBoxMap_apply, Real.sin_add_two_pi]

/-- For `uMin ≤ uMax`, every angle `u : ℝ` maps into the closed control box `Icc uMin uMax`. -/
theorem trigBoxMap_mem_Icc {uMin uMax : ℝ} (hlu : uMin ≤ uMax) (u : ℝ) :
    trigBoxMap uMin uMax u ∈ Icc uMin uMax := by
  have hw := trigControlHalfWidth_nonneg hlu
  have hs₁ := Real.neg_one_le_sin u
  have hs₂ := Real.sin_le_one u
  rw [trigBoxMap_apply, trigControlMid_apply, trigControlHalfWidth_apply] at *
  exact ⟨by nlinarith, by nlinarith⟩

/-- For `uMin ≤ uMax`, the range of `trigBoxMap uMin uMax` over `ℝ` is `Icc uMin uMax`. -/
theorem range_trigBoxMap {uMin uMax : ℝ} (hlu : uMin ≤ uMax) :
    range (trigBoxMap uMin uMax) = Icc uMin uMax := by
  refine Subset.antisymm (range_subset_iff.mpr (trigBoxMap_mem_Icc hlu)) fun y hy ↦ ?_
  rcases hlu.eq_or_lt with rfl | hlt
  · have hy_eq : y = uMin := le_antisymm hy.2 hy.1
    refine ⟨0, ?_⟩
    rw [trigBoxMap_zero, trigControlMid_apply, hy_eq]
    ring
  · have hw : 0 < trigControlHalfWidth uMin uMax := trigControlHalfWidth_pos hlt
    let s : ℝ := (y - trigControlMid uMin uMax) / trigControlHalfWidth uMin uMax
    have hs_mem : s ∈ Icc (-1 : ℝ) 1 := by
      dsimp only [s]
      rw [mem_Icc, le_div_iff₀ hw, div_le_iff₀ hw, trigControlMid_apply,
        trigControlHalfWidth_apply]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨Real.arcsin s, ?_⟩
    rw [trigBoxMap_apply, Real.sin_arcsin hs_mem.1 hs_mem.2]
    dsimp only [s]
    field_simp [hw.ne']
    ring

/-- Derivative of `trigBoxMap uMin uMax` at `u : ℝ` is `trigControlHalfWidth uMin uMax * cos u`. -/
theorem hasDerivAt_trigBoxMap (uMin uMax u : ℝ) :
    HasDerivAt (trigBoxMap uMin uMax) (trigControlHalfWidth uMin uMax * Real.cos u) u := by
  rw [trigBoxMap_def]
  exact ((Real.hasDerivAt_sin u).const_mul (trigControlHalfWidth uMin uMax)).const_add
    (trigControlMid uMin uMax)

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`) of `trigBoxMap uMin uMax`. -/
theorem contDiff_trigBoxMap {n : WithTop ℕ∞} (uMin uMax : ℝ) :
    ContDiff ℝ n (trigBoxMap uMin uMax) := by
  rw [trigBoxMap_def]
  exact contDiff_const.add (contDiff_const.mul Real.contDiff_sin)

/-- When `[uMin, uMax] ⊆ [-1, 1]`, `cos (arccos (trigBoxMap uMin uMax u))` recovers
`trigBoxMap uMin uMax u` for all `u : ℝ`. -/
theorem cos_arccos_trigBoxMap {uMin uMax : ℝ} (hMin : -1 ≤ uMin) (hlu : uMin ≤ uMax)
    (hMax : uMax ≤ 1) (u : ℝ) :
    Real.cos (Real.arccos (trigBoxMap uMin uMax u)) = trigBoxMap uMin uMax u := by
  have hmem := trigBoxMap_mem_Icc hlu u
  exact Real.cos_arccos (hMin.trans hmem.1) (hmem.2.trans hMax)

/-- When `[uMin, uMax] ⊆ [-1, 1]`, `arccos (trigBoxMap uMin uMax u)` lies in the order-reversed
angle interval `Icc (arccos uMax) (arccos uMin)`. -/
theorem arccos_trigBoxMap_mem_Icc {uMin uMax : ℝ} (hMin : -1 ≤ uMin) (hlu : uMin ≤ uMax)
    (hMax : uMax ≤ 1) (u : ℝ) :
    Real.arccos (trigBoxMap uMin uMax u) ∈ Icc (Real.arccos uMax) (Real.arccos uMin) := by
  have hmem := trigBoxMap_mem_Icc hlu u
  have hIcc : trigBoxMap uMin uMax u ∈ Icc (-1 : ℝ) 1 :=
    ⟨hMin.trans hmem.1, hmem.2.trans hMax⟩
  exact ⟨Real.strictAntiOn_arccos.antitoneOn hIcc ⟨hMin.trans hlu, hMax⟩ hmem.2,
    Real.strictAntiOn_arccos.antitoneOn ⟨hMin, hlu.trans hMax⟩ hIcc hmem.1⟩

end TrigBoxMap

/-! ### Trigonometrically regularized control-affine Hamiltonian minimization -/

section TrigHamiltonianMinimization

/-- **Trigonometrically regularized scalar control objective**
`H1 * (c0 + c1 * sin u) + eps * cos u`, combining an affine-sine switching term with a cosine
regularization term of weight `eps`. -/
@[expose] def trigControlObjective (c0 c1 H1 eps u : ℝ) : ℝ :=
  H1 * (c0 + c1 * Real.sin u) + eps * Real.cos u

/-- Definitional unfolding of `Dynamics.trigControlObjective`. -/
lemma trigControlObjective_def (c0 c1 H1 eps : ℝ) :
    trigControlObjective c0 c1 H1 eps =
      fun u ↦ H1 * (c0 + c1 * Real.sin u) + eps * Real.cos u :=
  rfl

/-- Pointwise evaluation of `Dynamics.trigControlObjective`. -/
@[simp, grind =]
lemma trigControlObjective_apply (c0 c1 H1 eps u : ℝ) :
    trigControlObjective c0 c1 H1 eps u = H1 * (c0 + c1 * Real.sin u) + eps * Real.cos u :=
  rfl

/-- Principal positive-branch stationary angle `arctan (c1 * H1 / eps) ∈ (-π / 2, π / 2)`
maximizing `trigControlObjective` when `0 < eps`. -/
@[expose] def trigStationaryPos (c1 H1 eps : ℝ) : ℝ :=
  Real.arctan (c1 * H1 / eps)

/-- Definitional unfolding of `Dynamics.trigStationaryPos`. -/
lemma trigStationaryPos_def :
    trigStationaryPos = fun c1 H1 eps ↦ Real.arctan (c1 * H1 / eps) :=
  rfl

/-- Evaluation of `Dynamics.trigStationaryPos`. -/
@[simp, grind =]
lemma trigStationaryPos_apply (c1 H1 eps : ℝ) :
    trigStationaryPos c1 H1 eps = Real.arctan (c1 * H1 / eps) :=
  rfl

/-- Principal negative-branch stationary angle `arctan (c1 * H1 / eps) + π ∈ (π / 2, 3π / 2)`
globally minimizing `trigControlObjective` when `0 < eps`. -/
@[expose] def trigStationaryNeg (c1 H1 eps : ℝ) : ℝ :=
  Real.arctan (c1 * H1 / eps) + Real.pi

/-- Definitional unfolding of `Dynamics.trigStationaryNeg`. -/
lemma trigStationaryNeg_def :
    trigStationaryNeg = fun c1 H1 eps ↦ Real.arctan (c1 * H1 / eps) + Real.pi :=
  rfl

/-- Evaluation of `Dynamics.trigStationaryNeg`. -/
@[simp, grind =]
lemma trigStationaryNeg_apply (c1 H1 eps : ℝ) :
    trigStationaryNeg c1 H1 eps = Real.arctan (c1 * H1 / eps) + Real.pi :=
  rfl

/-- First derivative of `trigControlObjective c0 c1 H1 eps` at `u : ℝ` is
`c1 * H1 * cos u - eps * sin u`. -/
theorem hasDerivAt_trigControlObjective (c0 c1 H1 eps u : ℝ) :
    HasDerivAt (trigControlObjective c0 c1 H1 eps) (c1 * H1 * Real.cos u - eps * Real.sin u) u := by
  rw [trigControlObjective_def]
  have h₁ : HasDerivAt (fun x ↦ H1 * (c0 + c1 * Real.sin x)) (c1 * H1 * Real.cos u) u := by
    have hs := (((Real.hasDerivAt_sin u).const_mul c1).const_add c0).const_mul H1
    rwa [show H1 * (c1 * Real.cos u) = c1 * H1 * Real.cos u by ring] at hs
  have h₂ : HasDerivAt (fun x ↦ eps * Real.cos x) (-eps * Real.sin u) u := by
    have hc := (Real.hasDerivAt_cos u).const_mul eps
    rwa [show eps * -Real.sin u = -eps * Real.sin u by ring] at hc
  simpa only [sub_eq_add_neg, neg_mul] using h₁.fun_add h₂

/-- For `eps ≠ 0`, the derivative `c1 * H1 * cos u - eps * sin u` vanishes if and only if
`cos u ≠ 0` and `tan u = c1 * H1 / eps`. -/
theorem deriv_trigControlObjective_eq_zero_iff {c1 H1 eps u : ℝ} (heps : eps ≠ 0) :
    c1 * H1 * Real.cos u - eps * Real.sin u = 0 ↔
      Real.cos u ≠ 0 ∧ Real.tan u = c1 * H1 / eps := by
  constructor
  · intro hzero
    have hcos : Real.cos u ≠ 0 := by
      intro hc0
      rw [hc0, mul_zero, zero_sub, neg_eq_zero] at hzero
      have hs0 : Real.sin u = 0 := (mul_eq_zero.mp hzero).resolve_left heps
      have hsq := Real.sin_sq_add_cos_sq u
      rw [hs0, hc0] at hsq
      norm_num at hsq
    refine ⟨hcos, ?_⟩
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos heps]
    linarith
  · rintro ⟨hcos, htan⟩
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos heps] at htan
    linarith

/-- **Periodic lattice characterization of stationary angles**: for `eps ≠ 0`,
`c1 * H1 * cos u - eps * sin u = 0` holds if and only if `u = trigStationaryPos c1 H1 eps + k * π`
for some `k : ℤ`. -/
theorem stationary_trigControlObjective_iff_exists_int {c1 H1 eps u : ℝ} (heps : eps ≠ 0) :
    c1 * H1 * Real.cos u - eps * Real.sin u = 0 ↔
      ∃ k : ℤ, u = trigStationaryPos c1 H1 eps + k * Real.pi := by
  rw [deriv_trigControlObjective_eq_zero_iff heps, trigStationaryPos_apply]
  set α := Real.arctan (c1 * H1 / eps)
  have hcos_α : Real.cos α ≠ 0 := (Real.cos_arctan_pos _).ne'
  have htan_α : Real.tan α = c1 * H1 / eps := Real.tan_arctan _
  constructor
  · rintro ⟨hcos_u, htan_u⟩
    have hsin_sub : Real.sin (u - α) = 0 := by
      rw [← htan_α, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
        div_eq_div_iff hcos_u hcos_α] at htan_u
      rw [Real.sin_sub]
      linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    have hcos_add : Real.cos (α + k * Real.pi) ≠ 0 := by
      intro hc
      rw [Real.cos_add, Real.sin_int_mul_pi, mul_zero, sub_zero] at hc
      rcases mul_eq_zero.mp hc with hcα | hck
      · exact hcos_α hcα
      · have habs : |Real.cos (k * Real.pi)| = 1 := Real.abs_cos_eq_one_iff.mpr ⟨k, rfl⟩
        rw [hck, abs_zero] at habs
        norm_num at habs
    exact ⟨hcos_add, by rw [Real.tan_add_int_mul_pi, htan_α]⟩

/-- **Two-branch isolation on `[-(π / 2), 3π / 2)`**: for `eps ≠ 0` and
`u ∈ Ico (-(π / 2)) (3 * π / 2)`, the stationary condition holds if and only if
`u = trigStationaryPos c1 H1 eps` or `u = trigStationaryNeg c1 H1 eps`. -/
theorem stationary_trigControlObjective_mem_Ico_iff {c1 H1 eps u : ℝ} (heps : eps ≠ 0)
    (hu : u ∈ Ico (-(Real.pi / 2)) (3 * Real.pi / 2)) :
    c1 * H1 * Real.cos u - eps * Real.sin u = 0 ↔
      u = trigStationaryPos c1 H1 eps ∨ u = trigStationaryNeg c1 H1 eps := by
  rw [stationary_trigControlObjective_iff_exists_int heps]
  have hα := Real.arctan_mem_Ioo (c1 * H1 / eps)
  constructor
  · rintro ⟨k, rfl⟩
    rw [trigStationaryPos_apply] at hu ⊢
    rw [trigStationaryNeg_apply]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk_gt : (-1 : ℝ) < k := by
      have h1 : (-1 : ℝ) * Real.pi < (k : ℝ) * Real.pi := by linarith [hu.1, hα.2]
      exact (mul_lt_mul_iff_left₀ hpi).mp h1
    have hk_lt : (k : ℝ) < 2 := by
      have h2 : (k : ℝ) * Real.pi < (2 : ℝ) * Real.pi := by linarith [hu.2, hα.1]
      exact (mul_lt_mul_iff_left₀ hpi).mp h2
    have hk0 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk2 : k < (2 : ℤ) := by exact_mod_cast hk_lt
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · refine ⟨1, ?_⟩
      rw [trigStationaryNeg_apply, trigStationaryPos_apply]
      simp

private lemma sqrt_one_add_div_sq_eq (a : ℝ) {eps : ℝ} (heps : 0 < eps) :
    Real.sqrt (1 + (a / eps) ^ 2) = Real.sqrt (a ^ 2 + eps ^ 2) / eps := by
  have h_eq : 1 + (a / eps) ^ 2 = (a ^ 2 + eps ^ 2) / eps ^ 2 := by
    field_simp [heps.ne']
    ring
  rw [h_eq, Real.sqrt_div (by positivity), Real.sqrt_sq heps.le]

/-- Closed-form evaluation of `sin (trigStationaryPos c1 H1 eps)` for `0 < eps`. -/
theorem sin_trigStationaryPos (c1 H1 : ℝ) {eps : ℝ} (heps : 0 < eps) :
    Real.sin (trigStationaryPos c1 H1 eps) =
      c1 * H1 / Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) := by
  have hr : Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [trigStationaryPos_apply, Real.sin_arctan, sqrt_one_add_div_sq_eq (c1 * H1) heps]
  field_simp [heps.ne', hr]

/-- Closed-form evaluation of `cos (trigStationaryPos c1 H1 eps)` for `0 < eps`. -/
theorem cos_trigStationaryPos (c1 H1 : ℝ) {eps : ℝ} (heps : 0 < eps) :
    Real.cos (trigStationaryPos c1 H1 eps) =
      eps / Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) := by
  have hr : Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [trigStationaryPos_apply, Real.cos_arctan, sqrt_one_add_div_sq_eq (c1 * H1) heps]
  field_simp [heps.ne', hr]

/-- Closed-form evaluation of `sin (trigStationaryNeg c1 H1 eps)` for `0 < eps`. -/
theorem sin_trigStationaryNeg (c1 H1 : ℝ) {eps : ℝ} (heps : 0 < eps) :
    Real.sin (trigStationaryNeg c1 H1 eps) =
      -(c1 * H1) / Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) := by
  rw [trigStationaryNeg_apply, ← trigStationaryPos_apply, Real.sin_add_pi,
    sin_trigStationaryPos c1 H1 heps, neg_div]

/-- Closed-form evaluation of `cos (trigStationaryNeg c1 H1 eps)` for `0 < eps`. -/
theorem cos_trigStationaryNeg (c1 H1 : ℝ) {eps : ℝ} (heps : 0 < eps) :
    Real.cos (trigStationaryNeg c1 H1 eps) =
      -eps / Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) := by
  rw [trigStationaryNeg_apply, ← trigStationaryPos_apply, Real.cos_add_pi,
    cos_trigStationaryPos c1 H1 heps, neg_div]

/-- At `trigStationaryPos c1 H1 eps` (`0 < eps`), `trigControlObjective` attains its global maximum
value `c0 * H1 + √((c1 * H1)² + eps²)`. -/
theorem trigControlObjective_trigStationaryPos (c0 c1 H1 : ℝ) {eps : ℝ} (heps : 0 < eps) :
    trigControlObjective c0 c1 H1 eps (trigStationaryPos c1 H1 eps) =
      c0 * H1 + Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) := by
  rw [trigControlObjective_apply, sin_trigStationaryPos c1 H1 heps,
    cos_trigStationaryPos c1 H1 heps]
  set r := Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = (c1 * H1) ^ 2 + eps ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hr_pos.ne']
  linear_combination -hr_sq

/-- At `trigStationaryNeg c1 H1 eps` (`0 < eps`), `trigControlObjective` attains its global minimum
value `c0 * H1 - √((c1 * H1)² + eps²)`. -/
theorem trigControlObjective_trigStationaryNeg (c0 c1 H1 : ℝ) {eps : ℝ} (heps : 0 < eps) :
    trigControlObjective c0 c1 H1 eps (trigStationaryNeg c1 H1 eps) =
      c0 * H1 - Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) := by
  rw [trigControlObjective_apply, sin_trigStationaryNeg c1 H1 heps,
    cos_trigStationaryNeg c1 H1 heps]
  set r := Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = (c1 * H1) ^ 2 + eps ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hr_pos.ne']
  linear_combination hr_sq

private lemma trigControlObjective_eq_add_sqrt_mul_cos_sub (c0 c1 H1 : ℝ) {eps : ℝ}
    (heps : 0 < eps) (u : ℝ) :
    trigControlObjective c0 c1 H1 eps u =
      c0 * H1 +
        Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) * Real.cos (u - trigStationaryPos c1 H1 eps) := by
  set r := Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2)
  set α := trigStationaryPos c1 H1 eps
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs : Real.sin α = c1 * H1 / r := sin_trigStationaryPos c1 H1 heps
  have hc : Real.cos α = eps / r := cos_trigStationaryPos c1 H1 heps
  have h1 : r * Real.sin α = c1 * H1 := by rw [hs]; exact mul_div_cancel₀ _ hr
  have h2 : r * Real.cos α = eps := by rw [hc]; exact mul_div_cancel₀ _ hr
  rw [trigControlObjective_apply, Real.cos_sub]
  calc
    H1 * (c0 + c1 * Real.sin u) + eps * Real.cos u
      = c0 * H1 + (c1 * H1) * Real.sin u + eps * Real.cos u := by ring
    _ = c0 * H1 + (r * Real.sin α) * Real.sin u + (r * Real.cos α) * Real.cos u := by
          rw [h1, h2]
    _ = c0 * H1 + r * (Real.cos u * Real.cos α + Real.sin u * Real.sin α) := by ring

/-- **Global lower envelope**: for `0 < eps` and every `u : ℝ`,
`trigControlObjective` at `trigStationaryNeg c1 H1 eps` lower-bounds `trigControlObjective` at `u`.
-/
theorem trigControlObjective_trigStationaryNeg_le (c0 c1 H1 : ℝ) {eps : ℝ} (heps : 0 < eps)
    (u : ℝ) :
    trigControlObjective c0 c1 H1 eps (trigStationaryNeg c1 H1 eps) ≤
      trigControlObjective c0 c1 H1 eps u := by
  rw [trigControlObjective_trigStationaryNeg c0 c1 H1 heps,
    trigControlObjective_eq_add_sqrt_mul_cos_sub c0 c1 H1 heps u]
  have hr : 0 ≤ Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) := Real.sqrt_nonneg _
  nlinarith [Real.neg_one_le_cos (u - trigStationaryPos c1 H1 eps)]

/-- **Global upper envelope**: for `0 < eps` and every `u : ℝ`,
`trigControlObjective` at `u` is bounded above by its value at `trigStationaryPos c1 H1 eps`. -/
theorem le_trigControlObjective_trigStationaryPos (c0 c1 H1 : ℝ) {eps : ℝ} (heps : 0 < eps)
    (u : ℝ) :
    trigControlObjective c0 c1 H1 eps u ≤
      trigControlObjective c0 c1 H1 eps (trigStationaryPos c1 H1 eps) := by
  rw [trigControlObjective_trigStationaryPos c0 c1 H1 heps,
    trigControlObjective_eq_add_sqrt_mul_cos_sub c0 c1 H1 heps u]
  have hr : 0 ≤ Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) := Real.sqrt_nonneg _
  nlinarith [Real.cos_le_one (u - trigStationaryPos c1 H1 eps)]

/-- For `0 < eps`, `trigStationaryNeg c1 H1 eps` globally minimizes
`trigControlObjective c0 c1 H1 eps` on `Set.univ`. -/
theorem isMinOn_trigControlObjective_univ (c0 c1 H1 : ℝ) {eps : ℝ} (heps : 0 < eps) :
    IsMinOn (trigControlObjective c0 c1 H1 eps) univ (trigStationaryNeg c1 H1 eps) :=
  fun u _ ↦ trigControlObjective_trigStationaryNeg_le c0 c1 H1 heps u

/-- Strict separation between the minimizing negative branch and maximizing positive branch when
`0 < eps`. -/
theorem trigControlObjective_trigStationaryNeg_lt_pos (c0 c1 H1 : ℝ) {eps : ℝ} (heps : 0 < eps) :
    trigControlObjective c0 c1 H1 eps (trigStationaryNeg c1 H1 eps) <
      trigControlObjective c0 c1 H1 eps (trigStationaryPos c1 H1 eps) := by
  rw [trigControlObjective_trigStationaryNeg c0 c1 H1 heps,
    trigControlObjective_trigStationaryPos c0 c1 H1 heps]
  have hr : 0 < Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) := Real.sqrt_pos.mpr (by positivity)
  linarith

/-- **Exact `2πℤ` characterization of global minimizers**: for `0 < eps`, `trigControlObjective`
attains its minimum value `c0 * H1 - √((c1 * H1)² + eps²)` at `u` if and only if
`u = trigStationaryNeg c1 H1 eps + k * (2 * π)` for some `k : ℤ`. -/
theorem trigControlObjective_eq_min_iff {c0 c1 H1 eps u : ℝ} (heps : 0 < eps) :
    trigControlObjective c0 c1 H1 eps u = c0 * H1 - Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2) ↔
      ∃ k : ℤ, u = trigStationaryNeg c1 H1 eps + k * (2 * Real.pi) := by
  rw [trigControlObjective_eq_add_sqrt_mul_cos_sub c0 c1 H1 heps u]
  set r := Real.sqrt ((c1 * H1) ^ 2 + eps ^ 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcos_iff :
      c0 * H1 + r * Real.cos (u - trigStationaryPos c1 H1 eps) = c0 * H1 - r ↔
        Real.cos (u - trigStationaryPos c1 H1 eps) = -1 := by
    constructor
    · intro h
      have hmul : r * (Real.cos (u - trigStationaryPos c1 H1 eps) + 1) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left hr]
    · intro h
      rw [h]
      ring
  rw [hcos_iff, Real.cos_eq_neg_one_iff]
  refine exists_congr fun k ↦ ?_
  rw [trigStationaryNeg_apply, trigStationaryPos_apply]
  constructor <;> intro hk <;> linarith

/-- **Hilbert-space Pontryagin Hamiltonian minimization under trigonometric regularization.** For
any real inner product space `H`, drift `f0 : ℝ → H → H`, control vector field `g : ℝ → H → H`,
state running cost `L0 : ℝ → H → ℝ`, bounds `uMin, uMax : ℝ`, and `0 < eps`, the negative-branch
angle `trigStationaryNeg (trigControlHalfWidth uMin uMax) (inner ℝ p (g t x)) eps` globally
minimizes `u ↦ pontryaginHamiltonian (fun t x u ↦ f0 t x + trigBoxMap uMin uMax u • g t x)
(fun t x u ↦ L0 t x + eps * cos u) t x p u` over `Set.univ`. -/
theorem isMinOn_pontryaginHamiltonian_trigBoxMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f0 g : ℝ → H → H) (L0 : ℝ → H → ℝ) (uMin uMax : ℝ) {eps : ℝ}
    (heps : 0 < eps) (t : ℝ) (x p : H) :
    IsMinOn
      (fun u ↦ pontryaginHamiltonian
        (fun t x u ↦ f0 t x + trigBoxMap uMin uMax u • g t x)
        (fun t x u ↦ L0 t x + eps * Real.cos u) t x p u)
      univ
      (trigStationaryNeg (trigControlHalfWidth uMin uMax) (inner ℝ p (g t x)) eps) := by
  have hdecomp : ∀ u : ℝ,
      pontryaginHamiltonian
        (fun t x u ↦ f0 t x + trigBoxMap uMin uMax u • g t x)
        (fun t x u ↦ L0 t x + eps * Real.cos u) t x p u =
        (L0 t x + inner ℝ p (f0 t x)) +
          trigControlObjective (trigControlMid uMin uMax) (trigControlHalfWidth uMin uMax)
            (inner ℝ p (g t x)) eps u := by
    intro u
    rw [pontryaginHamiltonian_apply, inner_add_right, real_inner_smul_right, trigBoxMap_apply,
      trigControlObjective_apply]
    ring
  intro u _
  change pontryaginHamiltonian _ _ t x p _ ≤ pontryaginHamiltonian _ _ t x p u
  rw [hdecomp, hdecomp]
  linarith [trigControlObjective_trigStationaryNeg_le (trigControlMid uMin uMax)
    (trigControlHalfWidth uMin uMax) (inner ℝ p (g t x)) heps u]

/-- **Closed-form regularized physical control**: for `0 < eps`, mapping the minimizing angle
`trigStationaryNeg (trigControlHalfWidth uMin uMax) H1 eps` back through `trigBoxMap uMin uMax`
yields `m - w² * H1 / √((w * H1)² + eps²)`. -/
theorem trigBoxMap_trigStationaryNeg (uMin uMax H1 : ℝ) {eps : ℝ} (heps : 0 < eps) :
    trigBoxMap uMin uMax (trigStationaryNeg (trigControlHalfWidth uMin uMax) H1 eps) =
      trigControlMid uMin uMax -
        trigControlHalfWidth uMin uMax ^ 2 * H1 /
          Real.sqrt ((trigControlHalfWidth uMin uMax * H1) ^ 2 + eps ^ 2) := by
  rw [trigBoxMap_apply, sin_trigStationaryNeg _ H1 heps]
  ring

/-- **Strict interiority of the regularized control**: for `uMin < uMax` and `0 < eps`, the
minimizing physical control lies strictly inside `Ioo uMin uMax`. -/
theorem trigBoxMap_trigStationaryNeg_mem_Ioo {uMin uMax : ℝ} (hlu : uMin < uMax) (H1 : ℝ)
    {eps : ℝ} (heps : 0 < eps) :
    trigBoxMap uMin uMax (trigStationaryNeg (trigControlHalfWidth uMin uMax) H1 eps) ∈
      Ioo uMin uMax := by
  set w := trigControlHalfWidth uMin uMax
  have hw : 0 < w := trigControlHalfWidth_pos hlu
  set r := Real.sqrt ((w * H1) ^ 2 + eps ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have habs_lt : |w * H1| < r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos heps])
  have hlt := abs_lt.mp habs_lt
  have hsin_gt : -1 < -(w * H1) / r := (lt_div_iff₀ hr).mpr (by linarith [hlt.2])
  have hsin_lt : -(w * H1) / r < 1 := (div_lt_iff₀ hr).mpr (by linarith [hlt.1])
  rw [trigBoxMap_apply, sin_trigStationaryNeg w H1 heps, trigControlMid_apply]
  have hw_def : w = (uMax - uMin) / 2 := rfl
  exact ⟨by nlinarith, by nlinarith⟩

/-- On the singular switching locus `H1 = 0` (`0 < eps`), `trigStationaryNeg c1 0 eps = π` and
`trigBoxMap` evaluates to the box midpoint `trigControlMid uMin uMax`. -/
theorem trigBoxMap_trigStationaryNeg_zero_switching (uMin uMax c1 : ℝ) {eps : ℝ}
    (heps : 0 < eps) :
    trigStationaryNeg c1 0 eps = Real.pi ∧
      trigBoxMap uMin uMax (trigStationaryNeg c1 0 eps) = trigControlMid uMin uMax := by
  have hdiv : c1 * 0 / eps = 0 := (div_eq_iff heps.ne').mpr (by rw [mul_zero, zero_mul])
  have hneg : trigStationaryNeg c1 0 eps = Real.pi := by
    rw [trigStationaryNeg_apply, hdiv, Real.arctan_zero, zero_add]
  exact ⟨hneg, by rw [hneg, trigBoxMap_pi]⟩

private lemma tendsto_trigBoxMap_algebraic {uMin uMax H1 : ℝ}
    (hwH : trigControlHalfWidth uMin uMax * H1 ≠ 0) :
    Tendsto
      (fun eps ↦ trigControlMid uMin uMax -
        trigControlHalfWidth uMin uMax ^ 2 * H1 /
          Real.sqrt ((trigControlHalfWidth uMin uMax * H1) ^ 2 + eps ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (trigControlMid uMin uMax -
        trigControlHalfWidth uMin uMax ^ 2 * H1 /
          |trigControlHalfWidth uMin uMax * H1|)) := by
  set w := trigControlHalfWidth uMin uMax
  have hcont : ContinuousAt
      (fun eps : ℝ ↦ trigControlMid uMin uMax -
        w ^ 2 * H1 / Real.sqrt ((w * H1) ^ 2 + eps ^ 2)) 0 := by
    refine continuousAt_const.sub (continuousAt_const.div ?_ ?_)
    · exact ((continuous_const.add (continuous_id.pow 2)).sqrt).continuousAt
    · simp only [ne_eq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_eq_zero]
      exact hwH
  have hval : Real.sqrt ((w * H1) ^ 2 + (0 : ℝ) ^ 2) = |w * H1| := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Bang-bang smoothing limit (`H1 > 0`)**: when `uMin < uMax` and `0 < H1`, the regularized
minimizing physical control converges to `uMin` as `eps → 0⁺`. -/
theorem tendsto_trigBoxMap_trigStationaryNeg_pos {uMin uMax H1 : ℝ} (hlu : uMin < uMax)
    (hH1 : 0 < H1) :
    Tendsto
      (fun eps ↦ trigBoxMap uMin uMax (trigStationaryNeg (trigControlHalfWidth uMin uMax) H1 eps))
      (𝓝[>] 0) (𝓝 uMin) := by
  set w := trigControlHalfWidth uMin uMax
  have hw : 0 < w := trigControlHalfWidth_pos hlu
  have hwH_pos : 0 < w * H1 := mul_pos hw hH1
  have htend := tendsto_trigBoxMap_algebraic hwH_pos.ne'
  have hdiv : w ^ 2 * H1 / (w * H1) = w := by field_simp [hw.ne', hH1.ne']
  have hlim_eq : trigControlMid uMin uMax - w ^ 2 * H1 / |w * H1| = uMin := by
    rw [abs_of_pos hwH_pos, hdiv, trigControlMid_apply]
    change (uMax + uMin) / 2 - trigControlHalfWidth uMin uMax = uMin
    rw [trigControlHalfWidth_apply]
    ring
  rw [hlim_eq] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (trigBoxMap_trigStationaryNeg uMin uMax H1 heps).symm

/-- **Bang-bang smoothing limit (`H1 < 0`)**: when `uMin < uMax` and `H1 < 0`, the regularized
minimizing physical control converges to `uMax` as `eps → 0⁺`. -/
theorem tendsto_trigBoxMap_trigStationaryNeg_neg {uMin uMax H1 : ℝ} (hlu : uMin < uMax)
    (hH1 : H1 < 0) :
    Tendsto
      (fun eps ↦ trigBoxMap uMin uMax (trigStationaryNeg (trigControlHalfWidth uMin uMax) H1 eps))
      (𝓝[>] 0) (𝓝 uMax) := by
  set w := trigControlHalfWidth uMin uMax
  have hw : 0 < w := trigControlHalfWidth_pos hlu
  have hwH_neg : w * H1 < 0 := mul_neg_of_pos_of_neg hw hH1
  have htend := tendsto_trigBoxMap_algebraic hwH_neg.ne
  have hdiv : w ^ 2 * H1 / -(w * H1) = -w := by field_simp [hw.ne', hH1.ne]
  have hlim_eq : trigControlMid uMin uMax - w ^ 2 * H1 / |w * H1| = uMax := by
    rw [abs_of_neg hwH_neg, hdiv, trigControlMid_apply]
    change (uMax + uMin) / 2 - -trigControlHalfWidth uMin uMax = uMax
    rw [trigControlHalfWidth_apply]
    ring
  rw [hlim_eq] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (trigBoxMap_trigStationaryNeg uMin uMax H1 heps).symm

end TrigHamiltonianMinimization

/-! ### Normalized secant barrier penalty for state constraints -/

section SecantBarrier

/-- **Normalized secant barrier penalty** `(cos (π / 2 * a))⁻¹` enforcing strict interior state
constraints `|a| < 1`. -/
@[expose] def secantBarrier (a : ℝ) : ℝ :=
  (Real.cos (Real.pi / 2 * a))⁻¹

/-- Definitional unfolding of `Dynamics.secantBarrier`. -/
lemma secantBarrier_def : secantBarrier = fun a ↦ (Real.cos (Real.pi / 2 * a))⁻¹ :=
  rfl

/-- Pointwise evaluation of `Dynamics.secantBarrier`. -/
@[simp, grind =]
lemma secantBarrier_apply (a : ℝ) :
    secantBarrier a = (Real.cos (Real.pi / 2 * a))⁻¹ :=
  rfl

/-- At the origin `a = 0`, `secantBarrier 0 = 1`. -/
@[simp high]
theorem secantBarrier_zero : secantBarrier 0 = 1 := by
  rw [secantBarrier_apply, mul_zero, Real.cos_zero, inv_one]

/-- Even symmetry of `Dynamics.secantBarrier`. -/
@[simp high]
theorem secantBarrier_neg (a : ℝ) : secantBarrier (-a) = secantBarrier a := by
  rw [secantBarrier_apply, secantBarrier_apply, mul_neg, Real.cos_neg]

/-- For `|a| < 1`, `cos (π / 2 * a)` is strictly positive. -/
theorem cos_pi_div_two_mul_pos {a : ℝ} (ha : |a| < 1) :
    0 < Real.cos (Real.pi / 2 * a) := by
  obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha
  have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

/-- Strict positivity of `secantBarrier a` on `|a| < 1`. -/
theorem secantBarrier_pos {a : ℝ} (ha : |a| < 1) :
    0 < secantBarrier a := by
  rw [secantBarrier_apply]
  exact inv_pos.mpr (cos_pi_div_two_mul_pos ha)

/-- Lower bound `1 ≤ secantBarrier a` on `|a| < 1`. -/
theorem one_le_secantBarrier {a : ℝ} (ha : |a| < 1) :
    1 ≤ secantBarrier a := by
  rw [secantBarrier_apply]
  exact (one_le_inv₀ (cos_pi_div_two_mul_pos ha)).mpr (Real.cos_le_one _)

/-- On `|a| < 1`, `secantBarrier a = 1` holds if and only if `a = 0`. -/
theorem secantBarrier_eq_one_iff {a : ℝ} (ha : |a| < 1) :
    secantBarrier a = 1 ↔ a = 0 := by
  constructor
  · intro h
    rw [secantBarrier_apply, inv_eq_one] at h
    obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha
    have hpi : 0 < Real.pi := Real.pi_pos
    have hzero : Real.pi / 2 * a = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).mp h
    exact (mul_eq_zero.mp hzero).resolve_left Real.pi_div_two_pos.ne'
  · rintro rfl
    exact secantBarrier_zero

/-- `Dynamics.secantBarrier` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_secantBarrier : StrictMonoOn secantBarrier (Ico 0 1) := by
  rintro a ⟨ha₀, _⟩ b ⟨_, hb₁⟩ hab
  rw [secantBarrier_apply, secantBarrier_apply]
  have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hb_abs : |b| < 1 := by
    rw [abs_of_nonneg (ha₀.trans hab.le)]
    exact hb₁
  have hcos_lt : Real.cos (Real.pi / 2 * b) < Real.cos (Real.pi / 2 * a) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by nlinarith) (by nlinarith)
  exact (inv_lt_inv₀ ((cos_pi_div_two_mul_pos hb_abs).trans hcos_lt)
    (cos_pi_div_two_mul_pos hb_abs)).mpr hcos_lt

/-- Derivative of `secantBarrier` at any interior point `|a| < 1` is
`π / 2 * secantBarrier a * tan (π / 2 * a)`. -/
theorem hasDerivAt_secantBarrier {a : ℝ} (ha : |a| < 1) :
    HasDerivAt secantBarrier
      (Real.pi / 2 * secantBarrier a * Real.tan (Real.pi / 2 * a)) a := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 * x) (Real.pi / 2) a := by
    simpa only [mul_one] using (hasDerivAt_id' a).const_mul (Real.pi / 2)
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi / 2 * x))
      (-Real.sin (Real.pi / 2 * a) * (Real.pi / 2)) a :=
    (Real.hasDerivAt_cos (Real.pi / 2 * a)).comp a hlin
  have hc_ne : Real.cos (Real.pi / 2 * a) ≠ 0 := (cos_pi_div_two_mul_pos ha).ne'
  have hinv : HasDerivAt secantBarrier
      (-(-Real.sin (Real.pi / 2 * a) * (Real.pi / 2)) / Real.cos (Real.pi / 2 * a) ^ 2) a := by
    rw [secantBarrier_def]
    exact hcos.inv hc_ne
  refine hinv.congr_deriv ?_
  rw [secantBarrier_apply, Real.tan_eq_sin_div_cos]
  field_simp [hc_ne]

/-- Chain-rule derivative of the scaled composite secant penalty `y ↦ eps * secantBarrier (g y)`
at `x` whenever `|g x| < 1` and `HasDerivAt g g' x`. -/
theorem hasDerivAt_mul_secantBarrier_comp {g : ℝ → ℝ} {g' x : ℝ} (eps : ℝ)
    (hg_bound : |g x| < 1) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ eps * secantBarrier (g y))
      (Real.pi * eps / 2 * g' * secantBarrier (g x) * Real.tan (Real.pi / 2 * g x)) x := by
  have hcomp := ((hasDerivAt_secantBarrier hg_bound).comp x hg).const_mul eps
  exact hcomp.congr_deriv (by ring)

/-- Smoothness (`ContDiffAt ℝ n`) of `secantBarrier` at every interior point `|a| < 1`. -/
theorem contDiffAt_secantBarrier {n : WithTop ℕ∞} {a : ℝ} (ha : |a| < 1) :
    ContDiffAt ℝ n secantBarrier a := by
  rw [secantBarrier_def]
  have hcos : ContDiffAt ℝ n (fun x : ℝ ↦ Real.cos (Real.pi / 2 * x)) a :=
    Real.contDiff_cos.contDiffAt.comp a (contDiff_const.mul contDiff_id).contDiffAt
  exact hcos.inv (cos_pi_div_two_mul_pos ha).ne'

/-- Left-hand boundary blow-up `lim_{a → 1⁻} secantBarrier a = +∞`. -/
theorem tendsto_secantBarrier_left_one :
    Tendsto secantBarrier (𝓝[<] 1) atTop := by
  have hlin : Tendsto (fun a : ℝ ↦ Real.pi / 2 * a) (𝓝[<] 1) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun a : ℝ ↦ Real.pi / 2 * a) := continuous_const.mul continuous_id
      simpa only [mul_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a (ha : a < 1)
      rw [mem_Iio]
      nlinarith [Real.pi_div_two_pos]
  have hcos : Tendsto (fun a : ℝ ↦ Real.cos (Real.pi / 2 * a)) (𝓝[<] 1) (𝓝[>] 0) :=
    Real.tendsto_cos_pi_div_two.comp hlin
  rw [secantBarrier_def]
  exact hcos.inv_tendsto_nhdsGT_zero

/-- Right-hand boundary blow-up `lim_{a → (-1)⁺} secantBarrier a = +∞`. -/
theorem tendsto_secantBarrier_right_neg_one :
    Tendsto secantBarrier (𝓝[>] (-1)) atTop := by
  have hneg : Tendsto (fun a : ℝ ↦ -a) (𝓝[>] (-1)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun a : ℝ ↦ -a) := continuous_neg
      simpa only [neg_neg] using (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a (ha : -1 < a)
      rw [mem_Iio]
      linarith
  exact (tendsto_secantBarrier_left_one.comp hneg).congr fun a ↦ secantBarrier_neg a

/-! ### Concrete benchmark evaluations and hypothesis-sharpness witnesses -/

/-- **Concrete benchmark witness for trigonometric control regularization**:
1. On `[-1, 1]` at `H1 = 1`, `eps = 1`, `trigStationaryNeg = 5π / 4` gives strict interior control
   `-(√2 / 2) ∈ (-1, 1)` and strict branch gap `-√2 < √2`.
2. On `[-1, 3]` at `H1 = 0`, `eps = 1`, the switching-surface value equals the midpoint `1`.
3. On `[-1, 1]`, as `eps → 0⁺` the regularized control converges to `-1` for `H1 = 1` and to `1`
   for `H1 = -1`.
4. At negative weight `eps = -1 < 0` (`c0 = c1 = H1 = 0`), `trigControlObjective` is strictly
   smaller at `0` (`-1`) than at `trigStationaryNeg` (`1`), showing `0 < eps` is sharp. -/
theorem witness_trigControl_bangBang_and_midpoint :
    trigStationaryNeg (trigControlHalfWidth (-1) 1) 1 1 = 5 * Real.pi / 4 ∧
      trigBoxMap (-1) 1 (trigStationaryNeg (trigControlHalfWidth (-1) 1) 1 1) =
        -(Real.sqrt 2 / 2) ∧
      trigBoxMap (-1) 1 (trigStationaryNeg (trigControlHalfWidth (-1) 1) 1 1) ∈
        Ioo (-1 : ℝ) 1 ∧
      trigControlObjective (trigControlMid (-1) 1) (trigControlHalfWidth (-1) 1) 1 1
          (trigStationaryNeg (trigControlHalfWidth (-1) 1) 1 1) <
        trigControlObjective (trigControlMid (-1) 1) (trigControlHalfWidth (-1) 1) 1 1
          (trigStationaryPos (trigControlHalfWidth (-1) 1) 1 1) ∧
      trigBoxMap (-1) 3 (trigStationaryNeg (trigControlHalfWidth (-1) 3) 0 1) = 1 ∧
      Tendsto
        (fun eps ↦ trigBoxMap (-1) 1 (trigStationaryNeg (trigControlHalfWidth (-1) 1) 1 eps))
        (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto
        (fun eps ↦ trigBoxMap (-1) 1 (trigStationaryNeg (trigControlHalfWidth (-1) 1) (-1) eps))
        (𝓝[>] 0) (𝓝 1) ∧
      trigControlObjective 0 0 0 (-1) 0 <
        trigControlObjective 0 0 0 (-1) (trigStationaryNeg 0 0 (-1)) := by
  have hw1 : trigControlHalfWidth (-1) 1 = 1 := by rw [trigControlHalfWidth_apply]; norm_num
  have hneg_angle : trigStationaryNeg (trigControlHalfWidth (-1) 1) 1 1 = 5 * Real.pi / 4 := by
    rw [hw1, trigStationaryNeg_apply, mul_one, div_one, Real.arctan_one]
    ring
  have hbox_val :
      trigBoxMap (-1) 1 (trigStationaryNeg (trigControlHalfWidth (-1) 1) 1 1) =
        -(Real.sqrt 2 / 2) := by
    rw [hneg_angle, trigBoxMap_apply, trigControlMid_apply, hw1,
      show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_four]
    ring
  have hmid : trigBoxMap (-1) 3 (trigStationaryNeg (trigControlHalfWidth (-1) 3) 0 1) = 1 := by
    rw [(trigBoxMap_trigStationaryNeg_zero_switching (-1) 3
      (trigControlHalfWidth (-1) 3) zero_lt_one).2, trigControlMid_apply]
    norm_num
  have hsharp_eps :
      trigControlObjective 0 0 0 (-1) 0 <
        trigControlObjective 0 0 0 (-1) (trigStationaryNeg 0 0 (-1)) := by
    rw [trigControlObjective_apply, trigControlObjective_apply, trigStationaryNeg_apply]
    norm_num
  exact ⟨hneg_angle, hbox_val, trigBoxMap_trigStationaryNeg_mem_Ioo (by norm_num) 1 zero_lt_one,
    trigControlObjective_trigStationaryNeg_lt_pos _ _ 1 zero_lt_one, hmid,
    tendsto_trigBoxMap_trigStationaryNeg_pos (by norm_num) zero_lt_one,
    tendsto_trigBoxMap_trigStationaryNeg_neg (by norm_num) (by norm_num), hsharp_eps⟩

/-- **Concrete benchmark and domain-sharpness witness for `Dynamics.secantBarrier`**:
`secantBarrier 0 = 1`, `secantBarrier (1 / 2) = √2 > 1`, and `secantBarrier` blows up to `+∞` as
`a → 1⁻`, whereas at the boundary points `a = ±1` (`|a| = 1`, outside `|a| < 1`) totalized real
inversion gives `secantBarrier 1 = 0` and `secantBarrier (-1) = 0`, refuting `0 < secantBarrier a`
and `1 ≤ secantBarrier a` when `|a| < 1` is omitted. -/
theorem witness_secantBarrier_blowup_and_zero_at_one :
    secantBarrier 0 = 1 ∧
      secantBarrier (1 / 2) = Real.sqrt 2 ∧
      1 < secantBarrier (1 / 2) ∧
      secantBarrier 1 = 0 ∧
      secantBarrier (-1) = 0 ∧
      Tendsto secantBarrier (𝓝[<] 1) atTop := by
  have hhalf : secantBarrier (1 / 2) = Real.sqrt 2 := by
    rw [secantBarrier_apply, show Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 by ring,
      Real.cos_pi_div_four, inv_div]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]
    exact hsq.symm
  have hgt1 : 1 < secantBarrier (1 / 2) := by
    rw [hhalf]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hone : secantBarrier 1 = 0 := by
    rw [secantBarrier_apply, mul_one, Real.cos_pi_div_two, inv_zero]
  have hneg_one : secantBarrier (-1) = 0 := by
    rw [secantBarrier_neg, hone]
  exact ⟨secantBarrier_zero, hhalf, hgt1, hone, hneg_one, tendsto_secantBarrier_left_one⟩

end SecantBarrier

end Dynamics

end
