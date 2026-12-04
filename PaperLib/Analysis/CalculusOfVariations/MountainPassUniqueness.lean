/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.MountainPass

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Strict Local Minimizers and Mountain-Pass Critical-Point Uniqueness

This module develops strict local minimizers (`CalculusOfVariations.IsStrictLocalMin`), coercivity
and global attainment on proper real normed spaces, the second-order strict local minimum criterion
via positive-definite second Fréchet derivatives, the sphere-barrier Mountain Pass reduction for
strict local minimizers, and the Mountain Pass uniqueness theorem (`∃!`) asserting that a smooth
coercive functional whose critical points are all strict local minima (in particular, whose
critical points have positive-definite Hessian) possesses a unique critical point, which is also
its unique strict global minimizer.

## Main declarations

- `CalculusOfVariations.IsStrictLocalMin`: strict local minimum predicate
  `∀ᶠ y in 𝓝 x₀, y ≠ x₀ → φ x₀ < φ y`, with `CalculusOfVariations.isStrictLocalMin_def`,
  `CalculusOfVariations.isStrictLocalMin_iff`,
  `CalculusOfVariations.isStrictLocalMin_iff_nhdsWithin`,
  `CalculusOfVariations.IsStrictLocalMin.isLocalMin`,
  `CalculusOfVariations.IsStrictLocalMin.fderiv_eq_zero`, and translation/shift invariance.
- `TauCeti.isBounded_sublevel_of_tendsto_cobounded`,
  `TauCeti.isCompact_sublevel_of_tendsto_cobounded`,
  `TauCeti.exists_isMinOn_univ_of_tendsto_cobounded`,
  `TauCeti.bddBelow_range_of_tendsto_cobounded`, `TauCeti.isPalaisSmale_of_tendsto_cobounded`,
  `TauCeti.isPalaisSmaleSeqAt_comp_add_left_iff`, `TauCeti.isPalaisSmaleAt_comp_add_left_iff`,
  `TauCeti.isPalaisSmale_comp_add_left_iff`, `TauCeti.isPalaisSmale_comp_add_left_sub_iff`:
  coercivity (`Tendsto φ (cobounded E) atTop`) implies bounded and compact sublevels, global
  minimum attainment, `BddBelow (range φ)`, `TauCeti.IsPalaisSmale φ`, and translation/shift
  stability.
- `CalculusOfVariations.isStrictLocalMin_of_fderiv_eq_zero_of_posDef_fderiv_fderiv`: second-order
  sufficient condition for a strict local minimum of a `ContDiffAt ℝ 2` functional on a proper real
  normed space.
- `CalculusOfVariations.IsStrictLocalMin.exists_sphere_barrier`,
  `CalculusOfVariations.IsStrictLocalMin.exists_hasMountainPassGeometry`,
  `CalculusOfVariations.exists_hasMountainPassGeometry_of_posDef_fderiv_fderiv`: sphere-barrier
  and translated Mountain Pass geometry around a strict local minimizer below or at the level of
  another point.
- `TauCeti.HasMountainPassGeometry.exists_critical_point_not_isStrictLocalMin`,
  `TauCeti.exists_critical_point_not_isStrictLocalMin_of_two_isStrictLocalMin`: a Mountain Pass
  critical level under `(PS)_c` cannot consist solely of strict local minima; any two distinct
  strict local minima yield a third critical point strictly above both levels that is not a strict
  local minimum.
- `TauCeti.existsUnique_fderiv_eq_zero_of_isStrictLocalMin`,
  `TauCeti.exists_unique_critical_point_is_strict_global_min_of_isStrictLocalMin`,
  `TauCeti.existsUnique_fderiv_eq_zero_of_posDef_second_fderiv`,
  `TauCeti.exists_unique_critical_point_is_strict_global_min_of_posDef_second_fderiv`: Mountain Pass
  critical-point and strict-global-minimizer uniqueness (`∃!`) theorems.
- Domain-authentic positive, negative, and hypothesis-sharpness witnesses:
  `TauCeti.isStrictLocalMin_norm_sq_zero`, `TauCeti.not_isStrictLocalMin_const`,
  `TauCeti.exists_unique_critical_point_norm_sq_witness`,
  `TauCeti.exists_unique_critical_point_norm_sq_euclidean_fin_two`,
  `TauCeti.exists_coercive_doubleWell_two_strictLocalMin_witness`,
  `TauCeti.exists_exp_posDef_vacuous_not_existsUnique_witness`.
-/

@[expose] public section

open Bornology Filter Set Topology

namespace CalculusOfVariations

/-! ### Strict local minimizers -/

section StrictLocalMin

section Topological

variable {α β : Type*} [TopologicalSpace α] [Preorder β]

/-- A function `φ : α → β` has a *strict local minimum* at `x₀ : α` if `φ x₀ < φ y` for all
`y ≠ x₀` in a neighborhood of `x₀`. -/
def IsStrictLocalMin (φ : α → β) (x₀ : α) : Prop :=
  ∀ᶠ y in 𝓝 x₀, y ≠ x₀ → φ x₀ < φ y

/-- Definitional equality expanding `CalculusOfVariations.IsStrictLocalMin`. -/
theorem isStrictLocalMin_def (φ : α → β) (x₀ : α) :
    IsStrictLocalMin φ x₀ = (∀ᶠ y in 𝓝 x₀, y ≠ x₀ → φ x₀ < φ y) := rfl

/-- Characterization of `CalculusOfVariations.IsStrictLocalMin φ x₀`. -/
@[simp, grind =] theorem isStrictLocalMin_iff {φ : α → β} {x₀ : α} :
    IsStrictLocalMin φ x₀ ↔ ∀ᶠ y in 𝓝 x₀, y ≠ x₀ → φ x₀ < φ y := Iff.rfl

/-- Punctured-neighborhood characterization of `CalculusOfVariations.IsStrictLocalMin`. -/
theorem isStrictLocalMin_iff_nhdsWithin {φ : α → β} {x₀ : α} :
    IsStrictLocalMin φ x₀ ↔ ∀ᶠ y in 𝓝[≠] x₀, φ x₀ < φ y := by
  rw [isStrictLocalMin_iff, eventually_nhdsWithin_iff]; rfl

/-- Every strict local minimum is a local minimum (`IsLocalMin`). -/
theorem IsStrictLocalMin.isLocalMin {φ : α → β} {x₀ : α} (h : IsStrictLocalMin φ x₀) :
    IsLocalMin φ x₀ := by
  rw [IsLocalMin, IsMinFilter]
  filter_upwards [h] with y hy
  by_cases hyx : y = x₀
  · rw [hyx]
  · exact (hy hyx).le

end Topological

/-- At a strict local minimum of `φ : E → ℝ` on a real normed space `E`, `fderiv ℝ φ x₀ = 0`. -/
theorem IsStrictLocalMin.fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {x₀ : E} (h : IsStrictLocalMin φ x₀) : fderiv ℝ φ x₀ = 0 :=
  h.isLocalMin.fderiv_eq_zero

/-- Metric characterization of `CalculusOfVariations.IsStrictLocalMin`. -/
theorem isStrictLocalMin_iff_eventually_ball {α β : Type*} [PseudoMetricSpace α] [Preorder β]
    {φ : α → β} {x₀ : α} :
    IsStrictLocalMin φ x₀ ↔ ∃ r > 0, ∀ y : α, dist y x₀ < r → y ≠ x₀ → φ x₀ < φ y := by
  rw [isStrictLocalMin_iff, Metric.eventually_nhds_iff]

/-- Norm-ball formulation of `CalculusOfVariations.IsStrictLocalMin` around `x₀` in a seminormed
additive group. -/
theorem IsStrictLocalMin.eventually_lt_of_norm_lt {E β : Type*} [SeminormedAddCommGroup E]
    [Preorder β] {φ : E → β} {x₀ : E} (h : IsStrictLocalMin φ x₀) :
    ∃ r > 0, ∀ u : E, ‖u‖ < r → u ≠ 0 → φ x₀ < φ (x₀ + u) := by
  obtain ⟨r, hr, hlt⟩ := isStrictLocalMin_iff_eventually_ball.mp h
  refine ⟨r, hr, fun u hu hu0 ↦ hlt (x₀ + u) ?_ ?_⟩
  · simpa [dist_eq_norm] using hu
  · simpa using hu0

/-- Translating by `x₀` preserves `CalculusOfVariations.IsStrictLocalMin` at every point `v`. -/
theorem isStrictLocalMin_comp_add_left_iff {E β : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Preorder β] (φ : E → β) (x₀ v : E) :
    IsStrictLocalMin (fun u ↦ φ (x₀ + u)) v ↔ IsStrictLocalMin φ (x₀ + v) := by
  rw [isStrictLocalMin_iff, isStrictLocalMin_iff]
  have hadd : Tendsto (fun u : E ↦ x₀ + u) (𝓝 v) (𝓝 (x₀ + v)) :=
    Continuous.tendsto' (continuous_const.add continuous_id) v (x₀ + v) rfl
  have hsub : Tendsto (fun y : E ↦ y - x₀) (𝓝 (x₀ + v)) (𝓝 v) :=
    Continuous.tendsto' (continuous_id.sub continuous_const) (x₀ + v) v (add_sub_cancel_left x₀ v)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hsub.eventually h] with y hy hyne
    have hsub_ne : y - x₀ ≠ v := fun heq ↦ hyne (by rw [← heq, add_sub_cancel])
    simpa [add_sub_cancel] using hy hsub_ne
  · filter_upwards [hadd.eventually h] with u hu huv
    exact hu (fun heq ↦ huv (by simpa using congrArg (· - x₀) heq))

/-- Translating by `x₀` and shifting values by `c` preserves
`CalculusOfVariations.IsStrictLocalMin` at every point `v`. -/
theorem isStrictLocalMin_comp_add_left_sub_iff {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (φ : E → ℝ) (x₀ : E) (c : ℝ) (v : E) :
    IsStrictLocalMin (fun u ↦ φ (x₀ + u) - c) v ↔ IsStrictLocalMin φ (x₀ + v) := by
  rw [← isStrictLocalMin_comp_add_left_iff φ x₀ v, isStrictLocalMin_iff, isStrictLocalMin_iff]
  refine ⟨fun h ↦ h.mono fun u hu huv ↦ by linarith [hu huv],
    fun h ↦ h.mono fun u hu huv ↦ by linarith [hu huv]⟩

end StrictLocalMin

end CalculusOfVariations

namespace TauCeti

open CalculusOfVariations

/-! ### Coercivity, compact sublevels, global attainment, and Palais--Smale stability -/

section Coercivity

/-- For any coercive functional `Tendsto φ (cobounded E) atTop` on a seminormed additive group `E`,
every sublevel set `{x : E | φ x ≤ c}` is norm-bounded. -/
theorem isBounded_sublevel_of_tendsto_cobounded {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → ℝ} (hcoerc : Tendsto φ (cobounded E) atTop) (c : ℝ) :
    ∃ R : ℝ, ∀ x : E, φ x ≤ c → ‖x‖ ≤ R := by
  have hev : ∀ᶠ x in cobounded E, c + 1 ≤ φ x := hcoerc.eventually_ge_atTop (c + 1)
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hev
  refine ⟨R, fun x hx ↦ ?_⟩
  by_contra! hgt
  have hle : c + 1 ≤ φ x := hR hgt.le
  linarith

/-- On a proper real normed space (in particular any finite-dimensional space), every sublevel set
`{x : E | φ x ≤ c}` of a continuous coercive functional is compact. -/
theorem isCompact_sublevel_of_tendsto_cobounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) (hcoerc : Tendsto φ (cobounded E) atTop) (c : ℝ) :
    IsCompact {x : E | φ x ≤ c} := by
  obtain ⟨R, hR⟩ := isBounded_sublevel_of_tendsto_cobounded hcoerc c
  refine (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_le hφ continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hR x hx

/-- On a proper real normed space, every continuous coercive functional `φ : E → ℝ` attains a global
minimum on `Set.univ`. -/
theorem exists_isMinOn_univ_of_tendsto_cobounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) (hcoerc : Tendsto φ (cobounded E) atTop) :
    ∃ x₀ : E, IsMinOn φ univ x₀ := by
  let K : Set E := {x : E | φ x ≤ φ 0}
  have hK_cpt : IsCompact K := isCompact_sublevel_of_tendsto_cobounded hφ hcoerc (φ 0)
  have hK_ne : K.Nonempty := ⟨0, show φ 0 ≤ φ 0 from le_rfl⟩
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_cpt.exists_isMinOn hK_ne hφ.continuousOn
  refine ⟨x₀, fun y _ ↦ ?_⟩
  by_cases hyK : y ∈ K
  · exact isMinOn_iff.mp hx₀_min y hyK
  · have hx₀_le : φ x₀ ≤ φ 0 := hx₀K
    have h0_lt : φ 0 < φ y := not_le.mp hyK
    exact hx₀_le.trans h0_lt.le

/-- On a proper real normed space, every continuous coercive functional `φ : E → ℝ` is bounded
below on its range. -/
theorem bddBelow_range_of_tendsto_cobounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) (hcoerc : Tendsto φ (cobounded E) atTop) :
    BddBelow (range φ) := by
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_univ_of_tendsto_cobounded hφ hcoerc
  exact ⟨φ x₀, forall_mem_range.mpr fun y ↦ hx₀ (mem_univ y)⟩

/-- On a proper real normed space, every coercive functional `Tendsto φ (cobounded E) atTop`
satisfies the global Palais--Smale condition `TauCeti.IsPalaisSmale φ`. -/
theorem isPalaisSmale_of_tendsto_cobounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {φ : E → ℝ} (hcoerc : Tendsto φ (cobounded E) atTop) :
    IsPalaisSmale φ :=
  isPalaisSmale_of_bounded_sublevels (isBounded_sublevel_of_tendsto_cobounded hcoerc)

/-- Translating `x₀` to `0` preserves Palais--Smale sequences. -/
theorem isPalaisSmaleSeqAt_comp_add_left_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x₀ : E) (c : ℝ) (u : ℕ → E) :
    IsPalaisSmaleSeqAt (fun v ↦ φ (x₀ + v)) c u ↔ IsPalaisSmaleSeqAt φ c (fun n ↦ x₀ + u n) := by
  rw [isPalaisSmaleSeqAt_iff, isPalaisSmaleSeqAt_iff]
  have hdf : (fun n ↦ ‖fderiv ℝ (fun v ↦ φ (x₀ + v)) (u n)‖) =
      fun n ↦ ‖fderiv ℝ φ (x₀ + u n)‖ := by
    ext n; rw [fderiv_comp_add_left]
  rw [hdf]; rfl

/-- Translating the domain by `x₀` preserves `TauCeti.IsPalaisSmaleAt` at every level `c`. -/
theorem isPalaisSmaleAt_comp_add_left_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x₀ : E) (c : ℝ) :
    IsPalaisSmaleAt (fun v ↦ φ (x₀ + v)) c ↔ IsPalaisSmaleAt φ c := by
  rw [isPalaisSmaleAt_iff, isPalaisSmaleAt_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have hu' : IsPalaisSmaleSeqAt (fun v ↦ φ (x₀ + v)) c (fun n ↦ u n - x₀) := by
      rw [isPalaisSmaleSeqAt_comp_add_left_iff]
      simpa only [add_sub_cancel] using hu
    obtain ⟨w, σ, hσ, hlim⟩ := h (fun n ↦ u n - x₀) hu'
    refine ⟨x₀ + w, σ, hσ, ?_⟩
    simpa only [Function.comp_def, add_sub_cancel] using (tendsto_const_nhds (x := x₀)).add hlim
  · have hu' : IsPalaisSmaleSeqAt φ c (fun n ↦ x₀ + u n) :=
      (isPalaisSmaleSeqAt_comp_add_left_iff φ x₀ c u).mp hu
    obtain ⟨w, σ, hσ, hlim⟩ := h (fun n ↦ x₀ + u n) hu'
    refine ⟨w - x₀, σ, hσ, ?_⟩
    simpa only [Function.comp_def, add_sub_cancel_left] using
      hlim.sub (tendsto_const_nhds (x := x₀))

/-- Translating the domain by `x₀` preserves `TauCeti.IsPalaisSmale`. -/
theorem isPalaisSmale_comp_add_left_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x₀ : E) :
    IsPalaisSmale (fun v ↦ φ (x₀ + v)) ↔ IsPalaisSmale φ := by
  simp only [isPalaisSmale_iff, isPalaisSmaleAt_comp_add_left_iff]

/-- Translating the domain by `x₀` and shifting values by `a` preserves
`TauCeti.IsPalaisSmale`. -/
theorem isPalaisSmale_comp_add_left_sub_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x₀ : E) (a : ℝ) :
    IsPalaisSmale (fun v ↦ φ (x₀ + v) - a) ↔ IsPalaisSmale φ := by
  have heq : (fun v ↦ φ (x₀ + v) - a) = fun v ↦ φ (x₀ + v) + (-a) := by ext v; ring
  rw [heq, isPalaisSmale_add_const, isPalaisSmale_comp_add_left_iff]

end Coercivity

end TauCeti

namespace CalculusOfVariations

open TauCeti

/-! ### Second-order strict local minimum criterion -/

section SecondOrder

private lemma exists_pos_quadratic_lower_bound_of_posDef {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ B v v := by
  by_cases hnt : Nontrivial E
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    let u₀ : E := ‖v₀‖⁻¹ • v₀
    have hu₀_mem : u₀ ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hv₀_pos), inv_mul_cancel₀ hv₀_pos.ne']
    have hq_cont : Continuous (fun v : E ↦ B v v) :=
      B.continuous.clm_apply continuous_id
    obtain ⟨u₁, hu₁_mem, hu₁_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn ⟨u₀, hu₀_mem⟩ hq_cont.continuousOn
    have hu₁_norm : ‖u₁‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₁_mem
    have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by simp [h0] at hu₁_norm
    refine ⟨B u₁ u₁, hpos u₁ hu₁_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : E := ‖v‖⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
      have hmin : B u₁ u₁ ≤ B u u := isMinOn_iff.mp hu₁_min u hu_mem
      have hscale : B u u = (‖v‖⁻¹) ^ 2 * B v v := by
        simp only [u, map_smul, smul_apply, smul_eq_mul]; ring
      rw [hscale] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
      have hcancel : (‖v‖⁻¹) ^ 2 * B v v * ‖v‖ ^ 2 = B v v := by
        field_simp [hv_pos.ne']
      linarith [hmul, hcancel]
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    have hv : v = 0 := not_nontrivial_iff_subsingleton.mp hnt |>.elim v 0
    simp [hv]

/-- **Second-order strict local minimum criterion.** On a proper real normed space `E`, if `φ` is
`C²` at `x₀`, `fderiv ℝ φ x₀ = 0`, and `fderiv ℝ (fderiv ℝ φ) x₀` is strictly positive definite
(`∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ φ) x₀ v v`), then `φ` has a strict local minimum at `x₀`. -/
theorem isStrictLocalMin_of_fderiv_eq_zero_of_posDef_fderiv_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {φ : E → ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hcrit : fderiv ℝ φ x₀ = 0)
    (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) x₀ v v) :
    IsStrictLocalMin φ x₀ := by
  obtain ⟨c, hc_pos, hc_le⟩ :=
    exists_pos_quadratic_lower_bound_of_posDef (fderiv ℝ (fderiv ℝ φ) x₀) hpos
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (hφ.eventually (by simp))
  have hcont_on : ContDiffOn ℝ 2 φ (Metric.ball x₀ r₁) :=
    fun z hz ↦ (hr₁ (by simpa [Metric.mem_ball] using hz)).contDiffWithinAt
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) x₀ :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp <|
    hcont2.eventually (Metric.closedBall_mem_nhds _ (by positivity : 0 < c / 2))
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  rw [isStrictLocalMin_iff_eventually_ball]
  refine ⟨r, hr_pos, fun y hy hne ↦ ?_⟩
  let h : E := y - x₀
  have hh_lt : ‖h‖ < r := by simpa [h, dist_eq_norm] using hy
  have hy_eq : x₀ + h = y := add_sub_cancel x₀ y
  have hseg : segment ℝ x₀ (x₀ + h) ⊆ Metric.ball x₀ r₁ :=
    (convex_ball x₀ r₁).segment_subset (Metric.mem_ball_self hr₁_pos) <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hh_lt.trans_le (min_le_left r₁ r₂)
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ φ) (x₀ + t • h) - fderiv ℝ (fderiv ℝ φ) x₀‖ ≤ c / 2 := fun t ht ↦ by
    have hdist : dist (x₀ + t • h) x₀ < r₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt
        (hh_lt.trans_le (min_le_right r₁ r₂))
    simpa [Metric.mem_closedBall, dist_eq_norm] using hr₂ hdist
  have hrem := ContDiff.norm_taylorRemainder2_le_of_contDiffOn
    Metric.isOpen_ball hcont_on hseg hM
  have hexp := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real φ x₀ h
  rw [hy_eq, hcrit, zero_apply, add_zero] at hexp
  have hrem_abs : -(c / 4 * ‖h‖ ^ 2) ≤ ContDiff.taylorRemainder2 φ x₀ h := by
    have hneg := neg_le_abs (ContDiff.taylorRemainder2 φ x₀ h)
    rw [← Real.norm_eq_abs] at hneg
    linarith [hrem, show (1 / 2 : ℝ) * (c / 2) * ‖h‖ ^ 2 = c / 4 * ‖h‖ ^ 2 by ring]
  have hh_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hquad : (1 / 2 : ℝ) * (c * ‖h‖ ^ 2) ≤ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) x₀ h h :=
    mul_le_mul_of_nonneg_left (hc_le h) (by positivity)
  have hgap : 0 < c / 4 * ‖h‖ ^ 2 := mul_pos (by positivity) hh_pos
  linarith [show (1 / 2 : ℝ) * (c * ‖h‖ ^ 2) - c / 4 * ‖h‖ ^ 2 = c / 4 * ‖h‖ ^ 2 by ring]

end SecondOrder

/-! ### Sphere-barrier and Mountain-Pass geometry around strict local minima -/

section SphereBarrier

/-- **Sphere barrier around a strict local minimizer.** On a proper real normed additive group `E`,
if `φ : E → ℝ` is continuous and has a strict local minimum at `x₀`, then for every `R > 0` there
exist `ρ ∈ (0, R)` and `α > 0` such that `φ x₀ ≤ φ y` on `Metric.closedBall x₀ ρ` and
`φ x₀ + α ≤ φ (x₀ + u)` whenever `‖u‖ = ρ`. -/
theorem IsStrictLocalMin.exists_sphere_barrier {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {φ : E → ℝ} {x₀ : E} (hx₀ : IsStrictLocalMin φ x₀) (hφ : Continuous φ)
    {R : ℝ} (hR : 0 < R) :
    ∃ ρ > 0, ∃ α > 0, ρ < R ∧
      (∀ y : E, dist y x₀ ≤ ρ → φ x₀ ≤ φ y) ∧
      (∀ u : E, ‖u‖ = ρ → φ x₀ + α ≤ φ (x₀ + u)) := by
  obtain ⟨r, hr_pos, hr_lt⟩ := isStrictLocalMin_iff_eventually_ball.mp hx₀
  let ρ : ℝ := min R r / 2
  have hρ_pos : 0 < ρ := half_pos (lt_min hR hr_pos)
  have hρ_lt_R : ρ < R := (half_lt_self (lt_min hR hr_pos)).trans_le (min_le_left R r)
  have hρ_lt_r : ρ < r := (half_lt_self (lt_min hR hr_pos)).trans_le (min_le_right R r)
  have hball : ∀ y : E, dist y x₀ ≤ ρ → φ x₀ ≤ φ y := fun y hy ↦ by
    by_cases hyx : y = x₀
    · rw [hyx]
    · exact (hr_lt y (hy.trans_lt hρ_lt_r) hyx).le
  by_cases hne : (Metric.sphere (0 : E) ρ).Nonempty
  · have hcont : Continuous (fun u : E ↦ φ (x₀ + u)) := hφ.comp (continuous_const.add continuous_id)
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : E) ρ).exists_isMinOn hne hcont.continuousOn
    have hu₀_norm : ‖u₀‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm; linarith
    have hlt : φ x₀ < φ (x₀ + u₀) :=
      hr_lt (x₀ + u₀) (by simpa [dist_eq_norm, hu₀_norm] using hρ_lt_r)
        (by simpa using hu₀_ne)
    refine ⟨ρ, hρ_pos, φ (x₀ + u₀) - φ x₀, sub_pos.mpr hlt, hρ_lt_R, hball, fun u hu ↦ ?_⟩
    have hu_mem : u ∈ Metric.sphere (0 : E) ρ := by
      simpa [Metric.mem_sphere, dist_zero_right] using hu
    linarith [show φ (x₀ + u₀) ≤ φ (x₀ + u) from isMinOn_iff.mp hu₀_min u hu_mem]
  · refine ⟨ρ, hρ_pos, 1, one_pos, hρ_lt_R, hball, fun u hu ↦ ?_⟩
    exact (hne ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hu⟩).elim

/-- **Translated Mountain Pass geometry from a strict local minimum.** On a proper real normed
additive group `E`, if `φ : E → ℝ` is continuous, `x₀` is a strict local minimizer of `φ`,
`x₁ ≠ x₀`, and `φ x₁ ≤ φ x₀`, then for every `R > 0` there exist `ρ ∈ (0, R)` and `α > 0` such
that `u ↦ φ (x₀ + u) - φ x₀` satisfies `TauCeti.HasMountainPassGeometry _ (x₁ - x₀) ρ α`. -/
theorem IsStrictLocalMin.exists_hasMountainPassGeometry {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {φ : E → ℝ} {x₀ x₁ : E} (hx₀ : IsStrictLocalMin φ x₀) (hφ : Continuous φ)
    (hne : x₁ ≠ x₀) (hle : φ x₁ ≤ φ x₀) {R : ℝ} (hR : 0 < R) :
    ∃ ρ > 0, ∃ α > 0, ρ < R ∧
      HasMountainPassGeometry (fun u : E ↦ φ (x₀ + u) - φ x₀) (x₁ - x₀) ρ α := by
  have hnorm_pos : 0 < ‖x₁ - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨ρ, hρ_pos, α, hα_pos, hρ_lt_min, -, hsphere⟩ :=
    hx₀.exists_sphere_barrier hφ (lt_min hR hnorm_pos)
  refine ⟨ρ, hρ_pos, α, hα_pos, hρ_lt_min.trans_le (min_le_left R ‖x₁ - x₀‖), ?_⟩
  rw [hasMountainPassGeometry_iff]
  refine ⟨hρ_pos, hα_pos, hρ_lt_min.trans_le (min_le_right R ‖x₁ - x₀‖), by simp, ?_,
    fun u hu ↦ by linarith [hsphere u hu]⟩
  simpa [add_sub_cancel] using sub_nonpos.mpr hle

/-- **Second-order translated Mountain Pass geometry.** On a proper real normed space `E`, if
`φ : E → ℝ` is continuous, `C²` at a critical point `x₀` with positive-definite Hessian
`fderiv ℝ (fderiv ℝ φ) x₀`, `x₁ ≠ x₀`, and `φ x₁ ≤ φ x₀`, then for every `R > 0` there exist
`ρ ∈ (0, R)` and `α > 0` giving `TauCeti.HasMountainPassGeometry` for `u ↦ φ (x₀ + u) - φ x₀` at
endpoint `x₁ - x₀`. -/
theorem exists_hasMountainPassGeometry_of_posDef_fderiv_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {φ : E → ℝ} {x₀ x₁ : E} (hφ_cont : Continuous φ)
    (hφ : ContDiffAt ℝ 2 φ x₀) (hcrit : fderiv ℝ φ x₀ = 0)
    (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) x₀ v v) (hne : x₁ ≠ x₀)
    (hle : φ x₁ ≤ φ x₀) {R : ℝ} (hR : 0 < R) :
    ∃ ρ > 0, ∃ α > 0, ρ < R ∧
      HasMountainPassGeometry (fun u : E ↦ φ (x₀ + u) - φ x₀) (x₁ - x₀) ρ α :=
  (isStrictLocalMin_of_fderiv_eq_zero_of_posDef_fderiv_fderiv hφ hcrit
    hpos).exists_hasMountainPassGeometry hφ_cont hne hle hR

end SphereBarrier

end CalculusOfVariations

namespace TauCeti

open CalculusOfVariations

/-! ### Non-minimality at Mountain-Pass levels and critical-point uniqueness -/

section MountainPassUniqueness

/-- **Mountain Pass critical point cannot be solely strict local minima.** Let `E` be a proper
real normed space and `φ : E → ℝ` be `C¹` satisfying `HasMountainPassGeometry φ e ρ α` and
`IsPalaisSmaleAt φ (originMountainPassLevel φ e)`. Then there exists a critical point `u` of `φ`
distinct from `0` and `e` at level `originMountainPassLevel φ e` that is *not* a strict local
minimum of `φ`. -/
theorem HasMountainPassGeometry.exists_critical_point_not_isStrictLocalMin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (hmp : HasMountainPassGeometry φ e ρ α) (hφ : ContDiff ℝ 1 φ)
    (hps : IsPalaisSmaleAt φ (originMountainPassLevel φ e)) :
    ∃ u : E, u ≠ 0 ∧ u ≠ e ∧ φ u = originMountainPassLevel φ e ∧ fderiv ℝ φ u = 0 ∧
      ¬ IsStrictLocalMin φ u := by
  classical
  let c : ℝ := originMountainPassLevel φ e
  change ∃ u : E, u ≠ 0 ∧ u ≠ e ∧ φ u = c ∧ fderiv ℝ φ u = 0 ∧ ¬ IsStrictLocalMin φ u
  by_contra! h_all
  have hc_pos : 0 < c := hmp.mountainPassLevel_pos hφ.continuous
  obtain ⟨hρ_pos, hα_pos, hρ_lt, hφ0_le, hφe_le, -⟩ := hasMountainPassGeometry_iff.mp hmp
  let Kc : Set E := {u : E | φ u = c ∧ fderiv ℝ φ u = 0}
  have hKc_min (u : E) (hu : u ∈ Kc) : IsStrictLocalMin φ u := by
    have hu0 : u ≠ 0 := fun h0 ↦ by linarith [h0 ▸ hu.1, hφ0_le, hc_pos]
    have hue : u ≠ e := fun he ↦ by linarith [he ▸ hu.1, hφe_le, hc_pos]
    exact h_all u hu0 hue hu.1 hu.2
  have hKc_seq : IsSeqCompact Kc := by
    intro u hu
    have hval_const : φ ∘ u = fun _ ↦ c := funext fun n ↦ (hu n).1
    have hdf_const : (fun n ↦ ‖fderiv ℝ φ (u n)‖) = fun _ ↦ 0 :=
      funext fun n ↦ by simp [(hu n).2]
    have hu_ps : IsPalaisSmaleSeqAt φ c u := isPalaisSmaleSeqAt_iff.mpr
      ⟨by simp [hval_const], by simp [hdf_const]⟩
    obtain ⟨x, σ, hσ, hlim⟩ := isPalaisSmaleAt_iff.mp hps u hu_ps
    have hsub := hu_ps.comp_strictMono hσ
    have hval : φ x = c :=
      tendsto_nhds_unique ((hφ.continuous.tendsto x).comp hlim) hsub.tendsto_apply
    have hdf : ‖fderiv ℝ φ x‖ = 0 := tendsto_nhds_unique
      (((hφ.continuous_fderiv one_ne_zero).norm.tendsto x).comp hlim) hsub.tendsto_norm_fderiv
    exact ⟨x, ⟨hval, norm_eq_zero.mp hdf⟩, σ, hσ, hlim⟩
  have hKc_cpt : IsCompact Kc := hKc_seq.isCompact
  have hbar (u : E) : ∃ r > 0, ∃ β > 0, u ∈ Kc →
      (∀ y : E, dist y u ≤ r → φ u ≤ φ y) ∧ (∀ w : E, ‖w‖ = r → φ u + β ≤ φ (u + w)) := by
    by_cases hu : u ∈ Kc
    · obtain ⟨r, hr, β, hβ, -, hball, hsphere⟩ :=
        (hKc_min u hu).exists_sphere_barrier hφ.continuous one_pos
      exact ⟨r, hr, β, hβ, fun _ ↦ ⟨hball, hsphere⟩⟩
    · exact ⟨1, one_pos, 1, one_pos, fun h ↦ (hu h).elim⟩
  choose r hr_pos β_pt hβ_pt_pos hbar_spec using hbar
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hKc_cpt.elim_finite_subcover_image
    (fun u _ ↦ Metric.isOpen_ball) (fun u hu ↦ mem_biUnion hu (Metric.mem_ball_self (hr_pos u)))
  let Fs : Finset E := hF_fin.toFinset
  let U : Set E := ⋃ u ∈ Fs, Metric.ball u (r u)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hKc_sub_U : Kc ⊆ U := fun u hu ↦ by
    obtain ⟨v, hvF, huv⟩ := mem_iUnion₂.mp (hF_cov hu)
    exact mem_iUnion₂.mpr ⟨v, hF_fin.mem_toFinset.mpr hvF, huv⟩
  let β : ℝ := if hne : Fs.Nonempty then Fs.inf' hne β_pt else 1
  have hβ_pos : 0 < β := by
    dsimp only [β]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun u _ ↦ hβ_pt_pos u
    · exact one_pos
  have hβ_le (u : E) (hu : u ∈ Fs) : β ≤ β_pt u := by
    dsimp only [β]
    split_ifs with hne
    · exact Finset.inf'_le β_pt hu
    · exact absurd ⟨u, hu⟩ hne
  -- Any Mountain Pass path with supremum `< c + β` avoids the barrier neighborhood `U`.
  have havoid {γ : C(Icc (0 : ℝ) 1, E)} (hγ : γ ∈ originMountainPassPaths e)
      (hsup : pathSupremum φ γ < c + β) (t : Icc (0 : ℝ) 1) : γ t ∉ U := by
    intro htU
    obtain ⟨u, huFs, htu⟩ := mem_iUnion₂.mp htU
    have huKc : u ∈ Kc := hF_sub (hF_fin.mem_toFinset.mp huFs)
    obtain ⟨hball, hsphere⟩ := hbar_spec u huKc
    have hγ0_eq : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 :=
      (mem_originMountainPassPaths_iff.mp hγ).1
    have hr_lt_dist0 : r u < dist (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) u := by
      by_contra! hle
      have hc_le : c ≤ φ (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) := huKc.1 ▸ hball _ hle
      rw [hγ0_eq] at hc_le
      linarith [hφ0_le, hc_pos]
    let g : ℝ → ℝ := fun s ↦ dist (γ (projIcc 0 1 zero_le_one s)) u
    have hg_cont : Continuous g := (γ.continuous.comp continuous_projIcc).dist continuous_const
    have hg0 : g 0 = dist (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) u := by
      change dist (γ (projIcc 0 1 zero_le_one 0)) u = _
      rw [projIcc_left]
    have hgt : g (t : ℝ) = dist (γ t) u := by
      change dist (γ (projIcc 0 1 zero_le_one (t : ℝ))) u = _
      rw [projIcc_of_mem zero_le_one t.2]
    have hmem : r u ∈ Icc (g (t : ℝ)) (g 0) := by
      rw [hgt, hg0]
      exact ⟨(Metric.mem_ball.mp htu).le, hr_lt_dist0.le⟩
    obtain ⟨s, hs_mem, hs_eq⟩ :=
      intermediate_value_Icc' t.2.1 hg_cont.continuousOn hmem
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs_mem.1, hs_mem.2.trans t.2.2⟩
    let s' : Icc (0 : ℝ) 1 := ⟨s, hs01⟩
    have hdist_eq : dist (γ s') u = r u := by
      have hs_proj : projIcc 0 1 zero_le_one s = s' := projIcc_of_mem zero_le_one hs01
      simpa [g, hs_proj] using hs_eq
    have hnorm_eq : ‖γ s' - u‖ = r u := by rwa [← dist_eq_norm]
    have hval_ge : c + β ≤ φ (γ s') := by
      have h1 := hsphere (γ s' - u) hnorm_eq
      rw [huKc.1, add_sub_cancel] at h1
      linarith [hβ_le u huFs]
    linarith [TauCeti.le_pathSupremum hφ.continuous γ s']
  -- Outside `U`, `(PS)_c` forces a uniform positive gradient lower bound near level `c`.
  have hps_gap : ∃ ε > 0, ∀ x ∈ Uᶜ, |φ x - c| ≤ ε → ε < ‖fderiv ℝ φ x‖ := by
    by_contra! hno
    choose x hx_compl hx_val hx_df using
      fun n : ℕ ↦ hno ((n : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity))
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    have hval_lim : Tendsto (φ ∘ x) atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ dist_nonneg)
        (fun n ↦ by simpa only [Function.comp_def, Real.dist_eq] using hx_val n)
    have hdf_lim : Tendsto (fun n ↦ ‖fderiv ℝ φ (x n)‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun _ ↦ norm_nonneg _) hx_df
    obtain ⟨x_star, σ, hσ, hlim⟩ :=
      isPalaisSmaleAt_iff.mp hps x (isPalaisSmaleSeqAt_iff.mpr ⟨hval_lim, hdf_lim⟩)
    have hx_star_compl : x_star ∈ Uᶜ :=
      hU_open.isClosed_compl.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ hx_compl (σ k))
    have hx_star_val : φ x_star = c := tendsto_nhds_unique
      ((hφ.continuous.tendsto x_star).comp hlim) (hval_lim.comp hσ.tendsto_atTop)
    have hx_star_df : ‖fderiv ℝ φ x_star‖ = 0 := tendsto_nhds_unique
      (((hφ.continuous_fderiv one_ne_zero).norm.tendsto x_star).comp hlim)
      (hdf_lim.comp hσ.tendsto_atTop)
    exact hx_star_compl (hKc_sub_U ⟨hx_star_val, norm_eq_zero.mp hx_star_df⟩)
  obtain ⟨ε, hε_pos, hgap_compl⟩ := hps_gap
  -- Run the Ekeland + tent-pseudogradient deformation inside `originMountainPassPaths e`.
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have hbdd : BddBelow (pathSupremum φ '' originMountainPassPaths e) :=
    hmp.bddBelow hφ.continuous
  let η : ℝ := min (ε / 2) (min (c / 2) (β / 2))
  have hη_pos : 0 < η := lt_min (half_pos hε_pos) (lt_min (half_pos hc_pos) (half_pos hβ_pos))
  let δ : ℝ := min (ε / 2) √η
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (Real.sqrt_pos.mpr hη_pos)
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  have hδ_sq_le : δ ^ 2 ≤ η :=
    (sq_le_sq' (by linarith [Real.sqrt_nonneg η]) (min_le_right _ _)).trans_eq
      (Real.sq_sqrt hη_pos.le)
  have hδ_sq_eps : δ ^ 2 ≤ ε / 2 := hδ_sq_le.trans (min_le_left _ _)
  have hδ_sq_c : δ ^ 2 ≤ c / 2 := hδ_sq_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_sq_β : δ ^ 2 ≤ β / 2 := hδ_sq_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨γ_init, hγ_init, -⟩ :=
    exists_isApproxMinOn (nonempty_mountainPassPaths e) hbdd
      (sq_pos_of_pos hδ_pos)
  obtain ⟨γ₀, hγ₀_mem, hγ₀_le, -, hγ₀_ek⟩ :=
    hγ_init.exists_ekeland (isClosed_minimaxPathSpace mountainPassBoundary (straightLinePath e))
      ((continuous_pathSupremum hφ.continuous).lowerSemicontinuous.lowerSemicontinuousOn _)
      hbdd (sq_pos_of_pos hδ_pos) hδ_pos
  have hslope_eq : δ ^ 2 / δ = δ := by rw [sq, mul_div_cancel_right₀ δ hδ_pos.ne']
  rw [hslope_eq] at hγ₀_le
  have hc_le_γ₀ : c ≤ pathSupremum φ γ₀ :=
    mountainPassLevel_le_pathSupremum hφ.continuous hγ₀_mem
  have hγ₀_upper : pathSupremum φ γ₀ ≤ c + δ ^ 2 := by
    have hinit : pathSupremum φ γ_init ≤ c + δ ^ 2 := hγ_init.le_sInf_add
    linarith [mul_nonneg hδ_pos.le (dist_nonneg (x := γ₀) (y := γ_init))]
  have hγ₀_avoid : ∀ t : Icc (0 : ℝ) 1, γ₀ t ∉ U :=
    havoid hγ₀_mem (by linarith)
  let A : Set (Icc (0 : ℝ) 1) := {t : Icc (0 : ℝ) 1 | pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ t)}
  have hA_closed : IsClosed A := isClosed_le continuous_const (hφ.continuous.comp γ₀.continuous)
  have hA_disj : Disjoint A mountainPassBoundary := by
    rw [disjoint_left]
    intro t htA htB
    have h1 : pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ t) := htA
    obtain ⟨h0, h1e⟩ := mem_originMountainPassPaths_iff.mp hγ₀_mem
    have hbd_le : φ (γ₀ t) ≤ 0 := by
      rcases mem_mountainPassBoundary_iff.mp htB with ht0 | ht1
      · have hteq : t = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht0
        rw [hteq, h0]; exact hφ0_le
      · have hteq : t = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht1
        rw [hteq, h1e]; exact hφe_le
    linarith
  have hA_grad (t : Icc (0 : ℝ) 1) (ht : t ∈ A) : (3 / 2 : ℝ) * δ < ‖fderiv ℝ φ (γ₀ t)‖ := by
    have hlow : pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ t) := ht
    have hhigh : φ (γ₀ t) ≤ pathSupremum φ γ₀ := TauCeti.le_pathSupremum hφ.continuous γ₀ t
    have hband : |φ (γ₀ t) - c| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [hgap_compl (γ₀ t) (hγ₀_avoid t) hband]
  have hG_cont : Continuous (fun t : Icc (0 : ℝ) 1 ↦ fderiv ℝ φ (γ₀ t)) :=
    (hφ.continuous_fderiv one_ne_zero).comp γ₀.continuous
  obtain ⟨W, hW_K₀, hW_norm, hW_desc, hW_steep⟩ :=
    exists_tent_pseudogradient isClosed_mountainPassBoundary hA_closed.isCompact hA_disj hG_cont
      (by positivity) hA_grad
  obtain ⟨t, ht_pos, ht_deform⟩ :=
    exists_pathSupremum_add_smul_le hφ hδ_pos hW_desc fun w hw ↦ by linarith [hW_steep w hw]
  have hγ₁_mem : γ₀ + t • W ∈ originMountainPassPaths e :=
    add_smul_mem_minimaxPathSpace hγ₀_mem hW_K₀ t
  have hdist_le : dist (γ₀ + t • W) γ₀ ≤ t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact mul_le_of_le_one_right ht_pos.le ((ContinuousMap.norm_le W zero_le_one).mpr hW_norm)
  have hek_le : pathSupremum φ γ₀ ≤ pathSupremum φ (γ₀ + t • W) + δ * dist (γ₀ + t • W) γ₀ := by
    rcases eq_or_ne (γ₀ + t • W) γ₀ with heq | hne
    · rw [heq]; simp
    · have hlt := hγ₀_ek (γ₀ + t • W) hγ₁_mem hne; rw [hslope_eq] at hlt; exact hlt.le
  linarith [mul_le_mul_of_nonneg_left hdist_le hδ_pos.le, mul_pos hδ_pos ht_pos]

/-- **Two strict local minima produce a third non-strict-local-minimum critical point.** On a
proper real normed space `E`, if `φ : E → ℝ` is `C¹`, satisfies `TauCeti.IsPalaisSmale φ`, and
possesses two distinct strict local minima `x₀ ≠ x₁`, then `φ` possesses a third critical point
`x₂` with `φ x₂ > max (φ x₀) (φ x₁)` such that `¬ CalculusOfVariations.IsStrictLocalMin φ x₂`. -/
theorem exists_critical_point_not_isStrictLocalMin_of_two_isStrictLocalMin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {φ : E → ℝ} {x₀ x₁ : E}
    (hφ : ContDiff ℝ 1 φ) (hps : IsPalaisSmale φ) (hx₀ : IsStrictLocalMin φ x₀)
    (hx₁ : IsStrictLocalMin φ x₁) (hne : x₀ ≠ x₁) :
    ∃ x₂ : E, x₂ ≠ x₀ ∧ x₂ ≠ x₁ ∧ max (φ x₀) (φ x₁) < φ x₂ ∧ fderiv ℝ φ x₂ = 0 ∧
      ¬ IsStrictLocalMin φ x₂ := by
  suffices hmain : ∀ {a b : E}, IsStrictLocalMin φ a → a ≠ b → φ b ≤ φ a →
      ∃ x₂ : E, x₂ ≠ a ∧ x₂ ≠ b ∧ φ a < φ x₂ ∧ fderiv ℝ φ x₂ = 0 ∧ ¬ IsStrictLocalMin φ x₂ by
    rcases le_total (φ x₁) (φ x₀) with hle | hle
    · obtain ⟨x₂, ha, hb, hgt, hdf, hnot⟩ := hmain hx₀ hne hle
      exact ⟨x₂, ha, hb, by simpa [max_eq_left hle] using hgt, hdf, hnot⟩
    · obtain ⟨x₂, hb, ha, hgt, hdf, hnot⟩ := hmain hx₁ hne.symm hle
      exact ⟨x₂, ha, hb, by simpa [max_eq_right hle] using hgt, hdf, hnot⟩
  intro a b ha hne_ab hba
  obtain ⟨ρ, hρ_pos, α, hα_pos, -, hmp⟩ :=
    ha.exists_hasMountainPassGeometry hφ.continuous hne_ab.symm hba one_pos
  let ψ : E → ℝ := fun u ↦ φ (a + u) - φ a
  have hψ : ContDiff ℝ 1 ψ :=
    (hφ.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hψ_ps : IsPalaisSmale ψ := (isPalaisSmale_comp_add_left_sub_iff φ a (φ a)).mpr hps
  obtain ⟨u, hu0, hue, hu_val, hu_df, hu_not⟩ :=
    hmp.exists_critical_point_not_isStrictLocalMin hψ (hψ_ps.isPalaisSmaleAt _)
  have hlevel_pos : 0 < originMountainPassLevel ψ (b - a) := hmp.mountainPassLevel_pos hψ.continuous
  have hnot_min : ¬ IsStrictLocalMin φ (a + u) := fun hmin ↦
    hu_not ((isStrictLocalMin_comp_add_left_sub_iff φ a (φ a) u).mpr hmin)
  have hu_df' : fderiv ℝ φ (a + u) = 0 := by
    have hsub : fderiv ℝ ψ u = fderiv ℝ φ (a + u) := by
      have hdiff : DifferentiableAt ℝ (fun v ↦ φ (a + v)) u :=
        (hφ.differentiable one_ne_zero (a + u)).comp u
          ((differentiableAt_const a).add differentiableAt_id)
      have heq : ψ = (fun v ↦ φ (a + v)) - fun _ ↦ φ a := rfl
      rw [heq, fderiv_sub hdiff (differentiableAt_const (φ a)), fderiv_const_apply, sub_zero,
        fderiv_comp_add_left]
    rwa [hsub] at hu_df
  refine ⟨a + u, fun h ↦ hu0 (by simpa using congrArg (· - a) h),
    fun h ↦ hue (by simpa using congrArg (· - a) h), ?_, hu_df', hnot_min⟩
  have hψu : ψ u = originMountainPassLevel ψ (b - a) := hu_val
  dsimp only [ψ] at hψu
  linarith

/-- **Mountain-Pass uniqueness theorem (`C¹` strict-local-minima form).** On a proper real normed
space `E`, if `φ : E → ℝ` is `C¹`, coercive (`Tendsto φ (cobounded E) atTop`), and every critical
point of `φ` is a strict local minimum, then `φ` has a unique critical point
(`∃! x, fderiv ℝ φ x = 0`), which is also its unique strict global minimizer. -/
theorem exists_unique_critical_point_is_strict_global_min_of_isStrictLocalMin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcoerc : Tendsto φ (cobounded E) atTop)
    (hmin : ∀ x : E, fderiv ℝ φ x = 0 → IsStrictLocalMin φ x) :
    ∃ x₀ : E, (∀ x : E, fderiv ℝ φ x = 0 ↔ x = x₀) ∧ ∀ y : E, y ≠ x₀ → φ x₀ < φ y := by
  obtain ⟨x₀, hx₀_min⟩ := exists_isMinOn_univ_of_tendsto_cobounded hφ.continuous hcoerc
  have hx₀_crit : fderiv ℝ φ x₀ = 0 := (hx₀_min.isLocalMin univ_mem).fderiv_eq_zero
  have hps : IsPalaisSmale φ := isPalaisSmale_of_tendsto_cobounded hcoerc
  have huniq : ∀ x : E, fderiv ℝ φ x = 0 ↔ x = x₀ := fun x ↦ ⟨fun hx ↦ by
    by_contra hne
    obtain ⟨x₂, -, -, -, hdf₂, hnot₂⟩ :=
      exists_critical_point_not_isStrictLocalMin_of_two_isStrictLocalMin hφ hps
        (hmin x hx) (hmin x₀ hx₀_crit) hne
    exact hnot₂ (hmin x₂ hdf₂), fun h ↦ h ▸ hx₀_crit⟩
  refine ⟨x₀, huniq, fun y hy ↦ ?_⟩
  have hle : φ x₀ ≤ φ y := hx₀_min (mem_univ y)
  refine lt_of_le_of_ne hle fun heq ↦ hy ?_
  have hy_min : IsMinOn φ univ y := fun z _ ↦ heq.symm.trans_le (hx₀_min (mem_univ z))
  exact (huniq y).mp (hy_min.isLocalMin univ_mem).fderiv_eq_zero

/-- **Mountain-Pass critical-point uniqueness (`∃!`, `C¹` strict-local-minima form).** -/
theorem existsUnique_fderiv_eq_zero_of_isStrictLocalMin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcoerc : Tendsto φ (cobounded E) atTop)
    (hmin : ∀ x : E, fderiv ℝ φ x = 0 → IsStrictLocalMin φ x) :
    ∃! x : E, fderiv ℝ φ x = 0 := by
  obtain ⟨x₀, huniq, -⟩ :=
    exists_unique_critical_point_is_strict_global_min_of_isStrictLocalMin hφ hcoerc hmin
  exact ⟨x₀, (huniq x₀).mpr rfl, fun x hx ↦ (huniq x).mp hx⟩

/-- **Mountain-Pass uniqueness theorem (`C²` positive-definite Hessian form).** On a proper real
normed space `E`, if `φ : E → ℝ` is `C²`, coercive (`Tendsto φ (cobounded E) atTop`), and every
critical point has strictly positive-definite second Fréchet derivative, then `φ` has a unique
critical point `x₀`, which is also its unique strict global minimizer. -/
theorem exists_unique_critical_point_is_strict_global_min_of_posDef_second_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hcoerc : Tendsto φ (cobounded E) atTop)
    (hpos : ∀ x : E, fderiv ℝ φ x = 0 → ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) x v v) :
    ∃ x₀ : E, (∀ x : E, fderiv ℝ φ x = 0 ↔ x = x₀) ∧ ∀ y : E, y ≠ x₀ → φ x₀ < φ y :=
  exists_unique_critical_point_is_strict_global_min_of_isStrictLocalMin
    (hφ.of_le one_le_two) hcoerc
    fun x hx ↦ isStrictLocalMin_of_fderiv_eq_zero_of_posDef_fderiv_fderiv
      hφ.contDiffAt hx (hpos x hx)

/-- **Mountain-Pass critical-point uniqueness (`∃!`, `C²` positive-definite Hessian form).** -/
theorem existsUnique_fderiv_eq_zero_of_posDef_second_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hcoerc : Tendsto φ (cobounded E) atTop)
    (hpos : ∀ x : E, fderiv ℝ φ x = 0 → ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) x v v) :
    ∃! x : E, fderiv ℝ φ x = 0 :=
  existsUnique_fderiv_eq_zero_of_isStrictLocalMin (hφ.of_le one_le_two) hcoerc
    fun x hx ↦ isStrictLocalMin_of_fderiv_eq_zero_of_posDef_fderiv_fderiv
      hφ.contDiffAt hx (hpos x hx)

end MountainPassUniqueness

/-! ### Domain-authentic positive, negative, and hypothesis-sharpness witnesses -/

section Witnesses

/-- **Positive strict-local-min witness:** `x ↦ ‖x‖ ^ 2` has a strict local minimum at `0` on any
normed additive group. -/
theorem isStrictLocalMin_norm_sq_zero (E : Type*) [NormedAddCommGroup E] :
    IsStrictLocalMin (fun x : E ↦ ‖x‖ ^ 2) 0 := by
  rw [isStrictLocalMin_iff_eventually_ball]
  refine ⟨1, one_pos, fun y _ hy ↦ ?_⟩
  simpa using sq_pos_of_pos (norm_pos_iff.mpr hy)

/-- **Negative strict-local-min witness:** on any nontrivial real normed space, constant functionals
never have a strict local minimum at any point. -/
theorem not_isStrictLocalMin_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (c : ℝ) (x₀ : E) : ¬ IsStrictLocalMin (fun _ : E ↦ c) x₀ := by
  intro h
  obtain ⟨r, hr, hlt⟩ := isStrictLocalMin_iff_eventually_ball.mp h
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let u : E := (r / (2 * ‖v₀‖)) • v₀
  have hu_norm : ‖u‖ = r / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (by positivity))]
    field_simp [hv₀_pos.ne']
  have hu_pos : 0 < ‖u‖ := hu_norm ▸ half_pos hr
  have hu_lt : dist (x₀ + u) x₀ < r := by
    rw [dist_eq_norm, add_sub_cancel_left, hu_norm]
    exact half_lt_self hr
  have hne : x₀ + u ≠ x₀ := by simpa using norm_pos_iff.mp hu_pos
  exact (hlt (x₀ + u) hu_lt hne).false

/-- **Active positive witness for Mountain-Pass critical-point uniqueness:** on any proper real
inner product space `E`, `φ x = ‖x‖ ^ 2` satisfies `ContDiff ℝ 2 φ`, coercivity,
positive-definite second Fréchet derivative at every critical point, unique critical point `0`,
strict global minimality at `0`, and `IsStrictLocalMin φ 0`. -/
theorem exists_unique_critical_point_norm_sq_witness (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] :
    ∃ φ : E → ℝ, ContDiff ℝ 2 φ ∧ Tendsto φ (cobounded E) atTop ∧
      (∀ x : E, fderiv ℝ φ x = 0 → ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) x v v) ∧
      IsStrictLocalMin φ 0 ∧ (∃! x : E, fderiv ℝ φ x = 0) ∧ ∀ y : E, y ≠ 0 → φ 0 < φ y := by
  let φ : E → ℝ := fun x ↦ ‖x‖ ^ 2
  have hφ : ContDiff ℝ 2 φ := contDiff_id.norm_sq ℝ
  have hcoerc : Tendsto φ (cobounded E) atTop := by
    have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact hsq.comp (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id)
  have hfderiv1 (x : E) : fderiv ℝ φ x = (2 : ℝ) • innerSL ℝ x := by
    ext v
    simp [φ, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv, two_smul]
  have hfderiv2 (x : E) : fderiv ℝ (fderiv ℝ φ) x =
      (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
    have hlin : HasFDerivAt (fun z : E ↦ (2 : ℝ) • innerSL ℝ z)
        ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) x :=
      ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).hasFDerivAt
    have heq : fderiv ℝ φ = fun z : E ↦ (2 : ℝ) • innerSL ℝ z := funext hfderiv1
    rw [heq, hlin.fderiv]
  have hpos : ∀ x : E, fderiv ℝ φ x = 0 → ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) x v v := by
    intro x _ v hv
    rw [hfderiv2 x]
    simp only [smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact mul_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr hv))
  refine ⟨φ, hφ, hcoerc, hpos, isStrictLocalMin_norm_sq_zero E,
    existsUnique_fderiv_eq_zero_of_posDef_second_fderiv hφ hcoerc hpos, fun y hy ↦ ?_⟩
  simpa [φ] using sq_pos_of_pos (norm_pos_iff.mpr hy)

/-- Concrete Euclidean specialization of `TauCeti.exists_unique_critical_point_norm_sq_witness` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_unique_critical_point_norm_sq_euclidean_fin_two :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 φ ∧ Tendsto φ (cobounded _) atTop ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ φ x = 0 →
        ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) x v v) ∧
      IsStrictLocalMin φ 0 ∧ (∃! x : EuclideanSpace ℝ (Fin 2), fderiv ℝ φ x = 0) ∧
      ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 → φ 0 < φ y :=
  exists_unique_critical_point_norm_sq_witness (EuclideanSpace ℝ (Fin 2))

/-- **Hypothesis-sharpness witness (dropping positive-definiteness at all critical points):** the
coercive `C²` double-well functional `φ x = (1 / 4) * x ^ 4 - (1 / 2) * x ^ 2` on `ℝ` has two
distinct strict local minima at `-1` and `1` and a third critical point at `0` that is a local
maximum (`¬ IsStrictLocalMin φ 0`), refuting `∃! x, fderiv ℝ φ x = 0`. -/
theorem exists_coercive_doubleWell_two_strictLocalMin_witness :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ Tendsto φ (cobounded ℝ) atTop ∧
      IsStrictLocalMin φ (-1) ∧ IsStrictLocalMin φ 1 ∧
      fderiv ℝ φ 0 = 0 ∧ ¬ IsStrictLocalMin φ 0 ∧ ¬ ∃! x : ℝ, fderiv ℝ φ x = 0 := by
  let φ : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x ^ 4 - (1 / 2 : ℝ) * x ^ 2
  have hφ : ContDiff ℝ 2 φ :=
    (contDiff_const.mul (contDiff_id.pow 4)).sub (contDiff_const.mul (contDiff_id.pow 2))
  have hcoerc : Tendsto φ (cobounded ℝ) atTop := by
    have hnorm : Tendsto (fun x : ℝ ↦ ‖x‖ ^ 2) (cobounded ℝ) atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id)
    have hge : ∀ᶠ x in cobounded ℝ, (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ φ x := by
      filter_upwards [Filter.hasBasis_cobounded_norm.eventually_iff.mpr ⟨2, trivial, fun x hx ↦ hx⟩]
        with x hx
      have hsq : 4 ≤ x ^ 2 := by
        nlinarith [sq_abs x,
          show (2 : ℝ) ≤ |x| by simpa [Real.norm_eq_abs] using hx]
      rw [show (1 / 4 : ℝ) * ‖x‖ ^ 2 = (1 / 4 : ℝ) * x ^ 2 by simp]
      dsimp only [φ]
      nlinarith [sq_nonneg x]
    exact tendsto_atTop_mono' _ hge (hnorm.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 4))
  have hd (x : ℝ) : HasDerivAt φ (x ^ 3 - x) x := by
    have h4 : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ 4) (x ^ 3) x := by
      convert (hasDerivAt_pow 4 x).const_mul (1 / 4 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
      convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1; ring
    exact h4.sub h2
  have hfderiv1 (x : ℝ) : fderiv ℝ φ x = (x ^ 3 - x) • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [(hd x).hasFDerivAt.fderiv]
  have hfderiv2 (x : ℝ) : fderiv ℝ (fderiv ℝ φ) x =
      (ContinuousLinearMap.toSpanSingleton ℝ (3 * x ^ 2 - 1)).smulRight
        (ContinuousLinearMap.id ℝ ℝ) := by
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 3 - y) (3 * x ^ 2 - 1) x :=
      (hasDerivAt_pow 3 x).fun_sub (hasDerivAt_id' x)
    have hdf : HasFDerivAt (fun y : ℝ ↦ (y ^ 3 - y) • ContinuousLinearMap.id ℝ ℝ)
        ((ContinuousLinearMap.toSpanSingleton ℝ (3 * x ^ 2 - 1)).smulRight
          (ContinuousLinearMap.id ℝ ℝ)) x :=
      (hd1.hasFDerivAt).smul_const (ContinuousLinearMap.id ℝ ℝ)
    rw [show fderiv ℝ φ = fun y : ℝ ↦ (y ^ 3 - y) • ContinuousLinearMap.id ℝ ℝ from funext hfderiv1,
      hdf.fderiv]
  have hmin_neg : IsStrictLocalMin φ (-1) :=
    isStrictLocalMin_of_fderiv_eq_zero_of_posDef_fderiv_fderiv hφ.contDiffAt
      (by rw [hfderiv1]; norm_num) fun v hv ↦ by
        rw [hfderiv2]
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        norm_num
        nlinarith [sq_pos_of_ne_zero hv]
  have hmin_pos : IsStrictLocalMin φ 1 :=
    isStrictLocalMin_of_fderiv_eq_zero_of_posDef_fderiv_fderiv hφ.contDiffAt
      (by rw [hfderiv1]; norm_num) fun v hv ↦ by
        rw [hfderiv2]
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        norm_num
        nlinarith [sq_pos_of_ne_zero hv]
  have h0_crit : fderiv ℝ φ 0 = 0 := by rw [hfderiv1]; norm_num
  have h0_not_min : ¬ IsStrictLocalMin φ 0 := by
    intro h0
    obtain ⟨r, hr, hlt⟩ := isStrictLocalMin_iff_eventually_ball.mp h0
    let y : ℝ := min (r / 2) (1 / 2)
    have hy_pos : 0 < y := lt_min (half_pos hr) (by norm_num)
    have hy_dist : dist y 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hy_gt := hlt y hy_dist hy_pos.ne'
    have hy_le : y ≤ 1 / 2 := min_le_right _ _
    have hsq_le : y ^ 2 ≤ 1 / 4 := by nlinarith [hy_le, hy_pos]
    dsimp only [φ] at hy_gt
    have h0_val : (1 / 4 : ℝ) * 0 ^ 4 - (1 / 2 : ℝ) * 0 ^ 2 = 0 := by norm_num
    nlinarith [sq_pos_of_pos hy_pos]
  have hnot_uniq : ¬ ∃! x : ℝ, fderiv ℝ φ x = 0 := by
    rintro ⟨x_u, -, hx_u⟩
    have h1 : (1 : ℝ) = x_u := hx_u 1 (by dsimp only; rw [hfderiv1]; norm_num)
    have h2 : (-1 : ℝ) = x_u := hx_u (-1) (by dsimp only; rw [hfderiv1]; norm_num)
    linarith
  exact ⟨φ, hφ, hcoerc, hmin_neg, hmin_pos, h0_crit, h0_not_min, hnot_uniq⟩

/-- **Hypothesis-sharpness witness (dropping coercivity):** `φ x = Real.exp x` on `ℝ` is `C²` and
vacuously has positive-definite second derivative at all critical points (having none), yet fails
`Tendsto φ (cobounded ℝ) atTop` and fails `∃! x, fderiv ℝ φ x = 0`. -/
theorem exists_exp_posDef_vacuous_not_existsUnique_witness :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧
      (∀ x : ℝ, fderiv ℝ φ x = 0 → ∀ v : ℝ, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) x v v) ∧
      ¬ Tendsto φ (cobounded ℝ) atTop ∧ ¬ ∃! x : ℝ, fderiv ℝ φ x = 0 := by
  let φ : ℝ → ℝ := Real.exp
  have hcrit_none : ∀ x : ℝ, fderiv ℝ φ x ≠ 0 := fun x hx ↦ by
    have h1 : fderiv ℝ φ x 1 = Real.exp x := by
      simp [φ, (Real.hasDerivAt_exp x).hasFDerivAt.fderiv]
    rw [hx, zero_apply] at h1
    exact (Real.exp_pos x).ne h1
  refine ⟨φ, Real.contDiff_exp, fun x hx ↦ (hcrit_none x hx).elim, fun hcoerc ↦ ?_, ?_⟩
  · obtain ⟨R, hR⟩ := isBounded_sublevel_of_tendsto_cobounded hcoerc 1
    have hexp_le : Real.exp (-|R| - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg R])
    have hnorm := hR (-|R| - 1) hexp_le
    rw [Real.norm_eq_abs, abs_of_neg (by linarith [abs_nonneg R])] at hnorm
    linarith [le_abs_self R]
  · rintro ⟨x, hx, -⟩
    exact hcrit_none x hx

end Witnesses

end TauCeti
