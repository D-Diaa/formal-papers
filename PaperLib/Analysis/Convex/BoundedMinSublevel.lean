/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Convex.Continuous

/-!
# Bounded-Argmin Coercivity, Compact Sublevels, and Sublevel Angle–Norm Bounds

This module develops global coercivity, sublevel compactness, subdifferential existence, and
sublevel gradient-angle bounds for globally convex functions with nonempty bounded global minimizer
sets:

1. **Bounded-argmin radial coercivity and sublevel compactness**:
   - On a nontrivial finite-dimensional real normed space, if `f : E → ℝ` is convex on `Set.univ`,
     attains a global minimum at `x₀`, and has a bounded set of global minimizers, then `f` grows
     at least linearly along rays away from `x₀` outside a ball
     (`Convex.exists_radial_linear_lower_bound_of_isBounded_argmin`).
   - Consequently, without any `[Nontrivial E]` or local strict convexity assumption, every sublevel
     set `{x : E | f x ≤ C}` is bounded (`Convex.isBounded_sublevel_of_isBounded_argmin`) and
     compact (`Convex.isCompact_sublevel_of_isBounded_argmin`), `f` is coercive along the
     cocompact filter (`Convex.tendsto_cocompact_atTop_of_isBounded_argmin`), and the
     excess-sublevel radius `Convex.sublevelExcessRadius f x₀ ε` bounds sublevels and satisfies
     `ε / L ≤ sublevelExcessRadius f x₀ ε` under `HasBoundedSubgradOn Set.univ f L`.

2. **Hilbert subdifferential existence and sublevel angle–norm bounds**:
   - Bridging `TauCeti.nonempty_subdifferential_ite` via `(InnerProductSpace.toDual ℝ E).symm`
     establishes nonemptiness of `Optimization.hilbertSubdiff` at interior continuity points of
     globally convex functions on Hilbert spaces
     (`Optimization.nonempty_hilbertSubdiff_at_of_convexOn`,
     `Optimization.isSubdifferentiableOn_of_convexOn`) and unconditionally in finite dimension
     (`Optimization.isSubdifferentiableOn_of_finiteDimensional`).
   - Whenever the `ε`-sublevel `{y | f y ≤ f x₀ + ε}` is contained in `Metric.closedBall x₀ δ`,
     forward secant monotonicity and the intermediate value theorem yield the radial slope bound
     `ε / δ ≤ (f x - f x₀) / ‖x - x₀‖` (`Convex.div_le_sub_div_norm_of_sublevel_subset_closedBall`),
     subgradient norm lower bound `ε / δ ≤ ‖g‖` (`Convex.div_le_norm_of_mem_hilbertSubdiff`),
     Lipschitz–radius product bound `ε ≤ L * δ` (`Convex.le_mul_of_sublevel_subset_closedBall`),
     explicit acute angle bound `InnerProductGeometry.angle (-g) (x₀ - x) ≤ arccos (ε / (L * δ))`
     (`Convex.angle_neg_sub_le_arccos_of_sublevel_subset`), and a uniform acute angle bound across
     all global minimizers when the argmin set is nonempty and bounded
     (`Convex.exists_angle_neg_sub_le_of_isBounded_argmin`).

3. **Non-vacuity and sharpness witnesses**:
   - The pseudo-Huber objective `x ↦ Real.sqrt (1 + ‖x - c‖ ^ 2)` on `EuclideanSpace ℝ (Fin 2)`
     has singleton argmin `{c}`, `1`-bounded subgradients, compact sublevels, and an explicit acute
     sublevel angle bound (`Convex.pseudoHuber_convexOn_and_argmin`,
     `Convex.pseudoHuber_hasBoundedSubgradOn_and_compact_sublevel`,
     `Convex.pseudoHuber_sublevel_angle_bound`).
   - The degenerate quadratic `x ↦ (x.ofLp 0) ^ 2` on `EuclideanSpace ℝ (Fin 2)` has nonempty
     unbounded argmin and non-compact sublevels for all `C ≥ 0`
     (`Convex.coord_sq_unbounded_argmin_and_not_isCompact_sublevel`).

## Main declarations

* `Convex.exists_radial_linear_lower_bound_of_isBounded_argmin`,
  `Convex.isBounded_sublevel_of_isBounded_argmin`, `Convex.isCompact_sublevel_of_isBounded_argmin`,
  `Convex.tendsto_cocompact_atTop_of_isBounded_argmin`
* `Convex.sublevelExcessRadius`, `Convex.sublevelExcessRadius_def`,
  `Convex.sublevelExcessRadius_nonneg`, `Convex.norm_sub_le_sublevelExcessRadius`,
  `Convex.sublevel_subset_closedBall_sublevelExcessRadius`,
  `Convex.sublevelExcessRadius_pos_of_hasBoundedSubgradOn`
* `Optimization.nonempty_hilbertSubdiff_at_of_convexOn`,
  `Optimization.isSubdifferentiableOn_of_convexOn`,
  `Optimization.isSubdifferentiableOn_of_finiteDimensional`
* `Convex.div_le_sub_div_norm_of_sublevel_subset_closedBall`,
  `Convex.div_le_norm_of_mem_hilbertSubdiff`, `Convex.le_mul_of_sublevel_subset_closedBall`,
  `Convex.angle_neg_sub_le_arccos_of_sublevel_subset`,
  `Convex.exists_angle_neg_sub_le_of_isBounded_argmin`
* `Convex.pseudoHuber_convexOn_and_argmin`,
  `Convex.pseudoHuber_hasBoundedSubgradOn_and_compact_sublevel`,
  `Convex.pseudoHuber_sublevel_angle_bound`,
  `Convex.coord_sq_unbounded_argmin_and_not_isCompact_sublevel`
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Bounded-argmin radial coercivity, compact sublevels, and sublevel radius -/

namespace Convex

section Coercivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Bounded-argmin radial coercivity**: if `f : E → ℝ` is globally convex on a nontrivial
finite-dimensional real normed space, attains a global minimum at `x₀`, and has a bounded set of
global minimizers, then there exist `c > 0` and `R > 0` such that
`f x₀ + c * ‖x - x₀‖ ≤ f x` whenever `R ≤ ‖x - x₀‖`. -/
theorem exists_radial_linear_lower_bound_of_isBounded_argmin [Nontrivial E] {f : E → ℝ} {x₀ : E}
    (hf : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ x₀)
    (hbdd : Bornology.IsBounded {x : E | IsMinOn f Set.univ x}) :
    ∃ c > 0, ∃ R > 0, ∀ x : E, R ≤ ‖x - x₀‖ → f x₀ + c * ‖x - x₀‖ ≤ f x := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hbdd
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hball_argmin : {x : E | IsMinOn f Set.univ x} ⊆ Metric.ball x₀ R := fun y hy ↦ by
    have hy0 : dist y x₀ ≤ R₀ := hR₀ hy
    rw [Metric.mem_ball]
    linarith [le_max_left R₀ 0]
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (isCompact_sphere x₀ R).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hR_pos.le) hcont.continuousOn
  have hy₀_not_min : ¬ IsMinOn f Set.univ y₀ := fun hmin_y₀ ↦ by
    have hy₀_ball := hball_argmin hmin_y₀
    rw [Metric.mem_ball] at hy₀_ball
    rw [Metric.mem_sphere] at hy₀_mem
    linarith
  have hle_y₀ : f x₀ ≤ f y₀ := hmin (mem_univ y₀)
  have hlt_y₀ : f x₀ < f y₀ := lt_of_le_of_ne hle_y₀ fun heq ↦
    hy₀_not_min fun z hz ↦ by rw [← heq]; exact hmin hz
  set δ : ℝ := f y₀ - f x₀
  have hδ_pos : 0 < δ := sub_pos.mpr hlt_y₀
  refine ⟨δ / R, div_pos hδ_pos hR_pos, R, hR_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x - x₀‖ := hR_pos.trans_le hx
  set t : ℝ := R / ‖x - x₀‖
  have ht_pos : 0 < t := div_pos hR_pos hx_pos
  have ht_le : t ≤ 1 := (div_le_one hx_pos).mpr hx
  set u : E := (1 - t) • x₀ + t • x
  have hu_sphere : u ∈ Metric.sphere x₀ R := by
    rw [Metric.mem_sphere, dist_eq_norm, show u - x₀ = t • (x - x₀) by dsimp [u]; module,
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ R hx_pos.ne'
  have hy₀_le : f y₀ ≤ f u := hy₀_min hu_sphere
  have hconv_u : f u ≤ (1 - t) * f x₀ + t * f x := by
    simpa [u, smul_eq_mul] using
      hf.2 (mem_univ x₀) (mem_univ x) (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
  have hmul : δ * ‖x - x₀‖ ≤ R * (f x - f x₀) := by
    have h1 := mul_le_mul_of_nonneg_right (show δ ≤ t * (f x - f x₀) by linarith) hx_pos.le
    rwa [show t * (f x - f x₀) * ‖x - x₀‖ = R * (f x - f x₀) by
      dsimp [t]; field_simp [hx_pos.ne']] at h1
  have hdiv : δ / R * ‖x - x₀‖ ≤ f x - f x₀ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR_pos]; linarith
  linarith

/-- Every sublevel set `{x : E | f x ≤ C}` is bounded when `f : E → ℝ` is globally convex on a
finite-dimensional real normed space and has a nonempty bounded set of global minimizers. -/
theorem isBounded_sublevel_of_isBounded_argmin {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hne : {x : E | IsMinOn f Set.univ x}.Nonempty)
    (hbdd : Bornology.IsBounded {x : E | IsMinOn f Set.univ x}) (C : ℝ) :
    Bornology.IsBounded {x : E | f x ≤ C} := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact (Set.Subsingleton.isCompact subsingleton_of_subsingleton).isBounded
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨c, hc, R, _, hbound⟩ := exists_radial_linear_lower_bound_of_isBounded_argmin hf hx₀ hbdd
  rw [Metric.isBounded_iff_subset_closedBall x₀]
  refine ⟨max R ((C - f x₀) / c), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_cases hxR : ‖x - x₀‖ ≤ R
  · exact hxR.trans (le_max_left _ _)
  · push Not at hxR
    have hle : f x₀ + c * ‖x - x₀‖ ≤ C := (hbound x hxR.le).trans hx
    exact ((le_div_iff₀ hc).mpr (by linarith)).trans (le_max_right _ _)

/-- Every sublevel set `{x : E | f x ≤ C}` is compact when `f : E → ℝ` is globally convex on a
finite-dimensional real normed space and has a nonempty bounded set of global minimizers. -/
theorem isCompact_sublevel_of_isBounded_argmin {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hne : {x : E | IsMinOn f Set.univ x}.Nonempty)
    (hbdd : Bornology.IsBounded {x : E | IsMinOn f Set.univ x}) (C : ℝ) :
    IsCompact {x : E | f x ≤ C} := by
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const)
    (isBounded_sublevel_of_isBounded_argmin hf hne hbdd C)

/-- A globally convex function on a finite-dimensional real normed space with a nonempty bounded
set of global minimizers tends to `+∞` along `Filter.cocompact E`. -/
theorem tendsto_cocompact_atTop_of_isBounded_argmin {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hne : {x : E | IsMinOn f Set.univ x}.Nonempty)
    (hbdd : Bornology.IsBounded {x : E | IsMinOn f Set.univ x}) :
    Tendsto f (cocompact E) atTop := by
  rw [tendsto_atTop]
  exact fun C ↦ Filter.mem_of_superset
    (isCompact_sublevel_of_isBounded_argmin hf hne hbdd C).compl_mem_cocompact
    fun _ hx ↦ (lt_of_not_ge hx).le

end Coercivity

section SublevelRadius

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The `ε`-excess-sublevel radius of `f : E → ℝ` centered at `x₀ : E`:
`sSup ((fun x ↦ ‖x - x₀‖) '' {x | f x ≤ f x₀ + ε})`. -/
def sublevelExcessRadius (f : E → ℝ) (x₀ : E) (ε : ℝ) : ℝ :=
  sSup ((fun x : E ↦ ‖x - x₀‖) '' {x : E | f x ≤ f x₀ + ε})

/-- Definitional unfolding of `Convex.sublevelExcessRadius`. -/
theorem sublevelExcessRadius_def (f : E → ℝ) (x₀ : E) (ε : ℝ) :
    sublevelExcessRadius f x₀ ε = sSup ((fun x : E ↦ ‖x - x₀‖) '' {x : E | f x ≤ f x₀ + ε}) :=
  rfl

/-- For `0 ≤ ε`, the excess-sublevel radius `sublevelExcessRadius f x₀ ε` is nonnegative. -/
theorem sublevelExcessRadius_nonneg (f : E → ℝ) (x₀ : E) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ sublevelExcessRadius f x₀ ε := by
  rw [sublevelExcessRadius_def]
  have hx₀ : (0 : ℝ) ∈ (fun x : E ↦ ‖x - x₀‖) '' {x : E | f x ≤ f x₀ + ε} :=
    ⟨x₀, show f x₀ ≤ f x₀ + ε by linarith, by simp⟩
  exact Real.sSup_nonneg' ⟨0, hx₀, le_rfl⟩

/-- When the `ε`-sublevel set `{y : E | f y ≤ f x₀ + ε}` is bounded, every point `x` in it
satisfies `‖x - x₀‖ ≤ sublevelExcessRadius f x₀ ε`. -/
theorem norm_sub_le_sublevelExcessRadius {f : E → ℝ} {x₀ x : E} {ε : ℝ}
    (hbdd : Bornology.IsBounded {y : E | f y ≤ f x₀ + ε}) (hx : f x ≤ f x₀ + ε) :
    ‖x - x₀‖ ≤ sublevelExcessRadius f x₀ ε := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hbdd
  have hbddAbove : BddAbove ((fun y : E ↦ ‖y - x₀‖) '' {y : E | f y ≤ f x₀ + ε}) :=
    ⟨R, fun _ ⟨y, hy, hyeq⟩ ↦ hyeq ▸ (by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hy)⟩
  rw [sublevelExcessRadius_def]
  exact le_csSup hbddAbove ⟨x, hx, rfl⟩

/-- When the `ε`-sublevel set `{y : E | f y ≤ f x₀ + ε}` is bounded, it is contained in
`Metric.closedBall x₀ (sublevelExcessRadius f x₀ ε)`. -/
theorem sublevel_subset_closedBall_sublevelExcessRadius {f : E → ℝ} {x₀ : E} {ε : ℝ}
    (hbdd : Bornology.IsBounded {y : E | f y ≤ f x₀ + ε}) :
    {y : E | f y ≤ f x₀ + ε} ⊆ Metric.closedBall x₀ (sublevelExcessRadius f x₀ ε) :=
  fun _ hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact norm_sub_le_sublevelExcessRadius hbdd hy

end SublevelRadius

end Convex

/-! ### 2. Hilbert subdifferential existence for continuous convex functions -/

namespace Optimization

section HilbertSubdiffExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Hilbert subdifferential existence at a continuity point**: if `f : E → ℝ` is convex on
`Set.univ` on a Hilbert space `E` and continuous at `x`, then `Optimization.hilbertSubdiff f x` is
nonempty. -/
theorem nonempty_hilbertSubdiff_at_of_convexOn [CompleteSpace E] {f : E → ℝ} {x : E}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) :
    (hilbertSubdiff f x).Nonempty := by
  classical
  obtain ⟨ℓ, hℓ⟩ := TauCeti.nonempty_subdifferential_ite hf
    (by simp : x ∈ interior (Set.univ : Set E)) hcont
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
  have hsub := (TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ E).flip
    (mem_univ x)).mp hℓ y (mem_univ y)
  simpa [InnerProductSpace.toDual_symm_apply] using hsub

/-- Every globally convex continuous function on a Hilbert space is subdifferentiable on
`Set.univ`. -/
theorem isSubdifferentiableOn_of_convexOn [CompleteSpace E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) : IsSubdifferentiableOn Set.univ f :=
  fun _ _ ↦ nonempty_hilbertSubdiff_at_of_convexOn hf hcont.continuousAt

/-- Every globally convex function on a finite-dimensional real inner product space is
subdifferentiable on `Set.univ`. -/
theorem isSubdifferentiableOn_of_finiteDimensional [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : IsSubdifferentiableOn Set.univ f :=
  isSubdifferentiableOn_of_convexOn hf (continuousOn_univ.mp (hf.continuousOn isOpen_univ))

end HilbertSubdiffExistence

end Optimization

/-! ### 3. Sublevel radius lower bound and convex sublevel angle–norm bounds -/

namespace Convex

private lemma exists_mem_segment_add_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : E → ℝ} (hcont : Continuous f) {x₀ x : E} {ε : ℝ}
    (hε : 0 < ε) (hx : f x₀ + ε < f x) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, f (x₀ + t • (x - x₀)) = f x₀ + ε := by
  let γ : ℝ → E := fun t ↦ x₀ + t • (x - x₀)
  have hγ_cont : Continuous γ := by fun_prop
  have hφ_cont : ContinuousOn (f ∘ γ) (Icc (0 : ℝ) 1) := (hcont.comp hγ_cont).continuousOn
  have h0 : (f ∘ γ) 0 = f x₀ := by simp [γ]
  have h1 : (f ∘ γ) 1 = f x := by simp [γ]
  have hivt : f x₀ + ε ∈ (f ∘ γ) '' Icc (0 : ℝ) 1 := by
    refine intermediate_value_Icc (zero_le_one' ℝ) hφ_cont ?_
    rw [h0, h1]
    exact ⟨by linarith, hx.le⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := hivt
  have ht_ne0 : t ≠ 0 := fun ht0 ↦ by rw [ht0, h0] at ht_eq; linarith
  have ht_ne1 : t ≠ 1 := fun ht1 ↦ by rw [ht1, h1] at ht_eq; linarith
  exact ⟨t, ⟨lt_of_le_of_ne ht_mem.1 ht_ne0.symm, lt_of_le_of_ne ht_mem.2 ht_ne1⟩, ht_eq⟩

/-- **Sublevel radius lower bound under bounded subgradients**: on a nontrivial finite-dimensional
real inner product space, if `f` is globally convex with `L`-bounded subgradients (`L > 0`) and
a nonempty bounded argmin containing `x₀`, then `ε / L ≤ sublevelExcessRadius f x₀ ε` and
`0 < sublevelExcessRadius f x₀ ε` for all `ε > 0`. -/
theorem sublevelExcessRadius_pos_of_hasBoundedSubgradOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {f : E → ℝ} {x₀ : E} {L ε : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hL : 0 < L)
    (hb : Optimization.HasBoundedSubgradOn Set.univ f L)
    (hmin : IsMinOn f Set.univ x₀)
    (hbdd : Bornology.IsBounded {x : E | IsMinOn f Set.univ x}) (hε : 0 < ε) :
    ε / L ≤ sublevelExcessRadius f x₀ ε ∧ 0 < sublevelExcessRadius f x₀ ε := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  let y : E := x₀ + (ε / L) • u
  have hy_norm : ‖y - x₀‖ = ε / L := by
    rw [show y - x₀ = (ε / L) • u by dsimp [y]; abel, norm_smul,
      Real.norm_of_nonneg (div_nonneg hε.le hL.le), hu_norm, mul_one]
  obtain ⟨g, hg⟩ := Optimization.isSubdifferentiableOn_of_finiteDimensional hf y (mem_univ y)
  have hg_norm : ‖g‖ ≤ L := hb y (mem_univ y) g hg
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hg x₀
  have hcs : ⟪g, y - x₀⟫_ℝ ≤ L * (ε / L) := by
    calc ⟪g, y - x₀⟫_ℝ ≤ ‖g‖ * ‖y - x₀‖ := real_inner_le_norm g (y - x₀)
      _ ≤ L * (ε / L) := by rw [hy_norm]; exact mul_le_mul_of_nonneg_right hg_norm (by positivity)
  have hsub_inner : f y - f x₀ ≤ ⟪g, y - x₀⟫_ℝ := by
    have hneg : -⟪g, x₀ - y⟫_ℝ = ⟪g, y - x₀⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    linarith
  have hfy : f y ≤ f x₀ + ε := by
    have hLε : L * (ε / L) = ε := mul_div_cancel₀ ε hL.ne'
    linarith
  have hbdd_sub : Bornology.IsBounded {z : E | f z ≤ f x₀ + ε} :=
    isBounded_sublevel_of_isBounded_argmin hf ⟨x₀, hmin⟩ hbdd (f x₀ + ε)
  have hle : ε / L ≤ sublevelExcessRadius f x₀ ε :=
    hy_norm ▸ norm_sub_le_sublevelExcessRadius hbdd_sub hfy
  exact ⟨hle, lt_of_lt_of_le (div_pos hε hL) hle⟩

/-- **Convex sublevel radial slope bound**: if `f : E → ℝ` is continuous and convex on `Set.univ`,
the `ε`-sublevel around `x₀` is contained in `Metric.closedBall x₀ δ`, and `f x₀ + ε < f x`, then
`0 < ‖x - x₀‖` and `ε / δ ≤ (f x - f x₀) / ‖x - x₀‖`. -/
theorem div_le_sub_div_norm_of_sublevel_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x₀ x : E} {ε δ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) (hε : 0 < ε)
    (hsub : {y : E | f y ≤ f x₀ + ε} ⊆ Metric.closedBall x₀ δ) (hx : f x₀ + ε < f x) :
    0 < ‖x - x₀‖ ∧ ε / δ ≤ (f x - f x₀) / ‖x - x₀‖ := by
  have hx_ne : x ≠ x₀ := fun heq ↦ by rw [heq] at hx; linarith
  have hnorm_pos : 0 < ‖x - x₀‖ := norm_sub_pos_iff.mpr hx_ne
  obtain ⟨t, ht_mem, ht_eq⟩ := exists_mem_segment_add_eq hcont hε hx
  let y : E := x₀ + t • (x - x₀)
  have hy_ball : y ∈ Metric.closedBall x₀ δ := hsub (by change f y ≤ f x₀ + ε; exact ht_eq.le)
  have hy_norm : t * ‖x - x₀‖ ≤ δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, show y - x₀ = t • (x - x₀) by dsimp [y]; abel,
      norm_smul, Real.norm_of_nonneg ht_mem.1.le] at hy_ball
    exact hy_ball
  have hsec := TauCeti.secant_mono_forward hf (mem_univ x₀) ht_mem.1 ht_mem.2.le
    (v := x - x₀) (mem_univ _)
  simp only [one_smul, add_sub_cancel, div_one] at hsec
  have hε_t : ε / t ≤ f x - f x₀ := by
    change (f y - f x₀) / t ≤ f x - f x₀ at hsec
    rwa [ht_eq, add_sub_cancel_left] at hsec
  have hdiv_norm : ε / (t * ‖x - x₀‖) ≤ (f x - f x₀) / ‖x - x₀‖ := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hε_t hnorm_pos.le
  have hdiv_δ : ε / δ ≤ ε / (t * ‖x - x₀‖) :=
    div_le_div_of_nonneg_left hε.le (mul_pos ht_mem.1 hnorm_pos) hy_norm
  exact ⟨hnorm_pos, hdiv_δ.trans hdiv_norm⟩

/-- **Convex sublevel subgradient norm lower bound**: under the hypotheses of
`Convex.div_le_sub_div_norm_of_sublevel_subset_closedBall` on a real inner product space, every
subgradient `g ∈ Optimization.hilbertSubdiff f x` satisfies `ε / δ ≤ ‖g‖` and `0 < ‖g‖`. -/
theorem div_le_norm_of_mem_hilbertSubdiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x₀ x g : E} {ε δ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) (hε : 0 < ε) (hδ : 0 < δ)
    (hsub : {y : E | f y ≤ f x₀ + ε} ⊆ Metric.closedBall x₀ δ) (hx : f x₀ + ε < f x)
    (hg : g ∈ Optimization.hilbertSubdiff f x) :
    ε / δ ≤ ‖g‖ ∧ 0 < ‖g‖ := by
  obtain ⟨hnorm_pos, hslope⟩ :=
    div_le_sub_div_norm_of_sublevel_subset_closedBall hf hcont hε hsub hx
  have hsub_x₀ := Optimization.mem_hilbertSubdiff_iff.mp hg x₀
  have hinner : f x - f x₀ ≤ ‖g‖ * ‖x - x₀‖ := by
    have h1 : f x - f x₀ ≤ ⟪g, x - x₀⟫_ℝ := by
      have hneg : -⟪g, x₀ - x⟫_ℝ = ⟪g, x - x₀⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      linarith
    exact h1.trans (real_inner_le_norm g (x - x₀))
  have hdiv : (f x - f x₀) / ‖x - x₀‖ ≤ ‖g‖ := (div_le_iff₀ hnorm_pos).mpr hinner
  have hle : ε / δ ≤ ‖g‖ := hslope.trans hdiv
  exact ⟨hle, lt_of_lt_of_le (div_pos hε hδ) hle⟩

/-- **Sublevel value–radius–Lipschitz bound**: if `f : E → ℝ` is continuous and convex on
`Set.univ` in a Hilbert space `E`, `{y | f y ≤ f x₀ + ε} ⊆ Metric.closedBall x₀ δ`, `f` has
`L`-bounded subgradients on `Set.univ`, and `f x₀ + ε < f x`, then `ε ≤ L * δ`. -/
theorem le_mul_of_sublevel_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x₀ x : E} {ε δ L : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) (hε : 0 < ε)
    (hsub : {y : E | f y ≤ f x₀ + ε} ⊆ Metric.closedBall x₀ δ)
    (hb : Optimization.HasBoundedSubgradOn Set.univ f L) (hx : f x₀ + ε < f x) :
    ε ≤ L * δ := by
  obtain ⟨t, _, ht_eq⟩ := exists_mem_segment_add_eq hcont hε hx
  let y : E := x₀ + t • (x - x₀)
  have hy_ball : y ∈ Metric.closedBall x₀ δ := hsub (by change f y ≤ f x₀ + ε; exact ht_eq.le)
  have hy_norm : ‖y - x₀‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball
  obtain ⟨gy, hgy⟩ := Optimization.nonempty_hilbertSubdiff_at_of_convexOn hf hcont.continuousAt
    (x := y)
  have hgy_norm : ‖gy‖ ≤ L := hb y (mem_univ y) gy hgy
  have hsub_y := Optimization.mem_hilbertSubdiff_iff.mp hgy x₀
  have hL_nn : 0 ≤ L := (norm_nonneg gy).trans hgy_norm
  have hε_le : ε ≤ ⟪gy, y - x₀⟫_ℝ := by
    have hneg : -⟪gy, x₀ - y⟫_ℝ = ⟪gy, y - x₀⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    change f y = f x₀ + ε at ht_eq
    linarith
  calc ε ≤ ⟪gy, y - x₀⟫_ℝ := hε_le
    _ ≤ ‖gy‖ * ‖y - x₀‖ := real_inner_le_norm gy (y - x₀)
    _ ≤ L * ‖y - x₀‖ := mul_le_mul_of_nonneg_right hgy_norm (norm_nonneg _)
    _ ≤ L * δ := mul_le_mul_of_nonneg_left hy_norm hL_nn

/-- **Convex sublevel angle–norm bound**: for `f` continuous and globally convex on a Hilbert space
`E` with `L`-bounded subgradients (`L > 0`), if `{y | f y ≤ f x₀ + ε} ⊆ Metric.closedBall x₀ δ`
(`ε, δ > 0`) and `f x₀ + ε < f x`, then for every `g ∈ Optimization.hilbertSubdiff f x`,
`ε ≤ L * δ` and `InnerProductGeometry.angle (-g) (x₀ - x) ≤ Real.arccos (ε / (L * δ)) < π / 2`. -/
theorem angle_neg_sub_le_arccos_of_sublevel_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x₀ x g : E} {ε δ L : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    (hε : 0 < ε) (hδ : 0 < δ) (hL : 0 < L)
    (hsub : {y : E | f y ≤ f x₀ + ε} ⊆ Metric.closedBall x₀ δ)
    (hb : Optimization.HasBoundedSubgradOn Set.univ f L) (hx : f x₀ + ε < f x)
    (hg : g ∈ Optimization.hilbertSubdiff f x) :
    ε ≤ L * δ ∧
      InnerProductGeometry.angle (-g) (x₀ - x) ≤ Real.arccos (ε / (L * δ)) ∧
      Real.arccos (ε / (L * δ)) < Real.pi / 2 := by
  have hprod : ε ≤ L * δ := le_mul_of_sublevel_subset_closedBall hf hcont hε hsub hb hx
  have harccos_lt : Real.arccos (ε / (L * δ)) < Real.pi / 2 :=
    Real.arccos_lt_pi_div_two.mpr (by positivity)
  obtain ⟨hnorm_pos, hslope⟩ :=
    div_le_sub_div_norm_of_sublevel_subset_closedBall hf hcont hε hsub hx
  obtain ⟨_, hg_pos⟩ :=
    div_le_norm_of_mem_hilbertSubdiff hf hcont hε hδ hsub hx hg
  have hg_le : ‖-g‖ ≤ L := by rw [norm_neg]; exact hb x (mem_univ x) g hg
  have hng_pos : 0 < ‖-g‖ := by rwa [norm_neg]
  have hx_rev : ‖x₀ - x‖ = ‖x - x₀‖ := norm_sub_rev x₀ x
  have hsub_x₀ := Optimization.mem_hilbertSubdiff_iff.mp hg x₀
  have hinner_ge : f x - f x₀ ≤ ⟪-g, x₀ - x⟫_ℝ := by
    rw [inner_neg_left]; linarith
  have hinner_pos : 0 < ⟪-g, x₀ - x⟫_ℝ := by linarith
  have hcos_ge : ε / (L * δ) ≤ ⟪-g, x₀ - x⟫_ℝ / (‖-g‖ * ‖x₀ - x‖) := by
    calc ε / (L * δ) = (ε / δ) / L := by ring
      _ ≤ ((f x - f x₀) / ‖x - x₀‖) / L := div_le_div_of_nonneg_right hslope hL.le
      _ ≤ (⟪-g, x₀ - x⟫_ℝ / ‖x₀ - x‖) / L := by
        rw [hx_rev]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hinner_ge hnorm_pos.le) hL.le
      _ ≤ (⟪-g, x₀ - x⟫_ℝ / ‖x₀ - x‖) / ‖-g‖ :=
        div_le_div_of_nonneg_left (div_nonneg hinner_pos.le (norm_nonneg _)) hng_pos hg_le
      _ = ⟪-g, x₀ - x⟫_ℝ / (‖-g‖ * ‖x₀ - x‖) := by ring
  have hangle_eq : InnerProductGeometry.angle (-g) (x₀ - x) =
      Real.arccos (⟪-g, x₀ - x⟫_ℝ / (‖-g‖ * ‖x₀ - x‖)) := by
    rw [← InnerProductGeometry.cos_angle (-g) (x₀ - x),
      Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _)]
  refine ⟨hprod, ?_, harccos_lt⟩
  rw [hangle_eq]
  exact Real.arccos_le_arccos hcos_ge

/-- **Uniform acute subgradient angle bound for bounded-argmin convex functions**: if `f : E → ℝ`
is globally convex on a finite-dimensional real inner product space, has `L`-bounded subgradients
(`L > 0`), and has a nonempty bounded set of global minimizers, then for every `ε > 0` there exists
`θ ∈ [0, π / 2)` such that `InnerProductGeometry.angle (-g) (x₀ - x) ≤ θ` for every global
minimizer `x₀`, every `x` with `f x₀ + ε < f x`, and every `g ∈ Optimization.hilbertSubdiff f x`. -/
theorem exists_angle_neg_sub_le_of_isBounded_argmin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {L ε : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hL : 0 < L)
    (hb : Optimization.HasBoundedSubgradOn Set.univ f L)
    (hne : {x : E | IsMinOn f Set.univ x}.Nonempty)
    (hbdd : Bornology.IsBounded {x : E | IsMinOn f Set.univ x}) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < Real.pi / 2 ∧
      ∀ x₀ : E, IsMinOn f Set.univ x₀ →
        ∀ x : E, f x₀ + ε < f x →
          ∀ g ∈ Optimization.hilbertSubdiff f x,
            InnerProductGeometry.angle (-g) (x₀ - x) ≤ θ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨0, le_rfl, by positivity, fun x₀ _ x hx _ _ ↦ ?_⟩
    rw [Subsingleton.elim x x₀] at hx
    linarith
  obtain ⟨xStar, hxStar⟩ := hne
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hbdd_sub : Bornology.IsBounded {y : E | f y ≤ f xStar + ε} :=
    isBounded_sublevel_of_isBounded_argmin hf ⟨xStar, hxStar⟩ hbdd (f xStar + ε)
  set RStar : ℝ := sublevelExcessRadius f xStar ε
  have hRStar_pos : 0 < RStar :=
    (sublevelExcessRadius_pos_of_hasBoundedSubgradOn hf hL hb hxStar hbdd hε).2
  set δ : ℝ := 2 * RStar
  have hδ_pos : 0 < δ := by positivity
  refine ⟨Real.arccos (ε / (L * δ)), Real.arccos_nonneg _,
    Real.arccos_lt_pi_div_two.mpr (by positivity), fun x₀ hx₀ x hx g hg ↦ ?_⟩
  have hfx₀_eq : f x₀ = f xStar := le_antisymm (hx₀ (mem_univ xStar)) (hxStar (mem_univ x₀))
  have hx₀_ball : x₀ ∈ Metric.closedBall xStar RStar :=
    sublevel_subset_closedBall_sublevelExcessRadius hbdd_sub
      (by change f x₀ ≤ f xStar + ε; linarith)
  have hsub : {y : E | f y ≤ f x₀ + ε} ⊆ Metric.closedBall x₀ δ := fun y hy ↦ by
    have hy_ball : y ∈ Metric.closedBall xStar RStar :=
      sublevel_subset_closedBall_sublevelExcessRadius hbdd_sub
        (by change f y ≤ f xStar + ε; change f y ≤ f x₀ + ε at hy; linarith)
    rw [Metric.mem_closedBall] at hx₀_ball hy_ball ⊢
    calc dist y x₀ ≤ dist y xStar + dist xStar x₀ := dist_triangle y xStar x₀
      _ ≤ RStar + RStar := add_le_add hy_ball (by rw [dist_comm]; exact hx₀_ball)
      _ = δ := by ring
  exact (angle_neg_sub_le_arccos_of_sublevel_subset hf hcont hε hδ_pos hL hsub hb hx hg).2.1

end Convex

/-! ### 4. Non-vacuity and sharpness witnesses -/

namespace Convex

section Witnesses

private lemma one_add_mul_le_sqrt_mul {a b : ℝ} :
    1 + a * b ≤ Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2) := by
  have hsq : (1 + a * b) ^ 2 ≤ (Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a - b)]
  have hprod_nn : 0 ≤ Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2) := by positivity
  exact le_of_sq_le_sq hsq hprod_nn

private lemma pseudoHuber_convexOn_univ_general {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) :
    ConvexOn ℝ Set.univ (fun x : E ↦ Real.sqrt (1 + ‖x - c‖ ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by module
  have hnorm_le : ‖(a • x + b • y) - c‖ ≤ a * ‖x - c‖ + b * ‖y - c‖ := by
    rw [hcomb]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hnorm_sq : ‖(a • x + b • y) - c‖ ^ 2 ≤ (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hcross : 1 + ‖x - c‖ * ‖y - c‖ ≤
      Real.sqrt (1 + ‖x - c‖ ^ 2) * Real.sqrt (1 + ‖y - c‖ ^ 2) :=
    one_add_mul_le_sqrt_mul
  have hx_sq : (Real.sqrt (1 + ‖x - c‖ ^ 2)) ^ 2 = 1 + ‖x - c‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hy_sq : (Real.sqrt (1 + ‖y - c‖ ^ 2)) ^ 2 = 1 + ‖y - c‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsq_lhs : 1 + ‖(a • x + b • y) - c‖ ^ 2 ≤
      (a * Real.sqrt (1 + ‖x - c‖ ^ 2) + b * Real.sqrt (1 + ‖y - c‖ ^ 2)) ^ 2 := by
    calc 1 + ‖(a • x + b • y) - c‖ ^ 2
        ≤ (a + b) ^ 2 + (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 := by
          rw [hab, one_pow]; linarith [hnorm_sq]
      _ = a ^ 2 * (1 + ‖x - c‖ ^ 2) + b ^ 2 * (1 + ‖y - c‖ ^ 2) +
            2 * a * b * (1 + ‖x - c‖ * ‖y - c‖) := by ring
      _ ≤ a ^ 2 * (Real.sqrt (1 + ‖x - c‖ ^ 2)) ^ 2 +
            b ^ 2 * (Real.sqrt (1 + ‖y - c‖ ^ 2)) ^ 2 +
            2 * a * b * (Real.sqrt (1 + ‖x - c‖ ^ 2) * Real.sqrt (1 + ‖y - c‖ ^ 2)) := by
          rw [hx_sq, hy_sq]; gcongr
      _ = (a * Real.sqrt (1 + ‖x - c‖ ^ 2) + b * Real.sqrt (1 + ‖y - c‖ ^ 2)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ a * Real.sqrt (1 + ‖x - c‖ ^ 2) + b * Real.sqrt (1 + ‖y - c‖ ^ 2) := by
    positivity
  calc Real.sqrt (1 + ‖(a • x + b • y) - c‖ ^ 2)
      ≤ Real.sqrt ((a * Real.sqrt (1 + ‖x - c‖ ^ 2) + b * Real.sqrt (1 + ‖y - c‖ ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq_lhs
    _ = a * Real.sqrt (1 + ‖x - c‖ ^ 2) + b * Real.sqrt (1 + ‖y - c‖ ^ 2) :=
        Real.sqrt_sq hrhs_nn

private lemma pseudoHuber_lipschitzWith_one {E : Type*} [NormedAddCommGroup E] (c : E) :
    LipschitzWith 1 (fun x : E ↦ Real.sqrt (1 + ‖x - c‖ ^ 2)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  set u : ℝ := ‖x - c‖
  set v : ℝ := ‖y - c‖
  set rx : ℝ := Real.sqrt (1 + u ^ 2)
  set ry : ℝ := Real.sqrt (1 + v ^ 2)
  have hrx_pos : 0 < rx := Real.sqrt_pos.mpr (by positivity)
  have hry_pos : 0 < ry := Real.sqrt_pos.mpr (by positivity)
  have hu_le : u ≤ rx := by
    calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (norm_nonneg (x - c))).symm
      _ ≤ rx := Real.sqrt_le_sqrt (by linarith)
  have hv_le : v ≤ ry := by
    calc v = Real.sqrt (v ^ 2) := (Real.sqrt_sq (norm_nonneg (y - c))).symm
      _ ≤ ry := Real.sqrt_le_sqrt (by linarith)
  have hsum_pos : 0 < rx + ry := add_pos hrx_pos hry_pos
  have hdiff_sq : (rx - ry) * (rx + ry) = (u - v) * (u + v) := by
    have hxsq : rx ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    have hysq : ry ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
    linarith [show (rx - ry) * (rx + ry) = rx ^ 2 - ry ^ 2 by ring,
      show (u - v) * (u + v) = u ^ 2 - v ^ 2 by ring]
  have habs_mul : |rx - ry| * (rx + ry) = |u - v| * (u + v) := by
    calc |rx - ry| * (rx + ry) = |rx - ry| * |rx + ry| := by rw [abs_of_pos hsum_pos]
      _ = |(rx - ry) * (rx + ry)| := (abs_mul _ _).symm
      _ = |(u - v) * (u + v)| := by rw [hdiff_sq]
      _ = |u - v| * |u + v| := abs_mul _ _
      _ = |u - v| * (u + v) := by rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have habs_le : |rx - ry| ≤ |u - v| := by
    refine le_of_mul_le_mul_right ?_ hsum_pos
    rw [habs_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hu_le hv_le) (abs_nonneg _)
  have hrev : |u - v| ≤ ‖x - y‖ := by
    simpa [u, v, show (x - c) - (y - c) = x - y by abel] using abs_norm_sub_norm_le (x - c) (y - c)
  exact habs_le.trans hrev

/-- **Pseudo-Huber convexity and singleton argmin witness**: on `EuclideanSpace ℝ (Fin 2)`, the
pseudo-Huber objective `x ↦ Real.sqrt (1 + ‖x - c‖ ^ 2)` is globally convex and has unique global
minimizer set `{c}`. -/
theorem pseudoHuber_convexOn_and_argmin (c : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sqrt (1 + ‖x - c‖ ^ 2)
    ConvexOn ℝ Set.univ f ∧ {x : EuclideanSpace ℝ (Fin 2) | IsMinOn f Set.univ x} = {c} := by
  dsimp only
  refine ⟨pseudoHuber_convexOn_univ_general c, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hle : Real.sqrt (1 + ‖x - c‖ ^ 2) ≤ Real.sqrt (1 + ‖c - c‖ ^ 2) := hx (mem_univ c)
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_one] at hle
    have hsq : 1 + ‖x - c‖ ^ 2 ≤ 1 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt (by positivity), one_pow] at h1
    have hnorm0 : ‖x - c‖ = 0 := by nlinarith [norm_nonneg (x - c)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · intro hx y _
    rw [hx]
    change Real.sqrt (1 + ‖c - c‖ ^ 2) ≤ Real.sqrt (1 + ‖y - c‖ ^ 2)
    have h1 : Real.sqrt (1 + ‖c - c‖ ^ 2) = 1 := by simp
    rw [h1]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖y - c‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y - c‖])

/-- **Pseudo-Huber bounded-subgradient and compact-sublevel witness**: on
`EuclideanSpace ℝ (Fin 2)`, `x ↦ Real.sqrt (1 + ‖x - c‖ ^ 2)` satisfies
`Optimization.HasBoundedSubgradOn Set.univ f 1`, and every sublevel `{x | f x ≤ C}` is compact. -/
theorem pseudoHuber_hasBoundedSubgradOn_and_compact_sublevel (c : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sqrt (1 + ‖x - c‖ ^ 2)
    Optimization.HasBoundedSubgradOn Set.univ f 1 ∧
      ∀ C : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin 2) | f x ≤ C} := by
  dsimp only
  obtain ⟨hconv, hargmin⟩ := pseudoHuber_convexOn_and_argmin c
  have hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 2) |
      IsMinOn (fun y ↦ Real.sqrt (1 + ‖y - c‖ ^ 2)) Set.univ x} := by
    rw [hargmin]; exact Bornology.isBounded_singleton
  have hne : {x : EuclideanSpace ℝ (Fin 2) |
      IsMinOn (fun y ↦ Real.sqrt (1 + ‖y - c‖ ^ 2)) Set.univ x}.Nonempty := by
    rw [hargmin]; exact Set.singleton_nonempty c
  have hsubgrad : Optimization.HasBoundedSubgradOn Set.univ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 + ‖x - c‖ ^ 2)) 1 := by
    simpa using Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith
      (pseudoHuber_lipschitzWith_one c)
  exact ⟨hsubgrad, fun C ↦ isCompact_sublevel_of_isBounded_argmin hconv hne hbdd C⟩

/-- **Pseudo-Huber explicit sublevel angle bound and inhabited outer point**: for every
`c : EuclideanSpace ℝ (Fin 2)` and `ε > 0`, `f x = Real.sqrt (1 + ‖x - c‖ ^ 2)` satisfies the
acute sublevel angle bound `angle (-g) (c - x) ≤ Real.arccos (ε / Real.sqrt (ε * (2 + ε))) < π / 2`
for all `x` with `f c + ε < f x` and `g ∈ Optimization.hilbertSubdiff f x`, and there exists an
explicit point `x` and subgradient `g` realizing this bound. -/
theorem pseudoHuber_sublevel_angle_bound (c : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sqrt (1 + ‖x - c‖ ^ 2)
    (∀ x : EuclideanSpace ℝ (Fin 2), f c + ε < f x →
      ∀ g ∈ Optimization.hilbertSubdiff f x,
        InnerProductGeometry.angle (-g) (c - x) ≤ Real.arccos (ε / Real.sqrt (ε * (2 + ε))) ∧
          Real.arccos (ε / Real.sqrt (ε * (2 + ε))) < Real.pi / 2) ∧
      ∃ x g : EuclideanSpace ℝ (Fin 2), f c + ε < f x ∧ g ∈ Optimization.hilbertSubdiff f x ∧
        InnerProductGeometry.angle (-g) (c - x) ≤ Real.arccos (ε / Real.sqrt (ε * (2 + ε))) := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sqrt (1 + ‖x - c‖ ^ 2)
  obtain ⟨hconv, _⟩ := pseudoHuber_convexOn_and_argmin c
  obtain ⟨hb1, _⟩ := pseudoHuber_hasBoundedSubgradOn_and_compact_sublevel c
  have hcont : Continuous f := (pseudoHuber_lipschitzWith_one c).continuous
  set δ : ℝ := Real.sqrt (ε * (2 + ε))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hsub : {y : EuclideanSpace ℝ (Fin 2) | f y ≤ f c + ε} ⊆ Metric.closedBall c δ := by
    intro y hy
    have hfc : f c = 1 := by simp [f]
    have hy' : Real.sqrt (1 + ‖y - c‖ ^ 2) ≤ 1 + ε := by simpa [f, hfc] using hy
    have hsq : 1 + ‖y - c‖ ^ 2 ≤ (1 + ε) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy' 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hnorm_sq : ‖y - c‖ ^ 2 ≤ ε * (2 + ε) := by linarith
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖y - c‖ = Real.sqrt (‖y - c‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ δ := Real.sqrt_le_sqrt hnorm_sq
  have hall : ∀ x : EuclideanSpace ℝ (Fin 2), f c + ε < f x →
      ∀ g ∈ Optimization.hilbertSubdiff f x,
        InnerProductGeometry.angle (-g) (c - x) ≤ Real.arccos (ε / δ) ∧
          Real.arccos (ε / δ) < Real.pi / 2 := fun x hx g hg ↦ by
    have hres := angle_neg_sub_le_arccos_of_sublevel_subset hconv hcont hε hδ_pos one_pos
      hsub hb1 hx hg
    simpa only [one_mul] using hres.2
  let x₁ : EuclideanSpace ℝ (Fin 2) := c + WithLp.toLp 2 ![ε + 1, 0]
  have hx₁_norm : ‖x₁ - c‖ = ε + 1 := by
    rw [show x₁ - c = WithLp.toLp 2 ![ε + 1, 0] by dsimp [x₁]; abel, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq (by positivity : 0 ≤ ε + 1)]
  have hx₁_gt : f c + ε < f x₁ := by
    have hfc : f c = 1 := by simp [f]
    rw [hfc]
    dsimp [f]
    rw [hx₁_norm]
    have hlt : (1 + ε) ^ 2 < 1 + (ε + 1) ^ 2 := by linarith
    calc 1 + ε = Real.sqrt ((1 + ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (1 + (ε + 1) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
  obtain ⟨g₁, hg₁⟩ := Optimization.isSubdifferentiableOn_of_finiteDimensional hconv x₁ (mem_univ x₁)
  exact ⟨hall, x₁, g₁, hx₁_gt, hg₁, (hall x₁ hx₁_gt g₁ hg₁).1⟩

/-- **Sharpness witness for bounded argmin**: on `EuclideanSpace ℝ (Fin 2)`, the convex function
`x ↦ (x.ofLp 0) ^ 2` has a nonempty yet unbounded set of global minimizers, and every sublevel set
`{x | f x ≤ C}` with `0 ≤ C` fails to be compact. -/
theorem coord_sq_unbounded_argmin_and_not_isCompact_sublevel :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x.ofLp 0) ^ 2
    ConvexOn ℝ Set.univ f ∧
      {x : EuclideanSpace ℝ (Fin 2) | IsMinOn f Set.univ x}.Nonempty ∧
      ¬ Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 2) | IsMinOn f Set.univ x} ∧
      ∀ C : ℝ, 0 ≤ C → ¬ IsCompact {x : EuclideanSpace ℝ (Fin 2) | f x ≤ C} := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x.ofLp 0) ^ 2
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, f]
    have hdiff : a * (x.ofLp 0) ^ 2 + b * (y.ofLp 0) ^ 2 -
        (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 = a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      calc a * (x.ofLp 0) ^ 2 + b * (y.ofLp 0) ^ 2 - (a * x.ofLp 0 + b * y.ofLp 0) ^ 2
          = a * (a + b) * (x.ofLp 0) ^ 2 + b * (a + b) * (y.ofLp 0) ^ 2 -
              (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 := by rw [hab, mul_one, mul_one]
        _ = a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by positivity
    have happ : (a • x + b • y).ofLp 0 = a * x.ofLp 0 + b * y.ofLp 0 := rfl
    rw [happ]
    linarith
  have hne : {x : EuclideanSpace ℝ (Fin 2) | IsMinOn f Set.univ x}.Nonempty :=
    ⟨0, fun y _ ↦ by simp [f, sq_nonneg]⟩
  have hnot_bdd : ¬ Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 2) | IsMinOn f Set.univ x} := by
    intro hbdd
    obtain ⟨R, hR⟩ := hbdd.exists_norm_le
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, max R 0 + 1]
    have hx_min : IsMinOn f Set.univ x := fun y _ ↦ by
      have hx0 : f x = 0 := by simp [f, x]
      rw [hx0]
      exact sq_nonneg (y.ofLp 0)
    have hx_le : ‖x‖ ≤ R := hR x hx_min
    have hx_ge : max R 0 + 1 ≤ ‖x‖ := by
      have hle := PiLp.norm_apply_le x 1
      simpa [x, Real.norm_eq_abs, abs_of_pos (show 0 < max R 0 + 1 by positivity)] using hle
    linarith [le_max_left R 0]
  have hnot_compact : ∀ C : ℝ, 0 ≤ C → ¬ IsCompact {x : EuclideanSpace ℝ (Fin 2) | f x ≤ C} := by
    intro C hC hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, max R 0 + 1]
    have hx_mem : x ∈ {y : EuclideanSpace ℝ (Fin 2) | f y ≤ C} := by
      change (x.ofLp 0) ^ 2 ≤ C
      simpa [x] using hC
    have hx_le : ‖x‖ ≤ R := hR x hx_mem
    have hx_ge : max R 0 + 1 ≤ ‖x‖ := by
      have hle := PiLp.norm_apply_le x 1
      simpa [x, Real.norm_eq_abs, abs_of_pos (show 0 < max R 0 + 1 by positivity)] using hle
    linarith [le_max_left R 0]
  exact ⟨hconv, hne, hnot_bdd, hnot_compact⟩

end Witnesses

end Convex

end
