/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Geometry.Convex.Cone.Face.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Strictly Convex Cones and Smooth Cones in Real Inner Product Spaces

This module develops the facial, polar, normal-cone, and subspace-intersection geometry of
regular, strictly convex, and smooth proper cones in real normed and inner product spaces:

1. **Definitions and ray-dimension bridges**: `PaperLib.Optimization.Conic.IsStrictlyConvex`,
   `PaperLib.Optimization.Conic.IsSmooth`, and
   `PaperLib.Optimization.Conic.IsStrictlyConvexAndSmooth` on `ProperCone ℝ E`, together with the
   equivalence between one-dimensional linear span and single-ray generation
   `PointedCone.hull ℝ {z}` for salient pointed cones.
2. **Normed-space subspace sections and polar regularity**: translation of subspaces meeting
   `interior C` and subspace uniqueness from equal cone sections in arbitrary real normed spaces;
   regularity of `C.polar`, the boundary normal-cone formula
   `Optimization.normalCone (C : Set E) x = {y ∈ frontier C.polar | ⟪y, x⟫_ℝ = 0}`, constancy of
   `Optimization.normalCone` along open boundary rays, and orthogonal subspace duality with
   `C.polar`.
3. **Characterizations of strictly convex cones**: equivalence between
   `PaperLib.Optimization.Conic.IsStrictlyConvex`, every boundary ray being an extreme ray
   (`PointedCone.IsFaceOf`), and open segments between non-collinear nonzero cone elements lying in
   `interior C`; single-ray intersections with subspaces in `frontier C`; distinct normal cones on
   distinct boundary rays; and single-ray normal cones when `C.polar` is strictly convex.
4. **Polarity duality of smooth cones and concrete witnesses**: the canonical polar duality
   `IsSmooth C ↔ IsStrictlyConvex C.polar` (and `IsSmooth C.polar ↔ IsStrictlyConvex C`),
   characterization of smoothness by single-ray boundary normal cones, polar invariance of
   `IsStrictlyConvexAndSmooth`, equivalence of strict convexity and smoothness for self-dual cones,
   Lorentz second-order cone and orthant witnesses (including `Fin 1`), and separation examples
   showing neither `IsStrictlyConvex` nor `IsSmooth` implies the other.

## Main declarations

- `PaperLib.Optimization.Conic.IsStrictlyConvex`, `PaperLib.Optimization.Conic.IsSmooth`,
  `PaperLib.Optimization.Conic.IsStrictlyConvexAndSmooth`: definitions and `_def`/`_iff` APIs.
- `PaperLib.Optimization.Conic.exists_mem_add_subspace_interior`,
  `PaperLib.Optimization.Conic.eq_of_inf_cone_eq_of_inter_interior_nonempty`,
  `PaperLib.Optimization.Conic.isRegular_polar_iff`,
  `PaperLib.Optimization.Conic.mem_normalCone_iff_of_mem_frontier`,
  `PaperLib.Optimization.Conic.normalCone_eq_of_mem_ray`,
  `PaperLib.Optimization.Conic.inter_interior_polar_nonempty_iff_orthogonal_inf_eq_bot`,
  `PaperLib.Optimization.Conic.orthogonal_inf_subset_frontier_iff`.
- `PaperLib.Optimization.Conic.isStrictlyConvex_iff_forall_ray_frontier_isFaceOf`,
  `PaperLib.Optimization.Conic.isStrictlyConvex_iff_openSegment_subset_interior`,
  `PaperLib.Optimization.Conic.IsStrictlyConvex.inf_subspace_eq_hull`,
  `PaperLib.Optimization.Conic.IsStrictlyConvex.eq_ray_of_normalCone_eq`,
  `PaperLib.Optimization.Conic.normalCone_eq_hull_of_isStrictlyConvex_polar`.
- `PaperLib.Optimization.Conic.isSmooth_iff_isStrictlyConvex_polar`,
  `PaperLib.Optimization.Conic.isSmooth_polar_iff_isStrictlyConvex`,
  `PaperLib.Optimization.Conic.IsSmooth.isStrictlyConvex_polar`,
  `PaperLib.Optimization.Conic.IsStrictlyConvex.isSmooth_polar`,
  `PaperLib.Optimization.Conic.isSmooth_iff_forall_normalCone_eq_hull`,
  `PaperLib.Optimization.Conic.isStrictlyConvexAndSmooth_iff_isStrictlyConvex_and_polar`,
  `PaperLib.Optimization.Conic.isStrictlyConvexAndSmooth_polar_iff`,
  `PaperLib.Optimization.Conic.IsStrictlyConvexAndSmooth.polar`,
  `PaperLib.Optimization.Conic.IsStrictlyConvex.polar_of_isSelfDual`,
  `PaperLib.Optimization.Conic.isSmooth_iff_isStrictlyConvex_of_isSelfDual`,
  `PaperLib.Optimization.Conic.IsStrictlyConvex.isSmooth_of_isSelfDual`,
  `PaperLib.Optimization.Conic.IsStrictlyConvex.isStrictlyConvexAndSmooth_of_isSelfDual`.
- `PaperLib.Optimization.Conic.isStrictlyConvex_secondOrderCone`,
  `PaperLib.Optimization.Conic.isSmooth_secondOrderCone`,
  `PaperLib.Optimization.Conic.isStrictlyConvexAndSmooth_secondOrderCone`,
  `PaperLib.Optimization.Conic.isStrictlyConvex_nonnegOrthant_fin_one`,
  `PaperLib.Optimization.Conic.isSmooth_nonnegOrthant_fin_one`,
  `PaperLib.Optimization.Conic.not_isStrictlyConvex_nonnegOrthant_fin_three`,
  `PaperLib.Optimization.Conic.not_isSmooth_nonnegOrthant_fin_three`.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
- G. P. Barker, *Theory of cones*, Linear Algebra Appl. 39 (1981), 263–291,
  DOI `10.1016/0024-3795(81)90310-4`.
- V. L. Klee, *Extremal structure of convex sets*, Arch. Math. 8 (1957), 234–240,
  DOI `10.1007/bf01899998`.
-/

public section

open Set ProperCone
open scoped InnerProductSpace Pointwise

namespace PaperLib.Optimization.Conic

/-! ### Private Helpers -/

private lemma span_hull_singleton_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (z : E) :
    Submodule.span ℝ ((PointedCone.hull ℝ ({z} : Set E) : PointedCone ℝ E) : Set E) =
      Submodule.span ℝ ({z} : Set E) := by
  refine le_antisymm (Submodule.span_le.mpr fun w hw ↦ ?_)
    (Submodule.span_mono PointedCone.subset_hull)
  obtain ⟨r, -, rfl⟩ := PointedCone.mem_hull_singleton.mp hw
  exact Submodule.smul_mem _ r (Submodule.subset_span (mem_singleton z))

private lemma finrank_span_hull_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : E} (hz : z ≠ 0) :
    Module.finrank ℝ
      (Submodule.span ℝ ((PointedCone.hull ℝ ({z} : Set E) : PointedCone ℝ E) : Set E)) = 1 := by
  rw [span_hull_singleton_eq, finrank_span_singleton hz]

private lemma hull_singleton_ne_bot {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : E} (hz : z ≠ 0) :
    PointedCone.hull ℝ ({z} : Set E) ≠ ⊥ := by
  intro hbot
  have hz_mem : z ∈ PointedCone.hull ℝ ({z} : Set E) :=
    PointedCone.subset_hull (mem_singleton z)
  rw [hbot, Submodule.mem_bot] at hz_mem
  exact hz hz_mem

private lemma frontier_eq_diff_interior_of_isClosed {E : Type*} [TopologicalSpace E] {s : Set E}
    (hs : IsClosed s) : frontier s = s \ interior s := by
  rw [frontier, hs.closure_eq]

private lemma frontier_subset_of_isClosed {E : Type*} [TopologicalSpace E] {s : Set E}
    (hs : IsClosed s) : frontier s ⊆ s := by
  rw [frontier_eq_diff_interior_of_isClosed hs]; exact sdiff_subset

private lemma zero_notMem_interior_of_isSalient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {C : ProperCone ℝ E} (hC : C.IsSalient) :
    (0 : E) ∉ interior (C : Set E) := by
  intro h0_int
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  let s : ℝ := δ / (2 * ‖u‖)
  have hs : 0 < s := div_pos hδ (by positivity)
  have hsu : s • u ∈ C := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le]
    have hval : s * ‖u‖ = δ / 2 := by dsimp [s]; field_simp
    linarith)
  have hnsu : -(s • u) ∈ C := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
    have hval : s * ‖u‖ = δ / 2 := by dsimp [s]; field_simp
    linarith)
  exact smul_ne_zero hs.ne' hu (hC hsu hnsu)

private lemma ray_subset_frontier_of_mem_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {C : ProperCone ℝ E} (hC_sal : C.IsSalient) {z : E}
    (hz_fr : z ∈ frontier (C : Set E)) :
    (PointedCone.hull ℝ ({z} : Set E) : Set E) ⊆ frontier (C : Set E) := by
  rintro w hw
  obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hw
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [zero_smul, frontier_eq_diff_interior_of_isClosed C.isClosed]
    exact ⟨C.zero_mem, zero_notMem_interior_of_isSalient hC_sal⟩
  · let e : E ≃ₜ E := Homeomorph.smulOfNeZero (r⁻¹) (inv_ne_zero hr_pos.ne')
    have hset : e ⁻¹' (C : Set E) = (C : Set E) := by
      ext q; refine ⟨fun hq ↦ ?_, fun hq ↦ C.smul_mem hq (inv_nonneg.mpr hr_pos.le)⟩
      simpa [e, smul_inv_smul₀ hr_pos.ne'] using C.smul_mem hq hr_pos.le
    have hfr := e.preimage_frontier (C : Set E)
    rw [hset] at hfr
    rw [← hfr]; change e (r • z) ∈ frontier (C : Set E)
    simpa [e, inv_smul_smul₀ hr_pos.ne'] using hz_fr

private lemma openSegment_mem_interior_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs_conv : Convex ℝ s) {x y : E} (hx : x ∈ interior s) (hy : y ∈ s)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    (1 - t) • x + t • y ∈ interior s :=
  hs_conv.openSegment_interior_closure_subset_interior hx (subset_closure hy)
    ⟨1 - t, t, sub_pos.mpr ht₁, ht₀, sub_add_cancel 1 t, rfl⟩

private lemma isFaceOf_proper_subset_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {F : PointedCone ℝ E} (hF : F.IsFaceOf C.toPointedCone)
    (hF_ne : F ≠ C.toPointedCone) :
    (F : Set E) ⊆ frontier (C : Set E) := by
  intro x hxF
  rw [frontier_eq_diff_interior_of_isClosed C.isClosed]
  refine ⟨hF.le hxF, fun hx_int ↦ hF_ne (le_antisymm hF.le fun y hyC ↦ ?_)⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  by_cases hy0 : y = 0
  · rw [hy0]; exact F.zero_mem
  · have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let t : ℝ := r / (2 * ‖y‖)
    have ht : 0 < t := div_pos hr (by positivity)
    have hzC : x - t • y ∈ C := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht.le]
      have hval : t * ‖y‖ = r / 2 := by dsimp [t]; field_simp
      linarith)
    have hsum : (x - t • y) + t • y ∈ F := by rwa [sub_add_cancel]
    have htyF : t • y ∈ F := hF.mem_of_add_mem_right hzC (C.smul_mem hyC ht.le) hsum
    have hinv : t⁻¹ • (t • y) ∈ F := F.smul_mem (inv_nonneg.mpr ht.le) htyF
    simpa [inv_smul_smul₀ ht.ne'] using hinv

private lemma continuousLinearMap_le_of_lt_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs_conv : Convex ℝ s) (hs_closed : IsClosed s)
    (hs_int : (interior s).Nonempty) (f : E →L[ℝ] ℝ) {α : ℝ}
    (hf_int : ∀ y ∈ interior s, α < f y) {z : E} (hz : z ∈ s) :
    α ≤ f z := by
  have hmem_cl : z ∈ closure (interior s) := by
    rw [hs_conv.closure_interior_eq_closure_of_nonempty_interior hs_int, hs_closed.closure_eq]
    exact hz
  have himg : f z ∈ closure (f '' interior s) :=
    mem_closure_image f.continuous.continuousAt hmem_cl
  exact isClosed_Ici.closure_subset_iff.mpr
    (image_subset_iff.mpr fun y hy ↦ (hf_int y hy).le) himg

private lemma exists_ne_zero_mem_normalCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : ProperCone ℝ E} (hC : C.IsSolid) {x : E}
    (hx_fr : x ∈ frontier (C : Set E)) :
    (Optimization.normalCone (C : Set E) x \ {0}).Nonempty := by
  have hxC : x ∈ C := frontier_subset_of_isClosed C.isClosed hx_fr
  obtain ⟨f₀, hf₀_int⟩ :=
    geometric_hahn_banach_open_point C.convex.interior isOpen_interior hx_fr.2
  let f : E →L[ℝ] ℝ := -f₀
  let α : ℝ := f x
  have hf_int : ∀ b ∈ interior (C : Set E), α < f b := fun b hb ↦ by
    dsimp [f, α]; exact neg_lt_neg (hf₀_int b hb)
  have hfx : f x ≤ α := le_rfl
  let w : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfw : ∀ z : E, f z = ⟪w, z⟫_ℝ := fun z ↦ by
    rw [← InnerProductSpace.toDual_apply_apply]; simp [w]
  have hf_C : ∀ z ∈ C, α ≤ f z := fun z hzC ↦
    continuousLinearMap_le_of_lt_interior C.convex C.isClosed hC f hf_int hzC
  have hα : α ≤ 0 := by simpa using hf_C 0 C.zero_mem
  have hfx_le : f x ≤ 0 := hfx.trans hα
  have hw_C : ∀ z ∈ C, 0 ≤ ⟪w, z⟫_ℝ := fun z hzC ↦ by
    by_contra hneg; push Not at hneg
    have hpos : 0 < -⟪w, z⟫_ℝ := neg_pos.mpr hneg
    let t : ℝ := (|α| + 1) / (-⟪w, z⟫_ℝ)
    have ht : 0 < t := div_pos (by positivity) hpos
    have htz := hf_C (t • z) (C.smul_mem hzC ht.le)
    rw [hfw, inner_smul_right] at htz
    have hval : t * ⟪w, z⟫_ℝ = -(|α| + 1) := by
      dsimp [t]
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    linarith [neg_abs_le α]
  have hfx_eq : f x = 0 := le_antisymm hfx_le (by rw [hfw]; exact hw_C x hxC)
  have hw0 : w ≠ 0 := by
    intro hw0
    obtain ⟨u₀, hu₀⟩ := hC
    have h1 := hf_int u₀ hu₀
    rw [hfw, hw0, inner_zero_left] at h1
    linarith
  refine ⟨-w, ⟨hxC, fun u huC ↦ ?_⟩, neg_ne_zero.mpr hw0⟩
  rw [inner_sub_right, inner_neg_left, inner_neg_left, ← hfw, ← hfw, hfx_eq, neg_zero, sub_zero,
    neg_nonpos, hfw]
  exact hw_C u huC

/-! ### Definitions of Strictly Convex Cones and Smooth Cones -/

section StrictlyConvexDef

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- A proper cone `C` is *strictly convex* if `C` is regular (both salient and solid) and every
proper nonzero face of `C` has linear dimension `1`. -/
def IsStrictlyConvex (C : ProperCone ℝ E) : Prop :=
  C.IsRegular ∧
    ∀ F : PointedCone ℝ E, F.IsFaceOf C.toPointedCone → F ≠ ⊥ → F ≠ C.toPointedCone →
      Module.finrank ℝ (Submodule.span ℝ (F : Set E)) = 1

/-- Definitional equality for `PaperLib.Optimization.Conic.IsStrictlyConvex`. -/
lemma isStrictlyConvex_def (C : ProperCone ℝ E) :
    IsStrictlyConvex C =
      (C.IsRegular ∧
        ∀ F : PointedCone ℝ E, F.IsFaceOf C.toPointedCone → F ≠ ⊥ → F ≠ C.toPointedCone →
          Module.finrank ℝ (Submodule.span ℝ (F : Set E)) = 1) :=
  propext Iff.rfl

/-- Logical characterization of `PaperLib.Optimization.Conic.IsStrictlyConvex`. -/
@[grind =] lemma isStrictlyConvex_iff {C : ProperCone ℝ E} :
    IsStrictlyConvex C ↔
      C.IsRegular ∧
        ∀ F : PointedCone ℝ E, F.IsFaceOf C.toPointedCone → F ≠ ⊥ → F ≠ C.toPointedCone →
          Module.finrank ℝ (Submodule.span ℝ (F : Set E)) = 1 :=
  Iff.rfl

/-- Every strictly convex proper cone is regular. -/
theorem IsStrictlyConvex.isRegular {C : ProperCone ℝ E} (hC : IsStrictlyConvex C) : C.IsRegular :=
  hC.1

end StrictlyConvexDef

section SmoothDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A proper cone `C` in a real inner product space is *smooth* if `C` is regular and at every
nonzero boundary point `x ∈ frontier (C : Set E)`, the normal cone
`Optimization.normalCone (C : Set E) x` has linear dimension `1`. -/
def IsSmooth (C : ProperCone ℝ E) : Prop :=
  C.IsRegular ∧
    ∀ x ∈ frontier (C : Set E), x ≠ 0 →
      Module.finrank ℝ (Submodule.span ℝ (Optimization.normalCone (C : Set E) x)) = 1

/-- Definitional equality for `PaperLib.Optimization.Conic.IsSmooth`. -/
lemma isSmooth_def (C : ProperCone ℝ E) :
    IsSmooth C =
      (C.IsRegular ∧
        ∀ x ∈ frontier (C : Set E), x ≠ 0 →
          Module.finrank ℝ (Submodule.span ℝ (Optimization.normalCone (C : Set E) x)) = 1) :=
  propext Iff.rfl

/-- Logical characterization of `PaperLib.Optimization.Conic.IsSmooth`. -/
@[grind =] lemma isSmooth_iff {C : ProperCone ℝ E} :
    IsSmooth C ↔
      C.IsRegular ∧
        ∀ x ∈ frontier (C : Set E), x ≠ 0 →
          Module.finrank ℝ (Submodule.span ℝ (Optimization.normalCone (C : Set E) x)) = 1 :=
  Iff.rfl

/-- Every smooth proper cone is regular. -/
theorem IsSmooth.isRegular {C : ProperCone ℝ E} (hC : IsSmooth C) : C.IsRegular :=
  hC.1

/-- A proper cone `C` in a real inner product space is *strictly convex and smooth* if it is both
strictly convex and smooth. -/
def IsStrictlyConvexAndSmooth (C : ProperCone ℝ E) : Prop :=
  IsStrictlyConvex C ∧ IsSmooth C

/-- Definitional equality for `PaperLib.Optimization.Conic.IsStrictlyConvexAndSmooth`. -/
lemma isStrictlyConvexAndSmooth_def (C : ProperCone ℝ E) :
    IsStrictlyConvexAndSmooth C = (IsStrictlyConvex C ∧ IsSmooth C) :=
  propext Iff.rfl

/-- Logical characterization of `PaperLib.Optimization.Conic.IsStrictlyConvexAndSmooth`. -/
@[grind =] lemma isStrictlyConvexAndSmooth_iff {C : ProperCone ℝ E} :
    IsStrictlyConvexAndSmooth C ↔ IsStrictlyConvex C ∧ IsSmooth C :=
  Iff.rfl

/-- Every strictly convex and smooth proper cone is strictly convex. -/
theorem IsStrictlyConvexAndSmooth.isStrictlyConvex {C : ProperCone ℝ E}
    (hC : IsStrictlyConvexAndSmooth C) : IsStrictlyConvex C :=
  hC.1

/-- Every strictly convex and smooth proper cone is smooth. -/
theorem IsStrictlyConvexAndSmooth.isSmooth {C : ProperCone ℝ E}
    (hC : IsStrictlyConvexAndSmooth C) : IsSmooth C :=
  hC.2

/-- Every strictly convex and smooth proper cone is regular. -/
theorem IsStrictlyConvexAndSmooth.isRegular {C : ProperCone ℝ E}
    (hC : IsStrictlyConvexAndSmooth C) : C.IsRegular :=
  hC.1.isRegular

end SmoothDef

/-! ### Subspace Sections in Real Normed Spaces -/

section NormedConeTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a linear subspace `L` meets `interior (C : Set E)`, then every affine translate `u +ᵥ L`
also meets `interior (C : Set E)`. -/
theorem exists_mem_add_subspace_interior {C : ProperCone ℝ E} {L : Submodule ℝ E}
    (hL : ((L : Set E) ∩ interior (C : Set E)).Nonempty) (u : E) :
    ∃ v ∈ L, u + v ∈ interior (C : Set E) := by
  obtain ⟨v₀, hv₀L, hv₀_int⟩ := hL
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv₀_int)
  have hball_int : Metric.ball v₀ r ⊆ interior (C : Set E) :=
    interior_maximal hball Metric.isOpen_ball
  let t : ℝ := (2 * ‖u‖ + 1) / r
  have ht : 0 < t := div_pos (by positivity) hr
  have hz_ball : t⁻¹ • u + v₀ ∈ Metric.ball v₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have hinv : t⁻¹ = r / (2 * ‖u‖ + 1) := by dsimp [t]; rw [inv_div]
    rw [hinv, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have hnorm : ‖u‖ < 2 * ‖u‖ + 1 := by linarith [norm_nonneg u]
    exact mul_lt_mul_of_pos_left hnorm hr
  have hz_int : t⁻¹ • u + v₀ ∈ interior (C : Set E) := hball_int hz_ball
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne')
  have hset : e ⁻¹' (C : Set E) = (C : Set E) := by
    ext w
    refine ⟨fun hw ↦ ?_, fun hw ↦ C.smul_mem hw (inv_nonneg.mpr ht.le)⟩
    simpa [e, smul_inv_smul₀ ht.ne'] using C.smul_mem hw ht.le
  have hint := e.preimage_interior (C : Set E)
  rw [hset] at hint
  have hu_int : u + t • v₀ ∈ interior (C : Set E) := by
    rw [← hint]
    change e (u + t • v₀) ∈ interior (C : Set E)
    have heq : e (u + t • v₀) = t⁻¹ • u + v₀ := by
      change t⁻¹ • (u + t • v₀) = t⁻¹ • u + v₀
      rw [smul_add, inv_smul_smul₀ ht.ne']
    rwa [heq]
  exact ⟨t • v₀, L.smul_mem t hv₀L, hu_int⟩

/-- If `L₁ ∩ C = L₂ ∩ C` and `L₁` meets `interior (C : Set E)`, then `L₁ = L₂`. -/
theorem eq_of_inf_cone_eq_of_inter_interior_nonempty {C : ProperCone ℝ E}
    {L₁ L₂ : Submodule ℝ E} (hL₁ : ((L₁ : Set E) ∩ interior (C : Set E)).Nonempty)
    (heq : (L₁ : Set E) ∩ (C : Set E) = (L₂ : Set E) ∩ (C : Set E)) :
    L₁ = L₂ := by
  have hsub : ∀ {A B : Submodule ℝ E}, ((A : Set E) ∩ interior (C : Set E)).Nonempty →
      (A : Set E) ∩ (C : Set E) = (B : Set E) ∩ (C : Set E) → A ≤ B := by
    intro A B ⟨u₀, hu₀A, hu₀_int⟩ hAB u huA
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu₀_int)
    by_cases hu0 : u = 0
    · rw [hu0]; exact B.zero_mem
    · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let c : ℝ := r / (2 * ‖u‖)
      have hc : 0 < c := div_pos hr (by positivity)
      let u₁ : E := u₀ + c • u
      have hu₁C : u₁ ∈ C := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hc.le]
        have hval : c * ‖u‖ = r / 2 := by dsimp [c]; field_simp
        linarith)
      have hu₁B : u₁ ∈ B := by
        have hmemA : u₁ ∈ (A : Set E) ∩ (C : Set E) := ⟨A.add_mem hu₀A (A.smul_mem c huA), hu₁C⟩
        rw [hAB] at hmemA; exact hmemA.1
      have hu₀B : u₀ ∈ B := by
        have hmemA : u₀ ∈ (A : Set E) ∩ (C : Set E) := ⟨hu₀A, interior_subset hu₀_int⟩
        rw [hAB] at hmemA; exact hmemA.1
      have hcu : c • u ∈ B := by
        have := B.sub_mem hu₁B hu₀B
        rwa [add_sub_cancel_left] at this
      simpa [inv_smul_smul₀ hc.ne'] using B.smul_mem c⁻¹ hcu
  have hL₂ : ((L₂ : Set E) ∩ interior (C : Set E)).Nonempty := by
    obtain ⟨u₀, hu₀L₁, hu₀_int⟩ := hL₁
    have hu₀L₂ : u₀ ∈ (L₂ : Set E) ∩ (C : Set E) := heq ▸ ⟨hu₀L₁, interior_subset hu₀_int⟩
    exact ⟨u₀, hu₀L₂.1, hu₀_int⟩
  exact le_antisymm (hsub hL₁ heq) (hsub hL₂ heq.symm)

end NormedConeTheory

/-! ### Regular Cones, Polar Cones, and Orthogonal Subspaces -/

section RegularConeTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space, `C.polar` is regular if and only if `C` is
regular. -/
theorem isRegular_polar_iff {C : ProperCone ℝ E} : C.polar.IsRegular ↔ C.IsRegular := by
  have hinner : (ProperCone.innerDual (C : Set E)).IsRegular ↔ C.IsRegular :=
    isRegular_innerDual_iff
  rw [← hinner, ProperCone.isRegular_iff, ProperCone.isRegular_iff]
  refine and_congr ?_ ?_
  · simp only [isSalient_iff, mem_polar_iff_neg_mem_innerDual]
    exact ⟨fun h x hx hnx ↦ neg_eq_zero.mp (h (by simpa using hx) (by simpa using hnx)),
      fun h x hx hnx ↦ neg_eq_zero.mp (h (by simpa using hx) (by simpa using hnx))⟩
  · let e : E ≃ₜ E := Homeomorph.neg E
    have hset : (C.polar : Set E) = e ⁻¹' (ProperCone.innerDual (C : Set E) : Set E) := by
      ext y; exact mem_polar_iff_neg_mem_innerDual
    rw [isSolid_iff, isSolid_iff, hset, ← e.preimage_interior]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨-y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨-y, by simpa [e] using hy⟩⟩

/-- If `C` is a closed convex cone and `x ∈ frontier (C : Set E)` is nonzero, then
`Optimization.normalCone (C : Set E) x = {y ∈ frontier (C.polar : Set E) | ⟪y, x⟫_ℝ = 0}`. -/
theorem mem_normalCone_iff_of_mem_frontier {C : ProperCone ℝ E}
    {x y : E} (hx_fr : x ∈ frontier (C : Set E)) (hx0 : x ≠ 0) :
    y ∈ Optimization.normalCone (C : Set E) x ↔
      y ∈ frontier (C.polar : Set E) ∧ ⟪y, x⟫_ℝ = 0 := by
  have hxC : x ∈ C := frontier_subset_of_isClosed C.isClosed hx_fr
  rw [Optimization.mem_normalCone_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun ⟨hy_fr, horth⟩ ↦ ⟨hxC, fun u hu ↦ ?_⟩⟩
  · have h2x : ⟪y, (2 : ℝ) • x - x⟫_ℝ ≤ 0 := hle ((2 : ℝ) • x) (C.smul_mem hxC zero_le_two)
    rw [two_smul, add_sub_cancel_right] at h2x
    have h0x : ⟪y, 0 - x⟫_ℝ ≤ 0 := hle 0 C.zero_mem
    rw [zero_sub, inner_neg_right, neg_nonpos] at h0x
    have horth : ⟪y, x⟫_ℝ = 0 := le_antisymm h2x h0x
    have hypol : y ∈ C.polar := by
      rw [mem_polar_iff]; intro u hu
      have h1 := hle u hu
      rw [inner_sub_right, horth, sub_zero, real_inner_comm] at h1
      exact h1
    have hynotint : y ∉ interior (C.polar : Set E) := by
      intro hyint
      have hneg_int : -y ∈ interior (ProperCone.innerDual (C : Set E) : Set E) := by
        let e : E ≃ₜ E := Homeomorph.neg E
        have hset : (C.polar : Set E) = e ⁻¹' (ProperCone.innerDual (C : Set E) : Set E) := by
          ext w; exact mem_polar_iff_neg_mem_innerDual
        rw [hset, ← e.preimage_interior] at hyint; exact hyint
      have hx_dual : x ∈ ProperCone.innerDual (ProperCone.innerDual (C : Set E) : Set E) := by
        rw [ProperCone.innerDual_innerDual]; exact hxC
      have hpos := inner_pos_of_mem_interior_of_mem_innerDual hneg_int hx_dual hx0
      rw [inner_neg_left, horth, neg_zero] at hpos
      exact lt_irrefl 0 hpos
    refine ⟨?_, horth⟩
    rw [frontier_eq_diff_interior_of_isClosed C.polar.isClosed]
    exact ⟨hypol, hynotint⟩
  · have hypol : y ∈ C.polar := frontier_subset_of_isClosed C.polar.isClosed hy_fr
    rw [inner_sub_right, horth, sub_zero, real_inner_comm]
    exact mem_polar_iff.mp hypol u hu

/-- Two nonzero vectors on the same ray of `frontier C` have identical normal cones. -/
theorem normalCone_eq_of_mem_ray {C : ProperCone ℝ E} {x y : E}
    (hx_fr : x ∈ frontier (C : Set E)) (hx0 : x ≠ 0) (hy0 : y ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hxy : y = r • x) :
    Optimization.normalCone (C : Set E) x = Optimization.normalCone (C : Set E) y := by
  have hr_pos : 0 < r := lt_of_le_of_ne hr fun h0 ↦ hy0 (by simp [hxy, ← h0])
  have hy_fr : y ∈ frontier (C : Set E) := by
    let e : E ≃ₜ E := Homeomorph.smulOfNeZero (r⁻¹) (inv_ne_zero hr_pos.ne')
    have hset : e ⁻¹' (C : Set E) = (C : Set E) := by
      ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ C.smul_mem hw (inv_nonneg.mpr hr_pos.le)⟩
      simpa [e, smul_inv_smul₀ hr_pos.ne'] using C.smul_mem hw hr_pos.le
    have hfr := e.preimage_frontier (C : Set E)
    rw [hset] at hfr
    rw [← hfr]; change e y ∈ frontier (C : Set E)
    simpa [e, hxy, inv_smul_smul₀ hr_pos.ne'] using hx_fr
  ext z
  rw [mem_normalCone_iff_of_mem_frontier hx_fr hx0,
    mem_normalCone_iff_of_mem_frontier hy_fr hy0,
    hxy, inner_smul_right, mul_eq_zero, or_iff_right hr_pos.ne']

/-- In a finite-dimensional real inner product space, for a regular cone `C` and linear subspace
`L`, `L` meets `interior (C.polar : Set E)` if and only if `Lᗮ ∩ C = {0}`. -/
theorem inter_interior_polar_nonempty_iff_orthogonal_inf_eq_bot {C : ProperCone ℝ E}
    (hC : C.IsRegular) (L : Submodule ℝ E) :
    ((L : Set E) ∩ interior (C.polar : Set E)).Nonempty ↔ ∀ x ∈ Lᗮ, x ∈ C → x = 0 := by
  constructor
  · rintro ⟨y, hyL, hy_int⟩ x hxL hxC
    by_contra hx0
    have hneg_int : -y ∈ interior (ProperCone.innerDual (C : Set E) : Set E) := by
      let e : E ≃ₜ E := Homeomorph.neg E
      have hset : (C.polar : Set E) = e ⁻¹' (ProperCone.innerDual (C : Set E) : Set E) := by
        ext w; exact mem_polar_iff_neg_mem_innerDual
      rw [hset, ← e.preimage_interior] at hy_int; exact hy_int
    have hx_dual : x ∈ ProperCone.innerDual (ProperCone.innerDual (C : Set E) : Set E) := by
      rw [ProperCone.innerDual_innerDual]; exact hxC
    have hpos := inner_pos_of_mem_interior_of_mem_innerDual hneg_int hx_dual hx0
    have horth : ⟪y, x⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hyL hxL
    rw [inner_neg_left, horth, neg_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro horth
    by_contra hdisj
    have hdisj' : Disjoint (interior (C.polar : Set E)) (L : Set E) :=
      disjoint_left.mpr fun y hy_int hyL ↦ hdisj ⟨y, hyL, hy_int⟩
    have hpol_reg : C.polar.IsRegular := isRegular_polar_iff.mpr hC
    obtain ⟨f₀, α₀, hf₀_int, hf₀_L⟩ :=
      geometric_hahn_banach_open C.polar.convex.interior isOpen_interior L.convex hdisj'
    let f : E →L[ℝ] ℝ := -f₀
    let α : ℝ := -α₀
    have hf_L : ∀ a ∈ L, f a ≤ α := fun a ha ↦ neg_le_neg (hf₀_L a ha)
    have hf_int : ∀ b ∈ interior (C.polar : Set E), α < f b := fun b hb ↦ neg_lt_neg (hf₀_int b hb)
    have hα : 0 ≤ α := by simpa using hf_L 0 L.zero_mem
    let w : E := (InnerProductSpace.toDual ℝ E).symm f
    have hfw : ∀ z : E, f z = ⟪w, z⟫_ℝ := fun z ↦ by
      rw [← InnerProductSpace.toDual_apply_apply]; simp [w]
    have hw_L : w ∈ Lᗮ := by
      rw [Submodule.mem_orthogonal]; intro v hvL
      have hle_pos : ∀ t : ℝ, t * ⟪w, v⟫_ℝ ≤ α := fun t ↦ by
        have h := hf_L (t • v) (L.smul_mem t hvL)
        rw [hfw, inner_smul_right] at h; exact h
      by_contra hne
      have hwv_ne : ⟪w, v⟫_ℝ ≠ 0 := fun h0 ↦ hne (by rw [real_inner_comm]; exact h0)
      let t : ℝ := (α + 1) / ⟪w, v⟫_ℝ
      have h1 := hle_pos t
      have hval : t * ⟪w, v⟫_ℝ = α + 1 := by
        dsimp [t]; rw [div_mul_cancel₀ _ hwv_ne]
      linarith
    have hf_pol : ∀ u ∈ C.polar, α ≤ f u := fun u hu ↦
      continuousLinearMap_le_of_lt_interior C.polar.convex C.polar.isClosed
        hpol_reg.isSolid f hf_int hu
    have hw_C : -w ∈ C := by
      rw [← polar_polar C, mem_polar_iff]; intro u hu
      rw [inner_neg_right, neg_nonpos]
      by_contra hneg; push Not at hneg
      have hpos : 0 < -⟪u, w⟫_ℝ := neg_pos.mpr hneg
      let t : ℝ := (α + 1) / (-⟪u, w⟫_ℝ)
      have ht : 0 < t := div_pos (by positivity) hpos
      have htu := hf_pol (t • u) (C.polar.smul_mem hu ht.le)
      rw [hfw, inner_smul_right, real_inner_comm] at htu
      have hval : t * ⟪u, w⟫_ℝ = -(α + 1) := by
        dsimp [t]
        rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
      linarith
    have hw0 : w = 0 := neg_eq_zero.mp (horth (-w) (Lᗮ.neg_mem hw_L) hw_C)
    obtain ⟨u₀, hu₀⟩ := hpol_reg.isSolid
    have h0 := hf_int u₀ hu₀
    rw [hfw, hw0, inner_zero_left] at h0
    linarith

/-- For a regular cone `C` and linear subspace `L`, `{0} ≠ L ∩ C.polar ⊆ frontier C.polar` holds if
and only if `{0} ≠ Lᗮ ∩ C ⊆ frontier C`. -/
theorem orthogonal_inf_subset_frontier_iff {C : ProperCone ℝ E} (hC : C.IsRegular)
    (L : Submodule ℝ E) :
    ((((L : Set E) ∩ (C.polar : Set E)) \ {0}).Nonempty ∧
        (L : Set E) ∩ (C.polar : Set E) ⊆ frontier (C.polar : Set E)) ↔
      ((((Lᗮ : Set E) ∩ (C : Set E)) \ {0}).Nonempty ∧
        (Lᗮ : Set E) ∩ (C : Set E) ⊆ frontier (C : Set E)) := by
  have hpol_reg : C.polar.IsRegular := isRegular_polar_iff.mpr hC
  have h1 := inter_interior_polar_nonempty_iff_orthogonal_inf_eq_bot hC L
  have h2 := inter_interior_polar_nonempty_iff_orthogonal_inf_eq_bot hpol_reg Lᗮ
  rw [polar_polar, Submodule.orthogonal_orthogonal] at h2
  have hfr_iff : ∀ {K : ProperCone ℝ E} {M : Submodule ℝ E},
      (M : Set E) ∩ (K : Set E) ⊆ frontier (K : Set E) ↔
        ¬ ((M : Set E) ∩ interior (K : Set E)).Nonempty := by
    intro K M
    rw [frontier_eq_diff_interior_of_isClosed K.isClosed]
    refine ⟨fun h ⟨y, hyM, hy_int⟩ ↦ (h ⟨hyM, interior_subset hy_int⟩).2 hy_int,
      fun h y ⟨hyM, hyK⟩ ↦ ⟨hyK, fun hy_int ↦ h ⟨y, hyM, hy_int⟩⟩⟩
  have hne_iff : ∀ {K : ProperCone ℝ E} {M : Submodule ℝ E},
      (((M : Set E) ∩ (K : Set E)) \ {0}).Nonempty ↔ ¬ (∀ x ∈ M, x ∈ K → x = 0) := by
    intro K M
    refine ⟨fun ⟨x, ⟨hxM, hxK⟩, hx0⟩ hall ↦ hx0 (hall x hxM hxK), fun hnot ↦ ?_⟩
    by_contra hemp
    exact hnot fun x hxM hxK ↦ by
      by_contra hx0
      exact hemp ⟨x, ⟨hxM, hxK⟩, hx0⟩
  rw [hfr_iff, hfr_iff, hne_iff, hne_iff, h1, h2]
  tauto

end RegularConeTheory

/-! ### Characterizations of Strictly Convex Cones -/

section StrictlyConvexTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A regular cone `C` is strictly convex if and only if every ray lying on `frontier (C : Set E)`
is an extreme ray (face) of `C`. -/
theorem isStrictlyConvex_iff_forall_ray_frontier_isFaceOf {C : ProperCone ℝ E} (hC : C.IsRegular) :
    IsStrictlyConvex C ↔
      ∀ z : E, z ≠ 0 → (PointedCone.hull ℝ ({z} : Set E) : Set E) ⊆ frontier (C : Set E) →
        (PointedCone.hull ℝ ({z} : Set E)).IsFaceOf C.toPointedCone := by
  refine ⟨fun hSC z hz0 hray_fr ↦ ?_, fun hray ↦ ⟨hC, fun F hF hF_bot hF_ne ↦ ?_⟩⟩
  · have hdisj : Disjoint (interior (C : Set E))
        ((PointedCone.hull ℝ ({z} : Set E) : PointedCone ℝ E) : Set E) :=
      disjoint_left.mpr fun _ hx_int hx_ray ↦ (hray_fr hx_ray).2 hx_int
    obtain ⟨f, α, hf_int, hf_ray⟩ :=
      geometric_hahn_banach_open C.convex.interior isOpen_interior
        (PointedCone.hull ℝ ({z} : Set E)).convex hdisj
    have hα : α ≤ 0 := by simpa using hf_ray 0 (PointedCone.hull ℝ ({z} : Set E)).zero_mem
    have hf_C_le : ∀ x ∈ C, f x ≤ α := fun x hxC ↦ by
      have h := continuousLinearMap_le_of_lt_interior C.convex C.isClosed hC.isSolid
        (-f) (fun y hy ↦ neg_lt_neg (hf_int y hy)) hxC
      simpa using h
    have hα_zero : α = 0 := le_antisymm hα (by simpa using hf_C_le 0 C.zero_mem)
    have hf_nonpos : ∀ x ∈ C, f x ≤ 0 := fun x hxC ↦ hα_zero ▸ hf_C_le x hxC
    have hf_ray_zero : ∀ x ∈ PointedCone.hull ℝ ({z} : Set E), f x = 0 := fun x hx ↦
      le_antisymm (hf_nonpos x (frontier_subset_of_isClosed C.isClosed (hray_fr hx)))
        (hα_zero ▸ hf_ray x hx)
    let Fexp : PointedCone ℝ E :=
      { carrier := {x ∈ C | f x = 0}
        add_mem' := fun ⟨hxC, hfx⟩ ⟨hyC, hfy⟩ ↦ ⟨C.add_mem hxC hyC, by simp [hfx, hfy]⟩
        zero_mem' := ⟨C.zero_mem, map_zero f⟩
        smul_mem' := fun c _ ⟨hxC, hfx⟩ ↦ ⟨C.smul_mem hxC c.2, by simp [hfx]⟩ }
    have hFexp_face : Fexp.IsFaceOf C.toPointedCone :=
      PointedCone.IsFaceOf.of_mem_of_add_mem_left (fun _ hx ↦ hx.1) fun {u v} hu hv ⟨_, huv⟩ ↦ by
        have hfu := hf_nonpos u hu
        have hfv := hf_nonpos v hv
        rw [map_add] at huv
        exact ⟨hu, by linarith⟩
    have hray_le : PointedCone.hull ℝ ({z} : Set E) ≤ Fexp := by
      intro w hw
      obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hw
      have hzC : z ∈ C := frontier_subset_of_isClosed C.isClosed
        (hray_fr (PointedCone.subset_hull (mem_singleton z)))
      have hfz : f z = 0 := hf_ray_zero z (PointedCone.subset_hull (mem_singleton z))
      exact ⟨C.smul_mem hzC hr, by simp [hfz]⟩
    have hFexp_ne_bot : Fexp ≠ ⊥ := fun hbot ↦
      hull_singleton_ne_bot hz0 (le_bot_iff.mp (hbot ▸ hray_le))
    have hFexp_ne_top : Fexp ≠ C.toPointedCone := by
      intro htop
      obtain ⟨u₀, hu₀⟩ := hC.isSolid
      have hu₀F : u₀ ∈ Fexp := htop ▸ interior_subset hu₀
      have h1 := hf_int u₀ hu₀
      rw [hu₀F.2] at h1; linarith
    have hdim : Module.finrank ℝ (Submodule.span ℝ (Fexp : Set E)) = 1 :=
      hSC.2 Fexp hFexp_face hFexp_ne_bot hFexp_ne_top
    have hle_span : Submodule.span ℝ
        ((PointedCone.hull ℝ ({z} : Set E) : PointedCone ℝ E) : Set E) ≤
        Submodule.span ℝ (Fexp : Set E) := Submodule.span_mono hray_le
    have hspan_eq : Submodule.span ℝ
        ((PointedCone.hull ℝ ({z} : Set E) : PointedCone ℝ E) : Set E) =
        Submodule.span ℝ (Fexp : Set E) :=
      Submodule.eq_of_le_of_finrank_eq hle_span ((finrank_span_hull_singleton hz0).trans hdim.symm)
    have hFexp_eq : Fexp = PointedCone.hull ℝ ({z} : Set E) := by
      refine le_antisymm (fun w hwF ↦ ?_) hray_le
      have hw_span : w ∈ Submodule.span ℝ ({z} : Set E) := by
        rw [← span_hull_singleton_eq, hspan_eq]; exact Submodule.subset_span hwF
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw_span
      rw [PointedCone.mem_hull_singleton]
      rcases le_or_gt 0 c with hc | hc
      · exact ⟨c, hc, rfl⟩
      · exfalso
        have hzC : z ∈ C := frontier_subset_of_isClosed C.isClosed
          (hray_fr (PointedCone.subset_hull (mem_singleton z)))
        have hneg : (-c) • z ∈ C := C.smul_mem hzC (by linarith)
        have hneg' : -(c • z) ∈ C := by rwa [neg_smul] at hneg
        exact smul_ne_zero hc.ne hz0 (hC.isSalient hwF.1 hneg')
    rwa [← hFexp_eq]
  · have hF_fr : (F : Set E) ⊆ frontier (C : Set E) := isFaceOf_proper_subset_frontier hF hF_ne
    have hF_nonempty : ∃ x ∈ F, x ≠ (0 : E) := by
      by_contra hall; push Not at hall
      apply hF_bot
      rw [eq_bot_iff]; intro x hxF
      rw [Submodule.mem_bot]; exact hall x hxF
    obtain ⟨x, hxF, hx0⟩ := hF_nonempty
    have hF_eq : F = PointedCone.hull ℝ ({x} : Set E) := by
      refine le_antisymm (fun y hyF ↦ ?_) fun w hw ↦ by
        obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hw
        exact F.smul_mem hr hxF
      let u : E := x + y
      have huF : u ∈ F := F.add_mem hxF hyF
      have hu0 : u ≠ 0 := by
        intro h0
        have hy_neg : y = -x := eq_neg_of_add_eq_zero_right h0
        exact hx0 (hC.isSalient (hF.le hxF) (hy_neg ▸ hF.le hyF))
      have hnontriv : Nontrivial E := ⟨⟨u, 0, hu0⟩⟩
      have hface_u := hray u hu0 (ray_subset_frontier_of_mem_frontier hC.isSalient (hF_fr huF))
      have hx_mem_u : x ∈ PointedCone.hull ℝ ({u} : Set E) :=
        hface_u.mem_of_add_mem_left (hF.le hxF) (hF.le hyF)
          (PointedCone.subset_hull (mem_singleton u))
      have hy_mem_u : y ∈ PointedCone.hull ℝ ({u} : Set E) :=
        hface_u.mem_of_add_mem_right (hF.le hxF) (hF.le hyF)
          (PointedCone.subset_hull (mem_singleton u))
      obtain ⟨r₁, hr₁, hr₁_eq⟩ := PointedCone.mem_hull_singleton.mp hx_mem_u
      obtain ⟨r₂, hr₂, hr₂_eq⟩ := PointedCone.mem_hull_singleton.mp hy_mem_u
      have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁ fun h0 ↦ hx0 (by rw [← hr₁_eq, ← h0, zero_smul])
      rw [PointedCone.mem_hull_singleton]
      refine ⟨r₂ / r₁, div_nonneg hr₂ hr₁_pos.le, ?_⟩
      calc (r₂ / r₁) • x = (r₂ / r₁) • (r₁ • u) := by rw [hr₁_eq]
        _ = ((r₂ / r₁) * r₁) • u := (mul_smul (r₂ / r₁) r₁ u).symm
        _ = r₂ • u := by rw [div_mul_cancel₀ _ hr₁_pos.ne']
        _ = y := hr₂_eq
    rw [hF_eq]
    exact finrank_span_hull_singleton hx0

/-- A regular cone `C` is strictly convex if and only if for every two nonzero vectors `x, y ∈ C`
that are not positive scalar multiples of each other, `openSegment ℝ x y ⊆ interior (C : Set E)`. -/
theorem isStrictlyConvex_iff_openSegment_subset_interior {C : ProperCone ℝ E} (hC : C.IsRegular) :
    IsStrictlyConvex C ↔
      ∀ {x y : E}, x ∈ C → x ≠ 0 → y ∈ C → y ≠ 0 → (∀ r : ℝ, 0 < r → y ≠ r • x) →
        openSegment ℝ x y ⊆ interior (C : Set E) := by
  rw [isStrictlyConvex_iff_forall_ray_frontier_isFaceOf hC]
  refine ⟨fun hray x y hxC hx0 hyC hy0 hnot_col z hz_seg ↦ ?_, fun hseg z hz0 hray_fr ↦ ?_⟩
  · rcases Classical.em (x ∈ interior (C : Set E)) with hx_int | hx_not_int
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
      have hb1 : b < 1 := by linarith
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      exact openSegment_mem_interior_left C.convex hx_int hyC hb hb1
    · rcases Classical.em (y ∈ interior (C : Set E)) with hy_int | hy_not_int
      · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
        have ha1 : a < 1 := by linarith
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq, add_comm]
        exact openSegment_mem_interior_left C.convex hy_int hxC ha ha1
      · by_contra hz_not_int
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
        have hzC : a • x + b • y ∈ C := C.convex hxC hyC ha.le hb.le hab
        have hz0 : a • x + b • y ≠ 0 := by
          intro h0
          have hneg : -(b • y) = a • x := by
            have h := eq_neg_of_add_eq_zero_right h0
            rw [h, neg_neg]
          have hbx : b • y = 0 := hC.isSalient (C.smul_mem hyC hb.le)
            (hneg ▸ C.smul_mem hxC ha.le)
          exact hy0 ((smul_eq_zero.mp hbx).resolve_left hb.ne')
        have hz_fr : a • x + b • y ∈ frontier (C : Set E) := by
          rw [frontier_eq_diff_interior_of_isClosed C.isClosed]; exact ⟨hzC, hz_not_int⟩
        have hnontriv : Nontrivial E := ⟨⟨a • x + b • y, 0, hz0⟩⟩
        have hface_z := hray (a • x + b • y) hz0
          (ray_subset_frontier_of_mem_frontier hC.isSalient hz_fr)
        have hax_mem : a • x ∈ PointedCone.hull ℝ ({a • x + b • y} : Set E) :=
          hface_z.mem_of_add_mem_left (C.smul_mem hxC ha.le) (C.smul_mem hyC hb.le)
            (PointedCone.subset_hull (mem_singleton _))
        have hby_mem : b • y ∈ PointedCone.hull ℝ ({a • x + b • y} : Set E) :=
          hface_z.mem_of_add_mem_right (C.smul_mem hxC ha.le) (C.smul_mem hyC hb.le)
            (PointedCone.subset_hull (mem_singleton _))
        obtain ⟨r₁, hr₁, hr₁_eq⟩ := PointedCone.mem_hull_singleton.mp hax_mem
        obtain ⟨r₂, hr₂, hr₂_eq⟩ := PointedCone.mem_hull_singleton.mp hby_mem
        have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁ fun h0 ↦
          smul_ne_zero ha.ne' hx0 (by rw [← hr₁_eq, ← h0, zero_smul])
        have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂ fun h0 ↦
          smul_ne_zero hb.ne' hy0 (by rw [← hr₂_eq, ← h0, zero_smul])
        have hy_col : y = ((r₂ / r₁) * (a / b)) • x := by
          have h1 : (r₂ * a) • x = (r₁ * b) • y := by
            calc (r₂ * a) • x = r₂ • (a • x) := mul_smul r₂ a x
              _ = r₂ • (r₁ • (a • x + b • y)) := by rw [hr₁_eq]
              _ = r₁ • (r₂ • (a • x + b • y)) := smul_comm r₂ r₁ _
              _ = r₁ • (b • y) := by rw [hr₂_eq]
              _ = (r₁ * b) • y := (mul_smul r₁ b y).symm
          have hr₁b : r₁ * b ≠ 0 := mul_ne_zero hr₁_pos.ne' hb.ne'
          calc y = (r₁ * b)⁻¹ • ((r₁ * b) • y) := (inv_smul_smul₀ hr₁b y).symm
            _ = (r₁ * b)⁻¹ • ((r₂ * a) • x) := by rw [← h1]
            _ = ((r₂ / r₁) * (a / b)) • x := by rw [smul_smul]; congr 1; field_simp
        exact hnot_col ((r₂ / r₁) * (a / b)) (by positivity) hy_col
  · refine PointedCone.IsFaceOf.of_mem_of_add_mem_left
      (fun w hw ↦ frontier_subset_of_isClosed C.isClosed (hray_fr hw)) ?_
    intro u v huC hvC huv_ray
    rcases eq_or_ne u 0 with rfl | hu0
    · exact zero_mem _
    · rcases eq_or_ne v 0 with rfl | hv0
      · simpa using huv_ray
      · by_contra hu_not_ray
        have hnot_col : ∀ r : ℝ, 0 < r → v ≠ r • u := by
          intro r hr hvr
          apply hu_not_ray
          obtain ⟨c, hc, hceq⟩ := PointedCone.mem_hull_singleton.mp huv_ray
          have hceq' : c • z = (1 + r) • u := by
            rw [hceq, hvr, add_smul, one_smul]
          rw [PointedCone.mem_hull_singleton]
          refine ⟨c / (1 + r), div_nonneg hc (by positivity), ?_⟩
          rw [div_eq_inv_mul, mul_smul, hceq', inv_smul_smul₀ (by positivity)]
        have hmid_int : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ∈ interior (C : Set E) :=
          hseg huC hu0 hvC hv0 hnot_col
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
        have hsum_int : u + v ∈ interior (C : Set E) := by
          let e₂ : E ≃ₜ E := Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)
          have hset₂ : e₂ ⁻¹' (C : Set E) = (C : Set E) := by
            ext q
            refine ⟨fun hq ↦ ?_, fun hq ↦ C.smul_mem hq (by norm_num)⟩
            have hq' : (2 : ℝ) • q ∈ C := hq
            simpa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using
              C.smul_mem hq' (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          have hint₂ := e₂.preimage_interior (C : Set E)
          rw [hset₂] at hint₂
          have heq : u + v = e₂ ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := by
            change u + v = (2 : ℝ) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)
            module
          have hmem_pre : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ∈ e₂ ⁻¹' interior (C : Set E) := by
            rw [hint₂]; exact hmid_int
          rw [heq]
          exact hmem_pre
        exact (hray_fr huv_ray).2 hsum_int

/-- If `C` is strictly convex and `L` is a linear subspace meeting `C` nontrivially inside
`frontier (C : Set E)`, then `L ∩ C` is a single ray `PointedCone.hull ℝ {z}`. -/
theorem IsStrictlyConvex.inf_subspace_eq_hull {C : ProperCone ℝ E} (hSC : IsStrictlyConvex C)
    {L : Submodule ℝ E} (hne : (((L : Set E) ∩ (C : Set E)) \ {0}).Nonempty)
    (hfr : (L : Set E) ∩ (C : Set E) ⊆ frontier (C : Set E)) :
    ∃ z : E, z ≠ 0 ∧ (L : Set E) ∩ (C : Set E) = PointedCone.hull ℝ ({z} : Set E) := by
  obtain ⟨z, ⟨hzL, hzC⟩, hz0⟩ := hne
  refine ⟨z, hz0, le_antisymm ?_ ?_⟩
  · rintro y ⟨hyL, hyC⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · exact zero_mem _
    · by_contra hy_not_ray
      have hnot_col : ∀ r : ℝ, 0 < r → y ≠ r • z := fun r hr hrz ↦
        hy_not_ray (PointedCone.mem_hull_singleton.mpr ⟨r, hr.le, hrz.symm⟩)
      have hmid_int : ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • y) ∈ interior (C : Set E) :=
        (isStrictlyConvex_iff_openSegment_subset_interior hSC.isRegular).mp hSC
          hzC hz0 hyC hy0 hnot_col
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hmid_L : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • y ∈ L :=
        L.add_mem (L.smul_mem _ hzL) (L.smul_mem _ hyL)
      exact (hfr ⟨hmid_L, interior_subset hmid_int⟩).2 hmid_int
  · rintro w hw
    obtain ⟨r, hr, hr_eq⟩ := PointedCone.mem_hull_singleton.mp hw
    rw [← hr_eq]
    exact ⟨L.smul_mem r hzL, C.smul_mem hzC hr⟩

/-- If `C` is strictly convex and two nonzero boundary points `x, y ∈ frontier C` have the same
normal cone, then `x` and `y` lie on the same ray. -/
theorem IsStrictlyConvex.eq_ray_of_normalCone_eq {C : ProperCone ℝ E} (hSC : IsStrictlyConvex C)
    {x y : E} (hx_fr : x ∈ frontier (C : Set E)) (hx0 : x ≠ 0)
    (hy_fr : y ∈ frontier (C : Set E)) (hy0 : y ≠ 0)
    (hnorm : Optimization.normalCone (C : Set E) x = Optimization.normalCone (C : Set E) y) :
    ∃ r : ℝ, 0 < r ∧ y = r • x := by
  by_contra hnot_col; push Not at hnot_col
  have hxC : x ∈ C := frontier_subset_of_isClosed C.isClosed hx_fr
  have hyC : y ∈ C := frontier_subset_of_isClosed C.isClosed hy_fr
  have hmid_int : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ interior (C : Set E) :=
    (isStrictlyConvex_iff_openSegment_subset_interior hSC.isRegular).mp hSC
      hxC hx0 hyC hy0 hnot_col
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨z, hzN, hz0⟩ := exists_ne_zero_mem_normalCone hSC.isRegular.isSolid hx_fr
  have hz_x := (mem_normalCone_iff_of_mem_frontier hx_fr hx0).mp hzN
  have hz_y := (mem_normalCone_iff_of_mem_frontier hy_fr hy0).mp (hnorm ▸ hzN)
  have hneg_z : -z ∈ ProperCone.innerDual (C : Set E) :=
    mem_polar_iff_neg_mem_innerDual.mp (frontier_subset_of_isClosed C.polar.isClosed hz_x.1)
  have hpos := inner_pos_of_mem_interior_of_mem_innerDual hmid_int hneg_z (neg_ne_zero.mpr hz0)
  rw [inner_neg_right, inner_add_left, inner_smul_left, inner_smul_left,
    real_inner_comm z x, real_inner_comm z y, hz_x.2, hz_y.2] at hpos
  linarith

/-- If `C` is regular and `C.polar` is strictly convex, then for every nonzero boundary point
`x ∈ frontier (C : Set E)`, `Optimization.normalCone (C : Set E) x` is a single ray. -/
theorem normalCone_eq_hull_of_isStrictlyConvex_polar {C : ProperCone ℝ E} (hC : C.IsRegular)
    (hpol : IsStrictlyConvex C.polar) {x : E} (hx_fr : x ∈ frontier (C : Set E)) (hx0 : x ≠ 0) :
    ∃ y : E, y ≠ 0 ∧
      Optimization.normalCone (C : Set E) x = PointedCone.hull ℝ ({y} : Set E) := by
  obtain ⟨y, hyN, hy0⟩ := exists_ne_zero_mem_normalCone hC.isSolid hx_fr
  refine ⟨y, hy0, le_antisymm (fun z hzN ↦ ?_) (fun w hw ↦ ?_)⟩
  · rcases eq_or_ne z 0 with rfl | hz0
    · exact zero_mem _
    · by_contra hz_not_ray
      have hnot_col : ∀ r : ℝ, 0 < r → z ≠ r • y := fun r hr hry ↦
        hz_not_ray (PointedCone.mem_hull_singleton.mpr ⟨r, hr.le, hry.symm⟩)
      have hy_fr := (mem_normalCone_iff_of_mem_frontier hx_fr hx0).mp hyN
      have hz_fr := (mem_normalCone_iff_of_mem_frontier hx_fr hx0).mp hzN
      have hmid_int : ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) ∈ interior (C.polar : Set E) :=
        (isStrictlyConvex_iff_openSegment_subset_interior hpol.isRegular).mp hpol
          (frontier_subset_of_isClosed C.polar.isClosed hy_fr.1) hy0
          (frontier_subset_of_isClosed C.polar.isClosed hz_fr.1) hz0 hnot_col
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hmid_N : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z ∈ Optimization.normalCone (C : Set E) x := by
        rw [Optimization.mem_normalCone_iff]
        refine ⟨frontier_subset_of_isClosed C.isClosed hx_fr, fun u huC ↦ ?_⟩
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have h1 := (Optimization.mem_normalCone_iff.mp hyN).2 u huC
        have h2 := (Optimization.mem_normalCone_iff.mp hzN).2 u huC
        linarith
      exact ((mem_normalCone_iff_of_mem_frontier hx_fr hx0).mp hmid_N).1.2 hmid_int
  · obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hw
    rw [Optimization.mem_normalCone_iff]
    refine ⟨frontier_subset_of_isClosed C.isClosed hx_fr, fun u huC ↦ ?_⟩
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hr ((Optimization.mem_normalCone_iff.mp hyN).2 u huC)

end StrictlyConvexTheory

/-! ### Characterizations and Polar Duality of Smooth Cones -/

section SmoothConeTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Polar duality of smooth and strictly convex cones**: in a finite-dimensional real inner
product space, a proper cone `C` is smooth if and only if its polar cone `C.polar` is strictly
convex. -/
theorem isSmooth_iff_isStrictlyConvex_polar {C : ProperCone ℝ E} :
    IsSmooth C ↔ IsStrictlyConvex C.polar := by
  refine ⟨fun hSm ↦ ?_, fun hpol ↦ ?_⟩
  · have hpol_reg : C.polar.IsRegular := isRegular_polar_iff.mpr hSm.isRegular
    rw [isStrictlyConvex_iff_forall_ray_frontier_isFaceOf hpol_reg]
    intro y hy0 hray_fr
    let L : Submodule ℝ E := Submodule.span ℝ ({y} : Set E)
    have hL_pol : (L : Set E) ∩ (C.polar : Set E) = PointedCone.hull ℝ ({y} : Set E) := by
      refine le_antisymm ?_ ?_
      · rintro w ⟨hwL, hw_pol⟩
        obtain ⟨c, hc_eq⟩ := Submodule.mem_span_singleton.mp hwL
        rw [← hc_eq, SetLike.mem_coe, PointedCone.mem_hull_singleton]
        rcases le_or_gt 0 c with hc | hc
        · exact ⟨c, hc, rfl⟩
        · exfalso
          have hy_pol : y ∈ C.polar := frontier_subset_of_isClosed C.polar.isClosed
            (hray_fr (PointedCone.subset_hull (mem_singleton y)))
          have hneg : -(c • y) ∈ C.polar := by
            rw [← neg_smul]; exact C.polar.smul_mem hy_pol (by linarith)
          exact smul_ne_zero hc.ne hy0 (hpol_reg.isSalient (hc_eq ▸ hw_pol) hneg)
      · rintro w hw
        have hw_fr : w ∈ frontier (C.polar : Set E) := hray_fr hw
        obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hw
        exact ⟨Submodule.smul_mem _ r (Submodule.subset_span (mem_singleton y)),
          frontier_subset_of_isClosed C.polar.isClosed hw_fr⟩
    have hL_ne : (((L : Set E) ∩ (C.polar : Set E)) \ {0}).Nonempty :=
      ⟨y, ⟨Submodule.subset_span (mem_singleton y),
        frontier_subset_of_isClosed C.polar.isClosed
          (hray_fr (PointedCone.subset_hull (mem_singleton y)))⟩, hy0⟩
    have hL_sub : (L : Set E) ∩ (C.polar : Set E) ⊆ frontier (C.polar : Set E) :=
      hL_pol ▸ hray_fr
    obtain ⟨⟨x, ⟨hxL_orth, hxC⟩, hx0⟩, hfr_orth⟩ :=
      (orthogonal_inf_subset_frontier_iff hSm.isRegular L).mp ⟨hL_ne, hL_sub⟩
    have hx_fr : x ∈ frontier (C : Set E) := hfr_orth ⟨hxL_orth, hxC⟩
    have hy_fr : y ∈ frontier (C.polar : Set E) :=
      hray_fr (PointedCone.subset_hull (mem_singleton y))
    have hyx_inner : ⟪y, x⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_singleton y)) hxL_orth
    have hyN : y ∈ Optimization.normalCone (C : Set E) x :=
      (mem_normalCone_iff_of_mem_frontier hx_fr hx0).mpr ⟨hy_fr, hyx_inner⟩
    have hray_le_N : PointedCone.hull ℝ ({y} : Set E) ≤ Optimization.normalCone (C : Set E) x := by
      intro w hw
      obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hw
      exact Optimization.smul_mem_normalCone hr hyN
    have hspan_L_le : L ≤ Submodule.span ℝ (Optimization.normalCone (C : Set E) x) := by
      dsimp only [L]; rw [← span_hull_singleton_eq]; exact Submodule.span_mono hray_le_N
    have hspan_L_eq : L = Submodule.span ℝ (Optimization.normalCone (C : Set E) x) :=
      Submodule.eq_of_le_of_finrank_eq hspan_L_le
        ((finrank_span_singleton hy0).trans (hSm.2 x hx_fr hx0).symm)
    have hN_eq : Optimization.normalCone (C : Set E) x = PointedCone.hull ℝ ({y} : Set E) := by
      refine le_antisymm (fun w hwN ↦ ?_) hray_le_N
      have hwL : w ∈ L := hspan_L_eq ▸ Submodule.subset_span hwN
      have hw_pol : w ∈ C.polar := frontier_subset_of_isClosed C.polar.isClosed
        ((mem_normalCone_iff_of_mem_frontier hx_fr hx0).mp hwN).1
      have hw_mem : w ∈ (L : Set E) ∩ (C.polar : Set E) := ⟨hwL, hw_pol⟩
      rwa [hL_pol] at hw_mem
    have hmem_N_iff : ∀ w : E, w ∈ C.polar →
        (w ∈ Optimization.normalCone (C : Set E) x ↔ ⟪w, x⟫_ℝ = 0) := by
      intro w hw_pol
      refine ⟨fun hwN ↦ ((mem_normalCone_iff_of_mem_frontier hx_fr hx0).mp hwN).2,
        fun hwx ↦ Optimization.mem_normalCone_iff.mpr ⟨hxC, fun z hzC ↦ ?_⟩⟩
      rw [inner_sub_right, hwx, sub_zero, real_inner_comm]
      exact (mem_polar_iff.mp hw_pol) z hzC
    refine PointedCone.IsFaceOf.of_mem_of_add_mem_left
      (fun w hw ↦ frontier_subset_of_isClosed C.polar.isClosed
        ((mem_normalCone_iff_of_mem_frontier hx_fr hx0).mp (hN_eq.symm ▸ hw)).1) ?_
    intro u v hu hv huv
    have huvN : u + v ∈ Optimization.normalCone (C : Set E) x := hN_eq.symm ▸ huv
    have huN : u ∈ Optimization.normalCone (C : Set E) x := by
      rw [hmem_N_iff u hu]
      have huv0 : ⟪u + v, x⟫_ℝ = 0 := (hmem_N_iff (u + v) (C.polar.add_mem hu hv)).mp huvN
      rw [inner_add_left] at huv0
      have hu_le : ⟪u, x⟫_ℝ ≤ 0 := by rw [real_inner_comm]; exact (mem_polar_iff.mp hu) x hxC
      have hv_le : ⟪v, x⟫_ℝ ≤ 0 := by rw [real_inner_comm]; exact (mem_polar_iff.mp hv) x hxC
      linarith
    change u ∈ (PointedCone.hull ℝ ({y} : Set E) : Set E)
    rwa [← hN_eq]
  · have hC_reg : C.IsRegular := isRegular_polar_iff.mp hpol.isRegular
    refine ⟨hC_reg, fun x hx_fr hx0 ↦ ?_⟩
    obtain ⟨y, hy0, hN_eq⟩ := normalCone_eq_hull_of_isStrictlyConvex_polar hC_reg hpol hx_fr hx0
    rw [hN_eq]
    exact finrank_span_hull_singleton hy0

/-- In a finite-dimensional real inner product space, `C.polar` is smooth if and only if `C` is
strictly convex. -/
theorem isSmooth_polar_iff_isStrictlyConvex {C : ProperCone ℝ E} :
    IsSmooth C.polar ↔ IsStrictlyConvex C := by
  rw [isSmooth_iff_isStrictlyConvex_polar, polar_polar]

/-- If `C` is smooth, then `C.polar` is strictly convex. -/
theorem IsSmooth.isStrictlyConvex_polar {C : ProperCone ℝ E} (hC : IsSmooth C) :
    IsStrictlyConvex C.polar :=
  isSmooth_iff_isStrictlyConvex_polar.mp hC

/-- If `C` is strictly convex, then `C.polar` is smooth. -/
theorem IsStrictlyConvex.isSmooth_polar {C : ProperCone ℝ E} (hC : IsStrictlyConvex C) :
    IsSmooth C.polar :=
  isSmooth_polar_iff_isStrictlyConvex.mpr hC

/-- A regular cone `C` in a finite-dimensional real inner product space is smooth if and only if
at every nonzero boundary point `x ∈ frontier (C : Set E)`, `Optimization.normalCone (C : Set E) x`
is a single ray `PointedCone.hull ℝ {y}` with `y ≠ 0`. -/
theorem isSmooth_iff_forall_normalCone_eq_hull {C : ProperCone ℝ E} (hC : C.IsRegular) :
    IsSmooth C ↔
      ∀ x ∈ frontier (C : Set E), x ≠ 0 →
        ∃ y : E, y ≠ 0 ∧
          Optimization.normalCone (C : Set E) x = PointedCone.hull ℝ ({y} : Set E) := by
  refine ⟨fun hSm x hx_fr hx0 ↦ normalCone_eq_hull_of_isStrictlyConvex_polar hC
      (isSmooth_iff_isStrictlyConvex_polar.mp hSm) hx_fr hx0, fun h ↦ ⟨hC, fun x hx_fr hx0 ↦ ?_⟩⟩
  obtain ⟨y, hy0, hN⟩ := h x hx_fr hx0
  rw [hN]
  exact finrank_span_hull_singleton hy0

/-- A proper cone `C` in a finite-dimensional real inner product space is strictly convex and smooth
if and only if both `C` and `C.polar` are strictly convex. -/
theorem isStrictlyConvexAndSmooth_iff_isStrictlyConvex_and_polar {C : ProperCone ℝ E} :
    IsStrictlyConvexAndSmooth C ↔ IsStrictlyConvex C ∧ IsStrictlyConvex C.polar := by
  rw [isStrictlyConvexAndSmooth_iff, isSmooth_iff_isStrictlyConvex_polar]

/-- In a finite-dimensional real inner product space, `C.polar` is strictly convex and smooth if
and only if `C` is strictly convex and smooth. -/
theorem isStrictlyConvexAndSmooth_polar_iff {C : ProperCone ℝ E} :
    IsStrictlyConvexAndSmooth C.polar ↔ IsStrictlyConvexAndSmooth C := by
  rw [isStrictlyConvexAndSmooth_iff_isStrictlyConvex_and_polar,
    isStrictlyConvexAndSmooth_iff_isStrictlyConvex_and_polar, polar_polar, and_comm]

/-- If `C` is strictly convex and smooth, then so is `C.polar`. -/
theorem IsStrictlyConvexAndSmooth.polar {C : ProperCone ℝ E}
    (hC : IsStrictlyConvexAndSmooth C) : IsStrictlyConvexAndSmooth C.polar :=
  isStrictlyConvexAndSmooth_polar_iff.mpr hC

/-- If a self-dual cone `C` is strictly convex, then `C.polar` is also strictly convex. -/
theorem IsStrictlyConvex.polar_of_isSelfDual {C : ProperCone ℝ E} (hSC : IsStrictlyConvex C)
    (hSD : C.IsSelfDual) : IsStrictlyConvex C.polar := by
  have hpol_reg : C.polar.IsRegular := isRegular_polar_iff.mpr hSC.isRegular
  rw [isStrictlyConvex_iff_openSegment_subset_interior hpol_reg]
  intro x y hx_pol hx0 hy_pol hy0 hnot_col z hz_seg
  have hxC : -x ∈ C := by
    rw [← hSD]; exact mem_polar_iff_neg_mem_innerDual.mp hx_pol
  have hyC : -y ∈ C := by
    rw [← hSD]; exact mem_polar_iff_neg_mem_innerDual.mp hy_pol
  have hnot_col_neg : ∀ r : ℝ, 0 < r → -y ≠ r • (-x) := fun r hr hcol ↦
    hnot_col r hr (neg_injective (by simpa [smul_neg] using hcol))
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
  have hmid_int : a • (-x) + b • (-y) ∈ interior (C : Set E) :=
    (isStrictlyConvex_iff_openSegment_subset_interior hSC.isRegular).mp hSC
      hxC (neg_ne_zero.mpr hx0) hyC (neg_ne_zero.mpr hy0) hnot_col_neg
      ⟨a, b, ha, hb, hab, rfl⟩
  let e : E ≃ₜ E := Homeomorph.neg E
  have hset : (C.polar : Set E) = e ⁻¹' (C : Set E) := by
    ext w
    change w ∈ C.polar ↔ -w ∈ C
    rw [mem_polar_iff_neg_mem_innerDual, hSD]
  have hint := e.preimage_interior (C : Set E)
  rw [← hset] at hint
  rw [← hint]
  change -(a • x + b • y) ∈ interior (C : Set E)
  have hneg_eq : -(a • x + b • y) = a • (-x) + b • (-y) := by module
  rwa [hneg_eq]

/-- For a self-dual cone `C` in a finite-dimensional real inner product space, smoothness is
equivalent to strict convexity. -/
theorem isSmooth_iff_isStrictlyConvex_of_isSelfDual {C : ProperCone ℝ E} (hSD : C.IsSelfDual) :
    IsSmooth C ↔ IsStrictlyConvex C := by
  have hpol_SD : C.polar.IsSelfDual := by
    ext y
    rw [ProperCone.mem_innerDual]
    constructor
    · intro hy
      rw [mem_polar_iff_neg_mem_innerDual, ProperCone.mem_innerDual]
      intro w hw
      have hnw : -w ∈ C.polar := by
        rw [mem_polar_iff_neg_mem_innerDual, hSD.innerDual_eq]; simpa using hw
      simpa [inner_neg_left, inner_neg_right, real_inner_comm] using hy hnw
    · intro hy w hw
      have hnw : -w ∈ C := by
        rw [← hSD.innerDual_eq]; exact mem_polar_iff_neg_mem_innerDual.mp hw
      have hny : -y ∈ C := by
        rw [← hSD.innerDual_eq]; exact mem_polar_iff_neg_mem_innerDual.mp hy
      have hpos := hSD.mem_iff_forall_inner_nonneg.mp hny (-w) hnw
      simpa [inner_neg_left, inner_neg_right, real_inner_comm] using hpos
  rw [isSmooth_iff_isStrictlyConvex_polar]
  exact ⟨fun hpol ↦ by simpa [polar_polar] using hpol.polar_of_isSelfDual hpol_SD,
    fun hSC ↦ hSC.polar_of_isSelfDual hSD⟩

/-- Every strictly convex self-dual cone in a finite-dimensional real inner product space is
smooth. -/
theorem IsStrictlyConvex.isSmooth_of_isSelfDual {C : ProperCone ℝ E} (hSC : IsStrictlyConvex C)
    (hSD : C.IsSelfDual) : IsSmooth C :=
  (isSmooth_iff_isStrictlyConvex_of_isSelfDual hSD).mpr hSC

/-- Every strictly convex self-dual cone in a finite-dimensional real inner product space is
strictly convex and smooth. -/
theorem IsStrictlyConvex.isStrictlyConvexAndSmooth_of_isSelfDual {C : ProperCone ℝ E}
    (hSC : IsStrictlyConvex C) (hSD : C.IsSelfDual) : IsStrictlyConvexAndSmooth C :=
  ⟨hSC, hSC.isSmooth_of_isSelfDual hSD⟩

/-! ### Concrete Examples and Separation Witnesses -/

/-- Over any finite-dimensional real inner product space `E` (including `E = {0}`), the Lorentz
second-order cone `ProperCone.secondOrderCone E` is strictly convex. -/
theorem isStrictlyConvex_secondOrderCone :
    IsStrictlyConvex (ProperCone.secondOrderCone E) := by
  rw [isStrictlyConvex_iff_forall_ray_frontier_isFaceOf isRegular_secondOrderCone]
  intro z hz0 hray_fr
  have hz_fr : z ∈ frontier (secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
    hray_fr (PointedCone.subset_hull (mem_singleton z))
  have hzC : z ∈ secondOrderCone E := frontier_subset_of_isClosed
    (secondOrderCone E).isClosed hz_fr
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · exact isFaceOf_secondOrderCone_of_subsingleton hzC hz0
  · have hz_not_int : z ∉ interior (secondOrderCone E : Set (WithLp 2 (ℝ × E))) := hz_fr.2
    rw [mem_secondOrderCone_iff] at hzC
    rw [mem_interior_secondOrderCone_iff] at hz_not_int
    have hnorm : ‖z.snd‖ = z.fst := le_antisymm hzC (not_lt.mp hz_not_int)
    exact (isFaceOf_secondOrderCone_iff hzC hz0).mpr hnorm

/-- Over any finite-dimensional real inner product space `E` (including `E = {0}`), the Lorentz
second-order cone `ProperCone.secondOrderCone E` is smooth. -/
theorem isSmooth_secondOrderCone :
    IsSmooth (ProperCone.secondOrderCone E) :=
  isStrictlyConvex_secondOrderCone.isSmooth_of_isSelfDual isSelfDual_secondOrderCone

/-- Over any finite-dimensional real inner product space `E` (including `E = {0}`), the Lorentz
second-order cone `ProperCone.secondOrderCone E` is strictly convex and smooth. -/
theorem isStrictlyConvexAndSmooth_secondOrderCone :
    IsStrictlyConvexAndSmooth (ProperCone.secondOrderCone E) :=
  isStrictlyConvex_secondOrderCone.isStrictlyConvexAndSmooth_of_isSelfDual
    isSelfDual_secondOrderCone

/-- The `1`-dimensional nonnegative orthant `ProperCone.nonnegOrthant (Fin 1)` in
`EuclideanSpace ℝ (Fin 1)` is strictly convex. -/
theorem isStrictlyConvex_nonnegOrthant_fin_one :
    IsStrictlyConvex (ProperCone.nonnegOrthant (Fin 1)) := by
  rw [isStrictlyConvex_iff_openSegment_subset_interior (isRegular_nonnegOrthant (Fin 1))]
  intro x y hxC hx0 hyC hy0 hnot_col
  have hx0_pos : 0 < x.ofLp 0 := by
    refine lt_of_le_of_ne (hxC 0) fun h0 ↦ hx0 ?_
    ext i; fin_cases i; exact h0.symm
  have hy0_pos : 0 < y.ofLp 0 := by
    refine lt_of_le_of_ne (hyC 0) fun h0 ↦ hy0 ?_
    ext i; fin_cases i; exact h0.symm
  exfalso
  refine hnot_col (y.ofLp 0 / x.ofLp 0) (div_pos hy0_pos hx0_pos) ?_
  ext i; fin_cases i
  simp [div_mul_cancel₀ _ hx0_pos.ne']

/-- The `1`-dimensional nonnegative orthant `ProperCone.nonnegOrthant (Fin 1)` in
`EuclideanSpace ℝ (Fin 1)` is smooth. -/
theorem isSmooth_nonnegOrthant_fin_one :
    IsSmooth (ProperCone.nonnegOrthant (Fin 1)) :=
  isStrictlyConvex_nonnegOrthant_fin_one.isSmooth_of_isSelfDual (isSelfDual_nonnegOrthant (Fin 1))

/-- The nonnegative orthant `ProperCone.nonnegOrthant (Fin 3)` in `EuclideanSpace ℝ (Fin 3)` is
not strictly convex (since the open segment between `(1, 0, 0)` and `(0, 1, 0)` lies on the
boundary). -/
theorem not_isStrictlyConvex_nonnegOrthant_fin_three :
    ¬ IsStrictlyConvex (ProperCone.nonnegOrthant (Fin 3)) := by
  intro hSC
  let x : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let y : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  have hxC : x ∈ ProperCone.nonnegOrthant (Fin 3) := by
    intro i; fin_cases i <;> simp [x]
  have hyC : y ∈ ProperCone.nonnegOrthant (Fin 3) := by
    intro i; fin_cases i <;> simp [y]
  have hx0 : x ≠ 0 := by
    intro h0; have := congrFun (congrArg WithLp.ofLp h0) 0; simp [x] at this
  have hy0 : y ≠ 0 := by
    intro h0; have := congrFun (congrArg WithLp.ofLp h0) 1; simp [y] at this
  have hnot_col : ∀ r : ℝ, 0 < r → y ≠ r • x := by
    intro r _ hcol
    have := congrFun (congrArg WithLp.ofLp hcol) 1
    simp [x, y] at this
  have hmid_int :=
    (isStrictlyConvex_iff_openSegment_subset_interior (isRegular_nonnegOrthant (Fin 3))).mp hSC
      hxC hx0 hyC hy0 hnot_col
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  rw [mem_interior_nonnegOrthant_iff] at hmid_int
  have h2 := hmid_int 2
  simp [x, y] at h2

/-- The nonnegative orthant `ProperCone.nonnegOrthant (Fin 3)` in `EuclideanSpace ℝ (Fin 3)` is
not smooth. -/
theorem not_isSmooth_nonnegOrthant_fin_three :
    ¬ IsSmooth (ProperCone.nonnegOrthant (Fin 3)) :=
  fun hSm ↦ not_isStrictlyConvex_nonnegOrthant_fin_three
    ((isSmooth_iff_isStrictlyConvex_of_isSelfDual (isSelfDual_nonnegOrthant (Fin 3))).mp hSm)

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

private noncomputable def shearConeEquiv (s : ℝ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  { toFun := fun z ↦ WithLp.toLp 2 (2 * z.fst, z.snd + (s * z.fst) • e₀)
    invFun := fun w ↦ WithLp.toLp 2 (2⁻¹ * w.fst, w.snd - (s * (2⁻¹ * w.fst)) • e₀)
    map_add' := fun a b ↦ prodLp_ext (by simp; ring) (by
      simp only [WithLp.toLp_snd, WithLp.add_fst, WithLp.add_snd, mul_add, add_smul]
      module)
    map_smul' := fun c a ↦ prodLp_ext (by simp; ring) (by
      simp only [RingHom.id_apply, WithLp.toLp_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul,
        smul_add, smul_smul]
      rw [show c * (s * a.fst) = s * (c * a.fst) by ring])
    left_inv := fun z ↦ prodLp_ext (by simp) (by
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [show (2⁻¹ : ℝ) * (2 * z.fst) = z.fst by ring, add_sub_cancel_right])
    right_inv := fun w ↦ prodLp_ext (by simp) (by
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, sub_add_cancel])
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma shearConeEquiv_fst (s : ℝ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (shearConeEquiv s z).fst = 2 * z.fst := rfl

private lemma shearConeEquiv_snd (s : ℝ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (shearConeEquiv s z).snd = z.snd + (s * z.fst) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := rfl

private lemma shearConeEquiv_ofLp_fst (s : ℝ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (shearConeEquiv s z).ofLp.1 = 2 * z.ofLp.1 := rfl

private lemma shearConeEquiv_ofLp_snd (s : ℝ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (shearConeEquiv s z).ofLp.2 =
      z.ofLp.2 + (s * z.ofLp.1) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := rfl

private noncomputable def lensCone : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :=
  ((ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).comap
      (shearConeEquiv (-1)).toContinuousLinearMap) ⊓
    ((ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).comap
      (shearConeEquiv 1).toContinuousLinearMap)

private lemma mem_interior_lensCone_iff (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    z ∈ interior (lensCone : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ↔
      shearConeEquiv (-1) z ∈
          interior (secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) ∧
        shearConeEquiv 1 z ∈
          interior (secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
  have hcarrier : (lensCone : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) =
      ((shearConeEquiv (-1)).toHomeomorph ⁻¹'
          (secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _)) ∩
        ((shearConeEquiv 1).toHomeomorph ⁻¹'
          (secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _)) := rfl
  rw [hcarrier, interior_inter, ← (shearConeEquiv (-1)).toHomeomorph.preimage_interior,
    ← (shearConeEquiv 1).toHomeomorph.preimage_interior]
  rfl

private lemma isSolid_lensCone : lensCone.IsSolid := by
  refine ⟨WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))), ?_⟩
  rw [mem_interior_lensCone_iff]
  have hnorm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  constructor
  · rw [mem_interior_secondOrderCone_iff, shearConeEquiv_fst, shearConeEquiv_snd]
    simp [hnorm]
  · rw [mem_interior_secondOrderCone_iff, shearConeEquiv_fst, shearConeEquiv_snd]
    simp [hnorm]

private lemma isRegular_lensCone : lensCone.IsRegular :=
  ⟨(isRegular_secondOrderCone.isSalient.comap_of_injective
      (shearConeEquiv (-1)).injective).anti inf_le_left,
    isSolid_lensCone⟩

private lemma secondOrderCone_openSegment_mem_interior
    (T : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
    {u v z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hu : T u ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2))) (hu0 : u ≠ 0)
    (hv : T v ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2))) (hv0 : v ≠ 0)
    (hnot_col : ∀ r : ℝ, 0 < r → v ≠ r • u) (hz : z ∈ openSegment ℝ u v) :
    T z ∈ interior (secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
  refine (isStrictlyConvex_iff_openSegment_subset_interior isRegular_secondOrderCone).mp
    isStrictlyConvex_secondOrderCone hu (fun h0 ↦ hu0 (T.injective (h0.trans (map_zero T).symm)))
    hv (fun h0 ↦ hv0 (T.injective (h0.trans (map_zero T).symm)))
    (fun r hr hcol ↦ hnot_col r hr (T.injective (by simpa [map_smul] using hcol))) ?_
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  exact ⟨a, b, ha, hb, hab, by simp [map_add, map_smul]⟩

private lemma isStrictlyConvex_lensCone : IsStrictlyConvex lensCone := by
  rw [isStrictlyConvex_iff_openSegment_subset_interior isRegular_lensCone]
  intro u v huC hu0 hvC hv0 hnot_col z hz_seg
  rw [mem_interior_lensCone_iff]
  exact ⟨secondOrderCone_openSegment_mem_interior (shearConeEquiv (-1))
      huC.1 hu0 hvC.1 hv0 hnot_col hz_seg,
    secondOrderCone_openSegment_mem_interior (shearConeEquiv 1)
      huC.2 hu0 hvC.2 hv0 hnot_col hz_seg⟩

private lemma not_isSmooth_lensCone : ¬ IsSmooth lensCone := by
  intro hSm
  let x₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ((1 : ℝ), !₂[0, Real.sqrt 3])
  have hx₀0 : x₀ ≠ 0 := by
    intro h0; have := congrArg WithLp.fst h0; simp [x₀] at this
  have hnorm₁ : ‖(shearConeEquiv (-1) x₀).snd‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖(shearConeEquiv (-1) x₀).snd.ofLp i‖ ^ 2 = 4 := by
      rw [Fin.sum_univ_two, shearConeEquiv_snd]
      simp [x₀, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
      norm_num
    rw [hsq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm₂ : ‖(shearConeEquiv 1 x₀).snd‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖(shearConeEquiv 1 x₀).snd.ofLp i‖ ^ 2 = 4 := by
      rw [Fin.sum_univ_two, shearConeEquiv_snd]
      simp [x₀, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
      norm_num
    rw [hsq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx₀C : x₀ ∈ lensCone := by
    refine ⟨?_, ?_⟩
    · change shearConeEquiv (-1) x₀ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2))
      rw [mem_secondOrderCone_iff, hnorm₁, shearConeEquiv_fst]
      simp [x₀]
    · change shearConeEquiv 1 x₀ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2))
      rw [mem_secondOrderCone_iff, hnorm₂, shearConeEquiv_fst]
      simp [x₀]
  have hx₀_fr : x₀ ∈ frontier (lensCone : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
    rw [frontier_eq_diff_interior_of_isClosed lensCone.isClosed]
    refine ⟨hx₀C, fun hx₀_int ↦ ?_⟩
    have h1 := ((mem_interior_lensCone_iff x₀).mp hx₀_int).1
    rw [mem_interior_secondOrderCone_iff, hnorm₁, shearConeEquiv_fst] at h1
    simp [x₀] at h1
  let n₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ((-3 : ℝ), !₂[-1, Real.sqrt 3])
  let n₂ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ((-3 : ℝ), !₂[1, Real.sqrt 3])
  have hn₁_x₀ : ⟪n₁, x₀⟫_ℝ = 0 := by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [n₁, x₀]
  have hn₂_x₀ : ⟪n₂, x₀⟫_ℝ = 0 := by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [n₂, x₀]
  have hn₁_N : n₁ ∈ Optimization.normalCone (lensCone : Set _) x₀ := by
    refine ⟨hx₀C, fun u huC ↦ ?_⟩
    rw [inner_sub_right, hn₁_x₀, sub_zero]
    let w₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 ((-2 : ℝ), !₂[-1, Real.sqrt 3])
    have hw₁_pol : w₁ ∈ (secondOrderCone (EuclideanSpace ℝ (Fin 2))).polar := by
      rw [mem_polar_secondOrderCone_iff, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin 2, ‖w₁.snd.ofLp i‖ ^ 2 = 4 := by
        rw [Fin.sum_univ_two]
        simp [w₁, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
        norm_num
      rw [hsq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp [w₁]
    have hle := mem_polar_iff.mp hw₁_pol (shearConeEquiv (-1) u) huC.1
    have heq : ⟪shearConeEquiv (-1) u, w₁⟫_ℝ = ⟪n₁, u⟫_ℝ := by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, shearConeEquiv_ofLp_fst, shearConeEquiv_ofLp_snd]
      simp [w₁, n₁]
      ring
    linarith
  have hn₂_N : n₂ ∈ Optimization.normalCone (lensCone : Set _) x₀ := by
    refine ⟨hx₀C, fun u huC ↦ ?_⟩
    rw [inner_sub_right, hn₂_x₀, sub_zero]
    let w₂ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 ((-2 : ℝ), !₂[1, Real.sqrt 3])
    have hw₂_pol : w₂ ∈ (secondOrderCone (EuclideanSpace ℝ (Fin 2))).polar := by
      rw [mem_polar_secondOrderCone_iff, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin 2, ‖w₂.snd.ofLp i‖ ^ 2 = 4 := by
        rw [Fin.sum_univ_two]
        simp [w₂, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
        norm_num
      rw [hsq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp [w₂]
    have hle := mem_polar_iff.mp hw₂_pol (shearConeEquiv 1 u) huC.2
    have heq : ⟪shearConeEquiv 1 u, w₂⟫_ℝ = ⟪n₂, u⟫_ℝ := by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, shearConeEquiv_ofLp_fst, shearConeEquiv_ofLp_snd]
      simp [w₂, n₂]
      ring
    linarith
  have hn₁0 : n₁ ≠ 0 := by
    intro h0; have := congrArg WithLp.fst h0; simp [n₁] at this
  have hspan_eq : Submodule.span ℝ ({n₁} : Set _) =
      Submodule.span ℝ (Optimization.normalCone (lensCone : Set _) x₀) :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (singleton_subset_iff.mpr (Submodule.subset_span hn₁_N)))
      ((finrank_span_singleton hn₁0).trans (hSm.2 x₀ hx₀_fr hx₀0).symm)
  have hn₂_span : n₂ ∈ Submodule.span ℝ ({n₁} : Set _) :=
    hspan_eq ▸ Submodule.subset_span hn₂_N
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hn₂_span
  have hfst := congrArg WithLp.fst hc
  simp [n₁, n₂] at hfst
  have hc1 : c = 1 := by linarith
  have hsnd := congrFun (congrArg WithLp.ofLp (congrArg WithLp.snd hc)) 0
  simp [n₁, n₂, hc1] at hsnd
  linarith

/-- There exists a strictly convex proper cone in `ℝ × ℝ²` that is not smooth. -/
example : ∃ C : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))),
    IsStrictlyConvex C ∧ ¬ IsSmooth C :=
  ⟨lensCone, isStrictlyConvex_lensCone, not_isSmooth_lensCone⟩

/-- There exists a smooth proper cone in `ℝ × ℝ²` that is not strictly convex. -/
example : ∃ C : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))),
    IsSmooth C ∧ ¬ IsStrictlyConvex C :=
  ⟨lensCone.polar, isStrictlyConvex_lensCone.isSmooth_polar,
    fun hSC_pol ↦ not_isSmooth_lensCone (isSmooth_iff_isStrictlyConvex_polar.mpr hSC_pol)⟩

end SmoothConeTheory

end PaperLib.Optimization.Conic
