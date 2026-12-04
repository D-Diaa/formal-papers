/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Compact Convex Hulls and Boundary Localization of Images

In a nontrivial finite-dimensional real normed space, extreme points cannot lie in the interior of
a set, so every extreme point of a compact set `S` (and of its convex hull) belongs to `frontier S`.
Combining Carathéodory compactness of convex hulls (`IsCompact.convexHull`) with the Krein–Milman
theorem (`closure_convexHull_extremePoints`) yields `S ⊆ convexHull ℝ (frontier S)` and
`convexHull ℝ (frontier S) = convexHull ℝ S`. In particular, a convex set containing the
frontier of a compact set `S` (or of a continuous image `f '' K` of a compact set) automatically
contains the whole set.

Complementarily, for maps into a topological space, points sent to the interior of a closed image
cannot generate boundary points of that image. Combining this purely topological localization with
the inverse function theorem (`HasStrictFDerivAt.map_nhds_eq_of_equiv`) forces the frontier of the
image of a compact set `S` under a continuous map to lie inside the image of the complement of any
subset of `interior S` on which the map admits an invertible strict or `C¹` Fréchet derivative.

## Main declarations

* `Set.extremePoints_subset_frontier`: in a nontrivial real normed space, the extreme points of any
  set lie in its frontier.
* `IsCompact.subset_convexHull_frontier`: in a nontrivial finite-dimensional real normed space,
  every compact set is contained in the convex hull of its frontier.
* `IsCompact.convexHull_frontier_eq_convexHull`: in a nontrivial finite-dimensional real normed
  space, the convex hull of the frontier of a compact set equals its convex hull.
* `IsCompact.subset_of_frontier_subset_of_convex`: a convex set containing the frontier of a
  compact set in a nontrivial finite-dimensional real normed space contains the entire compact set.
* `IsCompact.image_subset_of_frontier_image_subset_of_convex`: a convex set containing the frontier
  of the continuous image of a compact set in a nontrivial finite-dimensional real normed space
  contains the entire image.
* `Set.frontier_image_subset_of_image_subset_interior`: topological boundary localization for a
  closed image `f '' S` when `S ⊆ U ∪ B` and `f '' U ⊆ interior (f '' S)`.
* `IsCompact.frontier_image_subset_of_image_subset_interior`: compact specialization of boundary
  localization into a Hausdorff space.
* `HasStrictFDerivAt.mem_interior_image_of_equiv`: a map on a Banach space with an invertible
  strict Fréchet derivative at an interior point of `S` maps that point into `interior (f '' S)`.
* `IsCompact.frontier_image_subset_of_hasStrictFDerivAt_equiv`: boundary localization of `f '' S`
  away from interior points with invertible strict Fréchet derivative.
* `IsCompact.frontier_image_subset_of_contDiffAt_equiv`: `C¹` corollary of boundary localization
  away from interior points with invertible Fréchet derivative.
* `convexHull_frontier_Icc_zero_one`, `not_Ici_subset_convexHull_frontier`,
  `not_univ_subset_convexHull_frontier_fin_zero`: non-vacuity and sharpness witnesses showing that
  compactness and nontriviality cannot be dropped.
-/

public section

open Set
open scoped Topology

section ConvexFrontier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a nontrivial real normed space, every extreme point of a set lies in its frontier. -/
theorem Set.extremePoints_subset_frontier [Nontrivial E] (s : Set E) :
    s.extremePoints ℝ ⊆ frontier s := by
  intro x hx
  refine ⟨subset_closure hx.1, fun hxint ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set w : E := (r / (2 * ‖v‖)) • v
  have hw_pos : 0 < r / (2 * ‖v‖) := div_pos hr (mul_pos two_pos hvnorm)
  have hw_norm : ‖w‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hw_pos.le]
    field_simp
  have hw_lt : ‖w‖ < r := by linarith
  have hxm : x - w ∈ s := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hw_lt
  have hxp : x + w ∈ s := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw_lt
  have hxseg : x ∈ openSegment ℝ (x - w) (x + w) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_sub, smul_add, sub_add_add_cancel, ← add_smul]
    norm_num
  have hxm_eq : x - w = x := (mem_extremePoints.mp hx).2 (x - w) hxm (x + w) hxp hxseg |>.1
  have hw_zero : w = 0 := by
    have : -w = 0 := by simpa using congrArg (fun z ↦ z - x) hxm_eq
    exact neg_eq_zero.mp this
  rw [hw_zero, norm_zero] at hw_norm
  linarith

/-- In a nontrivial finite-dimensional real normed space, every compact set is contained in the
convex hull of its frontier. -/
theorem IsCompact.subset_convexHull_frontier [FiniteDimensional ℝ E] [Nontrivial E]
    {S : Set E} (hS : IsCompact S) : S ⊆ _root_.convexHull ℝ (frontier S) := by
  have hK : IsCompact (_root_.convexHull ℝ S) := hS.convexHull
  have hextr : (_root_.convexHull ℝ S).extremePoints ℝ ⊆ frontier S := by
    intro x hx
    have hxS : x ∈ S := extremePoints_convexHull_subset hx
    have hxfrK : x ∈ frontier (_root_.convexHull ℝ S) := Set.extremePoints_subset_frontier _ hx
    refine ⟨subset_closure hxS, fun hxintS ↦ hxfrK.2 ?_⟩
    exact interior_mono (subset_convexHull ℝ S) hxintS
  have hfrS_compact : IsCompact (frontier S) :=
    hS.of_isClosed_subset isClosed_frontier (hS.isClosed.frontier_subset)
  have hconv_closed : IsClosed (_root_.convexHull ℝ (frontier S)) :=
    hfrS_compact.convexHull.isClosed
  have hkm : closure (_root_.convexHull ℝ ((_root_.convexHull ℝ S).extremePoints ℝ)) =
      _root_.convexHull ℝ S :=
    closure_convexHull_extremePoints hK (convex_convexHull ℝ S)
  intro x hx
  have hxcl :
      x ∈ closure (_root_.convexHull ℝ ((_root_.convexHull ℝ S).extremePoints ℝ)) := by
    rw [hkm]
    exact subset_convexHull ℝ S hx
  have hsub : closure (_root_.convexHull ℝ ((_root_.convexHull ℝ S).extremePoints ℝ)) ⊆
      _root_.convexHull ℝ (frontier S) :=
    closure_minimal (convexHull_mono hextr) hconv_closed
  exact hsub hxcl

/-- In a nontrivial finite-dimensional real normed space, the convex hull of the frontier of a
compact set equals the convex hull of the set itself. -/
theorem IsCompact.convexHull_frontier_eq_convexHull [FiniteDimensional ℝ E] [Nontrivial E]
    {S : Set E} (hS : IsCompact S) :
    _root_.convexHull ℝ (frontier S) = _root_.convexHull ℝ S := by
  refine Subset.antisymm (convexHull_mono hS.isClosed.frontier_subset) ?_
  exact convexHull_min hS.subset_convexHull_frontier (convex_convexHull ℝ (frontier S))

/-- In a nontrivial finite-dimensional real normed space, a convex set containing the frontier of a
compact set contains the entire compact set. -/
theorem IsCompact.subset_of_frontier_subset_of_convex [FiniteDimensional ℝ E] [Nontrivial E]
    {S C : Set E} (hS : IsCompact S) (hC : Convex ℝ C) (hfr : frontier S ⊆ C) : S ⊆ C :=
  hS.subset_convexHull_frontier.trans (convexHull_min hfr hC)

/-- In a nontrivial finite-dimensional real normed space, a convex set containing the frontier of
the continuous image of a compact set contains the entire image. -/
theorem IsCompact.image_subset_of_frontier_image_subset_of_convex [FiniteDimensional ℝ E]
    [Nontrivial E] {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → E} {C : Set E}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hC : Convex ℝ C) (hfr : frontier (f '' K) ⊆ C) :
    f '' K ⊆ C :=
  (hK.image_of_continuousOn hf).subset_of_frontier_subset_of_convex hC hfr

end ConvexFrontier

section BoundaryLocalization

/-- If `f '' S` is closed, `S ⊆ U ∪ B`, and `f` maps `U` into `interior (f '' S)`, then the
frontier of `f '' S` is contained in `f '' B`. -/
theorem Set.frontier_image_subset_of_image_subset_interior {X Y : Type*}
    [TopologicalSpace Y] {f : X → Y} {S U B : Set X} (hSUB : S ⊆ U ∪ B)
    (hclosed : IsClosed (f '' S)) (hU : f '' U ⊆ interior (f '' S)) :
    frontier (f '' S) ⊆ f '' B := by
  intro y hy
  have hyS : y ∈ f '' S := hclosed.frontier_subset hy
  obtain ⟨x, hxS, rfl⟩ := hyS
  rcases hSUB hxS with hxU | hxB
  · exact (hy.2 (hU (mem_image_of_mem f hxU))).elim
  · exact mem_image_of_mem f hxB

/-- Compact specialization of `Set.frontier_image_subset_of_image_subset_interior` for a continuous
map into a Hausdorff space. -/
theorem IsCompact.frontier_image_subset_of_image_subset_interior {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} {S U B : Set X}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hSUB : S ⊆ U ∪ B)
    (hU : f '' U ⊆ interior (f '' S)) : frontier (f '' S) ⊆ f '' B :=
  Set.frontier_image_subset_of_image_subset_interior hSUB (hS.image_of_continuousOn hf).isClosed hU

/-- If a map between real Banach/normed spaces has an invertible strict Fréchet derivative at an
interior point `x` of `S`, then `f x` lies in the interior of `f '' S`. -/
theorem HasStrictFDerivAt.mem_interior_image_of_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E ≃L[ℝ] F}
    {S : Set E} {x : E} (hf : HasStrictFDerivAt f (f' : E →L[ℝ] F) x) (hx : x ∈ interior S) :
    f x ∈ interior (f '' S) := by
  rw [mem_interior_iff_mem_nhds] at hx ⊢
  rw [← hf.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map hx

/-- If `f` is continuous on a compact set `S` in a real Banach space and has an invertible strict
Fréchet derivative at every point of `U ⊆ interior S`, then
`frontier (f '' S) ⊆ f '' (S \ U)`. -/
theorem IsCompact.frontier_image_subset_of_hasStrictFDerivAt_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {S U : Set E}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hU : U ⊆ interior S)
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasStrictFDerivAt f (f' : E →L[ℝ] F) x) :
    frontier (f '' S) ⊆ f '' (S \ U) := by
  refine hS.frontier_image_subset_of_image_subset_interior (U := U) hf (fun x hx ↦ ?_) ?_
  · by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr ⟨hx, hxU⟩
  · rintro _ ⟨x, hxU, rfl⟩
    obtain ⟨f', hf'⟩ := hderiv x hxU
    exact hf'.mem_interior_image_of_equiv (hU hxU)

/-- `C¹` specialization of `IsCompact.frontier_image_subset_of_hasStrictFDerivAt_equiv`: if `f` is
continuous on a compact set `S` in a real Banach space and is `C¹` with invertible Fréchet
derivative at every point of `U ⊆ interior S`, then `frontier (f '' S) ⊆ f '' (S \ U)`. -/
theorem IsCompact.frontier_image_subset_of_contDiffAt_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {S U : Set E}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hU : U ⊆ interior S)
    (hdiff : ∀ x ∈ U, ContDiffAt ℝ 1 f x ∧
      ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x) :
    frontier (f '' S) ⊆ f '' (S \ U) := by
  refine hS.frontier_image_subset_of_hasStrictFDerivAt_equiv hf hU fun x hxU ↦ ?_
  obtain ⟨hcd, f', hf'⟩ := hdiff x hxU
  exact ⟨f', hcd.hasStrictFDerivAt hf' one_ne_zero⟩

end BoundaryLocalization

section Witnesses

/-- Non-vacuity witness: the convex hull of the frontier of `[0, 1] ⊆ ℝ` equals `[0, 1]`. -/
theorem convexHull_frontier_Icc_zero_one :
    convexHull ℝ (frontier (Icc (0 : ℝ) 1)) = Icc (0 : ℝ) 1 := by
  rw [isCompact_Icc.convexHull_frontier_eq_convexHull, (convex_Icc (0 : ℝ) 1).convexHull_eq]

/-- Sharpness witness for compactness: the closed ray `[0, ∞) ⊆ ℝ` is not contained in the
convex hull of its frontier `{0}`. -/
theorem not_Ici_subset_convexHull_frontier :
    ¬ Ici (0 : ℝ) ⊆ convexHull ℝ (frontier (Ici (0 : ℝ))) := by
  intro h
  have h1 : (1 : ℝ) ∈ convexHull ℝ (frontier (Ici (0 : ℝ))) := h (by norm_num)
  rw [frontier_Ici, convexHull_singleton, mem_singleton_iff] at h1
  norm_num at h1

/-- Sharpness witness for nontriviality: in the zero-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 0)`, `univ` is compact yet its frontier is empty, so `univ` is not
contained in `convexHull ℝ (frontier univ)`. -/
theorem not_univ_subset_convexHull_frontier_fin_zero :
    ¬ (univ : Set (EuclideanSpace ℝ (Fin 0))) ⊆
      convexHull ℝ (frontier (univ : Set (EuclideanSpace ℝ (Fin 0)))) := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈
      convexHull ℝ (frontier (univ : Set (EuclideanSpace ℝ (Fin 0)))) := h (mem_univ 0)
  rw [frontier_univ, convexHull_empty] at h0
  exact h0

end Witnesses
