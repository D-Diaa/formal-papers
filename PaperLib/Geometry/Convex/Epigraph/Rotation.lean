/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Epigraph.Recession

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Semicoercive Profiles and Epigraph Rotation

Entire closed and open convex epigraphs in real inner product spaces, semicoercive convex profiles
and their sublevel-boundedness characterizations, and the epigraph rotation theorem reorienting
closed or open convex entire epigraphs into a semicoercive direction while preserving global
Lipschitz regularity. All results in this module are proved unconditionally under standard Lean
axioms.

## Main definitions

- `PaperLib.Geometry.Convex.IsClosedConvexEpigraph`,
  `PaperLib.Geometry.Convex.IsOpenConvexEpigraph`: closed and open entire convex epigraph
  predicates in a nonzero direction `v`.
- `PaperLib.Geometry.Convex.IsSemicoercive`: semicoercivity of a real-valued function on a real
  inner product space (coercive on a subspace `V` and invariant along `Vᗮ`).

## Main results

- `PaperLib.Geometry.Convex.isClosedConvexEpigraph_iff`,
  `PaperLib.Geometry.Convex.isOpenConvexEpigraph_iff`,
  `PaperLib.Geometry.Convex.not_isClosedConvexEpigraph_zero`,
  `PaperLib.Geometry.Convex.not_isOpenConvexEpigraph_zero`,
  `PaperLib.Geometry.Convex.not_isClosedConvexEpigraph_empty`,
  `PaperLib.Geometry.Convex.not_isOpenConvexEpigraph_empty`,
  `PaperLib.Geometry.Convex.not_isClosedConvexEpigraph_univ`,
  `PaperLib.Geometry.Convex.isClosed_of_isClosedConvexEpigraph`,
  `PaperLib.Geometry.Convex.convex_of_isClosedConvexEpigraph`,
  `PaperLib.Geometry.Convex.nonempty_of_isClosedConvexEpigraph`,
  `PaperLib.Geometry.Convex.isOpen_of_isOpenConvexEpigraph`,
  `PaperLib.Geometry.Convex.convex_of_isOpenConvexEpigraph`,
  `PaperLib.Geometry.Convex.nonempty_of_isOpenConvexEpigraph`,
  `PaperLib.Geometry.Convex.closure_eq_of_isOpenConvexEpigraph`,
  `PaperLib.Geometry.Convex.interior_eq_of_isClosedConvexEpigraph`,
  `PaperLib.Geometry.Convex.mem_recessionCone_of_isClosedConvexEpigraph`,
  `PaperLib.Geometry.Convex.neg_notMem_recessionCone_of_isClosedConvexEpigraph`: basic
  topological, convexity, closure/interior, and recession-cone properties of entire convex
  epigraphs.
- `PaperLib.Geometry.Convex.mem_interior_recessionCone_of_lipschitzWith`,
  `PaperLib.Geometry.Convex.exists_lipschitzWith_of_mem_interior_recessionCone`: equivalence between
  global Lipschitz regularity of the defining profile and membership of the epigraph direction in
  the topological interior of the recession cone.
- `PaperLib.Geometry.Convex.isSemicoercive_iff`, `PaperLib.Geometry.Convex.isSemicoercive_const`,
  `PaperLib.Geometry.Convex.tendsto_cocompact_atTop_iff_isBounded_sublevel`,
  `PaperLib.Geometry.Convex.isSemicoercive_iff_isBounded_sublevel`,
  `PaperLib.Geometry.Convex.convexOn_isSemicoercive_iff_isBounded_sublevel`: semicoercivity and
  its sublevel-boundedness characterizations.
- `PaperLib.Geometry.Convex.disjoint_intrinsicInterior_recessionCone_linealitySpace`,
  `PaperLib.Geometry.Convex.isClosedConvexEpigraph_of_mem_intrinsicInterior_recessionCone`,
  `PaperLib.Geometry.Convex.exists_semicoercive_epigraph_direction`,
  `PaperLib.Geometry.Convex.exists_semicoercive_openConvexEpigraph_direction`: epigraph rotation
  theorems for closed and open convex entire epigraphs.

## References

* R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series 28, Part II (§§6, 8–9)
  and Part IV (§27), doi:10.1515/9781400873173, ISBN 978-0-691-01586-6, MR274683, Zbl 0193.18401.
* [B. Simon, *Convexity: An Analytic Viewpoint*][simon2011] (2011), Cambridge Tracts in Mathematics
  187, Chapters 1 & 3, doi:10.1017/cbo9780511910135.
* [R. Schneider, *Convex Bodies: The Brunn-Minkowski Theory*][schneider2014] (2014), Encyclopedia of
  Mathematics and its Applications 151, Chapter 1 (§§1.1–1.5), doi:10.1017/cbo9781139003858, ISBN
  978-1-107-60101-7, Zbl 1287.52001.

## Tags

convex epigraph, recession cone, lineality space, semicoercive function, epigraph rotation
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex

/-! ### Orthogonal decomposition along a nonzero direction -/

section UnitDirHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_inv_smul_self {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma real_inner_inv_smul_self {v : E} (hv : v ≠ 0) : ⟪‖v‖⁻¹ • v, ‖v‖⁻¹ • v⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_inv_smul_self hv, one_pow]

private lemma starProjection_span_singleton_unit {v : E} (hv : v ≠ 0) (x : E) :
    (Submodule.span ℝ {v}).starProjection x = ⟪x, ‖v‖⁻¹ • v⟫_ℝ • (‖v‖⁻¹ • v) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v)))) ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
    inner_smul_left, inner_smul_right]
  simp only [conj_trivial, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hv]
  ring

private lemma eq_orthogonalProjectionOnto_add_inner_smul {v : E}
    [(Submodule.span ℝ {v})ᗮ.HasOrthogonalProjection]
    [(Submodule.span ℝ {v}).HasOrthogonalProjection] (hv : v ≠ 0) (x : E) :
    x = ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x : E) +
      ⟪x, ‖v‖⁻¹ • v⟫_ℝ • (‖v‖⁻¹ • v) := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    starProjection_span_singleton_unit hv, sub_add_cancel]

private lemma orthogonalProjectionOnto_add_smul_unit {v : E}
    [(Submodule.span ℝ {v})ᗮ.HasOrthogonalProjection] (y : (Submodule.span ℝ {v})ᗮ) (t : ℝ) :
    (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto ((y : E) + t • (‖v‖⁻¹ • v)) = y := by
  ext
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  refine Submodule.eq_starProjection_of_mem_orthogonal' y.2 ?_ rfl
  rw [Submodule.orthogonal_orthogonal]
  exact Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v)))

private lemma inner_add_smul_unit {v : E} (hv : v ≠ 0) (y : (Submodule.span ℝ {v})ᗮ) (t : ℝ) :
    ⟪(y : E) + t • (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫_ℝ = t := by
  have hy : ⟪(y : E), v⟫_ℝ = 0 :=
    real_inner_comm (y : E) v ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
  rw [inner_add_left, inner_smul_right, hy, mul_zero, zero_add, inner_smul_left,
    real_inner_inv_smul_self hv]
  simp only [conj_trivial, mul_one]

private lemma orthogonalProjectionOnto_add_smul_dir {v : E}
    [(Submodule.span ℝ {v})ᗮ.HasOrthogonalProjection]
    [(Submodule.span ℝ {v}).HasOrthogonalProjection] (x : E) (t : ℝ) :
    (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto (x + t • v) =
      (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x := by
  ext
  rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply]
  have hv0 : (Submodule.span ℝ {v})ᗮ.starProjection v = 0 := by
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton v)),
      sub_self]
  rw [hv0, smul_zero, add_zero]

private lemma mem_epigraph_add_smul_unit_iff {v : E} (hv : v ≠ 0)
    [(Submodule.span ℝ {v})ᗮ.HasOrthogonalProjection] (g : (Submodule.span ℝ {v})ᗮ → ℝ)
    (y : (Submodule.span ℝ {v})ᗮ) (r : ℝ) :
    ((y : E) + r • (‖v‖⁻¹ • v) ∈
      {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤
        ⟪x, ‖v‖⁻¹ • v⟫_ℝ}) ↔ g y ≤ r := by
  simp only [Set.mem_ofPred_eq, orthogonalProjectionOnto_add_smul_unit y r,
    inner_add_smul_unit hv y r]

private lemma smul_mem_interior_pointedCone {K : PointedCone ℝ E} {v : E} {c : ℝ}
    (hc : 0 < c) (hv : v ∈ interior (K : Set E)) :
    c • v ∈ interior (K : Set E) := by
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpen_interior.preimage (continuous_const_smul c⁻¹)).mem_nhds
      (by simpa only [Set.mem_preimage, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hv))
    fun w hw ↦ ?_)
  simpa only [SetLike.mem_coe, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using
    PointedCone.smul_mem K hc.le (interior_subset hw)

private lemma smul_mem_intrinsicInterior_pointedCone [FiniteDimensional ℝ E]
    {K : PointedCone ℝ E} {v : E} {c : ℝ}
    (hc : 0 < c) (hv : v ∈ intrinsicInterior ℝ (K : Set E)) :
    c • v ∈ intrinsicInterior ℝ (K : Set E) := by
  let e : E ≃ₗ[ℝ] E :=
    { toFun := (c • ·)
      invFun := (c⁻¹ • ·)
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun _ _ ↦ smul_comm _ _ _
      left_inv := fun w ↦ by
        change c⁻¹ • (c • w) = w
        rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      right_inv := fun w ↦ by
        change c • (c⁻¹ • w) = w
        rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] }
  have himg : (e.toAffineEquiv : E → E) '' (K : Set E) = (K : Set E) := by
    ext w
    exact ⟨fun ⟨_, hz, h⟩ ↦ h ▸ PointedCone.smul_mem K hc.le hz,
      fun hw ↦ ⟨c⁻¹ • w, PointedCone.smul_mem K (inv_nonneg.mpr hc.le) hw, e.right_inv w⟩⟩
  rw [← himg, e.toAffineEquiv.intrinsicInterior_image]
  exact ⟨v, hv, rfl⟩

end UnitDirHelpers

/-! ### Closed and open convex entire epigraphs -/

section ConvexEpigraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set `H ⊆ E` is a closed convex entire epigraph in direction `v` if `v ≠ 0` and `H` is the
closed epigraph of an entire convex function `g : (Submodule.span ℝ {v})ᗮ → ℝ` along
`‖v‖⁻¹ • v`. -/
def IsClosedConvexEpigraph (H : Set E) (v : E) : Prop :=
  v ≠ 0 ∧ ∃ g : (Submodule.span ℝ {v})ᗮ → ℝ, ConvexOn ℝ Set.univ g ∧
    H = {x : E |
      g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ‖v‖⁻¹ • v⟫_ℝ}

/-- A set `H ⊆ E` is an open convex entire epigraph in direction `v` if `v ≠ 0` and `H` is the
strict epigraph of an entire convex function `g : (Submodule.span ℝ {v})ᗮ → ℝ` along
`‖v‖⁻¹ • v`. -/
def IsOpenConvexEpigraph (H : Set E) (v : E) : Prop :=
  v ≠ 0 ∧ ∃ g : (Submodule.span ℝ {v})ᗮ → ℝ, ConvexOn ℝ Set.univ g ∧
    H = {x : E |
      g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) < ⟪x, ‖v‖⁻¹ • v⟫_ℝ}

/-- Characterization of `PaperLib.Geometry.Convex.IsClosedConvexEpigraph`. -/
theorem isClosedConvexEpigraph_iff {H : Set E} {v : E} :
    IsClosedConvexEpigraph H v ↔ v ≠ 0 ∧ ∃ g : (Submodule.span ℝ {v})ᗮ → ℝ, ConvexOn ℝ Set.univ g ∧
      H = {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤
        ⟪x, ‖v‖⁻¹ • v⟫_ℝ} := Iff.rfl

/-- Characterization of `PaperLib.Geometry.Convex.IsOpenConvexEpigraph`. -/
theorem isOpenConvexEpigraph_iff {H : Set E} {v : E} :
    IsOpenConvexEpigraph H v ↔ v ≠ 0 ∧ ∃ g : (Submodule.span ℝ {v})ᗮ → ℝ, ConvexOn ℝ Set.univ g ∧
      H = {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) <
        ⟪x, ‖v‖⁻¹ • v⟫_ℝ} := Iff.rfl

/-- Zero is never an admissible direction for a closed convex entire epigraph. -/
@[simp]
theorem not_isClosedConvexEpigraph_zero (H : Set E) : ¬ IsClosedConvexEpigraph H 0 :=
  fun h ↦ h.1 rfl

/-- Zero is never an admissible direction for an open convex entire epigraph. -/
@[simp]
theorem not_isOpenConvexEpigraph_zero (H : Set E) : ¬ IsOpenConvexEpigraph H 0 :=
  fun h ↦ h.1 rfl

/-- Every closed convex entire epigraph is convex. -/
theorem convex_of_isClosedConvexEpigraph {H : Set E} {v : E}
    (hH : IsClosedConvexEpigraph H v) : Convex ℝ H := by
  rcases hH with ⟨_, g, hg, rfl⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have h1 := hg.2 (Set.mem_univ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x))
    (Set.mem_univ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto y)) ha hb hab
  simp only [smul_eq_mul] at h1
  nlinarith

/-- Every closed convex entire epigraph is nonempty. -/
theorem nonempty_of_isClosedConvexEpigraph {H : Set E} {v : E}
    (hH : IsClosedConvexEpigraph H v) : H.Nonempty := by
  rcases hH with ⟨hv, g, _, rfl⟩
  refine ⟨g 0 • (‖v‖⁻¹ • v), ?_⟩
  simpa only [Submodule.coe_zero, zero_add] using
    (mem_epigraph_add_smul_unit_iff hv g 0 (g 0)).mpr le_rfl

/-- Every open convex entire epigraph is convex. -/
theorem convex_of_isOpenConvexEpigraph {H : Set E} {v : E}
    (hH : IsOpenConvexEpigraph H v) : Convex ℝ H := by
  rcases hH with ⟨_, g, hg, rfl⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have h1 := hg.2 (Set.mem_univ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x))
    (Set.mem_univ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto y)) ha hb hab
  simp only [smul_eq_mul] at h1
  rcases ha.eq_or_lt with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa only [zero_smul, one_smul, zero_mul, one_mul, zero_add] using hy
  · linarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]

/-- Every open convex entire epigraph is nonempty. -/
theorem nonempty_of_isOpenConvexEpigraph {H : Set E} {v : E}
    (hH : IsOpenConvexEpigraph H v) : H.Nonempty := by
  rcases hH with ⟨hv, g, _, rfl⟩
  refine ⟨((0 : (Submodule.span ℝ {v})ᗮ) : E) + (g 0 + 1) • (‖v‖⁻¹ • v), ?_⟩
  simp only [Set.mem_ofPred_eq, orthogonalProjectionOnto_add_smul_unit, inner_add_smul_unit hv]
  linarith

/-- The empty set is never a closed convex entire epigraph. -/
@[simp]
theorem not_isClosedConvexEpigraph_empty (v : E) : ¬ IsClosedConvexEpigraph (∅ : Set E) v :=
  fun h ↦ (nonempty_of_isClosedConvexEpigraph h).ne_empty rfl

/-- The empty set is never an open convex entire epigraph. -/
@[simp]
theorem not_isOpenConvexEpigraph_empty (v : E) : ¬ IsOpenConvexEpigraph (∅ : Set E) v :=
  fun h ↦ (nonempty_of_isOpenConvexEpigraph h).ne_empty rfl

/-- The epigraph direction `v` always lies in the recession cone of a closed convex epigraph. -/
theorem mem_recessionCone_of_isClosedConvexEpigraph {H : Set E} {v : E}
    (hH : IsClosedConvexEpigraph H v) : v ∈ Set.recessionCone ℝ H := by
  rcases hH with ⟨hv, g, _, rfl⟩
  rw [Set.mem_recessionCone]
  intro x hx t ht
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have hv_in : ⟪v, ‖v‖⁻¹ • v⟫_ℝ = ‖v‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hv]
  rw [orthogonalProjectionOnto_add_smul_dir, inner_add_left, inner_smul_left, hv_in]
  simp only [conj_trivial]
  nlinarith [norm_nonneg v]

/-- The opposite direction `-v` never lies in the recession cone of a closed convex epigraph. -/
theorem neg_notMem_recessionCone_of_isClosedConvexEpigraph {H : Set E} {v : E}
    (hH : IsClosedConvexEpigraph H v) : -v ∉ Set.recessionCone ℝ H := by
  rcases hH with ⟨hv, g, _, rfl⟩
  intro hneg
  have h0 : ((0 : (Submodule.span ℝ {v})ᗮ) : E) + g 0 • (‖v‖⁻¹ • v) ∈
      {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ‖v‖⁻¹ • v⟫_ℝ} :=
    (mem_epigraph_add_smul_unit_iff hv g 0 (g 0)).mpr le_rfl
  have hstep := Set.mem_recessionCone.mp hneg _ h0 ‖v‖⁻¹ (inv_nonneg.mpr (norm_nonneg v))
  rw [show ((0 : (Submodule.span ℝ {v})ᗮ) : E) + g 0 • (‖v‖⁻¹ • v) + ‖v‖⁻¹ • (-v) =
      ((0 : (Submodule.span ℝ {v})ᗮ) : E) + (g 0 - 1) • (‖v‖⁻¹ • v) by
      rw [smul_neg, sub_smul, one_smul, sub_eq_add_neg, add_assoc],
    mem_epigraph_add_smul_unit_iff hv] at hstep
  linarith

/-- The entire ambient space is never a closed convex entire epigraph. -/
@[simp]
theorem not_isClosedConvexEpigraph_univ (v : E) : ¬ IsClosedConvexEpigraph (Set.univ : Set E) v :=
  fun h ↦ neg_notMem_recessionCone_of_isClosedConvexEpigraph h (by simp)

/-- If the defining convex function `g` of an epigraph `H` in direction `v ≠ 0` is globally
Lipschitz, then `v` lies in the topological interior of `Set.recessionCone ℝ H`. -/
theorem mem_interior_recessionCone_of_lipschitzWith {v : E} (hv : v ≠ 0)
    {g : (Submodule.span ℝ {v})ᗮ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L g) :
    v ∈ interior (Set.recessionCone ℝ
      {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤
        ⟪x, ‖v‖⁻¹ • v⟫_ℝ} : Set E) := by
  set H : Set E :=
    {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ‖v‖⁻¹ • v⟫_ℝ}
  set u : E := ‖v‖⁻¹ • v
  set r : ℝ := 1 / ((L : ℝ) + 1)
  have hball : Metric.closedBall u r ⊆ (Set.recessionCone ℝ H : Set E) := by
    intro z hz
    rw [SetLike.mem_coe, Set.mem_recessionCone]
    intro x hx t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    simp only [H, Set.mem_ofPred_eq] at hx ⊢
    set P := (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto
    have hPu : P u = 0 := by
      have h0 := orthogonalProjectionOnto_add_smul_unit (v := v) (0 : (Submodule.span ℝ {v})ᗮ) 1
      simpa only [Submodule.coe_zero, zero_add, one_smul] using h0
    have hPz : ‖P z‖ ≤ r := by
      rw [show P z = P (z - u) by rw [map_sub, hPu, sub_zero]]
      exact ((show ‖P (z - u)‖ = ‖(Submodule.span ℝ {v})ᗮ.starProjection (z - u)‖ by
        rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]) ▸
        (Submodule.norm_starProjection_apply_le _ _)).trans hz
    have hlip : g (P (x + t • z)) ≤ g (P x) + (L : ℝ) * (t * ‖P z‖) := by
      have hdist := hL.dist_le_mul (P (x + t • z)) (P x)
      rw [Real.dist_eq, dist_eq_norm, map_add, map_smul, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht] at hdist
      rw [show P (x + t • z) = P x + t • P z by rw [map_add, map_smul]]
      linarith [(le_abs_self _).trans hdist]
    have hzu : 1 - r ≤ ⟪z, u⟫_ℝ := by
      have hcs := abs_real_inner_le_norm (z - u) u
      rw [norm_inv_smul_self hv, mul_one, inner_sub_left, real_inner_inv_smul_self hv] at hcs
      linarith [(neg_le_abs _).trans hcs, hz]
    have hLr : (L : ℝ) * r = 1 - r := by
      have hden : (L : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [r]
      field_simp [hden]
      ring
    rw [inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    have hmul : (L : ℝ) * (t * ‖P z‖) ≤ (L : ℝ) * (t * r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPz ht) L.coe_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hzu ht]
  have hu_int : u ∈ interior (Set.recessionCone ℝ H : Set E) := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (closedBall_mem_nhds u (by positivity)) hball)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  simpa only [u, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul] using
    smul_mem_interior_pointedCone hnv hu_int

/-- Conversely, if the epigraph direction `v ≠ 0` lies in the topological interior of
`Set.recessionCone ℝ H`, then the defining function `g` is globally Lipschitz. -/
theorem exists_lipschitzWith_of_mem_interior_recessionCone {v : E} (hv : v ≠ 0)
    {g : (Submodule.span ℝ {v})ᗮ → ℝ}
    (hint : v ∈ interior (Set.recessionCone ℝ
      {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤
        ⟪x, ‖v‖⁻¹ • v⟫_ℝ} : Set E)) :
    ∃ L : ℝ≥0, LipschitzWith L g := by
  set H : Set E :=
    {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ‖v‖⁻¹ • v⟫_ℝ}
  set u : E := ‖v‖⁻¹ • v
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu_int : u ∈ interior (Set.recessionCone ℝ H : Set E) :=
    smul_mem_interior_pointedCone (inv_pos.mpr hnv) hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu_int)
  set ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hstep : ∀ y₁ y₂ : (Submodule.span ℝ {v})ᗮ, g y₂ - g y₁ ≤ ρ⁻¹ * ‖y₂ - y₁‖ := by
    intro y₁ y₂
    by_cases heq : y₂ = y₁
    · simp only [heq, sub_self, norm_zero, mul_zero, le_refl]
    set dy : E := (y₂ : E) - (y₁ : E)
    set d : ℝ := ‖y₂ - y₁‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have hw_rec : u + (ρ / d) • dy ∈ Set.recessionCone ℝ H := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        show ‖dy‖ = d from rfl, Real.norm_eq_abs, abs_of_pos (div_pos hρ hd),
        div_mul_cancel₀ _ hd.ne']
      dsimp only [ρ]
      linarith
    have hmem := Set.mem_recessionCone.mp hw_rec _
      ((mem_epigraph_add_smul_unit_iff hv g y₁ (g y₁)).mpr le_rfl) (d / ρ)
      (div_nonneg hd.le hρ.le)
    have hsmul : (d / ρ) • ((ρ / d) • dy) = dy := by
      rw [smul_smul, show d / ρ * (ρ / d) = 1 by field_simp [hd.ne', hρ.ne'], one_smul]
    rw [show (y₁ : E) + g y₁ • u + (d / ρ) • (u + (ρ / d) • dy) =
        (y₂ : E) + (g y₁ + ρ⁻¹ * d) • u by
      rw [smul_add, hsmul, div_eq_inv_mul, add_smul]
      dsimp only [dy]
      abel,
      mem_epigraph_add_smul_unit_iff hv] at hmem
    linarith
  refine ⟨⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  change |g y₁ - g y₂| ≤ ρ⁻¹ * ‖y₁ - y₂‖
  rw [abs_le]
  exact ⟨by have h1 := hstep y₁ y₂; rw [norm_sub_rev] at h1; linarith, hstep y₂ y₁⟩

end ConvexEpigraph

section ConvexEpigraphFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every closed convex entire epigraph is closed. -/
theorem isClosed_of_isClosedConvexEpigraph {H : Set E} {v : E}
    (hH : IsClosedConvexEpigraph H v) : IsClosed H := by
  rcases hH with ⟨_, g, hg, rfl⟩
  exact isClosed_le ((continuousOn_univ.mp (hg.continuousOn isOpen_univ)).comp
    (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto.continuous)
    (continuous_id.inner continuous_const)

/-- Every open convex entire epigraph is open. -/
theorem isOpen_of_isOpenConvexEpigraph {H : Set E} {v : E}
    (hH : IsOpenConvexEpigraph H v) : IsOpen H := by
  rcases hH with ⟨_, g, hg, rfl⟩
  exact isOpen_lt ((continuousOn_univ.mp (hg.continuousOn isOpen_univ)).comp
    (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto.continuous)
    (continuous_id.inner continuous_const)

/-- The closure of an open convex entire epigraph is the corresponding closed convex entire
epigraph with the same defining function. -/
theorem closure_eq_of_isOpenConvexEpigraph {v : E} (hv : v ≠ 0)
    {g : (Submodule.span ℝ {v})ᗮ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    closure {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) <
        ⟪x, ‖v‖⁻¹ • v⟫_ℝ} =
      {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ‖v‖⁻¹ • v⟫_ℝ} := by
  refine subset_antisymm (closure_minimal (fun _ hx ↦ le_of_lt (show g _ < _ from hx))
    (isClosed_of_isClosedConvexEpigraph ⟨hv, g, hg, rfl⟩)) fun x hx ↦ ?_
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n : ℕ ↦ x + ((n : ℝ) + 1)⁻¹ • (‖v‖⁻¹ • v), fun n ↦ ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    have hp : (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto
        (x + ((n : ℝ) + 1)⁻¹ • (‖v‖⁻¹ • v)) =
        (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x := by
      rw [smul_smul, orthogonalProjectionOnto_add_smul_dir]
    rw [hp, inner_add_left, inner_smul_left, real_inner_inv_smul_self hv]
    simp only [conj_trivial, mul_one]
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hx' : g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ‖v‖⁻¹ • v⟫_ℝ := hx
    linarith
  · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (h0.smul_const (‖v‖⁻¹ • v))

/-- The interior of a closed convex entire epigraph is the corresponding open convex entire
epigraph with the same defining function. -/
theorem interior_eq_of_isClosedConvexEpigraph {v : E} (hv : v ≠ 0)
    {g : (Submodule.span ℝ {v})ᗮ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    interior {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤
        ⟪x, ‖v‖⁻¹ • v⟫_ℝ} =
      {x : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) < ⟪x, ‖v‖⁻¹ • v⟫_ℝ} := by
  refine subset_antisymm (fun x hx ↦ ?_) (interior_maximal (fun _ hx ↦ le_of_lt
    (show g _ < _ from hx)) (isOpen_of_isOpenConvexEpigraph ⟨hv, g, hg, rfl⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hmem : x - (ε / 2) • (‖v‖⁻¹ • v) ∈
      {y : E | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto y) ≤ ⟪y, ‖v‖⁻¹ • v⟫_ℝ} := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      norm_inv_smul_self hv, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  simp only [Set.mem_ofPred_eq] at hmem ⊢
  have hp : (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto (x - (ε / 2) • (‖v‖⁻¹ • v)) =
      (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x := by
    rw [sub_eq_add_neg, ← neg_smul, smul_smul]
    exact orthogonalProjectionOnto_add_smul_dir x _
  rw [hp, inner_sub_left, inner_smul_left, real_inner_inv_smul_self hv] at hmem
  simp only [conj_trivial, mul_one] at hmem
  linarith

end ConvexEpigraphFiniteDim

/-! ### Semicoercivity -/

section Semicoercive

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A function `g : W → ℝ` is semicoercive if there exists a linear subspace `V ≤ W` such that
`g` restricted to `V` tends to `+∞` along `Filter.cocompact V` and `g` is invariant along
`Vᗮ`. -/
def IsSemicoercive (g : W → ℝ) : Prop :=
  ∃ V : Submodule ℝ W,
    Filter.Tendsto (fun x : V ↦ g x) (Filter.cocompact V) Filter.atTop ∧
    ∀ x ∈ V, ∀ y ∈ Vᗮ, g (x + y) = g x

/-- Characterization of `PaperLib.Geometry.Convex.IsSemicoercive`. -/
theorem isSemicoercive_iff {g : W → ℝ} :
    IsSemicoercive g ↔ ∃ V : Submodule ℝ W,
      Filter.Tendsto (fun x : V ↦ g x) (Filter.cocompact V) Filter.atTop ∧
      ∀ x ∈ V, ∀ y ∈ Vᗮ, g (x + y) = g x := Iff.rfl

/-- Every constant function is semicoercive (with `V = ⊥`). -/
@[simp]
theorem isSemicoercive_const (c : ℝ) : IsSemicoercive (fun _ : W ↦ c) := by
  refine ⟨⊥, ?_, fun _ _ _ _ ↦ rfl⟩
  rw [Filter.cocompact_eq_bot]
  exact tendsto_bot

end Semicoercive

section SemicoerciveFiniteDim

/-- On a finite-dimensional real normed space, a continuous real-valued function tends to `+∞`
along `Filter.cocompact` iff every sublevel set `{x | f x ≤ c}` is bounded. -/
theorem tendsto_cocompact_atTop_iff_isBounded_sublevel {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : V → ℝ} (hf : Continuous f) :
    Filter.Tendsto f (Filter.cocompact V) Filter.atTop ↔
      ∀ c : ℝ, Bornology.IsBounded {x : V | f x ≤ c} := by
  constructor
  · intro h c
    obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp (h (Ioi_mem_atTop c))
    exact hK.isBounded.subset fun x hx ↦ by_contra fun hxK ↦ not_lt_of_ge hx (hsub hxK)
  · intro h
    rw [Filter.tendsto_atTop]
    intro c
    have hcomp : IsCompact {x : V | f x ≤ c} :=
      Metric.isCompact_of_isClosed_isBounded (isClosed_le hf continuous_const) (h c)
    exact Filter.mem_of_superset hcomp.compl_mem_cocompact fun _ hx ↦ le_of_lt (lt_of_not_ge hx)

/-- Characterization of semicoercivity for continuous functions on a finite-dimensional real inner
product space via boundedness of sublevel sets on `V`. -/
theorem isSemicoercive_iff_isBounded_sublevel {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {g : W → ℝ} (hg : Continuous g) :
    IsSemicoercive g ↔ ∃ V : Submodule ℝ W,
      (∀ c : ℝ, Bornology.IsBounded {x : V | g x ≤ c}) ∧
      ∀ x ∈ V, ∀ y ∈ Vᗮ, g (x + y) = g x :=
  exists_congr fun _ ↦ and_congr_left fun _ ↦
    tendsto_cocompact_atTop_iff_isBounded_sublevel (hg.comp continuous_subtype_val)

/-- Characterization of semicoercivity for entire convex functions on a finite-dimensional real
inner product space via boundedness of sublevel sets on `V`. -/
theorem convexOn_isSemicoercive_iff_isBounded_sublevel {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {g : W → ℝ}
    (hg : ConvexOn ℝ Set.univ g) :
    IsSemicoercive g ↔ ∃ V : Submodule ℝ W,
      (∀ c : ℝ, Bornology.IsBounded {x : V | g x ≤ c}) ∧
      ∀ x ∈ V, ∀ y ∈ Vᗮ, g (x + y) = g x :=
  isSemicoercive_iff_isBounded_sublevel (continuousOn_univ.mp (hg.continuousOn isOpen_univ))

end SemicoerciveFiniteDim

/-! ### Epigraph rotation theorem -/

section EpigraphRotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For any closed convex entire epigraph `H`, the intrinsic interior of its recession cone is
disjoint from its lineality space. -/
theorem disjoint_intrinsicInterior_recessionCone_linealitySpace {H : Set E} {v : E}
    (hH : IsClosedConvexEpigraph H v) :
    Disjoint (intrinsicInterior ℝ (Set.recessionCone ℝ H : Set E))
      (_root_.Convex.linealitySpace H : Set E) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hEq :=
    (_root_.Convex.intrinsicInterior_inter_linealitySpace_nonempty_iff (Set.recessionCone ℝ H)).mp
      (by
        rw [_root_.Convex.linealitySpace_recessionCone]
        exact Set.nonempty_iff_ne_empty.mpr hne)
  rw [_root_.Convex.linealitySpace_recessionCone] at hEq
  have hv_mem := (Set.ext_iff.mp hEq v).mp (mem_recessionCone_of_isClosedConvexEpigraph hH)
  exact neg_notMem_recessionCone_of_isClosedConvexEpigraph hH
    (_root_.Convex.mem_linealitySpace.mp hv_mem).2

/-- **Step 1 of epigraph rotation**: every direction `n` in the relative interior of the recession
cone of a closed convex entire epigraph `H` is an admissible epigraph direction for `H`. -/
theorem isClosedConvexEpigraph_of_mem_intrinsicInterior_recessionCone {H : Set E} {v n : E}
    (hH : IsClosedConvexEpigraph H v)
    (hn : n ∈ intrinsicInterior ℝ (Set.recessionCone ℝ H : Set E)) :
    IsClosedConvexEpigraph H n := by
  -- Step 1: normalize `n` to a unit direction `u ∈ ri(rec(H))` with `-u ∉ rec(H)`.
  have hclosed := isClosed_of_isClosedConvexEpigraph hH
  have hconv := convex_of_isClosedConvexEpigraph hH
  have hn_notLin : n ∉ _root_.Convex.linealitySpace H :=
    Set.disjoint_left.mp (disjoint_intrinsicInterior_recessionCone_linealitySpace hH) hn
  have hn0 : n ≠ 0 := fun h0 ↦ hn_notLin (h0 ▸ Submodule.zero_mem _)
  have hn_rec : n ∈ Set.recessionCone ℝ H := intrinsicInterior_subset hn
  set u : E := ‖n‖⁻¹ • n
  have hu_pos : 0 < ‖n‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hn0)
  have hu_rec : u ∈ Set.recessionCone ℝ H := PointedCone.smul_mem _ hu_pos.le hn_rec
  have hnu_rec : -u ∉ Set.recessionCone ℝ H := fun h ↦
    hn_notLin (_root_.Convex.mem_linealitySpace.mpr ⟨hn_rec, by
      have h1 := PointedCone.smul_mem (Set.recessionCone ℝ H) (norm_nonneg n) h
      have h2 : ‖n‖ • (-u) = -n := by
        dsimp only [u]
        rw [smul_neg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn0), one_smul]
      rwa [h2] at h1⟩)
  have hu_ri : u ∈ intrinsicInterior ℝ (Set.recessionCone ℝ H : Set E) :=
    smul_mem_intrinsicInterior_pointedCone hu_pos hn
  -- Step 2: perturb `u` along `u - v` inside `rec(H)` to show every vertical slice is nonempty.
  have hdir : u - v ∈ (affineSpan ℝ (Set.recessionCone ℝ H : Set E)).direction :=
    (direction_affineSpan ℝ (Set.recessionCone ℝ H : Set E)).symm ▸
      vsub_mem_vectorSpan ℝ hu_rec (mem_recessionCone_of_isClosedConvexEpigraph hH)
  obtain ⟨ε, hεrec, hεgt⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hu_ri hdir).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hεpos : 0 < ε := hεgt
  have hslice_ne : ∀ y : (Submodule.span ℝ {n})ᗮ, {r : ℝ | (y : E) + r • u ∈ H}.Nonempty := by
    intro y
    rcases hH with ⟨hv0, g₀, _, rfl⟩
    set q := g₀ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto y) - ⟪(y : E), ‖v‖⁻¹ • v⟫_ℝ
    set r₀ : ℝ := max 1 (q / ‖v‖ + 1)
    have hr₀ : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hx₀ : (y : E) + r₀ • v ∈
        {x : E | g₀ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ‖v‖⁻¹ • v⟫_ℝ} := by
      simp only [Set.mem_ofPred_eq, orthogonalProjectionOnto_add_smul_dir, inner_add_left,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hge : q / ‖v‖ ≤ r₀ := by linarith [le_max_right (1 : ℝ) (q / ‖v‖ + 1)]
      rw [mul_add, show ‖v‖⁻¹ * (r₀ * ‖v‖ ^ 2) = r₀ * ‖v‖ by field_simp [hnv.ne']]
      have h1 := (div_le_iff₀ hnv).mp hge
      have hvy : ‖v‖⁻¹ * ⟪(y : E), v⟫_ℝ = ⟪(y : E), ‖v‖⁻¹ • v⟫_ℝ := by rw [inner_smul_right]
      dsimp only [q] at h1
      linarith
    have hstep := Set.mem_recessionCone.mp hεrec _ hx₀ (r₀ / ε) (div_nonneg hr₀.le hεpos.le)
    have heq : (r₀ / ε) • (u + ε • (u - v)) = ((r₀ / ε) * (1 + ε)) • u - r₀ • v := by
      rw [show u + ε • (u - v) = (1 + ε) • u - ε • v by module, smul_sub, smul_smul,
        smul_smul, smul_smul, div_mul_cancel₀ _ hεpos.ne']
    refine ⟨(r₀ / ε) * (1 + ε), ?_⟩
    rwa [show (y : E) + r₀ • v + (r₀ / ε) • (u + ε • (u - v)) =
      (y : E) + ((r₀ / ε) * (1 + ε)) • u by rw [heq]; abel] at hstep
  -- Step 3: show every vertical slice is bounded below, otherwise `-u ∈ rec(H)`.
  have hslice_bdd : ∀ y : (Submodule.span ℝ {n})ᗮ, BddBelow {r : ℝ | (y : E) + r • u ∈ H} := by
    intro y
    by_contra hnot
    obtain ⟨s, hs⟩ := hslice_ne y
    apply hnu_rec
    refine _root_.Convex.mem_recessionCone_of_ray_mem hconv hclosed hs fun t ht ↦ ?_
    obtain ⟨r, hr, hlt⟩ : ∃ r ∈ {r : ℝ | (y : E) + r • u ∈ H}, r < s - t := by
      by_contra hall
      push Not at hall
      exact hnot ⟨s - t, fun r hr ↦ hall r hr⟩
    rw [show (y : E) + s • u + t • (-u) = (y : E) + (s - t) • u by rw [smul_neg, sub_smul]; abel]
    have hden : 0 < s - r := by linarith
    set α : ℝ := t / (s - r)
    have hcomb : (y : E) + (s - t) • u =
        (1 - α) • ((y : E) + s • u) + α • ((y : E) + r • u) := by
      have hmul : (1 - α) * s + α * r = s - t := by
        dsimp only [α]
        field_simp [hden.ne']
        ring
      have h1 : (1 - α) • ((y : E) + s • u) + α • ((y : E) + r • u) =
          ((1 - α) • (y : E) + α • (y : E)) + (((1 - α) * s) • u + (α * r) • u) := by
        simp only [smul_add, smul_smul]
        abel
      rw [h1, ← add_smul, sub_add_cancel, one_smul, ← add_smul, hmul]
    rw [hcomb]
    exact hconv hs hr (by linarith [(div_le_one hden).mpr (by linarith : t ≤ s - r)])
      (div_nonneg ht hden.le) (by ring)
  -- Step 4: define `g y = sInf {r | y + r • u ∈ H}` and verify convexity and epigraph identity.
  let g : (Submodule.span ℝ {n})ᗮ → ℝ := fun y ↦ sInf {r : ℝ | (y : E) + r • u ∈ H}
  have hg_mem : ∀ y : (Submodule.span ℝ {n})ᗮ, (y : E) + g y • u ∈ H := fun y ↦
    (hclosed.preimage (continuous_const.add (continuous_id.smul continuous_const))).csInf_mem
      (hslice_ne y) (hslice_bdd y)
  have hg_iff : ∀ (y : (Submodule.span ℝ {n})ᗮ) (r : ℝ), (y : E) + r • u ∈ H ↔ g y ≤ r :=
    fun y r ↦ ⟨fun hr ↦ csInf_le (hslice_bdd y) hr, fun hle ↦ by
      have hstep := Set.mem_recessionCone.mp hu_rec _ (hg_mem y) (r - g y) (sub_nonneg.mpr hle)
      rwa [show (y : E) + g y • u + (r - g y) • u = (y : E) + r • u by
        rw [add_assoc, ← add_smul, add_sub_cancel]] at hstep⟩
  refine ⟨hn0, g, ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩, ?_⟩
  · have heq : ((a • y₁ + b • y₂ : (Submodule.span ℝ {n})ᗮ) : E) + (a * g y₁ + b * g y₂) • u =
        a • ((y₁ : E) + g y₁ • u) + b • ((y₂ : E) + g y₂ • u) := by
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_add, add_smul, smul_smul]
      abel
    exact (hg_iff _ _).mp (heq ▸ hconv (hg_mem y₁) (hg_mem y₂) ha hb hab)
  · ext x
    simp only [Set.mem_ofPred_eq]
    conv_lhs => rw [eq_orthogonalProjectionOnto_add_inner_smul hn0 x]
    exact hg_iff _ _

/-- **Epigraph rotation theorem**: every closed convex entire epigraph `H` in a
finite-dimensional real inner product space admits a nonzero direction `n` along which `H` is the
closed epigraph of a semicoercive convex function `g : (Submodule.span ℝ {n})ᗮ → ℝ`. Moreover,
if the initial defining function is globally Lipschitz, then `g` is globally Lipschitz as well. -/
theorem exists_semicoercive_epigraph_direction {H : Set E} {v : E}
    (hH : IsClosedConvexEpigraph H v) :
    ∃ n : E, n ≠ 0 ∧ ∃ g : (Submodule.span ℝ {n})ᗮ → ℝ,
      ConvexOn ℝ Set.univ g ∧ IsSemicoercive g ∧
      H = {x : E | g ((Submodule.span ℝ {n})ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ‖n‖⁻¹ • n⟫_ℝ} ∧
      ((∃ g₀ : (Submodule.span ℝ {v})ᗮ → ℝ,
          ConvexOn ℝ Set.univ g₀ ∧ (∃ L : ℝ≥0, LipschitzWith L g₀) ∧
          H = {x : E | g₀ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤
            ⟪x, ‖v‖⁻¹ • v⟫_ℝ}) → ∃ L : ℝ≥0, LipschitzWith L g) := by
  -- Step 1: reduce modulo the lineality space `M = lin(H)` to a nontrivial pointed cone `C ⊆ Mᗮ`.
  have hclosed := isClosed_of_isClosedConvexEpigraph hH
  have hconv := convex_of_isClosedConvexEpigraph hH
  have hne := nonempty_of_isClosedConvexEpigraph hH
  set M := _root_.Convex.linealitySpace H
  set L : Submodule ℝ E := Mᗮ
  set S : Set E := H ∩ (L : Set E)
  set C : Set E := (Set.recessionCone ℝ S : Set E)
  have hSclosed : IsClosed S := hclosed.inter L.isClosed_of_finiteDimensional
  have hSconv : Convex ℝ S := hconv.inter L.convex
  have hCeq : C = (Set.recessionCone ℝ H : Set E) ∩ (L : Set E) :=
    _root_.Convex.recessionCone_inter_orthogonal_linealitySpace hne
  have hCsub : C ⊆ (L : Set E) := fun _ hc ↦ (hCeq ▸ hc).2
  have hCne : C ≠ {0} := by
    intro hC0
    have hvL_mem : L.starProjection v ∈ C := by
      rw [hCeq]
      refine ⟨?_, L.starProjection_apply_mem v⟩
      have hv_rec : v ∈ (Set.recessionCone ℝ H : Set E) :=
        mem_recessionCone_of_isClosedConvexEpigraph hH
      rwa [_root_.Convex.mem_iff_starProjection_orthogonal_linealitySpace,
        _root_.Convex.linealitySpace_recessionCone] at hv_rec
    rw [hC0, Set.mem_singleton_iff, Submodule.starProjection_orthogonal_val, sub_eq_zero] at hvL_mem
    exact neg_notMem_recessionCone_of_isClosedConvexEpigraph hH
      (_root_.Convex.mem_linealitySpace.mp (hvL_mem ▸ M.starProjection_apply_mem v)).2
  -- Step 2: select `n ∈ ri(C) ∩ ri(C*)` via Soltan's dual-cone interior lemma and reorient `H`.
  obtain ⟨n, ⟨hnC_ri, _⟩, hn_pos⟩ :=
    _root_.Convex.exists_mem_intrinsicInterior_inter_intrinsicInterior_dualCone L
      (Set.isClosed_recessionCone hSclosed) (Set.recessionCone ℝ S).convex hCsub
      (fun _ hc _ ht ↦ PointedCone.smul_mem _ ht hc) hCne
      ((_root_.Convex.linealitySpace_eq_bot_iff_inter_neg S).mp
        (_root_.Convex.linealitySpace_inter_orthogonal_eq_bot hne))
  have hnL : n ∈ L := hCsub (intrinsicInterior_subset hnC_ri)
  have hn_ri : n ∈ intrinsicInterior ℝ (Set.recessionCone ℝ H : Set E) := by
    rw [_root_.Convex.mem_intrinsicInterior_iff_starProjection_orthogonal_linealitySpace,
      _root_.Convex.linealitySpace_recessionCone,
      Submodule.starProjection_eq_self_iff.mpr hnL, ← hCeq]
    exact hnC_ri
  obtain ⟨hn0, g, hg_conv, hH_eq⟩ :=
    isClosedConvexEpigraph_of_mem_intrinsicInterior_recessionCone hH hn_ri
  -- Step 3: establish lineality invariance along `Vᗮ` and sublevel boundedness on `V = L ∩ nᗮ`.
  let V : Submodule ℝ (Submodule.span ℝ {n})ᗮ := L.comap (Submodule.span ℝ {n})ᗮ.subtype
  let u : E := ‖n‖⁻¹ • n
  have hMW_orth : ∀ y : (Submodule.span ℝ {n})ᗮ, y ∈ Vᗮ → (y : E) ∈ M := by
    intro y hy
    rw [← Submodule.orthogonal_orthogonal M]
    intro z hzL
    let w : (Submodule.span ℝ {n})ᗮ := (Submodule.span ℝ {n})ᗮ.orthogonalProjectionOnto z
    have hwV : w ∈ V := by
      change (w : E) ∈ L
      rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
        starProjection_span_singleton_unit hn0]
      exact L.sub_mem hzL (L.smul_mem _ (L.smul_mem _ hnL))
    have hyw : ⟪(y : E), (w : E)⟫_ℝ = 0 :=
      real_inner_comm (y : E) (w : E) ▸ (Submodule.mem_orthogonal V y).mp hy w hwV
    have hyn : ⟪(y : E), u⟫_ℝ = 0 := by
      rw [inner_smul_right, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, mul_zero]
    rw [eq_orthogonalProjectionOnto_add_inner_smul hn0 z, real_inner_comm, inner_add_right,
      inner_smul_right, hyw, hyn, mul_zero, add_zero]
  have hginv : ∀ x ∈ V, ∀ y ∈ Vᗮ, g (x + y) = g x := by
    intro x _ y hy
    have hyM : (y : E) ∈ M := hMW_orth y hy
    have hmem_iff (r : ℝ) : g (x + y) ≤ r ↔ g x ≤ r := by
      have h1 := mem_epigraph_add_smul_unit_iff hn0 g (x + y) r
      have h2 := mem_epigraph_add_smul_unit_iff hn0 g x r
      rw [← hH_eq] at h1 h2
      rw [← h1, ← h2, show ((x + y : (Submodule.span ℝ {n})ᗮ) : E) + r • u =
        ((x : E) + r • u) + (1 : ℝ) • (y : E) by simp only [Submodule.coe_add, one_smul]; abel]
      exact ⟨fun h ↦ by
        simpa only [neg_smul, one_smul, add_assoc, add_neg_cancel, add_zero] using
          (_root_.Convex.mem_linealitySpace_iff_forall.mp hyM) _ h (-1),
        fun h ↦ (_root_.Convex.mem_linealitySpace_iff_forall.mp hyM) _ h 1⟩
    exact le_antisymm ((hmem_iff (g x)).mpr le_rfl) ((hmem_iff (g (x + y))).mp le_rfl)
  have hsemi : IsSemicoercive g := by
    rw [convexOn_isSemicoercive_iff_isBounded_sublevel hg_conv]
    refine ⟨V, fun c ↦ ?_, hginv⟩
    by_contra hunbdd
    set Kc : Set V := {x : V | g x ≤ c}
    have hKc_ne : Kc.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hunbdd (hemp ▸ Bornology.isBounded_empty)
    have hKc_conv : Convex ℝ Kc := by
      have hcomp : ConvexOn ℝ Set.univ (fun x : V ↦ g x) :=
        ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
          hg_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
      simpa only [Kc, Set.mem_univ, true_and] using hcomp.convex_le c
    obtain ⟨w, hwRec, hw0⟩ :=
      _root_.Convex.exists_nonzero_mem_recessionCone_of_not_isBounded hKc_conv
        (isClosed_le ((continuousOn_univ.mp (hg_conv.continuousOn isOpen_univ)).comp
          continuous_subtype_val) continuous_const) hKc_ne hunbdd
    obtain ⟨x₀, hx₀⟩ := hKc_ne
    have hp₀S : ((x₀ : (Submodule.span ℝ {n})ᗮ) : E) + c • u ∈ S :=
      ⟨hH_eq ▸ (mem_epigraph_add_smul_unit_iff hn0 g _ c).mpr hx₀,
        L.add_mem x₀.2 (L.smul_mem _ (L.smul_mem _ hnL))⟩
    have hwC : ((w : (Submodule.span ℝ {n})ᗮ) : E) ∈ C := by
      refine _root_.Convex.mem_recessionCone_of_ray_mem hSconv hSclosed hp₀S fun t ht ↦ ?_
      have hstep : x₀ + t • w ∈ Kc := Set.mem_recessionCone.mp hwRec x₀ hx₀ t ht
      rw [show ((x₀ : (Submodule.span ℝ {n})ᗮ) : E) + c • u +
          t • ((w : (Submodule.span ℝ {n})ᗮ) : E) =
          (((x₀ + t • w : V) : (Submodule.span ℝ {n})ᗮ) : E) + c • u by
        simp only [Submodule.coe_add, Submodule.coe_smul]; abel]
      exact ⟨hH_eq ▸ (mem_epigraph_add_smul_unit_iff hn0 g _ c).mpr hstep,
        L.add_mem (x₀ + t • w).2 (L.smul_mem _ (L.smul_mem _ hnL))⟩
    have hpos : 0 < ⟪n, ((w : (Submodule.span ℝ {n})ᗮ) : E)⟫_ℝ :=
      hn_pos _ hwC fun h ↦ hw0 (Subtype.ext (Subtype.ext h))
    have hzero : ⟪n, ((w : (Submodule.span ℝ {n})ᗮ) : E)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w : (Submodule.span ℝ {n})ᗮ).2
    linarith
  -- Step 4: transfer global Lipschitz regularity via nonemptiness of `interior (rec(H))`.
  refine ⟨n, hn0, g, hg_conv, hsemi, hH_eq, fun ⟨g₀, _, ⟨L₀, hL₀⟩, hH_g₀⟩ ↦ ?_⟩
  have hv_int : v ∈ interior (Set.recessionCone ℝ H : Set E) :=
    hH_g₀ ▸ mem_interior_recessionCone_of_lipschitzWith hH.1 hL₀
  have hspan_top : affineSpan ℝ (Set.recessionCone ℝ H : Set E) = ⊤ :=
    (_root_.Convex.interior_nonempty_iff_affineSpan_eq_top (Set.recessionCone ℝ H).convex).mp
      ⟨v, hv_int⟩
  have hn_int : n ∈ interior (Set.recessionCone ℝ H : Set E) := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually, hspan_top] at hn_ri
    exact mem_interior_iff_mem_nhds.mpr (by filter_upwards [hn_ri.2] with y hy; exact hy trivial)
  rw [hH_eq] at hn_int
  exact exists_lipschitzWith_of_mem_interior_recessionCone hn0 hn_int

/-- **Open-epigraph rotation corollary**: every open convex entire epigraph `H` admits a nonzero
direction `n` along which `H` is the strict epigraph of a continuous semicoercive convex function
`g : (Submodule.span ℝ {n})ᗮ → ℝ` (preserving global Lipschitz continuity). -/
theorem exists_semicoercive_openConvexEpigraph_direction {H : Set E} {v : E}
    (hH : IsOpenConvexEpigraph H v) :
    ∃ n : E, n ≠ 0 ∧ ∃ g : (Submodule.span ℝ {n})ᗮ → ℝ,
      ConvexOn ℝ Set.univ g ∧ Continuous g ∧ IsSemicoercive g ∧
      H = {x : E | g ((Submodule.span ℝ {n})ᗮ.orthogonalProjectionOnto x) < ⟪x, ‖n‖⁻¹ • n⟫_ℝ} ∧
      ((∃ g₀ : (Submodule.span ℝ {v})ᗮ → ℝ,
          ConvexOn ℝ Set.univ g₀ ∧ (∃ L : ℝ≥0, LipschitzWith L g₀) ∧
          H = {x : E | g₀ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) <
            ⟪x, ‖v‖⁻¹ • v⟫_ℝ}) → ∃ L : ℝ≥0, LipschitzWith L g) := by
  rcases hH with ⟨hv0, g₀, hg₀, rfl⟩
  set Hc : Set E :=
    {x : E | g₀ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ‖v‖⁻¹ • v⟫_ℝ}
  obtain ⟨n, hn0, g, hg_conv, hsemi, hHc_eq, hlip⟩ :=
    exists_semicoercive_epigraph_direction (H := Hc) ⟨hv0, g₀, hg₀, rfl⟩
  have hOpen_eq :
      {x : E | g₀ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto x) < ⟪x, ‖v‖⁻¹ • v⟫_ℝ} =
      {x : E | g ((Submodule.span ℝ {n})ᗮ.orthogonalProjectionOnto x) < ⟪x, ‖n‖⁻¹ • n⟫_ℝ} := by
    rw [← interior_eq_of_isClosedConvexEpigraph hv0 hg₀]
    change interior Hc = _
    rw [hHc_eq, interior_eq_of_isClosedConvexEpigraph hn0 hg_conv]
  refine ⟨n, hn0, g, hg_conv, continuousOn_univ.mp (hg_conv.continuousOn isOpen_univ), hsemi,
    hOpen_eq, fun ⟨g₁, hg₁, hL₁, hOpen_g₁⟩ ↦ hlip ⟨g₁, hg₁, hL₁, ?_⟩⟩
  dsimp only [Hc]
  rw [← closure_eq_of_isOpenConvexEpigraph hv0 hg₀, hOpen_g₁,
    closure_eq_of_isOpenConvexEpigraph hv0 hg₁]

end EpigraphRotation

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `{x | 0 ≤ x 1}` is a closed convex entire
-- epigraph in direction `e₁`.
example :
    IsClosedConvexEpigraph {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1}
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  refine ⟨by rw [← norm_ne_zero_iff, he₁]; exact one_ne_zero, fun _ ↦ (0 : ℝ),
    convexOn_const 0 convex_univ, by ext x; simp [e₁, he₁, EuclideanSpace.inner_single_right]⟩

-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `{x | 0 < x 1}` is an open convex entire
-- epigraph in direction `e₁`.
example :
    IsOpenConvexEpigraph {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  refine ⟨by rw [← norm_ne_zero_iff, he₁]; exact one_ne_zero, fun _ ↦ (0 : ℝ),
    convexOn_const 0 convex_univ, by ext x; simp [e₁, he₁, EuclideanSpace.inner_single_right]⟩

-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `Set.univ` is not a closed convex entire
-- epigraph in any direction.
example (v : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsClosedConvexEpigraph (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) v := fun h ↦
  neg_notMem_recessionCone_of_isClosedConvexEpigraph h (by simp)

-- Negative witness for `IsSemicoercive` on `EuclideanSpace ℝ (Fin 2)`: the coordinate
-- projection `x ↦ x 0` is not semicoercive.
example : ¬ IsSemicoercive (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
  intro h
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  rw [isSemicoercive_iff_isBounded_sublevel hcont] at h
  obtain ⟨V, hbdd, hinv⟩ := h
  have hV0 : ∀ x ∈ V, x 0 = 0 := by
    intro x hx
    by_contra hx0
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : V) |>.mp (hbdd 0)
    set t : ℝ := -((max R 0 + 1) / x 0)
    have htx : (t • (⟨x, hx⟩ : V)) ∈ {z : V | (z : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0} := by
      simp only [Set.mem_ofPred_eq, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul, t]
      rw [neg_mul, div_mul_cancel₀ _ hx0]
      linarith [le_max_right R 0]
    have hmem := hR htx
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs] at hmem
    have hle : |x 0| ≤ ‖(⟨x, hx⟩ : V)‖ := by simpa using PiLp.norm_apply_le x (0 : Fin 2)
    have hprod : max R 0 + 1 ≤ |t| * ‖(⟨x, hx⟩ : V)‖ := calc
      max R 0 + 1 = |t| * |x 0| := by
        dsimp only [t]
        rw [abs_neg, abs_div, abs_of_pos (by linarith [le_max_right R 0]),
          div_mul_cancel₀ _ (abs_ne_zero.mpr hx0)]
      _ ≤ |t| * ‖(⟨x, hx⟩ : V)‖ := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    linarith [le_max_left R 0]
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : e₀ ∈ Vᗮ := fun x hx ↦ by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    simp [hV0 x hx]
  have heq := hinv 0 V.zero_mem e₀ he₀
  simp [e₀] at heq

-- Separation witness on `EuclideanSpace ℝ (Fin 3)`: the wedge `{(x₀, x₁, x₂) | |x₀| ≤ x₂}`
-- is a closed convex entire epigraph in direction `e₂` whose defining profile `y ↦ |y 0|` is
-- semicoercive yet fails to be coercive on `(span ℝ {e₂})ᗮ`.
example :
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    let g : (Submodule.span ℝ {e₂})ᗮ → ℝ := fun y ↦ |(y : EuclideanSpace ℝ (Fin 3)) 0|
    IsClosedConvexEpigraph {x : EuclideanSpace ℝ (Fin 3) | |x 0| ≤ x 2} e₂ ∧
    IsSemicoercive g ∧
    ¬ Filter.Tendsto g (Filter.cocompact (Submodule.span ℝ {e₂})ᗮ) Filter.atTop := by
  intro e₂ g
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  have he₂_ne : e₂ ≠ 0 := by rw [← norm_ne_zero_iff, he₂_norm]; exact one_ne_zero
  have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    dsimp only [g]
    have hadd := abs_add_le (a * (x : EuclideanSpace ℝ (Fin 3)) 0)
      (b * (y : EuclideanSpace ℝ (Fin 3)) 0)
    rwa [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at hadd⟩
  have hproj0 : ∀ x : EuclideanSpace ℝ (Fin 3),
      ((Submodule.span ℝ {e₂})ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin 3)) 0 =
        x 0 := fun x ↦ by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
      starProjection_span_singleton_unit he₂_ne]
    simp [e₂, he₂_norm]
  refine ⟨⟨he₂_ne, g, hg_conv, by
    ext x
    simp only [Set.mem_ofPred_eq, g]
    rw [hproj0]
    simp [e₂, he₂_norm, EuclideanSpace.inner_single_right]⟩, ?_, ?_⟩
  · set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have he₀W : e₀ ∈ (Submodule.span ℝ {e₂})ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by simp [e₀, e₂, EuclideanSpace.inner_single_right])
    set V : Submodule ℝ (Submodule.span ℝ {e₂})ᗮ := Submodule.span ℝ {⟨e₀, he₀W⟩}
    rw [convexOn_isSemicoercive_iff_isBounded_sublevel hg_conv]
    refine ⟨V, fun c ↦ ?_, fun x _ y hy ↦ ?_⟩
    · refine (Metric.isBounded_closedBall (x := (0 : V)) (r := max c 0)).subset fun z hz ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp z.2
      have hzval : ((z : (Submodule.span ℝ {e₂})ᗮ) : EuclideanSpace ℝ (Fin 3)) = t • e₀ :=
        congrArg Subtype.val ht.symm
      change ‖((z : (Submodule.span ℝ {e₂})ᗮ) : EuclideanSpace ℝ (Fin 3))‖ ≤ max c 0
      rw [hzval, norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one, Real.norm_eq_abs]
      exact (by simpa [g, hzval, e₀] using hz : |t| ≤ c).trans (le_max_left c 0)
    · have hy0 : (y : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
        simpa [e₀, EuclideanSpace.inner_single_left] using (Submodule.mem_orthogonal V y).mp hy
          ⟨e₀, he₀W⟩ (Submodule.subset_span (Set.mem_singleton _))
      simp [g, hy0]
  · intro hcoerc
    have hbdd := (tendsto_cocompact_atTop_iff_isBounded_sublevel
      (continuousOn_univ.mp (hg_conv.continuousOn isOpen_univ))).mp hcoerc 0
    obtain ⟨R, hR⟩ :=
      Metric.isBounded_iff_subset_closedBall (0 : (Submodule.span ℝ {e₂})ᗮ) |>.mp hbdd
    set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    have he₁W : e₁ ∈ (Submodule.span ℝ {e₂})ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by simp [e₁, e₂, EuclideanSpace.inner_single_right])
    set z : (Submodule.span ℝ {e₂})ᗮ := (max R 0 + 1) • ⟨e₁, he₁W⟩
    have hmem := hR (by simp [g, z, e₁] : g z ≤ 0)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hnorm : ‖z‖ = max R 0 + 1 := by
      change ‖(z : EuclideanSpace ℝ (Fin 3))‖ = max R 0 + 1
      rw [show (z : EuclideanSpace ℝ (Fin 3)) = (max R 0 + 1) • e₁ from rfl, norm_smul,
        show ‖e₁‖ = 1 by simp [e₁], mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith [le_max_right R 0])]
    linarith [le_max_left R 0, hnorm ▸ hmem]

end Witnesses

end PaperLib.Geometry.Convex
