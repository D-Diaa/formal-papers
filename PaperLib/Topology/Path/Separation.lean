/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Subpath
public import TauCeti.Topology.Path.Separation

import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Path.Map

/-!
# Path Separation, Punctured Closed Loops, and Topological Crosscuts

A path `γ : Path x y` in a topological space `X` separates two points `z` and `w` inside an ambient
subset `U ⊆ X` (`Path.SeparatesIn γ U z w`, from `TauCeti.Topology.Path.Separation`) when both `z`
and `w` belong to the cut set `U \ Set.range γ` and lie in distinct connected components of
`U \ Set.range γ`.

This module develops the structural calculus of `Path.SeparatesIn`, characterizes separation by
path intersection in open subsets of locally path-connected Hausdorff spaces, establishes
path-connectedness of punctured closed loops, introduces topological crosscuts
`PaperLib.Path.IsCrosscutOf` on arbitrary topological spaces, and exhibits concrete Euclidean
separation and non-separation witnesses in dimensions one and two, all unconditionally under
standard Lean axioms:

1. **Structural calculus of `Path.SeparatesIn`**: projections, range congruence, invariance under
   endpoint-fixing reparametrizations and endpoint casts, co-transitivity across cut-set points,
   transfer along preconnected subsets of `U \ Set.range γ`, domain shrinking, and monotonicity
   under path-range enlargement, concatenation, and subpaths.
2. **Path-intersection characterization**: separation always forbids paths in `U \ Set.range γ`
   joining `z` to `w` (forcing every path in `U` from `z` to `w` to intersect `Set.range γ`), and
   the converse holds whenever `U` is open in a locally path-connected Hausdorff space.
3. **Punctured closed loops**: any closed loop `γ : Path x x` punctured at a uniquely visited
   parameter `t` has `t ∈ (0, 1)` and path-connected punctured trace `Set.range γ \ {γ t}`; in
   particular, puncturing any simple closed loop at any point leaves a path-connected trace.
4. **Topological crosscuts (`PaperLib.Path.IsCrosscutOf`)**: injective paths with endpoints in
   `frontier U` and interior `(0, 1)` mapped into `U`, together with closure inclusion,
   connectedness of `Set.range γ ∩ U`, open-domain frontier and interior intersection formulas,
   orientation symmetry, strictly increasing reparametrization invariance, homeomorphism invariance,
   and transport along maps continuous and injective on `closure U`.
5. **Euclidean witnesses on `ℝ` and `ℝ × ℝ`**: a point separates `-1` and `1` in `ℝ`, no point
   separates any pair of points in `ℝ × ℝ`, and the vertical segment `t ↦ (0, 2t - 1)` is a
   crosscut of `(-1, 1) × (-1, 1)` separating `(-1/2, 0)` from `(1/2, 0)`.

## Main definitions

- `PaperLib.Path.IsCrosscutOf`: topological crosscut predicate for an injective path with endpoints
  in `frontier U` and interior `(0, 1)` mapped into `U`.
- `PaperLib.Path.verticalSquareCrosscut`: explicit vertical segment `t ↦ (0, 2t - 1)` from
  `(0, -1)` to `(0, 1)` in `ℝ × ℝ`.

## Main results

- `PaperLib.Path.separatesIn_iff_of_range_eq`, `PaperLib.Path.separatesIn_reparam`,
  `PaperLib.Path.separatesIn_cast`: range congruence and parametrization invariance for
  `Path.SeparatesIn`.
- `PaperLib.Path.SeparatesIn.or_of_mem`,
  `PaperLib.Path.SeparatesIn.congr_left_of_isPreconnected`,
  `PaperLib.Path.SeparatesIn.congr_right_of_isPreconnected`,
  `PaperLib.Path.separatesIn_iff_left_of_isPreconnected`,
  `PaperLib.Path.separatesIn_iff_right_of_isPreconnected`: co-transitivity and connected transfer.
- `PaperLib.Path.SeparatesIn.mono_set`, `PaperLib.Path.SeparatesIn.mono_range`,
  `PaperLib.Path.SeparatesIn.trans_left`, `PaperLib.Path.SeparatesIn.trans_right`,
  `PaperLib.Path.SeparatesIn.of_subpath`: domain shrinking and range monotonicity.
- `PaperLib.Path.SeparatesIn.not_joinedIn`, `PaperLib.Path.SeparatesIn.nonempty_range_inter`,
  `PaperLib.Path.separatesIn_iff_not_joinedIn`,
  `PaperLib.Path.separatesIn_iff_forall_path_inter`: path-intersection characterization of
  separation.
- `PaperLib.Path.mem_Ioo_of_loop_unique`,
  `PaperLib.Path.isPathConnected_range_sdiff_singleton_of_loop`,
  `PaperLib.Path.exists_mem_range_ne_of_simple_loop`,
  `PaperLib.Path.isPathConnected_range_sdiff_singleton_of_simple_loop`: path-connectedness of
  punctured closed loops.
- `PaperLib.Path.isCrosscutOf_def`, `PaperLib.Path.isCrosscutOf_iff`,
  `PaperLib.Path.IsCrosscutOf.source_ne_target`, `PaperLib.Path.IsCrosscutOf.range_subset_closure`,
  `PaperLib.Path.IsCrosscutOf.isConnected_range_inter`,
  `PaperLib.Path.IsCrosscutOf.range_inter_frontier`,
  `PaperLib.Path.IsCrosscutOf.range_inter_eq_image_Ioo`, `PaperLib.Path.isCrosscutOf_symm`,
  `PaperLib.Path.isCrosscutOf_cast`, `PaperLib.Path.IsCrosscutOf.reparam_of_strictMono`,
  `PaperLib.Path.isCrosscutOf_map_homeomorph`, `PaperLib.Path.IsCrosscutOf.map'`: topological
  crosscuts of general domains.
- `PaperLib.Path.separatesIn_refl_zero_real`,
  `PaperLib.Path.isPreconnected_univ_sdiff_singleton_prod`,
  `PaperLib.Path.not_separatesIn_refl_prod`,
  `PaperLib.Path.isCrosscutOf_verticalSquareCrosscut`,
  `PaperLib.Path.separatesIn_verticalSquareCrosscut`: Euclidean witnesses on `ℝ` and `ℝ × ℝ`.

## References

* [R. Engelking, *General Topology*][engelking1989] (1989), Heldermann Verlag, Berlin, Chapter 6,
  ISBN 3-88538-006-4, MR1039321.
* [J. R. Munkres, *Topology*][Munkres2000] (2000), Prentice Hall, Inc., Upper Saddle River, NJ,
  Chapter 3, §§23–25, ISBN 0-13-181629-2.

## Tags

path separation, punctured loop, crosscut, locally path-connected
-/

public section

namespace PaperLib.Path

open Function Set Topology
open scoped unitInterval
open _root_.Path (SeparatesIn separatesIn_def separatesIn_comm not_separatesIn_self
  exists_separatesIn_iff_not_isPreconnected)

/-! ### Structural calculus of `Path.SeparatesIn` -/

section SeparatesInCalculus

variable {X : Type*} [TopologicalSpace X]

/-- If `γ.SeparatesIn U z w`, then `z` belongs to the cut set `U \ Set.range γ`. -/
theorem SeparatesIn.left_mem {x y z w : X} {γ : Path x y} {U : Set X}
    (h : γ.SeparatesIn U z w) : z ∈ U \ range γ :=
  ((separatesIn_def γ U z w).mp h).1

/-- If `γ.SeparatesIn U z w`, then `w` belongs to the cut set `U \ Set.range γ`. -/
theorem SeparatesIn.right_mem {x y z w : X} {γ : Path x y} {U : Set X}
    (h : γ.SeparatesIn U z w) : w ∈ U \ range γ :=
  ((separatesIn_def γ U z w).mp h).2.1

/-- If `γ.SeparatesIn U z w`, then `z` and `w` lie in distinct connected components of
`U \ Set.range γ`. -/
theorem SeparatesIn.connectedComponentIn_ne {x y z w : X} {γ : Path x y} {U : Set X}
    (h : γ.SeparatesIn U z w) :
    connectedComponentIn (U \ range γ) z ≠ connectedComponentIn (U \ range γ) w :=
  ((separatesIn_def γ U z w).mp h).2.2

/-- Points separated by a path in `U` are distinct. -/
theorem SeparatesIn.ne {x y z w : X} {γ : Path x y} {U : Set X}
    (h : γ.SeparatesIn U z w) : z ≠ w := by
  rintro rfl
  exact not_separatesIn_self γ U z h

/-- Symmetry of `Path.SeparatesIn` in the separated points. -/
theorem SeparatesIn.symm_pts {x y z w : X} {γ : Path x y} {U : Set X}
    (h : γ.SeparatesIn U z w) : γ.SeparatesIn U w z :=
  (separatesIn_comm γ U z w).mp h

/-- Separation in `U` depends on a path only through its range. -/
theorem separatesIn_iff_of_range_eq {x₁ y₁ x₂ y₂ : X} {γ₁ : Path x₁ y₁} {γ₂ : Path x₂ y₂}
    (hrange : range γ₁ = range γ₂) (U : Set X) (z w : X) :
    γ₁.SeparatesIn U z w ↔ γ₂.SeparatesIn U z w := by
  rw [separatesIn_def, separatesIn_def, hrange]

/-- Endpoint-fixing reparametrization preserves and reflects `Path.SeparatesIn`. -/
@[scoped simp]
theorem separatesIn_reparam {x y : X} (γ : Path x y) {φ : I → I}
    (hφ : Continuous φ) (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1) (U : Set X) (z w : X) :
    (γ.reparam φ hφ hφ₀ hφ₁).SeparatesIn U z w ↔ γ.SeparatesIn U z w :=
  separatesIn_iff_of_range_eq (γ.range_reparam hφ hφ₀ hφ₁) U z w

/-- Endpoint casting preserves and reflects `Path.SeparatesIn`. -/
@[scoped simp]
theorem separatesIn_cast {x y x' y' : X} (γ : Path x y) (hx : x' = x) (hy : y' = y)
    (U : Set X) (z w : X) :
    (γ.cast hx hy).SeparatesIn U z w ↔ γ.SeparatesIn U z w :=
  separatesIn_iff_of_range_eq (by rw [_root_.Path.cast_coe]) U z w

/-- **Co-transitivity of path separation.** If `γ` separates `z` and `w` in `U`, then for every
cut-set point `u ∈ U \ Set.range γ`, either `γ` separates `z` and `u` in `U` or `γ` separates `u`
and `w` in `U`. -/
theorem SeparatesIn.or_of_mem {x y z w u : X} {γ : Path x y} {U : Set X}
    (h : γ.SeparatesIn U z w) (hu : u ∈ U \ range γ) :
    γ.SeparatesIn U z u ∨ γ.SeparatesIn U u w := by
  by_cases hzu : connectedComponentIn (U \ range γ) z = connectedComponentIn (U \ range γ) u
  · exact Or.inr ((separatesIn_def γ U u w).mpr
      ⟨hu, SeparatesIn.right_mem h,
        fun huw ↦ SeparatesIn.connectedComponentIn_ne h (hzu.trans huw)⟩)
  · exact Or.inl ((separatesIn_def γ U z u).mpr ⟨SeparatesIn.left_mem h, hu, hzu⟩)

/-- **Left connected transfer for `Path.SeparatesIn`.** Replacing `z` by another point `z'` in the
same preconnected subset `C ⊆ U \ Set.range γ` preserves separation from `w`. -/
theorem SeparatesIn.congr_left_of_isPreconnected {x y z z' w : X} {γ : Path x y} {U C : Set X}
    (h : γ.SeparatesIn U z w) (hC : IsPreconnected C) (hCU : C ⊆ U \ range γ)
    (hz : z ∈ C) (hz' : z' ∈ C) :
    γ.SeparatesIn U z' w := by
  have hmem : z' ∈ connectedComponentIn (U \ range γ) z :=
    hC.subset_connectedComponentIn hz hCU hz'
  have hcomp : connectedComponentIn (U \ range γ) z' = connectedComponentIn (U \ range γ) z :=
    (connectedComponentIn_eq hmem).symm
  exact (separatesIn_def γ U z' w).mpr
    ⟨hCU hz', SeparatesIn.right_mem h, hcomp ▸ SeparatesIn.connectedComponentIn_ne h⟩

/-- **Right connected transfer for `Path.SeparatesIn`.** Replacing `w` by another point `w'` in the
same preconnected subset `C ⊆ U \ Set.range γ` preserves separation from `z`. -/
theorem SeparatesIn.congr_right_of_isPreconnected {x y z w w' : X} {γ : Path x y} {U C : Set X}
    (h : γ.SeparatesIn U z w) (hC : IsPreconnected C) (hCU : C ⊆ U \ range γ)
    (hw : w ∈ C) (hw' : w' ∈ C) :
    γ.SeparatesIn U z w' :=
  SeparatesIn.symm_pts
    (SeparatesIn.congr_left_of_isPreconnected (SeparatesIn.symm_pts h) hC hCU hw hw')

/-- Equivalence form of left connected transfer for `Path.SeparatesIn`. -/
theorem separatesIn_iff_left_of_isPreconnected {x y z z' w : X} (γ : Path x y) {U C : Set X}
    (hC : IsPreconnected C) (hCU : C ⊆ U \ range γ) (hz : z ∈ C) (hz' : z' ∈ C) :
    γ.SeparatesIn U z w ↔ γ.SeparatesIn U z' w :=
  ⟨fun h ↦ SeparatesIn.congr_left_of_isPreconnected h hC hCU hz hz',
    fun h ↦ SeparatesIn.congr_left_of_isPreconnected h hC hCU hz' hz⟩

/-- Equivalence form of right connected transfer for `Path.SeparatesIn`. -/
theorem separatesIn_iff_right_of_isPreconnected {x y z w w' : X} (γ : Path x y) {U C : Set X}
    (hC : IsPreconnected C) (hCU : C ⊆ U \ range γ) (hw : w ∈ C) (hw' : w' ∈ C) :
    γ.SeparatesIn U z w ↔ γ.SeparatesIn U z w' :=
  ⟨fun h ↦ SeparatesIn.congr_right_of_isPreconnected h hC hCU hw hw',
    fun h ↦ SeparatesIn.congr_right_of_isPreconnected h hC hCU hw' hw⟩

private lemma connectedComponentIn_ne_of_subset {W' W : Set X} {z w : X}
    (hsub : W' ⊆ W) (hz : z ∈ W')
    (hne : connectedComponentIn W z ≠ connectedComponentIn W w) :
    connectedComponentIn W' z ≠ connectedComponentIn W' w := by
  intro heq
  have hw_mem : w ∈ connectedComponentIn W' z :=
    heq ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp
      (heq ▸ ⟨z, mem_connectedComponentIn hz⟩))
  have hcomp_sub : connectedComponentIn W' z ⊆ connectedComponentIn W z :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz) ((connectedComponentIn_subset W' z).trans hsub)
  exact hne (connectedComponentIn_eq (hcomp_sub hw_mem))

/-- **Domain shrinking.** If `γ` separates `z` and `w` inside `U`, and `z, w ∈ V ⊆ U`, then `γ`
separates `z` and `w` inside `V`. -/
theorem SeparatesIn.mono_set {x y z w : X} {γ : Path x y} {U V : Set X}
    (h : γ.SeparatesIn U z w) (hVU : V ⊆ U) (hz : z ∈ V) (hw : w ∈ V) :
    γ.SeparatesIn V z w := by
  have hz' : z ∈ V \ range γ := ⟨hz, (SeparatesIn.left_mem h).2⟩
  have hw' : w ∈ V \ range γ := ⟨hw, (SeparatesIn.right_mem h).2⟩
  exact (separatesIn_def γ V z w).mpr
    ⟨hz', hw', connectedComponentIn_ne_of_subset (sdiff_le_sdiff_right hVU) hz'
      (SeparatesIn.connectedComponentIn_ne h)⟩

/-- **Path-range monotonicity.** Enlarging the path trace from `γ₁` to `γ₂` (`range γ₁ ⊆ range γ₂`)
preserves separation of `z` and `w` in `U`, provided neither `z` nor `w` lies on `γ₂`. -/
theorem SeparatesIn.mono_range {x₁ y₁ x₂ y₂ z w : X} {γ₁ : Path x₁ y₁} {γ₂ : Path x₂ y₂}
    {U : Set X} (h : γ₁.SeparatesIn U z w) (hrange : range γ₁ ⊆ range γ₂)
    (hz : z ∉ range γ₂) (hw : w ∉ range γ₂) :
    γ₂.SeparatesIn U z w := by
  have hz' : z ∈ U \ range γ₂ := ⟨(SeparatesIn.left_mem h).1, hz⟩
  have hw' : w ∈ U \ range γ₂ := ⟨(SeparatesIn.right_mem h).1, hw⟩
  exact (separatesIn_def γ₂ U z w).mpr
    ⟨hz', hw', connectedComponentIn_ne_of_subset (sdiff_le_sdiff_left hrange) hz'
      (SeparatesIn.connectedComponentIn_ne h)⟩

/-- If `γ` separates `z` and `w` in `U` and `δ` avoids `z` and `w`, then `γ.trans δ` separates `z`
and `w` in `U`. -/
theorem SeparatesIn.trans_left {x y q z w : X} {γ : Path x y} {U : Set X}
    (h : γ.SeparatesIn U z w) (δ : Path y q) (hz : z ∉ range δ) (hw : w ∉ range δ) :
    (γ.trans δ).SeparatesIn U z w := by
  refine SeparatesIn.mono_range h (by rw [_root_.Path.trans_range]; exact subset_union_left) ?_ ?_
  · rw [_root_.Path.trans_range, mem_union, not_or]
    exact ⟨(SeparatesIn.left_mem h).2, hz⟩
  · rw [_root_.Path.trans_range, mem_union, not_or]
    exact ⟨(SeparatesIn.right_mem h).2, hw⟩

/-- If `δ` separates `z` and `w` in `U` and `γ` avoids `z` and `w`, then `γ.trans δ` separates `z`
and `w` in `U`. -/
theorem SeparatesIn.trans_right {x y q z w : X} {δ : Path y q} {U : Set X}
    (h : δ.SeparatesIn U z w) (γ : Path x y) (hz : z ∉ range γ) (hw : w ∉ range γ) :
    (γ.trans δ).SeparatesIn U z w := by
  refine SeparatesIn.mono_range h (by rw [_root_.Path.trans_range]; exact subset_union_right) ?_ ?_
  · rw [_root_.Path.trans_range, mem_union, not_or]
    exact ⟨hz, (SeparatesIn.left_mem h).2⟩
  · rw [_root_.Path.trans_range, mem_union, not_or]
    exact ⟨hw, (SeparatesIn.right_mem h).2⟩

/-- If an affine subpath `γ.subpath s t` separates `z` and `w` in `U` and `γ` avoids `z` and `w`,
then the full path `γ` separates `z` and `w` in `U`. -/
theorem SeparatesIn.of_subpath {x y z w : X} {γ : Path x y} {s t : I} {U : Set X}
    (h : (γ.subpath s t).SeparatesIn U z w) (hz : z ∉ range γ) (hw : w ∉ range γ) :
    γ.SeparatesIn U z w :=
  SeparatesIn.mono_range h (by rw [_root_.Path.range_subpath]; exact image_subset_range _ _) hz hw

end SeparatesInCalculus

/-! ### Path-intersection characterization of separation -/

section PathIntersection

variable {X : Type*} [TopologicalSpace X]

private lemma not_joinedIn_sdiff_iff_forall_inter (U : Set X) {x y : X} (γ : Path x y)
    (z w : X) :
    ¬ JoinedIn (U \ range γ) z w ↔
      ∀ δ : Path z w, range δ ⊆ U → (range δ ∩ range γ).Nonempty := by
  refine ⟨fun hnot δ hδU ↦ ?_, fun hall ⟨δ, hδ⟩ ↦ ?_⟩
  · by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    exact hnot ⟨δ, fun t ↦ ⟨hδU (mem_range_self t),
      fun ht ↦ eq_empty_iff_forall_notMem.mp h_empty (δ t) ⟨mem_range_self t, ht⟩⟩⟩
  · obtain ⟨_, ⟨s, rfl⟩, hpγ⟩ := hall δ (range_subset_iff.mpr fun t ↦ (hδ t).1)
    exact (hδ s).2 hpγ

/-- If `γ` separates `z` and `w` in `U`, then `z` and `w` cannot be joined by a path inside
`U \ Set.range γ`. -/
theorem SeparatesIn.not_joinedIn {x y z w : X} {γ : Path x y} {U : Set X}
    (h : γ.SeparatesIn U z w) :
    ¬ JoinedIn (U \ range γ) z w := by
  rintro ⟨δ, hδ⟩
  have hww : γ.SeparatesIn U w w :=
    SeparatesIn.congr_left_of_isPreconnected h (isPreconnected_range δ.continuous)
      (range_subset_iff.mpr hδ) δ.source_mem_range δ.target_mem_range
  exact not_separatesIn_self γ U w hww

/-- If `γ` separates `z` and `w` in `U`, then every path `δ : Path z w` contained in `U` intersects
`Set.range γ`. -/
theorem SeparatesIn.nonempty_range_inter {x y z w : X} {γ : Path x y} {U : Set X}
    (h : γ.SeparatesIn U z w) (δ : Path z w) (hδU : range δ ⊆ U) :
    (range δ ∩ range γ).Nonempty :=
  (not_joinedIn_sdiff_iff_forall_inter U γ z w).mp (SeparatesIn.not_joinedIn h) δ hδU

/-- In an open subset `U` of a locally path-connected Hausdorff space, `γ` separates `z` and `w` in
`U` if and only if `z, w ∈ U \ Set.range γ` and `z, w` are not joined by a path in
`U \ Set.range γ`. -/
theorem separatesIn_iff_not_joinedIn [LocallyPathConnectedSpace X] [T2Space X]
    {x y z w : X} (γ : Path x y) {U : Set X} (hU : IsOpen U) :
    γ.SeparatesIn U z w ↔
      z ∈ U \ range γ ∧ w ∈ U \ range γ ∧ ¬ JoinedIn (U \ range γ) z w := by
  constructor
  · exact fun h ↦
      ⟨SeparatesIn.left_mem h, SeparatesIn.right_mem h, SeparatesIn.not_joinedIn h⟩
  · rintro ⟨hz, hw, hnot⟩
    refine (separatesIn_def γ U z w).mpr ⟨hz, hw, fun heq ↦ hnot ?_⟩
    have hW : IsOpen (U \ range γ) := hU.sdiff (isCompact_range γ.continuous).isClosed
    have : LocallyPathConnectedSpace ↥(U \ range γ) := hW.locallyPathConnectedSpace
    rw [connectedComponentIn_eq_image hz, connectedComponentIn_eq_image hw,
      Subtype.val_injective.image_injective.eq_iff, connectedComponent_eq_iff_joined,
      ← joinedIn_iff_joined hz hw] at heq
    exact heq

/-- **Path-intersection characterization of separation.** In an open subset `U` of a locally
path-connected Hausdorff space, `γ` separates `z` and `w` in `U` if and only if
`z, w ∈ U \ Set.range γ` and every path `δ : Path z w` inside `U` meets `Set.range γ`. -/
theorem separatesIn_iff_forall_path_inter [LocallyPathConnectedSpace X] [T2Space X]
    {x y z w : X} (γ : Path x y) {U : Set X} (hU : IsOpen U) :
    γ.SeparatesIn U z w ↔
      z ∈ U \ range γ ∧ w ∈ U \ range γ ∧
        ∀ δ : Path z w, range δ ⊆ U → (range δ ∩ range γ).Nonempty := by
  rw [separatesIn_iff_not_joinedIn γ hU, not_joinedIn_sdiff_iff_forall_inter U γ z w]

end PathIntersection

/-! ### Path-connectedness of punctured closed loops -/

section PuncturedLoop

variable {X : Type*} [TopologicalSpace X]

private lemma isPathConnected_Ioo_unitInterval : IsPathConnected (Ioo (0 : I) 1) := by
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, image_subtype_val_Ioo,
    Icc.coe_zero, Icc.coe_one]
  exact (convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩

/-- Any parameter `t : I` visited uniquely by a closed loop `γ : Path x x` lies strictly in the
open interval `(0, 1)`. -/
theorem mem_Ioo_of_loop_unique {x : X} (γ : Path x x) {t : I}
    (hγt : ∀ s, γ s = γ t → s = t) :
    t ∈ Ioo (0 : I) 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact zero_ne_one (hγt 1 (by rw [γ.source, γ.target])).symm
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact zero_ne_one (hγt 0 (by rw [γ.source, γ.target]))
  exact ⟨lt_of_le_of_ne t.2.1 ht0.symm, lt_of_le_of_ne t.2.2 ht1⟩

private noncomputable def recenterLoop {x : X} (γ : Path x x) (t : I) : Path (γ t) (γ t) :=
  (γ.subpath t 1).trans ((γ.subpath 0 t).cast (γ.target.trans γ.source.symm) rfl)

private lemma range_sdiff_singleton_eq_recenterLoop_image {x : X} (γ : Path x x) {t : I}
    (hγt : ∀ s, γ s = γ t → s = t) :
    range γ \ {γ t} = (recenterLoop γ t) '' Ioo (0 : I) 1 := by
  have ht : t ∈ Ioo (0 : I) 1 := mem_Ioo_of_loop_unique γ hγt
  have ht0 : (0 : ℝ) < (t : ℝ) := Subtype.mk_lt_mk.mp ht.1
  have ht1 : (t : ℝ) < 1 := Subtype.mk_lt_mk.mp ht.2
  have h10 : γ 1 = γ 0 := γ.target.trans γ.source.symm
  ext z
  constructor
  · -- Step 1: Every point `γ s ≠ γ t` is attained on `(0, 1)` by the recentered loop.
    rintro ⟨⟨s, rfl⟩, hne⟩
    have hst : s ≠ t := fun h ↦ hne (congrArg γ h)
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · by_cases hs0 : s = 0
      · refine ⟨⟨1 / 2, by norm_num⟩,
          ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, ?_⟩
        have hβ : recenterLoop γ t ⟨1 / 2, by norm_num⟩ = γ.subpath t 1 1 :=
          _root_.Path.trans_apply_of_eq_two_mul _ _ 1 (by norm_num)
        rw [hβ, _root_.Path.target, hs0, h10]
      · have hs_pos : (0 : ℝ) < (s : ℝ) :=
          lt_of_le_of_ne s.2.1 (fun h ↦ hs0 (Subtype.ext h.symm))
        have hs_lt : (s : ℝ) < (t : ℝ) := Subtype.mk_lt_mk.mp hlt
        let r : ℝ := (1 + (s : ℝ) / (t : ℝ)) / 2
        have hr_gt : 1 / 2 < r := by
          dsimp only [r]
          linarith [div_pos hs_pos ht0]
        have hr_lt : r < 1 := by
          dsimp only [r]
          linarith [(div_lt_one ht0).mpr hs_lt]
        let u : I := ⟨r, by linarith, hr_lt.le⟩
        have hu : u ∈ Ioo (0 : I) 1 :=
          ⟨Subtype.mk_lt_mk.mpr (by linarith), Subtype.mk_lt_mk.mpr hr_lt⟩
        let v : I := ⟨(s : ℝ) / (t : ℝ), (div_pos hs_pos ht0).le,
          ((div_lt_one ht0).mpr hs_lt).le⟩
        refine ⟨u, hu, ?_⟩
        have hβ : recenterLoop γ t u = (γ.subpath 0 t) v := by
          simpa only [recenterLoop, _root_.Path.cast_coe] using
            _root_.Path.trans_apply_of_eq_two_mul_sub_one (γ.subpath t 1)
              ((γ.subpath 0 t).cast h10 rfl) v
              (show (v : ℝ) = 2 * (u : ℝ) - 1 by simp only [u, v, r]; ring)
        rw [hβ, _root_.Path.coe_subpath, comp_apply]
        refine congrArg γ (Subtype.ext ?_)
        simp only [Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add, v]
        exact div_mul_cancel₀ (s : ℝ) ht0.ne'
    · have hs_gt : (t : ℝ) < (s : ℝ) := Subtype.mk_lt_mk.mp hgt
      let r : ℝ := ((s : ℝ) - (t : ℝ)) / (2 * (1 - (t : ℝ)))
      have hden : 0 < 2 * (1 - (t : ℝ)) := by linarith
      have hr_pos : 0 < r := div_pos (by linarith) hden
      have hr_le : r ≤ 1 / 2 := by
        dsimp only [r]
        rw [div_le_iff₀ hden]
        linarith [s.2.2]
      let u : I := ⟨r, hr_pos.le, by linarith⟩
      have hu : u ∈ Ioo (0 : I) 1 :=
        ⟨Subtype.mk_lt_mk.mpr hr_pos, Subtype.mk_lt_mk.mpr (by linarith)⟩
      let v : I := ⟨2 * r, by linarith, by linarith⟩
      refine ⟨u, hu, ?_⟩
      have hβ : recenterLoop γ t u = γ.subpath t 1 v :=
        _root_.Path.trans_apply_of_eq_two_mul _ _ v (by simp only [u, v])
      rw [hβ, _root_.Path.coe_subpath, comp_apply]
      refine congrArg γ (Subtype.ext ?_)
      simp only [Icc.coe_convexComb, Icc.coe_one, mul_one, v, r]
      have h1t : 1 - (t : ℝ) ≠ 0 := by linarith
      field_simp [h1t]
      ring
  · -- Step 2: Every parameter `u ∈ (0, 1)` maps to a point in `range γ \ {γ t}`.
    rintro ⟨u, hu, rfl⟩
    have hu0 : (0 : ℝ) < (u : ℝ) := Subtype.mk_lt_mk.mp hu.1
    have hu1 : (u : ℝ) < 1 := Subtype.mk_lt_mk.mp hu.2
    simp only [recenterLoop, _root_.Path.trans_apply, _root_.Path.cast_coe,
      _root_.Path.coe_subpath, comp_apply]
    split_ifs with hle
    · refine ⟨mem_range_self _, fun heq ↦ ?_⟩
      have hpar := congrArg Subtype.val (hγt _ heq)
      simp only [Icc.coe_convexComb, Icc.coe_one, mul_one] at hpar
      nlinarith
    · refine ⟨mem_range_self _, fun heq ↦ ?_⟩
      have hpar := congrArg Subtype.val (hγt _ heq)
      simp only [Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add] at hpar
      nlinarith

/-- Puncturing the range of a closed loop `γ : Path x x` at a uniquely visited parameter `t`
produces a path-connected subset of `X`. -/
theorem isPathConnected_range_sdiff_singleton_of_loop {x : X} (γ : Path x x) {t : I}
    (hγt : ∀ s, γ s = γ t → s = t) :
    IsPathConnected (range γ \ {γ t}) := by
  rw [range_sdiff_singleton_eq_recenterLoop_image γ hγt]
  exact isPathConnected_Ioo_unitInterval.image (recenterLoop γ t).continuous

/-- Every closed loop whose only parameter repetitions are equal parameters or `{0, 1}` is
automatically nonconstant, attaining a point distinct from its basepoint `x`. -/
theorem exists_mem_range_ne_of_simple_loop {x : X} (γ : Path x x)
    (hγ : ∀ ⦃s t : I⦄, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    ∃ p ∈ range γ, p ≠ x := by
  let m : I := ⟨1 / 2, by norm_num⟩
  refine ⟨γ m, mem_range_self m, fun hmx ↦ ?_⟩
  rcases hγ (hmx.trans γ.source.symm) with hm0 | ⟨hm0, _⟩ | ⟨hm1, _⟩
  · have h := congrArg Subtype.val hm0
    norm_num [m] at h
  · have h := congrArg Subtype.val hm0
    norm_num [m] at h
  · have h := congrArg Subtype.val hm1
    norm_num [m] at h

/-- **Puncturing a simple closed loop preserves path-connectedness.** If `γ : Path x x` repeats
values only at `{0, 1}`, then for every `z ∈ Set.range γ`, the punctured trace `Set.range γ \ {z}`
is path-connected. -/
theorem isPathConnected_range_sdiff_singleton_of_simple_loop {x : X} (γ : Path x x)
    (hγ : ∀ ⦃s t : I⦄, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    {z : X} (hz : z ∈ range γ) :
    IsPathConnected (range γ \ {z}) := by
  have hbase : IsPathConnected (range γ \ {x}) := by
    have hset : range γ \ {x} = γ '' Ioo (0 : I) 1 := by
      ext p
      constructor
      · rintro ⟨⟨s, rfl⟩, hne⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.2 with rfl | rfl | hs
        · exact (hne γ.source).elim
        · exact (hne γ.target).elim
        · exact ⟨s, hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨mem_range_self s, fun hsx ↦ ?_⟩
        rcases hγ (hsx.trans γ.source.symm) with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact lt_irrefl (0 : I) hs.1
        · exact lt_irrefl (0 : I) hs.1
        · exact lt_irrefl (1 : I) hs.2
    rw [hset]
    exact isPathConnected_Ioo_unitInterval.image γ.continuous
  obtain ⟨t, rfl⟩ := hz
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
  · rwa [γ.source]
  · rwa [γ.target]
  · refine isPathConnected_range_sdiff_singleton_of_loop γ fun s hst ↦ ?_
    rcases hγ hst with h | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact h
    · exact (lt_irrefl (1 : I) ht.2).elim
    · exact (lt_irrefl (0 : I) ht.1).elim

end PuncturedLoop

/-! ### Topological crosscuts of general domains -/

section Crosscut

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A path `γ : Path x y` is a **topological crosscut** of `U ⊆ X` when `γ` is injective, both
endpoints `x` and `y` belong to `frontier U`, and `γ` maps the open interval `(0, 1)` into `U`. -/
def IsCrosscutOf {x y : X} (γ : Path x y) (U : Set X) : Prop :=
  Injective γ ∧ x ∈ frontier U ∧ y ∈ frontier U ∧ MapsTo γ (Ioo (0 : I) 1) U

/-- Explicit-argument unfolding of `PaperLib.Path.IsCrosscutOf` (cf. `isCrosscutOf_iff`). -/
theorem isCrosscutOf_def {x y : X} (γ : Path x y) (U : Set X) :
    IsCrosscutOf γ U ↔
      Injective γ ∧ x ∈ frontier U ∧ y ∈ frontier U ∧ MapsTo γ (Ioo (0 : I) 1) U :=
  Iff.rfl

/-- Characterization of `PaperLib.Path.IsCrosscutOf` by injectivity, frontier endpoints, and
interior mapping into `U`. -/
@[grind =]
theorem isCrosscutOf_iff {x y : X} {γ : Path x y} {U : Set X} :
    IsCrosscutOf γ U ↔
      Injective γ ∧ x ∈ frontier U ∧ y ∈ frontier U ∧ MapsTo γ (Ioo (0 : I) 1) U :=
  Iff.rfl

/-- A crosscut has an injective parametrization. -/
theorem IsCrosscutOf.injective {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) : Injective γ :=
  hγ.1

/-- The source endpoint of a crosscut belongs to `frontier U`. -/
theorem IsCrosscutOf.source_mem_frontier {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) : x ∈ frontier U :=
  hγ.2.1

/-- The target endpoint of a crosscut belongs to `frontier U`. -/
theorem IsCrosscutOf.target_mem_frontier {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) : y ∈ frontier U :=
  hγ.2.2.1

/-- A crosscut maps the open unit interval `(0, 1)` into `U`. -/
theorem IsCrosscutOf.mapsTo_interior {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) : MapsTo γ (Ioo (0 : I) 1) U :=
  hγ.2.2.2

/-- The endpoints of a crosscut are distinct. -/
theorem IsCrosscutOf.source_ne_target {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) : x ≠ y := by
  rintro rfl
  exact zero_ne_one (hγ.injective (γ.source.trans γ.target.symm))

/-- A constant path is never a crosscut of any subset. -/
theorem not_isCrosscutOf_refl (x : X) (U : Set X) : ¬ IsCrosscutOf (_root_.Path.refl x) U :=
  fun h ↦ h.source_ne_target rfl

/-- Every point on a crosscut of `U` lies in `closure U`. -/
theorem IsCrosscutOf.range_subset_closure {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) : range γ ⊆ closure U := by
  rintro _ ⟨t, rfl⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
  · rw [γ.source]
    exact frontier_subset_closure hγ.source_mem_frontier
  · rw [γ.target]
    exact frontier_subset_closure hγ.target_mem_frontier
  · exact subset_closure (hγ.mapsTo_interior ht)

/-- The intersection `Set.range γ ∩ U` of a crosscut with its domain is connected. -/
theorem IsCrosscutOf.isConnected_range_inter {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) : IsConnected (range γ ∩ U) := by
  refine ((isConnected_Ioo (zero_lt_one' I)).image γ γ.continuous.continuousOn).subset_closure
    (image_subset_iff.mpr fun t ht ↦ ⟨mem_range_self t, hγ.mapsTo_interior ht⟩) ?_
  have hcl : closure (Ioo (0 : I) 1) = univ := by
    rw [closure_Ioo (zero_ne_one' I), unitInterval.univ_eq_Icc]
  rw [← image_univ, ← hcl]
  exact inter_subset_left.trans (image_closure_subset_closure_image γ.continuous)

/-- For an open set `U`, a crosscut `γ` of `U` meets `frontier U` exclusively at `{x, y}`. -/
theorem IsCrosscutOf.range_inter_frontier {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) (hU : IsOpen U) :
    range γ ∩ frontier U = {x, y} := by
  ext z
  constructor
  · rintro ⟨⟨t, rfl⟩, htfr⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
    · exact Or.inl γ.source
    · exact Or.inr γ.target
    · exact ((hU.frontier_eq.subset htfr).2 (hγ.mapsTo_interior ht)).elim
  · rintro (rfl | rfl)
    · exact ⟨γ.source_mem_range, hγ.source_mem_frontier⟩
    · exact ⟨γ.target_mem_range, hγ.target_mem_frontier⟩

/-- For an open set `U`, the trace of a crosscut inside `U` equals `γ '' (0, 1)`. -/
theorem IsCrosscutOf.range_inter_eq_image_Ioo {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) (hU : IsOpen U) :
    range γ ∩ U = γ '' Ioo (0 : I) 1 := by
  ext z
  constructor
  · rintro ⟨⟨t, rfl⟩, htU⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
    · rw [γ.source] at htU
      exact ((hU.frontier_eq.subset hγ.source_mem_frontier).2 htU).elim
    · rw [γ.target] at htU
      exact ((hU.frontier_eq.subset hγ.target_mem_frontier).2 htU).elim
    · exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mem_range_self t, hγ.mapsTo_interior ht⟩

/-- Reversing a crosscut of `U` yields a crosscut of `U`. -/
theorem IsCrosscutOf.symm {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) : IsCrosscutOf γ.symm U := by
  rw [isCrosscutOf_def]
  refine ⟨fun s t hst ↦ unitInterval.symm_bijective.injective (hγ.injective hst),
    hγ.target_mem_frontier, hγ.source_mem_frontier, fun t ht ↦ ?_⟩
  rw [_root_.Path.symm_apply]
  exact hγ.mapsTo_interior
    ⟨by simpa using unitInterval.strictAnti_symm ht.2,
      by simpa using unitInterval.strictAnti_symm ht.1⟩

/-- Reversing orientation preserves and reflects `PaperLib.Path.IsCrosscutOf`. -/
@[simp, grind =]
theorem isCrosscutOf_symm {x y : X} {γ : Path x y} {U : Set X} :
    IsCrosscutOf γ.symm U ↔ IsCrosscutOf γ U :=
  ⟨fun h ↦ by simpa only [_root_.Path.symm_symm] using h.symm, IsCrosscutOf.symm⟩

/-- Endpoint casting preserves and reflects `PaperLib.Path.IsCrosscutOf`. -/
@[simp, grind =]
theorem isCrosscutOf_cast {x y x' y' : X} (γ : Path x y) (hx : x' = x) (hy : y' = y) (U : Set X) :
    IsCrosscutOf (γ.cast hx hy) U ↔ IsCrosscutOf γ U := by
  subst hx hy
  rfl

/-- Strictly increasing endpoint-fixing reparametrizations preserve
`PaperLib.Path.IsCrosscutOf`. -/
theorem IsCrosscutOf.reparam_of_strictMono {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) {φ : I → I} (hφ : Continuous φ) (hφ_mono : StrictMono φ)
    (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1) :
    IsCrosscutOf (γ.reparam φ hφ hφ₀ hφ₁) U := by
  rw [isCrosscutOf_def, _root_.Path.coe_reparam]
  refine ⟨hγ.injective.comp hφ_mono.injective, hγ.source_mem_frontier, hγ.target_mem_frontier,
    fun t ht ↦ hγ.mapsTo_interior ⟨hφ₀ ▸ hφ_mono ht.1, hφ₁ ▸ hφ_mono ht.2⟩⟩

/-- Ambient homeomorphisms preserve and reflect `PaperLib.Path.IsCrosscutOf`. -/
theorem isCrosscutOf_map_homeomorph {x y : X} (γ : Path x y) (U : Set X) (e : X ≃ₜ Y) :
    IsCrosscutOf (γ.map e.continuous) (e '' U) ↔ IsCrosscutOf γ U := by
  rw [isCrosscutOf_def, isCrosscutOf_def, _root_.Path.map_coe, e.injective.of_comp_iff,
    ← e.image_frontier, e.injective.mem_set_image, e.injective.mem_set_image]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [MapsTo, comp_apply, e.injective.mem_set_image]

/-- Forward transport of a crosscut along an ambient homeomorphism. -/
theorem IsCrosscutOf.map_homeomorph {x y : X} {γ : Path x y} {U : Set X}
    (hγ : IsCrosscutOf γ U) (e : X ≃ₜ Y) :
    IsCrosscutOf (γ.map e.continuous) (e '' U) :=
  (isCrosscutOf_map_homeomorph γ U e).mpr hγ

/-- **Crosscut transport along maps continuous and injective on `closure U`.** For an open domain
`U ⊆ X`, any map `f : X → Y` continuous and injective on `closure U` sends a crosscut `γ` of `U`
to a crosscut of `f '' U`. -/
theorem IsCrosscutOf.map' {x y : X} {γ : Path x y} {U : Set X} {f : X → Y}
    (hγ : IsCrosscutOf γ U) (hUo : IsOpen U)
    (hfc : ContinuousOn f (closure U)) (hfi : InjOn f (closure U)) :
    IsCrosscutOf (γ.map' (hfc.mono hγ.range_subset_closure)) (f '' U) := by
  have hfr {z : X} (hz : z ∈ frontier U) : f z ∈ frontier (f '' U) := by
    rw [frontier, mem_sdiff]
    refine ⟨hfc.image_closure (mem_image_of_mem f (frontier_subset_closure hz)), fun hzi ↦ ?_⟩
    obtain ⟨w, hw, hwz⟩ := interior_subset hzi
    rw [hUo.frontier_eq] at hz
    exact hz.2 (hfi (subset_closure hw) hz.1 hwz ▸ hw)
  have hγU (t : I) : γ t ∈ closure U := hγ.range_subset_closure (mem_range_self t)
  rw [isCrosscutOf_def, _root_.Path.map'_coe]
  exact ⟨fun s t hst ↦ hγ.injective (hfi (hγU s) (hγU t) hst), hfr hγ.source_mem_frontier,
    hfr hγ.target_mem_frontier, fun t ht ↦ mem_image_of_mem f (hγ.mapsTo_interior ht)⟩

end Crosscut

/-! ### Euclidean separation and crosscut witnesses in dimensions one and two -/

section EuclideanWitnesses

/-- On `ℝ`, the constant path at `0` separates `-1` and `1` inside `Set.univ`. -/
theorem separatesIn_refl_zero_real :
    (_root_.Path.refl (0 : ℝ)).SeparatesIn univ (-1) 1 := by
  rw [separatesIn_def, _root_.Path.refl_range]
  refine ⟨⟨trivial, by norm_num⟩, ⟨trivial, by norm_num⟩, fun heq ↦ ?_⟩
  have hneg : (-1 : ℝ) ∈ connectedComponentIn (univ \ {(0 : ℝ)}) (-1) :=
    mem_connectedComponentIn ⟨trivial, by norm_num⟩
  have hpos : (1 : ℝ) ∈ connectedComponentIn (univ \ {(0 : ℝ)}) (-1) :=
    heq ▸ mem_connectedComponentIn ⟨trivial, by norm_num⟩
  have hord : OrdConnected (connectedComponentIn (univ \ {(0 : ℝ)}) (-1)) :=
    isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
  have h0 : (0 : ℝ) ∈ connectedComponentIn (univ \ {(0 : ℝ)}) (-1) :=
    hord.out hneg hpos ⟨by norm_num, by norm_num⟩
  exact (connectedComponentIn_subset (univ \ {(0 : ℝ)}) (-1) h0).2 rfl

/-- Puncturing the Euclidean plane `ℝ × ℝ` at any point `p₀` leaves a preconnected set. -/
theorem isPreconnected_univ_sdiff_singleton_prod (p₀ : ℝ × ℝ) :
    IsPreconnected (univ \ {p₀}) := by
  rcases p₀ with ⟨a, b⟩
  have h1 : IsPreconnected (Iio a ×ˢ (univ : Set ℝ)) := isPreconnected_Iio.prod isPreconnected_univ
  have h2 : IsPreconnected (Ioi a ×ˢ (univ : Set ℝ)) := isPreconnected_Ioi.prod isPreconnected_univ
  have h3 : IsPreconnected ((univ : Set ℝ) ×ˢ Iio b) := isPreconnected_univ.prod isPreconnected_Iio
  have h4 : IsPreconnected ((univ : Set ℝ) ×ˢ Ioi b) := isPreconnected_univ.prod isPreconnected_Ioi
  have h13 : IsPreconnected (Iio a ×ˢ univ ∪ univ ×ˢ Iio b) :=
    h1.union (a - 1, b - 1) ⟨show a - 1 < a by linarith, trivial⟩
      ⟨trivial, show b - 1 < b by linarith⟩ h3
  have h132 : IsPreconnected ((Iio a ×ˢ univ ∪ univ ×ˢ Iio b) ∪ Ioi a ×ˢ univ) :=
    h13.union (a + 1, b - 1) (Or.inr ⟨trivial, show b - 1 < b by linarith⟩)
      ⟨show a < a + 1 by linarith, trivial⟩ h2
  have h1324 :
      IsPreconnected (((Iio a ×ˢ univ ∪ univ ×ˢ Iio b) ∪ Ioi a ×ˢ univ) ∪ univ ×ˢ Ioi b) :=
    h132.union (a - 1, b + 1) (Or.inl (Or.inl ⟨show a - 1 < a by linarith, trivial⟩))
      ⟨trivial, show b < b + 1 by linarith⟩ h4
  have hset : univ \ {(a, b)} =
      ((Iio a ×ˢ univ ∪ univ ×ˢ Iio b) ∪ Ioi a ×ˢ univ) ∪ univ ×ˢ Ioi b := by
    ext ⟨x, y⟩
    simp only [mem_sdiff, mem_univ, true_and, mem_singleton_iff, Prod.mk.injEq,
      not_and_or, mem_union, mem_prod, mem_Iio, mem_Ioi, and_true]
    constructor
    · rintro (hne | hne)
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (Or.inl (Or.inl hlt))
        · exact Or.inl (Or.inr hgt)
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (Or.inl (Or.inr hlt))
        · exact Or.inr hgt
    · rintro (((hlt | hlt) | hgt) | hgt)
      · exact Or.inl hlt.ne
      · exact Or.inr hlt.ne
      · exact Or.inl hgt.ne'
      · exact Or.inr hgt.ne'
  exact hset ▸ h1324

/-- In contrast to dimension one, no constant path `Path.refl p₀` separates any pair of points
`z, w ∈ ℝ × ℝ`. -/
theorem not_separatesIn_refl_prod (p₀ z w : ℝ × ℝ) :
    ¬ (_root_.Path.refl p₀).SeparatesIn univ z w := by
  intro hsep
  have hex : ∃ z w, (_root_.Path.refl p₀).SeparatesIn univ z w := ⟨z, w, hsep⟩
  rw [exists_separatesIn_iff_not_isPreconnected, _root_.Path.refl_range] at hex
  exact hex (isPreconnected_univ_sdiff_singleton_prod p₀)

/-- The vertical segment `t ↦ (0, 2t - 1)` in `ℝ × ℝ` from `(0, -1)` to `(0, 1)`. -/
def verticalSquareCrosscut : Path ((0 : ℝ), (-1 : ℝ)) (0, 1) where
  toFun t := (0, 2 * (t : ℝ) - 1)
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

/-- Pointwise evaluation of `PaperLib.Path.verticalSquareCrosscut` at `t : I`. -/
@[grind =]
theorem verticalSquareCrosscut_apply (t : I) :
    verticalSquareCrosscut t = ((0 : ℝ), 2 * (t : ℝ) - 1) := by
  rfl

/-- The vertical segment `PaperLib.Path.verticalSquareCrosscut` is a topological crosscut of the
open square `(-1, 1) × (-1, 1)` in `ℝ × ℝ`. -/
theorem isCrosscutOf_verticalSquareCrosscut :
    IsCrosscutOf verticalSquareCrosscut (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
  let U : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU_cl : closure U = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rw [closure_prod_eq, closure_Ioo (by norm_num)]
  have hU_fr : frontier U = (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) \ U := by
    rw [hU_open.frontier_eq, hU_cl]
  rw [isCrosscutOf_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hst
    have hval : 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 := congrArg Prod.snd hst
    exact Subtype.ext (by linarith)
  · rw [hU_fr]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      fun h ↦ lt_irrefl (-1 : ℝ) h.2.1⟩
  · rw [hU_fr]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      fun h ↦ lt_irrefl (1 : ℝ) h.2.2⟩
  · intro t ht
    have ht0 : (0 : ℝ) < (t : ℝ) := Subtype.mk_lt_mk.mp ht.1
    have ht1 : (t : ℝ) < 1 := Subtype.mk_lt_mk.mp ht.2
    rw [verticalSquareCrosscut_apply]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩

/-- The vertical crosscut `PaperLib.Path.verticalSquareCrosscut` separates `(-1/2, 0)` and
`(1/2, 0)` inside the open square `(-1, 1) × (-1, 1)`. -/
theorem separatesIn_verticalSquareCrosscut :
    verticalSquareCrosscut.SeparatesIn (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
      (-1 / 2, 0) (1 / 2, 0) := by
  let U : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hcut {x : ℝ} (hx0 : x ≠ 0) (hx1 : -1 < x) (hx2 : x < 1) :
      (x, (0 : ℝ)) ∈ U \ range verticalSquareCrosscut := by
    refine ⟨⟨⟨hx1, hx2⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    rintro ⟨t, ht⟩
    have h1 := congrArg Prod.fst ht
    rw [verticalSquareCrosscut_apply] at h1
    exact hx0 h1.symm
  have hz : ((-1 / 2 : ℝ), (0 : ℝ)) ∈ U \ range verticalSquareCrosscut :=
    hcut (by norm_num) (by norm_num) (by norm_num)
  have hw : ((1 / 2 : ℝ), (0 : ℝ)) ∈ U \ range verticalSquareCrosscut :=
    hcut (by norm_num) (by norm_num) (by norm_num)
  refine (separatesIn_def verticalSquareCrosscut U (-1 / 2, 0) (1 / 2, 0)).mpr
    ⟨hz, hw, fun heq ↦ ?_⟩
  have hzC : ((-1 / 2 : ℝ), (0 : ℝ)) ∈
      connectedComponentIn (U \ range verticalSquareCrosscut) (-1 / 2, 0) :=
    mem_connectedComponentIn hz
  have hwC : ((1 / 2 : ℝ), (0 : ℝ)) ∈
      connectedComponentIn (U \ range verticalSquareCrosscut) (-1 / 2, 0) :=
    heq ▸ mem_connectedComponentIn hw
  have hord : OrdConnected
      (Prod.fst '' connectedComponentIn (U \ range verticalSquareCrosscut) (-1 / 2, 0)) :=
    isPreconnected_iff_ordConnected.mp
      (isPreconnected_connectedComponentIn.image Prod.fst continuous_fst.continuousOn)
  have h0_mem : (0 : ℝ) ∈
      Prod.fst '' connectedComponentIn (U \ range verticalSquareCrosscut) (-1 / 2, 0) :=
    hord.out (mem_image_of_mem Prod.fst hzC) (mem_image_of_mem Prod.fst hwC)
      ⟨by norm_num, by norm_num⟩
  rcases h0_mem with ⟨⟨px, py⟩, hpC, hpx⟩
  dsimp only at hpx
  subst hpx
  have hp_cut : ((0 : ℝ), py) ∈ U \ range verticalSquareCrosscut :=
    connectedComponentIn_subset (U \ range verticalSquareCrosscut) (-1 / 2, 0) hpC
  have hpy : py ∈ Ioo (-1 : ℝ) 1 := hp_cut.1.2
  refine hp_cut.2 ⟨⟨(py + 1) / 2, by linarith [hpy.1], by linarith [hpy.2]⟩, ?_⟩
  simp only [verticalSquareCrosscut_apply, Prod.mk.injEq, true_and]
  ring

end EuclideanWitnesses

end PaperLib.Path

end
