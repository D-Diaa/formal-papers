module

public import PaperLib.Topology.Homeomorph.OpenPartialHomeomorph.PartialBijection

import PaperLib.Logic.Equiv.PartialEquiv

/-!
# Transition Cocycles, Atlas Image Decompositions, and Open-Cover Chart Gluing

This module extends `TauCeti.Topology.OpenPartialHomeomorph.Composition`,
`PaperLib.Logic.Equiv.PartialEquiv`, and
`PaperLib.Topology.Homeomorph.OpenPartialHomeomorph.PartialBijection` in three directions:

1. **Preimage and target-image transport**: equational formulas for inverse images of
   target-restricted sets under `(e.trans e').symm` and source-restricted preimages under
   compositions `e.trans e'` and open restrictions `e.restrOpen u hu` and `e.restr u`.
2. **Triple chart-transition cocycle and atlas image decomposition**: for charts `e₁`, `e₂`, `e₃`
   on a common domain `X`, exact formulas for the source of the composite coordinate transition
   `(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)`, equality of restricting `e₁.symm.trans e₃` to the
   open image `e₁ '' (e₁.source ∩ e₂.source)` and to the preimage `e₁.symm ⁻¹' e₂.source`,
   source-equivalence cocycle laws, the overlap-inclusion criterion
   `e₁.source ∩ e₃.source ⊆ e₂.source`, a sharpness counterexample on `ℝ`, and indexed atlas image
   decompositions across open chart families.
3. **Open-cover gluing of pairwise compatible families**: the compatibility predicate
   `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily` requiring agreement of forward maps on source
   overlaps and of inverse maps on target overlaps, unconditional
   open-partial-homeomorphism-relation
   gluing of the relational graphs `⋃ i, graph (e i)`
   (`PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.isOpenPartialHomeomorphRel_iUnion_graph`),
   the glued bundled open partial homeomorphism
   `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glue` (under `IsEmpty X ↔ IsEmpty Y`) and
   `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glueOfNonempty` (unconditional for
   `[Nonempty ι]`) with source `⋃ i, (e i).source`, target `⋃ i, (e i).target`, relational graph
   `⋃ i, graph (e i)`, open-restriction source-equivalences, uniqueness up to `≈`, and nontrivial
   positive and negative witnesses on `ℝ` demonstrating both overlapping-interval gluing and the
   necessity of target-overlap inverse compatibility even when sources are pairwise disjoint.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.OpenPartialHomeomorph.symm_image_trans_target_inter`,
  `PaperLib.OpenPartialHomeomorph.source_inter_trans_preimage`,
  `PaperLib.OpenPartialHomeomorph.source_inter_restrOpen_preimage`,
  `PaperLib.OpenPartialHomeomorph.source_inter_restr_preimage`: target-image and source-preimage
  transport for compositions and open restrictions.
* `PaperLib.OpenPartialHomeomorph.symm_trans_trans_symm_trans_source`,
  `PaperLib.OpenPartialHomeomorph.restr_symm_trans_image_source_inter_eq_restrOpen`,
  `PaperLib.OpenPartialHomeomorph.restr_symm_trans_image_source_inter_eq`,
  `PaperLib.OpenPartialHomeomorph.symm_trans_trans_symm_trans_eqOnSource_preimage`,
  `PaperLib.OpenPartialHomeomorph.symm_trans_trans_symm_trans_eqOnSource_restrOpen`,
  `PaperLib.OpenPartialHomeomorph.symm_trans_trans_symm_trans_eqOnSource_image`,
  `PaperLib.OpenPartialHomeomorph.symm_trans_trans_symm_trans_eqOnSource_of_inter_subset`,
  `PaperLib.OpenPartialHomeomorph.not_eqOnSource_triple_ofSet_real`: triple chart-transition cocycle
  identities, overlap criterion, and sharpness witness on `ℝ`.
* `PaperLib.OpenPartialHomeomorph.image_inter_iUnion_source_eq_iUnion_comp_symm_image`,
  `PaperLib.OpenPartialHomeomorph.image_eq_iUnion_comp_symm_image`: decomposition of `f '' s` across
  an indexed family of open partial homeomorphisms.
* `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily`,
  `PaperLib.OpenPartialHomeomorph.isCompatibleFamily_iff`,
  `PaperLib.OpenPartialHomeomorph.isCompatibleFamily_of_disjoint_sources_targets`,
  `PaperLib.OpenPartialHomeomorph.isEmpty_iff_isEmpty_of_nonempty`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.symm`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.comp_reindex`: pairwise chart-family
  compatibility and its symmetry, reindexing, and disjointness properties.
* `PaperLib.OpenPartialHomeomorph.iUnion_graph_dom`,
  `PaperLib.OpenPartialHomeomorph.iUnion_graph_cod`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.isOpenPartialHomeomorphRel_iUnion_graph`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glue`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glueOfNonempty`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glue_source`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glueOfNonempty_source`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glue_target`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glueOfNonempty_target`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glue_apply_of_mem`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glueOfNonempty_apply_of_mem`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glue_symm_apply_of_mem`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glueOfNonempty_symm_apply_of_mem`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.graph_glue`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.graph_glueOfNonempty`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glue_restrOpen_source_eqOnSource`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glueOfNonempty_restrOpen_source_eqOnSource`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glue_symm_eqOnSource`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.eqOnSource_glue_iff`,
  `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.eqOnSource_glueOfNonempty_iff`:
  relational-graph union and open-cover gluing of compatible families of open partial
  homeomorphisms and uniqueness up to source equivalence.
* `PaperLib.OpenPartialHomeomorph.negOverlappingRealFamily`,
  `PaperLib.OpenPartialHomeomorph.isCompatibleFamily_negOverlappingRealFamily`,
  `PaperLib.OpenPartialHomeomorph.glueOfNonempty_negOverlappingRealFamily_source`,
  `PaperLib.OpenPartialHomeomorph.glueOfNonempty_negOverlappingRealFamily_target`,
  `PaperLib.OpenPartialHomeomorph.glueOfNonempty_negOverlappingRealFamily_apply`,
  `PaperLib.OpenPartialHomeomorph.shiftOverlapRealFamily`,
  `PaperLib.OpenPartialHomeomorph.pairwise_disjoint_source_shiftOverlapRealFamily`,
  `PaperLib.OpenPartialHomeomorph.eqOn_source_inter_shiftOverlapRealFamily`,
  `PaperLib.OpenPartialHomeomorph.mem_target_inter_neg_half_shiftOverlapRealFamily`,
  `PaperLib.OpenPartialHomeomorph.not_isCompatibleFamily_shiftOverlapRealFamily`,
  `PaperLib.OpenPartialHomeomorph.not_exists_openPartialHomeomorph_eqOn_shiftOverlapRealFamily`:
  positive overlapping-interval gluing witness and sharp negative witness on `ℝ`.

## References

- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  Springer (2012), DOI 10.1007/978-1-4419-9982-5.
- J. M. Lee, *Introduction to Topological Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  Springer (2010), DOI 10.1007/978-1-4419-7940-7.
- N. Bourbaki, *General Topology*, Springer-Verlag (1995), DOI 10.1007/978-3-642-61701-0.
- M. V. Lawson, *Inverse Semigroups, the Theory of Partial Symmetries*, World Scientific (1998),
  ISBN 981-02-3316-7.
-/

public section

open Function Set Filter Topology

namespace PaperLib

namespace OpenPartialHomeomorph

section PreimageAndTarget

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pushing a target-restricted subset `(e.trans e').target ∩ t` through the inverse open partial
homeomorphism `(e.trans e').symm` pushes `e'.target ∩ t` through `e'.symm` and then pushes its
`e.target`-trace through `e.symm`. -/
theorem symm_image_trans_target_inter (e : _root_.OpenPartialHomeomorph X Y)
    (e' : _root_.OpenPartialHomeomorph Y Z) (t : Set Z) :
    (e.trans e').symm '' ((e.trans e').target ∩ t) =
      e.symm '' (e.target ∩ e'.symm '' (e'.target ∩ t)) :=
  e.toPartialEquiv.symm_image_trans_target_inter e'.toPartialEquiv t

/-- Intersecting the preimage `(e.trans e') ⁻¹' t` with `(e.trans e').source` pulls
`e'.source ∩ e' ⁻¹' t` back along `e` inside `e.source`. -/
theorem source_inter_trans_preimage (e : _root_.OpenPartialHomeomorph X Y)
    (e' : _root_.OpenPartialHomeomorph Y Z) (t : Set Z) :
    (e.trans e').source ∩ (e.trans e') ⁻¹' t =
      e.source ∩ e ⁻¹' (e'.source ∩ e' ⁻¹' t) :=
  e.toPartialEquiv.source_inter_trans_preimage e'.toPartialEquiv t

/-- Intersecting the preimage `(e.restrOpen u hu) ⁻¹' v` with `(e.restrOpen u hu).source`
intersects `e.source ∩ e ⁻¹' v` with the open set `u`. -/
theorem source_inter_restrOpen_preimage (e : _root_.OpenPartialHomeomorph X Y) {u : Set X}
    (hu : IsOpen u) (v : Set Y) :
    (e.restrOpen u hu).source ∩ (e.restrOpen u hu) ⁻¹' v = u ∩ (e.source ∩ e ⁻¹' v) :=
  e.toPartialEquiv.source_inter_restr_preimage u v

/-- For an open subset `u : Set X`, intersecting `(e.restr u) ⁻¹' v` with `(e.restr u).source`
intersects `e.source ∩ e ⁻¹' v` with `u`. -/
theorem source_inter_restr_preimage (e : _root_.OpenPartialHomeomorph X Y) {u : Set X}
    (hu : IsOpen u) (v : Set Y) :
    (e.restr u).source ∩ (e.restr u) ⁻¹' v = u ∩ (e.source ∩ e ⁻¹' v) := by
  rw [e.restr_source' u hu, _root_.OpenPartialHomeomorph.restr_apply, inter_comm e.source u,
    inter_assoc]

end PreimageAndTarget

section TripleCocycle

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

/-- The source of the composite coordinate transition
`(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)` equals the part of `(e₁.symm.trans e₃).source` whose
base point under `e₁.symm` also lies in `e₂.source`. -/
theorem symm_trans_trans_symm_trans_source (e₁ : _root_.OpenPartialHomeomorph X Y)
    (e₂ : _root_.OpenPartialHomeomorph X Z) (e₃ : _root_.OpenPartialHomeomorph X W) :
    ((e₁.symm.trans e₂).trans (e₂.symm.trans e₃)).source =
      (e₁.symm.trans e₃).source ∩ e₁.symm ⁻¹' e₂.source :=
  e₁.toPartialEquiv.symm_trans_trans_symm_trans_source e₂.toPartialEquiv e₃.toPartialEquiv

/-- Restricting the transition `e₁.symm.trans e₃` to `e₁ '' (e₁.source ∩ e₂.source)` via `restr`
coincides with the open restriction `restrOpen` to the open set `e₁ '' (e₁.source ∩ e₂.source)`. -/
theorem restr_symm_trans_image_source_inter_eq_restrOpen (e₁ : _root_.OpenPartialHomeomorph X Y)
    (e₂ : _root_.OpenPartialHomeomorph X Z) (e₃ : _root_.OpenPartialHomeomorph X W) :
    (e₁.symm.trans e₃).restr (e₁ '' (e₁.source ∩ e₂.source)) =
      (e₁.symm.trans e₃).restrOpen (e₁ '' (e₁.source ∩ e₂.source))
        (e₁.isOpen_image_source_inter e₂.open_source) :=
  _root_.OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) <| by
    rw [_root_.OpenPartialHomeomorph.restr_source' _ _
      (e₁.isOpen_image_source_inter e₂.open_source), _root_.OpenPartialHomeomorph.restrOpen_source]

/-- Restricting the transition `e₁.symm.trans e₃` to `e₁ '' (e₁.source ∩ e₂.source)` yields the
same open partial homeomorphism as restricting to `e₁.symm ⁻¹' e₂.source`, because
`e₁.target ∩ e₁.symm ⁻¹' e₂.source` is open in `Y` and contained in
`interior (e₁.symm ⁻¹' e₂.source)`. -/
theorem restr_symm_trans_image_source_inter_eq (e₁ : _root_.OpenPartialHomeomorph X Y)
    (e₂ : _root_.OpenPartialHomeomorph X Z) (e₃ : _root_.OpenPartialHomeomorph X W) :
    (e₁.symm.trans e₃).restr (e₁ '' (e₁.source ∩ e₂.source)) =
      (e₁.symm.trans e₃).restr (e₁.symm ⁻¹' e₂.source) := by
  refine _root_.OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
  have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
    e₁.isOpen_inter_preimage_symm e₂.open_source
  have hsub : e₁.target ∩ e₁.symm ⁻¹' e₂.source ⊆ interior (e₁.symm ⁻¹' e₂.source) :=
    interior_maximal inter_subset_right hopen
  rw [_root_.OpenPartialHomeomorph.restr_source' _ _ (e₁.isOpen_image_source_inter e₂.open_source),
    _root_.OpenPartialHomeomorph.restr_source, e₁.image_source_inter_eq',
    _root_.OpenPartialHomeomorph.trans_source, _root_.OpenPartialHomeomorph.symm_source]
  ext y
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨⟨hy₁, hy₃⟩, _, hy₂⟩
    exact ⟨⟨hy₁, hy₃⟩, hsub ⟨hy₁, hy₂⟩⟩
  · rintro ⟨⟨hy₁, hy₃⟩, hy₂⟩
    exact ⟨⟨hy₁, hy₃⟩, hy₁, interior_subset hy₂⟩

/-- **Triple transition cocycle (preimage form).** For charts `e₁`, `e₂`, `e₃` on a common base
`X`, the composite transition `(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)` is source-equivalent
to `(e₁.symm.trans e₃).restr (e₁.symm ⁻¹' e₂.source)`. -/
theorem symm_trans_trans_symm_trans_eqOnSource_preimage (e₁ : _root_.OpenPartialHomeomorph X Y)
    (e₂ : _root_.OpenPartialHomeomorph X Z) (e₃ : _root_.OpenPartialHomeomorph X W) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈
      (e₁.symm.trans e₃).restr (e₁.symm ⁻¹' e₂.source) := by
  rw [← restr_symm_trans_image_source_inter_eq, restr_symm_trans_image_source_inter_eq_restrOpen]
  exact e₁.toPartialEquiv.symm_trans_trans_symm_trans_eqOnSource_image e₂.toPartialEquiv
    e₃.toPartialEquiv

/-- **Triple transition cocycle (open-restriction form).** For charts `e₁`, `e₂`, `e₃` on a common
base `X`, the composite transition `(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)` is
source-equivalent to `(e₁.symm.trans e₃).restrOpen (e₁ '' (e₁.source ∩ e₂.source)) _`. -/
theorem symm_trans_trans_symm_trans_eqOnSource_restrOpen (e₁ : _root_.OpenPartialHomeomorph X Y)
    (e₂ : _root_.OpenPartialHomeomorph X Z) (e₃ : _root_.OpenPartialHomeomorph X W) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈
      (e₁.symm.trans e₃).restrOpen (e₁ '' (e₁.source ∩ e₂.source))
        (e₁.isOpen_image_source_inter e₂.open_source) :=
  e₁.toPartialEquiv.symm_trans_trans_symm_trans_eqOnSource_image e₂.toPartialEquiv
    e₃.toPartialEquiv

/-- **Triple transition cocycle (image form).** For charts `e₁`, `e₂`, `e₃` on a common base `X`,
the composite transition `(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)` is source-equivalent to
`(e₁.symm.trans e₃).restr (e₁ '' (e₁.source ∩ e₂.source))`. -/
theorem symm_trans_trans_symm_trans_eqOnSource_image (e₁ : _root_.OpenPartialHomeomorph X Y)
    (e₂ : _root_.OpenPartialHomeomorph X Z) (e₃ : _root_.OpenPartialHomeomorph X W) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈
      (e₁.symm.trans e₃).restr (e₁ '' (e₁.source ∩ e₂.source)) := by
  rw [restr_symm_trans_image_source_inter_eq_restrOpen]
  exact symm_trans_trans_symm_trans_eqOnSource_restrOpen e₁ e₂ e₃

/-- When `e₁.source ∩ e₃.source ⊆ e₂.source`, the triple coordinate transition
`(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)` is source-equivalent to `e₁.symm.trans e₃` without
further restriction. -/
theorem symm_trans_trans_symm_trans_eqOnSource_of_inter_subset
    {e₁ : _root_.OpenPartialHomeomorph X Y} {e₂ : _root_.OpenPartialHomeomorph X Z}
    {e₃ : _root_.OpenPartialHomeomorph X W} (h : e₁.source ∩ e₃.source ⊆ e₂.source) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈ e₁.symm.trans e₃ :=
  e₁.toPartialEquiv.symm_trans_trans_symm_trans_eqOnSource_of_inter_subset h

end TripleCocycle

/-- Without the overlap inclusion `e₁.source ∩ e₃.source ⊆ e₂.source`, the composite transition
`(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)` need not be source-equivalent to `e₁.symm.trans e₃`
on `ℝ`, witnessed by `e₁ = e₃ = OpenPartialHomeomorph.refl ℝ` and
`e₂ = OpenPartialHomeomorph.ofSet (Ioo 0 1) isOpen_Ioo`. -/
theorem not_eqOnSource_triple_ofSet_real :
    ¬ (((( _root_.OpenPartialHomeomorph.refl ℝ).symm.trans
          (_root_.OpenPartialHomeomorph.ofSet (Ioo (0 : ℝ) 1) isOpen_Ioo)).trans
        ((_root_.OpenPartialHomeomorph.ofSet (Ioo (0 : ℝ) 1) isOpen_Ioo).symm.trans
          (_root_.OpenPartialHomeomorph.refl ℝ))) ≈
      (_root_.OpenPartialHomeomorph.refl ℝ).symm.trans (_root_.OpenPartialHomeomorph.refl ℝ)) := by
  intro h
  have hmem : (0 : ℝ) ∈
      ((_root_.OpenPartialHomeomorph.refl ℝ).symm.trans
        (_root_.OpenPartialHomeomorph.refl ℝ)).source := by
    rw [_root_.OpenPartialHomeomorph.refl_symm, _root_.OpenPartialHomeomorph.refl_trans]
    exact mem_univ (0 : ℝ)
  rw [← h.source_eq, symm_trans_trans_symm_trans_source] at hmem
  exact lt_irrefl (0 : ℝ) hmem.2.1

section AtlasImage

variable {X Y δ ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For any family of open partial homeomorphisms `e : ι → OpenPartialHomeomorph X Y` and any map
`f : X → δ`, the image under `f` of the part of `s` covered by `⋃ i, (e i).source` decomposes as
the union of the coordinate images `(f ∘ (e i).symm) '' (e i '' ((e i).source ∩ s))`. -/
theorem image_inter_iUnion_source_eq_iUnion_comp_symm_image (f : X → δ)
    (e : ι → _root_.OpenPartialHomeomorph X Y) (s : Set X) :
    f '' (s ∩ ⋃ i, (e i).source) =
      ⋃ i, (f ∘ (e i).symm) '' (e i '' ((e i).source ∩ s)) :=
  PartialEquiv.image_inter_iUnion_source_eq_iUnion_comp_symm_image f
    (fun i ↦ (e i).toPartialEquiv) s

/-- **Atlas image decomposition.** If a subset `s : Set X` is covered by the sources of a family of
open partial homeomorphisms `e : ι → OpenPartialHomeomorph X Y`, then `f '' s` is the union of the
coordinate images `(f ∘ (e i).symm) '' (e i '' ((e i).source ∩ s))`. -/
theorem image_eq_iUnion_comp_symm_image (f : X → δ) (e : ι → _root_.OpenPartialHomeomorph X Y)
    {s : Set X} (hs : s ⊆ ⋃ i, (e i).source) :
    f '' s = ⋃ i, (f ∘ (e i).symm) '' (e i '' ((e i).source ∩ s)) :=
  PartialEquiv.image_eq_iUnion_comp_symm_image f (fun i ↦ (e i).toPartialEquiv) hs

end AtlasImage

section CompatibleGluing

variable {ι κ X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The domain (`SetRel.dom`) of the union of the relational graphs of an indexed family of open
partial homeomorphisms is the union of their sources. -/
@[simp]
theorem iUnion_graph_dom (e : ι → _root_.OpenPartialHomeomorph X Y) :
    _root_.SetRel.dom (⋃ i, graph (e i)) = ⋃ i, (e i).source := by
  ext x
  simp only [_root_.SetRel.mem_dom, mem_iUnion, ← graph_dom]
  exact ⟨fun ⟨y, i, hxy⟩ ↦ ⟨i, y, hxy⟩, fun ⟨i, y, hxy⟩ ↦ ⟨y, i, hxy⟩⟩

/-- The range (`SetRel.cod`) of the union of the relational graphs of an indexed family of open
partial homeomorphisms is the union of their targets. -/
@[simp]
theorem iUnion_graph_cod (e : ι → _root_.OpenPartialHomeomorph X Y) :
    _root_.SetRel.cod (⋃ i, graph (e i)) = ⋃ i, (e i).target := by
  ext y
  simp only [_root_.SetRel.mem_cod, mem_iUnion, ← graph_cod]
  exact ⟨fun ⟨x, i, hxy⟩ ↦ ⟨i, x, hxy⟩, fun ⟨i, x, hxy⟩ ↦ ⟨x, i, hxy⟩⟩

/-- An indexed family `e : ι → OpenPartialHomeomorph X Y` of open partial homeomorphisms is
pairwise compatible if any two members agree on the intersection of their sources and their
inverses agree on the intersection of their targets. -/
@[expose]
def IsCompatibleFamily (e : ι → _root_.OpenPartialHomeomorph X Y) : Prop :=
  (∀ i j, ∀ x ∈ (e i).source ∩ (e j).source, e i x = e j x) ∧
    (∀ i j, ∀ y ∈ (e i).target ∩ (e j).target, (e i).symm y = (e j).symm y)

/-- Characterization of `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily` by forward agreement on
source overlaps and inverse agreement on target overlaps. -/
@[grind =]
theorem isCompatibleFamily_iff {e : ι → _root_.OpenPartialHomeomorph X Y} :
    IsCompatibleFamily e ↔
      (∀ i j, ∀ x ∈ (e i).source ∩ (e j).source, e i x = e j x) ∧
        (∀ i j, ∀ y ∈ (e i).target ∩ (e j).target, (e i).symm y = (e j).symm y) :=
  Iff.rfl

/-- Any indexed family of open partial homeomorphisms with pairwise disjoint sources and pairwise
disjoint targets is compatible. -/
theorem isCompatibleFamily_of_disjoint_sources_targets {e : ι → _root_.OpenPartialHomeomorph X Y}
    (hsrc : Pairwise (Disjoint on fun i ↦ (e i).source))
    (htgt : Pairwise (Disjoint on fun i ↦ (e i).target)) :
    IsCompatibleFamily e := by
  refine ⟨fun i j x hx ↦ ?_, fun i j y hy ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · exact False.elim ((hsrc hij).le_bot hx)
  · by_cases hij : i = j
    · subst hij; rfl
    · exact False.elim ((htgt hij).le_bot hy)

/-- A nonempty indexed family of open partial homeomorphisms between `X` and `Y` witnesses that `X`
is empty if and only if `Y` is empty. -/
theorem isEmpty_iff_isEmpty_of_nonempty [Nonempty ι] (e : ι → _root_.OpenPartialHomeomorph X Y) :
    IsEmpty X ↔ IsEmpty Y := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨fun hX ↦ ⟨fun y ↦ hX.false ((e i₀).symm y)⟩,
    fun hY ↦ ⟨fun x ↦ hY.false (e i₀ x)⟩⟩

private noncomputable def glueAux (e : ι → _root_.OpenPartialHomeomorph X Y)
    (hY : X → Nonempty Y) (x : X) : Y := by
  classical
  exact if hx : ∃ i, x ∈ (e i).source then e hx.choose x else Classical.choice (hY x)

private theorem glueAux_eq_of_mem {e : ι → _root_.OpenPartialHomeomorph X Y}
    (he : IsCompatibleFamily e) (hY : X → Nonempty Y) {i : ι} {x : X}
    (hx : x ∈ (e i).source) : glueAux e hY x = e i x := by
  classical
  have hex : ∃ j, x ∈ (e j).source := ⟨i, hx⟩
  rw [glueAux, dite_eq_left hex]
  exact he.1 hex.choose i x ⟨hex.choose_spec, hx⟩

private theorem continuousOn_glueAux {e : ι → _root_.OpenPartialHomeomorph X Y}
    (he : IsCompatibleFamily e) (hY : X → Nonempty Y) :
    ContinuousOn (glueAux e hY) (⋃ i, (e i).source) := by
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  refine (((e i).continuousAt hxi).congr ?_).continuousWithinAt
  filter_upwards [(e i).open_source.mem_nhds hxi] with x' hx'
  exact (glueAux_eq_of_mem he hY hx').symm

namespace IsCompatibleFamily

/-- Two members of a compatible family agree at any point belonging to both sources. -/
theorem apply_eq {e : ι → _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e) {i j : ι}
    {x : X} (hxi : x ∈ (e i).source) (hxj : x ∈ (e j).source) : e i x = e j x :=
  he.1 i j x ⟨hxi, hxj⟩

/-- The inverses of two members of a compatible family agree at any point belonging to both
targets. -/
theorem symm_apply_eq {e : ι → _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e)
    {i j : ι} {y : Y} (hyi : y ∈ (e i).target) (hyj : y ∈ (e j).target) :
    (e i).symm y = (e j).symm y :=
  he.2 i j y ⟨hyi, hyj⟩

/-- Taking memberwise inverses preserves compatibility of an indexed family of open partial
homeomorphisms. -/
protected theorem symm {e : ι → _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e) :
    IsCompatibleFamily fun i ↦ (e i).symm :=
  ⟨he.2, he.1⟩

/-- Reindexing an indexed family along any map `f : κ → ι` preserves compatibility. -/
theorem comp_reindex {e : ι → _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e)
    (f : κ → ι) : IsCompatibleFamily (e ∘ f) :=
  ⟨fun i j x hx ↦ he.1 (f i) (f j) x hx, fun i j y hy ↦ he.2 (f i) (f j) y hy⟩

/-- **Relational-graph gluing of a compatible family.** For any pairwise compatible family
`e : ι → OpenPartialHomeomorph X Y`, the union `⋃ i, graph (e i)` of member graphs is an open
partial homeomorphism relation between `X` and `Y`. -/
theorem isOpenPartialHomeomorphRel_iUnion_graph {e : ι → _root_.OpenPartialHomeomorph X Y}
    (he : IsCompatibleFamily e) : SetRel.IsOpenPartialHomeomorphRel (⋃ i, graph (e i)) := by
  rw [SetRel.isOpenPartialHomeomorphRel_iff, SetRel.isPartialBijection_iff]
  refine ⟨⟨fun x y₁ y₂ hy₁ hy₂ ↦ ?_, fun x₁ x₂ y hx₁ hx₂ ↦ ?_⟩, fun V hV ↦ ?_, fun U hU ↦ ?_⟩
  · obtain ⟨i, hxi, rfl⟩ := by simpa only [mem_iUnion, mem_graph_iff] using hy₁
    obtain ⟨j, hxj, rfl⟩ := by simpa only [mem_iUnion, mem_graph_iff] using hy₂
    exact he.apply_eq hxi hxj
  · obtain ⟨i, hxi, hyi_eq⟩ := by simpa only [mem_iUnion, mem_graph_iff] using hx₁
    obtain ⟨j, hxj, hyj_eq⟩ := by simpa only [mem_iUnion, mem_graph_iff] using hx₂
    have hyi : y ∈ (e i).target := hyi_eq ▸ (e i).map_source hxi
    have hyj : y ∈ (e j).target := hyj_eq ▸ (e j).map_source hxj
    calc
      x₁ = (e i).symm y := by rw [← hyi_eq, (e i).left_inv hxi]
      _ = (e j).symm y := he.symm_apply_eq hyi hyj
      _ = x₂ := by rw [← hyj_eq, (e j).left_inv hxj]
  · have hpre : _root_.SetRel.preimage (⋃ i, graph (e i)) V = ⋃ i, (graph (e i)).preimage V := by
      ext x
      simp only [_root_.SetRel.mem_preimage, mem_iUnion]
      exact ⟨fun ⟨y, hyV, i, hxy⟩ ↦ ⟨i, y, hyV, hxy⟩, fun ⟨i, y, hyV, hxy⟩ ↦ ⟨y, hyV, i, hxy⟩⟩
    rw [hpre]
    exact isOpen_iUnion fun i ↦
      (SetRel.isOpenPartialHomeomorphRel_iff.mp (isOpenPartialHomeomorphRel_graph (e i))).2.1 hV
  · have himg : _root_.SetRel.image (⋃ i, graph (e i)) U = ⋃ i, (graph (e i)).image U := by
      ext y
      simp only [_root_.SetRel.mem_image, mem_iUnion]
      exact ⟨fun ⟨x, hxU, i, hxy⟩ ↦ ⟨i, x, hxU, hxy⟩, fun ⟨i, x, hxU, hxy⟩ ↦ ⟨x, hxU, i, hxy⟩⟩
    rw [himg]
    exact isOpen_iUnion fun i ↦
      (SetRel.isOpenPartialHomeomorphRel_iff.mp (isOpenPartialHomeomorphRel_graph (e i))).2.2 hU

/-- **Open-cover gluing of a compatible family.** Given a pairwise compatible family
`e : ι → OpenPartialHomeomorph X Y` and `hXY : IsEmpty X ↔ IsEmpty Y`, `he.glue hXY` is the
bundled open partial homeomorphism with source `⋃ i, (e i).source` and target `⋃ i, (e i).target`
agreeing with each `e i` on `(e i).source` and with `(e i).symm` on `(e i).target`. -/
noncomputable def glue {e : ι → _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e)
    (hXY : IsEmpty X ↔ IsEmpty Y) : _root_.OpenPartialHomeomorph X Y where
  toFun := glueAux e fun x ↦ not_isEmpty_iff.mp fun hY ↦ (hXY.mpr hY).false x
  invFun := glueAux (fun i ↦ (e i).symm) fun y ↦
    not_isEmpty_iff.mp fun hX ↦ (hXY.mp hX).false y
  source := ⋃ i, (e i).source
  target := ⋃ i, (e i).target
  map_source' x hx := by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    rw [glueAux_eq_of_mem he _ hxi]
    exact mem_iUnion.mpr ⟨i, (e i).map_source hxi⟩
  map_target' y hy := by
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    rw [glueAux_eq_of_mem he.symm _ hyi]
    exact mem_iUnion.mpr ⟨i, (e i).map_target hyi⟩
  left_inv' x hx := by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact (congrArg _ (glueAux_eq_of_mem he _ hxi)).trans
      ((glueAux_eq_of_mem he.symm _ ((e i).map_source hxi)).trans ((e i).left_inv hxi))
  right_inv' y hy := by
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    exact (congrArg _ (glueAux_eq_of_mem he.symm _ hyi)).trans
      ((glueAux_eq_of_mem he _ ((e i).map_target hyi)).trans ((e i).right_inv hyi))
  open_source := isOpen_iUnion fun i ↦ (e i).open_source
  open_target := isOpen_iUnion fun i ↦ (e i).open_target
  continuousOn_toFun := continuousOn_glueAux he _
  continuousOn_invFun := continuousOn_glueAux he.symm _

/-- Gluing a nonempty compatible family `e : ι → OpenPartialHomeomorph X Y`, discharging
`IsEmpty X ↔ IsEmpty Y` automatically from `[Nonempty ι]`. -/
noncomputable def glueOfNonempty [Nonempty ι] {e : ι → _root_.OpenPartialHomeomorph X Y}
    (he : IsCompatibleFamily e) : _root_.OpenPartialHomeomorph X Y :=
  he.glue (isEmpty_iff_isEmpty_of_nonempty e)

/-- Explicit definition of `PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glueOfNonempty`. -/
theorem glueOfNonempty_def [Nonempty ι] {e : ι → _root_.OpenPartialHomeomorph X Y}
    (he : IsCompatibleFamily e) :
    he.glueOfNonempty = he.glue (isEmpty_iff_isEmpty_of_nonempty e) := by
  rfl

/-- The source of `he.glue hXY` is the union `⋃ i, (e i).source` of the member sources. -/
@[simp, grind =]
theorem glue_source {e : ι → _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e)
    (hXY : IsEmpty X ↔ IsEmpty Y) :
    (he.glue hXY).source = ⋃ i, (e i).source := by
  rfl

/-- The source of `he.glueOfNonempty` is `⋃ i, (e i).source`. -/
@[simp, grind =]
theorem glueOfNonempty_source [Nonempty ι] {e : ι → _root_.OpenPartialHomeomorph X Y}
    (he : IsCompatibleFamily e) :
    he.glueOfNonempty.source = ⋃ i, (e i).source := by
  rfl

/-- The target of `he.glue hXY` is the union `⋃ i, (e i).target` of the member targets. -/
@[simp, grind =]
theorem glue_target {e : ι → _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e)
    (hXY : IsEmpty X ↔ IsEmpty Y) :
    (he.glue hXY).target = ⋃ i, (e i).target := by
  rfl

/-- The target of `he.glueOfNonempty` is `⋃ i, (e i).target`. -/
@[simp, grind =]
theorem glueOfNonempty_target [Nonempty ι] {e : ι → _root_.OpenPartialHomeomorph X Y}
    (he : IsCompatibleFamily e) :
    he.glueOfNonempty.target = ⋃ i, (e i).target := by
  rfl

/-- On each member's source `(e i).source`, `he.glue hXY` agrees pointwise with `e i`. -/
theorem glue_apply_of_mem {e : ι → _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e)
    (hXY : IsEmpty X ↔ IsEmpty Y) {i : ι} {x : X} (hx : x ∈ (e i).source) :
    he.glue hXY x = e i x :=
  glueAux_eq_of_mem he (fun z ↦ not_isEmpty_iff.mp fun hY ↦ (hXY.mpr hY).false z) hx

/-- On each member's source `(e i).source`, `he.glueOfNonempty` agrees pointwise with `e i`. -/
theorem glueOfNonempty_apply_of_mem [Nonempty ι] {e : ι → _root_.OpenPartialHomeomorph X Y}
    (he : IsCompatibleFamily e) {i : ι} {x : X} (hx : x ∈ (e i).source) :
    he.glueOfNonempty x = e i x :=
  he.glue_apply_of_mem (isEmpty_iff_isEmpty_of_nonempty e) hx

/-- On each member's target `(e i).target`, `(he.glue hXY).symm` agrees pointwise with
`(e i).symm`. -/
theorem glue_symm_apply_of_mem {e : ι →
    _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e)
    (hXY : IsEmpty X ↔ IsEmpty Y) {i : ι} {y : Y} (hy : y ∈ (e i).target) :
    (he.glue hXY).symm y = (e i).symm y :=
  glueAux_eq_of_mem he.symm (fun z ↦ not_isEmpty_iff.mp fun hX ↦ (hXY.mp hX).false z) hy

/-- On each member's target `(e i).target`, `he.glueOfNonempty.symm` agrees pointwise with
`(e i).symm`. -/
theorem glueOfNonempty_symm_apply_of_mem [Nonempty ι] {e : ι → _root_.OpenPartialHomeomorph X Y}
    (he : IsCompatibleFamily e) {i : ι} {y : Y} (hy : y ∈ (e i).target) :
    he.glueOfNonempty.symm y = (e i).symm y :=
  he.glue_symm_apply_of_mem (isEmpty_iff_isEmpty_of_nonempty e) hy

/-- The relational graph of `he.glue hXY` is the union of the relational graphs of the members
`e i`. -/
@[simp, grind =]
theorem graph_glue {e : ι → _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e)
    (hXY : IsEmpty X ↔ IsEmpty Y) :
    graph (he.glue hXY) = ⋃ i, graph (e i) := by
  ext ⟨x, y⟩
  simp only [mem_graph_iff, glue_source, mem_iUnion]
  constructor
  · rintro ⟨⟨i, hxi⟩, hxy⟩
    exact ⟨i, hxi, (he.glue_apply_of_mem hXY hxi).symm.trans hxy⟩
  · rintro ⟨i, hxi, hxy⟩
    exact ⟨⟨i, hxi⟩, (he.glue_apply_of_mem hXY hxi).trans hxy⟩

/-- The relational graph of `he.glueOfNonempty` is the union of the relational graphs of the
members `e i`. -/
@[simp, grind =]
theorem graph_glueOfNonempty [Nonempty ι] {e : ι → _root_.OpenPartialHomeomorph X Y}
    (he : IsCompatibleFamily e) :
    graph he.glueOfNonempty = ⋃ i, graph (e i) :=
  he.graph_glue (isEmpty_iff_isEmpty_of_nonempty e)

/-- Restricting `he.glue hXY` to the open source `(e i).source` recovers `e i` up to source
equivalence. -/
theorem glue_restrOpen_source_eqOnSource {e : ι → _root_.OpenPartialHomeomorph X Y}
    (he : IsCompatibleFamily e) (hXY : IsEmpty X ↔ IsEmpty Y) (i : ι) :
    (he.glue hXY).restrOpen (e i).source (e i).open_source ≈ e i := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [_root_.OpenPartialHomeomorph.restrOpen_source, glue_source,
      inter_eq_self_of_subset_right (subset_iUnion _ i)]
  · rw [_root_.OpenPartialHomeomorph.coe_restrOpen]
    exact he.glue_apply_of_mem hXY hx.2

/-- Restricting `he.glueOfNonempty` to `(e i).source` recovers `e i` up to source equivalence. -/
theorem glueOfNonempty_restrOpen_source_eqOnSource [Nonempty ι]
    {e : ι → _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e) (i : ι) :
    he.glueOfNonempty.restrOpen (e i).source (e i).open_source ≈ e i :=
  he.glue_restrOpen_source_eqOnSource (isEmpty_iff_isEmpty_of_nonempty e) i

/-- Gluing commutes with inversion up to source equivalence. -/
theorem glue_symm_eqOnSource {e : ι → _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e)
    (hXY : IsEmpty X ↔ IsEmpty Y) :
    (he.glue hXY).symm ≈ he.symm.glue hXY.symm := by
  refine ⟨rfl, fun y hy ↦ ?_⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
  exact (he.glue_symm_apply_of_mem hXY hyi).trans (he.symm.glue_apply_of_mem hXY.symm hyi).symm

/-- **Uniqueness of open-cover gluing up to source equivalence.** An open partial homeomorphism
`f` is source-equivalent to `he.glue hXY` if and only if `f.source = ⋃ i, (e i).source` and `f`
agrees with each `e i` on `(e i).source`. -/
@[grind =]
theorem eqOnSource_glue_iff {e : ι → _root_.OpenPartialHomeomorph X Y}
    {f : _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e)
    (hXY : IsEmpty X ↔ IsEmpty Y) :
    f ≈ he.glue hXY ↔ f.source = (⋃ i, (e i).source) ∧ ∀ i, EqOn f (e i) (e i).source := by
  constructor
  · rintro ⟨hsrc, heq⟩
    refine ⟨hsrc.trans (he.glue_source hXY), fun i x hx ↦ ?_⟩
    have hxf : x ∈ f.source := by
      rw [hsrc, he.glue_source]
      exact mem_iUnion.mpr ⟨i, hx⟩
    exact (heq hxf).trans (he.glue_apply_of_mem hXY hx)
  · rintro ⟨hsrc, heq⟩
    refine ⟨hsrc.trans (he.glue_source hXY).symm, fun x hx ↦ ?_⟩
    rw [hsrc] at hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact (heq i hxi).trans (he.glue_apply_of_mem hXY hxi).symm

/-- Uniqueness up to source equivalence for `he.glueOfNonempty`: `f ≈ he.glueOfNonempty` holds if
and only if `f.source = ⋃ i, (e i).source` and `f` agrees with each `e i` on `(e i).source`. -/
@[grind =]
theorem eqOnSource_glueOfNonempty_iff [Nonempty ι] {e : ι → _root_.OpenPartialHomeomorph X Y}
    {f : _root_.OpenPartialHomeomorph X Y} (he : IsCompatibleFamily e) :
    f ≈ he.glueOfNonempty ↔ f.source = (⋃ i, (e i).source) ∧ ∀ i, EqOn f (e i) (e i).source :=
  he.eqOnSource_glue_iff (isEmpty_iff_isEmpty_of_nonempty e)

end IsCompatibleFamily

end CompatibleGluing

section Witnesses

/-- Two overlapping open-interval charts on `ℝ` obtained by restricting negation `x ↦ -x` to
`Ioo (-2) 1` (`false`) and `Ioo (-1) 2` (`true`). -/
def negOverlappingRealFamily : Bool → _root_.OpenPartialHomeomorph ℝ ℝ
  | false => (Homeomorph.neg ℝ).toOpenPartialHomeomorph.restrOpen (Ioo (-2 : ℝ) 1) isOpen_Ioo
  | true => (Homeomorph.neg ℝ).toOpenPartialHomeomorph.restrOpen (Ioo (-1 : ℝ) 2) isOpen_Ioo

/-- Explicit definition of `PaperLib.OpenPartialHomeomorph.negOverlappingRealFamily`. -/
theorem negOverlappingRealFamily_def (b : Bool) :
    negOverlappingRealFamily b =
      Bool.casesOn b
        ((Homeomorph.neg ℝ).toOpenPartialHomeomorph.restrOpen (Ioo (-2 : ℝ) 1) isOpen_Ioo)
        ((Homeomorph.neg ℝ).toOpenPartialHomeomorph.restrOpen (Ioo (-1 : ℝ) 2) isOpen_Ioo) := by
  cases b <;> rfl

/-- Forward map of each chart in `negOverlappingRealFamily` is negation `x ↦ -x`. -/
@[simp, grind =]
theorem negOverlappingRealFamily_apply (b : Bool) (x : ℝ) :
    negOverlappingRealFamily b x = -x := by
  cases b <;> rfl

/-- Inverse map of each chart in `negOverlappingRealFamily` is negation `y ↦ -y`. -/
@[simp, grind =]
theorem negOverlappingRealFamily_symm_apply (b : Bool) (y : ℝ) :
    (negOverlappingRealFamily b).symm y = -y := by
  cases b <;> rfl

/-- The source of the `false` chart in `negOverlappingRealFamily` is `Ioo (-2 : ℝ) 1`. -/
@[simp, grind =]
theorem negOverlappingRealFamily_false_source :
    (negOverlappingRealFamily false).source = Ioo (-2 : ℝ) 1 := by
  change univ ∩ Ioo (-2 : ℝ) 1 = Ioo (-2 : ℝ) 1
  exact univ_inter _

/-- The source of the `true` chart in `negOverlappingRealFamily` is `Ioo (-1 : ℝ) 2`. -/
@[simp, grind =]
theorem negOverlappingRealFamily_true_source :
    (negOverlappingRealFamily true).source = Ioo (-1 : ℝ) 2 := by
  change univ ∩ Ioo (-1 : ℝ) 2 = Ioo (-1 : ℝ) 2
  exact univ_inter _

/-- The target of the `false` chart in `negOverlappingRealFamily` is `Ioo (-1 : ℝ) 2`. -/
@[simp, grind =]
theorem negOverlappingRealFamily_false_target :
    (negOverlappingRealFamily false).target = Ioo (-1 : ℝ) 2 := by
  rw [← (negOverlappingRealFamily false).image_source_eq_target,
    negOverlappingRealFamily_false_source]
  ext y
  simp only [mem_image, negOverlappingRealFamily_apply, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy₁, hy₂⟩
    exact ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩

/-- The target of the `true` chart in `negOverlappingRealFamily` is `Ioo (-2 : ℝ) 1`. -/
@[simp, grind =]
theorem negOverlappingRealFamily_true_target :
    (negOverlappingRealFamily true).target = Ioo (-2 : ℝ) 1 := by
  rw [← (negOverlappingRealFamily true).image_source_eq_target,
    negOverlappingRealFamily_true_source]
  ext y
  simp only [mem_image, negOverlappingRealFamily_apply, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy₁, hy₂⟩
    exact ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩

private lemma Ioo_neg_two_one_union_Ioo_neg_one_two :
    Ioo (-2 : ℝ) 1 ∪ Ioo (-1 : ℝ) 2 = Ioo (-2 : ℝ) 2 := by
  have h : Ioo (-2 : ℝ) 1 ∪ Ioo (-1 : ℝ) 2 = Ioo (min (-2) (-1)) (max 1 2) :=
    Ioo_union_Ioo (by norm_num) (by norm_num)
  have hmin : min (-2 : ℝ) (-1) = -2 := min_eq_left (by norm_num)
  have hmax : max (1 : ℝ) 2 = 2 := max_eq_right (by norm_num)
  rwa [hmin, hmax] at h

/-- Positive `[Nontrivial]` compatibility witness on `ℝ`: the overlapping negation charts on
`Ioo (-2) 1` and `Ioo (-1) 2` form a compatible family. -/
theorem isCompatibleFamily_negOverlappingRealFamily :
    IsCompatibleFamily negOverlappingRealFamily := by
  simp only [isCompatibleFamily_iff, negOverlappingRealFamily_apply,
    negOverlappingRealFamily_symm_apply, implies_true, and_self]

/-- Gluing the two overlapping negation charts on `Ioo (-2) 1` and `Ioo (-1) 2` yields an open
partial homeomorphism on `ℝ` with source `Ioo (-2) 2`. -/
theorem glueOfNonempty_negOverlappingRealFamily_source :
    isCompatibleFamily_negOverlappingRealFamily.glueOfNonempty.source = Ioo (-2 : ℝ) 2 := by
  have hunion : (⋃ b, (negOverlappingRealFamily b).source) =
      Ioo (-2 : ℝ) 1 ∪ Ioo (-1 : ℝ) 2 := by
    ext x
    simp only [mem_iUnion, Bool.exists_bool, negOverlappingRealFamily_false_source,
      negOverlappingRealFamily_true_source, mem_union]
  rw [IsCompatibleFamily.glueOfNonempty_source, hunion, Ioo_neg_two_one_union_Ioo_neg_one_two]

/-- Gluing the two overlapping negation charts on `Ioo (-2) 1` and `Ioo (-1) 2` yields an open
partial homeomorphism on `ℝ` with target `Ioo (-2) 2`. -/
theorem glueOfNonempty_negOverlappingRealFamily_target :
    isCompatibleFamily_negOverlappingRealFamily.glueOfNonempty.target = Ioo (-2 : ℝ) 2 := by
  have hunion : (⋃ b, (negOverlappingRealFamily b).target) =
      Ioo (-2 : ℝ) 1 ∪ Ioo (-1 : ℝ) 2 := by
    ext y
    simp only [mem_iUnion, Bool.exists_bool, negOverlappingRealFamily_false_target,
      negOverlappingRealFamily_true_target, mem_union, or_comm]
  rw [IsCompatibleFamily.glueOfNonempty_target, hunion, Ioo_neg_two_one_union_Ioo_neg_one_two]

/-- On the glued source `Ioo (-2) 2`, the glued negation chart evaluates to `x ↦ -x`. -/
theorem glueOfNonempty_negOverlappingRealFamily_apply {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) :
    isCompatibleFamily_negOverlappingRealFamily.glueOfNonempty x = -x := by
  rw [← glueOfNonempty_negOverlappingRealFamily_source,
    IsCompatibleFamily.glueOfNonempty_source] at hx
  obtain ⟨b, hb⟩ := mem_iUnion.mp hx
  rw [isCompatibleFamily_negOverlappingRealFamily.glueOfNonempty_apply_of_mem hb,
    negOverlappingRealFamily_apply]

/-- Two charts on `ℝ` with disjoint open sources `Ioo (-1) 0` (identity) and `Ioo 0 1`
(shift `x ↦ x - 1`), sharing the same target `Ioo (-1) 0`. -/
def shiftOverlapRealFamily : Bool → _root_.OpenPartialHomeomorph ℝ ℝ
  | false => _root_.OpenPartialHomeomorph.ofSet (Ioo (-1 : ℝ) 0) isOpen_Ioo
  | true =>
      ({ toEquiv := Equiv.subRight (1 : ℝ)
         continuous_toFun := continuous_id.sub continuous_const
         continuous_invFun := continuous_id.add continuous_const } : ℝ ≃ₜ ℝ)
        |>.toOpenPartialHomeomorphOfImageEq (Ioo (0 : ℝ) 1) isOpen_Ioo (Ioo (-1 : ℝ) 0) (by
          change (fun x : ℝ ↦ x - 1) '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0
          ext y
          simp only [mem_image, mem_Ioo]
          constructor
          · rintro ⟨x, ⟨hx₀, hx₁⟩, rfl⟩
            exact ⟨by linarith, by linarith⟩
          · rintro ⟨hy₀, hy₁⟩
            exact ⟨y + 1, ⟨by linarith, by linarith⟩, add_sub_cancel_right y 1⟩)

/-- Explicit definition of `PaperLib.OpenPartialHomeomorph.shiftOverlapRealFamily`. -/
theorem shiftOverlapRealFamily_def (b : Bool) :
    shiftOverlapRealFamily b =
      Bool.casesOn b (_root_.OpenPartialHomeomorph.ofSet (Ioo (-1 : ℝ) 0) isOpen_Ioo)
        (({ toEquiv := Equiv.subRight (1 : ℝ)
            continuous_toFun := continuous_id.sub continuous_const
            continuous_invFun := continuous_id.add continuous_const } : ℝ ≃ₜ ℝ)
          |>.toOpenPartialHomeomorphOfImageEq (Ioo (0 : ℝ) 1) isOpen_Ioo (Ioo (-1 : ℝ) 0) (by
            change (fun x : ℝ ↦ x - 1) '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0
            ext y
            simp only [mem_image, mem_Ioo]
            constructor
            · rintro ⟨x, ⟨hx₀, hx₁⟩, rfl⟩
              exact ⟨by linarith, by linarith⟩
            · rintro ⟨hy₀, hy₁⟩
              exact ⟨y + 1, ⟨by linarith, by linarith⟩, add_sub_cancel_right y 1⟩)) := by
  cases b <;> rfl

/-- The source of the `false` chart in `shiftOverlapRealFamily` is `Ioo (-1 : ℝ) 0`. -/
@[simp, grind =]
theorem shiftOverlapRealFamily_false_source :
    (shiftOverlapRealFamily false).source = Ioo (-1 : ℝ) 0 := by
  rfl

/-- The source of the `true` chart in `shiftOverlapRealFamily` is `Ioo (0 : ℝ) 1`. -/
@[simp, grind =]
theorem shiftOverlapRealFamily_true_source :
    (shiftOverlapRealFamily true).source = Ioo (0 : ℝ) 1 := by
  rfl

/-- The target of the `false` chart in `shiftOverlapRealFamily` is `Ioo (-1 : ℝ) 0`. -/
@[simp, grind =]
theorem shiftOverlapRealFamily_false_target :
    (shiftOverlapRealFamily false).target = Ioo (-1 : ℝ) 0 := by
  rfl

/-- The target of the `true` chart in `shiftOverlapRealFamily` is `Ioo (-1 : ℝ) 0`. -/
@[simp, grind =]
theorem shiftOverlapRealFamily_true_target :
    (shiftOverlapRealFamily true).target = Ioo (-1 : ℝ) 0 := by
  rfl

/-- Forward map of the `false` chart in `shiftOverlapRealFamily` is the identity `x ↦ x`. -/
@[simp, grind =]
theorem shiftOverlapRealFamily_false_apply (x : ℝ) :
    shiftOverlapRealFamily false x = x := by
  rfl

/-- Forward map of the `true` chart in `shiftOverlapRealFamily` is the shift `x ↦ x - 1`. -/
@[simp, grind =]
theorem shiftOverlapRealFamily_true_apply (x : ℝ) :
    shiftOverlapRealFamily true x = x - 1 := by
  rfl

/-- Inverse map of the `false` chart in `shiftOverlapRealFamily` is the identity `y ↦ y`. -/
@[simp, grind =]
theorem shiftOverlapRealFamily_false_symm_apply (y : ℝ) :
    (shiftOverlapRealFamily false).symm y = y := by
  rfl

/-- Inverse map of the `true` chart in `shiftOverlapRealFamily` is the shift `y ↦ y + 1`. -/
@[simp, grind =]
theorem shiftOverlapRealFamily_true_symm_apply (y : ℝ) :
    (shiftOverlapRealFamily true).symm y = y + 1 := by
  rfl

/-- The open sources `Ioo (-1) 0` and `Ioo 0 1` of `shiftOverlapRealFamily` are pairwise
disjoint. -/
theorem pairwise_disjoint_source_shiftOverlapRealFamily :
    Pairwise (Disjoint on fun b ↦ (shiftOverlapRealFamily b).source) := by
  intro i j hij
  change Disjoint (shiftOverlapRealFamily i).source (shiftOverlapRealFamily j).source
  rw [Set.disjoint_iff]
  intro x hx
  cases i <;> cases j
  · exact hij rfl
  · exact lt_irrefl (0 : ℝ) (lt_trans hx.2.1 hx.1.2)
  · exact lt_irrefl (0 : ℝ) (lt_trans hx.1.1 hx.2.2)
  · exact hij rfl

/-- Because its open sources are pairwise disjoint, `shiftOverlapRealFamily` satisfies forward
source-overlap agreement unconditionally. -/
theorem eqOn_source_inter_shiftOverlapRealFamily (i j : Bool) :
    ∀ x ∈ (shiftOverlapRealFamily i).source ∩ (shiftOverlapRealFamily j).source,
      shiftOverlapRealFamily i x = shiftOverlapRealFamily j x := by
  intro x hx
  by_cases hij : i = j
  · subst hij; rfl
  · exact False.elim ((pairwise_disjoint_source_shiftOverlapRealFamily hij).le_bot hx)

/-- At `y = -1 / 2`, both members of `shiftOverlapRealFamily` contain `y` in their target
`Ioo (-1) 0`, yet their inverses evaluate to `-1 / 2` and `1 / 2` respectively. -/
theorem mem_target_inter_neg_half_shiftOverlapRealFamily :
    (-1 / 2 : ℝ) ∈ (shiftOverlapRealFamily false).target ∩ (shiftOverlapRealFamily true).target ∧
      (shiftOverlapRealFamily false).symm (-1 / 2 : ℝ) ≠
        (shiftOverlapRealFamily true).symm (-1 / 2 : ℝ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [shiftOverlapRealFamily_false_target]
    norm_num
  · rw [shiftOverlapRealFamily_true_target]
    norm_num
  simp only [shiftOverlapRealFamily_false_symm_apply, shiftOverlapRealFamily_true_symm_apply]
  norm_num

/-- Sharp negative `[Nontrivial]` witness on `ℝ`: `shiftOverlapRealFamily` has pairwise disjoint
open sources and satisfies source-overlap agreement, yet fails `IsCompatibleFamily`. -/
theorem not_isCompatibleFamily_shiftOverlapRealFamily :
    ¬ IsCompatibleFamily shiftOverlapRealFamily := by
  intro hcompat
  obtain ⟨hmem, hne⟩ := mem_target_inter_neg_half_shiftOverlapRealFamily
  exact hne (hcompat.2 false true (-1 / 2 : ℝ) hmem)

/-- No bundled `OpenPartialHomeomorph ℝ ℝ` can contain both sources of `shiftOverlapRealFamily`
and agree with both charts on their sources, since `-1 / 2 ∈ Ioo (-1) 0` and `1 / 2 ∈ Ioo 0 1`
both map to `-1 / 2`. -/
theorem not_exists_openPartialHomeomorph_eqOn_shiftOverlapRealFamily :
    ¬ ∃ f : _root_.OpenPartialHomeomorph ℝ ℝ,
        (∀ b, (shiftOverlapRealFamily b).source ⊆ f.source) ∧
          ∀ b, EqOn f (shiftOverlapRealFamily b) (shiftOverlapRealFamily b).source := by
  rintro ⟨f, hsub, heq⟩
  have h1 : (-1 / 2 : ℝ) ∈ (shiftOverlapRealFamily false).source := by
    rw [shiftOverlapRealFamily_false_source]
    norm_num
  have h2 : (1 / 2 : ℝ) ∈ (shiftOverlapRealFamily true).source := by
    rw [shiftOverlapRealFamily_true_source]
    norm_num
  have hf1 : f (-1 / 2 : ℝ) = -1 / 2 := heq false h1
  have hf2 : f (1 / 2 : ℝ) = -1 / 2 := by
    rw [heq true h2, shiftOverlapRealFamily_true_apply]
    norm_num
  have heq_pts : (-1 / 2 : ℝ) = (1 / 2 : ℝ) :=
    f.injOn (hsub false h1) (hsub true h2) (hf1.trans hf2.symm)
  norm_num at heq_pts

end Witnesses

end OpenPartialHomeomorph

end PaperLib

end
