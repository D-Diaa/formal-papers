/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.RegularPathQuery
public import PaperLib.ModelTheory.FiniteModelTheory.RegularPathQuery.Examples

/-!
# Tagged Tree Decompositions, Minimal Tag Subtrees, and Induced Paths for C2RPQs

This module develops tagged tree and path decompositions
(`PaperLib.ModelTheory.C2RPQ.TaggedTreeDecomposition`,
`PaperLib.ModelTheory.C2RPQ.IsFineTaggedTreeDecomposition`,
`PaperLib.ModelTheory.C2RPQ.TaggedPathDecomposition`), minimal tag-spanned subtrees
(`PaperLib.ModelTheory.C2RPQ.tagSubtree`), and induced bag-variable paths
(`PaperLib.ModelTheory.C2RPQ.AtomWalk`, `PaperLib.ModelTheory.C2RPQ.InducedPath`) for conjunctive
two-way regular path queries (`C2RPQ`). All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ModelTheory.C2RPQ.Hom.mapVar`: restriction of a query homomorphism `f : γ₁.Hom γ₂` to
  the variable support subtypes `{x : Var₁ // x ∈ γ₁.vars} → {y : Var₂ // y ∈ γ₂.vars}`.
* `PaperLib.ModelTheory.C2RPQ.TaggedTreeDecomposition`: tree decomposition `(T, bag)` of
  `α.toMultigraph` together with an atom-tagging map `tag : Fin ρ.atoms.length → I` placing both
  `f`-mapped endpoints of each atom `e` of `ρ` inside `bag (tag e)`.
* `PaperLib.ModelTheory.C2RPQ.tagSubtree`: minimal path-closed subset of `I` spanning
  `Set.range tag` via unique geodesic paths in a tree `T`.
* `PaperLib.ModelTheory.C2RPQ.IsFineTaggedTreeDecomposition`: tagged tree decomposition whose
  underlying simple-graph decomposition `(T, bag, r)` is fine.
* `PaperLib.ModelTheory.C2RPQ.TaggedPathDecomposition`: width-`≤ k` path decomposition of
  `γ.toMultigraph` together with an atom-tagging map assigning each atom of `γ` to a bag covering
  its endpoints.
* `PaperLib.ModelTheory.C2RPQ.AtomWalk`, `PaperLib.ModelTheory.C2RPQ.InducedPath`,
  `PaperLib.ModelTheory.C2RPQ.InducedPath.link`,
  `PaperLib.ModelTheory.C2RPQ.InducedPath.ofAtomWalk`: undirected atom walks in `ρ` and induced
  `(bag, variable)` walks in a tagged tree decomposition.
* `PaperLib.ModelTheory.C2RPQ.InducedPath.Leaves`,
  `PaperLib.ModelTheory.C2RPQ.InducedPath.IsAcyclic`: bag-exit predicate and acyclicity condition
  (no shared bag at index distance `≥ 2`).

## Main results

* `PaperLib.ModelTheory.C2RPQ.Hom.mem_vars`: query homomorphisms preserve variable occurrence.
* `PaperLib.ModelTheory.C2RPQ.TaggedTreeDecomposition.mapVar_mem_bag_of_isLink`,
  `PaperLib.ModelTheory.C2RPQ.TaggedTreeDecomposition.exists_of_isTreeDecomposition`,
  `PaperLib.ModelTheory.C2RPQ.TaggedTreeDecomposition.comap_treeIso`: link-endpoint membership,
  existence of atom taggings on any tree decomposition, and reindexing along tree isomorphisms.
* `PaperLib.ModelTheory.C2RPQ.tag_mem_tagSubtree`,
  `PaperLib.ModelTheory.C2RPQ.range_subset_tagSubtree`,
  `PaperLib.ModelTheory.C2RPQ.preconnected_induce_tagSubtree`,
  `PaperLib.ModelTheory.C2RPQ.isTree_induce_tagSubtree`,
  `PaperLib.ModelTheory.C2RPQ.tagSubtree_subset_of_preconnected`: connectivity, treehood (`0 < m`),
  and minimality of `tagSubtree`.
* `PaperLib.ModelTheory.C2RPQ.TaggedTreeDecomposition.restrict_to_tagImage`,
  `PaperLib.ModelTheory.C2RPQ.TaggedTreeDecomposition.restrict_to_tagImage_widthLe`,
  `PaperLib.ModelTheory.C2RPQ.TaggedTreeDecomposition.restrict_to_tagImage_of_atomSurjective`:
  restriction of a tagged tree decomposition to the tag-spanned subtree, width preservation, and
  automatic covering for atom-surjective homomorphisms without isolated output variables.
* `PaperLib.ModelTheory.C2RPQ.IsFineTaggedTreeDecomposition.exists_of_hasTreewidthLe`,
  `PaperLib.ModelTheory.C2RPQ.TaggedPathDecomposition.mono`,
  `PaperLib.ModelTheory.C2RPQ.TaggedPathDecomposition.toTaggedTreeDecomposition`,
  `PaperLib.ModelTheory.C2RPQ.TaggedPathDecomposition.exists_of_hasPathwidthLe`: existence of
  width-bounded fine tagged tree decompositions and tagged path decompositions.
* `PaperLib.ModelTheory.C2RPQ.InducedPath.ofAtomWalk_nil_pairs`,
  `PaperLib.ModelTheory.C2RPQ.InducedPath.ofAtomWalk_cons_pairs`,
  `PaperLib.ModelTheory.C2RPQ.InducedPath.ofAtomWalk_head`,
  `PaperLib.ModelTheory.C2RPQ.InducedPath.leaves_step_adj`,
  `PaperLib.ModelTheory.C2RPQ.InducedPath.ofAtomWalk_single_isAcyclic`,
  `PaperLib.ModelTheory.C2RPQ.InducedPath.IsAcyclic.unique_leaves`: structural properties of
  induced paths and uniqueness of the exit variable from each bag along an acyclic induced path.
* `PaperLib.ModelTheory.C2RPQ.coauthorChainQuery_taggedPathDecomposition`,
  `PaperLib.ModelTheory.C2RPQ.coauthorChainQuery_isFineTaggedTreeDecomposition`: concrete
  decompositions on `coauthorChainQuery`.

## References

* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics 173,
  Springer, Ch. 12, doi:10.1007/978-3-662-70107-2.
* T. Kloks, *Treewidth: Computations and Approximations* (1994), Lecture Notes in Computer Science
  842, Springer-Verlag, Ch. 13 (fine/nice tree decompositions).
* D. Calvanese, G. De Giacomo, M. Lenzerini, and M. Y. Vardi, *Containment of conjunctive regular
  path queries with inverse* (2000), Proc. KR 2000, pp. 176--185.

## Tags

tree decomposition, path decomposition, tagged tree decomposition, conjunctive regular path query,
induced path, finite model theory
-/

public section

open ModelTheory

namespace PaperLib.ModelTheory

universe u u₁ u₂ v w

namespace C2RPQ

/-! ### Homomorphism Variable Maps -/

section HomVars

variable {Var₁ : Type u₁} {Var₂ : Type u₂} {A : Type v} {n : ℕ}

/-- A query homomorphism `f : γ₁.Hom γ₂` maps variables occurring in `γ₁` to variables occurring
in `γ₂`. -/
theorem Hom.mem_vars {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (f : γ₁.Hom γ₂)
    {x : Var₁} (hx : x ∈ γ₁.vars) : f x ∈ γ₂.vars := by
  rw [mem_vars_iff] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨atom, hatom, rfl | rfl⟩
  · have hout := f.map_outVars i; change f (γ₁.outVars i) = γ₂.outVars i at hout
    rw [hout]; exact γ₂.outVars_mem_vars i
  · exact γ₂.fst_mem_vars (f.map_atoms atom hatom)
  · exact γ₂.snd_mem_vars (f.map_atoms atom hatom)

/-- Restriction of a query homomorphism `f : γ₁.Hom γ₂` to the subtype of variables occurring in
`γ₁` and `γ₂`. -/
def Hom.mapVar {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (f : γ₁.Hom γ₂)
    (v : {x : Var₁ // x ∈ γ₁.vars}) : {y : Var₂ // y ∈ γ₂.vars} := ⟨f v.1, f.mem_vars v.2⟩

/-- Definitional unfolding of `C2RPQ.Hom.mapVar`. -/
theorem Hom.mapVar_def {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (f : γ₁.Hom γ₂)
    (v : {x : Var₁ // x ∈ γ₁.vars}) : f.mapVar v = ⟨f v.1, f.mem_vars v.2⟩ := by rfl

/-- Coercion of `f.mapVar v` to `Var₂` equals `f v.1`. -/
@[simp]
theorem Hom.mapVar_coe {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (f : γ₁.Hom γ₂)
    (v : {x : Var₁ // x ∈ γ₁.vars}) : (f.mapVar v : Var₂) = f v.1 := by rfl

end HomVars

/-! ### Tagged Tree and Path Decompositions -/

section TaggedDecompositions

variable {Var : Type u} {Var₁ : Type u₁} {Var₂ : Type u₂} {A : Type v} {n : ℕ}

/-- A *tagged tree decomposition* of `α` along a homomorphism `f : ρ.Hom α` consists of a tree
decomposition `(T, bag)` of `α.toMultigraph` together with an atom-tagging map `tag` assigning
each atom `e` of `ρ` to a tree node `tag e` whose bag contains both endpoints `f (ρ.atoms[e]).1`
and `f (ρ.atoms[e]).2.2`. -/
def TaggedTreeDecomposition {ρ : C2RPQ Var₁ A n} {α : C2RPQ Var₂ A n} (f : ρ.Hom α)
    {I : Type w} (T : SimpleGraph I) (bag : I → Set {v : Var₂ // v ∈ α.vars})
    (tag : Fin ρ.atoms.length → I) : Prop :=
  α.toMultigraph.IsTreeDecomposition T bag ∧ ∀ e : Fin ρ.atoms.length,
    ⟨f (ρ.atoms[e]).1, α.fst_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ ∈ bag (tag e) ∧
    ⟨f (ρ.atoms[e]).2.2, α.snd_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ ∈ bag (tag e)

section TaggedTDAPI

variable {ρ : C2RPQ Var₁ A n} {α : C2RPQ Var₂ A n} {f : ρ.Hom α}
  {I : Type w} {T : SimpleGraph I} {bag : I → Set {v : Var₂ // v ∈ α.vars}}
  {tag : Fin ρ.atoms.length → I}

/-- Definitional unfolding of `C2RPQ.TaggedTreeDecomposition`. -/
theorem taggedTreeDecomposition_def (f : ρ.Hom α) (T : SimpleGraph I)
    (bag : I → Set {v : Var₂ // v ∈ α.vars}) (tag : Fin ρ.atoms.length → I) :
    TaggedTreeDecomposition f T bag tag = (α.toMultigraph.IsTreeDecomposition T bag ∧
      ∀ e : Fin ρ.atoms.length,
        ⟨f (ρ.atoms[e]).1, α.fst_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ ∈
          bag (tag e) ∧
        ⟨f (ρ.atoms[e]).2.2, α.snd_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ ∈
          bag (tag e)) := by rfl

/-- Characterization of `C2RPQ.TaggedTreeDecomposition` by underlying multigraph tree decomposition
and endpoint inclusion in every tagged bag. -/
@[grind =]
theorem taggedTreeDecomposition_iff :
    TaggedTreeDecomposition f T bag tag ↔ α.toMultigraph.IsTreeDecomposition T bag ∧
      ∀ e : Fin ρ.atoms.length,
        ⟨f (ρ.atoms[e]).1, α.fst_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ ∈
          bag (tag e) ∧
        ⟨f (ρ.atoms[e]).2.2, α.snd_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ ∈
          bag (tag e) := by rfl

/-- Extract the underlying multigraph tree decomposition from `TaggedTreeDecomposition`. -/
theorem TaggedTreeDecomposition.isTreeDecomposition (h : TaggedTreeDecomposition f T bag tag) :
    α.toMultigraph.IsTreeDecomposition T bag := h.1

/-- Extract treehood of the index graph `T` from `TaggedTreeDecomposition`. -/
theorem TaggedTreeDecomposition.isTree (h : TaggedTreeDecomposition f T bag tag) : T.IsTree :=
  h.1.isTree

/-- The first endpoint of the `e`-th mapped atom belongs to `bag (tag e)`. -/
theorem TaggedTreeDecomposition.fst_mem_bag (h : TaggedTreeDecomposition f T bag tag)
    (e : Fin ρ.atoms.length) :
    ⟨f (ρ.atoms[e]).1, α.fst_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ ∈
      bag (tag e) := (h.2 e).1

/-- The second endpoint of the `e`-th mapped atom belongs to `bag (tag e)`. -/
theorem TaggedTreeDecomposition.snd_mem_bag (h : TaggedTreeDecomposition f T bag tag)
    (e : Fin ρ.atoms.length) :
    ⟨f (ρ.atoms[e]).2.2, α.snd_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ ∈
      bag (tag e) := (h.2 e).2

/-- If `ρ.toMultigraph.IsLink e u v`, then both `f.mapVar u` and `f.mapVar v` lie in
`bag (tag e)`. -/
theorem TaggedTreeDecomposition.mapVar_mem_bag_of_isLink (h : TaggedTreeDecomposition f T bag tag)
    {e : Fin ρ.atoms.length} {u v : {x : Var₁ // x ∈ ρ.vars}}
    (he : ρ.toMultigraph.IsLink e u v) :
    f.mapVar u ∈ bag (tag e) ∧ f.mapVar v ∈ bag (tag e) := by
  have hends : ρ.toMultigraph.ends e = s(u, v) := he.ends_eq
  rw [toMultigraph_ends, Sym2.eq_iff] at hends
  have h1 := h.fst_mem_bag e
  have h2 := h.snd_mem_bag e
  rcases hends with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hu' : f.mapVar u = ⟨f (ρ.atoms[e]).1,
        α.fst_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ :=
      Subtype.ext (congrArg (fun p : {x : Var₁ // x ∈ ρ.vars} ↦ f p.1) hu.symm)
    have hv' : f.mapVar v = ⟨f (ρ.atoms[e]).2.2,
        α.snd_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ :=
      Subtype.ext (congrArg (fun p : {x : Var₁ // x ∈ ρ.vars} ↦ f p.1) hv.symm)
    exact ⟨hu' ▸ h1, hv' ▸ h2⟩
  · have hu' : f.mapVar u = ⟨f (ρ.atoms[e]).2.2,
        α.snd_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ :=
      Subtype.ext (congrArg (fun p : {x : Var₁ // x ∈ ρ.vars} ↦ f p.1) hv.symm)
    have hv' : f.mapVar v = ⟨f (ρ.atoms[e]).1,
        α.fst_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ :=
      Subtype.ext (congrArg (fun p : {x : Var₁ // x ∈ ρ.vars} ↦ f p.1) hu.symm)
    exact ⟨hu' ▸ h2, hv' ▸ h1⟩

/-- Every tree decomposition `(T, bag)` of `α.toMultigraph` admits a tagging `tag` along any
homomorphism `f : ρ.Hom α`. -/
theorem TaggedTreeDecomposition.exists_of_isTreeDecomposition (f : ρ.Hom α)
    (hTD : α.toMultigraph.IsTreeDecomposition T bag) :
    ∃ tag : Fin ρ.atoms.length → I, TaggedTreeDecomposition f T bag tag := by
  have hex : ∀ e : Fin ρ.atoms.length, ∃ t : I,
      ⟨f (ρ.atoms[e]).1, α.fst_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ ∈ bag t ∧
      ⟨f (ρ.atoms[e]).2.2, α.snd_mem_vars (f.map_atoms _ (List.getElem_mem e.isLt))⟩ ∈ bag t :=
    fun e ↦ by
      obtain ⟨e', he', hval⟩ := List.getElem_of_mem (f.map_atoms _ (List.getElem_mem e.isLt))
      exact hTD.exists_bag_of_isLink (e := ⟨e', he'⟩) (by
        rw [Combinatorics.Multigraph.isLink_iff, toMultigraph_ends]
        exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (congrArg Prod.fst hval),
          Subtype.ext (congrArg (fun p ↦ p.2.2) hval)⟩))
  exact ⟨fun e ↦ Classical.choose (hex e), hTD, fun e ↦ Classical.choose_spec (hex e)⟩

/-- Reindexing a tagged tree decomposition along a tree isomorphism `e : T' ≃g T`. -/
theorem TaggedTreeDecomposition.comap_treeIso {J : Type*} {T' : SimpleGraph J}
    (h : TaggedTreeDecomposition f T bag tag) (e : T' ≃g T) :
    TaggedTreeDecomposition f T' (bag ∘ e) (e.symm ∘ tag) :=
  ⟨h.isTreeDecomposition.comap_treeIso e, fun i ↦ by
    simp only [Function.comp_apply, e.apply_symm_apply]; exact h.2 i⟩

end TaggedTDAPI

/-- Minimal path-closed subset of `I` containing `Set.range tag` in a tree `T`, consisting of all
vertices lying on some unique geodesic path `hT.uniquePath (tag e₁) (tag e₂)`. -/
def tagSubtree {I : Type w} {T : SimpleGraph I} (hT : T.IsTree) {m : ℕ}
    (tag : Fin m → I) : Set I :=
  {t : I | ∃ e₁ e₂ : Fin m, t ∈ (hT.uniquePath (tag e₁) (tag e₂)).support}

/-- Definitional unfolding of `C2RPQ.tagSubtree`. -/
theorem tagSubtree_def {I : Type w} {T : SimpleGraph I} (hT : T.IsTree) {m : ℕ}
    (tag : Fin m → I) :
    tagSubtree hT tag =
      {t : I | ∃ e₁ e₂ : Fin m, t ∈ (hT.uniquePath (tag e₁) (tag e₂)).support} := by rfl

/-- Membership characterization for `C2RPQ.tagSubtree`. -/
@[grind =]
theorem mem_tagSubtree_iff {I : Type w} {T : SimpleGraph I} (hT : T.IsTree) {m : ℕ}
    (tag : Fin m → I) (t : I) :
    t ∈ tagSubtree hT tag ↔
      ∃ e₁ e₂ : Fin m, t ∈ (hT.uniquePath (tag e₁) (tag e₂)).support := by rfl

/-- Every tagged node `tag e` belongs to `tagSubtree hT tag`. -/
theorem tag_mem_tagSubtree {I : Type w} {T : SimpleGraph I} (hT : T.IsTree) {m : ℕ}
    (tag : Fin m → I) (e : Fin m) : tag e ∈ tagSubtree hT tag :=
  ⟨e, e, SimpleGraph.Walk.start_mem_support _⟩

/-- `Set.range tag` is contained in `tagSubtree hT tag`. -/
theorem range_subset_tagSubtree {I : Type w} {T : SimpleGraph I} (hT : T.IsTree) {m : ℕ}
    (tag : Fin m → I) : Set.range tag ⊆ tagSubtree hT tag := by
  rintro _ ⟨e, rfl⟩; exact tag_mem_tagSubtree hT tag e

/-- `tagSubtree hT tag` induces a preconnected subgraph of `T`. -/
theorem preconnected_induce_tagSubtree {I : Type w} {T : SimpleGraph I} (hT : T.IsTree) {m : ℕ}
    (tag : Fin m → I) : (T.induce (tagSubtree hT tag)).Preconnected := by
  classical
  rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
  obtain ⟨e₁, e₁', ht₁'⟩ := (mem_tagSubtree_iff hT tag t₁).mp ht₁
  obtain ⟨e₂, e₂', ht₂'⟩ := (mem_tagSubtree_iff hT tag t₂).mp ht₂
  let S := tagSubtree hT tag
  let p₁ := hT.uniquePath (tag e₁) (tag e₁')
  let p₂ := hT.uniquePath (tag e₂) (tag e₂')
  have hr₁ : (T.induce S).Reachable ⟨tag e₁, tag_mem_tagSubtree hT tag e₁⟩ ⟨t₁, ht₁⟩ :=
    ⟨(p₁.takeUntil t₁ ht₁').induce S fun w hw ↦ (mem_tagSubtree_iff hT tag w).mpr
      ⟨e₁, e₁', SimpleGraph.Walk.support_takeUntil_subset_support p₁ ht₁' hw⟩⟩
  have hr₁₂ : (T.induce S).Reachable ⟨tag e₁, tag_mem_tagSubtree hT tag e₁⟩
      ⟨tag e₂, tag_mem_tagSubtree hT tag e₂⟩ :=
    ⟨(hT.uniquePath (tag e₁) (tag e₂)).induce S
      fun w hw ↦ (mem_tagSubtree_iff hT tag w).mpr ⟨e₁, e₂, hw⟩⟩
  have hr₂ : (T.induce S).Reachable ⟨tag e₂, tag_mem_tagSubtree hT tag e₂⟩ ⟨t₂, ht₂⟩ :=
    ⟨(p₂.takeUntil t₂ ht₂').induce S fun w hw ↦ (mem_tagSubtree_iff hT tag w).mpr
      ⟨e₂, e₂', SimpleGraph.Walk.support_takeUntil_subset_support p₂ ht₂' hw⟩⟩
  exact hr₁.symm.trans (hr₁₂.trans hr₂)

/-- Whenever `0 < m`, `tagSubtree hT tag` induces a tree subgraph of `T`. -/
theorem isTree_induce_tagSubtree {I : Type w} {T : SimpleGraph I} (hT : T.IsTree) {m : ℕ}
    (hm : 0 < m) (tag : Fin m → I) : (T.induce (tagSubtree hT tag)).IsTree := by
  rw [SimpleGraph.isTree_iff, SimpleGraph.connected_iff]
  exact ⟨⟨preconnected_induce_tagSubtree hT tag,
      ⟨⟨tag ⟨0, hm⟩, tag_mem_tagSubtree hT tag ⟨0, hm⟩⟩⟩⟩, hT.isAcyclic.induce _⟩

/-- Minimality of `tagSubtree`: every preconnected induced subgraph of `T` containing
`Set.range tag` contains `tagSubtree hT tag`. -/
theorem tagSubtree_subset_of_preconnected {I : Type w} {T : SimpleGraph I} (hT : T.IsTree) {m : ℕ}
    (tag : Fin m → I) {S : Set I} (hrange : Set.range tag ⊆ S)
    (hconn : (T.induce S).Preconnected) : tagSubtree hT tag ⊆ S := by
  rintro t ⟨e₁, e₂, ht⟩
  exact (hT.preconnected_induce_iff_forall_isPath_subset.mp hconn)
    (hrange ⟨e₁, rfl⟩) (hrange ⟨e₂, rfl⟩) (hT.uniquePath_isPath (tag e₁) (tag e₂)) ht

/-- Restriction of a tagged tree decomposition `(T, bag, tag)` to the minimal connected subtree
`T.induce (tagSubtree hTD.isTree tag)` spanned by `Set.range tag`, assuming the restricted bags
cover all variables and edges of `α.toMultigraph`. -/
theorem TaggedTreeDecomposition.restrict_to_tagImage {ρ : C2RPQ Var₁ A n} {α : C2RPQ Var₂ A n}
    {f : ρ.Hom α} {I : Type w} {T : SimpleGraph I}
    {bag : I → Set {v : Var₂ // v ∈ α.vars}} {tag : Fin ρ.atoms.length → I}
    (hTD : TaggedTreeDecomposition f T bag tag) (hρ : 0 < ρ.atoms.length)
    (hcov : (⋃ t : tagSubtree hTD.isTree tag, bag t.1) = Set.univ)
    (hadj : ∀ ⦃u v : {v : Var₂ // v ∈ α.vars}⦄, α.toMultigraph.Adj u v →
      ∃ t : tagSubtree hTD.isTree tag, u ∈ bag t.1 ∧ v ∈ bag t.1) :
    TaggedTreeDecomposition f (T.induce (tagSubtree hTD.isTree tag)) (fun t ↦ bag t.1)
      (fun e ↦ ⟨tag e, tag_mem_tagSubtree hTD.isTree tag e⟩) := by
  let S := tagSubtree hTD.isTree tag
  have htree : (T.induce S).IsTree := isTree_induce_tagSubtree hTD.isTree hρ tag
  rw [taggedTreeDecomposition_iff, Combinatorics.Multigraph.isTreeDecomposition_iff,
    SimpleGraph.isTreeDecomposition_iff]
  refine ⟨⟨htree, hcov, fun u v huv ↦ hadj ((Combinatorics.Multigraph.toSimpleGraph_adj
    α.toMultigraph).mp huv), fun v ↦ ?_⟩, fun e ↦ hTD.2 e⟩
  rw [htree.preconnected_induce_iff_forall_isPath_subset]; intro t₁ t₂ ht₁ ht₂ p hp w hw
  let ι : T.induce S →g T := { toFun := Subtype.val, map_rel' := fun h ↦ h }
  have hp' : (p.map ι).IsPath := hp.map Subtype.coe_injective
  exact (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
    (hTD.isTreeDecomposition.preconnected_fiber v)) ht₁ ht₂ hp'
    (by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hw)

/-- Restricting a width-`≤ k` tagged tree decomposition `(T, bag, tag)` to `tagSubtree` preserves
the width bound `≤ k`. -/
theorem TaggedTreeDecomposition.restrict_to_tagImage_widthLe {ρ : C2RPQ Var₁ A n}
    {α : C2RPQ Var₂ A n} {f : ρ.Hom α} {I : Type w} {T : SimpleGraph I}
    {bag : I → Set {v : Var₂ // v ∈ α.vars}} {tag : Fin ρ.atoms.length → I} {k : ℕ}
    (hTD : TaggedTreeDecomposition f T bag tag) (hρ : 0 < ρ.atoms.length)
    (hcov : (⋃ t : tagSubtree hTD.isTree tag, bag t.1) = Set.univ)
    (hadj : ∀ ⦃u v : {v : Var₂ // v ∈ α.vars}⦄, α.toMultigraph.Adj u v →
      ∃ t : tagSubtree hTD.isTree tag, u ∈ bag t.1 ∧ v ∈ bag t.1)
    (hw : α.toMultigraph.IsTreeDecompositionOfWidthLe T bag k) :
    α.toMultigraph.IsTreeDecompositionOfWidthLe (T.induce (tagSubtree hTD.isTree tag))
      (fun t ↦ bag t.1) k := by
  rw [Combinatorics.Multigraph.isTreeDecompositionOfWidthLe_iff,
    SimpleGraph.isTreeDecompositionOfWidthLe_iff] at hw ⊢
  exact ⟨(Combinatorics.Multigraph.isTreeDecomposition_iff).mp
    (hTD.restrict_to_tagImage hρ hcov hadj).isTreeDecomposition, fun t ↦ hw.2 t.1⟩

/-- When `f` is atom-surjective and every output variable of `α` occurs in some atom of `α`, the
minimal connected subtree `tagSubtree hTD.isTree tag` automatically covers all variables and edges
of `α`, yielding a restricted tagged tree decomposition with no external cover hypotheses. -/
theorem TaggedTreeDecomposition.restrict_to_tagImage_of_atomSurjective {ρ : C2RPQ Var₁ A n}
    {α : C2RPQ Var₂ A n} {f : ρ.Hom α} {I : Type w} {T : SimpleGraph I}
    {bag : I → Set {v : Var₂ // v ∈ α.vars}} {tag : Fin ρ.atoms.length → I}
    (hTD : TaggedTreeDecomposition f T bag tag) (hρ : 0 < ρ.atoms.length)
    (hsurj : ∀ atom₂ ∈ α.atoms,
      ∃ atom₁ ∈ ρ.atoms, (f atom₁.1, atom₁.2.1, f atom₁.2.2) = atom₂)
    (hnoiso : ∀ i : Fin n, ∃ atom ∈ α.atoms, α.outVars i = atom.1 ∨ α.outVars i = atom.2.2) :
    TaggedTreeDecomposition f (T.induce (tagSubtree hTD.isTree tag)) (fun t ↦ bag t.1)
      (fun e ↦ ⟨tag e, tag_mem_tagSubtree hTD.isTree tag e⟩) := by
  -- Step 1: Every atom of `α` is covered by the tagged bag of its `f`-preimage in `tagSubtree`.
  have hcov_atom : ∀ (atom) (hatom : atom ∈ α.atoms), ∃ t : tagSubtree hTD.isTree tag,
      ⟨atom.1, α.fst_mem_vars hatom⟩ ∈ bag t.1 ∧ ⟨atom.2.2, α.snd_mem_vars hatom⟩ ∈ bag t.1 :=
    fun atom hatom ↦ by
      obtain ⟨atom₁, hatom₁, heq⟩ := hsurj atom hatom
      obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hatom₁; let eF : Fin ρ.atoms.length := ⟨e, he⟩
      have h1 : (⟨atom.1, α.fst_mem_vars hatom⟩ : {v // v ∈ α.vars}) =
          ⟨f (ρ.atoms[eF]).1, α.fst_mem_vars (f.map_atoms _ (List.getElem_mem eF.isLt))⟩ :=
        Subtype.ext (congrArg Prod.fst heq).symm
      have h2 : (⟨atom.2.2, α.snd_mem_vars hatom⟩ : {v // v ∈ α.vars}) =
          ⟨f (ρ.atoms[eF]).2.2, α.snd_mem_vars (f.map_atoms _ (List.getElem_mem eF.isLt))⟩ :=
        Subtype.ext (congrArg (fun p ↦ p.2.2) heq).symm
      exact ⟨⟨tag eF, tag_mem_tagSubtree hTD.isTree tag eF⟩,
        h1 ▸ hTD.fst_mem_bag eF, h2 ▸ hTD.snd_mem_bag eF⟩
  -- Step 2: Deduce global variable and adjacency coverage over `tagSubtree` from `hnoiso`.
  refine hTD.restrict_to_tagImage hρ ?_ ?_
  · ext ⟨x, hx⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; rw [mem_vars_iff] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨atom, hatom, rfl | rfl⟩
    · obtain ⟨atom, hatom, hxy | hxy⟩ := hnoiso i <;> obtain ⟨t, ht₁, ht₂⟩ := hcov_atom atom hatom
      · have hx1 : (⟨α.outVars i, α.outVars_mem_vars i⟩ : {v // v ∈ α.vars}) =
            ⟨atom.1, α.fst_mem_vars hatom⟩ := Subtype.ext hxy
        exact ⟨t, hx1 ▸ ht₁⟩
      · have hx2 : (⟨α.outVars i, α.outVars_mem_vars i⟩ : {v // v ∈ α.vars}) =
            ⟨atom.2.2, α.snd_mem_vars hatom⟩ := Subtype.ext hxy
        exact ⟨t, hx2 ▸ ht₂⟩
    · exact let ⟨t, ht₁, _⟩ := hcov_atom atom hatom; ⟨t, ht₁⟩
    · exact let ⟨t, _, ht₂⟩ := hcov_atom atom hatom; ⟨t, ht₂⟩
  · intro u v huv; rw [Combinatorics.Multigraph.adj_iff] at huv; obtain ⟨_, e, he⟩ := huv
    obtain ⟨t, ht₁, ht₂⟩ := hcov_atom α.atoms[e] (List.getElem_mem e.isLt)
    rw [toMultigraph_ends, Sym2.eq_iff] at he
    rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨t, (Subtype.ext (congrArg Subtype.val hu)).symm ▸ ht₁,
        (Subtype.ext (congrArg Subtype.val hv)).symm ▸ ht₂⟩
    · exact ⟨t, (Subtype.ext (congrArg Subtype.val hv)).symm ▸ ht₂,
        (Subtype.ext (congrArg Subtype.val hu)).symm ▸ ht₁⟩

/-- A *fine tagged tree decomposition* of `α` along `f : ρ.Hom α` with root `r` is a tagged tree
decomposition `(T, bag, tag)` such that `(T, bag, r)` is a fine tree decomposition of
`α.toMultigraph.toSimpleGraph`. -/
def IsFineTaggedTreeDecomposition {ρ : C2RPQ Var₁ A n} {α : C2RPQ Var₂ A n} (f : ρ.Hom α)
    {I : Type w} (T : SimpleGraph I) (bag : I → Set {v : Var₂ // v ∈ α.vars})
    (tag : Fin ρ.atoms.length → I) (r : I) : Prop :=
  TaggedTreeDecomposition f T bag tag ∧
    α.toMultigraph.toSimpleGraph.IsFineTreeDecomposition T bag r

section FineTaggedTDAPI

variable {ρ : C2RPQ Var₁ A n} {α : C2RPQ Var₂ A n} {f : ρ.Hom α}
  {I : Type w} {T : SimpleGraph I} {bag : I → Set {v : Var₂ // v ∈ α.vars}}
  {tag : Fin ρ.atoms.length → I} {r : I}

/-- Definitional unfolding of `C2RPQ.IsFineTaggedTreeDecomposition`. -/
theorem isFineTaggedTreeDecomposition_def (f : ρ.Hom α) (T : SimpleGraph I)
    (bag : I → Set {v : Var₂ // v ∈ α.vars}) (tag : Fin ρ.atoms.length → I) (r : I) :
    IsFineTaggedTreeDecomposition f T bag tag r = (TaggedTreeDecomposition f T bag tag ∧
      α.toMultigraph.toSimpleGraph.IsFineTreeDecomposition T bag r) := by rfl

/-- Characterization of `C2RPQ.IsFineTaggedTreeDecomposition` in terms of `TaggedTreeDecomposition`
and `SimpleGraph.IsFineTreeDecomposition`. -/
@[simp, grind =]
theorem isFineTaggedTreeDecomposition_iff :
    IsFineTaggedTreeDecomposition f T bag tag r ↔ TaggedTreeDecomposition f T bag tag ∧
      α.toMultigraph.toSimpleGraph.IsFineTreeDecomposition T bag r := by rfl

/-- Extract the underlying `TaggedTreeDecomposition` from `IsFineTaggedTreeDecomposition`. -/
theorem IsFineTaggedTreeDecomposition.taggedTreeDecomposition
    (h : IsFineTaggedTreeDecomposition f T bag tag r) : TaggedTreeDecomposition f T bag tag := h.1

/-- Extract `SimpleGraph.IsFineTreeDecomposition` from `IsFineTaggedTreeDecomposition`. -/
theorem IsFineTaggedTreeDecomposition.isFineTreeDecomposition
    (h : IsFineTaggedTreeDecomposition f T bag tag r) :
    α.toMultigraph.toSimpleGraph.IsFineTreeDecomposition T bag r := h.2

end FineTaggedTDAPI

/-- Every query `α` with `α.HasTreewidthLe k` admits a fine tagged tree decomposition of width
at most `k` on `Fin m` along any homomorphism `f : ρ.Hom α`. -/
theorem IsFineTaggedTreeDecomposition.exists_of_hasTreewidthLe {ρ : C2RPQ Var₁ A n}
    {α : C2RPQ Var₂ A n} (f : ρ.Hom α) {k : ℕ} (hα : α.HasTreewidthLe k) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set {v : Var₂ // v ∈ α.vars})
      (tag : Fin ρ.atoms.length → Fin m) (r : Fin m),
      IsFineTaggedTreeDecomposition f T bag tag r ∧
        α.toMultigraph.IsTreeDecompositionOfWidthLe T bag k := by
  rw [hasTreewidthLe_iff, Combinatorics.Multigraph.hasTreewidthLe_iff] at hα
  obtain ⟨m, T, bag, r, hfine, hwidth⟩ := hα.exists_isFine
  obtain ⟨tag, htag⟩ := TaggedTreeDecomposition.exists_of_isTreeDecomposition f
    ((Combinatorics.Multigraph.isTreeDecomposition_iff).mpr hfine.isTreeDecomposition)
  exact ⟨m, T, bag, tag, r, ⟨htag, hfine⟩,
    (Combinatorics.Multigraph.isTreeDecompositionOfWidthLe_iff).mpr hwidth⟩

/-- A width-`≤ k` *tagged path decomposition* of `γ` consists of a width-`≤ k` path decomposition
`bag : Fin m → Set {v : Var // v ∈ γ.vars}` of `γ.toMultigraph` together with an atom-tagging map
`tag : Fin γ.atoms.length → Fin m` assigning each atom to a bag containing both of its endpoints.
-/
def TaggedPathDecomposition (γ : C2RPQ Var A n) {m : ℕ}
    (bag : Fin m → Set {v : Var // v ∈ γ.vars}) (tag : Fin γ.atoms.length → Fin m)
    (k : ℕ) : Prop :=
  γ.toMultigraph.IsPathDecompositionOfWidthLe bag k ∧ ∀ e : Fin γ.atoms.length,
    ⟨(γ.atoms[e]).1, γ.fst_mem_vars (List.getElem_mem e.isLt)⟩ ∈ bag (tag e) ∧
    ⟨(γ.atoms[e]).2.2, γ.snd_mem_vars (List.getElem_mem e.isLt)⟩ ∈ bag (tag e)

section TaggedPathAPI

variable {γ : C2RPQ Var A n} {m : ℕ} {bag : Fin m → Set {v : Var // v ∈ γ.vars}}
  {tag : Fin γ.atoms.length → Fin m} {k : ℕ}

/-- Definitional unfolding of `C2RPQ.TaggedPathDecomposition`. -/
theorem taggedPathDecomposition_def (γ : C2RPQ Var A n) (bag : Fin m → Set {v : Var // v ∈ γ.vars})
    (tag : Fin γ.atoms.length → Fin m) (k : ℕ) :
    TaggedPathDecomposition γ bag tag k = (γ.toMultigraph.IsPathDecompositionOfWidthLe bag k ∧
      ∀ e : Fin γ.atoms.length,
        ⟨(γ.atoms[e]).1, γ.fst_mem_vars (List.getElem_mem e.isLt)⟩ ∈ bag (tag e) ∧
        ⟨(γ.atoms[e]).2.2, γ.snd_mem_vars (List.getElem_mem e.isLt)⟩ ∈ bag (tag e)) := by rfl

/-- Characterization of `C2RPQ.TaggedPathDecomposition` by underlying width-`≤ k` path
decomposition and endpoint inclusion in every tagged bag. -/
@[grind =]
theorem taggedPathDecomposition_iff :
    TaggedPathDecomposition γ bag tag k ↔ γ.toMultigraph.IsPathDecompositionOfWidthLe bag k ∧
      ∀ e : Fin γ.atoms.length,
        ⟨(γ.atoms[e]).1, γ.fst_mem_vars (List.getElem_mem e.isLt)⟩ ∈ bag (tag e) ∧
        ⟨(γ.atoms[e]).2.2, γ.snd_mem_vars (List.getElem_mem e.isLt)⟩ ∈ bag (tag e) := by rfl

/-- Extract the underlying width-`≤ k` path decomposition from `TaggedPathDecomposition`. -/
theorem TaggedPathDecomposition.isPathDecompositionOfWidthLe
    (h : TaggedPathDecomposition γ bag tag k) :
    γ.toMultigraph.IsPathDecompositionOfWidthLe bag k := h.1

/-- Monotonicity of `TaggedPathDecomposition` in the width bound `k`. -/
theorem TaggedPathDecomposition.mono {l : ℕ} (h : TaggedPathDecomposition γ bag tag k)
    (hkl : k ≤ l) : TaggedPathDecomposition γ bag tag l := by
  have h1 := (SimpleGraph.isPathDecompositionOfWidthLe_iff).mp
    ((Combinatorics.Multigraph.isPathDecompositionOfWidthLe_iff).mp h.1)
  refine ⟨(Combinatorics.Multigraph.isPathDecompositionOfWidthLe_iff).mpr ?_, h.2⟩
  rw [SimpleGraph.isPathDecompositionOfWidthLe_iff]
  exact ⟨h1.1, fun i ↦ ⟨(h1.2 i).1, (h1.2 i).2.trans (Nat.add_le_add_right hkl 1)⟩⟩

/-- Every `TaggedPathDecomposition` induces a `TaggedTreeDecomposition` over `pathGraph m` along
`Hom.id γ`. -/
theorem TaggedPathDecomposition.toTaggedTreeDecomposition
    (h : TaggedPathDecomposition γ bag tag k) :
    TaggedTreeDecomposition (Hom.id γ) (SimpleGraph.pathGraph m) bag tag := by
  have h1 := (SimpleGraph.isPathDecompositionOfWidthLe_iff).mp
    ((Combinatorics.Multigraph.isPathDecompositionOfWidthLe_iff).mp h.1)
  exact ⟨Combinatorics.Multigraph.isPathDecomposition_iff_isTreeDecomposition_pathGraph.mp
    ((Combinatorics.Multigraph.isPathDecomposition_iff).mpr h1.1),
    fun e ↦ by simpa [Hom.id_apply] using h.2 e⟩

end TaggedPathAPI

/-- Every query `γ` satisfying `γ.HasPathwidthLe k` admits a width-`≤ k` tagged path
decomposition. -/
theorem TaggedPathDecomposition.exists_of_hasPathwidthLe {γ : C2RPQ Var A n} {k : ℕ}
    (hγ : γ.HasPathwidthLe k) :
    ∃ (m : ℕ) (bag : Fin m → Set {v : Var // v ∈ γ.vars})
      (tag : Fin γ.atoms.length → Fin m), TaggedPathDecomposition γ bag tag k := by
  rw [hasPathwidthLe_iff, Combinatorics.Multigraph.hasPathwidthLe_iff,
    SimpleGraph.hasPathwidthLe_iff] at hγ
  obtain ⟨m, bag, hPW⟩ := hγ
  have hPWm : γ.toMultigraph.IsPathDecomposition bag :=
    (Combinatorics.Multigraph.isPathDecomposition_iff).mpr
      ((SimpleGraph.isPathDecompositionOfWidthLe_iff).mp hPW).1
  have hex : ∀ e : Fin γ.atoms.length, ∃ i : Fin m,
      ⟨(γ.atoms[e]).1, γ.fst_mem_vars (List.getElem_mem e.isLt)⟩ ∈ bag i ∧
      ⟨(γ.atoms[e]).2.2, γ.snd_mem_vars (List.getElem_mem e.isLt)⟩ ∈ bag i := fun e ↦
    Combinatorics.Multigraph.IsPathDecomposition.exists_bag_of_isLink hPWm
      (e := e) (by rw [Combinatorics.Multigraph.isLink_iff, toMultigraph_ends])
  exact ⟨m, bag, fun e ↦ Classical.choose (hex e),
    (Combinatorics.Multigraph.isPathDecompositionOfWidthLe_iff).mpr hPW,
    fun e ↦ Classical.choose_spec (hex e)⟩

end TaggedDecompositions

/-! ### Induced Bag-Variable Paths and Acyclic Exit Uniqueness -/

section InducedPaths

variable {Var₁ : Type u₁} {Var₂ : Type u₂} {A : Type v} {n : ℕ}

/-- An undirected atom walk in `ρ`, traversing each atom `e : Fin ρ.atoms.length` in either the
forward or backward orientation via `ρ.toMultigraph.IsLink e u v`. -/
inductive AtomWalk (ρ : C2RPQ Var₁ A n) :
    {x : Var₁ // x ∈ ρ.vars} → {x : Var₁ // x ∈ ρ.vars} → Type u₁
  /-- Empty atom walk at a variable `u`. -/
  | nil (u : {x : Var₁ // x ∈ ρ.vars}) : AtomWalk ρ u u
  /-- Prepend an atom link `e` from `u` to `v` onto a walk from `v` to `w`. -/
  | cons {u v w : {x : Var₁ // x ∈ ρ.vars}} (e : Fin ρ.atoms.length)
      (he : ρ.toMultigraph.IsLink e u v) (rest : AtomWalk ρ v w) : AtomWalk ρ u w

section InducedPathDefs

variable {ρ : C2RPQ Var₁ A n} {α : C2RPQ Var₂ A n} {f : ρ.Hom α}
  {I : Type w} {T : SimpleGraph I} {bag : I → Set {v : Var₂ // v ∈ α.vars}}
  {tag : Fin ρ.atoms.length → I}

/-- A path of `(bag, variable)` pairs `(I × {v : Var₂ // v ∈ α.vars})` inside a tagged tree
decomposition `(T, bag, tag)` of `f : ρ.Hom α`, such that every pair belongs to its bag and every
step either moves along an edge of `T` preserving the variable or stays within the same bag. -/
structure InducedPath (hTD : TaggedTreeDecomposition f T bag tag) : Type (max u₂ w) where
  /-- Sequence of `(bag, variable)` pairs along the path. -/
  pairs : List (I × {v : Var₂ // v ∈ α.vars})
  /-- The sequence of pairs is nonempty. -/
  nonempty : pairs ≠ []
  /-- Every pair `(t, z)` satisfies `z ∈ bag t`. -/
  mem_bag : ∀ p ∈ pairs, p.2 ∈ bag p.1
  /-- Each consecutive transition either moves along a tree edge preserving the variable or stays
  within the same bag. -/
  step_valid :
    pairs.IsChain fun p q ↦ (T.Adj p.1 q.1 ∧ p.2 = q.2) ∨ p.1 = q.1

/-- The link between bags `b₁` and `b₂` at variable `z` in a tagged tree decomposition: the
interior vertices of the unique tree path from `b₁` to `b₂`, each paired with `z`. -/
noncomputable def InducedPath.link (hTD : TaggedTreeDecomposition f T bag tag)
    (b₁ b₂ : I) (z : {v : Var₂ // v ∈ α.vars}) :
    List (I × {v : Var₂ // v ∈ α.vars}) :=
  (hTD.isTree.uniquePath b₁ b₂).support.tail.dropLast.map fun t ↦ (t, z)

/-- Definitional unfolding of `C2RPQ.InducedPath.link`. -/
theorem InducedPath.link_def (hTD : TaggedTreeDecomposition f T bag tag)
    (b₁ b₂ : I) (z : {v : Var₂ // v ∈ α.vars}) :
    InducedPath.link hTD b₁ b₂ z =
      (hTD.isTree.uniquePath b₁ b₂).support.tail.dropLast.map fun t ↦ (t, z) := by rfl

/-- The link from a tree node `b` to itself is empty. -/
@[simp]
theorem InducedPath.link_self (hTD : TaggedTreeDecomposition f T bag tag)
    (b : I) (z : {v : Var₂ // v ∈ α.vars}) :
    InducedPath.link hTD b b z = [] := by
  rw [InducedPath.link_def, hTD.isTree.uniquePath_self]; rfl

/-- Adjacent tree nodes have an empty link. -/
theorem InducedPath.link_of_adj (hTD : TaggedTreeDecomposition f T bag tag)
    {b₁ b₂ : I} (hadj : T.Adj b₁ b₂) (z : {v : Var₂ // v ∈ α.vars}) :
    InducedPath.link hTD b₁ b₂ z = [] := by
  have hp : hTD.isTree.uniquePath b₁ b₂ = SimpleGraph.Walk.cons hadj .nil := by
    symm; refine hTD.isTree.uniquePath_eq_of_isPath ?_
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
    exact List.nodup_cons.mpr ⟨by simp [hadj.ne], List.nodup_singleton _⟩
  rw [InducedPath.link_def, hp]; rfl

private lemma mem_bag_uniquePath_support (hTD : TaggedTreeDecomposition f T bag tag) {b₁ b₂ : I}
    {z : {v : Var₂ // v ∈ α.vars}} (hb₁ : z ∈ bag b₁) (hb₂ : z ∈ bag b₂) :
    ∀ t ∈ (hTD.isTree.uniquePath b₁ b₂).support, z ∈ bag t := fun _ ht ↦
  (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
    (hTD.isTreeDecomposition.preconnected_fiber z))
    hb₁ hb₂ (hTD.isTree.uniquePath_isPath b₁ b₂) ht

private lemma link_mem_bag (hTD : TaggedTreeDecomposition f T bag tag) {b₁ b₂ : I}
    {z : {v : Var₂ // v ∈ α.vars}} (hb₁ : z ∈ bag b₁) (hb₂ : z ∈ bag b₂) :
    ∀ p ∈ InducedPath.link hTD b₁ b₂ z, p.2 ∈ bag p.1 := by
  intro p hp; rw [InducedPath.link_def, List.mem_map] at hp; obtain ⟨t, ht, rfl⟩ := hp
  exact mem_bag_uniquePath_support hTD hb₁ hb₂ t
    (List.mem_of_mem_tail (List.mem_of_mem_dropLast ht))

private lemma link_bracket_isChain (hTD : TaggedTreeDecomposition f T bag tag)
    (b₁ b₂ : I) (z : {v : Var₂ // v ∈ α.vars}) :
    ([(b₁, z)] ++ InducedPath.link hTD b₁ b₂ z ++ [(b₂, z)]).IsChain
      fun p q ↦ (T.Adj p.1 q.1 ∧ p.2 = q.2) ∨ p.1 = q.1 := by
  by_cases h : b₁ = b₂
  · subst h; rw [InducedPath.link_self]; exact .cons_cons (Or.inr rfl) (.singleton _)
  · set p := hTD.isTree.uniquePath b₁ b₂
    cases hp : p with
    | nil => exact (h rfl).elim
    | @cons _ c _ hac q =>
      have hdrop : q.support.dropLast ++ [b₂] = q.support := by
        have h' := List.dropLast_append_getLast q.support_ne_nil
        rwa [q.getLast_support] at h'
      have heq : [(b₁, z)] ++ InducedPath.link hTD b₁ b₂ z ++ [(b₂, z)] =
          p.support.map fun t ↦ (t, z) := by
        rw [InducedPath.link_def]
        change [(b₁, z)] ++ p.support.tail.dropLast.map (fun t ↦ (t, z)) ++ [(b₂, z)] = _
        rw [hp, SimpleGraph.Walk.support_cons, List.tail_cons, List.map_cons,
          List.singleton_append, List.cons_append, ← List.map_singleton (f := fun t ↦ (t, z)),
          ← List.map_append, hdrop]
      rw [heq]
      exact List.isChain_map_of_isChain (fun t ↦ (t, z)) (fun _ _ h' ↦ Or.inl ⟨h', rfl⟩)
        (SimpleGraph.Walk.isChain_adj_support p)

private lemma isChain_append_of_overlap {α' : Type*} {R : α' → α' → Prop}
    {l₁ l₂ : List α'} {x : α'} (h₁ : (l₁ ++ [x]).IsChain R) (h₂ : (x :: l₂).IsChain R) :
    (l₁ ++ x :: l₂).IsChain R := by
  rw [← List.singleton_append, ← List.append_assoc]
  refine h₁.append h₂.tail fun a ha b hb ↦ ?_
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at ha
  cases ha; cases l₂ with
  | nil => cases hb
  | cons y ys =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
    exact (List.isChain_cons_cons.mp h₂).1

private noncomputable def inducedPairsAux (hTD : TaggedTreeDecomposition f T bag tag) :
    {u v w : {x : Var₁ // x ∈ ρ.vars}} → (e : Fin ρ.atoms.length) →
      ρ.toMultigraph.IsLink e u v → AtomWalk ρ v w → List (I × {v : Var₂ // v ∈ α.vars})
  | u, v, _, e, _, .nil _ => [(tag e, f.mapVar u), (tag e, f.mapVar v)]
  | u, v, _, e, _, .cons e₂ he₂ rest' =>
      [(tag e, f.mapVar u), (tag e, f.mapVar v)] ++
        InducedPath.link hTD (tag e) (tag e₂) (f.mapVar v) ++ inducedPairsAux hTD e₂ he₂ rest'

private lemma inducedPairsAux_eq_cons (hTD : TaggedTreeDecomposition f T bag tag)
    {u v w : {x : Var₁ // x ∈ ρ.vars}} (e : Fin ρ.atoms.length)
    (he : ρ.toMultigraph.IsLink e u v) (rest : AtomWalk ρ v w) :
    ∃ tail, inducedPairsAux hTD e he rest = (tag e, f.mapVar u) :: tail := by
  cases rest <;> exact ⟨_, rfl⟩

private lemma inducedPairsAux_ne_nil (hTD : TaggedTreeDecomposition f T bag tag)
    {u v w : {x : Var₁ // x ∈ ρ.vars}} (e : Fin ρ.atoms.length)
    (he : ρ.toMultigraph.IsLink e u v) (rest : AtomWalk ρ v w) :
    inducedPairsAux hTD e he rest ≠ [] := by cases rest <;> simp [inducedPairsAux]

private lemma inducedPairsAux_mem_bag (hTD : TaggedTreeDecomposition f T bag tag)
    {u v w : {x : Var₁ // x ∈ ρ.vars}} (e : Fin ρ.atoms.length)
    (he : ρ.toMultigraph.IsLink e u v) (rest : AtomWalk ρ v w) :
    ∀ p ∈ inducedPairsAux hTD e he rest, p.2 ∈ bag p.1 := by
  induction rest generalizing u e with
  | nil _ =>
    intro p hp; have hl := hTD.mapVar_mem_bag_of_isLink he
    simp only [inducedPairsAux, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> [exact hl.1; exact hl.2]
  | @cons v v' _ e₂ he₂ rest' ih =>
    intro p hp; have hl₁ := hTD.mapVar_mem_bag_of_isLink he
    have hl₂ := hTD.mapVar_mem_bag_of_isLink he₂
    simp only [inducedPairsAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((rfl | rfl) | hlink) | hrest
    · exact hl₁.1
    · exact hl₁.2
    · exact link_mem_bag hTD hl₁.2 hl₂.1 p hlink
    · exact ih e₂ he₂ p hrest

private lemma inducedPairsAux_isChain (hTD : TaggedTreeDecomposition f T bag tag)
    {u v w : {x : Var₁ // x ∈ ρ.vars}} (e : Fin ρ.atoms.length)
    (he : ρ.toMultigraph.IsLink e u v) (rest : AtomWalk ρ v w) :
    (inducedPairsAux hTD e he rest).IsChain fun p q ↦ (T.Adj p.1 q.1 ∧ p.2 = q.2) ∨ p.1 = q.1 := by
  induction rest generalizing u e with
  | nil _ => exact .cons_cons (Or.inr rfl) (.singleton _)
  | @cons v v' _ e₂ he₂ rest' ih =>
    obtain ⟨tl, htl⟩ := inducedPairsAux_eq_cons hTD e₂ he₂ rest'
    have hmid := isChain_append_of_overlap
      (link_bracket_isChain hTD (tag e) (tag e₂) (f.mapVar v)) (htl ▸ ih e₂ he₂)
    have hrew : inducedPairsAux hTD e he (.cons e₂ he₂ rest') =
        (tag e, f.mapVar u) ::
          (([(tag e, f.mapVar v)] ++ InducedPath.link hTD (tag e) (tag e₂) (f.mapVar v)) ++
            (tag e₂, f.mapVar v) :: tl) := by simp [inducedPairsAux, htl]
    rw [hrew]; exact .cons_cons (Or.inr rfl) hmid

/-- Construct the induced path of `(I × {v : Var₂ // v ∈ α.vars})` pairs from a nonempty atom walk
starting with atom `e` (`IsLink e u v`) followed by `rest : AtomWalk ρ v w`, concatenating
`[(tag e, f.mapVar u), (tag e, f.mapVar v)]` and bridging consecutive atom tags with
`InducedPath.link`. -/
noncomputable def InducedPath.ofAtomWalk (hTD : TaggedTreeDecomposition f T bag tag)
    {u v w : {x : Var₁ // x ∈ ρ.vars}} (e : Fin ρ.atoms.length)
    (he : ρ.toMultigraph.IsLink e u v) (rest : AtomWalk ρ v w) : InducedPath hTD where
  pairs := inducedPairsAux hTD e he rest
  nonempty := inducedPairsAux_ne_nil hTD e he rest
  mem_bag := inducedPairsAux_mem_bag hTD e he rest
  step_valid := inducedPairsAux_isChain hTD e he rest

/-- Pair list of `InducedPath.ofAtomWalk` on a single-atom walk `AtomWalk.nil v`. -/
@[simp]
theorem InducedPath.ofAtomWalk_nil_pairs (hTD : TaggedTreeDecomposition f T bag tag)
    {u v : {x : Var₁ // x ∈ ρ.vars}} (e : Fin ρ.atoms.length)
    (he : ρ.toMultigraph.IsLink e u v) :
    (InducedPath.ofAtomWalk hTD e he (.nil v)).pairs =
      [(tag e, f.mapVar u), (tag e, f.mapVar v)] := by rfl

/-- Recursive unfolding of the pair list of `InducedPath.ofAtomWalk` on a `.cons` walk. -/
theorem InducedPath.ofAtomWalk_cons_pairs (hTD : TaggedTreeDecomposition f T bag tag)
    {u v v' w : {x : Var₁ // x ∈ ρ.vars}} (e : Fin ρ.atoms.length)
    (he : ρ.toMultigraph.IsLink e u v) (e₂ : Fin ρ.atoms.length)
    (he₂ : ρ.toMultigraph.IsLink e₂ v v') (rest : AtomWalk ρ v' w) :
    (InducedPath.ofAtomWalk hTD e he (.cons e₂ he₂ rest)).pairs =
      [(tag e, f.mapVar u), (tag e, f.mapVar v)] ++
        InducedPath.link hTD (tag e) (tag e₂) (f.mapVar v) ++
        (InducedPath.ofAtomWalk hTD e₂ he₂ rest).pairs := by rfl

/-- The head pair of `InducedPath.ofAtomWalk hTD e he rest` is `(tag e, f.mapVar u)`. -/
theorem InducedPath.ofAtomWalk_head (hTD : TaggedTreeDecomposition f T bag tag)
    {u v w : {x : Var₁ // x ∈ ρ.vars}} (e : Fin ρ.atoms.length)
    (he : ρ.toMultigraph.IsLink e u v) (rest : AtomWalk ρ v w) :
    (InducedPath.ofAtomWalk hTD e he rest).pairs.head
        (InducedPath.ofAtomWalk hTD e he rest).nonempty = (tag e, f.mapVar u) := by
  cases rest <;> rfl

/-- Predicate asserting that an induced path `P` *leaves* bag `b` at variable `z`, meaning there is
a position `i` where `P.pairs[i] = (b, z)` and either `i` is the last position or `P.pairs[i + 1]`
lies in a different bag. -/
def InducedPath.Leaves {hTD : TaggedTreeDecomposition f T bag tag}
    (P : InducedPath hTD) (b : I) (z : {v : Var₂ // v ∈ α.vars}) : Prop :=
  ∃ (i : ℕ) (hi : i < P.pairs.length),
    P.pairs[i] = (b, z) ∧ ∀ (hi' : i + 1 < P.pairs.length), (P.pairs[i + 1]).1 ≠ b

/-- Definitional unfolding of `C2RPQ.InducedPath.Leaves`. -/
theorem InducedPath.leaves_def {hTD : TaggedTreeDecomposition f T bag tag}
    (P : InducedPath hTD) (b : I) (z : {v : Var₂ // v ∈ α.vars}) :
    P.Leaves b z =
      ∃ (i : ℕ) (hi : i < P.pairs.length),
        P.pairs[i] = (b, z) ∧ ∀ (hi' : i + 1 < P.pairs.length), (P.pairs[i + 1]).1 ≠ b := by rfl

/-- Characterization of `C2RPQ.InducedPath.Leaves` by the exit index condition on `P.pairs`. -/
@[grind =]
theorem InducedPath.leaves_iff {hTD : TaggedTreeDecomposition f T bag tag}
    {P : InducedPath hTD} {b : I} {z : {v : Var₂ // v ∈ α.vars}} :
    P.Leaves b z ↔
      ∃ (i : ℕ) (hi : i < P.pairs.length),
        P.pairs[i] = (b, z) ∧ ∀ (hi' : i + 1 < P.pairs.length), (P.pairs[i + 1]).1 ≠ b := by rfl

/-- When an induced path leaves bag `b` at `z` at non-final step `i`, the next bag is `T`-adjacent
to `b` and the variable `z` is preserved into the next bag. -/
theorem InducedPath.leaves_step_adj {hTD : TaggedTreeDecomposition f T bag tag}
    {P : InducedPath hTD} {b : I} {z : {v : Var₂ // v ∈ α.vars}}
    {i : ℕ} (hi : i + 1 < P.pairs.length) (hcur : P.pairs[i] = (b, z))
    (hne : (P.pairs[i + 1]).1 ≠ b) :
    T.Adj b (P.pairs[i + 1]).1 ∧ (P.pairs[i + 1]).2 = z := by
  have hrel := List.isChain_iff_getElem.mp P.step_valid i hi; rw [hcur] at hrel
  rcases hrel with ⟨hadj, hvar⟩ | heq
  · exact ⟨hadj, hvar.symm⟩
  · exact (hne heq.symm).elim

/-- An induced path `P` is *acyclic* if no two positions at distance at least `2` share the same
bag (`i + 2 ≤ j` implies `(P.pairs[i]).1 ≠ (P.pairs[j]).1`). -/
def InducedPath.IsAcyclic {hTD : TaggedTreeDecomposition f T bag tag}
    (P : InducedPath hTD) : Prop :=
  ∀ ⦃i j : ℕ⦄ (hij : i + 2 ≤ j) (hj : j < P.pairs.length),
    (P.pairs[i]'(by omega)).1 ≠ (P.pairs[j]'hj).1

/-- Definitional unfolding of `C2RPQ.InducedPath.IsAcyclic`. -/
theorem InducedPath.isAcyclic_def {hTD : TaggedTreeDecomposition f T bag tag}
    (P : InducedPath hTD) :
    P.IsAcyclic =
      ∀ ⦃i j : ℕ⦄ (hij : i + 2 ≤ j) (hj : j < P.pairs.length),
        (P.pairs[i]'(by omega)).1 ≠ (P.pairs[j]'hj).1 := by rfl

/-- Characterization of `C2RPQ.InducedPath.IsAcyclic` by bag non-equality at index distance
at least `2`. -/
@[grind =]
theorem InducedPath.isAcyclic_iff {hTD : TaggedTreeDecomposition f T bag tag}
    {P : InducedPath hTD} :
    P.IsAcyclic ↔
      ∀ ⦃i j : ℕ⦄ (hij : i + 2 ≤ j) (hj : j < P.pairs.length),
        (P.pairs[i]'(by omega)).1 ≠ (P.pairs[j]'hj).1 := by rfl

/-- Every single-atom induced path is acyclic (including self-loop atoms). -/
theorem InducedPath.ofAtomWalk_single_isAcyclic (hTD : TaggedTreeDecomposition f T bag tag)
    {u v : {x : Var₁ // x ∈ ρ.vars}} (e : Fin ρ.atoms.length)
    (he : ρ.toMultigraph.IsLink e u v) :
    (InducedPath.ofAtomWalk hTD e he (.nil v)).IsAcyclic := by
  intro i j hij hj; simp only [ofAtomWalk_nil_pairs, List.length_cons, List.length_nil] at hj
  omega

/-- An acyclic induced path leaves any bag `b` at most at one variable `z`. -/
theorem InducedPath.IsAcyclic.unique_leaves {hTD : TaggedTreeDecomposition f T bag tag}
    {P : InducedPath hTD} (hP : P.IsAcyclic) {b : I} {z₁ z₂ : {v : Var₂ // v ∈ α.vars}}
    (h₁ : P.Leaves b z₁) (h₂ : P.Leaves b z₂) : z₁ = z₂ := by
  obtain ⟨i, hi, hpi, hni⟩ := h₁; obtain ⟨j, hj, hpj, hnj⟩ := h₂
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases h1 : j = i + 1
    · subst h1; exact (hni hj (by simp [hpj])).elim
    · exact (hP (i := i) (j := j) (by omega) hj (by simp [hpi, hpj])).elim
  · exact congrArg Prod.snd (hpi.symm.trans hpj)
  · by_cases h1 : i = j + 1
    · subst h1; exact (hnj hi (by simp [hpi])).elim
    · exact (hP (i := j) (j := i) (by omega) hi (by simp [hpi, hpj])).elim

end InducedPathDefs

end InducedPaths

/-! ### Concrete Positive Witnesses -/

section Witnesses

private lemma coauth_atoms :
    coauthorChainQuery.atoms =
      [(0, {[TwoWayLetter.fwd .adv]}, 1), (1, {[TwoWayLetter.fwd .coauth]}, 2)] := rfl

private lemma coauth_vars_0 : (0 : Fin 3) ∈ coauthorChainQuery.vars :=
  (by rfl : coauthorChainQuery.outVars 0 = 0) ▸ coauthorChainQuery.outVars_mem_vars 0

private lemma coauth_vars_1 : (1 : Fin 3) ∈ coauthorChainQuery.vars :=
  coauthorChainQuery.snd_mem_vars (atom := (0, {[TwoWayLetter.fwd .adv]}, 1))
    (by rw [coauth_atoms]; simp)

private lemma coauth_vars_2 : (2 : Fin 3) ∈ coauthorChainQuery.vars :=
  (by rfl : coauthorChainQuery.outVars 1 = 2) ▸ coauthorChainQuery.outVars_mem_vars 1

private lemma coauth_atoms_len : coauthorChainQuery.atoms.length = 2 := by
  rw [coauth_atoms]; rfl

private def coauthBag : Fin 3 → Set {v : Fin 3 // v ∈ coauthorChainQuery.vars}
  | 0 => {⟨0, coauth_vars_0⟩, ⟨1, coauth_vars_1⟩}
  | 1 => {⟨1, coauth_vars_1⟩}
  | 2 => {⟨1, coauth_vars_1⟩, ⟨2, coauth_vars_2⟩}

private def coauthTag (e : Fin coauthorChainQuery.atoms.length) : Fin 3 :=
  if e.val = 0 then 0 else 2

private lemma coauth_pathGraph3_isTreeDecomp :
    coauthorChainQuery.toMultigraph.IsTreeDecomposition (SimpleGraph.pathGraph 3) coauthBag := by
  rw [← Combinatorics.Multigraph.isPathDecomposition_iff_isTreeDecomposition_pathGraph,
    Combinatorics.Multigraph.isPathDecomposition_iff, SimpleGraph.isPathDecomposition_iff]
  refine ⟨by decide, ?_, ?_, ?_⟩
  -- Step 1: Cover all variables of `coauthorChainQuery`.
  · ext ⟨x, _⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases x <;> [exact ⟨0, by simp [coauthBag]⟩; exact ⟨1, by simp [coauthBag]⟩;
      exact ⟨2, by simp [coauthBag]⟩]
  -- Step 2: Cover all edges of `coauthorChainQuery.toMultigraph`.
  · rintro ⟨x, _⟩ ⟨y, _⟩ hadj
    rw [Combinatorics.Multigraph.toSimpleGraph_adj, Combinatorics.Multigraph.adj_iff] at hadj
    obtain ⟨_, ⟨e, he_lt⟩, he⟩ := hadj; rw [coauth_atoms_len] at he_lt; rw [toMultigraph_ends] at he
    rcases e with _ | _ | e
    · simp only [coauth_atoms, Sym2.eq_iff, Fin.getElem_fin,
        List.getElem_cons_zero] at he
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have hx : (0 : Fin 3) = x := congrArg Subtype.val h₁
        have hy : (1 : Fin 3) = y := congrArg Subtype.val h₂
        subst hx hy; exact ⟨0, by simp [coauthBag]⟩
      · have hx : (1 : Fin 3) = x := congrArg Subtype.val h₂
        have hy : (0 : Fin 3) = y := congrArg Subtype.val h₁
        subst hx hy; exact ⟨0, by simp [coauthBag]⟩
    · simp only [coauth_atoms, Sym2.eq_iff, Fin.getElem_fin, List.getElem_cons_succ,
        List.getElem_cons_zero] at he
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have hx : (1 : Fin 3) = x := congrArg Subtype.val h₁
        have hy : (2 : Fin 3) = y := congrArg Subtype.val h₂
        subst hx hy; exact ⟨2, by simp [coauthBag]⟩
      · have hx : (2 : Fin 3) = x := congrArg Subtype.val h₂
        have hy : (1 : Fin 3) = y := congrArg Subtype.val h₁
        subst hx hy; exact ⟨2, by simp [coauthBag]⟩
    · omega
  -- Step 3: Verify the interval intersection property across `0, 1, 2`.
  · intro i j l hij hjl ⟨x, hx⟩ ⟨hx₁, hx₂⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first
      | exact hx₁ | exact hx₂ | exact absurd hij (by decide) | exact absurd hjl (by decide)
      | (simp only [coauthBag, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
          at hx₁ hx₂ ⊢; omega)

private lemma coauth_tagged_atoms (e : Fin coauthorChainQuery.atoms.length) :
    ⟨(coauthorChainQuery.atoms[e]).1, coauthorChainQuery.fst_mem_vars (List.getElem_mem e.isLt)⟩ ∈
        coauthBag (coauthTag e) ∧
      ⟨(coauthorChainQuery.atoms[e]).2.2,
          coauthorChainQuery.snd_mem_vars (List.getElem_mem e.isLt)⟩ ∈
        coauthBag (coauthTag e) := by
  rcases e with ⟨_ | _ | e, he⟩
  · have ha : (coauthorChainQuery.atoms[0]'he) = (0, {[TwoWayLetter.fwd .adv]}, 1) := by
      simp [coauth_atoms]
    simp only [Fin.getElem_fin]; rw [show coauthTag ⟨0, he⟩ = 0 from rfl]; simp [ha, coauthBag]
  · have ha : (coauthorChainQuery.atoms[1]'he) = (1, {[TwoWayLetter.fwd .coauth]}, 2) := by
      simp [coauth_atoms]
    simp only [Fin.getElem_fin]; rw [show coauthTag ⟨1, he⟩ = 2 from rfl]; simp [ha, coauthBag]
  · rw [coauth_atoms_len] at he; omega

/-- Positive witness: `coauthorChainQuery` admits an explicit width-`1` tagged path decomposition
on `3` bags. -/
theorem coauthorChainQuery_taggedPathDecomposition :
    ∃ (bag : Fin 3 → Set {v : Fin 3 // v ∈ coauthorChainQuery.vars})
      (tag : Fin coauthorChainQuery.atoms.length → Fin 3),
      coauthorChainQuery.TaggedPathDecomposition bag tag 1 := by
  refine ⟨coauthBag, coauthTag, ?_, coauth_tagged_atoms⟩
  rw [Combinatorics.Multigraph.isPathDecompositionOfWidthLe_iff,
    SimpleGraph.isPathDecompositionOfWidthLe_iff]
  refine ⟨(Combinatorics.Multigraph.isPathDecomposition_iff).mp
    (Combinatorics.Multigraph.isPathDecomposition_iff_isTreeDecomposition_pathGraph.mpr
      coauth_pathGraph3_isTreeDecomp), fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨Set.toFinite _, (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])⟩
  · exact ⟨Set.toFinite _, by simp [coauthBag]⟩
  · exact ⟨Set.toFinite _, (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])⟩

private lemma pathGraph3_isChild_cases {p c : Fin 3}
    (h : (SimpleGraph.isTree_pathGraph_add_one 2).IsChild 0 p c) :
    (p = 0 ∧ c = 1) ∨ (p = 1 ∧ c = 2) := by
  have hadj := (SimpleGraph.isTree_pathGraph_add_one 2).isChild_iff_adj_and_dist_eq.mp h
  have h01 : (SimpleGraph.pathGraph 3).dist 0 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [SimpleGraph.pathGraph_adj])
  fin_cases p <;> fin_cases c
  · exact absurd hadj.1 (by simp)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact absurd hadj.1 (by simp [SimpleGraph.pathGraph_adj])
  · exfalso; have h2 := hadj.2
    change (SimpleGraph.pathGraph 3).dist 0 0 = (SimpleGraph.pathGraph 3).dist 0 1 + 1 at h2
    rw [SimpleGraph.dist_self, h01] at h2; omega
  · exact absurd hadj.1 (by simp)
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd hadj.1 (by simp [SimpleGraph.pathGraph_adj])
  · exfalso; have h2 : (SimpleGraph.pathGraph 3).dist 0 2 = 0 := by
      have h3 := hadj.2
      change (SimpleGraph.pathGraph 3).dist 0 1 = (SimpleGraph.pathGraph 3).dist 0 2 + 1 at h3
      rw [h01] at h3; omega
    exact absurd ((SimpleGraph.connected_pathGraph_add_one 2).dist_eq_zero_iff.mp h2) (by decide)
  · exact absurd hadj.1 (by simp)

/-- Positive witness: `coauthorChainQuery` admits an explicit fine tagged tree decomposition over
`pathGraph 3` rooted at `0`. -/
theorem coauthorChainQuery_isFineTaggedTreeDecomposition :
    ∃ (bag : Fin 3 → Set {v : Fin 3 // v ∈ coauthorChainQuery.vars})
      (tag : Fin coauthorChainQuery.atoms.length → Fin 3),
      coauthorChainQuery.IsFineTaggedTreeDecomposition (Hom.id coauthorChainQuery)
        (SimpleGraph.pathGraph 3) bag tag 0 := by
  have hTD : TaggedTreeDecomposition (Hom.id coauthorChainQuery) (SimpleGraph.pathGraph 3)
      coauthBag coauthTag :=
    ⟨coauth_pathGraph3_isTreeDecomp, fun e ↦ by simpa [Hom.id_apply] using coauth_tagged_atoms e⟩
  refine ⟨coauthBag, coauthTag, hTD, SimpleGraph.isFineTreeDecomposition_iff.mpr
    ⟨(Combinatorics.Multigraph.isTreeDecomposition_iff).mp coauth_pathGraph3_isTreeDecomp,
      fun p c hpc ↦ ?_⟩⟩
  rcases pathGraph3_isChild_cases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right; refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [coauthBag, Set.mem_singleton_iff] at hx; subst hx; simp [coauthBag]
    · have := hsub (show ⟨0, coauth_vars_0⟩ ∈ coauthBag 0 by simp [coauthBag])
      simp [coauthBag] at this
  · left; refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [coauthBag, Set.mem_singleton_iff] at hx; subst hx; simp [coauthBag]
    · have := hsub (show ⟨2, coauth_vars_2⟩ ∈ coauthBag 2 by simp [coauthBag])
      simp [coauthBag] at this

/-- Positive witness: `coauthorChainQuery` induces an acyclic induced path leaving bag `0` uniquely
at variable `1`. -/
example :
    ∃ (bag : Fin 3 → Set {v : Fin 3 // v ∈ coauthorChainQuery.vars})
      (tag : Fin coauthorChainQuery.atoms.length → Fin 3)
      (hTD : TaggedTreeDecomposition (Hom.id coauthorChainQuery)
        (SimpleGraph.pathGraph 3) bag tag)
      (P : InducedPath hTD), P.IsAcyclic ∧ P.Leaves 0 ⟨1, coauthorChainQuery.snd_mem_vars
        (atom := (0, {[TwoWayLetter.fwd .adv]}, 1)) (by rw [coauth_atoms]; simp)⟩ := by
  -- Step 1: Build the two-atom walk `0 → 1 → 2` in `coauthorChainQuery` and its induced path `P`.
  let e0 : Fin coauthorChainQuery.atoms.length := ⟨0, by rw [coauth_atoms_len]; decide⟩
  let e1 : Fin coauthorChainQuery.atoms.length := ⟨1, by rw [coauth_atoms_len]; decide⟩
  have ha0 : coauthorChainQuery.atoms[e0] = (0, {[TwoWayLetter.fwd .adv]}, 1) := by
    simp [e0, coauth_atoms]
  have ha1 : coauthorChainQuery.atoms[e1] = (1, {[TwoWayLetter.fwd .coauth]}, 2) := by
    simp [e1, coauth_atoms]
  have hl0 : coauthorChainQuery.toMultigraph.IsLink e0 ⟨0, coauth_vars_0⟩ ⟨1, coauth_vars_1⟩ := by
    rw [Combinatorics.Multigraph.isLink_iff, toMultigraph_ends]
    exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (by simp only [ha0]),
      Subtype.ext (by simp only [ha0])⟩)
  have hl1 : coauthorChainQuery.toMultigraph.IsLink e1 ⟨1, coauth_vars_1⟩ ⟨2, coauth_vars_2⟩ := by
    rw [Combinatorics.Multigraph.isLink_iff, toMultigraph_ends]
    exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (by simp only [ha1]),
      Subtype.ext (by simp only [ha1])⟩)
  let hTD : TaggedTreeDecomposition (Hom.id coauthorChainQuery) (SimpleGraph.pathGraph 3)
      coauthBag coauthTag :=
    ⟨coauth_pathGraph3_isTreeDecomp, fun e ↦ by simpa [Hom.id_apply] using coauth_tagged_atoms e⟩
  let P := InducedPath.ofAtomWalk hTD e0 hl0
    (AtomWalk.cons e1 hl1 (AtomWalk.nil ⟨2, coauth_vars_2⟩))
  -- Step 2: Evaluate `P.pairs` explicitly via the unique path `0 — 1 — 2` in `pathGraph 3`.
  have hp_eq : P.pairs = [(0, ⟨0, coauth_vars_0⟩), (0, ⟨1, coauth_vars_1⟩),
      (1, ⟨1, coauth_vars_1⟩), (2, ⟨1, coauth_vars_1⟩), (2, ⟨2, coauth_vars_2⟩)] := by
    have hadj01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
    have hadj12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
    have hp02 : hTD.isTree.uniquePath (0 : Fin 3) 2 =
        SimpleGraph.Walk.cons hadj01 (SimpleGraph.Walk.cons hadj12 .nil) := by
      symm; refine hTD.isTree.uniquePath_eq_of_isPath ?_
      rw [SimpleGraph.Walk.isPath_def]
      simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
    rw [InducedPath.ofAtomWalk_cons_pairs, InducedPath.ofAtomWalk_nil_pairs, InducedPath.link_def]
    change [(0, _), (0, _)] ++ (hTD.isTree.uniquePath (0 : Fin 3) 2).support.tail.dropLast.map _ ++
      [(2, _), (2, _)] = _
    rw [hp02]; have hdl : ([1, 2] : List (Fin 3)).dropLast = [1] := rfl
    simp only [Hom.mapVar, Hom.id_apply, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, hdl, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
  -- Step 3: Verify acyclicity and bag-`0` exit at variable `1`.
  have hacyc : P.IsAcyclic := by
    have hbags : P.pairs.map Prod.fst = [0, 0, 1, 2, 2] := by rw [hp_eq]; rfl
    have hfin : ∀ a b : Fin 5, a.1 + 2 ≤ b.1 →
        ([0, 0, 1, 2, 2] : List (Fin 3))[a.1] ≠ ([0, 0, 1, 2, 2] : List (Fin 3))[b.1] := by
      decide
    intro i j hij hj
    have hi' : i < P.pairs.length := by omega
    have hj5 : j < 5 := by simpa [hp_eq] using hj
    have hi5 : i < 5 := by omega
    have h1 : (P.pairs.map Prod.fst)[i]'(by simpa using hi') = (P.pairs[i]'hi').1 :=
      List.getElem_map Prod.fst
    have h2 : (P.pairs.map Prod.fst)[j]'(by simpa using hj) = (P.pairs[j]'hj).1 :=
      List.getElem_map Prod.fst
    rw [← h1, ← h2]
    simp only [hbags]
    exact hfin ⟨i, hi5⟩ ⟨j, hj5⟩ hij
  have hleaves : P.Leaves 0 ⟨1, coauth_vars_1⟩ :=
    (InducedPath.leaves_iff).mpr ⟨1, by rw [hp_eq]; decide, by simp [hp_eq],
      fun _ ↦ by simp [hp_eq]⟩
  exact ⟨coauthBag, coauthTag, hTD, P, hacyc, hleaves⟩

end Witnesses

end C2RPQ

end PaperLib.ModelTheory
