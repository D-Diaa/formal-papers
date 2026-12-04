/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Induced-Saturated Simple Graphs

This module develops the reusable theory of $H$-induced-saturated simple graphs under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): a host graph `G` is $H$-induced-saturated
(`PaperLib.SimpleGraph.IsInducedSaturated G H`) if `G` contains no induced copy of `H` and
toggling any unordered pair of distinct vertices (adding a non-edge or deleting an existing edge)
creates an induced copy of `H`.

## Main definitions

* `PaperLib.SimpleGraph.IsInducedSaturated`: predicate asserting that `G` contains no induced copy
  of `H`, while adding any missing edge or deleting any existing edge creates an induced copy of
  `H`.
* `PaperLib.SimpleGraph.toggleEdge`: constructive edge-toggling operation `toggleEdge G u v`.
* `PaperLib.SimpleGraph.Iso.supFromEdgeSetIso`,
  `PaperLib.SimpleGraph.Iso.deleteEdgesSingletonIso`: graph isomorphisms induced by single-pair
  addition and deletion.
* `PaperLib.SimpleGraph.cycleGraphEmbeddingOfNat`: helper constructor for induced cycle embeddings
  `cycleGraph n ↪g G` (`n ≥ 3`) from natural-number adjacency conditions.

## Main results

* `PaperLib.SimpleGraph.isInducedSaturated_iff`,
  `PaperLib.SimpleGraph.isInducedSaturated_iff_mem_edgeSet`,
  `PaperLib.SimpleGraph.isInducedSaturated_iff_toggleEdge`: logical, edge-set, and edge-toggle
  characterizations of induced saturation.
* `PaperLib.SimpleGraph.Iso.isIndContained_supFromEdgeSet_iff`,
  `PaperLib.SimpleGraph.Iso.isIndContained_deleteEdges_iff`: automorphism-orbit reductions for
  single-pair additions and deletions.
* `PaperLib.SimpleGraph.Iso.isInducedSaturated_iff`,
  `PaperLib.SimpleGraph.Iso.isInducedSaturated_iff_left`,
  `PaperLib.SimpleGraph.Iso.isInducedSaturated_iff_right`: isomorphism invariance of induced
  saturation.
* `PaperLib.SimpleGraph.compl_sup_fromEdgeSet`, `PaperLib.SimpleGraph.compl_deleteEdges`,
  `PaperLib.SimpleGraph.isInducedSaturated_compl_iff`: complement duality for single-set edge
  modifications and induced saturation.
* `PaperLib.SimpleGraph.cycleGraph_adj_iff_nat`,
  `PaperLib.SimpleGraph.ne_and_not_adj_endpoints_of_pathGraph_embedding`,
  `PaperLib.SimpleGraph.isIndContained_cycleGraph_sup_fromEdgeSet_of_pathGraph`: path-to-cycle
  closure upon adjoining an edge between the endpoints of an induced path.
* `PaperLib.SimpleGraph.not_isInducedSaturated_completeGraph`,
  `PaperLib.SimpleGraph.not_isInducedSaturated_cycleGraph_three`,
  `PaperLib.SimpleGraph.isInducedSaturated_bot_pathGraph_two`,
  `PaperLib.SimpleGraph.isInducedSaturated_bot_cycleGraph_two`,
  `PaperLib.SimpleGraph.isInducedSaturated_completeGraph_pathGraph_three`,
  `PaperLib.SimpleGraph.not_isInducedSaturated_completeGraph_four_pathGraph_four`: nonexistence
  of $K_n$- and $C_3$-induced-saturated graphs on nontrivial vertex sets and small positive and
  negative witnesses.

## References

* B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors and Combinatorial
  Probability* (1986), Cambridge University Press.
* B. Bollobás, *Modern Graph Theory* (1998), Springer, doi:10.1007/978-1-4612-0619-4.
* R. R. Martin and J. J. Smith, *Induced saturation number* (2012), Discrete Math.,
  doi:10.1016/j.disc.2012.06.015.
* M. Axenovich and M. Csikós, *Induced saturation of graphs* (2019), Discrete Math.,
  doi:10.1016/j.disc.2019.01.006.

## Tags

simple graph, induced subgraph, induced saturation, edge toggling
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

section Core

variable {V W : Type*}

/-- A simple graph `G` is **`H`-induced-saturated** if `G` contains no induced copy of `H`,
adding any missing edge between distinct non-adjacent vertices creates an induced copy of `H`, and
deleting any existing edge creates an induced copy of `H`. -/
def IsInducedSaturated (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ¬ (H ⊴ G) ∧
    (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → H ⊴ G ⊔ fromEdgeSet {s(u, v)}) ∧
    (∀ ⦃u v : V⦄, G.Adj u v → H ⊴ G.deleteEdges {s(u, v)})

/-- Definitional expansion of `PaperLib.SimpleGraph.IsInducedSaturated`. -/
lemma isInducedSaturated_def (G : SimpleGraph V) (H : SimpleGraph W) :
    IsInducedSaturated G H =
      (¬ (H ⊴ G) ∧
        (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → H ⊴ G ⊔ fromEdgeSet {s(u, v)}) ∧
        (∀ ⦃u v : V⦄, G.Adj u v → H ⊴ G.deleteEdges {s(u, v)})) := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsInducedSaturated`. -/
@[grind =]
theorem isInducedSaturated_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    IsInducedSaturated G H ↔
      ¬ (H ⊴ G) ∧
        (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → H ⊴ G ⊔ fromEdgeSet {s(u, v)}) ∧
        (∀ ⦃u v : V⦄, G.Adj u v → H ⊴ G.deleteEdges {s(u, v)}) :=
  Iff.rfl

/-- An `H`-induced-saturated graph contains no induced copy of `H`. -/
theorem IsInducedSaturated.not_isIndContained {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsInducedSaturated G H) : ¬ (H ⊴ G) :=
  h.1

/-- Adding any missing edge between distinct non-adjacent vertices of an `H`-induced-saturated
graph yields an induced copy of `H`. -/
theorem IsInducedSaturated.isIndContained_sup_fromEdgeSet {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsInducedSaturated G H) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    H ⊴ G ⊔ fromEdgeSet {s(u, v)} :=
  h.2.1 hne hnadj

/-- Deleting any edge `s(u, v)` from an `H`-induced-saturated graph yields an induced copy of
`H`. -/
theorem IsInducedSaturated.isIndContained_deleteEdges {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsInducedSaturated G H) {u v : V} (hadj : G.Adj u v) :
    H ⊴ G.deleteEdges {s(u, v)} :=
  h.2.2 hadj

/-- Deleting any edge `e ∈ G.edgeSet` from an `H`-induced-saturated graph yields an induced copy of
`H`. -/
theorem IsInducedSaturated.isIndContained_deleteEdges_mem {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsInducedSaturated G H) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    H ⊴ G.deleteEdges {e} := by
  induction e using Sym2.ind with
  | _ u v => exact h.isIndContained_deleteEdges he

/-- Edge-set characterization of `PaperLib.SimpleGraph.IsInducedSaturated`: `G` contains no induced
copy of `H`, adjoining any non-diagonal non-edge yields an induced copy of `H`, and deleting any
edge in `G.edgeSet` yields an induced copy of `H`. -/
theorem isInducedSaturated_iff_mem_edgeSet {G : SimpleGraph V} {H : SimpleGraph W} :
    IsInducedSaturated G H ↔
      ¬ (H ⊴ G) ∧
        (∀ ⦃e : Sym2 V⦄, ¬ e.IsDiag → e ∉ G.edgeSet → H ⊴ G ⊔ fromEdgeSet {e}) ∧
        (∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → H ⊴ G.deleteEdges {e}) := by
  refine ⟨fun h ↦ ⟨h.not_isIndContained, fun e hdiag hmem ↦ ?_, fun e he ↦
      h.isIndContained_deleteEdges_mem he⟩,
    fun ⟨hnfree, hadd, hdel⟩ ↦ ⟨hnfree, fun u v hne hnadj ↦ ?_, fun u v hadj ↦ ?_⟩⟩
  · induction e using Sym2.ind with
    | _ u v =>
      exact h.isIndContained_sup_fromEdgeSet (Sym2.mk_isDiag_iff.not.mp hdiag) hmem
  · exact hadd (Sym2.mk_isDiag_iff.not.mpr hne) hnadj
  · exact hdel (G.mem_edgeSet.mpr hadj)

end Core

section ToggleEdge

variable {V W : Type*}

/-- Constructively toggle the unordered pair `{u, v}` in a simple graph `G`: deletes `s(u, v)` if
`G.Adj u v`, inserts `s(u, v)` if `u ≠ v` and `¬ G.Adj u v`, and leaves `G` unchanged if `u = v`. -/
def toggleEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := (G.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ (¬ G.Adj u v ∧ x ≠ y ∧ s(x, y) = s(u, v))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hxy, hne⟩ | ⟨hnadj, hxy, heq⟩
    · exact Or.inl ⟨hxy.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr ⟨hnadj, hxy.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hxx, _⟩ | ⟨_, hxx, _⟩
    · exact G.irrefl hxx
    · exact hxx rfl⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.toggleEdge`. -/
lemma toggleEdge_def (G : SimpleGraph V) (u v : V) :
    toggleEdge G u v =
      { Adj := fun x y ↦
          (G.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ (¬ G.Adj u v ∧ x ≠ y ∧ s(x, y) = s(u, v))
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hxy, hne⟩ | ⟨hnadj, hxy, heq⟩
          · exact Or.inl ⟨hxy.symm, by rwa [Sym2.eq_swap]⟩
          · exact Or.inr ⟨hnadj, hxy.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨hxx, _⟩ | ⟨_, hxx, _⟩
          · exact G.irrefl hxx
          · exact hxx rfl⟩ } := by
  rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.toggleEdge`. -/
@[simp, grind =]
theorem toggleEdge_adj {G : SimpleGraph V} {u v x y : V} :
    (toggleEdge G u v).Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ (¬ G.Adj u v ∧ x ≠ y ∧ s(x, y) = s(u, v)) :=
  Iff.rfl

/-- When `u` and `v` are adjacent in `G`, toggling `{u, v}` agrees with deleting `{s(u, v)}`. -/
theorem toggleEdge_of_adj {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    toggleEdge G u v = G.deleteEdges {s(u, v)} := by
  ext x y
  simp [hadj]

/-- When `u` and `v` are not adjacent in `G`, toggling `{u, v}` agrees with adjoining
`fromEdgeSet {s(u, v)}`. -/
theorem toggleEdge_of_not_adj {G : SimpleGraph V} {u v : V} (hnadj : ¬ G.Adj u v) :
    toggleEdge G u v = G ⊔ fromEdgeSet {s(u, v)} := by
  ext x y
  simp only [toggleEdge_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hxy, _⟩ | ⟨_, hxy, heq⟩)
    · exact Or.inl hxy
    · exact Or.inr ⟨heq, hxy⟩
  · rintro (hxy | ⟨heq, hxy⟩)
    · refine Or.inl ⟨hxy, fun heq ↦ hnadj ?_⟩
      exact (G.adj_congr_of_sym2 heq).mp hxy
    · exact Or.inr ⟨hnadj, hxy, heq⟩

/-- Toggling `{u, v}` is symmetric in `u` and `v`. -/
theorem toggleEdge_comm (G : SimpleGraph V) (u v : V) :
    toggleEdge G u v = toggleEdge G v u := by
  ext x y
  simp only [toggleEdge_adj, Sym2.eq_swap, G.adj_comm u v]

/-- Toggle characterization of `PaperLib.SimpleGraph.IsInducedSaturated`: `G` is
`H`-induced-saturated if and only if `G` contains no induced copy of `H` and toggling any pair of
distinct vertices yields an induced copy of `H`. -/
theorem isInducedSaturated_iff_toggleEdge {G : SimpleGraph V} {H : SimpleGraph W} :
    IsInducedSaturated G H ↔ ¬ (H ⊴ G) ∧ ∀ ⦃u v : V⦄, u ≠ v → H ⊴ toggleEdge G u v := by
  classical
  refine ⟨fun h ↦ ⟨h.not_isIndContained, fun u v hne ↦ ?_⟩,
    fun ⟨hnfree, htok⟩ ↦ ⟨hnfree, fun u v hne hnadj ↦ ?_, fun u v hadj ↦ ?_⟩⟩
  · by_cases hadj : G.Adj u v
    · rw [toggleEdge_of_adj hadj]
      exact h.isIndContained_deleteEdges hadj
    · rw [toggleEdge_of_not_adj hadj]
      exact h.isIndContained_sup_fromEdgeSet hne hadj
  · rw [← toggleEdge_of_not_adj hnadj]
    exact htok hne
  · rw [← toggleEdge_of_adj hadj]
    exact htok hadj.ne

end ToggleEdge

section IsoAndCompl

variable {V V' W W' : Type*}

private lemma isIndContained_congr {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'} (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) :
    H₁ ⊴ G₁ ↔ H₂ ⊴ G₂ :=
  ⟨fun ⟨f⟩ ↦ ⟨eG.toEmbedding.comp (f.comp eH.symm.toEmbedding)⟩,
   fun ⟨f⟩ ↦ ⟨eG.symm.toEmbedding.comp (f.comp eH.toEmbedding)⟩⟩

namespace Iso

/-- A graph isomorphism `φ : G ≃g G'` induces an isomorphism after adjoining a single pair
`s(u, v)` to `G` and `s(φ u, φ v)` to `G'`. -/
def supFromEdgeSetIso {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G') (u v : V) :
    G ⊔ fromEdgeSet {s(u, v)} ≃g G' ⊔ fromEdgeSet {s(φ u, φ v)} where
  toEquiv := φ.toEquiv
  map_rel_iff' {x y} := by
    simp only [RelIso.coe_fn_toEquiv, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
      φ.map_adj_iff, ne_eq, φ.injective.eq_iff]
    have hsym2 : s(φ x, φ y) = s(φ u, φ v) ↔ s(x, y) = s(u, v) := by
      change Sym2.map φ s(x, y) = Sym2.map φ s(u, v) ↔ s(x, y) = s(u, v)
      exact (Sym2.map.injective φ.injective).eq_iff
    rw [hsym2]

/-- Evaluation of `PaperLib.SimpleGraph.Iso.supFromEdgeSetIso` on a vertex. -/
@[simp]
theorem supFromEdgeSetIso_apply {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G')
    (u v x : V) : supFromEdgeSetIso φ u v x = φ x := by
  rfl

/-- Evaluation of the inverse of `PaperLib.SimpleGraph.Iso.supFromEdgeSetIso` on a vertex. -/
@[simp]
theorem supFromEdgeSetIso_symm_apply {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G')
    (u v : V) (y : V') : (supFromEdgeSetIso φ u v).symm y = φ.symm y := by
  rfl

/-- A graph isomorphism `φ : G ≃g G'` induces an isomorphism after deleting a single pair
`s(u, v)` from `G` and `s(φ u, φ v)` from `G'`. -/
def deleteEdgesSingletonIso {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G') (u v : V) :
    G.deleteEdges {s(u, v)} ≃g G'.deleteEdges {s(φ u, φ v)} where
  toEquiv := φ.toEquiv
  map_rel_iff' {x y} := by
    simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, Set.mem_singleton_iff, φ.map_adj_iff]
    have hsym2 : s(φ x, φ y) = s(φ u, φ v) ↔ s(x, y) = s(u, v) := by
      change Sym2.map φ s(x, y) = Sym2.map φ s(u, v) ↔ s(x, y) = s(u, v)
      exact (Sym2.map.injective φ.injective).eq_iff
    rw [hsym2]

/-- Evaluation of `PaperLib.SimpleGraph.Iso.deleteEdgesSingletonIso` on a vertex. -/
@[simp]
theorem deleteEdgesSingletonIso_apply {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G')
    (u v x : V) : deleteEdgesSingletonIso φ u v x = φ x := by
  rfl

/-- Evaluation of the inverse of `PaperLib.SimpleGraph.Iso.deleteEdgesSingletonIso` on a vertex.
-/
@[simp]
theorem deleteEdgesSingletonIso_symm_apply {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G')
    (u v : V) (y : V') : (deleteEdgesSingletonIso φ u v).symm y = φ.symm y := by
  rfl

/-- Automorphism-orbit reduction for single-edge addition: an automorphism `φ : G ≃g G` preserves
and reflects induced containment of `H` after adjoining `s(u, v)` vs `s(φ u, φ v)`. -/
theorem isIndContained_supFromEdgeSet_iff {G : SimpleGraph V} (φ : G ≃g G) (H : SimpleGraph W)
    (u v : V) : H ⊴ G ⊔ fromEdgeSet {s(φ u, φ v)} ↔ H ⊴ G ⊔ fromEdgeSet {s(u, v)} :=
  (isIndContained_congr .refl (supFromEdgeSetIso φ u v)).symm

/-- Automorphism-orbit reduction for single-edge deletion: an automorphism `φ : G ≃g G` preserves
and reflects induced containment of `H` after deleting `s(u, v)` vs `s(φ u, φ v)`. -/
theorem isIndContained_deleteEdges_iff {G : SimpleGraph V} (φ : G ≃g G) (H : SimpleGraph W)
    (u v : V) : H ⊴ G.deleteEdges {s(φ u, φ v)} ↔ H ⊴ G.deleteEdges {s(u, v)} :=
  (isIndContained_congr .refl (deleteEdgesSingletonIso φ u v)).symm

private lemma isInducedSaturated_mp {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e₁ : G ≃g G') (e₂ : H ≃g H')
    (h : IsInducedSaturated G H) : IsInducedSaturated G' H' := by
  refine ⟨(isIndContained_congr e₂ e₁).not.mp h.not_isIndContained, fun u' v' hne hnadj ↦ ?_,
    fun u' v' hadj ↦ ?_⟩
  · have hu' : e₁ (e₁.symm u') = u' := e₁.apply_symm_apply u'
    have hv' : e₁ (e₁.symm v') = v' := e₁.apply_symm_apply v'
    have hadd := h.isIndContained_sup_fromEdgeSet (e₁.symm.injective.ne hne)
      (fun hadj ↦ hnadj (e₁.symm.map_adj_iff.mp hadj))
    have hcongr := (isIndContained_congr e₂ (supFromEdgeSetIso e₁ (e₁.symm u') (e₁.symm v'))).mp
      hadd
    simpa only [hu', hv'] using hcongr
  · have hu' : e₁ (e₁.symm u') = u' := e₁.apply_symm_apply u'
    have hv' : e₁ (e₁.symm v') = v' := e₁.apply_symm_apply v'
    have hdel := h.isIndContained_deleteEdges (e₁.symm.map_adj_iff.mpr hadj)
    have hcongr := (isIndContained_congr e₂
      (deleteEdgesSingletonIso e₁ (e₁.symm u') (e₁.symm v'))).mp hdel
    simpa only [hu', hv'] using hcongr

/-- Induced saturation is invariant under graph isomorphisms in both the host and the pattern
graph. -/
theorem isInducedSaturated_iff {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e₁ : G ≃g G') (e₂ : H ≃g H') :
    IsInducedSaturated G H ↔ IsInducedSaturated G' H' :=
  ⟨isInducedSaturated_mp e₁ e₂, isInducedSaturated_mp e₁.symm e₂.symm⟩

/-- Induced saturation is invariant under isomorphism of the host graph. -/
theorem isInducedSaturated_iff_left {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e₁ : G ≃g G') {H : SimpleGraph W} : IsInducedSaturated G H ↔ IsInducedSaturated G' H :=
  isInducedSaturated_iff e₁ .refl

/-- Induced saturation is invariant under isomorphism of the forbidden pattern graph. -/
theorem isInducedSaturated_iff_right {G : SimpleGraph V} {H : SimpleGraph W}
    {H' : SimpleGraph W'} (e₂ : H ≃g H') : IsInducedSaturated G H ↔ IsInducedSaturated G H' :=
  isInducedSaturated_iff .refl e₂

end Iso

/-- Taking the graph complement turns adjoining `fromEdgeSet s` into deleting `s`. -/
theorem compl_sup_fromEdgeSet (G : SimpleGraph V) (s : Set (Sym2 V)) :
    (G ⊔ fromEdgeSet s)ᶜ = Gᶜ.deleteEdges s := by
  ext x y
  simp only [compl_adj, sup_adj, fromEdgeSet_adj, deleteEdges_adj]
  tauto

/-- Taking the graph complement turns deleting `s` into adjoining `fromEdgeSet s`. -/
theorem compl_deleteEdges (G : SimpleGraph V) (s : Set (Sym2 V)) :
    (G.deleteEdges s)ᶜ = Gᶜ ⊔ fromEdgeSet s := by
  ext x y
  simp only [compl_adj, deleteEdges_adj, sup_adj, fromEdgeSet_adj]
  tauto

/-- Taking the graph complement turns deleting a singleton `{e}` into adjoining
`fromEdgeSet {e}`. -/
theorem compl_deleteEdges_singleton (G : SimpleGraph V) (e : Sym2 V) :
    (G.deleteEdges {e})ᶜ = Gᶜ ⊔ fromEdgeSet {e} :=
  compl_deleteEdges G {e}

/-- Complement duality for induced saturation: `Gᶜ` is `Hᶜ`-induced-saturated if and only if `G`
is `H`-induced-saturated. -/
@[simp]
theorem isInducedSaturated_compl_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    IsInducedSaturated Gᶜ Hᶜ ↔ IsInducedSaturated G H := by
  rw [isInducedSaturated_iff, isInducedSaturated_iff, compl_isIndContained_compl]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hadd, hdel⟩
    refine ⟨fun u v hne hnadj ↦ ?_, fun u v hadj ↦ ?_⟩
    · have h' := hdel (show Gᶜ.Adj u v from ⟨hne, hnadj⟩)
      rwa [← compl_sup_fromEdgeSet, compl_isIndContained_compl] at h'
    · have h' := hadd hadj.ne (fun hc ↦ hc.2 hadj)
      rwa [← compl_deleteEdges_singleton, compl_isIndContained_compl] at h'
  · rintro ⟨hadd, hdel⟩
    refine ⟨fun u v hne hnadj ↦ ?_, fun u v hadj ↦ ?_⟩
    · have hG : G.Adj u v := by
        by_contra hna
        exact hnadj ⟨hne, hna⟩
      rw [← compl_deleteEdges_singleton, compl_isIndContained_compl]
      exact hdel hG
    · rw [← compl_sup_fromEdgeSet, compl_isIndContained_compl]
      exact hadd hadj.ne hadj.2

end IsoAndCompl

section CycleAndPath

variable {V : Type*}

/-- Natural-number coordinate characterization of adjacency in `cycleGraph n` for `n ≥ 3`. -/
theorem cycleGraph_adj_iff_nat {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} :
    (cycleGraph n).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) := by
  rw [cycleGraph_adj']
  rcases le_or_gt j i with hji | hij <;> rcases le_or_gt i j with hij' | hji'
  · have hij_eq : i = j := le_antisymm hij' hji
    subst hij_eq
    have : i.val < n := i.isLt
    rw [Fin.sub_val_of_le (le_refl i)]
    omega
  · rw [Fin.sub_val_of_le hji, Fin.coe_sub_iff_lt.mpr hji']
    have : i.val < n := i.isLt
    have : j.val < n := j.isLt
    omega
  · rw [Fin.coe_sub_iff_lt.mpr hij, Fin.sub_val_of_le hij']
    have : i.val < n := i.isLt
    have : j.val < n := j.isLt
    omega
  · exact absurd (hij.trans hji') (lt_irrefl i)

/-- Construct a graph embedding `cycleGraph n ↪g G` (`n ≥ 3`) from an injective map `f : Fin n → V`
whose adjacency relation matches the natural-number cycle condition. -/
def cycleGraphEmbeddingOfNat {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) {f : Fin n → V}
    (hinj : Function.Injective f)
    (hadj : ∀ i j : Fin n, G.Adj (f i) (f j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)) :
    cycleGraph n ↪g G where
  toFun := f
  inj' := hinj
  map_rel_iff' {i j} := by
    dsimp
    rw [hadj i j, cycleGraph_adj_iff_nat hn]

/-- Evaluation of `PaperLib.SimpleGraph.cycleGraphEmbeddingOfNat` on a vertex. -/
@[simp]
theorem cycleGraphEmbeddingOfNat_apply {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    {f : Fin n → V} (hinj : Function.Injective f)
    (hadj : ∀ i j : Fin n, G.Adj (f i) (f j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)) (i : Fin n) :
    cycleGraphEmbeddingOfNat hn hinj hadj i = f i := by
  rfl

/-- For `n ≥ 3`, the endpoints `e 0` and `e (n - 1)` of an induced path embedding
`e : pathGraph n ↪g G` are distinct and non-adjacent in `G`. -/
theorem ne_and_not_adj_endpoints_of_pathGraph_embedding {G : SimpleGraph V} {n : ℕ}
    (hn : 3 ≤ n) (e : pathGraph n ↪g G) :
    e ⟨0, by omega⟩ ≠ e ⟨n - 1, by omega⟩ ∧
      ¬ G.Adj (e ⟨0, by omega⟩) (e ⟨n - 1, by omega⟩) := by
  refine ⟨e.injective.ne (by simp [Fin.ext_iff]; omega), fun hadj ↦ ?_⟩
  have hpath := e.map_adj_iff.mp hadj
  rw [pathGraph_adj] at hpath
  dsimp at hpath
  omega

/-- For `n ≥ 3`, adjoining the edge between the endpoints of an induced path embedding
`e : pathGraph n ↪g G` creates an induced copy of `cycleGraph n`. -/
theorem isIndContained_cycleGraph_sup_fromEdgeSet_of_pathGraph {G : SimpleGraph V} {n : ℕ}
    (hn : 3 ≤ n) (e : pathGraph n ↪g G) :
    cycleGraph n ⊴ G ⊔ fromEdgeSet {s(e ⟨0, by omega⟩, e ⟨n - 1, by omega⟩)} := by
  refine ⟨cycleGraphEmbeddingOfNat hn e.injective fun i j ↦ ?_⟩
  simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, e.map_adj_iff, pathGraph_adj,
    Sym2.eq_iff, e.injective.eq_iff]
  constructor
  · rintro (h | ⟨⟨hi, hj⟩ | ⟨hi, hj⟩, _⟩)
    · exact h.elim Or.inl (fun h' ↦ Or.inr (Or.inl h'))
    · have hi' := congrArg Fin.val hi
      have hj' := congrArg Fin.val hj
      dsimp at hi' hj'
      exact Or.inr (Or.inr (Or.inl ⟨hi', by omega⟩))
    · have hi' := congrArg Fin.val hi
      have hj' := congrArg Fin.val hj
      dsimp at hi' hj'
      exact Or.inr (Or.inr (Or.inr ⟨hj', by omega⟩))
  · rintro (h | h | ⟨hi, hj⟩ | ⟨hj, hi⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · refine Or.inr ⟨Or.inl ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩,
        e.injective.ne ?_⟩
      intro heq
      simp only [Fin.ext_iff] at heq
      omega
    · refine Or.inr ⟨Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩,
        e.injective.ne ?_⟩
      intro heq
      simp only [Fin.ext_iff] at heq
      omega

end CycleAndPath

section NonexistenceAndWitnesses

private lemma eq_of_mk_eq_mk_of_ne {α : Type*} {a b c u v : α} (huv : u ≠ v)
    (h1 : s(a, b) = s(u, v)) (h2 : s(a, c) = s(u, v)) : b = c := by
  rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.mp h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rfl
  · exact absurd h huv
  · exact absurd h.symm huv
  · rfl

/-- No simple graph on a nontrivial vertex type `V` is `completeGraph (Fin n)`-induced-saturated
for `n ≥ 3`. -/
theorem not_isInducedSaturated_completeGraph {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    {n : ℕ} (hn : 3 ≤ n) : ¬ IsInducedSaturated G (completeGraph (Fin n)) := by
  intro h
  by_cases hadj : ∃ u v : V, G.Adj u v
  · obtain ⟨u, v, huv⟩ := hadj
    have hdel : completeGraph (Fin n) ⊴ G.deleteEdges {s(u, v)} :=
      h.isIndContained_deleteEdges huv
    rw [top_isIndContained_iff_top_isContained] at hdel
    have hsub : completeGraph (Fin n) ⊑ G := hdel.mono_right (deleteEdges_le _)
    rw [← top_isIndContained_iff_top_isContained] at hsub
    exact h.not_isIndContained hsub
  · obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hnadj : ¬ G.Adj u v := fun hadj' ↦ hadj ⟨u, v, hadj'⟩
    obtain ⟨f⟩ := h.isIndContained_sup_fromEdgeSet huv hnadj
    have hpair : ∀ i j : Fin n, i ≠ j → s(f i, f j) = s(u, v) := by
      intro i j hij
      have hadj_sup := f.map_adj_iff.mpr (show (completeGraph (Fin n)).Adj i j from hij)
      rcases (sup_adj _ _ _ _).mp hadj_sup with hadjG | hfrom
      · exact False.elim (hadj ⟨_, _, hadjG⟩)
      · exact ((fromEdgeSet_adj _).mp hfrom).1
    have h01 := hpair ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    have h02 := hpair ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
    have h12 : (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ :=
      f.injective (eq_of_mk_eq_mk_of_ne huv h01 h02)
    simp only [Fin.ext_iff] at h12
    omega

/-- No simple graph on a nontrivial vertex type `V` is `cycleGraph 3`-induced-saturated. -/
theorem not_isInducedSaturated_cycleGraph_three {V : Type*} [Nontrivial V] {G : SimpleGraph V} :
    ¬ IsInducedSaturated G (cycleGraph 3) := by
  rw [cycleGraph_three_eq_top]
  exact not_isInducedSaturated_completeGraph (by omega)

/-- On any vertex type `V`, the empty graph `⊥` is `pathGraph 2`-induced-saturated. -/
theorem isInducedSaturated_bot_pathGraph_two {V : Type*} :
    IsInducedSaturated (⊥ : SimpleGraph V) (pathGraph 2) := by
  refine ⟨?_, fun u v hne _ ↦ ?_, fun u v hadj ↦ False.elim hadj⟩
  · rintro ⟨f⟩
    have hadj : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
    exact f.map_adj_iff.mpr hadj
  · let f : Fin 2 → V := fun i ↦ if i = 0 then u else v
    have hinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f]
    refine ⟨⟨⟨f, hinj⟩, fun {a b} ↦ ?_⟩⟩
    dsimp
    fin_cases a <;> fin_cases b <;>
      simp [f, pathGraph_adj, fromEdgeSet_adj, hne, hne.symm]

/-- On any vertex type `V`, the empty graph `⊥` is `cycleGraph 2`-induced-saturated. -/
theorem isInducedSaturated_bot_cycleGraph_two {V : Type*} :
    IsInducedSaturated (⊥ : SimpleGraph V) (cycleGraph 2) := by
  rw [cycleGraph_two_eq_top, ← pathGraph_two_eq_top]
  exact isInducedSaturated_bot_pathGraph_two

/-- For every `n ≥ 3`, the complete graph `completeGraph (Fin n)` is
`pathGraph 3`-induced-saturated. -/
theorem isInducedSaturated_completeGraph_pathGraph_three {n : ℕ} (hn : 3 ≤ n) :
    IsInducedSaturated (completeGraph (Fin n)) (pathGraph 3) := by
  refine ⟨?_, fun u v hne hnadj ↦ False.elim (hnadj hne), fun u v hadj ↦ ?_⟩
  · rintro ⟨f⟩
    have hne : (0 : Fin 3) ≠ 2 := by decide
    have hadj02 : (completeGraph (Fin n)).Adj (f 0) (f 2) := f.injective.ne hne
    have hp02 := f.map_adj_iff.mp hadj02
    rw [pathGraph_adj] at hp02
    omega
  · have huv : u ≠ v := hadj
    have hw_ex : ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
      by_cases h0 : (⟨0, by omega⟩ : Fin n) ≠ u ∧ (⟨0, by omega⟩ : Fin n) ≠ v
      · exact ⟨⟨0, by omega⟩, h0⟩
      · by_cases h1 : (⟨1, by omega⟩ : Fin n) ≠ u ∧ (⟨1, by omega⟩ : Fin n) ≠ v
        · exact ⟨⟨1, by omega⟩, h1⟩
        · refine ⟨⟨2, by omega⟩, fun hu ↦ ?_, fun hv ↦ ?_⟩ <;>
            simp_all only [ne_eq, not_and, not_not, Fin.ext_iff] <;> omega
    obtain ⟨w, hwu, hwv⟩ := hw_ex
    let f : Fin 3 → Fin n := fun i ↦ if i = 0 then u else if i = 1 then w else v
    have hinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm]
    refine ⟨⟨⟨f, hinj⟩, fun {a b} ↦ ?_⟩⟩
    dsimp
    fin_cases a <;> fin_cases b <;>
      simp [f, pathGraph_adj, deleteEdges_adj, huv, huv.symm, hwu, hwu.symm, hwv, hwv.symm]

/-- The complete graph `completeGraph (Fin 4)` is not `pathGraph 4`-induced-saturated. -/
theorem not_isInducedSaturated_completeGraph_four_pathGraph_four :
    ¬ IsInducedSaturated (completeGraph (Fin 4)) (pathGraph 4) := by
  intro h
  obtain ⟨f⟩ := h.isIndContained_deleteEdges (u := (0 : Fin 4)) (v := 1) (by decide)
  have hnot : ∀ a b : Fin 4, a ≠ b → ¬ (pathGraph 4).Adj a b → s(f a, f b) = s(0, 1) := by
    intro a b hab hnadj
    have hnot_del : ¬ ((completeGraph (Fin 4)).deleteEdges {s(0, 1)}).Adj (f a) (f b) :=
      fun hadj ↦ hnadj (f.map_adj_iff.mp hadj)
    simp only [deleteEdges_adj, completeGraph_eq_top, top_adj, Set.mem_singleton_iff, not_and,
      not_not] at hnot_del
    exact hnot_del (f.injective.ne hab)
  have h02 := hnot 0 2 (by decide) (by simp [pathGraph_adj])
  have h03 := hnot 0 3 (by decide) (by simp [pathGraph_adj])
  have h23 : (2 : Fin 4) = 3 :=
    f.injective (eq_of_mk_eq_mk_of_ne (by decide) h02 h03)
  exact absurd h23 (by decide)

end NonexistenceAndWitnesses

end PaperLib.SimpleGraph
