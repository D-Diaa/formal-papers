module

public import PaperLib.Combinatorics.StructuralDecomposition.CarvingDecomposition
public import PaperLib.Combinatorics.GraphMinor.Treewidth

import Mathlib.Data.Finset.Card

/-!
# Branch Decompositions, Leaf Pruning, Branch-Width, and Robertson--Seymour (5.1)

This module develops branch decompositions and branch-width on Serre graphs and finite simple
graphs under standard Lean axioms, establishing Robertson and Seymour's upper bound
`G.branchwidth ≤ G.treewidth + 1` (Graph Minors X, Theorem (5.1)).

## Main declarations

* `TauCeti.SerreGraph.edgeEndpoints`, `TauCeti.SerreGraph.branchSideEndpoints`,
  `TauCeti.SerreGraph.branchBoundaryCard`: vertex endpoints of geometric edges and boundary sizes.
* `TauCeti.SerreGraph.BranchDecomposition`, `TauCeti.SerreGraph.BranchDecomposition.IsBijective`,
  `TauCeti.SerreGraph.BranchDecomposition.edgeSideEdges`,
  `TauCeti.SerreGraph.BranchDecomposition.edgeWidth`,
  `TauCeti.SerreGraph.BranchDecomposition.width`, `TauCeti.SerreGraph.HasBranchwidthLe`,
  `TauCeti.SerreGraph.branchwidth`: branch decompositions and branch-width on Serre graphs.
* `TauCeti.SerreGraph.exists_branchDecomposition_of_finite`,
  `TauCeti.SerreGraph.branchwidth_le_iff`,
  `TauCeti.SerreGraph.exists_isBijective_branchDecomposition_le_width`,
  `TauCeti.SerreGraph.branchwidth_eq_zero_of_card_geomEdge_le_one`: existence via caterpillar
  binary trees, unlabelled-leaf pruning, and the degenerate-edge base case.
* `SimpleGraph.HasBranchwidthLe`, `SimpleGraph.branchwidth`, `SimpleGraph.branchwidth_bot`,
  `SimpleGraph.branchwidth_completeGraph_fin_two`,
  `SimpleGraph.branchwidth_completeGraph_fin_three`,
  `SimpleGraph.not_branchwidth_lt_treewidth_completeGraph_fin_three`,
  `SimpleGraph.branchwidth_le_treewidth_add_one`: simple-graph branch-width, exact base values,
  and Robertson--Seymour's `bw(G) ≤ tw(G) + 1` bound.

## Source correspondence

* `\label{def:sd_bw_endpoints}` — `TauCeti.SerreGraph.edgeEndpoints`, `edgeEndpoints_toGeomEdge`,
  `branchSideEndpoints`, `branchBoundaryCard`, `branchBoundaryCard_comm`.
* `\label{def:sd_bw_decomp}` — `TauCeti.SerreGraph.BranchDecomposition`, `IsBijective`,
  `edgeSideEdges`, `edgeWidth`, `width`, `mapIso`, `HasBranchwidthLe`, `branchwidth`.
* `\label{thm:sd_bw_caterpillar}` — `exists_branchDecomposition_of_finite`,
  `hasBranchwidthLe_branchwidth`, `branchwidth_le_iff`,
  `branchBoundaryCard_singleton_le_branchwidth`, `branchBoundaryCard_singleton_le_width`,
  `branchwidth_eq_zero_of_card_geomEdge_le_one`.
* `\label{thm:sd_bw_pruning}` — `exists_isBijective_branchDecomposition_le_width`,
  `exists_isBijective_branchDecomposition_of_two_le`.
* `\label{thm:sd_bw_simple_and_rs}` — `SimpleGraph.toSerreGraphGeomEdgeEquiv`,
  `SimpleGraph.HasBranchwidthLe`, `SimpleGraph.branchwidth`, `SimpleGraph.branchwidth_bot`,
  `SimpleGraph.branchwidth_completeGraph_fin_two`,
  `SimpleGraph.branchwidth_completeGraph_fin_three`,
  `SimpleGraph.not_branchwidth_lt_treewidth_completeGraph_fin_three`,
  `SimpleGraph.branchwidth_le_treewidth_add_one`.
-/

public section

universe u v w

namespace TauCeti.SerreGraph

section EndpointsAndBoundary

/-- The set of vertices incident to a geometric edge `e : Γ.GeomEdge`. -/
def edgeEndpoints (Γ : SerreGraph.{u, v}) (e : Γ.GeomEdge) : Set Γ.V :=
  {v : Γ.V | ∃ d : Γ.E, Γ.toGeomEdge d = e ∧ Γ.src d = v}

/-- Definitional unfolding of `TauCeti.SerreGraph.edgeEndpoints`. -/
lemma edgeEndpoints_def (Γ : SerreGraph.{u, v}) (e : Γ.GeomEdge) :
    Γ.edgeEndpoints e = {v : Γ.V | ∃ d : Γ.E, Γ.toGeomEdge d = e ∧ Γ.src d = v} := (rfl)

/-- Membership characterization for `TauCeti.SerreGraph.edgeEndpoints`. -/
@[simp, grind =] theorem mem_edgeEndpoints_iff (Γ : SerreGraph.{u, v})
    {e : Γ.GeomEdge} {v : Γ.V} :
    v ∈ Γ.edgeEndpoints e ↔ ∃ d : Γ.E, Γ.toGeomEdge d = e ∧ Γ.src d = v := Iff.rfl

/-- For any dart `d`, the endpoints of `Γ.toGeomEdge d` are `{Γ.src d, Γ.tgt d}`. -/
theorem edgeEndpoints_toGeomEdge (Γ : SerreGraph.{u, v}) (d : Γ.E) :
    Γ.edgeEndpoints (Γ.toGeomEdge d) = {Γ.src d, Γ.tgt d} := by
  ext v; simp only [mem_edgeEndpoints_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨d', hd', hsv⟩ ↦ ?_, ?_⟩
  · rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp hd'.symm with rfl | rfl
    · exact .inl hsv.symm
    · exact .inr (by simpa [Γ.src_rev] using hsv.symm)
  · rintro (rfl | rfl)
    · exact ⟨d, rfl, rfl⟩
    · exact ⟨Γ.rev d, Γ.toGeomEdge_rev d, Γ.src_rev d⟩

/-- The source of a dart belongs to the endpoints of its geometric edge. -/
theorem src_mem_edgeEndpoints (Γ : SerreGraph.{u, v}) (d : Γ.E) :
    Γ.src d ∈ Γ.edgeEndpoints (Γ.toGeomEdge d) := ⟨d, rfl, rfl⟩

/-- The target of a dart belongs to the endpoints of its geometric edge. -/
theorem tgt_mem_edgeEndpoints (Γ : SerreGraph.{u, v}) (d : Γ.E) :
    Γ.tgt d ∈ Γ.edgeEndpoints (Γ.toGeomEdge d) := ⟨Γ.rev d, Γ.toGeomEdge_rev d, Γ.src_rev d⟩

/-- Every geometric edge has finitely many endpoints (at most two). -/
theorem edgeEndpoints_finite (Γ : SerreGraph.{u, v}) (e : Γ.GeomEdge) :
    (Γ.edgeEndpoints e).Finite := by
  obtain ⟨d, rfl⟩ := Γ.toGeomEdge_surjective e
  rw [Γ.edgeEndpoints_toGeomEdge d]; exact Set.toFinite _

/-- Every geometric edge has at least one endpoint. -/
theorem edgeEndpoints_nonempty (Γ : SerreGraph.{u, v}) (e : Γ.GeomEdge) :
    (Γ.edgeEndpoints e).Nonempty := by
  obtain ⟨d, rfl⟩ := Γ.toGeomEdge_surjective e
  exact ⟨Γ.src d, Γ.src_mem_edgeEndpoints d⟩

/-- The set of vertices incident to at least one geometric edge in `E₁`. -/
def branchSideEndpoints (Γ : SerreGraph.{u, v}) (E₁ : Set Γ.GeomEdge) : Set Γ.V :=
  ⋃ e ∈ E₁, Γ.edgeEndpoints e

/-- Definitional unfolding of `TauCeti.SerreGraph.branchSideEndpoints`. -/
lemma branchSideEndpoints_def (Γ : SerreGraph.{u, v}) (E₁ : Set Γ.GeomEdge) :
    Γ.branchSideEndpoints E₁ = ⋃ e ∈ E₁, Γ.edgeEndpoints e := (rfl)

/-- Membership characterization for `TauCeti.SerreGraph.branchSideEndpoints`. -/
@[simp, grind =] theorem mem_branchSideEndpoints_iff (Γ : SerreGraph.{u, v})
    {E₁ : Set Γ.GeomEdge} {v : Γ.V} :
    v ∈ Γ.branchSideEndpoints E₁ ↔ ∃ e ∈ E₁, v ∈ Γ.edgeEndpoints e := by
  simp only [branchSideEndpoints_def, Set.mem_iUnion, exists_prop]

/-- No vertices are incident to the empty set of geometric edges. -/
@[simp] theorem branchSideEndpoints_empty (Γ : SerreGraph.{u, v}) :
    Γ.branchSideEndpoints ∅ = ∅ := by ext v; simp

/-- The endpoints of a singleton edge set `{e}` equal `Γ.edgeEndpoints e`. -/
@[simp] theorem branchSideEndpoints_singleton (Γ : SerreGraph.{u, v}) (e : Γ.GeomEdge) :
    Γ.branchSideEndpoints {e} = Γ.edgeEndpoints e := by ext v; simp

/-- Monotonicity of `TauCeti.SerreGraph.branchSideEndpoints`. -/
theorem branchSideEndpoints_mono (Γ : SerreGraph.{u, v}) {E₁ E₂ : Set Γ.GeomEdge}
    (h : E₁ ⊆ E₂) : Γ.branchSideEndpoints E₁ ⊆ Γ.branchSideEndpoints E₂ := by
  intro v hv; obtain ⟨e, he, hve⟩ := (Γ.mem_branchSideEndpoints_iff).mp hv
  exact (Γ.mem_branchSideEndpoints_iff).mpr ⟨e, h he, hve⟩

/-- Union distributivity of `TauCeti.SerreGraph.branchSideEndpoints`. -/
theorem branchSideEndpoints_union (Γ : SerreGraph.{u, v}) (E₁ E₂ : Set Γ.GeomEdge) :
    Γ.branchSideEndpoints (E₁ ∪ E₂) =
      Γ.branchSideEndpoints E₁ ∪ Γ.branchSideEndpoints E₂ := by
  ext v; simp only [mem_branchSideEndpoints_iff, Set.mem_union]
  exact ⟨fun ⟨e, h, hv⟩ ↦ h.imp (⟨e, ·, hv⟩) (⟨e, ·, hv⟩),
    fun h ↦ h.elim (fun ⟨e, h1, h2⟩ ↦ ⟨e, .inl h1, h2⟩) (fun ⟨e, h1, h2⟩ ↦ ⟨e, .inr h1, h2⟩)⟩

/-- If `E₁` is finite, then `Γ.branchSideEndpoints E₁` is finite. -/
theorem branchSideEndpoints_finite (Γ : SerreGraph.{u, v}) {E₁ : Set Γ.GeomEdge}
    (hE : E₁.Finite) : (Γ.branchSideEndpoints E₁).Finite :=
  hE.biUnion fun e _ ↦ Γ.edgeEndpoints_finite e

/-- Cardinality of the vertex boundary shared between two geometric-edge sets `E₁` and `E₂`. -/
noncomputable def branchBoundaryCard (Γ : SerreGraph.{u, v}) (E₁ E₂ : Set Γ.GeomEdge) : ℕ :=
  Nat.card ↑(Γ.branchSideEndpoints E₁ ∩ Γ.branchSideEndpoints E₂)

/-- Definitional unfolding of `TauCeti.SerreGraph.branchBoundaryCard`. -/
lemma branchBoundaryCard_def (Γ : SerreGraph.{u, v}) (E₁ E₂ : Set Γ.GeomEdge) :
    Γ.branchBoundaryCard E₁ E₂ =
      Nat.card ↑(Γ.branchSideEndpoints E₁ ∩ Γ.branchSideEndpoints E₂) := (rfl)

/-- `branchBoundaryCard` agrees with `Set.ncard` on the intersection of endpoint sets. -/
theorem branchBoundaryCard_eq_ncard (Γ : SerreGraph.{u, v}) (E₁ E₂ : Set Γ.GeomEdge) :
    Γ.branchBoundaryCard E₁ E₂ =
      (Γ.branchSideEndpoints E₁ ∩ Γ.branchSideEndpoints E₂).ncard :=
  (Set.ncard_def _).symm

/-- Symmetry of `TauCeti.SerreGraph.branchBoundaryCard`. -/
theorem branchBoundaryCard_comm (Γ : SerreGraph.{u, v}) (E₁ E₂ : Set Γ.GeomEdge) :
    Γ.branchBoundaryCard E₁ E₂ = Γ.branchBoundaryCard E₂ E₁ := by
  rw [branchBoundaryCard_def, branchBoundaryCard_def, Set.inter_comm]

/-- The boundary with the empty edge set on the left has size `0`. -/
@[simp] theorem branchBoundaryCard_empty_left (Γ : SerreGraph.{u, v}) (E₂ : Set Γ.GeomEdge) :
    Γ.branchBoundaryCard ∅ E₂ = 0 := by
  rw [branchBoundaryCard_eq_ncard, branchSideEndpoints_empty, Set.empty_inter, Set.ncard_empty]

/-- The boundary with the empty edge set on the right has size `0`. -/
@[simp] theorem branchBoundaryCard_empty_right (Γ : SerreGraph.{u, v}) (E₁ : Set Γ.GeomEdge) :
    Γ.branchBoundaryCard E₁ ∅ = 0 := by
  rw [branchBoundaryCard_comm, branchBoundaryCard_empty_left]

/-- Bounding `branchBoundaryCard` by `(Γ.branchSideEndpoints E₁).ncard` when `E₁` is finite. -/
theorem branchBoundaryCard_le_ncard_left (Γ : SerreGraph.{u, v}) {E₁ : Set Γ.GeomEdge}
    (hE₁ : E₁.Finite) (E₂ : Set Γ.GeomEdge) :
    Γ.branchBoundaryCard E₁ E₂ ≤ (Γ.branchSideEndpoints E₁).ncard := by
  rw [branchBoundaryCard_eq_ncard]
  exact Set.ncard_le_ncard Set.inter_subset_left (Γ.branchSideEndpoints_finite hE₁)

/-- Bounding `branchBoundaryCard` by `(Γ.branchSideEndpoints E₂).ncard` when `E₂` is finite. -/
theorem branchBoundaryCard_le_ncard_right (Γ : SerreGraph.{u, v}) (E₁ : Set Γ.GeomEdge)
    {E₂ : Set Γ.GeomEdge} (hE₂ : E₂.Finite) :
    Γ.branchBoundaryCard E₁ E₂ ≤ (Γ.branchSideEndpoints E₂).ncard := by
  rw [branchBoundaryCard_comm]; exact Γ.branchBoundaryCard_le_ncard_left hE₂ E₁

/-- Left monotonicity of `branchBoundaryCard` when the target boundary is finite. -/
theorem branchBoundaryCard_mono_left (Γ : SerreGraph.{u, v}) {E₁ E₁' E₂ : Set Γ.GeomEdge}
    (hsub : E₁ ⊆ E₁')
    (hfin : (Γ.branchSideEndpoints E₁' ∩ Γ.branchSideEndpoints E₂).Finite) :
    Γ.branchBoundaryCard E₁ E₂ ≤ Γ.branchBoundaryCard E₁' E₂ := by
  rw [branchBoundaryCard_eq_ncard, branchBoundaryCard_eq_ncard]
  exact Set.ncard_le_ncard
    (Set.inter_subset_inter_left _ (Γ.branchSideEndpoints_mono hsub)) hfin

/-- Right monotonicity of `branchBoundaryCard` when the target boundary is finite. -/
theorem branchBoundaryCard_mono_right (Γ : SerreGraph.{u, v}) {E₁ E₂ E₂' : Set Γ.GeomEdge}
    (hsub : E₂ ⊆ E₂')
    (hfin : (Γ.branchSideEndpoints E₁ ∩ Γ.branchSideEndpoints E₂').Finite) :
    Γ.branchBoundaryCard E₁ E₂ ≤ Γ.branchBoundaryCard E₁ E₂' := by
  rw [Γ.branchBoundaryCard_comm E₁ E₂, Γ.branchBoundaryCard_comm E₁ E₂']
  exact Γ.branchBoundaryCard_mono_left hsub (Set.inter_comm _ _ ▸ hfin)

/-- A Serre graph with finitely many darts has finitely many geometric edges. -/
theorem finite_geomEdge (Γ : SerreGraph.{u, v}) [Finite Γ.E] : Finite Γ.GeomEdge :=
  Finite.of_surjective Γ.toGeomEdge Γ.toGeomEdge_surjective

end EndpointsAndBoundary

section BranchDecompositions

/-- A *branch decomposition* of a Serre graph `Γ` over `I` consists of a finite binary tree `tree`
and an injective map `leafMap` sending every geometric edge of `Γ` to a leaf of `tree`.
Unlabelled leaves of `tree` are permitted. -/
@[ext] structure BranchDecomposition (Γ : SerreGraph.{u, v}) (I : Type w) where
  /-- Underlying binary tree. -/
  tree : SimpleGraph I
  /-- Every vertex of `tree` has degree `1` or `3`. -/
  isBinary : tree.IsBinaryTree
  /-- Injection from geometric edges of `Γ` into the leaves of `tree`. -/
  leafMap : Γ.GeomEdge → I
  /-- Distinct geometric edges of `Γ` occupy distinct leaves of `tree`. -/
  injective_leafMap : Function.Injective leafMap
  /-- Every geometric edge of `Γ` lands in `tree.leafSet`. -/
  mem_leafSet : ∀ e : Γ.GeomEdge, leafMap e ∈ tree.leafSet

/-- A branch decomposition is *bijective* if every leaf of `D.tree` lies in `range D.leafMap`. -/
def BranchDecomposition.IsBijective {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) : Prop := Set.range D.leafMap = D.tree.leafSet

/-- Definitional unfolding of `BranchDecomposition.IsBijective`. -/
lemma BranchDecomposition.isBijective_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) : D.IsBijective = (Set.range D.leafMap = D.tree.leafSet) :=
  (rfl)

/-- Equivalence unfolding `BranchDecomposition.IsBijective`. -/
@[grind =] theorem BranchDecomposition.isBijective_iff {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) : D.IsBijective ↔ Set.range D.leafMap = D.tree.leafSet := .rfl

/-- `D.IsBijective` iff the corestriction of `D.leafMap` to `D.tree.leafSet` is bijective. -/
theorem BranchDecomposition.isBijective_iff_bijective {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) : D.IsBijective ↔
    Function.Bijective
      (fun e : Γ.GeomEdge ↦ (⟨D.leafMap e, D.mem_leafSet e⟩ : D.tree.leafSet)) :=
  isBijective_def D ▸ ⟨fun h ↦ ⟨fun _ _ he ↦ D.injective_leafMap (congrArg Subtype.val he),
      fun ⟨x, hx⟩ ↦ let ⟨e, he⟩ := (h ▸ hx : x ∈ Set.range D.leafMap); ⟨e, Subtype.ext he⟩⟩,
    fun hb ↦ Set.Subset.antisymm (fun _ ⟨e, he⟩ ↦ he ▸ D.mem_leafSet e) fun x hx ↦
      let ⟨e, he⟩ := hb.2 ⟨x, hx⟩; ⟨e, congrArg Subtype.val he⟩⟩

/-- The set of geometric edges of `Γ` lying on the `s`-side of `{s, t}` in `D.tree`. -/
def BranchDecomposition.edgeSideEdges {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) (s t : I) : Set Γ.GeomEdge :=
  D.leafMap ⁻¹' D.tree.treeEdgeSide s t

/-- Definitional unfolding of `BranchDecomposition.edgeSideEdges`. -/
lemma BranchDecomposition.edgeSideEdges_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) (s t : I) :
    D.edgeSideEdges s t = D.leafMap ⁻¹' D.tree.treeEdgeSide s t := (rfl)

/-- Membership characterization for `BranchDecomposition.edgeSideEdges`. -/
@[simp, grind =] theorem BranchDecomposition.mem_edgeSideEdges_iff {Γ : SerreGraph.{u, v}}
    {I : Type w} (D : Γ.BranchDecomposition I) {s t : I} {e : Γ.GeomEdge} :
    e ∈ D.edgeSideEdges s t ↔ D.leafMap e ∈ D.tree.treeEdgeSide s t := Iff.rfl

/-- Along any edge of `D.tree`, `edgeSideEdges t s` is the complement of `edgeSideEdges s t`. -/
theorem BranchDecomposition.compl_edgeSideEdges {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) {s t : I} (hadj : D.tree.Adj s t) :
    (D.edgeSideEdges s t)ᶜ = D.edgeSideEdges t s := by
  rw [edgeSideEdges_def, edgeSideEdges_def, ← Set.preimage_compl,
    D.isBinary.isTree.compl_treeEdgeSide hadj]

/-- Along any edge of `D.tree`, `edgeSideEdges s t` and `edgeSideEdges t s` are disjoint. -/
theorem BranchDecomposition.disjoint_edgeSideEdges {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) {s t : I} (hadj : D.tree.Adj s t) :
    Disjoint (D.edgeSideEdges s t) (D.edgeSideEdges t s) :=
  (D.isBinary.isTree.disjoint_treeEdgeSide hadj).preimage D.leafMap

/-- At `e : Γ.GeomEdge` and the unique neighbor `t` of `D.leafMap e`, `edgeSideEdges` isolates
`{e}`. -/
theorem BranchDecomposition.edgeSideEdges_leafMap {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) {e : Γ.GeomEdge} {t : I} (hadj : D.tree.Adj (D.leafMap e) t) :
    D.edgeSideEdges (D.leafMap e) t = {e} := by
  have he : D.tree.neighborSet (D.leafMap e) \ {t} = ∅ := Set.eq_empty_of_forall_notMem
    fun _ hu ↦ hu.2 ((SimpleGraph.mem_leafSet_iff.mp (D.mem_leafSet e)).eq_of_adj hu.1 hadj)
  rw [edgeSideEdges_def, D.isBinary.isTree.treeEdgeSide_eq_singleton_union_biUnion hadj, he]
  ext e'; simp [D.injective_leafMap.eq_iff]

/-- The branch-width order of `{s, t}` in a branch decomposition `D`. -/
noncomputable def BranchDecomposition.edgeWidth {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) (s t : I) : ℕ :=
  Γ.branchBoundaryCard (D.edgeSideEdges s t) (D.edgeSideEdges t s)

/-- Definitional unfolding of `BranchDecomposition.edgeWidth`. -/
lemma BranchDecomposition.edgeWidth_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) (s t : I) :
    D.edgeWidth s t = Γ.branchBoundaryCard (D.edgeSideEdges s t) (D.edgeSideEdges t s) := (rfl)

/-- Symmetry of `BranchDecomposition.edgeWidth` for arbitrary pairs `(s, t)`. -/
theorem BranchDecomposition.edgeWidth_symm {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) (s t : I) : D.edgeWidth s t = D.edgeWidth t s :=
  Γ.branchBoundaryCard_comm _ _

/-- At `e : Γ.GeomEdge` and the unique neighbor `t` of `D.leafMap e`, the leaf edge width equals
`Γ.branchBoundaryCard {e} {e}ᶜ`. -/
theorem BranchDecomposition.edgeWidth_leafMap {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) {e : Γ.GeomEdge} {t : I} (hadj : D.tree.Adj (D.leafMap e) t) :
    D.edgeWidth (D.leafMap e) t = Γ.branchBoundaryCard {e} {e}ᶜ := by
  rw [edgeWidth_def, D.edgeSideEdges_leafMap hadj, ← D.compl_edgeSideEdges hadj,
    D.edgeSideEdges_leafMap hadj]

/-- The *width* of `D` is the supremum of `D.edgeWidth s t` over all edges `{s, t}` of
`D.tree`. -/
noncomputable def BranchDecomposition.width {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) : ℕ :=
  sSup {w : ℕ | ∃ s t : I, D.tree.Adj s t ∧ w = D.edgeWidth s t}

/-- Definitional unfolding of `BranchDecomposition.width`. -/
lemma BranchDecomposition.width_def {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) :
    D.width = sSup {w : ℕ | ∃ s t : I, D.tree.Adj s t ∧ w = D.edgeWidth s t} := (rfl)

private lemma bddAbove_branchEdgeWidths {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) :
    BddAbove {w : ℕ | ∃ s t : I, D.tree.Adj s t ∧ w = D.edgeWidth s t} := by
  have : Finite I := D.isBinary.finite; let _ := Fintype.ofFinite I
  refine Set.Finite.bddAbove ((Set.Finite.image (fun p : I × I ↦ D.edgeWidth p.1 p.2)
    Set.finite_univ).subset ?_)
  rintro _ ⟨s, t, _, h⟩; exact ⟨(s, t), Set.mem_univ _, h.symm⟩

/-- Every edge width of `D.tree` is at most `D.width`. -/
theorem BranchDecomposition.edgeWidth_le_width {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) {s t : I} (hadj : D.tree.Adj s t) :
    D.edgeWidth s t ≤ D.width := le_csSup (bddAbove_branchEdgeWidths D) ⟨s, t, hadj, rfl⟩

/-- `D.width ≤ k` if and only if every edge of `D.tree` has width at most `k`. -/
theorem BranchDecomposition.width_le_iff {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) {k : ℕ} :
    D.width ≤ k ↔ ∀ ⦃s t : I⦄, D.tree.Adj s t → D.edgeWidth s t ≤ k :=
  ⟨fun h _ _ hadj ↦ (D.edgeWidth_le_width hadj).trans h,
    fun h ↦ csSup_le' fun _ ⟨_, _, hadj, h'⟩ ↦ h' ▸ h hadj⟩

/-- On a `Fintype`, `D.width` equals the `Finset.sup` of edge widths over `D.tree.edgeFinset`. -/
theorem BranchDecomposition.width_eq_sup_edgeFinset {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) [Fintype D.tree.edgeSet] :
    D.width = D.tree.edgeFinset.sup (Sym2.lift ⟨D.edgeWidth, D.edgeWidth_symm⟩) :=
  le_antisymm (D.width_le_iff.mpr fun s t hadj ↦ Finset.le_sup
      (f := Sym2.lift ⟨D.edgeWidth, D.edgeWidth_symm⟩)
      (by simpa using hadj : s(s, t) ∈ D.tree.edgeFinset))
    (Finset.sup_le fun e he ↦ by
      induction e using Sym2.ind with | _ s t => exact D.edgeWidth_le_width (by simpa using he))

/-- Every branch decomposition has width at least `Γ.branchBoundaryCard {e} {e}ᶜ` for every
geometric edge `e`. -/
theorem BranchDecomposition.branchBoundaryCard_singleton_le_width {Γ : SerreGraph.{u, v}}
    {I : Type w} (D : Γ.BranchDecomposition I) (e : Γ.GeomEdge) :
    Γ.branchBoundaryCard {e} {e}ᶜ ≤ D.width := by
  obtain ⟨t, ht, _⟩ := SimpleGraph.mem_leafSet_iff.mp (D.mem_leafSet e)
  simpa [D.edgeWidth_leafMap ht] using D.edgeWidth_le_width ht

/-- Transport a branch decomposition along a tree isomorphism `e : D.tree ≃g T'`. -/
def BranchDecomposition.mapIso {Γ : SerreGraph.{u, v}} {I J : Type*}
    (D : Γ.BranchDecomposition I) {T' : SimpleGraph J} (e : D.tree ≃g T') :
    Γ.BranchDecomposition J where
  tree := T'; isBinary := e.isBinaryTree_iff.mp D.isBinary; leafMap := e ∘ D.leafMap
  injective_leafMap := e.injective.comp D.injective_leafMap
  mem_leafSet g := e.image_leafSet ▸ ⟨D.leafMap g, D.mem_leafSet g, rfl⟩

/-- Transporting a branch decomposition by an isomorphism preserves `edgeSideEdges`. -/
theorem BranchDecomposition.edgeSideEdges_mapIso {Γ : SerreGraph.{u, v}} {I J : Type*}
    (D : Γ.BranchDecomposition I) {T' : SimpleGraph J} (e : D.tree ≃g T') (s t : I) :
    (D.mapIso e).edgeSideEdges (e s) (e t) = D.edgeSideEdges s t := by
  simp only [edgeSideEdges_def, mapIso, e.treeEdgeSide_eq, Set.preimage_comp,
    Set.preimage_image_eq _ e.injective]

/-- Transporting a branch decomposition by an isomorphism preserves `edgeWidth`. -/
theorem BranchDecomposition.edgeWidth_mapIso {Γ : SerreGraph.{u, v}} {I J : Type*}
    (D : Γ.BranchDecomposition I) {T' : SimpleGraph J} (e : D.tree ≃g T') (s t : I) :
    (D.mapIso e).edgeWidth (e s) (e t) = D.edgeWidth s t := by
  rw [edgeWidth_def, edgeWidth_def, D.edgeSideEdges_mapIso, D.edgeSideEdges_mapIso]

/-- Transporting a branch decomposition by an isomorphism preserves `width`. -/
theorem BranchDecomposition.width_mapIso {Γ : SerreGraph.{u, v}} {I J : Type*}
    (D : Γ.BranchDecomposition I) {T' : SimpleGraph J} (e : D.tree ≃g T') :
    (D.mapIso e).width = D.width := by
  refine le_antisymm ?_ ?_ <;> rw [BranchDecomposition.width_le_iff]
  · intro s' t' hadj; obtain ⟨s, rfl⟩ := e.surjective s'; obtain ⟨t, rfl⟩ := e.surjective t'
    exact (D.edgeWidth_mapIso e s t).trans_le (D.edgeWidth_le_width (e.map_adj_iff.mp hadj))
  · intro s t hadj; rw [← D.edgeWidth_mapIso e s t]
    exact (D.mapIso e).edgeWidth_le_width (e.map_adj_iff.mpr hadj)

/-- Transporting a branch decomposition by an isomorphism preserves `IsBijective`. -/
theorem BranchDecomposition.isBijective_mapIso_iff {Γ : SerreGraph.{u, v}} {I J : Type*}
    (D : Γ.BranchDecomposition I) {T' : SimpleGraph J} (e : D.tree ≃g T') :
    (D.mapIso e).IsBijective ↔ D.IsBijective := by
  rw [isBijective_iff, isBijective_iff]
  change Set.range (e ∘ D.leafMap) = T'.leafSet ↔ Set.range D.leafMap = D.tree.leafSet
  rw [Set.range_comp, ← e.image_leafSet]; exact Set.image_eq_image e.injective

/-- `Γ` *has branch-width at most `k`* if it admits a branch decomposition on `Fin n`
of width at most `k`. -/
def HasBranchwidthLe (Γ : SerreGraph.{u, v}) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (D : Γ.BranchDecomposition (Fin n)), D.width ≤ k

/-- Definitional unfolding of `TauCeti.SerreGraph.HasBranchwidthLe`. -/
lemma hasBranchwidthLe_def (Γ : SerreGraph.{u, v}) (k : ℕ) :
    Γ.HasBranchwidthLe k = ∃ (n : ℕ) (D : Γ.BranchDecomposition (Fin n)), D.width ≤ k := (rfl)

/-- Equivalence unfolding `TauCeti.SerreGraph.HasBranchwidthLe`. -/
@[simp, grind =] theorem hasBranchwidthLe_iff (Γ : SerreGraph.{u, v}) {k : ℕ} :
    Γ.HasBranchwidthLe k ↔ ∃ (n : ℕ) (D : Γ.BranchDecomposition (Fin n)), D.width ≤ k := Iff.rfl

/-- Any branch decomposition on an arbitrary index type `I` (automatically finite) witnesses
`HasBranchwidthLe`. -/
theorem HasBranchwidthLe.of_finite {Γ : SerreGraph.{u, v}} {I : Type w}
    (D : Γ.BranchDecomposition I) {k : ℕ} (hk : D.width ≤ k) : Γ.HasBranchwidthLe k := by
  have : Finite I := D.isBinary.finite; let _ := Fintype.ofFinite I
  let iso := SimpleGraph.Iso.map (Fintype.equivFin I) D.tree
  exact ⟨Fintype.card I, D.mapIso iso, (D.width_mapIso iso).trans_le hk⟩

/-- Monotonicity of `TauCeti.SerreGraph.HasBranchwidthLe`. -/
theorem HasBranchwidthLe.mono {Γ : SerreGraph.{u, v}} {k l : ℕ} (h : Γ.HasBranchwidthLe k)
    (hkl : k ≤ l) : Γ.HasBranchwidthLe l := let ⟨n, D, hD⟩ := h; ⟨n, D, hD.trans hkl⟩

/-- The *branch-width* `Γ.branchwidth` of a Serre graph `Γ`. -/
noncomputable def branchwidth (Γ : SerreGraph.{u, v}) : ℕ := sInf {k : ℕ | Γ.HasBranchwidthLe k}

/-- Definitional unfolding of `TauCeti.SerreGraph.branchwidth`. -/
lemma branchwidth_def (Γ : SerreGraph.{u, v}) :
    Γ.branchwidth = sInf {k : ℕ | Γ.HasBranchwidthLe k} := (rfl)

private def discreteGeomEdgeSerre (Γ : SerreGraph.{u, v}) : SerreGraph.{v, 0} :=
  ⟨Γ.GeomEdge, PEmpty, PEmpty.elim, PEmpty.elim, fun e ↦ e.elim, fun e ↦ e.elim⟩

/-- Every Serre graph with finitely many geometric edges admits a branch decomposition on
some `Fin n`. -/
theorem exists_branchDecomposition_of_finite (Γ : SerreGraph.{u, v}) [Finite Γ.GeomEdge] :
    ∃ (n : ℕ), Nonempty (Γ.BranchDecomposition (Fin n)) := by
  let _ : Finite (discreteGeomEdgeSerre Γ).V := ‹Finite Γ.GeomEdge›
  obtain ⟨n, ⟨C⟩⟩ := (discreteGeomEdgeSerre Γ).exists_carvingDecomposition_of_finite
  exact ⟨n, ⟨⟨C.tree, C.isBinary, C.leafMap, C.injective_leafMap, C.mem_leafSet⟩⟩⟩

/-- Every Serre graph with finitely many geometric edges satisfies `Γ.HasBranchwidthLe k` for
some `k : ℕ`. -/
theorem exists_hasBranchwidthLe_of_finite (Γ : SerreGraph.{u, v}) [Finite Γ.GeomEdge] :
    ∃ k : ℕ, Γ.HasBranchwidthLe k :=
  let ⟨n, ⟨D⟩⟩ := Γ.exists_branchDecomposition_of_finite; ⟨D.width, n, D, le_rfl⟩

/-- On a Serre graph with finitely many geometric edges, `Γ.branchwidth` is attained. -/
theorem hasBranchwidthLe_branchwidth (Γ : SerreGraph.{u, v}) [Finite Γ.GeomEdge] :
    Γ.HasBranchwidthLe Γ.branchwidth :=
  Nat.sInf_mem (s := {k : ℕ | Γ.HasBranchwidthLe k}) Γ.exists_hasBranchwidthLe_of_finite

/-- `Γ.branchwidth ≤ k` if and only if `Γ.HasBranchwidthLe k`. -/
@[simp, grind =] theorem branchwidth_le_iff (Γ : SerreGraph.{u, v}) [Finite Γ.GeomEdge]
    {k : ℕ} : Γ.branchwidth ≤ k ↔ Γ.HasBranchwidthLe k :=
  ⟨fun h ↦ Γ.hasBranchwidthLe_branchwidth.mono h, fun h ↦ Nat.sInf_le h⟩

/-- Every Serre graph with finitely many geometric edges satisfies
`Γ.branchBoundaryCard {e} {e}ᶜ ≤ Γ.branchwidth` for every `e : Γ.GeomEdge`. -/
theorem branchBoundaryCard_singleton_le_branchwidth (Γ : SerreGraph.{u, v}) [Finite Γ.GeomEdge]
    (e : Γ.GeomEdge) : Γ.branchBoundaryCard {e} {e}ᶜ ≤ Γ.branchwidth :=
  let ⟨_, D, hD⟩ := Γ.hasBranchwidthLe_branchwidth
  (D.branchBoundaryCard_singleton_le_width e).trans hD

/-- A finite Serre graph with at most one geometric edge has `HasBranchwidthLe 0`. -/
theorem hasBranchwidthLe_zero_of_card_geomEdge_le_one (Γ : SerreGraph.{u, v})
    [Finite Γ.GeomEdge] (hcard : Nat.card Γ.GeomEdge ≤ 1) : Γ.HasBranchwidthLe 0 := by
  have : Subsingleton Γ.GeomEdge := Finite.card_le_one_iff_subsingleton.mp hcard
  have hmem : (0 : Fin 2) ∈ (SimpleGraph.pathGraph 2).leafSet :=
    SimpleGraph.mem_leafSet_iff_ncard_eq_one.mpr <| by
      rw [show (SimpleGraph.pathGraph 2).neighborSet 0 = {1} from by
        ext j; fin_cases j <;> decide, Set.ncard_singleton]
  let D : Γ.BranchDecomposition (Fin 2) :=
    ⟨SimpleGraph.pathGraph 2, SimpleGraph.isBinaryTree_pathGraph_two, fun _ ↦ 0,
      fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ hmem⟩
  refine ⟨2, D, D.width_le_iff.mpr fun s t hadj ↦ ?_⟩
  have hzero : D.edgeSideEdges s t = ∅ ∨ D.edgeSideEdges t s = ∅ := by
    by_cases hs : s = 0
    · subst hs; right; ext e; simpa [D] using D.isBinary.isTree.notMem_treeEdgeSide hadj.symm
    · have ht : t = 0 := by have := D.tree.ne_of_adj hadj; omega
      subst ht; left; ext e; simpa [D] using D.isBinary.isTree.notMem_treeEdgeSide hadj
  rw [BranchDecomposition.edgeWidth_def]; rcases hzero with h | h <;> simp [h]

/-- A finite Serre graph with at most one geometric edge has branch-width `0`. -/
theorem branchwidth_eq_zero_of_card_geomEdge_le_one (Γ : SerreGraph.{u, v})
    [Finite Γ.GeomEdge] (hcard : Nat.card Γ.GeomEdge ≤ 1) : Γ.branchwidth = 0 :=
  Nat.eq_zero_of_le_zero
    (Γ.branchwidth_le_iff.mpr (Γ.hasBranchwidthLe_zero_of_card_geomEdge_le_one hcard))

end BranchDecompositions

section LeafPruning

private lemma sym2_val_eq_iff_bw {α : Type*} {p : α → Prop} (x y u v : Subtype p) :
    s(x.1, y.1) = s(u.1, v.1) ↔ s(x, y) = s(u, v) := by simp only [Sym2.eq_iff, Subtype.ext_iff]

private lemma reachable_deleteEdges_side_bw {α β : Type*} {G : SimpleGraph α}
    {H : SimpleGraph β} {e₂ : Sym2 β} {s t b : α} (f : ∀ x ∈ G.treeEdgeSide s t, β)
    (hmap : ∀ ⦃x y⦄ (hx : x ∈ G.treeEdgeSide s t) (hy : y ∈ G.treeEdgeSide s t),
      (G.deleteEdges {s(s, t)}).Adj x y → (H.deleteEdges {e₂}).Adj (f x hx) (f y hy))
    (h : (G.deleteEdges {s(s, t)}).Reachable s b) :
    (H.deleteEdges {e₂}).Reachable (f s (G.self_mem_treeEdgeSide s t)) (f b h) := by
  let rec go : ∀ {a c : α} (ha : a ∈ G.treeEdgeSide s t) (hc : c ∈ G.treeEdgeSide s t),
      (G.deleteEdges {s(s, t)}).Walk a c → (H.deleteEdges {e₂}).Reachable (f a ha) (f c hc)
    | _, _, _, _, .nil => .refl _
    | _, _, ha, hc, .cons hs q =>
      have hy := ha.trans (SimpleGraph.Adj.reachable hs)
      (SimpleGraph.Adj.reachable (hmap ha hy hs)).trans (go hy hc q)
  exact h.elim fun q ↦ go (G.self_mem_treeEdgeSide s t) h q

private lemma prune_step_bw {I : Type w} (Γ : SerreGraph.{u, v})
    (hcard : 2 ≤ Nat.card Γ.GeomEdge) (D : Γ.BranchDecomposition I) (hnot : ¬ D.IsBijective) :
    ∃ (I' : Type w) (D' : Γ.BranchDecomposition I'),
      Nat.card I' < Nat.card I ∧ D'.width ≤ D.width := by
  classical
  have := D.isBinary.finite; have := Finite.of_injective D.leafMap D.injective_leafMap
  let _ := Fintype.ofFinite I; let _ := Fintype.ofFinite Γ.GeomEdge
  have htree := D.isBinary.isTree
  have hbin_deg := (SimpleGraph.isBinaryTree_iff.mp D.isBinary).2
  have hsub_deg := (SimpleGraph.isSubcubicTree_iff.mp D.isBinary.isSubcubicTree).2.2
  obtain ⟨ℓ, hℓ_leaf, hℓ_nmem⟩ := Set.exists_of_ssubset (lt_of_le_of_ne
    (Set.range_subset_iff.mpr D.mem_leafSet) fun h ↦ hnot (D.isBijective_iff.mpr h))
  obtain ⟨p, hℓp, hℓ_uniq⟩ := SimpleGraph.mem_leafSet_iff.mp hℓ_leaf
  have hℓp_ne := D.tree.ne_of_adj hℓp
  have hp_deg3 : (D.tree.neighborSet p).ncard = 3 := (hbin_deg p).resolve_left fun hp1 ↦ by
    have hnb : D.tree.neighborSet p = {ℓ} := (Set.eq_of_subset_of_ncard_le
      (Set.singleton_subset_iff.mpr hℓp.symm) (by rw [hp1, Set.ncard_singleton])).symm
    have hstay {x y : I} (w : D.tree.Walk x y) : x = ℓ ∨ x = p → y = ℓ ∨ y = p := by
      induction w with | nil => exact id | @cons _ _ _ h _ ih =>
        rintro (hx | hx); exacts [ih (.inr (hℓ_uniq _ (hx ▸ h))), ih (.inl (hnb.subset (hx ▸ h)))]
    obtain ⟨e₁, e₂, hne⟩ := (Fintype.one_lt_card_iff (α := Γ.GeomEdge)).mp
      (by rw [← Nat.card_eq_fintype_card]; omega)
    have hfe (e) := (hstay (htree.connected ℓ (D.leafMap e)).some (.inl rfl)).resolve_left
      fun h ↦ hℓ_nmem ⟨e, h⟩
    exact hne (D.injective_leafMap ((hfe e₁).trans (hfe e₂).symm))
  obtain ⟨a, ⟨hpa, haℓ⟩, b, ⟨hpb, hbℓ⟩, hab_ne⟩ := (Set.one_lt_ncard
    (Set.toFinite (D.tree.neighborSet p \ {ℓ}))).mp
      (by rw [Set.ncard_sdiff_singleton_of_mem hℓp.symm, hp_deg3]; decide)
  have hap_ne := D.tree.ne_of_adj hpa.symm; have hbp_ne := D.tree.ne_of_adj hpb.symm
  have hnb_p : D.tree.neighborSet p = {ℓ, a, b} := (Set.eq_of_subset_of_ncard_le
    (fun z hz ↦ by rcases hz with rfl | rfl | rfl <;> [exact hℓp.symm; exact hpa; exact hpb])
    (by rw [hp_deg3, Set.ncard_insert_of_notMem (by simp [Ne.symm haℓ, Ne.symm hbℓ]),
      Set.ncard_pair hab_ne])).symm
  have hab_nadj : ¬ D.tree.Adj a b := fun hab ↦ Set.disjoint_left.mp
    (htree.disjoint_treeEdgeSide hpa.symm)
    (SimpleGraph.Adj.reachable <| SimpleGraph.deleteEdges_adj.mpr
      ⟨hab, fun h ↦ hbp_ne (by simpa [Sym2.eq_iff, hap_ne] using h)⟩)
    (SimpleGraph.Adj.reachable <| SimpleGraph.deleteEdges_adj.mpr
      ⟨hpb, fun h ↦ hab_ne.symm (by simpa [Sym2.eq_iff, hap_ne.symm] using h)⟩)
  let I' := {x : I // x ≠ ℓ ∧ x ≠ p}; let a' : I' := ⟨a, haℓ, hap_ne⟩
  let b' : I' := ⟨b, hbℓ, hbp_ne⟩; have ha'b' : a' ≠ b' := fun h ↦ hab_ne (congrArg Subtype.val h)
  let T' : SimpleGraph I' :=
    { Adj x y := D.tree.Adj x.1 y.1 ∨ (x = a' ∧ y = b') ∨ (x = b' ∧ y = a')
      symm := ⟨fun _ _ h ↦ by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl h.symm, .inr (.inr ⟨rfl, rfl⟩), .inr (.inl ⟨rfl, rfl⟩)]⟩
      loopless := ⟨fun x ↦ by
        rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        exacts [D.tree.loopless.irrefl x.1 h, ha'b' (h1.symm.trans h2),
          ha'b'.symm (h1.symm.trans h2)]⟩ }
  have hT'_conn : T'.Connected := by
    let rep (x : I) : I' := if hx : x ≠ ℓ ∧ x ≠ p then ⟨x, hx⟩ else a'
    have rep_p {z : I} (hz : z ≠ ℓ ∧ z ≠ p) (hzp : D.tree.Adj z p) : T'.Reachable ⟨z, hz⟩ a' := by
      rcases (hnb_p ▸ hzp.symm : z ∈ ({ℓ, a, b} : Set I)) with rfl | rfl | rfl
      exacts [(hz.1 rfl).elim, .refl _, SimpleGraph.Adj.reachable (.inr (.inr ⟨rfl, rfl⟩))]
    have hstep {x y : I} (hxy : D.tree.Adj x y) : T'.Reachable (rep x) (rep y) := by
      dsimp [rep]; split_ifs with hx hy hy; exacts [SimpleGraph.Adj.reachable (.inl hxy),
        if hyℓ : y = ℓ then (hx.2 (hℓ_uniq x (hyℓ ▸ hxy.symm))).elim
        else rep_p hx ((by tauto : y = p) ▸ hxy), if hxℓ : x = ℓ then
          (hy.2 (hℓ_uniq y (hxℓ ▸ hxy))).elim
        else (rep_p hy ((by tauto : x = p) ▸ hxy.symm)).symm, .refl _]
    let rec hwalk : ∀ {x y : I}, D.tree.Walk x y → T'.Reachable (rep x) (rep y)
      | _, _, .nil => .refl _ | _, _, .cons h q => (hstep h).trans (hwalk q)
    exact (SimpleGraph.connected_iff _).mpr ⟨fun u' v' ↦ by
      simpa [rep, u'.2, v'.2] using hwalk (htree.connected u'.1 v'.1).some, ⟨a'⟩⟩
  have hdeg_end (x' y' : I') (hpx : D.tree.Adj p x'.1) (hnxy : ¬ D.tree.Adj x'.1 y'.1)
      (hiff : ∀ z' : I', T'.Adj x' z' ↔ D.tree.Adj x'.1 z'.1 ∨ z' = y') :
      (T'.neighborSet x').ncard = (D.tree.neighborSet x'.1).ncard := by
    have himg : Subtype.val '' T'.neighborSet x' = insert y'.1 (D.tree.neighborSet x'.1 \ {p}) := by
      ext z; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Set.mem_insert_iff,
        Set.mem_sdiff, Set.mem_singleton_iff, Subtype.exists, hiff]
      exact ⟨by rintro ⟨_, hw, (h | rfl), rfl⟩; exacts [.inr ⟨h, hw.2⟩, .inl rfl],
        by rintro (rfl | ⟨h, hp⟩); exacts [⟨y'.1, y'.2, .inr rfl, rfl⟩,
          ⟨z, ⟨fun h' ↦ x'.2.2 (hℓ_uniq x'.1 (h' ▸ h.symm)), hp⟩, .inl h, rfl⟩]⟩
    have := (Set.ncard_pos (Set.toFinite (D.tree.neighborSet x'.1))).mpr ⟨p, hpx.symm⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
      Set.ncard_insert_of_notMem (by rintro ⟨h, _⟩; exact hnxy h) (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hpx.symm]; omega
  have hdeg_eq (x' : I') : (T'.neighborSet x').ncard = (D.tree.neighborSet x'.1).ncard := by
    by_cases hxa : x' = a'; · subst hxa; exact hdeg_end a' b' hpa hab_nadj (by simp [T', ha'b'])
    by_cases hxb : x' = b'
    · subst hxb; exact hdeg_end b' a' hpb (hab_nadj ·.symm) (by simp [T', ha'b'.symm])
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
      show Subtype.val '' T'.neighborSet x' = D.tree.neighborSet x'.1 from Set.ext fun z ↦ by
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subtype.exists]
        refine ⟨fun ⟨_, _, h, rfl⟩ ↦ ?_, fun hxz ↦ ?_⟩
        · rcases h with h | ⟨h1, _⟩ | ⟨h1, _⟩; exacts [h, (hxa h1).elim, (hxb h1).elim]
        · have hzp : z ≠ p := fun h ↦ by
            rcases (hnb_p ▸ h ▸ hxz.symm : x'.1 ∈ ({ℓ, a, b} : Set I)) with h1 | h1 | h1
            exacts [x'.2.1 h1, hxa (Subtype.ext h1), hxb (Subtype.ext h1)]
          exact ⟨z, ⟨fun h ↦ x'.2.2 (hℓ_uniq x'.1 (h ▸ hxz.symm)), hzp⟩, .inl hxz, rfl⟩]
  let e : I' ⊕ Bool ≃ I := ⟨Sum.elim Subtype.val (if · then ℓ else p),
    fun x ↦ if hx : x ≠ ℓ ∧ x ≠ p then .inl ⟨x, hx⟩ else .inr (decide (x = ℓ)),
    fun | .inl ⟨_, hx⟩ => by simp [hx] | .inr b => by cases b <;> simp [hℓp_ne.symm], fun x ↦ by
      by_cases hx : x ≠ ℓ ∧ x ≠ p; · simp [hx]
      · by_cases hxℓ : x = ℓ; exacts [by simp [hxℓ], by simp [show x = p by tauto, hℓp_ne.symm]]⟩
  let _ := Fintype.ofFinite I'; have hcard_V' : Nat.card I' + 2 = Nat.card I := by
    simpa [Nat.card_eq_fintype_card] using Fintype.card_congr e
  have hT'_tree : T'.IsTree := by
    have hsum_I : ∑ x : I, (D.tree.neighborSet x).ncard =
        (∑ x' : I', (D.tree.neighborSet x'.1).ncard) + 4 := by
      rw [← Fintype.sum_equiv e (fun z ↦ (D.tree.neighborSet (e z)).ncard) _ fun _ ↦ rfl,
        Fintype.sum_sum_type, Fintype.sum_bool]
      dsimp [e]; rw [SimpleGraph.mem_leafSet_iff_ncard_eq_one.mp hℓ_leaf, hp_deg3]
    have ht1 := T'.sum_degrees_eq_twice_card_edges
    have ht2 := D.tree.sum_degrees_eq_twice_card_edges
    simp only [← SimpleGraph.ncard_neighborSet, hdeg_eq] at ht1 ht2
    have := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    have hec {α : Type w} [Fintype α] (G : SimpleGraph α) [Fintype G.edgeSet] :
        Nat.card ↑G.edgeSet = G.edgeFinset.card :=
      Nat.card_eq_fintype_card.trans (Set.toFinset_card _).symm
    have := hec T'; have := hec D.tree
    exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT'_conn, by omega⟩
  have hle (g : Γ.GeomEdge) := SimpleGraph.mem_leafSet_iff_ncard_eq_one.mp (D.mem_leafSet g)
  have hleaf_ok (g : Γ.GeomEdge) : D.leafMap g ≠ ℓ ∧ D.leafMap g ≠ p :=
    ⟨fun h ↦ hℓ_nmem ⟨g, h⟩, fun h ↦ by have h1 := hle g; rw [h, hp_deg3] at h1; omega⟩
  let D' : Γ.BranchDecomposition I' :=
    ⟨T', SimpleGraph.isBinaryTree_iff.mpr
        ⟨SimpleGraph.isSubcubicTree_iff.mpr
          ⟨inferInstance, hT'_tree, fun x' ↦ by rw [hdeg_eq]; exact hsub_deg x'.1⟩,
        fun x' ↦ by rw [hdeg_eq]; exact hbin_deg x'.1⟩,
      fun g ↦ ⟨D.leafMap g, hleaf_ok g⟩,
      fun _ _ h ↦ D.injective_leafMap (congrArg Subtype.val h),
      fun g ↦ SimpleGraph.mem_leafSet_iff_ncard_eq_one.mpr (by rw [hdeg_eq]; exact hle g)⟩
  have hside_ab : D'.edgeSideEdges a' b' = D.edgeSideEdges a p := by
    ext g; simp only [BranchDecomposition.mem_edgeSideEdges_iff, SimpleGraph.mem_treeEdgeSide_iff]
    refine ⟨fun ⟨w⟩ ↦ w.reachable.map ⟨Subtype.val, fun {u1 u2} hs ↦ ?_⟩, fun hw ↦ ?_⟩
    · rw [SimpleGraph.deleteEdges_adj] at hs ⊢; rcases hs.1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨h, fun heq ↦ (Sym2.eq_iff.mp heq).elim
        (fun ⟨_, h2⟩ ↦ u2.2.2 h2) (fun ⟨h1, _⟩ ↦ u1.2.2 h1)⟩,
        (hs.2 rfl).elim, (hs.2 Sym2.eq_swap).elim]
    · have hstay (u : I) (hu : u ∈ D.tree.treeEdgeSide a p) : u ≠ ℓ ∧ u ≠ p :=
        ⟨fun h ↦ Set.disjoint_left.mp (htree.disjoint_treeEdgeSide hpa.symm) (h ▸ hu)
          (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hℓp.symm, fun heq ↦
            (Sym2.eq_iff.mp heq).elim (fun ⟨_, h2⟩ ↦ haℓ h2.symm) (fun ⟨_, h2⟩ ↦ hℓp_ne h2)⟩)),
          fun h ↦ htree.notMem_treeEdgeSide hpa.symm (h ▸ hu)⟩
      refine reachable_deleteEdges_side_bw (fun u hu ↦ (⟨u, hstay u hu⟩ : I'))
        (fun {_ _} _ _ hs ↦ ?_) hw
      rw [SimpleGraph.deleteEdges_adj] at hs ⊢; refine ⟨.inl hs.1, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [Subtype.ext_iff] at h1 h2 <;> dsimp [a', b'] at h1 h2
      exacts [hab_nadj (h1 ▸ h2 ▸ hs.1), hab_nadj (h1 ▸ h2 ▸ hs.1.symm)]
  have ha'b'_adj : D'.tree.Adj a' b' := .inr (.inl ⟨rfl, rfl⟩)
  have hwidth : D'.width ≤ D.width := by
    rw [BranchDecomposition.width_le_iff]; intro x' y' hxy'
    by_cases he : s(x', y') = s(a', b')
    · have hw : D'.edgeWidth x' y' = D'.edgeWidth a' b' := by
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, D'.edgeWidth_symm _ _]
      rw [hw, BranchDecomposition.edgeWidth_def, ← D'.compl_edgeSideEdges ha'b'_adj, hside_ab,
        D.compl_edgeSideEdges hpa.symm]; exact D.edgeWidth_le_width hpa.symm
    · have hxy : D.tree.Adj x'.1 y'.1 := by
        rcases hxy' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h, (he rfl).elim, (he Sym2.eq_swap).elim]
      have hmono {u' v' : I'} (huv : D.tree.Adj u'.1 v'.1)
          (hp_not : p ∉ D.tree.treeEdgeSide u'.1 v'.1) :
          D'.edgeSideEdges u' v' = D.edgeSideEdges u'.1 v'.1 := by
        have hp_other : p ∈ D.tree.treeEdgeSide v'.1 u'.1 := by rwa [← htree.compl_treeEdgeSide huv]
        have hbad (z : I) (hpz : D.tree.Adj p z) (hz : z ∈ D.tree.treeEdgeSide u'.1 v'.1) :
            False := Set.disjoint_left.mp (htree.disjoint_treeEdgeSide huv) hz
          (hp_other.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hpz,
            fun heq ↦ (Sym2.eq_iff.mp heq).elim
              (fun ⟨h1, _⟩ ↦ v'.2.2 h1.symm) (fun ⟨h1, _⟩ ↦ u'.2.2 h1.symm)⟩)))
        ext g
        simp only [BranchDecomposition.mem_edgeSideEdges_iff, SimpleGraph.mem_treeEdgeSide_iff]
        refine ⟨fun ⟨q⟩ ↦ ?_, fun hw ↦ ?_⟩
        · let rec hstay : ∀ {w1 w2 : I'}, (T'.deleteEdges {s(u', v')}).Walk w1 w2 →
              w1.1 ∈ D.tree.treeEdgeSide u'.1 v'.1 → w2.1 ∈ D.tree.treeEdgeSide u'.1 v'.1
            | _, _, .nil, hw1 => hw1
            | _, _, .cons hs r, hw1 => by
              rw [SimpleGraph.deleteEdges_adj] at hs
              rcases hs.1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hstay r (hw1.trans (SimpleGraph.Adj.reachable
                  (SimpleGraph.deleteEdges_adj.mpr
                    ⟨h, fun heq ↦ hs.2 ((sym2_val_eq_iff_bw _ _ _ _).mp heq)⟩)))
              exacts [(hbad a hpa hw1).elim, (hbad b hpb hw1).elim]
          exact hstay q (D.tree.self_mem_treeEdgeSide u'.1 v'.1)
        · have hok (z : I) (hz : z ∈ D.tree.treeEdgeSide u'.1 v'.1) : z ≠ ℓ ∧ z ≠ p :=
            ⟨fun h ↦ hbad ℓ hℓp.symm (h ▸ hz), fun h ↦ hp_not (h ▸ hz)⟩
          refine reachable_deleteEdges_side_bw (fun z hz ↦ (⟨z, hok z hz⟩ : I'))
            (fun {y1 y2} hy1 hy2 hs ↦ ?_) hw
          rw [SimpleGraph.deleteEdges_adj] at hs ⊢; exact ⟨.inl hs.1, fun heq ↦
            hs.2 ((sym2_val_eq_iff_bw ⟨y1, hok y1 hy1⟩ ⟨y2, hok y2 hy2⟩ u' v').mpr heq)⟩
      rcases htree.mem_treeEdgeSide_or hxy p with hp | hp
      · rw [D'.edgeWidth_symm x' y', BranchDecomposition.edgeWidth_def]
        have hs1 := hmono hxy.symm (Set.disjoint_left.mp (htree.disjoint_treeEdgeSide hxy) hp)
        have hs2 : D'.edgeSideEdges x' y' = D.edgeSideEdges x'.1 y'.1 := by
          rw [← D'.compl_edgeSideEdges hxy'.symm, hs1, D.compl_edgeSideEdges hxy.symm]
        rw [hs1, hs2]; exact D.edgeWidth_le_width hxy.symm
      · rw [BranchDecomposition.edgeWidth_def]
        have hs1 := hmono hxy (Set.disjoint_right.mp (htree.disjoint_treeEdgeSide hxy) hp)
        have hs2 : D'.edgeSideEdges y' x' = D.edgeSideEdges y'.1 x'.1 := by
          rw [← D'.compl_edgeSideEdges hxy', hs1, D.compl_edgeSideEdges hxy]
        rw [hs1, hs2]; exact D.edgeWidth_le_width hxy
  exact ⟨I', D', hcard_V' ▸ Nat.lt_add_of_pos_right (by decide), hwidth⟩

/-- **Unlabelled-leaf pruning**: every branch decomposition of a Serre graph with at least `2`
geometric edges can be pruned into a bijective branch decomposition on `Fin m` of no greater
width. -/
theorem exists_isBijective_branchDecomposition_le_width {I : Type w} (Γ : SerreGraph.{u, v})
    (hcard : 2 ≤ Nat.card Γ.GeomEdge) (D : Γ.BranchDecomposition I) :
    ∃ (m : ℕ) (D' : Γ.BranchDecomposition (Fin m)), D'.IsBijective ∧ D'.width ≤ D.width := by
  suffices h : ∀ (N : ℕ) (I : Type w) (D : Γ.BranchDecomposition I), Nat.card I = N →
      ∃ (m : ℕ) (D' : Γ.BranchDecomposition (Fin m)), D'.IsBijective ∧ D'.width ≤ D.width from
    h (Nat.card I) I D rfl
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
    intro J E hN; by_cases hbij : E.IsBijective
    · have : Finite J := E.isBinary.finite; let _ := Fintype.ofFinite J
      let iso := SimpleGraph.Iso.map (Fintype.equivFin J) E.tree
      exact ⟨_, E.mapIso iso, (E.isBijective_mapIso_iff iso).mpr hbij, (E.width_mapIso iso).le⟩
    · obtain ⟨J', E', hlt, hle⟩ := prune_step_bw Γ hcard E hbij
      obtain ⟨m, E'', hbij'', hle''⟩ := ih _ (hN ▸ hlt) J' E' rfl
      exact ⟨m, E'', hbij'', hle''.trans hle⟩

/-- Every finite Serre graph with at least `2` geometric edges admits a bijective branch
decomposition attaining its branch-width. -/
theorem exists_isBijective_branchDecomposition_of_two_le (Γ : SerreGraph.{u, v})
    [Finite Γ.GeomEdge] (hcard : 2 ≤ Nat.card Γ.GeomEdge) :
    ∃ (m : ℕ) (D : Γ.BranchDecomposition (Fin m)), D.IsBijective ∧ D.width = Γ.branchwidth := by
  obtain ⟨n, D, hDn⟩ := Γ.hasBranchwidthLe_branchwidth
  obtain ⟨m, D', hbij, hle⟩ := Γ.exists_isBijective_branchDecomposition_le_width hcard D
  exact ⟨m, D', hbij, le_antisymm (hle.trans hDn) (Γ.branchwidth_le_iff.mpr ⟨m, D', le_rfl⟩)⟩

end LeafPruning

end TauCeti.SerreGraph

namespace SimpleGraph

section SimpleBranchwidth

variable {V W : Type*}

/-- Equivalence between geometric edges of `G.toSerreGraph` and `G.edgeSet`. -/
noncomputable def toSerreGraphGeomEdgeEquiv (G : SimpleGraph V) :
    G.toSerreGraph.GeomEdge ≃ G.edgeSet where
  toFun := TauCeti.SerreGraph.GeomEdge.lift G.toSerreGraph (fun d ↦ ⟨d.edge, d.adj⟩)
    (fun d ↦ Subtype.ext d.edge_symm)
  invFun e := G.toSerreGraph.toGeomEdge ⟨Quot.out e.1, G.mem_edgeSet.mp <| by
    have h : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    exact h.symm ▸ e.2⟩
  left_inv x := by
    obtain ⟨d, rfl⟩ := G.toSerreGraph.toGeomEdge_surjective x
    rw [TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge]
    refine (G.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff).mpr ?_
    have heq : s((Quot.out d.edge).1, (Quot.out d.edge).2) = s(d.fst, d.snd) :=
      Quot.out_eq d.edge
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl (Dart.ext _ _ (Prod.ext h1.symm h2.symm))
    · exact .inr (Dart.ext _ _ (Prod.ext h2.symm h1.symm))
  right_inv e := by
    dsimp only
    refine (TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge G.toSerreGraph
      (fun d : G.Dart ↦ (⟨d.edge, d.adj⟩ : G.edgeSet))
      (fun d ↦ Subtype.ext d.edge_symm) ⟨Quot.out e.1, _⟩).trans ?_
    exact Subtype.ext (Quot.out_eq e.1)

/-- `toSerreGraphGeomEdgeEquiv` maps `toGeomEdge d` to `⟨d.edge, d.adj⟩`. -/
@[simp] theorem toSerreGraphGeomEdgeEquiv_toGeomEdge (G : SimpleGraph V) (d : G.Dart) :
    G.toSerreGraphGeomEdgeEquiv (G.toSerreGraph.toGeomEdge d) = ⟨d.edge, d.adj⟩ :=
  TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ _

private lemma finite_toSerreGraph_geomEdge [Finite V] (G : SimpleGraph V) :
    Finite G.toSerreGraph.GeomEdge :=
  Finite.of_equiv G.edgeSet G.toSerreGraphGeomEdgeEquiv.symm

/-- `G : SimpleGraph V` *has branch-width at most `k`* if `G.toSerreGraph` does. -/
def HasBranchwidthLe (G : SimpleGraph V) (k : ℕ) : Prop := G.toSerreGraph.HasBranchwidthLe k

/-- Definitional unfolding of `SimpleGraph.HasBranchwidthLe`. -/
lemma hasBranchwidthLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasBranchwidthLe k = G.toSerreGraph.HasBranchwidthLe k := (rfl)

/-- Equivalence unfolding `SimpleGraph.HasBranchwidthLe`. -/
@[simp, grind =] theorem hasBranchwidthLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasBranchwidthLe k ↔ G.toSerreGraph.HasBranchwidthLe k := Iff.rfl

/-- Width monotonicity of `SimpleGraph.HasBranchwidthLe`. -/
theorem HasBranchwidthLe.mono {G : SimpleGraph V} {k l : ℕ} (h : G.HasBranchwidthLe k)
    (hkl : k ≤ l) : G.HasBranchwidthLe l := TauCeti.SerreGraph.HasBranchwidthLe.mono h hkl

private lemma hasBranchwidthLe_of_inj_dart {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (fV : V → W) (hfV : Function.Injective fV)
    (hmap : ∀ ⦃u v : V⦄, G₁.Adj u v → G₂.Adj (fV u) (fV v)) {k : ℕ}
    (hG₂ : G₂.HasBranchwidthLe k) : G₁.HasBranchwidthLe k := by
  classical
  rcases hG₂ with ⟨n, D, hDw⟩
  let mapDart : G₁.toSerreGraph.E → G₂.toSerreGraph.E :=
    fun d ↦ ⟨(fV d.fst, fV d.snd), hmap d.adj⟩
  let mapE : G₁.toSerreGraph.GeomEdge → G₂.toSerreGraph.GeomEdge :=
    TauCeti.SerreGraph.GeomEdge.lift G₁.toSerreGraph
      (fun d ↦ G₂.toSerreGraph.toGeomEdge (mapDart d))
      fun d ↦ by
        have h1 : G₁.toSerreGraph.rev d = d.symm := SimpleGraph.toSerreGraph_rev G₁ d
        have h2 : G₂.toSerreGraph.rev (mapDart d) = (mapDart d).symm :=
          SimpleGraph.toSerreGraph_rev G₂ (mapDart d)
        rw [h1, show mapDart d.symm = (mapDart d).symm from rfl, ← h2,
          G₂.toSerreGraph.toGeomEdge_rev]
  have hmapE_inj : Function.Injective mapE := by
    intro e₁ e₂ he
    obtain ⟨d₁, rfl⟩ := G₁.toSerreGraph.toGeomEdge_surjective e₁
    obtain ⟨d₂, rfl⟩ := G₁.toSerreGraph.toGeomEdge_surjective e₂
    dsimp [mapE] at he
    rw [TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge,
      TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge,
      G₂.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff] at he
    rw [G₁.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff]
    rcases he with h | h
    · have hp := congrArg Dart.toProd h
      exact .inl (Dart.ext _ _ (Prod.ext (hfV (congrArg Prod.fst hp))
        (hfV (congrArg Prod.snd hp))))
    · have hp := congrArg Dart.toProd h
      exact .inr (Dart.ext _ _ (Prod.ext (hfV (congrArg Prod.fst hp))
        (hfV (congrArg Prod.snd hp))))
  let D₁ : G₁.toSerreGraph.BranchDecomposition (Fin n) :=
    ⟨D.tree, D.isBinary, D.leafMap ∘ mapE, D.injective_leafMap.comp hmapE_inj,
      fun e ↦ D.mem_leafSet (mapE e)⟩
  refine ⟨n, D₁, (D₁.width_le_iff.mpr fun s t hadj ↦ ?_).trans hDw⟩
  have hsub (a b : Fin n) :
      fV '' G₁.toSerreGraph.branchSideEndpoints (D₁.edgeSideEdges a b) ⊆
        G₂.toSerreGraph.branchSideEndpoints (D.edgeSideEdges a b) := by
    rintro w ⟨v, hv, rfl⟩
    obtain ⟨e, he, hve⟩ := (G₁.toSerreGraph.mem_branchSideEndpoints_iff).mp hv
    obtain ⟨d, rfl, hdv⟩ := (G₁.toSerreGraph.mem_edgeEndpoints_iff).mp hve
    refine (G₂.toSerreGraph.mem_branchSideEndpoints_iff).mpr
      ⟨mapE (G₁.toSerreGraph.toGeomEdge d), he, ?_⟩
    dsimp [mapE]; rw [TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge]
    exact (G₂.toSerreGraph.mem_edgeEndpoints_iff).mpr ⟨mapDart d, rfl, congrArg fV hdv⟩
  have hle : G₁.toSerreGraph.branchBoundaryCard (D₁.edgeSideEdges s t) (D₁.edgeSideEdges t s) ≤
      G₂.toSerreGraph.branchBoundaryCard (D.edgeSideEdges s t) (D.edgeSideEdges t s) := by
    rw [TauCeti.SerreGraph.branchBoundaryCard_eq_ncard,
      TauCeti.SerreGraph.branchBoundaryCard_eq_ncard]
    let S₁ := G₁.toSerreGraph.branchSideEndpoints (D₁.edgeSideEdges s t) ∩
      G₁.toSerreGraph.branchSideEndpoints (D₁.edgeSideEdges t s)
    have hfin₂ : (G₂.toSerreGraph.branchSideEndpoints (D.edgeSideEdges s t) ∩
        G₂.toSerreGraph.branchSideEndpoints (D.edgeSideEdges t s)).Finite := by
      have : Finite G₂.toSerreGraph.GeomEdge := D.isBinary.finite |> fun _ ↦
        Finite.of_injective D.leafMap D.injective_leafMap
      exact (G₂.toSerreGraph.branchSideEndpoints_finite (Set.toFinite _)).inter_of_left _
    rw [← Set.ncard_image_of_injective S₁ hfV]
    refine Set.ncard_le_ncard ?_ hfin₂
    rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
    exact ⟨hsub s t ⟨v, hv1, rfl⟩, hsub t s ⟨v, hv2, rfl⟩⟩
  exact hle.trans (D.edgeWidth_le_width hadj)

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasBranchwidthLe`. -/
theorem HasBranchwidthLe.anti {G₁ G₂ : SimpleGraph V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.HasBranchwidthLe k) : G₁.HasBranchwidthLe k :=
  hasBranchwidthLe_of_inj_dart id Function.injective_id (fun _ _ ha ↦ hle ha) h

private lemma Iso.hasBranchwidthLe_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : G.HasBranchwidthLe k) : H.HasBranchwidthLe k :=
  hasBranchwidthLe_of_inj_dart e.symm e.symm.injective (fun _ _ ha ↦ e.symm.map_adj_iff.mpr ha) h

/-- Graph isomorphism invariance of `SimpleGraph.HasBranchwidthLe`. -/
theorem Iso.hasBranchwidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasBranchwidthLe k ↔ H.HasBranchwidthLe k :=
  ⟨e.hasBranchwidthLe_imp, e.symm.hasBranchwidthLe_imp⟩

/-- The *branch-width* `G.branchwidth` of a finite simple graph `G`. -/
@[nolint unusedArguments] noncomputable def branchwidth [Finite V] (G : SimpleGraph V) : ℕ :=
  G.toSerreGraph.branchwidth

/-- Definitional unfolding of `SimpleGraph.branchwidth`. -/
@[nolint unusedArguments] lemma branchwidth_def [Finite V] (G : SimpleGraph V) :
    G.branchwidth = G.toSerreGraph.branchwidth := (rfl)

/-- Every finite simple graph `G` achieves `G.HasBranchwidthLe G.branchwidth`. -/
theorem hasBranchwidthLe_branchwidth [Finite V] (G : SimpleGraph V) :
    G.HasBranchwidthLe G.branchwidth := by
  have : Finite G.toSerreGraph.GeomEdge := G.finite_toSerreGraph_geomEdge
  exact G.toSerreGraph.hasBranchwidthLe_branchwidth

/-- On a finite vertex type, `G.branchwidth ≤ k` if and only if `G.HasBranchwidthLe k`. -/
@[simp, grind =] theorem branchwidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.branchwidth ≤ k ↔ G.HasBranchwidthLe k := by
  have : Finite G.toSerreGraph.GeomEdge := G.finite_toSerreGraph_geomEdge
  exact G.toSerreGraph.branchwidth_le_iff

/-- Spanning-subgraph monotonicity: if `G₁ ≤ G₂`, then `G₁.branchwidth ≤ G₂.branchwidth`. -/
theorem branchwidth_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.branchwidth ≤ G₂.branchwidth :=
  branchwidth_le_iff.mpr (G₂.hasBranchwidthLe_branchwidth.anti hle)

/-- Graph isomorphism invariance of `SimpleGraph.branchwidth`. -/
theorem Iso.branchwidth_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.branchwidth = H.branchwidth :=
  le_antisymm (branchwidth_le_iff.mpr (e.hasBranchwidthLe_iff.mpr H.hasBranchwidthLe_branchwidth))
    (branchwidth_le_iff.mpr (e.hasBranchwidthLe_iff.mp G.hasBranchwidthLe_branchwidth))

/-- The edgeless graph `⊥` on any finite vertex type has branch-width `0`. -/
@[simp] theorem branchwidth_bot [Finite V] : (⊥ : SimpleGraph V).branchwidth = 0 := by
  have : Finite (⊥ : SimpleGraph V).toSerreGraph.GeomEdge :=
    (⊥ : SimpleGraph V).finite_toSerreGraph_geomEdge
  have : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
  have : IsEmpty (⊥ : SimpleGraph V).toSerreGraph.GeomEdge :=
    (⊥ : SimpleGraph V).toSerreGraphGeomEdgeEquiv.isEmpty
  exact TauCeti.SerreGraph.branchwidth_eq_zero_of_card_geomEdge_le_one _
    (by rw [Nat.card_eq_zero.mpr (.inl inferInstance)]; omega)

/-- The complete graph $K_2$ (`completeGraph (Fin 2)`) has branch-width `0`. -/
theorem branchwidth_completeGraph_fin_two : (completeGraph (Fin 2)).branchwidth = 0 := by
  have : Finite (completeGraph (Fin 2)).toSerreGraph.GeomEdge :=
    (completeGraph (Fin 2)).finite_toSerreGraph_geomEdge
  refine TauCeti.SerreGraph.branchwidth_eq_zero_of_card_geomEdge_le_one _ ?_
  classical
  rw [Nat.card_congr (completeGraph (Fin 2)).toSerreGraphGeomEdgeEquiv, Nat.card_eq_fintype_card,
    ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  decide

/-- The complete graph $K_3$ (`completeGraph (Fin 3)`) has branch-width `2`. -/
theorem branchwidth_completeGraph_fin_three : (completeGraph (Fin 3)).branchwidth = 2 := by
  classical
  let G := completeGraph (Fin 3); let Γ := G.toSerreGraph
  have : Finite Γ.GeomEdge := G.finite_toSerreGraph_geomEdge
  let _ := Fintype.ofFinite Γ.GeomEdge
  have hcardG : Fintype.card Γ.GeomEdge = 3 := by
    rw [Fintype.card_congr G.toSerreGraphGeomEdgeEquiv, ← edgeFinset_card,
      card_edgeFinset_top_eq_card_choose_two]; decide
  have hlo : 2 ≤ G.branchwidth := by
    let d01 : G.Dart := ⟨(0, 1), by decide⟩
    let d02 : G.Dart := ⟨(0, 2), by decide⟩
    let d12 : G.Dart := ⟨(1, 2), by decide⟩
    let e01 := Γ.toGeomEdge d01
    have h01 : e01 ≠ Γ.toGeomEdge d02 := fun h ↦ by
      rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp h with h | h <;>
        have h' := congrArg Dart.toProd h <;> simp [d01, d02, Γ] at h'
    have h12 : e01 ≠ Γ.toGeomEdge d12 := fun h ↦ by
      rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp h with h | h <;>
        have h' := congrArg Dart.toProd h <;> simp [d01, d12, Γ] at h'
    have hsub : ({0, 1} : Set (Fin 3)) ⊆
        Γ.branchSideEndpoints {e01} ∩ Γ.branchSideEndpoints {e01}ᶜ := by
      rintro v (rfl | rfl)
      · exact ⟨by rw [Γ.branchSideEndpoints_singleton]; exact Γ.src_mem_edgeEndpoints d01,
          (Γ.mem_branchSideEndpoints_iff).mpr ⟨Γ.toGeomEdge d02, h01.symm,
            Γ.src_mem_edgeEndpoints d02⟩⟩
      · exact ⟨by rw [Γ.branchSideEndpoints_singleton]; exact Γ.tgt_mem_edgeEndpoints d01,
          (Γ.mem_branchSideEndpoints_iff).mpr ⟨Γ.toGeomEdge d12, h12.symm,
            Γ.src_mem_edgeEndpoints d12⟩⟩
    have h2 : 2 ≤ Γ.branchBoundaryCard {e01} {e01}ᶜ := by
      rw [TauCeti.SerreGraph.branchBoundaryCard_eq_ncard,
        ← Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact h2.trans (Γ.branchBoundaryCard_singleton_le_branchwidth e01)
  have hhi : G.branchwidth ≤ 2 := by
    let T := starGraph (0 : Fin 4)
    have hT_tree : T.IsTree := (isCaterpillar_starGraph (0 : Fin 4)).isTree
    have hdeg0 : (T.neighborSet 0).ncard = 3 := by
      rw [show T.neighborSet 0 = {1, 2, 3} from by ext x; fin_cases x <;> decide,
        Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    have hdegi : ∀ i : Fin 4, i ≠ 0 → (T.neighborSet i).ncard = 1 := fun i hi ↦ by
      rw [show T.neighborSet i = {0} from Set.ext fun x ↦ by
        simp only [mem_neighborSet, starGraph_adj, Set.mem_singleton_iff, T]
        exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ (hi h1).elim) id, fun h ↦ ⟨h ▸ hi, .inr h⟩⟩,
        Set.ncard_singleton]
    have hT_bin : T.IsBinaryTree := isBinaryTree_iff.mpr
      ⟨isSubcubicTree_iff.mpr ⟨inferInstance, hT_tree, fun x ↦ by
        rcases eq_or_ne x 0 with rfl | hx; exacts [by omega, by have := hdegi x hx; omega]⟩,
      fun x ↦ by rcases eq_or_ne x 0 with rfl | hx; exacts [.inr hdeg0, .inl (hdegi x hx)]⟩
    let eqG : Γ.GeomEdge ≃ Fin 3 := Fintype.equivFinOfCardEq hcardG
    let D : Γ.BranchDecomposition (Fin 4) :=
      ⟨T, hT_bin, Fin.succ ∘ eqG, (Fin.succ_injective 3).comp eqG.injective, fun e ↦
        mem_leafSet_iff_ncard_eq_one.mpr (hdegi _ (Fin.succ_ne_zero _))⟩
    refine branchwidth_le_iff.mpr ⟨4, D, D.width_le_iff.mpr fun s t hadj ↦ ?_⟩
    have hside_le (i : Fin 4) (hi : i ≠ 0) (u : Fin 4) (hsu : T.Adj i u) : D.edgeWidth i u ≤ 2 := by
      have hu0 : u = 0 := hsu.2.resolve_left hi; subst hu0
      have he_le : ∀ e : Γ.GeomEdge, (Γ.edgeEndpoints e).ncard ≤ 2 := fun e ↦ by
        obtain ⟨d, rfl⟩ := Γ.toGeomEdge_surjective e
        rw [Γ.edgeEndpoints_toGeomEdge]; exact (Set.ncard_insert_le _ _).trans (by simp)
      have hss : (D.edgeSideEdges i 0).Subsingleton := fun e₁ he₁ e₂ he₂ ↦ by
        have hin (e : Γ.GeomEdge) (he : e ∈ D.edgeSideEdges i 0) : D.leafMap e = i := by
          have hmem : D.leafMap e ∈ T.treeEdgeSide i 0 := he
          have he0 : T.neighborSet i \ {0} = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
            hz.2 ((mem_leafSet_iff.mp (mem_leafSet_iff_ncard_eq_one.mpr
              (hdegi i hi))).eq_of_adj hz.1 hsu)
          rw [hT_tree.treeEdgeSide_eq_singleton_union_biUnion hsu, he0] at hmem; simpa using hmem
        exact D.injective_leafMap ((hin e₁ he₁).trans (hin e₂ he₂).symm)
      rw [TauCeti.SerreGraph.BranchDecomposition.edgeWidth_def]
      refine (Γ.branchBoundaryCard_le_ncard_left (Set.toFinite _) _).trans ?_
      rcases hss.eq_empty_or_singleton with hem | ⟨e, heq⟩
      · simp [hem]
      · rw [heq, Γ.branchSideEndpoints_singleton]; exact he_le e
    rcases eq_or_ne s 0 with rfl | hs
    · rw [D.edgeWidth_symm]; exact hside_le t (T.ne_of_adj hadj).symm 0 hadj.symm
    · exact hside_le s hs t hadj
  exact le_antisymm hhi hlo

/-- On $K_3$ (`completeGraph (Fin 3)`), branch-width equals treewidth (`2`), so `bw < tw` fails in
general. -/
theorem not_branchwidth_lt_treewidth_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3)).branchwidth < (completeGraph (Fin 3)).treewidth := by
  rw [branchwidth_completeGraph_fin_three, treewidth_completeGraph_fin]; decide

section RobertsonSeymourUpperBound

private lemma branchwidth_le_of_isSubcubicTree_layout {Γ : TauCeti.SerreGraph.{u, v}}
    {I : Type*} {S : SimpleGraph I} (hS : S.IsSubcubicTree)
    (hnt : Nontrivial I) (φ : Γ.GeomEdge → I) (hinj : Function.Injective φ)
    (hleaf : ∀ e : Γ.GeomEdge, φ e ∈ S.leafSet) {k : ℕ}
    (hcut : ∀ ⦃s t : I⦄, S.Adj s t →
      Γ.branchBoundaryCard (φ ⁻¹' S.treeEdgeSide s t) (φ ⁻¹' S.treeEdgeSide t s) ≤ k) :
    Γ.HasBranchwidthLe k := by
  classical
  have ⟨hS_fin, hS_tree, hS_deg⟩ := isSubcubicTree_iff.mp hS
  let Deg2 := {x : I // (S.neighborSet x).ncard = 2}
  let J := I ⊕ Deg2
  let B : SimpleGraph J :=
    { Adj
        | .inl x, .inl y => S.Adj x y
        | .inl x, .inr y | .inr y, .inl x => x = y.1
        | .inr _, .inr _ => False
      symm := ⟨fun x y h ↦ by
        rcases x with x | x <;> rcases y with y | y; exacts [h.symm, h, h, h]⟩
      loopless := ⟨fun x h ↦ by rcases x with x | x; exacts [S.loopless.irrefl x h, h]⟩ }
  have hnb_inr (y : Deg2) : B.neighborSet (.inr y) = {.inl y.1} := by
    ext z; rcases z with x | z
    · simp only [mem_neighborSet, Set.mem_singleton_iff, B]
      exact Sum.inl_injective.eq_iff.symm
    · simp only [mem_neighborSet, Set.mem_singleton_iff, reduceCtorEq, B]
  have hnb_inl (x : I) : B.neighborSet (.inl x) =
      (Sum.inl '' S.neighborSet x) ∪ {z : J | ∃ hx : (S.neighborSet x).ncard = 2,
        z = .inr ⟨x, hx⟩} := by
    ext z; rcases z with y | ⟨y, hy⟩
    · exact ⟨fun h ↦ .inl ⟨y, h, rfl⟩,
        by rintro (⟨w, hw, h⟩ | ⟨_, h⟩); exacts [(Sum.inl.inj h) ▸ hw, by cases h]⟩
    · refine ⟨fun h ↦ .inr ⟨by cases h; exact hy, by cases h; rfl⟩, ?_⟩
      rintro (⟨_, _, h⟩ | ⟨_, h⟩); · cases h
      exact (congrArg Subtype.val (Sum.inr.inj h)).symm
  have hdeg_inl (x : I) :
      (B.neighborSet (.inl x)).ncard = 1 ∨ (B.neighborSet (.inl x)).ncard = 3 := by
    rw [hnb_inl x]
    by_cases hx : (S.neighborSet x).ncard = 2
    · have hsing : {z : J | ∃ hx' : (S.neighborSet x).ncard = 2, z = .inr ⟨x, hx'⟩} =
          {.inr ⟨x, hx⟩} := by ext z; simp [hx]
      rw [hsing, Set.union_singleton, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_image_of_injective _ Sum.inl_injective, hx]; right; rfl
    · have hemp : {z : J | ∃ hx' : (S.neighborSet x).ncard = 2, z = .inr ⟨x, hx'⟩} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨hx', _⟩ ↦ hx hx'
      rw [hemp, Set.union_empty, Set.ncard_image_of_injective _ Sum.inl_injective]
      obtain ⟨y, hy⟩ := hS_tree.connected.preconnected.exists_adj_of_nontrivial x
      have hpos : 0 < (S.neighborSet x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hy⟩
      have hle3 := hS_deg x; omega
  have hB_conn : B.Connected := by
    obtain ⟨x₀⟩ := hnt.to_nonempty
    have hto : ∀ z : J, B.Reachable (.inl x₀) z
      | .inl x => (hS_tree.connected x₀ x).map ⟨Sum.inl, fun h ↦ h⟩
      | .inr y => ((hS_tree.connected x₀ y.1).map ⟨Sum.inl, fun h ↦ h⟩).trans
          (Adj.reachable (rfl : B.Adj (.inl y.1) (.inr y)))
    exact (connected_iff _).mpr ⟨fun a b ↦ (hto a).symm.trans (hto b), ⟨.inl x₀⟩⟩
  let proj : J → I := Sum.elim id Subtype.val
  have hproj {a b : I} : ∀ {c d : J}, (B.deleteEdges {s(.inl a, .inl b)}).Walk c d →
      (S.deleteEdges {s(a, b)}).Reachable (proj c) (proj d) := by
    intro c d w; induction w with
    | nil => exact .refl _
    | @cons c mid _ hstep _ ih =>
      obtain ⟨hcd, hne⟩ := deleteEdges_adj.mp hstep
      refine Reachable.trans ?_ ih
      rcases c with c | c <;> rcases mid with d | d
      · exact Adj.reachable (deleteEdges_adj.mpr ⟨hcd, fun he ↦ hne (by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap])⟩)
      · have : c = d.1 := hcd; simp [proj, this]
      · have : d = c.1 := hcd; simp [proj, this]
      · exact hcd.elim
  have hB_acyc : B.IsAcyclic := by
    rw [isAcyclic_iff_forall_adj_isBridge]; intro a b hab; rw [isBridge_iff]; rintro ⟨w⟩
    rcases a with u | y <;> rcases b with v | z
    · exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hS_tree.isAcyclic hab))
        (hproj w)
    · refine not_reachable_of_neighborSet_right_eq_empty (B.ne_of_adj hab) ?_ ⟨w⟩
      ext q; simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]; intro hq
      have hql : q = .inl z.1 := by simpa using (hnb_inr z).subset hq
      subst hql; have : u = z.1 := hab; subst this; exact Sym2.eq_swap
    · refine not_reachable_of_neighborSet_left_eq_empty (B.ne_of_adj hab) ?_ ⟨w⟩
      ext q; simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]; intro hq
      have hql : q = .inl y.1 := by simpa using (hnb_inr y).subset hq
      subst hql; have : v = y.1 := hab; subst this; rfl
    · exact hab.elim
  have hB_bin : B.IsBinaryTree := by
    have hdeg : ∀ z : J, (B.neighborSet z).ncard = 1 ∨ (B.neighborSet z).ncard = 3
      | .inl x => hdeg_inl x
      | .inr y => .inl (by rw [hnb_inr y, Set.ncard_singleton])
    exact isBinaryTree_iff.mpr ⟨isSubcubicTree_iff.mpr
      ⟨inferInstance, ⟨hB_conn, hB_acyc⟩, fun z ↦ by rcases hdeg z with h | h <;> omega⟩, hdeg⟩
  let D : Γ.BranchDecomposition J :=
    ⟨B, hB_bin, Sum.inl ∘ φ, Sum.inl_injective.comp hinj, fun e ↦ by
      refine mem_leafSet_iff_ncard_eq_one.mpr ?_
      have h1 : (S.neighborSet (φ e)).ncard = 1 := mem_leafSet_iff_ncard_eq_one.mp (hleaf e)
      dsimp; rw [hnb_inl (φ e)]
      have hemp : {z : J | ∃ hx' : (S.neighborSet (φ e)).ncard = 2,
          z = .inr ⟨φ e, hx'⟩} = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨hx', _⟩ ↦ by omega
      rw [hemp, Set.union_empty, Set.ncard_image_of_injective _ Sum.inl_injective, h1]⟩
  refine TauCeti.SerreGraph.HasBranchwidthLe.of_finite D (D.width_le_iff.mpr fun s t hadj ↦ ?_)
  have hinr_empty (u : I) (y : Deg2) (hyu : B.Adj (.inr y) (.inl u)) :
      D.edgeSideEdges (.inr y) (.inl u) = ∅ := by
    have he : B.neighborSet (.inr y) \ {.inl u} = ∅ := Set.eq_empty_of_forall_notMem
      fun w ⟨hw, hwu⟩ ↦ hwu (by rw [hnb_inr y] at hw; have : u = y.1 := hyu; rwa [this])
    ext e; simp only [TauCeti.SerreGraph.BranchDecomposition.mem_edgeSideEdges_iff,
      Function.comp_apply, Set.mem_empty_iff_false, iff_false, D]
    rw [hB_bin.isTree.treeEdgeSide_eq_singleton_union_biUnion hyu, he]; simp
  rcases s with u | y <;> rcases t with v | z
  · have huv : S.Adj u v := hadj
    have hside (a b : I) (hab : S.Adj a b) :
        D.edgeSideEdges (.inl a) (.inl b) = φ ⁻¹' S.treeEdgeSide a b := by
      ext e; simp only [TauCeti.SerreGraph.BranchDecomposition.mem_edgeSideEdges_iff,
        Function.comp_apply, mem_treeEdgeSide_iff, D]
      refine ⟨fun ⟨w⟩ ↦ hproj w, fun hw ↦ hw.map ⟨Sum.inl, fun {x y} hxy ↦ ?_⟩⟩
      obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hxy
      exact deleteEdges_adj.mpr ⟨h1, fun he ↦ h2 (by
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at he ⊢
        rcases he with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
          [exact .inl ⟨Sum.inl.inj h, Sum.inl.inj h'⟩;
            exact .inr ⟨Sum.inl.inj h, Sum.inl.inj h'⟩])⟩
    rw [TauCeti.SerreGraph.BranchDecomposition.edgeWidth_def, hside u v huv, hside v u huv.symm]
    exact hcut huv
  · rw [D.edgeWidth_symm, TauCeti.SerreGraph.BranchDecomposition.edgeWidth_def,
      hinr_empty u z hadj.symm]; simp
  · rw [TauCeti.SerreGraph.BranchDecomposition.edgeWidth_def, hinr_empty v y hadj]; simp
  · exact hadj.elim

private lemma exists_dir_of_isTree {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t t' : I} (hne : t' ≠ t) : ∃ u : I, T.Adj t u ∧ t' ∈ T.treeEdgeSide u t := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath t t'
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ htu q =>
    refine ⟨u, htu, ?_⟩
    have ht_not : t ∉ q.support := ((Walk.cons_isPath_iff htu q).mp hp).2
    rw [mem_treeEdgeSide_iff, Sym2.eq_swap]
    exact reachable_deleteEdges_iff_exists_walk.mpr
      ⟨q, fun hmem ↦ ht_not (q.fst_mem_support_of_mem_edges hmem)⟩

private lemma dir_unique_of_isTree {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t t' u₁ u₂ : I} (h₁ : T.Adj t u₁) (h₂ : T.Adj t u₂)
    (ht₁ : t' ∈ T.treeEdgeSide u₁ t) (ht₂ : t' ∈ T.treeEdgeSide u₂ t) : u₁ = u₂ := by
  by_contra hne
  have hsub := hT.treeEdgeSide_subset_of_adj h₂.symm (Ne.symm hne)
  exact Set.disjoint_left.mp (hT.disjoint_treeEdgeSide h₁.symm) ht₁ (hsub ht₂)

private lemma mem_treeEdgeSide_of_adj_ne {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t u t₁ t₂ : I} (htu : T.Adj t u) (ht₁ : t₁ ∈ T.treeEdgeSide u t)
    (h12 : T.Adj t₁ t₂) (ht₂ : t₂ ≠ t) : t₂ ∈ T.treeEdgeSide u t := by
  have ht₁_ne : t₁ ≠ t := fun h ↦ hT.notMem_treeEdgeSide htu.symm (h ▸ ht₁)
  have hne_edge : s(t₁, t₂) ≠ s(u, t) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exacts [ht₂ h2, ht₁_ne h1]
  exact ht₁.trans (Adj.reachable (deleteEdges_adj.mpr ⟨h12, hne_edge⟩))

/-- **Robertson--Seymour GM X (5.1)**: for every finite simple graph `G`,
`G.branchwidth ≤ G.treewidth + 1`. -/
theorem branchwidth_le_treewidth_add_one [Finite V] (G : SimpleGraph V) :
    G.branchwidth ≤ G.treewidth + 1 := by
  classical
  let Γ := G.toSerreGraph; have : Finite Γ.GeomEdge := G.finite_toSerreGraph_geomEdge
  let _ := Fintype.ofFinite Γ.GeomEdge
  by_cases hle1 : Nat.card Γ.GeomEdge ≤ 1
  · rw [G.branchwidth_def, Γ.branchwidth_eq_zero_of_card_geomEdge_le_one hle1]; omega
  have h2 : 2 ≤ Nat.card Γ.GeomEdge := by omega
  obtain ⟨n, T, X, hTD, hbags⟩ := G.hasTreewidthLe_treewidth
  have hT := hTD.isTree; obtain ⟨t₀⟩ := hT.connected.nonempty
  have hbag_ex : ∀ e : Γ.GeomEdge, ∃ t : Fin n, Γ.edgeEndpoints e ⊆ X t := fun e ↦ by
    obtain ⟨d, rfl⟩ := Γ.toGeomEdge_surjective e
    obtain ⟨t, ht1, ht2⟩ := hTD.exists_bag_of_adj d.adj
    refine ⟨t, fun v hv ↦ ?_⟩; rw [Γ.edgeEndpoints_toGeomEdge] at hv
    rcases hv with rfl | rfl <;> assumption
  let bagOf : Γ.GeomEdge → Fin n := fun e ↦ (hbag_ex e).choose
  have hbag_sub (e : Γ.GeomEdge) : Γ.edgeEndpoints e ⊆ X (bagOf e) := (hbag_ex e).choose_spec
  let Port (t : Fin n) := {u : Fin n // T.Adj t u} ⊕ {e : Γ.GeomEdge // bagOf e = t}
  let m (t : Fin n) : ℕ := Fintype.card (Port t)
  let eqv (t : Fin n) : Port t ≃ Fin (m t) := Fintype.equivFin (Port t)
  have hm (t : Fin n) : 1 ≤ m t := by
    by_cases hnb : ∃ u : Fin n, T.Adj t u
    · obtain ⟨u, hu⟩ := hnb; exact Fintype.card_pos_iff.mpr ⟨.inl ⟨u, hu⟩⟩
    · have huniq : ∀ t' : Fin n, t' = t := fun t' ↦ by
        obtain ⟨p⟩ := hT.connected t t'
        cases p with | nil => rfl | @cons _ u _ htu _ => exact (hnb ⟨u, htu⟩).elim
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp
        (by rw [← Nat.card_eq_fintype_card]; omega : 0 < Fintype.card Γ.GeomEdge)
      exact Fintype.card_pos_iff.mpr ⟨.inr ⟨e, huniq (bagOf e)⟩⟩
  let SV := (Σ t : Fin n, Fin (m t)) ⊕ Γ.GeomEdge
  let S : SimpleGraph SV :=
    { Adj
        | .inl ⟨t₁, i₁⟩, .inl ⟨t₂, i₂⟩ =>
            (t₁ = t₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)) ∨
              (∃ h : T.Adj t₁ t₂, i₁ = eqv t₁ (.inl ⟨t₂, h⟩) ∧ i₂ = eqv t₂ (.inl ⟨t₁, h.symm⟩))
        | .inl ⟨t, i⟩, .inr e => ∃ h : bagOf e = t, i = eqv t (.inr ⟨e, h⟩)
        | .inr e, .inl ⟨t, i⟩ => ∃ h : bagOf e = t, i = eqv t (.inr ⟨e, h⟩)
        | .inr _, .inr _ => False
      symm := ⟨fun x y h ↦ by
        rcases x with ⟨t₁, i₁⟩ | e₁ <;> rcases y with ⟨t₂, i₂⟩ | e₂
        · rcases h with ⟨rfl, h12⟩ | ⟨htu, h1, h2⟩
          exacts [.inl ⟨rfl, h12.symm⟩, .inr ⟨htu.symm, h2, h1⟩]
        exacts [h, h, h]⟩
      loopless := ⟨fun x h ↦ by
        rcases x with ⟨t, i⟩ | e
        · rcases h with ⟨_, h12⟩ | ⟨htu, _⟩; exacts [by omega, T.loopless.irrefl t htu]
        · exact h⟩ }
  have hS_conn : S.Connected := by
    have hspine : ∀ (t : Fin n) (k : ℕ) (hk : k < m t),
        S.Reachable (.inl ⟨t, ⟨0, hm t⟩⟩) (.inl ⟨t, ⟨k, hk⟩⟩) := by
      intro t k hk; induction k with
      | zero => exact .refl _
      | succ k ih => exact (ih (by omega)).trans (Adj.reachable (.inl ⟨rfl, .inl rfl⟩))
    have hcluster : ∀ t : Fin n,
        S.Reachable (.inl ⟨t₀, ⟨0, hm t₀⟩⟩) (.inl ⟨t, ⟨0, hm t⟩⟩) := fun t ↦ by
      obtain ⟨w⟩ := hT.connected t₀ t; induction w with
      | nil => exact .refl _
      | @cons a b _ hab _ ih =>
        refine Reachable.trans ?_ ih
        have h1 := hspine a _ (eqv a (.inl ⟨b, hab⟩)).isLt
        have h2 : S.Adj (.inl ⟨a, eqv a (.inl ⟨b, hab⟩)⟩)
            (.inl ⟨b, eqv b (.inl ⟨a, hab.symm⟩)⟩) := .inr ⟨hab, rfl, rfl⟩
        exact h1.trans (h2.reachable.trans (hspine b _ (eqv b (.inl ⟨a, hab.symm⟩)).isLt).symm)
    have hall : ∀ z : SV, S.Reachable (.inl ⟨t₀, ⟨0, hm t₀⟩⟩) z
      | .inl ⟨t, i⟩ => (hcluster t).trans (hspine t i.1 i.isLt)
      | .inr e => ((hcluster (bagOf e)).trans (hspine (bagOf e) _ _)).trans
          (Adj.reachable ⟨rfl, rfl⟩)
    exact (connected_iff _).mpr ⟨fun a b ↦ (hall a).symm.trans (hall b), ⟨.inl ⟨t₀, ⟨0, hm t₀⟩⟩⟩⟩
  have hnb_inr (e : Γ.GeomEdge) :
      S.neighborSet (.inr e) = {.inl ⟨bagOf e, eqv (bagOf e) (.inr ⟨e, rfl⟩)⟩} := by
    ext z; rcases z with ⟨t, i⟩ | e'
    · simp only [mem_neighborSet, Set.mem_singleton_iff, S]
      exact ⟨fun ⟨h, hi⟩ ↦ by cases h; cases hi; rfl, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩
    · simp only [mem_neighborSet, Set.mem_singleton_iff, reduceCtorEq, S]
  have hdeg_inl (t : Fin n) (i : Fin (m t)) : (S.neighborSet (.inl ⟨t, i⟩)).ncard ≤ 3 := by
    let extra : Set SV := match (eqv t).symm i with
      | .inl ⟨u, htu⟩ => {.inl ⟨u, eqv u (.inl ⟨t, htu.symm⟩)⟩}
      | .inr ⟨e, _⟩ => {.inr e}
    let prev : Set SV := {x | ∃ (hi : 0 < i.1), x = .inl ⟨t, ⟨i.1 - 1, by omega⟩⟩}
    let next : Set SV := {x | ∃ (hi : i.1 + 1 < m t), x = .inl ⟨t, ⟨i.1 + 1, hi⟩⟩}
    have hsub : S.neighborSet (.inl ⟨t, i⟩) ⊆ extra ∪ prev ∪ next := by
      intro y hy; rcases y with ⟨t', j⟩ | e
      · rcases hy with ⟨rfl, h12⟩ | ⟨htu, hi, hj⟩
        · rcases h12 with h12 | h12
          · exact .inr ⟨j.isLt.trans_le' (by omega), congrArg Sum.inl (Sigma.ext rfl (by
              simp only [heq_eq_eq]; exact Fin.ext h12.symm))⟩
          · exact .inl (.inr ⟨by omega, congrArg Sum.inl (Sigma.ext rfl (by
              simp only [heq_eq_eq]; exact Fin.ext (by dsimp; omega)))⟩)
        · have heq : (eqv t).symm i = .inl ⟨t', htu⟩ := (eqv t).symm_apply_eq.mpr hi
          left; left; change Sum.inl ⟨t', j⟩ ∈ extra
          rw [show extra = {.inl ⟨t', eqv t' (.inl ⟨t, htu.symm⟩)⟩} from by dsimp [extra]; rw [heq]]
          simp [hj]
      · rcases hy with ⟨h, hi⟩
        have heq : (eqv t).symm i = .inr ⟨e, h⟩ := (eqv t).symm_apply_eq.mpr hi
        left; left; change Sum.inr e ∈ extra
        rw [show extra = {.inr e} from by dsimp [extra]; rw [heq]]; rfl
    have hextra : extra.ncard ≤ 1 := by
      dsimp [extra]; rcases (eqv t).symm i with ⟨u, htu⟩ | ⟨e, he⟩ <;> simp
    have hsub1 (P : Prop) (f : P → SV) : {x | ∃ h : P, x = f h}.ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.mpr fun _ ⟨_, h1⟩ _ ⟨_, h2⟩ ↦ h1.trans h2.symm
    exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add hextra (hsub1 _ _)))
        (hsub1 _ _)))
  let dir (t t' : Fin n) (hne : t' ≠ t) : Fin n := (exists_dir_of_isTree hT hne).choose
  have dir_spec (t t' : Fin n) (hne : t' ≠ t) :
      T.Adj t (dir t t' hne) ∧ t' ∈ T.treeEdgeSide (dir t t' hne) t :=
    (exists_dir_of_isTree hT hne).choose_spec
  have dir_eq_self {t u : Fin n} (htu : T.Adj t u) (hne : u ≠ t) : dir t u hne = u :=
    dir_unique_of_isTree hT (dir_spec t u hne).1 htu (dir_spec t u hne).2
      (T.self_mem_treeEdgeSide u t)
  have dir_adj_eq {t t₁ t₂ : Fin n} (h₁ : t₁ ≠ t) (h₂ : t₂ ≠ t) (hadj : T.Adj t₁ t₂) :
      dir t t₁ h₁ = dir t t₂ h₂ :=
    dir_unique_of_isTree hT (dir_spec t t₁ h₁).1 (dir_spec t t₂ h₂).1
      (mem_treeEdgeSide_of_adj_ne hT (dir_spec t t₁ h₁).1 (dir_spec t t₁ h₁).2 hadj h₂)
      (dir_spec t t₂ h₂).2
  let spinePortCut (t : Fin n) (k : ℕ) (t' : Fin n) (ht' : t' ≠ t) : Bool :=
    decide ((eqv t (.inl ⟨dir t t' ht', (dir_spec t t' ht').1⟩)).1 ≤ k)
  let spineCut (t : Fin n) (k : ℕ) : SV → Bool
    | .inl ⟨t', j⟩ => if h : t' = t then decide (j.1 ≤ k) else spinePortCut t k t' h
    | .inr e => if h : bagOf e = t then decide ((eqv t (.inr ⟨e, h⟩)).1 ≤ k)
                else spinePortCut t k (bagOf e) h
  have hspineCut_inv (t : Fin n) (i₁ i₂ : Fin (m t)) (hi12 : i₁.1 + 1 = i₂.1)
      {x y : SV} (hxy : S.Adj x y) (hne : s(x, y) ≠ s(Sum.inl ⟨t, i₁⟩, Sum.inl ⟨t, i₂⟩)) :
      spineCut t i₁.1 x = spineCut t i₁.1 y := by
    rcases x with ⟨t₁, j₁⟩ | e₁ <;> rcases y with ⟨t₂, j₂⟩ | e₂
    · rcases hxy with ⟨rfl, h12⟩ | ⟨htu, hj₁, hj₂⟩
      · by_cases ht₁ : t₁ = t
        · subst ht₁; simp only [spineCut, ↓reduceDIte]
          have hne_pair : ¬ ((j₁ = i₁ ∧ j₂ = i₂) ∨ (j₁ = i₂ ∧ j₂ = i₁)) := fun h ↦ hne (by
            rw [Sym2.eq_iff]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [.inl ⟨rfl, rfl⟩,
              .inr ⟨rfl, rfl⟩])
          have : ¬ ((j₁.1 = i₁.1 ∧ j₂.1 = i₂.1) ∨ (j₁.1 = i₂.1 ∧ j₂.1 = i₁.1)) :=
            fun h ↦ hne_pair (h.imp (fun ⟨a, b⟩ ↦ ⟨Fin.ext a, Fin.ext b⟩)
              (fun ⟨a, b⟩ ↦ ⟨Fin.ext a, Fin.ext b⟩))
          rcases h12 with h12 | h12 <;> simp only [decide_eq_decide] <;> omega
        · simp [spineCut, ht₁]
      · by_cases ht₁ : t₁ = t
        · subst ht₁; have ht₂ : t₂ ≠ t₁ := htu.ne.symm
          simp only [spineCut, ↓reduceDIte, ht₂, spinePortCut, dir_eq_self htu ht₂, hj₁]
        · by_cases ht₂ : t₂ = t
          · subst ht₂
            simp only [spineCut, ht₁, ↓reduceDIte, spinePortCut, dir_eq_self htu.symm ht₁, hj₂]
          · simp only [spineCut, ht₁, ht₂, ↓reduceDIte, spinePortCut, dir_adj_eq ht₁ ht₂ htu]
    · rcases hxy with ⟨hbag, hj₁⟩; by_cases ht₁ : t₁ = t
      · subst ht₁; simp [spineCut, hbag, hj₁]
      · subst hbag; simp [spineCut, ht₁]
    · rcases hxy with ⟨hbag, hj₂⟩; by_cases ht₂ : t₂ = t
      · subst ht₂; simp [spineCut, hbag, hj₂]
      · subst hbag; simp [spineCut, ht₂]
    · exact hxy.elim
  have hspineCut_walk (t : Fin n) (i₁ i₂ : Fin (m t)) (hi12 : i₁.1 + 1 = i₂.1) :
      ∀ {c d : SV}, (S.deleteEdges {s(Sum.inl ⟨t, i₁⟩, Sum.inl ⟨t, i₂⟩)}).Walk c d →
        spineCut t i₁.1 c = spineCut t i₁.1 d := by
    intro c d w; induction w with
    | nil => rfl
    | cons hs _ ih =>
      have h1 := deleteEdges_adj.mp hs
      exact (hspineCut_inv t i₁ i₂ hi12 h1.1 fun h ↦ h1.2 (h ▸ rfl)).trans ih
  let proj : SV → Fin n | .inl ⟨t, _⟩ => t | .inr e => bagOf e
  have hproj {t₁ t₂ : Fin n} {j₁ : Fin (m t₁)} {j₂ : Fin (m t₂)} (htu : T.Adj t₁ t₂)
      (hj₁ : j₁ = eqv t₁ (.inl ⟨t₂, htu⟩)) (hj₂ : j₂ = eqv t₂ (.inl ⟨t₁, htu.symm⟩)) :
      ∀ {c d : SV}, (S.deleteEdges {s(Sum.inl ⟨t₁, j₁⟩, Sum.inl ⟨t₂, j₂⟩)}).Walk c d →
        (T.deleteEdges {s(t₁, t₂)}).Reachable (proj c) (proj d) := by
    intro c d w; induction w with
    | nil => exact .refl _
    | @cons c mid _ hs _ ih =>
      obtain ⟨hcd, hne⟩ := deleteEdges_adj.mp hs; refine Reachable.trans ?_ ih
      rcases c with ⟨ta, ia⟩ | ea <;> rcases mid with ⟨tb, ib⟩ | eb
      · rcases hcd with ⟨rfl, _⟩ | ⟨htab, hia, hib⟩
        · exact .refl _
        · exact Adj.reachable (deleteEdges_adj.mpr ⟨htab, fun he ↦ hne (by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at he ⊢
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact .inl ⟨by rw [hia, hj₁], by rw [hib, hj₂]⟩
            · exact .inr ⟨by rw [hia, hj₂], by rw [hib, hj₁]⟩)⟩)
      · rcases hcd with ⟨hb, _⟩; simp [proj, hb]
      · rcases hcd with ⟨hb, _⟩; simp [proj, hb]
      · exact hcd.elim
  have hS_acyc : S.IsAcyclic := by
    rw [isAcyclic_iff_forall_adj_isBridge]; intro a b hab
    have hbr_inr (e : Γ.GeomEdge) (t : Fin n) (j : Fin (m t))
        (had : S.Adj (.inr e) (.inl ⟨t, j⟩)) : S.IsBridge s(.inr e, .inl ⟨t, j⟩) := by
      refine isBridge_iff.mpr (not_reachable_of_neighborSet_left_eq_empty (S.ne_of_adj had) ?_)
      ext z; simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]; intro hz
      have h1 : z = .inl ⟨bagOf e, eqv (bagOf e) (.inr ⟨e, rfl⟩)⟩ := (hnb_inr e).subset hz
      rcases had with ⟨hbag, hj⟩; subst hbag; rw [h1, ← hj]
    rcases a with ⟨t₁, j₁⟩ | e₁ <;> rcases b with ⟨t₂, j₂⟩ | e₂
    · rcases hab with ⟨rfl, h12⟩ | ⟨htu, hj₁, hj₂⟩
      · have go_spine (i₁ i₂ : Fin (m t₁)) (hi12 : i₁.1 + 1 = i₂.1) :
            S.IsBridge s(.inl ⟨t₁, i₁⟩, .inl ⟨t₁, i₂⟩) := by
          rw [isBridge_iff]; rintro ⟨w⟩; have hfalse := hspineCut_walk t₁ i₁ i₂ hi12 w
          simp only [spineCut, ↓reduceDIte, decide_eq_decide] at hfalse; omega
        rcases h12 with h12 | h12
        · exact go_spine j₁ j₂ h12
        · rw [Sym2.eq_swap]; exact go_spine j₂ j₁ h12
      · rw [isBridge_iff]; rintro ⟨w⟩
        exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic htu))
          (hproj htu hj₁ hj₂ w)
    · rw [Sym2.eq_swap]; exact hbr_inr e₂ t₁ j₁ hab
    · exact hbr_inr e₁ t₂ j₂ hab
    · exact hab.elim
  have hS_sub : S.IsSubcubicTree := isSubcubicTree_iff.mpr ⟨inferInstance, ⟨hS_conn, hS_acyc⟩,
    fun | .inl ⟨t, i⟩ => hdeg_inl t i | .inr e => by rw [hnb_inr e, Set.ncard_singleton]; omega⟩
  obtain ⟨e₁, e₂, hne12⟩ := Fintype.one_lt_card_iff.mp
    (by rw [← Nat.card_eq_fintype_card]; omega : 1 < Fintype.card Γ.GeomEdge)
  have hnt : Nontrivial SV := ⟨.inr e₁, .inr e₂, fun h ↦ hne12 (Sum.inr.inj h)⟩
  have hleaf_S : ∀ e : Γ.GeomEdge, (.inr e : SV) ∈ S.leafSet := fun e ↦
    mem_leafSet_iff_ncard_eq_one.mpr (by rw [hnb_inr e, Set.ncard_singleton])
  refine G.branchwidth_le_iff.mpr
    (branchwidth_le_of_isSubcubicTree_layout hS_sub hnt Sum.inr Sum.inr_injective hleaf_S ?_)
  intro s t hst
  suffices ∃ tstar : Fin n, Γ.branchSideEndpoints (Sum.inr ⁻¹' S.treeEdgeSide s t) ∩
      Γ.branchSideEndpoints (Sum.inr ⁻¹' S.treeEdgeSide t s) ⊆ X tstar by
    obtain ⟨tstar, hsub⟩ := this; rw [TauCeti.SerreGraph.branchBoundaryCard_eq_ncard]
    exact (Set.ncard_le_ncard hsub (hbags tstar).1).trans (hbags tstar).2
  have from_both_sides (tstar : Fin n)
      (hcond : ∀ ea ∈ Sum.inr ⁻¹' S.treeEdgeSide s t, ∀ eb ∈ Sum.inr ⁻¹' S.treeEdgeSide t s,
        ∀ p : T.Walk (bagOf ea) (bagOf eb), p.IsPath → tstar ∈ p.support) :
      Γ.branchSideEndpoints (Sum.inr ⁻¹' S.treeEdgeSide s t) ∩
        Γ.branchSideEndpoints (Sum.inr ⁻¹' S.treeEdgeSide t s) ⊆ X tstar := by
    intro v ⟨hv1, hv2⟩
    obtain ⟨ea, hea, hvea⟩ := (Γ.mem_branchSideEndpoints_iff).mp hv1
    obtain ⟨eb, heb, hveb⟩ := (Γ.mem_branchSideEndpoints_iff).mp hv2
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath (bagOf ea) (bagOf eb)
    exact (hT.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber v))
      (hbag_sub ea hvea) (hbag_sub eb hveb) hp (hcond ea hea eb heb p hp)
  have hleaf_cut (e : Γ.GeomEdge) (t₁ : Fin n) (j₁ : Fin (m t₁))
      (had : S.Adj (.inr e) (.inl ⟨t₁, j₁⟩)) :
      ∀ ea ∈ Sum.inr ⁻¹' S.treeEdgeSide (.inr e) (.inl ⟨t₁, j₁⟩), ea = e := fun ea hea ↦ by
    have hm : (.inr ea : SV) ∈ S.treeEdgeSide (.inr e) (.inl ⟨t₁, j₁⟩) := hea
    have hex : S.neighborSet (.inr e) \ {.inl ⟨t₁, j₁⟩} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z ⟨hz, hzn⟩ ↦ hzn <| by
        have := (hnb_inr e).subset hz; rcases had with ⟨hbag, hj⟩; subst hbag; simpa [← hj]
    rw [hS_sub.2.1.treeEdgeSide_eq_singleton_union_biUnion had, hex] at hm; simpa using hm
  rcases s with ⟨t₁, j₁⟩ | e₁ <;> rcases t with ⟨t₂, j₂⟩ | e₂
  · rcases hst with ⟨rfl, h12⟩ | ⟨htu, hj₁, hj₂⟩
    · have hspine_mem (i₁ i₂ : Fin (m t₁)) (hi12 : i₁.1 + 1 = i₂.1) (ea eb : Γ.GeomEdge)
          (hea : (.inr ea : SV) ∈ S.treeEdgeSide (.inl ⟨t₁, i₁⟩) (.inl ⟨t₁, i₂⟩))
          (heb : (.inr eb : SV) ∈ S.treeEdgeSide (.inl ⟨t₁, i₂⟩) (.inl ⟨t₁, i₁⟩))
          (p : T.Walk (bagOf ea) (bagOf eb)) : t₁ ∈ p.support := by
        obtain ⟨wa⟩ := mem_treeEdgeSide_iff.mp hea; obtain ⟨wb⟩ := mem_treeEdgeSide_iff.mp heb
        rw [Sym2.eq_swap] at wb
        have ha_cut : spineCut t₁ i₁.1 (.inr ea) = true :=
          (hspineCut_walk t₁ i₁ i₂ hi12 wa).symm.trans (by simp [spineCut])
        have hb_cut : spineCut t₁ i₁.1 (.inr eb) = false :=
          (hspineCut_walk t₁ i₁ i₂ hi12 wb).symm.trans
            (by simp only [spineCut, ↓reduceDIte, decide_eq_false_iff_not]; omega)
        by_contra ht₁
        have hea_ne : bagOf ea ≠ t₁ := fun h ↦ ht₁ (h ▸ p.start_mem_support)
        have heb_ne : bagOf eb ≠ t₁ := fun h ↦ ht₁ (h ▸ p.end_mem_support)
        have hdir_walk : ∀ {x y : Fin n} (q : T.Walk x y), t₁ ∉ q.support →
            ∀ (hx : x ≠ t₁) (hy : y ≠ t₁), dir t₁ x hx = dir t₁ y hy := by
          intro x y q; induction q with
          | nil => intro _ _ _; rfl
          | @cons x z _ hxz q' ih =>
            intro hnot hx hy
            have hz : z ≠ t₁ := fun h ↦ hnot (h ▸ List.mem_cons_of_mem _ q'.start_mem_support)
            exact (dir_adj_eq hx hz hxz).trans
              (ih (fun h ↦ hnot (List.mem_cons_of_mem _ h)) hz hy)
        have hdir_eq := hdir_walk p ht₁ hea_ne heb_ne
        have heq_cut : spineCut t₁ i₁.1 (.inr ea) = spineCut t₁ i₁.1 (.inr eb) := by
          simp only [spineCut, hea_ne, heb_ne, ↓reduceDIte, spinePortCut]
          have hd (u v : Fin n) (hu : T.Adj t₁ u) (hv : T.Adj t₁ v) (huv : u = v) :
              decide ((eqv t₁ (.inl ⟨u, hu⟩)).1 ≤ i₁.1) =
              decide ((eqv t₁ (.inl ⟨v, hv⟩)).1 ≤ i₁.1) := by subst huv; rfl
          exact hd _ _ _ _ hdir_eq
        rw [ha_cut, hb_cut] at heq_cut; cases heq_cut
      refine ⟨t₁, from_both_sides t₁ fun ea hea eb heb p _ ↦ ?_⟩
      rcases h12 with h12 | h12
      · exact hspine_mem j₁ j₂ h12 ea eb hea heb p
      · exact List.mem_reverse.mp
          (p.support_reverse ▸ hspine_mem j₂ j₁ h12 eb ea heb hea p.reverse)
    · refine ⟨t₁, from_both_sides t₁ fun ea hea eb heb p _ ↦ ?_⟩
      have hea_side : bagOf ea ∈ T.treeEdgeSide t₁ t₂ := by
        obtain ⟨w⟩ := mem_treeEdgeSide_iff.mp hea; exact hproj htu hj₁ hj₂ w
      have heb_side : bagOf eb ∈ T.treeEdgeSide t₂ t₁ := by
        obtain ⟨w⟩ := mem_treeEdgeSide_iff.mp heb
        simpa [mem_treeEdgeSide_iff, Sym2.eq_swap, proj] using hproj htu hj₁ hj₂ (Sym2.eq_swap ▸ w)
      have hedge : s(t₁, t₂) ∈ p.edges := by
        by_contra hnot
        exact Set.disjoint_left.mp (hT.disjoint_treeEdgeSide htu)
          (hea_side.trans (reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hnot⟩)) heb_side
      exact p.fst_mem_support_of_mem_edges hedge
  · refine ⟨bagOf e₂, fun v ⟨_, hv2⟩ ↦ ?_⟩
    obtain ⟨e, he, hve⟩ := (Γ.mem_branchSideEndpoints_iff).mp hv2
    rw [hleaf_cut e₂ t₁ j₁ hst.symm e he] at hve; exact hbag_sub e₂ hve
  · refine ⟨bagOf e₁, fun v ⟨hv1, _⟩ ↦ ?_⟩
    obtain ⟨e, he, hve⟩ := (Γ.mem_branchSideEndpoints_iff).mp hv1
    rw [hleaf_cut e₁ t₂ j₂ hst e he] at hve; exact hbag_sub e₁ hve
  · exact hst.elim

end RobertsonSeymourUpperBound

end SimpleBranchwidth

end SimpleGraph
