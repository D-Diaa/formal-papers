/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.GraphMinor.GroupLabeledImmersion.Basic
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Log
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.Graph.Serre.Multigraph

import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Tree-Cut Decompositions, Torsos, and Bag Certificates for Group-Labeled Multigraphs

This module develops tree-cut decompositions of Serre multigraphs (`TauCeti.SerreGraph`), the torso
multigraph of a bag obtained by contracting each component of the tree outside the bag to a single
new vertex while keeping parallel edges and discarding loops at new vertices, bag certificates over
proper subgroups up to vertex-potential switching, the tree-cut immersion structure predicate, and
the excluded group-labeled immersion structure property. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SerreGraph.TreeCutDecomposition`: a tree-cut decomposition `(T, B)` of a Serre graph
  `G` indexed by a tree on `I`, with `PaperLib.SerreGraph.TreeCutDecomposition.bagIndex` and
  `PaperLib.SerreGraph.TreeCutDecomposition.trivial`.
* `PaperLib.SerreGraph.TreeCutDecomposition.compUnion`,
  `PaperLib.SerreGraph.TreeCutDecomposition.compEquivNeighbor`,
  `PaperLib.SerreGraph.TreeCutDecomposition.TorsoVertex`,
  `PaperLib.SerreGraph.TreeCutDecomposition.torsoVertexOf`,
  `PaperLib.SerreGraph.TreeCutDecomposition.torsoGraph`: torso construction for a bag `D.bag t`
  and component–neighbor bijection in `D.tree`.
* `PaperLib.SerreGraph.internalEdgeSet`, `PaperLib.SerreGraph.IsBagCertificate`,
  `PaperLib.SerreGraph.bagCertificateVal`: internal edges, bag certificates up to switching, and
  certificate values.
* `PaperLib.SerreGraph.TreeCutDecomposition.BagHasSmallTorso`,
  `PaperLib.SerreGraph.HasTreeCutImmersionStructure`: small-torso condition and tree-cut immersion
  structure predicate.
* `PaperLib.SerreGraph.ExcludedImmersionStructureStatement`: universe-polymorphic canonical
  statement of the excluded group-labeled immersion structure property for `2`-edge-connected
  finite group-labeled graphs.

## Main results

* `PaperLib.SerreGraph.TreeCutDecomposition.exists_unique_bag_mem`,
  `PaperLib.SerreGraph.TreeCutDecomposition.mem_bag_bagIndex`,
  `PaperLib.SerreGraph.TreeCutDecomposition.bagIndex_eq_iff`,
  `PaperLib.SerreGraph.TreeCutDecomposition.finite_torsoVertex`.
* `PaperLib.SerreGraph.TreeCutDecomposition.torsoGraph_degree_inl`,
  `PaperLib.SerreGraph.TreeCutDecomposition.torsoGraph_degree_inr`,
  `PaperLib.SerreGraph.TreeCutDecomposition.even_ncard_edgeCut_of_isEven`,
  `PaperLib.SerreGraph.TreeCutDecomposition.torsoGraph_isEven_of_isEven`,
  `PaperLib.SerreGraph.TreeCutDecomposition.existsUnique_adj_of_connectedComponent`,
  `PaperLib.SerreGraph.TreeCutDecomposition.connectedComponentMk_eq_iff_not_reachable`,
  `PaperLib.SerreGraph.TreeCutDecomposition.forall_degree_inr_le_iff_adhesion_le`: degree
  accounting, evenness preservation, and tree-edge adhesion correspondence for torsos.
* `PaperLib.SerreGraph.disjoint_edgeCut_internalEdgeSet`,
  `PaperLib.SerreGraph.bagCertificateVal_mono`,
  `PaperLib.SerreGraph.isBagCertificate_of_subset`,
  `PaperLib.SerreGraph.isBagCertificate_empty_bag`,
  `PaperLib.SerreGraph.ncard_edgeCut_le_of_isBagCertificate`,
  `PaperLib.SerreGraph.ncard_le_bagCertificateVal`,
  `PaperLib.SerreGraph.bagCertificateVal_le_two_mul_ncard`,
  `PaperLib.SerreGraph.isBagCertificate_congr_gain`,
  `PaperLib.SerreGraph.not_isBagCertificate_of_subsingleton`: properties, cardinality bounds,
  switching invariance, and trivial-group impossibility for bag certificates.
* `PaperLib.SerreGraph.TreeCutDecomposition.BagHasSmallTorso.mono`,
  `PaperLib.SerreGraph.HasTreeCutImmersionStructure.mono`,
  `PaperLib.SerreGraph.HasTreeCutImmersionStructure.congr_gain`,
  `PaperLib.SerreGraph.hasTreeCutImmersionStructure_of_two_mul_ncard_edgeSet_le`: monotonicity,
  switching invariance, and bounded-size realization for tree-cut immersion structures.
* `PaperLib.SerreGraph.excludedImmersionStructureStatement_def`,
  `PaperLib.SerreGraph.excludedImmersionStructureStatement_iff`: unfolding and equivalence for the
  excluded group-labeled immersion structure property.
* Non-vacuity and sharpness witnesses on nontrivial graphs and groups:
  `PaperLib.SerreGraph.exists_isBagCertificate_nontrivial`,
  `PaperLib.SerreGraph.exists_not_isBagCertificate_nontrivial`,
  `PaperLib.SerreGraph.exists_hasTreeCutImmersionStructure_nontrivial`,
  `PaperLib.SerreGraph.exists_not_hasTreeCutImmersionStructure_nontrivial`.

## References

* P. Wollan, *The structure of graphs not admitting a fixed immersion*, Journal of Combinatorial
  Theory, Series B **110** (2015), 47–66, `doi:10.1016/j.jctb.2014.07.003`.
* N. Robertson and P. Seymour, *Graph minors XXIII. Nash-Williams' immersion conjecture*,
  Journal of Combinatorial Theory, Series B **100** (2010), 181–205,
  `doi:10.1016/j.jctb.2009.07.003`.
* M. DeVos, Z. Dvořák, J. Fox, J. McDonald, B. Mohar, and D. Scheide, *A minimum degree condition
  forcing complete graph immersion*, Combinatorica **34** (2014), 279–298,
  `doi:10.1007/s00493-014-2806-z`.
* T. Zaslavsky, *Biased graphs. I. Bias, balance, and gains*, Journal of Combinatorial Theory,
  Series B **47** (1989), 32–52, `doi:10.1016/0095-8956(89)90063-4`.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer, Berlin,
  2017, `doi:10.1007/978-3-662-53622-3`, ISBN 978-3-662-53621-6.
* J.-P. Serre, *Trees*, Springer-Verlag, Berlin, 1980, `doi:10.1007/978-3-642-61856-7`.

## Tags

tree-cut decomposition, torso, bag certificate, Serre graph, gain graph, group-labeled immersion
-/

public section

universe u v u' v' w x

namespace PaperLib.SerreGraph

open Set
open TauCeti (SerreGraph)
open TauCeti.SerreGraph

/-! ### Tree-cut decompositions -/

section TreeCutDecomposition

/-- A tree-cut decomposition of a Serre graph `G` indexed by `I` consists of a tree `tree` on `I`
together with a family of pairwise-disjoint (possibly empty) vertex bags `bag : I → Set G.V`
covering `G.V`. -/
@[ext]
structure TreeCutDecomposition (G : SerreGraph.{u, v}) (I : Type w) where
  /-- The underlying tree indexing the bags. -/
  tree : SimpleGraph I
  /-- The indexing graph is a tree. -/
  isTree : tree.IsTree
  /-- The bag of vertices assigned to each node of the tree. -/
  bag : I → Set G.V
  /-- Distinct nodes of the tree are assigned disjoint bags. -/
  pairwise_disjoint : Pairwise fun s t ↦ Disjoint (bag s) (bag t)
  /-- The bags cover the entire vertex set of `G`. -/
  iUnion_bag : ⋃ t, bag t = Set.univ

namespace TreeCutDecomposition

variable {G : SerreGraph.{u, v}} {I : Type w}

/-- Every vertex of `G` belongs to a unique bag of a tree-cut decomposition. -/
theorem exists_unique_bag_mem (D : TreeCutDecomposition G I) (v : G.V) :
    ∃! t : I, v ∈ D.bag t := by
  have hv : v ∈ ⋃ t, D.bag t := D.iUnion_bag.symm ▸ Set.mem_univ v
  rcases Set.mem_iUnion.mp hv with ⟨t, ht⟩
  refine ⟨t, ht, fun s hs ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (D.pairwise_disjoint hne) hs ht

/-- The unique tree node whose bag contains the vertex `v`. -/
noncomputable def bagIndex (D : TreeCutDecomposition G I) (v : G.V) : I :=
  (D.exists_unique_bag_mem v).choose

/-- Every vertex belongs to the bag indexed by its `bagIndex`. -/
@[simp]
theorem mem_bag_bagIndex (D : TreeCutDecomposition G I) (v : G.V) :
    v ∈ D.bag (D.bagIndex v) :=
  (D.exists_unique_bag_mem v).choose_spec.1

/-- A vertex belongs to `D.bag t` if and only if `D.bagIndex v = t`. -/
@[simp]
theorem bagIndex_eq_iff (D : TreeCutDecomposition G I) (v : G.V) (t : I) :
    D.bagIndex v = t ↔ v ∈ D.bag t :=
  ⟨fun h ↦ h ▸ D.mem_bag_bagIndex v,
   fun h ↦ ((D.exists_unique_bag_mem v).choose_spec.2 t h).symm⟩

/-- If `v ∈ D.bag s` and `v ∈ D.bag t`, then `s = t`. -/
theorem eq_of_mem_bag (D : TreeCutDecomposition G I) {v : G.V} {s t : I}
    (hs : v ∈ D.bag s) (ht : v ∈ D.bag t) : s = t := by
  rw [← (D.bagIndex_eq_iff v s).mpr hs, (D.bagIndex_eq_iff v t).mpr ht]

/-- The trivial one-bag tree-cut decomposition of `G` indexed by `PUnit`, placing every vertex in
the unique bag. -/
@[expose]
def trivial (G : SerreGraph.{u, v}) : TreeCutDecomposition G PUnit where
  tree := ⊥
  isTree := ⟨⟨fun a b ↦ by cases a; cases b; exact SimpleGraph.Reachable.refl _⟩,
    SimpleGraph.isAcyclic_bot⟩
  bag := fun _ ↦ Set.univ
  pairwise_disjoint := fun a b h ↦ by cases a; cases b; exact absurd rfl h
  iUnion_bag := Set.iUnion_const Set.univ

/-- The unique bag of `TreeCutDecomposition.trivial G` is `Set.univ`. -/
@[simp, grind =]
theorem trivial_bag (G : SerreGraph.{u, v}) (t : PUnit) : (trivial G).bag t = Set.univ := rfl

/-- The underlying tree of `TreeCutDecomposition.trivial G` is `⊥`. -/
@[simp, grind =]
theorem trivial_tree (G : SerreGraph.{u, v}) : (trivial G).tree = ⊥ := rfl

/-! ### Torso of a bag -/

/-- For a connected component `C` of `D.tree \ {t}`, the union of all bags assigned to nodes
in `C`. -/
@[expose]
def compUnion (D : TreeCutDecomposition G I) (t : I)
    (C : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent) : Set G.V :=
  ⋃ (s : {s : I // s ≠ t}) (_ : (D.tree.induce {s : I | s ≠ t}).connectedComponentMk s = C),
    D.bag s.1

/-- Definitional unfolding of `TreeCutDecomposition.compUnion`. -/
theorem compUnion_def (D : TreeCutDecomposition G I) (t : I)
    (C : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent) :
    D.compUnion t C =
      ⋃ (s : {s : I // s ≠ t}) (_ : (D.tree.induce {s : I | s ≠ t}).connectedComponentMk s = C),
        D.bag s.1 := rfl

/-- Membership characterization for `TreeCutDecomposition.compUnion`. -/
@[grind =]
theorem mem_compUnion_iff (D : TreeCutDecomposition G I) (t : I)
    (C : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent) (v : G.V) :
    v ∈ D.compUnion t C ↔
      ∃ s : {s : I // s ≠ t},
        (D.tree.induce {s : I | s ≠ t}).connectedComponentMk s = C ∧ v ∈ D.bag s.1 := by
  simp [compUnion_def]

/-- Every component union `D.compUnion t C` is disjoint from `D.bag t`. -/
theorem disjoint_bag_compUnion (D : TreeCutDecomposition G I) (t : I)
    (C : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent) :
    Disjoint (D.bag t) (D.compUnion t C) := by
  rw [Set.disjoint_left]
  intro v hvt hvC
  rcases (D.mem_compUnion_iff t C v).mp hvC with ⟨s, -, hvs⟩
  exact s.2 (D.eq_of_mem_bag hvs hvt)

/-- Distinct connected components of `D.tree \ {t}` yield disjoint vertex unions. -/
theorem pairwise_disjoint_compUnion (D : TreeCutDecomposition G I) (t : I) :
    Pairwise fun C₁ C₂ : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent ↦
      Disjoint (D.compUnion t C₁) (D.compUnion t C₂) := by
  intro C₁ C₂ hne
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  rcases (D.mem_compUnion_iff t C₁ v).mp hv₁ with ⟨s₁, hs₁, hvs₁⟩
  rcases (D.mem_compUnion_iff t C₂ v).mp hv₂ with ⟨s₂, hs₂, hvs₂⟩
  have hsub : s₁ = s₂ := Subtype.ext (D.eq_of_mem_bag hvs₁ hvs₂)
  exact hne (hs₁.symm.trans (hsub ▸ hs₂))

/-- The vertex type of the torso of `D.bag t`: original vertices in `D.bag t` (`Sum.inl`) together
with one new vertex (`Sum.inr`) for each component of `D.tree \ {t}` whose union of bags is
nonempty. -/
abbrev TorsoVertex (D : TreeCutDecomposition G I) (t : I) : Type _ :=
  Sum {v : G.V // v ∈ D.bag t}
    {C : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent // (D.compUnion t C).Nonempty}

/-- When `G.V` is finite, the torso of every bag has finitely many vertices. -/
theorem finite_torsoVertex [Finite G.V] (D : TreeCutDecomposition G I) (t : I) :
    Finite (D.TorsoVertex t) := by
  refine Finite.of_injective (Sum.elim Subtype.val fun c ↦ c.2.some) ?_
  intro x y h
  rcases x with v₁ | c₁ <;> rcases y with v₂ | c₂ <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact absurd (h ▸ v₁.2) (Set.disjoint_right.mp (D.disjoint_bag_compUnion t c₂.1) c₂.2.some_mem)
  · exact absurd (h.symm ▸ v₂.2)
      (Set.disjoint_right.mp (D.disjoint_bag_compUnion t c₁.1) c₁.2.some_mem)
  · by_contra hne
    have hne' : c₁.1 ≠ c₂.1 := fun heq ↦ hne (congrArg Sum.inr (Subtype.ext heq))
    have hmem₂ : c₁.2.some ∈ D.compUnion t c₂.1 := by
      simpa only [h] using c₂.2.some_mem
    exact Set.disjoint_left.mp (D.pairwise_disjoint_compUnion t hne') c₁.2.some_mem hmem₂

/-- The quotient map sending each vertex `v : G.V` to its image in the torso of `D.bag t`:
vertices in `D.bag t` map to `Sum.inl ⟨v, hv⟩`, and vertices outside `D.bag t` map to the new
vertex corresponding to the component of `D.tree \ {t}` containing `D.bagIndex v`. -/
noncomputable def torsoVertexOf (D : TreeCutDecomposition G I) (t : I) (v : G.V) :
    D.TorsoVertex t := by
  classical
  exact if hv : v ∈ D.bag t then
    Sum.inl ⟨v, hv⟩
  else
    have hne : D.bagIndex v ≠ t := fun h ↦ hv ((D.bagIndex_eq_iff v t).mp h)
    let C := (D.tree.induce {s : I | s ≠ t}).connectedComponentMk ⟨D.bagIndex v, hne⟩
    Sum.inr ⟨C, ⟨v, (D.mem_compUnion_iff t C v).mpr ⟨⟨D.bagIndex v, hne⟩, rfl,
      D.mem_bag_bagIndex v⟩⟩⟩

/-- Definitional characterization of `torsoVertexOf` on vertices inside `D.bag t`. -/
@[simp, grind =]
theorem torsoVertexOf_of_mem (D : TreeCutDecomposition G I) (t : I) {v : G.V}
    (hv : v ∈ D.bag t) :
    D.torsoVertexOf t v = Sum.inl ⟨v, hv⟩ := by
  classical
  simp [torsoVertexOf, hv]

/-- Characterization of `torsoVertexOf` on vertices outside `D.bag t`. -/
@[simp, grind =]
theorem torsoVertexOf_of_notMem (D : TreeCutDecomposition G I) (t : I) {v : G.V}
    (hv : v ∉ D.bag t) :
    D.torsoVertexOf t v =
      Sum.inr ⟨(D.tree.induce {s : I | s ≠ t}).connectedComponentMk
        ⟨D.bagIndex v, fun h ↦ hv ((D.bagIndex_eq_iff v t).mp h)⟩,
        ⟨v, (D.mem_compUnion_iff t _ v).mpr ⟨⟨D.bagIndex v, _⟩, rfl, D.mem_bag_bagIndex v⟩⟩⟩ := by
  classical
  simp [torsoVertexOf, hv]

/-- `D.torsoVertexOf t v = Sum.inl x` if and only if `v = x.1`. -/
@[simp, grind =]
theorem torsoVertexOf_eq_inl_iff (D : TreeCutDecomposition G I) (t : I) (v : G.V)
    (x : {v : G.V // v ∈ D.bag t}) :
    D.torsoVertexOf t v = Sum.inl x ↔ v = x.1 := by
  constructor
  · intro h
    by_cases hv : v ∈ D.bag t
    · rw [D.torsoVertexOf_of_mem t hv] at h
      exact congrArg Subtype.val (Sum.inl.inj h)
    · rw [D.torsoVertexOf_of_notMem t hv] at h
      exact absurd h (by simp)
  · rintro rfl
    exact D.torsoVertexOf_of_mem t x.2

/-- `D.torsoVertexOf t v = Sum.inr c` if and only if `v ∈ D.compUnion t c.1`. -/
@[simp, grind =]
theorem torsoVertexOf_eq_inr_iff (D : TreeCutDecomposition G I) (t : I) (v : G.V)
    (c : {C : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent // (D.compUnion t C).Nonempty}) :
    D.torsoVertexOf t v = Sum.inr c ↔ v ∈ D.compUnion t c.1 := by
  constructor
  · intro h
    by_cases hv : v ∈ D.bag t
    · rw [D.torsoVertexOf_of_mem t hv] at h
      exact absurd h (by simp)
    · rw [D.torsoVertexOf_of_notMem t hv] at h
      have hC : (D.tree.induce {s : I | s ≠ t}).connectedComponentMk
          ⟨D.bagIndex v, fun h' ↦ hv ((D.bagIndex_eq_iff v t).mp h')⟩ = c.1 :=
        congrArg Subtype.val (Sum.inr.inj h)
      exact (D.mem_compUnion_iff t c.1 v).mpr ⟨⟨D.bagIndex v, _⟩, hC, D.mem_bag_bagIndex v⟩
  · intro hvC
    have hv : v ∉ D.bag t := fun hvt ↦ Set.disjoint_left.mp (D.disjoint_bag_compUnion t c.1) hvt hvC
    rw [D.torsoVertexOf_of_notMem t hv]
    rcases (D.mem_compUnion_iff t c.1 v).mp hvC with ⟨s, hsC, hvs⟩
    have hs : ⟨D.bagIndex v, fun h' ↦ hv ((D.bagIndex_eq_iff v t).mp h')⟩ = s :=
      Subtype.ext ((D.bagIndex_eq_iff v s.1).mpr hvs)
    exact congrArg Sum.inr (Subtype.ext (hs ▸ hsC))

/-- The torso multigraph of `D.bag t`, obtained from `G.toGraph` by contracting each nonempty
component union `D.compUnion t C` to a single new vertex `Sum.inr _`, keeping parallel edges and
loops at vertices of `D.bag t`, and deleting loops at the new vertices. -/
@[expose]
noncomputable def torsoGraph (D : TreeCutDecomposition G I) (t : I) :
    Graph (D.TorsoVertex t) G.Edge where
  vertexSet := Set.univ
  edgeSet := {e : G.Edge | ∃ u v : G.V, G.toGraph.IsLink e u v ∧
    ¬ (D.torsoVertexOf t u = D.torsoVertexOf t v ∧ (D.torsoVertexOf t u).isRight)}
  IsLink e x y := ∃ u v : G.V, G.toGraph.IsLink e u v ∧
    D.torsoVertexOf t u = x ∧ D.torsoVertexOf t v = y ∧ ¬ (x = y ∧ x.isRight)
  isLink_symm := by
    intro e _
    refine ⟨fun x y ⟨u, v, huv, hx, hy, hnl⟩ ↦ ⟨v, u, huv.symm, hy, hx, ?_⟩⟩
    rintro ⟨hxy, hyR⟩
    exact hnl ⟨hxy.symm, hxy ▸ hyR⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y z w ⟨u, v, huv, hx, _, _⟩ ⟨u', v', huv', hz, hw, _⟩
    rcases huv.eq_and_eq_or_eq_and_eq huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (hx.symm.trans hz)
    · exact Or.inr (hx.symm.trans hw)
  edge_mem_iff_exists_isLink := by
    intro e
    constructor
    · rintro ⟨u, v, huv, hnl⟩
      exact ⟨D.torsoVertexOf t u, D.torsoVertexOf t v, u, v, huv, rfl, rfl, hnl⟩
    · rintro ⟨x, y, u, v, huv, hx, hy, hnl⟩
      subst hx hy
      exact ⟨u, v, huv, hnl⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

/-- The vertex set of `D.torsoGraph t` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_torsoGraph (D : TreeCutDecomposition G I) (t : I) :
    (D.torsoGraph t).vertexSet = Set.univ := rfl

/-- Characterization of links in `D.torsoGraph t`. -/
@[grind =]
theorem torsoGraph_isLink_iff (D : TreeCutDecomposition G I) (t : I) (e : G.Edge)
    (x y : D.TorsoVertex t) :
    (D.torsoGraph t).IsLink e x y ↔
      ∃ u v : G.V, G.toGraph.IsLink e u v ∧
        D.torsoVertexOf t u = x ∧ D.torsoVertexOf t v = y ∧ ¬ (x = y ∧ x.isRight) := Iff.rfl

/-- Characterization of edges in `D.torsoGraph t`. -/
@[grind =]
theorem mem_edgeSet_torsoGraph_iff (D : TreeCutDecomposition G I) (t : I) (e : G.Edge) :
    e ∈ (D.torsoGraph t).edgeSet ↔
      ∃ u v : G.V, G.toGraph.IsLink e u v ∧
        ¬ (D.torsoVertexOf t u = D.torsoVertexOf t v ∧ (D.torsoVertexOf t u).isRight) := Iff.rfl

/-- In `D.torsoGraph t`, an original vertex `Sum.inl v` (`v ∈ D.bag t`) has the exact same
incidence set as `v` in `G.toGraph`. -/
@[simp, grind =]
theorem torsoGraph_incidenceSet_inl (D : TreeCutDecomposition G I) (t : I)
    (v : {v : G.V // v ∈ D.bag t}) :
    (D.torsoGraph t).incidenceSet (Sum.inl v) = G.toGraph.incidenceSet v.1 := by
  ext e
  simp only [Graph.mem_incidenceSet, Graph.Inc, torsoGraph_isLink_iff]
  constructor
  · rintro ⟨y, u, w, huw, hu, -, -⟩
    have huv : u = v.1 := (D.torsoVertexOf_eq_inl_iff t u v).mp hu
    exact ⟨w, huv ▸ huw⟩
  · rintro ⟨w, hvw⟩
    refine ⟨D.torsoVertexOf t w, v.1, w, hvw, D.torsoVertexOf_of_mem t v.2, rfl, ?_⟩
    simp

/-- In `D.torsoGraph t`, an original vertex `Sum.inl v` (`v ∈ D.bag t`) has the exact same loop set
as `v` in `G.toGraph`. -/
@[simp, grind =]
theorem torsoGraph_loopSet_inl (D : TreeCutDecomposition G I) (t : I)
    (v : {v : G.V // v ∈ D.bag t}) :
    (D.torsoGraph t).loopSet (Sum.inl v) = G.toGraph.loopSet v.1 := by
  ext e
  simp only [Graph.mem_loopSet, Graph.IsLoopAt, torsoGraph_isLink_iff]
  constructor
  · rintro ⟨u, w, huw, hu, hw, -⟩
    have huv : u = v.1 := (D.torsoVertexOf_eq_inl_iff t u v).mp hu
    have hwv : w = v.1 := (D.torsoVertexOf_eq_inl_iff t w v).mp hw
    simpa only [huv, hwv] using huw
  · intro hvv
    refine ⟨v.1, v.1, hvv, D.torsoVertexOf_of_mem t v.2, D.torsoVertexOf_of_mem t v.2, ?_⟩
    simp

/-- In `D.torsoGraph t`, every original vertex `Sum.inl v` (`v ∈ D.bag t`) retains its extended
degree from `G.toGraph`. -/
@[simp, grind =]
theorem torsoGraph_eDegree_inl (D : TreeCutDecomposition G I) (t : I)
    (v : {v : G.V // v ∈ D.bag t}) :
    (D.torsoGraph t).eDegree (Sum.inl v) = G.toGraph.eDegree v.1 := by
  rw [Graph.eDegree_def, Graph.eDegree_def, D.torsoGraph_incidenceSet_inl t v,
    D.torsoGraph_loopSet_inl t v]

/-- In `D.torsoGraph t`, every original vertex `Sum.inl v` (`v ∈ D.bag t`) retains its degree from
`G.toGraph`. -/
@[simp, grind =]
theorem torsoGraph_degree_inl (D : TreeCutDecomposition G I) (t : I)
    (v : {v : G.V // v ∈ D.bag t}) :
    (D.torsoGraph t).degree (Sum.inl v) = G.toGraph.degree v.1 := by
  rw [Graph.degree_def, Graph.degree_def, D.torsoGraph_eDegree_inl t v]

/-- In `D.torsoGraph t`, the incidence set of a new vertex `Sum.inr c` equals the edge cut
`G.toGraph.edgeCut (D.compUnion t c.1)`. -/
@[simp, grind =]
theorem torsoGraph_incidenceSet_inr (D : TreeCutDecomposition G I) (t : I)
    (c : {C : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent // (D.compUnion t C).Nonempty}) :
    (D.torsoGraph t).incidenceSet (Sum.inr c) = G.toGraph.edgeCut (D.compUnion t c.1) := by
  ext e
  simp only [Graph.mem_incidenceSet, Graph.Inc, torsoGraph_isLink_iff, Graph.mem_edgeCut_iff]
  constructor
  · rintro ⟨y, u, v, huv, hu, hv, hnl⟩
    refine ⟨u, v, huv, (D.torsoVertexOf_eq_inr_iff t u c).mp hu, ?_⟩
    intro hvC
    have hvc : D.torsoVertexOf t v = Sum.inr c := (D.torsoVertexOf_eq_inr_iff t v c).mpr hvC
    exact hnl ⟨(hv.symm.trans hvc).symm, rfl⟩
  · rintro ⟨u, v, huv, huC, hvC⟩
    have huc : D.torsoVertexOf t u = Sum.inr c := (D.torsoVertexOf_eq_inr_iff t u c).mpr huC
    have hvc : D.torsoVertexOf t v ≠ Sum.inr c := fun h ↦
      hvC ((D.torsoVertexOf_eq_inr_iff t v c).mp h)
    exact ⟨D.torsoVertexOf t v, u, v, huv, huc, rfl, fun h ↦ hvc h.1.symm⟩

/-- New vertices in `D.torsoGraph t` have no incident loops. -/
@[simp, grind =]
theorem torsoGraph_loopSet_inr (D : TreeCutDecomposition G I) (t : I)
    (c : {C : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent // (D.compUnion t C).Nonempty}) :
    (D.torsoGraph t).loopSet (Sum.inr c) = ∅ := by
  ext e
  simp only [Graph.mem_loopSet, Graph.IsLoopAt, torsoGraph_isLink_iff, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨_, _, _, _, _, hnl⟩
  exact hnl ⟨True.intro, rfl⟩

/-- In `D.torsoGraph t`, the extended degree of a new vertex `Sum.inr c` equals the extended
cardinality of `G.toGraph.edgeCut (D.compUnion t c.1)`. -/
@[simp, grind =]
theorem torsoGraph_eDegree_inr (D : TreeCutDecomposition G I) (t : I)
    (c : {C : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent // (D.compUnion t C).Nonempty}) :
    (D.torsoGraph t).eDegree (Sum.inr c) = (G.toGraph.edgeCut (D.compUnion t c.1)).encard := by
  rw [Graph.eDegree_def, D.torsoGraph_incidenceSet_inr t c, D.torsoGraph_loopSet_inr t c,
    Set.encard_empty, add_zero]

/-- In `D.torsoGraph t`, the degree of a new vertex `Sum.inr c` equals the cardinality of the edge
cut `G.toGraph.edgeCut (D.compUnion t c.1)`. -/
@[simp, grind =]
theorem torsoGraph_degree_inr (D : TreeCutDecomposition G I) (t : I)
    (c : {C : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent // (D.compUnion t C).Nonempty}) :
    (D.torsoGraph t).degree (Sum.inr c) = (G.toGraph.edgeCut (D.compUnion t c.1)).ncard := by
  rw [Graph.degree_def, D.torsoGraph_eDegree_inr t c, Set.ncard_def]

/-- In a finite even Serre multigraph `G`, every edge cut `δ_G(S)` has even cardinality. -/
theorem even_ncard_edgeCut_of_isEven [Finite G.V] [Finite G.E]
    (heven : G.toGraph.IsEven) (S : Set G.V) :
    Even (G.toGraph.edgeCut S).ncard := by
  have _ : Finite G.Edge := Finite.of_surjective G.edge G.edge_surjective
  have _ : Finite G.toGraph.edgeSet := inferInstance
  have hfin : S.Finite := Set.toFinite S
  have hsum := G.toGraph.sum_degree_toFinset_eq_two_mul_ncard_induce_add_ncard_edgeCut
    (by simp : S ⊆ G.toGraph.vertexSet) hfin
  have hsum_even : Even (∑ x ∈ hfin.toFinset, G.toGraph.degree x) :=
    even_iff_two_dvd.mpr <| Finset.dvd_sum fun x _ ↦
      even_iff_two_dvd.mp ((G.toGraph.isEven_iff_forall_even_degree.mp heven) x (by simp))
  rw [hsum, Nat.even_add, iff_true_intro (even_two_mul _), true_iff] at hsum_even
  exact hsum_even

/-- If a finite Serre multigraph `G` is even, then the torso of every bag `D.bag t` is even. -/
theorem torsoGraph_isEven_of_isEven [Finite G.V] [Finite G.E]
    (D : TreeCutDecomposition G I) (t : I) (heven : G.toGraph.IsEven) :
    (D.torsoGraph t).IsEven := by
  have _ : Finite G.Edge := Finite.of_surjective G.edge G.edge_surjective
  have _ : Finite (D.torsoGraph t).edgeSet := inferInstance
  have _ : Finite G.toGraph.edgeSet := inferInstance
  rw [(D.torsoGraph t).isEven_iff_forall_even_degree]
  rintro (v | c) _
  · rw [D.torsoGraph_degree_inl t v]
    exact (G.toGraph.isEven_iff_forall_even_degree.mp heven) v.1 (by simp)
  · rw [D.torsoGraph_degree_inr t c]
    exact even_ncard_edgeCut_of_isEven heven (D.compUnion t c.1)

private def mapInduceWalk {T : SimpleGraph I} {t : I} :
    ∀ {a b : {x : I // x ≠ t}}, (T.induce {x : I | x ≠ t}).Walk a b → T.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons h w => .cons (SimpleGraph.induce_adj.mp h) (mapInduceWalk w)

private theorem support_mapInduceWalk {T : SimpleGraph I} {t : I} {a b : {x : I // x ≠ t}}
    (w : (T.induce {x : I | x ≠ t}).Walk a b) :
    (mapInduceWalk w).support = w.support.map Subtype.val := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [mapInduceWalk, SimpleGraph.Walk.support_cons, List.map_cons, ih]

private theorem mapInduceWalk_isPath {T : SimpleGraph I} {t : I} {a b : {x : I // x ≠ t}}
    {w : (T.induce {x : I | x ≠ t}).Walk a b} (hw : w.IsPath) :
    (mapInduceWalk w).IsPath :=
  SimpleGraph.Walk.IsPath.mk' (by
    rw [support_mapInduceWalk]
    exact hw.support_nodup.map Subtype.val_injective)

private theorem not_mem_support_mapInduceWalk {T : SimpleGraph I} {t : I} {a b : {x : I // x ≠ t}}
    (w : (T.induce {x : I | x ≠ t}).Walk a b) :
    t ∉ (mapInduceWalk w).support := by
  rw [support_mapInduceWalk]
  intro hmem
  rcases List.mem_map.mp hmem with ⟨z, -, hzt⟩
  exact z.2 hzt

/-- In the underlying tree `D.tree`, each connected component `C` of `D.tree \ {t}` contains a
unique neighbor of `t` in `D.tree`. -/
theorem existsUnique_adj_of_connectedComponent (D : TreeCutDecomposition G I) (t : I)
    (C : (D.tree.induce {s : I | s ≠ t}).ConnectedComponent) :
    ∃! s : D.tree.neighborSet t,
      (D.tree.induce {x : I | x ≠ t}).connectedComponentMk
        ⟨s.1, (D.tree.ne_of_adj s.2).symm⟩ = C := by
  classical
  rcases C.exists_rep with ⟨⟨u, hu⟩, rfl⟩
  rcases (D.isTree.existsUnique_path t u).exists with ⟨p, hp⟩
  cases p with
  | nil => exact absurd rfl hu
  | @cons _ s _ hadj q =>
    have hs : s ≠ t := (D.tree.ne_of_adj hadj).symm
    have htq : t ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hq_mem : ∀ x ∈ q.support, x ≠ t := fun x hx hxt ↦ htq (hxt ▸ hx)
    have hreach : (D.tree.induce {x : I | x ≠ t}).Reachable ⟨s, hs⟩ ⟨u, hu⟩ :=
      ⟨q.induce {x : I | x ≠ t} hq_mem⟩
    refine ⟨⟨s, hadj⟩, SimpleGraph.ConnectedComponent.eq.mpr hreach, ?_⟩
    rintro ⟨s', hs'⟩ hcomp
    have hreach' : (D.tree.induce {x : I | x ≠ t}).Reachable
        ⟨s', (D.tree.ne_of_adj hs').symm⟩ ⟨s, hs⟩ :=
      SimpleGraph.ConnectedComponent.eq.mp (hcomp.trans (SimpleGraph.ConnectedComponent.eq.mpr
        hreach).symm)
    rcases hreach' with ⟨w⟩
    let w' := w.toPath
    let q' : D.tree.Walk s' s := mapInduceWalk w'.1
    have hq'_path : q'.IsPath := mapInduceWalk_isPath w'.2
    have htq' : t ∉ q'.support := not_mem_support_mapInduceWalk w'.1
    have hs'_adj : D.tree.Adj t s' := hs'
    have hp₁ : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
      SimpleGraph.Walk.IsPath.nil.cons (by simp [hs.symm])
    have hp₂ : (SimpleGraph.Walk.cons hs'_adj q').IsPath := hq'_path.cons htq'
    have heq : SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil =
        SimpleGraph.Walk.cons hs'_adj q' :=
      congrArg Subtype.val
        ((D.isTree.isAcyclic.subsingleton_path t s).elim ⟨_, hp₁⟩ ⟨_, hp₂⟩)
    have hlen : q'.length = 0 := by
      have h := congrArg SimpleGraph.Walk.length heq
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h
      omega
    exact Subtype.ext (SimpleGraph.Walk.eq_of_length_eq_zero hlen)

/-- Bijection between connected components of `D.tree \ {t}` and neighbors of `t` in `D.tree`,
sending each component to the unique neighbor of `t` lying in it. -/
noncomputable def compEquivNeighbor (D : TreeCutDecomposition G I) (t : I) :
    (D.tree.induce {s : I | s ≠ t}).ConnectedComponent ≃ D.tree.neighborSet t :=
  (Equiv.ofBijective
    (fun s : D.tree.neighborSet t ↦
      (D.tree.induce {x : I | x ≠ t}).connectedComponentMk
        ⟨s.1, (D.tree.ne_of_adj s.2).symm⟩)
    ⟨fun _ _ h ↦
      (D.existsUnique_adj_of_connectedComponent t _).unique h rfl,
     fun C ↦ (D.existsUnique_adj_of_connectedComponent t C).exists⟩).symm

/-- The inverse of `D.compEquivNeighbor t` sends each neighbor `s` of `t` to its connected
component in `D.tree \ {t}`. -/
@[simp]
theorem compEquivNeighbor_symm_apply (D : TreeCutDecomposition G I) (t : I)
    (s : D.tree.neighborSet t) :
    (D.compEquivNeighbor t).symm s =
      (D.tree.induce {x : I | x ≠ t}).connectedComponentMk
        ⟨s.1, (D.tree.ne_of_adj s.2).symm⟩ := by
  rfl

/-- A node `u ≠ t` lies in the connected component of `D.tree \ {t}` corresponding to a neighbor
`s` of `t` if and only if deleting the tree edge `s(t, s)` separates `u` from `t`. -/
theorem connectedComponentMk_eq_iff_not_reachable
    (D : TreeCutDecomposition G I) (t : I) (s : D.tree.neighborSet t)
    (u : {x : I // x ≠ t}) :
    (D.tree.induce {x : I | x ≠ t}).connectedComponentMk u = (D.compEquivNeighbor t).symm s ↔
      ¬ (D.tree.deleteEdges {s(t, s.1)}).Reachable t u.1 := by
  classical
  have hs_adj : D.tree.Adj t s.1 := s.2
  constructor
  · intro hcomp hreach
    have hreach_ind : (D.tree.induce {x : I | x ≠ t}).Reachable
        ⟨s.1, (D.tree.ne_of_adj hs_adj).symm⟩ u :=
      SimpleGraph.ConnectedComponent.eq.mp hcomp.symm
    rcases hreach_ind with ⟨w₁⟩
    let p₁_ind := w₁.toPath
    let q₁ : D.tree.Walk s.1 u.1 := mapInduceWalk p₁_ind.1
    have hq₁_path : q₁.IsPath := mapInduceWalk_isPath p₁_ind.2
    have htq₁ : t ∉ q₁.support := not_mem_support_mapInduceWalk p₁_ind.1
    let p₁ : D.tree.Walk t u.1 := SimpleGraph.Walk.cons hs_adj q₁
    have hp₁ : p₁.IsPath := hq₁_path.cons htq₁
    rcases hreach with ⟨w₂⟩
    let p₂_del := w₂.toPath
    have hle : D.tree.deleteEdges {s(t, s.1)} ≤ D.tree := SimpleGraph.deleteEdges_le _
    let p₂ : D.tree.Walk t u.1 := p₂_del.1.mapLe hle
    have hp₂ : p₂.IsPath := by
      simp [p₂, SimpleGraph.Walk.mapLe]
    have heq : p₁ = p₂ :=
      congrArg Subtype.val
        ((D.isTree.isAcyclic.subsingleton_path t u.1).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
    have hmem₁ : s(t, s.1) ∈ p₁.edges := by simp [p₁]
    rw [heq] at hmem₁
    have hmem_del : s(t, s.1) ∈ p₂_del.1.edges := by
      simpa [p₂, SimpleGraph.Walk.mapLe] using hmem₁
    have hedge := p₂_del.1.edges_subset_edgeSet hmem_del
    simp [SimpleGraph.edgeSet_deleteEdges] at hedge
  · intro hnot
    by_contra hne
    let C := (D.tree.induce {x : I | x ≠ t}).connectedComponentMk u
    let s' := D.compEquivNeighbor t C
    have hs'_adj : D.tree.Adj t s'.1 := s'.2
    have hs'_ne : s' ≠ s := by
      intro hss'
      apply hne
      have := (D.compEquivNeighbor t).symm_apply_apply C
      rw [← hss']
      exact this.symm
    have hC_eq : (D.compEquivNeighbor t).symm s' = C :=
      (D.compEquivNeighbor t).symm_apply_apply C
    have hreach_ind : (D.tree.induce {x : I | x ≠ t}).Reachable
        ⟨s'.1, (D.tree.ne_of_adj hs'_adj).symm⟩ u :=
      SimpleGraph.ConnectedComponent.eq.mp hC_eq
    rcases hreach_ind with ⟨w⟩
    let q : D.tree.Walk s'.1 u.1 := mapInduceWalk w
    have htq : t ∉ q.support := not_mem_support_mapInduceWalk w
    let p : D.tree.Walk t u.1 := SimpleGraph.Walk.cons hs'_adj q
    have hnot_edge : s(t, s.1) ∉ p.edges := by
      dsimp only [p]
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      rintro (heq | hmem)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨-, hss⟩ | ⟨hts, -⟩
        · exact hs'_ne (Subtype.ext hss.symm)
        · exact D.tree.ne_of_adj hs'_adj hts
      · exact htq (q.mem_support_of_mem_edges hmem (Sym2.mem_mk_left t s.1))
    exact hnot ⟨p.toDeleteEdge s(t, s.1) hnot_edge⟩

/-- Every new vertex of `D.torsoGraph t` has degree at most `w` if and only if every tree edge
incident to `t` has adhesion `|δ_G(V_K)| ≤ w`. -/
theorem forall_degree_inr_le_iff_adhesion_le (D : TreeCutDecomposition G I) (t : I) (w : ℕ) :
    (∀ c, (D.torsoGraph t).degree (Sum.inr c) ≤ w) ↔
      ∀ s : D.tree.neighborSet t,
        (G.toGraph.edgeCut (D.compUnion t ((D.compEquivNeighbor t).symm s))).ncard ≤ w := by
  constructor
  · intro h s
    by_cases hne : (D.compUnion t ((D.compEquivNeighbor t).symm s)).Nonempty
    · rw [← D.torsoGraph_degree_inr t ⟨(D.compEquivNeighbor t).symm s, hne⟩]
      exact h ⟨(D.compEquivNeighbor t).symm s, hne⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Graph.edgeCut_empty, Set.ncard_empty]
      exact Nat.zero_le w
  · intro h c
    rw [D.torsoGraph_degree_inr t c]
    have hspec := h (D.compEquivNeighbor t c.1)
    simpa only [Equiv.symm_apply_apply] using hspec

end TreeCutDecomposition

end TreeCutDecomposition

/-! ### Internal edges and bag certificates -/

section BagCertificate

variable (G : SerreGraph.{u, v})

/-- The set of undirected edges of `G` with both endpoints in `B`. -/
def internalEdgeSet (B : Set G.V) : Set G.Edge :=
  {e : G.Edge | ∃ u ∈ B, ∃ v ∈ B, G.toGraph.IsLink e u v}

/-- Definitional unfolding of `PaperLib.SerreGraph.internalEdgeSet`. -/
theorem internalEdgeSet_def (B : Set G.V) :
    internalEdgeSet G B = {e : G.Edge | ∃ u ∈ B, ∃ v ∈ B, G.toGraph.IsLink e u v} := (rfl)

/-- Membership characterization of `PaperLib.SerreGraph.internalEdgeSet`. -/
@[grind =]
theorem mem_internalEdgeSet_iff (B : Set G.V) (e : G.Edge) :
    e ∈ internalEdgeSet G B ↔ ∃ u ∈ B, ∃ v ∈ B, G.toGraph.IsLink e u v := Iff.rfl

/-- An undirected edge represented by a dart `d` belongs to `internalEdgeSet G B` if and only if
both `G.src d` and `G.tgt d` belong to `B`. -/
@[grind =]
theorem edge_mem_internalEdgeSet_iff (B : Set G.V) (d : G.E) :
    G.edge d ∈ internalEdgeSet G B ↔ G.src d ∈ B ∧ G.tgt d ∈ B := by
  rw [mem_internalEdgeSet_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [toGraph_isLink, edgeEnds_edge, Sym2.eq_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  · rintro ⟨hs, ht⟩
    exact ⟨G.src d, hs, G.tgt d, ht, by simp⟩

/-- The empty vertex set has no internal edges. -/
@[simp, grind =]
theorem internalEdgeSet_empty : internalEdgeSet G ∅ = ∅ := by
  ext e
  simp [mem_internalEdgeSet_iff]

/-- The full vertex set `Set.univ` has all undirected edges as internal edges. -/
@[simp, grind =]
theorem internalEdgeSet_univ : internalEdgeSet G Set.univ = Set.univ := by
  ext e
  induction e using Edge.ind with
  | h d =>
    rw [edge_mem_internalEdgeSet_iff G]
    simp

/-- The edge cut of `B` and the internal edge set of `B` are disjoint. -/
theorem disjoint_edgeCut_internalEdgeSet (B : Set G.V) :
    Disjoint (G.toGraph.edgeCut B) (internalEdgeSet G B) := by
  rw [Set.disjoint_left]
  intro e hcut hint
  rcases Graph.mem_edgeCut_iff.mp hcut with ⟨u, v, huv, -, hv⟩
  rcases (mem_internalEdgeSet_iff G B e).mp hint with ⟨a, ha, b, hb, hab⟩
  rcases huv.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hv hb
  · exact hv ha

/-- A tuple `(X, γ')` is a certificate for a bag `B ⊆ V(G)` in a `Γ`-labeled graph `(G, γ)` if
`δ(B) ⊆ X ⊆ δ(B) ∪ E(B)`, `γ'` is switching equivalent to `γ`, and the `γ'`-labels of orientations
of edges in `E(B) \ X` generate a proper subgroup of `Γ`. -/
def IsBagCertificate {Γ : Type w} [Group Γ] (γ : G.E → Γ) (B : Set G.V) (X : Set G.Edge)
    (γ' : G.E → Γ) : Prop :=
  G.toGraph.edgeCut B ⊆ X ∧
    X ⊆ G.toGraph.edgeCut B ∪ internalEdgeSet G B ∧
    G.IsSwitchingEquiv γ γ' ∧
    Subgroup.closure {g : Γ | ∃ d : G.E, G.edge d ∈ internalEdgeSet G B \ X ∧ γ' d = g} ≠ ⊤

/-- Definitional unfolding of `PaperLib.SerreGraph.IsBagCertificate`. -/
theorem isBagCertificate_def {Γ : Type w} [Group Γ] (γ : G.E → Γ) (B : Set G.V) (X : Set G.Edge)
    (γ' : G.E → Γ) :
    IsBagCertificate G γ B X γ' =
      (G.toGraph.edgeCut B ⊆ X ∧
        X ⊆ G.toGraph.edgeCut B ∪ internalEdgeSet G B ∧
        G.IsSwitchingEquiv γ γ' ∧
        Subgroup.closure
          {g : Γ | ∃ d : G.E, G.edge d ∈ internalEdgeSet G B \ X ∧ γ' d = g} ≠ ⊤) :=
  (rfl)

/-- Logical characterization of `PaperLib.SerreGraph.IsBagCertificate`. -/
@[grind =]
theorem isBagCertificate_iff {Γ : Type w} [Group Γ] (γ : G.E → Γ) (B : Set G.V) (X : Set G.Edge)
    (γ' : G.E → Γ) :
    IsBagCertificate G γ B X γ' ↔
      G.toGraph.edgeCut B ⊆ X ∧
        X ⊆ G.toGraph.edgeCut B ∪ internalEdgeSet G B ∧
        G.IsSwitchingEquiv γ γ' ∧
        Subgroup.closure
          {g : Γ | ∃ d : G.E, G.edge d ∈ internalEdgeSet G B \ X ∧ γ' d = g} ≠ ⊤ :=
  Iff.rfl

/-- The value `|δ(B)| + 2 |X ∩ E(B)|` of a certificate edge set `X` for a bag `B`. -/
noncomputable def bagCertificateVal (B : Set G.V) (X : Set G.Edge) : ℕ :=
  (G.toGraph.edgeCut B).ncard + 2 * (X ∩ internalEdgeSet G B).ncard

/-- Definitional unfolding of `PaperLib.SerreGraph.bagCertificateVal`. -/
theorem bagCertificateVal_def (B : Set G.V) (X : Set G.Edge) :
    bagCertificateVal G B X =
      (G.toGraph.edgeCut B).ncard + 2 * (X ∩ internalEdgeSet G B).ncard := (rfl)

/-- The certificate value is monotone in `X` when `X₂ ∩ E(B)` is finite. -/
theorem bagCertificateVal_mono {B : Set G.V} {X₁ X₂ : Set G.Edge} (hsub : X₁ ⊆ X₂)
    (hfin : (X₂ ∩ internalEdgeSet G B).Finite) :
    bagCertificateVal G B X₁ ≤ bagCertificateVal G B X₂ := by
  rw [bagCertificateVal_def, bagCertificateVal_def]
  have hnc : (X₁ ∩ internalEdgeSet G B).ncard ≤ (X₂ ∩ internalEdgeSet G B).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub) hfin
  omega

/-- Enlarging `X` within `δ(B) ∪ E(B)` preserves `IsBagCertificate`. -/
theorem isBagCertificate_of_subset {Γ : Type w} [Group Γ] {γ γ' : G.E → Γ} {B : Set G.V}
    {X₁ X₂ : Set G.Edge} (hcert : IsBagCertificate G γ B X₁ γ') (hsub : X₁ ⊆ X₂)
    (hupper : X₂ ⊆ G.toGraph.edgeCut B ∪ internalEdgeSet G B) :
    IsBagCertificate G γ B X₂ γ' := by
  rcases (isBagCertificate_iff G γ B X₁ γ').mp hcert with ⟨hcut, -, hsw, hne⟩
  refine ⟨hcut.trans hsub, hupper, hsw, ?_⟩
  intro htop
  apply hne
  rw [eq_top_iff, ← htop]
  refine Subgroup.closure_mono ?_
  rintro g ⟨d, ⟨hdB, hdX₂⟩, rfl⟩
  exact ⟨d, ⟨hdB, fun hdX₁ ↦ hdX₂ (hsub hdX₁)⟩, rfl⟩

/-- When `Γ` is nontrivial, `(∅, γ)` is a certificate for the empty bag `∅` of value `0`. -/
theorem isBagCertificate_empty_bag {Γ : Type w} [Group Γ] [Nontrivial Γ] (γ : G.E → Γ) :
    IsBagCertificate G γ ∅ ∅ γ := by
  have hcut : G.toGraph.edgeCut ∅ = ∅ := by
    ext e
    simp
  refine ⟨by rw [hcut], Set.empty_subset _, IsSwitchingEquiv.refl G γ, ?_⟩
  have hempty : {g : Γ | ∃ d : G.E, G.edge d ∈ internalEdgeSet G ∅ \ ∅ ∧ γ d = g} = ∅ := by
    ext g
    simp
  rw [hempty, Subgroup.closure_empty]
  exact bot_ne_top

/-- The empty bag with empty edge set has certificate value `0`. -/
@[simp, grind =]
theorem bagCertificateVal_empty_bag : bagCertificateVal G ∅ ∅ = 0 := by
  have hcut : G.toGraph.edgeCut ∅ = ∅ := by
    ext e
    simp
  rw [bagCertificateVal_def, hcut, Set.empty_inter, Set.ncard_empty, mul_zero, add_zero]

private theorem ncard_eq_edgeCut_add_inter_of_isBagCertificate [Finite G.Edge]
    {Γ : Type w} [Group Γ] {γ γ' : G.E → Γ} {B : Set G.V} {X : Set G.Edge}
    (h : IsBagCertificate G γ B X γ') :
    X.ncard = (G.toGraph.edgeCut B).ncard + (X ∩ internalEdgeSet G B).ncard := by
  have hX : X = G.toGraph.edgeCut B ∪ (X ∩ internalEdgeSet G B) := by
    ext e
    constructor
    · intro he
      rcases h.2.1 he with hcut | hint
      · exact Or.inl hcut
      · exact Or.inr ⟨he, hint⟩
    · rintro (hcut | ⟨he, -⟩)
      · exact h.1 hcut
      · exact he
  have hdisj : Disjoint (G.toGraph.edgeCut B) (X ∩ internalEdgeSet G B) :=
    (disjoint_edgeCut_internalEdgeSet G B).mono_right Set.inter_subset_right
  conv_lhs => rw [hX]
  exact Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)

/-- Every bag certificate edge set `X` has cardinality at least `|δ(B)|`. -/
theorem ncard_edgeCut_le_of_isBagCertificate [Finite G.Edge] {Γ : Type w} [Group Γ]
    {γ γ' : G.E → Γ} {B : Set G.V} {X : Set G.Edge} (h : IsBagCertificate G γ B X γ') :
    (G.toGraph.edgeCut B).ncard ≤ X.ncard :=
  Set.ncard_le_ncard h.1 (Set.toFinite X)

/-- Every bag certificate edge set `X` has cardinality at most its certificate value. -/
theorem ncard_le_bagCertificateVal [Finite G.Edge] {Γ : Type w} [Group Γ]
    {γ γ' : G.E → Γ} {B : Set G.V} {X : Set G.Edge} (h : IsBagCertificate G γ B X γ') :
    X.ncard ≤ bagCertificateVal G B X := by
  have hcard := ncard_eq_edgeCut_add_inter_of_isBagCertificate G h
  rw [bagCertificateVal_def]
  omega

/-- The certificate value of a bag certificate edge set `X` is at most `2 * |X|`. -/
theorem bagCertificateVal_le_two_mul_ncard [Finite G.Edge] {Γ : Type w} [Group Γ]
    {γ γ' : G.E → Γ} {B : Set G.V} {X : Set G.Edge} (h : IsBagCertificate G γ B X γ') :
    bagCertificateVal G B X ≤ 2 * X.ncard := by
  have hcard := ncard_eq_edgeCut_add_inter_of_isBagCertificate G h
  rw [bagCertificateVal_def]
  omega

/-- Bag certificates are invariant under replacing the base gain labeling by a
switching-equivalent labeling. -/
theorem isBagCertificate_congr_gain {Γ : Type w} [Group Γ] {γ₁ γ₂ γ' : G.E → Γ}
    {B : Set G.V} {X : Set G.Edge} (hsw : G.IsSwitchingEquiv γ₁ γ₂) :
    IsBagCertificate G γ₁ B X γ' ↔ IsBagCertificate G γ₂ B X γ' := by
  simp only [isBagCertificate_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, hsw.symm.trans h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, hsw.trans h3, h4⟩⟩

/-- Over a trivial (subsingleton) group `Γ`, no bag can admit a bag certificate because `Γ` has
no proper subgroup. -/
theorem not_isBagCertificate_of_subsingleton {Γ : Type w} [Group Γ] [Subsingleton Γ]
    (γ γ' : G.E → Γ) (B : Set G.V) (X : Set G.Edge) :
    ¬ IsBagCertificate G γ B X γ' := by
  intro hcert
  apply hcert.2.2.2
  rw [eq_top_iff]
  intro g _
  rw [Subsingleton.elim g 1]
  exact Subgroup.one_mem _

end BagCertificate

/-! ### Tree-cut immersion structure predicate -/

section ImmersionStructure

namespace TreeCutDecomposition

variable {G : SerreGraph.{u, v}} {I : Type w}

/-- A bag `D.bag t` has a small torso with parameters `(nBound, degBound)` if its torso contains
at most `nBound` vertices of degree strictly exceeding `degBound`, and every new vertex of the
torso has degree at most `degBound`. -/
def BagHasSmallTorso (D : TreeCutDecomposition G I) (t : I) (nBound degBound : ℕ) : Prop :=
  {x : D.TorsoVertex t | degBound < (D.torsoGraph t).degree x}.ncard ≤ nBound ∧
    ∀ c, (D.torsoGraph t).degree (Sum.inr c) ≤ degBound

/-- Definitional unfolding of `TreeCutDecomposition.BagHasSmallTorso`. -/
theorem bagHasSmallTorso_def (D : TreeCutDecomposition G I) (t : I) (nBound degBound : ℕ) :
    D.BagHasSmallTorso t nBound degBound =
      ({x : D.TorsoVertex t | degBound < (D.torsoGraph t).degree x}.ncard ≤ nBound ∧
        ∀ c, (D.torsoGraph t).degree (Sum.inr c) ≤ degBound) := (rfl)

/-- Logical characterization of `TreeCutDecomposition.BagHasSmallTorso`. -/
@[grind =]
theorem bagHasSmallTorso_iff (D : TreeCutDecomposition G I) (t : I) (nBound degBound : ℕ) :
    D.BagHasSmallTorso t nBound degBound ↔
      {x : D.TorsoVertex t | degBound < (D.torsoGraph t).degree x}.ncard ≤ nBound ∧
        ∀ c, (D.torsoGraph t).degree (Sum.inr c) ≤ degBound := Iff.rfl

/-- `BagHasSmallTorso` is monotone in both `nBound` and `degBound` when `G.V` is finite. -/
theorem BagHasSmallTorso.mono [Finite G.V] {D : TreeCutDecomposition G I} {t : I}
    {n₁ n₂ d₁ d₂ : ℕ} (h : D.BagHasSmallTorso t n₁ d₁) (hn : n₁ ≤ n₂) (hd : d₁ ≤ d₂) :
    D.BagHasSmallTorso t n₂ d₂ := by
  have : Finite (D.TorsoVertex t) := D.finite_torsoVertex t
  refine ⟨?_, fun c ↦ (h.2 c).trans hd⟩
  have hsub : {x : D.TorsoVertex t | d₂ < (D.torsoGraph t).degree x} ⊆
      {x : D.TorsoVertex t | d₁ < (D.torsoGraph t).degree x} :=
    fun _ hx ↦ lt_of_le_of_lt hd hx
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (h.1.trans hn)

end TreeCutDecomposition

/-- A `Γ`-labeled Serre graph `(G, γ)` has the tree-cut immersion structure with parameters
`(nBound, degBound, certBound)` if there exist a finite tree-cut decomposition `D` of `G` and a
switching-equivalent labeling `γ'` such that every bag either has a small torso with parameters
`(nBound, degBound)` or admits a bag certificate `(X, γ')` of value at most `certBound`. -/
def HasTreeCutImmersionStructure (G : SerreGraph.{u, v}) {Γ : Type w} [Group Γ]
    (γ : G.E → Γ) (nBound degBound certBound : ℕ) : Prop :=
  ∃ (I : Type) (_ : Finite I) (D : TreeCutDecomposition G I) (γ' : G.E → Γ),
    G.IsSwitchingEquiv γ γ' ∧
      ∀ t : I, D.BagHasSmallTorso t nBound degBound ∨
        ∃ X : Set G.Edge, IsBagCertificate G γ (D.bag t) X γ' ∧
          bagCertificateVal G (D.bag t) X ≤ certBound

/-- Definitional unfolding of `PaperLib.SerreGraph.HasTreeCutImmersionStructure`. -/
theorem hasTreeCutImmersionStructure_def (G : SerreGraph.{u, v}) {Γ : Type w} [Group Γ]
    (γ : G.E → Γ) (nBound degBound certBound : ℕ) :
    HasTreeCutImmersionStructure G γ nBound degBound certBound =
      ∃ (I : Type) (_ : Finite I) (D : TreeCutDecomposition G I) (γ' : G.E → Γ),
        G.IsSwitchingEquiv γ γ' ∧
          ∀ t : I, D.BagHasSmallTorso t nBound degBound ∨
            ∃ X : Set G.Edge, IsBagCertificate G γ (D.bag t) X γ' ∧
              bagCertificateVal G (D.bag t) X ≤ certBound := (rfl)

/-- Logical characterization of `PaperLib.SerreGraph.HasTreeCutImmersionStructure`. -/
@[grind =]
theorem hasTreeCutImmersionStructure_iff (G : SerreGraph.{u, v}) {Γ : Type w} [Group Γ]
    (γ : G.E → Γ) (nBound degBound certBound : ℕ) :
    HasTreeCutImmersionStructure G γ nBound degBound certBound ↔
      ∃ (I : Type) (_ : Finite I) (D : TreeCutDecomposition G I) (γ' : G.E → Γ),
        G.IsSwitchingEquiv γ γ' ∧
          ∀ t : I, D.BagHasSmallTorso t nBound degBound ∨
            ∃ X : Set G.Edge, IsBagCertificate G γ (D.bag t) X γ' ∧
              bagCertificateVal G (D.bag t) X ≤ certBound := Iff.rfl

/-- `HasTreeCutImmersionStructure` is monotone in `(nBound, degBound, certBound)` when `G.V` is
finite. -/
theorem HasTreeCutImmersionStructure.mono {G : SerreGraph.{u, v}} [Finite G.V]
    {Γ : Type w} [Group Γ] {γ : G.E → Γ} {n₁ n₂ d₁ d₂ c₁ c₂ : ℕ}
    (h : HasTreeCutImmersionStructure G γ n₁ d₁ c₁)
    (hn : n₁ ≤ n₂) (hd : d₁ ≤ d₂) (hc : c₁ ≤ c₂) :
    HasTreeCutImmersionStructure G γ n₂ d₂ c₂ := by
  rcases h with ⟨I, hI, D, γ', hsw, hbags⟩
  refine ⟨I, hI, D, γ', hsw, fun t ↦ ?_⟩
  rcases hbags t with hsmall | ⟨X, hcert, hval⟩
  · exact Or.inl (hsmall.mono hn hd)
  · exact Or.inr ⟨X, hcert, hval.trans hc⟩

/-- `HasTreeCutImmersionStructure` is invariant under switching equivalence of the gain
labeling. -/
theorem HasTreeCutImmersionStructure.congr_gain {G : SerreGraph.{u, v}} {Γ : Type w} [Group Γ]
    {γ₁ γ₂ : G.E → Γ} {nBound degBound certBound : ℕ} (hsw : G.IsSwitchingEquiv γ₁ γ₂) :
    HasTreeCutImmersionStructure G γ₁ nBound degBound certBound ↔
      HasTreeCutImmersionStructure G γ₂ nBound degBound certBound := by
  simp only [hasTreeCutImmersionStructure_iff]
  constructor <;> rintro ⟨I, hI, D, γ', hγ', hbags⟩
  · refine ⟨I, hI, D, γ', hsw.symm.trans hγ', fun t ↦ (hbags t).imp id ?_⟩
    rintro ⟨X, hcert, hval⟩
    exact ⟨X, (isBagCertificate_congr_gain G hsw).mp hcert, hval⟩
  · refine ⟨I, hI, D, γ', hsw.trans hγ', fun t ↦ (hbags t).imp id ?_⟩
    rintro ⟨X, hcert, hval⟩
    exact ⟨X, (isBagCertificate_congr_gain G hsw).mpr hcert, hval⟩

/-- Any finite `Γ`-labeled Serre graph with `2 * |E(G)| ≤ w` admits the tree-cut immersion
structure with parameters `(n, w, c)` via the trivial single-bag decomposition. -/
theorem hasTreeCutImmersionStructure_of_two_mul_ncard_edgeSet_le {G : SerreGraph.{u, v}}
    [Finite G.V] [Finite G.E] {Γ : Type w} [Group Γ] (γ : G.E → Γ) {n w c : ℕ}
    (hE : 2 * G.toGraph.edgeSet.ncard ≤ w) :
    HasTreeCutImmersionStructure G γ n w c := by
  have _ : Finite G.Edge := Finite.of_surjective G.edge G.edge_surjective
  have _ : Finite G.toGraph.edgeSet := inferInstance
  have _ : Finite G.toGraph.vertexSet := inferInstance
  refine ⟨PUnit, inferInstance, TreeCutDecomposition.trivial G, γ,
    IsSwitchingEquiv.refl G γ, fun t ↦ Or.inl ?_⟩
  have hno_comp :
      ∀ _c' : {C : ((TreeCutDecomposition.trivial G).tree.induce
          {s : PUnit | s ≠ t}).ConnectedComponent //
          ((TreeCutDecomposition.trivial G).compUnion t C).Nonempty}, False := by
    intro c'
    rcases c'.1.exists_rep with ⟨⟨s, hs⟩, -⟩
    exact hs (Subsingleton.elim s t)
  refine ⟨?_, fun c' ↦ (hno_comp c').elim⟩
  have hempty :
      {x : (TreeCutDecomposition.trivial G).TorsoVertex t |
        w < ((TreeCutDecomposition.trivial G).torsoGraph t).degree x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    rcases x with v | c'
    · rw [(TreeCutDecomposition.trivial G).torsoGraph_degree_inl t v]
      have hfinV : G.toGraph.vertexSet.Finite := Set.toFinite G.toGraph.vertexSet
      have hle_sum :
          G.toGraph.degree v.1 ≤ ∑ u ∈ hfinV.toFinset, G.toGraph.degree u :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (hfinV.mem_toFinset.mpr (by simp))
      have hsum :
          ∑ u ∈ hfinV.toFinset, G.toGraph.degree u = 2 * G.toGraph.edgeSet.ncard :=
        G.toGraph.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
      exact (hle_sum.trans hsum.le).trans hE
    · exact (hno_comp c').elim
  rw [hempty, Set.ncard_empty]
  exact Nat.zero_le n

/-- Canonical statement of the excluded group-labeled immersion structure property for
`2`-edge-connected finite group-labeled graphs: for every finite group `Γ`, positive integers
`k` and `n`, and `t = 4 * k * n * |Γ| ^ (6 + ⌊log₂ |Γ|⌋)`, every finite `2`-edge-connected
`Γ`-labeled graph `(G, γG)` that excludes an immersion of some `n`-vertex finite `Γ`-labeled graph
`(H', γH')` of maximum degree at most `k` admits the tree-cut immersion structure
`HasTreeCutImmersionStructure` with parameters `(n * |Γ|, t, t)`. -/
def ExcludedImmersionStructureStatement : Prop :=
  ∀ (Γ : Type w) [Group Γ] [Fintype Γ] (k n : ℕ), 1 ≤ k → 1 ≤ n →
    let t : ℕ := 4 * k * n * Fintype.card Γ ^ (6 + Nat.log 2 (Fintype.card Γ))
    ∀ (G : SerreGraph.{u, v}) [Fintype G.V] [Fintype G.E]
      (γG : G.E → Γ), G.IsGainAssignment γG →
      G.toGraph.IsEdgeConnected 2 →
      (∃ (H' : SerreGraph.{u', v'}) (_ : Fintype H'.V) (_ : Fintype H'.E)
          (γH' : H'.E → Γ),
          H'.IsGainAssignment γH' ∧
          Fintype.card H'.V = n ∧
          (∀ v : H'.V, H'.toGraph.degree v ≤ k) ∧
          ¬ HasGainImmersion H' G γH' γG) →
      HasTreeCutImmersionStructure G γG (n * Fintype.card Γ) t t

/-- Definitional unfolding of `PaperLib.SerreGraph.ExcludedImmersionStructureStatement`. -/
theorem excludedImmersionStructureStatement_def :
    ExcludedImmersionStructureStatement.{u, v, u', v', w} =
      (∀ (Γ : Type w) [Group Γ] [Fintype Γ] (k n : ℕ), 1 ≤ k → 1 ≤ n →
        let t : ℕ := 4 * k * n * Fintype.card Γ ^ (6 + Nat.log 2 (Fintype.card Γ))
        ∀ (G : SerreGraph.{u, v}) [Fintype G.V] [Fintype G.E]
          (γG : G.E → Γ), G.IsGainAssignment γG →
          G.toGraph.IsEdgeConnected 2 →
          (∃ (H' : SerreGraph.{u', v'}) (_ : Fintype H'.V) (_ : Fintype H'.E)
              (γH' : H'.E → Γ),
              H'.IsGainAssignment γH' ∧
              Fintype.card H'.V = n ∧
              (∀ v : H'.V, H'.toGraph.degree v ≤ k) ∧
              ¬ HasGainImmersion H' G γH' γG) →
          HasTreeCutImmersionStructure G γG (n * Fintype.card Γ) t t) := (rfl)

/-- Characterization of `PaperLib.SerreGraph.ExcludedImmersionStructureStatement`. -/
theorem excludedImmersionStructureStatement_iff :
    ExcludedImmersionStructureStatement.{u, v, u', v', w} ↔
      ∀ (Γ : Type w) [Group Γ] [Fintype Γ] (k n : ℕ), 1 ≤ k → 1 ≤ n →
        let t : ℕ := 4 * k * n * Fintype.card Γ ^ (6 + Nat.log 2 (Fintype.card Γ))
        ∀ (G : SerreGraph.{u, v}) [Fintype G.V] [Fintype G.E]
          (γG : G.E → Γ), G.IsGainAssignment γG →
          G.toGraph.IsEdgeConnected 2 →
          (∃ (H' : SerreGraph.{u', v'}) (_ : Fintype H'.V) (_ : Fintype H'.E)
              (γH' : H'.E → Γ),
              H'.IsGainAssignment γH' ∧
              Fintype.card H'.V = n ∧
              (∀ v : H'.V, H'.toGraph.degree v ≤ k) ∧
              ¬ HasGainImmersion H' G γH' γG) →
          HasTreeCutImmersionStructure G γG (n * Fintype.card Γ) t t := Iff.rfl

end ImmersionStructure

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private def twoVertexLoopGraph : SerreGraph.{0, 0} where
  V := Fin 2
  E := Fin 2
  src := fun _ ↦ 0
  rev := fun d ↦ 1 - d
  rev_rev := by intro d; fin_cases d <;> rfl
  rev_ne := by intro d; fin_cases d <;> decide

private theorem twoVertexLoopGraph_nontrivial : Nontrivial twoVertexLoopGraph.V :=
  (inferInstance : Nontrivial (Fin 2))

private theorem twoVertexLoopGraph_finiteV : Finite twoVertexLoopGraph.V :=
  (inferInstance : Finite (Fin 2))

private theorem twoVertexLoopGraph_finiteE : Finite twoVertexLoopGraph.E :=
  (inferInstance : Finite (Fin 2))

private theorem twoVertexLoopGraph_finiteEdge : Finite twoVertexLoopGraph.Edge := by
  have : Finite twoVertexLoopGraph.E := twoVertexLoopGraph_finiteE
  exact Finite.of_surjective twoVertexLoopGraph.edge twoVertexLoopGraph.edge_surjective

private theorem twoVertexLoopGraph_switchGain_const (g : Multiplicative (ZMod 2))
    (η : twoVertexLoopGraph.V → Multiplicative (ZMod 2)) (d : twoVertexLoopGraph.E) :
    twoVertexLoopGraph.switchGain (fun _ ↦ g) η d = g := by
  rw [switchGain_apply]
  have hsrc : twoVertexLoopGraph.src d = (0 : Fin 2) := rfl
  have htgt : twoVertexLoopGraph.tgt d = (0 : Fin 2) := rfl
  rw [hsrc, htgt]
  rw [mul_comm _ (η (0 : Fin 2)), ← mul_assoc, mul_inv_cancel, one_mul]

private theorem multZMod2_eq_one_or_gen (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (Multiplicative.toAdd x) with h0 | h1
  · left
    exact Multiplicative.toAdd.injective (by simpa using h0)
  · right
    exact Multiplicative.toAdd.injective (by simpa using h1)

/-- Positive witness on a nontrivial graph (`Fin 2` vertices, one loop) and nontrivial group
(`Multiplicative (ZMod 2)`): the constant identity labeling admits a bag certificate on `Set.univ`
with `X = ∅`. -/
theorem exists_isBagCertificate_nontrivial :
    ∃ (G : SerreGraph.{0, 0}) (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ)
      (γ : G.E → Γ) (B : Set G.V) (X : Set G.Edge) (γ' : G.E → Γ),
      Nontrivial G.V ∧ IsBagCertificate G γ B X γ' := by
  refine ⟨twoVertexLoopGraph, Multiplicative (ZMod 2), inferInstance, inferInstance,
    1, Set.univ, ∅, 1, twoVertexLoopGraph_nontrivial, ?_⟩
  have hcut : twoVertexLoopGraph.toGraph.edgeCut Set.univ = ∅ := by
    ext e
    simp [Graph.mem_edgeCut_iff]
  refine ⟨by rw [hcut], Set.empty_subset _, IsSwitchingEquiv.refl _ _, ?_⟩
  have hsub : Subgroup.closure
      {g : Multiplicative (ZMod 2) |
        ∃ d : twoVertexLoopGraph.E,
          twoVertexLoopGraph.edge d ∈ internalEdgeSet twoVertexLoopGraph Set.univ \ ∅ ∧
            (1 : twoVertexLoopGraph.E → Multiplicative (ZMod 2)) d = g} ≤ ⊥ := by
    rw [Subgroup.closure_le]
    rintro g ⟨d, -, rfl⟩
    exact Subgroup.one_mem ⊥
  intro htop
  rw [htop] at hsub
  exact bot_ne_top (top_unique hsub)

/-- Negative witness on a nontrivial graph (`Fin 2` vertices, one loop) and nontrivial group
(`Multiplicative (ZMod 2)`): a loop labeled by the generator of `ZMod 2` cannot be certified on
`Set.univ` with `X = ∅` under any switching-equivalent labeling. -/
theorem exists_not_isBagCertificate_nontrivial :
    ∃ (G : SerreGraph.{0, 0}) (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ)
      (γ : G.E → Γ) (B : Set G.V) (X : Set G.Edge),
      Nontrivial G.V ∧ ∀ γ', ¬ IsBagCertificate G γ B X γ' := by
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  refine ⟨twoVertexLoopGraph, Multiplicative (ZMod 2), inferInstance, inferInstance,
    fun _ ↦ g₁, Set.univ, ∅, twoVertexLoopGraph_nontrivial, fun γ' hcert ↦ ?_⟩
  rcases hcert with ⟨-, -, ⟨η, rfl⟩, hne⟩
  let d₀ : twoVertexLoopGraph.E := (0 : Fin 2)
  have hg₁_mem : g₁ ∈ Subgroup.closure
      {g : Multiplicative (ZMod 2) |
        ∃ d : twoVertexLoopGraph.E,
          twoVertexLoopGraph.edge d ∈ internalEdgeSet twoVertexLoopGraph Set.univ \ ∅ ∧
            twoVertexLoopGraph.switchGain (fun _ ↦ g₁) η d = g} :=
    Subgroup.subset_closure ⟨d₀, ⟨by simp, Set.notMem_empty _⟩,
      twoVertexLoopGraph_switchGain_const g₁ η d₀⟩
  apply hne
  rw [eq_top_iff]
  intro x _
  rcases multZMod2_eq_one_or_gen x with rfl | rfl
  · exact Subgroup.one_mem _
  · exact hg₁_mem

/-- Positive witness for `HasTreeCutImmersionStructure` on a nontrivial graph (`Fin 2` vertices)
and nontrivial group (`Multiplicative (ZMod 2)`). -/
theorem exists_hasTreeCutImmersionStructure_nontrivial :
    ∃ (G : SerreGraph.{0, 0}) (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ) (γ : G.E → Γ),
      Nontrivial G.V ∧ HasTreeCutImmersionStructure G γ 0 2 0 := by
  refine ⟨twoVertexLoopGraph, Multiplicative (ZMod 2), inferInstance, inferInstance, 1,
    twoVertexLoopGraph_nontrivial, ?_⟩
  refine ⟨PUnit, inferInstance, TreeCutDecomposition.trivial twoVertexLoopGraph, 1,
    IsSwitchingEquiv.refl _ _, fun t ↦ Or.inr ⟨∅, ?_, ?_⟩⟩
  · have hcut : twoVertexLoopGraph.toGraph.edgeCut Set.univ = ∅ := by
      ext e
      simp [Graph.mem_edgeCut_iff]
    refine ⟨by rw [TreeCutDecomposition.trivial_bag, hcut], Set.empty_subset _,
      IsSwitchingEquiv.refl _ _, ?_⟩
    have hsub : Subgroup.closure
        {g : Multiplicative (ZMod 2) |
          ∃ d : twoVertexLoopGraph.E,
            twoVertexLoopGraph.edge d ∈
              internalEdgeSet twoVertexLoopGraph ((TreeCutDecomposition.trivial _).bag t) \ ∅ ∧
              (1 : twoVertexLoopGraph.E → Multiplicative (ZMod 2)) d = g} ≤ ⊥ := by
      rw [Subgroup.closure_le]
      rintro g ⟨d, -, rfl⟩
      exact Subgroup.one_mem ⊥
    intro htop
    rw [htop] at hsub
    exact bot_ne_top (top_unique hsub)
  · have hcut : twoVertexLoopGraph.toGraph.edgeCut Set.univ = ∅ := by
      ext e
      simp [Graph.mem_edgeCut_iff]
    rw [TreeCutDecomposition.trivial_bag, bagCertificateVal_def, hcut, Set.empty_inter,
      Set.ncard_empty, mul_zero, add_zero]

/-- Negative witness for `HasTreeCutImmersionStructure` on a nontrivial graph (`Fin 2` vertices,
one loop at `0` of degree `2`) and nontrivial group (`Multiplicative (ZMod 2)`): with bounds
`(0, 1, 0)`, the bag containing vertex `0` has a degree-`2` torso vertex and cannot certify the
generator-labeled loop without paying value `2`. -/
theorem exists_not_hasTreeCutImmersionStructure_nontrivial :
    ∃ (G : SerreGraph.{0, 0}) (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ) (γ : G.E → Γ),
      Nontrivial G.V ∧ ¬ HasTreeCutImmersionStructure G γ 0 1 0 := by
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  refine ⟨twoVertexLoopGraph, Multiplicative (ZMod 2), inferInstance, inferInstance,
    fun _ ↦ g₁, twoVertexLoopGraph_nontrivial, ?_⟩
  rintro ⟨I, _, D, γ', hsw, hbags⟩
  have : Finite twoVertexLoopGraph.V := twoVertexLoopGraph_finiteV
  have : Finite twoVertexLoopGraph.Edge := twoVertexLoopGraph_finiteEdge
  let v₀ : twoVertexLoopGraph.V := (0 : Fin 2)
  let d₀ : twoVertexLoopGraph.E := (0 : Fin 2)
  let t : I := D.bagIndex v₀
  have h0t : v₀ ∈ D.bag t := D.mem_bag_bagIndex v₀
  have hfin2 : ∀ d : Fin 2, d = 0 ∨ d = 1 - 0 := by decide
  rcases hbags t with hsmall | ⟨X, hcert, hval⟩
  · have hdeg0 : (D.torsoGraph t).degree (Sum.inl ⟨v₀, h0t⟩) = 2 := by
      rw [D.torsoGraph_degree_inl t ⟨v₀, h0t⟩]
      have hinc : twoVertexLoopGraph.toGraph.incidenceSet v₀ =
          {twoVertexLoopGraph.edge d₀} := by
        ext e
        induction e using Edge.ind with
        | h d =>
          simp only [Graph.mem_incidenceSet, Graph.Inc, toGraph_isLink, edgeEnds_edge,
            Set.mem_singleton_iff, edge_eq_iff]
          change (∃ y : Fin 2, s((0 : Fin 2), (0 : Fin 2)) = s((0 : Fin 2), y)) ↔
            (d : Fin 2) = (0 : Fin 2) ∨ (d : Fin 2) = (1 : Fin 2) - (0 : Fin 2)
          exact ⟨fun _ ↦ hfin2 d, fun _ ↦ ⟨0, rfl⟩⟩
      have hloop : twoVertexLoopGraph.toGraph.loopSet v₀ =
          {twoVertexLoopGraph.edge d₀} := by
        ext e
        induction e using Edge.ind with
        | h d =>
          simp only [Graph.mem_loopSet, Graph.IsLoopAt, toGraph_isLink, edgeEnds_edge,
            Set.mem_singleton_iff, edge_eq_iff]
          change s((0 : Fin 2), (0 : Fin 2)) = s((0 : Fin 2), (0 : Fin 2)) ↔
            (d : Fin 2) = (0 : Fin 2) ∨ (d : Fin 2) = (1 : Fin 2) - (0 : Fin 2)
          exact ⟨fun _ ↦ hfin2 d, fun _ ↦ rfl⟩
      rw [Graph.degree_eq_ncard_add_ncard (Set.toFinite _), hinc, hloop, Set.ncard_singleton]
    have hmem : (Sum.inl ⟨v₀, h0t⟩ : D.TorsoVertex t) ∈
        {x : D.TorsoVertex t | 1 < (D.torsoGraph t).degree x} := by
      simp [hdeg0]
    have : Finite (D.TorsoVertex t) := D.finite_torsoVertex t
    have hpos : 0 < {x : D.TorsoVertex t | 1 < (D.torsoGraph t).degree x}.ncard :=
      Set.ncard_pos (Set.toFinite _) |>.mpr ⟨_, hmem⟩
    have hle : {x : D.TorsoVertex t | 1 < (D.torsoGraph t).degree x}.ncard ≤ 0 := hsmall.1
    omega
  · have he0_int :
        twoVertexLoopGraph.edge d₀ ∈ internalEdgeSet twoVertexLoopGraph (D.bag t) :=
      (edge_mem_internalEdgeSet_iff twoVertexLoopGraph (D.bag t) d₀).mpr ⟨h0t, h0t⟩
    have he0_notX : twoVertexLoopGraph.edge d₀ ∉ X := by
      intro he0X
      have hpos : 0 < (X ∩ internalEdgeSet twoVertexLoopGraph (D.bag t)).ncard :=
        Set.ncard_pos (Set.toFinite _) |>.mpr ⟨twoVertexLoopGraph.edge d₀, he0X, he0_int⟩
      rw [bagCertificateVal_def] at hval
      omega
    rcases hcert with ⟨-, -, ⟨η, rfl⟩, hne⟩
    have hg₁_mem : g₁ ∈ Subgroup.closure
        {g : Multiplicative (ZMod 2) |
          ∃ d : twoVertexLoopGraph.E,
            twoVertexLoopGraph.edge d ∈ internalEdgeSet twoVertexLoopGraph (D.bag t) \ X ∧
              twoVertexLoopGraph.switchGain (fun _ ↦ g₁) η d = g} :=
      Subgroup.subset_closure ⟨d₀, ⟨he0_int, he0_notX⟩,
        twoVertexLoopGraph_switchGain_const g₁ η d₀⟩
    apply hne
    rw [eq_top_iff]
    intro x _
    rcases multZMod2_eq_one_or_gen x with rfl | rfl
    · exact Subgroup.one_mem _
    · exact hg₁_mem

end Witnesses

end PaperLib.SerreGraph
