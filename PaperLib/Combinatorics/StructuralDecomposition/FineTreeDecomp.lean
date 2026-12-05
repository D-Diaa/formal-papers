module

public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.NiceTreeDecomp

/-!
# Fine Tree Decompositions, Multigraph Width Parameters, and Path Refinement

This module develops fine tree decompositions on `SimpleGraph`, lifts treewidth and pathwidth to
edge-indexed `Combinatorics.Multigraph` carriers, and establishes sharp path-subdivision and
quotient/contraction treewidth bounds:

1. **Quotients and finite pruning of tree decompositions**: quotients of trees and tree
   decompositions by connected equivalence relations, plus extraction of finite-tree decompositions
   on finite vertex types without assuming index finiteness.
2. **Fine tree decompositions (`SimpleGraph.IsFineTreeDecomposition`, `SimpleGraph.IsFullBag`)**:
   rooted tree decompositions in which every parent-child pair satisfies strict inclusion
   `X p ⊂ X c ∨ X c ⊂ X p`, full bags of cardinality `k + 1`, and constructive equivalence with
   `SimpleGraph.HasTreewidthLe` via equal-bag contraction of nice tree decompositions.
3. **Multigraph treewidth and pathwidth (`Combinatorics.Multigraph`)**: lifting
   `IsTreeDecomposition`, `IsTreeDecompositionOfWidthLe`, `HasTreewidthLe`, `treewidth`,
   `IsPathDecomposition`, `IsPathDecompositionOfWidthLe`, `HasPathwidthLe`, and `pathwidth` to
   `Combinatorics.Multigraph V E`, including isomorphism invariance, edge-deletion monotonicity, and
   edge-contraction monotonicity.
4. **Path attachment and contraction (`SimpleGraph.attachPathGraph`)**: attaching an `m`-vertex
   path between `u` and `v` preserves `HasTreewidthLe k` whenever `2 ≤ k` and `u = v ∨ G.Adj u v`,
   while quotient/edge contraction decreases treewidth.
5. **Positive and negative witnesses**: a width-`1` fine tree decomposition of `pathGraph 3`, a
   constant-bag non-example, the `k = 1 → 2` subdivision counterexample
   `(⊥ : SimpleGraph (Fin 1)).attachPathGraph 0 0 2 ≃g completeGraph (Fin 3)`, and multigraph
   width witnesses on `thetaMultigraph` and `bouquetMultigraph`.

## Main declarations

* `SimpleGraph.IsTree.isTree_map_quotient`, `SimpleGraph.IsTreeDecomposition.map_quotient`,
  `SimpleGraph.IsTreeDecompositionOfWidthLe.map_quotient`,
  `SimpleGraph.HasTreewidthLe.of_isTreeDecompositionOfWidthLe`
* `SimpleGraph.IsFineTreeDecomposition`, `SimpleGraph.IsFullBag`,
  `SimpleGraph.IsTreeDecompositionOfWidthLe.exists_isFine`,
  `SimpleGraph.HasTreewidthLe.exists_isFine`, `SimpleGraph.hasTreewidthLe_iff_exists_isFine`,
  `SimpleGraph.exists_isFine_treewidth`
* `Combinatorics.Multigraph.IsTreeDecomposition`,
  `Combinatorics.Multigraph.IsTreeDecompositionOfWidthLe`,
  `Combinatorics.Multigraph.HasTreewidthLe`, `Combinatorics.Multigraph.treewidth`,
  `Combinatorics.Multigraph.IsPathDecomposition`,
  `Combinatorics.Multigraph.IsPathDecompositionOfWidthLe`,
  `Combinatorics.Multigraph.HasPathwidthLe`, `Combinatorics.Multigraph.pathwidth`,
  `Combinatorics.Multigraph.treewidth_contractEdge_le`
* `SimpleGraph.attachPathGraph`, `SimpleGraph.HasTreewidthLe.attachPathGraph`,
  `SimpleGraph.treewidth_attachPathGraph_le`, `SimpleGraph.IsMinor.map_of_surjective_connected`,
  `SimpleGraph.HasTreewidthLe.map_of_surjective_connected`,
  `SimpleGraph.treewidth_map_le_of_surjective_connected`, `SimpleGraph.IsMinor.map_quotient`,
  `SimpleGraph.HasTreewidthLe.map_quotient`, `SimpleGraph.treewidth_map_quotient_le`,
  `SimpleGraph.HasTreewidthLe.contract_edge_pair`, `SimpleGraph.treewidth_contract_edge_pair_le`
* `SimpleGraph.isFineTreeDecomposition_pathGraph_three`,
  `SimpleGraph.not_isFineTreeDecomposition_constant_pathGraph_two`,
  `SimpleGraph.attachPathGraphBotFin1TwoIsoK3`,
  `SimpleGraph.exists_attachPathGraph_treewidth_one_to_two`,
  `Combinatorics.Multigraph.thetaMultigraph_treewidth`,
  `Combinatorics.Multigraph.thetaMultigraph_pathwidth`,
  `Combinatorics.Multigraph.bouquetMultigraph_treewidth`
-/

public section

namespace SimpleGraph

section QuotientAndPruning

variable {V I : Type*}

private lemma map_quotient_connected {G : SimpleGraph I} (hG : G.Connected) (s : Setoid I) :
    (G.map (Quotient.mk s)).Connected := by
  refine (connected_iff _).mpr ⟨fun c₁ c₂ ↦ ?_, ⟨Quotient.mk s hG.nonempty.some⟩⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
  obtain ⟨p⟩ := hG.preconnected x y
  induction p with
  | nil => exact .refl _
  | @cons a b _ hab _ ih =>
    classical
    by_cases hq : Quotient.mk s a = Quotient.mk s b
    · rwa [hq]
    · exact (map_adj_apply' hab hq).reachable.trans ih

private lemma fiber_quotient_reachable {T : SimpleGraph I} {X : I → Set V} {s : Setoid I}
    (hX : ∀ ⦃u v : I⦄, s.r u v → X u = X v) (v : V)
    {a b : {t : I | v ∈ X t}} (p : (T.induce {t : I | v ∈ X t}).Walk a b) :
    ((T.map (Quotient.mk s)).induce {c | v ∈ Quotient.lift X hX c}).Reachable
      ⟨Quotient.mk s a.1, a.2⟩ ⟨Quotient.mk s b.1, b.2⟩ := by
  induction p with
  | nil => exact .refl _
  | @cons x y _ hxy _ ih =>
    classical
    by_cases hq : Quotient.mk s x.1 = Quotient.mk s y.1
    · have heq : (⟨Quotient.mk s x.1, x.2⟩ : {c | v ∈ Quotient.lift X hX c}) =
          ⟨Quotient.mk s y.1, y.2⟩ := Subtype.ext hq
      rwa [heq]
    · have hadj : ((T.map (Quotient.mk s)).induce {c | v ∈ Quotient.lift X hX c}).Adj
          ⟨Quotient.mk s x.1, x.2⟩ ⟨Quotient.mk s y.1, y.2⟩ := map_adj_apply' hxy hq
      exact hadj.reachable.trans ih

/-- The quotient of a tree `T` by a `T`-connected equivalence relation `s` is again a tree. -/
theorem IsTree.isTree_map_quotient {T : SimpleGraph I} (hT : T.IsTree) {s : Setoid I}
    (hs : ∀ v : I, (T.induce {x : I | s.r x v}).Connected) :
    (T.map (Quotient.mk s)).IsTree := by
  refine ⟨map_quotient_connected hT.connected s, ?_⟩
  rw [isAcyclic_iff_not_isMinor_completeGraph_fin3]
  intro hmin
  have hminor_q : IsMinor (T.quotientGraph s) T :=
    (isConnectedSetoid_iff T s |>.mpr hs).isMinor_quotientGraph
  exact isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hT.isAcyclic (hmin.trans hminor_q)

/-- Quotienting a tree decomposition `(T, X)` by a `T`-connected `X`-invariant equivalence
relation `s` yields a tree decomposition of `G`. -/
theorem IsTreeDecomposition.map_quotient {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {s : Setoid I}
    (hs : ∀ v : I, (T.induce {x : I | s.r x v}).Connected)
    (hX : ∀ ⦃u v : I⦄, s.r u v → X u = X v) :
    G.IsTreeDecomposition (T.map (Quotient.mk s)) (Quotient.lift X hX) := by
  refine ⟨hTD.isTree.isTree_map_quotient hs, ?_, ?_, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex v
    exact ⟨Quotient.mk s t, ht⟩
  · intro u v hadj
    obtain ⟨t, hut, hvt⟩ := hTD.exists_bag_of_adj hadj
    exact ⟨Quotient.mk s t, hut, hvt⟩
  · intro v ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    obtain ⟨t₁, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨t₂, rfl⟩ := Quotient.exists_rep c₂
    obtain ⟨p⟩ := hTD.preconnected_fiber v ⟨t₁, hc₁⟩ ⟨t₂, hc₂⟩
    exact fiber_quotient_reachable hX v p

/-- Quotienting a width-`≤ k` tree decomposition by a `T`-connected `X`-invariant equivalence
relation preserves width `≤ k`. -/
theorem IsTreeDecompositionOfWidthLe.map_quotient {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {k : ℕ} (h : G.IsTreeDecompositionOfWidthLe T X k) {s : Setoid I}
    (hs : ∀ v : I, (T.induce {x : I | s.r x v}).Connected)
    (hX : ∀ ⦃u v : I⦄, s.r u v → X u = X v) :
    G.IsTreeDecompositionOfWidthLe (T.map (Quotient.mk s)) (Quotient.lift X hX) k := by
  refine ⟨h.1.map_quotient hs hX, fun c ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Quotient.exists_rep c
  exact h.2 t

/-- Every width-`≤ k` tree decomposition of a graph on a finite vertex type `V` yields
`G.HasTreewidthLe k`, without requiring finiteness of the decomposition tree `I`. -/
theorem HasTreewidthLe.of_isTreeDecompositionOfWidthLe [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {k : ℕ}
    (h : G.IsTreeDecompositionOfWidthLe T X k) : G.HasTreewidthLe k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let hT := h.1.isTree
  obtain ⟨r₀⟩ := hT.connected.nonempty
  let tv : V → I := fun v ↦ (h.1.exists_mem_of_vertex v).choose
  have htv : ∀ v : V, v ∈ X (tv v) := fun v ↦ (h.1.exists_mem_of_vertex v).choose_spec
  have hex_edge : ∀ e : G.edgeSet, ∃ t : I, ∀ v ∈ e.1, v ∈ X t := fun ⟨p, hp⟩ ↦ by
    induction p using Sym2.ind with
    | _ a b =>
      obtain ⟨t, ha, hb⟩ := h.1.exists_bag_of_adj (G.mem_edgeSet.mp hp)
      exact ⟨t, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
  let te : G.edgeSet → I := fun e ↦ (hex_edge e).choose
  have hte : ∀ (e : G.edgeSet) (v : V), v ∈ e.1 → v ∈ X (te e) := fun e ↦ (hex_edge e).choose_spec
  let S : Set I := {r₀} ∪ Set.range tv ∪ Set.range te
  have hS_fin : S.Finite :=
    ((Set.finite_singleton r₀).union (Set.finite_range tv)).union (Set.finite_range te)
  let F : Set I := ⋃ a ∈ S, {w : I | w ∈ (hT.uniquePath r₀ a).support}
  have hF_fin : F.Finite := hS_fin.biUnion fun a _ ↦ List.finite_toSet _
  have hr₀F : r₀ ∈ F := Set.mem_biUnion (.inl (.inl rfl)) (hT.uniquePath r₀ r₀).start_mem_support
  have hSF : S ⊆ F := fun a ha ↦ Set.mem_biUnion ha (hT.uniquePath r₀ a).end_mem_support
  have hF_pre : (T.induce F).Preconnected := by
    have to_root : ∀ z : F, (T.induce F).Reachable ⟨r₀, hr₀F⟩ z := fun ⟨z, hz⟩ ↦ by
      obtain ⟨a, haS, hza⟩ := Set.mem_iUnion₂.mp hz
      let p := hT.uniquePath r₀ z
      have hp_mem : ∀ w ∈ p.support, w ∈ F := fun w hw ↦
        Set.mem_biUnion haS (hT.isAncestor_trans hw hza)
      exact ⟨(p.induce F hp_mem).copy rfl rfl⟩
    exact fun z₁ z₂ ↦ (to_root z₁).symm.trans (to_root z₂)
  have hF_tree : (T.induce F).IsTree :=
    ⟨(connected_iff _).mpr ⟨hF_pre, ⟨⟨r₀, hr₀F⟩⟩⟩, hT.isAcyclic.induce F⟩
  have hTD_F : G.IsTreeDecomposition (T.induce F) (fun t : F ↦ X t.1) := by
    refine ⟨hF_tree, ?_, ?_, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨⟨tv v, hSF (.inl (.inr ⟨v, rfl⟩))⟩, htv v⟩
    · intro u v hadj
      let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
      exact ⟨⟨te e, hSF (.inr ⟨e, rfl⟩)⟩, hte e u (Sym2.mem_mk_left u v),
        hte e v (Sym2.mem_mk_right u v)⟩
    · intro v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      let p := hT.uniquePath t₁.1 t₂.1
      have hp_isPath := hT.uniquePath_isPath t₁.1 t₂.1
      have hp_F : ∀ w ∈ p.support, w ∈ F :=
        hT.preconnected_induce_iff_forall_isPath_subset.mp hF_pre t₁.2 t₂.2 hp_isPath
      have hp_v : ∀ w ∈ p.support, v ∈ X w :=
        hT.preconnected_induce_iff_forall_isPath_subset.mp (h.1.preconnected_fiber v) ht₁ ht₂
          hp_isPath
      have hq_mem : ∀ w ∈ (p.induce F hp_F).support, v ∈ X w.1 := fun w hw ↦ by
        refine hp_v w.1 ?_
        have hw' : w.1 ∈ ((p.induce F hp_F).map (Embedding.induce F).toHom).support := by
          rw [Walk.support_map]; exact List.mem_map_of_mem hw
        rwa [Walk.map_induce] at hw'
      exact ⟨(p.induce F hp_F).induce {t : F | v ∈ X t.1} hq_mem⟩
  have : Finite F := hF_fin.to_subtype
  exact HasTreewidthLe.of_finite ⟨hTD_F, fun t ↦ h.2 t.1⟩

end QuotientAndPruning

section FineTreeDecomposition

variable {V W I J : Type*}

/-- A rooted tree decomposition `(T, X, r)` of `G` is *fine* if every parent-child pair `(p, c)`
satisfies strict bag inclusion `X p ⊂ X c ∨ X c ⊂ X p`. -/
def IsFineTreeDecomposition (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) (r : I) : Prop :=
  ∃ hTD : G.IsTreeDecomposition T X,
    ∀ p c : I, hTD.isTree.IsChild r p c → (X p ⊂ X c ∨ X c ⊂ X p)

/-- Definitional expansion of `SimpleGraph.IsFineTreeDecomposition`. -/
lemma isFineTreeDecomposition_def (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) (r : I) :
    G.IsFineTreeDecomposition T X r =
      (∃ hTD : G.IsTreeDecomposition T X,
        ∀ p c : I, hTD.isTree.IsChild r p c → (X p ⊂ X c ∨ X c ⊂ X p)) := by rfl

/-- Characterization of `SimpleGraph.IsFineTreeDecomposition`. -/
@[simp, grind =]
lemma isFineTreeDecomposition_iff {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {r : I} :
    G.IsFineTreeDecomposition T X r ↔
      ∃ hTD : G.IsTreeDecomposition T X,
        ∀ p c : I, hTD.isTree.IsChild r p c → (X p ⊂ X c ∨ X c ⊂ X p) := Iff.rfl

/-- Extract the underlying tree decomposition from `SimpleGraph.IsFineTreeDecomposition`. -/
theorem IsFineTreeDecomposition.isTreeDecomposition {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {r : I} (h : G.IsFineTreeDecomposition T X r) :
    G.IsTreeDecomposition T X := h.1

/-- The index graph of a fine tree decomposition is a tree. -/
theorem IsFineTreeDecomposition.isTree {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {r : I} (h : G.IsFineTreeDecomposition T X r) : T.IsTree :=
  h.isTreeDecomposition.isTree

/-- In a fine tree decomposition, every parent-child pair satisfies `X p ⊂ X c ∨ X c ⊂ X p`. -/
theorem IsFineTreeDecomposition.ssubset_of_isChild {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {r : I} (h : G.IsFineTreeDecomposition T X r) {p c : I}
    (hc : h.isTree.IsChild r p c) : X p ⊂ X c ∨ X c ⊂ X p := h.2 p c hc

/-- In a fine tree decomposition, a parent bag and a child bag are never equal. -/
theorem IsFineTreeDecomposition.child_bag_ne {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {r : I} (h : G.IsFineTreeDecomposition T X r) {p c : I}
    (hc : h.isTree.IsChild r p c) : X p ≠ X c :=
  (h.ssubset_of_isChild hc).elim (fun hpc ↦ hpc.ne) (fun hcp ↦ hcp.ne.symm)

/-- In a fine tree decomposition, a child bag is distinct from its parent bag. -/
theorem IsFineTreeDecomposition.ne_of_isChild {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {r : I} (h : G.IsFineTreeDecomposition T X r) {p c : I}
    (hc : h.isTree.IsChild r p c) : X c ≠ X p := (h.child_bag_ne hc).symm

/-- In a fine tree decomposition, adjacent tree vertices always carry distinct bags. -/
theorem IsFineTreeDecomposition.bag_ne_of_adj {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {r : I} (h : G.IsFineTreeDecomposition T X r) {u v : I}
    (hadj : T.Adj u v) : X u ≠ X v :=
  ((h.isTree.adj_iff_isChild_or_isChild (o := r)).mp hadj).elim
    (fun hch ↦ h.child_bag_ne hch) (fun hch ↦ h.ne_of_isChild hch)

/-- Reindexing a fine tree decomposition along a tree isomorphism `e : T' ≃g T`. -/
theorem IsFineTreeDecomposition.comap_treeIso {G : SimpleGraph V} {T : SimpleGraph I}
    {T' : SimpleGraph J} {X : I → Set V} {r : I} (h : G.IsFineTreeDecomposition T X r)
    (e : T' ≃g T) : G.IsFineTreeDecomposition T' (X ∘ e) (e.symm r) := by
  refine ⟨h.isTreeDecomposition.comap_treeIso e, fun p c hc ↦ ?_⟩
  have hc' : h.isTree.IsChild r (e p) (e c) := by
    simpa [e.apply_symm_apply] using
      (h.isTree.isChild_comap_iso e (r := e.symm r) (u := p) (v := c)).mp hc
  exact h.ssubset_of_isChild hc'

/-- A bag `X t` is *full* for width parameter `k` if `(X t).ncard = k + 1`. -/
def IsFullBag (X : I → Set V) (k : ℕ) (t : I) : Prop := (X t).ncard = k + 1

/-- Definitional expansion of `SimpleGraph.IsFullBag`. -/
lemma isFullBag_def (X : I → Set V) (k : ℕ) (t : I) :
    IsFullBag X k t = ((X t).ncard = k + 1) := by rfl

/-- Characterization of `SimpleGraph.IsFullBag` by `ncard = k + 1`. -/
@[simp, grind =]
lemma isFullBag_iff {X : I → Set V} {k : ℕ} {t : I} :
    IsFullBag X k t ↔ (X t).ncard = k + 1 := Iff.rfl

/-- Extract the cardinality equality `(X t).ncard = k + 1` from `IsFullBag`. -/
theorem IsFullBag.ncard_eq {X : I → Set V} {k : ℕ} {t : I} (h : IsFullBag X k t) :
    (X t).ncard = k + 1 := h

/-- Every full bag is nonempty (since `k + 1 ≠ 0`). -/
theorem IsFullBag.nonempty {X : I → Set V} {k : ℕ} {t : I} (h : IsFullBag X k t) :
    (X t).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [h.ncard_eq]; omega)

/-- Every full bag is finite (since its `ncard` is nonzero). -/
theorem IsFullBag.finite {X : I → Set V} {k : ℕ} {t : I} (h : IsFullBag X k t) :
    (X t).Finite := Set.finite_of_ncard_ne_zero (by rw [h.ncard_eq]; omega)

private lemma walk_map_quotient {T : SimpleGraph I} (s : Setoid I) {a b : I}
    (w : T.Walk a b) :
    ∃ w' : (T.map (Quotient.mk s)).Walk (Quotient.mk s a) (Quotient.mk s b),
      ∀ d ∈ w'.support, ∃ z ∈ w.support, Quotient.mk s z = d := by
  induction w with
  | nil =>
    exact ⟨.nil, fun d hd ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hd
      exact ⟨_, Walk.start_mem_support _, hd.symm⟩⟩
  | @cons x y z hxy tail ih =>
    obtain ⟨w', hw'⟩ := ih
    classical
    by_cases hq : Quotient.mk s x = Quotient.mk s y
    · refine ⟨w'.copy hq.symm rfl, fun d hd ↦ ?_⟩
      rw [Walk.support_copy] at hd
      obtain ⟨w₀, hw₀, rfl⟩ := hw' d hd
      exact ⟨w₀, List.mem_cons_of_mem x hw₀, rfl⟩
    · refine ⟨.cons (map_adj_apply' hxy hq) w', fun d hd ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact ⟨x, List.mem_cons_self .., rfl⟩
      · obtain ⟨w₀, hw₀, rfl⟩ := hw' d hd
        exact ⟨w₀, List.mem_cons_of_mem x hw₀, rfl⟩

private lemma reachable_bagEq_class {T : SimpleGraph I} {X : I → Set V} (s : Setoid I)
    (hs : ∀ u v : I, s.r u v ↔ ∃ p : T.Walk u v, ∀ w ∈ p.support, X w = X u)
    {x y : I} (p : T.Walk x y) (hp : ∀ w ∈ p.support, X w = X y) :
    (T.induce {z : I | s.r z y}).Reachable
      ⟨x, (hs x y).mpr ⟨p, fun w hw ↦ (hp w hw).trans (hp x p.start_mem_support).symm⟩⟩
      ⟨y, s.refl y⟩ := by
  induction p with
  | nil => exact .refl _
  | @cons a b c hab q ih =>
    have hq : ∀ w ∈ q.support, X w = X c := fun w hw ↦ hp w (List.mem_cons_of_mem a hw)
    have ha : s.r a c :=
      (hs a c).mpr ⟨.cons hab q, fun w hw ↦ (hp w hw).trans (hp a (List.mem_cons_self ..)).symm⟩
    have hb : s.r b c :=
      (hs b c).mpr ⟨q, fun w hw ↦ (hq w hw).trans (hq b q.start_mem_support).symm⟩
    have hadj : (T.induce {z : I | s.r z c}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact hadj.reachable.trans (ih hq)

private lemma isFine_of_isNice {G : SimpleGraph V} {m : ℕ} {T : SimpleGraph (Fin m)}
    {X : Fin m → Set V} {r : Fin m} {k : ℕ} (hNice : G.IsNiceTreeDecomposition T X r)
    (hW : G.IsTreeDecompositionOfWidthLe T X k) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (X' : Fin n → Set V) (r' : Fin n),
      G.IsFineTreeDecomposition T' X' r' ∧ G.IsTreeDecompositionOfWidthLe T' X' k := by
  classical
  let s : Setoid (Fin m) :=
    { r := fun u v ↦ ∃ p : T.Walk u v, ∀ w ∈ p.support, X w = X u
      iseqv :=
        { refl := fun u ↦ ⟨.nil, fun w hw ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hw; subst hw; rfl⟩
          symm := by
            rintro u v ⟨p, hp⟩
            have huv : X v = X u := hp v (Walk.end_mem_support p)
            refine ⟨p.reverse, fun w hw ↦ ?_⟩
            rw [Walk.support_reverse, List.mem_reverse] at hw
            exact (hp w hw).trans huv.symm
          trans := by
            rintro u v w ⟨p, hp⟩ ⟨q, hq⟩
            have huv : X v = X u := hp v (Walk.end_mem_support p)
            refine ⟨p.append q, fun z hz ↦ ?_⟩
            rcases (Walk.mem_support_append_iff p q).mp hz with hzp | hzq
            · exact hp z hzp
            · exact (hq z hzq).trans huv } }
  have hs_conn : ∀ v : Fin m, (T.induce {x : Fin m | s.r x v}).Connected := fun v ↦ by
    refine (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨v, s.refl v⟩⟩⟩
    obtain ⟨pa, hpa⟩ := ha
    obtain ⟨pb, hpb⟩ := hb
    have hpa' : ∀ w ∈ pa.support, X w = X v := fun w hw ↦
      (hpa w hw).trans (hpa v (Walk.end_mem_support pa)).symm
    have hpb' : ∀ w ∈ pb.support, X w = X v := fun w hw ↦
      (hpb w hw).trans (hpb v (Walk.end_mem_support pb)).symm
    exact (reachable_bagEq_class s (fun _ _ ↦ Iff.rfl) pa hpa').trans
      (reachable_bagEq_class s (fun _ _ ↦ Iff.rfl) pb hpb').symm
  have hX_inv : ∀ ⦃u v : Fin m⦄, s.r u v → X u = X v := fun u v ⟨p, hp⟩ ↦
    (hp v (Walk.end_mem_support p)).symm
  let Tq := T.map (Quotient.mk s)
  let Xq := Quotient.lift X hX_inv
  let rq := Quotient.mk s r
  have hW_q : G.IsTreeDecompositionOfWidthLe Tq Xq k := hW.map_quotient hs_conn hX_inv
  let hT := hNice.isTree
  let hTq := hW_q.1.isTree
  have hfine_q : G.IsFineTreeDecomposition Tq Xq rq := by
    refine ⟨hW_q.1, fun p' c' hpc' ↦ ?_⟩
    obtain ⟨hpne, x, y, hxy, rfl, rfl⟩ := (map_adj' (Quotient.mk s) T p' c').mp hpc'.adj
    have hbag_rel : X x = X y → s.r x y := fun hEq ↦ ⟨.cons hxy .nil, fun w hw ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact hEq.symm⟩
    have hxy_child : hT.IsChild r x y := by
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hxy with h1 | hyx
      · exact h1
      · exfalso
        have hp_mem : Quotient.mk s x ∈ (hTq.uniquePath rq (Quotient.mk s y)).support :=
          hpc'.isAncestor
        obtain ⟨w', hw'⟩ := walk_map_quotient s (hT.uniquePath r y)
        have hpath_eq : w'.toPath.val = hTq.uniquePath rq (Quotient.mk s y) :=
          hTq.uniquePath_eq_of_isPath w'.toPath.2
        have hw'_mem : Quotient.mk s x ∈ w'.support :=
          Walk.support_toPath_subset_support w' (hpath_eq ▸ hp_mem)
        obtain ⟨z, hz_mem, hz_eq⟩ := hw' _ hw'_mem
        obtain ⟨q, hq⟩ := Quotient.exact hz_eq
        have hxz : X x = X z := hq x (Walk.end_mem_support q)
        have hx_notMem : x ∉ (hT.uniquePath z y).support := by
          intro hx_mem
          have hax : x ∈ (hT.uniquePath r y).support := by
            rw [← hT.uniquePath_append_of_mem_support hz_mem]
            exact (Walk.mem_support_append_iff _ _).mpr (.inr hx_mem)
          exact hxy.ne (hT.isAncestor_antisymm hax hyx.isAncestor)
        have hconcat_path : ((hT.uniquePath z y).concat hyx.adj).IsPath :=
          (hT.uniquePath_isPath z y).concat hx_notMem hyx.adj
        have hzx_eq : hT.uniquePath z x = (hT.uniquePath z y).concat hyx.adj :=
          (hT.uniquePath_eq_of_isPath hconcat_path).symm
        have hy_supp : y ∈ (hT.uniquePath z x).support := by
          rw [hzx_eq, Walk.support_concat, List.mem_append]
          exact .inl (Walk.end_mem_support _)
        have hy_q : y ∈ q.support :=
          Walk.support_toPath_subset_support q
            ((hT.uniquePath_eq_of_isPath q.toPath.2).symm ▸ hy_supp)
        exact hpne (Quotient.sound (hbag_rel (hxz.trans (hq y hy_q).symm)))
    have hX_ne : X x ≠ X y := fun hEq ↦ hpne (Quotient.sound (hbag_rel hEq))
    rcases hNice.node_cases x with hb | ⟨c₁, hc₁, u, hu, hX⟩ | ⟨c₁, hc₁, u, hu, hX⟩ |
        ⟨c₁, c₂, -, hc₁₂, hX₁, hX₂⟩
    · exact (hb.2.1 y hxy_child).elim
    · obtain rfl : y = c₁ := (hc₁ y).mp hxy_child
      exact .inr (show X y ⊂ X x by rw [hX]; exact Set.ssubset_insert hu)
    · obtain rfl : y = c₁ := (hc₁ y).mp hxy_child
      exact .inl (show X x ⊂ X y by rw [hX]; exact Set.ssubset_insert hu)
    · rcases (hc₁₂ y).mp hxy_child with rfl | rfl
      · exact (hX_ne hX₁).elim
      · exact (hX_ne hX₂).elim
  have : Finite (Quotient s) := Finite.of_surjective _ Quotient.exists_rep
  let _ : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
  let e : Fin (Fintype.card (Quotient s)) ≃ Quotient s := (Fintype.equivFin (Quotient s)).symm
  let Tfin : SimpleGraph (Fin (Fintype.card (Quotient s))) := Tq.comap e
  let iso : Tfin ≃g Tq := { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact ⟨Fintype.card (Quotient s), Tfin, Xq ∘ e, e.symm rq, hfine_q.comap_treeIso iso,
    ⟨hW_q.1.comap_treeIso iso, fun t ↦ hW_q.2 (e t)⟩⟩

/-- **Fine Tree Decomposition Theorem**: every width-`≤ k` tree decomposition of `G` on a finite
tree admits a fine tree decomposition of width `≤ k` on `Fin n`. -/
theorem IsTreeDecompositionOfWidthLe.exists_isFine {I₀ : Type*} [Finite I₀] {G : SimpleGraph V}
    {T₀ : SimpleGraph I₀} {X₀ : I₀ → Set V} {k : ℕ}
    (hTD₀ : G.IsTreeDecompositionOfWidthLe T₀ X₀ k) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n),
      G.IsFineTreeDecomposition T X r ∧ G.IsTreeDecompositionOfWidthLe T X k := by
  obtain ⟨m, T, X, r, hNice, hW⟩ := hTD₀.exists_isNice
  exact isFine_of_isNice hNice hW

/-- Every graph satisfying `G.HasTreewidthLe k` admits a fine tree decomposition of width `≤ k` on
`Fin n`. -/
theorem HasTreewidthLe.exists_isFine {G : SimpleGraph V} {k : ℕ} (h : G.HasTreewidthLe k) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n),
      G.IsFineTreeDecomposition T X r ∧ G.IsTreeDecompositionOfWidthLe T X k :=
  let ⟨_, _, _, hTD⟩ := h
  hTD.exists_isFine

/-- Equivalence between `G.HasTreewidthLe k` and existence of a width-`≤ k` fine tree
decomposition on `Fin n`. -/
theorem hasTreewidthLe_iff_exists_isFine {G : SimpleGraph V} {k : ℕ} :
    G.HasTreewidthLe k ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n),
        G.IsFineTreeDecomposition T X r ∧ G.IsTreeDecompositionOfWidthLe T X k :=
  ⟨HasTreewidthLe.exists_isFine, fun ⟨n, T, X, _, _, hW⟩ ↦ ⟨n, T, X, hW⟩⟩

/-- Every finite simple graph `G` admits an optimal fine tree decomposition of width at most
`G.treewidth` on `Fin n`. -/
theorem exists_isFine_treewidth [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n),
      G.IsFineTreeDecomposition T X r ∧ G.IsTreeDecompositionOfWidthLe T X G.treewidth :=
  G.hasTreewidthLe_treewidth.exists_isFine

end FineTreeDecomposition

end SimpleGraph

namespace Combinatorics

namespace Multigraph

universe u v

section Treewidth

variable {V : Type u} {E : Type v} {W F I J : Type*}

/-- `(T, X)` is a *tree decomposition* of a multigraph `G` if it is one of `G.toSimpleGraph`. -/
def IsTreeDecomposition (G : Multigraph V E) (T : SimpleGraph I) (X : I → Set V) : Prop :=
  G.toSimpleGraph.IsTreeDecomposition T X

/-- Definitional expansion of `Combinatorics.Multigraph.IsTreeDecomposition`. -/
lemma isTreeDecomposition_def (G : Multigraph V E) (T : SimpleGraph I) (X : I → Set V) :
    G.IsTreeDecomposition T X = G.toSimpleGraph.IsTreeDecomposition T X := by rfl

/-- Characterization of `Combinatorics.Multigraph.IsTreeDecomposition` via `G.toSimpleGraph`. -/
@[simp, grind =]
lemma isTreeDecomposition_iff {G : Multigraph V E} {T : SimpleGraph I} {X : I → Set V} :
    G.IsTreeDecomposition T X ↔ G.toSimpleGraph.IsTreeDecomposition T X := Iff.rfl

/-- The underlying index graph of a multigraph tree decomposition is a tree. -/
theorem IsTreeDecomposition.isTree {G : Multigraph V E} {T : SimpleGraph I} {X : I → Set V}
    (h : G.IsTreeDecomposition T X) : T.IsTree := h.1

/-- The bags of a multigraph tree decomposition cover `V`. -/
theorem IsTreeDecomposition.iUnion_eq_univ {G : Multigraph V E} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) : (⋃ t, X t) = Set.univ := h.2.1

/-- Every vertex `v : V` belongs to at least one bag of a multigraph tree decomposition. -/
theorem IsTreeDecomposition.exists_mem_of_vertex {G : Multigraph V E} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) (v : V) : ∃ t : I, v ∈ X t :=
  SimpleGraph.IsTreeDecomposition.exists_mem_of_vertex h v

/-- Every non-loop adjacency of `G` is contained in at least one bag of a tree decomposition. -/
theorem IsTreeDecomposition.exists_bag_of_adj {G : Multigraph V E} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) {u v : V} (hadj : G.Adj u v) :
    ∃ t : I, u ∈ X t ∧ v ∈ X t :=
  SimpleGraph.IsTreeDecomposition.exists_bag_of_adj h ((toSimpleGraph_adj G).mpr hadj)

/-- Every edge `e : E` linking `u` and `v` in `G` (including self-loops) has both endpoints in at
least one common bag of `(T, X)`. -/
theorem IsTreeDecomposition.exists_bag_of_isLink {G : Multigraph V E} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) {e : E} {u v : V}
    (he : G.IsLink e u v) : ∃ t : I, u ∈ X t ∧ v ∈ X t := by
  by_cases huv : u = v
  · subst huv; obtain ⟨t, ht⟩ := h.exists_mem_of_vertex u; exact ⟨t, ht, ht⟩
  · exact h.exists_bag_of_adj ((adj_iff G).mpr ⟨huv, e, he.ends_eq⟩)

/-- Every vertex fiber `{t : I | v ∈ X t}` induces a preconnected subgraph of `T`. -/
theorem IsTreeDecomposition.preconnected_fiber {G : Multigraph V E} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) (v : V) :
    (T.induce {t : I | v ∈ X t}).Preconnected :=
  SimpleGraph.IsTreeDecomposition.preconnected_fiber h v

/-- Every vertex fiber `{t : I | v ∈ X t}` induces a connected subgraph of `T`. -/
theorem IsTreeDecomposition.connected_fiber {G : Multigraph V E} {T : SimpleGraph I}
    {X : I → Set V} (h : G.IsTreeDecomposition T X) (v : V) :
    (T.induce {t : I | v ∈ X t}).Connected :=
  SimpleGraph.IsTreeDecomposition.connected_fiber h v

/-- Reindexing a multigraph tree decomposition along a tree isomorphism `e : T' ≃g T`. -/
theorem IsTreeDecomposition.comap_treeIso {G : Multigraph V E} {T : SimpleGraph I}
    {T' : SimpleGraph J} {X : I → Set V} (h : G.IsTreeDecomposition T X) (e : T' ≃g T) :
    G.IsTreeDecomposition T' (X ∘ e) := SimpleGraph.IsTreeDecomposition.comap_treeIso h e

/-- Tree decompositions of `ofSimpleGraph H` coincide with tree decompositions of `H`. -/
theorem isTreeDecomposition_ofSimpleGraph (H : SimpleGraph V) {T : SimpleGraph I} {X : I → Set V} :
    (ofSimpleGraph H).IsTreeDecomposition T X ↔ H.IsTreeDecomposition T X := by
  rw [isTreeDecomposition_iff, toSimpleGraph_ofSimpleGraph]

/-- `(T, X)` is a width-`≤ k` tree decomposition of `G` if it is one of `G.toSimpleGraph`. -/
def IsTreeDecompositionOfWidthLe (G : Multigraph V E) (T : SimpleGraph I)
    (X : I → Set V) (k : ℕ) : Prop := G.toSimpleGraph.IsTreeDecompositionOfWidthLe T X k

/-- Definitional expansion of `Combinatorics.Multigraph.IsTreeDecompositionOfWidthLe`. -/
lemma isTreeDecompositionOfWidthLe_def (G : Multigraph V E) (T : SimpleGraph I)
    (X : I → Set V) (k : ℕ) :
    G.IsTreeDecompositionOfWidthLe T X k =
      G.toSimpleGraph.IsTreeDecompositionOfWidthLe T X k := by rfl

/-- Characterization of `Combinatorics.Multigraph.IsTreeDecompositionOfWidthLe`. -/
@[simp, grind =]
lemma isTreeDecompositionOfWidthLe_iff {G : Multigraph V E} {T : SimpleGraph I}
    {X : I → Set V} {k : ℕ} :
    G.IsTreeDecompositionOfWidthLe T X k ↔
      G.toSimpleGraph.IsTreeDecompositionOfWidthLe T X k := Iff.rfl

/-- A multigraph `G` *has treewidth at most `k`* if `G.toSimpleGraph` does. -/
def HasTreewidthLe (G : Multigraph V E) (k : ℕ) : Prop := G.toSimpleGraph.HasTreewidthLe k

/-- Definitional expansion of `Combinatorics.Multigraph.HasTreewidthLe`. -/
lemma hasTreewidthLe_def (G : Multigraph V E) (k : ℕ) :
    G.HasTreewidthLe k = G.toSimpleGraph.HasTreewidthLe k := by rfl

/-- Characterization of `Combinatorics.Multigraph.HasTreewidthLe` via `G.toSimpleGraph`. -/
@[simp, grind =]
lemma hasTreewidthLe_iff {G : Multigraph V E} {k : ℕ} :
    G.HasTreewidthLe k ↔ G.toSimpleGraph.HasTreewidthLe k := Iff.rfl

/-- Width monotonicity of `Combinatorics.Multigraph.HasTreewidthLe`. -/
theorem HasTreewidthLe.mono {G : Multigraph V E} {k m : ℕ} (h : G.HasTreewidthLe k)
    (hkm : k ≤ m) : G.HasTreewidthLe m := SimpleGraph.HasTreewidthLe.mono h hkm

/-- Multigraph isomorphism invariance of `Combinatorics.Multigraph.HasTreewidthLe`. -/
theorem Iso.hasTreewidthLe_iff {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H)
    {k : ℕ} : G.HasTreewidthLe k ↔ H.HasTreewidthLe k := φ.toSimpleGraphIso.hasTreewidthLe_iff

/-- Every multigraph on a finite vertex type `V` satisfies `G.HasTreewidthLe (Nat.card V - 1)`. -/
theorem hasTreewidthLe_natCard_sub_one [Finite V] (G : Multigraph V E) :
    G.HasTreewidthLe (Nat.card V - 1) := SimpleGraph.hasTreewidthLe_natCard_sub_one G.toSimpleGraph

/-- Deleting edges preserves `HasTreewidthLe k` on multigraphs. -/
theorem hasTreewidthLe_deleteEdges {G : Multigraph V E} {k : ℕ} (h : G.HasTreewidthLe k)
    (S : Set E) : (G.deleteEdges S).HasTreewidthLe k := by
  refine SimpleGraph.HasTreewidthLe.anti (fun u v hadj ↦ ?_) h
  rw [toSimpleGraph_adj, adj_iff] at hadj ⊢
  obtain ⟨hne, e, he⟩ := hadj
  exact ⟨hne, e.1, by simpa [deleteEdges_ends] using he⟩

/-- The *treewidth* of a finite-vertex multigraph, defined as `G.toSimpleGraph.treewidth`. -/
noncomputable def treewidth [Finite V] (G : Multigraph V E) : ℕ := G.toSimpleGraph.treewidth

/-- Definitional expansion of `Combinatorics.Multigraph.treewidth`. -/
lemma treewidth_def [Finite V] (G : Multigraph V E) :
    G.treewidth = G.toSimpleGraph.treewidth := by rfl

/-- On a finite vertex type, `G.treewidth ≤ k` if and only if `G.HasTreewidthLe k`. -/
@[simp, grind =]
theorem treewidth_le_iff [Finite V] {G : Multigraph V E} {k : ℕ} :
    G.treewidth ≤ k ↔ G.HasTreewidthLe k := SimpleGraph.treewidth_le_iff

/-- On a finite vertex type `V`, `G.treewidth ≤ Nat.card V - 1`. -/
theorem treewidth_le_natCard_sub_one [Finite V] (G : Multigraph V E) :
    G.treewidth ≤ Nat.card V - 1 := SimpleGraph.treewidth_le_natCard_sub_one G.toSimpleGraph

/-- Multigraph isomorphism invariance of `Combinatorics.Multigraph.treewidth`. -/
theorem Iso.treewidth_eq [Finite V] [Finite W] {G : Multigraph V E} {H : Multigraph W F}
    (φ : Iso G H) : G.treewidth = H.treewidth := φ.toSimpleGraphIso.treewidth_eq

/-- Any width-`≤ k` tree decomposition of a finite-vertex multigraph bounds `G.treewidth ≤ k`. -/
theorem treewidth_le_of_isTreeDecompositionOfWidthLe [Finite V] {G : Multigraph V E}
    {T : SimpleGraph I} {X : I → Set V} {k : ℕ}
    (h : G.IsTreeDecompositionOfWidthLe T X k) : G.treewidth ≤ k :=
  treewidth_le_iff.mpr (SimpleGraph.HasTreewidthLe.of_isTreeDecompositionOfWidthLe h)

/-- The treewidth of `ofSimpleGraph H` equals `H.treewidth`. -/
theorem treewidth_ofSimpleGraph [Finite V] (H : SimpleGraph V) :
    (ofSimpleGraph H).treewidth = H.treewidth := by rw [treewidth_def, toSimpleGraph_ofSimpleGraph]

/-- Deleting edges from a multigraph cannot increase its treewidth. -/
theorem treewidth_deleteEdges_le [Finite V] (G : Multigraph V E) (S : Set E) :
    (G.deleteEdges S).treewidth ≤ G.treewidth :=
  treewidth_le_iff.mpr (hasTreewidthLe_deleteEdges (treewidth_le_iff.mp le_rfl) S)

/-- A finite-vertex multigraph has `G.treewidth = 0` iff `G.toSimpleGraph = ⊥`. -/
theorem treewidth_eq_zero_iff [Finite V] {G : Multigraph V E} :
    G.treewidth = 0 ↔ G.toSimpleGraph = ⊥ := SimpleGraph.treewidth_eq_zero_iff

end Treewidth

section Pathwidth

variable {V : Type u} {E : Type v} {W F I : Type*}

/-- `X : Fin m → Set V` is a *path decomposition* of `G` if it is one of `G.toSimpleGraph`. -/
def IsPathDecomposition (G : Multigraph V E) {m : ℕ} (X : Fin m → Set V) : Prop :=
  G.toSimpleGraph.IsPathDecomposition X

/-- Definitional expansion of `Combinatorics.Multigraph.IsPathDecomposition`. -/
lemma isPathDecomposition_def (G : Multigraph V E) {m : ℕ} (X : Fin m → Set V) :
    G.IsPathDecomposition X = G.toSimpleGraph.IsPathDecomposition X := by rfl

/-- Characterization of `Combinatorics.Multigraph.IsPathDecomposition` via `G.toSimpleGraph`. -/
@[simp, grind =]
lemma isPathDecomposition_iff {G : Multigraph V E} {m : ℕ} {X : Fin m → Set V} :
    G.IsPathDecomposition X ↔ G.toSimpleGraph.IsPathDecomposition X := Iff.rfl

/-- Every path decomposition of a multigraph has length `1 ≤ m`. -/
theorem IsPathDecomposition.one_le {G : Multigraph V E} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) : 1 ≤ m := SimpleGraph.IsPathDecomposition.one_le h

/-- The bags of a multigraph path decomposition cover `V`. -/
theorem IsPathDecomposition.iUnion_eq_univ {G : Multigraph V E} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) : (⋃ i, X i) = Set.univ :=
  SimpleGraph.IsPathDecomposition.iUnion_eq_univ h

/-- Every vertex belongs to at least one bag of a multigraph path decomposition. -/
theorem IsPathDecomposition.exists_mem_of_vertex {G : Multigraph V E} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) (v : V) : ∃ i : Fin m, v ∈ X i :=
  SimpleGraph.IsPathDecomposition.exists_mem_of_vertex h v

/-- Every non-loop adjacency of `G` has both endpoints in some bag of `X`. -/
theorem IsPathDecomposition.exists_bag_of_adj {G : Multigraph V E} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) {u v : V} (hadj : G.Adj u v) :
    ∃ i : Fin m, u ∈ X i ∧ v ∈ X i :=
  SimpleGraph.IsPathDecomposition.exists_bag_of_adj h ((toSimpleGraph_adj G).mpr hadj)

/-- Every edge `e : E` linking `u` and `v` in `G` has both endpoints in some bag of `X`. -/
theorem IsPathDecomposition.exists_bag_of_isLink {G : Multigraph V E} {m : ℕ}
    {X : Fin m → Set V} (h : G.IsPathDecomposition X) {e : E} {u v : V}
    (he : G.IsLink e u v) : ∃ i : Fin m, u ∈ X i ∧ v ∈ X i := by
  by_cases huv : u = v
  · subst huv; obtain ⟨i, hi⟩ := h.exists_mem_of_vertex u; exact ⟨i, hi, hi⟩
  · exact h.exists_bag_of_adj ((adj_iff G).mpr ⟨huv, e, he.ends_eq⟩)

/-- Linear interpolation for multigraph path decompositions: `i ≤ j ≤ l → X i ∩ X l ⊆ X j`. -/
theorem IsPathDecomposition.inter_subset_of_le {G : Multigraph V E} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) {i j l : Fin m} (hij : i ≤ j) (hjl : j ≤ l) :
    X i ∩ X l ⊆ X j := SimpleGraph.IsPathDecomposition.inter_subset_of_le h hij hjl

/-- Path decompositions of `G` coincide with tree decompositions of `G` over `pathGraph m`. -/
theorem isPathDecomposition_iff_isTreeDecomposition_pathGraph {G : Multigraph V E} {m : ℕ}
    {X : Fin m → Set V} :
    G.IsPathDecomposition X ↔ G.IsTreeDecomposition (SimpleGraph.pathGraph m) X :=
  SimpleGraph.isPathDecomposition_iff_isTreeDecomposition_pathGraph

/-- `X` is a width-`≤ k` path decomposition of `G` if it is one of `G.toSimpleGraph`. -/
def IsPathDecompositionOfWidthLe (G : Multigraph V E) {m : ℕ} (X : Fin m → Set V) (k : ℕ) :
    Prop := G.toSimpleGraph.IsPathDecompositionOfWidthLe X k

/-- Definitional expansion of `Combinatorics.Multigraph.IsPathDecompositionOfWidthLe`. -/
lemma isPathDecompositionOfWidthLe_def (G : Multigraph V E) {m : ℕ} (X : Fin m → Set V) (k : ℕ) :
    G.IsPathDecompositionOfWidthLe X k = G.toSimpleGraph.IsPathDecompositionOfWidthLe X k := by rfl

/-- Characterization of `Combinatorics.Multigraph.IsPathDecompositionOfWidthLe`. -/
@[simp, grind =]
lemma isPathDecompositionOfWidthLe_iff {G : Multigraph V E} {m : ℕ} {X : Fin m → Set V} {k : ℕ} :
    G.IsPathDecompositionOfWidthLe X k ↔ G.toSimpleGraph.IsPathDecompositionOfWidthLe X k := Iff.rfl

/-- Width-`≤ k` path decompositions of `G` coincide with width-`≤ k` tree decompositions over
`pathGraph m`. -/
theorem isPathDecompositionOfWidthLe_iff_tree_pathGraph
    {G : Multigraph V E} {m : ℕ} {X : Fin m → Set V} {k : ℕ} :
    G.IsPathDecompositionOfWidthLe X k ↔
      G.IsTreeDecompositionOfWidthLe (SimpleGraph.pathGraph m) X k :=
  SimpleGraph.isPathDecompositionOfWidthLe_iff_isTreeDecompositionOfWidthLe_pathGraph

/-- A multigraph `G` *has pathwidth at most `k`* if `G.toSimpleGraph` does. -/
def HasPathwidthLe (G : Multigraph V E) (k : ℕ) : Prop := G.toSimpleGraph.HasPathwidthLe k

/-- Definitional expansion of `Combinatorics.Multigraph.HasPathwidthLe`. -/
lemma hasPathwidthLe_def (G : Multigraph V E) (k : ℕ) :
    G.HasPathwidthLe k = G.toSimpleGraph.HasPathwidthLe k := by rfl

/-- Characterization of `Combinatorics.Multigraph.HasPathwidthLe` via `G.toSimpleGraph`. -/
@[simp, grind =]
lemma hasPathwidthLe_iff {G : Multigraph V E} {k : ℕ} :
    G.HasPathwidthLe k ↔ G.toSimpleGraph.HasPathwidthLe k := Iff.rfl

/-- Width monotonicity of `Combinatorics.Multigraph.HasPathwidthLe`. -/
theorem HasPathwidthLe.mono {G : Multigraph V E} {k l : ℕ} (h : G.HasPathwidthLe k)
    (hkl : k ≤ l) : G.HasPathwidthLe l := SimpleGraph.HasPathwidthLe.mono h hkl

/-- Every multigraph with pathwidth at most `k` has treewidth at most `k`. -/
theorem HasPathwidthLe.hasTreewidthLe {G : Multigraph V E} {k : ℕ} (h : G.HasPathwidthLe k) :
    G.HasTreewidthLe k := SimpleGraph.HasPathwidthLe.hasTreewidthLe h

/-- Multigraph isomorphism invariance of `Combinatorics.Multigraph.HasPathwidthLe`. -/
theorem Iso.hasPathwidthLe_iff {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H)
    {k : ℕ} : G.HasPathwidthLe k ↔ H.HasPathwidthLe k := φ.toSimpleGraphIso.hasPathwidthLe_iff

/-- Every multigraph on a finite vertex type `V` satisfies `G.HasPathwidthLe (Nat.card V - 1)`. -/
theorem hasPathwidthLe_natCard_sub_one [Finite V] (G : Multigraph V E) :
    G.HasPathwidthLe (Nat.card V - 1) := SimpleGraph.hasPathwidthLe_natCard_sub_one G.toSimpleGraph

/-- Deleting edges preserves `HasPathwidthLe k` on multigraphs. -/
theorem hasPathwidthLe_deleteEdges {G : Multigraph V E} {k : ℕ} (h : G.HasPathwidthLe k)
    (S : Set E) : (G.deleteEdges S).HasPathwidthLe k := by
  refine SimpleGraph.HasPathwidthLe.anti (fun u v hadj ↦ ?_) h
  rw [toSimpleGraph_adj, adj_iff] at hadj ⊢
  obtain ⟨hne, e, he⟩ := hadj
  exact ⟨hne, e.1, by simpa [deleteEdges_ends] using he⟩

/-- The *pathwidth* of a finite-vertex multigraph, defined as `G.toSimpleGraph.pathwidth`. -/
noncomputable def pathwidth [Finite V] (G : Multigraph V E) : ℕ := G.toSimpleGraph.pathwidth

/-- Definitional expansion of `Combinatorics.Multigraph.pathwidth`. -/
lemma pathwidth_def [Finite V] (G : Multigraph V E) :
    G.pathwidth = G.toSimpleGraph.pathwidth := by rfl

/-- On a finite vertex type, `G.pathwidth ≤ k` if and only if `G.HasPathwidthLe k`. -/
@[simp, grind =]
theorem pathwidth_le_iff [Finite V] {G : Multigraph V E} {k : ℕ} :
    G.pathwidth ≤ k ↔ G.HasPathwidthLe k := SimpleGraph.pathwidth_le_iff

/-- On a finite vertex type `V`, `G.treewidth ≤ G.pathwidth`. -/
theorem treewidth_le_pathwidth [Finite V] (G : Multigraph V E) : G.treewidth ≤ G.pathwidth :=
  SimpleGraph.treewidth_le_pathwidth G.toSimpleGraph

/-- On a finite vertex type `V`, `G.pathwidth ≤ Nat.card V - 1`. -/
theorem pathwidth_le_natCard_sub_one [Finite V] (G : Multigraph V E) :
    G.pathwidth ≤ Nat.card V - 1 := SimpleGraph.pathwidth_le_natCard_sub_one G.toSimpleGraph

/-- Multigraph isomorphism invariance of `Combinatorics.Multigraph.pathwidth`. -/
theorem Iso.pathwidth_eq [Finite V] [Finite W] {G : Multigraph V E} {H : Multigraph W F}
    (φ : Iso G H) : G.pathwidth = H.pathwidth := φ.toSimpleGraphIso.pathwidth_eq

/-- Any width-`≤ k` path decomposition of a finite-vertex multigraph bounds `G.pathwidth ≤ k`. -/
theorem pathwidth_le_of_isPathDecompositionOfWidthLe [Finite V] {G : Multigraph V E} {m : ℕ}
    {X : Fin m → Set V} {k : ℕ} (h : G.IsPathDecompositionOfWidthLe X k) :
    G.pathwidth ≤ k := pathwidth_le_iff.mpr ⟨m, X, h⟩

/-- The pathwidth of `ofSimpleGraph H` equals `H.pathwidth`. -/
theorem pathwidth_ofSimpleGraph [Finite V] (H : SimpleGraph V) :
    (ofSimpleGraph H).pathwidth = H.pathwidth := by rw [pathwidth_def, toSimpleGraph_ofSimpleGraph]

/-- Deleting edges from a multigraph cannot increase its pathwidth. -/
theorem pathwidth_deleteEdges_le [Finite V] (G : Multigraph V E) (S : Set E) :
    (G.deleteEdges S).pathwidth ≤ G.pathwidth :=
  pathwidth_le_iff.mpr (hasPathwidthLe_deleteEdges (pathwidth_le_iff.mp le_rfl) S)

end Pathwidth

end Multigraph

end Combinatorics

namespace SimpleGraph

section PathAttachmentAndContraction

variable {V W : Type*}

/-- Attach an `m`-vertex path `inr 0, ..., inr (m - 1)` between `inl u` and `inl v` in `G`:
for `m = 0`, adds the edge `s(inl u, inl v)` when `u ≠ v`; for `m ≥ 1`, adds the edges
`s(inl u, inr 0)`, `s(inr i, inr (i + 1))`, and `s(inr (m - 1), inl v)` alongside all original
edges of `G`. -/
def attachPathGraph (G : SimpleGraph V) (u v : V) (m : ℕ) : SimpleGraph (V ⊕ Fin m) where
  Adj x y :=
    match x, y with
    | .inl a, .inl b =>
      G.Adj a b ∨ (m = 0 ∧ a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))
    | .inr i, .inr j => (pathGraph m).Adj i j
    | .inl a, .inr i => (a = u ∧ i.val = 0) ∨ (a = v ∧ i.val + 1 = m)
    | .inr i, .inl a => (a = u ∧ i.val = 0) ∨ (a = v ∧ i.val + 1 = m)
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.elim (fun ha ↦ .inl ha.symm)
        fun ⟨hm, hne, hor⟩ ↦ .inr ⟨hm, hne.symm, hor.elim (fun h1 ↦ .inr ⟨h1.2, h1.1⟩)
          fun h2 ↦ .inl ⟨h2.2, h2.1⟩⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl a =>
      rcases h with ha | ⟨_, hne, _⟩
      · exact G.loopless.irrefl a ha
      · exact hne rfl
    | inr i => exact (pathGraph m).loopless.irrefl i h⟩

/-- Definitional expansion of `SimpleGraph.attachPathGraph` adjacency. -/
lemma attachPathGraph_def (G : SimpleGraph V) (u v : V) (m : ℕ) (x y : V ⊕ Fin m) :
    (G.attachPathGraph u v m).Adj x y =
      match x, y with
      | .inl a, .inl b =>
        G.Adj a b ∨ (m = 0 ∧ a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))
      | .inr i, .inr j => (pathGraph m).Adj i j
      | .inl a, .inr i => (a = u ∧ i.val = 0) ∨ (a = v ∧ i.val + 1 = m)
      | .inr i, .inl a => (a = u ∧ i.val = 0) ∨ (a = v ∧ i.val + 1 = m) := by rfl

/-- Adjacency characterization for `SimpleGraph.attachPathGraph`. -/
@[simp, grind =]
lemma attachPathGraph_adj (G : SimpleGraph V) (u v : V) (m : ℕ) (x y : V ⊕ Fin m) :
    (G.attachPathGraph u v m).Adj x y ↔
      match x, y with
      | .inl a, .inl b =>
        G.Adj a b ∨ (m = 0 ∧ a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))
      | .inr i, .inr j => (pathGraph m).Adj i j
      | .inl a, .inr i => (a = u ∧ i.val = 0) ∨ (a = v ∧ i.val + 1 = m)
      | .inr i, .inl a => (a = u ∧ i.val = 0) ∨ (a = v ∧ i.val + 1 = m) := Iff.rfl

/-- Original-vertex adjacency in `SimpleGraph.attachPathGraph`. -/
lemma attachPathGraph_adj_inl_inl (G : SimpleGraph V) (u v : V) (m : ℕ) (a b : V) :
    (G.attachPathGraph u v m).Adj (.inl a) (.inl b) ↔
      G.Adj a b ∨ (m = 0 ∧ a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) := Iff.rfl

/-- Internal path-vertex adjacency in `SimpleGraph.attachPathGraph`. -/
lemma attachPathGraph_adj_inr_inr (G : SimpleGraph V) (u v : V) (m : ℕ) (i j : Fin m) :
    (G.attachPathGraph u v m).Adj (.inr i) (.inr j) ↔ (pathGraph m).Adj i j := Iff.rfl

/-- Adjacency from an original vertex to a path vertex in `SimpleGraph.attachPathGraph`. -/
lemma attachPathGraph_adj_inl_inr (G : SimpleGraph V) (u v : V) (m : ℕ) (a : V) (i : Fin m) :
    (G.attachPathGraph u v m).Adj (.inl a) (.inr i) ↔
      (a = u ∧ i.val = 0) ∨ (a = v ∧ i.val + 1 = m) := Iff.rfl

/-- Adjacency from a path vertex to an original vertex in `SimpleGraph.attachPathGraph`. -/
lemma attachPathGraph_adj_inr_inl (G : SimpleGraph V) (u v : V) (m : ℕ) (i : Fin m) (a : V) :
    (G.attachPathGraph u v m).Adj (.inr i) (.inl a) ↔
      (a = u ∧ i.val = 0) ∨ (a = v ∧ i.val + 1 = m) := Iff.rfl

/-- When `u = v ∨ G.Adj u v`, attaching a `0`-vertex path yields a graph isomorphic to `G`. -/
def attachPathGraphZeroIso {G : SimpleGraph V} {u v : V} (huv : u = v ∨ G.Adj u v) :
    G.attachPathGraph u v 0 ≃g G where
  toEquiv :=
    { toFun := Sum.elim id Fin.elim0
      invFun := Sum.inl
      left_inv := fun
        | .inl _ => rfl
        | .inr i => i.elim0
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro (a | i) (b | j)
    · change G.Adj a b ↔ (G.attachPathGraph u v 0).Adj (.inl a) (.inl b)
      rw [attachPathGraph_adj_inl_inl]
      refine ⟨.inl, fun h ↦ h.elim id ?_⟩
      rintro ⟨_, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact huv.elim (fun h ↦ (hne h).elim) id
      · exact huv.elim (fun h ↦ (hne h.symm).elim) Adj.symm
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0

/-- Definitional evaluation of `SimpleGraph.attachPathGraphZeroIso`. -/
theorem attachPathGraphZeroIso_def {G : SimpleGraph V} {u v : V}
    (huv : u = v ∨ G.Adj u v) (x : V ⊕ Fin 0) :
    attachPathGraphZeroIso huv x = Sum.elim id Fin.elim0 x := by rfl

/-- Evaluation of `SimpleGraph.attachPathGraphZeroIso` on `Sum.inl`. -/
@[simp]
theorem attachPathGraphZeroIso_apply {G : SimpleGraph V} {u v : V}
    (huv : u = v ∨ G.Adj u v) (a : V) :
    attachPathGraphZeroIso huv (.inl a) = a := by rfl

/-- Inverse evaluation of `SimpleGraph.attachPathGraphZeroIso`. -/
@[simp]
theorem attachPathGraphZeroIso_symm_apply {G : SimpleGraph V} {u v : V}
    (huv : u = v ∨ G.Adj u v) (a : V) :
    (attachPathGraphZeroIso huv).symm a = .inl a := by rfl

private lemma preconnected_induce_singleton {I : Type*} (T : SimpleGraph I) (x : I) :
    (T.induce ({x} : Set I)).Preconnected := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; exact .refl _

private lemma preconnected_induce_pair_adj {I : Type*} {T : SimpleGraph I} {a b : I}
    (hab : T.Adj a b) : (T.induce ({a, b} : Set I)).Preconnected := by
  have hadj : (T.induce ({a, b} : Set I)).Adj ⟨a, Set.mem_insert _ _⟩
      ⟨b, Set.mem_insert_of_mem _ rfl⟩ := hab
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hxb <;>
    rcases Set.mem_insert_iff.mp hy with rfl | hyb
  · exact .refl _
  · simp only [Set.mem_singleton_iff] at hyb; subst hyb; exact hadj.reachable
  · simp only [Set.mem_singleton_iff] at hxb; subst hxb; exact hadj.symm.reachable
  · simp only [Set.mem_singleton_iff] at hxb hyb; subst hxb hyb; exact .refl _

private lemma finite_ncard_triple_le {α : Type*} (a b c : α) :
    ({a, b, c} : Set α).Finite ∧ ({a, b, c} : Set α).ncard ≤ 3 := by
  refine ⟨Set.toFinite _, ?_⟩
  have h1 := Set.ncard_insert_le a {b, c}
  have h2 := Set.ncard_insert_le b {c}
  rw [Set.ncard_singleton] at h2
  omega

/-- Attaching an `m`-vertex path between `u` and `v` preserves `HasTreewidthLe k` whenever
`2 ≤ k` and `u = v ∨ G.Adj u v`. -/
theorem HasTreewidthLe.attachPathGraph {G : SimpleGraph V} {k : ℕ} (hG : G.HasTreewidthLe k)
    (hk : 2 ≤ k) {u v : V} (huv : u = v ∨ G.Adj u v) (m : ℕ) :
    (G.attachPathGraph u v m).HasTreewidthLe k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (attachPathGraphZeroIso huv).hasTreewidthLe_iff.mpr hG
  · rcases hG with ⟨n, T, X, hTD, hbags⟩
    obtain ⟨b₀, hu₀, hv₀⟩ : ∃ b₀ : Fin n, u ∈ X b₀ ∧ v ∈ X b₀ := by
      rcases huv with rfl | hadj
      · obtain ⟨b₀, hb₀⟩ := hTD.exists_mem_of_vertex u; exact ⟨b₀, hb₀, hb₀⟩
      · exact hTD.exists_bag_of_adj hadj
    let r₀ : Fin m := ⟨0, hm⟩
    let T' : SimpleGraph (Fin n ⊕ Fin m) := attachTree T (pathGraph m) b₀ r₀
    let Y : Fin n ⊕ Fin m → Set (V ⊕ Fin m) := fun
      | .inl t => Sum.inl '' X t
      | .inr i =>
        if hi : i.val = 0 then {.inl u, .inl v, .inr i}
        else {.inl v, .inr ⟨i.val - 1, by omega⟩, .inr i}
    have hT' : T'.IsTree := isTree_attachTree hTD.isTree (isTree_pathGraph.mpr (by omega)) b₀ r₀
    have hcov : (⋃ t, Y t) = Set.univ := by
      ext (x | j)
      · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex x; exact ⟨.inl t, by simp [Y, ht]⟩
      · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨.inr j, by by_cases hj : j.val = 0 <;> simp [Y, hj]⟩
    have hedge : ∀ ⦃x y : V ⊕ Fin m⦄, (G.attachPathGraph u v m).Adj x y →
        ∃ t : Fin n ⊕ Fin m, x ∈ Y t ∧ y ∈ Y t := by
      rintro (a | i) (b | j) hadj
      · rw [attachPathGraph_adj_inl_inl] at hadj
        rcases hadj with hab | ⟨hm0, -⟩
        · obtain ⟨t, ha, hb⟩ := hTD.exists_bag_of_adj hab
          exact ⟨.inl t, by simp [Y, ha], by simp [Y, hb]⟩
        · omega
      · rw [attachPathGraph_adj_inl_inr] at hadj
        rcases hadj with ⟨rfl, hj0⟩ | ⟨rfl, hjm⟩
        · exact ⟨.inr j, by simp [Y, hj0], by simp [Y, hj0]⟩
        · refine ⟨.inr j, ?_, ?_⟩ <;> (by_cases hj0 : j.val = 0 <;> simp [Y, hj0])
      · rw [attachPathGraph_adj_inr_inl] at hadj
        rcases hadj with ⟨rfl, hi0⟩ | ⟨rfl, him⟩
        · exact ⟨.inr i, by simp [Y, hi0], by simp [Y, hi0]⟩
        · refine ⟨.inr i, ?_, ?_⟩ <;> (by_cases hi0 : i.val = 0 <;> simp [Y, hi0])
      · rw [attachPathGraph_adj_inr_inr, pathGraph_adj] at hadj
        rcases hadj with hij | hji
        · have hj0 : j.val ≠ 0 := by omega
          refine ⟨.inr j, ?_, by simp [Y, hj0]⟩
          simp only [Y, hj0, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff,
            Sum.inr.injEq, reduceCtorEq, false_or]
          exact .inl (Fin.ext (by dsimp; omega))
        · have hi0 : i.val ≠ 0 := by omega
          refine ⟨.inr i, by simp [Y, hi0], ?_⟩
          simp only [Y, hi0, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff,
            Sum.inr.injEq, reduceCtorEq, false_or]
          exact .inl (Fin.ext (by dsimp; omega))
    have hfib : ∀ z : V ⊕ Fin m, (T'.induce {t | z ∈ Y t}).Preconnected := by
      intro z
      rw [preconnected_induce_attachTree_iff]
      cases z with
      | inl x =>
        have hpreL : (T.induce (Sum.inl ⁻¹' {t | .inl x ∈ Y t})).Preconnected := by
          have hset : (Sum.inl ⁻¹' {t | .inl x ∈ Y t}) = {t | x ∈ X t} := by ext t; simp [Y]
          rw [hset]; exact hTD.preconnected_fiber x
        have hpreR : ((pathGraph m).induce (Sum.inr ⁻¹' {t | .inl x ∈ Y t})).Preconnected := by
          by_cases hxv : x = v
          · have hset : (Sum.inr ⁻¹' {t | .inl x ∈ Y t}) = Set.univ := by
              ext i; by_cases hi : i.val = 0 <;> simp [Y, hi, hxv]
            rw [hset]
            have hconn := (isTree_pathGraph.mpr (by omega : m ≠ 0)).connected
            let f : pathGraph m →g (pathGraph m).induce Set.univ :=
              ⟨fun t ↦ ⟨t, trivial⟩, fun hadj ↦ hadj⟩
            exact fun ⟨a, _⟩ ⟨b, _⟩ ↦ (hconn a b).map f
          · by_cases hxu : x = u
            · subst hxu
              have hset : (Sum.inr ⁻¹' {t | .inl x ∈ Y t}) = {r₀} := by
                ext i
                by_cases hi : i.val = 0
                · simp [Y, hi, r₀, Fin.ext_iff]
                · simp [Y, hi, hxv, r₀, Fin.ext_iff]
              rw [hset]; exact preconnected_induce_singleton _ _
            · have hset : (Sum.inr ⁻¹' {t | .inl x ∈ Y t}) = ∅ := by
                ext i; by_cases hi : i.val = 0 <;> simp [Y, hi, hxu, hxv]
              rw [hset]; exact fun ⟨_, h⟩ ↦ h.elim
        refine ⟨hpreL, hpreR, fun _ hneR ↦ ?_⟩
        obtain ⟨i, hi⟩ := hneR
        have hxuv : x = u ∨ x = v := by
          by_cases hi0 : i.val = 0 <;> simp [Y, hi0] at hi <;> tauto
        exact ⟨by rcases hxuv with rfl | rfl <;> simp [Y, hu₀, hv₀],
          by rcases hxuv with rfl | rfl <;> simp [Y, r₀]⟩
      | inr j =>
        have hsetL : (Sum.inl ⁻¹' {t | .inr j ∈ Y t}) = ∅ := by ext t; simp [Y]
        refine ⟨by rw [hsetL]; exact fun ⟨_, h⟩ ↦ h.elim, ?_, fun ⟨_, h⟩ ↦ by simp [hsetL] at h⟩
        by_cases hj_last : j.val + 1 < m
        · let j' : Fin m := ⟨j.val + 1, hj_last⟩
          have hsetR : (Sum.inr ⁻¹' {t | .inr j ∈ Y t}) = {j, j'} := by
            ext i
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_insert_iff,
              Set.mem_singleton_iff]
            by_cases hi0 : i.val = 0
            · simp only [Y, hi0, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff,
                reduceCtorEq, Sum.inr.injEq, false_or]
              refine ⟨fun h ↦ .inl h.symm, fun h ↦ h.elim Eq.symm fun h' ↦ ?_⟩
              exfalso; have := congrArg Fin.val h'; dsimp [j'] at this; omega
            · simp only [Y, hi0, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff,
                reduceCtorEq, Sum.inr.injEq, false_or]
              constructor
              · rintro (h1 | rfl)
                · right; exact Fin.ext (by have := congrArg Fin.val h1; dsimp [j'] at *; omega)
                · exact .inl rfl
              · rintro (rfl | rfl)
                · exact .inr rfl
                · exact .inl (Fin.ext (by simp [j']))
          rw [hsetR]; exact preconnected_induce_pair_adj (pathGraph_adj.mpr (.inl rfl))
        · have hsetR : (Sum.inr ⁻¹' {t | .inr j ∈ Y t}) = {j} := by
            ext i
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
            by_cases hi0 : i.val = 0
            · simp [Y, hi0, eq_comm]
            · simp only [Y, hi0, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff,
                reduceCtorEq, Sum.inr.injEq, false_or]
              refine ⟨fun h ↦ h.elim (fun h1 ↦ ?_) Eq.symm, fun h ↦ .inr h.symm⟩
              exfalso; have := congrArg Fin.val h1; dsimp at this; omega
          rw [hsetR]; exact preconnected_induce_singleton _ _
    have hwidth : ∀ t : Fin n ⊕ Fin m, (Y t).Finite ∧ (Y t).ncard ≤ k + 1 := by
      rintro (t | i)
      · exact ⟨(hbags t).1.image Sum.inl,
          (Set.ncard_image_of_injective _ Sum.inl_injective).symm ▸ (hbags t).2⟩
      · by_cases hi0 : i.val = 0
        · simp only [Y, hi0, ↓reduceDIte]
          have h3 := finite_ncard_triple_le (.inl u : V ⊕ Fin m) (.inl v) (.inr i)
          exact ⟨h3.1, h3.2.trans (by omega)⟩
        · simp only [Y, hi0, ↓reduceDIte]
          have h3 := finite_ncard_triple_le (.inl v : V ⊕ Fin m)
            (.inr ⟨i.val - 1, by omega⟩) (.inr i)
          exact ⟨h3.1, h3.2.trans (by omega)⟩
    exact HasTreewidthLe.of_finite ⟨⟨hT', hcov, hedge, hfib⟩, hwidth⟩

/-- On a finite vertex type `V`, attaching an `m`-vertex path between `u` and `v` satisfies
`(G.attachPathGraph u v m).treewidth ≤ max G.treewidth 2` whenever `u = v ∨ G.Adj u v`. -/
theorem treewidth_attachPathGraph_le [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : u = v ∨ G.Adj u v) (m : ℕ) :
    (G.attachPathGraph u v m).treewidth ≤ max G.treewidth 2 :=
  treewidth_le_iff.mpr
    ((G.hasTreewidthLe_treewidth.mono (le_max_left _ _)).attachPathGraph
      (le_max_right _ _) huv m)

/-- Every surjective map `π : V → W` with connected preimage fibers exhibits `G.map π` as a minor
of `G`. -/
theorem IsMinor.map_of_surjective_connected {G : SimpleGraph V} {π : V → W}
    (hsurj : Function.Surjective π) (hconn : ∀ w : W, (G.induce (π ⁻¹' {w})).Connected) :
    IsMinor (G.map π) G := by
  refine (isMinor_iff _ _).mpr ⟨fun w ↦ π ⁻¹' {w}, fun w ↦ ?_, hconn, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hsurj w; exact ⟨v, hv⟩
  · intro w₁ w₂ hne; rw [Set.disjoint_left]; exact fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  · intro w₁ w₂ hadj; obtain ⟨_, x, y, hxy, hx, hy⟩ := hadj; exact ⟨x, hx, y, hy, hxy⟩

/-- Treewidth bound under surjective maps with connected fibers. -/
theorem HasTreewidthLe.map_of_surjective_connected {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasTreewidthLe k) {π : V → W} (hsurj : Function.Surjective π)
    (hconn : ∀ w : W, (G.induce (π ⁻¹' {w})).Connected) :
    (G.map π).HasTreewidthLe k := hG.of_isMinor (IsMinor.map_of_surjective_connected hsurj hconn)

/-- On finite vertex types, `(G.map π).treewidth ≤ G.treewidth` for every surjective map with
connected fibers. -/
theorem treewidth_map_le_of_surjective_connected [Finite V] [Finite W] {G : SimpleGraph V}
    {π : V → W} (hsurj : Function.Surjective π)
    (hconn : ∀ w : W, (G.induce (π ⁻¹' {w})).Connected) :
    (G.map π).treewidth ≤ G.treewidth :=
  (IsMinor.map_of_surjective_connected hsurj hconn).treewidth_le

/-- Every quotient of `G` by a `G`-connected equivalence relation `s` is a minor of `G`. -/
theorem IsMinor.map_quotient {G : SimpleGraph V} {s : Setoid V}
    (hs : ∀ v : V, (G.induce {x : V | s.r x v}).Connected) :
    IsMinor (G.map (Quotient.mk s)) G := (isConnectedSetoid_iff G s |>.mpr hs).isMinor_quotientGraph

/-- Taking a quotient by a `G`-connected equivalence relation preserves `HasTreewidthLe k`. -/
theorem HasTreewidthLe.map_quotient {G : SimpleGraph V} {k : ℕ} (hG : G.HasTreewidthLe k)
    {s : Setoid V} (hs : ∀ v : V, (G.induce {x : V | s.r x v}).Connected) :
    (G.map (Quotient.mk s)).HasTreewidthLe k := hG.of_isMinor (IsMinor.map_quotient hs)

/-- On a finite vertex type `V`, quotienting by a `G`-connected equivalence relation cannot increase
treewidth. -/
theorem treewidth_map_quotient_le [Finite V] {G : SimpleGraph V} {s : Setoid V}
    (hs : ∀ v : V, (G.induce {x : V | s.r x v}).Connected) :
    (G.map (Quotient.mk s)).treewidth ≤ G.treewidth :=
  have : Finite (Quotient s) := Finite.of_surjective _ Quotient.exists_rep
  (IsMinor.map_quotient hs).treewidth_le

/-- Contracting an edge `{u, v}` (`G.Adj u v`) via an equivalence relation identifying `u` and
`v` preserves `HasTreewidthLe k`. -/
theorem HasTreewidthLe.contract_edge_pair {G : SimpleGraph V} {k : ℕ} (hG : G.HasTreewidthLe k)
    {u v : V} (hadj : G.Adj u v) {s : Setoid V}
    (hs : ∀ x y : V, s.r x y ↔ x = y ∨ s(x, y) = s(u, v)) :
    (G.map (Quotient.mk s)).HasTreewidthLe k := by
  refine hG.map_quotient fun w ↦ ?_
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨w, s.refl w⟩⟩⟩
  rcases (hs x y).mp (s.trans hx (s.symm hy)) with rfl | hpair
  · exact .refl _
  · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Adj.reachable hadj
    · exact Adj.reachable hadj.symm

/-- On a finite vertex type `V`, contracting an edge `{u, v}` (`G.Adj u v`) does not increase
treewidth. -/
theorem treewidth_contract_edge_pair_le [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {s : Setoid V}
    (hs : ∀ x y : V, s.r x y ↔ x = y ∨ s(x, y) = s(u, v)) :
    (G.map (Quotient.mk s)).treewidth ≤ G.treewidth :=
  treewidth_le_iff.mpr (G.hasTreewidthLe_treewidth.contract_edge_pair hadj hs)

end PathAttachmentAndContraction

end SimpleGraph

namespace Combinatorics.Multigraph

/-- Contracting an edge `e₀` of a finite-vertex multigraph `G` does not increase its treewidth. -/
theorem treewidth_contractEdge_le {V E : Type*} [Finite V] (G : Multigraph V E) (e₀ : E) :
    (G.contractEdge e₀).treewidth ≤ G.treewidth := by
  classical
  have : Finite (Quotient (G.contractSetoid e₀)) := Finite.of_surjective _ Quotient.exists_rep
  rw [treewidth_def, treewidth_def]
  have hle : (G.contractEdge e₀).toSimpleGraph ≤
      G.toSimpleGraph.map (Quotient.mk (G.contractSetoid e₀)) := by
    rintro c₁ c₂ hadj
    rw [toSimpleGraph_adj, adj_iff] at hadj
    obtain ⟨hne, e, he⟩ := hadj
    induction hG : G.ends e.1 using Sym2.ind with
    | _ x y =>
      have hxy_ne : x ≠ y := by
        rintro rfl
        have hdiag : s(c₁, c₂).IsDiag := by rw [← he, contractEdge_ends, hG]; simp
        exact hne (Sym2.mk_isDiag_iff.mp hdiag)
      have hxy_adj : G.toSimpleGraph.Adj x y :=
        (toSimpleGraph_adj G).mpr ((adj_iff G).mpr ⟨hxy_ne, e.1, hG⟩)
      have heq : s(c₁, c₂) = s(Quotient.mk (G.contractSetoid e₀) x,
          Quotient.mk (G.contractSetoid e₀) y) := by
        rw [← he, contractEdge_ends, hG, Sym2.map_mk]
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact SimpleGraph.map_adj_apply' hxy_adj hne
      · exact SimpleGraph.map_adj_apply' hxy_adj.symm hne
  have hmap_le : (G.toSimpleGraph.map (Quotient.mk (G.contractSetoid e₀))).treewidth ≤
      G.toSimpleGraph.treewidth := by
    rcases G.exists_isLink e₀ with ⟨u, v, huv⟩
    by_cases hloop : u = v
    · subst hloop
      have hs : ∀ w : V,
          (G.toSimpleGraph.induce {x : V | (G.contractSetoid e₀).r x w}).Connected := fun w ↦ by
        refine (SimpleGraph.connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_,
          ⟨⟨w, (G.contractSetoid e₀).refl w⟩⟩⟩
        have hrel : (G.contractSetoid e₀).r x y :=
          (G.contractSetoid e₀).trans hx ((G.contractSetoid e₀).symm hy)
        rw [contractSetoid_rel, huv.ends_eq, Sym2.eq_iff] at hrel
        rcases hrel with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .refl _
      exact SimpleGraph.treewidth_map_quotient_le hs
    · have hadj : G.toSimpleGraph.Adj u v :=
        (toSimpleGraph_adj G).mpr ((adj_iff G).mpr ⟨hloop, e₀, huv.ends_eq⟩)
      refine SimpleGraph.treewidth_contract_edge_pair_le hadj fun x y ↦ ?_
      rw [contractSetoid_rel, huv.ends_eq]
      exact or_congr_right eq_comm
  exact (SimpleGraph.treewidth_mono hle).trans hmap_le

end Combinatorics.Multigraph

namespace SimpleGraph

section Witnesses

/-- Positive witness: `pathGraph 3` admits a width-`1` fine tree decomposition on `pathGraph 3`
rooted at `0` with bags `{0, 1}`, `{1}`, and `{1, 2}`, exhibiting both strict containment
directions and full bags of cardinality `2`. -/
theorem isFineTreeDecomposition_pathGraph_three :
    let X : Fin 3 → Set (Fin 3) := ![{0, 1}, {1}, {1, 2}]
    (pathGraph 3).IsFineTreeDecomposition (pathGraph 3) X 0 ∧
      (pathGraph 3).IsTreeDecompositionOfWidthLe (pathGraph 3) X 1 ∧
      IsFullBag X 1 0 ∧ IsFullBag X 1 2 := by
  intro X
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hTD : (pathGraph 3).IsTreeDecomposition (pathGraph 3) X := by
    refine ⟨hT, ?_, ?_, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      fin_cases v
      · exact ⟨0, by simp [X]⟩
      · exact ⟨1, by simp [X]⟩
      · exact ⟨2, by simp [X]⟩
    · intro u v hadj
      fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at hadj
      · exact ⟨0, by simp [X], by simp [X]⟩
      · exact ⟨0, by simp [X], by simp [X]⟩
      · exact ⟨2, by simp [X], by simp [X]⟩
      · exact ⟨2, by simp [X], by simp [X]⟩
    · intro v ⟨a, ha⟩ ⟨b, hb⟩
      fin_cases v
      · fin_cases a <;> fin_cases b <;> simp [X] at ha hb; exact .refl _
      · let f : pathGraph 3 →g (pathGraph 3).induce {t | (1 : Fin 3) ∈ X t} :=
          ⟨fun t ↦ ⟨t, by fin_cases t <;> simp [X]⟩, fun h ↦ h⟩
        exact (hT.connected a b).map f
      · fin_cases a <;> fin_cases b <;> simp [X] at ha hb; exact .refl _
  refine ⟨⟨hTD, fun p c hc ↦ ?_⟩, ⟨hTD, fun t ↦ ?_⟩, ?_, ?_⟩
  · have hadj := hc.adj
    fin_cases p <;> fin_cases c <;> simp [pathGraph_adj] at hadj
    · right; refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · have hx1 : x = 1 := by simpa [X] using hx
        subst hx1; simp [X]
      · have h0 : (0 : Fin 3) ∈ X 1 := hsub (by simp [X]); simp [X] at h0
    · exact (hc.ne_root rfl).elim
    · left; refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · have hx1 : x = 1 := by simpa [X] using hx
        subst hx1; simp [X]
      · have h2 : (2 : Fin 3) ∈ X 1 := hsub (by simp [X]); simp [X] at h2
    · have h01 : hTD.isTree.IsChild 0 0 1 :=
        ⟨by simp [pathGraph_adj], hTD.isTree.isAncestor_root 0 1⟩
      exact absurd (hc.unique_parent h01) (by decide)
  · fin_cases t
    · refine ⟨Set.toFinite _, ?_⟩
      change ({(0 : Fin 3), 1} : Set (Fin 3)).ncard ≤ 2
      exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    · refine ⟨Set.toFinite _, ?_⟩
      change ({(1 : Fin 3)} : Set (Fin 3)).ncard ≤ 2; simp
    · refine ⟨Set.toFinite _, ?_⟩
      change ({(1 : Fin 3), 2} : Set (Fin 3)).ncard ≤ 2
      exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  · rw [isFullBag_iff]; change ({(0 : Fin 3), 1} : Set (Fin 3)).ncard = 2
    rw [Set.ncard_pair (by decide)]
  · rw [isFullBag_iff]; change ({(1 : Fin 3), 2} : Set (Fin 3)).ncard = 2
    rw [Set.ncard_pair (by decide)]

/-- Negative witness: constant bags `(fun _ ↦ Set.univ)` along `pathGraph 2` fail
`IsFineTreeDecomposition` of `completeGraph (Fin 2)`. -/
theorem not_isFineTreeDecomposition_constant_pathGraph_two :
    ¬ (completeGraph (Fin 2)).IsFineTreeDecomposition (pathGraph 2) (fun _ ↦ Set.univ) 0 := by
  intro h
  have hc : h.isTree.IsChild 0 0 1 :=
    ⟨by simp [pathGraph_adj], h.isTree.isAncestor_root 0 1⟩
  exact h.child_bag_ne hc rfl

/-- Attaching a `2`-vertex path to `(⊥ : SimpleGraph (Fin 1))` at `0` yields a graph isomorphic to
the triangle `completeGraph (Fin 3)`. -/
def attachPathGraphBotFin1TwoIsoK3 :
    (⊥ : SimpleGraph (Fin 1)).attachPathGraph 0 0 2 ≃g completeGraph (Fin 3) where
  toEquiv :=
    { toFun := fun
        | .inl _ => 0
        | .inr 0 => 1
        | .inr 1 => 2
      invFun := fun
        | 0 => .inl 0
        | 1 => .inr 0
        | 2 => .inr 1
      left_inv := fun
        | .inl x => by fin_cases x; rfl
        | .inr i => by fin_cases i <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  map_rel_iff' := by
    rintro (a | i) (b | j)
    · fin_cases a; fin_cases b; simp
    · fin_cases a; fin_cases j <;> simp
    · fin_cases i <;> fin_cases b <;> simp
    · fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]

/-- Definitional evaluation of `attachPathGraphBotFin1TwoIsoK3`. -/
theorem attachPathGraphBotFin1TwoIsoK3_def (x : Fin 1 ⊕ Fin 2) :
    attachPathGraphBotFin1TwoIsoK3 x =
      match x with
      | .inl _ => 0
      | .inr 0 => 1
      | .inr 1 => 2 := by rfl

/-- Evaluation of `attachPathGraphBotFin1TwoIsoK3` on `Sum.inl`. -/
@[simp]
theorem attachPathGraphBotFin1TwoIsoK3_apply_inl (a : Fin 1) :
    attachPathGraphBotFin1TwoIsoK3 (.inl a) = 0 := by rfl

/-- Evaluation of `attachPathGraphBotFin1TwoIsoK3` on `Sum.inr 0`. -/
@[simp]
theorem attachPathGraphBotFin1TwoIsoK3_apply_inr_zero :
    attachPathGraphBotFin1TwoIsoK3 (.inr 0) = 1 := by rfl

/-- Evaluation of `attachPathGraphBotFin1TwoIsoK3` on `Sum.inr 1`. -/
@[simp]
theorem attachPathGraphBotFin1TwoIsoK3_apply_inr_one :
    attachPathGraphBotFin1TwoIsoK3 (.inr 1) = 2 := by rfl

/-- Inverse evaluation of `attachPathGraphBotFin1TwoIsoK3` at `0`. -/
@[simp]
theorem attachPathGraphBotFin1TwoIsoK3_symm_apply_zero :
    attachPathGraphBotFin1TwoIsoK3.symm 0 = .inl 0 := by rfl

/-- Inverse evaluation of `attachPathGraphBotFin1TwoIsoK3` at `1`. -/
@[simp]
theorem attachPathGraphBotFin1TwoIsoK3_symm_apply_one :
    attachPathGraphBotFin1TwoIsoK3.symm 1 = .inr 0 := by rfl

/-- Inverse evaluation of `attachPathGraphBotFin1TwoIsoK3` at `2`. -/
@[simp]
theorem attachPathGraphBotFin1TwoIsoK3_symm_apply_two :
    attachPathGraphBotFin1TwoIsoK3.symm 2 = .inr 1 := by rfl

/-- Sharpness counterexample for `k = 1` path attachment: `(⊥ : SimpleGraph (Fin 1))` has
treewidth `0 ≤ 1`, whereas attaching a `2`-vertex path from `0` to `0` produces a `3`-cycle of
treewidth `2 > 1` (while remaining of treewidth `≤ 2`). -/
theorem exists_attachPathGraph_treewidth_one_to_two :
    (⊥ : SimpleGraph (Fin 1)).HasTreewidthLe 1 ∧
      (⊥ : SimpleGraph (Fin 1)).treewidth = 0 ∧
      ¬ ((⊥ : SimpleGraph (Fin 1)).attachPathGraph 0 0 2).HasTreewidthLe 1 ∧
      ((⊥ : SimpleGraph (Fin 1)).attachPathGraph 0 0 2).treewidth = 2 ∧
      ((⊥ : SimpleGraph (Fin 1)).attachPathGraph 0 0 2).HasTreewidthLe 2 := by
  have htw : ((⊥ : SimpleGraph (Fin 1)).attachPathGraph 0 0 2).treewidth = 2 := by
    rw [attachPathGraphBotFin1TwoIsoK3.treewidth_eq,
      treewidth_completeGraph_fin]
  refine ⟨(treewidth_le_iff.mp (by simp)), by simp, ?_, htw, ?_⟩
  · rw [← treewidth_le_iff, htw]; omega
  · exact (treewidth_le_iff.mp (by simp : (⊥ : SimpleGraph (Fin 1)).treewidth ≤ 2)).attachPathGraph
      le_rfl (.inl rfl) 2

end Witnesses

end SimpleGraph

namespace Combinatorics.Multigraph

private def thetaToSimpleIso : thetaMultigraph.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2)
    where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' := fun {u v} ↦ by
    fin_cases u <;> fin_cases v <;> simp [toSimpleGraph_adj, adj_iff]

/-- The loopless non-simple `3`-edge dipole multigraph `thetaMultigraph` has treewidth `1`. -/
theorem thetaMultigraph_treewidth : thetaMultigraph.treewidth = 1 := by
  rw [treewidth_def, thetaToSimpleIso.treewidth_eq, SimpleGraph.treewidth_completeGraph_fin]

/-- The loopless non-simple `3`-edge dipole multigraph `thetaMultigraph` has pathwidth `1`. -/
theorem thetaMultigraph_pathwidth : thetaMultigraph.pathwidth = 1 := by
  rw [pathwidth_def, thetaToSimpleIso.pathwidth_eq, SimpleGraph.pathwidth_completeGraph_fin]

/-- The `2`-loop bouquet multigraph `bouquetMultigraph` has treewidth `0`. -/
theorem bouquetMultigraph_treewidth : bouquetMultigraph.treewidth = 0 := by
  rw [treewidth_eq_zero_iff, bouquetMultigraph_toSimpleGraph]

end Combinatorics.Multigraph
