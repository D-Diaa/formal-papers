module

public import PaperLib.Combinatorics.Matroid.EdmondsIntersectionTutte.TutteRecipe
public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import PaperLib.Combinatorics.NowhereZeroFlow.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

import PaperLib.Combinatorics.Matroid.TutteEval
import PaperLib.Combinatorics.Matroid.UniformTutte
import PaperLib.Combinatorics.Matroid.Connectivity
import PaperLib.Combinatorics.Matroid.Rank
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Delete
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Delete
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Matroids, Polynomial Specializations, and Brylawski Universal Recipe

Constructs canonical cycle matroids on multigraphs (`graphCycleMatroid`) and simple graphs
(`simpleGraphCycleMatroid`), proves all four classical specializations of `tutteRecipe` under
standard Lean axioms (matroid characteristic polynomial, simple-graph chromatic polynomial,
nowhere-zero group flow counts, and all-terminal reliability), bundles the full theory into
`Combinatorics.ZaslavskyWhitneyEdmonds.tuttePolynomial_brylawskiUniversal_recipe`, and provides
positive and negative sharpness witnesses on `U_{2,3}`, `K_3`, and `U_{1,3}`.

Note: `graphCycleMatroid`, `simpleGraphCycleMatroid`, `graphFlowCount`, and
`simpleGraphReliability` (together with `tutteRecipe`) are retained locally because the upstream
modules `TutteUniversality`, `CycleMatroid`, `GraphicTutte`, `GroupFlow`, `FlowPolynomial`,
`DeletionChromaticSum`, and `Reliability.{Defs,Basic}` transitively fail to build on `HEAD` via
`Graph.Bipartite`, `Graph.Degree`, and `Reliability.Defs`.
-/

public section

open Set Function
open scoped Graph Matroid

universe u v w

namespace Combinatorics.ZaslavskyWhitneyEdmonds

/-! ### 1. Canonical Cycle Matroid on `Graph` and `SimpleGraph` -/

section CycleMatroid

private lemma exists_finite_vertex_cover_of_edges {α : Type u} {β : Type v} (G : Graph α β)
    {S : Set β} (hS : S ⊆ E(G)) (hSfin : S.Finite) :
    ∃ W ⊆ V(G), W.Finite ∧ ∀ ⦃e : β⦄ ⦃a b : α⦄, e ∈ S → G.IsLink e a b → a ∈ W ∧ b ∈ W := by
  classical
  let endPair : β → Set α := fun e ↦ if he : e ∈ E(G) then
    let h1 := G.exists_isLink_of_mem_edgeSet he; {h1.choose, h1.choose_spec.choose} else ∅
  refine ⟨⋃ e ∈ S, endPair e, iUnion₂_subset fun e _ ↦ ?_, hSfin.biUnion fun e _ ↦ ?_, ?_⟩
  · dsimp only [endPair]; split_ifs with he
    · have hl := (G.exists_isLink_of_mem_edgeSet he).choose_spec.choose_spec
      exact insert_subset hl.left_mem (singleton_subset_iff.mpr hl.right_mem)
    · exact empty_subset _
  · dsimp only [endPair]; split_ifs <;> [exact (finite_singleton _).insert _; exact finite_empty]
  · intro e a b heS hab; have heG : e ∈ E(G) := hS heS
    have hspec := (G.exists_isLink_of_mem_edgeSet heG).choose_spec.choose_spec
    have haW : ∀ z, z ∈ endPair e → z ∈ ⋃ e ∈ S, endPair e := fun z hz ↦ mem_biUnion heS hz
    rcases hab.eq_and_eq_or_eq_and_eq hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨haW _ (by simp [endPair, heG]), haW _ (by simp [endPair, heG])⟩

private lemma graph_isForest_restrict_empty {α : Type u} {β : Type v} (G : Graph α β) :
    (G.restrict ∅).IsForest := by
  rw [Graph.isForest_def]; intro _ p hp
  cases p with | nil => exact hp.ne_nil rfl | cons e h _ => exact notMem_empty e h.1

private lemma graph_restrict_deleteEdges_singleton {α : Type u} {β : Type v}
    (G : Graph α β) (F : Set β) (e : β) : (G.restrict F).deleteEdges {e} =
      G.restrict (F \ {e}) := by
  refine (Graph.Compatible.of_le_le (Graph.deleteEdges_le.trans Graph.restrict_le)
    Graph.restrict_le).ext rfl ?_
  ext f; simp only [Graph.edgeSet_deleteEdges, Graph.edgeSet_restrict, mem_sdiff, mem_inter_iff,
    mem_singleton_iff]; tauto

private lemma graph_componentCount_noEdge {α : Type u} {β : Type v}
    (G : Graph α β) : (G.restrict ∅).componentCount = V(G).ncard := by
  rw [Graph.componentCount_def, ← Nat.card_coe_set_eq]
  have hnil : ∀ ⦃x y : α⦄ (p : (G.restrict ∅).Walk x y), x = y := fun x y p ↦ by
    cases p with | nil => rfl | cons e h _ => exact absurd h.1 (notMem_empty e)
  let φ : V(G) → (G.restrict ∅).ConnectedComponent :=
    fun x ↦ (G.restrict ∅).connectedComponentOf x.1 (by simp [x.2])
  refine (Nat.card_congr (Equiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun C ↦ ?_⟩)).symm
  · exact Subtype.ext (((((G.restrict ∅).connectedComponentOf_eq_connectedComponentOf_iff _ _).mp
      hxy)).elim fun p ↦ hnil p)
  · obtain ⟨x, hx⟩ := C.2.nonempty
    exact ⟨⟨x, by simpa using C.2.le.vertexSet_mono hx⟩,
      (Graph.ConnectedComponent.eq_connectedComponentOf hx).symm⟩

private lemma graph_forest_componentCount_add_ncard {α : Type u} {β : Type v} :
    ∀ (n : ℕ) (G : Graph α β) [Finite V(G)] (F : Set β),
      F ⊆ E(G) → F.Finite → (G.restrict F).IsForest → F.ncard = n →
      (G.restrict F).componentCount + F.ncard = V(G).ncard
  | 0, G, _, F, _, hFfin, _, hn => by
    obtain rfl : F = ∅ := (ncard_eq_zero hFfin).mp hn; rw [ncard_empty, add_zero,
      graph_componentCount_noEdge]
  | n + 1, G, _, F, hFE, hFfin, hfor, hn => by
    obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (by omega : F.ncard ≠ 0)
    have hbr : (G.restrict F).IsBridge e := hfor.isBridge ⟨hFE he, he⟩
    have : Finite V(G.restrict F) := by simpa using ‹Finite V(G)›
    have hdel : ((G.restrict F).deleteEdges {e}).componentCount =
        (G.restrict F).componentCount + 1 := hbr.componentCount_deleteEdges
    rw [graph_restrict_deleteEdges_singleton] at hdel
    have := ncard_sdiff_singleton_add_one he hFfin
    have := graph_forest_componentCount_add_ncard n G (F \ {e})
      (sdiff_subset.trans hFE) hFfin.sdiff (hfor.anti (G.restrict_mono_right sdiff_subset))
        (by omega)
    omega

private lemma graph_componentCount_le_of_reachable_imp {α : Type u} {β : Type v}
    (G₁ G₂ : Graph α β) [Finite V(G₁)] [Finite V(G₂)]
    (hV : V(G₁) = V(G₂)) (hr : ∀ ⦃x y : α⦄, G₁.Reachable x y → G₂.Reachable x y) :
    G₂.componentCount ≤ G₁.componentCount := by
  rw [Graph.componentCount_eq_natCard_toSimpleGraph, Graph.componentCount_eq_natCard_toSimpleGraph]
  let f : G₁.toSimpleGraph.ConnectedComponent → G₂.toSimpleGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v ↦ G₂.toSimpleGraph.connectedComponentMk ⟨v.1, hV.subset v.2⟩) fun v w p _ ↦ by
        rw [Graph.toSimpleGraph_connectedComponentMk_eq_iff]
        exact hr (Graph.toSimpleGraph_reachable_iff.mp p.reachable)
  have hsurj : Function.Surjective f := fun C ↦ by
    induction C using SimpleGraph.ConnectedComponent.ind with | h w =>
    exact ⟨G₁.toSimpleGraph.connectedComponentMk ⟨w.1, hV.symm.subset w.2⟩, rfl⟩
  let _ := Fintype.ofFinite G₁.toSimpleGraph.ConnectedComponent
  let _ := Fintype.ofFinite G₂.toSimpleGraph.ConnectedComponent
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective f hsurj

private lemma graph_isForest_insert_of_not_reachable {α : Type u} {β : Type v}
    {G : Graph α β} {I : Set β} (_hI : I ⊆ E(G)) (hfor : (G.restrict I).IsForest)
    {e : β} {x y : α} (he : G.IsLink e x y) (hnot : ¬ (G.restrict I).Reachable x y) :
    (G.restrict (insert e I)).IsForest := by
  have heI : e ∉ I := fun h ↦ hnot (Graph.IsLink.reachable ⟨h, he⟩)
  rw [Graph.isForest_def]; intro u p hp
  have hdel : (G.restrict (insert e I)).deleteEdges {e} = G.restrict I := by
    rw [graph_restrict_deleteEdges_singleton, insert_sdiff_self_of_notMem heI]
  have hbr : (G.restrict (insert e I)).IsBridge e := (show (G.restrict (insert e I)).IsLink e x y
    from ⟨mem_insert e I, he⟩).isBridge_iff_not_reachable_deleteEdges.mpr (hdel ▸ hnot)
  have he_not : e ∉ p.edges := hbr.notMem_edges_of_isCycle hp
  have hle : G.restrict I ≤ G.restrict (insert e I) := G.restrict_mono_right (subset_insert e I)
  have hsub : ∀ f ∈ p.edges, f ∈ E(G.restrict I) := fun f hf ↦ by
    have hf' := p.edges_subset_edgeSet hf; rw [Graph.edgeSet_restrict] at hf' ⊢
    exact ⟨hf'.1, (hf'.2).resolve_left fun hfe ↦ he_not (hfe ▸ hf)⟩
  exact Graph.isForest_def.mp hfor (p.transfer hle hsub)
    ((Graph.Walk.isCycle_transfer hle p hsub).mpr hp)

private lemma graph_cycle_aug_finite {α : Type u} {β : Type v}
    (G : Graph α β) {I J : Set β} (hIE : I ⊆ E(G)) (hI : (G.restrict I).IsForest)
    (hIfin : I.Finite) (hJE : J ⊆ E(G)) (hJ : (G.restrict J).IsForest)
    (hJfin : J.Finite) (hcard : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ insert e I ⊆ E(G) ∧ (G.restrict (insert e I)).IsForest := by
  classical
  obtain ⟨W, hWV, hWfin, hlink_W⟩ :=
    exists_finite_vertex_cover_of_edges G (union_subset hIE hJE) (hIfin.union hJfin)
  let H : Graph α β := G.induce W
  have : Finite V(H) := hWfin.to_subtype
  have hH_le : H ≤ G := Graph.induce_le hWV
  have hsub_H : I ∪ J ⊆ E(H) := fun e heIJ ↦ by
    obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet ((union_subset hIE hJE) heIJ)
    obtain ⟨haW, hbW⟩ := hlink_W heIJ hab
    exact (show H.IsLink e a b by simp only [H, Graph.induce_isLink]; exact ⟨hab, haW,
      hbW⟩).edge_mem
  have := graph_forest_componentCount_add_ncard I.ncard H I
    (subset_union_left.trans hsub_H) hIfin (hI.anti (Graph.restrict_mono_left hH_le I)) rfl
  have := graph_forest_componentCount_add_ncard J.ncard H J
    (subset_union_right.trans hsub_H) hJfin (hJ.anti (Graph.restrict_mono_left hH_le J)) rfl
  have hex : ∃ e ∈ J, ∃ x y, G.IsLink e x y ∧ ¬ (H.restrict I).Reachable x y := by
    by_contra hnone; push Not at hnone
    have hreach : ∀ ⦃x y : α⦄, (H.restrict J).Reachable x y → (H.restrict I).Reachable x y := by
      intro x y hxy; obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp hxy; clear hxy
      induction p with
      | nil => exact Graph.Reachable.refl hx
      | @cons u v z e he p ih => exact (hnone e he.1 u v he.2.1).trans (ih he.right_mem)
    have : Finite V(H.restrict J) := by simpa using ‹Finite V(H)›
    have : Finite V(H.restrict I) := by simpa using ‹Finite V(H)›
    have := graph_componentCount_le_of_reachable_imp (H.restrict J) (H.restrict I) rfl hreach; omega
  obtain ⟨e, heJ, x, y, hexy, hnotH⟩ := hex
  have heI : e ∉ I := fun h ↦ by
    obtain ⟨hxW, hyW⟩ := hlink_W (Or.inl h) hexy
    exact hnotH (Graph.IsLink.reachable ⟨h, by simp [H, Graph.induce_isLink, hexy, hxW, hyW]⟩)
  have hnotG : ¬ (G.restrict I).Reachable x y := fun hG ↦ by
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hG
    have hp_edges : ∀ f ∈ p.edges, f ∈ E(H.restrict I) := fun f hf ↦ by
      have hf' := p.edges_subset_edgeSet hf; rw [Graph.edgeSet_restrict] at hf' ⊢
      exact ⟨hsub_H (Or.inl hf'.2), hf'.2⟩
    exact hnotH ((p.transfer (Graph.restrict_mono_left hH_le I) hp_edges).reachable
      (hlink_W (Or.inr heJ) hexy).1)
  exact ⟨e, heJ, heI, insert_subset (hJE heJ) hIE,
    graph_isForest_insert_of_not_reachable hIE hI hexy hnotG⟩

private lemma graph_cycle_compact {α : Type u} {β : Type v} (G : Graph α β) (I : Set β)
    (hcomp : ∀ J ⊆ I, J.Finite → J ⊆ E(G) ∧ (G.restrict J).IsForest) :
    I ⊆ E(G) ∧ (G.restrict I).IsForest := by
  refine ⟨fun e he ↦ (hcomp {e} (singleton_subset_iff.mpr he) (finite_singleton e)).1 rfl, ?_⟩
  rw [Graph.isForest_def]; intro u p hp
  let J : Set β := {e | e ∈ p.edges}
  have hJI : J ⊆ I := fun e he ↦ (p.edges_subset_edgeSet he).2
  have hle : G.restrict J ≤ G.restrict I := G.restrict_mono_right hJI
  have hp_sub : ∀ e ∈ p.edges, e ∈ E(G.restrict J) := fun e he ↦ ⟨(p.edges_subset_edgeSet he).1, he⟩
  exact Graph.isForest_def.mp (hcomp J hJI p.edges.finite_toSet).2 (p.transfer hle hp_sub)
    ((Graph.Walk.isCycle_transfer hle p hp_sub).mpr hp)

/-- Canonical cycle matroid `M(G)` on the edge type `β` of `G : Graph α β`. -/
noncomputable def graphCycleMatroid {α : Type u} {β : Type v} (G : Graph α β) : Matroid β :=
  (IndepMatroid.ofFinitaryCardAugment (E := E(G))
    (Indep := fun I ↦ I ⊆ E(G) ∧ (G.restrict I).IsForest)
    (indep_empty := ⟨empty_subset _, graph_isForest_restrict_empty G⟩)
    (indep_subset := fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, hJ.2.anti (G.restrict_mono_right hIJ)⟩)
    (indep_aug := fun _ _ ⟨hIE, hI⟩ hIfin ⟨hJE, hJ⟩ hJfin hcard ↦
      graph_cycle_aug_finite G hIE hI hIfin hJE hJ hJfin hcard)
    (indep_compact := graph_cycle_compact G) (subset_ground := fun _ hI ↦ hI.1)).matroid

/-- Unfolded ground-set and independence specification of `graphCycleMatroid`. -/
theorem graphCycleMatroid_def {α : Type u} {β : Type v} (G : Graph α β) :
    (graphCycleMatroid G).E = E(G) ∧
      ∀ I, (graphCycleMatroid G).Indep I ↔ I ⊆ E(G) ∧ (G.restrict I).IsForest := by
  refine ⟨rfl, fun I ↦ ?_⟩; simp [graphCycleMatroid]

/-- Ground set of `graphCycleMatroid G` equals `E(G)`. -/
@[simp] theorem graphCycleMatroid_ground {α : Type u} {β : Type v} (G : Graph α β) :
    (graphCycleMatroid G).E = E(G) := (graphCycleMatroid_def G).1

/-- Independence in `graphCycleMatroid G` characterizes acyclic edge subsets of `G`. -/
@[simp] theorem graphCycleMatroid_indep_iff {α : Type u} {β : Type v} (G : Graph α β) {I : Set β} :
    (graphCycleMatroid G).Indep I ↔ I ⊆ E(G) ∧ (G.restrict I).IsForest :=
  (graphCycleMatroid_def G).2 I

/-- `graphCycleMatroid G` is always a finitary matroid. -/
scoped instance instFinitaryGraphCycleMatroid {α : Type u} {β : Type v} (G : Graph α β) :
    (graphCycleMatroid G).Finitary := by
  change (IndepMatroid.ofFinitaryCardAugment _ _ _ _ _ _ _).matroid.Finitary; infer_instance

/-- When `E(G)` is finite, `graphCycleMatroid G` is a finite matroid. -/
scoped instance instFiniteGraphCycleMatroid {α : Type u} {β : Type v} (G : Graph α β)
    [Finite E(G)] : (graphCycleMatroid G).Finite :=
  ⟨by rw [graphCycleMatroid_ground]; exact Set.toFinite E(G)⟩

/-- Bases of `graphCycleMatroid G` are maximal forests of `G` with the same reachability. -/
theorem graphCycleMatroid_isBase_iff {α : Type u} {β : Type v} (G : Graph α β) {B : Set β} :
    (graphCycleMatroid G).IsBase B ↔ B ⊆ E(G) ∧ (G.restrict B).IsForest ∧
      ∀ ⦃x y : α⦄, (G.restrict B).Reachable x y ↔ G.Reachable x y := by
  rw [Matroid.isBase_iff_maximal_indep]; constructor
  · intro ⟨hB, hmax⟩
    obtain ⟨hBE, hBfor⟩ := (graphCycleMatroid_indep_iff G).mp hB
    refine ⟨hBE, hBfor, fun x y ↦ ⟨Graph.Reachable.mono Graph.restrict_le, fun hxy ↦ ?_⟩⟩
    obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp hxy; clear hxy
    induction p with
    | nil => exact Graph.Reachable.refl hx
    | @cons u v z e he p ih =>
      have huv : (G.restrict B).Reachable u v := by
        by_cases heB : e ∈ B
        · exact Graph.IsLink.reachable ⟨heB, he⟩
        · by_contra hnot
          exact heB (hmax ((graphCycleMatroid_indep_iff G).mpr ⟨insert_subset he.edge_mem hBE,
            graph_isForest_insert_of_not_reachable hBE hBfor he hnot⟩)
            (subset_insert e B) (mem_insert e B))
      exact huv.trans (ih he.right_mem)
  · rintro ⟨hBE, hBfor, hreach⟩
    refine ⟨(graphCycleMatroid_indep_iff G).mpr ⟨hBE, hBfor⟩, fun B' hB' hBB' e heB' ↦ ?_⟩
    obtain ⟨hB'E, hB'for⟩ := (graphCycleMatroid_indep_iff G).mp hB'
    by_contra heB
    obtain ⟨x, y, hexy⟩ := G.exists_isLink_of_mem_edgeSet (hB'E heB')
    obtain ⟨p, hp⟩ := (hreach.mpr hexy.reachable).exists_isPath
    have hle : G.restrict B ≤ G.restrict B' := G.restrict_mono_right hBB'
    let p' := p.mapLe hle
    have he_not : e ∉ p'.edges := fun hmem ↦ by
      rw [Graph.Walk.edges_mapLe_eq_edges] at hmem; exact heB (p.edges_subset_edgeSet hmem).2
    have hlink : (G.restrict B').IsLink e y x := ⟨heB', hexy.symm⟩
    exact Graph.isForest_def.mp hB'for (Graph.Walk.cons e hlink p')
      ((Graph.Walk.cons_isCycle_iff e hlink p').mpr
        ⟨(Graph.Walk.isPath_mapLe hle p).mpr hp, he_not⟩)

private lemma graph_forest_finite_of_finite_vertexSet {α : Type u} {β : Type v}
    (G : Graph α β) [Finite V(G)] {I : Set β} (hIE : I ⊆ E(G)) (hfor : (G.restrict I).IsForest) :
    I.Finite := by
  classical
  let end1 (e : I) : V(G) :=
    ⟨(G.exists_isLink_of_mem_edgeSet (hIE e.2)).choose,
      (G.exists_isLink_of_mem_edgeSet (hIE e.2)).choose_spec.choose_spec.left_mem⟩
  let end2 (e : I) : V(G) :=
    ⟨(G.exists_isLink_of_mem_edgeSet (hIE e.2)).choose_spec.choose,
      (G.exists_isLink_of_mem_edgeSet (hIE e.2)).choose_spec.choose_spec.right_mem⟩
  have hlink (e : I) : G.IsLink e.1 (end1 e).1 (end2 e).1 :=
    (G.exists_isLink_of_mem_edgeSet (hIE e.2)).choose_spec.choose_spec
  let φ : I → Sym2 V(G) := fun e ↦ s(end1 e, end2 e)
  have hinj : Function.Injective φ := fun e₁ e₂ hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have h2 := hlink e₂; rw [← congrArg Subtype.val hx, ← congrArg Subtype.val hy] at h2
      exact Subtype.ext (hfor.eq_of_isLink ⟨e₁.2, hlink e₁⟩ ⟨e₂.2, h2⟩).symm
    · have h2s := (hlink e₂).symm; rw [← congrArg Subtype.val hx, ← congrArg Subtype.val hy] at h2s
      exact Subtype.ext (hfor.eq_of_isLink ⟨e₁.2, hlink e₁⟩ ⟨e₂.2, h2s⟩).symm
  have : Finite I := Finite.of_injective φ hinj; exact Set.toFinite I

/-- When `V(G)` is finite, `graphCycleMatroid G` has finite rank. -/
scoped instance instRankFiniteGraphCycleMatroid {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] : (graphCycleMatroid G).RankFinite := by
  obtain ⟨B, hB⟩ := (graphCycleMatroid G).exists_isBase
  have hBi := (graphCycleMatroid_indep_iff G).mp (Matroid.IsBase.indep hB)
  exact hB.rankFinite_of_finite (graph_forest_finite_of_finite_vertexSet G hBi.1 hBi.2)

/-- Rank–component-count identity:
`(graphCycleMatroid G).rk A + (G.restrict A).componentCount = V(G).ncard`. -/
theorem graphCycleMatroid_rk_add_componentCount {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] {A : Set β} (hA : A ⊆ E(G)) :
    (graphCycleMatroid G).rk A + (G.restrict A).componentCount = V(G).ncard := by
  obtain ⟨I, hI⟩ := (graphCycleMatroid G).exists_isBasis A (by simpa using hA)
  have hIE : I ⊆ E(G) := hI.subset.trans hA
  have hIfor : (G.restrict I).IsForest := ((graphCycleMatroid_indep_iff G).mp hI.indep).2
  have hcc := graph_forest_componentCount_add_ncard I.ncard G I hIE
    (graph_forest_finite_of_finite_vertexSet G hIE hIfor) hIfor rfl
  have hreach_iff : ∀ ⦃x y : α⦄, (G.restrict I).Reachable x y ↔ (G.restrict A).Reachable x y := by
    intro x y; refine ⟨Graph.Reachable.mono (G.restrict_mono_right hI.subset), fun hxy ↦ ?_⟩
    obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp hxy; clear hxy
    induction p with
    | nil => exact Graph.Reachable.refl hx
    | @cons u v z e he p ih =>
      have huv : (G.restrict I).Reachable u v := by
        by_cases heI : e ∈ I; · exact Graph.IsLink.reachable ⟨heI, he.2⟩
        · by_contra hnot
          exact heI (hI.mem_of_insert_indep he.1 ((graphCycleMatroid_indep_iff G).mpr
            ⟨insert_subset (hA he.1) hIE,
              graph_isForest_insert_of_not_reachable hIE hIfor he.2 hnot⟩))
      exact huv.trans (ih he.right_mem)
  have : Finite V(G.restrict I) := by simpa using ‹Finite V(G)›
  have : Finite V(G.restrict A) := by simpa using ‹Finite V(G)›
  have hle1 := graph_componentCount_le_of_reachable_imp (G.restrict I) (G.restrict A) rfl
    fun _ _ h ↦ hreach_iff.mp h
  have hle2 := graph_componentCount_le_of_reachable_imp (G.restrict A) (G.restrict I) rfl
    fun _ _ h ↦ hreach_iff.mpr h
  rw [hI.rk_eq_ncard, ← le_antisymm hle2 hle1]; omega

/-- Global rank–component-count formula:
`(graphCycleMatroid G).rank + G.componentCount = V(G).ncard`. -/
theorem graphCycleMatroid_rank_add_componentCount {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] : (graphCycleMatroid G).rank + G.componentCount = V(G).ncard := by
  have h := graphCycleMatroid_rk_add_componentCount G (Subset.rfl : E(G) ⊆ E(G))
  rwa [Graph.restrict_self, ← graphCycleMatroid_ground G, Matroid.rk_ground] at h

/-- Nullity–component-count identity for `A ⊆ E(G)` on finite-edge, finite-vertex multigraphs. -/
theorem graphCycleMatroid_nullity_add_ncard_vertexSet {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {A : Set β} (hA : A ⊆ E(G)) :
    (graphCycleMatroid G).nullity A + V(G).ncard = A.ncard + (G.restrict A).componentCount := by
  have := rk_add_nullity_of_subset (M := graphCycleMatroid G) (by simpa using hA)
  have := graphCycleMatroid_rk_add_componentCount G hA; omega

/-- Explicit nullity formula:
`(graphCycleMatroid G).nullity A = A.ncard + (G.restrict A).componentCount - V(G).ncard`. -/
theorem graphCycleMatroid_nullity_eq {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {A : Set β} (hA : A ⊆ E(G)) :
    (graphCycleMatroid G).nullity A = A.ncard + (G.restrict A).componentCount - V(G).ncard := by
  have := graphCycleMatroid_nullity_add_ncard_vertexSet G hA; omega

/-- Restricting a multigraph's edge set corresponds to matroid restriction on
`graphCycleMatroid`. -/
theorem graphCycleMatroid_restrict {α : Type u} {β : Type v} (G : Graph α β)
    {S : Set β} (hS : S ⊆ E(G)) :
    graphCycleMatroid (G.restrict S) = (graphCycleMatroid G) ↾ S := by
  refine Matroid.ext_indep ?_ fun I hI ↦ ?_
  · simp [inter_eq_self_of_subset_right hS]
  · have hIS : I ⊆ S := by simpa [inter_eq_self_of_subset_right hS] using hI
    rw [graphCycleMatroid_indep_iff, Matroid.restrict_indep_iff, graphCycleMatroid_indep_iff,
      Graph.edgeSet_restrict, inter_eq_self_of_subset_right hS, Graph.restrict_restrict,
      inter_eq_self_of_subset_right hIS]; tauto

/-- Canonical cycle matroid of a `SimpleGraph V`, defined via `Graph.ofSimpleGraph G`. -/
noncomputable def simpleGraphCycleMatroid {V : Type u} (G : SimpleGraph V) : Matroid (Sym2 V) :=
  graphCycleMatroid (Graph.ofSimpleGraph G)

/-- Unfolded definition of `simpleGraphCycleMatroid`. -/
theorem simpleGraphCycleMatroid_def {V : Type u} (G : SimpleGraph V) :
    simpleGraphCycleMatroid G = graphCycleMatroid (Graph.ofSimpleGraph G) := by rfl

/-- Ground set of `simpleGraphCycleMatroid G` equals `G.edgeSet`. -/
@[simp] theorem simpleGraphCycleMatroid_ground {V : Type u} (G : SimpleGraph V) :
    (simpleGraphCycleMatroid G).E = G.edgeSet := by simp [simpleGraphCycleMatroid_def]

private lemma ofSimpleGraph_restrict_eq_of_subset {V : Type u} (G : SimpleGraph V)
    {I : Set (Sym2 V)} (hI : I ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).restrict I = Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet I) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink, SimpleGraph.edgeSet_fromEdgeSet,
    mem_sdiff]
  constructor
  · rintro ⟨heI, rfl, heG⟩
    refine ⟨rfl, heI, fun hdiag ↦ G.loopless.irrefl x ?_⟩
    have hxy : x = y := Sym2.mk_isDiag_iff.mp hdiag; subst hxy; exact heG
  · rintro ⟨rfl, heI, _⟩; exact ⟨heI, rfl, hI heI⟩

/-- Independence in `simpleGraphCycleMatroid G` characterizes acyclic subsets of `G.edgeSet`. -/
@[simp] theorem simpleGraphCycleMatroid_indep_iff {V : Type u} (G : SimpleGraph V)
    {I : Set (Sym2 V)} :
    (simpleGraphCycleMatroid G).Indep I ↔
      I ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet I).IsAcyclic := by
  rw [simpleGraphCycleMatroid_def, graphCycleMatroid_indep_iff, Graph.edgeSet_ofSimpleGraph]
  refine ⟨fun ⟨hI, hfor⟩ ↦ ⟨hI, ?_⟩, fun ⟨hI, hacyc⟩ ↦ ⟨hI, ?_⟩⟩
  · rwa [ofSimpleGraph_restrict_eq_of_subset G hI, Graph.isForest_ofSimpleGraph_iff] at hfor
  · rwa [ofSimpleGraph_restrict_eq_of_subset G hI, Graph.isForest_ofSimpleGraph_iff]

/-- When `V` is finite, `simpleGraphCycleMatroid G` is a finite matroid. -/
scoped instance instFiniteSimpleGraphCycleMatroid {V : Type u} [Finite V] (G : SimpleGraph V) :
    (simpleGraphCycleMatroid G).Finite := by
  rw [simpleGraphCycleMatroid_def]
  have : Finite E(Graph.ofSimpleGraph G) := by
    rw [Graph.edgeSet_ofSimpleGraph]; exact Set.toFinite _
  infer_instance

/-- Rank–component-count identity for `A ⊆ G.edgeSet` in `simpleGraphCycleMatroid G`. -/
theorem simpleGraphCycleMatroid_rk_add_componentCount {V : Type u} [Finite V] (G : SimpleGraph V)
    {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) :
    (simpleGraphCycleMatroid G).rk A + Nat.card (SimpleGraph.fromEdgeSet A).ConnectedComponent =
      Nat.card V := by
  have : Finite V(Graph.ofSimpleGraph G) := by
    rw [Graph.vertexSet_ofSimpleGraph]; exact Set.finite_univ.to_subtype
  have h := graphCycleMatroid_rk_add_componentCount (Graph.ofSimpleGraph G)
    (by simpa [Graph.edgeSet_ofSimpleGraph] using hA)
  rw [ofSimpleGraph_restrict_eq_of_subset G hA, Graph.componentCount_ofSimpleGraph,
    Graph.vertexSet_ofSimpleGraph, Set.ncard_univ] at h
  simpa [simpleGraphCycleMatroid_def] using h

/-- Rank formula:
`(simpleGraphCycleMatroid G).rank + Nat.card G.ConnectedComponent = Nat.card V`. -/
theorem simpleGraphCycleMatroid_rank {V : Type u} [Finite V] (G : SimpleGraph V) :
    (simpleGraphCycleMatroid G).rank + Nat.card G.ConnectedComponent = Nat.card V := by
  have h := simpleGraphCycleMatroid_rk_add_componentCount G (Subset.rfl : G.edgeSet ⊆ G.edgeSet)
  rwa [SimpleGraph.fromEdgeSet_edgeSet, ← simpleGraphCycleMatroid_ground G, Matroid.rk_ground] at h

end CycleMatroid

/-! ### 2. The Four Classical Polynomial Specializations -/

section Specializations

/-! #### 2.1 Matroid Characteristic Polynomial -/

/-- Matroid characteristic polynomial specialization:
`M.charPoly = tutteRecipe 1 (-1) (X - 1) 0 M`. -/
theorem charPoly_eq_tutteRecipe {α : Type u} (M : Matroid α) [M.Finite] :
    M.charPoly = tutteRecipe (1 : Polynomial ℤ) (-1) (Polynomial.X - 1) 0 M := by
  rw [Matroid.charPoly_def, tutteRecipe_def]
  refine finsum_congr fun A ↦ ?_
  rw [one_pow, one_mul, show (Polynomial.X - 1 - -1 : Polynomial ℤ) = Polynomial.X by ring,
    show (0 - 1 : Polynomial ℤ) = -1 by ring, mul_right_comm, ← pow_add,
    rk_add_nullity_of_subset A.2]

/-! #### 2.2 SimpleGraph Chromatic Polynomial -/

/-- Chromatic polynomial in terms of the cycle matroid's characteristic polynomial. -/
theorem chromaticPolynomial_eq_mul_charPoly {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.chromaticPolynomial =
      Polynomial.X ^ Nat.card G.ConnectedComponent * (simpleGraphCycleMatroid G).charPoly := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  symm; refine SimpleGraph.eq_chromaticPolynomial_of_eval_natCast_natCard fun k ↦ ?_
  have hchar : (simpleGraphCycleMatroid G).charPoly = ∑ᶠ A ∈ 𝒫 G.edgeSet,
      (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (simpleGraphCycleMatroid G).corank A := by
    rw [Matroid.charPoly_def, finsum_subtype_eq_finsum_cond
      (f := fun A ↦ (-1 : Polynomial ℤ) ^ A.ncard *
        Polynomial.X ^ (simpleGraphCycleMatroid G).corank A)
      (· ⊆ (simpleGraphCycleMatroid G).E), simpleGraphCycleMatroid_ground]; rfl
  have heval : (Polynomial.X ^ Nat.card G.ConnectedComponent *
        (simpleGraphCycleMatroid G).charPoly).eval (k : ℤ) =
      ∑ᶠ A ∈ 𝒫 G.edgeSet,
        (-1 : ℤ) ^ A.ncard * (k : ℤ) ^ Nat.card (SimpleGraph.fromEdgeSet A).ConnectedComponent := by
    have hfinE : (𝒫 G.edgeSet).Finite := G.edgeSet.toFinite.powerset
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.coe_evalRingHom,
      hchar, map_finsum_mem_of_finite (Polynomial.evalRingHom (k : ℤ)) hfinE,
      mul_finsum_mem_of_finite hfinE]
    refine finsum_mem_congr rfl fun A hA ↦ ?_
    simp only [map_mul, map_pow, map_neg, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    have := (simpleGraphCycleMatroid G).rk_add_corank A; have := simpleGraphCycleMatroid_rank G
    have := simpleGraphCycleMatroid_rk_add_componentCount G hA
    rw [show Nat.card (SimpleGraph.fromEdgeSet A).ConnectedComponent =
        Nat.card G.ConnectedComponent +
          (simpleGraphCycleMatroid G).corank A by omega, pow_add]; ring
  let bad (f : V → Fin k) : Set (Sym2 V) := {e ∈ G.edgeSet | ∃ u v, e = s(u, v) ∧ f u = f v}
  have hpow_card : ∀ A ∈ 𝒫 G.edgeSet,
      (k : ℤ) ^ Nat.card (SimpleGraph.fromEdgeSet A).ConnectedComponent =
        (Nat.card {f : V → Fin k // A ⊆ bad f} : ℤ) := fun A hA ↦ by
    let H := SimpleGraph.fromEdgeSet A
    have hP_iff : ∀ f : V → Fin k, A ⊆ bad f ↔ ∀ u v, H.Adj u v → f u = f v := fun f ↦ by
      refine ⟨fun hPf u v huv ↦ ?_, fun hf e heA ↦ ?_⟩
      · obtain ⟨u', v', heq, heq_f⟩ := (hPf huv.1).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact heq_f
        · exact heq_f.symm
      · refine ⟨hA heA, ?_⟩
        induction e using Sym2.ind with | _ u v =>
        by_cases huv : u = v
        · subst huv; exact ⟨u, u, rfl, rfl⟩
        · exact ⟨u, v, rfl, hf u v ⟨heA, huv⟩⟩
    let eqv : {f : V → Fin k // A ⊆ bad f} ≃ (H.ConnectedComponent → Fin k) :=
      { toFun := fun f C ↦ C.lift f.1 fun v w p hp ↦ by
          clear hp; induction p with
          | nil => rfl
          | @cons x y z hadj _ ih => exact ((hP_iff f.1).mp f.2 x y hadj).trans ih
        invFun := fun g ↦ ⟨fun v ↦ g (H.connectedComponentMk v), (hP_iff _).mpr fun u v huv ↦
          congrArg g (SimpleGraph.ConnectedComponent.sound huv.reachable)⟩
        left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl
        right_inv := fun g ↦ funext fun C ↦ by
          induction C using SimpleGraph.ConnectedComponent.ind with | h v => rfl }
    have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk fun C ↦ by
      induction C using SimpleGraph.ConnectedComponent.ind with | h v => exact ⟨v, rfl⟩
    have hc : Nat.card {f : V → Fin k // A ⊆ bad f} = k ^ Nat.card H.ConnectedComponent := by
      rw [Nat.card_congr eqv, Nat.card_fun, Nat.card_fin]
    change (k : ℤ) ^ Nat.card H.ConnectedComponent = _; rw [hc, Nat.cast_pow]
  have hcol : (Nat.card {f : V → Fin k // bad f = ∅} : ℤ) =
      (Nat.card (G.Coloring (Fin k)) : ℤ) := by
    have hiff : ∀ f : V → Fin k, bad f = ∅ ↔ ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v := fun f ↦ by
      refine ⟨fun h u v huv hf ↦ ?_, fun h ↦ eq_empty_iff_forall_notMem.mpr
        fun e ⟨heG, u, v, he_eq, hf⟩ ↦ h (G.mem_edgeSet.mp (he_eq ▸ heG)) hf⟩
      have hmem : s(u, v) ∈ bad f := ⟨G.mem_edgeSet.mpr huv, ⟨u, v, rfl, hf⟩⟩
      rw [h] at hmem; exact notMem_empty _ hmem
    rw [Nat.card_congr (⟨fun f ↦ SimpleGraph.Coloring.mk f.1 fun {u v} h ↦ (hiff f.1).mp f.2 h,
      fun C ↦ ⟨C, (hiff C).mpr fun _ _ h ↦ C.valid h⟩, fun _ ↦ rfl,
      fun C ↦ DFunLike.ext _ _ fun _ ↦ rfl⟩ : {f : V → Fin k // bad f = ∅} ≃ G.Coloring (Fin k))]
  rw [heval, finsum_mem_congr rfl fun A hA ↦ by rw [hpow_card A hA],
    inclusion_exclusion_finsum G.edgeSet.toFinite bad fun f _ h ↦ h.1, hcol]

/-- Chromatic polynomial specialization of `tutteRecipe`. -/
theorem chromaticPolynomial_eq_mul_tutteRecipe {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.chromaticPolynomial =
      Polynomial.X ^ Nat.card G.ConnectedComponent *
        tutteRecipe (1 : Polynomial ℤ) (-1) (Polynomial.X - 1) 0 (simpleGraphCycleMatroid G) := by
  rw [chromaticPolynomial_eq_mul_charPoly, charPoly_eq_tutteRecipe]

/-- Chromatic polynomial specialization of `tuttePoly`. -/
theorem chromaticPolynomial_eq_mul_aeval_tuttePoly {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.chromaticPolynomial =
      Polynomial.X ^ Nat.card G.ConnectedComponent *
        (-1 : Polynomial ℤ) ^ (simpleGraphCycleMatroid G).rank *
        MvPolynomial.aeval ![1 - Polynomial.X, 0] (simpleGraphCycleMatroid G).tuttePoly := by
  rw [chromaticPolynomial_eq_mul_charPoly, Matroid.charPoly_eq_aeval_tuttePoly]; ring

/-! #### 2.3 Nowhere-Zero Group Flows (`NowhereZeroFlow.Basic`) -/

/-- Number of nowhere-zero `A`-flows on a finite-edge multigraph `G` (canonical orientation). -/
noncomputable def graphFlowCount {α : Type u} {β : Type v} (G : Graph α β) [Finite E(G)]
    (A : Type w) [AddCommGroup A] [Fintype A] : ℕ := by
  let _ := Fintype.ofFinite E(G); classical
  exact Fintype.card {f : E(G) → A // (Graph.Orientation.ofEdgeEnds G).IsNowhereZeroFlow f}

/-- Unfolded definition of `graphFlowCount`. -/
theorem graphFlowCount_def {α : Type u} {β : Type v} (G : Graph α β) [Finite E(G)]
    (A : Type w) [AddCommGroup A] [Fintype A] :
    graphFlowCount G A =
      Nat.card {f : E(G) → A // (Graph.Orientation.ofEdgeEnds G).IsNowhereZeroFlow f} := by
  let _ := Fintype.ofFinite E(G); classical
  rw [graphFlowCount, Nat.card_eq_fintype_card]

/-- Nowhere-zero flow counts are independent of the chosen orientation `o`. -/
theorem graphFlowCount_eq_natCard_orientation {α : Type u} {β : Type v} (G : Graph α β)
    [Finite E(G)] (o : G.Orientation) (A : Type w) [AddCommGroup A] [Fintype A] :
    graphFlowCount G A = Nat.card {f : E(G) → A // o.IsNowhereZeroFlow f} := by
  rw [graphFlowCount_def]
  let o₀ := Graph.Orientation.ofEdgeEnds G
  exact Nat.card_congr
    { toFun := fun f ↦ ⟨o₀.transportFlow o f.1,
        (Graph.Orientation.isNowhereZeroFlow_transportFlow_iff o₀ o f.1).mpr f.2⟩
      invFun := fun g ↦ ⟨o.transportFlow o₀ g.1,
        (Graph.Orientation.isNowhereZeroFlow_transportFlow_iff o o₀ g.1).mpr g.2⟩
      left_inv := fun f ↦ Subtype.ext (by simp)
      right_inv := fun g ↦ Subtype.ext (by simp) }

/-- Flow space cardinality:
`Nat.card {f : E(H) → A // o.IsFlow f} = |A| ^ (M(H).nullity E(H))`. -/
theorem natCard_isFlow_eq_card_pow_nullity {α : Type u} {β : Type v} (H : Graph α β)
    [Finite E(H)] (o : H.Orientation) (A : Type w) [AddCommGroup A] [Fintype A] :
    Nat.card {f : E(H) → A // o.IsFlow f} =
      Fintype.card A ^ (graphCycleMatroid H).nullity E(H) := by
  classical
  obtain ⟨B, hB⟩ := (graphCycleMatroid H).exists_isBase
  obtain ⟨hBE, hBfor, hreach⟩ := (graphCycleMatroid_isBase_iff H).mp hB
  let S := ↑(E(H) \ B); have : Finite S := (E(H).toFinite.sdiff).to_subtype
  let res : {f : E(H) → A // o.IsFlow f} → (S → A) := fun f e ↦ f.1 ⟨e.1, e.2.1⟩
  have hinj : Function.Injective res := fun f₁ f₂ hEq ↦ Subtype.ext <| funext fun e₀ ↦ by
    let g := f₁.1 - f₂.1
    have hg_off : ∀ e : E(H), e.1 ∉ B → g e = 0 := fun e heB ↦ by
      have hsub : f₁.1 e = f₂.1 e := congrFun hEq ⟨e.1, e.2, heB⟩; simp [g, hsub]
    suffices g e₀ = 0 from sub_eq_zero.mp this
    by_cases he₀B : e₀.1 ∈ B
    · obtain ⟨W, _, hWfin, hlink_W⟩ :=
        exists_finite_vertex_cover_of_edges H Subset.rfl H.edgeSet.toFinite
      let U : Set α := {v ∈ W | (H.restrict (B \ {e₀.1})).Reachable (o.tail e₀).1 v}
      have hU'fin : ({v : V(H) | v.1 ∈ U}).Finite :=
        (hWfin.subset (sep_subset _ _)).preimage Subtype.val_injective.injOn
      let _ : Fintype E(H) := Fintype.ofFinite E(H)
      have hsum : ∑ v ∈ hU'fin.toFinset, o.boundary g v = 0 :=
        Finset.sum_eq_zero fun v _ ↦ ((Graph.Orientation.isFlow_def o g).mp (f₁.2.sub f₂.2)) v
      simp_rw [o.boundary_eq_sum, Finset.sum_sub_distrib, Finset.sum_filter] at hsum
      rw [Finset.sum_comm (f := fun v e ↦ if o.head e = v then g e else 0),
        Finset.sum_comm (f := fun v e ↦ if o.tail e = v then g e else 0),
        ← Finset.sum_sub_distrib] at hsum
      have hmemU : ∀ v : V(H), v ∈ hU'fin.toFinset ↔ v.1 ∈ U := fun v ↦ by
        simp [Set.Finite.mem_toFinset]
      have hterm : ∀ e : E(H), ((∑ v ∈ hU'fin.toFinset, if o.head e = v then g e else 0) -
          (∑ v ∈ hU'fin.toFinset, if o.tail e = v then g e else 0)) =
          if e = e₀ then -g e₀ else 0 := fun e ↦ by
        rw [Finset.sum_ite_eq, Finset.sum_ite_eq]; simp only [hmemU]
        by_cases he₀ : e = e₀
        · subst he₀
          have htU : (o.tail e).1 ∈ U :=
            ⟨(hlink_W e.2 (o.isLink e)).1, Graph.Reachable.refl (by simp [(o.tail e).2])⟩
          have hhU : (o.head e).1 ∉ U := fun hhU ↦ by
            have hnot := (hBfor.isBridge ⟨e.2, he₀B⟩).not_reachable_deleteEdges ⟨he₀B, o.isLink e⟩
            rw [graph_restrict_deleteEdges_singleton] at hnot; exact hnot hhU.2
          simp [htU, hhU]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he₀)]
          by_cases heB : e.1 ∈ B
          · have hlink' : (H.restrict (B \ {e₀.1})).IsLink e.1 (o.tail e).1 (o.head e).1 :=
              ⟨⟨heB, fun hval ↦ he₀ (Subtype.ext hval)⟩, o.isLink e⟩
            have hW := hlink_W e.2 (o.isLink e)
            have hiff : (o.head e).1 ∈ U ↔ (o.tail e).1 ∈ U :=
              ⟨fun ⟨_, hr⟩ ↦ ⟨hW.1, hr.trans hlink'.symm.reachable⟩,
               fun ⟨_, hr⟩ ↦ ⟨hW.2, hr.trans hlink'.reachable⟩⟩
            by_cases htU : (o.tail e).1 ∈ U <;> simp [hiff, htU]
          · simp [hg_off e heB]
      rw [Finset.sum_congr rfl (fun e _ ↦ hterm e), Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ e₀) h)] at hsum
      exact neg_eq_zero.mp hsum
    · exact hg_off e₀ he₀B
  have hsurj : Function.Surjective res := fun c ↦ by
    let cycFor (e : S) : {Q : H.DirectedCycle // Q.indicator o ⟨e.1, e.2.1⟩ = 1 ∧
        ∀ e' : E(H), e'.1 ∉ B → e'.1 ≠ e.1 → Q.indicator o e' = 0} := by
      let eH : E(H) := ⟨e.1, e.2.1⟩; let x := (o.tail eH).1; let y := (o.head eH).1
      by_cases hxy : x = y
      · have hlink := o.isLink eH; rw [show (o.tail eH).1 = y from hxy] at hlink
        have hloop : H.IsLoopAt e.1 y := Graph.isLink_self_iff.mp hlink
        exact ⟨Graph.DirectedCycle.ofIsLoopAt hloop false,
          Graph.DirectedCycle.indicator_ofIsLoopAt_self hloop false o,
          fun e' _ hne ↦ Graph.DirectedCycle.indicator_ofIsLoopAt_of_ne hloop false o hne⟩
      · have hex := (hreach.mpr (o.isLink eH).reachable).exists_isPath
        let p := Classical.choose hex; let pH := p.mapLe (Graph.restrict_le (E₀ := B))
        have hp_sub : ∀ f ∈ pH.edges, f ∈ B := fun f hf ↦ by
          rw [Graph.Walk.edges_mapLe_eq_edges] at hf; exact (p.edges_subset_edgeSet hf).2
        have he_not : e.1 ∉ pH.edges := fun h ↦ e.2.2 (hp_sub e.1 h)
        let walkCyc : H.Walk y y := Graph.Walk.cons e.1 (o.isLink eH).symm pH
        have hcyc : walkCyc.IsCycle := (Graph.Walk.cons_isCycle_iff e.1 (o.isLink eH).symm pH).mpr
          ⟨(Graph.Walk.isPath_mapLe _ p).mpr (Classical.choose_spec hex), he_not⟩
        refine ⟨⟨y, (o.head eH).2, walkCyc, hcyc, true⟩, ?_, fun e' he'B hne ↦ ?_⟩
        · have hw : o.walkIndicator walkCyc eH = -1 := by
            rw [Graph.Orientation.walkIndicator_cons, o.walkIndicator_eq_zero_of_notMem he_not,
              add_zero]; simp [eH, show (o.tail eH).1 ≠ y from hxy]
          rw [Graph.DirectedCycle.indicator_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hw]
          norm_num
        · apply Graph.DirectedCycle.indicator_eq_zero_of_notMem
          simp only [walkCyc, Graph.Walk.edges_cons, List.mem_cons, not_or]
          exact ⟨hne, fun hmem ↦ he'B (hp_sub e'.1 hmem)⟩
    let _ : Fintype S := Fintype.ofFinite S
    let f : E(H) → A := ∑ e : S, fun e' ↦ ((cycFor e).1.indicator o e') • c e
    have hf_flow : o.IsFlow f :=
      Finset.sum_induction (fun e ↦ fun e' ↦ ((cycFor e).1.indicator o e') • c e)
        (fun g ↦ o.IsFlow g) (fun _ _ hg hh ↦ hg.add hh) o.isFlow_zero fun e _ ↦
          ((cycFor e).1.isFlow_indicator o).map
            (AddMonoidHom.mk' (fun n : ℤ ↦ n • c e) fun m n ↦ add_zsmul (c e) m n)
    refine ⟨⟨f, hf_flow⟩, funext fun e₀ ↦ ?_⟩
    simp only [res, f, Finset.sum_apply]
    rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by
        rw [(cycFor e).2.2 ⟨e₀.1, e₀.2.1⟩ e₀.2.2 (fun hv ↦ hne (Subtype.ext hv.symm)), zero_zsmul])
      fun h ↦ absurd (Finset.mem_univ _) h, (cycFor e₀).2.1, one_zsmul]
  let _ : Fintype S := Fintype.ofFinite S
  have hS_card : Fintype.card S = (graphCycleMatroid H).nullity E(H) := by
    have := rk_add_nullity_of_subset (M := graphCycleMatroid H)
      (Subset.rfl : E(H) ⊆ (graphCycleMatroid H).E)
    have h2 : B.ncard = (graphCycleMatroid H).rk E(H) := by
      rw [← graphCycleMatroid_ground H, Matroid.rk_ground, hB.ncard_eq_rank]
    have := ncard_sdiff_add_ncard_of_subset hBE H.edgeSet.toFinite
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; change (E(H) \ B).ncard = _; omega
  rw [Nat.card_congr (Equiv.ofBijective res ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fun, hS_card]

private lemma mem_edgeSet_of_mem_restrict {α : Type u} {β : Type v} {G : Graph α β} {S : Set β}
    {e : β} (he : e ∈ E(G.restrict S)) : e ∈ E(G) ∧ e ∈ S := by
  rwa [Graph.edgeSet_restrict] at he

private def restrictOrientation {α : Type u} {β : Type v} (G : Graph α β) (o : G.Orientation)
    (S : Set β) : (G.restrict S).Orientation where
  tail e := ⟨(o.tail ⟨e.1, (mem_edgeSet_of_mem_restrict e.2).1⟩).1, by simp⟩
  head e := ⟨(o.head ⟨e.1, (mem_edgeSet_of_mem_restrict e.2).1⟩).1, by simp⟩
  isLink e := ⟨(mem_edgeSet_of_mem_restrict e.2).2,
    o.isLink ⟨e.1, (mem_edgeSet_of_mem_restrict e.2).1⟩⟩

private lemma boundary_restrict_eq {α : Type u} {β : Type v} (G : Graph α β) [Finite E(G)]
    (o : G.Orientation) (S : Set β) [Finite E(G.restrict S)] {A : Type w} [AddCommGroup A]
    (f : E(G) → A) (hf : ∀ e : E(G), e.1 ∉ S → f e = 0) (v : V(G)) :
    (restrictOrientation G o S).boundary
        (fun e ↦ f ⟨e.1, (mem_edgeSet_of_mem_restrict e.2).1⟩) ⟨v.1, by simp [v.2]⟩ =
      o.boundary f v := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let _ : Fintype E(G.restrict S) := Fintype.ofFinite E(G.restrict S)
  let oS := restrictOrientation G o S; let vS : V(G.restrict S) := ⟨v.1, by simp [v.2]⟩
  rw [oS.boundary_eq_sum, o.boundary_eq_sum]
  have hsum (p : G.Orientation → E(G) → V(G) → Prop) (q : (G.restrict S).Orientation →
      E(G.restrict S) → V(G.restrict S) → Prop)
      (hpq : ∀ e : E(G.restrict S),
        q oS e vS ↔ p o ⟨e.1, (mem_edgeSet_of_mem_restrict e.2).1⟩ v)
      [DecidablePred fun e ↦ p o e v] [DecidablePred fun e ↦ q oS e vS] :
      (∑ e : E(G.restrict S) with q oS e vS,
          f ⟨e.1, (mem_edgeSet_of_mem_restrict e.2).1⟩) = ∑ e : E(G) with p o e v, f e := by
    rw [Finset.sum_filter, Finset.sum_filter]
    let ι : E(G.restrict S) → E(G) := fun e ↦ ⟨e.1, (mem_edgeSet_of_mem_restrict e.2).1⟩
    have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (fun e : E(G) ↦ e.1) h)
    rw [← Finset.sum_subset (s₁ := Finset.univ.image ι) (Finset.subset_univ _)]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [hpq e, ι]
    · intro e _ he; by_cases heS : e.1 ∈ S
      · have heR : e.1 ∈ E(G.restrict S) := by rw [Graph.edgeSet_restrict]; exact ⟨e.2, heS⟩
        have hmem : e ∈ Finset.univ.image ι :=
          Finset.mem_image.mpr ⟨⟨e.1, heR⟩, Finset.mem_univ _, rfl⟩
        exact absurd hmem he
      · simp [hf e heS]
  congr 1
  · exact hsum (fun o e v ↦ o.head e = v) (fun o e v ↦ o.head e = v) fun e ↦ by
      simp [oS, restrictOrientation, vS, Subtype.ext_iff]
  · exact hsum (fun o e v ↦ o.tail e = v) (fun o e v ↦ o.tail e = v) fun e ↦ by
      simp [oS, restrictOrientation, vS, Subtype.ext_iff]

/-- Nowhere-zero flow specialization:
`(graphFlowCount G A : ℤ) = (tutteRecipe (-1) 1 0 (X - 1) (graphCycleMatroid G)).eval |A|`. -/
theorem graphFlowCount_eq_eval_tutteRecipe {α : Type u} {β : Type v} (G : Graph α β) [Finite E(G)]
    (A : Type w) [AddCommGroup A] [Fintype A] :
    (graphFlowCount G A : ℤ) =
      (tutteRecipe (-1 : Polynomial ℤ) 1 0 (Polynomial.X - 1) (graphCycleMatroid G)).eval
        (Fintype.card A : ℤ) := by
  classical
  let o := Graph.Orientation.ofEdgeEnds G; let M := graphCycleMatroid G; let q : ℤ := Fintype.card A
  have heval : (tutteRecipe (-1 : Polynomial ℤ) 1 0 (Polynomial.X - 1) M).eval q =
      ∑ᶠ S ∈ 𝒫 E(G), (-1 : ℤ) ^ (E(G) \ S).ncard * (q : ℤ) ^ M.nullity S := by
    rw [← Polynomial.coe_evalRingHom, map_tutteRecipe, tutteRecipe_eq_finsum_powerset,
      graphCycleMatroid_ground]
    refine finsum_mem_congr rfl fun S _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_X, one_pow, mul_one]
    have hle := corank_le_ncard_sdiff M S; rw [graphCycleMatroid_ground] at hle
    have hsign : (-1 : ℤ) ^ ((E(G) \ S).ncard - M.corank S) * (-1 : ℤ) ^ M.corank S =
        (-1 : ℤ) ^ (E(G) \ S).ncard := by rw [← pow_add, Nat.sub_add_cancel hle]
    rw [show q - 1 - -1 = q by ring, ← hsign]; ring
  let zeroSet (f : {f : E(G) → A // o.IsFlow f}) : Set β :=
    {e | ∃ he : e ∈ E(G), f.1 ⟨e, he⟩ = 0}
  have hflow_sub : ∀ S ∈ 𝒫 E(G), (q : ℤ) ^ M.nullity S =
      (Nat.card {f : {f : E(G) → A // o.IsFlow f} // ∀ e : E(G), e.1 ∉ S → f.1 e = 0} : ℤ) :=
    fun S hS ↦ by
    let oS := restrictOrientation G o S
    have hES : E(G.restrict S) = S := by
      rw [Graph.edgeSet_restrict, inter_eq_self_of_subset_right hS]
    have : Finite E(G.restrict S) :=
      (E(G).toFinite.subset Graph.restrict_le.edgeSet_mono).to_subtype
    have hnull : (graphCycleMatroid (G.restrict S)).nullity E(G.restrict S) = M.nullity S := by
      rw [graphCycleMatroid_restrict G hS, Matroid.nullity_def, Matroid.nullity_def,
        Matroid.restrict_ground_eq, graphCycleMatroid_ground, hES, inter_self,
        inter_eq_self_of_subset_left hS, Matroid.restrict_rk_eq _ Subset.rfl]
    let extFn (g : E(G.restrict S) → A) : E(G) → A :=
      fun e ↦ if heS : e.1 ∈ S then g ⟨e.1, by rw [Graph.edgeSet_restrict]; exact ⟨e.2, heS⟩⟩ else 0
    let eqv : {f : {f : E(G) → A // o.IsFlow f} // ∀ e : E(G), e.1 ∉ S → f.1 e = 0} ≃
        {g : E(G.restrict S) → A // oS.IsFlow g} :=
      { toFun := fun f ↦ ⟨fun e ↦ f.1.1 ⟨e.1, (mem_edgeSet_of_mem_restrict e.2).1⟩,
          (Graph.Orientation.isFlow_def _ _).mpr fun v ↦
            (boundary_restrict_eq G o S f.1.1 f.2 ⟨v.1, by simpa using v.2⟩).trans
              (((Graph.Orientation.isFlow_def o f.1.1).mp f.1.2) _)⟩
        invFun := fun g ↦ ⟨⟨extFn g.1, (Graph.Orientation.isFlow_def _ _).mpr fun v ↦ by
            have hv := boundary_restrict_eq G o S (extFn g.1) (fun e heS ↦ by simp [extFn, heS]) v
            have hfn : (fun e : E(G.restrict S) ↦
                extFn g.1 ⟨e.1, (mem_edgeSet_of_mem_restrict e.2).1⟩) = g.1 :=
              funext fun e ↦ by simp [extFn, (mem_edgeSet_of_mem_restrict e.2).2]
            rw [← hv, hfn]; exact ((Graph.Orientation.isFlow_def oS g.1).mp g.2) _⟩,
          fun e heS ↦ by simp [extFn, heS]⟩
        left_inv := fun f ↦ Subtype.ext <| Subtype.ext <| funext fun e ↦ by
          by_cases heS : e.1 ∈ S <;> simp [extFn, heS, f.2 e]
        right_inv := fun g ↦ Subtype.ext <| funext fun e ↦ by
          simp [extFn, (mem_edgeSet_of_mem_restrict e.2).2] }
    dsimp only [q]
    rw [← hnull, ← Nat.cast_pow, ← natCard_isFlow_eq_card_pow_nullity, ← Nat.card_congr eqv]
  have : Finite {f : E(G) → A // o.IsFlow f} := Subtype.finite
  have hcompl_bij : BijOn (fun T ↦ E(G) \ T) (𝒫 E(G)) (𝒫 E(G)) :=
    ⟨fun _ _ ↦ sdiff_subset, fun A hA B hB (h : E(G) \ A = E(G) \ B) ↦ by
      rw [← sdiff_sdiff_cancel_left hA, h, sdiff_sdiff_cancel_left hB],
      fun B hB ↦ ⟨E(G) \ B, sdiff_subset, sdiff_sdiff_cancel_left hB⟩⟩
  have hreidx : (∑ᶠ S ∈ 𝒫 E(G), (-1 : ℤ) ^ (E(G) \ S).ncard *
        (Nat.card {f : {f : E(G) → A // o.IsFlow f} // ∀ e : E(G), e.1 ∉ S → f.1 e = 0} : ℤ)) =
      ∑ᶠ T ∈ 𝒫 E(G), (-1 : ℤ) ^ T.ncard *
        (Nat.card {f : {f : E(G) → A // o.IsFlow f} // T ⊆ zeroSet f} : ℤ) := by
    refine (finsum_mem_eq_of_bijOn (fun T ↦ E(G) \ T) hcompl_bij fun T hT ↦ ?_).symm
    rw [sdiff_sdiff_cancel_left hT]; congr 2
    refine Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ ?_)
    refine ⟨fun hf e he ↦ ?_, fun hf e heT ↦ ⟨hT heT, hf ⟨e, hT heT⟩ fun h ↦ h.2 heT⟩⟩
    by_cases heT : e.1 ∈ T <;> [exact (hf heT).2; exact absurd ⟨e.2, heT⟩ he]
  have hnz : (Nat.card {f : {f : E(G) → A // o.IsFlow f} // zeroSet f = ∅} : ℤ) =
      (graphFlowCount G A : ℤ) := by
    have hiff : ∀ f : {f : E(G) → A // o.IsFlow f},
        zeroSet f = ∅ ↔ o.IsNowhereZeroFlow f.1 := fun f ↦ by
      rw [Graph.Orientation.isNowhereZeroFlow_def, and_iff_right f.2, eq_empty_iff_forall_notMem]
      exact ⟨fun h e he ↦ h e.1 ⟨e.2, he⟩, fun h e ⟨he, hz⟩ ↦ h ⟨e, he⟩ hz⟩
    rw [graphFlowCount_def, Nat.card_congr
      (⟨fun f ↦ ⟨f.1.1, (hiff f.1).mp f.2⟩,
        fun f ↦ ⟨⟨f.1, ((Graph.Orientation.isNowhereZeroFlow_def o f.1).mp f.2).1⟩,
          (hiff ⟨f.1, ((Graph.Orientation.isNowhereZeroFlow_def o f.1).mp f.2).1⟩).mpr f.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        {f : {f : E(G) → A // o.IsFlow f} // zeroSet f = ∅} ≃
          {f : E(G) → A // o.IsNowhereZeroFlow f})]
  rw [heval, finsum_mem_congr rfl fun S hS ↦ by rw [hflow_sub S hS], hreidx,
    inclusion_exclusion_finsum E(G).toFinite zeroSet (fun _ _ h ↦ h.1), hnz]

/-- Nowhere-zero flow specialization via `MvPolynomial.eval`:
`(graphFlowCount G A : ℤ) = (-1)^ν * T_{M(G)}(0, 1 - |A|)`. -/
theorem graphFlowCount_eq_mul_eval_tuttePoly {α : Type u} {β : Type v} (G : Graph α β)
    [Finite E(G)] (A : Type w) [AddCommGroup A] [Fintype A] :
    (graphFlowCount G A : ℤ) =
      (-1 : ℤ) ^ (graphCycleMatroid G).nullity E(G) *
        MvPolynomial.eval ![0, 1 - (Fintype.card A : ℤ)] (graphCycleMatroid G).tuttePoly := by
  let M := graphCycleMatroid G
  have h1 := tutteRecipe_eq_mul_aeval (a := (-1 : ℤ)) (b := 1) (x := 0)
    (y := (Fintype.card A : ℤ) - 1) (u := 0) (v := 1 - (Fintype.card A : ℤ)) M (by ring) (by ring)
  have hME : M.E = E(G) := graphCycleMatroid_ground G
  have ha := rk_add_nullity_of_subset (M := M) (Subset.rfl : E(G) ⊆ M.E)
  have hrank : M.rank = M.rk E(G) := by rw [← hME, Matroid.rk_ground]
  have hnu : M.E.ncard - M.rank = M.nullity E(G) := by rw [hME, hrank]; omega
  rw [graphFlowCount_eq_eval_tutteRecipe, ← Polynomial.coe_evalRingHom, map_tutteRecipe]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_X]
  rw [h1, hnu, one_pow, mul_one, MvPolynomial.aeval_eq_eval]

/-! #### 2.4 All-Terminal Reliability -/

/-- All-terminal reliability polynomial `R_M(p)` of a matroid `M` over a commutative ring `R`. -/
noncomputable def matroidReliability {α : Type u} (M : Matroid α) {R : Type v} [CommRing R]
    (p : R) : R :=
  ∑ᶠ A : {A : Set α // A ⊆ M.E ∧ M.Spanning A}, p ^ A.1.ncard * (1 - p) ^ (M.E \ A.1).ncard

/-- Unfolded definition of `matroidReliability`. -/
theorem matroidReliability_def {α : Type u} (M : Matroid α) {R : Type v} [CommRing R] (p : R) :
    matroidReliability M p = ∑ᶠ A : {A : Set α // A ⊆ M.E ∧ M.Spanning A},
      p ^ A.1.ncard * (1 - p) ^ (M.E \ A.1).ncard := by rfl

/-- All-terminal reliability specialization:
`matroidReliability M p = tutteRecipe (1 - p) p p 1 M`. -/
theorem matroidReliability_eq_tutteRecipe {α : Type u} (M : Matroid α) [M.Finite]
    {R : Type v} [CommRing R] (p : R) : matroidReliability M p = tutteRecipe (1 - p) p p 1 M := by
  classical
  let T : Set (Set α) := {A | A ⊆ M.E ∧ M.Spanning A}
  rw [matroidReliability_def, finsum_subtype_eq_finsum_cond
      (f := fun A ↦ p ^ A.ncard * (1 - p) ^ (M.E \ A).ncard) (fun A ↦ A ⊆ M.E ∧ M.Spanning A),
    tutteRecipe_eq_finsum_powerset]
  change ∑ᶠ A ∈ T, p ^ A.ncard * (1 - p) ^ (M.E \ A).ncard = _
  have h1 : ∑ᶠ A ∈ T, (if M.Spanning A then p ^ A.ncard * (1 - p) ^ (M.E \ A).ncard else 0) =
      ∑ᶠ A ∈ T, p ^ A.ncard * (1 - p) ^ (M.E \ A).ncard :=
    finsum_mem_congr rfl fun _ hA ↦ ite_eq_left_iff.mpr fun h ↦ absurd hA.2 h
  have h2 : ∑ᶠ A ∈ 𝒫 M.E \ T,
        (if M.Spanning A then p ^ A.ncard * (1 - p) ^ (M.E \ A).ncard else 0) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun _ hA ↦
      ite_eq_right_iff.mpr fun hsp ↦ absurd ⟨hA.1, hsp⟩ hA.2
  rw [show ∑ᶠ A ∈ T, p ^ A.ncard * (1 - p) ^ (M.E \ A).ncard = ∑ᶠ A ∈ 𝒫 M.E,
    if M.Spanning A then p ^ A.ncard * (1 - p) ^ (M.E \ A).ncard else 0 by
      rw [← finsum_mem_add_sdiff (fun A (h : A ∈ T) ↦ h.1) M.ground_finite.powerset,
        h1, h2, add_zero]]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  rw [sub_self, show (1 - (1 - p) : R) = p by ring]
  by_cases hsp : M.Spanning A
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsp h), (M.corank_eq_zero_iff_spanning hA).mpr hsp,
      Nat.sub_zero, pow_zero, mul_one, mul_assoc, ← pow_add, rk_add_nullity_of_subset hA]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsp),
      zero_pow (mt (M.corank_eq_zero_iff_spanning hA).mp hsp), mul_zero, zero_mul]

/-- All-terminal reliability specialization of `tuttePoly` over any field `K` with `1 - p ≠ 0`. -/
theorem matroidReliability_eq_mul_aeval_tuttePoly {α : Type u} (M : Matroid α) [M.Finite]
    {K : Type v} [Field K] {p : K} (hp : 1 - p ≠ 0) :
    matroidReliability M p =
      (1 - p) ^ M.nullity M.E * p ^ M.rank * MvPolynomial.aeval ![1, (1 - p)⁻¹] M.tuttePoly := by
  have hnu : M.E.ncard - M.rank = M.nullity M.E := by
    have := rk_add_nullity_of_subset (M := M) Subset.rfl; rw [M.rk_ground] at this; omega
  rw [matroidReliability_eq_tutteRecipe,
    tutteRecipe_eq_mul_aeval M (u := 1) (v := (1 - p)⁻¹) (mul_one p) (mul_inv_cancel₀ hp), hnu]

/-- All-terminal reliability of a simple graph `G` as the sum over connected spanning subgraphs. -/
noncomputable def simpleGraphReliability {V : Type u} (G : SimpleGraph V) [Finite V]
    {R : Type v} [CommRing R] (p : R) : R := by
  let _ := Fintype.ofFinite V; classical
  exact ∑ H : {H : SimpleGraph V // H ≤ G ∧ H.Connected},
    p ^ H.1.edgeSet.ncard * (1 - p) ^ (G.edgeSet \ H.1.edgeSet).ncard

/-- Unfolded definition of `simpleGraphReliability`. -/
theorem simpleGraphReliability_def {V : Type u} (G : SimpleGraph V) [Finite V]
    {R : Type v} [CommRing R] (p : R) :
    simpleGraphReliability G p = ∑ᶠ H : {H : SimpleGraph V // H ≤ G ∧ H.Connected},
      p ^ H.1.edgeSet.ncard * (1 - p) ^ (G.edgeSet \ H.1.edgeSet).ncard := by
  let _ := Fintype.ofFinite V; classical
  rw [simpleGraphReliability, finsum_eq_sum_of_fintype]

/-- If `G` is disconnected, `simpleGraphReliability G p = 0`. -/
theorem simpleGraphReliability_eq_zero_of_not_connected {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : ¬ G.Connected) {R : Type v} [CommRing R] (p : R) :
    simpleGraphReliability G p = 0 := by
  have : IsEmpty {H : SimpleGraph V // H ≤ G ∧ H.Connected} := ⟨fun ⟨_, hle, hc⟩ ↦ hG (hc.mono hle)⟩
  rw [simpleGraphReliability_def, finsum_of_isEmpty]

/-- Connected spanning subgraphs match `Matroid.Spanning` subsets of `simpleGraphCycleMatroid G`. -/
theorem Connected.simpleGraphReliability_eq_matroidReliability {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {R : Type v} [CommRing R] (p : R) :
    simpleGraphReliability G p = matroidReliability (simpleGraphCycleMatroid G) p := by
  have hsp_iff : ∀ A ⊆ G.edgeSet,
      (SimpleGraph.fromEdgeSet A).Connected ↔ (simpleGraphCycleMatroid G).Spanning A := by
    intro A hA
    have hccG : Nat.card G.ConnectedComponent = 1 := by
      rw [← Graph.componentCount_ofSimpleGraph, Graph.componentCount_eq_one_iff,
        Graph.connected_ofSimpleGraph_iff]; exact hG
    have hccA : Nat.card (SimpleGraph.fromEdgeSet A).ConnectedComponent = 1 ↔
        (SimpleGraph.fromEdgeSet A).Connected := by
      rw [← Graph.componentCount_ofSimpleGraph, Graph.componentCount_eq_one_iff,
        Graph.connected_ofSimpleGraph_iff]
    rw [← (simpleGraphCycleMatroid G).corank_eq_zero_iff_spanning (by simpa using hA), ← hccA]
    have := (simpleGraphCycleMatroid G).rk_add_corank A; have := simpleGraphCycleMatroid_rank G
    have := simpleGraphCycleMatroid_rk_add_componentCount G hA; omega
  have hedges_fromEdgeSet : ∀ A ⊆ G.edgeSet, (SimpleGraph.fromEdgeSet A).edgeSet = A := by
    intro A hA; ext e; rw [SimpleGraph.edgeSet_fromEdgeSet, mem_sdiff, and_iff_left_iff_imp]
    intro heA hdiag; induction e using Sym2.ind with | _ x y =>
    exact G.ne_of_adj (G.mem_edgeSet.mp (hA heA)) (Sym2.mk_isDiag_iff.mp hdiag)
  rw [simpleGraphReliability_def, matroidReliability_def,
    finsum_subtype_eq_finsum_cond
      (f := fun H : SimpleGraph V ↦ p ^ H.edgeSet.ncard * (1 - p) ^ (G.edgeSet \ H.edgeSet).ncard)
      (fun H ↦ H ≤ G ∧ H.Connected),
    finsum_subtype_eq_finsum_cond
      (f := fun A ↦ p ^ A.ncard * (1 - p) ^ ((simpleGraphCycleMatroid G).E \ A).ncard)
      (fun A ↦ A ⊆ (simpleGraphCycleMatroid G).E ∧ (simpleGraphCycleMatroid G).Spanning A),
    simpleGraphCycleMatroid_ground]
  change (∑ᶠ H ∈ {H : SimpleGraph V | H ≤ G ∧ H.Connected},
      p ^ H.edgeSet.ncard * (1 - p) ^ (G.edgeSet \ H.edgeSet).ncard) =
    ∑ᶠ A ∈ {A | A ⊆ G.edgeSet ∧ (simpleGraphCycleMatroid G).Spanning A},
      p ^ A.ncard * (1 - p) ^ (G.edgeSet \ A).ncard
  refine finsum_mem_eq_of_bijOn SimpleGraph.edgeSet ⟨?_, fun _ _ _ _ ↦ SimpleGraph.edgeSet_inj.mp,
    ?_⟩ (fun _ _ ↦ rfl)
  · rintro H ⟨hle, hc⟩; have hsub := SimpleGraph.edgeSet_mono hle
    exact ⟨hsub, (hsp_iff _ hsub).mp (by simpa [SimpleGraph.fromEdgeSet_edgeSet] using hc)⟩
  · rintro A ⟨hA, hsp⟩
    exact ⟨SimpleGraph.fromEdgeSet A, ⟨(SimpleGraph.fromEdgeSet_le G).mpr (sdiff_subset.trans hA),
      (hsp_iff A hA).mpr hsp⟩, hedges_fromEdgeSet A hA⟩

/-- Connected simple-graph reliability equals
`tutteRecipe (1 - p) p p 1 (simpleGraphCycleMatroid G)`. -/
theorem Connected.simpleGraphReliability_eq_tutteRecipe {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {R : Type v} [CommRing R] (p : R) :
    simpleGraphReliability G p = tutteRecipe (1 - p) p p 1 (simpleGraphCycleMatroid G) := by
  rw [Connected.simpleGraphReliability_eq_matroidReliability hG, matroidReliability_eq_tutteRecipe]

/-- Connected simple-graph reliability via `tuttePoly` over a field `K` with `1 - p ≠ 0`. -/
theorem Connected.simpleGraphReliability_eq_aeval_tuttePoly {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {K : Type v} [Field K] {p : K} (hp : 1 - p ≠ 0) :
    simpleGraphReliability G p =
      (1 - p) ^ (simpleGraphCycleMatroid G).nullity G.edgeSet *
        p ^ (simpleGraphCycleMatroid G).rank *
        MvPolynomial.aeval ![1, (1 - p)⁻¹] (simpleGraphCycleMatroid G).tuttePoly := by
  rw [Connected.simpleGraphReliability_eq_matroidReliability hG,
    ← simpleGraphCycleMatroid_ground G, matroidReliability_eq_mul_aeval_tuttePoly _ hp]

end Specializations

/-! ### 3. Headline Bundled Theorem -/

section Headline

/-- **Brylawski Universal Tutte–Grothendieck Recipe Theorem**: bundles deletion–contraction,
base normalization, Whitney duality, universal uniqueness and `MvPolynomial.aeval` factorization,
and all four classical specializations (characteristic, chromatic, flow, and reliability). -/
theorem tuttePolynomial_brylawskiUniversal_recipe
    {α : Type u} {V : Type*} {γ : Type*} {δ : Type*}
    {R : Type v} [CommRing R] {A : Type w} [AddCommGroup A] [Fintype A]
    (M : Matroid α) [M.Finite] (G : SimpleGraph V) [Finite V]
    (H : Graph γ δ) [Finite E(H)] (a b x y : R) :
    ((M.E = ∅ → tutteRecipe a b x y M = 1) ∧
      (∀ e, M.IsLoop e → tutteRecipe a b x y M = y * tutteRecipe a b x y (M ＼ {e})) ∧
      (∀ e, M.IsColoop e → tutteRecipe a b x y M = x * tutteRecipe a b x y (M ／ {e})) ∧
      (∀ e, e ∈ M.E → ¬ M.IsLoop e → ¬ M.IsColoop e →
        tutteRecipe a b x y M =
          a * tutteRecipe a b x y (M ＼ {e}) + b * tutteRecipe a b x y (M ／ {e})) ∧
      (tutteRecipe b a y x M✶ = tutteRecipe a b x y M) ∧
      (MvPolynomial.aeval ![x, y] M✶.tuttePoly = MvPolynomial.aeval ![y, x] M.tuttePoly)) ∧
    ((∀ {u v : R}, b * u = x → a * v = y →
        tutteRecipe a b x y M =
          a ^ (M.E.ncard - M.rank) * b ^ M.rank * MvPolynomial.aeval ![u, v] M.tuttePoly) ∧
      (∀ (f : Matroid α → R) (c : R),
        (∀ (N : Matroid α) [N.Finite], N.E = ∅ → f N = c) →
        (∀ (N : Matroid α) [N.Finite] (e : α), N.IsLoop e → f N = y * f (N ＼ {e})) →
        (∀ (N : Matroid α) [N.Finite] (e : α), N.IsColoop e → f N = x * f (N ／ {e})) →
        (∀ (N : Matroid α) [N.Finite] (e : α), e ∈ N.E → ¬ N.IsLoop e → ¬ N.IsColoop e →
          f N = a * f (N ＼ {e}) + b * f (N ／ {e})) →
        f M = c * tutteRecipe a b x y M ∧
          ∀ {u v : R}, b * u = x → a * v = y →
            f M = c * a ^ (M.E.ncard - M.rank) * b ^ M.rank *
              MvPolynomial.aeval ![u, v] M.tuttePoly)) ∧
    (M.charPoly = tutteRecipe (1 : Polynomial ℤ) (-1) (Polynomial.X - 1) 0 M ∧
      G.chromaticPolynomial =
        Polynomial.X ^ Nat.card G.ConnectedComponent *
          tutteRecipe (1 : Polynomial ℤ) (-1) (Polynomial.X - 1) 0 (simpleGraphCycleMatroid G) ∧
      (graphFlowCount H A : ℤ) =
        (tutteRecipe (-1 : Polynomial ℤ) 1 0 (Polynomial.X - 1) (graphCycleMatroid H)).eval
          (Fintype.card A : ℤ) ∧
      ∀ p : R, matroidReliability M p = tutteRecipe (1 - p) p p 1 M) := by
  refine ⟨⟨fun hE ↦ tutteRecipe_of_ground_empty a b x y hE,
    fun e he ↦ IsLoop.tutteRecipe_eq a b x y he, fun e he ↦ IsColoop.tutteRecipe_eq a b x y he,
    fun e he hl hc ↦ tutteRecipe_eq_add_of_not_isLoop_of_not_isColoop a b x y he hl hc,
    dual_tutteRecipe a b x y M, M.aeval_tuttePoly_dual x y⟩,
    ⟨fun hbu hav ↦ tutteRecipe_eq_mul_aeval M hbu hav,
     fun f c h1 h2 h3 h4 ↦ ⟨tutteRecipe_universal f c a b x y h1 h2 h3 h4 M,
       fun hbu hav ↦ tutteRecipe_universal_aeval f c a b x y _ _ hbu hav h1 h2 h3 h4 M⟩⟩,
    ⟨charPoly_eq_tutteRecipe M, chromaticPolynomial_eq_mul_tutteRecipe G,
     graphFlowCount_eq_eval_tutteRecipe H A, fun p ↦ matroidReliability_eq_tutteRecipe M p⟩⟩

end Headline

/-! ### 4. Concrete Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Positive Tutte polynomial witness on `unif 2 3`: `T_{U_{2,3}}(x, y) = x^2 + x + y`. -/
theorem unif_two_three_tuttePoly :
    (Matroid.unif 2 3).tuttePoly = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [Matroid.unif_tuttePoly_eq (by omega) (by omega), show Finset.Icc 1 2 = {1, 2} by decide,
    show Finset.Icc 1 (3 - 2) = {1} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.sum_singleton]; norm_num; ring

/-- The cycle matroid of `K_3` (`⊤ : SimpleGraph (Fin 3)`) is isomorphic to `unif 2 3`. -/
theorem simpleGraphCycleMatroid_top_fin_three_isIso :
    (simpleGraphCycleMatroid (⊤ : SimpleGraph (Fin 3))).IsIso (Matroid.unif 2 3) := by
  let toIdx : Sym2 (Fin 3) → Fin 3 := fun e ↦
    if e = s(0, 1) then 0 else if e = s(0, 2) then 1 else 2
  let ofIdx : Fin 3 → Sym2 (Fin 3) := ![s(0, 1), s(0, 2), s(1, 2)]
  have hmem : ∀ i : Fin 3, ofIdx i ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
    intro i; fin_cases i <;> decide
  have hto : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet, ofIdx (toIdx e) = e := by
    intro e _; induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp_all [toIdx, ofIdx]
  have hof : ∀ i : Fin 3, toIdx (ofIdx i) = i := by intro i; fin_cases i <;> decide
  let eqv : (simpleGraphCycleMatroid (⊤ : SimpleGraph (Fin 3))).E ≃ (Matroid.unif 2 3).E :=
    ⟨fun e ↦ ⟨toIdx e.1, mem_univ _⟩,
      fun i ↦ ⟨ofIdx i.1, by simp only [simpleGraphCycleMatroid_ground]; exact hmem i.1⟩,
      fun e ↦ Subtype.ext (hto e.1 (by simpa using e.2)), fun i ↦ Subtype.ext (hof i.1)⟩
  refine ⟨Matroid.Iso.ofForallIndep eqv fun I ↦ ?_⟩
  let J : Set (Sym2 (Fin 3)) := Subtype.val '' I
  have hJK : J.encard = (Subtype.val '' (eqv '' I)).encard := by
    change (Subtype.val '' I).encard = (Subtype.val '' (eqv '' I)).encard
    rw [Subtype.val_injective.encard_image, Subtype.val_injective.encard_image,
      eqv.injective.encard_image]
  have hJsub : J ⊆ (⊤ : SimpleGraph (Fin 3)).edgeSet := by rintro _ ⟨e, _, rfl⟩; simpa using e.2
  rw [simpleGraphCycleMatroid_indep_iff, Matroid.unif_indep_iff, and_iff_right hJsub, ← hJK]
  have hJfin : J.Finite := Set.toFinite J
  constructor
  · intro hacyc; by_contra hlt
    have h3 : 3 ≤ J.ncard := by
      have hne : ¬ J.encard ≤ 2 := hlt; rw [← hJfin.cast_ncard_eq] at hne
      have : ¬ J.ncard ≤ 2 := fun h ↦ hne (Nat.cast_le.mpr h); omega
    have hEcard : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide
    have hJeq : J = (⊤ : SimpleGraph (Fin 3)).edgeSet :=
      Set.eq_of_subset_of_ncard_le hJsub (by rw [hEcard]; exact h3) (Set.toFinite _)
    change (SimpleGraph.fromEdgeSet J).IsAcyclic at hacyc
    rw [hJeq, SimpleGraph.fromEdgeSet_edgeSet] at hacyc
    let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
      .cons (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
        (.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
          (.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 2 0 by decide) .nil))
    exact hacyc c ((SimpleGraph.Walk.isCycle_def c).mpr
      ⟨(SimpleGraph.Walk.isTrail_def c).mpr (by simp [c]), by simp [c], by simp [c]⟩)
  · intro hle v c hc
    have h3 := hc.three_le_length
    have hsub : c.edges.toFinset ⊆ hJfin.toFinset := fun e he ↦ by
      rw [List.mem_toFinset] at he; have he' := SimpleGraph.Walk.edges_subset_edgeSet c he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he'; exact hJfin.mem_toFinset.mpr he'.1
    have hcard_c : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
    have hle_ncard : J.ncard ≤ 2 := by rw [← hJfin.cast_ncard_eq] at hle; exact Nat.cast_le.mp hle
    have hcard_J : hJfin.toFinset.card ≤ 2 := by
      rwa [Set.ncard_eq_toFinset_card J hJfin] at hle_ncard
    have := Finset.card_le_card hsub; omega

/-- Positive witness: `T_{M(K_3)}(x, y) = x^2 + x + y`. -/
theorem simpleGraphCycleMatroid_top_fin_three_tuttePoly :
    (simpleGraphCycleMatroid (⊤ : SimpleGraph (Fin 3))).tuttePoly =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [simpleGraphCycleMatroid_top_fin_three_isIso.some.tuttePoly_eq, unif_two_three_tuttePoly]

/-- Positive witness: `P_{K_3}(X) = X (X - 1) (X - 2)`. -/
theorem top_fin_three_chromaticPolynomial_witness :
    (⊤ : SimpleGraph (Fin 3)).chromaticPolynomial =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) := by
  have hiso := simpleGraphCycleMatroid_top_fin_three_isIso.some
  have hrk : (simpleGraphCycleMatroid (⊤ : SimpleGraph (Fin 3))).rank = 2 := by
    rw [hiso.rank_eq, Matroid.unif_rank_eq]; norm_num
  have hcc : Nat.card (⊤ : SimpleGraph (Fin 3)).ConnectedComponent = 1 := by
    have h := simpleGraphCycleMatroid_rank (⊤ : SimpleGraph (Fin 3))
    rw [hrk, Nat.card_fin] at h; omega
  rw [chromaticPolynomial_eq_mul_aeval_tuttePoly, hcc, hrk,
    simpleGraphCycleMatroid_top_fin_three_tuttePoly]
  simp only [pow_one, even_two, Even.neg_pow, one_pow, mul_one, map_add, map_pow,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_zero]
  ring

/-- Positive witness: `K_3` has `2` nowhere-zero `ℤ/3ℤ`-flows. -/
theorem top_fin_three_zmod_three_flowCount :
    graphFlowCount (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) (ZMod 3) = 2 := by
  apply Nat.cast_injective (R := ℤ); rw [graphFlowCount_eq_mul_eval_tuttePoly]
  have hiso := simpleGraphCycleMatroid_top_fin_three_isIso.some
  have hM : simpleGraphCycleMatroid (⊤ : SimpleGraph (Fin 3)) =
      graphCycleMatroid (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) := rfl
  have hnu : (simpleGraphCycleMatroid (⊤ : SimpleGraph (Fin 3))).nullity
      E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) = 1 := by
    have := rk_add_nullity_of_subset (M := simpleGraphCycleMatroid (⊤ : SimpleGraph (Fin 3)))
      (Subset.rfl : E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) ⊆
        (simpleGraphCycleMatroid (⊤ : SimpleGraph (Fin 3))).E)
    have : (simpleGraphCycleMatroid (⊤ : SimpleGraph (Fin 3))).rk
        E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) = 2 := by
      rw [Graph.edgeSet_ofSimpleGraph, ← simpleGraphCycleMatroid_ground, Matroid.rk_ground,
        hiso.rank_eq, Matroid.unif_rank_eq]; norm_num
    have : E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).ncard = 3 := by
      rw [Graph.edgeSet_ofSimpleGraph, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide
    omega
  rw [← hM, hnu, simpleGraphCycleMatroid_top_fin_three_tuttePoly, ZMod.card]; simp

/-- Positive witness: `matroidReliability (unif 2 3) p = 3 p^2 (1 - p) + p^3`. -/
theorem unif_two_three_matroidReliability {R : Type v} [CommRing R] (p : R) :
    matroidReliability (Matroid.unif 2 3) p = 3 * p ^ 2 * (1 - p) + p ^ 3 := by
  rw [matroidReliability_eq_tutteRecipe]
  have hnl (k n : ℕ) (hk : 1 ≤ k) : ¬ (Matroid.unif k (n + 1)).IsLoop 0 := by
    rw [Matroid.unif_isLoop_iff]; omega
  have hnc (k n : ℕ) (hkn : k ≤ n) : ¬ (Matroid.unif k (n + 1)).IsColoop 0 := by
    rw [← Matroid.dual_isLoop_iff_isColoop, Matroid.unif_dual_eq (by omega),
      Matroid.unif_isLoop_iff]; omega
  have hc11 : (Matroid.unif 1 1).IsColoop 0 := by
    rw [← Matroid.dual_isLoop_iff_isColoop, Matroid.unif_dual_eq le_rfl, Matroid.unif_isLoop_iff]
  have hE0 : (Matroid.unif 0 0).E = ∅ := by ext x; exact Fin.elim0 x
  have h11 : tutteRecipe (1 - p) p p 1 (Matroid.unif 1 1) = p := by
    rw [IsColoop.tutteRecipe_eq _ _ _ _ hc11,
      Iso.tutteRecipe_eq _ _ _ _ (Matroid.unifContractElemIso 0 0 0),
      tutteRecipe_of_ground_empty _ _ _ _ hE0, mul_one]
  have h22 : tutteRecipe (1 - p) p p 1 (Matroid.unif 2 2) = p ^ 2 := by
    have hc22 : (Matroid.unif 2 2).IsColoop 0 := by
      rw [← Matroid.dual_isLoop_iff_isColoop, Matroid.unif_dual_eq le_rfl, Matroid.unif_isLoop_iff]
    rw [IsColoop.tutteRecipe_eq _ _ _ _ hc22,
      Iso.tutteRecipe_eq _ _ _ _ (Matroid.unifContractElemIso 1 1 0), h11]; ring
  have h12 : tutteRecipe (1 - p) p p 1 (Matroid.unif 1 2) = (1 - p) * p + p := by
    have hl01 : (Matroid.unif 0 1).IsLoop 0 := Matroid.unif_isLoop_iff.mpr rfl
    rw [tutteRecipe_eq_add_of_not_isLoop_of_not_isColoop _ _ _ _ (mem_univ 0) (hnl 1 1 le_rfl)
        (hnc 1 1 le_rfl), Iso.tutteRecipe_eq _ _ _ _ (Matroid.unifDeleteElemIso 1 1 0),
      Iso.tutteRecipe_eq _ _ _ _ (Matroid.unifContractElemIso 0 1 0), h11,
      IsLoop.tutteRecipe_eq _ _ _ _ hl01,
      Iso.tutteRecipe_eq _ _ _ _ (Matroid.unifDeleteElemIso 0 0 0),
      tutteRecipe_of_ground_empty _ _ _ _ hE0, mul_one, mul_one]
  rw [tutteRecipe_eq_add_of_not_isLoop_of_not_isColoop _ _ _ _ (mem_univ 0) (hnl 2 2 (by omega))
      (hnc 2 2 le_rfl), Iso.tutteRecipe_eq _ _ _ _ (Matroid.unifDeleteElemIso 2 2 0),
    Iso.tutteRecipe_eq _ _ _ _ (Matroid.unifContractElemIso 1 2 0), h22, h12]; ring

/-- Negative sharpness witness (`U_{1,3}` vs `U_{2,3}`): `T_{U_{1,3}} = x + y + y^2`. -/
theorem unif_one_three_tuttePoly :
    (Matroid.unif 1 3).tuttePoly = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 := by
  rw [Matroid.unif_tuttePoly_eq (by omega) (by omega), show Finset.Icc 1 1 = {1} by decide,
    show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_singleton,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num; ring

/-- Negative sharpness witness: `(unif 1 3)✶ = unif 2 3` and `T_{U_{1,3}} ≠ T_{(U_{1,3})✶}`. -/
theorem unif_one_three_dual_ne :
    (Matroid.unif 1 3)✶ = Matroid.unif 2 3 ∧
      (Matroid.unif 1 3).tuttePoly ≠ (Matroid.unif 1 3)✶.tuttePoly := by
  have hdual : (Matroid.unif 1 3)✶ = Matroid.unif 2 3 := Matroid.unif_dual_eq (by omega)
  refine ⟨hdual, fun hEq ↦ ?_⟩
  have heval := congrArg (MvPolynomial.eval ![2, 0]) hEq
  rw [hdual, unif_one_three_tuttePoly, unif_two_three_tuttePoly] at heval; simp at heval

end Witnesses

end Combinatorics.ZaslavskyWhitneyEdmonds
