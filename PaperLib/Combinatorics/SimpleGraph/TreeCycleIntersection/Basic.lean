module

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Spanning-Tree Fundamental Cycle Intersections, Fundamental Bonds, and the MSTCI Invariant

This module develops the foundational theory of pairwise fundamental-cycle intersections relative to
a spanning tree `T ≤ G`, the spanning-tree cycle-intersection count `treeCycleIntersections G T`,
the minimum spanning-tree cycle-intersection number `mstciNumber G`, subgraph monotonicity, and
cut–cycle duality for fundamental bonds and non-redundant bond partitions:

* **Pairwise cycle intersection and the MSTCI invariant**: defines
  `PaperLib.SimpleGraph.CyclesIntersect`, `PaperLib.SimpleGraph.IntersectingChordPair`,
  `PaperLib.SimpleGraph.treeCycleIntersections`, `PaperLib.SimpleGraph.IsMSTCISolution`, and
  `PaperLib.SimpleGraph.mstciNumber` on arbitrary vertex types without finiteness or decidability
  binders, proves finite `powersetCard 2` and `offDiag` formulas, attainment on connected graphs,
  graph-isomorphism invariance, and comparison under chord-set injections
  (`PaperLib.SimpleGraph.treeCycleIntersections_le_of_injOn`).
* **Subgraph monotonicity**: proves that restricting a tree `T` to `T.induce G'.verts ⊓ G'.coe` on a
  subgraph `G' : G.Subgraph` (or `T ⊓ G'` on a spanning subgraph `G' ≤ G`) cannot increase
  `treeCycleIntersections` whenever the restricted subgraph remains a tree, yielding
  `mstciNumber G'.coe ≤ mstciNumber G` for MSTCI solutions `T` of `G`.
* **Fundamental bonds and non-redundant bond families**: defines `PaperLib.SimpleGraph.treeBond`
  and `PaperLib.SimpleGraph.treeBondFinset`, proves bond–fundamental-path and `edgeSide` crossing
  duality, pairwise cycle intersection of distinct chords in `treeBond G T e \ {e}`, membership of
  every co-tree chord in at least two distinct tree bonds, the bond overestimation inequality,
  existence of `PaperLib.SimpleGraph.IsNonRedundantBondFamily`, and the non-redundant bond
  underestimation inequality together with the cyclomatic-number sum identity.
* **Concrete benchmark witnesses**: establishes `mstciNumber (⊤ : SimpleGraph (Fin 3)) = 0`,
  `mstciNumber pawGraph = 0`, and `mstciNumber (⊤ : SimpleGraph (Fin 4)) = 3`.

## Main definitions

* `PaperLib.SimpleGraph.CyclesIntersect`, `PaperLib.SimpleGraph.IntersectingChordPair`,
  `PaperLib.SimpleGraph.treeCycleIntersections`, `PaperLib.SimpleGraph.IsMSTCISolution`,
  `PaperLib.SimpleGraph.mstciNumber`, `PaperLib.SimpleGraph.treeBond`,
  `PaperLib.SimpleGraph.treeBondFinset`, `PaperLib.SimpleGraph.IsNonRedundantBondFamily`

## Main results

* `PaperLib.SimpleGraph.IsTree.mem_uniquePath_out_edges_iff`,
  `PaperLib.SimpleGraph.IsTree.cyclesIntersect_iff`,
  `PaperLib.SimpleGraph.IsTree.cyclesIntersect_mk_iff`,
  `PaperLib.SimpleGraph.two_mul_treeCycleIntersections_eq_card_offDiag`,
  `PaperLib.SimpleGraph.treeCycleIntersections_eq_card_powersetCard`,
  `PaperLib.SimpleGraph.treeCycleIntersections_le_of_injOn`
* `PaperLib.SimpleGraph.Connected.exists_isMSTCISolution`,
  `PaperLib.SimpleGraph.IsMSTCISolution.treeCycleIntersections_eq_mstciNumber`,
  `PaperLib.SimpleGraph.Connected.isMSTCISolution_iff`,
  `PaperLib.SimpleGraph.Iso.treeCycleIntersections_eq`,
  `PaperLib.SimpleGraph.Iso.isMSTCISolution_iff`,
  `PaperLib.SimpleGraph.Iso.mstciNumber_eq`,
  `PaperLib.SimpleGraph.Subgraph.treeCycleIntersections_induce_inf_le`,
  `PaperLib.SimpleGraph.Subgraph.mstciNumber_le_of_isMSTCISolution`,
  `PaperLib.SimpleGraph.treeCycleIntersections_inf_le`,
  `PaperLib.SimpleGraph.mstciNumber_le_of_isMSTCISolution_of_isTree_inf`,
  `PaperLib.SimpleGraph.mstciNumber_le_of_le_of_isMSTCISolution`
* `PaperLib.SimpleGraph.self_mem_treeBond`,
  `PaperLib.SimpleGraph.treeBond_inter_edgeSet_eq_singleton`,
  `PaperLib.SimpleGraph.treeBond_injOn`,
  `PaperLib.SimpleGraph.mem_treeBond_diff_singleton_iff`,
  `PaperLib.SimpleGraph.mem_treeBond_iff_crosses_edgeSide`,
  `PaperLib.SimpleGraph.cyclesIntersect_of_mem_treeBond_diff`,
  `PaperLib.SimpleGraph.exists_two_treeBonds_of_mem_coTree`,
  `PaperLib.SimpleGraph.two_le_ncard_treeBonds_containing`,
  `PaperLib.SimpleGraph.treeCycleIntersections_le_sum_choose_treeBondFinset`,
  `PaperLib.SimpleGraph.exists_isNonRedundantBondFamily`,
  `PaperLib.SimpleGraph.sum_choose_le_treeCycleIntersections_of_isNonRedundantBondFamily`,
  `PaperLib.SimpleGraph.sum_choose_le_mstciNumber_of_isNonRedundantBondFamily`,
  `PaperLib.SimpleGraph.sum_ncard_sub_one_eq_cyclomaticNumber_of_isNonRedundantBondFamily`
* `PaperLib.SimpleGraph.mstciNumber_top_fin_three`, `PaperLib.SimpleGraph.mstciNumber_pawGraph`,
  `PaperLib.SimpleGraph.treeCycleIntersections_top_fin_four`,
  `PaperLib.SimpleGraph.mstciNumber_top_fin_four`,
  `PaperLib.SimpleGraph.three_le_mstciNumber_top_fin_four`

## References

* N. Deo, G. Prabhu, and M. S. Krishnamoorthy, *Algorithms for Generating Fundamental Cycles in a
  Graph*, ACM Transactions on Mathematical Software (1982), DOI `10.1145/355984.355988`.
* M. M. Sysło, *On cycle bases of a graph*, Networks (1979), DOI `10.1002/net.3230090203`.
* P. Vismara, *Union of all the Minimum Cycle Bases of a Graph*, The Electronic Journal of
  Combinatorics (1997), DOI `10.37236/1294`.
* J. Oxley, *Matroid Theory*, Oxford University Press (2011),
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.

## Tags

graph theory, spanning tree, fundamental cycle, fundamental bond, cycle intersection, MSTCI
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Pairwise Fundamental-Cycle Intersection and the MSTCI Invariant -/
section CyclesIntersectAndInvariant
variable {V W : Type*}

/-- Orientation independence of `uniquePath` edges on `Sym2.out`: for `e = s(u, v)`, an edge `et`
lies on `hT.uniquePath e.out.1 e.out.2` iff `et` lies on `hT.uniquePath u v`. -/
theorem IsTree.mem_uniquePath_out_edges_iff {T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} {u v : V} (he : e = s(u, v)) {et : Sym2 V} :
    et ∈ (hT.uniquePath e.out.1 e.out.2).edges ↔ et ∈ (hT.uniquePath u v).edges := by
  rcases Sym2.eq_iff.mp ((Sym2.mk_fst_out_snd_out e).trans he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, ← hT.uniquePath_reverse u v, Walk.edges_reverse, List.mem_reverse]

/-- Two unordered vertex pairs `e₁` and `e₂` have *intersecting fundamental cycles* relative to `T`
if `T` is a tree, `e₁ ≠ e₂`, and the unique `T`-paths between the endpoints of `e₁` and of `e₂`
share at least one edge. -/
@[expose] def CyclesIntersect (T : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ hT : T.IsTree, e₁ ≠ e₂ ∧
    ∃ et ∈ (hT.uniquePath e₁.out.1 e₁.out.2).edges, et ∈ (hT.uniquePath e₂.out.1 e₂.out.2).edges

/-- Definitional characterization of `PaperLib.SimpleGraph.CyclesIntersect`. -/
theorem cyclesIntersect_def (T : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    CyclesIntersect T e₁ e₂ ↔ ∃ hT : T.IsTree, e₁ ≠ e₂ ∧
      ∃ et ∈ (hT.uniquePath e₁.out.1 e₁.out.2).edges,
        et ∈ (hT.uniquePath e₂.out.1 e₂.out.2).edges := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.CyclesIntersect`. -/
@[grind =] theorem cyclesIntersect_iff {T : SimpleGraph V} {e₁ e₂ : Sym2 V} :
    CyclesIntersect T e₁ e₂ ↔ ∃ hT : T.IsTree, e₁ ≠ e₂ ∧
      ∃ et ∈ (hT.uniquePath e₁.out.1 e₁.out.2).edges,
        et ∈ (hT.uniquePath e₂.out.1 e₂.out.2).edges := Iff.rfl

/-- `CyclesIntersect T e₁ e₂` implies `T.IsTree`. -/
theorem CyclesIntersect.isTree {T : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (h : CyclesIntersect T e₁ e₂) : T.IsTree := h.choose

/-- `CyclesIntersect T e₁ e₂` implies `e₁ ≠ e₂`. -/
theorem CyclesIntersect.ne {T : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (h : CyclesIntersect T e₁ e₂) : e₁ ≠ e₂ := h.choose_spec.1

/-- Symmetry of `PaperLib.SimpleGraph.CyclesIntersect`. -/
theorem CyclesIntersect.symm {T : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (h : CyclesIntersect T e₁ e₂) : CyclesIntersect T e₂ e₁ :=
  let ⟨hT, hne, et, het₁, het₂⟩ := h; ⟨hT, hne.symm, et, het₂, het₁⟩

/-- Commutativity of `PaperLib.SimpleGraph.CyclesIntersect`. -/
theorem cyclesIntersect_comm {T : SimpleGraph V} {e₁ e₂ : Sym2 V} :
    CyclesIntersect T e₁ e₂ ↔ CyclesIntersect T e₂ e₁ :=
  ⟨CyclesIntersect.symm, CyclesIntersect.symm⟩

/-- `PaperLib.SimpleGraph.CyclesIntersect` is irreflexive. -/
theorem not_cyclesIntersect_self (T : SimpleGraph V) (e : Sym2 V) : ¬CyclesIntersect T e e :=
  fun h ↦ h.ne rfl

/-- Characterization of `CyclesIntersect T e₁ e₂` when `hT : T.IsTree` is already given. -/
theorem IsTree.cyclesIntersect_iff {T : SimpleGraph V} (hT : T.IsTree) {e₁ e₂ : Sym2 V} :
    CyclesIntersect T e₁ e₂ ↔ e₁ ≠ e₂ ∧
      ∃ et ∈ (hT.uniquePath e₁.out.1 e₁.out.2).edges,
        et ∈ (hT.uniquePath e₂.out.1 e₂.out.2).edges :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hT, h⟩⟩

/-- Orientation-free characterization of `CyclesIntersect T s(u₁, v₁) s(u₂, v₂)` on a tree `T`. -/
theorem IsTree.cyclesIntersect_mk_iff {T : SimpleGraph V} (hT : T.IsTree) {u₁ v₁ u₂ v₂ : V} :
    CyclesIntersect T s(u₁, v₁) s(u₂, v₂) ↔ s(u₁, v₁) ≠ s(u₂, v₂) ∧
      ∃ et ∈ (hT.uniquePath u₁ v₁).edges, et ∈ (hT.uniquePath u₂ v₂).edges := by
  rw [IsTree.cyclesIntersect_iff hT]
  exact and_congr_right' (exists_congr fun et ↦ by
    rw [IsTree.mem_uniquePath_out_edges_iff hT rfl, IsTree.mem_uniquePath_out_edges_iff hT rfl])

/-- Predicate characterizing unordered pairs `p = s(e₁, e₂)` of co-tree chords of `G` relative to
`T` whose fundamental cycles share at least one tree edge. -/
@[expose] def IntersectingChordPair (G T : SimpleGraph V) (p : Sym2 (Sym2 V)) : Prop :=
  ∃ e₁ ∈ (G.coTree T).edgeSet, ∃ e₂ ∈ (G.coTree T).edgeSet,
    p = s(e₁, e₂) ∧ CyclesIntersect T e₁ e₂

/-- Definitional characterization of `PaperLib.SimpleGraph.IntersectingChordPair`. -/
theorem intersectingChordPair_def (G T : SimpleGraph V) (p : Sym2 (Sym2 V)) :
    IntersectingChordPair G T p ↔ ∃ e₁ ∈ (G.coTree T).edgeSet, ∃ e₂ ∈ (G.coTree T).edgeSet,
      p = s(e₁, e₂) ∧ CyclesIntersect T e₁ e₂ := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IntersectingChordPair` on an unordered pair
`s(e₁, e₂)`. -/
@[grind =] theorem intersectingChordPair_mk_iff {G T : SimpleGraph V} {e₁ e₂ : Sym2 V} :
    IntersectingChordPair G T s(e₁, e₂) ↔
      e₁ ∈ (G.coTree T).edgeSet ∧ e₂ ∈ (G.coTree T).edgeSet ∧ CyclesIntersect T e₁ e₂ := by
  rw [intersectingChordPair_def]
  refine ⟨?_, fun ⟨he₁, he₂, h⟩ ↦ ⟨e₁, he₁, e₂, he₂, rfl, h⟩⟩
  rintro ⟨a, ha, b, hb, heq, hab⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb, hab⟩
  · exact ⟨hb, ha, hab.symm⟩

/-- Every intersecting chord pair is non-diagonal. -/
theorem IntersectingChordPair.not_isDiag {G T : SimpleGraph V} {p : Sym2 (Sym2 V)}
    (hp : IntersectingChordPair G T p) : ¬p.IsDiag := by
  obtain ⟨e₁, -, e₂, -, rfl, h⟩ := hp; rw [Sym2.mk_isDiag_iff]; exact h.ne

/-- The *spanning-tree cycle-intersection count* $\cap_G(T)$: the number of unordered pairs of
co-tree chords in `G.coTree T` whose fundamental cycles relative to `T` intersect. -/
noncomputable def treeCycleIntersections (G T : SimpleGraph V) : ℕ :=
  {p : Sym2 (Sym2 V) | IntersectingChordPair G T p}.ncard

/-- Definitional expansion of `PaperLib.SimpleGraph.treeCycleIntersections`. -/
theorem treeCycleIntersections_def (G T : SimpleGraph V) :
    treeCycleIntersections G T = {p : Sym2 (Sym2 V) | IntersectingChordPair G T p}.ncard := by rfl

/-- If `T` is not a tree, `treeCycleIntersections G T = 0`. -/
theorem treeCycleIntersections_eq_zero_of_not_isTree {G T : SimpleGraph V} (hT : ¬T.IsTree) :
    treeCycleIntersections G T = 0 := by
  have hemp : {p : Sym2 (Sym2 V) | IntersectingChordPair G T p} = ∅ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, -, _, -, -, h⟩; exact hT h.isTree
  rw [treeCycleIntersections_def, hemp, Set.ncard_empty]

/-- If `(G.coTree T).edgeSet` has at most one chord, `treeCycleIntersections G T = 0`. -/
theorem treeCycleIntersections_eq_zero_of_coTree_subsingleton {G T : SimpleGraph V}
    (h : (G.coTree T).edgeSet.Subsingleton) : treeCycleIntersections G T = 0 := by
  have hemp : {p : Sym2 (Sym2 V) | IntersectingChordPair G T p} = ∅ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨e₁, he₁, e₂, he₂, -, hcyc⟩; exact hcyc.ne (h he₁ he₂)
  rw [treeCycleIntersections_def, hemp, Set.ncard_empty]

/-- Any graph has zero cycle intersections relative to itself. -/
@[simp] theorem treeCycleIntersections_self (G : SimpleGraph V) :
    treeCycleIntersections G G = 0 :=
  treeCycleIntersections_eq_zero_of_coTree_subsingleton (by simp)

private lemma coe_image_offDiag_filter_cyclesIntersect [DecidableEq V] {G T : SimpleGraph V}
    [Fintype (G.coTree T).edgeSet] :
    (((@Finset.filter (Sym2 V × Sym2 V) (fun p ↦ CyclesIntersect T p.1 p.2) (Classical.decPred _)
        (G.coTree T).edgeFinset.offDiag).image
      (fun p ↦ s(p.1, p.2)) : Finset (Sym2 (Sym2 V))) : Set (Sym2 (Sym2 V))) =
      {p | IntersectingChordPair G T p} := by
  ext p
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe,
    @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_offDiag, mem_edgeFinset,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨e₁, e₂⟩, ⟨⟨he₁, he₂, _⟩, hcyc⟩, h⟩ ↦ h ▸ intersectingChordPair_mk_iff.mpr
    ⟨he₁, he₂, hcyc⟩, fun ⟨e₁, he₁, e₂, he₂, h, hcyc⟩ ↦
    ⟨(e₁, e₂), ⟨⟨he₁, he₂, hcyc.ne⟩, hcyc⟩, h.symm⟩⟩

/-- Ordered double-counting formula for `PaperLib.SimpleGraph.treeCycleIntersections`: twice
`treeCycleIntersections G T` equals the number of ordered pairs of distinct co-tree chords whose
fundamental cycles intersect. -/
theorem two_mul_treeCycleIntersections_eq_card_offDiag {G T : SimpleGraph V}
    [Fintype (G.coTree T).edgeSet] :
    2 * treeCycleIntersections G T =
      (@Finset.filter (Sym2 V × Sym2 V) (fun p ↦ CyclesIntersect T p.1 p.2) (Classical.decPred _)
        (G.coTree T).edgeFinset.offDiag).card := by
  classical
  let O := @Finset.filter (Sym2 V × Sym2 V) (fun p ↦ CyclesIntersect T p.1 p.2)
    (Classical.decPred _) (G.coTree T).edgeFinset.offDiag
  let U := O.image (fun p ↦ s(p.1, p.2))
  rw [treeCycleIntersections_def, ← coe_image_offDiag_filter_cyclesIntersect, Set.ncard_coe_finset]
  have hfib : ∀ q ∈ U, (O.filter (fun p ↦ s(p.1, p.2) = q)).card = 2 := by
    intro q hq
    obtain ⟨⟨e₁, e₂⟩, hpO, rfl⟩ := Finset.mem_image.mp hq; dsimp only at hpO ⊢
    obtain ⟨hp_off, hcyc⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hpO
    obtain ⟨he₁, he₂, hne⟩ := Finset.mem_offDiag.mp hp_off
    have hpair : O.filter (fun p ↦ s(p.1, p.2) = s(e₁, e₂)) = {(e₁, e₂), (e₂, e₁)} := by
      ext ⟨a, b⟩
      simp only [O, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
        Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      refine ⟨fun ⟨_, h⟩ ↦ h, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨he₁, he₂, hne⟩, hcyc⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨⟨he₂, he₁, hne.symm⟩, hcyc.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hpair, Finset.card_pair (fun h ↦ hne (Prod.mk.inj h).1)]
  have hsum := Finset.card_eq_sum_card_image (f := fun p : Sym2 V × Sym2 V ↦ s(p.1, p.2)) O
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  exact (mul_comm 2 U.card).trans hsum.symm

/-- Finite `powersetCard 2` formula for `PaperLib.SimpleGraph.treeCycleIntersections`: the number
of `2`-element subsets of `(G.coTree T).edgeFinset` whose elements have intersecting fundamental
cycles relative to `T`. -/
theorem treeCycleIntersections_eq_card_powersetCard {G T : SimpleGraph V}
    [Fintype (G.coTree T).edgeSet] :
    treeCycleIntersections G T =
      (@Finset.filter (Finset (Sym2 V))
        (fun s ↦ ∀ e₁ ∈ s, ∀ e₂ ∈ s, e₁ ≠ e₂ → CyclesIntersect T e₁ e₂)
        (Classical.decPred _) ((G.coTree T).edgeFinset.powersetCard 2)).card := by
  classical
  rw [treeCycleIntersections_def, ← coe_image_offDiag_filter_cyclesIntersect, Set.ncard_coe_finset]
  let toFin : Sym2 (Sym2 V) → Finset (Sym2 V) :=
    Sym2.lift ⟨fun a b ↦ {a, b}, fun a b ↦ Finset.pair_comm a b⟩
  refine Finset.card_bij (fun q _ ↦ toFin q) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
    (fun s hs ↦ ?_)
  · obtain ⟨⟨e₁, e₂⟩, hpO, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp_off, hcyc⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hpO
    obtain ⟨he₁, he₂, hne⟩ := Finset.mem_offDiag.mp hp_off
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, Finset.card_pair hne⟩,
        fun a ha b hb hab ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      exacts [he₁, (Finset.mem_singleton.mp hx) ▸ he₂]
    · simp only [toFin, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [absurd rfl hab, hcyc, hcyc.symm, absurd rfl hab]
  · obtain ⟨⟨a₁, b₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨⟨a₂, b₂⟩, _, rfl⟩ := Finset.mem_image.mp hq₂
    simp only [toFin, Sym2.lift_mk] at heq
    have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Sym2 V)) := heq ▸ Finset.mem_insert_self a₁ {b₁}
    have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Sym2 V)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
    have hne₁ : a₁ ≠ b₁ := (Finset.mem_offDiag.mp
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp₁).1).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
    rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
    exacts [absurd rfl hne₁, rfl, Sym2.eq_swap, absurd rfl hne₁]
  · obtain ⟨hpow, hprop⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs
    obtain ⟨hsub, hcard2⟩ := Finset.mem_powersetCard.mp hpow
    obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard2
    have hm₁ : e₁ ∈ ({e₁, e₂} : Finset (Sym2 V)) := Finset.mem_insert_self e₁ {e₂}
    have hm₂ : e₂ ∈ ({e₁, e₂} : Finset (Sym2 V)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
    exact ⟨s(e₁, e₂), Finset.mem_image.mpr ⟨(e₁, e₂),
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_offDiag.mpr ⟨hsub hm₁, hsub hm₂, hne⟩, hprop e₁ hm₁ e₂ hm₂ hne⟩, rfl⟩, rfl⟩

/-- **Chord-Injection Monotonicity**: if `Φ` injects the co-tree chords of `(G₁, T₁)` into those of
`(G₂, T₂)` on a finite target vertex type `W` and preserves `CyclesIntersect`, then
`treeCycleIntersections G₁ T₁ ≤ treeCycleIntersections G₂ T₂`. -/
theorem treeCycleIntersections_le_of_injOn [Finite W] {G₁ T₁ : SimpleGraph V}
    {G₂ T₂ : SimpleGraph W} {Φ : Sym2 V → Sym2 W}
    (hInj : Set.InjOn Φ (G₁.coTree T₁).edgeSet)
    (hMaps : Set.MapsTo Φ (G₁.coTree T₁).edgeSet (G₂.coTree T₂).edgeSet)
    (hPres : ∀ e₁ ∈ (G₁.coTree T₁).edgeSet, ∀ e₂ ∈ (G₁.coTree T₁).edgeSet,
      CyclesIntersect T₁ e₁ e₂ → CyclesIntersect T₂ (Φ e₁) (Φ e₂)) :
    treeCycleIntersections G₁ T₁ ≤ treeCycleIntersections G₂ T₂ := by
  refine Set.ncard_le_ncard_of_injOn (Sym2.map Φ) ?_ ?_
    (Set.toFinite {q | IntersectingChordPair G₂ T₂ q})
  · rintro p ⟨e₁, he₁, e₂, he₂, rfl, hcyc⟩
    exact Sym2.map_mk Φ e₁ e₂ ▸ intersectingChordPair_mk_iff.mpr
      ⟨hMaps he₁, hMaps he₂, hPres e₁ he₁ e₂ he₂ hcyc⟩
  · rintro p₁ ⟨a₁, ha₁, b₁, hb₁, rfl, -⟩ p₂ ⟨a₂, ha₂, b₂, hb₂, rfl, -⟩ heq
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hInj ha₁ ha₂ h1, hInj hb₁ hb₂ h2]
    · rw [hInj ha₁ hb₂ h1, hInj hb₁ ha₂ h2, Sym2.eq_swap]

/-- A subgraph `T` is an *MSTCI solution* of `G` if `T` is a spanning tree of `G` (`T ≤ G ∧
T.IsTree`) minimizing `treeCycleIntersections G` among all spanning trees of `G`. -/
@[expose] def IsMSTCISolution (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧
    ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree →
      treeCycleIntersections G T ≤ treeCycleIntersections G T'

/-- Definitional characterization of `PaperLib.SimpleGraph.IsMSTCISolution`. -/
theorem isMSTCISolution_def (G T : SimpleGraph V) :
    IsMSTCISolution G T ↔ T ≤ G ∧ T.IsTree ∧ ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree →
      treeCycleIntersections G T ≤ treeCycleIntersections G T' := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsMSTCISolution`. -/
@[grind =] theorem isMSTCISolution_iff {G T : SimpleGraph V} :
    IsMSTCISolution G T ↔ T ≤ G ∧ T.IsTree ∧ ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree →
      treeCycleIntersections G T ≤ treeCycleIntersections G T' := Iff.rfl

/-- The *minimum spanning-tree cycle-intersection number* $\cap(G)$ of a simple graph `G`, defined
as the infimum of `treeCycleIntersections G T` over all spanning trees `T ≤ G`. -/
noncomputable def mstciNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ treeCycleIntersections G T = k}

/-- Definitional expansion of `PaperLib.SimpleGraph.mstciNumber`. -/
theorem mstciNumber_def (G : SimpleGraph V) :
    mstciNumber G =
      sInf {k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ treeCycleIntersections G T = k} := by
  rfl

/-- For any spanning tree `T ≤ G`, `mstciNumber G ≤ treeCycleIntersections G T`. -/
theorem mstciNumber_le_treeCycleIntersections {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) : mstciNumber G ≤ treeCycleIntersections G T := Nat.sInf_le ⟨T, hTG, hT, rfl⟩

/-- Every connected simple graph admits an MSTCI solution spanning tree. -/
theorem Connected.exists_isMSTCISolution {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : SimpleGraph V, IsMSTCISolution G T := by
  obtain ⟨T₀, hT₀G, hT₀⟩ := hG.exists_spanning_tree
  obtain ⟨T, hTG, hT, hTk⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ treeCycleIntersections G T = k})
    ⟨treeCycleIntersections G T₀, T₀, hT₀G, hT₀, rfl⟩
  exact ⟨T, hTG, hT, fun T' hT'G hT' ↦ hTk ▸ Nat.sInf_le ⟨T', hT'G, hT', rfl⟩⟩

/-- For any MSTCI solution `T` of `G`, `treeCycleIntersections G T = mstciNumber G`. -/
theorem IsMSTCISolution.treeCycleIntersections_eq_mstciNumber {G T : SimpleGraph V}
    (h : IsMSTCISolution G T) : treeCycleIntersections G T = mstciNumber G := by
  obtain ⟨hTG, hT, hmin⟩ := h
  refine le_antisymm ?_ (mstciNumber_le_treeCycleIntersections hTG hT)
  obtain ⟨T', hT'G, hT', hTk'⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ T' : SimpleGraph V, T' ≤ G ∧ T'.IsTree ∧ treeCycleIntersections G T' = k})
    ⟨treeCycleIntersections G T, T, hTG, hT, rfl⟩
  exact mstciNumber_def G ▸ hTk' ▸ hmin T' hT'G hT'

/-- On a connected graph `G`, `mstciNumber G ≤ treeCycleIntersections G T` for every spanning tree
`T ≤ G`. -/
theorem Connected.mstciNumber_le_treeCycleIntersections {G T : SimpleGraph V} (hG : G.Connected)
    (hTG : T ≤ G) (hT : T.IsTree) : mstciNumber G ≤ treeCycleIntersections G T := by
  obtain ⟨_, hSol⟩ := Connected.exists_isMSTCISolution hG
  exact hSol.treeCycleIntersections_eq_mstciNumber ▸ hSol.2.2 T hTG hT

/-- On a connected graph `G`, `T` is an MSTCI solution iff `T ≤ G`, `T.IsTree`, and
`treeCycleIntersections G T = mstciNumber G`. -/
theorem Connected.isMSTCISolution_iff {G T : SimpleGraph V} (hG : G.Connected) :
    IsMSTCISolution G T ↔ T ≤ G ∧ T.IsTree ∧ treeCycleIntersections G T = mstciNumber G :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.treeCycleIntersections_eq_mstciNumber⟩, fun ⟨hTG, hT, heq⟩ ↦
    ⟨hTG, hT, fun _ hT'G hT' ↦
      heq ▸ Connected.mstciNumber_le_treeCycleIntersections hG hT'G hT'⟩⟩

/-- Every tree has MSTCI number `0`. -/
theorem IsTree.mstciNumber_eq_zero {G : SimpleGraph V} (hG : G.IsTree) : mstciNumber G = 0 :=
  Nat.eq_zero_of_le_zero ((mstciNumber_le_treeCycleIntersections le_rfl hG).trans_eq
    (treeCycleIntersections_self G))

private lemma iso_map_isTree {T : SimpleGraph V} (f : V ≃ W) (hT : T.IsTree) :
    (T.map f.toEmbedding).IsTree := (_root_.SimpleGraph.Iso.map f T).symm.isTree_iff.mpr hT

private lemma map_symm_map_eq (T : SimpleGraph V) (f : V ≃ W) :
    (T.map f.toEmbedding).map f.symm.toEmbedding = T := by
  ext u v; simp only [Equiv.coe_toEmbedding]
  refine ⟨?_, fun huv ↦ ⟨huv.ne, f u, f v, ⟨f.injective.ne huv.ne, u, v, huv, rfl, rfl⟩,
    f.symm_apply_apply u, f.symm_apply_apply v⟩⟩
  rintro ⟨-, x, y, ⟨-, a, b, hab, rfl, rfl⟩, hx, hy⟩
  exact (f.symm_apply_apply a ▸ hx) ▸ (f.symm_apply_apply b ▸ hy) ▸ hab

private lemma cyclesIntersect_map_equiv {T : SimpleGraph V} (f : V ≃ W) {e₁ e₂ : Sym2 V}
    (h : CyclesIntersect T e₁ e₂) :
    CyclesIntersect (T.map f.toEmbedding) (Sym2.map f e₁) (Sym2.map f e₂) := by
  induction e₁ using Sym2.inductionOn with | _ u₁ v₁ =>
  induction e₂ using Sym2.inductionOn with | _ u₂ v₂ =>
  have hT := h.isTree; have hT' : (T.map f.toEmbedding).IsTree := iso_map_isTree f hT
  obtain ⟨hne, et, het₁, het₂⟩ := (IsTree.cyclesIntersect_mk_iff hT).mp h
  rw [Sym2.map_mk, Sym2.map_mk, IsTree.cyclesIntersect_mk_iff hT']
  refine ⟨fun heq ↦ hne ((Sym2.map.injective f.injective) (by simpa using heq)), ?_⟩
  let φ : T →g T.map f.toEmbedding :=
    ⟨f, fun {a b} hab ↦ ⟨f.injective.ne hab.ne, a, b, hab, rfl, rfl⟩⟩
  have hp₁ := hT'.uniquePath_eq_of_isPath ((hT.uniquePath_isPath u₁ v₁).map (f := φ) f.injective)
  have hp₂ := hT'.uniquePath_eq_of_isPath ((hT.uniquePath_isPath u₂ v₂).map (f := φ) f.injective)
  exact ⟨Sym2.map f et, hp₁ ▸ Walk.edges_map φ _ ▸ List.mem_map_of_mem het₁,
    hp₂ ▸ Walk.edges_map φ _ ▸ List.mem_map_of_mem het₂⟩

private lemma coTree_edgeSet_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (S : SimpleGraph V) {c : Sym2 V} (hc : c ∈ (G.coTree S).edgeSet) :
    Sym2.map φ.toEquiv c ∈ (H.coTree (S.map φ.toEquiv.toEmbedding)).edgeSet := by
  induction c using Sym2.inductionOn with | _ u v =>
    rw [Sym2.map_mk, mem_edgeSet, coTree_adj]
    obtain ⟨hG, hnS⟩ := (coTree_adj G S u v).mp ((G.coTree S).mem_edgeSet.mp hc)
    exact ⟨φ.map_adj_iff.mpr hG, fun ⟨_, _, _, hab, ha, hb⟩ ↦
      hnS (φ.toEquiv.injective ha ▸ φ.toEquiv.injective hb ▸ hab)⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.treeCycleIntersections` on arbitrary vertex
types. -/
theorem Iso.treeCycleIntersections_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (T : SimpleGraph V) :
    treeCycleIntersections G T = treeCycleIntersections H (T.map e.toEquiv.toEmbedding) := by
  let T' : SimpleGraph W := T.map e.toEquiv.toEmbedding
  let F : Sym2 (Sym2 V) → Sym2 (Sym2 W) := Sym2.map (Sym2.map e.toEquiv)
  have hFinj : Function.Injective F :=
    Sym2.map.injective (Sym2.map.injective e.toEquiv.injective)
  have himg : F '' {p | IntersectingChordPair G T p} = {q | IntersectingChordPair H T' q} := by
    ext q; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨p, ⟨e₁, he₁, e₂, he₂, rfl, hcyc⟩, rfl⟩; dsimp only [F, Sym2.map_mk]
      exact intersectingChordPair_mk_iff.mpr
        ⟨coTree_edgeSet_map_iso e T he₁, coTree_edgeSet_map_iso e T he₂,
          cyclesIntersect_map_equiv e.toEquiv hcyc⟩
    · rintro ⟨f₁, hf₁, f₂, hf₂, rfl, hcyc⟩
      have hT_eq : T'.map e.symm.toEquiv.toEmbedding = T := map_symm_map_eq T e.toEquiv
      refine ⟨s(Sym2.map e.symm.toEquiv f₁, Sym2.map e.symm.toEquiv f₂),
        intersectingChordPair_mk_iff.mpr ⟨hT_eq ▸ coTree_edgeSet_map_iso e.symm T' hf₁,
          hT_eq ▸ coTree_edgeSet_map_iso e.symm T' hf₂,
          hT_eq ▸ cyclesIntersect_map_equiv e.symm.toEquiv hcyc⟩, ?_⟩
      have hmap_id : ∀ x : Sym2 W, Sym2.map e.toEquiv (Sym2.map e.symm.toEquiv x) = x :=
        fun x ↦ Sym2.inductionOn x fun _ _ ↦ by simp [Sym2.map_mk]
      dsimp only [F]; rw [Sym2.map_mk, hmap_id, hmap_id]
  rw [treeCycleIntersections_def, treeCycleIntersections_def, ← himg,
    Set.ncard_image_of_injective _ hFinj]

private lemma map_le_of_le_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T : SimpleGraph V} (hTG : T ≤ G) : T.map e.toEquiv.toEmbedding ≤ H := by
  rintro _ _ ⟨-, u, v, huv, rfl, rfl⟩; exact e.map_adj_iff.mpr (hTG huv)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsMSTCISolution`. -/
theorem Iso.isMSTCISolution_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T : SimpleGraph V} :
    IsMSTCISolution G T ↔ IsMSTCISolution H (T.map e.toEquiv.toEmbedding) := by
  constructor
  · rintro ⟨hTG, hT, hmin⟩
    refine ⟨map_le_of_le_iso e hTG, iso_map_isTree e.toEquiv hT, fun T' hT'H hT' ↦ ?_⟩
    rw [← Iso.treeCycleIntersections_eq e T]
    exact (hmin (T'.map e.symm.toEquiv.toEmbedding) (map_le_of_le_iso e.symm hT'H)
      (iso_map_isTree e.symm.toEquiv hT')).trans_eq (Iso.treeCycleIntersections_eq e.symm T').symm
  · rintro ⟨hT'H, hT', hmin⟩
    have hT_eq : (T.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = T :=
      map_symm_map_eq T e.toEquiv
    refine ⟨hT_eq ▸ map_le_of_le_iso e.symm hT'H, hT_eq ▸ iso_map_isTree e.symm.toEquiv hT',
      fun S hSG hS ↦ ?_⟩
    rw [Iso.treeCycleIntersections_eq e T, Iso.treeCycleIntersections_eq e S]
    exact hmin (S.map e.toEquiv.toEmbedding) (map_le_of_le_iso e hSG) (iso_map_isTree e.toEquiv hS)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.mstciNumber`. -/
theorem Iso.mstciNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    mstciNumber G = mstciNumber H := by
  rw [mstciNumber_def, mstciNumber_def]; congr 1; ext k
  exact ⟨fun ⟨T, hTG, hT, hk⟩ ↦ ⟨T.map e.toEquiv.toEmbedding, map_le_of_le_iso e hTG,
      iso_map_isTree e.toEquiv hT, (Iso.treeCycleIntersections_eq e T).symm.trans hk⟩,
    fun ⟨T', hT'H, hT', hk⟩ ↦ ⟨T'.map e.symm.toEquiv.toEmbedding, map_le_of_le_iso e.symm hT'H,
      iso_map_isTree e.symm.toEquiv hT', (Iso.treeCycleIntersections_eq e.symm T').symm.trans hk⟩⟩

end CyclesIntersectAndInvariant

/-! ### 2. Subgraph Monotonicity -/
section SubgraphMonotonicity
variable {V : Type*} [Finite V]

/-- **Subgraph Cycle-Intersection Monotonicity**: for any subgraph `G' : G.Subgraph` on a finite
vertex type `V` and any tree `T` on `V`, if `T' := T.induce G'.verts ⊓ G'.coe` is a tree on
`G'.verts`, then `treeCycleIntersections G'.coe T' ≤ treeCycleIntersections G T`. -/
theorem Subgraph.treeCycleIntersections_induce_inf_le {G T : SimpleGraph V} (G' : G.Subgraph)
    (hT : T.IsTree) (hT' : (T.induce G'.verts ⊓ G'.coe).IsTree) :
    treeCycleIntersections G'.coe (T.induce G'.verts ⊓ G'.coe) ≤ treeCycleIntersections G T := by
  let T' : SimpleGraph G'.verts := T.induce G'.verts ⊓ G'.coe
  let ι : T' →g T := ⟨Subtype.val, fun h ↦ h.1⟩
  refine treeCycleIntersections_le_of_injOn
    ((Sym2.map.injective Subtype.val_injective).injOn) ?_ ?_
  · intro e he
    induction e using Sym2.inductionOn with | _ x y =>
      rw [Sym2.map_mk, mem_edgeSet, coTree_adj]
      obtain ⟨hG', hnT'⟩ := (coTree_adj G'.coe T' x y).mp ((G'.coe.coTree T').mem_edgeSet.mp he)
      exact ⟨G'.adj_sub hG', fun hTxy ↦ hnT' ⟨hTxy, hG'⟩⟩
  · intro e₁ _ e₂ _ hcyc
    induction e₁ using Sym2.inductionOn with | _ x₁ y₁ =>
    induction e₂ using Sym2.inductionOn with | _ x₂ y₂ =>
      obtain ⟨hne, et, het₁, het₂⟩ := (IsTree.cyclesIntersect_mk_iff hT').mp hcyc
      rw [Sym2.map_mk, Sym2.map_mk, IsTree.cyclesIntersect_mk_iff hT]
      refine ⟨fun heq ↦ hne ((Sym2.map.injective Subtype.val_injective) (by simpa using heq)), ?_⟩
      have hp₁ := hT.uniquePath_eq_of_isPath
        ((hT'.uniquePath_isPath x₁ y₁).map (f := ι) Subtype.val_injective)
      have hp₂ := hT.uniquePath_eq_of_isPath
        ((hT'.uniquePath_isPath x₂ y₂).map (f := ι) Subtype.val_injective)
      exact ⟨Sym2.map Subtype.val et, hp₁ ▸ Walk.edges_map ι _ ▸ List.mem_map_of_mem het₁,
        hp₂ ▸ Walk.edges_map ι _ ▸ List.mem_map_of_mem het₂⟩

/-- **Subgraph MSTCI Monotonicity**: if `T` is an MSTCI solution of a finite graph `G` and
`T.induce G'.verts ⊓ G'.coe` is a tree on a subgraph `G' : G.Subgraph`, then
`mstciNumber G'.coe ≤ mstciNumber G`. -/
theorem Subgraph.mstciNumber_le_of_isMSTCISolution {G T : SimpleGraph V} (G' : G.Subgraph)
    (hSol : IsMSTCISolution G T) (hT' : (T.induce G'.verts ⊓ G'.coe).IsTree) :
    mstciNumber G'.coe ≤ mstciNumber G :=
  (mstciNumber_le_treeCycleIntersections inf_le_right hT').trans
    ((Subgraph.treeCycleIntersections_induce_inf_le G' hSol.2.1 hT').trans_eq
      hSol.treeCycleIntersections_eq_mstciNumber)

/-- **Spanning-Subgraph Cycle-Intersection Monotonicity**: for `G' ≤ G` on `[Finite V]` and any
tree `T`, if `T ⊓ G'` is a tree, then
`treeCycleIntersections G' (T ⊓ G') ≤ treeCycleIntersections G T`. -/
theorem treeCycleIntersections_inf_le {G G' T : SimpleGraph V} (hG' : G' ≤ G) (hT : T.IsTree)
    (hT' : (T ⊓ G').IsTree) :
    treeCycleIntersections G' (T ⊓ G') ≤ treeCycleIntersections G T := by
  refine treeCycleIntersections_le_of_injOn (Function.injective_id.injOn) ?_ ?_
  · intro e; refine Sym2.inductionOn e fun x y he ↦ ?_
    obtain ⟨hG'xy, hn⟩ := (coTree_adj G' (T ⊓ G') x y).mp ((G'.coTree (T ⊓ G')).mem_edgeSet.mp he)
    exact (G.coTree T).mem_edgeSet.mpr
      ((coTree_adj G T x y).mpr ⟨hG' hG'xy, fun hTxy ↦ hn ⟨hTxy, hG'xy⟩⟩)
  · intro e₁ _ e₂ _ hcyc
    induction e₁ using Sym2.inductionOn with | _ x₁ y₁ =>
    induction e₂ using Sym2.inductionOn with | _ x₂ y₂ =>
      obtain ⟨hne, et, het₁, het₂⟩ := (IsTree.cyclesIntersect_mk_iff hT').mp hcyc
      dsimp only [id]; rw [IsTree.cyclesIntersect_mk_iff hT]
      have hp₁ := hT.uniquePath_eq_of_isPath ((hT'.uniquePath_isPath x₁ y₁).mapLe inf_le_left)
      have hp₂ := hT.uniquePath_eq_of_isPath ((hT'.uniquePath_isPath x₂ y₂).mapLe inf_le_left)
      exact ⟨hne, et, hp₁ ▸ (Walk.edges_mapLe_eq_edges _ _).symm ▸ het₁,
        hp₂ ▸ (Walk.edges_mapLe_eq_edges _ _).symm ▸ het₂⟩

/-- If `G' ≤ G` on `[Finite V]`, `T` solves MSTCI for `G`, and `T ⊓ G'` is a tree, then
`mstciNumber G' ≤ mstciNumber G`. -/
theorem mstciNumber_le_of_isMSTCISolution_of_isTree_inf {G G' T : SimpleGraph V} (hG' : G' ≤ G)
    (hSol : IsMSTCISolution G T) (hT' : (T ⊓ G').IsTree) : mstciNumber G' ≤ mstciNumber G :=
  (mstciNumber_le_treeCycleIntersections inf_le_right hT').trans
    ((treeCycleIntersections_inf_le hG' hSol.2.1 hT').trans_eq
      hSol.treeCycleIntersections_eq_mstciNumber)

/-- If `T ≤ G' ≤ G` on `[Finite V]` and `T` solves MSTCI for `G`, then
`mstciNumber G' ≤ mstciNumber G`. -/
theorem mstciNumber_le_of_le_of_isMSTCISolution {G G' T : SimpleGraph V} (hTG' : T ≤ G')
    (hG'G : G' ≤ G) (hSol : IsMSTCISolution G T) : mstciNumber G' ≤ mstciNumber G :=
  mstciNumber_le_of_isMSTCISolution_of_isTree_inf hG'G hSol
    ((inf_eq_left.mpr hTG').symm ▸ hSol.2.1)

end SubgraphMonotonicity

/-! ### 3. Fundamental Bonds and Non-Redundant Bond Partitions -/
section FundamentalBonds
variable {V : Type*}

/-- The *fundamental bond* $b_e(G, T)$ of an edge `e` in `G` relative to `T`: the set of edges
`f = s(v, w) ∈ G.edgeSet` whose endpoints are disconnected in `T.deleteEdges {e}`. -/
def treeBond (G T : SimpleGraph V) (e : Sym2 V) : Set (Sym2 V) :=
  {f ∈ G.edgeSet | ∃ v w : V, f = s(v, w) ∧ ¬(T.deleteEdges {e}).Reachable v w}

/-- Definitional expansion of `PaperLib.SimpleGraph.treeBond`. -/
theorem treeBond_def (G T : SimpleGraph V) (e : Sym2 V) :
    treeBond G T e =
      {f ∈ G.edgeSet | ∃ v w : V, f = s(v, w) ∧ ¬(T.deleteEdges {e}).Reachable v w} := by rfl

/-- Membership characterization for `PaperLib.SimpleGraph.treeBond`. -/
@[grind =] theorem mem_treeBond_iff {G T : SimpleGraph V} {e f : Sym2 V} :
    f ∈ treeBond G T e ↔
      f ∈ G.edgeSet ∧ ∃ v w : V, f = s(v, w) ∧ ¬(T.deleteEdges {e}).Reachable v w := Iff.rfl

/-- Endpoint characterization of membership in `treeBond G T e`. -/
theorem mem_treeBond_mk_iff {G T : SimpleGraph V} {e : Sym2 V} {v w : V} :
    s(v, w) ∈ treeBond G T e ↔ G.Adj v w ∧ ¬(T.deleteEdges {e}).Reachable v w := by
  rw [mem_treeBond_iff, mem_edgeSet]; refine ⟨?_, fun ⟨hG, hnr⟩ ↦ ⟨hG, v, w, rfl, hnr⟩⟩
  rintro ⟨hG, a, b, heq, hnr⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hG, hnr⟩
  · exact ⟨hG, fun hr ↦ hnr hr.symm⟩

/-- Every fundamental bond of `G` is a subset of `G.edgeSet`. -/
theorem treeBond_subset_edgeSet (G T : SimpleGraph V) (e : Sym2 V) :
    treeBond G T e ⊆ G.edgeSet := fun _ hf ↦ hf.1

/-- Removing `{e}` from `treeBond G T e` leaves only co-tree chords in `(G.coTree T).edgeSet`. -/
theorem treeBond_diff_singleton_subset_coTree (G T : SimpleGraph V) (e : Sym2 V) :
    treeBond G T e \ {e} ⊆ (G.coTree T).edgeSet := by
  rintro f ⟨⟨hfG, v, w, rfl, hnr⟩, hne⟩; rw [edgeSet_coTree]
  exact ⟨hfG, fun hfT ↦ hnr
    (deleteEdges_adj.mpr ⟨T.mem_edgeSet.mp hfT, Set.mem_singleton_iff.not.mp hne⟩).reachable⟩

/-- Every tree edge `e ∈ T.edgeSet` of a spanning tree `T ≤ G` belongs to its own bond
`treeBond G T e`. -/
theorem self_mem_treeBond {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ T.edgeSet) : e ∈ treeBond G T e := by
  induction e using Sym2.inductionOn with | _ x y =>
    have hxy : T.Adj x y := T.mem_edgeSet.mp he
    exact mem_treeBond_mk_iff.mpr
      ⟨hTG hxy, isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy)⟩

/-- For any tree edge `e ∈ T.edgeSet` of a spanning tree `T ≤ G`, `e` is the unique edge of `T` in
`treeBond G T e`. -/
theorem treeBond_inter_edgeSet_eq_singleton {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) : treeBond G T e ∩ T.edgeSet = {e} := by
  ext f; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hfB, hfT⟩ ↦ by_contra fun hne ↦
    (edgeSet_coTree G T ▸ treeBond_diff_singleton_subset_coTree G T e ⟨hfB, hne⟩).2 hfT, ?_⟩
  rintro rfl; exact ⟨self_mem_treeBond hTG hT he, he⟩

/-- Distinct tree edges of a spanning tree `T ≤ G` determine distinct fundamental bonds. -/
theorem treeBond_injOn {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) :
    Set.InjOn (treeBond G T) T.edgeSet := fun _ he₁ _ he₂ heq ↦
  Set.singleton_eq_singleton_iff.mp ((treeBond_inter_edgeSet_eq_singleton hTG hT he₁).symm.trans
    (by rw [heq, treeBond_inter_edgeSet_eq_singleton hTG hT he₂]))

/-- **Bond–Fundamental-Path Duality**: on a tree `T`, an edge `f` belongs to `treeBond G T e \ {e}`
iff `f` is a co-tree chord in `(G.coTree T).edgeSet` whose fundamental path in `T` traverses `e`. -/
theorem mem_treeBond_diff_singleton_iff {G T : SimpleGraph V} (hT : T.IsTree) {e f : Sym2 V} :
    f ∈ treeBond G T e \ {e} ↔
      f ∈ (G.coTree T).edgeSet ∧ e ∈ (hT.uniquePath f.out.1 f.out.2).edges := by
  constructor
  · intro hf
    have hmk : s(f.out.1, f.out.2) ∈ treeBond G T e := by rw [Sym2.mk_fst_out_snd_out]; exact hf.1
    exact ⟨treeBond_diff_singleton_subset_coTree G T e hf,
      ((hT.uniquePath_isPath f.out.1 f.out.2).mem_edges_iff_not_reachable_deleteEdges
        hT.isAcyclic).mpr (mem_treeBond_mk_iff.mp hmk).2⟩
  · rintro ⟨hfc, he_mem⟩
    have heT : e ∈ T.edgeSet := (hT.uniquePath f.out.1 f.out.2).edges_subset_edgeSet he_mem
    have hfG : G.Adj f.out.1 f.out.2 := by
      rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact (edgeSet_coTree G T ▸ hfc).1
    refine ⟨?_, fun hfe ↦ (edgeSet_coTree G T ▸ hfc).2 (hfe ▸ heT)⟩
    rw [← Sym2.mk_fst_out_snd_out f]; exact mem_treeBond_mk_iff.mpr ⟨hfG,
      ((hT.uniquePath_isPath f.out.1 f.out.2).mem_edges_iff_not_reachable_deleteEdges
        hT.isAcyclic).mp he_mem⟩

/-- **Fundamental-Cut Characterization of `treeBond`**: on a finite vertex set, for `T.Adj x y`,
an edge `f` belongs to `treeBond G T s(x, y)` iff `f ∈ G.edgeSet` and `f` crosses
`T.edgeSide x y`. -/
theorem mem_treeBond_iff_crosses_edgeSide [Fintype V] {G T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (hxy : T.Adj x y) {f : Sym2 V} :
    f ∈ treeBond G T s(x, y) ↔ f ∈ G.edgeSet ∧ f.Crosses (T.edgeSide x y : Set V) := by
  induction f using Sym2.inductionOn with | _ u v =>
    rw [mem_treeBond_mk_iff, mem_edgeSet]
    exact and_congr_right fun _ ↦
      ((hT.uniquePath_isPath u v).mem_edges_iff_not_reachable_deleteEdges hT.isAcyclic).symm.trans
        (hT.mem_edges_iff_crosses_edgeSide hxy (hT.uniquePath_isPath u v))

/-- **Bond Pairwise Intersection**: any two distinct edges in `treeBond G T e \ {e}` relative to a
tree `T` have intersecting fundamental cycles. -/
theorem cyclesIntersect_of_mem_treeBond_diff {G T : SimpleGraph V} (hT : T.IsTree)
    {e f₁ f₂ : Sym2 V} (hf₁ : f₁ ∈ treeBond G T e \ {e}) (hf₂ : f₂ ∈ treeBond G T e \ {e})
    (hne : f₁ ≠ f₂) : CyclesIntersect T f₁ f₂ :=
  (IsTree.cyclesIntersect_iff hT).mpr ⟨hne, e,
    ((mem_treeBond_diff_singleton_iff hT).mp hf₁).2,
    ((mem_treeBond_diff_singleton_iff hT).mp hf₂).2⟩

/-- Every co-tree chord `(G.coTree T).Adj v w` belongs to `treeBond G T e` for every edge `e` along
`hT.uniquePath v w`. -/
theorem mem_treeBond_of_mem_uniquePath_edges {G T : SimpleGraph V} (hT : T.IsTree) {v w : V}
    (hc : (G.coTree T).Adj v w) {e : Sym2 V} (he : e ∈ (hT.uniquePath v w).edges) :
    e ∈ T.edgeSet ∧ s(v, w) ∈ treeBond G T e :=
  ⟨(hT.uniquePath v w).edges_subset_edgeSet he, ((mem_treeBond_diff_singleton_iff hT).mpr
    ⟨(G.coTree T).mem_edgeSet.mpr hc, (IsTree.mem_uniquePath_out_edges_iff hT rfl).mpr he⟩).1⟩

/-- Every co-tree chord `f ∈ (G.coTree T).edgeSet` belongs to the fundamental bonds of at least two
distinct tree edges `e₁ ≠ e₂` of `T`. -/
theorem exists_two_treeBonds_of_mem_coTree {G T : SimpleGraph V} (hT : T.IsTree) {f : Sym2 V}
    (hf : f ∈ (G.coTree T).edgeSet) :
    ∃ e₁ ∈ T.edgeSet, ∃ e₂ ∈ T.edgeSet, e₁ ≠ e₂ ∧
      f ∈ treeBond G T e₁ ∧ f ∈ treeBond G T e₂ := by
  induction f using Sym2.inductionOn with | _ v w =>
    have hc : (G.coTree T).Adj v w := (G.coTree T).mem_edgeSet.mp hf
    let p := hT.uniquePath v w; have hp : p.IsPath := hT.uniquePath_isPath v w
    cases hp_eq : p with
    | nil => exact absurd rfl hc.1.ne
    | @cons _ x _ h₁ q =>
      cases hq_eq : q with
      | nil => exact absurd h₁ hc.2
      | @cons _ y _ h₂ r =>
        have hnodup : (s(v, x) :: s(x, y) :: r.edges).Nodup := by
          simpa [p, hp_eq, hq_eq] using hp.isTrail.edges_nodup
        have hne_edges : s(v, x) ≠ s(x, y) :=
          fun heq ↦ (List.nodup_cons.mp hnodup).1 (heq ▸ List.mem_cons_self)
        obtain ⟨he₁T, hf₁⟩ := mem_treeBond_of_mem_uniquePath_edges hT hc
          (by change s(v, x) ∈ p.edges; simp [hp_eq])
        obtain ⟨he₂T, hf₂⟩ := mem_treeBond_of_mem_uniquePath_edges hT hc
          (by change s(x, y) ∈ p.edges; simp [hp_eq, hq_eq])
        exact ⟨s(v, x), he₁T, s(x, y), he₂T, hne_edges, hf₁, hf₂⟩

/-- Every co-tree chord `f ∈ (G.coTree T).edgeSet` relative to a spanning tree `T ≤ G` belongs to
at least two distinct fundamental bonds of `T`. -/
theorem two_le_ncard_treeBonds_containing {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {f : Sym2 V} (hf : f ∈ (G.coTree T).edgeSet) :
    2 ≤ {b : Set (Sym2 V) | ∃ e ∈ T.edgeSet, b = treeBond G T e ∧ f ∈ b}.ncard := by
  obtain ⟨e₁, he₁, e₂, he₂, hne, hf₁, hf₂⟩ := exists_two_treeBonds_of_mem_coTree hT hf
  have hbond_ne : treeBond G T e₁ ≠ treeBond G T e₂ :=
    fun heq ↦ hne (treeBond_injOn hTG hT he₁ he₂ heq)
  let B := {b : Set (Sym2 V) | ∃ e ∈ T.edgeSet, b = treeBond G T e ∧ f ∈ b}
  have hB_sub : B ⊆ (treeBond G T) '' {e | e ∈ (hT.uniquePath f.out.1 f.out.2).edges} := by
    rintro b ⟨e, heT, rfl, hfb⟩
    exact ⟨e, ((mem_treeBond_diff_singleton_iff hT).mp
      ⟨hfb, fun hfe ↦ (edgeSet_coTree G T ▸ hf).2 (hfe ▸ heT)⟩).2, rfl⟩
  have hB_fin : B.Finite :=
    ((List.finite_toSet (hT.uniquePath f.out.1 f.out.2).edges).image (treeBond G T)).subset hB_sub
  rw [← Set.ncard_pair hbond_ne]
  refine Set.ncard_le_ncard (fun b hb ↦ ?_) hB_fin
  rcases Set.mem_insert_iff.mp hb with rfl | hb
  exacts [⟨e₁, he₁, rfl, hf₁⟩, (Set.mem_singleton_iff.mp hb) ▸ ⟨e₂, he₂, rfl, hf₂⟩]

end FundamentalBonds

section FiniteBondsAndNonRedundant
variable {V : Type*}

/-- Finite-set version of `PaperLib.SimpleGraph.treeBond` on `[Fintype V]`. -/
noncomputable def treeBondFinset (G T : SimpleGraph V) [Fintype V] (e : Sym2 V) : Finset (Sym2 V) :=
  (Set.toFinite (treeBond G T e)).toFinset

/-- Definitional expansion of `PaperLib.SimpleGraph.treeBondFinset`. -/
theorem treeBondFinset_def (G T : SimpleGraph V) [Fintype V] (e : Sym2 V) :
    treeBondFinset G T e = (Set.toFinite (treeBond G T e)).toFinset := by rfl

/-- Membership equivalence between `PaperLib.SimpleGraph.treeBondFinset` and
`PaperLib.SimpleGraph.treeBond`. -/
@[simp, grind =] theorem mem_treeBondFinset [Fintype V] {G T : SimpleGraph V} {e f : Sym2 V} :
    f ∈ treeBondFinset G T e ↔ f ∈ treeBond G T e := Set.Finite.mem_toFinset _

/-- Coercion of `PaperLib.SimpleGraph.treeBondFinset` to `Set (Sym2 V)` equals
`PaperLib.SimpleGraph.treeBond`. -/
@[simp, norm_cast] theorem coe_treeBondFinset [Fintype V] (G T : SimpleGraph V) (e : Sym2 V) :
    (treeBondFinset G T e : Set (Sym2 V)) = treeBond G T e := Set.Finite.coe_toFinset _

/-- Cardinality bridge between `PaperLib.SimpleGraph.treeBondFinset` and `Set.ncard`. -/
theorem card_treeBondFinset_eq_ncard [Fintype V] (G T : SimpleGraph V) (e : Sym2 V) :
    (treeBondFinset G T e).card = (treeBond G T e).ncard := by
  rw [← Set.ncard_coe_finset, coe_treeBondFinset]

private lemma card_offDiag_eq_two_mul_choose (A : Finset (Sym2 V)) :
    A.offDiag.card = 2 * A.card.choose 2 := by
  rw [Finset.offDiag_card, Nat.choose_two_right]
  rcases Nat.even_mul_pred_self A.card with ⟨k, hk⟩
  have hsub : A.card * A.card - A.card = A.card * (A.card - 1) := by
    cases A.card <;> simp [Nat.mul_succ]
  rw [hsub, hk]; omega

/-- **Bond Overestimation Inequality**: for any spanning tree `T ≤ G` on a finite vertex set,
`treeCycleIntersections G T ≤ ∑ e ∈ T.edgeFinset, ((treeBondFinset G T e).card - 1).choose 2`. -/
theorem treeCycleIntersections_le_sum_choose_treeBondFinset [Fintype V] {G T : SimpleGraph V}
    [Fintype T.edgeSet] (hTG : T ≤ G) (hT : T.IsTree) :
    treeCycleIntersections G T ≤
      ∑ e ∈ T.edgeFinset, ((treeBondFinset G T e).card - 1).choose 2 := by
  classical
  let O := @Finset.filter (Sym2 V × Sym2 V) (fun p ↦ CyclesIntersect T p.1 p.2)
    (Classical.decPred _) (G.coTree T).edgeFinset.offDiag
  let C : Sym2 V → Finset (Sym2 V) := fun e ↦ (treeBondFinset G T e).erase e
  have hsub : O ⊆ T.edgeFinset.biUnion (fun e ↦ (C e).offDiag) := by
    intro ⟨f₁, f₂⟩ hp
    obtain ⟨hp_off, hcyc⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp
    obtain ⟨hf₁, hf₂, hne⟩ := Finset.mem_offDiag.mp hp_off
    obtain ⟨-, e, he₁, he₂⟩ := (IsTree.cyclesIntersect_iff hT).mp hcyc
    have hb₁ := (mem_treeBond_diff_singleton_iff hT).mpr ⟨mem_edgeFinset.mp hf₁, he₁⟩
    have hb₂ := (mem_treeBond_diff_singleton_iff hT).mpr ⟨mem_edgeFinset.mp hf₂, he₂⟩
    exact Finset.mem_biUnion.mpr
      ⟨e, mem_edgeFinset.mpr ((hT.uniquePath f₁.out.1 f₁.out.2).edges_subset_edgeSet he₁),
        Finset.mem_offDiag.mpr ⟨Finset.mem_erase.mpr ⟨hb₁.2, mem_treeBondFinset.mpr hb₁.1⟩,
          Finset.mem_erase.mpr ⟨hb₂.2, mem_treeBondFinset.mpr hb₂.1⟩, hne⟩⟩
  have hcardO : 2 * treeCycleIntersections G T ≤
      ∑ e ∈ T.edgeFinset, 2 * ((treeBondFinset G T e).card - 1).choose 2 := by
    rw [two_mul_treeCycleIntersections_eq_card_offDiag]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun e he ↦ ?_))
    rw [card_offDiag_eq_two_mul_choose (C e), Finset.card_erase_of_mem
      (mem_treeBondFinset.mpr (self_mem_treeBond hTG hT (mem_edgeFinset.mp he)))]
  rw [← Finset.mul_sum] at hcardO; omega

/-- A *non-redundant bond family* `bBar` of `G` relative to `T` assigns to each tree edge
`e ∈ T.edgeSet` a subset `bBar e ⊆ treeBond G T e` such that every edge `f ∈ G.edgeSet` belongs to
`bBar e` for a unique `e ∈ T.edgeSet`. -/
@[expose] def IsNonRedundantBondFamily (G T : SimpleGraph V) (bBar : Sym2 V → Set (Sym2 V)) :
    Prop :=
  (∀ e ∈ T.edgeSet, bBar e ⊆ treeBond G T e) ∧
    (∀ f ∈ G.edgeSet, ∃! e, e ∈ T.edgeSet ∧ f ∈ bBar e)

/-- Definitional characterization of `PaperLib.SimpleGraph.IsNonRedundantBondFamily`. -/
theorem isNonRedundantBondFamily_def (G T : SimpleGraph V) (bBar : Sym2 V → Set (Sym2 V)) :
    IsNonRedundantBondFamily G T bBar ↔ (∀ e ∈ T.edgeSet, bBar e ⊆ treeBond G T e) ∧
      (∀ f ∈ G.edgeSet, ∃! e, e ∈ T.edgeSet ∧ f ∈ bBar e) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsNonRedundantBondFamily`. -/
@[grind =]
theorem isNonRedundantBondFamily_iff {G T : SimpleGraph V} {bBar : Sym2 V → Set (Sym2 V)} :
    IsNonRedundantBondFamily G T bBar ↔ (∀ e ∈ T.edgeSet, bBar e ⊆ treeBond G T e) ∧
      (∀ f ∈ G.edgeSet, ∃! e, e ∈ T.edgeSet ∧ f ∈ bBar e) := Iff.rfl

/-- Every spanning tree `T ≤ G` admits a non-redundant bond family. -/
theorem exists_isNonRedundantBondFamily {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) :
    ∃ bBar : Sym2 V → Set (Sym2 V), IsNonRedundantBondFamily G T bBar := by
  have hex : ∀ f ∈ G.edgeSet, ∃ e ∈ T.edgeSet, f ∈ treeBond G T e := fun f hfG ↦ by
    by_cases hfT : f ∈ T.edgeSet
    · exact ⟨f, hfT, self_mem_treeBond hTG hT hfT⟩
    · obtain ⟨e₁, he₁, -, -, -, hf₁, -⟩ := exists_two_treeBonds_of_mem_coTree hT
        (by rw [edgeSet_coTree]; exact ⟨hfG, hfT⟩)
      exact ⟨e₁, he₁, hf₁⟩
  let σ : ∀ f, f ∈ G.edgeSet → Sym2 V := fun f hf ↦ Classical.choose (hex f hf)
  have hσ : ∀ f (hf : f ∈ G.edgeSet), σ f hf ∈ T.edgeSet ∧ f ∈ treeBond G T (σ f hf) :=
    fun f hf ↦ Classical.choose_spec (hex f hf)
  refine ⟨fun e ↦ {f : Sym2 V | ∃ hf : f ∈ G.edgeSet, σ f hf = e}, ?_,
    fun f hfG ↦ ⟨σ f hfG, ⟨(hσ f hfG).1, hfG, rfl⟩, ?_⟩⟩
  · rintro e _ f ⟨hf, rfl⟩; exact (hσ f hf).2
  · rintro _ ⟨-, _, rfl⟩; rfl

/-- In any non-redundant bond family `bBar` of a spanning tree `T ≤ G`, every tree edge
`e ∈ T.edgeSet` belongs to `bBar e`. -/
theorem IsNonRedundantBondFamily.self_mem {G T : SimpleGraph V} {bBar : Sym2 V → Set (Sym2 V)}
    (hb : IsNonRedundantBondFamily G T bBar) (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ T.edgeSet) : e ∈ bBar e := by
  obtain ⟨e', ⟨he'T, hee'⟩, -⟩ := hb.2 e (edgeSet_mono hTG he)
  have hmem : e ∈ treeBond G T e' ∩ T.edgeSet := ⟨hb.1 e' he'T hee', he⟩
  exact (Set.mem_singleton_iff.mp
    (treeBond_inter_edgeSet_eq_singleton hTG hT he'T ▸ hmem)) ▸ hee'

/-- In any non-redundant bond family `bBar` of a spanning tree `T ≤ G`, `bBar e ∩ T.edgeSet =
{e}` for every `e ∈ T.edgeSet`. -/
theorem IsNonRedundantBondFamily.inter_edgeSet_eq_singleton {G T : SimpleGraph V}
    {bBar : Sym2 V → Set (Sym2 V)} (hb : IsNonRedundantBondFamily G T bBar) (hTG : T ≤ G)
    (hT : T.IsTree) {e : Sym2 V} (he : e ∈ T.edgeSet) : bBar e ∩ T.edgeSet = {e} :=
  Set.Subset.antisymm ((Set.inter_subset_inter_left T.edgeSet (hb.1 e he)).trans_eq
    (treeBond_inter_edgeSet_eq_singleton hTG hT he))
    (Set.singleton_subset_iff.mpr ⟨hb.self_mem hTG hT he, he⟩)

/-- In any non-redundant bond family `bBar`, removing `{e}` from `bBar e` (`e ∈ T.edgeSet`) leaves
only co-tree chords in `(G.coTree T).edgeSet`. -/
theorem IsNonRedundantBondFamily.diff_singleton_subset_coTree {G T : SimpleGraph V}
    {bBar : Sym2 V → Set (Sym2 V)} (hb : IsNonRedundantBondFamily G T bBar) {e : Sym2 V}
    (he : e ∈ T.edgeSet) : bBar e \ {e} ⊆ (G.coTree T).edgeSet :=
  (Set.sdiff_subset_sdiff_left (hb.1 e he)).trans (treeBond_diff_singleton_subset_coTree G T e)

/-- Distinct tree edges have pairwise disjoint sets in any non-redundant bond family. -/
theorem IsNonRedundantBondFamily.disjoint {G T : SimpleGraph V} {bBar : Sym2 V → Set (Sym2 V)}
    (hb : IsNonRedundantBondFamily G T bBar) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ T.edgeSet)
    (he₂ : e₂ ∈ T.edgeSet) (hne : e₁ ≠ e₂) : Disjoint (bBar e₁) (bBar e₂) := by
  rw [Set.disjoint_left]; intro f hf₁ hf₂
  obtain ⟨_, -, huniq⟩ := hb.2 f (treeBond_subset_edgeSet G T e₁ (hb.1 e₁ he₁ hf₁))
  exact hne ((huniq e₁ ⟨he₁, hf₁⟩).trans (huniq e₂ ⟨he₂, hf₂⟩).symm)

private lemma card_erase_toFinset_bBar [Finite V] [DecidableEq V] {G T : SimpleGraph V}
    {bBar : Sym2 V → Set (Sym2 V)} (hb : IsNonRedundantBondFamily G T bBar) (hTG : T ≤ G)
    (hT : T.IsTree) {e : Sym2 V} (he : e ∈ T.edgeSet) :
    (((Set.toFinite (bBar e)).toFinset).erase e).card = (bBar e).ncard - 1 := by
  rw [Finset.card_erase_of_mem ((Set.Finite.mem_toFinset _).mpr (hb.self_mem hTG hT he)),
    ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private lemma pairwiseDisjoint_erase_toFinset_bBar [Finite V] [DecidableEq V] {G T : SimpleGraph V}
    [Fintype T.edgeSet] {bBar : Sym2 V → Set (Sym2 V)} (hb : IsNonRedundantBondFamily G T bBar) :
    (T.edgeFinset : Set (Sym2 V)).PairwiseDisjoint
      (fun e ↦ ((Set.toFinite (bBar e)).toFinset).erase e) :=
  fun _ he₁ _ he₂ hne ↦ Finset.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    Set.disjoint_left.mp (hb.disjoint (mem_edgeFinset.mp he₁) (mem_edgeFinset.mp he₂) hne)
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hf₁))
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hf₂))

/-- **Non-Redundant Bond Underestimation Inequality**: for any spanning tree `T ≤ G` on a finite
vertex set and any non-redundant bond family `bBar`,
`∑ e ∈ T.edgeFinset, ((bBar e).ncard - 1).choose 2 ≤ treeCycleIntersections G T`. -/
theorem sum_choose_le_treeCycleIntersections_of_isNonRedundantBondFamily [Finite V]
    {G T : SimpleGraph V} [Fintype T.edgeSet] {bBar : Sym2 V → Set (Sym2 V)}
    (hTG : T ≤ G) (hT : T.IsTree) (hb : IsNonRedundantBondFamily G T bBar) :
    ∑ e ∈ T.edgeFinset, ((bBar e).ncard - 1).choose 2 ≤ treeCycleIntersections G T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let C : Sym2 V → Finset (Sym2 V) := fun e ↦ ((Set.toFinite (bBar e)).toFinset).erase e
  have hsub : T.edgeFinset.biUnion (fun e ↦ (C e).offDiag) ⊆
      @Finset.filter (Sym2 V × Sym2 V) (fun p ↦ CyclesIntersect T p.1 p.2) (Classical.decPred _)
        (G.coTree T).edgeFinset.offDiag := by
    intro ⟨f₁, f₂⟩ hp
    obtain ⟨e, he, hpC⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hf₁C, hf₂C, hne⟩ := Finset.mem_offDiag.mp hpC
    obtain ⟨hne₁, hf₁B⟩ := Finset.mem_erase.mp hf₁C
    obtain ⟨hne₂, hf₂B⟩ := Finset.mem_erase.mp hf₂C
    have hb₁ : f₁ ∈ treeBond G T e \ {e} :=
      ⟨hb.1 e (mem_edgeFinset.mp he) ((Set.Finite.mem_toFinset _).mp hf₁B), hne₁⟩
    have hb₂ : f₂ ∈ treeBond G T e \ {e} :=
      ⟨hb.1 e (mem_edgeFinset.mp he) ((Set.Finite.mem_toFinset _).mp hf₂B), hne₂⟩
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_offDiag.mpr ⟨mem_edgeFinset.mpr (treeBond_diff_singleton_subset_coTree G T e hb₁),
        mem_edgeFinset.mpr (treeBond_diff_singleton_subset_coTree G T e hb₂), hne⟩,
      cyclesIntersect_of_mem_treeBond_diff hT hb₁ hb₂ hne⟩
  have hdisj : (T.edgeFinset : Set (Sym2 V)).PairwiseDisjoint (fun e ↦ (C e).offDiag) :=
    fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun ⟨f₁, _⟩ hp₁ hp₂ ↦
      Finset.disjoint_left.mp (pairwiseDisjoint_erase_toFinset_bBar hb he₁ he₂ hne)
        (Finset.mem_offDiag.mp hp₁).1 (Finset.mem_offDiag.mp hp₂).1
  have hcard : 2 * ∑ e ∈ T.edgeFinset, ((bBar e).ncard - 1).choose 2 ≤
      2 * treeCycleIntersections G T := by
    rw [two_mul_treeCycleIntersections_eq_card_offDiag, Finset.mul_sum]
    have hsum_eq : ∑ e ∈ T.edgeFinset, 2 * ((bBar e).ncard - 1).choose 2 =
        ∑ e ∈ T.edgeFinset, (C e).offDiag.card := Finset.sum_congr rfl fun e he ↦ by
      rw [card_offDiag_eq_two_mul_choose (C e),
        card_erase_toFinset_bBar hb hTG hT (mem_edgeFinset.mp he)]
    rw [hsum_eq, ← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub
  omega

/-- For an MSTCI solution `T` of a finite graph `G` and any non-redundant bond family `bBar`,
`∑ e ∈ T.edgeFinset, ((bBar e).ncard - 1).choose 2 ≤ mstciNumber G`. -/
theorem sum_choose_le_mstciNumber_of_isNonRedundantBondFamily [Finite V] {G T : SimpleGraph V}
    [Fintype T.edgeSet] {bBar : Sym2 V → Set (Sym2 V)} (hSol : IsMSTCISolution G T)
    (hb : IsNonRedundantBondFamily G T bBar) :
    ∑ e ∈ T.edgeFinset, ((bBar e).ncard - 1).choose 2 ≤ mstciNumber G :=
  (sum_choose_le_treeCycleIntersections_of_isNonRedundantBondFamily hSol.1 hSol.2.1 hb).trans_eq
    hSol.treeCycleIntersections_eq_mstciNumber

/-- **Cyclomatic Sum Identity for Non-Redundant Bond Families**: on a finite vertex set, for any
spanning tree `T ≤ G` and non-redundant bond family `bBar`,
`∑ e ∈ T.edgeFinset, ((bBar e).ncard - 1) = G.cyclomaticNumber`. -/
theorem sum_ncard_sub_one_eq_cyclomaticNumber_of_isNonRedundantBondFamily [Fintype V]
    {G T : SimpleGraph V} [Fintype G.edgeSet] [Fintype T.edgeSet]
    {bBar : Sym2 V → Set (Sym2 V)} (hTG : T ≤ G) (hT : T.IsTree)
    (hb : IsNonRedundantBondFamily G T bBar) :
    ∑ e ∈ T.edgeFinset, ((bBar e).ncard - 1) = G.cyclomaticNumber := by
  classical
  let C : Sym2 V → Finset (Sym2 V) := fun e ↦ ((Set.toFinite (bBar e)).toFinset).erase e
  have hbiU : T.edgeFinset.biUnion C = (G.coTree T).edgeFinset := by
    ext f; simp only [C, Finset.mem_biUnion, mem_edgeFinset, Finset.mem_erase,
      Set.Finite.mem_toFinset]
    refine ⟨fun ⟨e, heT, hne, hfB⟩ ↦ hb.diff_singleton_subset_coTree heT ⟨hfB, hne⟩, fun hfc ↦ ?_⟩
    obtain ⟨hfG, hfT⟩ := (edgeSet_coTree G T ▸ hfc); obtain ⟨e, ⟨heT, hfB⟩, -⟩ := hb.2 f hfG
    exact ⟨e, heT, fun hfe ↦ hfT (hfe ▸ heT), hfB⟩
  have hsum : ∑ e ∈ T.edgeFinset, ((bBar e).ncard - 1) = (G.coTree T).edgeFinset.card := by
    rw [← hbiU, Finset.card_biUnion (pairwiseDisjoint_erase_toFinset_bBar hb)]
    exact Finset.sum_congr rfl fun e he ↦
      (card_erase_toFinset_bBar hb hTG hT (mem_edgeFinset.mp he)).symm
  have h1 := (hT.connected.mono hTG).cyclomaticNumber_add_card_verts
  have h2 := card_edgeFinset_coTree_add_card_verts hTG hT
  omega

end FiniteBondsAndNonRedundant

/-! ### 4. Concrete Non-Vacuity and Benchmark Witnesses -/
section Witnesses

/-- The complete graph on `Fin 3` ($K_3$) has MSTCI number `0`. -/
theorem mstciNumber_top_fin_three : mstciNumber (⊤ : SimpleGraph (Fin 3)) = 0 := by
  let T₃ : SimpleGraph (Fin 3) :=
    fromEdgeSet (({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))
  have hT₃ : T₃.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨connected_of_exists_adj_lt (0 : Fin 3) fun v hv ↦ ?_,
      ?_⟩
    · fin_cases v
      exacts [absurd rfl hv, ⟨0, by decide, by simp [T₃, fromEdgeSet_adj]⟩,
        ⟨1, by decide, by simp [T₃, fromEdgeSet_adj]⟩]
    · have hdj : Disjoint
          (({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) Sym2.diagSet := by
        rw [Set.disjoint_left]; rintro e he; fin_cases e <;> simp_all
      rw [Nat.card_coe_set_eq, edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj, Set.ncard_coe_finset,
        Nat.card_eq_fintype_card]; decide
  have hsub : (((⊤ : SimpleGraph (Fin 3)).coTree T₃).edgeSet).Subsingleton := by
    have hmem : ∀ e ∈ ((⊤ : SimpleGraph (Fin 3)).coTree T₃).edgeSet, e = s(0, 2) := by
      intro e; refine Sym2.inductionOn e fun u v he ↦ ?_
      obtain ⟨_, _⟩ :=
        (coTree_adj ⊤ T₃ u v).mp (((⊤ : SimpleGraph (Fin 3)).coTree T₃).mem_edgeSet.mp he)
      fin_cases u <;> fin_cases v <;> simp_all [T₃, fromEdgeSet_adj]
    exact fun e₁ he₁ e₂ he₂ ↦ (hmem e₁ he₁).trans (hmem e₂ he₂).symm
  exact Nat.eq_zero_of_le_zero ((mstciNumber_le_treeCycleIntersections le_top hT₃).trans_eq
    (treeCycleIntersections_eq_zero_of_coTree_subsingleton hsub))

/-- `pawGraph` has `0` cycle intersections relative to `pawSpanningTree`. -/
theorem treeCycleIntersections_pawGraph_pawSpanningTree :
    treeCycleIntersections pawGraph pawSpanningTree = 0 := by
  refine treeCycleIntersections_eq_zero_of_coTree_subsingleton ?_
  rw [← coe_edgeFinset, edgeFinset_pawGraph_coTree, Finset.coe_singleton]
  exact Set.subsingleton_singleton

/-- The $4$-vertex paw graph (`SimpleGraph.pawGraph`) has MSTCI number `0`. -/
theorem mstciNumber_pawGraph : mstciNumber pawGraph = 0 :=
  Nat.eq_zero_of_le_zero ((mstciNumber_le_treeCycleIntersections pawSpanningTree_le_pawGraph
    isTree_pawSpanningTree).trans_eq treeCycleIntersections_pawGraph_pawSpanningTree)

/-- Every spanning tree `T` of the complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) has exactly `3`
pairwise fundamental-cycle intersections. -/
theorem treeCycleIntersections_top_fin_four {T : SimpleGraph (Fin 4)} (hT : T.IsTree) :
    treeCycleIntersections (⊤ : SimpleGraph (Fin 4)) T = 3 := by
  classical
  have hcardT : T.edgeFinset.card = 3 := by
    have h := hT.card_edgeFinset; rw [Fintype.card_fin] at h; omega
  have hcardTop : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
  have hcardCo : (((⊤ : SimpleGraph (Fin 4)).coTree T).edgeFinset).card = 3 := by
    have h := card_edgeFinset_coTree_add_card_verts (le_top : T ≤ ⊤) hT
    rw [Fintype.card_fin, hcardTop] at h; omega
  have hall : ∀ p ∈ (((⊤ : SimpleGraph (Fin 4)).coTree T).edgeFinset).offDiag,
      CyclesIntersect T p.1 p.2 := by
    rintro ⟨c₁, c₂⟩ hp
    obtain ⟨hc₁, hc₂, hne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨a₁, ha₁, b₁, hb₁, hne₁, hf₁a, hf₁b⟩ :=
      exists_two_treeBonds_of_mem_coTree (G := ⊤) hT (mem_edgeFinset.mp hc₁)
    obtain ⟨a₂, ha₂, b₂, hb₂, hne₂, hf₂a, hf₂b⟩ :=
      exists_two_treeBonds_of_mem_coTree (G := ⊤) hT (mem_edgeFinset.mp hc₂)
    have hpair_sub : ∀ {x y : Sym2 (Fin 4)}, x ∈ T.edgeSet → y ∈ T.edgeSet →
        ({x, y} : Finset (Sym2 (Fin 4))) ⊆ T.edgeFinset := fun hx hy z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      exacts [mem_edgeFinset.mpr hx, mem_edgeFinset.mpr ((Finset.mem_singleton.mp hz) ▸ hy)]
    have hnot_disj : ¬Disjoint ({a₁, b₁} : Finset _) ({a₂, b₂} : Finset _) := fun hdisj ↦ by
      have hle := Finset.card_le_card (Finset.union_subset (hpair_sub ha₁ hb₁) (hpair_sub ha₂ hb₂))
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne₁, Finset.card_pair hne₂,
        hcardT] at hle; omega
    obtain ⟨e, heS₁, heS₂⟩ := Finset.not_disjoint_iff.mp hnot_disj
    have heT : e ∈ T.edgeSet := mem_edgeFinset.mp (hpair_sub ha₁ hb₁ heS₁)
    have hbond_mem : ∀ {c x y : Sym2 (Fin 4)}, c ∈ treeBond (⊤ : SimpleGraph (Fin 4)) T x →
        c ∈ treeBond (⊤ : SimpleGraph (Fin 4)) T y → e ∈ ({x, y} : Finset _) →
        c ∈ treeBond (⊤ : SimpleGraph (Fin 4)) T e := fun hx hy he_in ↦ by
      rcases Finset.mem_insert.mp he_in with rfl | h
      exacts [hx, (Finset.mem_singleton.mp h) ▸ hy]
    exact cyclesIntersect_of_mem_treeBond_diff hT
      ⟨hbond_mem hf₁a hf₁b heS₁, fun h ↦ (edgeSet_coTree ⊤ T ▸ mem_edgeFinset.mp hc₁).2 (h ▸ heT)⟩
      ⟨hbond_mem hf₂a hf₂b heS₂, fun h ↦ (edgeSet_coTree ⊤ T ▸ mem_edgeFinset.mp hc₂).2 (h ▸ heT)⟩
      hne
  have h2 := two_mul_treeCycleIntersections_eq_card_offDiag
    (G := (⊤ : SimpleGraph (Fin 4))) (T := T)
  rw [@Finset.filter_true_of_mem _ _ (Classical.decPred _) _ hall,
    Finset.offDiag_card, hcardCo] at h2; omega

/-- The complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) has MSTCI number `3`. -/
theorem mstciNumber_top_fin_four : mstciNumber (⊤ : SimpleGraph (Fin 4)) = 3 := by
  obtain ⟨T, hSol⟩ := Connected.exists_isMSTCISolution (connected_top (V := Fin 4))
  rw [← hSol.treeCycleIntersections_eq_mstciNumber, treeCycleIntersections_top_fin_four hSol.2.1]

/-- Lower-bound corollary `3 ≤ mstciNumber (⊤ : SimpleGraph (Fin 4))`. -/
theorem three_le_mstciNumber_top_fin_four : 3 ≤ mstciNumber (⊤ : SimpleGraph (Fin 4)) :=
  mstciNumber_top_fin_four.ge

end Witnesses

end PaperLib.SimpleGraph

end
