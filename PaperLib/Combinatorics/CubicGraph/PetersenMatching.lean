/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Eulerian
public import PaperLib.Combinatorics.GraphFactor.Multigraph
public import PaperLib.Combinatorics.GraphFactor.TwoFactorDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import TauCeti.Combinatorics.Graph.Connectivity.Block
public import TauCeti.Combinatorics.Graph.Matching.Basic
public import TauCeti.Combinatorics.Graph.Regular

import PaperLib.Combinatorics.SimpleGraph.IrregularSubgraph.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Whitney

/-!
# Petersen's Perfect-Matching Theorem, Schönberger's Refinement, and End-Block `2`-Factors

This module develops Tutte's perfect-matching criterion on loopless multigraphs, proves the
Schönberger--Petersen edge-deletion and bounded-bridge perfect-matching theorems on finite cubic
loopless multigraphs, develops complement duality between perfect matchings and multigraph
`2`-factors (`Graph.IsTwoFactor` from
`PaperLib.Combinatorics.GraphFactor.TwoFactorDecomposition`), introduces end-blocks
(`Graph.IsEndBlock`), proves that every end-block of a finite cubic loopless multigraph admits a
`2`-factor via the bridgeless `(2, 3)`-degree doubling reduction, and constructs Sylvester's
10-vertex 3-bridge cubic multigraph (`Graph.sylvesterTenGraph`) certifying sharpness of the
two-bridge bound.

## Main declarations

* `Graph.IsRegularOfDegree.finite_edgeSet`,
  `Graph.IsRegularOfDegree.mul_ncard_vertexSet_eq_two_mul_ncard_edgeSet`: edge finiteness and the
  regular handshaking identity `k * V(G).ncard = 2 * E(G).ncard` (hence even vertex count for odd
  `k`).
* `Graph.exists_isPerfectMatching_iff_toSimpleGraph`,
  `Graph.exists_isPerfectMatching_iff_forall_not_isTutteViolator`: multigraph transfer of perfect
  matchings to `G.toSimpleGraph` and the multigraph Tutte criterion.
* `Graph.exists_isPerfectMatching_deleteEdges_pair`,
  `Graph.exists_isPerfectMatching_of_ncard_bridgeSet_le_two`,
  `Graph.exists_isPerfectMatching_of_bridgeless`: Schönberger's two-edge-deletion refinement and
  Petersen's perfect-matching theorem for cubic loopless multigraphs with at most two bridges.
* `Graph.isTwoFactor_iff_isKFactor`, `Graph.IsTwoFactor.isEven`,
  `Graph.IsPerfectMatching.isTwoFactor_deleteEdges`,
  `Graph.IsTwoFactor.isPerfectMatching_sdiff`: multigraph `2`-factor API (linked to
  `Graph.IsKFactor 2`) and cubic complement duality.
* `Graph.odd_ncard_vertexSet_of_deg_two_three`,
  `Graph.exists_isTwoFactor_of_bridgeless_deg_two_three`: odd vertex count and `2`-factor existence
  for finite bridgeless loopless multigraphs with one vertex of degree `2` and all remaining
  vertices of degree `3`.
* `Graph.IsEndBlock`, `Graph.IsEndBlock.exists_isTwoFactor`: end-blocks of multigraphs, their
  cutless and single-bridge structural characterizations on cubic loopless multigraphs, and
  existence of induced end-block `2`-factors.
* `Graph.sylvesterTenGraph`, `Graph.not_exists_isPerfectMatching_sylvesterTenGraph`: the 10-vertex
  3-bridge cubic multigraph without a perfect matching.
-/

public section

open Set
open scoped Graph Sym2

universe u v

namespace Graph

/-! ### Multigraph Tutte Criterion and Regular Parity -/

section MultigraphTutte

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A regular multigraph on finitely many actual vertices has finitely many actual edges. -/
theorem IsRegularOfDegree.finite_edgeSet [Finite V(G)] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) : E(G).Finite := by
  have hinc : ∀ x : V(G), (G.incidenceSet x.1).Finite := fun x ↦
    Set.encard_lt_top_iff.mp (by
      rw [isRegularOfDegree_def.mp hreg x.1 x.2]; exact ENat.natCast_lt_top k)
  refine (Set.finite_iUnion hinc).subset fun e he ↦ ?_
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  exact Set.mem_iUnion.mpr ⟨⟨x, hxy.left_mem⟩, hxy.inc_left⟩

/-- Handshaking identity for finite loopless `k`-regular multigraphs:
`k * V(G).ncard = 2 * E(G).ncard`. -/
theorem IsRegularOfDegree.mul_ncard_vertexSet_eq_two_mul_ncard_edgeSet
    [Finite V(G)] [G.Loopless] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    k * V(G).ncard = 2 * E(G).ncard := by
  classical
  have : Finite E(G) := hreg.finite_edgeSet.to_subtype
  cases nonempty_fintype V(G)
  have hconst : ∑ x : V(G), G.degree x.1 = k * V(G).ncard := by
    rw [Finset.sum_congr rfl fun x _ ↦
        PaperLib.Graph.IsRegularOfDegree.degree_eq hreg x.2,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Set.fintypeCard_eq_ncard, mul_comm]
  exact hconst.symm.trans G.sum_degree_eq_two_mul_ncard_edgeSet

/-- Every finite loopless `k`-regular multigraph of odd degree `k` has an even number of actual
vertices. -/
theorem IsRegularOfDegree.even_ncard_vertexSet_of_odd [Finite V(G)] [G.Loopless] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : Odd k) : Even V(G).ncard := by
  have hmul := hreg.mul_ncard_vertexSet_eq_two_mul_ncard_edgeSet
  exact (Nat.even_mul.mp ⟨E(G).ncard, by omega⟩).resolve_left (Nat.not_even_iff_odd.mpr hk)

/-- Every finite loopless cubic (`3`-regular) multigraph has an even number of actual vertices. -/
theorem IsRegularOfDegree.even_ncard_vertexSet_of_three [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) : Even V(G).ncard :=
  hcub.even_ncard_vertexSet_of_odd (by decide)

/-- Every multigraph on finitely many actual vertices admitting a perfect matching has an even
number of actual vertices. -/
theorem IsPerfectMatching.even_ncard_vertexSet [Finite V(G)] {M : Set E(G)}
    (hM : G.IsPerfectMatching M) : Even V(G).ncard := by
  obtain ⟨hMm, -⟩ := isPerfectMatching_def.mp hM
  have hspan : G.matchingSubgraph M ≤s G :=
    (hMm.isPerfectMatching_iff_matchingSubgraph_spanning).mp hM
  have : (G.matchingSubgraph M).Loopless := hMm.matchingSubgraph_loopless
  have : Finite V(G.matchingSubgraph M) := by rwa [hspan.vertexSet_eq]
  have hreg : (G.matchingSubgraph M).IsRegularOfDegree 1 :=
    isRegularOfDegree_def.mpr fun x hx ↦ by
      obtain ⟨e, he, huniq⟩ := hMm.matchingSubgraph_existsUnique_inc hx
      have hset : (G.matchingSubgraph M).incidenceSet x = {e} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨he, huniq⟩
      simp [hset]
  exact hspan.vertexSet_eq ▸ hreg.even_ncard_vertexSet_of_odd odd_one

/-- On a loopless multigraph, perfect matchings of `G` exist if and only if perfect matchings of
its underlying simple graph `G.toSimpleGraph` exist. -/
theorem exists_isPerfectMatching_iff_toSimpleGraph [G.Loopless] :
    (∃ M : Set E(G), G.IsPerfectMatching M) ↔
      ∃ M : G.toSimpleGraph.Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨{
      verts := Set.univ
      Adj := fun u v ↦ ∃ e ∈ M, G.IsLink e.1 u.1 v.1
      adj_sub := fun ⟨e, _, he⟩ ↦ ⟨fun h ↦ he.ne (congrArg Subtype.val h), e.1, he⟩
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ ⟨e, heM, he⟩ ↦ ⟨e, heM, he.symm⟩⟩ }, ?_, fun u ↦ Set.mem_univ u⟩
    intro u _
    obtain ⟨e, ⟨heM, y, hey⟩, he_uniq⟩ := hM.existsUnique_inc u
    refine ⟨⟨y, hey.right_mem⟩, ⟨e, heM, hey⟩, fun ⟨z, hz⟩ ⟨f, hfM, hfz⟩ ↦ ?_⟩
    obtain rfl : f = e := he_uniq f ⟨hfM, hfz.inc_left⟩
    exact Subtype.ext (hey.right_unique hfz).symm
  · rintro ⟨M', hMm', hMs'⟩
    have hex : ∀ p : M'.edgeSet, ∃ e : E(G), G.edgeEnds e = p.1 := fun p ↦ by
      have hp_mk : s(p.1.out.1, p.1.out.2) = p.1 := Sym2.mk_fst_out_snd_out p.1
      obtain ⟨_, e, he⟩ := M'.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp (hp_mk ▸ p.2))
      exact ⟨⟨e, he.edge_mem⟩,
        ((G.edgeEnds_eq_iff_isLink ⟨e, he.edge_mem⟩ _ _).mpr he).trans hp_mk⟩
    choose f hf using hex
    have htoEdge : ∀ (p : M'.edgeSet) (vx : V(G)), vx ∈ p.1 →
        hMm'.toEdge ⟨vx, hMs' vx⟩ = p := by
      rintro ⟨q, hq⟩ vx hvx
      induction q using Sym2.ind with | _ a b => ?_
      have hab : M'.Adj a b := SimpleGraph.Subgraph.mem_edgeSet.mp hq
      rcases Sym2.mem_iff.mp hvx with rfl | rfl
      · exact hMm'.toEdge_eq_of_adj hab
      · exact (hMm'.toEdge_eq_of_adj hab.symm).trans (Subtype.ext Sym2.eq_swap)
    refine ⟨Set.range f, isPerfectMatching_def.mpr ⟨isMatching_def.mpr
      ⟨fun e _ x ↦ G.not_isLoopAt e.1 x, ?_⟩, ?_⟩⟩
    · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne x ⟨hx₁, hx₂⟩
      let vx : V(G) := ⟨x, hx₁.vertex_mem⟩
      have hm₁ : vx ∈ p₁.1 := hf p₁ ▸ (G.mem_edgeEnds_iff (f p₁) vx).mpr hx₁
      have hm₂ : vx ∈ p₂.1 := hf p₂ ▸ (G.mem_edgeEnds_iff (f p₂) vx).mpr hx₂
      exact hne (congrArg f ((htoEdge p₁ vx hm₁).symm.trans (htoEdge p₂ vx hm₂)))
    · intro x
      let p := hMm'.toEdge ⟨x, hMs' x⟩
      exact ⟨f p, ⟨p, rfl⟩, (G.mem_edgeEnds_iff (f p) x).mp
        (by rw [hf p]; exact hMm'.mem_coe_toEdge (hMs' x))⟩

/-- **Multigraph Tutte Criterion**: a loopless multigraph on finitely many actual vertices has a
perfect matching if and only if its underlying simple graph admits no Tutte violator. -/
theorem exists_isPerfectMatching_iff_forall_not_isTutteViolator [Finite V(G)] [G.Loopless] :
    (∃ M : Set E(G), G.IsPerfectMatching M) ↔
      ∀ S : Set V(G), ¬ G.toSimpleGraph.IsTutteViolator S :=
  G.exists_isPerfectMatching_iff_toSimpleGraph.trans G.toSimpleGraph.tutte

end MultigraphTutte

/-! ### Schönberger--Petersen Perfect-Matching Theorems -/

section PetersenSchonberger

variable {α : Type u} {β : Type v} {G : Graph α β}

private abbrev TutteDelComp (G : Graph α β) (F : Set β) (S : Set V(G.deleteEdges F)) :=
  ((⊤ : (G.deleteEdges F).toSimpleGraph.Subgraph).deleteVerts S).coe.ConnectedComponent

private def tutteCompSet (G : Graph α β) (F : Set β) (S : Set V(G.deleteEdges F))
    (K : TutteDelComp G F S) : Set α :=
  (fun u ↦ u.1.1) '' K.supp

private lemma tutteCompSet_inj (G : Graph α β) (F : Set β) (S : Set V(G.deleteEdges F)) :
    Function.Injective
      (fun u : ((⊤ : (G.deleteEdges F).toSimpleGraph.Subgraph).deleteVerts S).verts ↦ u.1.1) :=
  Subtype.val_injective.comp Subtype.val_injective

private lemma tutteCompSet_subset (G : Graph α β) (F : Set β) (S : Set V(G.deleteEdges F))
    (K : TutteDelComp G F S) : tutteCompSet G F S K ⊆ V(G) \ Subtype.val '' S := by
  rintro _ ⟨u, -, rfl⟩
  exact ⟨u.1.2, fun ⟨s, hs, hsu⟩ ↦ u.2.2 (Subtype.ext hsu ▸ hs)⟩

private lemma ncard_tutteCompSet (G : Graph α β) (F : Set β) (S : Set V(G.deleteEdges F))
    (K : TutteDelComp G F S) : (tutteCompSet G F S K).ncard = K.supp.ncard :=
  Set.ncard_image_of_injective K.supp (tutteCompSet_inj G F S)

private lemma pairwise_disjoint_tutteCompSet (G : Graph α β) (F : Set β)
    (S : Set V(G.deleteEdges F)) :
    Pairwise fun K₁ K₂ : TutteDelComp G F S ↦
      Disjoint (tutteCompSet G F S K₁) (tutteCompSet G F S K₂) := fun _ _ hne ↦
  Set.disjoint_image_of_injective (tutteCompSet_inj G F S)
    (SimpleGraph.pairwise_disjoint_supp_connectedComponent _ hne)

private lemma odd_ncard_edgeCut_tutteCompSet [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) (F : Set β) (S : Set V(G.deleteEdges F))
    {K : TutteDelComp G F S}
    (hK : K ∈ ((⊤ : (G.deleteEdges F).toSimpleGraph.Subgraph).deleteVerts S).coe.oddComponents) :
    Odd (G.edgeCut (tutteCompSet G F S K)).ncard := by
  have : Finite E(G) := hcub.finite_edgeSet.to_subtype
  have hsub : tutteCompSet G F S K ⊆ V(G) :=
    (tutteCompSet_subset G F S K).trans Set.sdiff_subset
  have hodd_set : {x ∈ tutteCompSet G F S K | Odd (G.degree x)} = tutteCompSet G F S K :=
    Set.sep_eq_self_iff_mem_true.mpr fun _ hx ↦ by
      rw [PaperLib.Graph.IsRegularOfDegree.degree_eq hcub (hsub hx)]; decide
  have hmod := G.ncard_odd_degree_modEq_ncard_edgeCut hsub ((Set.toFinite V(G)).subset hsub)
  rw [hodd_set, ncard_tutteCompSet, Nat.ModEq] at hmod
  exact Nat.odd_iff.mpr (hmod.symm.trans (Nat.odd_iff.mp hK))

private lemma mem_S_of_isLink_tutteCompSet_of_notMem (G : Graph α β) (F : Set β)
    (S : Set V(G.deleteEdges F)) (K : TutteDelComp G F S)
    {e : β} {x y : α} (hxy : G.IsLink e x y) (hx : x ∈ tutteCompSet G F S K)
    (hy : y ∉ tutteCompSet G F S K) (heF : e ∉ F) :
    (⟨y, hxy.right_mem⟩ : V(G.deleteEdges F)) ∈ S := by
  by_contra hyS
  have hxy_ne : x ≠ y := fun h ↦ hy (h ▸ hx)
  rcases hx with ⟨ux, huxK, hux_eq⟩
  dsimp only at hux_eq
  let uy : ((⊤ : (G.deleteEdges F).toSimpleGraph.Subgraph).deleteVerts S).verts :=
    ⟨⟨y, hxy.right_mem⟩, Set.mem_univ _, hyS⟩
  have hlink_ux : G.IsLink e ux.1.1 y := hux_eq.symm ▸ hxy
  have hadj_del : ((⊤ : (G.deleteEdges F).toSimpleGraph.Subgraph).deleteVerts S).Adj ux.1 uy.1 := by
    rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
    exact ⟨Set.mem_univ _, ux.2.2, Set.mem_univ _, hyS,
      fun h ↦ hxy_ne (hux_eq ▸ congrArg Subtype.val h), e,
      (deleteEdges_isLink ..).mpr ⟨hlink_ux, heF⟩⟩
  exact hy ⟨uy, (K.mem_supp_congr_adj (SimpleGraph.Subgraph.Adj.coe hadj_del)).mp huxK, rfl⟩

private lemma pairwise_disjoint_edgeCut_tutteCompSet_sdiff (G : Graph α β) (F : Set β)
    (S : Set V(G.deleteEdges F)) :
    Pairwise fun K₁ K₂ : TutteDelComp G F S ↦
      Disjoint (G.edgeCut (tutteCompSet G F S K₁) \ F)
        (G.edgeCut (tutteCompSet G F S K₂) \ F) := by
  intro K₁ K₂ hne
  rw [Set.disjoint_left]
  rintro e ⟨he₁, heF⟩ ⟨he₂, -⟩
  obtain ⟨x, y, hxy, hx₁, hy₁⟩ := mem_edgeCut_iff.mp he₁
  have hyS := mem_S_of_isLink_tutteCompSet_of_notMem G F S K₁ hxy hx₁ hy₁ heF
  have hx₂ : x ∉ tutteCompSet G F S K₂ :=
    Set.disjoint_left.mp (pairwise_disjoint_tutteCompSet G F S hne) hx₁
  have hy₂ : y ∉ tutteCompSet G F S K₂ := fun hyK₂ ↦
    (tutteCompSet_subset G F S K₂ hyK₂).2 ⟨⟨y, hxy.right_mem⟩, hyS, rfl⟩
  rcases hxy.mem_edgeCut_iff.mp he₂ with ⟨h, -⟩ | ⟨h, -⟩ <;> contradiction

private lemma sum_ncard_edgeCut_tutteCompSet_sdiff_le [Finite V(G)]
    (hcub : G.IsRegularOfDegree 3) (F : Set β) (S : Set V(G.deleteEdges F))
    (Ω : Finset (TutteDelComp G F S)) :
    ∑ K ∈ Ω, (G.edgeCut (tutteCompSet G F S K) \ F).ncard ≤ 3 * S.ncard := by
  classical
  have hEfin : E(G).Finite := hcub.finite_edgeSet
  have : Finite E(G) := hEfin.to_subtype
  have : Finite V(G.deleteEdges F) := by rwa [vertexSet_deleteEdges]
  let S_fin := (Set.toFinite S).toFinset
  have hsum_union : ∑ K ∈ Ω, (G.edgeCut (tutteCompSet G F S K) \ F).ncard =
      (⋃ K ∈ Ω, (G.edgeCut (tutteCompSet G F S K) \ F)).ncard := by
    induction Ω using Finset.induction_on with
    | empty => simp
    | @insert K₀ Ω' hK₀ ih =>
      have hdisj : Disjoint (G.edgeCut (tutteCompSet G F S K₀) \ F)
          (⋃ K ∈ Ω', (G.edgeCut (tutteCompSet G F S K) \ F)) :=
        Set.disjoint_iUnion₂_right.mpr fun K hK ↦
          pairwise_disjoint_edgeCut_tutteCompSet_sdiff G F S (fun h ↦ hK₀ (h ▸ hK))
      rw [Finset.sum_insert hK₀, ih, Finset.set_biUnion_insert, Set.ncard_union_eq hdisj
        (hEfin.subset (Set.sdiff_subset.trans G.edgeCut_subset_edgeSet))
        (Ω'.finite_toSet.biUnion fun _ _ ↦
          hEfin.subset (Set.sdiff_subset.trans G.edgeCut_subset_edgeSet))]
  have hunion_sub : (⋃ K ∈ Ω, (G.edgeCut (tutteCompSet G F S K) \ F)) ⊆
      ⋃ s ∈ S_fin, G.incidenceSet s.1 := by
    rintro e he
    obtain ⟨K, -, he_cut, heF⟩ := Set.mem_iUnion₂.mp he
    obtain ⟨x, y, hxy, hx, hy⟩ := mem_edgeCut_iff.mp he_cut
    exact Set.mem_iUnion₂.mpr ⟨⟨y, hxy.right_mem⟩, (Set.Finite.mem_toFinset _).mpr
      (mem_S_of_isLink_tutteCompSet_of_notMem G F S K hxy hx hy heF), hxy.symm.inc_left⟩
  have hbiUnion_le : (⋃ s ∈ S_fin, G.incidenceSet s.1).ncard ≤ 3 * S.ncard := by
    have hle : (⋃ s ∈ S_fin, G.incidenceSet s.1).ncard ≤
        ∑ s ∈ S_fin, (G.incidenceSet s.1).ncard := by
      induction S_fin using Finset.induction_on with
      | empty => simp
      | @insert s₀ T hs₀ ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hs₀]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    have h1 : ∀ s ∈ S_fin, (G.incidenceSet s.1).ncard = 3 := fun s _ ↦
      G.incidenceCount_def s.1 ▸ hcub.incidenceCount_eq s.2
    refine hle.trans_eq ?_
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hsum_union]
  exact (Set.ncard_le_ncard hunion_sub
    (S_fin.finite_toSet.biUnion fun s _ ↦ G.finite_incidenceSet s.1)).trans hbiUnion_le

private lemma ncard_mem_edgeCut_tutteCompSet_le_two (G : Graph α β) (F : Set β)
    (S : Set V(G.deleteEdges F)) (Ω : Finset (TutteDelComp G F S)) (e : β) :
    {K ∈ (Ω : Set _) | e ∈ G.edgeCut (tutteCompSet G F S K)}.ncard ≤ 2 := by
  by_cases he : e ∈ E(G)
  · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    have hsub : {K ∈ (Ω : Set _) | e ∈ G.edgeCut (tutteCompSet G F S K)} ⊆
        {K | x ∈ tutteCompSet G F S K} ∪ {K | y ∈ tutteCompSet G F S K} := fun K ⟨_, heK⟩ ↦ by
      rcases hxy.mem_edgeCut_iff.mp heK with ⟨hx, -⟩ | ⟨hy, -⟩
      · exact .inl hx
      · exact .inr hy
    have hss (z : α) : {K | z ∈ tutteCompSet G F S K}.Subsingleton := fun _ h₁ _ h₂ ↦
      by_contra fun hne ↦ Set.disjoint_left.mp (pairwise_disjoint_tutteCompSet G F S hne) h₁ h₂
    have hle1 (z : α) : {K | z ∈ tutteCompSet G F S K}.ncard ≤ 1 := by
      rcases (hss z).eq_empty_or_singleton with h | ⟨a, h⟩ <;> simp [h]
    exact (Set.ncard_le_ncard hsub ((hss x).finite.union (hss y).finite)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add (hle1 x) (hle1 y)))
  · have hemp : {K ∈ (Ω : Set _) | e ∈ G.edgeCut (tutteCompSet G F S K)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, heK⟩ ↦ he (G.edgeCut_subset_edgeSet heK)
    rw [hemp, Set.ncard_empty]
    decide

private lemma not_isTutteViolator_of_three_mul_le [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) (F : Set β) (S : Set V(G.deleteEdges F))
    (Ω : Finset (TutteDelComp G F S))
    (hq : Ω.card =
      ((⊤ : (G.deleteEdges F).toSimpleGraph.Subgraph).deleteVerts S).coe.oddComponents.ncard)
    (h3q : 3 * Ω.card ≤ (∑ K ∈ Ω, (G.edgeCut (tutteCompSet G F S K) \ F).ncard) + 4) :
    ¬ (G.deleteEdges F).toSimpleGraph.IsTutteViolator S := by
  have : Finite V(G.deleteEdges F) := by rwa [vertexSet_deleteEdges]
  have hodd_coe := SimpleGraph.odd_ncard_oddComponents
    ((⊤ : (G.deleteEdges F).toSimpleGraph.Subgraph).deleteVerts S).coe
  have hcard : Nat.card ↑((⊤ : (G.deleteEdges F).toSimpleGraph.Subgraph).deleteVerts S).verts =
      (Set.univ \ S).ncard := by
    rw [Nat.card_coe_set_eq, SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
  rw [← hq, hcard, Nat.odd_iff, Nat.odd_iff] at hodd_coe
  have hpart : (Set.univ \ S).ncard + S.ncard = V(G).ncard := by
    rw [Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ S) Set.finite_univ,
      Set.ncard_univ, ← Nat.card_coe_set_eq, vertexSet_deleteEdges]
  obtain ⟨m, hm⟩ := hcub.even_ncard_vertexSet_of_three
  have hsdiff := sum_ncard_edgeCut_tutteCompSet_sdiff_le hcub F S Ω
  rw [SimpleGraph.IsTutteViolator, ← hq]
  omega

/-- **Schönberger's Refinement of Petersen's Theorem**: deleting any two edge identities from a
finite bridgeless cubic loopless multigraph leaves a spanning subgraph with a perfect matching. -/
theorem exists_isPerfectMatching_deleteEdges_pair [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) (hbr : ∀ e, ¬ G.IsBridge e) (e₁ e₂ : β) :
    ∃ M, (G.deleteEdges {e₁, e₂}).IsPerfectMatching M := by
  classical
  have : Finite V(G.deleteEdges {e₁, e₂}) := by rwa [vertexSet_deleteEdges]
  have : (G.deleteEdges {e₁, e₂}).Loopless := Loopless.anti deleteEdges_le
  have hEfin : E(G).Finite := hcub.finite_edgeSet
  rw [(G.deleteEdges {e₁, e₂}).exists_isPerfectMatching_iff_forall_not_isTutteViolator]
  intro S
  let oddSet :=
    ((⊤ : (G.deleteEdges {e₁, e₂}).toSimpleGraph.Subgraph).deleteVerts S).coe.oddComponents
  let Ω : Finset (TutteDelComp G {e₁, e₂} S) := (Set.toFinite oddSet).toFinset
  have hq : Ω.card = oddSet.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  refine not_isTutteViolator_of_three_mul_le hcub {e₁, e₂} S Ω hq ?_
  have hcut_ge_three : ∀ K ∈ Ω, 3 ≤ (G.edgeCut (tutteCompSet G {e₁, e₂} S K)).ncard := by
    intro K hK
    obtain ⟨m, hm⟩ :=
      odd_ncard_edgeCut_tutteCompSet hcub {e₁, e₂} S ((Set.Finite.mem_toFinset _).mp hK)
    have hne1 : (G.edgeCut (tutteCompSet G {e₁, e₂} S K)).ncard ≠ 1 := fun h1 ↦ by
      obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h1
      exact hbr e (isEdgeCut_iff.mpr ⟨tutteCompSet G {e₁, e₂} S K, he⟩)
    omega
  have hsum_cut : 3 * Ω.card ≤ ∑ K ∈ Ω, (G.edgeCut (tutteCompSet G {e₁, e₂} S K)).ncard := by
    simpa [mul_comm] using Finset.sum_le_sum hcut_ge_three
  have hsplit : ∑ K ∈ Ω, (G.edgeCut (tutteCompSet G {e₁, e₂} S K)).ncard =
      ∑ K ∈ Ω, (G.edgeCut (tutteCompSet G {e₁, e₂} S K) \ {e₁, e₂}).ncard +
        ∑ K ∈ Ω, (G.edgeCut (tutteCompSet G {e₁, e₂} S K) ∩ {e₁, e₂}).ncard := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [add_comm]
    exact (Set.ncard_inter_add_ncard_sdiff_eq_ncard _ {e₁, e₂}
      (hEfin.subset G.edgeCut_subset_edgeSet)).symm
  have hsum_F : ∑ K ∈ Ω, (G.edgeCut (tutteCompSet G {e₁, e₂} S K) ∩ {e₁, e₂}).ncard ≤ 4 := by
    have hle_ind : ∀ K ∈ Ω, (G.edgeCut (tutteCompSet G {e₁, e₂} S K) ∩ {e₁, e₂}).ncard ≤
        (if e₁ ∈ G.edgeCut (tutteCompSet G {e₁, e₂} S K) then 1 else 0) +
          (if e₂ ∈ G.edgeCut (tutteCompSet G {e₁, e₂} S K) then 1 else 0) := fun K _ ↦ by
      have hsub : G.edgeCut (tutteCompSet G {e₁, e₂} S K) ∩ {e₁, e₂} =
          (G.edgeCut (tutteCompSet G {e₁, e₂} S K) ∩ {e₁}) ∪
            (G.edgeCut (tutteCompSet G {e₁, e₂} S K) ∩ {e₂}) := by ext; simp [and_or_left]
      rw [hsub]
      refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · by_cases h1 : e₁ ∈ G.edgeCut (tutteCompSet G {e₁, e₂} S K)
        · simp [h1]
        · simp [Set.inter_singleton_eq_empty.mpr h1, h1]
      · by_cases h2 : e₂ ∈ G.edgeCut (tutteCompSet G {e₁, e₂} S K)
        · simp [h2]
        · simp [Set.inter_singleton_eq_empty.mpr h2, h2]
    have hcard_if (e : β) :
        (∑ K ∈ Ω, if e ∈ G.edgeCut (tutteCompSet G {e₁, e₂} S K) then 1 else 0) ≤ 2 := by
      rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
      have hset : ((Ω.filter fun K ↦ e ∈ G.edgeCut (tutteCompSet G {e₁, e₂} S K)) : Set _) =
          {K ∈ (Ω : Set _) | e ∈ G.edgeCut (tutteCompSet G {e₁, e₂} S K)} := by ext; simp
      exact hset ▸ ncard_mem_edgeCut_tutteCompSet_le_two G {e₁, e₂} S Ω e
    exact (Finset.sum_le_sum hle_ind).trans
      (Finset.sum_add_distrib.trans_le (Nat.add_le_add (hcard_if e₁) (hcard_if e₂)))
  exact hsum_cut.trans (hsplit.trans_le (Nat.add_le_add_left hsum_F _))

/-- **Petersen's Perfect-Matching Theorem (At Most Two Bridges)**: every finite cubic loopless
multigraph with at most two bridges has a perfect matching. -/
theorem exists_isPerfectMatching_of_ncard_bridgeSet_le_two [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) (hbr : G.bridgeSet.ncard ≤ 2) :
    ∃ M, G.IsPerfectMatching M := by
  classical
  rw [← G.deleteEdges_empty (β := β)]
  have : Finite V(G.deleteEdges (∅ : Set β)) := by rwa [vertexSet_deleteEdges]
  have : (G.deleteEdges (∅ : Set β)).Loopless := Loopless.anti deleteEdges_le
  rw [(G.deleteEdges (∅ : Set β)).exists_isPerfectMatching_iff_forall_not_isTutteViolator]
  intro S
  let Ω : Finset (TutteDelComp G ∅ S) := (Set.toFinite
    ((⊤ : (G.deleteEdges (∅ : Set β)).toSimpleGraph.Subgraph).deleteVerts S
      ).coe.oddComponents).toFinset
  have hq : Ω.card =
      ((⊤ : (G.deleteEdges (∅ : Set β)).toSimpleGraph.Subgraph).deleteVerts S
        ).coe.oddComponents.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  refine not_isTutteViolator_of_three_mul_le hcub ∅ S Ω hq ?_
  let Ω₁ := Ω.filter fun K ↦ (G.edgeCut (tutteCompSet G ∅ S K)).ncard = 1
  let Ω₃ := Ω.filter fun K ↦ ¬ (G.edgeCut (tutteCompSet G ∅ S K)).ncard = 1
  have hcard_split : Ω.card = Ω₁.card + Ω₃.card := (Finset.card_filter_add_card_filter_not _).symm
  have hΩ₁_le : Ω₁.card ≤ 2 := by
    have hex_br : ∀ K : Ω₁, ∃ b ∈ G.bridgeSet,
        G.edgeCut (tutteCompSet G ∅ S K.1) = {b} := fun K ↦ by
      obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp (Finset.mem_filter.mp K.2).2
      exact ⟨b, mem_bridgeSet.mpr (isEdgeCut_iff.mpr ⟨tutteCompSet G ∅ S K.1, hb⟩), hb⟩
    choose b hb_mem hb_eq using hex_br
    have hbinj : Function.Injective (fun K : Ω₁ ↦ (⟨b K, hb_mem K⟩ : G.bridgeSet)) :=
      fun K₁ K₂ hbeq ↦ by_contra fun hne ↦ by
        have hdisj :=
          pairwise_disjoint_edgeCut_tutteCompSet_sdiff G ∅ S (Subtype.coe_ne_coe.mpr hne)
        simp only [Set.sdiff_empty, hb_eq K₁, hb_eq K₂, Set.disjoint_singleton] at hdisj
        exact hdisj (congrArg Subtype.val hbeq)
    have : Finite G.bridgeSet := G.finite_bridgeSet.to_subtype
    have hle_card : Ω₁.card ≤ G.bridgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Fintype.card_coe Ω₁, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective _ hbinj
    exact hle_card.trans hbr
  have hΩ₃_ge : ∀ K ∈ Ω₃, 3 ≤ (G.edgeCut (tutteCompSet G ∅ S K)).ncard := fun K hK ↦ by
    obtain ⟨m, hm⟩ := odd_ncard_edgeCut_tutteCompSet hcub ∅ S
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hK).1)
    have hne1 := (Finset.mem_filter.mp hK).2
    omega
  have hsum_split : ∑ K ∈ Ω, (G.edgeCut (tutteCompSet G ∅ S K)).ncard =
      ∑ K ∈ Ω₁, (G.edgeCut (tutteCompSet G ∅ S K)).ncard +
        ∑ K ∈ Ω₃, (G.edgeCut (tutteCompSet G ∅ S K)).ncard :=
    (Finset.sum_filter_add_sum_filter_not Ω _ _).symm
  have hsum₁ : ∑ K ∈ Ω₁, (G.edgeCut (tutteCompSet G ∅ S K)).ncard = Ω₁.card := by
    rw [Finset.sum_congr rfl fun K hK ↦ (Finset.mem_filter.mp hK).2, Finset.sum_const,
      smul_eq_mul, mul_one]
  have hsum₃ : 3 * Ω₃.card ≤ ∑ K ∈ Ω₃, (G.edgeCut (tutteCompSet G ∅ S K)).ncard := by
    simpa [mul_comm] using Finset.sum_le_sum hΩ₃_ge
  simp only [Set.sdiff_empty]
  omega

/-- **Petersen's Theorem (Bridgeless Form)**: every finite bridgeless cubic loopless multigraph
has a perfect matching. -/
theorem exists_isPerfectMatching_of_bridgeless [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ M, G.IsPerfectMatching M := by
  refine exists_isPerfectMatching_of_ncard_bridgeSet_le_two hcub ?_
  have hemp : G.bridgeSet = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he ↦ hbr e (mem_bridgeSet.mp he)
  simp [hemp]

end PetersenSchonberger

/-! ### Multigraph `2`-Factors and Bridgeless `(2, 3)`-Degree Reduction -/

section TwoFactors

variable {α : Type u} {β : Type v} {G F : Graph α β}

/-- On a loopless multigraph `G`, `G.IsTwoFactor F` coincides with `G.IsKFactor 2 F`. -/
theorem isTwoFactor_iff_isKFactor [G.Loopless] :
    G.IsTwoFactor F ↔ G.IsKFactor 2 F := by
  rw [isTwoFactor_iff, isKFactor_iff]
  refine and_congr_right fun hspan ↦ ?_
  have : F.Loopless := Loopless.anti hspan.le
  rw [isRegularOfDegree_def, hspan.vertexSet_eq, Subtype.forall]
  simp only [Nat.cast_ofNat, F.eDegree_eq_encard_incidenceSet]

/-- Every `2`-factor of a loopless multigraph is an even multigraph (`Graph.IsEven`). -/
theorem IsTwoFactor.isEven [G.Loopless] (hF : G.IsTwoFactor F) : F.IsEven := by
  obtain ⟨hspan, hreg⟩ := isTwoFactor_iff.mp hF
  have : F.Loopless := Loopless.anti hspan.le
  refine (isEven_def F).mpr fun x hx ↦ ⟨Set.encard_lt_top_iff.mp ?_, ?_⟩
  · rw [isRegularOfDegree_def.mp hreg x hx]; exact ENat.natCast_lt_top 2
  · rw [PaperLib.Graph.IsRegularOfDegree.degree_eq hreg hx]; exact even_two

/-- **Cubic Matching--`2`-Factor Complement Duality (Deleting a Perfect Matching)**: deleting the
edges of a perfect matching from a cubic multigraph yields a `2`-factor. -/
theorem IsPerfectMatching.isTwoFactor_deleteEdges {M : Set E(G)}
    (hM : G.IsPerfectMatching M) (hcub : G.IsRegularOfDegree 3) :
    G.IsTwoFactor (G.deleteEdges (Subtype.val '' M)) := by
  have hfin_G : ∀ x ∈ V(G), (G.incidenceSet x).Finite := fun x hx ↦
    Set.encard_lt_top_iff.mp (by
      rw [isRegularOfDegree_def.mp hcub x hx]; exact ENat.natCast_lt_top 3)
  refine isTwoFactor_iff.mpr ⟨⟨deleteEdges_le, vertexSet_deleteEdges ..⟩,
    (isRegularOfDegree_iff_incidenceCount_eq fun x hx ↦ ?_).mpr fun x hx ↦ ?_⟩
  · rw [vertexSet_deleteEdges] at hx
    exact G.incidenceSet_deleteEdges _ x ▸ (hfin_G x hx).subset Set.sdiff_subset
  · rw [vertexSet_deleteEdges] at hx
    have h1 := hM.incidenceCount_deleteEdges_add_one ⟨x, hx⟩ (hfin_G x hx)
    dsimp only at h1
    have h3 := hcub.incidenceCount_eq hx
    omega

/-- **Cubic Matching--`2`-Factor Complement Duality (Complement of a `2`-Factor)**: on a loopless
cubic multigraph, the edges outside any `2`-factor form a perfect matching. -/
theorem IsTwoFactor.isPerfectMatching_sdiff [G.Loopless]
    (hF : G.IsTwoFactor F) (hcub : G.IsRegularOfDegree 3) :
    G.IsPerfectMatching {e : E(G) | e.1 ∉ E(F)} := by
  obtain ⟨hspan, hreg⟩ := isTwoFactor_iff.mp hF
  have hinc_sdiff : ∀ x : V(G), (G.incidenceSet x.1 \ E(F)).ncard = 1 := fun x ↦ by
    have hxF : x.1 ∈ V(F) := hspan.vertexSet_eq.symm ▸ x.2
    have hfinG : (G.incidenceSet x.1).Finite := Set.encard_lt_top_iff.mp
      (by rw [isRegularOfDegree_def.mp hcub x.1 x.2]; exact ENat.natCast_lt_top 3)
    have hinter_eq : G.incidenceSet x.1 ∩ E(F) = F.incidenceSet x.1 := Set.ext fun e ↦
      ⟨fun ⟨hG, heF⟩ ↦ (hspan.le.inc_congr heF).mpr hG,
        fun hFi ↦ ⟨hFi.mono hspan.le, hFi.edge_mem⟩⟩
    have hadd := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.incidenceSet x.1) E(F) hfinG
    rw [hinter_eq, ← F.incidenceCount_def, hreg.incidenceCount_eq hxF,
      ← G.incidenceCount_def, hcub.incidenceCount_eq x.2] at hadd
    omega
  refine isPerfectMatching_def.mpr ⟨isMatching_def.mpr ⟨fun e _ x ↦ G.not_isLoopAt e.1 x, ?_⟩, ?_⟩
  · intro e he f hf hef x ⟨hex, hfx⟩
    obtain ⟨g, hg⟩ := Set.ncard_eq_one.mp (hinc_sdiff ⟨x, hex.vertex_mem⟩)
    have heg : e.1 = g := Set.mem_singleton_iff.mp (hg ▸ ⟨hex, he⟩)
    have hfg : f.1 = g := Set.mem_singleton_iff.mp (hg ▸ ⟨hfx, hf⟩)
    exact hef (Subtype.ext (heg.trans hfg.symm))
  · intro x
    obtain ⟨g, hg⟩ := Set.ncard_eq_one.mp (hinc_sdiff x)
    have hg_mem : g ∈ G.incidenceSet x.1 \ E(F) := hg ▸ Set.mem_singleton g
    exact ⟨⟨g, G.incidenceSet_subset_edgeSet x.1 hg_mem.1⟩, hg_mem.2, hg_mem.1⟩

/-- Every finite multigraph having one vertex `v₀` of degree `2` and all other actual vertices of
degree `3` has an odd number of actual vertices. -/
theorem odd_ncard_vertexSet_of_deg_two_three [Finite V(G)] [Finite E(G)]
    {v₀ : α} (hv₀ : v₀ ∈ V(G)) (hdeg₀ : G.degree v₀ = 2)
    (hdeg₃ : ∀ v ∈ V(G), v ≠ v₀ → G.degree v = 3) :
    Odd V(G).ncard := by
  classical
  let Vfin := (Set.toFinite V(G)).toFinset
  have hv₀_mem : v₀ ∈ Vfin := (Set.Finite.mem_toFinset _).mpr hv₀
  have hsum := G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  have herase : ∑ x ∈ Vfin.erase v₀, G.degree x = 3 * (V(G).ncard - 1) := by
    have h3 : ∀ x ∈ Vfin.erase v₀, G.degree x = 3 := fun x hx ↦
      hdeg₃ x ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hx))
        (Finset.ne_of_mem_erase hx)
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm,
      Finset.card_erase_of_mem hv₀_mem, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hsplit := (Finset.add_sum_erase Vfin G.degree hv₀_mem).symm
  have hpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr ⟨v₀, hv₀⟩
  rw [hsplit, hdeg₀, herase] at hsum
  exact Nat.odd_iff.mpr (by omega)

/-- Auxiliary doubled multigraph formed from two disjoint copies `(false, ·)` and `(true, ·)` of `G`
joined by a single bridge `none` between `(false, v₀)` and `(true, v₀)`. -/
private def doubleBridgeGraph (G : Graph α β) {v₀ : α} (hv₀ : v₀ ∈ V(G)) :
    Graph (Bool × α) (Option (Bool × β)) where
  vertexSet := Set.univ ×ˢ V(G)
  IsLink e u w := match e with
    | some (b, f) => u.1 = b ∧ w.1 = b ∧ G.IsLink f u.2 w.2
    | none => (u = (false, v₀) ∧ w = (true, v₀)) ∨ (u = (true, v₀) ∧ w = (false, v₀))
  isLink_symm e _ := ⟨fun u w h ↦ by
    cases e with
    | some _ => exact ⟨h.2.1, h.1, h.2.2.symm⟩
    | none =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink e u w u' w' h h' := by
    cases e with
    | some _ =>
      rcases h.2.2.left_eq_or_eq h'.2.2 with h2 | h2
      · exact .inl (Prod.ext (h.1.trans h'.1.symm) h2)
      · exact .inr (Prod.ext (h.1.trans h'.2.1.symm) h2)
    | none =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  left_mem_of_isLink e u w h := by
    cases e with
    | some _ => exact ⟨trivial, h.2.2.left_mem⟩
    | none => rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨trivial, hv₀⟩

private lemma doubleBridgeGraph_loopless [G.Loopless] {v₀ : α} (hv₀ : v₀ ∈ V(G)) :
    (doubleBridgeGraph G hv₀).Loopless where
  not_isLoopAt e u h := by
    cases e with
    | some bf => exact G.not_isLoopAt bf.2 u.2 h.2.2
    | none => rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1.symm.trans h2

private lemma doubleBridgeGraph_inc_some {v₀ : α} (hv₀ : v₀ ∈ V(G)) (b c : Bool) (f : β) (x : α) :
    (doubleBridgeGraph G hv₀).Inc (some (b, f)) (c, x) ↔ c = b ∧ G.Inc f x := by
  constructor
  · rintro ⟨_, h1, -, hl⟩
    exact ⟨h1, _, hl⟩
  · rintro ⟨rfl, y, hl⟩
    exact ⟨(c, y), rfl, rfl, hl⟩

private lemma doubleBridgeGraph_inc_none {v₀ : α} (hv₀ : v₀ ∈ V(G)) (c : Bool) (x : α) :
    (doubleBridgeGraph G hv₀).Inc none (c, x) ↔ x = v₀ := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨_, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> exact (Prod.mk.inj h).2
  · subst hx
    cases c
    · exact ⟨(true, x), .inl ⟨rfl, rfl⟩⟩
    · exact ⟨(false, x), .inr ⟨rfl, rfl⟩⟩

private lemma doubleBridgeGraph_isRegularOfDegree [Finite E(G)] [G.Loopless]
    {v₀ : α} (hv₀ : v₀ ∈ V(G)) (hdeg₀ : G.degree v₀ = 2)
    (hdeg₃ : ∀ v ∈ V(G), v ≠ v₀ → G.degree v = 3) :
    (doubleBridgeGraph G hv₀).IsRegularOfDegree 3 := by
  rw [isRegularOfDegree_def]
  rintro ⟨b, x⟩ ⟨-, hx⟩
  have hinj : Function.Injective (fun f : β ↦ (some (b, f) : Option (Bool × β))) :=
    fun _ _ h ↦ (Prod.mk.inj (Option.some.inj h)).2
  by_cases hxv : x = v₀
  · subst hxv
    have hset : (doubleBridgeGraph G hv₀).incidenceSet (b, x) =
        insert none ((fun f ↦ some (b, f)) '' G.incidenceSet x) := by
      ext e
      cases e with
      | none => simp [mem_incidenceSet, doubleBridgeGraph_inc_none]
      | some cf =>
        rcases cf with ⟨c, f⟩
        simp only [mem_incidenceSet, doubleBridgeGraph_inc_some, Set.mem_insert_iff,
          reduceCtorEq, Set.mem_image, Option.some.injEq, Prod.mk.injEq, false_or]
        exact ⟨fun ⟨hcb, hf⟩ ↦ ⟨f, hf, hcb, rfl⟩,
          fun ⟨_, hf', hbc, hff⟩ ↦ ⟨hbc, hff ▸ hf'⟩⟩
    rw [hset, Set.encard_insert_of_notMem (by simp), hinj.encard_image,
      ← (G.finite_incidenceSet x).cast_ncard_eq, ← G.incidenceCount_def,
      ← G.degree_eq_incidenceCount x, hdeg₀]
    rfl
  · have hset : (doubleBridgeGraph G hv₀).incidenceSet (b, x) =
        (fun f ↦ some (b, f)) '' G.incidenceSet x := by
      ext e
      cases e with
      | none => simp [mem_incidenceSet, doubleBridgeGraph_inc_none, hxv]
      | some cf =>
        rcases cf with ⟨c, f⟩
        simp only [mem_incidenceSet, doubleBridgeGraph_inc_some, Set.mem_image,
          Option.some.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨hcb, hf⟩ ↦ ⟨f, hf, hcb, rfl⟩,
          fun ⟨_, hf', hbc, hff⟩ ↦ ⟨hbc, hff ▸ hf'⟩⟩
    rw [hset, hinj.encard_image, ← (G.finite_incidenceSet x).cast_ncard_eq,
      ← G.incidenceCount_def, ← G.degree_eq_incidenceCount x, hdeg₃ x hx hxv]

private lemma doubleBridgeGraph_bridgeSet_subset {v₀ : α} (hv₀ : v₀ ∈ V(G))
    (hbr : ∀ e, ¬ G.IsBridge e) :
    (doubleBridgeGraph G hv₀).bridgeSet ⊆ {none} := by
  intro e he
  have heB : (doubleBridgeGraph G hv₀).IsBridge e := mem_bridgeSet.mp he
  cases e with
  | none => exact Set.mem_singleton none
  | some bf =>
    rcases bf with ⟨b, f⟩
    obtain ⟨⟨bu, x⟩, ⟨bw, y⟩, huw⟩ :=
      (doubleBridgeGraph G hv₀).exists_isLink_of_mem_edgeSet heB.mem_edgeSet
    obtain ⟨hbu, hbw, hxy⟩ : bu = b ∧ bw = b ∧ G.IsLink f x y := huw
    subst bu bw
    have huw' : (doubleBridgeGraph G hv₀).IsLink (some (b, f)) (b, x) (b, y) := ⟨rfl, rfl, hxy⟩
    have hreachG : (G.deleteEdges {f}).Reachable x y :=
      by_contra fun hnr ↦ hbr f (hxy.isBridge_iff_not_reachable_deleteEdges.mpr hnr)
    obtain ⟨hxG, p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hreachG
    have liftWalk : ∀ {a c : α} (q : G.Walk a c), a ∈ V(G) → (∀ g ∈ q.edges, g ∉ ({f} : Set β)) →
        ((doubleBridgeGraph G hv₀).deleteEdges {some (b, f)}).Reachable (b, a) (b, c) := by
      intro a c q ha hq
      induction q with
      | nil => exact Reachable.refl (by rw [vertexSet_deleteEdges]; exact ⟨trivial, ha⟩)
      | @cons a z c g hlink r ih =>
        have hgf : g ≠ f := fun h ↦ hq g (by simp) (Set.mem_singleton_iff.mpr h)
        have hstep : ((doubleBridgeGraph G hv₀).deleteEdges {some (b, f)}).IsLink
            (some (b, g)) (b, a) (b, z) :=
          (deleteEdges_isLink ..).mpr
            ⟨⟨rfl, rfl, hlink⟩, fun h ↦ hgf (Prod.mk.inj (Option.some.inj h)).2⟩
        exact hstep.reachable.trans (ih hlink.right_mem fun g' hg' ↦
          hq g' ((Walk.edges_cons g hlink r).symm ▸ List.mem_cons_of_mem g hg'))
    exact (heB.not_reachable_deleteEdges huw' (liftWalk p hxG hp)).elim

/-- **Bridgeless `(2, 3)`-Degree `2`-Factor Theorem**: every finite bridgeless loopless multigraph
having one vertex `v₀` of degree `2` and all other actual vertices of degree `3` admits a
`2`-factor. -/
theorem exists_isTwoFactor_of_bridgeless_deg_two_three
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hbr : ∀ e, ¬ G.IsBridge e)
    {v₀ : α} (hv₀ : v₀ ∈ V(G)) (hdeg₀ : G.degree v₀ = 2)
    (hdeg₃ : ∀ v ∈ V(G), v ≠ v₀ → G.degree v = 3) :
    ∃ F, G.IsTwoFactor F := by
  classical
  have hodd_V := odd_ncard_vertexSet_of_deg_two_three hv₀ hdeg₀ hdeg₃
  let H := doubleBridgeGraph G hv₀
  have : Finite V(H) := (Set.finite_univ.prod (Set.toFinite V(G))).to_subtype
  have : H.Loopless := doubleBridgeGraph_loopless hv₀
  have hH_cub : H.IsRegularOfDegree 3 := doubleBridgeGraph_isRegularOfDegree hv₀ hdeg₀ hdeg₃
  have hH_br : H.bridgeSet.ncard ≤ 2 := by
    have hle := Set.ncard_le_ncard (doubleBridgeGraph_bridgeSet_subset hv₀ hbr)
      (Set.finite_singleton none)
    rw [Set.ncard_singleton] at hle
    exact hle.trans (by decide)
  obtain ⟨M, hM⟩ := H.exists_isPerfectMatching_of_ncard_bridgeSet_le_two hH_cub hH_br
  have hnone_edge : (none : Option (Bool × β)) ∈ E(H) :=
    IsLink.edge_mem (x := (false, v₀)) (y := (true, v₀)) (.inl ⟨rfl, rfl⟩)
  have hnone_M : (⟨none, hnone_edge⟩ : E(H)) ∈ M := by
    by_contra hnotM
    let M₀ : Set E(G) :=
      {e : E(G) | ∃ he : some (false, e.1) ∈ E(H), (⟨some (false, e.1), he⟩ : E(H)) ∈ M}
    obtain ⟨hMm, hMc⟩ := isPerfectMatching_def.mp hM
    have hM₀ : G.IsPerfectMatching M₀ := by
      refine isPerfectMatching_def.mpr ⟨isMatching_def.mpr
        ⟨fun e _ x ↦ G.not_isLoopAt e.1 x, ?_⟩, ?_⟩
      · rintro e₁ ⟨_, h₁⟩ e₂ ⟨_, h₂⟩ hne x ⟨hx₁, hx₂⟩
        have heq := hMm.eq_of_inc h₁ h₂
          ((doubleBridgeGraph_inc_some hv₀ false false e₁.1 x).mpr ⟨rfl, hx₁⟩)
          ((doubleBridgeGraph_inc_some hv₀ false false e₂.1 x).mpr ⟨rfl, hx₂⟩)
        exact hne (Subtype.ext (Prod.mk.inj (Option.some.inj (congrArg Subtype.val heq))).2)
      · intro x
        obtain ⟨⟨none | ⟨b, f⟩, heh_edge⟩, hehM, heh_inc⟩ := hMc ⟨(false, x.1), trivial, x.2⟩
        · exact (hnotM hehM).elim
        · obtain ⟨hb, hfx⟩ := (doubleBridgeGraph_inc_some hv₀ b false f x.1).mp heh_inc
          subst hb
          exact ⟨⟨f, hfx.edge_mem⟩, ⟨heh_edge, hehM⟩, hfx⟩
    exact (Nat.not_even_iff_odd.mpr hodd_V) hM₀.even_ncard_vertexSet
  let F₀ : Set β := {f : β | ∃ he : some (false, f) ∈ E(H), (⟨some (false, f), he⟩ : E(H)) ∈ M}
  refine ⟨G.deleteEdges F₀, isTwoFactor_iff.mpr ⟨⟨deleteEdges_le, vertexSet_deleteEdges ..⟩, ?_⟩⟩
  rw [isRegularOfDegree_iff_incidenceCount_eq fun x _ ↦ by
    rw [G.incidenceSet_deleteEdges]; exact (G.finite_incidenceSet x).subset Set.sdiff_subset]
  intro x hx
  rw [vertexSet_deleteEdges] at hx
  obtain ⟨eh, ⟨hehM, heh_inc⟩, heh_uniq⟩ := hM.existsUnique_inc ⟨(false, x), trivial, hx⟩
  by_cases hxv : x = v₀
  · subst hxv
    have hinter_emp : G.incidenceSet x ∩ F₀ = ∅ :=
      Set.eq_empty_of_forall_notMem fun f ⟨hfx, he, hfM⟩ ↦ by
        have heq : (⟨some (false, f), he⟩ : E(H)) = ⟨none, hnone_edge⟩ :=
          (heh_uniq _ ⟨hfM, (doubleBridgeGraph_inc_some hv₀ false false f x).mpr ⟨rfl, hfx⟩⟩).trans
            (heh_uniq _ ⟨hnone_M, (doubleBridgeGraph_inc_none hv₀ false x).mpr rfl⟩).symm
        exact Option.some_ne_none _ (congrArg Subtype.val heq)
    have hadd := G.incidenceCount_deleteEdges_add_ncard_inter F₀ x (G.finite_incidenceSet x)
    rwa [hinter_emp, Set.ncard_empty, add_zero, ← G.degree_eq_incidenceCount x, hdeg₀] at hadd
  · rcases eh with ⟨none | ⟨b, f₀⟩, heh_edge⟩
    · exact (hxv ((doubleBridgeGraph_inc_none hv₀ false x).mp heh_inc)).elim
    · obtain ⟨hb, hf₀x⟩ := (doubleBridgeGraph_inc_some hv₀ b false f₀ x).mp heh_inc
      subst hb
      have hinter_one : (G.incidenceSet x ∩ F₀).ncard = 1 :=
        Set.ncard_eq_one.mpr ⟨f₀, Set.eq_singleton_iff_unique_mem.mpr
          ⟨⟨hf₀x, heh_edge, hehM⟩, fun f ⟨hfx, he', hfM⟩ ↦ (Prod.mk.inj (Option.some.inj
            (congrArg Subtype.val (heh_uniq ⟨some (false, f), he'⟩ ⟨hfM,
              (doubleBridgeGraph_inc_some hv₀ false false f x).mpr ⟨rfl, hfx⟩⟩)))).2⟩⟩
      have hadd := G.incidenceCount_deleteEdges_add_ncard_inter F₀ x (G.finite_incidenceSet x)
      rw [hinter_one, ← G.degree_eq_incidenceCount x, hdeg₃ x hx hxv] at hadd
      omega

end TwoFactors

/-! ### End-Blocks and Induced End-Block `2`-Factors -/

section EndBlocks

variable {α : Type u} {β : Type v} {G : Graph α β} {B : Set V(G)}

/-- An end-block (leaf block) of a multigraph `G` is a vertex block `B : Set V(G)` containing at
most one cut vertex of `G`. -/
def IsEndBlock (G : Graph α β) (B : Set V(G)) : Prop :=
  G.IsBlock B ∧ {v : V(G) | v ∈ B ∧ G.IsCutVertex v}.encard ≤ 1

/-- Definitional expansion of `Graph.IsEndBlock`. -/
theorem isEndBlock_def (G : Graph α β) (B : Set V(G)) :
    G.IsEndBlock B = (G.IsBlock B ∧ {v : V(G) | v ∈ B ∧ G.IsCutVertex v}.encard ≤ 1) :=
  propext Iff.rfl

/-- Equivalence characterization of `Graph.IsEndBlock`. -/
@[grind =]
theorem isEndBlock_iff :
    G.IsEndBlock B ↔ G.IsBlock B ∧ {v : V(G) | v ∈ B ∧ G.IsCutVertex v}.encard ≤ 1 := Iff.rfl

/-- Every end-block is a vertex block. -/
theorem IsEndBlock.isBlock (hB : G.IsEndBlock B) : G.IsBlock B := (isEndBlock_iff.mp hB).1

private lemma isCutVertex_of_isBlock_of_isLink_notMem
    (hB : G.IsBlock B) {e : β} {u w : α} (hlink : G.IsLink e u w)
    (hu : u ∈ Subtype.val '' B) (hw : w ∉ Subtype.val '' B) :
    (⟨u, hlink.left_mem⟩ : V(G)) ∈ B ∧ G.IsCutVertex u := by
  have huB : (⟨u, hlink.left_mem⟩ : V(G)) ∈ B := Subtype.val_injective.mem_set_image.mp hu
  have hwB : (⟨w, hlink.right_mem⟩ : V(G)) ∉ B := fun h ↦ hw (Set.mem_image_of_mem _ h)
  have hadj : G.toSimpleGraph.Adj ⟨u, hlink.left_mem⟩ ⟨w, hlink.right_mem⟩ :=
    ⟨fun h ↦ hwB (h ▸ huB), e, hlink⟩
  obtain ⟨C, hC, hpair⟩ := hadj.exists_isBlock_superset_pair
  have hBC : B ≠ C := fun h ↦ hwB (h ▸ hpair (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact ⟨huB, hB.isCutVertex_of_ne hC hBC huB (hpair (Set.mem_insert _ _))⟩

private def toSimpleGraphInduceBlockIso (B : Set V(G)) :
    G.toSimpleGraph.induce B ≃g (G.induce (Subtype.val '' B)).toSimpleGraph where
  toFun b := ⟨b.1.1, b.1, b.2, rfl⟩
  invFun u := ⟨⟨u.1, Subtype.coe_image_subset V(G) B u.2⟩,
    Subtype.val_injective.mem_set_image.mp u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {b₁ b₂} := by
    simp only [Equiv.coe_fn_mk, toSimpleGraph_adj, ne_eq, SimpleGraph.induce_adj]
    constructor
    · rintro ⟨hne, e, h, _, _⟩
      refine ⟨fun (h' : (b₁ : V(G)) = (b₂ : V(G))) ↦ hne ?_, e, h⟩
      exact Subtype.ext (congrArg (fun v : V(G) ↦ v.1) h')
    · rintro ⟨hne, e, h⟩
      refine ⟨fun h' ↦ hne ?_, e, h, ⟨b₁.1, b₁.2, rfl⟩, ⟨b₂.1, b₂.2, rfl⟩⟩
      ext
      exact congrArg (fun u : ↑(Subtype.val '' B) ↦ u.1) h'

private lemma not_isBridge_induce_of_isBlock_of_three_le [Finite V(G)]
    (hB : G.IsBlock B) (h3 : 3 ≤ B.ncard) (e : β) :
    ¬ (G.induce (Subtype.val '' B)).IsBridge e := by
  have h3e : (3 : ℕ∞) ≤ B.encard := (Set.toFinite B).cast_ncard_eq ▸ Nat.cast_le.mpr h3
  have hvconn : (G.induce (Subtype.val '' B)).IsVertexConnected 2 :=
    (toSimpleGraphInduceBlockIso B).isVertexConnected_iff.mpr (hB.isVertexConnected_two h3e)
  exact ((G.induce (Subtype.val '' B)
    ).isEdgeConnected_two_iff_forall_reachable_and_forall_not_isBridge.mp
      hvconn.isEdgeConnected).2 e

private lemma not_isIsolated_of_cubic [G.Loopless] (hcub : G.IsRegularOfDegree 3) (v : V(G)) :
    ¬ G.toSimpleGraph.IsIsolated v := by
  have hne : (G.incidenceSet v.1).Nonempty :=
    Set.encard_pos.mp (by rw [isRegularOfDegree_def.mp hcub v.1 v.2]; decide)
  obtain ⟨e, w, hvw⟩ := hne
  exact fun hiso ↦ hiso ⟨w, hvw.right_mem⟩ ⟨fun h ↦ hvw.ne (congrArg Subtype.val h), e, hvw⟩

private lemma exists_link_notMem_of_isCutVertex_mem_isBlock
    (hB : G.IsBlock B) {y : V(G)} (hyB : y ∈ B) (hyCut : G.IsCutVertex y) :
    ∃ (v_ext : V(G)) (e₀ : β), v_ext ∉ B ∧ G.IsLink e₀ y.1 v_ext.1 := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂, hyB₁, hyB₂⟩ := isCutVertex_iff_exists_isBlock_ne.mp hyCut
  obtain ⟨D, hD, hDB, hyD⟩ : ∃ D, G.IsBlock D ∧ D ≠ B ∧ y ∈ D := by
    by_cases h1 : B₁ = B
    · exact ⟨B₂, hB₂, fun h2 ↦ hB₁₂ (h1.trans h2.symm), hyB₂⟩
    · exact ⟨B₁, hB₁, h1, hyB₁⟩
  obtain ⟨v_ext, hv_extD, hadj⟩ := hD.exists_adj_of_ne hB hDB hyD hyB
  obtain ⟨hne_ev, e₀, he₀⟩ := hadj
  exact ⟨v_ext, e₀, fun h ↦ hDB (hD.eq_of_adj_mem hB ⟨hne_ev, e₀, he₀⟩ hyD hv_extD hyB h), he₀⟩

/-- If an end-block `B` of a multigraph `G` contains no cut vertex of `G`, then
`G.induce (Subtype.val '' B)` is a closed subgraph of `G`. -/
theorem IsEndBlock.induce_isClosedSubgraph (hB : G.IsEndBlock B)
    (hcut : ∀ v ∈ B, ¬ G.IsCutVertex v) :
    G.induce (Subtype.val '' B) ≤c G := by
  rw [← G.edgeCut_eq_empty_iff (Subtype.coe_image_subset V(G) B)]
  refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
  obtain ⟨u, w, hlink, hu, hw⟩ := mem_edgeCut_iff.mp he
  obtain ⟨huB, huCut⟩ := isCutVertex_of_isBlock_of_isLink_notMem hB.isBlock hlink hu hw
  exact hcut ⟨u, hlink.left_mem⟩ huB huCut

/-- If an end-block `B` of a cubic multigraph `G` contains no cut vertex of `G`, then
`G.induce (Subtype.val '' B)` is `3`-regular. -/
theorem IsEndBlock.isRegularOfDegree_induce (hB : G.IsEndBlock B)
    (hcub : G.IsRegularOfDegree 3) (hcut : ∀ v ∈ B, ¬ G.IsCutVertex v) :
    (G.induce (Subtype.val '' B)).IsRegularOfDegree 3 := by
  have hcl := hB.induce_isClosedSubgraph hcut
  refine isRegularOfDegree_def.mpr fun x hx ↦ ?_
  have hinc : (G.induce (Subtype.val '' B)).incidenceSet x = G.incidenceSet x :=
    Set.ext fun _ ↦ hcl.inc_congr hx
  exact hinc ▸ isRegularOfDegree_def.mp hcub x (hcl.le.vertexSet_mono hx)

/-- When an end-block `B` of a finite multigraph contains a cut vertex, the cut-vertex subset of
`B` has cardinality `1`. -/
theorem IsEndBlock.ncard_cutVertex_eq_one [Finite V(G)] (hB : G.IsEndBlock B)
    (hcut : ∃ v ∈ B, G.IsCutVertex v) :
    {v : V(G) | v ∈ B ∧ G.IsCutVertex v}.ncard = 1 := by
  obtain ⟨v, hvB, hvCut⟩ := hcut
  have hfin : {w : V(G) | w ∈ B ∧ G.IsCutVertex w}.Finite := Set.toFinite _
  have hle_enc : {w : V(G) | w ∈ B ∧ G.IsCutVertex w}.encard ≤ 1 := (isEndBlock_iff.mp hB).2
  have hle : {w : V(G) | w ∈ B ∧ G.IsCutVertex w}.ncard ≤ 1 := by
    rw [← hfin.cast_ncard_eq] at hle_enc
    exact Nat.cast_le.mp hle_enc
  have hpos : 1 ≤ {w : V(G) | w ∈ B ∧ G.IsCutVertex w}.ncard :=
    (Set.ncard_pos hfin).mpr ⟨v, hvB, hvCut⟩
  omega

/-- When an end-block `B` of a finite multigraph contains a cut vertex, that cut vertex in `B` is
unique. -/
theorem IsEndBlock.existsUnique_isCutVertex [Finite V(G)] (hB : G.IsEndBlock B)
    (hcut : ∃ v ∈ B, G.IsCutVertex v) :
    ∃! y : V(G), y ∈ B ∧ G.IsCutVertex y := by
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (hB.ncard_cutVertex_eq_one hcut)
  have hy_mem : y ∈ {v : V(G) | v ∈ B ∧ G.IsCutVertex v} := hy ▸ Set.mem_singleton y
  exact ⟨y, hy_mem, fun z hz ↦ Set.mem_singleton_iff.mp (hy ▸ hz)⟩

/-- Every end-block of a finite cubic loopless multigraph containing a cut vertex has at least `3`
vertices. -/
theorem IsEndBlock.three_le_ncard [Finite V(G)] [G.Loopless] (hB : G.IsEndBlock B)
    (hcub : G.IsRegularOfDegree 3) (hcut : ∃ v ∈ B, G.IsCutVertex v) :
    3 ≤ B.ncard := by
  obtain ⟨y, ⟨hyB, hyCut⟩, hy_uniq⟩ := hB.existsUnique_isCutVertex hcut
  obtain ⟨v_ext, e_out, hv_extB, he_out⟩ :=
    exists_link_notMem_of_isCutVertex_mem_isBlock hB.isBlock hyB hyCut
  have he_cut : e_out ∈ G.edgeCut (Subtype.val '' B) :=
    mem_edgeCut_iff.mpr ⟨y.1, v_ext.1, he_out, Set.mem_image_of_mem _ hyB,
      fun h ↦ hv_extB (Subtype.val_injective.mem_set_image.mp h)⟩
  obtain ⟨z, hzB, hzy⟩ :=
    (hB.isBlock.nontrivial_of_not_isIsolated hyB (not_isIsolated_of_cubic hcub y)).exists_ne y
  by_contra hlt3
  have hpair_sub : ({y, z} : Set V(G)) ⊆ B := by rintro _ (rfl | rfl) <;> assumption
  have hpair_card : ({y, z} : Set V(G)).ncard = 2 := Set.ncard_pair hzy.symm
  have hBeq : B = {y, z} :=
    (Set.eq_of_subset_of_ncard_le hpair_sub (by omega) (Set.toFinite B)).symm
  have hz_not_cut : ¬ G.IsCutVertex z := fun hzCut ↦ hzy (hy_uniq z ⟨hzB, hzCut⟩)
  have hsub_inc : G.incidenceSet z.1 ⊆ G.incidenceSet y.1 \ {e_out} := by
    rintro f ⟨w, hzw⟩
    have hw_in : w ∈ Subtype.val '' B := by_contra fun hw_out ↦
      hz_not_cut (isCutVertex_of_isBlock_of_isLink_notMem hB.isBlock hzw
        (Set.mem_image_of_mem _ hzB) hw_out).2
    have hwB : (⟨w, hzw.right_mem⟩ : V(G)) ∈ B := Subtype.val_injective.mem_set_image.mp hw_in
    rw [hBeq] at hwB
    rcases hwB with hwy | hwz
    · obtain rfl : w = y.1 := congrArg Subtype.val hwy
      refine ⟨hzw.symm.inc_left, fun hfe ↦ ?_⟩
      subst hfe
      rcases hzw.symm.mem_edgeCut_iff.mp he_cut with ⟨-, hz_out⟩ | ⟨-, hy_out⟩
      exacts [hz_out (Set.mem_image_of_mem _ hzB), hy_out (Set.mem_image_of_mem _ hyB)]
    · obtain rfl : w = z.1 := congrArg Subtype.val hwz
      exact (G.not_isLoopAt f z.1 hzw).elim
  have : Finite E(G) := hcub.finite_edgeSet.to_subtype
  have hcard_le := Set.ncard_le_ncard hsub_inc ((G.finite_incidenceSet y.1).subset Set.sdiff_subset)
  have hsdiff := Set.ncard_sdiff_add_ncard_of_subset
    (Set.singleton_subset_iff.mpr he_out.inc_left) (G.finite_incidenceSet y.1)
  rw [Set.ncard_singleton, ← G.incidenceCount_def, hcub.incidenceCount_eq y.2] at hsdiff
  rw [← G.incidenceCount_def, hcub.incidenceCount_eq z.2] at hcard_le
  omega

/-- For an end-block `B` of a finite cubic loopless multigraph containing cut vertex `y ∈ B`, the
boundary `G.edgeCut (Subtype.val '' B)` is a singleton `{e}` where `e` is a bridge of `G` linking
`y.1` to a unique external vertex `x ∈ V(G) \ Subtype.val '' B`. -/
theorem IsEndBlock.exists_bridge_edgeCut_singleton [Finite V(G)] [G.Loopless]
    (hB : G.IsEndBlock B) (hcub : G.IsRegularOfDegree 3) {y : V(G)}
    (hyB : y ∈ B) (hyCut : G.IsCutVertex y) :
    ∃ e x, G.edgeCut (Subtype.val '' B) = {e} ∧ G.IsBridge e ∧
      x ∈ V(G) \ Subtype.val '' B ∧ G.IsLink e y.1 x ∧
      ∀ x', G.IsLink e y.1 x' → x' = x := by
  have : Finite E(G) := hcub.finite_edgeSet.to_subtype
  have hy_uniq : ∀ v ∈ B, G.IsCutVertex v → v = y := fun v hvB hvC ↦ by
    obtain ⟨_, -, huniq⟩ := hB.existsUnique_isCutVertex ⟨y, hyB, hyCut⟩
    exact (huniq v ⟨hvB, hvC⟩).trans (huniq y ⟨hyB, hyCut⟩).symm
  obtain ⟨v_ext, e₀, hv_extB, he₀⟩ :=
    exists_link_notMem_of_isCutVertex_mem_isBlock hB.isBlock hyB hyCut
  have hcut_pos : 1 ≤ (G.edgeCut (Subtype.val '' B)).ncard :=
    (Set.ncard_pos ((Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet)).mpr
      ⟨e₀, mem_edgeCut_iff.mpr ⟨y.1, v_ext.1, he₀, Set.mem_image_of_mem _ hyB,
        fun h ↦ hv_extB (Subtype.val_injective.mem_set_image.mp h)⟩⟩
  have hcut_sub_y : G.edgeCut (Subtype.val '' B) ⊆ G.incidenceSet y.1 := fun f hf ↦ by
    obtain ⟨u, w, hlink, hu, hw⟩ := mem_edgeCut_iff.mp hf
    obtain ⟨huB, huCut⟩ := isCutVertex_of_isBlock_of_isLink_notMem hB.isBlock hlink hu hw
    exact (congrArg Subtype.val (hy_uniq ⟨u, hlink.left_mem⟩ huB huCut)) ▸ hlink.inc_left
  have h3 := hB.three_le_ncard hcub ⟨y, hyB, hyCut⟩
  obtain ⟨z₁, hz₁B, hadj_z₁⟩ :=
    hB.isBlock.exists_adj_of_not_isIsolated_mem (not_isIsolated_of_cubic hcub y) hyB
  have hex_w : ∃ w ∈ B, w ≠ y ∧ w ≠ z₁ := by
    by_contra! hall
    have hsub2 : B ⊆ {y, z₁} := fun w hw ↦ by
      by_cases hwy : w = y
      · exact hwy ▸ Set.mem_insert y {z₁}
      · exact Set.mem_insert_of_mem y (Set.mem_singleton_iff.mpr (hall w hw hwy))
    have hle2 :=
      (Set.ncard_le_ncard hsub2 (Set.toFinite {y, z₁})).trans (Set.ncard_insert_le y {z₁})
    rw [Set.ncard_singleton] at hle2; omega
  obtain ⟨w, hwB, hwy, hwz₁⟩ := hex_w
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_forall_mem_support_mem_and_ne
    hB.isBlock.connected hB.isBlock.not_isCutVertex hyB hwB hadj_z₁.ne hwz₁
  obtain ⟨z₂, hz₂B, hz₂_ne_z₁, hadj_z₂⟩ : ∃ z₂ ∈ B, z₂ ≠ z₁ ∧ G.toSimpleGraph.Adj y z₂ := by
    cases p with
    | nil => exact (hwy rfl).elim
    | @cons _ z₂ _ hadj q =>
      have hsupp : z₂ ∈ (SimpleGraph.Walk.cons hadj q).support :=
        List.mem_cons_of_mem y q.start_mem_support
      exact ⟨z₂, (hp z₂ hsupp).1, (hp z₂ hsupp).2, hadj⟩
  obtain ⟨_, e₁, he₁⟩ := hadj_z₁
  obtain ⟨_, e₂, he₂⟩ := hadj_z₂
  have he₁_ne_e₂ : e₁ ≠ e₂ := fun h ↦
    hz₂_ne_z₁ (Subtype.ext (he₁.right_unique (h ▸ he₂)).symm)
  have hpair_in : ({e₁, e₂} : Set β) ⊆ G.incidenceSet y.1 \ G.edgeCut (Subtype.val '' B) := by
    rintro f (rfl | rfl)
    · refine ⟨he₁.inc_left, fun hc ↦ ?_⟩
      rcases he₁.mem_edgeCut_iff.mp hc with ⟨-, hz_o⟩ | ⟨-, hy_o⟩
      exacts [hz_o (Set.mem_image_of_mem _ hz₁B), hy_o (Set.mem_image_of_mem _ hyB)]
    · refine ⟨he₂.inc_left, fun hc ↦ ?_⟩
      rcases he₂.mem_edgeCut_iff.mp hc with ⟨-, hz_o⟩ | ⟨-, hy_o⟩
      exacts [hz_o (Set.mem_image_of_mem _ hz₂B), hy_o (Set.mem_image_of_mem _ hyB)]
  have hle_two : 2 ≤ (G.incidenceSet y.1 \ G.edgeCut (Subtype.val '' B)).ncard :=
    Set.ncard_pair he₁_ne_e₂ ▸
      Set.ncard_le_ncard hpair_in ((G.finite_incidenceSet y.1).subset Set.sdiff_subset)
  have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hcut_sub_y (G.finite_incidenceSet y.1)
  rw [← G.incidenceCount_def, hcub.incidenceCount_eq y.2] at hsdiff
  obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp (by omega : (G.edgeCut (Subtype.val '' B)).ncard = 1)
  obtain ⟨u, x, hlink, hu, hx⟩ := mem_edgeCut_iff.mp (he_eq ▸ Set.mem_singleton e)
  obtain ⟨huB, huCut⟩ := isCutVertex_of_isBlock_of_isLink_notMem hB.isBlock hlink hu hx
  obtain rfl : u = y.1 := congrArg Subtype.val (hy_uniq ⟨u, hlink.left_mem⟩ huB huCut)
  exact ⟨e, x, he_eq, isEdgeCut_iff.mpr ⟨Subtype.val '' B, he_eq⟩, ⟨hlink.right_mem, hx⟩,
    hlink, fun x' hx' ↦ (hlink.right_unique hx').symm⟩

/-- At the unique cut vertex `y ∈ B` of an end-block `B` of a finite cubic loopless multigraph,
the induced subgraph `G.induce (Subtype.val '' B)` has degree `2`. -/
theorem IsEndBlock.degree_induce_cutVertex [Finite V(G)] [G.Loopless]
    (hB : G.IsEndBlock B) (hcub : G.IsRegularOfDegree 3) {y : V(G)}
    (hyB : y ∈ B) (hyCut : G.IsCutVertex y) :
    (G.induce (Subtype.val '' B)).degree y.1 = 2 := by
  have : Finite E(G) := hcub.finite_edgeSet.to_subtype
  have : (G.induce (Subtype.val '' B)).Loopless :=
    Loopless.anti (G.induce_le (Subtype.coe_image_subset V(G) B))
  obtain ⟨e, x, he_eq, -, hx_out, hlink, -⟩ :=
    hB.exists_bridge_edgeCut_singleton hcub hyB hyCut
  have hinc_eq : (G.induce (Subtype.val '' B)).incidenceSet y.1 = G.incidenceSet y.1 \ {e} := by
    ext f
    simp only [mem_incidenceSet, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hfw, -, hwB⟩
      refine ⟨⟨w, hfw⟩, fun hfe ↦ ?_⟩
      subst hfe
      exact hx_out.2 ((hlink.right_unique hfw) ▸ hwB)
    · rintro ⟨⟨w, hfw⟩, hfe⟩
      refine ⟨w, hfw, Set.mem_image_of_mem _ hyB, ?_⟩
      by_contra hw_out
      exact hfe (Set.mem_singleton_iff.mp
        (he_eq ▸ mem_edgeCut_iff.mpr ⟨y.1, w, hfw, Set.mem_image_of_mem _ hyB, hw_out⟩))
  have hsdiff := Set.ncard_sdiff_add_ncard_of_subset
    (Set.singleton_subset_iff.mpr hlink.inc_left) (G.finite_incidenceSet y.1)
  rw [Set.ncard_singleton, ← G.incidenceCount_def, hcub.incidenceCount_eq y.2] at hsdiff
  rw [(G.induce (Subtype.val '' B)).degree_eq_incidenceCount,
    (G.induce (Subtype.val '' B)).incidenceCount_def, hinc_eq]
  omega

/-- Every vertex `v ≠ y.1` in an end-block `B` of a finite cubic loopless multigraph with cut
vertex `y ∈ B` retains degree `3` in `G.induce (Subtype.val '' B)`. -/
theorem IsEndBlock.degree_induce_of_ne_cutVertex [Finite V(G)] [G.Loopless]
    (hB : G.IsEndBlock B) (hcub : G.IsRegularOfDegree 3) {y : V(G)}
    (hyB : y ∈ B) (hyCut : G.IsCutVertex y) {v : α}
    (hv : v ∈ Subtype.val '' B) (hvy : v ≠ y.1) :
    (G.induce (Subtype.val '' B)).degree v = 3 := by
  have : (G.induce (Subtype.val '' B)).Loopless :=
    Loopless.anti (G.induce_le (Subtype.coe_image_subset V(G) B))
  obtain ⟨e, x, he_eq, -, hx_out, hlink, -⟩ :=
    hB.exists_bridge_edgeCut_singleton hcub hyB hyCut
  have hinc_eq : (G.induce (Subtype.val '' B)).incidenceSet v = G.incidenceSet v := by
    ext f
    simp only [mem_incidenceSet]
    refine ⟨fun ⟨w, hfw, _, _⟩ ↦ ⟨w, hfw⟩, fun ⟨w, hfw⟩ ↦ ⟨w, hfw, hv, ?_⟩⟩
    by_contra hw_out
    have hfe : f = e := Set.mem_singleton_iff.mp
      (he_eq ▸ mem_edgeCut_iff.mpr ⟨v, w, hfw, hv, hw_out⟩)
    rcases (hfe ▸ hfw).left_eq_or_eq hlink with h1 | h2
    exacts [hvy h1, hx_out.2 (h2 ▸ hv)]
  rw [(G.induce (Subtype.val '' B)).degree_eq_incidenceCount,
    (G.induce (Subtype.val '' B)).incidenceCount_def, hinc_eq, ← G.incidenceCount_def]
  exact hcub.incidenceCount_eq (Subtype.coe_image_subset V(G) B hv)

/-- Every end-block of a finite simple cubic graph containing a cut vertex has at least `5`
vertices. -/
theorem IsEndBlock.five_le_ncard [Finite V(G)] [G.Simple] (hB : G.IsEndBlock B)
    (hcub : G.IsRegularOfDegree 3) (hcut : ∃ v ∈ B, G.IsCutVertex v) :
    5 ≤ B.ncard := by
  have : Finite E(G) := hcub.finite_edgeSet.to_subtype
  obtain ⟨y, ⟨hyB, hyCut⟩, -⟩ := hB.existsUnique_isCutVertex hcut
  have h3 := hB.three_le_ncard hcub hcut
  let H := G.induce (Subtype.val '' B)
  have : H.Simple := Simple.anti (G.induce_le (Subtype.coe_image_subset V(G) B))
  have : Finite V(H) := (Set.toFinite (Subtype.val '' B)).to_subtype
  have : Finite E(H) := ((Set.toFinite E(G)).subset
    (G.induce_le (Subtype.coe_image_subset V(G) B)).edgeSet_mono).to_subtype
  have hex_z : ∃ z ∈ B, z ≠ y := by
    by_contra! hall
    have hle1 := Set.ncard_le_ncard (fun z hz ↦ Set.mem_singleton_iff.mpr (hall z hz))
      (Set.finite_singleton y)
    rw [Set.ncard_singleton] at hle1; omega
  obtain ⟨z, hzB, hzy⟩ := hex_z
  have hz_deg : H.degree z.1 = 3 := hB.degree_induce_of_ne_cutVertex hcub hyB hyCut
    (Set.mem_image_of_mem _ hzB) (Subtype.coe_ne_coe.mpr hzy)
  have h4 : 4 ≤ B.ncard := by
    have hinc_card : (H.incidenceSet z.1).ncard = 3 := by
      rw [← H.incidenceCount_def, ← H.degree_eq_incidenceCount, hz_deg]
    have hex_end : ∀ f : H.incidenceSet z.1,
        ∃ w : V(G), w ∈ B \ {z} ∧ H.IsLink f.1 z.1 w.1 := fun f ↦ by
      obtain ⟨w₀, hzw₀, _, hw₀_im⟩ := f.2
      refine ⟨⟨w₀, Subtype.coe_image_subset V(G) B hw₀_im⟩,
        ⟨Subtype.val_injective.mem_set_image.mp hw₀_im, fun hwz ↦ ?_⟩,
        hzw₀, Set.mem_image_of_mem _ hzB, hw₀_im⟩
      obtain rfl : w₀ = z.1 := congrArg Subtype.val hwz
      exact G.not_isLoopAt f.1 z.1 hzw₀
    choose w hw_mem hw_link using hex_end
    have hwinj : Function.Injective
        (fun f : H.incidenceSet z.1 ↦ (⟨w f, hw_mem f⟩ : ↑(B \ {z}))) := fun f₁ f₂ heq ↦ by
      have hw_eq : (w f₁).1 = (w f₂).1 := congrArg (fun u : ↑(B \ {z}) ↦ u.1.1) heq
      exact Subtype.ext ((hw_link f₁).eq (hw_eq ▸ hw_link f₂))
    have : Finite (H.incidenceSet z.1) := (H.finite_incidenceSet z.1).to_subtype
    have hle_diff : 3 ≤ (B \ {z}).ncard := by
      rw [← hinc_card, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective _ hwinj
    have hsdiff := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr hzB) (Set.toFinite B)
    rw [Set.ncard_singleton] at hsdiff; omega
  have hodd_V := odd_ncard_vertexSet_of_deg_two_three (G := H) (Set.mem_image_of_mem _ hyB)
    (hB.degree_induce_cutVertex hcub hyB hyCut)
    (fun _ hv hvy ↦ hB.degree_induce_of_ne_cutVertex hcub hyB hyCut hv hvy)
  rw [vertexSet_induce, Set.ncard_image_of_injective B Subtype.val_injective] at hodd_V
  obtain ⟨m, hm⟩ := hodd_V; omega

/-- For every end-block `B` of a finite cubic loopless multigraph `G`, the induced subgraph
`G.induce (Subtype.val '' B)` is bridgeless. -/
theorem IsEndBlock.not_isBridge_induce [Finite V(G)] [G.Loopless]
    (hB : G.IsEndBlock B) (hcub : G.IsRegularOfDegree 3) (e : β) :
    ¬ (G.induce (Subtype.val '' B)).IsBridge e := by
  by_cases hcut : ∃ v ∈ B, G.IsCutVertex v
  · exact not_isBridge_induce_of_isBlock_of_three_le hB.isBlock (hB.three_le_ncard hcub hcut) e
  · push Not at hcut
    by_cases h3 : 3 ≤ B.ncard
    · exact not_isBridge_induce_of_isBlock_of_three_le hB.isBlock h3 e
    · intro he
      let H := G.induce (Subtype.val '' B)
      have : H.Loopless := Loopless.anti (G.induce_le (Subtype.coe_image_subset V(G) B))
      have hH_cub : H.IsRegularOfDegree 3 := hB.isRegularOfDegree_induce hcub hcut
      obtain ⟨u, w, huw⟩ := H.exists_isLink_of_mem_edgeSet he.mem_edgeSet
      let vu : V(G) := ⟨u, Subtype.coe_image_subset V(G) B huw.left_mem⟩
      let vw : V(G) := ⟨w, Subtype.coe_image_subset V(G) B huw.right_mem⟩
      have huB : vu ∈ B := Subtype.val_injective.mem_set_image.mp huw.left_mem
      have hwB : vw ∈ B := Subtype.val_injective.mem_set_image.mp huw.right_mem
      have hpair_sub : ({vu, vw} : Set V(G)) ⊆ B := by rintro _ (rfl | rfl) <;> assumption
      have hpair_card : ({vu, vw} : Set V(G)).ncard = 2 :=
        Set.ncard_pair fun h ↦ huw.ne (congrArg Subtype.val h)
      have hBeq : B = {vu, vw} :=
        (Set.eq_of_subset_of_ncard_le hpair_sub (by omega) (Set.toFinite B)).symm
      have hinc_card : (H.incidenceSet u).ncard = 3 :=
        H.incidenceCount_def u ▸ hH_cub.incidenceCount_eq huw.left_mem
      have hnot_sub : ¬ H.incidenceSet u ⊆ {e} := fun hsub ↦ by
        have hle := Set.ncard_le_ncard hsub (Set.finite_singleton e)
        rw [Set.ncard_singleton] at hle; omega
      obtain ⟨f, ⟨z, hfz⟩, hfe⟩ := Set.not_subset.mp hnot_sub
      let vz : V(G) := ⟨z, Subtype.coe_image_subset V(G) B hfz.right_mem⟩
      have hzB : vz ∈ ({vu, vw} : Set V(G)) :=
        hBeq ▸ Subtype.val_injective.mem_set_image.mp hfz.right_mem
      rcases hzB with hzu | hzw
      · obtain rfl : z = u := congrArg Subtype.val hzu
        exact H.not_isLoopAt f z hfz
      · obtain rfl : z = w := congrArg Subtype.val hzw
        exact huw.not_isBridge_of_isLink_of_ne hfz (Set.mem_singleton_iff.not.mp hfe) he

/-- If an end-block `B` of a finite cubic loopless multigraph contains no cut vertex of `G`, then
`G.induce (Subtype.val '' B)` admits a perfect matching. -/
theorem IsEndBlock.exists_isPerfectMatching_induce [Finite V(G)] [G.Loopless]
    (hB : G.IsEndBlock B) (hcub : G.IsRegularOfDegree 3) (hcut : ∀ v ∈ B, ¬ G.IsCutVertex v) :
    ∃ M, (G.induce (Subtype.val '' B)).IsPerfectMatching M := by
  have : Finite V(G.induce (Subtype.val '' B)) := (Set.toFinite (Subtype.val '' B)).to_subtype
  have : (G.induce (Subtype.val '' B)).Loopless :=
    Loopless.anti (G.induce_le (Subtype.coe_image_subset V(G) B))
  exact (G.induce (Subtype.val '' B)).exists_isPerfectMatching_of_bridgeless
    (hB.isRegularOfDegree_induce hcub hcut) (hB.not_isBridge_induce hcub)

/-- **End-Block `2`-Factor Theorem**: for every end-block `B` of a finite cubic loopless multigraph
`G`, the induced subgraph `G.induce (Subtype.val '' B)` admits a `2`-factor. -/
theorem IsEndBlock.exists_isTwoFactor [Finite V(G)] [G.Loopless]
    (hB : G.IsEndBlock B) (hcub : G.IsRegularOfDegree 3) :
    ∃ F, (G.induce (Subtype.val '' B)).IsTwoFactor F := by
  let H := G.induce (Subtype.val '' B)
  have : Finite V(H) := (Set.toFinite (Subtype.val '' B)).to_subtype
  have : H.Loopless := Loopless.anti (G.induce_le (Subtype.coe_image_subset V(G) B))
  by_cases hcut : ∃ v ∈ B, G.IsCutVertex v
  · have : Finite E(G) := hcub.finite_edgeSet.to_subtype
    have : Finite E(H) := ((Set.toFinite E(G)).subset
      (G.induce_le (Subtype.coe_image_subset V(G) B)).edgeSet_mono).to_subtype
    obtain ⟨y, ⟨hyB, hyCut⟩, -⟩ := hB.existsUnique_isCutVertex hcut
    exact H.exists_isTwoFactor_of_bridgeless_deg_two_three
      (hB.not_isBridge_induce hcub) (Set.mem_image_of_mem _ hyB)
      (hB.degree_induce_cutVertex hcub hyB hyCut)
      (fun _ hv hvy ↦ hB.degree_induce_of_ne_cutVertex hcub hyB hyCut hv hvy)
  · push Not at hcut
    obtain ⟨M, hM⟩ := hB.exists_isPerfectMatching_induce hcub hcut
    exact ⟨_, hM.isTwoFactor_deleteEdges (hB.isRegularOfDegree_induce hcub hcut)⟩

end EndBlocks

/-! ### Sylvester's 10-Vertex 3-Bridge Cubic Sharpness Witness -/

section SylvesterTenGraph

private def sylvesterEdgeEnds : Fin 3 × Fin 5 → Sym2 (Option (Fin 3 × Fin 3))
  | (i, 0) => s(none, some (i, 0))
  | (i, 1) => s(some (i, 0), some (i, 1))
  | (i, 2) => s(some (i, 0), some (i, 2))
  | (i, 3) => s(some (i, 1), some (i, 2))
  | (i, 4) => s(some (i, 1), some (i, 2))

/-- **Sylvester's 10-Vertex 3-Bridge Cubic Multigraph (`S₁₀`)**: a central vertex `none` joined by
three bridges `(i, 0)` (`i : Fin 3`) to three copies of the 3-vertex duplicated-edge triangle. -/
def sylvesterTenGraph : Graph (Option (Fin 3 × Fin 3)) (Fin 3 × Fin 5) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := s(u, v) = sylvesterEdgeEnds e
  isLink_symm _ _ := ⟨fun _ _ h ↦ Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink _ u v _ _ h h' :=
    Sym2.mem_iff.mp (h'.symm ▸ h ▸ Sym2.mem_mk_left u v)
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    change ∃ u v, s(u, v) = sylvesterEdgeEnds e
    induction sylvesterEdgeEnds e using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `sylvesterTenGraph` is `Set.univ`. -/
@[simp] theorem vertexSet_sylvesterTenGraph : V(sylvesterTenGraph) = Set.univ := by rfl

/-- The edge set of `sylvesterTenGraph` is `Set.univ`. -/
@[simp] theorem edgeSet_sylvesterTenGraph : E(sylvesterTenGraph) = Set.univ := by rfl

/-- Explicit incidence characterization of `sylvesterTenGraph`. -/
theorem sylvesterTenGraph_isLink_iff (i : Fin 3) (k : Fin 5) (u v : Option (Fin 3 × Fin 3)) :
    sylvesterTenGraph.IsLink (i, k) u v ↔
      s(u, v) = match k with
        | 0 => s(none, some (i, 0))
        | 1 => s(some (i, 0), some (i, 1))
        | 2 => s(some (i, 0), some (i, 2))
        | 3 => s(some (i, 1), some (i, 2))
        | 4 => s(some (i, 1), some (i, 2)) := by
  fin_cases k <;> rfl

private lemma sylvesterEdgeEnds_not_isDiag :
    ∀ e : Fin 3 × Fin 5, ¬ (sylvesterEdgeEnds e).IsDiag := by decide

/-- `sylvesterTenGraph` is loopless. -/
instance : sylvesterTenGraph.Loopless where
  not_isLoopAt e x h := by
    change s(x, x) = sylvesterEdgeEnds e at h
    exact sylvesterEdgeEnds_not_isDiag e (h ▸ Sym2.mk_isDiag_iff.mpr rfl)

/-- `sylvesterTenGraph` has `10` actual vertices. -/
theorem sylvesterTenGraph_ncard_vertexSet : V(sylvesterTenGraph).ncard = 10 := by
  change (Set.univ : Set (Option (Fin 3 × Fin 3))).ncard = 10
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  decide

private def sylvesterIncFinset : Option (Fin 3 × Fin 3) → Finset (Fin 3 × Fin 5)
  | none => {(0, 0), (1, 0), (2, 0)}
  | some (i, 0) => {(i, 0), (i, 1), (i, 2)}
  | some (i, 1) => {(i, 1), (i, 3), (i, 4)}
  | some (i, 2) => {(i, 2), (i, 3), (i, 4)}

private lemma mem_sylvesterEdgeEnds_iff :
    ∀ (x : Option (Fin 3 × Fin 3)) (e : Fin 3 × Fin 5),
      x ∈ sylvesterEdgeEnds e ↔ e ∈ sylvesterIncFinset x := by decide

private lemma card_sylvesterIncFinset :
    ∀ x : Option (Fin 3 × Fin 3), (sylvesterIncFinset x).card = 3 := by decide

/-- `sylvesterTenGraph` is `3`-regular (cubic). -/
theorem sylvesterTenGraph_isRegularOfDegree : sylvesterTenGraph.IsRegularOfDegree 3 := by
  rw [isRegularOfDegree_def]
  intro x _
  have hset : sylvesterTenGraph.incidenceSet x = (sylvesterIncFinset x : Set (Fin 3 × Fin 5)) := by
    ext e
    simp only [mem_incidenceSet, Finset.mem_coe, ← mem_sylvesterEdgeEnds_iff]
    exact ⟨fun ⟨y, h⟩ ↦ h ▸ Sym2.mem_mk_left x y,
      fun h ↦ let ⟨y, hy⟩ := Sym2.mem_iff_exists.mp h; ⟨y, hy.symm⟩⟩
  rw [hset, Set.encard_coe_eq_coe_finsetCard, card_sylvesterIncFinset]

private def sylvesterLobe (i : Fin 3) : Set (Option (Fin 3 × Fin 3)) :=
  {u | ∃ j : Fin 3, u = some (i, j)}

private lemma edgeCut_sylvesterLobe (i : Fin 3) :
    sylvesterTenGraph.edgeCut (sylvesterLobe i) = {(i, 0)} := by
  ext ⟨j, k⟩
  fin_cases k
  · have hl : sylvesterTenGraph.IsLink (j, 0) (some (j, 0)) none := Sym2.eq_swap
    change (j, 0) ∈ sylvesterTenGraph.edgeCut (sylvesterLobe i) ↔ (j, 0) ∈ ({(i, 0)} : Set _)
    rw [hl.mem_edgeCut_iff]; simp [sylvesterLobe, eq_comm]
  · have hl : sylvesterTenGraph.IsLink (j, 1) (some (j, 0)) (some (j, 1)) := rfl
    change (j, 1) ∈ sylvesterTenGraph.edgeCut (sylvesterLobe i) ↔ (j, 1) ∈ ({(i, 0)} : Set _)
    rw [hl.mem_edgeCut_iff]; simp [sylvesterLobe]
  · have hl : sylvesterTenGraph.IsLink (j, 2) (some (j, 0)) (some (j, 2)) := rfl
    change (j, 2) ∈ sylvesterTenGraph.edgeCut (sylvesterLobe i) ↔ (j, 2) ∈ ({(i, 0)} : Set _)
    rw [hl.mem_edgeCut_iff]; simp [sylvesterLobe]
  · have hl : sylvesterTenGraph.IsLink (j, 3) (some (j, 1)) (some (j, 2)) := rfl
    change (j, 3) ∈ sylvesterTenGraph.edgeCut (sylvesterLobe i) ↔ (j, 3) ∈ ({(i, 0)} : Set _)
    rw [hl.mem_edgeCut_iff]; simp [sylvesterLobe]
  · have hl : sylvesterTenGraph.IsLink (j, 4) (some (j, 1)) (some (j, 2)) := rfl
    change (j, 4) ∈ sylvesterTenGraph.edgeCut (sylvesterLobe i) ↔ (j, 4) ∈ ({(i, 0)} : Set _)
    rw [hl.mem_edgeCut_iff]; simp [sylvesterLobe]

private lemma sylvesterTenGraph_bridgeSet_eq :
    sylvesterTenGraph.bridgeSet =
      (({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 5)) : Set _) := by
  ext ⟨i, k⟩
  rw [mem_bridgeSet]
  have hmem0 : ∀ j : Fin 3, (j, (0 : Fin 5)) ∈
      (({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 5)) : Set _) := by decide
  have hnot : ∀ (j : Fin 3) (m : Fin 5), m ≠ 0 → (j, m) ∉
      (({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 5)) : Set _) := by decide
  fin_cases k
  · exact iff_of_true
      (isEdgeCut_iff.mpr ⟨sylvesterLobe i, edgeCut_sylvesterLobe i⟩) (hmem0 i)
  · refine iff_of_false ?_ (hnot i 1 (by decide))
    have hl : sylvesterTenGraph.IsLink (i, 1) (some (i, 0)) (some (i, 1)) := rfl
    change ¬ sylvesterTenGraph.IsBridge (i, 1)
    rw [hl.isBridge_iff_not_reachable_deleteEdges, not_not]
    have h2 : (sylvesterTenGraph.deleteEdges {(i, 1)}).IsLink
        (i, 2) (some (i, 0)) (some (i, 2)) := (deleteEdges_isLink ..).mpr ⟨rfl, by simp⟩
    have h3 : (sylvesterTenGraph.deleteEdges {(i, 1)}).IsLink
        (i, 3) (some (i, 2)) (some (i, 1)) := (deleteEdges_isLink ..).mpr ⟨Sym2.eq_swap, by simp⟩
    exact h2.reachable.trans h3.reachable
  · refine iff_of_false ?_ (hnot i 2 (by decide))
    have hl : sylvesterTenGraph.IsLink (i, 2) (some (i, 0)) (some (i, 2)) := rfl
    change ¬ sylvesterTenGraph.IsBridge (i, 2)
    rw [hl.isBridge_iff_not_reachable_deleteEdges, not_not]
    have h1 : (sylvesterTenGraph.deleteEdges {(i, 2)}).IsLink (i, 1) (some (i, 0)) (some (i, 1)) :=
      (deleteEdges_isLink ..).mpr ⟨rfl, by simp⟩
    have h3 : (sylvesterTenGraph.deleteEdges {(i, 2)}).IsLink (i, 3) (some (i, 1)) (some (i, 2)) :=
      (deleteEdges_isLink ..).mpr ⟨rfl, by simp⟩
    exact h1.reachable.trans h3.reachable
  · refine iff_of_false ?_ (hnot i 3 (by decide))
    have h3 : sylvesterTenGraph.IsLink (i, 3) (some (i, 1)) (some (i, 2)) := rfl
    have h4 : sylvesterTenGraph.IsLink (i, 4) (some (i, 1)) (some (i, 2)) := rfl
    exact h3.not_isBridge_of_isLink_of_ne h4 (by simp)
  · refine iff_of_false ?_ (hnot i 4 (by decide))
    have h4 : sylvesterTenGraph.IsLink (i, 4) (some (i, 1)) (some (i, 2)) := rfl
    have h3 : sylvesterTenGraph.IsLink (i, 3) (some (i, 1)) (some (i, 2)) := rfl
    exact h4.not_isBridge_of_isLink_of_ne h3 (by simp)

/-- `sylvesterTenGraph` has exactly `3` bridges. -/
theorem sylvesterTenGraph_ncard_bridgeSet : sylvesterTenGraph.bridgeSet.ncard = 3 := by
  rw [sylvesterTenGraph_bridgeSet_eq, Set.ncard_coe_finset]
  decide

/-- **Sharpness of the Two-Bridge Bound (`sylvesterTenGraph`)**: the 10-vertex 3-bridge cubic
loopless multigraph `sylvesterTenGraph` has no perfect matching. -/
theorem not_exists_isPerfectMatching_sylvesterTenGraph :
    ¬ ∃ M, sylvesterTenGraph.IsPerfectMatching M := by
  rintro ⟨M, hM⟩
  obtain ⟨hMm, hMc⟩ := isPerfectMatching_def.mp hM
  have hbridge_in_M : ∀ i : Fin 3, (⟨(i, 0), Set.mem_univ _⟩ : E(sylvesterTenGraph)) ∈ M := by
    intro i
    by_contra hnotM
    let L := sylvesterTenGraph.induce (sylvesterLobe i)
    let ML : Set E(L) := {e : E(L) | (⟨e.1, Set.mem_univ _⟩ : E(sylvesterTenGraph)) ∈ M}
    have hle : L ≤ sylvesterTenGraph := sylvesterTenGraph.induce_le (Set.subset_univ _)
    have hML : L.IsPerfectMatching ML := by
      refine isPerfectMatching_def.mpr ⟨isMatching_def.mpr
        ⟨fun e _ x hl ↦ sylvesterTenGraph.not_isLoopAt e.1 x (hl.mono hle), ?_⟩, ?_⟩
      · intro e he f hf hef x ⟨hex, hfx⟩
        have heq := hMm.eq_of_inc (e := ⟨e.1, Set.mem_univ _⟩) (f := ⟨f.1, Set.mem_univ _⟩)
          he hf (hex.mono hle) (hfx.mono hle)
        exact hef (Subtype.ext (Subtype.mk.inj heq))
      · intro u
        obtain ⟨e, heM, w, huw⟩ := hMc ⟨u.1, Set.mem_univ _⟩
        have hwL : w ∈ sylvesterLobe i := by_contra fun hw_out ↦ by
          have he_cut : e.1 ∈ sylvesterTenGraph.edgeCut (sylvesterLobe i) :=
            mem_edgeCut_iff.mpr ⟨u.1, w, huw, u.2, hw_out⟩
          rw [edgeCut_sylvesterLobe i, Set.mem_singleton_iff] at he_cut
          exact hnotM ((Subtype.ext he_cut : e = ⟨(i, 0), Set.mem_univ _⟩) ▸ heM)
        have huwL : L.IsLink e.1 u.1 w := ⟨huw, u.2, hwL⟩
        exact ⟨⟨e.1, huwL.edge_mem⟩, heM, huwL.inc_left⟩
    have : Finite V(L) := (Set.toFinite (sylvesterLobe i)).to_subtype
    have heven := hML.even_ncard_vertexSet
    have hcardL : V(L).ncard = 3 := by
      have himg : V(L) = (fun j : Fin 3 ↦ some (i, j)) '' Set.univ := by
        ext u; simp [L, sylvesterLobe, eq_comm]
      rw [himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Option.some.inj h)).2),
        Set.ncard_univ, Nat.card_eq_fintype_card]
      rfl
    exact absurd (hcardL ▸ heven) (by decide)
  have h0 : sylvesterTenGraph.Inc (0, 0) none := ⟨some (0, 0), rfl⟩
  have h1 : sylvesterTenGraph.Inc (1, 0) none := ⟨some (1, 0), rfl⟩
  exact absurd (congrArg Subtype.val (hMm.eq_of_inc (hbridge_in_M 0) (hbridge_in_M 1) h0 h1))
    (by decide)

end SylvesterTenGraph

end Graph
