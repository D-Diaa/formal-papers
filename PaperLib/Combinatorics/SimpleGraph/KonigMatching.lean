module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import PaperLib.Combinatorics.Graph.Bipartite
import TauCeti.Combinatorics.Graph.Matching.VertexCover

/-!
# Kőnig–Egerváry Theorem for Simple Graphs

This module proves the Kőnig–Egerváry min-max theorem for finite bipartite simple graphs,
bridging Mathlib's `SimpleGraph.vertexCoverNum` with `SimpleGraph.maxMatchingSize` (from
`PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph`) via the capacitated multigraph
matching theorem (`Graph.IsBipartition.exists_isCapacitatedMatching_sum_eq_vertexCoverNum`) in
`TauCeti.Combinatorics.Graph.Matching.VertexCover`:

1. **Finite vertex cover realizations**: on a finite vertex type, `(G.vertexCoverNum.toNat : ℕ∞) =
   G.vertexCoverNum` and `G.vertexCoverNum.toNat` is attained by a `Finset V` vertex cover.
2. **Weak duality**: for an arbitrary simple graph, every finite matching `M : Finset (Sym2 V)`
   has cardinality at most `C.encard` for any vertex cover `C : Set V`; in particular, for finite
   graphs `G.maxMatchingSize ≤ G.vertexCoverNum.toNat`.
3. **Kőnig–Egerváry theorem**: for any finite bipartite simple graph `G`,
   `(G.maxMatchingSize : ℕ∞) = G.vertexCoverNum` and `G.maxMatchingSize = G.vertexCoverNum.toNat`,
   yielding both a `Finset V` vertex cover of cardinality `G.maxMatchingSize` and a matching/cover
   pair `(M, C)` with `M.card = C.card`.
4. **Non-vacuity and sharpness witnesses**: `cycleGraph 4` is bipartite with
   `maxMatchingSize = 2 = vertexCoverNum.toNat`, while the non-bipartite triangle
   `⊤ : SimpleGraph (Fin 3)` exhibits the gap `maxMatchingSize = 1 < 2 = vertexCoverNum.toNat`.

## Main declarations

- `SimpleGraph.coe_toNat_vertexCoverNum`,
  `SimpleGraph.exists_finset_isVertexCover_card_eq_vertexCoverNum`.
- `SimpleGraph.IsMatchingSet.card_le_encard_of_isVertexCover`,
  `SimpleGraph.IsMatchingSet.card_le_card_of_isVertexCover`,
  `SimpleGraph.maxMatchingSize_le_vertexCoverNum`,
  `SimpleGraph.maxMatchingSize_le_toNat_vertexCoverNum`.
- `SimpleGraph.IsBipartite.maxMatchingSize_eq_vertexCoverNum`,
  `SimpleGraph.IsBipartite.maxMatchingSize_eq_toNat_vertexCoverNum`,
  `SimpleGraph.IsBipartite.exists_finset_isVertexCover_card_eq_maxMatchingSize`,
  `SimpleGraph.IsBipartite.exists_isMatchingSet_and_isVertexCover_card_eq`.
- `SimpleGraph.cycleGraph_four_konig_witness`,
  `SimpleGraph.completeGraph_fin_three_konig_sharpness`.
-/

@[expose] public section

namespace SimpleGraph

section

variable {V : Type*}

private lemma isMatchingSet_map_of_isMatching_ofSimpleGraph {G : SimpleGraph V}
    {S : Finset (Graph.ofSimpleGraph G).edgeSet}
    (hS : (Graph.ofSimpleGraph G).IsMatching (S : Set (Graph.ofSimpleGraph G).edgeSet)) :
    G.IsMatchingSet
      ((S.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset (Sym2 V)) : Set (Sym2 V)) := by
  rw [isMatchingSet_iff]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
    exact (Graph.edgeSet_ofSimpleGraph G ▸ e.2 : e.1 ∈ G.edgeSet)
  · intro p₁ hp₁ p₂ hp₂ hpne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨e₁, he₁S, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨e₂, he₂S, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp₂)
    have hene : e₁ ≠ e₂ := fun h ↦ hpne (congrArg Subtype.val h)
    have hinc : ∀ (e : (Graph.ofSimpleGraph G).edgeSet),
        v ∈ e.1 → (Graph.ofSimpleGraph G).Inc e.1 v := by
      rintro ⟨p, hp⟩ hvp
      have hpG : p ∈ G.edgeSet := Graph.edgeSet_ofSimpleGraph G ▸ hp
      induction p using Sym2.ind with | _ a b =>
      have hlink : (Graph.ofSimpleGraph G).IsLink s(a, b) a b := by
        rw [Graph.ofSimpleGraph_isLink]
        exact ⟨rfl, hpG⟩
      rcases Sym2.mem_iff.mp hvp with rfl | rfl
      · exact hlink.inc_left
      · exact hlink.inc_right
    exact (Graph.isMatching_def.mp hS).2 e₁ he₁S e₂ he₂S hene v ⟨hinc e₁ hv₁, hinc e₂ hv₂⟩

/-- On a finite vertex type, casting `G.vertexCoverNum.toNat` back to `ℕ∞` recovers
`G.vertexCoverNum`. -/
theorem coe_toNat_vertexCoverNum [Finite V] (G : SimpleGraph V) :
    (G.vertexCoverNum.toNat : ℕ∞) = G.vertexCoverNum :=
  ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite

/-- Every simple graph on a finite vertex type admits a `Finset V` vertex cover attaining
`G.vertexCoverNum.toNat`. -/
theorem exists_finset_isVertexCover_card_eq_vertexCoverNum [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧ C.card = G.vertexCoverNum.toNat := by
  obtain ⟨s, hsnum, hs⟩ := G.vertexCoverNum_exists
  refine ⟨s.toFinite.toFinset, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hs
  · have hcoe : ((s.toFinite.toFinset.card : ℕ) : ℕ∞) = (G.vertexCoverNum.toNat : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hsnum,
        G.coe_toNat_vertexCoverNum]
    exact ENat.natCast_inj.mp hcoe

/-- Weak duality: every finite matching `M` of a simple graph `G` has cardinality at most
`C.encard` for any vertex cover `C` of `G`. -/
theorem IsMatchingSet.card_le_encard_of_isVertexCover {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {C : Set V} (hC : G.IsVertexCover C) :
    (M.card : ℕ∞) ≤ C.encard := by
  have hex : ∀ e : (M : Set (Sym2 V)), ∃ v ∈ C, v ∈ e.1 := by
    rintro ⟨e, heM⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp (hM.1 heM)
    rcases hC huv with huC | hvC
    · exact ⟨u, huC, Sym2.mem_mk_left u v⟩
    · exact ⟨v, hvC, Sym2.mem_mk_right u v⟩
  let f : (M : Set (Sym2 V)) ↪ C :=
    ⟨fun e ↦ ⟨(hex e).choose, (hex e).choose_spec.1⟩, fun e₁ e₂ heq ↦ by
      have hv : (hex e₁).choose = (hex e₂).choose := congrArg Subtype.val heq
      exact Subtype.ext (hM.eq_of_mem e₁.2 e₂.2 (hex e₁).choose_spec.2
        (hv ▸ (hex e₂).choose_spec.2))⟩
  exact (Set.encard_coe_eq_coe_finsetCard M).symm.trans_le f.encard_le

/-- Weak duality for finite vertex covers: every finite matching has cardinality at most that of
any finite vertex cover. -/
theorem IsMatchingSet.card_le_card_of_isVertexCover {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {C : Finset V} (hC : G.IsVertexCover (C : Set V)) :
    M.card ≤ C.card := by
  rw [← ENat.natCast_le_natCast]
  exact (hM.card_le_encard_of_isVertexCover hC).trans_eq (Set.encard_coe_eq_coe_finsetCard C)

/-- Weak duality in `ℕ∞`: the maximum matching size of a finite simple graph is at most its
vertex cover number. -/
theorem maxMatchingSize_le_vertexCoverNum [Fintype V] (G : SimpleGraph V) :
    (G.maxMatchingSize : ℕ∞) ≤ G.vertexCoverNum := by
  obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  obtain ⟨C, hCnum, hC⟩ := G.vertexCoverNum_exists
  rw [← hcard, ← hCnum]
  exact hM.card_le_encard_of_isVertexCover hC

/-- Weak duality in `ℕ`: the maximum matching size of a finite simple graph is at most
`G.vertexCoverNum.toNat`. -/
theorem maxMatchingSize_le_toNat_vertexCoverNum [Fintype V] (G : SimpleGraph V) :
    G.maxMatchingSize ≤ G.vertexCoverNum.toNat := by
  rw [← ENat.natCast_le_natCast, G.coe_toNat_vertexCoverNum]
  exact G.maxMatchingSize_le_vertexCoverNum

/-- **Kőnig–Egerváry theorem** (in `ℕ∞`): for every finite bipartite simple graph `G`, the
maximum matching size equals the vertex cover number. -/
theorem IsBipartite.maxMatchingSize_eq_vertexCoverNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : (G.maxMatchingSize : ℕ∞) = G.vertexCoverNum := by
  classical
  have : Fintype (Graph.ofSimpleGraph G).edgeSet :=
    Fintype.ofFinite (Graph.ofSimpleGraph G).edgeSet
  have hKG : (Graph.ofSimpleGraph G).IsBipartite :=
    (Graph.isBipartite_ofSimpleGraph_iff G).mpr hG
  obtain ⟨L, R, hLR⟩ := Graph.isBipartite_iff_exists_isBipartition.mp hKG
  obtain ⟨x, hxcap, hxsum⟩ := hLR.exists_isCapacitatedMatching_sum_eq_vertexCoverNum
  let S : Finset (Graph.ofSimpleGraph G).edgeSet := Finset.univ.filter fun e ↦ x e ≠ 0
  have hS : (Graph.ofSimpleGraph G).IsMatching (S : Set (Graph.ofSimpleGraph G).edgeSet) :=
    hxcap.supportFinset_isMatching inferInstance
  let M : Finset (Sym2 V) := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hM : G.IsMatchingSet (M : Set (Sym2 V)) :=
    isMatchingSet_map_of_isMatching_ofSimpleGraph hS
  have hMcard : M.card = ∑ e, x e := by
    rw [Finset.card_map, hxcap.sum_eq_card_support]
  have hcongr : (Graph.ofSimpleGraph G).toSimpleGraph.vertexCoverNum = G.vertexCoverNum :=
    vertexCoverNum_congr (Graph.toSimpleGraphOfSimpleGraphIso G)
  refine le_antisymm G.maxMatchingSize_le_vertexCoverNum ?_
  calc
    G.vertexCoverNum = (Graph.ofSimpleGraph G).toSimpleGraph.vertexCoverNum := hcongr.symm
    _ = ((∑ e, x e : ℕ) : ℕ∞) := hxsum.symm
    _ = (M.card : ℕ∞) := by rw [hMcard]
    _ ≤ (G.maxMatchingSize : ℕ∞) := ENat.natCast_le_natCast.mpr hM.card_le_maxMatchingSize

/-- **Kőnig–Egerváry theorem** (in `ℕ`): for every finite bipartite simple graph `G`,
`G.maxMatchingSize = G.vertexCoverNum.toNat`. -/
theorem IsBipartite.maxMatchingSize_eq_toNat_vertexCoverNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : G.maxMatchingSize = G.vertexCoverNum.toNat :=
  ENat.natCast_inj.mp (hG.maxMatchingSize_eq_vertexCoverNum.trans G.coe_toNat_vertexCoverNum.symm)

/-- Every finite bipartite simple graph admits a `Finset V` vertex cover whose cardinality equals
`G.maxMatchingSize`. -/
theorem IsBipartite.exists_finset_isVertexCover_card_eq_maxMatchingSize [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧ C.card = G.maxMatchingSize := by
  obtain ⟨C, hC, hcard⟩ := G.exists_finset_isVertexCover_card_eq_vertexCoverNum
  exact ⟨C, hC, hcard.trans hG.maxMatchingSize_eq_toNat_vertexCoverNum.symm⟩

/-- Every finite bipartite simple graph admits a matching `M : Finset (Sym2 V)` and a vertex
cover `C : Finset V` of equal cardinality. -/
theorem IsBipartite.exists_isMatchingSet_and_isVertexCover_card_eq [Finite V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ (M : Finset (Sym2 V)) (C : Finset V),
      G.IsMatchingSet (M : Set (Sym2 V)) ∧ G.IsVertexCover (C : Set V) ∧ M.card = C.card := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨M, hM, hMcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  obtain ⟨C, hC, hCcard⟩ := hG.exists_finset_isVertexCover_card_eq_maxMatchingSize
  exact ⟨M, C, hM, hC, hMcard.trans hCcard.symm⟩

end

section Witnesses

/-- Non-vacuity witness on `cycleGraph 4`: the 4-cycle is bipartite and attains the
Kőnig–Egerváry equality `maxMatchingSize = 2 = vertexCoverNum.toNat`. -/
theorem cycleGraph_four_konig_witness :
    (cycleGraph 4).IsBipartite ∧
      (cycleGraph 4).maxMatchingSize = 2 ∧
      (cycleGraph 4).vertexCoverNum.toNat = 2 ∧
      (cycleGraph 4).maxMatchingSize = (cycleGraph 4).vertexCoverNum.toNat := by
  have hbip : (cycleGraph 4).IsBipartite := IsBipartite.cycleGraph_of_even ⟨2, rfl⟩
  have hmatch : (cycleGraph 4).maxMatchingSize = 2 := maxMatchingSize_cycleGraph_four.1
  have hvc : (cycleGraph 4).vertexCoverNum.toNat = 2 :=
    hbip.maxMatchingSize_eq_toNat_vertexCoverNum.symm.trans hmatch
  exact ⟨hbip, hmatch, hvc, hbip.maxMatchingSize_eq_toNat_vertexCoverNum⟩

/-- Sharpness witness on `⊤ : SimpleGraph (Fin 3)` ($K_3$): non-bipartiteness allows a strict
gap `maxMatchingSize = 1 < 2 = vertexCoverNum.toNat`. -/
theorem completeGraph_fin_three_konig_sharpness :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite ∧
      (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).vertexCoverNum.toNat = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).maxMatchingSize <
        (⊤ : SimpleGraph (Fin 3)).vertexCoverNum.toNat := by
  have hnbip : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := not_isBipartite_top_fin_three
  have hmatch : (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1 := by
    apply le_antisymm
    · have hle := two_mul_maxMatchingSize_le_card (⊤ : SimpleGraph (Fin 3))
      simp only [Fintype.card_fin] at hle
      omega
    · refine le_maxMatchingSize_of_hasMatchingOfSize
        ⟨{s((0 : Fin 3), 1)}, ?_, Finset.card_singleton _⟩
      rw [isMatchingSet_iff]
      simp
  have hvc : (⊤ : SimpleGraph (Fin 3)).vertexCoverNum.toNat = 2 := by
    have hnum : (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = (2 : ℕ) := by
      rw [← completeGraph_eq_top, vertexCoverNum_top, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin, ← ENat.natCast_one, ← ENat.natCast_sub]
    rw [hnum, ENat.toNat_natCast]
  refine ⟨hnbip, hmatch, hvc, ?_⟩
  omega

end Witnesses

end SimpleGraph
