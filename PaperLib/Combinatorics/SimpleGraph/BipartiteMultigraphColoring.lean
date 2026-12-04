module

public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import PaperLib.Combinatorics.Graph.Bipartite

import TauCeti.Combinatorics.Graph.Matching.Coloring
import TauCeti.Combinatorics.Graph.Matching.Regular

/-!
# König's Line-Coloring Theorem for Finite Bipartite Multigraphs

This module proves König's line-coloring theorem (1916) for finite bipartite multigraphs
`G : Graph α β`: every finite-edge bipartite multigraph admits a proper `k`-edge coloring
whenever every vertex has incidence count at most `k`, and in particular its chromatic index
`G.lineGraph.chromaticNumber` equals its maximum incidence count `G.maxIncidenceCount`.

For finite-vertex bipartitions `G.IsBipartition L R`, the coloring is constructed by embedding `G`
into a `k`-regular bipartite multigraph (`Graph.IsBipartition.exists_isRegularCompletion`),
decomposing that completion into `k` disjoint perfect matchings
(`Graph.IsBipartition.exists_perfectMatching_decomposition`), converting the matching partition
into a proper `k`-edge coloring (`Graph.nonempty_edgeColoring_iff_exists_matchings`), and
restricting back to `G`. For arbitrary-cardinality displayed bipartitions `G.IsBipartiteWith A B`
and `G.IsBipartite` with `[Finite E(G)]` (without requiring `[Finite V(G)]`), isolated vertices
are removed by inducing on the finite set of non-isolated vertices before lifting the coloring
back to `G`. The empty multigraph `⊥` (with `V(G) = ∅` and `G.maxIncidenceCount = 0`) and
edgeless multigraphs (`k = 0`) are handled uniformly.

## Main declarations

* `Graph.IsBipartition.nonempty_edgeColoring_of_incidenceCount_le`: König's edge-coloring theorem
  for a finite bipartition `G.IsBipartition L R`.
* `Graph.IsBipartiteWith.nonempty_edgeColoring_of_incidenceCount_le`: König's edge-coloring
  theorem for any finite-edge multigraph with displayed bipartition `G.IsBipartiteWith A B`.
* `Graph.IsBipartite.nonempty_edgeColoring_of_incidenceCount_le`,
  `Graph.IsBipartite.nonempty_edgeColoring_fin_iff`: unpacked existence and threshold
  characterizations for `G.IsBipartite`.
* `Graph.IsBipartite.nonempty_edgeColoring_maxIncidenceCount`: every finite-edge bipartite
  multigraph admits a proper edge coloring with `G.maxIncidenceCount` colors.
* `Graph.IsBipartite.chromaticNumber_lineGraph_le_maxIncidenceCount`,
  `Graph.IsBipartite.chromaticNumber_lineGraph_eq_maxIncidenceCount`: König's chromatic-index
  equality `G.lineGraph.chromaticNumber = G.maxIncidenceCount`.
* **Witnesses**: `Graph.bipartiteDoubleEdgePath`, `Graph.witness_banana_three_konig`,
  `Graph.witness_bipartiteDoubleEdgePath_konig`, `Graph.witness_bot_empty_konig`, and
  `Graph.witness_fatTriangle_not_konig`.
-/

public section

open Set
open scoped Graph

namespace Graph

section KoenigLineColoring

variable {α : Type*} {β : Type*} {G : Graph α β}

private theorem finite_nonIsolatedVertices (G : Graph α β) [Finite E(G)] :
    {x : α | ∃ e : E(G), G.Inc e.1 x}.Finite := by
  have hsub : {x : α | ∃ e : E(G), G.Inc e.1 x} = ⋃ e : E(G), {x : α | G.Inc e.1 x} := by
    ext x
    simp
  rw [hsub]
  refine Set.finite_iUnion fun e ↦ ?_
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.2
  refine ((Set.finite_singleton v).insert u).subset fun x hx ↦ ?_
  rcases hx.eq_or_eq_of_isLink huv with rfl | rfl <;> simp

private theorem incidenceCount_le_natCard_edgeSet [Finite E(G)] (x : α) :
    G.incidenceCount x ≤ Nat.card E(G) := by
  rw [G.incidenceCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective (Set.inclusion (G.incidenceSet_subset_edgeSet x))
    (Set.inclusion_injective _)

private theorem incidenceCount_le_maxIncidenceCount_of_finite_edges [Finite E(G)] (x : α) :
    G.incidenceCount x ≤ G.maxIncidenceCount := by
  by_cases hx : x ∈ V(G)
  · rw [G.maxIncidenceCount_def]
    refine le_csSup ⟨Nat.card E(G), ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨y, _, rfl⟩
    exact G.incidenceCount_le_natCard_edgeSet y
  · have hemp : G.incidenceSet x = ∅ := by
      ext e
      simp only [mem_incidenceSet, mem_empty_iff_false, iff_false]
      exact fun h ↦ hx h.vertex_mem
    rw [G.incidenceCount_def, hemp, Set.ncard_empty]
    exact Nat.zero_le _

private theorem exists_incidenceCount_eq_maxIncidenceCount_of_finite_edges [Finite E(G)]
    (hne : V(G).Nonempty) :
    ∃ x ∈ V(G), G.incidenceCount x = G.maxIncidenceCount := by
  have himg_fin : (G.incidenceCount '' V(G)).Finite := by
    refine (Set.finite_le_nat (Nat.card E(G))).subset ?_
    rintro _ ⟨y, _, rfl⟩
    exact G.incidenceCount_le_natCard_edgeSet y
  have hn_mem : G.maxIncidenceCount ∈ G.incidenceCount '' V(G) := by
    rw [G.maxIncidenceCount_def]
    exact (hne.image G.incidenceCount).csSup_mem himg_fin
  obtain ⟨x, hx, hmax⟩ := hn_mem
  exact ⟨x, hx, hmax⟩

/-- **König's Line-Coloring Theorem (finite bipartition form)**: every finite-edge multigraph
with a finite bipartition `(L, R)` whose vertex incidence counts are at most `k` admits a proper
`k`-edge coloring. -/
theorem IsBipartition.nonempty_edgeColoring_of_incidenceCount_le
    {L R : Finset V(G)} [Finite E(G)] (hLR : G.IsBipartition L R) {k : ℕ}
    (hk : ∀ x ∈ V(G), G.incidenceCount x ≤ k) :
    Nonempty (G.EdgeColoring (Fin k)) := by
  obtain ⟨G', L', R', hC⟩ := hLR.exists_isRegularCompletion hk
  have : Finite E(G') := hC.finite_edgeSet
  obtain ⟨M, hM, hdisj, hcover⟩ :=
    hC.isBipartition.exists_perfectMatching_decomposition hC.isRegularOfDegree
  have : G'.Loopless := hC.isBipartition.loopless
  have hc : Nonempty (G'.EdgeColoring (Fin k)) :=
    nonempty_edgeColoring_iff_exists_matchings.mpr
      ⟨M, fun i ↦ (isPerfectMatching_def.mp (hM i)).1, hdisj, hcover⟩
  exact hc.map hC.restrictEdgeColoring

/-- **König's Line-Coloring Theorem (displayed bipartition form)**: every finite-edge multigraph
with a displayed bipartition `(A, B)` whose vertex incidence counts are at most `k` admits a
proper `k`-edge coloring, without requiring finiteness of `V(G)`. -/
theorem IsBipartiteWith.nonempty_edgeColoring_of_incidenceCount_le
    [Finite E(G)] {A B : Set α} (h : G.IsBipartiteWith A B) {k : ℕ}
    (hk : ∀ x ∈ V(G), G.incidenceCount x ≤ k) :
    Nonempty (G.EdgeColoring (Fin k)) := by
  let S : Set α := {x : α | ∃ e : E(G), G.Inc e.1 x}
  have hS : S ⊆ V(G) := fun x ⟨_, he⟩ ↦ he.vertex_mem
  let G' : Graph α β := G.induce S
  have hG'le : G' ≤ G := G.induce_le hS
  have hV' : Finite V(G') := Set.finite_coe_iff.mpr (finite_nonIsolatedVertices G)
  have hE' : E(G') = E(G) := by
    refine Set.ext fun e ↦ ⟨fun he ↦ hG'le.edgeSet_mono he, fun he ↦ ?_⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    have hxS : x ∈ S := ⟨⟨e, he⟩, hxy.inc_left⟩
    have hyS : y ∈ S := ⟨⟨e, he⟩, hxy.inc_right⟩
    exact IsLink.edge_mem (G := G') ⟨hxy, hxS, hyS⟩
  have hEfin : E(G).Finite := Set.finite_coe_iff.mp (inferInstance : Finite E(G))
  have : Finite E(G') := Set.finite_coe_iff.mpr (hE' ▸ hEfin)
  obtain ⟨L, R, hLR⟩ := isBipartite_iff_exists_isBipartition.mp (h.induce hS).isBipartite
  have hk' : ∀ x ∈ V(G'), G'.incidenceCount x ≤ k := fun x hx ↦ by
    have hle : G'.incidenceCount x ≤ G.incidenceCount x := by
      rw [G'.incidenceCount_def, G.incidenceCount_def]
      exact Set.ncard_le_ncard (fun _ he ↦ he.mono hG'le) (G.finite_incidenceSet x)
    exact hle.trans (hk x (hS hx))
  obtain ⟨c'⟩ := hLR.nonempty_edgeColoring_of_incidenceCount_le hk'
  have hEsub : E(G) ⊆ E(G') := hE'.ge
  refine ⟨EdgeColoring.mk (fun e ↦ c' ⟨e.1, hEsub e.2⟩) ?_⟩
  intro e f x hef hex hfx heq
  have hxS : x ∈ S := ⟨e, hex⟩
  have hinc' : ∀ {g : E(G)}, G.Inc g.1 x → G'.Inc g.1 x := by
    intro g ⟨y, hgy⟩
    exact ⟨y, hgy, hxS, ⟨g, hgy.inc_right⟩⟩
  have hnef : (⟨e.1, hEsub e.2⟩ : E(G')) ≠ ⟨f.1, hEsub f.2⟩ :=
    fun hsub ↦ hef (Subtype.ext (congrArg (fun g : E(G') ↦ (g : β)) hsub))
  exact c'.ne_of_inc hnef (hinc' hex) (hinc' hfx) heq

/-- **König's Line-Coloring Theorem (bipartiteness predicate form)**: every finite-edge bipartite
multigraph whose vertex incidence counts are at most `k` admits a proper `k`-edge coloring. -/
theorem IsBipartite.nonempty_edgeColoring_of_incidenceCount_le
    [Finite E(G)] (hG : G.IsBipartite) {k : ℕ}
    (hk : ∀ x ∈ V(G), G.incidenceCount x ≤ k) :
    Nonempty (G.EdgeColoring (Fin k)) := by
  rw [isBipartite_def] at hG
  obtain ⟨_, _, hAB⟩ := hG
  exact hAB.nonempty_edgeColoring_of_incidenceCount_le hk

/-- **König's Line-Coloring Threshold**: a finite-edge bipartite multigraph admits a proper
`k`-edge coloring if and only if every vertex has incidence count at most `k`. -/
theorem IsBipartite.nonempty_edgeColoring_fin_iff [Finite E(G)]
    (hG : G.IsBipartite) {k : ℕ} :
    Nonempty (G.EdgeColoring (Fin k)) ↔ ∀ x ∈ V(G), G.incidenceCount x ≤ k :=
  ⟨fun ⟨c⟩ x _ ↦ by simpa using c.incidenceCount_le_card x,
    hG.nonempty_edgeColoring_of_incidenceCount_le⟩

/-- Every finite-edge bipartite multigraph admits a proper edge coloring with
`G.maxIncidenceCount` colors. -/
theorem IsBipartite.nonempty_edgeColoring_maxIncidenceCount [Finite E(G)]
    (hG : G.IsBipartite) :
    Nonempty (G.EdgeColoring (Fin G.maxIncidenceCount)) :=
  hG.nonempty_edgeColoring_of_incidenceCount_le
    fun x _ ↦ incidenceCount_le_maxIncidenceCount_of_finite_edges x

/-- The chromatic number of the line graph of a finite-edge bipartite multigraph is at most its
maximum incidence count `G.maxIncidenceCount`. -/
theorem IsBipartite.chromaticNumber_lineGraph_le_maxIncidenceCount [Finite E(G)]
    (hG : G.IsBipartite) :
    G.lineGraph.chromaticNumber ≤ (G.maxIncidenceCount : ℕ∞) :=
  SimpleGraph.Colorable.chromaticNumber_le hG.nonempty_edgeColoring_maxIncidenceCount

/-- **König's Line-Coloring Theorem (Chromatic-Index Equality)**: for every finite-edge bipartite
multigraph `G : Graph α β`, the chromatic number of `G.lineGraph` equals `G.maxIncidenceCount`.
In particular, when `V(G) = ∅`, `G = ⊥` and both sides equal `0`. -/
theorem IsBipartite.chromaticNumber_lineGraph_eq_maxIncidenceCount [Finite E(G)]
    (hG : G.IsBipartite) :
    G.lineGraph.chromaticNumber = (G.maxIncidenceCount : ℕ∞) := by
  refine le_antisymm hG.chromaticNumber_lineGraph_le_maxIncidenceCount ?_
  by_cases hne : V(G).Nonempty
  · obtain ⟨x, _, hmax⟩ := exists_incidenceCount_eq_maxIncidenceCount_of_finite_edges hne
    rw [← hmax]
    exact G.incidenceCount_le_chromaticNumber_lineGraph x
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hbot : G = ⊥ := Graph.ext (by rw [hne, Graph.vertexSet_bot]) fun e x y ↦
      ⟨fun he ↦ absurd he.left_mem (hne ▸ Set.notMem_empty x),
        fun he ↦ absurd he.left_mem (Graph.vertexSet_bot (α := α) (β := β) ▸ Set.notMem_empty x)⟩
    have : IsEmpty E(G) := ⟨fun e ↦ by
      have : (e : β) ∈ E(G) := e.2
      simp [hbot] at this⟩
    rw [maxIncidenceCount_def, hne, Set.image_empty, csSup_empty,
      SimpleGraph.chromaticNumber_eq_zero_of_isEmpty]
    simp

end KoenigLineColoring

/-! ### Concrete Witnesses and Non-Bipartite Sharpness -/

section Witnesses

/-- A 3-vertex non-regular, non-simple bipartite multigraph on `Fin 3` with two parallel edges
`0, 1` joining vertices `0` and `1` and one edge `2` joining vertices `1` and `2`, giving vertex
degrees `2, 3, 1`. -/
@[expose] def bipartiteDoubleEdgePath : Graph (Fin 3) (Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (e ≠ 2 ∧ s(x, y) = s(0, 1)) ∨ (e = 2 ∧ s(x, y) = s(1, 2))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨_, h₁⟩ | ⟨rfl, h₁⟩ <;> rcases h₂ with ⟨h₂n, h₂⟩ | ⟨h₂e, h₂⟩
    · have := Sym2.eq_iff.mp (h₁.trans h₂.symm)
      tauto
    · exact absurd h₂e (by assumption)
    · exact absurd rfl h₂n
    · have := Sym2.eq_iff.mp (h₁.trans h₂.symm)
      tauto
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ by
      fin_cases e
      · exact ⟨0, 1, Or.inl ⟨by decide, rfl⟩⟩
      · exact ⟨0, 1, Or.inl ⟨by decide, rfl⟩⟩
      · exact ⟨1, 2, Or.inr ⟨rfl, rfl⟩⟩,
    fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Vertex set of `Graph.bipartiteDoubleEdgePath`. -/
@[simp]
theorem bipartiteDoubleEdgePath_vertexSet : V(bipartiteDoubleEdgePath) = Set.univ :=
  rfl

/-- Edge set of `Graph.bipartiteDoubleEdgePath`. -/
@[simp]
theorem bipartiteDoubleEdgePath_edgeSet : E(bipartiteDoubleEdgePath) = Set.univ :=
  rfl

/-- Link characterization of `Graph.bipartiteDoubleEdgePath`. -/
@[simp]
theorem bipartiteDoubleEdgePath_isLink (e x y : Fin 3) :
    bipartiteDoubleEdgePath.IsLink e x y ↔
      (e ≠ 2 ∧ s(x, y) = s(0, 1)) ∨ (e = 2 ∧ s(x, y) = s(1, 2)) :=
  Iff.rfl

/-- Positive witness on a 2-vertex banana multigraph with 3 parallel edges: `G` is bipartite yet
non-simple, and attains `G.lineGraph.chromaticNumber = 3 = G.maxIncidenceCount`, while admitting
no proper `2`-edge coloring. -/
theorem witness_banana_three_konig :
    let G : Graph Bool (Fin 3) := Graph.banana false true Set.univ
    G.IsBipartite ∧ ¬ G.Simple ∧ G.maxIncidenceCount = 3 ∧
      G.lineGraph.chromaticNumber = 3 ∧ Nonempty (G.EdgeColoring (Fin 3)) ∧
      ¬ Nonempty (G.EdgeColoring (Fin 2)) := by
  dsimp only
  let G : Graph Bool (Fin 3) := Graph.banana false true Set.univ
  have hbip : G.IsBipartite := isBipartite_banana Bool.false_ne_true Set.univ
  have hnsim : ¬ G.Simple := by
    intro hS
    have h0 : G.IsLink 0 false true := by simp [G]
    have h1 : G.IsLink 1 false true := by simp [G]
    exact (by decide : (0 : Fin 3) ≠ 1) (hS.eq_of_isLink h0 h1)
  have hinc_f : G.incidenceCount false = 3 := by
    rw [incidenceCount_banana_left, Set.ncard_univ, Nat.card_fin]
  have hinc_t : G.incidenceCount true = 3 := by
    have hset : G.incidenceSet true = Set.univ := by
      ext e
      simp [G]
    rw [G.incidenceCount_def, hset, Set.ncard_univ, Nat.card_fin]
  have hmax : G.maxIncidenceCount = 3 := by
    refine le_antisymm ?_ ?_
    · refine G.maxIncidenceCount_le_iff.mpr fun x _ ↦ ?_
      cases x
      · exact hinc_f.le
      · exact hinc_t.le
    · exact hinc_f.symm.le.trans (G.incidenceCount_le_maxIncidenceCount false)
  have hchi : G.lineGraph.chromaticNumber = 3 := by
    rw [hbip.chromaticNumber_lineGraph_eq_maxIncidenceCount, hmax]
    rfl
  have hcol : Nonempty (G.EdgeColoring (Fin 3)) := by
    simpa [hmax] using hbip.nonempty_edgeColoring_maxIncidenceCount
  have hncol : ¬ Nonempty (G.EdgeColoring (Fin 2)) := by
    rintro ⟨c⟩
    have hle := c.incidenceCount_le_card false
    rw [hinc_f, Nat.card_fin] at hle
    omega
  exact ⟨hbip, hnsim, hmax, hchi, hcol, hncol⟩

/-- Positive witness on `Graph.bipartiteDoubleEdgePath`: a non-regular, non-simple bipartite
multigraph with vertex degrees `2, 3, 1` whose chromatic index equals `3 = maxIncidenceCount`. -/
theorem witness_bipartiteDoubleEdgePath_konig :
    bipartiteDoubleEdgePath.IsBipartite ∧ ¬ bipartiteDoubleEdgePath.Simple ∧
      bipartiteDoubleEdgePath.incidenceCount 0 = 2 ∧
      bipartiteDoubleEdgePath.incidenceCount 1 = 3 ∧
      bipartiteDoubleEdgePath.incidenceCount 2 = 1 ∧
      bipartiteDoubleEdgePath.maxIncidenceCount = 3 ∧
      bipartiteDoubleEdgePath.lineGraph.chromaticNumber = 3 ∧
      Nonempty (bipartiteDoubleEdgePath.EdgeColoring (Fin 3)) ∧
      ¬ Nonempty (bipartiteDoubleEdgePath.EdgeColoring (Fin 2)) := by
  have hbip : bipartiteDoubleEdgePath.IsBipartite := by
    rw [isBipartite_def]
    refine ⟨{0, 2}, {1}, ?_, ?_, ?_⟩
    · simp [Set.disjoint_left]
    · intro x _
      fin_cases x <;> simp
    · intro e x y he
      simp only [bipartiteDoubleEdgePath_isLink] at he
      rcases he with ⟨_, hxy⟩ | ⟨_, hxy⟩
      · rw [Sym2.eq_iff] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rw [Sym2.eq_iff] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hnsim : ¬ bipartiteDoubleEdgePath.Simple := by
    intro hS
    have h0 : bipartiteDoubleEdgePath.IsLink 0 0 1 := by simp
    have h1 : bipartiteDoubleEdgePath.IsLink 1 0 1 := by simp
    exact (by decide : (0 : Fin 3) ≠ 1) (hS.eq_of_isLink h0 h1)
  have hinc0 : bipartiteDoubleEdgePath.incidenceCount 0 = 2 := by
    rw [bipartiteDoubleEdgePath.incidenceCount_def]
    have hset : bipartiteDoubleEdgePath.incidenceSet 0 =
        (↑({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
      ext e
      simp only [mem_incidenceSet, Inc, bipartiteDoubleEdgePath_isLink, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, ⟨hne, _⟩ | ⟨rfl, hxy⟩⟩
        · fin_cases e <;> simp at hne ⊢
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨h01, _⟩ | ⟨h02, _⟩
          · exact absurd h01 (by decide)
          · exact absurd h02 (by decide)
      · rintro (rfl | rfl)
        · exact ⟨1, Or.inl ⟨by decide, rfl⟩⟩
        · exact ⟨1, Or.inl ⟨by decide, rfl⟩⟩
    rw [hset, Set.ncard_coe_finset]
    decide
  have hinc1 : bipartiteDoubleEdgePath.incidenceCount 1 = 3 := by
    rw [bipartiteDoubleEdgePath.incidenceCount_def]
    have hset : bipartiteDoubleEdgePath.incidenceSet 1 = Set.univ := by
      ext e
      simp only [mem_incidenceSet, Set.mem_univ, iff_true]
      fin_cases e
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨2, by simp⟩
    rw [hset, Set.ncard_univ, Nat.card_fin]
  have hinc2 : bipartiteDoubleEdgePath.incidenceCount 2 = 1 := by
    rw [bipartiteDoubleEdgePath.incidenceCount_def]
    have hset : bipartiteDoubleEdgePath.incidenceSet 2 = {2} := by
      ext e
      simp only [mem_incidenceSet, Inc, bipartiteDoubleEdgePath_isLink, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, ⟨_, hxy⟩ | ⟨rfl, _⟩⟩
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨h20, _⟩ | ⟨h21, _⟩
          · exact absurd h20 (by decide)
          · exact absurd h21 (by decide)
        · rfl
      · rintro rfl
        exact ⟨1, Or.inr ⟨rfl, Sym2.eq_swap⟩⟩
    rw [hset, Set.ncard_singleton]
  have hmax : bipartiteDoubleEdgePath.maxIncidenceCount = 3 := by
    refine le_antisymm ?_ ?_
    · refine bipartiteDoubleEdgePath.maxIncidenceCount_le_iff.mpr fun x _ ↦ ?_
      fin_cases x <;> simp [hinc0, hinc1, hinc2]
    · exact hinc1.symm.le.trans (bipartiteDoubleEdgePath.incidenceCount_le_maxIncidenceCount 1)
  have hchi : bipartiteDoubleEdgePath.lineGraph.chromaticNumber = 3 := by
    rw [hbip.chromaticNumber_lineGraph_eq_maxIncidenceCount, hmax]
    rfl
  have hcol : Nonempty (bipartiteDoubleEdgePath.EdgeColoring (Fin 3)) := by
    simpa [hmax] using hbip.nonempty_edgeColoring_maxIncidenceCount
  have hncol : ¬ Nonempty (bipartiteDoubleEdgePath.EdgeColoring (Fin 2)) := by
    rintro ⟨c⟩
    have hle := c.incidenceCount_le_card 1
    rw [hinc1, Nat.card_fin] at hle
    omega
  exact ⟨hbip, hnsim, hinc0, hinc1, hinc2, hmax, hchi, hcol, hncol⟩

/-- Empty-graph boundary witness: `(⊥ : Graph Empty Empty)` is bipartite with
`maxIncidenceCount = 0`, `lineGraph.chromaticNumber = 0`, and admits a `0`-edge coloring. -/
theorem witness_bot_empty_konig :
    let G : Graph Empty Empty := ⊥
    G.IsBipartite ∧ G.maxIncidenceCount = 0 ∧ G.lineGraph.chromaticNumber = 0 ∧
      Nonempty (G.EdgeColoring (Fin 0)) := by
  dsimp only
  let G : Graph Empty Empty := ⊥
  have hbip : G.IsBipartite := isBipartite_bot
  have hmax : G.maxIncidenceCount = 0 := by
    simp [G, maxIncidenceCount_def]
  have hchi : G.lineGraph.chromaticNumber = 0 := by
    rw [hbip.chromaticNumber_lineGraph_eq_maxIncidenceCount, hmax]
    simp
  have hcol : Nonempty (G.EdgeColoring (Fin 0)) := by
    simpa [hmax] using hbip.nonempty_edgeColoring_maxIncidenceCount
  exact ⟨hbip, hmax, hchi, hcol⟩

/-- Non-bipartite sharpness witness: `Graph.fatTriangle` is not bipartite and strictly violates
König's equality, satisfying `maxIncidenceCount = 4 < 6 = chromaticNumber` and admitting no
proper `4`-edge coloring. -/
theorem witness_fatTriangle_not_konig :
    ¬ Graph.fatTriangle.IsBipartite ∧
      (Graph.fatTriangle.maxIncidenceCount : ℕ∞) < Graph.fatTriangle.lineGraph.chromaticNumber ∧
      ¬ Nonempty (Graph.fatTriangle.EdgeColoring (Fin Graph.fatTriangle.maxIncidenceCount)) := by
  have hnbip : ¬ Graph.fatTriangle.IsBipartite := by
    intro hbip
    have h01 : Graph.fatTriangle.IsLink (2, 0) 0 1 := by simp
    have h12 : Graph.fatTriangle.IsLink (0, 0) 1 2 := by simp
    have h20 : Graph.fatTriangle.IsLink (1, 0) 2 0 := by simp
    let p : Graph.fatTriangle.Walk 0 0 :=
      Walk.cons (2, 0) h01 (Walk.cons (0, 0) h12 (Walk.cons (1, 0) h20 .nil))
    have hev : Even p.length := hbip.even_length_closed_walk p
    have hlen : p.length = 3 := by simp [p]
    rw [hlen] at hev
    obtain ⟨m, hm⟩ := hev
    omega
  obtain ⟨hmax, _, hchi, _⟩ := fatTriangle_shannon_sharp
  have hlt : (Graph.fatTriangle.maxIncidenceCount : ℕ∞) <
      Graph.fatTriangle.lineGraph.chromaticNumber := by
    rw [hmax, hchi]
    decide
  have hncol : ¬ Nonempty
      (Graph.fatTriangle.EdgeColoring (Fin Graph.fatTriangle.maxIncidenceCount)) := by
    rintro ⟨c⟩
    have hle : Graph.fatTriangle.lineGraph.chromaticNumber ≤
        (Graph.fatTriangle.maxIncidenceCount : ℕ∞) :=
      SimpleGraph.Colorable.chromaticNumber_le ⟨c⟩
    exact absurd (hlt.trans_le hle) (lt_irrefl _)
  exact ⟨hnbip, hlt, hncol⟩

end Witnesses

end Graph
