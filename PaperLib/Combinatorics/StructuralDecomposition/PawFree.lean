module

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import Mathlib.Tactic.FinCases

/-!
# Paw-Free Graphs and Olariu's Characterization

This module develops the theory of **paw-free** simple graphs (graphs forbidding induced copies of
the four-vertex paw graph `SimpleGraph.pawGraph`, consisting of a triangle together with one
pendant edge) and formalizes Olariu's structural characterization theorem (1988) under standard
Lean axioms across arbitrary vertex universes `V : Type*`:

* **Basic predicate and hereditary API**: defines `SimpleGraph.IsPawFree` via
  `SimpleGraph.IsInducedSubgraphFree SimpleGraph.pawGraph`, establishes the `_def`/`_iff`
  characterization, pullback along embeddings and induced subgraphs, isomorphism invariance,
  disjoint-sum characterization `SimpleGraph.isPawFree_sum_iff`, and the explicit four-vertex tuple
  characterization `SimpleGraph.isPawFree_iff_no_four` (via twin-freeness of `pawGraph`).
* **Olariu's Theorem (S. Olariu, *Paw-free graphs*, Inform. Process. Lett. 28 (1988), 53–54)**:
  proves both easy inclusions (`SimpleGraph.CliqueFree.isPawFree` and
  `SimpleGraph.IsCompleteMultipartite.isPawFree`), the connected structure theorem
  `SimpleGraph.Connected.isCompleteMultipartite_of_isPawFree_of_not_cliqueFree_three` (every
  connected paw-free graph containing a triangle is complete multipartite), and the full
  equivalence `SimpleGraph.isPawFree_iff_forall_connectedComponent`: a graph is paw-free if and
  only if every connected component is either triangle-free or complete multipartite.
* **Positive and negative witnesses**: establishes paw-freeness of complete graphs (`⊤`), empty
  graphs (`⊥`), bipartite and `2`-colorable graphs, complete multipartite/bipartite graphs, and
  all cycles `cycleGraph n` for `n ≠ 3` (in particular `cycleGraph 5`), alongside non-paw-freeness
  of `pawGraph` and sharp separation witnesses (`cycleGraph 5`, `⊤` on `Fin 3`, and `K₃ ⊕ K₁`
  on `Fin 4` showing that connectedness is essential in the global dichotomy).

## Main declarations

* `SimpleGraph.IsPawFree`, `SimpleGraph.isPawFree_def`, `SimpleGraph.isPawFree_iff`,
  `SimpleGraph.not_isPawFree_iff`, `SimpleGraph.IsPawFree.of_embedding`,
  `SimpleGraph.IsPawFree.induce`, `SimpleGraph.Iso.isPawFree_iff`,
  `SimpleGraph.isPawFree_iff_no_four`, `SimpleGraph.IsPawFree.not_paw`,
  `SimpleGraph.isPawFree_sum_iff`, `SimpleGraph.instDecidableIsPawFree`
* `SimpleGraph.CliqueFree.isPawFree`, `SimpleGraph.IsBipartite.isPawFree`,
  `SimpleGraph.Colorable.isPawFree`, `SimpleGraph.IsCompleteMultipartite.isPawFree`,
  `SimpleGraph.Connected.isCompleteMultipartite_of_isPawFree_of_not_cliqueFree_three`,
  `SimpleGraph.Connected.isPawFree_iff`, `SimpleGraph.isPawFree_iff_forall_connectedComponent`
* `SimpleGraph.isPawFree_top`, `SimpleGraph.isPawFree_bot`,
  `SimpleGraph.isPawFree_completeMultipartiteGraph`,
  `SimpleGraph.isPawFree_completeBipartiteGraph`,
  `SimpleGraph.isPawFree_cycleGraph_of_ne_three`, `SimpleGraph.isPawFree_cycleGraph_five`,
  `SimpleGraph.not_isPawFree_pawGraph`,
  `SimpleGraph.not_isCompleteMultipartite_cycleGraph_five`,
  `SimpleGraph.not_cliqueFree_three_top_fin_three`,
  `SimpleGraph.exists_isPawFree_not_cliqueFree_not_isCompleteMultipartite`

## Formalization notes

None.
-/

public section

namespace SimpleGraph

variable {V W : Type*}

/-! ### 1. Paw-Free Predicate and Basic API -/

section DefinitionAndAPI

/-- A simple graph `G` is **paw-free** if `SimpleGraph.pawGraph` does not embed into `G` as an
induced subgraph. -/
def IsPawFree (G : SimpleGraph V) : Prop :=
  G.IsInducedSubgraphFree pawGraph

/-- Definitional expansion of `SimpleGraph.IsPawFree`. -/
theorem isPawFree_def (G : SimpleGraph V) :
    G.IsPawFree = G.IsInducedSubgraphFree pawGraph := (rfl)

/-- Logical characterization of `SimpleGraph.IsPawFree`. -/
@[simp, grind =]
theorem isPawFree_iff (G : SimpleGraph V) :
    G.IsPawFree ↔ IsEmpty (pawGraph ↪g G) :=
  isInducedSubgraphFree_iff G pawGraph

/-- A simple graph fails to be paw-free iff `SimpleGraph.pawGraph` embeds into it as an induced
subgraph. -/
theorem not_isPawFree_iff (G : SimpleGraph V) :
    ¬ G.IsPawFree ↔ Nonempty (pawGraph ↪g G) :=
  (isPawFree_iff G).not.trans not_isEmpty_iff

/-- Pulling back along an induced graph embedding preserves paw-freeness. -/
theorem IsPawFree.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (h : H.IsPawFree) (f : G ↪g H) : G.IsPawFree :=
  IsInducedSubgraphFree.of_embedding h f

/-- Every induced subgraph of a paw-free graph is paw-free. -/
theorem IsPawFree.induce {G : SimpleGraph V} (h : G.IsPawFree) (s : Set V) :
    (G.induce s).IsPawFree :=
  h.of_embedding (Embedding.induce s)

/-- Graph isomorphisms preserve and reflect paw-freeness. -/
theorem Iso.isPawFree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsPawFree ↔ H.IsPawFree :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

private lemma twin_free_pawGraph :
    ∀ i j : Fin 4, (∀ k : Fin 4, pawGraph.Adj i k ↔ pawGraph.Adj j k) → i = j := by
  decide

/-- Explicit four-vertex tuple characterization of `SimpleGraph.IsPawFree`: a graph `G` is
paw-free iff no four vertices `a, b, c, d` form a triangle `{a, b, c}` together with a vertex
`d` adjacent to `c` and non-adjacent to both `a` and `b`. Distinctness of the four vertices is
automatic from twin-freeness of `SimpleGraph.pawGraph`. -/
theorem isPawFree_iff_no_four (G : SimpleGraph V) :
    G.IsPawFree ↔
      ¬ ∃ a b c d : V,
        G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ G.Adj c d ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d := by
  rw [isPawFree_iff, ← not_nonempty_iff]
  refine not_congr ⟨fun ⟨f⟩ ↦ ⟨f 0, f 1, f 2, f 3,
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide)⟩, ?_⟩
  rintro ⟨a, b, c, d, hab, hbc, hac, hcd, hnad, hnbd⟩
  have hba := hab.symm
  have hcb := hbc.symm
  have hca := hac.symm
  have hdc := hcd.symm
  have hnda : ¬ G.Adj d a := fun h ↦ hnad h.symm
  have hndb : ¬ G.Adj d b := fun h ↦ hnbd h.symm
  let f : Fin 4 → V | 0 => a | 1 => b | 2 => c | 3 => d
  have hadj : ∀ i j : Fin 4, G.Adj (f i) (f j) ↔ pawGraph.Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [f, SimpleGraph.irrefl, hab, hba, hbc, hcb, hac, hca, hcd, hdc,
        hnad, hnda, hnbd, hndb, true_iff, false_iff] <;> decide
  exact ⟨⟨⟨f, fun i j hij ↦ twin_free_pawGraph i j fun k ↦ by
    rw [← hadj i k, ← hadj j k, hij]⟩, hadj _ _⟩⟩

/-- A paw-free graph contains no triangle `{a, b, c}` with a vertex `d` adjacent to `c` and
non-adjacent to both `a` and `b`. -/
theorem IsPawFree.not_paw {G : SimpleGraph V} (h : G.IsPawFree) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) (hcd : G.Adj c d)
    (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) : False :=
  (isPawFree_iff_no_four G).mp h ⟨a, b, c, d, hab, hbc, hac, hcd, hnad, hnbd⟩

/-- Decidability of paw-freeness on finite graphs with decidable adjacency. -/
instance instDecidableIsPawFree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Decidable G.IsPawFree :=
  decidable_of_iff' _ (isPawFree_iff_no_four G)

/-- A disjoint union `G ⊕g H` is paw-free iff both `G` and `H` are paw-free. -/
theorem isPawFree_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).IsPawFree ↔ G.IsPawFree ∧ H.IsPawFree := by
  refine ⟨fun h ↦ ⟨h.of_embedding Embedding.sumInl, h.of_embedding Embedding.sumInr⟩,
    fun ⟨hG, hH⟩ ↦ (isPawFree_iff_no_four _).mpr ?_⟩
  rintro ⟨a, b, c, d, hab, hbc, hac, hcd, hnad, hnbd⟩
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
    simp only [sum_adj] at hab hbc hac hcd hnad hnbd
  · exact hG.not_paw hab hbc hac hcd hnad hnbd
  · exact hH.not_paw hab hbc hac hcd hnad hnbd

end DefinitionAndAPI

/-! ### 2. Olariu's Characterization Theorem -/

section OlariuTheorem

/-- Every triangle-free (`CliqueFree 3`) graph is paw-free, since `pawGraph` contains a
triangle. -/
theorem CliqueFree.isPawFree {G : SimpleGraph V} (h : G.CliqueFree 3) : G.IsPawFree := by
  rw [isPawFree_iff_no_four]
  rintro ⟨a, b, c, _, hab, hbc, hac, _⟩
  exact (cliqueFree_three_iff_not_hasInducedCycle_three G).mp h
    ((hasInducedCycle_three_iff G).mpr ⟨a, b, c, hab, hbc, hac.symm⟩)

/-- Every bipartite graph is paw-free. -/
theorem IsBipartite.isPawFree {G : SimpleGraph V} (h : G.IsBipartite) : G.IsPawFree :=
  ((cliqueFree_three_iff_not_hasInducedCycle_three G).mpr h.isC3C5Free.1).isPawFree

/-- Every `2`-colorable graph is paw-free. -/
theorem Colorable.isPawFree {G : SimpleGraph V} (h : G.Colorable 2) : G.IsPawFree :=
  ((cliqueFree_three_iff_not_hasInducedCycle_three G).mpr h.isC3C5Free.1).isPawFree

/-- Every complete multipartite graph is paw-free, since non-adjacency is transitive whereas the
paw contains an edge whose endpoints share a common non-neighbor. -/
theorem IsCompleteMultipartite.isPawFree {G : SimpleGraph V} (h : G.IsCompleteMultipartite) :
    G.IsPawFree := by
  rw [isPawFree_iff_no_four]
  rintro ⟨a, b, _, d, hab, _, _, _, hnad, hnbd⟩
  exact not_isCompleteMultipartite_iff_exists_isPathGraph3Compl.mpr
    ⟨d, a, b, hab, fun hda ↦ hnad hda.symm, fun hdb ↦ hnbd hdb.symm⟩ h

private def AdjTwoOfThree (G : SimpleGraph V) (a b c u : V) : Prop :=
  (G.Adj a u ∧ G.Adj b u) ∨ (G.Adj b u ∧ G.Adj c u) ∨ (G.Adj c u ∧ G.Adj a u)

private lemma triangle_adj_second {G : SimpleGraph V} (hpaw : G.IsPawFree) {a b c u : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) (hcu : G.Adj c u) :
    G.Adj a u ∨ G.Adj b u := by
  by_contra h
  push Not at h
  exact hpaw.not_paw hab hbc hca.symm hcu h.1 h.2

private lemma adjTwoOfThree_of_adj_one {G : SimpleGraph V} (hpaw : G.IsPawFree) {a b c u : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : G.Adj a u ∨ G.Adj b u ∨ G.Adj c u) : AdjTwoOfThree G a b c u := by
  rcases hu with hau | hbu | hcu
  · rcases triangle_adj_second hpaw hbc hca hab hau with hbu | hcu
    · exact Or.inl ⟨hau, hbu⟩
    · exact Or.inr (Or.inr ⟨hcu, hau⟩)
  · rcases triangle_adj_second hpaw hca hab hbc hbu with hcu | hau
    · exact Or.inr (Or.inl ⟨hbu, hcu⟩)
    · exact Or.inl ⟨hau, hbu⟩
  · rcases triangle_adj_second hpaw hab hbc hca hcu with hau | hbu
    · exact Or.inr (Or.inr ⟨hcu, hau⟩)
    · exact Or.inr (Or.inl ⟨hbu, hcu⟩)

private lemma adjTwoOfThree_of_walk {G : SimpleGraph V} (hpaw : G.IsPawFree) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∀ {v : V}, G.Walk v a → AdjTwoOfThree G a b c v
  | _, .nil => Or.inr (Or.inl ⟨hab.symm, hca⟩)
  | v, .cons hvw q => by
    have hw := adjTwoOfThree_of_walk hpaw hab hbc hca q
    refine adjTwoOfThree_of_adj_one hpaw hab hbc hca ?_
    rcases hw with ⟨haw, hbw⟩ | ⟨hbw, hcw⟩ | ⟨hcw, haw⟩
    · rcases triangle_adj_second hpaw hab hbw haw.symm hvw.symm with hav | hbv
      · exact Or.inl hav
      · exact Or.inr (Or.inl hbv)
    · rcases triangle_adj_second hpaw hbc hcw hbw.symm hvw.symm with hbv | hcv
      · exact Or.inr (Or.inl hbv)
      · exact Or.inr (Or.inr hcv)
    · rcases triangle_adj_second hpaw hca haw hcw.symm hvw.symm with hcv | hav
      · exact Or.inr (Or.inr hcv)
      · exact Or.inl hav

private lemma exists_common_adj_of_adjTwoOfThree {G : SimpleGraph V} {a b c x z : V}
    (hx : AdjTwoOfThree G a b c x) (hz : AdjTwoOfThree G a b c z) :
    ∃ w : V, G.Adj z w ∧ G.Adj w x := by
  rcases hx with ⟨hax, hbx⟩ | ⟨hbx, hcx⟩ | ⟨hcx, hax⟩ <;>
    rcases hz with ⟨haz, hbz⟩ | ⟨hbz, hcz⟩ | ⟨hcz, haz⟩
  · exact ⟨a, haz.symm, hax⟩
  · exact ⟨b, hbz.symm, hbx⟩
  · exact ⟨a, haz.symm, hax⟩
  · exact ⟨b, hbz.symm, hbx⟩
  · exact ⟨b, hbz.symm, hbx⟩
  · exact ⟨c, hcz.symm, hcx⟩
  · exact ⟨a, haz.symm, hax⟩
  · exact ⟨c, hcz.symm, hcx⟩
  · exact ⟨c, hcz.symm, hcx⟩

/-- **Olariu's Connected Structure Theorem (1988)**: every connected paw-free simple graph that
contains a triangle (`¬ G.CliqueFree 3`) is complete multipartite. -/
theorem Connected.isCompleteMultipartite_of_isPawFree_of_not_cliqueFree_three
    {G : SimpleGraph V} (hconn : G.Connected) (hpaw : G.IsPawFree)
    (hnot : ¬ G.CliqueFree 3) : G.IsCompleteMultipartite := by
  obtain ⟨a, b, c, hab, hbc, hca⟩ := (hasInducedCycle_three_iff G).mp
    (not_not.mp ((cliqueFree_three_iff_not_hasInducedCycle_three G).not.mp hnot))
  by_contra hcmp
  obtain ⟨y, x, z, hxz, hnyx, hnyz⟩ := exists_isPathGraph3Compl_of_not_isCompleteMultipartite hcmp
  have hx := adjTwoOfThree_of_walk hpaw hab hbc hca (hconn.preconnected x a).some
  have hz := adjTwoOfThree_of_walk hpaw hab hbc hca (hconn.preconnected z a).some
  obtain ⟨w, hzw, hwx⟩ := exists_common_adj_of_adjTwoOfThree hx hz
  have hy := adjTwoOfThree_of_walk hpaw hxz hzw hwx (hconn.preconnected y x).some
  rcases hy with ⟨hxy, -⟩ | ⟨hzy, -⟩ | ⟨-, hxy⟩
  · exact hnyx hxy.symm
  · exact hnyz hzy.symm
  · exact hnyx hxy.symm

/-- **Olariu's Connected Dichotomy**: a connected simple graph is paw-free iff it is either
triangle-free or complete multipartite. -/
theorem Connected.isPawFree_iff {G : SimpleGraph V} (hconn : G.Connected) :
    G.IsPawFree ↔ G.CliqueFree 3 ∨ G.IsCompleteMultipartite := by
  refine ⟨fun hpaw ↦ ?_, fun h ↦ h.elim CliqueFree.isPawFree IsCompleteMultipartite.isPawFree⟩
  by_cases hc : G.CliqueFree 3
  · exact Or.inl hc
  · exact Or.inr (hconn.isCompleteMultipartite_of_isPawFree_of_not_cliqueFree_three hpaw hc)

/-- **Olariu's Characterization Theorem (1988)**: a simple graph is paw-free if and only if each
of its connected components is either triangle-free (`CliqueFree 3`) or complete multipartite. -/
theorem isPawFree_iff_forall_connectedComponent (G : SimpleGraph V) :
    G.IsPawFree ↔
      ∀ c : G.ConnectedComponent,
        (G.induce c.supp).CliqueFree 3 ∨ (G.induce c.supp).IsCompleteMultipartite := by
  refine ⟨fun hpaw c ↦ (c.connected_toSimpleGraph.isPawFree_iff).mp (hpaw.induce c.supp),
    fun h ↦ (isPawFree_iff_no_four G).mpr ?_⟩
  rintro ⟨a, b, c, d, hab, hbc, hac, hcd, hnad, hnbd⟩
  let comp : G.ConnectedComponent := G.connectedComponentMk a
  have ha : a ∈ comp.supp := ConnectedComponent.connectedComponentMk_mem
  have hb : b ∈ comp.supp := comp.mem_supp_of_adj_mem_supp ha hab
  have hc : c ∈ comp.supp := comp.mem_supp_of_adj_mem_supp ha hac
  have hd : d ∈ comp.supp := comp.mem_supp_of_adj_mem_supp hc hcd
  have hpaw_comp : (G.induce comp.supp).IsPawFree :=
    (h comp).elim CliqueFree.isPawFree IsCompleteMultipartite.isPawFree
  exact hpaw_comp.not_paw (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) (d := ⟨d, hd⟩)
    hab hbc hac hcd hnad hnbd

end OlariuTheorem

/-! ### 3. Positive and Negative Witnesses and Sharpness -/

section Witnesses

/-- Every complete graph `⊤` is paw-free. -/
theorem isPawFree_top : (⊤ : SimpleGraph V).IsPawFree :=
  IsCompleteMultipartite.top.isPawFree

/-- Every edgeless graph `⊥` is paw-free. -/
theorem isPawFree_bot : (⊥ : SimpleGraph V).IsPawFree :=
  IsCompleteMultipartite.bot.isPawFree

/-- Every `completeMultipartiteGraph` is paw-free. -/
theorem isPawFree_completeMultipartiteGraph {ι : Type*} (P : ι → Type*) :
    (completeMultipartiteGraph P).IsPawFree :=
  (completeMultipartiteGraph.isCompleteMultipartite P).isPawFree

/-- Every `completeBipartiteGraph` is paw-free. -/
theorem isPawFree_completeBipartiteGraph (V W : Type*) :
    (completeBipartiteGraph V W).IsPawFree :=
  (IsCompleteMultipartite.completeBipartiteGraph V W).isPawFree

/-- Every cycle graph `cycleGraph n` with `n ≠ 3` is triangle-free and therefore paw-free. -/
theorem isPawFree_cycleGraph_of_ne_three {n : ℕ} (hn : n ≠ 3) :
    (cycleGraph n).IsPawFree :=
  ((cliqueFree_three_iff_not_hasInducedCycle_three _).mpr
    ((hasInducedCycle_three_cycleGraph_iff n).not.mpr hn)).isPawFree

/-- The `5`-cycle `cycleGraph 5` is paw-free. -/
theorem isPawFree_cycleGraph_five : (cycleGraph 5).IsPawFree :=
  isPawFree_cycleGraph_of_ne_three (by decide)

/-- The paw graph `SimpleGraph.pawGraph` is not paw-free. -/
theorem not_isPawFree_pawGraph : ¬ pawGraph.IsPawFree :=
  (not_isPawFree_iff pawGraph).mpr ⟨Embedding.refl⟩

/-- The `5`-cycle `cycleGraph 5` is not complete multipartite (so the `¬ G.CliqueFree 3`
hypothesis in Olariu's connected structure theorem cannot be dropped). -/
theorem not_isCompleteMultipartite_cycleGraph_five : ¬ (cycleGraph 5).IsCompleteMultipartite :=
  not_isCompleteMultipartite_iff_exists_isPathGraph3Compl.mpr
    ⟨3, 0, 1, by decide, by decide, by decide⟩

/-- The triangle `⊤ : SimpleGraph (Fin 3)` fails to be triangle-free while being paw-free and
complete multipartite. -/
theorem not_cliqueFree_three_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).CliqueFree 3 :=
  (hasInducedCycle_three_iff_not_cliqueFree _).mp
    ((hasInducedCycle_three_iff _).mpr ⟨0, 1, 2, by decide, by decide, by decide⟩)

/-- Strict separation witness for disconnectedness: `K₃ ⊕g K₁` on `Fin 4` is paw-free yet neither
triangle-free nor complete multipartite, showing that the connectedness hypothesis in Olariu's
connected structure theorem is essential. -/
theorem exists_isPawFree_not_cliqueFree_not_isCompleteMultipartite :
    ∃ G : SimpleGraph (Fin 4),
      G.IsPawFree ∧ ¬ G.CliqueFree 3 ∧ ¬ G.IsCompleteMultipartite := by
  let H : SimpleGraph (Fin 3 ⊕ Fin 1) := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))
  let G : SimpleGraph (Fin 4) := H.comap (finSumFinEquiv (m := 3) (n := 1)).symm
  let e : H ≃g G := ⟨finSumFinEquiv (m := 3) (n := 1), by simp [G, comap_adj]⟩
  refine ⟨G, (e.isPawFree_iff).mp ((isPawFree_sum_iff _ _).mpr ⟨isPawFree_top, isPawFree_bot⟩),
    ?_, ?_⟩
  · refine (hasInducedCycle_three_iff_not_cliqueFree G).mp ((hasInducedCycle_three_iff G).mpr ?_)
    refine ⟨e (.inl 0), e (.inl 1), e (.inl 2),
      e.map_adj_iff.mpr (by simp [H]), e.map_adj_iff.mpr (by simp [H]),
      e.map_adj_iff.mpr (by simp [H])⟩
  · refine not_isCompleteMultipartite_iff_exists_isPathGraph3Compl.mpr
      ⟨e (.inr 0), e (.inl 0), e (.inl 1), e.map_adj_iff.mpr (by simp [H]), ?_, ?_⟩
    · simp [e.map_adj_iff, H]
    · simp [e.map_adj_iff, H]

end Witnesses

end SimpleGraph
