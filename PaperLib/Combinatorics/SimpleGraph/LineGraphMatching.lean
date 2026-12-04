module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Matchings, Bipartiteness, and Cycles in Line Graphs

This module develops structural and matching-theoretic results for line graphs
`SimpleGraph.lineGraph` on canonical `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

* **Star line graphs**: `SimpleGraph.lineGraphCompleteBipartiteUnitIsoTop`,
  `SimpleGraph.lineGraphCompleteBipartiteUnitIsoTop_apply`,
  `SimpleGraph.lineGraphCompleteBipartiteUnitIsoTop_symm_apply`,
  `SimpleGraph.lineGraphCompleteBipartiteOneIsoTop`,
  `SimpleGraph.lineGraphCompleteBipartiteOneIsoTop_apply`,
  `SimpleGraph.lineGraphCompleteBipartiteOneIsoTop_symm_apply`.
* **Component edge sets and line-graph perfect matchings**:
  `SimpleGraph.ConnectedComponent.edgeSet`, `SimpleGraph.ConnectedComponent.edgeSet_def`,
  `SimpleGraph.ConnectedComponent.mem_edgeSet_iff`,
  `SimpleGraph.ConnectedComponent.mem_edgeSet_mk_iff`,
  `SimpleGraph.ConnectedComponent.edgeSet_subset`,
  `SimpleGraph.ConnectedComponent.pairwise_disjoint_edgeSet`,
  `SimpleGraph.ConnectedComponent.iUnion_edgeSet`,
  `SimpleGraph.ConnectedComponent.ncard_edgeSet_eq_toSimpleGraph`,
  `SimpleGraph.lineGraph_connected_of_connected`,
  `SimpleGraph.exists_isPerfectMatching_lineGraph_of_connected_even`,
  `SimpleGraph.exists_isPerfectMatching_lineGraph_iff_forall_component_even`.
* **2-regular graphs and cycle classification**:
  `SimpleGraph.isCycles_component_iso_cycleGraph`,
  `SimpleGraph.exists_iso_cycleGraph_of_connected_isRegularOfDegree_two`,
  `SimpleGraph.cycleGraph_adj_sum_eq_one_odd`, `SimpleGraph.cycleGraph_adj_sum_eq_one_even`.
* **Line-graph bipartiteness**:
  `SimpleGraph.isBipartite_lineGraph_of_isBipartite_of_degree_le_two`.
* **Witnesses**: `SimpleGraph.exists_isPerfectMatching_lineGraph_cycleGraph_four`,
  `SimpleGraph.not_exists_isPerfectMatching_lineGraph_cycleGraph_three`,
  `SimpleGraph.not_isBipartite_lineGraph_top_fin_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Star Line Graphs -/

section StarLineGraph

private def starEdgeToOption {α : Type*} : Sym2 (Unit ⊕ α) → Option α :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | .inl (), .inr a => some a
    | .inr a, .inl () => some a
    | _, _ => none, by
    rintro (_ | a) (_ | b) <;> rfl⟩

private lemma starEdgeToOption_isSome {α : Type*} {e : Sym2 (Unit ⊕ α)}
    (he : e ∈ (completeBipartiteGraph Unit α).edgeSet) : (starEdgeToOption e).isSome := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with u | a <;> rcases y with v | b <;> simp at he
    · cases u; simp [starEdgeToOption]
    · cases v; simp [starEdgeToOption]

private lemma starEdgeToOption_get_mem {α : Type*}
    (e : (completeBipartiteGraph Unit α).edgeSet) :
    (e : Sym2 (Unit ⊕ α)) =
      s(Sum.inl (), Sum.inr ((starEdgeToOption e.1).get (starEdgeToOption_isSome e.2))) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with u | a <;> rcases y with v | b <;> simp at he
    · cases u; simp [starEdgeToOption]
    · cases v; simp [starEdgeToOption, Sym2.eq_swap]

/-- The line graph of the star `completeBipartiteGraph Unit α` is canonically isomorphic to the
complete graph `⊤` on `α`. -/
def lineGraphCompleteBipartiteUnitIsoTop (α : Type*) :
    (completeBipartiteGraph Unit α).lineGraph ≃g (⊤ : SimpleGraph α) where
  toFun e := (starEdgeToOption e.1).get (starEdgeToOption_isSome e.2)
  invFun a := ⟨s(Sum.inl (), Sum.inr a), by simp⟩
  left_inv e := Subtype.ext (starEdgeToOption_get_mem e).symm
  right_inv a := by simp [starEdgeToOption]
  map_rel_iff' := by
    intro a b
    simp only [top_adj, ne_eq, lineGraph_adj_iff_exists]
    constructor
    · intro hne
      refine ⟨fun hab ↦ hne (congrArg (fun x ↦ (starEdgeToOption x.1).get
        (starEdgeToOption_isSome x.2)) hab), Sum.inl (), ?_, ?_⟩
      · rw [starEdgeToOption_get_mem a]
        exact Sym2.mem_mk_left _ _
      · rw [starEdgeToOption_get_mem b]
        exact Sym2.mem_mk_left _ _
    · rintro ⟨hne, -⟩ hab
      apply hne
      rw [Subtype.ext_iff, starEdgeToOption_get_mem a, starEdgeToOption_get_mem b]
      exact congrArg (fun x ↦ s(Sum.inl (), Sum.inr x)) hab

/-- Evaluation of `lineGraphCompleteBipartiteUnitIsoTop` on a star edge. -/
@[simp, grind =]
theorem lineGraphCompleteBipartiteUnitIsoTop_apply {α : Type*} (a : α)
    (ha : s(Sum.inl (), Sum.inr a) ∈ (completeBipartiteGraph Unit α).edgeSet) :
    lineGraphCompleteBipartiteUnitIsoTop α ⟨s(Sum.inl (), Sum.inr a), ha⟩ = a := by
  rfl

/-- Evaluation of `(lineGraphCompleteBipartiteUnitIsoTop α).symm` on a vertex. -/
@[simp, grind =]
theorem lineGraphCompleteBipartiteUnitIsoTop_symm_apply {α : Type*} (a : α) :
    (lineGraphCompleteBipartiteUnitIsoTop α).symm a =
      ⟨s(Sum.inl (), Sum.inr a), by simp⟩ := by
  rfl

private def finOneEquivUnit : Fin 1 ≃ Unit where
  toFun _ := ()
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl

private def finOneStarIsoUnitStar (n : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin n) ≃g completeBipartiteGraph Unit (Fin n) where
  toEquiv := Equiv.sumCongr finOneEquivUnit (Equiv.refl (Fin n))
  map_rel_iff' := by
    rintro (a | i) (b | j) <;> simp

/-- The line graph of `completeBipartiteGraph (Fin 1) (Fin n)` is canonically isomorphic to the
complete graph `⊤` on `Fin n`. -/
def lineGraphCompleteBipartiteOneIsoTop (n : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin n)).lineGraph ≃g (⊤ : SimpleGraph (Fin n)) :=
  (finOneStarIsoUnitStar n).lineGraph.trans
    (lineGraphCompleteBipartiteUnitIsoTop (Fin n))

/-- Evaluation of `lineGraphCompleteBipartiteOneIsoTop` on a star edge. -/
@[simp, grind =]
theorem lineGraphCompleteBipartiteOneIsoTop_apply {n : ℕ} (i : Fin n)
    (hi : s(Sum.inl (0 : Fin 1), Sum.inr i) ∈ (completeBipartiteGraph (Fin 1) (Fin n)).edgeSet) :
    lineGraphCompleteBipartiteOneIsoTop n
      ⟨s(Sum.inl (0 : Fin 1), Sum.inr i), hi⟩ = i := by
  rfl

/-- Evaluation of `(lineGraphCompleteBipartiteOneIsoTop n).symm` on a vertex. -/
@[simp, grind =]
theorem lineGraphCompleteBipartiteOneIsoTop_symm_apply {n : ℕ} (i : Fin n) :
    (lineGraphCompleteBipartiteOneIsoTop n).symm i =
      ⟨s(Sum.inl (0 : Fin 1), Sum.inr i), by simp⟩ := by
  rfl

end StarLineGraph

/-! ### 2. Component Edge Sets and Perfect Matchings of Line Graphs -/

section ComponentEdgeSet

/-- The set of edges of `G` lying in the connected component `c`. -/
def ConnectedComponent.edgeSet {V : Type*} {G : SimpleGraph V} (c : G.ConnectedComponent) :
    Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∀ v ∈ e, G.connectedComponentMk v = c}

/-- Definitional unfolding of `SimpleGraph.ConnectedComponent.edgeSet`. -/
theorem ConnectedComponent.edgeSet_def {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) :
    c.edgeSet = {e ∈ G.edgeSet | ∀ v ∈ e, G.connectedComponentMk v = c} := by
  rfl

/-- Membership characterization for `SimpleGraph.ConnectedComponent.edgeSet`. -/
@[simp, grind =]
theorem ConnectedComponent.mem_edgeSet_iff {V : Type*} {G : SimpleGraph V}
    {c : G.ConnectedComponent} {e : Sym2 V} :
    e ∈ c.edgeSet ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, G.connectedComponentMk v = c := by
  rfl

/-- Every edge of a connected component is an edge of the ambient graph. -/
theorem ConnectedComponent.edgeSet_subset {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) : c.edgeSet ⊆ G.edgeSet :=
  fun _ he ↦ he.1

/-- Membership characterization for an edge `s(u, v)` in a connected component's edge set. -/
theorem ConnectedComponent.mem_edgeSet_mk_iff {V : Type*} {G : SimpleGraph V}
    {c : G.ConnectedComponent} {u v : V} :
    s(u, v) ∈ c.edgeSet ↔ G.Adj u v ∧ u ∈ c.supp := by
  simp only [ConnectedComponent.mem_edgeSet_iff, mem_edgeSet, ConnectedComponent.mem_supp_iff,
    Sym2.mem_iff]
  refine ⟨fun ⟨hadj, h⟩ ↦ ⟨hadj, h u (Or.inl rfl)⟩, fun ⟨hadj, hu⟩ ↦ ⟨hadj, ?_⟩⟩
  rintro w (rfl | rfl)
  · exact hu
  · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm).trans hu

/-- Edge sets of distinct connected components are pairwise disjoint. -/
theorem ConnectedComponent.pairwise_disjoint_edgeSet {V : Type*} (G : SimpleGraph V) :
    Pairwise fun c₁ c₂ : G.ConnectedComponent ↦ Disjoint c₁.edgeSet c₂.edgeSet := by
  intro c₁ c₂ hne
  rw [Set.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with
  | _ u v =>
    have hu₁ : G.connectedComponentMk u = c₁ := he₁.2 u (Sym2.mem_mk_left u v)
    have hu₂ : G.connectedComponentMk u = c₂ := he₂.2 u (Sym2.mem_mk_left u v)
    exact hne (hu₁.symm.trans hu₂)

/-- The edge set of `G` is the union of the edge sets of its connected components. -/
theorem ConnectedComponent.iUnion_edgeSet {V : Type*} (G : SimpleGraph V) :
    ⋃ c : G.ConnectedComponent, c.edgeSet = G.edgeSet := by
  ext e
  refine ⟨?_, fun he ↦ ?_⟩
  · rintro ⟨_, ⟨c, rfl⟩, hc⟩
    exact hc.1
  · induction e using Sym2.ind with
    | _ u v =>
      exact Set.mem_iUnion.mpr ⟨G.connectedComponentMk u,
        ConnectedComponent.mem_edgeSet_mk_iff.mpr ⟨G.mem_edgeSet.mp he, rfl⟩⟩

/-- The edge set of `c.toSimpleGraph` has the same cardinality as `c.edgeSet`. -/
theorem ConnectedComponent.ncard_edgeSet_eq_toSimpleGraph {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) : c.edgeSet.ncard = c.toSimpleGraph.edgeSet.ncard := by
  have himg : Sym2.map (Subtype.val : c.supp → V) '' c.toSimpleGraph.edgeSet = c.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_image, ConnectedComponent.mem_edgeSet_mk_iff]
      constructor
      · rintro ⟨e', he', hmap⟩
        induction e' using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet] at he'
          change G.Adj x.1 y.1 at he'
          rw [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨he', x.2⟩
          · exact ⟨he'.symm, y.2⟩
      · rintro ⟨hadj, hu⟩
        have hv : v ∈ c.supp := (c.mem_supp_congr_adj hadj).mp hu
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
        rw [mem_edgeSet, ConnectedComponent.toSimpleGraph_adj]
        exact hadj
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

end ComponentEdgeSet

section LineGraphMatching

private lemma lineGraph_reachable_of_mem_of_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {e₁ e₂ : G.edgeSet} (hu : u ∈ (e₁ : Sym2 V)) (hv : v ∈ (e₂ : Sym2 V)) :
    G.lineGraph.Reachable e₁ e₂ := by
  induction p generalizing e₁ with
  | nil =>
    by_cases h : e₁ = e₂
    · subst h; exact Reachable.refl _
    · exact (lineGraph_adj_iff_exists.mpr ⟨h, _, hu, hv⟩).reachable
  | @cons x y z hadj q ih =>
    let e' : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
    have h₁ : G.lineGraph.Reachable e₁ e' := by
      by_cases h : e₁ = e'
      · subst h; exact Reachable.refl _
      · exact (lineGraph_adj_iff_exists.mpr ⟨h, x, hu, Sym2.mem_mk_left x y⟩).reachable
    exact h₁.trans (ih (Sym2.mem_mk_right x y) hv)

/-- The line graph of a connected simple graph with at least one edge is connected. -/
theorem lineGraph_connected_of_connected {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (hne : G.edgeSet.Nonempty) : G.lineGraph.Connected := by
  obtain ⟨e₀, he₀⟩ := hne
  have : Nonempty G.edgeSet := ⟨⟨e₀, he₀⟩⟩
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction s₂ using Sym2.ind with
    | _ u₂ v₂ =>
      obtain ⟨p⟩ := hc u₁ u₂
      exact lineGraph_reachable_of_mem_of_walk p (Sym2.mem_mk_left u₁ v₁)
        (Sym2.mem_mk_left u₂ v₂)

private lemma exists_isMatching_of_mem_edge {V : Type*} {G : SimpleGraph V}
    (B : Finset G.edgeSet) (v : V) (hv : ∀ e ∈ B, v ∈ (e : Sym2 V)) (heven : Even B.card) :
    ∃ M : G.lineGraph.Subgraph, M.verts = (B : Set G.edgeSet) ∧ M.IsMatching := by
  refine (IsClique.even_iff_exists_isMatching (G := G.lineGraph) (u := (B : Set G.edgeSet))
    ?_ B.finite_toSet).mp ?_
  · intro e₁ he₁ e₂ he₂ hne
    exact lineGraph_adj_iff_exists.mpr ⟨hne, v, hv e₁ he₁, hv e₂ he₂⟩
  · simpa [Set.ncard_coe_finset] using heven

private noncomputable def treeEdgesFinset {V : Type*} [Fintype V] (G T : SimpleGraph V)
    (S : Finset V) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e : G.edgeSet ↦
    (e : Sym2 V) ∈ T.edgeSet ∧ ∀ v ∈ (e : Sym2 V), v ∈ S

private lemma mem_treeEdgesFinset {V : Type*} [Fintype V] {G T : SimpleGraph V}
    {S : Finset V} {e : G.edgeSet} :
    e ∈ treeEdgesFinset G T S ↔ (e : Sym2 V) ∈ T.edgeSet ∧ ∀ v ∈ (e : Sym2 V), v ∈ S := by
  classical
  simp [treeEdgesFinset]

private lemma treeEdgesFinset_singleton {V : Type*} [Fintype V] (G T : SimpleGraph V) (r : V) :
    treeEdgesFinset G T {r} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ⟨e, he⟩ hmem
  rw [mem_treeEdgesFinset] at hmem
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : T.Adj a b := T.mem_edgeSet.mp hmem.1
    have ha : a = r := by simpa using hmem.2 a (Sym2.mem_mk_left a b)
    have hb : b = r := by simpa using hmem.2 b (Sym2.mem_mk_right a b)
    exact hadj.ne (ha.trans hb.symm)

private lemma isTree_induce_erase {V : Type*} [Finite V] {T : SimpleGraph V} [DecidableEq V]
    {S : Finset V} (hTS : (T.induce (S : Set V)).IsTree) {u : V} (hu : u ∈ S)
    (hdeg : ((T.induce (S : Set V)).neighborSet ⟨u, hu⟩).ncard = 1) :
    (T.induce ((S.erase u : Finset V) : Set V)).IsTree := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [ncard_neighborSet] at hdeg
  have hcomp : ((T.induce (S : Set V)).induce {⟨u, hu⟩}ᶜ).IsTree :=
    ⟨hTS.connected.induce_compl_singleton_of_degree_eq_one hdeg, hTS.isAcyclic.induce _⟩
  let φ : T.induce ((S.erase u : Finset V) : Set V) ≃g
      (T.induce (S : Set V)).induce {⟨u, hu⟩}ᶜ :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨⟨v, Finset.mem_of_mem_erase hv⟩, fun h ↦
          Finset.ne_of_mem_erase hv (congrArg Subtype.val h)⟩
      invFun := fun ⟨⟨v, hvS⟩, hvne⟩ ↦
        ⟨v, Finset.mem_erase.mpr ⟨fun hvu ↦ hvne (Subtype.ext hvu), hvS⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  exact (φ.isTree_iff).mpr hcomp

private lemma exists_isMatching_subtree_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G T : SimpleGraph V) (hTG : T ≤ G) (r : V) :
    ∀ (n : ℕ) (S : Finset V) (A : V → Finset G.edgeSet),
      S.card = n → r ∈ S → (T.induce (S : Set V)).IsTree →
      (∀ v ∈ S, ∀ e ∈ A v, v ∈ (e : Sym2 V)) →
      (S : Set V).PairwiseDisjoint A →
      (∀ v ∈ S, Disjoint (A v) (treeEdgesFinset G T S)) →
      Even ((treeEdgesFinset G T S).card + ∑ v ∈ S, (A v).card) →
      ∃ M : G.lineGraph.Subgraph, M.IsMatching ∧
        M.verts = ((treeEdgesFinset G T S ∪ S.biUnion A : Finset G.edgeSet) : Set G.edgeSet) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S _ hcard hr _ _ _ _ _
    exfalso
    rw [Finset.card_eq_zero.mp hcard] at hr
    simp at hr
  | succ k ih =>
    intro S A hcard hr hTS hinc hdisjA hdisjT heven
    rcases k with _ | m
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      subst hx
      have hxr : x = r := (Finset.mem_singleton.mp hr).symm
      subst hxr
      rw [treeEdgesFinset_singleton, Finset.card_empty, zero_add, Finset.sum_singleton] at heven
      obtain ⟨M, hMv, hMm⟩ := exists_isMatching_of_mem_edge (A x) x (hinc x hr) heven
      refine ⟨M, hMm, ?_⟩
      rw [hMv, treeEdgesFinset_singleton, Finset.empty_union, Finset.singleton_biUnion]
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      let _ : Nontrivial (S : Set V) :=
        ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩
      obtain ⟨x, y, hxy, hdx, hdy⟩ := hTS.exists_ne_and_degree_eq_one
      have hne_pair : x.1 ≠ r ∨ y.1 ≠ r := by
        by_contra h
        push Not at h
        exact hxy (Subtype.ext (h.1.trans h.2.symm))
      obtain ⟨u, hu, hur, hdeg⟩ :
          ∃ u, ∃ (hu : u ∈ S), u ≠ r ∧ (T.induce (S : Set V)).degree ⟨u, hu⟩ = 1 := by
        rcases hne_pair with hx | hy
        · exact ⟨x.1, x.2, hx, hdx⟩
        · exact ⟨y.1, y.2, hy, hdy⟩
      obtain ⟨pS, hpAdj, hpUniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
      let p : V := pS.1
      have hpS' : p ∈ S := pS.2
      have hTup : T.Adj u p := hpAdj
      have hup_ne : p ≠ u := hTup.ne.symm
      let S' : Finset V := S.erase u
      have hrS' : r ∈ S' := Finset.mem_erase.mpr ⟨hur.symm, hr⟩
      have hpS'' : p ∈ S' := Finset.mem_erase.mpr ⟨hup_ne, hpS'⟩
      have hcard' : S'.card = m + 1 := by
        rw [Finset.card_erase_of_mem hu, hcard]
        simp
      have hdeg_ncard : ((T.induce (S : Set V)).neighborSet ⟨u, hu⟩).ncard = 1 := by
        rw [ncard_neighborSet, hdeg]
      have hTS' : (T.induce (S' : Set V)).IsTree := isTree_induce_erase hTS hu hdeg_ncard
      let e_up : G.edgeSet := ⟨s(u, p), G.mem_edgeSet.mpr (hTG hTup)⟩
      have he_up_mem_S : e_up ∈ treeEdgesFinset G T S := by
        rw [mem_treeEdgesFinset]
        refine ⟨T.mem_edgeSet.mpr hTup, ?_⟩
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      have he_up_not_S' : e_up ∉ treeEdgesFinset G T S' := by
        rw [mem_treeEdgesFinset]
        intro hmem
        have huS' := hmem.2 u (Sym2.mem_mk_left u p)
        exact (Finset.mem_erase.mp huS').1 rfl
      have htree_eq : treeEdgesFinset G T S = insert e_up (treeEdgesFinset G T S') := by
        ext e
        rw [Finset.mem_insert, mem_treeEdgesFinset, mem_treeEdgesFinset]
        constructor
        · rintro ⟨heT, heS⟩
          rcases e with ⟨e, heG⟩
          induction e using Sym2.ind with
          | _ a b =>
            have habT : T.Adj a b := T.mem_edgeSet.mp heT
            have haS : a ∈ S := heS a (Sym2.mem_mk_left a b)
            have hbS : b ∈ S := heS b (Sym2.mem_mk_right a b)
            by_cases hau : a = u
            · subst hau
              left
              have hbp : (⟨b, hbS⟩ : S) = pS := hpUniq ⟨b, hbS⟩ habT
              have hbp' : b = p := congrArg Subtype.val hbp
              subst hbp'
              rfl
            · by_cases hbu : b = u
              · subst hbu
                left
                have hap : (⟨a, haS⟩ : S) = pS := hpUniq ⟨a, haS⟩ habT.symm
                have hap' : a = p := congrArg Subtype.val hap
                subst hap'
                exact Subtype.ext Sym2.eq_swap
              · right
                refine ⟨heT, fun w hw ↦ ?_⟩
                rcases Sym2.mem_iff.mp hw with rfl | rfl
                · exact Finset.mem_erase.mpr ⟨hau, haS⟩
                · exact Finset.mem_erase.mpr ⟨hbu, hbS⟩
        · rintro (rfl | ⟨heT, heS'⟩)
          · exact mem_treeEdgesFinset.mp he_up_mem_S
          · exact ⟨heT, fun w hw ↦ Finset.mem_of_mem_erase (heS' w hw)⟩
      have htree_card : (treeEdgesFinset G T S).card = (treeEdgesFinset G T S').card + 1 := by
        rw [htree_eq, Finset.card_insert_of_notMem he_up_not_S']
      have he_up_not_A : ∀ v ∈ S, e_up ∉ A v := fun v hv hev ↦
        Finset.disjoint_left.mp (hdisjT v hv) hev he_up_mem_S
      have hsum_S : ∑ v ∈ S, (A v).card = (A u).card + ∑ v ∈ S', (A v).card := by
        rw [← Finset.add_sum_erase S (fun v ↦ (A v).card) hu]
      have hbiUnion_S : S.biUnion A = A u ∪ S'.biUnion A := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_union, S', Finset.mem_erase]
        constructor
        · rintro ⟨v, hvS, hev⟩
          by_cases hvu : v = u
          · subst hvu; exact Or.inl hev
          · exact Or.inr ⟨v, ⟨hvu, hvS⟩, hev⟩
        · rintro (heu | ⟨v, ⟨_, hvS⟩, hev⟩)
          · exact ⟨u, hu, heu⟩
          · exact ⟨v, hvS, hev⟩
      by_cases hAu : Even (A u).card
      · let A' : V → Finset G.edgeSet := fun v ↦ if v = p then insert e_up (A p) else A v
        have hinc' : ∀ v ∈ S', ∀ e ∈ A' v, v ∈ (e : Sym2 V) := by
          intro v hv e he
          dsimp only [A'] at he
          split_ifs at he with hvp
          · subst hvp
            rcases Finset.mem_insert.mp he with rfl | hep
            · exact Sym2.mem_mk_right u p
            · exact hinc p hpS' e hep
          · exact hinc v (Finset.mem_of_mem_erase hv) e he
        have hdisjA' : (S' : Set V).PairwiseDisjoint A' := by
          intro v hv w hw hvw
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e hev hew
          have hvS : v ∈ S := Finset.mem_of_mem_erase hv
          have hwS : w ∈ S := Finset.mem_of_mem_erase hw
          dsimp only [A'] at hev hew
          by_cases hvp : v = p <;> by_cases hwp : w = p <;>
            simp only [hvp, hwp, ↓reduceIte] at hev hew
          · exact hvw (hvp.trans hwp.symm)
          · subst hvp
            rcases Finset.mem_insert.mp hev with rfl | hep
            · exact he_up_not_A w hwS hew
            · exact Finset.disjoint_left.mp (hdisjA hpS' hwS hvw) hep hew
          · subst hwp
            rcases Finset.mem_insert.mp hew with rfl | hep
            · exact he_up_not_A v hvS hev
            · exact Finset.disjoint_left.mp (hdisjA hvS hpS' hvw) hev hep
          · exact Finset.disjoint_left.mp (hdisjA hvS hwS hvw) hev hew
        have hdisjT' : ∀ v ∈ S', Disjoint (A' v) (treeEdgesFinset G T S') := by
          intro v hv
          have hvS : v ∈ S := Finset.mem_of_mem_erase hv
          rw [Finset.disjoint_left]
          intro e hev het
          have hetS : e ∈ treeEdgesFinset G T S :=
            htree_eq ▸ Finset.mem_insert_of_mem het
          dsimp only [A'] at hev
          split_ifs at hev with hvp
          · subst hvp
            rcases Finset.mem_insert.mp hev with rfl | hep
            · exact he_up_not_S' het
            · exact Finset.disjoint_left.mp (hdisjT p hpS') hep hetS
          · exact Finset.disjoint_left.mp (hdisjT v hvS) hev hetS
        have hsum_A' : ∑ v ∈ S', (A' v).card = (∑ v ∈ S', (A v).card) + 1 := by
          have h1 : ∀ v ∈ S'.erase p, (A' v).card = (A v).card := by
            intro v hv
            have hvp : v ≠ p := (Finset.mem_erase.mp hv).1
            simp [A', hvp]
          rw [← Finset.add_sum_erase S' (fun v ↦ (A' v).card) hpS'',
            ← Finset.add_sum_erase S' (fun v ↦ (A v).card) hpS'',
            Finset.sum_congr rfl h1]
          have hAp : (A' p).card = (A p).card + 1 := by
            simp [A', Finset.card_insert_of_notMem (he_up_not_A p hpS')]
          rw [hAp]
          omega
        have heven' : Even ((treeEdgesFinset G T S').card + ∑ v ∈ S', (A' v).card) := by
          rw [htree_card, hsum_S] at heven
          have heq : (treeEdgesFinset G T S').card + 1 + ((A u).card + ∑ v ∈ S', (A v).card) =
              ((treeEdgesFinset G T S').card + ∑ v ∈ S', (A' v).card) + (A u).card := by
            rw [hsum_A']; omega
          rw [heq] at heven
          exact (Nat.even_add.mp heven).mpr hAu
        obtain ⟨M', hM'm, hM'v⟩ := ih S' A' hcard' hrS' hTS' hinc' hdisjA' hdisjT' heven'
        obtain ⟨Mu, hMuv, hMum⟩ := exists_isMatching_of_mem_edge (A u) u (hinc u hu) hAu
        have hdisj_verts : Disjoint Mu.verts M'.verts := by
          rw [hMuv, hM'v, Finset.disjoint_coe, Finset.disjoint_left]
          intro e heu heM'
          rcases Finset.mem_union.mp heM' with het | heA'
          · have hetS : e ∈ treeEdgesFinset G T S := htree_eq ▸ Finset.mem_insert_of_mem het
            exact Finset.disjoint_left.mp (hdisjT u hu) heu hetS
          · obtain ⟨v, hvS', hev⟩ := Finset.mem_biUnion.mp heA'
            have hvS : v ∈ S := Finset.mem_of_mem_erase hvS'
            have huv : u ≠ v := (Finset.mem_erase.mp hvS').1.symm
            dsimp only [A'] at hev
            split_ifs at hev with hvp
            · subst hvp
              rcases Finset.mem_insert.mp hev with rfl | hep
              · exact he_up_not_A u hu heu
              · exact Finset.disjoint_left.mp (hdisjA hu hpS' huv) heu hep
            · exact Finset.disjoint_left.mp (hdisjA hu hvS huv) heu hev
        refine ⟨Mu ⊔ M', hMum.sup hM'm
          (hdisj_verts.mono Mu.support_subset_verts M'.support_subset_verts), ?_⟩
        rw [Subgraph.verts_sup, hMuv, hM'v, ← Finset.coe_union]
        congr 1
        ext e
        simp only [Finset.mem_union, htree_eq, Finset.mem_insert, hbiUnion_S, Finset.mem_biUnion]
        constructor
        · rintro (heu | (het' | ⟨v, hvS', hev⟩))
          · exact Or.inr (Or.inl heu)
          · exact Or.inl (Or.inr het')
          · dsimp only [A'] at hev
            split_ifs at hev with hvp
            · subst hvp
              rcases Finset.mem_insert.mp hev with rfl | hep
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨p, hpS'', hep⟩)
            · exact Or.inr (Or.inr ⟨v, hvS', hev⟩)
        · rintro ((rfl | het') | (heu | ⟨v, hvS', hev⟩))
          · exact Or.inr (Or.inr ⟨p, hpS'', by simp [A']⟩)
          · exact Or.inr (Or.inl het')
          · exact Or.inl heu
          · refine Or.inr (Or.inr ⟨v, hvS', ?_⟩)
            dsimp only [A']
            split_ifs with hvp
            · exact Finset.mem_insert_of_mem (hvp ▸ hev)
            · exact hev
      · let B : Finset G.edgeSet := insert e_up (A u)
        have hB_odd : Odd (A u).card := Nat.not_even_iff_odd.mp hAu
        have hB_even : Even B.card := by
          rw [Finset.card_insert_of_notMem (he_up_not_A u hu)]
          exact hB_odd.add_one
        have hB_inc : ∀ e ∈ B, u ∈ (e : Sym2 V) := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | heu
          · exact Sym2.mem_mk_left u p
          · exact hinc u hu e heu
        have hinc' : ∀ v ∈ S', ∀ e ∈ A v, v ∈ (e : Sym2 V) :=
          fun v hv ↦ hinc v (Finset.mem_of_mem_erase hv)
        have hdisjA' : (S' : Set V).PairwiseDisjoint A :=
          hdisjA.subset (Finset.erase_subset u S)
        have hdisjT' : ∀ v ∈ S', Disjoint (A v) (treeEdgesFinset G T S') := by
          intro v hv
          rw [Finset.disjoint_left]
          intro e hev het
          exact Finset.disjoint_left.mp (hdisjT v (Finset.mem_of_mem_erase hv)) hev
            (htree_eq ▸ Finset.mem_insert_of_mem het)
        have heven' : Even ((treeEdgesFinset G T S').card + ∑ v ∈ S', (A v).card) := by
          rw [htree_card, hsum_S] at heven
          have heq : (treeEdgesFinset G T S').card + 1 + ((A u).card + ∑ v ∈ S', (A v).card) =
              ((treeEdgesFinset G T S').card + ∑ v ∈ S', (A v).card) + B.card := by
            rw [Finset.card_insert_of_notMem (he_up_not_A u hu)]; omega
          rw [heq] at heven
          exact (Nat.even_add.mp heven).mpr hB_even
        obtain ⟨M', hM'm, hM'v⟩ := ih S' A hcard' hrS' hTS' hinc' hdisjA' hdisjT' heven'
        obtain ⟨Mu, hMuv, hMum⟩ := exists_isMatching_of_mem_edge B u hB_inc hB_even
        have hdisj_verts : Disjoint Mu.verts M'.verts := by
          rw [hMuv, hM'v, Finset.disjoint_coe, Finset.disjoint_left]
          intro e heB heM'
          rcases Finset.mem_insert.mp heB with rfl | heu
          · rcases Finset.mem_union.mp heM' with het' | heA'
            · exact he_up_not_S' het'
            · obtain ⟨v, hvS', hev⟩ := Finset.mem_biUnion.mp heA'
              exact he_up_not_A v (Finset.mem_of_mem_erase hvS') hev
          · rcases Finset.mem_union.mp heM' with het' | heA'
            · exact Finset.disjoint_left.mp (hdisjT u hu) heu
                (htree_eq ▸ Finset.mem_insert_of_mem het')
            · obtain ⟨v, hvS', hev⟩ := Finset.mem_biUnion.mp heA'
              have huv : u ≠ v := (Finset.mem_erase.mp hvS').1.symm
              exact Finset.disjoint_left.mp (hdisjA hu (Finset.mem_of_mem_erase hvS') huv) heu hev
        refine ⟨Mu ⊔ M', hMum.sup hM'm
          (hdisj_verts.mono Mu.support_subset_verts M'.support_subset_verts), ?_⟩
        rw [Subgraph.verts_sup, hMuv, hM'v, ← Finset.coe_union]
        congr 1
        ext e
        simp only [Finset.mem_union, htree_eq, Finset.mem_insert, hbiUnion_S, B]
        constructor
        · rintro ((rfl | heu) | (het' | heS'))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl heu)
          · exact Or.inl (Or.inr het')
          · exact Or.inr (Or.inr heS')
        · rintro ((rfl | het') | (heu | heS'))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl het')
          · exact Or.inl (Or.inr heu)
          · exact Or.inr (Or.inr heS')

/-- If `G` is a finite connected simple graph with an even number of edges, then `G.lineGraph`
admits a perfect matching. -/
theorem exists_isPerfectMatching_lineGraph_of_connected_even {V : Type*} [Finite V]
    {G : SimpleGraph V} (hc : G.Connected) (heven : Even G.edgeSet.ncard) :
    ∃ M : G.lineGraph.Subgraph, M.IsPerfectMatching := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨T, hTG, hT⟩ := hc.exists_isTree_le
  let r : V := hc.nonempty.some
  have hex : ∀ e : G.edgeSet, ∃ v : V, v ∈ (e : Sym2 V) := by
    rintro ⟨e, _⟩
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  let owner : G.edgeSet → V := fun e ↦ (hex e).choose
  have howner : ∀ e : G.edgeSet, owner e ∈ (e : Sym2 V) := fun e ↦ (hex e).choose_spec
  let A : V → Finset G.edgeSet := fun v ↦
    Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∉ T.edgeSet ∧ owner e = v
  have hTuniv : (T.induce (Finset.univ : Finset V)).IsTree := by
    let φ : T ≃g T.induce ((Finset.univ : Finset V) : Set V) :=
      { toFun := fun v ↦ ⟨v, by simp⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (φ.isTree_iff).mp hT
  have hinc : ∀ v ∈ (Finset.univ : Finset V), ∀ e ∈ A v, v ∈ (e : Sym2 V) := by
    intro v _ e he
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact he.2 ▸ howner e
  have hdisjA : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint A := by
    intro v _ w _ hvw
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hev hew
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hev hew
    exact hvw (hev.2.symm.trans hew.2)
  have hdisjT : ∀ v ∈ (Finset.univ : Finset V),
      Disjoint (A v) (treeEdgesFinset G T Finset.univ) := by
    intro v _
    rw [Finset.disjoint_left]
    intro e hev het
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hev
    rw [mem_treeEdgesFinset] at het
    exact hev.1 het.1
  have hcov : treeEdgesFinset G T Finset.univ ∪ Finset.univ.biUnion A = Finset.univ := by
    ext e
    simp only [Finset.mem_union, mem_treeEdgesFinset, Finset.mem_univ, implies_true, and_true,
      Finset.mem_biUnion, A, Finset.mem_filter, true_and, iff_true]
    by_cases heT : (e : Sym2 V) ∈ T.edgeSet
    · exact Or.inl heT
    · exact Or.inr ⟨owner e, heT, rfl⟩
  have hcard_eq : (treeEdgesFinset G T Finset.univ).card + ∑ v : V, (A v).card =
      Fintype.card G.edgeSet := by
    have hdisj_bi : Disjoint (treeEdgesFinset G T Finset.univ) (Finset.univ.biUnion A) := by
      rw [Finset.disjoint_left]
      intro e het hebi
      obtain ⟨v, _, hev⟩ := Finset.mem_biUnion.mp hebi
      exact Finset.disjoint_left.mp (hdisjT v (Finset.mem_univ v)) hev het
    rw [← Finset.card_biUnion (fun v _ w _ hvw ↦ hdisjA (Finset.mem_univ v) (Finset.mem_univ w)
      hvw), ← Finset.card_union_of_disjoint hdisj_bi, hcov, Finset.card_univ]
  have heven_sum : Even ((treeEdgesFinset G T Finset.univ).card + ∑ v : V, (A v).card) := by
    rw [hcard_eq]
    simpa [Set.ncard_eq_toFinset_card'] using heven
  obtain ⟨M, hMm, hMv⟩ := exists_isMatching_subtree_aux G T hTG r (Fintype.card V) Finset.univ A
    (Finset.card_univ) (Finset.mem_univ r) hTuniv hinc hdisjA hdisjT heven_sum
  rw [hcov, Finset.coe_univ] at hMv
  exact ⟨M, hMm, fun e ↦ hMv.symm ▸ Set.mem_univ e⟩

private lemma connectedComponent_adj_lineGraph_mem {V : Type*} {G : SimpleGraph V}
    {c : G.ConnectedComponent} {e₁ e₂ : G.edgeSet} (hadj : G.lineGraph.Adj e₁ e₂)
    (he₁ : (e₁ : Sym2 V) ∈ c.edgeSet) : (e₂ : Sym2 V) ∈ c.edgeSet := by
  obtain ⟨_, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
  have hvc : G.connectedComponentMk v = c := he₁.2 v hv₁
  refine ⟨e₂.2, fun w hw ↦ ?_⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₂ using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he₂
    simp only [Sym2.mem_iff] at hv₂ hw
    rcases hv₂ with rfl | rfl <;> rcases hw with rfl | rfl
    · exact hvc
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hab.symm).trans hvc
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hab).trans hvc
    · exact hvc

/-- **Chartrand–Polimeni–Stewart / Sumner–Las Vergnas theorem**: for a finite simple graph `G`,
the line graph `G.lineGraph` has a perfect matching if and only if every connected component
of `G` contains an even number of edges. -/
theorem exists_isPerfectMatching_lineGraph_iff_forall_component_even {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    (∃ M : G.lineGraph.Subgraph, M.IsPerfectMatching) ↔
      ∀ c : G.ConnectedComponent, Even c.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨M, hM⟩ c
    let S : Set G.edgeSet := {e : G.edgeSet | (e : Sym2 V) ∈ c.edgeSet}
    have hMc : (M.induce S).IsMatching := by
      intro e he
      rw [Subgraph.induce_verts] at he
      have heS : (e : Sym2 V) ∈ c.edgeSet := he
      obtain ⟨e', he', huniq⟩ := hM.1 (hM.2 e)
      have he'S : (e' : Sym2 V) ∈ c.edgeSet :=
        connectedComponent_adj_lineGraph_mem (M.adj_sub he') heS
      refine ⟨e', ?_⟩
      simp only [Subgraph.induce_adj]
      exact ⟨⟨heS, he'S, he'⟩, fun y hy ↦ huniq y hy.2.2⟩
    have hverts : (M.induce S).verts = S := M.induce_verts S
    have himg : Subtype.val '' S = c.edgeSet := by
      ext e
      refine ⟨fun ⟨e', he', hval⟩ ↦ hval ▸ he', fun he ↦ ⟨⟨e, c.edgeSet_subset he⟩, he, rfl⟩⟩
    have hcard := hMc.even_card
    rw [← Set.ncard_eq_toFinset_card', hverts] at hcard
    rwa [← Set.ncard_image_of_injective S Subtype.val_injective, himg] at hcard
  · intro heven
    have hcomp : ∀ c : G.ConnectedComponent,
        ∃ N : G.lineGraph.Subgraph,
          N.IsMatching ∧ N.verts = {e : G.edgeSet | (e : Sym2 V) ∈ c.edgeSet} := by
      intro c
      have heven_c : Even c.toSimpleGraph.edgeSet.ncard := by
        rw [← c.ncard_edgeSet_eq_toSimpleGraph]; exact heven c
      obtain ⟨Mc, hMc⟩ := exists_isPerfectMatching_lineGraph_of_connected_even
        c.connected_toSimpleGraph heven_c
      let φ : c.toSimpleGraph.lineGraph ↪g G.lineGraph :=
        (Embedding.induce c.supp).toCopy.toLineGraphEmbedding
      refine ⟨Mc.map φ.toHom, hMc.1.map φ.toHom φ.injective, ?_⟩
      ext e
      simp only [Subgraph.map_verts, hMc.2.verts_eq_univ, Set.image_univ, Set.mem_range,
        Set.mem_ofPred_eq, φ, Copy.toLineGraphEmbedding, Embedding.toCopy]
      constructor
      · rintro ⟨⟨e', he'⟩, heq⟩
        have hval : (e : Sym2 V) = Sym2.map Subtype.val e' :=
          congrArg Subtype.val heq.symm
        rw [hval]
        refine ⟨hval ▸ e.2, fun v hv ↦ ?_⟩
        obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hv
        exact x.2
      · intro hec
        rcases e with ⟨e, heG⟩
        induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨huv, hu⟩ := ConnectedComponent.mem_edgeSet_mk_iff.mp hec
          have hv : v ∈ c.supp := (c.mem_supp_congr_adj huv).mp hu
          refine ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩, ?_⟩
          exact Subtype.ext rfl
    choose N hNm hNv using hcomp
    have hdisj : Pairwise fun c₁ c₂ : G.ConnectedComponent ↦
        Disjoint (N c₁).support (N c₂).support := fun c₁ c₂ hne ↦ by
      refine Disjoint.mono (N c₁).support_subset_verts (N c₂).support_subset_verts ?_
      rw [hNv c₁, hNv c₂, Set.disjoint_left]
      intro e he₁ he₂
      exact Set.disjoint_left.mp (ConnectedComponent.pairwise_disjoint_edgeSet G hne) he₁ he₂
    refine ⟨⨆ c : G.ConnectedComponent, N c, Subgraph.IsMatching.iSup hNm hdisj, ?_⟩
    intro e
    rw [Subgraph.verts_iSup]
    have he : (e : Sym2 V) ∈ ⋃ c : G.ConnectedComponent, c.edgeSet := by
      rw [ConnectedComponent.iUnion_edgeSet]; exact e.2
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp he
    exact Set.mem_iUnion.mpr ⟨c, (hNv c).symm ▸ hc⟩

end LineGraphMatching

/-! ### 3. Cycle Classification of 2-Regular and `IsCycles` Graphs -/

section CycleClassification

private lemma cycleGraph_adj_of_succ {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (cycleGraph k).Adj i (i + ⟨1, by omega⟩) := by
  let _ : NeZero k := ⟨by omega⟩
  rw [cycleGraph_adj']
  right
  have h1 : (i + ⟨1, by omega⟩) - i = ⟨1, by omega⟩ := add_sub_cancel_left i _
  rw [h1]

/-- Any nonempty finite component of an `IsCycles` graph has at least `3` vertices and is
isomorphic to `cycleGraph c.supp.ncard`. -/
theorem isCycles_component_iso_cycleGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcyc : G.IsCycles) {c : G.ConnectedComponent}
    (hv : ∃ v ∈ c.supp, (G.neighborSet v).Nonempty) :
    3 ≤ c.supp.ncard ∧ Nonempty (c.toSimpleGraph ≃g cycleGraph c.supp.ncard) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨v, hvc, hvn⟩ := hv
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hvc hvn
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hdrop_verts : c.supp = {w | w ∈ p.support.dropLast} := by
    rw [← hverts, p.verts_toSubgraph]
    ext w
    simp only [Set.mem_ofPred_eq]
    have hperm : p.support.tail.Perm p.support.dropLast := p.tail_support_perm_dropLast_support
    constructor
    · intro hw
      have hmem : w ∈ p.support.head p.support_ne_nil :: p.support.tail := by
        rwa [List.cons_head_tail p.support_ne_nil]
      rcases List.mem_cons.mp hmem with rfl | hwt
      · rw [p.head_support]
        exact hperm.mem_iff.mp (p.end_mem_tail_support hp.not_nil)
      · exact hperm.mem_iff.mp hwt
    · intro hw
      exact List.dropLast_subset _ hw
  have hncard : c.supp.ncard = p.length := by
    have hset : {w | w ∈ p.support.dropLast} = (p.support.dropLast.toFinset : Set V) := by
      ext w; simp
    rw [hdrop_verts, hset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hp.nodup_dropLast_support, List.length_dropLast,
      p.length_support]
    omega
  refine ⟨hncard ▸ hlen3, ?_⟩
  rw [hncard]
  let f : Fin p.length → c.supp := fun i ↦
    ⟨p.getVert i.1, hverts ▸ p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i.1)⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    ext
    exact hp.getVert_injOn' (by simp [Set.mem_ofPred_eq]; omega)
      (by simp [Set.mem_ofPred_eq]; omega) (congrArg Subtype.val hij)
  have hfsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    have hws : w ∈ p.support := p.mem_verts_toSubgraph.mp (hverts.symm ▸ hw)
    obtain ⟨k, hkw, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hws
    by_cases hk : k = p.length
    · subst hk
      refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
      exact (Walk.getVert_zero p).trans ((Walk.getVert_length p).symm.trans hkw)
    · refine ⟨⟨k, by omega⟩, Subtype.ext hkw⟩
  let e : Fin p.length ≃ c.supp := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have he_adj : ∀ i j : Fin p.length,
      (cycleGraph p.length).Adj i j ↔ c.toSimpleGraph.Adj (e i) (e j) := by
    intro i j
    change (cycleGraph p.length).Adj i j ↔ G.Adj (p.getVert i.1) (p.getVert j.1)
    constructor
    · intro hij
      have key : ∀ a b : Fin p.length, (b - a).val = 1 →
          G.Adj (p.getVert a.1) (p.getVert b.1) := by
        intro a b hba
        rcases Nat.lt_or_ge b.1 a.1 with hab | hab
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hab)] at hba
          have ha : a.1 = p.length - 1 := by omega
          have hb : b.1 = 0 := by omega
          rw [ha, hb, Walk.getVert_zero]
          exact p.adj_penultimate hp.not_nil
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr hab)] at hba
          have hb : b.1 = a.1 + 1 := by omega
          rw [hb]
          exact p.adj_getVert_succ (by omega)
      exact (cycleGraph_adj'.mp hij).elim (fun h ↦ (key j i h).symm) (key i j)
    · intro hadj
      have hp_adj : p.toSubgraph.Adj (p.getVert i.1) (p.getVert j.1) :=
        (hp.adj_toSubgraph_iff_of_isCycles hcyc
          (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i.1)) _).mpr hadj
      obtain ⟨k, hk_eq, hk_lt⟩ := (p.toSubgraph_adj_iff).mp hp_adj
      have hk1 : p.getVert (k + 1) =
          p.getVert (⟨k, hk_lt⟩ + (⟨1, by omega⟩ : Fin p.length)).1 := by
        by_cases hk' : k + 1 = p.length
        · have hmod : (⟨k, hk_lt⟩ + (⟨1, by omega⟩ : Fin p.length)).1 = 0 := by
            simp [Fin.val_add, hk']
          rw [hmod, hk', Walk.getVert_length, Walk.getVert_zero]
        · have hmod : (⟨k, hk_lt⟩ + (⟨1, by omega⟩ : Fin p.length)).1 = k + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : k + 1 < p.length)]
          rw [hmod]
      rw [hk1] at hk_eq
      rcases Sym2.eq_iff.mp hk_eq with ⟨hki, hk1j⟩ | ⟨hkj, hk1i⟩
      · have hi_eq : (⟨k, hk_lt⟩ : Fin p.length) = i := hfinj (Subtype.ext hki)
        have hj_eq : (⟨k, hk_lt⟩ + ⟨1, by omega⟩ : Fin p.length) = j :=
          hfinj (Subtype.ext hk1j)
        rw [← hi_eq, ← hj_eq]
        exact cycleGraph_adj_of_succ hlen3 ⟨k, hk_lt⟩
      · have hj_eq : (⟨k, hk_lt⟩ : Fin p.length) = j := hfinj (Subtype.ext hkj)
        have hi_eq : (⟨k, hk_lt⟩ + ⟨1, by omega⟩ : Fin p.length) = i :=
          hfinj (Subtype.ext hk1i)
        rw [← hi_eq, ← hj_eq]
        exact (cycleGraph_adj_of_succ hlen3 ⟨k, hk_lt⟩).symm
  let iso : cycleGraph p.length ≃g c.toSimpleGraph :=
    { toEquiv := e
      map_rel_iff' := (he_adj _ _).symm }
  exact ⟨iso.symm⟩

/-- Every finite connected `2`-regular graph has at least `3` vertices and is isomorphic to
`cycleGraph (Fintype.card V)`. -/
theorem exists_iso_cycleGraph_of_connected_isRegularOfDegree_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hc : G.Connected) (hreg : G.IsRegularOfDegree 2) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hcyc : G.IsCycles := fun v _ ↦ by rw [ncard_neighborSet, hreg v]
  obtain ⟨v₀⟩ := hc.nonempty
  let c : G.ConnectedComponent := G.connectedComponentMk v₀
  have hsupp : c.supp = Set.univ := by
    ext w
    simp only [ConnectedComponent.mem_supp_iff, c, ConnectedComponent.eq, Set.mem_univ, iff_true]
    exact (hc v₀ w).symm
  have hcard : c.supp.ncard = Fintype.card V := by
    rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hv₀ : (G.neighborSet v₀).Nonempty := by
    rw [← Set.ncard_pos, ncard_neighborSet, hreg v₀]
    omega
  obtain ⟨hle, ⟨iso⟩⟩ := isCycles_component_iso_cycleGraph hcyc ⟨v₀, rfl, hv₀⟩
  rw [hcard] at hle iso
  let phi : G ≃g c.toSimpleGraph :=
    { toFun := fun v ↦ ⟨v, (c.mem_supp_iff v).mpr (ConnectedComponent.sound (hc v₀ v).symm)⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨hle, ⟨phi.trans iso⟩⟩

private lemma cycleGraph_adj_sum_iterate {k : ℕ} [NeZero k] (hk : 3 ≤ k) (p : Fin k → ℝ)
    (hp : ∀ u v : Fin k, (cycleGraph k).Adj u v → p u + p v = 1) (j : Fin k) (n : ℕ) :
    p (j + Fin.ofNat k n) = if n % 2 = 0 then p j else 1 - p j := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hadj : (cycleGraph k).Adj (j + Fin.ofNat k m) (j + Fin.ofNat k m + ⟨1, by omega⟩) :=
      cycleGraph_adj_of_succ hk _
    have hstep : p (j + Fin.ofNat k m) + p (j + Fin.ofNat k m + ⟨1, by omega⟩) = 1 :=
      hp _ _ hadj
    have hcast : Fin.ofNat k (m + 1) = Fin.ofNat k m + ⟨1, by omega⟩ := by
      ext
      simp [Fin.val_add, Nat.add_mod]
    rw [hcast, ← add_assoc]
    have hval : p (j + Fin.ofNat k m + ⟨1, by omega⟩) = 1 - p (j + Fin.ofNat k m) := by
      linarith
    rw [hval, ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hm1 : (m + 1) % 2 = 1 := by omega
      simp [hm, hm1]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1]

/-- If `k ≥ 3` is odd and `p : Fin k → ℝ` satisfies `p u + p v = 1` along edges of
`cycleGraph k`, then `p` is identically `1 / 2`. -/
theorem cycleGraph_adj_sum_eq_one_odd {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (p : Fin k → ℝ)
    (hp : ∀ u v : Fin k, (cycleGraph k).Adj u v → p u + p v = 1) :
    ∀ i : Fin k, p i = 1 / 2 := by
  let _ : NeZero k := ⟨by omega⟩
  intro i
  have h := cycleGraph_adj_sum_iterate hk p hp i k
  have hk_cast : Fin.ofNat k k = 0 := by
    ext
    simp
  have hk_mod : k % 2 = 1 := Nat.odd_iff.mp hodd
  rw [hk_cast, add_zero, hk_mod] at h
  simp only [one_ne_zero, ↓reduceIte] at h
  linarith

/-- If `k ≥ 3` is even and `p : Fin k → ℝ` takes values in `{0, 1}` with `p u + p v = 1` along
edges of `cycleGraph k`, then `p` is one of the two alternating `{0, 1}` colorings. -/
theorem cycleGraph_adj_sum_eq_one_even {k : ℕ} (hk : 3 ≤ k) (heven : Even k) (p : Fin k → ℝ)
    (hp01 : ∀ i : Fin k, p i = 0 ∨ p i = 1)
    (hp : ∀ u v : Fin k, (cycleGraph k).Adj u v → p u + p v = 1) :
    (∀ i : Fin k, p i = if i.1 % 2 = 0 then 1 else 0) ∨
      (∀ i : Fin k, p i = if i.1 % 2 = 0 then 0 else 1) := by
  obtain ⟨m, rfl⟩ := heven
  let _ : NeZero (m + m) := ⟨by omega⟩
  have h0 : ∀ i : Fin (m + m), p i = if i.1 % 2 = 0 then p 0 else 1 - p 0 := by
    intro i
    have h := cycleGraph_adj_sum_iterate hk p hp 0 i.1
    have hi : (0 : Fin (m + m)) + Fin.ofNat (m + m) i.1 = i := by
      ext
      simp
    rwa [hi] at h
  rcases hp01 0 with hzero | hone
  · right
    intro i
    rw [h0 i, hzero]
    norm_num
  · left
    intro i
    rw [h0 i, hone]
    norm_num

end CycleClassification

/-! ### 4. Bipartiteness of Line Graphs of Bipartite Graphs with Maximum Degree ≤ 2 -/

section LineGraphBipartite

private lemma exists_odd_isCycle_of_not_isBipartite {α : Type*} {H : SimpleGraph α}
    (hnb : ¬ H.IsBipartite) : ∃ (u : α) (c : H.Walk u u), c.IsCycle ∧ Odd c.length := by
  classical
  have hex : ∃ n : ℕ, ∃ (u : α) (w : H.Walk u u), Odd w.length ∧ w.length = n := by
    rw [isBipartite_iff_forall_walk_even_length] at hnb
    push Not at hnb
    obtain ⟨u, w, hw⟩ := hnb
    exact ⟨w.length, u, w, hw, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨u, w, hw_odd, hw_len⟩ := Nat.find_spec hex
  have hmin : ∀ (u' : α) (w' : H.Walk u' u'), Odd w'.length → n₀ ≤ w'.length :=
    fun u' w' hw' ↦ Nat.find_min' hex ⟨u', w', hw', rfl⟩
  have hlen3 : 3 ≤ w.length := by
    by_contra hlt
    have hle : w.length ≤ 2 := by omega
    match w with
    | .nil => simp at hw_odd
    | .cons hadj .nil => exact H.irrefl hadj
    | .cons _ (.cons _ .nil) =>
      change Odd 2 at hw_odd
      exact (by decide : ¬ Odd 2) hw_odd
    | .cons _ (.cons _ (.cons _ _)) => simp at hle
  have hnot_nil : ¬ w.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have htail_path : w.tail.IsPath := by
    by_contra hnp
    rw [Walk.isPath_iff_isSubwalk_imp_nil] at hnp
    push Not at hnp
    obtain ⟨x, c, hc_sub, hc_nnil⟩ := hnp
    obtain ⟨p₁, p₂, hp_eq⟩ := hc_sub
    let p₁' : H.Walk u x := Walk.cons (w.adj_snd hnot_nil) p₁
    let w' : H.Walk u u := p₁'.append p₂
    have htail_len : w.tail.length = p₁.length + c.length + p₂.length := by
      rw [hp_eq, Walk.length_append, Walk.length_append]
    have hw_len_tail : w.length = w.tail.length + 1 :=
      (w.length_tail_add_one hnot_nil).symm
    have hw'_len : w'.length = p₁.length + p₂.length + 1 := by
      simp [w', p₁', Walk.length_append]
    have hlen_sum : w.length = c.length + w'.length := by
      rw [hw_len_tail, htail_len, hw'_len]
      omega
    have hc_pos : 0 < c.length := Walk.not_nil_iff_lt_length.mp hc_nnil
    have hw'_pos : 0 < w'.length := by
      simp [w', p₁', Walk.length_append]
    by_cases hc_odd : Odd c.length
    · have := hmin x c hc_odd; omega
    · by_cases hw'_odd : Odd w'.length
      · have := hmin u w' hw'_odd; omega
      · have hev : Even w.length := hlen_sum ▸
          (Nat.not_odd_iff_even.mp hc_odd).add (Nat.not_odd_iff_even.mp hw'_odd)
        exact (Nat.not_even_iff_odd.mpr hw_odd) hev
  exact ⟨u, w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨htail_path, hlen3⟩, hw_odd⟩

private lemma adj_of_ne_of_mem_edge {V : Type*} {G : SimpleGraph V} {e : G.edgeSet} {x y : V}
    (hx : x ∈ (e : Sym2 V)) (hy : y ∈ (e : Sym2 V)) (hne : x ≠ y) : G.Adj x y := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he
    simp only [Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hne rfl).elim

private lemma boolColoring_iterate {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool)
    {k : ℕ} (hk : 1 < k) (v : Fin k → V) (hadj : ∀ i : Fin k, G.Adj (v i) (v (i + ⟨1, hk⟩)))
    (n : ℕ) :
    let _ : NeZero k := ⟨by omega⟩
    col (v ⟨n % k, Nat.mod_lt n (by omega)⟩) = if n % 2 = 0 then col (v 0) else !(col (v 0)) := by
  let _ : NeZero k := ⟨by omega⟩
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_ne : col (v ⟨m % k, Nat.mod_lt m (by omega)⟩) ≠
        col (v (⟨m % k, Nat.mod_lt m (by omega)⟩ + ⟨1, hk⟩)) :=
      col.valid (hadj ⟨m % k, Nat.mod_lt m (by omega)⟩)
    have hidx : (⟨m % k, Nat.mod_lt m (by omega)⟩ + ⟨1, hk⟩ : Fin k) =
        ⟨(m + 1) % k, Nat.mod_lt (m + 1) (by omega)⟩ := by
      ext
      simp [Fin.val_add, Nat.add_mod]
    rw [hidx] at hm_ne
    have hflip : col (v ⟨(m + 1) % k, Nat.mod_lt (m + 1) (by omega)⟩) =
        !(col (v ⟨m % k, Nat.mod_lt m (by omega)⟩)) := by
      cases h1 : col (v ⟨m % k, Nat.mod_lt m (by omega)⟩) <;>
        cases h2 : col (v ⟨(m + 1) % k, Nat.mod_lt (m + 1) (by omega)⟩) <;> simp_all
    rw [hflip, ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hm1 : (m + 1) % 2 = 1 := by omega
      simp [hm, hm1]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1]

/-- The line graph of a finite bipartite simple graph of maximum degree at most `2` is
bipartite. -/
theorem isBipartite_lineGraph_of_isBipartite_of_degree_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hb : G.IsBipartite) (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 2) :
    G.lineGraph.IsBipartite := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hnb
  obtain ⟨e₀, c, hc, hodd⟩ := exists_odd_isCycle_of_not_isBipartite hnb
  let k := c.length
  have hk3 : 3 ≤ k := hc.three_le_length
  have hk1 : 1 < k := by omega
  let _ : NeZero k := ⟨by omega⟩
  let e : Fin k → G.edgeSet := fun i ↦ c.getVert i.1
  have he_inj : Function.Injective e := by
    intro i j hij
    ext
    exact hc.getVert_injOn' (by simp [Set.mem_ofPred_eq]; omega)
      (by simp [Set.mem_ofPred_eq]; omega) hij
  have he_adj : ∀ i : Fin k, G.lineGraph.Adj (e i) (e (i + ⟨1, hk1⟩)) := by
    intro i
    by_cases hi : i.1 + 1 = k
    · have hmod : (i + ⟨1, hk1⟩).1 = 0 := by simp [Fin.val_add, hi]
      have hi_eq : i.1 = k - 1 := by omega
      change G.lineGraph.Adj (c.getVert i.1) (c.getVert (i + ⟨1, hk1⟩).1)
      rw [hmod, hi_eq, Walk.getVert_zero]
      exact c.adj_penultimate hc.not_nil
    · have hmod : (i + ⟨1, hk1⟩).1 = i.1 + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.1 + 1 < k)]
      change G.lineGraph.Adj (c.getVert i.1) (c.getVert (i + ⟨1, hk1⟩).1)
      rw [hmod]
      exact c.adj_getVert_succ (by omega)
  have hv_ex : ∀ i : Fin k, ∃ v : V, v ∈ (e i : Sym2 V) ∧ v ∈ (e (i + ⟨1, hk1⟩) : Sym2 V) :=
    fun i ↦ (lineGraph_adj_iff_exists.mp (he_adj i)).2
  let v : Fin k → V := fun i ↦ (hv_ex i).choose
  have hv_mem : ∀ i : Fin k, v i ∈ (e i : Sym2 V) ∧ v i ∈ (e (i + ⟨1, hk1⟩) : Sym2 V) :=
    fun i ↦ (hv_ex i).choose_spec
  have hv_ne : ∀ i : Fin k, v i ≠ v (i + ⟨1, hk1⟩) := by
    intro i heq
    let w := v i
    have hw0 : w ∈ (e i : Sym2 V) := (hv_mem i).1
    have hw1 : w ∈ (e (i + ⟨1, hk1⟩) : Sym2 V) := (hv_mem i).2
    have hw2 : w ∈ (e (i + ⟨1, hk1⟩ + ⟨1, hk1⟩) : Sym2 V) := by
      dsimp only [w]
      rw [heq]
      exact (hv_mem (i + ⟨1, hk1⟩)).2
    have hne01 : i ≠ i + ⟨1, hk1⟩ := by
      intro h
      have h1 : (⟨1, hk1⟩ : Fin k) = 0 := by simpa using h.symm
      have : (1 : ℕ) = 0 := congrArg Fin.val h1
      omega
    have hne12 : i + ⟨1, hk1⟩ ≠ i + ⟨1, hk1⟩ + ⟨1, hk1⟩ := by
      intro h
      have h1 : (⟨1, hk1⟩ : Fin k) = 0 := by simpa using h.symm
      have : (1 : ℕ) = 0 := congrArg Fin.val h1
      omega
    have hne02 : i ≠ i + ⟨1, hk1⟩ + ⟨1, hk1⟩ := by
      intro h
      have h2 : (⟨1, hk1⟩ + ⟨1, hk1⟩ : Fin k) = 0 := by
        rw [add_assoc] at h
        simpa using h.symm
      have h2v : (2 : ℕ) % k = 0 := by
        have := congrArg Fin.val h2
        simpa [Fin.val_add] using this
      rw [Nat.mod_eq_of_lt (by omega)] at h2v
      omega
    let S : Finset (Sym2 V) := {(e i : Sym2 V), (e (i + ⟨1, hk1⟩) : Sym2 V),
      (e (i + ⟨1, hk1⟩ + ⟨1, hk1⟩) : Sym2 V)}
    have hS_card : S.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h ↦ hne12 (he_inj (Subtype.ext h))
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hne01 (he_inj (Subtype.ext h))
        · exact hne02 (he_inj (Subtype.ext h))
    have hS_sub : (S : Set (Sym2 V)) ⊆ G.incidenceSet w := by
      intro x hx
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨(e i).2, hw0⟩
      · exact ⟨(e (i + ⟨1, hk1⟩)).2, hw1⟩
      · exact ⟨(e (i + ⟨1, hk1⟩ + ⟨1, hk1⟩)).2, hw2⟩
    have hle : 3 ≤ (G.incidenceSet w).ncard := by
      rw [← hS_card, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hS_sub (Set.toFinite _)
    rw [G.ncard_incidenceSet, ← G.ncard_neighborSet] at hle
    have := hdeg w
    omega
  have hv_adj : ∀ i : Fin k, G.Adj (v i) (v (i + ⟨1, hk1⟩)) := fun i ↦
    adj_of_ne_of_mem_edge (hv_mem i).2 (hv_mem (i + ⟨1, hk1⟩)).1 (hv_ne i)
  obtain ⟨c2⟩ := hb
  let col : G.Coloring Bool := recolorOfEquiv G finTwoEquiv c2
  have hres := boolColoring_iterate col hk1 v hv_adj k
  have hk_mod : k % k = 0 := Nat.mod_self k
  have hk_odd : k % 2 = 1 := Nat.odd_iff.mp hodd
  simp only [hk_mod, hk_odd, one_ne_zero, ↓reduceIte] at hres
  cases h0 : col (v 0) <;> simp_all

end LineGraphBipartite

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness**: the line graph of `cycleGraph 4` has a perfect matching. -/
theorem exists_isPerfectMatching_lineGraph_cycleGraph_four :
    ∃ M : (cycleGraph 4).lineGraph.Subgraph, M.IsPerfectMatching := by
  refine exists_isPerfectMatching_lineGraph_of_connected_even
    (connected_cycleGraph_add_one (n := 3)) ?_
  have hsum := (cycleGraph 4).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 := fun v ↦
    cycleGraph_degree_three_le (n := 1)
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hcard : (cycleGraph 4).edgeFinset.card = 4 := by omega
  rw [← Set.ncard_coe_finset, coe_edgeFinset] at hcard
  rw [hcard]
  decide

/-- **Negative sharpness witness**: the line graph of `cycleGraph 3` has no perfect matching
since `cycleGraph 3` has an odd number (`3`) of edges. -/
theorem not_exists_isPerfectMatching_lineGraph_cycleGraph_three :
    ¬ ∃ M : (cycleGraph 3).lineGraph.Subgraph, M.IsPerfectMatching := by
  rintro ⟨M, hM⟩
  have heven := hM.even_card
  have hsum := (cycleGraph 3).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin 3, (cycleGraph 3).degree v = 2 := fun v ↦
    cycleGraph_degree_three_le (n := 0)
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [edgeFinset_card] at hsum
  have hcard : Fintype.card (cycleGraph 3).edgeSet = 3 := by omega
  rw [hcard] at heven
  exact (by decide : ¬ Even 3) heven

/-- **Negative sharpness witness**: the line graph of `⊤ : SimpleGraph (Fin 3)` (which has
maximum degree `2` and is non-bipartite) is not bipartite. -/
theorem not_isBipartite_lineGraph_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).lineGraph.IsBipartite := by
  intro hb
  let e0 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by simp⟩
  let e1 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by simp⟩
  let e2 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(2, 0), by simp⟩
  have h01 : (⊤ : SimpleGraph (Fin 3)).lineGraph.Adj e0 e1 :=
    lineGraph_adj_iff_exists.mpr ⟨by decide, 1, by simp [e0], by simp [e1]⟩
  have h12 : (⊤ : SimpleGraph (Fin 3)).lineGraph.Adj e1 e2 :=
    lineGraph_adj_iff_exists.mpr ⟨by decide, 2, by simp [e1], by simp [e2]⟩
  have h20 : (⊤ : SimpleGraph (Fin 3)).lineGraph.Adj e2 e0 :=
    lineGraph_adj_iff_exists.mpr ⟨by decide, 0, by simp [e2], by simp [e0]⟩
  let w : (⊤ : SimpleGraph (Fin 3)).lineGraph.Walk e0 e0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  have hw_odd : Odd w.length := by change Odd 3; decide
  have hthree : 3 ≤ (⊤ : SimpleGraph (Fin 3)).lineGraph.chromaticNumber :=
    Walk.three_le_chromaticNumber_of_odd_loop w hw_odd
  have hle : (⊤ : SimpleGraph (Fin 3)).lineGraph.chromaticNumber ≤ 2 :=
    chromaticNumber_le_two_iff_isBipartite.mpr hb
  exact absurd (hthree.trans hle) (by decide)

end Witnesses

end SimpleGraph
