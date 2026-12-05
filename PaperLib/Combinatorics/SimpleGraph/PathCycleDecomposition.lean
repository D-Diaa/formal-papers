module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleMultiples
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.Trails
import PaperLib.Combinatorics.SimpleGraph.LovaszCovering

/-!
# Edge-Disjoint Path and Cycle Decompositions and Lovász's Covering Theorem

This module develops edge-disjoint decompositions of simple graphs (`SimpleGraph V`) into nonempty
simple paths and simple cycles, tree-like (bipartite-incidence acyclic) decompositions,
degree-counting lower bounds, unconditional base cases and infinite sharpness families under
standard Lean axioms, and a complete proof under standard Lean axioms of Lovász's (1968)
path-cycle covering theorem:

1. **Nonempty path/cycle edge sets and bounded decompositions (`def:sg_path_cycle_decomp`)**:
   - `SimpleGraph.edgeIncidentVertices`: vertices incident to at least one edge in `S`.
   - `SimpleGraph.IsPathOrCycleEdgeSet`: nonempty edge sets realized by a simple path or
     simple cycle.
   - `SimpleGraph.HasPathCycleDecompositionLe`: existence of `k ≤ m` pairwise edge-disjoint
     nonempty paths and cycles partitioning `G.edgeSet`.
2. **Vertex-degree bound under standard Lean axioms (`prop:sg_pcd_degree_bound`)**:
   - Every path or cycle edge set contains at most `2` edges incident to any vertex `v`, yielding
     `SimpleGraph.degree_le_two_mul_of_hasPathCycleDecompositionLe`: `G.degree v ≤ 2 * m`.
3. **Unconditional base cases and sharpness witnesses (`prop:sg_pcd_base_and_sharpness`)**:
   - Base cases under standard Lean axioms: `⊥`, `pathGraph n`, `cycleGraph n` (`3 ≤ n`),
     `completeGraph (Fin 4)` (`2` paths), and `completeGraph (Fin 5)` (`2` cycles).
   - Infinite sharpness families for Lovász's `⌊n / 2⌋` bound: `starGraph (0 : Fin (2 * m))` and
     `windmillGraph (2 * m + 1)` both satisfy `¬ G.HasPathCycleDecompositionLe (m - 1)` for
     all `m ≥ 1`, plus non-exactness of `⌊n / 2⌋` nonempty parts on `⊥` (`2 ≤ n`).
4. **Tree-like decompositions and separation (`def:sg_tree_like_pcd`,
   `prop:sg_tree_like_pcd_basic`)**:
   - `SimpleGraph.componentIncidenceGraph` and `SimpleGraph.IsTreeLikePathCycleDecomposition`:
     captures decompositions whose bipartite component-vertex incidence graph is acyclic (so in
     particular any two distinct parts share at most one vertex).
   - Separation witnesses: `cycleGraph 3` admits a `1`-component tree-like decomposition but no
     `3`-edge tree-like decomposition; the `5`-vertex triangle with two pendant leaves admits a
     size-`2` decomposition, admits no size-`≤ 2` tree-like decomposition, and admits a size-`3`
     tree-like decomposition.
5. **Lovász's Theorem (`thm:sg_lovasz_path_cycle_decomp`)**:
   - `SimpleGraph.exists_hasPathCycleDecompositionLe_half_card` (proved under standard Lean axioms
     via `PaperLib.exists_pathCycleDecomposition_half_card`) and its corollaries
     `SimpleGraph.exists_hasPathCycleDecompositionLe_fintype_half_card` and
     `SimpleGraph.exists_hasPathCycleDecompositionLe_of_half_card_le`.

## Main declarations

* `SimpleGraph.edgeIncidentVertices`, `SimpleGraph.IsPathOrCycleEdgeSet`,
  `SimpleGraph.HasPathCycleDecompositionLe`
* `SimpleGraph.degree_le_two_mul_of_hasPathCycleDecompositionLe`
* `SimpleGraph.hasPathCycleDecompositionLe_bot`,
  `SimpleGraph.hasPathCycleDecompositionLe_pathGraph`,
  `SimpleGraph.hasPathCycleDecompositionLe_cycleGraph`,
  `SimpleGraph.hasPathCycleDecompositionLe_completeGraph_four`,
  `SimpleGraph.hasPathCycleDecompositionLe_completeGraph_five`
* `SimpleGraph.not_hasPathCycleDecompositionLe_starGraph`,
  `SimpleGraph.not_hasPathCycleDecompositionLe_windmillGraph`,
  `SimpleGraph.not_exact_half_card_pathCycleDecomposition_bot`
* `SimpleGraph.componentIncidenceGraph`, `SimpleGraph.IsTreeLikePathCycleDecomposition`,
  `SimpleGraph.IsTreeLikePathCycleDecomposition.subsingleton_inter`,
  `SimpleGraph.not_isTreeLikePathCycleDecomposition_cycleThree_edges`,
  `SimpleGraph.witness_treeLike_separation_fin5`
* `SimpleGraph.exists_hasPathCycleDecompositionLe_half_card`,
  `SimpleGraph.exists_hasPathCycleDecompositionLe_fintype_half_card`,
  `SimpleGraph.exists_hasPathCycleDecompositionLe_of_half_card_le`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Nonempty Path/Cycle Edge Sets and Bounded Decompositions -/

section BasicDefs

variable {V W : Type*}

/-- The set of vertices incident to at least one edge in `S : Set (Sym2 V)`. -/
def edgeIncidentVertices (S : Set (Sym2 V)) : Set V :=
  {v : V | ∃ e ∈ S, v ∈ e}

/-- Definitional expansion of `SimpleGraph.edgeIncidentVertices`. -/
theorem edgeIncidentVertices_def (S : Set (Sym2 V)) :
    edgeIncidentVertices S = {v : V | ∃ e ∈ S, v ∈ e} := rfl

@[simp, grind =]
theorem mem_edgeIncidentVertices {S : Set (Sym2 V)} {v : V} :
    v ∈ edgeIncidentVertices S ↔ ∃ e ∈ S, v ∈ e := Iff.rfl

theorem edgeIncidentVertices_map (f : V → W) (S : Set (Sym2 V)) :
    edgeIncidentVertices (Sym2.map f '' S) = f '' edgeIncidentVertices S := by
  ext w; constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hw⟩
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hw
    exact ⟨v, ⟨e, he, hv⟩, rfl⟩
  · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩
    exact ⟨Sym2.map f e, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨v, hv, rfl⟩⟩

/-- `S : Set (Sym2 V)` is a *nonempty path or cycle edge set* in `G` if `S.Nonempty` and `S` is the
edge set of a simple path `p : G.Walk u v` (`p.IsPath`) or a simple cycle `c : G.Walk u u`
(`c.IsCycle`). -/
def IsPathOrCycleEdgeSet (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  S.Nonempty ∧
    ((∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.edgeSet = S) ∨
     (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.edgeSet = S))

/-- Definitional expansion of `SimpleGraph.IsPathOrCycleEdgeSet`. -/
theorem isPathOrCycleEdgeSet_def (G : SimpleGraph V) (S : Set (Sym2 V)) :
    G.IsPathOrCycleEdgeSet S =
      (S.Nonempty ∧
        ((∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.edgeSet = S) ∨
         (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.edgeSet = S))) := rfl

/-- Logical characterization of `SimpleGraph.IsPathOrCycleEdgeSet`. -/
@[simp, grind =]
theorem isPathOrCycleEdgeSet_iff {G : SimpleGraph V} {S : Set (Sym2 V)} :
    G.IsPathOrCycleEdgeSet S ↔
      S.Nonempty ∧
        ((∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.edgeSet = S) ∨
         (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.edgeSet = S)) := Iff.rfl

theorem Walk.IsPath.isPathOrCycleEdgeSet {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hne : p.edgeSet.Nonempty) : G.IsPathOrCycleEdgeSet p.edgeSet :=
  ⟨hne, Or.inl ⟨u, v, p, hp, rfl⟩⟩

theorem Walk.IsCycle.isPathOrCycleEdgeSet {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : G.IsPathOrCycleEdgeSet c.edgeSet := by
  have hne : c.edgeSet.Nonempty := by
    cases h : c with
    | nil => exact absurd h hc.ne_nil
    | @cons _ y _ hadj q => exact ⟨s(u, y), by simp⟩
  exact ⟨hne, Or.inr ⟨u, c, hc, rfl⟩⟩

theorem IsPathOrCycleEdgeSet.subset_edgeSet {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : G.IsPathOrCycleEdgeSet S) : S ⊆ G.edgeSet := by
  rcases hS with ⟨_, ⟨u, v, p, _, rfl⟩ | ⟨u, c, _, rfl⟩⟩
  · exact fun e he ↦ p.edges_subset_edgeSet (Walk.mem_edgeSet.mp he)
  · exact fun e he ↦ c.edges_subset_edgeSet (Walk.mem_edgeSet.mp he)

private lemma mem_edgeIncidentVertices_of_walk {G : SimpleGraph V} :
    ∀ {u v : V} {p : G.Walk u v}, p.edges ≠ [] → ∀ {w : V},
      w ∈ p.support → w ∈ edgeIncidentVertices p.edgeSet
  | _, _, .nil, hne, _, _ => absurd rfl hne
  | u, _, .cons (v := y) _ .nil, _, w, hw => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨s(w, y), by simp, Sym2.mem_mk_left _ _⟩
    · exact ⟨s(u, w), by simp, Sym2.mem_mk_right _ _⟩
  | u, _, .cons (v := x) _ (.cons (v := y) hxy r), _, w, hw => by
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨s(w, x), by simp, Sym2.mem_mk_left _ _⟩
    · obtain ⟨e, he, hwe⟩ := mem_edgeIncidentVertices_of_walk (p := Walk.cons hxy r)
        (by simp) hw'
      exact ⟨e, by
        simp only [Walk.mem_edgeSet, Walk.edges_cons, List.mem_cons] at he ⊢
        exact Or.inr he, hwe⟩

theorem IsPathOrCycleEdgeSet.edgeIncidentVertices_eq_support {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hne : p.edgeSet.Nonempty) :
    edgeIncidentVertices p.edgeSet = {w : V | w ∈ p.support} := by
  ext w; constructor
  · rintro ⟨e, he, hw⟩
    exact Walk.mem_support_of_mem_edges (Walk.mem_edgeSet.mp he) hw
  · intro hw
    cases h : p with
    | nil => simp [h, Walk.edgeSet] at hne
    | cons hadj q => exact mem_edgeIncidentVertices_of_walk (by simp) (h ▸ hw)

theorem Iso.isPathOrCycleEdgeSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (S : Set (Sym2 V)) :
    H.IsPathOrCycleEdgeSet (Sym2.map φ '' S) ↔ G.IsPathOrCycleEdgeSet S := by
  constructor
  · rintro ⟨hne, ⟨a, b, q, hq, heq⟩ | ⟨a, c, hc, heq⟩⟩
    · refine ⟨hne.of_image, Or.inl ?_⟩
      refine ⟨φ.symm a, φ.symm b, (q.map φ.symm.toHom).copy rfl rfl,
        hq.map φ.symm.injective, ?_⟩
      rw [Walk.edgeSet_copy, Walk.edgeSet_map, heq, Set.image_image]
      ext e
      simp only [Set.mem_image, Sym2.map_map, Function.comp_apply]
      constructor
      · rintro ⟨e', he', rfl⟩
        simpa [Sym2.map_id] using he'
      · intro he'
        exact ⟨e, he', by simp⟩
    · refine ⟨hne.of_image, Or.inr ?_⟩
      refine ⟨φ.symm a, c.map φ.symm.toHom, hc.map φ.symm.injective, ?_⟩
      rw [Walk.edgeSet_map, heq, Set.image_image]
      ext e
      simp only [Set.mem_image, Sym2.map_map, Function.comp_apply]
      constructor
      · rintro ⟨e', he', rfl⟩
        simpa [Sym2.map_id] using he'
      · intro he'
        exact ⟨e, he', by simp⟩
  · rintro ⟨hne, ⟨a, b, p, hp, heq⟩ | ⟨a, c, hc, heq⟩⟩
    · refine ⟨hne.image _, Or.inl ?_⟩
      exact ⟨φ a, φ b, p.map φ.toHom, hp.map φ.injective, by rw [Walk.edgeSet_map, heq]; rfl⟩
    · refine ⟨hne.image _, Or.inr ?_⟩
      exact ⟨φ a, c.map φ.toHom, hc.map φ.injective, by rw [Walk.edgeSet_map, heq]; rfl⟩

/-- `G` admits a decomposition into at most `m` pairwise edge-disjoint nonempty paths and cycles
if there exist `k ≤ m` and `S : Fin k → Set (Sym2 V)` of nonempty path or cycle edge sets that
are pairwise disjoint and whose union is `G.edgeSet`. -/
def HasPathCycleDecompositionLe (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (S : Fin k → Set (Sym2 V)),
    k ≤ m ∧
    (∀ i, G.IsPathOrCycleEdgeSet (S i)) ∧
    Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
    (⋃ i, S i) = G.edgeSet

/-- Definitional expansion of `SimpleGraph.HasPathCycleDecompositionLe`. -/
theorem hasPathCycleDecompositionLe_def (G : SimpleGraph V) (m : ℕ) :
    G.HasPathCycleDecompositionLe m =
      (∃ (k : ℕ) (S : Fin k → Set (Sym2 V)),
        k ≤ m ∧
        (∀ i, G.IsPathOrCycleEdgeSet (S i)) ∧
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (⋃ i, S i) = G.edgeSet) := rfl

/-- Logical characterization of `SimpleGraph.HasPathCycleDecompositionLe`. -/
@[simp, grind =]
theorem hasPathCycleDecompositionLe_iff {G : SimpleGraph V} {m : ℕ} :
    G.HasPathCycleDecompositionLe m ↔
      ∃ (k : ℕ) (S : Fin k → Set (Sym2 V)),
        k ≤ m ∧
        (∀ i, G.IsPathOrCycleEdgeSet (S i)) ∧
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (⋃ i, S i) = G.edgeSet := Iff.rfl

theorem HasPathCycleDecompositionLe.mono {G : SimpleGraph V} {m₁ m₂ : ℕ}
    (h : G.HasPathCycleDecompositionLe m₁) (hm : m₁ ≤ m₂) :
    G.HasPathCycleDecompositionLe m₂ := by
  obtain ⟨k, S, hk, hS, hdisj, hunion⟩ := h
  exact ⟨k, S, hk.trans hm, hS, hdisj, hunion⟩

private lemma hasPathCycleDecompositionLe_of_iso {V' W' : Type*}
    {G' : SimpleGraph V'} {H' : SimpleGraph W'} (φ : G' ≃g H') {m : ℕ}
    (h : G'.HasPathCycleDecompositionLe m) : H'.HasPathCycleDecompositionLe m := by
  obtain ⟨k, S, hk, hS, hdisj, hunion⟩ := h
  refine ⟨k, fun i ↦ Sym2.map φ '' S i, hk,
    fun i ↦ (φ.isPathOrCycleEdgeSet_image_iff (S i)).mpr (hS i),
    fun i j hij ↦ Set.disjoint_image_of_injective (Sym2.map.injective φ.injective) (hdisj hij),
    ?_⟩
  ext e
  induction e using Sym2.ind with | _ a b =>
  obtain ⟨a₀, rfl⟩ := φ.surjective a
  obtain ⟨b₀, rfl⟩ := φ.surjective b
  rw [Set.mem_iUnion, H'.mem_edgeSet, φ.map_adj_iff, ← G'.mem_edgeSet, ← hunion, Set.mem_iUnion]
  exact exists_congr fun i ↦ (Sym2.map.injective φ.injective).mem_set_image (a := s(a₀, b₀))

theorem Iso.hasPathCycleDecompositionLe_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (m : ℕ) :
    G.HasPathCycleDecompositionLe m ↔ H.HasPathCycleDecompositionLe m :=
  ⟨hasPathCycleDecompositionLe_of_iso φ, hasPathCycleDecompositionLe_of_iso φ.symm⟩

end BasicDefs

/-! ### 2. Vertex-Degree Counting Bound Under Standard Lean Axioms -/

section DegreeBound

variable {V : Type*}

private lemma countP_edges_mem_eq_zero_of_notMem_support [DecidableEq V] {G : SimpleGraph V}
    {u v w : V} (p : G.Walk u v) (hw : w ∉ p.support) :
    p.edges.countP (fun e ↦ w ∈ e) = 0 := by
  rw [List.countP_eq_zero]
  intro e he hwe
  exact hw (Walk.mem_support_of_mem_edges he (by simpa using hwe))

private lemma countP_edges_mem_le_of_isPath [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V} {p : G.Walk u v}, p.IsPath → ∀ w : V,
      p.edges.countP (fun e ↦ w ∈ e) ≤ if w = u then 1 else 2
  | _, _, .nil, _, w => by simp
  | u, _, .cons (v := y) hadj q, hp, w => by
    have hq : q.IsPath := hp.of_cons
    have hu_notMem : u ∉ q.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    rw [Walk.edges_cons, List.countP_cons]
    by_cases hwu : w = u
    · subst hwu
      have h0 : q.edges.countP (fun e ↦ w ∈ e) = 0 :=
        countP_edges_mem_eq_zero_of_notMem_support q hu_notMem
      simp [h0]
    · have ih := countP_edges_mem_le_of_isPath hq w
      by_cases hwy : w = y
      · subst hwy
        simp only [hwu, ↓reduceIte] at ih ⊢
        simp [ih]
      · have hnot : ¬ (w ∈ (s(u, y) : Sym2 V)) := by
          simp [Sym2.mem_iff, hwu, hwy]
        simp only [hwu, ↓reduceIte]
        simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        split_ifs at ih; omega

private lemma countP_edges_mem_le_two_of_isCycle [DecidableEq V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (w : V) :
    c.edges.countP (fun e ↦ w ∈ e) ≤ 2 := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ y _ hadj q =>
    have hq : q.IsPath :=
      { isTrail := hc.isTrail.of_cons
        support_nodup := by simpa [Walk.support_cons] using hc.support_nodup }
    rw [Walk.edges_cons, List.countP_cons]
    by_cases hwu : w = u
    · subst hwu
      have hrev : q.edges.countP (fun e ↦ w ∈ e) = q.reverse.edges.countP (fun e ↦ w ∈ e) := by
        rw [Walk.edges_reverse, List.countP_reverse]
      have h1 := countP_edges_mem_le_of_isPath hq.reverse w
      simp only [↓reduceIte] at h1
      rw [hrev]
      split_ifs <;> omega
    · have h1 := countP_edges_mem_le_of_isPath hq w
      by_cases hwy : w = y
      · subst hwy
        simp only [↓reduceIte] at h1
        simp
        omega
      · have hnot : ¬ (w ∈ (s(u, y) : Sym2 V)) := by
          simp [Sym2.mem_iff, hwu, hwy]
        simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        split_ifs at h1; omega

private lemma card_filter_le_two_of_isPathOrCycleEdgeSet [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set (Sym2 V)} {v : V}
    [DecidablePred (fun e ↦ e ∈ S ∧ v ∈ e)] (hS : G.IsPathOrCycleEdgeSet S) :
    (G.edgeFinset.filter (fun e ↦ e ∈ S ∧ v ∈ e)).card ≤ 2 := by
  classical
  have hbound : ∀ {u w : V} (p : G.Walk u w), p.IsTrail → p.edgeSet = S →
      (∀ z, p.edges.countP (fun e ↦ z ∈ e) ≤ 2) →
      (G.edgeFinset.filter (fun e ↦ e ∈ S ∧ v ∈ e)).card ≤ 2 := by
    intro u w p ht heq hcnt
    have hsub : G.edgeFinset.filter (fun e ↦ e ∈ S ∧ v ∈ e) ⊆ ht.edgesFinset.filter (v ∈ ·) := by
      intro e he
      rw [Finset.mem_filter] at he ⊢
      refine ⟨?_, he.2.2⟩
      have heS : e ∈ p.edgeSet := heq ▸ he.2.1
      simpa [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet] using heS
    refine le_trans (Finset.card_le_card hsub) ?_
    have hcard : (ht.edgesFinset.filter (v ∈ ·)).card = p.edges.countP (fun e ↦ v ∈ e) := by
      rw [Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter]
      exact Multiset.coe_countP _ _
    rw [hcard]
    exact hcnt v
  rcases hS with ⟨_, ⟨u, w, p, hp, rfl⟩ | ⟨u, c, hc, rfl⟩⟩
  · refine hbound p hp.isTrail rfl fun z ↦ ?_
    have hle := countP_edges_mem_le_of_isPath hp z
    split_ifs at hle <;> omega
  · exact hbound c hc.isTrail rfl (countP_edges_mem_le_two_of_isCycle hc)

/-- **Vertex-degree bound**: if `G` admits a decomposition into at most `m` edge-disjoint paths
and cycles, then every vertex of `G` has degree at most `2 * m`. -/
theorem degree_le_two_mul_of_hasPathCycleDecompositionLe [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (h : G.HasPathCycleDecompositionLe m) (v : V) :
    G.degree v ≤ 2 * m := by
  classical
  obtain ⟨k, S, hk, hS, hdisj, hunion⟩ := h
  let E : Fin k → Finset (Sym2 V) := fun i ↦ G.edgeFinset.filter (fun e ↦ e ∈ S i ∧ v ∈ e)
  have hbi : Finset.univ.biUnion E = G.incidenceFinset v := by
    ext e
    simp only [E, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      incidenceFinset_eq_filter, mem_edgeFinset]
    constructor
    · rintro ⟨i, heG, _, hve⟩
      exact ⟨heG, hve⟩
    · rintro ⟨heG, hve⟩
      have heU : e ∈ ⋃ i, S i := hunion ▸ heG
      rw [Set.mem_iUnion] at heU
      obtain ⟨i, hei⟩ := heU
      exact ⟨i, heG, hei, hve⟩
  have hpair : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) E := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun e hei hej ↦ by
      rw [Finset.mem_filter] at hei hej
      exact Set.disjoint_left.mp (hdisj hij) hei.2.1 hej.2.1
  rw [← card_incidenceFinset_eq_degree, ← hbi, Finset.card_biUnion hpair]
  calc
    ∑ i : Fin k, (E i).card ≤ ∑ _i : Fin k, 2 :=
      Finset.sum_le_sum fun i _ ↦ card_filter_le_two_of_isPathOrCycleEdgeSet (hS i)
    _ = 2 * k := by simp [Finset.sum_const, mul_comm]
    _ ≤ 2 * m := Nat.mul_le_mul_left 2 hk

end DegreeBound

/-! ### 3. Unconditional Base Cases and Sharpness Families Under Standard Lean Axioms -/

section BaseCasesAndSharpness

variable {V : Type*}

/-- Every edgeless simple graph `⊥` admits a `0`-component (hence `m`-component) path-cycle
decomposition. -/
theorem hasPathCycleDecompositionLe_bot (m : ℕ) :
    (⊥ : SimpleGraph V).HasPathCycleDecompositionLe m :=
  ⟨0, Fin.elim0, Nat.zero_le m, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- Every simple graph on a subsingleton vertex type admits an `m`-component path-cycle
decomposition. -/
@[nontriviality]
theorem HasPathCycleDecompositionLe.of_subsingleton [Subsingleton V] {G : SimpleGraph V}
    (m : ℕ) : G.HasPathCycleDecompositionLe m := by
  have hbot : G = ⊥ := by ext u v; cases Subsingleton.elim u v; simp
  exact hbot ▸ hasPathCycleDecompositionLe_bot m

private def pathGraphWalk : ∀ (n k : ℕ) (hk : k < n), (pathGraph n).Walk ⟨0, by omega⟩ ⟨k, hk⟩
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ + 1, 0, _ => .nil
  | n + 1, k + 1, hk =>
    (pathGraphWalk (n + 1) k (by omega)).concat (pathGraph_adj.mpr (Or.inl rfl))

private lemma support_pathGraphWalk (n k : ℕ) (hk : k < n) (x : Fin n) :
    x ∈ (pathGraphWalk n k hk).support ↔ x.val ≤ k := by
  induction k with
  | zero =>
    cases n with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ m =>
      change x ∈ (Walk.nil : (pathGraph (m + 1)).Walk ⟨0, by omega⟩ ⟨0, hk⟩).support ↔
        x.val ≤ 0
      simp only [Walk.support_nil, List.mem_singleton, Fin.ext_iff]
      omega
  | succ k ih =>
    cases n with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ m =>
      rw [pathGraphWalk, Walk.support_concat, List.mem_append, List.mem_singleton,
        ih (by omega), Fin.ext_iff]
      dsimp only
      omega

private lemma isPath_pathGraphWalk (n k : ℕ) (hk : k < n) :
    (pathGraphWalk n k hk).IsPath := by
  induction k with
  | zero =>
    cases n with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ m => exact Walk.IsPath.nil
  | succ k ih =>
    cases n with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ m =>
      rw [pathGraphWalk, Walk.isPath_concat]
      refine ⟨ih (by omega), ?_⟩
      rw [support_pathGraphWalk]
      dsimp only
      omega

private lemma edges_pathGraphWalk : ∀ (n k : ℕ) (hk : k < n) {u v : Fin n},
    (pathGraph n).Adj u v → u.val ≤ k → v.val ≤ k →
    s(u, v) ∈ (pathGraphWalk n k hk).edges
  | 0, _, hk, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | m + 1, 0, _, u, v, huv, hu, hv => by
    rw [pathGraph_adj] at huv
    omega
  | m + 1, k + 1, hk, u, v, huv, hu, hv => by
    rw [pathGraphWalk, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton]
    rw [pathGraph_adj] at huv
    rcases huv with h | h
    · by_cases hvk : v.val = k + 1
      · right
        have huk : u.val = k := by omega
        simp [Fin.ext_iff, huk, hvk]
      · left
        exact edges_pathGraphWalk (m + 1) k (by omega) (pathGraph_adj.mpr (Or.inl h))
          (by omega) (by omega)
    · by_cases huk : u.val = k + 1
      · right
        have hvk : v.val = k := by omega
        simp [Fin.ext_iff, huk, hvk]
      · left
        exact edges_pathGraphWalk (m + 1) k (by omega) (pathGraph_adj.mpr (Or.inr h))
          (by omega) (by omega)

/-- Every finite path graph `pathGraph n` admits a decomposition into at most `⌊n / 2⌋` paths and
cycles (`0` if `n ≤ 1`, `1` path if `n ≥ 2`). -/
theorem hasPathCycleDecompositionLe_pathGraph (n : ℕ) :
    (pathGraph n).HasPathCycleDecompositionLe (n / 2) := by
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact HasPathCycleDecompositionLe.of_subsingleton (n / 2)
  · refine ⟨1, fun _ ↦ (pathGraphWalk n (n - 1) (by omega)).edgeSet, by omega, ?_,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
    · intro _
      refine (isPath_pathGraphWalk n (n - 1) (by omega)).isPathOrCycleEdgeSet ?_
      refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      rw [Walk.mem_edgeSet]
      exact edges_pathGraphWalk n (n - 1) (by omega) (pathGraph_adj.mpr (Or.inl rfl))
        (by simp) (by dsimp; omega)
    · ext e
      rw [Set.iUnion_const]
      induction e using Sym2.ind with | _ u v =>
      rw [Walk.mem_edgeSet, mem_edgeSet]
      refine ⟨fun he ↦ (pathGraphWalk n (n - 1) (by omega)).edges_subset_edgeSet he, fun huv ↦ ?_⟩
      exact edges_pathGraphWalk n (n - 1) (by omega) huv (by have := u.isLt; omega)
        (by have := v.isLt; omega)

/-- Every cycle graph `cycleGraph n` (`3 ≤ n`) is decomposed by a single cycle, hence admits a
decomposition into at most `⌊n / 2⌋` paths and cycles. -/
theorem hasPathCycleDecompositionLe_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).HasPathCycleDecompositionLe (n / 2) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let c := cycleGraph.cycle m
  have hc : c.IsCycle := cycleGraph.isCycle_cycle
  have hsub : hc.isTrail.edgesFinset ⊆ (cycleGraph (m + 3)).edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (c.edges_subset_edgeSet (by simpa [Walk.IsTrail.edgesFinset] using he))
  have hcard_c : hc.isTrail.edgesFinset.card = m + 3 := by
    have hlen : hc.isTrail.edgesFinset.card = c.length := by
      change Multiset.card (Multiset.ofList c.edges) = c.length
      simp
    rw [hlen, cycleGraph.length_cycle]
  have hcard_G : (cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
    have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 := by
      intro v
      rw [cycleGraph_degree_three_le]
    simp only [hdeg, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
    omega
  have hedgeFin : hc.isTrail.edgesFinset = (cycleGraph (m + 3)).edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hedgeSet : c.edgeSet = (cycleGraph (m + 3)).edgeSet := by
    ext e
    rw [← mem_edgeFinset, ← hedgeFin]
    simp [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet]
  refine ⟨1, fun _ ↦ c.edgeSet, by omega, fun _ ↦ hc.isPathOrCycleEdgeSet,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
  rw [Set.iUnion_const, hedgeSet]

/-- `K_4` (`completeGraph (Fin 4)`) decomposes into `2 = ⌊4 / 2⌋` edge-disjoint paths under
standard Lean axioms: `0 - 1 - 3 - 2` and `1 - 2 - 0 - 3`. -/
theorem hasPathCycleDecompositionLe_completeGraph_four :
    (completeGraph (Fin 4)).HasPathCycleDecompositionLe 2 := by
  let p₁ : (completeGraph (Fin 4)).Walk 0 2 :=
    .cons (v := 1) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil))
  let p₂ : (completeGraph (Fin 4)).Walk 1 3 :=
    .cons (v := 2) (by decide) (.cons (v := 0) (by decide) (.cons (by decide) .nil))
  have hp₁ : p₁.IsPath := by
    simp only [p₁, Walk.cons_isPath_iff, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, Walk.IsPath.nil, true_and]
    decide
  have hp₂ : p₂.IsPath := by
    simp only [p₂, Walk.cons_isPath_iff, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, Walk.IsPath.nil, true_and]
    decide
  let S : Fin 2 → Set (Sym2 (Fin 4)) :=
    fun i ↦ if i.val = 0 then p₁.edgeSet else p₂.edgeSet
  refine ⟨2, S, le_rfl, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · simpa [S] using hp₁.isPathOrCycleEdgeSet ⟨s(0, 1), by simp [p₁]⟩
    · simpa [S] using hp₂.isPathOrCycleEdgeSet ⟨s(1, 2), by simp [p₂]⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · induction e using Sym2.ind with | _ a b =>
      simp only [S, ↓reduceIte, Nat.one_ne_zero, Walk.mem_edgeSet, p₁, p₂, Walk.edges_cons,
        Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hei hej
      revert a b hei hej; decide
    · induction e using Sym2.ind with | _ a b =>
      simp only [S, ↓reduceIte, Nat.one_ne_zero, Walk.mem_edgeSet, p₁, p₂, Walk.edges_cons,
        Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hei hej
      revert a b hei hej; decide
    · exact absurd rfl hij
  · ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [S, Set.mem_iUnion, Fin.exists_fin_two, Fin.val_zero, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero, Walk.mem_edgeSet, mem_edgeSet, top_adj, p₁, p₂, Walk.edges_cons,
      Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    revert a b; decide

/-- `K_5` (`completeGraph (Fin 5)`) decomposes into `2 = ⌊5 / 2⌋` edge-disjoint cycles under
standard Lean axioms: `0 - 1 - 2 - 3 - 4 - 0` and `0 - 2 - 4 - 1 - 3 - 0`. -/
theorem hasPathCycleDecompositionLe_completeGraph_five :
    (completeGraph (Fin 5)).HasPathCycleDecompositionLe 2 := by
  let c₁ : (completeGraph (Fin 5)).Walk 0 0 :=
    .cons (v := 1) (by decide) (.cons (v := 2) (by decide)
      (.cons (v := 3) (by decide) (.cons (v := 4) (by decide) (.cons (by decide) .nil))))
  let c₂ : (completeGraph (Fin 5)).Walk 0 0 :=
    .cons (v := 2) (by decide) (.cons (v := 4) (by decide)
      (.cons (v := 1) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil))))
  have hc₁ : c₁.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by dsimp [c₁]; rintro ⟨⟩, ?_⟩
    · simp only [c₁, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true]
      decide
    · simp only [c₁, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      decide
  have hc₂ : c₂.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by dsimp [c₂]; rintro ⟨⟩, ?_⟩
    · simp only [c₂, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true]
      decide
    · simp only [c₂, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      decide
  let S : Fin 2 → Set (Sym2 (Fin 5)) :=
    fun i ↦ if i.val = 0 then c₁.edgeSet else c₂.edgeSet
  refine ⟨2, S, le_rfl, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · simpa [S] using hc₁.isPathOrCycleEdgeSet
    · simpa [S] using hc₂.isPathOrCycleEdgeSet
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · induction e using Sym2.ind with | _ a b =>
      simp only [S, ↓reduceIte, Nat.one_ne_zero, Walk.mem_edgeSet, c₁, c₂, Walk.edges_cons,
        Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hei hej
      revert a b hei hej; decide
    · induction e using Sym2.ind with | _ a b =>
      simp only [S, ↓reduceIte, Nat.one_ne_zero, Walk.mem_edgeSet, c₁, c₂, Walk.edges_cons,
        Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hei hej
      revert a b hei hej; decide
    · exact absurd rfl hij
  · ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [S, Set.mem_iUnion, Fin.exists_fin_two, Fin.val_zero, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero, Walk.mem_edgeSet, mem_edgeSet, top_adj, c₁, c₂, Walk.edges_cons,
      Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    revert a b; decide

/-- **Even-vertex sharpness of Lovász's bound**: for every `m ≥ 1`, the star graph on `2 * m`
vertices cannot be decomposed into `m - 1` or fewer paths and cycles. -/
theorem not_hasPathCycleDecompositionLe_starGraph {m : ℕ} (hm : 1 ≤ m) :
    ¬ (starGraph (⟨0, by omega⟩ : Fin (2 * m))).HasPathCycleDecompositionLe (m - 1) := by
  classical
  intro h
  have hdeg := degree_le_two_mul_of_hasPathCycleDecompositionLe h ⟨0, by omega⟩
  rw [degree_starGraph_center, Fintype.card_fin] at hdeg
  omega

/-- **Odd-vertex sharpness of Lovász's bound**: for every `m ≥ 1`, the windmill graph
`windmillGraph (2 * m + 1)` on `2 * m + 1` vertices cannot be decomposed into `m - 1` or fewer
paths and cycles. -/
theorem not_hasPathCycleDecompositionLe_windmillGraph {m : ℕ} (hm : 1 ≤ m) :
    ¬ (windmillGraph (2 * m + 1)).HasPathCycleDecompositionLe (m - 1) := by
  intro h
  have hdeg := degree_le_two_mul_of_hasPathCycleDecompositionLe h (0 : Fin (2 * m + 1))
  have hnbr : (windmillGraph (2 * m + 1)).neighborFinset 0 = Finset.univ.erase 0 := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, windmillGraph_adj,
      ne_comm, Fin.val_zero, true_or, and_true]
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, Fintype.card_fin] at hdeg
  omega

/-- The `⊥` graph on `n ≥ 2` vertices requires `0` nonempty path/cycle components rather than
exactly `⌊n / 2⌋` nonempty components, witnessing why Lovász's theorem asserts `≤ ⌊n / 2⌋`. -/
theorem not_exact_half_card_pathCycleDecomposition_bot (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ (S : Fin (n / 2) → Set (Sym2 (Fin n))),
      (∀ i, (⊥ : SimpleGraph (Fin n)).IsPathOrCycleEdgeSet (S i)) ∧
      (⋃ i, S i) = (⊥ : SimpleGraph (Fin n)).edgeSet := by
  rintro ⟨S, hS, hunion⟩
  have hpos : 0 < n / 2 := by omega
  obtain ⟨e, he⟩ := (hS ⟨0, hpos⟩).1
  have hemem : e ∈ (⊥ : SimpleGraph (Fin n)).edgeSet :=
    hunion ▸ Set.mem_iUnion.mpr ⟨⟨0, hpos⟩, he⟩
  simp at hemem

end BaseCasesAndSharpness

/-! ### 4. Tree-Like Path-Cycle Decompositions and Separation Witnesses -/

section TreeLike

variable {V W : Type*}

/-- Bipartite incidence graph between decomposition component indices `Fin k` and vertices `V`,
joining `.inl i` to `.inr v` iff `v` is incident to an edge of `S i`. -/
def componentIncidenceGraph {k : ℕ} (S : Fin k → Set (Sym2 V)) :
    SimpleGraph (Fin k ⊕ V) where
  Adj
    | .inl i, .inr v => v ∈ edgeIncidentVertices (S i)
    | .inr v, .inl i => v ∈ edgeIncidentVertices (S i)
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by rintro (i | v) (j | w) h <;> exact h⟩
  loopless := ⟨by rintro (i | v) h <;> exact h⟩

@[simp, grind =]
theorem componentIncidenceGraph_adj_inl_inr {k : ℕ} (S : Fin k → Set (Sym2 V))
    (i : Fin k) (v : V) :
    (componentIncidenceGraph S).Adj (.inl i) (.inr v) ↔ v ∈ edgeIncidentVertices (S i) :=
  Iff.rfl

@[simp, grind =]
theorem componentIncidenceGraph_adj_inr_inl {k : ℕ} (S : Fin k → Set (Sym2 V))
    (v : V) (i : Fin k) :
    (componentIncidenceGraph S).Adj (.inr v) (.inl i) ↔ v ∈ edgeIncidentVertices (S i) :=
  Iff.rfl

@[simp]
theorem componentIncidenceGraph_not_adj_inl_inl {k : ℕ} (S : Fin k → Set (Sym2 V))
    (i j : Fin k) : ¬ (componentIncidenceGraph S).Adj (.inl i) (.inl j) := by
  simp [componentIncidenceGraph]

@[simp]
theorem componentIncidenceGraph_not_adj_inr_inr {k : ℕ} (S : Fin k → Set (Sym2 V))
    (u v : V) : ¬ (componentIncidenceGraph S).Adj (.inr u) (.inr v) := by
  simp [componentIncidenceGraph]

/-- A decomposition `S : Fin k → Set (Sym2 V)` of `G` into pairwise edge-disjoint nonempty paths
and cycles is *tree-like* if its bipartite component-vertex incidence graph
`componentIncidenceGraph S` is acyclic. -/
def IsTreeLikePathCycleDecomposition (G : SimpleGraph V) {k : ℕ}
    (S : Fin k → Set (Sym2 V)) : Prop :=
  (∀ i, G.IsPathOrCycleEdgeSet (S i)) ∧
    Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
    (⋃ i, S i) = G.edgeSet ∧
    (componentIncidenceGraph S).IsAcyclic

/-- Definitional expansion of `SimpleGraph.IsTreeLikePathCycleDecomposition`. -/
theorem isTreeLikePathCycleDecomposition_def (G : SimpleGraph V) {k : ℕ}
    (S : Fin k → Set (Sym2 V)) :
    G.IsTreeLikePathCycleDecomposition S =
      ((∀ i, G.IsPathOrCycleEdgeSet (S i)) ∧
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (⋃ i, S i) = G.edgeSet ∧
        (componentIncidenceGraph S).IsAcyclic) := rfl

@[simp, grind =]
theorem isTreeLikePathCycleDecomposition_iff {G : SimpleGraph V} {k : ℕ}
    {S : Fin k → Set (Sym2 V)} :
    G.IsTreeLikePathCycleDecomposition S ↔
      (∀ i, G.IsPathOrCycleEdgeSet (S i)) ∧
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (⋃ i, S i) = G.edgeSet ∧
        (componentIncidenceGraph S).IsAcyclic := Iff.rfl

theorem IsTreeLikePathCycleDecomposition.hasPathCycleDecompositionLe {G : SimpleGraph V}
    {k : ℕ} {S : Fin k → Set (Sym2 V)} (h : G.IsTreeLikePathCycleDecomposition S)
    {m : ℕ} (hk : k ≤ m) : G.HasPathCycleDecompositionLe m :=
  ⟨k, S, hk, h.1, h.2.1, h.2.2.1⟩

/-- In any tree-like path-cycle decomposition, every pair of distinct components shares at most
one incident vertex. -/
theorem IsTreeLikePathCycleDecomposition.subsingleton_inter {G : SimpleGraph V}
    {k : ℕ} {S : Fin k → Set (Sym2 V)} (h : G.IsTreeLikePathCycleDecomposition S)
    ⦃i j : Fin k⦄ (hij : i ≠ j) :
    (edgeIncidentVertices (S i) ∩ edgeIncidentVertices (S j)).Subsingleton := by
  intro v₁ hv₁ v₂ hv₂
  by_contra hne
  let c : (componentIncidenceGraph S).Walk (.inl i) (.inl i) :=
    .cons ((componentIncidenceGraph_adj_inl_inr S i v₁).mpr hv₁.1)
      (.cons ((componentIncidenceGraph_adj_inr_inl S v₁ j).mpr hv₁.2)
        (.cons ((componentIncidenceGraph_adj_inl_inr S j v₂).mpr hv₂.2)
          (.cons ((componentIncidenceGraph_adj_inr_inl S v₂ i).mpr hv₂.1) .nil)))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by dsimp [c]; rintro ⟨⟩, ?_⟩
    · simp only [c, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true, Sym2.eq_iff, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, and_self, false_or, or_false]
      tauto
    · simp only [c, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, Sum.inl.injEq,
        not_false_eq_true, List.nodup_nil, and_true, reduceCtorEq, false_or, or_false]
      tauto
  exact h.2.2.2 c hc

theorem Iso.isTreeLikePathCycleDecomposition_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {k : ℕ} (S : Fin k → Set (Sym2 V)) :
    H.IsTreeLikePathCycleDecomposition (fun i ↦ Sym2.map φ '' S i) ↔
      G.IsTreeLikePathCycleDecomposition S := by
  let ψ : componentIncidenceGraph S ≃g componentIncidenceGraph (fun i ↦ Sym2.map φ '' S i) :=
    { toEquiv := Equiv.sumCongr (Equiv.refl (Fin k)) φ.toEquiv
      map_rel_iff' := by
        rintro (i | v) (j | w) <;>
          simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
            RelIso.coe_fn_toEquiv, componentIncidenceGraph_adj_inl_inr,
            componentIncidenceGraph_adj_inr_inl, componentIncidenceGraph_not_adj_inl_inl,
            componentIncidenceGraph_not_adj_inr_inr, edgeIncidentVertices_map]
        · exact φ.injective.mem_set_image
        · exact φ.injective.mem_set_image }
  constructor
  · rintro ⟨hS, hdisj, hunion, hacyc⟩
    refine ⟨fun i ↦ (φ.isPathOrCycleEdgeSet_image_iff (S i)).mp (hS i),
      fun i j hij ↦ Set.disjoint_left.mpr fun e hei hej ↦
        Set.disjoint_left.mp (hdisj hij) ⟨e, hei, rfl⟩ ⟨e, hej, rfl⟩,
      ?_, ψ.isAcyclic_iff.mpr hacyc⟩
    ext e
    induction e using Sym2.ind with | _ a b =>
    have hinj := Sym2.map.injective φ.injective
    rw [Set.mem_iUnion, G.mem_edgeSet, ← φ.map_adj_iff, ← H.mem_edgeSet, ← hunion,
      Set.mem_iUnion]
    exact exists_congr fun i ↦ (hinj.mem_set_image (a := s(a, b))).symm
  · rintro ⟨hS, hdisj, hunion, hacyc⟩
    refine ⟨fun i ↦ (φ.isPathOrCycleEdgeSet_image_iff (S i)).mpr (hS i),
      fun i j hij ↦ Set.disjoint_image_of_injective (Sym2.map.injective φ.injective) (hdisj hij),
      ?_, ψ.isAcyclic_iff.mp hacyc⟩
    ext e
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨a₀, rfl⟩ := φ.surjective a
    obtain ⟨b₀, rfl⟩ := φ.surjective b
    have hinj := Sym2.map.injective φ.injective
    rw [Set.mem_iUnion, H.mem_edgeSet, φ.map_adj_iff, ← G.mem_edgeSet, ← hunion, Set.mem_iUnion]
    exact exists_congr fun i ↦ hinj.mem_set_image (a := s(a₀, b₀))

private lemma isAcyclic_componentIncidenceGraph_fin_one (S : Fin 1 → Set (Sym2 V)) :
    (componentIncidenceGraph S).IsAcyclic := by
  refine (isAcyclic_starGraph (.inl (0 : Fin 1) : Fin 1 ⊕ V)).anti ?_
  rintro (i | v) (j | w) h
  · exact absurd h (componentIncidenceGraph_not_adj_inl_inl S i j)
  · rw [Subsingleton.elim i 0, starGraph_adj]
    exact ⟨by simp, Or.inl rfl⟩
  · rw [Subsingleton.elim j 0, starGraph_adj]
    exact ⟨by simp, Or.inr rfl⟩
  · exact absurd h (componentIncidenceGraph_not_adj_inr_inr S v w)

/-- Any single-component decomposition covering `G.edgeSet` (e.g., a cycle or path graph) is
automatically tree-like. -/
theorem isTreeLikePathCycleDecomposition_single {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : G.IsPathOrCycleEdgeSet S) (hcov : S = G.edgeSet) :
    G.IsTreeLikePathCycleDecomposition (fun _ : Fin 1 ↦ S) :=
  ⟨fun _ ↦ hS, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    by rw [Set.iUnion_const, hcov], isAcyclic_componentIncidenceGraph_fin_one _⟩

/-- Negative tree-like witness: decomposing `cycleGraph 3` into three single-edge paths is not
tree-like because its bipartite incidence graph contains a `6`-cycle. -/
theorem not_isTreeLikePathCycleDecomposition_cycleThree_edges :
    ¬ (cycleGraph 3).IsTreeLikePathCycleDecomposition
      ![({s(0, 1)} : Set (Sym2 (Fin 3))), {s(1, 2)}, {s(2, 0)}] := by
  intro ⟨_, _, _, hacyc⟩
  let S : Fin 3 → Set (Sym2 (Fin 3)) :=
    ![({s(0, 1)} : Set (Sym2 (Fin 3))), {s(1, 2)}, {s(2, 0)}]
  have h01 : (componentIncidenceGraph S).Adj (.inl 0) (.inr 1) :=
    ⟨s(0, 1), by simp [S], Sym2.mem_mk_right _ _⟩
  have h11 : (componentIncidenceGraph S).Adj (.inr 1) (.inl 1) :=
    ⟨s(1, 2), by simp [S], Sym2.mem_mk_left _ _⟩
  have h12 : (componentIncidenceGraph S).Adj (.inl 1) (.inr 2) :=
    ⟨s(1, 2), by simp [S], Sym2.mem_mk_right _ _⟩
  have h22 : (componentIncidenceGraph S).Adj (.inr 2) (.inl 2) :=
    ⟨s(2, 0), by simp [S], Sym2.mem_mk_left _ _⟩
  have h20 : (componentIncidenceGraph S).Adj (.inl 2) (.inr 0) :=
    ⟨s(2, 0), by simp [S], Sym2.mem_mk_right _ _⟩
  have h00 : (componentIncidenceGraph S).Adj (.inr 0) (.inl 0) :=
    ⟨s(0, 1), by simp [S], Sym2.mem_mk_left _ _⟩
  let c : (componentIncidenceGraph S).Walk (.inl 0) (.inl 0) :=
    .cons h01 (.cons h11 (.cons h12 (.cons h22 (.cons h20 (.cons h00 .nil)))))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by dsimp [c]; rintro ⟨⟩, ?_⟩
    · simp only [c, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true]
      decide
    · simp only [c, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      decide
  exact hacyc c hc

private def pawEdges : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(1, 4)}

private def pawGraph : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) ∈ pawEdges
  symm := ⟨fun u v h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

private instance instDecidableRelPawGraph : DecidableRel pawGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ pawEdges))

private def pawTreeEdges : Finset (Sym2 (Fin 3 ⊕ Fin 5)) :=
  {s(.inl 0, .inr 0), s(.inl 0, .inr 1), s(.inl 0, .inr 2),
   s(.inl 1, .inr 0), s(.inl 1, .inr 3),
   s(.inl 2, .inr 1), s(.inl 2, .inr 4)}

private def pawTreeGraph : SimpleGraph (Fin 3 ⊕ Fin 5) where
  Adj u w := s(u, w) ∈ pawTreeEdges
  symm := ⟨fun u w h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

private instance instDecidableRelPawTreeGraph : DecidableRel pawTreeGraph.Adj :=
  fun u w ↦ inferInstanceAs (Decidable (s(u, w) ∈ pawTreeEdges))

private lemma pawGraph_degree_zero : pawGraph.degree 0 = 3 := by decide

private lemma pawGraph_degree_one : pawGraph.degree 1 = 3 := by decide

private lemma pawTreeGraph_isTree : pawTreeGraph.IsTree := by
  have hreach0 : ∀ u : Fin 3 ⊕ Fin 5, pawTreeGraph.Reachable u (.inl 0) := by
    rintro (i | v)
    · fin_cases i
      · exact Reachable.rfl
      · exact (Adj.reachable (by decide : pawTreeGraph.Adj (.inl 1) (.inr 0))).trans
          (Adj.reachable (by decide : pawTreeGraph.Adj (.inr 0) (.inl 0)))
      · exact (Adj.reachable (by decide : pawTreeGraph.Adj (.inl 2) (.inr 1))).trans
          (Adj.reachable (by decide : pawTreeGraph.Adj (.inr 1) (.inl 0)))
    · fin_cases v
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : pawTreeGraph.Adj (.inr 3) (.inl 1))).trans
          ((Adj.reachable (by decide : pawTreeGraph.Adj (.inl 1) (.inr 0))).trans
            (Adj.reachable (by decide : pawTreeGraph.Adj (.inr 0) (.inl 0))))
      · exact (Adj.reachable (by decide : pawTreeGraph.Adj (.inr 4) (.inl 2))).trans
          ((Adj.reachable (by decide : pawTreeGraph.Adj (.inl 2) (.inr 1))).trans
            (Adj.reachable (by decide : pawTreeGraph.Adj (.inr 1) (.inl 0))))
  have hconn : pawTreeGraph.Connected := ⟨fun u w ↦ (hreach0 u).trans (hreach0 w).symm⟩
  have hTE : pawTreeGraph.edgeFinset = pawTreeEdges := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet]
    rfl
  have hcard : Nat.card pawTreeGraph.edgeSet + 1 = Nat.card (Fin 3 ⊕ Fin 5) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hTE]
    decide
  exact isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩

/-- **Tree-like vs. Lovász separation witness**: on the `5`-vertex cactus graph obtained from
`cycleGraph 3` (`0-1-2-0`) by attaching pendant leaves `3` at `0` and `4` at `1`,
(1) Lovász's bound `≤ ⌊5 / 2⌋ = 2` holds;
(2) no decomposition of size `k ≤ 2` is tree-like (since both degree-`3` vertices `0` and `1`
must belong to both components); and
(3) the canonical `3`-component block decomposition (`C_3`, `0-3`, `1-4`) is tree-like. -/
theorem witness_treeLike_separation_fin5 :
    let G : SimpleGraph (Fin 5) :=
      { Adj := fun u v ↦ s(u, v) ∈ ({s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(1, 4)} :
          Finset (Sym2 (Fin 5)))
        symm := ⟨fun u v h ↦ by simpa [Sym2.eq_swap] using h⟩
        loopless := ⟨fun u h ↦ by revert u h; decide⟩ }
    G.HasPathCycleDecompositionLe 2 ∧
    (∀ (k : ℕ) (S : Fin k → Set (Sym2 (Fin 5))), k ≤ 2 →
      ¬ G.IsTreeLikePathCycleDecomposition S) ∧
    (∃ (S : Fin 3 → Set (Sym2 (Fin 5))), G.IsTreeLikePathCycleDecomposition S) := by
  change pawGraph.HasPathCycleDecompositionLe 2 ∧
    (∀ (k : ℕ) (S : Fin k → Set (Sym2 (Fin 5))), k ≤ 2 →
      ¬ pawGraph.IsTreeLikePathCycleDecomposition S) ∧
    (∃ (S : Fin 3 → Set (Sym2 (Fin 5))), pawGraph.IsTreeLikePathCycleDecomposition S)
  refine ⟨?_, ?_, ?_⟩
  · let p₁ : pawGraph.Walk 3 4 :=
      .cons (v := 0) (by decide)
        (.cons (v := 2) (by decide)
          (.cons (v := 1) (by decide)
            (.cons (by decide) .nil)))
    let p₂ : pawGraph.Walk 0 1 := .cons (by decide) .nil
    have hp₁ : p₁.IsPath := by
      simp only [p₁, Walk.cons_isPath_iff, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, Walk.IsPath.nil, true_and]
      decide
    have hp₂ : p₂.IsPath := by
      simp only [p₂, Walk.cons_isPath_iff, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false, Walk.IsPath.nil, true_and]
      decide
    let S₂ : Fin 2 → Set (Sym2 (Fin 5)) :=
      fun i ↦ if i.val = 0 then p₁.edgeSet else p₂.edgeSet
    refine ⟨2, S₂, le_rfl, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · simpa [S₂] using hp₁.isPathOrCycleEdgeSet ⟨s(3, 0), by simp [p₁]⟩
      · simpa [S₂] using hp₂.isPathOrCycleEdgeSet ⟨s(0, 1), by simp [p₂]⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro e hei hej
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · induction e using Sym2.ind with | _ a b =>
        simp only [S₂, ↓reduceIte, Nat.one_ne_zero, Walk.mem_edgeSet, p₁, p₂, Walk.edges_cons,
          Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hei hej
        revert a b hei hej; decide
      · induction e using Sym2.ind with | _ a b =>
        simp only [S₂, ↓reduceIte, Nat.one_ne_zero, Walk.mem_edgeSet, p₁, p₂, Walk.edges_cons,
          Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hei hej
        revert a b hei hej; decide
      · exact absurd rfl hij
    · ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [S₂, Set.mem_iUnion, Fin.exists_fin_two, Fin.val_zero, Fin.val_one, ↓reduceIte,
        Nat.one_ne_zero, Walk.mem_edgeSet, mem_edgeSet, p₁, p₂, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      revert a b; decide
  · classical
    intro k S hk htree
    have hk2 : k = 2 := by
      have hle := degree_le_two_mul_of_hasPathCycleDecompositionLe
        (htree.hasPathCycleDecompositionLe le_rfl) (0 : Fin 5)
      rw [pawGraph_degree_zero] at hle
      omega
    subst hk2
    have hmem : ∀ (v : Fin 5), pawGraph.degree v = 3 →
        ∀ i : Fin 2, v ∈ edgeIncidentVertices (S i) := by
      intro v hdeg i
      by_contra hnot
      let j : Fin 2 := 1 - i
      have hsub : pawGraph.incidenceFinset v ⊆
          pawGraph.edgeFinset.filter (fun e ↦ e ∈ S j ∧ v ∈ e) := by
        intro e he
        rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset] at he
        rw [Finset.mem_filter, mem_edgeFinset]
        refine ⟨he.1, ?_, he.2⟩
        have heU : e ∈ ⋃ t : Fin 2, S t := htree.2.2.1.symm ▸ he.1
        rw [Set.mem_iUnion, Fin.exists_fin_two] at heU
        fin_cases i
        · refine heU.elim (fun h0 ↦ ?_) id
          exact absurd ⟨e, h0, he.2⟩ hnot
        · refine heU.elim id (fun h1 ↦ ?_)
          exact absurd ⟨e, h1, he.2⟩ hnot
      have hcard_le : (pawGraph.incidenceFinset v).card ≤ 2 :=
        le_trans (Finset.card_le_card hsub)
          (card_filter_le_two_of_isPathOrCycleEdgeSet (htree.1 j))
      rw [card_incidenceFinset_eq_degree, hdeg] at hcard_le
      omega
    have h00 : (0 : Fin 5) ∈ edgeIncidentVertices (S 0) := hmem 0 pawGraph_degree_zero 0
    have h01 : (0 : Fin 5) ∈ edgeIncidentVertices (S 1) := hmem 0 pawGraph_degree_zero 1
    have h10 : (1 : Fin 5) ∈ edgeIncidentVertices (S 0) := hmem 1 pawGraph_degree_one 0
    have h11 : (1 : Fin 5) ∈ edgeIncidentVertices (S 1) := hmem 1 pawGraph_degree_one 1
    have hsub := htree.subsingleton_inter (i := (0 : Fin 2)) (j := 1) (by decide)
    exact absurd (hsub ⟨h00, h01⟩ ⟨h10, h11⟩) (by decide)
  · let c₀ : pawGraph.Walk 0 0 :=
      .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))
    let p₁ : pawGraph.Walk 0 3 := .cons (by decide) .nil
    let p₂ : pawGraph.Walk 1 4 := .cons (by decide) .nil
    have hc₀ : c₀.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, by dsimp [c₀]; rintro ⟨⟩, ?_⟩
      · simp only [c₀, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, and_true]
        decide
      · simp only [c₀, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
        decide
    have hp₁ : p₁.IsPath := by
      simp only [p₁, Walk.cons_isPath_iff, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false, Walk.IsPath.nil, true_and]
      decide
    have hp₂ : p₂.IsPath := by
      simp only [p₂, Walk.cons_isPath_iff, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false, Walk.IsPath.nil, true_and]
      decide
    let S : Fin 3 → Set (Sym2 (Fin 5)) := fun i ↦
      match i.val with
      | 0 => c₀.edgeSet
      | 1 => p₁.edgeSet
      | _ => p₂.edgeSet
    refine ⟨S, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact hc₀.isPathOrCycleEdgeSet
      · exact hp₁.isPathOrCycleEdgeSet ⟨s(0, 3), by simp [p₁]⟩
      · exact hp₂.isPathOrCycleEdgeSet ⟨s(1, 4), by simp [p₂]⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro e hei hej
      fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
      all_goals
        dsimp [S] at hei hej
        induction e using Sym2.ind with | _ a b =>
        simp only [Walk.mem_edgeSet, c₀, p₁, p₂, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hei hej
        revert a b hei hej; decide
    · ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [Set.mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
      dsimp [S]
      simp only [Walk.mem_edgeSet, mem_edgeSet, c₀, p₁, p₂, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      revert a b; decide
    · have hadj_simp : ∀ (i : Fin 3) (v : Fin 5),
          (componentIncidenceGraph S).Adj (.inl i) (.inr v) ↔
            (i = 0 ∧ (v = 0 ∨ v = 1 ∨ v = 2)) ∨
            (i = 1 ∧ (v = 0 ∨ v = 3)) ∨
            (i = 2 ∧ (v = 1 ∨ v = 4)) := by
        intro i v
        rw [componentIncidenceGraph_adj_inl_inr, mem_edgeIncidentVertices]
        fin_cases i <;> fin_cases v
        all_goals
          dsimp [S]
          simp only [Walk.mem_edgeSet, c₀, p₁, p₂, Walk.edges_cons, Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
          decide
      have hTeq : componentIncidenceGraph S = pawTreeGraph := by
        ext u w
        rcases u with i | v <;> rcases w with j | v'
        · simp [pawTreeGraph, pawTreeEdges]
        · rw [hadj_simp]
          fin_cases i <;> fin_cases v' <;> decide
        · rw [adj_comm, hadj_simp]
          fin_cases v <;> fin_cases j <;> decide
        · simp [pawTreeGraph, pawTreeEdges]
      exact hTeq ▸ pawTreeGraph_isTree.isAcyclic

end TreeLike

/-! ### 5. Lovász's Path-Cycle Decomposition Theorem -/

section LovaszTheorem

/-- **Lovász's Path-Cycle Decomposition Theorem** (Lovász 1968, Theorem 1): every finite simple
graph `G` on `V` admits a decomposition of its edge set into at most `⌊|V| / 2⌋` pairwise
edge-disjoint nonempty paths and cycles. -/
theorem exists_hasPathCycleDecompositionLe_half_card
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.HasPathCycleDecompositionLe (Nat.card V / 2) :=
  PaperLib.exists_pathCycleDecomposition_half_card G

/-- `Fintype` formulation of Lovász's path-cycle decomposition theorem: any finite simple graph
on `V` decomposes into at most `⌊Fintype.card V / 2⌋` pairwise edge-disjoint nonempty paths and
cycles. -/
theorem exists_hasPathCycleDecompositionLe_fintype_half_card
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.HasPathCycleDecompositionLe (Fintype.card V / 2) := by
  simpa [Nat.card_eq_fintype_card] using exists_hasPathCycleDecompositionLe_half_card G

/-- Any finite simple graph on `V` decomposes into at most `m` pairwise edge-disjoint nonempty
paths and cycles whenever `Nat.card V / 2 ≤ m`. -/
theorem exists_hasPathCycleDecompositionLe_of_half_card_le
    {V : Type*} [Finite V] (G : SimpleGraph V) {m : ℕ} (hm : Nat.card V / 2 ≤ m) :
    G.HasPathCycleDecompositionLe m :=
  (exists_hasPathCycleDecompositionLe_half_card G).mono hm

end LovaszTheorem

end SimpleGraph
