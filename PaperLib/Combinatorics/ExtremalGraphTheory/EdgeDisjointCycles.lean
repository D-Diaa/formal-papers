/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Edge-Disjoint Cycles in Sparse and Cubic Graphs

This module proves two classical extremal graph theory results concerning edge-disjoint cycles in
finite simple graphs:

1. **Minimum-degree-$3$ characterization**: every nonempty finite simple graph with minimum degree
   at least $3$ and no two edge-disjoint cycles is isomorphic either to $K_4$ or to $K_{3,3}$.
2. **Bollobás's $|E| \ge |V| + 4$ theorem**: every finite simple graph on $n$ vertices with at
   least $n + 4$ edges contains two edge-disjoint cycles.

The threshold $n + 4$ is sharp: $K_{3,3}$ has $6$ vertices, $9 = 6 + 3$ edges, and minimum degree
$3$, yet contains no two edge-disjoint cycles (any two edge-disjoint cycles in a $3$-regular graph
must be vertex-disjoint, whereas $K_{3,3}$ is triangle-free and has only $6 < 8$ vertices). All
results are proved under standard Lean axioms.

## Main results

* `PaperLib.SimpleGraph.iso_top_fin_four_or_completeBipartiteGraph_three_of_no_edgeDisjoint_cycles`:
  a nonempty finite simple graph with every vertex of degree at least `3` and no two edge-disjoint
  cycles is isomorphic to `⊤ : SimpleGraph (Fin 4)` or `completeBipartiteGraph (Fin 3) (Fin 3)`.
* `PaperLib.SimpleGraph.exists_edgeDisjoint_cycles_of_card_edgeFinset_ge`: every finite simple graph
  with `Fintype.card V + 4 ≤ G.edgeFinset.card` contains two edge-disjoint cycles.
* `PaperLib.SimpleGraph.not_exists_edgeDisjoint_cycles_completeBipartiteGraph_three`: sharpness
  counterexample showing `completeBipartiteGraph (Fin 3) (Fin 3)` has no two edge-disjoint cycles.

## References

* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer (1998),
  doi:10.1007/978-1-4612-0619-4.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer (2017),
  doi:10.1007/978-3-662-53622-3.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer
  (2008), doi:10.1007/978-1-84628-970-5.
* P. Erdős and T. Gallai, *On maximal paths and circuits of graphs*, Acta Math. Acad. Sci. Hungar.
  10 (1959), 337–356, doi:10.1007/bf02024498.
* P. Erdős, *On some extremal problems in graph theory*, Israel J. Math. 3 (1965), 113–116,
  doi:10.1007/bf02760037.
* L. Pósa, *On the circuits of finite graphs*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 8 (1963),
  355–361.

## Tags

edge-disjoint cycles, extremal graph theory, minimum degree, cubic graphs, Bollobas, Posa
-/

public section

open SimpleGraph
open scoped Finset

namespace PaperLib.SimpleGraph

/-! ### Acyclic edge bound and deleting a cycle -/

private theorem walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

private theorem isCycle_three {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    (Walk.cons hxy (Walk.cons hyz (Walk.cons hzx Walk.nil))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    simp [hxy.ne.symm, hyz.ne, hzx.ne]
  · simp [hxy.ne, hyz.ne, hxy.ne.symm, hzx.ne.symm]

private theorem three_mul_card_le_twice_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    3 * Fintype.card V ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc
    3 * Fintype.card V = ∑ _ : V, 3 := by simp [mul_comm]
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v

private theorem card_edgeFinset_add_one_le_of_isAcyclic {V : Type*} [Fintype V] [Nonempty V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.IsAcyclic) :
    H.edgeFinset.card + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨T, hHT, hTmax⟩ := exists_maximal_isAcyclic_of_le_isAcyclic (le_top : H ≤ ⊤) hH
  have hTree : T.IsTree := maximal_isAcyclic_iff_isTree.mp
    ⟨hTmax.1.2, fun G' hG' hle ↦ hTmax.2 ⟨le_top, hG'⟩ hle⟩
  have hcard := hTree.card_edgeFinset
  have hle : H.edgeFinset.card ≤ T.edgeFinset.card := Finset.card_le_card (edgeFinset_mono hHT)
  omega

private theorem disjoint_edgeSet_mapLe_deleteEdges {V : Type*} {G : SimpleGraph V}
    {u v : V} (c₁ : G.Walk u u) (c₂ : (G.deleteEdges c₁.edgeSet).Walk v v) :
    Disjoint c₁.edgeSet (c₂.mapLe (G.deleteEdges_le c₁.edgeSet)).edgeSet := by
  rw [Set.disjoint_iff]
  rintro e ⟨he₁, he₂⟩
  have he₂' : e ∈ (G.deleteEdges c₁.edgeSet).edgeSet := by
    have hEq : (c₂.mapLe (G.deleteEdges_le c₁.edgeSet)).edges = c₂.edges := by
      simp [Walk.mapLe]
    rw [Walk.mem_edgeSet, hEq] at he₂
    exact c₂.edges_subset_edgeSet he₂
  rw [edgeSet_deleteEdges] at he₂'
  exact he₂'.2 he₁

private theorem deleteEdges_isAcyclic_of_no_edgeDisjoint_cycles {V : Type*}
    {G : SimpleGraph V}
    (hdisj : ∀ (u v : V) (c₁ : G.Walk u u) (c₂ : G.Walk v v),
      c₁.IsCycle → c₂.IsCycle → ¬ Disjoint c₁.edgeSet c₂.edgeSet)
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    (G.deleteEdges c.edgeSet).IsAcyclic := by
  intro v c₂ hc₂
  exact hdisj u v c (c₂.mapLe (G.deleteEdges_le c.edgeSet)) hc (hc₂.mapLe _)
    (disjoint_edgeSet_mapLe_deleteEdges c c₂)

private theorem card_edgeFinset_deleteEdges_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    [DecidableRel (G.deleteEdges c.edgeSet).Adj] :
    (G.deleteEdges c.edgeSet).edgeFinset.card + c.length = G.edgeFinset.card := by
  classical
  have hsub : c.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset]
    exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)
  have hdel : (G.deleteEdges c.edgeSet).edgeFinset = G.edgeFinset \ c.edges.toFinset := by
    ext e
    simp only [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Walk.mem_edgeSet,
      Finset.mem_sdiff, List.mem_toFinset]
  have hcard : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges]
  have hle : c.edges.toFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
  rw [hdel, Finset.card_sdiff_of_subset hsub, hcard]
  omega

/-! ### Cycle splitting and shortest-cycle neighborhood bounds -/

private theorem walk_cons_isCycle_of_isPath_of_two_le_length {V : Type*} {G : SimpleGraph V}
    {x y : V} (hyx : G.Adj y x) {p : G.Walk x y} (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    (Walk.cons hyx p).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp, ?_⟩
  cases p with
  | nil => simp at hlen
  | @cons _ z _ hxz p' =>
    simp only [Walk.edges_cons, List.mem_cons, not_or]
    have hp_nodup := hp.support_nodup
    rw [Walk.support_cons] at hp_nodup
    have hxz_ne : z ≠ y := by
      intro hzy
      subst hzy
      have hlen' : p'.length = 0 := by
        cases p' with
        | nil => rfl
        | cons _ _ =>
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hp_nodup
          exact (hp_nodup.2.1 (Walk.end_mem_support _)).elim
      simp [hlen'] at hlen
    refine ⟨?_, ?_⟩
    · intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨hyz, _⟩
      · exact hyx.ne rfl
      · exact hxz_ne hyz.symm
    · intro hmem
      have hxmem : x ∈ p'.support :=
        Walk.fst_mem_support_of_mem_edges p' (by simpa [Sym2.eq_swap] using hmem)
      exact (List.nodup_cons.mp hp_nodup).1 hxmem

private theorem walk_cons_concat_isCycle {V : Type*} {G : SimpleGraph V}
    {w x y : V} (hwx : G.Adj w x) (hyw : G.Adj y w) (hxy : x ≠ y)
    {p : G.Walk x y} (hp : p.IsPath) (hw : w ∉ p.support) :
    (Walk.cons hwx (p.concat hyw)).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
    refine ⟨hp.support_nodup, List.nodup_singleton w, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb; subst hab
    exact hw ha
  · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton, not_or]
    refine ⟨?_, ?_⟩
    · intro hmem
      exact hw (Walk.fst_mem_support_of_mem_edges p hmem)
    · intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨_, h⟩
      · exact hyw.ne rfl
      · exact hxy h

private theorem exists_short_path_along_cycle {V : Type*} {G : SimpleGraph V}
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) {x y : V}
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ 1 ≤ p.length ∧ 2 * p.length ≤ c.length ∧
      (∀ z ∈ p.support, z ∈ c.support) ∧
      (p.length = 1 → s(x, y) ∈ c.edges) := by
  classical
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := (Walk.isCycle_rotate hx).mpr hc
  have hy' : y ∈ c'.support := (Walk.mem_support_rotate_iff c x hx).mpr hy
  let p₁ : G.Walk x y := c'.takeUntil y hy'
  let p₂ : G.Walk y x := c'.dropUntil y hy'
  have hp₁ : p₁.IsPath := hc'.isPath_takeUntil hy'
  have hspec : p₁.append p₂ = c' := Walk.take_spec c' hy'
  have hlen_sum : p₁.length + p₂.length = c.length := by
    rw [← Walk.length_append, hspec, Walk.length_rotate]
  have hp₁_pos : 1 ≤ p₁.length := by
    cases p₁ with
    | nil => exact (hxy rfl).elim
    | cons _ _ => simp
  have hp₂_pos : 1 ≤ p₂.length := by
    cases p₂ with
    | nil => exact (hxy rfl).elim
    | cons _ _ => simp
  have hp₂_path : p₂.IsPath := by
    rw [Walk.isPath_def]
    have hnd : c'.support.tail.Nodup := hc'.support_nodup
    rw [← hspec, Walk.support_append,
      List.tail_append_of_ne_nil (Walk.support_ne_nil p₁)] at hnd
    rw [walk_support_eq_cons p₂, List.nodup_cons]
    refine ⟨?_, List.Nodup.of_append_right hnd⟩
    have hy_tail : y ∈ p₁.support.tail := by
      cases hp1 : p₁ with
      | nil => exact (hxy rfl).elim
      | cons _ q =>
        rw [Walk.support_cons, List.tail_cons]
        exact Walk.end_mem_support q
    exact fun hy2 ↦ (List.nodup_append.mp hnd).2.2 y hy_tail y hy2 rfl
  have hp₁_sub : ∀ z ∈ p₁.support, z ∈ c.support := fun z hz ↦
    (Walk.mem_support_rotate_iff c x hx).mp (Walk.support_takeUntil_subset_support c' hy' hz)
  have hp₂_sub : ∀ z ∈ p₂.support, z ∈ c.support := fun z hz ↦
    (Walk.mem_support_rotate_iff c x hx).mp (Walk.support_dropUntil_subset_support c' hy' hz)
  have hlen1_edge : ∀ {a b : V} (q : G.Walk a b), q.length = 1 →
      (∀ e ∈ q.edges, e ∈ c'.edges) → s(a, b) ∈ c.edges := by
    intro a b q hq hsub
    cases q with
    | nil => simp at hq
    | @cons _ w _ hadj q' =>
      cases q' with
      | nil => exact (Walk.rotate_edges c x hx).mem_iff.mp (hsub _ (by simp))
      | cons _ _ => simp at hq
  by_cases hle : p₁.length ≤ p₂.length
  · refine ⟨p₁, hp₁, hp₁_pos, by omega, hp₁_sub, fun h1 ↦ hlen1_edge p₁ h1 fun e he ↦ ?_⟩
    rw [← hspec, Walk.edges_append]
    exact List.mem_append_left _ he
  · refine ⟨p₂.reverse, hp₂_path.reverse, by simp [hp₂_pos], by simp; omega,
      fun z hz ↦ hp₂_sub z (by simpa using hz), fun h1 ↦ ?_⟩
    have h1' : p₂.length = 1 := by simpa using h1
    have hmem := hlen1_edge p₂ h1' fun e he ↦ by
      rw [← hspec, Walk.edges_append]
      exact List.mem_append_right _ he
    simpa [Sym2.eq_swap] using hmem

private theorem card_cycle_support_eq_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have htail : c.support.tail.toFinset = c.support.toFinset := by
    ext z
    simp only [List.mem_toFinset]
    cases h : c with
    | nil => exact (hc.ne_nil h).elim
    | cons _ p =>
      simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
      exact ⟨Or.inr, fun hz ↦ hz.elim (fun hzu ↦ hzu ▸ Walk.end_mem_support p) id⟩
  rw [← htail, List.toFinset_card_of_nodup hc.support_nodup]
  have hlen := Walk.length_support c
  cases h : c with
  | nil => exact (hc.ne_nil h).elim
  | cons _ _ => simp [h] at hlen ⊢

private theorem exists_two_incident_cycle_edges {V : Type*} {G : SimpleGraph V}
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    ∃ a b : V, s(x, a) ≠ s(x, b) ∧ s(x, a) ∈ c.edges ∧ s(x, b) ∈ c.edges ∧
      ∀ y : V, s(x, y) ∈ c.edges → y = a ∨ y = b := by
  classical
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := (Walk.isCycle_rotate hx).mpr hc
  cases h : c' with
  | nil => exact (hc'.ne_nil h).elim
  | @cons _ a _ hxa p =>
    cases hp : p.reverse with
    | nil =>
      have hlen := hc'.three_le_length
      have hplen : p.length = 0 := by simpa [Walk.length_reverse] using congrArg Walk.length hp
      rw [h, Walk.length_cons, hplen] at hlen
      omega
    | @cons _ b _ hxb q =>
      have hxb_in_p : s(x, b) ∈ p.edges := by
        have hmem : s(x, b) ∈ p.reverse.edges := by rw [hp]; simp
        rwa [Walk.edges_reverse, List.mem_reverse] at hmem
      have h1 : s(x, a) ∈ c.edges :=
        (Walk.rotate_edges c x hx).mem_iff.mp (by change s(x, a) ∈ c'.edges; rw [h]; simp)
      have h2 : s(x, b) ∈ c.edges := by
        apply (Walk.rotate_edges c x hx).mem_iff.mp
        change s(x, b) ∈ c'.edges
        rw [h, Walk.edges_cons]
        exact List.mem_cons_of_mem _ hxb_in_p
      have hne : s(x, a) ≠ s(x, b) := by
        intro heq
        have hnd := hc'.isTrail.edges_nodup
        rw [h, Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 (heq ▸ hxb_in_p)
      refine ⟨a, b, hne, h1, h2, fun y hy ↦ ?_⟩
      have hy' : s(x, y) ∈ c'.edges := (Walk.rotate_edges c x hx).mem_iff.mpr hy
      rw [h, Walk.edges_cons, List.mem_cons] at hy'
      rcases hy' with hya | hyp
      · left
        rw [Sym2.eq_iff] at hya
        rcases hya with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rfl
        · exact (hxa.ne rfl).elim
      · have hyr : s(x, y) ∈ p.reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse]
          exact hyp
        rw [hp, Walk.edges_cons, List.mem_cons] at hyr
        rcases hyr with hyb | hyq
        · right
          rw [Sym2.eq_iff] at hyb
          rcases hyb with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · rfl
          · exact (hxb.ne rfl).elim
        · exfalso
          have hx_in_q : x ∈ q.support := Walk.fst_mem_support_of_mem_edges q hyq
          have hnd : c'.support.tail.Nodup := hc'.support_nodup
          rw [h, Walk.support_cons, List.tail_cons] at hnd
          have hnd_rev : p.reverse.support.Nodup := by
            rw [Walk.support_reverse, List.nodup_reverse]
            exact hnd
          rw [hp, Walk.support_cons, List.nodup_cons] at hnd_rev
          exact hnd_rev.1 hx_in_q

private theorem card_inter_cycle_support_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (hmin : ∀ (v : V) (d : G.Walk v v), d.IsCycle → c.length ≤ d.length)
    {x : V} (hx : x ∈ c.support) :
    (G.neighborFinset x ∩ c.support.toFinset).card ≤ 2 := by
  rcases exists_two_incident_cycle_edges c hc hx with ⟨a, b, _, _, _, hab⟩
  have hsub : G.neighborFinset x ∩ c.support.toFinset ⊆ {a, b} := by
    intro y hy
    simp only [Finset.mem_inter, mem_neighborFinset, List.mem_toFinset] at hy
    have hedge : s(x, y) ∈ c.edges := by
      obtain ⟨p, hp, _, hp2, _, hlen1⟩ := exists_short_path_along_cycle c hc hx hy.2 hy.1.ne
      by_cases h1 : p.length = 1
      · exact hlen1 h1
      · exfalso
        have h2 : 2 ≤ p.length := by omega
        have hcyc := walk_cons_isCycle_of_isPath_of_two_le_length hy.1.symm hp h2
        have hle := hmin y _ hcyc
        rw [Walk.length_cons] at hle
        omega
    rcases hab y hedge with rfl | rfl <;> simp
  calc
    (G.neighborFinset x ∩ c.support.toFinset).card ≤ ({a, b} : Finset V).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-! ### Minimum-degree-$3$ characterization ($K_4$ or $K_{3,3}$) -/

private theorem card_verts_le_two_mul_cycle_length {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hdisj : ∀ (u v : V) (c₁ : G.Walk u u) (c₂ : G.Walk v v),
      c₁.IsCycle → c₂.IsCycle → ¬ Disjoint c₁.edgeSet c₂.edgeSet)
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    Fintype.card V + 2 ≤ 2 * c.length := by
  classical
  have hacyc := deleteEdges_isAcyclic_of_no_edgeDisjoint_cycles hdisj c hc
  have hacyc_card := card_edgeFinset_add_one_le_of_isAcyclic hacyc
  have hdel := card_edgeFinset_deleteEdges_cycle c hc
  have hsum := three_mul_card_le_twice_card_edgeFinset hdeg
  omega

private lemma iso_completeBipartiteGraph_three_of_girth_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hcard : Fintype.card V ≤ 6)
    (htri_free : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    {u v : V} (huv : G.Adj u v) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  let A : Finset V := G.neighborFinset v
  let B : Finset V := G.neighborFinset u
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    rw [mem_neighborFinset] at hwA hwB
    exact htri_free u v w huv hwA hwB.symm
  have hA3 : 3 ≤ A.card := by simpa [A, card_neighborFinset_eq_degree] using hdeg v
  have hB3 : 3 ≤ B.card := by simpa [B, card_neighborFinset_eq_degree] using hdeg u
  have hAB_le : (A ∪ B).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hAB_disj] at hAB_le
  have hAc : A.card = 3 := by omega
  have hBc : B.card = 3 := by omega
  have hAB_univ : A ∪ B = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Finset.card_union_of_disjoint hAB_disj]
    omega
  have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hxy ↦
    htri_free v x y ((G.mem_neighborFinset v x).mp hx) hxy
      ((G.mem_neighborFinset v y).mp hy).symm
  have hB_indep : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy hxy ↦
    htri_free u x y ((G.mem_neighborFinset u x).mp hx) hxy
      ((G.mem_neighborFinset u y).mp hy).symm
  have hAB_comp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := by
    intro x hx y hy
    have hsub : G.neighborFinset x ⊆ B := by
      intro z hz
      have hz' : z ∈ A ∪ B := by rw [hAB_univ]; exact Finset.mem_univ z
      rw [Finset.mem_union] at hz'
      rcases hz' with hzA | hzB
      · exact (hA_indep x hx z hzA ((G.mem_neighborFinset x z).mp hz)).elim
      · exact hzB
    have heq : G.neighborFinset x = B := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [G.card_neighborFinset_eq_degree x]
      have := hdeg x
      omega
    rw [← mem_neighborFinset, heq]
    exact hy
  let eA : {x : V // x ∈ A} ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [hAc])
  let eB : {x : V // x ∈ B} ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [hBc])
  have hmem_part : ∀ x : V, x ∈ A ∨ x ∈ B := fun x ↦ by
    have : x ∈ A ∪ B := by rw [hAB_univ]; exact Finset.mem_univ x
    exact Finset.mem_union.mp this
  let e : V ≃ Fin 3 ⊕ Fin 3 :=
    { toFun := fun x ↦
        if hx : x ∈ A then Sum.inl (eA ⟨x, hx⟩)
        else Sum.inr (eB ⟨x, (hmem_part x).resolve_left hx⟩)
      invFun := fun s ↦ Sum.casesOn s (fun i ↦ (eA.symm i).1) (fun j ↦ (eB.symm j).1)
      left_inv := fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
      right_inv := fun s ↦ by
        cases s with
        | inl i => simp [(eA.symm i).2]
        | inr j => simp [Finset.disjoint_right.mp hAB_disj (eB.symm j).2] }
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simpa [e, hx, hy] using hA_indep x hx y hy
  · simpa [e, hx, hy] using hAB_comp x hx y ((hmem_part y).resolve_left hy)
  · simpa [e, hx, hy] using (hAB_comp y hy x ((hmem_part x).resolve_left hx)).symm
  · simpa [e, hx, hy] using
      hB_indep x ((hmem_part x).resolve_left hx) y ((hmem_part y).resolve_left hy)

/-- **Minimum-degree-$3$ characterization without edge-disjoint cycles** (Bollobás):
every nonempty finite simple graph with every vertex of degree at least `3` and no two
edge-disjoint cycles is isomorphic either to `K₄` or to `K₃,₃`. -/
theorem iso_top_fin_four_or_completeBipartiteGraph_three_of_no_edgeDisjoint_cycles
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hdisj : ∀ (u v : V) (c₁ : G.Walk u u) (c₂ : G.Walk v v),
      c₁.IsCycle → c₂.IsCycle → ¬ Disjoint c₁.edgeSet c₂.edgeSet) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) ∨
      Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  -- Step 1: Pick a shortest cycle `c` and derive `|V| + 2 ≤ 2 * c.length`.
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    have h1 := card_edgeFinset_add_one_le_of_isAcyclic hacyc
    have hsum := three_mul_card_le_twice_card_edgeFinset hdeg
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  obtain ⟨u, c, hc, hcgirth⟩ := G.exists_girth_eq_length.mpr hnot_acyc
  have hmin : ∀ (v : V) (d : G.Walk v v), d.IsCycle → c.length ≤ d.length := fun _ d hd ↦ by
    rw [← hcgirth]
    exact hd.girth_le_length
  have hbound := card_verts_le_two_mul_cycle_length hdeg hdisj c hc
  have h3 : 3 ≤ c.length := hc.three_le_length
  -- Step 2: Rule out girth `≥ 5` by mapping each cycle vertex injectively to an outside neighbor.
  by_cases h5 : 5 ≤ c.length
  · exfalso
    let S : Finset V := c.support.toFinset
    have hScard : S.card = c.length := card_cycle_support_eq_length c hc
    have hex_ext : ∀ x ∈ S, ∃ w : V, G.Adj x w ∧ w ∉ S := by
      intro x hx
      have hle2 : (G.neighborFinset x ∩ S).card ≤ 2 :=
        card_inter_cycle_support_le_two c hc hmin (List.mem_toFinset.mp hx)
      have hdegx : 3 ≤ (G.neighborFinset x).card := by
        simpa [card_neighborFinset_eq_degree] using hdeg x
      have hsdiff : 0 < (G.neighborFinset x \ S).card := by
        have := Finset.card_sdiff_add_card_inter (G.neighborFinset x) S
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiff
      rw [Finset.mem_sdiff, mem_neighborFinset] at hw
      exact ⟨w, hw.1, hw.2⟩
    choose f hf_adj hf_notMem using hex_ext
    have hinj : ∀ (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S), f x hx = f y hy → x = y := by
      intro x hx y hy hfeq
      by_contra hxy
      obtain ⟨p, hp, _, hp2, hpsub, _⟩ := exists_short_path_along_cycle c hc
        (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy
      have hnot : f x hx ∉ p.support := fun hmem ↦
        hf_notMem x hx (List.mem_toFinset.mpr (hpsub _ hmem))
      have hcyc := walk_cons_concat_isCycle (hf_adj x hx).symm (hfeq ▸ hf_adj y hy) hxy hp hnot
      have hle := hmin _ _ hcyc
      rw [Walk.length_cons, Walk.length_concat] at hle
      omega
    let T : Finset V := S.attach.image fun x ↦ f x.1 x.2
    have hTcard : T.card = S.card := by
      rw [Finset.card_image_of_injOn, Finset.card_attach]
      intro a _ b _ hab
      exact Subtype.ext (hinj a.1 a.2 b.1 b.2 hab)
    have hST_disj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro z hzS hzT
      rw [Finset.mem_image] at hzT
      rcases hzT with ⟨⟨x, hx⟩, _, rfl⟩
      exact hf_notMem x hx hzS
    have hleV : (S ∪ T).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hST_disj, hTcard, hScard] at hleV
    omega
  -- Step 3: Classify girth `3` (`K₄`) and girth `4` (`K₃,₃`).
  · have h34 : c.length = 3 ∨ c.length = 4 := by omega
    rcases h34 with hlen3 | hlen4
    · left
      have hVge : 4 ≤ Fintype.card V := by
        obtain ⟨v0⟩ := ‹Nonempty V›
        have := G.degree_lt_card_verts v0
        have := hdeg v0
        omega
      have hV4 : Fintype.card V = 4 := by omega
      have htop : G = ⊤ := by
        ext x y
        simp only [top_adj]
        refine ⟨fun h ↦ h.ne, fun hxy ↦ ?_⟩
        have hsub : G.neighborFinset x ⊆ Finset.univ.erase x := by
          intro z hz
          rw [mem_neighborFinset] at hz
          exact Finset.mem_erase.mpr ⟨hz.ne.symm, Finset.mem_univ _⟩
        have heq : G.neighborFinset x = Finset.univ.erase x := by
          apply Finset.eq_of_subset_of_card_le hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
            card_neighborFinset_eq_degree]
          have := hdeg x
          omega
        rw [← mem_neighborFinset, heq, Finset.mem_erase]
        exact ⟨hxy.symm, Finset.mem_univ _⟩
      subst htop
      exact ⟨{ toEquiv := Fintype.equivFinOfCardEq hV4, map_rel_iff' := by intro a b; simp }⟩
    · right
      have htri_free : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj z x := by
        intro x y z hxy hyz hzx
        have hle := hmin x _ (isCycle_three hxy hyz hzx)
        simp [hlen4] at hle
      cases hc_eq : c with
      | nil => exact (hc.ne_nil hc_eq).elim
      | @cons _ v _ huv _ =>
        exact iso_completeBipartiteGraph_three_of_girth_four hdeg (by omega) htri_free huv

/-! ### Degree-$2$ suppression and Bollobás's $|E| \ge |V| + 4$ theorem -/

private def suppressGraph {V : Type*} (G : SimpleGraph V) (v a b : V) (hab : a ≠ b) :
    SimpleGraph {x : V // x ≠ v} where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = a ∧ y.1 = b) ∨ (x.1 = b ∧ y.1 = a)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless.irrefl x.1 h
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)⟩

private theorem suppress_endpoints_adj {V : Type*} {G : SimpleGraph V} {v a b : V}
    {hab : a ≠ b} (hva : G.Adj v a) (hvb : G.Adj v b)
    {x z : {x : V // x ≠ v}} (hadj : (suppressGraph G v a b hab).Adj x z)
    (h : ¬ G.Adj x.1 z.1) :
    G.Adj x.1 v ∧ G.Adj v z.1 ∧ s(x, z) = s(⟨a, hva.ne.symm⟩, ⟨b, hvb.ne.symm⟩) ∧
      ((s(x.1, v) = s(a, v) ∧ s(v, z.1) = s(v, b)) ∨
        (s(x.1, v) = s(v, b) ∧ s(v, z.1) = s(a, v))) := by
  rcases hadj with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (h h').elim
  · refine ⟨h1 ▸ hva.symm, h2 ▸ hvb, ?_, Or.inl ⟨by rw [h1], by rw [h2]⟩⟩
    have hx : x = ⟨a, hva.ne.symm⟩ := Subtype.ext h1
    have hz : z = ⟨b, hvb.ne.symm⟩ := Subtype.ext h2
    rw [hx, hz]
  · refine ⟨h1 ▸ hvb.symm, h2 ▸ hva, ?_,
      Or.inr ⟨by rw [h1, Sym2.eq_swap], by rw [h2, Sym2.eq_swap]⟩⟩
    have hx : x = ⟨b, hvb.ne.symm⟩ := Subtype.ext h1
    have hz : z = ⟨a, hva.ne.symm⟩ := Subtype.ext h2
    rw [hx, hz, Sym2.eq_swap]

private noncomputable def expandSuppressWalk {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b : V} (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b) :
    ∀ {x y : {x : V // x ≠ v}}, (suppressGraph G v a b hab).Walk x y → G.Walk x.1 y.1
  | _, _, .nil => .nil
  | x, _, .cons (v := z) hadj w =>
      if h : G.Adj x.1 z.1 then
        Walk.cons h (expandSuppressWalk hab hva hvb w)
      else
        have hstep := suppress_endpoints_adj hva hvb hadj h
        Walk.cons hstep.1 (Walk.cons hstep.2.1 (expandSuppressWalk hab hva hvb w))

private theorem expandSuppressWalk_ne_nil {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b : V} (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b)
    {x : {x : V // x ≠ v}} :
    ∀ {w : (suppressGraph G v a b hab).Walk x x},
      w ≠ .nil → expandSuppressWalk hab hva hvb w ≠ .nil
  | .nil, hw => (hw rfl).elim
  | .cons hadj w', _ => by
      simp only [expandSuppressWalk]
      split_ifs <;> simp

private theorem mem_expandSuppressWalk_edges {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b : V} (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hnab : ¬ G.Adj a b)
    {x y : {x : V // x ≠ v}} (w : (suppressGraph G v a b hab).Walk x y) {e : Sym2 V}
    (he : e ∈ (expandSuppressWalk hab hva hvb w).edges) :
    (∃ e' ∈ w.edges, Sym2.map Subtype.val e' = e ∧ e ≠ s(a, b)) ∨
      ((e = s(a, v) ∨ e = s(v, b)) ∧
        s(⟨a, hva.ne.symm⟩, ⟨b, hvb.ne.symm⟩) ∈ w.edges) := by
  induction w with
  | nil => simp [expandSuppressWalk] at he
  | @cons x z y hadj w' ih =>
    simp only [expandSuppressWalk] at he
    by_cases h : G.Adj x.1 z.1
    · simp only [h, ↓reduceDIte, Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · left
        refine ⟨s(x, z), by simp, rfl, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnab h
        · exact hnab h.symm
      · rcases ih he' with ⟨e', he'w, hmap, hne⟩ | ⟨heab, hsab⟩
        · exact Or.inl ⟨e', List.mem_cons_of_mem _ he'w, hmap, hne⟩
        · exact Or.inr ⟨heab, List.mem_cons_of_mem _ hsab⟩
    · simp only [h, ↓reduceDIte, Walk.edges_cons, List.mem_cons] at he
      have hstep := suppress_endpoints_adj hva hvb hadj h
      have hmem_ab : s(⟨a, hva.ne.symm⟩, ⟨b, hvb.ne.symm⟩) ∈ (Walk.cons hadj w').edges := by
        rw [Walk.edges_cons, List.mem_cons]
        exact Or.inl hstep.2.2.1.symm
      rcases he with rfl | rfl | he'
      · rcases hstep.2.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr ⟨Or.inl h1, hmem_ab⟩
        · exact Or.inr ⟨Or.inr h1, hmem_ab⟩
      · rcases hstep.2.2.2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr ⟨Or.inr h2, hmem_ab⟩
        · exact Or.inr ⟨Or.inl h2, hmem_ab⟩
      · rcases ih he' with ⟨e', he'w, hmap, hne⟩ | ⟨heab, hsab⟩
        · exact Or.inl ⟨e', List.mem_cons_of_mem _ he'w, hmap, hne⟩
        · exact Or.inr ⟨heab, List.mem_cons_of_mem _ hsab⟩

private theorem notMem_val_map_edge_of_eq_av_or_vb {V : Type*} {v a b : V}
    (e' : Sym2 {x : V // x ≠ v}) {e : Sym2 V} (hmap : Sym2.map Subtype.val e' = e) :
    e ≠ s(a, v) ∧ e ≠ s(v, b) := by
  induction e' using Sym2.ind with
  | _ p q =>
    change s(p.1, q.1) = e at hmap
    subst hmap
    constructor <;> intro h <;> rw [Sym2.eq_iff] at h
    · rcases h with ⟨_, hq⟩ | ⟨hp, _⟩
      · exact q.2 hq
      · exact p.2 hp
    · rcases h with ⟨hp, _⟩ | ⟨_, hq⟩
      · exact p.2 hp
      · exact q.2 hq

private theorem expandSuppressWalk_isTrail {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b : V} (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hnab : ¬ G.Adj a b)
    {x y : {x : V // x ≠ v}} {w : (suppressGraph G v a b hab).Walk x y} (hw : w.IsTrail) :
    (expandSuppressWalk hab hva hvb w).IsTrail := by
  rw [Walk.isTrail_def] at hw ⊢
  induction w with
  | nil => simp [expandSuppressWalk]
  | @cons x z y hadj w' ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hw
    have ih' := ih hw.2
    simp only [expandSuppressWalk]
    by_cases h : G.Adj x.1 z.1
    · simp only [h, ↓reduceDIte, Walk.edges_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih'⟩
      rcases mem_expandSuppressWalk_edges hab hva hvb hnab w' hmem with
        ⟨e', he'w, hmap, _⟩ | ⟨heab, _⟩
      · have heq : e' = s(x, z) :=
          Sym2.map.injective Subtype.val_injective (hmap.trans rfl)
        exact hw.1 (heq ▸ he'w)
      · exact (notMem_val_map_edge_of_eq_av_or_vb (a := a) (b := b) s(x, z) rfl).elim
          (fun h1 h2 ↦ heab.elim h1 h2)
    · simp only [h, ↓reduceDIte, Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or]
      have hstep := suppress_endpoints_adj hva hvb hadj h
      have hnot_ab : s(⟨a, hva.ne.symm⟩, ⟨b, hvb.ne.symm⟩) ∉ w'.edges :=
        hstep.2.2.1 ▸ hw.1
      have hnot_av : s(a, v) ∉ (expandSuppressWalk hab hva hvb w').edges := fun hmem ↦ by
        rcases mem_expandSuppressWalk_edges hab hva hvb hnab w' hmem with
          ⟨e', _, hmap, _⟩ | ⟨_, hsab⟩
        · exact (notMem_val_map_edge_of_eq_av_or_vb (a := a) (b := b) e' hmap).1 rfl
        · exact hnot_ab hsab
      have hnot_vb : s(v, b) ∉ (expandSuppressWalk hab hva hvb w').edges := fun hmem ↦ by
        rcases mem_expandSuppressWalk_edges hab hva hvb hnab w' hmem with
          ⟨e', _, hmap, _⟩ | ⟨_, hsab⟩
        · exact (notMem_val_map_edge_of_eq_av_or_vb (a := a) (b := b) e' hmap).2 rfl
        · exact hnot_ab hsab
      have hav_ne_vb : s(a, v) ≠ s(v, b) := fun heq ↦ by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hva.ne h1.symm
        · exact hab h1
      rcases hstep.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact ⟨⟨hav_ne_vb, hnot_av⟩, hnot_vb, ih'⟩
      · exact ⟨⟨hav_ne_vb.symm, hnot_vb⟩, hnot_av, ih'⟩

private theorem mem_expandSuppressWalk_support_tail {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b : V} (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b)
    {x y : {x : V // x ≠ v}} (w : (suppressGraph G v a b hab).Walk x y) {u : V}
    (hu : u ∈ (expandSuppressWalk hab hva hvb w).support.tail) :
    (∃ z ∈ w.support.tail, z.1 = u) ∨
      (u = v ∧ s(⟨a, hva.ne.symm⟩, ⟨b, hvb.ne.symm⟩) ∈ w.edges) := by
  induction w with
  | nil => simp [expandSuppressWalk] at hu
  | @cons x z y hadj w' ih =>
    simp only [expandSuppressWalk] at hu
    by_cases h : G.Adj x.1 z.1
    · simp only [h, ↓reduceDIte, Walk.support_cons, List.tail_cons] at hu
      rw [walk_support_eq_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact Or.inl ⟨z, by simp, rfl⟩
      · rcases ih hu' with ⟨q, hq, rfl⟩ | ⟨rfl, hsab⟩
        · exact Or.inl ⟨q, by rw [Walk.support_cons, List.tail_cons]; exact List.mem_of_mem_tail hq,
            rfl⟩
        · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ hsab⟩
    · simp only [h, ↓reduceDIte, Walk.support_cons, List.tail_cons, List.mem_cons] at hu
      have hstep := suppress_endpoints_adj hva hvb hadj h
      have hmem_ab : s(⟨a, hva.ne.symm⟩, ⟨b, hvb.ne.symm⟩) ∈ (Walk.cons hadj w').edges := by
        rw [Walk.edges_cons, List.mem_cons]
        exact Or.inl hstep.2.2.1.symm
      rcases hu with rfl | hu'
      · exact Or.inr ⟨rfl, hmem_ab⟩
      · rw [walk_support_eq_cons, List.mem_cons] at hu'
        rcases hu' with rfl | hu''
        · exact Or.inl ⟨z, by simp, rfl⟩
        · rcases ih hu'' with ⟨q, hq, rfl⟩ | ⟨rfl, hsab⟩
          · exact Or.inl ⟨q, by
              rw [Walk.support_cons, List.tail_cons]; exact List.mem_of_mem_tail hq, rfl⟩
          · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ hsab⟩

private theorem expandSuppressWalk_support_tail_nodup {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V} (hab : a ≠ b) (hva : G.Adj v a)
    (hvb : G.Adj v b)
    {x y : {x : V // x ≠ v}} {w : (suppressGraph G v a b hab).Walk x y}
    (htrail : w.IsTrail) (hnd : w.support.tail.Nodup) :
    (expandSuppressWalk hab hva hvb w).support.tail.Nodup := by
  induction w with
  | nil => simp [expandSuppressWalk]
  | @cons x z y hadj w' ih =>
    rw [Walk.support_cons, List.tail_cons, walk_support_eq_cons w', List.nodup_cons] at hnd
    have ih' := ih htrail.of_cons hnd.2
    have hsupp_nodup : (expandSuppressWalk hab hva hvb w').support.Nodup := by
      rw [walk_support_eq_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih'⟩
      rcases mem_expandSuppressWalk_support_tail hab hva hvb w' hmem with
        ⟨q, hq', hqz⟩ | ⟨hzv, _⟩
      · exact hnd.1 (Subtype.ext hqz.symm ▸ hq')
      · exact z.2 hzv
    simp only [expandSuppressWalk]
    by_cases h : G.Adj x.1 z.1
    · simp only [h, ↓reduceDIte, Walk.support_cons, List.tail_cons]
      exact hsupp_nodup
    · simp only [h, ↓reduceDIte, Walk.support_cons, List.tail_cons, List.nodup_cons]
      have hstep := suppress_endpoints_adj hva hvb hadj h
      rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at htrail
      have hnot_ab : s(⟨a, hva.ne.symm⟩, ⟨b, hvb.ne.symm⟩) ∉ w'.edges := hstep.2.2.1 ▸ htrail.1
      refine ⟨fun hmem ↦ ?_, hsupp_nodup⟩
      rw [walk_support_eq_cons, List.mem_cons] at hmem
      rcases hmem with hzv | hmem'
      · exact z.2 hzv.symm
      · rcases mem_expandSuppressWalk_support_tail hab hva hvb w' hmem' with
          ⟨q, _, hqv⟩ | ⟨_, hsab⟩
        · exact q.2 hqv
        · exact hnot_ab hsab

private theorem expandSuppressWalk_isCycle {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b : V} (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hnab : ¬ G.Adj a b)
    {x : {x : V // x ≠ v}} {c : (suppressGraph G v a b hab).Walk x x} (hc : c.IsCycle) :
    (expandSuppressWalk hab hva hvb c).IsCycle := by
  rw [Walk.isCycle_def]
  exact ⟨expandSuppressWalk_isTrail hab hva hvb hnab hc.isTrail,
    expandSuppressWalk_ne_nil hab hva hvb hc.ne_nil,
    expandSuppressWalk_support_tail_nodup hab hva hvb hc.isTrail hc.support_nodup⟩

private theorem expandSuppressWalk_disjoint_edgeSet {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b : V} (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hnab : ¬ G.Adj a b) {u w : {x : V // x ≠ v}}
    {c₁ : (suppressGraph G v a b hab).Walk u u} {c₂ : (suppressGraph G v a b hab).Walk w w}
    (hdisj : Disjoint c₁.edgeSet c₂.edgeSet) :
    Disjoint (expandSuppressWalk hab hva hvb c₁).edgeSet
      (expandSuppressWalk hab hva hvb c₂).edgeSet := by
  rw [Set.disjoint_iff] at hdisj ⊢
  rintro e ⟨he₁, he₂⟩
  rcases mem_expandSuppressWalk_edges hab hva hvb hnab c₁ he₁ with
    ⟨e₁, he₁w, hmap₁, _⟩ | ⟨heab₁, hsab₁⟩
  · rcases mem_expandSuppressWalk_edges hab hva hvb hnab c₂ he₂ with
      ⟨e₂, he₂w, hmap₂, _⟩ | ⟨heab₂, _⟩
    · have he12 : e₁ = e₂ :=
        Sym2.map.injective Subtype.val_injective (hmap₁.trans hmap₂.symm)
      exact hdisj ⟨he₁w, he12 ▸ he₂w⟩
    · exact (notMem_val_map_edge_of_eq_av_or_vb (a := a) (b := b) e₁ hmap₁).elim
        (fun h1 h2 ↦ heab₂.elim h1 h2)
  · rcases mem_expandSuppressWalk_edges hab hva hvb hnab c₂ he₂ with
      ⟨e₂, _, hmap₂, _⟩ | ⟨_, hsab₂⟩
    · exact (notMem_val_map_edge_of_eq_av_or_vb (a := a) (b := b) e₂ hmap₂).elim
        (fun h1 h2 ↦ heab₁.elim h1 h2)
    · exact hdisj ⟨hsab₁, hsab₂⟩

private theorem card_edgeFinset_induce_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    [DecidableRel (G.induce {x : V | x ≠ v}).Adj] :
    (G.induce {x : V | x ≠ v}).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  let f : Sym2 {x : V // x ≠ v} → Sym2 V := Sym2.map Subtype.val
  have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  let E_ind : Finset (Sym2 V) := (G.induce {x : V | x ≠ v}).edgeFinset.image f
  let E_inc : Finset (Sym2 V) := (G.neighborFinset v).image fun w ↦ s(v, w)
  have hdisj : Disjoint E_ind E_inc := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_image] at he1 he2
    rcases he1 with ⟨e', _, rfl⟩
    rcases he2 with ⟨w, _, hw⟩
    induction e' using Sym2.ind with
    | _ p q =>
      change s(v, w) = s(p.1, q.1) at hw
      rw [Sym2.eq_iff] at hw
      rcases hw with ⟨hp, _⟩ | ⟨hq, _⟩
      · exact p.2 hp.symm
      · exact q.2 hq.symm
  have hunion : E_ind ∪ E_inc = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [E_ind, E_inc, f, Finset.mem_union, Finset.mem_image, mem_edgeFinset,
        mem_edgeSet, mem_neighborFinset]
      constructor
      · rintro (⟨e', he', hmap⟩ | ⟨w, hw, heq⟩)
        · induction e' using Sym2.ind with
          | _ p q =>
            change s(p.1, q.1) = s(x, y) at hmap
            rw [Sym2.eq_iff] at hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hw
          · exact hw.symm
      · intro hxy
        by_cases hx : x = v
        · right; subst hx; exact ⟨y, hxy, rfl⟩
        · by_cases hy : y = v
          · right; subst hy; exact ⟨x, hxy.symm, Sym2.eq_swap⟩
          · left; exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
  have hcard1 : E_ind.card = (G.induce {x : V | x ≠ v}).edgeFinset.card :=
    Finset.card_image_of_injective _ hf_inj
  have hcard2 : E_inc.card = G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_image_of_injOn
    intro w₁ _ w₂ hw₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact ((G.mem_neighborFinset v w₂).mp hw₂ |>.ne h).elim
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]

private theorem degree_k33 (x : Fin 3 ⊕ Fin 3)
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 3) (Fin 3)).degree x = 3 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  cases x with
  | inl i =>
    have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inl i) =
        Finset.univ.image Sum.inr := by ext y; cases y <;> simp
    rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      Fintype.card_fin]
  | inr j =>
    have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inr j) =
        Finset.univ.image Sum.inl := by ext y; cases y <;> simp
    rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin]

private theorem card_edgeFinset_completeBipartiteGraph_three
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset.card = 9 := by
  have hsum := (completeBipartiteGraph (Fin 3) (Fin 3)).sum_degrees_eq_twice_card_edges
  have h18 : ∑ x : Fin 3 ⊕ Fin 3,
      (completeBipartiteGraph (Fin 3) (Fin 3)).degree x = 18 := by
    simp [degree_k33]
  omega

private theorem exists_edgeDisjoint_cycles_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → Fintype.card V + 4 ≤ G.edgeFinset.card →
      ∃ (u v : V) (c₁ : G.Walk u u) (c₂ : G.Walk v v),
        c₁.IsCycle ∧ c₂.IsCycle ∧ Disjoint c₁.edgeSet c₂.edgeSet := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G _ hcard hE
    classical
    have hcard_ne : ∀ v : V, Fintype.card {x : V // x ≠ v} = n - 1 := fun v ↦ by
      rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]
    -- Step 1: If some vertex has degree `≤ 1`, delete it and apply the induction hypothesis.
    by_cases hle1 : ∃ v : V, G.degree v ≤ 1
    · rcases hle1 with ⟨v, hv⟩
      let G' := G.induce {x : V | x ≠ v}
      have hn_pos : 0 < n := hcard ▸ Fintype.card_pos_iff.mpr ⟨v⟩
      have hcard' : Fintype.card {x : V // x ≠ v} = n - 1 := hcard_ne v
      have hE_ind := card_edgeFinset_induce_ne G v
      have hE' : Fintype.card {x : V // x ≠ v} + 4 ≤ G'.edgeFinset.card := by
        dsimp only [G']; omega
      have hlt : n - 1 < n := by omega
      obtain ⟨u', w', c₁', c₂', hc₁', hc₂', hdisj'⟩ := ih (n - 1) hlt G' hcard' hE'
      let emb : G' ↪g G := Embedding.induce {x : V | x ≠ v}
      refine ⟨emb u', emb w', c₁'.map emb.toHom, c₂'.map emb.toHom,
        hc₁'.map emb.injective, hc₂'.map emb.injective, ?_⟩
      rw [Set.disjoint_iff] at hdisj' ⊢
      rintro e ⟨he₁, he₂⟩
      rw [Walk.mem_edgeSet, Walk.edges_map, List.mem_map] at he₁ he₂
      rcases he₁ with ⟨e₁, he₁, rfl⟩
      rcases he₂ with ⟨e₂, he₂, heq⟩
      have he12 : e₁ = e₂ := Sym2.map.injective emb.injective heq.symm
      exact hdisj' ⟨he₁, he12 ▸ he₂⟩
    -- Step 2: If some vertex `v` has degree `2`, either close a triangle or suppress `v`.
    · push Not at hle1
      by_cases hdeg2 : ∃ v : V, G.degree v = 2
      · rcases hdeg2 with ⟨v, hv⟩
        have hncard : (G.neighborFinset v).card = 2 := by rwa [card_neighborFinset_eq_degree]
        obtain ⟨a, b, hab, hnab_set⟩ := Finset.card_eq_two.mp hncard
        have hva : G.Adj v a := by rw [← mem_neighborFinset, hnab_set]; simp
        have hvb : G.Adj v b := by rw [← mem_neighborFinset, hnab_set]; simp
        by_cases hadj_ab : G.Adj a b
        · let c₁ : G.Walk v v := Walk.cons hva (Walk.cons hadj_ab (Walk.cons hvb.symm Walk.nil))
          have hc₁ : c₁.IsCycle := isCycle_three hva hadj_ab hvb.symm
          have hdel_not_acyc : ¬ (G.deleteEdges c₁.edgeSet).IsAcyclic := by
            intro hacyc
            have h1 := @card_edgeFinset_add_one_le_of_isAcyclic V _ ⟨v⟩ _ _ hacyc
            have h2 := card_edgeFinset_deleteEdges_cycle c₁ hc₁
            have hlen : c₁.length = 3 := rfl
            omega
          obtain ⟨w, c₂', hc₂'⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hdel_not_acyc
          exact ⟨v, w, c₁, c₂'.mapLe (deleteEdges_le _), hc₁, hc₂'.mapLe _,
            disjoint_edgeSet_mapLe_deleteEdges c₁ c₂'⟩
        · let G' := suppressGraph G v a b hab
          have hcard' : Fintype.card {x : V // x ≠ v} = n - 1 := hcard_ne v
          let a' : {x : V // x ≠ v} := ⟨a, hva.ne.symm⟩
          let b' : {x : V // x ≠ v} := ⟨b, hvb.ne.symm⟩
          have hE_eq : G'.edgeFinset =
              insert s(a', b') (G.induce {x : V | x ≠ v}).edgeFinset := by
            ext e
            induction e using Sym2.ind with
            | _ x y =>
              rw [Finset.mem_insert, mem_edgeFinset, mem_edgeSet, mem_edgeFinset, mem_edgeSet,
                Sym2.eq_iff]
              simp only [G', suppressGraph, comap_adj, Function.Embedding.coe_subtype,
                Subtype.ext_iff, a', b']
              tauto
          have hnotMem : s(a', b') ∉ (G.induce {x : V | x ≠ v}).edgeFinset := by
            simp [a', b', hadj_ab]
          have hn_pos : 0 < n := hcard ▸ Fintype.card_pos_iff.mpr ⟨v⟩
          have hE_ind := card_edgeFinset_induce_ne G v
          have hE' : Fintype.card {x : V // x ≠ v} + 4 ≤ G'.edgeFinset.card := by
            rw [hE_eq, Finset.card_insert_of_notMem hnotMem]
            omega
          have hlt : n - 1 < n := by omega
          obtain ⟨u', w', c₁', c₂', hc₁', hc₂', hdisj'⟩ := ih (n - 1) hlt G' hcard' hE'
          exact ⟨u'.1, w'.1, expandSuppressWalk hab hva hvb c₁',
            expandSuppressWalk hab hva hvb c₂',
            expandSuppressWalk_isCycle hab hva hvb hadj_ab hc₁',
            expandSuppressWalk_isCycle hab hva hvb hadj_ab hc₂',
            expandSuppressWalk_disjoint_edgeSet hab hva hvb hadj_ab hdisj'⟩
      -- Step 3: Otherwise `δ(G) ≥ 3`; `K₄` and `K₃,₃` both fail `|V| + 4 ≤ |E|`.
      · push Not at hdeg2
        have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v ↦ by
          have h1 := hle1 v; have h2 := hdeg2 v; omega
        by_contra hno
        push Not at hno
        have hnonempty : Nonempty V := by
          by_contra hempty
          rw [not_nonempty_iff] at hempty
          have hE0 : G.edgeFinset.card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e
            induction e using Sym2.ind with
            | _ x _ => exact (hempty.false x).elim
          omega
        rcases @iso_top_fin_four_or_completeBipartiteGraph_three_of_no_edgeDisjoint_cycles
            V _ hnonempty G _ hdeg3 hno with hK4 | hK33
        · obtain ⟨e⟩ := hK4
          have hV4 : Fintype.card V = 4 := by
            rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
          have hE6 : G.edgeFinset.card = 6 := by
            rw [e.card_edgeFinset_eq]; decide
          omega
        · obtain ⟨e⟩ := hK33
          have hV6 : Fintype.card V = 6 := by
            rw [Fintype.card_congr e.toEquiv, Fintype.card_sum, Fintype.card_fin]
          have hE9 : G.edgeFinset.card = 9 := by
            rw [e.card_edgeFinset_eq, card_edgeFinset_completeBipartiteGraph_three]
          omega

/-- **Bollobás's edge-disjoint cycles theorem**: every finite simple graph on `|V|` vertices with
at least `|V| + 4` edges contains two edge-disjoint cycles. -/
theorem exists_edgeDisjoint_cycles_of_card_edgeFinset_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : Fintype.card V + 4 ≤ G.edgeFinset.card) :
    ∃ (u v : V) (c₁ : G.Walk u u) (c₂ : G.Walk v v),
      c₁.IsCycle ∧ c₂.IsCycle ∧ Disjoint c₁.edgeSet c₂.edgeSet :=
  exists_edgeDisjoint_cycles_aux (Fintype.card V) G rfl hE

/-! ### Sharpness via $K_{3,3}$ -/

private theorem card_incident_edges_ge_two_of_mem_cycle_support {V : Type*}
    {G : SimpleGraph V} {u : V} (c : G.Walk u u) (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    ∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ e₁ ∈ c.edges ∧ e₂ ∈ c.edges ∧ x ∈ e₁ ∧ x ∈ e₂ := by
  rcases exists_two_incident_cycle_edges c hc hx with ⟨a, b, hne, h1, h2, _⟩
  exact ⟨s(x, a), s(x, b), hne, h1, h2, by simp, by simp⟩

/-- **Sharpness of the `|V| + 4` bound via `K₃,₃`**: `completeBipartiteGraph (Fin 3) (Fin 3)` has
`6` vertices, `9 = 6 + 3` edges, every vertex of degree `3`, and no two edge-disjoint cycles. -/
theorem not_exists_edgeDisjoint_cycles_completeBipartiteGraph_three :
    ¬ ∃ (u v : Fin 3 ⊕ Fin 3)
        (c₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk u u)
        (c₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk v v),
        c₁.IsCycle ∧ c₂.IsCycle ∧ Disjoint c₁.edgeSet c₂.edgeSet := by
  classical
  rintro ⟨u, v, c₁, c₂, hc₁, hc₂, hdisj⟩
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have hdeg3 : ∀ x : Fin 3 ⊕ Fin 3, K.degree x = 3 := fun x ↦ degree_k33 x
  -- Step 1: In a `3`-regular graph, two edge-disjoint cycles must be vertex-disjoint.
  have hSdisj : Disjoint c₁.support.toFinset c₂.support.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨e₁, e₂, hne12, he₁, he₂, hx1, hx2⟩ :=
      card_incident_edges_ge_two_of_mem_cycle_support c₁ hc₁ (List.mem_toFinset.mp hx₁)
    obtain ⟨f₁, f₂, hne34, hf₁, hf₂, hx3, hx4⟩ :=
      card_incident_edges_ge_two_of_mem_cycle_support c₂ hc₂ (List.mem_toFinset.mp hx₂)
    have hdisj_ef : Disjoint ({e₁, e₂} : Finset (Sym2 (Fin 3 ⊕ Fin 3))) {f₁, f₂} := by
      rw [Finset.disjoint_left]
      intro e he hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
      have h1 : e ∈ c₁.edgeSet := by rcases he with rfl | rfl <;> assumption
      have h2 : e ∈ c₂.edgeSet := by rcases hf with rfl | rfl <;> assumption
      exact Set.disjoint_left.mp hdisj h1 h2
    have hsub : ({e₁, e₂} ∪ {f₁, f₂} : Finset (Sym2 (Fin 3 ⊕ Fin 3))) ⊆ K.incidenceFinset x := by
      intro e he
      rw [mem_incidenceFinset]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with (rfl | rfl) | (rfl | rfl)
      · exact ⟨c₁.edges_subset_edgeSet he₁, hx1⟩
      · exact ⟨c₁.edges_subset_edgeSet he₂, hx2⟩
      · exact ⟨c₂.edges_subset_edgeSet hf₁, hx3⟩
      · exact ⟨c₂.edges_subset_edgeSet hf₂, hx4⟩
    have hcard_ge : 4 ≤ (K.incidenceFinset x).card := by
      calc
        4 = ({e₁, e₂} : Finset (Sym2 (Fin 3 ⊕ Fin 3))).card + ({f₁, f₂} : Finset _).card := by
              rw [Finset.card_pair hne12, Finset.card_pair hne34]
        _ = ({e₁, e₂} ∪ {f₁, f₂} : Finset _).card :=
              (Finset.card_union_of_disjoint hdisj_ef).symm
        _ ≤ (K.incidenceFinset x).card := Finset.card_le_card hsub
    rw [card_incidenceFinset_eq_degree, hdeg3 x] at hcard_ge
    omega
  -- Step 2: `K₃,₃` is triangle-free, so each cycle uses `≥ 4` vertices, contradicting `|V| = 6`.
  have hlen4 : ∀ {w : Fin 3 ⊕ Fin 3} (c : K.Walk w w), c.IsCycle → 4 ≤ c.support.toFinset.card := by
    intro w c hc
    rw [card_cycle_support_eq_length c hc]
    have h3 := hc.three_le_length
    have hne3 : c.length ≠ 3 := by
      intro hlen3
      cases c with
      | nil => simp at hlen3
      | @cons _ a _ h1 p1 =>
        cases p1 with
        | nil => simp at hlen3
        | @cons _ b _ h2 p2 =>
          cases p2 with
          | nil => simp at hlen3
          | @cons _ c0 _ h3' p3 =>
            cases p3 with
            | nil => cases w <;> cases a <;> cases b <;> simp [K] at h1 h2 h3'
            | cons _ _ => simp at hlen3
    omega
  have h1 := hlen4 c₁ hc₁
  have h2 := hlen4 c₂ hc₂
  have hunion : (c₁.support.toFinset ∪ c₂.support.toFinset).card ≤ Fintype.card (Fin 3 ⊕ Fin 3) :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hSdisj] at hunion
  have hcard6 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  omega

end PaperLib.SimpleGraph
