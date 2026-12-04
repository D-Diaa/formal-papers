module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PaperLib.Combinatorics.SimpleGraph.MaxLeafNumber

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Simple-Graph Subdivisions and the `< 4ℓ` Maximum Leaf Number Bound

This module defines simple-graph subdivisions (`PaperLib.SimpleGraph.SubdivisionWitness`,
`PaperLib.SimpleGraph.IsGraphSubdivision`) and proves the Kleitman–West / Fellows–Lokshtanov–
Misra–Mnich–Rosamond–Saurabh simple-graph subdivision order bound: every finite connected simple
graph `G` on at least `2` vertices with maximum leaf number `ℓ = G.maxLeafNum` is a subdivision
of a connected simple graph `H` on a vertex subset `C ⊆ V` with `C.card < 4 * ℓ`, under standard
Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.SubdivisionWitness`: an explicit witness that a simple graph `G` on `V` is
  a subdivision of a simple graph `H` on a core subset `C : Set V`, replacing each edge of `H` by
  an internally disjoint simple path in `G` whose internal vertices lie outside `C`.
* `PaperLib.SimpleGraph.IsGraphSubdivision`: the propositional predicate `Nonempty
  (SubdivisionWitness G C H)`.

## Main results

* `PaperLib.SimpleGraph.SubdivisionWitness.unique_path_avoiding_core`: in a simple-graph
  subdivision, any two simple paths between the same endpoints whose internal vertices avoid the
  core `C` must coincide (in particular, between any two core vertices there is at most one
  `C`-internally-disjoint path).
* `PaperLib.SimpleGraph.card_lt_four_mul_maxLeafNum_of_deg_two_triangle`: every finite connected
  simple graph `H` on at least `2` vertices in which every degree-`2` vertex lies in a triangle
  satisfies `Fintype.card W < 4 * H.maxLeafNum`.
* `PaperLib.SimpleGraph.exists_simple_subdivision_card_lt_four_mul_maxLeafNum`: every finite
  connected simple graph `G` with `2 ≤ Fintype.card V` admits a core `C : Finset V` with
  `C.card < 4 * G.maxLeafNum` and a connected simple graph `H` on `C` such that `G` is a
  subdivision of `H`.

## References

* D. J. Kleitman and D. B. West, "Spanning trees with many leaves," *SIAM Journal on Discrete
  Mathematics* 4(1):99–106, 1991. doi:10.1137/0404010.
* M. R. Fellows, D. Lokshtanov, N. Misra, M. Mnich, F. Rosamond, and S. Saurabh, "The complexity
  ecology of parameters: an illustration using bounded max leaf number," *Theory of Computing
  Systems* 45(4):822–848, 2009. doi:10.1007/s00224-009-9167-9.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Simple-Graph Subdivisions and Uniqueness of Core-Avoiding Paths -/

section SubdivisionDefs

variable {V : Type*}

/-- An explicit witness that `G : SimpleGraph V` is a subdivision of a simple graph `H` on a core
vertex subset `C : Set V`: every edge of `H` is replaced by a simple path in `G` whose internal
vertices lie outside `C`, internal vertices of distinct edges are disjoint, and these paths cover
all vertices outside `C` and all edges of `G`. -/
@[ext]
structure SubdivisionWitness (G : _root_.SimpleGraph V) (C : Set V)
    (H : _root_.SimpleGraph C) where
  /-- The simple path in `G` corresponding to each edge of `H`. -/
  path : ∀ ⦃a b : C⦄, H.Adj a b → G.Walk a.1 b.1
  /-- Each subdivided edge is a simple path. -/
  path_isPath : ∀ ⦃a b : C⦄ (h : H.Adj a b), (path h).IsPath
  /-- Reversing an edge reverses its subdivided path. -/
  path_symm : ∀ ⦃a b : C⦄ (h : H.Adj a b), path h.symm = (path h).reverse
  /-- Internal vertices of subdivided edges lie outside `C`. -/
  path_internal : ∀ ⦃a b : C⦄ (h : H.Adj a b) (v : V),
    v ∈ (path h).support → v ≠ a.1 → v ≠ b.1 → v ∉ C
  /-- Distinct edges of `H` have disjoint internal vertices. -/
  internal_disjoint : ∀ ⦃a b c d : C⦄ (h₁ : H.Adj a b) (h₂ : H.Adj c d),
    s(a, b) ≠ s(c, d) → ∀ v : V,
      v ∈ (path h₁).support → v ≠ a.1 → v ≠ b.1 →
      v ∈ (path h₂).support → v ≠ c.1 → v ≠ d.1 → False
  /-- Every vertex outside `C` lies on some subdivided edge. -/
  mem_of_notMem : ∀ v : V, v ∉ C → ∃ (a b : C) (h : H.Adj a b), v ∈ (path h).support
  /-- Every edge of `G` belongs to some subdivided edge. -/
  adj_iff : ∀ u v : V, G.Adj u v ↔
    ∃ (a b : C) (h : H.Adj a b), s(u, v) ∈ (path h).edges

/-- `G` is a subdivision of the simple graph `H` on core vertex set `C ⊆ V`. -/
def IsGraphSubdivision (G : _root_.SimpleGraph V) (C : Set V)
    (H : _root_.SimpleGraph C) : Prop :=
  Nonempty (SubdivisionWitness G C H)

/-- Equivalence characterizing `IsGraphSubdivision`. -/
theorem isGraphSubdivision_iff {G : _root_.SimpleGraph V} {C : Set V}
    {H : _root_.SimpleGraph C} :
    IsGraphSubdivision G C H ↔ Nonempty (SubdivisionWitness G C H) := by rfl

/-- Every simple graph `G` is trivially a subdivision of itself on `Set.univ`. -/
def SubdivisionWitness.refl (G : _root_.SimpleGraph V) :
    SubdivisionWitness G Set.univ (G.induce Set.univ) :=
  SubdivisionWitness.mk
    (fun _ _ h => Walk.cons (induce_adj.mp h) Walk.nil)
    (fun _ _ h => Walk.IsPath.cons Walk.IsPath.nil (by
      simp only [Walk.support_nil, List.mem_singleton]
      exact fun heq => h.ne (Subtype.ext heq)))
    (fun _ _ _ => rfl)
    (fun _ _ _ v hv ha hb => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hv; exact (hv.elim ha hb).elim)
    (fun _ _ _ _ _ _ _ v hv ha hb => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hv; exact (hv.elim ha hb).elim)
    (fun v hv => (hv (Set.mem_univ v)).elim)
    (fun u v =>
      ⟨fun h => ⟨⟨u, Set.mem_univ _⟩, ⟨v, Set.mem_univ _⟩, induce_adj.mpr h, by simp⟩,
       fun ⟨_, _, h, he⟩ => by
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          [exact hu ▸ hv ▸ induce_adj.mp h; exact hu ▸ hv ▸ (induce_adj.mp h).symm]⟩)

/-- Every simple graph is a subdivision of itself on `Set.univ`. -/
theorem isGraphSubdivision_refl (G : _root_.SimpleGraph V) :
    IsGraphSubdivision G Set.univ (G.induce Set.univ) :=
  ⟨SubdivisionWitness.refl G⟩

/-- Every vertex outside the core `C` lies on a unique unordered subdivided edge of `H`. -/
theorem SubdivisionWitness.existsUnique_edge_of_notMem {G : _root_.SimpleGraph V} {C : Set V}
    {H : _root_.SimpleGraph C} (W : SubdivisionWitness G C H) {v : V} (hv : v ∉ C) :
    ∃ e : Sym2 C, (∀ a b : C, s(a, b) = e → ∃ h : H.Adj a b, v ∈ (W.path h).support) ∧
      ∀ a b : C, ∀ h : H.Adj a b, v ∈ (W.path h).support → s(a, b) = e := by
  obtain ⟨a₀, b₀, h₀, hv₀⟩ := W.mem_of_notMem v hv
  have hne_a₀ : v ≠ a₀.1 := fun heq => hv (heq ▸ a₀.2)
  have hne_b₀ : v ≠ b₀.1 := fun heq => hv (heq ▸ b₀.2)
  refine ⟨s(a₀, b₀), ?_, ?_⟩
  · intro a b hs
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h₀, hv₀⟩
    · refine ⟨h₀.symm, ?_⟩
      rw [W.path_symm h₀, Walk.support_reverse, List.mem_reverse]
      exact hv₀
  · intro a b h hvab
    by_contra hne
    exact W.internal_disjoint h h₀ hne v hvab (fun heq => hv (heq ▸ a.2))
      (fun heq => hv (heq ▸ b.2)) hv₀ hne_a₀ hne_b₀

private lemma sym2_eq_of_mem_core {V : Type*} {C : Set V} {a b c d : C} {u v : V}
    (huv : u ≠ v) (hu1 : u = a.1 ∨ u = b.1) (hv1 : v = a.1 ∨ v = b.1)
    (hu2 : u = c.1 ∨ u = d.1) (hv2 : v = c.1 ∨ v = d.1) : s(a, b) = s(c, d) := by
  have h1 : s(a.1, b.1) = s(u, v) := by
    rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl <;>
      first | exact (huv rfl).elim | rfl | exact Sym2.eq_swap
  have h2 : s(c.1, d.1) = s(u, v) := by
    rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl <;>
      first | exact (huv rfl).elim | rfl | exact Sym2.eq_swap
  rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext e1, Subtype.ext e2⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext e1, Subtype.ext e2⟩)

/-- Every edge of `G` lies on a unique unordered subdivided edge of `H`. -/
theorem SubdivisionWitness.edge_unique_of_mem_edges {G : _root_.SimpleGraph V} {C : Set V}
    {H : _root_.SimpleGraph C} (W : SubdivisionWitness G C H)
    {a b c d : C} (h₁ : H.Adj a b) (h₂ : H.Adj c d)
    {u v : V} (he₁ : s(u, v) ∈ (W.path h₁).edges) (he₂ : s(u, v) ∈ (W.path h₂).edges) :
    s(a, b) = s(c, d) := by
  by_contra hne
  have hu₁ := Walk.fst_mem_support_of_mem_edges _ he₁
  have hv₁ := Walk.snd_mem_support_of_mem_edges _ he₁
  have hu₂ := Walk.fst_mem_support_of_mem_edges _ he₂
  have hv₂ := Walk.snd_mem_support_of_mem_edges _ he₂
  by_cases huC : u ∈ C
  · by_cases hvC : v ∈ C
    · have hmem : ∀ {p q : C} (hpq : H.Adj p q) {z : V}, z ∈ (W.path hpq).support → z ∈ C →
          z = p.1 ∨ z = q.1 := fun hpq z hz hzC => by
        by_contra h; push Not at h; exact W.path_internal hpq z hz h.1 h.2 hzC
      exact hne (sym2_eq_of_mem_core (W.adj_iff u v |>.mpr ⟨a, b, h₁, he₁⟩).ne
        (hmem h₁ hu₁ huC) (hmem h₁ hv₁ hvC) (hmem h₂ hu₂ huC) (hmem h₂ hv₂ hvC))
    · exact W.internal_disjoint h₁ h₂ hne v hv₁ (fun h => hvC (h ▸ a.2))
        (fun h => hvC (h ▸ b.2)) hv₂ (fun h => hvC (h ▸ c.2)) (fun h => hvC (h ▸ d.2))
  · exact W.internal_disjoint h₁ h₂ hne u hu₁ (fun h => huC (h ▸ a.2))
      (fun h => huC (h ▸ b.2)) hu₂ (fun h => huC (h ▸ c.2)) (fun h => huC (h ▸ d.2))

/-- In a simple-graph subdivision, any simple path `p` of positive length whose internal vertices
lie outside `C` has all of its edges contained in a single subdivided edge `W.path h`. -/
theorem SubdivisionWitness.walk_edges_subset_single_path {G : _root_.SimpleGraph V} {C : Set V}
    {H : _root_.SimpleGraph C} (W : SubdivisionWitness G C H)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hpos : 0 < p.length)
    (hint : ∀ z ∈ p.support, z ≠ u → z ≠ v → z ∉ C) :
    ∃ (a b : C) (h : H.Adj a b), ∀ e ∈ p.edges, e ∈ (W.path h).edges := by
  induction p with
  | nil => simp at hpos
  | @cons x y z hxy q ih =>
    obtain ⟨a, b, h, hxy_mem⟩ := (W.adj_iff x y).mp hxy
    cases q with
    | nil =>
      refine ⟨a, b, h, ?_⟩
      intro e he
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      exact he ▸ hxy_mem
    | @cons y w z hyw q' =>
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      have hq_path : (Walk.cons hyw q').IsPath :=
        Walk.IsPath.of_cons hp
      have hy_notC : y ∉ C := by
        have hyx : y ≠ x := hxy.ne.symm
        have hyz : y ≠ z := fun heq => by
          subst heq
          have hnd' := hq_path.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd'
          exact hnd'.1 (Walk.end_mem_support q')
        exact hint y (by simp) hyx hyz
      have hint' : ∀ t ∈ (Walk.cons hyw q').support, t ≠ y → t ≠ z → t ∉ C := by
        intro t ht hty htz
        by_cases htx : t = x
        · subst htx
          exact (hnd.1 (by simpa using ht)).elim
        · exact hint t (List.mem_cons_of_mem x ht) htx htz
      obtain ⟨c, d, h', hq_edges⟩ := ih hq_path (by simp) hint'
      have hy_mem_h : y ∈ (W.path h).support := Walk.snd_mem_support_of_mem_edges _ hxy_mem
      have hyw_mem_h' : s(y, w) ∈ (W.path h').edges := hq_edges s(y, w) (by simp)
      have hy_mem_h' : y ∈ (W.path h').support := Walk.fst_mem_support_of_mem_edges _ hyw_mem_h'
      have hcd : s(a, b) = s(c, d) := by
        by_contra hne
        exact W.internal_disjoint h h' hne y hy_mem_h
          (fun heq => hy_notC (heq ▸ a.2)) (fun heq => hy_notC (heq ▸ b.2))
          hy_mem_h' (fun heq => hy_notC (heq ▸ c.2)) (fun heq => hy_notC (heq ▸ d.2))
      refine ⟨a, b, h, fun e he => ?_⟩
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | heq
      · exact hxy_mem
      · have hmem' := hq_edges e (by simp [heq])
        rcases Sym2.eq_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmem'
        · rw [W.path_symm h, Walk.edges_reverse, List.mem_reverse] at hmem'
          exact hmem'

private lemma fromEdgeSet_walk_isAcyclic {G : _root_.SimpleGraph V} {a b : V}
    {w : G.Walk a b} (hw : w.IsPath) :
    (fromEdgeSet {e : Sym2 V | e ∈ w.edges}).IsAcyclic := by
  classical
  induction w with
  | nil =>
    convert isAcyclic_bot (V := V)
    ext x y; simp
  | @cons x y z hxy q ih =>
    have hq : q.IsPath := Walk.IsPath.of_cons hw
    have hx_not_q : x ∉ q.support := by
      have hnd := hw.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    set Hq : _root_.SimpleGraph V := fromEdgeSet {e : Sym2 V | e ∈ q.edges}
    have hEq : fromEdgeSet {e : Sym2 V | e ∈ (Walk.cons hxy q).edges} = Hq ⊔ edge x y := by
      ext u v
      simp only [Hq, fromEdgeSet_adj, Walk.edges_cons, List.mem_cons, sup_adj, edge_adj]
      change (s(u, v) = s(x, y) ∨ s(u, v) ∈ q.edges) ∧ u ≠ v ↔ _
      constructor
      · rintro ⟨h1 | h2, huv⟩
        · exact Or.inr ⟨Sym2.eq_iff.mp h1, huv⟩
        · exact Or.inl ⟨h2, huv⟩
      · rintro (⟨h2, huv⟩ | ⟨h1, huv⟩)
        · exact ⟨Or.inr h2, huv⟩
        · exact ⟨Or.inl (Sym2.eq_iff.mpr h1), huv⟩
    rw [hEq]
    refine (ih hq).sup_edge_of_not_reachable ?_
    rintro ⟨r⟩
    have hnot : ∀ {u v : V}, Hq.Walk u v → u = x → v ≠ x → False := by
      intro u v r' hu hv
      cases r' with
      | nil => exact hv hu
      | @cons u t v hut _ =>
        subst hu
        have hm := hut.1
        exact hx_not_q (Walk.fst_mem_support_of_mem_edges q hm)
    exact hnot r rfl hxy.ne.symm

/-- **Unique `C`-internally-disjoint path**: in a simple-graph subdivision `W`, for any two
vertices `u, v : V`, there is at most one simple `u`-`v` path in `G` whose internal vertices lie
outside `C`. -/
theorem SubdivisionWitness.unique_path_avoiding_core {G : _root_.SimpleGraph V} {C : Set V}
    {H : _root_.SimpleGraph C} (W : SubdivisionWitness G C H) {u v : V}
    (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (hp_int : ∀ z ∈ p.support, z ≠ u → z ≠ v → z ∉ C)
    (hq_int : ∀ z ∈ q.support, z ≠ u → z ≠ v → z ∉ C) :
    p = q := by
  by_cases huv : u = v
  · subst huv
    have hp0 : p = Walk.nil := by
      cases p with
      | nil => rfl
      | cons _ q => exact ((List.nodup_cons.mp hp.support_nodup).1 (Walk.end_mem_support q)).elim
    have hq0 : q = Walk.nil := by
      cases q with
      | nil => rfl
      | cons _ r => exact ((List.nodup_cons.mp hq.support_nodup).1 (Walk.end_mem_support r)).elim
    exact hp0.trans hq0.symm
  · have hp_pos : 0 < p.length := by
      cases p with | nil => exact (huv rfl).elim | cons _ _ => simp
    have hq_pos : 0 < q.length := by
      cases q with | nil => exact (huv rfl).elim | cons _ _ => simp
    obtain ⟨a₁, b₁, h₁, hp_sub⟩ := W.walk_edges_subset_single_path p hp hp_pos hp_int
    obtain ⟨a₂, b₂, h₂, hq_sub⟩ := W.walk_edges_subset_single_path q hq hq_pos hq_int
    have hs_eq : s(a₁, b₁) = s(a₂, b₂) := by
      have hu₁ : u ∈ (W.path h₁).support := by
        cases p with
        | nil => simp at hp_pos
        | @cons _ y _ _ _ => exact Walk.fst_mem_support_of_mem_edges _ (hp_sub s(u, y) (by simp))
      have hu₂ : u ∈ (W.path h₂).support := by
        cases q with
        | nil => simp at hq_pos
        | @cons _ y _ _ _ => exact Walk.fst_mem_support_of_mem_edges _ (hq_sub s(u, y) (by simp))
      by_cases huC : u ∈ C
      · have hv₁ : v ∈ (W.path h₁).support := by
          cases hr : p.reverse with
          | nil => have := Walk.length_reverse p; rw [hr] at this; simp at this; omega
          | @cons _ y _ _ _ =>
            have hm : s(v, y) ∈ p.edges := by
              have : s(v, y) ∈ p.reverse.edges := by rw [hr]; simp
              rwa [Walk.edges_reverse, List.mem_reverse] at this
            exact Walk.fst_mem_support_of_mem_edges _ (hp_sub _ hm)
        have hv₂ : v ∈ (W.path h₂).support := by
          cases hr : q.reverse with
          | nil => have := Walk.length_reverse q; rw [hr] at this; simp at this; omega
          | @cons _ y _ _ _ =>
            have hm : s(v, y) ∈ q.edges := by
              have : s(v, y) ∈ q.reverse.edges := by rw [hr]; simp
              rwa [Walk.edges_reverse, List.mem_reverse] at this
            exact Walk.fst_mem_support_of_mem_edges _ (hq_sub _ hm)
        by_cases hvC : v ∈ C
        · have hmem : ∀ {p q : C} (hpq : H.Adj p q) {z : V}, z ∈ (W.path hpq).support → z ∈ C →
              z = p.1 ∨ z = q.1 := fun hpq z hz hzC => by
            by_contra h; push Not at h; exact W.path_internal hpq z hz h.1 h.2 hzC
          exact sym2_eq_of_mem_core huv
            (hmem h₁ hu₁ huC) (hmem h₁ hv₁ hvC) (hmem h₂ hu₂ huC) (hmem h₂ hv₂ hvC)
        · exact (W.existsUnique_edge_of_notMem hvC).choose_spec.2 a₁ b₁ h₁ hv₁ |>.trans
            ((W.existsUnique_edge_of_notMem hvC).choose_spec.2 a₂ b₂ h₂ hv₂).symm
      · exact (W.existsUnique_edge_of_notMem huC).choose_spec.2 a₁ b₁ h₁ hu₁ |>.trans
          ((W.existsUnique_edge_of_notMem huC).choose_spec.2 a₂ b₂ h₂ hu₂).symm
    set K : _root_.SimpleGraph V := fromEdgeSet {e : Sym2 V | e ∈ (W.path h₁).edges}
    have hK_le : K ≤ G := fun x y hxy => (W.adj_iff x y).mpr ⟨a₁, b₁, h₁, hxy.1⟩
    have hK_acyc : K.IsAcyclic := fromEdgeSet_walk_isAcyclic (W.path_isPath h₁)
    have hq_sub' : ∀ e ∈ q.edges, e ∈ (W.path h₁).edges := fun e he => by
      have hm := hq_sub e he
      rcases Sym2.eq_iff.mp hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hm
      · rw [W.path_symm h₁, Walk.edges_reverse, List.mem_reverse] at hm; exact hm
    let pK : K.Walk u v := p.transfer K (fun e he => by
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, fromEdgeSet_adj]
        exact ⟨hp_sub _ he, ((W.adj_iff x y).mpr ⟨a₁, b₁, h₁, hp_sub _ he⟩).ne⟩)
    let qK : K.Walk u v := q.transfer K (fun e he => by
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, fromEdgeSet_adj]
        exact ⟨hq_sub' _ he, ((W.adj_iff x y).mpr ⟨a₁, b₁, h₁, hq_sub' _ he⟩).ne⟩)
    have hpK_path : pK.IsPath := by
      rw [Walk.isPath_def, Walk.support_transfer]; exact hp.support_nodup
    have hqK_path : qK.IsPath := by
      rw [Walk.isPath_def, Walk.support_transfer]; exact hq.support_nodup
    have heqK : (⟨pK, hpK_path⟩ : K.Path u v) = ⟨qK, hqK_path⟩ :=
      (hK_acyc.subsingleton_path u v).elim _ _
    have htr : ∀ {a b : V} (r : G.Walk a b) (hr), (r.transfer K hr).mapLe hK_le = r := by
      intro a b r hr; induction r with
      | nil => rfl
      | cons _ _ ih => exact congrArg _ (ih _)
    rw [← htr p _, ← htr q _]
    exact congrArg (fun x => x.1.mapLe hK_le) heqK

end SubdivisionDefs

/-! ### 2. Degree-2 Suppression Preserving Subdivision and `maxLeafNum` -/

section Suppression

variable {V : Type*}

/-- Graph obtained from `H` by suppressing a degree-`2` vertex `w` with neighbors `a, b`. -/
def suppressGraph {C : Set V} (H : _root_.SimpleGraph C) (w a b : C) :
    _root_.SimpleGraph {x : C // x ≠ w} where
  Adj x y := H.Adj x.1 y.1 ∨ (s(x.1, y.1) = s(a, b) ∧ x.1 ≠ y.1)
  symm := ⟨fun _x _y h => h.elim (fun h1 => Or.inl h1.symm)
    (fun ⟨h1, h2⟩ => Or.inr ⟨Sym2.eq_swap.trans h1, h2.symm⟩)⟩
  loopless := ⟨fun x h => h.elim (H.loopless.irrefl x.1) (fun ⟨_, h2⟩ => h2 rfl)⟩

/-- Adjacency characterization for `suppressGraph`. -/
@[simp]
theorem suppressGraph_adj_iff {C : Set V} {H : _root_.SimpleGraph C} {w a b : C}
    {x y : {x : C // x ≠ w}} :
    (suppressGraph H w a b).Adj x y ↔ H.Adj x.1 y.1 ∨ (s(x.1, y.1) = s(a, b) ∧ x.1 ≠ y.1) := by
  rfl

/-- Suppressing a degree-`2` vertex preserves connectedness. -/
theorem suppressGraph_connected {C : Set V} {H : _root_.SimpleGraph C}
    (hConn : H.Connected) {w a b : C} (hwa : H.Adj w a) (hwb : H.Adj w b) (hab_ne : a ≠ b)
    (hdeg : ∀ x : C, H.Adj w x → x = a ∨ x = b) :
    (suppressGraph H w a b).Connected := by
  classical
  set H' := suppressGraph H w a b
  have hwalk : ∀ (n : ℕ) {u v : C} (p : H.Walk u v), p.length = n →
      (hu : u ≠ w) → (hv : v ≠ w) → p.IsPath → H'.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v p hlen hu hv hp
      cases p with
      | nil => exact Reachable.rfl
      | @cons _ y _ hxy q =>
        by_cases hyw : y = w
        · subst hyw
          cases q with
          | nil => exact (hv rfl).elim
          | @cons _ t _ hyt q' =>
            have hxt : H'.Adj ⟨u, hu⟩ ⟨t, hyt.ne.symm⟩ := by
              have hx_ab := hdeg u hxy.symm
              have ht_ab := hdeg t hyt
              have hxt_ne : u ≠ t := fun heq => by
                have hnd := hp.support_nodup
                simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.1 (Or.inr (heq ▸ Walk.start_mem_support q'))
              refine Or.inr ⟨?_, hxt_ne⟩
              rcases hx_ab with rfl | rfl <;> rcases ht_ab with rfl | rfl <;>
                first | exact (hxt_ne rfl).elim | rfl | exact Sym2.eq_swap
            exact hxt.reachable.trans (ih q'.length (by simp at hlen; omega) q' rfl
              hyt.ne.symm hv hp.of_cons.of_cons)
        · have hxy' : H'.Adj ⟨u, hu⟩ ⟨y, hyw⟩ := Or.inl hxy
          exact hxy'.reachable.trans (ih q.length (by simp at hlen; omega) q rfl hyw hv hp.of_cons)
  exact { preconnected := fun x y =>
            let ⟨p⟩ := hConn x.1 y.1; hwalk _ p.toPath.1 rfl x.2 y.2 p.toPath.2
          nonempty := ⟨⟨a, hwa.ne.symm⟩⟩ }

/-- Suppressing a degree-`2` vertex whose neighbors are non-adjacent does not increase
`maxLeafNum`. -/
theorem suppressGraph_maxLeafNum_le {C : Set V} [Fintype C]
    {H : _root_.SimpleGraph C} {w a b : C} (hwa : H.Adj w a) (hwb : H.Adj w b) (hab_ne : a ≠ b)
    [Fintype {x : C // x ≠ w}] :
    maxLeafNum (suppressGraph H w a b) ≤ maxLeafNum H := by
  classical
  set H' := suppressGraph H w a b
  have ha' : a ≠ w := hwa.ne.symm
  have hb' : b ≠ w := hwb.ne.symm
  let a' : {x : C // x ≠ w} := ⟨a, ha'⟩
  let b' : {x : C // x ≠ w} := ⟨b, hb'⟩
  by_cases hH' : H'.Connected
  · obtain ⟨T', ⟨hT'le, hT'tree⟩, hT'eq⟩ := exists_isSpanningTree_leaves_eq_maxLeafNum hH'
    rw [← hT'eq]
    let emb : {x : C // x ≠ w} ↪ C := ⟨Subtype.val, Subtype.val_injective⟩
    have hcardC : Fintype.card C = Fintype.card {x : C // x ≠ w} + 1 := by
      have h1 : Fintype.card {x : C // x ≠ w} = Fintype.card C - Fintype.card {x : C // x = w} := by
        convert Fintype.card_subtype_compl (p := fun x : C => x = w)
      have h2 : Fintype.card {x : C // x = w} = 1 := Fintype.card_unique
      have hpos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨w⟩
      omega
    have hsum_erase : ∀ T : _root_.SimpleGraph C,
        (∑ z : C, T.degree z) = T.degree w + ∑ x : {x : C // x ≠ w}, T.degree x.1 := fun T => by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset C) (fun z => T.degree z)
        (Finset.mem_univ w)
      rw [← hsplit]; congr 1
      refine Finset.sum_nbij' (fun z => if hz : z = w then a' else ⟨z, hz⟩) Subtype.val
        (fun _ _ => Finset.mem_univ _) (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun z hz => by simp [(Finset.mem_erase.mp hz).1]) (fun x _ => by simp [x.2])
        (fun z hz => by rw [dite_eq_right (Finset.mem_erase.mp hz).1])
    have hisTree : ∀ T : _root_.SimpleGraph C, T.Connected →
        (∑ z : C, T.degree z) = (∑ x : {x : C // x ≠ w}, T'.degree x) + 2 → T.IsTree := by
      intro T hTc hsum
      refine isTree_iff_connected_and_card.mpr ⟨hTc, ?_⟩
      have := T.sum_degrees_eq_twice_card_edges
      have := T'.sum_degrees_eq_twice_card_edges
      have := hT'tree.card_edgeFinset
      rw [Nat.card_coe_set_eq, ← T.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
      omega
    -- Define `T : SimpleGraph C` depending on whether `T'.Adj a' b'`.
    by_cases habT : T'.Adj a' b'
    · -- Subdivide edge `a'-b'` of `T'` with `w`!
      let T : _root_.SimpleGraph C :=
        { Adj := fun x y =>
            if hx : x = w then y = a ∨ y = b
            else if hy : y = w then x = a ∨ x = b
            else T'.Adj ⟨x, hx⟩ ⟨y, hy⟩ ∧ s(x, y) ≠ s(a, b)
          symm := ⟨fun x y h => by
            by_cases hx : x = w <;> by_cases hy : y = w <;> simp only [hx, hy, ↓reduceDIte] at h ⊢
            · subst hx; exact h.elim (fun h1 => (ha' h1.symm).elim) (fun h2 => (hb' h2.symm).elim)
            · exact h
            · exact h
            · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
          loopless := ⟨fun x h => by
            by_cases hx : x = w <;> simp only [hx, ↓reduceDIte] at h
            · subst hx; exact h.elim (fun h1 => ha' h1.symm) (fun h2 => hb' h2.symm)
            · exact T'.loopless.irrefl _ h.1⟩ }
      have hTle : T ≤ H := fun x y h => by
        by_cases hx : x = w <;> by_cases hy : y = w <;> simp only [T, hx, hy, ↓reduceDIte] at h
        · subst hx; exact h.elim (fun h1 => (ha' h1.symm).elim) (fun h2 => (hb' h2.symm).elim)
        · subst hx; exact h.elim (fun h1 => h1 ▸ hwa) (fun h2 => h2 ▸ hwb)
        · subst hy; exact h.elim (fun h1 => h1 ▸ hwa.symm) (fun h2 => h2 ▸ hwb.symm)
        · exact (hT'le h.1).elim id (fun ⟨hs, _⟩ => (h.2 hs).elim)
      have hTwalk : ∀ {x y : {x : C // x ≠ w}}, T'.Walk x y → T.Reachable x.1 y.1 := by
        intro x y p; induction p with
        | nil => exact Reachable.rfl
        | @cons u v z huv _ ih =>
          refine Reachable.trans ?_ ih
          by_cases hs : s(u.1, v.1) = s(a, b)
          · have hwaT : T.Adj w a := by simp [T]
            have hwbT : T.Adj w b := by simp [T]
            rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
            · exact hwaT.symm.reachable.trans hwbT.reachable
            · exact hwbT.symm.reachable.trans hwaT.reachable
          · exact Adj.reachable (by simp [T, u.2, v.2, huv, hs])
      have hTconn : T.Connected := by
        have hwaT : T.Adj w a := by simp [T]
        have hr : ∀ z : C, T.Reachable a z := fun z =>
          if hz : z = w then hz ▸ hwaT.symm.reachable
          else hTwalk (hT'tree.connected a' ⟨z, hz⟩).some
        exact { preconnected := fun x y => (hr x).symm.trans (hr y), nonempty := ⟨w⟩ }
      have hTdeg_w : T.degree w = 2 := by
        rw [← card_neighborFinset_eq_degree,
          show T.neighborFinset w = {a, b} by ext z; simp [T, mem_neighborFinset],
          Finset.card_pair hab_ne]
      have hTdeg_end : ∀ (p q : {x : C // x ≠ w}), s(p.1, q.1) = s(a, b) → T'.Adj p q →
          T.degree p.1 = T'.degree p := fun p q hpq hpqT => by
        have hp_ab : p.1 = a ∨ p.1 = b := by
          rcases Sym2.eq_iff.mp hpq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
        have hset : T.neighborFinset p.1 = insert w (((T'.neighborFinset p).erase q).map emb) := by
          ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
            Finset.mem_erase, emb, Function.Embedding.coeFn_mk]
          by_cases hzw : z = w
          · subst hzw; simp [T, p.2, hp_ab]
          · simp only [T, p.2, hzw, ↓reduceDIte, false_or]
            refine ⟨fun ⟨hadj, hne⟩ => ⟨⟨z, hzw⟩,
                ⟨fun hz => hne (by rw [← hpq]; exact congrArg (fun t => s(p.1, t.1)) hz), hadj⟩,
                rfl⟩,
              fun ⟨⟨z', hz'⟩, ⟨hneq, hadj⟩, hze⟩ => by
                dsimp only at hze; subst hze; refine ⟨hadj, fun hs => ?_⟩
                rcases Sym2.eq_iff.mp (hs.trans hpq.symm) with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hneq (Subtype.ext h2)
                · exact hpqT.ne (Subtype.ext h1)⟩
        rw [← card_neighborFinset_eq_degree, hset,
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_map, Finset.mem_erase, emb, Function.Embedding.coeFn_mk,
              not_exists, not_and]; intro x _ h; exact x.2 h),
          Finset.card_map, Finset.card_erase_add_one ((mem_neighborFinset T' p q).mpr hpqT),
          card_neighborFinset_eq_degree]
      have hTdeg_ne : ∀ x : {x : C // x ≠ w}, T.degree x.1 = T'.degree x := fun x => by
        by_cases hxa : x = a'
        · exact hxa ▸ hTdeg_end a' b' rfl habT
        · by_cases hxb : x = b'
          · exact hxb ▸ hTdeg_end b' a' Sym2.eq_swap habT.symm
          · have hset : T.neighborFinset x.1 = (T'.neighborFinset x).map emb := by
              ext z; simp only [mem_neighborFinset, Finset.mem_map, emb,
                Function.Embedding.coeFn_mk]
              by_cases hzw : z = w
              · subst hzw
                simp only [T, x.2, ↓reduceDIte, show ¬(x.1 = a ∨ x.1 = b) from fun h =>
                  h.elim (fun h1 => hxa (Subtype.ext h1)) (fun h2 => hxb (Subtype.ext h2)),
                  false_iff, not_exists, not_and]
                intro ⟨z', hz'⟩ _ h; exact hz' h
              · simp only [T, x.2, hzw, ↓reduceDIte]
                refine ⟨fun h => ⟨⟨z, hzw⟩, h.1, rfl⟩, fun ⟨⟨z', hz'⟩, hadj, hze⟩ => by
                  dsimp only at hze; subst hze; refine ⟨hadj, fun hs => ?_⟩
                  rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hxa (Subtype.ext h1)
                  · exact hxb (Subtype.ext h1)⟩
            simp [← card_neighborFinset_eq_degree, hset]
      have hsumT : T.degree w + ∑ x : {x : C // x ≠ w}, T.degree x.1 = ∑ x, T'.degree x + 2 := by
        rw [hTdeg_w]; simp_rw [hTdeg_ne]; omega
      have hTtree : T.IsTree := hisTree T hTconn (by rw [hsum_erase]; convert hsumT)
      have hTleaves : T.leaves = T'.leaves.map emb := by
        ext z; simp only [mem_leaves_iff, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        by_cases hzw : z = w
        · subst hzw; simp [hTdeg_w]
        · exact ⟨fun h => ⟨⟨z, hzw⟩, (hTdeg_ne ⟨z, hzw⟩).symm.trans h, rfl⟩,
            fun ⟨x, hx, hxz⟩ => hxz ▸ (hTdeg_ne x).trans hx⟩
      have hle : T'.leaves.card ≤ maxLeafNum H := by
        rw [← Finset.card_map emb, ← hTleaves]
        exact le_maxLeafNum_of_le_of_isTree hTle hTtree
      convert hle
    · -- `¬ T'.Adj a' b'`: attach `w` as a leaf to `a`!
      let T : _root_.SimpleGraph C :=
        { Adj := fun x y =>
            if hx : x = w then y = a
            else if hy : y = w then x = a
            else T'.Adj ⟨x, hx⟩ ⟨y, hy⟩
          symm := ⟨fun x y h => by
            by_cases hx : x = w <;> by_cases hy : y = w <;> simp only [hx, hy, ↓reduceDIte] at h ⊢
            · subst hx; exact (ha' h.symm).elim
            · exact h
            · exact h
            · exact h.symm⟩
          loopless := ⟨fun x h => by
            by_cases hx : x = w <;> simp only [hx, ↓reduceDIte] at h
            · subst hx; exact ha' h.symm
            · exact T'.loopless.irrefl _ h⟩ }
      have hTle : T ≤ H := fun x y h => by
        by_cases hx : x = w <;> by_cases hy : y = w <;> simp only [T, hx, hy, ↓reduceDIte] at h
        · subst hx; exact (ha' h.symm).elim
        · subst hx; exact h ▸ hwa
        · subst hy; exact h ▸ hwa.symm
        · refine (hT'le h).elim id fun ⟨hs, _⟩ => (habT ?_).elim
          rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (Subtype.ext h1 : ⟨x, hx⟩ = a') ▸ (Subtype.ext h2 : ⟨y, hy⟩ = b') ▸ h
          · exact (Subtype.ext h2 : ⟨y, hy⟩ = a') ▸ (Subtype.ext h1 : ⟨x, hx⟩ = b') ▸ h.symm
      have hTwalk : ∀ {x y : {x : C // x ≠ w}}, T'.Walk x y → T.Reachable x.1 y.1 := fun p => by
        induction p with
        | nil => exact Reachable.rfl
        | @cons u v z huv _ ih => exact (Adj.reachable (by simp [T, u.2, v.2, huv])).trans ih
      have hTconn : T.Connected := by
        have hwaT : T.Adj w a := by simp [T]
        have hr : ∀ z : C, T.Reachable a z := fun z =>
          if hz : z = w then hz ▸ hwaT.symm.reachable
          else hTwalk (hT'tree.connected a' ⟨z, hz⟩).some
        exact { preconnected := fun x y => (hr x).symm.trans (hr y), nonempty := ⟨w⟩ }
      have hTdeg_w : T.degree w = 1 := by
        rw [← card_neighborFinset_eq_degree,
          show T.neighborFinset w = {a} by ext z; simp [T, mem_neighborFinset],
          Finset.card_singleton]
      have hTdeg_a : T.degree a = T'.degree a' + 1 := by
        have hset : T.neighborFinset a = insert w ((T'.neighborFinset a').map emb) := by
          ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, emb,
            Function.Embedding.coeFn_mk]
          by_cases hzw : z = w
          · subst hzw; simp [T, ha']
          · simp only [T, ha', hzw, ↓reduceDIte, false_or]
            exact ⟨fun h => ⟨⟨z, hzw⟩, h, rfl⟩, fun ⟨x, hx, hxz⟩ => hxz ▸ hx⟩
        rw [← card_neighborFinset_eq_degree, hset,
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
            intro x _ h; exact x.2 h),
          Finset.card_map, card_neighborFinset_eq_degree]
      have hTdeg_other (x : {x : C // x ≠ w}) (hxa : x ≠ a') : T.degree x.1 = T'.degree x := by
        have hset : T.neighborFinset x.1 = (T'.neighborFinset x).map emb := by
          ext z; simp only [mem_neighborFinset, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
          by_cases hzw : z = w
          · subst hzw
            simp only [T, x.2, ↓reduceDIte, show x.1 ≠ a from fun h => hxa (Subtype.ext h),
              false_iff, not_exists, not_and]
            intro ⟨z', hz'⟩ _ h; exact hz' h
          · simp only [T, x.2, hzw, ↓reduceDIte]
            exact ⟨fun h => ⟨⟨z, hzw⟩, h, rfl⟩, fun ⟨z', hz', heq⟩ => heq ▸ hz'⟩
        rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, card_neighborFinset_eq_degree]
      have hsumT : T.degree w + ∑ x : {x : C // x ≠ w}, T.degree x.1 = ∑ x, T'.degree x + 2 := by
        rw [hTdeg_w]
        have hs1 := Finset.add_sum_erase (Finset.univ : Finset {x : C // x ≠ w})
          (fun x => T.degree x.1) (Finset.mem_univ a')
        have hs2 := Finset.add_sum_erase (Finset.univ : Finset {x : C // x ≠ w})
          (fun x => T'.degree x) (Finset.mem_univ a')
        have hcongr : ∑ x ∈ (Finset.univ : Finset {x : C // x ≠ w}).erase a', T.degree x.1 =
            ∑ x ∈ (Finset.univ : Finset {x : C // x ≠ w}).erase a', T'.degree x :=
          Finset.sum_congr rfl fun x hx => hTdeg_other x (Finset.mem_erase.mp hx).1
        rw [← hs1, ← hs2, hcongr, hTdeg_a]; omega
      have hTtree : T.IsTree := hisTree T hTconn (by rw [hsum_erase]; convert hsumT)
      have hcard_le : T'.leaves.card ≤ T.leaves.card := by
        let f : {x : C // x ≠ w} → C := fun x => if x = a' then w else x.1
        refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x₁ _ x₂ _ heq => ?_)
        · dsimp only [f]
          by_cases hxa : x = a'
          · rw [ite_eq_left hxa, Finset.mem_coe, mem_leaves_iff]; exact hTdeg_w
          · rw [ite_eq_right hxa, Finset.mem_coe, mem_leaves_iff]
            rw [Finset.mem_coe, mem_leaves_iff] at hx
            exact (hTdeg_other x hxa).trans hx
        · dsimp only [f] at heq
          by_cases h1 : x₁ = a' <;> by_cases h2 : x₂ = a'
          · exact h1.trans h2.symm
          · rw [ite_eq_left h1, ite_eq_right h2] at heq; exact (x₂.2 heq.symm).elim
          · rw [ite_eq_right h1, ite_eq_left h2] at heq; exact (x₁.2 heq).elim
          · rw [ite_eq_right h1, ite_eq_right h2] at heq; exact Subtype.ext heq
      have hle : T'.leaves.card ≤ maxLeafNum H :=
        hcard_le.trans (le_maxLeafNum_of_le_of_isTree hTle hTtree)
      convert hle
  · rw [maxLeafNum_eq_zero_of_not_connected hH']; exact Nat.zero_le _

private lemma walk_support_cons_tail {G : _root_.SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

private lemma walk_reverse_copy {G : _root_.SimpleGraph V} {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).reverse = p.reverse.copy hv hu := by
  subst hu; subst hv; rfl

/-- Suppressing a degree-`2` vertex in `H` updates a `SubdivisionWitness` to `C \ {w}`. -/
noncomputable def suppressWitness {G : _root_.SimpleGraph V} {C : Set V} {H : _root_.SimpleGraph C}
    (W : SubdivisionWitness G C H) {w a b : C} (hwa : H.Adj w a) (hwb : H.Adj w b)
    (hab_ne : a ≠ b) (hnot : ¬H.Adj a b) (hdeg : ∀ x : C, H.Adj w x → x = a ∨ x = b)
    {C' : Set V} (eqv : C' ≃ {x : C // x ≠ w}) (heqv : ∀ x : C', (eqv x).1.1 = x.1)
    (hC' : ∀ v : V, v ∈ C' ↔ v ∈ C ∧ v ≠ w.1) :
    SubdivisionWitness G C' ((suppressGraph H w a b).comap eqv) := by
  classical
  let H' := (suppressGraph H w a b).comap eqv
  have ha_ne : a ≠ w := hwa.ne.symm
  have hb_ne : b ≠ w := hwb.ne.symm
  have hconcat_isPath : ∀ {c₁ c₂ : C} (h₁ : H.Adj w c₁) (h₂ : H.Adj w c₂), c₁ ≠ c₂ →
      ((W.path h₁.symm).append (W.path h₂)).IsPath := by
    intro c₁ c₂ h₁ h₂ hc₁₂
    rw [Walk.isPath_def, Walk.support_append]
    have hnd1 := (W.path_isPath h₁.symm).support_nodup
    have hnd2 := (W.path_isPath h₂).support_nodup
    have hcons := walk_support_cons_tail (W.path h₂)
    have hnd2_tail : (W.path h₂).support.tail.Nodup := (List.nodup_cons.mp (hcons ▸ hnd2)).2
    refine List.nodup_append.mpr ⟨hnd1, hnd2_tail, fun x hx1 y hy2 hxy => ?_⟩
    subst hxy
    have hx2' : x ∈ (W.path h₂).support := by rw [hcons]; exact List.mem_cons_of_mem _ hy2
    have hxw : x ≠ w.1 := fun heq => (List.nodup_cons.mp (hcons ▸ hnd2)).1 (heq ▸ hy2)
    by_cases hxc1 : x = c₁.1
    · exact W.path_internal h₂ x hx2' hxw (fun h => hc₁₂ (Subtype.ext (hxc1.symm.trans h)))
        (hxc1 ▸ c₁.2)
    · by_cases hxc2 : x = c₂.1
      · exact W.path_internal h₁.symm x hx1 hxc1 hxw (hxc2 ▸ c₂.2)
      · exact W.internal_disjoint h₁.symm h₂ (fun hs => by
            rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h₂.ne h; exact hc₁₂ h])
          x hx1 hxc1 hxw hx2' hxw hxc2
  let path' : ∀ ⦃x y : C'⦄, H'.Adj x y → G.Walk x.1 y.1 := fun x y h =>
    if hH : H.Adj (eqv x).1 (eqv y).1 then
      (W.path hH).copy (heqv x) (heqv y)
    else
      if hdir : (eqv x).1 = a ∧ (eqv y).1 = b then
        ((W.path hwa.symm).append (W.path hwb)).copy
          (by rw [← heqv x, hdir.1]) (by rw [← heqv y, hdir.2])
      else
        have hrev : (eqv x).1 = b ∧ (eqv y).1 = a := by
          rcases h with hH' | ⟨hs, _⟩
          · exact (hH hH').elim
          · rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (hdir ⟨h1, h2⟩).elim
            · exact ⟨h1, h2⟩
        ((W.path hwb.symm).append (W.path hwa)).copy
          (by rw [← heqv x, hrev.1]) (by rw [← heqv y, hrev.2])
  let a' : C' := eqv.symm ⟨a, ha_ne⟩
  let b' : C' := eqv.symm ⟨b, hb_ne⟩
  have ha'_eq : (eqv a').1 = a := by simp [a']
  have hb'_eq : (eqv b').1 = b := by simp [b']
  have hab' : H'.Adj a' b' := Or.inr ⟨by rw [ha'_eq, hb'_eq], by rw [ha'_eq, hb'_eq]; exact hab_ne⟩
  have hnot_ab' : ¬H.Adj (eqv a').1 (eqv b').1 := by rw [ha'_eq, hb'_eq]; exact hnot
  have hdir_of : ∀ {x y : C'}, H'.Adj x y → ¬H.Adj (eqv x).1 (eqv y).1 →
      ((eqv x).1 = a ∧ (eqv y).1 = b) ∨ ((eqv x).1 = b ∧ (eqv y).1 = a) := fun h hnotH => by
    rcases h with hH' | ⟨hs, _⟩
    · exact (hnotH hH').elim
    · exact Sym2.eq_iff.mp hs
  have hsym_inj : ∀ {x y u v : C'}, s((eqv x).1, (eqv y).1) = s((eqv u).1, (eqv v).1) →
      s(x, y) = s(u, v) := fun hval => by
    rcases Sym2.eq_iff.mp hval with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Sym2.eq_iff.mpr (.inl ⟨eqv.injective (Subtype.ext e1), eqv.injective (Subtype.ext e2)⟩)
    · exact Sym2.eq_iff.mpr (.inr ⟨eqv.injective (Subtype.ext e1), eqv.injective (Subtype.ext e2)⟩)
  have hmem_concat_eq : ∀ {x y : C'} (h : H'.Adj x y),
      ¬H.Adj (eqv x).1 (eqv y).1 →
      (∀ z, z ∈ (path' h).support ↔ z ∈ (W.path hwa.symm).support ∨ z ∈ (W.path hwb).support) ∧
      (∀ e, e ∈ (path' h).edges ↔ e ∈ (W.path hwa.symm).edges ∨ e ∈ (W.path hwb).edges) := by
    intro x y h hnotH
    dsimp only [path']; rw [dite_eq_right hnotH]
    rcases hdir_of h hnotH with hdir | hrev
    · rw [dite_eq_left hdir]
      exact ⟨fun z => by rw [Walk.support_copy, Walk.mem_support_append_iff],
        fun e => by rw [Walk.edges_copy, Walk.edges_append, List.mem_append]⟩
    · rw [dite_eq_right (fun hd => hab_ne (hd.1.symm.trans hrev.1))]
      exact ⟨fun z => by rw [Walk.support_copy, Walk.mem_support_append_iff, W.path_symm hwb,
          W.path_symm hwa, Walk.support_reverse, Walk.support_reverse, List.mem_reverse,
          List.mem_reverse, or_comm],
        fun e => by rw [Walk.edges_copy, Walk.edges_append, List.mem_append, W.path_symm hwb,
          W.path_symm hwa, Walk.edges_reverse, Walk.edges_reverse, List.mem_reverse,
          List.mem_reverse, or_comm]⟩
  refine ⟨path', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; dsimp only [path']
    split_ifs with hH hdir
    · simpa using W.path_isPath hH
    · simpa using hconcat_isPath hwa hwb hab_ne
    · simpa using hconcat_isPath hwb hwa hab_ne.symm
  · intro x y h; dsimp only [path']
    by_cases hH : H.Adj (eqv x).1 (eqv y).1
    · rw [dite_eq_left hH.symm, dite_eq_left hH, walk_reverse_copy, W.path_symm hH]
    · have hHs : ¬H.Adj (eqv y).1 (eqv x).1 := fun hs => hH hs.symm
      rw [dite_eq_right hHs, dite_eq_right hH]
      rcases hdir_of h hH with hdir | hrev
      · rw [dite_eq_right (fun hd => hab_ne (hdir.1.symm.trans hd.2)), dite_eq_left hdir,
          walk_reverse_copy, Walk.reverse_append, W.path_symm hwa, W.path_symm hwb,
          Walk.reverse_reverse]
      · rw [dite_eq_left ⟨hrev.2, hrev.1⟩,
          dite_eq_right (fun hd => hab_ne (hd.1.symm.trans hrev.1)),
          walk_reverse_copy, Walk.reverse_append, W.path_symm hwb, W.path_symm hwa,
          Walk.reverse_reverse]
  · intro x y h z hz hzx hzy hzC'
    have hzC := ((hC' z).mp hzC').1; have hzw := ((hC' z).mp hzC').2
    by_cases hH : H.Adj (eqv x).1 (eqv y).1
    · dsimp only [path'] at hz; rw [dite_eq_left hH, Walk.support_copy] at hz
      exact W.path_internal hH z hz (heqv x ▸ hzx) (heqv y ▸ hzy) hzC
    · have hza : z ≠ a.1 := by
        rcases hdir_of h hH with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rwa [← h1, heqv x]; rwa [← h2, heqv y]]
      have hzb : z ≠ b.1 := by
        rcases hdir_of h hH with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rwa [← h2, heqv y]; rwa [← h1, heqv x]]
      rcases ((hmem_concat_eq h hH).1 z).mp hz with hz1 | hz2
      · exact W.path_internal hwa.symm z hz1 hza hzw hzC
      · exact W.path_internal hwb z hz2 hzw hzb hzC
  · intro x y u v h₁ h₂ hne z hz₁ hzx hzy hz₂ hzu hzv
    by_cases hzw : z = w.1
    · subst hzw
      have hnot1 : ¬H.Adj (eqv x).1 (eqv y).1 := fun hH1 =>
        W.path_internal hH1 w.1
          (by dsimp [path'] at hz₁; rwa [dite_eq_left hH1, Walk.support_copy] at hz₁)
          (heqv x ▸ hzx) (heqv y ▸ hzy) w.2
      have hnot2 : ¬H.Adj (eqv u).1 (eqv v).1 := fun hH2 =>
        W.path_internal hH2 w.1
          (by dsimp [path'] at hz₂; rwa [dite_eq_left hH2, Walk.support_copy] at hz₂)
          (heqv u ▸ hzu) (heqv v ▸ hzv) w.2
      exact hne (hsym_inj ((h₁.resolve_left hnot1).1.trans (h₂.resolve_left hnot2).1.symm))
    · have hmem_orig : ∀ {p q : C'} (hpq : H'.Adj p q),
          z ∈ (path' hpq).support → z ≠ p.1 → z ≠ q.1 →
          ∃ (c d : C) (hcd : H.Adj c d), z ∈ (W.path hcd).support ∧ z ≠ c.1 ∧ z ≠ d.1 ∧
            (H.Adj (eqv p).1 (eqv q).1 ∧ s(c, d) = s((eqv p).1, (eqv q).1) ∨
             ¬H.Adj (eqv p).1 (eqv q).1 ∧ (s(c, d) = s(a, w) ∨ s(c, d) = s(w, b))) := by
        intro p q hpq hz hzp hzq
        by_cases hH : H.Adj (eqv p).1 (eqv q).1
        · dsimp only [path'] at hz; rw [dite_eq_left hH, Walk.support_copy] at hz
          exact ⟨(eqv p).1, (eqv q).1, hH, hz, heqv p ▸ hzp, heqv q ▸ hzq, Or.inl ⟨hH, rfl⟩⟩
        · have hza : z ≠ a.1 := by
            rcases hdir_of hpq hH with ⟨h, _⟩ | ⟨_, h⟩ <;> [rwa [← h, heqv p]; rwa [← h, heqv q]]
          have hzb : z ≠ b.1 := by
            rcases hdir_of hpq hH with ⟨_, h⟩ | ⟨h, _⟩ <;> [rwa [← h, heqv q]; rwa [← h, heqv p]]
          rcases ((hmem_concat_eq hpq hH).1 z).mp hz with hz1 | hz2
          · exact ⟨a, w, hwa.symm, hz1, hza, hzw, Or.inr ⟨hH, Or.inl rfl⟩⟩
          · exact ⟨w, b, hwb, hz2, hzw, hzb, Or.inr ⟨hH, Or.inr rfl⟩⟩
      obtain ⟨c₁, d₁, hc₁, hz₁', hzc₁, hzd₁, htag₁⟩ := hmem_orig h₁ hz₁ hzx hzy
      obtain ⟨c₂, d₂, hc₂, hz₂', hzc₂, hzd₂, htag₂⟩ := hmem_orig h₂ hz₂ hzu hzv
      have hseq : s(c₁, d₁) = s(c₂, d₂) := by
        by_contra hsc; exact W.internal_disjoint hc₁ hc₂ hsc z hz₁' hzc₁ hzd₁ hz₂' hzc₂ hzd₂
      rcases htag₁ with ⟨_, hs1⟩ | ⟨hnot1, hs1⟩ <;> rcases htag₂ with ⟨_, hs2⟩ | ⟨hnot2, hs2⟩
      · exact hne (hsym_inj (hs1.symm.trans (hseq.trans hs2)))
      · have hw_in : w ∈ s((eqv x).1, (eqv y).1) := by
          rw [← hs1, hseq]; rcases hs2 with hs2 | hs2 <;> rw [hs2] <;> simp
        rcases Sym2.mem_iff.mp hw_in with hw1 | hw2
        · exact (eqv x).2 hw1.symm
        · exact (eqv y).2 hw2.symm
      · have hw_in : w ∈ s((eqv u).1, (eqv v).1) := by
          rw [← hs2, ← hseq]; rcases hs1 with hs1 | hs1 <;> rw [hs1] <;> simp
        rcases Sym2.mem_iff.mp hw_in with hw1 | hw2
        · exact (eqv u).2 hw1.symm
        · exact (eqv v).2 hw2.symm
      · exact hne (hsym_inj ((h₁.resolve_left hnot1).1.trans (h₂.resolve_left hnot2).1.symm))
  · intro z hzC'
    by_cases hzw : z = w.1
    · exact hzw ▸ ⟨a', b', hab', ((hmem_concat_eq hab' hnot_ab').1 w.1).mpr
        (Or.inl (Walk.end_mem_support _))⟩
    · obtain ⟨c, d, hcd, hzc⟩ := W.mem_of_notMem z (fun h => hzC' ((hC' z).mpr ⟨h, hzw⟩))
      by_cases hcw : c = w
      · subst hcw; rcases hdeg d hcd with rfl | rfl
        · exact ⟨a', b', hab', ((hmem_concat_eq hab' hnot_ab').1 z).mpr (Or.inl
            (by rw [W.path_symm hwa, Walk.support_reverse, List.mem_reverse]; exact hzc))⟩
        · exact ⟨a', b', hab', ((hmem_concat_eq hab' hnot_ab').1 z).mpr (Or.inr hzc)⟩
      · by_cases hdw : d = w
        · subst hdw; rcases hdeg c hcd.symm with rfl | rfl
          · exact ⟨a', b', hab', ((hmem_concat_eq hab' hnot_ab').1 z).mpr (Or.inl hzc)⟩
          · exact ⟨a', b', hab', ((hmem_concat_eq hab' hnot_ab').1 z).mpr (Or.inr
              (by rw [W.path_symm hwb, Walk.support_reverse, List.mem_reverse] at hzc; exact hzc))⟩
        · let c' : C' := eqv.symm ⟨c, hcw⟩; let d' : C' := eqv.symm ⟨d, hdw⟩
          have hc' : (eqv c').1 = c := by simp [c']
          have hd' : (eqv d').1 = d := by simp [d']
          have hHcd : H.Adj (eqv c').1 (eqv d').1 := by rwa [hc', hd']
          refine ⟨c', d', Or.inl hHcd, ?_⟩
          dsimp only [path']; rw [dite_eq_left hHcd, Walk.support_copy]
          have : (W.path hHcd).support = (W.path hcd).support := by
            generalize hHcd = h'; revert h'; rw [hc', hd']; intro _; rfl
          rwa [this]
  · intro u v; rw [W.adj_iff]; constructor
    · rintro ⟨c, d, hcd, hedge⟩
      by_cases hcw : c = w
      · subst hcw; rcases hdeg d hcd with rfl | rfl
        · exact ⟨a', b', hab', ((hmem_concat_eq hab' hnot_ab').2 s(u, v)).mpr (Or.inl
            (by rw [W.path_symm hwa, Walk.edges_reverse, List.mem_reverse]; exact hedge))⟩
        · exact ⟨a', b', hab', ((hmem_concat_eq hab' hnot_ab').2 s(u, v)).mpr (Or.inr hedge)⟩
      · by_cases hdw : d = w
        · subst hdw; rcases hdeg c hcd.symm with rfl | rfl
          · exact ⟨a', b', hab', ((hmem_concat_eq hab' hnot_ab').2 s(u, v)).mpr (Or.inl hedge)⟩
          · exact ⟨a', b', hab', ((hmem_concat_eq hab' hnot_ab').2 s(u, v)).mpr (Or.inr
              (by rw [W.path_symm hwb, Walk.edges_reverse, List.mem_reverse] at hedge
                  exact hedge))⟩
        · let c' : C' := eqv.symm ⟨c, hcw⟩; let d' : C' := eqv.symm ⟨d, hdw⟩
          have hc' : (eqv c').1 = c := by simp [c']
          have hd' : (eqv d').1 = d := by simp [d']
          have hHcd : H.Adj (eqv c').1 (eqv d').1 := by rwa [hc', hd']
          refine ⟨c', d', Or.inl hHcd, ?_⟩
          dsimp only [path']; rw [dite_eq_left hHcd, Walk.edges_copy]
          have : (W.path hHcd).edges = (W.path hcd).edges := by
            generalize hHcd = h'; revert h'; rw [hc', hd']; intro _; rfl
          rwa [this]
    · rintro ⟨x, y, hxy, hedge⟩
      by_cases hH : H.Adj (eqv x).1 (eqv y).1
      · dsimp only [path'] at hedge; rw [dite_eq_left hH, Walk.edges_copy] at hedge
        exact ⟨(eqv x).1, (eqv y).1, hH, hedge⟩
      · rcases ((hmem_concat_eq hxy hH).2 s(u, v)).mp hedge with he1 | he2
        · exact ⟨a, w, hwa.symm, he1⟩
        · exact ⟨w, b, hwb, he2⟩

end Suppression

/-! ### 3. Kleitman–West Dead-Leaf Subtree Bound (`|V| < 4 * maxLeafNum`) -/

section DeadLeafBound

variable {W : Type*}

private structure IsSubtreeOn (H : _root_.SimpleGraph W) (U : Finset W)
    (T : _root_.SimpleGraph W) : Prop where
  le_graph : T ≤ H
  adj_mem : ∀ ⦃x y : W⦄, T.Adj x y → x ∈ U ∧ y ∈ U
  two_le_card : 2 ≤ U.card
  acyclic : T.IsAcyclic
  reachable : ∀ ⦃x y : W⦄, x ∈ U → y ∈ U → T.Reachable x y

private noncomputable def cLeaves [Fintype W] (T : _root_.SimpleGraph W) : Finset W :=
  @leaves W T _ (Classical.decRel _)

private noncomputable def aliveLeaves [Fintype W] (H : _root_.SimpleGraph W) (U : Finset W)
    (T : _root_.SimpleGraph W) : Finset W :=
  @Finset.filter W (fun x => ∃ y : W, y ∉ U ∧ H.Adj x y) (Classical.decPred _) (cLeaves T)

private lemma mem_aliveLeaves_iff [Fintype W] {H T : _root_.SimpleGraph W} {U : Finset W}
    {z : W} : z ∈ aliveLeaves H U T ↔ z ∈ cLeaves T ∧ ∃ y : W, y ∉ U ∧ H.Adj z y := by
  unfold aliveLeaves; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

private lemma card_aliveLeaves_le [Fintype W] (H T : _root_.SimpleGraph W) (U : Finset W) :
    (aliveLeaves H U T).card ≤ (cLeaves T).card := by
  unfold aliveLeaves; exact @Finset.card_filter_le _ (cLeaves T) _ (Classical.decPred _)

private lemma cLeaves_subset_of_isSubtreeOn [Fintype W] {H T : _root_.SimpleGraph W}
    {U : Finset W} (h : IsSubtreeOn H U T) : cLeaves T ⊆ U := by
  classical
  intro z hz
  by_contra hnot
  have hdeg0 : T.degree z = 0 := by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun w hw => hnot (h.adj_mem ((mem_neighborFinset T z w).mp hw)).1
  have hdeg1 : T.degree z = 1 := by
    rw [← mem_leaves_iff]; convert hz using 1; unfold cLeaves; congr 1
  omega

private lemma isSubtreeOn_sup_edge [DecidableEq W] {H T : _root_.SimpleGraph W}
    {U : Finset W} (h : IsSubtreeOn H U T) {a b : W} (ha : a ∈ U) (hb : b ∉ U) (hab : H.Adj a b) :
    IsSubtreeOn H (insert b U) (T ⊔ edge a b) := by
  have hne : a ≠ b := fun heq => hb (heq ▸ ha)
  have hnotR : ¬T.Reachable a b := by
    suffices ∀ x ∈ U, ∀ y ∉ U, ¬T.Reachable x y from this a ha b hb
    intro x hx y hy ⟨p⟩
    induction p with | nil => exact hy hx | cons hxy _ ih => exact ih (h.adj_mem hxy).2 hy
  have hadj_ab : (T ⊔ edge a b).Adj a b := Or.inr ((edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  refine ⟨sup_le h.le_graph ?_, ?_, ?_, h.acyclic.sup_edge_of_not_reachable hnotR, ?_⟩
  · intro x y hxy
    rcases ((edge_adj a b x y).mp hxy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  · intro x y hxy
    rcases hxy with hT | hedge
    · exact ⟨Finset.mem_insert_of_mem (h.adj_mem hT).1, Finset.mem_insert_of_mem (h.adj_mem hT).2⟩
    · rcases ((edge_adj a b x y).mp hedge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha]
  · rw [Finset.card_insert_of_notMem hb]; have := h.two_le_card; omega
  · have hr_a : ∀ z ∈ insert b U, (T ⊔ edge a b).Reachable a z := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hzU
      · exact hadj_ab.reachable
      · exact (h.reachable ha hzU).mono le_sup_left
    exact fun x y hx hy => (hr_a x hx).symm.trans (hr_a y hy)

private lemma cLeaves_sup_edge_eq [Fintype W] [DecidableEq W] {H T : _root_.SimpleGraph W}
    {U : Finset W} (h : IsSubtreeOn H U T) {a b : W} (ha : a ∈ U) (hb : b ∉ U) :
    cLeaves (T ⊔ edge a b) = insert b ((cLeaves T).erase a) := by
  classical
  have hne : a ≠ b := fun heq => hb (heq ▸ ha)
  have hd1 : 1 ≤ T.degree a := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem ha]; have := h.two_le_card; omega : 0 < (U.erase a).card)
    obtain ⟨p⟩ := h.reachable ha (Finset.mem_of_mem_erase hv)
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨p.snd, (mem_neighborFinset T a p.snd).mpr
      (p.adj_snd (Walk.not_nil_of_ne (Finset.mem_erase.mp hv).1.symm))⟩
  have hl1 : cLeaves (T ⊔ edge a b) = (T ⊔ edge a b).leaves := by unfold cLeaves; congr 1
  have hl2 : cLeaves T = T.leaves := by unfold cLeaves; congr 1
  rw [hl1, hl2]
  ext z; simp only [mem_leaves_iff, Finset.mem_insert, Finset.mem_erase]
  by_cases hzb : z = b
  · subst hzb; simp only [true_or, iff_true, ← card_neighborFinset_eq_degree]
    have hset : (T ⊔ edge a z).neighborFinset z = {a} := by
      ext w; rw [mem_neighborFinset, sup_adj, edge_adj, Finset.mem_singleton]
      refine ⟨fun hw => ?_, fun hwa => Or.inr ⟨Or.inr ⟨rfl, hwa⟩, hwa ▸ hne.symm⟩⟩
      rcases hw with hT | ⟨⟨hba, -⟩ | ⟨-, haw⟩, -⟩
      · exact (hb (h.adj_mem hT).1).elim
      · exact (hne hba.symm).elim
      · exact haw
    rw [hset, Finset.card_singleton]
  · by_cases hza : z = a
    · subst hza; simp only [hzb, ne_eq, not_true_eq_false, false_and, or_self, iff_false]
      have hset : (T ⊔ edge z b).neighborFinset z = insert b (T.neighborFinset z) := by
        ext w; rw [mem_neighborFinset, sup_adj, edge_adj, Finset.mem_insert, mem_neighborFinset]
        refine ⟨fun hw => ?_, fun hw => ?_⟩
        · rcases hw with hT | ⟨⟨-, hwb⟩ | ⟨hab', -⟩, -⟩
          · exact Or.inr hT
          · exact Or.inl hwb
          · exact (hne hab').elim
        · rcases hw with rfl | hT <;> [exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩; exact Or.inl hT]
      have hb_not : b ∉ T.neighborFinset z := fun hm =>
        hb (h.adj_mem ((mem_neighborFinset T z b).mp hm)).2
      rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hb_not,
        card_neighborFinset_eq_degree]; omega
    · have hset : (T ⊔ edge a b).neighborFinset z = T.neighborFinset z := by
        ext w; simp only [mem_neighborFinset, sup_adj, edge_adj, or_iff_left_iff_imp]
        rintro ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩ <;> [exact (hza rfl).elim; exact (hzb rfl).elim]
      simp [← card_neighborFinset_eq_degree, hset, hzb, hza]

private lemma le_maxLeafNum_of_isSubtreeOn [Fintype W] {H : _root_.SimpleGraph W}
    (hConn : H.Connected) {U : Finset W} {T : _root_.SimpleGraph W} (hST : IsSubtreeOn H U T) :
    (cLeaves T).card ≤ maxLeafNum H := by
  classical
  suffices ∀ (k : ℕ) (U' : Finset W) (T' : _root_.SimpleGraph W),
      IsSubtreeOn H U' T' → Fintype.card W - U'.card = k → (cLeaves T').card ≤ maxLeafNum H from
    this (Fintype.card W - U.card) U T hST rfl
  intro k; induction k with
  | zero =>
    intro U' T' hST' hsub
    have huniv : U' = Finset.univ := Finset.eq_univ_of_card U'
      (le_antisymm (Finset.card_le_univ U') (Nat.le_of_sub_eq_zero hsub))
    have : Nonempty W := hConn.nonempty
    have hle := le_maxLeafNum_of_le_of_isTree hST'.le_graph
      ⟨⟨fun x y => hST'.reachable (by simp [huniv]) (by simp [huniv])⟩, hST'.acyclic⟩
    convert hle using 1; exact congrArg Finset.card (by unfold cLeaves; congr 1)
  | succ m ih =>
    intro U' T' hST' hsub
    obtain ⟨z, -, hzU⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Finset.card_univ]; omega : U'.card < (Finset.univ : Finset W).card)
    obtain ⟨u₀, hu₀⟩ : U'.Nonempty := Finset.card_pos.mp (by have := hST'.two_le_card; omega)
    obtain ⟨d, -, hd1, hd2⟩ := (hConn u₀ z).some.exists_boundary_dart (U' : Set W) hu₀ hzU
    have hm' : Fintype.card W - (insert d.snd U').card = m := by
      rw [Finset.card_insert_of_notMem hd2]; omega
    have hle := ih (insert d.snd U') (T' ⊔ edge d.fst d.snd)
      (isSubtreeOn_sup_edge hST' hd1 hd2 d.adj) hm'
    have hl := cLeaves_sup_edge_eq hST' hd1 hd2
    have hnd_not : d.snd ∉ (cLeaves T').erase d.fst := fun hm =>
      hd2 (cLeaves_subset_of_isSubtreeOn hST' (Finset.mem_of_mem_erase hm))
    rw [hl, Finset.card_insert_of_notMem hnd_not] at hle
    by_cases hleaf : d.fst ∈ cLeaves T'
    · rw [Finset.card_erase_add_one hleaf] at hle; exact hle
    · rw [Finset.erase_eq_of_notMem hleaf] at hle; omega

/-- **Kleitman–West Triangle-Protected Order Bound**: every finite connected simple graph `H` on
at least `2` vertices in which every degree-`2` vertex lies in a triangle satisfies
`Fintype.card W < 4 * H.maxLeafNum`. -/
theorem card_lt_four_mul_maxLeafNum_of_deg_two_triangle [Fintype W] {H : _root_.SimpleGraph W}
    [DecidableRel H.Adj] (hConn : H.Connected) (hcard : 2 ≤ Fintype.card W)
    (hTri : ∀ w : W, H.degree w = 2 → ∀ a b : W, H.Adj w a → H.Adj w b → a ≠ b → H.Adj a b) :
    Fintype.card W < 4 * maxLeafNum H := by
  classical
  -- Case 1: max degree ≤ 2.
  by_cases hMax2 : ∀ v : W, H.degree v ≤ 2
  · have hmln : 2 ≤ maxLeafNum H := two_le_maxLeafNum_of_connected hConn hcard
    suffices hle3 : Fintype.card W ≤ 3 by omega
    by_contra hgt3; push Not at hgt3
    -- Since `|W| ≥ 4`, `H` connected, and max degree ≤ 2, some vertex has degree 2 and its
    -- two neighbors form a triangle, which would form a connected component of size 3 < |W|!
    have hdeg2_exists : ∃ w : W, H.degree w = 2 := by
      by_contra hall; push Not at hall
      have hdeg1 : ∀ v : W, H.degree v ≤ 1 := fun v => by have := hMax2 v; have := hall v; omega
      obtain ⟨u⟩ := hConn.nonempty
      have hsub : ∀ v : W, v ∈ insert u (H.neighborFinset u) := fun v => by
        obtain ⟨p0⟩ := hConn u v
        let p := p0.toPath
        have hp := p.2
        cases hpw : p.1 with
        | nil => exact Finset.mem_insert_self u _
        | @cons _ x _ hux q =>
          cases q with
          | nil => exact Finset.mem_insert_of_mem ((mem_neighborFinset H u v).mpr hux)
          | @cons _ y _ hxy q' =>
            have hne : u ≠ y := fun heq => by
              rw [hpw] at hp
              have hnd := hp.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              exact hnd.1 (Or.inr (heq ▸ Walk.start_mem_support q'))
            have hx2 : 2 ≤ H.degree x := by
              rw [← card_neighborFinset_eq_degree]
              have hpair : ({u, y} : Finset W) ⊆ H.neighborFinset x := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> [exact hux.symm; exact hxy]
              calc 2 = ({u, y} : Finset W).card := (Finset.card_pair hne).symm
                _ ≤ (H.neighborFinset x).card := Finset.card_le_card hpair
            have := hdeg1 x; omega
      have hcard_le : Fintype.card W ≤ (insert u (H.neighborFinset u)).card := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (fun v _ => hsub v)
      have := Finset.card_insert_le u (H.neighborFinset u)
      have := hdeg1 u; rw [← card_neighborFinset_eq_degree] at this; omega
    obtain ⟨w, hw⟩ := hdeg2_exists
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
      (by rw [card_neighborFinset_eq_degree, hw]; decide : 1 < (H.neighborFinset w).card)
    have hwa : H.Adj w a := (mem_neighborFinset H w a).mp ha
    have hwb : H.Adj w b := (mem_neighborFinset H w b).mp hb
    have hab_adj : H.Adj a b := hTri w hw a b hwa hwb hab
    have hclosed : ∀ x ∈ ({w, a, b} : Finset W), ∀ y, H.Adj x y → y ∈ ({w, a, b} : Finset W) := by
      intro x hx y hxy
      have htwo : ∀ p q : W, p ≠ q → H.Adj x p → H.Adj x q →
          H.neighborFinset x = {p, q} := fun p q hpq hxp hxq =>
        (Finset.eq_of_subset_of_card_le
          (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hpq, card_neighborFinset_eq_degree]; exact hMax2 x)).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have hm : y ∈ ({a, b} : Finset W) :=
          htwo a b hab hwa hwb ▸ (mem_neighborFinset H x y).mpr hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
      · have hm : y ∈ ({w, b} : Finset W) :=
          htwo w b hwb.ne hwa.symm hab_adj ▸ (mem_neighborFinset H x y).mpr hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
      · have hm : y ∈ ({w, a} : Finset W) :=
          htwo w a hwa.ne hwb.symm hab_adj.symm ▸ (mem_neighborFinset H x y).mpr hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    have hall_mem : ∀ z : W, z ∈ ({w, a, b} : Finset W) := fun z => by
      obtain ⟨p⟩ := hConn w z
      have {x y : W} (q : H.Walk x y) :
          x ∈ ({w, a, b} : Finset W) → y ∈ ({w, a, b} : Finset W) := by
        intro hx; induction q with
        | nil => exact hx
        | cons hxy _ ih => exact ih (hclosed _ hx _ hxy)
      exact this p (by simp)
    have hcard_le : Fintype.card W ≤ ({w, a, b} : Finset W).card := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (fun z _ => hall_mem z)
    have h3 : ({w, a, b} : Finset W).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    omega
  · push Not at hMax2
    obtain ⟨r, hr⟩ := hMax2
    let U₀ : Finset W := insert r (H.neighborFinset r)
    let T₀ : _root_.SimpleGraph W :=
      { Adj := fun x y => (x = r ∧ H.Adj r y) ∨ (y = r ∧ H.Adj r x)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun x h => h.elim (fun h1 => H.loopless.irrefl r (h1.1 ▸ h1.2))
          (fun h2 => H.loopless.irrefl r (h2.1 ▸ h2.2))⟩ }
    have hST₀ : IsSubtreeOn H U₀ T₀ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x y h; rcases h with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ <;> [exact h1; exact h2.symm]
      · intro x y h
        rcases h with ⟨hxr, h1⟩ | ⟨hyr, h2⟩
        · subst hxr; exact ⟨Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem ((mem_neighborFinset H x y).mpr h1)⟩
        · subst hyr; exact ⟨Finset.mem_insert_of_mem ((mem_neighborFinset H y x).mpr h2),
            Finset.mem_insert_self _ _⟩
      · rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]),
          card_neighborFinset_eq_degree]
        omega
      · rw [isAcyclic_iff_forall_not_isCycle]
        intro v c hc
        have hlen := hc.three_le_length
        cases c with
        | nil => simp at hlen
        | @cons _ x _ hvx q =>
          cases q with
          | nil => simp at hlen
          | @cons _ y _ hxy q' =>
            cases q' with
            | nil => simp at hlen
            | @cons _ z _ hyz q'' =>
              have hnd := hc.support_nodup
              simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnd
              rcases hvx with ⟨hvr, h1⟩ | ⟨hxr, _⟩
              · rcases hxy with ⟨hxr', _⟩ | ⟨hyr, _⟩
                · exact (H.loopless.irrefl r (hxr' ▸ h1)).elim
                · cases q'' with
                  | nil =>
                    rcases hyz with ⟨_, h1'⟩ | ⟨_, h2'⟩
                    · exact (H.loopless.irrefl r (hvr ▸ h1')).elim
                    · exact (H.loopless.irrefl r (hyr ▸ h2')).elim
                  | @cons _ t _ _ q''' =>
                    have hvm : v ∈ (z :: (Walk.cons ‹_› q''').support.tail) := by
                      rw [← walk_support_cons_tail]; exact Walk.end_mem_support _
                    exact hnd.2.1 (by simpa [hvr.trans hyr.symm] using hvm)
              · rcases hxy with ⟨_, hxy'⟩ | ⟨hyr, hxy'⟩
                · rcases hyz with ⟨hyr', _⟩ | ⟨hzr, _⟩
                  · exact (H.loopless.irrefl r (hyr' ▸ hxy')).elim
                  · have hnd' := hc.support_nodup
                    simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd'
                    exact hnd'.1 (List.mem_cons_of_mem y
                      ((hxr.trans hzr.symm) ▸ Walk.start_mem_support q''))
                · exact (H.loopless.irrefl r (hxr ▸ hxy')).elim
      · have hreach_r : ∀ z ∈ U₀, T₀.Reachable r z := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hzr
          · exact Reachable.rfl
          · exact Adj.reachable (Or.inl ⟨rfl, (mem_neighborFinset H r z).mp hzr⟩)
        exact fun x y hx hy => (hreach_r x hx).symm.trans (hreach_r y hy)
    have hL₀ : cLeaves T₀ = H.neighborFinset r := by
      have hl : cLeaves T₀ = T₀.leaves := by unfold cLeaves; congr 1
      rw [hl]; ext z; simp only [mem_leaves_iff, mem_neighborFinset]
      by_cases hzr : z = r
      · subst hzr
        have hnf : T₀.neighborFinset z = H.neighborFinset z := by
          ext w; simp only [mem_neighborFinset, T₀]
          exact ⟨fun h => h.elim (·.2) (fun h2 => (H.loopless.irrefl z (h2.1 ▸ h2.2)).elim),
            fun h => Or.inl ⟨trivial, h⟩⟩
        rw [← card_neighborFinset_eq_degree, hnf, card_neighborFinset_eq_degree]
        exact ⟨fun h => by omega, fun h => (H.loopless.irrefl z h).elim⟩
      · constructor
        · intro h
          have hpos : 0 < (T₀.neighborFinset z).card := by rw [card_neighborFinset_eq_degree]; omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          rcases (mem_neighborFinset T₀ z w).mp hw with ⟨hz, _⟩ | ⟨_, hrz⟩
          · exact (hzr hz).elim
          · exact hrz
        · intro hrz
          have hnf : T₀.neighborFinset z = {r} := by
            ext w; rw [mem_neighborFinset, Finset.mem_singleton]
            refine ⟨fun h => h.elim (fun h1 => (hzr h1.1).elim) (fun h2 => h2.1),
              fun h => Or.inr ⟨h, hrz⟩⟩
          rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
    have hInv₀ : U₀.card + (aliveLeaves H U₀ T₀).card + 5 ≤ 4 * (cLeaves T₀).card := by
      have hU₀ : U₀.card = H.degree r + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]),
          card_neighborFinset_eq_degree]
      have hL₀_card : (cLeaves T₀).card = H.degree r := by
        rw [hL₀, card_neighborFinset_eq_degree]
      have hA₀_le : (aliveLeaves H U₀ T₀).card ≤ (cLeaves T₀).card :=
        card_aliveLeaves_le H T₀ U₀
      omega
    -- Strong induction on `Fintype.card W - U.card` applying Rules 1, 2, 3, 4!
    suffices ∀ (k : ℕ) (U : Finset W) (T : _root_.SimpleGraph W),
        IsSubtreeOn H U T → U.card + (aliveLeaves H U T).card + 5 ≤ 4 * (cLeaves T).card →
        Fintype.card W - U.card = k → Fintype.card W < 4 * maxLeafNum H from
      this (Fintype.card W - U₀.card) U₀ T₀ hST₀ hInv₀ rfl
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro U T hST hInv hk
      -- Helper: adding an edge `a - b` (`a ∈ U, b ∉ U`) yields `aliveLeaves` bound.
      have hAlive_step : ∀ {U₁ : Finset W} {T₁ : _root_.SimpleGraph W} {a b : W},
          IsSubtreeOn H U₁ T₁ → a ∈ U₁ → b ∉ U₁ →
          (aliveLeaves H (insert b U₁) (T₁ ⊔ edge a b)).card ≤
            (if a ∈ aliveLeaves H U₁ T₁ then (aliveLeaves H U₁ T₁).card else
              (aliveLeaves H U₁ T₁).card + 1) := by
        intro U₁ T₁ a b hST₁ ha hb
        have hsub : aliveLeaves H (insert b U₁) (T₁ ⊔ edge a b) ⊆
            insert b ((aliveLeaves H U₁ T₁).erase a) := by
          intro z hz
          obtain ⟨hzL, y, hy, hzy⟩ := mem_aliveLeaves_iff.mp hz
          rw [cLeaves_sup_edge_eq hST₁ ha hb] at hzL
          rcases Finset.mem_insert.mp hzL with rfl | hz'
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hz').1, mem_aliveLeaves_iff.mpr
                ⟨(Finset.mem_erase.mp hz').2, y, fun h => hy (Finset.mem_insert_of_mem h), hzy⟩⟩)
        have hle1 := Finset.card_le_card hsub
        have hle2 := Finset.card_insert_le b ((aliveLeaves H U₁ T₁).erase a)
        by_cases haA : a ∈ aliveLeaves H U₁ T₁
        · rw [ite_eq_left haA]; rw [Finset.card_erase_of_mem haA] at hle2
          have hpos : 1 ≤ (aliveLeaves H U₁ T₁).card := Finset.card_pos.mpr ⟨a, haA⟩
          omega
        · rw [ite_eq_right haA]; rw [Finset.erase_eq_of_notMem haA] at hle1 hle2; omega
      have hL_step : ∀ {U₁ : Finset W} {T₁ : _root_.SimpleGraph W} {p q : W},
          IsSubtreeOn H U₁ T₁ → p ∈ U₁ → q ∉ U₁ →
          (cLeaves (T₁ ⊔ edge p q)).card =
            if p ∈ cLeaves T₁ then (cLeaves T₁).card else (cLeaves T₁).card + 1 := by
        intro U₁ T₁ p q hST₁ hp hq
        rw [cLeaves_sup_edge_eq hST₁ hp hq,
          Finset.card_insert_of_notMem (fun hm => hq (cLeaves_subset_of_isSubtreeOn hST₁
            (Finset.mem_of_mem_erase hm)))]
        by_cases hpl : p ∈ cLeaves T₁
        · rw [ite_eq_left hpl, Finset.card_erase_add_one hpl]
        · rw [ite_eq_right hpl, Finset.erase_eq_of_notMem hpl]
      by_cases hRule1 : ∃ u ∈ U, u ∉ cLeaves T ∧ ∃ y : W, y ∉ U ∧ H.Adj u y
      · obtain ⟨u, huU, hunl, y, hyU, huy⟩ := hRule1
        have hL' : (cLeaves (T ⊔ edge u y)).card = (cLeaves T).card + 1 := by
          rw [hL_step hST huU hyU, ite_eq_right hunl]
        have hA' := hAlive_step hST huU hyU
        have hU' : (insert y U).card = U.card + 1 := Finset.card_insert_of_notMem hyU
        have hle_univ := Finset.card_le_univ (insert y U)
        refine ih _ (by omega) _ _ (isSubtreeOn_sup_edge hST huU hyU huy) ?_ rfl
        split_ifs at hA' <;> omega
      by_cases hRule2 : ∃ x ∈ cLeaves T, ∃ y₁ y₂ : W, y₁ ∉ U ∧ y₂ ∉ U ∧ y₁ ≠ y₂ ∧
          H.Adj x y₁ ∧ H.Adj x y₂
      · obtain ⟨x, hxL, y₁, y₂, hy₁, hy₂, hy₁₂, hxy₁, hxy₂⟩ := hRule2
        have hxU := cLeaves_subset_of_isSubtreeOn hST hxL
        have hxA : x ∈ aliveLeaves H U T := mem_aliveLeaves_iff.mpr ⟨hxL, y₁, hy₁, hxy₁⟩
        have hST₁ := isSubtreeOn_sup_edge hST hxU hy₁ hxy₁
        have hy₂' : y₂ ∉ insert y₁ U := by simp [hy₂, hy₁₂.symm]
        have hxU₁ : x ∈ insert y₁ U := Finset.mem_insert_of_mem hxU
        have hxnl₁ : x ∉ cLeaves (T ⊔ edge x y₁) := by
          rw [cLeaves_sup_edge_eq hST hxU hy₁]; simp [hxy₁.ne]
        have hL₂ : (cLeaves ((T ⊔ edge x y₁) ⊔ edge x y₂)).card = (cLeaves T).card + 1 := by
          rw [hL_step hST₁ hxU₁ hy₂', ite_eq_right hxnl₁, hL_step hST hxU hy₁, ite_eq_left hxL]
        have hA₁ := hAlive_step hST hxU hy₁; rw [ite_eq_left hxA] at hA₁
        have hA₂ := hAlive_step hST₁ hxU₁ hy₂'
        have hU₂ : (insert y₂ (insert y₁ U)).card = U.card + 2 := by
          rw [Finset.card_insert_of_notMem hy₂', Finset.card_insert_of_notMem hy₁]
        have hle_univ := Finset.card_le_univ (insert y₂ (insert y₁ U))
        refine ih _ (by omega) _ _ (isSubtreeOn_sup_edge hST₁ hxU₁ hy₂' hxy₂) ?_ rfl
        split_ifs at hA₂ <;> omega
      by_cases hRule3 : ∃ x ∈ cLeaves T, ∃ y : W, y ∉ U ∧ H.Adj x y ∧
          ∃ z₁ z₂ : W, z₁ ∉ U ∧ z₂ ∉ U ∧ z₁ ≠ z₂ ∧ z₁ ≠ y ∧ z₂ ≠ y ∧ H.Adj y z₁ ∧ H.Adj y z₂
      · obtain ⟨x, hxL, y, hy, hxy, z₁, z₂, hz₁, hz₂, hz₁₂, hz₁y, hz₂y, hyz₁, hyz₂⟩ := hRule3
        have hxU := cLeaves_subset_of_isSubtreeOn hST hxL
        have hxA : x ∈ aliveLeaves H U T := mem_aliveLeaves_iff.mpr ⟨hxL, y, hy, hxy⟩
        have hST₁ := isSubtreeOn_sup_edge hST hxU hy hxy
        have hz₁' : z₁ ∉ insert y U := by simp [hz₁, hz₁y]
        have hyU₁ : y ∈ insert y U := Finset.mem_insert_self y U
        have hST₂ := isSubtreeOn_sup_edge hST₁ hyU₁ hz₁' hyz₁
        have hz₂' : z₂ ∉ insert z₁ (insert y U) := by simp [hz₂, hz₁₂.symm, hz₂y]
        have hyU₂ : y ∈ insert z₁ (insert y U) := Finset.mem_insert_of_mem hyU₁
        have hyL₁ : y ∈ cLeaves (T ⊔ edge x y) := by
          rw [cLeaves_sup_edge_eq hST hxU hy]; exact Finset.mem_insert_self _ _
        have hynl₂ : y ∉ cLeaves ((T ⊔ edge x y) ⊔ edge y z₁) := by
          rw [cLeaves_sup_edge_eq hST₁ hyU₁ hz₁']; simp [hyz₁.ne]
        have hL₃ :
            (cLeaves (((T ⊔ edge x y) ⊔ edge y z₁) ⊔ edge y z₂)).card = (cLeaves T).card + 1 := by
          rw [hL_step hST₂ hyU₂ hz₂', ite_eq_right hynl₂, hL_step hST₁ hyU₁ hz₁',
            ite_eq_left hyL₁, hL_step hST hxU hy, ite_eq_left hxL]
        have hA₁ := hAlive_step hST hxU hy; rw [ite_eq_left hxA] at hA₁
        have hyA₁ : y ∈ aliveLeaves H (insert y U) (T ⊔ edge x y) :=
          mem_aliveLeaves_iff.mpr ⟨hyL₁, z₁, hz₁', hyz₁⟩
        have hA₂ := hAlive_step hST₁ hyU₁ hz₁'; rw [ite_eq_left hyA₁] at hA₂
        have hA₃ := hAlive_step hST₂ hyU₂ hz₂'
        have hU₃ : (insert z₂ (insert z₁ (insert y U))).card = U.card + 3 := by
          rw [Finset.card_insert_of_notMem hz₂', Finset.card_insert_of_notMem hz₁',
            Finset.card_insert_of_notMem hy]
        have hle_univ := Finset.card_le_univ (insert z₂ (insert z₁ (insert y U)))
        refine ih _ (by omega) _ _ (isSubtreeOn_sup_edge hST₂ hyU₂ hz₂' hyz₂) ?_ rfl
        split_ifs at hA₃ <;> omega
      by_cases hRule4 : ∃ x₁ ∈ cLeaves T, ∃ x₂ ∈ cLeaves T, x₁ ≠ x₂ ∧
          ∃ y : W, y ∉ U ∧ H.Adj x₁ y ∧ H.Adj x₂ y
      · obtain ⟨x₁, hx₁L, x₂, hx₂L, hx₁₂, y, hy, hx₁y, hx₂y⟩ := hRule4
        have hx₁U := cLeaves_subset_of_isSubtreeOn hST hx₁L
        have hx₁A : x₁ ∈ aliveLeaves H U T := mem_aliveLeaves_iff.mpr ⟨hx₁L, y, hy, hx₁y⟩
        have hx₂A : x₂ ∈ aliveLeaves H U T := mem_aliveLeaves_iff.mpr ⟨hx₂L, y, hy, hx₂y⟩
        have hL' : (cLeaves (T ⊔ edge x₁ y)).card = (cLeaves T).card := by
          rw [hL_step hST hx₁U hy, ite_eq_left hx₁L]
        have hx₂_dead : x₂ ∉ aliveLeaves H (insert y U) (T ⊔ edge x₁ y) := fun hm => by
          obtain ⟨_, z, hz, hx₂z⟩ := mem_aliveLeaves_iff.mp hm
          exact hRule2 ⟨x₂, hx₂L, y, z, hy, fun h => hz (Finset.mem_insert_of_mem h),
            fun h => hz (h ▸ Finset.mem_insert_self y U), hx₂y, hx₂z⟩
        have hA_sub : aliveLeaves H (insert y U) (T ⊔ edge x₁ y) ⊆
            insert y (((aliveLeaves H U T).erase x₁).erase x₂) := fun z hz => by
          obtain ⟨hzL, w, hw, hzw⟩ := mem_aliveLeaves_iff.mp hz
          rw [cLeaves_sup_edge_eq hST hx₁U hy] at hzL
          rcases Finset.mem_insert.mp hzL with rfl | hz'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun heq => hx₂_dead (heq ▸ hz),
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz').1, mem_aliveLeaves_iff.mpr
                ⟨(Finset.mem_erase.mp hz').2, w, fun h => hw (Finset.mem_insert_of_mem h), hzw⟩⟩⟩)
        have hA'_le : (aliveLeaves H (insert y U) (T ⊔ edge x₁ y)).card + 1 ≤
            (aliveLeaves H U T).card := by
          have h1 := Finset.card_le_card hA_sub
          have h2 := Finset.card_insert_le y (((aliveLeaves H U T).erase x₁).erase x₂)
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂A⟩),
            Finset.card_erase_of_mem hx₁A] at h2
          have hge2 : 2 ≤ (aliveLeaves H U T).card := by
            rw [← Finset.card_pair hx₁₂]
            exact Finset.card_le_card
              (Finset.insert_subset hx₁A (Finset.singleton_subset_iff.mpr hx₂A))
          omega
        have hU' : (insert y U).card = U.card + 1 := Finset.card_insert_of_notMem hy
        have hle_univ := Finset.card_le_univ (insert y U)
        exact ih _ (by omega) (insert y U) (T ⊔ edge x₁ y) (isSubtreeOn_sup_edge hST hx₁U hy hx₁y)
          (by omega) rfl
      -- None of Rules 1–4 apply! Every `y ∉ U` must have a unique neighbor in `U` (an alive leaf)
      -- and zero neighbors outside `U`.
      push Not at hRule1 hRule2 hRule3 hRule4
      set R : Finset W := Finset.univ \ U
      have hR_adj : ∀ y ∈ R, ∃ x ∈ aliveLeaves H U T, H.Adj x y := by
        intro y hyR
        by_contra hno
        -- Show `S = {z | z ∈ U ∨ ∃ x ∈ aliveLeaves H U T, H.Adj x z}` separates `U` from `y`!
        let S : Set W := (U : Set W) ∪ {z : W | z ∈ R ∧ ∃ x ∈ aliveLeaves H U T, H.Adj x z}
        obtain ⟨u₀, hu₀⟩ : U.Nonempty := Finset.card_pos.mp (by have := hST.two_le_card; omega)
        have hy_notS : y ∉ S := fun hS =>
          hS.elim (Finset.mem_sdiff.mp hyR).2 (fun ⟨_, h⟩ => hno h)
        obtain ⟨d, -, hd1, hd2⟩ :=
          (hConn u₀ y).some.exists_boundary_dart S (Set.mem_union_left _ hu₀) hy_notS
        have hd2R : d.snd ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hd2 (Or.inl h)⟩
        have hd1_notU : d.fst ∉ U := fun hu => by
          by_cases hl : d.fst ∈ cLeaves T
          · exact hd2 (Or.inr ⟨hd2R, d.fst,
              mem_aliveLeaves_iff.mpr ⟨hl, d.snd, (Finset.mem_sdiff.mp hd2R).2, d.adj⟩, d.adj⟩)
          · exact hRule1 d.fst hu hl d.snd (Finset.mem_sdiff.mp hd2R).2 d.adj
        obtain ⟨hd1R, x, hxA, hxd1⟩ := hd1.resolve_left hd1_notU
        have hxL : x ∈ cLeaves T := (mem_aliveLeaves_iff.mp hxA).1
        -- Now `x ∈ cLeaves T`, `d.fst ∈ R`, `d.snd ∈ R`, `H.Adj x d.fst`, `H.Adj d.fst d.snd`.
        have hnb_R : ∀ z : W, z ∉ U → z ≠ d.fst → H.Adj d.fst z → z = d.snd := by
          intro z hzU _ hdz
          by_contra hne
          exact hRule3 x hxL d.fst hd1_notU hxd1 d.snd z (Finset.mem_sdiff.mp hd2R).2 hzU
            (Ne.symm hne) d.adj.ne.symm (by exact fun h => (H.loopless.irrefl _ (h ▸ hdz)))
            d.adj hdz
        have hnb_U : ∀ u ∈ U, H.Adj u d.fst → u = x := fun u huU hud => by
          by_cases hul : u ∈ cLeaves T
          · by_contra hux; exact hRule4 u hul x hxL hux d.fst hd1_notU hud hxd1
          · exact (hRule1 u huU hul d.fst hd1_notU hud).elim
        have hdeg2 : H.degree d.fst = 2 := by
          have hset : H.neighborFinset d.fst = {x, d.snd} := by
            ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hz => ?_, fun hz => hz.elim (fun h => h ▸ hxd1.symm) (fun h => h ▸ d.adj)⟩
            by_cases hzU : z ∈ U
            · exact Or.inl (hnb_U z hzU hz.symm)
            · exact Or.inr (hnb_R z hzU hz.ne.symm hz)
          have hxd_ne : x ≠ d.snd := fun h => hd2 (.inl (h ▸ cLeaves_subset_of_isSubtreeOn hST hxL))
          rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair hxd_ne]
        have hxd2 : H.Adj x d.snd := hTri d.fst hdeg2 x d.snd hxd1.symm d.adj
          (fun h => (Finset.mem_sdiff.mp hd2R).2 (h ▸ cLeaves_subset_of_isSubtreeOn hST hxL))
        exact hRule2 x hxL d.fst d.snd hd1_notU (Finset.mem_sdiff.mp hd2R).2 d.adj.ne hxd1 hxd2
      let g : W → W := fun y =>
        if h : ∃ x ∈ aliveLeaves H U T, H.Adj x y then h.choose else r
      have hR_le : R.card ≤ (aliveLeaves H U T).card := by
        refine Finset.card_le_card_of_injOn g (fun y hy => ?_) (fun y₁ hy₁ y₂ hy₂ heq => ?_)
        · have hex := hR_adj y (Finset.mem_coe.mp hy)
          simpa only [g, dite_eq_left hex, Finset.mem_coe] using hex.choose_spec.1
        · have h1 := hR_adj y₁ (Finset.mem_coe.mp hy₁)
          have h2 := hR_adj y₂ (Finset.mem_coe.mp hy₂)
          simp only [g, dite_eq_left h1, dite_eq_left h2] at heq; by_contra hne
          exact hRule2 h1.choose (mem_aliveLeaves_iff.mp h1.choose_spec.1).1 y₁ y₂
            (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy₁)).2
            (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy₂)).2 hne
            h1.choose_spec.2 (heq ▸ h2.choose_spec.2)
      have hpart : U.card + R.card = Fintype.card W := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
      have hL_le := le_maxLeafNum_of_isSubtreeOn hConn hST
      omega

end DeadLeafBound

/-! ### 4. Main Simple-Graph Subdivision Bound (`|C| < 4 * maxLeafNum`) -/

section MainTheorem

variable {V : Type*}

/-- **Fellows–Lokshtanov–Misra–Mnich–Rosamond–Saurabh / Kleitman–West / Bouland Simple-Graph
Subdivision Bound**: every finite connected simple graph `G` on at least `2` vertices admits a core
subset `C : Finset V` with `C.card < 4 * G.maxLeafNum` and a connected simple graph `H` on `C`
such that `G` is a simple-graph subdivision of `H`. -/
theorem exists_simple_subdivision_card_lt_four_mul_maxLeafNum [Fintype V]
    (G : _root_.SimpleGraph V) (hConn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ (C : Finset V) (H : _root_.SimpleGraph (C : Set V)),
      IsGraphSubdivision G (C : Set V) H ∧ H.Connected ∧ C.card < 4 * maxLeafNum G := by
  classical
  suffices ∀ (k : ℕ) (C : Finset V) (H : _root_.SimpleGraph (C : Set V)),
      C.card = k → IsGraphSubdivision G (C : Set V) H → H.Connected →
      2 ≤ C.card → maxLeafNum H ≤ maxLeafNum G →
      ∃ (C' : Finset V) (H' : _root_.SimpleGraph (C' : Set V)),
        IsGraphSubdivision G (C' : Set V) H' ∧ H'.Connected ∧ C'.card < 4 * maxLeafNum G by
    let H₀ : _root_.SimpleGraph ((Finset.univ : Finset V) : Set V) := G.induce _
    let iso₀ : H₀ ≃g G :=
      { toFun := Subtype.val, invFun := fun v => ⟨v, Finset.mem_univ v⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    have hW₀ : IsGraphSubdivision G ((Finset.univ : Finset V) : Set V) H₀ := by
      change IsGraphSubdivision G ((Finset.univ : Finset V) : Set V) (G.induce _)
      rw [Finset.coe_univ]; exact isGraphSubdivision_refl G
    exact this (Fintype.card V) Finset.univ H₀ Finset.card_univ hW₀
      (iso₀.connected_iff.mpr hConn) ((Finset.card_univ (α := V)).symm ▸ hcard)
      (maxLeafNum_iso_eq iso₀).le
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro C H hk ⟨W⟩ hHconn hC2 hmln
    by_cases hTri : ∀ w : (C : Set V), H.degree w = 2 →
        ∀ a b : (C : Set V), H.Adj w a → H.Adj w b → a ≠ b → H.Adj a b
    · have hlt := card_lt_four_mul_maxLeafNum_of_deg_two_triangle hHconn
        (by simpa [Fintype.card_coe] using hC2) hTri
      have hlt' : C.card < 4 * maxLeafNum H := by convert hlt; exact (Fintype.card_coe C).symm
      exact ⟨C, H, ⟨W⟩, hHconn, lt_of_lt_of_le hlt' (Nat.mul_le_mul_left 4 hmln)⟩
    · push Not at hTri
      obtain ⟨w, hw, a, b, hwa, hwb, hab, hnot⟩ := hTri
      have hdeg_all : ∀ x : (C : Set V), H.Adj w x → x = a ∨ x = b := fun x hwx => by
        have hpair : ({a, b} : Finset (C : Set V)) = H.neighborFinset w :=
          Finset.eq_of_subset_of_card_le
            (fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption)
            (by rw [card_neighborFinset_eq_degree, hw, Finset.card_pair hab])
        simpa using (hpair ▸ (mem_neighborFinset H w x).mpr hwx : x ∈ ({a, b} : Finset (C : Set V)))
      let C' : Finset V := C.erase w.1
      let eqv : (C' : Set V) ≃ {x : (C : Set V) // x ≠ w} :=
        { toFun := fun x => ⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩,
            fun h => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
          invFun := fun x => ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      let H' : _root_.SimpleGraph (C' : Set V) := (suppressGraph H w a b).comap eqv
      let hIso : H' ≃g suppressGraph H w a b := { toEquiv := eqv, map_rel_iff' := Iff.rfl }
      have hH'conn := hIso.connected_iff.mpr (suppressGraph_connected hHconn hwa hwb hab hdeg_all)
      have hH'mln : maxLeafNum H' ≤ maxLeafNum G :=
        ((maxLeafNum_iso_eq hIso).le.trans (suppressGraph_maxLeafNum_le hwa hwb hab)).trans hmln
      have hC'2 : 2 ≤ C'.card := by
        have hne_ab : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        rw [← Finset.card_pair hne_ab]
        exact Finset.card_le_card (Finset.insert_subset
          (Finset.mem_erase.mpr ⟨fun h => hwa.ne (Subtype.ext h.symm), a.2⟩)
          (Finset.singleton_subset_iff.mpr
            (Finset.mem_erase.mpr ⟨fun h => hwb.ne (Subtype.ext h.symm), b.2⟩)))
      exact ih C'.card (hk ▸ Finset.card_erase_lt_of_mem w.2) C' H' rfl
        ⟨suppressWitness W hwa hwb hab hnot hdeg_all eqv (fun _ => rfl) (fun v => by simp [C'])⟩
        hH'conn hC'2 hH'mln

end MainTheorem

end PaperLib.SimpleGraph

