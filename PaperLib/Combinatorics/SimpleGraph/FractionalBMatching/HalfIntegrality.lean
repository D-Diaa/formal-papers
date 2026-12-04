module

public import PaperLib.Combinatorics.SimpleGraph.FractionalBMatching.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Half-Integrality, Odd-Cycle Structure, and Vertex Separation for Fractional $b$-Matchings

This module proves the **Balinski–Johnson half-integrality and odd-cycle structure theorem** for
the fractional $b$-matching polytope `G.fractionalBMatchingPolytope (fun v ↦ (b v : ℝ))` (and its
Euclidean counterpart `G.euclideanFractionalBMatchingPolytope (fun v ↦ (b v : ℝ))`) of a finite
simple graph `G : SimpleGraph V` with integer vertex capacities `b : V → ℕ`, under standard Lean
axioms:

- **`1 / 2`-support subgraph** (`PaperLib.SimpleGraph.halfSupportGraph`): the spanning subgraph
  retaining
  edges of weight `1 / 2`, with adjacency, edge-set, and edgelessness characterizations.
- **Balinski–Johnson half-integrality**: every extreme point `z` of
  `G.fractionalBMatchingPolytope (fun v ↦ (b v : ℝ))` takes values in `{0, 1 / 2, 1}` on every
  edge (`PaperLib.SimpleGraph.mem_halfInt_of_mem_extremePoints_fractionalBMatchingPolytope`), so
  `(2 : ℝ) • z` is an integer vector; `z` is integral iff `G.halfSupportGraph z = ⊥`, and on
  bipartite graphs all extreme points are integral and `integerHull` is exact for arbitrary
  capacities `b : V → ℕ`.
- **Odd-cycle decomposition of `G.halfSupportGraph z`**: for any extreme point `z`, every vertex of
  `G.halfSupportGraph z` has degree `0` or `2` (and is capacity-tight when degree `2`), every simple
  cycle in `G.halfSupportGraph z` has odd length, every edge of weight `1 / 2` lies on a simple odd
  cycle in `G.halfSupportGraph z`, each connected component contains at most one cycle (so cycles in
  distinct components are vertex-disjoint), and `G.halfSupportGraph z` is non-bipartite whenever at
  least one edge has weight `1 / 2`.
- **Minimum squared Euclidean separation `≥ 1 / 2`**: any two distinct extreme points `z₁ ≠ z₂`
  satisfy `(1 / 2 : ℝ) ≤ ∑ e, (z₁ e - z₂ e) ^ 2`
  (`PaperLib.SimpleGraph.one_div_two_le_sum_sq_sub_of_mem_extremePoints`) and
  `(1 / 2 : ℝ) ≤ ‖y₁ - y₂‖ ^ 2`
  in `EuclideanSpace ℝ G.edgeSet`
  (`PaperLib.SimpleGraph.one_div_two_le_norm_sub_sq_of_mem_extremePoints_euclidean`).
- **Concrete `C₅` benchmark witness** (`PaperLib.SimpleGraph.c5HalfBMatching`): the uniform
  `1 / 2` vector on
  `cycleGraph 5` is a non-integral extreme point of `(cycleGraph 5).fractionalBMatchingPolytope 1`
  with maximum total weight `5 / 2`, strictly exceeding every integral `1`-matching weight `≤ 2`.

## Main declarations

- `PaperLib.SimpleGraph.halfSupportGraph`,
  `PaperLib.SimpleGraph.halfSupportGraph_adj_iff`,
  `PaperLib.SimpleGraph.halfSupportGraph_le`,
  `PaperLib.SimpleGraph.mem_edgeSet_halfSupportGraph_iff`,
  `PaperLib.SimpleGraph.halfSupportGraph_eq_bot_iff`.
- `PaperLib.SimpleGraph.mem_halfInt_of_mem_extremePoints_fractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.two_smul_mem_intPoints_of_mem_extremePoints_fractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.mem_intPoints_iff_halfSupportGraph_eq_bot`,
  `PaperLib.SimpleGraph.IsBipartite.extremePoints_fractionalBMatchingPolytope_subset_intPoints`,
  `PaperLib.SimpleGraph.IsBipartite.integerHull_fractionalBMatchingPolytope_eq`.
- `PaperLib.SimpleGraph.incidentWeightSum_eq_of_adj_halfSupportGraph`,
  `PaperLib.SimpleGraph.degree_halfSupportGraph_eq_zero_or_two`,
  `PaperLib.SimpleGraph.odd_length_of_isCycle_halfSupportGraph`,
  `PaperLib.SimpleGraph.exists_odd_isCycle_halfSupportGraph_of_adj`,
  `PaperLib.SimpleGraph.exists_odd_isCycle_halfSupportGraph_of_eq_half`,
  `PaperLib.SimpleGraph.edges_subset_of_isCycle_halfSupportGraph_of_reachable`,
  `PaperLib.SimpleGraph.disjoint_support_of_isCycle_halfSupportGraph_of_not_reachable`,
  `PaperLib.SimpleGraph.not_isBipartite_halfSupportGraph_of_exists_eq_half`,
  `PaperLib.SimpleGraph.isBipartite_halfSupportGraph_iff`.
- `PaperLib.SimpleGraph.one_div_two_le_sum_sq_sub_of_mem_extremePoints`,
  `PaperLib.SimpleGraph.mem_halfInt_of_mem_extremePoints_euclideanFractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.not_isBipartite_halfSupportGraph_of_mem_extremePoints_euclidean`,
  `PaperLib.SimpleGraph.exists_odd_isCycle_halfSupportGraph_of_mem_extremePoints_euclidean`,
  `PaperLib.SimpleGraph.one_div_two_le_norm_sub_sq_of_mem_extremePoints_euclidean`.
- `PaperLib.SimpleGraph.c5HalfBMatching`,
  `PaperLib.SimpleGraph.c5HalfBMatching_mem_extremePoints_fractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.isMaxOn_sum_c5HalfBMatching`,
  `PaperLib.SimpleGraph.card_le_two_of_isBMatching_cycleGraph_five`.
## References

- M. L. Balinski, *Integer programming: methods, uses, computations*, Management Sci. **12**
  (1965), no. 3, 253–313, DOI `10.1287/mnsc.12.3.253`.
- J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*, J. Res. Nat. Bur. Standards
  Sect. B **69B** (1965), 125–130, DOI `10.6028/jres.069b.013`.
- G. L. Nemhauser and L. E. Trotter, Jr., *Vertex packings: structural properties and algorithms*,
  Math. Program. **8** (1975), 232–248, DOI `10.1007/bf01580444`.
- W. R. Pulleyblank, *Fractional matchings and the Edmonds–Gallai theorem*, Discrete Appl. Math.
  **16** (1987), no. 1, 51–58, DOI `10.1016/0166-218x(87)90053-9`.
- J.-M. Bourjolly and W. R. Pulleyblank, *König–Egerváry graphs, 2-bicritical graphs and
  fractional matchings*, Discrete Appl. Math. **24** (1989), 63–82,
  DOI `10.1016/0166-218x(92)90273-d`.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003.
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  DOI `10.1090/chel/367`.
-/

public section

open Set
open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. The `1 / 2`-Support Subgraph and General Graph Helpers -/

section HalfSupportGraph

variable {V : Type*}

/-- The **`1 / 2`-support subgraph** of an edge-weight vector `z : G.edgeSet → ℝ`, retaining
precisely the edges of `G` assigned weight `1 / 2`. -/
@[expose]
def halfSupportGraph (G : SimpleGraph V) (z : G.edgeSet → ℝ) : SimpleGraph V where
  Adj u w := ∃ h : G.Adj u w, z ⟨s(u, w), h⟩ = 1 / 2
  symm := ⟨fun _ _ ⟨h, hz⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hz⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

/-- Adjacency characterization for `PaperLib.SimpleGraph.halfSupportGraph`. -/
@[grind =]
theorem halfSupportGraph_adj_iff {G : SimpleGraph V} {z : G.edgeSet → ℝ} {u w : V} :
    (halfSupportGraph G z).Adj u w ↔ ∃ h : G.Adj u w, z ⟨s(u, w), h⟩ = 1 / 2 := by
  rfl

/-- `G.halfSupportGraph z` is a spanning subgraph of `G`. -/
theorem halfSupportGraph_le (G : SimpleGraph V) (z : G.edgeSet → ℝ) :
    halfSupportGraph G z ≤ G :=
  fun _ _ ⟨h, _⟩ ↦ h

/-- Edge-set membership characterization for `PaperLib.SimpleGraph.halfSupportGraph`. -/
@[grind =]
theorem mem_edgeSet_halfSupportGraph_iff {G : SimpleGraph V} {z : G.edgeSet → ℝ} {e : Sym2 V} :
    e ∈ (halfSupportGraph G z).edgeSet ↔ ∃ h : e ∈ G.edgeSet, z ⟨e, h⟩ = 1 / 2 := by
  induction e using Sym2.ind
  rfl

/-- `G.halfSupportGraph z` is edgeless (`⊥`) if and only if no edge of `G` has weight `1 / 2`. -/
theorem halfSupportGraph_eq_bot_iff {G : SimpleGraph V} {z : G.edgeSet → ℝ} :
    halfSupportGraph G z = ⊥ ↔ ∀ e : G.edgeSet, z e ≠ 1 / 2 := by
  refine ⟨fun hbot ⟨e, he⟩ hz ↦ ?_, fun hall ↦ ?_⟩
  · induction e using Sym2.ind with
    | _ u w =>
      have hadj : (halfSupportGraph G z).Adj u w := ⟨he, hz⟩
      rw [hbot] at hadj
      exact hadj
  · ext u w
    simp only [halfSupportGraph_adj_iff, bot_adj, iff_false, not_exists]
    intro hadj
    exact hall ⟨s(u, w), hadj⟩

/-- Simple cycles in distinct connected components of `G.halfSupportGraph z` have disjoint vertex
supports. -/
theorem disjoint_support_of_isCycle_halfSupportGraph_of_not_reachable
    {G : SimpleGraph V} {z : G.edgeSet → ℝ}
    {u₁ u₂ : V} (c₁ : (halfSupportGraph G z).Walk u₁ u₁)
    (c₂ : (halfSupportGraph G z).Walk u₂ u₂)
    (hnot_reach : ¬ (halfSupportGraph G z).Reachable u₁ u₂) :
    List.Disjoint c₁.support c₂.support := by
  intro x hx₁ hx₂
  exact hnot_reach ((c₁.reachable_of_mem_support c₁.start_mem_support hx₁).trans
    (c₂.reachable_of_mem_support c₂.start_mem_support hx₂).symm)

private def fracGraph (G : SimpleGraph V) (z : G.edgeSet → ℝ) : SimpleGraph V where
  Adj u w := ∃ h : G.Adj u w, 0 < z ⟨s(u, w), h⟩ ∧ z ⟨s(u, w), h⟩ < 1
  symm := ⟨fun _ _ ⟨h, hz0, hz1⟩ ↦
    ⟨h.symm, by simpa only [Sym2.eq_swap] using hz0, by simpa only [Sym2.eq_swap] using hz1⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

private lemma fracGraph_le (G : SimpleGraph V) (z : G.edgeSet → ℝ) :
    fracGraph G z ≤ G :=
  fun _ _ ⟨h, _⟩ ↦ h

private lemma mem_edgeSet_fracGraph_iff {G : SimpleGraph V} {z : G.edgeSet → ℝ} {e : Sym2 V} :
    e ∈ (fracGraph G z).edgeSet ↔ ∃ h : e ∈ G.edgeSet, 0 < z ⟨e, h⟩ ∧ z ⟨e, h⟩ < 1 := by
  induction e using Sym2.ind
  rfl

private lemma isCycle_map_of_injective {W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (φ : G₁ →g G₂) (hinj : Function.Injective φ)
    {u : V} {c : G₁.Walk u u} (hc : c.IsCycle) :
    (c.map φ).IsCycle := by
  cases c with
  | nil => exact False.elim (hc.ne_nil rfl)
  | @cons _ w _ hadj p =>
    rw [Walk.cons_isCycle_iff] at hc
    rw [Walk.map_cons, Walk.cons_isCycle_iff]
    refine ⟨Walk.IsPath.mk' ?_, ?_⟩
    · rw [Walk.support_map]
      exact hc.1.support_nodup.map hinj
    · rw [Walk.edges_map]
      intro hmem
      rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
      have heq' : Sym2.map φ e = Sym2.map φ s(u, w) := heq
      exact hc.2 ((Sym2.map.injective hinj heq') ▸ he)

end HalfSupportGraph

/-! ### 2. Alternating Walk Perturbations and Balinski–Johnson Half-Integrality -/

section WalkWeights

variable {V : Type*} [DecidableEq V]

private def singleEdgeWeight (G : SimpleGraph V) (e₀ : Sym2 V) : G.edgeSet → ℝ :=
  fun e ↦ if e.1 = e₀ then 1 else 0

private def altWalkWeight (G : SimpleGraph V) {H : SimpleGraph V} :
    {u w : V} → H.Walk u w → (G.edgeSet → ℝ)
  | _, _, .nil => 0
  | x, _, .cons (v := y) _ rest =>
      singleEdgeWeight G s(x, y) - altWalkWeight G rest

private lemma altWalkWeight_eq_zero_of_notMem_edges (G : SimpleGraph V) {H : SimpleGraph V}
    {u w : V} (p : H.Walk u w) {e : G.edgeSet} (he : e.1 ∉ p.edges) :
    altWalkWeight G p e = 0 := by
  induction p with
  | nil => rfl
  | @cons x y _ _ rest ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    simp [altWalkWeight, singleEdgeWeight, he.1, ih he.2]

private lemma altWalkWeight_mem_int (G : SimpleGraph V) {H : SimpleGraph V}
    {u w : V} (p : H.Walk u w) (e : G.edgeSet) :
    ∃ k : ℤ, (k : ℝ) = altWalkWeight G p e := by
  induction p with
  | nil => exact ⟨0, by simp [altWalkWeight]⟩
  | @cons x y _ _ rest ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases hxy : e.1 = s(x, y)
    · exact ⟨1 - k, by simp [altWalkWeight, singleEdgeWeight, hxy, ← hk]⟩
    · exact ⟨-k, by simp [altWalkWeight, singleEdgeWeight, hxy, ← hk]⟩

private lemma altWalkWeight_eq_one_or_neg_one (G : SimpleGraph V) {H : SimpleGraph V}
    {u w : V} {p : H.Walk u w} (hnodup : p.edges.Nodup) {e : G.edgeSet} (he : e.1 ∈ p.edges) :
    altWalkWeight G p e = 1 ∨ altWalkWeight G p e = -1 := by
  induction p with
  | nil => simp at he
  | @cons x y _ _ rest ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem
    · have h0 : altWalkWeight G rest e = 0 :=
        altWalkWeight_eq_zero_of_notMem_edges G rest (heq ▸ hnodup.1)
      exact .inl (by simp [altWalkWeight, singleEdgeWeight, heq, h0])
    · have hne : e.1 ≠ s(x, y) := fun h ↦ hnodup.1 (h ▸ hmem)
      rcases ih hnodup.2 hmem with h1 | hm1
      · exact .inr (by simp [altWalkWeight, singleEdgeWeight, hne, h1])
      · exact .inl (by simp [altWalkWeight, singleEdgeWeight, hne, hm1])

end WalkWeights

section FiniteWalkHelpers

private lemma sum_int_of_forall_zero_or_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    ∃ k : ℤ, (k : ℝ) = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨k, hk⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases hf a (Finset.mem_insert_self a s) with h0 | h1
    · exact ⟨k, by rw [Finset.sum_insert ha, h0, zero_add, hk]⟩
    · exact ⟨k + 1, by rw [Finset.sum_insert ha, h1, ← hk]; push_cast; ring⟩

private lemma even_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, Even (f i)) :
    Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_front_maximal_isPath {V : Type*} [Finite V] (H : SimpleGraph V)
    {w₀ v₀ : V} (p₀ : H.Walk w₀ v₀) (hp₀ : p₀.IsPath) :
    ∃ (w : V) (p : H.Walk w v₀), p.IsPath ∧ p₀.length ≤ p.length ∧
      ∀ y : V, H.Adj y w → y ∈ p.support := by
  classical
  cases nonempty_fintype V
  suffices ∀ k : ℕ, Fintype.card V - p₀.length ≤ k →
      ∃ (w : V) (p : H.Walk w v₀), p.IsPath ∧ p₀.length ≤ p.length ∧
        ∀ y : V, H.Adj y w → y ∈ p.support from
    this (Fintype.card V - p₀.length) le_rfl
  intro k
  induction k generalizing w₀ p₀ with
  | zero =>
    intro hk
    refine ⟨w₀, p₀, hp₀, le_rfl, fun y hadj ↦ ?_⟩
    by_contra hy
    have hp₁ : (Walk.cons hadj p₀).IsPath := hp₀.cons hy
    have hlen : (Walk.cons hadj p₀).support.length ≤ Fintype.card V :=
      hp₁.support_nodup.length_le_card
    rw [Walk.length_support, Walk.length_cons] at hlen
    omega
  | succ k ih =>
    intro hk
    by_cases hmax : ∀ y : V, H.Adj y w₀ → y ∈ p₀.support
    · exact ⟨w₀, p₀, hp₀, le_rfl, hmax⟩
    · push Not at hmax
      obtain ⟨y, hadj, hy⟩ := hmax
      have hp₁ : (Walk.cons hadj p₀).IsPath := hp₀.cons hy
      have hlen : (Walk.cons hadj p₀).support.length ≤ Fintype.card V :=
        hp₁.support_nodup.length_le_card
      rw [Walk.length_support, Walk.length_cons] at hlen
      obtain ⟨w, p, hp, hle, hm⟩ := ih (Walk.cons hadj p₀) hp₁ (by rw [Walk.length_cons]; omega)
      exact ⟨w, p, hp, (Nat.le_succ _).trans hle, hm⟩

private lemma reachable_deleteEdges_of_forall_even_degree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (heven : ∀ x : V, Even (H.degree x))
    {u w : V} (hadj : H.Adj u w) :
    (H.deleteEdges {s(u, w)}).Reachable u w := by
  classical
  by_contra hnot_reach
  let H' : SimpleGraph V := H.deleteEdges {s(u, w)}
  let T : Set V := {x | H'.Reachable u x}
  let K : SimpleGraph T := H'.induce T
  have hK_deg (x : T) : K.degree x = H'.degree x.1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hmap : (K.neighborFinset x).map (Function.Embedding.subtype (· ∈ T)) =
        H'.neighborFinset x.1 := by
      ext y
      simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coe_subtype,
        Subtype.exists]
      exact ⟨fun ⟨_a, _, hay, ha⟩ ↦ ha ▸ hay,
        fun hxy ↦ ⟨y, x.2.trans hxy.reachable, hxy, rfl⟩⟩
    rw [← hmap, Finset.card_map]
  let u₀ : T := ⟨u, Reachable.refl u⟩
  have hu_deg : H'.degree u + 1 = H.degree u := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have herase : H'.neighborFinset u = (H.neighborFinset u).erase w := by
      ext y
      simp only [H', mem_neighborFinset, Finset.mem_erase, deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨fun ⟨huy, hne⟩ ↦ ⟨fun hyw ↦ hne (hyw ▸ rfl), huy⟩,
        fun ⟨hyw, huy⟩ ↦ ⟨huy, fun heq ↦ ?_⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hyw h2
      · exact hadj.ne h1
    rw [herase, Finset.card_erase_add_one ((H.mem_neighborFinset u w).mpr hadj)]
  have hx_deg_eq (x : T) (hxu : x ≠ u₀) : H'.degree x.1 = H.degree x.1 := by
    have hne_u : x.1 ≠ u := fun h ↦ hxu (Subtype.ext h)
    have hreach_x : H'.Reachable u x.1 := x.2
    have hne_w : x.1 ≠ w := fun h ↦ by
      rw [h] at hreach_x
      exact hnot_reach hreach_x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [H', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    intro _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne_u h1
    · exact hne_w h1
  have hsum_odd : Odd (∑ x : T, K.degree x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀), hK_deg u₀]
    have hu_odd : Odd (H'.degree u) := by
      obtain ⟨m, hm⟩ := heven u
      exact ⟨m - 1, by omega⟩
    have herase_even : Even (∑ x ∈ Finset.univ.erase u₀, K.degree x) :=
      even_sum_finset (Finset.univ.erase u₀) (fun x ↦ K.degree x) fun x hx ↦ by
        rw [hK_deg x, hx_deg_eq x (Finset.mem_erase.mp hx).1]
        exact heven x.1
    exact hu_odd.add_even herase_even
  have hsum_even : Even (∑ x : T, K.degree x) := by
    rw [K.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  exact Nat.not_even_iff_odd.mpr hsum_odd hsum_even

end FiniteWalkHelpers

section BalinskiJohnson

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma incidentWeightSum_singleEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w : V} (hadj : G.Adj u w) (v : V) :
    incidentWeightSum G (singleEdgeWeight G s(u, w)) v =
      (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  rw [incidentWeightSum_apply]
  let e₀ : G.edgeSet := ⟨s(u, w), hadj⟩
  have hsum : (∑ e : G.edgeSet, if v ∈ e.1 then singleEdgeWeight G s(u, w) e else 0) =
      if v ∈ s(u, w) then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single e₀]
    · simp [e₀, singleEdgeWeight]
    · intro e _ hne
      have hval : e.1 ≠ s(u, w) := fun heq ↦ hne (Subtype.ext heq)
      simp [singleEdgeWeight, hval]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ e₀))
  rw [hsum]
  have hne : u ≠ w := hadj.ne
  by_cases hvu : v = u
  · subst hvu
    simp [hne]
  · by_cases hvw : v = w
    · subst hvw
      simp [hne.symm]
    · simp [Sym2.mem_iff, hvu, hvw]

private lemma incidentWeightSum_altWalkWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : SimpleGraph V} (hHG : H ≤ G) {u w : V} (p : H.Walk u w) (v : V) :
    incidentWeightSum G (altWalkWeight G p) v =
      (if v = u then 1 else 0) - (-1 : ℝ) ^ p.length * (if v = w then 1 else 0) := by
  induction p with
  | nil => simp [altWalkWeight]
  | @cons x y z hadj rest ih =>
    simp only [altWalkWeight, incidentWeightSum_sub,
      incidentWeightSum_singleEdgeWeight G (hHG hadj), ih, Walk.length_cons, pow_succ]
    ring

private lemma eq_zero_or_one_of_notMem_fracGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℝ} {z : G.edgeSet → ℝ} (hz : z ∈ fractionalBMatchingPolytope G b)
    {e : G.edgeSet} (he : e.1 ∉ (fracGraph G z).edgeSet) :
    z e = 0 ∨ z e = 1 := by
  rw [mem_edgeSet_fracGraph_iff] at he
  push Not at he
  have h0 : 0 ≤ z e := hz.1 e
  have h1 : z e ≤ 1 := hz.2.1 e
  by_cases hz0 : z e = 0
  · exact .inl hz0
  · exact .inr (le_antisymm h1 (he e.2 (lt_of_le_of_ne h0 (Ne.symm hz0))))

private lemma extreme_kill_on_fracGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℝ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G b).extremePoints ℝ)
    {d : G.edgeSet → ℝ}
    (hsupp : ∀ e : G.edgeSet, e.1 ∉ (fracGraph G z).edgeSet → d e = 0)
    (htight : ∀ v : V, incidentWeightSum G z v = b v → incidentWeightSum G d v = 0) :
    d = 0 := by
  refine ((mem_extremePoints_fractionalBMatchingPolytope_iff G b z).mp hz).2 d
    (fun e hz0 ↦ hsupp e ?_) (fun e hz1 ↦ hsupp e ?_) htight
  · rw [mem_edgeSet_fracGraph_iff]
    rintro ⟨_, hpos, _⟩
    exact (ne_of_gt hpos) hz0
  · rw [mem_edgeSet_fracGraph_iff]
    rintro ⟨_, _, hlt⟩
    exact (ne_of_lt hlt) hz1

private lemma odd_length_of_isCycle_fracGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℝ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G b).extremePoints ℝ)
    {u : V} {c : (fracGraph G z).Walk u u} (hc : c.IsCycle) :
    Odd c.length := by
  by_contra hnot_odd
  have heven : Even c.length := Nat.not_odd_iff_even.mp hnot_odd
  have hpow : (-1 : ℝ) ^ c.length = 1 := heven.neg_one_pow
  let d : G.edgeSet → ℝ := altWalkWeight G c
  have hd0 : d = 0 := by
    refine extreme_kill_on_fracGraph hz (fun e he ↦ ?_) (fun v _ ↦ ?_)
    · exact altWalkWeight_eq_zero_of_notMem_edges G c fun hmem ↦
        he (c.edges_subset_edgeSet hmem)
    · simp [d, incidentWeightSum_altWalkWeight G (fracGraph_le G z) c v, hpow]
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hadj rest =>
    let e₀ : G.edgeSet := ⟨s(u, w), fracGraph_le G z hadj⟩
    have he₀ : e₀.1 ∈ (Walk.cons hadj rest).edges := by simp [e₀]
    have hval := altWalkWeight_eq_one_or_neg_one G hc.isTrail.edges_nodup he₀
    have hzero : altWalkWeight G (Walk.cons hadj rest) e₀ = 0 := congrFun hd0 e₀
    rcases hval with h1 | hm1 <;> linarith

private lemma two_cycle_obstruction_fracGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℝ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G b).extremePoints ℝ)
    {u₁ u₂ : V} {c₁ : (fracGraph G z).Walk u₁ u₁} (hc₁ : c₁.IsCycle)
    {c₂ : (fracGraph G z).Walk u₂ u₂} (hc₂ : c₂.IsCycle)
    (p : (fracGraph G z).Walk u₁ u₂) {e₀ : Sym2 V}
    (he₁ : e₀ ∈ c₁.edges) (he₂ : e₀ ∉ c₂.edges) :
    False := by
  have hpow₁ : (-1 : ℝ) ^ c₁.length = -1 := (odd_length_of_isCycle_fracGraph hz hc₁).neg_one_pow
  have hpow₂ : (-1 : ℝ) ^ c₂.length = -1 := (odd_length_of_isCycle_fracGraph hz hc₂).neg_one_pow
  let d : G.edgeSet → ℝ :=
    altWalkWeight G c₁ - (2 : ℝ) • altWalkWeight G p -
      ((-1 : ℝ) ^ p.length) • altWalkWeight G c₂
  have hd0 : d = 0 := by
    refine extreme_kill_on_fracGraph hz (fun e he ↦ ?_) (fun v _ ↦ ?_)
    · have h1 : altWalkWeight G c₁ e = 0 :=
        altWalkWeight_eq_zero_of_notMem_edges G c₁ fun hm ↦ he (c₁.edges_subset_edgeSet hm)
      have hp0 : altWalkWeight G p e = 0 :=
        altWalkWeight_eq_zero_of_notMem_edges G p fun hm ↦ he (p.edges_subset_edgeSet hm)
      have h2 : altWalkWeight G c₂ e = 0 :=
        altWalkWeight_eq_zero_of_notMem_edges G c₂ fun hm ↦ he (c₂.edges_subset_edgeSet hm)
      simp [d, h1, hp0, h2]
    · simp only [d, incidentWeightSum_sub, incidentWeightSum_smul,
        incidentWeightSum_altWalkWeight G (fracGraph_le G z), hpow₁, hpow₂]
      ring
  have he₀_G : e₀ ∈ G.edgeSet := edgeSet_mono (fracGraph_le G z) (c₁.edges_subset_edgeSet he₁)
  let e₀' : G.edgeSet := ⟨e₀, he₀_G⟩
  have hc₂0 : altWalkWeight G c₂ e₀' = 0 := altWalkWeight_eq_zero_of_notMem_edges G c₂ he₂
  obtain ⟨k, hk⟩ := altWalkWeight_mem_int G p e₀'
  have hc₁_pm := altWalkWeight_eq_one_or_neg_one G hc₁.isTrail.edges_nodup (e := e₀') he₁
  have hde₀ : d e₀' = 0 := congrFun hd0 e₀'
  simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc₂0, mul_zero, sub_zero, ← hk] at hde₀
  rcases hc₁_pm with h1 | hm1
  · have hcast : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hk2 : 2 * k = 1 := Int.cast_injective hcast
    omega
  · have hcast : ((2 * k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    have hk2 : 2 * k = -1 := Int.cast_injective hcast
    omega

private lemma degree_fracGraph_ne_one_of_tight {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℕ} {z : G.edgeSet → ℝ} (hz : z ∈ fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ)))
    {v : V} [DecidableRel (fracGraph G z).Adj]
    (htight : incidentWeightSum G z v = (b v : ℝ)) :
    (fracGraph G z).degree v ≠ 1 := by
  intro hdeg1
  have hcard : #((fracGraph G z).incidenceFinset v) = 1 := by
    rwa [card_incidenceFinset_eq_degree]
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hcard
  have he₀_mem : e₀ ∈ (fracGraph G z).incidenceFinset v := he₀_eq ▸ Finset.mem_singleton_self e₀
  rcases (fracGraph G z).mem_incidenceFinset.mp he₀_mem with ⟨he₀_H, hve₀⟩
  obtain ⟨he₀_G, hz0, hz1⟩ := mem_edgeSet_fracGraph_iff.mp he₀_H
  let e₀' : G.edgeSet := ⟨e₀, he₀_G⟩
  have hsum := incidentWeightSum_apply G z v
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀')] at hsum
  have hv_e₀' : (if v ∈ e₀'.1 then z e₀' else 0) = z e₀' := by simp [e₀', hve₀]
  obtain ⟨k, hk⟩ := sum_int_of_forall_zero_or_one (Finset.univ.erase e₀')
    (fun e : G.edgeSet ↦ if v ∈ e.1 then z e else 0) fun e he ↦ by
      by_cases hve : v ∈ e.1
      · simp only [hve, ↓reduceIte]
        refine eq_zero_or_one_of_notMem_fracGraph hz fun heH ↦ ?_
        have hin : e.1 ∈ (fracGraph G z).incidenceFinset v :=
          (fracGraph G z).mem_incidenceFinset.mpr ⟨heH, hve⟩
        rw [he₀_eq, Finset.mem_singleton] at hin
        exact (Finset.mem_erase.mp he).1 (Subtype.ext hin)
      · simp [hve]
  rw [htight, hv_e₀', ← hk] at hsum
  have hlt1 : ((k : ℤ) : ℝ) < (((b v : ℕ) : ℤ) : ℝ) := by push_cast; linarith
  have hlt2 : (((b v : ℕ) : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hk_lt : k < (b v : ℤ) := Int.cast_lt.mp hlt1
  have hbv_lt : (b v : ℤ) < k + 1 := Int.cast_lt.mp hlt2
  omega

private lemma tight_of_adj_fracGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    {u₀ v₀ : V} (hadj₀ : (fracGraph G z).Adj u₀ v₀) :
    incidentWeightSum G z v₀ = (b v₀ : ℝ) := by
  classical
  by_contra h_nontight
  have hzP : z ∈ fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ)) := extremePoints_subset hz
  obtain ⟨w, p, hp, hlen, hmax⟩ := exists_front_maximal_isPath (fracGraph G z)
    (Walk.cons hadj₀ .nil) (Walk.IsPath.nil.cons (by simp [hadj₀.ne]))
  cases p with
  | nil => simp at hlen
  | @cons _ u _ h_wu p' =>
    rw [Walk.cons_isPath_iff] at hp
    rcases hp with ⟨hp', hw_notMem⟩
    by_cases hw_tight : incidentWeightSum G z w = (b w : ℝ)
    · have hdeg_ne1 : (fracGraph G z).degree w ≠ 1 :=
        degree_fracGraph_ne_one_of_tight hzP hw_tight
      have hu_mem : u ∈ (fracGraph G z).neighborFinset w :=
        ((fracGraph G z).mem_neighborFinset w u).mpr h_wu
      have herase_card : #(((fracGraph G z).neighborFinset w).erase u) + 1 =
          (fracGraph G z).degree w := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_erase_add_one hu_mem
      have herase_pos : 0 < #(((fracGraph G z).neighborFinset w).erase u) := by omega
      obtain ⟨y, hy_erase⟩ := Finset.card_pos.mp herase_pos
      rcases Finset.mem_erase.mp hy_erase with ⟨hyu, hy_mem⟩
      have h_wy : (fracGraph G z).Adj w y := ((fracGraph G z).mem_neighborFinset w y).mp hy_mem
      have hy_supp : y ∈ p'.support := by
        have hm := hmax y h_wy.symm
        rw [Walk.support_cons, List.mem_cons] at hm
        exact hm.resolve_left h_wy.ne.symm
      let q : (fracGraph G z).Walk u y := p'.takeUntil y hy_supp
      let stem : (fracGraph G z).Walk y v₀ := p'.dropUntil y hy_supp
      have hq_sub : ∀ x ∈ q.support, x ∈ p'.support :=
        fun x hx ↦ Walk.support_takeUntil_subset_support p' hy_supp hx
      have hstem_sub : ∀ x ∈ stem.support, x ∈ p'.support :=
        fun x hx ↦ Walk.support_dropUntil_subset_support p' hy_supp hx
      have hw_not_q : w ∉ q.support := fun hwq ↦ hw_notMem (hq_sub w hwq)
      have hc_path : (Walk.cons h_wu q).IsPath := (hp'.takeUntil hy_supp).cons hw_not_q
      have hc : (Walk.cons h_wy.symm (Walk.cons h_wu q)).IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨hc_path, ?_⟩
        rw [Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨fun heq ↦ ?_,
          fun hmem ↦ hw_not_q (q.mem_support_of_mem_edges hmem (Sym2.mem_mk_right y w))⟩
        rcases Sym2.eq_iff.mp heq with ⟨hyw, _⟩ | ⟨hyu', _⟩
        · exact h_wy.ne.symm hyw
        · exact hyu hyu'
      let c := Walk.cons h_wy.symm (Walk.cons h_wu q)
      have hpow_c : (-1 : ℝ) ^ c.length = -1 :=
        (odd_length_of_isCycle_fracGraph hz hc).neg_one_pow
      let d : G.edgeSet → ℝ := altWalkWeight G c - (2 : ℝ) • altWalkWeight G stem
      have hd0 : d = 0 := by
        refine extreme_kill_on_fracGraph hz (fun e he ↦ ?_) (fun v hv ↦ ?_)
        · have hc0 : altWalkWeight G c e = 0 :=
            altWalkWeight_eq_zero_of_notMem_edges G c fun hm ↦ he (c.edges_subset_edgeSet hm)
          have hs0 : altWalkWeight G stem e = 0 :=
            altWalkWeight_eq_zero_of_notMem_edges G stem fun hm ↦ he (stem.edges_subset_edgeSet hm)
          simp [d, hc0, hs0]
        · have hvv₀ : v ≠ v₀ := fun h ↦ h_nontight (h ▸ hv)
          simp only [d, incidentWeightSum_sub, incidentWeightSum_smul,
            incidentWeightSum_altWalkWeight G (fracGraph_le G z), hpow_c, hvv₀, ↓reduceIte]
          ring
      let e₀ : G.edgeSet := ⟨s(y, w), fracGraph_le G z h_wy.symm⟩
      have he₀_not_stem : e₀.1 ∉ stem.edges := fun hm ↦
        hw_notMem (hstem_sub w (stem.mem_support_of_mem_edges hm (Sym2.mem_mk_right y w)))
      have hs0 : altWalkWeight G stem e₀ = 0 :=
        altWalkWeight_eq_zero_of_notMem_edges G stem he₀_not_stem
      have he₀_in_c : e₀.1 ∈ c.edges := by simp [c, e₀]
      have hc_pm := altWalkWeight_eq_one_or_neg_one G hc.isTrail.edges_nodup he₀_in_c
      have hde₀ : d e₀ = 0 := congrFun hd0 e₀
      simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs0, mul_zero, sub_zero] at hde₀
      rcases hc_pm with h1 | hm1 <;> linarith
    · let d : G.edgeSet → ℝ := altWalkWeight G (Walk.cons h_wu p')
      have hd0 : d = 0 := by
        refine extreme_kill_on_fracGraph hz (fun e he ↦ ?_) (fun v hv ↦ ?_)
        · exact altWalkWeight_eq_zero_of_notMem_edges G _ fun hm ↦
            he ((Walk.cons h_wu p').edges_subset_edgeSet hm)
        · have hvw : v ≠ w := fun h ↦ hw_tight (h ▸ hv)
          have hvv₀ : v ≠ v₀ := fun h ↦ h_nontight (h ▸ hv)
          simp [d, incidentWeightSum_altWalkWeight G (fracGraph_le G z), hvw, hvv₀]
      let e₀ : G.edgeSet := ⟨s(w, u), fracGraph_le G z h_wu⟩
      have hp_path : (Walk.cons h_wu p').IsPath := hp'.cons hw_notMem
      have hc_pm := altWalkWeight_eq_one_or_neg_one G hp_path.isTrail.edges_nodup
        (e := e₀) (by simp [e₀])
      have hde₀ : d e₀ = 0 := congrFun hd0 e₀
      rcases hc_pm with h1 | hm1 <;> linarith

private lemma degree_fracGraph_eq_zero_or_two_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ) (v : V) :
    Nat.card ((fracGraph G z).neighborSet v) = 0 ∨
      Nat.card ((fracGraph G z).neighborSet v) = 2 := by
  classical
  have hzP : z ∈ fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ)) := extremePoints_subset hz
  let H := fracGraph G z
  rw [← Fintype.card_eq_nat_card, H.card_neighborSet_eq_degree]
  by_cases h0 : H.degree v = 0
  · exact .inl h0
  · refine .inr ?_
    have hpos : 0 < H.degree v := Nat.pos_of_ne_zero h0
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hadj_vu : H.Adj v u := (H.mem_neighborFinset v u).mp hu
    have hne1 : H.degree v ≠ 1 :=
      degree_fracGraph_ne_one_of_tight hzP (tight_of_adj_fracGraph hz hadj_vu.symm)
    by_contra hne2
    have hge3 : 3 ≤ H.degree v := by omega
    let S : Set V := {x | H.Reachable v x}
    let K : SimpleGraph S := H.induce S
    have hK_deg (x : S) : K.degree x = H.degree x.1 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have hmap : (K.neighborFinset x).map (Function.Embedding.subtype (· ∈ S)) =
          H.neighborFinset x.1 := by
        ext y
        simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coe_subtype,
          Subtype.exists]
        exact ⟨fun ⟨_a, _, hay, ha⟩ ↦ ha ▸ hay,
          fun hxy ↦ ⟨y, x.2.trans hxy.reachable, hxy, rfl⟩⟩
      rw [← hmap, Finset.card_map]
    let x₀ : S := ⟨v, Reachable.refl v⟩
    have hx₀_deg : 3 ≤ K.degree x₀ := by rw [hK_deg]; exact hge3
    have hx_deg (x : S) : 2 ≤ K.degree x := by
      by_cases hxv : x = x₀
      · subst hxv; exact le_trans (by decide : 2 ≤ 3) hx₀_deg
      · have hne : x.1 ≠ v := fun h ↦ hxv (Subtype.ext h)
        have hreach_xv : H.Reachable x.1 v := x.2.symm
        obtain ⟨p⟩ := hreach_xv
        generalize hx1 : x.1 = z₁ at p
        cases p with
        | nil => exact False.elim (hne hx1)
        | @cons _ y _ hadj _ =>
          subst hx1
          have hpos_x : 0 < H.degree x.1 :=
            Finset.card_pos.mpr ⟨y, (H.mem_neighborFinset x.1 y).mpr hadj⟩
          have hne1_x : H.degree x.1 ≠ 1 :=
            degree_fracGraph_ne_one_of_tight hzP (tight_of_adj_fracGraph hz hadj.symm)
          rw [hK_deg]
          omega
    have hsum_ge : 2 * Fintype.card S + 1 ≤ ∑ x : S, K.degree x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
      have herase : 2 * (Fintype.card S - 1) ≤ ∑ x ∈ Finset.univ.erase x₀, K.degree x := by
        calc 2 * (Fintype.card S - 1)
            = ∑ _ ∈ Finset.univ.erase x₀, 2 := by simp [mul_comm]
          _ ≤ ∑ x ∈ Finset.univ.erase x₀, K.degree x := Finset.sum_le_sum fun x _ ↦ hx_deg x
      have hcard_pos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨x₀⟩
      omega
    have hcard_edges : Fintype.card S + 1 ≤ #K.edgeFinset := by
      have hshake := K.sum_degrees_eq_twice_card_edges
      omega
    have hncard_K : Nat.card S + 1 ≤ K.edgeSet.ncard := by
      rwa [Nat.card_eq_fintype_card, ← K.coe_edgeFinset, Set.ncard_coe_finset]
    have : Nonempty S := ⟨x₀⟩
    obtain ⟨x₁, c₁, hc₁⟩ := K.exists_isCycle_of_card_le (by omega)
    cases c₁ with
    | nil => exact hc₁.ne_nil rfl
    | @cons _ y₁ _ hadj₁ rest₁ =>
      let e₁ : Sym2 S := s(x₁, y₁)
      have he₁_mem : e₁ ∈ K.edgeSet := hadj₁
      let K' : SimpleGraph S := K.deleteEdges {e₁}
      have hK'_edgeSet : K'.edgeSet = K.edgeSet \ {e₁} := by
        ext e
        induction e using Sym2.ind with
        | _ a b => simp [K']
      have hncard_K' : Nat.card S ≤ K'.edgeSet.ncard := by
        have hdiff : (K.edgeSet \ {e₁}).ncard + 1 = K.edgeSet.ncard :=
          Set.ncard_sdiff_singleton_add_one he₁_mem
        rw [hK'_edgeSet]
        omega
      obtain ⟨x₂, c₂, hc₂⟩ := K'.exists_isCycle_of_card_le hncard_K'
      let φ₁ : K →g H := (Embedding.induce S).toHom
      let φ₂ : K' →g H := φ₁.comp (Hom.ofLE (K.deleteEdges_le {e₁}))
      have hinj₁ : Function.Injective φ₁ := Subtype.val_injective
      have hinj₂ : Function.Injective φ₂ := Subtype.val_injective
      have hC₁ : ((Walk.cons hadj₁ rest₁).map φ₁).IsCycle :=
        isCycle_map_of_injective φ₁ hinj₁ hc₁
      have hC₂ : (c₂.map φ₂).IsCycle :=
        isCycle_map_of_injective φ₂ hinj₂ hc₂
      have he₁_in_C₁ : s(x₁.1, y₁.1) ∈ ((Walk.cons hadj₁ rest₁).map φ₁).edges := by
        rw [Walk.map_cons, Walk.edges_cons]
        exact List.mem_cons_self
      have he₁_not_C₂ : s(x₁.1, y₁.1) ∉ (c₂.map φ₂).edges := by
        rw [Walk.edges_map]
        intro hmem
        rcases List.mem_map.mp hmem with ⟨e, he_c₂, heq⟩
        have heq' : Sym2.map Subtype.val e = Sym2.map Subtype.val e₁ := heq
        have he_eq : e = e₁ := Sym2.map.injective Subtype.val_injective heq'
        have he_K' : e₁ ∈ K'.edgeSet := he_eq ▸ c₂.edges_subset_edgeSet he_c₂
        rw [hK'_edgeSet] at he_K'
        exact he_K'.2 rfl
      obtain ⟨P⟩ := x₁.2.symm.trans x₂.2
      exact two_cycle_obstruction_fracGraph hz hC₁ hC₂ P he₁_in_C₁ he₁_not_C₂

/-- **Balinski–Johnson Half-Integrality Theorem**: for any finite simple graph `G` and integer
vertex capacities `b : V → ℕ`, every extreme point `z` of
`fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))` takes values in `{0, 1 / 2, 1}` on every
edge. -/
theorem mem_halfInt_of_mem_extremePoints_fractionalBMatchingPolytope
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    (e : G.edgeSet) :
    z e = 0 ∨ z e = 1 / 2 ∨ z e = 1 := by
  classical
  have hzP : z ∈ fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ)) := extremePoints_subset hz
  by_cases heH : e.1 ∈ (fracGraph G z).edgeSet
  · refine .inr (.inl ?_)
    let w : G.edgeSet → ℝ := fun e' ↦ if e'.1 ∈ (fracGraph G z).edgeSet then z e' - 1 / 2 else 0
    have hw0 : w = 0 := by
      refine extreme_kill_on_fracGraph hz (fun e' he' ↦ by simp [w, he']) (fun v _ ↦ ?_)
      have hdeg_v : (fracGraph G z).degree v = 0 ∨ (fracGraph G z).degree v = 2 := by
        rw [← (fracGraph G z).card_neighborSet_eq_degree, Fintype.card_eq_nat_card]
        exact degree_fracGraph_eq_zero_or_two_aux hz v
      rcases hdeg_v with hdeg0 | hdeg2
      · rw [incidentWeightSum_apply]
        refine Finset.sum_eq_zero fun e' _ ↦ ?_
        by_cases hve' : v ∈ e'.1
        · have hnotH : e'.1 ∉ (fracGraph G z).edgeSet := fun hm ↦ by
            have hin : e'.1 ∈ (fracGraph G z).incidenceFinset v :=
              (fracGraph G z).mem_incidenceFinset.mpr ⟨hm, hve'⟩
            have hpos : 0 < #((fracGraph G z).incidenceFinset v) :=
              Finset.card_pos.mpr ⟨e'.1, hin⟩
            rw [card_incidenceFinset_eq_degree] at hpos
            omega
          simp [w, hve', hnotH]
        · simp [hve']
      · let sH : Finset G.edgeSet :=
          Finset.univ.filter fun e' : G.edgeSet ↦ v ∈ e'.1 ∧ e'.1 ∈ (fracGraph G z).edgeSet
        let sInt : Finset G.edgeSet :=
          Finset.univ.filter fun e' : G.edgeSet ↦ v ∈ e'.1 ∧ e'.1 ∉ (fracGraph G z).edgeSet
        have hsH_card : #sH = 2 := by
          have hbij : #sH = #((fracGraph G z).incidenceFinset v) := by
            refine Finset.card_bij (fun e' _ ↦ e'.1)
              (fun e' he' ↦ (fracGraph G z).mem_incidenceFinset.mpr
                ⟨(Finset.mem_filter.mp he').2.2, (Finset.mem_filter.mp he').2.1⟩)
              (fun _ _ _ _ heq ↦ Subtype.ext heq)
              (fun e'' he'' ↦ ?_)
            rcases (fracGraph G z).mem_incidenceFinset.mp he'' with ⟨heH'', hve''⟩
            obtain ⟨heG, _⟩ := mem_edgeSet_fracGraph_iff.mp heH''
            exact ⟨⟨e'', heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve'', heH''⟩, rfl⟩
          rwa [hbij, card_incidenceFinset_eq_degree]
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (fracGraph G z).degree v)
        have htight_v : incidentWeightSum G z v = (b v : ℝ) :=
          tight_of_adj_fracGraph hz (((fracGraph G z).mem_neighborFinset v u).mp hu).symm
        have hz_split : incidentWeightSum G z v = (∑ e' ∈ sH, z e') + ∑ e' ∈ sInt, z e' := by
          rw [incidentWeightSum_apply, ← Finset.sum_filter (p := fun e' : G.edgeSet ↦ v ∈ e'.1)]
          have hunion : (Finset.univ.filter fun e' : G.edgeSet ↦ v ∈ e'.1) = sH ∪ sInt := by
            ext e'
            simp only [sH, sInt, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            tauto
          have hdisj : Disjoint sH sInt := Finset.disjoint_left.mpr fun e' h1 h2 ↦
            (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
          rw [hunion, Finset.sum_union hdisj]
        obtain ⟨k, hk⟩ := sum_int_of_forall_zero_or_one sInt z fun e' he' ↦
          eq_zero_or_one_of_notMem_fracGraph hzP (Finset.mem_filter.mp he').2.2
        obtain ⟨e₁, e₂, hne12, hsH_eq⟩ := Finset.card_eq_two.mp hsH_card
        have he₁_H : e₁.1 ∈ (fracGraph G z).edgeSet :=
          (Finset.mem_filter.mp (hsH_eq ▸ Finset.mem_insert_self e₁ {e₂})).2.2
        have he₂_H : e₂.1 ∈ (fracGraph G z).edgeSet :=
          (Finset.mem_filter.mp (hsH_eq ▸ Finset.mem_insert_of_mem
            (Finset.mem_singleton_self e₂))).2.2
        obtain ⟨_, hz₁0, hz₁1⟩ := mem_edgeSet_fracGraph_iff.mp he₁_H
        obtain ⟨_, hz₂0, hz₂1⟩ := mem_edgeSet_fracGraph_iff.mp he₂_H
        have hsH_sum : ∑ e' ∈ sH, z e' = z e₁ + z e₂ := by
          rw [hsH_eq, Finset.sum_pair hne12]
        rw [htight_v, hsH_sum, ← hk] at hz_split
        have hgt0 : ((0 : ℤ) : ℝ) < (((b v : ℕ) : ℤ) - k : ℝ) := by push_cast; linarith
        have hlt2 : (((b v : ℕ) : ℤ) - k : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
        have hm0 : (0 : ℤ) < (b v : ℤ) - k := by exact_mod_cast hgt0
        have hm2 : (b v : ℤ) - k < 2 := by exact_mod_cast hlt2
        have hm1 : (b v : ℤ) - k = 1 := by omega
        have hz12_eq1 : z e₁ + z e₂ = 1 := by
          have h1 : (((b v : ℕ) : ℝ) - (k : ℝ)) = 1 := by exact_mod_cast hm1
          linarith
        have hw_sum : incidentWeightSum G w v = ∑ e' ∈ sH, (z e' - 1 / 2) := by
          rw [incidentWeightSum_apply, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e' _ ↦ ?_
          by_cases hve' : v ∈ e'.1 <;> by_cases heH' : e'.1 ∈ (fracGraph G z).edgeSet <;>
            simp [w, hve', heH']
        rw [hw_sum, hsH_eq, Finset.sum_pair hne12]
        linarith
    have hwe : w e = 0 := congrFun hw0 e
    simp only [w, heH, ↓reduceIte] at hwe
    linarith
  · rcases eq_zero_or_one_of_notMem_fracGraph hzP heH with h0 | h1
    · exact .inl h0
    · exact .inr (.inr h1)

private lemma fracGraph_eq_halfSupportGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ) :
    fracGraph G z = halfSupportGraph G z := by
  ext u w
  simp only [fracGraph, halfSupportGraph_adj_iff]
  refine exists_congr fun hadj ↦ ⟨fun h01 ↦ ?_, fun h ↦ by rw [h]; norm_num⟩
  rcases mem_halfInt_of_mem_extremePoints_fractionalBMatchingPolytope hz ⟨s(u, w), hadj⟩ with
    h0 | hhalf | h1
  · exfalso; linarith [h01.1]
  · exact hhalf
  · exfalso; linarith [h01.2]

/-- Scaling any extreme point of `G.fractionalBMatchingPolytope (fun v ↦ (b v : ℝ))` by `2`
produces an integer vector in `intPoints G.edgeSet`. -/
theorem two_smul_mem_intPoints_of_mem_extremePoints_fractionalBMatchingPolytope
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ) :
    (2 : ℝ) • z ∈ intPoints G.edgeSet := by
  rw [mem_intPoints_iff]
  intro e
  rcases mem_halfInt_of_mem_extremePoints_fractionalBMatchingPolytope hz e with h0 | hhalf | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [hhalf]⟩
  · exact ⟨2, by simp [h1]⟩

/-- An extreme point `z` of `G.fractionalBMatchingPolytope (fun v ↦ (b v : ℝ))` is an integer
vector if and only if `halfSupportGraph G z = ⊥`. -/
theorem mem_intPoints_iff_halfSupportGraph_eq_bot
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ) :
    z ∈ intPoints G.edgeSet ↔ halfSupportGraph G z = ⊥ := by
  rw [halfSupportGraph_eq_bot_iff, mem_intPoints_iff]
  refine ⟨fun hint e hhalf ↦ ?_, fun hno e ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hint e
    have hcast : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      rw [hhalf] at hk; push_cast; linarith
    have hk2 : 2 * k = 1 := Int.cast_injective hcast
    omega
  · rcases mem_halfInt_of_mem_extremePoints_fractionalBMatchingPolytope hz e with
      h0 | hhalf | h1
    · exact ⟨0, by simp [h0]⟩
    · exact False.elim (hno e hhalf)
    · exact ⟨1, by simp [h1]⟩

/-! ### 3. Odd-Cycle Structure of `halfSupportGraph` and Bipartite Integrality -/

/-- Every vertex incident to an edge of `G.halfSupportGraph z` at an extreme point `z` is
capacity-tight (`incidentWeightSum G z v = b v`). -/
theorem incidentWeightSum_eq_of_adj_halfSupportGraph
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    {u v : V} (hadj : (halfSupportGraph G z).Adj u v) :
    incidentWeightSum G z v = (b v : ℝ) := by
  rw [← fracGraph_eq_halfSupportGraph hz] at hadj
  exact tight_of_adj_fracGraph hz hadj

/-- At any extreme point `z` of `G.fractionalBMatchingPolytope (fun v ↦ (b v : ℝ))`, every vertex
`v` has degree `0` or `2` in `halfSupportGraph G z`. -/
theorem degree_halfSupportGraph_eq_zero_or_two
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    (v : V) [Fintype ((halfSupportGraph G z).neighborSet v)] :
    (halfSupportGraph G z).degree v = 0 ∨ (halfSupportGraph G z).degree v = 2 := by
  rw [← (halfSupportGraph G z).card_neighborSet_eq_degree, Fintype.card_eq_nat_card,
    ← fracGraph_eq_halfSupportGraph hz]
  exact degree_fracGraph_eq_zero_or_two_aux hz v

/-- Every simple cycle in `G.halfSupportGraph z` at an extreme point `z` has odd length. -/
theorem odd_length_of_isCycle_halfSupportGraph
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    {u : V} {c : (halfSupportGraph G z).Walk u u} (hc : c.IsCycle) :
    Odd c.length := by
  let φ : halfSupportGraph G z →g fracGraph G z :=
    Hom.ofLE (fracGraph_eq_halfSupportGraph hz).symm.le
  have hc' : (c.map φ).IsCycle := isCycle_map_of_injective φ Function.injective_id hc
  simpa using odd_length_of_isCycle_fracGraph hz hc'

/-- Every adjacent pair `u ~ w` in `G.halfSupportGraph z` at an extreme point `z` lies on a simple
odd cycle in `halfSupportGraph G z`. -/
theorem exists_odd_isCycle_halfSupportGraph_of_adj
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    {u w : V} (hadj : (halfSupportGraph G z).Adj u w) :
    ∃ c : (halfSupportGraph G z).Walk u u, c.IsCycle ∧ Odd c.length ∧ s(u, w) ∈ c.edges := by
  classical
  have heven : ∀ x : V, Even ((halfSupportGraph G z).degree x) := fun x ↦ by
    rcases degree_halfSupportGraph_eq_zero_or_two hz x with h0 | h2
    · rw [h0]; exact ⟨0, rfl⟩
    · rw [h2]; exact ⟨1, rfl⟩
  have hreach := reachable_deleteEdges_of_forall_even_degree (halfSupportGraph G z) heven hadj
  obtain ⟨p, hp⟩ := hreach.symm.exists_isPath
  let φ : (halfSupportGraph G z).deleteEdges {s(u, w)} →g halfSupportGraph G z :=
    Hom.ofLE ((halfSupportGraph G z).deleteEdges_le {s(u, w)})
  let pH : (halfSupportGraph G z).Walk w u := p.map φ
  have hpH_path : pH.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_map]
    exact hp.support_nodup.map Function.injective_id
  have hnot_mem : s(u, w) ∉ pH.edges := by
    rw [Walk.edges_map]
    intro hmem
    rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
    have he_eq : e = s(u, w) := by simpa [φ] using heq
    have he_edgeSet := p.edges_subset_edgeSet (he_eq ▸ he)
    induction e using Sym2.ind
    simp at he_edgeSet
  have hc : (Walk.cons hadj pH).IsCycle := (Walk.cons_isCycle_iff pH hadj).mpr ⟨hpH_path, hnot_mem⟩
  exact ⟨Walk.cons hadj pH, hc, odd_length_of_isCycle_halfSupportGraph hz hc, by simp⟩

/-- Every edge `e : G.edgeSet` of weight `z e = 1 / 2` at an extreme point `z` lies on a simple
odd cycle in `halfSupportGraph G z`. -/
theorem exists_odd_isCycle_halfSupportGraph_of_eq_half
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    {e : G.edgeSet} (he : z e = 1 / 2) :
    ∃ (u : V) (c : (halfSupportGraph G z).Walk u u),
      c.IsCycle ∧ Odd c.length ∧ e.1 ∈ c.edges := by
  rcases e with ⟨e, hadjG⟩
  induction e using Sym2.ind with
  | _ u w =>
    obtain ⟨c, hc, hodd, hmem⟩ :=
      exists_odd_isCycle_halfSupportGraph_of_adj hz (u := u) (w := w) ⟨hadjG, he⟩
    exact ⟨u, c, hc, hodd, hmem⟩

/-- In `G.halfSupportGraph z` at an extreme point `z`, any two simple cycles in the same connected
component traverse the exact same set of edges (each component contains at most one cycle). -/
theorem edges_subset_of_isCycle_halfSupportGraph_of_reachable
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    {u₁ u₂ : V} {c₁ : (halfSupportGraph G z).Walk u₁ u₁} (hc₁ : c₁.IsCycle)
    {c₂ : (halfSupportGraph G z).Walk u₂ u₂} (hc₂ : c₂.IsCycle)
    (hreach : (halfSupportGraph G z).Reachable u₁ u₂) :
    ∀ e ∈ c₁.edges, e ∈ c₂.edges := by
  intro e he₁
  by_contra he₂
  let φ : halfSupportGraph G z →g fracGraph G z :=
    Hom.ofLE (fracGraph_eq_halfSupportGraph hz).symm.le
  have hc₁' : (c₁.map φ).IsCycle := isCycle_map_of_injective φ Function.injective_id hc₁
  have hc₂' : (c₂.map φ).IsCycle := isCycle_map_of_injective φ Function.injective_id hc₂
  obtain ⟨p⟩ := hreach
  have he₁' : e ∈ (c₁.map φ).edges := by
    rw [Walk.edges_map]
    simpa [φ] using List.mem_map_of_mem (f := Sym2.map φ) he₁
  have he₂' : e ∉ (c₂.map φ).edges := by
    rw [Walk.edges_map]
    intro hm
    rcases List.mem_map.mp hm with ⟨e', he', heq⟩
    have he_eq : e' = e := by simpa [φ] using heq
    exact he₂ (he_eq ▸ he')
  exact two_cycle_obstruction_fracGraph hz hc₁' hc₂' (p.map φ) he₁' he₂'

/-- Whenever an extreme point `z` of `G.fractionalBMatchingPolytope (fun v ↦ (b v : ℝ))` has at
least one edge of weight `1 / 2`, `halfSupportGraph G z` is not bipartite. -/
theorem not_isBipartite_halfSupportGraph_of_exists_eq_half
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    (hex : ∃ e : G.edgeSet, z e = 1 / 2) :
    ¬ (halfSupportGraph G z).IsBipartite := by
  obtain ⟨e, he⟩ := hex
  obtain ⟨u, c, _, hodd, _⟩ := exists_odd_isCycle_halfSupportGraph_of_eq_half hz he
  intro hbip
  obtain ⟨S, T, hST⟩ := hbip.exists_isBipartiteWith
  have hstep : ∀ {x y : V} (w : (halfSupportGraph G z).Walk x y),
      (x ∈ S ∨ x ∈ T) → (Even w.length ↔ (x ∈ S ↔ y ∈ S)) := by
    intro x y w
    induction w with
    | nil => intro _; simp
    | @cons a b c' hadj rest ih =>
      intro ha
      have hbc : b ∈ S ∨ b ∈ T := by
        rcases hST.mem_of_adj hadj with ⟨_, hbT⟩ | ⟨_, hbS⟩
        · exact .inr hbT
        · exact .inl hbS
      have hab : a ∈ S ↔ b ∉ S := by
        refine ⟨fun haS hbS ↦ Set.disjoint_left.mp hST.disjoint hbS
            (hST.mem_of_mem_adj haS hadj),
          fun hbnS ↦ ?_⟩
        rcases hST.mem_of_adj hadj with ⟨haS, _⟩ | ⟨_, hbS⟩
        · exact haS
        · exact False.elim (hbnS hbS)
      rw [Walk.length_cons, Nat.even_add_one, ih hbc]
      tauto
  cases c with
  | nil => simp at hodd
  | @cons _ w _ hadj rest =>
    have hu : u ∈ S ∨ u ∈ T := by
      rcases hST.mem_of_adj hadj with ⟨huS, _⟩ | ⟨huT, _⟩
      · exact .inl huS
      · exact .inr huT
    have heven : Even (Walk.cons hadj rest).length := (hstep (Walk.cons hadj rest) hu).mpr Iff.rfl
    exact Nat.not_even_iff_odd.mpr hodd heven

/-- At an extreme point `z` of `G.fractionalBMatchingPolytope (fun v ↦ (b v : ℝ))`,
`halfSupportGraph G z` is bipartite if and only if no edge has weight `1 / 2`. -/
theorem isBipartite_halfSupportGraph_iff
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ) :
    (halfSupportGraph G z).IsBipartite ↔ ∀ e : G.edgeSet, z e ≠ 1 / 2 := by
  refine ⟨fun hbip e he ↦ not_isBipartite_halfSupportGraph_of_exists_eq_half hz ⟨e, he⟩ hbip,
    fun hno ↦ ?_⟩
  rw [halfSupportGraph_eq_bot_iff.mpr hno]
  exact isAcyclic_bot.isBipartite

/-- **Bipartite extreme-point integrality for arbitrary integer capacities `b : V → ℕ`**: on a
finite bipartite simple graph `G`, every extreme point of
`fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))` belongs to `intPoints G.edgeSet`. -/
theorem IsBipartite.extremePoints_fractionalBMatchingPolytope_subset_intPoints
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) (b : V → ℕ) :
    (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ ⊆
      intPoints G.edgeSet := by
  intro z hz
  have hbip_sub : (halfSupportGraph G z).IsBipartite := by
    obtain ⟨f⟩ := hG
    exact ⟨f.comp (Hom.ofLE (halfSupportGraph_le G z))⟩
  rw [mem_intPoints_iff_halfSupportGraph_eq_bot hz, halfSupportGraph_eq_bot_iff]
  exact (isBipartite_halfSupportGraph_iff hz).mp hbip_sub

/-- **Bipartite integer-hull exactness for arbitrary integer capacities `b : V → ℕ`**: on a finite
bipartite simple graph `G`,
`integerHull (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ)))` coincides with
`fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))`. -/
theorem IsBipartite.integerHull_fractionalBMatchingPolytope_eq
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) (b : V → ℕ) :
    integerHull (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))) =
      fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ)) := by
  refine Subset.antisymm
    (integerHull_def _ ▸ convexHull_min inter_subset_left
      (convex_fractionalBMatchingPolytope G _)) ?_
  calc fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))
      = convexHull ℝ ((fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ) :=
        (convexHull_extremePoints_fractionalBMatchingPolytope G _).symm
    _ ⊆ integerHull (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))) := by
        rw [integerHull_def]
        exact convexHull_mono fun z hz ↦
          ⟨extremePoints_subset hz,
            IsBipartite.extremePoints_fractionalBMatchingPolytope_subset_intPoints hG b hz⟩

/-! ### 4. Minimum Squared Separation `≥ 1 / 2` Between Distinct Extreme Points -/

private lemma not_single_half_diff_of_mem_extremePoints
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z₁ z₂ : G.edgeSet → ℝ}
    (hz₁ : z₁ ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    (hz₂ : z₂ ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    {e₁ : G.edgeSet} (hhalf : z₁ e₁ = 1 / 2) (hnot_half : z₂ e₁ ≠ 1 / 2)
    (hother : ∀ e : G.edgeSet, e ≠ e₁ → z₁ e = z₂ e) :
    False := by
  classical
  rcases e₁ with ⟨e_val, hadjG⟩
  induction e_val using Sym2.ind with
  | _ u w =>
    have hdeg_diff : (halfSupportGraph G z₁).degree u =
        (halfSupportGraph G z₂).degree u + 1 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have hins : (halfSupportGraph G z₁).neighborFinset u =
          insert w ((halfSupportGraph G z₂).neighborFinset u) := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_insert, halfSupportGraph_adj_iff]
        by_cases hxw : x = w
        · subst hxw
          exact ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨hadjG, hhalf⟩⟩
        · have hne_edge (hux : G.Adj u x) :
              (⟨s(u, x), hux⟩ : G.edgeSet) ≠ ⟨s(u, w), hadjG⟩ := by
            intro heq
            rcases Sym2.eq_iff.mp (Subtype.mk.inj heq) with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hxw h2
            · exact hadjG.ne h1
          refine ⟨fun ⟨hux, hz₁x⟩ ↦ .inr ⟨hux, (hother _ (hne_edge hux)) ▸ hz₁x⟩,
            fun h ↦ ?_⟩
          rcases h with rfl | ⟨hux, hz₂x⟩
          · exact False.elim (hxw rfl)
          · exact ⟨hux, (hother _ (hne_edge hux)).symm ▸ hz₂x⟩
      have hnot_in : w ∉ (halfSupportGraph G z₂).neighborFinset u := by
        rw [mem_neighborFinset, halfSupportGraph_adj_iff]
        rintro ⟨_, hz₂w⟩
        exact hnot_half hz₂w
      rw [hins, Finset.card_insert_of_notMem hnot_in]
    rcases degree_halfSupportGraph_eq_zero_or_two hz₁ u with hd1 | hd1 <;>
      rcases degree_halfSupportGraph_eq_zero_or_two hz₂ u with hd2 | hd2 <;> omega

/-- **Minimum squared distance `≥ 1 / 2` between distinct extreme points**: for any finite simple
graph `G`, integer capacities `b : V → ℕ`, and distinct extreme points `z₁ ≠ z₂` of
`fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))`,
`(1 / 2 : ℝ) ≤ ∑ e : G.edgeSet, (z₁ e - z₂ e) ^ 2`. -/
theorem one_div_two_le_sum_sq_sub_of_mem_extremePoints
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ} {z₁ z₂ : G.edgeSet → ℝ}
    (hz₁ : z₁ ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    (hz₂ : z₂ ∈ (fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    (hne : z₁ ≠ z₂) :
    (1 / 2 : ℝ) ≤ ∑ e : G.edgeSet, (z₁ e - z₂ e) ^ 2 := by
  classical
  let D : Finset G.edgeSet := Finset.univ.filter fun e ↦ z₁ e ≠ z₂ e
  have hsq_ge (e : G.edgeSet) (he : z₁ e ≠ z₂ e) : (1 / 4 : ℝ) ≤ (z₁ e - z₂ e) ^ 2 := by
    rcases mem_halfInt_of_mem_extremePoints_fractionalBMatchingPolytope hz₁ e with
        h1 | h1 | h1 <;>
      rcases mem_halfInt_of_mem_extremePoints_fractionalBMatchingPolytope hz₂ e with
        h2 | h2 | h2
    all_goals
      rw [h1, h2] at he ⊢
      first | exact False.elim (he rfl) | norm_num
  obtain ⟨e₀, he₀_ne⟩ := Function.ne_iff.mp hne
  have hD_pos : 1 ≤ #D :=
    Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀_ne⟩⟩
  by_cases hD2 : 2 ≤ #D
  · calc (1 / 2 : ℝ)
        ≤ (#D : ℝ) * (1 / 4) := by
          have h2 : (2 : ℝ) ≤ (#D : ℝ) := Nat.ofNat_le_cast.mpr hD2
          linarith
      _ = ∑ _ ∈ D, (1 / 4 : ℝ) := by simp
      _ ≤ ∑ e ∈ D, (z₁ e - z₂ e) ^ 2 :=
          Finset.sum_le_sum fun e he ↦ hsq_ge e (Finset.mem_filter.mp he).2
      _ ≤ ∑ e : G.edgeSet, (z₁ e - z₂ e) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun e ↦ sq_nonneg _
  · have hD1 : #D = 1 := by omega
    obtain ⟨e₁, he₁_eq⟩ := Finset.card_eq_one.mp hD1
    have he₁_mem : e₁ ∈ D := he₁_eq ▸ Finset.mem_singleton_self e₁
    have he₁_ne : z₁ e₁ ≠ z₂ e₁ := (Finset.mem_filter.mp he₁_mem).2
    have hother_eq (e : G.edgeSet) (he : e ≠ e₁) : z₁ e = z₂ e := by
      by_contra hne_e
      have hm : e ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne_e⟩
      rw [he₁_eq, Finset.mem_singleton] at hm
      exact he hm
    rcases mem_halfInt_of_mem_extremePoints_fractionalBMatchingPolytope hz₁ e₁ with
        h10 | h1h | h11 <;>
      rcases mem_halfInt_of_mem_extremePoints_fractionalBMatchingPolytope hz₂ e₁ with
        h20 | h2h | h21
    · exact False.elim (he₁_ne (h10.trans h20.symm))
    · exact False.elim (not_single_half_diff_of_mem_extremePoints hz₂ hz₁ h2h
        (by rw [h10]; norm_num) fun e he ↦ (hother_eq e he).symm)
    · calc (1 / 2 : ℝ) ≤ (z₁ e₁ - z₂ e₁) ^ 2 := by rw [h10, h21]; norm_num
        _ ≤ ∑ e : G.edgeSet, (z₁ e - z₂ e) ^ 2 :=
          Finset.single_le_sum (f := fun e : G.edgeSet ↦ (z₁ e - z₂ e) ^ 2)
            (fun e _ ↦ sq_nonneg _) (Finset.mem_univ e₁)
    · exact False.elim (not_single_half_diff_of_mem_extremePoints hz₁ hz₂ h1h
        (by rw [h20]; norm_num) hother_eq)
    · exact False.elim (he₁_ne (h1h.trans h2h.symm))
    · exact False.elim (not_single_half_diff_of_mem_extremePoints hz₁ hz₂ h1h
        (by rw [h21]; norm_num) hother_eq)
    · calc (1 / 2 : ℝ) ≤ (z₁ e₁ - z₂ e₁) ^ 2 := by rw [h11, h20]; norm_num
        _ ≤ ∑ e : G.edgeSet, (z₁ e - z₂ e) ^ 2 :=
          Finset.single_le_sum (f := fun e : G.edgeSet ↦ (z₁ e - z₂ e) ^ 2)
            (fun e _ ↦ sq_nonneg _) (Finset.mem_univ e₁)
    · exact False.elim (not_single_half_diff_of_mem_extremePoints hz₂ hz₁ h2h
        (by rw [h11]; norm_num) fun e he ↦ (hother_eq e he).symm)
    · exact False.elim (he₁_ne (h11.trans h21.symm))

/-- Half-integrality of extreme points of `G.euclideanFractionalBMatchingPolytope` for integer
vertex capacities `b : V → ℕ`. -/
theorem mem_halfInt_of_mem_extremePoints_euclideanFractionalBMatchingPolytope
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ}
    {y : EuclideanSpace ℝ G.edgeSet}
    (hy : y ∈ (euclideanFractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    (e : G.edgeSet) :
    WithLp.equiv 2 (G.edgeSet → ℝ) y e = 0 ∨
      WithLp.equiv 2 (G.edgeSet → ℝ) y e = 1 / 2 ∨
      WithLp.equiv 2 (G.edgeSet → ℝ) y e = 1 :=
  mem_halfInt_of_mem_extremePoints_fractionalBMatchingPolytope
    (mem_extremePoints_euclideanFractionalBMatchingPolytope_iff.mp hy) e

/-- Non-bipartiteness of `G.halfSupportGraph` for any fractional extreme point of
`euclideanFractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))`. -/
theorem not_isBipartite_halfSupportGraph_of_mem_extremePoints_euclidean
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ}
    {y : EuclideanSpace ℝ G.edgeSet}
    (hy : y ∈ (euclideanFractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    (hex : ∃ e : G.edgeSet, WithLp.equiv 2 (G.edgeSet → ℝ) y e = 1 / 2) :
    ¬ (halfSupportGraph G (WithLp.equiv 2 (G.edgeSet → ℝ) y)).IsBipartite :=
  not_isBipartite_halfSupportGraph_of_exists_eq_half
    (mem_extremePoints_euclideanFractionalBMatchingPolytope_iff.mp hy) hex

/-- Odd-cycle containment for every `1 / 2`-weight edge of an extreme point of
`euclideanFractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))`. -/
theorem exists_odd_isCycle_halfSupportGraph_of_mem_extremePoints_euclidean
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ}
    {y : EuclideanSpace ℝ G.edgeSet}
    (hy : y ∈ (euclideanFractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    {e : G.edgeSet} (he : WithLp.equiv 2 (G.edgeSet → ℝ) y e = 1 / 2) :
    ∃ (u : V) (c : (halfSupportGraph G (WithLp.equiv 2 (G.edgeSet → ℝ) y)).Walk u u),
      c.IsCycle ∧ Odd c.length ∧ e.1 ∈ c.edges :=
  exists_odd_isCycle_halfSupportGraph_of_eq_half
    (mem_extremePoints_euclideanFractionalBMatchingPolytope_iff.mp hy) he

/-- **Euclidean minimum squared separation `≥ 1 / 2`**: any two distinct extreme points `y₁ ≠ y₂`
of `euclideanFractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))` satisfy
`(1 / 2 : ℝ) ≤ ‖y₁ - y₂‖ ^ 2`. -/
theorem one_div_two_le_norm_sub_sq_of_mem_extremePoints_euclidean
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℕ}
    {y₁ y₂ : EuclideanSpace ℝ G.edgeSet}
    (hy₁ : y₁ ∈ (euclideanFractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    (hy₂ : y₂ ∈ (euclideanFractionalBMatchingPolytope G (fun v ↦ (b v : ℝ))).extremePoints ℝ)
    (hne : y₁ ≠ y₂) :
    (1 / 2 : ℝ) ≤ ‖y₁ - y₂‖ ^ 2 := by
  have hz₁ := mem_extremePoints_euclideanFractionalBMatchingPolytope_iff.mp hy₁
  have hz₂ := mem_extremePoints_euclideanFractionalBMatchingPolytope_iff.mp hy₂
  have hne_z : WithLp.equiv 2 (G.edgeSet → ℝ) y₁ ≠ WithLp.equiv 2 (G.edgeSet → ℝ) y₂ :=
    (WithLp.equiv 2 (G.edgeSet → ℝ)).injective.ne hne
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum : (∑ e : G.edgeSet, ‖(y₁ - y₂) e‖ ^ 2) =
      ∑ e : G.edgeSet,
        (WithLp.equiv 2 (G.edgeSet → ℝ) y₁ e - WithLp.equiv 2 (G.edgeSet → ℝ) y₂ e) ^ 2 :=
    Finset.sum_congr rfl fun e _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hsum]
  exact one_div_two_le_sum_sq_sub_of_mem_extremePoints hz₁ hz₂ hne_z

end BalinskiJohnson

/-! ### 5. Concrete `C₅` Benchmark Witness (`cycleGraph 5`) -/

section CycleGraphFiveWitness

/-- The uniform `1 / 2` edge-weight vector on the odd cycle `C₅ = cycleGraph 5`. -/
@[expose] noncomputable def c5HalfBMatching : (cycleGraph 5).edgeSet → ℝ := fun _ ↦ 1 / 2

/-- Definitional equality for `PaperLib.SimpleGraph.c5HalfBMatching`. -/
lemma c5HalfBMatching_def :
    c5HalfBMatching = fun (_ : (cycleGraph 5).edgeSet) ↦ (1 / 2 : ℝ) := by
  rfl

/-- Pointwise evaluation of `PaperLib.SimpleGraph.c5HalfBMatching`. -/
@[simp, grind =]
theorem c5HalfBMatching_apply (e : (cycleGraph 5).edgeSet) :
    c5HalfBMatching e = 1 / 2 := by
  rfl

/-- At every vertex of `cycleGraph 5`, `c5HalfBMatching` has incident weight sum `1`. -/
theorem incidentWeightSum_c5HalfBMatching (v : Fin 5) :
    incidentWeightSum (cycleGraph 5) c5HalfBMatching v = 1 := by
  rw [incidentWeightSum_eq_sum_incidenceFinset]
  simp only [c5HalfBMatching_apply, Finset.sum_const, Finset.card_attach,
    card_incidenceFinset_eq_degree, cycleGraph_degree_three_le (n := 2)]
  norm_num

/-- The `1 / 2`-support subgraph of `c5HalfBMatching` is the entire cycle `cycleGraph 5`. -/
@[simp]
theorem halfSupportGraph_c5HalfBMatching :
    halfSupportGraph (cycleGraph 5) c5HalfBMatching = cycleGraph 5 := by
  ext u w
  simp [halfSupportGraph_adj_iff]

/-- On `cycleGraph 5`, `c5HalfBMatching` is an extreme point of
`fractionalBMatchingPolytope (cycleGraph 5) 1`. -/
theorem c5HalfBMatching_mem_extremePoints_fractionalBMatchingPolytope :
    c5HalfBMatching ∈ (fractionalBMatchingPolytope (cycleGraph 5) 1).extremePoints ℝ := by
  rw [mem_extremePoints_fractionalBMatchingPolytope_iff (cycleGraph 5) 1 c5HalfBMatching]
  refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun v ↦ (incidentWeightSum_c5HalfBMatching v).le⟩,
    fun d _ _ htight ↦ ?_⟩
  have hv (v : Fin 5) : incidentWeightSum (cycleGraph 5) d v = 0 :=
    htight v (incidentWeightSum_c5HalfBMatching v)
  let e01 : (cycleGraph 5).edgeSet := ⟨s(0, 1), by decide⟩
  let e12 : (cycleGraph 5).edgeSet := ⟨s(1, 2), by decide⟩
  let e23 : (cycleGraph 5).edgeSet := ⟨s(2, 3), by decide⟩
  let e34 : (cycleGraph 5).edgeSet := ⟨s(3, 4), by decide⟩
  let e40 : (cycleGraph 5).edgeSet := ⟨s(4, 0), by decide⟩
  have huniv : (Finset.univ : Finset (cycleGraph 5).edgeSet) = {e01, e12, e23, e34, e40} := by
    decide
  have hsum_d (v : Fin 5) :
      (if v ∈ e01.1 then d e01 else 0) + (if v ∈ e12.1 then d e12 else 0) +
      (if v ∈ e23.1 then d e23 else 0) + (if v ∈ e34.1 then d e34 else 0) +
      (if v ∈ e40.1 then d e40 else 0) = 0 := by
    have h0 := hv v
    rw [incidentWeightSum_apply, huniv] at h0
    have h01_12 : e01 ∉ ({e12, e23, e34, e40} : Finset (cycleGraph 5).edgeSet) := by decide
    have h12_23 : e12 ∉ ({e23, e34, e40} : Finset (cycleGraph 5).edgeSet) := by decide
    have h23_34 : e23 ∉ ({e34, e40} : Finset (cycleGraph 5).edgeSet) := by decide
    have h34_40 : e34 ∉ ({e40} : Finset (cycleGraph 5).edgeSet) := by decide
    rw [Finset.sum_insert h01_12, Finset.sum_insert h12_23, Finset.sum_insert h23_34,
      Finset.sum_insert h34_40, Finset.sum_singleton] at h0
    linarith
  have h0 : d e01 + d e40 = 0 := by
    have h := hsum_d 0
    simp only [e01, e12, e23, e34, e40, Sym2.mem_iff] at h
    norm_num at h
    linarith
  have h1 : d e01 + d e12 = 0 := by
    have h := hsum_d 1
    simp only [e01, e12, e23, e34, e40, Sym2.mem_iff] at h
    norm_num at h
    linarith
  have h2 : d e12 + d e23 = 0 := by
    have h := hsum_d 2
    simp only [e01, e12, e23, e34, e40, Sym2.mem_iff] at h
    norm_num at h
    linarith
  have h3 : d e23 + d e34 = 0 := by
    have h := hsum_d 3
    simp only [e01, e12, e23, e34, e40, Sym2.mem_iff] at h
    norm_num at h
    linarith
  have h4 : d e34 + d e40 = 0 := by
    have h := hsum_d 4
    simp only [e01, e12, e23, e34, e40, Sym2.mem_iff] at h
    norm_num at h
    linarith
  ext e
  simp only [Pi.zero_apply]
  have he_mem : e ∈ ({e01, e12, e23, e34, e40} : Finset (cycleGraph 5).edgeSet) :=
    huniv ▸ Finset.mem_univ e
  simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
  rcases he_mem with rfl | rfl | rfl | rfl | rfl <;> linarith

/-- `c5HalfBMatching` is not an integer vector in `intPoints (cycleGraph 5).edgeSet`. -/
theorem c5HalfBMatching_notMem_intPoints :
    c5HalfBMatching ∉ intPoints (cycleGraph 5).edgeSet := by
  have h1eq : (1 : Fin 5 → ℝ) = fun _ : Fin 5 ↦ ((1 : ℕ) : ℝ) := by
    ext
    simp
  have hext :
      c5HalfBMatching ∈
        (fractionalBMatchingPolytope (cycleGraph 5) (fun _ : Fin 5 ↦ ((1 : ℕ) : ℝ))).extremePoints
          ℝ := by
    rw [← h1eq]
    exact c5HalfBMatching_mem_extremePoints_fractionalBMatchingPolytope
  rw [mem_intPoints_iff_halfSupportGraph_eq_bot hext,
    halfSupportGraph_c5HalfBMatching]
  intro hbot
  have hadj : (cycleGraph 5).Adj 0 1 := by decide
  rw [hbot] at hadj
  exact hadj

/-- The total edge weight of `c5HalfBMatching` on `cycleGraph 5` equals `5 / 2`. -/
theorem sum_c5HalfBMatching :
    ∑ e : (cycleGraph 5).edgeSet, c5HalfBMatching e = 5 / 2 := by
  have hcard : Fintype.card (cycleGraph 5).edgeSet = 5 := by decide
  simp [Finset.sum_const, Finset.card_univ, hcard]
  norm_num

/-- `c5HalfBMatching` attains the maximum total edge weight `5 / 2` over
`fractionalBMatchingPolytope (cycleGraph 5) 1`. -/
theorem isMaxOn_sum_c5HalfBMatching :
    IsMaxOn (fun z : (cycleGraph 5).edgeSet → ℝ ↦ ∑ e, z e)
      (fractionalBMatchingPolytope (cycleGraph 5) 1) c5HalfBMatching := by
  intro z hz
  change (∑ e, z e) ≤ ∑ e, c5HalfBMatching e
  rw [sum_c5HalfBMatching]
  have hshake := sum_incidentWeightSum (cycleGraph 5) z
  have hle5 : ∑ v : Fin 5, incidentWeightSum (cycleGraph 5) z v ≤ 5 :=
    (Finset.sum_le_sum fun v _ ↦ hz.2.2 v).trans_eq (by norm_num)
  linarith

/-- Every integer point `z ∈ (cycleGraph 5).fractionalBMatchingPolytope 1 ∩ intPoints _` has total
edge weight at most `2` (strictly below `5 / 2`). -/
theorem sum_le_two_of_mem_fractionalBMatchingPolytope_intPoints_cycleGraph_five
    {z : (cycleGraph 5).edgeSet → ℝ}
    (hz : z ∈ fractionalBMatchingPolytope (cycleGraph 5) 1)
    (hint : z ∈ intPoints (cycleGraph 5).edgeSet) :
    ∑ e : (cycleGraph 5).edgeSet, z e ≤ 2 := by
  have h01 := (isBMatching_of_mem_fractionalBMatchingPolytope_intPoints
    (G := cycleGraph 5) (b := fun _ ↦ 1) (by simpa [Pi.one_def] using hz) hint).1
  obtain ⟨k, hk⟩ := sum_int_of_forall_zero_or_one Finset.univ z fun e _ ↦ h01 e
  have hle : ∑ e : (cycleGraph 5).edgeSet, z e ≤ ∑ e, c5HalfBMatching e :=
    isMaxOn_sum_c5HalfBMatching hz
  rw [sum_c5HalfBMatching, ← hk] at hle
  rw [← hk]
  have hk5 : ((2 * k : ℤ) : ℝ) ≤ ((5 : ℤ) : ℝ) := by push_cast; linarith
  have hk_int : 2 * k ≤ 5 := Int.cast_le.mp hk5
  have hk_le2 : k ≤ 2 := by omega
  exact_mod_cast hk_le2

/-- Every integral `1`-matching `M` in `cycleGraph 5` has cardinality at most `2`, strictly less
than the fractional maximum `5 / 2` attained by `c5HalfBMatching`. -/
theorem card_le_two_of_isBMatching_cycleGraph_five
    {M : Finset (Sym2 (Fin 5))}
    (hM : IsBMatching (cycleGraph 5) (fun _ ↦ 1) (M : Set (Sym2 (Fin 5)))) :
    #M ≤ 2 ∧ (#M : ℝ) < ∑ e : (cycleGraph 5).edgeSet, c5HalfBMatching e := by
  have hMsub : M ⊆ (cycleGraph 5).edgeFinset :=
    (isBMatching_coe_iff (cycleGraph 5) _ M).mp hM |>.1
  have hz :
      edgeFinsetIndicator (cycleGraph 5) M ∈ fractionalBMatchingPolytope (cycleGraph 5) 1 := by
    simpa [Pi.one_def] using
      (isBMatching_coe_iff_edgeFinsetIndicator_mem (cycleGraph 5) (fun _ ↦ 1) hMsub).mp hM
  have hint : edgeFinsetIndicator (cycleGraph 5) M ∈ intPoints (cycleGraph 5).edgeSet := by
    rw [mem_intPoints_iff]
    intro e
    by_cases he : e.1 ∈ M
    · exact ⟨1, by simp [he]⟩
    · exact ⟨0, by simp [he]⟩
  have hsum_eq :
      ∑ e : (cycleGraph 5).edgeSet, edgeFinsetIndicator (cycleGraph 5) M e = (#M : ℝ) := by
    simp only [edgeFinsetIndicator_apply, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun (e : (cycleGraph 5).edgeSet) _ ↦ e.1)
      (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun e he ↦ ⟨⟨e, (cycleGraph 5).mem_edgeFinset.mp (hMsub he)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
  have hle2 : (#M : ℝ) ≤ 2 :=
    hsum_eq ▸ sum_le_two_of_mem_fractionalBMatchingPolytope_intPoints_cycleGraph_five hz hint
  refine ⟨by exact_mod_cast hle2, ?_⟩
  rw [sum_c5HalfBMatching]
  linarith

/-- Combined `cycleGraph 5` benchmark witness: `c5HalfBMatching` is a non-integral extreme point of
`fractionalBMatchingPolytope (cycleGraph 5) 1` attaining maximum total weight `5 / 2`, while every
integral `1`-matching in `cycleGraph 5` has cardinality at most `2 < 5 / 2`. -/
private theorem exists_c5_fractionalBMatching_witness :
    c5HalfBMatching ∈ (fractionalBMatchingPolytope (cycleGraph 5) 1).extremePoints ℝ ∧
      c5HalfBMatching ∉ intPoints (cycleGraph 5).edgeSet ∧
      ∑ e : (cycleGraph 5).edgeSet, c5HalfBMatching e = 5 / 2 ∧
      IsMaxOn (fun z : (cycleGraph 5).edgeSet → ℝ ↦ ∑ e, z e)
        (fractionalBMatchingPolytope (cycleGraph 5) 1) c5HalfBMatching ∧
      ∀ M : Finset (Sym2 (Fin 5)),
        IsBMatching (cycleGraph 5) (fun _ ↦ 1) (M : Set (Sym2 (Fin 5))) →
          #M ≤ 2 ∧ (#M : ℝ) < ∑ e : (cycleGraph 5).edgeSet, c5HalfBMatching e :=
  ⟨c5HalfBMatching_mem_extremePoints_fractionalBMatchingPolytope,
    c5HalfBMatching_notMem_intPoints,
    sum_c5HalfBMatching,
    isMaxOn_sum_c5HalfBMatching,
    fun _ hM ↦ card_le_two_of_isBMatching_cycleGraph_five hM⟩

end CycleGraphFiveWitness

end PaperLib.SimpleGraph
