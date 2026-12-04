module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteTripartiteHypergraph
public import PaperLib.Combinatorics.HypergraphMatching.FractionalDuality
public import PaperLib.Combinatorics.Hypergraph.CodegreeTuran
public import PaperLib.Combinatorics.Hypergraph.Uniform

import Mathlib.Tactic.Linarith

/-!
# Pair Codegrees, Edge Codegree Extrema, and $d$-Fullness for Uniform Hypergraphs

This module develops shadow-graph and link-graph bridges, pair neighborhoods, per-edge codegree
extrema, `d`-fullness, and the greedy `(d + 1)`-full subhypergraph theorem for finite `r`- and
`3`-uniform hypergraphs over `TauCeti.UniformHypergraph`:

1. **Shadow and link graph bridges**: `mem_shadow_iff_shadowGraph_adj`,
   `mem_shadowHypergraph_edges_iff_shadowGraph_adj`, `card_edgeFinset_shadowGraph`, and
   `linkGraph_le_shadowGraph`.
2. **Pair neighborhoods and edge codegree bounds**: `pairNeighborhood`, `edgeMinCodegree`, and
   `edgeMaxCodegree`, together with `card_pairNeighborhood_eq_codegree`,
   `edgeMinCodegree_le_codegree`, `le_edgeMinCodegree_iff`, `codegree_le_edgeMaxCodegree`,
   `edgeMaxCodegree_le_iff`, and `edgeMaxCodegree_le_maxPairCodegree`.
3. **Fullness**: `IsDFull`, `isDFull_def`, `isDFull_iff`, `IsDFull.mono`, `isDFull_zero`,
   `isDFull_empty`, and `isDFull_three_iff_shadowGraph`.
4. **Greedy `(d + 1)`-full subhypergraphs**: `exists_isDFull_subgraph`, proving that every
   `r`-uniform hypergraph `H` contains a `(d + 1)`-full subhypergraph `H'` with
   `#H.edges ≤ #H'.edges + d * #H.shadow`, and `card_edges_le_of_forall_isDFull`.
5. **Non-vacuity and separation witnesses**: explicit `0`-axiom witnesses on `complete 3 (Fin 4)`,
   `complete 3 (Fin 5)`, and `empty 3 (Fin 4)`.

## Main declarations

- `TauCeti.UniformHypergraph.mem_shadow_iff_shadowGraph_adj`, `card_edgeFinset_shadowGraph`,
  `linkGraph_le_shadowGraph`
- `TauCeti.UniformHypergraph.pairNeighborhood`, `edgeMinCodegree`, `edgeMaxCodegree`
- `TauCeti.UniformHypergraph.IsDFull`, `isDFull_three_iff_shadowGraph`
- `TauCeti.UniformHypergraph.exists_isDFull_subgraph`, `card_edges_le_of_forall_isDFull`
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Shadow and link graph bridges -/

section ShadowBridge

variable {V : Type*} [DecidableEq V]

/-- For a `3`-uniform hypergraph `H`, a pair `{u, v}` belongs to `H.shadow` if and only if
`u` and `v` are adjacent in `H.shadowGraph`. -/
lemma mem_shadow_iff_shadowGraph_adj {H : UniformHypergraph 3 V} {u v : V} :
    ({u, v} : Finset V) ∈ H.shadow ↔ H.shadowGraph.Adj u v := by
  rw [mem_shadow_iff (by decide : 1 ≤ 3), shadowGraph_adj]
  constructor
  · rintro ⟨hcard, e, he, hsub⟩
    have huv : u ≠ v := by
      rintro rfl
      simp at hcard
    exact ⟨huv, e, he, hsub⟩
  · rintro ⟨huv, e, he, hsub⟩
    exact ⟨card_pair huv, e, he, hsub⟩

/-- For a `3`-uniform hypergraph `H`, `{u, v}` is an edge of `H.shadowHypergraph` if and only
if `u` and `v` are adjacent in `H.shadowGraph`. -/
lemma mem_shadowHypergraph_edges_iff_shadowGraph_adj {H : UniformHypergraph 3 V} {u v : V} :
    ({u, v} : Finset V) ∈ H.shadowHypergraph.edges ↔ H.shadowGraph.Adj u v := by
  rw [edges_shadowHypergraph H]
  exact mem_shadow_iff_shadowGraph_adj

/-- The number of edges of the shadow simple graph `H.shadowGraph` equals `#H.shadow`. -/
theorem card_edgeFinset_shadowGraph [Fintype V] (H : UniformHypergraph 3 V)
    [DecidableRel H.shadowGraph.Adj] :
    #(H.shadowGraph).edgeFinset = #H.shadow := by
  refine card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rw [Sym2.toFinset_mk_eq]
    exact mem_shadow_iff_shadowGraph_adj.mpr he
  · intro e₁ he₁ e₂ he₂ hEq
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₁ he₂
    rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
    have hne1 : a₁ ≠ b₁ := he₁.ne
    rw [Sym2.eq_iff]
    have ha1 : a₁ ∈ ({a₂, b₂} : Finset V) := hEq ▸ by simp
    have hb1 : b₁ ∈ ({a₂, b₂} : Finset V) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at ha1 hb1
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
    · exact absurd rfl hne1
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne1
  · intro s hs
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (card_eq_of_mem_shadow hs)
    refine ⟨s(a, b), ?_, Sym2.toFinset_mk_eq⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact mem_shadow_iff_shadowGraph_adj.mp hs

/-- Every vertex link graph `H.linkGraph v` is a subgraph of `H.shadowGraph`. -/
theorem linkGraph_le_shadowGraph (H : UniformHypergraph 3 V) (v : V) :
    H.linkGraph v ≤ H.shadowGraph := by
  intro a b hab
  rw [linkGraph_adj] at hab
  rw [shadowGraph_adj]
  refine ⟨hab.1, {v, a, b}, hab.2, ?_⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> simp

end ShadowBridge

/-! ### Pair neighborhoods and per-edge codegree extrema -/

section PairNeighborhoodAndEdgeCodegree

variable {V : Type*}

/-- The pair neighborhood `N_H(u, v) = {w ∈ V | w ≠ u, w ≠ v, {u, v, w} ∈ H.edges}` in a
`3`-uniform hypergraph `H`. -/
def pairNeighborhood [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V) (u v : V) :
    Finset V :=
  Finset.univ.filter fun w ↦ w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset V) ∈ H.edges

/-- Definitional unfolding of `H.pairNeighborhood u v`. -/
lemma pairNeighborhood_def [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V) (u v : V) :
    H.pairNeighborhood u v =
      Finset.univ.filter fun w ↦ w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset V) ∈ H.edges :=
  rfl

/-- Membership characterization for `H.pairNeighborhood u v`. -/
@[simp, grind =]
lemma mem_pairNeighborhood_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    {u v w : V} :
    w ∈ H.pairNeighborhood u v ↔ w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset V) ∈ H.edges := by
  simp [pairNeighborhood_def]

/-- The pair neighborhood of a diagonal pair `(u, u)` is empty. -/
@[simp]
lemma pairNeighborhood_self [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V) (u : V) :
    H.pairNeighborhood u u = ∅ := by
  ext w
  simp only [mem_pairNeighborhood_iff, Finset.notMem_empty, iff_false, not_and]
  intro hwu _ hmem
  have hcard := H.edge_card ({u, u, w} : Finset V) hmem
  have hle : #({u, u, w} : Finset V) ≤ 2 := by
    rw [insert_eq_of_mem (by simp)]
    exact (card_pair hwu.symm).le
  omega

/-- For distinct vertices `u ≠ v`, `H.pairNeighborhood u v` coincides with
`H.neighborhood {u, v}`. -/
lemma pairNeighborhood_eq_neighborhood [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V)
    {u v : V} (huv : u ≠ v) :
    H.pairNeighborhood u v = H.neighborhood {u, v} := by
  ext w
  rw [mem_pairNeighborhood_iff, mem_neighborhood_iff_insert (by decide : 1 ≤ 3) (card_pair huv)]
  have hinsert : insert w ({u, v} : Finset V) = {u, v, w} := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  rw [hinsert, mem_insert, mem_singleton]
  simp only [not_or, and_assoc]

/-- For distinct vertices `u ≠ v`, `#(H.pairNeighborhood u v) = H.codegree {u, v}`. -/
theorem card_pairNeighborhood_eq_codegree [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V)
    {u v : V} (huv : u ≠ v) :
    #(H.pairNeighborhood u v) = H.codegree {u, v} := by
  rw [pairNeighborhood_eq_neighborhood H huv,
    card_neighborhood_eq_codegree (by decide : 1 ≤ 3) (card_pair huv)]

/-- The minimum pair codegree `δ₂(e)` among all `2`-element subsets of `e` (`0` if `#e < 2`). -/
def edgeMinCodegree [DecidableEq V] (H : UniformHypergraph 3 V) (e : Finset V) : ℕ :=
  if h : (e.powersetCard 2).Nonempty then
    ((e.powersetCard 2).image H.codegree).min' (h.image H.codegree)
  else 0

/-- Definitional unfolding of `H.edgeMinCodegree e`. -/
lemma edgeMinCodegree_def [DecidableEq V] (H : UniformHypergraph 3 V) (e : Finset V) :
    H.edgeMinCodegree e =
      if h : (e.powersetCard 2).Nonempty then
        ((e.powersetCard 2).image H.codegree).min' (h.image H.codegree)
      else 0 :=
  rfl

/-- If `#e < 2`, then `H.edgeMinCodegree e = 0`. -/
lemma edgeMinCodegree_eq_zero_of_card_lt [DecidableEq V] (H : UniformHypergraph 3 V)
    {e : Finset V} (he : #e < 2) :
    H.edgeMinCodegree e = 0 := by
  have hempty : e.powersetCard 2 = ∅ := powersetCard_eq_empty.mpr he
  rw [edgeMinCodegree_def, hempty, dite_eq_right (notMem_empty _ ·.choose_spec)]

/-- Every `2`-element subset `p ⊆ e` satisfies `H.edgeMinCodegree e ≤ H.codegree p`. -/
theorem edgeMinCodegree_le_codegree [DecidableEq V] (H : UniformHypergraph 3 V) {e p : Finset V}
    (hpe : p ⊆ e) (hp2 : #p = 2) :
    H.edgeMinCodegree e ≤ H.codegree p := by
  have hp : p ∈ e.powersetCard 2 := mem_powersetCard.mpr ⟨hpe, hp2⟩
  have hne : (e.powersetCard 2).Nonempty := ⟨p, hp⟩
  rw [edgeMinCodegree_def, dite_eq_left hne]
  exact min'_le _ _ (mem_image_of_mem H.codegree hp)

/-- When `2 ≤ #e`, `m ≤ H.edgeMinCodegree e` if and only if `m ≤ H.codegree p` for every
`2`-element subset `p ⊆ e`. -/
theorem le_edgeMinCodegree_iff [DecidableEq V] {H : UniformHypergraph 3 V} {e : Finset V}
    (he : 2 ≤ #e) {m : ℕ} :
    m ≤ H.edgeMinCodegree e ↔ ∀ p : Finset V, p ⊆ e → #p = 2 → m ≤ H.codegree p := by
  constructor
  · intro hm p hpe hp2
    exact hm.trans (H.edgeMinCodegree_le_codegree hpe hp2)
  · intro hall
    obtain ⟨p, hp⟩ := powersetCard_nonempty.mpr he
    have hne : (e.powersetCard 2).Nonempty := ⟨p, hp⟩
    rw [edgeMinCodegree_def, dite_eq_left hne]
    refine le_min' _ _ _ fun c hc ↦ ?_
    rcases mem_image.mp hc with ⟨q, hq, rfl⟩
    rcases mem_powersetCard.mp hq with ⟨hqe, hq2⟩
    exact hall q hqe hq2

/-- The maximum pair codegree `Δ₂(e)` among all `2`-element subsets of `e` (`0` if `#e < 2`). -/
def edgeMaxCodegree [DecidableEq V] (H : UniformHypergraph 3 V) (e : Finset V) : ℕ :=
  (e.powersetCard 2).sup H.codegree

/-- Definitional unfolding of `H.edgeMaxCodegree e`. -/
lemma edgeMaxCodegree_def [DecidableEq V] (H : UniformHypergraph 3 V) (e : Finset V) :
    H.edgeMaxCodegree e = (e.powersetCard 2).sup H.codegree :=
  rfl

/-- Every `2`-element subset `p ⊆ e` satisfies `H.codegree p ≤ H.edgeMaxCodegree e`. -/
theorem codegree_le_edgeMaxCodegree [DecidableEq V] (H : UniformHypergraph 3 V) {e p : Finset V}
    (hpe : p ⊆ e) (hp2 : #p = 2) :
    H.codegree p ≤ H.edgeMaxCodegree e := by
  rw [edgeMaxCodegree_def]
  exact Finset.le_sup (f := H.codegree) (mem_powersetCard.mpr ⟨hpe, hp2⟩)

/-- `H.edgeMaxCodegree e ≤ m` if and only if `H.codegree p ≤ m` for every `2`-element subset
`p ⊆ e`. -/
theorem edgeMaxCodegree_le_iff [DecidableEq V] {H : UniformHypergraph 3 V} {e : Finset V}
    {m : ℕ} :
    H.edgeMaxCodegree e ≤ m ↔ ∀ p : Finset V, p ⊆ e → #p = 2 → H.codegree p ≤ m := by
  rw [edgeMaxCodegree_def, Finset.sup_le_iff]
  constructor
  · intro h p hpe hp2
    exact h p (mem_powersetCard.mpr ⟨hpe, hp2⟩)
  · intro h p hp
    rcases mem_powersetCard.mp hp with ⟨hpe, hp2⟩
    exact h p hpe hp2

/-- For every subset `e`, `H.edgeMaxCodegree e ≤ H.maxPairCodegree`. -/
theorem edgeMaxCodegree_le_maxPairCodegree [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (e : Finset V) :
    H.edgeMaxCodegree e ≤ H.maxPairCodegree := by
  refine edgeMaxCodegree_le_iff.mpr fun p _ hp2 ↦ ?_
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hp2
  exact H.codegree_pair_le_maxPairCodegree huv

/-- For every subset `e`, `H.edgeMinCodegree e ≤ H.edgeMaxCodegree e`. -/
theorem edgeMinCodegree_le_edgeMaxCodegree [DecidableEq V] (H : UniformHypergraph 3 V)
    (e : Finset V) :
    H.edgeMinCodegree e ≤ H.edgeMaxCodegree e := by
  by_cases he : 2 ≤ #e
  · obtain ⟨p, hp⟩ := powersetCard_nonempty.mpr he
    rcases mem_powersetCard.mp hp with ⟨hpe, hp2⟩
    exact (H.edgeMinCodegree_le_codegree hpe hp2).trans (H.codegree_le_edgeMaxCodegree hpe hp2)
  · rw [H.edgeMinCodegree_eq_zero_of_card_lt (Nat.lt_of_not_le he)]
    exact Nat.zero_le _

end PairNeighborhoodAndEdgeCodegree

/-! ### Fullness -/

section Fullness

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- An `r`-uniform hypergraph `H` is **`d`-full** if every shadow edge `s ∈ H.shadow` has
codegree at least `d`. -/
def IsDFull (H : UniformHypergraph r V) (d : ℕ) : Prop :=
  ∀ s ∈ H.shadow, d ≤ H.codegree s

/-- Definitional unfolding of `H.IsDFull d`. -/
lemma isDFull_def (H : UniformHypergraph r V) (d : ℕ) :
    H.IsDFull d = ∀ s ∈ H.shadow, d ≤ H.codegree s :=
  rfl

/-- Logical characterization of `H.IsDFull d`. -/
lemma isDFull_iff {H : UniformHypergraph r V} {d : ℕ} :
    H.IsDFull d ↔ ∀ s ∈ H.shadow, d ≤ H.codegree s :=
  Iff.rfl

/-- Downward monotonicity of `d`-fullness in the parameter `d`. -/
lemma IsDFull.mono {H : UniformHypergraph r V} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hH : H.IsDFull d₂) :
    H.IsDFull d₁ :=
  fun s hs ↦ hd.trans (hH s hs)

/-- Every `r`-uniform hypergraph is `0`-full. -/
@[simp]
lemma isDFull_zero (H : UniformHypergraph r V) : H.IsDFull 0 :=
  fun _ _ ↦ Nat.zero_le _

/-- The empty `r`-uniform hypergraph is `d`-full for every `d`. -/
@[simp]
lemma isDFull_empty (d : ℕ) : (empty r V).IsDFull d := by
  intro s hs
  simp at hs

/-- For a `3`-uniform hypergraph `H`, `H.IsDFull d` if and only if every edge `{u, v}` of
`H.shadowGraph` has codegree at least `d`. -/
theorem isDFull_three_iff_shadowGraph {H : UniformHypergraph 3 V} {d : ℕ} :
    H.IsDFull d ↔ ∀ u v : V, H.shadowGraph.Adj u v → d ≤ H.codegree {u, v} := by
  constructor
  · intro h u v hadj
    exact h {u, v} (mem_shadow_iff_shadowGraph_adj.mpr hadj)
  · intro h s hs
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (card_eq_of_mem_shadow hs)
    exact h u v (mem_shadow_iff_shadowGraph_adj.mp hs)

end Fullness

/-! ### Greedy `(d + 1)`-full subhypergraph theorem -/

section GreedyFullSubgraph

private lemma exists_isDFull_subgraph_aux {r : ℕ} {V : Type*} [DecidableEq V] (d : ℕ) :
    ∀ n : ℕ, ∀ H : UniformHypergraph r V, #H.edges ≤ n →
      ∃ H' : UniformHypergraph r V,
        H'.edges ⊆ H.edges ∧ H'.IsDFull (d + 1) ∧ #H.edges ≤ #H'.edges + d * #H.shadow := by
  intro n
  induction n with
  | zero =>
      intro H hn
      have hempty : H.edges = ∅ := card_eq_zero.mp (Nat.le_zero.mp hn)
      refine ⟨H, Subset.rfl, ?_, Nat.le_add_right _ _⟩
      intro s hs
      rw [shadow_def, hempty, Finset.shadow_empty] at hs
      simp at hs
  | succ n ih =>
      intro H hn
      by_cases hfull : H.IsDFull (d + 1)
      · exact ⟨H, Subset.rfl, hfull, Nat.le_add_right _ _⟩
      · simp only [isDFull_iff, not_forall, not_le] at hfull
        rcases hfull with ⟨s, hs, hlt⟩
        have hcodeg_le : H.codegree s ≤ d := Nat.lt_succ_iff.mp hlt
        obtain ⟨e₀, he₀, x, _, rfl⟩ := mem_shadow_iff_exists_erase.mp hs
        have hpos : 1 ≤ H.codegree (e₀.erase x) := by
          rw [codegree_def, Finset.one_le_card]
          exact ⟨e₀, mem_filter.mpr ⟨he₀, erase_subset _ _⟩⟩
        let H₁ : UniformHypergraph r V :=
          ⟨H.edges.filter fun e ↦ ¬ e₀.erase x ⊆ e,
            fun e he ↦ H.edge_card e (mem_filter.mp he).1⟩
        have hH₁_sub : H₁.edges ⊆ H.edges := filter_subset _ _
        have hpart : H₁.edges.card + H.codegree (e₀.erase x) = #H.edges := by
          dsimp only [H₁]
          rw [codegree_def]
          simpa only [not_not] using
            Finset.card_filter_add_card_filter_not (s := H.edges) (p := fun e ↦ ¬ e₀.erase x ⊆ e)
        have hH₁_lt : #H₁.edges ≤ n := by omega
        obtain ⟨H', hH'_sub, hH'_full, hH'_card⟩ := ih H₁ hH₁_lt
        have hnot_mem : e₀.erase x ∉ H₁.shadow := by
          intro hmem
          obtain ⟨e, he, y, _, hy⟩ := mem_shadow_iff_exists_erase.mp hmem
          have hsub : e₀.erase x ⊆ e := hy ▸ erase_subset y e
          exact (mem_filter.mp he).2 hsub
        have hshad_sub : H₁.shadow ⊆ H.shadow.erase (e₀.erase x) := by
          intro t ht
          exact mem_erase.mpr ⟨fun hEq ↦ hnot_mem (hEq ▸ ht), shadow_mono hH₁_sub ht⟩
        have hshad_card : #H₁.shadow + 1 ≤ #H.shadow := by
          have hle := card_le_card hshad_sub
          rw [card_erase_of_mem hs] at hle
          have hs_pos : 1 ≤ #H.shadow := Finset.one_le_card.mpr ⟨_, hs⟩
          omega
        refine ⟨H', hH'_sub.trans hH₁_sub, hH'_full, ?_⟩
        calc
          #H.edges = #H₁.edges + H.codegree (e₀.erase x) := hpart.symm
          _ ≤ (#H'.edges + d * #H₁.shadow) + d := Nat.add_le_add hH'_card hcodeg_le
          _ = #H'.edges + d * (#H₁.shadow + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
          _ ≤ #H'.edges + d * #H.shadow :=
            Nat.add_le_add_left (Nat.mul_le_mul_left d hshad_card) _

/-- Every `r`-uniform hypergraph `H` contains a `(d + 1)`-full subhypergraph `H'` with
`#H.edges ≤ #H'.edges + d * #H.shadow`. -/
theorem exists_isDFull_subgraph {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (d : ℕ) :
    ∃ H' : UniformHypergraph r V,
      H'.edges ⊆ H.edges ∧ H'.IsDFull (d + 1) ∧ #H.edges ≤ #H'.edges + d * #H.shadow :=
  exists_isDFull_subgraph_aux d (#H.edges) H le_rfl

/-- If every `(d + 1)`-full subhypergraph `H'` of `H` has at most `M` edges, then
`#H.edges ≤ d * #H.shadow + M`. -/
theorem card_edges_le_of_forall_isDFull {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (d M : ℕ)
    (hbound : ∀ H' : UniformHypergraph r V, H'.edges ⊆ H.edges → H'.IsDFull (d + 1) →
      #H'.edges ≤ M) :
    #H.edges ≤ d * #H.shadow + M := by
  obtain ⟨H', hsub, hfull, hcard⟩ := H.exists_isDFull_subgraph d
  have hM := hbound H' hsub hfull
  omega

end GreedyFullSubgraph

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witnesses for `IsDFull` on `complete 3 (Fin 4)`,
`complete 3 (Fin 5)`, and `empty 3 (Fin 4)`. -/
theorem exists_isDFull_and_not_isDFull_complete :
    (complete 3 (Fin 4)).IsDFull 2 ∧
      ¬ (complete 3 (Fin 4)).IsDFull 3 ∧
      (complete 3 (Fin 5)).IsDFull 3 ∧
      ¬ (complete 3 (Fin 5)).IsDFull 4 ∧
      (empty 3 (Fin 4)).IsDFull 5 := by
  refine ⟨?_, ?_, ?_, ?_, isDFull_empty 5⟩
  · intro s hs
    have hs2 := card_eq_of_mem_shadow hs
    rw [codegree_complete (by decide : 2 ≤ 3) hs2]
    simp only [Fintype.card_fin]
    decide
  · intro h
    have hs : ({0, 1} : Finset (Fin 4)) ∈ (complete 3 (Fin 4)).shadow := by
      rw [mem_shadow_iff (by decide : 1 ≤ 3)]
      refine ⟨by decide, {0, 1, 2}, ?_, fun x hx ↦ ?_⟩
      · rw [mem_edges_complete]
        decide
      · simp only [mem_insert, mem_singleton] at hx ⊢
        tauto
    have hc := h {0, 1} hs
    rw [codegree_complete (by decide : 2 ≤ 3) (by decide : #({0, 1} : Finset (Fin 4)) = 2)] at hc
    simp only [Fintype.card_fin] at hc
    exact absurd hc (by decide)
  · intro s hs
    have hs2 := card_eq_of_mem_shadow hs
    rw [codegree_complete (by decide : 2 ≤ 3) hs2]
    simp only [Fintype.card_fin]
    decide
  · intro h
    have hs : ({0, 1} : Finset (Fin 5)) ∈ (complete 3 (Fin 5)).shadow := by
      rw [mem_shadow_iff (by decide : 1 ≤ 3)]
      refine ⟨by decide, {0, 1, 2}, ?_, fun x hx ↦ ?_⟩
      · rw [mem_edges_complete]
        decide
      · simp only [mem_insert, mem_singleton] at hx ⊢
        tauto
    have hc := h {0, 1} hs
    rw [codegree_complete (by decide : 2 ≤ 3) (by decide : #({0, 1} : Finset (Fin 5)) = 2)] at hc
    simp only [Fintype.card_fin] at hc
    exact absurd hc (by decide)

/-- Non-vacuity witnesses for `pairNeighborhood`, `edgeMinCodegree`, and `edgeMaxCodegree` on
`complete 3 (Fin 4)`. -/
theorem exists_pairNeighborhood_and_edgeCodegree_witnesses :
    #((complete 3 (Fin 4)).pairNeighborhood 0 1) = 2 ∧
      (complete 3 (Fin 4)).edgeMinCodegree {0, 1, 2} = 2 ∧
      (complete 3 (Fin 4)).edgeMaxCodegree {0, 1, 2} = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_pairNeighborhood_eq_codegree _ (by decide : (0 : Fin 4) ≠ 1),
      codegree_complete (by decide : 2 ≤ 3) (by decide : #({0, 1} : Finset (Fin 4)) = 2)]
    simp only [Fintype.card_fin]
    decide
  · apply le_antisymm
    · refine ((complete 3 (Fin 4)).edgeMinCodegree_le_codegree (fun x hx ↦ ?_)
        (by decide : #({0, 1} : Finset (Fin 4)) = 2)).trans ?_
      · simp only [mem_insert, mem_singleton] at hx ⊢
        tauto
      · rw [codegree_complete (by decide : 2 ≤ 3) (by decide : #({0, 1} : Finset (Fin 4)) = 2)]
        simp only [Fintype.card_fin]
        decide
    · refine (le_edgeMinCodegree_iff (by decide : 2 ≤ #({0, 1, 2} : Finset (Fin 4)))).mpr
        fun p _ hp2 ↦ ?_
      rw [codegree_complete (by decide : 2 ≤ 3) hp2]
      simp only [Fintype.card_fin]
      decide
  · apply le_antisymm
    · refine edgeMaxCodegree_le_iff.mpr fun p _ hp2 ↦ ?_
      rw [codegree_complete (by decide : 2 ≤ 3) hp2]
      simp only [Fintype.card_fin]
      decide
    · have hle := (complete 3 (Fin 4)).codegree_le_edgeMaxCodegree
        (e := ({0, 1, 2} : Finset (Fin 4))) (p := ({0, 1} : Finset (Fin 4)))
        (fun x hx ↦ by simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
        (by decide : #({0, 1} : Finset (Fin 4)) = 2)
      rw [codegree_complete (by decide : 2 ≤ 3) (by decide : #({0, 1} : Finset (Fin 4)) = 2)] at hle
      simp only [Fintype.card_fin] at hle
      exact (by decide : 2 ≤ (4 - 2).choose (3 - 2)).trans hle

end Witnesses

end TauCeti.UniformHypergraph
