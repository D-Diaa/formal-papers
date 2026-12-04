module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Rat.Floor

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Bipartite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Erdős–Sachs–Cranston High-Girth Regular Bipartite Graphs

This module develops metric-ball cardinality bounds in degree-bounded graphs, the bipartite
`2`-for-`1` edge-swap operation preserving bipartition and extended girth, and the constructive
Erdős–Sachs–Cranston existence theorem for `k`-regular bipartite graphs of prescribed girth:

1. **Metric-ball bounds (`SimpleGraph.card_edist_le_le_sum_pow`,
   `SimpleGraph.mul_card_edist_le_le_pow_sub_one`)**:
   in a finite simple graph of maximum degree at most `k` where a root vertex `v₀` has degree at
   most `k - 1`, the closed extended-metric ball of radius `r` around `v₀` has cardinality at most
   `∑ i ∈ Finset.range (r + 1), (k - 1) ^ i`, and when `3 ≤ k`, multiplying by `k - 2` gives at
   most `(k - 1) ^ (r + 1) - 1`.
2. **Bipartite `2`-for-`1` edge swap (`SimpleGraph.bipartiteEdgeSwap`)**:
   given vertices `x_l, y_l, x_h, y_h`, removing `s(x_h, y_h)` and adding `s(x_l, y_h)` and
   `s(y_l, x_h)` preserves any bipartition `(X, Y)` with `x_l, x_h ∈ X` and `y_l, y_h ∈ Y`,
   increments the degrees of `x_l` and `y_l` by `1` while preserving all other degrees, and
   preserves `g ≤ egirth` whenever `x_l, y_l` are at extended distance at least `g - 1` from both
   `x_h` and `y_h`.
3. **Erdős–Sachs–Cranston existence theorems
   (`SimpleGraph.exists_isRegularOfDegree_isBipartite_le_egirth`,
   `SimpleGraph.exists_isRegularOfDegree_isBipartite_le_girth_ceil`,
   `SimpleGraph.exists_threeRegular_isBipartite_three_le_girth_witness`)**:
   starting from `cycleGraph (2 * n)` at `k = 2` and inductively augmenting a `(k - 1)`-regular
   spanning subgraph via single-edge additions and `bipartiteEdgeSwap` steps, whenever
   `3 ≤ g ≤ n` and `(k - 2) * n ≥ 3 * (k - 1) ^ (g - 1)` (for `k ≥ 3`), there exists a
   connected `k`-regular bipartite non-acyclic simple graph on `2 * n` vertices of girth at
   least `g`.

## Main declarations

- `SimpleGraph.card_edist_le_le_sum_pow`, `SimpleGraph.mul_card_edist_le_le_pow_sub_one`:
  metric-ball cardinality upper bounds around a degree-deficient vertex.
- `SimpleGraph.bipartiteEdgeSwap`, `SimpleGraph.bipartiteEdgeSwap_def`,
  `SimpleGraph.bipartiteEdgeSwap_adj`, `SimpleGraph.IsBipartiteWith.bipartiteEdgeSwap`,
  `SimpleGraph.bipartiteEdgeSwap_degree_xl`, `SimpleGraph.bipartiteEdgeSwap_degree_yl`,
  `SimpleGraph.bipartiteEdgeSwap_degree_xh`, `SimpleGraph.bipartiteEdgeSwap_degree_yh`,
  `SimpleGraph.bipartiteEdgeSwap_degree_of_notMem`, `SimpleGraph.le_egirth_bipartiteEdgeSwap`:
  bipartite `2`-for-`1` edge swap and its bipartition, degree, and extended-girth properties.
- `SimpleGraph.exists_isRegularOfDegree_isBipartite_le_egirth`,
  `SimpleGraph.exists_isRegularOfDegree_isBipartite_le_girth_ceil`,
  `SimpleGraph.exists_threeRegular_isBipartite_three_le_girth_witness`,
  `SimpleGraph.not_isBipartite_complete_fin_three`:
  existence of `k`-regular bipartite graphs on `2 * n` vertices of girth at least `g`, together
  with concrete positive and negative `[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section MetricBall

private lemma card_edist_eq_le_pow {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    {v₀ : V} {k : ℕ} (hk : 2 ≤ k) (hv₀ : G.degree v₀ ≤ k - 1)
    (hmax : ∀ v : V, G.degree v ≤ k) :
    ∀ i : ℕ, #{v : V | G.edist v₀ v = (i : ℕ∞)} ≤ (k - 1) ^ i
  | 0 => by
    have hk1 : 1 ≤ k - 1 := Nat.le_sub_of_add_le hk
    have hset : (Finset.univ.filter fun v : V ↦ G.edist v₀ v = ((0 : ℕ) : ℕ∞)) = {v₀} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero,
        edist_eq_zero_iff, Finset.mem_singleton]
      exact eq_comm
    rw [hset, Finset.card_singleton, pow_zero]
  | 1 => by
    have hset : (Finset.univ.filter fun v : V ↦ G.edist v₀ v = ((1 : ℕ) : ℕ∞)) =
        G.neighborFinset v₀ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_one,
        edist_eq_one_iff_adj, mem_neighborFinset]
    rw [hset, card_neighborFinset_eq_degree, pow_one]
    exact hv₀
  | j + 2 => by
    classical
    let S : ℕ → Finset V := fun i ↦ Finset.univ.filter fun v : V ↦ G.edist v₀ v = (i : ℕ∞)
    have hsub : S (j + 2) ⊆
        (S (j + 1)).biUnion fun u ↦
          (G.neighborFinset u).filter fun w ↦ G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞) := by
      intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hw
      have hrev_len : p.reverse.length = j + 2 := by rw [Walk.length_reverse, hp]
      cases hrev : p.reverse with
      | nil =>
        rw [hrev, Walk.length_nil] at hrev_len
        omega
      | @cons _ u _ hadj q =>
        have hq_len : q.length = j + 1 := by
          rw [hrev, Walk.length_cons] at hrev_len
          omega
        have hu_le : G.edist v₀ u ≤ ((j + 1 : ℕ) : ℕ∞) := by
          simpa [hq_len] using q.reverse.edist_le
        have htri : G.edist v₀ w ≤ G.edist v₀ u + G.edist u w := SimpleGraph.edist_triangle
        have huw : G.edist u w = 1 := edist_eq_one_iff_adj.mpr hadj.symm
        have hu_ge : ((j + 1 : ℕ) : ℕ∞) ≤ G.edist v₀ u := by
          have hadd : ((j + 1 : ℕ) : ℕ∞) + 1 ≤ G.edist v₀ u + 1 := by
            calc ((j + 1 : ℕ) : ℕ∞) + 1
                = ((j + 2 : ℕ) : ℕ∞) := by norm_cast
              _ = G.edist v₀ w := hw.symm
              _ ≤ G.edist v₀ u + G.edist u w := htri
              _ = G.edist v₀ u + 1 := by rw [huw]
          exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hadd
        have hu_eq : G.edist v₀ u = ((j + 1 : ℕ) : ℕ∞) := le_antisymm hu_le hu_ge
        refine Finset.mem_biUnion.mpr ⟨u, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hu_eq]
        · simp only [Finset.mem_filter, mem_neighborFinset, hadj.symm, hw, and_self]
    have hfib : ∀ u ∈ S (j + 1),
        #((G.neighborFinset u).filter fun w ↦ G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞)) ≤ k - 1 := by
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨r, hr⟩ := exists_walk_of_edist_eq_coe hu
      have hrev_len : r.reverse.length = j + 1 := by rw [Walk.length_reverse, hr]
      cases hrev : r.reverse with
      | nil =>
        rw [hrev, Walk.length_nil] at hrev_len
        omega
      | @cons _ u_prev _ hadj' r' =>
        have hr'_len : r'.length = j := by
          rw [hrev, Walk.length_cons] at hrev_len
          omega
        have hup_le : G.edist v₀ u_prev ≤ (j : ℕ∞) := by
          simpa [hr'_len] using r'.reverse.edist_le
        have hup_ne : G.edist v₀ u_prev ≠ ((j + 2 : ℕ) : ℕ∞) := by
          intro heq
          rw [heq] at hup_le
          have hle : j + 2 ≤ j := Nat.cast_le.mp hup_le
          omega
        have hsub_erase :
            ((G.neighborFinset u).filter fun w ↦ G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞)) ⊆
              (G.neighborFinset u).erase u_prev := by
          intro w hw
          simp only [Finset.mem_filter, mem_neighborFinset] at hw
          refine Finset.mem_erase.mpr ⟨?_, (mem_neighborFinset G u w).mpr hw.1⟩
          rintro rfl
          exact hup_ne hw.2
        have hmem_nb : u_prev ∈ G.neighborFinset u := (mem_neighborFinset G u u_prev).mpr hadj'
        calc #((G.neighborFinset u).filter fun w ↦ G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞))
            ≤ #((G.neighborFinset u).erase u_prev) := Finset.card_le_card hsub_erase
          _ = G.degree u - 1 := by
            rw [Finset.card_erase_of_mem hmem_nb, card_neighborFinset_eq_degree]
          _ ≤ k - 1 := Nat.sub_le_sub_right (hmax u) 1
    have ih := card_edist_eq_le_pow hk hv₀ hmax (j + 1)
    calc #(Finset.univ.filter fun v : V ↦ G.edist v₀ v = ((j + 2 : ℕ) : ℕ∞))
        = #(S (j + 2)) := by simp only [S]
      _ ≤ #((S (j + 1)).biUnion fun u ↦
            (G.neighborFinset u).filter fun w ↦ G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞)) :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ S (j + 1),
            #((G.neighborFinset u).filter fun w ↦ G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞)) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S (j + 1), (k - 1) := Finset.sum_le_sum hfib
      _ = #(S (j + 1)) * (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (k - 1) ^ (j + 1) * (k - 1) := by
          have hih : #(S (j + 1)) ≤ (k - 1) ^ (j + 1) := by
            simpa only [S, Finset.filter_congr_decidable] using ih
          exact Nat.mul_le_mul_right (k - 1) hih
      _ = (k - 1) ^ (j + 2) := (pow_succ (k - 1) (j + 1)).symm

/-- In a finite simple graph of maximum degree at most `k` (`2 ≤ k`) where `G.degree v₀ ≤ k - 1`,
the number of vertices at extended distance at most `r` from `v₀` is at most
`∑ i ∈ Finset.range (r + 1), (k - 1) ^ i`. -/
theorem card_edist_le_le_sum_pow {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    {v₀ : V} {k : ℕ} (hk : 2 ≤ k) (hv₀ : G.degree v₀ ≤ k - 1)
    (hmax : ∀ v : V, G.degree v ≤ k) (r : ℕ) :
    #{v : V | G.edist v₀ v ≤ r} ≤ ∑ i ∈ Finset.range (r + 1), (k - 1) ^ i := by
  classical
  let S : ℕ → Finset V := fun i ↦ Finset.univ.filter fun v : V ↦ G.edist v₀ v = (i : ℕ∞)
  have hball : Finset.univ.filter (fun v : V ↦ G.edist v₀ v ≤ (r : ℕ∞)) =
      (Finset.range (r + 1)).biUnion S := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, S]
    refine ⟨fun hv ↦ ?_, fun ⟨i, hi, heq⟩ ↦ ?_⟩
    · have hne : G.edist v₀ v ≠ ⊤ := (hv.trans_lt (ENat.natCast_lt_top r)).ne
      have hcoe : ((G.edist v₀ v).toNat : ℕ∞) = G.edist v₀ v := ENat.natCast_toNat hne
      have hle : (G.edist v₀ v).toNat ≤ r := Nat.cast_le.mp (hcoe ▸ hv)
      exact ⟨(G.edist v₀ v).toNat, Nat.lt_succ_of_le hle, hcoe.symm⟩
    · rw [heq]
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp hi)
  have hdisj : (Finset.range (r + 1) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (Nat.cast_injective (hvi.symm.trans hvj))
  calc #{v : V | G.edist v₀ v ≤ r}
      = #(Finset.univ.filter fun v : V ↦ G.edist v₀ v ≤ (r : ℕ∞)) := rfl
    _ = #((Finset.range (r + 1)).biUnion S) := by rw [hball]
    _ = ∑ i ∈ Finset.range (r + 1), #(S i) := Finset.card_biUnion hdisj
    _ ≤ ∑ i ∈ Finset.range (r + 1), (k - 1) ^ i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa only [S, Finset.filter_congr_decidable] using
            card_edist_eq_le_pow hk hv₀ hmax i

private lemma geom_sum_mul_sub_one_add_one (x : ℕ) (hx : 1 ≤ x) (m : ℕ) :
    (∑ i ∈ Finset.range m, x ^ i) * (x - 1) + 1 = x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hassoc : ∀ a b c : ℕ, a + b + c = a + c + b := fun _ _ _ ↦ by omega
    rw [Finset.sum_range_succ, add_mul, hassoc, ih, pow_succ]
    calc x ^ m + x ^ m * (x - 1)
        = x ^ m * (1 + (x - 1)) := by ring
      _ = x ^ m * x := by rw [Nat.add_sub_of_le hx]

/-- In a finite simple graph of maximum degree at most `k` (`3 ≤ k`) where `G.degree v₀ ≤ k - 1`,
`(k - 2)` times the number of vertices at extended distance at most `r` from `v₀` is at most
`(k - 1) ^ (r + 1) - 1`. -/
theorem mul_card_edist_le_le_pow_sub_one {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    {v₀ : V} {k : ℕ} (hk : 3 ≤ k) (hv₀ : G.degree v₀ ≤ k - 1)
    (hmax : ∀ v : V, G.degree v ≤ k) (r : ℕ) :
    (k - 2) * #{v : V | G.edist v₀ v ≤ r} ≤ (k - 1) ^ (r + 1) - 1 := by
  have hsum := card_edist_le_le_sum_pow (Nat.le_of_succ_le hk) hv₀ hmax r
  have hgeom : (∑ i ∈ Finset.range (r + 1), (k - 1) ^ i) * (k - 2) + 1 = (k - 1) ^ (r + 1) :=
    geom_sum_mul_sub_one_add_one (k - 1) (by omega) (r + 1)
  calc (k - 2) * #{v : V | G.edist v₀ v ≤ r}
      ≤ (k - 2) * ∑ i ∈ Finset.range (r + 1), (k - 1) ^ i := Nat.mul_le_mul_left (k - 2) hsum
    _ = (∑ i ∈ Finset.range (r + 1), (k - 1) ^ i) * (k - 2) := mul_comm _ _
    _ = (k - 1) ^ (r + 1) - 1 := Nat.eq_sub_of_add_eq hgeom

end MetricBall

section BipartiteEdgeSwap

/-- Bipartite `2`-for-`1` edge swap on `H`: delete the edge `s(x_h, y_h)` and add the edges
`s(x_l, y_h)` and `s(y_l, x_h)`. -/
def bipartiteEdgeSwap {V : Type*} (H : SimpleGraph V) (x_l y_l x_h y_h : V) : SimpleGraph V :=
  (H.deleteEdges {s(x_h, y_h)}) ⊔ edge x_l y_h ⊔ edge y_l x_h

/-- Definitional expansion of `SimpleGraph.bipartiteEdgeSwap`. -/
lemma bipartiteEdgeSwap_def {V : Type*} (H : SimpleGraph V) (x_l y_l x_h y_h : V) :
    H.bipartiteEdgeSwap x_l y_l x_h y_h =
      (H.deleteEdges {s(x_h, y_h)}) ⊔ edge x_l y_h ⊔ edge y_l x_h := rfl

/-- Adjacency characterization for `SimpleGraph.bipartiteEdgeSwap`. -/
@[simp, grind =]
theorem bipartiteEdgeSwap_adj {V : Type*} (H : SimpleGraph V) (x_l y_l x_h y_h u v : V) :
    (H.bipartiteEdgeSwap x_l y_l x_h y_h).Adj u v ↔
      (H.Adj u v ∧ s(u, v) ≠ s(x_h, y_h)) ∨
        (s(u, v) = s(x_l, y_h) ∧ u ≠ v) ∨
        (s(u, v) = s(y_l, x_h) ∧ u ≠ v) := by
  rw [bipartiteEdgeSwap, sup_adj, sup_adj, deleteEdges_adj, Set.mem_singleton_iff,
    adj_edge, adj_edge]
  simp only [eq_comm (a := s(x_l, y_h)), eq_comm (a := s(y_l, x_h)), or_assoc]

/-- Decidability of adjacency for `SimpleGraph.bipartiteEdgeSwap`. -/
instance instDecidableRelBipartiteEdgeSwapAdj {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x_l y_l x_h y_h : V) :
    DecidableRel (H.bipartiteEdgeSwap x_l y_l x_h y_h).Adj :=
  fun u v ↦ decidable_of_iff' _ (bipartiteEdgeSwap_adj H x_l y_l x_h y_h u v)

/-- Performing `bipartiteEdgeSwap` with `x_l, x_h ∈ X` and `y_l, y_h ∈ Y` preserves
`IsBipartiteWith X Y`. -/
theorem IsBipartiteWith.bipartiteEdgeSwap {V : Type*} {H : SimpleGraph V} {x_l y_l x_h y_h : V}
    {X Y : Set V} (hbip : H.IsBipartiteWith X Y)
    (hxl : x_l ∈ X) (hyl : y_l ∈ Y) (hxh : x_h ∈ X) (hyh : y_h ∈ Y) :
    (H.bipartiteEdgeSwap x_l y_l x_h y_h).IsBipartiteWith X Y := by
  refine ⟨hbip.disjoint, fun u v huv ↦ ?_⟩
  rw [bipartiteEdgeSwap_adj] at huv
  rcases huv with ⟨hadj, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
  · exact hbip.mem_of_adj hadj
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hxl, hyh⟩
    · exact Or.inr ⟨hyh, hxl⟩
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨hyl, hxh⟩
    · exact Or.inl ⟨hxh, hyl⟩

/-- Under the standard distinctness and non-adjacency hypotheses, `bipartiteEdgeSwap` increases
the degree of `x_l` by `1`. -/
theorem bipartiteEdgeSwap_degree_xl {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {x_l y_l x_h y_h : V}
    (hxl_xh : x_l ≠ x_h) (hxl_yl : x_l ≠ y_l) (hxl_yh : x_l ≠ y_h)
    (hnadj : ¬ H.Adj x_l y_h) :
    (H.bipartiteEdgeSwap x_l y_l x_h y_h).degree x_l = H.degree x_l + 1 := by
  have hnb : (H.bipartiteEdgeSwap x_l y_l x_h y_h).neighborFinset x_l =
      insert y_h (H.neighborFinset x_l) := by
    ext w
    rw [mem_neighborFinset, bipartiteEdgeSwap_adj, Finset.mem_insert, mem_neighborFinset]
    constructor
    · rintro (⟨hadj, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩)
      · exact Or.inr hadj
      · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact Or.inl rfl
        · exact absurd h1 hxl_yh
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hxl_yl
        · exact absurd h1 hxl_xh
    · rintro (rfl | hadj)
      · exact Or.inr (Or.inl ⟨rfl, hxl_yh⟩)
      · refine Or.inl ⟨hadj, ?_⟩
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxl_xh h1
        · exact hxl_yh h1
  have hnot : y_h ∉ H.neighborFinset x_l := (mem_neighborFinset H x_l y_h).not.mpr hnadj
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hnot,
    card_neighborFinset_eq_degree]

/-- Under the standard distinctness and non-adjacency hypotheses, `bipartiteEdgeSwap` increases
the degree of `y_l` by `1`. -/
theorem bipartiteEdgeSwap_degree_yl {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {x_l y_l x_h y_h : V}
    (hyl_yh : y_l ≠ y_h) (hxl_yl : x_l ≠ y_l) (hyl_xh : y_l ≠ x_h)
    (hnadj : ¬ H.Adj y_l x_h) :
    (H.bipartiteEdgeSwap x_l y_l x_h y_h).degree y_l = H.degree y_l + 1 := by
  have hnb : (H.bipartiteEdgeSwap x_l y_l x_h y_h).neighborFinset y_l =
      insert x_h (H.neighborFinset y_l) := by
    ext w
    rw [mem_neighborFinset, bipartiteEdgeSwap_adj, Finset.mem_insert, mem_neighborFinset]
    constructor
    · rintro (⟨hadj, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩)
      · exact Or.inr hadj
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1.symm hxl_yl
        · exact absurd h1 hyl_yh
      · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact Or.inl rfl
        · exact absurd h1 hyl_xh
    · rintro (rfl | hadj)
      · exact Or.inr (Or.inr ⟨rfl, hyl_xh⟩)
      · refine Or.inl ⟨hadj, ?_⟩
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hyl_xh h1
        · exact hyl_yh h1
  have hnot : x_h ∉ H.neighborFinset y_l := (mem_neighborFinset H y_l x_h).not.mpr hnadj
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hnot,
    card_neighborFinset_eq_degree]

/-- Under the standard distinctness and adjacency hypotheses, `bipartiteEdgeSwap` preserves the
degree of `x_h`. -/
theorem bipartiteEdgeSwap_degree_xh {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {x_l y_l x_h y_h : V}
    (hxl_xh : x_l ≠ x_h) (hyl_xh : y_l ≠ x_h)
    (hadj : H.Adj x_h y_h) (hnadj : ¬ H.Adj y_l x_h) :
    (H.bipartiteEdgeSwap x_l y_l x_h y_h).degree x_h = H.degree x_h := by
  have hnb : (H.bipartiteEdgeSwap x_l y_l x_h y_h).neighborFinset x_h =
      insert y_l ((H.neighborFinset x_h).erase y_h) := by
    ext w
    rw [mem_neighborFinset, bipartiteEdgeSwap_adj, Finset.mem_insert, Finset.mem_erase,
      mem_neighborFinset]
    constructor
    · rintro (⟨hadj', hne⟩ | ⟨heq, _⟩ | ⟨heq, _⟩)
      · refine Or.inr ⟨fun hwy ↦ hne (hwy ▸ rfl), hadj'⟩
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1.symm hxl_xh
        · exact absurd h1 hadj.ne
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exact absurd h1.symm hyl_xh
        · exact Or.inl rfl
    · rintro (rfl | ⟨hwy, hadj'⟩)
      · exact Or.inr (Or.inr ⟨Sym2.eq_swap, hyl_xh.symm⟩)
      · refine Or.inl ⟨hadj', ?_⟩
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwy h2
        · exact hadj.ne h1
  have hmem : y_h ∈ H.neighborFinset x_h := (mem_neighborFinset H x_h y_h).mpr hadj
  have hnot : y_l ∉ (H.neighborFinset x_h).erase y_h := by
    intro h
    exact hnadj ((mem_neighborFinset H x_h y_l).mp (Finset.mem_of_mem_erase h)).symm
  have hpos : 1 ≤ H.degree x_h := hadj.degree_pos_left
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hnot,
    Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree]
  omega

/-- Under the standard distinctness and adjacency hypotheses, `bipartiteEdgeSwap` preserves the
degree of `y_h`. -/
theorem bipartiteEdgeSwap_degree_yh {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {x_l y_l x_h y_h : V}
    (hyl_yh : y_l ≠ y_h) (hxl_yh : x_l ≠ y_h)
    (hadj : H.Adj x_h y_h) (hnadj : ¬ H.Adj x_l y_h) :
    (H.bipartiteEdgeSwap x_l y_l x_h y_h).degree y_h = H.degree y_h := by
  have hnb : (H.bipartiteEdgeSwap x_l y_l x_h y_h).neighborFinset y_h =
      insert x_l ((H.neighborFinset y_h).erase x_h) := by
    ext w
    rw [mem_neighborFinset, bipartiteEdgeSwap_adj, Finset.mem_insert, Finset.mem_erase,
      mem_neighborFinset]
    constructor
    · rintro (⟨hadj', hne⟩ | ⟨heq, _⟩ | ⟨heq, _⟩)
      · refine Or.inr ⟨fun hwx ↦ hne (hwx ▸ Sym2.eq_swap), hadj'⟩
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exact absurd h1.symm hxl_yh
        · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1.symm hyl_yh
        · exact absurd h1 hadj.ne.symm
    · rintro (rfl | ⟨hwx, hadj'⟩)
      · exact Or.inr (Or.inl ⟨Sym2.eq_swap, hxl_yh.symm⟩)
      · refine Or.inl ⟨hadj', ?_⟩
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hadj.ne.symm h1
        · exact hwx h2
  have hmem : x_h ∈ H.neighborFinset y_h := (mem_neighborFinset H y_h x_h).mpr hadj.symm
  have hnot : x_l ∉ (H.neighborFinset y_h).erase x_h := by
    intro h
    exact hnadj ((mem_neighborFinset H y_h x_l).mp (Finset.mem_of_mem_erase h)).symm
  have hpos : 1 ≤ H.degree y_h := hadj.degree_pos_right
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hnot,
    Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree]
  omega

/-- Any vertex `v ∉ {x_l, y_l, x_h, y_h}` retains its exact degree under `bipartiteEdgeSwap`. -/
theorem bipartiteEdgeSwap_degree_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {x_l y_l x_h y_h v : V}
    (hv : v ∉ ({x_l, y_l, x_h, y_h} : Finset V)) :
    (H.bipartiteEdgeSwap x_l y_l x_h y_h).degree v = H.degree v := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  rcases hv with ⟨h1, h2, h3, h4⟩
  have hnb : (H.bipartiteEdgeSwap x_l y_l x_h y_h).neighborFinset v = H.neighborFinset v := by
    ext w
    rw [mem_neighborFinset, bipartiteEdgeSwap_adj, mem_neighborFinset]
    constructor
    · rintro (⟨hadj, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩)
      · exact hadj
      · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h1
        · exact absurd h h4
      · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h2
        · exact absurd h h3
    · intro hadj
      refine Or.inl ⟨hadj, ?_⟩
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact h3 h
      · exact h4 h
  rw [← card_neighborFinset_eq_degree, hnb, card_neighborFinset_eq_degree]

private lemma exists_isPath_of_isCycle_of_mem_edges {V : Type*} {G : SimpleGraph V} {u w : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hmem : s(u, w) ∈ c.edges) :
    ∃ P : G.Walk w u, P.IsPath ∧ P.length + 1 = c.length ∧
      ∀ e, e ∈ P.edges ↔ e ∈ c.edges ∧ e ≠ s(u, w) := by
  rcases hc.isPath_tail.eq_snd_or_eq_penultimate_of_end_mem_edges hmem with hw | hw
  · rcases c with _ | ⟨hadj, P⟩
    · exact False.elim (hc.not_nil Walk.Nil.nil)
    · rw [Walk.snd_cons] at hw
      subst hw
      have hnd : s(u, _) ∉ P.edges := (List.nodup_cons.mp hc.edges_nodup).1
      refine ⟨P, by simpa using hc.isPath_tail, rfl, fun e ↦ ?_⟩
      rw [Walk.edges_cons, List.mem_cons]
      exact ⟨fun he ↦ ⟨Or.inr he, fun heq ↦ hnd (heq ▸ he)⟩,
        fun ⟨he, hne⟩ ↦ he.resolve_left hne⟩
  · have hcrev : c.reverse.IsCycle := hc.reverse
    have hw' : w = c.reverse.snd := by simpa using hw
    cases hrev : c.reverse with
    | nil =>
      rw [hrev] at hcrev
      exact False.elim (hcrev.not_nil Walk.Nil.nil)
    | @cons _ z _ hadj P =>
      have hzw : z = w := by simpa [hrev] using hw'.symm
      subst hzw
      have hc' : (Walk.cons hadj P).IsCycle := hrev ▸ hcrev
      have hnd : s(u, z) ∉ P.edges := (List.nodup_cons.mp hc'.edges_nodup).1
      refine ⟨P, by simpa using hc'.isPath_tail, ?_, fun e ↦ ?_⟩
      · rw [← c.length_reverse, hrev, Walk.length_cons]
      · have he_rev : e ∈ (Walk.cons hadj P).edges ↔ e ∈ c.edges := by
          rw [← hrev, Walk.edges_reverse, List.mem_reverse]
        rw [← he_rev, Walk.edges_cons, List.mem_cons]
        exact ⟨fun he ↦ ⟨Or.inr he, fun heq ↦ hnd (heq ▸ he)⟩,
          fun ⟨he, hne⟩ ↦ he.resolve_left hne⟩

private lemma le_egirth_sup_edge {V : Type*} {H : SimpleGraph V} {x y : V} {g : ℕ}
    (hg : 3 ≤ g) (hgir : (g : ℕ∞) ≤ H.egirth) (hxy : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x y) :
    (g : ℕ∞) ≤ (H ⊔ edge x y).egirth := by
  classical
  rw [le_egirth]
  intro a c hc
  by_cases he : s(x, y) ∈ c.edges
  · have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges he
    have he' : s(x, y) ∈ (c.rotate x hx).edges := (c.rotate_edges x hx).mem_iff.mpr he
    obtain ⟨P, _, hlen, hPedges⟩ := exists_isPath_of_isCycle_of_mem_edges (hc.rotate hx) he'
    have hsub : ∀ e, e ∈ P.edges → e ∈ H.edgeSet := by
      intro e hep
      obtain ⟨hec, hne⟩ := (hPedges e).mp hep
      have he_sup : e ∈ (H ⊔ edge x y).edgeSet :=
        (c.rotate x hx).edges_subset_edgeSet hec
      obtain ⟨u, v⟩ := e
      simp only [mem_edgeSet, sup_adj, adj_edge] at he_sup ⊢
      exact he_sup.resolve_right fun ⟨h1, _⟩ ↦ hne h1.symm
    let P_H := P.transfer H hsub
    have hdist : ((g - 1 : ℕ) : ℕ∞) ≤ P.length := by
      calc ((g - 1 : ℕ) : ℕ∞)
          ≤ H.edist x y := hxy
        _ = H.edist y x := edist_comm
        _ ≤ P_H.length := P_H.edist_le
        _ = P.length := by rw [P.length_transfer]
    have hlen_c : P.length + 1 = c.length := by rw [hlen, c.length_rotate]
    have hg1 : ((g - 1 : ℕ) : ℕ∞) + 1 = (g : ℕ∞) := by
      norm_cast
      omega
    rw [← hg1, ← hlen_c, Nat.cast_add, Nat.cast_one]
    gcongr
  · have hsub : ∀ e, e ∈ c.edges → e ∈ H.edgeSet := by
      intro e hec
      have he_sup : e ∈ (H ⊔ edge x y).edgeSet := c.edges_subset_edgeSet hec
      obtain ⟨u, v⟩ := e
      simp only [mem_edgeSet, sup_adj, adj_edge] at he_sup ⊢
      exact he_sup.resolve_right fun ⟨h1, _⟩ ↦ he (h1 ▸ hec)
    let c_H := c.transfer H hsub
    have hc_H : c_H.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · rw [Walk.edges_transfer]
        exact hc.edges_nodup
      · intro hnil
        have h1 : c_H.Nil := hnil ▸ Walk.Nil.nil
        rw [Walk.nil_transfer] at h1
        exact hc.not_nil h1
      · rw [Walk.support_transfer]
        exact hc.support_nodup
    calc (g : ℕ∞)
        ≤ H.egirth := hgir
      _ ≤ c_H.length := hc_H.egirth_le_length
      _ = c.length := by rw [c.length_transfer]

/-- Performing `bipartiteEdgeSwap` preserves `g ≤ egirth` whenever `3 ≤ g`, `H.Adj x_h y_h`,
and both `x_l` and `y_l` have extended distance at least `g - 1` from both `x_h` and `y_h` in
`H`. -/
theorem le_egirth_bipartiteEdgeSwap {V : Type*} {H : SimpleGraph V} {x_l y_l x_h y_h : V} {g : ℕ}
    (hg : 3 ≤ g) (hgir : (g : ℕ∞) ≤ H.egirth) (hadj : H.Adj x_h y_h)
    (hxl_xh : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l x_h)
    (hxl_yh : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l y_h)
    (hyl_xh : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist y_l x_h)
    (hyl_yh : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist y_l y_h) :
    (g : ℕ∞) ≤ (H.bipartiteEdgeSwap x_l y_l x_h y_h).egirth := by
  classical
  have hg1 : ((g - 1 : ℕ) : ℕ∞) + 1 = (g : ℕ∞) := by
    norm_cast
    omega
  have hpos : (0 : ℕ∞) < ((g - 1 : ℕ) : ℕ∞) := by
    have : 0 < g - 1 := by omega
    exact Nat.cast_pos.mpr this
  have hxl_ne_xh : x_l ≠ x_h := by
    rintro rfl
    simp only [edist_self, nonpos_iff_eq_zero] at hxl_xh
    rw [hxl_xh] at hpos
    exact lt_irrefl 0 hpos
  have hxl_ne_yh : x_l ≠ y_h := by
    rintro rfl
    simp only [edist_self, nonpos_iff_eq_zero] at hxl_yh
    rw [hxl_yh] at hpos
    exact lt_irrefl 0 hpos
  have he_ne : s(x_l, y_h) ≠ s(y_l, x_h) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hadj.ne h2.symm
    · exact hxl_ne_xh h1
  let H₀ : SimpleGraph V := H.deleteEdges {s(x_h, y_h)}
  let H' : SimpleGraph V := H.bipartiteEdgeSwap x_l y_l x_h y_h
  have hsub_H₀ : ∀ {u v : V} (W : H'.Walk u v),
      s(x_l, y_h) ∉ W.edges → s(y_l, x_h) ∉ W.edges → ∀ e, e ∈ W.edges → e ∈ H₀.edgeSet := by
    intro u v W h1 h2 e he
    obtain ⟨a, b⟩ := e
    have hadj' : H'.Adj a b := W.adj_of_mem_edges he
    rw [bipartiteEdgeSwap_adj] at hadj'
    rcases hadj' with ⟨hab, hne⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
    · exact (deleteEdges_adj.mpr ⟨hab, hne⟩ : H₀.Adj a b)
    · exact False.elim (h1 (heq ▸ he))
    · exact False.elim (h2 (heq ▸ he))
  have hdist_of_avoid : ∀ {u v : V} (W : H'.Walk u v),
      s(x_l, y_h) ∉ W.edges → s(y_l, x_h) ∉ W.edges → H.edist u v ≤ W.length := by
    intro u v W h1 h2
    let W₀ := W.transfer H₀ (hsub_H₀ W h1 h2)
    let W_H := W₀.mapLe (deleteEdges_le _)
    calc H.edist u v
        ≤ W_H.length := W_H.edist_le
      _ = W.length := by
          exact_mod_cast (Walk.length_mapLe _ _).trans (Walk.length_transfer _ _)
  rw [le_egirth]
  intro a c hc
  by_cases h1 : s(x_l, y_h) ∈ c.edges
  · have hx : x_l ∈ c.support := c.fst_mem_support_of_mem_edges h1
    have h1' : s(x_l, y_h) ∈ (c.rotate x_l hx).edges := (c.rotate_edges x_l hx).mem_iff.mpr h1
    obtain ⟨P, hP, hlenP, hPedges⟩ :=
      exists_isPath_of_isCycle_of_mem_edges (hc.rotate hx) h1'
    have h1P : s(x_l, y_h) ∉ P.edges := fun h ↦ ((hPedges _).mp h).2 rfl
    by_cases h2 : s(y_l, x_h) ∈ c.edges
    · have h2' : s(y_l, x_h) ∈ (c.rotate x_l hx).edges := (c.rotate_edges x_l hx).mem_iff.mpr h2
      have h2P : s(y_l, x_h) ∈ P.edges := (hPedges _).mpr ⟨h2', he_ne.symm⟩
      have hy : y_l ∈ P.support := P.fst_mem_support_of_mem_edges h2P
      let P₁ : H'.Walk y_h y_l := P.takeUntil y_l hy
      let P₂ : H'.Walk y_l x_l := P.dropUntil y_l hy
      have hspec : P₁.append P₂ = P := P.take_spec hy
      have hlen_split : P₁.length + P₂.length = P.length := by rw [← Walk.length_append, hspec]
      have hedges_split : P₁.edges ++ P₂.edges = P.edges := by rw [← Walk.edges_append, hspec]
      have h1P₁ : s(x_l, y_h) ∉ P₁.edges := fun h ↦ h1P (hedges_split ▸ List.mem_append_left _ h)
      have h1P₂ : s(x_l, y_h) ∉ P₂.edges := fun h ↦ h1P (hedges_split ▸ List.mem_append_right _ h)
      have hdisj : P₁.edges.Disjoint P₂.edges := by
        simpa [P₁, P₂] using hP.isTrail.disjoint_edges_takeUntil_dropUntil hy
      rcases List.mem_append.mp (hedges_split ▸ h2P) with h2P₁ | h2P₂
      · have h2P₁_rev : s(y_l, x_h) ∈ P₁.reverse.edges := by simpa using h2P₁
        have hP₁_path : P₁.reverse.IsPath := (hP.takeUntil hy).reverse
        cases hrev : P₁.reverse with
        | nil => rw [hrev, Walk.edges_nil] at h2P₁_rev; cases h2P₁_rev
        | @cons _ z _ hadj' Q =>
          have hzx : x_h = z := by
            have h := hP₁_path.eq_snd_of_mem_edges h2P₁_rev
            rw [hrev, Walk.snd_cons] at h; exact h
          subst hzx
          have hQ_path : Q.IsPath := by have h := hP₁_path; rw [hrev] at h; simpa using h.tail
          have hQ_nodup : s(y_l, x_h) ∉ Q.edges := by
            have hnd := (hrev ▸ hP₁_path).edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at hnd; exact hnd.1
          have h1Q : s(x_l, y_h) ∉ Q.edges := fun h ↦ h1P₁ <| by
            rw [← List.mem_reverse, ← Walk.edges_reverse, hrev, Walk.edges_cons]
            exact List.mem_cons_of_mem _ h
          let Q₀ : H₀.Walk x_h y_h := Q.transfer H₀ (hsub_H₀ Q h1Q hQ_nodup)
          let Q_H : H.Walk x_h y_h := Q₀.mapLe (deleteEdges_le _)
          have hQ_H_path : Q_H.IsPath := by
            rw [Walk.isPath_def]; dsimp only [Q_H, Q₀]
            rw [Walk.support_map, Walk.support_transfer]
            exact hQ_path.support_nodup.map fun _ _ h ↦ h
          have hQ_H_notMem : s(x_h, y_h) ∉ Q_H.edges := by
            intro hmem; dsimp only [Q_H] at hmem; rw [Walk.edges_map] at hmem
            obtain ⟨⟨u, v⟩, heQ₀, heq⟩ := List.mem_map.mp hmem
            have hadj₀ : H₀.Adj u v := Q₀.edges_subset_edgeSet heQ₀
            rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj₀
            exact hadj₀.2 (by simpa using heq)
          have hcyc : (Walk.cons hadj Q_H.reverse).IsCycle := by
            rw [Walk.cons_isCycle_iff]
            exact ⟨hQ_H_path.reverse, by simpa [Sym2.eq_swap] using hQ_H_notMem⟩
          have hQ_len : Q.length + 1 = P₁.length := by
            have h1 : (Walk.cons hadj' Q).length = P₁.reverse.length := by rw [hrev]
            rw [Walk.length_cons, Walk.length_reverse] at h1; exact h1
          have hlen_c : P.length + 1 = c.length := by rw [hlenP, c.length_rotate]
          calc (g : ℕ∞) ≤ H.egirth := hgir
            _ ≤ (Walk.cons hadj Q_H.reverse).length := hcyc.egirth_le_length
            _ = ((Q.length + 1 : ℕ) : ℕ∞) := by
                dsimp only [Q_H, Q₀]
                rw [Walk.length_cons, Walk.length_reverse, Walk.length_mapLe, Walk.length_transfer]
            _ = P₁.length := by rw [hQ_len]
            _ ≤ c.length := Nat.cast_le.mpr (by omega)
      · have h2P₁ : s(y_l, x_h) ∉ P₁.edges := fun h ↦ hdisj h h2P₂
        cases hP₂_eq : P₂ with
        | nil => rw [hP₂_eq, Walk.edges_nil] at h2P₂; cases h2P₂
        | @cons _ z _ hadj' R =>
          have hzx : x_h = z := by
            have h : P₂.snd = x_h := ((hP.dropUntil hy).eq_snd_of_mem_edges h2P₂).symm
            rw [hP₂_eq, Walk.snd_cons] at h; exact h.symm
          subst hzx
          have hP₂_path : (Walk.cons hadj' R).IsPath := hP₂_eq ▸ hP.dropUntil hy
          have h2R : s(y_l, x_h) ∉ R.edges := (List.nodup_cons.mp hP₂_path.edges_nodup).1
          have h1R : s(x_l, y_h) ∉ R.edges := fun h ↦
            h1P₂ (by rw [hP₂_eq, Walk.edges_cons]; exact List.mem_cons_of_mem _ h)
          have d1 : ((g - 1 : ℕ) : ℕ∞) ≤ P₁.length :=
            hyl_yh.trans (edist_comm.trans_le (hdist_of_avoid P₁ h1P₁ h2P₁))
          have d2 : ((g - 1 : ℕ) : ℕ∞) ≤ R.length :=
            hxl_xh.trans (edist_comm.trans_le (hdist_of_avoid R h1R h2R))
          have hR_len : R.length + 1 = P₂.length := by
            have h1 : (Walk.cons hadj' R).length = P₂.length := by rw [hP₂_eq]
            rw [Walk.length_cons] at h1; exact h1
          have hlen_c : P.length + 1 = c.length := by rw [hlenP, c.length_rotate]
          have h2g : (g : ℕ∞) ≤ ((g - 1 : ℕ) : ℕ∞) + ((g - 1 : ℕ) : ℕ∞) + 2 := by
            norm_cast; omega
          calc (g : ℕ∞) ≤ ((g - 1 : ℕ) : ℕ∞) + ((g - 1 : ℕ) : ℕ∞) + 2 := h2g
            _ ≤ (P₁.length : ℕ∞) + (R.length : ℕ∞) + 2 := by gcongr
            _ = ((P₁.length + R.length + 2 : ℕ) : ℕ∞) := by norm_cast
            _ = c.length := by congr 1; omega
    · have h2P : s(y_l, x_h) ∉ P.edges := fun h ↦ h2 ((c.rotate_edges x_l hx).mem_iff.mp
        ((hPedges _).mp h).1)
      have d : ((g - 1 : ℕ) : ℕ∞) ≤ P.length :=
        hxl_yh.trans (edist_comm.trans_le (hdist_of_avoid P h1P h2P))
      have hlen_c : P.length + 1 = c.length := by rw [hlenP, c.length_rotate]
      rw [← hg1, ← hlen_c, Nat.cast_add, Nat.cast_one]; gcongr
  · by_cases h2 : s(y_l, x_h) ∈ c.edges
    · have hy : y_l ∈ c.support := c.fst_mem_support_of_mem_edges h2
      have h2' : s(y_l, x_h) ∈ (c.rotate y_l hy).edges := (c.rotate_edges y_l hy).mem_iff.mpr h2
      obtain ⟨P, _, hlenP, hPedges⟩ := exists_isPath_of_isCycle_of_mem_edges (hc.rotate hy) h2'
      have h2P : s(y_l, x_h) ∉ P.edges := fun h ↦ ((hPedges _).mp h).2 rfl
      have h1P : s(x_l, y_h) ∉ P.edges := fun h ↦ h1 ((c.rotate_edges y_l hy).mem_iff.mp
        ((hPedges _).mp h).1)
      have d : ((g - 1 : ℕ) : ℕ∞) ≤ P.length :=
        hyl_xh.trans (edist_comm.trans_le (hdist_of_avoid P h1P h2P))
      have hlen_c : P.length + 1 = c.length := by rw [hlenP, c.length_rotate]
      rw [← hg1, ← hlen_c, Nat.cast_add, Nat.cast_one]; gcongr
    · let c₀ := c.transfer H₀ (hsub_H₀ c h1 h2)
      let c_H := c₀.mapLe (deleteEdges_le _)
      have hc_H : c_H.IsCycle := by
        rw [Walk.isCycle_def]
        refine ⟨⟨?_⟩, ?_, ?_⟩
        · dsimp only [c_H, c₀]; rw [Walk.edges_map, Walk.edges_transfer]
          exact hc.edges_nodup.map fun _ _ h ↦ by simpa using h
        · intro hnil
          have h1' : c₀.Nil := by simpa [c_H] using hnil
          rw [Walk.nil_transfer] at h1'; exact hc.not_nil h1'
        · dsimp only [c_H, c₀]; rw [Walk.support_map, Walk.support_transfer, ← List.map_tail]
          exact hc.support_nodup.map fun _ _ h ↦ h
      calc (g : ℕ∞) ≤ H.egirth := hgir
        _ ≤ c_H.length := hc_H.egirth_le_length
        _ = c.length := by exact_mod_cast (Walk.length_mapLe _ _).trans (Walk.length_transfer _ _)

end BipartiteEdgeSwap

section ErdosSachsCranston

private def bipLeft (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun v ↦ v.val % 2 = 0

private def bipRight (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun v ↦ v.val % 2 = 1

private lemma disjoint_bipLeft_bipRight (n : ℕ) : Disjoint (bipLeft n) (bipRight n) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [bipLeft, bipRight, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
  omega

private lemma bipLeft_union_bipRight (n : ℕ) : bipLeft n ∪ bipRight n = Finset.univ := by
  ext v
  simp only [bipLeft, bipRight, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Nat.mod_two_eq_zero_or_one v.val with hv | hv <;> simp [hv]

private lemma card_bipLeft (n : ℕ) : #(bipLeft n) = n := by
  have h := Finset.card_bij (s := (Finset.univ : Finset (Fin n))) (t := bipLeft n)
    (fun i _ ↦ (⟨2 * i.val, by omega⟩ : Fin (2 * n)))
    (fun i _ ↦ by simp only [bipLeft, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun i₁ _ i₂ _ heq ↦ Fin.ext (by simp only [Fin.mk.injEq] at heq; omega))
    (fun v hv ↦ by
      simp only [bipLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hdiv : v.val / 2 < n := Nat.div_lt_of_lt_mul v.isLt
      have hmod : 2 * (v.val / 2) + v.val % 2 = v.val := Nat.div_add_mod v.val 2
      exact ⟨⟨v.val / 2, hdiv⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
  simpa using h.symm

private lemma card_bipRight (n : ℕ) : #(bipRight n) = n := by
  have h := Finset.card_bij (s := (Finset.univ : Finset (Fin n))) (t := bipRight n)
    (fun i _ ↦ (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)))
    (fun i _ ↦ by simp only [bipRight, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun i₁ _ i₂ _ heq ↦ Fin.ext (by simp only [Fin.mk.injEq] at heq; omega))
    (fun v hv ↦ by
      simp only [bipRight, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hdiv : v.val / 2 < n := Nat.div_lt_of_lt_mul v.isLt
      have hmod : 2 * (v.val / 2) + v.val % 2 = v.val := Nat.div_add_mod v.val 2
      exact ⟨⟨v.val / 2, hdiv⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
  simpa using h.symm

private lemma base_cycleGraph_props {g n : ℕ} (hg : 3 ≤ g) (hn : g ≤ n) :
    (cycleGraph (2 * n)).Connected ∧
      (cycleGraph (2 * n)).IsRegularOfDegree 2 ∧
      (cycleGraph (2 * n)).IsBipartiteWith (bipLeft n : Set (Fin (2 * n)))
        (bipRight n : Set (Fin (2 * n))) ∧
      ¬ (cycleGraph (2 * n)).IsAcyclic ∧
      (g : ℕ∞) ≤ (cycleGraph (2 * n)).egirth := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, m + 1 = 2 * n := ⟨2 * n - 1, by omega⟩
    exact hm ▸ connected_cycleGraph_add_one
  · intro v
    obtain ⟨m, hm⟩ : ∃ m, m + 3 = 2 * n := ⟨2 * n - 3, by omega⟩
    have hreg : ∀ w : Fin (m + 3), (cycleGraph (m + 3)).degree w = 2 := fun w ↦
      @cycleGraph_degree_three_le m w
    revert v
    rw [← hm]
    exact hreg
  · refine ⟨Finset.disjoint_coe.mpr (disjoint_bipLeft_bipRight n), fun u v hadj ↦ ?_⟩
    have hne0 : NeZero (2 * n) := ⟨by omega⟩
    have hlt : 1 < 2 * n := by omega
    have hmod_add : ∀ w : Fin (2 * n), (w + 1).val % 2 = (w.val + 1) % 2 := by
      intro w
      have h1 : ((1 : Fin (2 * n)) : ℕ) = 1 := Nat.mod_eq_of_lt hlt
      rw [Fin.val_add, h1, Nat.mod_mod_of_dvd _ ⟨n, rfl⟩]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu
      · left; simp [bipLeft, bipRight, hu, hmod_add, Nat.add_mod]
      · right; simp [bipLeft, bipRight, hu, hmod_add, Nat.add_mod]
    · rcases Nat.mod_two_eq_zero_or_one v.val with hv | hv
      · right; simp [bipLeft, bipRight, hv, hmod_add, Nat.add_mod]
      · left; simp [bipLeft, bipRight, hv, hmod_add, Nat.add_mod]
  · exact not_isAcyclic_cycleGraph (by omega)
  · rw [egirth_cycleGraph_of_three_le (by omega)]
    exact Nat.cast_le.mpr (by omega)

private lemma pow_le_mul_pow_of_three_le {k g : ℕ} (hk : 3 ≤ k) (hg : 3 ≤ g) :
    (k - 1) ^ g ≤ (k - 2) * k ^ (g - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
  induction m with
  | zero =>
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
    change (t + 3 - 1) ^ 3 ≤ (t + 3 - 2) * (t + 3) ^ 2
    rw [show t + 3 - 1 = t + 2 from by omega, show t + 3 - 2 = t + 1 from by omega]
    calc (t + 2) ^ 3
        = t ^ 3 + 6 * t ^ 2 + 12 * t + 8 := by ring
      _ ≤ t ^ 3 + 7 * t ^ 2 + 15 * t + 9 := by gcongr <;> norm_num
      _ = (t + 1) * (t + 3) ^ 2 := by ring
  | succ m ih =>
    have ih' : (k - 1) ^ (m + 3) ≤ (k - 2) * k ^ (m + 2) := ih (by omega)
    calc (k - 1) ^ (m + 4)
        = (k - 1) ^ (m + 3) * (k - 1) := pow_succ (k - 1) (m + 3)
      _ ≤ ((k - 2) * k ^ (m + 2)) * (k - 1) := Nat.mul_le_mul_right (k - 1) ih'
      _ ≤ ((k - 2) * k ^ (m + 2)) * k := Nat.mul_le_mul_left _ (by omega)
      _ = (k - 2) * k ^ (m + 3) := by rw [mul_assoc, ← pow_succ]

private lemma bip_degree_balance {n k : ℕ} (H : SimpleGraph (Fin (2 * n)))
    [DecidableRel H.Adj]
    (hbip : H.IsBipartiteWith (bipLeft n : Set (Fin (2 * n))) (bipRight n : Set (Fin (2 * n))))
    (hdeg : ∀ v, k ≤ H.degree v ∧ H.degree v ≤ k + 1) :
    #((bipLeft n).filter fun x ↦ H.degree x = k) +
        #((bipLeft n).filter fun x ↦ H.degree x = k + 1) = n ∧
      #((bipLeft n).filter fun x ↦ H.degree x = k) =
        #((bipRight n).filter fun y ↦ H.degree y = k) ∧
      ∑ x ∈ bipLeft n, H.degree x =
        #((bipLeft n).filter fun x ↦ H.degree x = k) * k +
          #((bipLeft n).filter fun x ↦ H.degree x = k + 1) * (k + 1) := by
  let X_low := (bipLeft n).filter fun x ↦ H.degree x = k
  let X_high := (bipLeft n).filter fun x ↦ H.degree x = k + 1
  let Y_low := (bipRight n).filter fun y ↦ H.degree y = k
  let Y_high := (bipRight n).filter fun y ↦ H.degree y = k + 1
  have hX_part : bipLeft n = X_low ∪ X_high := by
    ext x
    simp only [X_low, X_high, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases Nat.lt_or_eq_of_le (hdeg x).2 with hlt | heq
    · exact Or.inl ⟨hx, by have := (hdeg x).1; omega⟩
    · exact Or.inr ⟨hx, heq⟩
  have hY_part : bipRight n = Y_low ∪ Y_high := by
    ext y
    simp only [Y_low, Y_high, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hy ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases Nat.lt_or_eq_of_le (hdeg y).2 with hlt | heq
    · exact Or.inl ⟨hy, by have := (hdeg y).1; omega⟩
    · exact Or.inr ⟨hy, heq⟩
  have hX_disj : Disjoint X_low X_high :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by omega
  have hY_disj : Disjoint Y_low Y_high :=
    Finset.disjoint_filter.mpr fun y _ h1 h2 ↦ by omega
  have hX_card : #X_low + #X_high = n := by
    rw [← Finset.card_union_of_disjoint hX_disj, ← hX_part, card_bipLeft]
  have hY_card : #Y_low + #Y_high = n := by
    rw [← Finset.card_union_of_disjoint hY_disj, ← hY_part, card_bipRight]
  have hX_sum : ∑ x ∈ bipLeft n, H.degree x = #X_low * k + #X_high * (k + 1) := by
    rw [hX_part, Finset.sum_union hX_disj]
    have s1 : ∑ x ∈ X_low, H.degree x = #X_low * k := by
      rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
        smul_eq_mul]
    have s2 : ∑ x ∈ X_high, H.degree x = #X_high * (k + 1) := by
      rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
        smul_eq_mul]
    rw [s1, s2]
  have hY_sum : ∑ y ∈ bipRight n, H.degree y = #Y_low * k + #Y_high * (k + 1) := by
    rw [hY_part, Finset.sum_union hY_disj]
    have s1 : ∑ y ∈ Y_low, H.degree y = #Y_low * k := by
      rw [Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2, Finset.sum_const,
        smul_eq_mul]
    have s2 : ∑ y ∈ Y_high, H.degree y = #Y_high * (k + 1) := by
      rw [Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2, Finset.sum_const,
        smul_eq_mul]
    rw [s1, s2]
  have hsum_eq : ∑ x ∈ bipLeft n, H.degree x = ∑ y ∈ bipRight n, H.degree y :=
    isBipartiteWith_sum_degrees_eq hbip
  have hlow_eq : #X_low = #Y_low := by nlinarith
  exact ⟨hX_card, hlow_eq, hX_sum⟩

private lemma augment_step {g n k : ℕ} (hk : 2 ≤ k) (hg : 3 ≤ g)
    (hbound : 3 * k ^ (g - 1) ≤ (k - 1) * n)
    (G₀ : SimpleGraph (Fin (2 * n))) [DecidableRel G₀.Adj]
    (hreg₀ : G₀.IsRegularOfDegree k)
    (hbip₀ : G₀.IsBipartiteWith (bipLeft n : Set (Fin (2 * n))) (bipRight n : Set (Fin (2 * n))))
    (hgir₀ : (g : ℕ∞) ≤ G₀.egirth) :
    ∃ (H : SimpleGraph (Fin (2 * n))) (_ : DecidableRel H.Adj),
      G₀ ≤ H ∧
      H.IsBipartiteWith (bipLeft n : Set (Fin (2 * n))) (bipRight n : Set (Fin (2 * n))) ∧
      H.IsRegularOfDegree (k + 1) ∧
      (g : ℕ∞) ≤ H.egirth := by
  have hloop : ∀ m : ℕ, ∀ (H : SimpleGraph (Fin (2 * n))) [DecidableRel H.Adj],
      G₀ ≤ H →
      H.IsBipartiteWith (bipLeft n : Set (Fin (2 * n))) (bipRight n : Set (Fin (2 * n))) →
      (∀ v, k ≤ H.degree v ∧ H.degree v ≤ k + 1) →
      (g : ℕ∞) ≤ H.egirth →
      #((bipLeft n).filter fun x ↦ H.degree x = k) = m →
      ∃ (H' : SimpleGraph (Fin (2 * n))) (_ : DecidableRel H'.Adj),
        G₀ ≤ H' ∧
        H'.IsBipartiteWith (bipLeft n : Set (Fin (2 * n))) (bipRight n : Set (Fin (2 * n))) ∧
        H'.IsRegularOfDegree (k + 1) ∧
        (g : ℕ∞) ≤ H'.egirth := by
    intro m
    induction m with
    | zero =>
      intro H _ hGH hbip hdeg hgir hm
      obtain ⟨_, hlow_eq, _⟩ := bip_degree_balance H hbip hdeg
      have hY0 : #((bipRight n).filter fun y ↦ H.degree y = k) = 0 :=
        hlow_eq.symm.trans hm
      refine ⟨H, inferInstance, hGH, hbip, fun v ↦ ?_, hgir⟩
      have hv_union : v ∈ bipLeft n ∪ bipRight n := bipLeft_union_bipRight n ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv_union with hvX | hvY
      · have hv_not : v ∉ (bipLeft n).filter fun x ↦ H.degree x = k := by
          rw [Finset.card_eq_zero.mp hm]
          exact Finset.notMem_empty v
        have hne : H.degree v ≠ k := fun h ↦ hv_not (Finset.mem_filter.mpr ⟨hvX, h⟩)
        rcases Nat.lt_or_eq_of_le (hdeg v).2 with hlt | heq
        · exfalso; exact hne (by have := (hdeg v).1; omega)
        · exact heq
      · have hv_not : v ∉ (bipRight n).filter fun y ↦ H.degree y = k := by
          rw [Finset.card_eq_zero.mp hY0]
          exact Finset.notMem_empty v
        have hne : H.degree v ≠ k := fun h ↦ hv_not (Finset.mem_filter.mpr ⟨hvY, h⟩)
        rcases Nat.lt_or_eq_of_le (hdeg v).2 with hlt | heq
        · exfalso; exact hne (by have := (hdeg v).1; omega)
        · exact heq
    | succ m ih =>
      intro H _ hGH hbip hdeg hgir hm
      let X_low := (bipLeft n).filter fun x ↦ H.degree x = k
      let X_high := (bipLeft n).filter fun x ↦ H.degree x = k + 1
      let Y_low := (bipRight n).filter fun y ↦ H.degree y = k
      obtain ⟨hX_card, hlow_eq, hX_sum⟩ := bip_degree_balance H hbip hdeg
      have hX_ne : X_low.Nonempty := Finset.card_pos.mp (by rw [hm]; omega)
      have hY_ne : Y_low.Nonempty := Finset.card_pos.mp (by rw [← hlow_eq, hm]; omega)
      by_cases hfar : ∃ x_l ∈ X_low, ∃ y_l ∈ Y_low, ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l y_l
      · obtain ⟨x_l, hxl, y_l, hyl, hdist⟩ := hfar
        have hxl_mem : x_l ∈ bipLeft n := (Finset.mem_filter.mp hxl).1
        have hyl_mem : y_l ∈ bipRight n := (Finset.mem_filter.mp hyl).1
        have hxl_deg : H.degree x_l = k := (Finset.mem_filter.mp hxl).2
        have hyl_deg : H.degree y_l = k := (Finset.mem_filter.mp hyl).2
        have hne : x_l ≠ y_l := by
          rintro rfl
          exact Finset.disjoint_left.mp (disjoint_bipLeft_bipRight n) hxl_mem hyl_mem
        have hnadj : ¬ H.Adj x_l y_l := by
          intro hadj
          have h1 : H.edist x_l y_l = 1 := edist_eq_one_iff_adj.mpr hadj
          rw [h1] at hdist
          have hle : g - 1 ≤ 1 := Nat.cast_le.mp hdist
          omega
        let H' := H ⊔ edge x_l y_l
        have hGH' : G₀ ≤ H' := hGH.trans le_sup_left
        have hbip' : H'.IsBipartiteWith (bipLeft n : Set (Fin (2 * n)))
            (bipRight n : Set (Fin (2 * n))) := by
          refine ⟨hbip.disjoint, fun u v huv ↦ ?_⟩
          rw [sup_adj] at huv
          rcases huv with hadj | hadj
          · exact hbip.mem_of_adj hadj
          · rw [adj_edge] at hadj
            rcases Sym2.eq_iff.mp hadj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hxl_mem, hyl_mem⟩
            · exact Or.inr ⟨hyl_mem, hxl_mem⟩
        have hnb_xl : H'.neighborFinset x_l = insert y_l (H.neighborFinset x_l) := by
          ext w
          rw [mem_neighborFinset, sup_adj, adj_edge, Finset.mem_insert, mem_neighborFinset]
          constructor
          · rintro (hadj | ⟨heq, _⟩)
            · exact Or.inr hadj
            · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, h2⟩
              · exact Or.inl rfl
              · exact absurd h2.symm hne
          · rintro (rfl | hadj)
            · exact Or.inr ⟨rfl, hne⟩
            · exact Or.inl hadj
        have hnb_yl : H'.neighborFinset y_l = insert x_l (H.neighborFinset y_l) := by
          ext w
          rw [mem_neighborFinset, sup_adj, adj_edge, Finset.mem_insert, mem_neighborFinset]
          constructor
          · rintro (hadj | ⟨heq, _⟩)
            · exact Or.inr hadj
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨rfl, _⟩
              · exact absurd h1 hne
              · exact Or.inl rfl
          · rintro (rfl | hadj)
            · exact Or.inr ⟨Sym2.eq_swap, hne.symm⟩
            · exact Or.inl hadj
        have hnb_other : ∀ v : Fin (2 * n), v ≠ x_l → v ≠ y_l →
            H'.neighborFinset v = H.neighborFinset v := by
          intro v hv1 hv2
          ext w
          rw [mem_neighborFinset, sup_adj, adj_edge, mem_neighborFinset]
          constructor
          · rintro (hadj | ⟨heq, _⟩)
            · exact hadj
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1.symm hv1
              · exact absurd h2.symm hv2
          · exact Or.inl
        have hdeg_xl : H'.degree x_l = k + 1 := by
          have hnot : y_l ∉ H.neighborFinset x_l := (mem_neighborFinset H x_l y_l).not.mpr hnadj
          rw [← card_neighborFinset_eq_degree, hnb_xl, Finset.card_insert_of_notMem hnot,
            card_neighborFinset_eq_degree, hxl_deg]
        have hdeg_yl : H'.degree y_l = k + 1 := by
          have hnot : x_l ∉ H.neighborFinset y_l :=
            (mem_neighborFinset H y_l x_l).not.mpr (fun h ↦ hnadj h.symm)
          rw [← card_neighborFinset_eq_degree, hnb_yl, Finset.card_insert_of_notMem hnot,
            card_neighborFinset_eq_degree, hyl_deg]
        have hdeg_other : ∀ v : Fin (2 * n), v ≠ x_l → v ≠ y_l → H'.degree v = H.degree v := by
          intro v hv1 hv2
          rw [← card_neighborFinset_eq_degree, hnb_other v hv1 hv2, card_neighborFinset_eq_degree]
        have hdeg' : ∀ v, k ≤ H'.degree v ∧ H'.degree v ≤ k + 1 := by
          intro v
          by_cases hv1 : v = x_l
          · rw [hv1, hdeg_xl]
            omega
          · by_cases hv2 : v = y_l
            · rw [hv2, hdeg_yl]
              omega
            · rw [hdeg_other v hv1 hv2]
              exact hdeg v
        have hgir' : (g : ℕ∞) ≤ H'.egirth := le_egirth_sup_edge hg hgir hdist
        have hm' : #((bipLeft n).filter fun x ↦ H'.degree x = k) = m := by
          have heq_filter : ((bipLeft n).filter fun x ↦ H'.degree x = k) = X_low.erase x_l := by
            ext x
            simp only [X_low, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hx, hdx⟩
              have hxne : x ≠ x_l := by
                rintro rfl
                rw [hdeg_xl] at hdx
                omega
              have hyne : x ≠ y_l := by
                rintro rfl
                exact Finset.disjoint_left.mp (disjoint_bipLeft_bipRight n) hx hyl_mem
              rw [hdeg_other x hxne hyne] at hdx
              exact ⟨hxne, hx, hdx⟩
            · rintro ⟨hxne, hx, hdx⟩
              have hyne : x ≠ y_l := by
                rintro rfl
                exact Finset.disjoint_left.mp (disjoint_bipLeft_bipRight n) hx hyl_mem
              rw [hdeg_other x hxne hyne]
              exact ⟨hx, hdx⟩
          rw [heq_filter, Finset.card_erase_of_mem hxl]
          dsimp only [X_low]
          omega
        exact ih H' hGH' hbip' hdeg' hgir' hm'
      · push Not at hfar
        obtain ⟨x_l, hxl⟩ := hX_ne
        obtain ⟨y_l, hyl⟩ := hY_ne
        have hxl_mem : x_l ∈ bipLeft n := (Finset.mem_filter.mp hxl).1
        have hyl_mem : y_l ∈ bipRight n := (Finset.mem_filter.mp hyl).1
        have hxl_deg : H.degree x_l = k := (Finset.mem_filter.mp hxl).2
        have hyl_deg : H.degree y_l = k := (Finset.mem_filter.mp hyl).2
        classical
        let B_x : Finset (Fin (2 * n)) :=
          Finset.univ.filter fun v ↦ H.edist x_l v ≤ ((g - 2 : ℕ) : ℕ∞)
        let B_y : Finset (Fin (2 * n)) :=
          Finset.univ.filter fun v ↦ H.edist y_l v ≤ ((g - 2 : ℕ) : ℕ∞)
        have hBx_bound : (k - 1) * #B_x ≤ k ^ (g - 1) - 1 := by
          have h := mul_card_edist_le_le_pow_sub_one (G := H) (v₀ := x_l) (k := k + 1)
            (by omega) (by rw [hxl_deg]; omega) (fun v ↦ (hdeg v).2) (g - 2)
          have hg2 : g - 2 + 1 = g - 1 := by omega
          have hk12 : k + 1 - 2 = k - 1 := by omega
          have hk11 : k + 1 - 1 = k := by omega
          rw [hg2, hk12, hk11] at h
          simpa only [B_x, Finset.filter_congr_decidable] using h
        have hBy_bound : (k - 1) * #B_y ≤ k ^ (g - 1) - 1 := by
          have h := mul_card_edist_le_le_pow_sub_one (G := H) (v₀ := y_l) (k := k + 1)
            (by omega) (by rw [hyl_deg]; omega) (fun v ↦ (hdeg v).2) (g - 2)
          have hg2 : g - 2 + 1 = g - 1 := by omega
          have hk12 : k + 1 - 2 = k - 1 := by omega
          have hk11 : k + 1 - 1 = k := by omega
          rw [hg2, hk12, hk11] at h
          simpa only [B_y, Finset.filter_congr_decidable] using h
        have hY_sub_Bx : Y_low ⊆ B_x := by
          intro y hy
          have hlt : H.edist x_l y < ((g - 1 : ℕ) : ℕ∞) := hfar x_l hxl y hy
          have hne : H.edist x_l y ≠ ⊤ := (hlt.trans (ENat.natCast_lt_top (g - 1))).ne
          have hcoe : ((H.edist x_l y).toNat : ℕ∞) = H.edist x_l y := ENat.natCast_toNat hne
          have hd_lt : (H.edist x_l y).toNat < g - 1 := Nat.cast_lt.mp (hcoe ▸ hlt)
          have hd_le : (H.edist x_l y).toNat ≤ g - 2 := by omega
          simp only [B_x, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hcoe]
          exact Nat.cast_le.mpr hd_le
        have hXlow_bound : (k - 1) * #X_low ≤ k ^ (g - 1) - 1 := by
          calc (k - 1) * #X_low
              = (k - 1) * #Y_low := by rw [hlow_eq]
            _ ≤ (k - 1) * #B_x := Nat.mul_le_mul_left (k - 1) (Finset.card_le_card hY_sub_Bx)
            _ ≤ k ^ (g - 1) - 1 := hBx_bound
        let A : Finset (Sym2 (Fin (2 * n))) := H.edgeFinset \ G₀.edgeFinset
        have hG₀_sub_H : G₀.edgeFinset ⊆ H.edgeFinset := edgeFinset_mono hGH
        have hH_edges : #H.edgeFinset = n * k + #X_high := by
          have h1 := isBipartiteWith_sum_degrees_eq_card_edges hbip
          rw [← h1, hX_sum]
          have hnk : #X_low * k + #X_high * (k + 1) = (#X_low + #X_high) * k + #X_high := by ring
          rw [hnk, hX_card]
        have hG₀_edges : #G₀.edgeFinset = n * k := by
          have h1 := isBipartiteWith_sum_degrees_eq_card_edges hbip₀
          have h2 : ∑ x ∈ bipLeft n, G₀.degree x = n * k := by
            rw [Finset.sum_congr rfl fun x _ ↦ hreg₀ x, Finset.sum_const, card_bipLeft,
              smul_eq_mul]
          exact h1.symm.trans h2
        have hA_card : #A = #X_high := by
          rw [Finset.card_sdiff_of_subset hG₀_sub_H, hH_edges, hG₀_edges]
          omega
        have hinc_le_one : ∀ v : Fin (2 * n), #(A.filter fun e ↦ v ∈ e) ≤ 1 := by
          intro v
          have hsub : (A.filter fun e ↦ v ∈ e) ⊆
              H.incidenceFinset v \ G₀.incidenceFinset v := by
            intro e he
            rw [Finset.mem_filter, Finset.mem_sdiff] at he
            rcases he with ⟨⟨heH, heG₀⟩, hve⟩
            rw [Finset.mem_sdiff, mem_incidenceFinset, mem_incidenceFinset]
            refine ⟨⟨mem_edgeFinset.mp heH, hve⟩, fun ⟨heG₀', _⟩ ↦
              heG₀ (mem_edgeFinset.mpr heG₀')⟩
          have hinc_sub : G₀.incidenceFinset v ⊆ H.incidenceFinset v := by
            intro e he
            rw [mem_incidenceFinset] at he ⊢
            exact ⟨edgeSet_mono hGH he.1, he.2⟩
          calc #(A.filter fun e ↦ v ∈ e)
              ≤ #(H.incidenceFinset v \ G₀.incidenceFinset v) := Finset.card_le_card hsub
            _ = H.degree v - G₀.degree v := by
              rw [Finset.card_sdiff_of_subset hinc_sub, card_incidenceFinset_eq_degree,
                card_incidenceFinset_eq_degree]
            _ ≤ 1 := by
              have hv1 : H.degree v ≤ k + 1 := (hdeg v).2
              have hv2 : G₀.degree v = k := hreg₀ v
              omega
        let A_bad : Finset (Sym2 (Fin (2 * n))) :=
          A.filter fun e ↦ ∃ v ∈ B_x ∪ B_y, v ∈ e
        have hAbad_sub : A_bad ⊆ (B_x ∪ B_y).biUnion fun v ↦ A.filter fun e ↦ v ∈ e := by
          intro e he
          rw [Finset.mem_filter] at he
          rcases he with ⟨heA, v, hv, hve⟩
          exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨heA, hve⟩⟩
        have hAbad_le : #A_bad ≤ #B_x + #B_y := by
          calc #A_bad
              ≤ #((B_x ∪ B_y).biUnion fun v ↦ A.filter fun e ↦ v ∈ e) :=
                Finset.card_le_card hAbad_sub
            _ ≤ ∑ v ∈ B_x ∪ B_y, #(A.filter fun e ↦ v ∈ e) := Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ B_x ∪ B_y, 1 := Finset.sum_le_sum fun v _ ↦ hinc_le_one v
            _ = #(B_x ∪ B_y) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ #B_x + #B_y := Finset.card_union_le B_x B_y
        have hpow_pos : 1 ≤ k ^ (g - 1) := one_le_pow₀ (by omega)
        have hlt_total : (k - 1) * (#X_low + #A_bad) < (k - 1) * (#X_low + #A) := by
          calc (k - 1) * (#X_low + #A_bad)
              ≤ (k - 1) * (#X_low + (#B_x + #B_y)) :=
                Nat.mul_le_mul_left (k - 1) (Nat.add_le_add_left hAbad_le #X_low)
            _ = (k - 1) * #X_low + (k - 1) * #B_x + (k - 1) * #B_y := by ring
            _ ≤ (k ^ (g - 1) - 1) + (k ^ (g - 1) - 1) + (k ^ (g - 1) - 1) :=
                Nat.add_le_add (Nat.add_le_add hXlow_bound hBx_bound) hBy_bound
            _ < 3 * k ^ (g - 1) := by omega
            _ ≤ (k - 1) * n := hbound
            _ = (k - 1) * (#X_low + #A) := by rw [hA_card, hX_card]
        have hAbad_lt : #A_bad < #A := by
          have h1 : #X_low + #A_bad < #X_low + #A :=
            Nat.lt_of_mul_lt_mul_left hlt_total
          omega
        have hAsdiff_pos : 0 < #(A \ A_bad) := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ A)]
          exact Nat.sub_pos_of_lt hAbad_lt
        obtain ⟨e, he⟩ := Finset.card_pos.mp hAsdiff_pos
        rw [Finset.mem_sdiff] at he
        rcases he with ⟨heA, he_not_bad⟩
        have heH : e ∈ H.edgeFinset := (Finset.mem_sdiff.mp heA).1
        have heG₀ : e ∉ G₀.edgeFinset := (Finset.mem_sdiff.mp heA).2
        obtain ⟨u, v⟩ := e
        have hadj_uv : H.Adj u v := mem_edgeFinset.mp heH
        have huv_bip := hbip.mem_of_adj hadj_uv
        have hex_xh_yh : ∃ x_h ∈ bipLeft n, ∃ y_h ∈ bipRight n,
            s(u, v) = s(x_h, y_h) ∧ H.Adj x_h y_h := by
          rcases huv_bip with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨u, hu, v, hv, rfl, hadj_uv⟩
          · exact ⟨v, hv, u, hu, Sym2.eq_swap, hadj_uv.symm⟩
        obtain ⟨x_h, hxh_mem, y_h, hyh_mem, heq_e, hadj⟩ := hex_xh_yh
        have hsxy_not_bad : s(x_h, y_h) ∉ A_bad := heq_e ▸ he_not_bad
        have hsxy_mem_A : s(x_h, y_h) ∈ A := heq_e ▸ heA
        have hnot_B : ∀ w : Fin (2 * n), w ∈ s(x_h, y_h) → w ∉ B_x ∪ B_y := by
          intro w hw hwb
          exact hsxy_not_bad (Finset.mem_filter.mpr ⟨hsxy_mem_A, w, hwb, hw⟩)
        have hxh_not_Bx : x_h ∉ B_x := fun h ↦
          hnot_B x_h (Sym2.mem_mk_left x_h y_h) (Finset.mem_union_left B_y h)
        have hxh_not_By : x_h ∉ B_y := fun h ↦
          hnot_B x_h (Sym2.mem_mk_left x_h y_h) (Finset.mem_union_right B_x h)
        have hyh_not_Bx : y_h ∉ B_x := fun h ↦
          hnot_B y_h (Sym2.mem_mk_right x_h y_h) (Finset.mem_union_left B_y h)
        have hyh_not_By : y_h ∉ B_y := fun h ↦
          hnot_B y_h (Sym2.mem_mk_right x_h y_h) (Finset.mem_union_right B_x h)
        have hdist_ge : ∀ z w : Fin (2 * n),
            w ∉ (Finset.univ.filter fun v ↦ H.edist z v ≤ ((g - 2 : ℕ) : ℕ∞)) →
            ((g - 1 : ℕ) : ℕ∞) ≤ H.edist z w := by
          intro z w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw
          have h1 : ((g - 2 : ℕ) : ℕ∞) + 1 ≤ H.edist z w := Order.add_one_le_of_lt hw
          have hg2 : ((g - 2 : ℕ) : ℕ∞) + 1 = ((g - 1 : ℕ) : ℕ∞) := by
            norm_cast
            omega
          exact hg2 ▸ h1
        have hxl_xh_dist : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l x_h := hdist_ge x_l x_h hxh_not_Bx
        have hxl_yh_dist : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l y_h := hdist_ge x_l y_h hyh_not_Bx
        have hyl_xh_dist : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist y_l x_h := hdist_ge y_l x_h hxh_not_By
        have hyl_yh_dist : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist y_l y_h := hdist_ge y_l y_h hyh_not_By
        have hxl_ne_xh : x_l ≠ x_h := by
          rintro rfl
          exact hxh_not_Bx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        have hyl_ne_yh : y_l ≠ y_h := by
          rintro rfl
          exact hyh_not_By (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        have hxl_ne_yl : x_l ≠ y_l := by
          rintro rfl
          exact Finset.disjoint_left.mp (disjoint_bipLeft_bipRight n) hxl_mem hyl_mem
        have hxl_ne_yh : x_l ≠ y_h := by
          rintro rfl
          exact Finset.disjoint_left.mp (disjoint_bipLeft_bipRight n) hxl_mem hyh_mem
        have hyl_ne_xh : y_l ≠ x_h := by
          rintro rfl
          exact Finset.disjoint_right.mp (disjoint_bipLeft_bipRight n) hyl_mem hxh_mem
        have hnadj_xl_yh : ¬ H.Adj x_l y_h := by
          intro hadj'
          have h1 : H.edist x_l y_h = 1 := edist_eq_one_iff_adj.mpr hadj'
          rw [h1] at hxl_yh_dist
          have hle : g - 1 ≤ 1 := Nat.cast_le.mp hxl_yh_dist
          omega
        have hnadj_yl_xh : ¬ H.Adj y_l x_h := by
          intro hadj'
          have h1 : H.edist y_l x_h = 1 := edist_eq_one_iff_adj.mpr hadj'
          rw [h1] at hyl_xh_dist
          have hle : g - 1 ≤ 1 := Nat.cast_le.mp hyl_xh_dist
          omega
        let H' := H.bipartiteEdgeSwap x_l y_l x_h y_h
        have hGH' : G₀ ≤ H' := by
          intro a b hab
          have habH : H.Adj a b := hGH hab
          have hne : s(a, b) ≠ s(x_h, y_h) := by
            rintro heq_ab
            have hab_mem : s(a, b) ∈ G₀.edgeFinset := mem_edgeFinset.mpr hab
            rw [heq_ab, ← heq_e] at hab_mem
            exact heG₀ hab_mem
          exact (bipartiteEdgeSwap_adj H x_l y_l x_h y_h a b).mpr (Or.inl ⟨habH, hne⟩)
        have hbip' : H'.IsBipartiteWith (bipLeft n : Set (Fin (2 * n)))
            (bipRight n : Set (Fin (2 * n))) :=
          hbip.bipartiteEdgeSwap hxl_mem hyl_mem hxh_mem hyh_mem
        have hdeg_xl' : H'.degree x_l = k + 1 := by
          have h := bipartiteEdgeSwap_degree_xl (H := H) hxl_ne_xh hxl_ne_yl hxl_ne_yh hnadj_xl_yh
          rw [h, hxl_deg]
        have hdeg_yl' : H'.degree y_l = k + 1 := by
          have h := bipartiteEdgeSwap_degree_yl (H := H) hyl_ne_yh hxl_ne_yl hyl_ne_xh hnadj_yl_xh
          rw [h, hyl_deg]
        have hdeg_xh' : H'.degree x_h = H.degree x_h :=
          bipartiteEdgeSwap_degree_xh (H := H) hxl_ne_xh hyl_ne_xh hadj hnadj_yl_xh
        have hdeg_yh' : H'.degree y_h = H.degree y_h :=
          bipartiteEdgeSwap_degree_yh (H := H) hyl_ne_yh hxl_ne_yh hadj hnadj_xl_yh
        have hdeg_other' : ∀ v : Fin (2 * n), v ∉ ({x_l, y_l, x_h, y_h} : Finset _) →
            H'.degree v = H.degree v := fun v hv ↦
          bipartiteEdgeSwap_degree_of_notMem (H := H) hv
        have hdeg' : ∀ v, k ≤ H'.degree v ∧ H'.degree v ≤ k + 1 := by
          intro v
          by_cases h1 : v = x_l
          · rw [h1, hdeg_xl']
            omega
          · by_cases h2 : v = y_l
            · rw [h2, hdeg_yl']
              omega
            · by_cases h3 : v = x_h
              · rw [h3, hdeg_xh']
                exact hdeg x_h
              · by_cases h4 : v = y_h
                · rw [h4, hdeg_yh']
                  exact hdeg y_h
                · have hv : v ∉ ({x_l, y_l, x_h, y_h} : Finset _) := by simp [h1, h2, h3, h4]
                  rw [hdeg_other' v hv]
                  exact hdeg v
        have hgir' : (g : ℕ∞) ≤ H'.egirth :=
          le_egirth_bipartiteEdgeSwap hg hgir hadj hxl_xh_dist hxl_yh_dist hyl_xh_dist hyl_yh_dist
        have hm' : #((bipLeft n).filter fun x ↦ H'.degree x = k) = m := by
          have heq_filter : ((bipLeft n).filter fun x ↦ H'.degree x = k) = X_low.erase x_l := by
            ext x
            simp only [X_low, Finset.mem_filter, Finset.mem_erase]
            have hdeg_x : ∀ hx : x ∈ bipLeft n, x ≠ x_l → H'.degree x = H.degree x := by
              intro hx hx_xl
              have hx_yl : x ≠ y_l := by
                rintro rfl
                exact Finset.disjoint_left.mp (disjoint_bipLeft_bipRight n) hx hyl_mem
              have hx_yh : x ≠ y_h := by
                rintro rfl
                exact Finset.disjoint_left.mp (disjoint_bipLeft_bipRight n) hx hyh_mem
              by_cases hx_xh : x = x_h
              · rw [hx_xh, hdeg_xh']
              · exact hdeg_other' x (by simp [hx_xl, hx_yl, hx_xh, hx_yh])
            constructor
            · rintro ⟨hx, hdx⟩
              have hx_xl : x ≠ x_l := by
                rintro rfl
                rw [hdeg_xl'] at hdx
                omega
              exact ⟨hx_xl, hx, (hdeg_x hx hx_xl) ▸ hdx⟩
            · rintro ⟨hx_xl, hx, hdx⟩
              exact ⟨hx, (hdeg_x hx hx_xl).trans hdx⟩
          rw [heq_filter, Finset.card_erase_of_mem hxl]
          dsimp only [X_low]
          omega
        exact ih H' hGH' hbip' hdeg' hgir' hm'
  exact hloop #((bipLeft n).filter fun x ↦ G₀.degree x = k) G₀ le_rfl hbip₀
    (fun v ↦ ⟨(hreg₀ v).ge, Nat.le_succ_of_le (hreg₀ v).le⟩) hgir₀ rfl

private theorem exists_isRegularOfDegree_isBipartiteWith_le_egirth {k g n : ℕ}
    (hk : 2 ≤ k) (hg : 3 ≤ g) (hn : g ≤ n)
    (hbound : 3 ≤ k → 3 * (k - 1) ^ (g - 1) ≤ (k - 2) * n) :
    ∃ (G : SimpleGraph (Fin (2 * n))) (_ : DecidableRel G.Adj),
      G.Connected ∧
      G.IsRegularOfDegree k ∧
      G.IsBipartiteWith (bipLeft n : Set (Fin (2 * n))) (bipRight n : Set (Fin (2 * n))) ∧
      ¬ G.IsAcyclic ∧
      (g : ℕ∞) ≤ G.egirth := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨cycleGraph (2 * n), inferInstance, base_cycleGraph_props hg hn⟩
  | @succ k hk ih =>
    have hk3 : 3 ≤ k + 1 := by omega
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 1 - 2 = k - 1 := by omega
    have hb_succ : 3 * k ^ (g - 1) ≤ (k - 1) * n := by
      have h := hbound hk3
      rwa [hsub1, hsub2] at h
    have hb_prev : 3 ≤ k → 3 * (k - 1) ^ (g - 1) ≤ (k - 2) * n := by
      intro hk'
      have hpow : (k - 1) ^ g ≤ (k - 2) * k ^ (g - 1) := pow_le_mul_pow_of_three_le hk' hg
      have hmul : (k - 1) * (3 * (k - 1) ^ (g - 1)) ≤ (k - 1) * ((k - 2) * n) := by
        calc (k - 1) * (3 * (k - 1) ^ (g - 1))
            = 3 * (k - 1) ^ g := by
                have hg1 : g - 1 + 1 = g := by omega
                rw [← mul_assoc, mul_comm (k - 1) 3, mul_assoc, ← pow_succ', hg1]
          _ ≤ 3 * ((k - 2) * k ^ (g - 1)) := Nat.mul_le_mul_left 3 hpow
          _ = (k - 2) * (3 * k ^ (g - 1)) := by ring
          _ ≤ (k - 2) * ((k - 1) * n) := Nat.mul_le_mul_left (k - 2) hb_succ
          _ = (k - 1) * ((k - 2) * n) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    obtain ⟨G₀, _, hconn₀, hreg₀, hbip₀, hnotAcyc₀, hgir₀⟩ := ih hb_prev
    obtain ⟨H, hdecH, hGH, hbipH, hregH, hgirH⟩ :=
      augment_step hk hg hb_succ G₀ hreg₀ hbip₀ hgir₀
    have hnotAcycH : ¬ H.IsAcyclic := fun hAcyc ↦ hnotAcyc₀ (hAcyc.anti hGH)
    exact ⟨H, hdecH, hconn₀.mono hGH, hregH, hbipH, hnotAcycH, hgirH⟩

/-- **Erdős–Sachs–Cranston existence theorem (`egirth` and `girth` form)**:
for every `k ≥ 2`, `g ≥ 3`, and `n ≥ g` such that `(k - 2) * n ≥ 3 * (k - 1) ^ (g - 1)` when
`k ≥ 3`, there exists a connected `k`-regular bipartite non-acyclic simple graph on `2 * n`
vertices with extended girth and girth at least `g`. -/
theorem exists_isRegularOfDegree_isBipartite_le_egirth {k g n : ℕ}
    (hk : 2 ≤ k) (hg : 3 ≤ g) (hn : g ≤ n)
    (hbound : 3 ≤ k → 3 * (k - 1) ^ (g - 1) ≤ (k - 2) * n) :
    ∃ (G : SimpleGraph (Fin (2 * n))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree k ∧ G.IsBipartite ∧ ¬ G.IsAcyclic ∧
        (g : ℕ∞) ≤ G.egirth ∧ g ≤ G.girth := by
  obtain ⟨G, hdec, hconn, hreg, hbip, hnotAcyc, hegir⟩ :=
    exists_isRegularOfDegree_isBipartiteWith_le_egirth hk hg hn hbound
  have hbip' : G.IsBipartite := isBipartite_iff_exists_isBipartiteWith.mpr ⟨_, _, hbip⟩
  have hgir : g ≤ G.girth := by
    have heq := egirth_eq_coe_girth_of_not_isAcyclic hnotAcyc
    rw [heq] at hegir
    exact Nat.cast_le.mp hegir
  exact ⟨G, hdec, hconn, hreg, hbip', hnotAcyc, hegir, hgir⟩

/-- **Erdős–Sachs–Cranston existence theorem (ceiling form)**:
for every `k ≥ 2`, `g ≥ 3`, and `n ≥ g` such that `⌈3 * (k - 1) ^ (g - 1) / (k - 2)⌉ ≤ n` when
`k ≥ 3`, there exists a connected `k`-regular bipartite non-acyclic simple graph on `2 * n`
vertices with extended girth and girth at least `g`. -/
theorem exists_isRegularOfDegree_isBipartite_le_girth_ceil {k g n : ℕ}
    (hk : 2 ≤ k) (hg : 3 ≤ g) (hn : g ≤ n)
    (hbound : 3 ≤ k → Nat.ceil ((3 * (k - 1) ^ (g - 1) : ℚ) / (k - 2)) ≤ n) :
    ∃ (G : SimpleGraph (Fin (2 * n))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree k ∧ G.IsBipartite ∧ ¬ G.IsAcyclic ∧
        (g : ℕ∞) ≤ G.egirth ∧ g ≤ G.girth := by
  refine exists_isRegularOfDegree_isBipartite_le_egirth hk hg hn fun hk3 ↦ ?_
  have hceil : ((3 * (k - 1) ^ (g - 1) : ℚ) / (k - 2)) ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (hbound hk3))
  have hk2_pos : (0 : ℚ) < (k : ℚ) - 2 := by
    have : (2 : ℚ) < k := by exact_mod_cast (by omega : 2 < k)
    linarith
  have hmul : (3 * (k - 1) ^ (g - 1) : ℚ) ≤ (n : ℚ) * ((k : ℚ) - 2) :=
    (div_le_iff₀ hk2_pos).mp hceil
  have hk2_cast : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hk1_cast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hk2_cast, mul_comm (n : ℚ), ← Nat.cast_mul, ← hk1_cast] at hmul
  exact_mod_cast hmul

/-- Non-vacuity witness: instantiating `SimpleGraph.exists_isRegularOfDegree_isBipartite_le_egirth`
at `k = 3`, `g = 3`, `n = 12` produces a connected `3`-regular bipartite non-acyclic simple graph on
`24` vertices (`Fin (2 * 12)`) with extended girth and girth at least `3`. -/
theorem exists_threeRegular_isBipartite_three_le_girth_witness :
    ∃ (G : SimpleGraph (Fin (2 * 12))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 3 ∧ G.IsBipartite ∧ ¬ G.IsAcyclic ∧
        (3 : ℕ∞) ≤ G.egirth ∧ 3 ≤ G.girth :=
  exists_isRegularOfDegree_isBipartite_le_egirth (k := 3) (g := 3) (n := 12)
    (by omega) (by omega) (by omega) (fun _ ↦ by omega)

/-- Negative `[Nontrivial]` witness on `Fin 3`: `⊤ : SimpleGraph (Fin 3)` is `2`-regular,
non-acyclic, and has extended girth and girth at least `3`, yet is not bipartite. -/
theorem not_isBipartite_complete_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic ∧
      (3 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 3)).egirth ∧
      3 ≤ (⊤ : SimpleGraph (Fin 3)).girth ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    intro v
    fin_cases v <;> decide
  have hnotAcyc : ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic :=
    fun h ↦ not_isAcyclic_cycleGraph (by omega) (h.anti (le_top : cycleGraph 3 ≤ ⊤))
  have hegir : (3 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 3)).egirth := by
    rw [le_egirth]
    intro a c hc
    exact Nat.cast_le.mpr hc.three_le_length
  have hgir : 3 ≤ (⊤ : SimpleGraph (Fin 3)).girth := by
    have heq := egirth_eq_coe_girth_of_not_isAcyclic hnotAcyc
    rw [heq] at hegir
    exact Nat.cast_le.mp hegir
  have hnotBip : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
    rintro ⟨c⟩
    have hinj : Function.Injective c := fun u v huv ↦ by
      by_contra hne
      exact c.valid hne huv
    have hcard := Fintype.card_le_of_injective c hinj
    simp at hcard
  exact ⟨hreg, hnotAcyc, hegir, hgir, hnotBip⟩

end ErdosSachsCranston

end SimpleGraph
