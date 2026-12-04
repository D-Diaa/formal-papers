/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction

/-!
# Edge Degree-Pair Multiplicities and Incidence Identities

Unified (under standard Lean axioms) theory of unordered edge degree-pair multiplicities
$m_{i, j}(G) = |\{uv \in E(G) : \{d_u, d_v\} = \{i, j\}\}|$ on finite simple graphs
`G : SimpleGraph V` (`[Fintype V] [DecidableRel G.Adj]`):

1. **Edge degree-pair multiplicities and basic API**: `SimpleGraph.edgeDegreePairCount` with
   definitional unfolding `edgeDegreePairCount_def`, symmetry `edgeDegreePairCount_comm`, boundary
   vanishing (`edgeDegreePairCount_bot`, `edgeDegreePairCount_zero_left`,
   `edgeDegreePairCount_zero_right`, `edgeDegreePairCount_eq_zero_of_maxDegree_lt_left`,
   `edgeDegreePairCount_eq_zero_of_maxDegree_lt_right`,
   `edgeDegreePairCount_eq_zero_of_card_le_left`,
   `edgeDegreePairCount_eq_zero_of_card_le_right`), positivity/vanishing equivalences
   (`edgeDegreePairCount_pos_iff_exists_adj`, `edgeDegreePairCount_eq_zero_iff`), regular and
   complete-graph formulas (`IsRegularOfDegree.edgeDegreePairCount_eq`,
   `edgeDegreePairCount_top`), and isomorphism invariance (`Iso.edgeDegreePairCount_eq`).
2. **Bounded-degree partition and incidence identities**: for any degree upper bound `B` with
   `G.maxDegree ≤ B`, edge-set partitioning (`sum_edgeDegreePairCount_eq_card_edgeFinset`), the
   dart-fiber row-sum identity (`sum_edgeDegreePairCount_row_eq_mul_degreeCount`), its split
   below/diagonal/above form (`sum_edgeDegreePairCount_split_eq_mul_degreeCount`), the reciprocal
   degree-pair sum identity (`sum_inv_add_inv_mul_edgeDegreePairCount_eq_sum_degreeCount` and
   connected nontrivial consequence `sum_inv_add_inv_mul_edgeDegreePairCount_eq_card`), and the
   grouped-degree reduction (`edgeDegreeSum_eq_sum_edgeDegreePairCount`).
3. **Concrete `[Nontrivial]` witnesses**: explicit evaluations and identity checks on
   `pathGraph 3` ($P_3$), `⊤ : SimpleGraph (Fin 3)` ($K_3$), and `⊥ : SimpleGraph (Fin 3)`
   ($\overline{K}_3$).

## Main declarations

- `SimpleGraph.edgeDegreePairCount`, `SimpleGraph.edgeDegreePairCount_def`,
  `SimpleGraph.edgeDegreePairCount_comm`, `SimpleGraph.edgeDegreePairCount_bot`,
  `SimpleGraph.edgeDegreePairCount_zero_left`, `SimpleGraph.edgeDegreePairCount_zero_right`,
  `SimpleGraph.edgeDegreePairCount_eq_zero_of_maxDegree_lt_left`,
  `SimpleGraph.edgeDegreePairCount_eq_zero_of_maxDegree_lt_right`,
  `SimpleGraph.edgeDegreePairCount_eq_zero_of_card_le_left`,
  `SimpleGraph.edgeDegreePairCount_eq_zero_of_card_le_right`,
  `SimpleGraph.edgeDegreePairCount_le_card_edgeFinset`,
  `SimpleGraph.edgeDegreePairCount_pos_iff_exists_adj`,
  `SimpleGraph.edgeDegreePairCount_eq_zero_iff`,
  `SimpleGraph.IsRegularOfDegree.edgeDegreePairCount_eq`,
  `SimpleGraph.edgeDegreePairCount_top`, `SimpleGraph.Iso.edgeDegreePairCount_eq`.
- `SimpleGraph.sum_edgeDegreePairCount_eq_card_edgeFinset`,
  `SimpleGraph.sum_edgeDegreePairCount_row_eq_mul_degreeCount`,
  `SimpleGraph.sum_edgeDegreePairCount_split_eq_mul_degreeCount`,
  `SimpleGraph.sum_inv_add_inv_mul_edgeDegreePairCount_eq_sum_degreeCount`,
  `SimpleGraph.sum_inv_add_inv_mul_edgeDegreePairCount_eq_card`,
  `SimpleGraph.edgeDegreeSum_eq_sum_edgeDegreePairCount`.
- `SimpleGraph.edgeDegreePairCount_pathGraph_three_one_two`,
  `SimpleGraph.edgeDegreePairCount_pathGraph_three_diag`,
  `SimpleGraph.sum_inv_add_inv_mul_edgeDegreePairCount_pathGraph_three`,
  `SimpleGraph.edgeDegreePairCount_top_fin_three`,
  `SimpleGraph.edgeDegreePairCount_bot_fin_three`,
  `SimpleGraph.sum_inv_add_inv_mul_edgeDegreePairCount_bot_fin_three`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Edge Degree-Pair Multiplicities and Basic API -/

section EdgeDegreePairCount

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The **edge degree-pair multiplicity**
$m_{i, j}(G) = |\{\{u, v\} \in E(G) : \{d_u, d_v\} = \{i, j\}\}|$. -/
def edgeDegreePairCount (i j : ℕ) : ℕ :=
  (G.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ G.degree v) e = s(i, j)).card

/-- Definitional unfolding of `SimpleGraph.edgeDegreePairCount`. -/
theorem edgeDegreePairCount_def (i j : ℕ) :
    G.edgeDegreePairCount i j =
      (G.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ G.degree v) e = s(i, j)).card := rfl

/-- Symmetry of edge degree-pair multiplicities: `m_{i, j}(G) = m_{j, i}(G)`. -/
theorem edgeDegreePairCount_comm (i j : ℕ) :
    G.edgeDegreePairCount i j = G.edgeDegreePairCount j i := by
  simp only [edgeDegreePairCount_def, Sym2.eq_swap]

/-- On the edgeless graph `⊥`, all edge degree-pair multiplicities vanish. -/
@[simp, grind =]
theorem edgeDegreePairCount_bot (i j : ℕ) :
    (⊥ : SimpleGraph V).edgeDegreePairCount i j = 0 := by
  simp [edgeDegreePairCount_def]

/-- No edge has an endpoint of degree `0`, so `G.edgeDegreePairCount 0 j = 0`. -/
@[simp, grind =]
theorem edgeDegreePairCount_zero_left (j : ℕ) : G.edgeDegreePairCount 0 j = 0 := by
  rw [edgeDegreePairCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hmap
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hu : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩
    have hv : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨u, hadj.symm⟩
    have hs : s(G.degree u, G.degree v) = s(0, j) := hmap
    rw [Sym2.eq_iff] at hs
    omega

/-- No edge has an endpoint of degree `0`, so `G.edgeDegreePairCount i 0 = 0`. -/
@[simp, grind =]
theorem edgeDegreePairCount_zero_right (i : ℕ) : G.edgeDegreePairCount i 0 = 0 := by
  rw [edgeDegreePairCount_comm, edgeDegreePairCount_zero_left]

/-- Every endpoint degree is at most `G.maxDegree`, so `G.edgeDegreePairCount i j = 0` whenever
`G.maxDegree < i`. -/
theorem edgeDegreePairCount_eq_zero_of_maxDegree_lt_left {i j : ℕ} (hi : G.maxDegree < i) :
    G.edgeDegreePairCount i j = 0 := by
  rw [edgeDegreePairCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ hmap
  induction e using Sym2.ind with
  | _ u v =>
    have hu : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
    have hv : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    have hs : s(G.degree u, G.degree v) = s(i, j) := hmap
    rw [Sym2.eq_iff] at hs
    omega

/-- Every endpoint degree is at most `G.maxDegree`, so `G.edgeDegreePairCount i j = 0` whenever
`G.maxDegree < j`. -/
theorem edgeDegreePairCount_eq_zero_of_maxDegree_lt_right {i j : ℕ} (hj : G.maxDegree < j) :
    G.edgeDegreePairCount i j = 0 := by
  rw [edgeDegreePairCount_comm]
  exact G.edgeDegreePairCount_eq_zero_of_maxDegree_lt_left hj

/-- Every vertex degree is strictly less than `Fintype.card V`, so `G.edgeDegreePairCount i j = 0`
whenever `Fintype.card V ≤ i`. -/
theorem edgeDegreePairCount_eq_zero_of_card_le_left {i j : ℕ} (hi : Fintype.card V ≤ i) :
    G.edgeDegreePairCount i j = 0 := by
  rw [edgeDegreePairCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ hmap
  induction e using Sym2.ind with
  | _ u v =>
    have hu : G.degree u < Fintype.card V := G.degree_lt_card_verts u
    have hv : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    have hs : s(G.degree u, G.degree v) = s(i, j) := hmap
    rw [Sym2.eq_iff] at hs
    omega

/-- Every vertex degree is strictly less than `Fintype.card V`, so `G.edgeDegreePairCount i j = 0`
whenever `Fintype.card V ≤ j`. -/
theorem edgeDegreePairCount_eq_zero_of_card_le_right {i j : ℕ} (hj : Fintype.card V ≤ j) :
    G.edgeDegreePairCount i j = 0 := by
  rw [edgeDegreePairCount_comm]
  exact G.edgeDegreePairCount_eq_zero_of_card_le_left hj

/-- Every edge degree-pair multiplicity is at most `#G.edgeFinset`. -/
theorem edgeDegreePairCount_le_card_edgeFinset (i j : ℕ) :
    G.edgeDegreePairCount i j ≤ #G.edgeFinset := by
  rw [edgeDegreePairCount_def]
  exact Finset.card_filter_le _ _

/-- Positivity characterization: `0 < G.edgeDegreePairCount i j` if and only if some edge joins a
vertex of degree `i` to a vertex of degree `j`. -/
theorem edgeDegreePairCount_pos_iff_exists_adj (i j : ℕ) :
    0 < G.edgeDegreePairCount i j ↔
      ∃ u v, G.Adj u v ∧ G.degree u = i ∧ G.degree v = j := by
  rw [edgeDegreePairCount_def, Finset.card_pos]
  constructor
  · rintro ⟨e, he⟩
    rcases Finset.mem_filter.mp he with ⟨hedge, hmap⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp hedge
      have hs : s(G.degree u, G.degree v) = s(i, j) := hmap
      rcases Sym2.eq_iff.mp hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, v, hadj, hu, hv⟩
      · exact ⟨v, u, hadj.symm, hv, hu⟩
  · rintro ⟨u, v, hadj, hu, hv⟩
    exact ⟨s(u, v), Finset.mem_filter.mpr
      ⟨G.mem_edgeFinset.mpr hadj, by change s(G.degree u, G.degree v) = s(i, j); rw [hu, hv]⟩⟩

/-- Vanishing characterization: `G.edgeDegreePairCount i j = 0` if and only if no edge joins a
vertex of degree `i` to a vertex of degree `j`. -/
theorem edgeDegreePairCount_eq_zero_iff (i j : ℕ) :
    G.edgeDegreePairCount i j = 0 ↔
      ∀ u v, G.Adj u v → ¬ (G.degree u = i ∧ G.degree v = j) := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, G.edgeDegreePairCount_pos_iff_exists_adj]
  push Not
  rfl

end EdgeDegreePairCount

section EdgeDegreePairCountSpecial

variable {V W : Type*} [Fintype V]

/-- On a `d`-regular finite simple graph, all edges have endpoint degree pair `(d, d)`. -/
theorem IsRegularOfDegree.edgeDegreePairCount_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (h : G.IsRegularOfDegree d) (i j : ℕ) :
    G.edgeDegreePairCount i j = if i = d ∧ j = d then #G.edgeFinset else 0 := by
  rw [edgeDegreePairCount_def]
  have hcongr : (G.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ G.degree v) e = s(i, j)) =
      G.edgeFinset.filter fun _ ↦ i = d ∧ j = d := by
    refine Finset.filter_congr fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      change s(G.degree u, G.degree v) = s(i, j) ↔ i = d ∧ j = d
      rw [h u, h v, Sym2.eq_iff]
      tauto
  rw [hcongr]
  split_ifs with hij
  · simp [hij]
  · simp [hij]

/-- Exact edge degree-pair multiplicities on the complete graph `⊤`. -/
theorem edgeDegreePairCount_top [DecidableEq V] (i j : ℕ) :
    (⊤ : SimpleGraph V).edgeDegreePairCount i j =
      if i = Fintype.card V - 1 ∧ j = Fintype.card V - 1 then (Fintype.card V).choose 2 else 0 := by
  rw [IsRegularOfDegree.top.edgeDegreePairCount_eq, card_edgeFinset_top_eq_card_choose_two]

/-- Graph isomorphisms preserve `SimpleGraph.edgeDegreePairCount`. -/
theorem Iso.edgeDegreePairCount_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (i j : ℕ) :
    G.edgeDegreePairCount i j = H.edgeDegreePairCount i j := by
  rw [edgeDegreePairCount_def, edgeDegreePairCount_def]
  refine Finset.card_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    (fun b hb ↦ ?_)
  · rcases Finset.mem_filter.mp ha with ⟨hae, hdeg⟩
    refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr ?_, ?_⟩
    · induction a using Sym2.ind with
      | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp hae)
    · induction a using Sym2.ind with
      | _ u v =>
        change s(G.degree u, G.degree v) = s(i, j) at hdeg
        change s(H.degree (e u), H.degree (e v)) = s(i, j)
        rwa [e.degree_eq, e.degree_eq]
  · rcases Finset.mem_filter.mp hb with ⟨hbe, hdeg⟩
    refine ⟨Sym2.map e.symm b, Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr ?_, ?_⟩, ?_⟩
    · induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hbe)
    · induction b using Sym2.ind with
      | _ u v =>
        change s(H.degree u, H.degree v) = s(i, j) at hdeg
        change s(G.degree (e.symm u), G.degree (e.symm v)) = s(i, j)
        rwa [← e.degree_eq (e.symm u), ← e.degree_eq (e.symm v),
          e.apply_symm_apply, e.apply_symm_apply]
    · induction b using Sym2.ind with
      | _ u v => simp

end EdgeDegreePairCountSpecial

/-! ### 2. Bounded-Degree Partition and Incidence Identities -/

section IncidenceIdentities

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

private def orderedDegreePair (e : Sym2 V) : ℕ × ℕ :=
  Sym2.lift ⟨fun u v ↦ (min (G.degree u) (G.degree v), max (G.degree u) (G.degree v)),
    fun _ _ ↦ Prod.ext (min_comm _ _) (max_comm _ _)⟩ e

private lemma orderedDegreePair_mk (u v : V) :
    G.orderedDegreePair s(u, v) =
      (min (G.degree u) (G.degree v), max (G.degree u) (G.degree v)) := rfl

private lemma orderedDegreePair_eq_iff {e : Sym2 V} {i j : ℕ} (hij : i ≤ j) :
    G.orderedDegreePair e = (i, j) ↔ Sym2.map (fun v ↦ G.degree v) e = s(i, j) := by
  induction e using Sym2.ind with
  | _ u v =>
    change (min (G.degree u) (G.degree v), max (G.degree u) (G.degree v)) = (i, j) ↔
      s(G.degree u, G.degree v) = s(i, j)
    rw [Prod.mk.injEq, Sym2.eq_iff]
    omega

private lemma sum_edgeFinset_orderedDegreePair {M : Type*} [AddCommMonoid M]
    {B : ℕ} (hB : G.maxDegree ≤ B) (f : ℕ → ℕ → M) :
    (∑ e ∈ G.edgeFinset, f (G.orderedDegreePair e).1 (G.orderedDegreePair e).2) =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, G.edgeDegreePairCount i j • f i j := by
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun p ↦ p.1 ≤ p.2
  have hmaps : ∀ e ∈ G.edgeFinset, G.orderedDegreePair e ∈ S := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      have hu1 : 1 ≤ G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩
      have hv1 : 1 ≤ G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨u, hadj.symm⟩
      have huB : G.degree u ≤ B := (G.degree_le_maxDegree u).trans hB
      have hvB : G.degree v ≤ B := (G.degree_le_maxDegree v).trans hB
      simp only [S, orderedDegreePair_mk, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have heach : ∀ p ∈ S,
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ G.orderedDegreePair e = p),
        f (G.orderedDegreePair e).1 (G.orderedDegreePair e).2) =
      G.edgeDegreePairCount p.1 p.2 • f p.1 p.2 := by
    rintro ⟨i, j⟩ hp
    have hij : i ≤ j := (Finset.mem_filter.mp hp).2
    have hconst :
        (∑ e ∈ G.edgeFinset.filter (fun e ↦ G.orderedDegreePair e = (i, j)),
          f (G.orderedDegreePair e).1 (G.orderedDegreePair e).2) =
        ∑ _e ∈ G.edgeFinset.filter (fun e ↦ G.orderedDegreePair e = (i, j)), f i j :=
      Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    have hfilt :
        G.edgeFinset.filter (fun e ↦ G.orderedDegreePair e = (i, j)) =
          G.edgeFinset.filter (fun e ↦ Sym2.map (fun v ↦ G.degree v) e = s(i, j)) :=
      Finset.filter_congr fun e _ ↦ G.orderedDegreePair_eq_iff hij
    rw [hconst, Finset.sum_const, hfilt, ← edgeDegreePairCount_def]
  rw [Finset.sum_congr rfl heach]
  simp only [S, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  omega

/-- Partition of the edge set by ordered degree pairs:
`∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, G.edgeDegreePairCount i j = #G.edgeFinset` whenever
`G.maxDegree ≤ B`. -/
theorem sum_edgeDegreePairCount_eq_card_edgeFinset {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, G.edgeDegreePairCount i j = #G.edgeFinset := by
  simpa using (G.sum_edgeFinset_orderedDegreePair hB (fun _ _ ↦ (1 : ℕ))).symm

/-- Grouped-degree formula for `SimpleGraph.edgeDegreeSum`:
`G.edgeDegreeSum w hw = ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, m_{i, j}(G) * w i j`
whenever `G.maxDegree ≤ B` and `w` is symmetric. -/
theorem edgeDegreeSum_eq_sum_edgeDegreePairCount {B : ℕ} (hB : G.maxDegree ≤ B)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (G.edgeDegreePairCount i j : ℝ) * w i j := by
  rw [edgeDegreeSum_def, edgeWeightSum_def]
  have hcongr :
      (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (G.degree u) (G.degree v), fun _ _ ↦ hw _ _⟩ e) =
      ∑ e ∈ G.edgeFinset, w (G.orderedDegreePair e).1 (G.orderedDegreePair e).2 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk, orderedDegreePair_mk]
      rcases le_total (G.degree u) (G.degree v) with huv | hvu
      · rw [min_eq_left huv, max_eq_right huv]
      · rw [min_eq_right hvu, max_eq_left hvu, hw]
  rw [hcongr, G.sum_edgeFinset_orderedDegreePair hB w]
  simp [nsmul_eq_mul]

private lemma dart_edge_fiber_eq_pair [DecidableEq V] {u v : V} (huv : G.Adj u v) :
    (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
      {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · cases h; rfl
    · cases h; exact Sym2.eq_swap

private lemma card_dart_filter_degree_eq (i j : ℕ) :
    #(Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i ∧ G.degree d.snd = j) =
      (if j = i then 2 else 1) * G.edgeDegreePairCount i j := by
  classical
  let Dij : Finset G.Dart :=
    Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i ∧ G.degree d.snd = j
  let Eij : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ G.degree v) e = s(i, j)
  have hmaps : ∀ d ∈ Dij, d.edge ∈ Eij := fun d hd ↦ by
    rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr d.edge_mem, ?_⟩
    change s(G.degree d.fst, G.degree d.snd) = s(i, j)
    rw [h1, h2]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have heach : ∀ e ∈ Eij,
      #(Dij.filter fun d ↦ d.edge = e) = if j = i then 2 else 1 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hedge, hmap⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp hedge
      have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
      have hs : s(G.degree u, G.degree v) = s(i, j) := hmap
      have hsub : ∀ d : G.Dart, d.edge = s(u, v) ↔
          d = ⟨(u, v), huv⟩ ∨ d = ⟨(v, u), huv.symm⟩ := fun d ↦ by
        have hmem := Finset.ext_iff.mp (G.dart_edge_fiber_eq_pair huv) d
        simpa [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton] using hmem
      by_cases hji : j = i
      · subst hji
        have huv_deg : G.degree u = j ∧ G.degree v = j := by
          rcases Sym2.eq_iff.mp hs with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> exact ⟨hu, hv⟩
        have hfilt : Dij.filter (fun d ↦ d.edge = s(u, v)) =
            {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
          ext d
          simp only [Dij, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hsub d]
          constructor
          · exact fun ⟨_, hd⟩ ↦ hd
          · rintro (rfl | rfl)
            · exact ⟨⟨huv_deg.1, huv_deg.2⟩, Or.inl rfl⟩
            · exact ⟨⟨huv_deg.2, huv_deg.1⟩, Or.inr rfl⟩
        simp [hfilt, Finset.card_pair hne]
      · rcases Sym2.eq_iff.mp hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hfilt : Dij.filter (fun d ↦ d.edge = s(u, v)) = {⟨(u, v), huv⟩} := by
            ext d
            simp only [Dij, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, hsub d]
            constructor
            · rintro ⟨⟨h1, _⟩, rfl | rfl⟩
              · rfl
              · exact absurd (hv.symm.trans h1) hji
            · rintro rfl
              exact ⟨⟨hu, hv⟩, Or.inl rfl⟩
          simp [hfilt, hji]
        · have hfilt : Dij.filter (fun d ↦ d.edge = s(u, v)) = {⟨(v, u), huv.symm⟩} := by
            ext d
            simp only [Dij, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, hsub d]
            constructor
            · rintro ⟨⟨h1, _⟩, rfl | rfl⟩
              · exact absurd (hu.symm.trans h1) hji
              · rfl
            · rintro rfl
              exact ⟨⟨hv, hu⟩, Or.inr rfl⟩
          simp [hfilt, hji]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm, edgeDegreePairCount_def]

/-- Row-sum incidence identity via dart counting: for any degree upper bound `B` with
`G.maxDegree ≤ B` and any `i : ℕ`,
`∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * G.edgeDegreePairCount i j = i * G.degreeCount i`.
-/
theorem sum_edgeDegreePairCount_row_eq_mul_degreeCount {B : ℕ} (hB : G.maxDegree ≤ B) (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * G.edgeDegreePairCount i j =
      i * G.degreeCount i := by
  classical
  let D : Finset G.Dart := Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i
  have hmaps_fst : ∀ d ∈ D, d.fst ∈ Finset.univ.filter fun v : V ↦ G.degree v = i :=
    fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩
  have hcard_fst : #D = i * G.degreeCount i := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_fst]
    have hfib : ∀ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = i),
        #(D.filter fun d ↦ d.fst = v) = i := fun v hv ↦ by
      have hdeg : G.degree v = i := (Finset.mem_filter.mp hv).2
      have hfilt : D.filter (fun d ↦ d.fst = v) =
          Finset.univ.filter fun d : G.Dart ↦ d.fst = v := by
        ext d
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hdeg, h⟩⟩
      rw [hfilt, G.dart_fst_fiber_card_eq_degree v, hdeg]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm, degreeCount_def]
  have hmaps_snd : ∀ d ∈ D, G.degree d.snd ∈ Finset.Icc 1 B := fun d _ ↦
    Finset.mem_Icc.mpr
      ⟨(G.degree_pos_iff_exists_adj d.snd).mpr ⟨d.fst, d.adj.symm⟩,
        (G.degree_le_maxDegree d.snd).trans hB⟩
  have hcard_snd :
      #D = ∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * G.edgeDegreePairCount i j := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_snd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfilt : (D.filter fun d ↦ G.degree d.snd = j) =
        Finset.univ.filter fun d : G.Dart ↦ G.degree d.fst = i ∧ G.degree d.snd = j := by
      ext d
      simp [D, Finset.mem_filter]
    rw [hfilt, G.card_dart_filter_degree_eq i j]
  exact hcard_snd.symm.trans hcard_fst

/-- Split row-sum incidence identity for `1 ≤ i ≤ B`:
`(∑ j ∈ Finset.Ico 1 i, m_{j, i}) + 2 * m_{i, i} + (∑ j ∈ Finset.Ioc i B, m_{i, j}) = i * n_i`.
-/
theorem sum_edgeDegreePairCount_split_eq_mul_degreeCount {B : ℕ} (hB : G.maxDegree ≤ B)
    {i : ℕ} (hi1 : 1 ≤ i) (hiB : i ≤ B) :
    (∑ j ∈ Finset.Ico 1 i, G.edgeDegreePairCount j i) + 2 * G.edgeDegreePairCount i i +
        (∑ j ∈ Finset.Ioc i B, G.edgeDegreePairCount i j) =
      i * G.degreeCount i := by
  rw [← G.sum_edgeDegreePairCount_row_eq_mul_degreeCount hB i]
  have hIcc : Finset.Icc 1 B = Finset.Icc 1 i ∪ Finset.Ioc i B := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Ioc i B) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    have h1 := (Finset.mem_Icc.mp hj1).2
    have h2 := (Finset.mem_Ioc.mp hj2).1
    omega
  have hIcc_i : Finset.Icc 1 i = insert i (Finset.Ico 1 i) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_union hdisj, hIcc_i, Finset.sum_insert (by simp)]
  have hlt : ∑ j ∈ Finset.Ico 1 i, (if j = i then 2 else 1) * G.edgeDegreePairCount i j =
      ∑ j ∈ Finset.Ico 1 i, G.edgeDegreePairCount j i := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_Ico.mp hj).2.ne
    simp [hji, G.edgeDegreePairCount_comm]
  have hgt : ∑ j ∈ Finset.Ioc i B, (if j = i then 2 else 1) * G.edgeDegreePairCount i j =
      ∑ j ∈ Finset.Ioc i B, G.edgeDegreePairCount i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : j ≠ i := (Finset.mem_Ioc.mp hj).1.ne'
    simp [hij]
  simp only [ite_true, hlt, hgt]
  ring

private lemma sum_Icc_Icc_swap {M : Type*} [AddCommMonoid M] (B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, f i j) =
      ∑ j ∈ Finset.Icc 1 B, ∑ i ∈ Finset.Icc 1 j, f i j := by
  have h1 : (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, f i j) =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc 1 B, if i ≤ j then f i j else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    omega
  have h2 : (∑ j ∈ Finset.Icc 1 B, ∑ i ∈ Finset.Icc 1 j, f i j) =
      ∑ j ∈ Finset.Icc 1 B, ∑ i ∈ Finset.Icc 1 B, if i ≤ j then f i j else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hjB : j ≤ B := (Finset.mem_Icc.mp hj).2
    omega
  rw [h1, h2, Finset.sum_comm]

private lemma sum_Icc_add_sum_Icc_eq {B i : ℕ} (hi1 : 1 ≤ i) (hiB : i ≤ B) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.Icc i B, f j) + (∑ j ∈ Finset.Icc 1 i, f j) =
      ∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * f j := by
  have hunion : Finset.Icc i B ∪ Finset.Icc 1 i = Finset.Icc 1 B := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hinter : Finset.Icc i B ∩ Finset.Icc 1 i = {i} := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hui := Finset.sum_union_inter (s₁ := Finset.Icc i B) (s₂ := Finset.Icc 1 i) (f := f)
  rw [hunion, hinter, Finset.sum_singleton] at hui
  rw [← hui]
  have hsplit : ∑ j ∈ Finset.Icc 1 B, (if j = i then 2 else 1) * f j =
      ∑ j ∈ Finset.Icc 1 B, (f j + if j = i then f j else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.Icc 1 B) i f]
  simp [Finset.mem_Icc.mpr ⟨hi1, hiB⟩]

/-- Reciprocal degree-pair identity: for any `B` with `G.maxDegree ≤ B`,
`∑ i ∈ Icc 1 B, ∑ j ∈ Icc i B, (1 / i + 1 / j) * m_{i, j}(G) = ∑ i ∈ Icc 1 B, n_i(G)`. -/
theorem sum_inv_add_inv_mul_edgeDegreePairCount_eq_sum_degreeCount {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * (G.edgeDegreePairCount i j : ℝ) =
      ∑ i ∈ Finset.Icc 1 B, (G.degreeCount i : ℝ) := by
  have hsplit :
      (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * (G.edgeDegreePairCount i j : ℝ)) =
      (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((1 : ℝ) / (i : ℝ)) * (G.edgeDegreePairCount i j : ℝ)) +
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((1 : ℝ) / (j : ℝ)) * (G.edgeDegreePairCount i j : ℝ) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  have hswap :
      (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((1 : ℝ) / (j : ℝ)) * (G.edgeDegreePairCount i j : ℝ)) =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc 1 i,
        ((1 : ℝ) / (i : ℝ)) * (G.edgeDegreePairCount i j : ℝ) := by
    rw [sum_Icc_Icc_swap B (fun i j ↦ ((1 : ℝ) / (j : ℝ)) * (G.edgeDegreePairCount i j : ℝ))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [G.edgeDegreePairCount_comm j i]
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hiB⟩
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Nat.cast_sum, ← Nat.cast_sum,
    ← Nat.cast_add, sum_Icc_add_sum_Icc_eq hi1 hiB (G.edgeDegreePairCount i),
    G.sum_edgeDegreePairCount_row_eq_mul_degreeCount hB i, Nat.cast_mul]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hi0]

/-- Connected nontrivial consequence of the reciprocal degree-pair identity: for a connected
finite graph on at least two vertices with `G.maxDegree ≤ B`,
`∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (1 / i + 1 / j) * m_{i, j}(G) = |V|`. -/
theorem sum_inv_add_inv_mul_edgeDegreePairCount_eq_card [Nontrivial V] (hconn : G.Connected)
    {B : ℕ} (hB : G.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * (G.edgeDegreePairCount i j : ℝ) =
      (Fintype.card V : ℝ) := by
  rw [G.sum_inv_add_inv_mul_edgeDegreePairCount_eq_sum_degreeCount hB, ← Nat.cast_sum,
    sum_Icc_degreeCount_eq_card hconn hB]

end IncidenceIdentities

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete witnesses on `P₃`: `m_{1, 2}(P₃) = 2`, while `m_{1, 1}(P₃) = m_{2, 2}(P₃) = 0`. -/
theorem edgeDegreePairCount_pathGraph_three_one_two :
    (pathGraph 3).edgeDegreePairCount 1 2 = 2 := by
  decide

/-- Diagonal degree pairs vanish on `P₃`: `m_{1, 1}(P₃) = 0` and `m_{2, 2}(P₃) = 0`. -/
theorem edgeDegreePairCount_pathGraph_three_diag :
    (pathGraph 3).edgeDegreePairCount 1 1 = 0 ∧
      (pathGraph 3).edgeDegreePairCount 2 2 = 0 := by
  decide

/-- Concrete connected non-regular witness on `P₃` verifying
`sum_inv_add_inv_mul_edgeDegreePairCount_eq_card`. -/
theorem sum_inv_add_inv_mul_edgeDegreePairCount_pathGraph_three :
    ∑ i ∈ Finset.Icc (1 : ℕ) 2, ∑ j ∈ Finset.Icc i 2,
        ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) *
          ((pathGraph 3).edgeDegreePairCount i j : ℝ) = 3 := by
  have hB : (pathGraph 3).maxDegree ≤ 2 := by decide
  have hc : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  simpa using (pathGraph 3).sum_inv_add_inv_mul_edgeDegreePairCount_eq_card hc hB

/-- Concrete positive witness on `K₃`: `(⊤ : SimpleGraph (Fin 3)).edgeDegreePairCount 2 2 = 3`. -/
theorem edgeDegreePairCount_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).edgeDegreePairCount 2 2 = 3 := by
  rw [edgeDegreePairCount_top]
  decide

/-- Negative/edgeless witness on `K̄₃`:
`(⊥ : SimpleGraph (Fin 3)).edgeDegreePairCount 1 2 = 0`, and the reciprocal degree-pair sum
is `0 ≠ 3` (showing connectedness cannot be dropped in
`sum_inv_add_inv_mul_edgeDegreePairCount_eq_card`). -/
theorem edgeDegreePairCount_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).edgeDegreePairCount 1 2 = 0 := by
  simp

/-- Sharpness witness on `K̄₃`: without connectedness, the reciprocal degree-pair sum is `0`
rather than `|V| = 3`. -/
theorem sum_inv_add_inv_mul_edgeDegreePairCount_bot_fin_three (B : ℕ) :
    ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) *
          ((⊥ : SimpleGraph (Fin 3)).edgeDegreePairCount i j : ℝ) = 0 := by
  simp

end Witnesses

end SimpleGraph
