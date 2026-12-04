module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Edge Hamming Distance and Metric Space on Finite Simple Graphs

This module develops the edge Hamming distance `PaperLib.SimpleGraph.edgeHammingDist` on finite
simple graphs and equips the canonical type synonym `PaperLib.SimpleGraph.EdgeHamming V` with its
discrete metric and measurable structures.

1. **Symmetric-difference edge counts (`edgeHammingDist`)**: for any finite vertex type `V`,
   `PaperLib.SimpleGraph.edgeHammingDist G H` counts the edges in
   `symmDiff G.edgeFinset H.edgeFinset` without leaking decidability assumptions into its
   signature, with `Set.ncard`, `edgeFinset`, and directed set-difference (`\`) decompositions.
2. **Off-diagonal pair indicator sums and random-graph expectations**: exact representations of
   `edgeHammingDist G H` as sums of `{0, 1}` edge-indicator differences (in `ℕ`, `ℝ` `L¹`, and
   `ℝ` `L²`) over `SimpleGraph.nonDiagSym2Finset V`, together with the closed-form expected edge
   Hamming distance under `SimpleGraph.inhomogeneousRandomMeasure V p`.
3. **Metric and Boolean-algebra identities**: reflexivity, symmetry, identity of indiscernibles,
   triangle inequality, evaluations against `⊥` and `⊤`, complement invariance, symmetric-difference
   translation invariance, and the upper bound `(Fintype.card V).choose 2`.
4. **`PaperLib.SimpleGraph.EdgeHamming V` metric-space wrapper**: canonical equivalences
   `toEdgeHamming` and `ofEdgeHamming`, pullback `MeasurableSpace` and
   `measurableEquivEdgeHamming`, `Countable` measurable singletons, `Nonempty`, `Fintype`,
   scoped `DecidableEq`, `MetricSpace`, `DiscreteTopology`, and
   `BorelSpace` / `OpensMeasurableSpace` instances.

## Main declarations

- `PaperLib.SimpleGraph.edgeSet_symmDiff`, `PaperLib.SimpleGraph.edgeFinset_symmDiff`,
  `PaperLib.SimpleGraph.edgeHammingDist`, `PaperLib.SimpleGraph.edgeHammingDist_eq_ncard`,
  `PaperLib.SimpleGraph.edgeHammingDist_def`,
  `PaperLib.SimpleGraph.edgeHammingDist_eq_ncard_symmDiff`,
  `PaperLib.SimpleGraph.edgeHammingDist_eq_card_sdiff_add`,
  `PaperLib.SimpleGraph.edgeHammingDist_eq_ncard_sdiff_add`.
- `PaperLib.SimpleGraph.edgeHammingDist_eq_sum_indicator_nonDiagSym2Finset`,
  `PaperLib.SimpleGraph.edgeHammingDist_eq_sum_ite_nonDiagSym2Finset`,
  `PaperLib.SimpleGraph.edgeHammingDist_eq_sum_nonDiagSym2Finset`,
  `PaperLib.SimpleGraph.edgeHammingDist_eq_sum_sq_nonDiagSym2Finset`,
  `PaperLib.SimpleGraph.integral_edgeHammingDist_inhomogeneousRandomMeasure`.
- `PaperLib.SimpleGraph.edgeHammingDist_self`, `PaperLib.SimpleGraph.edgeHammingDist_comm`,
  `PaperLib.SimpleGraph.edgeHammingDist_eq_zero_iff`,
  `PaperLib.SimpleGraph.edgeHammingDist_ne_zero_iff`,
  `PaperLib.SimpleGraph.edgeHammingDist_pos_iff`,
  `PaperLib.SimpleGraph.edgeHammingDist_triangle`,
  `PaperLib.SimpleGraph.edgeHammingDist_bot_right`,
  `PaperLib.SimpleGraph.edgeHammingDist_bot_left`,
  `PaperLib.SimpleGraph.edgeHammingDist_bot_right_eq_card_edgeFinset`,
  `PaperLib.SimpleGraph.edgeHammingDist_bot_left_eq_card_edgeFinset`,
  `PaperLib.SimpleGraph.edgeHammingDist_top_right`,
  `PaperLib.SimpleGraph.edgeHammingDist_top_left`,
  `PaperLib.SimpleGraph.edgeHammingDist_bot_top`,
  `PaperLib.SimpleGraph.edgeHammingDist_top_bot`,
  `PaperLib.SimpleGraph.edgeHammingDist_compl_compl`,
  `PaperLib.SimpleGraph.edgeHammingDist_self_compl`,
  `PaperLib.SimpleGraph.edgeHammingDist_compl_self`,
  `PaperLib.SimpleGraph.edgeHammingDist_symmDiff_left`,
  `PaperLib.SimpleGraph.edgeHammingDist_symmDiff_right`,
  `PaperLib.SimpleGraph.edgeHammingDist_le_choose_two`,
  `PaperLib.SimpleGraph.edgeHammingDist_of_le`.
- `PaperLib.SimpleGraph.EdgeHamming`, `PaperLib.SimpleGraph.toEdgeHamming`,
  `PaperLib.SimpleGraph.ofEdgeHamming`, `PaperLib.SimpleGraph.ofEdgeHamming_toEdgeHamming`,
  `PaperLib.SimpleGraph.toEdgeHamming_ofEdgeHamming`, `PaperLib.SimpleGraph.toEdgeHamming_inj`,
  `PaperLib.SimpleGraph.ofEdgeHamming_inj`, `PaperLib.SimpleGraph.measurable_ofEdgeHamming`,
  `PaperLib.SimpleGraph.measurable_toEdgeHamming`,
  `PaperLib.SimpleGraph.measurableEquivEdgeHamming`,
  `PaperLib.SimpleGraph.EdgeHamming.dist_eq_edgeHammingDist`,
  `PaperLib.SimpleGraph.EdgeHamming.dist_toEdgeHamming`,
  `PaperLib.SimpleGraph.EdgeHamming.nndist_toEdgeHamming`.
-/

public section

open Finset MeasureTheory SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Symmetric difference of edge sets and `edgeHammingDist` -/

section Defs

/-- The edge set of the symmetric difference of two simple graphs is the symmetric difference of
their edge sets. -/
@[simp]
theorem edgeSet_symmDiff {V : Type*} (G H : SimpleGraph V) :
    (symmDiff G H).edgeSet = symmDiff G.edgeSet H.edgeSet := by
  simp [symmDiff_def]

/-- Finiteness of the edge set of `symmDiff G H` from finiteness of the edge sets of `G` and
`H`. -/
scoped instance fintypeEdgeSetSymmDiff {V : Type*} [DecidableEq V] (G H : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype H.edgeSet] : Fintype (symmDiff G H).edgeSet := by
  rw [symmDiff_def]
  infer_instance

/-- The edge finset of `symmDiff G H` is the symmetric difference of `G.edgeFinset` and
`H.edgeFinset`. -/
@[simp]
theorem edgeFinset_symmDiff {V : Type*} [DecidableEq V] (G H : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype H.edgeSet] [Fintype (symmDiff G H).edgeSet] :
    (symmDiff G H).edgeFinset = symmDiff G.edgeFinset H.edgeFinset := by
  rw [← Finset.coe_inj, coe_edgeFinset, Finset.coe_symmDiff, coe_edgeFinset, coe_edgeFinset,
    edgeSet_symmDiff]

/-- The edge Hamming distance between two simple graphs `G` and `H` on a finite vertex type `V`,
defined as the number of edges in the symmetric difference of their edge finsets. -/
noncomputable def edgeHammingDist {V : Type*} [Fintype V] (G H : SimpleGraph V) : ℕ := by
  classical exact #(symmDiff G.edgeFinset H.edgeFinset)

/-- The edge Hamming distance equals `(symmDiff G.edgeSet H.edgeSet).ncard`. -/
theorem edgeHammingDist_eq_ncard {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    edgeHammingDist G H = (symmDiff G.edgeSet H.edgeSet).ncard := by
  unfold edgeHammingDist
  classical
  rw [← Set.ncard_coe_finset, Finset.coe_symmDiff, coe_edgeFinset, coe_edgeFinset]

/-- Definitional formula for `PaperLib.SimpleGraph.edgeHammingDist` in terms of `edgeFinset` under
any decidable equality and edge-finiteness instances. -/
theorem edgeHammingDist_def {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [Fintype G.edgeSet] [Fintype H.edgeSet] :
    edgeHammingDist G H = #(symmDiff G.edgeFinset H.edgeFinset) := by
  rw [edgeHammingDist_eq_ncard, ← coe_edgeFinset (G := G), ← coe_edgeFinset (G := H),
    ← Finset.coe_symmDiff, Set.ncard_coe_finset]

/-- The edge Hamming distance between `G` and `H` is the edge count of the graph symmetric
difference `symmDiff G H`. -/
theorem edgeHammingDist_eq_ncard_symmDiff {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    edgeHammingDist G H = (symmDiff G H).edgeSet.ncard := by
  rw [edgeHammingDist_eq_ncard, edgeSet_symmDiff]

/-- Decomposition of `edgeHammingDist G H` as the sum of directed `edgeFinset` difference
counts. -/
theorem edgeHammingDist_eq_card_sdiff_add {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [Fintype G.edgeSet] [Fintype H.edgeSet] :
    edgeHammingDist G H = #(G.edgeFinset \ H.edgeFinset) + #(H.edgeFinset \ G.edgeFinset) := by
  rw [edgeHammingDist_def, symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

/-- Decomposition of `edgeHammingDist G H` as the sum of directed `Set.ncard` edge-difference
counts without decidability assumptions. -/
theorem edgeHammingDist_eq_ncard_sdiff_add {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    edgeHammingDist G H = (G \ H).edgeSet.ncard + (H \ G).edgeSet.ncard := by
  classical
  rw [edgeHammingDist_eq_card_sdiff_add, ← edgeFinset_sdiff, ← edgeFinset_sdiff,
    ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, coe_edgeFinset, coe_edgeFinset]

end Defs

/-! ### 2. Off-diagonal indicator sum representations and random-graph expectation -/

section IndicatorSums

private lemma filter_nonDiagSym2Finset_symmDiff {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [Fintype G.edgeSet] [Fintype H.edgeSet]
    [DecidablePred (· ∈ symmDiff G.edgeSet H.edgeSet)] :
    (nonDiagSym2Finset V).filter (· ∈ symmDiff G.edgeSet H.edgeSet) =
      symmDiff G.edgeFinset H.edgeFinset := by
  ext e
  simp only [Finset.mem_filter, mem_nonDiagSym2Finset_iff, Finset.mem_symmDiff, mem_edgeFinset,
    Set.mem_symmDiff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨heG, _⟩ | ⟨heH, _⟩
  · exact G.not_isDiag_of_mem_edgeSet heG
  · exact H.not_isDiag_of_mem_edgeSet heH

/-- Exact `ℕ` indicator-sum representation of `edgeHammingDist G H` over `nonDiagSym2Finset V`
using `Set.indicator`. -/
theorem edgeHammingDist_eq_sum_indicator_nonDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) :
    edgeHammingDist G H =
      ∑ e ∈ nonDiagSym2Finset V, (symmDiff G.edgeSet H.edgeSet).indicator 1 e := by
  classical
  rw [edgeHammingDist_def, ← filter_nonDiagSym2Finset_symmDiff G H, Finset.card_filter]
  exact Finset.sum_congr rfl fun e _ ↦ by
    by_cases he : e ∈ symmDiff G.edgeSet H.edgeSet <;> simp [he]

/-- Exact `ℕ` `ite`-indicator sum representation of `edgeHammingDist G H` over
`nonDiagSym2Finset V`. -/
theorem edgeHammingDist_eq_sum_ite_nonDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] [DecidablePred (· ∈ H.edgeSet)] :
    edgeHammingDist G H =
      ∑ e ∈ nonDiagSym2Finset V, if ¬(e ∈ G.edgeSet ↔ e ∈ H.edgeSet) then 1 else 0 := by
  classical
  rw [edgeHammingDist_def, ← filter_nonDiagSym2Finset_symmDiff G H, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases heG : e ∈ G.edgeSet <;> by_cases heH : e ∈ H.edgeSet <;>
    simp [Set.mem_symmDiff, heG, heH]

/-- Exact `ℝ` `L¹` edge-indicator sum representation of `edgeHammingDist G H` over
`nonDiagSym2Finset V`. -/
theorem edgeHammingDist_eq_sum_nonDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] [DecidablePred (· ∈ H.edgeSet)] :
    (edgeHammingDist G H : ℝ) =
      ∑ e ∈ nonDiagSym2Finset V,
        |(if e ∈ G.edgeSet then (1 : ℝ) else 0) - if e ∈ H.edgeSet then 1 else 0| := by
  rw [edgeHammingDist_eq_sum_ite_nonDiagSym2Finset (G := G) (H := H), Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases heG : e ∈ G.edgeSet <;> by_cases heH : e ∈ H.edgeSet <;> simp [heG, heH]

/-- Exact `ℝ` squared edge-indicator sum representation of `edgeHammingDist G H` over
`nonDiagSym2Finset V`: because edge indicators take values in `{0, 1}`, squared and absolute
indicator differences coincide termwise. -/
theorem edgeHammingDist_eq_sum_sq_nonDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] [DecidablePred (· ∈ H.edgeSet)] :
    (edgeHammingDist G H : ℝ) =
      ∑ e ∈ nonDiagSym2Finset V,
        ((if e ∈ G.edgeSet then (1 : ℝ) else 0) - if e ∈ H.edgeSet then 1 else 0) ^ 2 := by
  rw [edgeHammingDist_eq_sum_nonDiagSym2Finset (G := G) (H := H)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases heG : e ∈ G.edgeSet <;> by_cases heH : e ∈ H.edgeSet <;> norm_num [heG, heH]

/-- Exact expected edge Hamming distance from a random graph sampled from
`inhomogeneousRandomMeasure V p` to any deterministic target graph `H`. -/
theorem integral_edgeHammingDist_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) (H : SimpleGraph V)
    [DecidablePred (· ∈ H.edgeSet)] :
    ∫ G, (edgeHammingDist G H : ℝ) ∂(inhomogeneousRandomMeasure V p) =
      ∑ e ∈ nonDiagSym2Finset V, if e ∈ H.edgeSet then 1 - (p e : ℝ) else (p e : ℝ) := by
  have hpoint : ∀ G : SimpleGraph V,
      (edgeHammingDist G H : ℝ) =
        ∑ e ∈ nonDiagSym2Finset V,
          if e ∈ H.edgeSet then
            1 - ({G' : SimpleGraph V | e ∈ G'.edgeSet}).indicator (1 : SimpleGraph V → ℝ) G
          else
            ({G' : SimpleGraph V | e ∈ G'.edgeSet}).indicator (1 : SimpleGraph V → ℝ) G := by
    intro G
    classical
    rw [edgeHammingDist_eq_sum_nonDiagSym2Finset (G := G) (H := H)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases heG : e ∈ G.edgeSet <;> by_cases heH : e ∈ H.edgeSet <;> simp [heG, heH]
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hnd : ¬ e.IsDiag := mem_nonDiagSym2Finset_iff.mp he
  have hm : MeasurableSet {G' : SimpleGraph V | e ∈ G'.edgeSet} := (Set.toFinite _).measurableSet
  by_cases heH : e ∈ H.edgeSet
  · simp only [heH, ↓reduceIte]
    rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_indicator_one hm,
      inhomogeneousRandomMeasure_real_edge_mem p hnd]
  · simp only [heH, ↓reduceIte]
    rw [integral_indicator_one hm, inhomogeneousRandomMeasure_real_edge_mem p hnd]

end IndicatorSums

/-! ### 3. Metric and Boolean-algebra identities for `edgeHammingDist` -/

section MetricIdentities

variable {V : Type*} [Fintype V]

/-- The edge Hamming distance from any graph to itself is `0`. -/
@[simp, grind =]
theorem edgeHammingDist_self (G : SimpleGraph V) : edgeHammingDist G G = 0 := by
  rw [edgeHammingDist_eq_ncard, symmDiff_self, Set.bot_eq_empty, Set.ncard_empty]

/-- The edge Hamming distance is symmetric. -/
theorem edgeHammingDist_comm (G H : SimpleGraph V) :
    edgeHammingDist G H = edgeHammingDist H G := by
  rw [edgeHammingDist_eq_ncard, symmDiff_comm, ← edgeHammingDist_eq_ncard]

/-- Two graphs on a finite vertex type have zero edge Hamming distance if and only if they are
equal. -/
@[simp, grind =]
theorem edgeHammingDist_eq_zero_iff {G H : SimpleGraph V} :
    edgeHammingDist G H = 0 ↔ G = H := by
  classical
  rw [edgeHammingDist_def, Finset.card_eq_zero, ← Finset.bot_eq_empty, symmDiff_eq_bot,
    edgeFinset_inj]

/-- Two graphs have nonzero edge Hamming distance if and only if they are distinct. -/
theorem edgeHammingDist_ne_zero_iff {G H : SimpleGraph V} :
    edgeHammingDist G H ≠ 0 ↔ G ≠ H :=
  edgeHammingDist_eq_zero_iff.not

/-- Two graphs have strictly positive edge Hamming distance if and only if they are distinct. -/
@[simp, grind =]
theorem edgeHammingDist_pos_iff {G H : SimpleGraph V} :
    0 < edgeHammingDist G H ↔ G ≠ H :=
  Nat.pos_iff_ne_zero.trans edgeHammingDist_ne_zero_iff

/-- Triangle inequality for `PaperLib.SimpleGraph.edgeHammingDist`. -/
theorem edgeHammingDist_triangle (G H K : SimpleGraph V) :
    edgeHammingDist G K ≤ edgeHammingDist G H + edgeHammingDist H K := by
  classical
  rw [edgeHammingDist_def, edgeHammingDist_def, edgeHammingDist_def]
  exact (Finset.card_le_card (symmDiff_triangle G.edgeFinset H.edgeFinset K.edgeFinset)).trans
    (Finset.card_union_le _ _)

/-- Distance to the empty graph `⊥` on the right is `G.edgeSet.ncard`. -/
@[simp]
theorem edgeHammingDist_bot_right (G : SimpleGraph V) :
    edgeHammingDist G ⊥ = G.edgeSet.ncard := by
  rw [edgeHammingDist_eq_ncard, edgeSet_bot, ← Set.bot_eq_empty, symmDiff_bot]

/-- Distance from the empty graph `⊥` on the left is `G.edgeSet.ncard`. -/
@[simp]
theorem edgeHammingDist_bot_left (G : SimpleGraph V) :
    edgeHammingDist ⊥ G = G.edgeSet.ncard := by
  rw [edgeHammingDist_comm, edgeHammingDist_bot_right]

/-- Distance to `⊥` on the right equals `#G.edgeFinset` when `G.edgeSet` carries a `Fintype`
instance. -/
theorem edgeHammingDist_bot_right_eq_card_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    edgeHammingDist G ⊥ = #G.edgeFinset := by
  rw [edgeHammingDist_bot_right, ← Set.ncard_coe_finset, coe_edgeFinset]

/-- Distance from `⊥` on the left equals `#G.edgeFinset` when `G.edgeSet` carries a `Fintype`
instance. -/
theorem edgeHammingDist_bot_left_eq_card_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    edgeHammingDist ⊥ G = #G.edgeFinset := by
  rw [edgeHammingDist_comm, edgeHammingDist_bot_right_eq_card_edgeFinset]

/-- Distance from `G` to the complete graph `⊤` equals
`(Fintype.card V).choose 2 - G.edgeSet.ncard` (the number of non-edges of `G`). -/
theorem edgeHammingDist_top_right (G : SimpleGraph V) :
    edgeHammingDist G ⊤ = (Fintype.card V).choose 2 - G.edgeSet.ncard := by
  classical
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := edgeFinset_mono le_top
  have hsymm : symmDiff G.edgeFinset (⊤ : SimpleGraph V).edgeFinset =
      (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
    rw [symmDiff_of_le hsub]
  rw [edgeHammingDist_def, hsymm, Finset.card_sdiff_of_subset hsub,
    card_edgeFinset_top_eq_card_choose_two, ← Set.ncard_coe_finset, coe_edgeFinset]

/-- Distance from the complete graph `⊤` to `G` equals
`(Fintype.card V).choose 2 - G.edgeSet.ncard`. -/
theorem edgeHammingDist_top_left (G : SimpleGraph V) :
    edgeHammingDist ⊤ G = (Fintype.card V).choose 2 - G.edgeSet.ncard := by
  rw [edgeHammingDist_comm, edgeHammingDist_top_right]

/-- Distance between the empty graph `⊥` and the complete graph `⊤` is
`(Fintype.card V).choose 2`. -/
theorem edgeHammingDist_bot_top :
    edgeHammingDist (⊥ : SimpleGraph V) ⊤ = (Fintype.card V).choose 2 := by
  simp [edgeHammingDist_top_right]

/-- Distance between the complete graph `⊤` and the empty graph `⊥` is
`(Fintype.card V).choose 2`. -/
theorem edgeHammingDist_top_bot :
    edgeHammingDist (⊤ : SimpleGraph V) ⊥ = (Fintype.card V).choose 2 := by
  rw [edgeHammingDist_comm, edgeHammingDist_bot_top]

/-- Complementing both graphs preserves edge Hamming distance. -/
@[simp]
theorem edgeHammingDist_compl_compl (G H : SimpleGraph V) :
    edgeHammingDist Gᶜ Hᶜ = edgeHammingDist G H := by
  have h : symmDiff Gᶜ Hᶜ = symmDiff G H := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [symmDiff_def]
    · by_cases hG : G.Adj u v <;> by_cases hH : H.Adj u v <;> simp [symmDiff_def, huv, hG, hH]
  rw [edgeHammingDist_eq_ncard_symmDiff, h, ← edgeHammingDist_eq_ncard_symmDiff]

/-- Every graph is at maximum distance `(Fintype.card V).choose 2` from its graph complement
`Gᶜ`. -/
@[simp]
theorem edgeHammingDist_self_compl (G : SimpleGraph V) :
    edgeHammingDist G Gᶜ = (Fintype.card V).choose 2 := by
  have h : symmDiff G Gᶜ = ⊤ := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [symmDiff_def]
    · simp [symmDiff_def, huv]
  rw [edgeHammingDist_eq_ncard_symmDiff, h, ← edgeHammingDist_bot_right, edgeHammingDist_top_bot]

/-- The distance from `Gᶜ` to `G` is `(Fintype.card V).choose 2`. -/
@[simp]
theorem edgeHammingDist_compl_self (G : SimpleGraph V) :
    edgeHammingDist Gᶜ G = (Fintype.card V).choose 2 := by
  rw [edgeHammingDist_comm, edgeHammingDist_self_compl]

/-- Left translation by `symmDiff G` on `SimpleGraph V` is an isometry for `edgeHammingDist`. -/
@[simp]
theorem edgeHammingDist_symmDiff_left (G H K : SimpleGraph V) :
    edgeHammingDist (symmDiff G H) (symmDiff G K) = edgeHammingDist H K := by
  have h : symmDiff (symmDiff G H) (symmDiff G K) = symmDiff H K := by
    ext u v
    by_cases hG : G.Adj u v <;> by_cases hH : H.Adj u v <;> by_cases hK : K.Adj u v <;>
      simp [symmDiff_def, hG, hH, hK]
  rw [edgeHammingDist_eq_ncard_symmDiff, h, ← edgeHammingDist_eq_ncard_symmDiff]

/-- Right translation by `symmDiff · G` on `SimpleGraph V` is an isometry for `edgeHammingDist`. -/
@[simp]
theorem edgeHammingDist_symmDiff_right (G H K : SimpleGraph V) :
    edgeHammingDist (symmDiff H G) (symmDiff K G) = edgeHammingDist H K := by
  rw [symmDiff_comm H G, symmDiff_comm K G, edgeHammingDist_symmDiff_left]

/-- Every edge Hamming distance on `V` is bounded above by `(Fintype.card V).choose 2`. -/
theorem edgeHammingDist_le_choose_two (G H : SimpleGraph V) :
    edgeHammingDist G H ≤ (Fintype.card V).choose 2 := by
  classical
  rw [edgeHammingDist_eq_ncard_symmDiff, ← coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_le_card_choose_two

/-- When `G ≤ H`, `edgeHammingDist G H` equals `H.edgeSet.ncard - G.edgeSet.ncard`. -/
theorem edgeHammingDist_of_le {G H : SimpleGraph V} (hGH : G ≤ H) :
    edgeHammingDist G H = H.edgeSet.ncard - G.edgeSet.ncard := by
  classical
  have hsub : G.edgeFinset ⊆ H.edgeFinset := edgeFinset_mono hGH
  rw [edgeHammingDist_def, symmDiff_of_le hsub, Finset.card_sdiff_of_subset hsub,
    ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, coe_edgeFinset, coe_edgeFinset]

end MetricIdentities

/-! ### 4. The `PaperLib.SimpleGraph.EdgeHamming` metric-space wrapper -/

section EdgeHammingType

/-- Type synonym for `SimpleGraph V` equipped with the edge Hamming metric `edgeHammingDist` on
finite vertex types `V` and the canonical pullback measurable structure. -/
@[expose]
def EdgeHamming (V : Type*) : Type _ := SimpleGraph V

/-- Canonical equivalence from `SimpleGraph V` to the metric-space type synonym `EdgeHamming V`. -/
@[expose, match_pattern]
def toEdgeHamming {V : Type*} : SimpleGraph V ≃ EdgeHamming V :=
  Equiv.refl _

/-- Canonical equivalence from `EdgeHamming V` back to `SimpleGraph V`. -/
@[expose, match_pattern]
def ofEdgeHamming {V : Type*} : EdgeHamming V ≃ SimpleGraph V :=
  Equiv.refl _

@[simp]
theorem toEdgeHamming_symm_eq {V : Type*} : (@toEdgeHamming V).symm = ofEdgeHamming :=
  rfl

@[simp]
theorem ofEdgeHamming_symm_eq {V : Type*} : (@ofEdgeHamming V).symm = toEdgeHamming :=
  rfl

@[simp, grind =]
theorem ofEdgeHamming_toEdgeHamming {V : Type*} (G : SimpleGraph V) :
    ofEdgeHamming (toEdgeHamming G) = G :=
  rfl

@[simp, grind =]
theorem toEdgeHamming_ofEdgeHamming {V : Type*} (x : EdgeHamming V) :
    toEdgeHamming (ofEdgeHamming x) = x :=
  rfl

@[simp]
theorem toEdgeHamming_trans_ofEdgeHamming {V : Type*} :
    (@toEdgeHamming V).trans ofEdgeHamming = Equiv.refl _ :=
  rfl

@[simp]
theorem ofEdgeHamming_trans_toEdgeHamming {V : Type*} :
    (@ofEdgeHamming V).trans toEdgeHamming = Equiv.refl _ :=
  rfl

/-- `toEdgeHamming` is injective (`toEdgeHamming G = toEdgeHamming H ↔ G = H`). -/
theorem toEdgeHamming_inj {V : Type*} {G H : SimpleGraph V} :
    toEdgeHamming G = toEdgeHamming H ↔ G = H :=
  Iff.rfl

/-- `ofEdgeHamming` is injective (`ofEdgeHamming x = ofEdgeHamming y ↔ x = y`). -/
theorem ofEdgeHamming_inj {V : Type*} {x y : EdgeHamming V} :
    ofEdgeHamming x = ofEdgeHamming y ↔ x = y :=
  Iff.rfl

/-- `EdgeHamming V` is inhabited by the empty graph `toEdgeHamming ⊥`. -/
instance instInhabitedEdgeHamming (V : Type*) : Inhabited (EdgeHamming V) :=
  ⟨toEdgeHamming ⊥⟩

/-- `EdgeHamming V` is always nonempty. -/
instance instNonemptyEdgeHamming (V : Type*) : Nonempty (EdgeHamming V) :=
  ⟨toEdgeHamming ⊥⟩

/-- `EdgeHamming V` is finite whenever `V` is finite. -/
instance instFiniteEdgeHamming (V : Type*) [Finite V] : Finite (EdgeHamming V) :=
  inferInstanceAs (Finite (SimpleGraph V))

/-- `EdgeHamming V` has a canonical `Fintype` structure whenever `V` has `Fintype` and
`DecidableEq`, matching `SimpleGraph`'s `Fintype` instance. -/
instance instFintypeEdgeHamming (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype (EdgeHamming V) :=
  inferInstanceAs (Fintype (SimpleGraph V))

/-- Scoped classical decidable equality on `EdgeHamming V`. -/
noncomputable scoped instance instDecidableEqEdgeHamming (V : Type*) :
    DecidableEq (EdgeHamming V) :=
  Classical.decEq (EdgeHamming V)

/-- Canonical measurable space on `EdgeHamming V`, pulled back from `SimpleGraph V` along
`ofEdgeHamming`. -/
instance instMeasurableSpaceEdgeHamming (V : Type*) : MeasurableSpace (EdgeHamming V) :=
  MeasurableSpace.comap ofEdgeHamming inferInstance

/-- `ofEdgeHamming` is measurable. -/
@[fun_prop]
theorem measurable_ofEdgeHamming {V : Type*} :
    Measurable (ofEdgeHamming : EdgeHamming V → SimpleGraph V) :=
  comap_measurable ofEdgeHamming

/-- `toEdgeHamming` is measurable. -/
@[fun_prop]
theorem measurable_toEdgeHamming {V : Type*} :
    Measurable (toEdgeHamming : SimpleGraph V → EdgeHamming V) := by
  rintro s ⟨t, ht, rfl⟩
  exact ht

/-- Canonical measurable equivalence `SimpleGraph V ≃ᵐ EdgeHamming V`. -/
@[expose]
def measurableEquivEdgeHamming {V : Type*} : SimpleGraph V ≃ᵐ EdgeHamming V where
  toEquiv := toEdgeHamming
  measurable_toFun := measurable_toEdgeHamming
  measurable_invFun := measurable_ofEdgeHamming

@[simp, grind =]
theorem measurableEquivEdgeHamming_apply {V : Type*} (G : SimpleGraph V) :
    measurableEquivEdgeHamming G = toEdgeHamming G :=
  rfl

@[simp, grind =]
theorem measurableEquivEdgeHamming_symm_apply {V : Type*} (x : EdgeHamming V) :
    measurableEquivEdgeHamming.symm x = ofEdgeHamming x :=
  rfl

@[simp]
theorem coe_measurableEquivEdgeHamming {V : Type*} :
    (measurableEquivEdgeHamming : SimpleGraph V → EdgeHamming V) = toEdgeHamming :=
  rfl

@[simp]
theorem coe_measurableEquivEdgeHamming_symm {V : Type*} :
    (measurableEquivEdgeHamming.symm : EdgeHamming V → SimpleGraph V) = ofEdgeHamming :=
  rfl

/-- Singletons in `EdgeHamming V` are measurable whenever `V` is countable. -/
instance instMeasurableSingletonClassEdgeHamming (V : Type*) [Countable V] :
    MeasurableSingletonClass (EdgeHamming V) where
  measurableSet_singleton x :=
    ⟨{ofEdgeHamming x}, measurableSet_singleton _, by ext y; simp⟩

/-- Real-valued edge Hamming distance on `EdgeHamming V`. -/
noncomputable instance instDistEdgeHamming (V : Type*) [Fintype V] : Dist (EdgeHamming V) where
  dist x y := (edgeHammingDist (ofEdgeHamming x) (ofEdgeHamming y) : ℝ)

/-- Unfolding formula for `dist` on `EdgeHamming V` in terms of `edgeHammingDist` and
`ofEdgeHamming`. -/
theorem EdgeHamming.dist_eq_edgeHammingDist {V : Type*} [Fintype V] (x y : EdgeHamming V) :
    dist x y = (edgeHammingDist (ofEdgeHamming x) (ofEdgeHamming y) : ℝ) :=
  rfl

/-- Evaluation of `dist` on `EdgeHamming V` applied to `toEdgeHamming G` and `toEdgeHamming H`. -/
@[simp, grind =]
theorem EdgeHamming.dist_toEdgeHamming {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    dist (toEdgeHamming G) (toEdgeHamming H) = (edgeHammingDist G H : ℝ) :=
  rfl

/-- `EdgeHamming V` is a metric space under the edge Hamming distance, with the discrete uniformity
and discrete bornology. -/
noncomputable instance instMetricSpaceEdgeHamming (V : Type*) [Fintype V] :
    MetricSpace (EdgeHamming V) where
  dist_self x := by simp [EdgeHamming.dist_eq_edgeHammingDist]
  dist_comm x y := by simp [EdgeHamming.dist_eq_edgeHammingDist, edgeHammingDist_comm]
  dist_triangle x y z := by
    simp only [EdgeHamming.dist_eq_edgeHammingDist]
    exact_mod_cast edgeHammingDist_triangle (ofEdgeHamming x) (ofEdgeHamming y) (ofEdgeHamming z)
  eq_of_dist_eq_zero {x y} h := by
    rw [EdgeHamming.dist_eq_edgeHammingDist, Nat.cast_eq_zero, edgeHammingDist_eq_zero_iff,
      ofEdgeHamming_inj] at h
    exact h
  toUniformSpace := ⊥
  uniformity_dist := uniformity_dist_of_mem_uniformity _ _ fun s ↦ by
    constructor
    · refine fun hs ↦ ⟨1, zero_lt_one, fun {a b} hab ↦ hs ?_⟩
      rw [EdgeHamming.dist_eq_edgeHammingDist] at hab
      have hlt : edgeHammingDist (ofEdgeHamming a) (ofEdgeHamming b) < 1 := by
        exact_mod_cast hab
      have heq : a = b := by
        rwa [Nat.lt_one_iff, edgeHammingDist_eq_zero_iff, ofEdgeHamming_inj] at hlt
      simp [heq]
    · rintro ⟨ε, hε, hs⟩ ⟨a, _⟩ rfl
      refine hs ?_
      simpa [EdgeHamming.dist_eq_edgeHammingDist] using hε
  toBornology := ⟨⊥, bot_le⟩
  cobounded_sets := by
    ext s
    refine iff_of_true (Filter.mem_sets.mpr Filter.mem_bot)
      ⟨((Fintype.card V).choose 2 : ℝ), fun x _ y _ ↦ ?_⟩
    rw [EdgeHamming.dist_eq_edgeHammingDist]
    exact_mod_cast edgeHammingDist_le_choose_two (ofEdgeHamming x) (ofEdgeHamming y)

/-- Unfolding formula for `nndist` on `EdgeHamming V`. -/
theorem EdgeHamming.nndist_eq_edgeHammingDist {V : Type*} [Fintype V] (x y : EdgeHamming V) :
    nndist x y = (edgeHammingDist (ofEdgeHamming x) (ofEdgeHamming y) : NNReal) := by
  ext
  exact EdgeHamming.dist_eq_edgeHammingDist x y

/-- Evaluation of `nndist` on `EdgeHamming V` applied to `toEdgeHamming G` and
`toEdgeHamming H`. -/
@[simp, grind =]
theorem EdgeHamming.nndist_toEdgeHamming {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    nndist (toEdgeHamming G) (toEdgeHamming H) = (edgeHammingDist G H : NNReal) :=
  EdgeHamming.nndist_eq_edgeHammingDist (toEdgeHamming G) (toEdgeHamming H)

/-- The metric topology on `EdgeHamming V` is the discrete topology. -/
instance instDiscreteTopologyEdgeHamming (V : Type*) [Fintype V] :
    DiscreteTopology (EdgeHamming V) :=
  ⟨rfl⟩

/-- On a finite vertex type `V`, the pullback measurable space on `EdgeHamming V` coincides with
the Borel sigma-algebra of its discrete metric topology (and hence satisfies
`OpensMeasurableSpace (EdgeHamming V)`). -/
instance instBorelSpaceEdgeHamming (V : Type*) [Fintype V] : BorelSpace (EdgeHamming V) where
  measurable_eq := MeasurableSpace.ext fun s ↦
    ⟨fun _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s),
      fun _ ↦ (Set.toFinite s).measurableSet⟩

end EdgeHammingType

end PaperLib.SimpleGraph
