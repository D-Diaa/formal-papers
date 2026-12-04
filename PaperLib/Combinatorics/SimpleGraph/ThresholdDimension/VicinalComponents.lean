module

public import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension.ThresholdSigned

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Vicinal Incomparability Components, Complementation, and Bad-Quad-Free Chains

Complementation symmetry of the Foldes–Hammer vicinal preorder (`SimpleGraph.VicinalLe`),
vicinal chains (`SimpleGraph.IsVicinalChain`), and Dilworth-$k$ graphs
(`SimpleGraph.IsDilworthKGraph`, `SimpleGraph.IsDilworth2Graph`); reduction of bipartite
threshold-weight systems to threshold signed representations (`SimpleGraph.IsThresholdSignedGraph`);
the `{C₄, 2K₂}` dichotomy for Dilworth-$2$ graphs; and the vicinal incomparability component
decomposition showing that every finite $C_4$-free Dilworth-$2$ graph admits a partition into two
vicinal chains avoiding crossing non-edge quadruples
(`PaperLib.SimpleGraph.HasCrossingNonEdgeQuad`), proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.vicinalIncompGraph`: the vicinal incomparability graph of a simple graph.
* `PaperLib.SimpleGraph.HasCrossingNonEdgeQuad`: predicate for a crossing non-edge quadruple
  relative to a vertex $2$-coloring.

## Main results

* `PaperLib.SimpleGraph.vicinalLe_compl_iff`,
  `PaperLib.SimpleGraph.isVicinalChain_compl_reverse_iff`,
  `PaperLib.SimpleGraph.isDilworthKGraph_compl_iff`,
  `PaperLib.SimpleGraph.isDilworth2Graph_compl_iff`: complementation reverses
  `SimpleGraph.VicinalLe` and preserves Dilworth-$k$ graphs.
* `PaperLib.SimpleGraph.isThresholdSignedGraph_of_bipartite_weights`,
  `PaperLib.SimpleGraph.isThresholdSignedGraph_of_strict_bipartite_weights`,
  `PaperLib.SimpleGraph.isThresholdSignedGraph_compl_of_strict_bipartite_weights`: signed weight
  lifting from bipartite same-part/cross-part threshold representations.
* `PaperLib.SimpleGraph.isEmpty_cycleGraph_four_or_twoK2Graph_of_isDilworth2Graph`: no
  Dilworth-$2$ graph contains both $C_4$ and $2K_2$ as induced subgraphs.
* `PaperLib.SimpleGraph.exists_two_vicinalChains_no_crossingQuad_of_c4Free`: crossing-non-edge-quad-
  free two-chain partition for finite $C_4$-free Dilworth-$2$ graphs.

## References

* C. Benzaken, P. L. Hammer, and D. de Werra, *Threshold characterization of graphs with Dilworth
  number two*, J. Graph Theory **9** (1985), no. 2, 245–267, doi:10.1002/jgt.3190090207.
* S. Foldes and P. L. Hammer, *The Dilworth number of a graph*, in *Advances in Graph Theory*,
  Annals of Discrete Mathematics **3**, North-Holland, Amsterdam, 1978, pp. 211–219.
* N. V. R. Mahadev and U. N. Peled, *Threshold Graphs and Related Topics*, Annals of Discrete
  Mathematics **56**, North-Holland, Amsterdam, 1995, ISBN 978-0-444-89287-4.

## Tags

simple graph, vicinal preorder, Dilworth number, threshold signed graph, complementation
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Complementation Symmetry -/

section Complementation

variable {V : Type*} {G : SimpleGraph V}

/-- Graph complementation reverses the Foldes–Hammer vicinal preorder. -/
theorem vicinalLe_compl_iff {x y : V} : Gᶜ.VicinalLe x y ↔ G.VicinalLe y x := by
  rw [vicinalLe_iff, vicinalLe_iff]
  constructor
  · intro h z hyz
    by_contra hnot
    push Not at hnot
    have hxz : Gᶜ.Adj x z := ⟨Ne.symm hnot.1, hnot.2⟩
    rcases h z hxz with rfl | hcyz
    · exact G.loopless.irrefl z hyz
    · exact hcyz.2 hyz
  · intro h z hcxz
    by_cases hzy : z = y
    · exact Or.inl hzy
    · refine Or.inr ⟨Ne.symm hzy, fun hyz ↦ ?_⟩
      rcases h z hyz with rfl | hxz
      · exact hcxz.1 rfl
      · exact hcxz.2 hxz

/-- Reversing a list translates vicinal chains between a graph and its complement. -/
theorem isVicinalChain_compl_reverse_iff {L : List V} :
    Gᶜ.IsVicinalChain L.reverse ↔ G.IsVicinalChain L := by
  simp only [isVicinalChain_iff, List.nodup_reverse, List.pairwise_reverse, vicinalLe_compl_iff]

private lemma isDilworthKGraph_compl_of {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.IsDilworthKGraph k) : Gᶜ.IsDilworthKGraph k := by
  obtain ⟨chains, hlen, hchains, hpair, hcov⟩ := isDilworthKGraph_iff.mp h
  refine isDilworthKGraph_iff.mpr
    ⟨chains.map List.reverse, by simpa using hlen, fun L' hL' ↦ ?_, ?_, fun v ↦ ?_⟩
  · obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hL'
    exact isVicinalChain_compl_reverse_iff.mpr (hchains L hL)
  · rw [List.pairwise_map]
    exact hpair.imp fun {L₁ L₂} hdisj v hv₁ hv₂ ↦
      hdisj v (List.mem_reverse.mp hv₁) (List.mem_reverse.mp hv₂)
  · obtain ⟨L, hL, hv⟩ := hcov v
    exact ⟨L.reverse, List.mem_map.mpr ⟨L, hL, rfl⟩, List.mem_reverse.mpr hv⟩

/-- Being a Dilworth-$k$ graph is invariant under graph complementation. -/
theorem isDilworthKGraph_compl_iff {k : ℕ} :
    Gᶜ.IsDilworthKGraph k ↔ G.IsDilworthKGraph k :=
  ⟨fun h ↦ compl_compl G ▸ isDilworthKGraph_compl_of h, isDilworthKGraph_compl_of⟩

/-- Being a Dilworth-$2$ graph is invariant under graph complementation. -/
theorem isDilworth2Graph_compl_iff : Gᶜ.IsDilworth2Graph ↔ G.IsDilworth2Graph := by
  rw [isDilworth2Graph_iff, isDilworth2Graph_iff, isDilworthKGraph_compl_iff]

end Complementation

/-! ### 2. Bipartite Weight Reduction to Threshold Signed Graphs -/

section BipartiteWeights

/-- Lifting a 2-part same-part/cross-part threshold weight system on a finite graph `G` to a
threshold signed representation of `G`. -/
theorem isThresholdSignedGraph_of_bipartite_weights {V : Type*} [Finite V] {G : SimpleGraph V}
    (p : V → Bool) (y : V → ℝ) (S₀ T₀ : ℝ)
    (hSame : ∀ ⦃u v : V⦄, u ≠ v → p u = p v → (G.Adj u v ↔ S₀ ≤ y u + y v))
    (hCross : ∀ ⦃u v : V⦄, u ≠ v → p u ≠ p v → (G.Adj u v ↔ T₀ ≤ y u + y v)) :
    G.IsThresholdSignedGraph := by
  let _ := Fintype.ofFinite V
  let B : ℝ := ∑ v : V, |y v|
  let M : ℝ := B + |S₀| + |T₀| + 1
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun x _ ↦ abs_nonneg (y x)
  have hB_le : ∀ v : V, |y v| ≤ B := fun v ↦
    Finset.single_le_sum (fun x _ ↦ abs_nonneg (y x)) (Finset.mem_univ v)
  have hS0 : |S₀| ≥ 0 := abs_nonneg S₀
  have hT0 : |T₀| ≥ 0 := abs_nonneg T₀
  have hS0_le : -|S₀| ≤ S₀ := neg_abs_le S₀
  have hT0_le : -|T₀| ≤ T₀ := neg_abs_le T₀
  let x : V → ℝ := fun v ↦ y v + M
  let S : ℝ := S₀ + 2 * M
  let T : ℝ := T₀ + 2 * M
  let a : V → ℝ := fun v ↦ if p v then x v else -x v
  have hx_pos : ∀ v : V, 0 < x v := fun v ↦ by
    have hv := (abs_le.mp (hB_le v)).1
    dsimp [x, M]; linarith
  have hS_pos : 0 < S := by dsimp [S, M]; linarith
  have hT_pos : 0 < T := by dsimp [T, M]; linarith
  have habs_lt : ∀ v : V, |a v| < min S T := fun v ↦ by
    have hv_upper := (abs_le.mp (hB_le v)).2
    have ha_eq : |a v| = x v := by
      dsimp [a]; split_ifs
      · exact abs_of_pos (hx_pos v)
      · rw [abs_neg, abs_of_pos (hx_pos v)]
    rw [ha_eq, lt_min_iff]
    constructor <;> dsimp [x, S, T, M] <;> linarith
  refine isThresholdSignedGraph_iff.mpr ⟨a, S, T, isThresholdSignedRep_iff.mpr
    ⟨hS_pos, hT_pos, habs_lt, fun u v huv ↦ ?_⟩⟩
  have hdiff_lt_S : |x u - x v| < S := by
    have h1 : x u - x v = y u - y v := by dsimp [x]; linarith
    rw [h1]
    have h2 : |y u - y v| ≤ |y u| + |y v| := abs_sub (y u) (y v)
    have hu := hB_le u; have hv := hB_le v
    dsimp [S, M]; linarith
  have hdiff_lt_T : |x u - x v| < T := by
    have h1 : x u - x v = y u - y v := by dsimp [x]; linarith
    rw [h1]
    have h2 : |y u - y v| ≤ |y u| + |y v| := abs_sub (y u) (y v)
    have hu := hB_le u; have hv := hB_le v
    dsimp [T, M]; linarith
  have hsum_pos : 0 < x u + x v := add_pos (hx_pos u) (hx_pos v)
  by_cases hp : p u = p v
  · rw [hSame huv hp]
    have hadd : |a u + a v| = x u + x v := by
      cases hpu : p u <;> simp only [a, hpu, ← hp, Bool.false_eq_true, ↓reduceIte]
      · rw [show -x u + -x v = -(x u + x v) by linarith, abs_neg, abs_of_pos hsum_pos]
      · exact abs_of_pos hsum_pos
    have hsub : |a u - a v| = |x u - x v| := by
      cases hpu : p u <;> simp only [a, hpu, ← hp, Bool.false_eq_true, ↓reduceIte]
      rw [show -x u - -x v = -(x u - x v) by linarith, abs_neg]
    rw [hadd, hsub, or_iff_left hdiff_lt_T.not_ge]
    dsimp [x, S]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [hCross huv hp]
    have hadd : |a u + a v| = |x u - x v| := by
      cases hpu : p u <;> cases hpv : p v <;>
        simp only [a, hpu, hpv, Bool.false_eq_true, ↓reduceIte]
      · exact absurd (hpu.trans hpv.symm) hp
      · rw [show -x u + x v = -(x u - x v) by linarith, abs_neg]
      · rw [show x u + -x v = x u - x v by linarith]
      · exact absurd (hpu.trans hpv.symm) hp
    have hsub : |a u - a v| = x u + x v := by
      cases hpu : p u <;> cases hpv : p v <;>
        simp only [a, hpu, hpv, Bool.false_eq_true, ↓reduceIte]
      · exact absurd (hpu.trans hpv.symm) hp
      · rw [show -x u - x v = -(x u + x v) by linarith, abs_neg, abs_of_pos hsum_pos]
      · rw [show x u - -x v = x u + x v by linarith, abs_of_pos hsum_pos]
      · exact absurd (hpu.trans hpv.symm) hp
    rw [hadd, hsub, or_iff_right hdiff_lt_S.not_ge]
    dsimp [x, T]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict-inequality bipartite threshold weights induce a threshold signed representation. -/
theorem isThresholdSignedGraph_of_strict_bipartite_weights {V : Type*} [Finite V]
    {G : SimpleGraph V} (p : V → Bool) (y : V → ℝ) (S₀ T₀ : ℝ)
    (hSame : ∀ ⦃u v : V⦄, u ≠ v → p u = p v →
      (G.Adj u v → S₀ < y u + y v) ∧ (¬ G.Adj u v → y u + y v < S₀))
    (hCross : ∀ ⦃u v : V⦄, u ≠ v → p u ≠ p v →
      (G.Adj u v → T₀ < y u + y v) ∧ (¬ G.Adj u v → y u + y v < T₀)) :
    G.IsThresholdSignedGraph :=
  isThresholdSignedGraph_of_bipartite_weights p y S₀ T₀
    (fun _ _ huv hp ↦ ⟨fun h ↦ ((hSame huv hp).1 h).le,
      fun h ↦ by_contra fun hn ↦ not_lt_of_ge h ((hSame huv hp).2 hn)⟩)
    (fun _ _ huv hp ↦ ⟨fun h ↦ ((hCross huv hp).1 h).le,
      fun h ↦ by_contra fun hn ↦ not_lt_of_ge h ((hCross huv hp).2 hn)⟩)

/-- Strict bipartite threshold weights for `Gᶜ` yield a threshold signed representation of `G` by
negating the weights and thresholds. -/
theorem isThresholdSignedGraph_compl_of_strict_bipartite_weights {V : Type*} [Finite V]
    {G : SimpleGraph V} (p : V → Bool) (y : V → ℝ) (S₀ T₀ : ℝ)
    (hSame : ∀ ⦃u v : V⦄, u ≠ v → p u = p v →
      (Gᶜ.Adj u v → S₀ < y u + y v) ∧ (¬ Gᶜ.Adj u v → y u + y v < S₀))
    (hCross : ∀ ⦃u v : V⦄, u ≠ v → p u ≠ p v →
      (Gᶜ.Adj u v → T₀ < y u + y v) ∧ (¬ Gᶜ.Adj u v → y u + y v < T₀)) :
    G.IsThresholdSignedGraph := by
  refine isThresholdSignedGraph_of_strict_bipartite_weights p (-y) (-S₀) (-T₀) ?_ ?_
  · intro u v huv hp
    refine ⟨fun hadj ↦ ?_, fun hnadj ↦ ?_⟩
    · have hlt := (hSame huv hp).2 (fun h ↦ h.2 hadj)
      simp only [Pi.neg_apply]; linarith
    · have hlt := (hSame huv hp).1 ⟨huv, hnadj⟩
      simp only [Pi.neg_apply]; linarith
  · intro u v huv hp
    refine ⟨fun hadj ↦ ?_, fun hnadj ↦ ?_⟩
    · have hlt := (hCross huv hp).2 (fun h ↦ h.2 hadj)
      simp only [Pi.neg_apply]; linarith
    · have hlt := (hCross huv hp).1 ⟨huv, hnadj⟩
      simp only [Pi.neg_apply]; linarith

end BipartiteWeights

/-! ### 3. The `{C₄, 2K₂}` Dichotomy for Dilworth-$2$ Graphs -/

section Dichotomy

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_two_chains_of_isDilworth2Graph {V : Type*} {G : SimpleGraph V}
    (hG : G.IsDilworth2Graph) :
    ∃ L₁ L₂ : List V, G.IsVicinalChain L₁ ∧ G.IsVicinalChain L₂ ∧
      (∀ v : V, v ∈ L₁ → v ∉ L₂) ∧ (∀ v : V, v ∈ L₁ ∨ v ∈ L₂) := by
  obtain ⟨chains, hlen, hchains, hpair, hcov⟩ :=
    isDilworthKGraph_iff.mp (isDilworth2Graph_iff.mp hG)
  rcases chains with _ | ⟨L₁, _ | ⟨L₂, _ | rest⟩⟩
  · refine ⟨[], [], isVicinalChain_nil G, isVicinalChain_nil G, by simp, fun v ↦ ?_⟩
    obtain ⟨L, hL, _⟩ := hcov v; simp at hL
  · refine ⟨L₁, [], hchains L₁ (by simp), isVicinalChain_nil G, by simp, fun v ↦ ?_⟩
    obtain ⟨L, hL, hv⟩ := hcov v
    exact Or.inl ((List.mem_singleton.mp hL) ▸ hv)
  · refine ⟨L₁, L₂, hchains L₁ (by simp), hchains L₂ (by simp), ?_, fun v ↦ ?_⟩
    · exact (List.pairwise_cons.mp hpair).1 L₂ (by simp)
    · obtain ⟨L, hL, hv⟩ := hcov v
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl <;> [exact Or.inl hv; exact Or.inr hv]
  · simp at hlen

private lemma vicinalLe_nonedge_min_edge_max {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ a₁ a₂ : V} (hne : u₁ ≠ u₂) (hnu : ¬ G.Adj u₁ u₂) (ha : G.Adj a₁ a₂)
    (hu_le : G.VicinalLe u₁ u₂) (ha_le : G.VicinalLe a₁ a₂)
    (hcomp : G.VicinalLe u₁ a₂ ∨ G.VicinalLe a₂ u₁) :
    G.VicinalLe u₁ a₂ := by
  rcases hcomp with h | h
  · exact h
  · exfalso
    rcases vicinalLe_iff.mp h a₁ ha.symm with rfl | hadj
    · rcases vicinalLe_iff.mp (h.trans hu_le) a₁ ha.symm with heq | hadj'
      · exact hne heq
      · exact hnu hadj'.symm
    · rcases vicinalLe_iff.mp ((ha_le.trans h).trans hu_le) u₁ hadj.symm with heq | hadj'
      · exact hne heq
      · exact hnu hadj'.symm

private lemma cycleGraph_four_not_vicinalLe_adj {i j : Fin 4}
    (hadj : (cycleGraph 4).Adj i j) : ¬ (cycleGraph 4).VicinalLe i j := by
  rw [vicinalLe_iff]
  fin_cases i <;> fin_cases j <;> revert hadj <;> decide

private lemma twoK2Graph_not_vicinalLe_cross (i j : Fin 2) :
    ¬ twoK2Graph.VicinalLe (.inl i) (.inr j) ∧ ¬ twoK2Graph.VicinalLe (.inr j) (.inl i) := by
  simp only [vicinalLe_iff]
  fin_cases i <;> fin_cases j <;> decide

private lemma not_c4_and_2k2_of_two_chains {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List V} (hL₁ : G.IsVicinalChain L₁) (hL₂ : G.IsVicinalChain L₂)
    (hdisj : ∀ v : V, v ∈ L₁ → v ∉ L₂)
    {u₀ u₁ v₀ v₁ a₀ a₁ b₀ b₁ : V}
    (hu₀ : u₀ ∈ L₁) (hu₁ : u₁ ∈ L₁) (hv₀ : v₀ ∈ L₂) (hv₁ : v₁ ∈ L₂)
    (ha₀ : a₀ ∈ L₁) (ha₁ : a₁ ∈ L₁) (hb₀ : b₀ ∈ L₂) (hb₁ : b₁ ∈ L₂)
    (hne_u : u₀ ≠ u₁) (hne_v : v₀ ≠ v₁)
    (hnu : ¬ G.Adj u₀ u₁) (hnv : ¬ G.Adj v₀ v₁)
    (huv00 : G.Adj u₀ v₀) (huv01 : G.Adj u₀ v₁) (huv10 : G.Adj u₁ v₀) (huv11 : G.Adj u₁ v₁)
    (ha : G.Adj a₀ a₁) (hb : G.Adj b₀ b₁)
    (hnab00 : ¬ G.Adj a₀ b₀) (hnab01 : ¬ G.Adj a₀ b₁)
    (hnab10 : ¬ G.Adj a₁ b₀) (hnab11 : ¬ G.Adj a₁ b₁) : False := by
  have ⟨u_min, u_max, hu_min, hu_max, hne_u', hnu', hu_le, huv_min0, huv_min1⟩ :
      ∃ u_min u_max : V, u_min ∈ L₁ ∧ u_max ∈ L₁ ∧ u_min ≠ u_max ∧ ¬ G.Adj u_min u_max ∧
        G.VicinalLe u_min u_max ∧ G.Adj u_min v₀ ∧ G.Adj u_min v₁ := by
    rcases hL₁.vicinalLe_or_vicinalLe hu₀ hu₁ with h | h
    · exact ⟨u₀, u₁, hu₀, hu₁, hne_u, hnu, h, huv00, huv01⟩
    · exact ⟨u₁, u₀, hu₁, hu₀, hne_u.symm, fun h' ↦ hnu h'.symm, h, huv10, huv11⟩
  have ⟨v_min, v_max, hv_min, hv_max, hne_v', hnv', hv_le, huv_min⟩ :
      ∃ v_min v_max : V, v_min ∈ L₂ ∧ v_max ∈ L₂ ∧ v_min ≠ v_max ∧ ¬ G.Adj v_min v_max ∧
        G.VicinalLe v_min v_max ∧ G.Adj u_min v_min := by
    rcases hL₂.vicinalLe_or_vicinalLe hv₀ hv₁ with h | h
    · exact ⟨v₀, v₁, hv₀, hv₁, hne_v, hnv, h, huv_min0⟩
    · exact ⟨v₁, v₀, hv₁, hv₀, hne_v.symm, fun h' ↦ hnv h'.symm, h, huv_min1⟩
  have ⟨a_min, a_max, ha_min, ha_max, ha', ha_le, hna0, hna1⟩ :
      ∃ a_min a_max : V, a_min ∈ L₁ ∧ a_max ∈ L₁ ∧ G.Adj a_min a_max ∧
        G.VicinalLe a_min a_max ∧ ¬ G.Adj a_max b₀ ∧ ¬ G.Adj a_max b₁ := by
    rcases hL₁.vicinalLe_or_vicinalLe ha₀ ha₁ with h | h
    · exact ⟨a₀, a₁, ha₀, ha₁, ha, h, hnab10, hnab11⟩
    · exact ⟨a₁, a₀, ha₁, ha₀, ha.symm, h, hnab00, hnab01⟩
  have ⟨b_min, b_max, hb_min, hb_max, hb', hb_le, hnab⟩ :
      ∃ b_min b_max : V, b_min ∈ L₂ ∧ b_max ∈ L₂ ∧ G.Adj b_min b_max ∧
        G.VicinalLe b_min b_max ∧ ¬ G.Adj a_max b_max := by
    rcases hL₂.vicinalLe_or_vicinalLe hb₀ hb₁ with h | h
    · exact ⟨b₀, b₁, hb₀, hb₁, hb, h, hna1⟩
    · exact ⟨b₁, b₀, hb₁, hb₀, hb.symm, h, hna0⟩
  have h1 : G.VicinalLe u_min a_max :=
    vicinalLe_nonedge_min_edge_max hne_u' hnu' ha' hu_le ha_le
      (hL₁.vicinalLe_or_vicinalLe hu_min ha_max)
  have h2 : G.VicinalLe v_min b_max :=
    vicinalLe_nonedge_min_edge_max hne_v' hnv' hb' hv_le hb_le
      (hL₂.vicinalLe_or_vicinalLe hv_min hb_max)
  rcases vicinalLe_iff.mp h1 v_min huv_min with heq | hadj1
  · exact hdisj a_max ha_max (heq ▸ hv_min)
  · rcases vicinalLe_iff.mp h2 a_max hadj1.symm with heq' | hadj2
    · exact hdisj a_max ha_max (heq' ▸ hb_max)
    · exact hnab hadj2.symm

/-- Every Dilworth-$2$ graph is either $C_4$-free or $2K_2$-free. -/
theorem isEmpty_cycleGraph_four_or_twoK2Graph_of_isDilworth2Graph
    (hG : G.IsDilworth2Graph) :
    IsEmpty (cycleGraph 4 ↪g G) ∨ IsEmpty (twoK2Graph ↪g G) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := hnot
  obtain ⟨L₁, L₂, hL₁, hL₂, hdisj, hcov⟩ := exists_two_chains_of_isDilworth2Graph hG
  have hnot_same_c4 : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j →
      (f i ∈ L₁ → f j ∉ L₁) ∧ (f i ∈ L₂ → f j ∉ L₂) := fun {i j} hadj ↦
    ⟨fun hi hj ↦ by
        rcases hL₁.vicinalLe_or_vicinalLe hi hj with h | h
        · exact cycleGraph_four_not_vicinalLe_adj hadj (f.vicinalLe_of_map h)
        · exact cycleGraph_four_not_vicinalLe_adj hadj.symm (f.vicinalLe_of_map h),
      fun hi hj ↦ by
        rcases hL₂.vicinalLe_or_vicinalLe hi hj with h | h
        · exact cycleGraph_four_not_vicinalLe_adj hadj (f.vicinalLe_of_map h)
        · exact cycleGraph_four_not_vicinalLe_adj hadj.symm (f.vicinalLe_of_map h)⟩
  have hnot_same_2k2 : ∀ (i j : Fin 2),
      (g (.inl i) ∈ L₁ → g (.inr j) ∉ L₁) ∧ (g (.inl i) ∈ L₂ → g (.inr j) ∉ L₂) := fun i j ↦
    ⟨fun hi hj ↦ by
        rcases hL₁.vicinalLe_or_vicinalLe hi hj with h | h
        · exact (twoK2Graph_not_vicinalLe_cross i j).1 (g.vicinalLe_of_map h)
        · exact (twoK2Graph_not_vicinalLe_cross i j).2 (g.vicinalLe_of_map h),
      fun hi hj ↦ by
        rcases hL₂.vicinalLe_or_vicinalLe hi hj with h | h
        · exact (twoK2Graph_not_vicinalLe_cross i j).1 (g.vicinalLe_of_map h)
        · exact (twoK2Graph_not_vicinalLe_cross i j).2 (g.vicinalLe_of_map h)⟩
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  have h30 : (cycleGraph 4).Adj 3 0 := by decide
  have h_c4_split : (f 0 ∈ L₁ ∧ f 2 ∈ L₁ ∧ f 1 ∈ L₂ ∧ f 3 ∈ L₂) ∨
      (f 1 ∈ L₁ ∧ f 3 ∈ L₁ ∧ f 0 ∈ L₂ ∧ f 2 ∈ L₂) := by
    rcases hcov (f 0) with h0 | h0
    · have h1 : f 1 ∈ L₂ := (hcov (f 1)).resolve_left ((hnot_same_c4 h01).1 h0)
      have h3 : f 3 ∈ L₂ := (hcov (f 3)).resolve_left ((hnot_same_c4 h30.symm).1 h0)
      have h2 : f 2 ∈ L₁ := (hcov (f 2)).resolve_right ((hnot_same_c4 h12).2 h1)
      exact Or.inl ⟨h0, h2, h1, h3⟩
    · have h1 : f 1 ∈ L₁ := (hcov (f 1)).resolve_right ((hnot_same_c4 h01).2 h0)
      have h3 : f 3 ∈ L₁ := (hcov (f 3)).resolve_right ((hnot_same_c4 h30.symm).2 h0)
      have h2 : f 2 ∈ L₂ := (hcov (f 2)).resolve_left ((hnot_same_c4 h12).1 h1)
      exact Or.inr ⟨h1, h3, h0, h2⟩
  have h_2k2_split :
      (g (.inl 0) ∈ L₁ ∧ g (.inl 1) ∈ L₁ ∧ g (.inr 0) ∈ L₂ ∧ g (.inr 1) ∈ L₂) ∨
      (g (.inr 0) ∈ L₁ ∧ g (.inr 1) ∈ L₁ ∧ g (.inl 0) ∈ L₂ ∧ g (.inl 1) ∈ L₂) := by
    rcases hcov (g (.inl 0)) with hl0 | hl0
    · have hr0 : g (.inr 0) ∈ L₂ := (hcov (g (.inr 0))).resolve_left ((hnot_same_2k2 0 0).1 hl0)
      have hr1 : g (.inr 1) ∈ L₂ := (hcov (g (.inr 1))).resolve_left ((hnot_same_2k2 0 1).1 hl0)
      have hl1 : g (.inl 1) ∈ L₁ :=
        (hcov (g (.inl 1))).resolve_right (fun h ↦ (hnot_same_2k2 1 0).2 h hr0)
      exact Or.inl ⟨hl0, hl1, hr0, hr1⟩
    · have hr0 : g (.inr 0) ∈ L₁ := (hcov (g (.inr 0))).resolve_right ((hnot_same_2k2 0 0).2 hl0)
      have hr1 : g (.inr 1) ∈ L₁ := (hcov (g (.inr 1))).resolve_right ((hnot_same_2k2 0 1).2 hl0)
      have hl1 : g (.inl 1) ∈ L₂ :=
        (hcov (g (.inl 1))).resolve_left (fun h ↦ (hnot_same_2k2 1 0).1 h hr0)
      exact Or.inr ⟨hr0, hr1, hl0, hl1⟩
  have hf_ne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have hf_ne13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have hf_n02 : ¬ G.Adj (f 0) (f 2) := by rw [f.map_adj_iff]; decide
  have hf_n13 : ¬ G.Adj (f 1) (f 3) := by rw [f.map_adj_iff]; decide
  have hf_01 : G.Adj (f 0) (f 1) := f.map_adj_iff.mpr h01
  have hf_03 : G.Adj (f 0) (f 3) := f.map_adj_iff.mpr h30.symm
  have hf_21 : G.Adj (f 2) (f 1) := f.map_adj_iff.mpr h12.symm
  have hf_23 : G.Adj (f 2) (f 3) := f.map_adj_iff.mpr h23
  have hg_l : G.Adj (g (.inl 0)) (g (.inl 1)) := g.map_adj_iff.mpr (by decide)
  have hg_r : G.Adj (g (.inr 0)) (g (.inr 1)) := g.map_adj_iff.mpr (by decide)
  have hg_n00 : ¬ G.Adj (g (.inl 0)) (g (.inr 0)) := by rw [g.map_adj_iff]; decide
  have hg_n01 : ¬ G.Adj (g (.inl 0)) (g (.inr 1)) := by rw [g.map_adj_iff]; decide
  have hg_n10 : ¬ G.Adj (g (.inl 1)) (g (.inr 0)) := by rw [g.map_adj_iff]; decide
  have hg_n11 : ¬ G.Adj (g (.inl 1)) (g (.inr 1)) := by rw [g.map_adj_iff]; decide
  rcases h_c4_split with ⟨h0, h2, h1, h3⟩ | ⟨h1, h3, h0, h2⟩ <;>
    rcases h_2k2_split with ⟨hl0, hl1, hr0, hr1⟩ | ⟨hr0, hr1, hl0, hl1⟩
  · exact not_c4_and_2k2_of_two_chains hL₁ hL₂ hdisj h0 h2 h1 h3 hl0 hl1 hr0 hr1
      hf_ne02 hf_ne13 hf_n02 hf_n13 hf_01 hf_03 hf_21 hf_23 hg_l hg_r
      hg_n00 hg_n01 hg_n10 hg_n11
  · exact not_c4_and_2k2_of_two_chains hL₁ hL₂ hdisj h0 h2 h1 h3 hr0 hr1 hl0 hl1
      hf_ne02 hf_ne13 hf_n02 hf_n13 hf_01 hf_03 hf_21 hf_23 hg_r hg_l
      (fun h ↦ hg_n00 h.symm) (fun h ↦ hg_n10 h.symm)
      (fun h ↦ hg_n01 h.symm) (fun h ↦ hg_n11 h.symm)
  · exact not_c4_and_2k2_of_two_chains hL₁ hL₂ hdisj h1 h3 h0 h2 hl0 hl1 hr0 hr1
      hf_ne13 hf_ne02 hf_n13 hf_n02 hf_01.symm hf_21.symm hf_03.symm hf_23.symm hg_l hg_r
      hg_n00 hg_n01 hg_n10 hg_n11
  · exact not_c4_and_2k2_of_two_chains hL₁ hL₂ hdisj h1 h3 h0 h2 hr0 hr1 hl0 hl1
      hf_ne13 hf_ne02 hf_n13 hf_n02 hf_01.symm hf_21.symm hf_03.symm hf_23.symm hg_r hg_l
      (fun h ↦ hg_n00 h.symm) (fun h ↦ hg_n10 h.symm)
      (fun h ↦ hg_n01 h.symm) (fun h ↦ hg_n11 h.symm)

end Dichotomy

/-! ### 4. Vicinal Incomparability Graph and Crossing Non-Edge Quads -/

section VicinalIncompDefs

variable {V : Type*} {G : SimpleGraph V}

/-- The **vicinal incomparability graph** of `G`: two vertices are adjacent iff neither vicinally
dominates the other under `SimpleGraph.VicinalLe`. -/
def vicinalIncompGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := ¬ G.VicinalLe u v ∧ ¬ G.VicinalLe v u
  symm := ⟨fun _ _ h ↦ ⟨h.2, h.1⟩⟩
  loopless := ⟨fun x h ↦ h.1 (VicinalLe.refl G x)⟩

/-- Adjacency characterization of `PaperLib.SimpleGraph.vicinalIncompGraph`. -/
@[simp, grind =]
theorem vicinalIncompGraph_adj {u v : V} :
    (vicinalIncompGraph G).Adj u v ↔ ¬ G.VicinalLe u v ∧ ¬ G.VicinalLe v u := by rfl

/-- A 2-coloring `p : V → Bool` of `G` has a **crossing non-edge quadruple** if there exist
non-adjacent distinct `a, c` in the `false`-part and non-adjacent distinct `b, d` in the
`true`-part with crossing edges `a ~ d` and `b ~ c`. -/
def HasCrossingNonEdgeQuad (G : SimpleGraph V) (p : V → Bool) : Prop :=
  ∃ a c b d : V, p a = false ∧ p c = false ∧ p b = true ∧ p d = true ∧
    a ≠ c ∧ b ≠ d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ G.Adj a d ∧ G.Adj b c

/-- Logical characterization of `PaperLib.SimpleGraph.HasCrossingNonEdgeQuad`. -/
theorem hasCrossingNonEdgeQuad_iff {p : V → Bool} :
    HasCrossingNonEdgeQuad G p ↔
      ∃ a c b d : V, p a = false ∧ p c = false ∧ p b = true ∧ p d = true ∧
        a ≠ c ∧ b ≠ d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ G.Adj a d ∧ G.Adj b c := by rfl

end VicinalIncompDefs

/-! ### 5. Bad-Quad-Free 2-Chain Partition for Finite $C_4$-Free Dilworth-$2$ Graphs -/

section BadQuadFreePartition

private def IsProperTwoColoring {V : Type*} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ ⦃u v : V⦄, c u = c v → G.VicinalLe u v ∨ G.VicinalLe v u

private lemma IsProperTwoColoring.ne_of_incomp {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProperTwoColoring G c) {u v : V} (h : (vicinalIncompGraph G).Adj u v) : c u ≠ c v := by
  intro heq
  rcases hc heq with h1 | h2
  · exact h.1 h1
  · exact h.2 h2

private lemma IsProperTwoColoring.flip_comp {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProperTwoColoring G c) (σ : (vicinalIncompGraph G).ConnectedComponent → Bool) :
    IsProperTwoColoring G (fun v ↦ c v ^^ σ ((vicinalIncompGraph G).connectedComponentMk v)) := by
  intro u v heq
  dsimp only at heq
  by_contra hnot
  push Not at hnot
  have hadj : (vicinalIncompGraph G).Adj u v := hnot
  have hcomp : (vicinalIncompGraph G).connectedComponentMk u =
      (vicinalIncompGraph G).connectedComponentMk v :=
    ConnectedComponent.eq.mpr hadj.reachable
  rw [hcomp] at heq
  have hcu : c u = c v := by
    cases h1 : c u <;> cases h2 : c v <;>
      cases h3 : σ ((vicinalIncompGraph G).connectedComponentMk v) <;> simp_all
  exact hc.ne_of_incomp hadj hcu

private lemma bool_eq_or_eq_of_ne {x a b : Bool} (hab : a ≠ b) : x = a ∨ x = b := by
  cases x <;> cases a <;> cases b <;> simp_all

private lemma walk_exists_crossing_adj {V : Type*} {H : SimpleGraph V} {P : V → Prop}
    {u v : V} (p : H.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ x y : V, H.Reachable u x ∧ H.Adj x y ∧ P x ∧ ¬ P y := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab p' ih =>
    by_cases hb : P b
    · obtain ⟨x, y, hbx, hxy, hPx, hPy⟩ := ih hb hv
      exact ⟨x, y, hab.reachable.trans hbx, hxy, hPx, hPy⟩
    · exact ⟨a, b, .refl a, hab, hu, hb⟩

private lemma not_c4_quad {V : Type*} {G : SimpleGraph V} (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d)
    (hab : G.Adj a b) (had : G.Adj a d) (hcb : G.Adj c b) (hcd : G.Adj c d) : False := by
  let f : Fin 4 → V := fun
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd hij hac | exact absurd hij.symm hac
      | exact absurd hij hbd | exact absurd hij.symm hbd
      | exact absurd hij hab.ne | exact absurd hij.symm hab.ne
      | exact absurd hij had.ne | exact absurd hij.symm had.ne
      | exact absurd hij hcb.ne | exact absurd hij.symm hcb.ne
      | exact absurd hij hcd.ne | exact absurd hij.symm hcd.ne
  have hnca : ¬ G.Adj c a := fun h ↦ hnac h.symm
  have hndb : ¬ G.Adj d b := fun h ↦ hnbd h.symm
  refine hc4.false ⟨⟨f, hinj⟩, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only [Function.Embedding.coeFn_mk, f]
  all_goals first
    | exact iff_of_false (G.loopless.irrefl _) (by decide)
    | exact iff_of_true hab (by decide) | exact iff_of_true hab.symm (by decide)
    | exact iff_of_true had (by decide) | exact iff_of_true had.symm (by decide)
    | exact iff_of_true hcb (by decide) | exact iff_of_true hcb.symm (by decide)
    | exact iff_of_true hcd (by decide) | exact iff_of_true hcd.symm (by decide)
    | exact iff_of_false hnac (by decide) | exact iff_of_false hnca (by decide)
    | exact iff_of_false hnbd (by decide) | exact iff_of_false hndb (by decide)

private lemma vicinalLe_strict_of_incomp_adj {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : (vicinalIncompGraph G).Adj u v)
    (hw : (vicinalIncompGraph G).connectedComponentMk w ≠
      (vicinalIncompGraph G).connectedComponentMk u) :
    (G.VicinalLe u w ∧ ¬ G.VicinalLe w u ∧ G.VicinalLe v w ∧ ¬ G.VicinalLe w v) ∨
      (G.VicinalLe w u ∧ ¬ G.VicinalLe u w ∧ G.VicinalLe w v ∧ ¬ G.VicinalLe v w) := by
  have hnuw : ¬ (vicinalIncompGraph G).Adj u w := fun h ↦
    hw (ConnectedComponent.eq.mpr h.symm.reachable)
  have hnvw : ¬ (vicinalIncompGraph G).Adj v w := fun h ↦
    hw (ConnectedComponent.eq.mpr (h.symm.reachable.trans huv.symm.reachable))
  rw [vicinalIncompGraph_adj] at hnuw hnvw
  have h1 : G.VicinalLe u w ∨ G.VicinalLe w u := by tauto
  have h2 : G.VicinalLe v w ∨ G.VicinalLe w v := by tauto
  rcases h1 with huw | hwu
  · have hnwv : ¬ G.VicinalLe w v := fun h ↦ huv.1 (huw.trans h)
    have hvw : G.VicinalLe v w := h2.resolve_right hnwv
    have hnwu : ¬ G.VicinalLe w u := fun h ↦ huv.2 (hvw.trans h)
    exact Or.inl ⟨huw, hnwu, hvw, hnwv⟩
  · have hnvw' : ¬ G.VicinalLe v w := fun h ↦ huv.2 (h.trans hwu)
    have hwv : G.VicinalLe w v := h2.resolve_left hnvw'
    have hnuw' : ¬ G.VicinalLe u w := fun h ↦ huv.1 (h.trans hwv)
    exact Or.inr ⟨hwu, hnuw', hwv, hnvw'⟩

private lemma vicinalLe_strict_of_reachable_left {V : Type*} {G : SimpleGraph V} {u u' w : V}
    (hr : (vicinalIncompGraph G).Reachable u u')
    (hw : (vicinalIncompGraph G).connectedComponentMk w ≠
      (vicinalIncompGraph G).connectedComponentMk u)
    (h : G.VicinalLe u w ∧ ¬ G.VicinalLe w u) :
    G.VicinalLe u' w ∧ ¬ G.VicinalLe w u' := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact h
  | @cons a b c hab _ ih =>
    have hstep := vicinalLe_strict_of_incomp_adj hab hw
    have hb : G.VicinalLe b w ∧ ¬ G.VicinalLe w b := by
      rcases hstep with ⟨_, _, hbw, hnwb⟩ | ⟨hwa, _, _, _⟩
      · exact ⟨hbw, hnwb⟩
      · exact absurd hwa h.2
    have hwb : (vicinalIncompGraph G).connectedComponentMk w ≠
        (vicinalIncompGraph G).connectedComponentMk b := by
      rwa [← ConnectedComponent.eq.mpr hab.reachable]
    exact ih hwb hb

private lemma vicinalLe_strict_of_reachable_right {V : Type*} {G : SimpleGraph V} {u u' w : V}
    (hr : (vicinalIncompGraph G).Reachable u u')
    (hw : (vicinalIncompGraph G).connectedComponentMk w ≠
      (vicinalIncompGraph G).connectedComponentMk u)
    (h : G.VicinalLe w u ∧ ¬ G.VicinalLe u w) :
    G.VicinalLe w u' ∧ ¬ G.VicinalLe u' w := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact h
  | @cons a b c hab _ ih =>
    have hstep := vicinalLe_strict_of_incomp_adj hab hw
    have hb : G.VicinalLe w b ∧ ¬ G.VicinalLe b w := by
      rcases hstep with ⟨haw, _, _, _⟩ | ⟨_, _, hwb, hnbw⟩
      · exact absurd haw h.2
      · exact ⟨hwb, hnbw⟩
    have hwb : (vicinalIncompGraph G).connectedComponentMk w ≠
        (vicinalIncompGraph G).connectedComponentMk b := by
      rwa [← ConnectedComponent.eq.mpr hab.reachable]
    exact ih hwb hb

private def CompLt {V : Type*} (G : SimpleGraph V)
    (C₁ C₂ : (vicinalIncompGraph G).ConnectedComponent) : Prop :=
  ∀ u v : V, (vicinalIncompGraph G).connectedComponentMk u = C₁ →
    (vicinalIncompGraph G).connectedComponentMk v = C₂ →
    G.VicinalLe u v ∧ ¬ G.VicinalLe v u

private lemma compLt_of_witness {V : Type*} {G : SimpleGraph V}
    {C₁ C₂ : (vicinalIncompGraph G).ConnectedComponent} (hne : C₁ ≠ C₂)
    {a b c : V} (ha : (vicinalIncompGraph G).connectedComponentMk a = C₁)
    (hab : (vicinalIncompGraph G).Adj a b)
    (hc : (vicinalIncompGraph G).connectedComponentMk c = C₂)
    (hac : G.VicinalLe a c) : CompLt G C₁ C₂ := by
  have hca_ne : (vicinalIncompGraph G).connectedComponentMk c ≠
      (vicinalIncompGraph G).connectedComponentMk a := by rw [ha, hc]; exact hne.symm
  have hstrict : G.VicinalLe a c ∧ ¬ G.VicinalLe c a := by
    rcases vicinalLe_strict_of_incomp_adj hab hca_ne with ⟨h1, h2, _, _⟩ | ⟨_, h2, _, _⟩
    · exact ⟨h1, h2⟩
    · exact absurd hac h2
  intro u v hu hv
  have hra : (vicinalIncompGraph G).Reachable a u := ConnectedComponent.eq.mp (ha.trans hu.symm)
  have hrc : (vicinalIncompGraph G).Reachable c v := ConnectedComponent.eq.mp (hc.trans hv.symm)
  have huc := vicinalLe_strict_of_reachable_left hra hca_ne hstrict
  have huc_ne : (vicinalIncompGraph G).connectedComponentMk u ≠
      (vicinalIncompGraph G).connectedComponentMk c := by rw [hu, hc]; exact hne
  exact vicinalLe_strict_of_reachable_right hrc huc_ne huc

private lemma compLt_or_compLt {V : Type*} {G : SimpleGraph V}
    {C₁ C₂ : (vicinalIncompGraph G).ConnectedComponent} (hne : C₁ ≠ C₂)
    {a₁ b₁ a₂ b₂ : V}
    (ha₁ : (vicinalIncompGraph G).connectedComponentMk a₁ = C₁)
    (hab₁ : (vicinalIncompGraph G).Adj a₁ b₁)
    (ha₂ : (vicinalIncompGraph G).connectedComponentMk a₂ = C₂)
    (hab₂ : (vicinalIncompGraph G).Adj a₂ b₂) :
    CompLt G C₁ C₂ ∨ CompLt G C₂ C₁ := by
  have hne' : (vicinalIncompGraph G).connectedComponentMk a₂ ≠
      (vicinalIncompGraph G).connectedComponentMk a₁ := by rw [ha₁, ha₂]; exact hne.symm
  rcases vicinalLe_strict_of_incomp_adj hab₁ hne' with ⟨h12, _, _, _⟩ | ⟨h21, _, _, _⟩
  · exact Or.inl (compLt_of_witness hne ha₁ hab₁ ha₂ h12)
  · exact Or.inr (compLt_of_witness hne.symm ha₂ hab₂ ha₁ h21)

private def IsLower {V : Type*} (G : SimpleGraph V) (c : V → Bool) (a : V) : Prop :=
  ∃ c₁ b d : V, c c₁ = c a ∧ c b ≠ c a ∧ c d = c b ∧
    a ≠ c₁ ∧ b ≠ d ∧ G.VicinalLe a c₁ ∧ G.VicinalLe b d ∧
    ¬ G.Adj a c₁ ∧ ¬ G.Adj b d ∧ G.Adj a d ∧ G.Adj b c₁

private lemma IsLower.props {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc4 : IsEmpty (cycleGraph 4 ↪g G)) {a c₁ b d : V}
    (hca : c c₁ = c a) (hba : c b ≠ c a) (hdb : c d = c b)
    (hac₁ : a ≠ c₁) (hbd : b ≠ d) (hle_ac : G.VicinalLe a c₁) (hle_bd : G.VicinalLe b d)
    (hnac : ¬ G.Adj a c₁) (hnbd : ¬ G.Adj b d) (had : G.Adj a d) (hbc : G.Adj b c₁) :
    ¬ G.Adj a b ∧ G.Adj c₁ d ∧ G.VicinalLe a d ∧ G.VicinalLe b c₁ := by
  have hcd : G.Adj c₁ d := by
    rcases vicinalLe_iff.mp hle_ac d had with rfl | h
    · exact absurd (hdb.symm.trans hca) hba
    · exact h
  have hnab : ¬ G.Adj a b := fun hab ↦
    not_c4_quad hc4 hac₁ hbd hnac hnbd hab had hbc.symm hcd
  have hle_ad : G.VicinalLe a d := by
    rw [vicinalLe_iff]; intro z haz
    by_cases hzd : z = d
    · exact Or.inl hzd
    · right
      by_contra hndz
      have hcz : G.Adj c₁ z := by
        rcases vicinalLe_iff.mp hle_ac z haz with rfl | h
        · exact absurd haz hnac
        · exact h
      exact not_c4_quad hc4 hac₁ (Ne.symm hzd) hnac (fun h ↦ hndz h) had haz hcd hcz
  have hle_bc : G.VicinalLe b c₁ := by
    rw [vicinalLe_iff]; intro z hbz
    by_cases hzc : z = c₁
    · exact Or.inl hzc
    · right
      by_contra hncz
      have hdz : G.Adj d z := by
        rcases vicinalLe_iff.mp hle_bd z hbz with rfl | h
        · exact absurd hbz hnbd
        · exact h
      exact not_c4_quad hc4 hbd (Ne.symm hzc) hnbd (fun h ↦ hncz h) hbc hbz hcd.symm hdz
  exact ⟨hnab, hcd, hle_ad, hle_bc⟩

private lemma IsLower.not_adj_of_incomp {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProperTwoColoring G c) (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    {a x : V} (ha : IsLower G c a) (hax : (vicinalIncompGraph G).Adj a x) : ¬ G.Adj a x := by
  intro hadj
  obtain ⟨c₁, b, d, hca, _, _, hac₁, _, hle_ac, _, hnac, _, _, _⟩ := ha
  have hnot_le : ¬ G.VicinalLe a x := hax.1
  rw [vicinalLe_iff] at hnot_le; push Not at hnot_le
  obtain ⟨w, haw, hwx, hnxw⟩ := hnot_le
  have hcx : G.Adj c₁ x := by
    rcases vicinalLe_iff.mp hle_ac x hadj with rfl | h
    · exact absurd hca.symm (hc.ne_of_incomp hax)
    · exact h
  have hcw : G.Adj c₁ w := by
    rcases vicinalLe_iff.mp hle_ac w haw with rfl | h
    · exact absurd haw hnac
    · exact h
  exact not_c4_quad hc4 hac₁ (Ne.symm hwx) hnac hnxw hadj haw hcx hcw

private lemma IsLower.color_witness_left {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProperTwoColoring G c) (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    {a x w : V} (ha : IsLower G c a) (hax : (vicinalIncompGraph G).Adj a x)
    (haw : G.Adj a w) (hwx : w ≠ x) (hnxw : ¬ G.Adj x w) : c w = c x := by
  obtain ⟨c₁, b, d, hca, hba, hdb, hac₁, hbd, hle_ac, hle_bd, hnac, hnbd, had, hbc⟩ := ha
  obtain ⟨_, _, _, hle_bc⟩ :=
    IsLower.props hc4 hca hba hdb hac₁ hbd hle_ac hle_bd hnac hnbd had hbc
  have hcxa : c x ≠ c a := (hc.ne_of_incomp hax).symm
  have hcx_eq_b : c x = c b := (bool_eq_or_eq_of_ne hba).resolve_right hcxa
  by_contra hcw_ne
  have hcw_eq_a : c w = c a := (bool_eq_or_eq_of_ne hcxa.symm).resolve_right hcw_ne
  have hcw_adj : G.Adj c₁ w := by
    rcases vicinalLe_iff.mp hle_ac w haw with rfl | h
    · exact absurd haw hnac
    · exact h
  have hle_c1w : G.VicinalLe c₁ w := by
    rcases hc (hca.trans hcw_eq_a.symm) with h | h
    · exact h
    · rcases vicinalLe_iff.mp h a haw.symm with heq | hadj
      · exact absurd heq hac₁
      · exact absurd hadj.symm hnac
  have hwb : G.Adj w b := by
    rcases vicinalLe_iff.mp hle_c1w b hbc.symm with rfl | h
    · exact absurd hcw_eq_a hba
    · exact h
  have hle_xb : G.VicinalLe x b := by
    rcases hc hcx_eq_b with h | h
    · exact h
    · rcases vicinalLe_iff.mp h w hwb.symm with rfl | hxw
      · exact absurd rfl hwx
      · exact absurd hxw hnxw
  have hnot_xa : ¬ G.VicinalLe x a := hax.2
  rw [vicinalLe_iff] at hnot_xa; push Not at hnot_xa
  obtain ⟨z, hxz, hza, hnaz⟩ := hnot_xa
  have hbz : G.Adj b z := by
    rcases vicinalLe_iff.mp hle_xb z hxz with rfl | h
    · rcases vicinalLe_iff.mp (hle_xb.trans hle_bd) z hxz with heq | hdz
      · exact absurd heq hbd
      · exact absurd hdz.symm hnbd
    · exact h
  have hcz : G.Adj c₁ z := by
    rcases vicinalLe_iff.mp hle_bc z hbz with rfl | h
    · rcases vicinalLe_iff.mp hle_c1w x hxz.symm with rfl | hwx'
      · exact absurd rfl hwx
      · exact absurd hwx'.symm hnxw
    · exact h
  rcases bool_eq_or_eq_of_ne hba with hcz_b | hcz_a
  · have hcz_d : c z = c d := hcz_b.trans hdb.symm
    rcases hc hcz_d with hzd | hdz
    · rcases vicinalLe_iff.mp hzd b hbz.symm with heq | hdb'
      · exact absurd heq hbd
      · exact absurd hdb'.symm hnbd
    · rcases vicinalLe_iff.mp hdz a had.symm with heq | hza'
      · exact absurd heq.symm hza
      · exact absurd hza'.symm hnaz
  · have hcz_w : c z = c w := hcz_a.trans hcw_eq_a.symm
    rcases hc hcz_w with hzw | hwz
    · rcases vicinalLe_iff.mp hzw x hxz.symm with rfl | hwx'
      · exact absurd rfl hwx
      · exact absurd hwx'.symm hnxw
    · rcases vicinalLe_iff.mp hwz a haw.symm with heq | hza'
      · exact absurd heq.symm hza
      · exact absurd hza'.symm hnaz

private lemma IsLower.color_witness_right {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProperTwoColoring G c) (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    {a x z : V} (ha : IsLower G c a) (hax : (vicinalIncompGraph G).Adj a x)
    (hxz : G.Adj x z) (hza : z ≠ a) (hnaz : ¬ G.Adj a z) : c z = c a := by
  have hnot_ax : ¬ G.VicinalLe a x := hax.1
  rw [vicinalLe_iff] at hnot_ax; push Not at hnot_ax
  obtain ⟨w, haw, hwx, hnxw⟩ := hnot_ax
  have hcw : c w = c x := ha.color_witness_left hc hc4 hax haw hwx hnxw
  by_contra hcz_ne
  have hcz_x : c z = c x := (bool_eq_or_eq_of_ne (hc.ne_of_incomp hax)).resolve_left hcz_ne
  rcases hc (hcz_x.trans hcw.symm) with hzw | hwz
  · rcases vicinalLe_iff.mp hzw x hxz.symm with rfl | hwx'
    · exact absurd rfl hwx
    · exact absurd hwx'.symm hnxw
  · rcases vicinalLe_iff.mp hwz a haw.symm with heq | hza'
    · exact absurd heq.symm hza
    · exact absurd hza'.symm hnaz

private lemma IsLower.step_incomp {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProperTwoColoring G c) (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    {a x : V} (ha : IsLower G c a) (hax : (vicinalIncompGraph G).Adj a x) : IsLower G c x := by
  have hnax : ¬ G.Adj a x := ha.not_adj_of_incomp hc hc4 hax
  have hnot_ax : ¬ G.VicinalLe a x := hax.1
  rw [vicinalLe_iff] at hnot_ax; push Not at hnot_ax
  obtain ⟨w, haw, hwx, hnxw⟩ := hnot_ax
  have hnot_xa : ¬ G.VicinalLe x a := hax.2
  rw [vicinalLe_iff] at hnot_xa; push Not at hnot_xa
  obtain ⟨z, hxz, hza, hnaz⟩ := hnot_xa
  have hcw : c w = c x := ha.color_witness_left hc hc4 hax haw hwx hnxw
  have hcz : c z = c a := ha.color_witness_right hc hc4 hax hxz hza hnaz
  have hle_xw : G.VicinalLe x w := by
    rcases hc hcw.symm with h | h
    · exact h
    · rcases vicinalLe_iff.mp h a haw.symm with rfl | hxa
      · exact absurd rfl (hc.ne_of_incomp hax)
      · exact absurd hxa.symm hnax
  have hle_az : G.VicinalLe a z := by
    rcases hc hcz.symm with h | h
    · exact h
    · rcases vicinalLe_iff.mp h x hxz.symm with rfl | hax'
      · exact absurd rfl (hc.ne_of_incomp hax)
      · exact absurd hax' hnax
  exact ⟨w, a, z, hcw, hc.ne_of_incomp hax, hcz, hwx.symm, hza.symm,
    hle_xw, hle_az, hnxw, hnaz, hxz, haw⟩

private lemma IsLower.of_reachable {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProperTwoColoring G c) (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    {a x : V} (ha : IsLower G c a) (hr : (vicinalIncompGraph G).Reachable a x) : IsLower G c x := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ha
  | @cons u v _ huv _ ih => exact ih (ha.step_incomp hc hc4 huv)

private def Forbids {V : Type*} (G : SimpleGraph V) (c₀ : V → Bool)
    (C₁ C₂ : (vicinalIncompGraph G).ConnectedComponent) (flip : Bool) : Prop :=
  C₁ ≠ C₂ ∧ ∃ a b c d : V,
    (vicinalIncompGraph G).connectedComponentMk a = C₁ ∧
    (vicinalIncompGraph G).connectedComponentMk b = C₁ ∧
    c₀ a ≠ c₀ b ∧
    (vicinalIncompGraph G).connectedComponentMk c = C₂ ∧
    (vicinalIncompGraph G).connectedComponentMk d = C₂ ∧
    c₀ c ≠ c₀ d ∧
    c₀ a = (c₀ c ^^ flip) ∧
    a ≠ c ∧ b ≠ d ∧
    G.VicinalLe a c ∧ G.VicinalLe b d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ G.Adj a d ∧ G.Adj b c

private lemma incomp_adj_of_quad_witness {V : Type*} {G : SimpleGraph V}
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d) (hle_ac : G.VicinalLe a c)
    (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d) (had : G.Adj a d) (hbc : G.Adj b c)
    (hcd_ne : c ≠ d) :
    (vicinalIncompGraph G).Adj a b ∧ (vicinalIncompGraph G).Adj c d ∧ G.Adj c d := by
  have hab : (vicinalIncompGraph G).Adj a b := by
    rw [vicinalIncompGraph_adj]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases vicinalLe_iff.mp h d had with heq | hbd'
      · exact hbd heq.symm
      · exact hnbd hbd'
    · rcases vicinalLe_iff.mp h c hbc with heq | hac'
      · exact hac heq.symm
      · exact hnac hac'
  have hcd_incomp : (vicinalIncompGraph G).Adj c d := by
    rw [vicinalIncompGraph_adj]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases vicinalLe_iff.mp h b hbc.symm with heq | hdb
      · exact hbd heq
      · exact hnbd hdb.symm
    · rcases vicinalLe_iff.mp h a had.symm with heq | hca
      · exact hac heq
      · exact hnac hca.symm
  have hcd : G.Adj c d := by
    rcases vicinalLe_iff.mp hle_ac d had with heq | h
    · exact absurd heq.symm hcd_ne
    · exact h
  exact ⟨hab, hcd_incomp, hcd⟩

private lemma Forbids.isLower_on_left {V : Type*} {G : SimpleGraph V} {c₀ : V → Bool}
    [DecidableEq (vicinalIncompGraph G).ConnectedComponent]
    (hc₀ : IsProperTwoColoring G c₀) (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    {C₁ C₂ : (vicinalIncompGraph G).ConnectedComponent} {flip : Bool}
    (hf : Forbids G c₀ C₁ C₂ flip) :
    let c' : V → Bool := fun v ↦
      c₀ v ^^ (if (vicinalIncompGraph G).connectedComponentMk v = C₂ then flip else false)
    IsProperTwoColoring G c' ∧ ∀ u : V, (vicinalIncompGraph G).connectedComponentMk u = C₁ →
      IsLower G c' u := by
  obtain ⟨hne, a, b, c, d, ha, hb, hab_c, hc, hd, hcd_c, hflip,
    hac, hbd, hle_ac, hle_bd, hnac, hnbd, had, hbc⟩ := hf
  let σ : (vicinalIncompGraph G).ConnectedComponent → Bool := fun C ↦ if C = C₂ then flip else false
  let c' : V → Bool := fun v ↦ c₀ v ^^ σ ((vicinalIncompGraph G).connectedComponentMk v)
  have hc' : IsProperTwoColoring G c' := hc₀.flip_comp σ
  have hc'a : c' a = c₀ a := by simp [c', σ, ha, hne]
  have hc'b : c' b = c₀ b := by simp [c', σ, hb, hne]
  have hc'c : c' c = c₀ a := by simp [c', σ, hc, hflip]
  have hc'd : c' d = c₀ b := by
    have h1 : c' d = (c₀ d ^^ flip) := by simp [c', σ, hd]
    rw [h1]
    cases hca : c₀ a <;> cases hcb : c₀ b <;> cases hcc : c₀ c <;>
      cases hcd : c₀ d <;> cases flip <;> simp_all
  have hlow_a : IsLower G c' a :=
    ⟨c, b, d, hc'c.trans hc'a.symm, by rw [hc'b, hc'a]; exact hab_c.symm,
      hc'd.trans hc'b.symm, hac, hbd, hle_ac, hle_bd, hnac, hnbd, had, hbc⟩
  refine ⟨hc', fun u hu ↦ hlow_a.of_reachable hc' hc4 (ConnectedComponent.eq.mp (ha.trans hu.symm))⟩

private lemma Forbids.not_chain {V : Type*} {G : SimpleGraph V} {c₀ : V → Bool}
    (hc₀ : IsProperTwoColoring G c₀) (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    {C₁ C₂ C₃ : (vicinalIncompGraph G).ConnectedComponent} {b₁ b₂ : Bool}
    (h12 : Forbids G c₀ C₁ C₂ b₁) (h23 : Forbids G c₀ C₂ C₃ b₂) : False := by
  classical
  obtain ⟨_, a, b, c, d, _, _, _, hc, _, hcd_c, _,
    hac, hbd, hle_ac, _, hnac, hnbd, had, hbc⟩ := h12
  have hcd_ne : c ≠ d := fun h ↦ hcd_c (congrArg c₀ h)
  have ⟨_, hcd_incomp, hcd_adj⟩ :=
    incomp_adj_of_quad_witness hac hbd hle_ac hnac hnbd had hbc hcd_ne
  obtain ⟨hc', hlow⟩ := h23.isLower_on_left hc₀ hc4
  exact (hlow c hc).not_adj_of_incomp hc' hc4 hcd_incomp hcd_adj

private lemma Forbids.eq_of_same_target {V : Type*} {G : SimpleGraph V} {c₀ : V → Bool}
    {C₁ C₂ C₃ : (vicinalIncompGraph G).ConnectedComponent} {b₁ b₂ : Bool}
    (h13 : Forbids G c₀ C₁ C₃ b₁) (h23 : Forbids G c₀ C₂ C₃ b₂) : C₁ = C₂ := by
  by_contra hne
  suffices hmain : ∀ {A B : (vicinalIncompGraph G).ConnectedComponent} {fA fB : Bool},
      Forbids G c₀ A C₃ fA → Forbids G c₀ B C₃ fB → CompLt G A B → False by
    have ⟨_, a₁, b₁', c₁, d₁, ha₁, _, _, _, _, hcd₁, _, hac₁, hbd₁, hle_ac₁, _,
      hnac₁, hnbd₁, had₁, hbc₁⟩ := h13
    have ⟨_, a₂, b₂', c₂, d₂, ha₂, _, _, _, _, hcd₂, _, hac₂, hbd₂, hle_ac₂, _,
      hnac₂, hnbd₂, had₂, hbc₂⟩ := h23
    have hab₁ := (incomp_adj_of_quad_witness hac₁ hbd₁ hle_ac₁ hnac₁ hnbd₁ had₁ hbc₁
      (fun h ↦ hcd₁ (congrArg c₀ h))).1
    have hab₂ := (incomp_adj_of_quad_witness hac₂ hbd₂ hle_ac₂ hnac₂ hnbd₂ had₂ hbc₂
      (fun h ↦ hcd₂ (congrArg c₀ h))).1
    rcases compLt_or_compLt hne ha₁ hab₁ ha₂ hab₂ with h12 | h21
    · exact hmain h13 h23 h12
    · exact hmain h23 h13 h21
  intro A B fA fB hA hB hAB
  obtain ⟨_, a₁, _, _, d₁, ha₁, _, _, _, hd₁, _, _, _, _, _, _, _, _, had₁, _⟩ := hA
  obtain ⟨hBC, a₂, _, c₂, _, ha₂, _, _, hc₂, _, _, _, _, _, _, _, hnac₂, _, _, _⟩ := hB
  let P : V → Prop := fun v ↦ ∀ q : V, (vicinalIncompGraph G).connectedComponentMk q = B → G.Adj q v
  have hPd₁ : P d₁ := fun q hq ↦ by
    have hle := (hAB a₁ q ha₁ hq).1
    rcases vicinalLe_iff.mp hle d₁ had₁ with heq | h
    · exact absurd (hq.symm.trans (heq ▸ hd₁)) hBC
    · exact h
  have hnPc₂ : ¬ P c₂ := fun h ↦ hnac₂ (h a₂ ha₂)
  obtain ⟨p⟩ := ConnectedComponent.eq.mp (hd₁.trans hc₂.symm)
  obtain ⟨x, y, hrx, hxy, hPx, hnPy⟩ := walk_exists_crossing_adj p hPd₁ hnPc₂
  have hxC₃ : (vicinalIncompGraph G).connectedComponentMk x = C₃ :=
    (ConnectedComponent.eq.mpr hrx).symm.trans hd₁
  have hyC₃ : (vicinalIncompGraph G).connectedComponentMk y = C₃ :=
    (ConnectedComponent.eq.mpr hxy.reachable).symm.trans hxC₃
  simp only [P, not_forall] at hnPy
  obtain ⟨u, huB, hnuy⟩ := hnPy
  have hnot_yx : ¬ G.VicinalLe y x := hxy.2
  rw [vicinalLe_iff] at hnot_yx; push Not at hnot_yx
  obtain ⟨t, hyt, htx, hnxt⟩ := hnot_yx
  have ht_ne_B : (vicinalIncompGraph G).connectedComponentMk t ≠ B := fun htB ↦
    hnxt (hPx t htB).symm
  have hnut : ¬ (vicinalIncompGraph G).Adj u t := fun h ↦
    ht_ne_B ((ConnectedComponent.eq.mpr h.reachable).symm.trans huB)
  rw [vicinalIncompGraph_adj] at hnut
  have hcomp : G.VicinalLe u t ∨ G.VicinalLe t u := by tauto
  rcases hcomp with hut | htu
  · rcases vicinalLe_iff.mp hut x (hPx u huB) with heq | htx'
    · exact htx heq.symm
    · exact hnxt htx'.symm
  · rcases vicinalLe_iff.mp htu y hyt.symm with heq | huy
    · exact hBC (huB.symm.trans (heq ▸ hyC₃))
    · exact hnuy huy

private lemma Forbids.cut_step_false {V : Type*} {G : SimpleGraph V} {c₀ c_t : V → Bool}
    (hc₀ : IsProperTwoColoring G c₀) (hc_t : IsProperTwoColoring G c_t)
    (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    {C₁ C₂ : (vicinalIncompGraph G).ConnectedComponent}
    (hct_C₁ : ∀ v : V, (vicinalIncompGraph G).connectedComponentMk v = C₁ → c_t v = c₀ v)
    (hct_C₂ : ∀ v : V, (vicinalIncompGraph G).connectedComponentMk v = C₂ → c_t v = !c₀ v)
    (hlow : ∀ v : V, (vicinalIncompGraph G).connectedComponentMk v = C₁ →
      IsLower G c₀ v ∧ IsLower G c_t v)
    {a b d x y : V}
    (hca : c₀ a ≠ c₀ b) (hdC₂ : (vicinalIncompGraph G).connectedComponentMk d = C₂)
    (hbd : b ≠ d) (had : G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hxC₁ : (vicinalIncompGraph G).connectedComponentMk x = C₁)
    (hyC₁ : (vicinalIncompGraph G).connectedComponentMk y = C₁)
    (hxy : (vicinalIncompGraph G).Adj x y)
    (hxa : G.VicinalLe x a) (hxb : G.VicinalLe x b) (hnya : ¬ G.VicinalLe y a) : False := by
  have hcy_ne_a : c₀ y ≠ c₀ a := by
    intro heq
    rcases hc₀ heq with hya | hay
    · exact hnya hya
    · exact hxy.1 (hxa.trans hay)
  have hcy_eq_b : c₀ y = c₀ b := (bool_eq_or_eq_of_ne hca).resolve_left hcy_ne_a
  have hcx_eq_a : c₀ x = c₀ a :=
    (bool_eq_or_eq_of_ne hca).resolve_right (by rw [← hcy_eq_b]; exact hc₀.ne_of_incomp hxy)
  have hyb : G.VicinalLe y b := by
    rcases hc₀ hcy_eq_b with h | h
    · exact h
    · exact absurd (hxb.trans h) hxy.1
  rw [vicinalLe_iff] at hnya; push Not at hnya
  obtain ⟨z, hyz, hza, hnaz⟩ := hnya
  have hzx : z ≠ x := fun hEq ↦
    (hlow x hxC₁).1.not_adj_of_incomp hc₀ hc4 hxy (hEq ▸ hyz).symm
  have hnxz : ¬ G.Adj x z := fun hxz ↦ by
    rcases vicinalLe_iff.mp hxa z hxz with heq | haz
    · exact hza heq
    · exact hnaz haz
  have hc0z : c₀ z = c₀ x :=
    (hlow y hyC₁).1.color_witness_left hc₀ hc4 hxy.symm hyz hzx hnxz
  have hctz : c_t z = c_t x :=
    (hlow y hyC₁).2.color_witness_left hc_t hc4 hxy.symm hyz hzx hnxz
  have hz_ne_C₂ : (vicinalIncompGraph G).connectedComponentMk z ≠ C₂ := by
    intro hzC₂
    have h1 := hct_C₂ z hzC₂
    have h2 := hct_C₁ x hxC₁
    rw [hctz, h2, ← hc0z] at h1
    cases h : c₀ z <;> rw [h] at h1 <;> exact Bool.noConfusion h1
  have hnzd : ¬ (vicinalIncompGraph G).Adj z d := fun h ↦
    hz_ne_C₂ ((ConnectedComponent.eq.mpr h.reachable).trans hdC₂)
  rw [vicinalIncompGraph_adj] at hnzd
  have hcomp : G.VicinalLe d z ∨ G.VicinalLe z d := by tauto
  rcases hcomp with hdz | hzd
  · rcases vicinalLe_iff.mp hdz a had.symm with heq | hza'
    · exact hza heq.symm
    · exact hnaz hza'.symm
  · have hbz : G.Adj b z := by
      rcases vicinalLe_iff.mp hyb z hyz with rfl | h
      · exact absurd (hc0z.trans hcx_eq_a) hca.symm
      · exact h
    rcases vicinalLe_iff.mp hzd b hbz.symm with heq | hdb
    · exact hbd heq
    · exact hnbd hdb.symm

private lemma Forbids.not_both_of_le {V : Type*} {G : SimpleGraph V} {c₀ : V → Bool}
    (hc₀ : IsProperTwoColoring G c₀) (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    {C₁ C₂ : (vicinalIncompGraph G).ConnectedComponent}
    (hf : Forbids G c₀ C₁ C₂ false) (ht : Forbids G c₀ C₁ C₂ true)
    {a₁ a₂ b₂ c₂ d₂ : V}
    (ha₁C₁ : (vicinalIncompGraph G).connectedComponentMk a₁ = C₁)
    (ha₂C₁ : (vicinalIncompGraph G).connectedComponentMk a₂ = C₁)
    (hb₂C₁ : (vicinalIncompGraph G).connectedComponentMk b₂ = C₁)
    (hc₂C₂ : (vicinalIncompGraph G).connectedComponentMk c₂ = C₂)
    (hd₂C₂ : (vicinalIncompGraph G).connectedComponentMk d₂ = C₂)
    (hab₂_c : c₀ a₂ ≠ c₀ b₂) (hcd₂_c : c₀ c₂ ≠ c₀ d₂)
    (hac₂ : a₂ ≠ c₂) (hbd₂ : b₂ ≠ d₂)
    (hle_ac₂ : G.VicinalLe a₂ c₂)
    (hnac₂ : ¬ G.Adj a₂ c₂) (hnbd₂ : ¬ G.Adj b₂ d₂)
    (had₂ : G.Adj a₂ d₂) (hbc₂ : G.Adj b₂ c₂)
    (hle_a : G.VicinalLe a₁ a₂) : False := by
  classical
  have hne : C₁ ≠ C₂ := hf.1
  let c_t : V → Bool := fun v ↦
    c₀ v ^^ (if (vicinalIncompGraph G).connectedComponentMk v = C₂ then true else false)
  have hct_C₁ : ∀ v : V, (vicinalIncompGraph G).connectedComponentMk v = C₁ → c_t v = c₀ v :=
    fun v hv ↦ by simp [c_t, hv, hne]
  have hct_C₂ : ∀ v : V, (vicinalIncompGraph G).connectedComponentMk v = C₂ → c_t v = !c₀ v :=
    fun v hv ↦ by simp [c_t, hv]
  have hlow₀ : ∀ u : V, (vicinalIncompGraph G).connectedComponentMk u = C₁ → IsLower G c₀ u := by
    have h := hf.isLower_on_left hc₀ hc4
    have hfun : (fun v ↦ c₀ v ^^ (if (vicinalIncompGraph G).connectedComponentMk v = C₂ then
        false else false)) = c₀ := by funext v; simp
    simpa [hfun] using h.2
  have ⟨hc_t, hlow_t⟩ := ht.isLower_on_left hc₀ hc4
  have hlow : ∀ u : V, (vicinalIncompGraph G).connectedComponentMk u = C₁ →
      IsLower G c₀ u ∧ IsLower G c_t u := fun u hu ↦ ⟨hlow₀ u hu, hlow_t u hu⟩
  have ha₁_le_b₂ : G.VicinalLe a₁ b₂ := by
    by_contra hnot_le
    have hnot_rev : ¬ G.VicinalLe b₂ a₁ := fun hba ↦ by
      have ha₁c₂ : G.Adj a₁ c₂ := by
        rcases vicinalLe_iff.mp hba c₂ hbc₂ with heq | h
        · exact absurd (hc₂C₂.symm.trans (heq ▸ ha₁C₁)) hne.symm
        · exact h
      rcases vicinalLe_iff.mp hle_a c₂ ha₁c₂ with heq | h
      · exact hac₂ heq.symm
      · exact hnac₂ h
    have hincomp : (vicinalIncompGraph G).Adj a₁ b₂ := ⟨hnot_le, hnot_rev⟩
    rw [vicinalLe_iff] at hnot_le; push Not at hnot_le
    obtain ⟨w, ha₁w, hwb₂, hnb₂w⟩ := hnot_le
    have hc0w : c₀ w = c₀ b₂ :=
      (hlow a₁ ha₁C₁).1.color_witness_left hc₀ hc4 hincomp ha₁w hwb₂ hnb₂w
    have hctw : c_t w = c_t b₂ :=
      (hlow a₁ ha₁C₁).2.color_witness_left hc_t hc4 hincomp ha₁w hwb₂ hnb₂w
    have hw_ne_C₂ : (vicinalIncompGraph G).connectedComponentMk w ≠ C₂ := by
      intro hwC₂
      have h1 := hct_C₂ w hwC₂
      have h2 := hct_C₁ b₂ hb₂C₁
      rw [hctw, h2, ← hc0w] at h1
      cases h : c₀ w <;> rw [h] at h1 <;> exact Bool.noConfusion h1
    have hnwc₂ : ¬ (vicinalIncompGraph G).Adj w c₂ := fun h ↦
      hw_ne_C₂ ((ConnectedComponent.eq.mpr h.reachable).trans hc₂C₂)
    rw [vicinalIncompGraph_adj] at hnwc₂
    have hcomp : G.VicinalLe c₂ w ∨ G.VicinalLe w c₂ := by tauto
    rcases hcomp with hc₂w | hwc₂
    · rcases vicinalLe_iff.mp hc₂w b₂ hbc₂.symm with heq | hwb
      · exact hwb₂ heq.symm
      · exact hnb₂w hwb.symm
    · have ha₂w : G.Adj a₂ w := by
        rcases vicinalLe_iff.mp hle_a w ha₁w with rfl | h
        · exact absurd hc0w hab₂_c
        · exact h
      rcases vicinalLe_iff.mp hwc₂ a₂ ha₂w.symm with heq | hc₂a₂
      · exact hac₂ heq
      · exact hnac₂ hc₂a₂.symm
  have hab₂_incomp : (vicinalIncompGraph G).Adj a₂ b₂ :=
    (incomp_adj_of_quad_witness hac₂ hbd₂ hle_ac₂ hnac₂ hnbd₂ had₂ hbc₂
      (fun h ↦ hcd₂_c (congrArg c₀ h))).1
  let P : V → Prop := fun v ↦ G.VicinalLe v a₂ ∧ G.VicinalLe v b₂
  have hPa₁ : P a₁ := ⟨hle_a, ha₁_le_b₂⟩
  have hnPa₂ : ¬ P a₂ := fun h ↦ hab₂_incomp.1 h.2
  obtain ⟨p⟩ := ConnectedComponent.eq.mp (ha₁C₁.trans ha₂C₁.symm)
  obtain ⟨x, y, hrx, hxy, hPx, hnPy⟩ := walk_exists_crossing_adj p hPa₁ hnPa₂
  have hxC₁ : (vicinalIncompGraph G).connectedComponentMk x = C₁ :=
    (ConnectedComponent.eq.mpr hrx).symm.trans ha₁C₁
  have hyC₁ : (vicinalIncompGraph G).connectedComponentMk y = C₁ :=
    (ConnectedComponent.eq.mpr hxy.reachable).symm.trans hxC₁
  simp only [P, not_and_or] at hnPy
  rcases hnPy with hnya₂ | hnyb₂
  · exact Forbids.cut_step_false hc₀ hc_t hc4 hct_C₁ hct_C₂ hlow
      hab₂_c hd₂C₂ hbd₂ had₂ hnbd₂ hxC₁ hyC₁ hxy hPx.1 hPx.2 hnya₂
  · exact Forbids.cut_step_false hc₀ hc_t hc4 hct_C₁ hct_C₂ hlow
      hab₂_c.symm hc₂C₂ hac₂ hbc₂ hnac₂ hxC₁ hyC₁ hxy hPx.2 hPx.1 hnyb₂

private lemma Forbids.twist_target {V : Type*} {G : SimpleGraph V} {c₀ : V → Bool}
    [DecidableEq (vicinalIncompGraph G).ConnectedComponent]
    {C₁ C₂ : (vicinalIncompGraph G).ConnectedComponent} {flip : Bool}
    (hf : Forbids G c₀ C₁ C₂ flip) :
    Forbids G (fun v ↦ c₀ v ^^
      (if (vicinalIncompGraph G).connectedComponentMk v = C₂ then true else false))
      C₁ C₂ (!flip) := by
  obtain ⟨hne, a, b, c, d, ha, hb, hab_c, hc, hd, hcd_c, hflip,
    hac, hbd, hle_ac, hle_bd, hnac, hnbd, had, hbc⟩ := hf
  refine ⟨hne, a, b, c, d, ha, hb, ?_, hc, hd, ?_, ?_,
    hac, hbd, hle_ac, hle_bd, hnac, hnbd, had, hbc⟩
  · simpa [ha, hb, hne] using hab_c
  · simpa [hc, hd] using hcd_c
  · dsimp only
    simp only [ha, hc, hne, ↓reduceIte, Bool.xor_false, Bool.xor_true]
    cases h1 : c₀ a <;> cases h2 : c₀ c <;> cases flip <;> simp_all

private lemma Forbids.not_both {V : Type*} {G : SimpleGraph V} {c₀ : V → Bool}
    (hc₀ : IsProperTwoColoring G c₀) (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    {C₁ C₂ : (vicinalIncompGraph G).ConnectedComponent}
    (hf : Forbids G c₀ C₁ C₂ false) (ht : Forbids G c₀ C₁ C₂ true) : False := by
  classical
  have ⟨hne, a₁, b₁, c₁, d₁, ha₁, hb₁, hab₁_c, hc₁, hd₁, hcd₁_c, _,
    hac₁, hbd₁, hle_ac₁, _, hnac₁, hnbd₁, had₁, hbc₁⟩ := hf
  have ⟨_, a₂, b₂, c₂, d₂, ha₂, hb₂, hab₂_c, hc₂, hd₂, hcd₂_c, _,
    hac₂, hbd₂, hle_ac₂, hle_bd₂, hnac₂, hnbd₂, had₂, hbc₂⟩ := ht
  have haligned : ∃ a₂' b₂' c₂' d₂' : V,
      (vicinalIncompGraph G).connectedComponentMk a₂' = C₁ ∧
      (vicinalIncompGraph G).connectedComponentMk b₂' = C₁ ∧
      (vicinalIncompGraph G).connectedComponentMk c₂' = C₂ ∧
      (vicinalIncompGraph G).connectedComponentMk d₂' = C₂ ∧
      c₀ a₁ = c₀ a₂' ∧ c₀ a₂' ≠ c₀ b₂' ∧ c₀ c₂' ≠ c₀ d₂' ∧
      a₂' ≠ c₂' ∧ b₂' ≠ d₂' ∧ G.VicinalLe a₂' c₂' ∧
      ¬ G.Adj a₂' c₂' ∧ ¬ G.Adj b₂' d₂' ∧ G.Adj a₂' d₂' ∧ G.Adj b₂' c₂' := by
    rcases bool_eq_or_eq_of_ne hab₂_c (x := c₀ a₁) with heq | heq
    · exact ⟨a₂, b₂, c₂, d₂, ha₂, hb₂, hc₂, hd₂, heq, hab₂_c, hcd₂_c,
        hac₂, hbd₂, hle_ac₂, hnac₂, hnbd₂, had₂, hbc₂⟩
    · exact ⟨b₂, a₂, d₂, c₂, hb₂, ha₂, hd₂, hc₂, heq, hab₂_c.symm, hcd₂_c.symm,
        hbd₂, hac₂, hle_bd₂, hnbd₂, hnac₂, hbc₂, had₂⟩
  obtain ⟨a₂', b₂', c₂', d₂', ha₂', hb₂', hc₂', hd₂', hceq, hab₂'_c, hcd₂'_c,
    hac₂', hbd₂', hle_ac₂', hnac₂', hnbd₂', had₂', hbc₂'⟩ := haligned
  rcases hc₀ hceq with hle12 | hle21
  · exact Forbids.not_both_of_le hc₀ hc4 hf ht ha₁ ha₂' hb₂' hc₂' hd₂'
      hab₂'_c hcd₂'_c hac₂' hbd₂' hle_ac₂' hnac₂' hnbd₂' had₂' hbc₂' hle12
  · let σ : (vicinalIncompGraph G).ConnectedComponent → Bool :=
      fun C ↦ if C = C₂ then true else false
    let c₀' : V → Bool := fun v ↦ c₀ v ^^ σ ((vicinalIncompGraph G).connectedComponentMk v)
    have hc₀' : IsProperTwoColoring G c₀' := hc₀.flip_comp σ
    have hf' : Forbids G c₀' C₁ C₂ false := by simpa [c₀', σ] using ht.twist_target
    have ht' : Forbids G c₀' C₁ C₂ true := by simpa [c₀', σ] using hf.twist_target
    have hab₁_c' : c₀' a₁ ≠ c₀' b₁ := by simpa [c₀', σ, ha₁, hb₁, hne] using hab₁_c
    have hcd₁_c' : c₀' c₁ ≠ c₀' d₁ := by simpa [c₀', σ, hc₁, hd₁] using hcd₁_c
    exact Forbids.not_both_of_le hc₀' hc4 hf' ht' ha₂' ha₁ hb₁ hc₁ hd₁
      hab₁_c' hcd₁_c' hac₁ hbd₁ hle_ac₁ hnac₁ hnbd₁ had₁ hbc₁ hle21

private lemma forbids_of_crossingQuad {V : Type*} {G : SimpleGraph V} {c₀ : V → Bool}
    (hc₀ : IsProperTwoColoring G c₀) (hc4 : IsEmpty (cycleGraph 4 ↪g G))
    (σ : (vicinalIncompGraph G).ConnectedComponent → Bool)
    (hquad : HasCrossingNonEdgeQuad G
      (fun v ↦ c₀ v ^^ σ ((vicinalIncompGraph G).connectedComponentMk v))) :
    ∃ C₁ C₂ : (vicinalIncompGraph G).ConnectedComponent,
      Forbids G c₀ C₁ C₂ (σ C₁ ^^ σ C₂) := by
  let p : V → Bool := fun v ↦ c₀ v ^^ σ ((vicinalIncompGraph G).connectedComponentMk v)
  have hp : IsProperTwoColoring G p := hc₀.flip_comp σ
  obtain ⟨a, c, b, d, hpa, hpc, hpb, hpd, hac, hbd, hnac, hnbd, had, hbc⟩ :=
    hasCrossingNonEdgeQuad_iff.mp hquad
  have hord : ∃ a' c' b' d' : V,
      p a' = false ∧ p c' = false ∧ p b' = true ∧ p d' = true ∧
      a' ≠ c' ∧ b' ≠ d' ∧ G.VicinalLe a' c' ∧ G.VicinalLe b' d' ∧
      ¬ G.Adj a' c' ∧ ¬ G.Adj b' d' ∧ G.Adj a' d' ∧ G.Adj b' c' := by
    rcases hp (hpa.trans hpc.symm) with hle_ac | hle_ca <;>
      rcases hp (hpb.trans hpd.symm) with hle_bd | hle_db
    · exact ⟨a, c, b, d, hpa, hpc, hpb, hpd, hac, hbd, hle_ac, hle_bd, hnac, hnbd, had, hbc⟩
    · exfalso
      have hcd : G.Adj c d := by
        rcases vicinalLe_iff.mp hle_ac d had with rfl | h
        · simp [hpc] at hpd
        · exact h
      have hab : G.Adj a b := by
        rcases vicinalLe_iff.mp hle_db a had.symm with rfl | h
        · simp [hpa] at hpb
        · exact h.symm
      exact not_c4_quad hc4 hac hbd hnac hnbd hab had hbc.symm hcd
    · exfalso
      have hab : G.Adj a b := by
        rcases vicinalLe_iff.mp hle_ca b hbc.symm with rfl | h
        · simp [hpa] at hpb
        · exact h
      have hcd : G.Adj c d := by
        rcases vicinalLe_iff.mp hle_bd c hbc with rfl | h
        · simp [hpc] at hpd
        · exact h.symm
      exact not_c4_quad hc4 hac hbd hnac hnbd hab had hbc.symm hcd
    · exact ⟨c, a, d, b, hpc, hpa, hpd, hpb, hac.symm, hbd.symm, hle_ca, hle_db,
        fun h ↦ hnac h.symm, fun h ↦ hnbd h.symm, hbc.symm, had.symm⟩
  obtain ⟨a', c', b', d', hpa', hpc', hpb', hpd', hac', hbd',
    hle_ac', hle_bd', hnac', hnbd', had', hbc'⟩ := hord
  have hcd_ne : c' ≠ d' := fun h ↦ by subst h; simp [hpc'] at hpd'
  have ⟨hab_incomp, hcd_incomp, hcd_adj⟩ :=
    incomp_adj_of_quad_witness hac' hbd' hle_ac' hnac' hnbd' had' hbc' hcd_ne
  let C₁ := (vicinalIncompGraph G).connectedComponentMk a'
  let C₂ := (vicinalIncompGraph G).connectedComponentMk c'
  have hbC₁ : (vicinalIncompGraph G).connectedComponentMk b' = C₁ :=
    (ConnectedComponent.eq.mpr hab_incomp.reachable).symm
  have hdC₂ : (vicinalIncompGraph G).connectedComponentMk d' = C₂ :=
    (ConnectedComponent.eq.mpr hcd_incomp.reachable).symm
  have hlow_a : IsLower G p a' :=
    ⟨c', b', d', hpc'.trans hpa'.symm, by rw [hpb', hpa']; decide,
      hpd'.trans hpb'.symm, hac', hbd', hle_ac', hle_bd', hnac', hnbd', had', hbc'⟩
  have hC₁_ne_C₂ : C₁ ≠ C₂ := by
    intro hEq
    have hlow_c : IsLower G p c' := hlow_a.of_reachable hp hc4 (ConnectedComponent.eq.mp hEq)
    exact hlow_c.not_adj_of_incomp hp hc4 hcd_incomp hcd_adj
  have hflip : c₀ a' = (c₀ c' ^^ (σ C₁ ^^ σ C₂)) := by
    have h1 : (c₀ a' ^^ σ C₁) = (c₀ c' ^^ σ C₂) := hpa'.trans hpc'.symm
    cases ha : c₀ a' <;> cases hc : c₀ c' <;> cases s1 : σ C₁ <;> cases s2 : σ C₂ <;> simp_all
  exact ⟨C₁, C₂, hC₁_ne_C₂, a', b', c', d', rfl, hbC₁, hc₀.ne_of_incomp hab_incomp,
    rfl, hdC₂, hc₀.ne_of_incomp hcd_incomp, hflip, hac', hbd',
    hle_ac', hle_bd', hnac', hnbd', had', hbc'⟩

private lemma exists_vicinal_min {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) (s : Finset V), s.card = n → s.Nonempty →
      (∀ u ∈ s, ∀ v ∈ s, G.VicinalLe u v ∨ G.VicinalLe v u) →
      ∃ m ∈ s, ∀ v ∈ s, G.VicinalLe m v
  | 0, s, hcard, hne, _ => absurd (Finset.card_eq_zero.mp hcard) hne.ne_empty
  | n + 1, s, hcard, hne, htot => by
    classical
    obtain ⟨x, hx⟩ := hne
    by_cases hrem : (s.erase x).Nonempty
    · have hcard' : (s.erase x).card = n := by
        rw [Finset.card_erase_of_mem hx, hcard]; omega
      obtain ⟨m, hm_er, hm_min⟩ := exists_vicinal_min n (s.erase x) hcard' hrem
        fun u hu v hv ↦ htot u (Finset.erase_subset x s hu) v (Finset.erase_subset x s hv)
      have hm : m ∈ s := Finset.erase_subset x s hm_er
      rcases htot x hx m hm with hxm | hmx
      · refine ⟨x, hx, fun v hv ↦ ?_⟩
        by_cases hvx : v = x
        · exact hvx ▸ VicinalLe.refl G x
        · exact hxm.trans (hm_min v (Finset.mem_erase.mpr ⟨hvx, hv⟩))
      · refine ⟨m, hm, fun v hv ↦ ?_⟩
        by_cases hvx : v = x
        · exact hvx ▸ hmx
        · exact hm_min v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hrem
      refine ⟨x, hx, fun v hv ↦ ?_⟩
      by_cases hvx : v = x
      · exact hvx ▸ VicinalLe.refl G x
      · exfalso
        have hmem : v ∈ s.erase x := Finset.mem_erase.mpr ⟨hvx, hv⟩
        rw [hrem] at hmem; exact Finset.notMem_empty v hmem

private lemma exists_vicinalChain_of_total {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) (s : Finset V), s.card = n →
      (∀ u ∈ s, ∀ v ∈ s, G.VicinalLe u v ∨ G.VicinalLe v u) →
      ∃ L : List V, G.IsVicinalChain L ∧ ∀ v : V, v ∈ L ↔ v ∈ s
  | 0, s, hcard, _ => by
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs; exact ⟨[], isVicinalChain_nil G, fun v ↦ by simp⟩
  | n + 1, s, hcard, htot => by
    classical
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm_mem, hm_min⟩ := exists_vicinal_min (n + 1) s hcard hne htot
    have hcard' : (s.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    obtain ⟨L', hL', hmem'⟩ := exists_vicinalChain_of_total n (s.erase m) hcard'
      fun u hu v hv ↦ htot u (Finset.erase_subset m s hu) v (Finset.erase_subset m s hv)
    refine ⟨m :: L', isVicinalChain_iff.mpr
      ⟨List.nodup_cons.mpr ⟨fun hmL ↦ Finset.notMem_erase m s ((hmem' m).mp hmL), hL'.nodup⟩,
        List.pairwise_cons.mpr ⟨fun y hy ↦ hm_min y (Finset.erase_subset m s ((hmem' y).mp hy)),
          hL'.pairwise⟩⟩, fun v ↦ ?_⟩
    rw [List.mem_cons, hmem', Finset.mem_erase]
    exact ⟨by rintro (rfl | ⟨_, hvs⟩); exacts [hm_mem, hvs],
      fun hvs ↦ by by_cases hvm : v = m <;> [exact Or.inl hvm; exact Or.inr ⟨hvm, hvs⟩]⟩

/-- Every finite $C_4$-free Dilworth-$2$ graph admits a partition into two vicinal chains whose
2-coloring avoids crossing non-edge quadruples. -/
theorem exists_two_vicinalChains_no_crossingQuad_of_c4Free {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsDilworth2Graph) (hc4 : IsEmpty (cycleGraph 4 ↪g G)) :
    ∃ (L₁ L₂ : List V) (p : V → Bool), G.IsVicinalChain L₁ ∧ G.IsVicinalChain L₂ ∧
      (∀ v : V, v ∈ L₁ ↔ p v = false) ∧ (∀ v : V, v ∈ L₂ ↔ p v = true) ∧
      ¬ HasCrossingNonEdgeQuad G p := by
  let _ := Fintype.ofFinite V
  classical
  obtain ⟨L₁₀, L₂₀, hL₁₀, hL₂₀, hdisj₀, hcov₀⟩ := exists_two_chains_of_isDilworth2Graph hG
  let c₀ : V → Bool := fun v ↦ decide (v ∈ L₂₀)
  have hc₀ : IsProperTwoColoring G c₀ := by
    intro u v heq
    by_cases hu : u ∈ L₂₀
    · have hv : v ∈ L₂₀ := by simpa [c₀, hu] using heq.symm
      exact hL₂₀.vicinalLe_or_vicinalLe hu hv
    · have hv : v ∉ L₂₀ := by simpa [c₀, hu] using heq.symm
      exact hL₁₀.vicinalLe_or_vicinalLe ((hcov₀ u).resolve_right hu) ((hcov₀ v).resolve_right hv)
  let σ : (vicinalIncompGraph G).ConnectedComponent → Bool :=
    fun C ↦ decide (∃ C₁, Forbids G c₀ C₁ C false)
  let p : V → Bool := fun v ↦ c₀ v ^^ σ ((vicinalIncompGraph G).connectedComponentMk v)
  have hp : IsProperTwoColoring G p := hc₀.flip_comp σ
  have hno_quad : ¬ HasCrossingNonEdgeQuad G p := by
    intro hquad
    obtain ⟨C₁, C₂, hforb⟩ := forbids_of_crossingQuad hc₀ hc4 σ hquad
    have hσ₁ : σ C₁ = false := by
      cases h : σ C₁
      · rfl
      · exfalso
        have hex : ∃ C₀, Forbids G c₀ C₀ C₁ false := by
          simpa [σ, decide_eq_true_eq] using h
        obtain ⟨C₀, h01⟩ := hex
        exact h01.not_chain hc₀ hc4 hforb
    rw [hσ₁, Bool.false_xor] at hforb
    cases h : σ C₂
    · rw [h] at hforb
      have htrue : σ C₂ = true := by
        simp only [σ, decide_eq_true_eq]; exact ⟨C₁, hforb⟩
      simp [h] at htrue
    · rw [h] at hforb
      have hex : ∃ C₁', Forbids G c₀ C₁' C₂ false := by
        simpa [σ, decide_eq_true_eq] using h
      obtain ⟨C₁', hf'⟩ := hex
      have hEq : C₁' = C₁ := hf'.eq_of_same_target hforb
      subst hEq
      exact hf'.not_both hc₀ hc4 hforb
  let s₁ : Finset V := Finset.univ.filter fun v ↦ p v = false
  let s₂ : Finset V := Finset.univ.filter fun v ↦ p v = true
  obtain ⟨L₁, hL₁, hmem₁⟩ := exists_vicinalChain_of_total s₁.card s₁ rfl
    fun u hu v hv ↦ hp ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  obtain ⟨L₂, hL₂, hmem₂⟩ := exists_vicinalChain_of_total s₂.card s₂ rfl
    fun u hu v hv ↦ hp ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  exact ⟨L₁, L₂, p, hL₁, hL₂,
    fun v ↦ by simp [hmem₁, s₁], fun v ↦ by simp [hmem₂, s₂], hno_quad⟩

end BadQuadFreePartition

end PaperLib.SimpleGraph
