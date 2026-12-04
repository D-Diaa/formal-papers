module

public import PaperLib.Combinatorics.StructuralDecomposition.ObliviousRouting.ClusterPartition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Variational Log-Potential Refinement and Recursive Cluster Hierarchy

This module implements Step 2 (variational log-potential refinement) and the recursive
cluster hierarchy (`ClusterTree`, `buildClusterTree`, `height_le_four_log`) of
Harrelson–Hildrum–Rao (`[HHR03]`), building on `ClusterPartition`.

## References

- C. Harrelson, K. Hildrum, and S. Rao, *A polynomial-time tree decomposition to minimize
  congestion*, Proc. 15th Annual ACM Symposium on Parallelism in Algorithms and Architectures
  (SPAA), 2003, pp. 34–43, `doi:10.1145/777412.777419`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Function
open scoped BigOperators

/-! ### 4. Step 2: Variational Log-Potential Refinement -/

section Step2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Logarithmic boundary-size potential `Φ(Q) = ∑ B ∈ Q, W_B * log (W_B * |B|)`. -/
noncomputable def logPot (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset (Finset V)) : ℝ :=
  ∑ B ∈ Q, ((G.edgeBoundaryFinset B).card : ℝ) *
    Real.log (((G.edgeBoundaryFinset B).card : ℝ) * (B.card : ℝ))

@[simp] theorem logPot_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    logPot G ∅ = 0 := by simp [logPot]

/-- Combined variational objective `Ψ_A(Q) = logPot G Q + (M₀ / 2) * twoCut G A Q`. -/
noncomputable def varObj (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (Q : Finset (Finset V)) : ℝ :=
  logPot G Q + (hhrM0 (Fintype.card V) / 2) * (twoCut G A Q : ℝ)

/-- Property 1 (small boundary-weight logarithmic expansion) on a cluster `B`. -/
@[expose] def SatisfiesProp1 (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Prop :=
  ∀ S ⊆ B,
    0 < ∑ u ∈ S, bWeight G B u →
    ∑ u ∈ S, bWeight G B u ≤ ((G.edgeBoundaryFinset B).card : ℝ) / 2 →
    hhrAlpha (Fintype.card V) * (∑ u ∈ S, bWeight G B u) *
      Real.log (2 * ((G.edgeBoundaryFinset B).card : ℝ) / ∑ u ∈ S, bWeight G B u) ≤
      (((restrictGraph G B).edgeBoundaryFinset S).card : ℝ)

/-- Property 2 (small cardinality logarithmic expansion) on a cluster `B`. -/
@[expose] def SatisfiesProp2 (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Prop :=
  ∀ S ⊆ B,
    S.Nonempty →
    4 * S.card ≤ B.card →
    ((G.edgeBoundaryFinset B).card : ℝ) / 2 ≤ ∑ u ∈ S, bWeight G B u →
    hhrAlpha (Fintype.card V) * (∑ u ∈ S, bWeight G B u) *
      Real.log ((B.card : ℝ) / (S.card : ℝ)) ≤
      (((restrictGraph G B).edgeBoundaryFinset S).card : ℝ)

/-- Fundamental split inequality for any minimizer `Q` of `varObj G A` on a proper subset `A`. -/
private lemma varObj_split_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {A : Finset V} (hA_lt : A.card < Fintype.card V)
    {Q : Finset (Finset V)} (hQ : IsPartition A Q)
    (hmin : ∀ Q', IsPartition A Q' → varObj G A Q ≤ varObj G A Q')
    {B S : Finset V} (hB : B ∈ Q) (hSB : S ⊆ B) (hSne : S.Nonempty)
    (hBSne : (B \ S).Nonempty) :
    (∑ u ∈ S, bWeight G B u) *
      Real.log ((((G.edgeBoundaryFinset B).card : ℝ) * (B.card : ℝ)) /
        (((G.edgeBoundaryFinset S).card : ℝ) * (S.card : ℝ))) ≤
      (((restrictGraph G B).edgeBoundaryFinset S).card : ℝ) *
        (7 * hhrLog (Fintype.card V)) := by
  let Q' := splitPartition Q B S
  have hQ' : IsPartition A Q' := isPartition_splitPartition hQ hB hSB hSne hBSne
  have hle := hmin Q' hQ'
  have htwo := twoCut_splitPartition G hQ hB hSB hSne hBSne
  have hS_not_er : S ∉ Q.erase B := fun h ↦ by
    have hdisj := hQ.2.1 (Finset.mem_of_mem_erase h) hB (Finset.ne_of_mem_erase h)
    obtain ⟨x, hx⟩ := hSne
    exact Finset.disjoint_left.mp hdisj hx (hSB hx)
  have hBS_not_er : B \ S ∉ Q.erase B := fun h ↦ by
    have hdisj := hQ.2.1 (Finset.mem_of_mem_erase h) hB (Finset.ne_of_mem_erase h)
    obtain ⟨x, hx⟩ := hBSne
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_sdiff.mp hx).1
  have hS_ne_BS : S ≠ B \ S := fun h ↦ by
    obtain ⟨x, hx⟩ := hSne
    have hx' : x ∈ B \ S := h ▸ hx
    exact (Finset.mem_sdiff.mp hx').2 hx
  set WB : ℝ := ((G.edgeBoundaryFinset B).card : ℝ)
  set WS : ℝ := ((G.edgeBoundaryFinset S).card : ℝ)
  set WBS : ℝ := ((G.edgeBoundaryFinset (B \ S)).card : ℝ)
  set wS : ℝ := ∑ u ∈ S, bWeight G B u
  set wBS : ℝ := ∑ u ∈ B \ S, bWeight G B u
  set c : ℝ := (((restrictGraph G B).edgeBoundaryFinset S).card : ℝ)
  set L : ℝ := hhrLog (Fintype.card V)
  have hL3 : (3 : ℝ) < L := three_lt_hhrLog hn
  have hB_lt : B.card < Fintype.card V :=
    lt_of_le_of_lt (Finset.card_le_card (hQ.subset hB)) hA_lt
  have hS_lt : S.card < Fintype.card V := lt_of_le_of_lt (Finset.card_le_card hSB) hB_lt
  have hBS_lt : (B \ S).card < Fintype.card V :=
    lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) hB_lt
  have hWB_pos : 0 < WB :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_card_edgeBoundaryFinset_of_ssubset
      hconn (hQ.1 B hB) (fun h ↦ by rw [h, Finset.card_univ] at hB_lt; exact lt_irrefl _ hB_lt)))
  have hWS_pos : 0 < WS :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_card_edgeBoundaryFinset_of_ssubset
      hconn hSne (fun h ↦ by rw [h, Finset.card_univ] at hS_lt; exact lt_irrefl _ hS_lt)))
  have hWBS_pos : 0 < WBS :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_card_edgeBoundaryFinset_of_ssubset
      hconn hBSne (fun h ↦ by rw [h, Finset.card_univ] at hBS_lt; exact lt_irrefl _ hBS_lt)))
  have hBcard_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (hQ.1 B hB).card_pos
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hBScard_pos : (0 : ℝ) < ((B \ S).card : ℝ) := Nat.cast_pos.mpr hBSne.card_pos
  have hWS_eq : WS = wS + c := card_edgeBoundaryFinset_subset_split G hSB
  have hWBS_eq : WBS = wBS + c := by
    have hsymm : ((restrictGraph G B).edgeBoundaryFinset (B \ S)).card =
        ((restrictGraph G B).edgeBoundaryFinset S).card := by
      congr 1; ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [sym2_mem_edgeBoundaryFinset_iff, restrictGraph_adj, Finset.mem_sdiff]
        tauto
    have hsplit := card_edgeBoundaryFinset_subset_split G (S := B \ S) (C := B) Finset.sdiff_subset
    rw [hsymm] at hsplit
    exact hsplit
  have hWB_sum : WB = wS + wBS := by
    dsimp only [WB, wS, wBS]
    rw [← sum_bWeight_eq_card_edgeBoundaryFinset G B,
      ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSB]
  have hpot_diff : WB * Real.log (WB * (B.card : ℝ)) ≤
      WS * Real.log (WS * (S.card : ℝ)) + WBS * Real.log (WBS * ((B \ S).card : ℝ)) +
        hhrM0 (Fintype.card V) * c := by
    unfold varObj logPot at hle
    rw [← Finset.add_sum_erase _ _ hB] at hle
    have hQ'_sum : ∑ X ∈ Q', ((G.edgeBoundaryFinset X).card : ℝ) *
          Real.log (((G.edgeBoundaryFinset X).card : ℝ) * (X.card : ℝ)) =
        WS * Real.log (WS * (S.card : ℝ)) + WBS * Real.log (WBS * ((B \ S).card : ℝ)) +
        ∑ X ∈ Q.erase B, ((G.edgeBoundaryFinset X).card : ℝ) *
          Real.log (((G.edgeBoundaryFinset X).card : ℝ) * (X.card : ℝ)) := by
      dsimp only [Q']
      rw [splitPartition_eq, Finset.sum_insert (by simp [hS_ne_BS, hS_not_er]),
        Finset.sum_insert hBS_not_er, add_assoc]
    rw [hQ'_sum, htwo] at hle
    push_cast at hle
    linarith
  have hwBS_nonneg : 0 ≤ wBS := Finset.sum_nonneg fun u _ ↦ bWeight_nonneg G B u
  have hwS_nonneg : 0 ≤ wS := Finset.sum_nonneg fun u _ ↦ bWeight_nonneg G B u
  have hc_nonneg : 0 ≤ c := Nat.cast_nonneg _
  have hBS_term : wBS * (Real.log (WBS * ((B \ S).card : ℝ)) -
      Real.log (WB * (B.card : ℝ))) ≤ c := by
    have hcard_le : ((B \ S).card : ℝ) ≤ (B.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
    have hlog_le : Real.log (WBS * ((B \ S).card : ℝ)) - Real.log (WB * (B.card : ℝ)) ≤
        c / WB := by
      rw [← Real.log_div (mul_pos hWBS_pos hBScard_pos).ne' (mul_pos hWB_pos hBcard_pos).ne']
      have h1 : (WBS * ((B \ S).card : ℝ)) / (WB * (B.card : ℝ)) ≤ WBS / WB := by
        rw [div_le_div_iff₀ (mul_pos hWB_pos hBcard_pos) hWB_pos]
        have hmul := mul_le_mul_of_nonneg_left hcard_le (mul_pos hWBS_pos hWB_pos).le
        linarith
      have h2 := Real.log_le_log (div_pos (mul_pos hWBS_pos hBScard_pos)
        (mul_pos hWB_pos hBcard_pos)) h1
      have h3 := Real.log_le_sub_one_of_pos (div_pos hWBS_pos hWB_pos)
      have h4 : WBS / WB - 1 ≤ c / WB := by
        rw [div_sub_one hWB_pos.ne', div_le_div_iff_of_pos_right hWB_pos]
        linarith
      linarith
    calc wBS * (Real.log (WBS * ((B \ S).card : ℝ)) - Real.log (WB * (B.card : ℝ)))
        ≤ wBS * (c / WB) := mul_le_mul_of_nonneg_left hlog_le hwBS_nonneg
      _ ≤ WB * (c / WB) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc_nonneg hWB_pos.le)
      _ = c := mul_div_cancel₀ c hWB_pos.ne'
  have hcube4 : (Fintype.card V : ℝ) ^ 3 ≤ 4 * (Fintype.card V : ℝ) ^ 3 := by
    linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) 3]
  have hlog_WS : Real.log (WS * (S.card : ℝ)) ≤ L :=
    Real.log_le_log (mul_pos hWS_pos hScard_pos)
      ((card_edgeBoundaryFinset_mul_le_cube G S S).trans hcube4)
  have hlog_WBS : Real.log (WBS * ((B \ S).card : ℝ)) ≤ L :=
    Real.log_le_log (mul_pos hWBS_pos hBScard_pos)
      ((card_edgeBoundaryFinset_mul_le_cube G (B \ S) (B \ S)).trans hcube4)
  rw [Real.log_div (mul_pos hWB_pos hBcard_pos).ne' (mul_pos hWS_pos hScard_pos).ne']
  have hM0 : hhrM0 (Fintype.card V) = 4 * L := rfl
  have hid : wS * (Real.log (WB * (B.card : ℝ)) - Real.log (WS * (S.card : ℝ))) =
      WB * Real.log (WB * (B.card : ℝ)) - WS * Real.log (WS * (S.card : ℝ)) -
      WBS * Real.log (WBS * ((B \ S).card : ℝ)) +
      wBS * (Real.log (WBS * ((B \ S).card : ℝ)) - Real.log (WB * (B.card : ℝ))) +
      c * Real.log (WS * (S.card : ℝ)) + c * Real.log (WBS * ((B \ S).card : ℝ)) := by
    rw [hWB_sum, hWS_eq, hWBS_eq]; ring
  nlinarith [hid, hpot_diff, hBS_term, hM0, hL3, hc_nonneg,
    mul_le_mul_of_nonneg_left hlog_WS hc_nonneg,
    mul_le_mul_of_nonneg_left hlog_WBS hc_nonneg]

/-- Step 2 witness for a single proper part `A ⊆ C` (`A.card < Fintype.card V`). -/
structure VarRefineWitness (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) where
  /-- Refined partition of `A`. -/
  parts : Finset (Finset V)
  /-- `parts` partitions `A`. -/
  isPart : IsPartition A parts
  /-- Every part induces a connected subgraph of `G`. -/
  connected : ∀ B ∈ parts, (G.induce (B : Set V)).Connected
  /-- Every part satisfies Property 1. -/
  prop1 : ∀ B ∈ parts, SatisfiesProp1 G B
  /-- Every part satisfies Property 2. -/
  prop2 : ∀ B ∈ parts, SatisfiesProp2 G B
  /-- Variational cut bound inside `A`: for every `T ⊆ A`,
  `intCutCount + bdCutCount ≤ (1/2) * w_A(T) + (7/2) * |∂_{G[A]} T|`. -/
  cut_bound : ∀ T ⊆ A,
    ((intCutCount G parts T + bdCutCount G A parts T : ℕ) : ℝ) ≤
      (1 / 2) * (∑ u ∈ T, bWeight G A u) +
      (7 / 2) * (((restrictGraph G A).edgeBoundaryFinset T).card : ℝ)

private lemma varObj_min_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {A : Finset V} (hA_lt : A.card < Fintype.card V)
    {Q : Finset (Finset V)} (hQ : IsPartition A Q)
    (hmin : ∀ Q', IsPartition A Q' → varObj G A Q ≤ varObj G A Q') :
    ∀ B ∈ Q, (G.induce (B : Set V)).Connected := by
  classical
  intro B hB
  obtain ⟨v₀, hv₀⟩ := hQ.1 B hB
  have : Nonempty (B : Set V) := ⟨⟨v₀, hv₀⟩⟩
  by_contra hnot
  let S : Finset V := B.filter fun v ↦
    ∃ hv : v ∈ B, (G.induce (B : Set V)).Reachable ⟨v₀, hv₀⟩ ⟨v, hv⟩
  have hSB : S ⊆ B := Finset.filter_subset _ B
  have hSne : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, hv₀, Reachable.refl _⟩⟩
  have hBSne : (B \ S).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    apply hnot
    refine ⟨fun x y ↦ ?_⟩
    have hx := (Finset.mem_filter.mp (hempty x.2)).2.2
    have hy := (Finset.mem_filter.mp (hempty y.2)).2.2
    exact hx.symm.trans hy
  have hc0 : ((restrictGraph G B).edgeBoundaryFinset S).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨⟨hxB, hyB, hxy⟩, hside⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
      rcases hside with ⟨hxS, hyS⟩ | ⟨hyS, hxS⟩
      · have hreach := (Finset.mem_filter.mp hxS).2.2
        have hadj : (G.induce (B : Set V)).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ := hxy
        exact hyS (Finset.mem_filter.mpr ⟨hyB, hyB, hreach.trans hadj.reachable⟩)
      · have hreach := (Finset.mem_filter.mp hyS).2.2
        have hadj : (G.induce (B : Set V)).Adj ⟨y, hyB⟩ ⟨x, hxB⟩ := hxy.symm
        exact hxS (Finset.mem_filter.mpr ⟨hxB, hxB, hreach.trans hadj.reachable⟩)
  have hle := hmin (splitPartition Q B S) (isPartition_splitPartition hQ hB hSB hSne hBSne)
  have htwo := twoCut_splitPartition G hQ hB hSB hSne hBSne
  rw [hc0, mul_zero, add_zero] at htwo
  have hS_not_er : S ∉ Q.erase B := fun h ↦ by
    have hdisj := hQ.2.1 (Finset.mem_of_mem_erase h) hB (Finset.ne_of_mem_erase h)
    obtain ⟨x, hx⟩ := hSne; exact Finset.disjoint_left.mp hdisj hx (hSB hx)
  have hBS_not_er : B \ S ∉ Q.erase B := fun h ↦ by
    have hdisj := hQ.2.1 (Finset.mem_of_mem_erase h) hB (Finset.ne_of_mem_erase h)
    obtain ⟨x, hx⟩ := hBSne
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_sdiff.mp hx).1
  have hS_ne_BS : S ≠ B \ S := fun h ↦ by
    obtain ⟨x, hx⟩ := hSne; exact (Finset.mem_sdiff.mp (h ▸ hx)).2 hx
  have hWS_eq : ((G.edgeBoundaryFinset S).card : ℝ) = ∑ u ∈ S, bWeight G B u := by
    have := card_edgeBoundaryFinset_subset_split G hSB
    rw [hc0, Nat.cast_zero, add_zero] at this; exact this
  have hWBS_eq : ((G.edgeBoundaryFinset (B \ S)).card : ℝ) = ∑ u ∈ B \ S, bWeight G B u := by
    have hsymm : ((restrictGraph G B).edgeBoundaryFinset (B \ S)).card = 0 := by
      rw [← hc0]; congr 1; ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [sym2_mem_edgeBoundaryFinset_iff, restrictGraph_adj, Finset.mem_sdiff]
        tauto
    have := card_edgeBoundaryFinset_subset_split G (S := B \ S) (C := B) Finset.sdiff_subset
    rw [hsymm, Nat.cast_zero, add_zero] at this; exact this
  have hWB_eq : ((G.edgeBoundaryFinset B).card : ℝ) =
      ((G.edgeBoundaryFinset S).card : ℝ) + ((G.edgeBoundaryFinset (B \ S)).card : ℝ) := by
    rw [hWS_eq, hWBS_eq, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hSB, sum_bWeight_eq_card_edgeBoundaryFinset]
  have hB_lt : B.card < Fintype.card V :=
    lt_of_le_of_lt (Finset.card_le_card (hQ.subset hB)) hA_lt
  have hWS_pos : (0 : ℝ) < ((G.edgeBoundaryFinset S).card : ℝ) := by
    have hlt : S.card < Fintype.card V := lt_of_le_of_lt (Finset.card_le_card hSB) hB_lt
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      (one_le_card_edgeBoundaryFinset_of_ssubset hconn hSne
        (fun h ↦ by rw [h, Finset.card_univ] at hlt; exact lt_irrefl _ hlt)))
  have hWBS_pos : (0 : ℝ) < ((G.edgeBoundaryFinset (B \ S)).card : ℝ) := by
    have hlt : (B \ S).card < Fintype.card V :=
      lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) hB_lt
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      (one_le_card_edgeBoundaryFinset_of_ssubset hconn hBSne
        (fun h ↦ by rw [h, Finset.card_univ] at hlt; exact lt_irrefl _ hlt)))
  have hScard_lt : (S.card : ℝ) < (B.card : ℝ) := by
    have hcard_add : S.card + (B \ S).card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSB]
    have : 0 < (B \ S).card := hBSne.card_pos
    exact_mod_cast (by omega : S.card < B.card)
  have hBScard_lt : ((B \ S).card : ℝ) < (B.card : ℝ) := by
    have hcard_add : S.card + (B \ S).card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSB]
    have : 0 < S.card := hSne.card_pos
    exact_mod_cast (by omega : (B \ S).card < B.card)
  have hWB_pos : (0 : ℝ) < ((G.edgeBoundaryFinset B).card : ℝ) := by linarith
  have hlog1 : Real.log (((G.edgeBoundaryFinset S).card : ℝ) * (S.card : ℝ)) <
      Real.log (((G.edgeBoundaryFinset B).card : ℝ) * (B.card : ℝ)) :=
    Real.log_lt_log (mul_pos hWS_pos (Nat.cast_pos.mpr hSne.card_pos))
      (mul_lt_mul' (by linarith) hScard_lt (Nat.cast_nonneg _) hWB_pos)
  have hlog2 : Real.log (((G.edgeBoundaryFinset (B \ S)).card : ℝ) * ((B \ S).card : ℝ)) <
      Real.log (((G.edgeBoundaryFinset B).card : ℝ) * (B.card : ℝ)) :=
    Real.log_lt_log (mul_pos hWBS_pos (Nat.cast_pos.mpr hBSne.card_pos))
      (mul_lt_mul' (by linarith) hBScard_lt (Nat.cast_nonneg _) hWB_pos)
  unfold varObj logPot at hle
  rw [htwo, ← Finset.add_sum_erase _ _ hB] at hle
  have hQ'_sum : ∑ X ∈ splitPartition Q B S, ((G.edgeBoundaryFinset X).card : ℝ) *
        Real.log (((G.edgeBoundaryFinset X).card : ℝ) * (X.card : ℝ)) =
      ((G.edgeBoundaryFinset S).card : ℝ) *
        Real.log (((G.edgeBoundaryFinset S).card : ℝ) * (S.card : ℝ)) +
      ((G.edgeBoundaryFinset (B \ S)).card : ℝ) *
        Real.log (((G.edgeBoundaryFinset (B \ S)).card : ℝ) * ((B \ S).card : ℝ)) +
      ∑ X ∈ Q.erase B, ((G.edgeBoundaryFinset X).card : ℝ) *
        Real.log (((G.edgeBoundaryFinset X).card : ℝ) * (X.card : ℝ)) := by
    rw [splitPartition_eq, Finset.sum_insert (by simp [hS_ne_BS, hS_not_er]),
      Finset.sum_insert hBS_not_er, add_assoc]
  rw [hQ'_sum] at hle
  have h1 := mul_lt_mul_of_pos_left hlog1 hWS_pos
  have h2 := mul_lt_mul_of_pos_left hlog2 hWBS_pos
  have hid : ((G.edgeBoundaryFinset B).card : ℝ) *
        Real.log (((G.edgeBoundaryFinset B).card : ℝ) * (B.card : ℝ)) =
      ((G.edgeBoundaryFinset S).card : ℝ) *
        Real.log (((G.edgeBoundaryFinset B).card : ℝ) * (B.card : ℝ)) +
      ((G.edgeBoundaryFinset (B \ S)).card : ℝ) *
        Real.log (((G.edgeBoundaryFinset B).card : ℝ) * (B.card : ℝ)) := by
    rw [hWB_eq]; ring
  linarith

private lemma varObj_min_prop1 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {A : Finset V}
    (hA_lt : A.card < Fintype.card V) {Q : Finset (Finset V)} (hQ : IsPartition A Q)
    (hmin : ∀ Q', IsPartition A Q' → varObj G A Q ≤ varObj G A Q') :
    ∀ B ∈ Q, SatisfiesProp1 G B := by
  set L : ℝ := hhrLog (Fintype.card V)
  have hLpos : 0 < L := hhrLog_pos hn
  intro B hB S hSB hwS_pos hwS_le
  by_contra hlt
  push Not at hlt
  set WB : ℝ := ((G.edgeBoundaryFinset B).card : ℝ)
  set wS : ℝ := ∑ u ∈ S, bWeight G B u
  set c : ℝ := (((restrictGraph G B).edgeBoundaryFinset S).card : ℝ)
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; simp [wS] at hwS_pos
  have hBSne : (B \ S).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    have hBS_eq : S = B := Finset.Subset.antisymm hSB h
    subst hBS_eq
    dsimp only [wS, WB] at hwS_pos hwS_le
    rw [sum_bWeight_eq_card_edgeBoundaryFinset] at hwS_pos hwS_le
    linarith
  have hwS_ge1 : (1 : ℝ) ≤ wS := by
    have hnat : ∃ k : ℕ, wS = (k : ℝ) := ⟨∑ u ∈ S, (G.neighborFinset u \ B).card, by
      simp only [wS, bWeight_eq, Nat.cast_sum]⟩
    obtain ⟨k, hk⟩ := hnat
    rw [hk] at hwS_pos ⊢
    exact_mod_cast (Nat.cast_pos.mp hwS_pos : 0 < k)
  have hratio_ge2 : (2 : ℝ) ≤ WB / wS := by rw [le_div_iff₀ hwS_pos]; linarith
  have hWB_pos : 0 < WB := by linarith
  have h2ratio_pos : 0 < 2 * WB / wS := div_pos (by linarith) hwS_pos
  have h2ratio_le : 2 * WB / wS ≤ 4 * (Fintype.card V : ℝ) ^ 3 := by
    have hWB_le : WB ≤ (Fintype.card V : ℝ) ^ 2 := by
      have h1 : WB ≤ (B.card : ℝ) * (Fintype.card V : ℝ) := by
        dsimp only [WB]; exact_mod_cast card_edgeBoundaryFinset_le_card_mul G B
      have h2 : (B.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ B
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    have hn' : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hn
    calc 2 * WB / wS ≤ 2 * WB / 1 :=
          div_le_div_of_nonneg_left (by linarith) zero_lt_one hwS_ge1
      _ = 2 * WB := div_one _
      _ ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by linarith
      _ ≤ 4 * (Fintype.card V : ℝ) ^ 3 := by nlinarith
  have hlog_pos : 0 < Real.log (2 * WB / wS) := by
    have h4 : (4 : ℝ) ≤ 2 * WB / wS := by rw [le_div_iff₀ hwS_pos]; linarith
    exact Real.log_pos (by linarith)
  have hlog_le : Real.log (2 * WB / wS) ≤ L := Real.log_le_log h2ratio_pos h2ratio_le
  have hc_lt : c < wS / 48 := by
    calc c < hhrAlpha (Fintype.card V) * wS * Real.log (2 * WB / wS) := hlt
      _ ≤ hhrAlpha (Fintype.card V) * wS * L :=
          mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (hhrAlpha_pos hn).le hwS_pos.le)
      _ = wS / 48 := by rw [hhrAlpha_eq]; dsimp only [L]; field_simp [(hhrLog_pos hn).ne']
  have hWS_eq : ((G.edgeBoundaryFinset S).card : ℝ) = wS + c :=
    card_edgeBoundaryFinset_subset_split G hSB
  have hWS_pos : 0 < ((G.edgeBoundaryFinset S).card : ℝ) := by
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    linarith
  have hratio_gt : (48 / 49 : ℝ) * (WB / wS) <
      (WB * (B.card : ℝ)) / (((G.edgeBoundaryFinset S).card : ℝ) * (S.card : ℝ)) := by
    have hS_le_B : (S.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hSB)
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    have h1 : (48 / 49 : ℝ) * (WB / wS) < WB / ((G.edgeBoundaryFinset S).card : ℝ) := by
      rw [mul_div_assoc', div_lt_div_iff₀ hwS_pos hWS_pos]
      nlinarith [hWS_eq, hc_lt, hWB_pos]
    have h2 : WB / ((G.edgeBoundaryFinset S).card : ℝ) ≤
        (WB * (B.card : ℝ)) / (((G.edgeBoundaryFinset S).card : ℝ) * (S.card : ℝ)) := by
      rw [div_le_div_iff₀ hWS_pos (mul_pos hWS_pos hScard_pos)]
      have hmul := mul_le_mul_of_nonneg_left hS_le_B (mul_pos hWB_pos hWS_pos).le
      linarith
    linarith
  have hcube_gt : 2 * WB / wS < ((48 / 49 : ℝ) * (WB / wS)) ^ 3 := by
    have h48 : (2 : ℝ) < (48 / 49 : ℝ) ^ 3 * (WB / wS) ^ 2 := by nlinarith [hratio_ge2]
    have hWBwS_pos : 0 < WB / wS := by linarith
    calc 2 * WB / wS = 2 * (WB / wS) := by ring
      _ < ((48 / 49 : ℝ) ^ 3 * (WB / wS) ^ 2) * (WB / wS) :=
          mul_lt_mul_of_pos_right h48 hWBwS_pos
      _ = ((48 / 49 : ℝ) * (WB / wS)) ^ 3 := by ring
  have hlog_ge : (1 / 3 : ℝ) * Real.log (2 * WB / wS) <
      Real.log ((WB * (B.card : ℝ)) / (((G.edgeBoundaryFinset S).card : ℝ) * (S.card : ℝ))) := by
    have h1 := Real.log_lt_log h2ratio_pos hcube_gt
    rw [Real.log_pow] at h1
    have h2 := Real.log_lt_log (by positivity) hratio_gt
    norm_num at h1
    linarith
  have hsplit := varObj_split_bound hconn hn hA_lt hQ hmin hB hSB hSne hBSne
  have hupper : c * (7 * L) < (7 / 48 : ℝ) * wS * Real.log (2 * WB / wS) := by
    have hmul := mul_lt_mul_of_pos_right hlt (mul_pos (by norm_num : (0 : ℝ) < 7) hLpos)
    have heq : hhrAlpha (Fintype.card V) * wS * Real.log (2 * WB / wS) * (7 * L) =
        (7 / 48 : ℝ) * wS * Real.log (2 * WB / wS) := by
      rw [hhrAlpha_eq]; dsimp only [L]; field_simp [(hhrLog_pos hn).ne']
    linarith
  have hlower : (1 / 3 : ℝ) * wS * Real.log (2 * WB / wS) <
      wS * Real.log ((WB * (B.card : ℝ)) /
        (((G.edgeBoundaryFinset S).card : ℝ) * (S.card : ℝ))) := by
    nlinarith [mul_lt_mul_of_pos_left hlog_ge hwS_pos]
  have hprod_pos : 0 < wS * Real.log (2 * WB / wS) := mul_pos hwS_pos hlog_pos
  linarith

private lemma varObj_min_prop2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {A : Finset V}
    (hA_lt : A.card < Fintype.card V) {Q : Finset (Finset V)} (hQ : IsPartition A Q)
    (hmin : ∀ Q', IsPartition A Q' → varObj G A Q ≤ varObj G A Q') :
    ∀ B ∈ Q, SatisfiesProp2 G B := by
  set L : ℝ := hhrLog (Fintype.card V)
  have hLpos : 0 < L := hhrLog_pos hn
  intro B hB S hSB hSne h4S hwS_ge
  by_contra hlt
  push Not at hlt
  set WB : ℝ := ((G.edgeBoundaryFinset B).card : ℝ)
  set wS : ℝ := ∑ u ∈ S, bWeight G B u
  set c : ℝ := (((restrictGraph G B).edgeBoundaryFinset S).card : ℝ)
  have hBSne : (B \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSB]
    have : 0 < S.card := hSne.card_pos
    omega
  have hB_lt : B.card < Fintype.card V :=
    lt_of_le_of_lt (Finset.card_le_card (hQ.subset hB)) hA_lt
  have hWB_pos : 0 < WB :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_card_edgeBoundaryFinset_of_ssubset
      hconn (hQ.1 B hB) (fun h ↦ by rw [h, Finset.card_univ] at hB_lt; exact lt_irrefl _ hB_lt)))
  have hwS_pos : 0 < wS := by linarith
  have hwS_le_WB : wS ≤ WB := by
    dsimp only [wS, WB]
    rw [← sum_bWeight_eq_card_edgeBoundaryFinset G B]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSB (fun u _ _ ↦ bWeight_nonneg G B u)
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hScard_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := Nat.one_le_cast.mpr hSne.card_pos
  have hratio_ge4 : (4 : ℝ) ≤ (B.card : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hScard_pos]; exact_mod_cast h4S
  have hratio_le : (B.card : ℝ) / (S.card : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ 3 := by
    have hB_le : (B.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ B
    have hn' : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hn
    have hsq : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by nlinarith
    have hcube : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
      have : (Fintype.card V : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
        nlinarith [sq_nonneg (Fintype.card V : ℝ)]
      linarith [show (Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) ^ 3 by ring]
    calc (B.card : ℝ) / (S.card : ℝ) ≤ (B.card : ℝ) / 1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hScard_ge1
      _ = (B.card : ℝ) := div_one _
      _ ≤ 4 * (Fintype.card V : ℝ) ^ 3 := by linarith
  have hlog_pos : 0 < Real.log ((B.card : ℝ) / (S.card : ℝ)) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((B.card : ℝ) / (S.card : ℝ)) ≤ L :=
    Real.log_le_log (by positivity) hratio_le
  have hc_lt : c < WB / 48 := by
    calc c < hhrAlpha (Fintype.card V) * wS * Real.log ((B.card : ℝ) / (S.card : ℝ)) := hlt
      _ ≤ hhrAlpha (Fintype.card V) * WB * L := by
          have := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (hhrAlpha_pos hn).le hwS_pos.le)
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwS_le_WB (hhrAlpha_pos hn).le) hLpos.le
          linarith
      _ = WB / 48 := by rw [hhrAlpha_eq]; dsimp only [L]; field_simp [(hhrLog_pos hn).ne']
  have hWS_eq : ((G.edgeBoundaryFinset S).card : ℝ) = wS + c :=
    card_edgeBoundaryFinset_subset_split G hSB
  have hWS_pos : 0 < ((G.edgeBoundaryFinset S).card : ℝ) := by
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    linarith
  have hratio_gt : (48 / 49 : ℝ) * ((B.card : ℝ) / (S.card : ℝ)) <
      (WB * (B.card : ℝ)) / (((G.edgeBoundaryFinset S).card : ℝ) * (S.card : ℝ)) := by
    have hBcard_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (hQ.1 B hB).card_pos
    rw [mul_div_assoc', div_lt_div_iff₀ hScard_pos (mul_pos hWS_pos hScard_pos)]
    have hWS_lt : ((G.edgeBoundaryFinset S).card : ℝ) < (49 / 48 : ℝ) * WB := by linarith
    have hmul := mul_lt_mul_of_pos_right hWS_lt (mul_pos hBcard_pos hScard_pos)
    linarith
  have hsq_gt : (B.card : ℝ) / (S.card : ℝ) <
      ((48 / 49 : ℝ) * ((B.card : ℝ) / (S.card : ℝ))) ^ 2 := by
    have h48 : (1 : ℝ) < (48 / 49 : ℝ) ^ 2 * ((B.card : ℝ) / (S.card : ℝ)) := by
      nlinarith [hratio_ge4]
    have hrpos : 0 < (B.card : ℝ) / (S.card : ℝ) := by linarith
    calc (B.card : ℝ) / (S.card : ℝ) = 1 * ((B.card : ℝ) / (S.card : ℝ)) := by ring
      _ < ((48 / 49 : ℝ) ^ 2 * ((B.card : ℝ) / (S.card : ℝ))) *
            ((B.card : ℝ) / (S.card : ℝ)) := mul_lt_mul_of_pos_right h48 hrpos
      _ = ((48 / 49 : ℝ) * ((B.card : ℝ) / (S.card : ℝ))) ^ 2 := by ring
  have hlog_ge : (1 / 2 : ℝ) * Real.log ((B.card : ℝ) / (S.card : ℝ)) <
      Real.log ((WB * (B.card : ℝ)) / (((G.edgeBoundaryFinset S).card : ℝ) * (S.card : ℝ))) := by
    have h1 := Real.log_lt_log (by positivity) hsq_gt
    rw [Real.log_pow] at h1
    have h2 := Real.log_lt_log (by positivity) hratio_gt
    norm_num at h1
    linarith
  have hsplit := varObj_split_bound hconn hn hA_lt hQ hmin hB hSB hSne hBSne
  have hupper : c * (7 * L) < (7 / 48 : ℝ) * wS * Real.log ((B.card : ℝ) / (S.card : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right hlt (mul_pos (by norm_num : (0 : ℝ) < 7) hLpos)
    have heq : hhrAlpha (Fintype.card V) * wS * Real.log ((B.card : ℝ) / (S.card : ℝ)) *
        (7 * L) = (7 / 48 : ℝ) * wS * Real.log ((B.card : ℝ) / (S.card : ℝ)) := by
      rw [hhrAlpha_eq]; dsimp only [L]; field_simp [(hhrLog_pos hn).ne']
    linarith
  have hlower : (1 / 2 : ℝ) * wS * Real.log ((B.card : ℝ) / (S.card : ℝ)) <
      wS * Real.log ((WB * (B.card : ℝ)) /
        (((G.edgeBoundaryFinset S).card : ℝ) * (S.card : ℝ))) := by
    nlinarith [mul_lt_mul_of_pos_left hlog_ge hwS_pos]
  have hprod_pos : 0 < wS * Real.log ((B.card : ℝ) / (S.card : ℝ)) := mul_pos hwS_pos hlog_pos
  linarith

private lemma varObj_min_cut_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {A : Finset V}
    (hA_lt : A.card < Fintype.card V) {Q : Finset (Finset V)} (hQ : IsPartition A Q)
    (hmin : ∀ Q', IsPartition A Q' → varObj G A Q ≤ varObj G A Q') :
    ∀ T ⊆ A,
      ((intCutCount G Q T + bdCutCount G A Q T : ℕ) : ℝ) ≤
        (1 / 2) * (∑ u ∈ T, bWeight G A u) +
        (7 / 2) * (((restrictGraph G A).edgeBoundaryFinset T).card : ℝ) := by
    set L : ℝ := hhrLog (Fintype.card V)
    have hLpos : 0 < L := hhrLog_pos hn
    intro T hTA
    by_cases hTne : T.Nonempty
    · let QT := mergePartition Q T
      have hQT : IsPartition A QT := isPartition_mergePartition hQ hTne hTA
      have hle := hmin QT hQT
      have htwo := twoCut_mergePartition_add G hQ hTne hTA
      -- Bound logPot G QT - logPot G Q
      -- First, T is not in (Q.image (· \ T)).filter Nonempty
      have hT_not_in : T ∉ (Q.image fun B ↦ B \ T).filter Finset.Nonempty := by
        intro h
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h).1 with ⟨B, _, hBT⟩
        obtain ⟨x, hx⟩ := hTne
        have : x ∈ B \ T := hBT.symm ▸ hx
        exact (Finset.mem_sdiff.mp this).2 hx
      -- Distinct parts of Q with nonempty B \ T map injectively under (· \ T)
      let Qkeep := Q.filter fun B ↦ (B \ T).Nonempty
      have himg_eq : (Q.image fun B ↦ B \ T).filter Finset.Nonempty =
          Qkeep.image (fun B ↦ B \ T) := by
        ext X
        simp only [Qkeep, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨B, hB, rfl⟩, hne⟩; exact ⟨B, ⟨hB, hne⟩, rfl⟩
        · rintro ⟨B, ⟨hB, hne⟩, rfl⟩; exact ⟨⟨B, hB, rfl⟩, hne⟩
      have hinj : Set.InjOn (fun B : Finset V ↦ B \ T) (Qkeep : Set (Finset V)) := by
        intro B₁ hB₁ B₂ hB₂ heq
        by_contra hne
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hB₁).2
        dsimp only at heq
        have hx2 : x ∈ B₂ \ T := by rwa [← heq]
        exact Finset.disjoint_left.mp
          (hQ.2.1 (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne)
          (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx2).1
      -- Helper bound for each B ∈ Qkeep
      let dB : Finset V → ℕ := fun B ↦
        ∑ u ∈ B \ T, ∑ v ∈ B ∩ T, if G.Adj u v then 1 else 0
      have hcube4 : (Fintype.card V : ℝ) ^ 3 ≤ 4 * (Fintype.card V : ℝ) ^ 3 := by
        linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) 3]
      have hL3 : (3 : ℝ) < L := three_lt_hhrLog hn
      have hpot_diff_le : logPot G QT - logPot G Q ≤
          ((G.edgeBoundaryFinset T).card : ℝ) * L +
          (∑ B ∈ Qkeep, (dB B : ℝ)) * (2 * L) := by
        unfold logPot
        have hQT_sum : ∑ X ∈ QT, ((G.edgeBoundaryFinset X).card : ℝ) *
              Real.log (((G.edgeBoundaryFinset X).card : ℝ) * (X.card : ℝ)) =
            ((G.edgeBoundaryFinset T).card : ℝ) *
              Real.log (((G.edgeBoundaryFinset T).card : ℝ) * (T.card : ℝ)) +
            ∑ B ∈ Qkeep, ((G.edgeBoundaryFinset (B \ T)).card : ℝ) *
              Real.log (((G.edgeBoundaryFinset (B \ T)).card : ℝ) * ((B \ T).card : ℝ)) := by
          dsimp only [QT]
          rw [mergePartition_eq, Finset.sum_insert hT_not_in, himg_eq, Finset.sum_image hinj]
        have hQ_ge : ∑ B ∈ Qkeep, ((G.edgeBoundaryFinset B).card : ℝ) *
              Real.log (((G.edgeBoundaryFinset B).card : ℝ) * (B.card : ℝ)) ≤
            ∑ B ∈ Q, ((G.edgeBoundaryFinset B).card : ℝ) *
              Real.log (((G.edgeBoundaryFinset B).card : ℝ) * (B.card : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Q) fun B hB _ ↦ ?_
          have hB_lt : B.card < Fintype.card V :=
            lt_of_le_of_lt (Finset.card_le_card (hQ.subset hB)) hA_lt
          have hW1 : (1 : ℝ) ≤ ((G.edgeBoundaryFinset B).card : ℝ) := by
            exact_mod_cast one_le_card_edgeBoundaryFinset_of_ssubset hconn (hQ.1 B hB)
              (fun h ↦ by rw [h, Finset.card_univ] at hB_lt; exact lt_irrefl _ hB_lt)
          have hC1 : (1 : ℝ) ≤ (B.card : ℝ) := Nat.one_le_cast.mpr (hQ.1 B hB).card_pos
          exact mul_nonneg (by linarith) (Real.log_nonneg (by nlinarith))
        have hT_le : ((G.edgeBoundaryFinset T).card : ℝ) *
              Real.log (((G.edgeBoundaryFinset T).card : ℝ) * (T.card : ℝ)) ≤
            ((G.edgeBoundaryFinset T).card : ℝ) * L := by
          have hT_lt : T.card < Fintype.card V :=
            lt_of_le_of_lt (Finset.card_le_card hTA) hA_lt
          have hWT_pos : (0 : ℝ) < ((G.edgeBoundaryFinset T).card : ℝ) :=
            Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
              (one_le_card_edgeBoundaryFinset_of_ssubset hconn hTne
                (fun h ↦ by rw [h, Finset.card_univ] at hT_lt; exact lt_irrefl _ hT_lt)))
          have hcube := card_edgeBoundaryFinset_mul_le_cube G T T
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (mul_pos hWT_pos (Nat.cast_pos.mpr hTne.card_pos))
              (hcube.trans hcube4))
            hWT_pos.le
        have hB_step : ∀ B ∈ Qkeep,
            ((G.edgeBoundaryFinset (B \ T)).card : ℝ) *
              Real.log (((G.edgeBoundaryFinset (B \ T)).card : ℝ) * ((B \ T).card : ℝ)) -
            ((G.edgeBoundaryFinset B).card : ℝ) *
              Real.log (((G.edgeBoundaryFinset B).card : ℝ) * (B.card : ℝ)) ≤
            (dB B : ℝ) * (2 * L) := by
          intro B hBk
          obtain ⟨hB, hBTne⟩ := Finset.mem_filter.mp hBk
          set a : ℝ := ((G.edgeBoundaryFinset B).card : ℝ)
          set b : ℝ := ((G.edgeBoundaryFinset (B \ T)).card : ℝ)
          have hB_lt : B.card < Fintype.card V :=
            lt_of_le_of_lt (Finset.card_le_card (hQ.subset hB)) hA_lt
          have hBT_lt : (B \ T).card < Fintype.card V :=
            lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) hB_lt
          have ha_pos : 0 < a :=
            Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
              (one_le_card_edgeBoundaryFinset_of_ssubset hconn (hQ.1 B hB)
                (fun h ↦ by rw [h, Finset.card_univ] at hB_lt; exact lt_irrefl _ hB_lt)))
          have hb_pos : 0 < b :=
            Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
              (one_le_card_edgeBoundaryFinset_of_ssubset hconn hBTne
                (fun h ↦ by rw [h, Finset.card_univ] at hBT_lt; exact lt_irrefl _ hBT_lt)))
          have hBT_card_pos : (0 : ℝ) < ((B \ T).card : ℝ) := Nat.cast_pos.mpr hBTne.card_pos
          have hB_card_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (hQ.1 B hB).card_pos
          have hcard_le : ((B \ T).card : ℝ) ≤ (B.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
          have hb_le : b ≤ a + (dB B : ℝ) := by
            have hnat : (G.edgeBoundaryFinset (B \ T)).card ≤
                (G.edgeBoundaryFinset B).card + dB B := by
              rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff,
                card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
              have h1 : ∑ u ∈ B \ T, (G.neighborFinset u \ B).card ≤
                  ∑ u ∈ B, (G.neighborFinset u \ B).card :=
                Finset.sum_le_sum_of_subset Finset.sdiff_subset
              have h2 : ∑ u ∈ B \ T, (G.neighborFinset u \ (B \ T)).card =
                  (∑ u ∈ B \ T, (G.neighborFinset u \ B).card) + dB B := by
                dsimp only [dB]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                have hdisj : Disjoint (G.neighborFinset u \ B)
                    ((B ∩ T).filter fun v ↦ G.Adj u v) := by
                  rw [Finset.disjoint_left]
                  intro v hv1 hv2
                  exact (Finset.mem_sdiff.mp hv1).2
                    (Finset.mem_inter.mp (Finset.mem_filter.mp hv2).1).1
                have hunion : G.neighborFinset u \ (B \ T) =
                    (G.neighborFinset u \ B) ∪ ((B ∩ T).filter fun v ↦ G.Adj u v) := by
                  ext v
                  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
                    Finset.mem_inter, mem_neighborFinset]
                  tauto
                rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_filter]
              omega
            dsimp only [a, b]; exact_mod_cast hnat
          by_cases hba : b ≤ a
          · have hlog_le : Real.log (b * ((B \ T).card : ℝ)) ≤
                Real.log (a * (B.card : ℝ)) :=
              Real.log_le_log (mul_pos hb_pos hBT_card_pos) (by nlinarith [hba, hcard_le])
            have ha_log_nn : 0 ≤ Real.log (a * (B.card : ℝ)) := by
              have ha1 : (1 : ℝ) ≤ a := by
                dsimp only [a]
                exact_mod_cast one_le_card_edgeBoundaryFinset_of_ssubset hconn (hQ.1 B hB)
                  (fun h ↦ by rw [h, Finset.card_univ] at hB_lt; exact lt_irrefl _ hB_lt)
              have hC1 : (1 : ℝ) ≤ (B.card : ℝ) := Nat.one_le_cast.mpr (hQ.1 B hB).card_pos
              exact Real.log_nonneg (by nlinarith)
            have hd_nn : 0 ≤ (dB B : ℝ) * (2 * L) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hlog_le hb_pos.le,
              mul_le_mul_of_nonneg_right hba ha_log_nn]
          · push Not at hba
            have hlog_bB : Real.log (b * (B.card : ℝ)) ≤ L :=
              Real.log_le_log (mul_pos hb_pos hB_card_pos)
                ((card_edgeBoundaryFinset_mul_le_cube G (B \ T) B).trans hcube4)
            have hlog_step : Real.log (b * ((B \ T).card : ℝ)) ≤
                Real.log (b * (B.card : ℝ)) :=
              Real.log_le_log (mul_pos hb_pos hBT_card_pos) (by nlinarith [hcard_le])
            have hlog_div : Real.log (b * (B.card : ℝ)) - Real.log (a * (B.card : ℝ)) ≤
                (b - a) / a := by
              rw [← Real.log_div (mul_pos hb_pos hB_card_pos).ne' (mul_pos ha_pos hB_card_pos).ne',
                mul_div_mul_right _ _ hB_card_pos.ne']
              have hsub := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
              rwa [div_sub_one ha_pos.ne'] at hsub
            have ha_mul : a * (Real.log (b * (B.card : ℝ)) - Real.log (a * (B.card : ℝ))) ≤
                b - a := by
              calc a * (Real.log (b * (B.card : ℝ)) - Real.log (a * (B.card : ℝ)))
                  ≤ a * ((b - a) / a) := mul_le_mul_of_nonneg_left hlog_div ha_pos.le
                _ = b - a := mul_div_cancel₀ _ ha_pos.ne'
            have hid : b * Real.log (b * (B.card : ℝ)) - a * Real.log (a * (B.card : ℝ)) =
                (b - a) * Real.log (b * (B.card : ℝ)) +
                a * (Real.log (b * (B.card : ℝ)) - Real.log (a * (B.card : ℝ))) := by ring
            nlinarith [hid, ha_mul, hb_le, hba, hL3,
              mul_le_mul_of_nonneg_left hlog_step hb_pos.le,
              mul_le_mul_of_nonneg_left hlog_bB (by linarith : 0 ≤ b - a)]
        rw [hQT_sum]
        have hsum_step : (∑ B ∈ Qkeep, ((G.edgeBoundaryFinset (B \ T)).card : ℝ) *
              Real.log (((G.edgeBoundaryFinset (B \ T)).card : ℝ) * ((B \ T).card : ℝ))) -
            (∑ B ∈ Qkeep, ((G.edgeBoundaryFinset B).card : ℝ) *
              Real.log (((G.edgeBoundaryFinset B).card : ℝ) * (B.card : ℝ))) ≤
            (∑ B ∈ Qkeep, (dB B : ℝ)) * (2 * L) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          exact Finset.sum_le_sum hB_step
        linarith
      -- Bound ∑ B ∈ Qkeep, dB B ≤ |(restrictGraph G A).edgeBoundaryFinset T|
      have hsum_dB_le : (∑ B ∈ Qkeep, dB B) ≤
          ((restrictGraph G A).edgeBoundaryFinset T).card := by
        have hle1 : ∑ B ∈ Qkeep, dB B ≤ ∑ B ∈ Q, dB B :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ Q)
        have hle2 : ∑ B ∈ Q, dB B ≤
            ∑ u ∈ A \ T, ∑ v ∈ T, if G.Adj u v then 1 else 0 := by
          have hpart_sdiff : ∀ B ∈ Q,
              dB B ≤ ∑ u ∈ B \ T, ∑ v ∈ T, if G.Adj u v then 1 else 0 := fun B _ ↦
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset Finset.inter_subset_right
          calc ∑ B ∈ Q, dB B
              ≤ ∑ B ∈ Q, ∑ u ∈ B \ T, ∑ v ∈ T, if G.Adj u v then 1 else 0 :=
                Finset.sum_le_sum hpart_sdiff
            _ = ∑ B ∈ Q, ∑ u ∈ B, if u ∉ T then ∑ v ∈ T, (if G.Adj u v then 1 else 0) else 0 :=
                Finset.sum_congr rfl fun B _ ↦ by
                  rw [← Finset.sum_filter]
                  congr 1; ext u; simp [Finset.mem_sdiff, Finset.mem_filter]
            _ = ∑ u ∈ A, if u ∉ T then ∑ v ∈ T, (if G.Adj u v then 1 else 0) else 0 :=
                hQ.sum_biUnion _
            _ = ∑ u ∈ A \ T, ∑ v ∈ T, if G.Adj u v then 1 else 0 := by
                rw [← Finset.sum_filter]
                congr 1; ext u; simp [Finset.mem_sdiff, Finset.mem_filter]
        have hcross_eq : ∑ u ∈ A \ T, ∑ v ∈ T, (if G.Adj u v then 1 else 0) =
            ((restrictGraph G A).edgeBoundaryFinset T).card := by
          rw [Finset.sum_comm, card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [← Finset.card_filter]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_sdiff, mem_neighborFinset, restrictGraph_adj]
          exact ⟨fun ⟨⟨huA, huT⟩, huv⟩ ↦ ⟨⟨hTA hv, huA, huv.symm⟩, huT⟩,
            fun ⟨⟨_, huA, hvu⟩, huT⟩ ↦ ⟨⟨huA, huT⟩, hvu.symm⟩⟩
        omega
      -- Combine everything!
      have hWT_split : ((G.edgeBoundaryFinset T).card : ℝ) =
          (∑ u ∈ T, bWeight G A u) + (((restrictGraph G A).edgeBoundaryFinset T).card : ℝ) :=
        card_edgeBoundaryFinset_subset_split G hTA
      have hM0_eq : hhrM0 (Fintype.card V) / 2 = 2 * L := by rw [hhrM0_eq]; ring
      have htwo_real : (twoCut G A QT : ℝ) + (intCutCount G Q T : ℝ) +
          2 * (bdCutCount G A Q T : ℝ) =
          (twoCut G A Q : ℝ) + 2 * (((restrictGraph G A).edgeBoundaryFinset T).card : ℝ) := by
        exact_mod_cast htwo
      have hsum_dB_real : ∑ B ∈ Qkeep, (dB B : ℝ) ≤
          (((restrictGraph G A).edgeBoundaryFinset T).card : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hsum_dB_le
      unfold varObj at hle
      rw [hM0_eq] at hle
      have hineq : (2 * L) * ((intCutCount G Q T : ℝ) + 2 * (bdCutCount G A Q T : ℝ) -
            2 * (((restrictGraph G A).edgeBoundaryFinset T).card : ℝ)) ≤
          ((∑ u ∈ T, bWeight G A u) + 3 * (((restrictGraph G A).edgeBoundaryFinset T).card : ℝ)) *
            L := by
        nlinarith [hle, hpot_diff_le, hWT_split, htwo_real, hsum_dB_real, hLpos]
      have hbd_nn : (0 : ℝ) ≤ (bdCutCount G A Q T : ℝ) := Nat.cast_nonneg _
      rw [Nat.cast_add]
      nlinarith [hineq, hLpos, hbd_nn]
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      subst hTne
      simp

/-- Step 2 existence: every nonempty proper subset `A` (`A.card < |V|`) of a connected graph `G`
(`2 ≤ |V|`) admits a `VarRefineWitness G A`. -/
theorem exists_varRefineWitness {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {A : Finset V}
    (_hAne : A.Nonempty) (hA_lt : A.card < Fintype.card V) :
    Nonempty (VarRefineWitness G A) := by
  classical
  let valid : Finset (Finset (Finset V)) :=
    (Finset.powerset (Finset.powerset A)).filter (IsPartition A)
  have hsing_mem : singletonPartition A ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun B hB ↦ ?_,
      isPartition_singletonPartition A⟩
    rcases Finset.mem_image.mp hB with ⟨v, hv, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv)
  obtain ⟨Q, hQ_mem, hQ_min_valid⟩ :=
    Finset.exists_min_image valid (varObj G A) ⟨singletonPartition A, hsing_mem⟩
  have hQ : IsPartition A Q := (Finset.mem_filter.mp hQ_mem).2
  have hmin : ∀ Q', IsPartition A Q' → varObj G A Q ≤ varObj G A Q' := fun Q' hQ' ↦
    hQ_min_valid Q' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun B hB ↦
      Finset.mem_powerset.mpr (hQ'.subset hB), hQ'⟩)
  exact ⟨⟨Q, hQ, varObj_min_connected hconn hA_lt hQ hmin,
    varObj_min_prop1 hconn hn hA_lt hQ hmin, varObj_min_prop2 hconn hn hA_lt hQ hmin,
    varObj_min_cut_bound hconn hn hA_lt hQ hmin⟩⟩

end Step2

/-! ### 5. Combined Non-Leaf Step & Recursive Cluster Hierarchy -/

section Hierarchy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full two-step decomposition witness for a non-leaf cluster `C` (`2 ≤ C.card`). -/
structure ClusterStepWitness (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) where
  /-- Step 1 balanced minimum-cut witness on `C`. -/
  step1 : BalancedCutWitness G C
  /-- Step 2 variational children partitioning `C`. -/
  children : Finset (Finset V)
  /-- `children` partitions `C`. -/
  isPart : IsPartition C children
  /-- Every child has size at most `(3/4) * |C|`. -/
  balanced : ∀ B ∈ children, 4 * B.card ≤ 3 * C.card
  /-- Every child induces a connected subgraph of `G`. -/
  connected : ∀ B ∈ children, (G.induce (B : Set V)).Connected
  /-- Every child satisfies Property 1. -/
  prop1 : ∀ B ∈ children, SatisfiesProp1 G B
  /-- Every child satisfies Property 2. -/
  prop2 : ∀ B ∈ children, SatisfiesProp2 G B
  /-- Combined child boundary weight `μ_C(u) = bWeight G B u` for `u ∈ B ∈ children`. -/
  mu : V → ℝ
  /-- Formula for `mu` on each child `B ∈ children`. -/
  mu_eq : ∀ B ∈ children, ∀ u ∈ B, mu u = bWeight G B u
  /-- `mu` vanishes outside `C`. -/
  mu_zero_of_not_mem : ∀ u ∉ C, mu u = 0
  /-- Master cut bound for `mu` on every `T ⊆ C`:
  `mu(T) ≤ 2 * w_C(T) + 2 * nu0(T) + 4 * |∂_{G[C]} T|`. -/
  mu_cut_le : ∀ T ⊆ C,
    ∑ u ∈ T, mu u ≤
      2 * (∑ u ∈ T, bWeight G C u) + 2 * (∑ u ∈ T, step1.nu0 u) +
      4 * (((restrictGraph G C).edgeBoundaryFinset T).card : ℝ)

theorem ClusterStepWitness.mu_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (w : ClusterStepWitness G C) (u : V) : 0 ≤ w.mu u := by
  by_cases hu : u ∈ C
  · obtain ⟨B, ⟨hB, huB⟩, _⟩ := w.isPart.exists_unique_mem hu
    rw [w.mu_eq B hB u huB]
    exact bWeight_nonneg G B u
  · rw [w.mu_zero_of_not_mem u hu]

/-- Combining Step 1 and Step 2 produces a `ClusterStepWitness G C` for any connected `C` with
`2 ≤ C.card`. -/
theorem exists_clusterStepWitness {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {C : Finset V}
    (hCconn : (G.induce (C : Set V)).Connected) (hCcard : 2 ≤ C.card) :
    Nonempty (ClusterStepWitness G C) := by
  classical
  obtain ⟨s1⟩ := exists_balancedCutWitness hCconn hCcard
  have hA_lt : ∀ A ∈ s1.parts, A.card < Fintype.card V := fun A hA ↦ by
    have h1 := s1.balanced A hA
    have h2 : C.card ≤ Fintype.card V := Finset.card_le_univ C
    omega
  have hex2 : ∀ A : {A // A ∈ s1.parts}, Nonempty (VarRefineWitness G A.1) := fun A ↦
    exists_varRefineWitness hconn hn (s1.isPart.1 A.1 A.2) (hA_lt A.1 A.2)
  let s2 : (A : {A // A ∈ s1.parts}) → VarRefineWitness G A.1 :=
    fun A ↦ Classical.choice (hex2 A)
  let children : Finset (Finset V) :=
    s1.parts.attach.biUnion fun A ↦ (s2 A).parts
  have hdisj_parts : ∀ A₁ A₂ : {A // A ∈ s1.parts}, A₁ ≠ A₂ →
      ∀ B₁ ∈ (s2 A₁).parts, ∀ B₂ ∈ (s2 A₂).parts, Disjoint B₁ B₂ := by
    intro A₁ A₂ hne B₁ hB₁ B₂ hB₂
    have hA_ne : A₁.1 ≠ A₂.1 := fun h ↦ hne (Subtype.ext h)
    exact (s1.isPart.2.1 A₁.2 A₂.2 hA_ne).mono ((s2 A₁).isPart.subset hB₁)
      ((s2 A₂).isPart.subset hB₂)
  have hchildren_part : IsPartition C children := by
    refine ⟨?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_biUnion.mp hB with ⟨A, _, hBA⟩
      exact (s2 A).isPart.1 B hBA
    · intro B₁ hB₁ B₂ hB₂ hne
      rcases Finset.mem_biUnion.mp hB₁ with ⟨A₁, _, hBA₁⟩
      rcases Finset.mem_biUnion.mp hB₂ with ⟨A₂, _, hBA₂⟩
      by_cases hA : A₁ = A₂
      · subst hA; exact (s2 A₁).isPart.2.1 hBA₁ hBA₂ hne
      · exact hdisj_parts A₁ A₂ hA B₁ hBA₁ B₂ hBA₂
    · ext x
      simp only [children, Finset.mem_biUnion, Finset.mem_attach, true_and, id_eq]
      constructor
      · rintro ⟨B, ⟨A, hBA⟩, hxB⟩
        exact s1.isPart.subset A.2 ((s2 A).isPart.subset hBA hxB)
      · intro hxC
        obtain ⟨A, ⟨hA, hxA⟩, _⟩ := s1.isPart.exists_unique_mem hxC
        obtain ⟨B, ⟨hB, hxB⟩, _⟩ := (s2 ⟨A, hA⟩).isPart.exists_unique_mem hxA
        exact ⟨B, ⟨⟨A, hA⟩, hB⟩, hxB⟩
  have hbal : ∀ B ∈ children, 4 * B.card ≤ 3 * C.card := by
    intro B hB
    rcases Finset.mem_biUnion.mp hB with ⟨A, _, hBA⟩
    exact (Nat.mul_le_mul_left 4 (Finset.card_le_card ((s2 A).isPart.subset hBA))).trans
      (s1.balanced A.1 A.2)
  have hBconn : ∀ B ∈ children, (G.induce (B : Set V)).Connected := by
    intro B hB
    rcases Finset.mem_biUnion.mp hB with ⟨A, _, hBA⟩
    exact (s2 A).connected B hBA
  have hBprop1 : ∀ B ∈ children, SatisfiesProp1 G B := by
    intro B hB
    rcases Finset.mem_biUnion.mp hB with ⟨A, _, hBA⟩
    exact (s2 A).prop1 B hBA
  have hBprop2 : ∀ B ∈ children, SatisfiesProp2 G B := by
    intro B hB
    rcases Finset.mem_biUnion.mp hB with ⟨A, _, hBA⟩
    exact (s2 A).prop2 B hBA
  let mu : V → ℝ := fun u ↦ ∑ B ∈ children, if u ∈ B then bWeight G B u else 0
  have hmu_eq : ∀ B ∈ children, ∀ u ∈ B, mu u = bWeight G B u := by
    intro B hB u hu
    dsimp only [mu]
    rw [Finset.sum_eq_single B]
    · simp [hu]
    · intro B' hB' hne
      have hnot : u ∉ B' := Finset.disjoint_left.mp (hchildren_part.2.1 hB hB' hne.symm) hu
      simp [hnot]
    · intro hnot; exact (hnot hB).elim
  have hmu_zero : ∀ u ∉ C, mu u = 0 := fun u hu ↦
    Finset.sum_eq_zero fun B hB ↦ by
      have hnot : u ∉ B := fun huB ↦ hu (hchildren_part.subset hB huB)
      simp [hnot]
  have hmu_cut : ∀ T ⊆ C,
      ∑ u ∈ T, mu u ≤
        2 * (∑ u ∈ T, bWeight G C u) + 2 * (∑ u ∈ T, s1.nu0 u) +
        4 * (((restrictGraph G C).edgeBoundaryFinset T).card : ℝ) := by
    intro T hTC
    -- Split ∑_{u ∈ T} over A ∈ s1.parts
    have hT_split : ∀ f : V → ℝ, ∑ u ∈ T, f u = ∑ A ∈ s1.parts.attach, ∑ u ∈ T ∩ A.1, f u := by
      intro f
      have h1 : ∑ u ∈ T, f u = ∑ u ∈ C, if u ∈ T then f u else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext u; simp only [Finset.mem_filter, iff_and_self]
        exact fun huT ↦ hTC huT
      rw [h1, ← s1.isPart.sum_biUnion, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1; ext u; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
    -- Per-part bound on A ∈ s1.parts
    have hA_bound : ∀ A : {A // A ∈ s1.parts},
        ∑ u ∈ T ∩ A.1, mu u ≤
          (3 / 2) * (∑ u ∈ T ∩ A.1, bWeight G A.1 u) +
          (7 / 2) * (((restrictGraph G A.1).edgeBoundaryFinset (T ∩ A.1)).card : ℝ) := by
      intro A
      have hTA : T ∩ A.1 ⊆ A.1 := Finset.inter_subset_right
      have hsum_muA : ∑ u ∈ T ∩ A.1, mu u =
          (∑ u ∈ T ∩ A.1, bWeight G A.1 u) +
          ((intCutCount G (s2 A).parts (T ∩ A.1) +
            bdCutCount G A.1 (s2 A).parts (T ∩ A.1) : ℕ) : ℝ) := by
        have hpt : ∀ u ∈ T ∩ A.1, mu u = bWeight G A.1 u +
            ((∑ v ∈ A.1, if G.Adj u v ∧ (∃ B ∈ (s2 A).parts, u ∈ B ∧ v ∉ B)
              then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          intro u hu
          have huA : u ∈ A.1 := (Finset.mem_inter.mp hu).2
          obtain ⟨B, ⟨hB, huB⟩, _⟩ := (s2 A).isPart.exists_unique_mem huA
          have hBch : B ∈ children :=
            Finset.mem_biUnion.mpr ⟨A, Finset.mem_attach _ A, hB⟩
          rw [hmu_eq B hBch u huB, bWeight_subset_split G ((s2 A).isPart.subset hB) u]
          congr 2
          rw [← Finset.card_filter]
          congr 1; ext v
          simp only [Finset.mem_inter, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter]
          constructor
          · intro ⟨huv, hvA, hvB⟩; exact ⟨hvA, huv, B, hB, huB, hvB⟩
          · rintro ⟨hvA, huv, B', hB', huB', hvB'⟩
            have heq : B' = B := ((s2 A).isPart.exists_unique_mem huA).unique ⟨hB', huB'⟩ ⟨hB, huB⟩
            exact ⟨huv, hvA, heq ▸ hvB'⟩
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Nat.cast_sum]
        congr 2
        have hsplit_u : ∀ u ∈ T ∩ A.1,
            (∑ v ∈ A.1, if G.Adj u v ∧ (∃ B ∈ (s2 A).parts, u ∈ B ∧ v ∉ B) then 1 else 0) =
            (∑ v ∈ T ∩ A.1, if G.Adj u v ∧ (∃ B ∈ (s2 A).parts, u ∈ B ∧ v ∉ B) then 1 else 0) +
            ∑ v ∈ A.1 \ (T ∩ A.1),
              if G.Adj u v ∧ (∃ B ∈ (s2 A).parts, u ∈ B ∧ v ∉ B) then 1 else 0 := fun u _ ↦ by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTA]
        rw [Finset.sum_congr rfl hsplit_u, Finset.sum_add_distrib]
        rfl
      rw [hsum_muA]
      linarith [(s2 A).cut_bound (T ∩ A.1) hTA]
    -- Relate bWeight G A u = bWeight G C u + nu0 u for u ∈ A
    have hbw_eq : ∀ A : {A // A ∈ s1.parts},
        ∑ u ∈ T ∩ A.1, bWeight G A.1 u =
          (∑ u ∈ T ∩ A.1, bWeight G C u) + ∑ u ∈ T ∩ A.1, s1.nu0 u := by
      intro A
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huA : u ∈ A.1 := (Finset.mem_inter.mp hu).2
      rw [bWeight_subset_split G (s1.isPart.subset A.2) u, s1.nu0_eq A.1 A.2 u huA]
    -- Sum of internal cross-boundaries inside A ∈ s1.parts is at most |∂_{G[C]} T|
    have hcross_sum : ∑ A ∈ s1.parts.attach,
        (((restrictGraph G A.1).edgeBoundaryFinset (T ∩ A.1)).card : ℝ) ≤
        (((restrictGraph G C).edgeBoundaryFinset T).card : ℝ) := by
      rw [← Nat.cast_sum]
      refine Nat.cast_le.mpr ?_
      rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
      have h1 : ∑ A ∈ s1.parts.attach,
            ((restrictGraph G A.1).edgeBoundaryFinset (T ∩ A.1)).card ≤
          ∑ A ∈ s1.parts.attach,
            ∑ u ∈ T ∩ A.1, ((restrictGraph G C).neighborFinset u \ T).card := by
        refine Finset.sum_le_sum fun A _ ↦ ?_
        rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
        refine Finset.sum_le_sum fun u hu ↦ Finset.card_le_card fun v hv ↦ ?_
        simp only [Finset.mem_sdiff, mem_neighborFinset, restrictGraph_adj,
          Finset.mem_inter] at hv ⊢
        exact ⟨⟨s1.isPart.subset A.2 hv.1.1, s1.isPart.subset A.2 hv.1.2.1, hv.1.2.2⟩,
          fun hvT ↦ hv.2 ⟨hvT, hv.1.2.1⟩⟩
      have h2 : ∑ A ∈ s1.parts.attach,
          ∑ u ∈ T ∩ A.1, ((restrictGraph G C).neighborFinset u \ T).card =
          ∑ u ∈ T, ((restrictGraph G C).neighborFinset u \ T).card := by
        have hT_nat : ∀ f : V → ℕ, ∑ u ∈ T, f u = ∑ A ∈ s1.parts.attach, ∑ u ∈ T ∩ A.1, f u := by
          intro f
          have h1' : ∑ u ∈ T, f u = ∑ u ∈ C, if u ∈ T then f u else 0 := by
            rw [← Finset.sum_filter]; congr 1; ext u; simp only [Finset.mem_filter, iff_and_self]
            exact fun huT ↦ hTC huT
          rw [h1', ← s1.isPart.sum_biUnion, ← Finset.sum_attach]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1; ext u; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
        exact (hT_nat _).symm
      omega
    have hsum_all : ∑ u ∈ T, mu u ≤
        (3 / 2) * ((∑ u ∈ T, bWeight G C u) + ∑ u ∈ T, s1.nu0 u) +
        (7 / 2) * (((restrictGraph G C).edgeBoundaryFinset T).card : ℝ) := by
      rw [hT_split mu, hT_split (bWeight G C), hT_split s1.nu0]
      calc ∑ A ∈ s1.parts.attach, ∑ u ∈ T ∩ A.1, mu u
          ≤ ∑ A ∈ s1.parts.attach,
              ((3 / 2) * (∑ u ∈ T ∩ A.1, bWeight G A.1 u) +
               (7 / 2) * (((restrictGraph G A.1).edgeBoundaryFinset (T ∩ A.1)).card : ℝ)) :=
            Finset.sum_le_sum fun A _ ↦ hA_bound A
        _ = (3 / 2) * ((∑ A ∈ s1.parts.attach, ∑ u ∈ T ∩ A.1, bWeight G C u) +
              ∑ A ∈ s1.parts.attach, ∑ u ∈ T ∩ A.1, s1.nu0 u) +
            (7 / 2) * ∑ A ∈ s1.parts.attach,
              (((restrictGraph G A.1).edgeBoundaryFinset (T ∩ A.1)).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            simp_rw [hbw_eq]
            rw [Finset.sum_add_distrib]
        _ ≤ (3 / 2) * ((∑ A ∈ s1.parts.attach, ∑ u ∈ T ∩ A.1, bWeight G C u) +
              ∑ A ∈ s1.parts.attach, ∑ u ∈ T ∩ A.1, s1.nu0 u) +
            (7 / 2) * (((restrictGraph G C).edgeBoundaryFinset T).card : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hcross_sum (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    have hw_nn : 0 ≤ ∑ u ∈ T, bWeight G C u :=
      Finset.sum_nonneg fun u _ ↦ bWeight_nonneg G C u
    have hnu_nn : 0 ≤ ∑ u ∈ T, s1.nu0 u := Finset.sum_nonneg fun u _ ↦ s1.nu0_nonneg u
    have hbd_nn : (0 : ℝ) ≤ (((restrictGraph G C).edgeBoundaryFinset T).card : ℝ) :=
      Nat.cast_nonneg _
    linarith
  exact ⟨⟨s1, children, hchildren_part, hbal, hBconn, hBprop1, hBprop2, mu, hmu_eq, hmu_zero,
    hmu_cut⟩⟩

/-- A complete recursive HHR cluster hierarchy on `G` rooted at `C`. -/
structure ClusterTree (G : SimpleGraph V) [DecidableRel G.Adj] (root : Finset V) where
  /-- All clusters in the subtree rooted at `root`. -/
  clusters : Finset (Finset V)
  /-- `root` is in `clusters`. -/
  root_mem : root ∈ clusters
  /-- Every cluster is a nonempty subset of `root`. -/
  subset_root : ∀ C ∈ clusters, C ⊆ root
  /-- Every cluster is nonempty. -/
  nonempty_of_mem : ∀ C ∈ clusters, C.Nonempty
  /-- Every singleton `{v}` with `v ∈ root` is in `clusters`. -/
  singleton_mem : ∀ v ∈ root, {v} ∈ clusters
  /-- Laminarity of `clusters`. -/
  laminar : ∀ C₁ ∈ clusters, ∀ C₂ ∈ clusters, Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁
  /-- `(3/4)`-ratio-balancedness. -/
  ratio_balanced : ∀ C₁ ∈ clusters, ∀ C₂ ∈ clusters, C₁ ⊂ C₂ →
    (C₁.card : ℝ) ≤ (3 / 4 : ℝ) * (C₂.card : ℝ)
  /-- Every cluster induces a connected subgraph of `G`. -/
  connected : ∀ C ∈ clusters, (G.induce (C : Set V)).Connected
  /-- Every non-root cluster satisfies Property 1. -/
  prop1 : ∀ C ∈ clusters, C ≠ root → SatisfiesProp1 G C
  /-- Every non-root cluster satisfies Property 2. -/
  prop2 : ∀ C ∈ clusters, C ≠ root → SatisfiesProp2 G C
  /-- Every non-leaf cluster (`2 ≤ C.card`) has an attached `ClusterStepWitness` whose children
  belong to `clusters` and are exactly the maximal strict subclusters of `C`. -/
  step : ∀ C ∈ clusters, 2 ≤ C.card → ClusterStepWitness G C
  /-- Children of a non-leaf cluster belong to `clusters`. -/
  children_mem : ∀ (C : Finset V) (hC : C ∈ clusters) (hc : 2 ≤ C.card),
    ∀ B ∈ (step C hC hc).children, B ∈ clusters
  /-- Every strict subcluster `D ⊂ C` is contained in some child `B ∈ (step C).children`. -/
  subset_child : ∀ (C : Finset V) (hC : C ∈ clusters) (hc : 2 ≤ C.card),
    ∀ D ∈ clusters, D ⊂ C → ∃ B ∈ (step C hC hc).children, D ⊆ B

/-- Strong-induction construction of a `ClusterTree G root` for any connected `root`. -/
private noncomputable def buildClusterTreeAux {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ∀ (m : ℕ) (root : Finset V), root.card ≤ m → root.Nonempty →
      (G.induce (root : Set V)).Connected → ClusterTree G root
  | 0, root, hm, hne, _ => (by have := hne.card_pos; omega : False).elim
  | m + 1, root, hm, hne, hrconn =>
    if hcard : 2 ≤ root.card then
      let sw : ClusterStepWitness G root :=
        Classical.choice (exists_clusterStepWitness hconn hn hrconn hcard)
      let sub : ∀ B : {B // B ∈ sw.children}, ClusterTree G B.1 := fun B ↦
        buildClusterTreeAux hconn hn m B.1
          (by have := sw.balanced B.1 B.2; omega)
          (sw.isPart.1 B.1 B.2)
          (sw.connected B.1 B.2)
      let allClusters : Finset (Finset V) :=
        insert root (sw.children.attach.biUnion fun B ↦ (sub B).clusters)
      have hsub_disj : ∀ B₁ B₂ : {B // B ∈ sw.children}, B₁ ≠ B₂ →
          ∀ C₁ ∈ (sub B₁).clusters, ∀ C₂ ∈ (sub B₂).clusters, Disjoint C₁ C₂ := by
        intro B₁ B₂ hne' C₁ hC₁ C₂ hC₂
        exact (sw.isPart.2.1 B₁.2 B₂.2 (fun h ↦ hne' (Subtype.ext h))).mono
          ((sub B₁).subset_root C₁ hC₁) ((sub B₂).subset_root C₂ hC₂)
      have hnot_root : ∀ B : {B // B ∈ sw.children}, ∀ C ∈ (sub B).clusters, C ≠ root := by
        intro B C hC heq
        have hle := Finset.card_le_card ((sub B).subset_root C hC)
        have hbal := sw.balanced B.1 B.2
        rw [heq] at hle; omega
      { clusters := allClusters
        root_mem := Finset.mem_insert_self root _
        subset_root := fun C hC ↦ by
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact Finset.Subset.rfl
          · rcases Finset.mem_biUnion.mp hC' with ⟨B, _, hCB⟩
            exact ((sub B).subset_root C hCB).trans (sw.isPart.subset B.2)
        nonempty_of_mem := fun C hC ↦ by
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hne
          · rcases Finset.mem_biUnion.mp hC' with ⟨B, _, hCB⟩
            exact (sub B).nonempty_of_mem C hCB
        singleton_mem := fun v hv ↦ by
          obtain ⟨B, ⟨hB, hvB⟩, _⟩ := sw.isPart.exists_unique_mem hv
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨⟨B, hB⟩, Finset.mem_attach _ _, (sub ⟨B, hB⟩).singleton_mem v hvB⟩)
        laminar := fun C₁ h₁ C₂ h₂ ↦ by
          rcases Finset.mem_insert.mp h₁ with rfl | h₁'
          · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact Or.inr (Or.inl Finset.Subset.rfl)
            · rcases Finset.mem_biUnion.mp h₂' with ⟨B, _, hCB⟩
              exact Or.inr (Or.inr (((sub B).subset_root C₂ hCB).trans (sw.isPart.subset B.2)))
          · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · rcases Finset.mem_biUnion.mp h₁' with ⟨B, _, hCB⟩
              exact Or.inr (Or.inl (((sub B).subset_root C₁ hCB).trans (sw.isPart.subset B.2)))
            · rcases Finset.mem_biUnion.mp h₁' with ⟨B₁, _, hC₁⟩
              rcases Finset.mem_biUnion.mp h₂' with ⟨B₂, _, hC₂⟩
              by_cases hB : B₁ = B₂
              · subst hB; exact (sub B₁).laminar C₁ hC₁ C₂ hC₂
              · exact Or.inl (hsub_disj B₁ B₂ hB C₁ hC₁ C₂ hC₂)
        ratio_balanced := fun C₁ h₁ C₂ h₂ hlt ↦ by
          rcases Finset.mem_insert.mp h₁ with rfl | h₁'
          · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact (hlt.ne rfl).elim
            · rcases Finset.mem_biUnion.mp h₂' with ⟨B, _, hCB⟩
              have hsub2 := ((sub B).subset_root C₂ hCB).trans (sw.isPart.subset B.2)
              exact (hlt.not_subset hsub2).elim
          · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · rcases Finset.mem_biUnion.mp h₁' with ⟨B, _, hCB⟩
              have hle : C₁.card ≤ B.1.card := Finset.card_le_card ((sub B).subset_root C₁ hCB)
              have hbal := sw.balanced B.1 B.2
              have h4 : (4 : ℝ) * (C₁.card : ℝ) ≤ 3 * (C₂.card : ℝ) := by
                exact_mod_cast (by omega : 4 * C₁.card ≤ 3 * C₂.card)
              linarith
            · rcases Finset.mem_biUnion.mp h₁' with ⟨B₁, _, hC₁⟩
              rcases Finset.mem_biUnion.mp h₂' with ⟨B₂, _, hC₂⟩
              by_cases hB : B₁ = B₂
              · subst hB; exact (sub B₁).ratio_balanced C₁ hC₁ C₂ hC₂ hlt
              · exfalso
                obtain ⟨x, hx⟩ := (sub B₁).nonempty_of_mem C₁ hC₁
                exact Finset.disjoint_left.mp (hsub_disj B₁ B₂ hB C₁ hC₁ C₂ hC₂) hx (hlt.subset hx)
        connected := fun C hC ↦ by
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hrconn
          · rcases Finset.mem_biUnion.mp hC' with ⟨B, _, hCB⟩
            exact (sub B).connected C hCB
        prop1 := fun C hC hne' ↦ by
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact (hne' rfl).elim
          · rcases Finset.mem_biUnion.mp hC' with ⟨B, _, hCB⟩
            by_cases hCB_eq : C = B.1
            · rw [hCB_eq]; exact sw.prop1 B.1 B.2
            · exact (sub B).prop1 C hCB hCB_eq
        prop2 := fun C hC hne' ↦ by
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact (hne' rfl).elim
          · rcases Finset.mem_biUnion.mp hC' with ⟨B, _, hCB⟩
            by_cases hCB_eq : C = B.1
            · rw [hCB_eq]; exact sw.prop2 B.1 B.2
            · exact (sub B).prop2 C hCB hCB_eq
        step := fun C hC hc ↦
          if hCr : C = root then hCr ▸ sw
          else
            let hC' : C ∈ sw.children.attach.biUnion (fun B ↦ (sub B).clusters) :=
              (Finset.mem_insert.mp hC).resolve_left hCr
            let B := (Finset.mem_biUnion.mp hC').choose
            let hB := (Finset.mem_biUnion.mp hC').choose_spec
            (sub B).step C hB.2 hc
        children_mem := fun C hC hc D hD ↦ by
          by_cases hCr : C = root
          · subst hCr
            simp only [↓reduceDIte] at hD
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨⟨D, hD⟩, Finset.mem_attach _ _, (sub ⟨D, hD⟩).root_mem⟩)
          · simp only [hCr, ↓reduceDIte] at hD
            have hC' : C ∈ sw.children.attach.biUnion (fun B ↦ (sub B).clusters) :=
              (Finset.mem_insert.mp hC).resolve_left hCr
            let B := (Finset.mem_biUnion.mp hC').choose
            let hB := (Finset.mem_biUnion.mp hC').choose_spec
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨B, Finset.mem_attach _ _, (sub B).children_mem C hB.2 hc D hD⟩)
        subset_child := fun C hC hc D hD hlt ↦ by
          by_cases hCr : C = root
          · subst hCr
            simp only [↓reduceDIte]
            rcases Finset.mem_insert.mp hD with rfl | hD'
            · exact (hlt.ne rfl).elim
            · rcases Finset.mem_biUnion.mp hD' with ⟨B, _, hDB⟩
              exact ⟨B.1, B.2, (sub B).subset_root D hDB⟩
          · simp only [hCr, ↓reduceDIte]
            have hC' : C ∈ sw.children.attach.biUnion (fun B ↦ (sub B).clusters) :=
              (Finset.mem_insert.mp hC).resolve_left hCr
            let B := (Finset.mem_biUnion.mp hC').choose
            let hB := (Finset.mem_biUnion.mp hC').choose_spec
            rcases Finset.mem_insert.mp hD with rfl | hD'
            · have hsubC := ((sub B).subset_root C hB.2).trans (sw.isPart.subset B.2)
              exact (hlt.not_subset hsubC).elim
            · rcases Finset.mem_biUnion.mp hD' with ⟨B', _, hDB'⟩
              have hBB' : B' = B := by
                by_contra hne'
                obtain ⟨x, hx⟩ := (sub B').nonempty_of_mem D hDB'
                exact Finset.disjoint_left.mp (hsub_disj B' B hne' D hDB' C hB.2) hx (hlt.subset hx)
              exact (sub B).subset_child C hB.2 hc D (hBB' ▸ hDB') hlt }
    else
      -- Leaf case: root.card = 1
      have hcard1 : root.card = 1 := by have := hne.card_pos; omega
      let v₀ := (Finset.card_eq_one.mp hcard1).choose
      let hv₀ : root = {v₀} := (Finset.card_eq_one.mp hcard1).choose_spec
      { clusters := {root}
        root_mem := Finset.mem_singleton_self root
        subset_root := fun C hC ↦ (Finset.mem_singleton.mp hC).subset
        nonempty_of_mem := fun C hC ↦ (Finset.mem_singleton.mp hC).symm ▸ hne
        singleton_mem := fun v hv ↦ by
          rw [hv₀, Finset.mem_singleton] at hv
          subst hv; rw [hv₀]; exact Finset.mem_singleton_self _
        laminar := fun C₁ h₁ C₂ h₂ ↦ by
          rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂]
          exact Or.inr (Or.inl Finset.Subset.rfl)
        ratio_balanced := fun C₁ h₁ C₂ h₂ hlt ↦ by
          rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂] at hlt
          exact (hlt.ne rfl).elim
        connected := fun C hC ↦ (Finset.mem_singleton.mp hC).symm ▸ hrconn
        prop1 := fun C hC hne' ↦ (hne' (Finset.mem_singleton.mp hC)).elim
        prop2 := fun C hC hne' ↦ (hne' (Finset.mem_singleton.mp hC)).elim
        step := fun C hC hc ↦ by
          rw [Finset.mem_singleton.mp hC] at hc; exact (hcard hc).elim
        children_mem := fun C hC hc ↦ by
          rw [Finset.mem_singleton.mp hC] at hc; exact (hcard hc).elim
        subset_child := fun C hC hc ↦ by
          rw [Finset.mem_singleton.mp hC] at hc; exact (hcard hc).elim }

/-- Build a full HHR `ClusterTree G Finset.univ` on any finite connected graph `G` with
`2 ≤ Fintype.card V`. -/
noncomputable def buildClusterTree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) : ClusterTree G Finset.univ :=
  have huniv_ne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  have huniv_conn : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
    have : Nonempty ((Finset.univ : Finset V) : Set V) := huniv_ne.to_subtype
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected x.1 y.1
    exact ⟨w.induce _ fun z _ ↦ Finset.mem_univ z⟩
  buildClusterTreeAux hconn hn (Fintype.card V) Finset.univ (by simp) huniv_ne huniv_conn

/-- Depth bound for any `(3/4)`-ratio-balanced laminar family: if `d = |{A ∈ clusters | C ⊂ A}|`,
then `(4/3 : ℝ) ^ d ≤ (Fintype.card V : ℝ)`. -/
theorem pow_four_thirds_depth_le {clusters : Finset (Finset V)}
    (hnonempty : ∀ C ∈ clusters, C.Nonempty)
    (hlaminar : ∀ C₁ ∈ clusters, ∀ C₂ ∈ clusters, Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁)
    (hbal : ∀ C₁ ∈ clusters, ∀ C₂ ∈ clusters, C₁ ⊂ C₂ →
      (C₁.card : ℝ) ≤ (3 / 4 : ℝ) * (C₂.card : ℝ))
    {C : Finset V} (hC : C ∈ clusters) :
    ((4 / 3 : ℝ) ^ ((clusters.filter fun A ↦ C ⊂ A).card)) * (C.card : ℝ) ≤
      (Fintype.card V : ℝ) := by
  -- Induction on the number of strict ancestors of C
  generalize hk : (clusters.filter fun A ↦ C ⊂ A).card = k
  induction k generalizing C with
  | zero =>
    simp only [pow_zero, one_mul]
    exact_mod_cast Finset.card_le_univ C
  | succ k ih =>
    have hanc_ne : (clusters.filter fun A ↦ C ⊂ A).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨P, hP_mem, hP_min⟩ :=
      Finset.exists_min_image (clusters.filter fun A ↦ C ⊂ A) Finset.card hanc_ne
    obtain ⟨hP_cl, hCP⟩ := Finset.mem_filter.mp hP_mem
    -- Every strict ancestor A of C other than P contains P strictly
    have hfilt_eq : (clusters.filter fun A ↦ C ⊂ A) =
        insert P (clusters.filter fun A ↦ P ⊂ A) := by
      ext A
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro ⟨hA, hCA⟩
        by_cases hAP : A = P
        · exact Or.inl hAP
        · refine Or.inr ⟨hA, ?_⟩
          rcases hlaminar P hP_cl A hA with hdisj | hsub | hsup
          · exfalso
            obtain ⟨x, hx⟩ := hnonempty C hC
            exact Finset.disjoint_left.mp hdisj (hCP.subset hx) (hCA.subset hx)
          · exact hsub.ssubset_of_ne (Ne.symm hAP)
          · exfalso
            have hle := hP_min A (Finset.mem_filter.mpr ⟨hA, hCA⟩)
            have heq := Finset.eq_of_subset_of_card_le hsup hle
            exact hAP heq
      · rintro (rfl | ⟨hA, hPA⟩)
        · exact ⟨hP_cl, hCP⟩
        · exact ⟨hA, hCP.trans hPA⟩
    have hP_not_mem : P ∉ clusters.filter fun A ↦ P ⊂ A := by
      simp
    have hP_card : (clusters.filter fun A ↦ P ⊂ A).card = k := by
      rw [hfilt_eq, Finset.card_insert_of_notMem hP_not_mem] at hk
      omega
    have hih := ih hP_cl hP_card
    have hbalCP := hbal C hC P hP_cl hCP
    calc (4 / 3 : ℝ) ^ (k + 1) * (C.card : ℝ)
        = (4 / 3 : ℝ) ^ k * ((4 / 3 : ℝ) * (C.card : ℝ)) := by rw [pow_succ]; ring
      _ ≤ (4 / 3 : ℝ) ^ k * (P.card : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (Fintype.card V : ℝ) := hih

/-- Height bound: any `(3/4)`-ratio-balanced laminar family of nonempty clusters on `V`
(`2 ≤ Fintype.card V`) has `sup clusterDepth ≤ 4 * Real.log (Fintype.card V + 2)`. -/
theorem height_le_four_log {clusters : Finset (Finset V)}
    (hnonempty : ∀ C ∈ clusters, C.Nonempty)
    (hlaminar : ∀ C₁ ∈ clusters, ∀ C₂ ∈ clusters, Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁)
    (hbal : ∀ C₁ ∈ clusters, ∀ C₂ ∈ clusters, C₁ ⊂ C₂ →
      (C₁.card : ℝ) ≤ (3 / 4 : ℝ) * (C₂.card : ℝ))
    (hn : 2 ≤ Fintype.card V) :
    ((clusters.sup fun C ↦ (clusters.filter fun A ↦ C ⊂ A).card : ℕ) : ℝ) ≤
      4 * Real.log ((Fintype.card V : ℝ) + 2) := by
  have hlog43 : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := by
    have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    have h2 : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hbound : ∀ C ∈ clusters,
      (((clusters.filter fun A ↦ C ⊂ A).card : ℕ) : ℝ) ≤
        4 * Real.log ((Fintype.card V : ℝ) + 2) := by
    intro C hC
    have hpow := pow_four_thirds_depth_le hnonempty hlaminar hbal hC
    have hC1 : (1 : ℝ) ≤ (C.card : ℝ) := Nat.one_le_cast.mpr (hnonempty C hC).card_pos
    have hpow1 : (4 / 3 : ℝ) ^ ((clusters.filter fun A ↦ C ⊂ A).card) ≤
        (Fintype.card V : ℝ) + 2 := by
      have h1 : (4 / 3 : ℝ) ^ ((clusters.filter fun A ↦ C ⊂ A).card) ≤
          (4 / 3 : ℝ) ^ ((clusters.filter fun A ↦ C ⊂ A).card) * (C.card : ℝ) :=
        le_mul_of_one_le_right (by positivity) hC1
      linarith
    have hlog_le := Real.log_le_log (by positivity) hpow1
    rw [Real.log_pow] at hlog_le
    nlinarith [Nat.cast_nonneg (α := ℝ) ((clusters.filter fun A ↦ C ⊂ A).card), hlog43]
  by_cases hne : clusters.Nonempty
  · obtain ⟨C, hC, hCmax⟩ := Finset.exists_mem_eq_sup clusters hne
      (fun C ↦ (clusters.filter fun A ↦ C ⊂ A).card)
    rw [hCmax]
    exact hbound C hC
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
    have hn' : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hn
    have hlog_nn : 0 ≤ Real.log ((Fintype.card V : ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith

end Hierarchy

end PaperLib.SimpleGraph
