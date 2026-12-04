/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BoardTiling.Basic
public import PaperLib.Combinatorics.FlowPolytope.PiecewisePoly

import PaperLib.Combinatorics.BoardTiling.Counting
import PaperLib.Combinatorics.FlowPolytope.Basic
import PaperLib.Combinatorics.FlowPolytope.Reduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unit Transit Flows on Ordered Digraphs and One-Dimensional Board Tilings

This module develops unit source-to-sink transit flows on ordered digraphs, proves exact `{0, 1}`
edge-cut bounds, establishes canonical bijections between `Λ`-board tilings of `[n]` and
nonnegative/positive unit transit flows on restricted complete ordered digraphs, derives the
Fibonacci recurrence for `{1, 2}`-restricted weighted flow sums, and verifies compatibility of
adjacent tile merging with shortcut-edge reduction under standard Lean axioms.

## Main declarations

* **Unit transit net flow and cut bounds**:
  `unitTransitNetFlow`, `prefix_sum_unitTransitNetFlow`,
  `nonnegFlow_unitTransit_cut_sum_eq_one`, `nonnegFlow_unitTransit_edge_le_one`, and
  `nonnegFlow_unitTransit_edge_eq_zero_or_one`.
* **Board tiling bijections and tile-merge compatibility**:
  `boardTilingEquivUnitPathFlow`, `boardTilingRestrictedEquivNonnegFlow`,
  `card_boardTilings_eq_weightedFlowSum_one`, `boardTilingCount_one_two_eq_weightedFlowSum`,
  `weightedFlowSum_one_two_recurrence`, `boardTilingEquivPosFlow`,
  `weightedPosFlowSum_boardTilings_eq_card`, `mergeAdjacentTiles`,
  `mergeAdjacentTiles_flow_compatible`, and `completeOrderedDigraphFour_boardTiling_example`.
-/

public section

namespace PaperLib.Combinatorics.Polytope

open Finset

/-! ### 1. Unit Transit Net Flow and Edge-Cut `{0, 1}` Bounds -/

section UnitTransitNetFlow

/-- Unit source-to-sink net flow on `Fin (n + 1)`: `+1` at `0` and `-1` at `Fin.last n`. -/
def unitTransitNetFlow (n : ℕ) : Fin (n + 1) → ℤ :=
  Pi.single 0 1 - Pi.single (Fin.last n) 1

/-- Definitional unfolding of `unitTransitNetFlow`. -/
theorem unitTransitNetFlow_def (n : ℕ) :
    unitTransitNetFlow n = Pi.single 0 1 - Pi.single (Fin.last n) 1 := by
  unfold unitTransitNetFlow; rfl

/-- On `Fin 1` (`n = 0`), the unit transit net flow vanishes identically. -/
@[simp]
theorem unitTransitNetFlow_zero : unitTransitNetFlow 0 = 0 := by
  ext i; fin_cases i; simp [unitTransitNetFlow_def]

/-- For `1 ≤ n`, `unitTransitNetFlow n 0 = 1`. -/
@[simp]
theorem unitTransitNetFlow_apply_zero {n : ℕ} (hn : 1 ≤ n) : unitTransitNetFlow n 0 = 1 := by
  simp [unitTransitNetFlow_def, Fin.ne_of_lt (show (0 : Fin (n + 1)) < Fin.last n from hn)]

/-- For `1 ≤ n`, `unitTransitNetFlow n (Fin.last n) = -1`. -/
@[simp]
theorem unitTransitNetFlow_apply_last {n : ℕ} (hn : 1 ≤ n) :
    unitTransitNetFlow n (Fin.last n) = -1 := by
  simp [unitTransitNetFlow_def, (Fin.ne_of_lt (show (0 : Fin (n + 1)) < Fin.last n from hn)).symm]

/-- At any interior vertex `i ≠ 0, Fin.last n`, `unitTransitNetFlow n i = 0`. -/
@[simp]
theorem unitTransitNetFlow_apply_of_ne {n : ℕ} {i : Fin (n + 1)}
    (hi0 : i ≠ 0) (hil : i ≠ Fin.last n) : unitTransitNetFlow n i = 0 := by
  simp [unitTransitNetFlow_def, hi0, hil]

/-- The total sum of `unitTransitNetFlow n` across `Fin (n + 1)` vanishes. -/
theorem sum_unitTransitNetFlow (n : ℕ) : ∑ i : Fin (n + 1), unitTransitNetFlow n i = 0 := by
  simp [unitTransitNetFlow_def, Finset.sum_sub_distrib]

/-- Prefix sums of `unitTransitNetFlow n` equal `1` before the sink and `0` at the sink. -/
theorem prefix_sum_unitTransitNetFlow (n : ℕ) (i : Fin (n + 1)) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), unitTransitNetFlow n j =
      if i < Fin.last n then 1 else 0 := by
  have hs0 : ∑ j ∈ Finset.univ.filter (· ≤ i), (Pi.single (0 : Fin (n + 1)) (1 : ℤ) j) = 1 := by
    rw [Finset.sum_eq_single 0 (fun _ _ hj ↦ by simp [hj]) (fun h ↦ absurd (by simp) h)]; simp
  have hsl : ∑ j ∈ Finset.univ.filter (· ≤ i), (Pi.single (Fin.last n) (1 : ℤ) j) =
      if Fin.last n ≤ i then 1 else 0 := by
    split_ifs with hl
    · rw [Finset.sum_eq_single (Fin.last n) (fun _ _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.last n), hl⟩) h)]; simp
    · exact Finset.sum_eq_zero fun j hj ↦ by
        simp [show j ≠ Fin.last n from fun h ↦ hl (h ▸ (Finset.mem_filter.mp hj).2)]
  simp only [unitTransitNetFlow_def, Pi.sub_apply, Finset.sum_sub_distrib, hs0, hsl]
  by_cases hlt : i < Fin.last n <;> simp [hlt, not_le_of_gt, le_of_not_gt]

/-- Across every vertex cut `(≤ i, > i)` with `i < Fin.last n`, any nonnegative flow realizing
`unitTransitNetFlow n` carries total flow `1`. -/
theorem nonnegFlow_unitTransit_cut_sum_eq_one {n : ℕ} {E : Type*} [Fintype E]
    (G : FlowPolytope.OrderedDigraph (n + 1) E)
    (F : FlowPolytope.NonnegFlow G (unitTransitNetFlow n))
    {i : Fin (n + 1)} (hi : i < Fin.last n) :
    ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e ≤ i ∧ i < G.dst e), F.edge e = 1 := by
  refine Int.ofNat.inj ?_
  have hpref := G.sum_prefix_intNetFlow (fun e ↦ (F.edge e : ℤ)) i
  rw [Finset.sum_congr rfl (fun j _ ↦ F.balance j), prefix_sum_unitTransitNetFlow,
    ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hpref
  simpa using hpref.symm

/-- Every edge of a nonnegative flow realizing `unitTransitNetFlow n` carries at most `1`. -/
theorem nonnegFlow_unitTransit_edge_le_one {n : ℕ} {E : Type*} [Fintype E]
    (G : FlowPolytope.OrderedDigraph (n + 1) E)
    (F : FlowPolytope.NonnegFlow G (unitTransitNetFlow n)) (e : E) : F.edge e ≤ 1 := by
  have hcut := nonnegFlow_unitTransit_cut_sum_eq_one G F
    (lt_of_lt_of_le (G.src_lt_dst e) (Fin.le_last (G.dst e)))
  have hle : F.edge e ≤ ∑ e' ∈ Finset.univ.filter (fun e' ↦ G.src e' ≤ G.src e ∧
      G.src e < G.dst e'), F.edge e' := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, G.src_lt_dst e⟩)
  omega

/-- Every edge of a nonnegative flow realizing `unitTransitNetFlow n` carries `0` or `1`. -/
theorem nonnegFlow_unitTransit_edge_eq_zero_or_one {n : ℕ} {E : Type*} [Fintype E]
    (G : FlowPolytope.OrderedDigraph (n + 1) E)
    (F : FlowPolytope.NonnegFlow G (unitTransitNetFlow n)) (e : E) :
    F.edge e = 0 ∨ F.edge e = 1 := by
  have := nonnegFlow_unitTransit_edge_le_one G F e; omega

end UnitTransitNetFlow

/-! ### 2. Board Tilings, Unit Path Flows, `PosFlow` Shift, and Tile-Merge Compatibility -/

section BoardTilingFlowEquiv

private def edgeInterval {n : ℕ} (e : FlowPolytope.OrderedEdge (n + 1)) : Finset ℕ :=
  Finset.Icc (e.1.1.val + 1) e.1.2.val

private lemma edgeInterval_nonempty {n : ℕ} (e : FlowPolytope.OrderedEdge (n + 1)) :
    (edgeInterval e).Nonempty := Finset.nonempty_Icc.mpr (by have := e.2; omega)

private lemma edgeInterval_subset_Icc {n : ℕ} (e : FlowPolytope.OrderedEdge (n + 1)) :
    edgeInterval e ⊆ Finset.Icc 1 n := fun _ hx ↦ by
  simp only [edgeInterval, Finset.mem_Icc] at hx ⊢
  have : e.1.2.val ≤ n := Nat.lt_succ_iff.mp e.1.2.isLt; omega

private lemma edgeInterval_isContiguousInterval {n : ℕ} (e : FlowPolytope.OrderedEdge (n + 1)) :
    Finpartition.IsContiguousInterval (edgeInterval e) :=
  Finpartition.isContiguousInterval_Icc (by omega) e.2

private lemma edgeInterval_inj {n : ℕ} : Function.Injective (edgeInterval (n := n)) := by
  intro e₁ e₂ heq
  have hb {a b : FlowPolytope.OrderedEdge (n + 1)} (h : edgeInterval a = edgeInterval b) :
      b.1.1.val ≤ a.1.1.val ∧ a.1.2.val ≤ b.1.2.val := by
    have := Finset.mem_Icc.mp (h ▸ (show a.1.1.val + 1 ∈ edgeInterval a from
      Finset.mem_Icc.mpr ⟨le_rfl, by have := a.2; omega⟩))
    have := Finset.mem_Icc.mp (h ▸ (show a.1.2.val ∈ edgeInterval a from
      Finset.mem_Icc.mpr ⟨by have := a.2; omega, le_rfl⟩))
    omega
  have h1 := hb heq; have h2 := hb heq.symm
  exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma mem_edgeInterval_iff_cut {n : ℕ} (e : FlowPolytope.OrderedEdge (n + 1))
    {x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    x ∈ edgeInterval e ↔
      e.1.1 ≤ (⟨x - 1, by omega⟩ : Fin (n + 1)) ∧ (⟨x - 1, by omega⟩ : Fin (n + 1)) < e.1.2 := by
  simp only [edgeInterval, Finset.mem_Icc, Fin.le_def, Fin.lt_def]; omega

private lemma exists_edge_eq_of_isContiguousInterval {n : ℕ} {I : Finset ℕ}
    (hsub : I ⊆ Finset.Icc 1 n) (hI : Finpartition.IsContiguousInterval I) :
    ∃ e : FlowPolytope.OrderedEdge (n + 1), edgeInterval e = I := by
  rcases Finpartition.isContiguousInterval_iff.mp hI with ⟨a, b, ha, hab, rfl⟩
  have hbn : b ≤ n := (Finset.mem_Icc.mp (hsub (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))).2
  refine ⟨⟨(⟨a - 1, by omega⟩, ⟨b, by omega⟩), by simp [Fin.lt_def]; omega⟩, ?_⟩
  simp only [edgeInterval]; congr 1; omega

private noncomputable def tileEdgeIndicator (n : ℕ) (T : Finpartition (Finset.Icc 1 n))
    (e : FlowPolytope.OrderedEdge (n + 1)) : ℕ :=
  by classical exact if edgeInterval e ∈ T.parts then 1 else 0

private lemma not_mem_parts_of_edgeInterval_ne {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    {k : ℕ} {e eB : FlowPolytope.OrderedEdge (n + 1)} (heB : edgeInterval eB = T.part k)
    (hk : k ∈ edgeInterval e) (hne : e ≠ eB) : edgeInterval e ∉ T.parts := fun hm ↦
  hne (edgeInterval_inj ((T.part_eq_of_mem hm hk).symm.trans heB.symm))

private lemma sum_tileEdgeIndicator_src {n : ℕ} (T : Finpartition (Finset.Icc 1 n))
    (hT : T.IsBoardTiling Set.univ) (i : Fin (n + 1)) :
    (∑ e ∈ Finset.univ.filter (fun e : FlowPolytope.OrderedEdge (n + 1) ↦
        (FlowPolytope.completeOrderedDigraph (n + 1)).src e = i),
        (tileEdgeIndicator n T e : ℤ)) =
      if i < Fin.last n then
        if i.val = 0 ∨ T.part i.val ≠ T.part (i.val + 1) then 1 else 0
      else 0 := by
  classical
  by_cases hi : i < Fin.last n
  · simp only [hi, ↓reduceIte]
    have himem : i.val + 1 ∈ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc, Fin.lt_def, Fin.val_last] at hi ⊢; omega
    obtain ⟨eB, heB⟩ := exists_edge_eq_of_isContiguousInterval (T.part_subset (i.val + 1))
      ((Finpartition.isBoardTiling_iff.mp hT) _ (T.part_mem.mpr himem)).1
    have hmemB : i.val + 1 ∈ edgeInterval eB := heB ▸ T.mem_part_self.mpr himem
    split_ifs with hcond
    · have hsrcB : eB.1.1 = i := by
        have hle := (Finset.mem_Icc.mp hmemB).1
        rcases hcond with h0 | hne
        · exact Fin.ext (by omega)
        · by_contra hne_src
          have hlt : eB.1.1.val + 1 ≤ i.val := by
            have : eB.1.1.val ≠ i.val := fun hv ↦ hne_src (Fin.ext hv); omega
          exact hne (T.part_eq_of_mem (T.part_mem.mpr himem)
            (heB ▸ Finset.mem_Icc.mpr ⟨hlt, by have := (Finset.mem_Icc.mp hmemB).2; omega⟩))
      rw [Finset.sum_eq_single eB (fun e he hne ↦ by
        have hes := (Finset.mem_filter.mp he).2
        simp [tileEdgeIndicator, not_mem_parts_of_edgeInterval_ne heB
          (by simp only [edgeInterval, Finset.mem_Icc]
              have := e.2; change e.1.1 = i at hes; omega) hne])
        (fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrcB⟩)).elim)]
      simp [tileEdgeIndicator, heB, T.part_mem.mpr himem]
    · push Not at hcond
      have hlt_src := (Finset.mem_Icc.mp (heB ▸ (hcond.2 ▸ T.mem_part_self.mpr (by
        simp only [Finset.mem_Icc, Fin.lt_def, Fin.val_last] at hi ⊢; omega)))).1
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hes : e.1.1 = i := (Finset.mem_filter.mp he).2
      simp [tileEdgeIndicator, show edgeInterval e ∉ T.parts from fun hmem ↦ by
        have := e.2; have := congrArg (fun x ↦ x.1.1.val) (edgeInterval_inj ((T.part_eq_of_mem hmem
          (by simp only [edgeInterval, Finset.mem_Icc, hes]; omega)).symm.trans heB.symm))
        omega]
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun e he ↦ (hi ((Finset.mem_filter.mp he).2 ▸
      lt_of_lt_of_le e.2 (Fin.le_last _))).elim

private lemma sum_tileEdgeIndicator_dst {n : ℕ} (T : Finpartition (Finset.Icc 1 n))
    (hT : T.IsBoardTiling Set.univ) (i : Fin (n + 1)) :
    (∑ e ∈ Finset.univ.filter (fun e : FlowPolytope.OrderedEdge (n + 1) ↦
        (FlowPolytope.completeOrderedDigraph (n + 1)).dst e = i),
        (tileEdgeIndicator n T e : ℤ)) =
      if 0 < i.val then
        if i = Fin.last n ∨ T.part i.val ≠ T.part (i.val + 1) then 1 else 0
      else 0 := by
  classical
  by_cases hi : 0 < i.val
  · simp only [hi, ↓reduceIte]
    have himem : i.val ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi, Nat.lt_succ_iff.mp i.isLt⟩
    obtain ⟨eB, heB⟩ := exists_edge_eq_of_isContiguousInterval (T.part_subset i.val)
      ((Finpartition.isBoardTiling_iff.mp hT) _ (T.part_mem.mpr himem)).1
    have hmemB : i.val ∈ edgeInterval eB := heB ▸ T.mem_part_self.mpr himem
    split_ifs with hcond
    · have hdstB : eB.1.2 = i := by
        have hle := (Finset.mem_Icc.mp hmemB).2
        rcases hcond with rfl | hne
        · exact Fin.ext (le_antisymm (Nat.lt_succ_iff.mp eB.1.2.isLt) hle)
        · by_contra hne_dst
          have hlt : i.val + 1 ≤ eB.1.2.val := by
            have : eB.1.2.val ≠ i.val := fun hv ↦ hne_dst (Fin.ext hv); omega
          exact hne (T.part_eq_of_mem (T.part_mem.mpr himem)
            (heB ▸ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hmemB).1; omega, hlt⟩)).symm
      rw [Finset.sum_eq_single eB (fun e he hne ↦ by
        have hed := (Finset.mem_filter.mp he).2
        simp [tileEdgeIndicator, not_mem_parts_of_edgeInterval_ne heB
          (by simp only [edgeInterval, Finset.mem_Icc]
              have := e.2; change e.1.2 = i at hed; omega) hne])
        (fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdstB⟩)).elim)]
      simp [tileEdgeIndicator, heB, T.part_mem.mpr himem]
    · push Not at hcond
      have hlt_n : i.val < n :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun hv ↦ hcond.1 (Fin.ext hv)
      have hle_dst := (Finset.mem_Icc.mp (heB ▸ (hcond.2 ▸ T.mem_part_self.mpr
        (Finset.mem_Icc.mpr ⟨by omega, hlt_n⟩)))).2
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hed : e.1.2 = i := (Finset.mem_filter.mp he).2
      simp [tileEdgeIndicator, show edgeInterval e ∉ T.parts from fun hmem ↦ by
        have := e.2; have := congrArg (fun x ↦ x.1.2.val) (edgeInterval_inj ((T.part_eq_of_mem hmem
          (by simp only [edgeInterval, Finset.mem_Icc, hed]; omega)).symm.trans heB.symm))
        omega]
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun e he ↦ by
      have hed : e.1.2 = i := (Finset.mem_filter.mp he).2
      exact absurd (lt_of_le_of_lt (Nat.zero_le e.1.1.val) (Fin.lt_def.mp (hed ▸ e.2))) hi

private lemma tileEdgeIndicator_balance {n : ℕ} (T : Finpartition (Finset.Icc 1 n))
    (hT : T.IsBoardTiling Set.univ) (i : Fin (n + 1)) :
    (FlowPolytope.completeOrderedDigraph (n + 1)).intNetFlow
        (fun e ↦ (tileEdgeIndicator n T e : ℤ)) i = unitTransitNetFlow n i := by
  rw [FlowPolytope.OrderedDigraph.intNetFlow_def,
    sum_tileEdgeIndicator_src T hT i, sum_tileEdgeIndicator_dst T hT i]
  by_cases hn : n = 0
  · subst hn; fin_cases i; simp [Fin.last]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    by_cases hi0 : i = 0
    · subst hi0; simp [show (0 : Fin (n + 1)) < Fin.last n from by
          simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega,
        unitTransitNetFlow_apply_zero hn1]
    · by_cases hil : i = Fin.last n
      · subst hil; simp [hn, unitTransitNetFlow_apply_last hn1]
      · simp only [lt_of_le_of_ne (Fin.le_last i) hil, Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv),
          show i.val ≠ 0 from fun hv ↦ hi0 (Fin.ext hv), hil, false_or, ↓reduceIte,
          unitTransitNetFlow_apply_of_ne hi0 hil]
        by_cases hpart : T.part i.val = T.part (i.val + 1) <;> simp [hpart]

private noncomputable def unitPathFlowToBoardTiling (n : ℕ)
    (F : FlowPolytope.NonnegFlow (FlowPolytope.completeOrderedDigraph (n + 1))
      (unitTransitNetFlow n)) : Finpartition (Finset.Icc 1 n) where
  parts :=
    (Finset.univ.filter fun e : FlowPolytope.OrderedEdge (n + 1) ↦ F.edge e = 1).image edgeInterval
  supIndep := by
    classical
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨e₂, he₂, rfl⟩
    change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    have hsub₁ := Finset.mem_Icc.mp (edgeInterval_subset_Icc e₁ hx₁)
    let k : Fin (n + 1) := ⟨x - 1, by omega⟩
    let s := Finset.univ.filter fun e : FlowPolytope.OrderedEdge (n + 1) ↦ e.1.1 ≤ k ∧ k < e.1.2
    have hle : F.edge e₁ + F.edge e₂ ≤ ∑ e ∈ s, F.edge e := by
      rw [← Finset.add_sum_erase s F.edge (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_edgeInterval_iff_cut e₁ hsub₁.1 hsub₁.2).mp hx₁⟩)]
      exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨fun h ↦ hAB (congrArg edgeInterval h.symm), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_edgeInterval_iff_cut e₂ hsub₁.1 hsub₁.2).mp hx₂⟩⟩)) _
    have hsum := nonnegFlow_unitTransit_cut_sum_eq_one
      (FlowPolytope.completeOrderedDigraph (n + 1)) F
      (show k < Fin.last n by simp only [Fin.lt_def, Fin.val_last, k]; omega)
    have hf₁ := (Finset.mem_filter.mp he₁).2; have hf₂ := (Finset.mem_filter.mp he₂).2
    change ∑ e ∈ s, F.edge e = 1 at hsum; omega
  sup_parts := by
    classical
    rw [Finset.sup_eq_biUnion]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, id_eq]
    refine ⟨fun ⟨_, ⟨e, _, rfl⟩, hmem⟩ ↦ edgeInterval_subset_Icc e hmem, fun hx ↦ ?_⟩
    have hsub := Finset.mem_Icc.mp hx; let k : Fin (n + 1) := ⟨x - 1, by omega⟩
    have hsum := nonnegFlow_unitTransit_cut_sum_eq_one
      (FlowPolytope.completeOrderedDigraph (n + 1)) F
      (show k < Fin.last n by simp only [Fin.lt_def, Fin.val_last, k]; omega)
    obtain ⟨e, he, _⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ e ∈ Finset.univ.filter
      (fun e : FlowPolytope.OrderedEdge (n + 1) ↦ e.1.1 ≤ k ∧ k < e.1.2), F.edge e from
      hsum.symm ▸ Nat.one_pos)
    have hle := nonnegFlow_unitTransit_edge_le_one (FlowPolytope.completeOrderedDigraph (n + 1)) F e
    exact ⟨edgeInterval e, ⟨e, by omega, rfl⟩,
      (mem_edgeInterval_iff_cut e hsub.1 hsub.2).mpr (Finset.mem_filter.mp he).2⟩
  bot_notMem := fun hbot ↦ let ⟨e, _, he⟩ := Finset.mem_image.mp hbot
    (edgeInterval_nonempty e).ne_empty (Finset.bot_eq_empty ▸ he)

/-- Canonical bijection between `Set.univ`-board tilings of `[n]` and nonnegative unit transit
flows on `completeOrderedDigraph (n + 1)`. -/
noncomputable def boardTilingEquivUnitPathFlow (n : ℕ) :
    {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Set.univ} ≃
      FlowPolytope.NonnegFlow (FlowPolytope.completeOrderedDigraph (n + 1))
        (unitTransitNetFlow n) where
  toFun T := ⟨tileEdgeIndicator n T.1, tileEdgeIndicator_balance T.1 T.2⟩
  invFun F := ⟨unitPathFlowToBoardTiling n F, Finpartition.isBoardTiling_iff.mpr fun I hI ↦
    let ⟨e, _, he⟩ := Finset.mem_image.mp hI
    he ▸ ⟨edgeInterval_isContiguousInterval e, trivial⟩⟩
  left_inv T := Subtype.ext <| Finpartition.ext <| by
    ext I; change I ∈ (unitPathFlowToBoardTiling n _).parts ↔ I ∈ T.1.parts
    simp only [unitPathFlowToBoardTiling, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨e, he, hI⟩ ↦ hI ▸ by_contra fun hmem ↦ by
        simp only [tileEdgeIndicator] at he; classical simp [hmem] at he,
      fun hI ↦ ?_⟩
    obtain ⟨e, he⟩ := exists_edge_eq_of_isContiguousInterval (T.1.subset hI)
      (Finpartition.isBoardTiling_iff.mp T.2 I hI).1
    refine ⟨e, ?_, he⟩; simp only [tileEdgeIndicator]; classical simp [he, hI]
  right_inv F := by
    classical
    ext e; change tileEdgeIndicator n (unitPathFlowToBoardTiling n F) e = F.edge e
    simp only [tileEdgeIndicator]
    have h01 := nonnegFlow_unitTransit_edge_eq_zero_or_one
      (FlowPolytope.completeOrderedDigraph (n + 1)) F e
    split_ifs with h
    · simp only [unitPathFlowToBoardTiling, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at h
      rcases h with ⟨e', he', heq⟩; rw [← edgeInterval_inj heq, he']
    · exact h01.elim Eq.symm fun h1 ↦ absurd (Finset.mem_image.mpr
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩) h

/-- Edge-flow formula for `boardTilingEquivUnitPathFlow n T`. -/
@[simp, grind =]
theorem boardTilingEquivUnitPathFlow_apply_edge (n : ℕ)
    (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Set.univ})
    (e : FlowPolytope.OrderedEdge (n + 1)) :
    (boardTilingEquivUnitPathFlow n T).edge e =
      by classical exact if Finset.Icc (e.1.1.val + 1) e.1.2.val ∈ T.1.parts then 1 else 0 := by
  classical rfl

/-- Partition blocks of `(boardTilingEquivUnitPathFlow n).symm F`. -/
@[simp, grind =]
theorem boardTilingEquivUnitPathFlow_symm_apply_parts (n : ℕ)
    (F : FlowPolytope.NonnegFlow (FlowPolytope.completeOrderedDigraph (n + 1))
      (unitTransitNetFlow n)) :
    ((boardTilingEquivUnitPathFlow n).symm F).1.parts =
      (Finset.univ.filter fun e : FlowPolytope.OrderedEdge (n + 1) ↦ F.edge e = 1).image
        fun e ↦ Finset.Icc (e.1.1.val + 1) e.1.2.val := by
  change (unitPathFlowToBoardTiling n F).parts = _
  unfold unitPathFlowToBoardTiling edgeInterval; rfl

/-- The number of tiles in `T` equals the total edge flow of its corresponding unit path
flow. -/
theorem boardTilingEquivUnitPathFlow_card_parts_eq_sum (n : ℕ)
    (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Set.univ}) :
    #T.1.parts =
      ∑ e : FlowPolytope.OrderedEdge (n + 1),
        (boardTilingEquivUnitPathFlow n T).edge e := by
  classical
  simp only [boardTilingEquivUnitPathFlow_apply_edge, Finset.sum_boole, Nat.cast_id]
  have hT := Finpartition.isBoardTiling_iff.mp T.2
  let ex (I : Finset ℕ) (hI : I ∈ T.1.parts) :=
    exists_edge_eq_of_isContiguousInterval (T.1.subset hI) (hT I hI).1
  refine Finset.card_bij (fun I hI ↦ (ex I hI).choose)
    (fun I hI ↦ by
      have hs : Finset.Icc _ _ = I := (ex I hI).choose_spec
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs]; exact hI)
    (fun I₁ hI₁ I₂ hI₂ heq ↦ by rw [← (ex I₁ hI₁).choose_spec, ← (ex I₂ hI₂).choose_spec, heq])
    fun e he ↦ ⟨Finset.Icc (e.1.1.val + 1) e.1.2.val, (Finset.mem_filter.mp he).2,
      edgeInterval_inj (ex _ (Finset.mem_filter.mp he).2).choose_spec⟩

private lemma sum_filter_ite_subtype {E : Type*} [Fintype E] (p q : E → Prop)
    [DecidablePred p] [DecidablePred q] (w : E → ℤ) :
    (∑ e ∈ Finset.univ.filter q, if p e then w e else 0) =
      ∑ e ∈ Finset.univ.filter (fun e : {e : E // p e} ↦ q e.1), w e.1 := by
  rw [← Finset.sum_filter_of_ne (p := p) (fun e _ hp ↦ by by_contra h; simp [h] at hp)]
  exact Finset.sum_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).2⟩)
    (fun _ he ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun e he ↦ ⟨e.1, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, e.2⟩, rfl⟩)
    (fun _ he ↦ ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_filter.mp he).2 hn)

private lemma intNetFlow_restrict_extend_zero {n : ℕ}
    (p : FlowPolytope.OrderedEdge (n + 1) → Prop) [DecidablePred p]
    (w : FlowPolytope.OrderedEdge (n + 1) → ℤ) (i : Fin (n + 1)) :
    (FlowPolytope.completeOrderedDigraph (n + 1)).intNetFlow (fun e ↦ if p e then w e else 0) i =
      ((FlowPolytope.completeOrderedDigraph (n + 1)).restrict p).intNetFlow (fun e ↦ w e.1) i := by
  rw [FlowPolytope.OrderedDigraph.intNetFlow_def, FlowPolytope.OrderedDigraph.intNetFlow_def,
    sum_filter_ite_subtype p _ w, sum_filter_ite_subtype p _ w]; rfl

private lemma tileEdgeIndicator_eq_zero_of_not_mem_Λ {Λ : Set ℕ} {n : ℕ}
    {T : Finpartition (Finset.Icc 1 n)} (hT : T.IsBoardTiling Λ)
    {e : FlowPolytope.OrderedEdge (n + 1)} (hne : ¬ ((e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ)) :
    (boardTilingEquivUnitPathFlow n ⟨T, hT.mono (Set.subset_univ _)⟩).edge e = 0 := by
  classical
  rw [boardTilingEquivUnitPathFlow_apply_edge]; split_ifs with hmem
  · exfalso; have hcard := (Finpartition.isBoardTiling_iff.mp hT _ hmem).2
    rw [Nat.card_Icc] at hcard; have := e.2
    rw [show e.1.2.val + 1 - (e.1.1.val + 1) = e.1.2.val - e.1.1.val by omega] at hcard
    exact hne hcard
  · rfl

/-- Equivalence between `Λ`-board tilings of `[n]` and nonnegative unit transit flows on the
`Λ`-restricted complete ordered graph. -/
noncomputable def boardTilingRestrictedEquivNonnegFlow (Λ : Set ℕ) [DecidablePred (· ∈ Λ)]
    (n : ℕ) :
    {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Λ} ≃
      FlowPolytope.NonnegFlow
        ((FlowPolytope.completeOrderedDigraph (n + 1)).restrict
          fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ)
        (unitTransitNetFlow n) := by
  let p : FlowPolytope.OrderedEdge (n + 1) → Prop := fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ
  let G := (FlowPolytope.completeOrderedDigraph (n + 1)).restrict p
  let toU (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Λ}) :=
    boardTilingEquivUnitPathFlow n ⟨T.1, T.2.mono (Set.subset_univ _)⟩
  let fwd (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Λ}) :
      FlowPolytope.NonnegFlow G (unitTransitNetFlow n) :=
    { edge := fun e ↦ (toU T).edge e.1
      balance := fun i ↦ by
        have hbal := (toU T).balance i
        have hfun : (fun e ↦ ((toU T).edge e : ℤ)) =
            fun e ↦ if p e then ((toU T).edge e : ℤ) else 0 := funext fun e ↦ by
          split_ifs with hp
          · rfl
          · exact congrArg Int.ofNat (tileEdgeIndicator_eq_zero_of_not_mem_Λ T.2 hp)
        change (FlowPolytope.completeOrderedDigraph (n + 1)).intNetFlow _ i = _ at hbal
        rwa [hfun, intNetFlow_restrict_extend_zero] at hbal }
  let extF (F' : FlowPolytope.NonnegFlow G (unitTransitNetFlow n)) :
      FlowPolytope.NonnegFlow (FlowPolytope.completeOrderedDigraph (n + 1))
        (unitTransitNetFlow n) :=
    { edge := fun e ↦ if h : p e then F'.edge ⟨e, h⟩ else 0
      balance := fun i ↦ by
        let w (e : FlowPolytope.OrderedEdge (n + 1)) : ℤ :=
          if h : p e then (F'.edge ⟨e, h⟩ : ℤ) else 0
        have h1 : (fun e ↦ ((if h : p e then F'.edge ⟨e, h⟩ else 0 : ℕ) : ℤ)) =
            fun e ↦ if p e then w e else 0 := funext fun e ↦ by split_ifs <;> simp [w, *]
        have h2 : (fun e : {e // p e} ↦ w e.1) = fun e ↦ (F'.edge e : ℤ) :=
          funext fun ⟨e, h⟩ ↦ by simp [w, h]
        rw [h1, intNetFlow_restrict_extend_zero p w i, h2]; exact F'.balance i }
  let bwd (F' : FlowPolytope.NonnegFlow G (unitTransitNetFlow n)) :
      {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Λ} :=
    { val := ((boardTilingEquivUnitPathFlow n).symm (extF F')).1
      property := Finpartition.isBoardTiling_iff.mpr fun I hI ↦ by
        rw [boardTilingEquivUnitPathFlow_symm_apply_parts] at hI
        rcases Finset.mem_image.mp hI with ⟨e, he, rfl⟩
        have hp : p e := by_contra fun hn ↦ by
          have := (Finset.mem_filter.mp he).2; simp [extF, hn] at this
        have := e.2; rw [Nat.card_Icc]
        exact ⟨edgeInterval_isContiguousInterval e,
          by rwa [show e.1.2.val + 1 - (e.1.1.val + 1) = e.1.2.val - e.1.1.val by omega]⟩ }
  refine ⟨fwd, bwd, fun T ↦ Subtype.ext ?_, fun F' ↦ ?_⟩
  · have hFeq : extF (fwd T) = toU T := by
      ext e; change (if _ : p e then (toU T).edge e else 0) = _
      split_ifs with hp <;> [rfl; exact (tileEdgeIndicator_eq_zero_of_not_mem_Λ T.2 hp).symm]
    change ((boardTilingEquivUnitPathFlow n).symm (extF (fwd T))).1 = T.1
    rw [hFeq]; exact congrArg Subtype.val
      ((boardTilingEquivUnitPathFlow n).symm_apply_apply _)
  · ext ⟨e, hp⟩
    have hcoe : (⟨(bwd F').1, (bwd F').2.mono (Set.subset_univ _)⟩ :
          {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Set.univ}) =
        (boardTilingEquivUnitPathFlow n).symm (extF F') := rfl
    change (boardTilingEquivUnitPathFlow n
      ⟨(bwd F').1, (bwd F').2.mono (Set.subset_univ _)⟩).edge e = F'.edge ⟨e, hp⟩
    rw [hcoe, Equiv.apply_symm_apply]; simp [extF, hp]

/-- Edge-flow formula for `boardTilingRestrictedEquivNonnegFlow`. -/
@[simp]
theorem boardTilingRestrictedEquivNonnegFlow_apply_edge (Λ : Set ℕ) [DecidablePred (· ∈ Λ)]
    (n : ℕ) (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Λ})
    (e : {e : FlowPolytope.OrderedEdge (n + 1) // (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ}) :
    (boardTilingRestrictedEquivNonnegFlow Λ n T).edge e =
      by classical exact if Finset.Icc (e.1.1.1.val + 1) e.1.1.2.val ∈ T.1.parts then 1 else 0 := by
  classical rfl

/-- Partition blocks of `(boardTilingRestrictedEquivNonnegFlow Λ n).symm F'`. -/
@[simp]
theorem boardTilingRestrictedEquivNonnegFlow_symm_apply_parts (Λ : Set ℕ) [DecidablePred (· ∈ Λ)]
    (n : ℕ) (F' : FlowPolytope.NonnegFlow
      ((FlowPolytope.completeOrderedDigraph (n + 1)).restrict
        fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ)
      (unitTransitNetFlow n)) :
    ((boardTilingRestrictedEquivNonnegFlow Λ n).symm F').1.parts =
      (Finset.univ.filter fun e : FlowPolytope.OrderedEdge (n + 1) ↦
          ∃ h : (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ, F'.edge ⟨e, h⟩ = 1).image
        fun e ↦ Finset.Icc (e.1.1.val + 1) e.1.2.val := by
  change ((boardTilingEquivUnitPathFlow n).symm _).1.parts = _
  rw [boardTilingEquivUnitPathFlow_symm_apply_parts]; congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hp : (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ
  · exact ⟨fun h ↦ ⟨hp, by simpa [hp] using h⟩, fun ⟨_, h1⟩ ↦ by simpa [hp] using h1⟩
  · simp [hp]

/-- The number of `Λ`-board tilings of `[n]` equals the unweighted `NonnegFlow` count
`weightedFlowSum ... 1 (unitTransitNetFlow n)`. -/
theorem card_boardTilings_eq_weightedFlowSum_one (Λ : Set ℕ) [DecidablePred (· ∈ Λ)] (n : ℕ) :
    (#(Finpartition.boardTilings Λ n) : ℚ) =
      FlowPolytope.weightedFlowSum
        ((FlowPolytope.completeOrderedDigraph (n + 1)).restrict
          fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ)
        1 (unitTransitNetFlow n) := by
  rw [FlowPolytope.weightedFlowSum_def]
  simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Fintype.card_congr (boardTilingRestrictedEquivNonnegFlow Λ n), Fintype.card_subtype]
  congr 1; exact Finset.card_bij (fun T _ ↦ T) (fun T hT ↦ by simpa using hT)
    (fun _ _ _ _ h ↦ h) (fun T hT ↦ ⟨T, by simpa using hT, rfl⟩)

/-- The `{1, 2}`-board tiling count equals `weightedFlowSum ... 1 (unitTransitNetFlow n)`. -/
theorem boardTilingCount_one_two_eq_weightedFlowSum (n : ℕ) :
    (#(Finpartition.boardTilings ({1, 2} : Set ℕ) n) : ℚ) =
      FlowPolytope.weightedFlowSum
        ((FlowPolytope.completeOrderedDigraph (n + 1)).restrict
          fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ ({1, 2} : Set ℕ))
        1 (unitTransitNetFlow n) :=
  card_boardTilings_eq_weightedFlowSum_one ({1, 2} : Set ℕ) n

/-- The `{1, 2}`-restricted flow sum satisfies the Fibonacci recurrence. -/
theorem weightedFlowSum_one_two_recurrence (k : ℕ) :
    FlowPolytope.weightedFlowSum
        ((FlowPolytope.completeOrderedDigraph (k + 3)).restrict
          fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ ({1, 2} : Set ℕ))
        1 (unitTransitNetFlow (k + 2)) =
      FlowPolytope.weightedFlowSum
          ((FlowPolytope.completeOrderedDigraph (k + 2)).restrict
            fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ ({1, 2} : Set ℕ))
          1 (unitTransitNetFlow (k + 1)) +
        FlowPolytope.weightedFlowSum
          ((FlowPolytope.completeOrderedDigraph (k + 1)).restrict
            fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ ({1, 2} : Set ℕ))
          1 (unitTransitNetFlow k) := by
  simp only [← boardTilingCount_one_two_eq_weightedFlowSum, Finpartition.card_boardTilings_one_two]
  rw [show k + 2 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two]; push_cast; ring

/-- `PosFlow`-shift compatibility: `Λ`-board tilings of `[n]` are in bijection with strictly
positive integer flows at shifted net flow `unitTransitNetFlow n + G.netDegree`. -/
noncomputable def boardTilingEquivPosFlow (Λ : Set ℕ) [DecidablePred (· ∈ Λ)] (n : ℕ) :
    {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Λ} ≃
      FlowPolytope.PosFlow
        ((FlowPolytope.completeOrderedDigraph (n + 1)).restrict
          fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ)
        (unitTransitNetFlow n +
          ((FlowPolytope.completeOrderedDigraph (n + 1)).restrict
            fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ).netDegree) :=
  (boardTilingRestrictedEquivNonnegFlow Λ n).trans
    ((Equiv.cast (congrArg (FlowPolytope.NonnegFlow _) (add_sub_cancel_right _ _).symm)).trans
      (FlowPolytope.posFlowEquivNonnegFlow _ _).symm)

/-- Under the `PosFlow` shift, `weightedPosFlowSum` equals the `Λ`-board tiling count. -/
theorem weightedPosFlowSum_boardTilings_eq_card (Λ : Set ℕ) [DecidablePred (· ∈ Λ)] (n : ℕ) :
    FlowPolytope.weightedPosFlowSum
        ((FlowPolytope.completeOrderedDigraph (n + 1)).restrict
          fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ)
        1
        (unitTransitNetFlow n +
          ((FlowPolytope.completeOrderedDigraph (n + 1)).restrict
            fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ).netDegree) =
      (#(Finpartition.boardTilings Λ n) : ℚ) := by
  let G := (FlowPolytope.completeOrderedDigraph (n + 1)).restrict
    fun e ↦ (e.1.2 : ℕ) - (e.1.1 : ℕ) ∈ Λ
  change FlowPolytope.weightedPosFlowSum G 1 (unitTransitNetFlow n + G.netDegree) = _
  rw [FlowPolytope.weightedPosFlowSum_eq_weightedFlowSum, add_sub_cancel_right, map_one,
    ← card_boardTilings_eq_weightedFlowSum_one Λ n]

/-- Merge two adjacent contiguous tiles corresponding to edges `e₁ : i → j` and `e₂ : j → k`
(`e₁.1.2 = e₂.1.1`) in a board tiling `T` into the single tile corresponding to `i → k`. -/
noncomputable def mergeAdjacentTiles {n : ℕ}
    (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Set.univ})
    (e₁ e₂ : FlowPolytope.OrderedEdge (n + 1)) (h : e₁.1.2 = e₂.1.1)
    (he₁ : Finset.Icc (e₁.1.1.val + 1) e₁.1.2.val ∈ T.1.parts)
    (he₂ : Finset.Icc (e₂.1.1.val + 1) e₂.1.2.val ∈ T.1.parts) :
    {T' : Finpartition (Finset.Icc 1 n) // T'.IsBoardTiling Set.univ} := by
  classical
  let e₃ := FlowPolytope.shortcutEdge e₁ e₂ h
  let I₁ := edgeInterval e₁; let I₂ := edgeInterval e₂; let I₃ := edgeInterval e₃
  have hne₁₂ : I₁ ≠ I₂ := fun heq ↦
    (FlowPolytope.completeOrderedDigraph (n + 1)).ne_of_dst_eq_src h (edgeInterval_inj heq)
  have hUnion : I₁ ⊔ I₂ = I₃ := by
    ext x; simp only [I₁, I₂, I₃, e₃, edgeInterval, FlowPolytope.shortcutEdge_fst,
      FlowPolytope.shortcutEdge_snd, Finset.mem_union, Finset.mem_Icc]
    have := congrArg Fin.val h; have := e₁.2; have := e₂.2; omega
  let rest := (T.1.parts.erase I₁).erase I₂
  refine ⟨{
    parts := insert I₃ rest
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
      have hdisj {X : Finset ℕ} (hX : X ∈ rest) : Disjoint X I₁ ∧ Disjoint X I₂ :=
        ⟨T.1.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX))
          he₁ (fun e ↦ Finset.notMem_erase I₁ _ (e ▸ Finset.mem_of_mem_erase hX)),
         T.1.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX))
          he₂ (fun e ↦ Finset.notMem_erase I₂ _ (e ▸ hX))⟩
      rcases Finset.mem_insert.mp hA with rfl | hAr <;>
        rcases Finset.mem_insert.mp hB with rfl | hBr
      · exact (hAB rfl).elim
      · rw [← hUnion]; exact disjoint_sup_left.mpr ⟨(hdisj hBr).1.symm, (hdisj hBr).2.symm⟩
      · rw [← hUnion]; exact disjoint_sup_right.mpr (hdisj hAr)
      · exact T.1.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hAr))
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hBr)) hAB
    sup_parts := by
      have he₁' : I₁ ∈ T.1.parts := he₁
      have he₂' : I₂ ∈ T.1.parts.erase I₁ := Finset.mem_erase.mpr ⟨hne₁₂.symm, he₂⟩
      rw [Finset.sup_insert, ← hUnion]; change (I₁ ⊔ I₂) ⊔ rest.sup id = Finset.Icc 1 n
      rw [sup_assoc]; change id I₁ ⊔ (id I₂ ⊔ rest.sup id) = Finset.Icc 1 n
      rw [← Finset.sup_insert (s := rest) (f := id) (b := I₂), Finset.insert_erase he₂',
        ← Finset.sup_insert (f := id) (b := I₁), Finset.insert_erase he₁', T.1.sup_parts]
    bot_notMem := fun hbot ↦ (Finset.mem_insert.mp hbot).elim
      (fun heq ↦ (edgeInterval_nonempty e₃).ne_empty (Finset.bot_eq_empty ▸ heq.symm))
      fun hmem ↦ T.1.bot_notMem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)) },
    Finpartition.isBoardTiling_iff.mpr fun I hI ↦ (Finset.mem_insert.mp hI).elim
      (fun h ↦ h ▸ ⟨edgeInterval_isContiguousInterval e₃, trivial⟩)
      fun h ↦ Finpartition.isBoardTiling_iff.mp T.2 I
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩

/-- Blocks of `mergeAdjacentTiles` replace `I(e₁)` and `I(e₂)` by the merged interval
`Finset.Icc (e₁.1.1.val + 1) e₂.1.2.val`. -/
theorem mergeAdjacentTiles_parts {n : ℕ}
    (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Set.univ})
    (e₁ e₂ : FlowPolytope.OrderedEdge (n + 1)) (h : e₁.1.2 = e₂.1.1)
    (he₁ : Finset.Icc (e₁.1.1.val + 1) e₁.1.2.val ∈ T.1.parts)
    (he₂ : Finset.Icc (e₂.1.1.val + 1) e₂.1.2.val ∈ T.1.parts) :
    (mergeAdjacentTiles T e₁ e₂ h he₁ he₂).1.parts =
      insert (Finset.Icc (e₁.1.1.val + 1) e₂.1.2.val)
        ((T.1.parts.erase (Finset.Icc (e₁.1.1.val + 1) e₁.1.2.val)).erase
          (Finset.Icc (e₂.1.1.val + 1) e₂.1.2.val)) := by rfl

/-- `Reduction` tile-merge compatibility: merging two adjacent tiles `e₁ : i → j` and
`e₂ : j → k` clears edges `e₁` and `e₂`, activates the shortcut edge `i → k`, and leaves all
other edges of the corresponding unit path flow unchanged. -/
theorem mergeAdjacentTiles_flow_compatible {n : ℕ}
    (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Set.univ})
    (e₁ e₂ : FlowPolytope.OrderedEdge (n + 1)) (h : e₁.1.2 = e₂.1.1)
    (he₁ : Finset.Icc (e₁.1.1.val + 1) e₁.1.2.val ∈ T.1.parts)
    (he₂ : Finset.Icc (e₂.1.1.val + 1) e₂.1.2.val ∈ T.1.parts) :
    let e₃ : FlowPolytope.OrderedEdge (n + 1) :=
      ⟨(e₁.1.1, e₂.1.2), lt_trans e₁.2 (h ▸ e₂.2)⟩
    let F := boardTilingEquivUnitPathFlow n T
    let F' := boardTilingEquivUnitPathFlow n (mergeAdjacentTiles T e₁ e₂ h he₁ he₂)
    F.edge e₁ = 1 ∧ F.edge e₂ = 1 ∧ F.edge e₃ = 0 ∧
      F'.edge e₁ = 0 ∧ F'.edge e₂ = 0 ∧ F'.edge e₃ = 1 ∧
      ∀ e : FlowPolytope.OrderedEdge (n + 1), e ≠ e₁ → e ≠ e₂ → e ≠ e₃ →
        F'.edge e = F.edge e := by
  classical
  let e₃ := FlowPolytope.shortcutEdge e₁ e₂ h
  have he₃_eq : (⟨(e₁.1.1, e₂.1.2), lt_trans e₁.2 (h ▸ e₂.2)⟩ :
      FlowPolytope.OrderedEdge (n + 1)) = e₃ := rfl
  have hne₁₃ : e₁ ≠ e₃ := fun heq ↦ by
    have := congrArg (fun x : FlowPolytope.OrderedEdge (n + 1) ↦ x.1.2.val) heq
    have := congrArg Fin.val h; have := e₂.2
    simp only [e₃, FlowPolytope.shortcutEdge_snd] at *; omega
  have hne₂₃ : e₂ ≠ e₃ := fun heq ↦ by
    have := congrArg (fun x : FlowPolytope.OrderedEdge (n + 1) ↦ x.1.1.val) heq
    have := congrArg Fin.val h; have := e₁.2
    simp only [e₃, FlowPolytope.shortcutEdge_fst] at *; omega
  have hI₃_not : edgeInterval e₃ ∉ T.1.parts := fun hmem ↦ by
    have hdisj : Disjoint (edgeInterval e₃) (edgeInterval e₁) :=
      T.1.supIndep.pairwiseDisjoint hmem he₁ fun heq ↦ hne₁₃.symm (edgeInterval_inj heq)
    have hx : e₁.1.1.val + 1 ∈ edgeInterval e₁ := by
      simp only [edgeInterval, Finset.mem_Icc]; have := e₁.2; omega
    have hx₃ : e₁.1.1.val + 1 ∈ edgeInterval e₃ := by
      simp only [edgeInterval, Finset.mem_Icc, e₃, FlowPolytope.shortcutEdge_fst,
        FlowPolytope.shortcutEdge_snd]; have := lt_trans e₁.2 (h ▸ e₂.2); omega
    exact Finset.disjoint_left.mp hdisj hx₃ hx
  have hI₁_not' : edgeInterval e₁ ∉ (mergeAdjacentTiles T e₁ e₂ h he₁ he₂).1.parts := by
    rw [mergeAdjacentTiles_parts]; simp only [Finset.mem_insert, Finset.mem_erase, ne_eq]
    rintro (heq | ⟨_, hnot, _⟩); exacts [hne₁₃ (edgeInterval_inj heq), hnot rfl]
  have hI₂_not' : edgeInterval e₂ ∉ (mergeAdjacentTiles T e₁ e₂ h he₁ he₂).1.parts := by
    rw [mergeAdjacentTiles_parts]; simp only [Finset.mem_insert, Finset.mem_erase, ne_eq]
    rintro (heq | ⟨hnot, _⟩); exacts [hne₂₃ (edgeInterval_inj heq), hnot rfl]
  have hI₃_mem' : edgeInterval e₃ ∈ (mergeAdjacentTiles T e₁ e₂ h he₁ he₂).1.parts := by
    rw [mergeAdjacentTiles_parts]; exact Finset.mem_insert_self _ _
  dsimp only [edgeInterval] at hI₃_not hI₁_not' hI₂_not' hI₃_mem'
  refine ⟨by simp [boardTilingEquivUnitPathFlow_apply_edge, he₁],
    by simp [boardTilingEquivUnitPathFlow_apply_edge, he₂],
    by simp [he₃_eq, boardTilingEquivUnitPathFlow_apply_edge, hI₃_not],
    by simp [boardTilingEquivUnitPathFlow_apply_edge, hI₁_not'],
    by simp [boardTilingEquivUnitPathFlow_apply_edge, hI₂_not'],
    by simp [he₃_eq, boardTilingEquivUnitPathFlow_apply_edge, hI₃_mem'],
    fun e h1 h2 h3 ↦ ?_⟩
  rw [he₃_eq] at h3
  have hI_iff : edgeInterval e ∈ (mergeAdjacentTiles T e₁ e₂ h he₁ he₂).1.parts ↔
      edgeInterval e ∈ T.1.parts := by
    rw [mergeAdjacentTiles_parts]; simp only [Finset.mem_insert, Finset.mem_erase, ne_eq]
    exact ⟨fun h' ↦ h'.elim (fun heq ↦ (h3 (edgeInterval_inj heq)).elim) fun ⟨_, _, hm⟩ ↦ hm,
      fun hm ↦ Or.inr ⟨fun heq ↦ h2 (edgeInterval_inj heq),
        fun heq ↦ h1 (edgeInterval_inj heq), hm⟩⟩
  simp only [boardTilingEquivUnitPathFlow_apply_edge]
  exact if_congr hI_iff rfl rfl

/-- Explicit unit-transit flow and `[2, 1]` board-tiling example on `completeOrderedDigraph 4`. -/
theorem completeOrderedDigraphFour_boardTiling_example :
    let G := FlowPolytope.completeOrderedDigraph 4
    FlowPolytope.weightedFlowSum G 1 (unitTransitNetFlow 3) = 4 ∧
      ∃ T : {T : Finpartition (Finset.Icc 1 3) // T.IsBoardTiling Set.univ},
        T.1 = Finpartition.boardTilingOfWord 3 [2, 1] ∧
        let F := boardTilingEquivUnitPathFlow 3 T
        (∀ e : FlowPolytope.OrderedEdge 4,
          F.edge e = if e.1 = (0, 2) ∨ e.1 = (2, 3) then 1 else 0) ∧
        #T.1.parts = 2 := by
  classical
  let G := FlowPolytope.completeOrderedDigraph 4
  have hwfs : FlowPolytope.weightedFlowSum G 1 (unitTransitNetFlow 3) = 4 := by
    rw [FlowPolytope.weightedFlowSum_def]
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Fintype.card_congr (boardTilingEquivUnitPathFlow 3),
      Fintype.card_congr (Finpartition.boardTilingsEquivWords Set.univ 3), Fintype.card_coe]
    rw [show Finpartition.boardWords Set.univ 3 = {[1, 1, 1], [1, 2], [2, 1], [3]} from by
      ext w; simp only [Finpartition.mem_boardWords, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_univ, and_true]
      refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
      rintro ⟨hsum, hpos⟩
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hsum
      · simp [hsum]
      · have := hpos a (by simp); have := hpos b (by simp)
        rcases show (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp
      · have := hpos a (by simp); have := hpos b (by simp); have := hpos c (by simp)
        rcases show a = 1 ∧ b = 1 ∧ c = 1 by omega with ⟨rfl, rfl, rfl⟩; simp
      · have := hpos a (by simp); have := hpos b (by simp)
        have := hpos c (by simp); have := hpos d (by simp); omega]
    norm_num
  have hw21 : ([2, 1] : List ℕ) ∈ Finpartition.boardWords Set.univ 3 :=
    Finpartition.mem_boardWords.mpr ⟨rfl, by simp⟩
  let T21 : {T : Finpartition (Finset.Icc 1 3) // T.IsBoardTiling Set.univ} :=
    ⟨Finpartition.boardTilingOfWord 3 [2, 1], Finpartition.isBoardTiling_boardTilingOfWord hw21⟩
  have hT21_parts : T21.1.parts = {Finset.Icc 1 2, Finset.Icc 3 3} := by
    ext I; rw [show T21.1 = Finpartition.boardTilingOfWord 3 [2, 1] from rfl,
      Finpartition.mem_parts_boardTilingOfWord_iff hw21]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h.elim (fun hI ↦ ⟨[], 2, [1], rfl, by simp [hI]⟩)
      fun hI ↦ ⟨[2], 1, [], rfl, by simp [hI]⟩⟩
    rintro ⟨u, l, v, hsplit, rfl⟩
    rcases u with _ | ⟨a, _ | ⟨b, u'⟩⟩
    · cases hsplit; left; rfl
    · cases hsplit; right; rfl
    · exfalso; have hlen := congrArg List.length hsplit; simp at hlen
  have hT21_edge : ∀ e : FlowPolytope.OrderedEdge 4,
      (boardTilingEquivUnitPathFlow 3 T21).edge e =
        if e.1 = (0, 2) ∨ e.1 = (2, 3) then 1 else 0 := fun ⟨⟨a, b⟩, hab⟩ ↦ by
    rw [boardTilingEquivUnitPathFlow_apply_edge, hT21_parts]
    simp only [show Finset.Icc (a.val + 1) b.val ∈
        ({Finset.Icc 1 2, Finset.Icc 3 3} : Finset (Finset ℕ)) ↔
          (a, b) = (0, 2) ∨ (a, b) = (2, 3) from by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide]
  exact ⟨hwfs, T21, rfl, hT21_edge, by rw [hT21_parts]; exact Finset.card_pair (by decide)⟩

end BoardTilingFlowEquiv

end PaperLib.Combinatorics.Polytope

end
