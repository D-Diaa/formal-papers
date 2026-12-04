/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.LayeredFlowDecomposition
public import PaperLib.Optimization.Robust.AssortmentOptimization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Revenue-State DAG and Path-Tuple Bridge for Nested Assortment Optimization

This module develops the recursive revenue decomposition and layered revenue-state directed acyclic
graph underlying compact linear and mixed-integer linear programming reformulations for data-driven
robust assortment optimization under ranking-based choice models when historical assortments
`(past m)_{m : Fin M}` are strictly nested (`IsNestedAssortmentFamily past`):

1. **Recursive minimum consistent revenue (`Optimization.minConsistentRevenue_nested_rec`,
   `Optimization.minConsistentRevenue_nested_rec_withTop`)**: explicit dynamic-programming recursion
   for `minConsistentRevenue r past sel (S ∩ past m)` along fresh assortment blocks
   `freshAssortmentBlock past m` and reachability avoidance
   `not_transGen_freshAssortmentBlock_of_mem_lt`.
2. **Layered revenue-state DAG (`Optimization.nestedRevenueStateVertices`,
   `Optimization.nestedRevenueStateEdges`, `Optimization.nestedRevenueBlockedVertices`,
   `Optimization.nestedRevenueStatePaths`)**: polynomial-size multi-stage state space on
   `Fin M × α × ℝ` tracking `(stage, chosen product, cumulative minimum revenue)` together with
   path flow decomposition (`Optimization.exists_nestedRevenueStatePaths_decomposition`) inherited
   from `Combinatorics.Digraph.exists_stagedPaths_decomposition`.
3. **Tuple-to-path embedding and path-to-tuple projection (`Optimization.tupleToStatePath`,
   `Optimization.statePathToTuple`)**: unblocked path embedding of consistent choice tuples
   (`tupleToStatePath_mem_nestedRevenueStatePaths`, `tupleToStatePath_notMem_blocked`) and inductive
   revenue upper bounds along unblocked paths (`minConsistentRevenue_le_statePath_stage`,
   `minConsistentRevenue_le_statePath_end`).

## Verification

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped BigOperators

namespace Optimization

open ProbabilityTheory Combinatorics.Digraph

/-! ### 1. Recursive Minimum Consistent Revenue Under Nested Assortments -/

section RecursiveRevenue

private theorem isNestedAssortmentFamily_subset_of_le {α : Type*} {M : ℕ}
    {past : Fin M → Finset α} (hnest : IsNestedAssortmentFamily past)
    {m₁ m₂ : Fin M} (hle : m₁ ≤ m₂) : past m₁ ⊆ past m₂ :=
  (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ Finset.Subset.rfl) fun h ↦ (hnest h).subset

private theorem inter_past_nonempty_of_zero {α : Type*} [DecidableEq α] {M : ℕ}
    {past : Fin M → Finset α} (hnest : IsNestedAssortmentFamily past) (hM : 0 < M)
    {S : Finset α} (hS1 : (S ∩ past ⟨0, hM⟩).Nonempty) (m : Fin M) :
    (S ∩ past m).Nonempty :=
  hS1.mono (Finset.inter_subset_inter_left
    (isNestedAssortmentFamily_subset_of_le hnest (Fin.mk_le_mk.mpr (Nat.zero_le m.val))))

private theorem finset_inf'_eq_min'_image {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (r : α → ℝ) :
    s.inf' hs r = (s.image r).min' (hs.image r) := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.le_min' (s.image r) (hs.image r) (s.inf' hs r) fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.inf'_le r hx
  · refine Finset.le_inf' hs _ fun x hx ↦ ?_
    exact Finset.min'_le (s.image r) (r x) (Finset.mem_image_of_mem r hx)

variable {α : Type*} [Fintype α] [LinearOrder α] {M : ℕ}

/-- In a nested assortment family, if a consistent choice tuple avoids `S` at stage `m`
(`sel m ∉ S`), then no alternative `i ∈ freshAssortmentBlock past m` can reach `sel m'` in
`choiceDominanceDigraph past sel` for any earlier stage `m' < m` with `sel m' ∈ S`. -/
theorem not_transGen_freshAssortmentBlock_of_mem_lt {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) {sel : Fin M → α}
    (hsel : sel ∈ consistentChoiceTuples past) {S : Finset α} {m m' : Fin M}
    (hnot : sel m ∉ S) (hm' : m' < m) (hsm' : sel m' ∈ S) {i : α}
    (hi : i ∈ freshAssortmentBlock past m) :
    ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj i (sel m') := by
  obtain ⟨hmem, hne_tr⟩ := mem_consistentChoiceTuples.mp hsel
  have hacyc : (choiceDominanceDigraph past sel).IsAcyclic :=
    isAcyclic_choiceDominanceDigraph_of_nonempty_tupleRankings hne_tr
  have hreach_ge : ∀ {m'' : Fin M}, m ≤ m'' →
      Relation.TransGen (choiceDominanceDigraph past sel).Adj (sel m') (sel m'') := by
    intro m'' hm''
    have hm'_le_m : m' ≤ m := le_of_lt hm'
    have hsm'_past_m : sel m' ∈ S ∩ past m :=
      Finset.mem_inter.mpr ⟨hsm', isNestedAssortmentFamily_subset_of_le hnest hm'_le_m (hmem m')⟩
    have hnot_m'' : sel m'' ∉ S ∩ past m :=
      notMem_of_notMem_of_mem_consistentChoiceTuples hnest hsel hnot hm''
    have hne : sel m' ≠ sel m'' := fun heq ↦ hnot_m'' (heq ▸ hsm'_past_m)
    have hsm'_past_m'' : sel m' ∈ past m'' :=
      isNestedAssortmentFamily_subset_of_le hnest (le_trans hm'_le_m hm'') (hmem m')
    exact Relation.TransGen.single ⟨m'', hsm'_past_m'', hne, rfl⟩
  intro htr
  obtain ⟨z, hadj, hrefl⟩ := Relation.TransGen.head'_iff.mp htr
  obtain ⟨m'', him'', _, rfl⟩ := hadj
  have hge : m ≤ m'' := not_lt.mp fun hlt ↦
    (mem_freshAssortmentBlock past m i).mp hi |>.2 m'' hlt him''
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrefl with heq | htr'
  · exact hacyc (sel m') (heq ▸ hreach_ge hge)
  · exact hacyc (sel m') ((hreach_ge hge).trans htr')

/-- When `sel m ∈ S`, the minimum consistent revenue on `S ∩ past m` collapses to `r (sel m)`. -/
theorem minConsistentRevenue_eq_of_mem_assortment (r : α → ℝ) {past : Fin M → Finset α}
    {sel : Fin M → α} (hsel : sel ∈ consistentChoiceTuples past) {S : Finset α} {m : Fin M}
    (hsm : sel m ∈ S) :
    minConsistentRevenue r past sel (S ∩ past m) = r (sel m) := by
  obtain ⟨hmem, hne_tr⟩ := mem_consistentChoiceTuples.mp hsel
  have hsm_inter : sel m ∈ S ∩ past m := Finset.mem_inter.mpr ⟨hsm, hmem m⟩
  have hS_ne : (S ∩ past m).Nonempty := ⟨sel m, hsm_inter⟩
  rw [minConsistentRevenue_eq_inf'_nonReachableSet r hne_tr hS_ne]
  have hset : (S ∩ past m) ∩ nonReachableSet past sel (S ∩ past m) = {sel m} := by
    ext j
    simp only [Finset.mem_inter, mem_nonReachableSet, Finset.mem_singleton]
    refine ⟨fun ⟨hj, hnr⟩ ↦ ?_, ?_⟩
    · by_contra hne
      exact hnr m ⟨hsm, hmem m⟩ (Relation.TransGen.single ⟨m, hj.2, hne, rfl⟩)
    · rintro rfl
      refine ⟨⟨hsm, hmem m⟩, fun k hk htr ↦ ?_⟩
      obtain ⟨σ, hσ⟩ := hne_tr
      have hlt : σ (sel k) < σ (sel m) :=
        lt_of_transGen_choiceDominanceDigraph_of_mem_tupleRankings hσ htr
      have hle : σ (sel m) ≤ σ (sel k) :=
        (mem_topChoiceFinset.mp (mem_tupleRankings.mp hσ m)).2 (sel k) hk.2
      exact not_lt_of_ge hle hlt
  have hne' := inter_nonReachableSet_nonempty hne_tr hS_ne
  have heq_inf : ((S ∩ past m) ∩ nonReachableSet past sel (S ∩ past m)).inf' hne' r =
      ({sel m} : Finset α).inf' (Finset.singleton_nonempty _) r := by
    congr 1
  rw [heq_inf, Finset.inf'_singleton]

/-- Base-case recursion at stage `0`: when `sel 0 ∉ S`,
`minConsistentRevenue r past sel (S ∩ past 0)` is the minimum of `r` over
`freshAssortmentBlock past 0 ∩ S`. -/
theorem minConsistentRevenue_nested_rec_zero (r : α → ℝ) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) (hM : 0 < M) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, hM⟩).Nonempty) {sel : Fin M → α}
    (hsel : sel ∈ consistentChoiceTuples past) (hnot : sel ⟨0, hM⟩ ∉ S) :
    minConsistentRevenue r past sel (S ∩ past ⟨0, hM⟩) =
      ((freshAssortmentBlock past ⟨0, hM⟩ ∩ S).image r).min'
        ((by rwa [freshAssortmentBlock_zero past hM, Finset.inter_comm] :
          (freshAssortmentBlock past ⟨0, hM⟩ ∩ S).Nonempty).image r) := by
  obtain ⟨_, hne_tr⟩ := mem_consistentChoiceTuples.mp hsel
  rw [minConsistentRevenue_eq_inf'_nonReachableSet r hne_tr hS1]
  have hset : (S ∩ past ⟨0, hM⟩) ∩ nonReachableSet past sel (S ∩ past ⟨0, hM⟩) =
      freshAssortmentBlock past ⟨0, hM⟩ ∩ S := by
    rw [freshAssortmentBlock_zero past hM, Finset.inter_comm (past ⟨0, hM⟩) S]
    refine Finset.inter_eq_left.mpr fun i _ ↦ ?_
    rw [mem_nonReachableSet]
    intro k hk _
    exact absurd hk (notMem_of_notMem_of_mem_consistentChoiceTuples hnest hsel hnot
      (Fin.mk_le_mk.mpr (Nat.zero_le k.val)))
  have hne' := inter_nonReachableSet_nonempty hne_tr hS1
  have hB_ne : (freshAssortmentBlock past ⟨0, hM⟩ ∩ S).Nonempty := by
    rwa [freshAssortmentBlock_zero past hM, Finset.inter_comm]
  have heq_inf : ((S ∩ past ⟨0, hM⟩) ∩ nonReachableSet past sel (S ∩ past ⟨0, hM⟩)).inf' hne' r =
      (freshAssortmentBlock past ⟨0, hM⟩ ∩ S).inf' hB_ne r := by
    congr 1
  rw [heq_inf, finset_inf'_eq_min'_image]

/-- Inductive-step recursion at stage `m` with `0 < m.val`: when `sel m ∉ S`,
`minConsistentRevenue r past sel (S ∩ past m)` takes the minimum of
`minConsistentRevenue r past sel (S ∩ past (m - 1))` and `min_{i ∈ B_m ∩ S} r i` (when nonempty). -/
theorem minConsistentRevenue_nested_rec_succ (r : α → ℝ) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) (hM : 0 < M) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, hM⟩).Nonempty) {sel : Fin M → α}
    (hsel : sel ∈ consistentChoiceTuples past) {m : Fin M} (hm : 0 < m.val)
    (hnot : sel m ∉ S) :
    minConsistentRevenue r past sel (S ∩ past m) =
      if h : (freshAssortmentBlock past m ∩ S).Nonempty then
        min (((freshAssortmentBlock past m ∩ S).image r).min' (h.image r))
          (minConsistentRevenue r past sel (S ∩ past ⟨m.val - 1, by omega⟩))
      else
        minConsistentRevenue r past sel (S ∩ past ⟨m.val - 1, by omega⟩) := by
  obtain ⟨_, hne_tr⟩ := mem_consistentChoiceTuples.mp hsel
  let m_prev : Fin M := ⟨m.val - 1, by omega⟩
  have hprev_le : m_prev ≤ m := by change m.val - 1 ≤ m.val; omega
  have hSm : (S ∩ past m).Nonempty := inter_past_nonempty_of_zero hnest hM hS1 m
  have hSprev : (S ∩ past m_prev).Nonempty := inter_past_nonempty_of_zero hnest hM hS1 m_prev
  have hnr_eq : nonReachableSet past sel (S ∩ past m) =
      nonReachableSet past sel (S ∩ past m_prev) := by
    ext i
    simp only [mem_nonReachableSet]
    refine ⟨fun h k hk ↦ h k (Finset.inter_subset_inter_left
      (isNestedAssortmentFamily_subset_of_le hnest hprev_le) hk),
      fun h k hk htr ↦ h k ?_ htr⟩
    have hlt : k < m := not_le.mp fun hge ↦
      notMem_of_notMem_of_mem_consistentChoiceTuples hnest hsel hnot hge hk
    have hle : k ≤ m_prev := by change k.val ≤ m.val - 1; have : k.val < m.val := hlt; omega
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk).1,
      isNestedAssortmentFamily_subset_of_le hnest hle ((mem_consistentChoiceTuples.mp hsel).1 k)⟩
  have hB_sub : freshAssortmentBlock past m ∩ S ⊆ nonReachableSet past sel (S ∩ past m_prev) := by
    intro i hi
    rw [mem_nonReachableSet]
    intro k hk
    have hk_lt : k < m := by
      have hk_le : k ≤ m_prev := not_lt.mp fun hgt ↦ by
        have hlt_m : m ≤ k := by change m.val ≤ k.val; have : m.val - 1 < k.val := hgt; omega
        exact notMem_of_notMem_of_mem_consistentChoiceTuples hnest hsel hnot hlt_m
          (Finset.inter_subset_inter_left
            (isNestedAssortmentFamily_subset_of_le hnest hprev_le) hk)
      exact lt_of_le_of_lt hk_le (show m_prev < m by change m.val - 1 < m.val; omega)
    exact not_transGen_freshAssortmentBlock_of_mem_lt hnest hsel hnot hk_lt
      (Finset.mem_inter.mp hk).1 (Finset.mem_inter.mp hi).1
  have hsplit : (S ∩ past m) ∩ nonReachableSet past sel (S ∩ past m) =
      (freshAssortmentBlock past m ∩ S) ∪
        ((S ∩ past m_prev) ∩ nonReachableSet past sel (S ∩ past m_prev)) := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_union, hnr_eq,
      freshAssortmentBlock_eq_sdiff_prev hnest m hm, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hiS, him⟩, hnr⟩
      by_cases hiprev : i ∈ past m_prev
      · exact Or.inr ⟨⟨hiS, hiprev⟩, hnr⟩
      · exact Or.inl ⟨⟨him, hiprev⟩, hiS⟩
    · rintro (⟨⟨him, hiprev⟩, hiS⟩ | ⟨⟨hiS, hiprev⟩, hnr⟩)
      · exact ⟨⟨hiS, him⟩, hB_sub (Finset.mem_inter.mpr
          ⟨(freshAssortmentBlock_eq_sdiff_prev hnest m hm).symm ▸
            Finset.mem_sdiff.mpr ⟨him, hiprev⟩, hiS⟩)⟩
      · exact ⟨⟨hiS, isNestedAssortmentFamily_subset_of_le hnest hprev_le hiprev⟩, hnr⟩
  rw [minConsistentRevenue_eq_inf'_nonReachableSet r hne_tr hSm,
    minConsistentRevenue_eq_inf'_nonReachableSet r hne_tr hSprev]
  have hne_m := inter_nonReachableSet_nonempty hne_tr hSm
  have hne_prev := inter_nonReachableSet_nonempty hne_tr hSprev
  split_ifs with hB
  · have heq_inf : ((S ∩ past m) ∩ nonReachableSet past sel (S ∩ past m)).inf' hne_m r =
        ((freshAssortmentBlock past m ∩ S) ∪
          ((S ∩ past m_prev) ∩ nonReachableSet past sel (S ∩ past m_prev))).inf'
          (hB.inl) r := by
      congr 1
    rw [heq_inf, Finset.inf'_union hB hne_prev, finset_inf'_eq_min'_image]
  · have hB_empty : freshAssortmentBlock past m ∩ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    have heq_inf : ((S ∩ past m) ∩ nonReachableSet past sel (S ∩ past m)).inf' hne_m r =
        ((S ∩ past m_prev) ∩ nonReachableSet past sel (S ∩ past m_prev)).inf' hne_prev r := by
      congr 1; rw [hsplit, hB_empty, Finset.empty_union]
    exact heq_inf

/-- **Unified Recursive Minimum Consistent Revenue Decomposition**: under a nested assortment family
`past` with `S ∩ past 0` nonempty and `sel ∈ consistentChoiceTuples past`, `minConsistentRevenue`
on `S ∩ past m` obeys the three-case dynamic programming recursion. -/
theorem minConsistentRevenue_nested_rec (r : α → ℝ) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) (hM : 0 < M) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, hM⟩).Nonempty) {sel : Fin M → α}
    (hsel : sel ∈ consistentChoiceTuples past) (m : Fin M) :
    minConsistentRevenue r past sel (S ∩ past m) =
      if sel m ∈ S then
        r (sel m)
      else if hm : m.val = 0 then
        ((freshAssortmentBlock past m ∩ S).image r).min'
          ((by
            have hm0 : m = ⟨0, hM⟩ := Fin.ext hm
            rw [hm0, freshAssortmentBlock_zero past hM, Finset.inter_comm]
            exact hS1 : (freshAssortmentBlock past m ∩ S).Nonempty).image r)
      else if hB : (freshAssortmentBlock past m ∩ S).Nonempty then
        min (((freshAssortmentBlock past m ∩ S).image r).min' (hB.image r))
          (minConsistentRevenue r past sel (S ∩ past ⟨m.val - 1, by omega⟩))
      else
        minConsistentRevenue r past sel (S ∩ past ⟨m.val - 1, by omega⟩) := by
  by_cases hsm : sel m ∈ S
  · simp [hsm, minConsistentRevenue_eq_of_mem_assortment r hsel hsm]
  · simp only [hsm, ↓reduceIte]
    by_cases hm : m.val = 0
    · simp only [hm, ↓reduceDIte]
      have hm0 : m = ⟨0, hM⟩ := Fin.ext hm
      subst hm0
      exact minConsistentRevenue_nested_rec_zero r hnest hM hS1 hsel hsm
    · simp only [hm, ↓reduceDIte]
      exact minConsistentRevenue_nested_rec_succ r hnest hM hS1 hsel (Nat.pos_of_ne_zero hm) hsm

/-- `WithTop ℝ` form of the inductive step for `minConsistentRevenue` when `sel m ∉ S` and
`0 < m.val`. -/
theorem minConsistentRevenue_nested_rec_withTop (r : α → ℝ) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) (hM : 0 < M) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, hM⟩).Nonempty) {sel : Fin M → α}
    (hsel : sel ∈ consistentChoiceTuples past) {m : Fin M} (hm : 0 < m.val)
    (hnot : sel m ∉ S) :
    (minConsistentRevenue r past sel (S ∩ past m) : WithTop ℝ) =
      min ((freshAssortmentBlock past m ∩ S).image r).min
        (minConsistentRevenue r past sel (S ∩ past ⟨m.val - 1, by omega⟩) : WithTop ℝ) := by
  rw [minConsistentRevenue_nested_rec_succ r hnest hM hS1 hsel hm hnot]
  split_ifs with hB
  · have hne_im : ((freshAssortmentBlock past m ∩ S).image r).Nonempty := hB.image r
    rw [← Finset.coe_min' hne_im, WithTop.coe_min]
  · have hempty : (freshAssortmentBlock past m ∩ S).image r = ∅ := by
      simp [Finset.not_nonempty_iff_eq_empty.mp hB]
    simp [hempty]

end RecursiveRevenue

/-! ### 2. Layered Revenue-State DAG and Flow Decomposition -/

section StateDAG

variable {α : Type*} {M : ℕ}

/-- Stage-wise set of feasible `(product, cumulative minimum revenue)` pairs at stage `m`. -/
noncomputable def nestedRevenueStateLayer (r : α → ℝ) (past : Fin M → Finset α)
    (m : Fin M) : Finset (α × ℝ) := by
  classical
  exact past m ×ˢ (past m).image r

/-- Definitional unfolding of `Optimization.nestedRevenueStateLayer`. -/
theorem nestedRevenueStateLayer_def (r : α → ℝ) (past : Fin M → Finset α) (m : Fin M) :
    nestedRevenueStateLayer r past m = past m ×ˢ (past m).image r := by
  classical
  rfl

/-- Membership characterization for `Optimization.nestedRevenueStateLayer`. -/
@[simp, grind =]
theorem mem_nestedRevenueStateLayer {r : α → ℝ} {past : Fin M → Finset α} {m : Fin M}
    {u : α × ℝ} :
    u ∈ nestedRevenueStateLayer r past m ↔ u.1 ∈ past m ∧ ∃ j ∈ past m, r j = u.2 := by
  classical
  simp [nestedRevenueStateLayer]

/-- Vertex set $\mathfrak{V}$ of the layered revenue-state DAG: triples `(m, i, κ)` with
`i ∈ past m` and `κ = r j` for some `j ∈ past m`. -/
noncomputable def nestedRevenueStateVertices [DecidableEq α] (r : α → ℝ)
    (past : Fin M → Finset α) : Finset (Fin M × α × ℝ) := by
  classical
  exact Finset.univ.biUnion fun m : Fin M ↦
    (nestedRevenueStateLayer r past m).image fun u ↦ (m, u.1, u.2)

/-- Definitional unfolding of `Optimization.nestedRevenueStateVertices`. -/
theorem nestedRevenueStateVertices_def [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α) :
    nestedRevenueStateVertices r past = Finset.univ.biUnion fun m : Fin M ↦
      (nestedRevenueStateLayer r past m).image fun u ↦ (m, u.1, u.2) := by
  classical
  rfl

/-- Membership characterization for `Optimization.nestedRevenueStateVertices`. -/
@[simp, grind =]
theorem mem_nestedRevenueStateVertices [DecidableEq α] {r : α → ℝ} {past : Fin M → Finset α}
    {u : Fin M × α × ℝ} :
    u ∈ nestedRevenueStateVertices r past ↔
      u.2.1 ∈ past u.1 ∧ ∃ j ∈ past u.1, r j = u.2.2 := by
  classical
  simp only [nestedRevenueStateVertices, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, mem_nestedRevenueStateLayer]
  constructor
  · rintro ⟨m, ⟨i, κ⟩, ⟨hi, hκ⟩, rfl⟩
    exact ⟨hi, hκ⟩
  · rintro ⟨hi, hκ⟩
    exact ⟨u.1, (u.2.1, u.2.2), ⟨hi, hκ⟩, by ext <;> rfl⟩

/-- Directed edge set $\mathfrak{E}$ of the layered revenue-state DAG: pairs
`((m, i, κ), (m', i', κ'))` in `V ×ˢ V` with `m'.val = m.val + 1`,
`i' ∈ insert i (freshAssortmentBlock past m')`, and
`κ' ∈ insert κ ((freshAssortmentBlock past m').image r)`. -/
noncomputable def nestedRevenueStateEdges [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α) :
    Finset ((Fin M × α × ℝ) × (Fin M × α × ℝ)) := by
  classical
  let V := nestedRevenueStateVertices r past
  exact (V ×ˢ V).filter fun e ↦
    e.2.1.val = e.1.1.val + 1 ∧
      e.2.2.1 ∈ insert e.1.2.1 (freshAssortmentBlock past e.2.1) ∧
      e.2.2.2 ∈ insert e.1.2.2 ((freshAssortmentBlock past e.2.1).image r)

/-- Definitional unfolding of `Optimization.nestedRevenueStateEdges`. -/
theorem nestedRevenueStateEdges_def [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α) :
    nestedRevenueStateEdges r past =
      let V := nestedRevenueStateVertices r past
      (V ×ˢ V).filter fun e ↦
        e.2.1.val = e.1.1.val + 1 ∧
          e.2.2.1 ∈ insert e.1.2.1 (freshAssortmentBlock past e.2.1) ∧
          e.2.2.2 ∈ insert e.1.2.2 ((freshAssortmentBlock past e.2.1).image r) := by
  classical
  rfl

/-- Membership characterization for `Optimization.nestedRevenueStateEdges`. -/
@[simp, grind =]
theorem mem_nestedRevenueStateEdges [DecidableEq α] {r : α → ℝ} {past : Fin M → Finset α}
    {e : (Fin M × α × ℝ) × (Fin M × α × ℝ)} :
    e ∈ nestedRevenueStateEdges r past ↔
      e.1 ∈ nestedRevenueStateVertices r past ∧ e.2 ∈ nestedRevenueStateVertices r past ∧
        e.2.1.val = e.1.1.val + 1 ∧
        e.2.2.1 ∈ insert e.1.2.1 (freshAssortmentBlock past e.2.1) ∧
        e.2.2.2 ∈ insert e.1.2.2 ((freshAssortmentBlock past e.2.1).image r) := by
  classical
  simp [nestedRevenueStateEdges, and_assoc]

/-- Forbidden vertex set $\mathfrak{N}(S)$ for assortment `S`: states `(m, i, κ) ∈ V` inconsistent
with the recursive minimum revenue update on `S`. -/
noncomputable def nestedRevenueBlockedVertices [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α)
    (S : Finset α) : Finset (Fin M × α × ℝ) := by
  classical
  exact (nestedRevenueStateVertices r past).filter fun u ↦
    let m := u.1
    let i := u.2.1
    let κ := u.2.2
    (i ∈ S ∧ i ∈ freshAssortmentBlock past m ∧ κ ≠ r i) ∨
      (i ∈ S ∧ i ∉ freshAssortmentBlock past m ∧ κ ∈ (freshAssortmentBlock past m).image r) ∨
      κ ∈ (freshAssortmentBlock past m \ S).image r

/-- Definitional unfolding of `Optimization.nestedRevenueBlockedVertices`. -/
theorem nestedRevenueBlockedVertices_def [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α)
    (S : Finset α) :
    nestedRevenueBlockedVertices r past S =
      (nestedRevenueStateVertices r past).filter fun u ↦
        let m := u.1
        let i := u.2.1
        let κ := u.2.2
        (i ∈ S ∧ i ∈ freshAssortmentBlock past m ∧ κ ≠ r i) ∨
          (i ∈ S ∧ i ∉ freshAssortmentBlock past m ∧ κ ∈ (freshAssortmentBlock past m).image r) ∨
          κ ∈ (freshAssortmentBlock past m \ S).image r := by
  classical
  rfl

/-- Membership characterization for `Optimization.nestedRevenueBlockedVertices`. -/
@[simp, grind =]
theorem mem_nestedRevenueBlockedVertices [DecidableEq α] {r : α → ℝ} {past : Fin M → Finset α}
    {S : Finset α} {u : Fin M × α × ℝ} :
    u ∈ nestedRevenueBlockedVertices r past S ↔
      u ∈ nestedRevenueStateVertices r past ∧
        ((u.2.1 ∈ S ∧ u.2.1 ∈ freshAssortmentBlock past u.1 ∧ u.2.2 ≠ r u.2.1) ∨
          (u.2.1 ∈ S ∧ u.2.1 ∉ freshAssortmentBlock past u.1 ∧
            u.2.2 ∈ (freshAssortmentBlock past u.1).image r) ∨
          u.2.2 ∈ (freshAssortmentBlock past u.1 \ S).image r) := by
  classical
  simp [nestedRevenueBlockedVertices]

/-- Full-horizon paths `p : Fin M → α × ℝ` in the layered revenue-state DAG `(V, E)`. -/
noncomputable def nestedRevenueStatePaths [DecidableEq α] (r : α → ℝ)
    (past : Fin M → Finset α) : Finset (Fin M → α × ℝ) := by
  classical
  let V := nestedRevenueStateVertices r past
  let E := nestedRevenueStateEdges r past
  exact (Fintype.piFinset fun m : Fin M ↦ nestedRevenueStateLayer r past m).filter fun p ↦
    (∀ m : Fin M, (m, p m) ∈ V) ∧
      ∀ (m : Fin M) (hm : m.val + 1 < M),
        ((m, p m), (⟨m.val + 1, hm⟩, p ⟨m.val + 1, hm⟩)) ∈ E

/-- Definitional unfolding of `Optimization.nestedRevenueStatePaths`. -/
theorem nestedRevenueStatePaths_def [DecidableEq α] (r : α → ℝ)
    (past : Fin M → Finset α) :
    nestedRevenueStatePaths r past =
      let V := nestedRevenueStateVertices r past
      let E := nestedRevenueStateEdges r past
      (Fintype.piFinset fun m : Fin M ↦ nestedRevenueStateLayer r past m).filter fun p ↦
        (∀ m : Fin M, (m, p m) ∈ V) ∧
          ∀ (m : Fin M) (hm : m.val + 1 < M),
            ((m, p m), (⟨m.val + 1, hm⟩, p ⟨m.val + 1, hm⟩)) ∈ E := by
  classical
  rfl

/-- Membership characterization for `Optimization.nestedRevenueStatePaths`. -/
@[simp, grind =]
theorem mem_nestedRevenueStatePaths [DecidableEq α] {r : α → ℝ}
    {past : Fin M → Finset α} {p : Fin M → α × ℝ} :
    p ∈ nestedRevenueStatePaths r past ↔
      (∀ m : Fin M, (m, p m) ∈ nestedRevenueStateVertices r past) ∧
        ∀ (m : Fin M) (hm : m.val + 1 < M),
          ((m, p m), (⟨m.val + 1, hm⟩, p ⟨m.val + 1, hm⟩)) ∈ nestedRevenueStateEdges r past := by
  classical
  simp only [nestedRevenueStatePaths, Finset.mem_filter, Fintype.mem_piFinset,
    mem_nestedRevenueStateVertices, mem_nestedRevenueStateLayer]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun m ↦ h.1 m, h⟩⟩

/-- **Layered Revenue-State Flow Decomposition**: any nonnegative vertex- and edge-flow pair
`(g, f)` supported on `(nestedRevenueStateVertices r past, nestedRevenueStateEdges r past)` and
satisfying stage-wise flow conservation decomposes into nonnegative path weights on
`nestedRevenueStatePaths r past`. -/
theorem exists_nestedRevenueStatePaths_decomposition [DecidableEq α] (r : α → ℝ)
    (past : Fin M → Finset α) [NeZero M] (g : Fin M → α × ℝ → ℝ)
    (f : Fin M → α × ℝ → α × ℝ → ℝ)
    (hg_nonneg : ∀ m u, 0 ≤ g m u) (hf_nonneg : ∀ m u v, 0 ≤ f m u v)
    (hg_supp : ∀ m u, (m, u) ∉ nestedRevenueStateVertices r past → g m u = 0)
    (hf_supp : ∀ (m : Fin M) (hm : m.val + 1 < M) u v,
      ((m, u), (⟨m.val + 1, hm⟩, v)) ∉ nestedRevenueStateEdges r past → f m u v = 0)
    (h_out : ∀ (m : Fin M) (hm : m.val + 1 < M),
      ∀ u ∈ nestedRevenueStateLayer r past m,
        ∑ v ∈ nestedRevenueStateLayer r past ⟨m.val + 1, hm⟩, f m u v = g m u)
    (h_in : ∀ (m : Fin M), 0 < m.val →
      ∀ v ∈ nestedRevenueStateLayer r past m,
        ∑ u ∈ nestedRevenueStateLayer r past ⟨m.val - 1, by omega⟩,
          f ⟨m.val - 1, by omega⟩ u v = g m v) :
    ∃ π : (Fin M → α × ℝ) → ℝ,
      (∀ p, 0 ≤ π p) ∧
      (∀ p, p ∉ nestedRevenueStatePaths r past → π p = 0) ∧
      (∀ m u, g m u = pathVertexFlow (nestedRevenueStatePaths r past) π m u) ∧
      (∀ (m : Fin M) (hm : m.val + 1 < M) u v,
        f m u v = pathEdgeFlow (nestedRevenueStatePaths r past) π m hm u v) := by
  classical
  let U : Finset (α × ℝ) := Finset.univ.biUnion (nestedRevenueStateLayer r past)
  let β := {u : α × ℝ // u ∈ U}
  let Vβ : Finset (Fin M × β) := Finset.univ.filter fun x ↦ (x.1, x.2.val) ∈
    nestedRevenueStateVertices r past
  let Eβ : Finset ((Fin M × β) × (Fin M × β)) := Finset.univ.filter fun e ↦
    ((e.1.1, e.1.2.val), (e.2.1, e.2.2.val)) ∈ nestedRevenueStateEdges r past
  have hEV : ∀ e ∈ Eβ, e.1 ∈ Vβ ∧ e.2 ∈ Vβ := by
    intro e he
    simp only [Eβ, Vβ, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_nestedRevenueStateEdges] at he ⊢
    exact ⟨he.1, he.2.1⟩
  let gβ : Fin M → β → ℝ := fun m u ↦ g m u.val
  let fβ : Fin M → β → β → ℝ := fun m u v ↦ f m u.val v.val
  have hgβ_supp : ∀ m (u : β), (m, u) ∉ Vβ → gβ m u = 0 := by
    intro m u hu
    apply hg_supp
    simpa [Vβ] using hu
  have hfβ_supp : ∀ (m : Fin M) (hm : m.val + 1 < M) (u v : β),
      ((m, u), (⟨m.val + 1, hm⟩, v)) ∉ Eβ → fβ m u v = 0 := by
    intro m hm u v huv
    apply hf_supp
    simpa [Eβ] using huv
  have h_outβ : ∀ (m : Fin M) (hm : m.val + 1 < M) (u : β), ∑ v : β, fβ m u v = gβ m u := by
    intro m hm u
    by_cases hum : u.val ∈ nestedRevenueStateLayer r past m
    · let m₁ : Fin M := ⟨m.val + 1, hm⟩
      have hsum : ∑ v : β, fβ m u v =
          ∑ v ∈ nestedRevenueStateLayer r past m₁, f m u.val v := by
        rw [Finset.sum_coe_sort U (fun v ↦ f m u.val v)]
        symm
        refine Finset.sum_subset (fun v hv ↦ Finset.mem_biUnion.mpr ⟨m₁, Finset.mem_univ _, hv⟩)
          fun v _ hv ↦ ?_
        apply hf_supp m hm
        rw [mem_nestedRevenueStateEdges]
        intro hmem
        exact hv (mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hmem.2.1))
      rw [hsum]
      exact h_out m hm u.val hum
    · have hg0 : g m u.val = 0 := by
        apply hg_supp
        rw [mem_nestedRevenueStateVertices]
        intro hmem
        exact hum (mem_nestedRevenueStateLayer.mpr hmem)
      rw [show gβ m u = 0 from hg0]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      apply hf_supp m hm
      rw [mem_nestedRevenueStateEdges]
      intro hmem
      exact hum (mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hmem.1))
  have h_inβ : ∀ (m : Fin M) (hm : 0 < m.val) (v : β),
      ∑ u : β, fβ ⟨m.val - 1, by omega⟩ u v = gβ m v := by
    intro m hm v
    by_cases hvm : v.val ∈ nestedRevenueStateLayer r past m
    · let m₀ : Fin M := ⟨m.val - 1, by omega⟩
      have hsum : ∑ u : β, fβ m₀ u v =
          ∑ u ∈ nestedRevenueStateLayer r past m₀, f m₀ u v.val := by
        rw [Finset.sum_coe_sort U (fun u ↦ f m₀ u v.val)]
        symm
        refine Finset.sum_subset (fun u hu ↦ Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_univ _, hu⟩)
          fun u _ hu ↦ ?_
        have hlt_sub : m₀.val + 1 < M := by dsimp [m₀]; omega
        apply hf_supp m₀ hlt_sub
        rw [mem_nestedRevenueStateEdges]
        intro hmem
        exact hu (mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hmem.1))
      rw [hsum]
      exact h_in m hm v.val hvm
    · have hg0 : g m v.val = 0 := by
        apply hg_supp
        rw [mem_nestedRevenueStateVertices]
        intro hmem
        exact hvm (mem_nestedRevenueStateLayer.mpr hmem)
      rw [show gβ m v = 0 from hg0]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      let m₀ : Fin M := ⟨m.val - 1, by omega⟩
      have hlt_sub : m₀.val + 1 < M := by dsimp [m₀]; omega
      apply hf_supp m₀ hlt_sub
      rw [mem_nestedRevenueStateEdges]
      intro hmem
      have hsucc : (⟨m₀.val + 1, hlt_sub⟩ : Fin M) = m := by ext; dsimp [m₀]; omega
      have hv2 := hmem.2.1
      rw [hsucc] at hv2
      exact hvm (mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hv2))
  obtain ⟨πβ, hπβ0, hπβ_supp, hπβ_v, hπβ_e⟩ := exists_stagedPaths_decomposition Vβ Eβ hEV gβ fβ
    (fun m u ↦ hg_nonneg m u.val) (fun m u v ↦ hf_nonneg m u.val v.val)
    hgβ_supp hfβ_supp h_outβ h_inβ
  let lift : (Fin M → β) → (Fin M → α × ℝ) := fun q m ↦ (q m).val
  have hlift_mem : ∀ q ∈ stagedPaths Vβ Eβ, lift q ∈ nestedRevenueStatePaths r past := by
    intro q hq
    rw [mem_stagedPaths] at hq
    rw [mem_nestedRevenueStatePaths]
    refine ⟨fun m ↦ ?_, fun m hm ↦ ?_⟩
    · simpa [Vβ, lift] using hq.1 m
    · simpa [Eβ, lift] using hq.2 m hm
  let π : (Fin M → α × ℝ) → ℝ := fun p ↦
    ∑ q ∈ (stagedPaths Vβ Eβ).filter (fun q ↦ lift q = p), πβ q
  refine ⟨π, fun _ ↦ Finset.sum_nonneg fun q _ ↦ hπβ0 q, ?_, ?_, ?_⟩
  · intro p hp
    have hempty : (stagedPaths Vβ Eβ).filter (fun q ↦ lift q = p) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro hq rfl
      exact hp (hlift_mem q hq)
    simp [π, hempty]
  · intro m u
    by_cases huU : u ∈ U
    · let uβ : β := ⟨u, huU⟩
      change gβ m uβ = _
      rw [hπβ_v m uβ, pathVertexFlow_def, pathVertexFlow_def]
      simp only [π, Finset.sum_filter]
      have hcomm :
          (∑ p ∈ nestedRevenueStatePaths r past,
            if p m = u then
              ∑ q ∈ stagedPaths Vβ Eβ, if lift q = p then πβ q else 0
            else 0) =
          ∑ q ∈ stagedPaths Vβ Eβ,
            ∑ p ∈ nestedRevenueStatePaths r past,
              if p m = u ∧ lift q = p then πβ q else 0 := by
        calc
          (∑ p ∈ nestedRevenueStatePaths r past,
              if p m = u then
                ∑ q ∈ stagedPaths Vβ Eβ, if lift q = p then πβ q else 0
              else 0)
            = ∑ p ∈ nestedRevenueStatePaths r past,
                ∑ q ∈ stagedPaths Vβ Eβ,
                  if p m = u ∧ lift q = p then πβ q else 0 := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases hpm : p m = u
              · simp [hpm]
              · simp [hpm]
          _ = ∑ q ∈ stagedPaths Vβ Eβ,
                ∑ p ∈ nestedRevenueStatePaths r past,
                  if p m = u ∧ lift q = p then πβ q else 0 := Finset.sum_comm
      refine Eq.trans ?_ (Eq.trans hcomm.symm ?_)
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqP := hlift_mem q hq
        rw [Finset.sum_eq_single (lift q)]
        · by_cases hqm : lift q m = u
          · have hqβ : q m = uβ := Subtype.ext hqm
            simp [hqm, hqβ]
          · have hqβ : q m ≠ uβ := fun h ↦ hqm (congrArg Subtype.val h)
            simp [hqm, hqβ]
        · intro p _ hpne
          simp [Ne.symm hpne]
        · intro hnot
          exact absurd hqP hnot
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpm : p m = u <;> simp [hpm]
    · have hg0 : g m u = 0 := by
        apply hg_supp
        rw [mem_nestedRevenueStateVertices]
        intro hmem
        exact huU (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
          mem_nestedRevenueStateLayer.mpr hmem⟩)
      rw [hg0, pathVertexFlow_eq_zero_of_notMem]
      intro p hp hpm
      rw [mem_nestedRevenueStatePaths] at hp
      exact huU (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
        mem_nestedRevenueStateLayer.mpr (hpm ▸ mem_nestedRevenueStateVertices.mp (hp.1 m))⟩)
  · intro m hm u v
    by_cases huvU : u ∈ U ∧ v ∈ U
    · let uβ : β := ⟨u, huvU.1⟩
      let vβ : β := ⟨v, huvU.2⟩
      change fβ m uβ vβ = _
      rw [hπβ_e m hm uβ vβ, pathEdgeFlow_def, pathEdgeFlow_def]
      simp only [π, Finset.sum_filter]
      have hcomm :
          (∑ p ∈ nestedRevenueStatePaths r past,
            if p m = u ∧ p ⟨m.val + 1, hm⟩ = v then
              ∑ q ∈ stagedPaths Vβ Eβ, if lift q = p then πβ q else 0
            else 0) =
          ∑ q ∈ stagedPaths Vβ Eβ,
            ∑ p ∈ nestedRevenueStatePaths r past,
              if (p m = u ∧ p ⟨m.val + 1, hm⟩ = v) ∧ lift q = p then πβ q else 0 := by
        calc
          (∑ p ∈ nestedRevenueStatePaths r past,
              if p m = u ∧ p ⟨m.val + 1, hm⟩ = v then
                ∑ q ∈ stagedPaths Vβ Eβ, if lift q = p then πβ q else 0
              else 0)
            = ∑ p ∈ nestedRevenueStatePaths r past,
                ∑ q ∈ stagedPaths Vβ Eβ,
                  if (p m = u ∧ p ⟨m.val + 1, hm⟩ = v) ∧ lift q = p then πβ q else 0 := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases hpm : p m = u ∧ p ⟨m.val + 1, hm⟩ = v
              · simp [hpm]
              · simp [hpm]
          _ = ∑ q ∈ stagedPaths Vβ Eβ,
                ∑ p ∈ nestedRevenueStatePaths r past,
                  if (p m = u ∧ p ⟨m.val + 1, hm⟩ = v) ∧ lift q = p then πβ q else 0 :=
              Finset.sum_comm
      refine Eq.trans ?_ (Eq.trans hcomm.symm ?_)
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqP := hlift_mem q hq
        rw [Finset.sum_eq_single (lift q)]
        · by_cases hquv : lift q m = u ∧ lift q ⟨m.val + 1, hm⟩ = v
          · have hqβ : q m = uβ ∧ q ⟨m.val + 1, hm⟩ = vβ :=
              ⟨Subtype.ext hquv.1, Subtype.ext hquv.2⟩
            simp [hquv, hqβ]
          · have hqβ : ¬ (q m = uβ ∧ q ⟨m.val + 1, hm⟩ = vβ) := fun ⟨h1, h2⟩ ↦
              hquv ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            simp [hquv, hqβ]
        · intro p _ hpne
          simp [Ne.symm hpne]
        · intro hnot
          exact absurd hqP hnot
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpm : p m = u ∧ p ⟨m.val + 1, hm⟩ = v <;> simp [hpm]
    · have hf0 : f m u v = 0 := by
        apply hf_supp m hm
        rw [mem_nestedRevenueStateEdges]
        intro hmem
        apply huvU
        exact ⟨Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
          mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hmem.1)⟩,
          Finset.mem_biUnion.mpr ⟨⟨m.val + 1, hm⟩, Finset.mem_univ _,
          mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hmem.2.1)⟩⟩
      rw [hf0, pathEdgeFlow_eq_zero_of_notMem]
      intro p hp ⟨hpu, hpv⟩
      rw [mem_nestedRevenueStatePaths] at hp
      apply huvU
      exact ⟨Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
        mem_nestedRevenueStateLayer.mpr (hpu ▸ mem_nestedRevenueStateVertices.mp (hp.1 m))⟩,
        Finset.mem_biUnion.mpr ⟨⟨m.val + 1, hm⟩, Finset.mem_univ _,
        mem_nestedRevenueStateLayer.mpr
          (hpv ▸ mem_nestedRevenueStateVertices.mp (hp.1 ⟨m.val + 1, hm⟩))⟩⟩

end StateDAG

/-! ### 3. Tuple-to-Path Embedding and Path-to-Tuple Projection -/

section PathTupleBridge

section Proj

variable {α : Type*} {M : ℕ}

/-- Project a state trajectory `p : Fin M → α × ℝ` to its underlying choice tuple `Fin M → α`. -/
def statePathToTuple (p : Fin M → α × ℝ) (m : Fin M) : α :=
  (p m).1

/-- Definitional unfolding of `Optimization.statePathToTuple`. -/
theorem statePathToTuple_def (p : Fin M → α × ℝ) :
    statePathToTuple p = fun m ↦ (p m).1 :=
  rfl

/-- Evaluation of `Optimization.statePathToTuple` at stage `m`. -/
@[simp, grind =]
theorem statePathToTuple_apply (p : Fin M → α × ℝ) (m : Fin M) :
    statePathToTuple p m = (p m).1 :=
  rfl

end Proj

variable {α : Type*} [Fintype α] [LinearOrder α] {M : ℕ}

/-- Embed a choice tuple `sel : Fin M → α` into a trajectory in `Fin M → α × ℝ` recording at
each stage `m` the pair `(sel m, minConsistentRevenue r past sel (S ∩ past m))`. -/
noncomputable def tupleToStatePath (r : α → ℝ) (past : Fin M → Finset α)
    (S : Finset α) (sel : Fin M → α) (m : Fin M) : α × ℝ :=
  (sel m, minConsistentRevenue r past sel (S ∩ past m))

/-- Definitional unfolding of `Optimization.tupleToStatePath`. -/
theorem tupleToStatePath_def (r : α → ℝ) (past : Fin M → Finset α)
    (S : Finset α) (sel : Fin M → α) :
    tupleToStatePath r past S sel =
      fun m ↦ (sel m, minConsistentRevenue r past sel (S ∩ past m)) :=
  rfl

/-- Evaluation of `Optimization.tupleToStatePath` at stage `m`. -/
@[simp, grind =]
theorem tupleToStatePath_apply (r : α → ℝ) (past : Fin M → Finset α)
    (S : Finset α) (sel : Fin M → α) (m : Fin M) :
    tupleToStatePath r past S sel m = (sel m, minConsistentRevenue r past sel (S ∩ past m)) :=
  rfl

/-- Left-inverse property: projecting `tupleToStatePath r past S sel` recovers `sel`. -/
@[simp]
theorem statePathToTuple_tupleToStatePath (r : α → ℝ) (past : Fin M → Finset α)
    (S : Finset α) (sel : Fin M → α) :
    statePathToTuple (tupleToStatePath r past S sel) = sel :=
  rfl

/-- Every consistent choice tuple `sel ∈ consistentChoiceTuples past` maps into a valid full-horizon
path in `nestedRevenueStatePaths r past`. -/
theorem tupleToStatePath_mem_nestedRevenueStatePaths (r : α → ℝ) {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) (hM : 0 < M) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, hM⟩).Nonempty) {sel : Fin M → α}
    (hsel : sel ∈ consistentChoiceTuples past) :
    tupleToStatePath r past S sel ∈ nestedRevenueStatePaths r past := by
  obtain ⟨hmem, hne_tr⟩ := mem_consistentChoiceTuples.mp hsel
  have hstep := (mem_consistentChoiceTuples_iff_of_isNestedAssortmentFamily hnest).mp hsel |>.2
  rw [mem_nestedRevenueStatePaths]
  have hv : ∀ m : Fin M, (m,
    tupleToStatePath r past S sel m) ∈ nestedRevenueStateVertices r past := by
    intro m
    rw [mem_nestedRevenueStateVertices, tupleToStatePath_apply]
    refine ⟨hmem m, ?_⟩
    have hSm : (S ∩ past m).Nonempty := inter_past_nonempty_of_zero hnest hM hS1 m
    obtain ⟨j, hj, hrj⟩ := exists_mem_consistentTopChoices_r_eq_minConsistentRevenue r
      (consistentTopChoices_nonempty hne_tr hSm)
    exact ⟨j, (Finset.mem_inter.mp (consistentTopChoices_subset past sel (S ∩ past m) hj)).2, hrj⟩
  refine ⟨hv, fun m hm ↦ ?_⟩
  let m' : Fin M := ⟨m.val + 1, hm⟩
  rw [mem_nestedRevenueStateEdges]
  refine ⟨hv m, hv m', rfl, hstep m hm, ?_⟩
  simp only [tupleToStatePath_apply]
  have hrec := minConsistentRevenue_nested_rec r hnest hM hS1 hsel m'
  by_cases hsm' : sel m' ∈ S
  · rw [hrec, ite_eq_left hsm']
    rcases Finset.mem_insert.mp (hstep m hm) with hsame | hfresh
    · have hsm : sel m ∈ S := hsame ▸ hsm'
      rw [minConsistentRevenue_eq_of_mem_assortment r hsel hsm, hsame, Finset.mem_insert]
      exact Or.inl rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem r hfresh)
  · have hm'_ne : m'.val ≠ 0 := by simp [m']
    have hprev : (⟨m'.val - 1, by omega⟩ : Fin M) = m := by ext; simp [m']
    rw [hrec, ite_eq_right hsm', dite_eq_right hm'_ne, hprev]
    split_ifs with hB
    · rcases le_total (((freshAssortmentBlock past m' ∩ S).image r).min' (hB.image r))
        (minConsistentRevenue r past sel (S ∩ past m)) with hle | hle
      · rw [min_eq_left hle]
        exact Finset.mem_insert_of_mem
          (Finset.image_subset_image Finset.inter_subset_left
            (Finset.min'_mem _ (hB.image r)))
      · rw [min_eq_right hle]
        exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_self _ _

/-- Every stage vertex along `tupleToStatePath r past S sel` avoids the blocked vertex set
`nestedRevenueBlockedVertices r past S`. -/
theorem tupleToStatePath_notMem_blocked {r : α → ℝ} (hr_inj : Function.Injective r)
    {past : Fin M → Finset α} (hnest : IsNestedAssortmentFamily past) (hM : 0 < M)
    {S : Finset α} (hS1 : (S ∩ past ⟨0, hM⟩).Nonempty) {sel : Fin M → α}
    (hsel : sel ∈ consistentChoiceTuples past) (m : Fin M) :
    (m, tupleToStatePath r past S sel m) ∉ nestedRevenueBlockedVertices r past S := by
  rw [mem_nestedRevenueBlockedVertices, tupleToStatePath_apply]
  rintro ⟨_, hbad⟩
  rcases hbad with ⟨hsm, _, hne⟩ | ⟨hsm, hnotB, him⟩ | him
  · exact hne (minConsistentRevenue_eq_of_mem_assortment r hsel hsm)
  · rw [minConsistentRevenue_eq_of_mem_assortment r hsel hsm] at him
    obtain ⟨j, hjB, hrj⟩ := Finset.mem_image.mp him
    exact hnotB (hr_inj hrj ▸ hjB)
  · obtain ⟨j, hjBS, hrj⟩ := Finset.mem_image.mp him
    have hjB : j ∈ freshAssortmentBlock past m := (Finset.mem_sdiff.mp hjBS).1
    have hjnotS : j ∉ S := (Finset.mem_sdiff.mp hjBS).2
    have hsm : sel m ∉ S := fun hsm ↦ by
      rw [minConsistentRevenue_eq_of_mem_assortment r hsel hsm] at hrj
      exact hjnotS (hr_inj hrj ▸ hsm)
    have hrec := minConsistentRevenue_nested_rec r hnest hM hS1 hsel m
    rw [ite_eq_right hsm] at hrec
    by_cases hm0 : m.val = 0
    · rw [dite_eq_left hm0] at hrec
      have hB0 : (freshAssortmentBlock past m ∩ S).Nonempty := by
        have hm_eq : m = ⟨0, hM⟩ := Fin.ext hm0
        rwa [hm_eq, freshAssortmentBlock_zero past hM, Finset.inter_comm]
      have hmem_im : r j ∈ (freshAssortmentBlock past m ∩ S).image r := by
        rw [hrj, hrec]
        exact Finset.min'_mem _ (hB0.image r)
      obtain ⟨j', hj', hrj'⟩ := Finset.mem_image.mp hmem_im
      exact hjnotS (hr_inj hrj' ▸ (Finset.mem_inter.mp hj').2)
    · rw [dite_eq_right hm0] at hrec
      by_cases hB : (freshAssortmentBlock past m ∩ S).Nonempty
      · rw [dite_eq_left hB] at hrec
        rcases le_total (((freshAssortmentBlock past m ∩ S).image r).min' (hB.image r))
            (minConsistentRevenue r past sel (S ∩ past ⟨m.val - 1, by omega⟩)) with hle | hle
        · rw [min_eq_left hle] at hrec
          have hmem_im : r j ∈ (freshAssortmentBlock past m ∩ S).image r := by
            rw [hrj, hrec]
            exact Finset.min'_mem _ (hB.image r)
          obtain ⟨j', hj', hrj'⟩ := Finset.mem_image.mp hmem_im
          exact hjnotS (hr_inj hrj' ▸ (Finset.mem_inter.mp hj').2)
        · rw [min_eq_right hle] at hrec
          obtain ⟨_, hne_tr⟩ := mem_consistentChoiceTuples.mp hsel
          have hSprev := inter_past_nonempty_of_zero hnest hM hS1 ⟨m.val - 1, by omega⟩
          obtain ⟨j', hj', hrj'⟩ := exists_mem_consistentTopChoices_r_eq_minConsistentRevenue r
            (consistentTopChoices_nonempty hne_tr hSprev)
          have hj'_past : j' ∈ past ⟨m.val - 1, by omega⟩ :=
            (Finset.mem_inter.mp (consistentTopChoices_subset _ _ _ hj')).2
          have heq_j : j' = j := hr_inj (hrj'.trans (hrec.symm.trans hrj.symm))
          exact (mem_freshAssortmentBlock past m j).mp hjB |>.2 ⟨m.val - 1, by omega⟩
            (Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one) (heq_j ▸ hj'_past)
      · rw [dite_eq_right hB] at hrec
        obtain ⟨_, hne_tr⟩ := mem_consistentChoiceTuples.mp hsel
        have hSprev := inter_past_nonempty_of_zero hnest hM hS1 ⟨m.val - 1, by omega⟩
        obtain ⟨j', hj', hrj'⟩ := exists_mem_consistentTopChoices_r_eq_minConsistentRevenue r
          (consistentTopChoices_nonempty hne_tr hSprev)
        have hj'_past : j' ∈ past ⟨m.val - 1, by omega⟩ :=
          (Finset.mem_inter.mp (consistentTopChoices_subset _ _ _ hj')).2
        have heq_j : j' = j := hr_inj (hrj'.trans (hrec.symm.trans hrj.symm))
        exact (mem_freshAssortmentBlock past m j).mp hjB |>.2 ⟨m.val - 1, by omega⟩
          (Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one) (heq_j ▸ hj'_past)

/-- Projecting any full-horizon path `p ∈ nestedRevenueStatePaths r past` onto its first
coordinate yields a consistent choice tuple in `consistentChoiceTuples past`. -/
theorem statePathToTuple_mem_consistentChoiceTuples {r : α → ℝ} {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) {p : Fin M → α × ℝ}
    (hp : p ∈ nestedRevenueStatePaths r past) :
    statePathToTuple p ∈ consistentChoiceTuples past := by
  rw [mem_nestedRevenueStatePaths] at hp
  rw [mem_consistentChoiceTuples_iff_of_isNestedAssortmentFamily hnest]
  refine ⟨fun m ↦ (mem_nestedRevenueStateVertices.mp (hp.1 m)).1, fun m hm ↦ ?_⟩
  exact (mem_nestedRevenueStateEdges.mp (hp.2 m hm)).2.2.2.1

/-- Along any full-horizon path `p ∈ nestedRevenueStatePaths r past` avoiding
`nestedRevenueBlockedVertices r past S` at every stage, the state revenue coordinate `(p m).2`
upper-bounds `minConsistentRevenue r past (statePathToTuple p) (S ∩ past m)` at every stage `m`. -/
theorem minConsistentRevenue_le_statePath_stage {r : α → ℝ}
    {past : Fin M → Finset α} (hnest : IsNestedAssortmentFamily past) (hM : 0 < M)
    {S : Finset α} (hS1 : (S ∩ past ⟨0, hM⟩).Nonempty) {p : Fin M → α × ℝ}
    (hp : p ∈ nestedRevenueStatePaths r past)
    (hunblocked : ∀ m : Fin M, (m, p m) ∉ nestedRevenueBlockedVertices r past S)
    (m : Fin M) :
    minConsistentRevenue r past (statePathToTuple p) (S ∩ past m) ≤ (p m).2 := by
  have hsel : statePathToTuple p ∈ consistentChoiceTuples past :=
    statePathToTuple_mem_consistentChoiceTuples hnest hp
  rw [mem_nestedRevenueStatePaths] at hp
  obtain ⟨k, hk⟩ := m
  induction k with
  | zero =>
    let m₀ : Fin M := ⟨0, hk⟩
    have hv₀ : (m₀, p m₀) ∈ nestedRevenueStateVertices r past := hp.1 m₀
    have hnb₀ : (m₀, p m₀) ∉ nestedRevenueBlockedVertices r past S := hunblocked m₀
    have hrec := minConsistentRevenue_nested_rec r hnest hM hS1 hsel m₀
    by_cases hsm₀ : statePathToTuple p m₀ ∈ S
    · rw [hrec, ite_eq_left hsm₀]
      have hiB : (p m₀).1 ∈ freshAssortmentBlock past m₀ := by
        rw [show m₀ = ⟨0, hM⟩ from Fin.ext rfl, freshAssortmentBlock_zero past hM]
        exact (mem_nestedRevenueStateVertices.mp hv₀).1
      by_contra hne
      have hne_val : (p m₀).2 ≠ r (p m₀).1 := ne_of_lt (not_le.mp hne)
      exact hnb₀ (mem_nestedRevenueBlockedVertices.mpr ⟨hv₀, Or.inl ⟨hsm₀, hiB, hne_val⟩⟩)
    · rw [hrec, ite_eq_right hsm₀, dite_eq_left rfl]
      obtain ⟨_, j, hj0, hrj⟩ := mem_nestedRevenueStateVertices.mp hv₀
      have hjB : j ∈ freshAssortmentBlock past m₀ := by
        rwa [show m₀ = ⟨0, hM⟩ from Fin.ext rfl, freshAssortmentBlock_zero past hM]
      have hjS : j ∈ S := by
        by_contra hjnotS
        exact hnb₀ (mem_nestedRevenueBlockedVertices.mpr
          ⟨hv₀, Or.inr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hjB, hjnotS⟩,
            hrj⟩))⟩)
      rw [← hrj]
      exact Finset.min'_le _ (r j) (Finset.mem_image_of_mem r (Finset.mem_inter.mpr ⟨hjB, hjS⟩))
  | succ k ih =>
    let m : Fin M := ⟨k + 1, hk⟩
    let m_prev : Fin M := ⟨k, by omega⟩
    have hih : minConsistentRevenue r past (statePathToTuple p) (S ∩ past m_prev) ≤ (p m_prev).2 :=
      ih (by omega)
    have hv : (m, p m) ∈ nestedRevenueStateVertices r past := hp.1 m
    have he : ((m_prev, p m_prev), (m, p m)) ∈ nestedRevenueStateEdges r past := hp.2 m_prev hk
    have hnb : (m, p m) ∉ nestedRevenueBlockedVertices r past S := hunblocked m
    have hrec := minConsistentRevenue_nested_rec r hnest hM hS1 hsel m
    have hprev_eq : (⟨m.val - 1, by omega⟩ : Fin M) = m_prev := by ext; simp [m, m_prev]
    by_cases hsm : statePathToTuple p m ∈ S
    · rw [hrec, ite_eq_left hsm]
      by_cases hiB : (p m).1 ∈ freshAssortmentBlock past m
      · by_contra hne
        have hne_val : (p m).2 ≠ r (p m).1 := ne_of_lt (not_le.mp hne)
        exact hnb (mem_nestedRevenueBlockedVertices.mpr ⟨hv, Or.inl ⟨hsm, hiB, hne_val⟩⟩)
      · have h_ins_i := (mem_nestedRevenueStateEdges.mp he).2.2.2.1
        have hi_eq : (p m).1 = (p m_prev).1 :=
          (Finset.mem_insert.mp h_ins_i).resolve_right hiB
        have h_not_im : (p m).2 ∉ (freshAssortmentBlock past m).image r := fun him ↦
          hnb (mem_nestedRevenueBlockedVertices.mpr ⟨hv, Or.inr (Or.inl ⟨hsm, hiB, him⟩)⟩)
        have h_ins_k := (mem_nestedRevenueStateEdges.mp he).2.2.2.2
        have hk_eq : (p m).2 = (p m_prev).2 :=
          (Finset.mem_insert.mp h_ins_k).resolve_right h_not_im
        have hsm_prev : statePathToTuple p m_prev ∈ S := by
          simpa [statePathToTuple, hi_eq] using hsm
        rw [minConsistentRevenue_eq_of_mem_assortment r hsel hsm_prev] at hih
        change r (p m).1 ≤ (p m).2
        rw [hi_eq, hk_eq]
        exact hih
    · rw [hrec, ite_eq_right hsm, dite_eq_right (by simp [m]), hprev_eq]
      have h_not_im : (p m).2 ∉ (freshAssortmentBlock past m \ S).image r := fun him ↦
        hnb (mem_nestedRevenueBlockedVertices.mpr ⟨hv, Or.inr (Or.inr him)⟩)
      have h_ins_k := (mem_nestedRevenueStateEdges.mp he).2.2.2.2
      rcases Finset.mem_insert.mp h_ins_k with hk_eq | hk_im
      · rw [hk_eq]
        split_ifs with hB
        · exact min_le_of_right_le hih
        · exact hih
      · obtain ⟨j, hjB, hrj⟩ := Finset.mem_image.mp hk_im
        have hjS : j ∈ S := by
          by_contra hjnotS
          exact h_not_im (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hjB, hjnotS⟩, hrj⟩)
        have hB : (freshAssortmentBlock past m ∩ S).Nonempty := ⟨j, Finset.mem_inter.mpr ⟨hjB, hjS⟩⟩
        rw [dite_eq_left hB]
        refine min_le_of_left_le ?_
        rw [← hrj]
        exact Finset.min'_le _ (r j) (Finset.mem_image_of_mem r (Finset.mem_inter.mpr ⟨hjB, hjS⟩))

/-- Terminal specialization of `minConsistentRevenue_le_statePath_stage` at stage `M - 1` when
`past ⟨M - 1, _⟩ = Finset.univ`. -/
theorem minConsistentRevenue_le_statePath_end {r : α → ℝ}
    {past : Fin M → Finset α} (hnest : IsNestedAssortmentFamily past) (hM : 0 < M)
    (hpast_univ : past ⟨M - 1, by omega⟩ = Finset.univ)
    {S : Finset α} (hS1 : (S ∩ past ⟨0, hM⟩).Nonempty) {p : Fin M → α × ℝ}
    (hp : p ∈ nestedRevenueStatePaths r past)
    (hunblocked : ∀ m : Fin M, (m, p m) ∉ nestedRevenueBlockedVertices r past S) :
    minConsistentRevenue r past (statePathToTuple p) S ≤ (p ⟨M - 1, by omega⟩).2 := by
  have h := minConsistentRevenue_le_statePath_stage hnest hM hS1 hp hunblocked
    ⟨M - 1, by omega⟩
  rwa [hpast_univ, Finset.inter_univ] at h

end PathTupleBridge

end Optimization
