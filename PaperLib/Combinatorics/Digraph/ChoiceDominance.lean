/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Probability.Decision.DiscreteChoice.RankingChoice

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Choice Dominance Digraphs, Reachability, and Minimum Consistent Revenue

This module develops the directed-graph representation of consistent choice tuples across a finite
family of historical assortments `(past m)_{m : ι}` over a finite linearly ordered alternative set
`α`:

1. **Choice dominance digraph (`ProbabilityTheory.choiceDominanceDigraph`)**: for a selection
   tuple `sel : ι → α`, the loopless directed graph on `α` with directed arcs `j → sel m` for every
   `m : ι` and every alternative `j ∈ past m \ {sel m}`, encoding the dominance constraint
   `σ (sel m) < σ j`. Every positive-length directed path terminates at some `sel m`.
2. **Acyclicity and reachability characterizations**:
   - `ProbabilityTheory.isAcyclic_choiceDominanceDigraph_iff_nonempty_tupleRankings` and
     `ProbabilityTheory.mem_consistentChoiceTuples_iff_isAcyclic`: when `∀ m, sel m ∈ past m`, the
     tuple `sel` is consistent with at least one permutation if and only if
     `choiceDominanceDigraph past sel` is acyclic.
   - `ProbabilityTheory.exists_mem_tupleRankings_lt_iff` and
     `ProbabilityTheory.exists_mem_tupleRankings_lt_iff_not_transGen`: for a consistent tuple
     `sel` and alternatives `i, j : α`, there exists `σ ∈ tupleRankings past sel` with
     `σ i < σ j` if and only if `i ≠ j` and `j` is not reachable from `i` via a positive-length
     directed path.
   - `ProbabilityTheory.exists_mem_tupleRankings_inter_topChoice_iff`: for a consistent tuple `sel`
     and `i ∈ S`, some `σ ∈ tupleRankings past sel` chooses `i` first in `S` if and only if no
     `j ∈ S` is reachable from `i`.
3. **Non-reachable set and minimum consistent revenue (`ProbabilityTheory.nonReachableSet`,
   `ProbabilityTheory.minConsistentRevenue`)**: equivalence between the choice-set intersection
   `consistentTopChoices past sel S` and `S ∩ nonReachableSet past sel S`, together with the
   graphical `Finset.inf'` reformulation
   `ProbabilityTheory.minConsistentRevenue_eq_inf'_nonReachableSet`.
4. **Non-vacuity witnesses on `Fin 3`**: three-assortment consistent vs. cyclic tuple witnesses
   together with an explicit minimum consistent revenue evaluation.

## Main declarations

* `ProbabilityTheory.choiceDominanceDigraph`, `ProbabilityTheory.choiceDominanceDigraph_adj`,
  `ProbabilityTheory.isLoopless_choiceDominanceDigraph`,
  `ProbabilityTheory.exists_eq_sel_of_transGen_choiceDominanceDigraph`
* `ProbabilityTheory.exists_perm_lt_of_isAcyclic`,
  `ProbabilityTheory.isAcyclic_choiceDominanceDigraph_iff_nonempty_tupleRankings`,
  `ProbabilityTheory.mem_consistentChoiceTuples_iff_isAcyclic`
* `ProbabilityTheory.exists_mem_tupleRankings_lt_iff`,
  `ProbabilityTheory.exists_mem_tupleRankings_lt_iff_not_transGen`,
  `ProbabilityTheory.exists_mem_tupleRankings_inter_topChoice_iff`
* `ProbabilityTheory.nonReachableSet`, `ProbabilityTheory.consistentTopChoices`,
  `ProbabilityTheory.consistentTopChoices_eq_inter_nonReachableSet`,
  `ProbabilityTheory.minConsistentRevenue`,
  `ProbabilityTheory.minConsistentRevenue_eq_inf'_nonReachableSet`
* `ProbabilityTheory.choiceDominance_fin3_witness`
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Choice Dominance Digraph -/

section ChoiceDominanceDigraph

variable {α ι : Type*}

/-- The choice dominance digraph `choiceDominanceDigraph past sel` on `α`, having a directed arc
from `j` to `k` whenever there exists `m : ι` with `j ∈ past m`, `j ≠ sel m`, and `k = sel m`.
-/
def choiceDominanceDigraph (past : ι → Finset α) (sel : ι → α) : Digraph α where
  Adj j k := ∃ m : ι, j ∈ past m ∧ j ≠ sel m ∧ k = sel m

/-- Definitional unfolding of `ProbabilityTheory.choiceDominanceDigraph`. -/
theorem choiceDominanceDigraph_def (past : ι → Finset α) (sel : ι → α) :
    choiceDominanceDigraph past sel = ⟨fun j k ↦ ∃ m : ι, j ∈ past m ∧ j ≠ sel m ∧ k = sel m⟩ :=
  rfl

/-- Adjacency characterization for `ProbabilityTheory.choiceDominanceDigraph`. -/
@[simp, grind =]
theorem choiceDominanceDigraph_adj (past : ι → Finset α) (sel : ι → α) (j k : α) :
    (choiceDominanceDigraph past sel).Adj j k ↔
      ∃ m : ι, j ∈ past m ∧ j ≠ sel m ∧ k = sel m :=
  Iff.rfl

/-- Every choice dominance digraph is loopless. -/
theorem isLoopless_choiceDominanceDigraph (past : ι → Finset α) (sel : ι → α) :
    (choiceDominanceDigraph past sel).IsLoopless := by
  intro j ⟨m, _, hne, heq⟩
  exact hne heq

/-- Any arc `(i, j)` in `choiceDominanceDigraph past sel` ends at `sel m` for some `m : ι`. -/
theorem exists_eq_sel_of_choiceDominanceDigraph_adj {past : ι → Finset α} {sel : ι → α}
    {i j : α} (hadj : (choiceDominanceDigraph past sel).Adj i j) : ∃ m : ι, j = sel m :=
  let ⟨m, _, _, hm⟩ := hadj; ⟨m, hm⟩

/-- Any vertex `j` reachable from `i` via a positive-length directed walk in
`choiceDominanceDigraph past sel` must equal `sel m` for some `m : ι`. -/
theorem exists_eq_sel_of_transGen_choiceDominanceDigraph {past : ι → Finset α} {sel : ι → α}
    {i j : α} (h : Relation.TransGen (choiceDominanceDigraph past sel).Adj i j) :
    ∃ m : ι, j = sel m := by
  obtain ⟨_, _, hadj⟩ := Relation.TransGen.tail'_iff.mp h
  exact exists_eq_sel_of_choiceDominanceDigraph_adj hadj

/-- Every vertex outside `Set.range sel` has no incoming arcs (is a source) in
`choiceDominanceDigraph past sel`. -/
theorem isSource_choiceDominanceDigraph_of_notMem_range {past : ι → Finset α} {sel : ι → α}
    {j : α} (hj : j ∉ Set.range sel) :
    (choiceDominanceDigraph past sel).IsSource j := by
  intro i hadj
  obtain ⟨m, hm⟩ := exists_eq_sel_of_choiceDominanceDigraph_adj hadj
  exact hj ⟨m, hm.symm⟩

/-- No vertex outside `Set.range sel` is reachable via a positive-length directed walk in
`choiceDominanceDigraph past sel`. -/
theorem not_transGen_choiceDominanceDigraph_of_notMem_range {past : ι → Finset α} {sel : ι → α}
    {i j : α} (hj : j ∉ Set.range sel) :
    ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj i j :=
  fun h ↦ let ⟨m, hm⟩ := exists_eq_sel_of_transGen_choiceDominanceDigraph h; hj ⟨m, hm.symm⟩

end ChoiceDominanceDigraph

/-! ### 2. Acyclicity, Topological Rankings, and Reachability -/

section AcyclicityAndReachability

/-- Adding arcs `(j, i)` into a fixed vertex `i` from vertices `j ∈ S \ {i}` preserves acyclicity
of a digraph `D` whenever no vertex in `S` is reachable from `i` in `D`. -/
private theorem isAcyclic_sup_target_of_not_transGen {α : Type*} {D : Digraph α}
    (hD : D.IsAcyclic) (S : Finset α) (i : α)
    (hno : ∀ j ∈ S, ¬ Relation.TransGen D.Adj i j) :
    (D ⊔ ⟨fun u v ↦ u ∈ S ∧ u ≠ i ∧ v = i⟩).IsAcyclic := by
  let E : Digraph α := ⟨fun u v ↦ u ∈ S ∧ u ≠ i ∧ v = i⟩
  have hsplit : ∀ {x y : α}, Relation.TransGen (D ⊔ E).Adj x y →
      Relation.TransGen D.Adj x y ∨
        ∃ j ∈ S, j ≠ i ∧ Relation.ReflTransGen D.Adj x j ∧ Relation.ReflTransGen D.Adj i y := by
    intro x y hxy
    induction hxy with
    | single hadj =>
      rcases hadj with hadj | ⟨hxS, hxne, rfl⟩
      · exact Or.inl (.single hadj)
      · exact Or.inr ⟨_, hxS, hxne, .refl, .refl⟩
    | @tail z y _ hadj ih =>
      rcases ih with hxz | ⟨j, hjS, hjne, hxj, hiz⟩
      · rcases hadj with hadj | ⟨hzS, hzne, rfl⟩
        · exact Or.inl (hxz.tail hadj)
        · exact Or.inr ⟨z, hzS, hzne, hxz.to_reflTransGen, .refl⟩
      · rcases hadj with hadj | ⟨_, _, rfl⟩
        · exact Or.inr ⟨j, hjS, hjne, hxj, hiz.tail hadj⟩
        · exact Or.inr ⟨j, hjS, hjne, hxj, .refl⟩
  intro v hv
  rcases hsplit hv with hvv | ⟨j, hjS, hjne, hvj, hiv⟩
  · exact hD v hvv
  · have hij : Relation.ReflTransGen D.Adj i j := hiv.trans hvj
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hij with heq | htr
    · exact hjne heq
    · exact hno j hjS htr

/-- Every acyclic digraph `D` on a finite linearly ordered type `α` admits a permutation
`σ : Equiv.Perm α` ordering every arc strictly downward (`D.Adj u v → σ v < σ u`). -/
theorem exists_perm_lt_of_isAcyclic {α : Type*} [Finite α] [LinearOrder α] {D : Digraph α}
    (hD : D.IsAcyclic) :
    ∃ σ : Equiv.Perm α, ∀ ⦃u v : α⦄, D.Adj u v → σ v < σ u := by
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨π, hπ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD.reverse
  let e : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  refine ⟨π.trans e.toEquiv, fun u v huv ↦ ?_⟩
  change e (π v) < e (π u)
  exact e.lt_iff_lt.mpr (hπ (Digraph.reverse_adj D v u |>.mpr huv))

variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]

/-- Under any ranking `σ ∈ tupleRankings past sel`, every arc `(u, v)` of
`choiceDominanceDigraph past sel` satisfies `σ v < σ u`. -/
theorem lt_of_choiceDominanceDigraph_adj_of_mem_tupleRankings {past : ι → Finset α}
    {sel : ι → α} {σ : Equiv.Perm α} (hσ : σ ∈ tupleRankings past sel) {u v : α}
    (huv : (choiceDominanceDigraph past sel).Adj u v) :
    σ v < σ u := by
  rw [choiceDominanceDigraph_adj] at huv
  obtain ⟨m, hu, hne, rfl⟩ := huv
  exact (mem_topChoiceFinset_iff_lt.mp (mem_tupleRankings.mp hσ m)).2 u hu hne

/-- Under any ranking `σ ∈ tupleRankings past sel`, positive-length reachability `i →⁺ j` in
`choiceDominanceDigraph past sel` implies `σ j < σ i`. -/
theorem lt_of_transGen_choiceDominanceDigraph_of_mem_tupleRankings {past : ι → Finset α}
    {sel : ι → α} {σ : Equiv.Perm α} (hσ : σ ∈ tupleRankings past sel) {i j : α}
    (hij : Relation.TransGen (choiceDominanceDigraph past sel).Adj i j) :
    σ j < σ i := by
  induction hij with
  | single hadj => exact lt_of_choiceDominanceDigraph_adj_of_mem_tupleRankings hσ hadj
  | tail _ hadj ih =>
    exact (lt_of_choiceDominanceDigraph_adj_of_mem_tupleRankings hσ hadj).trans ih

/-- Every choice tuple admitting at least one consistent ranking yields an acyclic choice
dominance digraph. -/
theorem isAcyclic_choiceDominanceDigraph_of_nonempty_tupleRankings {past : ι → Finset α}
    {sel : ι → α} (hsel : (tupleRankings past sel).Nonempty) :
    (choiceDominanceDigraph past sel).IsAcyclic := by
  obtain ⟨σ, hσ⟩ := hsel
  intro v hvv
  exact lt_irrefl (σ v) (lt_of_transGen_choiceDominanceDigraph_of_mem_tupleRankings hσ hvv)

/-- A choice tuple `sel` with `∀ m, sel m ∈ past m` admits a consistent ranking if and only if
`choiceDominanceDigraph past sel` is acyclic. -/
theorem isAcyclic_choiceDominanceDigraph_iff_nonempty_tupleRankings {past : ι → Finset α}
    {sel : ι → α} (hmem : ∀ m : ι, sel m ∈ past m) :
    (choiceDominanceDigraph past sel).IsAcyclic ↔ (tupleRankings past sel).Nonempty := by
  refine ⟨fun hacyc ↦ ?_, isAcyclic_choiceDominanceDigraph_of_nonempty_tupleRankings⟩
  obtain ⟨σ, hσ⟩ := exists_perm_lt_of_isAcyclic hacyc
  refine ⟨σ, mem_tupleRankings.mpr fun m ↦ mem_topChoiceFinset_iff_lt.mpr ⟨hmem m, ?_⟩⟩
  intro j hj hne
  exact hσ ((choiceDominanceDigraph_adj past sel j (sel m)).mpr ⟨m, hj, hne, rfl⟩)

/-- Membership in `consistentChoiceTuples past` holds if and only if `∀ m, sel m ∈ past m` and
`choiceDominanceDigraph past sel` is acyclic. -/
theorem mem_consistentChoiceTuples_iff_isAcyclic [DecidableEq ι] {past : ι → Finset α}
    {sel : ι → α} :
    sel ∈ consistentChoiceTuples past ↔
      (∀ m : ι, sel m ∈ past m) ∧ (choiceDominanceDigraph past sel).IsAcyclic := by
  rw [mem_consistentChoiceTuples]
  exact ⟨fun ⟨hmem, hne⟩ ↦ ⟨hmem, isAcyclic_choiceDominanceDigraph_of_nonempty_tupleRankings hne⟩,
    fun ⟨hmem, hacyc⟩ ↦ ⟨hmem, (isAcyclic_choiceDominanceDigraph_iff_nonempty_tupleRankings
      hmem).mp hacyc⟩⟩

/-- For a consistent choice tuple `sel` and alternatives `i, j : α`, there exists
`σ ∈ tupleRankings past sel` with `σ i < σ j` if and only if `i ≠ j` and `j` is not reachable from
`i` in `choiceDominanceDigraph past sel`. -/
theorem exists_mem_tupleRankings_lt_iff {past : ι → Finset α} {sel : ι → α}
    (hsel : (tupleRankings past sel).Nonempty) (i j : α) :
    (∃ σ ∈ tupleRankings past sel, σ i < σ j) ↔
      i ≠ j ∧ ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj i j := by
  obtain ⟨σ₀, hσ₀⟩ := hsel
  have hmem : ∀ m : ι, sel m ∈ past m :=
    fun m ↦ (mem_topChoiceFinset.mp (mem_tupleRankings.mp hσ₀ m)).1
  have hacyc : (choiceDominanceDigraph past sel).IsAcyclic :=
    isAcyclic_choiceDominanceDigraph_of_nonempty_tupleRankings ⟨σ₀, hσ₀⟩
  constructor
  · rintro ⟨σ, hσ, hlt⟩
    refine ⟨fun heq ↦ lt_irrefl (σ i) (heq ▸ hlt), fun hij ↦ ?_⟩
    exact lt_asymm hlt (lt_of_transGen_choiceDominanceDigraph_of_mem_tupleRankings hσ hij)
  · rintro ⟨hne, hno⟩
    have hno' : ∀ u ∈ ({j} : Finset α),
        ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj i u := by
      simpa using hno
    have hacyc' := isAcyclic_sup_target_of_not_transGen hacyc ({j} : Finset α) i hno'
    obtain ⟨σ, hσ⟩ := exists_perm_lt_of_isAcyclic hacyc'
    refine ⟨σ, mem_tupleRankings.mpr fun m ↦ mem_topChoiceFinset_iff_lt.mpr ⟨hmem m, ?_⟩, ?_⟩
    · intro u hu hune
      exact hσ (Or.inl ((choiceDominanceDigraph_adj past sel u (sel m)).mpr ⟨m, hu, hune, rfl⟩))
    · exact hσ (Or.inr ⟨Finset.mem_singleton_self j, hne.symm, rfl⟩)

/-- For distinct alternatives `i ≠ j` and a consistent tuple `sel`, there exists
`σ ∈ tupleRankings past sel` preferring `i` over `j` if and only if `j` is not reachable from
`i` in `choiceDominanceDigraph past sel`. -/
theorem exists_mem_tupleRankings_lt_iff_not_transGen {past : ι → Finset α} {sel : ι → α}
    (hsel : (tupleRankings past sel).Nonempty) {i j : α} (hne : i ≠ j) :
    (∃ σ ∈ tupleRankings past sel, σ i < σ j) ↔
      ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj i j := by
  rw [exists_mem_tupleRankings_lt_iff hsel i j]
  exact and_iff_right hne

/-- For a consistent tuple `sel` and an alternative `i ∈ S`, there exists a ranking
`σ ∈ tupleRankings past sel` choosing `i` first in `S` if and only if no alternative `j ∈ S` is
reachable from `i` via a positive-length walk in `choiceDominanceDigraph past sel`. -/
theorem exists_mem_tupleRankings_inter_topChoice_iff {past : ι → Finset α} {sel : ι → α}
    (hsel : (tupleRankings past sel).Nonempty) {S : Finset α} {i : α} (hi : i ∈ S) :
    (tupleRankings past sel ∩ topChoiceFinset S i).Nonempty ↔
      ∀ j ∈ S, ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj i j := by
  obtain ⟨σ₀, hσ₀⟩ := hsel
  have hmem : ∀ m : ι, sel m ∈ past m :=
    fun m ↦ (mem_topChoiceFinset.mp (mem_tupleRankings.mp hσ₀ m)).1
  have hacyc : (choiceDominanceDigraph past sel).IsAcyclic :=
    isAcyclic_choiceDominanceDigraph_of_nonempty_tupleRankings ⟨σ₀, hσ₀⟩
  constructor
  · rintro ⟨σ, hσ⟩ j hj hij
    rw [Finset.mem_inter] at hσ
    have hle : σ i ≤ σ j := (mem_topChoiceFinset.mp hσ.2).2 j hj
    have hlt : σ j < σ i := lt_of_transGen_choiceDominanceDigraph_of_mem_tupleRankings hσ.1 hij
    exact not_le_of_gt hlt hle
  · intro hno
    have hacyc' := isAcyclic_sup_target_of_not_transGen hacyc S i hno
    obtain ⟨σ, hσ⟩ := exists_perm_lt_of_isAcyclic hacyc'
    refine ⟨σ, Finset.mem_inter.mpr ⟨mem_tupleRankings.mpr fun m ↦
        mem_topChoiceFinset_iff_lt.mpr ⟨hmem m, fun u hu hune ↦ ?_⟩,
        mem_topChoiceFinset_iff_lt.mpr ⟨hi, fun j hj hjne ↦ ?_⟩⟩⟩
    · exact hσ (Or.inl ((choiceDominanceDigraph_adj past sel u (sel m)).mpr ⟨m, hu, hune, rfl⟩))
    · exact hσ (Or.inr ⟨hj, hjne, rfl⟩)

end AcyclicityAndReachability

/-! ### 3. Non-Reachable Sets and Minimum Consistent Revenue -/

section NonReachable

variable {α ι : Type*} [Fintype α]

/-- Set of alternatives `i : α` from which no selected product `sel m ∈ S` is reachable via a
positive-length directed walk in `choiceDominanceDigraph past sel`. -/
noncomputable def nonReachableSet (past : ι → Finset α) (sel : ι → α)
    (S : Finset α) : Finset α :=
  @Finset.filter α (fun i ↦
    ∀ m : ι, sel m ∈ S → ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj i (sel m))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `ProbabilityTheory.nonReachableSet`. -/
theorem nonReachableSet_def (past : ι → Finset α) (sel : ι → α) (S : Finset α) :
    nonReachableSet past sel S =
      @Finset.filter α (fun i ↦
        ∀ m : ι, sel m ∈ S → ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj i (sel m))
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `ProbabilityTheory.nonReachableSet`. -/
@[simp, grind =]
theorem mem_nonReachableSet {past : ι → Finset α} {sel : ι → α} {S : Finset α} {i : α} :
    i ∈ nonReachableSet past sel S ↔
      ∀ m : ι, sel m ∈ S →
        ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj i (sel m) := by
  rw [nonReachableSet_def]
  simp

/-- Equivalent characterization of `ProbabilityTheory.nonReachableSet` over all `j ∈ S` using the
fact that only vertices `sel m` have incoming arcs. -/
theorem mem_nonReachableSet_iff_forall_not_transGen {past : ι → Finset α} {sel : ι → α}
    {S : Finset α} {i : α} :
    i ∈ nonReachableSet past sel S ↔
      ∀ j ∈ S, ¬ Relation.TransGen (choiceDominanceDigraph past sel).Adj i j := by
  rw [mem_nonReachableSet]
  refine ⟨fun h j hj htr ↦ ?_, fun h m hm htr ↦ h (sel m) hm htr⟩
  obtain ⟨m, rfl⟩ := exists_eq_sel_of_transGen_choiceDominanceDigraph htr
  exact h m hj htr

end NonReachable

section MinConsistentRevenue

variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]

/-- Set of alternatives `i ∈ S` that can be the top choice in `S` under at least one ranking
consistent with `tupleRankings past sel`. -/
noncomputable def consistentTopChoices (past : ι → Finset α) (sel : ι → α)
    (S : Finset α) : Finset α :=
  @Finset.filter α (fun i ↦ (tupleRankings past sel ∩ topChoiceFinset S i).Nonempty)
    (Classical.decPred _) S

/-- Definitional unfolding of `ProbabilityTheory.consistentTopChoices`. -/
theorem consistentTopChoices_def (past : ι → Finset α) (sel : ι → α) (S : Finset α) :
    consistentTopChoices past sel S =
      @Finset.filter α (fun i ↦ (tupleRankings past sel ∩ topChoiceFinset S i).Nonempty)
        (Classical.decPred _) S :=
  rfl

/-- Membership characterization for `ProbabilityTheory.consistentTopChoices`. -/
@[simp, grind =]
theorem mem_consistentTopChoices {past : ι → Finset α} {sel : ι → α} {S : Finset α} {i : α} :
    i ∈ consistentTopChoices past sel S ↔
      i ∈ S ∧ (tupleRankings past sel ∩ topChoiceFinset S i).Nonempty := by
  rw [consistentTopChoices_def]
  simp

/-- Every element of `consistentTopChoices past sel S` belongs to `S`. -/
theorem consistentTopChoices_subset (past : ι → Finset α) (sel : ι → α) (S : Finset α) :
    consistentTopChoices past sel S ⊆ S := by
  intro i hi
  exact (mem_consistentTopChoices.mp hi).1

/-- Graphical identification: for any consistent choice tuple `sel`, the set of achievable top
choices in `S` equals `S ∩ nonReachableSet past sel S`. -/
theorem consistentTopChoices_eq_inter_nonReachableSet {past : ι → Finset α} {sel : ι → α}
    (hsel : (tupleRankings past sel).Nonempty) (S : Finset α) :
    consistentTopChoices past sel S = S ∩ nonReachableSet past sel S := by
  ext i
  simp only [mem_consistentTopChoices, Finset.mem_inter,
    mem_nonReachableSet_iff_forall_not_transGen]
  exact and_congr_right fun hi ↦ exists_mem_tupleRankings_inter_topChoice_iff hsel hi

/-- For any consistent tuple `sel` and nonempty assortment `S`, at least one alternative in `S` can
be chosen first under `tupleRankings past sel`. -/
theorem consistentTopChoices_nonempty {past : ι → Finset α} {sel : ι → α}
    (hsel : (tupleRankings past sel).Nonempty) {S : Finset α} (hS : S.Nonempty) :
    (consistentTopChoices past sel S).Nonempty := by
  obtain ⟨σ, hσ⟩ := hsel
  have hmem : σ ∈ S.biUnion (topChoiceFinset S) := by
    rw [biUnion_topChoiceFinset hS]
    exact Finset.mem_univ σ
  obtain ⟨i, hi, htop⟩ := Finset.mem_biUnion.mp hmem
  exact ⟨i, mem_consistentTopChoices.mpr ⟨hi, ⟨σ, Finset.mem_inter.mpr ⟨hσ, htop⟩⟩⟩⟩

/-- For any consistent tuple `sel` and nonempty assortment `S`, the intersection
`S ∩ nonReachableSet past sel S` is nonempty. -/
theorem inter_nonReachableSet_nonempty {past : ι → Finset α} {sel : ι → α}
    (hsel : (tupleRankings past sel).Nonempty) {S : Finset α} (hS : S.Nonempty) :
    (S ∩ nonReachableSet past sel S).Nonempty := by
  rw [← consistentTopChoices_eq_inter_nonReachableSet hsel]
  exact consistentTopChoices_nonempty hsel hS

/-- Minimum revenue `ρ_{i₁⋯i_M}(S)` across alternatives `i ∈ S` that can be top-ranked in `S`
by some permutation consistent with `sel`, returning `0` when no such alternative exists. -/
noncomputable def minConsistentRevenue (r : α → ℝ) (past : ι → Finset α) (sel : ι → α)
    (S : Finset α) : ℝ :=
  @dite ℝ (consistentTopChoices past sel S).Nonempty (Classical.propDecidable _)
    (fun h ↦ (consistentTopChoices past sel S).inf' h r) (fun _ ↦ 0)

/-- Definitional unfolding of `ProbabilityTheory.minConsistentRevenue`. -/
theorem minConsistentRevenue_def (r : α → ℝ) (past : ι → Finset α) (sel : ι → α) (S : Finset α) :
    minConsistentRevenue r past sel S =
      @dite ℝ (consistentTopChoices past sel S).Nonempty (Classical.propDecidable _)
        (fun h ↦ (consistentTopChoices past sel S).inf' h r) (fun _ ↦ 0) :=
  rfl

/-- Evaluation of `ProbabilityTheory.minConsistentRevenue` as `Finset.inf'` whenever
`consistentTopChoices past sel S` is nonempty. -/
theorem minConsistentRevenue_eq_inf' (r : α → ℝ) (past : ι → Finset α) (sel : ι → α)
    (S : Finset α) (h : (consistentTopChoices past sel S).Nonempty) :
    minConsistentRevenue r past sel S = (consistentTopChoices past sel S).inf' h r := by
  rw [minConsistentRevenue_def]
  split_ifs
  rfl

/-- Graphical reformulation of `ProbabilityTheory.minConsistentRevenue`: for any consistent choice
tuple `sel` and nonempty assortment `S`, `minConsistentRevenue r past sel S` equals the minimum of
`r` over `S ∩ nonReachableSet past sel S`. -/
theorem minConsistentRevenue_eq_inf'_nonReachableSet (r : α → ℝ) {past : ι → Finset α}
    {sel : ι → α} (hsel : (tupleRankings past sel).Nonempty) {S : Finset α} (hS : S.Nonempty) :
    minConsistentRevenue r past sel S =
      (S ∩ nonReachableSet past sel S).inf' (inter_nonReachableSet_nonempty hsel hS) r := by
  have h1 : (consistentTopChoices past sel S).Nonempty := consistentTopChoices_nonempty hsel hS
  rw [minConsistentRevenue_eq_inf' r past sel S h1]
  congr 1
  exact consistentTopChoices_eq_inter_nonReachableSet hsel S

/-- Any ranking `σ ∈ tupleRankings past sel ∩ topChoiceFinset S i` satisfies
`minConsistentRevenue r past sel S ≤ r i`. -/
theorem minConsistentRevenue_le_of_mem (r : α → ℝ) {past : ι → Finset α} {sel : ι → α}
    {S : Finset α} {i : α} {σ : Equiv.Perm α}
    (hσ : σ ∈ tupleRankings past sel ∩ topChoiceFinset S i) :
    minConsistentRevenue r past sel S ≤ r i := by
  have hi : i ∈ S := (mem_topChoiceFinset.mp (Finset.mem_inter.mp hσ).2).1
  have hmem : i ∈ consistentTopChoices past sel S := mem_consistentTopChoices.mpr ⟨hi, ⟨σ, hσ⟩⟩
  rw [minConsistentRevenue_eq_inf' r past sel S ⟨i, hmem⟩]
  exact Finset.inf'_le r hmem

/-- When `consistentTopChoices past sel S` is nonempty, `minConsistentRevenue r past sel S` is
attained by some `i ∈ consistentTopChoices past sel S`. -/
theorem exists_mem_consistentTopChoices_r_eq_minConsistentRevenue (r : α → ℝ)
    {past : ι → Finset α} {sel : ι → α} {S : Finset α}
    (h : (consistentTopChoices past sel S).Nonempty) :
    ∃ i ∈ consistentTopChoices past sel S, r i = minConsistentRevenue r past sel S := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' h r
  exact ⟨i, hi, heq.symm.trans (minConsistentRevenue_eq_inf' r past sel S h).symm⟩

/-- Lower-bound characterization of `minConsistentRevenue r past sel S` over a consistent choice
tuple `sel` and nonempty assortment `S`. -/
theorem le_minConsistentRevenue_iff (r : α → ℝ) {past : ι → Finset α} {sel : ι → α}
    (hsel : (tupleRankings past sel).Nonempty) {S : Finset α} (hS : S.Nonempty) (c : ℝ) :
    c ≤ minConsistentRevenue r past sel S ↔
      ∀ i ∈ S ∩ nonReachableSet past sel S, c ≤ r i := by
  rw [minConsistentRevenue_eq_inf'_nonReachableSet r hsel hS, Finset.le_inf'_iff]

end MinConsistentRevenue

/-! ### 4. Non-Vacuity Witnesses on `Fin 3` -/

section Witnesses

/-- Three-assortment witness on `Fin 3` (`S₀ = {0, 1, 2}`, `S₁ = {0, 1}`, `S₂ = {0, 2}`): verifies
consistency of all five acyclic tuples, detects cyclic tuples outside `consistentChoiceTuples`, and
computes `minConsistentRevenue` via `nonReachableSet`. -/
theorem choiceDominance_fin3_witness :
    let past : Fin 3 → Finset (Fin 3) := ![{0, 1, 2}, {0, 1}, {0, 2}]
    let r : Fin 3 → ℝ := ![0, 10, 20]
    (![(0 : Fin 3), 0, 0] ∈ consistentChoiceTuples past ∧
      ![(1 : Fin 3), 1, 0] ∈ consistentChoiceTuples past ∧
      ![(1 : Fin 3), 1, 2] ∈ consistentChoiceTuples past ∧
      ![(2 : Fin 3), 0, 2] ∈ consistentChoiceTuples past ∧
      ![(2 : Fin 3), 1, 2] ∈ consistentChoiceTuples past) ∧
      (![(0 : Fin 3), 1, 1] ∉ consistentChoiceTuples past ∧
       ![(2 : Fin 3), 1, 0] ∉ consistentChoiceTuples past) ∧
      minConsistentRevenue r past ![1, 1, 0] ({0, 2} : Finset (Fin 3)) = 0 := by
  intro past r
  have hcons : ∀ (sel : Fin 3 → Fin 3) (σ : Equiv.Perm (Fin 3)),
      (∀ m : Fin 3, sel m ∈ past m) →
      (∀ m : Fin 3, ∀ j ∈ past m, σ (sel m) ≤ σ j) →
      sel ∈ consistentChoiceTuples past := by
    intro sel σ hm hle
    exact mem_consistentChoiceTuples.mpr
      ⟨hm, ⟨σ, mem_tupleRankings.mpr fun m ↦ mem_topChoiceFinset.mpr ⟨hm m, hle m⟩⟩⟩
  have h000 : ![(0 : Fin 3), 0, 0] ∈ consistentChoiceTuples past :=
    hcons _ 1 (by decide) (by decide)
  have h110 : ![(1 : Fin 3), 1, 0] ∈ consistentChoiceTuples past :=
    hcons _ (Equiv.swap (0 : Fin 3) 1) (by decide) (by decide)
  have h112 : ![(1 : Fin 3), 1, 2] ∈ consistentChoiceTuples past :=
    hcons _ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) (by decide) (by decide)
  have h202 : ![(2 : Fin 3), 0, 2] ∈ consistentChoiceTuples past :=
    hcons _ (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) (by decide) (by decide)
  have h212 : ![(2 : Fin 3), 1, 2] ∈ consistentChoiceTuples past :=
    hcons _ (Equiv.swap (0 : Fin 3) 2) (by decide) (by decide)
  have h011 : ![(0 : Fin 3), 1, 1] ∉ consistentChoiceTuples past := by
    intro hc
    have hm := (mem_consistentChoiceTuples.mp hc).1 2
    have hfalse : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := hm
    revert hfalse; decide
  have h210 : ![(2 : Fin 3), 1, 0] ∉ consistentChoiceTuples past := by
    intro hc
    obtain ⟨_, σ, hσ⟩ := mem_consistentChoiceTuples.mp hc
    have h20 : σ 2 ≤ σ 0 := (mem_topChoiceFinset.mp (mem_tupleRankings.mp hσ 0)).2 0 (by decide)
    have h02 : σ 0 ≤ σ 2 := (mem_topChoiceFinset.mp (mem_tupleRankings.mp hσ 2)).2 2 (by decide)
    exact absurd (σ.injective (le_antisymm h20 h02)) (by decide)
  have hrho : minConsistentRevenue r past ![1, 1, 0] ({0, 2} : Finset (Fin 3)) = 0 := by
    have htop0 : (tupleRankings past ![1, 1, 0] ∩
        topChoiceFinset ({0, 2} : Finset (Fin 3)) 0).Nonempty := by
      refine ⟨Equiv.swap (0 : Fin 3) 1, Finset.mem_inter.mpr ⟨mem_tupleRankings.mpr fun m ↦
        mem_topChoiceFinset.mpr ⟨?_, ?_⟩, mem_topChoiceFinset.mpr ⟨by simp, ?_⟩⟩⟩
      · fin_cases m <;> decide
      · fin_cases m <;> decide
      · decide
    have hno2 : ¬ (tupleRankings past ![1, 1, 0] ∩
        topChoiceFinset ({0, 2} : Finset (Fin 3)) 2).Nonempty := by
      rintro ⟨σ, hσ⟩
      rw [Finset.mem_inter] at hσ
      have h20 := (mem_topChoiceFinset.mp (mem_tupleRankings.mp hσ.1 2)).2 2 (by decide)
      have h02 := (mem_topChoiceFinset.mp hσ.2).2 0 (by decide)
      exact absurd (σ.injective (le_antisymm h20 h02)) (by decide)
    have hctc : consistentTopChoices past ![1, 1, 0] ({0, 2} : Finset (Fin 3)) = {0} := by
      ext i
      rw [mem_consistentTopChoices, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hne⟩
        rcases Finset.mem_insert.mp hi with rfl | hi2
        · rfl
        · rw [Finset.mem_singleton] at hi2
          subst hi2
          exact absurd hne hno2
      · rintro rfl
        exact ⟨by simp, htop0⟩
    have hne : (consistentTopChoices past ![1, 1, 0] ({0, 2} : Finset (Fin 3))).Nonempty := by
      rw [hctc]; exact ⟨0, by simp⟩
    rw [minConsistentRevenue_eq_inf' r past ![1, 1, 0] {0, 2} hne]
    have hmin : (consistentTopChoices past ![1, 1, 0] ({0, 2} : Finset (Fin 3))).inf' hne r =
        r 0 := by
      simp [hctc]
    rw [hmin]
    rfl
  exact ⟨⟨h000, h110, h112, h202, h212⟩, ⟨h011, h210⟩, hrho⟩

end Witnesses

end ProbabilityTheory
