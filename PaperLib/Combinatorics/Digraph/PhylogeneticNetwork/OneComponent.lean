module

public import PaperLib.Combinatorics.Digraph.PhylogeneticNetwork.Defs
public import PaperLib.Combinatorics.Digraph.PhylogeneticNetwork.Display
public import PaperLib.Combinatorics.Digraph.PhylogeneticNetwork.LineTree

/-!
# One-Component Tree-Child Networks for Supersequences

This module formalizes the one-component tree-child network `N(Q)` associated to a spanning
sequence `Q : List α` over a finite nonempty alphabet `α` with bottom leaf `none` (`Option α`):
uncontracted DAG `oneCompRawDigraph Q`, degree-2 suppression `oneComponentNetwork Q hspan`,
invariants (`IsTreeChild`, `hybridizationNumber`), and line-tree display equivalence with
`List.Sublist P Q`.

## Main definitions

- `PaperLib.PhylogeneticNetwork.OneCompRawVertex`, `PaperLib.PhylogeneticNetwork.oneCompRawAdj`,
  `PaperLib.PhylogeneticNetwork.oneCompRawDigraph`, `PaperLib.PhylogeneticNetwork.OneCompVertex`,
  `PaperLib.PhylogeneticNetwork.oneComponentNetwork`.

## Main results

- `PaperLib.PhylogeneticNetwork.oneCompRawDigraph_isAcyclic`,
  `PaperLib.PhylogeneticNetwork.oneComponentNetwork_isReticulate_iff`,
  `PaperLib.PhylogeneticNetwork.oneComponentNetwork_isTreeChild`,
  `PaperLib.PhylogeneticNetwork.oneComponentNetwork_hybridizationNumber`,
  `PaperLib.PhylogeneticNetwork.oneComponentNetwork_displays_lineTreeOfPerm_iff`,
  `PaperLib.PhylogeneticNetwork.oneComponentNetwork_displays_lineTree_iff`,
  `PaperLib.PhylogeneticNetwork.oneComponentNetwork_fin3_example`.

## References

- A. Dress, K. T. Huber, J. Koolen, V. Moulton, and A. Spillner, *Basic Phylogenetic
  Combinatorics*, Cambridge Univ. Press, 2011. DOI: `10.1017/cbo9781139019767`.
- M. Lothaire, *Combinatorics on Words*, Cambridge Univ. Press, 1997.
  DOI: `10.1017/cbo9780511566097`.
- G. Cardona, F. Rossello, and G. Valiente, *Comparison of tree-child phylogenetic networks*,
  IEEE/ACM Trans. Comput. Biol. Bioinform. **6** (2009), 552–569. DOI: `10.1109/tcbb.2007.70270`.
- G. Cardona and L. Zhang, *Counting and enumerating tree-child networks and their subclasses*,
  J. Comput. System Sci. **114** (2020), 84–104. DOI: `10.1016/j.jcss.2020.06.001`.
- P. Gambette, A. D. M. Gunawan, A. Labarre, S. Vialette, and L. Zhang, *Locating a tree in a
  phylogenetic network in quadratic time*, LNCS, Springer, 2015, pp. 96–107.
  DOI: `10.1007/978-3-319-16706-0_12`.
-/

public section

open Finset Function Relation

namespace PaperLib.PhylogeneticNetwork

section OneComponent

/-- Uncontracted vertex type `Unit ⊕ Fin m ⊕ α ⊕ Option α` for the one-component network:
root (`Unit`), spine nodes (`Fin m`), pre-leaf nodes (`α`), and taxon leaves (`Option α`). -/
abbrev OneCompRawVertex (α : Type*) (m : ℕ) := Unit ⊕ Fin m ⊕ α ⊕ Option α

/-- Directed adjacency relation for the uncontracted one-component DAG of a list `Q : List α`. -/
def oneCompRawAdj {α : Type*} (Q : List α)
    (u v : OneCompRawVertex α Q.length) : Prop :=
  (u = .inl () ∧ ∃ h : 0 < Q.length, v = .inr (.inl ⟨0, h⟩)) ∨
  (∃ i j : Fin Q.length, u = .inr (.inl i) ∧ v = .inr (.inl j) ∧ i.1 + 1 = j.1) ∨
  (∃ h : 0 < Q.length,
    u = .inr (.inl ⟨Q.length - 1, Nat.sub_lt h Nat.zero_lt_one⟩) ∧
      v = .inr (.inr (.inr none))) ∨
  (∃ i : Fin Q.length, u = .inr (.inl i) ∧ v = .inr (.inr (.inl Q[i]))) ∨
  (∃ a : α, u = .inr (.inr (.inl a)) ∧ v = .inr (.inr (.inr (some a))))

lemma oneCompRawAdj_def {α : Type*} (Q : List α) (u v : OneCompRawVertex α Q.length) :
    oneCompRawAdj Q u v =
      ((u = .inl () ∧ ∃ h : 0 < Q.length, v = .inr (.inl ⟨0, h⟩)) ∨
      (∃ i j : Fin Q.length, u = .inr (.inl i) ∧ v = .inr (.inl j) ∧ i.1 + 1 = j.1) ∨
      (∃ h : 0 < Q.length,
        u = .inr (.inl ⟨Q.length - 1, Nat.sub_lt h Nat.zero_lt_one⟩) ∧
          v = .inr (.inr (.inr none))) ∨
      (∃ i : Fin Q.length, u = .inr (.inl i) ∧ v = .inr (.inr (.inl Q[i]))) ∨
      (∃ a : α, u = .inr (.inr (.inl a)) ∧ v = .inr (.inr (.inr (some a))))) := by rfl

/-- The uncontracted one-component digraph associated to `Q : List α`. -/
def oneCompRawDigraph {α : Type*} (Q : List α) : Digraph (OneCompRawVertex α Q.length) where
  Adj := oneCompRawAdj Q

lemma oneCompRawDigraph_def {α : Type*} (Q : List α) :
    oneCompRawDigraph Q = ⟨oneCompRawAdj Q⟩ := by rfl

@[simp, grind =] theorem oneCompRawDigraph_adj {α : Type*} (Q : List α)
    (u v : OneCompRawVertex α Q.length) :
    (oneCompRawDigraph Q).Adj u v ↔ oneCompRawAdj Q u v := by rfl

private def oneCompRawRank {α : Type*} (Q : List α) : OneCompRawVertex α Q.length → ℕ
  | .inl () => 0
  | .inr (.inl i) => i.1 + 1
  | .inr (.inr (.inl _)) => Q.length + 1
  | .inr (.inr (.inr _)) => Q.length + 2

private lemma oneCompRawRank_lt_of_adj {α : Type*} {Q : List α}
    ⦃u v : OneCompRawVertex α Q.length⦄ (h : (oneCompRawDigraph Q).Adj u v) :
    oneCompRawRank Q u < oneCompRawRank Q v := by
  rcases h with ⟨rfl, _, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩ | ⟨_, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
    ⟨_, rfl, rfl⟩
  · exact Nat.zero_lt_succ 0
  · simp only [oneCompRawRank]; omega
  · simp only [oneCompRawRank]; omega
  · simp only [oneCompRawRank]; exact Nat.succ_lt_succ i.isLt
  · simp only [oneCompRawRank]; omega

private lemma oneCompRawRank_lt_of_transGen {α : Type*} {Q : List α}
    {u v : OneCompRawVertex α Q.length} (h : TransGen (oneCompRawDigraph Q).Adj u v) :
    oneCompRawRank Q u < oneCompRawRank Q v := by
  induction h with
  | single hadj => exact oneCompRawRank_lt_of_adj hadj
  | tail _ hadj ih => exact ih.trans (oneCompRawRank_lt_of_adj hadj)

/-- Strict rank acyclicity for `oneCompRawDigraph Q`. -/
theorem oneCompRawDigraph_isAcyclic {α : Type*} (Q : List α) :
    (oneCompRawDigraph Q).IsAcyclic := fun v hv ↦
  lt_irrefl (oneCompRawRank Q v) (oneCompRawRank_lt_of_transGen hv)

lemma length_pos_of_span {α : Type*} [Nonempty α] {Q : List α}
    (hspan : ∀ a : α, a ∈ Q) : 0 < Q.length := by
  obtain ⟨a⟩ := ‹Nonempty α›; exact List.length_pos_of_mem (hspan a)

private lemma raw_adj_root_right {α : Type*} {Q : List α} {u : OneCompRawVertex α Q.length} :
    ¬ oneCompRawAdj Q u (.inl ()) := by
  rintro (⟨_, _, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h

private lemma raw_adj_root_left {α : Type*} {Q : List α} {v : OneCompRawVertex α Q.length} :
    oneCompRawAdj Q (.inl ()) v ↔ ∃ h : 0 < Q.length, v = .inr (.inl ⟨0, h⟩) := by
  refine ⟨?_, fun ⟨h, hv⟩ ↦ .inl ⟨rfl, h, hv⟩⟩
  rintro (⟨_, h, hv⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩)
  · exact ⟨h, hv⟩
  all_goals cases h

private lemma raw_adj_retic_left {α : Type*} {Q : List α} {a : α}
    {v : OneCompRawVertex α Q.length} :
    oneCompRawAdj Q (.inr (.inr (.inl a))) v ↔ v = .inr (.inr (.inr (some a))) := by
  refine ⟨?_, fun hv ↦ .inr (.inr (.inr (.inr ⟨a, rfl, hv⟩)))⟩
  rintro (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨a', ha', hv⟩)
  all_goals try cases h
  cases ha'; exact hv

private lemma raw_adj_leaf_left {α : Type*} {Q : List α} {x : Option α}
    {v : OneCompRawVertex α Q.length} :
    ¬ oneCompRawAdj Q (.inr (.inr (.inr x))) v := by
  rintro (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩) <;> cases h

private lemma raw_adj_retic_right {α : Type*} {Q : List α} {u : OneCompRawVertex α Q.length}
    {a : α} : oneCompRawAdj Q u (.inr (.inr (.inl a))) ↔
      ∃ i : Fin Q.length, u = .inr (.inl i) ∧ Q[i] = a := by
  refine ⟨?_, fun ⟨i, hu, hqi⟩ ↦ .inr (.inr (.inr (.inl ⟨i, hu, by rw [hqi]⟩)))⟩
  rintro (⟨_, _, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨i, hu, h'⟩ | ⟨_, _, h⟩)
  all_goals try cases h
  exact ⟨i, hu, Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h'.symm))⟩

private lemma raw_adj_some_right {α : Type*} {Q : List α} {u : OneCompRawVertex α Q.length}
    {a : α} : oneCompRawAdj Q u (.inr (.inr (.inr (some a)))) ↔ u = .inr (.inr (.inl a)) := by
  refine ⟨?_, fun hu ↦ .inr (.inr (.inr (.inr ⟨a, hu, rfl⟩)))⟩
  rintro (⟨_, _, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a', hu, h'⟩)
  all_goals try cases h
  cases Option.some.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h'.symm))); exact hu

private lemma raw_adj_none_right {α : Type*} {Q : List α} {u : OneCompRawVertex α Q.length} :
    oneCompRawAdj Q u (.inr (.inr (.inr none))) ↔
      ∃ h : 0 < Q.length, u = .inr (.inl ⟨Q.length - 1, Nat.sub_lt h Nat.zero_lt_one⟩) := by
  refine ⟨?_, fun ⟨h, hu⟩ ↦ .inr (.inr (.inl ⟨h, hu, rfl⟩))⟩
  rintro (⟨_, _, h⟩ | ⟨_, _, _, h, _⟩ | ⟨h, hu, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
  all_goals try cases h
  exact ⟨h, hu⟩

private lemma raw_not_reach_none_of_retic_or_some {α : Type*} {Q : List α} (a : α)
    {u : OneCompRawVertex α Q.length}
    (hu : u = .inr (.inr (.inl a)) ∨ u = .inr (.inr (.inr (some a)))) :
    ¬ ReflTransGen (oneCompRawDigraph Q).Adj u (.inr (.inr (.inr none))) := by
  intro hr; induction hr using ReflTransGen.head_induction_on with
  | refl => rcases hu with h | h <;> cases h
  | @head _ _ hxy _ ih =>
    rcases hu with rfl | rfl
    · rw [oneCompRawDigraph_adj, raw_adj_retic_left] at hxy; subst hxy; exact ih (.inr rfl)
    · exact absurd hxy raw_adj_leaf_left

private lemma raw_reach_some_eq {α : Type*} {Q : List α} {a b : α}
    {u : OneCompRawVertex α Q.length}
    (hu : u = .inr (.inr (.inl a)) ∨ u = .inr (.inr (.inr (some a))))
    (hr : ReflTransGen (oneCompRawDigraph Q).Adj u (.inr (.inr (.inr (some b))))) : a = b := by
  induction hr using ReflTransGen.head_induction_on with
  | refl =>
    rcases hu with h | h
    · cases h
    · exact Option.some.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h.symm)))
  | @head _ _ hxy _ ih =>
    rcases hu with rfl | rfl
    · rw [oneCompRawDigraph_adj, raw_adj_retic_left] at hxy; subst hxy; exact ih (.inr rfl)
    · exact absurd hxy raw_adj_leaf_left

section Degrees

variable {α : Type*} [Fintype α]

@[simp] theorem oneCompRawDigraph_inDegree_root (Q : List α) :
    (oneCompRawDigraph Q).inDegree (.inl ()) = 0 := by
  rw [Digraph.inDegree_eq_zero_iff]; exact fun _ ↦ raw_adj_root_right

theorem oneCompRawDigraph_outDegree_root (Q : List α) (hpos : 0 < Q.length) :
    (oneCompRawDigraph Q).outDegree (.inl ()) = 1 := by
  have hset : (oneCompRawDigraph Q).outNeighborSet (.inl ()) = {.inr (.inl ⟨0, hpos⟩)} := by
    ext v; simp only [Digraph.mem_outNeighborSet_iff, oneCompRawDigraph_adj, raw_adj_root_left,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hpos, hv⟩⟩
  rw [Digraph.outDegree_def, hset, Set.ncard_singleton]

theorem oneCompRawDigraph_inDegree_spine (Q : List α) (hpos : 0 < Q.length) (j : Fin Q.length) :
    (oneCompRawDigraph Q).inDegree (.inr (.inl j)) = 1 := by
  rw [Digraph.inDegree_def]; by_cases hj : j.1 = 0
  · have hj0 : j = ⟨0, hpos⟩ := Fin.ext hj
    have hset : (oneCompRawDigraph Q).inNeighborSet (.inr (.inl j)) = {.inl ()} := by
      ext u; simp only [Digraph.mem_inNeighborSet_iff, oneCompRawDigraph_adj, oneCompRawAdj,
        Set.mem_singleton_iff]
      refine ⟨?_, fun hu ↦ .inl ⟨hu, hpos, by rw [hj0]⟩⟩
      rintro (⟨hu, _⟩ | ⟨_, j', _, hj', hij⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
      · exact hu
      · cases hj'; omega
      all_goals cases h
    rw [hset, Set.ncard_singleton]
  · let prev : Fin Q.length := ⟨j.1 - 1, by omega⟩
    have hset : (oneCompRawDigraph Q).inNeighborSet (.inr (.inl j)) = {.inr (.inl prev)} := by
      ext u; simp only [Digraph.mem_inNeighborSet_iff, oneCompRawDigraph_adj, oneCompRawAdj,
        Set.mem_singleton_iff]
      refine ⟨?_, fun hu ↦ .inr (.inl ⟨prev, j, hu, rfl, by dsimp [prev]; omega⟩)⟩
      rintro (⟨_, _, h⟩ | ⟨i, j', hu, hj', hij⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
      · cases h; exact absurd rfl hj
      · cases hj'; rw [hu]; congr 2; exact Fin.ext (by dsimp [prev]; omega)
      all_goals cases h
    rw [hset, Set.ncard_singleton]

theorem oneCompRawDigraph_outDegree_spine (Q : List α) (hpos : 0 < Q.length)
    (i : Fin Q.length) : (oneCompRawDigraph Q).outDegree (.inr (.inl i)) = 2 := by
  rw [Digraph.outDegree_def]; by_cases hi : i.1 + 1 < Q.length
  · have hset : (oneCompRawDigraph Q).outNeighborSet (.inr (.inl i)) =
        {.inr (.inl ⟨i.1 + 1, hi⟩), .inr (.inr (.inl Q[i]))} := by
      ext v; simp only [Digraph.mem_outNeighborSet_iff, oneCompRawDigraph_adj, oneCompRawAdj,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun hv ↦ hv.elim (fun h ↦ .inr (.inl ⟨i, ⟨i.1 + 1, hi⟩, rfl, h, rfl⟩))
        (fun h ↦ .inr (.inr (.inr (.inl ⟨i, rfl, h⟩))))⟩
      rintro (⟨h, _⟩ | ⟨i', j, hi', rfl, hij⟩ | ⟨_, hi', _⟩ | ⟨i', hi', rfl⟩ | ⟨_, h, _⟩)
      · cases h
      · cases hi'; left; congr 2; exact Fin.ext hij.symm
      · cases hi'; dsimp at hi; omega
      · cases hi'; right; rfl
      · cases h
    rw [hset, Set.ncard_pair (by intro h; cases h)]
  · have hilast : i = ⟨Q.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ :=
      Fin.ext (by dsimp; have := i.isLt; omega)
    have hset : (oneCompRawDigraph Q).outNeighborSet (.inr (.inl i)) =
        {.inr (.inr (.inr none)), .inr (.inr (.inl Q[i]))} := by
      ext v; simp only [Digraph.mem_outNeighborSet_iff, oneCompRawDigraph_adj, oneCompRawAdj,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun hv ↦ hv.elim (fun h ↦ .inr (.inr (.inl ⟨hpos, by rw [hilast], h⟩)))
        (fun h ↦ .inr (.inr (.inr (.inl ⟨i, rfl, h⟩))))⟩
      rintro (⟨h, _⟩ | ⟨i', j, hi', _, hij⟩ | ⟨_, _, rfl⟩ | ⟨i', hi', rfl⟩ | ⟨_, h, _⟩)
      · cases h
      · cases hi'; have := j.isLt; omega
      · left; rfl
      · cases hi'; right; rfl
      · cases h
    rw [hset, Set.ncard_pair (by intro h; cases h)]

private lemma card_filter_fin_eq_count {β : Type*} [DecidableEq β] (Q : List β) (a : β) :
    #{i : Fin Q.length | Q[i] = a} = Q.count a := by
  induction Q with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, Finset.card_filter]; simp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, beq_iff_eq]
    have htail : (∑ i : Fin xs.length, if xs[i.1] = a then 1 else 0) = xs.count a := by
      rw [← ih, Finset.card_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.getElem_fin]
    rw [htail]; by_cases hxa : x = a <;> simp [hxa, Nat.add_comm]

private lemma sum_count_eq_length {β : Type*} [Fintype β] [DecidableEq β] (Q : List β) :
    ∑ a : β, Q.count a = Q.length := by
  induction Q with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons, beq_iff_eq]; rw [ih]; simp

theorem oneCompRawDigraph_inDegree_retic [DecidableEq α] (Q : List α) (a : α) :
    (oneCompRawDigraph Q).inDegree (.inr (.inr (.inl a))) = Q.count a := by
  classical
  rw [Digraph.inDegree_eq_card_filter, ← card_filter_fin_eq_count Q a]
  refine (Finset.card_bij (fun i _ ↦ (.inr (.inl i) : OneCompRawVertex α Q.length)) ?_ ?_ ?_).symm
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, raw_adj_retic_right.mpr
      ⟨i, rfl, (Finset.mem_filter.mp hi).2⟩⟩
  · exact fun _ _ _ _ hEq ↦ Sum.inl.inj (Sum.inr.inj hEq)
  · intro u hu; obtain ⟨i, hu_eq, hqi⟩ := raw_adj_retic_right.mp (Finset.mem_filter.mp hu).2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi⟩, hu_eq.symm⟩

theorem oneCompRawDigraph_outDegree_retic (Q : List α) (a : α) :
    (oneCompRawDigraph Q).outDegree (.inr (.inr (.inl a))) = 1 := by
  have hset : (oneCompRawDigraph Q).outNeighborSet (.inr (.inr (.inl a))) =
      {.inr (.inr (.inr (some a)))} := by ext v; simp [raw_adj_retic_left]
  rw [Digraph.outDegree_def, hset, Set.ncard_singleton]

theorem oneCompRawDigraph_inDegree_leaf (Q : List α) (hpos : 0 < Q.length) (x : Option α) :
    (oneCompRawDigraph Q).inDegree (.inr (.inr (.inr x))) = 1 := by
  rw [Digraph.inDegree_def]; rcases x with _ | a
  · have hset : (oneCompRawDigraph Q).inNeighborSet (.inr (.inr (.inr none))) =
        {.inr (.inl ⟨Q.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩)} := by
      ext u; simp only [Digraph.mem_inNeighborSet_iff, oneCompRawDigraph_adj, raw_adj_none_right,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hpos, hu⟩⟩
    rw [hset, Set.ncard_singleton]
  · have hset : (oneCompRawDigraph Q).inNeighborSet (.inr (.inr (.inr (some a)))) =
        {.inr (.inr (.inl a))} := by ext u; simp [raw_adj_some_right]
    rw [hset, Set.ncard_singleton]

@[simp] theorem oneCompRawDigraph_outDegree_leaf (Q : List α) (x : Option α) :
    (oneCompRawDigraph Q).outDegree (.inr (.inr (.inr x))) = 0 := by
  rw [Digraph.outDegree_eq_zero_iff]; exact fun _ ↦ raw_adj_leaf_left

end Degrees

section Network

/-- Vertex subtype of `oneComponentNetwork Q hspan`, obtained from `OneCompRawVertex α Q.length`
by removing all vertices of indegree `1` and outdegree `1` (the uniquely occurring `r_a`). -/
abbrev OneCompVertex (α : Type*) [Fintype α] (Q : List α) :=
  {v : OneCompRawVertex α Q.length //
    ¬ ((oneCompRawDigraph Q).inDegree v = 1 ∧ (oneCompRawDigraph Q).outDegree v = 1)}

instance instDecidableEqOneCompVertex (α : Type*) [Fintype α] [DecidableEq α] (Q : List α) :
    DecidableEq (OneCompVertex α Q) :=
  inferInstanceAs (DecidableEq {v : OneCompRawVertex α Q.length //
    ¬ ((oneCompRawDigraph Q).inDegree v = 1 ∧ (oneCompRawDigraph Q).outDegree v = 1)})

variable {α : Type*} [Fintype α] [Nonempty α]

lemma oneCompRaw_keep_iff [DecidableEq α] (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (v : OneCompRawVertex α Q.length) :
    ¬ ((oneCompRawDigraph Q).inDegree v = 1 ∧ (oneCompRawDigraph Q).outDegree v = 1) ↔
      match v with
      | .inl () => True
      | .inr (.inl _) => True
      | .inr (.inr (.inl a)) => 1 < Q.count a
      | .inr (.inr (.inr _)) => True := by
  have hpos := length_pos_of_span hspan
  rcases v with u | i | a | x
  · cases u; simp [oneCompRawDigraph_inDegree_root]
  · simp [oneCompRawDigraph_outDegree_spine Q hpos i]
  · have hc : 1 ≤ Q.count a := Nat.succ_le_of_lt (List.count_pos_iff.mpr (hspan a))
    rw [oneCompRawDigraph_inDegree_retic Q a, oneCompRawDigraph_outDegree_retic Q a]; omega
  · simp [oneCompRawDigraph_outDegree_leaf]

private lemma oneCompRaw_supp_step [DecidableEq α] (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    {S : Set (OneCompRawVertex α Q.length)}
    (hS : S = {v : OneCompRawVertex α Q.length |
      ¬ ((oneCompRawDigraph Q).inDegree v = 1 ∧ (oneCompRawDigraph Q).outDegree v = 1)})
    {m w : OneCompRawVertex α Q.length} (hw : w ∈ S) :
    ReflTransGen (fun x y ↦ x ∉ S ∧ (oneCompRawDigraph Q).Adj x y) m w ↔
      m = w ∨ ∃ a : α, Q.count a = 1 ∧
        m = .inr (.inr (.inl a)) ∧ w = .inr (.inr (.inr (some a))) := by
  have hmem : ∀ v : OneCompRawVertex α Q.length, v ∉ S ↔
      ∃ a : α, Q.count a = 1 ∧ v = .inr (.inr (.inl a)) := fun v ↦ by
    rw [hS]; change ¬ ¬ _ ↔ _; rw [not_not]
    rcases v with u | i | a | x
    · cases u; simp [oneCompRawDigraph_inDegree_root]
    · simp [oneCompRawDigraph_outDegree_spine Q (length_pos_of_span hspan) i]
    · rw [oneCompRawDigraph_inDegree_retic Q a, oneCompRawDigraph_outDegree_retic Q a]
      exact ⟨fun ⟨hc, _⟩ ↦ ⟨a, hc, rfl⟩, fun ⟨_, hc, heq⟩ ↦ by cases heq; exact ⟨hc, rfl⟩⟩
    · simp [oneCompRawDigraph_outDegree_leaf]
  constructor
  · intro h; induction h using ReflTransGen.head_induction_on with
    | refl => exact .inl rfl
    | @head x y hxy _ ih =>
      obtain ⟨a, ha1, rfl⟩ := (hmem x).mp hxy.1
      have hy : y = .inr (.inr (.inr (some a))) := raw_adj_retic_left.mp hxy.2; subst hy
      rcases ih with rfl | ⟨_, _, hb, _⟩; exacts [.inr ⟨a, ha1, rfl, rfl⟩, absurd hb (by simp)]
  · rintro (rfl | ⟨a, ha1, rfl, rfl⟩); · exact .refl
    · exact .single ⟨(hmem _).mpr ⟨a, ha1, rfl⟩, raw_adj_retic_left.mpr rfl⟩

lemma oneCompRaw_no_parallel (Q : List α) (hspan : ∀ a : α, a ∈ Q) :
    let S : Set (OneCompRawVertex α Q.length) :=
      {v | ¬ ((oneCompRawDigraph Q).inDegree v = 1 ∧ (oneCompRawDigraph Q).outDegree v = 1)}
    ∀ ⦃u w : S⦄ ⦃m₁ m₂ : OneCompRawVertex α Q.length⦄,
      (oneCompRawDigraph Q).Adj u.1 m₁ →
        ReflTransGen (fun x y ↦ x ∉ S ∧ (oneCompRawDigraph Q).Adj x y) m₁ w.1 →
      (oneCompRawDigraph Q).Adj u.1 m₂ →
        ReflTransGen (fun x y ↦ x ∉ S ∧ (oneCompRawDigraph Q).Adj x y) m₂ w.1 →
      m₁ = m₂ := by
  classical
  intro S u w m₁ m₂ hm₁ hr₁ hm₂ hr₂
  rw [oneCompRaw_supp_step Q hspan rfl w.2] at hr₁ hr₂
  rcases hr₁ with rfl | ⟨a₁, _, rfl, h1⟩ <;> rcases hr₂ with rfl | ⟨a₂, _, rfl, h2⟩
  · rfl
  · rw [h2, oneCompRawDigraph_adj, raw_adj_some_right] at hm₁
    obtain ⟨_, hu, _⟩ := raw_adj_retic_right.mp hm₂; rw [hu] at hm₁; cases hm₁
  · rw [h1, oneCompRawDigraph_adj, raw_adj_some_right] at hm₂
    obtain ⟨_, hu, _⟩ := raw_adj_retic_right.mp hm₁; rw [hu] at hm₂; cases hm₂
  · exact congrArg (fun a : α ↦ (.inr (.inr (.inl a)) : OneCompRawVertex α Q.length))
      (Option.some.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (h1.symm.trans h2)))))

variable [DecidableEq α]

/-- The one-component tree-child network `N(Q)` on `OneCompVertex α Q` with taxon labels
`Option α`, obtained by suppressing degree-2 pre-leaf vertices in `oneCompRawDigraph Q`. -/
noncomputable def oneComponentNetwork (Q : List α) (hspan : ∀ a : α, a ∈ Q) :
    PhylogeneticNetwork (OneCompVertex α Q) (Option α) :=
  let D := oneCompRawDigraph Q
  let S : Set (OneCompRawVertex α Q.length) :=
    {v : OneCompRawVertex α Q.length | ¬ (D.inDegree v = 1 ∧ D.outDegree v = 1)}
  have hpos := length_pos_of_span hspan
  have hacyc : D.IsAcyclic := oneCompRawDigraph_isAcyclic Q
  have hdeg : ∀ v, v ∉ S → D.inDegree v = 1 ∧ D.outDegree v = 1 := fun _ hv ↦ by
    simpa [S] using hv
  have huniq := oneCompRaw_no_parallel Q hspan
  have hkeep := oneCompRaw_keep_iff Q hspan
  have hrS : (.inl () : OneCompRawVertex α Q.length) ∈ S := (hkeep _).mpr trivial
  have hlS : ∀ x : Option α, (.inr (.inr (.inr x)) : OneCompRawVertex α Q.length) ∈ S :=
    fun x ↦ (hkeep _).mpr trivial
  let SD := suppressVertices D S
  have hout : ∀ u : OneCompVertex α Q, SD.outDegree u = D.outDegree u.1 :=
    outDegree_suppressVertices hacyc hdeg huniq
  have hin : ∀ u : OneCompVertex α Q, SD.inDegree u = D.inDegree u.1 :=
    inDegree_suppressVertices hacyc hdeg huniq
  { digraph := SD
    root := ⟨.inl (), hrS⟩
    leafEquiv :=
      { toFun := fun ⟨v, hv⟩ ↦ match h : v.1 with
          | .inl () => absurd (h ▸ hout v ▸ hv)
              (by rw [oneCompRawDigraph_outDegree_root Q hpos]; decide)
          | .inr (.inl i) => absurd (h ▸ hout v ▸ hv)
              (by rw [oneCompRawDigraph_outDegree_spine Q hpos i]; decide)
          | .inr (.inr (.inl a)) => absurd (h ▸ hout v ▸ hv)
              (by rw [oneCompRawDigraph_outDegree_retic Q a]; decide)
          | .inr (.inr (.inr x)) => x
        invFun := fun x ↦ ⟨⟨.inr (.inr (.inr x)), hlS x⟩,
          by rw [hout, oneCompRawDigraph_outDegree_leaf]⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; dsimp only; split
          next h => exact absurd (h ▸ hout v ▸ hv) (by
            rw [oneCompRawDigraph_outDegree_root Q hpos]; decide)
          next i h => exact absurd (h ▸ hout v ▸ hv) (by
            rw [oneCompRawDigraph_outDegree_spine Q hpos i]; decide)
          next a h => exact absurd (h ▸ hout v ▸ hv) (by
            rw [oneCompRawDigraph_outDegree_retic Q a]; decide)
          next h => exact h.symm
        right_inv := fun _ ↦ rfl }
    isAcyclic := isAcyclic_suppressVertices hacyc S
    inDegree_root := by rw [hin, oneCompRawDigraph_inDegree_root]
    outDegree_root := by rw [hout, oneCompRawDigraph_outDegree_root Q hpos]
    reachable_from_root := fun v ↦ by
      rw [reflTransGen_suppressVertices_iff]
      have hspine : ∀ k : ℕ, ∀ hk : k < Q.length,
          ReflTransGen D.Adj (.inl ()) (.inr (.inl ⟨k, hk⟩)) := fun k ↦ by
        induction k with
        | zero => intro hk; exact .single (.inl ⟨rfl, hk, rfl⟩)
        | succ k ih =>
          intro hk; exact (ih (Nat.lt_of_succ_lt hk)).tail
            (.inr (.inl ⟨⟨k, Nat.lt_of_succ_lt hk⟩, ⟨k + 1, hk⟩, rfl, rfl, rfl⟩))
      rcases v with ⟨u | i | a | x, _⟩
      · cases u; exact .refl
      · exact hspine i.1 i.2
      · obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp (hspan a)
        exact (hspine i hi).tail (raw_adj_retic_right.mpr ⟨⟨i, hi⟩, rfl, hqi⟩)
      · rcases x with _ | a
        · exact (hspine (Q.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one)).tail
            (raw_adj_none_right.mpr ⟨hpos, rfl⟩)
        · obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp (hspan a)
          exact ((hspine i hi).tail (raw_adj_retic_right.mpr ⟨⟨i, hi⟩, rfl, hqi⟩)).tail
            (raw_adj_retic_left.mpr rfl)
    inDegree_leaf := fun v hv ↦ by
      rw [hout] at hv; rw [hin]; rcases hv_eq : v.1 with u | i | a | x
      · cases u; exact absurd hv (by rw [hv_eq, oneCompRawDigraph_outDegree_root Q hpos]; decide)
      · exact absurd hv (by rw [hv_eq, oneCompRawDigraph_outDegree_spine Q hpos i]; decide)
      · exact absurd hv (by rw [hv_eq, oneCompRawDigraph_outDegree_retic Q a]; decide)
      · exact oneCompRawDigraph_inDegree_leaf Q hpos x
    node_dichotomy := fun v hr houtv ↦ by
      rw [hout] at houtv; rw [hin, hout]; rcases hv_eq : v.1 with u | i | a | x
      · cases u; exact absurd (Subtype.ext hv_eq) hr
      · exact .inl ⟨oneCompRawDigraph_inDegree_spine Q hpos i,
          oneCompRawDigraph_outDegree_spine Q hpos i⟩
      · refine .inr ⟨?_, oneCompRawDigraph_outDegree_retic Q a⟩
        rw [oneCompRawDigraph_inDegree_retic Q a]
        exact (hkeep (.inr (.inr (.inl a)))).mp (hv_eq ▸ v.2)
      · exact absurd (hv_eq ▸ oneCompRawDigraph_outDegree_leaf Q x) houtv }

lemma oneComponentNetwork_digraph_def (Q : List α) (hspan : ∀ a : α, a ∈ Q) :
    (oneComponentNetwork Q hspan).digraph = suppressVertices (oneCompRawDigraph Q)
      {v : OneCompRawVertex α Q.length |
        ¬ ((oneCompRawDigraph Q).inDegree v = 1 ∧
          (oneCompRawDigraph Q).outDegree v = 1)} := by rfl

@[simp, grind =] theorem oneComponentNetwork_adj (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (u w : OneCompVertex α Q) :
    (oneComponentNetwork Q hspan).digraph.Adj u w ↔
      (suppressVertices (oneCompRawDigraph Q)
        {v : OneCompRawVertex α Q.length |
          ¬ ((oneCompRawDigraph Q).inDegree v = 1 ∧
            (oneCompRawDigraph Q).outDegree v = 1)}).Adj u w := by rfl

@[simp] theorem oneComponentNetwork_root (Q : List α) (hspan : ∀ a : α, a ∈ Q) :
    ((oneComponentNetwork Q hspan).root : OneCompRawVertex α Q.length) = .inl () := by rfl

@[simp] theorem oneComponentNetwork_taxonVertex (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (x : Option α) :
    ((oneComponentNetwork Q hspan).taxonVertex x : OneCompRawVertex α Q.length) =
      .inr (.inr (.inr x)) := by rfl

theorem oneComponentNetwork_inDegree (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (v : OneCompVertex α Q) :
    (oneComponentNetwork Q hspan).digraph.inDegree v = (oneCompRawDigraph Q).inDegree v.1 := by
  exact inDegree_suppressVertices (oneCompRawDigraph_isAcyclic Q) (fun _ hw ↦ by simpa using hw)
    (oneCompRaw_no_parallel Q hspan) v

theorem oneComponentNetwork_outDegree (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (v : OneCompVertex α Q) :
    (oneComponentNetwork Q hspan).digraph.outDegree v = (oneCompRawDigraph Q).outDegree v.1 := by
  exact outDegree_suppressVertices (oneCompRawDigraph_isAcyclic Q) (fun _ hw ↦ by simpa using hw)
    (oneCompRaw_no_parallel Q hspan) v

/-- Characterization of reticulate vertices in `oneComponentNetwork Q hspan`. -/
theorem oneComponentNetwork_isReticulate_iff (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (v : OneCompVertex α Q) :
    (oneComponentNetwork Q hspan).IsReticulate v ↔
      ∃ a : α, 1 < Q.count a ∧ v.1 = .inr (.inr (.inl a)) := by
  have hpos := length_pos_of_span hspan
  rw [isReticulate_iff, oneComponentNetwork_inDegree]
  rcases hv_eq : v.1 with u | i | a | x
  · cases u; simp [oneCompRawDigraph_inDegree_root]
  · simp [oneCompRawDigraph_inDegree_spine Q hpos i]
  · rw [oneCompRawDigraph_inDegree_retic]
    exact ⟨fun hc ↦ ⟨a, hc, rfl⟩, fun ⟨_, hc, heq⟩ ↦ by cases heq; exact hc⟩
  · simp [oneCompRawDigraph_inDegree_leaf Q hpos x]

/-- Every `oneComponentNetwork Q hspan` is a tree-child network. -/
theorem oneComponentNetwork_isTreeChild (Q : List α) (hspan : ∀ a : α, a ∈ Q) :
    (oneComponentNetwork Q hspan).IsTreeChild := by
  have hpos := length_pos_of_span hspan; have hkeep := oneCompRaw_keep_iff Q hspan
  rw [isTreeChild_iff_exists_adj_not_isReticulate]
  intro v hv; rcases hv_eq : v.1 with u | i | a | x
  · cases u; refine ⟨⟨.inr (.inl ⟨0, hpos⟩), (hkeep _).mpr trivial⟩, ?_, ?_⟩
    · rw [oneComponentNetwork_adj, suppressVertices_adj]
      exact ⟨.inr (.inl ⟨0, hpos⟩), by rw [hv_eq]; exact .inl ⟨rfl, hpos, rfl⟩, .refl⟩
    · rw [oneComponentNetwork_isReticulate_iff]; rintro ⟨_, _, h⟩; cases h
  · by_cases hi : i.1 + 1 < Q.length
    · refine ⟨⟨.inr (.inl ⟨i.1 + 1, hi⟩), (hkeep _).mpr trivial⟩, ?_, ?_⟩
      · rw [oneComponentNetwork_adj, suppressVertices_adj]
        exact ⟨.inr (.inl ⟨i.1 + 1, hi⟩), by rw [hv_eq]; exact .inr (.inl ⟨i, _, rfl, rfl, rfl⟩),
          .refl⟩
      · rw [oneComponentNetwork_isReticulate_iff]; rintro ⟨_, _, h⟩; cases h
    · have hilast : i = ⟨Q.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ :=
        Fin.ext (by dsimp; have := i.isLt; omega)
      refine ⟨(oneComponentNetwork Q hspan).taxonVertex none, ?_,
        (isLeaf_taxonVertex _ _).not_isReticulate⟩
      rw [oneComponentNetwork_adj, suppressVertices_adj]
      refine ⟨.inr (.inr (.inr none)), ?_, by rw [oneComponentNetwork_taxonVertex]⟩
      rw [hv_eq, oneCompRawDigraph_adj, raw_adj_none_right]
      exact ⟨hpos, congrArg (fun t : Fin Q.length ↦ (.inr (.inl t) : OneCompRawVertex α Q.length))
        hilast⟩
  · refine ⟨(oneComponentNetwork Q hspan).taxonVertex (some a), ?_,
      (isLeaf_taxonVertex _ _).not_isReticulate⟩
    rw [oneComponentNetwork_adj, suppressVertices_adj]
    refine ⟨.inr (.inr (.inr (some a))), ?_, by rw [oneComponentNetwork_taxonVertex]⟩
    rw [hv_eq]; exact raw_adj_retic_left.mpr rfl
  · exfalso; apply hv
    rw [isLeaf_iff, oneComponentNetwork_outDegree, hv_eq, oneCompRawDigraph_outDegree_leaf]

/-- The hybridization number of `oneComponentNetwork Q hspan` equals `Q.length - Fintype.card α`.
-/
theorem oneComponentNetwork_hybridizationNumber (Q : List α) (hspan : ∀ a : α, a ∈ Q) :
    (oneComponentNetwork Q hspan).hybridizationNumber = Q.length - Fintype.card α := by
  classical
  have hkeep := oneCompRaw_keep_iff Q hspan
  have hhn_eq : (oneComponentNetwork Q hspan).hybridizationNumber =
      ∑ a ∈ Finset.univ.filter (fun a : α ↦ 1 < Q.count a), (Q.count a - 1) := by
    rw [hybridizationNumber_def]
    refine (Finset.sum_bij (fun a ha ↦
        (⟨.inr (.inr (.inl a)), (hkeep _).mpr (Finset.mem_filter.mp ha).2⟩ : OneCompVertex α Q))
      ?_ ?_ ?_ ?_).symm
    · intro a ha; rw [mem_reticulateNodes_iff, oneComponentNetwork_isReticulate_iff]
      exact ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩
    · exact fun _ _ _ _ hEq ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val hEq)))
    · intro v hv; obtain ⟨a, ha, hv_eq⟩ := (oneComponentNetwork_isReticulate_iff Q hspan v).mp
        (mem_reticulateNodes_iff.mp hv)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, Subtype.ext hv_eq.symm⟩
    · exact fun a _ ↦ by rw [oneComponentNetwork_inDegree, oneCompRawDigraph_inDegree_retic]
  have hfilt_eq : ∑ a ∈ Finset.univ.filter (fun a : α ↦ 1 < Q.count a), (Q.count a - 1) =
      ∑ a : α, (Q.count a - 1) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hc : 1 ≤ Q.count a := Nat.succ_le_of_lt (List.count_pos_iff.mpr (hspan a))
    split_ifs <;> omega
  have hadd : (∑ a : α, (Q.count a - 1)) + Fintype.card α = Q.length := by
    calc (∑ a : α, (Q.count a - 1)) + Fintype.card α
        = ∑ a : α, (Q.count a - 1 + 1) := by
          rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      _ = ∑ a : α, Q.count a := Finset.sum_congr rfl fun a _ ↦ by
          have hc : 1 ≤ Q.count a := Nat.succ_le_of_lt (List.count_pos_iff.mpr (hspan a)); omega
      _ = Q.length := sum_count_eq_length Q
  rw [hhn_eq, hfilt_eq]; exact Nat.eq_sub_of_add_eq hadd

end Network

section Displays

private lemma lineTreeOfPerm_reach_none {α : Type*} [Fintype α] [DecidableEq α]
    {P : List α} (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length)
    (k : ℕ) (hk : k < P.length) :
    ReflTransGen (lineTreeOfPerm P hnd hlen hpos).digraph.Adj
      (.inr (.inl ⟨k, hk⟩)) (.inr (.inr none)) := by
  have hdesc : ∀ d : ℕ, ∀ m : ℕ, ∀ hm : m < P.length, P.length - 1 - m = d →
      ReflTransGen (lineTreeOfPerm P hnd hlen hpos).digraph.Adj
        (.inr (.inl ⟨m, hm⟩)) (.inr (.inr none)) := fun d ↦ by
    induction d with
    | zero =>
      intro m hm hd
      rw [show (⟨m, hm⟩ : Fin P.length) = ⟨P.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
        from Fin.ext (by dsimp; omega)]
      exact .single (by
        rw [lineTreeOfPerm_adj, lineTreeAdj_def]; exact .inr (.inr (.inr ⟨hpos, rfl, rfl⟩)))
    | succ d ih =>
      intro m hm hd; have hm1 : m + 1 < P.length := by omega
      exact .head (by
        rw [lineTreeOfPerm_adj, lineTreeAdj_def]
        exact .inr (.inl ⟨⟨m, hm⟩, ⟨m + 1, hm1⟩, rfl, rfl, rfl⟩)) (ih (m + 1) hm1 (by omega))
  exact hdesc (P.length - 1 - k) k hk rfl

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

private lemma oneComponentNetwork_adj_iff (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (u w : OneCompVertex α Q) :
    (oneComponentNetwork Q hspan).digraph.Adj u w ↔
      (u.1 = .inl () ∧ w.1 = .inr (.inl ⟨0, length_pos_of_span hspan⟩)) ∨
      (∃ i j : Fin Q.length, u.1 = .inr (.inl i) ∧ w.1 = .inr (.inl j) ∧ i.1 + 1 = j.1) ∨
      (u.1 = .inr (.inl ⟨Q.length - 1, Nat.sub_lt (length_pos_of_span hspan) Nat.zero_lt_one⟩) ∧
        w.1 = .inr (.inr (.inr none))) ∨
      (∃ i : Fin Q.length, u.1 = .inr (.inl i) ∧ 1 < Q.count Q[i] ∧
        w.1 = .inr (.inr (.inl Q[i]))) ∨
      (∃ i : Fin Q.length, u.1 = .inr (.inl i) ∧ Q.count Q[i] = 1 ∧
        w.1 = .inr (.inr (.inr (some Q[i])))) ∨
      (∃ a : α, u.1 = .inr (.inr (.inl a)) ∧ w.1 = .inr (.inr (.inr (some a)))) := by
  rw [oneComponentNetwork_adj, suppressVertices_adj]
  have hkeep := oneCompRaw_keep_iff Q hspan
  constructor
  · rintro ⟨m, hum, hmw⟩; rw [oneCompRaw_supp_step Q hspan rfl w.2] at hmw
    rcases hmw with rfl | ⟨a, ha1, rfl, hw⟩
    · rcases hum with ⟨hu, _, hw⟩ | ⟨i, j, hu, hw, hij⟩ | ⟨_, hu, hw⟩ | ⟨i, hu, hw⟩ |
        ⟨a, hu, hw⟩
      · exact .inl ⟨hu, hw⟩
      · exact .inr (.inl ⟨i, j, hu, hw, hij⟩)
      · exact .inr (.inr (.inl ⟨hu, hw⟩))
      · exact .inr (.inr (.inr (.inl ⟨i, hu, (hkeep (.inr (.inr (.inl Q[i])))).mp (hw ▸ w.2),
          hw⟩)))
      · exact .inr (.inr (.inr (.inr (.inr ⟨a, hu, hw⟩))))
    · obtain ⟨i, hu, hqi⟩ := raw_adj_retic_right.mp hum
      subst hqi; exact .inr (.inr (.inr (.inr (.inl ⟨i, hu, ha1, hw⟩))))
  · rintro (⟨hu, hw⟩ | ⟨i, j, hu, hw, hij⟩ | ⟨hu, hw⟩ | ⟨i, hu, _, hw⟩ | ⟨i, hu, h1, hw⟩ |
      ⟨a, hu, hw⟩)
    · exact ⟨w.1, by rw [hu, hw]; exact .inl ⟨rfl, length_pos_of_span hspan, rfl⟩, .refl⟩
    · exact ⟨w.1, by rw [hu, hw]; exact .inr (.inl ⟨i, j, rfl, rfl, hij⟩), .refl⟩
    · exact ⟨w.1, by rw [hu, hw]; exact raw_adj_none_right.mpr ⟨length_pos_of_span hspan, rfl⟩,
        .refl⟩
    · exact ⟨w.1, by rw [hu, hw]; exact raw_adj_retic_right.mpr ⟨i, rfl, rfl⟩, .refl⟩
    · exact ⟨.inr (.inr (.inl Q[i])), by rw [hu]; exact raw_adj_retic_right.mpr ⟨i, rfl, rfl⟩,
        (oneCompRaw_supp_step Q hspan rfl w.2).mpr (.inr ⟨Q[i], h1, rfl, hw⟩)⟩
    · exact ⟨w.1, by rw [hu, hw]; exact raw_adj_retic_left.mpr rfl, .refl⟩

private lemma eq_of_reflTransGen_det {V : Type*} [Fintype V] {D : Digraph V} {S : Set V}
    (hdet : ∀ x, x ∉ S → D.outDegree x = 1) {m : V} {w₁ w₂ : S}
    (h₁ : ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m w₁.1)
    (h₂ : ReflTransGen (fun x y ↦ x ∉ S ∧ D.Adj x y) m w₂.1) : w₁ = w₂ := by
  have hstep : ∀ ⦃x y₁ y₂⦄, x ∉ S → D.Adj x y₁ → D.Adj x y₂ → y₁ = y₂ := by
    intro x y₁ y₂ hx hy₁ hy₂
    have h1 : (D.outNeighborSet x).ncard = 1 := by rw [← Digraph.outDegree_def, hdet x hx]
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h1
    exact (Set.mem_singleton_iff.mp (hz ▸ Digraph.mem_outNeighborSet_iff.mpr hy₁)).trans
      (Set.mem_singleton_iff.mp (hz ▸ Digraph.mem_outNeighborSet_iff.mpr hy₂)).symm
  apply Subtype.ext; induction h₁ using ReflTransGen.head_induction_on with
  | refl =>
    rcases ReflTransGen.cases_head h₂ with heq | ⟨_, ⟨hnot, _⟩, _⟩
    exacts [heq, absurd w₁.2 hnot]
  | @head a b hab _ ih =>
    rcases ReflTransGen.cases_head h₂ with heq | ⟨b', hab', hbw'⟩
    · exact absurd w₂.2 (heq ▸ hab.1)
    · have hbb' : b = b' := hstep hab.1 hab.2 hab'.2; subst hbb'; exact ih hbw'

private lemma oneComp_transGen_raw (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    {u v : OneCompVertex α Q} (h : TransGen (oneComponentNetwork Q hspan).digraph.Adj u v) :
    TransGen (oneCompRawDigraph Q).Adj u.1 v.1 := by
  induction h with
  | single hadj =>
    rw [oneComponentNetwork_adj, suppressVertices_adj] at hadj; rcases hadj with ⟨m, hm, hmv⟩
    exact TransGen.head' hm (ReflTransGen.mono (fun _ _ hx ↦ hx.2) _ _ hmv)
  | tail _ hadj ih =>
    rw [oneComponentNetwork_adj, suppressVertices_adj] at hadj; rcases hadj with ⟨m, hm, hmv⟩
    exact ih.trans (TransGen.head' hm (ReflTransGen.mono (fun _ _ hx ↦ hx.2) _ _ hmv))

private lemma sublist_of_strictMono_getElem {β : Type*} {P Q : List β}
    (h : ∃ f : Fin P.length → Fin Q.length, StrictMono f ∧ ∀ k : Fin P.length, Q[f k] = P[k]) :
    List.Sublist P Q := by
  have hcons : ∀ {a : β} {as : List β} {n : ℕ} (hn0 : 0 < n) (hn : n < (a :: as).length),
      as[n - 1]'(by rw [List.length_cons] at hn; omega) = (a :: as)[n] := by
    intro a as n hn0 hn
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn0) with ⟨m, rfl⟩; rfl
  induction Q generalizing P with
  | nil =>
    rcases h with ⟨f, -, -⟩
    cases P with | nil => exact .slnil | cons _ _ => exact Fin.elim0 (f ⟨0, by simp⟩)
  | cons q qs ih =>
    cases P with
    | nil => exact List.nil_sublist _
    | cons p ps =>
      rcases h with ⟨f, hf, hget⟩
      by_cases hf0 : (f ⟨0, by simp⟩).1 = 0
      · have hpq : p = q := by
          have h0 := hget ⟨0, by simp⟩
          have h0_fin : (⟨0, by simp⟩ : Fin (q :: qs).length) = f ⟨0, by simp⟩ :=
            Fin.ext hf0.symm
          have h0' : (q :: qs)[f ⟨0, by simp⟩] = q :=
            congrArg (fun idx : Fin (q :: qs).length ↦ (q :: qs)[idx]) h0_fin.symm
          exact h0.symm.trans h0'
        subst hpq; refine List.Sublist.cons_cons p (ih ?_)
        have hf_pos : ∀ j : Fin ps.length, 0 < (f j.succ).1 := fun j ↦ by
          have hlt := hf (show (⟨0, by simp⟩ : Fin (p :: ps).length) < j.succ from Fin.succ_pos j)
          rw [← hf0]; exact hlt
        refine ⟨fun j ↦ ⟨(f j.succ).1 - 1, by
            have hl : (f j.succ).1 < qs.length + 1 := (f j.succ).isLt; have := hf_pos j; omega⟩,
          fun j₁ j₂ hj ↦ Fin.mk_lt_mk.mpr (by
            have hlt := hf (Fin.succ_lt_succ_iff.mpr hj)
            have h1 := hf_pos j₁; have h2 := hf_pos j₂; omega),
          fun j ↦ (hcons (hf_pos j) (f j.succ).isLt).trans
            ((hget j.succ).trans (List.getElem_cons_succ p ps j.1 (by simp)))⟩
      · refine List.Sublist.cons q (ih ?_)
        have hf_pos : ∀ k : Fin (p :: ps).length, 0 < (f k).1 := fun k ↦
          lt_of_lt_of_le (Nat.pos_of_ne_zero hf0) (hf.monotone (Fin.zero_le k))
        refine ⟨fun k ↦ ⟨(f k).1 - 1, by
            have hl : (f k).1 < qs.length + 1 := (f k).isLt; have := hf_pos k; omega⟩,
          fun k₁ k₂ hk ↦ Fin.mk_lt_mk.mpr (by
            have hlt := hf hk; have h1 := hf_pos k₁; have h2 := hf_pos k₂; omega),
          fun k ↦ (hcons (hf_pos k) (f k).isLt).trans (hget k)⟩

private lemma strictMono_getElem_of_sublist {β : Type*} {P Q : List β} (h : List.Sublist P Q) :
    ∃ f : Fin P.length → Fin Q.length, StrictMono f ∧ ∀ k : Fin P.length, Q[f k] = P[k] := by
  induction h with
  | slnil => exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
  | cons a _ ih =>
    rcases ih with ⟨f, hf, hget⟩
    exact ⟨fun k ↦ (f k).succ, fun _ _ hk ↦ Fin.succ_lt_succ_iff.mpr (hf hk),
      fun k ↦ by simpa using hget k⟩
  | cons_cons a _ ih =>
    rcases ih with ⟨f, hf, hget⟩
    refine ⟨Fin.cases 0 (fun j ↦ (f j).succ), ?_,
      fun k ↦ Fin.cases (by simp) (fun j ↦ by simpa using hget j) k⟩
    intro k₁ k₂ hk
    refine Fin.cases (fun k₂ hk ↦ Fin.cases (fun h ↦ absurd h (lt_irrefl _))
      (fun j _ ↦ Fin.succ_pos (f j)) k₂ hk) (fun j₁ k₂ hk ↦ ?_) k₁ k₂ hk
    exact Fin.cases (fun h ↦ absurd h (not_lt_of_ge (Fin.zero_le _)))
      (fun j₂ h ↦ Fin.succ_lt_succ_iff.mpr (hf (Fin.succ_lt_succ_iff.mp h))) k₂ hk

private lemma oneComp_displays_to_sublist (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (P : List α) (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length)
    (hdisp : (oneComponentNetwork Q hspan).Displays (lineTreeOfPerm P hnd hlen hpos)) :
    List.Sublist P Q := by
  let N := oneComponentNetwork Q hspan
  let T := lineTreeOfPerm P hnd hlen hpos
  rw [(oneComponentNetwork_isTreeChild Q hspan).displays_iff_spanning] at hdisp
  rcases hdisp with ⟨-, D', hle, _, _, N', hdig, _, htax, ⟨χ⟩⟩
  let S' : Set (OneCompVertex α Q) := {v | ¬ (D'.inDegree v = 1 ∧ D'.outDegree v = 1)}
  have hS'_det : ∀ x, x ∉ S' → D'.outDegree x = 1 := fun x hx ↦
    (by simpa [S'] using hx : D'.inDegree x = 1 ∧ D'.outDegree x = 1).2
  let w : Fin P.length → OneCompVertex α Q := fun k ↦ (χ.symm (.inr (.inl k))).1
  have hspine_step : ∀ k : Fin P.length,
      ∃ i : Fin Q.length, (w k).1 = .inr (.inl i) ∧ Q[i] = P[k] := by
    intro k
    let z₁ := χ.symm (.inr (.inr (some P[k])))
    let c_other : LineTreeVertex α P.length :=
      if hk : k.1 + 1 < P.length then .inr (.inl ⟨k.1 + 1, hk⟩) else .inr (.inr none)
    let z₂ := χ.symm c_other
    have hne_z : z₁ ≠ z₂ := fun heq ↦ by
      have hc := χ.symm.toIso.injective heq
      dsimp only [c_other] at hc; split_ifs at hc <;> cases hc
    have hadj₁ : (suppressVertices D' S').Adj (χ.symm (.inr (.inl k))) z₁ :=
      hdig ▸ χ.symm.adj_iff.mpr (by
        rw [lineTreeOfPerm_adj, lineTreeAdj_def]; exact .inr (.inr (.inl ⟨k, rfl, rfl⟩)))
    have hadj₂ : (suppressVertices D' S').Adj (χ.symm (.inr (.inl k))) z₂ := by
      refine hdig ▸ χ.symm.adj_iff.mpr ?_
      rw [lineTreeOfPerm_adj, lineTreeAdj_def]; dsimp only [c_other]; split_ifs with hk
      · exact .inr (.inl ⟨k, ⟨k.1 + 1, hk⟩, rfl, rfl, rfl⟩)
      · exact .inr (.inr (.inr ⟨hpos, congrArg (fun t : Fin P.length ↦
          (.inr (.inl t) : LineTreeVertex α P.length))
          (Fin.ext (by dsimp; have := k.isLt; omega)), rfl⟩))
    rw [suppressVertices_adj] at hadj₁ hadj₂
    rcases hadj₁ with ⟨m₁, hm₁, hmz₁⟩; rcases hadj₂ with ⟨m₂, hm₂, hmz₂⟩
    have hm_ne : m₁ ≠ m₂ := fun heq ↦ by
      subst heq; exact hne_z (eq_of_reflTransGen_det hS'_det hmz₁ hmz₂)
    have hNm₁ : N.digraph.Adj (w k) m₁ := hle hm₁; have hNm₂ : N.digraph.Adj (w k) m₂ := hle hm₂
    have hwi : ∃ i : Fin Q.length, (w k).1 = .inr (.inl i) := by
      rw [oneComponentNetwork_adj_iff] at hNm₁ hNm₂
      rcases hNm₁ with ⟨hw, hm₁'⟩ | ⟨i, _, hw, _⟩ | ⟨hw, _⟩ | ⟨i, hw, _⟩ | ⟨i, hw, _⟩ |
        ⟨a, hw, hm₁'⟩
      · rcases hNm₂ with ⟨_, hm₂'⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
        all_goals (try (rw [hw] at h; cases h))
        exact absurd (Subtype.ext (hm₁'.trans hm₂'.symm)) hm_ne
      · exact ⟨i, hw⟩
      · exact ⟨⟨Q.length - 1, Nat.sub_lt (length_pos_of_span hspan) Nat.zero_lt_one⟩, hw⟩
      · exact ⟨i, hw⟩
      · exact ⟨i, hw⟩
      · rcases hNm₂ with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨a', h, hm₂'⟩
        all_goals (rw [hw] at h; cases h)
        exact absurd (Subtype.ext (hm₁'.trans hm₂'.symm)) hm_ne
    obtain ⟨i, hwi_eq⟩ := hwi; refine ⟨i, hwi_eq, ?_⟩
    have hz₁_tax : z₁.1 = N.taxonVertex (some P[k]) := by
      dsimp only [z₁]
      rw [show (.inr (.inr (some P[k])) : LineTreeVertex α P.length) = T.taxonVertex (some P[k])
        from (lineTreeOfPerm_taxonVertex P hnd hlen hpos (some P[k])).symm,
        χ.symm.map_taxonVertex, htax]
    have hT_none : ReflTransGen T.digraph.Adj c_other (T.taxonVertex none) := by
      rw [show T.taxonVertex none = .inr (.inr none) from
        lineTreeOfPerm_taxonVertex P hnd hlen hpos none]
      dsimp only [c_other]; split_ifs with hk
      · exact lineTreeOfPerm_reach_none hnd hlen hpos (k.1 + 1) hk
      · exact .refl
    have hz₂_none : ReflTransGen N.digraph.Adj z₂.1 (N.taxonVertex none) := by
      have hN' : ReflTransGen N'.digraph.Adj z₂ (N'.taxonVertex none) := by
        have hl : ∀ ⦃u v : LineTreeVertex α P.length⦄,
            ReflTransGen T.digraph.Adj u v → ReflTransGen N'.digraph.Adj (χ.symm u) (χ.symm v) := by
          intro u v huv; induction huv with
          | refl => exact .refl | tail _ hadj ih => exact ih.tail (χ.symm.adj_iff.mpr hadj)
        rw [← χ.symm.map_taxonVertex none]; exact hl hT_none
      have hN'_supp : ReflTransGen (suppressVertices D' S').Adj z₂ (N'.taxonVertex none) :=
        hdig ▸ hN'
      rw [reflTransGen_suppressVertices_iff, htax none] at hN'_supp
      exact ReflTransGen.mono (fun _ _ h ↦ hle h) _ _ hN'_supp
    have hm₂_none : ReflTransGen (oneCompRawDigraph Q).Adj m₂.1 (.inr (.inr (.inr none))) := by
      have hDm₂ : ReflTransGen N.digraph.Adj m₂ (N.taxonVertex none) :=
        ReflTransGen.trans (ReflTransGen.mono (fun _ _ h ↦ hle h.2) _ _ hmz₂) hz₂_none
      dsimp only [N] at hDm₂; rw [oneComponentNetwork_digraph_def,
        reflTransGen_suppressVertices_iff, oneComponentNetwork_taxonVertex] at hDm₂; exact hDm₂
    have hm₁_some : ReflTransGen (oneCompRawDigraph Q).Adj m₁.1
        (.inr (.inr (.inr (some P[k])))) := by
      have hDm₁ : ReflTransGen N.digraph.Adj m₁ (N.taxonVertex (some P[k])) := by
        rw [← hz₁_tax]; exact ReflTransGen.mono (fun _ _ h ↦ hle h.2) _ _ hmz₁
      dsimp only [N] at hDm₁
      rw [oneComponentNetwork_digraph_def, reflTransGen_suppressVertices_iff,
        oneComponentNetwork_taxonVertex] at hDm₁; exact hDm₁
    have hm₁_let : m₁.1 = .inr (.inr (.inl Q[i])) ∨ m₁.1 = .inr (.inr (.inr (some Q[i]))) := by
      rw [oneComponentNetwork_adj_iff] at hNm₁ hNm₂
      rcases hNm₁ with ⟨h, _⟩ | ⟨i₁, j₁, hw₁, hm₁', hij₁⟩ | ⟨hw₁, hm₁'⟩ |
        ⟨i₁, hw₁, _, hm₁'⟩ | ⟨i₁, hw₁, _, hm₁'⟩ | ⟨_, h, _⟩
      all_goals (try (rw [hwi_eq] at h; cases h))
      · cases Sum.inl.inj (Sum.inr.inj (hwi_eq.symm.trans hw₁))
        rcases hNm₂ with ⟨h, _⟩ | ⟨i₂, j₂, hw₂, hm₂', hij₂⟩ | ⟨hw₂, _⟩ |
          ⟨i₂, _, _, hm₂'⟩ | ⟨i₂, _, _, hm₂'⟩ | ⟨_, h, _⟩
        all_goals (try (rw [hwi_eq] at h; cases h))
        · cases Sum.inl.inj (Sum.inr.inj (hwi_eq.symm.trans hw₂))
          exact absurd (Subtype.ext (hm₁'.trans (by
            rw [Fin.ext (hij₁.symm.trans hij₂)]; exact hm₂'.symm))) hm_ne
        · cases Sum.inl.inj (Sum.inr.inj (hwi_eq.symm.trans hw₂))
          have := j₁.isLt; dsimp at *; omega
        · exact absurd hm₂_none (raw_not_reach_none_of_retic_or_some Q[i₂] (.inl hm₂'))
        · exact absurd hm₂_none (raw_not_reach_none_of_retic_or_some Q[i₂] (.inr hm₂'))
      · cases Sum.inl.inj (Sum.inr.inj (hwi_eq.symm.trans hw₁))
        rcases hNm₂ with ⟨h, _⟩ | ⟨i₂, j₂, hw₂, _, _⟩ | ⟨_, hm₂'⟩ |
          ⟨i₂, _, _, hm₂'⟩ | ⟨i₂, _, _, hm₂'⟩ | ⟨_, h, _⟩
        all_goals (try (rw [hwi_eq] at h; cases h))
        · cases Sum.inl.inj (Sum.inr.inj (hwi_eq.symm.trans hw₂))
          have := j₂.isLt; dsimp at *; omega
        · exact absurd (Subtype.ext (hm₁'.trans hm₂'.symm)) hm_ne
        · exact absurd hm₂_none (raw_not_reach_none_of_retic_or_some Q[i₂] (.inl hm₂'))
        · exact absurd hm₂_none (raw_not_reach_none_of_retic_or_some Q[i₂] (.inr hm₂'))
      · cases Sum.inl.inj (Sum.inr.inj (hwi_eq.symm.trans hw₁)); exact .inl hm₁'
      · cases Sum.inl.inj (Sum.inr.inj (hwi_eq.symm.trans hw₁)); exact .inr hm₁'
    exact raw_reach_some_eq hm₁_let hm₁_some
  let f : Fin P.length → Fin Q.length := fun k ↦ (hspine_step k).choose
  have hf_eq : ∀ k : Fin P.length, (w k).1 = .inr (.inl (f k)) ∧ Q[f k] = P[k] :=
    fun k ↦ (hspine_step k).choose_spec
  have hf_step : ∀ k : Fin P.length, ∀ hk : k.1 + 1 < P.length, (f k).1 < (f ⟨k.1 + 1, hk⟩).1 := by
    intro k hk
    have hadj_N' : (suppressVertices D' S').Adj
        (χ.symm (.inr (.inl k))) (χ.symm (.inr (.inl ⟨k.1 + 1, hk⟩))) :=
      hdig ▸ χ.symm.adj_iff.mpr (by
        rw [lineTreeOfPerm_adj, lineTreeAdj_def]
        exact .inr (.inl ⟨k, ⟨k.1 + 1, hk⟩, rfl, rfl, rfl⟩))
    rw [suppressVertices_adj] at hadj_N'; rcases hadj_N' with ⟨m, hm, hmz⟩
    have htr_N : TransGen N.digraph.Adj (w k) (w ⟨k.1 + 1, hk⟩) := TransGen.mono
      (fun _ _ h ↦ hle h) _ _ (TransGen.head' hm (ReflTransGen.mono (fun _ _ h ↦ h.2) _ _ hmz))
    have htr_raw := oneComp_transGen_raw Q hspan htr_N
    rw [(hf_eq k).1, (hf_eq ⟨k.1 + 1, hk⟩).1] at htr_raw
    have hrk := oneCompRawRank_lt_of_transGen htr_raw; simp only [oneCompRawRank] at hrk; omega
  have hf_strict : StrictMono f := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ a b : Fin P.length, b.1 - a.1 = d → a < b → f a < f b := fun d ↦ by
      induction d with
      | zero => intro a b hd hab; have : a.1 < b.1 := hab; omega
      | succ d ih =>
        intro a b hd hab; have : a.1 < b.1 := hab
        by_cases h1 : a.1 + 1 = b.1
        · rw [show b = ⟨a.1 + 1, by omega⟩ from Fin.ext h1.symm]; exact hf_step a (by omega)
        · have ha1 : a.1 + 1 < P.length := by have := b.isLt; omega
          exact (hf_step a ha1).trans
            (ih ⟨a.1 + 1, ha1⟩ b (by dsimp; omega) (Fin.mk_lt_mk.mpr (by omega)))
    exact hstep (b.1 - a.1) a b rfl hab
  exact sublist_of_strictMono_getElem ⟨f, hf_strict, fun k ↦ (hf_eq k).2⟩

private def oneCompSubDigraph (Q : List α) (hspan : ∀ a : α, a ∈ Q) (iOf : α → Fin Q.length) :
    Digraph (OneCompVertex α Q) where
  Adj u v := (oneComponentNetwork Q hspan).digraph.Adj u v ∧
    ∀ a : α, v.1 = .inr (.inr (.inl a)) → u.1 = .inr (.inl (iOf a))

private lemma oneCompSubDigraph_le (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (iOf : α → Fin Q.length) :
    oneCompSubDigraph Q hspan iOf ≤ (oneComponentNetwork Q hspan).digraph := fun _ _ h ↦ h.1

private lemma oneCompSubDigraph_adj_nonretic (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (iOf : α → Fin Q.length) {u v : OneCompVertex α Q}
    (hv : ¬ (oneComponentNetwork Q hspan).IsReticulate v) :
    (oneCompSubDigraph Q hspan iOf).Adj u v ↔ (oneComponentNetwork Q hspan).digraph.Adj u v := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun a ha ↦ ?_⟩⟩
  have hcount : 1 < Q.count a := (oneCompRaw_keep_iff Q hspan (.inr (.inr (.inl a)))).mp (ha ▸ v.2)
  exact absurd ((oneComponentNetwork_isReticulate_iff Q hspan v).mpr ⟨a, hcount, ha⟩) hv

private lemma oneCompSubDigraph_inDegree_retic (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (iOf : α → Fin Q.length) (hiOf_get : ∀ a : α, Q[iOf a] = a)
    {v : OneCompVertex α Q} (hv : (oneComponentNetwork Q hspan).IsReticulate v) :
    (oneCompSubDigraph Q hspan iOf).inDegree v = 1 := by
  obtain ⟨a, ha, hv_eq⟩ := (oneComponentNetwork_isReticulate_iff Q hspan v).mp hv
  have hkeep := oneCompRaw_keep_iff Q hspan
  rw [Digraph.inDegree_def, show (oneCompSubDigraph Q hspan iOf).inNeighborSet v =
      {⟨.inr (.inl (iOf a)), (hkeep _).mpr trivial⟩} from by
    ext u; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ Subtype.ext (hu.2 a hv_eq), ?_⟩
    rintro rfl; refine ⟨(oneComponentNetwork_adj_iff Q hspan _ _).mpr (.inr (.inr (.inr (.inl
      ⟨iOf a, rfl, (hiOf_get a).symm ▸ ha, by rw [hv_eq, hiOf_get a]⟩)))), fun a' ha' ↦ ?_⟩
    cases Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hv_eq.symm.trans ha'))); rfl, Set.ncard_singleton]

private lemma oneCompSubDigraph_outDegree_retic (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (iOf : α → Fin Q.length) {v : OneCompVertex α Q}
    (hv : (oneComponentNetwork Q hspan).IsReticulate v) :
    (oneCompSubDigraph Q hspan iOf).outDegree v = 1 := by
  obtain ⟨a, _, hv_eq⟩ := (oneComponentNetwork_isReticulate_iff Q hspan v).mp hv
  rw [Digraph.outDegree_def, show (oneCompSubDigraph Q hspan iOf).outNeighborSet v =
      {(oneComponentNetwork Q hspan).taxonVertex (some a)} from by
    ext w; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff]; constructor
    · intro hw; have hNw := hw.1; rw [oneComponentNetwork_adj_iff] at hNw
      rcases hNw with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨a', ha', hw'⟩
      all_goals (try (rw [hv_eq] at h; cases h))
      cases Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hv_eq.symm.trans ha')))
      exact Subtype.ext (hw'.trans (oneComponentNetwork_taxonVertex Q hspan (some a)).symm)
    · rintro rfl; refine ⟨(oneComponentNetwork_adj_iff Q hspan _ _).mpr (.inr (.inr (.inr (.inr
        (.inr ⟨a, hv_eq, oneComponentNetwork_taxonVertex Q hspan _⟩))))),
        fun _ h ↦ by simp [oneComponentNetwork_taxonVertex] at h⟩, Set.ncard_singleton]

private lemma oneCompSubDigraph_spine_outDegree (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    {P : List α} (hnd : P.Nodup) (hlen : P.length = Fintype.card α)
    (f : Fin P.length → Fin Q.length) (hf_get : ∀ k, Q[f k] = P[k])
    (kOf : α → Fin P.length) (hkOf : ∀ a, P[kOf a] = a)
    (i : Fin Q.length) (hi : (.inr (.inl i) : OneCompRawVertex α Q.length) ∈
      {w | ¬ ((oneCompRawDigraph Q).inDegree w = 1 ∧ (oneCompRawDigraph Q).outDegree w = 1)}) :
    (oneCompSubDigraph Q hspan (fun a ↦ f (kOf a))).outDegree ⟨.inr (.inl i), hi⟩ =
      if ∃ k : Fin P.length, f k = i then 2 else 1 := by
  let N := oneComponentNetwork Q hspan; let iOf : α → Fin Q.length := fun a ↦ f (kOf a)
  let D' := oneCompSubDigraph Q hspan iOf
  have hposQ := length_pos_of_span hspan; have hkeep := oneCompRaw_keep_iff Q hspan
  have hbij := lineTree_index_bijective hnd hlen
  have hiOf_get : ∀ a, Q[iOf a] = a := fun a ↦ (hf_get (kOf a)).trans (hkOf a)
  have hiOf_uniq : ∀ a, Q.count a = 1 → ∀ j : Fin Q.length, Q[j] = a → j = iOf a := by
    intro a h1 j hqj
    have hcard1 : #{t : Fin Q.length | Q[t] = a} = 1 := by rw [card_filter_fin_eq_count, h1]
    obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hcard1
    have h1' : j ∈ Finset.univ.filter (fun t : Fin Q.length ↦ Q[t] = a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqj⟩
    have h2' : iOf a ∈ Finset.univ.filter (fun t : Fin Q.length ↦ Q[t] = a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiOf_get a⟩
    rw [ht₀, Finset.mem_singleton] at h1' h2'; exact h1'.trans h2'.symm
  let v : OneCompVertex α Q := ⟨.inr (.inl i), hi⟩
  let c_next : OneCompVertex α Q :=
    if hi1 : i.1 + 1 < Q.length then ⟨.inr (.inl ⟨i.1 + 1, hi1⟩), (hkeep _).mpr trivial⟩
    else N.taxonVertex none
  have hc_next : D'.Adj v c_next := by
    have hnr : ¬ N.IsReticulate c_next := by
      dsimp only [c_next]; split_ifs
      · rw [oneComponentNetwork_isReticulate_iff]; rintro ⟨_, _, h⟩; cases h
      · exact (N.isLeaf_taxonVertex none).not_isReticulate
    rw [oneCompSubDigraph_adj_nonretic Q hspan iOf hnr, oneComponentNetwork_adj_iff]
    dsimp only [c_next]; split_ifs with hi1
    · exact .inr (.inl ⟨i, ⟨i.1 + 1, hi1⟩, rfl, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨congrArg (fun t : Fin Q.length ↦
          (.inr (.inl t) : OneCompRawVertex α Q.length))
        (Fin.ext (by dsimp; have := i.isLt; omega)), oneComponentNetwork_taxonVertex Q hspan none⟩))
  have hc_next_ne : ∀ w : OneCompVertex α Q, D'.Adj v w → w ≠ c_next →
      (w.1 = .inr (.inr (.inl Q[i])) ∧ i = iOf Q[i]) ∨
      (w.1 = .inr (.inr (.inr (some Q[i]))) ∧ Q.count Q[i] = 1) := by
    intro w hw hne; have hNw := hw.1; rw [oneComponentNetwork_adj_iff] at hNw
    rcases hNw with ⟨h, _⟩ | ⟨i', j, hv', hw', hij⟩ | ⟨hv', hw'⟩ |
      ⟨i', hv', _, hw'⟩ | ⟨i', hv', h1, hw'⟩ | ⟨_, h, _⟩
    all_goals try cases h
    · cases Sum.inl.inj (Sum.inr.inj hv'.symm)
      have hi1 : i.1 + 1 < Q.length := by have := j.isLt; omega
      have hj : j = ⟨i.1 + 1, hi1⟩ := Fin.ext (by dsimp; omega)
      exact absurd (Subtype.ext (by dsimp only [c_next]; simp [hi1, hw', hj])) hne
    · have hi1 : ¬ i.1 + 1 < Q.length := by
        have hval := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj hv'.symm)); dsimp at hval; omega
      exact absurd (Subtype.ext (by
        dsimp only [c_next, N]; split_ifs; rw [oneComponentNetwork_taxonVertex]; exact hw')) hne
    · cases Sum.inl.inj (Sum.inr.inj hv'.symm)
      exact .inl ⟨hw', Sum.inl.inj (Sum.inr.inj (hw.2 Q[i] hw'))⟩
    · cases Sum.inl.inj (Sum.inr.inj hv'.symm); exact .inr ⟨hw', h1⟩
  rw [Digraph.outDegree_def]; split_ifs with hex
  · obtain ⟨k, hfk⟩ := hex
    have hi_eq : i = iOf Q[i] := by
      have hqk : Q[f k] = Q[i] := congrArg (fun t : Fin Q.length ↦ Q[t]) hfk
      have hk_eq : k = kOf Q[i] := hbij.1 ((hf_get k).symm.trans (hqk.trans (hkOf Q[i]).symm))
      dsimp only [iOf]; rw [← hk_eq, hfk]
    let c_let : OneCompVertex α Q :=
      if hc : 1 < Q.count Q[i] then ⟨.inr (.inr (.inl Q[i])), (hkeep _).mpr hc⟩
      else N.taxonVertex (some Q[i])
    have hc_let : D'.Adj v c_let := by
      dsimp only [c_let]; split_ifs with hc
      · refine ⟨(oneComponentNetwork_adj_iff Q hspan _ _).mpr
          (.inr (.inr (.inr (.inl ⟨i, rfl, hc, rfl⟩)))), fun a ha ↦ ?_⟩
        cases Sum.inl.inj (Sum.inr.inj (Sum.inr.inj ha))
        exact congrArg (fun t : Fin Q.length ↦ (.inr (.inl t) : OneCompRawVertex α Q.length)) hi_eq
      · have h1 : Q.count Q[i] = 1 := by
          have := Nat.succ_le_of_lt (List.count_pos_iff.mpr (hspan Q[i])); omega
        refine ⟨(oneComponentNetwork_adj_iff Q hspan _ _).mpr (.inr (.inr (.inr (.inr (.inl
          ⟨i, rfl, h1, oneComponentNetwork_taxonVertex Q hspan _⟩))))), fun a ha ↦ ?_⟩
        dsimp only [N] at ha; rw [oneComponentNetwork_taxonVertex] at ha; cases ha
    have hne_nl : c_next ≠ c_let := fun heq ↦ by
      have hval := congrArg Subtype.val heq; dsimp only [c_next, c_let] at hval
      split_ifs at hval <;> cases hval
    have hset : D'.outNeighborSet v = {c_next, c_let} := by
      ext w; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hw; by_cases hwc : w = c_next
        · exact .inl hwc
        · right; apply Subtype.ext
          rcases hc_next_ne w hw hwc with ⟨hw', _⟩ | ⟨hw', h1⟩
          · have hc : 1 < Q.count Q[i] := (hkeep (.inr (.inr (.inl Q[i])))).mp (hw' ▸ w.2)
            dsimp only [c_let]; split_ifs with hif; · exact hw'
            · exact absurd hc hif
          · have hnot : ¬ 1 < Q.count Q[i] := by omega
            dsimp only [c_let, N]; split_ifs with hif; · exact absurd hif hnot
            · rw [oneComponentNetwork_taxonVertex]; exact hw'
      · rintro (rfl | rfl); exacts [hc_next, hc_let]
    rw [hset, Set.ncard_pair hne_nl]
  · have hnot_i : i ≠ iOf Q[i] := fun heq ↦ hex ⟨kOf Q[i], heq.symm⟩
    have hset : D'.outNeighborSet v = {c_next} := by
      ext w; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff]
      refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hc_next⟩; by_contra hwc
      rcases hc_next_ne w hw hwc with ⟨_, hi_eq⟩ | ⟨_, h1⟩
      · exact hnot_i hi_eq
      · exact hnot_i (hiOf_uniq Q[i] h1 i rfl)
    rw [hset, Set.ncard_singleton]

private abbrev oneCompSubS (Q : List α) (hspan : ∀ a : α, a ∈ Q) (iOf : α → Fin Q.length) :
    Set (OneCompVertex α Q) :=
  {w | ¬ ((oneCompSubDigraph Q hspan iOf).inDegree w = 1 ∧
    (oneCompSubDigraph Q hspan iOf).outDegree w = 1)}

private lemma oneCompSubDigraph_S_mem (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    {P : List α} (hnd : P.Nodup) (hlen : P.length = Fintype.card α)
    (f : Fin P.length → Fin Q.length) (hf_get : ∀ k, Q[f k] = P[k])
    (kOf : α → Fin P.length) (hkOf : ∀ a, P[kOf a] = a) :
    let iOf : α → Fin Q.length := fun a ↦ f (kOf a)
    ∀ v : OneCompVertex α Q, v ∈ oneCompSubS Q hspan iOf ↔
      v.1 = .inl () ∨ (∃ k : Fin P.length, v.1 = .inr (.inl (f k))) ∨
        (∃ x : Option α, v.1 = .inr (.inr (.inr x))) := by
  intro iOf v; change ¬ ((oneCompSubDigraph Q hspan iOf).inDegree v = 1 ∧
    (oneCompSubDigraph Q hspan iOf).outDegree v = 1) ↔ _
  have hposQ := length_pos_of_span hspan; have hkeep := oneCompRaw_keep_iff Q hspan
  have hiOf_get : ∀ a, Q[iOf a] = a := fun a ↦ (hf_get (kOf a)).trans (hkOf a)
  have hin_nonretic : ¬ (oneComponentNetwork Q hspan).IsReticulate v →
      (oneCompSubDigraph Q hspan iOf).inDegree v = (oneCompRawDigraph Q).inDegree v.1 := by
    intro hnr
    have hset : (oneCompSubDigraph Q hspan iOf).inNeighborSet v =
        (oneComponentNetwork Q hspan).digraph.inNeighborSet v := by
      ext w; exact oneCompSubDigraph_adj_nonretic Q hspan iOf hnr
    rw [Digraph.inDegree_def, hset, ← Digraph.inDegree_def, oneComponentNetwork_inDegree]
  rcases hv_eq : v.1 with u | i | a | x
  · cases u
    have hin0 : (oneCompSubDigraph Q hspan iOf).inDegree v = 0 := by
      have hnr : ¬ (oneComponentNetwork Q hspan).IsReticulate v := by
        rw [oneComponentNetwork_isReticulate_iff]; rintro ⟨_, _, h⟩; rw [hv_eq] at h; cases h
      rw [hin_nonretic hnr, hv_eq, oneCompRawDigraph_inDegree_root]
    simp [hin0]
  · have hv' : v = ⟨.inr (.inl i), hv_eq ▸ v.2⟩ := Subtype.ext hv_eq
    have hin1 : (oneCompSubDigraph Q hspan iOf).inDegree v = 1 := by
      have hnr : ¬ (oneComponentNetwork Q hspan).IsReticulate v := by
        rw [oneComponentNetwork_isReticulate_iff]; rintro ⟨_, _, h⟩; rw [hv_eq] at h; cases h
      rw [hin_nonretic hnr, hv_eq, oneCompRawDigraph_inDegree_spine Q hposQ i]
    rw [hin1, hv', oneCompSubDigraph_spine_outDegree Q hspan hnd hlen f hf_get kOf hkOf i]
    constructor
    · intro h; split_ifs at h with hex
      · obtain ⟨k, hfk⟩ := hex
        exact .inr (.inl ⟨k, congrArg (fun j : Fin Q.length ↦
          (.inr (.inl j) : OneCompRawVertex α Q.length)) hfk.symm⟩)
      · exact absurd ⟨rfl, rfl⟩ h
    · rintro (h | ⟨k, hk⟩ | ⟨_, h⟩); · cases h
      · have hex : ∃ k : Fin P.length, f k = i := ⟨k, Sum.inl.inj (Sum.inr.inj hk.symm)⟩
        simp [hex]
      · cases h
  · have hret : (oneComponentNetwork Q hspan).IsReticulate v :=
      (oneComponentNetwork_isReticulate_iff Q hspan v).mpr
        ⟨a, (hkeep (.inr (.inr (.inl a)))).mp (hv_eq ▸ v.2), hv_eq⟩
    rw [oneCompSubDigraph_inDegree_retic Q hspan iOf hiOf_get hret,
      oneCompSubDigraph_outDegree_retic Q hspan iOf hret]; simp
  · have hout0 : (oneCompSubDigraph Q hspan iOf).outDegree v = 0 := by
      rw [Digraph.outDegree_eq_zero_iff]; intro w hw; have hNw := hw.1
      rw [oneComponentNetwork_adj_iff] at hNw
      rcases hNw with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
        rw [hv_eq] at h <;> cases h
    simp [hout0]

private lemma oneCompSubDigraph_supp_spine (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (iOf : α → Fin Q.length) {P : List α} (f : Fin P.length → Fin Q.length)
    (hS'_mem : ∀ v : OneCompVertex α Q, v ∈ oneCompSubS Q hspan iOf ↔
      v.1 = .inl () ∨ (∃ k : Fin P.length, v.1 = .inr (.inl (f k))) ∨
        (∃ x : Option α, v.1 = .inr (.inr (.inr x))))
    (j₁ j₂ : ℕ) (hj₂ : j₂ < Q.length) (hj₁ : j₁ ≤ j₂)
    (hbetween : ∀ j : Fin Q.length, j₁ ≤ j.1 → j.1 < j₂ → ¬ ∃ k : Fin P.length, f k = j) :
    ReflTransGen (fun x y ↦ x ∉ oneCompSubS Q hspan iOf ∧ (oneCompSubDigraph Q hspan iOf).Adj x y)
      ⟨.inr (.inl ⟨j₁, by omega⟩), (oneCompRaw_keep_iff Q hspan _).mpr trivial⟩
      ⟨.inr (.inl ⟨j₂, hj₂⟩), (oneCompRaw_keep_iff Q hspan _).mpr trivial⟩ := by
  have hkeep := oneCompRaw_keep_iff Q hspan
  have hdiff : ∀ d : ℕ, ∀ m : ℕ, ∀ hm : m ≤ j₂, j₂ - m = d →
      (∀ j : Fin Q.length, m ≤ j.1 → j.1 < j₂ → ¬ ∃ k : Fin P.length, f k = j) →
      ReflTransGen (fun x y ↦ x ∉ oneCompSubS Q hspan iOf ∧
          (oneCompSubDigraph Q hspan iOf).Adj x y)
        ⟨.inr (.inl ⟨m, by omega⟩), (hkeep _).mpr trivial⟩
        ⟨.inr (.inl ⟨j₂, hj₂⟩), (hkeep _).mpr trivial⟩ := fun d ↦ by
    induction d with
    | zero =>
      intro m hm hd _; have hmj : m = j₂ := by omega
      subst hmj; exact .refl
    | succ d ih =>
      intro m hm hd hbet; have hm_lt : m < j₂ := by omega
      have hm_len : m < Q.length := lt_trans hm_lt hj₂
      have hnotS : (⟨.inr (.inl ⟨m, hm_len⟩), (hkeep _).mpr trivial⟩ : OneCompVertex α Q) ∉
          oneCompSubS Q hspan iOf := by
        rw [hS'_mem]; rintro (h | ⟨k, hk⟩ | ⟨_, h⟩); · cases h
        · exact hbet ⟨m, hm_len⟩ le_rfl hm_lt ⟨k, (Sum.inl.inj (Sum.inr.inj hk)).symm⟩
        · cases h
      have hadj : (oneCompSubDigraph Q hspan iOf).Adj
          ⟨.inr (.inl ⟨m, hm_len⟩), (hkeep _).mpr trivial⟩
          ⟨.inr (.inl ⟨m + 1, by omega⟩), (hkeep _).mpr trivial⟩ :=
        ⟨(oneComponentNetwork_adj_iff Q hspan _ _).mpr
          (.inr (.inl ⟨⟨m, hm_len⟩, ⟨m + 1, by omega⟩, rfl, rfl, rfl⟩)), fun _ h ↦ by cases h⟩
      exact .head ⟨hnotS, hadj⟩
        (ih (m + 1) (by omega) (by omega) fun j h1 h2 ↦ hbet j (by omega) h2)
  exact hdiff (j₂ - j₁) j₁ hj₁ rfl hbetween

private lemma oneCompSubDigraph_supp_none (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (iOf : α → Fin Q.length) {P : List α} (f : Fin P.length → Fin Q.length)
    (hS'_mem : ∀ v : OneCompVertex α Q, v ∈ oneCompSubS Q hspan iOf ↔
      v.1 = .inl () ∨ (∃ k : Fin P.length, v.1 = .inr (.inl (f k))) ∨
        (∃ x : Option α, v.1 = .inr (.inr (.inr x))))
    (j₁ : ℕ) (hj₁ : j₁ < Q.length)
    (hbetween : ∀ j : Fin Q.length, j₁ ≤ j.1 → ¬ ∃ k : Fin P.length, f k = j) :
    ReflTransGen (fun x y ↦ x ∉ oneCompSubS Q hspan iOf ∧ (oneCompSubDigraph Q hspan iOf).Adj x y)
      ⟨.inr (.inl ⟨j₁, hj₁⟩), (oneCompRaw_keep_iff Q hspan _).mpr trivial⟩
      ((oneComponentNetwork Q hspan).taxonVertex none) := by
  have hposQ := length_pos_of_span hspan; have hkeep := oneCompRaw_keep_iff Q hspan
  have hdiff : ∀ d : ℕ, ∀ m : ℕ, (hm : m < Q.length) → Q.length - 1 - m = d →
      (∀ j : Fin Q.length, m ≤ j.1 → ¬ ∃ k : Fin P.length, f k = j) →
      ReflTransGen (fun x y ↦ x ∉ oneCompSubS Q hspan iOf ∧
          (oneCompSubDigraph Q hspan iOf).Adj x y)
        ⟨.inr (.inl ⟨m, hm⟩), (hkeep _).mpr trivial⟩
        ((oneComponentNetwork Q hspan).taxonVertex none) := fun d ↦ by
    induction d with
    | zero =>
      intro m hm hd hbet
      have hnotS : (⟨.inr (.inl ⟨m, hm⟩), (hkeep _).mpr trivial⟩ : OneCompVertex α Q) ∉
          oneCompSubS Q hspan iOf := by
        rw [hS'_mem]; rintro (h | ⟨k, hk⟩ | ⟨_, h⟩); · cases h
        · exact hbet ⟨m, hm⟩ le_rfl ⟨k, (Sum.inl.inj (Sum.inr.inj hk)).symm⟩
        · cases h
      have hm_eq : (⟨m, hm⟩ : Fin Q.length) = ⟨Q.length - 1, Nat.sub_lt hposQ Nat.zero_lt_one⟩ :=
        Fin.ext (by dsimp; omega)
      have hadj : (oneCompSubDigraph Q hspan iOf).Adj
          ⟨.inr (.inl ⟨m, hm⟩), (hkeep _).mpr trivial⟩
          ((oneComponentNetwork Q hspan).taxonVertex none) := by
        rw [oneCompSubDigraph_adj_nonretic Q hspan iOf
          ((oneComponentNetwork Q hspan).isLeaf_taxonVertex none).not_isReticulate,
          oneComponentNetwork_adj_iff]
        exact .inr (.inr (.inl ⟨congrArg (fun t : Fin Q.length ↦
          (.inr (.inl t) : OneCompRawVertex α Q.length)) hm_eq,
          oneComponentNetwork_taxonVertex Q hspan none⟩))
      exact .single ⟨hnotS, hadj⟩
    | succ d ih =>
      intro m hm hd hbet; have hm1 : m + 1 < Q.length := by omega
      have hnotS : (⟨.inr (.inl ⟨m, hm⟩), (hkeep _).mpr trivial⟩ : OneCompVertex α Q) ∉
          oneCompSubS Q hspan iOf := by
        rw [hS'_mem]; rintro (h | ⟨k, hk⟩ | ⟨_, h⟩); · cases h
        · exact hbet ⟨m, hm⟩ le_rfl ⟨k, (Sum.inl.inj (Sum.inr.inj hk)).symm⟩
        · cases h
      have hadj : (oneCompSubDigraph Q hspan iOf).Adj
          ⟨.inr (.inl ⟨m, hm⟩), (hkeep _).mpr trivial⟩
          ⟨.inr (.inl ⟨m + 1, hm1⟩), (hkeep _).mpr trivial⟩ :=
        ⟨(oneComponentNetwork_adj_iff Q hspan _ _).mpr
          (.inr (.inl ⟨⟨m, hm⟩, ⟨m + 1, hm1⟩, rfl, rfl, rfl⟩)), fun _ h ↦ by cases h⟩
      exact .head ⟨hnotS, hadj⟩ (ih (m + 1) hm1 (by omega) fun j hj ↦ hbet j (by omega))
  exact hdiff (Q.length - 1 - j₁) j₁ hj₁ rfl hbetween

private lemma sublist_to_oneComp_displays (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (P : List α) (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length)
    (hsub : List.Sublist P Q) :
    (oneComponentNetwork Q hspan).Displays (lineTreeOfPerm P hnd hlen hpos) := by
  let N := oneComponentNetwork Q hspan; let T := lineTreeOfPerm P hnd hlen hpos
  have hposQ := length_pos_of_span hspan; have hkeep := oneCompRaw_keep_iff Q hspan
  obtain ⟨f, hf_strict, hf_get⟩ := strictMono_getElem_of_sublist hsub
  have hbij := lineTree_index_bijective hnd hlen
  let kOf : α → Fin P.length := fun a ↦ (hbij.2 a).choose
  have hkOf_spec : ∀ a : α, P[kOf a] = a := fun a ↦ (hbij.2 a).choose_spec
  let iOf : α → Fin Q.length := fun a ↦ f (kOf a)
  have hiOf_get : ∀ a : α, Q[iOf a] = a := fun a ↦ (hf_get (kOf a)).trans (hkOf_spec a)
  let D' := oneCompSubDigraph Q hspan iOf
  have hS'_mem := oneCompSubDigraph_S_mem Q hspan hnd hlen f hf_get kOf hkOf_spec
  let toS' : LineTreeVertex α P.length → oneCompSubS Q hspan iOf
    | .inl () => ⟨N.root, (hS'_mem _).mpr (.inl rfl)⟩
    | .inr (.inl k) => ⟨⟨.inr (.inl (f k)), (hkeep _).mpr trivial⟩,
        (hS'_mem _).mpr (.inr (.inl ⟨k, rfl⟩))⟩
    | .inr (.inr x) => ⟨N.taxonVertex x, (hS'_mem _).mpr (.inr (.inr ⟨x, rfl⟩))⟩
  have htoS'_bij : Function.Bijective toS' := by
    refine ⟨?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · rintro (u | k₁ | x) (v | k₂ | y) hEq
      · cases u; cases v; rfl
      · cases u; cases congrArg (fun z ↦ z.1.1) hEq
      · cases u; cases congrArg (fun z ↦ z.1.1) hEq
      · cases v; cases congrArg (fun z ↦ z.1.1) hEq
      · exact congrArg (fun k : Fin P.length ↦ (.inr (.inl k) : LineTreeVertex α P.length))
          (hf_strict.injective (Sum.inl.inj (Sum.inr.inj (congrArg (fun z ↦ z.1.1) hEq))))
      · cases congrArg (fun z ↦ z.1.1) hEq
      · cases v; cases congrArg (fun z ↦ z.1.1) hEq
      · cases congrArg (fun z ↦ z.1.1) hEq
      · exact congrArg (fun z : Option α ↦ (.inr (.inr z) : LineTreeVertex α P.length))
          (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (congrArg (fun z ↦ z.1.1) hEq))))
    · rcases (hS'_mem v).mp hv with h | ⟨k, hk⟩ | ⟨x, hx⟩
      exacts [⟨.inl (), Subtype.ext (Subtype.ext h.symm)⟩,
        ⟨.inr (.inl k), Subtype.ext (Subtype.ext hk.symm)⟩,
        ⟨.inr (.inr x), Subtype.ext (Subtype.ext hx.symm)⟩]
  let e := Equiv.ofBijective toS' htoS'_bij
  have he_root : (e (.inl ())).1 = N.root := rfl
  have he_spine : ∀ k : Fin P.length, (e (.inr (.inl k))).1.1 = .inr (.inl (f k)) := fun _ ↦ rfl
  have he_leaf : ∀ x : Option α, (e (.inr (.inr x))).1 = N.taxonVertex x := fun _ ↦ rfl
  have hS'_det : ∀ x, x ∉ oneCompSubS Q hspan iOf → D'.outDegree x = 1 := fun x hx ↦
    (by simpa [oneCompSubS] using hx : D'.inDegree x = 1 ∧ D'.outDegree x = 1).2
  have hadj_iff : ∀ a b : LineTreeVertex α P.length,
      (suppressVertices D' (oneCompSubS Q hspan iOf)).Adj (e a) (e b) ↔ T.digraph.Adj a b := by
    intro a b; constructor
    · intro hab; rw [suppressVertices_adj] at hab; rcases hab with ⟨m, hm, hmb⟩
      rcases a with u | k | x
      · cases u
        have hm0 : m = ⟨.inr (.inl ⟨0, hposQ⟩), (hkeep _).mpr trivial⟩ := by
          have hNm := hm.1; rw [oneComponentNetwork_adj_iff] at hNm
          rcases hNm with ⟨_, hm'⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
          all_goals (try (rw [he_root, oneComponentNetwork_root] at h; cases h))
          exact Subtype.ext hm'
        subst hm0
        have hstep := oneCompSubDigraph_supp_spine Q hspan iOf f hS'_mem
          0 (f ⟨0, hpos⟩).1 (f ⟨0, hpos⟩).isLt (Nat.zero_le _) fun j _ hj ⟨k, hfk⟩ ↦ by
            have := (hf_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1)) :
              (f ⟨0, hpos⟩).1 ≤ (f k).1); rw [hfk] at this; omega
        have hmk : (e (.inr (.inl ⟨0, hpos⟩))).1 =
            ⟨.inr (.inl ⟨(f ⟨0, hpos⟩).1, (f ⟨0, hpos⟩).isLt⟩), (hkeep _).mpr trivial⟩ :=
          Subtype.ext (by rw [he_spine])
        rw [e.injective (eq_of_reflTransGen_det hS'_det hmb (hmk ▸ hstep)), lineTreeOfPerm_adj,
          lineTreeAdj_def]; exact .inl ⟨rfl, hpos, rfl⟩
      · have hNm := hm.1; rw [oneComponentNetwork_adj_iff] at hNm
        rcases hNm with ⟨h, _⟩ | ⟨i', j, hu, hm', hij⟩ | ⟨hu, hm'⟩ |
          ⟨i', hu, _, hm'⟩ | ⟨i', hu, _, hm'⟩ | ⟨_, h, _⟩
        all_goals (try (rw [he_spine] at h; cases h))
        · have hii' : i' = f k := Sum.inl.inj (Sum.inr.inj (hu.symm.trans (he_spine k)))
          subst hii'
          by_cases hk1 : k.1 + 1 < P.length
          · have hstep := oneCompSubDigraph_supp_spine Q hspan iOf f hS'_mem
              j.1 (f ⟨k.1 + 1, hk1⟩).1 (f ⟨k.1 + 1, hk1⟩).isLt
              (by
                have hlt : (f k).1 < (f ⟨k.1 + 1, hk1⟩).1 :=
                  hf_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)); omega)
              fun j' hj1' hj2' ⟨k', hfk'⟩ ↦ by
                have hlt : k.1 < k'.1 := hf_strict.lt_iff_lt.mp
                  (by rw [hfk']; exact Fin.mk_lt_mk.mpr (by omega))
                have hle := hf_strict.monotone
                  (Fin.mk_le_mk.mpr hlt : (⟨k.1 + 1, hk1⟩ : Fin P.length) ≤ k')
                rw [hfk'] at hle; change (f ⟨k.1 + 1, hk1⟩).1 ≤ j'.1 at hle; omega
            have hmk : (e (.inr (.inl ⟨k.1 + 1, hk1⟩))).1 =
                ⟨.inr (.inl ⟨(f ⟨k.1 + 1, hk1⟩).1, (f ⟨k.1 + 1, hk1⟩).isLt⟩),
                  (hkeep _).mpr trivial⟩ := Subtype.ext (by rw [he_spine])
            have hrk : ReflTransGen (fun x y ↦ x ∉ oneCompSubS Q hspan iOf ∧ D'.Adj x y) m
                (e (.inr (.inl ⟨k.1 + 1, hk1⟩))).1 := by
              rw [show m = ⟨.inr (.inl ⟨j.1, j.isLt⟩), (hkeep _).mpr trivial⟩
                from Subtype.ext hm', hmk]; exact hstep
            rw [e.injective (eq_of_reflTransGen_det hS'_det hmb hrk), lineTreeOfPerm_adj,
              lineTreeAdj_def]; exact .inr (.inl ⟨k, ⟨k.1 + 1, hk1⟩, rfl, rfl, rfl⟩)
          · have hstep := oneCompSubDigraph_supp_none Q hspan iOf f hS'_mem
              j.1 j.isLt fun j' hj' ⟨k', hfk'⟩ ↦ by
                have hlt : k.1 < k'.1 := hf_strict.lt_iff_lt.mp
                  (by rw [hfk']; exact Fin.mk_lt_mk.mpr (by omega))
                have := k'.isLt; omega
            have hrn : ReflTransGen (fun x y ↦ x ∉ oneCompSubS Q hspan iOf ∧ D'.Adj x y) m
                (e (.inr (.inr none))).1 := by
              rw [show m = ⟨.inr (.inl ⟨j.1, j.isLt⟩), (hkeep _).mpr trivial⟩
                from Subtype.ext hm', he_leaf]; exact hstep
            rw [e.injective (eq_of_reflTransGen_det hS'_det hmb hrn), lineTreeOfPerm_adj,
              lineTreeAdj_def]
            exact .inr (.inr (.inr ⟨hpos, congrArg (fun t : Fin P.length ↦
              (.inr (.inl t) : LineTreeVertex α P.length))
              (Fin.ext (by dsimp; have := k.isLt; omega)), rfl⟩))
        · have hi' : f k = ⟨Q.length - 1, Nat.sub_lt hposQ Nat.zero_lt_one⟩ :=
            Sum.inl.inj (Sum.inr.inj ((he_spine k).symm.trans hu))
          have hkl : k = ⟨P.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := by
            by_contra hne; have hne_val : k.1 ≠ P.length - 1 := fun h ↦ hne (Fin.ext h)
            have hk1 : k.1 + 1 < P.length := by have := k.isLt; omega
            have hlt : Q.length - 1 < (f ⟨k.1 + 1, hk1⟩).1 := by
              have hlt' : (f k).1 < (f ⟨k.1 + 1, hk1⟩).1 :=
                hf_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
              rw [hi'] at hlt'; exact hlt'
            have := (f ⟨k.1 + 1, hk1⟩).isLt; omega
          have hmeq : m = (e (.inr (.inr none))).1 := Subtype.ext (by
            dsimp only [N] at *; rw [he_leaf, oneComponentNetwork_taxonVertex]; exact hm')
          rw [hmeq] at hmb; rw [e.injective (eq_of_reflTransGen_det hS'_det hmb .refl),
            lineTreeOfPerm_adj, lineTreeAdj_def]
          exact .inr (.inr (.inr ⟨hpos, congrArg (fun t : Fin P.length ↦
            (.inr (.inl t) : LineTreeVertex α P.length)) hkl, rfl⟩))
        · have hii' : i' = f k := Sum.inl.inj (Sum.inr.inj (hu.symm.trans (he_spine k)))
          subst hii'
          have hnotS : m ∉ oneCompSubS Q hspan iOf := by
            rw [hS'_mem]; rintro (h | ⟨_, h⟩ | ⟨_, h⟩) <;> rw [hm'] at h <;> cases h
          have hadj_leaf : D'.Adj m (e (.inr (.inr (some P[k])))).1 := by
            rw [he_leaf, oneCompSubDigraph_adj_nonretic Q hspan iOf
                (N.isLeaf_taxonVertex _).not_isReticulate, oneComponentNetwork_adj_iff]
            exact .inr (.inr (.inr (.inr (.inr ⟨Q[f k], hm',
              by dsimp only [N]; rw [oneComponentNetwork_taxonVertex, hf_get]⟩))))
          rw [e.injective (eq_of_reflTransGen_det hS'_det hmb (.single ⟨hnotS, hadj_leaf⟩)),
            lineTreeOfPerm_adj, lineTreeAdj_def]; exact .inr (.inr (.inl ⟨k, rfl, rfl⟩))
        · have hii' : i' = f k := Sum.inl.inj (Sum.inr.inj (hu.symm.trans (he_spine k)))
          subst hii'
          have hmeq : m = (e (.inr (.inr (some P[k])))).1 := Subtype.ext (by
            rw [he_leaf]; dsimp only [N]
            rw [oneComponentNetwork_taxonVertex, ← hf_get k]; exact hm')
          rw [hmeq] at hmb; rw [e.injective (eq_of_reflTransGen_det hS'_det hmb .refl),
            lineTreeOfPerm_adj, lineTreeAdj_def]; exact .inr (.inr (.inl ⟨k, rfl, rfl⟩))
      · exfalso; have hNm := hm.1; rw [oneComponentNetwork_adj_iff] at hNm
        rcases hNm with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
          rw [he_leaf, oneComponentNetwork_taxonVertex] at h <;> cases h
    · intro hab; rw [lineTreeOfPerm_adj, lineTreeAdj_def] at hab; rw [suppressVertices_adj]
      rcases hab with ⟨rfl, _, rfl⟩ | ⟨k₁, k₂, rfl, rfl, hk₁₂⟩ | ⟨k, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · refine ⟨⟨.inr (.inl ⟨0, hposQ⟩), (hkeep _).mpr trivial⟩, ?_, ?_⟩
        · rw [oneCompSubDigraph_adj_nonretic Q hspan iOf
              (by rw [oneComponentNetwork_isReticulate_iff]; rintro ⟨_, _, h⟩; cases h),
            oneComponentNetwork_adj_iff]; exact .inl ⟨rfl, rfl⟩
        · have hstep := oneCompSubDigraph_supp_spine Q hspan iOf f hS'_mem
            0 (f ⟨0, hpos⟩).1 (f ⟨0, hpos⟩).isLt (Nat.zero_le _) fun j _ hj ⟨k, hfk⟩ ↦ by
              have := (hf_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1)) :
                (f ⟨0, hpos⟩).1 ≤ (f k).1); rw [hfk] at this; omega
          have hmk : (e (.inr (.inl ⟨0, hpos⟩))).1 =
              ⟨.inr (.inl ⟨(f ⟨0, hpos⟩).1, (f ⟨0, hpos⟩).isLt⟩), (hkeep _).mpr trivial⟩ :=
            Subtype.ext (by rw [he_spine])
          rw [hmk]; exact hstep
      · by_cases hlt1 : (f k₁).1 + 1 < Q.length
        · refine ⟨⟨.inr (.inl ⟨(f k₁).1 + 1, hlt1⟩), (hkeep _).mpr trivial⟩, ?_, ?_⟩
          · rw [oneCompSubDigraph_adj_nonretic Q hspan iOf
                (by rw [oneComponentNetwork_isReticulate_iff]; rintro ⟨_, _, h⟩; cases h),
              oneComponentNetwork_adj_iff]
            exact .inr (.inl ⟨f k₁, ⟨(f k₁).1 + 1, hlt1⟩, rfl, rfl, rfl⟩)
          · have hlt_f : (f k₁).1 < (f k₂).1 := hf_strict (Fin.mk_lt_mk.mpr (by omega))
            have hstep := oneCompSubDigraph_supp_spine Q hspan iOf f hS'_mem
              ((f k₁).1 + 1) (f k₂).1 (f k₂).isLt hlt_f fun j hj1 hj2 ⟨k', hfk'⟩ ↦ by
                have hlt1' : k₁.1 < k'.1 := hf_strict.lt_iff_lt.mp
                  (by rw [hfk']; exact Fin.mk_lt_mk.mpr (by omega))
                have hlt2' : k'.1 < k₂.1 := hf_strict.lt_iff_lt.mp (by rw [hfk']; exact hj2)
                omega
            have hmk : (e (.inr (.inl k₂))).1 =
                ⟨.inr (.inl ⟨(f k₂).1, (f k₂).isLt⟩), (hkeep _).mpr trivial⟩ :=
              Subtype.ext (by rw [he_spine])
            rw [hmk]; exact hstep
        · exfalso; have hlt_f : (f k₁).1 < (f k₂).1 := hf_strict (Fin.mk_lt_mk.mpr (by omega))
          have := (f k₂).isLt; omega
      · by_cases hcount : 1 < Q.count P[k]
        · refine ⟨⟨.inr (.inr (.inl P[k])), (hkeep _).mpr hcount⟩, ?_, ?_⟩
          · refine ⟨?_, fun a ha ↦ ?_⟩
            · rw [oneComponentNetwork_adj_iff]
              exact .inr (.inr (.inr (.inl ⟨f k, rfl,
                by rw [hf_get]; exact hcount, by rw [hf_get]⟩)))
            · cases Sum.inl.inj (Sum.inr.inj (Sum.inr.inj ha))
              have hk_eq : k = kOf P[k] := hbij.1 (hkOf_spec P[k]).symm
              rw [he_spine]; dsimp only [iOf]; rw [← hk_eq]
          · have hnotS : (⟨.inr (.inr (.inl P[k])), (hkeep _).mpr hcount⟩ :
                OneCompVertex α Q) ∉ oneCompSubS Q hspan iOf := by
              rw [hS'_mem]; rintro (h | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h
            refine .single ⟨hnotS, ?_⟩
            rw [he_leaf, oneCompSubDigraph_adj_nonretic Q hspan iOf
                (N.isLeaf_taxonVertex _).not_isReticulate, oneComponentNetwork_adj_iff]
            exact .inr (.inr (.inr (.inr (.inr ⟨P[k], rfl,
              by dsimp only [N]; rw [oneComponentNetwork_taxonVertex]⟩))))
        · have h1 : Q.count P[k] = 1 := by
            have := Nat.succ_le_of_lt (List.count_pos_iff.mpr (hspan P[k])); omega
          refine ⟨(e (.inr (.inr (some P[k])))).1, ?_, .refl⟩
          rw [he_leaf, oneCompSubDigraph_adj_nonretic Q hspan iOf
              (N.isLeaf_taxonVertex _).not_isReticulate, oneComponentNetwork_adj_iff]
          exact .inr (.inr (.inr (.inr (.inl ⟨f k, rfl, by rw [hf_get]; exact h1,
            by dsimp only [N]; rw [oneComponentNetwork_taxonVertex, hf_get]⟩))))
      · by_cases hlt1 : (f ⟨P.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩).1 + 1 < Q.length
        · refine ⟨⟨.inr (.inl ⟨(f ⟨P.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩).1 + 1, hlt1⟩),
              (hkeep _).mpr trivial⟩, ?_, ?_⟩
          · rw [oneCompSubDigraph_adj_nonretic Q hspan iOf
                (by rw [oneComponentNetwork_isReticulate_iff]; rintro ⟨_, _, h⟩; cases h),
              oneComponentNetwork_adj_iff]
            exact .inr (.inl ⟨f _, ⟨_, hlt1⟩, rfl, rfl, rfl⟩)
          · exact oneCompSubDigraph_supp_none Q hspan iOf f hS'_mem _ hlt1 fun j hj ⟨k', hfk'⟩ ↦ by
              have hlt : (⟨P.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ :
                  Fin P.length).1 < k'.1 :=
                hf_strict.lt_iff_lt.mp (by rw [hfk']; exact Fin.mk_lt_mk.mpr (by omega))
              have := k'.isLt; dsimp at hlt; omega
        · have hflast : f ⟨P.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ =
              ⟨Q.length - 1, Nat.sub_lt hposQ Nat.zero_lt_one⟩ := by
            have := (f ⟨P.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩).isLt
            exact Fin.ext (by dsimp; omega)
          refine ⟨N.taxonVertex none, ?_, .refl⟩
          rw [oneCompSubDigraph_adj_nonretic Q hspan iOf
              (N.isLeaf_taxonVertex none).not_isReticulate, oneComponentNetwork_adj_iff]
          exact .inr (.inr (.inl ⟨by rw [he_spine, hflast],
            oneComponentNetwork_taxonVertex Q hspan none⟩))
  let N' := T.mapEquiv e
  rw [(oneComponentNetwork_isTreeChild Q hspan).displays_iff_spanning]
  refine ⟨lineTreeOfPerm_isTree P hnd hlen hpos, D', oneCompSubDigraph_le Q hspan iOf,
    fun v hv ↦ oneCompSubDigraph_inDegree_retic Q hspan iOf hiOf_get hv,
    fun u v hv ↦ oneCompSubDigraph_adj_nonretic Q hspan iOf hv, N', ?_,
    by dsimp only [T, N, N']; rw [mapEquiv_root, lineTreeOfPerm_root]; exact he_root,
    fun x ↦ by
      dsimp only [T, N, N']; rw [mapEquiv_taxonVertex, lineTreeOfPerm_taxonVertex]; exact he_leaf x,
    ⟨(T.isoMapEquiv e).symm⟩⟩
  ext a b; dsimp only [N']; rw [mapEquiv_digraph_adj]
  simpa [e.apply_symm_apply] using (hadj_iff (e.symm a) (e.symm b)).symm

/-- **Display characterization for `oneComponentNetwork Q hspan`**: the one-component tree-child
network `N(Q)` displays `lineTreeOfPerm P hnd hlen hpos` if and only if `List.Sublist P Q`. -/
theorem oneComponentNetwork_displays_lineTreeOfPerm_iff (Q : List α) (hspan : ∀ a : α, a ∈ Q)
    (P : List α) (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length) :
    (oneComponentNetwork Q hspan).Displays (lineTreeOfPerm P hnd hlen hpos) ↔ List.Sublist P Q :=
  ⟨oneComp_displays_to_sublist Q hspan P hnd hlen hpos,
   sublist_to_oneComp_displays Q hspan P hnd hlen hpos⟩

/-- **Arbitrary line-tree display corollary**: a line tree `T` on `Option α` with a bottom cherry
`{some a, none}` is displayed by `oneComponentNetwork Q hspan` if and only if the unique
permutation `P` corresponding to `T` (via `IsLineTree.existsUnique_iso_lineTreeOfPerm`) is a
subsequence of `Q`. -/
theorem oneComponentNetwork_displays_lineTree_iff {V : Type*} [Fintype V] [DecidableEq V]
    (Q : List α) (hspan : ∀ a : α, a ∈ Q) {T : PhylogeneticNetwork V (Option α)}
    (hLine : T.IsLineTree) (hCherry : ∃ a : α, T.IsCherry (some a) none) :
    (oneComponentNetwork Q hspan).Displays T ↔
      ∃ P : List α, ∃ (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length),
        Nonempty (T.Iso (lineTreeOfPerm P hnd hlen hpos)) ∧ List.Sublist P Q := by
  constructor
  · intro hdisp
    obtain ⟨P, ⟨hnd, hlen, hpos, ⟨φ⟩⟩, _⟩ := hLine.existsUnique_iso_lineTreeOfPerm hCherry
    refine ⟨P, hnd, hlen, hpos, ⟨φ⟩, ?_⟩
    rw [← oneComponentNetwork_displays_lineTreeOfPerm_iff Q hspan P hnd hlen hpos]
    exact (Displays.congr_right φ).mp hdisp
  · rintro ⟨P, hnd, hlen, hpos, ⟨φ⟩, hsub⟩
    rw [Displays.congr_right φ, oneComponentNetwork_displays_lineTreeOfPerm_iff]; exact hsub

end Displays

section Examples

/-- Non-vacuity witness on `Fin 3`: `Q = [0, 1, 2, 0]` yields a tree-child network of
hybridization number `1` displaying `[0, 1, 2]` and `[1, 2, 0]` and not `[2, 1, 0]`. -/
theorem oneComponentNetwork_fin3_example :
    let Q : List (Fin 3) := [0, 1, 2, 0]
    have hspan : ∀ a : Fin 3, a ∈ Q := fun a ↦ by fin_cases a <;> decide
    (oneComponentNetwork Q hspan).IsTreeChild ∧
    (oneComponentNetwork Q hspan).hybridizationNumber = 1 ∧
    (oneComponentNetwork Q hspan).Displays
      (lineTreeOfPerm [0, 1, 2] (by decide) (by decide) (by decide)) ∧
    (oneComponentNetwork Q hspan).Displays
      (lineTreeOfPerm [1, 2, 0] (by decide) (by decide) (by decide)) ∧
    ¬ (oneComponentNetwork Q hspan).Displays
      (lineTreeOfPerm [2, 1, 0] (by decide) (by decide) (by decide)) := by
  intro Q hspan; refine ⟨oneComponentNetwork_isTreeChild Q hspan, ?_, ?_, ?_, ?_⟩
  · rw [oneComponentNetwork_hybridizationNumber Q hspan]; decide
  · rw [oneComponentNetwork_displays_lineTreeOfPerm_iff]
    exact .cons_cons 0 (.cons_cons 1 (.cons_cons 2 (.cons 0 .slnil)))
  · rw [oneComponentNetwork_displays_lineTreeOfPerm_iff]
    exact .cons 0 (.cons_cons 1 (.cons_cons 2 (.cons_cons 0 .slnil)))
  · rw [oneComponentNetwork_displays_lineTreeOfPerm_iff]; intro h; dsimp only [Q] at h
    cases h with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with
      | cons _ h3 | cons_cons _ h3 => exact absurd h3.length_le (by simp)

end Examples

end OneComponent

end PaperLib.PhylogeneticNetwork
