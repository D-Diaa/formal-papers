module

public import PaperLib.Combinatorics.RecursiveTree.LevelStructure
public import PaperLib.Combinatorics.RecursiveTree.Port
public import PaperLib.Combinatorics.RecursiveTree.Weighted

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Leaf-Distance Rank, Path-Type Subtrees, and Unique Path PORTs

This module develops leaf-distance rank, subtree-rank statistics, path-type (unary chain) subtrees,
relabeling invariance, and the canonical chain PORT on `OrderedTree α` and
`PlaneOrientedRecursiveTree (k + 1)`:

1. **Leaf-distance rank (`OrderedTree.rank`, `OrderedTree.rankList`)**: minimum edge distance from
   the root of an ordered tree to a leaf, with exact lower-bound characterization
   (`OrderedTree.le_rank_node_iff`), comparisons with `OrderedTree.leafPaths`, `OrderedTree.height`,
   and `OrderedTree.numNonleaves`, subtree-rank counting (`OrderedTree.rankSubtreeCount`,
   `OrderedTree.geRankSubtreeCount`), and maximum subtree rank (`OrderedTree.maxRank`,
   `OrderedTree.sum_range_rankSubtreeCount`).
2. **Path-type subtrees (`OrderedTree.IsPathType`) and unique path PORTs
   (`PlaneOrientedRecursiveTree.uniquePathPORT`)**: unary chains in `OrderedTree α` satisfying
   `nodeCount = rank + 1` and `rank = height`, strict rank decrease on proper subtrees
   (`OrderedTree.IsPathType.no_proper_subtree_eq_rank`), path-type subtree counts
   (`OrderedTree.pathTypeCount`, `OrderedTree.maxPathTypeRank`), and existence and uniqueness of
   the chain PORT `1 → 2 → ⋯ → (k + 1)` attaining `IsPathType` or root rank `k` on `k + 1`
   vertices.
3. **Relabeling invariance under `OrderedTree.map`**: injectivity and preservation of `subtrees`,
   `rank`, `IsPathType`, subtree-rank counts, and (for order-preserving/reflecting maps)
   `IsHeapOrdered`.

## Main declarations

- `OrderedTree.rank`, `OrderedTree.rankList`, `OrderedTree.rank_def`, `OrderedTree.rank_leaf`,
  `OrderedTree.rank_singleton`, `OrderedTree.rank_node_of_ne_nil`,
  `OrderedTree.rank_eq_zero_iff_isLeaf`, `OrderedTree.le_rank_node_iff`,
  `OrderedTree.rank_le_length_sub_one_of_mem_leafPaths`,
  `OrderedTree.exists_mem_leafPaths_length_eq_rank_add_one`, `OrderedTree.rank_le_height`,
  `OrderedTree.rank_le_numNonleaves`: leaf-distance rank and path/height relations.
- `OrderedTree.rankSubtreeCount`, `OrderedTree.geRankSubtreeCount`, `OrderedTree.maxRank`,
  `OrderedTree.rank_le_maxRank`, `OrderedTree.rank_le_maxRank_of_mem_subtrees`,
  `OrderedTree.maxRank_lt_nodeCount`, `OrderedTree.sum_range_rankSubtreeCount`: subtree-rank
  statistics and partition of `nodeCount`.
- `OrderedTree.IsPathType`, `OrderedTree.isPathType_iff`,
  `OrderedTree.instDecidablePredIsPathType`, `OrderedTree.IsPathType.nodeCount_eq_rank_add_one`,
  `OrderedTree.IsPathType.rank_eq_height`, `OrderedTree.IsPathType.no_proper_subtree_eq_rank`,
  `OrderedTree.pathTypeCount`, `OrderedTree.maxPathTypeRank`,
  `OrderedTree.maxPathTypeRank_le_maxRank`, `OrderedTree.le_maxRank_of_pathTypeCount_pos`:
  path-type subtrees and counts.
- `OrderedTree.map_injective`, `OrderedTree.rank_map`, `OrderedTree.isPathType_map_iff`,
  `OrderedTree.subtrees_map`, `OrderedTree.isHeapOrdered_map_iff_on`,
  `OrderedTree.isHeapOrdered_map_of_strictMono`: relabeling injectivity and order/rank invariance.
- `PlaneOrientedRecursiveTree.uniquePathPORT`,
  `PlaneOrientedRecursiveTree.isPathType_uniquePathPORT`,
  `PlaneOrientedRecursiveTree.rank_uniquePathPORT`,
  `PlaneOrientedRecursiveTree.eq_uniquePathPORT_of_isPathType`,
  `PlaneOrientedRecursiveTree.eq_uniquePathPORT_of_rank_eq`: canonical chain PORT and uniqueness.
-/

@[expose] public section

open scoped Nat

namespace OrderedTree

/-! ### 1. Leaf-Distance Rank, Subtree-Rank Counts, and Maximum Rank -/

section Rank

variable {α : Type*}

mutual
  /-- Minimum edge distance from the root of `t` to a leaf (`0` on a leaf and
  `1 + rankList cs` on a node with nonempty child list `cs`). -/
  def rank : OrderedTree α → ℕ
    | .node _ [] => 0
    | .node _ (c :: cs) => 1 + rankList (c :: cs)

  /-- Minimum `rank` across a list of ordered trees (`0` on `[]`, `c.rank` on `[c]`, and
  `min c.rank (rankList (d :: ds))` on `c :: d :: ds`). -/
  def rankList : List (OrderedTree α) → ℕ
    | [] => 0
    | [c] => rank c
    | c :: d :: ds => min (rank c) (rankList (d :: ds))
end

/-- Definitional characterization of `OrderedTree.rank`. -/
theorem rank_def : ∀ t : OrderedTree α,
    t.rank = match t with | .node _ [] => 0 | .node _ (c :: cs) => 1 + rankList (c :: cs)
  | .node _ [] => rfl
  | .node _ (_ :: _) => rfl

/-- Definitional characterization of `OrderedTree.rankList`. -/
theorem rankList_def : ∀ cs : List (OrderedTree α),
    rankList cs = match cs with
      | [] => 0 | [c] => rank c | c :: d :: ds => min (rank c) (rankList (d :: ds))
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

@[simp, grind =] theorem rankList_nil : rankList ([] : List (OrderedTree α)) = 0 := rfl

@[simp, grind =] theorem rankList_singleton (c : OrderedTree α) : rankList [c] = c.rank := rfl

@[simp, grind =]
theorem rankList_cons_cons (c d : OrderedTree α) (ds : List (OrderedTree α)) :
    rankList (c :: d :: ds) = min c.rank (rankList (d :: ds)) := rfl

/-- A single-vertex leaf tree `node l []` has leaf-distance rank `0`. -/
@[simp, grind =] theorem rank_leaf (l : α) : (node l []).rank = 0 := rfl

/-- A unary node `node l [c]` has rank `1 + c.rank`. -/
@[simp, grind =]
theorem rank_singleton (l : α) (c : OrderedTree α) : (node l [c]).rank = 1 + c.rank := rfl

/-- For a node with a nonempty child list `cs`, `(node l cs).rank = 1 + rankList cs`. -/
theorem rank_node_of_ne_nil (l : α) :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] → (node l cs).rank = 1 + rankList cs
  | [], hcs => absurd rfl hcs
  | _ :: _, _ => rfl

/-- `rankList cs` is less than or equal to `c.rank` for every `c ∈ cs`. -/
theorem rankList_le_of_mem {c : OrderedTree α} :
    ∀ {cs : List (OrderedTree α)}, c ∈ cs → rankList cs ≤ c.rank
  | [], hc => nomatch hc
  | [_], hc => by rcases List.mem_singleton.mp hc with rfl; exact le_rfl
  | _ :: _ :: _, hc => by
    rw [rankList_cons_cons]
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (rankList_le_of_mem hrest)

/-- Every nonempty tree list `cs` contains a tree achieving `rankList cs`. -/
theorem exists_mem_rank_eq_rankList :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] → ∃ c ∈ cs, c.rank = rankList cs
  | [], hcs => absurd rfl hcs
  | [c], _ => ⟨c, List.mem_cons_self, rfl⟩
  | c :: d :: ds, _ => by
    obtain ⟨m, hm, hmeq⟩ := exists_mem_rank_eq_rankList (List.cons_ne_nil d ds)
    rw [rankList_cons_cons]
    by_cases h : c.rank ≤ rankList (d :: ds)
    · exact ⟨c, List.mem_cons_self, (Nat.min_eq_left h).symm⟩
    · exact ⟨m, List.mem_cons_of_mem c hm, by rw [hmeq, Nat.min_eq_right (by omega)]⟩

/-- For a nonempty tree list `cs`, `k ≤ rankList cs` iff `k ≤ c.rank` for all `c ∈ cs`. -/
theorem le_rankList_iff {k : ℕ} {cs : List (OrderedTree α)} (hcs : cs ≠ []) :
    k ≤ rankList cs ↔ ∀ c ∈ cs, k ≤ c.rank :=
  ⟨fun hk _ hc ↦ Nat.le_trans hk (rankList_le_of_mem hc), fun h ↦ by
    obtain ⟨m, hm, hmeq⟩ := exists_mem_rank_eq_rankList hcs
    exact hmeq ▸ h m hm⟩

/-- An ordered tree has leaf-distance rank `0` iff it is a leaf. -/
theorem rank_eq_zero_iff_isLeaf : ∀ t : OrderedTree α, t.rank = 0 ↔ t.IsLeaf
  | .node _ [] => by simp
  | .node l (c :: cs) => by rw [rank_node_of_ne_nil l (List.cons_ne_nil c cs)]; simp

/-- Lower-bound characterization for the leaf-distance rank of `node l cs`:
`k ≤ (node l cs).rank ↔ k = 0 ∨ (cs ≠ [] ∧ ∀ c ∈ cs, k - 1 ≤ c.rank)`. -/
theorem le_rank_node_iff (k : ℕ) (l : α) (cs : List (OrderedTree α)) :
    k ≤ (node l cs).rank ↔ k = 0 ∨ (cs ≠ [] ∧ ∀ c ∈ cs, k - 1 ≤ c.rank) := by
  cases k with
  | zero => simp
  | succ m =>
    cases cs with
    | nil => simp
    | cons c ds =>
      have hne : c :: ds ≠ [] := List.cons_ne_nil c ds
      rw [rank_node_of_ne_nil l hne, Nat.add_sub_cancel]
      simp only [Nat.succ_ne_zero, ne_eq, hne, not_false_eq_true, true_and, false_or]
      rw [Nat.add_comm 1 (rankList (c :: ds)), Nat.add_le_add_iff_right]
      exact le_rankList_iff hne

/-- `(node l cs).rank ≤ 1 + c.rank` for every direct child `c ∈ cs`. -/
theorem rank_node_le_succ_of_mem {l : α} {cs : List (OrderedTree α)} {c : OrderedTree α}
    (hc : c ∈ cs) : (node l cs).rank ≤ 1 + c.rank := by
  rw [rank_node_of_ne_nil l (List.ne_nil_of_mem hc)]
  exact Nat.add_le_add_left (rankList_le_of_mem hc) 1

/-- Every root-to-leaf path in `t.leafPaths` has edge length `p.length - 1` at least `t.rank`. -/
theorem rank_le_length_sub_one_of_mem_leafPaths (t : OrderedTree α) :
    ∀ p ∈ t.leafPaths, t.rank ≤ p.length - 1 := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil =>
      intro p hp
      simp only [leafPaths_leaf, List.mem_singleton] at hp
      subst hp; simp
    | cons c ds =>
      intro p hp
      have hne := List.cons_ne_nil c ds
      rw [leafPaths_node_of_ne_nil l hne, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      rcases List.mem_flatten.mp hq with ⟨ps, hps, hqps⟩
      rcases List.mem_map.mp hps with ⟨d, hd, rfl⟩
      have hq_ge := ih d hd q hqps
      have hq_ne : q ≠ [] := by
        cases d with
        | node dl dcs =>
          cases dcs with
          | nil =>
            simp only [leafPaths_leaf, List.mem_singleton] at hqps
            subst hqps; simp
          | cons dc dds =>
            rw [leafPaths_node_of_ne_nil dl (List.cons_ne_nil dc dds), List.mem_map] at hqps
            rcases hqps with ⟨_, _, rfl⟩; simp
      have hq_pos : 1 ≤ q.length := List.length_pos_iff.mpr hq_ne
      have hd_ge := rankList_le_of_mem hd
      rw [rank_node_of_ne_nil l hne, List.length_cons]
      omega

/-- Every ordered tree contains a root-to-leaf path of vertex length `t.rank + 1`. -/
theorem exists_mem_leafPaths_length_eq_rank_add_one (t : OrderedTree α) :
    ∃ p ∈ t.leafPaths, p.length = t.rank + 1 := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => exact ⟨[l], by simp, by simp⟩
    | cons c ds =>
      have hne := List.cons_ne_nil c ds
      obtain ⟨m, hm, hmeq⟩ := exists_mem_rank_eq_rankList hne
      obtain ⟨q, hqm, hqlen⟩ := ih m hm
      refine ⟨l :: q, ?_, ?_⟩
      · rw [leafPaths_node_of_ne_nil l hne, List.mem_map]
        exact ⟨q, List.mem_flatten.mpr ⟨m.leafPaths, List.mem_map.mpr ⟨m, hm, rfl⟩, hqm⟩, rfl⟩
      · rw [rank_node_of_ne_nil l hne, ← hmeq, List.length_cons, hqlen]; omega

/-- The leaf-distance rank of an ordered tree never exceeds its edge-length height. -/
theorem rank_le_height (t : OrderedTree α) : t.rank ≤ t.height := by
  obtain ⟨p, hp, hplen⟩ := t.exists_mem_leafPaths_length_eq_rank_add_one
  have hle := t.mem_leafPaths_length_sub_one_le_height p hp
  omega

/-- The leaf-distance rank of an ordered tree never exceeds its number of internal vertices. -/
theorem rank_le_numNonleaves (t : OrderedTree α) : t.rank ≤ t.numNonleaves :=
  Nat.le_trans t.rank_le_height t.height_le_numNonleaves

@[simp, grind =]
theorem rank_chainTree (a : α) : ∀ n : ℕ, (chainTree a n).rank = n
  | 0 => rfl
  | n + 1 => by rw [chainTree_succ, rank_singleton, rank_chainTree a n, Nat.add_comm]

/-- Number of subtrees in `t.subtrees` having leaf-distance rank equal to `k`. -/
def rankSubtreeCount (t : OrderedTree α) (k : ℕ) : ℕ :=
  t.subtrees.countP (fun s ↦ s.rank == k)

/-- Definitional characterization of `OrderedTree.rankSubtreeCount`. -/
theorem rankSubtreeCount_def (t : OrderedTree α) (k : ℕ) :
    t.rankSubtreeCount k = t.subtrees.countP (fun s ↦ s.rank == k) := rfl

/-- Number of subtrees in `t.subtrees` having leaf-distance rank at least `k`. -/
def geRankSubtreeCount (t : OrderedTree α) (k : ℕ) : ℕ :=
  t.subtrees.countP (fun s ↦ decide (k ≤ s.rank))

/-- Definitional characterization of `OrderedTree.geRankSubtreeCount`. -/
theorem geRankSubtreeCount_def (t : OrderedTree α) (k : ℕ) :
    t.geRankSubtreeCount k = t.subtrees.countP (fun s ↦ decide (k ≤ s.rank)) := rfl

/-- Maximum leaf-distance rank among all subtrees in `t.subtrees`. -/
def maxRank (t : OrderedTree α) : ℕ :=
  (t.subtrees.map rank).foldr max 0

/-- Definitional characterization of `OrderedTree.maxRank`. -/
theorem maxRank_def (t : OrderedTree α) :
    t.maxRank = (t.subtrees.map rank).foldr max 0 := rfl

private theorem le_foldr_max_of_mem {x : ℕ} :
    ∀ {l : List ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], hx => nomatch hx
  | _ :: _, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max_of_mem hrest) (Nat.le_max_right _ _)

private theorem foldr_max_lt_of_forall_lt {b : ℕ} (hb : 0 < b) :
    ∀ {l : List ℕ}, (∀ x ∈ l, x < b) → l.foldr max 0 < b
  | [], _ => hb
  | y :: ys, h => by
    simp only [List.foldr_cons, Nat.max_lt]
    exact ⟨h y List.mem_cons_self,
      foldr_max_lt_of_forall_lt hb fun z hz ↦ h z (List.mem_cons_of_mem y hz)⟩

private theorem foldr_max_le_of_forall_le {b : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, x ≤ b) → l.foldr max 0 ≤ b
  | [], _ => Nat.zero_le b
  | y :: ys, h => by
    simp only [List.foldr_cons, Nat.max_le]
    exact ⟨h y List.mem_cons_self,
      foldr_max_le_of_forall_le fun z hz ↦ h z (List.mem_cons_of_mem y hz)⟩

/-- Every subtree `s ∈ t.subtrees` satisfies `s.rank ≤ t.maxRank`. -/
theorem rank_le_maxRank_of_mem_subtrees {t s : OrderedTree α} (hs : s ∈ t.subtrees) :
    s.rank ≤ t.maxRank :=
  le_foldr_max_of_mem (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-- The root rank of `t` never exceeds `t.maxRank`. -/
theorem rank_le_maxRank (t : OrderedTree α) : t.rank ≤ t.maxRank :=
  rank_le_maxRank_of_mem_subtrees t.self_mem_subtrees

/-- Every subtree of `t` has vertex count at most `t.nodeCount`. -/
theorem nodeCount_le_of_mem_subtrees {t s : OrderedTree α} (hs : s ∈ t.subtrees) :
    s.nodeCount ≤ t.nodeCount := by
  simpa only [weight_const_one] using weight_le_of_mem_subtrees (w := fun _ ↦ 1) hs

/-- Every ordered tree satisfies `t.rank < t.nodeCount`. -/
theorem rank_lt_nodeCount (t : OrderedTree α) : t.rank < t.nodeCount := by
  have h1 := t.rank_le_numNonleaves
  have h2 := t.one_le_numLeaves
  have h3 := t.nodeCount_eq_numLeaves_add_numNonleaves
  omega

/-- The maximum subtree rank `t.maxRank` is strictly less than `t.nodeCount`. -/
theorem maxRank_lt_nodeCount (t : OrderedTree α) : t.maxRank < t.nodeCount := by
  rw [maxRank_def]
  refine foldr_max_lt_of_forall_lt t.nodeCount_pos fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
  exact Nat.lt_of_lt_of_le s.rank_lt_nodeCount (nodeCount_le_of_mem_subtrees hs)

private theorem countP_flatten_map_subtrees {p : OrderedTree α → Bool} :
    ∀ cs : List (OrderedTree α),
      (cs.map subtrees).flatten.countP p = (cs.map (fun c ↦ c.subtrees.countP p)).sum
  | [] => rfl
  | _ :: ds => by
    simp only [List.map_cons, List.flatten_cons, List.countP_append, List.sum_cons,
      countP_flatten_map_subtrees ds]

@[simp, grind =]
theorem rankSubtreeCount_node (l : α) (cs : List (OrderedTree α)) (k : ℕ) :
    (node l cs).rankSubtreeCount k =
      (if (node l cs).rank = k then 1 else 0) +
        (cs.map (fun c ↦ c.rankSubtreeCount k)).sum := by
  rw [rankSubtreeCount_def, subtrees_node, List.countP_cons, countP_flatten_map_subtrees]
  simp only [beq_iff_eq, rankSubtreeCount_def]; omega

@[simp, grind =]
theorem geRankSubtreeCount_node (l : α) (cs : List (OrderedTree α)) (k : ℕ) :
    (node l cs).geRankSubtreeCount k =
      (if k ≤ (node l cs).rank then 1 else 0) +
        (cs.map (fun c ↦ c.geRankSubtreeCount k)).sum := by
  rw [geRankSubtreeCount_def, subtrees_node, List.countP_cons, countP_flatten_map_subtrees]
  simp only [decide_eq_true_eq, geRankSubtreeCount_def]; omega

@[simp, grind =]
theorem geRankSubtreeCount_zero (t : OrderedTree α) :
    t.geRankSubtreeCount 0 = t.nodeCount := by
  rw [geRankSubtreeCount_def]
  have htrue : (fun s : OrderedTree α ↦ decide (0 ≤ s.rank)) = fun _ ↦ true := by funext s; simp
  rw [htrue, List.countP_true, length_subtrees]

/-- For `k > t.maxRank`, `t.rankSubtreeCount k = 0`. -/
theorem rankSubtreeCount_eq_zero_of_gt {t : OrderedTree α} {k : ℕ} (hk : t.maxRank < k) :
    t.rankSubtreeCount k = 0 := by
  rw [rankSubtreeCount_def, List.countP_eq_zero]
  intro s hs; simp only [beq_iff_eq]
  have hle := rank_le_maxRank_of_mem_subtrees hs; omega

private theorem sum_range_countP_eq_length {β : Type*} (f : β → ℕ) (M : ℕ) :
    ∀ {l : List β}, (∀ x ∈ l, f x ≤ M) →
      ∑ k ∈ Finset.range (M + 1), l.countP (fun x ↦ f x == k) = l.length
  | [], _ => by simp
  | x :: xs, h => by
    have hx : f x ∈ Finset.range (M + 1) := by
      rw [Finset.mem_range]; have h1 := h x List.mem_cons_self; omega
    have hsum :
        ∑ k ∈ Finset.range (M + 1), (x :: xs).countP (fun y ↦ f y == k) =
          (∑ k ∈ Finset.range (M + 1), if f x = k then 1 else 0) +
            ∑ k ∈ Finset.range (M + 1), xs.countP (fun y ↦ f y == k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [List.countP_cons]; simp only [beq_iff_eq]; omega
    have hite : (∑ k ∈ Finset.range (M + 1), if f x = k then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (f x)]
      · simp
      · exact fun _ _ hk ↦ ite_eq_right_iff.mpr fun hEq ↦ absurd hEq.symm hk
      · exact fun hnot ↦ absurd hx hnot
    rw [hsum, hite,
      sum_range_countP_eq_length f M (fun y hy ↦ h y (List.mem_cons_of_mem x hy)),
      List.length_cons, Nat.add_comm]

/-- Partition of `t.nodeCount` by subtree leaf-distance ranks up to `t.maxRank`:
`∑ k ∈ Finset.range (t.maxRank + 1), t.rankSubtreeCount k = t.nodeCount`. -/
theorem sum_range_rankSubtreeCount (t : OrderedTree α) :
    ∑ k ∈ Finset.range (t.maxRank + 1), t.rankSubtreeCount k = t.nodeCount := by
  simp only [rankSubtreeCount_def]
  rw [sum_range_countP_eq_length rank t.maxRank
    (fun s hs ↦ rank_le_maxRank_of_mem_subtrees hs), length_subtrees]

end Rank

/-! ### 2. Path-Type Subtrees and Path-Type Rank Counts -/

section PathType

variable {α : Type*}

/-- Predicate asserting that `t` is a **path-type** (unary chain) ordered tree: every vertex has at
most one child (`t.children = [] ∨ ∃ c, t.children = [c] ∧ c.IsPathType`). -/
def IsPathType : OrderedTree α → Prop
  | .node _ [] => True
  | .node _ [c] => IsPathType c
  | .node _ (_ :: _ :: _) => False

/-- Definitional characterization of `OrderedTree.IsPathType` via `t.children`. -/
theorem isPathType_def (t : OrderedTree α) :
    t.IsPathType ↔ t.children = [] ∨ ∃ c, t.children = [c] ∧ c.IsPathType := by
  cases t with
  | node l cs =>
    cases cs with
    | nil => simp [IsPathType]
    | cons c ds =>
      cases ds with
      | nil => simp [IsPathType]
      | cons d es => simp [IsPathType]

/-- Equivalence between `t.IsPathType` and `t.children = [] ∨ ∃ c, t.children = [c] ∧ c.IsPathType`.
-/
theorem isPathType_iff (t : OrderedTree α) :
    t.IsPathType ↔ t.children = [] ∨ ∃ c, t.children = [c] ∧ c.IsPathType :=
  isPathType_def t

@[simp] theorem isPathType_leaf (l : α) : (node l []).IsPathType := trivial

@[simp, grind =]
theorem isPathType_singleton_iff (l : α) (c : OrderedTree α) :
    (node l [c]).IsPathType ↔ c.IsPathType := Iff.rfl

@[simp]
theorem not_isPathType_cons_cons (l : α) (c d : OrderedTree α) (ds : List (OrderedTree α)) :
    ¬ (node l (c :: d :: ds)).IsPathType := id

/-- Computable boolean decision check for `OrderedTree.IsPathType`. -/
def isPathTypeBool : OrderedTree α → Bool
  | .node _ [] => true
  | .node _ [c] => isPathTypeBool c
  | .node _ (_ :: _ :: _) => false

/-- Equivalence between `t.isPathTypeBool = true` and `t.IsPathType`. -/
theorem isPathTypeBool_eq_true_iff :
    ∀ t : OrderedTree α, t.isPathTypeBool = true ↔ t.IsPathType
  | .node _ [] => by simp [isPathTypeBool]
  | .node _ [c] => by
    simp only [isPathTypeBool, isPathType_singleton_iff]
    exact isPathTypeBool_eq_true_iff c
  | .node _ (_ :: _ :: _) => by simp [isPathTypeBool]

/-- Computable decidability of `OrderedTree.IsPathType` for any label type `α`. -/
instance instDecidablePredIsPathType : DecidablePred (IsPathType (α := α)) :=
  fun t ↦ decidable_of_iff (t.isPathTypeBool = true) (isPathTypeBool_eq_true_iff t)

@[simp]
theorem isPathType_chainTree (a : α) : ∀ n : ℕ, (chainTree a n).IsPathType
  | 0 => trivial
  | n + 1 => isPathType_chainTree a n

/-- Every subtree of a path-type tree is itself path-type. -/
theorem IsPathType.of_mem_subtrees {t s : OrderedTree α} (ht : t.IsPathType)
    (hs : s ∈ t.subtrees) : s.IsPathType := by
  induction t with
  | node l cs ih =>
    rcases mem_subtrees_node.mp hs with rfl | ⟨c, hc, hsc⟩
    · exact ht
    · cases cs with
      | nil => exact nomatch hc
      | cons d ds =>
        cases ds with
        | nil =>
          rcases List.mem_singleton.mp hc with rfl
          exact ih c List.mem_cons_self ht hsc
        | cons e es => exact absurd ht (not_isPathType_cons_cons l d e es)

/-- If `t` is path-type, then `t.nodeCount = t.rank + 1`. -/
theorem IsPathType.nodeCount_eq_rank_add_one {t : OrderedTree α} (ht : t.IsPathType) :
    t.nodeCount = t.rank + 1 := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c ds =>
      cases ds with
      | nil =>
        have hc := ih c List.mem_cons_self ht
        simp only [nodeCount_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, rank_singleton, hc]; omega
      | cons d es => exact absurd ht (not_isPathType_cons_cons l c d es)

/-- If `t` is path-type, then its leaf-distance rank coincides with its edge-length height. -/
theorem IsPathType.rank_eq_height {t : OrderedTree α} (ht : t.IsPathType) :
    t.rank = t.height := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c ds =>
      cases ds with
      | nil =>
        have hc := ih c List.mem_cons_self ht
        rw [rank_singleton, height_node_of_ne_nil l (List.cons_ne_nil c [])]
        simp [hc]
      | cons d es => exact absurd ht (not_isPathType_cons_cons l c d es)

/-- Any ordered tree `t` whose vertex count equals `t.rank + 1` is path-type (`t.IsPathType`). -/
theorem isPathType_of_nodeCount_eq_rank_add_one :
    ∀ {t : OrderedTree α}, t.nodeCount = t.rank + 1 → t.IsPathType
  | .node _ [] => fun _ ↦ trivial
  | .node l [c] => fun h ↦ by
    rw [nodeCount_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, rank_singleton] at h
    exact isPathType_of_nodeCount_eq_rank_add_one (t := c) (by omega)
  | .node l (c :: d :: ds) => fun h ↦ by
    have hnl : 2 ≤ (node l (c :: d :: ds)).numLeaves := by
      rw [numLeaves_node_of_ne_nil l (List.cons_ne_nil c (d :: ds))]
      simp only [List.map_cons, List.sum_cons]
      have hc := c.one_le_numLeaves
      have hd := d.one_le_numLeaves
      omega
    have hrk := (node l (c :: d :: ds)).rank_le_numNonleaves
    have hnc := (node l (c :: d :: ds)).nodeCount_eq_numLeaves_add_numNonleaves
    omega

/-- Every proper subtree of any ordered tree has strictly smaller `nodeCount`. -/
theorem nodeCount_lt_of_mem_subtrees_of_ne {t s : OrderedTree α} (hs : s ∈ t.subtrees)
    (hne : s ≠ t) : s.nodeCount < t.nodeCount := by
  cases t with
  | node l cs =>
    rcases mem_subtrees_node.mp hs with rfl | ⟨c, hc, hsc⟩
    · exact absurd rfl hne
    · exact Nat.lt_of_le_of_lt (nodeCount_le_of_mem_subtrees hsc) (nodeCount_child_lt hc)

/-- If `t` is path-type, then every proper subtree `s ∈ t.subtrees` with `s ≠ t` has strictly
smaller rank (`s.rank < t.rank`). -/
theorem IsPathType.no_proper_subtree_eq_rank {t s : OrderedTree α} (ht : t.IsPathType)
    (hs : s ∈ t.subtrees) (hne : s ≠ t) : s.rank < t.rank := by
  have hs_path : s.IsPathType := ht.of_mem_subtrees hs
  have hlt := nodeCount_lt_of_mem_subtrees_of_ne hs hne
  rw [ht.nodeCount_eq_rank_add_one, hs_path.nodeCount_eq_rank_add_one] at hlt
  omega

/-- Number of path-type subtrees in `t.subtrees` having leaf-distance rank equal to `k`. -/
def pathTypeCount (t : OrderedTree α) (k : ℕ) : ℕ :=
  t.subtrees.countP (fun s ↦ s.isPathTypeBool && (s.rank == k))

/-- Definitional characterization of `OrderedTree.pathTypeCount`. -/
theorem pathTypeCount_def (t : OrderedTree α) (k : ℕ) :
    t.pathTypeCount k = t.subtrees.countP (fun s ↦ s.isPathTypeBool && (s.rank == k)) := rfl

@[simp, grind =]
theorem pathTypeCount_node (l : α) (cs : List (OrderedTree α)) (k : ℕ) :
    (node l cs).pathTypeCount k =
      (if (node l cs).IsPathType ∧ (node l cs).rank = k then 1 else 0) +
        (cs.map (fun c ↦ c.pathTypeCount k)).sum := by
  rw [pathTypeCount_def, subtrees_node, List.countP_cons, countP_flatten_map_subtrees]
  simp only [Bool.and_eq_true, isPathTypeBool_eq_true_iff, beq_iff_eq, pathTypeCount_def]; omega

/-- `t.pathTypeCount k` never exceeds `t.rankSubtreeCount k`. -/
theorem pathTypeCount_le_rankSubtreeCount (t : OrderedTree α) (k : ℕ) :
    t.pathTypeCount k ≤ t.rankSubtreeCount k := by
  rw [pathTypeCount_def, rankSubtreeCount_def]
  exact List.countP_mono_left fun _ _ h ↦ (Bool.and_eq_true _ _).mp h |>.2

/-- Maximum leaf-distance rank among all path-type subtrees in `t.subtrees`. -/
def maxPathTypeRank (t : OrderedTree α) : ℕ :=
  ((t.subtrees.filter isPathTypeBool).map rank).foldr max 0

/-- Definitional characterization of `OrderedTree.maxPathTypeRank`. -/
theorem maxPathTypeRank_def (t : OrderedTree α) :
    t.maxPathTypeRank = ((t.subtrees.filter isPathTypeBool).map rank).foldr max 0 := rfl

/-- `t.maxPathTypeRank` never exceeds `t.maxRank`. -/
theorem maxPathTypeRank_le_maxRank (t : OrderedTree α) :
    t.maxPathTypeRank ≤ t.maxRank := by
  rw [maxPathTypeRank_def]
  refine foldr_max_le_of_forall_le fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
  exact rank_le_maxRank_of_mem_subtrees (List.mem_of_mem_filter hs)

/-- If `0 < t.pathTypeCount k`, then `k ≤ t.maxPathTypeRank`. -/
theorem le_maxPathTypeRank_of_pathTypeCount_pos {t : OrderedTree α} {k : ℕ}
    (hk : 0 < t.pathTypeCount k) : k ≤ t.maxPathTypeRank := by
  rw [pathTypeCount_def, List.countP_pos_iff] at hk
  rcases hk with ⟨s, hs, hsk⟩
  obtain ⟨hpath, hrank⟩ := (Bool.and_eq_true _ _).mp hsk
  rw [beq_iff_eq] at hrank; subst hrank; rw [maxPathTypeRank_def]
  exact le_foldr_max_of_mem (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, hpath⟩, rfl⟩)

/-- If `0 < t.pathTypeCount k`, then `k ≤ t.maxRank`. -/
theorem le_maxRank_of_pathTypeCount_pos {t : OrderedTree α} {k : ℕ}
    (hk : 0 < t.pathTypeCount k) : k ≤ t.maxRank :=
  Nat.le_trans (le_maxPathTypeRank_of_pathTypeCount_pos hk) t.maxPathTypeRank_le_maxRank

end PathType

/-! ### 3. Relabeling Invariance (`OrderedTree.map`) -/

section Map

variable {α β : Type*}

/-- `OrderedTree.map f` is injective whenever `f` is injective. -/
theorem map_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro t₁
  induction t₁ with
  | node l₁ cs₁ ih =>
    intro t₂ h
    cases t₂ with
    | node l₂ cs₂ =>
      simp only [map_node, node.injEq] at h
      refine congrArg₂ node (hf h.1) ?_
      have hcs := h.2; clear h l₁ l₂
      induction cs₁ generalizing cs₂ with
      | nil => cases cs₂ <;> simp at hcs ⊢
      | cons c₁ ds₁ ihcs =>
        cases cs₂ with
        | nil => simp at hcs
        | cons c₂ ds₂ =>
          simp only [List.map_cons, List.cons.injEq] at hcs
          exact congrArg₂ List.cons (ih c₁ List.mem_cons_self hcs.1)
            (ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c₁ hd)) (cs₂ := ds₂) hcs.2)

@[simp, grind =]
theorem subtrees_map (f : α → β) (t : OrderedTree α) :
    (t.map f).subtrees = t.subtrees.map (map f) := by
  induction t with
  | node l cs ih =>
    rw [subtrees_node, map_node, subtrees_node, List.map_cons, map_node]; congr 1
    induction cs with
    | nil => rfl
    | cons c ds ihcs =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, ih c List.mem_cons_self,
        ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]

private theorem rankList_map_aux (f : α → β) :
    ∀ (cs : List (OrderedTree α)),
      (∀ c ∈ cs, (c.map f).rank = c.rank) → rankList (cs.map (map f)) = rankList cs
  | [], _ => rfl
  | [c], h => by simp [h c List.mem_cons_self]
  | c :: d :: ds, h => by
    have htail := rankList_map_aux f (d :: ds) fun e he ↦ h e (List.mem_cons_of_mem c he)
    simp only [List.map_cons] at htail ⊢
    rw [rankList_cons_cons, rankList_cons_cons, h c List.mem_cons_self, htail]

@[simp, grind =]
theorem rank_map (f : α → β) (t : OrderedTree α) : (t.map f).rank = t.rank := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c ds =>
      have hne := List.cons_ne_nil c ds
      have hne' : (c :: ds).map (map f) ≠ [] := by simp
      rw [map_node, rank_node_of_ne_nil (f l) hne', rank_node_of_ne_nil l hne,
        rankList_map_aux f (c :: ds) ih]

@[simp, grind =]
theorem isPathType_map_iff (f : α → β) (t : OrderedTree α) :
    (t.map f).IsPathType ↔ t.IsPathType := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c ds =>
      cases ds with
      | nil =>
        rw [map_node, List.map_cons, List.map_nil, isPathType_singleton_iff,
          isPathType_singleton_iff, ih c List.mem_cons_self]
      | cons d es =>
        rw [map_node, List.map_cons, List.map_cons]
        exact ⟨fun h ↦ absurd h (not_isPathType_cons_cons _ _ _ _),
          fun h ↦ absurd h (not_isPathType_cons_cons _ _ _ _)⟩

@[simp, grind =]
theorem isPathTypeBool_map (f : α → β) (t : OrderedTree α) :
    (t.map f).isPathTypeBool = t.isPathTypeBool := by
  rw [Bool.eq_iff_iff, isPathTypeBool_eq_true_iff, isPathTypeBool_eq_true_iff, isPathType_map_iff]

@[simp, grind =]
theorem rankSubtreeCount_map (f : α → β) (t : OrderedTree α) (k : ℕ) :
    (t.map f).rankSubtreeCount k = t.rankSubtreeCount k := by
  rw [rankSubtreeCount_def, rankSubtreeCount_def, subtrees_map, List.countP_map]
  congr 1; funext s; simp [Function.comp_apply]

@[simp, grind =]
theorem geRankSubtreeCount_map (f : α → β) (t : OrderedTree α) (k : ℕ) :
    (t.map f).geRankSubtreeCount k = t.geRankSubtreeCount k := by
  rw [geRankSubtreeCount_def, geRankSubtreeCount_def, subtrees_map, List.countP_map]
  congr 1; funext s; simp [Function.comp_apply]

@[simp, grind =]
theorem pathTypeCount_map (f : α → β) (t : OrderedTree α) (k : ℕ) :
    (t.map f).pathTypeCount k = t.pathTypeCount k := by
  rw [pathTypeCount_def, pathTypeCount_def, subtrees_map, List.countP_map]
  congr 1; funext s; simp [Function.comp_apply]

@[simp, grind =]
theorem maxRank_map (f : α → β) (t : OrderedTree α) :
    (t.map f).maxRank = t.maxRank := by
  rw [maxRank_def, maxRank_def, subtrees_map, List.map_map]
  congr 2; funext s; exact rank_map f s

/-- Strict-order-reflecting/preserving maps on `t.preOrderLabels` preserve and reflect
`IsHeapOrdered`. -/
theorem isHeapOrdered_map_iff_on [LT α] [LT β] {f : α → β} {t : OrderedTree α}
    (hf : ∀ x ∈ t.preOrderLabels, ∀ y ∈ t.preOrderLabels, f x < f y ↔ x < y) :
    (t.map f).IsHeapOrdered ↔ t.IsHeapOrdered := by
  induction t with
  | node l cs ih =>
    rw [map_node, isHeapOrdered_node_iff, isHeapOrdered_node_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, label_map]
    refine forall₂_congr fun c hc ↦ and_congr ?_ ?_
    · exact hf l (label_mem_preOrderLabels _) c.label
        (label_mem_preOrderLabels_of_mem_children hc)
    · exact ih c hc fun x hx y hy ↦
        hf x (mem_preOrderLabels_of_mem_children hc hx)
          y (mem_preOrderLabels_of_mem_children hc hy)

/-- Strictly monotone maps between linear orders and preorders preserve and reflect
`IsHeapOrdered`. -/
@[simp]
theorem isHeapOrdered_map_of_strictMono [LinearOrder α] [Preorder β] {f : α → β}
    (hf : StrictMono f) (t : OrderedTree α) :
    (t.map f).IsHeapOrdered ↔ t.IsHeapOrdered :=
  isHeapOrdered_map_iff_on fun _ _ _ _ ↦ hf.lt_iff_lt

end Map

end OrderedTree

/-! ### 4. Unique Path PORT (`PlaneOrientedRecursiveTree.uniquePathPORT`) -/

namespace PlaneOrientedRecursiveTree

/-- Auxiliary shifted unary chain `a → (a + 1) → ⋯ → (a + k)` in `OrderedTree ℕ`. -/
def chainFrom (a : ℕ) : ℕ → OrderedTree ℕ
  | 0 => .node a []
  | k + 1 => .node a [chainFrom (a + 1) k]

@[simp, grind =] theorem chainFrom_zero (a : ℕ) : chainFrom a 0 = .node a [] := rfl

@[simp, grind =]
theorem chainFrom_succ (a k : ℕ) : chainFrom a (k + 1) = .node a [chainFrom (a + 1) k] := rfl

@[simp, grind =]
theorem label_chainFrom (a : ℕ) : ∀ k : ℕ, (chainFrom a k).label = a
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem preOrderLabels_chainFrom (a : ℕ) :
    ∀ k : ℕ, (chainFrom a k).preOrderLabels = List.range' a (k + 1)
  | 0 => rfl
  | k + 1 => by simp [preOrderLabels_chainFrom (a + 1) k, List.range'_succ]

@[simp]
theorem isPathType_chainFrom (a : ℕ) : ∀ k : ℕ, (chainFrom a k).IsPathType
  | 0 => trivial
  | k + 1 => isPathType_chainFrom (a + 1) k

@[simp, grind =]
theorem rank_chainFrom (a : ℕ) : ∀ k : ℕ, (chainFrom a k).rank = k
  | 0 => rfl
  | k + 1 => by rw [chainFrom_succ, OrderedTree.rank_singleton, rank_chainFrom (a + 1) k,
      Nat.add_comm]

/-- `chainFrom a k` is heap-ordered for all `a, k : ℕ`. -/
theorem isHeapOrdered_chainFrom (a : ℕ) : ∀ k : ℕ, (chainFrom a k).IsHeapOrdered
  | 0 => by simp
  | k + 1 => by
    rw [chainFrom_succ, OrderedTree.isHeapOrdered_node_iff]
    intro c hc; rcases List.mem_singleton.mp hc with rfl
    exact ⟨by simp, isHeapOrdered_chainFrom (a + 1) k⟩

/-- `chainFrom 1 k` is a PORT on `k + 1` vertices. -/
theorem isPORT_chainFrom_one (k : ℕ) :
    (chainFrom 1 k).IsPlaneOrientedRecursiveTree (k + 1) :=
  ⟨isHeapOrdered_chainFrom 1 k, by rw [preOrderLabels_chainFrom]⟩

/-- The unique path-type plane oriented recursive tree `1 → 2 → ⋯ → (k + 1)` on `k + 1`
vertices. -/
def uniquePathPORT (k : ℕ) : PlaneOrientedRecursiveTree (k + 1) :=
  mk (chainFrom 1 k) (isPORT_chainFrom_one k)

/-- Definitional characterization of `PlaneOrientedRecursiveTree.uniquePathPORT`. -/
theorem uniquePathPORT_def (k : ℕ) : (uniquePathPORT k).val = chainFrom 1 k := rfl

@[simp, grind =] theorem val_uniquePathPORT (k : ℕ) : (uniquePathPORT k).val = chainFrom 1 k := rfl

/-- `(uniquePathPORT k).val` is path-type. -/
theorem isPathType_uniquePathPORT (k : ℕ) : (uniquePathPORT k).val.IsPathType :=
  isPathType_chainFrom 1 k

/-- `(uniquePathPORT k).val` has leaf-distance rank `k`. -/
theorem rank_uniquePathPORT (k : ℕ) : (uniquePathPORT k).val.rank = k :=
  rank_chainFrom 1 k

private theorem eq_chainFrom_of_isPathType_isHeapOrdered_perm :
    ∀ (k a : ℕ) (t : OrderedTree ℕ),
      t.IsPathType → t.IsHeapOrdered →
      t.preOrderLabels.Perm (List.range' a (k + 1)) →
      t = chainFrom a k
  | 0, a, .node l cs, _, _, hperm => by
    have hlen : (OrderedTree.node l cs).nodeCount = 1 := by
      rw [← OrderedTree.length_preOrderLabels, hperm.length_eq, List.length_range']
    have hcs : cs = [] := (OrderedTree.nodeCount_eq_one_iff _).mp hlen
    subst hcs
    have hmem : l ∈ List.range' a 1 := hperm.mem_iff.mp (by simp)
    have hla : l = a := by have := List.mem_range'_1.mp hmem; omega
    rw [hla, chainFrom_zero]
  | k + 1, a, .node l cs, hpath, hheap, hperm => by
    have hl : l = a := by
      have hmem_a : a ∈ (OrderedTree.node l cs).preOrderLabels :=
        hperm.mem_iff.mpr (List.mem_range'_1.mpr ⟨le_rfl, by omega⟩)
      have hle1 : l ≤ a := OrderedTree.label_le_of_isHeapOrdered hheap a hmem_a
      have hmem_l : l ∈ List.range' a (k + 2) :=
        hperm.mem_iff.mp (OrderedTree.label_mem_preOrderLabels _)
      have hle2 : a ≤ l := (List.mem_range'_1.mp hmem_l).1
      omega
    subst hl
    cases cs with
    | nil => have hlen := hperm.length_eq; simp at hlen
    | cons c ds =>
      cases ds with
      | nil =>
        rw [chainFrom_succ]; congr 1; congr 1
        have hc_heap : c.IsHeapOrdered :=
          (OrderedTree.isHeapOrdered_node_iff l [c]).mp hheap c List.mem_cons_self |>.2
        have hc_perm : c.preOrderLabels.Perm (List.range' (l + 1) (k + 1)) := by
          simp only [OrderedTree.preOrderLabels_node, List.map_cons, List.map_nil,
            List.flatten_cons, List.flatten_nil, List.append_nil] at hperm
          rw [List.range'_succ] at hperm; exact hperm.cons_inv
        exact eq_chainFrom_of_isPathType_isHeapOrdered_perm k (l + 1) c hpath hc_heap hc_perm
      | cons d es => exact absurd hpath (OrderedTree.not_isPathType_cons_cons l c d es)

/-- Uniqueness of `uniquePathPORT k` among path-type PORTs: if
`T : PlaneOrientedRecursiveTree (k + 1)` satisfies `T.val.IsPathType`, then `T = uniquePathPORT k`.
-/
theorem eq_uniquePathPORT_of_isPathType {k : ℕ} {T : PlaneOrientedRecursiveTree (k + 1)}
    (hpath : T.val.IsPathType) : T = uniquePathPORT k :=
  ext (eq_chainFrom_of_isPathType_isHeapOrdered_perm k 1 T.val hpath T.isHeapOrdered
    T.isPORT.preOrderLabels_perm)

/-- Uniqueness of `uniquePathPORT k` by root rank: if `T : PlaneOrientedRecursiveTree (k + 1)`
satisfies `T.val.rank = k`, then `T = uniquePathPORT k`. -/
theorem eq_uniquePathPORT_of_rank_eq {k : ℕ} {T : PlaneOrientedRecursiveTree (k + 1)}
    (hrank : T.val.rank = k) : T = uniquePathPORT k := by
  refine eq_uniquePathPORT_of_isPathType (OrderedTree.isPathType_of_nodeCount_eq_rank_add_one ?_)
  rw [T.nodeCount_eq, hrank]

/-- Positive witness on `OrderedTree ℕ`: `(uniquePathPORT 3).val` is path-type of rank `3`. -/
theorem exists_isPathType_rank_three :
    ∃ t : OrderedTree ℕ, t.IsPathType ∧ t.rank = 3 :=
  ⟨(uniquePathPORT 3).val, isPathType_uniquePathPORT 3, rank_uniquePathPORT 3⟩

/-- Separation witness on `OrderedTree ℕ`: `.node 1 [.node 2 [], .node 3 [.node 4 []]]` is not
path-type and has `rank = 1 < height = 2`. -/
theorem exists_not_isPathType_and_rank_lt_height :
    ∃ t : OrderedTree ℕ, ¬ t.IsPathType ∧ t.rank < t.height :=
  ⟨.node 1 [.node 2 [], .node 3 [.node 4 []]], by decide⟩

end PlaneOrientedRecursiveTree

end
