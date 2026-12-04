module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.Linarith

/-!
# Sequential Binary Search Trees, Binary Words, and Order Invariance

Sequential binary search tree construction on `BinaryTree α`, binary-word addressing via
`List Bool`, prefix chains, subtree counts and proportions, and strict-order relabeling invariance.

## Main declarations

- `BinaryTree.bstInsert`, `BinaryTree.ofSeq`, `BinaryTree.ofTuple`, `BinaryTree.edgeHeight`.
- `BinaryTree.foldl_bstInsert_node`, `BinaryTree.ofSeq_cons`,
  `BinaryTree.numNodes_ofSeq_of_nodup`, `BinaryTree.numNodes_ofTuple_of_injective`,
  `BinaryTree.edgeHeight_ofSeq_strictMono`, `BinaryTree.edgeHeight_ofTuple_strictMono`.
- `BinaryTree.getWord?`, `BinaryTree.wordDom`, `BinaryTree.IsWordChain`,
  `BinaryTree.wordSubtree`, `BinaryTree.subtreeCount`, `BinaryTree.subtreeProp`.
- `BinaryTree.IsWordChain.card_le_height`, `BinaryTree.exists_isWordChain_card_eq_height`,
  `BinaryTree.edgeHeight_eq_sup_length_wordDom`, `BinaryTree.subtreeProp_mem_Icc`.
- `BinaryTree.ofSeq_map_of_lt_iff`, `BinaryTree.ofSeq_map_of_strictMonoOn`,
  `BinaryTree.ofTuple_comp_of_lt_iff`, `BinaryTree.map_unit_ofTuple_comp_of_lt_iff`.
-/

@[expose] public section

namespace BinaryTree

section SequentialInsertion

/-- Sequential insertion of a key `x` into a binary search tree `t` (ignoring duplicate keys). -/
def bstInsert {α : Type*} [LinearOrder α] : BinaryTree α → α → BinaryTree α
  | .nil, x => .node x .nil .nil
  | .node a l r, x =>
    if x < a then .node a (bstInsert l x) r
    else if a < x then .node a l (bstInsert r x)
    else .node a l r

@[simp]
theorem bstInsert_nil {α : Type*} [LinearOrder α] (x : α) :
    (BinaryTree.nil : BinaryTree α).bstInsert x = .node x .nil .nil := rfl

theorem bstInsert_node_lt {α : Type*} [LinearOrder α] {a x : α} (l r : BinaryTree α)
    (h : x < a) : (BinaryTree.node a l r).bstInsert x = .node a (l.bstInsert x) r := by
  simp [bstInsert, h]

@[simp]
theorem bstInsert_node_eq {α : Type*} [LinearOrder α] {a : α} (l r : BinaryTree α) :
    (BinaryTree.node a l r).bstInsert a = .node a l r := by
  simp [bstInsert]

theorem bstInsert_node_gt {α : Type*} [LinearOrder α] {a x : α} (l r : BinaryTree α)
    (h : a < x) : (BinaryTree.node a l r).bstInsert x = .node a l (r.bstInsert x) := by
  simp [bstInsert, not_lt_of_gt h, h]

@[simp]
theorem bstInsert_ne_nil {α : Type*} [LinearOrder α] (t : BinaryTree α) (x : α) :
    t.bstInsert x ≠ .nil := by
  cases t with
  | nil => simp
  | node a l r =>
    dsimp [bstInsert]
    split_ifs <;> simp

/-- Sequential binary search tree constructed from a list `xs` by left-folding `bstInsert`. -/
def ofSeq {α : Type*} [LinearOrder α] (xs : List α) : BinaryTree α :=
  xs.foldl bstInsert .nil

theorem ofSeq_def {α : Type*} [LinearOrder α] (xs : List α) :
    ofSeq xs = xs.foldl bstInsert .nil := rfl

@[simp]
theorem ofSeq_nil {α : Type*} [LinearOrder α] : ofSeq ([] : List α) = .nil := rfl

theorem ofSeq_append {α : Type*} [LinearOrder α] (xs ys : List α) :
    ofSeq (xs ++ ys) = ys.foldl bstInsert (ofSeq xs) :=
  List.foldl_append

theorem ofSeq_append_singleton {α : Type*} [LinearOrder α] (xs : List α) (x : α) :
    ofSeq (xs ++ [x]) = (ofSeq xs).bstInsert x := by
  simp [ofSeq]

private lemma foldl_bstInsert_ne_nil {α : Type*} [LinearOrder α] (xs : List α) :
    ∀ {t : BinaryTree α}, t ≠ .nil → xs.foldl bstInsert t ≠ .nil := by
  induction xs with
  | nil => intro t ht; exact ht
  | cons x xs ih => intro t _; exact ih (bstInsert_ne_nil t x)

@[simp]
theorem ofSeq_eq_nil_iff {α : Type*} [LinearOrder α] {xs : List α} :
    ofSeq xs = .nil ↔ xs = [] := by
  cases xs with
  | nil => simp
  | cons x xs =>
    simp only [ofSeq, List.foldl_cons, bstInsert_nil, reduceCtorEq, iff_false]
    exact foldl_bstInsert_ne_nil xs (by simp)

/-- Sequential binary search tree constructed from a finite tuple `y : Fin n → α`. -/
def ofTuple {α : Type*} [LinearOrder α] {n : ℕ} (y : Fin n → α) : BinaryTree α :=
  ofSeq (List.ofFn y)

theorem ofTuple_def {α : Type*} [LinearOrder α] {n : ℕ} (y : Fin n → α) :
    ofTuple y = ofSeq (List.ofFn y) := rfl

@[simp]
theorem ofTuple_zero {α : Type*} [LinearOrder α] (y : Fin 0 → α) :
    ofTuple y = .nil := by
  simp [ofTuple]

@[simp]
theorem ofTuple_eq_nil_iff {α : Type*} [LinearOrder α] {n : ℕ} {y : Fin n → α} :
    ofTuple y = .nil ↔ n = 0 := by
  rw [ofTuple_def, ofSeq_eq_nil_iff, List.ofFn_eq_nil_iff]

/-- Edge height `max(height(t) - 1, 0)` of a binary tree `t`. -/
def edgeHeight {α : Type*} (t : BinaryTree α) : ℕ :=
  t.height - 1

theorem edgeHeight_def {α : Type*} (t : BinaryTree α) :
    t.edgeHeight = t.height - 1 := rfl

@[simp]
theorem edgeHeight_nil {α : Type*} : (BinaryTree.nil : BinaryTree α).edgeHeight = 0 := rfl

@[simp]
theorem numNodes_map {α β : Type*} (f : α → β) (t : BinaryTree α) :
    (t.map f).numNodes = t.numNodes := by
  induction t <;> simp [map, *]

@[simp]
theorem height_map {α β : Type*} (f : α → β) (t : BinaryTree α) :
    (t.map f).height = t.height := by
  induction t <;> simp [map, *]

@[simp]
theorem edgeHeight_map {α β : Type*} (f : α → β) (t : BinaryTree α) :
    (t.map f).edgeHeight = t.edgeHeight := by
  simp [edgeHeight_def]

/-- Folding `bstInsert` over `xs` into a rooted node `node a l r` partitions keys strictly below
and strictly above `a` into `l` and `r`. -/
theorem foldl_bstInsert_node {α : Type*} [LinearOrder α] (a : α) (l r : BinaryTree α)
    (xs : List α) :
    xs.foldl bstInsert (.node a l r) =
      .node a ((xs.filter (· < a)).foldl bstInsert l) ((xs.filter (a < ·)).foldl bstInsert r) := by
  induction xs generalizing l r with
  | nil => rfl
  | cons x xs ih =>
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · have hna : ¬ a < x := not_lt_of_gt hlt
      simp [List.foldl_cons, bstInsert_node_lt l r hlt, hlt, hna, ih]
    · simp [List.foldl_cons, ih]
    · have hna : ¬ x < a := not_lt_of_gt hgt
      simp [List.foldl_cons, bstInsert_node_gt l r hgt, hgt, hna, ih]

/-- Recursive root-partitioning identity for `ofSeq (a :: xs)`. -/
theorem ofSeq_cons {α : Type*} [LinearOrder α] (a : α) (xs : List α) :
    ofSeq (a :: xs) = .node a (ofSeq (xs.filter (· < a))) (ofSeq (xs.filter (a < ·))) := by
  simpa [ofSeq] using foldl_bstInsert_node a .nil .nil xs

private lemma numNodes_bstInsert_le {α : Type*} [LinearOrder α] (t : BinaryTree α) (x : α) :
    (t.bstInsert x).numNodes ≤ t.numNodes + 1 := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    dsimp [bstInsert]
    split_ifs <;> simp <;> omega

/-- Node count of `ofSeq xs` is at most `xs.length`. -/
theorem numNodes_ofSeq_le {α : Type*} [LinearOrder α] (xs : List α) :
    (ofSeq xs).numNodes ≤ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [ofSeq_append_singleton, List.length_append, List.length_singleton]
    exact (numNodes_bstInsert_le _ _).trans (Nat.add_le_add_right ih 1)

/-- Node count of `ofSeq xs` equals `xs.length` when `xs` has no duplicates. -/
theorem numNodes_ofSeq_of_nodup {α : Type*} [LinearOrder α] {xs : List α} (h : xs.Nodup) :
    (ofSeq xs).numNodes = xs.length := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    cases xs with
    | nil => simp [← hlen]
    | cons a zs =>
      rw [List.nodup_cons] at h
      have hlen_zs : zs.length + 1 = n := by simpa using hlen
      have hL := ih (zs.filter (· < a)).length
        (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by omega)) (h.2.filter _) rfl
      have hR := ih (zs.filter (a < ·)).length
        (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by omega)) (h.2.filter _) rfl
      have hpart : (zs.filter (· < a)).length + (zs.filter (a < ·)).length = zs.length := by
        have hcomp : zs.filter (a < ·) = zs.filter (fun x ↦ !decide (x < a)) := by
          refine List.filter_congr fun x hx ↦ ?_
          rcases lt_trichotomy x a with hlt | rfl | hgt
          · simp [hlt, not_lt_of_gt hlt]
          · exact absurd hx h.1
          · simp [hgt, not_lt_of_gt hgt]
        rw [hcomp]
        have hsum := List.length_eq_length_filter_add (· < a) (l := zs)
        omega
      rw [ofSeq_cons, numNodes, hL, hR, hpart, hlen_zs]

/-- Node count of `ofTuple y` equals `n` when `y` is injective. -/
theorem numNodes_ofTuple_of_injective {α : Type*} [LinearOrder α] {n : ℕ} {y : Fin n → α}
    (h : Function.Injective y) : (ofTuple y).numNodes = n := by
  rw [ofTuple_def, numNodes_ofSeq_of_nodup (List.nodup_ofFn.mpr h), List.length_ofFn]

@[simp]
theorem height_eq_zero_iff {α : Type*} {t : BinaryTree α} : t.height = 0 ↔ t = .nil := by
  cases t <;> simp

/-- Every nonempty binary tree satisfies `height t = edgeHeight t + 1`. -/
theorem height_eq_edgeHeight_add_one {α : Type*} {t : BinaryTree α} (ht : t ≠ .nil) :
    t.height = t.edgeHeight + 1 := by
  have hpos : 1 ≤ t.height := Nat.one_le_iff_ne_zero.mpr (height_eq_zero_iff.not.mpr ht)
  rw [edgeHeight_def]
  omega

private lemma height_ofSeq_strictMono {α : Type*} [LinearOrder α] {xs : List α}
    (h : xs.Pairwise (· < ·)) : (ofSeq xs).height = xs.length := by
  induction xs with
  | nil => simp
  | cons a zs ih =>
    rw [List.pairwise_cons] at h
    have hfL : zs.filter (· < a) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [not_lt_of_gt (h.1 x hx)]
    have hfR : zs.filter (a < ·) = zs :=
      List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (h.1 x hx)
    rw [ofSeq_cons, hfL, hfR, ofSeq_nil, height, height, ih h.2, max_eq_right (Nat.zero_le _),
      List.length_cons]

/-- A nonempty strictly increasing list produces a right-leaning BST of edge height `length - 1`. -/
theorem edgeHeight_ofSeq_strictMono {α : Type*} [LinearOrder α] {xs : List α} (_hne : xs ≠ [])
    (h : xs.Pairwise (· < ·)) : (ofSeq xs).edgeHeight = xs.length - 1 := by
  rw [edgeHeight_def, height_ofSeq_strictMono h]

/-- A strictly increasing tuple `y : Fin n → α` (`1 ≤ n`) produces a BST of edge height `n - 1`. -/
theorem edgeHeight_ofTuple_strictMono {α : Type*} [LinearOrder α] {n : ℕ} (hn : 1 ≤ n)
    {y : Fin n → α} (h : StrictMono y) : (ofTuple y).edgeHeight = n - 1 := by
  have hne : List.ofFn y ≠ [] := List.ofFn_eq_nil_iff.not.mpr (by omega)
  have hp : (List.ofFn y).Pairwise (· < ·) := List.pairwise_ofFn.mpr fun _ _ hij ↦ h hij
  rw [ofTuple_def, edgeHeight_ofSeq_strictMono hne hp, List.length_ofFn]

end SequentialInsertion

section BinaryWords

/-- Partial lookup of the label at binary word `w : List Bool` (`false` = left, `true` = right). -/
def getWord? {α : Type*} : BinaryTree α → List Bool → Option α
  | .nil, _ => none
  | .node a _ _, [] => some a
  | .node _ l _, false :: u => l.getWord? u
  | .node _ _ r, true :: u => r.getWord? u

@[simp]
theorem getWord?_nil {α : Type*} (w : List Bool) :
    (BinaryTree.nil : BinaryTree α).getWord? w = none := rfl

@[simp]
theorem getWord?_node_nil {α : Type*} (a : α) (l r : BinaryTree α) :
    (BinaryTree.node a l r).getWord? [] = some a := rfl

@[simp]
theorem getWord?_node_false {α : Type*} (a : α) (l r : BinaryTree α) (u : List Bool) :
    (BinaryTree.node a l r).getWord? (false :: u) = l.getWord? u := rfl

@[simp]
theorem getWord?_node_true {α : Type*} (a : α) (l r : BinaryTree α) (u : List Bool) :
    (BinaryTree.node a l r).getWord? (true :: u) = r.getWord? u := rfl

@[simp]
theorem getWord?_map {α β : Type*} (f : α → β) (t : BinaryTree α) (w : List Bool) :
    (t.map f).getWord? w = (t.getWord? w).map f := by
  induction t generalizing w with
  | nil => rfl
  | node a l r ihl ihr =>
    rcases w with _ | ⟨b, u⟩
    · rfl
    · cases b <;> simp [map, ihl, ihr]

/-- Finite set of binary words `w : List Bool` occupied by internal nodes of `t`. -/
def wordDom {α : Type*} : BinaryTree α → Finset (List Bool)
  | .nil => ∅
  | .node _ l r =>
    insert []
      (l.wordDom.map ⟨List.cons false, List.cons_injective⟩ ∪
        r.wordDom.map ⟨List.cons true, List.cons_injective⟩)

@[simp]
theorem wordDom_nil {α : Type*} : (BinaryTree.nil : BinaryTree α).wordDom = ∅ := rfl

@[simp]
theorem mem_wordDom {α : Type*} {t : BinaryTree α} {w : List Bool} :
    w ∈ t.wordDom ↔ (t.getWord? w).isSome := by
  induction t generalizing w with
  | nil => simp [wordDom]
  | node a l r ihl ihr =>
    rcases w with _ | ⟨b, u⟩
    · simp [wordDom]
    · cases b <;> simp [wordDom, ihl, ihr]

theorem mem_wordDom_iff_ne_none {α : Type*} {t : BinaryTree α} {w : List Bool} :
    w ∈ t.wordDom ↔ t.getWord? w ≠ none := by
  rw [mem_wordDom, Option.isSome_iff_ne_none]

@[simp]
theorem wordDom_map {α β : Type*} (f : α → β) (t : BinaryTree α) :
    (t.map f).wordDom = t.wordDom := by
  ext w; simp

/-- A finite set of binary words `C` is a prefix chain if every two words in `C` are prefix
comparable. -/
def IsWordChain (C : Finset (List Bool)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u <+: v ∨ v <+: u

theorem isWordChain_def (C : Finset (List Bool)) :
    IsWordChain C = (∀ u ∈ C, ∀ v ∈ C, u <+: v ∨ v <+: u) := rfl

theorem isWordChain_iff {C : Finset (List Bool)} :
    IsWordChain C ↔ ∀ u ∈ C, ∀ v ∈ C, u <+: v ∨ v <+: u := Iff.rfl

/-- Subtree of `t` rooted at binary word `w`. -/
def wordSubtree {α : Type*} : BinaryTree α → List Bool → BinaryTree α
  | t, [] => t
  | .nil, _ :: _ => .nil
  | .node _ l _, false :: w => l.wordSubtree w
  | .node _ _ r, true :: w => r.wordSubtree w

@[simp]
theorem wordSubtree_nil_word {α : Type*} (t : BinaryTree α) : t.wordSubtree [] = t := by
  cases t <;> rfl

@[simp]
theorem wordSubtree_nil_tree {α : Type*} (w : List Bool) :
    (BinaryTree.nil : BinaryTree α).wordSubtree w = .nil := by
  cases w <;> rfl

@[simp]
theorem wordSubtree_node_false {α : Type*} (a : α) (l r : BinaryTree α) (w : List Bool) :
    (BinaryTree.node a l r).wordSubtree (false :: w) = l.wordSubtree w := rfl

@[simp]
theorem wordSubtree_node_true {α : Type*} (a : α) (l r : BinaryTree α) (w : List Bool) :
    (BinaryTree.node a l r).wordSubtree (true :: w) = r.wordSubtree w := rfl

@[simp]
theorem getWord?_wordSubtree {α : Type*} (t : BinaryTree α) (u v : List Bool) :
    (t.wordSubtree u).getWord? v = t.getWord? (u ++ v) := by
  induction u generalizing t with
  | nil => simp
  | cons b u ih =>
    cases t with
    | nil => simp
    | node a l r => cases b <;> simp [ih]

/-- Number of internal nodes in the subtree `t.wordSubtree w`. -/
def subtreeCount {α : Type*} (t : BinaryTree α) (w : List Bool) : ℕ :=
  (t.wordSubtree w).numNodes

theorem subtreeCount_def {α : Type*} (t : BinaryTree α) (w : List Bool) :
    t.subtreeCount w = (t.wordSubtree w).numNodes := rfl

@[simp]
theorem subtreeCount_nil_tree {α : Type*} (w : List Bool) :
    (BinaryTree.nil : BinaryTree α).subtreeCount w = 0 := by
  simp [subtreeCount]

@[simp]
theorem subtreeCount_nil_word {α : Type*} (t : BinaryTree α) :
    t.subtreeCount [] = t.numNodes := by
  simp [subtreeCount]

@[simp]
theorem subtreeCount_node_false {α : Type*} (a : α) (l r : BinaryTree α) (w : List Bool) :
    (BinaryTree.node a l r).subtreeCount (false :: w) = l.subtreeCount w := rfl

@[simp]
theorem subtreeCount_node_true {α : Type*} (a : α) (l r : BinaryTree α) (w : List Bool) :
    (BinaryTree.node a l r).subtreeCount (true :: w) = r.subtreeCount w := rfl

@[simp]
theorem subtreeCount_map {α β : Type*} (f : α → β) (t : BinaryTree α) (w : List Bool) :
    (t.map f).subtreeCount w = t.subtreeCount w := by
  induction w generalizing t with
  | nil => simp
  | cons b w ih =>
    cases t with
    | nil => simp [map]
    | node a l r => cases b <;> simp [map, ih]

/-- Proportion of internal nodes of `t` belonging to the subtree at `w` (`0` when `t` is empty). -/
noncomputable def subtreeProp {α : Type*} (t : BinaryTree α) (w : List Bool) : ℝ :=
  (t.subtreeCount w : ℝ) / (t.numNodes : ℝ)

theorem subtreeProp_def {α : Type*} (t : BinaryTree α) (w : List Bool) :
    t.subtreeProp w = (t.subtreeCount w : ℝ) / (t.numNodes : ℝ) := rfl

@[simp]
theorem subtreeProp_nil_tree {α : Type*} (w : List Bool) :
    (BinaryTree.nil : BinaryTree α).subtreeProp w = 0 := by
  simp [subtreeProp]

@[simp]
theorem subtreeProp_map {α β : Type*} (f : α → β) (t : BinaryTree α) (w : List Bool) :
    (t.map f).subtreeProp w = t.subtreeProp w := by
  simp [subtreeProp_def]

/-- Inserting a new key preserves every occupied word label of `t`. -/
theorem getWord?_bstInsert_of_eq_some {α : Type*} [LinearOrder α] {t : BinaryTree α}
    {w : List Bool} {y : α} (h : t.getWord? w = some y) (x : α) :
    (t.bstInsert x).getWord? w = some y := by
  induction t generalizing w with
  | nil => simp at h
  | node a l r ihl ihr =>
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [bstInsert_node_lt l r hlt]
      rcases w with _ | ⟨b, u⟩
      · exact h
      · cases b
        · exact ihl h
        · exact h
    · simpa using h
    · rw [bstInsert_node_gt l r hgt]
      rcases w with _ | ⟨b, u⟩
      · exact h
      · cases b
        · exact h
        · exact ihr h

private lemma getWord?_foldl_bstInsert_of_eq_some {α : Type*} [LinearOrder α] {t : BinaryTree α}
    {w : List Bool} {y : α} (h : t.getWord? w = some y) (ys : List α) :
    (ys.foldl bstInsert t).getWord? w = some y := by
  induction ys generalizing t with
  | nil => exact h
  | cons x ys ih => exact ih (getWord?_bstInsert_of_eq_some h x)

/-- Appending additional keys preserves every already occupied word label of `ofSeq xs`. -/
theorem getWord?_ofSeq_append_of_eq_some {α : Type*} [LinearOrder α] {xs : List α}
    {w : List Bool} {y : α} (h : (ofSeq xs).getWord? w = some y) (ys : List α) :
    (ofSeq (xs ++ ys)).getWord? w = some y := by
  rw [ofSeq_append]
  exact getWord?_foldl_bstInsert_of_eq_some h ys

/-- Appending additional keys grows `wordDom` monotonically. -/
theorem wordDom_ofSeq_append_subset {α : Type*} [LinearOrder α] (xs ys : List α) :
    (ofSeq xs).wordDom ⊆ (ofSeq (xs ++ ys)).wordDom := by
  intro w hw
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (mem_wordDom.mp hw)
  exact mem_wordDom.mpr (Option.isSome_iff_exists.mpr ⟨y, getWord?_ofSeq_append_of_eq_some hy ys⟩)

private lemma exists_getWord?_bstInsert_iff {α : Type*} [LinearOrder α] (t : BinaryTree α)
    (x y : α) :
    (∃ w, (t.bstInsert x).getWord? w = some y) ↔ y = x ∨ ∃ w, t.getWord? w = some y := by
  induction t with
  | nil =>
    constructor
    · rintro ⟨w, hw⟩
      rcases w with _ | ⟨b, u⟩
      · simp only [bstInsert_nil, getWord?_node_nil, Option.some.injEq] at hw
        exact Or.inl hw.symm
      · cases b <;> simp at hw
    · rintro (rfl | ⟨w, hw⟩)
      · exact ⟨[], by simp⟩
      · simp at hw
  | node a l r ihl ihr =>
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [bstInsert_node_lt l r hlt]
      constructor
      · rintro ⟨w, hw⟩
        rcases w with _ | ⟨b, u⟩
        · simp only [getWord?_node_nil, Option.some.injEq] at hw
          exact Or.inr ⟨[], by simp [hw]⟩
        · cases b
          · rcases (ihl.mp ⟨u, hw⟩) with rfl | ⟨v, hv⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨false :: v, hv⟩
          · exact Or.inr ⟨true :: u, hw⟩
      · rintro (rfl | ⟨w, hw⟩)
        · obtain ⟨v, hv⟩ := ihl.mpr (Or.inl rfl)
          exact ⟨false :: v, hv⟩
        · rcases w with _ | ⟨b, u⟩
          · exact ⟨[], hw⟩
          · cases b
            · obtain ⟨v, hv⟩ := ihl.mpr (Or.inr ⟨u, hw⟩)
              exact ⟨false :: v, hv⟩
            · exact ⟨true :: u, hw⟩
    · simp only [bstInsert_node_eq]
      exact ⟨fun ⟨w, hw⟩ ↦ Or.inr ⟨w, hw⟩,
        fun h ↦ h.elim (fun hy ↦ ⟨[], by simp [hy]⟩) id⟩
    · rw [bstInsert_node_gt l r hgt]
      constructor
      · rintro ⟨w, hw⟩
        rcases w with _ | ⟨b, u⟩
        · simp only [getWord?_node_nil, Option.some.injEq] at hw
          exact Or.inr ⟨[], by simp [hw]⟩
        · cases b
          · exact Or.inr ⟨false :: u, hw⟩
          · rcases (ihr.mp ⟨u, hw⟩) with rfl | ⟨v, hv⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨true :: v, hv⟩
      · rintro (rfl | ⟨w, hw⟩)
        · obtain ⟨v, hv⟩ := ihr.mpr (Or.inl rfl)
          exact ⟨true :: v, hv⟩
        · rcases w with _ | ⟨b, u⟩
          · exact ⟨[], hw⟩
          · cases b
            · exact ⟨false :: u, hw⟩
            · obtain ⟨v, hv⟩ := ihr.mpr (Or.inr ⟨u, hw⟩)
              exact ⟨true :: v, hv⟩

/-- A key `y` appears as a node label of `ofSeq xs` if and only if `y ∈ xs`. -/
theorem exists_getWord?_ofSeq_iff_mem {α : Type*} [LinearOrder α] {xs : List α} {y : α} :
    (∃ w, (ofSeq xs).getWord? w = some y) ↔ y ∈ xs := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [ofSeq_append_singleton, exists_getWord?_bstInsert_iff, ih, List.mem_append,
      List.mem_singleton, or_comm]

/-- The cardinality of `t.wordDom` equals `t.numNodes`. -/
theorem card_wordDom {α : Type*} (t : BinaryTree α) : t.wordDom.card = t.numNodes := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    let eL : List Bool ↪ List Bool := ⟨List.cons false, List.cons_injective⟩
    let eR : List Bool ↪ List Bool := ⟨List.cons true, List.cons_injective⟩
    have hdisj : Disjoint (l.wordDom.map eL) (r.wordDom.map eR) := by
      rw [Finset.disjoint_left]
      intro w hwL hwR
      rcases Finset.mem_map.mp hwL with ⟨u, _, rfl⟩
      rcases Finset.mem_map.mp hwR with ⟨v, _, hEq⟩
      cases hEq
    have hnil : ([] : List Bool) ∉ l.wordDom.map eL ∪ r.wordDom.map eR := by
      simp [eL, eR]
    rw [wordDom, Finset.card_insert_of_notMem hnil, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, Finset.card_map, ihl, ihr, numNodes]

/-- `wordDom` is downward closed under list prefixes. -/
theorem wordDom_prefix_closed {α : Type*} {t : BinaryTree α} {w₁ w₂ : List Bool}
    (hpre : w₁ <+: w₂) (hw₂ : w₂ ∈ t.wordDom) : w₁ ∈ t.wordDom := by
  induction t generalizing w₁ w₂ with
  | nil => simp at hw₂
  | node a l r ihl ihr =>
    rcases w₁ with _ | ⟨b₁, u₁⟩
    · simp
    · rcases w₂ with _ | ⟨b₂, u₂⟩
      · cases List.prefix_nil.mp hpre
      · rw [List.cons_prefix_cons] at hpre
        rcases hpre with ⟨rfl, hu⟩
        cases b₁
        · simp only [mem_wordDom, getWord?_node_false] at hw₂ ⊢
          exact mem_wordDom.mp (ihl hu (mem_wordDom.mpr hw₂))
        · simp only [mem_wordDom, getWord?_node_true] at hw₂ ⊢
          exact mem_wordDom.mp (ihr hu (mem_wordDom.mpr hw₂))

private lemma length_lt_height_of_mem_wordDom {α : Type*} {t : BinaryTree α} {w : List Bool}
    (hw : w ∈ t.wordDom) : w.length < t.height := by
  induction t generalizing w with
  | nil => simp at hw
  | node a l r ihl ihr =>
    rcases w with _ | ⟨b, u⟩
    · simp
    · cases b
      · have := ihl (by simpa using hw)
        simp only [List.length_cons, height]
        omega
      · have := ihr (by simpa using hw)
        simp only [List.length_cons, height]
        omega

private lemma eq_of_prefix_or_prefix_of_length_eq {u v : List Bool}
    (h : u <+: v ∨ v <+: u) (hlen : u.length = v.length) : u = v := by
  rcases h with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · simp only [List.length_append] at hlen
    have hd : d = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hd]
  · simp only [List.length_append] at hlen
    have hd : d = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hd]

/-- Every prefix chain `C ⊆ t.wordDom` has cardinality at most `t.height`. -/
theorem IsWordChain.card_le_height {α : Type*} {t : BinaryTree α} {C : Finset (List Bool)}
    (hC : IsWordChain C) (hsub : C ⊆ t.wordDom) : C.card ≤ t.height := by
  have hinj : Set.InjOn List.length (C : Set (List Bool)) := fun u hu v hv hlen ↦
    eq_of_prefix_or_prefix_of_length_eq (hC u hu v hv) hlen
  have himg : C.image List.length ⊆ Finset.range t.height := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
    exact Finset.mem_range.mpr (length_lt_height_of_mem_wordDom (hsub hw))
  calc C.card = (C.image List.length).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range t.height).card := Finset.card_le_card himg
    _ = t.height := Finset.card_range _

/-- Every binary tree `t` contains a prefix chain `C ⊆ t.wordDom` of cardinality `t.height`. -/
theorem exists_isWordChain_card_eq_height {α : Type*} (t : BinaryTree α) :
    ∃ C ⊆ t.wordDom, IsWordChain C ∧ C.card = t.height := by
  induction t with
  | nil => exact ⟨∅, Finset.empty_subset _, fun _ h ↦ absurd h (by simp), by simp⟩
  | node a l r ihl ihr =>
    by_cases hlr : r.height ≤ l.height
    · obtain ⟨CL, hCL_sub, hCL_ch, hCL_card⟩ := ihl
      let eL : List Bool ↪ List Bool := ⟨List.cons false, List.cons_injective⟩
      let C := insert ([] : List Bool) (CL.map eL)
      have hnil : ([] : List Bool) ∉ CL.map eL := by simp [eL]
      refine ⟨C, ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simp
        · rcases Finset.mem_map.mp hw' with ⟨u, hu, rfl⟩
          simpa [eL] using hCL_sub hu
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Or.inl (List.nil_prefix)
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Or.inr (List.nil_prefix)
          · rcases Finset.mem_map.mp hu' with ⟨u', huM, rfl⟩
            rcases Finset.mem_map.mp hv' with ⟨v', hvM, rfl⟩
            exact (hCL_ch u' huM v' hvM).imp
              (List.cons_prefix_cons.mpr ⟨rfl, ·⟩) (List.cons_prefix_cons.mpr ⟨rfl, ·⟩)
      · rw [Finset.card_insert_of_notMem hnil, Finset.card_map, hCL_card, height, max_eq_left hlr]
    · obtain ⟨CR, hCR_sub, hCR_ch, hCR_card⟩ := ihr
      let eR : List Bool ↪ List Bool := ⟨List.cons true, List.cons_injective⟩
      let C := insert ([] : List Bool) (CR.map eR)
      have hnil : ([] : List Bool) ∉ CR.map eR := by simp [eR]
      refine ⟨C, ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simp
        · rcases Finset.mem_map.mp hw' with ⟨u, hu, rfl⟩
          simpa [eR] using hCR_sub hu
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Or.inl (List.nil_prefix)
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Or.inr (List.nil_prefix)
          · rcases Finset.mem_map.mp hu' with ⟨u', huM, rfl⟩
            rcases Finset.mem_map.mp hv' with ⟨v', hvM, rfl⟩
            exact (hCR_ch u' huM v' hvM).imp
              (List.cons_prefix_cons.mpr ⟨rfl, ·⟩) (List.cons_prefix_cons.mpr ⟨rfl, ·⟩)
      · rw [Finset.card_insert_of_notMem hnil, Finset.card_map, hCR_card, height,
          max_eq_right (le_of_not_ge hlr)]

/-- The edge height of `t` equals the supremum of word lengths over `t.wordDom`. -/
theorem edgeHeight_eq_sup_length_wordDom {α : Type*} (t : BinaryTree α) :
    t.edgeHeight = t.wordDom.sup List.length := by
  by_cases ht : t = .nil
  · subst ht; simp
  · have hpos : 1 ≤ t.height := Nat.one_le_iff_ne_zero.mpr (height_eq_zero_iff.not.mpr ht)
    apply le_antisymm
    · obtain ⟨C, hC_sub, hC_ch, hC_card⟩ := exists_isWordChain_card_eq_height t
      have hinj : Set.InjOn List.length (C : Set (List Bool)) := fun u hu v hv hlen ↦
        eq_of_prefix_or_prefix_of_length_eq (hC_ch u hu v hv) hlen
      by_contra hlt
      push Not at hlt
      have himg : C.image List.length ⊆ Finset.range t.edgeHeight := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
        exact Finset.mem_range.mpr
          (Nat.lt_of_le_of_lt (Finset.le_sup (f := List.length) (hC_sub hw)) hlt)
      have hcard := Finset.card_le_card himg
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, hC_card, edgeHeight_def] at hcard
      omega
    · refine Finset.sup_le fun w hw ↦ ?_
      have := length_lt_height_of_mem_wordDom hw
      rw [edgeHeight_def]
      omega

/-- Every nonempty tree `t` satisfies `t.height = t.wordDom.sup List.length + 1`. -/
theorem height_eq_sup_length_wordDom_add_one {α : Type*} {t : BinaryTree α} (ht : t ≠ .nil) :
    t.height = t.wordDom.sup List.length + 1 := by
  rw [height_eq_edgeHeight_add_one ht, edgeHeight_eq_sup_length_wordDom]

/-- Subtree node count at `w` equals the number of occupied words having `w` as a prefix. -/
theorem subtreeCount_eq_card_filter_prefix {α : Type*} (t : BinaryTree α) (w : List Bool) :
    t.subtreeCount w = (t.wordDom.filter (w <+: ·)).card := by
  rw [subtreeCount_def, ← card_wordDom]
  let e : List Bool ↪ List Bool := ⟨(w ++ ·), List.append_right_injective w⟩
  have hmap : (t.wordSubtree w).wordDom.map e = t.wordDom.filter (w <+: ·) := by
    ext u
    simp only [Finset.mem_map, mem_wordDom, getWord?_wordSubtree, Finset.mem_filter, e,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, ⟨v, rfl⟩⟩
    · rintro ⟨hu, ⟨v, rfl⟩⟩
      exact ⟨v, hu, rfl⟩
  rw [← Finset.card_map e, hmap]

/-- `0 < t.subtreeCount w` if and only if `w ∈ t.wordDom`. -/
theorem pos_subtreeCount_iff {α : Type*} {t : BinaryTree α} {w : List Bool} :
    0 < t.subtreeCount w ↔ w ∈ t.wordDom := by
  rw [subtreeCount_eq_card_filter_prefix, Finset.card_pos]
  constructor
  · rintro ⟨u, hu⟩
    rw [Finset.mem_filter] at hu
    exact wordDom_prefix_closed hu.2 hu.1
  · intro hw
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, List.prefix_rfl⟩⟩

/-- At an occupied word `w ∈ t.wordDom`, `subtreeCount` splits into left + right + 1. -/
theorem subtreeCount_eq_add_children_add_one {α : Type*} {t : BinaryTree α} {w : List Bool}
    (hw : w ∈ t.wordDom) :
    t.subtreeCount w = t.subtreeCount (w ++ [false]) + t.subtreeCount (w ++ [true]) + 1 := by
  induction w generalizing t with
  | nil =>
    cases t with
    | nil => simp at hw
    | node a l r => simp [numNodes]
  | cons b w ih =>
    cases t with
    | nil => simp at hw
    | node a l r =>
      cases b
      · simpa using ih (t := l) (by simpa using hw)
      · simpa using ih (t := r) (by simpa using hw)

/-- Subtree node count never exceeds `t.numNodes`. -/
theorem subtreeCount_le_numNodes {α : Type*} (t : BinaryTree α) (w : List Bool) :
    t.subtreeCount w ≤ t.numNodes := by
  rw [subtreeCount_eq_card_filter_prefix, ← card_wordDom]
  exact Finset.card_filter_le _ _

/-- Every subtree proportion lies in `[0, 1]`. -/
theorem subtreeProp_mem_Icc {α : Type*} (t : BinaryTree α) (w : List Bool) :
    t.subtreeProp w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [subtreeProp_def]
  rcases Nat.eq_zero_or_pos t.numNodes with h0 | hpos
  · simp [h0]
  · refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hpos)).mpr ?_⟩
    exact_mod_cast subtreeCount_le_numNodes t w

end BinaryWords

section OrderInvariance

private lemma filter_map_of_iff {α β : Type*} (f : α → β) (p : α → Bool) (q : β → Bool)
    (zs : List α) (h : ∀ z ∈ zs, q (f z) = p z) :
    (zs.map f).filter q = (zs.filter p).map f := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have hz := h z List.mem_cons_self
    have ih' := ih fun x hx ↦ h x (List.mem_cons_of_mem z hx)
    simp only [List.map_cons, List.filter_cons, hz]
    cases p z <;> simp [ih']

/-- Order-preserving relabeling invariance of `ofSeq`. -/
theorem ofSeq_map_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    {xs : List α} (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x < f y ↔ x < y) :
    ofSeq (xs.map f) = (ofSeq xs).map f := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    cases xs with
    | nil => rfl
    | cons a zs =>
      have hlen_zs : zs.length + 1 = n := by simpa using hlen
      have hfL : (zs.map f).filter (· < f a) = (zs.filter (· < a)).map f :=
        filter_map_of_iff f (· < a) (· < f a) zs fun z hz ↦
          decide_eq_decide.mpr (hf z (List.mem_cons_of_mem a hz) a List.mem_cons_self)
      have hfR : (zs.map f).filter (f a < ·) = (zs.filter (a < ·)).map f :=
        filter_map_of_iff f (a < ·) (f a < ·) zs fun z hz ↦
          decide_eq_decide.mpr (hf a List.mem_cons_self z (List.mem_cons_of_mem a hz))
      have ihL := ih (zs.filter (· < a)).length
        (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by omega))
        (fun x hx y hy ↦ hf x (List.mem_cons_of_mem a (List.mem_of_mem_filter hx))
          y (List.mem_cons_of_mem a (List.mem_of_mem_filter hy))) rfl
      have ihR := ih (zs.filter (a < ·)).length
        (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by omega))
        (fun x hx y hy ↦ hf x (List.mem_cons_of_mem a (List.mem_of_mem_filter hx))
          y (List.mem_cons_of_mem a (List.mem_of_mem_filter hy))) rfl
      rw [List.map_cons, ofSeq_cons, ofSeq_cons, map, hfL, hfR, ihL, ihR]

/-- Unlabeled shape invariance of `ofSeq` under strict-order-equivalent relabeling. -/
theorem map_unit_ofSeq_map_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    {xs : List α} (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x < f y ↔ x < y) :
    (ofSeq (xs.map f)).map (fun _ ↦ ()) = (ofSeq xs).map (fun _ ↦ ()) := by
  rw [ofSeq_map_of_lt_iff hf, ← comp_map]

/-- Strict monotonicity on `{x | x ∈ xs}` commutes `ofSeq` with `List.map`. -/
theorem ofSeq_map_of_strictMonoOn {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    {xs : List α} (hf : StrictMonoOn f {x | x ∈ xs}) :
    ofSeq (xs.map f) = (ofSeq xs).map f :=
  ofSeq_map_of_lt_iff fun _ hx _ hy ↦ hf.lt_iff_lt hx hy

/-- Order-preserving relabeling invariance of `ofTuple`. -/
theorem ofTuple_comp_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β] {n : ℕ}
    {f : α → β} {y : Fin n → α} (hf : ∀ i j : Fin n, f (y i) < f (y j) ↔ y i < y j) :
    ofTuple (f ∘ y) = (ofTuple y).map f := by
  rw [ofTuple_def, ofTuple_def, ← List.map_ofFn]
  refine ofSeq_map_of_lt_iff fun a ha b hb ↦ ?_
  rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
  rcases List.mem_ofFn.mp hb with ⟨j, rfl⟩
  exact hf i j

/-- Unlabeled shape invariance of `ofTuple` under strict-order-equivalent relabeling. -/
theorem map_unit_ofTuple_comp_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β] {n : ℕ}
    {f : α → β} {y : Fin n → α} (hf : ∀ i j : Fin n, f (y i) < f (y j) ↔ y i < y j) :
    (ofTuple (f ∘ y)).map (fun _ ↦ ()) = (ofTuple y).map (fun _ ↦ ()) := by
  rw [ofTuple_comp_of_lt_iff hf, ← comp_map]

end OrderInvariance

end BinaryTree
