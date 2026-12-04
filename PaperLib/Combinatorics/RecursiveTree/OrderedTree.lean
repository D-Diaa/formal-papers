module

public import Mathlib.Basic.Nontrivial.Defs
public import Mathlib.Order.Defs.PartialOrder

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Polymorphic Rooted Ordered Trees, Depth-First Contour Insertion, and Heap Ordering

This module develops polymorphic rooted ordered (planar) trees `OrderedTree α` over an arbitrary
label type `α`, depth-first pre-order contour slot insertion (`OrderedTree.insertAtSlot`), inverse
leaf search and extraction (`OrderedTree.findAndRemoveLeaf`), and the heap-ordering predicate
`OrderedTree.IsHeapOrdered` over ordered label types `[LT α]` and `[Preorder α]`.

## Main declarations

- `OrderedTree`, `OrderedTree.ind`, `OrderedTree.label`, `OrderedTree.children`,
  `OrderedTree.ext`, `OrderedTree.nodeCount`, `OrderedTree.preOrderLabels`,
  `OrderedTree.length_preOrderLabels`, `OrderedTree.slotCount`, `OrderedTree.slotCount_node`,
  `OrderedTree.slotCount_add_one`: polymorphic rooted ordered trees, custom induction principle,
  vertex counts, pre-order label lists, and the `2 * t.nodeCount - 1` contour insertion slot count.
- `OrderedTree.insertAtSlot`, `OrderedTree.insertInChildren`, `OrderedTree.nodeCount_insertAtSlot`,
  `OrderedTree.slotCount_insertAtSlot`, `OrderedTree.label_insertAtSlot`,
  `OrderedTree.preOrderLabels_insertAtSlot_perm`: depth-first pre-order contour insertion at
  1-indexed slots `1, ..., t.slotCount` and its count, root-label, and permutation invariants.
- `OrderedTree.findAndRemoveLeaf`, `OrderedTree.findAndRemoveInChildren`,
  `OrderedTree.findAndRemoveLeaf_insertAtSlot`, `OrderedTree.insertAtSlot_of_findAndRemoveLeaf`,
  `OrderedTree.eq_of_insertAtSlot_eq`: leaf search and extraction together with two-sided
  round-trip inversion theorems.
- `OrderedTree.IsHeapOrdered`, `OrderedTree.isHeapOrdered_node_iff`,
  `OrderedTree.instDecidableIsHeapOrdered`, `OrderedTree.label_le_of_isHeapOrdered`,
  `OrderedTree.label_lt_of_isHeapOrdered_mem_child`, `OrderedTree.isHeapOrdered_insertAtSlot`,
  `OrderedTree.isHeapOrdered_of_findAndRemoveLeaf`,
  `OrderedTree.exists_findAndRemoveLeaf_of_isHeapOrdered`,
  `OrderedTree.exists_isHeapOrdered`, `OrderedTree.exists_not_isHeapOrdered`: heap-ordered trees,
  root-minimality, preservation under insertion and leaf removal, maximal-leaf extraction, and
  concrete positive and negative witnesses on `OrderedTree ℕ`.
-/

@[expose] public section

/-! ### 1. Polymorphic Rooted Ordered Trees and Basic API -/

/-- A rooted ordered (planar) tree whose vertices carry labels in `α` and whose children at each
node form an ordered list from left to right. -/
inductive OrderedTree (α : Type*) : Type _ where
  /-- A node with root label `label` and left-to-right ordered list of child subtrees `children`. -/
  | node (label : α) (children : List (OrderedTree α)) : OrderedTree α
  deriving Repr

namespace OrderedTree

section Basic

variable {α : Type*}

/-- Canonical inhabited instance for `OrderedTree α` given by the leaf `.node default []`. -/
instance instInhabited [Inhabited α] : Inhabited (OrderedTree α) :=
  ⟨.node default []⟩

/-- Any nonempty label type `α` yields a nonempty type of ordered trees. -/
instance instNonempty [Nonempty α] : Nonempty (OrderedTree α) :=
  Nonempty.map (fun a ↦ .node a []) ‹Nonempty α›

/-- Any nonempty label type `α` yields at least two distinct ordered trees: a single leaf and a
root with one leaf child. -/
instance instNontrivial [Nonempty α] : Nontrivial (OrderedTree α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨⟨.node a [], .node a [.node a []], fun h ↦ by cases h⟩⟩

private theorem indList {P : OrderedTree α → Prop}
    (h : ∀ (l : α) (cs : List (OrderedTree α)), (∀ c ∈ cs, P c) → P (.node l cs)) :
    ∀ (cs : List (OrderedTree α)) (c : OrderedTree α), c ∈ cs → P c
  | [], _, hc => nomatch hc
  | .node l cs :: xs, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hxs
    · exact h l cs (indList h cs)
    · exact indList h xs c hxs

/-- Structural induction principle for `OrderedTree α`, providing the inductive hypothesis for all
children `c ∈ cs` of `.node l cs`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {P : OrderedTree α → Prop}
    (node : ∀ (l : α) (cs : List (OrderedTree α)), (∀ c ∈ cs, P c) → P (.node l cs)) :
    ∀ t : OrderedTree α, P t
  | .node l cs => node l cs (indList node cs)

mutual
  /-- Boolean structural equality check on `OrderedTree α`. -/
  def beq [BEq α] : OrderedTree α → OrderedTree α → Bool
    | .node l₁ cs₁, .node l₂ cs₂ => l₁ == l₂ && beqList cs₁ cs₂

  /-- Boolean structural equality check on lists of `OrderedTree α`. -/
  def beqList [BEq α] : List (OrderedTree α) → List (OrderedTree α) → Bool
    | [], [] => true
    | c₁ :: cs₁, c₂ :: cs₂ => beq c₁ c₂ && beqList cs₁ cs₂
    | _, _ => false
end

/-- Boolean equality `beq` coincides with propositional equality when `[DecidableEq α]`. -/
theorem beq_eq_true_iff [DecidableEq α] :
    ∀ (t₁ t₂ : OrderedTree α), beq t₁ t₂ = true ↔ t₁ = t₂ := by
  intro t₁
  induction t₁ with
  | node l₁ cs₁ ih =>
    intro t₂
    cases t₂ with
    | node l₂ cs₂ =>
      simp only [beq, Bool.and_eq_true, beq_iff_eq, node.injEq]
      refine and_congr Iff.rfl ?_
      clear l₁ l₂
      induction cs₁ generalizing cs₂ with
      | nil =>
        cases cs₂ <;> simp [beqList]
      | cons c₁ cs₁ ihcs =>
        cases cs₂ with
        | nil => simp [beqList]
        | cons c₂ cs₂ =>
          simp only [beqList, Bool.and_eq_true, List.cons.injEq]
          exact and_congr (ih c₁ List.mem_cons_self c₂)
            (ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c₁ hd)) cs₂)

/-- Decidable structural equality on `OrderedTree α` whenever `α` has decidable equality. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (OrderedTree α) :=
  fun t₁ t₂ ↦ decidable_of_iff (beq t₁ t₂ = true) (beq_eq_true_iff t₁ t₂)

/-- Root label of a rooted ordered tree. -/
def label : OrderedTree α → α
  | .node l _ => l

/-- Definitional characterization of `OrderedTree.label`. -/
theorem label_def (t : OrderedTree α) :
    t.label = match t with | .node l _ => l :=
  rfl

@[simp, grind =]
theorem label_node (l : α) (cs : List (OrderedTree α)) : (node l cs).label = l :=
  rfl

/-- Ordered list of direct child subtrees of the root of an ordered tree. -/
def children : OrderedTree α → List (OrderedTree α)
  | .node _ cs => cs

/-- Definitional characterization of `OrderedTree.children`. -/
theorem children_def (t : OrderedTree α) :
    t.children = match t with | .node _ cs => cs :=
  rfl

@[simp, grind =]
theorem children_node (l : α) (cs : List (OrderedTree α)) : (node l cs).children = cs :=
  rfl

/-- Reconstructing an ordered tree from its root label and children recovers the tree. -/
theorem node_label_children (t : OrderedTree α) : node t.label t.children = t := by
  cases t
  rfl

/-- Extensionality for `OrderedTree α`: two trees are equal iff they have the same root label and
the same ordered list of child subtrees. -/
@[ext]
theorem ext {t₁ t₂ : OrderedTree α} (hl : t₁.label = t₂.label)
    (hc : t₁.children = t₂.children) : t₁ = t₂ := by
  cases t₁
  cases t₂
  simp only [label_node, children_node] at hl hc
  subst hl hc
  rfl

mutual
  /-- Total number of vertices (nodes) in a rooted ordered tree. -/
  def nodeCount : OrderedTree α → ℕ
    | .node _ cs => 1 + nodeCountList cs

  /-- Total number of vertices summed across a list of child subtrees. -/
  def nodeCountList : List (OrderedTree α) → ℕ
    | [] => 0
    | c :: cs => nodeCount c + nodeCountList cs
end

private theorem nodeCountList_eq_sum (cs : List (OrderedTree α)) :
    nodeCountList cs = (cs.map nodeCount).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [nodeCountList, List.map_cons, List.sum_cons, ih]

@[simp, grind =]
theorem nodeCount_node (l : α) (cs : List (OrderedTree α)) :
    (node l cs).nodeCount = 1 + (cs.map nodeCount).sum := by
  rw [nodeCount, nodeCountList_eq_sum]

/-- A single-vertex leaf tree `OrderedTree.node l []` has vertex count `1`. -/
theorem nodeCount_leaf (l : α) : (OrderedTree.node l []).nodeCount = 1 :=
  rfl

/-- Every ordered tree has at least one vertex (its root). -/
theorem one_le_nodeCount (t : OrderedTree α) : 1 ≤ t.nodeCount := by
  cases t
  simp

/-- Every ordered tree has strictly positive vertex count. -/
theorem nodeCount_pos (t : OrderedTree α) : 0 < t.nodeCount :=
  t.one_le_nodeCount

private theorem le_sum_of_mem {n : ℕ} : ∀ {l : List ℕ}, n ∈ l → n ≤ l.sum
  | [], h => nomatch h
  | x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hxs
    · simp
    · exact Nat.le_trans (le_sum_of_mem hxs) (Nat.le_add_left _ _)

/-- Every child subtree has strictly fewer vertices than its parent tree. -/
theorem nodeCount_child_lt {l : α} {cs : List (OrderedTree α)} {c : OrderedTree α}
    (hc : c ∈ cs) : c.nodeCount < (node l cs).nodeCount := by
  have hle : c.nodeCount ≤ (cs.map nodeCount).sum :=
    le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
  rw [nodeCount_node]
  omega

/-- An ordered tree has exactly one vertex iff its root has no children. -/
theorem nodeCount_eq_one_iff (t : OrderedTree α) : t.nodeCount = 1 ↔ t.children = [] := by
  cases t with
  | node l cs =>
    cases cs with
    | nil => simp
    | cons c cs =>
      have hc := one_le_nodeCount c
      simp only [nodeCount_node, List.map_cons, List.sum_cons, children_node, reduceCtorEq,
        iff_false]
      omega

mutual
  /-- Depth-first pre-order traversal of the vertex labels of an ordered tree. -/
  def preOrderLabels : OrderedTree α → List α
    | .node l cs => l :: preOrderLabelsList cs

  /-- Concatenated depth-first pre-order label lists across a list of child subtrees. -/
  def preOrderLabelsList : List (OrderedTree α) → List α
    | [] => []
    | c :: cs => preOrderLabels c ++ preOrderLabelsList cs
end

private theorem preOrderLabelsList_eq_flatten (cs : List (OrderedTree α)) :
    preOrderLabelsList cs = (cs.map preOrderLabels).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [preOrderLabelsList, List.map_cons, List.flatten_cons, ih]

@[simp, grind =]
theorem preOrderLabels_node (l : α) (cs : List (OrderedTree α)) :
    (node l cs).preOrderLabels = l :: (cs.map preOrderLabels).flatten := by
  rw [preOrderLabels, preOrderLabelsList_eq_flatten]

/-- The pre-order label list of a single leaf `OrderedTree.node l []` is `[l]`. -/
theorem preOrderLabels_leaf (l : α) : (OrderedTree.node l []).preOrderLabels = [l] :=
  rfl

/-- The length of `t.preOrderLabels` equals the total vertex count `t.nodeCount`. -/
@[simp, grind =]
theorem length_preOrderLabels (t : OrderedTree α) : t.preOrderLabels.length = t.nodeCount := by
  induction t with
  | node l cs ih =>
    rw [preOrderLabels_node, nodeCount_node, List.length_cons, Nat.add_comm]
    congr 1
    induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]
      rw [ih c List.mem_cons_self, ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]

/-- The pre-order label list of any ordered tree is nonempty. -/
theorem preOrderLabels_ne_nil (t : OrderedTree α) : t.preOrderLabels ≠ [] := by
  cases t
  simp

@[simp]
theorem label_mem_preOrderLabels (t : OrderedTree α) : t.label ∈ t.preOrderLabels := by
  cases t
  simp

/-- A label `x` occurs in `(node l cs).preOrderLabels` iff `x = l` or `x` occurs in some child
subtree `c ∈ cs`. -/
theorem mem_preOrderLabels_node_iff {x l : α} {cs : List (OrderedTree α)} :
    x ∈ (node l cs).preOrderLabels ↔ x = l ∨ ∃ c ∈ cs, x ∈ c.preOrderLabels := by
  simp [preOrderLabels_node, List.mem_flatten]

/-- Every label occurring in a child subtree also occurs in the parent tree's pre-order
traversal. -/
theorem mem_preOrderLabels_of_mem_children {x : α} {t c : OrderedTree α}
    (hc : c ∈ t.children) (hx : x ∈ c.preOrderLabels) : x ∈ t.preOrderLabels := by
  cases t
  exact mem_preOrderLabels_node_iff.mpr (Or.inr ⟨c, hc, hx⟩)

/-- Every direct child's root label occurs in the parent tree's pre-order traversal. -/
theorem label_mem_preOrderLabels_of_mem_children {t c : OrderedTree α}
    (hc : c ∈ t.children) : c.label ∈ t.preOrderLabels :=
  mem_preOrderLabels_of_mem_children hc c.label_mem_preOrderLabels

/-- Number of 1-indexed depth-first pre-order contour insertion slots around an ordered tree,
equal to `2 * t.nodeCount - 1`. -/
def slotCount (t : OrderedTree α) : ℕ :=
  2 * t.nodeCount - 1

/-- Definitional characterization of `OrderedTree.slotCount`. -/
theorem slotCount_def (t : OrderedTree α) : t.slotCount = 2 * t.nodeCount - 1 :=
  rfl

/-- Every ordered tree has at least one contour insertion slot. -/
theorem one_le_slotCount (t : OrderedTree α) : 1 ≤ t.slotCount := by
  have h := t.one_le_nodeCount
  rw [slotCount_def]
  omega

/-- Every ordered tree has a strictly positive number of contour insertion slots. -/
theorem slotCount_pos (t : OrderedTree α) : 0 < t.slotCount :=
  t.one_le_slotCount

/-- Adding one to `t.slotCount` yields `2 * t.nodeCount`. -/
theorem slotCount_add_one (t : OrderedTree α) : t.slotCount + 1 = 2 * t.nodeCount := by
  have h := t.one_le_nodeCount
  rw [slotCount_def]
  omega

@[simp, grind =]
theorem slotCount_node (l : α) (cs : List (OrderedTree α)) :
    (node l cs).slotCount = 1 + (cs.map fun c ↦ c.slotCount + 1).sum := by
  rw [slotCount_def, nodeCount_node]
  have hsum : (cs.map fun c ↦ c.slotCount + 1).sum = 2 * (cs.map nodeCount).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      rw [List.map_cons, List.sum_cons, slotCount_add_one, ih, List.map_cons, List.sum_cons]
      omega
  omega

/-- A single-vertex leaf tree `.node l []` has `slotCount = 1`. -/
theorem slotCount_leaf (l : α) : (node l []).slotCount = 1 :=
  rfl

/-- An ordered tree has `slotCount = 1` iff it is a single-vertex tree (`nodeCount = 1`). -/
theorem slotCount_eq_one_iff (t : OrderedTree α) : t.slotCount = 1 ↔ t.nodeCount = 1 := by
  have h := t.slotCount_add_one
  omega

end Basic

/-! ### 2. Depth-First Pre-Order Contour Insertion -/

section ContourInsertion

variable {α : Type*}

mutual
  /-- Depth-first pre-order contour insertion into an ordered tree `t`: attaches a new leaf
  labelled `newLabel` at 1-indexed contour slot `pos` (`1, ..., t.slotCount`), clamping `pos ≤ 1`
  to the leftmost child position and `pos > t.slotCount` to the rightmost child position. -/
  def insertAtSlot : OrderedTree α → ℕ → α → OrderedTree α
    | .node r cs, pos, newLabel => .node r (insertInChildren cs pos newLabel)

  /-- Auxiliary contour insertion across a list of sibling subtrees at 1-indexed contour slot
  `pos`. -/
  def insertInChildren : List (OrderedTree α) → ℕ → α → List (OrderedTree α)
    | [], _, newLabel => [.node newLabel []]
    | c :: cs, pos, newLabel =>
      if pos ≤ 1 then
        .node newLabel [] :: c :: cs
      else if pos ≤ c.slotCount + 1 then
        insertAtSlot c (pos - 1) newLabel :: cs
      else
        c :: insertInChildren cs (pos - (c.slotCount + 1)) newLabel
end

@[simp, grind =]
theorem insertAtSlot_node (r : α) (cs : List (OrderedTree α)) (pos : ℕ) (x : α) :
    (node r cs).insertAtSlot pos x = node r (insertInChildren cs pos x) :=
  rfl

/-- Contour insertion into a single-vertex leaf attaches `node x []` as its sole child. -/
theorem insertAtSlot_leaf (r : α) (pos : ℕ) (x : α) :
    (OrderedTree.node r []).insertAtSlot pos x = node r [node x []] :=
  rfl

@[simp, grind =]
theorem insertInChildren_nil (pos : ℕ) (x : α) :
    insertInChildren ([] : List (OrderedTree α)) pos x = [node x []] :=
  rfl

/-- Recursive unfolding of `insertInChildren` on a nonempty child list. -/
theorem insertInChildren_cons (c : OrderedTree α) (cs : List (OrderedTree α))
    (pos : ℕ) (x : α) :
    insertInChildren (c :: cs) pos x =
      if pos ≤ 1 then node x [] :: c :: cs
      else if pos ≤ c.slotCount + 1 then c.insertAtSlot (pos - 1) x :: cs
      else c :: insertInChildren cs (pos - (c.slotCount + 1)) x :=
  rfl

/-- When `pos ≤ 1`, `insertInChildren (c :: cs) pos x` prepends `node x []` to the left of `c`. -/
theorem insertInChildren_cons_of_le_one {c : OrderedTree α} {cs : List (OrderedTree α)}
    {pos : ℕ} (hp : pos ≤ 1) (x : α) :
    insertInChildren (c :: cs) pos x = node x [] :: c :: cs := by
  rw [insertInChildren_cons]
  split_ifs
  rfl

/-- When `1 < pos ≤ c.slotCount + 1`, `insertInChildren (c :: cs) pos x` recurses into `c` at slot
`pos - 1`. -/
theorem insertInChildren_cons_of_lt_le {c : OrderedTree α} {cs : List (OrderedTree α)}
    {pos : ℕ} (hp₁ : 1 < pos) (hp₂ : pos ≤ c.slotCount + 1) (x : α) :
    insertInChildren (c :: cs) pos x = c.insertAtSlot (pos - 1) x :: cs := by
  rw [insertInChildren_cons]
  split_ifs <;> first | rfl | omega

/-- When `c.slotCount + 1 < pos`, `insertInChildren (c :: cs) pos x` skips `c` and shifts `pos` by
`c.slotCount + 1`. -/
theorem insertInChildren_cons_of_gt {c : OrderedTree α} {cs : List (OrderedTree α)}
    {pos : ℕ} (hp : c.slotCount + 1 < pos) (x : α) :
    insertInChildren (c :: cs) pos x = c :: insertInChildren cs (pos - (c.slotCount + 1)) x := by
  rw [insertInChildren_cons]
  split_ifs <;> first | rfl | omega

/-- Contour insertion into any child list produces a nonempty child list. -/
theorem insertInChildren_ne_nil (cs : List (OrderedTree α)) (pos : ℕ) (x : α) :
    insertInChildren cs pos x ≠ [] := by
  cases cs with
  | nil => simp
  | cons c cs =>
    rw [insertInChildren_cons]
    split_ifs <;> simp

/-- After contour insertion, the root always has at least one child. -/
theorem children_insertAtSlot_ne_nil (t : OrderedTree α) (pos : ℕ) (x : α) :
    (t.insertAtSlot pos x).children ≠ [] := by
  cases t
  exact insertInChildren_ne_nil _ pos x

/-- A tree formed by contour insertion is never a single-vertex leaf. -/
theorem insertAtSlot_ne_leaf (t : OrderedTree α) (pos : ℕ) (x y : α) :
    t.insertAtSlot pos x ≠ node y [] := by
  intro h
  have hc := congrArg children h
  rw [children_node] at hc
  exact children_insertAtSlot_ne_nil t pos x hc

/-- Slot `0` clamps to the leftmost slot `1`. -/
theorem insertAtSlot_zero (t : OrderedTree α) (x : α) :
    t.insertAtSlot 0 x = t.insertAtSlot 1 x := by
  cases t with
  | node r cs =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp [insertInChildren_cons_of_le_one]

@[simp, grind =]
theorem label_insertAtSlot (t : OrderedTree α) (pos : ℕ) (x : α) :
    (t.insertAtSlot pos x).label = t.label := by
  cases t
  rfl

private theorem sum_map_nodeCount_insertInChildren (cs : List (OrderedTree α)) {x : α}
    (ih : ∀ c ∈ cs, ∀ pos, (c.insertAtSlot pos x).nodeCount = c.nodeCount + 1) (pos : ℕ) :
    ((insertInChildren cs pos x).map nodeCount).sum = (cs.map nodeCount).sum + 1 := by
  induction cs generalizing pos with
  | nil => simp
  | cons c cs ihcs =>
    by_cases hp₁ : pos ≤ 1
    · rw [insertInChildren_cons_of_le_one hp₁]
      simp [Nat.add_comm]
    · by_cases hp₂ : pos ≤ c.slotCount + 1
      · rw [insertInChildren_cons_of_lt_le (by omega) hp₂]
        simp only [List.map_cons, List.sum_cons, ih c List.mem_cons_self]
        omega
      · rw [insertInChildren_cons_of_gt (by omega)]
        simp only [List.map_cons, List.sum_cons,
          ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))]
        omega

/-- Contour insertion increases the vertex count by `1`. -/
@[simp, grind =]
theorem nodeCount_insertAtSlot (t : OrderedTree α) (pos : ℕ) (x : α) :
    (t.insertAtSlot pos x).nodeCount = t.nodeCount + 1 := by
  induction t generalizing pos with
  | node r cs ih =>
    rw [insertAtSlot_node, nodeCount_node, nodeCount_node,
      sum_map_nodeCount_insertInChildren cs ih pos]
    omega

/-- Contour insertion increases the contour slot count by `2`. -/
@[simp, grind =]
theorem slotCount_insertAtSlot (t : OrderedTree α) (pos : ℕ) (x : α) :
    (t.insertAtSlot pos x).slotCount = t.slotCount + 2 := by
  have h := t.one_le_nodeCount
  rw [slotCount_def, slotCount_def, nodeCount_insertAtSlot]
  omega

private theorem flatten_map_preOrderLabels_insertInChildren_perm (cs : List (OrderedTree α))
    {x : α}
    (ih : ∀ c ∈ cs, ∀ pos, (c.insertAtSlot pos x).preOrderLabels.Perm (x :: c.preOrderLabels))
    (pos : ℕ) :
    ((insertInChildren cs pos x).map preOrderLabels).flatten.Perm
      (x :: (cs.map preOrderLabels).flatten) := by
  induction cs generalizing pos with
  | nil => simp
  | cons c cs ihcs =>
    by_cases hp₁ : pos ≤ 1
    · rw [insertInChildren_cons_of_le_one hp₁]
      simp
    · by_cases hp₂ : pos ≤ c.slotCount + 1
      · rw [insertInChildren_cons_of_lt_le (by omega) hp₂]
        simp only [List.map_cons, List.flatten_cons]
        simpa [List.cons_append] using
          (ih c List.mem_cons_self (pos - 1)).append_right (cs.map preOrderLabels).flatten
      · rw [insertInChildren_cons_of_gt (by omega)]
        simp only [List.map_cons, List.flatten_cons]
        have hperm :=
          (ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))
            (pos - (c.slotCount + 1))).append_left c.preOrderLabels
        exact hperm.trans List.perm_middle

/-- Contour insertion inserts `x` into `t.preOrderLabels` up to list permutation. -/
theorem preOrderLabels_insertAtSlot_perm (t : OrderedTree α) (pos : ℕ) (x : α) :
    (t.insertAtSlot pos x).preOrderLabels.Perm (x :: t.preOrderLabels) := by
  induction t generalizing pos with
  | node r cs ih =>
    rw [insertAtSlot_node, preOrderLabels_node, preOrderLabels_node]
    have hperm := (flatten_map_preOrderLabels_insertInChildren_perm cs ih pos).cons r
    exact hperm.trans (List.Perm.swap x r _)

@[simp]
theorem mem_preOrderLabels_insertAtSlot_iff (t : OrderedTree α) (pos : ℕ) (x y : α) :
    y ∈ (t.insertAtSlot pos x).preOrderLabels ↔ y = x ∨ y ∈ t.preOrderLabels := by
  simpa only [List.mem_cons] using (t.preOrderLabels_insertAtSlot_perm pos x).mem_iff

@[simp]
theorem nodup_preOrderLabels_insertAtSlot_iff (t : OrderedTree α) (pos : ℕ) (x : α) :
    (t.insertAtSlot pos x).preOrderLabels.Nodup ↔
      x ∉ t.preOrderLabels ∧ t.preOrderLabels.Nodup := by
  rw [(t.preOrderLabels_insertAtSlot_perm pos x).nodup_iff, List.nodup_cons]

end ContourInsertion

/-! ### 3. Leaf Search and Removal -/

section LeafRemoval

variable {α : Type*} [DecidableEq α]

mutual
  /-- Locates a leaf labelled `target` in depth-first pre-order inside `t`, returning
  `some (t', pos)` where `t'` is the tree after removing that leaf and `pos` is the 1-indexed
  contour slot of `t'` at which `target` was attached, or `none` if no non-root leaf has label
  `target`. -/
  def findAndRemoveLeaf : OrderedTree α → α → Option (OrderedTree α × ℕ)
    | .node r cs, target =>
      (findAndRemoveInChildren cs target).map fun p ↦ (.node r p.1, p.2)

  /-- Auxiliary leaf search and removal across a list of sibling subtrees, tracking the
  cumulative contour slot offset. -/
  def findAndRemoveInChildren :
      List (OrderedTree α) → α → Option (List (OrderedTree α) × ℕ)
    | [], _ => none
    | c :: cs, target =>
      if c = .node target [] then
        some (cs, 1)
      else
        match findAndRemoveLeaf c target with
        | some (c', pos) => some (c' :: cs, pos + 1)
        | none =>
          (findAndRemoveInChildren cs target).map fun p ↦
            (c :: p.1, p.2 + (c.slotCount + 1))
end

@[simp, grind =]
theorem findAndRemoveLeaf_node (r : α) (cs : List (OrderedTree α)) (target : α) :
    (node r cs).findAndRemoveLeaf target =
      (findAndRemoveInChildren cs target).map fun p ↦ (node r p.1, p.2) :=
  rfl

/-- Searching for a non-root leaf in a single-vertex tree always returns `none`. -/
theorem findAndRemoveLeaf_leaf (r target : α) :
    (OrderedTree.node r []).findAndRemoveLeaf target = none :=
  rfl

@[simp, grind =]
theorem findAndRemoveInChildren_nil (target : α) :
    findAndRemoveInChildren ([] : List (OrderedTree α)) target = none :=
  rfl

/-- Unfolding of `findAndRemoveInChildren` on a nonempty child list. -/
theorem findAndRemoveInChildren_cons (c : OrderedTree α) (cs : List (OrderedTree α))
    (target : α) :
    findAndRemoveInChildren (c :: cs) target =
      if c = node target [] then some (cs, 1)
      else
        match c.findAndRemoveLeaf target with
        | some (c', pos) => some (c' :: cs, pos + 1)
        | none =>
          (findAndRemoveInChildren cs target).map fun p ↦
            (c :: p.1, p.2 + (c.slotCount + 1)) :=
  rfl

/-- When the head child is the leaf `node target []`, `findAndRemoveInChildren` removes it at
contour slot `1`. -/
theorem findAndRemoveInChildren_cons_of_leaf (cs : List (OrderedTree α)) (target : α) :
    findAndRemoveInChildren (node target [] :: cs) target = some (cs, 1) := by
  rw [findAndRemoveInChildren_cons]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- When the head child `c` is not the leaf `node target []`, `findAndRemoveInChildren` searches
inside `c` before falling back to `cs`. -/
theorem findAndRemoveInChildren_cons_of_ne {c : OrderedTree α} (cs : List (OrderedTree α))
    {target : α} (hne : c ≠ node target []) :
    findAndRemoveInChildren (c :: cs) target =
      match c.findAndRemoveLeaf target with
      | some (c', pos) => some (c' :: cs, pos + 1)
      | none =>
        (findAndRemoveInChildren cs target).map fun p ↦
          (c :: p.1, p.2 + (c.slotCount + 1)) := by
  rw [findAndRemoveInChildren_cons]
  split_ifs with h
  · exact absurd h hne
  · rfl

private theorem insertInChildren_of_findAndRemoveInChildren (cs : List (OrderedTree α)) (x : α)
    (ih : ∀ c ∈ cs, ∀ c' pos', c.findAndRemoveLeaf x = some (c', pos') →
      1 ≤ pos' ∧ pos' ≤ c'.slotCount ∧ c'.insertAtSlot pos' x = c)
    {cs' : List (OrderedTree α)} {pos : ℕ}
    (h : findAndRemoveInChildren cs x = some (cs', pos)) :
    1 ≤ pos ∧ pos ≤ 1 + (cs'.map fun d ↦ d.slotCount + 1).sum ∧
      insertInChildren cs' pos x = cs := by
  induction cs generalizing cs' pos with
  | nil => simp at h
  | cons c cs ihcs =>
    rw [findAndRemoveInChildren_cons] at h
    split_ifs at h with hc
    · rcases Prod.mk.inj (Option.some.inj h) with ⟨hcs', hpos⟩
      subst hcs' hpos
      refine ⟨Nat.le_refl 1, Nat.le_add_right 1 _, ?_⟩
      rw [hc]
      cases cs with
      | nil => rfl
      | cons d ds => exact insertInChildren_cons_of_le_one (Nat.le_refl 1) x
    · cases hrem : c.findAndRemoveLeaf x with
      | some p =>
        rcases p with ⟨c', pos'⟩
        rw [hrem] at h
        rcases Prod.mk.inj (Option.some.inj h) with ⟨hcs', hpos⟩
        subst hcs' hpos
        obtain ⟨h1, h2, hins⟩ := ih c List.mem_cons_self c' pos' hrem
        refine ⟨by omega, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons]
          omega
        · rw [insertInChildren_cons_of_lt_le (by omega) (by omega), Nat.add_sub_cancel, hins]
      | none =>
        rw [hrem] at h
        dsimp only at h
        cases hrest : findAndRemoveInChildren cs x with
        | none => simp [hrest] at h
        | some p =>
          rcases p with ⟨rest', pos'⟩
          rw [hrest, Option.map_some] at h
          rcases Prod.mk.inj (Option.some.inj h) with ⟨hcs', hpos⟩
          subst hcs' hpos
          obtain ⟨h1, h2, hins⟩ :=
            ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)) hrest
          have hc_pos := c.one_le_slotCount
          refine ⟨by omega, ?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons]
            omega
          · rw [insertInChildren_cons_of_gt (by omega), Nat.add_sub_cancel, hins]

/-- Whenever `t.findAndRemoveLeaf x = some (t', pos)`, the returned contour position `pos` lies
in `1 ≤ pos ≤ t'.slotCount` and reinserting `x` at slot `pos` into `t'` recovers `t`. -/
theorem insertAtSlot_of_findAndRemoveLeaf {t t' : OrderedTree α} {x : α} {pos : ℕ}
    (h : t.findAndRemoveLeaf x = some (t', pos)) :
    1 ≤ pos ∧ pos ≤ t'.slotCount ∧ t'.insertAtSlot pos x = t := by
  induction t generalizing t' pos with
  | node r cs ih =>
    rw [findAndRemoveLeaf_node] at h
    cases hcs : findAndRemoveInChildren cs x with
    | none => simp [hcs] at h
    | some p =>
      rcases p with ⟨cs', pos'⟩
      rw [hcs, Option.map_some] at h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨ht', hpos⟩
      subst ht' hpos
      obtain ⟨h1, h2, hins⟩ := insertInChildren_of_findAndRemoveInChildren cs x ih hcs
      refine ⟨h1, ?_, ?_⟩
      · simpa [slotCount_node] using h2
      · rw [insertAtSlot_node, hins]

/-- Removing a leaf via `findAndRemoveLeaf` decreases `nodeCount` by `1`. -/
theorem nodeCount_of_findAndRemoveLeaf {t t' : OrderedTree α} {x : α} {pos : ℕ}
    (h : t.findAndRemoveLeaf x = some (t', pos)) :
    t.nodeCount = t'.nodeCount + 1 := by
  obtain ⟨_, _, ht⟩ := insertAtSlot_of_findAndRemoveLeaf h
  rw [← ht, nodeCount_insertAtSlot]

/-- Removing a leaf via `findAndRemoveLeaf` decreases `slotCount` by `2`. -/
theorem slotCount_of_findAndRemoveLeaf {t t' : OrderedTree α} {x : α} {pos : ℕ}
    (h : t.findAndRemoveLeaf x = some (t', pos)) :
    t.slotCount = t'.slotCount + 2 := by
  obtain ⟨_, _, ht⟩ := insertAtSlot_of_findAndRemoveLeaf h
  rw [← ht, slotCount_insertAtSlot]

/-- Removing a non-root leaf preserves the root label. -/
theorem label_of_findAndRemoveLeaf {t t' : OrderedTree α} {x : α} {pos : ℕ}
    (h : t.findAndRemoveLeaf x = some (t', pos)) :
    t'.label = t.label := by
  obtain ⟨_, _, ht⟩ := insertAtSlot_of_findAndRemoveLeaf h
  rw [← ht, label_insertAtSlot]

/-- Removing a leaf labelled `x` removes one occurrence of `x` from `preOrderLabels` up to
permutation. -/
theorem preOrderLabels_perm_of_findAndRemoveLeaf {t t' : OrderedTree α} {x : α} {pos : ℕ}
    (h : t.findAndRemoveLeaf x = some (t', pos)) :
    t.preOrderLabels.Perm (x :: t'.preOrderLabels) := by
  obtain ⟨_, _, ht⟩ := insertAtSlot_of_findAndRemoveLeaf h
  rw [← ht]
  exact t'.preOrderLabels_insertAtSlot_perm pos x

/-- If `t.findAndRemoveLeaf x` succeeds, then `x` occurs in `t.preOrderLabels`. -/
theorem mem_preOrderLabels_of_findAndRemoveLeaf {t t' : OrderedTree α} {x : α} {pos : ℕ}
    (h : t.findAndRemoveLeaf x = some (t', pos)) :
    x ∈ t.preOrderLabels :=
  (preOrderLabels_perm_of_findAndRemoveLeaf h).mem_iff.mpr List.mem_cons_self

/-- If `x` does not occur anywhere in `t.preOrderLabels`, then `t.findAndRemoveLeaf x = none`. -/
theorem findAndRemoveLeaf_eq_none_of_notMem_preOrderLabels {t : OrderedTree α} {x : α}
    (hx : x ∉ t.preOrderLabels) : t.findAndRemoveLeaf x = none := by
  cases h : t.findAndRemoveLeaf x with
  | none => rfl
  | some p => exact absurd (mem_preOrderLabels_of_findAndRemoveLeaf h) hx

/-- Removing a leaf from a tree with duplicate-free labels yields a tree with duplicate-free
labels not containing `x`. -/
theorem nodup_preOrderLabels_of_findAndRemoveLeaf {t t' : OrderedTree α} {x : α} {pos : ℕ}
    (h : t.findAndRemoveLeaf x = some (t', pos)) (hnodup : t.preOrderLabels.Nodup) :
    x ∉ t'.preOrderLabels ∧ t'.preOrderLabels.Nodup :=
  List.nodup_cons.mp ((preOrderLabels_perm_of_findAndRemoveLeaf h).nodup_iff.mp hnodup)

private theorem findAndRemoveInChildren_insertInChildren (cs : List (OrderedTree α)) (x : α)
    (ih : ∀ c ∈ cs, ∀ pos, 1 ≤ pos → pos ≤ c.slotCount → x ∉ c.preOrderLabels →
      (c.insertAtSlot pos x).findAndRemoveLeaf x = some (c, pos))
    (hnot : ∀ c ∈ cs, x ∉ c.preOrderLabels) (pos : ℕ) (h1 : 1 ≤ pos)
    (h2 : pos ≤ 1 + (cs.map fun c ↦ c.slotCount + 1).sum) :
    findAndRemoveInChildren (insertInChildren cs pos x) x = some (cs, pos) := by
  induction cs generalizing pos with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h2
    have hp : pos = 1 := by omega
    subst hp
    rw [insertInChildren_nil, findAndRemoveInChildren_cons_of_leaf]
  | cons c cs ihcs =>
    by_cases hp₁ : pos ≤ 1
    · have hp : pos = 1 := by omega
      subst hp
      rw [insertInChildren_cons_of_le_one (Nat.le_refl 1), findAndRemoveInChildren_cons_of_leaf]
    · by_cases hp₂ : pos ≤ c.slotCount + 1
      · rw [insertInChildren_cons_of_lt_le (by omega) hp₂,
          findAndRemoveInChildren_cons_of_ne _ (c.insertAtSlot_ne_leaf (pos - 1) x x),
          ih c List.mem_cons_self (pos - 1) (by omega) (by omega) (hnot c List.mem_cons_self)]
        dsimp only
        rw [Nat.sub_add_cancel (by omega)]
      · rw [insertInChildren_cons_of_gt (by omega)]
        have hxc : x ∉ c.preOrderLabels := hnot c List.mem_cons_self
        have hne : c ≠ node x [] := by
          intro heq
          apply hxc
          rw [heq]
          simp
        have hnone : c.findAndRemoveLeaf x = none :=
          findAndRemoveLeaf_eq_none_of_notMem_preOrderLabels hxc
        simp only [List.map_cons, List.sum_cons] at h2
        have hrest := ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))
          (fun d hd ↦ hnot d (List.mem_cons_of_mem c hd)) (pos - (c.slotCount + 1))
          (by omega) (by omega)
        rw [findAndRemoveInChildren_cons_of_ne _ hne, hnone]
        dsimp only
        rw [hrest, Option.map_some, Nat.sub_add_cancel (by omega)]

/-- Round-trip left inverse: if `1 ≤ pos ≤ t.slotCount` and `x ∉ t.preOrderLabels`, then
locating and removing leaf `x` from `t.insertAtSlot pos x` recovers `(t, pos)`. -/
theorem findAndRemoveLeaf_insertAtSlot {t : OrderedTree α} {pos : ℕ} {x : α}
    (h1 : 1 ≤ pos) (h2 : pos ≤ t.slotCount) (hx : x ∉ t.preOrderLabels) :
    (t.insertAtSlot pos x).findAndRemoveLeaf x = some (t, pos) := by
  induction t generalizing pos with
  | node r cs ih =>
    rw [insertAtSlot_node, findAndRemoveLeaf_node]
    rw [slotCount_node] at h2
    have hnot : ∀ c ∈ cs, x ∉ c.preOrderLabels := fun c hc hmem ↦
      hx (mem_preOrderLabels_node_iff.mpr (Or.inr ⟨c, hc, hmem⟩))
    rw [findAndRemoveInChildren_insertInChildren cs x ih hnot pos h1 h2]
    rfl

end LeafRemoval

section ContourInjectivity

variable {α : Type*}

/-- If inserting a fresh label `x` into valid slots of `t₁` and `t₂` yields the same tree, then
both the base trees and the insertion slots agree. -/
theorem eq_of_insertAtSlot_eq {t₁ t₂ : OrderedTree α} {p₁ p₂ : ℕ} {x : α}
    (h₁1 : 1 ≤ p₁) (h₁2 : p₁ ≤ t₁.slotCount) (hx₁ : x ∉ t₁.preOrderLabels)
    (h₂1 : 1 ≤ p₂) (h₂2 : p₂ ≤ t₂.slotCount) (hx₂ : x ∉ t₂.preOrderLabels)
    (heq : t₁.insertAtSlot p₁ x = t₂.insertAtSlot p₂ x) :
    t₁ = t₂ ∧ p₁ = p₂ := by
  classical
  have h₁ := findAndRemoveLeaf_insertAtSlot h₁1 h₁2 hx₁
  have h₂ := findAndRemoveLeaf_insertAtSlot h₂1 h₂2 hx₂
  rw [heq, h₂] at h₁
  rcases Prod.mk.inj (Option.some.inj h₁) with ⟨ht, hp⟩
  exact ⟨ht.symm, hp.symm⟩

/-- Contour insertion of a fresh label `x` is injective on valid slots `1, ..., t.slotCount`. -/
theorem insertAtSlot_injOn {t : OrderedTree α} {x : α} (hx : x ∉ t.preOrderLabels)
    {p₁ p₂ : ℕ} (h₁1 : 1 ≤ p₁) (h₁2 : p₁ ≤ t.slotCount)
    (h₂1 : 1 ≤ p₂) (h₂2 : p₂ ≤ t.slotCount)
    (heq : t.insertAtSlot p₁ x = t.insertAtSlot p₂ x) : p₁ = p₂ :=
  (eq_of_insertAtSlot_eq h₁1 h₁2 hx h₂1 h₂2 hx heq).2

end ContourInjectivity

/-! ### 4. Heap Ordering -/

section HeapOrder

variable {α : Type*}

/-- Heap-ordering predicate on `OrderedTree α`: every parent label is strictly less than each of
its direct children's labels, recursively throughout all subtrees. -/
def IsHeapOrdered [LT α] : OrderedTree α → Prop
  | .node r cs => ∀ c ∈ cs, r < c.label ∧ c.IsHeapOrdered

@[simp, grind =]
theorem isHeapOrdered_node_iff [LT α] (r : α) (cs : List (OrderedTree α)) :
    (node r cs).IsHeapOrdered ↔ ∀ c ∈ cs, r < c.label ∧ c.IsHeapOrdered := by
  rw [IsHeapOrdered]

/-- Every single-vertex leaf tree `.node r []` is vacuously heap-ordered. -/
theorem isHeapOrdered_leaf [LT α] (r : α) : (node r []).IsHeapOrdered := by
  simp

/-- Intrinsic characterization of `t.IsHeapOrdered` in terms of `t.label` and `t.children`. -/
theorem isHeapOrdered_iff [LT α] (t : OrderedTree α) :
    t.IsHeapOrdered ↔ ∀ c ∈ t.children, t.label < c.label ∧ c.IsHeapOrdered := by
  cases t
  simp

/-- In a heap-ordered tree, the root label is strictly less than every direct child's label. -/
theorem IsHeapOrdered.lt_label_of_mem_children [LT α] {t c : OrderedTree α}
    (ht : t.IsHeapOrdered) (hc : c ∈ t.children) : t.label < c.label :=
  ((isHeapOrdered_iff t).mp ht c hc).1

/-- Every direct child subtree of a heap-ordered tree is itself heap-ordered. -/
theorem IsHeapOrdered.of_mem_children [LT α] {t c : OrderedTree α}
    (ht : t.IsHeapOrdered) (hc : c ∈ t.children) : c.IsHeapOrdered :=
  ((isHeapOrdered_iff t).mp ht c hc).2

/-- Non-mutual boolean check verifying `r < c.label` for every direct child `c` in `cs`. -/
def allChildrenGt [LT α] [DecidableRel (· < · : α → α → Prop)] (r : α) :
    List (OrderedTree α) → Bool
  | [] => true
  | c :: cs => decide (r < c.label) && allChildrenGt r cs

private theorem allChildrenGt_eq_true_iff [LT α] [DecidableRel (· < · : α → α → Prop)]
    (r : α) (cs : List (OrderedTree α)) :
    allChildrenGt r cs = true ↔ ∀ c ∈ cs, r < c.label := by
  induction cs with
  | nil => simp [allChildrenGt]
  | cons c cs ih =>
    simp only [allChildrenGt, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hlt, hcs⟩ d hd
      rcases List.mem_cons.mp hd with rfl | hds
      · exact hlt
      · exact hcs d hds
    · intro h
      exact ⟨h c List.mem_cons_self, fun d hd ↦ h d (List.mem_cons_of_mem c hd)⟩

mutual
  /-- Computable boolean decision check for `OrderedTree.IsHeapOrdered`. -/
  def isHeapOrderedBool [LT α] [DecidableRel (· < · : α → α → Prop)] :
      OrderedTree α → Bool
    | .node r cs => allChildrenGt r cs && isHeapOrderedListBool cs

  /-- Auxiliary boolean check verifying `IsHeapOrdered` for every tree in `cs`. -/
  def isHeapOrderedListBool [LT α] [DecidableRel (· < · : α → α → Prop)] :
      List (OrderedTree α) → Bool
    | [] => true
    | c :: cs => isHeapOrderedBool c && isHeapOrderedListBool cs
end

/-- `isHeapOrderedBool` agrees with `IsHeapOrdered`. -/
theorem isHeapOrderedBool_eq_true_iff [LT α] [DecidableRel (· < · : α → α → Prop)]
    (t : OrderedTree α) : t.isHeapOrderedBool = true ↔ t.IsHeapOrdered := by
  induction t with
  | node r cs ih =>
    rw [isHeapOrderedBool, Bool.and_eq_true, allChildrenGt_eq_true_iff, isHeapOrdered_node_iff]
    have hlist : isHeapOrderedListBool cs = true ↔ ∀ c ∈ cs, c.IsHeapOrdered := by
      induction cs with
      | nil => simp [isHeapOrderedListBool]
      | cons c cs ihcs =>
        simp only [isHeapOrderedListBool, Bool.and_eq_true, ih c List.mem_cons_self,
          ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]
        constructor
        · rintro ⟨hc, hcs⟩ d hd
          rcases List.mem_cons.mp hd with rfl | hds
          · exact hc
          · exact hcs d hds
        · intro h
          exact ⟨h c List.mem_cons_self, fun d hd ↦ h d (List.mem_cons_of_mem c hd)⟩
    rw [hlist]
    exact ⟨fun ⟨h1, h2⟩ c hc ↦ ⟨h1 c hc, h2 c hc⟩,
      fun h ↦ ⟨fun c hc ↦ (h c hc).1, fun c hc ↦ (h c hc).2⟩⟩

/-- Decidability of `OrderedTree.IsHeapOrdered` whenever `<` on `α` is decidable. -/
instance instDecidableIsHeapOrdered [LT α] [DecidableRel (· < · : α → α → Prop)]
    (t : OrderedTree α) : Decidable t.IsHeapOrdered :=
  decidable_of_iff (t.isHeapOrderedBool = true) (isHeapOrderedBool_eq_true_iff t)

private theorem isHeapOrdered_insertInChildren [LT α] {r x : α} (hrx : r < x)
    (cs : List (OrderedTree α))
    (ih : ∀ c ∈ cs, ∀ pos, c.IsHeapOrdered → (∀ y ∈ c.preOrderLabels, y < x) →
      (c.insertAtSlot pos x).IsHeapOrdered)
    (hcs : ∀ c ∈ cs, r < c.label ∧ c.IsHeapOrdered)
    (hcx : ∀ c ∈ cs, ∀ y ∈ c.preOrderLabels, y < x) (pos : ℕ) :
    ∀ d ∈ insertInChildren cs pos x, r < d.label ∧ d.IsHeapOrdered := by
  induction cs generalizing pos with
  | nil =>
    intro d hd
    simp only [insertInChildren_nil, List.mem_singleton] at hd
    subst hd
    exact ⟨hrx, isHeapOrdered_leaf x⟩
  | cons c cs ihcs =>
    by_cases hp₁ : pos ≤ 1
    · rw [insertInChildren_cons_of_le_one hp₁]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hdc
      · exact ⟨hrx, isHeapOrdered_leaf x⟩
      · exact hcs d hdc
    · by_cases hp₂ : pos ≤ c.slotCount + 1
      · rw [insertInChildren_cons_of_lt_le (by omega) hp₂]
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hds
        · refine ⟨?_, ih c List.mem_cons_self (pos - 1) (hcs c List.mem_cons_self).2
            (hcx c List.mem_cons_self)⟩
          rw [label_insertAtSlot]
          exact (hcs c List.mem_cons_self).1
        · exact hcs d (List.mem_cons_of_mem c hds)
      · rw [insertInChildren_cons_of_gt (by omega)]
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hds
        · exact hcs d List.mem_cons_self
        · exact ihcs (fun e he ↦ ih e (List.mem_cons_of_mem c he))
            (fun e he ↦ hcs e (List.mem_cons_of_mem c he))
            (fun e he ↦ hcx e (List.mem_cons_of_mem c he)) _ d hds

/-- Inserting a new leaf labelled `x` strictly greater than every existing label of a heap-ordered
tree `t` preserves `IsHeapOrdered`. -/
theorem isHeapOrdered_insertAtSlot [LT α] {t : OrderedTree α} {pos : ℕ} {x : α}
    (ht : t.IsHeapOrdered) (hx : ∀ y ∈ t.preOrderLabels, y < x) :
    (t.insertAtSlot pos x).IsHeapOrdered := by
  induction t generalizing pos with
  | node r cs ih =>
    rw [insertAtSlot_node, isHeapOrdered_node_iff]
    rw [isHeapOrdered_node_iff] at ht
    have hrx : r < x := hx r (mem_preOrderLabels_node_iff.mpr (Or.inl rfl))
    have hcx : ∀ c ∈ cs, ∀ y ∈ c.preOrderLabels, y < x := fun c hc y hy ↦
      hx y (mem_preOrderLabels_node_iff.mpr (Or.inr ⟨c, hc, hy⟩))
    exact isHeapOrdered_insertInChildren hrx cs ih ht hcx pos

private theorem isHeapOrdered_findAndRemoveInChildren [LT α] [DecidableEq α] {r x : α}
    (cs : List (OrderedTree α))
    (ih : ∀ c ∈ cs, ∀ c' pos', c.IsHeapOrdered → c.findAndRemoveLeaf x = some (c', pos') →
      c'.IsHeapOrdered)
    (hcs : ∀ c ∈ cs, r < c.label ∧ c.IsHeapOrdered)
    {cs' : List (OrderedTree α)} {pos : ℕ}
    (hrem : findAndRemoveInChildren cs x = some (cs', pos)) :
    ∀ d ∈ cs', r < d.label ∧ d.IsHeapOrdered := by
  induction cs generalizing cs' pos with
  | nil => simp at hrem
  | cons c cs ihcs =>
    rw [findAndRemoveInChildren_cons] at hrem
    split_ifs at hrem with hc
    · rcases Prod.mk.inj (Option.some.inj hrem) with ⟨hcs', _⟩
      subst hcs'
      exact fun d hd ↦ hcs d (List.mem_cons_of_mem c hd)
    · cases hsub : c.findAndRemoveLeaf x with
      | some p =>
        rcases p with ⟨c', pos'⟩
        rw [hsub] at hrem
        rcases Prod.mk.inj (Option.some.inj hrem) with ⟨hcs', _⟩
        subst hcs'
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hds
        · refine ⟨?_, ih c List.mem_cons_self d pos' (hcs c List.mem_cons_self).2 hsub⟩
          rw [label_of_findAndRemoveLeaf hsub]
          exact (hcs c List.mem_cons_self).1
        · exact hcs d (List.mem_cons_of_mem c hds)
      | none =>
        rw [hsub] at hrem
        dsimp only at hrem
        cases hrest : findAndRemoveInChildren cs x with
        | none => simp [hrest] at hrem
        | some p =>
          rcases p with ⟨rest', pos'⟩
          rw [hrest, Option.map_some] at hrem
          rcases Prod.mk.inj (Option.some.inj hrem) with ⟨hcs', _⟩
          subst hcs'
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hds
          · exact hcs d List.mem_cons_self
          · exact ihcs (fun e he ↦ ih e (List.mem_cons_of_mem c he))
              (fun e he ↦ hcs e (List.mem_cons_of_mem c he)) hrest d hds

/-- Removing any leaf via `findAndRemoveLeaf` from a heap-ordered tree preserves
`IsHeapOrdered`. -/
theorem isHeapOrdered_of_findAndRemoveLeaf [LT α] [DecidableEq α] {t t' : OrderedTree α}
    {x : α} {pos : ℕ} (ht : t.IsHeapOrdered) (hrem : t.findAndRemoveLeaf x = some (t', pos)) :
    t'.IsHeapOrdered := by
  induction t generalizing t' pos with
  | node r cs ih =>
    rw [findAndRemoveLeaf_node] at hrem
    rw [isHeapOrdered_node_iff] at ht
    cases hcs : findAndRemoveInChildren cs x with
    | none => simp [hcs] at hrem
    | some p =>
      rcases p with ⟨cs', pos'⟩
      rw [hcs, Option.map_some] at hrem
      rcases Prod.mk.inj (Option.some.inj hrem) with ⟨ht', _⟩
      subst ht'
      rw [isHeapOrdered_node_iff]
      exact isHeapOrdered_findAndRemoveInChildren cs ih ht hcs

section Preorder

variable [Preorder α]

/-- Root-minimality: in a heap-ordered tree over a preorder, the root label `t.label` is less
than or equal to every label occurring in `t.preOrderLabels`. -/
theorem label_le_of_isHeapOrdered {t : OrderedTree α} (ht : t.IsHeapOrdered) :
    ∀ y ∈ t.preOrderLabels, t.label ≤ y := by
  induction t with
  | node r cs ih =>
    rw [isHeapOrdered_node_iff] at ht
    intro y hy
    rcases mem_preOrderLabels_node_iff.mp hy with rfl | ⟨c, hc, hyc⟩
    · exact le_rfl
    · obtain ⟨hr, hch⟩ := ht c hc
      exact le_of_lt (lt_of_lt_of_le hr (ih c hc hch y hyc))

/-- Strict root-minimality on child subtrees: in a heap-ordered tree over a preorder, `t.label`
is strictly less than every label occurring in any direct child subtree `c ∈ t.children`. -/
theorem label_lt_of_isHeapOrdered_mem_child {t c : OrderedTree α} (ht : t.IsHeapOrdered)
    (hc : c ∈ t.children) : ∀ y ∈ c.preOrderLabels, t.label < y := by
  intro y hy
  exact lt_of_lt_of_le (ht.lt_label_of_mem_children hc)
    (label_le_of_isHeapOrdered (ht.of_mem_children hc) y hy)

private theorem isSome_findAndRemoveInChildren_of_isHeapOrdered [DecidableEq α] {x : α}
    (cs : List (OrderedTree α))
    (ih : ∀ c ∈ cs, c.IsHeapOrdered → x ∈ c.preOrderLabels → x ≠ c.label →
      (∀ y ∈ c.preOrderLabels, y ≤ x) → (c.findAndRemoveLeaf x).isSome)
    (hcs : ∀ c ∈ cs, c.IsHeapOrdered)
    (hx_mem : ∃ c ∈ cs, x ∈ c.preOrderLabels)
    (hx_max : ∀ c ∈ cs, ∀ y ∈ c.preOrderLabels, y ≤ x) :
    (findAndRemoveInChildren cs x).isSome := by
  induction cs with
  | nil =>
    rcases hx_mem with ⟨_, hc, _⟩
    exact nomatch hc
  | cons c cs ihcs =>
    by_cases hleaf : c = node x []
    · subst hleaf
      simp [findAndRemoveInChildren_cons_of_leaf]
    · rw [findAndRemoveInChildren_cons_of_ne cs hleaf]
      by_cases hxc : x ∈ c.preOrderLabels
      · have hxne : x ≠ c.label := by
          intro hxeq
          cases c with
          | node l sub =>
            cases sub with
            | nil =>
              rw [label_node] at hxeq
              subst hxeq
              exact hleaf rfl
            | cons d ds =>
              rw [label_node] at hxeq
              have hlt : x < d.label := by
                rw [hxeq]
                exact ((hcs (node l (d :: ds)) List.mem_cons_self).lt_label_of_mem_children
                  (by simp))
              have hle : d.label ≤ x := hx_max (node l (d :: ds)) List.mem_cons_self d.label
                (mem_preOrderLabels_of_mem_children (by simp) d.label_mem_preOrderLabels)
              exact lt_irrefl x (lt_of_lt_of_le hlt hle)
        obtain ⟨⟨c', pos'⟩, hrem⟩ := Option.isSome_iff_exists.mp
          (ih c List.mem_cons_self (hcs c List.mem_cons_self) hxc hxne
            (hx_max c List.mem_cons_self))
        simp [hrem]
      · have hnone : c.findAndRemoveLeaf x = none :=
          findAndRemoveLeaf_eq_none_of_notMem_preOrderLabels hxc
        have hx_rest : ∃ d ∈ cs, x ∈ d.preOrderLabels := by
          rcases hx_mem with ⟨d, hd, hxd⟩
          rcases List.mem_cons.mp hd with rfl | hds
          · exact absurd hxd hxc
          · exact ⟨d, hds, hxd⟩
        obtain ⟨⟨rest', pos'⟩, hrem⟩ := Option.isSome_iff_exists.mp
          (ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))
            (fun d hd ↦ hcs d (List.mem_cons_of_mem c hd)) hx_rest
            (fun d hd ↦ hx_max d (List.mem_cons_of_mem c hd)))
        simp [hnone, hrem]

private theorem isSome_findAndRemoveLeaf_of_isHeapOrdered [DecidableEq α] {t : OrderedTree α}
    {x : α} (ht : t.IsHeapOrdered) (hx_mem : x ∈ t.preOrderLabels) (hx_ne : x ≠ t.label)
    (hx_max : ∀ y ∈ t.preOrderLabels, y ≤ x) :
    (t.findAndRemoveLeaf x).isSome := by
  induction t with
  | node r cs ih =>
    rw [findAndRemoveLeaf_node]
    rw [isHeapOrdered_node_iff] at ht
    rw [label_node] at hx_ne
    have hx_cs : ∃ c ∈ cs, x ∈ c.preOrderLabels :=
      (mem_preOrderLabels_node_iff.mp hx_mem).resolve_left hx_ne
    have hcs_heap : ∀ c ∈ cs, c.IsHeapOrdered := fun c hc ↦ (ht c hc).2
    have hcs_max : ∀ c ∈ cs, ∀ y ∈ c.preOrderLabels, y ≤ x := fun c hc y hy ↦
      hx_max y (mem_preOrderLabels_node_iff.mpr (Or.inr ⟨c, hc, hy⟩))
    have hsub := isSome_findAndRemoveInChildren_of_isHeapOrdered cs ih hcs_heap hx_cs hcs_max
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsub
    simp [hp]

/-- Maximal non-root leaf extraction in a heap-ordered tree over a preorder: any maximal label
`x ≠ t.label` occurring in `t` sits at a leaf located by `findAndRemoveLeaf`, yielding a tree `t'`
and valid contour slot `pos` such that `t'.insertAtSlot pos x = t`. -/
theorem exists_findAndRemoveLeaf_of_isHeapOrdered [DecidableEq α] {t : OrderedTree α} {x : α}
    (ht : t.IsHeapOrdered) (hx_mem : x ∈ t.preOrderLabels) (hx_ne : x ≠ t.label)
    (hx_max : ∀ y ∈ t.preOrderLabels, y ≤ x) :
    ∃ t' pos, t.findAndRemoveLeaf x = some (t', pos) ∧
      1 ≤ pos ∧ pos ≤ t'.slotCount ∧ t'.insertAtSlot pos x = t := by
  obtain ⟨⟨t', pos⟩, hrem⟩ :=
    Option.isSome_iff_exists.mp (isSome_findAndRemoveLeaf_of_isHeapOrdered ht hx_mem hx_ne hx_max)
  obtain ⟨h1, h2, hins⟩ := insertAtSlot_of_findAndRemoveLeaf hrem
  exact ⟨t', pos, hrem, h1, h2, hins⟩

/-- Variant of `exists_findAndRemoveLeaf_of_isHeapOrdered` under `t.preOrderLabels.Nodup`,
additionally recording `x ∉ t'.preOrderLabels` and `t'.preOrderLabels.Nodup`. -/
theorem exists_findAndRemoveLeaf_of_isHeapOrdered_nodup [DecidableEq α] {t : OrderedTree α}
    {x : α} (ht : t.IsHeapOrdered) (hnodup : t.preOrderLabels.Nodup)
    (hx_mem : x ∈ t.preOrderLabels) (hx_ne : x ≠ t.label)
    (hx_max : ∀ y ∈ t.preOrderLabels, y ≤ x) :
    ∃ t' pos, t.findAndRemoveLeaf x = some (t', pos) ∧
      1 ≤ pos ∧ pos ≤ t'.slotCount ∧ t'.insertAtSlot pos x = t ∧
      x ∉ t'.preOrderLabels ∧ t'.preOrderLabels.Nodup := by
  obtain ⟨t', pos, hrem, h1, h2, hins⟩ :=
    exists_findAndRemoveLeaf_of_isHeapOrdered ht hx_mem hx_ne hx_max
  obtain ⟨hx_notMem, hnodup'⟩ := nodup_preOrderLabels_of_findAndRemoveLeaf hrem hnodup
  exact ⟨t', pos, hrem, h1, h2, hins, hx_notMem, hnodup'⟩

end Preorder

/-! ### 5. Non-Vacuity and Separation Witnesses -/

/-- Positive witness on `[Nontrivial]` `OrderedTree ℕ`: the 5-vertex tree
`.node 1 [.node 3 [.node 4 []], .node 2 [.node 5 []]]` is heap-ordered. -/
theorem exists_isHeapOrdered : ∃ t : OrderedTree ℕ, t.IsHeapOrdered :=
  ⟨.node 1 [.node 3 [.node 4 []], .node 2 [.node 5 []]], by decide⟩

/-- Negative witness on `[Nontrivial]` `OrderedTree ℕ`: `.node 2 [.node 1 []]` violates heap
ordering because child label `1` is not strictly greater than root label `2`. -/
theorem exists_not_isHeapOrdered : ∃ t : OrderedTree ℕ, ¬ t.IsHeapOrdered :=
  ⟨.node 2 [.node 1 []], by decide⟩

end HeapOrder

end OrderedTree

end
