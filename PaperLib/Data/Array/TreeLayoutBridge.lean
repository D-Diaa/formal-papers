module

public import PaperLib.Data.Tree.KDTree
public import PaperLib.Data.Tree.SignedTernaryTree
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial $k$-$d$ Tree and Signed Ternary Tree Count-Layout Bridge

Combinatorial count identities, `BinaryTree` structural bridges, Knuth left-child right-sibling
(LCRS) encodings, and $d$-ary Eytzinger flat-array layouts connecting `Data.SpatialKDTree` and
`SignedTernaryTree.TernaryTree` under standard Lean axioms.

## Main Results
- **Ternary counts**: `ternaryTree_leafEqTwoNodeAddOne_simp`, `ternaryTree_threeMulLeafCount_eq`,
  `ternaryTree_leafCount_eq_card_leafNode`, `ternaryTree_nodeCount_eq_card_node`,
  `ternaryTree_leafCount_pos`, `ternaryTree_leafCount_odd`.
- **Spatial $k$-$d$ tree counts & balance**: `kdSplitCount`, `kdLeafCount`, `kdNodeCount`,
  `IsLeafBounded`, `BinaryTree` transport, and `spatialKDTree_heightBalance_indexCard`.
- **Knuth LCRS bijection**: `ternaryToBinaryLeftChild`, `IsTernaryLCRS`, `binaryToTernary?`,
  `ternaryLCRSEquiv`, and `ternaryToBinaryLeftChild_sizePreserving`.
- **$d$-ary Eytzinger layout**: `eytzingerEquiv`, `eytzingerPathEquiv`,
  `kdTree_heapArrayIndex_parentChild_simp`, `kdTreeHeapSubtree`, and `ternaryNodeHeapIndex`.
- **Non-vacuity**: verified via a private joint non-vacuity witness.

## Source correspondence

In the companion TeX fragment (`TreeLayoutBridge.tex`, `\label{sec:skdt_bridge}`):
- `\label{thm:skdt_ternary_leaf}`: ternary leaf/order/node count identities.
- `\label{def:skdt_kd_counts}`, `\label{thm:skdt_kd_binary}`, `\label{thm:skdt_kd_balance}`:
  spatial $k$-$d$ tree counts, `IsLeafBounded`, `BinaryTree` transport, and height balance.
- `\label{def:skdt_lcrs}`, `\label{thm:skdt_lcrs_equiv}`: Knuth LCRS bijection and size
  preservation.
- `\label{def:skdt_eytzinger}`, `\label{thm:skdt_eytzinger_equiv}`,
  `\label{thm:skdt_tree_eytzinger}`: $d$-ary Eytzinger flat-array bijections and tree navigation.
- `\label{rem:skdt_nonvacuous}`: joint non-vacuity remark.
-/

universe u

public section

namespace PaperLib.Data.TreeAutSiloInterop

/-! ## Section 1: Signed Ternary Tree Counting Identities -/

/-- A full ternary tree of order `T.order` has `2 * T.order + 1` leaves. -/
theorem ternaryTree_leafEqTwoNodeAddOne_simp (T : SignedTernaryTree.TernaryTree) :
    T.leafCount = 2 * T.order + 1 :=
  T.leafCount_eq

/-- Linear relation between the leaf count and total node count of a full ternary tree:
`3 * T.leafCount = 2 * T.nodeCount + 1`. -/
theorem ternaryTree_threeMulLeafCount_eq (T : SignedTernaryTree.TernaryTree) :
    3 * T.leafCount = 2 * T.nodeCount + 1 := by
  have hl := T.leafCount_eq; have hn := T.nodeCount_eq; linarith

/-- The structural leaf count `T.leafCount` equals the cardinality of `LeafNode T`. -/
theorem ternaryTree_leafCount_eq_card_leafNode (T : SignedTernaryTree.TernaryTree) :
    T.leafCount = Fintype.card (SignedTernaryTree.LeafNode T) := by
  rw [T.leafCount_eq, SignedTernaryTree.card_leafNode]

/-- The structural total node count `T.nodeCount` equals the cardinality of `Node T`. -/
theorem ternaryTree_nodeCount_eq_card_node (T : SignedTernaryTree.TernaryTree) :
    T.nodeCount = Fintype.card (SignedTernaryTree.Node T) := by
  rw [T.nodeCount_eq, SignedTernaryTree.card_node]

/-- Every full ternary tree has at least one leaf. -/
theorem ternaryTree_leafCount_pos (T : SignedTernaryTree.TernaryTree) : 0 < T.leafCount := by
  rw [T.leafCount_eq]; positivity

/-- The leaf count of a full ternary tree is always odd. -/
theorem ternaryTree_leafCount_odd (T : SignedTernaryTree.TernaryTree) : Odd T.leafCount := by
  rw [T.leafCount_eq]; exact ⟨T.order, rfl⟩

/-! ## Section 2: Spatial $k$-$d$ Tree Structural Counts and Height Balance -/

/-- Number of internal split nodes in a spatial $k$-$d$ tree. -/
def kdSplitCount {m : ℕ} {α : Type u} : Data.SpatialKDTree m α → ℕ
  | .leaf _ => 0
  | .split _ _ left right => 1 + kdSplitCount left + kdSplitCount right

/-- Definitional unfolding of `kdSplitCount`. -/
theorem kdSplitCount_def {m : ℕ} {α : Type u} (t : Data.SpatialKDTree m α) :
    kdSplitCount t = match t with
      | .leaf _ => 0
      | .split _ _ left right => 1 + kdSplitCount left + kdSplitCount right := by
  cases t <;> rfl

/-- A leaf has zero split nodes. -/
@[simp] theorem kdSplitCount_leaf {m : ℕ} {α : Type u} (idxs : List α) :
    kdSplitCount (Data.SpatialKDTree.leaf (m := m) idxs) = 0 := by rw [kdSplitCount_def]

/-- Split count of a split node. -/
@[simp] theorem kdSplitCount_split {m : ℕ} {α : Type u}
    (axis : Fin m) (thresh : ℝ) (left right : Data.SpatialKDTree m α) :
    kdSplitCount (Data.SpatialKDTree.split axis thresh left right) =
      1 + kdSplitCount left + kdSplitCount right := by rw [kdSplitCount_def]

/-- Number of leaves in a spatial $k$-$d$ tree. -/
def kdLeafCount {m : ℕ} {α : Type u} : Data.SpatialKDTree m α → ℕ
  | .leaf _ => 1
  | .split _ _ left right => kdLeafCount left + kdLeafCount right

/-- Definitional unfolding of `kdLeafCount`. -/
theorem kdLeafCount_def {m : ℕ} {α : Type u} (t : Data.SpatialKDTree m α) :
    kdLeafCount t = match t with
      | .leaf _ => 1
      | .split _ _ left right => kdLeafCount left + kdLeafCount right := by
  cases t <;> rfl

/-- A single leaf node contributes one leaf. -/
@[simp] theorem kdLeafCount_leaf {m : ℕ} {α : Type u} (idxs : List α) :
    kdLeafCount (Data.SpatialKDTree.leaf (m := m) idxs) = 1 := by rw [kdLeafCount_def]

/-- Leaf count of a split node is the sum of its child leaf counts. -/
@[simp] theorem kdLeafCount_split {m : ℕ} {α : Type u}
    (axis : Fin m) (thresh : ℝ) (left right : Data.SpatialKDTree m α) :
    kdLeafCount (Data.SpatialKDTree.split axis thresh left right) =
      kdLeafCount left + kdLeafCount right := by rw [kdLeafCount_def]

/-- Total number of nodes (splits and leaves) in a spatial $k$-$d$ tree. -/
def kdNodeCount {m : ℕ} {α : Type u} : Data.SpatialKDTree m α → ℕ
  | .leaf _ => 1
  | .split _ _ left right => 1 + kdNodeCount left + kdNodeCount right

/-- Definitional unfolding of `kdNodeCount`. -/
theorem kdNodeCount_def {m : ℕ} {α : Type u} (t : Data.SpatialKDTree m α) :
    kdNodeCount t = match t with
      | .leaf _ => 1
      | .split _ _ left right => 1 + kdNodeCount left + kdNodeCount right := by
  cases t <;> rfl

/-- A single leaf node has total node count `1`. -/
@[simp] theorem kdNodeCount_leaf {m : ℕ} {α : Type u} (idxs : List α) :
    kdNodeCount (Data.SpatialKDTree.leaf (m := m) idxs) = 1 := by rw [kdNodeCount_def]

/-- Total node count of a split node. -/
@[simp] theorem kdNodeCount_split {m : ℕ} {α : Type u}
    (axis : Fin m) (thresh : ℝ) (left right : Data.SpatialKDTree m α) :
    kdNodeCount (Data.SpatialKDTree.split axis thresh left right) =
      1 + kdNodeCount left + kdNodeCount right := by rw [kdNodeCount_def]

/-- Predicate asserting that every leaf in a spatial $k$-$d$ tree holds at most `B` indices. -/
def IsLeafBounded {m : ℕ} {α : Type u} (B : ℕ) : Data.SpatialKDTree m α → Prop
  | .leaf idxs => idxs.length ≤ B
  | .split _ _ left right => IsLeafBounded B left ∧ IsLeafBounded B right

/-- Definitional unfolding of `IsLeafBounded`. -/
theorem isLeafBounded_def {m : ℕ} {α : Type u} (B : ℕ) (t : Data.SpatialKDTree m α) :
    IsLeafBounded B t ↔ match t with
      | .leaf idxs => idxs.length ≤ B
      | .split _ _ left right => IsLeafBounded B left ∧ IsLeafBounded B right := by
  cases t <;> rfl

/-- Leaf case for `IsLeafBounded`. -/
@[simp] theorem isLeafBounded_leaf {m : ℕ} {α : Type u} (B : ℕ) (idxs : List α) :
    IsLeafBounded B (Data.SpatialKDTree.leaf (m := m) idxs) ↔ idxs.length ≤ B := by
  rw [isLeafBounded_def]

/-- Split case for `IsLeafBounded`. -/
@[simp] theorem isLeafBounded_split {m : ℕ} {α : Type u} (B : ℕ)
    (axis : Fin m) (thresh : ℝ) (left right : Data.SpatialKDTree m α) :
    IsLeafBounded B (Data.SpatialKDTree.split axis thresh left right) ↔
      IsLeafBounded B left ∧ IsLeafBounded B right := by rw [isLeafBounded_def]

/-- Monotonicity of `IsLeafBounded` in the leaf capacity bound `B`. -/
theorem IsLeafBounded.mono {m : ℕ} {α : Type u} {B₁ B₂ : ℕ}
    {t : Data.SpatialKDTree m α} (hB : B₁ ≤ B₂) (ht : IsLeafBounded B₁ t) :
    IsLeafBounded B₂ t := by
  induction t with
  | leaf idxs => exact le_trans ((isLeafBounded_leaf B₁ idxs).mp ht) hB
  | split _ _ _ _ ihl ihr => rw [isLeafBounded_split] at ht ⊢; exact ⟨ihl ht.1, ihr ht.2⟩

/-- Binary Euler–Catalan identity: `kdLeafCount t = kdSplitCount t + 1`. -/
theorem kdLeafCount_eq_splitCount_add_one {m : ℕ} {α : Type u}
    (t : Data.SpatialKDTree m α) : kdLeafCount t = kdSplitCount t + 1 := by
  induction t with
  | leaf _ => simp
  | split _ _ _ _ ihl ihr => simp only [kdLeafCount_split, kdSplitCount_split]; linarith

/-- Total node count of a spatial $k$-$d$ tree equals `2 * kdSplitCount t + 1`. -/
theorem kdNodeCount_eq_twoMulSplitCount_add_one {m : ℕ} {α : Type u}
    (t : Data.SpatialKDTree m α) : kdNodeCount t = 2 * kdSplitCount t + 1 := by
  induction t with
  | leaf _ => simp
  | split _ _ _ _ ihl ihr => simp only [kdNodeCount_split, kdSplitCount_split]; linarith

/-- Total node count equals `numNodes` of the `BinaryTree` embedding. -/
theorem kdNodeCount_eq_toBinaryTree_numNodes {m : ℕ} {α : Type u}
    (t : Data.SpatialKDTree m α) : kdNodeCount t = t.toBinaryTree.numNodes := by
  induction t with
  | leaf _ => simp [Data.SpatialKDTree.toBinaryTree_leaf]
  | split _ _ _ _ ihl ihr =>
    simp only [kdNodeCount_split, Data.SpatialKDTree.toBinaryTree_split, BinaryTree.numNodes]
    linarith

/-- The number of `nil` leaves of `t.toBinaryTree` equals twice the spatial $k$-$d$ leaf count. -/
theorem toBinaryTree_numLeaves_eq {m : ℕ} {α : Type u}
    (t : Data.SpatialKDTree m α) : t.toBinaryTree.numLeaves = 2 * kdLeafCount t := by
  rw [BinaryTree.numLeaves_eq_numNodes_succ, ← kdNodeCount_eq_toBinaryTree_numNodes,
    kdNodeCount_eq_twoMulSplitCount_add_one, kdLeafCount_eq_splitCount_add_one]
  ring

/-- Embedding a spatial $k$-$d$ tree into `BinaryTree` increases height by `1`. -/
theorem toBinaryTree_height_eq {m : ℕ} {α : Type u}
    (t : Data.SpatialKDTree m α) : t.toBinaryTree.height = t.height + 1 := by
  induction t with
  | leaf _ => simp [Data.SpatialKDTree.toBinaryTree_leaf, Data.SpatialKDTree.height_leaf]
  | split _ _ _ _ ihl ihr =>
    simp only [Data.SpatialKDTree.toBinaryTree_split, BinaryTree.height,
      Data.SpatialKDTree.height_split, ihl, ihr]
    omega

/-- A spatial $k$-$d$ tree of height `h` has at most `2 ^ h` leaves. -/
theorem kdLeafCount_le_two_pow_height {m : ℕ} {α : Type u}
    (t : Data.SpatialKDTree m α) : kdLeafCount t ≤ 2 ^ t.height := by
  induction t with
  | leaf _ => simp [Data.SpatialKDTree.height_leaf]
  | split _ _ left right ihl ihr =>
    simp only [kdLeafCount_split, Data.SpatialKDTree.height_split]
    have hl := Nat.pow_le_pow_right Nat.zero_lt_two (le_max_left left.height right.height)
    have hr := Nat.pow_le_pow_right Nat.zero_lt_two (le_max_right left.height right.height)
    calc
      kdLeafCount left + kdLeafCount right
          ≤ 2 ^ left.height + 2 ^ right.height := add_le_add ihl ihr
      _ ≤ 2 ^ max left.height right.height + 2 ^ max left.height right.height := add_le_add hl hr
      _ = 2 ^ (max left.height right.height + 1) := by ring

/-- A spatial $k$-$d$ tree of height `h` has strictly fewer than `2 ^ (h + 1)` total nodes. -/
theorem kdNodeCount_lt_two_pow_height_succ {m : ℕ} {α : Type u}
    (t : Data.SpatialKDTree m α) : kdNodeCount t < 2 ^ (t.height + 1) := by
  have h1 := kdNodeCount_eq_twoMulSplitCount_add_one t
  have h2 := kdLeafCount_eq_splitCount_add_one t
  have h3 := kdLeafCount_le_two_pow_height t
  have _hpow : 2 ^ (t.height + 1) = 2 * 2 ^ t.height := by ring
  omega

/-- If every leaf stores at most `B` indices, then `t.indices.length ≤ B * kdLeafCount t`. -/
theorem spatialKDTree_indices_length_le_mul_leafCount {m : ℕ} {α : Type u}
    {B : ℕ} {t : Data.SpatialKDTree m α} (ht : IsLeafBounded B t) :
    t.indices.length ≤ B * kdLeafCount t := by
  induction t with
  | leaf idxs =>
    rw [isLeafBounded_leaf] at ht
    simpa [Data.SpatialKDTree.indices_leaf, kdLeafCount_leaf] using ht
  | split _ _ left right ihl ihr =>
    rw [isLeafBounded_split] at ht
    simp only [Data.SpatialKDTree.indices_split, List.length_append, kdLeafCount_split]
    calc
      left.indices.length + right.indices.length
          ≤ B * kdLeafCount left + B * kdLeafCount right := add_le_add (ihl ht.1) (ihr ht.2)
      _ = B * (kdLeafCount left + kdLeafCount right) := by ring

/-- If every leaf stores at most `B` indices, then `t.indices.length ≤ B * 2 ^ t.height`. -/
theorem spatialKDTree_indices_length_le_mul_two_pow_height {m : ℕ} {α : Type u}
    {B : ℕ} {t : Data.SpatialKDTree m α} (ht : IsLeafBounded B t) :
    t.indices.length ≤ B * 2 ^ t.height := by
  calc
    t.indices.length ≤ B * kdLeafCount t := spatialKDTree_indices_length_le_mul_leafCount ht
    _ ≤ B * 2 ^ t.height := by gcongr; exact kdLeafCount_le_two_pow_height t

/-- A `1`-leaf-bounded spatial $k$-$d$ tree has height at least `⌈log₂ t.indices.length⌉`. -/
theorem spatialKDTree_clog_le_height_of_leafBounded {m : ℕ} {α : Type u}
    {t : Data.SpatialKDTree m α} (ht : IsLeafBounded 1 t) :
    Nat.clog 2 t.indices.length ≤ t.height := by
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
  simpa using spatialKDTree_indices_length_le_mul_two_pow_height ht

/-- Height balance and index cardinality invariance for median-split spatial $k$-$d$ trees
built by `Data.buildKDTree`, together with the corresponding `BinaryTree` height bound. -/
theorem spatialKDTree_heightBalance_indexCard {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (idxs : List α) :
    (Data.buildKDTree pts idxs).height ≤
      Nat.clog 2 (Data.buildKDTree pts idxs).indices.length ∧
    (Data.buildKDTree pts idxs).indices.length = idxs.length ∧
    (Data.buildKDTree pts idxs).toBinaryTree.height ≤ Nat.clog 2 idxs.length + 1 := by
  have hlen : (Data.buildKDTree pts idxs).indices.length = idxs.length :=
    (Data.buildKDTree_perm pts idxs).length_eq
  have hh : (Data.buildKDTree pts idxs).height ≤ Nat.clog 2 idxs.length :=
    Data.buildKDTree_height_le pts idxs
  refine ⟨?_, hlen, ?_⟩
  · rw [hlen]; exact hh
  · rw [toBinaryTree_height_eq]; exact Nat.add_le_add_right hh 1

/-! ## Section 3: Knuth Left-Child Right-Sibling (LCRS) Bijection for Ternary Trees -/

/-- Knuth LCRS transform of a full ternary tree `T` before a right-sibling tree `sib`. -/
def ternaryToBinaryWithSibling :
    SignedTernaryTree.TernaryTree → BinaryTree Unit → BinaryTree Unit
  | .leaf, sib => .node () .nil sib
  | .branch l m r, sib => .node () (ternaryToBinaryWithSibling l
      (ternaryToBinaryWithSibling m (ternaryToBinaryWithSibling r .nil))) sib

/-- `ternaryToBinaryWithSibling` on a leaf. -/
@[simp] theorem ternaryToBinaryWithSibling_leaf (sib : BinaryTree Unit) :
    ternaryToBinaryWithSibling .leaf sib = .node () .nil sib := by rfl

/-- `ternaryToBinaryWithSibling` on a branch node. -/
@[simp] theorem ternaryToBinaryWithSibling_branch
    (l m r : SignedTernaryTree.TernaryTree) (sib : BinaryTree Unit) :
    ternaryToBinaryWithSibling (.branch l m r) sib = .node () (ternaryToBinaryWithSibling l
      (ternaryToBinaryWithSibling m (ternaryToBinaryWithSibling r .nil))) sib := by rfl

/-- Knuth left-child right-sibling encoding of a full ternary tree with empty right sibling. -/
def ternaryToBinaryLeftChild (T : SignedTernaryTree.TernaryTree) : BinaryTree Unit :=
  ternaryToBinaryWithSibling T .nil

/-- Definitional unfolding of `ternaryToBinaryLeftChild`. -/
theorem ternaryToBinaryLeftChild_def (T : SignedTernaryTree.TernaryTree) :
    ternaryToBinaryLeftChild T = ternaryToBinaryWithSibling T .nil := by rfl

/-- `ternaryToBinaryLeftChild` on a leaf. -/
@[simp] theorem ternaryToBinaryLeftChild_leaf :
    ternaryToBinaryLeftChild .leaf = .node () .nil .nil := by
  rw [ternaryToBinaryLeftChild_def, ternaryToBinaryWithSibling_leaf]

private def ternaryChildrenLCRS : SignedTernaryTree.TernaryTree → BinaryTree Unit
  | .leaf => .nil
  | .branch l m r => .node () (ternaryChildrenLCRS l)
      (.node () (ternaryChildrenLCRS m) (.node () (ternaryChildrenLCRS r) .nil))

private theorem ternaryToBinaryWithSibling_eq_node
    (T : SignedTernaryTree.TernaryTree) (sib : BinaryTree Unit) :
    ternaryToBinaryWithSibling T sib = .node () (ternaryChildrenLCRS T) sib := by
  induction T generalizing sib with
  | leaf => simp [ternaryChildrenLCRS]
  | branch _ _ _ ihl ihm ihr => rw [ternaryToBinaryWithSibling_branch, ihr, ihm, ihl]; rfl

/-- Inductive characterization of valid child-list subtrees in the Knuth LCRS image of full
ternary trees: `.nil` or a 3-element right-sibling chain of valid child lists. -/
inductive IsTernaryLCRSChildren : BinaryTree Unit → Prop
  /-- A leaf has no children (`.nil`). -/
  | nil : IsTernaryLCRSChildren .nil
  /-- A branch node has a 3-element right-sibling chain of valid child lists. -/
  | branch {c₁ c₂ c₃ : BinaryTree Unit}
      (h₁ : IsTernaryLCRSChildren c₁) (h₂ : IsTernaryLCRSChildren c₂)
      (h₃ : IsTernaryLCRSChildren c₃) :
      IsTernaryLCRSChildren (.node () c₁ (.node () c₂ (.node () c₃ .nil)))

/-- Exact image predicate for `ternaryToBinaryLeftChild`. -/
def IsTernaryLCRS (b : BinaryTree Unit) : Prop :=
  ∃ ch : BinaryTree Unit, b = .node () ch .nil ∧ IsTernaryLCRSChildren ch

/-- Definitional unfolding of `IsTernaryLCRS`. -/
theorem isTernaryLCRS_def (b : BinaryTree Unit) :
    IsTernaryLCRS b ↔ ∃ ch : BinaryTree Unit, b = .node () ch .nil ∧ IsTernaryLCRSChildren ch := by
  rfl

/-- The empty binary tree `.nil` is not in the Knuth LCRS image. -/
@[simp] theorem not_isTernaryLCRS_nil : ¬ IsTernaryLCRS .nil := by rintro ⟨_, h, _⟩; cases h

/-- Node characterization of `IsTernaryLCRS`. -/
@[simp] theorem isTernaryLCRS_node (ch sib : BinaryTree Unit) :
    IsTernaryLCRS (.node () ch sib) ↔ sib = .nil ∧ IsTernaryLCRSChildren ch :=
  ⟨fun ⟨_, h, hch⟩ ↦ by cases h; exact ⟨rfl, hch⟩, fun ⟨h, hch⟩ ↦ ⟨ch, by rw [h], hch⟩⟩

/-- Partial inverse decoding a child-list LCRS binary tree back to a full ternary tree. -/
def binaryChildrenToTernary? : BinaryTree Unit → Option SignedTernaryTree.TernaryTree
  | .nil => some .leaf
  | .node () c₁ (.node () c₂ (.node () c₃ .nil)) =>
      match binaryChildrenToTernary? c₁, binaryChildrenToTernary? c₂,
          binaryChildrenToTernary? c₃ with
      | some l, some m, some r => some (.branch l m r)
      | _, _, _ => none
  | _ => none

/-- `binaryChildrenToTernary?` on `.nil`. -/
@[simp] theorem binaryChildrenToTernary?_nil : binaryChildrenToTernary? .nil = some .leaf := by
  rfl

private theorem binaryChildrenToTernary?_triple (c₁ c₂ c₃ : BinaryTree Unit) :
    binaryChildrenToTernary? (.node () c₁ (.node () c₂ (.node () c₃ .nil))) =
      match binaryChildrenToTernary? c₁, binaryChildrenToTernary? c₂,
          binaryChildrenToTernary? c₃ with
      | some l, some m, some r => some (.branch l m r)
      | _, _, _ => none := by rfl

/-- Partial inverse decoding a rooted binary tree in the Knuth LCRS image back to a full
ternary tree. -/
def binaryToTernary? : BinaryTree Unit → Option SignedTernaryTree.TernaryTree
  | .node () ch .nil => binaryChildrenToTernary? ch
  | _ => none

/-- `binaryToTernary?` returns `none` on `.nil`. -/
@[simp] theorem binaryToTernary?_nil : binaryToTernary? .nil = none := by rfl

/-- `binaryToTernary?` on a root with empty right sibling delegates to
`binaryChildrenToTernary?`. -/
@[simp] theorem binaryToTernary?_node_nil (ch : BinaryTree Unit) :
    binaryToTernary? (.node () ch .nil) = binaryChildrenToTernary? ch := by rfl

/-- `binaryToTernary?` returns `none` whenever the root has a non-empty right sibling. -/
@[simp] theorem binaryToTernary?_node_node (ch l r : BinaryTree Unit) :
    binaryToTernary? (.node () ch (.node () l r)) = none := by rfl

private theorem isTernaryLCRSChildren_ternaryChildrenLCRS
    (T : SignedTernaryTree.TernaryTree) : IsTernaryLCRSChildren (ternaryChildrenLCRS T) := by
  induction T with
  | leaf => exact .nil
  | branch _ _ _ ihl ihm ihr => exact .branch ihl ihm ihr

private theorem binaryChildrenToTernary?_ternaryChildrenLCRS
    (T : SignedTernaryTree.TernaryTree) :
    binaryChildrenToTernary? (ternaryChildrenLCRS T) = some T := by
  induction T with
  | leaf => simp [ternaryChildrenLCRS]
  | branch l m r ihl ihm ihr =>
    change binaryChildrenToTernary? (.node () (ternaryChildrenLCRS l)
      (.node () (ternaryChildrenLCRS m) (.node () (ternaryChildrenLCRS r) .nil))) = _
    rw [binaryChildrenToTernary?_triple, ihl, ihm, ihr]

private theorem ternaryChildrenLCRS_of_binaryChildrenToTernary?_eq_some :
    ∀ (n : ℕ) (ch : BinaryTree Unit) (T : SignedTernaryTree.TernaryTree),
      ch.numNodes ≤ n → binaryChildrenToTernary? ch = some T → ternaryChildrenLCRS T = ch := by
  intro n; induction n with
  | zero =>
    intro ch T hn h; cases ch with
    | nil => simp only [binaryChildrenToTernary?_nil, Option.some.injEq] at h; subst h; rfl
    | node _ _ _ => simp only [BinaryTree.numNodes] at hn; omega
  | succ n ih =>
    intro ch T hn h
    rcases ch with _ | ⟨⟨⟩, c₁, _ | ⟨⟨⟩, c₂, _ | ⟨⟨⟩, c₃, _ | ⟨_, _, _⟩⟩⟩⟩
    · simp only [binaryChildrenToTernary?_nil, Option.some.injEq] at h; subst h; rfl
    · simp [binaryChildrenToTernary?] at h
    · simp [binaryChildrenToTernary?] at h
    · rw [binaryChildrenToTernary?_triple] at h
      cases h₁ : binaryChildrenToTernary? c₁ with
      | none => rw [h₁] at h; cases h
      | some l =>
        cases h₂ : binaryChildrenToTernary? c₂ with
        | none => rw [h₁, h₂] at h; cases h
        | some m =>
          cases h₃ : binaryChildrenToTernary? c₃ with
          | none => rw [h₁, h₂, h₃] at h; cases h
          | some r =>
            simp only [h₁, h₂, h₃, Option.some.injEq] at h; subst h
            simp only [BinaryTree.numNodes] at hn
            simp only [ternaryChildrenLCRS,
              ih c₁ l (by omega) h₁, ih c₂ m (by omega) h₂, ih c₃ r (by omega) h₃]
    · simp [binaryChildrenToTernary?] at h

private theorem exists_ternaryChildrenLCRS_of_isTernaryLCRSChildren
    {ch : BinaryTree Unit} (h : IsTernaryLCRSChildren ch) :
    ∃ T : SignedTernaryTree.TernaryTree, ternaryChildrenLCRS T = ch := by
  induction h with
  | nil => exact ⟨.leaf, rfl⟩
  | branch _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ with ⟨l, rfl⟩; rcases ih₂ with ⟨m, rfl⟩; rcases ih₃ with ⟨r, rfl⟩
    exact ⟨.branch l m r, rfl⟩

/-- Every Knuth LCRS image of a full ternary tree satisfies `IsTernaryLCRS`. -/
theorem isTernaryLCRS_ternaryToBinaryLeftChild (T : SignedTernaryTree.TernaryTree) :
    IsTernaryLCRS (ternaryToBinaryLeftChild T) := by
  rw [ternaryToBinaryLeftChild_def, ternaryToBinaryWithSibling_eq_node, isTernaryLCRS_node]
  exact ⟨rfl, isTernaryLCRSChildren_ternaryChildrenLCRS T⟩

/-- Left-inverse round-trip for the Knuth LCRS encoding. -/
@[simp] theorem binaryToTernary?_ternaryToBinaryLeftChild (T : SignedTernaryTree.TernaryTree) :
    binaryToTernary? (ternaryToBinaryLeftChild T) = some T := by
  rw [ternaryToBinaryLeftChild_def, ternaryToBinaryWithSibling_eq_node,
    binaryToTernary?_node_nil]
  exact binaryChildrenToTernary?_ternaryChildrenLCRS T

/-- Right-inverse round-trip: if `binaryToTernary? b = some T`, then
`ternaryToBinaryLeftChild T = b`. -/
theorem ternaryToBinaryLeftChild_of_binaryToTernary?_eq_some
    {b : BinaryTree Unit} {T : SignedTernaryTree.TernaryTree}
    (h : binaryToTernary? b = some T) : ternaryToBinaryLeftChild T = b := by
  rcases b with _ | ⟨⟨⟩, ch, _ | ⟨⟨⟩, _, _⟩⟩
  · simp at h
  · rw [binaryToTernary?_node_nil] at h
    rw [ternaryToBinaryLeftChild_def, ternaryToBinaryWithSibling_eq_node,
      ternaryChildrenLCRS_of_binaryChildrenToTernary?_eq_some ch.numNodes ch T le_rfl h]
  · simp at h

/-- The Knuth LCRS encoding `ternaryToBinaryLeftChild` is injective. -/
theorem ternaryToBinaryLeftChild_injective : Function.Injective ternaryToBinaryLeftChild := by
  intro T₁ T₂ h
  have h' := congrArg binaryToTernary? h
  simpa only [binaryToTernary?_ternaryToBinaryLeftChild, Option.some.injEq] using h'

/-- Exact image characterization: `IsTernaryLCRS b` iff `b` is in the range of
`ternaryToBinaryLeftChild`. -/
theorem isTernaryLCRS_iff_exists (b : BinaryTree Unit) :
    IsTernaryLCRS b ↔ ∃ T : SignedTernaryTree.TernaryTree, ternaryToBinaryLeftChild T = b := by
  constructor
  · rintro ⟨ch, rfl, hch⟩
    rcases exists_ternaryChildrenLCRS_of_isTernaryLCRSChildren hch with ⟨T, hT⟩
    exact ⟨T, by rw [ternaryToBinaryLeftChild_def, ternaryToBinaryWithSibling_eq_node, hT]⟩
  · rintro ⟨T, rfl⟩; exact isTernaryLCRS_ternaryToBinaryLeftChild T

/-- Partial decoding succeeds if and only if the binary tree satisfies `IsTernaryLCRS`. -/
theorem binaryToTernary?_isSome_iff_isTernaryLCRS (b : BinaryTree Unit) :
    (binaryToTernary? b).isSome ↔ IsTernaryLCRS b := by
  rw [Option.isSome_iff_exists, isTernaryLCRS_iff_exists]
  constructor
  · rintro ⟨T, hT⟩; exact ⟨T, ternaryToBinaryLeftChild_of_binaryToTernary?_eq_some hT⟩
  · rintro ⟨T, rfl⟩; exact ⟨T, binaryToTernary?_ternaryToBinaryLeftChild T⟩

/-- Exact equivalence between full ternary trees and their Knuth LCRS binary-tree image. -/
def ternaryLCRSEquiv :
    SignedTernaryTree.TernaryTree ≃ {b : BinaryTree Unit // IsTernaryLCRS b} where
  toFun T := ⟨ternaryToBinaryLeftChild T, isTernaryLCRS_ternaryToBinaryLeftChild T⟩
  invFun b :=
    (binaryToTernary? b.1).get ((binaryToTernary?_isSome_iff_isTernaryLCRS b.1).mpr b.2)
  left_inv T := by
    apply Option.some_injective; rw [Option.some_get]
    exact binaryToTernary?_ternaryToBinaryLeftChild T
  right_inv b := by
    apply Subtype.ext; apply ternaryToBinaryLeftChild_of_binaryToTernary?_eq_some
    exact (Option.some_get _).symm

/-- Forward evaluation of `ternaryLCRSEquiv`. -/
@[simp] theorem ternaryLCRSEquiv_apply (T : SignedTernaryTree.TernaryTree) :
    (ternaryLCRSEquiv T).1 = ternaryToBinaryLeftChild T := by rfl

/-- Inverse evaluation of `ternaryLCRSEquiv`. -/
@[simp] theorem ternaryLCRSEquiv_symm_apply (b : {b : BinaryTree Unit // IsTernaryLCRS b}) :
    ternaryLCRSEquiv.symm b =
      (binaryToTernary? b.1).get ((binaryToTernary?_isSome_iff_isTernaryLCRS b.1).mpr b.2) := by
  rfl

/-- Additive node-count law for `ternaryToBinaryWithSibling`. -/
theorem ternaryToBinaryWithSibling_numNodes
    (T : SignedTernaryTree.TernaryTree) (sib : BinaryTree Unit) :
    (ternaryToBinaryWithSibling T sib).numNodes = T.nodeCount + sib.numNodes := by
  induction T generalizing sib with
  | leaf => simp [SignedTernaryTree.TernaryTree.nodeCount_leaf]; omega
  | branch _ _ _ ihl ihm ihr =>
    simp only [ternaryToBinaryWithSibling_branch, BinaryTree.numNodes,
      SignedTernaryTree.TernaryTree.nodeCount_branch]
    rw [ihl, ihm, ihr]; simp only [BinaryTree.numNodes]; omega

/-- The Knuth left-child right-sibling transform preserves the exact node count of a full
ternary tree. -/
theorem ternaryToBinaryLeftChild_sizePreserving (T : SignedTernaryTree.TernaryTree) :
    (ternaryToBinaryLeftChild T).numNodes = T.nodeCount := by
  rw [ternaryToBinaryLeftChild_def, ternaryToBinaryWithSibling_numNodes]; simp

/-- The number of `nil` leaves of `ternaryToBinaryLeftChild T` equals `T.nodeCount + 1`. -/
theorem ternaryToBinaryLeftChild_numLeaves (T : SignedTernaryTree.TernaryTree) :
    (ternaryToBinaryLeftChild T).numLeaves = T.nodeCount + 1 := by
  rw [BinaryTree.numLeaves_eq_numNodes_succ, ternaryToBinaryLeftChild_sizePreserving]

/-- The node count of `ternaryToBinaryLeftChild T` equals `3 * T.order + 1`. -/
theorem ternaryToBinaryLeftChild_numNodes_eq_threeMulOrder_add_one
    (T : SignedTernaryTree.TernaryTree) :
    (ternaryToBinaryLeftChild T).numNodes = 3 * T.order + 1 := by
  rw [ternaryToBinaryLeftChild_sizePreserving, T.nodeCount_eq]

/-! ## Section 4: $d$-ary Eytzinger Flat-Array Layout and Tree Interoperability -/

/-- Zero-based $d$-ary Eytzinger child index `d * i + r.val + 1`. -/
def eytzingerChild (d i : ℕ) (r : Fin d) : ℕ := d * i + r.val + 1

/-- Definitional unfolding of `eytzingerChild`. -/
theorem eytzingerChild_def (d i : ℕ) (r : Fin d) :
    eytzingerChild d i r = d * i + r.val + 1 := by rfl

/-- Every Eytzinger child index is strictly positive. -/
@[simp] theorem eytzingerChild_pos (d i : ℕ) (r : Fin d) : 0 < eytzingerChild d i r := by
  rw [eytzingerChild_def]; omega

/-- Zero-based $d$-ary Eytzinger parent index `(j - 1) / d`. -/
def eytzingerParent (d j : ℕ) : ℕ := (j - 1) / d

/-- Definitional unfolding of `eytzingerParent`. -/
theorem eytzingerParent_def (d j : ℕ) : eytzingerParent d j = (j - 1) / d := by rfl

/-- The Eytzinger parent of the root index `0` is `0`. -/
@[simp] theorem eytzingerParent_zero (d : ℕ) : eytzingerParent d 0 = 0 := by
  simp [eytzingerParent_def]

/-- Branch coordinate `(j - 1) % d` in a $d$-ary Eytzinger layout (`0 < d`). -/
def eytzingerBranch (d j : ℕ) (hd : 0 < d) : Fin d := ⟨(j - 1) % d, Nat.mod_lt _ hd⟩

/-- Definitional unfolding of `eytzingerBranch`. -/
theorem eytzingerBranch_def (d j : ℕ) (hd : 0 < d) :
    eytzingerBranch d j hd = ⟨(j - 1) % d, Nat.mod_lt _ hd⟩ := by rfl

/-- Value of `eytzingerBranch`. -/
@[simp] theorem eytzingerBranch_val (d j : ℕ) (hd : 0 < d) :
    (eytzingerBranch d j hd).val = (j - 1) % d := by rfl

/-- Parent recovery for any $d$-ary Eytzinger child index. -/
theorem eytzingerParent_child (d i : ℕ) (r : Fin d) :
    eytzingerParent d (eytzingerChild d i r) = i := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  rw [eytzingerParent_def, eytzingerChild_def, show d * i + r.val + 1 - 1 = d * i + r.val by omega,
    Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, Nat.add_zero]

/-- Branch recovery for any $d$-ary Eytzinger child index. -/
@[simp] theorem eytzingerBranch_child (d i : ℕ) (r : Fin d) (hd : 0 < d) :
    eytzingerBranch d (eytzingerChild d i r) hd = r := by
  apply Fin.ext
  rw [eytzingerBranch_val, eytzingerChild_def, show d * i + r.val + 1 - 1 = d * i + r.val by omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

/-- Reconstructing a positive index `j` from its $d$-ary Eytzinger parent and branch. -/
theorem eytzingerChild_parent_branch (d j : ℕ) (hd : 0 < d) (hj : 0 < j) :
    eytzingerChild d (eytzingerParent d j) (eytzingerBranch d j hd) = j := by
  rw [eytzingerChild_def, eytzingerParent_def, eytzingerBranch_val]
  have := Nat.div_add_mod (j - 1) d; omega

/-- Every positive index strictly exceeds its $d$-ary Eytzinger parent. -/
theorem eytzingerParent_lt {d j : ℕ} (hj : 0 < j) : eytzingerParent d j < j := by
  rw [eytzingerParent_def]; have := Nat.div_le_self (j - 1) d; omega

/-- Every $d$-ary Eytzinger child index strictly exceeds its parent index. -/
theorem lt_eytzingerChild (d i : ℕ) (r : Fin d) : i < eytzingerChild d i r := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)
  rw [eytzingerChild_def]; have := Nat.le_mul_of_pos_left i hd; omega

/-- `eytzingerChild d · r` is strictly monotone in the parent index. -/
theorem eytzingerChild_strictMono_left (d : ℕ) (r : Fin d) :
    StrictMono (fun i ↦ eytzingerChild d i r) := by
  intro i₁ i₂ h
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  simp only [eytzingerChild_def]; have := Nat.mul_lt_mul_of_pos_left h hd; omega

/-- `eytzingerChild d i` is strictly monotone in the branch coordinate `r : Fin d`. -/
theorem eytzingerChild_strictMono_right (d i : ℕ) : StrictMono (eytzingerChild d i) := by
  intro r₁ r₂ h; simp only [eytzingerChild_def]; have : r₁.val < r₂.val := h; omega

/-- The $d$-ary Eytzinger child addressing map `(i, r) ↦ d * i + r.val + 1` is injective. -/
theorem eytzingerChild_injective (d : ℕ) :
    Function.Injective (fun p : ℕ × Fin d ↦ eytzingerChild d p.1 p.2) := by
  rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) r₁.isLt
  exact Prod.ext
    (by simpa only [eytzingerParent_child] using congrArg (eytzingerParent d) h)
    (by simpa only [eytzingerBranch_child] using congrArg (fun j ↦ eytzingerBranch d j hd) h)

/-- Bijection between `ℕ × Fin d` and positive $d$-ary Eytzinger indices `{j : ℕ // 0 < j}`. -/
def eytzingerEquiv {d : ℕ} (hd : 0 < d) : (ℕ × Fin d) ≃ {j : ℕ // 0 < j} where
  toFun p := ⟨eytzingerChild d p.1 p.2, eytzingerChild_pos d p.1 p.2⟩
  invFun j := (eytzingerParent d j.1, eytzingerBranch d j.1 hd)
  left_inv p := Prod.ext (eytzingerParent_child d p.1 p.2) (eytzingerBranch_child d p.1 p.2 hd)
  right_inv j := Subtype.ext (eytzingerChild_parent_branch d j.1 hd j.2)

/-- Forward evaluation of `eytzingerEquiv`. -/
@[simp] theorem eytzingerEquiv_apply {d : ℕ} (hd : 0 < d) (p : ℕ × Fin d) :
    (eytzingerEquiv hd p).1 = eytzingerChild d p.1 p.2 := by rfl

/-- Inverse evaluation of `eytzingerEquiv`. -/
@[simp] theorem eytzingerEquiv_symm_apply {d : ℕ} (hd : 0 < d) (j : {j : ℕ // 0 < j}) :
    (eytzingerEquiv hd).symm j = (eytzingerParent d j.1, eytzingerBranch d j.1 hd) := by rfl

/-- Binary Eytzinger heap-array parent-child simplification identity for spatial $k$-$d$ trees. -/
@[simp] theorem kdTree_heapArrayIndex_parentChild_simp (i : ℕ) (b : Fin 2) :
    eytzingerParent 2 (eytzingerChild 2 i b) = i := eytzingerParent_child 2 i b

/-- Convert a root-to-node branch path in `List (Fin d)` into its $d$-ary Eytzinger flat-array
index. -/
def eytzingerPathIndex (d : ℕ) (p : List (Fin d)) : ℕ := p.foldl (eytzingerChild d) 0

/-- Definitional unfolding of `eytzingerPathIndex`. -/
theorem eytzingerPathIndex_def (d : ℕ) (p : List (Fin d)) :
    eytzingerPathIndex d p = p.foldl (eytzingerChild d) 0 := by rfl

/-- The empty root path maps to Eytzinger index `0`. -/
@[simp] theorem eytzingerPathIndex_nil (d : ℕ) : eytzingerPathIndex d [] = 0 := by rfl

/-- Appending a branch `r` advances the Eytzinger index by `eytzingerChild d · r`. -/
@[simp] theorem eytzingerPathIndex_append_singleton (d : ℕ) (p : List (Fin d)) (r : Fin d) :
    eytzingerPathIndex d (p ++ [r]) = eytzingerChild d (eytzingerPathIndex d p) r := by
  simp [eytzingerPathIndex_def]

/-- Convert a $d$-ary Eytzinger flat-array index `j` back into its root-to-node branch path in
`List (Fin d)`. -/
def eytzingerIndexPath (d : ℕ) (hd : 0 < d) : ℕ → List (Fin d)
  | 0 => []
  | j + 1 => eytzingerIndexPath d hd (eytzingerParent d (j + 1)) ++ [eytzingerBranch d (j + 1) hd]
termination_by j => j
decreasing_by exact eytzingerParent_lt (Nat.succ_pos j)

/-- Root index `0` decodes to the empty path `[]`. -/
@[simp] theorem eytzingerIndexPath_zero (d : ℕ) (hd : 0 < d) :
    eytzingerIndexPath d hd 0 = [] := by rw [eytzingerIndexPath]

/-- Unfolding `eytzingerIndexPath` on a positive index `j`. -/
theorem eytzingerIndexPath_pos (d : ℕ) (hd : 0 < d) {j : ℕ} (hj : 0 < j) :
    eytzingerIndexPath d hd j =
      eytzingerIndexPath d hd (eytzingerParent d j) ++ [eytzingerBranch d j hd] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  rw [eytzingerIndexPath]

/-- `eytzingerIndexPath` transports `eytzingerChild d i r` by appending `[r]`. -/
@[simp] theorem eytzingerIndexPath_child (d : ℕ) (hd : 0 < d) (i : ℕ) (r : Fin d) :
    eytzingerIndexPath d hd (eytzingerChild d i r) = eytzingerIndexPath d hd i ++ [r] := by
  rw [eytzingerIndexPath_pos d hd (eytzingerChild_pos d i r),
    eytzingerParent_child, eytzingerBranch_child]

/-- Left-inverse round-trip: decoding an encoded Eytzinger path recovers the path. -/
@[simp] theorem eytzingerIndexPath_pathIndex (d : ℕ) (hd : 0 < d) (p : List (Fin d)) :
    eytzingerIndexPath d hd (eytzingerPathIndex d p) = p := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton _ _ ih =>
    rw [eytzingerPathIndex_append_singleton, eytzingerIndexPath_child, ih]

/-- Right-inverse round-trip: encoding a decoded Eytzinger index recovers the index. -/
@[simp] theorem eytzingerPathIndex_indexPath (d : ℕ) (hd : 0 < d) (j : ℕ) :
    eytzingerPathIndex d (eytzingerIndexPath d hd j) = j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j = 0
    · subst hj; simp
    · have hpos : 0 < j := Nat.pos_of_ne_zero hj
      rw [eytzingerIndexPath_pos d hd hpos, eytzingerPathIndex_append_singleton,
        ih (eytzingerParent d j) (eytzingerParent_lt hpos),
        eytzingerChild_parent_branch d j hd hpos]

/-- Exact bijection `List (Fin d) ≃ ℕ` between root-to-node $d$-ary paths and Eytzinger
flat-array indices. -/
def eytzingerPathEquiv {d : ℕ} (hd : 0 < d) : List (Fin d) ≃ ℕ where
  toFun := eytzingerPathIndex d
  invFun := eytzingerIndexPath d hd
  left_inv := eytzingerIndexPath_pathIndex d hd
  right_inv := eytzingerPathIndex_indexPath d hd

/-- Forward evaluation of `eytzingerPathEquiv`. -/
@[simp] theorem eytzingerPathEquiv_apply {d : ℕ} (hd : 0 < d) (p : List (Fin d)) :
    eytzingerPathEquiv hd p = eytzingerPathIndex d p := by rfl

/-- Inverse evaluation of `eytzingerPathEquiv`. -/
@[simp] theorem eytzingerPathEquiv_symm_apply {d : ℕ} (hd : 0 < d) (j : ℕ) :
    (eytzingerPathEquiv hd).symm j = eytzingerIndexPath d hd j := by rfl

/-- Binary Eytzinger level upper bound: `eytzingerPathIndex 2 p + 1 < 2 ^ (p.length + 1)`. -/
theorem eytzingerPathIndex_binary_lt_two_pow (p : List (Fin 2)) :
    eytzingerPathIndex 2 p + 1 < 2 ^ (p.length + 1) := by
  induction p using List.reverseRecOn with
  | nil => norm_num
  | append_singleton q r ih =>
    rw [eytzingerPathIndex_append_singleton, eytzingerChild_def, List.length_append,
      List.length_singleton]
    have hr : r.val ≤ 1 := Nat.le_of_lt_succ r.isLt
    have _hpow : 2 ^ (q.length + 1 + 1) = 2 * 2 ^ (q.length + 1) := by ring
    omega

/-- Binary Eytzinger level lower bound: `2 ^ p.length - 1 ≤ eytzingerPathIndex 2 p`. -/
theorem eytzingerPathIndex_binary_ge_two_pow_sub_one (p : List (Fin 2)) :
    2 ^ p.length - 1 ≤ eytzingerPathIndex 2 p := by
  induction p using List.reverseRecOn with
  | nil => norm_num
  | append_singleton q _ ih =>
    rw [eytzingerPathIndex_append_singleton, eytzingerChild_def, List.length_append,
      List.length_singleton]
    have _hpow : 2 ^ (q.length + 1) = 2 * 2 ^ q.length := by ring
    have hpos : 1 ≤ 2 ^ q.length := Nat.one_le_two_pow
    omega

/-- Navigate a `Data.SpatialKDTree` by a root-to-node binary branch path. -/
def kdTreePathSubtree {m : ℕ} {α : Type u} :
    Data.SpatialKDTree m α → List (Fin 2) → Option (Data.SpatialKDTree m α)
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .split _ _ left right, b :: bs =>
      if b = 0 then kdTreePathSubtree left bs else kdTreePathSubtree right bs

/-- Empty path returns the root subtree. -/
@[simp] theorem kdTreePathSubtree_nil {m : ℕ} {α : Type u} (t : Data.SpatialKDTree m α) :
    kdTreePathSubtree t [] = some t := by cases t <;> rfl

/-- Non-empty paths from a leaf return `none`. -/
@[simp] theorem kdTreePathSubtree_leaf_cons {m : ℕ} {α : Type u}
    (idxs : List α) (b : Fin 2) (bs : List (Fin 2)) :
    kdTreePathSubtree (Data.SpatialKDTree.leaf (m := m) idxs) (b :: bs) = none := by rfl

/-- Branch `0` descends to the left child of a split node. -/
@[simp] theorem kdTreePathSubtree_split_zero {m : ℕ} {α : Type u}
    (axis : Fin m) (thresh : ℝ) (left right : Data.SpatialKDTree m α) (bs : List (Fin 2)) :
    kdTreePathSubtree (Data.SpatialKDTree.split axis thresh left right) (0 :: bs) =
      kdTreePathSubtree left bs := by rw [kdTreePathSubtree]; simp

/-- Branch `1` descends to the right child of a split node. -/
@[simp] theorem kdTreePathSubtree_split_one {m : ℕ} {α : Type u}
    (axis : Fin m) (thresh : ℝ) (left right : Data.SpatialKDTree m α) (bs : List (Fin 2)) :
    kdTreePathSubtree (Data.SpatialKDTree.split axis thresh left right) (1 :: bs) =
      kdTreePathSubtree right bs := by rw [kdTreePathSubtree]; simp

/-- Path navigation composes monadically under list concatenation. -/
theorem kdTreePathSubtree_append {m : ℕ} {α : Type u}
    (t : Data.SpatialKDTree m α) (p q : List (Fin 2)) :
    kdTreePathSubtree t (p ++ q) =
      (kdTreePathSubtree t p).bind (fun s ↦ kdTreePathSubtree s q) := by
  induction p generalizing t with
  | nil => simp
  | cons b _ ih =>
    cases t with
    | leaf _ => simp
    | split _ _ left right => fin_cases b <;> [simpa using ih left; simpa using ih right]

/-- Any valid path in a spatial $k$-$d$ tree has length at most the tree height. -/
theorem kdTreePathSubtree_length_le_height {m : ℕ} {α : Type u}
    {t : Data.SpatialKDTree m α} {p : List (Fin 2)}
    (h : kdTreePathSubtree t p ≠ none) : p.length ≤ t.height := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp at h ⊢
  | split _ _ left right ihl ihr =>
    cases p with
    | nil => simp
    | cons b bs =>
      simp only [List.length_cons, Data.SpatialKDTree.height_split]
      fin_cases b
      · have := ihl (by simpa using h); omega
      · have := ihr (by simpa using h); omega

/-- Navigate a `Data.SpatialKDTree` by a binary Eytzinger flat-array index `j : ℕ`. -/
def kdTreeHeapSubtree {m : ℕ} {α : Type u}
    (t : Data.SpatialKDTree m α) (j : ℕ) : Option (Data.SpatialKDTree m α) :=
  kdTreePathSubtree t (eytzingerIndexPath 2 (by decide) j)

/-- Definitional unfolding of `kdTreeHeapSubtree`. -/
theorem kdTreeHeapSubtree_def {m : ℕ} {α : Type u}
    (t : Data.SpatialKDTree m α) (j : ℕ) :
    kdTreeHeapSubtree t j = kdTreePathSubtree t (eytzingerIndexPath 2 (by decide) j) := by rfl

/-- Heap index `0` addresses the root of a spatial $k$-$d$ tree. -/
@[simp] theorem kdTreeHeapSubtree_zero {m : ℕ} {α : Type u} (t : Data.SpatialKDTree m α) :
    kdTreeHeapSubtree t 0 = some t := by simp [kdTreeHeapSubtree_def]

/-- Left-child heap index `eytzingerChild 2 i 0 = 2 * i + 1` addresses the left child of a
split node at index `i`. -/
theorem kdTreeHeapSubtree_child_zero {m : ℕ} {α : Type u}
    {t : Data.SpatialKDTree m α} {i : ℕ} {axis : Fin m} {thresh : ℝ}
    {left right : Data.SpatialKDTree m α}
    (h : kdTreeHeapSubtree t i = some (.split axis thresh left right)) :
    kdTreeHeapSubtree t (eytzingerChild 2 i 0) = some left := by
  rw [kdTreeHeapSubtree_def, eytzingerIndexPath_child, kdTreePathSubtree_append]
  rw [kdTreeHeapSubtree_def] at h; rw [h]; simp

/-- Right-child heap index `eytzingerChild 2 i 1 = 2 * i + 2` addresses the right child of a
split node at index `i`. -/
theorem kdTreeHeapSubtree_child_one {m : ℕ} {α : Type u}
    {t : Data.SpatialKDTree m α} {i : ℕ} {axis : Fin m} {thresh : ℝ}
    {left right : Data.SpatialKDTree m α}
    (h : kdTreeHeapSubtree t i = some (.split axis thresh left right)) :
    kdTreeHeapSubtree t (eytzingerChild 2 i 1) = some right := by
  rw [kdTreeHeapSubtree_def, eytzingerIndexPath_child, kdTreePathSubtree_append]
  rw [kdTreeHeapSubtree_def] at h; rw [h]; simp

/-- Child heap indices of a leaf node at index `i` are empty (`none`). -/
theorem kdTreeHeapSubtree_child_of_leaf {m : ℕ} {α : Type u}
    {t : Data.SpatialKDTree m α} {i : ℕ} {idxs : List α} (b : Fin 2)
    (h : kdTreeHeapSubtree t i = some (.leaf idxs)) :
    kdTreeHeapSubtree t (eytzingerChild 2 i b) = none := by
  rw [kdTreeHeapSubtree_def, eytzingerIndexPath_child, kdTreePathSubtree_append]
  rw [kdTreeHeapSubtree_def] at h; rw [h]; simp

/-- Flat-array capacity bound for a spatial $k$-$d$ tree: every occupied heap index `j`
satisfies `j + 1 < 2 ^ (t.height + 1)`. -/
theorem kdTreeHeapSubtree_ne_none_lt_two_pow {m : ℕ} {α : Type u}
    {t : Data.SpatialKDTree m α} {j : ℕ} (h : kdTreeHeapSubtree t j ≠ none) :
    j + 1 < 2 ^ (t.height + 1) := by
  let p := eytzingerIndexPath 2 (by decide) j
  have hlen : p.length ≤ t.height := kdTreePathSubtree_length_le_height h
  have hj : eytzingerPathIndex 2 p = j := eytzingerPathIndex_indexPath 2 (by decide) j
  have hlt : j + 1 < 2 ^ (p.length + 1) := by
    rw [← hj]; exact eytzingerPathIndex_binary_lt_two_pow p
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.add_le_add_right hlen 1))

/-- Flat-array capacity bound specialized to `Data.buildKDTree`: every occupied heap index `j`
satisfies `j + 1 < 2 ^ (Nat.clog 2 idxs.length + 1)`. -/
theorem buildKDTree_heapSubtree_ne_none_lt_two_pow {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (idxs : List α) {j : ℕ}
    (h : kdTreeHeapSubtree (Data.buildKDTree pts idxs) j ≠ none) :
    j + 1 < 2 ^ (Nat.clog 2 idxs.length + 1) := by
  have hh := Data.buildKDTree_height_le pts idxs
  exact lt_of_lt_of_le (kdTreeHeapSubtree_ne_none_lt_two_pow h)
    (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.add_le_add_right hh 1))

private def ternaryBranchPath :
    {T : SignedTernaryTree.TernaryTree} → SignedTernaryTree.BranchNode T → List (Fin 3)
  | _, .root => []
  | _, .left b => 0 :: ternaryBranchPath b
  | _, .mid b => 1 :: ternaryBranchPath b
  | _, .right b => 2 :: ternaryBranchPath b

private def ternaryLeafPath :
    {T : SignedTernaryTree.TernaryTree} → SignedTernaryTree.LeafNode T → List (Fin 3)
  | _, .leaf => []
  | _, .left x => 0 :: ternaryLeafPath x
  | _, .mid x => 1 :: ternaryLeafPath x
  | _, .right x => 2 :: ternaryLeafPath x

/-- Root-to-node ternary branch path for any node of a full ternary tree. -/
def ternaryNodePath {T : SignedTernaryTree.TernaryTree} :
    SignedTernaryTree.Node T → List (Fin 3) :=
  Sum.elim ternaryBranchPath ternaryLeafPath

/-- `ternaryNodePath` of the root node of any full ternary tree is `[]`. -/
@[simp] theorem ternaryNodePath_rootNode (T : SignedTernaryTree.TernaryTree) :
    ternaryNodePath (SignedTernaryTree.rootNode T) = [] := by
  cases T with
  | leaf => rw [SignedTernaryTree.rootNode_leaf]; rfl
  | branch _ _ _ => rw [SignedTernaryTree.rootNode_branch]; rfl

private theorem ternaryNodePath_map_left {l m r : SignedTernaryTree.TernaryTree}
    (u : SignedTernaryTree.Node l) :
    ternaryNodePath (T := .branch l m r) (Sum.map .left .left u) = 0 :: ternaryNodePath u := by
  cases u <;> rfl

private theorem ternaryNodePath_map_mid {l m r : SignedTernaryTree.TernaryTree}
    (u : SignedTernaryTree.Node m) :
    ternaryNodePath (T := .branch l m r) (Sum.map .mid .mid u) = 1 :: ternaryNodePath u := by
  cases u <;> rfl

private theorem ternaryNodePath_map_right {l m r : SignedTernaryTree.TernaryTree}
    (u : SignedTernaryTree.Node r) :
    ternaryNodePath (T := .branch l m r) (Sum.map .right .right u) = 2 :: ternaryNodePath u := by
  cases u <;> rfl

/-- `ternaryNodePath` of `leftChild b` appends branch `0` to the path of `b`. -/
theorem ternaryNodePath_leftChild {T : SignedTernaryTree.TernaryTree}
    (b : SignedTernaryTree.BranchNode T) :
    ternaryNodePath (SignedTernaryTree.leftChild b) = ternaryNodePath (Sum.inl b) ++ [0] := by
  induction b with
  | root =>
    rw [SignedTernaryTree.leftChild_root, ternaryNodePath_map_left, ternaryNodePath_rootNode]; rfl
  | left _ ih => rw [SignedTernaryTree.leftChild_left, ternaryNodePath_map_left, ih]; rfl
  | mid _ ih => rw [SignedTernaryTree.leftChild_mid, ternaryNodePath_map_mid, ih]; rfl
  | right _ ih => rw [SignedTernaryTree.leftChild_right, ternaryNodePath_map_right, ih]; rfl

/-- `ternaryNodePath` of `midChild b` appends branch `1` to the path of `b`. -/
theorem ternaryNodePath_midChild {T : SignedTernaryTree.TernaryTree}
    (b : SignedTernaryTree.BranchNode T) :
    ternaryNodePath (SignedTernaryTree.midChild b) = ternaryNodePath (Sum.inl b) ++ [1] := by
  induction b with
  | root =>
    rw [SignedTernaryTree.midChild_root, ternaryNodePath_map_mid, ternaryNodePath_rootNode]; rfl
  | left _ ih => rw [SignedTernaryTree.midChild_left, ternaryNodePath_map_left, ih]; rfl
  | mid _ ih => rw [SignedTernaryTree.midChild_mid, ternaryNodePath_map_mid, ih]; rfl
  | right _ ih => rw [SignedTernaryTree.midChild_right, ternaryNodePath_map_right, ih]; rfl

/-- `ternaryNodePath` of `rightChild b` appends branch `2` to the path of `b`. -/
theorem ternaryNodePath_rightChild {T : SignedTernaryTree.TernaryTree}
    (b : SignedTernaryTree.BranchNode T) :
    ternaryNodePath (SignedTernaryTree.rightChild b) = ternaryNodePath (Sum.inl b) ++ [2] := by
  induction b with
  | root =>
    rw [SignedTernaryTree.rightChild_root, ternaryNodePath_map_right, ternaryNodePath_rootNode]; rfl
  | left _ ih => rw [SignedTernaryTree.rightChild_left, ternaryNodePath_map_left, ih]; rfl
  | mid _ ih => rw [SignedTernaryTree.rightChild_mid, ternaryNodePath_map_mid, ih]; rfl
  | right _ ih => rw [SignedTernaryTree.rightChild_right, ternaryNodePath_map_right, ih]; rfl

private def ternaryNodeAtPath? :
    (T : SignedTernaryTree.TernaryTree) → List (Fin 3) → Option (SignedTernaryTree.Node T)
  | .leaf, [] => some (Sum.inr .leaf)
  | .leaf, _ :: _ => none
  | .branch _ _ _, [] => some (Sum.inl .root)
  | .branch l m r, b :: bs => match b.val with
      | 0 => (ternaryNodeAtPath? l bs).map (Sum.map .left .left)
      | 1 => (ternaryNodeAtPath? m bs).map (Sum.map .mid .mid)
      | _ => (ternaryNodeAtPath? r bs).map (Sum.map .right .right)

private theorem ternaryNodeAtPath?_ternaryNodePath (T : SignedTernaryTree.TernaryTree)
    (u : SignedTernaryTree.Node T) : ternaryNodeAtPath? T (ternaryNodePath u) = some u := by
  rcases u with b | x
  · induction b with
    | root => rfl
    | left _ ih | mid _ ih | right _ ih =>
      simpa [ternaryNodePath, ternaryBranchPath, ternaryNodeAtPath?] using ih
  · induction x with
    | leaf => rfl
    | left _ ih | mid _ ih | right _ ih =>
      simpa [ternaryNodePath, ternaryLeafPath, ternaryNodeAtPath?] using ih

/-- Distinct nodes of a full ternary tree have distinct root-to-node branch paths. -/
theorem ternaryNodePath_injective (T : SignedTernaryTree.TernaryTree) :
    Function.Injective (@ternaryNodePath T) := by
  intro u v h
  simpa only [ternaryNodeAtPath?_ternaryNodePath, Option.some.injEq] using
    congrArg (ternaryNodeAtPath? T) h

/-- Ternary ($d = 3$) Eytzinger flat-array index of a node `u : Node T` in a full ternary tree. -/
def ternaryNodeHeapIndex (T : SignedTernaryTree.TernaryTree)
    (u : SignedTernaryTree.Node T) : ℕ := eytzingerPathIndex 3 (ternaryNodePath u)

/-- Definitional unfolding of `ternaryNodeHeapIndex`. -/
theorem ternaryNodeHeapIndex_def (T : SignedTernaryTree.TernaryTree)
    (u : SignedTernaryTree.Node T) :
    ternaryNodeHeapIndex T u = eytzingerPathIndex 3 (ternaryNodePath u) := by rfl

/-- The root node of a full ternary tree receives Eytzinger heap index `0`. -/
@[simp] theorem ternaryNodeHeapIndex_rootNode (T : SignedTernaryTree.TernaryTree) :
    ternaryNodeHeapIndex T (SignedTernaryTree.rootNode T) = 0 := by
  rw [ternaryNodeHeapIndex_def, ternaryNodePath_rootNode, eytzingerPathIndex_nil]

/-- `leftChild b` receives ternary Eytzinger index `eytzingerChild 3 idx 0`. -/
theorem ternaryNodeHeapIndex_leftChild (T : SignedTernaryTree.TernaryTree)
    (b : SignedTernaryTree.BranchNode T) :
    ternaryNodeHeapIndex T (SignedTernaryTree.leftChild b) =
      eytzingerChild 3 (ternaryNodeHeapIndex T (Sum.inl b)) 0 := by
  rw [ternaryNodeHeapIndex_def, ternaryNodePath_leftChild,
    eytzingerPathIndex_append_singleton, ← ternaryNodeHeapIndex_def]

/-- `midChild b` receives ternary Eytzinger index `eytzingerChild 3 idx 1`. -/
theorem ternaryNodeHeapIndex_midChild (T : SignedTernaryTree.TernaryTree)
    (b : SignedTernaryTree.BranchNode T) :
    ternaryNodeHeapIndex T (SignedTernaryTree.midChild b) =
      eytzingerChild 3 (ternaryNodeHeapIndex T (Sum.inl b)) 1 := by
  rw [ternaryNodeHeapIndex_def, ternaryNodePath_midChild,
    eytzingerPathIndex_append_singleton, ← ternaryNodeHeapIndex_def]

/-- `rightChild b` receives ternary Eytzinger index `eytzingerChild 3 idx 2`. -/
theorem ternaryNodeHeapIndex_rightChild (T : SignedTernaryTree.TernaryTree)
    (b : SignedTernaryTree.BranchNode T) :
    ternaryNodeHeapIndex T (SignedTernaryTree.rightChild b) =
      eytzingerChild 3 (ternaryNodeHeapIndex T (Sum.inl b)) 2 := by
  rw [ternaryNodeHeapIndex_def, ternaryNodePath_rightChild,
    eytzingerPathIndex_append_singleton, ← ternaryNodeHeapIndex_def]

/-- Arithmetic form of `ternaryNodeHeapIndex_leftChild`: `3 * idx + 1`. -/
theorem ternaryNodeHeapIndex_leftChild_eq (T : SignedTernaryTree.TernaryTree)
    (b : SignedTernaryTree.BranchNode T) :
    ternaryNodeHeapIndex T (SignedTernaryTree.leftChild b) =
      3 * ternaryNodeHeapIndex T (Sum.inl b) + 1 := by
  rw [ternaryNodeHeapIndex_leftChild, eytzingerChild_def]; simp

/-- Arithmetic form of `ternaryNodeHeapIndex_midChild`: `3 * idx + 2`. -/
theorem ternaryNodeHeapIndex_midChild_eq (T : SignedTernaryTree.TernaryTree)
    (b : SignedTernaryTree.BranchNode T) :
    ternaryNodeHeapIndex T (SignedTernaryTree.midChild b) =
      3 * ternaryNodeHeapIndex T (Sum.inl b) + 2 := by
  rw [ternaryNodeHeapIndex_midChild, eytzingerChild_def]; simp

/-- Arithmetic form of `ternaryNodeHeapIndex_rightChild`: `3 * idx + 3`. -/
theorem ternaryNodeHeapIndex_rightChild_eq (T : SignedTernaryTree.TernaryTree)
    (b : SignedTernaryTree.BranchNode T) :
    ternaryNodeHeapIndex T (SignedTernaryTree.rightChild b) =
      3 * ternaryNodeHeapIndex T (Sum.inl b) + 3 := by
  rw [ternaryNodeHeapIndex_rightChild, eytzingerChild_def]; simp

/-- `eytzingerParent 3` recovers the parent index from `leftChild b`. -/
@[simp] theorem eytzingerParent_ternaryNodeHeapIndex_leftChild (T : SignedTernaryTree.TernaryTree)
    (b : SignedTernaryTree.BranchNode T) :
    eytzingerParent 3 (ternaryNodeHeapIndex T (SignedTernaryTree.leftChild b)) =
      ternaryNodeHeapIndex T (Sum.inl b) := by
  rw [ternaryNodeHeapIndex_leftChild, eytzingerParent_child]

/-- `eytzingerParent 3` recovers the parent index from `midChild b`. -/
@[simp] theorem eytzingerParent_ternaryNodeHeapIndex_midChild (T : SignedTernaryTree.TernaryTree)
    (b : SignedTernaryTree.BranchNode T) :
    eytzingerParent 3 (ternaryNodeHeapIndex T (SignedTernaryTree.midChild b)) =
      ternaryNodeHeapIndex T (Sum.inl b) := by
  rw [ternaryNodeHeapIndex_midChild, eytzingerParent_child]

/-- `eytzingerParent 3` recovers the parent index from `rightChild b`. -/
@[simp] theorem eytzingerParent_ternaryNodeHeapIndex_rightChild (T : SignedTernaryTree.TernaryTree)
    (b : SignedTernaryTree.BranchNode T) :
    eytzingerParent 3 (ternaryNodeHeapIndex T (SignedTernaryTree.rightChild b)) =
      ternaryNodeHeapIndex T (Sum.inl b) := by
  rw [ternaryNodeHeapIndex_rightChild, eytzingerParent_child]

/-- For every parent-child edge `IsChild u v`, `eytzingerParent 3` recovers the parent index. -/
theorem eytzingerParent_ternaryNodeHeapIndex_of_isChild {T : SignedTernaryTree.TernaryTree}
    {u v : SignedTernaryTree.Node T} (h : SignedTernaryTree.IsChild u v) :
    eytzingerParent 3 (ternaryNodeHeapIndex T v) = ternaryNodeHeapIndex T u := by
  rw [SignedTernaryTree.isChild_iff] at h
  rcases h with ⟨b, rfl, rfl | rfl | rfl⟩
  · exact eytzingerParent_ternaryNodeHeapIndex_leftChild T b
  · exact eytzingerParent_ternaryNodeHeapIndex_midChild T b
  · exact eytzingerParent_ternaryNodeHeapIndex_rightChild T b

/-- Distinct nodes of a full ternary tree map to distinct ternary Eytzinger heap indices. -/
theorem ternaryNodeHeapIndex_injective (T : SignedTernaryTree.TernaryTree) :
    Function.Injective (ternaryNodeHeapIndex T) := fun _ _ h ↦
  ternaryNodePath_injective T ((eytzingerPathEquiv (d := 3) (by decide)).injective h)

/-! ## Section 5: Non-Vacuity Witness -/

/-- Concrete non-vacuity witness demonstrating a valid `1`-leaf-bounded height-`2` spatial
$k$-$d$ tree on four distinct points in `ℝ^2`, its `Data.buildKDTree` balance bound, an
order-`2` full ternary tree with exact Knuth LCRS round-trip and size preservation, and
$d$-ary Eytzinger indexing for `d = 2` and `d = 3`. -/
private theorem spatialKDTree_ternaryLayout_nonvacuous :
    ∃ (pts : Fin 4 → EuclideanSpace ℝ (Fin 2)) (t : Data.SpatialKDTree 2 (Fin 4))
      (T : SignedTernaryTree.TernaryTree),
      Function.Injective pts ∧ t.IsValid pts ∧ IsLeafBounded 1 t ∧
      t.height = 2 ∧ kdLeafCount t = 4 ∧ kdNodeCount t = 7 ∧
      kdTreeHeapSubtree t 0 = some t ∧ kdTreeHeapSubtree t 3 = some (.leaf [0]) ∧
      kdTreeHeapSubtree t 6 = some (.leaf [3]) ∧
      (Data.buildKDTree pts (List.finRange 4)).height ≤ Nat.clog 2 4 ∧
      T.order = 2 ∧ T.leafCount = 5 ∧ T.nodeCount = 7 ∧
      IsTernaryLCRS (ternaryToBinaryLeftChild T) ∧
      binaryToTernary? (ternaryToBinaryLeftChild T) = some T ∧
      (ternaryToBinaryLeftChild T).numNodes = 7 ∧
      eytzingerParent 2 (eytzingerChild 2 1 1) = 1 ∧
      eytzingerParent 3 (eytzingerChild 3 1 2) = 1 := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  let p3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 5]
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![p0, p1, p2, p3]
  let tL : Data.SpatialKDTree 2 (Fin 4) := .split 1 1 (.leaf [0]) (.leaf [1])
  let tR : Data.SpatialKDTree 2 (Fin 4) := .split 1 2 (.leaf [2]) (.leaf [3])
  let t : Data.SpatialKDTree 2 (Fin 4) := .split 0 2 tL tR
  let T : SignedTernaryTree.TernaryTree := .branch (.branch .leaf .leaf .leaf) .leaf .leaf
  have hord : T.order = 2 := by
    simp [T, SignedTernaryTree.TernaryTree.order_branch, SignedTernaryTree.TernaryTree.order_leaf]
  refine ⟨pts, t, T, ?_, ?_, by simp [t, tL, tR], by simp [t, tL, tR], by simp [t, tL, tR],
    by simp [t, tL, tR], by simp, ?_, ?_, ?_, hord,
    by rw [ternaryTree_leafEqTwoNodeAddOne_simp, hord], by rw [T.nodeCount_eq, hord],
    isTernaryLCRS_ternaryToBinaryLeftChild T, binaryToTernary?_ternaryToBinaryLeftChild T,
    by rw [ternaryToBinaryLeftChild_numNodes_eq_threeMulOrder_add_one, hord],
    kdTree_heapArrayIndex_parentChild_simp 1 1, eytzingerParent_child 3 1 2⟩
  · intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp [pts, p0, p1, p2, p3] at h0 h1 ⊢
  · rw [Data.SpatialKDTree.isValid_split]
    refine ⟨fun _ h ↦ ?_, fun _ h ↦ ?_, ?_, ?_⟩
    · simp only [tL, Data.SpatialKDTree.indices_split, Data.SpatialKDTree.indices_leaf,
        List.mem_append, List.mem_singleton] at h
      rcases h with rfl | rfl <;> norm_num [pts, p0, p1]
    · simp only [tR, Data.SpatialKDTree.indices_split, Data.SpatialKDTree.indices_leaf,
        List.mem_append, List.mem_singleton] at h
      rcases h with rfl | rfl <;> norm_num [pts, p2, p3]
    · rw [Data.SpatialKDTree.isValid_split]
      exact ⟨fun _ h ↦ by
          rw [Data.SpatialKDTree.indices_leaf, List.mem_singleton] at h; subst h; norm_num [pts,
            p0],
        fun _ h ↦ by
          rw [Data.SpatialKDTree.indices_leaf, List.mem_singleton] at h; subst h; norm_num [pts,
            p1],
        by simp, by simp⟩
    · rw [Data.SpatialKDTree.isValid_split]
      exact ⟨fun _ h ↦ by
          rw [Data.SpatialKDTree.indices_leaf, List.mem_singleton] at h; subst h; norm_num [pts,
            p2],
        fun _ h ↦ by
          rw [Data.SpatialKDTree.indices_leaf, List.mem_singleton] at h; subst h; norm_num [pts,
            p3],
        by simp, by simp⟩
  · have h1 : kdTreeHeapSubtree t 1 = some tL := by
      simpa [eytzingerChild_def] using kdTreeHeapSubtree_child_zero (kdTreeHeapSubtree_zero t)
    simpa [eytzingerChild_def] using kdTreeHeapSubtree_child_zero h1
  · have h2 : kdTreeHeapSubtree t 2 = some tR := by
      simpa [eytzingerChild_def] using kdTreeHeapSubtree_child_one (kdTreeHeapSubtree_zero t)
    simpa [eytzingerChild_def] using kdTreeHeapSubtree_child_one h2
  · have hbal := (spatialKDTree_heightBalance_indexCard pts (List.finRange 4)).1
    have hlen := (spatialKDTree_heightBalance_indexCard pts (List.finRange 4)).2.1
    rw [hlen, List.length_finRange] at hbal; exact hbal

end PaperLib.Data.TreeAutSiloInterop

end
