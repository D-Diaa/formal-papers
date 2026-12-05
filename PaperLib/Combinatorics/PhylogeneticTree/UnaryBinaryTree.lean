/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Tree.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unary-Binary Ordered Rooted Trees

This module develops ordered rooted unary-binary trees (`UnaryBinaryTree`), their structural
measures, path-addressed vertex sets (`UnaryBinaryTree.Node`, `UnaryBinaryTree.LeafNode`),
ancestor partial order and incomparability finsets, left-to-right leaf listings and leftmost leaves,
subtree embeddings, the canonical equivalence between Mathlib's `BinaryTree Unit` and binary
`UnaryBinaryTree`s, special binary tree families (`caterpillar`, `complete`, `IsBalanced`), and the
Boustrophedon minimum-split logarithmic upper bound.

## Main declarations

* `UnaryBinaryTree`: inductive type of ordered rooted trees whose internal vertices have out-degree
  `1` (`unary`) or `2` (`binary`), with leaves `leaf`.
* `UnaryBinaryTree.numLeaves`, `UnaryBinaryTree.numUnary`, `UnaryBinaryTree.numBinary`,
  `UnaryBinaryTree.numInternal`, `UnaryBinaryTree.totalNodes`, `UnaryBinaryTree.height`,
  `UnaryBinaryTree.IsBinary`: structural invariants and their arithmetic identities
  (`numLeaves_eq_numBinary_add_one`, `totalNodes_eq_two_mul_numLeaves_sub_one_add_numUnary`).
* `UnaryBinaryTree.Step`, `UnaryBinaryTree.validPath`, `UnaryBinaryTree.Node`,
  `UnaryBinaryTree.LeafNode`: path-indexed vertex and leaf sets with constructive `Fintype`
  instances and exact cardinalities (`card_node`, `card_leafNode`).
* `UnaryBinaryTree.Node.root`, `UnaryBinaryTree.Node.subtree`, `UnaryBinaryTree.Node.isLeaf`,
  `UnaryBinaryTree.Node.isUnary`, `UnaryBinaryTree.Node.isBinary`,
  `UnaryBinaryTree.Node.unaryChild`, `UnaryBinaryTree.Node.leftChild`,
  `UnaryBinaryTree.Node.rightChild`, `UnaryBinaryTree.Node.parent?`: local tree navigation.
* `UnaryBinaryTree.IsAncestor`, `UnaryBinaryTree.IsProperAncestor`, `UnaryBinaryTree.Incomparable`,
  `UnaryBinaryTree.incompFinset`: prefix ancestor partial order and incomparability finsets.
* `UnaryBinaryTree.Node.leafList`, `UnaryBinaryTree.Node.leftmostLeaf`,
  `UnaryBinaryTree.Node.ofSubtree`: left-to-right DFS leaf listings, leftmost leaves, and subtree
  vertex embeddings.
* `BinaryTree.toUnaryBinaryTree`, `BinaryTree.equivBinaryUnaryBinary`: canonical embedding and
  equivalence identifying `BinaryTree Unit` with `{ t : UnaryBinaryTree // t.IsBinary }`.
* `BinaryTree.caterpillar`, `BinaryTree.complete`, `BinaryTree.IsBalanced`,
  `BinaryTree.eq_complete_of_isBalanced_of_numLeaves_eq_two_pow`: caterpillar and complete binary
  trees, leaf-balanced trees, and uniqueness of balanced trees of power-of-two size.
* `BinaryTree.minSplitSum`, `BinaryTree.minSplitSum_le_numLeaves_mul_logb`: sum of smaller subtree
  leaf counts over internal vertices and its `n log₂ n` upper bound.
-/

@[expose] public section

open scoped BinaryTree

/-- Ordered rooted trees whose vertices have `0` (`leaf`), `1` (`unary`), or `2` (`binary`)
ordered children. -/
inductive UnaryBinaryTree : Type
  | leaf : UnaryBinaryTree
  | unary (child : UnaryBinaryTree) : UnaryBinaryTree
  | binary (left right : UnaryBinaryTree) : UnaryBinaryTree
  deriving DecidableEq, Repr

namespace UnaryBinaryTree

/-! ### Basic instances and structural measures -/

/-- Default unary-binary tree given by a single leaf. -/
instance instInhabited : Inhabited UnaryBinaryTree := ⟨.leaf⟩

/-- `UnaryBinaryTree` is nonempty, witnessed by `leaf`. -/
instance instNonempty : Nonempty UnaryBinaryTree := ⟨.leaf⟩

/-- `UnaryBinaryTree` has at least two distinct trees (`leaf` and `unary leaf`). -/
instance instNontrivial : Nontrivial UnaryBinaryTree := ⟨⟨.leaf, .unary .leaf, by decide⟩⟩

/-- Number of leaves of a unary-binary tree. -/
def numLeaves : UnaryBinaryTree → ℕ
  | .leaf => 1
  | .unary c => c.numLeaves
  | .binary l r => l.numLeaves + r.numLeaves

@[simp, grind =] theorem numLeaves_leaf : numLeaves .leaf = 1 := rfl

@[simp, grind =] theorem numLeaves_unary (c : UnaryBinaryTree) :
    (unary c).numLeaves = c.numLeaves := rfl

@[simp, grind =] theorem numLeaves_binary (l r : UnaryBinaryTree) :
    (binary l r).numLeaves = l.numLeaves + r.numLeaves := rfl

/-- Number of unary internal nodes of a unary-binary tree. -/
def numUnary : UnaryBinaryTree → ℕ
  | .leaf => 0
  | .unary c => c.numUnary + 1
  | .binary l r => l.numUnary + r.numUnary

@[simp, grind =] theorem numUnary_leaf : numUnary .leaf = 0 := rfl

@[simp, grind =] theorem numUnary_unary (c : UnaryBinaryTree) :
    (unary c).numUnary = c.numUnary + 1 := rfl

@[simp, grind =] theorem numUnary_binary (l r : UnaryBinaryTree) :
    (binary l r).numUnary = l.numUnary + r.numUnary := rfl

/-- Number of binary internal nodes of a unary-binary tree. -/
def numBinary : UnaryBinaryTree → ℕ
  | .leaf => 0
  | .unary c => c.numBinary
  | .binary l r => l.numBinary + r.numBinary + 1

@[simp, grind =] theorem numBinary_leaf : numBinary .leaf = 0 := rfl

@[simp, grind =] theorem numBinary_unary (c : UnaryBinaryTree) :
    (unary c).numBinary = c.numBinary := rfl

@[simp, grind =] theorem numBinary_binary (l r : UnaryBinaryTree) :
    (binary l r).numBinary = l.numBinary + r.numBinary + 1 := rfl

/-- Total number of internal (unary or binary) nodes of a unary-binary tree. -/
def numInternal : UnaryBinaryTree → ℕ
  | .leaf => 0
  | .unary c => c.numInternal + 1
  | .binary l r => l.numInternal + r.numInternal + 1

@[simp, grind =] theorem numInternal_leaf : numInternal .leaf = 0 := rfl

@[simp, grind =] theorem numInternal_unary (c : UnaryBinaryTree) :
    (unary c).numInternal = c.numInternal + 1 := rfl

@[simp, grind =] theorem numInternal_binary (l r : UnaryBinaryTree) :
    (binary l r).numInternal = l.numInternal + r.numInternal + 1 := rfl

/-- Total number of vertices (leaves and internal nodes) of a unary-binary tree. -/
def totalNodes : UnaryBinaryTree → ℕ
  | .leaf => 1
  | .unary c => c.totalNodes + 1
  | .binary l r => l.totalNodes + r.totalNodes + 1

@[simp, grind =] theorem totalNodes_leaf : totalNodes .leaf = 1 := rfl

@[simp, grind =] theorem totalNodes_unary (c : UnaryBinaryTree) :
    (unary c).totalNodes = c.totalNodes + 1 := rfl

@[simp, grind =] theorem totalNodes_binary (l r : UnaryBinaryTree) :
    (binary l r).totalNodes = l.totalNodes + r.totalNodes + 1 := rfl

/-- Height (maximum root-to-leaf path length) of a unary-binary tree. -/
def height : UnaryBinaryTree → ℕ
  | .leaf => 0
  | .unary c => c.height + 1
  | .binary l r => max l.height r.height + 1

@[simp, grind =] theorem height_leaf : height .leaf = 0 := rfl

@[simp, grind =] theorem height_unary (c : UnaryBinaryTree) :
    (unary c).height = c.height + 1 := rfl

@[simp, grind =] theorem height_binary (l r : UnaryBinaryTree) :
    (binary l r).height = max l.height r.height + 1 := rfl

/-- A unary-binary tree is binary if it contains no unary nodes. -/
def IsBinary (t : UnaryBinaryTree) : Prop := t.numUnary = 0

theorem isBinary_def (t : UnaryBinaryTree) : t.IsBinary ↔ t.numUnary = 0 := Iff.rfl

/-- Decidability of `UnaryBinaryTree.IsBinary`. -/
instance instDecidablePredIsBinary : DecidablePred IsBinary := fun t ↦
  inferInstanceAs (Decidable (t.numUnary = 0))

@[simp, grind =] theorem isBinary_iff (t : UnaryBinaryTree) :
    t.IsBinary ↔ t.numUnary = 0 := Iff.rfl

theorem isBinary_leaf : IsBinary .leaf := rfl

theorem not_isBinary_unary (c : UnaryBinaryTree) : ¬ (unary c).IsBinary := by
  simp [isBinary_iff]

@[grind =] theorem isBinary_binary_iff (l r : UnaryBinaryTree) :
    (binary l r).IsBinary ↔ l.IsBinary ∧ r.IsBinary := by simp [isBinary_iff]

/-- Every unary-binary tree has at least one leaf. -/
theorem numLeaves_pos (t : UnaryBinaryTree) : 0 < t.numLeaves := by
  induction t with | leaf => simp | unary _ ih => simpa using ih | binary _ _ _ _ => simp; omega

/-- Every unary-binary tree has at least one vertex. -/
theorem totalNodes_pos (t : UnaryBinaryTree) : 0 < t.totalNodes := by cases t <;> simp

/-- The number of internal nodes equals the sum of unary and binary node counts. -/
theorem numInternal_eq_add (t : UnaryBinaryTree) :
    t.numInternal = t.numUnary + t.numBinary := by
  induction t with
  | leaf => simp | unary _ ih => simp [ih]; omega | binary _ _ ihl ihr => simp [ihl, ihr]; omega

/-- The total vertex count equals the sum of leaf and internal vertex counts. -/
theorem totalNodes_eq_add (t : UnaryBinaryTree) :
    t.totalNodes = t.numLeaves + t.numInternal := by
  induction t with
  | leaf => simp | unary _ ih => simp [ih]; omega | binary _ _ ihl ihr => simp [ihl, ihr]; omega

/-- In any unary-binary tree, the number of leaves exceeds the number of binary nodes by `1`. -/
theorem numLeaves_eq_numBinary_add_one (t : UnaryBinaryTree) :
    t.numLeaves = t.numBinary + 1 := by
  induction t with
  | leaf => simp | unary _ ih => simpa using ih | binary _ _ ihl ihr => simp [ihl, ihr]; omega

/-- The total vertex count of a unary-binary tree is `2 * numLeaves - 1 + numUnary`. -/
theorem totalNodes_eq_two_mul_numLeaves_sub_one_add_numUnary (t : UnaryBinaryTree) :
    t.totalNodes = 2 * t.numLeaves - 1 + t.numUnary := by
  have h1 := t.totalNodes_eq_add
  have h2 := t.numInternal_eq_add
  have h3 := t.numLeaves_eq_numBinary_add_one
  omega

/-- Positive witness: `binary leaf leaf` is binary. -/
theorem isBinary_binary_leaf_leaf : (binary .leaf .leaf).IsBinary := by simp

/-- Negative witness: `binary (unary leaf) leaf` is not binary. -/
theorem not_isBinary_binary_unary_leaf : ¬ (binary (unary .leaf) .leaf).IsBinary := by simp

/-! ### Node paths and vertex sets -/

/-- A single step descending from a parent vertex to one of its children in a unary-binary tree. -/
inductive Step : Type
  | unary : Step
  | left : Step
  | right : Step
  deriving DecidableEq, Repr

/-- Boolean predicate checking whether a list of steps is a valid root-to-node path in `t`. -/
def validPath : UnaryBinaryTree → List Step → Bool
  | _, [] => true
  | .unary c, .unary :: p => c.validPath p
  | .binary l _, .left :: p => l.validPath p
  | .binary _ r, .right :: p => r.validPath p
  | _, _ :: _ => false

@[simp, grind =] theorem validPath_nil (t : UnaryBinaryTree) : t.validPath [] = true := by
  cases t <;> rfl

@[simp, grind =] theorem validPath_leaf_cons (s : Step) (p : List Step) :
    validPath .leaf (s :: p) = false := by cases s <;> rfl

@[simp, grind =] theorem validPath_unary_cons_unary (c : UnaryBinaryTree) (p : List Step) :
    (unary c).validPath (.unary :: p) = c.validPath p := rfl

@[simp, grind =] theorem validPath_unary_cons_left (c : UnaryBinaryTree) (p : List Step) :
    (unary c).validPath (.left :: p) = false := rfl

@[simp, grind =] theorem validPath_unary_cons_right (c : UnaryBinaryTree) (p : List Step) :
    (unary c).validPath (.right :: p) = false := rfl

@[simp, grind =] theorem validPath_binary_cons_unary (l r : UnaryBinaryTree) (p : List Step) :
    (binary l r).validPath (.unary :: p) = false := rfl

@[simp, grind =] theorem validPath_binary_cons_left (l r : UnaryBinaryTree) (p : List Step) :
    (binary l r).validPath (.left :: p) = l.validPath p := rfl

@[simp, grind =] theorem validPath_binary_cons_right (l r : UnaryBinaryTree) (p : List Step) :
    (binary l r).validPath (.right :: p) = r.validPath p := rfl

/-- The subtree reached by following a list of steps in `t` (defaulting to `leaf` on invalid
paths). -/
def subtreeAt : UnaryBinaryTree → List Step → UnaryBinaryTree
  | t, [] => t
  | .unary c, .unary :: p => c.subtreeAt p
  | .binary l _, .left :: p => l.subtreeAt p
  | .binary _ r, .right :: p => r.subtreeAt p
  | _, _ :: _ => .leaf

@[simp, grind =] theorem subtreeAt_nil (t : UnaryBinaryTree) : t.subtreeAt [] = t := by
  cases t <;> rfl

@[simp, grind =] theorem subtreeAt_unary_cons_unary (c : UnaryBinaryTree) (p : List Step) :
    (unary c).subtreeAt (.unary :: p) = c.subtreeAt p := rfl

@[simp, grind =] theorem subtreeAt_binary_cons_left (l r : UnaryBinaryTree) (p : List Step) :
    (binary l r).subtreeAt (.left :: p) = l.subtreeAt p := rfl

@[simp, grind =] theorem subtreeAt_binary_cons_right (l r : UnaryBinaryTree) (p : List Step) :
    (binary l r).subtreeAt (.right :: p) = r.subtreeAt p := rfl

/-- Validity of a concatenated path factors through validity in the intermediate subtree. -/
theorem validPath_append {t : UnaryBinaryTree} {p q : List Step} (hp : t.validPath p = true) :
    t.validPath (p ++ q) = (t.subtreeAt p).validPath q := by
  induction p generalizing t with
  | nil => simp
  | cons s _ ih => cases t <;> cases s <;> first | exact ih hp | simp at hp

/-- Following a concatenated valid path reaches the nested subtree. -/
theorem subtreeAt_append {t : UnaryBinaryTree} {p q : List Step} (hp : t.validPath p = true) :
    t.subtreeAt (p ++ q) = (t.subtreeAt p).subtreeAt q := by
  induction p generalizing t with
  | nil => simp
  | cons s _ ih => cases t <;> cases s <;> first | exact ih hp | simp at hp

/-- Any prefix of a valid path is valid. -/
theorem validPath_of_prefix {t : UnaryBinaryTree} {p q : List Step}
    (hpq : p <+: q) (hq : t.validPath q = true) : t.validPath p = true := by
  rcases hpq with ⟨r, rfl⟩
  induction p generalizing t with
  | nil => simp
  | cons s _ ih => cases t <;> cases s <;> first | exact ih hq | simp at hq

/-- The type of vertices of a unary-binary tree `t`, represented as valid root-to-node paths. -/
def Node (t : UnaryBinaryTree) : Type := { p : List Step // t.validPath p = true }

namespace Node

/-- Extensionality for vertices of `t`: equality is determined by underlying paths. -/
@[ext] theorem ext {t : UnaryBinaryTree} {u v : t.Node} (h : u.1 = v.1) : u = v := Subtype.ext h

/-- Decidable equality on `UnaryBinaryTree.Node`. -/
instance instDecidableEq (t : UnaryBinaryTree) : DecidableEq t.Node :=
  inferInstanceAs (DecidableEq { p : List Step // t.validPath p = true })

/-- The root vertex of `t`, addressed by the empty path. -/
def root (t : UnaryBinaryTree) : t.Node := ⟨[], t.validPath_nil⟩

theorem root_def (t : UnaryBinaryTree) : root t = ⟨[], t.validPath_nil⟩ := rfl

@[simp, grind =] theorem root_val (t : UnaryBinaryTree) : (root t).1 = [] := rfl

/-- `Node t` is inhabited by the root vertex. -/
instance instInhabited (t : UnaryBinaryTree) : Inhabited t.Node := ⟨root t⟩

/-- `Node t` is nonempty, witnessed by the root vertex. -/
instance instNonempty (t : UnaryBinaryTree) : Nonempty t.Node := ⟨root t⟩

/-- The subtree of `t` rooted at vertex `u`. -/
def subtree {t : UnaryBinaryTree} (u : t.Node) : UnaryBinaryTree := t.subtreeAt u.1

theorem subtree_def {t : UnaryBinaryTree} (u : t.Node) : u.subtree = t.subtreeAt u.1 := rfl

@[simp, grind =] theorem subtree_root (t : UnaryBinaryTree) : (root t).subtree = t := by
  simp [subtree_def]

/-- Predicate asserting that vertex `u` is a leaf of `t`. -/
def isLeaf {t : UnaryBinaryTree} (u : t.Node) : Prop := u.subtree = .leaf

theorem isLeaf_def {t : UnaryBinaryTree} (u : t.Node) : u.isLeaf ↔ u.subtree = .leaf := Iff.rfl

@[simp, grind =] theorem isLeaf_iff {t : UnaryBinaryTree} (u : t.Node) :
    u.isLeaf ↔ u.subtree = .leaf := Iff.rfl

/-- Decidability of `Node.isLeaf`. -/
instance instDecidablePredIsLeaf {t : UnaryBinaryTree} : DecidablePred (isLeaf (t := t)) :=
  fun u ↦ inferInstanceAs (Decidable (u.subtree = .leaf))

/-- Predicate asserting that vertex `u` is a unary internal vertex of `t`. -/
def isUnary {t : UnaryBinaryTree} (u : t.Node) : Prop :=
  match u.subtree with | .unary _ => True | _ => False

theorem isUnary_def {t : UnaryBinaryTree} (u : t.Node) :
    u.isUnary ↔ ∃ c, u.subtree = .unary c := by unfold isUnary; cases u.subtree <;> simp

@[simp, grind =] theorem isUnary_iff {t : UnaryBinaryTree} (u : t.Node) :
    u.isUnary ↔ ∃ c, u.subtree = .unary c := isUnary_def u

/-- Decidability of `Node.isUnary`. -/
instance instDecidablePredIsUnary {t : UnaryBinaryTree} : DecidablePred (isUnary (t := t)) :=
  fun u ↦ by unfold isUnary; cases u.subtree <;> exact inferInstance

/-- Predicate asserting that vertex `u` is a binary internal vertex of `t`. -/
def isBinary {t : UnaryBinaryTree} (u : t.Node) : Prop :=
  match u.subtree with | .binary _ _ => True | _ => False

theorem isBinary_def {t : UnaryBinaryTree} (u : t.Node) :
    u.isBinary ↔ ∃ l r, u.subtree = .binary l r := by unfold isBinary; cases u.subtree <;> simp

@[simp, grind =] theorem isBinary_iff {t : UnaryBinaryTree} (u : t.Node) :
    u.isBinary ↔ ∃ l r, u.subtree = .binary l r := isBinary_def u

/-- Decidability of `Node.isBinary`. -/
instance instDecidablePredIsBinary {t : UnaryBinaryTree} : DecidablePred (isBinary (t := t)) :=
  fun u ↦ by unfold isBinary; cases u.subtree <;> exact inferInstance

/-- Every vertex is a leaf, a unary node, or a binary node. -/
theorem isLeaf_or_isUnary_or_isBinary {t : UnaryBinaryTree} (u : t.Node) :
    u.isLeaf ∨ u.isUnary ∨ u.isBinary := by
  cases h : u.subtree with
  | leaf => exact Or.inl h
  | unary c => exact Or.inr (Or.inl ((isUnary_iff u).2 ⟨c, h⟩))
  | binary l r => exact Or.inr (Or.inr ((isBinary_iff u).2 ⟨l, r, h⟩))

/-- The unique child of a unary vertex `u`. -/
def unaryChild {t : UnaryBinaryTree} (u : t.Node) (hu : u.isUnary) : t.Node :=
  ⟨u.1 ++ [.unary], by
    rcases (isUnary_iff u).1 hu with ⟨c, hc⟩
    rw [validPath_append u.2, ← subtree_def, hc]; simp⟩

@[simp, grind =] theorem unaryChild_val {t : UnaryBinaryTree} (u : t.Node) (hu : u.isUnary) :
    (u.unaryChild hu).1 = u.1 ++ [.unary] := rfl

theorem subtree_unaryChild {t : UnaryBinaryTree} {u : t.Node} {c : UnaryBinaryTree}
    (hc : u.subtree = .unary c) (hu : u.isUnary := (isUnary_iff u).2 ⟨c, hc⟩) :
    (u.unaryChild hu).subtree = c := by
  rw [subtree_def, unaryChild_val, subtreeAt_append u.2, ← subtree_def, hc]; simp

/-- The left child of a binary vertex `u`. -/
def leftChild {t : UnaryBinaryTree} (u : t.Node) (hu : u.isBinary) : t.Node :=
  ⟨u.1 ++ [.left], by
    rcases (isBinary_iff u).1 hu with ⟨l, r, hlr⟩
    rw [validPath_append u.2, ← subtree_def, hlr]; simp⟩

@[simp, grind =] theorem leftChild_val {t : UnaryBinaryTree} (u : t.Node) (hu : u.isBinary) :
    (u.leftChild hu).1 = u.1 ++ [.left] := rfl

theorem subtree_leftChild {t : UnaryBinaryTree} {u : t.Node} {l r : UnaryBinaryTree}
    (hlr : u.subtree = .binary l r) (hu : u.isBinary := (isBinary_iff u).2 ⟨l, r, hlr⟩) :
    (u.leftChild hu).subtree = l := by
  rw [subtree_def, leftChild_val, subtreeAt_append u.2, ← subtree_def, hlr]; simp

/-- The right child of a binary vertex `u`. -/
def rightChild {t : UnaryBinaryTree} (u : t.Node) (hu : u.isBinary) : t.Node :=
  ⟨u.1 ++ [.right], by
    rcases (isBinary_iff u).1 hu with ⟨l, r, hlr⟩
    rw [validPath_append u.2, ← subtree_def, hlr]; simp⟩

@[simp, grind =] theorem rightChild_val {t : UnaryBinaryTree} (u : t.Node) (hu : u.isBinary) :
    (u.rightChild hu).1 = u.1 ++ [.right] := rfl

theorem subtree_rightChild {t : UnaryBinaryTree} {u : t.Node} {l r : UnaryBinaryTree}
    (hlr : u.subtree = .binary l r) (hu : u.isBinary := (isBinary_iff u).2 ⟨l, r, hlr⟩) :
    (u.rightChild hu).subtree = r := by
  rw [subtree_def, rightChild_val, subtreeAt_append u.2, ← subtree_def, hlr]; simp

/-- The parent vertex of `u`, or `none` if `u` is the root. -/
def parent? {t : UnaryBinaryTree} (u : t.Node) : Option t.Node :=
  if u.1 = [] then none
  else some ⟨u.1.dropLast, validPath_of_prefix (List.dropLast_prefix u.1) u.2⟩

theorem parent?_def {t : UnaryBinaryTree} (u : t.Node) :
    u.parent? =
      if u.1 = [] then none
      else some ⟨u.1.dropLast, validPath_of_prefix (List.dropLast_prefix u.1) u.2⟩ := rfl

@[simp, grind =] theorem parent?_root (t : UnaryBinaryTree) : (root t).parent? = none := rfl

private theorem parent?_of_val_append_singleton {t : UnaryBinaryTree} {u v : t.Node} {s : Step}
    (hv : v.1 = u.1 ++ [s]) : v.parent? = some u := by
  rw [parent?_def, ite_eq_right_iff.2 fun h ↦ by simp [hv] at h]
  congr 1; apply Node.ext; simp [hv]

@[simp, grind =] theorem parent?_unaryChild {t : UnaryBinaryTree} (u : t.Node) (hu : u.isUnary) :
    (u.unaryChild hu).parent? = some u := parent?_of_val_append_singleton (unaryChild_val u hu)

@[simp, grind =] theorem parent?_leftChild {t : UnaryBinaryTree} (u : t.Node) (hu : u.isBinary) :
    (u.leftChild hu).parent? = some u := parent?_of_val_append_singleton (leftChild_val u hu)

@[simp, grind =] theorem parent?_rightChild {t : UnaryBinaryTree} (u : t.Node) (hu : u.isBinary) :
    (u.rightChild hu).parent? = some u := parent?_of_val_append_singleton (rightChild_val u hu)

/-! ### Subtree embeddings -/

/-- Canonical embedding of the vertices of `u.subtree` into the vertices of `t` by path
concatenation. -/
def ofSubtree {t : UnaryBinaryTree} (u : t.Node) (w : u.subtree.Node) : t.Node :=
  ⟨u.1 ++ w.1, by rw [validPath_append u.2, ← subtree_def]; exact w.2⟩

theorem ofSubtree_def {t : UnaryBinaryTree} (u : t.Node) (w : u.subtree.Node) :
    u.ofSubtree w = ⟨u.1 ++ w.1, by rw [validPath_append u.2, ← subtree_def]; exact w.2⟩ := rfl

@[simp, grind =] theorem ofSubtree_val {t : UnaryBinaryTree} (u : t.Node) (w : u.subtree.Node) :
    (u.ofSubtree w).1 = u.1 ++ w.1 := rfl

@[simp, grind =] theorem ofSubtree_root {t : UnaryBinaryTree} (u : t.Node) :
    u.ofSubtree (root u.subtree) = u := by apply Node.ext; simp

/-- `Node.ofSubtree u` is injective. -/
theorem ofSubtree_injective {t : UnaryBinaryTree} (u : t.Node) :
    Function.Injective (ofSubtree u) := fun _ _ h ↦
  Node.ext (List.append_cancel_left (congrArg Subtype.val h))

@[simp, grind =] theorem subtree_ofSubtree {t : UnaryBinaryTree} (u : t.Node)
    (w : u.subtree.Node) : (u.ofSubtree w).subtree = w.subtree := by
  rw [subtree_def, ofSubtree_val, subtreeAt_append u.2, ← subtree_def, ← subtree_def]

@[grind =] theorem isLeaf_ofSubtree_iff {t : UnaryBinaryTree} (u : t.Node)
    (w : u.subtree.Node) : (u.ofSubtree w).isLeaf ↔ w.isLeaf := by simp [isLeaf_iff]

@[grind =] theorem isUnary_ofSubtree_iff {t : UnaryBinaryTree} (u : t.Node)
    (w : u.subtree.Node) : (u.ofSubtree w).isUnary ↔ w.isUnary := by simp [isUnary_iff]

@[grind =] theorem isBinary_ofSubtree_iff {t : UnaryBinaryTree} (u : t.Node)
    (w : u.subtree.Node) : (u.ofSubtree w).isBinary ↔ w.isBinary := by simp [isBinary_iff]

end Node

/-- Root vertex of `t`, exported on `UnaryBinaryTree` for dot notation `t.root`. -/
abbrev root (t : UnaryBinaryTree) : t.Node := Node.root t

/-! ### Prefix ancestor partial order and incomparability -/

/-- `IsAncestor u v` means the path of `u` is a prefix of the path of `v`. -/
def IsAncestor {t : UnaryBinaryTree} (u v : t.Node) : Prop := u.1 <+: v.1

theorem isAncestor_def {t : UnaryBinaryTree} (u v : t.Node) :
    IsAncestor u v ↔ u.1 <+: v.1 := Iff.rfl

@[simp, grind =] theorem isAncestor_iff {t : UnaryBinaryTree} (u v : t.Node) :
    IsAncestor u v ↔ u.1 <+: v.1 := Iff.rfl

/-- Decidability of `IsAncestor`. -/
instance instDecidableIsAncestor {t : UnaryBinaryTree} (u v : t.Node) :
    Decidable (IsAncestor u v) := inferInstanceAs (Decidable (u.1 <+: v.1))

/-- Reflexivity of `IsAncestor`. -/
theorem isAncestor_refl {t : UnaryBinaryTree} (u : t.Node) : IsAncestor u u := List.prefix_refl u.1

/-- Transitivity of `IsAncestor`. -/
theorem isAncestor_trans {t : UnaryBinaryTree} {u v w : t.Node}
    (huv : IsAncestor u v) (hvw : IsAncestor v w) : IsAncestor u w := List.IsPrefix.trans huv hvw

/-- Antisymmetry of `IsAncestor`. -/
theorem isAncestor_antisymm {t : UnaryBinaryTree} {u v : t.Node}
    (huv : IsAncestor u v) (hvu : IsAncestor v u) : u = v :=
  Node.ext (List.IsPrefix.eq_of_length huv (le_antisymm huv.length_le hvu.length_le))

/-- The root of `t` is an ancestor of every vertex of `t`. -/
theorem root_isAncestor {t : UnaryBinaryTree} (u : t.Node) : IsAncestor (Node.root t) u :=
  List.nil_prefix

/-- `IsProperAncestor u v` means `u` is a strict ancestor of `v`. -/
def IsProperAncestor {t : UnaryBinaryTree} (u v : t.Node) : Prop := IsAncestor u v ∧ u ≠ v

theorem isProperAncestor_def {t : UnaryBinaryTree} (u v : t.Node) :
    IsProperAncestor u v ↔ IsAncestor u v ∧ u ≠ v := Iff.rfl

@[simp, grind =] theorem isProperAncestor_iff {t : UnaryBinaryTree} (u v : t.Node) :
    IsProperAncestor u v ↔ IsAncestor u v ∧ u ≠ v := Iff.rfl

/-- Decidability of `IsProperAncestor`. -/
instance instDecidableIsProperAncestor {t : UnaryBinaryTree} (u v : t.Node) :
    Decidable (IsProperAncestor u v) := inferInstanceAs (Decidable (IsAncestor u v ∧ u ≠ v))

/-- Two vertices `u` and `v` are incomparable if neither is an ancestor of the other. -/
def Incomparable {t : UnaryBinaryTree} (u v : t.Node) : Prop :=
  ¬ IsAncestor u v ∧ ¬ IsAncestor v u

theorem incomparable_def {t : UnaryBinaryTree} (u v : t.Node) :
    Incomparable u v ↔ ¬ IsAncestor u v ∧ ¬ IsAncestor v u := Iff.rfl

@[simp, grind =] theorem incomparable_iff {t : UnaryBinaryTree} (u v : t.Node) :
    Incomparable u v ↔ ¬ IsAncestor u v ∧ ¬ IsAncestor v u := Iff.rfl

/-- Decidability of `Incomparable`. -/
instance instDecidableIncomparable {t : UnaryBinaryTree} (u v : t.Node) :
    Decidable (Incomparable u v) :=
  inferInstanceAs (Decidable (¬ IsAncestor u v ∧ ¬ IsAncestor v u))

/-- Symmetry of `Incomparable`. -/
theorem incomparable_symm {t : UnaryBinaryTree} {u v : t.Node} (h : Incomparable u v) :
    Incomparable v u := ⟨h.2, h.1⟩

/-- Irreflexivity of `Incomparable`. -/
theorem incomparable_irrefl {t : UnaryBinaryTree} (u : t.Node) : ¬ Incomparable u u :=
  fun h ↦ h.1 (isAncestor_refl u)

namespace Node

/-- Dot-notation projection for `UnaryBinaryTree.IsAncestor`. -/
abbrev IsAncestor {t : UnaryBinaryTree} (u v : t.Node) : Prop := UnaryBinaryTree.IsAncestor u v

/-- Dot-notation projection for `UnaryBinaryTree.IsProperAncestor`. -/
abbrev IsProperAncestor {t : UnaryBinaryTree} (u v : t.Node) : Prop :=
  UnaryBinaryTree.IsProperAncestor u v

/-- Dot-notation projection for `UnaryBinaryTree.Incomparable`. -/
abbrev Incomparable {t : UnaryBinaryTree} (u v : t.Node) : Prop := UnaryBinaryTree.Incomparable u v

export UnaryBinaryTree (isAncestor_def isAncestor_iff isAncestor_refl isAncestor_trans
  isAncestor_antisymm root_isAncestor isProperAncestor_def isProperAncestor_iff
  incomparable_def incomparable_iff incomparable_symm incomparable_irrefl)

@[grind =] theorem isAncestor_ofSubtree_iff {t : UnaryBinaryTree} (u : t.Node)
    (w₁ w₂ : u.subtree.Node) :
    UnaryBinaryTree.IsAncestor (u.ofSubtree w₁) (u.ofSubtree w₂) ↔
      UnaryBinaryTree.IsAncestor w₁ w₂ := by simp [isAncestor_iff]

/-- Every embedded vertex in `u.subtree` has `u` as an ancestor. -/
theorem isAncestor_ofSubtree {t : UnaryBinaryTree} (u : t.Node) (w : u.subtree.Node) :
    UnaryBinaryTree.IsAncestor u (u.ofSubtree w) := List.prefix_append u.1 w.1

@[grind =] theorem incomparable_ofSubtree_iff {t : UnaryBinaryTree} (u : t.Node)
    (w₁ w₂ : u.subtree.Node) :
    UnaryBinaryTree.Incomparable (u.ofSubtree w₁) (u.ofSubtree w₂) ↔
      UnaryBinaryTree.Incomparable w₁ w₂ := by simp [incomparable_iff]

end Node

/-! ### Constructive enumeration and finiteness of vertices and leaves -/

/-- Lift a vertex of `c` to `unary c` by prepending `Step.unary`. -/
def Node.liftUnary {c : UnaryBinaryTree} (u : c.Node) : (unary c).Node := ⟨.unary :: u.1, u.2⟩

@[simp, grind =] theorem Node.liftUnary_val {c : UnaryBinaryTree} (u : c.Node) :
    (u.liftUnary).1 = .unary :: u.1 := rfl

/-- Lift a vertex of `l` to `binary l r` by prepending `Step.left`. -/
def Node.liftLeft {l r : UnaryBinaryTree} (u : l.Node) : (binary l r).Node := ⟨.left :: u.1, u.2⟩

@[simp, grind =] theorem Node.liftLeft_val {l r : UnaryBinaryTree} (u : l.Node) :
    (Node.liftLeft (r := r) u).1 = .left :: u.1 := rfl

/-- Lift a vertex of `r` to `binary l r` by prepending `Step.right`. -/
def Node.liftRight {l r : UnaryBinaryTree} (u : r.Node) : (binary l r).Node := ⟨.right :: u.1, u.2⟩

@[simp, grind =] theorem Node.liftRight_val {l r : UnaryBinaryTree} (u : r.Node) :
    (Node.liftRight (l := l) u).1 = .right :: u.1 := rfl

private theorem liftUnary_injective {c : UnaryBinaryTree} :
    Function.Injective (Node.liftUnary (c := c)) := fun _ _ h ↦
  Node.ext (by simpa using congrArg Subtype.val h)

private theorem liftLeft_injective {l r : UnaryBinaryTree} :
    Function.Injective (Node.liftLeft (l := l) (r := r)) := fun _ _ h ↦
  Node.ext (by simpa using congrArg Subtype.val h)

private theorem liftRight_injective {l r : UnaryBinaryTree} :
    Function.Injective (Node.liftRight (l := l) (r := r)) := fun _ _ h ↦
  Node.ext (by simpa using congrArg Subtype.val h)

/-- Constructive duplicate-free enumeration of all vertices of `t` in preorder traversal. -/
def allPaths : (t : UnaryBinaryTree) → List t.Node
  | .leaf => [Node.root .leaf]
  | .unary c => Node.root (.unary c) :: (allPaths c).map Node.liftUnary
  | .binary l r =>
    Node.root (.binary l r) :: ((allPaths l).map Node.liftLeft ++ (allPaths r).map Node.liftRight)

@[simp, grind =] theorem allPaths_leaf : allPaths .leaf = [Node.root .leaf] := rfl

@[simp, grind =] theorem allPaths_unary (c : UnaryBinaryTree) :
    allPaths (.unary c) = Node.root (.unary c) :: (allPaths c).map Node.liftUnary := rfl

@[simp, grind =] theorem allPaths_binary (l r : UnaryBinaryTree) :
    allPaths (.binary l r) =
      Node.root (.binary l r) ::
        ((allPaths l).map Node.liftLeft ++ (allPaths r).map Node.liftRight) := rfl

/-- The length of `allPaths t` equals `t.totalNodes`. -/
theorem length_allPaths (t : UnaryBinaryTree) : (allPaths t).length = t.totalNodes := by
  induction t with | leaf => rfl | unary _ ih => simp [ih] | binary _ _ ihl ihr => simp [ihl, ihr]

/-- Every vertex of `t` appears in `allPaths t`. -/
theorem mem_allPaths {t : UnaryBinaryTree} (u : t.Node) : u ∈ allPaths t := by
  induction t with
  | leaf =>
    cases hp : u.1 with
    | nil => have hu : u = Node.root .leaf := Node.ext hp; simp [hu]
    | cons _ _ => have hv := u.2; rw [hp] at hv; simp at hv
  | unary c ih =>
    cases hp : u.1 with
    | nil => have hu : u = Node.root (.unary c) := Node.ext hp; simp [hu]
    | cons s ps =>
      have hv := u.2; rw [hp] at hv
      cases s with
      | unary =>
        simp only [allPaths_unary, List.mem_cons, List.mem_map]
        exact Or.inr ⟨⟨ps, hv⟩, ih ⟨ps, hv⟩, Node.ext hp.symm⟩
      | left | right => simp at hv
  | binary l r ihl ihr =>
    cases hp : u.1 with
    | nil => have hu : u = Node.root (.binary l r) := Node.ext hp; simp [hu]
    | cons s ps =>
      have hv := u.2; rw [hp] at hv
      cases s with
      | unary => simp at hv
      | left =>
        simp only [allPaths_binary, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inl ⟨⟨ps, hv⟩, ihl ⟨ps, hv⟩, Node.ext hp.symm⟩)
      | right =>
        simp only [allPaths_binary, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inr ⟨⟨ps, hv⟩, ihr ⟨ps, hv⟩, Node.ext hp.symm⟩)

/-- `allPaths t` contains no duplicate vertices. -/
theorem nodup_allPaths (t : UnaryBinaryTree) : (allPaths t).Nodup := by
  induction t with
  | leaf => simp
  | unary c ih =>
    rw [allPaths_unary, List.nodup_cons]; refine ⟨?_, ih.map liftUnary_injective⟩
    intro hmem; rcases List.mem_map.1 hmem with ⟨_, _, hw⟩
    have hval := congrArg Subtype.val hw; simp at hval
  | binary l r ihl ihr =>
    rw [allPaths_binary, List.nodup_cons]
    refine ⟨?_, List.nodup_append.2 ⟨ihl.map liftLeft_injective, ihr.map liftRight_injective, ?_⟩⟩
    · intro hmem
      rcases List.mem_append.1 hmem with hmem | hmem <;>
        (rcases List.mem_map.1 hmem with ⟨_, _, hw⟩; have hval := congrArg Subtype.val hw;
          simp at hval)
    · intro _ ha _ hb hab
      rcases List.mem_map.1 ha with ⟨_, _, rfl⟩; rcases List.mem_map.1 hb with ⟨_, _, rfl⟩
      have hval := congrArg Subtype.val hab; simp at hval

/-- Computable `Fintype` instance on `t.Node` built from `allPaths t`. -/
instance Node.instFintype (t : UnaryBinaryTree) : Fintype t.Node where
  elems := ⟨↑(allPaths t), t.nodup_allPaths⟩
  complete := fun u ↦ t.mem_allPaths u

/-- The cardinality of `t.Node` equals `t.totalNodes`. -/
theorem card_node (t : UnaryBinaryTree) : Fintype.card t.Node = t.totalNodes := length_allPaths t

/-- The finset of vertices of `t` incomparable to `u`. -/
def incompFinset {t : UnaryBinaryTree} (u : t.Node) : Finset t.Node :=
  Finset.univ.filter fun v ↦ Incomparable u v

theorem incompFinset_def {t : UnaryBinaryTree} (u : t.Node) :
    incompFinset u = Finset.univ.filter (fun v ↦ Incomparable u v) := rfl

@[simp, grind =] theorem mem_incompFinset_iff {t : UnaryBinaryTree} {u v : t.Node} :
    v ∈ incompFinset u ↔ Incomparable u v := by simp [incompFinset_def]

/-- Dot-notation projection for `incompFinset` on `UnaryBinaryTree.Node`. -/
abbrev Node.incompFinset {t : UnaryBinaryTree} (u : t.Node) : Finset t.Node :=
  UnaryBinaryTree.incompFinset u

/-- The subtype of leaf vertices of `t`. -/
def LeafNode (t : UnaryBinaryTree) : Type := { u : t.Node // u.isLeaf }

namespace LeafNode

/-- Extensionality for leaf vertices of `t`. -/
@[ext] theorem ext {t : UnaryBinaryTree} {u v : LeafNode t} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

/-- Decidable equality on `LeafNode t`. -/
instance instDecidableEq (t : UnaryBinaryTree) : DecidableEq (LeafNode t) :=
  inferInstanceAs (DecidableEq { u : t.Node // u.isLeaf })

/-- Computable `Fintype` instance on `LeafNode t`. -/
instance instFintype (t : UnaryBinaryTree) : Fintype (LeafNode t) :=
  inferInstanceAs (Fintype { u : t.Node // u.isLeaf })

/-- Lift a leaf of `c` to `unary c`. -/
def liftUnary {c : UnaryBinaryTree} (v : LeafNode c) : LeafNode (unary c) := ⟨v.1.liftUnary, v.2⟩

/-- Lift a leaf of `l` to `binary l r`. -/
def liftLeft {l r : UnaryBinaryTree} (v : LeafNode l) : LeafNode (binary l r) := ⟨v.1.liftLeft, v.2⟩

/-- Lift a leaf of `r` to `binary l r`. -/
def liftRight {l r : UnaryBinaryTree} (v : LeafNode r) : LeafNode (binary l r) :=
  ⟨v.1.liftRight, v.2⟩

end LeafNode

/-- Left-to-right DFS list of all leaves of `t` as `LeafNode t`. -/
def allLeaves : (t : UnaryBinaryTree) → List (LeafNode t)
  | .leaf => [⟨Node.root .leaf, rfl⟩]
  | .unary c => (allLeaves c).map LeafNode.liftUnary
  | .binary l r => (allLeaves l).map LeafNode.liftLeft ++ (allLeaves r).map LeafNode.liftRight

@[simp, grind =] theorem allLeaves_leaf : allLeaves .leaf = [⟨Node.root .leaf, rfl⟩] := rfl

@[simp, grind =] theorem allLeaves_unary (c : UnaryBinaryTree) :
    allLeaves (.unary c) = (allLeaves c).map LeafNode.liftUnary := rfl

@[simp, grind =] theorem allLeaves_binary (l r : UnaryBinaryTree) :
    allLeaves (.binary l r) =
      (allLeaves l).map LeafNode.liftLeft ++ (allLeaves r).map LeafNode.liftRight := rfl

private theorem length_allLeaves (t : UnaryBinaryTree) : (allLeaves t).length = t.numLeaves := by
  induction t with | leaf => rfl | unary _ ih => simp [ih] | binary _ _ ihl ihr => simp [ihl, ihr]

private theorem mem_allLeaves {t : UnaryBinaryTree} (v : LeafNode t) : v ∈ allLeaves t := by
  induction t with
  | leaf =>
    cases hp : v.1.1 with
    | nil =>
      have hv_eq : v = ⟨Node.root .leaf, rfl⟩ := LeafNode.ext (Node.ext hp)
      rw [hv_eq, allLeaves_leaf]; exact List.mem_singleton_self _
    | cons _ _ => have hv2 := v.1.2; rw [hp] at hv2; simp at hv2
  | unary c ih =>
    cases hp : v.1.1 with
    | nil => have hl := v.2; rw [Node.isLeaf_iff, Node.subtree_def, hp] at hl; simp at hl
    | cons s ps =>
      have hv2 := v.1.2; rw [hp] at hv2
      cases s with
      | unary =>
        have hl : Node.isLeaf (t := c) ⟨ps, hv2⟩ := by
          have h := v.2; rw [Node.isLeaf_iff, Node.subtree_def, hp] at h; exact h
        rw [allLeaves_unary, List.mem_map]
        exact ⟨⟨⟨ps, hv2⟩, hl⟩, ih ⟨⟨ps, hv2⟩, hl⟩, LeafNode.ext (Node.ext hp.symm)⟩
      | left | right => simp at hv2
  | binary l r ihl ihr =>
    cases hp : v.1.1 with
    | nil => have hl := v.2; rw [Node.isLeaf_iff, Node.subtree_def, hp] at hl; simp at hl
    | cons s ps =>
      have hv2 := v.1.2; rw [hp] at hv2
      cases s with
      | unary => simp at hv2
      | left =>
        have hl : Node.isLeaf (t := l) ⟨ps, hv2⟩ := by
          have h := v.2; rw [Node.isLeaf_iff, Node.subtree_def, hp] at h; exact h
        rw [allLeaves_binary, List.mem_append]
        exact Or.inl (List.mem_map.2
          ⟨⟨⟨ps, hv2⟩, hl⟩, ihl ⟨⟨ps, hv2⟩, hl⟩, LeafNode.ext (Node.ext hp.symm)⟩)
      | right =>
        have hl : Node.isLeaf (t := r) ⟨ps, hv2⟩ := by
          have h := v.2; rw [Node.isLeaf_iff, Node.subtree_def, hp] at h; exact h
        rw [allLeaves_binary, List.mem_append]
        exact Or.inr (List.mem_map.2
          ⟨⟨⟨ps, hv2⟩, hl⟩, ihr ⟨⟨ps, hv2⟩, hl⟩, LeafNode.ext (Node.ext hp.symm)⟩)

private theorem nodup_allLeaves (t : UnaryBinaryTree) : (allLeaves t).Nodup := by
  induction t with
  | leaf => rw [allLeaves_leaf]; exact List.nodup_singleton _
  | unary c ih =>
    rw [allLeaves_unary]
    exact ih.map fun _ _ hab ↦ LeafNode.ext (liftUnary_injective (congrArg Subtype.val hab))
  | binary l r ihl ihr =>
    rw [allLeaves_binary, List.nodup_append]
    refine ⟨ihl.map fun _ _ hab ↦ LeafNode.ext (liftLeft_injective (congrArg Subtype.val hab)),
      ihr.map fun _ _ hab ↦ LeafNode.ext (liftRight_injective (congrArg Subtype.val hab)), ?_⟩
    intro _ ha _ hb hab
    rcases List.mem_map.1 ha with ⟨_, _, rfl⟩; rcases List.mem_map.1 hb with ⟨_, _, rfl⟩
    have hval := congrArg (fun z : LeafNode (binary l r) ↦ z.1.1) hab
    simp [LeafNode.liftLeft, LeafNode.liftRight] at hval

namespace Node

/-- Embed a leaf of `u.subtree` as a leaf of `t`. -/
def ofSubtreeLeaf {t : UnaryBinaryTree} (u : t.Node) (v : LeafNode u.subtree) : LeafNode t :=
  ⟨u.ofSubtree v.1, (isLeaf_ofSubtree_iff u v.1).2 v.2⟩

@[simp, grind =] theorem ofSubtreeLeaf_val {t : UnaryBinaryTree} (u : t.Node)
    (v : LeafNode u.subtree) : (u.ofSubtreeLeaf v).1 = u.ofSubtree v.1 := rfl

/-- Left-to-right DFS list of all leaves descending from vertex `u`. -/
def leafList {t : UnaryBinaryTree} (u : t.Node) : List (LeafNode t) :=
  (allLeaves u.subtree).map (ofSubtreeLeaf u)

theorem leafList_def {t : UnaryBinaryTree} (u : t.Node) :
    u.leafList = (allLeaves u.subtree).map (ofSubtreeLeaf u) := rfl

/-- The number of leaves in `u.leafList` equals `u.subtree.numLeaves`. -/
theorem leafList_length {t : UnaryBinaryTree} (u : t.Node) :
    u.leafList.length = u.subtree.numLeaves := by
  rw [leafList_def, List.length_map, length_allLeaves]

/-- The root's leaf list has length `t.numLeaves`. -/
theorem leafList_root_length (t : UnaryBinaryTree) : (root t).leafList.length = t.numLeaves := by
  rw [leafList_length, subtree_root]

/-- `u.leafList` contains no duplicate leaves. -/
theorem nodup_leafList {t : UnaryBinaryTree} (u : t.Node) : u.leafList.Nodup := by
  rw [leafList_def]
  exact (nodup_allLeaves u.subtree).map fun _ _ hab ↦
    LeafNode.ext (ofSubtree_injective u (congrArg Subtype.val hab))

/-- A leaf `v` lies in `u.leafList` if and only if `u` is an ancestor of `v`. -/
@[simp, grind =] theorem mem_leafList_iff {t : UnaryBinaryTree} {u : t.Node} {v : LeafNode t} :
    v ∈ u.leafList ↔ UnaryBinaryTree.IsAncestor u v.1 := by
  rw [leafList_def, List.mem_map]
  constructor
  · rintro ⟨w, _, rfl⟩; exact isAncestor_ofSubtree u w.1
  · rintro ⟨q, hq⟩
    have hq_valid : u.subtree.validPath q = true := by
      have hv2 := v.1.2; rw [← hq, validPath_append u.2, ← subtree_def] at hv2; exact hv2
    let w : u.subtree.Node := ⟨q, hq_valid⟩
    have hw_eq : u.ofSubtree w = v.1 := Node.ext hq
    have hw_leaf : w.isLeaf := by rw [← isLeaf_ofSubtree_iff u w, hw_eq]; exact v.2
    exact ⟨⟨w, hw_leaf⟩, mem_allLeaves ⟨w, hw_leaf⟩, LeafNode.ext hw_eq⟩

/-- Leftmost path from the root of a unary-binary tree to a leaf. -/
def leftmostPath : UnaryBinaryTree → List Step
  | .leaf => []
  | .unary c => .unary :: leftmostPath c
  | .binary l _ => .left :: leftmostPath l

@[simp, grind =] theorem leftmostPath_leaf : leftmostPath .leaf = [] := rfl

@[simp, grind =] theorem leftmostPath_unary (c : UnaryBinaryTree) :
    leftmostPath (.unary c) = .unary :: leftmostPath c := rfl

@[simp, grind =] theorem leftmostPath_binary (l r : UnaryBinaryTree) :
    leftmostPath (.binary l r) = .left :: leftmostPath l := rfl

/-- `leftmostPath t` is always a valid path in `t` ending at a leaf. -/
theorem validPath_and_subtreeAt_leftmostPath (t : UnaryBinaryTree) :
    t.validPath (leftmostPath t) = true ∧ t.subtreeAt (leftmostPath t) = .leaf := by
  induction t with
  | leaf => exact ⟨rfl, rfl⟩ | unary _ ih => exact ih | binary _ _ ihl _ => exact ihl

/-- The leftmost leaf in the subtree rooted at vertex `u`. -/
def leftmostLeaf {t : UnaryBinaryTree} (u : t.Node) : LeafNode t :=
  let h := validPath_and_subtreeAt_leftmostPath u.subtree
  let w : u.subtree.Node := ⟨leftmostPath u.subtree, h.1⟩
  ⟨u.ofSubtree w, (isLeaf_ofSubtree_iff u w).2 h.2⟩

theorem leftmostLeaf_val {t : UnaryBinaryTree} (u : t.Node) :
    (u.leftmostLeaf).1.1 = u.1 ++ leftmostPath u.subtree := rfl

/-- The leftmost leaf under `u` lies in `u.leafList`. -/
theorem leftmostLeaf_mem_leafList {t : UnaryBinaryTree} (u : t.Node) :
    u.leftmostLeaf ∈ u.leafList := by rw [mem_leafList_iff]; exact List.prefix_append u.1 _

/-- At a leaf vertex, `leftmostLeaf` returns that leaf itself. -/
@[grind =] theorem leftmostLeaf_leaf {t : UnaryBinaryTree} (u : t.Node) (hu : u.isLeaf) :
    u.leftmostLeaf = ⟨u, hu⟩ := by
  apply LeafNode.ext; apply Node.ext; rw [leftmostLeaf_val, (isLeaf_iff u).1 hu]; simp

/-- At a unary vertex, `leftmostLeaf` agrees with `leftmostLeaf` of its unique child. -/
theorem leftmostLeaf_unaryChild {t : UnaryBinaryTree} (u : t.Node) (hu : u.isUnary) :
    (u.unaryChild hu).leftmostLeaf = u.leftmostLeaf := by
  rcases (isUnary_iff u).1 hu with ⟨c, hc⟩
  apply LeafNode.ext; apply Node.ext
  rw [leftmostLeaf_val, leftmostLeaf_val, unaryChild_val, subtree_unaryChild hc hu, hc]; simp

/-- At a binary vertex, `leftmostLeaf` agrees with `leftmostLeaf` of its left child. -/
theorem leftmostLeaf_leftChild {t : UnaryBinaryTree} (u : t.Node) (hu : u.isBinary) :
    (u.leftChild hu).leftmostLeaf = u.leftmostLeaf := by
  rcases (isBinary_iff u).1 hu with ⟨l, r, hlr⟩
  apply LeafNode.ext; apply Node.ext
  rw [leftmostLeaf_val, leftmostLeaf_val, leftChild_val, subtree_leftChild hlr hu, hlr]; simp

end Node

export Node (nodup_leafList mem_leafList_iff leafList_root_length leftmostLeaf_mem_leafList
  leftmostLeaf_leaf leftmostLeaf_unaryChild leftmostLeaf_leftChild)

/-- The cardinality of `LeafNode t` equals `t.numLeaves`. -/
theorem card_leafNode (t : UnaryBinaryTree) : Fintype.card (LeafNode t) = t.numLeaves := by
  have hfin : (Finset.univ : Finset (LeafNode t)) = (Node.root t).leafList.toFinset := by
    ext v
    simp only [Finset.mem_univ, List.mem_toFinset, Node.mem_leafList_iff, true_iff]
    exact root_isAncestor v.1
  rw [Fintype.card, hfin, List.toFinset_card_of_nodup (Node.nodup_leafList (Node.root t)),
    Node.leafList_root_length]

/-- Witness: on `binary leaf leaf`, the left and right children are incomparable. -/
theorem leftChild_incomparable_rightChild_binary_leaf_leaf :
    let t := binary .leaf .leaf
    let r := Node.root t
    have hr : r.isBinary := by simp [r, t]
    Incomparable (r.leftChild hr) (r.rightChild hr) := by
  intro t r hr; simp [incomparable_iff, isAncestor_iff, r, t]

/-- Witness: the root is never incomparable to any vertex. -/
theorem not_incomparable_root {t : UnaryBinaryTree} (u : t.Node) :
    ¬ Incomparable (Node.root t) u := by
  rw [incomparable_iff]; exact fun h ↦ h.1 (root_isAncestor u)

end UnaryBinaryTree

/-! ### Bridge with Mathlib's `BinaryTree Unit` and special binary tree families -/

namespace BinaryTree

/-- Canonical embedding of Mathlib's `BinaryTree Unit` into `UnaryBinaryTree`. -/
def toUnaryBinaryTree : BinaryTree Unit → UnaryBinaryTree
  | .nil => .leaf
  | .node _ l r => .binary l.toUnaryBinaryTree r.toUnaryBinaryTree

@[simp, grind =] theorem toUnaryBinaryTree_nil : toUnaryBinaryTree .nil = .leaf := rfl

@[simp, grind =] theorem toUnaryBinaryTree_node (l r : BinaryTree Unit) :
    (l △ r).toUnaryBinaryTree = .binary l.toUnaryBinaryTree r.toUnaryBinaryTree := rfl

/-- `toUnaryBinaryTree` is injective. -/
theorem toUnaryBinaryTree_injective : Function.Injective toUnaryBinaryTree := by
  intro t₁ t₂ h
  induction t₁ using BinaryTree.unitRecOn generalizing t₂ with
  | base => cases t₂ with | nil => rfl | node u _ _ => cases u; simp at h
  | ind _ _ ihl ihr =>
    cases t₂ with
    | nil => simp at h
    | node u _ _ =>
      cases u; simp only [toUnaryBinaryTree_node, UnaryBinaryTree.binary.injEq] at h
      rw [ihl h.1, ihr h.2]

@[simp, grind =] theorem toUnaryBinaryTree_numLeaves (t : BinaryTree Unit) :
    t.toUnaryBinaryTree.numLeaves = t.numLeaves := by
  induction t using BinaryTree.unitRecOn with | base => rfl | ind _ _ ihl ihr => simp [ihl, ihr]

@[simp, grind =] theorem toUnaryBinaryTree_numBinary (t : BinaryTree Unit) :
    t.toUnaryBinaryTree.numBinary = t.numNodes := by
  induction t using BinaryTree.unitRecOn with | base => rfl | ind _ _ ihl ihr => simp [ihl, ihr]

@[simp, grind =] theorem toUnaryBinaryTree_numUnary (t : BinaryTree Unit) :
    t.toUnaryBinaryTree.numUnary = 0 := by
  induction t using BinaryTree.unitRecOn with | base => rfl | ind _ _ ihl ihr => simp [ihl, ihr]

theorem isBinary_toUnaryBinaryTree (t : BinaryTree Unit) :
    t.toUnaryBinaryTree.IsBinary := by simp [UnaryBinaryTree.isBinary_iff]

/-- Inverse of `toUnaryBinaryTree` on binary `UnaryBinaryTree`s. -/
def ofBinaryUnaryBinary : (t : UnaryBinaryTree) → t.IsBinary → BinaryTree Unit
  | .leaf, _ => .nil
  | .unary c, h => False.elim ((UnaryBinaryTree.not_isBinary_unary c) h)
  | .binary l r, h =>
    (ofBinaryUnaryBinary l ((UnaryBinaryTree.isBinary_binary_iff l r).1 h).1) △
      (ofBinaryUnaryBinary r ((UnaryBinaryTree.isBinary_binary_iff l r).1 h).2)

/-- `ofBinaryUnaryBinary` is a right inverse to `toUnaryBinaryTree`. -/
theorem toUnaryBinaryTree_ofBinaryUnaryBinary (t : UnaryBinaryTree) (ht : t.IsBinary) :
    (ofBinaryUnaryBinary t ht).toUnaryBinaryTree = t := by
  induction t with
  | leaf => rfl
  | unary c _ => exact False.elim ((UnaryBinaryTree.not_isBinary_unary c) ht)
  | binary l r ihl ihr =>
    have hl : l.IsBinary := ((UnaryBinaryTree.isBinary_binary_iff l r).1 ht).1
    have hr : r.IsBinary := ((UnaryBinaryTree.isBinary_binary_iff l r).1 ht).2
    simp [ofBinaryUnaryBinary, ihl hl, ihr hr]

/-- `ofBinaryUnaryBinary` is a left inverse to `toUnaryBinaryTree`. -/
theorem ofBinaryUnaryBinary_toUnaryBinaryTree (t : BinaryTree Unit) :
    ofBinaryUnaryBinary t.toUnaryBinaryTree (isBinary_toUnaryBinaryTree t) = t :=
  toUnaryBinaryTree_injective
    (toUnaryBinaryTree_ofBinaryUnaryBinary t.toUnaryBinaryTree (isBinary_toUnaryBinaryTree t))

/-- Canonical equivalence between `BinaryTree Unit` and binary `UnaryBinaryTree`s. -/
def equivBinaryUnaryBinary : BinaryTree Unit ≃ { t : UnaryBinaryTree // t.IsBinary } where
  toFun := fun t ↦ ⟨t.toUnaryBinaryTree, isBinary_toUnaryBinaryTree t⟩
  invFun := fun s ↦ ofBinaryUnaryBinary s.1 s.2
  left_inv := ofBinaryUnaryBinary_toUnaryBinaryTree
  right_inv := fun s ↦ Subtype.ext (toUnaryBinaryTree_ofBinaryUnaryBinary s.1 s.2)

@[simp, grind =] theorem equivBinaryUnaryBinary_apply (t : BinaryTree Unit) :
    (equivBinaryUnaryBinary t).1 = t.toUnaryBinaryTree := rfl

@[simp, grind =] theorem equivBinaryUnaryBinary_symm_apply
    (s : { t : UnaryBinaryTree // t.IsBinary }) :
    equivBinaryUnaryBinary.symm s = ofBinaryUnaryBinary s.1 s.2 := rfl

/-! ### Caterpillar, complete, and balanced binary trees -/

/-- Left-leaning caterpillar binary tree with `k` internal vertices and `k + 1` leaves. -/
def caterpillar : ℕ → BinaryTree Unit
  | 0 => .nil
  | k + 1 => (caterpillar k) △ .nil

@[simp, grind =] theorem caterpillar_zero : caterpillar 0 = .nil := rfl

@[simp, grind =] theorem caterpillar_succ (k : ℕ) :
    caterpillar (k + 1) = (caterpillar k) △ .nil := rfl

/-- `caterpillar k` has `k + 1` leaves. -/
@[simp, grind =] theorem numLeaves_caterpillar (k : ℕ) : (caterpillar k).numLeaves = k + 1 := by
  induction k with | zero => rfl | succ _ ih => simp [ih]

/-- Complete binary tree of height `h`, with `2 ^ h` leaves. -/
def complete : ℕ → BinaryTree Unit
  | 0 => .nil
  | h + 1 => (complete h) △ (complete h)

@[simp, grind =] theorem complete_zero : complete 0 = .nil := rfl

@[simp, grind =] theorem complete_succ (h : ℕ) :
    complete (h + 1) = (complete h) △ (complete h) := rfl

/-- `complete h` has `2 ^ h` leaves. -/
@[simp, grind =] theorem numLeaves_complete (h : ℕ) : (complete h).numLeaves = 2 ^ h := by
  induction h with | zero => rfl | succ _ ih => simp [ih, pow_succ]; omega

/-- A binary tree is leaf-balanced if at every internal node `l △ r`, the leaf counts of `l` and `r`
differ by at most `1`. -/
def IsBalanced : BinaryTree Unit → Prop
  | .nil => True
  | .node _ l r =>
    Int.natAbs ((l.numLeaves : ℤ) - (r.numLeaves : ℤ)) ≤ 1 ∧ l.IsBalanced ∧ r.IsBalanced

@[simp] theorem isBalanced_nil : IsBalanced .nil := trivial

@[simp, grind =] theorem isBalanced_node (l r : BinaryTree Unit) :
    (l △ r).IsBalanced ↔
      Int.natAbs ((l.numLeaves : ℤ) - (r.numLeaves : ℤ)) ≤ 1 ∧ l.IsBalanced ∧ r.IsBalanced :=
  Iff.rfl

/-- Decidability of `BinaryTree.IsBalanced`. -/
instance instDecidablePredIsBalanced : DecidablePred IsBalanced := fun t ↦ by
  induction t using BinaryTree.unitRecOn with
  | base => exact isTrue trivial
  | ind _ _ _ _ => rw [isBalanced_node]; exact inferInstance

/-- Every complete binary tree is leaf-balanced. -/
theorem isBalanced_complete (h : ℕ) : (complete h).IsBalanced := by
  induction h with | zero => simp | succ _ ih => simp [ih]

/-- Any leaf-balanced binary tree with `2 ^ h` leaves is equal to `complete h`. -/
theorem eq_complete_of_isBalanced_of_numLeaves_eq_two_pow {t : BinaryTree Unit} {h : ℕ}
    (hbal : t.IsBalanced) (hleaves : t.numLeaves = 2 ^ h) : t = complete h := by
  induction h generalizing t with
  | zero =>
    cases t with
    | nil => rfl
    | node _ l r =>
      have hl : 0 < l.numLeaves := l.numLeaves_pos
      have hr : 0 < r.numLeaves := r.numLeaves_pos
      simp at hleaves; omega
  | succ h ih =>
    cases t with
    | nil =>
      have hpow : 0 < 2 ^ h := Nat.pos_of_ne_zero (by positivity)
      simp [pow_succ] at hleaves; omega
    | node u l r =>
      cases u; rw [isBalanced_node] at hbal; rcases hbal with ⟨hdiff, hlbal, hrbal⟩
      have hsum : l.numLeaves + r.numLeaves = 2 * 2 ^ h := by
        simpa [pow_succ, Nat.mul_comm] using hleaves
      rw [complete_succ, ih hlbal (by omega), ih hrbal (by omega)]

/-- Positive witness: `caterpillar 2` (three leaves, split `2 + 1`) is leaf-balanced. -/
theorem isBalanced_caterpillar_two : (caterpillar 2).IsBalanced := by decide

/-- Negative witness: `caterpillar 3` (four leaves, split `3 + 1`) is not leaf-balanced. -/
theorem not_isBalanced_caterpillar_three : ¬ (caterpillar 3).IsBalanced := by decide

/-! ### Boustrophedon minimum-split sum and logarithmic upper bound -/

/-- Sum over all internal vertices `l △ r` of `min l.numLeaves r.numLeaves`. -/
def minSplitSum : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => min l.numLeaves r.numLeaves + l.minSplitSum + r.minSplitSum

@[simp, grind =] theorem minSplitSum_nil : minSplitSum .nil = 0 := rfl

@[simp, grind =] theorem minSplitSum_node (l r : BinaryTree Unit) :
    (l △ r).minSplitSum = min l.numLeaves r.numLeaves + l.minSplitSum + r.minSplitSum := rfl

/-- Elementary step inequality for the minimum-split bound: for positive reals `a ≤ b`,
`a + a * log₂ a + b * log₂ b ≤ (a + b) * log₂ (a + b)`. -/
private lemma add_mul_logb_le_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a + a * Real.logb 2 a + b * Real.logb 2 b ≤ (a + b) * Real.logb 2 (a + b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have htwo : (1 : ℝ) < 2 := by norm_num
  have h1 : 1 + Real.logb 2 a ≤ Real.logb 2 (a + b) := by
    have hmul : Real.logb 2 (2 * a) = 1 + Real.logb 2 a := by
      rw [Real.logb_mul (by norm_num) ha.ne', Real.logb_self_eq_one htwo]
    rw [← hmul]
    exact Real.logb_le_logb_of_le htwo (by positivity) (by linarith)
  have h2 : Real.logb 2 b ≤ Real.logb 2 (a + b) :=
    Real.logb_le_logb_of_le htwo hb (by linarith)
  have h1' : a * (1 + Real.logb 2 a) ≤ a * Real.logb 2 (a + b) :=
    mul_le_mul_of_nonneg_left h1 ha.le
  have h2' : b * Real.logb 2 b ≤ b * Real.logb 2 (a + b) :=
    mul_le_mul_of_nonneg_left h2 hb.le
  linarith

/-- Boustrophedon minimum-split logarithmic upper bound: the sum of smaller subtree leaf counts over
all internal vertices of `t` is at most `t.numLeaves * log₂ t.numLeaves`. -/
theorem minSplitSum_le_numLeaves_mul_logb (t : BinaryTree Unit) :
    (t.minSplitSum : ℝ) ≤ (t.numLeaves : ℝ) * Real.logb 2 (t.numLeaves : ℝ) := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr =>
    have hl_pos : (0 : ℝ) < (l.numLeaves : ℝ) := Nat.cast_pos.2 l.numLeaves_pos
    have hr_pos : (0 : ℝ) < (r.numLeaves : ℝ) := Nat.cast_pos.2 r.numLeaves_pos
    simp only [minSplitSum_node, numLeaves, Nat.cast_add, Nat.cast_min]
    rcases le_total (l.numLeaves : ℝ) (r.numLeaves : ℝ) with hlr | hrl
    · rw [min_eq_left hlr]; have hstep := add_mul_logb_le_of_le hl_pos hlr; linarith
    · rw [min_eq_right hrl]; have hstep := add_mul_logb_le_of_le hr_pos hrl
      rw [add_comm (r.numLeaves : ℝ) (l.numLeaves : ℝ)] at hstep; linarith

/-- Concrete witness on `complete 2`: `minSplitSum = 4` and `4 * log₂ 4 = 8`. -/
theorem minSplitSum_complete_two : (complete 2).minSplitSum = 4 := by decide

end BinaryTree
