module

public import PaperLib.Order.Partition.Pairing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.BigOperators

/-!
# Signed Ternary Trees, Couples, and Abelian-Group Decorations

Combinatorics and algebraic decoration theory of rooted signed ternary trees, couples of
opposite-sign ternary trees equipped with opposite-sign leaf pairings, paired and saturated
trees, and wave-vector (abelian-group) decorations. Every result is proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with universe-polymorphic decoration values
in an arbitrary additive commutative group `{A : Type*} [AddCommGroup A]`.

## Main declarations

- `SignedTernaryTree.TernaryTree`, `TernaryTree.order`, `TernaryTree.leafCount`,
  `TernaryTree.nodeCount`, `TernaryTree.leafCount_eq`, `TernaryTree.nodeCount_eq`,
  `TernaryTree.nodeCount_eq_order_add_leafCount`: rooted ternary trees and count identities.
- `SignedTernaryTree.BranchNode`, `SignedTernaryTree.LeafNode`, `SignedTernaryTree.Node`,
  `card_branchNode`, `card_leafNode`, `card_node`, `rootNode`, `leftChild`, `midChild`,
  `rightChild`, `IsChild`, `IsDescendant`: concrete finite node families and child structure.
- `SignedTernaryTree.SignedTree`, `SignedTree.conj`, `branchSign`, `leafSign`, `nodeSign`,
  `nodeSign_leftChild`, `nodeSign_midChild`, `nodeSign_rightChild`, `signedLeafBalance`,
  `signFactor`, `signFactor_conj`: sign propagation, leaf balance, and complex phase factors.
- `SignedTernaryTree.Couple`, `coupleLeafSign`, `Couple.order`, `Couple.diag`, `Couple.trivial`,
  `Couple.conj`, `Couple.signFactor`, `Couple.card_parts`, `Couple.signFactor_conj`,
  `SignedTernaryTree.PairedTree`, `PairedTree.IsSaturated`: couples and paired/saturated trees.
- `SignedTernaryTree.evalTreeDecoration`, `IsTreeDecoration`,
  `isTreeDecoration_iff_eq_evalTreeDecoration`, `treeDecorationEquivLeafVal`,
  `rootVal_eq_signed_sum_leaves`, `IsCoupleDecoration`, `IsCoupleDecoration.root_eq`:
  abelian-group decorations and root equality on couples.
- `SignedTernaryTree.orderOneTree`, `miniCouple11`, `exists_nonzero_decoration_miniCouple11`,
  `saturatedOrderOneTree`, `saturatedOrderOneTree_isSaturated`,
  `not_exists_pairing_single_tree`: positive and negative witnesses.
-/

public section

open Finset

namespace SignedTernaryTree

/-! ### Section 1: Rooted Ternary Trees and Finite Node Types -/

/-- A rooted planar ternary tree, where every branching node has left, middle, and right
subtrees. -/
inductive TernaryTree : Type
  | leaf : TernaryTree
  | branch (left mid right : TernaryTree) : TernaryTree
  deriving DecidableEq, Repr

namespace TernaryTree

/-- The order (number of branching nodes) of a ternary tree. -/
def order : TernaryTree → ℕ
  | .leaf => 0
  | .branch l m r => 1 + l.order + m.order + r.order

@[simp, grind =]
theorem order_leaf : TernaryTree.leaf.order = 0 := by rfl

@[simp, grind =]
theorem order_branch (l m r : TernaryTree) :
    (TernaryTree.branch l m r).order = 1 + l.order + m.order + r.order := by rfl

/-- The number of leaves of a ternary tree. -/
def leafCount : TernaryTree → ℕ
  | .leaf => 1
  | .branch l m r => l.leafCount + m.leafCount + r.leafCount

@[simp, grind =]
theorem leafCount_leaf : TernaryTree.leaf.leafCount = 1 := by rfl

@[simp, grind =]
theorem leafCount_branch (l m r : TernaryTree) :
    (TernaryTree.branch l m r).leafCount = l.leafCount + m.leafCount + r.leafCount := by rfl

/-- The total number of nodes (branching nodes plus leaves) of a ternary tree. -/
def nodeCount : TernaryTree → ℕ
  | .leaf => 1
  | .branch l m r => 1 + l.nodeCount + m.nodeCount + r.nodeCount

@[simp, grind =]
theorem nodeCount_leaf : TernaryTree.leaf.nodeCount = 1 := by rfl

@[simp, grind =]
theorem nodeCount_branch (l m r : TernaryTree) :
    (TernaryTree.branch l m r).nodeCount = 1 + l.nodeCount + m.nodeCount + r.nodeCount := by rfl

/-- A ternary tree of order `n` has `2 * n + 1` leaves. -/
theorem leafCount_eq (T : TernaryTree) : T.leafCount = 2 * T.order + 1 := by
  induction T with
  | leaf => simp
  | branch l m r ihl ihm ihr => simp only [leafCount_branch, order_branch, ihl, ihm, ihr]; omega

/-- A ternary tree of order `n` has `3 * n + 1` total nodes. -/
theorem nodeCount_eq (T : TernaryTree) : T.nodeCount = 3 * T.order + 1 := by
  induction T with
  | leaf => simp
  | branch l m r ihl ihm ihr => simp only [nodeCount_branch, order_branch, ihl, ihm, ihr]; omega

/-- The total number of nodes equals the number of branching nodes plus the number of leaves. -/
theorem nodeCount_eq_order_add_leafCount (T : TernaryTree) :
    T.nodeCount = T.order + T.leafCount := by
  rw [T.nodeCount_eq, T.leafCount_eq]; omega

end TernaryTree

/-- Concrete type of internal (branching) nodes of a rooted ternary tree `T`. -/
inductive BranchNode : TernaryTree → Type
  | root {l m r : TernaryTree} : BranchNode (.branch l m r)
  | left {l m r : TernaryTree} : BranchNode l → BranchNode (.branch l m r)
  | mid {l m r : TernaryTree} : BranchNode m → BranchNode (.branch l m r)
  | right {l m r : TernaryTree} : BranchNode r → BranchNode (.branch l m r)

/-- Concrete type of leaves of a rooted ternary tree `T`. -/
inductive LeafNode : TernaryTree → Type
  | leaf : LeafNode .leaf
  | left {l m r : TernaryTree} : LeafNode l → LeafNode (.branch l m r)
  | mid {l m r : TernaryTree} : LeafNode m → LeafNode (.branch l m r)
  | right {l m r : TernaryTree} : LeafNode r → LeafNode (.branch l m r)

/-- Concrete type of all nodes of a ternary tree `T`, split into branching nodes (`Sum.inl`)
and leaves (`Sum.inr`). -/
abbrev Node (T : TernaryTree) : Type := BranchNode T ⊕ LeafNode T

/-- Equivalence `BranchNode .leaf ≃ Empty`. -/
def branchNodeLeafEquiv : BranchNode .leaf ≃ Empty where
  toFun b := nomatch b
  invFun e := e.elim
  left_inv b := nomatch b
  right_inv e := e.elim

@[simp]
theorem branchNodeLeafEquiv_apply (b : BranchNode .leaf) :
    branchNodeLeafEquiv b = nomatch b := by nomatch b

@[simp]
theorem branchNodeLeafEquiv_symm_apply (e : Empty) :
    branchNodeLeafEquiv.symm e = e.elim := by exact e.elim

/-- Decomposition of branching nodes of `.branch l m r` into the root and the three subtrees. -/
def branchNodeBranchEquiv (l m r : TernaryTree) :
    BranchNode (.branch l m r) ≃ Unit ⊕ (BranchNode l ⊕ BranchNode m ⊕ BranchNode r) where
  toFun
    | .root => Sum.inl ()
    | .left b => Sum.inr (Sum.inl b)
    | .mid b => Sum.inr (Sum.inr (Sum.inl b))
    | .right b => Sum.inr (Sum.inr (Sum.inr b))
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl b) => .left b
    | Sum.inr (Sum.inr (Sum.inl b)) => .mid b
    | Sum.inr (Sum.inr (Sum.inr b)) => .right b
  left_inv b := by cases b <;> rfl
  right_inv x := by rcases x with ⟨⟩ | b | b | b <;> rfl

@[simp] theorem branchNodeBranchEquiv_root (l m r : TernaryTree) :
    branchNodeBranchEquiv l m r .root = Sum.inl () := by rfl

@[simp] theorem branchNodeBranchEquiv_left {l m r : TernaryTree} (b : BranchNode l) :
    branchNodeBranchEquiv l m r (.left b) = Sum.inr (Sum.inl b) := by rfl

@[simp] theorem branchNodeBranchEquiv_mid {l m r : TernaryTree} (b : BranchNode m) :
    branchNodeBranchEquiv l m r (.mid b) = Sum.inr (Sum.inr (Sum.inl b)) := by rfl

@[simp] theorem branchNodeBranchEquiv_right {l m r : TernaryTree} (b : BranchNode r) :
    branchNodeBranchEquiv l m r (.right b) = Sum.inr (Sum.inr (Sum.inr b)) := by rfl

@[simp] theorem branchNodeBranchEquiv_symm_inl (l m r : TernaryTree) :
    (branchNodeBranchEquiv l m r).symm (Sum.inl ()) = .root := by rfl

@[simp] theorem branchNodeBranchEquiv_symm_inr_inl {l m r : TernaryTree} (b : BranchNode l) :
    (branchNodeBranchEquiv l m r).symm (Sum.inr (Sum.inl b)) = .left b := by rfl

@[simp] theorem branchNodeBranchEquiv_symm_inr_inr_inl {l m r : TernaryTree} (b : BranchNode m) :
    (branchNodeBranchEquiv l m r).symm (Sum.inr (Sum.inr (Sum.inl b))) = .mid b := by rfl

@[simp] theorem branchNodeBranchEquiv_symm_inr_inr_inr {l m r : TernaryTree} (b : BranchNode r) :
    (branchNodeBranchEquiv l m r).symm (Sum.inr (Sum.inr (Sum.inr b))) = .right b := by rfl

/-- Equivalence `LeafNode .leaf ≃ Unit`. -/
def leafNodeLeafEquiv : LeafNode .leaf ≃ Unit where
  toFun _ := ()
  invFun _ := .leaf
  left_inv x := by cases x; rfl
  right_inv _ := rfl

@[simp] theorem leafNodeLeafEquiv_apply (x : LeafNode .leaf) : leafNodeLeafEquiv x = () := by rfl

@[simp] theorem leafNodeLeafEquiv_symm_apply (u : Unit) :
    leafNodeLeafEquiv.symm u = .leaf := by rfl

/-- Decomposition of leaves of `.branch l m r` into the leaves of its three subtrees. -/
def leafNodeBranchEquiv (l m r : TernaryTree) :
    LeafNode (.branch l m r) ≃ LeafNode l ⊕ LeafNode m ⊕ LeafNode r where
  toFun
    | .left x => Sum.inl x
    | .mid x => Sum.inr (Sum.inl x)
    | .right x => Sum.inr (Sum.inr x)
  invFun
    | Sum.inl x => .left x
    | Sum.inr (Sum.inl x) => .mid x
    | Sum.inr (Sum.inr x) => .right x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | x | x <;> rfl

@[simp] theorem leafNodeBranchEquiv_left {l m r : TernaryTree} (x : LeafNode l) :
    leafNodeBranchEquiv l m r (.left x) = Sum.inl x := by rfl

@[simp] theorem leafNodeBranchEquiv_mid {l m r : TernaryTree} (x : LeafNode m) :
    leafNodeBranchEquiv l m r (.mid x) = Sum.inr (Sum.inl x) := by rfl

@[simp] theorem leafNodeBranchEquiv_right {l m r : TernaryTree} (x : LeafNode r) :
    leafNodeBranchEquiv l m r (.right x) = Sum.inr (Sum.inr x) := by rfl

@[simp] theorem leafNodeBranchEquiv_symm_inl {l m r : TernaryTree} (x : LeafNode l) :
    (leafNodeBranchEquiv l m r).symm (Sum.inl x) = .left x := by rfl

@[simp] theorem leafNodeBranchEquiv_symm_inr_inl {l m r : TernaryTree} (x : LeafNode m) :
    (leafNodeBranchEquiv l m r).symm (Sum.inr (Sum.inl x)) = .mid x := by rfl

@[simp] theorem leafNodeBranchEquiv_symm_inr_inr {l m r : TernaryTree} (x : LeafNode r) :
    (leafNodeBranchEquiv l m r).symm (Sum.inr (Sum.inr x)) = .right x := by rfl

/-- Decidable equality on branching nodes of a ternary tree. -/
instance instDecidableEqBranchNode : (T : TernaryTree) → DecidableEq (BranchNode T)
  | .leaf => fun a _ ↦ nomatch a
  | .branch l m r =>
    let _ := instDecidableEqBranchNode l
    let _ := instDecidableEqBranchNode m
    let _ := instDecidableEqBranchNode r
    (branchNodeBranchEquiv l m r).decidableEq

/-- Decidable equality on leaves of a ternary tree. -/
instance instDecidableEqLeafNode : (T : TernaryTree) → DecidableEq (LeafNode T)
  | .leaf => leafNodeLeafEquiv.decidableEq
  | .branch l m r =>
    let _ := instDecidableEqLeafNode l
    let _ := instDecidableEqLeafNode m
    let _ := instDecidableEqLeafNode r
    (leafNodeBranchEquiv l m r).decidableEq

/-- Fintype instance for branching nodes of a ternary tree. -/
instance instFintypeBranchNode : (T : TernaryTree) → Fintype (BranchNode T)
  | .leaf => Fintype.ofEquiv Empty branchNodeLeafEquiv.symm
  | .branch l m r =>
    let _ := instFintypeBranchNode l
    let _ := instFintypeBranchNode m
    let _ := instFintypeBranchNode r
    Fintype.ofEquiv _ (branchNodeBranchEquiv l m r).symm

/-- Fintype instance for leaves of a ternary tree. -/
instance instFintypeLeafNode : (T : TernaryTree) → Fintype (LeafNode T)
  | .leaf => Fintype.ofEquiv Unit leafNodeLeafEquiv.symm
  | .branch l m r =>
    let _ := instFintypeLeafNode l
    let _ := instFintypeLeafNode m
    let _ := instFintypeLeafNode r
    Fintype.ofEquiv _ (leafNodeBranchEquiv l m r).symm

/-- The number of branching nodes of `T` equals `T.order`. -/
theorem card_branchNode (T : TernaryTree) : Fintype.card (BranchNode T) = T.order := by
  induction T with
  | leaf => rw [Fintype.card_congr branchNodeLeafEquiv]; simp
  | branch l m r ihl ihm ihr =>
    rw [Fintype.card_congr (branchNodeBranchEquiv l m r)]
    simp only [Fintype.card_sum, Fintype.card_unique, ihl, ihm, ihr, TernaryTree.order_branch]
    omega

/-- The number of leaves of `T` equals `2 * T.order + 1`. -/
theorem card_leafNode (T : TernaryTree) : Fintype.card (LeafNode T) = 2 * T.order + 1 := by
  induction T with
  | leaf => rw [Fintype.card_congr leafNodeLeafEquiv]; simp
  | branch l m r ihl ihm ihr =>
    rw [Fintype.card_congr (leafNodeBranchEquiv l m r)]
    simp only [Fintype.card_sum, ihl, ihm, ihr, TernaryTree.order_branch]
    omega

/-- The total number of nodes of `T` equals `3 * T.order + 1`. -/
theorem card_node (T : TernaryTree) : Fintype.card (Node T) = 3 * T.order + 1 := by
  rw [Fintype.card_sum, card_branchNode, card_leafNode]; omega

/-- Splitting a finite sum over `LeafNode (.branch l m r)` across the three subtrees. -/
theorem sum_leafNode_branch {M : Type*} [AddCommMonoid M] {l m r : TernaryTree}
    (f : LeafNode (.branch l m r) → M) :
    (∑ x : LeafNode (.branch l m r), f x) =
      (∑ x : LeafNode l, f (.left x)) + (∑ x : LeafNode m, f (.mid x)) +
      (∑ x : LeafNode r, f (.right x)) := by
  rw [← Equiv.sum_comp (leafNodeBranchEquiv l m r).symm f]
  simp only [Fintype.sum_sum_type, leafNodeBranchEquiv, Equiv.coe_fn_symm_mk]
  rw [add_assoc]

/-- Splitting a finite product over `BranchNode (.branch l m r)` into the root and subtrees. -/
theorem prod_branchNode_branch {M : Type*} [CommMonoid M] {l m r : TernaryTree}
    (f : BranchNode (.branch l m r) → M) :
    (∏ b : BranchNode (.branch l m r), f b) =
      f .root * (∏ b : BranchNode l, f (.left b)) *
      (∏ b : BranchNode m, f (.mid b)) * (∏ b : BranchNode r, f (.right b)) := by
  rw [← Equiv.prod_comp (branchNodeBranchEquiv l m r).symm f]
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, branchNodeBranchEquiv,
    Equiv.coe_fn_symm_mk, mul_assoc]

/-- The root node of a ternary tree `T`. -/
def rootNode : (T : TernaryTree) → Node T
  | .leaf => Sum.inr .leaf
  | .branch _ _ _ => Sum.inl .root

@[simp, grind =]
theorem rootNode_leaf : rootNode .leaf = Sum.inr .leaf := by rfl

@[simp, grind =]
theorem rootNode_branch (l m r : TernaryTree) :
    rootNode (.branch l m r) = Sum.inl .root := by rfl

/-- The left child of a branching node in `T`. -/
def leftChild : {T : TernaryTree} → BranchNode T → Node T
  | .branch l _ _, .root => Sum.map .left .left (rootNode l)
  | .branch _ _ _, .left b => Sum.map .left .left (leftChild b)
  | .branch _ _ _, .mid b => Sum.map .mid .mid (leftChild b)
  | .branch _ _ _, .right b => Sum.map .right .right (leftChild b)

@[simp, grind =]
theorem leftChild_root (l m r : TernaryTree) :
    leftChild (.root : BranchNode (.branch l m r)) = Sum.map .left .left (rootNode l) := by rfl

@[simp, grind =]
theorem leftChild_left {l m r : TernaryTree} (b : BranchNode l) :
    leftChild (.left b : BranchNode (.branch l m r)) = Sum.map .left .left (leftChild b) := by rfl

@[simp, grind =]
theorem leftChild_mid {l m r : TernaryTree} (b : BranchNode m) :
    leftChild (.mid b : BranchNode (.branch l m r)) = Sum.map .mid .mid (leftChild b) := by rfl

@[simp, grind =]
theorem leftChild_right {l m r : TernaryTree} (b : BranchNode r) :
    leftChild (.right b : BranchNode (.branch l m r)) = Sum.map .right .right (leftChild b) := by
  rfl

/-- The middle child of a branching node in `T`. -/
def midChild : {T : TernaryTree} → BranchNode T → Node T
  | .branch _ m _, .root => Sum.map .mid .mid (rootNode m)
  | .branch _ _ _, .left b => Sum.map .left .left (midChild b)
  | .branch _ _ _, .mid b => Sum.map .mid .mid (midChild b)
  | .branch _ _ _, .right b => Sum.map .right .right (midChild b)

@[simp, grind =]
theorem midChild_root (l m r : TernaryTree) :
    midChild (.root : BranchNode (.branch l m r)) = Sum.map .mid .mid (rootNode m) := by rfl

@[simp, grind =]
theorem midChild_left {l m r : TernaryTree} (b : BranchNode l) :
    midChild (.left b : BranchNode (.branch l m r)) = Sum.map .left .left (midChild b) := by rfl

@[simp, grind =]
theorem midChild_mid {l m r : TernaryTree} (b : BranchNode m) :
    midChild (.mid b : BranchNode (.branch l m r)) = Sum.map .mid .mid (midChild b) := by rfl

@[simp, grind =]
theorem midChild_right {l m r : TernaryTree} (b : BranchNode r) :
    midChild (.right b : BranchNode (.branch l m r)) = Sum.map .right .right (midChild b) := by
  rfl

/-- The right child of a branching node in `T`. -/
def rightChild : {T : TernaryTree} → BranchNode T → Node T
  | .branch _ _ r, .root => Sum.map .right .right (rootNode r)
  | .branch _ _ _, .left b => Sum.map .left .left (rightChild b)
  | .branch _ _ _, .mid b => Sum.map .mid .mid (rightChild b)
  | .branch _ _ _, .right b => Sum.map .right .right (rightChild b)

@[simp, grind =]
theorem rightChild_root (l m r : TernaryTree) :
    rightChild (.root : BranchNode (.branch l m r)) = Sum.map .right .right (rootNode r) := by rfl

@[simp, grind =]
theorem rightChild_left {l m r : TernaryTree} (b : BranchNode l) :
    rightChild (.left b : BranchNode (.branch l m r)) = Sum.map .left .left (rightChild b) := by
  rfl

@[simp, grind =]
theorem rightChild_mid {l m r : TernaryTree} (b : BranchNode m) :
    rightChild (.mid b : BranchNode (.branch l m r)) = Sum.map .mid .mid (rightChild b) := by rfl

@[simp, grind =]
theorem rightChild_right {l m r : TernaryTree} (b : BranchNode r) :
    rightChild (.right b : BranchNode (.branch l m r)) =
      Sum.map .right .right (rightChild b) := by rfl

private theorem sum_map_left_injective {l m r : TernaryTree} :
    Function.Injective (Sum.map BranchNode.left LeafNode.left : Node l → Node (.branch l m r)) := by
  intro x y h; cases x <;> cases y <;> cases h <;> rfl

private theorem sum_map_mid_injective {l m r : TernaryTree} :
    Function.Injective (Sum.map BranchNode.mid LeafNode.mid : Node m → Node (.branch l m r)) := by
  intro x y h; cases x <;> cases y <;> cases h <;> rfl

private theorem sum_map_right_injective {l m r : TernaryTree} :
    Function.Injective
      (Sum.map BranchNode.right LeafNode.right : Node r → Node (.branch l m r)) := by
  intro x y h; cases x <;> cases y <;> cases h <;> rfl

/-- The left and middle children of any branching node are distinct. -/
theorem leftChild_ne_midChild {T : TernaryTree} (b : BranchNode T) :
    leftChild b ≠ midChild b := by
  induction b with
  | @root l m r => cases h1 : rootNode l <;> cases h2 : rootNode m <;> simp [h1, h2]
  | left _ ih => exact fun h ↦ ih (sum_map_left_injective h)
  | mid _ ih => exact fun h ↦ ih (sum_map_mid_injective h)
  | right _ ih => exact fun h ↦ ih (sum_map_right_injective h)

/-- The left and right children of any branching node are distinct. -/
theorem leftChild_ne_rightChild {T : TernaryTree} (b : BranchNode T) :
    leftChild b ≠ rightChild b := by
  induction b with
  | @root l m r => cases h1 : rootNode l <;> cases h2 : rootNode r <;> simp [h1, h2]
  | left _ ih => exact fun h ↦ ih (sum_map_left_injective h)
  | mid _ ih => exact fun h ↦ ih (sum_map_mid_injective h)
  | right _ ih => exact fun h ↦ ih (sum_map_right_injective h)

/-- The middle and right children of any branching node are distinct. -/
theorem midChild_ne_rightChild {T : TernaryTree} (b : BranchNode T) :
    midChild b ≠ rightChild b := by
  induction b with
  | @root l m r => cases h1 : rootNode m <;> cases h2 : rootNode r <;> simp [h1, h2]
  | left _ ih => exact fun h ↦ ih (sum_map_left_injective h)
  | mid _ ih => exact fun h ↦ ih (sum_map_mid_injective h)
  | right _ ih => exact fun h ↦ ih (sum_map_right_injective h)

/-- `IsChild u v` holds when `u` is a branching node and `v` is one of its three children. -/
def IsChild {T : TernaryTree} (u v : Node T) : Prop :=
  ∃ b : BranchNode T, u = Sum.inl b ∧
    (v = leftChild b ∨ v = midChild b ∨ v = rightChild b)

/-- Unfolding lemma for `IsChild`. -/
theorem isChild_iff {T : TernaryTree} (u v : Node T) :
    IsChild u v ↔ ∃ b : BranchNode T, u = Sum.inl b ∧
      (v = leftChild b ∨ v = midChild b ∨ v = rightChild b) := by rfl

/-- `IsDescendant u v` holds when `v` is reachable from `u` by parent-to-child steps. -/
def IsDescendant {T : TernaryTree} : Node T → Node T → Prop :=
  Relation.ReflTransGen IsChild

/-- Definitional formula for `IsDescendant`. -/
theorem isDescendant_def {T : TernaryTree} :
    (IsDescendant : Node T → Node T → Prop) = Relation.ReflTransGen IsChild := by rfl

/-- Unfolding lemma for `IsDescendant`. -/
theorem isDescendant_iff {T : TernaryTree} (u v : Node T) :
    IsDescendant u v ↔ Relation.ReflTransGen IsChild u v := by rfl

private theorem isChild_map_left {l m r : TernaryTree} {u v : Node l} (h : IsChild u v) :
    IsChild (T := .branch l m r) (Sum.map .left .left u) (Sum.map .left .left v) := by
  rcases h with ⟨b, rfl, rfl | rfl | rfl⟩
  · exact ⟨.left b, rfl, Or.inl rfl⟩
  · exact ⟨.left b, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨.left b, rfl, Or.inr (Or.inr rfl)⟩

private theorem isChild_map_mid {l m r : TernaryTree} {u v : Node m} (h : IsChild u v) :
    IsChild (T := .branch l m r) (Sum.map .mid .mid u) (Sum.map .mid .mid v) := by
  rcases h with ⟨b, rfl, rfl | rfl | rfl⟩
  · exact ⟨.mid b, rfl, Or.inl rfl⟩
  · exact ⟨.mid b, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨.mid b, rfl, Or.inr (Or.inr rfl)⟩

private theorem isChild_map_right {l m r : TernaryTree} {u v : Node r} (h : IsChild u v) :
    IsChild (T := .branch l m r) (Sum.map .right .right u) (Sum.map .right .right v) := by
  rcases h with ⟨b, rfl, rfl | rfl | rfl⟩
  · exact ⟨.right b, rfl, Or.inl rfl⟩
  · exact ⟨.right b, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨.right b, rfl, Or.inr (Or.inr rfl)⟩

/-- Every node of a ternary tree `T` is a descendant of `rootNode T`. -/
theorem isDescendant_rootNode (T : TernaryTree) (v : Node T) :
    IsDescendant (rootNode T) v := by
  induction T with
  | leaf =>
    rcases v with b | x
    · exact nomatch b
    · cases x; exact Relation.ReflTransGen.refl
  | branch l m r ihl ihm ihr =>
    rcases v with b | x
    · cases b with
      | root => exact Relation.ReflTransGen.refl
      | left b' =>
        exact Relation.ReflTransGen.head ⟨.root, rfl, Or.inl rfl⟩
          (((isDescendant_iff _ _).mp (ihl (Sum.inl b'))).lift
            (Sum.map BranchNode.left LeafNode.left) (fun _ _ ↦ isChild_map_left))
      | mid b' =>
        exact Relation.ReflTransGen.head ⟨.root, rfl, Or.inr (Or.inl rfl)⟩
          (((isDescendant_iff _ _).mp (ihm (Sum.inl b'))).lift
            (Sum.map BranchNode.mid LeafNode.mid) (fun _ _ ↦ isChild_map_mid))
      | right b' =>
        exact Relation.ReflTransGen.head ⟨.root, rfl, Or.inr (Or.inr rfl)⟩
          (((isDescendant_iff _ _).mp (ihr (Sum.inl b'))).lift
            (Sum.map BranchNode.right LeafNode.right) (fun _ _ ↦ isChild_map_right))
    · cases x with
      | left x' =>
        exact Relation.ReflTransGen.head ⟨.root, rfl, Or.inl rfl⟩
          (((isDescendant_iff _ _).mp (ihl (Sum.inr x'))).lift
            (Sum.map BranchNode.left LeafNode.left) (fun _ _ ↦ isChild_map_left))
      | mid x' =>
        exact Relation.ReflTransGen.head ⟨.root, rfl, Or.inr (Or.inl rfl)⟩
          (((isDescendant_iff _ _).mp (ihm (Sum.inr x'))).lift
            (Sum.map BranchNode.mid LeafNode.mid) (fun _ _ ↦ isChild_map_mid))
      | right x' =>
        exact Relation.ReflTransGen.head ⟨.root, rfl, Or.inr (Or.inr rfl)⟩
          (((isDescendant_iff _ _).mp (ihr (Sum.inr x'))).lift
            (Sum.map BranchNode.right LeafNode.right) (fun _ _ ↦ isChild_map_right))

/-! ### Section 2: Signed Ternary Trees and Phase Factors -/

/-- A signed ternary tree consists of a rooted ternary tree together with a root sign
(`true` for `+`, `false` for `-`). -/
@[ext]
structure SignedTree : Type where
  /-- The underlying rooted ternary tree. -/
  tree : TernaryTree
  /-- The sign of the root node (`true` for `+`, `false` for `-`). -/
  rootSign : Bool
  deriving DecidableEq, Repr

/-- Conjugation of a signed ternary tree flips its root sign. -/
@[expose]
def SignedTree.conj (S : SignedTree) : SignedTree :=
  ⟨S.tree, !S.rootSign⟩

@[simp, grind =] theorem SignedTree.conj_tree (S : SignedTree) : S.conj.tree = S.tree := rfl

@[simp, grind =] theorem SignedTree.conj_rootSign (S : SignedTree) : S.conj.rootSign =
  !S.rootSign := rfl

@[simp, grind =] theorem SignedTree.conj_conj (S : SignedTree) : S.conj.conj = S := by ext <;> simp

/-- Sign of a branching node: left and right children preserve the parent sign; the middle child
flips it. -/
def branchSign (rootSign : Bool) : {T : TernaryTree} → BranchNode T → Bool
  | _, .root => rootSign
  | _, .left b => branchSign rootSign b
  | _, .mid b => branchSign (!rootSign) b
  | _, .right b => branchSign rootSign b

@[simp, grind =] theorem branchSign_root (σ : Bool) {l m r : TernaryTree} :
    branchSign σ (.root : BranchNode (.branch l m r)) = σ := by rfl

@[simp, grind =] theorem branchSign_left (σ : Bool) {l m r : TernaryTree} (b : BranchNode l) :
    branchSign σ (.left b : BranchNode (.branch l m r)) = branchSign σ b := by rfl

@[simp, grind =] theorem branchSign_mid (σ : Bool) {l m r : TernaryTree} (b : BranchNode m) :
    branchSign σ (.mid b : BranchNode (.branch l m r)) = branchSign (!σ) b := by rfl

@[simp, grind =] theorem branchSign_right (σ : Bool) {l m r : TernaryTree} (b : BranchNode r) :
    branchSign σ (.right b : BranchNode (.branch l m r)) = branchSign σ b := by rfl

/-- Flipping the root sign flips every branching node's sign. -/
@[simp] theorem branchSign_not (σ : Bool) {T : TernaryTree} (b : BranchNode T) :
    branchSign (!σ) b = !branchSign σ b := by
  induction b generalizing σ with
  | root => rfl
  | left _ ih => exact ih σ
  | mid _ ih => exact ih (!σ)
  | right _ ih => exact ih σ

/-- Sign of a leaf determined from the root sign by the same propagation rule. -/
def leafSign (rootSign : Bool) : {T : TernaryTree} → LeafNode T → Bool
  | _, .leaf => rootSign
  | _, .left x => leafSign rootSign x
  | _, .mid x => leafSign (!rootSign) x
  | _, .right x => leafSign rootSign x

@[simp, grind =] theorem leafSign_leaf (σ : Bool) :
    leafSign σ (.leaf : LeafNode .leaf) = σ := by rfl

@[simp, grind =] theorem leafSign_left (σ : Bool) {l m r : TernaryTree} (x : LeafNode l) :
    leafSign σ (.left x : LeafNode (.branch l m r)) = leafSign σ x := by rfl

@[simp, grind =] theorem leafSign_mid (σ : Bool) {l m r : TernaryTree} (x : LeafNode m) :
    leafSign σ (.mid x : LeafNode (.branch l m r)) = leafSign (!σ) x := by rfl

@[simp, grind =] theorem leafSign_right (σ : Bool) {l m r : TernaryTree} (x : LeafNode r) :
    leafSign σ (.right x : LeafNode (.branch l m r)) = leafSign σ x := by rfl

/-- Flipping the root sign flips every leaf's sign. -/
@[simp]
theorem leafSign_not (σ : Bool) {T : TernaryTree} (x : LeafNode T) :
    leafSign (!σ) x = !leafSign σ x := by
  induction x generalizing σ with
  | leaf => rfl
  | left _ ih => exact ih σ
  | mid _ ih => exact ih (!σ)
  | right _ ih => exact ih σ

/-- Sign of an arbitrary node of a signed ternary tree `S`. -/
def nodeSign (S : SignedTree) : Node S.tree → Bool :=
  Sum.elim (branchSign S.rootSign) (leafSign S.rootSign)

/-- Definitional formula for `nodeSign`. -/
theorem nodeSign_def (S : SignedTree) :
    nodeSign S = Sum.elim (branchSign S.rootSign) (leafSign S.rootSign) := by rfl

@[simp, grind =] theorem nodeSign_inl (S : SignedTree) (b : BranchNode S.tree) :
    nodeSign S (Sum.inl b) = branchSign S.rootSign b := by rfl

@[simp, grind =] theorem nodeSign_inr (S : SignedTree) (x : LeafNode S.tree) :
    nodeSign S (Sum.inr x) = leafSign S.rootSign x := by rfl

@[simp] theorem nodeSign_rootNode (S : SignedTree) :
    nodeSign S (rootNode S.tree) = S.rootSign := by
  rcases S with ⟨T, σ⟩; cases T <;> simp [nodeSign_def]

@[simp] theorem nodeSign_conj (S : SignedTree) (u : Node S.tree) :
    nodeSign S.conj u = !nodeSign S u := by
  rcases S with ⟨T, σ⟩; dsimp only [SignedTree.conj] at u ⊢
  rcases u with b | x; exacts [branchSign_not σ b, leafSign_not σ x]

private theorem nodeSign_map_left (σ : Bool) {l m r : TernaryTree} (u : Node l) :
    nodeSign ⟨.branch l m r, σ⟩ (Sum.map .left .left u) = nodeSign ⟨l, σ⟩ u := by cases u <;> rfl

private theorem nodeSign_map_mid (σ : Bool) {l m r : TernaryTree} (u : Node m) :
    nodeSign ⟨.branch l m r, σ⟩ (Sum.map .mid .mid u) = nodeSign ⟨m, !σ⟩ u := by cases u <;> rfl

private theorem nodeSign_map_right (σ : Bool) {l m r : TernaryTree} (u : Node r) :
    nodeSign ⟨.branch l m r, σ⟩ (Sum.map .right .right u) = nodeSign ⟨r, σ⟩ u := by cases u <;> rfl

/-- The left child of any branching node has the same sign as its parent. -/
theorem nodeSign_leftChild (S : SignedTree) (b : BranchNode S.tree) :
    nodeSign S (leftChild b) = nodeSign S (Sum.inl b) := by
  rcases S with ⟨T, σ⟩; dsimp only at b ⊢
  induction b generalizing σ with
  | root => rw [leftChild_root, nodeSign_map_left, nodeSign_rootNode]; rfl
  | left _ ih => rw [leftChild_left, nodeSign_map_left, ih σ]; rfl
  | mid _ ih => rw [leftChild_mid, nodeSign_map_mid, ih (!σ)]; rfl
  | right _ ih => rw [leftChild_right, nodeSign_map_right, ih σ]; rfl

/-- The middle child of any branching node has the opposite sign to its parent. -/
theorem nodeSign_midChild (S : SignedTree) (b : BranchNode S.tree) :
    nodeSign S (midChild b) = !nodeSign S (Sum.inl b) := by
  rcases S with ⟨T, σ⟩; dsimp only at b ⊢
  induction b generalizing σ with
  | root => rw [midChild_root, nodeSign_map_mid, nodeSign_rootNode]; rfl
  | left _ ih => rw [midChild_left, nodeSign_map_left, ih σ]; rfl
  | mid _ ih => rw [midChild_mid, nodeSign_map_mid, ih (!σ)]; rfl
  | right _ ih => rw [midChild_right, nodeSign_map_right, ih σ]; rfl

/-- The right child of any branching node has the same sign as its parent. -/
theorem nodeSign_rightChild (S : SignedTree) (b : BranchNode S.tree) :
    nodeSign S (rightChild b) = nodeSign S (Sum.inl b) := by
  rcases S with ⟨T, σ⟩; dsimp only at b ⊢
  induction b generalizing σ with
  | root => rw [rightChild_root, nodeSign_map_right, nodeSign_rootNode]; rfl
  | left _ ih => rw [rightChild_left, nodeSign_map_left, ih σ]; rfl
  | mid _ ih => rw [rightChild_mid, nodeSign_map_mid, ih (!σ)]; rfl
  | right _ ih => rw [rightChild_right, nodeSign_map_right, ih σ]; rfl

private theorem card_filter_leafNode_branch {l m r : TernaryTree}
    (p : LeafNode (.branch l m r) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun x : LeafNode l ↦ p (.left x)).card +
      (Finset.univ.filter fun x : LeafNode m ↦ p (.mid x)).card +
      (Finset.univ.filter fun x : LeafNode r ↦ p (.right x)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    sum_leafNode_branch]

private theorem card_leafNode_sign_partition (T : TernaryTree) (σ : Bool) :
    (Finset.univ.filter fun x : LeafNode T ↦ leafSign σ x = σ).card +
      (Finset.univ.filter fun x : LeafNode T ↦ leafSign σ x = !σ).card =
      Fintype.card (LeafNode T) := by
  rw [← Finset.card_union_of_disjoint]
  · convert Finset.card_univ
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases leafSign σ x <;> cases σ <;> simp
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    rw [hx1] at hx2; cases σ <;> simp at hx2

/-- In a ternary tree of order `n` with root sign `σ`, exactly `n + 1` leaves carry sign `σ`. -/
theorem card_leafNode_eq_rootSign (T : TernaryTree) (σ : Bool) :
    (Finset.univ.filter fun l : LeafNode T ↦ leafSign σ l = σ).card = T.order + 1 := by
  induction T generalizing σ with
  | leaf =>
    have h : (Finset.univ.filter fun l : LeafNode .leaf ↦ leafSign σ l = σ) = Finset.univ := by
      ext l; cases l; simp
    rw [h, Finset.card_univ, card_leafNode]; simp
  | branch l m r ihl ihm ihr =>
    rw [card_filter_leafNode_branch]
    simp only [leafSign_left, leafSign_mid, leafSign_right]
    have hpart := card_leafNode_sign_partition m (!σ)
    simp only [Bool.not_not] at hpart
    have hm1 := ihm (!σ)
    have htot := card_leafNode m
    rw [ihl σ, ihr σ, TernaryTree.order_branch]
    omega

/-- In a ternary tree of order `n` with root sign `σ`, exactly `n` leaves carry sign `!σ`. -/
theorem card_leafNode_eq_not_rootSign (T : TernaryTree) (σ : Bool) :
    (Finset.univ.filter fun l : LeafNode T ↦ leafSign σ l = !σ).card = T.order := by
  have hpart := card_leafNode_sign_partition T σ
  rw [card_leafNode_eq_rootSign, card_leafNode] at hpart
  omega

/-- Signed leaf balance: leaves matching the root sign outnumber opposite-sign leaves by `1`. -/
theorem signedLeafBalance (T : TernaryTree) (σ : Bool) :
    ((Finset.univ.filter fun l : LeafNode T ↦ leafSign σ l = σ).card : ℤ) -
      ((Finset.univ.filter fun l : LeafNode T ↦ leafSign σ l = !σ).card : ℤ) = 1 := by
  rw [card_leafNode_eq_rootSign, card_leafNode_eq_not_rootSign]; omega

/-- The complex phase factor `∏ b, I * (±1)` attached to a signed ternary tree `S`. -/
def signFactor (S : SignedTree) : ℂ :=
  ∏ b : BranchNode S.tree, Complex.I * (if branchSign S.rootSign b then (1 : ℂ) else -1)

/-- Definitional formula for `signFactor`. -/
theorem signFactor_def (S : SignedTree) :
    signFactor S =
      ∏ b : BranchNode S.tree, Complex.I * (if branchSign S.rootSign b then (1 : ℂ) else -1) := by
  rfl

@[simp]
theorem signFactor_leaf (σ : Bool) : signFactor ⟨.leaf, σ⟩ = 1 := by
  rw [signFactor_def]
  have hEmpty : IsEmpty (BranchNode .leaf) := branchNodeLeafEquiv.isEmpty
  exact Finset.prod_eq_one fun b _ ↦ (IsEmpty.false b).elim

/-- Recursive factorization of `signFactor` on a branched tree. -/
theorem signFactor_branch (l m r : TernaryTree) (σ : Bool) :
    signFactor ⟨.branch l m r, σ⟩ =
      (Complex.I * (if σ then (1 : ℂ) else -1)) *
      signFactor ⟨l, σ⟩ * signFactor ⟨m, !σ⟩ * signFactor ⟨r, σ⟩ := by
  simp only [signFactor_def, prod_branchNode_branch, branchSign_root, branchSign_left,
    branchSign_mid, branchSign_right]

/-- Conjugating a signed tree conjugates its complex phase factor. -/
theorem signFactor_conj (S : SignedTree) :
    signFactor S.conj = starRingEnd ℂ (signFactor S) := by
  rcases S with ⟨T, σ⟩; dsimp only [SignedTree.conj]
  rw [signFactor_def, signFactor_def, map_prod]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [branchSign_not, map_mul, Complex.conj_I]
  cases h : branchSign σ b <;> simp

/-- Conjugating a signed tree multiplies its phase factor by `(-1) ^ S.tree.order`. -/
theorem signFactor_conj_eq_neg_one_pow (S : SignedTree) :
    signFactor S.conj = (-1 : ℂ) ^ S.tree.order * signFactor S := by
  rcases S with ⟨T, σ⟩; dsimp only [SignedTree.conj]
  rw [signFactor_def, signFactor_def, ← card_branchNode T, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [branchSign_not]
  cases h : branchSign σ b <;> simp

/-! ### Section 3: Couples and Paired Trees -/

/-- Sign of a leaf in a couple `(Tpos, Tneg)` where `Tpos` has root sign `+` (`true`) and `Tneg`
has root sign `-` (`false`). -/
def coupleLeafSign {Tpos Tneg : TernaryTree} : LeafNode Tpos ⊕ LeafNode Tneg → Bool :=
  Sum.elim (leafSign true) (leafSign false)

/-- Definitional formula for `coupleLeafSign`. -/
theorem coupleLeafSign_def {Tpos Tneg : TernaryTree} :
    (coupleLeafSign : LeafNode Tpos ⊕ LeafNode Tneg → Bool) =
      Sum.elim (leafSign true) (leafSign false) := by rfl

@[simp, grind =]
theorem coupleLeafSign_inl {Tpos Tneg : TernaryTree} (l : LeafNode Tpos) :
    coupleLeafSign (Tneg := Tneg) (Sum.inl l) = leafSign true l := by rfl

@[simp, grind =]
theorem coupleLeafSign_inr {Tpos Tneg : TernaryTree} (l : LeafNode Tneg) :
    coupleLeafSign (Tpos := Tpos) (Sum.inr l) = leafSign false l := by rfl

/-- Swapping the two trees in a couple flips `coupleLeafSign`. -/
@[simp]
theorem coupleLeafSign_swap {Tpos Tneg : TernaryTree} (u : LeafNode Tpos ⊕ LeafNode Tneg) :
    coupleLeafSign u.swap = !coupleLeafSign u := by
  cases u with
  | inl l => simpa [coupleLeafSign_inr, coupleLeafSign_inl] using leafSign_not true l
  | inr l => simpa [coupleLeafSign_inl, coupleLeafSign_inr] using leafSign_not false l

/-- A couple consists of a `+`-signed ternary tree `posTree`, a `-`-signed ternary tree `negTree`,
and an opposite-sign pairing of the disjoint union of their leaf sets. -/
structure Couple : Type where
  /-- The positively signed ternary tree (root sign `true`). -/
  posTree : TernaryTree
  /-- The negatively signed ternary tree (root sign `false`). -/
  negTree : TernaryTree
  /-- Partition of all leaves of `posTree` and `negTree`. -/
  pairing : Finpartition (Finset.univ : Finset (LeafNode posTree ⊕ LeafNode negTree))
  /-- Every block of `pairing` has cardinality `2`. -/
  isPairing : pairing.IsPairing
  /-- Paired leaves carry opposite signs. -/
  oppositeSign : ∀ B ∈ pairing.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
    coupleLeafSign u ≠ coupleLeafSign v

/-- The order of a couple is the sum of the orders of its two constituent ternary trees. -/
def Couple.order (Q : Couple) : ℕ :=
  Q.posTree.order + Q.negTree.order

/-- Definitional formula for `Couple.order`. -/
theorem Couple.order_def (Q : Couple) : Q.order = Q.posTree.order + Q.negTree.order := by rfl

/-- A couple of order `n` has exactly `n + 1` leaf pairs. -/
theorem Couple.card_parts (Q : Couple) : Q.pairing.parts.card = Q.order + 1 := by
  have htwo := Q.isPairing.card_eq_two_mul
  have huniv : (Finset.univ : Finset (LeafNode Q.posTree ⊕ LeafNode Q.negTree)).card =
      2 * (Q.order + 1) := by
    rw [Finset.card_univ, Fintype.card_sum, card_leafNode, card_leafNode, Couple.order_def]
    omega
  omega

private theorem diagPartition_supIndep (T : TernaryTree) :
    Finset.SupIndep
      (Finset.univ.image fun l : LeafNode T ↦
        ({Sum.inl l, Sum.inr l} : Finset (LeafNode T ⊕ LeafNode T))) id := by
  rw [Finset.supIndep_iff_pairwiseDisjoint]
  intro B₁ hB₁ B₂ hB₂ hne
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hB₁ hB₂
  rcases hB₁ with ⟨l₁, rfl⟩
  rcases hB₂ with ⟨l₂, rfl⟩
  have hl : l₁ ≠ l₂ := fun h ↦ hne (h ▸ rfl)
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> simp_all

private theorem diagPartition_sup_parts (T : TernaryTree) :
    (Finset.univ.image fun l : LeafNode T ↦
      ({Sum.inl l, Sum.inr l} : Finset (LeafNode T ⊕ LeafNode T))).sup id =
      Finset.univ := by
  ext x
  simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
  rcases x with l | l
  · exact ⟨{Sum.inl l, Sum.inr l}, ⟨l, rfl⟩, Finset.mem_insert_self _ _⟩
  · exact ⟨{Sum.inl l, Sum.inr l}, ⟨l, rfl⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private theorem diagPartition_bot_notMem (T : TernaryTree) :
    ⊥ ∉ Finset.univ.image fun l : LeafNode T ↦
      ({Sum.inl l, Sum.inr l} : Finset (LeafNode T ⊕ LeafNode T)) := by
  simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro l
  exact Finset.insert_ne_empty _ _

private def diagPartition (T : TernaryTree) :
    Finpartition (Finset.univ : Finset (LeafNode T ⊕ LeafNode T)) where
  parts := Finset.univ.image fun l : LeafNode T ↦
    ({Sum.inl l, Sum.inr l} : Finset (LeafNode T ⊕ LeafNode T))
  supIndep := diagPartition_supIndep T
  sup_parts := diagPartition_sup_parts T
  bot_notMem := diagPartition_bot_notMem T

private theorem diag_isPairing (T : TernaryTree) : (diagPartition T).IsPairing := by
  rw [Finpartition.isPairing_iff]
  intro B hB
  simp only [diagPartition, Finset.mem_image, Finset.mem_univ, true_and] at hB
  rcases hB with ⟨l, rfl⟩
  exact Finset.card_pair (by simp)

private theorem diag_oppositeSign (T : TernaryTree) :
    ∀ B ∈ (diagPartition T).parts,
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        coupleLeafSign (Tpos := T) (Tneg := T) u ≠
          coupleLeafSign (Tpos := T) (Tneg := T) v := by
  intro B hB u hu v hv huv
  simp only [diagPartition, Finset.mem_image, Finset.mem_univ, true_and] at hB
  rcases hB with ⟨l, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have h : leafSign false l = !leafSign true l := by simpa using leafSign_not true l
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all

/-- The diagonal couple pairing two copies of a ternary tree `T` leaf-for-leaf across the two
trees (with no siblings paired). -/
def Couple.diag (T : TernaryTree) : Couple where
  posTree := T
  negTree := T
  pairing := diagPartition T
  isPairing := diag_isPairing T
  oppositeSign := diag_oppositeSign T

@[simp, grind =] theorem Couple.diag_posTree (T : TernaryTree) :
    (Couple.diag T).posTree = T := by rfl

@[simp, grind =] theorem Couple.diag_negTree (T : TernaryTree) :
    (Couple.diag T).negTree = T := by rfl

@[simp, grind =] theorem Couple.diag_order (T : TernaryTree) :
    (Couple.diag T).order = 2 * T.order := by
  simp only [Couple.order_def, Couple.diag_posTree, Couple.diag_negTree]; omega

/-- Explicit heterogeneous description of the leaf-pair blocks of `Couple.diag T`. -/
theorem Couple.diag_pairing_parts_heq (T : TernaryTree) :
    HEq (Couple.diag T).pairing.parts
      (Finset.univ.image fun l : LeafNode T ↦
        ({Sum.inl l, Sum.inr l} : Finset (LeafNode T ⊕ LeafNode T))) := by rfl

/-- The trivial couple consisting of two single-leaf trees paired together. -/
def Couple.trivial : Couple := Couple.diag .leaf

@[simp, grind =] theorem Couple.trivial_posTree : Couple.trivial.posTree = .leaf := by rfl

@[simp, grind =] theorem Couple.trivial_negTree : Couple.trivial.negTree = .leaf := by rfl

@[simp, grind =] theorem Couple.trivial_order : Couple.trivial.order = 0 := by rfl

private theorem mapFinpartitionUniv_supIndep {α β : Type} [Fintype α]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (P : Finpartition (Finset.univ : Finset α)) :
    Finset.SupIndep (P.parts.image (Finset.map e.toEmbedding)) id := by
  rw [Finset.supIndep_iff_pairwiseDisjoint]
  intro B₁ hB₁ B₂ hB₂ hne
  rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
  rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
  have hAne : A₁ ≠ A₂ := fun h ↦ hne (congrArg (Finset.map e.toEmbedding) h)
  have hdisj : Disjoint A₁ A₂ := P.disjoint hA₁ hA₂ hAne
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left] at hdisj ⊢
  intro x hx₁ hx₂
  rcases Finset.mem_map.mp hx₁ with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_map.mp hx₂ with ⟨a₂, ha₂, heq⟩
  exact hdisj ha₁ (e.injective heq.symm ▸ ha₂)

private theorem mapFinpartitionUniv_sup_parts {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (P : Finpartition (Finset.univ : Finset α)) :
    (P.parts.image (Finset.map e.toEmbedding)).sup id = Finset.univ := by
  ext y
  simp only [Finset.mem_sup, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
  obtain ⟨A, hA, ha⟩ := P.exists_mem (Finset.mem_univ (e.symm y))
  exact ⟨A.map e.toEmbedding, ⟨A, hA, rfl⟩,
    Finset.mem_map.mpr ⟨e.symm y, ha, e.apply_symm_apply y⟩⟩

private theorem mapFinpartitionUniv_bot_notMem {α β : Type} [Fintype α]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (P : Finpartition (Finset.univ : Finset α)) :
    ⊥ ∉ P.parts.image (Finset.map e.toEmbedding) := by
  simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
  intro A hA hmap
  exact P.ne_bot hA (Finset.map_eq_empty.mp hmap)

private def mapFinpartitionUniv {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (P : Finpartition (Finset.univ : Finset α)) : Finpartition (Finset.univ : Finset β) where
  parts := P.parts.image (Finset.map e.toEmbedding)
  supIndep := mapFinpartitionUniv_supIndep e P
  sup_parts := mapFinpartitionUniv_sup_parts e P
  bot_notMem := mapFinpartitionUniv_bot_notMem e P

private theorem conj_isPairing (Q : Couple) :
    (mapFinpartitionUniv (Equiv.sumComm _ _) Q.pairing).IsPairing := by
  rw [Finpartition.isPairing_iff]
  intro B hB
  rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
  rw [Finset.card_map]
  exact Finpartition.isPairing_iff.mp Q.isPairing A hA

private theorem conj_oppositeSign (Q : Couple) :
    ∀ B ∈ (mapFinpartitionUniv (Equiv.sumComm _ _) Q.pairing).parts,
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        coupleLeafSign (Tpos := Q.negTree) (Tneg := Q.posTree) u ≠
          coupleLeafSign (Tpos := Q.negTree) (Tneg := Q.posTree) v := by
  intro B hB u hu v hv huv
  rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
  rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h ↦ huv (by simp [h])
  have hopp := Q.oppositeSign A hA a ha b hb hab
  simpa [Equiv.toEmbedding_apply, Equiv.sumComm_apply] using hopp

/-- Conjugation of a couple swaps `posTree` and `negTree` and transports the leaf pairing along
`Equiv.sumComm`. -/
def Couple.conj (Q : Couple) : Couple where
  posTree := Q.negTree
  negTree := Q.posTree
  pairing := mapFinpartitionUniv (Equiv.sumComm _ _) Q.pairing
  isPairing := conj_isPairing Q
  oppositeSign := conj_oppositeSign Q

@[simp, grind =] theorem Couple.conj_posTree (Q : Couple) :
    Q.conj.posTree = Q.negTree := by rfl

@[simp, grind =] theorem Couple.conj_negTree (Q : Couple) :
    Q.conj.negTree = Q.posTree := by rfl

@[simp] theorem Couple.conj_order (Q : Couple) : Q.conj.order = Q.order := by
  simp [Couple.order_def, Nat.add_comm]

/-- Explicit heterogeneous description of the transported leaf-pair blocks of `Q.conj`. -/
theorem Couple.conj_pairing_parts_heq (Q : Couple) :
    HEq Q.conj.pairing.parts
      (Q.pairing.parts.image (Finset.map (Equiv.sumComm _ _).toEmbedding)) := by rfl

/-- The complex phase factor of a couple `Q` is the product of the phase factors of its two
signed trees. -/
def Couple.signFactor (Q : Couple) : ℂ :=
  SignedTernaryTree.signFactor ⟨Q.posTree, true⟩ *
    SignedTernaryTree.signFactor ⟨Q.negTree, false⟩

/-- Definitional formula for `Couple.signFactor`. -/
theorem Couple.signFactor_def (Q : Couple) :
    Q.signFactor =
      SignedTernaryTree.signFactor ⟨Q.posTree, true⟩ *
        SignedTernaryTree.signFactor ⟨Q.negTree, false⟩ := by rfl

/-- Conjugating a couple conjugates its complex phase factor. -/
theorem Couple.signFactor_conj (Q : Couple) :
    Q.conj.signFactor = starRingEnd ℂ Q.signFactor := by
  rw [Couple.signFactor_def, Couple.signFactor_def, Couple.conj_posTree, Couple.conj_negTree,
    map_mul, mul_comm (starRingEnd ℂ _)]
  exact congrArg₂ (· * ·)
    (SignedTernaryTree.signFactor_conj ⟨Q.negTree, false⟩)
    (SignedTernaryTree.signFactor_conj ⟨Q.posTree, true⟩)

/-- A paired tree is a signed ternary tree together with an opposite-sign pairing on a chosen
subset of its leaves. -/
structure PairedTree : Type where
  /-- The underlying signed ternary tree. -/
  signedTree : SignedTree
  /-- The subset of leaves participating in the pairing. -/
  pairedLeaves : Finset (LeafNode signedTree.tree)
  /-- Partition of `pairedLeaves` into pairs. -/
  pairing : Finpartition pairedLeaves
  /-- Every block of `pairing` has cardinality `2`. -/
  isPairing : pairing.IsPairing
  /-- Paired leaves carry opposite signs. -/
  oppositeSign : ∀ B ∈ pairing.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
    leafSign signedTree.rootSign u ≠ leafSign signedTree.rootSign v

/-- A paired tree is saturated if exactly one leaf remains unpaired. -/
def PairedTree.IsSaturated (P : PairedTree) : Prop :=
  (Finset.univ \ P.pairedLeaves).card = 1

/-- Unfolding lemma for `PairedTree.IsSaturated`. -/
theorem PairedTree.isSaturated_iff (P : PairedTree) :
    P.IsSaturated ↔ (Finset.univ \ P.pairedLeaves).card = 1 := by rfl

/-- At most `2 * order` leaves of a signed tree can be paired. -/
theorem PairedTree.card_pairedLeaves_le (P : PairedTree) :
    P.pairedLeaves.card ≤ 2 * P.signedTree.tree.order := by
  have htwo := P.isPairing.card_eq_two_mul
  have hle : P.pairedLeaves.card ≤ Fintype.card (LeafNode P.signedTree.tree) :=
    Finset.card_le_univ _
  rw [card_leafNode] at hle
  omega

/-- A paired tree is saturated if and only if its pairing has `order` pairs. -/
theorem PairedTree.isSaturated_iff_card_parts (P : PairedTree) :
    P.IsSaturated ↔ P.pairing.parts.card = P.signedTree.tree.order := by
  rw [PairedTree.isSaturated_iff, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, card_leafNode, P.isPairing.card_eq_two_mul]
  have hle : 2 * P.pairing.parts.card ≤ 2 * P.signedTree.tree.order + 1 := by
    rw [← P.isPairing.card_eq_two_mul, ← card_leafNode]
    exact Finset.card_le_univ _
  omega

/-! ### Section 4: Abelian-Group Decorations -/

section Decorations

variable {A : Type*} [AddCommGroup A]

/-- Recursively evaluate a decoration on all nodes of `T` from prescribed leaf values, enforcing
`k_n = k_{n_1} - k_{n_2} + k_{n_3}` at every branching node. -/
def evalTreeDecoration : (T : TernaryTree) → (LeafNode T → A) → Node T → A
  | .leaf, _, Sum.inl b => nomatch b
  | .leaf, f, Sum.inr .leaf => f .leaf
  | .branch l m r, f, Sum.inl .root =>
      evalTreeDecoration l (f ∘ LeafNode.left) (rootNode l) -
      evalTreeDecoration m (f ∘ LeafNode.mid) (rootNode m) +
      evalTreeDecoration r (f ∘ LeafNode.right) (rootNode r)
  | .branch l _ _, f, Sum.inl (.left b) => evalTreeDecoration l (f ∘ LeafNode.left) (Sum.inl b)
  | .branch _ m _, f, Sum.inl (.mid b) => evalTreeDecoration m (f ∘ LeafNode.mid) (Sum.inl b)
  | .branch _ _ r, f, Sum.inl (.right b) => evalTreeDecoration r (f ∘ LeafNode.right) (Sum.inl b)
  | .branch l _ _, f, Sum.inr (.left x) => evalTreeDecoration l (f ∘ LeafNode.left) (Sum.inr x)
  | .branch _ m _, f, Sum.inr (.mid x) => evalTreeDecoration m (f ∘ LeafNode.mid) (Sum.inr x)
  | .branch _ _ r, f, Sum.inr (.right x) => evalTreeDecoration r (f ∘ LeafNode.right) (Sum.inr x)

@[simp, grind =] theorem evalTreeDecoration_root_branch (l m r : TernaryTree)
    (f : LeafNode (.branch l m r) → A) :
    evalTreeDecoration (.branch l m r) f (Sum.inl .root) =
      evalTreeDecoration l (f ∘ LeafNode.left) (rootNode l) -
      evalTreeDecoration m (f ∘ LeafNode.mid) (rootNode m) +
      evalTreeDecoration r (f ∘ LeafNode.right) (rootNode r) := by rfl

@[simp, grind =] theorem evalTreeDecoration_inl_left {l m r : TernaryTree}
    (f : LeafNode (.branch l m r) → A) (b : BranchNode l) :
    evalTreeDecoration (.branch l m r) f (Sum.inl (.left b)) =
      evalTreeDecoration l (f ∘ LeafNode.left) (Sum.inl b) := by rfl

@[simp, grind =] theorem evalTreeDecoration_inl_mid {l m r : TernaryTree}
    (f : LeafNode (.branch l m r) → A) (b : BranchNode m) :
    evalTreeDecoration (.branch l m r) f (Sum.inl (.mid b)) =
      evalTreeDecoration m (f ∘ LeafNode.mid) (Sum.inl b) := by rfl

@[simp, grind =] theorem evalTreeDecoration_inl_right {l m r : TernaryTree}
    (f : LeafNode (.branch l m r) → A) (b : BranchNode r) :
    evalTreeDecoration (.branch l m r) f (Sum.inl (.right b)) =
      evalTreeDecoration r (f ∘ LeafNode.right) (Sum.inl b) := by rfl

@[simp, grind =] theorem evalTreeDecoration_map_left {l m r : TernaryTree}
    (f : LeafNode (.branch l m r) → A) (u : Node l) :
    evalTreeDecoration (.branch l m r) f (Sum.map .left .left u) =
      evalTreeDecoration l (f ∘ LeafNode.left) u := by cases u <;> rfl

@[simp, grind =] theorem evalTreeDecoration_map_mid {l m r : TernaryTree}
    (f : LeafNode (.branch l m r) → A) (u : Node m) :
    evalTreeDecoration (.branch l m r) f (Sum.map .mid .mid u) =
      evalTreeDecoration m (f ∘ LeafNode.mid) u := by cases u <;> rfl

@[simp, grind =] theorem evalTreeDecoration_map_right {l m r : TernaryTree}
    (f : LeafNode (.branch l m r) → A) (u : Node r) :
    evalTreeDecoration (.branch l m r) f (Sum.map .right .right u) =
      evalTreeDecoration r (f ∘ LeafNode.right) u := by cases u <;> rfl

/-- `evalTreeDecoration T f` recovers `f` on every leaf of `T`. -/
@[simp, grind =] theorem evalTreeDecoration_inr (T : TernaryTree) (f : LeafNode T → A)
    (x : LeafNode T) : evalTreeDecoration T f (Sum.inr x) = f x := by
  induction x with
  | leaf => rfl
  | left x ih => exact ih (f ∘ LeafNode.left)
  | mid x ih => exact ih (f ∘ LeafNode.mid)
  | right x ih => exact ih (f ∘ LeafNode.right)

/-- A node assignment `k : Node T → A` is a tree decoration if every branching node satisfies
`k(n) = k(leftChild n) - k(midChild n) + k(rightChild n)`. -/
def IsTreeDecoration (T : TernaryTree) (k : Node T → A) : Prop :=
  ∀ b : BranchNode T, k (Sum.inl b) = k (leftChild b) - k (midChild b) + k (rightChild b)

/-- Unfolding lemma for `IsTreeDecoration`. -/
theorem isTreeDecoration_iff (T : TernaryTree) (k : Node T → A) :
    IsTreeDecoration T k ↔
      ∀ b : BranchNode T, k (Sum.inl b) = k (leftChild b) - k (midChild b) + k (rightChild b) := by
  rfl

/-- `evalTreeDecoration T f` satisfies the branching decoration law at every branching node. -/
theorem isTreeDecoration_evalTreeDecoration (T : TernaryTree) (f : LeafNode T → A) :
    IsTreeDecoration T (evalTreeDecoration T f) := by
  intro b
  induction b with
  | root => simp
  | left _ ih => simpa using ih (f ∘ LeafNode.left)
  | mid _ ih => simpa using ih (f ∘ LeafNode.mid)
  | right _ ih => simpa using ih (f ∘ LeafNode.right)

private theorem isTreeDecoration_left {l m r : TernaryTree} {k : Node (.branch l m r) → A}
    (hk : IsTreeDecoration (.branch l m r) k) :
    IsTreeDecoration l (k ∘ Sum.map .left .left) := fun b ↦ by
  simpa [Function.comp_apply] using hk (.left b)

private theorem isTreeDecoration_mid {l m r : TernaryTree} {k : Node (.branch l m r) → A}
    (hk : IsTreeDecoration (.branch l m r) k) :
    IsTreeDecoration m (k ∘ Sum.map .mid .mid) := fun b ↦ by
  simpa [Function.comp_apply] using hk (.mid b)

private theorem isTreeDecoration_right {l m r : TernaryTree} {k : Node (.branch l m r) → A}
    (hk : IsTreeDecoration (.branch l m r) k) :
    IsTreeDecoration r (k ∘ Sum.map .right .right) := fun b ↦ by
  simpa [Function.comp_apply] using hk (.right b)

/-- Every tree decoration is uniquely determined by its restriction to leaves. -/
theorem IsTreeDecoration.eq_evalTreeDecoration {T : TernaryTree} {k : Node T → A}
    (hk : IsTreeDecoration T k) :
    k = evalTreeDecoration T (fun l ↦ k (Sum.inr l)) := by
  induction T with
  | leaf =>
    funext u; rcases u with b | ⟨⟩
    · exact nomatch b
    · simp
  | branch l m r ihl ihm ihr =>
    have hl := ihl (isTreeDecoration_left hk)
    have hm := ihm (isTreeDecoration_mid hk)
    have hr := ihr (isTreeDecoration_right hk)
    funext u; rcases u with b | x
    · cases b with
      | root =>
        have hroot := hk .root
        simp only [leftChild_root, midChild_root, rightChild_root] at hroot
        rw [hroot, evalTreeDecoration_root_branch]
        rw [show k (Sum.map .left .left (rootNode l)) =
              evalTreeDecoration l ((fun x ↦ k (Sum.inr x)) ∘ LeafNode.left) (rootNode l)
            from congrFun hl (rootNode l),
          show k (Sum.map .mid .mid (rootNode m)) =
              evalTreeDecoration m ((fun x ↦ k (Sum.inr x)) ∘ LeafNode.mid) (rootNode m)
            from congrFun hm (rootNode m),
          show k (Sum.map .right .right (rootNode r)) =
              evalTreeDecoration r ((fun x ↦ k (Sum.inr x)) ∘ LeafNode.right) (rootNode r)
            from congrFun hr (rootNode r)]
      | left b' => exact congrFun hl (Sum.inl b')
      | mid b' => exact congrFun hm (Sum.inl b')
      | right b' => exact congrFun hr (Sum.inl b')
    · cases x <;> simp

/-- Characterization of tree decorations as evaluations of their leaf restrictions. -/
theorem isTreeDecoration_iff_eq_evalTreeDecoration {T : TernaryTree} {k : Node T → A} :
    IsTreeDecoration T k ↔ k = evalTreeDecoration T (fun l ↦ k (Sum.inr l)) :=
  ⟨fun hk ↦ hk.eq_evalTreeDecoration, fun h ↦ h ▸ isTreeDecoration_evalTreeDecoration T _⟩

/-- Canonical equivalence between tree decorations on `T` and arbitrary leaf assignments. -/
def treeDecorationEquivLeafVal (T : TernaryTree) :
    {k : Node T → A // IsTreeDecoration T k} ≃ (LeafNode T → A) where
  toFun k l := k.1 (Sum.inr l)
  invFun f := ⟨evalTreeDecoration T f, isTreeDecoration_evalTreeDecoration T f⟩
  left_inv k := Subtype.ext k.2.eq_evalTreeDecoration.symm
  right_inv f := funext (evalTreeDecoration_inr T f)

@[simp, grind =] theorem treeDecorationEquivLeafVal_apply (T : TernaryTree)
    (k : {k : Node T → A // IsTreeDecoration T k}) (l : LeafNode T) :
    treeDecorationEquivLeafVal T k l = k.1 (Sum.inr l) := by rfl

@[simp, grind =] theorem treeDecorationEquivLeafVal_symm_apply (T : TernaryTree)
    (f : LeafNode T → A) :
    ((treeDecorationEquivLeafVal T).symm f).1 = evalTreeDecoration T f := by rfl

/-- Signed leaf sum identity: for any tree decoration `k` and root sign `σ`, the signed root
value equals the signed sum of the leaf values. -/
theorem rootVal_eq_signed_sum_leaves {T : TernaryTree} {k : Node T → A}
    (hk : IsTreeDecoration T k) (σ : Bool) :
    (if σ then (1 : ℤ) else -1) • k (rootNode T) =
      ∑ l : LeafNode T, (if leafSign σ l then (1 : ℤ) else -1) • k (Sum.inr l) := by
  induction T generalizing σ with
  | leaf =>
    rw [← Equiv.sum_comp leafNodeLeafEquiv.symm, Fintype.sum_unique]
    cases σ <;> simp [leafNodeLeafEquiv]
  | branch l m r ihl ihm ihr =>
    rw [rootNode_branch, hk .root, leftChild_root, midChild_root, rightChild_root,
      sum_leafNode_branch]
    have hl := ihl (isTreeDecoration_left hk) σ
    have hm := ihm (isTreeDecoration_mid hk) (!σ)
    have hr := ihr (isTreeDecoration_right hk) σ
    simp only [Function.comp_apply, Sum.map_inr] at hl hm hr
    simp only [leafSign_left, leafSign_mid, leafSign_right]
    rw [← hl, ← hm, ← hr]
    cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, neg_one_zsmul, one_zsmul,
        sub_eq_add_neg, neg_add, neg_neg]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, one_zsmul, neg_one_zsmul,
        sub_eq_add_neg]

/-- A pair `(kPos, kNeg)` is a couple decoration of `Q` if each component is a tree decoration
and paired leaves carry identical values. -/
def IsCoupleDecoration (Q : Couple) (kPos : Node Q.posTree → A)
    (kNeg : Node Q.negTree → A) : Prop :=
  IsTreeDecoration Q.posTree kPos ∧
  IsTreeDecoration Q.negTree kNeg ∧
  ∀ B ∈ Q.pairing.parts, ∀ u ∈ B, ∀ v ∈ B,
    Sum.elim (kPos ∘ Sum.inr) (kNeg ∘ Sum.inr) u =
      Sum.elim (kPos ∘ Sum.inr) (kNeg ∘ Sum.inr) v

/-- Unfolding lemma for `IsCoupleDecoration`. -/
theorem isCoupleDecoration_iff (Q : Couple) (kPos : Node Q.posTree → A)
    (kNeg : Node Q.negTree → A) :
    IsCoupleDecoration Q kPos kNeg ↔
      IsTreeDecoration Q.posTree kPos ∧
      IsTreeDecoration Q.negTree kNeg ∧
      ∀ B ∈ Q.pairing.parts, ∀ u ∈ B, ∀ v ∈ B,
        Sum.elim (kPos ∘ Sum.inr) (kNeg ∘ Sum.inr) u =
          Sum.elim (kPos ∘ Sum.inr) (kNeg ∘ Sum.inr) v := by rfl

private theorem isCoupleDecoration_diag (T : TernaryTree) (f : LeafNode T → A) :
    IsCoupleDecoration (Couple.diag T) (evalTreeDecoration T f) (evalTreeDecoration T f) := by
  refine ⟨isTreeDecoration_evalTreeDecoration T f, isTreeDecoration_evalTreeDecoration T f, ?_⟩
  intro B hB u hu v hv
  rcases Finset.mem_image.mp hB with ⟨l, _, rfl⟩
  rcases Finset.mem_insert.mp hu with rfl | hu <;>
    rcases Finset.mem_insert.mp hv with rfl | hv
  · rfl
  · rw [Finset.mem_singleton.mp hv]; rfl
  · rw [Finset.mem_singleton.mp hu]; rfl
  · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]

/-- Fundamental couple root-equality theorem: in every abelian-group decoration of a couple `Q`,
the root values of the positive and negative trees coincide. -/
theorem IsCoupleDecoration.root_eq {Q : Couple} {kPos : Node Q.posTree → A}
    {kNeg : Node Q.negTree → A} (h : IsCoupleDecoration Q kPos kNeg) :
    kPos (rootNode Q.posTree) = kNeg (rootNode Q.negTree) := by
  let val : LeafNode Q.posTree ⊕ LeafNode Q.negTree → A :=
    Sum.elim (kPos ∘ Sum.inr) (kNeg ∘ Sum.inr)
  let g : LeafNode Q.posTree ⊕ LeafNode Q.negTree → A :=
    fun u ↦ (if coupleLeafSign u then (1 : ℤ) else -1) • val u
  have hsum_trees : (∑ u : LeafNode Q.posTree ⊕ LeafNode Q.negTree, g u) =
      kPos (rootNode Q.posTree) - kNeg (rootNode Q.negTree) := by
    rw [Fintype.sum_sum_type]
    have hpos := rootVal_eq_signed_sum_leaves h.1 true
    have hneg := rootVal_eq_signed_sum_leaves h.2.1 false
    simp only [↓reduceIte, Bool.false_eq_true, one_zsmul, neg_one_zsmul] at hpos hneg
    simp only [g, val, coupleLeafSign_inl, coupleLeafSign_inr, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply]
    rw [← hpos, ← hneg, sub_eq_add_neg]
  have hsum_parts : (∑ u : LeafNode Q.posTree ⊕ LeafNode Q.negTree, g u) = 0 := by
    have huniv : (Finset.univ : Finset (LeafNode Q.posTree ⊕ LeafNode Q.negTree)) =
        Q.pairing.parts.biUnion id := by
      rw [← Finset.sup_eq_biUnion, Q.pairing.sup_parts]
    rw [huniv, Finset.sum_biUnion (fun B₁ hB₁ B₂ hB₂ hne ↦ Q.pairing.disjoint hB₁ hB₂ hne)]
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    rcases Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp Q.isPairing B hB) with
      ⟨u, v, huv, rfl⟩
    rw [id_eq, Finset.sum_pair huv]
    have hval : val u = val v :=
      h.2.2 {u, v} hB u (Finset.mem_insert_self u {v}) v
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hsign : coupleLeafSign u ≠ coupleLeafSign v :=
      Q.oppositeSign {u, v} hB u (Finset.mem_insert_self u {v}) v
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
    dsimp only [g]
    rw [hval]
    cases hu : coupleLeafSign u <;> cases hv : coupleLeafSign v <;> simp_all
  exact sub_eq_zero.mp (hsum_trees.symm.trans hsum_parts)

end Decorations

/-! ### Section 5: Positive and Negative Witnesses -/

/-- The unique ternary tree of order `1`, consisting of a root branching node and three leaves. -/
@[expose]
def orderOneTree : TernaryTree :=
  .branch .leaf .leaf .leaf

/-- Definitional unfolding of `orderOneTree`. -/
theorem orderOneTree_def : orderOneTree = .branch .leaf .leaf .leaf := by rfl

@[simp, grind =] theorem orderOneTree_order : orderOneTree.order = 1 := by rfl

@[simp, grind =] theorem orderOneTree_leafCount : orderOneTree.leafCount = 3 := by rfl

/-- Positive witness: the `(1, 1)`-mini couple pairing two order-`1` trees leaf-for-leaf across
the two trees (with no siblings paired). -/
@[expose]
def miniCouple11 : Couple :=
  Couple.diag orderOneTree

/-- Definitional unfolding of `miniCouple11`. -/
theorem miniCouple11_def : miniCouple11 = Couple.diag orderOneTree := by rfl

@[simp, grind =] theorem miniCouple11_posTree : miniCouple11.posTree = orderOneTree := by rfl

@[simp, grind =] theorem miniCouple11_negTree : miniCouple11.negTree = orderOneTree := by rfl

/-- The `(1, 1)`-mini couple has order `2`. -/
theorem miniCouple11_order : miniCouple11.order = 2 := by rfl

/-- The `(1, 1)`-mini couple has `3` leaf pairs. -/
theorem miniCouple11_card_parts : miniCouple11.pairing.parts.card = 3 := by
  rw [miniCouple11.card_parts, miniCouple11_order]

private def miniCouple11LeafVal : LeafNode orderOneTree → (Fin 3 → ℤ)
  | .left .leaf => fun i ↦ if i = 0 then 1 else 0
  | .mid .leaf => fun i ↦ if i = 1 then 1 else 0
  | .right .leaf => fun i ↦ if i = 2 then 1 else 0

/-- Positive witness: `miniCouple11` admits a concrete decoration in `Fin 3 → ℤ` with nonzero
root value. -/
theorem exists_nonzero_decoration_miniCouple11 :
    ∃ (kPos : Node miniCouple11.posTree → (Fin 3 → ℤ))
      (kNeg : Node miniCouple11.negTree → (Fin 3 → ℤ)),
      IsCoupleDecoration miniCouple11 kPos kNeg ∧
      kPos (rootNode miniCouple11.posTree) ≠ 0 := by
  refine ⟨evalTreeDecoration orderOneTree miniCouple11LeafVal,
    evalTreeDecoration orderOneTree miniCouple11LeafVal,
    isCoupleDecoration_diag orderOneTree miniCouple11LeafVal, ?_⟩
  intro hzero
  have h0 : evalTreeDecoration orderOneTree miniCouple11LeafVal (rootNode orderOneTree) 0 = 0 :=
    congrFun hzero 0
  have hval : evalTreeDecoration orderOneTree miniCouple11LeafVal (rootNode orderOneTree) 0 = 1 :=
    rfl
  rw [hval] at h0
  exact one_ne_zero h0

/-- Positive witness: a saturated paired tree of order `1` obtained by pairing the left (`+`)
and middle (`-`) leaves of `.branch .leaf .leaf .leaf`, leaving the right leaf unpaired. -/
@[expose] def saturatedOrderOneTree : PairedTree where
  signedTree := ⟨.branch .leaf .leaf .leaf, true⟩
  pairedLeaves :=
    ({LeafNode.left .leaf, LeafNode.mid .leaf} :
      Finset (LeafNode (.branch .leaf .leaf .leaf)))
  pairing := Finpartition.indiscrete (Finset.insert_ne_empty _ _)
  isPairing := by
    rw [Finpartition.isPairing_iff]
    intro B hB
    rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hB
    subst hB
    exact Finset.card_pair (by intro h; cases h)
  oppositeSign := by
    intro B hB u hu v hv huv
    rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hB
    subst hB
    rcases Finset.mem_insert.mp hu with rfl | hu <;>
      rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (huv rfl).elim
    · rw [Finset.mem_singleton.mp hv]; decide
    · rw [Finset.mem_singleton.mp hu]; decide
    · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv; exact (huv rfl).elim

/-- Definitional unfolding of `saturatedOrderOneTree`. -/
theorem saturatedOrderOneTree_def :
    saturatedOrderOneTree =
      { signedTree := ⟨.branch .leaf .leaf .leaf, true⟩
        pairedLeaves :=
          ({LeafNode.left .leaf, LeafNode.mid .leaf} :
            Finset (LeafNode (.branch .leaf .leaf .leaf)))
        pairing := Finpartition.indiscrete (Finset.insert_ne_empty _ _)
        isPairing := saturatedOrderOneTree.isPairing
        oppositeSign := saturatedOrderOneTree.oppositeSign } := by rfl

/-- Underlying signed tree of `saturatedOrderOneTree`. -/
@[simp, grind =] theorem saturatedOrderOneTree_signedTree :
    saturatedOrderOneTree.signedTree = ⟨.branch .leaf .leaf .leaf, true⟩ := by rfl

/-- Underlying ternary tree of `saturatedOrderOneTree`. -/
theorem saturatedOrderOneTree_signedTree_tree :
    saturatedOrderOneTree.signedTree.tree = .branch .leaf .leaf .leaf := by rfl

/-- Root sign of `saturatedOrderOneTree`. -/
theorem saturatedOrderOneTree_signedTree_rootSign :
    saturatedOrderOneTree.signedTree.rootSign = true := by rfl

/-- Heterogeneous equality identifying `saturatedOrderOneTree.pairedLeaves`. -/
theorem saturatedOrderOneTree_pairedLeaves_heq :
    HEq saturatedOrderOneTree.pairedLeaves
      ({LeafNode.left .leaf, LeafNode.mid .leaf} :
        Finset (LeafNode (.branch .leaf .leaf .leaf))) := by rfl

/-- Heterogeneous equality identifying `saturatedOrderOneTree.pairing`. -/
theorem saturatedOrderOneTree_pairing_heq :
    HEq saturatedOrderOneTree.pairing
      (Finpartition.indiscrete
        (Finset.insert_ne_empty (LeafNode.left .leaf) ({LeafNode.mid .leaf} :
          Finset (LeafNode (.branch .leaf .leaf .leaf))))) := by rfl

/-- The witness `saturatedOrderOneTree` is saturated (`1` unpaired leaf). -/
theorem saturatedOrderOneTree_isSaturated : saturatedOrderOneTree.IsSaturated := by
  rw [PairedTree.isSaturated_iff_card_parts]
  rfl

/-- Negative witness: a single ternary tree has `2 * T.order + 1` leaves (odd cardinality), so no
finite partition of all its leaves is a pairing. -/
theorem not_exists_pairing_single_tree (T : TernaryTree) :
    ¬ ∃ P : Finpartition (Finset.univ : Finset (LeafNode T)), P.IsPairing := by
  rintro ⟨P, hP⟩
  refine Finpartition.not_isPairing_of_not_even (s := (Finset.univ : Finset (LeafNode T))) ?_ hP
  rw [Finset.card_univ, card_leafNode]
  exact Nat.not_even_iff_odd.mpr ⟨T.order, rfl⟩

end SignedTernaryTree

end
