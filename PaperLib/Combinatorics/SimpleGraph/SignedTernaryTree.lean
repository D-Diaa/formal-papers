/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Partition.Pairing
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# Signed Ternary Trees, Opposite-Sign Leaf Pairings, and Vector Decorations

This module develops the combinatorics of ordered ternary trees with signed child slots, signed
ternary trees and conjugation, opposite-sign leaf pairings on single trees (`PairedTernaryTree`)
and on opposite-root-sign pairs (`TernaryCouple`), and vector-valued decorations in an additive
commutative group `V`:

1. **Signs and child slots**: two-element sign group `{pos, neg}` with `ℤ`/`ℝ`/`ℂ` realizations
   and three ordered child slots `{left, mid, right}` with slot signs `(+1, -1, +1)`.
2. **Ordered ternary trees**: finite ternary trees with branch count `scale`, `leaves`,
   `branches`, `nodes`, `subtreeAt`, exact cardinalities `2 * scale + 1`, `scale`, `3 * scale + 1`,
   and the parity obstruction `not_isPairing_leaves`.
3. **Signed ternary trees**: root-signed trees, conjugation `conjugate`, and exact signed leaf
   counts `scale + 1` and `scale`.
4. **Couples and paired trees**: opposite-sign pairings (`TernaryCouple` with `2 * scale + 2`
   leaves and `scale + 1` positive and negative leaves; `PairedTernaryTree`, `IsSaturated`,
   `loneLeaf`, and completion `toTernaryCouple`).
5. **Vector decorations**: alternating child-sum decorations `IsTreeDecoration`, explicit
   construction `evalLeafDecoration`, uniqueness on `T.nodes`, signed leaf-sum formula, couple
   root identity `k (.pos, []) = k (.neg, [])`, and nontrivial scale-`2` / saturated witnesses.

## Main declarations

- `SimpleGraph.TreeSign`, `SimpleGraph.ChildSlot`, `SimpleGraph.pathSign`
- `SimpleGraph.TernaryTree`, `SimpleGraph.TernaryNodePath`, `SimpleGraph.TernaryTree.{scale,
  leaves, branches, nodes, subtreeAt, card_leaves_eq, card_branches_eq, card_nodes_eq,
  not_isPairing_leaves}`
- `SimpleGraph.SignedTernaryTree`, `SimpleGraph.SignedTernaryTree.{conjugate, leavesWithSign,
  card_leavesWithSign_rootSign, card_leavesWithSign_neg_rootSign}`
- `SimpleGraph.CoupleSide`, `SimpleGraph.CoupleNode`, `SimpleGraph.coupleLeaves`,
  `SimpleGraph.TernaryCouple`, `SimpleGraph.PairedTernaryTree`,
  `SimpleGraph.PairedTernaryTree.{IsSaturated, loneLeaf, toTernaryCouple}`
- `SimpleGraph.IsTreeDecoration`, `SimpleGraph.evalLeafDecoration`,
  `SimpleGraph.IsTreeDecoration.{eqOn_nodes_of_eqOn_leaves, sign_sum_leaves_eq_root}`,
  `SimpleGraph.IsCoupleDecoration`, `SimpleGraph.IsCoupleDecoration.root_eq`,
  `SimpleGraph.exists_nontrivial_ternaryCouple`,
  `SimpleGraph.exists_nontrivial_saturated_pairedTernaryTree`
-/

public section

open Finset

namespace SimpleGraph

section SignsAndSlots

/-- Two-element sign `{pos, neg}` labeling nodes and leaves of signed ternary trees. -/
inductive TreeSign : Type
  | pos
  | neg
  deriving DecidableEq, Repr, Inhabited

/-- Canonical finite type instance on `TreeSign`. -/
instance instFintypeTreeSign : Fintype TreeSign where
  elems := {.pos, .neg}
  complete s := by cases s <;> simp

/-- Sign inversion on `TreeSign`. -/
instance instNegTreeSign : Neg TreeSign where
  neg
    | .pos => .neg
    | .neg => .pos

/-- Sign multiplication on `TreeSign`, with `.pos` as the multiplicative identity. -/
instance instMulTreeSign : Mul TreeSign where
  mul
    | .pos, s => s
    | .neg, s => -s

namespace TreeSign

@[simp] theorem neg_pos : -(TreeSign.pos) = .neg := by rfl
@[simp] theorem neg_neg_sign : -(TreeSign.neg) = .pos := by rfl
@[simp] theorem neg_involutive (s : TreeSign) : -(-s) = s := by cases s <;> rfl
@[simp] theorem pos_mul (s : TreeSign) : TreeSign.pos * s = s := by rfl
@[simp] theorem neg_mul_left (s : TreeSign) : TreeSign.neg * s = -s := by rfl
@[simp] theorem mul_pos (s : TreeSign) : s * TreeSign.pos = s := by cases s <;> rfl
@[simp] theorem mul_neg_sign (s : TreeSign) : s * TreeSign.neg = -s := by cases s <;> rfl
theorem neg_mul (s t : TreeSign) : (-s) * t = -(s * t) := by cases s <;> cases t <;> rfl
theorem mul_neg (s t : TreeSign) : s * (-t) = -(s * t) := by cases s <;> cases t <;> rfl
theorem mul_comm (s t : TreeSign) : s * t = t * s := by cases s <;> cases t <;> rfl
theorem mul_assoc (s t u : TreeSign) : s * t * u = s * (t * u) := by
  cases s <;> cases t <;> cases u <;> rfl
@[simp] theorem mul_self (s : TreeSign) : s * s = .pos := by cases s <;> rfl
theorem eq_or_eq_neg (s t : TreeSign) : s = t ∨ s = -t := by cases s <;> cases t <;> simp
@[simp] theorem neg_inj {s t : TreeSign} : -s = -t ↔ s = t := by cases s <;> cases t <;> simp
theorem neg_ne_self (s : TreeSign) : -s ≠ s := by cases s <;> decide
theorem self_ne_neg (s : TreeSign) : s ≠ -s := (neg_ne_self s).symm

/-- The opposite sign `-s` of `s : TreeSign`. -/
def opp (s : TreeSign) : TreeSign := -s
theorem opp_def : TreeSign.opp = fun s ↦ -s := by rfl
@[simp] theorem opp_apply (s : TreeSign) : s.opp = -s := by rfl

/-- Integer realization of `TreeSign`: `.pos ↦ 1`, `.neg ↦ -1`. -/
def toInt : TreeSign → ℤ
  | .pos => 1
  | .neg => -1
theorem toInt_def : TreeSign.toInt = fun s ↦ match s with | .pos => 1 | .neg => -1 := by rfl
@[simp] theorem toInt_pos : TreeSign.pos.toInt = 1 := by rfl
@[simp] theorem toInt_negSign : TreeSign.neg.toInt = -1 := by rfl
@[simp] theorem toInt_neg (s : TreeSign) : (-s).toInt = -s.toInt := by cases s <;> decide
@[simp] theorem toInt_mul (s t : TreeSign) : (s * t).toInt = s.toInt * t.toInt := by
  cases s <;> cases t <;> decide
theorem toInt_ne_zero (s : TreeSign) : s.toInt ≠ 0 := by cases s <;> decide
@[simp] theorem toInt_mul_self (s : TreeSign) : s.toInt * s.toInt = 1 := by cases s <;> decide
theorem toInt_injective : Function.Injective TreeSign.toInt := by
  intro s t h; cases s <;> cases t <;> simp_all
@[simp] theorem toInt_inj {s t : TreeSign} : s.toInt = t.toInt ↔ s = t := toInt_injective.eq_iff

/-- Real realization of `TreeSign`: `.pos ↦ 1`, `.neg ↦ -1`. -/
def toReal (s : TreeSign) : ℝ := (s.toInt : ℝ)
theorem toReal_def : TreeSign.toReal = fun s ↦ (s.toInt : ℝ) := by rfl
theorem toReal_eq_toInt (s : TreeSign) : s.toReal = (s.toInt : ℝ) := by rfl
@[simp] theorem toReal_pos : TreeSign.pos.toReal = 1 := by simp [toReal]
@[simp] theorem toReal_negSign : TreeSign.neg.toReal = -1 := by simp [toReal]
@[simp] theorem toReal_neg (s : TreeSign) : (-s).toReal = -s.toReal := by simp [toReal]
@[simp] theorem toReal_mul (s t : TreeSign) : (s * t).toReal = s.toReal * t.toReal := by
  simp [toReal]
theorem toReal_injective : Function.Injective TreeSign.toReal := fun _ _ h ↦
  toInt_injective (Int.cast_injective h)

/-- Complex realization of `TreeSign`: `.pos ↦ 1`, `.neg ↦ -1`. -/
def toComplex (s : TreeSign) : ℂ := (s.toInt : ℂ)
theorem toComplex_def : TreeSign.toComplex = fun s ↦ (s.toInt : ℂ) := by rfl
theorem toComplex_eq_toInt (s : TreeSign) : s.toComplex = (s.toInt : ℂ) := by rfl
theorem toComplex_eq_toReal (s : TreeSign) : s.toComplex = (s.toReal : ℂ) := by
  simp [toComplex, toReal]
@[simp] theorem toComplex_pos : TreeSign.pos.toComplex = 1 := by simp [toComplex]
@[simp] theorem toComplex_negSign : TreeSign.neg.toComplex = -1 := by simp [toComplex]
@[simp] theorem toComplex_neg (s : TreeSign) : (-s).toComplex = -s.toComplex := by simp [toComplex]
@[simp] theorem toComplex_mul (s t : TreeSign) :
    (s * t).toComplex = s.toComplex * t.toComplex := by simp [toComplex]
theorem toComplex_injective : Function.Injective TreeSign.toComplex := fun _ _ h ↦
  toInt_injective (Int.cast_injective h)

end TreeSign

/-- Ordered child slot of an internal node in a ternary tree. -/
inductive ChildSlot : Type
  | left
  | mid
  | right
  deriving DecidableEq, Repr, Inhabited

/-- Canonical finite type instance on `ChildSlot`. -/
instance instFintypeChildSlot : Fintype ChildSlot where
  elems := {.left, .mid, .right}
  complete c := by cases c <;> simp

namespace ChildSlot

/-- Sign multiplier on each child slot: `+1` for `left` and `right`, `-1` for `mid`. -/
def slotSign : ChildSlot → TreeSign
  | .left => .pos
  | .mid => .neg
  | .right => .pos
theorem slotSign_def : ChildSlot.slotSign = fun c ↦
    match c with | .left => .pos | .mid => .neg | .right => .pos := by
  funext c; cases c <;> rfl
@[simp] theorem slotSign_left : ChildSlot.left.slotSign = .pos := by rfl
@[simp] theorem slotSign_mid : ChildSlot.mid.slotSign = .neg := by rfl
@[simp] theorem slotSign_right : ChildSlot.right.slotSign = .pos := by rfl

/-- Embedding prepending a child slot `c` to a node path. -/
def consEmb (c : ChildSlot) : List ChildSlot ↪ List ChildSlot where
  toFun p := c :: p
  inj' _ _ h := (List.cons.inj h).2
theorem consEmb_def (c : ChildSlot) :
    c.consEmb = ⟨(c :: ·), fun _ _ h ↦ (List.cons.inj h).2⟩ := by rfl
@[simp] theorem consEmb_apply (c : ChildSlot) (p : List ChildSlot) :
    c.consEmb p = c :: p := by rfl

end ChildSlot

/-- Sign at node path `p` inside a ternary tree with root sign `σ`. -/
def pathSign (σ : TreeSign) : List ChildSlot → TreeSign
  | [] => σ
  | c :: p => pathSign (σ * c.slotSign) p
theorem pathSign_def (σ : TreeSign) (p : List ChildSlot) :
    pathSign σ p = match p with | [] => σ | c :: q => pathSign (σ * c.slotSign) q := by
  cases p <;> rfl
@[simp] theorem pathSign_nil (σ : TreeSign) : pathSign σ [] = σ := by rfl
@[simp] theorem pathSign_cons (σ : TreeSign) (c : ChildSlot) (p : List ChildSlot) :
    pathSign σ (c :: p) = pathSign (σ * c.slotSign) p := by rfl

@[simp] theorem pathSign_append (σ : TreeSign) (p q : List ChildSlot) :
    pathSign σ (p ++ q) = pathSign (pathSign σ p) q := by
  induction p generalizing σ with | nil => rfl | cons c p ih => exact ih (σ * c.slotSign)

@[simp] theorem pathSign_neg (σ : TreeSign) (p : List ChildSlot) :
    pathSign (-σ) p = -(pathSign σ p) := by
  induction p generalizing σ with
  | nil => rfl
  | cons c p ih => simp only [pathSign_cons, TreeSign.neg_mul]; exact ih (σ * c.slotSign)

theorem pathSign_mul (σ τ : TreeSign) (p : List ChildSlot) :
    pathSign (σ * τ) p = σ * pathSign τ p := by
  induction p generalizing σ τ with
  | nil => rfl
  | cons c p ih => simp only [pathSign_cons, TreeSign.mul_assoc]; exact ih σ (τ * c.slotSign)

theorem pathSign_eq_or_eq_neg (σ : TreeSign) (p : List ChildSlot) :
    pathSign σ p = σ ∨ pathSign σ p = -σ := TreeSign.eq_or_eq_neg (pathSign σ p) σ

end SignsAndSlots

section TernaryTrees

/-- Finite ordered ternary tree built inductively from leaves and ternary internal nodes. -/
inductive TernaryTree : Type
  | leaf
  | node (left mid right : TernaryTree)
  deriving DecidableEq, Repr, Inhabited

/-- Path addressing a node or leaf inside an ordered ternary tree. -/
abbrev TernaryNodePath := List ChildSlot

namespace TernaryTree

/-- Number of internal branching nodes (scale) of a ternary tree. -/
def scale : TernaryTree → ℕ
  | .leaf => 0
  | .node l m r => l.scale + m.scale + r.scale + 1
theorem scale_def : TernaryTree.scale = fun T ↦
    match T with | .leaf => 0 | .node l m r => l.scale + m.scale + r.scale + 1 := by
  funext T; cases T <;> rfl
@[simp] theorem scale_leaf : TernaryTree.leaf.scale = 0 := by rfl
@[simp] theorem scale_node (l m r : TernaryTree) :
    (TernaryTree.node l m r).scale = l.scale + m.scale + r.scale + 1 := by rfl

/-- Finite set of leaf paths of a ternary tree. -/
def leaves : TernaryTree → Finset (List ChildSlot)
  | .leaf => {[]}
  | .node l m r => l.leaves.map ChildSlot.left.consEmb ∪
      m.leaves.map ChildSlot.mid.consEmb ∪ r.leaves.map ChildSlot.right.consEmb
theorem leaves_def (T : TernaryTree) : T.leaves = match T with
    | .leaf => {[]}
    | .node l m r => l.leaves.map ChildSlot.left.consEmb ∪
        m.leaves.map ChildSlot.mid.consEmb ∪ r.leaves.map ChildSlot.right.consEmb := by
  cases T <;> rfl
@[simp] theorem leaves_leaf : TernaryTree.leaf.leaves = {[]} := by rfl
@[simp] theorem leaves_node (l m r : TernaryTree) : (TernaryTree.node l m r).leaves =
    l.leaves.map ChildSlot.left.consEmb ∪
    m.leaves.map ChildSlot.mid.consEmb ∪ r.leaves.map ChildSlot.right.consEmb := by rfl

/-- Finite set of internal branch paths of a ternary tree. -/
def branches : TernaryTree → Finset (List ChildSlot)
  | .leaf => ∅
  | .node l m r => insert [] (l.branches.map ChildSlot.left.consEmb ∪
      m.branches.map ChildSlot.mid.consEmb ∪ r.branches.map ChildSlot.right.consEmb)
theorem branches_def (T : TernaryTree) : T.branches = match T with
    | .leaf => ∅
    | .node l m r => insert [] (l.branches.map ChildSlot.left.consEmb ∪
        m.branches.map ChildSlot.mid.consEmb ∪ r.branches.map ChildSlot.right.consEmb) := by
  cases T <;> rfl
@[simp] theorem branches_leaf : TernaryTree.leaf.branches = ∅ := by rfl
@[simp] theorem branches_node (l m r : TernaryTree) : (TernaryTree.node l m r).branches =
    insert [] (l.branches.map ChildSlot.left.consEmb ∪
      m.branches.map ChildSlot.mid.consEmb ∪ r.branches.map ChildSlot.right.consEmb) := by rfl

/-- Finite set of all node paths (both leaves and internal branches) of a ternary tree. -/
def nodes (T : TernaryTree) : Finset (List ChildSlot) := T.leaves ∪ T.branches
theorem nodes_def : TernaryTree.nodes = fun T ↦ T.leaves ∪ T.branches := by rfl
@[simp] theorem nodes_leaf : TernaryTree.leaf.nodes = {[]} := by simp [nodes]
theorem root_mem_nodes (T : TernaryTree) : [] ∈ T.nodes := by cases T <;> simp [nodes]

/-- Subtree rooted at path `p` inside `T`, or `none` if `p` does not address a node of `T`. -/
def subtreeAt : TernaryTree → List ChildSlot → Option TernaryTree
  | T, [] => some T
  | .leaf, _ :: _ => none
  | .node l _ _, .left :: p => l.subtreeAt p
  | .node _ m _, .mid :: p => m.subtreeAt p
  | .node _ _ r, .right :: p => r.subtreeAt p
theorem subtreeAt_def (T : TernaryTree) (p : List ChildSlot) :
    T.subtreeAt p = match T, p with
      | S, [] => some S
      | .leaf, _ :: _ => none
      | .node l _ _, .left :: q => l.subtreeAt q
      | .node _ m _, .mid :: q => m.subtreeAt q
      | .node _ _ r, .right :: q => r.subtreeAt q := by
  cases T <;> cases p with | nil => rfl | cons c q => cases c <;> rfl
@[simp] theorem subtreeAt_nil (T : TernaryTree) : T.subtreeAt [] = some T := by cases T <;> rfl
@[simp] theorem subtreeAt_leaf_cons (c : ChildSlot) (p : List ChildSlot) :
    TernaryTree.leaf.subtreeAt (c :: p) = none := by rfl
@[simp] theorem subtreeAt_node_left (l m r : TernaryTree) (p : List ChildSlot) :
    (TernaryTree.node l m r).subtreeAt (.left :: p) = l.subtreeAt p := by rfl
@[simp] theorem subtreeAt_node_mid (l m r : TernaryTree) (p : List ChildSlot) :
    (TernaryTree.node l m r).subtreeAt (.mid :: p) = m.subtreeAt p := by rfl
@[simp] theorem subtreeAt_node_right (l m r : TernaryTree) (p : List ChildSlot) :
    (TernaryTree.node l m r).subtreeAt (.right :: p) = r.subtreeAt p := by rfl

theorem subtreeAt_append (T : TernaryTree) (p q : List ChildSlot) :
    T.subtreeAt (p ++ q) = (T.subtreeAt p).bind (fun S ↦ S.subtreeAt q) := by
  induction p generalizing T with
  | nil => simp
  | cons c p ih => cases T with | leaf => simp | node l m r => cases c <;> simp [ih]

/-- Predicate asserting that `p` addresses a leaf of `T`. -/
def IsLeaf (T : TernaryTree) (p : List ChildSlot) : Prop := p ∈ T.leaves
theorem isLeaf_def : TernaryTree.IsLeaf = fun T p ↦ p ∈ T.leaves := by rfl
@[simp] theorem isLeaf_iff (T : TernaryTree) (p : List ChildSlot) :
    T.IsLeaf p ↔ p ∈ T.leaves := Iff.rfl

/-- Predicate asserting that `p` addresses an internal branch node of `T`. -/
def IsBranch (T : TernaryTree) (p : List ChildSlot) : Prop := p ∈ T.branches
theorem isBranch_def : TernaryTree.IsBranch = fun T p ↦ p ∈ T.branches := by rfl
@[simp] theorem isBranch_iff (T : TernaryTree) (p : List ChildSlot) :
    T.IsBranch p ↔ p ∈ T.branches := Iff.rfl

/-- Predicate asserting that `p` addresses a node of `T`. -/
def IsNode (T : TernaryTree) (p : List ChildSlot) : Prop := p ∈ T.nodes
theorem isNode_def : TernaryTree.IsNode = fun T p ↦ p ∈ T.nodes := by rfl
@[simp] theorem isNode_iff (T : TernaryTree) (p : List ChildSlot) :
    T.IsNode p ↔ p ∈ T.nodes := Iff.rfl

/-- Ordered triple of child paths `(p ++ [.left], p ++ [.mid], p ++ [.right])`. -/
def children (p : List ChildSlot) : List ChildSlot × List ChildSlot × List ChildSlot :=
  (p ++ [.left], p ++ [.mid], p ++ [.right])
theorem children_def :
    TernaryTree.children = fun p ↦ (p ++ [.left], p ++ [.mid], p ++ [.right]) := by rfl
@[simp] theorem children_apply (p : List ChildSlot) :
    children p = (p ++ [.left], p ++ [.mid], p ++ [.right]) := by rfl

@[simp] theorem mem_leaves_iff (T : TernaryTree) (p : List ChildSlot) :
    p ∈ T.leaves ↔ T.subtreeAt p = some .leaf := by
  induction T generalizing p with
  | leaf => cases p <;> simp
  | node l m r ihl ihm ihr =>
    cases p with | nil => simp | cons c q => cases c <;> simp [ihl, ihm, ihr]

theorem mem_branches_iff (T : TernaryTree) (p : List ChildSlot) :
    p ∈ T.branches ↔ ∃ l m r, T.subtreeAt p = some (.node l m r) := by
  induction T generalizing p with
  | leaf => cases p <;> simp
  | node l m r ihl ihm ihr =>
    cases p with | nil => simp | cons c q => cases c <;> simp [ihl, ihm, ihr]

@[simp] theorem mem_nodes_iff (T : TernaryTree) (p : List ChildSlot) :
    p ∈ T.nodes ↔ (T.subtreeAt p).isSome := by
  simp only [nodes, mem_union, mem_leaves_iff, mem_branches_iff]
  cases h : T.subtreeAt p with | none => simp | some S => cases S <;> simp

/-- Every internal branch path `p ∈ T.branches` has all three children in `T.nodes`. -/
theorem children_mem_nodes_of_mem_branches {T : TernaryTree} {p : List ChildSlot}
    (hp : p ∈ T.branches) :
    p ++ [.left] ∈ T.nodes ∧ p ++ [.mid] ∈ T.nodes ∧ p ++ [.right] ∈ T.nodes := by
  obtain ⟨l, m, r, hsub⟩ := (mem_branches_iff T p).1 hp
  simp [mem_nodes_iff, subtreeAt_append, hsub]

/-- A path `p` is an internal branch of `T` iff its three child paths belong to `T.nodes`. -/
theorem mem_branches_iff_children_mem_nodes (T : TernaryTree) (p : List ChildSlot) :
    p ∈ T.branches ↔
      p ++ [.left] ∈ T.nodes ∧ p ++ [.mid] ∈ T.nodes ∧ p ++ [.right] ∈ T.nodes := by
  refine ⟨children_mem_nodes_of_mem_branches, fun ⟨hl, _, _⟩ ↦ ?_⟩
  rw [mem_nodes_iff, subtreeAt_append] at hl
  cases h : T.subtreeAt p with
  | none => simp [h] at hl
  | some S =>
    cases S with
    | leaf => simp [h] at hl
    | node l m r => rw [mem_branches_iff]; exact ⟨l, m, r, h⟩

private lemma disjoint_consEmb_finset (c₁ c₂ : ChildSlot) (hne : c₁ ≠ c₂)
    (s₁ s₂ : Finset (List ChildSlot)) :
    Disjoint (s₁.map c₁.consEmb) (s₂.map c₂.consEmb) := by
  rw [disjoint_left]; intro p hp₁ hp₂
  simp only [mem_map, ChildSlot.consEmb_apply] at hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := hp₁; obtain ⟨_, _, h⟩ := hp₂
  exact hne (List.cons.inj h).1.symm

private lemma card_union_three_consEmb (s₁ s₂ s₃ : Finset (List ChildSlot)) :
    #(s₁.map ChildSlot.left.consEmb ∪ s₂.map ChildSlot.mid.consEmb ∪
      s₃.map ChildSlot.right.consEmb) = #s₁ + #s₂ + #s₃ := by
  have hdlm := disjoint_consEmb_finset .left .mid (by decide) s₁ s₂
  have hdlmr : Disjoint (s₁.map ChildSlot.left.consEmb ∪ s₂.map ChildSlot.mid.consEmb)
      (s₃.map ChildSlot.right.consEmb) :=
    disjoint_union_left.2 ⟨disjoint_consEmb_finset .left .right (by decide) _ _,
      disjoint_consEmb_finset .mid .right (by decide) _ _⟩
  rw [card_union_of_disjoint hdlmr, card_union_of_disjoint hdlm, card_map, card_map, card_map]

/-- Leaves and internal branches of a ternary tree are disjoint. -/
theorem disjoint_leaves_branches (T : TernaryTree) : Disjoint T.leaves T.branches := by
  rw [disjoint_left]; intro p hleaf hbranch
  rw [mem_leaves_iff] at hleaf; rw [mem_branches_iff] at hbranch
  obtain ⟨l, m, r, hsub⟩ := hbranch; rw [hleaf] at hsub; cases hsub

/-- A ternary tree `T` has exactly `2 * T.scale + 1` leaves. -/
theorem card_leaves_eq (T : TernaryTree) : #T.leaves = 2 * T.scale + 1 := by
  induction T with
  | leaf => simp
  | node l m r ihl ihm ihr => rw [leaves_node, scale_node, card_union_three_consEmb]; omega

/-- A ternary tree `T` has exactly `T.scale` internal branches. -/
theorem card_branches_eq (T : TernaryTree) : #T.branches = T.scale := by
  induction T with
  | leaf => simp
  | node l m r ihl ihm ihr =>
    have hnil : [] ∉ l.branches.map ChildSlot.left.consEmb ∪
        m.branches.map ChildSlot.mid.consEmb ∪ r.branches.map ChildSlot.right.consEmb := by simp
    rw [branches_node, scale_node, card_insert_of_notMem hnil, card_union_three_consEmb,
      ihl, ihm, ihr]

/-- A ternary tree `T` has exactly `3 * T.scale + 1` nodes in total. -/
theorem card_nodes_eq (T : TernaryTree) : #T.nodes = 3 * T.scale + 1 := by
  rw [nodes, card_union_of_disjoint (disjoint_leaves_branches T),
    card_leaves_eq, card_branches_eq]; omega

private lemma filter_map_consEmb (s : Finset (List ChildSlot)) (c : ChildSlot) (σ τ : TreeSign) :
    (s.map c.consEmb).filter (fun p ↦ pathSign σ p = τ) =
      (s.filter (fun q ↦ pathSign (σ * c.slotSign) q = τ)).map c.consEmb := by
  ext p; simp only [mem_filter, mem_map, ChildSlot.consEmb_apply]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩; exact ⟨q, ⟨hq, by simpa using hp⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hq2⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, by simpa using hq2⟩

/-- For any root sign `σ`, the number of leaves of `T` having sign `σ` is `T.scale + 1`. -/
theorem card_filter_pathSign_eq (T : TernaryTree) (σ : TreeSign) :
    #(T.leaves.filter fun p ↦ pathSign σ p = σ) = T.scale + 1 := by
  suffices h :
      #(T.leaves.filter fun p ↦ pathSign σ p = σ) = T.scale + 1 ∧
      #(T.leaves.filter fun p ↦ pathSign σ p = -σ) = T.scale from h.1
  induction T generalizing σ with
  | leaf =>
    exact ⟨by rw [leaves_leaf, filter_singleton]; simp,
      by rw [leaves_leaf, filter_singleton]; simp [TreeSign.self_ne_neg σ]⟩
  | node l m r ihl ihm ihr =>
    obtain ⟨hl_eq, hl_neg⟩ := ihl σ
    obtain ⟨hm_eq, hm_neg⟩ := ihm (-σ)
    obtain ⟨hr_eq, hr_neg⟩ := ihr σ
    rw [TreeSign.neg_involutive] at hm_neg
    have hf (τ : TreeSign) :
        ((TernaryTree.node l m r).leaves.filter fun p ↦ pathSign σ p = τ) =
          (l.leaves.filter fun q ↦ pathSign σ q = τ).map ChildSlot.left.consEmb ∪
          (m.leaves.filter fun q ↦ pathSign (-σ) q = τ).map ChildSlot.mid.consEmb ∪
          (r.leaves.filter fun q ↦ pathSign σ q = τ).map ChildSlot.right.consEmb := by
      rw [leaves_node, filter_union, filter_union, filter_map_consEmb, filter_map_consEmb,
        filter_map_consEmb]; simp
    refine ⟨?_, ?_⟩
    · rw [hf σ, card_union_three_consEmb, hl_eq, hm_neg, hr_eq, scale_node]; omega
    · rw [hf (-σ), card_union_three_consEmb, hl_neg, hm_eq, hr_neg, scale_node]; omega

/-- For any root sign `σ`, the number of leaves of `T` having sign `-σ` is `T.scale`. -/
theorem card_filter_pathSign_neg (T : TernaryTree) (σ : TreeSign) :
    #(T.leaves.filter fun p ↦ pathSign σ p = -σ) = T.scale := by
  have hnot : (T.leaves.filter fun p ↦ ¬ pathSign σ p = σ) =
      T.leaves.filter fun p ↦ pathSign σ p = -σ := by
    ext p; simp only [mem_filter, and_congr_right_iff]
    exact fun _ ↦ ⟨fun h ↦ (pathSign_eq_or_eq_neg σ p).resolve_left h,
      fun h ↦ h ▸ TreeSign.neg_ne_self σ⟩
  have hsum := card_filter_add_card_filter_not (fun p ↦ pathSign σ p = σ) (s := T.leaves)
  rw [card_leaves_eq, card_filter_pathSign_eq, hnot] at hsum; omega

/-- Because a ternary tree has odd leaf count `2 * T.scale + 1`, no partition of all its leaves
is a pairing. -/
theorem not_isPairing_leaves (T : TernaryTree) (P : Finpartition T.leaves) : ¬ P.IsPairing := by
  refine Finpartition.not_isPairing_of_not_even ?_
  rw [card_leaves_eq]; exact Nat.not_even_two_mul_add_one T.scale

end TernaryTree

end TernaryTrees

section SignedTrees

/-- Ordered ternary tree equipped with a sign at its root. -/
structure SignedTernaryTree : Type where
  /-- Sign assigned to the root of the tree. -/
  rootSign : TreeSign
  /-- Underlying ordered ternary tree. -/
  tree : TernaryTree
  deriving DecidableEq, Repr, Inhabited

attribute [ext] SignedTernaryTree

namespace SignedTernaryTree

/-- Sign-flipping conjugation of a signed ternary tree. -/
def conjugate (T : SignedTernaryTree) : SignedTernaryTree := ⟨-T.rootSign, T.tree⟩
theorem conjugate_def : SignedTernaryTree.conjugate = fun T ↦ ⟨-T.rootSign, T.tree⟩ := by rfl
@[simp] theorem conjugate_rootSign (T : SignedTernaryTree) :
    T.conjugate.rootSign = -T.rootSign := by rfl
@[simp] theorem conjugate_tree (T : SignedTernaryTree) : T.conjugate.tree = T.tree := by rfl
@[simp] theorem conjugate_conjugate (T : SignedTernaryTree) :
    T.conjugate.conjugate = T := by ext <;> simp

/-- Scale (internal branch count) of a signed ternary tree. -/
def scale (T : SignedTernaryTree) : ℕ := T.tree.scale
theorem scale_def : SignedTernaryTree.scale = fun T ↦ T.tree.scale := by rfl
@[simp] theorem scale_apply (T : SignedTernaryTree) : T.scale = T.tree.scale := by rfl
theorem scale_conjugate (T : SignedTernaryTree) : T.conjugate.scale = T.scale := by rfl

/-- Sign of a node path `p` in `T`. -/
def nodeSign (T : SignedTernaryTree) (p : List ChildSlot) : TreeSign := pathSign T.rootSign p
theorem nodeSign_def : SignedTernaryTree.nodeSign = fun T p ↦ pathSign T.rootSign p := by rfl
@[simp] theorem nodeSign_apply (T : SignedTernaryTree) (p : List ChildSlot) :
    T.nodeSign p = pathSign T.rootSign p := by rfl
theorem nodeSign_conjugate (T : SignedTernaryTree) (p : List ChildSlot) :
    T.conjugate.nodeSign p = -(T.nodeSign p) := by simp

/-- Subset of leaves of `T` whose sign equals `σ`. -/
def leavesWithSign (T : SignedTernaryTree) (σ : TreeSign) : Finset (List ChildSlot) :=
  T.tree.leaves.filter fun p ↦ pathSign T.rootSign p = σ
theorem leavesWithSign_def : SignedTernaryTree.leavesWithSign =
    fun T σ ↦ T.tree.leaves.filter fun p ↦ pathSign T.rootSign p = σ := by rfl
@[simp] theorem mem_leavesWithSign (T : SignedTernaryTree) (σ : TreeSign) (p : List ChildSlot) :
    p ∈ T.leavesWithSign σ ↔ p ∈ T.tree.leaves ∧ pathSign T.rootSign p = σ := by
  simp [leavesWithSign]

theorem leavesWithSign_conjugate (T : SignedTernaryTree) (σ : TreeSign) :
    T.conjugate.leavesWithSign σ = T.leavesWithSign (-σ) := by
  ext p; simp only [mem_leavesWithSign, conjugate_tree, conjugate_rootSign, pathSign_neg]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, by rw [← h, TreeSign.neg_involutive]⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, by rw [h, TreeSign.neg_involutive]⟩⟩

/-- The number of leaves of `T` matching its root sign equals `T.tree.scale + 1`. -/
theorem card_leavesWithSign_rootSign (T : SignedTernaryTree) :
    #(T.leavesWithSign T.rootSign) = T.tree.scale + 1 :=
  T.tree.card_filter_pathSign_eq T.rootSign

/-- The number of leaves of `T` opposite to its root sign equals `T.tree.scale`. -/
theorem card_leavesWithSign_neg_rootSign (T : SignedTernaryTree) :
    #(T.leavesWithSign (-T.rootSign)) = T.tree.scale :=
  T.tree.card_filter_pathSign_neg T.rootSign

end SignedTernaryTree

end SignedTrees

section CouplesAndPairedTrees

/-- Selector identifying the positive-root or negative-root tree of a ternary couple. -/
inductive CoupleSide : Type
  | pos
  | neg
  deriving DecidableEq, Repr, Inhabited

/-- Canonical finite type instance on `CoupleSide`. -/
instance instFintypeCoupleSide : Fintype CoupleSide where
  elems := {.pos, .neg}
  complete s := by cases s <;> simp

namespace CoupleSide

/-- Root sign attached to each side of a ternary couple. -/
def rootSign : CoupleSide → TreeSign
  | .pos => .pos
  | .neg => .neg
theorem rootSign_def : CoupleSide.rootSign = fun s ↦
    match s with | .pos => .pos | .neg => .neg := by funext s; cases s <;> rfl
@[simp] theorem rootSign_pos : CoupleSide.pos.rootSign = .pos := by rfl
@[simp] theorem rootSign_neg : CoupleSide.neg.rootSign = .neg := by rfl
theorem rootSign_injective : Function.Injective CoupleSide.rootSign := by
  intro s t h; cases s <;> cases t <;> simp_all
@[simp] theorem rootSign_inj {s t : CoupleSide} : s.rootSign = t.rootSign ↔ s = t :=
  rootSign_injective.eq_iff

/-- Embedding placing a path on side `s` of a ternary couple. -/
def pairEmb (s : CoupleSide) : List ChildSlot ↪ CoupleSide × List ChildSlot where
  toFun p := (s, p)
  inj' _ _ h := (Prod.mk.inj h).2
theorem pairEmb_def (s : CoupleSide) :
    s.pairEmb = ⟨(s, ·), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by rfl
@[simp] theorem pairEmb_apply (s : CoupleSide) (p : List ChildSlot) :
    s.pairEmb p = (s, p) := by rfl

end CoupleSide

/-- Node address inside a ternary couple, pairing a side selector with a tree path. -/
abbrev CoupleNode := CoupleSide × List ChildSlot

/-- Sign of a node inside a ternary couple. -/
def coupleNodeSign (u : CoupleNode) : TreeSign := pathSign u.1.rootSign u.2
theorem coupleNodeSign_def : coupleNodeSign = fun u ↦ pathSign u.1.rootSign u.2 := by rfl
@[simp] theorem coupleNodeSign_mk (s : CoupleSide) (p : List ChildSlot) :
    coupleNodeSign (s, p) = pathSign s.rootSign p := by rfl

/-- Disjoint union of the leaves of a positive-root tree `tPos` and a negative-root tree
`tNeg`. -/
def coupleLeaves (tPos tNeg : TernaryTree) : Finset CoupleNode :=
  tPos.leaves.map CoupleSide.pos.pairEmb ∪ tNeg.leaves.map CoupleSide.neg.pairEmb
theorem coupleLeaves_def : coupleLeaves = fun tPos tNeg ↦
    tPos.leaves.map CoupleSide.pos.pairEmb ∪ tNeg.leaves.map CoupleSide.neg.pairEmb := by rfl

/-- Disjoint union of the internal branches of `tPos` and `tNeg`. -/
def coupleBranches (tPos tNeg : TernaryTree) : Finset CoupleNode :=
  tPos.branches.map CoupleSide.pos.pairEmb ∪ tNeg.branches.map CoupleSide.neg.pairEmb
theorem coupleBranches_def : coupleBranches = fun tPos tNeg ↦
    tPos.branches.map CoupleSide.pos.pairEmb ∪ tNeg.branches.map CoupleSide.neg.pairEmb := by rfl

/-- Disjoint union of all nodes of `tPos` and `tNeg`. -/
def coupleNodes (tPos tNeg : TernaryTree) : Finset CoupleNode :=
  coupleLeaves tPos tNeg ∪ coupleBranches tPos tNeg
theorem coupleNodes_def : coupleNodes =
    fun tPos tNeg ↦ coupleLeaves tPos tNeg ∪ coupleBranches tPos tNeg := by rfl

@[simp] theorem mem_coupleLeaves_iff (tPos tNeg : TernaryTree) (u : CoupleNode) :
    u ∈ coupleLeaves tPos tNeg ↔
      (u.1 = .pos ∧ u.2 ∈ tPos.leaves) ∨ (u.1 = .neg ∧ u.2 ∈ tNeg.leaves) := by
  rcases u with ⟨s, p⟩; cases s <;> simp [coupleLeaves]
@[simp] theorem mem_coupleBranches_iff (tPos tNeg : TernaryTree) (u : CoupleNode) :
    u ∈ coupleBranches tPos tNeg ↔
      (u.1 = .pos ∧ u.2 ∈ tPos.branches) ∨ (u.1 = .neg ∧ u.2 ∈ tNeg.branches) := by
  rcases u with ⟨s, p⟩; cases s <;> simp [coupleBranches]
@[simp] theorem mem_coupleNodes_iff (tPos tNeg : TernaryTree) (u : CoupleNode) :
    u ∈ coupleNodes tPos tNeg ↔
      (u.1 = .pos ∧ u.2 ∈ tPos.nodes) ∨ (u.1 = .neg ∧ u.2 ∈ tNeg.nodes) := by
  rcases u with ⟨s, p⟩
  simp only [coupleNodes, mem_union, mem_coupleLeaves_iff, mem_coupleBranches_iff,
    TernaryTree.nodes]
  cases s <;> simp

private lemma disjoint_pairEmb_pos_neg (A B : Finset (List ChildSlot)) :
    Disjoint (A.map CoupleSide.pos.pairEmb) (B.map CoupleSide.neg.pairEmb) := by
  rw [disjoint_left]; intro u hu₁ hu₂
  simp only [mem_map, CoupleSide.pairEmb_apply] at hu₁ hu₂
  obtain ⟨_, _, rfl⟩ := hu₁; obtain ⟨_, _, h⟩ := hu₂; cases h

/-- Leaves and internal branches of a couple `(tPos, tNeg)` are disjoint. -/
theorem disjoint_coupleLeaves_coupleBranches (tPos tNeg : TernaryTree) :
    Disjoint (coupleLeaves tPos tNeg) (coupleBranches tPos tNeg) := by
  rw [disjoint_left]; rintro ⟨s, p⟩ hl hb
  cases s
  · exact disjoint_left.1 tPos.disjoint_leaves_branches (by simpa using hl) (by simpa using hb)
  · exact disjoint_left.1 tNeg.disjoint_leaves_branches (by simpa using hl) (by simpa using hb)

/-- Total number of leaves in `coupleLeaves tPos tNeg`. -/
theorem card_coupleLeaves_eq (tPos tNeg : TernaryTree) :
    #(coupleLeaves tPos tNeg) = 2 * (tPos.scale + tNeg.scale) + 2 := by
  rw [coupleLeaves, card_union_of_disjoint (disjoint_pairEmb_pos_neg _ _),
    card_map, card_map, tPos.card_leaves_eq, tNeg.card_leaves_eq]; omega

/-- Total number of internal branches in `coupleBranches tPos tNeg`. -/
theorem card_coupleBranches_eq (tPos tNeg : TernaryTree) :
    #(coupleBranches tPos tNeg) = tPos.scale + tNeg.scale := by
  rw [coupleBranches, card_union_of_disjoint (disjoint_pairEmb_pos_neg _ _),
    card_map, card_map, tPos.card_branches_eq, tNeg.card_branches_eq]

/-- Total number of nodes in `coupleNodes tPos tNeg`. -/
theorem card_coupleNodes_eq (tPos tNeg : TernaryTree) :
    #(coupleNodes tPos tNeg) = 3 * (tPos.scale + tNeg.scale) + 2 := by
  rw [coupleNodes, card_union_of_disjoint (disjoint_coupleLeaves_coupleBranches tPos tNeg),
    card_coupleLeaves_eq, card_coupleBranches_eq]; omega

private lemma card_filter_sign_eq_card_parts_of_opposite_signs {α : Type*} [DecidableEq α]
    {s : Finset α} (sign : α → TreeSign) (P : Finpartition s) (hP : P.IsPairing)
    (hopp : ∀ B ∈ P.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → sign v = -(sign u))
    (σ : TreeSign) : #(s.filter fun u ↦ sign u = σ) = #P.parts := by
  have hpart_filter : s.filter (fun u ↦ sign u = σ) =
      P.parts.biUnion (fun B ↦ B.filter (fun u ↦ sign u = σ)) := by
    ext x; simp only [mem_filter, mem_biUnion]
    exact ⟨fun ⟨hx, hs⟩ ↦ ⟨P.part x, P.part_mem.2 hx, P.mem_part hx, hs⟩,
      fun ⟨B, hB, hxB, hs⟩ ↦ ⟨P.le hB hxB, hs⟩⟩
  have hdisj : (P.parts : Set (Finset α)).PairwiseDisjoint
      (fun B ↦ B.filter (fun u ↦ sign u = σ)) := by
    intro B₁ hB₁ B₂ hB₂ hne; rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
    exact disjoint_left.1 (P.disjoint hB₁ hB₂ hne) (mem_filter.1 hx₁).1 (mem_filter.1 hx₂).1
  rw [hpart_filter, card_biUnion hdisj]
  have hblock : ∀ B ∈ P.parts, #(B.filter fun u ↦ sign u = σ) = 1 := by
    intro B hB
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (Finpartition.isPairing_iff.1 hP B hB)
    have hvu : sign v = -(sign u) :=
      hopp {u, v} hB u (mem_insert_self u {v}) v (mem_insert_of_mem (mem_singleton_self v)) huv
    rcases TreeSign.eq_or_eq_neg (sign u) σ with hu | hu <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hu, hvu, TreeSign.neg_ne_self σ]
  rw [sum_congr rfl hblock, sum_const, smul_eq_mul, mul_one]

/-- A pair of opposite-root-sign ternary trees equipped with an opposite-sign pairing of all
leaves. -/
structure TernaryCouple : Type where
  /-- Positive-root ternary tree. -/
  treePos : TernaryTree
  /-- Negative-root ternary tree. -/
  treeNeg : TernaryTree
  /-- Partition of the combined leaf set. -/
  pairing : Finpartition (coupleLeaves treePos treeNeg)
  /-- Every block of `pairing` has size `2`. -/
  isPairing : pairing.IsPairing
  /-- Paired leaves always carry opposite signs. -/
  opposite_signs : ∀ B ∈ pairing.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
    coupleNodeSign v = -(coupleNodeSign u)

namespace TernaryCouple

/-- Extensionality for `TernaryCouple` via equal trees and equal partition part sets. -/
@[ext]
theorem ext {Q₁ Q₂ : TernaryCouple}
    (hpos : Q₁.treePos = Q₂.treePos) (hneg : Q₁.treeNeg = Q₂.treeNeg)
    (hparts : Q₁.pairing.parts = Q₂.pairing.parts) : Q₁ = Q₂ := by
  cases Q₁; cases Q₂; simp only at hpos hneg hparts; subst hpos hneg
  have hp := Finpartition.ext hparts; subst hp; rfl

/-- Total scale `treePos.scale + treeNeg.scale` of a ternary couple. -/
def scale (Q : TernaryCouple) : ℕ := Q.treePos.scale + Q.treeNeg.scale
theorem scale_def : TernaryCouple.scale = fun Q ↦ Q.treePos.scale + Q.treeNeg.scale := by rfl
@[simp] theorem scale_apply (Q : TernaryCouple) :
    Q.scale = Q.treePos.scale + Q.treeNeg.scale := by rfl

/-- Total number of leaves in `Q` equals `2 * Q.scale + 2`. -/
theorem card_coupleLeaves (Q : TernaryCouple) :
    #(coupleLeaves Q.treePos Q.treeNeg) = 2 * Q.scale + 2 :=
  card_coupleLeaves_eq Q.treePos Q.treeNeg

/-- Number of paired blocks in `Q.pairing` equals `Q.scale + 1`. -/
theorem card_pairing_parts (Q : TernaryCouple) : #Q.pairing.parts = Q.scale + 1 := by
  have h1 := Q.isPairing.card_eq_two_mul; rw [Q.card_coupleLeaves] at h1; omega

/-- Leaves of `Q` carrying sign `.pos`. -/
def couplePosLeaves (Q : TernaryCouple) : Finset CoupleNode :=
  (coupleLeaves Q.treePos Q.treeNeg).filter fun u ↦ coupleNodeSign u = .pos
theorem couplePosLeaves_def : TernaryCouple.couplePosLeaves =
    fun Q ↦ (coupleLeaves Q.treePos Q.treeNeg).filter fun u ↦ coupleNodeSign u = .pos := by rfl
@[simp] theorem mem_couplePosLeaves (Q : TernaryCouple) (u : CoupleNode) :
    u ∈ Q.couplePosLeaves ↔ u ∈ coupleLeaves Q.treePos Q.treeNeg ∧ coupleNodeSign u = .pos := by
  simp [couplePosLeaves]

/-- Leaves of `Q` carrying sign `.neg`. -/
def coupleNegLeaves (Q : TernaryCouple) : Finset CoupleNode :=
  (coupleLeaves Q.treePos Q.treeNeg).filter fun u ↦ coupleNodeSign u = .neg
theorem coupleNegLeaves_def : TernaryCouple.coupleNegLeaves =
    fun Q ↦ (coupleLeaves Q.treePos Q.treeNeg).filter fun u ↦ coupleNodeSign u = .neg := by rfl
@[simp] theorem mem_coupleNegLeaves (Q : TernaryCouple) (u : CoupleNode) :
    u ∈ Q.coupleNegLeaves ↔ u ∈ coupleLeaves Q.treePos Q.treeNeg ∧ coupleNodeSign u = .neg := by
  simp [coupleNegLeaves]

/-- A ternary couple of scale `n` has `n + 1` positive leaves. -/
theorem card_couplePosLeaves (Q : TernaryCouple) : #Q.couplePosLeaves = Q.scale + 1 := by
  rw [couplePosLeaves, card_filter_sign_eq_card_parts_of_opposite_signs
    coupleNodeSign Q.pairing Q.isPairing Q.opposite_signs .pos, Q.card_pairing_parts]

/-- A ternary couple of scale `n` has `n + 1` negative leaves. -/
theorem card_coupleNegLeaves (Q : TernaryCouple) : #Q.coupleNegLeaves = Q.scale + 1 := by
  rw [coupleNegLeaves, card_filter_sign_eq_card_parts_of_opposite_signs
    coupleNodeSign Q.pairing Q.isPairing Q.opposite_signs .neg, Q.card_pairing_parts]

/-- Every leaf `u` of `Q` has a unique opposite-sign partner `v` in `Q.pairing`. -/
theorem existsUnique_partner (Q : TernaryCouple) {u : CoupleNode}
    (hu : u ∈ coupleLeaves Q.treePos Q.treeNeg) :
    ∃! v, v ∈ (coupleLeaves Q.treePos Q.treeNeg).erase u ∧
      {u, v} ∈ Q.pairing.parts ∧ coupleNodeSign v = -(coupleNodeSign u) := by
  obtain ⟨v, ⟨hv_mem, huv⟩, huniq⟩ := Q.isPairing.existsUnique_partner hu
  have hne : v ≠ u := (mem_erase.1 hv_mem).1
  refine ⟨v, ⟨hv_mem, huv, ?_⟩, fun w ⟨hw_mem, huw, _⟩ ↦ huniq w ⟨hw_mem, huw⟩⟩
  exact Q.opposite_signs {u, v} huv u (mem_insert_self u {v})
    v (mem_insert_of_mem (mem_singleton_self v)) hne.symm

end TernaryCouple

/-- A signed ternary tree together with an opposite-sign pairing of a subset of its leaves. -/
structure PairedTernaryTree : Type where
  /-- Underlying signed ternary tree. -/
  signedTree : SignedTernaryTree
  /-- Subset of leaves that are paired. -/
  pairedSubset : Finset (List ChildSlot)
  /-- Every paired vertex is a leaf of `signedTree`. -/
  subset_leaves : pairedSubset ⊆ signedTree.tree.leaves
  /-- Partition of `pairedSubset`. -/
  pairing : Finpartition pairedSubset
  /-- Every block of `pairing` has size `2`. -/
  isPairing : pairing.IsPairing
  /-- Paired leaves carry opposite signs under `signedTree.rootSign`. -/
  opposite_signs : ∀ B ∈ pairing.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
    pathSign signedTree.rootSign v = -(pathSign signedTree.rootSign u)

namespace PairedTernaryTree

/-- Extensionality for `PairedTernaryTree` via equal trees, subsets, and partition parts. -/
@[ext]
theorem ext {P₁ P₂ : PairedTernaryTree}
    (htree : P₁.signedTree = P₂.signedTree) (hsub : P₁.pairedSubset = P₂.pairedSubset)
    (hparts : P₁.pairing.parts = P₂.pairing.parts) : P₁ = P₂ := by
  cases P₁; cases P₂; simp only at htree hsub hparts; subst htree hsub
  have hp := Finpartition.ext hparts; subst hp; rfl

/-- Inside `P.pairedSubset`, both signs appear equally often, equal to `#P.pairing.parts`. -/
theorem card_pairedSubset_filter_sign_eq (P : PairedTernaryTree) (σ : TreeSign) :
    #(P.pairedSubset.filter fun p ↦ pathSign P.signedTree.rootSign p = σ) = #P.pairing.parts :=
  card_filter_sign_eq_card_parts_of_opposite_signs
    (pathSign P.signedTree.rootSign) P.pairing P.isPairing P.opposite_signs σ

/-- A paired ternary tree is saturated if exactly one leaf remains unpaired. -/
def IsSaturated (P : PairedTernaryTree) : Prop :=
  (P.signedTree.tree.leaves \ P.pairedSubset).card = 1
theorem isSaturated_def : PairedTernaryTree.IsSaturated =
    fun P ↦ (P.signedTree.tree.leaves \ P.pairedSubset).card = 1 := by rfl
theorem isSaturated_iff (P : PairedTernaryTree) :
    P.IsSaturated ↔ (P.signedTree.tree.leaves \ P.pairedSubset).card = 1 := Iff.rfl

namespace IsSaturated

/-- A saturated paired ternary tree has `#P.pairing.parts = P.signedTree.scale`. -/
theorem card_pairing_parts {P : PairedTernaryTree} (hP : P.IsSaturated) :
    #P.pairing.parts = P.signedTree.scale := by
  have hcard := Finset.card_sdiff_add_card_eq_card P.subset_leaves
  rw [P.isSaturated_iff.1 hP, P.isPairing.card_eq_two_mul,
    TernaryTree.card_leaves_eq] at hcard
  change 1 + 2 * #P.pairing.parts = 2 * P.signedTree.scale + 1 at hcard; omega

end IsSaturated

/-- The unique unpaired leaf of a saturated paired ternary tree. -/
noncomputable def loneLeaf (P : PairedTernaryTree) (hP : P.IsSaturated) : List ChildSlot :=
  (Finset.card_eq_one.1 (P.isSaturated_iff.1 hP)).choose
theorem loneLeaf_def (P : PairedTernaryTree) (hP : P.IsSaturated) :
    P.loneLeaf hP = (Finset.card_eq_one.1 (P.isSaturated_iff.1 hP)).choose := by rfl

theorem sdiff_eq_singleton_loneLeaf (P : PairedTernaryTree) (hP : P.IsSaturated) :
    P.signedTree.tree.leaves \ P.pairedSubset = {P.loneLeaf hP} :=
  (Finset.card_eq_one.1 (P.isSaturated_iff.1 hP)).choose_spec

theorem loneLeaf_mem_leaves {P : PairedTernaryTree} (hP : P.IsSaturated) :
    P.loneLeaf hP ∈ P.signedTree.tree.leaves :=
  (mem_sdiff.1 (sdiff_eq_singleton_loneLeaf P hP ▸ mem_singleton_self _)).1

theorem loneLeaf_notMem_pairedSubset {P : PairedTernaryTree} (hP : P.IsSaturated) :
    P.loneLeaf hP ∉ P.pairedSubset :=
  (mem_sdiff.1 (sdiff_eq_singleton_loneLeaf P hP ▸ mem_singleton_self _)).2

namespace IsSaturated

/-- The lone unpaired leaf of a saturated paired tree always carries sign `P.signedTree.rootSign`.
-/
theorem pathSign_loneLeaf {P : PairedTernaryTree} (hP : P.IsSaturated) :
    pathSign P.signedTree.rootSign (P.loneLeaf hP) = P.signedTree.rootSign := by
  set σ := P.signedTree.rootSign
  have heq : (P.pairedSubset.filter fun p ↦ pathSign σ p = -σ) =
      (P.signedTree.tree.leaves.filter fun p ↦ pathSign σ p = -σ) :=
    eq_of_subset_of_card_le (fun p hp ↦ mem_filter.2 ⟨P.subset_leaves (mem_filter.1 hp).1,
      (mem_filter.1 hp).2⟩) (by rw [P.card_pairedSubset_filter_sign_eq (-σ),
        hP.card_pairing_parts, SignedTernaryTree.scale_apply,
        P.signedTree.tree.card_filter_pathSign_neg σ])
  have hnot : pathSign σ (P.loneLeaf hP) ≠ -σ := fun hneg ↦ by
    have hmem : P.loneLeaf hP ∈ P.signedTree.tree.leaves.filter fun p ↦ pathSign σ p = -σ :=
      mem_filter.2 ⟨loneLeaf_mem_leaves hP, hneg⟩
    rw [← heq, mem_filter] at hmem; exact loneLeaf_notMem_pairedSubset hP hmem.1
  exact (pathSign_eq_or_eq_neg σ (P.loneLeaf hP)).resolve_right hnot

end IsSaturated

private def otherSide : CoupleSide → CoupleSide
  | .pos => .neg
  | .neg => .pos

private noncomputable def extendPairedToCouple (P : PairedTernaryTree) (hP : P.IsSaturated)
    (s : CoupleSide) (hroot : s.rootSign = P.signedTree.rootSign) : TernaryCouple :=
  let t := otherSide s
  let tPos := match s with | .pos => P.signedTree.tree | .neg => .leaf
  let tNeg := match s with | .pos => .leaf | .neg => P.signedTree.tree
  have hst : s ≠ t := by cases s <;> decide
  have ht_sign : t.rootSign = -P.signedTree.rootSign := by rw [← hroot]; cases s <;> decide
  have hs_leaves : ∀ p ∈ P.signedTree.tree.leaves, (s, p) ∈ coupleLeaves tPos tNeg := by
    intro p hp; cases s <;> simp [tPos, tNeg, hp]
  have ht_leaf : (t, []) ∈ coupleLeaves tPos tNeg := by cases s <;> simp [t, otherSide, tPos, tNeg]
  have hcouple_mem : ∀ u ∈ coupleLeaves tPos tNeg,
      (u.1 = s ∧ u.2 ∈ P.signedTree.tree.leaves) ∨ u = (t, []) := by
    intro u hu; rw [mem_coupleLeaves_iff] at hu
    cases s <;> simp only [tPos, tNeg, TernaryTree.leaves_leaf, mem_singleton] at hu <;>
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact Or.inl ⟨h1, h2⟩ | exact Or.inr (Prod.ext h1 h2)
  have hdisj_lone : ∀ B₀ ∈ P.pairing.parts,
      Disjoint {(s, P.loneLeaf hP), (t, [])} (B₀.map s.pairEmb) := by
    intro B₀ hB₀; rw [disjoint_left]; intro x hx1 hx2
    simp only [mem_insert, mem_singleton] at hx1
    simp only [mem_map, CoupleSide.pairEmb_apply] at hx2
    obtain ⟨p, hp, rfl⟩ := hx2
    rcases hx1 with h1 | h1
    · exact loneLeaf_notMem_pairedSubset hP ((Prod.mk.inj h1).2.symm ▸ P.pairing.le hB₀ hp)
    · exact hst (Prod.mk.inj h1).1
  { treePos := tPos
    treeNeg := tNeg
    pairing :=
      { parts := insert {(s, P.loneLeaf hP), (t, [])}
          (P.pairing.parts.map ⟨Finset.map s.pairEmb, Finset.map_injective s.pairEmb⟩)
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]; intro C hC D hD hCD
          rw [Function.onFun]; dsimp only [id_eq]
          simp only [mem_coe, mem_insert, mem_map, Function.Embedding.coeFn_mk] at hC hD
          rcases hC with rfl | ⟨B₁, hB₁, rfl⟩ <;> rcases hD with rfl | ⟨B₂, hB₂, rfl⟩
          · exact False.elim (hCD rfl)
          · exact hdisj_lone B₂ hB₂
          · exact (hdisj_lone B₁ hB₁).symm
          · rw [disjoint_left]; intro x hxC hxD
            simp only [mem_map, CoupleSide.pairEmb_apply] at hxC hxD
            obtain ⟨p₁, hp₁, rfl⟩ := hxC; obtain ⟨p₂, hp₂, hpeq⟩ := hxD
            obtain rfl : p₁ = p₂ := (Prod.mk.inj hpeq).2.symm
            exact disjoint_left.1 (P.pairing.disjoint hB₁ hB₂ (fun h ↦ hCD (by rw [h]))) hp₁ hp₂
        sup_parts := by
          ext x; simp only [Finset.mem_sup, id_eq, mem_insert, mem_map, Function.Embedding.coeFn_mk]
          refine ⟨?_, fun hx ↦ ?_⟩
          · rintro ⟨B, rfl | ⟨B₀, hB₀, rfl⟩, hxB⟩
            · rcases mem_insert.1 hxB with rfl | hxB'
              · exact hs_leaves _ (loneLeaf_mem_leaves hP)
              · rw [mem_singleton.1 hxB']; exact ht_leaf
            · obtain ⟨p, hp, rfl⟩ := mem_map.1 hxB
              exact hs_leaves _ (P.subset_leaves (P.pairing.le hB₀ hp))
          · rcases hcouple_mem x hx with ⟨hx1, hx2⟩ | rfl
            · by_cases hxp : x.2 ∈ P.pairedSubset
              · obtain ⟨B₀, hB₀, hxB₀⟩ := P.pairing.exists_mem hxp
                exact ⟨B₀.map s.pairEmb, Or.inr ⟨B₀, hB₀, rfl⟩,
                  mem_map.2 ⟨x.2, hxB₀, Prod.ext hx1.symm rfl⟩⟩
              · have hmem := mem_sdiff.2 ⟨hx2, hxp⟩
                rw [sdiff_eq_singleton_loneLeaf P hP, mem_singleton] at hmem
                exact ⟨{(s, P.loneLeaf hP), (t, [])}, Or.inl rfl,
                  mem_insert.2 (Or.inl (Prod.ext hx1 hmem))⟩
            · exact ⟨{(s, P.loneLeaf hP), (t, [])}, Or.inl rfl, by simp⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, mem_insert, mem_map, Function.Embedding.coeFn_mk, not_or]
          exact ⟨(Finset.insert_ne_empty _ _).symm,
            fun ⟨B, hB, hbot⟩ ↦ P.pairing.ne_bot hB (Finset.map_eq_empty.1 hbot)⟩ }
    isPairing := by
      rw [Finpartition.isPairing_iff]; intro B hB
      simp only [mem_insert, mem_map, Function.Embedding.coeFn_mk] at hB
      rcases hB with rfl | ⟨B₀, hB₀, rfl⟩
      · exact card_pair (fun h ↦ hst (Prod.mk.inj h).1)
      · rw [card_map]; exact Finpartition.isPairing_iff.1 P.isPairing B₀ hB₀
    opposite_signs := by
      intro B hB u hu v hv huv
      simp only [mem_insert, mem_map, Function.Embedding.coeFn_mk] at hB
      rcases hB with rfl | ⟨B₀, hB₀, rfl⟩
      · simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | exact False.elim (huv rfl) |
            simp [coupleNodeSign_mk, ht_sign, hroot, hP.pathSign_loneLeaf]
      · simp only [mem_map, CoupleSide.pairEmb_apply] at hu hv
        obtain ⟨pu, hpu, rfl⟩ := hu; obtain ⟨pv, hpv, rfl⟩ := hv
        simp only [coupleNodeSign_mk, hroot]
        exact P.opposite_signs B₀ hB₀ pu hpu pv hpv (fun h ↦ huv (by rw [h])) }

/-- Canonical completion of a saturated paired ternary tree to a ternary couple by adjoining a
trivial leaf tree on the opposite side. -/
noncomputable def toTernaryCouple (P : PairedTernaryTree) (hP : P.IsSaturated) :
    TernaryCouple :=
  match hroot : P.signedTree.rootSign with
  | .pos => extendPairedToCouple P hP .pos (by simp [hroot])
  | .neg => extendPairedToCouple P hP .neg (by simp [hroot])

theorem toTernaryCouple_of_pos {P : PairedTernaryTree} (hP : P.IsSaturated)
    (hroot : P.signedTree.rootSign = .pos) :
    (P.toTernaryCouple hP).treePos = P.signedTree.tree ∧
      (P.toTernaryCouple hP).treeNeg = .leaf := by
  simp only [toTernaryCouple]; split
  · exact ⟨rfl, rfl⟩
  · next h => rw [hroot] at h; cases h

theorem toTernaryCouple_of_neg {P : PairedTernaryTree} (hP : P.IsSaturated)
    (hroot : P.signedTree.rootSign = .neg) :
    (P.toTernaryCouple hP).treePos = .leaf ∧
      (P.toTernaryCouple hP).treeNeg = P.signedTree.tree := by
  simp only [toTernaryCouple]; split
  · next h => rw [hroot] at h; cases h
  · exact ⟨rfl, rfl⟩

theorem toTernaryCouple_parts_of_pos {P : PairedTernaryTree} (hP : P.IsSaturated)
    (hroot : P.signedTree.rootSign = .pos) :
    (P.toTernaryCouple hP).pairing.parts = insert {(.pos, P.loneLeaf hP), (.neg, [])}
      (P.pairing.parts.map ⟨Finset.map CoupleSide.pos.pairEmb,
        Finset.map_injective CoupleSide.pos.pairEmb⟩) := by
  simp only [toTernaryCouple]; split
  · rfl
  · next h => rw [hroot] at h; cases h

theorem toTernaryCouple_parts_of_neg {P : PairedTernaryTree} (hP : P.IsSaturated)
    (hroot : P.signedTree.rootSign = .neg) :
    (P.toTernaryCouple hP).pairing.parts = insert {(.neg, P.loneLeaf hP), (.pos, [])}
      (P.pairing.parts.map ⟨Finset.map CoupleSide.neg.pairEmb,
        Finset.map_injective CoupleSide.neg.pairEmb⟩) := by
  simp only [toTernaryCouple]; split
  · next h => rw [hroot] at h; cases h
  · rfl

/-- Unfolding characterization of `toTernaryCouple` in terms of `treePos`, `treeNeg`, and
`pairing.parts`. -/
theorem toTernaryCouple_def (P : PairedTernaryTree) (hP : P.IsSaturated) :
    (P.toTernaryCouple hP).treePos =
      (match P.signedTree.rootSign with | .pos => P.signedTree.tree | .neg => .leaf) ∧
    (P.toTernaryCouple hP).treeNeg =
      (match P.signedTree.rootSign with | .pos => .leaf | .neg => P.signedTree.tree) ∧
    (P.toTernaryCouple hP).pairing.parts =
      (match P.signedTree.rootSign with
      | .pos => insert {(.pos, P.loneLeaf hP), (.neg, [])}
          (P.pairing.parts.map ⟨Finset.map CoupleSide.pos.pairEmb,
            Finset.map_injective CoupleSide.pos.pairEmb⟩)
      | .neg => insert {(.neg, P.loneLeaf hP), (.pos, [])}
          (P.pairing.parts.map ⟨Finset.map CoupleSide.neg.pairEmb,
            Finset.map_injective CoupleSide.neg.pairEmb⟩)) := by
  rcases h : P.signedTree.rootSign with _ | _
  · simp [h, toTernaryCouple_of_pos, toTernaryCouple_parts_of_pos]
  · simp [h, toTernaryCouple_of_neg, toTernaryCouple_parts_of_neg]

@[simp] theorem toTernaryCouple_treePos (P : PairedTernaryTree) (hP : P.IsSaturated) :
    (P.toTernaryCouple hP).treePos =
      (match P.signedTree.rootSign with | .pos => P.signedTree.tree | .neg => .leaf) :=
  (P.toTernaryCouple_def hP).1

@[simp] theorem toTernaryCouple_treeNeg (P : PairedTernaryTree) (hP : P.IsSaturated) :
    (P.toTernaryCouple hP).treeNeg =
      (match P.signedTree.rootSign with | .pos => .leaf | .neg => P.signedTree.tree) :=
  (P.toTernaryCouple_def hP).2.1

@[simp] theorem toTernaryCouple_pairing_parts (P : PairedTernaryTree) (hP : P.IsSaturated) :
    (P.toTernaryCouple hP).pairing.parts =
      (match P.signedTree.rootSign with
      | .pos => insert {(.pos, P.loneLeaf hP), (.neg, [])}
          (P.pairing.parts.map ⟨Finset.map CoupleSide.pos.pairEmb,
            Finset.map_injective CoupleSide.pos.pairEmb⟩)
      | .neg => insert {(.neg, P.loneLeaf hP), (.pos, [])}
          (P.pairing.parts.map ⟨Finset.map CoupleSide.neg.pairEmb,
            Finset.map_injective CoupleSide.neg.pairEmb⟩)) :=
  (P.toTernaryCouple_def hP).2.2

namespace IsSaturated

/-- Completing a saturated paired ternary tree preserves its scale. -/
theorem toTernaryCouple_scale {P : PairedTernaryTree} (hP : P.IsSaturated) :
    (P.toTernaryCouple hP).scale = P.signedTree.scale := by
  cases h : P.signedTree.rootSign <;> simp [TernaryCouple.scale, h]

end IsSaturated

end PairedTernaryTree

end CouplesAndPairedTrees

section Decorations

variable {V : Type*} [AddCommGroup V]

/-- A vector-valued function `k` on node paths is a *tree decoration* on `T` if at every
internal branch `p ∈ T.branches`, `k p = k (p ++ [.left]) - k (p ++ [.mid]) + k (p ++ [.right])`.
-/
def IsTreeDecoration (T : TernaryTree) (k : List ChildSlot → V) : Prop :=
  ∀ p ∈ T.branches, k p = k (p ++ [.left]) - k (p ++ [.mid]) + k (p ++ [.right])
theorem isTreeDecoration_def (T : TernaryTree) (k : List ChildSlot → V) :
    IsTreeDecoration T k = (∀ p ∈ T.branches,
      k p = k (p ++ [.left]) - k (p ++ [.mid]) + k (p ++ [.right])) := by rfl
theorem isTreeDecoration_iff (T : TernaryTree) (k : List ChildSlot → V) :
    IsTreeDecoration T k ↔ ∀ p ∈ T.branches,
      k p = k (p ++ [.left]) - k (p ++ [.mid]) + k (p ++ [.right]) := Iff.rfl

/-- Sign-weighted form of the tree-decoration identity at any internal branch `p ∈ T.branches`. -/
theorem IsTreeDecoration.sign_smul_eq {T : TernaryTree} {k : List ChildSlot → V}
    (hk : IsTreeDecoration T k) (σ : TreeSign) {p : List ChildSlot} (hp : p ∈ T.branches) :
    (pathSign σ p).toInt • k p =
      (pathSign σ (p ++ [.left])).toInt • k (p ++ [.left]) +
      (pathSign σ (p ++ [.mid])).toInt • k (p ++ [.mid]) +
      (pathSign σ (p ++ [.right])).toInt • k (p ++ [.right]) := by
  have hdec := hk p hp
  simp only [pathSign_append, pathSign_cons, pathSign_nil, ChildSlot.slotSign_left,
    ChildSlot.slotSign_mid, ChildSlot.slotSign_right, TreeSign.mul_pos, TreeSign.mul_neg_sign,
    TreeSign.toInt_neg, neg_zsmul]
  rw [hdec, zsmul_add, zsmul_sub]; abel

/-- A function `k` is a tree decoration on `T` iff the sign-weighted branch identity holds for
every root sign `σ`. -/
theorem isTreeDecoration_iff_sign_smul (T : TernaryTree) (k : List ChildSlot → V) :
    IsTreeDecoration T k ↔
      ∀ σ : TreeSign, ∀ p ∈ T.branches,
        (pathSign σ p).toInt • k p =
          (pathSign σ (p ++ [.left])).toInt • k (p ++ [.left]) +
          (pathSign σ (p ++ [.mid])).toInt • k (p ++ [.mid]) +
          (pathSign σ (p ++ [.right])).toInt • k (p ++ [.right]) := by
  refine ⟨fun hk σ p hp ↦ hk.sign_smul_eq σ hp, fun h p hp ↦ ?_⟩
  have hpos := h .pos p hp
  simp only [pathSign_append, pathSign_cons, pathSign_nil, ChildSlot.slotSign_left,
    ChildSlot.slotSign_mid, ChildSlot.slotSign_right, TreeSign.mul_pos, TreeSign.mul_neg_sign,
    TreeSign.toInt_neg, neg_zsmul] at hpos
  rcases TreeSign.eq_or_eq_neg (pathSign .pos p) .pos with h1 | h1 <;> rw [h1] at hpos
  · simp only [TreeSign.toInt_pos, one_zsmul] at hpos; rw [hpos]; abel
  · simp only [TreeSign.neg_pos, TreeSign.toInt_negSign, neg_one_zsmul, neg_neg] at hpos
    have hneg := congrArg Neg.neg hpos
    simp only [neg_neg] at hneg; rw [hneg]; abel

/-- Explicit recursive evaluation of a tree decoration on `T` from prescribed leaf values `f`,
returning `0` outside `T.nodes`. -/
def evalLeafDecoration : TernaryTree → (List ChildSlot → V) → List ChildSlot → V
  | .leaf, f, [] => f []
  | .leaf, _, _ :: _ => 0
  | .node l m r, f, [] =>
      evalLeafDecoration l (fun q ↦ f (.left :: q)) [] -
      evalLeafDecoration m (fun q ↦ f (.mid :: q)) [] +
      evalLeafDecoration r (fun q ↦ f (.right :: q)) []
  | .node l _ _, f, .left :: q => evalLeafDecoration l (fun s ↦ f (.left :: s)) q
  | .node _ m _, f, .mid :: q => evalLeafDecoration m (fun s ↦ f (.mid :: s)) q
  | .node _ _ r, f, .right :: q => evalLeafDecoration r (fun s ↦ f (.right :: s)) q

theorem evalLeafDecoration_def (T : TernaryTree) (f : List ChildSlot → V)
    (p : List ChildSlot) : evalLeafDecoration T f p = match T, p with
      | .leaf, [] => f []
      | .leaf, _ :: _ => 0
      | .node l m r, [] =>
          evalLeafDecoration l (fun q ↦ f (.left :: q)) [] -
          evalLeafDecoration m (fun q ↦ f (.mid :: q)) [] +
          evalLeafDecoration r (fun q ↦ f (.right :: q)) []
      | .node l _ _, .left :: q => evalLeafDecoration l (fun s ↦ f (.left :: s)) q
      | .node _ m _, .mid :: q => evalLeafDecoration m (fun s ↦ f (.mid :: s)) q
      | .node _ _ r, .right :: q => evalLeafDecoration r (fun s ↦ f (.right :: s)) q := by
  cases T <;> cases p with | nil => rfl | cons c q => cases c <;> rfl

@[simp] theorem evalLeafDecoration_leaf_nil (f : List ChildSlot → V) :
    evalLeafDecoration .leaf f [] = f [] := by rfl
@[simp] theorem evalLeafDecoration_leaf_cons (f : List ChildSlot → V) (c : ChildSlot)
    (p : List ChildSlot) : evalLeafDecoration .leaf f (c :: p) = 0 := by rfl
@[simp] theorem evalLeafDecoration_node_nil (l m r : TernaryTree) (f : List ChildSlot → V) :
    evalLeafDecoration (.node l m r) f [] =
      evalLeafDecoration l (fun q ↦ f (.left :: q)) [] -
      evalLeafDecoration m (fun q ↦ f (.mid :: q)) [] +
      evalLeafDecoration r (fun q ↦ f (.right :: q)) [] := by rfl
@[simp] theorem evalLeafDecoration_node_left (l m r : TernaryTree) (f : List ChildSlot → V)
    (p : List ChildSlot) : evalLeafDecoration (.node l m r) f (.left :: p) =
      evalLeafDecoration l (fun s ↦ f (.left :: s)) p := by rfl
@[simp] theorem evalLeafDecoration_node_mid (l m r : TernaryTree) (f : List ChildSlot → V)
    (p : List ChildSlot) : evalLeafDecoration (.node l m r) f (.mid :: p) =
      evalLeafDecoration m (fun s ↦ f (.mid :: s)) p := by rfl
@[simp] theorem evalLeafDecoration_node_right (l m r : TernaryTree) (f : List ChildSlot → V)
    (p : List ChildSlot) : evalLeafDecoration (.node l m r) f (.right :: p) =
      evalLeafDecoration r (fun s ↦ f (.right :: s)) p := by rfl

/-- `evalLeafDecoration` vanishes outside `T.nodes`. -/
theorem evalLeafDecoration_eq_zero_of_notMem_nodes {T : TernaryTree} {f : List ChildSlot → V}
    {p : List ChildSlot} (hp : p ∉ T.nodes) : evalLeafDecoration T f p = 0 := by
  induction T generalizing f p with
  | leaf => cases p with | nil => simp at hp | cons _ _ => simp
  | node l m r ihl ihm ihr =>
    cases p with
    | nil => exact False.elim (hp (TernaryTree.root_mem_nodes _))
    | cons c q =>
      rw [TernaryTree.mem_nodes_iff] at hp
      cases c <;> first | exact ihl (by simpa [TernaryTree.mem_nodes_iff] using hp)
                        | exact ihm (by simpa [TernaryTree.mem_nodes_iff] using hp)
                        | exact ihr (by simpa [TernaryTree.mem_nodes_iff] using hp)

/-- On every leaf `p ∈ T.leaves`, `evalLeafDecoration T f p` equals `f p`. -/
theorem evalLeafDecoration_eq_of_mem_leaves {T : TernaryTree} {f : List ChildSlot → V}
    {p : List ChildSlot} (hp : p ∈ T.leaves) : evalLeafDecoration T f p = f p := by
  induction T generalizing f p with
  | leaf => rw [TernaryTree.leaves_leaf, mem_singleton] at hp; subst hp; simp
  | node l m r ihl ihm ihr =>
    cases p with
    | nil => simp at hp
    | cons c q =>
      cases c <;> (first | exact ihl (by simpa using hp) | exact ihm (by simpa using hp)
                         | exact ihr (by simpa using hp))

/-- `evalLeafDecoration T f` satisfies `IsTreeDecoration T`. -/
theorem isTreeDecoration_evalLeafDecoration (T : TernaryTree) (f : List ChildSlot → V) :
    IsTreeDecoration T (evalLeafDecoration T f) := by
  induction T generalizing f with
  | leaf => intro p hp; simp at hp
  | node l m r ihl ihm ihr =>
    rintro (_ | ⟨c, q⟩) hp
    · simp
    · cases c <;> (first | exact ihl (fun s ↦ f (.left :: s)) q (by simpa using hp)
                         | exact ihm (fun s ↦ f (.mid :: s)) q (by simpa using hp)
                         | exact ihr (fun s ↦ f (.right :: s)) q (by simpa using hp))

private lemma isTreeDecoration_cons {l m r : TernaryTree} {k : List ChildSlot → V}
    (hk : IsTreeDecoration (.node l m r) k) (c : ChildSlot) :
    IsTreeDecoration (match c with | .left => l | .mid => m | .right => r)
      (fun q ↦ k (c :: q)) := by
  intro q hq; cases c <;>
    (first | exact hk (.left :: q) (by simpa using hq) | exact hk (.mid :: q) (by simpa using hq)
           | exact hk (.right :: q) (by simpa using hq))

/-- Any two tree decorations on `T` that agree on all leaves of `T` agree on every node in
`T.nodes`. -/
theorem IsTreeDecoration.eqOn_nodes_of_eqOn_leaves {T : TernaryTree}
    {k₁ k₂ : List ChildSlot → V} (hk₁ : IsTreeDecoration T k₁) (hk₂ : IsTreeDecoration T k₂)
    (hleaves : ∀ p ∈ T.leaves, k₁ p = k₂ p) : ∀ p ∈ T.nodes, k₁ p = k₂ p := by
  induction T generalizing k₁ k₂ with
  | leaf => intro p hp; rw [TernaryTree.nodes_leaf, mem_singleton] at hp; subst hp
            exact hleaves [] (by simp)
  | node l m r ihl ihm ihr =>
    have hl := ihl (isTreeDecoration_cons hk₁ .left) (isTreeDecoration_cons hk₂ .left)
      (fun q hq ↦ hleaves (.left :: q) (by simpa using hq))
    have hm := ihm (isTreeDecoration_cons hk₁ .mid) (isTreeDecoration_cons hk₂ .mid)
      (fun q hq ↦ hleaves (.mid :: q) (by simpa using hq))
    have hr := ihr (isTreeDecoration_cons hk₁ .right) (isTreeDecoration_cons hk₂ .right)
      (fun q hq ↦ hleaves (.right :: q) (by simpa using hq))
    rintro (_ | ⟨c, q⟩) hp
    · have h1 := hk₁ [] (by simp); have h2 := hk₂ [] (by simp)
      simp only [List.nil_append] at h1 h2
      rw [h1, h2, hl [] (TernaryTree.root_mem_nodes l), hm [] (TernaryTree.root_mem_nodes m),
        hr [] (TernaryTree.root_mem_nodes r)]
    · cases c <;> (first | exact hl q (by simpa using hp) | exact hm q (by simpa using hp)
                         | exact hr q (by simpa using hp))

/-- Signed leaf-sum formula for any tree decoration on `T`. -/
theorem IsTreeDecoration.sign_sum_leaves_eq_root {T : TernaryTree} {k : List ChildSlot → V}
    (hk : IsTreeDecoration T k) (σ : TreeSign) :
    σ.toInt • k [] = ∑ p ∈ T.leaves, (pathSign σ p).toInt • k p := by
  induction T generalizing k σ with
  | leaf => simp
  | node l m r ihl ihm ihr =>
    rw [TernaryTree.leaves_node, sum_union (disjoint_union_left.2
      ⟨TernaryTree.disjoint_consEmb_finset .left .right (by decide) _ _,
        TernaryTree.disjoint_consEmb_finset .mid .right (by decide) _ _⟩),
      sum_union (TernaryTree.disjoint_consEmb_finset .left .mid (by decide) _ _),
      sum_map, sum_map, sum_map]
    simp only [ChildSlot.consEmb_apply, pathSign_cons, ChildSlot.slotSign_left,
      ChildSlot.slotSign_mid, ChildSlot.slotSign_right, TreeSign.mul_pos, TreeSign.mul_neg_sign]
    rw [← ihl (isTreeDecoration_cons hk .left) σ, ← ihm (isTreeDecoration_cons hk .mid) (-σ),
      ← ihr (isTreeDecoration_cons hk .right) σ]
    simpa using hk.sign_smul_eq σ (p := []) (by simp)

/-- A decoration on a ternary couple `Q` consists of tree decorations on `Q.treePos` and
`Q.treeNeg` that take equal values on each paired block of `Q.pairing`. -/
def IsCoupleDecoration (Q : TernaryCouple) (k : CoupleNode → V) : Prop :=
  IsTreeDecoration Q.treePos (fun p ↦ k (.pos, p)) ∧
  IsTreeDecoration Q.treeNeg (fun p ↦ k (.neg, p)) ∧
  ∀ B ∈ Q.pairing.parts, ∀ u ∈ B, ∀ v ∈ B, k u = k v
theorem isCoupleDecoration_def (Q : TernaryCouple) (k : CoupleNode → V) :
    IsCoupleDecoration Q k =
      (IsTreeDecoration Q.treePos (fun p ↦ k (.pos, p)) ∧
       IsTreeDecoration Q.treeNeg (fun p ↦ k (.neg, p)) ∧
       ∀ B ∈ Q.pairing.parts, ∀ u ∈ B, ∀ v ∈ B, k u = k v) := by rfl
theorem isCoupleDecoration_iff (Q : TernaryCouple) (k : CoupleNode → V) :
    IsCoupleDecoration Q k ↔
      IsTreeDecoration Q.treePos (fun p ↦ k (.pos, p)) ∧
      IsTreeDecoration Q.treeNeg (fun p ↦ k (.neg, p)) ∧
      ∀ B ∈ Q.pairing.parts, ∀ u ∈ B, ∀ v ∈ B, k u = k v := Iff.rfl

/-- For any decoration on a ternary couple `Q`, the two roots take the same value:
`k (.pos, []) = k (.neg, [])`. -/
theorem IsCoupleDecoration.root_eq {Q : TernaryCouple} {k : CoupleNode → V}
    (hk : IsCoupleDecoration Q k) : k (.pos, []) = k (.neg, []) := by
  have hpos := hk.1.sign_sum_leaves_eq_root .pos
  have hneg := hk.2.1.sign_sum_leaves_eq_root .neg
  simp only [TreeSign.toInt_pos, one_zsmul, TreeSign.toInt_negSign, neg_one_zsmul] at hpos hneg
  have hsum_split :
      ∑ u ∈ coupleLeaves Q.treePos Q.treeNeg, (coupleNodeSign u).toInt • k u =
        (∑ p ∈ Q.treePos.leaves, (pathSign .pos p).toInt • k (.pos, p)) +
        (∑ p ∈ Q.treeNeg.leaves, (pathSign .neg p).toInt • k (.neg, p)) := by
    rw [coupleLeaves, sum_union (disjoint_pairEmb_pos_neg _ _), sum_map, sum_map]; simp
  have hbi : coupleLeaves Q.treePos Q.treeNeg = Q.pairing.parts.biUnion id := by
    ext x; simp only [mem_biUnion, id_eq]
    exact ⟨fun hx ↦ ⟨Q.pairing.part x, Q.pairing.part_mem.2 hx, Q.pairing.mem_part hx⟩,
      fun ⟨B, hB, hxB⟩ ↦ Q.pairing.le hB hxB⟩
  have hzero : ∑ u ∈ coupleLeaves Q.treePos Q.treeNeg, (coupleNodeSign u).toInt • k u = 0 := by
    rw [hbi, sum_biUnion (fun _ hB₁ _ hB₂ hne ↦ Q.pairing.disjoint hB₁ hB₂ hne)]
    refine sum_eq_zero fun B hB ↦ ?_
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (Finpartition.isPairing_iff.1 Q.isPairing B hB)
    have hsign := Q.opposite_signs {u, v} hB u (mem_insert_self u {v})
      v (mem_insert_of_mem (mem_singleton_self v)) huv
    have hk_eq := hk.2.2 {u, v} hB u (mem_insert_self u {v}) v
      (mem_insert_of_mem (mem_singleton_self v))
    simp only [id_eq, sum_pair huv]
    rw [hsign, TreeSign.toInt_neg, neg_zsmul, ← hk_eq, add_neg_cancel]
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg, hpos, hneg, ← hsum_split, hzero])

end Decorations

section Witnesses

private def unitScaleTree : TernaryTree := .node .leaf .leaf .leaf
private def miniB1 : Finset CoupleNode := {(.pos, [.left]), (.pos, [.mid])}
private def miniB2 : Finset CoupleNode := {(.pos, [.right]), (.neg, [.left])}
private def miniB3 : Finset CoupleNode := {(.neg, [.mid]), (.neg, [.right])}

private lemma unitScaleTree_leaves : unitScaleTree.leaves = {[.left], [.mid], [.right]} := by
  simp only [unitScaleTree, TernaryTree.leaves_node, TernaryTree.leaves_leaf,
    Finset.map_singleton, ChildSlot.consEmb_apply]
  ext p; simp

private lemma unitScaleTree_branches : unitScaleTree.branches = {[]} := by
  simp [unitScaleTree]

/-- Concrete scale-`2` ternary couple built from two scale-`1` trees and three opposite-sign
pairs. -/
def nontrivialTernaryCouple : TernaryCouple where
  treePos := unitScaleTree
  treeNeg := unitScaleTree
  pairing :=
    { parts := {miniB1, miniB2, miniB3}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
        rw [Function.onFun]; dsimp only [id_eq]
        simp only [mem_coe, mem_insert, mem_singleton] at hA hB
        rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
          first | exact False.elim (hAB rfl) | decide
      sup_parts := by rw [coupleLeaves, unitScaleTree_leaves]; decide
      bot_notMem := by rw [Finset.bot_eq_empty]; decide }
  isPairing := by rw [Finpartition.isPairing_iff]; decide
  opposite_signs := by
    have h : ∀ B ∈ ({miniB1, miniB2, miniB3} : Finset (Finset CoupleNode)),
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → coupleNodeSign v = -(coupleNodeSign u) := by decide
    exact h

/-- Unfolding characterization of `nontrivialTernaryCouple` in terms of `treePos`, `treeNeg`, and
`pairing.parts`. -/
theorem nontrivialTernaryCouple_def :
    nontrivialTernaryCouple.treePos = .node .leaf .leaf .leaf ∧
    nontrivialTernaryCouple.treeNeg = .node .leaf .leaf .leaf ∧
    nontrivialTernaryCouple.pairing.parts =
      {{(.pos, [.left]), (.pos, [.mid])},
       {(.pos, [.right]), (.neg, [.left])},
       {(.neg, [.mid]), (.neg, [.right])}} :=
  ⟨rfl, rfl, rfl⟩

@[simp] theorem nontrivialTernaryCouple_treePos :
    nontrivialTernaryCouple.treePos = .node .leaf .leaf .leaf :=
  nontrivialTernaryCouple_def.1

@[simp] theorem nontrivialTernaryCouple_treeNeg :
    nontrivialTernaryCouple.treeNeg = .node .leaf .leaf .leaf :=
  nontrivialTernaryCouple_def.2.1

@[simp] theorem nontrivialTernaryCouple_pairing_parts :
    nontrivialTernaryCouple.pairing.parts =
      {{(.pos, [.left]), (.pos, [.mid])},
       {(.pos, [.right]), (.neg, [.left])},
       {(.neg, [.mid]), (.neg, [.right])}} :=
  nontrivialTernaryCouple_def.2.2

/-- Explicit integer-valued decoration on `nontrivialTernaryCouple` taking three distinct pair
values `1`, `2`, `3` and common root value `2`. -/
def nontrivialCoupleDecoration : CoupleNode → ℤ
  | (.pos, []) => 2 | (.neg, []) => 2 | (.pos, [.left]) => 1 | (.pos, [.mid]) => 1
  | (.pos, [.right]) => 2 | (.neg, [.left]) => 2 | (.neg, [.mid]) => 3
  | (.neg, [.right]) => 3 | _ => 0

theorem nontrivialCoupleDecoration_def (u : CoupleNode) :
    nontrivialCoupleDecoration u = match u with
      | (.pos, []) => 2 | (.neg, []) => 2 | (.pos, [.left]) => 1
      | (.pos, [.mid]) => 1 | (.pos, [.right]) => 2 | (.neg, [.left]) => 2
      | (.neg, [.mid]) => 3 | (.neg, [.right]) => 3 | _ => 0 := by
  rcases u with ⟨s, p⟩
  cases s <;> cases p with | nil => rfl | cons c q => cases c <;> cases q <;> rfl

/-- Non-vacuity and nontriviality witness: there exists a scale-`2` `(1, 1)` ternary couple with
`3` pairs admitting an `IsCoupleDecoration` whose leaf values are not all equal. -/
theorem exists_nontrivial_ternaryCouple :
    ∃ (Q : TernaryCouple) (k : CoupleNode → ℤ),
      Q.treePos.scale = 1 ∧ Q.treeNeg.scale = 1 ∧ Q.scale = 2 ∧
        #Q.pairing.parts = 3 ∧ IsCoupleDecoration Q k ∧
        ∃ u ∈ coupleLeaves Q.treePos Q.treeNeg, ∃ v ∈ coupleLeaves Q.treePos Q.treeNeg,
          k u ≠ k v := by
  refine ⟨nontrivialTernaryCouple, nontrivialCoupleDecoration, rfl, rfl, rfl, by decide, ?_,
    (.pos, [.left]), by simp [nontrivialTernaryCouple, unitScaleTree_leaves],
    (.neg, [.right]), by simp [nontrivialTernaryCouple, unitScaleTree_leaves], by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp; simp only [nontrivialTernaryCouple, unitScaleTree_branches, mem_singleton] at hp
    subst hp; decide
  · intro p hp; simp only [nontrivialTernaryCouple, unitScaleTree_branches, mem_singleton] at hp
    subst hp; decide
  · have h : ∀ B ∈ ({miniB1, miniB2, miniB3} : Finset (Finset CoupleNode)),
        ∀ u ∈ B, ∀ v ∈ B, nontrivialCoupleDecoration u = nontrivialCoupleDecoration v := by
      decide
    exact h

/-- Non-vacuity witness for saturated paired ternary trees of scale `1` whose completion yields a
scale-`1` ternary couple. -/
theorem exists_nontrivial_saturated_pairedTernaryTree :
    ∃ P : PairedTernaryTree, P.signedTree.scale = 1 ∧ P.IsSaturated := by
  let st : SignedTernaryTree := ⟨.pos, unitScaleTree⟩
  let sub : Finset (List ChildSlot) := {[.left], [.mid]}
  let part : Finpartition sub := Finpartition.indiscrete (by simp [sub])
  refine ⟨⟨st, sub, by simp only [st, unitScaleTree_leaves]; decide, part, ?_, ?_⟩, rfl, ?_⟩
  · rw [Finpartition.isPairing_iff]; intro B hB
    simp only [part, Finpartition.indiscrete_parts, mem_singleton] at hB; subst hB; decide
  · intro B hB u hu v hv huv
    simp only [part, Finpartition.indiscrete_parts, mem_singleton] at hB; subst hB
    have h : ∀ u ∈ sub, ∀ v ∈ sub, u ≠ v →
        pathSign st.rootSign v = -(pathSign st.rootSign u) := by decide
    exact h u hu v hv huv
  · rw [PairedTernaryTree.isSaturated_iff]; simp only [st, unitScaleTree_leaves, sub]; decide

end Witnesses

end SimpleGraph
