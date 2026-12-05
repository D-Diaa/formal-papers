/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Data.Set.Finite.List

/-!
# Symbolic Expression Trees and Ordered Symbolic Forests

This module develops universe-polymorphic algebraic expression trees (`Statistics.SymbolicTree`)
built from unary operators, binary operators, and input features, together with their structural
complexity measures (depth, operator count, leaf count, node count, and depth-stratified counts),
prefix-free preorder encodings, countability and bounded-complexity finiteness, and ordered
symbolic forests with linear design-matrix evaluation. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Statistics.SymbolicTree`: inductive symbolic expression tree over unary operators `OpU`,
  binary operators `OpB`, and leaf features `Feat`.
* `Statistics.SymbolicTree.depth`, `Statistics.SymbolicTree.opCount`,
  `Statistics.SymbolicTree.leafCount`, `Statistics.SymbolicTree.nodeCount`,
  `Statistics.SymbolicTree.opCountAtDepth`, `Statistics.SymbolicTree.leafCountAtDepth`:
  structural complexity invariants and depth-stratified counts.
* `Statistics.SymbolicTree.preorderCode`, `Statistics.SymbolicTree.opList`,
  `Statistics.SymbolicTree.featList`, `Statistics.SymbolicTree.opFreq`,
  `Statistics.SymbolicTree.featFreq`, `Statistics.SymbolicTree.eval`:
  preorder traversal encodings, symbol frequency counts, and semantic evaluation.
* `Statistics.SymbolicForest`, `Statistics.forestOpCount`, `Statistics.forestLeafCount`,
  `Statistics.forestEval`, `Statistics.symbolicDesignMatrix`: ordered `K`-tree symbolic forests,
  aggregate complexity counts, affine-linear evaluation, and design matrices.

## Main results

* `Statistics.SymbolicTree.leafCount_pos`,
  `Statistics.SymbolicTree.leafCount_le_opCount_add_one`,
  `Statistics.SymbolicTree.nodeCount_eq_opCount_add_leafCount`,
  `Statistics.SymbolicTree.nodeCount_le_two_mul_opCount_add_one`,
  `Statistics.SymbolicTree.depth_le_opCount`: structural bounds relating leaf, operator, node
  counts, and tree depth.
* `Statistics.SymbolicTree.opCountAtDepth_eq_zero_of_depth_lt`,
  `Statistics.SymbolicTree.leafCountAtDepth_eq_zero_of_depth_lt`,
  `Statistics.SymbolicTree.sum_opCountAtDepth_eq_opCount`,
  `Statistics.SymbolicTree.sum_leafCountAtDepth_eq_leafCount`,
  `Statistics.SymbolicTree.sum_opFreq_eq_opCount`,
  `Statistics.SymbolicTree.sum_featFreq_eq_leafCount`: depth-stratified and frequency-sum
  identities.
* `Statistics.SymbolicTree.encode_injective`, `Statistics.instCountableSymbolicTree`,
  `Statistics.SymbolicTree.finite_opCount_le`: injectivity of preorder encodings, countability
  over countable alphabets, and finiteness under bounded operator counts.
* `Statistics.forestLeafCount_le_forestOpCount_add`, `Statistics.finite_forestOpCount_le`,
  `Statistics.symbolicDesignMatrix_mulVec`: forest complexity bounds, bounded-complexity
  finiteness, and equivalence between design-matrix multiplication and affine forest evaluation.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  ISBN 978-0-521-89806-5, doi:10.1017/cbo9780511801655.
* T. Hastie, R. Tibshirani, and J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
  Springer, New York, 2009, ISBN 978-0-387-84857-0, doi:10.1007/978-0-387-84858-7.
* L. Breiman, J. H. Friedman, R. A. Olshen, and C. J. Stone, *Classification and Regression
  Trees*, Wadsworth International Group, 1984, ISBN 0-534-98053-8.

## Tags

symbolic expression tree, symbolic regression, preorder encoding, symbolic forest, design matrix
-/

public section

namespace Statistics

universe u v w

/-- A symbolic expression tree built from leaf features `Feat`, unary operators `OpU`,
and binary operators `OpB`. -/
inductive SymbolicTree (OpU : Type u) (OpB : Type v) (Feat : Type w) : Type (max u v w)
  | leaf (feat : Feat)
  | unary (op : OpU) (child : SymbolicTree OpU OpB Feat)
  | binary (op : OpB) (left right : SymbolicTree OpU OpB Feat)
  deriving DecidableEq

namespace SymbolicTree

variable {OpU : Type u} {OpB : Type v} {Feat : Type w}

/-- The depth (height) of a symbolic expression tree, with leaves at depth `0`. -/
def depth : SymbolicTree OpU OpB Feat → ℕ
  | .leaf _ => 0
  | .unary _ c => c.depth + 1
  | .binary _ l r => max l.depth r.depth + 1

@[simp] theorem depth_leaf (h : Feat) :
    (leaf h : SymbolicTree OpU OpB Feat).depth = 0 := by rfl

@[simp] theorem depth_unary (op : OpU) (c : SymbolicTree OpU OpB Feat) :
    (unary op c).depth = c.depth + 1 := by rfl

@[simp] theorem depth_binary (op : OpB) (l r : SymbolicTree OpU OpB Feat) :
    (binary op l r).depth = max l.depth r.depth + 1 := by rfl

/-- The total number of internal (unary and binary) operator nodes in a symbolic tree. -/
def opCount : SymbolicTree OpU OpB Feat → ℕ
  | .leaf _ => 0
  | .unary _ c => c.opCount + 1
  | .binary _ l r => l.opCount + r.opCount + 1

@[simp] theorem opCount_leaf (h : Feat) :
    (leaf h : SymbolicTree OpU OpB Feat).opCount = 0 := by rfl

@[simp] theorem opCount_unary (op : OpU) (c : SymbolicTree OpU OpB Feat) :
    (unary op c).opCount = c.opCount + 1 := by rfl

@[simp] theorem opCount_binary (op : OpB) (l r : SymbolicTree OpU OpB Feat) :
    (binary op l r).opCount = l.opCount + r.opCount + 1 := by rfl

/-- The number of leaf (feature) nodes in a symbolic tree. -/
def leafCount : SymbolicTree OpU OpB Feat → ℕ
  | .leaf _ => 1
  | .unary _ c => c.leafCount
  | .binary _ l r => l.leafCount + r.leafCount

@[simp] theorem leafCount_leaf (h : Feat) :
    (leaf h : SymbolicTree OpU OpB Feat).leafCount = 1 := by rfl

@[simp] theorem leafCount_unary (op : OpU) (c : SymbolicTree OpU OpB Feat) :
    (unary op c).leafCount = c.leafCount := by rfl

@[simp] theorem leafCount_binary (op : OpB) (l r : SymbolicTree OpU OpB Feat) :
    (binary op l r).leafCount = l.leafCount + r.leafCount := by rfl

/-- The total number of nodes (operators and leaves) in a symbolic tree. -/
def nodeCount : SymbolicTree OpU OpB Feat → ℕ
  | .leaf _ => 1
  | .unary _ c => c.nodeCount + 1
  | .binary _ l r => l.nodeCount + r.nodeCount + 1

@[simp] theorem nodeCount_leaf (h : Feat) :
    (leaf h : SymbolicTree OpU OpB Feat).nodeCount = 1 := by rfl

@[simp] theorem nodeCount_unary (op : OpU) (c : SymbolicTree OpU OpB Feat) :
    (unary op c).nodeCount = c.nodeCount + 1 := by rfl

@[simp] theorem nodeCount_binary (op : OpB) (l r : SymbolicTree OpU OpB Feat) :
    (binary op l r).nodeCount = l.nodeCount + r.nodeCount + 1 := by rfl

/-- The number of operator nodes occurring at depth `m` from the root (root at depth `0`). -/
def opCountAtDepth : SymbolicTree OpU OpB Feat → ℕ → ℕ
  | .leaf _, _ => 0
  | .unary _ _, 0 => 1
  | .unary _ c, m + 1 => c.opCountAtDepth m
  | .binary _ _ _, 0 => 1
  | .binary _ l r, m + 1 => l.opCountAtDepth m + r.opCountAtDepth m

@[simp] theorem opCountAtDepth_leaf (h : Feat) (m : ℕ) :
    (leaf h : SymbolicTree OpU OpB Feat).opCountAtDepth m = 0 := by rfl

@[simp] theorem opCountAtDepth_unary_zero (op : OpU) (c : SymbolicTree OpU OpB Feat) :
    (unary op c).opCountAtDepth 0 = 1 := by rfl

@[simp] theorem opCountAtDepth_unary_succ (op : OpU) (c : SymbolicTree OpU OpB Feat) (m : ℕ) :
    (unary op c).opCountAtDepth (m + 1) = c.opCountAtDepth m := by rfl

@[simp] theorem opCountAtDepth_binary_zero (op : OpB) (l r : SymbolicTree OpU OpB Feat) :
    (binary op l r).opCountAtDepth 0 = 1 := by rfl

@[simp] theorem opCountAtDepth_binary_succ (op : OpB) (l r : SymbolicTree OpU OpB Feat) (m : ℕ) :
    (binary op l r).opCountAtDepth (m + 1) = l.opCountAtDepth m + r.opCountAtDepth m := by rfl

/-- The number of leaf nodes occurring at depth `m` from the root (root at depth `0`). -/
def leafCountAtDepth : SymbolicTree OpU OpB Feat → ℕ → ℕ
  | .leaf _, 0 => 1
  | .leaf _, _ + 1 => 0
  | .unary _ _, 0 => 0
  | .unary _ c, m + 1 => c.leafCountAtDepth m
  | .binary _ _ _, 0 => 0
  | .binary _ l r, m + 1 => l.leafCountAtDepth m + r.leafCountAtDepth m

@[simp] theorem leafCountAtDepth_leaf_zero (h : Feat) :
    (leaf h : SymbolicTree OpU OpB Feat).leafCountAtDepth 0 = 1 := by rfl

@[simp] theorem leafCountAtDepth_leaf_succ (h : Feat) (m : ℕ) :
    (leaf h : SymbolicTree OpU OpB Feat).leafCountAtDepth (m + 1) = 0 := by rfl

@[simp] theorem leafCountAtDepth_unary_zero (op : OpU) (c : SymbolicTree OpU OpB Feat) :
    (unary op c).leafCountAtDepth 0 = 0 := by rfl

@[simp] theorem leafCountAtDepth_unary_succ (op : OpU) (c : SymbolicTree OpU OpB Feat) (m : ℕ) :
    (unary op c).leafCountAtDepth (m + 1) = c.leafCountAtDepth m := by rfl

@[simp] theorem leafCountAtDepth_binary_zero (op : OpB) (l r : SymbolicTree OpU OpB Feat) :
    (binary op l r).leafCountAtDepth 0 = 0 := by rfl

@[simp] theorem leafCountAtDepth_binary_succ (op : OpB) (l r : SymbolicTree OpU OpB Feat)
    (m : ℕ) :
    (binary op l r).leafCountAtDepth (m + 1) = l.leafCountAtDepth m + r.leafCountAtDepth m := by
  rfl

/-- The preorder shape code of a symbolic tree, tagging leaves with `0`, unary nodes with `1`,
and binary nodes with `2`. -/
def preorderCode : SymbolicTree OpU OpB Feat → List (Fin 3)
  | .leaf _ => [0]
  | .unary _ c => 1 :: c.preorderCode
  | .binary _ l r => 2 :: (l.preorderCode ++ r.preorderCode)

@[simp] theorem preorderCode_leaf (h : Feat) :
    (leaf h : SymbolicTree OpU OpB Feat).preorderCode = [0] := by rfl

@[simp] theorem preorderCode_unary (op : OpU) (c : SymbolicTree OpU OpB Feat) :
    (unary op c).preorderCode = 1 :: c.preorderCode := by rfl

@[simp] theorem preorderCode_binary (op : OpB) (l r : SymbolicTree OpU OpB Feat) :
    (binary op l r).preorderCode = 2 :: (l.preorderCode ++ r.preorderCode) := by rfl

/-- The preorder list of operator labels (`Sum.inl` for unary, `Sum.inr` for binary) in a tree. -/
def opList : SymbolicTree OpU OpB Feat → List (OpU ⊕ OpB)
  | .leaf _ => []
  | .unary op c => Sum.inl op :: c.opList
  | .binary op l r => Sum.inr op :: (l.opList ++ r.opList)

@[simp] theorem opList_leaf (h : Feat) :
    (leaf h : SymbolicTree OpU OpB Feat).opList = [] := by rfl

@[simp] theorem opList_unary (op : OpU) (c : SymbolicTree OpU OpB Feat) :
    (unary op c).opList = Sum.inl op :: c.opList := by rfl

@[simp] theorem opList_binary (op : OpB) (l r : SymbolicTree OpU OpB Feat) :
    (binary op l r).opList = Sum.inr op :: (l.opList ++ r.opList) := by rfl

/-- The preorder list of feature labels appearing at the leaves of a symbolic tree. -/
def featList : SymbolicTree OpU OpB Feat → List Feat
  | .leaf h => [h]
  | .unary _ c => c.featList
  | .binary _ l r => l.featList ++ r.featList

@[simp] theorem featList_leaf (h : Feat) :
    (leaf h : SymbolicTree OpU OpB Feat).featList = [h] := by rfl

@[simp] theorem featList_unary (op : OpU) (c : SymbolicTree OpU OpB Feat) :
    (unary op c).featList = c.featList := by rfl

@[simp] theorem featList_binary (op : OpB) (l r : SymbolicTree OpU OpB Feat) :
    (binary op l r).featList = l.featList ++ r.featList := by rfl

private lemma list_count_eq_of_lawfulBEq {α : Type*} {b₁ b₂ : BEq α}
    [@LawfulBEq α b₁] [@LawfulBEq α b₂] (l : List α) (a : α) :
    @List.count α b₁ a l = @List.count α b₂ a l := by
  simp only [List.count_eq_countP]
  congr 1
  funext x
  exact Bool.eq_iff_iff.mpr ((@beq_iff_eq α b₁ _ x a).trans (@beq_iff_eq α b₂ _ x a).symm)

/-- The multiplicity of operator `o` in a symbolic tree. -/
noncomputable def opFreq (t : SymbolicTree OpU OpB Feat) (o : OpU ⊕ OpB) : ℕ := by
  classical exact t.opList.count o

/-- Unfolding lemma for `SymbolicTree.opFreq` with any decidable equality on operators. -/
theorem opFreq_def [DecidableEq OpU] [DecidableEq OpB]
    (t : SymbolicTree OpU OpB Feat) (o : OpU ⊕ OpB) :
    t.opFreq o = t.opList.count o := by
  unfold opFreq
  apply list_count_eq_of_lawfulBEq

/-- The multiplicity of feature `h` among the leaves of a symbolic tree. -/
noncomputable def featFreq (t : SymbolicTree OpU OpB Feat) (h : Feat) : ℕ := by
  classical exact t.featList.count h

/-- Unfolding lemma for `SymbolicTree.featFreq` with any decidable equality on features. -/
theorem featFreq_def [DecidableEq Feat] (t : SymbolicTree OpU OpB Feat) (h : Feat) :
    t.featFreq h = t.featList.count h := by
  unfold featFreq
  apply list_count_eq_of_lawfulBEq

/-- Semantic evaluation of a symbolic tree given unary semantics `evalU`, binary semantics `evalB`,
and a feature valuation `x`. -/
def eval {α : Type*} (evalU : OpU → α → α) (evalB : OpB → α → α → α) :
    SymbolicTree OpU OpB Feat → (Feat → α) → α
  | .leaf h, x => x h
  | .unary op c, x => evalU op (c.eval evalU evalB x)
  | .binary op l r, x => evalB op (l.eval evalU evalB x) (r.eval evalU evalB x)

@[simp] theorem eval_leaf {α : Type*} (evalU : OpU → α → α) (evalB : OpB → α → α → α)
    (h : Feat) (x : Feat → α) :
    (leaf h : SymbolicTree OpU OpB Feat).eval evalU evalB x = x h := by rfl

@[simp] theorem eval_unary {α : Type*} (evalU : OpU → α → α) (evalB : OpB → α → α → α)
    (op : OpU) (c : SymbolicTree OpU OpB Feat) (x : Feat → α) :
    (unary op c).eval evalU evalB x = evalU op (c.eval evalU evalB x) := by rfl

@[simp] theorem eval_binary {α : Type*} (evalU : OpU → α → α) (evalB : OpB → α → α → α)
    (op : OpB) (l r : SymbolicTree OpU OpB Feat) (x : Feat → α) :
    (binary op l r).eval evalU evalB x =
      evalB op (l.eval evalU evalB x) (r.eval evalU evalB x) := by rfl

/-- Every symbolic expression tree has at least one leaf. -/
theorem leafCount_pos (t : SymbolicTree OpU OpB Feat) : 0 < t.leafCount := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | unary _ _ ih => exact ih
  | binary _ _ _ ihl _ => exact Nat.add_pos_left ihl _

/-- The number of leaves exceeds the number of operators by at most `1`. -/
theorem leafCount_le_opCount_add_one (t : SymbolicTree OpU OpB Feat) :
    t.leafCount ≤ t.opCount + 1 := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | unary _ _ ih => simp only [leafCount_unary, opCount_unary]; omega
  | binary _ _ _ ihl ihr => simp only [leafCount_binary, opCount_binary]; omega

/-- Total node count equals operator count plus leaf count. -/
theorem nodeCount_eq_opCount_add_leafCount (t : SymbolicTree OpU OpB Feat) :
    t.nodeCount = t.opCount + t.leafCount := by
  induction t with
  | leaf _ => rfl
  | unary _ _ ih => simp only [nodeCount_unary, opCount_unary, leafCount_unary, ih]; omega
  | binary _ _ _ ihl ihr =>
    simp only [nodeCount_binary, opCount_binary, leafCount_binary, ihl, ihr]; omega

/-- Total node count is bounded by `2 * opCount + 1`. -/
theorem nodeCount_le_two_mul_opCount_add_one (t : SymbolicTree OpU OpB Feat) :
    t.nodeCount ≤ 2 * t.opCount + 1 := by
  rw [nodeCount_eq_opCount_add_leafCount]
  have h := t.leafCount_le_opCount_add_one
  omega

/-- The depth of a symbolic tree never exceeds its operator count. -/
theorem depth_le_opCount (t : SymbolicTree OpU OpB Feat) : t.depth ≤ t.opCount := by
  induction t with
  | leaf _ => exact Nat.le_refl 0
  | unary _ _ ih => simp only [depth_unary, opCount_unary]; omega
  | binary _ _ _ ihl ihr => simp only [depth_binary, opCount_binary]; omega

/-- No operator nodes occur strictly below the depth of a symbolic tree. -/
theorem opCountAtDepth_eq_zero_of_depth_lt (t : SymbolicTree OpU OpB Feat) {m : ℕ}
    (hm : t.depth < m) : t.opCountAtDepth m = 0 := by
  induction t generalizing m with
  | leaf _ => rfl
  | unary _ _ ih =>
    cases m with
    | zero => omega
    | succ k =>
      simp only [opCountAtDepth_unary_succ]
      exact ih (by simp only [depth_unary] at hm; omega)
  | binary _ l r ihl ihr =>
    cases m with
    | zero => omega
    | succ k =>
      simp only [depth_binary] at hm
      simp only [opCountAtDepth_binary_succ]
      rw [ihl (by omega), ihr (by omega)]

/-- No leaf nodes occur strictly below the depth of a symbolic tree. -/
theorem leafCountAtDepth_eq_zero_of_depth_lt (t : SymbolicTree OpU OpB Feat) {m : ℕ}
    (hm : t.depth < m) : t.leafCountAtDepth m = 0 := by
  induction t generalizing m with
  | leaf _ =>
    cases m with
    | zero => omega
    | succ _ => rfl
  | unary _ _ ih =>
    cases m with
    | zero => omega
    | succ k =>
      simp only [leafCountAtDepth_unary_succ]
      exact ih (by simp only [depth_unary] at hm; omega)
  | binary _ l r ihl ihr =>
    cases m with
    | zero => omega
    | succ k =>
      simp only [depth_binary] at hm
      simp only [leafCountAtDepth_binary_succ]
      rw [ihl (by omega), ihr (by omega)]

private lemma sum_opCountAtDepth_eq_of_depth_le (t : SymbolicTree OpU OpB Feat) :
    ∀ {N : ℕ}, t.depth ≤ N → ∑ m ∈ Finset.range (N + 1), t.opCountAtDepth m = t.opCount := by
  induction t with
  | leaf _ => intro N _; simp only [opCountAtDepth_leaf, Finset.sum_const_zero, opCount_leaf]
  | unary _ _ ih =>
    intro N hN
    cases N with
    | zero => simp only [depth_unary] at hN; omega
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [opCountAtDepth_unary_succ, opCountAtDepth_unary_zero, opCount_unary]
      rw [ih (by simp only [depth_unary] at hN; omega)]
  | binary _ _ _ ihl ihr =>
    intro N hN
    cases N with
    | zero => simp only [depth_binary] at hN; omega
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [opCountAtDepth_binary_succ, opCountAtDepth_binary_zero, opCount_binary,
        Finset.sum_add_distrib]
      rw [ihl (by simp only [depth_binary] at hN; omega),
        ihr (by simp only [depth_binary] at hN; omega)]

/-- Summing depth-stratified operator counts from `0` to `t.depth` recovers `t.opCount`. -/
theorem sum_opCountAtDepth_eq_opCount (t : SymbolicTree OpU OpB Feat) :
    ∑ m ∈ Finset.range (t.depth + 1), t.opCountAtDepth m = t.opCount :=
  sum_opCountAtDepth_eq_of_depth_le t le_rfl

private lemma sum_leafCountAtDepth_eq_of_depth_le (t : SymbolicTree OpU OpB Feat) :
    ∀ {N : ℕ}, t.depth ≤ N → ∑ m ∈ Finset.range (N + 1), t.leafCountAtDepth m = t.leafCount := by
  induction t with
  | leaf _ =>
    intro N _
    rw [Finset.sum_range_succ']
    simp only [leafCountAtDepth_leaf_succ, Finset.sum_const_zero, leafCountAtDepth_leaf_zero,
      zero_add, leafCount_leaf]
  | unary _ _ ih =>
    intro N hN
    cases N with
    | zero => simp only [depth_unary] at hN; omega
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [leafCountAtDepth_unary_succ, leafCountAtDepth_unary_zero, leafCount_unary,
        add_zero]
      exact ih (by simp only [depth_unary] at hN; omega)
  | binary _ _ _ ihl ihr =>
    intro N hN
    cases N with
    | zero => simp only [depth_binary] at hN; omega
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [leafCountAtDepth_binary_succ, leafCountAtDepth_binary_zero, leafCount_binary,
        add_zero, Finset.sum_add_distrib]
      rw [ihl (by simp only [depth_binary] at hN; omega),
        ihr (by simp only [depth_binary] at hN; omega)]

/-- Summing depth-stratified leaf counts from `0` to `t.depth` recovers `t.leafCount`. -/
theorem sum_leafCountAtDepth_eq_leafCount (t : SymbolicTree OpU OpB Feat) :
    ∑ m ∈ Finset.range (t.depth + 1), t.leafCountAtDepth m = t.leafCount :=
  sum_leafCountAtDepth_eq_of_depth_le t le_rfl

/-- The length of the preorder operator list equals `t.opCount`. -/
theorem opList_length (t : SymbolicTree OpU OpB Feat) : t.opList.length = t.opCount := by
  induction t with
  | leaf _ => rfl
  | unary _ _ ih => simp only [opList_unary, List.length_cons, opCount_unary, ih]
  | binary _ _ _ ihl ihr =>
    simp only [opList_binary, List.length_cons, List.length_append, opCount_binary, ihl, ihr]

/-- The length of the preorder feature list equals `t.leafCount`. -/
theorem featList_length (t : SymbolicTree OpU OpB Feat) : t.featList.length = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | unary _ _ ih => simp only [featList_unary, leafCount_unary, ih]
  | binary _ _ _ ihl ihr =>
    simp only [featList_binary, List.length_append, leafCount_binary, ihl, ihr]

/-- The length of the preorder shape code equals `t.nodeCount`. -/
theorem preorderCode_length (t : SymbolicTree OpU OpB Feat) :
    t.preorderCode.length = t.nodeCount := by
  induction t with
  | leaf _ => rfl
  | unary _ _ ih => simp only [preorderCode_unary, List.length_cons, nodeCount_unary, ih]
  | binary _ _ _ ihl ihr =>
    simp only [preorderCode_binary, List.length_cons, List.length_append, nodeCount_binary,
      ihl, ihr]

private lemma sum_list_count_eq_length {α : Type*} [Fintype α] [BEq α] [LawfulBEq α]
    (l : List α) : ∑ a : α, l.count a = l.length := by
  classical
  induction l with
  | nil => simp only [List.count_nil, Finset.sum_const_zero, List.length_nil]
  | cons x xs ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq, Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Summing operator frequencies over all unary and binary operators yields `t.opCount`. -/
theorem sum_opFreq_eq_opCount [Fintype OpU] [Fintype OpB] (t : SymbolicTree OpU OpB Feat) :
    ∑ o : OpU ⊕ OpB, t.opFreq o = t.opCount := by
  classical
  simp only [opFreq_def]
  exact (sum_list_count_eq_length t.opList).trans t.opList_length

/-- Summing leaf feature frequencies over all features yields `t.leafCount`. -/
theorem sum_featFreq_eq_leafCount [Fintype Feat] (t : SymbolicTree OpU OpB Feat) :
    ∑ h : Feat, t.featFreq h = t.leafCount := by
  classical
  simp only [featFreq_def]
  exact (sum_list_count_eq_length t.featList).trans t.featList_length

private lemma encode_append_inj (t₁ : SymbolicTree OpU OpB Feat) :
    ∀ (t₂ : SymbolicTree OpU OpB Feat) (c₁ c₂ : List (Fin 3))
      (o₁ o₂ : List (OpU ⊕ OpB)) (f₁ f₂ : List Feat),
      t₁.preorderCode ++ c₁ = t₂.preorderCode ++ c₂ →
      t₁.opList ++ o₁ = t₂.opList ++ o₂ →
      t₁.featList ++ f₁ = t₂.featList ++ f₂ →
      t₁ = t₂ ∧ c₁ = c₂ ∧ o₁ = o₂ ∧ f₁ = f₂ := by
  induction t₁ with
  | leaf h₁ =>
    rintro (_ | ⟨_, _⟩ | ⟨_, _, _⟩) c₁ c₂ o₁ o₂ f₁ f₂ hc ho hf
    · simp only [preorderCode_leaf, List.singleton_append, List.cons.injEq, true_and,
        opList_leaf, List.nil_append, featList_leaf] at hc ho hf
      exact ⟨congrArg leaf hf.1, hc, ho, hf.2⟩
    all_goals simp at hc
  | unary op₁ c₁' ih =>
    rintro (_ | ⟨op₂, c₂'⟩ | ⟨_, _, _⟩) c₁ c₂ o₁ o₂ f₁ f₂ hc ho hf
    · simp at hc
    · simp only [preorderCode_unary, List.cons_append, List.cons.injEq, true_and,
        opList_unary, Sum.inl.injEq, featList_unary] at hc ho hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih c₂' c₁ c₂ o₁ o₂ f₁ f₂ hc ho.2 hf
      exact ⟨congrArg (fun op ↦ unary op c₁') ho.1, rfl, rfl, rfl⟩
    · simp at hc
  | binary op₁ l₁ r₁ ihl ihr =>
    rintro (_ | ⟨_, _⟩ | ⟨op₂, l₂, r₂⟩) c₁ c₂ o₁ o₂ f₁ f₂ hc ho hf
    · simp at hc
    · simp at hc
    · simp only [preorderCode_binary, List.cons_append, List.cons.injEq, true_and,
        opList_binary, Sum.inr.injEq, featList_binary] at hc ho hf
      rw [List.append_assoc, List.append_assoc] at hc hf
      have ho' : l₁.opList ++ (r₁.opList ++ o₁) = l₂.opList ++ (r₂.opList ++ o₂) := by
        simpa only [List.append_assoc] using ho.2
      obtain ⟨rfl, hc', ho'', hf'⟩ :=
        ihl l₂ (r₁.preorderCode ++ c₁) (r₂.preorderCode ++ c₂)
          (r₁.opList ++ o₁) (r₂.opList ++ o₂) (r₁.featList ++ f₁) (r₂.featList ++ f₂)
          hc ho' hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ihr r₂ c₁ c₂ o₁ o₂ f₁ f₂ hc' ho'' hf'
      exact ⟨congrArg (fun op ↦ binary op l₁ r₁) ho.1, rfl, rfl, rfl⟩

/-- A symbolic expression tree is uniquely determined by its preorder shape code, operator list,
and leaf feature list. -/
theorem encode_injective :
    Function.Injective (fun t : SymbolicTree OpU OpB Feat ↦
      (t.preorderCode, t.opList, t.featList)) := by
  intro t₁ t₂ h
  simp only [Prod.mk.injEq] at h
  have hc : t₁.preorderCode ++ [] = t₂.preorderCode ++ [] := by
    simp only [List.append_nil, h.1]
  have ho : t₁.opList ++ [] = t₂.opList ++ [] := by
    simp only [List.append_nil, h.2.1]
  have hf : t₁.featList ++ [] = t₂.featList ++ [] := by
    simp only [List.append_nil, h.2.2]
  exact (encode_append_inj t₁ t₂ [] [] [] [] [] [] hc ho hf).1

/-- There are only finitely many symbolic trees of operator count at most `S` over finite
operator and feature alphabets. -/
theorem finite_opCount_le [Finite OpU] [Finite OpB] [Finite Feat] (S : ℕ) :
    {t : SymbolicTree OpU OpB Feat | t.opCount ≤ S}.Finite := by
  let B : Set (List (Fin 3) × List (OpU ⊕ OpB) × List Feat) :=
    {c : List (Fin 3) | c.length ≤ 2 * S + 1} ×ˢ
      ({o : List (OpU ⊕ OpB) | o.length ≤ S} ×ˢ {f : List Feat | f.length ≤ S + 1})
  have hB : B.Finite :=
    (List.finite_length_le (Fin 3) (2 * S + 1)).prod
      ((List.finite_length_le (OpU ⊕ OpB) S).prod (List.finite_length_le Feat (S + 1)))
  refine (hB.preimage encode_injective.injOn).subset fun t ht ↦ ⟨?_, ?_, ?_⟩
  · change t.preorderCode.length ≤ 2 * S + 1
    rw [preorderCode_length]
    have h1 := t.nodeCount_le_two_mul_opCount_add_one
    have h2 : t.opCount ≤ S := ht
    omega
  · change t.opList.length ≤ S
    rw [opList_length]
    exact ht
  · change t.featList.length ≤ S + 1
    rw [featList_length]
    have h1 := t.leafCount_le_opCount_add_one
    have h2 : t.opCount ≤ S := ht
    omega

end SymbolicTree

/-- Symbolic trees over countable operator and feature alphabets form a countable type. -/
instance instCountableSymbolicTree {OpU : Type u} {OpB : Type v} {Feat : Type w}
    [Countable OpU] [Countable OpB] [Countable Feat] :
    Countable (SymbolicTree OpU OpB Feat) :=
  SymbolicTree.encode_injective.countable

/-- An ordered symbolic forest of `K` symbolic expression trees. -/
abbrev SymbolicForest (OpU : Type u) (OpB : Type v) (Feat : Type w) (K : ℕ) :=
  Fin K → SymbolicTree OpU OpB Feat

section Forests

variable {OpU : Type u} {OpB : Type v} {Feat : Type w}

/-- The total number of internal operator nodes across all trees in a symbolic forest. -/
def forestOpCount {K : ℕ} (𝒯 : SymbolicForest OpU OpB Feat K) : ℕ :=
  ∑ j : Fin K, (𝒯 j).opCount

/-- Unfolding lemma for `forestOpCount`. -/
theorem forestOpCount_def {K : ℕ} (𝒯 : SymbolicForest OpU OpB Feat K) :
    forestOpCount 𝒯 = ∑ j : Fin K, (𝒯 j).opCount := by rfl

/-- The total number of leaf nodes across all trees in a symbolic forest. -/
def forestLeafCount {K : ℕ} (𝒯 : SymbolicForest OpU OpB Feat K) : ℕ :=
  ∑ j : Fin K, (𝒯 j).leafCount

/-- Unfolding lemma for `forestLeafCount`. -/
theorem forestLeafCount_def {K : ℕ} (𝒯 : SymbolicForest OpU OpB Feat K) :
    forestLeafCount 𝒯 = ∑ j : Fin K, (𝒯 j).leafCount := by rfl

/-- Total leaf count in a `K`-tree symbolic forest is at most `forestOpCount 𝒯 + K`. -/
theorem forestLeafCount_le_forestOpCount_add {K : ℕ} (𝒯 : SymbolicForest OpU OpB Feat K) :
    forestLeafCount 𝒯 ≤ forestOpCount 𝒯 + K := by
  calc
    forestLeafCount 𝒯
      = ∑ j : Fin K, (𝒯 j).leafCount := forestLeafCount_def 𝒯
    _ ≤ ∑ j : Fin K, ((𝒯 j).opCount + 1) :=
      Finset.sum_le_sum fun j _ ↦ (𝒯 j).leafCount_le_opCount_add_one
    _ = (∑ j : Fin K, (𝒯 j).opCount) + ∑ _j : Fin K, 1 := Finset.sum_add_distrib
    _ = forestOpCount 𝒯 + K := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        forestOpCount_def]

/-- There are only finitely many `K`-tree symbolic forests of total operator count at most `S`
over finite operator and feature alphabets. -/
theorem finite_forestOpCount_le [Finite OpU] [Finite OpB] [Finite Feat] (K S : ℕ) :
    {𝒯 : SymbolicForest OpU OpB Feat K | forestOpCount 𝒯 ≤ S}.Finite := by
  have hpi : (Set.univ.pi fun _ : Fin K ↦
      {t : SymbolicTree OpU OpB Feat | t.opCount ≤ S}).Finite :=
    Set.Finite.pi fun _ ↦ SymbolicTree.finite_opCount_le S
  refine hpi.subset fun 𝒯 h𝒯 j _ ↦ ?_
  have hle : (𝒯 j).opCount ≤ ∑ i : Fin K, (𝒯 i).opCount :=
    Finset.single_le_sum (f := fun i : Fin K ↦ (𝒯 i).opCount)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  exact hle.trans h𝒯

/-- Affine-linear evaluation of a `K`-tree symbolic forest with intercept `β 0` and tree
coefficients `β j.succ`. -/
def forestEval {R : Type*} [Semiring R] {K : ℕ}
    (evalU : OpU → R → R) (evalB : OpB → R → R → R)
    (β : Fin (K + 1) → R) (𝒯 : SymbolicForest OpU OpB Feat K) (x : Feat → R) : R :=
  β 0 + ∑ j : Fin K, (𝒯 j).eval evalU evalB x * β j.succ

/-- Unfolding lemma for `forestEval`. -/
theorem forestEval_def {R : Type*} [Semiring R] {K : ℕ}
    (evalU : OpU → R → R) (evalB : OpB → R → R → R)
    (β : Fin (K + 1) → R) (𝒯 : SymbolicForest OpU OpB Feat K) (x : Feat → R) :
    forestEval evalU evalB β 𝒯 x =
      β 0 + ∑ j : Fin K, (𝒯 j).eval evalU evalB x * β j.succ := by rfl

/-- The design matrix of a `K`-tree symbolic forest evaluated at sample feature vectors `X`,
with an intercept column of `1`s in column `0` and tree evaluations in columns `1, …, K`. -/
def symbolicDesignMatrix {R : Type*} [One R] {ι : Type*} {K : ℕ}
    (evalU : OpU → R → R) (evalB : OpB → R → R → R)
    (X : ι → Feat → R) (𝒯 : SymbolicForest OpU OpB Feat K) :
    Matrix ι (Fin (K + 1)) R :=
  Matrix.of fun i ↦ Fin.cases 1 (fun j ↦ (𝒯 j).eval evalU evalB (X i))

/-- Unfolding lemma for `symbolicDesignMatrix`. -/
theorem symbolicDesignMatrix_def {R : Type*} [One R] {ι : Type*} {K : ℕ}
    (evalU : OpU → R → R) (evalB : OpB → R → R → R)
    (X : ι → Feat → R) (𝒯 : SymbolicForest OpU OpB Feat K) :
    symbolicDesignMatrix evalU evalB X 𝒯 =
      Matrix.of fun i ↦ Fin.cases 1 (fun j ↦ (𝒯 j).eval evalU evalB (X i)) := by rfl

@[simp] theorem symbolicDesignMatrix_apply_zero {R : Type*} [One R] {ι : Type*} {K : ℕ}
    (evalU : OpU → R → R) (evalB : OpB → R → R → R)
    (X : ι → Feat → R) (𝒯 : SymbolicForest OpU OpB Feat K) (i : ι) :
    symbolicDesignMatrix evalU evalB X 𝒯 i 0 = 1 := by rfl

@[simp] theorem symbolicDesignMatrix_apply_succ {R : Type*} [One R] {ι : Type*} {K : ℕ}
    (evalU : OpU → R → R) (evalB : OpB → R → R → R)
    (X : ι → Feat → R) (𝒯 : SymbolicForest OpU OpB Feat K) (i : ι) (j : Fin K) :
    symbolicDesignMatrix evalU evalB X 𝒯 i j.succ = (𝒯 j).eval evalU evalB (X i) := by rfl

/-- Matrix-vector multiplication by the symbolic design matrix agrees pointwise with
`forestEval`. -/
theorem symbolicDesignMatrix_mulVec {R : Type*} [Semiring R] {ι : Type*} {K : ℕ}
    (evalU : OpU → R → R) (evalB : OpB → R → R → R)
    (X : ι → Feat → R) (𝒯 : SymbolicForest OpU OpB Feat K)
    (β : Fin (K + 1) → R) (i : ι) :
    (symbolicDesignMatrix evalU evalB X 𝒯).mulVec β i = forestEval evalU evalB β 𝒯 (X i) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, symbolicDesignMatrix_apply_zero,
    symbolicDesignMatrix_apply_succ, one_mul, forestEval_def]

end Forests

/-- A concrete non-degenerate symbolic tree over unary operators `{sin, exp}`, binary operators
`{+, *}`, and two input features, evaluating to `sin (x 0) + x 1 * x 1` with depth `2`,
`3` operators, and `3` leaves. -/
theorem exists_symbolicTree_eval_witness :
    ∃ t : SymbolicTree (Fin 2) (Fin 2) (Fin 2),
      t.depth = 2 ∧ t.opCount = 3 ∧ t.leafCount = 3 ∧
      ∀ x : Fin 2 → ℝ,
        t.eval (Fin.cases Real.sin (fun _ ↦ Real.exp))
          (Fin.cases (· + ·) (fun _ ↦ (· * ·))) x =
          Real.sin (x 0) + x 1 * x 1 := by
  exact ⟨.binary 0 (.unary 0 (.leaf 0)) (.binary 1 (.leaf 1) (.leaf 1)),
    rfl, rfl, rfl, fun _ ↦ rfl⟩

end Statistics
