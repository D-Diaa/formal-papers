module

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Data.Tree.Basic

import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Search Trees and the De Prisco–De Santis Cost Lower Bound

In-order traversals, strict binary search tree predicates
(`PaperLib.BinaryTree.IsBinarySearchTree`), internal node levels
(`PaperLib.BinaryTree.internalLevel?`, `PaperLib.BinaryTree.internalLevel`), external leaf depths
(`PaperLib.BinaryTree.leafDepths`, `PaperLib.BinaryTree.leafDepth`), expected search cost under
interleaved successful/unsuccessful search distributions (`PaperLib.BinaryTree.bstSuccessProb`,
`PaperLib.BinaryTree.bstFailProb`, `PaperLib.BinaryTree.bstCostWeights`,
`PaperLib.BinaryTree.bstCost`), injective binary tree paths (`PaperLib.BinaryTree.allPaths`,
`PaperLib.BinaryTree.treePath`), and the De Prisco–De Santis (1996) entropic lower bound
`PaperLib.BinaryTree.bstCost_lower_bound`.

## Main declarations

- `PaperLib.BinaryTree.inorder`, `PaperLib.BinaryTree.inorder_nil`,
  `PaperLib.BinaryTree.inorder_node`, `PaperLib.BinaryTree.length_inorder`,
  `PaperLib.BinaryTree.IsBinarySearchTree`, `PaperLib.BinaryTree.isBinarySearchTree_def`,
  `PaperLib.BinaryTree.isBinarySearchTree_iff`, `PaperLib.BinaryTree.IsBinarySearchTree.nodup`,
  `PaperLib.BinaryTree.isBinarySearchTree_of_inorder_finRange`.
- `PaperLib.BinaryTree.internalLevel?`, `PaperLib.BinaryTree.internalLevel`,
  `PaperLib.BinaryTree.leafDepths`, `PaperLib.BinaryTree.length_leafDepths`,
  `PaperLib.BinaryTree.leafDepth`.
- `PaperLib.BinaryTree.bstSuccessProb`, `PaperLib.BinaryTree.bstFailProb`,
  `PaperLib.BinaryTree.bstCostWeights`, `PaperLib.BinaryTree.bstCost`.
- `PaperLib.BinaryTree.allPaths`, `PaperLib.BinaryTree.treePath`,
  `PaperLib.BinaryTree.treePath_injective`, `PaperLib.BinaryTree.card_filter_length_treePath_le`,
  `PaperLib.BinaryTree.bstCost_lower_bound`, `PaperLib.BinaryTree.bstCost_lower_bound_strict`.
- Non-vacuity benchmarks on `Fin 0`, `Fin 1`, and `Fin 3`:
  `PaperLib.BinaryTree.bstCost_nil`, `PaperLib.BinaryTree.bstCost_lower_bound_fin_zero`,
  `PaperLib.BinaryTree.bstCost_lower_bound_eq_fin_one_pure`,
  `PaperLib.BinaryTree.exists_nontrivial_bst_fin_three`,
  `PaperLib.BinaryTree.not_isBinarySearchTree_fin_three_example`.

## References

- R. De Prisco and A. De Santis, *New lower bounds on the cost of binary search trees*,
  Theoretical Computer Science 156 (1996), 315–325.
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.BinaryTree

open _root_.BinaryTree

/-! ### In-order traversal and binary search trees -/

section InorderAndBST

variable {α : Type*}

/-- In-order traversal of a binary tree: left subtree, root key, then right subtree. -/
@[expose]
def inorder : BinaryTree α → List α
  | nil => []
  | node a l r => inorder l ++ [a] ++ inorder r

/-- Definitional evaluation of `BinaryTree.inorder` on `nil`. -/
@[simp, grind =]
lemma inorder_nil : inorder (nil : BinaryTree α) = [] := rfl

/-- Definitional evaluation of `BinaryTree.inorder` on `node`. -/
@[simp, grind =]
lemma inorder_node (a : α) (l r : BinaryTree α) :
    inorder (node a l r) = inorder l ++ [a] ++ inorder r := rfl

/-- The length of `t.inorder` equals the number of internal nodes `t.numNodes`. -/
@[simp, grind =]
lemma length_inorder (t : BinaryTree α) : (inorder t).length = t.numNodes := by
  induction t with
  | nil => simp
  | node a l r ihl ihr => simp [ihl, ihr, Nat.add_assoc]

/-- A binary tree `t` over a preorder `α` is a binary search tree when its in-order traversal
is strictly increasing (`t.inorder.Pairwise (· < ·)`). -/
def IsBinarySearchTree {α : Type*} [Preorder α] (t : BinaryTree α) : Prop :=
  (inorder t).Pairwise (· < ·)

/-- Definitional unfolding of `BinaryTree.IsBinarySearchTree`. -/
lemma isBinarySearchTree_def {α : Type*} [Preorder α] (t : BinaryTree α) :
    IsBinarySearchTree t = (inorder t).Pairwise (· < ·) := by rfl

/-- Equivalence characterization of `BinaryTree.IsBinarySearchTree`. -/
@[simp, grind =]
lemma isBinarySearchTree_iff {α : Type*} [Preorder α] {t : BinaryTree α} :
    IsBinarySearchTree t ↔ (inorder t).Pairwise (· < ·) := by exact Iff.rfl

/-- Every binary search tree has duplicate-free in-order traversal. -/
lemma IsBinarySearchTree.nodup {α : Type*} [Preorder α] {t : BinaryTree α}
    (ht : IsBinarySearchTree t) : (inorder t).Nodup :=
  (isBinarySearchTree_iff.mp ht).nodup

/-- Node characterization of `BinaryTree.IsBinarySearchTree`. -/
lemma isBinarySearchTree_node_iff {α : Type*} [Preorder α] {a : α} {l r : BinaryTree α} :
    IsBinarySearchTree (node a l r) ↔
      IsBinarySearchTree l ∧ IsBinarySearchTree r ∧
        (∀ x ∈ inorder l, x < a) ∧ ∀ y ∈ inorder r, a < y := by
  simp only [isBinarySearchTree_iff, inorder_node, List.pairwise_append,
    List.pairwise_singleton, List.mem_append, List.mem_singleton, forall_eq, true_and]
  constructor
  · rintro ⟨⟨hl, ha⟩, hr, hlr⟩
    exact ⟨hl, hr, ha, fun y hy ↦ hlr a (.inr rfl) y hy⟩
  · rintro ⟨hl, hr, ha, hb⟩
    refine ⟨⟨hl, ha⟩, hr, ?_⟩
    rintro x (hx | rfl) y hy
    · exact (ha x hx).trans (hb y hy)
    · exact hb y hy

/-- Any binary tree on `Fin n` whose in-order traversal is `List.finRange n` is a binary search
tree. -/
theorem isBinarySearchTree_of_inorder_finRange {n : ℕ} {t : BinaryTree (Fin n)}
    (ht : inorder t = List.finRange n) : IsBinarySearchTree t := by
  rw [isBinarySearchTree_iff, ht, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [List.getElem_finRange] using hij

end InorderAndBST

/-! ### Internal levels and external leaf depths -/

section LevelsAndDepths

variable {α : Type*}

/-- Level (`some 1` at the root, adding `1` per edge downward, or `none` if absent) of an
internal key `x` in a binary tree `t`. -/
@[expose]
def internalLevel? [DecidableEq α] : BinaryTree α → α → Option ℕ
  | nil, _ => none
  | node a l r, x =>
    if x = a then some 1
    else match internalLevel? l x with
      | some d => some (d + 1)
      | none => (internalLevel? r x).map (· + 1)

/-- At `nil`, `internalLevel?` returns `none`. -/
@[simp, grind =]
lemma internalLevel?_nil [DecidableEq α] (x : α) :
    internalLevel? (nil : BinaryTree α) x = none := rfl

/-- At the root key `a`, `internalLevel?` returns `some 1`. -/
@[simp]
lemma internalLevel?_node_self [DecidableEq α] (a : α) (l r : BinaryTree α) :
    internalLevel? (node a l r) a = some 1 := by
  simp [internalLevel?]

/-- `internalLevel?` is `some _` if and only if the key belongs to `t.inorder`. -/
lemma internalLevel?_isSome_iff [DecidableEq α] (t : BinaryTree α) (x : α) :
    (internalLevel? t x).isSome ↔ x ∈ inorder t := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    simp only [internalLevel?, inorder_node, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte]
      cases hl : internalLevel? l x with
      | some d =>
        have hxl : x ∈ inorder l := ihl.mp (by simp [hl])
        simp [hxl]
      | none =>
        have hxl : x ∉ inorder l := fun h ↦ by simpa [hl] using ihl.mpr h
        simpa [hxl] using ihr

/-- `internalLevel?` returns `none` if and only if the key is absent from `t.inorder`. -/
lemma internalLevel?_eq_none_iff [DecidableEq α] (t : BinaryTree α) (x : α) :
    internalLevel? t x = none ↔ x ∉ inorder t := by
  rw [← Option.not_isSome_iff_eq_none, internalLevel?_isSome_iff]

/-- In a node `node a l r` with duplicate-free in-order traversal, a key in `l.inorder`
has level one more than its level in `l`. -/
lemma internalLevel?_node_of_mem_left [DecidableEq α] {a x : α} {l r : BinaryTree α}
    (hnodup : (inorder (node a l r)).Nodup) (hx : x ∈ inorder l) :
    internalLevel? (node a l r) x = (internalLevel? l x).map (· + 1) := by
  rw [inorder_node, List.nodup_append, List.nodup_append] at hnodup
  have hxa : x ≠ a := fun h ↦ hnodup.1.2.2 x hx a (by simp) h
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((internalLevel?_isSome_iff l x).mpr hx)
  simp [internalLevel?, hxa, hd]

/-- In a node `node a l r` with duplicate-free in-order traversal, a key in `r.inorder`
has level one more than its level in `r`. -/
lemma internalLevel?_node_of_mem_right [DecidableEq α] {a x : α} {l r : BinaryTree α}
    (hnodup : (inorder (node a l r)).Nodup) (hx : x ∈ inorder r) :
    internalLevel? (node a l r) x = (internalLevel? r x).map (· + 1) := by
  rw [inorder_node, List.nodup_append, List.nodup_append] at hnodup
  have hxa : x ≠ a := fun h ↦ hnodup.2.2 a (by simp) x hx h.symm
  have hxl : x ∉ inorder l := fun h ↦ hnodup.2.2 x (List.mem_append_left _ h) x hx rfl
  have hln : internalLevel? l x = none := (internalLevel?_eq_none_iff l x).mpr hxl
  simp [internalLevel?, hxa, hln]

/-- Totalized internal node level (`1` at the root, `0` if absent). -/
@[expose]
def internalLevel [DecidableEq α] (t : BinaryTree α) (x : α) : ℕ :=
  (internalLevel? t x).getD 0

/-- Definitional unfolding of `BinaryTree.internalLevel`. -/
lemma internalLevel_def [DecidableEq α] (t : BinaryTree α) (x : α) :
    internalLevel t x = (internalLevel? t x).getD 0 := rfl

/-- On `nil`, `internalLevel` returns `0`. -/
@[simp, grind =]
lemma internalLevel_nil [DecidableEq α] (x : α) :
    internalLevel (nil : BinaryTree α) x = 0 := rfl

/-- At the root key `a`, `internalLevel` returns `1`. -/
@[simp]
lemma internalLevel_node_self [DecidableEq α] (a : α) (l r : BinaryTree α) :
    internalLevel (node a l r) a = 1 := by
  simp [internalLevel_def]

/-- Left-to-right list of external leaf depths (`0` at `nil`, adding `1` per edge downward). -/
@[expose]
def leafDepths : BinaryTree α → List ℕ
  | nil => [0]
  | node _ l r => (leafDepths l).map (· + 1) ++ (leafDepths r).map (· + 1)

/-- Definitional evaluation of `BinaryTree.leafDepths` on `nil`. -/
@[simp, grind =]
lemma leafDepths_nil : leafDepths (nil : BinaryTree α) = [0] := rfl

/-- Definitional evaluation of `BinaryTree.leafDepths` on `node`. -/
@[simp, grind =]
lemma leafDepths_node (a : α) (l r : BinaryTree α) :
    leafDepths (node a l r) = (leafDepths l).map (· + 1) ++ (leafDepths r).map (· + 1) := rfl

/-- The number of entries in `t.leafDepths` equals `t.numLeaves`. -/
@[simp, grind =]
lemma length_leafDepths (t : BinaryTree α) : (leafDepths t).length = t.numLeaves := by
  induction t with
  | nil => simp
  | node _ l r ihl ihr => simp [ihl, ihr]

/-- Depth of the `j`-th external leaf (`j : Fin (n + 1)`) in a binary tree
`t : BinaryTree (Fin n)`. -/
@[expose]
def leafDepth {n : ℕ} (t : BinaryTree (Fin n)) (j : Fin (n + 1)) : ℕ :=
  (leafDepths t).getD j.1 0

/-- Definitional unfolding of `BinaryTree.leafDepth`. -/
lemma leafDepth_def {n : ℕ} (t : BinaryTree (Fin n)) (j : Fin (n + 1)) :
    leafDepth t j = (leafDepths t).getD j.1 0 := rfl

/-- On `nil : BinaryTree (Fin 0)`, `leafDepth` equals `0`. -/
@[simp]
lemma leafDepth_nil (j : Fin 1) : leafDepth (nil : BinaryTree (Fin 0)) j = 0 := by
  fin_cases j; rfl

end LevelsAndDepths

/-! ### Search probabilities and expected BST cost -/

section SearchCost

/-- Successful search probability $q_i = \sigma(2i + 1)$ for internal key `i : Fin n`. -/
def bstSuccessProb {n : ℕ} (σ : PMF (Fin (2 * n + 1))) (i : Fin n) : ℝ :=
  (σ ⟨2 * i.1 + 1, by omega⟩).toReal

/-- Definitional unfolding of `BinaryTree.bstSuccessProb`. -/
lemma bstSuccessProb_def {n : ℕ} (σ : PMF (Fin (2 * n + 1))) (i : Fin n) :
    bstSuccessProb σ i = (σ ⟨2 * i.1 + 1, by omega⟩).toReal := by rfl

/-- Every successful search probability is nonnegative. -/
lemma bstSuccessProb_nonneg {n : ℕ} (σ : PMF (Fin (2 * n + 1))) (i : Fin n) :
    0 ≤ bstSuccessProb σ i :=
  ENNReal.toReal_nonneg

/-- Unsuccessful search probability $p_j = \sigma(2j)$ for external leaf `j : Fin (n + 1)`. -/
def bstFailProb {n : ℕ} (σ : PMF (Fin (2 * n + 1))) (j : Fin (n + 1)) : ℝ :=
  (σ ⟨2 * j.1, by omega⟩).toReal

/-- Definitional unfolding of `BinaryTree.bstFailProb`. -/
lemma bstFailProb_def {n : ℕ} (σ : PMF (Fin (2 * n + 1))) (j : Fin (n + 1)) :
    bstFailProb σ j = (σ ⟨2 * j.1, by omega⟩).toReal := by rfl

/-- Every unsuccessful search probability is nonnegative. -/
lemma bstFailProb_nonneg {n : ℕ} (σ : PMF (Fin (2 * n + 1))) (j : Fin (n + 1)) :
    0 ≤ bstFailProb σ j :=
  ENNReal.toReal_nonneg

/-- Weighted search cost of `t : BinaryTree (Fin n)` with internal weights `q` and leaf weights
`p`. -/
def bstCostWeights {n : ℕ} (t : BinaryTree (Fin n)) (q : Fin n → ℝ) (p : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i : Fin n, q i * (internalLevel t i : ℝ)) + ∑ j : Fin (n + 1), p j * (leafDepth t j : ℝ)

/-- Definitional unfolding of `BinaryTree.bstCostWeights`. -/
lemma bstCostWeights_def {n : ℕ} (t : BinaryTree (Fin n)) (q : Fin n → ℝ)
    (p : Fin (n + 1) → ℝ) :
    bstCostWeights t q p =
      (∑ i : Fin n, q i * (internalLevel t i : ℝ)) +
        ∑ j : Fin (n + 1), p j * (leafDepth t j : ℝ) := by rfl

/-- The weighted search cost of the empty tree `nil : BinaryTree (Fin 0)` vanishes. -/
@[simp]
lemma bstCostWeights_nil (q : Fin 0 → ℝ) (p : Fin 1 → ℝ) :
    bstCostWeights (nil : BinaryTree (Fin 0)) q p = 0 := by
  simp [bstCostWeights_def]

/-- Expected search cost of `t : BinaryTree (Fin n)` under the interleaved probability
distribution `σ : PMF (Fin (2 * n + 1))`. -/
def bstCost {n : ℕ} (t : BinaryTree (Fin n)) (σ : PMF (Fin (2 * n + 1))) : ℝ :=
  bstCostWeights t (bstSuccessProb σ) (bstFailProb σ)

/-- Definitional unfolding of `BinaryTree.bstCost` via `bstCostWeights`. -/
lemma bstCost_def {n : ℕ} (t : BinaryTree (Fin n)) (σ : PMF (Fin (2 * n + 1))) :
    bstCost t σ = bstCostWeights t (bstSuccessProb σ) (bstFailProb σ) := by rfl

/-- Expanded sum formula for `BinaryTree.bstCost`. -/
lemma bstCost_eq_sum {n : ℕ} (t : BinaryTree (Fin n)) (σ : PMF (Fin (2 * n + 1))) :
    bstCost t σ =
      (∑ i : Fin n, bstSuccessProb σ i * (internalLevel t i : ℝ)) +
        ∑ j : Fin (n + 1), bstFailProb σ j * (leafDepth t j : ℝ) := by rfl

/-- The expected search cost of `nil : BinaryTree (Fin 0)` equals `0`. -/
@[simp]
lemma bstCost_nil (σ : PMF (Fin 1)) : bstCost (nil : BinaryTree (Fin 0)) σ = 0 := by
  simp [bstCost_def]

private def bstIndexEquiv (n : ℕ) : Fin (n + 1) ⊕ Fin n ≃ Fin (2 * n + 1) where
  toFun := Sum.elim (fun j ↦ ⟨2 * j.1, by omega⟩) (fun i ↦ ⟨2 * i.1 + 1, by omega⟩)
  invFun k :=
    if hk : k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩
    else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv x := by
    rcases x with j | i
    · simp only [Sum.elim_inl, Nat.mul_mod_right, ↓reduceDIte, Sum.inl.injEq]
      ext; dsimp; omega
    · simp only [Sum.elim_inr, Nat.mul_add_mod_self_left, Nat.mod_succ, one_ne_zero,
        ↓reduceDIte, Sum.inr.injEq]
      ext; dsimp; omega
  right_inv k := by
    by_cases hk : k.1 % 2 = 0
    · simp only [hk, ↓reduceDIte, Sum.elim_inl]
      ext; dsimp; omega
    · simp only [hk, ↓reduceDIte, Sum.elim_inr]
      ext; dsimp; omega

private lemma sum_fin_two_mul_add_one {n : ℕ} (f : Fin (2 * n + 1) → ℝ) :
    ∑ k : Fin (2 * n + 1), f k =
      (∑ j : Fin (n + 1), f ⟨2 * j.1, by omega⟩) +
        ∑ i : Fin n, f ⟨2 * i.1 + 1, by omega⟩ := by
  rw [← (bstIndexEquiv n).sum_comp, Fintype.sum_sum_type]
  rfl

/-- Total successful plus unsuccessful probability mass equals `1`. -/
lemma sum_bstSuccessProb_add_sum_bstFailProb {n : ℕ} (σ : PMF (Fin (2 * n + 1))) :
    (∑ i : Fin n, bstSuccessProb σ i) + ∑ j : Fin (n + 1), bstFailProb σ j = 1 := by
  have h1 : ∑ k : Fin (2 * n + 1), (σ k).toReal = 1 := σ.sum_toReal_eq_one
  rw [sum_fin_two_mul_add_one] at h1
  simp only [bstSuccessProb_def, bstFailProb_def]
  linarith

end SearchCost

/-! ### Binary tree paths and De Prisco–De Santis (1996) lower bound -/

section LowerBound

variable {α : Type*}

/-- Left-to-right list of root-to-node binary paths (`false` for left, `true` for right) for
all `2 * t.numNodes + 1` interleaved external leaves and internal nodes of `t`. -/
@[expose]
def allPaths : BinaryTree α → List (List Bool)
  | nil => [[]]
  | node _ l r => (allPaths l).map (false :: ·) ++ [[]] ++ (allPaths r).map (true :: ·)

/-- Definitional evaluation of `BinaryTree.allPaths` on `nil`. -/
@[simp, grind =]
lemma allPaths_nil : allPaths (nil : BinaryTree α) = [[]] := rfl

/-- Definitional evaluation of `BinaryTree.allPaths` on `node`. -/
@[simp, grind =]
lemma allPaths_node (a : α) (l r : BinaryTree α) :
    allPaths (node a l r) =
      (allPaths l).map (false :: ·) ++ [[]] ++ (allPaths r).map (true :: ·) := rfl

/-- The length of `t.allPaths` is `2 * t.numNodes + 1`. -/
@[simp, grind =]
lemma length_allPaths (t : BinaryTree α) : (allPaths t).length = 2 * t.numNodes + 1 := by
  induction t with
  | nil => simp
  | node _ l r ihl ihr => simp [ihl, ihr]; omega

/-- All root-to-node binary paths in `t.allPaths` are pairwise distinct. -/
lemma nodup_allPaths (t : BinaryTree α) : (allPaths t).Nodup := by
  induction t with
  | nil => simp
  | node _ l r ihl ihr =>
    rw [allPaths_node, List.nodup_append, List.nodup_append]
    refine ⟨⟨ihl.map fun _ _ h ↦ (List.cons.inj h).2, by simp, ?_⟩,
      ihr.map fun _ _ h ↦ (List.cons.inj h).2, ?_⟩
    · intro w hw u hu heq
      rw [List.mem_map] at hw
      simp only [List.mem_singleton] at hu
      rcases hw with ⟨_, _, rfl⟩
      subst hu
      simp at heq
    · intro w hw u hu heq
      rw [List.mem_map] at hu
      rcases hu with ⟨_, _, rfl⟩
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hw
      rcases hw with ⟨_, _, rfl⟩ | rfl <;> simp at heq

private lemma getD_eq_getElem {β : Type*} (l : List β) {i : ℕ} (hi : i < l.length) (d : β) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma length_allPaths_even (t : BinaryTree α) :
    ∀ j : ℕ, j < t.numLeaves →
      ((allPaths t).getD (2 * j) []).length = (leafDepths t).getD j 0 := by
  induction t with
  | nil =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0; simp
  | node a l r ihl ihr =>
    intro j hj
    simp only [numLeaves] at hj
    have hLlen : (leafDepths l).length = l.numLeaves := length_leafDepths l
    have hRlen : (leafDepths r).length = r.numLeaves := length_leafDepths r
    have hLplen : (allPaths l).length = 2 * l.numNodes + 1 := length_allPaths l
    have hRplen : (allPaths r).length = 2 * r.numNodes + 1 := length_allPaths r
    have hLrel : l.numLeaves = l.numNodes + 1 := l.numLeaves_eq_numNodes_succ
    have hRrel : r.numLeaves = r.numNodes + 1 := r.numLeaves_eq_numNodes_succ
    have hj_lt : j < (leafDepths (node a l r)).length := by
      rw [length_leafDepths, numLeaves]; exact hj
    have h2j_lt : 2 * j < (allPaths (node a l r)).length := by
      rw [length_allPaths, numNodes]; omega
    rw [getD_eq_getElem _ h2j_lt, getD_eq_getElem _ hj_lt]
    simp only [allPaths_node, leafDepths_node]
    by_cases hjl : j < l.numLeaves
    · have h2j_left : 2 * j < ((allPaths l).map (false :: ·) ++ [[]]).length := by
        simp [hLplen]; omega
      have h2j_left2 : 2 * j < ((allPaths l).map (false :: ·)).length := by
        simp [hLplen]; omega
      rw [List.getElem_append_left h2j_left, List.getElem_append_left h2j_left2,
        List.getElem_map, List.getElem_append_left (by simp [hLlen, hjl]), List.getElem_map]
      have ih := ihl j hjl
      rw [getD_eq_getElem _ (by omega), getD_eq_getElem _ (by omega)] at ih
      simp [ih]
    · have hjr_ge : l.numLeaves ≤ j := Nat.le_of_not_lt hjl
      let j' := j - l.numLeaves
      have hjr : j' < r.numLeaves := by omega
      have h2j_ge : ((allPaths l).map (false :: ·) ++ [[]]).length ≤ 2 * j := by
        simp [hLplen]; omega
      have hsub : 2 * j - ((allPaths l).map (false :: ·) ++ [[]]).length = 2 * j' := by
        simp [hLplen, j']; omega
      have hdj_ge : ((leafDepths l).map (· + 1)).length ≤ j := by simp [hLlen, hjr_ge]
      rw [List.getElem_append_right h2j_ge]
      simp only [hsub, List.getElem_map]
      rw [List.getElem_append_right hdj_ge, List.getElem_map]
      have hsub_d : j - ((leafDepths l).map (· + 1)).length = j' := by simp [hLlen, j']
      simp only [hsub_d]
      have ih := ihr j' hjr
      rw [getD_eq_getElem _ (by omega), getD_eq_getElem _ (by omega)] at ih
      simp [ih]

private lemma internalLevel?_inorder_getElem [DecidableEq α] (t : BinaryTree α)
    (ht : (inorder t).Nodup) :
    ∀ (i : ℕ) (hi : i < t.numNodes),
      internalLevel? t ((inorder t)[i]'(by rw [length_inorder]; exact hi)) =
        some (((allPaths t).getD (2 * i + 1) []).length + 1) := by
  induction t with
  | nil => intro i hi; simp at hi
  | node a l r ihl ihr =>
    intro i hi
    have hnodup_l : (inorder l).Nodup := by
      rw [inorder_node, List.nodup_append, List.nodup_append] at ht
      exact ht.1.1
    have hnodup_r : (inorder r).Nodup := by
      rw [inorder_node, List.nodup_append, List.nodup_append] at ht
      exact ht.2.1
    have hLp : (allPaths l).length = 2 * l.numNodes + 1 := length_allPaths l
    have hRp : (allPaths r).length = 2 * r.numNodes + 1 := length_allPaths r
    have hLi : (inorder l).length = l.numNodes := length_inorder l
    have hRi : (inorder r).length = r.numNodes := length_inorder r
    have hi_nodes : i < l.numNodes + r.numNodes + 1 := hi
    have h2i_lt : 2 * i + 1 <
        ((allPaths l).map (false :: ·) ++ [[]] ++ (allPaths r).map (true :: ·)).length := by
      simp [hLp, hRp]; omega
    rcases lt_trichotomy i l.numNodes with hil | rfl | hir
    · have hget_in : (inorder (node a l r))[i]'(by rw [length_inorder]; exact hi) =
          (inorder l)[i]'(by omega) := by
        simp only [inorder_node]
        rw [List.getElem_append_left (by simp [hLi]; omega),
          List.getElem_append_left (by omega)]
      have hmem : (inorder (node a l r))[i]'(by rw [length_inorder]; exact hi) ∈ inorder l := by
        rw [hget_in]; exact List.getElem_mem (by omega)
      rw [internalLevel?_node_of_mem_left ht hmem]
      simp only [hget_in]
      rw [ihl hnodup_l i hil, Option.map_some, allPaths_node, getD_eq_getElem _ h2i_lt]
      have h2i_l1 : 2 * i + 1 < ((allPaths l).map (false :: ·) ++ [[]]).length := by
        simp [hLp]; omega
      have h2i_l2 : 2 * i + 1 < ((allPaths l).map (false :: ·)).length := by
        simp [hLp]; omega
      rw [List.getElem_append_left h2i_l1, List.getElem_append_left h2i_l2, List.getElem_map,
        getD_eq_getElem _ (by omega)]
      simp
    · have hget_in : (inorder (node a l r))[l.numNodes]'(by rw [length_inorder]; exact hi) = a := by
        simp only [inorder_node]
        rw [List.getElem_append_left (by simp [hLi]),
          List.getElem_append_right (by simp [hLi])]
        simp [hLi]
      rw [hget_in, internalLevel?_node_self, allPaths_node, getD_eq_getElem _ h2i_lt]
      have h2i_l1 : 2 * l.numNodes + 1 < ((allPaths l).map (false :: ·) ++ [[]]).length := by
        simp [hLp]
      have h2i_r : ((allPaths l).map (false :: ·)).length ≤ 2 * l.numNodes + 1 := by
        simp [hLp]
      rw [List.getElem_append_left h2i_l1, List.getElem_append_right h2i_r]
      simp [hLp]
    · let i' := i - (l.numNodes + 1)
      have hir' : i' < r.numNodes := by omega
      have hget_in : (inorder (node a l r))[i]'(by rw [length_inorder]; exact hi) =
          (inorder r)[i']'(by omega) := by
        simp only [inorder_node]
        rw [List.getElem_append_right (by simp [hLi]; omega)]
        congr 1; simp [hLi, i']
      have hmem : (inorder (node a l r))[i]'(by rw [length_inorder]; exact hi) ∈ inorder r := by
        rw [hget_in]; exact List.getElem_mem (by omega)
      rw [internalLevel?_node_of_mem_right ht hmem]
      simp only [hget_in]
      rw [ihr hnodup_r i' hir', Option.map_some, allPaths_node, getD_eq_getElem _ h2i_lt]
      have h2i_ge : ((allPaths l).map (false :: ·) ++ [[]]).length ≤ 2 * i + 1 := by
        simp [hLp]; omega
      have hsub : 2 * i + 1 - ((allPaths l).map (false :: ·) ++ [[]]).length = 2 * i' + 1 := by
        simp [hLp, i']; omega
      rw [List.getElem_append_right h2i_ge]
      simp only [hsub, List.getElem_map]
      rw [getD_eq_getElem _ (by omega)]
      simp

/-- Binary root-to-node path assigned to index `k : Fin (2 * n + 1)`, sending even `2 * j`
to leaf `j` and odd `2 * i + 1` to internal node `i`. -/
@[expose]
def treePath {n : ℕ} (t : BinaryTree (Fin n)) (k : Fin (2 * n + 1)) : List Bool :=
  (allPaths t).getD k.1 []

/-- Definitional unfolding of `BinaryTree.treePath`. -/
lemma treePath_def {n : ℕ} (t : BinaryTree (Fin n)) (k : Fin (2 * n + 1)) :
    treePath t k = (allPaths t).getD k.1 [] := rfl

/-- When `t.numNodes = n`, `t.treePath` is injective on `Fin (2 * n + 1)`. -/
theorem treePath_injective {n : ℕ} {t : BinaryTree (Fin n)} (ht : t.numNodes = n) :
    Function.Injective (treePath t) := by
  intro k₁ k₂ heq
  have hlen : (allPaths t).length = 2 * n + 1 := by rw [length_allPaths, ht]
  have h1 : k₁.1 < (allPaths t).length := by omega
  have h2 : k₂.1 < (allPaths t).length := by omega
  simp only [treePath_def, getD_eq_getElem _ h1, getD_eq_getElem _ h2] at heq
  have hfin : (⟨k₁.1, h1⟩ : Fin (allPaths t).length) = ⟨k₂.1, h2⟩ :=
    (List.nodup_iff_injective_getElem.mp (nodup_allPaths t)) heq
  exact Fin.ext (Fin.mk.inj hfin)

/-- At most $2^d$ indices $k \in \mathrm{Fin}(2n + 1)$ have `treePath` of length $d$, via an
explicit injection into `Fin d → Bool`. -/
theorem card_filter_length_treePath_le {n : ℕ} {t : BinaryTree (Fin n)} (ht : t.numNodes = n)
    (d : ℕ) :
    (Finset.univ.filter fun k : Fin (2 * n + 1) ↦ (treePath t k).length = d).card ≤ 2 ^ d := by
  let S := {k : Fin (2 * n + 1) // (treePath t k).length = d}
  let φ : S → (Fin d → Bool) := fun k i ↦ (treePath t k.1)[i.1]'(by rw [k.2]; exact i.2)
  have hφ : Function.Injective φ := by
    intro k₁ k₂ h
    apply Subtype.ext
    apply treePath_injective ht
    refine List.ext_getElem (k₁.2.trans k₂.2.symm) fun i hi₁ hi₂ ↦ ?_
    have hi : i < d := k₁.2 ▸ hi₁
    exact congrFun h ⟨i, hi⟩
  have hcard := Fintype.card_le_of_injective φ hφ
  simpa [S, Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool] using hcard

/-- For even indices `2 * j`, the length of `t.treePath` equals `t.leafDepth j`. -/
lemma length_treePath_even {n : ℕ} {t : BinaryTree (Fin n)} (ht : t.numNodes = n)
    (j : Fin (n + 1)) :
    (treePath t ⟨2 * j.1, by omega⟩).length = leafDepth t j := by
  have hj : j.1 < t.numLeaves := by rw [t.numLeaves_eq_numNodes_succ, ht]; exact j.2
  exact length_allPaths_even t j.1 hj

/-- When `t.inorder = List.finRange n`, the length of `t.treePath` at odd index `2 * i + 1`
plus `1` equals `t.internalLevel i`. -/
lemma length_treePath_odd_add_one {n : ℕ} {t : BinaryTree (Fin n)}
    (ht : inorder t = List.finRange n) (i : Fin n) :
    (treePath t ⟨2 * i.1 + 1, by omega⟩).length + 1 = internalLevel t i := by
  have hnodup : (inorder t).Nodup := (isBinarySearchTree_of_inorder_finRange ht).nodup
  have hnum : t.numNodes = n := by rw [← length_inorder t, ht, List.length_finRange]
  have hi : i.1 < t.numNodes := hnum.symm ▸ i.2
  have hlev := internalLevel?_inorder_getElem t hnodup i.1 hi
  have hget : (inorder t)[i.1]'(by rw [length_inorder]; exact hi) = i := by
    simp only [ht, List.getElem_finRange]
    exact Fin.ext rfl
  rw [hget] at hlev
  simp [internalLevel_def, treePath_def, hlev]

private noncomputable def bstAuxU (x : ℝ) : ℝ :=
  (x + 1) * (Real.log (x + 1) / Real.log 2) - x * (Real.log x / Real.log 2)

private lemma bstAuxU_zero : bstAuxU 0 = 0 := by simp [bstAuxU]

private lemma bstAuxU_mono : MonotoneOn bstAuxU (Set.Ici 0) := by
  let v : ℝ → ℝ := fun x ↦ (x + 1) * Real.log (x + 1) - x * Real.log x
  have hv_cont : Continuous v :=
    (Real.continuous_mul_log.comp (continuous_id.add continuous_const)).sub
      Real.continuous_mul_log
  have hv_deriv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt v (Real.log (x + 1) - Real.log x) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : (0 : ℝ) < x := hx
    have hx1_pos : (0 : ℝ) < x + 1 := by linarith
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y + 1) * Real.log (y + 1)) (Real.log (x + 1) + 1) x := by
      have hcomp : ((fun y : ℝ ↦ y * Real.log y) ∘ fun y : ℝ ↦ y + 1) =
          fun y : ℝ ↦ (y + 1) * Real.log (y + 1) := rfl
      rw [← hcomp]
      simpa using (Real.hasDerivAt_mul_log hx1_pos.ne').comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    have hd2 : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x :=
      Real.hasDerivAt_mul_log hx_pos.ne'
    convert hd1.sub hd2 using 1
    ring
  have hv_mono : MonotoneOn v (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hv_cont.continuousOn ?_ ?_
    · exact fun x hx ↦ (hv_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hv_deriv x hx).deriv]
      rw [interior_Ici] at hx
      exact sub_nonneg.mpr (Real.log_le_log hx (by linarith))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro x hx y hy hxy
  have hv_le := hv_mono hx hy hxy
  have hdiv : v x / Real.log 2 ≤ v y / Real.log 2 := div_le_div_of_nonneg_right hv_le hlog2_pos.le
  simpa only [bstAuxU, v, div_eq_mul_inv, mul_sub, sub_mul, mul_assoc] using hdiv

private lemma bstCost_eq_expectedDepth_add_success {n : ℕ} {t : BinaryTree (Fin n)}
    (ht : inorder t = List.finRange n) (σ : PMF (Fin (2 * n + 1))) :
    bstCost t σ =
      (∑ k : Fin (2 * n + 1), (σ k).toReal * ((treePath t k).length : ℝ)) +
        ∑ i : Fin n, bstSuccessProb σ i := by
  have hnum : t.numNodes = n := by rw [← length_inorder t, ht, List.length_finRange]
  rw [bstCost_eq_sum]
  have hsucc : ∑ i : Fin n, bstSuccessProb σ i * (internalLevel t i : ℝ) =
      (∑ i : Fin n, (σ ⟨2 * i.1 + 1, by omega⟩).toReal *
          ((treePath t ⟨2 * i.1 + 1, by omega⟩).length : ℝ)) +
        ∑ i : Fin n, bstSuccessProb σ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hodd := length_treePath_odd_add_one ht i
    have hcast :
        (internalLevel t i : ℝ) = ((treePath t ⟨2 * i.1 + 1, by omega⟩).length : ℝ) + 1 := by
      exact_mod_cast hodd.symm
    rw [hcast, bstSuccessProb_def]; ring
  have hfail : ∑ j : Fin (n + 1), bstFailProb σ j * (leafDepth t j : ℝ) =
      ∑ j : Fin (n + 1), (σ ⟨2 * j.1, by omega⟩).toReal *
        ((treePath t ⟨2 * j.1, by omega⟩).length : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heven := length_treePath_even hnum j
    have hcast : (leafDepth t j : ℝ) = ((treePath t ⟨2 * j.1, by omega⟩).length : ℝ) := by
      exact_mod_cast heven.symm
    rw [hcast, bstFailProb_def]
  rw [hsucc, hfail, sum_fin_two_mul_add_one fun k ↦ (σ k).toReal * ((treePath t k).length : ℝ)]
  ring

private lemma pmfEntropyBase_eq_zero_of_expectedDepth_eq_zero {n : ℕ} {t : BinaryTree (Fin n)}
    (ht : t.numNodes = n) (σ : PMF (Fin (2 * n + 1)))
    (hL0 : ∑ k : Fin (2 * n + 1), (σ k).toReal * ((treePath t k).length : ℝ) = 0) :
    InformationTheory.pmfEntropyBase 2 σ = 0 := by
  have hall0 : ∀ k : Fin (2 * n + 1), (σ k).toReal * ((treePath t k).length : ℝ) = 0 := by
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin (2 * n + 1))),
        0 ≤ (σ k).toReal * ((treePath t k).length : ℝ) := fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    exact fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hL0 k (Finset.mem_univ k)
  obtain ⟨k₀, hk₀_supp⟩ := σ.support_nonempty
  have hk₀_pos : (σ k₀).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((σ.mem_support_iff k₀).mp hk₀_supp) (σ.apply_ne_top k₀)).ne'
  have hk₀_len : (treePath t k₀).length = 0 := by
    have hcast : ((treePath t k₀).length : ℝ) = 0 :=
      (mul_eq_zero.mp (hall0 k₀)).resolve_left hk₀_pos
    exact_mod_cast hcast
  have hk₀_nil : treePath t k₀ = [] := List.length_eq_zero_iff.mp hk₀_len
  have hk_zero : ∀ k : Fin (2 * n + 1), k ≠ k₀ → (σ k).toReal = 0 := by
    intro k hk
    have hne_nil : treePath t k ≠ [] := by
      intro hnil
      exact hk (treePath_injective ht (hnil.trans hk₀_nil.symm))
    have hlen_ne : ((treePath t k).length : ℝ) ≠ 0 := by
      exact_mod_cast List.length_pos_iff.mpr hne_nil |>.ne'
    exact (mul_eq_zero.mp (hall0 k)).resolve_right hlen_ne
  have hk₀_one : (σ k₀).toReal = 1 := by
    have hsum1 := σ.sum_toReal_eq_one
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ hk_zero k hk)
      (fun h ↦ False.elim (h (Finset.mem_univ k₀)))] at hsum1
    exact hsum1
  rw [InformationTheory.pmfEntropyBase_def]
  have hsum_neg : ∑ k : Fin (2 * n + 1), Real.negMulLog (σ k).toReal = 0 := by
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀_one]
    · intro k _ hk; simp [hk_zero k hk]
    · intro h; exact False.elim (h (Finset.mem_univ k₀))
  rw [hsum_neg, zero_div]

private lemma gibbs_bst_bound_of_pos {n : ℕ} {t : BinaryTree (Fin n)} (ht : t.numNodes = n)
    (σ : PMF (Fin (2 * n + 1)))
    (hLpos : 0 < ∑ k : Fin (2 * n + 1), (σ k).toReal * ((treePath t k).length : ℝ)) :
    InformationTheory.pmfEntropyBase 2 σ ≤
      (∑ k : Fin (2 * n + 1), (σ k).toReal * ((treePath t k).length : ℝ)) +
        bstAuxU (∑ k : Fin (2 * n + 1), (σ k).toReal * ((treePath t k).length : ℝ)) := by
  let D : Fin (2 * n + 1) → ℕ := fun k ↦ (treePath t k).length
  let L : ℝ := ∑ k : Fin (2 * n + 1), (σ k).toReal * (D k : ℝ)
  have hL_pos : 0 < L := hLpos
  have hL1_pos : 0 < L + 1 := by linarith
  let r : ℝ := L / (L + 1)
  have hr_pos : 0 < r := div_pos hL_pos hL1_pos
  have h1mr_eq : 1 - r = 1 / (L + 1) := by simp only [r]; field_simp; ring
  have h1mr_pos : 0 < 1 - r := by rw [h1mr_eq]; positivity
  let M : Fin (2 * n + 1) → ℝ := fun k ↦ (1 / 2 : ℝ) ^ D k * r ^ D k * (1 - r)
  have hM_pos : ∀ k, 0 < M k := fun k ↦
    mul_pos (mul_pos (pow_pos (by norm_num) (D k)) (pow_pos hr_pos (D k))) h1mr_pos
  let N : ℕ := Finset.univ.sup D
  have hDN : ∀ k : Fin (2 * n + 1), D k ∈ Finset.range (N + 1) := fun k ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k)))
  have hM_sum_le_one : ∑ k : Fin (2 * n + 1), M k ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (N + 1))
      (g := D) (fun k _ ↦ hDN k) M]
    have hstep : ∀ d ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.univ with D k = d, M k) ≤ r ^ d * (1 - r) := fun d _ ↦ by
      have hcongr : ∑ k ∈ Finset.univ with D k = d, M k =
          ∑ _ ∈ Finset.univ with D _ = d, ((1 / 2 : ℝ) ^ d * r ^ d * (1 - r)) :=
        Finset.sum_congr rfl fun k hk ↦ by dsimp only [M]; rw [(Finset.mem_filter.mp hk).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter fun k ↦ D k = d).card : ℝ) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast card_filter_length_treePath_le ht d
      have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ d * r ^ d * (1 - r) :=
        mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) d) (pow_nonneg hr_pos.le d)) h1mr_pos.le
      calc
        ((Finset.univ.filter fun k ↦ D k = d).card : ℝ) * ((1 / 2 : ℝ) ^ d * r ^ d * (1 - r))
          ≤ (2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ d * r ^ d * (1 - r)) :=
            mul_le_mul_of_nonneg_right hcard hnonneg
        _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ d * (r ^ d * (1 - r)) := by rw [mul_pow]; ring
        _ = r ^ d * (1 - r) := by norm_num
    have hgeom : (∑ d ∈ Finset.range (N + 1), r ^ d * (1 - r)) = 1 - r ^ (N + 1) := by
      rw [← Finset.sum_mul]
      have hg := geom_sum_mul r (N + 1)
      linarith
    exact (Finset.sum_le_sum hstep).trans_eq hgeom |>.trans
      (sub_le_self 1 (pow_nonneg hr_pos.le (N + 1)))
  have hkl_nn : 0 ≤ ∑ k : Fin (2 * n + 1), M k * InformationTheory.klFun ((σ k).toReal / M k) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hM_pos k).le
        (InformationTheory.klFun_nonneg (div_nonneg ENNReal.toReal_nonneg (hM_pos k).le))
  have hterm : ∀ k : Fin (2 * n + 1),
      M k * InformationTheory.klFun ((σ k).toReal / M k) =
        -Real.negMulLog (σ k).toReal - (σ k).toReal * Real.log (M k) + M k - (σ k).toReal :=
    fun k ↦ by
      by_cases hσ : (σ k).toReal = 0
      · simp [InformationTheory.klFun_apply, hσ]
      · have hσ_pos : 0 < (σ k).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hσ)
        rw [InformationTheory.klFun_apply, Real.negMulLog_def,
          Real.log_div hσ_pos.ne' (hM_pos k).ne']
        field_simp [(hM_pos k).ne']
  have hlogM : ∀ k : Fin (2 * n + 1),
      Real.log (M k) = (D k : ℝ) * (Real.log r - Real.log 2) + Real.log (1 - r) := fun k ↦ by
    have h12 : (0 : ℝ) < (1 / 2 : ℝ) ^ D k := pow_pos (by norm_num) _
    have hrd : (0 : ℝ) < r ^ D k := pow_pos hr_pos _
    rw [show M k = ((1 / 2 : ℝ) ^ D k * r ^ D k) * (1 - r) from rfl,
      Real.log_mul (mul_pos h12 hrd).ne' h1mr_pos.ne',
      Real.log_mul h12.ne' hrd.ne', Real.log_pow, Real.log_pow, one_div, Real.log_inv]
    ring
  have hsum_logM : ∑ k : Fin (2 * n + 1), (σ k).toReal * Real.log (M k) =
      L * Real.log L - (L + 1) * Real.log (L + 1) - L * Real.log 2 := by
    have hcongr : ∑ k : Fin (2 * n + 1), (σ k).toReal * Real.log (M k) =
        (∑ k : Fin (2 * n + 1), (σ k).toReal * (D k : ℝ)) * (Real.log r - Real.log 2) +
          (∑ k : Fin (2 * n + 1), (σ k).toReal) * Real.log (1 - r) := by
      simp_rw [hlogM, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [hcongr, σ.sum_toReal_eq_one, one_mul, show (∑ k, (σ k).toReal * (D k : ℝ)) = L from rfl]
    rw [show r = L / (L + 1) from rfl, Real.log_div hL_pos.ne' hL1_pos.ne',
      h1mr_eq, one_div, Real.log_inv]
    ring
  have hsum_kl : ∑ k : Fin (2 * n + 1), M k * InformationTheory.klFun ((σ k).toReal / M k) =
      -(∑ k : Fin (2 * n + 1), Real.negMulLog (σ k).toReal) -
        (∑ k : Fin (2 * n + 1), (σ k).toReal * Real.log (M k)) +
        (∑ k : Fin (2 * n + 1), M k) - (∑ k : Fin (2 * n + 1), (σ k).toReal) := by
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hsum_kl, hsum_logM, σ.sum_toReal_eq_one] at hkl_nn
  have hH_le_nats : ∑ k : Fin (2 * n + 1), Real.negMulLog (σ k).toReal ≤
      L * Real.log 2 + (L + 1) * Real.log (L + 1) - L * Real.log L := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hH_le_nats hlog2_pos.le
  rw [InformationTheory.pmfEntropyBase_def]
  simp only [Nat.cast_ofNat]
  exact hdiv.trans_eq (by simp only [bstAuxU]; field_simp [hlog2_pos.ne']; ring)

/-- **De Prisco–De Santis (1996) BST lower bound**: for every `n : ℕ`, every binary search tree
`t : BinaryTree (Fin n)` with `t.inorder = List.finRange n`, and every interleaved search
distribution `σ : PMF (Fin (2 * n + 1))`, with $H = H_2(\sigma)$,
$$
  H + \sum_{i=0}^{n-1} q_i + H \log_2 H - (H + 1) \log_2(H + 1) \le \mathbb{E}[t, \sigma].
$$ -/
theorem bstCost_lower_bound {n : ℕ} (t : BinaryTree (Fin n))
    (ht : inorder t = List.finRange n) (σ : PMF (Fin (2 * n + 1))) :
    InformationTheory.pmfEntropyBase 2 σ + (∑ i : Fin n, bstSuccessProb σ i) +
        InformationTheory.pmfEntropyBase 2 σ *
          (Real.log (InformationTheory.pmfEntropyBase 2 σ) / Real.log 2) -
        (InformationTheory.pmfEntropyBase 2 σ + 1) *
          (Real.log (InformationTheory.pmfEntropyBase 2 σ + 1) / Real.log 2) ≤
      bstCost t σ := by
  have hnum : t.numNodes = n := by rw [← length_inorder t, ht, List.length_finRange]
  let L : ℝ := ∑ k : Fin (2 * n + 1), (σ k).toReal * ((treePath t k).length : ℝ)
  let H : ℝ := InformationTheory.pmfEntropyBase 2 σ
  have hcost : bstCost t σ = L + ∑ i : Fin n, bstSuccessProb σ i :=
    bstCost_eq_expectedDepth_add_success ht σ
  have hL_nn : 0 ≤ L :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hH_nn : 0 ≤ H := InformationTheory.pmfEntropyBase_nonneg 2 σ
  have hcore : H ≤ L + bstAuxU H := by
    rcases hL_nn.eq_or_lt with hL0 | hLpos
    · have hL_eq0 : L = 0 := hL0.symm
      have hH0 : H = 0 := pmfEntropyBase_eq_zero_of_expectedDepth_eq_zero hnum σ hL_eq0
      simp [hH0, hL_eq0, bstAuxU_zero]
    · have hgibbs : H ≤ L + bstAuxU L := gibbs_bst_bound_of_pos hnum σ hLpos
      by_cases hHL : H ≤ L
      · have huH_nn : 0 ≤ bstAuxU H :=
          bstAuxU_zero ▸ bstAuxU_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hH_nn) hH_nn
        linarith
      · have hLH : L ≤ H := le_of_not_ge hHL
        have hu_le : bstAuxU L ≤ bstAuxU H :=
          bstAuxU_mono (Set.mem_Ici.mpr hL_nn) (Set.mem_Ici.mpr hH_nn) hLH
        linarith
  rw [hcost]
  dsimp only [H, bstAuxU] at hcore
  linarith

/-- Strict logarithmic-error corollary of `BinaryTree.bstCost_lower_bound` using
$(H + 1)\log_2(H + 1) - H\log_2 H < \log_2(H + 1) + \log_2 e$:
$$
  H + \sum_{i=0}^{n-1} q_i - \log_2(H + 1) - \frac{1}{\ln 2} < \mathbb{E}[t, \sigma].
$$ -/
theorem bstCost_lower_bound_strict {n : ℕ} (t : BinaryTree (Fin n))
    (ht : inorder t = List.finRange n) (σ : PMF (Fin (2 * n + 1))) :
    InformationTheory.pmfEntropyBase 2 σ + (∑ i : Fin n, bstSuccessProb σ i) -
        Real.log (InformationTheory.pmfEntropyBase 2 σ + 1) / Real.log 2 - 1 / Real.log 2 <
      bstCost t σ := by
  let H : ℝ := InformationTheory.pmfEntropyBase 2 σ
  have hH_nn : 0 ≤ H := InformationTheory.pmfEntropyBase_nonneg 2 σ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff : (H + 1) * Real.log (H + 1) - H * Real.log H < Real.log (H + 1) + 1 := by
    rcases hH_nn.eq_or_lt with hH0 | hHpos
    · simp [← hH0]
    · have hratio_pos : 0 < (H + 1) / H := by positivity
      have hratio_ne : (H + 1) / H ≠ 1 := by
        intro heq
        have : H + 1 = H := (div_eq_one_iff_eq hHpos.ne').mp heq
        linarith
      have hlog_lt := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
      rw [Real.log_div (by linarith) hHpos.ne'] at hlog_lt
      have hmul := mul_lt_mul_of_pos_left hlog_lt hHpos
      have hrhs : H * ((H + 1) / H - 1) = 1 := by field_simp [hHpos.ne']; ring
      linarith
  have hdiv :
      ((H + 1) * Real.log (H + 1) - H * Real.log H) / Real.log 2 <
        (Real.log (H + 1) + 1) / Real.log 2 :=
    div_lt_div_of_pos_right hdiff hlog2_pos
  have hlb := bstCost_lower_bound t ht σ
  have hdiv' :
      (H + 1) * (Real.log (H + 1) / Real.log 2) - H * (Real.log H / Real.log 2) <
        Real.log (H + 1) / Real.log 2 + 1 / Real.log 2 := by
    simpa only [sub_div, mul_div_assoc, add_div] using hdiv
  dsimp only [H] at hdiv'
  linarith

end LowerBound

/-! ### Non-vacuity and sharpness benchmarks -/

section Benchmarks

/-- Benchmark at `n = 0`: `nil : BinaryTree (Fin 0)` matches `List.finRange 0`, is a binary search
tree, and attains equality `0 = 0` in `bstCost_lower_bound` for every `σ : PMF (Fin 1)`. -/
theorem bstCost_lower_bound_fin_zero (σ : PMF (Fin 1)) :
    inorder (nil : BinaryTree (Fin 0)) = List.finRange 0 ∧
      IsBinarySearchTree (nil : BinaryTree (Fin 0)) ∧
      InformationTheory.pmfEntropyBase 2 σ = 0 ∧
      bstCost (nil : BinaryTree (Fin 0)) σ = 0 ∧
      InformationTheory.pmfEntropyBase 2 σ + (∑ i : Fin 0, bstSuccessProb σ i) +
          InformationTheory.pmfEntropyBase 2 σ *
            (Real.log (InformationTheory.pmfEntropyBase 2 σ) / Real.log 2) -
          (InformationTheory.pmfEntropyBase 2 σ + 1) *
            (Real.log (InformationTheory.pmfEntropyBase 2 σ + 1) / Real.log 2) =
        bstCost (nil : BinaryTree (Fin 0)) σ := by
  have hσ0 : (σ 0).toReal = 1 := by simpa using σ.sum_toReal_eq_one
  have hH0 : InformationTheory.pmfEntropyBase 2 σ = 0 := by
    rw [InformationTheory.pmfEntropyBase_def, Fin.sum_univ_one, hσ0]
    simp
  refine ⟨rfl, ?_, hH0, bstCost_nil σ, ?_⟩
  · simp
  · rw [hH0, bstCost_nil]
    simp

/-- Benchmark at `n = 1`: for the single-node BST `node 0 nil nil` and the point mass at the
root (`q₀ = 1`), `bstCost_lower_bound` is attained with equality (`1 = 1`). -/
theorem bstCost_lower_bound_eq_fin_one_pure :
    ∃ (t₁ : BinaryTree (Fin 1)) (σ₁ : PMF (Fin 3)),
      inorder t₁ = List.finRange 1 ∧
      IsBinarySearchTree t₁ ∧
      σ₁ = PMF.pure 1 ∧
      bstSuccessProb (n := 1) σ₁ 0 = 1 ∧
      InformationTheory.pmfEntropyBase 2 σ₁ = 0 ∧
      bstCost t₁ σ₁ = 1 ∧
      InformationTheory.pmfEntropyBase 2 σ₁ + (∑ i : Fin 1, bstSuccessProb (n := 1) σ₁ i) +
          InformationTheory.pmfEntropyBase 2 σ₁ *
            (Real.log (InformationTheory.pmfEntropyBase 2 σ₁) / Real.log 2) -
          (InformationTheory.pmfEntropyBase 2 σ₁ + 1) *
            (Real.log (InformationTheory.pmfEntropyBase 2 σ₁ + 1) / Real.log 2) =
        bstCost t₁ σ₁ := by
  let t₁ : BinaryTree (Fin 1) := node 0 nil nil
  let σ₁ : PMF (Fin 3) := PMF.pure (1 : Fin 3)
  have h_in : inorder t₁ = List.finRange 1 := by decide
  have h_bst : IsBinarySearchTree t₁ := isBinarySearchTree_of_inorder_finRange h_in
  have hq : bstSuccessProb (n := 1) σ₁ 0 = 1 := by
    simp [bstSuccessProb_def, σ₁, PMF.pure_apply]
  have hp0 : bstFailProb (n := 1) σ₁ 0 = 0 := by
    simp [bstFailProb_def, σ₁, PMF.pure_apply]
  have hp1 : bstFailProb (n := 1) σ₁ 1 = 0 := by
    simp [bstFailProb_def, σ₁, PMF.pure_apply]
  have hH : InformationTheory.pmfEntropyBase 2 σ₁ = 0 :=
    InformationTheory.pmfEntropyBase_pure 2 (1 : Fin 3)
  have hcost : bstCost t₁ σ₁ = 1 := by
    rw [bstCost_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two, hq, hp0, hp1]
    have hlev : internalLevel t₁ 0 = 1 := by simp [t₁]
    rw [hlev]
    norm_num
  refine ⟨t₁, σ₁, h_in, h_bst, rfl, hq, hH, hcost, ?_⟩
  rw [hH, hcost, Fin.sum_univ_one, hq]
  simp

/-- Non-vacuity benchmark at `n = 3`: the balanced BST `node 1 (node 0 nil nil) (node 2 nil nil)`
matches `List.finRange 3`, satisfies `IsBinarySearchTree`, and admits a full-support distribution
`σ : PMF (Fin 7)` with $H_2(\sigma) = 11/4$, $\mathbb{E}[t_3, \sigma] = 7/4$, and explicit
De Prisco–De Santis lower bound. -/
theorem exists_nontrivial_bst_fin_three :
    ∃ (t : BinaryTree (Fin 3)) (σ : PMF (Fin 7)),
      inorder t = List.finRange 3 ∧
      IsBinarySearchTree t ∧
      InformationTheory.pmfEntropyBase 2 σ = 11 / 4 ∧
      bstCost t σ = 7 / 4 ∧
      InformationTheory.pmfEntropyBase 2 σ + (∑ i : Fin 3, bstSuccessProb σ i) +
          InformationTheory.pmfEntropyBase 2 σ *
            (Real.log (InformationTheory.pmfEntropyBase 2 σ) / Real.log 2) -
          (InformationTheory.pmfEntropyBase 2 σ + 1) *
            (Real.log (InformationTheory.pmfEntropyBase 2 σ + 1) / Real.log 2) ≤
        bstCost t σ := by
  let t : BinaryTree (Fin 3) := node 1 (node 0 nil nil) (node 2 nil nil)
  let wNN : Fin 7 → NNReal := ![8⁻¹, 8⁻¹, 8⁻¹, 4⁻¹, 8⁻¹, 8⁻¹, 8⁻¹]
  let w : Fin 7 → ENNReal := fun k ↦ (wNN k : ENNReal)
  have hw_sum : ∑ k : Fin 7, w k = 1 := by
    rw [Fin.sum_univ_seven]
    dsimp [w, wNN]
    norm_cast
    norm_num
  let σ : PMF (Fin 7) := PMF.ofFintype w hw_sum
  have h_in : inorder t = List.finRange 3 := by decide
  have h_bst : IsBinarySearchTree t := isBinarySearchTree_of_inorder_finRange h_in
  have hσ_val : ∀ k : Fin 7, (σ k).toReal = if k.1 = 3 then 1 / 4 else 1 / 8 := by
    intro k
    fin_cases k <;> simp [σ, w, wNN]
  have hH : InformationTheory.pmfEntropyBase 2 σ = 11 / 4 := by
    rw [InformationTheory.pmfEntropyBase_def, Fin.sum_univ_seven]
    simp only [hσ_val]
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hlog8 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
    have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [Real.negMulLog_def, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [hlog4, hlog8]
    field_simp [hlog2_ne]; ring
  have hcost : bstCost t σ = 7 / 4 := by
    rw [bstCost_eq_sum, Fin.sum_univ_three, Fin.sum_univ_four]
    have hl0 : internalLevel t 0 = 2 := by decide
    have hl1 : internalLevel t 1 = 1 := by decide
    have hl2 : internalLevel t 2 = 2 := by decide
    have hd0 : leafDepth t 0 = 2 := by decide
    have hd1 : leafDepth t 1 = 2 := by decide
    have hd2 : leafDepth t 2 = 2 := by decide
    have hd3 : leafDepth t 3 = 2 := by decide
    simp only [bstSuccessProb_def, bstFailProb_def, hl0, hl1, hl2, hd0, hd1, hd2, hd3, hσ_val]
    norm_num
  exact ⟨t, σ, h_in, h_bst, hH, hcost, bstCost_lower_bound t h_in σ⟩

/-- Negative benchmark on `Fin 3`: `node 0 (node 1 nil nil) nil` violates the BST ordering
invariant (`¬ IsBinarySearchTree`). -/
theorem not_isBinarySearchTree_fin_three_example :
    ¬ IsBinarySearchTree (node (0 : Fin 3) (node 1 nil nil) nil) := by
  rw [isBinarySearchTree_iff]
  decide

end Benchmarks

end PaperLib.BinaryTree

end
