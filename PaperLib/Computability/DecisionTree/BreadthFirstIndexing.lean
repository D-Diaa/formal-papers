module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Ring

/-!
# Breadth-First Binary Decision Tree Indexing and Level Partitions

This module formalizes breadth-first node and level indexing for complete binary decision trees of
depth $D \in \mathbb{N}$, child-parent index arithmetic, recursive and closed-form dyadic interval
descendants, logarithmic node depth $\lfloor \log_2(t + 1) \rfloor$, terminal sub-leaf parenting
decompositions, and parity-alternating binary leaf class labels over general and linearly ordered
rings:

- Level sets (`treeLevels`, `branchLevels`), node sets (`branchNodes`, `leafNodes`, `allTreeNodes`,
  `levelBranchNodes`), and leaf-adjacency partitions (`nonLeafAdjBranchNodes`,
  `leafAdjBranchNodes`).
- Child and parent maps (`leftChild`, `rightChild`, `parentNode`), bidirectional identities,
  injectivity, parity inversion, and forward/backward level transitions.
- Recursive $k$-step descendant sets (`subtreeLeaves`), dyadic intervals (`subtree_eq_Ico`), step
  composition (`biUnion_subtreeLeaves`), and pairwise disjointness (`disjoint_subtreeLeaves`).
- Logarithmic node depth (`nodeDepth`), parent depth increment (`nodeDepth_parentNode_add_one`),
  and terminal sub-leaf decompositions (`subLeaves`, `leftSubLeaves`, `rightSubLeaves`).
- Polymorphic alternating binary leaf class labels (`leafClassLabel`) over any ring $R$, with unit
  magnitude (`abs_leafClassLabel`) over linearly ordered rings and sibling separation
  (`leafLabel_left_ne_right`) over nontrivial linearly ordered rings.

## Main declarations

- `BinaryDecisionTree.treeLevels`, `BinaryDecisionTree.branchLevels`,
  `BinaryDecisionTree.branchNodes`, `BinaryDecisionTree.leafNodes`,
  `BinaryDecisionTree.allTreeNodes`, `BinaryDecisionTree.levelBranchNodes`,
  `BinaryDecisionTree.nonLeafAdjBranchNodes`, `BinaryDecisionTree.leafAdjBranchNodes`: level and
  node index sets in breadth-first complete binary trees.
- `BinaryDecisionTree.leftChild`, `BinaryDecisionTree.rightChild`,
  `BinaryDecisionTree.parentNode`: child and parent arithmetic maps on breadth-first node indices.
- `BinaryDecisionTree.subtreeLeaves`, `BinaryDecisionTree.biUnion_subtreeLeaves`,
  `BinaryDecisionTree.disjoint_subtreeLeaves`: $k$-step descendant sets, step composition, and
  pairwise disjointness.
- `BinaryDecisionTree.nodeDepth`, `BinaryDecisionTree.subLeaves`,
  `BinaryDecisionTree.leftSubLeaves`, `BinaryDecisionTree.rightSubLeaves`: logarithmic node depth
  and terminal left/right sub-leaf sets.
- `BinaryDecisionTree.leafClassLabel`, `BinaryDecisionTree.abs_leafClassLabel`,
  `BinaryDecisionTree.leafLabel_left_ne_right`: alternating binary leaf class labels $\pm 1$ over
  rings and linearly ordered rings.
-/

@[expose] public section

namespace BinaryDecisionTree

section BreadthFirstTreeIndexing

/-- The set of all levels $\mathcal{D}_D = \{0, 1, \dots, D\}$ in a complete binary decision tree of
depth $D$. -/
def treeLevels (D : ℕ) : Finset ℕ := Finset.Iic D

/-- Definitional equality for `treeLevels`. -/
lemma treeLevels_def (D : ℕ) : treeLevels D = Finset.Iic D := rfl

/-- The set of branching levels $\mathcal{D}'_D = \{0, 1, \dots, D - 1\}$ in a complete binary
decision tree of depth $D$. -/
def branchLevels (D : ℕ) : Finset ℕ := Finset.range D

/-- Definitional equality for `branchLevels`. -/
lemma branchLevels_def (D : ℕ) : branchLevels D = Finset.range D := rfl

/-- The set of branch nodes $\mathcal{B}_D = \{t \in \mathbb{N} \mid t < 2^D - 1\}$ in a
breadth-first indexed complete binary decision tree of depth $D$. -/
def branchNodes (D : ℕ) : Finset ℕ := Finset.range (2 ^ D - 1)

/-- Definitional equality for `branchNodes`. -/
lemma branchNodes_def (D : ℕ) : branchNodes D = Finset.range (2 ^ D - 1) := rfl

/-- The set of leaf nodes $\mathcal{L}_D = \{t \in \mathbb{N} \mid 2^D - 1 \le t < 2^{D+1} - 1\}$ in
a breadth-first indexed complete binary decision tree of depth $D$. -/
def leafNodes (D : ℕ) : Finset ℕ := Finset.Ico (2 ^ D - 1) (2 ^ (D + 1) - 1)

/-- Definitional equality for `leafNodes`. -/
lemma leafNodes_def (D : ℕ) : leafNodes D = Finset.Ico (2 ^ D - 1) (2 ^ (D + 1) - 1) := rfl

/-- The set of all nodes $\mathcal{T}_D = \{t \in \mathbb{N} \mid t < 2^{D+1} - 1\}$ in a
breadth-first indexed complete binary decision tree of depth $D$. -/
def allTreeNodes (D : ℕ) : Finset ℕ := Finset.range (2 ^ (D + 1) - 1)

/-- Definitional equality for `allTreeNodes`. -/
lemma allTreeNodes_def (D : ℕ) : allTreeNodes D = Finset.range (2 ^ (D + 1) - 1) := rfl

/-- The set of nodes $\mathcal{B}(d) = \{t \in \mathbb{N} \mid 2^d - 1 \le t < 2^{d+1} - 1\}$ at
depth level $d$ in a breadth-first indexed binary tree. -/
def levelBranchNodes (d : ℕ) : Finset ℕ := Finset.Ico (2 ^ d - 1) (2 ^ (d + 1) - 1)

/-- Definitional equality for `levelBranchNodes`. -/
lemma levelBranchNodes_def (d : ℕ) :
    levelBranchNodes d = Finset.Ico (2 ^ d - 1) (2 ^ (d + 1) - 1) := rfl

/-- The set of branch nodes $\mathcal{B}'_D = \{t \in \mathbb{N} \mid t < 2^{D-1} - 1\}$ not
adjacent to the leaves in a complete binary tree of depth $D$. -/
def nonLeafAdjBranchNodes (D : ℕ) : Finset ℕ := Finset.range (2 ^ (D - 1) - 1)

/-- Definitional equality for `nonLeafAdjBranchNodes`. -/
lemma nonLeafAdjBranchNodes_def (D : ℕ) :
    nonLeafAdjBranchNodes D = Finset.range (2 ^ (D - 1) - 1) := rfl

/-- The set of branch nodes $\mathcal{B}''_D$ adjacent to the leaves in a complete binary tree of
depth $D$, equal to $\mathcal{B}(D - 1)$ when $D > 0$ and $\emptyset$ when $D = 0$. -/
def leafAdjBranchNodes (D : ℕ) : Finset ℕ := if D = 0 then ∅ else levelBranchNodes (D - 1)

/-- Definitional equality for `leafAdjBranchNodes`. -/
lemma leafAdjBranchNodes_def (D : ℕ) :
    leafAdjBranchNodes D = if D = 0 then ∅ else levelBranchNodes (D - 1) := rfl

/-- The breadth-first index $\mathrm{left}(t) = 2t + 1$ of the left child of node $t$. -/
def leftChild (t : ℕ) : ℕ := 2 * t + 1

/-- Definitional equality for `leftChild`. -/
lemma leftChild_def : leftChild = fun t ↦ 2 * t + 1 := rfl

/-- The breadth-first index $\mathrm{right}(t) = 2t + 2$ of the right child of node $t$. -/
def rightChild (t : ℕ) : ℕ := 2 * t + 2

/-- Definitional equality for `rightChild`. -/
lemma rightChild_def : rightChild = fun t ↦ 2 * t + 2 := rfl

/-- The breadth-first index $\mathrm{parent}(u) = \lfloor (u - 1) / 2 \rfloor$ of the parent of node
$u$, using truncated natural subtraction so $\mathrm{parent}(0) = 0$. -/
def parentNode (u : ℕ) : ℕ := (u - 1) / 2

/-- Definitional equality for `parentNode`. -/
lemma parentNode_def : parentNode = fun u ↦ (u - 1) / 2 := rfl

/-- A level index $d$ belongs to $\mathcal{D}_D$ if and only if $d \le D$. -/
@[simp, grind =]
lemma mem_treeLevels {D d : ℕ} : d ∈ treeLevels D ↔ d ≤ D := Finset.mem_Iic

/-- A level index $d$ belongs to $\mathcal{D}'_D$ if and only if $d < D$. -/
@[simp, grind =]
lemma mem_branchLevels {D d : ℕ} : d ∈ branchLevels D ↔ d < D := Finset.mem_range

/-- A node index $t$ belongs to $\mathcal{B}_D$ if and only if $t < 2^D - 1$. -/
@[simp, grind =]
lemma mem_branchNodes {D t : ℕ} : t ∈ branchNodes D ↔ t < 2 ^ D - 1 := Finset.mem_range

/-- A node index $\ell$ belongs to $\mathcal{L}_D$ if and only if
$2^D - 1 \le \ell < 2^{D+1} - 1$. -/
@[simp, grind =]
lemma mem_leafNodes {D ℓ : ℕ} : ℓ ∈ leafNodes D ↔ 2 ^ D - 1 ≤ ℓ ∧ ℓ < 2 ^ (D + 1) - 1 :=
  Finset.mem_Ico

/-- A node index $t$ belongs to $\mathcal{T}_D$ if and only if $t < 2^{D+1} - 1$. -/
@[simp, grind =]
lemma mem_allTreeNodes {D t : ℕ} : t ∈ allTreeNodes D ↔ t < 2 ^ (D + 1) - 1 := Finset.mem_range

/-- A node index $t$ belongs to $\mathcal{B}(d)$ if and only if $2^d - 1 \le t < 2^{d+1} - 1$. -/
@[simp, grind =]
lemma mem_levelNodes {d t : ℕ} :
    t ∈ levelBranchNodes d ↔ 2 ^ d - 1 ≤ t ∧ t < 2 ^ (d + 1) - 1 := Finset.mem_Ico

/-- A node index $t$ belongs to $\mathcal{B}'_D$ if and only if $t < 2^{D-1} - 1$. -/
@[simp, grind =]
lemma mem_nonLeafAdj {D t : ℕ} : t ∈ nonLeafAdjBranchNodes D ↔ t < 2 ^ (D - 1) - 1 :=
  Finset.mem_range

/-- At tree depth $0$, the set of non-leaf-adjacent branch nodes $\mathcal{B}'_0$ is empty. -/
@[simp, grind =]
lemma nonLeafAdj_zero : nonLeafAdjBranchNodes 0 = ∅ := rfl

/-- At tree depth $1$, the set of non-leaf-adjacent branch nodes $\mathcal{B}'_1$ is empty. -/
@[simp, grind =]
lemma nonLeafAdj_one : nonLeafAdjBranchNodes 1 = ∅ := rfl

/-- At tree depth $0$, the set of leaf-adjacent branch nodes $\mathcal{B}''_0$ is empty. -/
@[simp, grind =]
lemma leafAdj_zero : leafAdjBranchNodes 0 = ∅ := rfl

/-- For positive tree depth $D > 0$, $\mathcal{B}''_D = \mathcal{B}(D - 1)$. -/
lemma leafAdj_of_pos {D : ℕ} (hD : 0 < D) :
    leafAdjBranchNodes D = levelBranchNodes (D - 1) := by
  simp [leafAdjBranchNodes_def, Nat.ne_of_gt hD]

/-- Characterization of membership in $\mathcal{B}''_D$: $D > 0$ and
$2^{D-1} - 1 \le t < 2^D - 1$. -/
@[simp, grind =]
lemma mem_leafAdj {D t : ℕ} :
    t ∈ leafAdjBranchNodes D ↔ 0 < D ∧ 2 ^ (D - 1) - 1 ≤ t ∧ t < 2 ^ D - 1 := by
  rw [leafAdjBranchNodes_def]
  split_ifs with hD
  · subst hD; simp
  · have hD_pos : 0 < D := Nat.pos_of_ne_zero hD
    simp [mem_levelNodes, hD_pos, Nat.sub_add_cancel hD_pos]

/-- Unfolding formula for the left child index: $\mathrm{left}(t) = 2t + 1$. -/
@[simp, grind =]
lemma leftChild_apply (t : ℕ) : leftChild t = 2 * t + 1 := rfl

/-- Unfolding formula for the right child index: $\mathrm{right}(t) = 2t + 2$. -/
@[simp, grind =]
lemma rightChild_apply (t : ℕ) : rightChild t = 2 * t + 2 := rfl

/-- Unfolding formula for the parent index: $\mathrm{parent}(u) = \lfloor (u - 1) / 2 \rfloor$. -/
@[grind =]
lemma parentNode_apply (u : ℕ) : parentNode u = (u - 1) / 2 := rfl

/-- Under truncated natural subtraction, the root node $0$ satisfies $\mathrm{parent}(0) = 0$. -/
@[simp, grind =]
lemma parentNode_zero : parentNode 0 = 0 := rfl

/-- Arithmetic parent identity on odd child indices: $\mathrm{parent}(2t + 1) = t$. -/
@[simp, grind =]
lemma parentNode_odd (t : ℕ) : parentNode (2 * t + 1) = t := by
  rw [parentNode_apply]; omega

/-- The parent of the left child $\mathrm{left}(t)$ is $t$. -/
@[grind =]
lemma parentNode_leftChild (t : ℕ) : parentNode (leftChild t) = t := parentNode_odd t

/-- Arithmetic parent identity on positive even child indices: $\mathrm{parent}(2t + 2) = t$. -/
@[simp, grind =]
lemma parentNode_even (t : ℕ) : parentNode (2 * t + 2) = t := by
  rw [parentNode_apply]; omega

/-- The parent of the right child $\mathrm{right}(t)$ is $t$. -/
@[grind =]
lemma parentNode_rightChild (t : ℕ) : parentNode (rightChild t) = t := parentNode_even t

/-- Every left child index $\mathrm{left}(t) = 2t + 1$ is strictly positive. -/
lemma leftChild_pos (t : ℕ) : 0 < leftChild t := by
  rw [leftChild_apply]; omega

/-- Every right child index $\mathrm{right}(t) = 2t + 2$ is strictly positive. -/
lemma rightChild_pos (t : ℕ) : 0 < rightChild t := by
  rw [rightChild_apply]; omega

/-- The left-child map $t \mapsto 2t + 1$ is injective on $\mathbb{N}$. -/
lemma leftChild_injective : Function.Injective leftChild := by
  intro t s h; simp only [leftChild_apply] at h; omega

/-- The right-child map $t \mapsto 2t + 2$ is injective on $\mathbb{N}$. -/
lemma rightChild_injective : Function.Injective rightChild := by
  intro t s h; simp only [rightChild_apply] at h; omega

/-- No left child index $\mathrm{left}(t)$ coincides with any right child index
$\mathrm{right}(s)$. -/
lemma leftChild_ne_rightChild (t s : ℕ) : leftChild t ≠ rightChild s := by
  simp only [leftChild_apply, rightChild_apply]; omega

/-- Every positive node index $u > 0$ has parent strictly smaller than $u$. -/
lemma parentNode_lt_of_pos {u : ℕ} (hu : 0 < u) : parentNode u < u := by
  rw [parentNode_apply]; omega

/-- Every odd node index $u$ is the left child of its parent $\mathrm{parent}(u)$. -/
lemma leftChild_parentNode_of_odd {u : ℕ} (hodd : u % 2 = 1) :
    leftChild (parentNode u) = u := by
  rw [leftChild_apply, parentNode_apply]; omega

/-- Every positive even node index $u > 0$ is the right child of its parent
$\mathrm{parent}(u)$. -/
lemma rightChild_parentNode_of_even {u : ℕ} (hu : 0 < u) (heven : u % 2 = 0) :
    rightChild (parentNode u) = u := by
  rw [rightChild_apply, parentNode_apply]; omega

/-- Every positive node index $u > 0$ is either the left child or the right child of
$\mathrm{parent}(u)$. -/
lemma eq_leftChild_or_rightChild_parentNode {u : ℕ} (hu : 0 < u) :
    u = leftChild (parentNode u) ∨ u = rightChild (parentNode u) := by
  rcases Nat.mod_two_eq_zero_or_one u with heven | hodd
  · exact Or.inr (rightChild_parentNode_of_even hu heven).symm
  · exact Or.inl (leftChild_parentNode_of_odd hodd).symm

/-- If $u \in \mathcal{B}(d + 1)$, then its parent $\mathrm{parent}(u)$ belongs to
$\mathcal{B}(d)$. -/
lemma parentNode_mem_level {d u : ℕ} (hu : u ∈ levelBranchNodes (d + 1)) :
    parentNode u ∈ levelBranchNodes d := by
  simp only [mem_levelNodes, parentNode_apply, pow_succ] at hu ⊢
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

/-- In a complete binary tree of depth $D$, $|\mathcal{D}_D| = D + 1$. -/
@[simp]
lemma card_treeLevels (D : ℕ) : (treeLevels D).card = D + 1 := Nat.card_Iic D

/-- In a complete binary tree of depth $D$, $|\mathcal{D}'_D| = D$. -/
@[simp]
lemma card_branchLevels (D : ℕ) : (branchLevels D).card = D := Finset.card_range D

/-- In a complete binary tree of depth $D$, $|\mathcal{B}_D| = 2^D - 1$. -/
@[simp]
lemma card_branchNodes (D : ℕ) : (branchNodes D).card = 2 ^ D - 1 :=
  Finset.card_range (2 ^ D - 1)

/-- In a complete binary tree of depth $D$, $|\mathcal{L}_D| = 2^D$. -/
@[simp]
lemma card_leafNodes (D : ℕ) : (leafNodes D).card = 2 ^ D := by
  rw [leafNodes_def, Nat.card_Ico, pow_succ]
  have hpow : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  omega

/-- In a complete binary tree of depth $D$, $|\mathcal{T}_D| = 2^{D+1} - 1$. -/
@[simp]
lemma card_allTreeNodes (D : ℕ) : (allTreeNodes D).card = 2 ^ (D + 1) - 1 :=
  Finset.card_range (2 ^ (D + 1) - 1)

/-- At level $d$ of a complete binary tree, $|\mathcal{B}(d)| = 2^d$. -/
@[simp]
lemma card_levelNodes (d : ℕ) : (levelBranchNodes d).card = 2 ^ d := card_leafNodes d

/-- In a complete binary tree of depth $D$, $|\mathcal{B}'_D| = 2^{D-1} - 1$. -/
@[simp]
lemma card_nonLeafAdj (D : ℕ) : (nonLeafAdjBranchNodes D).card = 2 ^ (D - 1) - 1 :=
  Finset.card_range (2 ^ (D - 1) - 1)

/-- When $D > 0$, the number of leaf-adjacent branch nodes is $|\mathcal{B}''_D| = 2^{D-1}$. -/
lemma card_leafAdj_pos {D : ℕ} (hD : 0 < D) :
    (leafAdjBranchNodes D).card = 2 ^ (D - 1) := by
  rw [leafAdj_of_pos hD, card_levelNodes]

/-- The branch node set $\mathcal{B}_D$ and leaf node set $\mathcal{L}_D$ are disjoint. -/
lemma disjoint_branch (D : ℕ) : Disjoint (branchNodes D) (leafNodes D) := by
  rw [Finset.disjoint_left]
  intro t htB htL
  rw [mem_branchNodes] at htB
  rw [mem_leafNodes] at htL
  omega

/-- The union of $\mathcal{B}_D$ and $\mathcal{L}_D$ equals $\mathcal{T}_D$. -/
lemma branch_union_leaf (D : ℕ) : branchNodes D ∪ leafNodes D = allTreeNodes D := by
  ext t
  simp only [Finset.mem_union, mem_branchNodes, mem_leafNodes, mem_allTreeNodes, pow_succ]
  omega

/-- Every branch node in $\mathcal{B}_D$ belongs to $\mathcal{T}_D$. -/
lemma branch_subset_all (D : ℕ) : branchNodes D ⊆ allTreeNodes D := by
  rw [← branch_union_leaf D]; exact Finset.subset_union_left

/-- Every leaf node in $\mathcal{L}_D$ belongs to $\mathcal{T}_D$. -/
lemma leaf_subset_all (D : ℕ) : leafNodes D ⊆ allTreeNodes D := by
  rw [← branch_union_leaf D]; exact Finset.subset_union_right

/-- The union of level node sets $\mathcal{B}(d)$ over $d < n$ equals
$\{t \in \mathbb{N} \mid t < 2^n - 1\}$. -/
lemma biUnion_range (n : ℕ) :
    (Finset.range n).biUnion levelBranchNodes = Finset.range (2 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    ext t
    simp only [Finset.mem_union, mem_levelNodes, Finset.mem_range, pow_succ]
    omega

/-- The branch nodes decompose as $\mathcal{B}_D = \bigcup_{d < D} \mathcal{B}(d)$. -/
lemma biUnion_levels (D : ℕ) :
    (branchLevels D).biUnion levelBranchNodes = branchNodes D := biUnion_range D

/-- The non-leaf-adjacent branch nodes decompose as
$\mathcal{B}'_D = \bigcup_{d < D - 1} \mathcal{B}(d)$. -/
lemma biUnion_sub_one (D : ℕ) :
    (Finset.range (D - 1)).biUnion levelBranchNodes = nonLeafAdjBranchNodes D :=
  biUnion_range (D - 1)

/-- The sets $\mathcal{B}'_D$ and $\mathcal{B}''_D$ are disjoint. -/
lemma disjoint_adj_parts (D : ℕ) :
    Disjoint (nonLeafAdjBranchNodes D) (leafAdjBranchNodes D) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  rw [mem_nonLeafAdj] at ht1
  rw [mem_leafAdj] at ht2
  omega

/-- The branch nodes $\mathcal{B}_D$ partition into $\mathcal{B}'_D \cup \mathcal{B}''_D$. -/
lemma union_adj_parts (D : ℕ) :
    nonLeafAdjBranchNodes D ∪ leafAdjBranchNodes D = branchNodes D := by
  ext t
  simp only [Finset.mem_union, mem_nonLeafAdj, mem_leafAdj, mem_branchNodes]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · have hpow : 2 ^ (D - 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Every non-leaf-adjacent branch node in $\mathcal{B}'_D$ belongs to $\mathcal{B}_D$. -/
lemma nonLeafAdj_subset (D : ℕ) : nonLeafAdjBranchNodes D ⊆ branchNodes D := by
  rw [← union_adj_parts D]; exact Finset.subset_union_left

/-- Every leaf-adjacent branch node in $\mathcal{B}''_D$ belongs to $\mathcal{B}_D$. -/
lemma leafAdj_subset (D : ℕ) : leafAdjBranchNodes D ⊆ branchNodes D := by
  rw [← union_adj_parts D]; exact Finset.subset_union_right

/-- For every branching level $d < D$, $\mathcal{B}(d) \subseteq \mathcal{B}_D$. -/
lemma levelNodes_subset {D d : ℕ} (hd : d < D) : levelBranchNodes d ⊆ branchNodes D := by
  rw [← biUnion_levels D]
  exact Finset.subset_biUnion_of_mem levelBranchNodes (mem_branchLevels.mpr hd)

/-- At level $D$, the level node set $\mathcal{B}(D)$ coincides with $\mathcal{L}_D$. -/
lemma levelNodes_eq_leaf (D : ℕ) : levelBranchNodes D = leafNodes D := rfl

/-- Distinct depth levels $d_1 \ne d_2$ have disjoint node sets $\mathcal{B}(d_1)$ and
$\mathcal{B}(d_2)$. -/
lemma disjoint_levels {d₁ d₂ : ℕ} (h : d₁ ≠ d₂) :
    Disjoint (levelBranchNodes d₁) (levelBranchNodes d₂) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  rw [mem_levelNodes] at ht1 ht2
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · have hpow : 2 ^ (d₁ + 1) ≤ 2 ^ d₂ := Nat.pow_le_pow_right (by omega) hlt
    omega
  · have hpow : 2 ^ (d₂ + 1) ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by omega) hgt
    omega

/-- If $t \in \mathcal{B}(d)$, then its left child $2t + 1$ belongs to $\mathcal{B}(d + 1)$. -/
lemma left_mem_level {d t : ℕ} (ht : t ∈ levelBranchNodes d) :
    leftChild t ∈ levelBranchNodes (d + 1) := by
  simp only [mem_levelNodes, leftChild_apply, pow_succ] at ht ⊢
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

/-- If $t \in \mathcal{B}(d)$, then its right child $2t + 2$ belongs to $\mathcal{B}(d + 1)$. -/
lemma right_mem_level {d t : ℕ} (ht : t ∈ levelBranchNodes d) :
    rightChild t ∈ levelBranchNodes (d + 1) := by
  simp only [mem_levelNodes, rightChild_apply, pow_succ] at ht ⊢
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

/-- If $t \in \mathcal{B}'_D$, its left child $2t + 1$ belongs to $\mathcal{B}_D$. -/
lemma left_mem_branch {D t : ℕ} (ht : t ∈ nonLeafAdjBranchNodes D) :
    leftChild t ∈ branchNodes D := by
  rcases Finset.mem_biUnion.mp (biUnion_sub_one D ▸ ht) with ⟨d, hd, htd⟩
  exact levelNodes_subset (by simp only [Finset.mem_range] at hd; omega) (left_mem_level htd)

/-- If $t \in \mathcal{B}'_D$, its right child $2t + 2$ belongs to $\mathcal{B}_D$. -/
lemma right_mem_branch {D t : ℕ} (ht : t ∈ nonLeafAdjBranchNodes D) :
    rightChild t ∈ branchNodes D := by
  rcases Finset.mem_biUnion.mp (biUnion_sub_one D ▸ ht) with ⟨d, hd, htd⟩
  exact levelNodes_subset (by simp only [Finset.mem_range] at hd; omega) (right_mem_level htd)

private lemma mem_level_sub_one_of_mem_leafAdj {D t : ℕ} (ht : t ∈ leafAdjBranchNodes D) :
    0 < D ∧ t ∈ levelBranchNodes (D - 1) := by
  have hD : 0 < D := (mem_leafAdj.mp ht).1
  exact ⟨hD, leafAdj_of_pos hD ▸ ht⟩

/-- If $t \in \mathcal{B}''_D$, its left child $2t + 1$ belongs to $\mathcal{L}_D$. -/
lemma left_mem_leaves {D t : ℕ} (ht : t ∈ leafAdjBranchNodes D) :
    leftChild t ∈ leafNodes D := by
  obtain ⟨hD, hmem⟩ := mem_level_sub_one_of_mem_leafAdj ht
  simpa only [Nat.sub_add_cancel hD, levelNodes_eq_leaf] using left_mem_level hmem

/-- If $t \in \mathcal{B}''_D$, its right child $2t + 2$ belongs to $\mathcal{L}_D$. -/
lemma right_mem_leaves {D t : ℕ} (ht : t ∈ leafAdjBranchNodes D) :
    rightChild t ∈ leafNodes D := by
  obtain ⟨hD, hmem⟩ := mem_level_sub_one_of_mem_leafAdj ht
  simpa only [Nat.sub_add_cancel hD, levelNodes_eq_leaf] using right_mem_level hmem

/-- The root node $0$ belongs to $\mathcal{B}_D$ if and only if $D > 0$. -/
lemma zero_mem_branch {D : ℕ} : 0 ∈ branchNodes D ↔ 0 < D := by
  rcases D with _ | D
  · simp
  · simp only [mem_branchNodes, pow_succ, Nat.zero_lt_succ, iff_true]
    have hpow : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    omega

/-- At level $0$, the node set $\mathcal{B}(0)$ consists solely of the root node $0$. -/
lemma levelNodes_zero : levelBranchNodes 0 = {0} := by
  ext t; simp only [mem_levelNodes, Finset.mem_singleton]; omega

/-- For every depth $D \in \mathbb{N}$, the leaf node set $\mathcal{L}_D$ is nonempty. -/
lemma leafNodes_nonempty (D : ℕ) : (leafNodes D).Nonempty := by
  rw [← Finset.card_pos, card_leafNodes]; exact Nat.two_pow_pos D

end BreadthFirstTreeIndexing

section SubtreeLeavesAndDepth

/-- The set of descendant nodes at relative depth $k$ in the binary subtree rooted at node $t$,
defined recursively by $\mathcal{L}^{(0)}(t) = \{t\}$ and
$\mathcal{L}^{(k + 1)}(t) = \mathcal{L}^{(k)}(\mathrm{left}(t)) \cup
\mathcal{L}^{(k)}(\mathrm{right}(t))$. -/
def subtreeLeaves : ℕ → ℕ → Finset ℕ
  | 0, t => {t}
  | k + 1, t => subtreeLeaves k (leftChild t) ∪ subtreeLeaves k (rightChild t)

/-- At relative depth $0$, $\mathcal{L}^{(0)}(t) = \{t\}$. -/
@[simp, grind =]
lemma subtreeLeaves_zero (t : ℕ) : subtreeLeaves 0 t = {t} := rfl

/-- Unfolding one step of $\mathcal{L}^{(k + 1)}(t)$ into the union over left and right children. -/
@[simp, grind =]
lemma subtreeLeaves_succ (k t : ℕ) :
    subtreeLeaves (k + 1) t = subtreeLeaves k (leftChild t) ∪ subtreeLeaves k (rightChild t) := rfl

/-- Closed-form dyadic interval characterization of $\mathcal{L}^{(k)}(t)$:
$\mathcal{L}^{(k)}(t) = \{x \in \mathbb{N} \mid (t + 1)2^k - 1 \le x < (t + 2)2^k - 1\}$. -/
lemma subtree_eq_Ico (k t : ℕ) :
    subtreeLeaves k t = Finset.Ico ((t + 1) * 2 ^ k - 1) ((t + 2) * 2 ^ k - 1) := by
  induction k generalizing t with
  | zero =>
    ext x
    simp only [subtreeLeaves_zero, Finset.mem_singleton, pow_zero, mul_one,
      Nat.add_sub_cancel, Finset.mem_Ico]
    omega
  | succ k ih =>
    rw [subtreeLeaves_succ, ih (leftChild t), ih (rightChild t)]
    ext x
    simp only [Finset.mem_union, Finset.mem_Ico, leftChild_apply, rightChild_apply]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h1 : (2 * t + 1 + 1) * 2 ^ k = (t + 1) * 2 ^ (k + 1) := by ring
    have h2 : (2 * t + 1 + 2) * 2 ^ k = (2 * t + 2 + 1) * 2 ^ k := by ring
    have h3 : (2 * t + 2 + 2) * 2 ^ k = (t + 2) * 2 ^ (k + 1) := by ring
    have hle1 : (t + 1) * 2 ^ (k + 1) ≤ (2 * t + 1 + 2) * 2 ^ k := by
      rw [← h1]; exact Nat.mul_le_mul_right (2 ^ k) (by omega)
    have hle2 : (2 * t + 2 + 1) * 2 ^ k ≤ (t + 2) * 2 ^ (k + 1) := by
      rw [← h3]; exact Nat.mul_le_mul_right (2 ^ k) (by omega)
    omega

/-- Step-composition identity for relative-depth descendants:
$\bigcup_{u \in \mathcal{L}^{(k_1)}(t)} \mathcal{L}^{(k_2)}(u) = \mathcal{L}^{(k_1 + k_2)}(t)$. -/
lemma biUnion_subtreeLeaves (k₁ k₂ t : ℕ) :
    (subtreeLeaves k₁ t).biUnion (subtreeLeaves k₂) = subtreeLeaves (k₁ + k₂) t := by
  induction k₁ generalizing t with
  | zero => simp only [subtreeLeaves_zero, Finset.singleton_biUnion, zero_add]
  | succ k₁ ih =>
    rw [subtreeLeaves_succ, Finset.union_biUnion, ih (leftChild t), ih (rightChild t),
      Nat.succ_add, subtreeLeaves_succ]

/-- Distinct starting nodes $t_1 \ne t_2$ have disjoint $k$-step descendant sets
$\mathcal{L}^{(k)}(t_1)$ and $\mathcal{L}^{(k)}(t_2)$. -/
lemma disjoint_subtreeLeaves {t₁ t₂ : ℕ} (k : ℕ) (hne : t₁ ≠ t₂) :
    Disjoint (subtreeLeaves k t₁) (subtreeLeaves k t₂) := by
  rw [subtree_eq_Ico, subtree_eq_Ico, Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_Ico] at hx₁ hx₂
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (t₁ + 2) * 2 ^ k ≤ (t₂ + 1) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by omega)
    omega
  · have hle : (t₂ + 2) * 2 ^ k ≤ (t₁ + 1) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by omega)
    omega

/-- For any node $t$ and relative depth $k$, $\mathcal{L}^{(k)}(\mathrm{left}(t))$ and
$\mathcal{L}^{(k)}(\mathrm{right}(t))$ are disjoint. -/
lemma disjoint_children (k t : ℕ) :
    Disjoint (subtreeLeaves k (leftChild t)) (subtreeLeaves k (rightChild t)) :=
  disjoint_subtreeLeaves k (leftChild_ne_rightChild t t)

/-- For any node $t$ and relative depth $k$, $|\mathcal{L}^{(k)}(t)| = 2^k$. -/
@[simp]
lemma card_subtreeLeaves (k t : ℕ) : (subtreeLeaves k t).card = 2 ^ k := by
  rw [subtree_eq_Ico, Nat.card_Ico]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow : 1 ≤ (t + 1) * 2 ^ k := by
    simpa only [one_mul] using Nat.mul_le_mul (by omega : 1 ≤ t + 1) hpos
  have hdiff : (t + 2) * 2 ^ k = (t + 1) * 2 ^ k + 2 ^ k := by ring
  omega

/-- Every $k$-step descendant set $\mathcal{L}^{(k)}(t)$ is nonempty. -/
lemma subtree_nonempty (k t : ℕ) : (subtreeLeaves k t).Nonempty := by
  rw [← Finset.card_pos, card_subtreeLeaves]; exact Nat.two_pow_pos k

/-- The $D$-step subtree leaves of the root node $0$ coincide with $\mathcal{L}_D$. -/
lemma subtreeLeaves_root (D : ℕ) : subtreeLeaves D 0 = leafNodes D := by
  rw [subtree_eq_Ico, leafNodes_def]; congr 1 <;> ring_nf

/-- If $t \in \mathcal{B}(d)$ and $d + k = D$, then $\mathcal{L}^{(k)}(t) \subseteq
\mathcal{L}_D$. -/
lemma subtree_subset {D d k t : ℕ} (ht : t ∈ levelBranchNodes d)
    (hk : d + k = D) : subtreeLeaves k t ⊆ leafNodes D := by
  intro x hx
  rw [subtree_eq_Ico, Finset.mem_Ico] at hx
  rw [mem_levelNodes] at ht
  rw [mem_leafNodes]
  subst hk
  have hpow_d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hpow_k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlow : 2 ^ (d + k) ≤ (t + 1) * 2 ^ k := by
    rw [pow_add]; exact Nat.mul_le_mul_right (2 ^ k) (by omega)
  have hhigh : (t + 2) * 2 ^ k ≤ 2 ^ (d + k + 1) := by
    have h1 : d + k + 1 = (d + 1) + k := by omega
    rw [h1, pow_add]; exact Nat.mul_le_mul_right (2 ^ k) (by omega)
  omega

/-- The logarithmic depth level $\mathrm{depth}(t) = \lfloor \log_2(t + 1) \rfloor$ of node $t$ in
a breadth-first indexed binary tree. -/
def nodeDepth (t : ℕ) : ℕ := Nat.log 2 (t + 1)

/-- Definitional equality for `nodeDepth`. -/
lemma nodeDepth_def : nodeDepth = fun t ↦ Nat.log 2 (t + 1) := rfl

/-- Unfolding formula for logarithmic node depth:
$\mathrm{depth}(t) = \lfloor \log_2(t + 1) \rfloor$. -/
@[grind =]
lemma nodeDepth_apply (t : ℕ) : nodeDepth t = Nat.log 2 (t + 1) := rfl

/-- The root node $0$ has depth $\mathrm{depth}(0) = 0$. -/
@[simp, grind =]
lemma nodeDepth_zero : nodeDepth 0 = 0 := rfl

/-- Every node $t \in \mathbb{N}$ belongs to $\mathcal{B}(\mathrm{depth}(t))$. -/
lemma mem_level_depth (t : ℕ) : t ∈ levelBranchNodes (nodeDepth t) := by
  rw [mem_levelNodes]
  have hlow : 2 ^ nodeDepth t ≤ t + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhigh : t + 1 < 2 ^ (nodeDepth t + 1) := Nat.lt_pow_succ_log_self (by omega) (t + 1)
  omega

/-- For any node $t \in \mathcal{B}(d)$, its logarithmic depth is $\mathrm{depth}(t) = d$. -/
lemma nodeDepth_eq_level {d t : ℕ} (ht : t ∈ levelBranchNodes d) : nodeDepth t = d := by
  have ht' := mem_level_depth t
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_levels hne) ht' ht

/-- A node $t$ belongs to $\mathcal{B}(d)$ if and only if $\mathrm{depth}(t) = d$. -/
lemma mem_level_iff {d t : ℕ} : t ∈ levelBranchNodes d ↔ nodeDepth t = d :=
  ⟨nodeDepth_eq_level, fun h ↦ h ▸ mem_level_depth t⟩

/-- The left child $\mathrm{left}(t) = 2t + 1$ has depth $\mathrm{depth}(t) + 1$. -/
@[grind =]
lemma depth_leftChild (t : ℕ) : nodeDepth (leftChild t) = nodeDepth t + 1 :=
  nodeDepth_eq_level (left_mem_level (mem_level_depth t))

/-- Arithmetic form of left-child depth: $\mathrm{depth}(2t + 1) = \mathrm{depth}(t) + 1$. -/
@[simp, grind =]
lemma nodeDepth_odd (t : ℕ) : nodeDepth (2 * t + 1) = nodeDepth t + 1 := depth_leftChild t

/-- The right child $\mathrm{right}(t) = 2t + 2$ has depth $\mathrm{depth}(t) + 1$. -/
@[grind =]
lemma depth_rightChild (t : ℕ) : nodeDepth (rightChild t) = nodeDepth t + 1 :=
  nodeDepth_eq_level (right_mem_level (mem_level_depth t))

/-- Arithmetic form of right-child depth: $\mathrm{depth}(2t + 2) = \mathrm{depth}(t) + 1$. -/
@[simp, grind =]
lemma nodeDepth_even (t : ℕ) : nodeDepth (2 * t + 2) = nodeDepth t + 1 := depth_rightChild t

/-- For every positive node index $u > 0$,
$\mathrm{depth}(\mathrm{parent}(u)) + 1 = \mathrm{depth}(u)$. -/
lemma nodeDepth_parentNode_add_one {u : ℕ} (hu : 0 < u) :
    nodeDepth (parentNode u) + 1 = nodeDepth u := by
  rcases eq_leftChild_or_rightChild_parentNode hu with h | h
  · conv_rhs => rw [h]
    exact (depth_leftChild (parentNode u)).symm
  · conv_rhs => rw [h]
    exact (depth_rightChild (parentNode u)).symm

/-- A node $t$ belongs to $\mathcal{B}_D$ if and only if $\mathrm{depth}(t) < D$. -/
lemma mem_branch_iff_lt {D t : ℕ} : t ∈ branchNodes D ↔ nodeDepth t < D := by
  rw [← biUnion_levels D, Finset.mem_biUnion]
  exact ⟨fun ⟨d, hd, htd⟩ ↦ nodeDepth_eq_level htd ▸ mem_branchLevels.mp hd,
    fun hlt ↦ ⟨nodeDepth t, mem_branchLevels.mpr hlt, mem_level_depth t⟩⟩

/-- A node $\ell$ belongs to $\mathcal{L}_D$ if and only if $\mathrm{depth}(\ell) = D$. -/
lemma mem_leafNodes_iff_nodeDepth {D ℓ : ℕ} : ℓ ∈ leafNodes D ↔ nodeDepth ℓ = D := by
  rw [← levelNodes_eq_leaf, mem_level_iff]

/-- A node $t$ belongs to $\mathcal{T}_D$ if and only if $\mathrm{depth}(t) \le D$. -/
lemma mem_allTreeNodes_iff_nodeDepth {D t : ℕ} : t ∈ allTreeNodes D ↔ nodeDepth t ≤ D := by
  rw [← branch_union_leaf, Finset.mem_union, mem_branch_iff_lt, mem_leafNodes_iff_nodeDepth]
  omega

/-- Every branch node $t \in \mathcal{B}_D$ has depth strictly less than $D$. -/
lemma nodeDepth_lt {D t : ℕ} (ht : t ∈ branchNodes D) : nodeDepth t < D :=
  mem_branch_iff_lt.mp ht

/-- Every non-leaf-adjacent branch node $t \in \mathcal{B}'_D$ satisfies
$\mathrm{depth}(t) < D - 1$. -/
lemma nodeDepth_lt_sub {D t : ℕ} (ht : t ∈ nonLeafAdjBranchNodes D) : nodeDepth t < D - 1 := by
  rw [← biUnion_sub_one D, Finset.mem_biUnion] at ht
  rcases ht with ⟨d, hd, htd⟩
  rw [Finset.mem_range] at hd
  rwa [nodeDepth_eq_level htd]

/-- Every leaf-adjacent branch node $t \in \mathcal{B}''_D$ satisfies
$\mathrm{depth}(t) = D - 1$. -/
lemma nodeDepth_eq_sub {D t : ℕ} (ht : t ∈ leafAdjBranchNodes D) : nodeDepth t = D - 1 :=
  nodeDepth_eq_level (leafAdj_of_pos (mem_leafAdj.mp ht).1 ▸ ht)

/-- The set of sub-leaves $\mathcal{S}_D(t) = \mathcal{L}^{(D - \mathrm{depth}(t))}(t)$ in a tree
of depth $D$ rooted at node $t$. -/
def subLeaves (D t : ℕ) : Finset ℕ := subtreeLeaves (D - nodeDepth t) t

/-- Definitional equality for `subLeaves`. -/
lemma subLeaves_def : subLeaves = fun D t ↦ subtreeLeaves (D - nodeDepth t) t := rfl

/-- Unfolding formula for the terminal sub-leaf set $\mathcal{S}_D(t)$. -/
@[grind =]
lemma subLeaves_apply (D t : ℕ) : subLeaves D t = subtreeLeaves (D - nodeDepth t) t := rfl

/-- The set of left sub-leaves
$\mathcal{S}_{L,D}(t) = \mathcal{L}^{(D - 1 - \mathrm{depth}(t))}(\mathrm{left}(t))$ at tree depth
$D$. -/
def leftSubLeaves (D t : ℕ) : Finset ℕ := subtreeLeaves (D - 1 - nodeDepth t) (leftChild t)

/-- Definitional equality for `leftSubLeaves`. -/
lemma leftSubLeaves_def :
    leftSubLeaves = fun D t ↦ subtreeLeaves (D - 1 - nodeDepth t) (leftChild t) := rfl

/-- Unfolding formula for the left sub-leaf set $\mathcal{S}_{L,D}(t)$. -/
@[grind =]
lemma leftSubLeaves_apply (D t : ℕ) :
    leftSubLeaves D t = subtreeLeaves (D - 1 - nodeDepth t) (leftChild t) := rfl

/-- The set of right sub-leaves
$\mathcal{S}_{R,D}(t) = \mathcal{L}^{(D - 1 - \mathrm{depth}(t))}(\mathrm{right}(t))$ at tree depth
$D$. -/
def rightSubLeaves (D t : ℕ) : Finset ℕ := subtreeLeaves (D - 1 - nodeDepth t) (rightChild t)

/-- Definitional equality for `rightSubLeaves`. -/
lemma rightSubLeaves_def :
    rightSubLeaves = fun D t ↦ subtreeLeaves (D - 1 - nodeDepth t) (rightChild t) := rfl

/-- Unfolding formula for the right sub-leaf set $\mathcal{S}_{R,D}(t)$. -/
@[grind =]
lemma rightSubLeaves_apply (D t : ℕ) :
    rightSubLeaves D t = subtreeLeaves (D - 1 - nodeDepth t) (rightChild t) := rfl

/-- Cardinality of $\mathcal{S}_D(t)$: $|\mathcal{S}_D(t)| = 2^{D - \mathrm{depth}(t)}$. -/
@[simp]
lemma card_subLeaves (D t : ℕ) : (subLeaves D t).card = 2 ^ (D - nodeDepth t) :=
  card_subtreeLeaves _ _

/-- Cardinality of $\mathcal{S}_{L,D}(t)$:
$|\mathcal{S}_{L,D}(t)| = 2^{D - 1 - \mathrm{depth}(t)}$. -/
@[simp]
lemma card_leftSubLeaves (D t : ℕ) : (leftSubLeaves D t).card = 2 ^ (D - 1 - nodeDepth t) :=
  card_subtreeLeaves _ _

/-- Cardinality of $\mathcal{S}_{R,D}(t)$:
$|\mathcal{S}_{R,D}(t)| = 2^{D - 1 - \mathrm{depth}(t)}$. -/
@[simp]
lemma card_rightSubLeaves (D t : ℕ) : (rightSubLeaves D t).card = 2 ^ (D - 1 - nodeDepth t) :=
  card_subtreeLeaves _ _

/-- For every branch node $t \in \mathcal{B}_D$,
$\mathcal{S}_{L,D}(t) \cup \mathcal{S}_{R,D}(t) = \mathcal{S}_D(t)$. -/
lemma union_subLeaves {D t : ℕ} (ht : t ∈ branchNodes D) :
    leftSubLeaves D t ∪ rightSubLeaves D t = subLeaves D t := by
  have hlt : nodeDepth t < D := nodeDepth_lt ht
  have hstep : D - nodeDepth t = (D - 1 - nodeDepth t) + 1 := by omega
  rw [subLeaves_apply, leftSubLeaves_apply, rightSubLeaves_apply, hstep, subtreeLeaves_succ]

/-- For every depth $D$ and node $t$, $\mathcal{S}_{L,D}(t)$ and $\mathcal{S}_{R,D}(t)$ are
disjoint. -/
lemma disjoint_subLeaves (D t : ℕ) : Disjoint (leftSubLeaves D t) (rightSubLeaves D t) :=
  disjoint_children (D - 1 - nodeDepth t) t

/-- For every branch node $t \in \mathcal{B}_D$, $\mathcal{S}_D(t) \subseteq \mathcal{L}_D$. -/
lemma subLeaves_subset {D t : ℕ} (ht : t ∈ branchNodes D) : subLeaves D t ⊆ leafNodes D := by
  have hlt : nodeDepth t < D := nodeDepth_lt ht
  exact subtree_subset (mem_level_depth t) (by omega)

/-- For every branch node $t \in \mathcal{B}_D$,
$\mathcal{S}_{L,D}(t) \subseteq \mathcal{L}_D$. -/
lemma leftSub_subset {D t : ℕ} (ht : t ∈ branchNodes D) : leftSubLeaves D t ⊆ leafNodes D :=
  Finset.subset_union_left.trans (union_subLeaves ht ▸ subLeaves_subset ht)

/-- For every branch node $t \in \mathcal{B}_D$,
$\mathcal{S}_{R,D}(t) \subseteq \mathcal{L}_D$. -/
lemma rightSub_subset {D t : ℕ} (ht : t ∈ branchNodes D) : rightSubLeaves D t ⊆ leafNodes D :=
  Finset.subset_union_right.trans (union_subLeaves ht ▸ subLeaves_subset ht)

/-- At the root node $t = 0$, $\mathcal{S}_D(0) = \mathcal{L}_D$. -/
@[simp]
lemma subLeaves_zero (D : ℕ) : subLeaves D 0 = leafNodes D := by
  rw [subLeaves_apply, nodeDepth_zero, Nat.sub_zero, subtreeLeaves_root]

/-- When $D > 0$, $\mathcal{S}_{L,D}(0) \cup \mathcal{S}_{R,D}(0) = \mathcal{L}_D$. -/
lemma subLeaves_zero_eq {D : ℕ} (hD : 0 < D) :
    leftSubLeaves D 0 ∪ rightSubLeaves D 0 = leafNodes D := by
  rw [union_subLeaves (zero_mem_branch.mpr hD), subLeaves_zero]

/-- For every leaf node $\ell \in \mathcal{L}_D$, $\mathcal{S}_D(\ell) = \{\ell\}$. -/
lemma subLeaves_of_mem_leafNodes {D ℓ : ℕ} (hℓ : ℓ ∈ leafNodes D) : subLeaves D ℓ = {ℓ} := by
  rw [subLeaves_apply, mem_leafNodes_iff_nodeDepth.mp hℓ, Nat.sub_self, subtreeLeaves_zero]

/-- For every depth $D$ and node $t$,
$\mathcal{S}_{L,D}(t) = \mathcal{S}_D(\mathrm{left}(t))$. -/
lemma leftSubLeaves_eq (D t : ℕ) : leftSubLeaves D t = subLeaves D (leftChild t) := by
  rw [leftSubLeaves_apply, subLeaves_apply, depth_leftChild, Nat.sub_right_comm, Nat.sub_sub]

/-- For every depth $D$ and node $t$,
$\mathcal{S}_{R,D}(t) = \mathcal{S}_D(\mathrm{right}(t))$. -/
lemma rightSubLeaves_eq (D t : ℕ) : rightSubLeaves D t = subLeaves D (rightChild t) := by
  rw [rightSubLeaves_apply, subLeaves_apply, depth_rightChild, Nat.sub_right_comm, Nat.sub_sub]

/-- Parenting decomposition for $t \in \mathcal{B}'_D$:
$\mathcal{S}_{L,D}(t) = \mathcal{S}_{L,D}(\mathrm{left}(t)) \cup
\mathcal{S}_{R,D}(\mathrm{left}(t))$. -/
lemma leftSub_eq_union {D t : ℕ} (ht : t ∈ nonLeafAdjBranchNodes D) :
    leftSubLeaves D t = leftSubLeaves D (leftChild t) ∪ rightSubLeaves D (leftChild t) := by
  rw [leftSubLeaves_eq, union_subLeaves (left_mem_branch ht)]

/-- Parenting decomposition for $t \in \mathcal{B}'_D$:
$\mathcal{S}_{R,D}(t) = \mathcal{S}_{L,D}(\mathrm{right}(t)) \cup
\mathcal{S}_{R,D}(\mathrm{right}(t))$. -/
lemma rightSub_eq_union {D t : ℕ} (ht : t ∈ nonLeafAdjBranchNodes D) :
    rightSubLeaves D t = leftSubLeaves D (rightChild t) ∪ rightSubLeaves D (rightChild t) := by
  rw [rightSubLeaves_eq, union_subLeaves (right_mem_branch ht)]

/-- For $t \in \mathcal{B}''_D$, $\mathcal{S}_{L,D}(t) = \{\mathrm{left}(t)\}$. -/
lemma leftSub_singleton {D t : ℕ} (ht : t ∈ leafAdjBranchNodes D) :
    leftSubLeaves D t = {leftChild t} := by
  rw [leftSubLeaves_apply, nodeDepth_eq_sub ht, Nat.sub_self, subtreeLeaves_zero]

/-- For $t \in \mathcal{B}''_D$, $\mathcal{S}_{R,D}(t) = \{\mathrm{right}(t)\}$. -/
lemma rightSub_singleton {D t : ℕ} (ht : t ∈ leafAdjBranchNodes D) :
    rightSubLeaves D t = {rightChild t} := by
  rw [rightSubLeaves_apply, nodeDepth_eq_sub ht, Nat.sub_self, subtreeLeaves_zero]

/-- At depth $D = 3$, $\mathcal{B}'_3 = \mathcal{B}(0) \cup \mathcal{B}(1)$. -/
lemma nonLeafAdj_three : nonLeafAdjBranchNodes 3 = levelBranchNodes 0 ∪ levelBranchNodes 1 := by
  ext t; simp only [mem_nonLeafAdj, Finset.mem_union, mem_levelNodes]; omega

/-- At depth $D = 3$, $\mathcal{B}''_3 = \mathcal{B}(2)$. -/
lemma leafAdj_three : leafAdjBranchNodes 3 = levelBranchNodes 2 := leafAdj_of_pos (by omega)

/-- At depth $D = 3$, $\mathcal{S}_{L,3}(1) = \{7, 8\}$. -/
lemma leftSub_one : leftSubLeaves 3 1 = Finset.Ico 7 9 := by
  have h1 : (1 : ℕ) ∈ levelBranchNodes 1 := by rw [mem_levelNodes]; omega
  rw [leftSubLeaves_apply, nodeDepth_eq_level h1, subtree_eq_Ico]
  rfl

/-- At depth $D = 3$, $\mathcal{S}_{L,3}(4) = \{9\}$. -/
lemma leftSub_four : leftSubLeaves 3 4 = {9} :=
  leftSub_singleton (by rw [mem_leafAdj]; omega)

/-- At depth $D = 3$, $\mathcal{S}_{R,3}(4) = \{10\}$. -/
lemma rightSub_four : rightSubLeaves 3 4 = {10} :=
  rightSub_singleton (by rw [mem_leafAdj]; omega)

/-- At depth $D = 3$, $\mathcal{S}_{R,3}(0) = \{11, 12, 13, 14\}$. -/
lemma rightSub_zero : rightSubLeaves 3 0 = Finset.Ico 11 15 := by
  rw [rightSubLeaves_apply, nodeDepth_zero, subtree_eq_Ico]; rfl

end SubtreeLeavesAndDepth

section LeafClassLabelRing

variable {R : Type*} [Ring R]

/-- Canonical parity-alternating binary class label $c_\ell \in \{-1, 1\} \subseteq R$ for a leaf
index $\ell \in \mathbb{N}$ in a ring $R$, assigning $-1$ to odd indices and $1$ to even
indices. -/
def leafClassLabel (ℓ : ℕ) : R := if ℓ % 2 = 1 then -1 else 1

/-- Definitional equality for `leafClassLabel`. -/
lemma leafClassLabel_def : (leafClassLabel : ℕ → R) = fun ℓ ↦ if ℓ % 2 = 1 then -1 else 1 := rfl

/-- Unfolding formula for the alternating binary leaf class label $c_\ell$ in a ring $R$. -/
@[grind =]
lemma leafClassLabel_apply (ℓ : ℕ) : (leafClassLabel ℓ : R) = if ℓ % 2 = 1 then -1 else 1 := rfl

/-- Leaf index $0$ has alternating binary class label $c_0 = 1$ in $R$. -/
@[simp, grind =]
lemma leafClassLabel_zero : (leafClassLabel 0 : R) = 1 := rfl

/-- Leaf index $1$ has alternating binary class label $c_1 = -1$ in $R$. -/
@[simp, grind =]
lemma leafClassLabel_one : (leafClassLabel 1 : R) = -1 := rfl

/-- Any numeral leaf index $n \ge 2$ evaluates its alternating binary class label $c_n \in R$ by
parity. -/
@[simp]
lemma leafClassLabel_ofNat (n : ℕ) [inst : n.AtLeastTwo] :
    (leafClassLabel ofNat(n) : R) = if n % 2 = 1 then -1 else 1 := by
  have : 2 ≤ n := inst.prop
  rfl

/-- Odd indices $2t + 1$ have alternating binary class label $c_{2t+1} = -1$ in $R$. -/
@[simp, grind =]
lemma leafLabel_odd (t : ℕ) : (leafClassLabel (2 * t + 1) : R) = -1 := by
  simp [leafClassLabel_apply, show (2 * t + 1) % 2 = 1 by omega]

/-- Every left child index $\mathrm{left}(t)$ has alternating binary class label $-1$ in $R$. -/
@[grind =]
lemma leafLabel_left (t : ℕ) : (leafClassLabel (leftChild t) : R) = -1 := leafLabel_odd t

/-- Positive even indices $2t + 2$ have alternating binary class label $c_{2t+2} = 1$ in $R$. -/
@[simp, grind =]
lemma leafLabel_even (t : ℕ) : (leafClassLabel (2 * t + 2) : R) = 1 := by
  simp [leafClassLabel_apply]

/-- Every right child index $\mathrm{right}(t)$ has alternating binary class label $1$ in $R$. -/
@[grind =]
lemma leafLabel_right (t : ℕ) : (leafClassLabel (rightChild t) : R) = 1 := leafLabel_even t

/-- Every alternating binary leaf class label $c_\ell \in R$ equals either $1$ or $-1$. -/
lemma leafClassLabel_or (ℓ : ℕ) :
    (leafClassLabel ℓ : R) = 1 ∨ (leafClassLabel ℓ : R) = -1 := by
  rw [leafClassLabel_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The square of any alternating binary leaf class label $c_\ell$ in a ring $R$ equals $1$. -/
@[simp]
lemma sq_leafClassLabel (ℓ : ℕ) : (leafClassLabel ℓ : R) ^ 2 = 1 := by
  rcases leafClassLabel_or (R := R) ℓ with h | h <;> rw [h] <;> simp

/-- Multiplying any alternating binary leaf class label $c_\ell$ by itself in a ring $R$ yields
$1$. -/
@[simp]
lemma leafLabel_mul_self (ℓ : ℕ) : (leafClassLabel ℓ : R) * leafClassLabel ℓ = 1 := by
  rcases leafClassLabel_or (R := R) ℓ with h | h <;> rw [h] <;> simp

end LeafClassLabelRing

section LeafClassLabelOrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- In any linearly ordered ring $R$, $|c_\ell| = 1$ for every $\ell \in \mathbb{N}$. -/
@[simp]
lemma abs_leafClassLabel (ℓ : ℕ) : |(leafClassLabel ℓ : R)| = 1 := by
  rcases leafClassLabel_or (R := R) ℓ with h | h <;> rw [h] <;> simp

/-- In any nontrivial linearly ordered ring $R$, sibling children have distinct alternating binary
leaf class labels: $c_{\mathrm{left}(t)} \ne c_{\mathrm{right}(t)}$. -/
lemma leafLabel_left_ne_right [Nontrivial R] (t : ℕ) :
    (leafClassLabel (leftChild t) : R) ≠ leafClassLabel (rightChild t) := by
  rw [leafLabel_left, leafLabel_right]
  exact (neg_one_lt_zero.trans zero_lt_one).ne

end LeafClassLabelOrderedRing

end BinaryDecisionTree
