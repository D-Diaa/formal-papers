module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Deterministic Query Decision Trees and Distributional Query Cost

This module establishes the foundational definitions and basic structural lemmas for deterministic
query decision trees and Yao's randomized and distributional query complexity models:
1. Deterministic decision trees `QueryComplexity.DTree`, oracle evaluation
   `QueryComplexity.DTree.eval`, path query cost `QueryComplexity.DTree.cost`, worst-case tree depth
   `QueryComplexity.DTree.depth`, total leaf count `QueryComplexity.DTree.numLeaves`, leaf output
   multiset `QueryComplexity.DTree.leafMultiset`, and single-query dictator trees
   `QueryComplexity.DTree.dictator`.
2. Finite probability weight vectors `QueryComplexity.IsProbVec`, point-mass distributions
   `QueryComplexity.isProbVec_single`, uniform distributions `QueryComplexity.isProbVec_unif`,
   the standard simplex characterization `QueryComplexity.isProbVec_iff_mem_stdSimplex`, and
   nontrivial positive and negative separation witnesses.
3. Bilinear randomized and distributional cost functionals (`QueryComplexity.expectedCost`,
   `QueryComplexity.worstCaseExpectedCost`, `QueryComplexity.distCost`,
   `QueryComplexity.minDistCost`) and their decision-tree specializations
   (`QueryComplexity.DTree.queryCost`, `QueryComplexity.DTree.queryError`).

## Main declarations

- `QueryComplexity.DTree`, `QueryComplexity.DTree.eval`, `QueryComplexity.DTree.cost`,
  `QueryComplexity.DTree.depth`, `QueryComplexity.DTree.numLeaves`,
  `QueryComplexity.DTree.leafMultiset`, `QueryComplexity.DTree.dictator`: deterministic query
  decision trees, path evaluation and cost, depth, leaf counts, and dictator trees.
- `QueryComplexity.IsProbVec`, `QueryComplexity.IsProbVec.le_one`,
  `QueryComplexity.isProbVec_single`, `QueryComplexity.isProbVec_unif`,
  `QueryComplexity.isProbVec_iff_mem_stdSimplex`, `QueryComplexity.exists_nontrivial_isProbVec`,
  `QueryComplexity.exists_nontrivial_not_isProbVec`: probability weight vectors on finite types,
  entrywise upper bounds, point-mass and uniform distributions, the bridge to
  `Convexity.StdSimplex`, and nontrivial separation witnesses.
- `QueryComplexity.expectedCost`, `QueryComplexity.worstCaseExpectedCost`,
  `QueryComplexity.distCost`, `QueryComplexity.minDistCost`, `QueryComplexity.DTree.queryCost`,
  `QueryComplexity.DTree.queryCost_apply`, `QueryComplexity.DTree.queryError`,
  `QueryComplexity.DTree.queryError_apply`: randomized expected cost, distributional cost,
  worst-case and minimum extrema, and decision-tree query cost and error tables.
-/

@[expose] public section

section DecisionTree

namespace QueryComplexity

/-- Deterministic decision tree querying indices in $I$, branching on answers in $A$, and
outputting values in $O$. -/
inductive DTree (I A O : Type*) where
  /-- Leaf node returning a constant output value $o \in O$. -/
  | leaf (o : O) : DTree I A O
  /-- Internal query node querying index $i \in I$ with branch continuation
  $k : A \to \mathcal{D}(I, A, O)$. -/
  | node (i : I) (k : A → DTree I A O) : DTree I A O

variable {I A O T X : Type*}

/-- Evaluates a deterministic decision tree $T \in \mathcal{D}(I, A, O)$ on an input oracle
$x : I \to A$. -/
def DTree.eval : DTree I A O → (I → A) → O
  | .leaf o, _ => o
  | .node i k, x => (k (x i)).eval x

/-- Definitional unfolding of `QueryComplexity.DTree.eval`. -/
lemma DTree.eval_def (tree : DTree I A O) (x : I → A) :
    tree.eval x =
      match tree with
      | .leaf o => o
      | .node i k => (k (x i)).eval x := by
  cases tree <;> rfl

/-- Evaluating a leaf node `QueryComplexity.DTree.leaf` at $o$ on any input oracle $x$ returns
$o$. -/
@[simp, grind =]
lemma DTree.eval_leaf (o : O) (x : I → A) :
    (DTree.leaf o : DTree I A O).eval x = o := rfl

/-- Evaluating an internal query node `QueryComplexity.DTree.node` at $(i, k)$ on $x$ follows
branch $k(x(i))$. -/
@[simp, grind =]
lemma DTree.eval_node (i : I) (k : A → DTree I A O) (x : I → A) :
    (DTree.node i k).eval x = (k (x i)).eval x := rfl

/-- Query cost of $T \in \mathcal{D}(I, A, O)$ along the root-to-leaf path followed by
$x : I \to A$. -/
def DTree.cost : DTree I A O → (I → A) → ℕ
  | .leaf _, _ => 0
  | .node i k, x => 1 + (k (x i)).cost x

/-- Definitional unfolding of `QueryComplexity.DTree.cost`. -/
lemma DTree.cost_def (tree : DTree I A O) (x : I → A) :
    tree.cost x =
      match tree with
      | .leaf _ => 0
      | .node i k => 1 + (k (x i)).cost x := by
  cases tree <;> rfl

/-- The path query cost of a leaf node `QueryComplexity.DTree.leaf` at $o$ is $0$. -/
@[simp, grind =]
lemma DTree.cost_leaf (o : O) (x : I → A) :
    (DTree.leaf o : DTree I A O).cost x = 0 := rfl

/-- The path query cost of an internal node `QueryComplexity.DTree.node` at $(i, k)$ on $x$ is $1$
plus the path cost of $k(x(i))$. -/
@[simp, grind =]
lemma DTree.cost_node (i : I) (k : A → DTree I A O) (x : I → A) :
    (DTree.node i k).cost x = 1 + (k (x i)).cost x := rfl

/-- Worst-case depth of $T \in \mathcal{D}(I, A, O)$ over a finite answer type $A$ (with
$\sup \emptyset = 0$ on $\mathbb{N}$ when $A$ is empty). -/
def DTree.depth [Fintype A] : DTree I A O → ℕ
  | .leaf _ => 0
  | .node _ k => 1 + Finset.univ.sup fun a ↦ (k a).depth

/-- Definitional unfolding of `QueryComplexity.DTree.depth`. -/
lemma DTree.depth_def [Fintype A] (tree : DTree I A O) :
    tree.depth =
      match tree with
      | .leaf _ => 0
      | .node _ k => 1 + Finset.univ.sup fun a ↦ (k a).depth := by
  cases tree <;> rfl

/-- The worst-case depth of a leaf node `QueryComplexity.DTree.leaf` at $o$ is $0$. -/
@[simp, grind =]
lemma DTree.depth_leaf [Fintype A] (o : O) :
    (DTree.leaf o : DTree I A O).depth = 0 := rfl

/-- The worst-case depth of an internal node `QueryComplexity.DTree.node` at $(i, k)$ is $1$ plus
the supremum of subtree depths across $a \in A$. -/
@[simp, grind =]
lemma DTree.depth_node [Fintype A] (i : I) (k : A → DTree I A O) :
    (DTree.node i k).depth = 1 + Finset.univ.sup fun a ↦ (k a).depth := rfl

/-- Total number of leaves of $T \in \mathcal{D}(I, A, O)$ over a finite answer type $A$. -/
def DTree.numLeaves [Fintype A] : DTree I A O → ℕ
  | .leaf _ => 1
  | .node _ k => ∑ a : A, (k a).numLeaves

/-- Definitional unfolding of `QueryComplexity.DTree.numLeaves`. -/
lemma DTree.numLeaves_def [Fintype A] (tree : DTree I A O) :
    tree.numLeaves =
      match tree with
      | .leaf _ => 1
      | .node _ k => ∑ a : A, (k a).numLeaves := by
  cases tree <;> rfl

/-- A leaf node `QueryComplexity.DTree.leaf` at $o$ has $1$ leaf. -/
@[simp, grind =]
lemma DTree.numLeaves_leaf [Fintype A] (o : O) :
    (DTree.leaf o : DTree I A O).numLeaves = 1 := rfl

/-- The total leaf count of `QueryComplexity.DTree.node` at $(i, k)$ is the sum of leaf counts of
its subtrees $k(a)$. -/
@[simp, grind =]
lemma DTree.numLeaves_node [Fintype A] (i : I) (k : A → DTree I A O) :
    (DTree.node i k).numLeaves = ∑ a : A, (k a).numLeaves := rfl

/-- Multiset of output labels occurring at the leaves of $T \in \mathcal{D}(I, A, O)$. -/
def DTree.leafMultiset [Fintype A] : DTree I A O → Multiset O
  | .leaf o => {o}
  | .node _ k => ∑ a : A, (k a).leafMultiset

/-- Definitional unfolding of `QueryComplexity.DTree.leafMultiset`. -/
lemma DTree.leafMultiset_def [Fintype A] (tree : DTree I A O) :
    tree.leafMultiset =
      match tree with
      | .leaf o => {o}
      | .node _ k => ∑ a : A, (k a).leafMultiset := by
  cases tree <;> rfl

/-- The leaf output multiset of `QueryComplexity.DTree.leaf` at $o$ is the singleton multiset
$\{o\}$. -/
@[simp, grind =]
lemma DTree.leafMultiset_leaf [Fintype A] (o : O) :
    (DTree.leaf o : DTree I A O).leafMultiset = {o} := rfl

/-- The leaf output multiset of `QueryComplexity.DTree.node` at $(i, k)$ is the sum of leaf
multisets of $k(a)$. -/
@[simp, grind =]
lemma DTree.leafMultiset_node [Fintype A] (i : I) (k : A → DTree I A O) :
    (DTree.node i k).leafMultiset = ∑ a : A, (k a).leafMultiset := rfl

/-- Single-query dictator Boolean decision tree querying index $i \in I$. -/
def DTree.dictator (i : I) : DTree I Bool Bool :=
  DTree.node i DTree.leaf

/-- Definitional equality for `QueryComplexity.DTree.dictator`. -/
lemma DTree.dictator_def (i : I) :
    DTree.dictator i = DTree.node i DTree.leaf := rfl

/-- Evaluating `QueryComplexity.DTree.dictator` at $i$ on $x : I \to \mathrm{Bool}$ returns
$x(i)$. -/
@[simp, grind =]
lemma DTree.eval_dictator (i : I) (x : I → Bool) :
    (DTree.dictator i).eval x = x i := rfl

/-- The path query cost of `QueryComplexity.DTree.dictator` at $i$ on any input $x$ is $1$. -/
@[simp, grind =]
lemma DTree.cost_dictator (i : I) (x : I → Bool) :
    (DTree.dictator i).cost x = 1 := rfl

/-- Real-valued query cost table $c(t, x) = \mathrm{cost}(\mathrm{tree}(t), \mathrm{inp}(x))$ for
a decision tree family. -/
def DTree.queryCost (tree : T → DTree I A O) (inp : X → (I → A)) (t : T) (x : X) : ℝ :=
  ((tree t).cost (inp x) : ℝ)

/-- Definitional equality for `QueryComplexity.DTree.queryCost`. -/
lemma DTree.queryCost_def (tree : T → DTree I A O) (inp : X → (I → A)) :
    DTree.queryCost tree inp = fun t x ↦ ((tree t).cost (inp x) : ℝ) := rfl

/-- Pointwise unfolding of `QueryComplexity.DTree.queryCost`. -/
@[simp, grind =]
lemma DTree.queryCost_apply (tree : T → DTree I A O) (inp : X → (I → A)) (t : T) (x : X) :
    DTree.queryCost tree inp t x = ((tree t).cost (inp x) : ℝ) := rfl

/-- Non-negativity of the real query cost table `QueryComplexity.DTree.queryCost`. -/
lemma DTree.queryCost_nonneg (tree : T → DTree I A O) (inp : X → (I → A)) (t : T) (x : X) :
    0 ≤ DTree.queryCost tree inp t x :=
  Nat.cast_nonneg _

/-- $\{0, 1\}$-valued error indicator $\mathrm{err}(t, x)$ for a decision tree family. -/
def DTree.queryError [DecidableEq O] (tree : T → DTree I A O) (inp : X → (I → A))
    (target : (I → A) → O) (t : T) (x : X) : ℝ :=
  if (tree t).eval (inp x) = target (inp x) then 0 else 1

/-- Definitional equality for `QueryComplexity.DTree.queryError`. -/
lemma DTree.queryError_def [DecidableEq O] (tree : T → DTree I A O) (inp : X → (I → A))
    (target : (I → A) → O) :
    DTree.queryError tree inp target =
      fun t x ↦ if (tree t).eval (inp x) = target (inp x) then 0 else 1 := rfl

/-- Pointwise unfolding of `QueryComplexity.DTree.queryError`. -/
@[simp, grind =]
lemma DTree.queryError_apply [DecidableEq O] (tree : T → DTree I A O) (inp : X → (I → A))
    (target : (I → A) → O) (t : T) (x : X) :
    DTree.queryError tree inp target t x =
      if (tree t).eval (inp x) = target (inp x) then 0 else 1 := rfl

/-- Non-negativity of the $\{0, 1\}$-valued error indicator `QueryComplexity.DTree.queryError`. -/
lemma DTree.queryError_nonneg [DecidableEq O] (tree : T → DTree I A O) (inp : X → (I → A))
    (target : (I → A) → O) (t : T) (x : X) :
    0 ≤ DTree.queryError tree inp target t x := by
  rw [DTree.queryError_apply]
  split_ifs <;> norm_num

end QueryComplexity

end DecisionTree

section ProbabilityVector

namespace QueryComplexity

variable {α : Type*} [Fintype α]

/-- A function $w : \alpha \to \mathbb{R}$ on a finite type $\alpha$ is a probability weight
vector if all entries are non-negative and sum to $1$. -/
def IsProbVec (w : α → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1

/-- Definitional equality for `QueryComplexity.IsProbVec`. -/
lemma isProbVec_def (w : α → ℝ) :
    IsProbVec w = ((∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) := rfl

/-- Unfolding characterization of `QueryComplexity.IsProbVec`. -/
@[simp, grind =]
lemma isProbVec_iff {w : α → ℝ} :
    IsProbVec w ↔ (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 := Iff.rfl

/-- Every entry $w(a)$ of a probability weight vector $w$ is non-negative. -/
lemma IsProbVec.nonneg {w : α → ℝ} (hw : IsProbVec w) (a : α) : 0 ≤ w a := hw.1 a

/-- The entries of a probability weight vector $w$ sum to $1$. -/
lemma IsProbVec.sum_eq_one {w : α → ℝ} (hw : IsProbVec w) : ∑ a, w a = 1 := hw.2

/-- Every entry $w(a)$ of a probability weight vector $w$ is at most $1$. -/
lemma IsProbVec.le_one {w : α → ℝ} (hw : IsProbVec w) (a : α) : w a ≤ 1 := by
  rw [← hw.sum_eq_one]
  exact Finset.single_le_sum (fun b _ ↦ hw.nonneg b) (Finset.mem_univ a)

/-- The point-mass indicator `Pi.single` of weight $1$ at $a \in \alpha$ is a probability weight
vector. -/
lemma isProbVec_single [DecidableEq α] (a : α) :
    IsProbVec (Pi.single a (1 : ℝ)) := by
  refine ⟨fun b ↦ ?_, by simp⟩
  rcases eq_or_ne b a with rfl | hne <;> simp [*]

/-- On a nonempty finite type $\alpha$, the uniform distribution $a \mapsto |\alpha|^{-1}$ is a
probability weight vector. -/
lemma isProbVec_unif [Nonempty α] :
    IsProbVec (α := α) (fun _ ↦ (Fintype.card α : ℝ)⁻¹) :=
  ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]⟩

/-- Bridge between `QueryComplexity.IsProbVec` and Mathlib's standard simplex
`Convexity.StdSimplex`: a function $w : \alpha \to \mathbb{R}$ on a finite type $\alpha$ is a
probability weight vector if and only if it lies in the range of
`Convexity.StdSimplex.weights`. -/
lemma isProbVec_iff_mem_stdSimplex {w : α → ℝ} :
    IsProbVec w ↔ w ∈ Set.range fun t : Convexity.StdSimplex ℝ α ↦ (t.weights : α → ℝ) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp [isProbVec_iff]

/-- Positive witness for `QueryComplexity.IsProbVec` on a nontrivial finite carrier. -/
theorem exists_nontrivial_isProbVec :
    ∃ w : Fin 3 → ℝ, IsProbVec w :=
  ⟨Pi.single 0 1, isProbVec_single 0⟩

/-- Negative witness for `QueryComplexity.IsProbVec` on a nontrivial finite carrier. -/
theorem exists_nontrivial_not_isProbVec :
    ∃ w : Fin 3 → ℝ, ¬ IsProbVec w := by
  refine ⟨0, fun h ↦ ?_⟩
  have h1 := h.sum_eq_one
  simp at h1

end QueryComplexity

end ProbabilityVector

section DistributionalCost

namespace QueryComplexity

variable {T X : Type*}

/-- Expected cost (or error probability) of a randomized algorithm $p : T \to \mathbb{R}$ on input
$x \in X$. -/
def expectedCost [Fintype T] (c : T → X → ℝ) (p : T → ℝ) (x : X) : ℝ :=
  ∑ t, p t * c t x

/-- Definitional equality for `QueryComplexity.expectedCost`. -/
lemma expectedCost_def [Fintype T] (c : T → X → ℝ) (p : T → ℝ) :
    expectedCost c p = fun x ↦ ∑ t, p t * c t x := rfl

/-- Pointwise unfolding of `QueryComplexity.expectedCost`. -/
@[simp, grind =]
lemma expectedCost_apply [Fintype T] (c : T → X → ℝ) (p : T → ℝ) (x : X) :
    expectedCost c p x = ∑ t, p t * c t x := rfl

/-- Worst-case expected cost of a randomized algorithm $p : T \to \mathbb{R}$ over $X$. -/
def worstCaseExpectedCost [Fintype T] [Fintype X] [Nonempty X]
    (c : T → X → ℝ) (p : T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (expectedCost c p)

/-- Definitional equality for `QueryComplexity.worstCaseExpectedCost`. -/
lemma worstCaseExpectedCost_def [Fintype T] [Fintype X] [Nonempty X]
    (c : T → X → ℝ) (p : T → ℝ) :
    worstCaseExpectedCost c p = Finset.univ.sup' Finset.univ_nonempty (expectedCost c p) := rfl

/-- On any input $x \in X$, `QueryComplexity.expectedCost` is bounded above by
`QueryComplexity.worstCaseExpectedCost`. -/
lemma expectedCost_le_worstCaseExpectedCost [Fintype T] [Fintype X] [Nonempty X]
    (c : T → X → ℝ) (p : T → ℝ) (x : X) :
    expectedCost c p x ≤ worstCaseExpectedCost c p :=
  Finset.le_sup' (expectedCost c p) (Finset.mem_univ x)

/-- Least-upper-bound characterization of `QueryComplexity.worstCaseExpectedCost`. -/
@[simp, grind =]
lemma worstCaseExpectedCost_le_iff [Fintype T] [Fintype X] [Nonempty X]
    (c : T → X → ℝ) (p : T → ℝ) (R : ℝ) :
    worstCaseExpectedCost c p ≤ R ↔ ∀ x, expectedCost c p x ≤ R := by
  rw [worstCaseExpectedCost_def]
  simp

/-- Distributional cost (or error) of a deterministic algorithm $t \in T$ under
$\mu : X \to \mathbb{R}$. -/
def distCost [Fintype X] (c : T → X → ℝ) (μ : X → ℝ) (t : T) : ℝ :=
  ∑ x, μ x * c t x

/-- Definitional equality for `QueryComplexity.distCost`. -/
lemma distCost_def [Fintype X] (c : T → X → ℝ) (μ : X → ℝ) :
    distCost c μ = fun t ↦ ∑ x, μ x * c t x := rfl

/-- Pointwise unfolding of `QueryComplexity.distCost`. -/
@[simp, grind =]
lemma distCost_apply [Fintype X] (c : T → X → ℝ) (μ : X → ℝ) (t : T) :
    distCost c μ t = ∑ x, μ x * c t x := rfl

/-- Minimum distributional cost across $T$ under $\mu : X \to \mathbb{R}$. -/
def minDistCost [Fintype T] [Nonempty T] [Fintype X]
    (c : T → X → ℝ) (μ : X → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (distCost c μ)

/-- Definitional equality for `QueryComplexity.minDistCost`. -/
lemma minDistCost_def [Fintype T] [Nonempty T] [Fintype X]
    (c : T → X → ℝ) (μ : X → ℝ) :
    minDistCost c μ = Finset.univ.inf' Finset.univ_nonempty (distCost c μ) := rfl

/-- For every deterministic algorithm $t \in T$, `QueryComplexity.minDistCost` is at most
`QueryComplexity.distCost` at $t$. -/
lemma minDistCost_le_distCost [Fintype T] [Nonempty T] [Fintype X]
    (c : T → X → ℝ) (μ : X → ℝ) (t : T) :
    minDistCost c μ ≤ distCost c μ t :=
  Finset.inf'_le (distCost c μ) (Finset.mem_univ t)

/-- Greatest-lower-bound characterization of `QueryComplexity.minDistCost`. -/
@[simp, grind =]
lemma le_minDistCost_iff [Fintype T] [Nonempty T] [Fintype X]
    (c : T → X → ℝ) (μ : X → ℝ) (B : ℝ) :
    B ≤ minDistCost c μ ↔ ∀ t, B ≤ distCost c μ t := by
  rw [minDistCost_def]
  simp

end QueryComplexity

end DistributionalCost
