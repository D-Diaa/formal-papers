module

public import PaperLib.Analysis.InnerProductSpace.LowdinOrthogonalization
public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Splinet Orthogonalization and Periodic Splinets

Formalization of tree-structured dyadic orthogonalization of B-spline `k`-tuplets (dyadic
splinets), boundary-chain localization, three-step periodic dyadic splinets preserving linear
boundary functionals, orthonormal-sum representation of `Submodule.orthogonalProjectionFn`,
inner-product complexity comparisons against one-sided Gram–Schmidt, and exact relative total
support on arbitrary monotone knot lattices.

## Main declarations

* `BSpline.DyadicNodeIdx`, `BSpline.DyadicSplinetTree`, `BSpline.DyadicSplinetTree.nodeAt`,
  `BSpline.DyadicSplinetTree.flatten`, `BSpline.DyadicSplinetTree.IsTreeOrtho`.
* `BSpline.dyadicOrthogonalize`, `BSpline.orthonormal_dyadicOrthogonalize`,
  `BSpline.span_dyadicOrthogonalize`, `BSpline.dyadicRootProj_eq_localized`,
  `BSpline.dyadicOrthogonalize_root_eq_localized`.
* `BSpline.projExtra`, `BSpline.projExtra_eq_localized`, `BSpline.periodicDyadicSplinet`,
  `BSpline.orthonormal_periodicDyadicSplinet`, `BSpline.span_periodicDyadicSplinet`,
  `BSpline.finrank_span_periodicDyadicSplinet`, `BSpline.periodicBoundary_preserved_dyadicSplinet`.
* `BSpline.starProjection_eq_sum_orthonormal`,
  `BSpline.hasOrthogonalProjection_span_orthonormal`.
* `BSpline.oneSidedGSRegularCount`, `BSpline.oneSidedGSExtraCount`,
  `BSpline.dyadicRegularInnerProds`, `BSpline.dyadicExtraInnerProds`,
  `BSpline.dyadicRegularSupportCount`, `BSpline.dyadicPeriodicSupportCount`,
  `BSpline.dyadicBSplineTree`, `BSpline.dyadicRegularSupportCount_eq`,
  `BSpline.dyadicPeriodicSupportCount_eq`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace
open Finset

namespace BSpline

section TreeDefs

/-- Position index of a node in a complete binary tree of height `n : ℕ`. -/
inductive DyadicNodeIdx : ℕ → Type
  | root {n : ℕ} : DyadicNodeIdx (n + 1)
  | left {n : ℕ} : DyadicNodeIdx n → DyadicNodeIdx (n + 1)
  | right {n : ℕ} : DyadicNodeIdx n → DyadicNodeIdx (n + 1)

/-- Height-0 trees have no internal nodes. -/
instance instIsEmptyDyadicNodeIdxZero : IsEmpty (DyadicNodeIdx 0) :=
  ⟨fun p ↦ nomatch p⟩

/-- Equivalence between `DyadicNodeIdx 0` and `Empty`. -/
@[expose] def dyadicNodeIdxEquivZero : DyadicNodeIdx 0 ≃ Empty where
  toFun p := nomatch p
  invFun e := e.elim
  left_inv p := nomatch p
  right_inv e := e.elim

/-- Equivalence splitting `DyadicNodeIdx (n + 1)` into root, left, and right subtrees. -/
@[expose] def dyadicNodeIdxEquivSucc (n : ℕ) :
    DyadicNodeIdx (n + 1) ≃ Unit ⊕ DyadicNodeIdx n ⊕ DyadicNodeIdx n where
  toFun | .root => Sum.inl () | .left p => Sum.inr (.inl p) | .right p => Sum.inr (.inr p)
  invFun | .inl () => .root | .inr (.inl p) => .left p | .inr (.inr p) => .right p
  left_inv | .root => rfl | .left _ => rfl | .right _ => rfl
  right_inv | .inl () => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl

/-- Decidable equality on `DyadicNodeIdx n`. -/
instance instDecidableEqDyadicNodeIdx : (n : ℕ) → DecidableEq (DyadicNodeIdx n)
  | 0 => dyadicNodeIdxEquivZero.decidableEq
  | n + 1 => have := instDecidableEqDyadicNodeIdx n; (dyadicNodeIdxEquivSucc n).decidableEq

/-- Fintype instance on `DyadicNodeIdx n`. -/
instance instFintypeDyadicNodeIdx : (n : ℕ) → Fintype (DyadicNodeIdx n)
  | 0 => Fintype.ofEquiv _ dyadicNodeIdxEquivZero.symm
  | n + 1 => have := instFintypeDyadicNodeIdx n; Fintype.ofEquiv _ (dyadicNodeIdxEquivSucc n).symm

/-- A complete binary tree of height `n` holds `2^n - 1` nodes. -/
@[simp] theorem card_dyadicNodeIdx (n : ℕ) : Fintype.card (DyadicNodeIdx n) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fintype.card_congr (dyadicNodeIdxEquivSucc n)]
      simp only [Fintype.card_sum, Fintype.card_unit, ih]
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega

/-- Splitting a sum over `DyadicNodeIdx (n + 1)` into root, left, and right subtrees. -/
theorem sum_dyadicNodeIdx_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : DyadicNodeIdx (n + 1) → M) :
    (∑ p : DyadicNodeIdx (n + 1), f p) =
      f .root + (∑ p : DyadicNodeIdx n, f (.left p)) +
        (∑ p : DyadicNodeIdx n, f (.right p)) := by
  rw [← Equiv.sum_comp (dyadicNodeIdxEquivSucc n).symm]
  simp [dyadicNodeIdxEquivSucc, Fintype.sum_sum_type, add_assoc]

/-- Leftmost spine predicate on `DyadicNodeIdx n`. -/
@[expose] def DyadicNodeIdx.isLeftmost : {n : ℕ} → DyadicNodeIdx n → Prop
  | _ + 1, .root => True
  | _ + 1, .left p => p.isLeftmost
  | _ + 1, .right _ => False

/-- Decidability of `DyadicNodeIdx.isLeftmost`. -/
instance DyadicNodeIdx.instDecidablePredIsLeftmost :
    {n : ℕ} → DecidablePred (DyadicNodeIdx.isLeftmost (n := n))
  | 0, p => nomatch p
  | _ + 1, .root => isTrue trivial
  | _ + 1, .left p => instDecidablePredIsLeftmost p
  | _ + 1, .right _ => isFalse id

/-- Rightmost spine predicate on `DyadicNodeIdx n`. -/
@[expose] def DyadicNodeIdx.isRightmost : {n : ℕ} → DyadicNodeIdx n → Prop
  | _ + 1, .root => True
  | _ + 1, .left _ => False
  | _ + 1, .right p => p.isRightmost

/-- Decidability of `DyadicNodeIdx.isRightmost`. -/
instance DyadicNodeIdx.instDecidablePredIsRightmost :
    {n : ℕ} → DecidablePred (DyadicNodeIdx.isRightmost (n := n))
  | 0, p => nomatch p
  | _ + 1, .root => isTrue trivial
  | _ + 1, .left _ => isFalse id
  | _ + 1, .right p => instDecidablePredIsRightmost p

/-- The leftmost spine of a height-`n` dyadic tree has `n` nodes. -/
@[simp] theorem card_filter_isLeftmost (n : ℕ) :
    (Finset.univ.filter (fun p : DyadicNodeIdx n ↦ p.isLeftmost)).card = n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.card_filter, sum_dyadicNodeIdx_succ]
      simp only [DyadicNodeIdx.isLeftmost, ↓reduceIte, ← Finset.card_filter, ih]; simp [add_comm]

/-- The rightmost spine of a height-`n` dyadic tree has `n` nodes. -/
@[simp] theorem card_filter_isRightmost (n : ℕ) :
    (Finset.univ.filter (fun p : DyadicNodeIdx n ↦ p.isRightmost)).card = n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.card_filter, sum_dyadicNodeIdx_succ]
      simp only [DyadicNodeIdx.isRightmost, ↓reduceIte, ← Finset.card_filter, ih]; simp [add_comm]

/-- The union of the leftmost and rightmost spines has `2 * n - 1` nodes (at most `2 * n`). -/
@[simp] theorem card_filter_boundaryNodes (n : ℕ) :
    (Finset.univ.filter (fun p : DyadicNodeIdx n ↦ p.isLeftmost ∨ p.isRightmost)).card =
      2 * n - 1 := by
  induction n with
  | zero => simp
  | succ n _ =>
      rw [Finset.card_filter, sum_dyadicNodeIdx_succ]
      simp only [DyadicNodeIdx.isLeftmost, DyadicNodeIdx.isRightmost, true_or, or_false,
        false_or, ↓reduceIte, ← Finset.card_filter, card_filter_isLeftmost,
        card_filter_isRightmost]
      omega

/-- Complete binary tree of height `n : ℕ` with node labels in `α : Type u`. -/
inductive DyadicSplinetTree.{u} (α : Type u) : ℕ → Type u
  | leaf : DyadicSplinetTree α 0
  | node {n : ℕ} (left : DyadicSplinetTree α n) (center : α)
      (right : DyadicSplinetTree α n) : DyadicSplinetTree α (n + 1)

/-- Lookup of the node label at position `p : DyadicNodeIdx n`. -/
@[expose] def DyadicSplinetTree.nodeAt {α : Type*} :
    {n : ℕ} → DyadicSplinetTree α n → DyadicNodeIdx n → α
  | 0, .leaf, p => nomatch p
  | _ + 1, .node _ C _, .root => C
  | _ + 1, .node L _ _, .left p => L.nodeAt p
  | _ + 1, .node _ _ R, .right p => R.nodeAt p

/-- Flattening a dyadic tree of `k`-tuplets into a family indexed by `DyadicNodeIdx n × Fin k`. -/
@[expose] def DyadicSplinetTree.flatten {H : Type*} {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n) : DyadicNodeIdx n × Fin k → H :=
  fun idx ↦ t.nodeAt idx.1 idx.2

/-- Set of nodes in the subtree rooted at `p : DyadicNodeIdx n`. -/
@[expose] def DyadicNodeIdx.subtreeNodes : {n : ℕ} → DyadicNodeIdx n → Set (DyadicNodeIdx n)
  | 0, p => nomatch p
  | _ + 1, .root => Set.univ
  | _ + 1, .left p => .left '' p.subtreeNodes
  | _ + 1, .right p => .right '' p.subtreeNodes

@[simp] theorem DyadicNodeIdx.subtreeNodes_root {n : ℕ} :
    (DyadicNodeIdx.root (n := n)).subtreeNodes = Set.univ := rfl

@[simp] theorem DyadicNodeIdx.subtreeNodes_left {n : ℕ} (p : DyadicNodeIdx n) :
    p.left.subtreeNodes = DyadicNodeIdx.left '' p.subtreeNodes := rfl

@[simp] theorem DyadicNodeIdx.subtreeNodes_right {n : ℕ} (p : DyadicNodeIdx n) :
    p.right.subtreeNodes = DyadicNodeIdx.right '' p.subtreeNodes := rfl

/-- Non-rightmost property is downward closed under `subtreeNodes`. -/
theorem DyadicNodeIdx.not_isRightmost_of_mem_subtreeNodes {n : ℕ} {p q : DyadicNodeIdx n}
    (hp : ¬ p.isRightmost) (hq : q ∈ p.subtreeNodes) : ¬ q.isRightmost := by
  induction p with
  | root => exact absurd trivial hp
  | left p _ => rcases hq with ⟨q', _, rfl⟩; exact id
  | right p ih => rcases hq with ⟨q', hq', rfl⟩; exact ih hp hq'

/-- Non-leftmost property is downward closed under `subtreeNodes`. -/
theorem DyadicNodeIdx.not_isLeftmost_of_mem_subtreeNodes {n : ℕ} {p q : DyadicNodeIdx n}
    (hp : ¬ p.isLeftmost) (hq : q ∈ p.subtreeNodes) : ¬ q.isLeftmost := by
  induction p with
  | root => exact absurd trivial hp
  | left p ih => rcases hq with ⟨q', hq', rfl⟩; exact ih hp hq'
  | right p _ => rcases hq with ⟨q', _, rfl⟩; exact id

end TreeDefs

section DyadicOrthogonalization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every node vector of `t` lies in `Submodule.span ℝ (Set.range t.flatten)`. -/
theorem DyadicSplinetTree.nodeAt_mem_span {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n) (p : DyadicNodeIdx n) (j : Fin k) :
    t.nodeAt p j ∈ Submodule.span ℝ (Set.range t.flatten) :=
  Submodule.subset_span ⟨(p, j), rfl⟩

/-- Subspace spanned by the `k`-tuplets in the subtree of `t` rooted at `p`. -/
@[expose] def DyadicSplinetTree.subtreeSpan {k : ℕ} :
    {n : ℕ} → DyadicSplinetTree (Fin k → H) n → DyadicNodeIdx n → Submodule ℝ H
  | 0, .leaf, p => nomatch p
  | _ + 1, .node L C R, .root =>
      Submodule.span ℝ (Set.range (DyadicSplinetTree.node L C R).flatten)
  | _ + 1, .node L _ _, .left p => L.subtreeSpan p
  | _ + 1, .node _ _ R, .right p => R.subtreeSpan p

@[simp] theorem DyadicSplinetTree.subtreeSpan_root {k n : ℕ}
    (L R : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H) :
    (DyadicSplinetTree.node L C R).subtreeSpan .root =
      Submodule.span ℝ (Set.range (DyadicSplinetTree.node L C R).flatten) := rfl

@[simp] theorem DyadicSplinetTree.subtreeSpan_left {k n : ℕ}
    (L R : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H) (p : DyadicNodeIdx n) :
    (DyadicSplinetTree.node L C R).subtreeSpan (.left p) = L.subtreeSpan p := rfl

@[simp] theorem DyadicSplinetTree.subtreeSpan_right {k n : ℕ}
    (L R : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H) (p : DyadicNodeIdx n) :
    (DyadicSplinetTree.node L C R).subtreeSpan (.right p) = R.subtreeSpan p := rfl

private theorem DyadicSplinetTree.subtreeSpan_le_span {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n) (p : DyadicNodeIdx n) :
    t.subtreeSpan p ≤ Submodule.span ℝ (Set.range t.flatten) := by
  induction t with
  | leaf => exact nomatch p
  | node L C R ihL ihR =>
      cases p with
      | root => exact le_rfl
      | left p =>
          refine (ihL p).trans (Submodule.span_le.mpr ?_)
          rintro _ ⟨⟨q, j⟩, rfl⟩; exact (DyadicSplinetTree.node L C R).nodeAt_mem_span (.left q) j
      | right p =>
          refine (ihR p).trans (Submodule.span_le.mpr ?_)
          rintro _ ⟨⟨q, j⟩, rfl⟩; exact (DyadicSplinetTree.node L C R).nodeAt_mem_span (.right q) j

private theorem inner_eq_zero_of_mem_subtreeSpan {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n) {p : DyadicNodeIdx n} {v : H}
    (h : ∀ q ∈ p.subtreeNodes, ∀ i, ⟪v, t.nodeAt q i⟫ = 0)
    {w : H} (hw : w ∈ t.subtreeSpan p) : ⟪v, w⟫ = 0 := by
  induction p with
  | root =>
      cases t with | node L C R =>
        refine Submodule.span_induction (fun _ ⟨idx, hidx⟩ ↦ ?_) (inner_zero_right _)
          (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
          (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
        rw [← hidx]; exact h idx.1 trivial idx.2
  | left p ih =>
      cases t with
      | node L _ _ => exact ih L (fun q hq i ↦ h (.left q) ⟨q, hq, rfl⟩ i) hw
  | right p ih =>
      cases t with
      | node _ _ R => exact ih R (fun q hq i ↦ h (.right q) ⟨q, hq, rfl⟩ i) hw

/-- Span decomposition of an internal node `node L C R`. -/
theorem span_node_flatten {k n : ℕ} (L R : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H) :
    Submodule.span ℝ (Set.range (DyadicSplinetTree.node L C R).flatten) =
      Submodule.span ℝ (Set.range L.flatten) ⊔ Submodule.span ℝ (Set.range C) ⊔
        Submodule.span ℝ (Set.range R.flatten) := by
  refine le_antisymm ?_ (sup_le (sup_le ?_ ?_) ?_)
  · rw [Submodule.span_le]; rintro _ ⟨⟨p, j⟩, rfl⟩
    cases p with
    | root => exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨j,
      rfl⟩))
    | left p => exact Submodule.mem_sup_left (Submodule.mem_sup_left (L.nodeAt_mem_span p j))
    | right p => exact Submodule.mem_sup_right (R.nodeAt_mem_span p j)
  · rw [Submodule.span_le]; rintro _ ⟨⟨p, j⟩, rfl⟩
    exact (DyadicSplinetTree.node L C R).nodeAt_mem_span (.left p) j
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact (DyadicSplinetTree.node L C R).nodeAt_mem_span .root j
  · rw [Submodule.span_le]; rintro _ ⟨⟨p, j⟩, rfl⟩
    exact (DyadicSplinetTree.node L C R).nodeAt_mem_span (.right p) j

/-- Tree orthogonality: at every internal node `node L C R`, `span L ⟂ span R`. -/
@[expose] def DyadicSplinetTree.IsTreeOrtho {k : ℕ} :
    {n : ℕ} → DyadicSplinetTree (Fin k → H) n → Prop
  | 0, .leaf => True
  | _ + 1, .node L _ R =>
      L.IsTreeOrtho ∧ R.IsTreeOrtho ∧
        Submodule.IsOrtho (Submodule.span ℝ (Set.range L.flatten))
          (Submodule.span ℝ (Set.range R.flatten))

@[simp] theorem DyadicSplinetTree.isTreeOrtho_leaf {k : ℕ} :
    (DyadicSplinetTree.leaf (α := Fin k → H)).IsTreeOrtho ↔ True := Iff.rfl

@[simp] theorem DyadicSplinetTree.isTreeOrtho_node {k n : ℕ}
    (L R : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H) :
    (DyadicSplinetTree.node L C R).IsTreeOrtho ↔
      L.IsTreeOrtho ∧ R.IsTreeOrtho ∧
        Submodule.IsOrtho (Submodule.span ℝ (Set.range L.flatten))
          (Submodule.span ℝ (Set.range R.flatten)) := Iff.rfl

/-- Orthogonal projection of root `k`-tuplet `C` against orthogonalized subtrees `L'` and `R'`. -/
noncomputable def dyadicRootProj {k n : ℕ}
    (L' R' : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H) (j : Fin k) : H :=
  C j - (∑ p : DyadicNodeIdx n, ∑ i : Fin k, ⟪C j, L'.nodeAt p i⟫ • L'.nodeAt p i) -
    (∑ p : DyadicNodeIdx n, ∑ i : Fin k, ⟪C j, R'.nodeAt p i⟫ • R'.nodeAt p i)

@[simp] theorem dyadicRootProj_apply {k n : ℕ}
    (L' R' : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H) (j : Fin k) :
    dyadicRootProj L' R' C j =
      C j - (∑ p : DyadicNodeIdx n, ∑ i : Fin k, ⟪C j, L'.nodeAt p i⟫ • L'.nodeAt p i) -
        (∑ p : DyadicNodeIdx n, ∑ i : Fin k, ⟪C j, R'.nodeAt p i⟫ • R'.nodeAt p i) := by
  rfl

/-- Localized root projection using only the `n` rightmost nodes of `L'` and `n` leftmost nodes
of `R'`. -/
noncomputable def dyadicRootProjLocalized {k n : ℕ}
    (L' R' : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H) (j : Fin k) : H :=
  C j -
    (∑ p ∈ Finset.univ.filter (fun p : DyadicNodeIdx n ↦ p.isRightmost),
      ∑ i : Fin k, ⟪C j, L'.nodeAt p i⟫ • L'.nodeAt p i) -
    (∑ p ∈ Finset.univ.filter (fun p : DyadicNodeIdx n ↦ p.isLeftmost),
      ∑ i : Fin k, ⟪C j, R'.nodeAt p i⟫ • R'.nodeAt p i)

@[simp] theorem dyadicRootProjLocalized_apply {k n : ℕ}
    (L' R' : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H) (j : Fin k) :
    dyadicRootProjLocalized L' R' C j =
      C j -
        (∑ p ∈ Finset.univ.filter (fun p : DyadicNodeIdx n ↦ p.isRightmost),
          ∑ i : Fin k, ⟪C j, L'.nodeAt p i⟫ • L'.nodeAt p i) -
        (∑ p ∈ Finset.univ.filter (fun p : DyadicNodeIdx n ↦ p.isLeftmost),
          ∑ i : Fin k, ⟪C j, R'.nodeAt p i⟫ • R'.nodeAt p i) := by
  rfl

/-- Recursive bottom-up dyadic splinet orthogonalization using `InnerProductSpace.lowdinSymm`. -/
noncomputable def dyadicOrthogonalize {k : ℕ} :
    {n : ℕ} → DyadicSplinetTree (Fin k → H) n → DyadicSplinetTree (Fin k → H) n
  | 0, .leaf => .leaf
  | _ + 1, .node L C R =>
      let L' := dyadicOrthogonalize L
      let R' := dyadicOrthogonalize R
      .node L' (InnerProductSpace.lowdinSymm ℝ (dyadicRootProj L' R' C)) R'

@[simp] theorem dyadicOrthogonalize_leaf {k : ℕ} :
    dyadicOrthogonalize (DyadicSplinetTree.leaf (α := Fin k → H)) = .leaf := by
  rfl

theorem dyadicOrthogonalize_node {k n : ℕ}
    (L R : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H) :
    dyadicOrthogonalize (DyadicSplinetTree.node L C R) =
      .node (dyadicOrthogonalize L)
        (InnerProductSpace.lowdinSymm ℝ
          (dyadicRootProj (dyadicOrthogonalize L) (dyadicOrthogonalize R) C))
        (dyadicOrthogonalize R) := by
  rfl

private theorem sum_nodeAt_mem_span {k n : ℕ} (t : DyadicSplinetTree (Fin k → H) n)
    (c : DyadicNodeIdx n → Fin k → ℝ) :
    (∑ p : DyadicNodeIdx n, ∑ i : Fin k, c p i • t.nodeAt p i) ∈
      Submodule.span ℝ (Set.range t.flatten) :=
  Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (t.nodeAt_mem_span p i)

/-- Every orthogonalized node vector lies in the original subtree span `t.subtreeSpan p`. -/
theorem dyadicOrthogonalize_nodeAt_mem_subtreeSpan {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n) (p : DyadicNodeIdx n) (j : Fin k) :
    (dyadicOrthogonalize t).nodeAt p j ∈ t.subtreeSpan p := by
  induction t generalizing j with
  | leaf => exact nomatch p
  | node L C R ihL ihR =>
      cases p with
      | root =>
          rw [dyadicOrthogonalize_node, DyadicSplinetTree.nodeAt, DyadicSplinetTree.subtreeSpan]
          refine (Submodule.span_le.mpr ?_) (InnerProductSpace.lowdinSymm_mem_span _ j)
          rintro _ ⟨i, rfl⟩
          rw [dyadicRootProj_apply, span_node_flatten]
          refine Submodule.sub_mem _ (Submodule.sub_mem _
            (Submodule.mem_sup_left (Submodule.mem_sup_right
              (Submodule.subset_span (Set.mem_range_self i)))) ?_) ?_
          · exact Submodule.mem_sup_left (Submodule.mem_sup_left
              (Submodule.sum_mem _ fun q _ ↦ Submodule.sum_mem _ fun r _ ↦
                Submodule.smul_mem _ _ (L.subtreeSpan_le_span q (ihL q r))))
          · exact Submodule.mem_sup_right
              (Submodule.sum_mem _ fun q _ ↦ Submodule.sum_mem _ fun r _ ↦
                Submodule.smul_mem _ _ (R.subtreeSpan_le_span q (ihR q r)))
      | left p => exact ihL p j
      | right p => exact ihR p j

/-- Every vector in `dyadicOrthogonalize t` lies unconditionally in `span (Set.range t.flatten)`. -/
theorem dyadicOrthogonalize_mem_span {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n) (p : DyadicNodeIdx n) (j : Fin k) :
    (dyadicOrthogonalize t).nodeAt p j ∈ Submodule.span ℝ (Set.range t.flatten) :=
  t.subtreeSpan_le_span p (dyadicOrthogonalize_nodeAt_mem_subtreeSpan t p j)

private theorem inner_sum_nodeAt_eq {k n : ℕ} {t' : DyadicSplinetTree (Fin k → H) n}
    (ht' : Orthonormal ℝ t'.flatten) (v : H) (p : DyadicNodeIdx n) (i : Fin k) :
    ⟪∑ q : DyadicNodeIdx n, ∑ r : Fin k, ⟪v, t'.nodeAt q r⟫ • t'.nodeAt q r,
      t'.nodeAt p i⟫ = ⟪v, t'.nodeAt p i⟫ := by
  rw [sum_inner]
  simp_rw [sum_inner, inner_smul_left, RCLike.conj_to_real]
  have h := orthonormal_iff_ite.mp ht'
  have hrow : ∀ q : DyadicNodeIdx n,
      (∑ r : Fin k, ⟪v, t'.nodeAt q r⟫ * ⟪t'.nodeAt q r, t'.nodeAt p i⟫) =
        if q = p then ⟪v, t'.nodeAt p i⟫ else (0 : ℝ) := fun q ↦ by
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte]
      have hsum : (∑ r : Fin k, ⟪v, t'.nodeAt q r⟫ * ⟪t'.nodeAt q r, t'.nodeAt q i⟫) =
          ⟪v, t'.nodeAt q i⟫ * ⟪t'.nodeAt q i, t'.nodeAt q i⟫ :=
        Finset.sum_eq_single i (fun r _ hri ↦ by
          have hne : (q, r) ≠ (q, i) := fun heq ↦ hri (Prod.mk.inj heq).2
          have h0 := h (q, r) (q, i)
          simp only [hne, ↓reduceIte, DyadicSplinetTree.flatten] at h0
          rw [h0, mul_zero]) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      have h1 := h (q, i) (q, i)
      simp only [↓reduceIte, DyadicSplinetTree.flatten] at h1
      rw [hsum, h1, mul_one]
    · simp only [hqp, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : (q, r) ≠ (p, i) := fun heq ↦ hqp (Prod.mk.inj heq).1
      have h0 := h (q, r) (p, i)
      simp only [hne, ↓reduceIte, DyadicSplinetTree.flatten] at h0
      rw [h0, mul_zero]
  simp [hrow]

private theorem inner_sum_nodeAt_ortho {k n : ℕ} {A B : DyadicSplinetTree (Fin k → H) n}
    (hAB : Submodule.IsOrtho (Submodule.span ℝ (Set.range A.flatten))
      (Submodule.span ℝ (Set.range B.flatten)))
    (c : DyadicNodeIdx n → Fin k → ℝ) (p : DyadicNodeIdx n) (i : Fin k) :
    ⟪∑ q : DyadicNodeIdx n, ∑ r : Fin k, c q r • A.nodeAt q r, B.nodeAt p i⟫ = 0 := by
  rw [sum_inner]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [sum_inner]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real,
    hAB.inner_eq (A.nodeAt_mem_span q r) (B.nodeAt_mem_span p i), mul_zero]

private theorem linearIndependent_dyadicRootProj {k n : ℕ}
    {L R : DyadicSplinetTree (Fin k → H) n} {C : Fin k → H}
    (hli : LinearIndependent ℝ (DyadicSplinetTree.node L C R).flatten)
    (hspanL : Submodule.span ℝ (Set.range (dyadicOrthogonalize L).flatten) =
      Submodule.span ℝ (Set.range L.flatten))
    (hspanR : Submodule.span ℝ (Set.range (dyadicOrthogonalize R).flatten) =
      Submodule.span ℝ (Set.range R.flatten)) :
    LinearIndependent ℝ (dyadicRootProj (dyadicOrthogonalize L) (dyadicOrthogonalize R) C) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let L' := dyadicOrthogonalize L; let R' := dyadicOrthogonalize R
  let wL : H := ∑ r : Fin k, g r •
    (∑ p : DyadicNodeIdx n, ∑ i : Fin k, ⟪C r, L'.nodeAt p i⟫ • L'.nodeAt p i)
  let wR : H := ∑ r : Fin k, g r •
    (∑ p : DyadicNodeIdx n, ∑ i : Fin k, ⟪C r, R'.nodeAt p i⟫ • R'.nodeAt p i)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (show wL ∈ _ by
    rw [← hspanL]; exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
      (sum_nodeAt_mem_span L' _))
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (show wR ∈ _ by
    rw [← hspanR]; exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
      (sum_nodeAt_mem_span R' _))
  have hsum_eq : (∑ r : Fin k, g r • C r) - wL - wR = 0 := by
    simpa [dyadicRootProj_apply, wL, wR, smul_sub, Finset.sum_sub_distrib] using hg
  let coeff : DyadicNodeIdx (n + 1) × Fin k → ℝ := fun idx ↦ match idx.1 with
    | .root => g idx.2 | .left p => -α (p, idx.2) | .right p => -β (p, idx.2)
  have hzero : ∑ idx : DyadicNodeIdx (n + 1) × Fin k,
      coeff idx • (DyadicSplinetTree.node L C R).flatten idx = 0 := by
    rw [Fintype.sum_prod_type, sum_dyadicNodeIdx_succ]
    simp only [coeff, DyadicSplinetTree.flatten, DyadicSplinetTree.nodeAt, neg_smul,
      Finset.sum_neg_distrib]
    have hLsum : (∑ x : DyadicNodeIdx n, ∑ y : Fin k, α (x, y) • L.nodeAt x y) = wL := by
      simpa [Fintype.sum_prod_type, DyadicSplinetTree.flatten] using hα
    have hRsum : (∑ x : DyadicNodeIdx n, ∑ y : Fin k, β (x, y) • R.nodeAt x y) = wR := by
      simpa [Fintype.sum_prod_type, DyadicSplinetTree.flatten] using hβ
    rw [hLsum, hRsum]
    simpa [sub_eq_add_neg, add_assoc] using hsum_eq
  simpa [coeff] using Fintype.linearIndependent_iff.mp hli coeff hzero (.root, j)

private theorem orthonormal_node {k n : ℕ}
    {L' R' : DyadicSplinetTree (Fin k → H) n} {C' : Fin k → H}
    (hL' : Orthonormal ℝ L'.flatten) (hR' : Orthonormal ℝ R'.flatten) (hC' : Orthonormal ℝ C')
    (hLR : Submodule.IsOrtho (Submodule.span ℝ (Set.range L'.flatten))
      (Submodule.span ℝ (Set.range R'.flatten)))
    (hCL : ∀ i p r, ⟪C' i, L'.nodeAt p r⟫ = 0) (hCR : ∀ i p r, ⟪C' i, R'.nodeAt p r⟫ = 0) :
    Orthonormal ℝ (DyadicSplinetTree.node L' C' R').flatten := by
  rw [orthonormal_iff_ite]
  intro ⟨p₁, i₁⟩ ⟨p₂, i₂⟩
  have hL'' := orthonormal_iff_ite.mp hL'
  have hR'' := orthonormal_iff_ite.mp hR'
  have hC'' := orthonormal_iff_ite.mp hC'
  cases p₁ <;> cases p₂ <;> simp only [DyadicSplinetTree.flatten, DyadicSplinetTree.nodeAt,
    Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]
  · simpa using hC'' i₁ i₂
  · exact hCL i₁ _ i₂
  · exact hCR i₁ _ i₂
  · rw [real_inner_comm]; exact hCL i₂ _ i₁
  · simpa [DyadicSplinetTree.flatten] using hL'' (_, i₁) (_, i₂)
  · exact hLR.inner_eq (L'.nodeAt_mem_span _ i₁) (R'.nodeAt_mem_span _ i₂)
  · rw [real_inner_comm]; exact hCR i₂ _ i₁
  · exact hLR.symm.inner_eq (R'.nodeAt_mem_span _ i₁) (L'.nodeAt_mem_span _ i₂)
  · simpa [DyadicSplinetTree.flatten] using hR'' (_, i₁) (_, i₂)

private theorem inner_eq_zero_of_span_range {ι : Type*} {f : ι → H} {y : H}
    (hf : ∀ j, ⟪f j, y⟫ = 0) {x : H} (hx : x ∈ Submodule.span ℝ (Set.range f)) :
    ⟪x, y⟫ = 0 := by
  refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ hf j) (inner_zero_left _)
    (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
    (fun a u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hx

private theorem orthonormal_and_span_dyadicOrthogonalize {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n)
    (hli : LinearIndependent ℝ t.flatten) (hortho : t.IsTreeOrtho) :
    Orthonormal ℝ (dyadicOrthogonalize t).flatten ∧
      Submodule.span ℝ (Set.range (dyadicOrthogonalize t).flatten) =
        Submodule.span ℝ (Set.range t.flatten) := by
  induction t with
  | leaf => exact ⟨Orthonormal.of_isEmpty _, by simp⟩
  | @node n' L C R ihL ihR =>
      have hliL : LinearIndependent ℝ L.flatten :=
        hli.comp (fun idx : DyadicNodeIdx _ × Fin k ↦ (DyadicNodeIdx.left idx.1, idx.2))
          (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
            simp only [Prod.mk.injEq, DyadicNodeIdx.left.injEq] at h; exact Prod.ext h.1 h.2)
      have hliR : LinearIndependent ℝ R.flatten :=
        hli.comp (fun idx : DyadicNodeIdx _ × Fin k ↦ (DyadicNodeIdx.right idx.1, idx.2))
          (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
            simp only [Prod.mk.injEq, DyadicNodeIdx.right.injEq] at h; exact Prod.ext h.1 h.2)
      rcases hortho with ⟨hL_ortho, hR_ortho, hLR⟩
      obtain ⟨hL'_on, hL'_span⟩ := ihL hliL hL_ortho
      obtain ⟨hR'_on, hR'_span⟩ := ihR hliR hR_ortho
      let L' := dyadicOrthogonalize L; let R' := dyadicOrthogonalize R
      have hLR' : Submodule.IsOrtho (Submodule.span ℝ (Set.range L'.flatten))
          (Submodule.span ℝ (Set.range R'.flatten)) := by
        simpa [L', R', hL'_span, hR'_span] using hLR
      have hC_li := linearIndependent_dyadicRootProj hli hL'_span hR'_span
      let C' := InnerProductSpace.lowdinSymm ℝ (dyadicRootProj L' R' C)
      have hCL : ∀ i p r, ⟪C' i, L'.nodeAt p r⟫ = 0 := fun i p r ↦
        inner_eq_zero_of_span_range (fun j ↦ by
          rw [dyadicRootProj_apply, inner_sub_left, inner_sub_left,
            inner_sum_nodeAt_eq hL'_on, inner_sum_nodeAt_ortho hLR'.symm]; ring)
          (InnerProductSpace.lowdinSymm_mem_span _ i)
      have hCR : ∀ i p r, ⟪C' i, R'.nodeAt p r⟫ = 0 := fun i p r ↦
        inner_eq_zero_of_span_range (fun j ↦ by
          rw [dyadicRootProj_apply, inner_sub_left, inner_sub_left,
            inner_sum_nodeAt_ortho hLR', inner_sum_nodeAt_eq hR'_on]; ring)
          (InnerProductSpace.lowdinSymm_mem_span _ i)
      have hon : Orthonormal ℝ (dyadicOrthogonalize (DyadicSplinetTree.node L C R)).flatten := by
        rw [dyadicOrthogonalize_node]
        exact orthonormal_node hL'_on hR'_on (InnerProductSpace.orthonormal_lowdinSymm hC_li)
          hLR' hCL hCR
      refine ⟨hon, ?_⟩
      rw [dyadicOrthogonalize_node, span_node_flatten, span_node_flatten, hL'_span, hR'_span]
      change Submodule.span ℝ (Set.range L.flatten) ⊔ Submodule.span ℝ (Set.range C') ⊔
          Submodule.span ℝ (Set.range R.flatten) = _
      rw [InnerProductSpace.span_lowdinSymm hC_li]
      refine le_antisymm
        (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) le_sup_right)
        (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) le_sup_right)
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; rw [dyadicRootProj_apply]
        exact Submodule.sub_mem _ (Submodule.sub_mem _
          (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)))
          (Submodule.mem_sup_left (Submodule.mem_sup_left (hL'_span ▸ sum_nodeAt_mem_span L' _))))
          (Submodule.mem_sup_right (hR'_span ▸ sum_nodeAt_mem_span R' _))
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
        have hadd : C j = dyadicRootProj L' R' C j +
            (∑ p : DyadicNodeIdx n', ∑ i : Fin k, ⟪C j, L'.nodeAt p i⟫ • L'.nodeAt p i) +
            (∑ p : DyadicNodeIdx n', ∑ i : Fin k, ⟪C j, R'.nodeAt p i⟫ • R'.nodeAt p i) := by
          rw [dyadicRootProj_apply]; abel
        rw [hadd]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)))
          (Submodule.mem_sup_left (Submodule.mem_sup_left (hL'_span ▸ sum_nodeAt_mem_span L' _))))
          (Submodule.mem_sup_right (hR'_span ▸ sum_nodeAt_mem_span R' _))

/-- If `t.flatten` is linearly independent and `t.IsTreeOrtho`, `(dyadicOrthogonalize t).flatten`
is orthonormal. -/
theorem orthonormal_dyadicOrthogonalize {k n : ℕ} {t : DyadicSplinetTree (Fin k → H) n}
    (hli : LinearIndependent ℝ t.flatten) (hortho : t.IsTreeOrtho) :
    Orthonormal ℝ (dyadicOrthogonalize t).flatten :=
  (orthonormal_and_span_dyadicOrthogonalize t hli hortho).1

/-- If `t.flatten` is linearly independent and `t.IsTreeOrtho`, `dyadicOrthogonalize t` preserves
the linear span of `t`. -/
theorem span_dyadicOrthogonalize {k n : ℕ} {t : DyadicSplinetTree (Fin k → H) n}
    (hli : LinearIndependent ℝ t.flatten) (hortho : t.IsTreeOrtho) :
    Submodule.span ℝ (Set.range (dyadicOrthogonalize t).flatten) =
      Submodule.span ℝ (Set.range t.flatten) :=
  (orthonormal_and_span_dyadicOrthogonalize t hli hortho).2

private theorem sum_filter_nodeAt_eq_univ {k n : ℕ} (t' : DyadicSplinetTree (Fin k → H) n)
    (P : DyadicNodeIdx n → Prop) [DecidablePred P] (v : H)
    (hzero : ∀ p, ¬ P p → ∀ i, ⟪v, t'.nodeAt p i⟫ = 0) :
    (∑ p : DyadicNodeIdx n, ∑ i : Fin k, ⟪v, t'.nodeAt p i⟫ • t'.nodeAt p i) =
      ∑ p ∈ Finset.univ.filter P, ∑ i : Fin k, ⟪v, t'.nodeAt p i⟫ • t'.nodeAt p i := by
  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero p hp i, zero_smul]

/-- Localization of `dyadicRootProj` to the `2 * n` boundary nodes of `L'` and `R'`. -/
theorem dyadicRootProj_eq_localized {k n : ℕ}
    (L R : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H)
    (hL : ∀ p : DyadicNodeIdx n, ¬ p.isRightmost → ∀ i j, ⟪C j, L.nodeAt p i⟫ = 0)
    (hR : ∀ p : DyadicNodeIdx n, ¬ p.isLeftmost → ∀ i j, ⟪C j, R.nodeAt p i⟫ = 0) :
    dyadicRootProj (dyadicOrthogonalize L) (dyadicOrthogonalize R) C =
      dyadicRootProjLocalized (dyadicOrthogonalize L) (dyadicOrthogonalize R) C := by
  ext j
  rw [dyadicRootProj_apply, dyadicRootProjLocalized_apply]
  have hL' : ∀ p, ¬ p.isRightmost → ∀ i, ⟪C j, (dyadicOrthogonalize L).nodeAt p i⟫ = 0 :=
    fun p hp i ↦ inner_eq_zero_of_mem_subtreeSpan L
      (fun q hq r ↦ hL q (DyadicNodeIdx.not_isRightmost_of_mem_subtreeNodes hp hq) r j)
      (dyadicOrthogonalize_nodeAt_mem_subtreeSpan L p i)
  have hR' : ∀ p, ¬ p.isLeftmost → ∀ i, ⟪C j, (dyadicOrthogonalize R).nodeAt p i⟫ = 0 :=
    fun p hp i ↦ inner_eq_zero_of_mem_subtreeSpan R
      (fun q hq r ↦ hR q (DyadicNodeIdx.not_isLeftmost_of_mem_subtreeNodes hp hq) r j)
      (dyadicOrthogonalize_nodeAt_mem_subtreeSpan R p i)
  rw [sum_filter_nodeAt_eq_univ _ _ (C j) hL', sum_filter_nodeAt_eq_univ _ _ (C j) hR']

/-- Root localization theorem for `dyadicOrthogonalize`. -/
theorem dyadicOrthogonalize_root_eq_localized {k n : ℕ}
    (L R : DyadicSplinetTree (Fin k → H) n) (C : Fin k → H)
    (hL : ∀ p : DyadicNodeIdx n, ¬ p.isRightmost → ∀ i j, ⟪C j, L.nodeAt p i⟫ = 0)
    (hR : ∀ p : DyadicNodeIdx n, ¬ p.isLeftmost → ∀ i j, ⟪C j, R.nodeAt p i⟫ = 0) :
    (dyadicOrthogonalize (DyadicSplinetTree.node L C R)).nodeAt .root =
      InnerProductSpace.lowdinSymm ℝ
        (dyadicRootProjLocalized (dyadicOrthogonalize L) (dyadicOrthogonalize R) C) := by
  rw [dyadicOrthogonalize_node, DyadicSplinetTree.nodeAt, dyadicRootProj_eq_localized L R C hL hR]

end DyadicOrthogonalization

section PeriodicSplinet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Step 2 of the periodic splinet: orthogonal projection of `bExt` onto `t'`. -/
noncomputable def projExtra {k n : ℕ}
    (t' : DyadicSplinetTree (Fin k → H) n) (bExt : Fin k → H) (j : Fin k) : H :=
  bExt j - ∑ p : DyadicNodeIdx n, ∑ i : Fin k, ⟪bExt j, t'.nodeAt p i⟫ • t'.nodeAt p i

@[simp] theorem projExtra_apply {k n : ℕ}
    (t' : DyadicSplinetTree (Fin k → H) n) (bExt : Fin k → H) (j : Fin k) :
    projExtra t' bExt j =
      bExt j - ∑ p : DyadicNodeIdx n, ∑ i : Fin k, ⟪bExt j, t'.nodeAt p i⟫ • t'.nodeAt p i := by
  rfl

/-- Localized projection of `bExt` onto the boundary spines `p.isLeftmost ∨ p.isRightmost`. -/
noncomputable def projExtraLocalized {k n : ℕ}
    (t' : DyadicSplinetTree (Fin k → H) n) (bExt : Fin k → H) (j : Fin k) : H :=
  bExt j -
    ∑ p ∈ Finset.univ.filter (fun p : DyadicNodeIdx n ↦ p.isLeftmost ∨ p.isRightmost),
      ∑ i : Fin k, ⟪bExt j, t'.nodeAt p i⟫ • t'.nodeAt p i

@[simp] theorem projExtraLocalized_apply {k n : ℕ}
    (t' : DyadicSplinetTree (Fin k → H) n) (bExt : Fin k → H) (j : Fin k) :
    projExtraLocalized t' bExt j =
      bExt j -
        ∑ p ∈ Finset.univ.filter (fun p : DyadicNodeIdx n ↦ p.isLeftmost ∨ p.isRightmost),
          ∑ i : Fin k, ⟪bExt j, t'.nodeAt p i⟫ • t'.nodeAt p i := by
  rfl

/-- When `bExt` is orthogonal to every interior node of `t`, `projExtra (dyadicOrthogonalize t)`
uses only the `2 * n - 1` (at most `2 * n`) leftmost/rightmost boundary nodes. -/
theorem projExtra_eq_localized {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n) (bExt : Fin k → H)
    (hint : ∀ p : DyadicNodeIdx n, ¬ p.isLeftmost → ¬ p.isRightmost →
      ∀ i j, ⟪bExt j, t.nodeAt p i⟫ = 0) :
    projExtra (dyadicOrthogonalize t) bExt =
      projExtraLocalized (dyadicOrthogonalize t) bExt := by
  ext j; rw [projExtra_apply, projExtraLocalized_apply]
  have h_ortho : ∀ p : DyadicNodeIdx n, ¬ (p.isLeftmost ∨ p.isRightmost) → ∀ i,
      ⟪bExt j, (dyadicOrthogonalize t).nodeAt p i⟫ = 0 := fun p hp i ↦ by
    rw [not_or] at hp
    exact inner_eq_zero_of_mem_subtreeSpan t (fun q hq r ↦
      hint q (DyadicNodeIdx.not_isLeftmost_of_mem_subtreeNodes hp.1 hq)
        (DyadicNodeIdx.not_isRightmost_of_mem_subtreeNodes hp.2 hq) r j)
      (dyadicOrthogonalize_nodeAt_mem_subtreeSpan t p i)
  rw [sum_filter_nodeAt_eq_univ _ _ (bExt j) h_ortho]

/-- Three-step periodic dyadic splinet: regular dyadic orthogonalization of `t`, projection of
`bExt`, and Löwdin symmetric orthogonalization of `projExtra`. -/
noncomputable def periodicDyadicSplinet {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n) (bExt : Fin k → H) :
    DyadicNodeIdx n × Fin k ⊕ Fin k → H :=
  Sum.elim (dyadicOrthogonalize t).flatten
    (InnerProductSpace.lowdinSymm ℝ (projExtra (dyadicOrthogonalize t) bExt))

@[simp] theorem periodicDyadicSplinet_apply_inl {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n) (bExt : Fin k → H) (idx : DyadicNodeIdx n × Fin k) :
    periodicDyadicSplinet t bExt (Sum.inl idx) = (dyadicOrthogonalize t).flatten idx := by
  rfl

@[simp] theorem periodicDyadicSplinet_apply_inr {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n) (bExt : Fin k → H) (j : Fin k) :
    periodicDyadicSplinet t bExt (Sum.inr j) =
      InnerProductSpace.lowdinSymm ℝ (projExtra (dyadicOrthogonalize t) bExt) j := by
  rfl

private theorem linearIndependent_projExtra {k n : ℕ}
    {t : DyadicSplinetTree (Fin k → H) n} {bExt : Fin k → H}
    (hli : LinearIndependent ℝ (Sum.elim t.flatten bExt))
    (hspan : Submodule.span ℝ (Set.range (dyadicOrthogonalize t).flatten) =
      Submodule.span ℝ (Set.range t.flatten)) :
    LinearIndependent ℝ (projExtra (dyadicOrthogonalize t) bExt) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let t' := dyadicOrthogonalize t
  let w : H := ∑ r : Fin k, g r •
    (∑ p : DyadicNodeIdx n, ∑ i : Fin k, ⟪bExt r, t'.nodeAt p i⟫ • t'.nodeAt p i)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (show w ∈ _ by
    rw [← hspan]; exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
      (sum_nodeAt_mem_span t' _))
  have hsum_eq : (∑ r : Fin k, g r • bExt r) - w = 0 := by
    simpa [projExtra_apply, w, smul_sub, Finset.sum_sub_distrib] using hg
  let coeff : DyadicNodeIdx n × Fin k ⊕ Fin k → ℝ := Sum.elim (fun a ↦ -α a) g
  have hzero : ∑ idx, coeff idx • Sum.elim t.flatten bExt idx = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [coeff, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib, hα]
    simpa [sub_eq_add_neg, add_comm] using hsum_eq
  simpa [coeff] using Fintype.linearIndependent_iff.mp hli coeff hzero (Sum.inr j)

/-- Orthonormality of the three-step periodic dyadic splinet. -/
theorem orthonormal_periodicDyadicSplinet {k n : ℕ}
    {t : DyadicSplinetTree (Fin k → H) n} {bExt : Fin k → H}
    (hli : LinearIndependent ℝ (Sum.elim t.flatten bExt)) (hortho : t.IsTreeOrtho) :
    Orthonormal ℝ (periodicDyadicSplinet t bExt) := by
  have hli_t : LinearIndependent ℝ t.flatten := hli.comp Sum.inl Sum.inl_injective
  have ht'_on := orthonormal_dyadicOrthogonalize hli_t hortho
  have hb_li := linearIndependent_projExtra hli (span_dyadicOrthogonalize hli_t hortho)
  have hb'_on := InnerProductSpace.orthonormal_lowdinSymm hb_li
  have hcross : ∀ j (a : DyadicNodeIdx n × Fin k),
      ⟪InnerProductSpace.lowdinSymm ℝ (projExtra (dyadicOrthogonalize t) bExt) j,
        (dyadicOrthogonalize t).flatten a⟫ = 0 := fun j a ↦ by
    refine Submodule.span_induction (fun _ ⟨r, hr⟩ ↦ ?_) (inner_zero_left _)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero])
      (InnerProductSpace.lowdinSymm_mem_span _ j)
    rw [← hr, projExtra_apply, DyadicSplinetTree.flatten, inner_sub_left,
      inner_sum_nodeAt_eq ht'_on, sub_self]
  rw [orthonormal_iff_ite]
  rintro (a | j) (b | j')
  · simpa using orthonormal_iff_ite.mp ht'_on a b
  · simp only [periodicDyadicSplinet_apply_inl, periodicDyadicSplinet_apply_inr,
      reduceCtorEq, ↓reduceIte]
    rw [real_inner_comm]; exact hcross j' a
  · simp only [periodicDyadicSplinet_apply_inl, periodicDyadicSplinet_apply_inr,
      reduceCtorEq, ↓reduceIte]
    exact hcross j b
  · simpa using orthonormal_iff_ite.mp hb'_on j j'

private theorem span_sum_elim {α β : Type*} (f : α → H) (g : β → H) :
    Submodule.span ℝ (Set.range (Sum.elim f g)) =
      Submodule.span ℝ (Set.range f) ⊔ Submodule.span ℝ (Set.range g) := by
  rw [Set.Sum.elim_range, Submodule.span_union]

/-- Span preservation of the three-step periodic dyadic splinet. -/
theorem span_periodicDyadicSplinet {k n : ℕ}
    {t : DyadicSplinetTree (Fin k → H) n} {bExt : Fin k → H}
    (hli : LinearIndependent ℝ (Sum.elim t.flatten bExt)) (hortho : t.IsTreeOrtho) :
    Submodule.span ℝ (Set.range (periodicDyadicSplinet t bExt)) =
      Submodule.span ℝ (Set.range (Sum.elim t.flatten bExt)) := by
  have hli_t : LinearIndependent ℝ t.flatten := hli.comp Sum.inl Sum.inl_injective
  have ht'_span := span_dyadicOrthogonalize hli_t hortho
  have hb_li := linearIndependent_projExtra hli ht'_span
  rw [periodicDyadicSplinet, span_sum_elim, span_sum_elim, ht'_span,
    InnerProductSpace.span_lowdinSymm hb_li]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; rw [projExtra_apply]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.mem_sup_left (ht'_span ▸ sum_nodeAt_mem_span (dyadicOrthogonalize t) _))
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    have hadd : bExt j = projExtra (dyadicOrthogonalize t) bExt j +
        ∑ p : DyadicNodeIdx n, ∑ i : Fin k, ⟪bExt j, (dyadicOrthogonalize t).nodeAt p i⟫ •
          (dyadicOrthogonalize t).nodeAt p i := by rw [projExtra_apply]; abel
    rw [hadd]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.mem_sup_left (ht'_span ▸ sum_nodeAt_mem_span (dyadicOrthogonalize t) _))

/-- The dimension (`Module.finrank`) of the periodic dyadic splinet subspace is `k * 2 ^ n`. -/
theorem finrank_span_periodicDyadicSplinet {k n : ℕ}
    {t : DyadicSplinetTree (Fin k → H) n} {bExt : Fin k → H}
    (hli : LinearIndependent ℝ (Sum.elim t.flatten bExt)) (hortho : t.IsTreeOrtho) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (periodicDyadicSplinet t bExt))) =
      k * 2 ^ n := by
  rw [finrank_span_eq_card (orthonormal_periodicDyadicSplinet hli hortho).linearIndependent]
  simp only [Fintype.card_sum, Fintype.card_prod, card_dyadicNodeIdx, Fintype.card_fin]
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow; zify [hpow]; ring

/-- Any linear boundary-jump functional `Δ : H →ₗ[ℝ] W` vanishing on `t` and `bExt` vanishes
on the entire span of `periodicDyadicSplinet t bExt`. -/
theorem periodicBoundary_preserved_dyadicSplinet {k n : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℝ W] (Δ : H →ₗ[ℝ] W)
    {t : DyadicSplinetTree (Fin k → H) n} {bExt : Fin k → H}
    (ht : ∀ p i, Δ (t.nodeAt p i) = 0) (hb : ∀ j, Δ (bExt j) = 0)
    (x : H) (hx : x ∈ Submodule.span ℝ (Set.range (periodicDyadicSplinet t bExt))) :
    Δ x = 0 := by
  have hker0 : Submodule.span ℝ (Set.range (Sum.elim t.flatten bExt)) ≤ LinearMap.ker Δ := by
    rw [Submodule.span_le]
    rintro _ ⟨a | j, rfl⟩
    · exact ht a.1 a.2
    · exact hb j
  change x ∈ LinearMap.ker Δ
  refine (Submodule.span_le.mpr ?_) hx
  rintro _ ⟨idx, rfl⟩
  refine hker0 ?_
  rw [Set.Sum.elim_range, Submodule.span_union]
  cases idx with
  | inl a => exact Submodule.mem_sup_left (dyadicOrthogonalize_mem_span t a.1 a.2)
  | inr j =>
      refine (Submodule.span_le.mpr ?_)
        (InnerProductSpace.lowdinSymm_mem_span (𝕜 := ℝ) (projExtra (dyadicOrthogonalize t) bExt) j)
      rintro _ ⟨r, rfl⟩; rw [projExtra_apply]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩))
        (Submodule.mem_sup_left (Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (dyadicOrthogonalize_mem_span t p i)))

end PeriodicSplinet

section OrthogonalProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem sub_sum_inner_mem_orthogonal {ι : Type*} [Fintype ι]
    {ψ : ι → H} (hψ : Orthonormal ℝ ψ) (f : H) :
    ∀ w ∈ Submodule.span ℝ (Set.range ψ), ⟪f - ∑ i, ⟪f, ψ i⟫ • ψ i, w⟫ = 0 := by
  intro w hw
  classical
  refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ ?_) (inner_zero_right _)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
  rw [← hj, inner_sub_left, sum_inner]
  simp_rw [inner_smul_left, RCLike.conj_to_real]
  simp [orthonormal_iff_ite.mp hψ, Finset.sum_ite_eq']

/-- Any finite orthonormal family spans a subspace admitting an orthogonal projection without
assuming ambient completeness of `H`. -/
theorem hasOrthogonalProjection_span_orthonormal {ι : Type*} [Finite ι]
    {ψ : ι → H} (hψ : Orthonormal ℝ ψ) :
    (Submodule.span ℝ (Set.range ψ)).HasOrthogonalProjection :=
  have := Fintype.ofFinite ι
  ⟨fun f ↦ ⟨∑ i, ⟪f, ψ i⟫ • ψ i,
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
    (Submodule.mem_orthogonal' (Submodule.span ℝ (Set.range ψ)) _).mpr
      (sub_sum_inner_mem_orthogonal hψ f)⟩⟩

/-- Direct identification of `∑ i, ⟪f, ψ i⟫ • ψ i` with Mathlib's orthogonal projection
`(Submodule.span ℝ (Set.range ψ)).starProjection f`. -/
theorem starProjection_eq_sum_orthonormal {ι : Type*} [Fintype ι]
    {ψ : ι → H} (hψ : Orthonormal ℝ ψ)
    [(Submodule.span ℝ (Set.range ψ)).HasOrthogonalProjection] (f : H) :
    (Submodule.span ℝ (Set.range ψ)).starProjection f = ∑ i, ⟪f, ψ i⟫ • ψ i :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (sub_sum_inner_mem_orthogonal hψ f)

end OrthogonalProjection

section ComplexityAndSupport

/-- Inner-product count for sequential one-sided block Gram–Schmidt on `2^n - 1` `k`-tuplets. -/
@[expose] def oneSidedGSRegularCount (n k : ℕ) : ℕ :=
  (2 ^ n - 1) * (k * (k - 1) / 2) + (2 ^ n - 2) * k ^ 2

/-- Inner-product count for orthogonalizing the extra periodic `k`-tuplet after one-sided GS. -/
@[expose] def oneSidedGSExtraCount (n k : ℕ) : ℕ :=
  (2 ^ n - 1) * k ^ 2 + k * (k - 1) / 2

/-- Recursive inner-product count for the dyadic regular splinet of height `n`. -/
@[expose] def dyadicRegularInnerProds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => 2 * dyadicRegularInnerProds n k + k * (k - 1) / 2 + 2 * n * k ^ 2

/-- Inner-product count for the localized extra periodic `k`-tuplet in the dyadic splinet. -/
@[expose] def dyadicExtraInnerProds (n k : ℕ) : ℕ :=
  (2 * n - 1) * k ^ 2 + k * (k - 1) / 2

private theorem two_mul_choose_two (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rcases k with _ | k
      · simp
      · have h : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        have hih : 2 * ((k + 1) * k / 2) = (k + 1) * k := by simpa using ih
        rw [show k + 1 + 1 - 1 = k + 1 by omega, h, Nat.add_mul_div_left _ _ (by omega)]
        omega

private theorem dyadicRegularInnerProds_closed (n k : ℕ) :
    dyadicRegularInnerProds n k =
      (2 ^ n - 1) * (k * (k - 1) / 2) + 2 * (2 ^ n - n - 1) * k ^ 2 := by
  induction n with
  | zero => simp [dyadicRegularInnerProds]
  | succ n ih =>
      rw [dyadicRegularInnerProds, ih]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (@Nat.lt_two_pow_self n)
      set P := 2 ^ n
      have hP : 2 ^ (n + 1) = 2 * P := by rw [pow_succ']
      rw [hP, Nat.sub_sub P n 1, Nat.sub_sub (2 * P) (n + 1) 1]
      zify [h1, h2, show n + 1 + 1 ≤ 2 * P by omega, show 1 ≤ 2 * P by omega]
      ring

/-- Level-by-level summation formula for `dyadicRegularInnerProds`. -/
theorem dyadicRegularInnerProds_eq_sum (n k : ℕ) :
    dyadicRegularInnerProds n k =
      ∑ l ∈ Finset.range n, 2 ^ (n - 1 - l) * (k * (k - 1) / 2 + 2 * l * k ^ 2) := by
  induction n with
  | zero => simp [dyadicRegularInnerProds]
  | succ n ih =>
      rw [dyadicRegularInnerProds, ih, Finset.sum_range_succ, Nat.add_sub_cancel]
      simp only [Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      have hcongr :
          ∑ x ∈ Finset.range n, 2 * (2 ^ (n - 1 - x) * (k * (k - 1) / 2 + 2 * x * k ^ 2)) =
            ∑ l ∈ Finset.range n, 2 ^ (n - l) * (k * (k - 1) / 2 + 2 * l * k ^ 2) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlt : l < n := Finset.mem_range.mp hl
        rw [show n - l = (n - 1 - l) + 1 by omega, pow_succ']; ring
      rw [hcongr]; ring

/-- Closed-form identity:
`2 * dyadicRegularInnerProds n k + (5 * k^2 - k) + 4 * k^2 * n = (5 * k - 1) * (k * 2^n)`. -/
theorem dyadicRegularInnerProds_formula (n k : ℕ) :
    2 * dyadicRegularInnerProds n k + (5 * k ^ 2 - k) + 4 * k ^ 2 * n =
      (5 * k - 1) * (k * 2 ^ n) := by
  rw [dyadicRegularInnerProds_closed]
  rcases k with _ | k
  · simp
  have hdiv := two_mul_choose_two (k + 1)
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (@Nat.lt_two_pow_self n)
  have hk1 : 1 ≤ 5 * (k + 1) := by omega
  have hk2 : k + 1 ≤ 5 * (k + 1) ^ 2 := by nlinarith
  set P := 2 ^ n
  set c := (k + 1) * (k + 1 - 1) / 2
  have hc : (2 * c : ℤ) = ((k + 1) * k : ℕ) := by exact_mod_cast hdiv
  rw [Nat.sub_sub P n 1]
  zify [h1, h2, hk1, hk2]
  have hsplit : (2 : ℤ) * (((P : ℤ) - 1) * (c : ℤ) +
      2 * ((P : ℤ) - ((n : ℤ) + 1)) * ((k : ℤ) + 1) ^ 2) =
      ((P : ℤ) - 1) * (2 * (c : ℤ)) +
      4 * ((P : ℤ) - ((n : ℤ) + 1)) * ((k : ℤ) + 1) ^ 2 := by ring
  rw [hsplit, hc]
  push_cast; ring

/-- Total periodic inner-product count is invariant between one-sided block GS and the dyadic
splinet. -/
theorem oneSidedGS_total_eq_dyadic_total (n k : ℕ) :
    oneSidedGSRegularCount n k + oneSidedGSExtraCount n k =
      dyadicRegularInnerProds n k + dyadicExtraInnerProds n k := by
  rw [dyadicRegularInnerProds_closed]
  rcases n with _ | n
  · simp [oneSidedGSRegularCount, oneSidedGSExtraCount, dyadicExtraInnerProds]
  have hpow1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have hpow2 : 2 ≤ 2 ^ (n + 1) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow3 : n + 2 ≤ 2 ^ (n + 1) := Nat.succ_le_of_lt (@Nat.lt_two_pow_self (n + 1))
  have hn1 : 1 ≤ 2 * (n + 1) := by omega
  simp only [oneSidedGSRegularCount, oneSidedGSExtraCount, dyadicExtraInnerProds]
  set P := 2 ^ (n + 1)
  rw [Nat.sub_sub P (n + 1) 1]
  zify [hpow1, hpow2, hpow3, hn1]
  ring

/-- On the extra periodic step, the localized dyadic count is at most `oneSidedGSExtraCount`. -/
theorem dyadicExtraInnerProds_le_oneSidedGSExtraCount (n k : ℕ) :
    dyadicExtraInnerProds n k ≤ oneSidedGSExtraCount n k := by
  simp only [dyadicExtraInnerProds, oneSidedGSExtraCount]
  refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _
  induction n with
  | zero => simp
  | succ n _ => have h : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (@Nat.lt_two_pow_self n); omega

/-- Strict inner-product savings on the extra periodic step for `3 ≤ n` and `1 ≤ k`. -/
theorem dyadicExtraInnerProds_lt_oneSidedGSExtraCount {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    dyadicExtraInnerProds n k < oneSidedGSExtraCount n k := by
  simp only [dyadicExtraInnerProds, oneSidedGSExtraCount]
  refine Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hk 2)) _
  have hlt : 2 * n < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ']; omega
  omega

/-- Relative total support of a height-`n` regular dyadic splinet of order `k`: `k * n`. -/
@[expose] def dyadicRegularSupportCount (n k : ℕ) : ℕ := k * n

/-- Relative total support of a height-`n` periodic dyadic splinet of order `k`: `k * (n + 1)`. -/
@[expose] def dyadicPeriodicSupportCount (n k : ℕ) : ℕ := k * (n + 1)

/-- In-order `k`-tuplet index of node `p : DyadicNodeIdx n` in `{0, ..., 2^n - 2}`. -/
@[expose] def dyadicInOrderIdx : {n : ℕ} → DyadicNodeIdx n → ℕ
  | 0, p => nomatch p
  | n + 1, .root => 2 ^ n - 1
  | _ + 1, .left p => dyadicInOrderIdx p
  | n + 1, .right p => 2 ^ n + dyadicInOrderIdx p

/-- Subtree knot-block interval `(a, b)` of node `p : DyadicNodeIdx n`. -/
@[expose] def dyadicSubtreeRange : (n : ℕ) → DyadicNodeIdx n → ℕ × ℕ
  | 0, p => nomatch p
  | n + 1, .root => (0, 2 ^ (n + 1))
  | n + 1, .left p => dyadicSubtreeRange n p
  | n + 1, .right p => let ab := dyadicSubtreeRange n p; (2 ^ n + ab.1, 2 ^ n + ab.2)

/-- Endpoints of `dyadicSubtreeRange n p` lie in `[0, 2 ^ n]`. -/
theorem dyadicSubtreeRange_bounds {n : ℕ} (p : DyadicNodeIdx n) :
    (dyadicSubtreeRange n p).1 < (dyadicSubtreeRange n p).2 ∧
      (dyadicSubtreeRange n p).2 ≤ 2 ^ n := by
  induction p with
  | root => exact ⟨Nat.two_pow_pos _, le_rfl⟩
  | left p ih => exact ⟨ih.1, ih.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))⟩
  | right p ih => rw [dyadicSubtreeRange, pow_succ']; exact ⟨by omega, by omega⟩

/-- Every node's B-spline block lies inside its `dyadicSubtreeRange`. -/
theorem dyadicInOrderIdx_mem_subtreeRange {n : ℕ} (p : DyadicNodeIdx n) :
    (dyadicSubtreeRange n p).1 ≤ dyadicInOrderIdx p ∧
      dyadicInOrderIdx p + 2 ≤ (dyadicSubtreeRange n p).2 := by
  induction p with
  | @root n' =>
      have hpow : 1 ≤ 2 ^ n' := Nat.one_le_two_pow
      rw [dyadicSubtreeRange, dyadicInOrderIdx, pow_succ']; omega
  | left p ih => exact ih
  | right p ih => rw [dyadicSubtreeRange, dyadicInOrderIdx]; exact ⟨by omega, by omega⟩

private noncomputable def dyadicBSplineTreeAux (knots : ℕ → ℝ) (k off : ℕ) :
    (m : ℕ) → DyadicSplinetTree (Fin k → (ℝ → ℝ)) m
  | 0 => .leaf
  | m + 1 =>
      .node (dyadicBSplineTreeAux knots k off m)
        (fun j x ↦ BSpline.basis knots (k - 1) ((off + (2 ^ m - 1)) * k + j) x)
        (dyadicBSplineTreeAux knots k (off + 2 ^ m) m)

/-- Canonical regular dyadic tree of Cox–de Boor B-splines of order `k` over `knots`. -/
noncomputable def dyadicBSplineTree (knots : ℕ → ℝ) (k n : ℕ) :
    DyadicSplinetTree (Fin k → (ℝ → ℝ)) n :=
  dyadicBSplineTreeAux knots k 0 n

private theorem dyadicBSplineTreeAux_nodeAt {knots : ℕ → ℝ} {k : ℕ} (off m : ℕ)
    (p : DyadicNodeIdx m) (j : Fin k) (x : ℝ) :
    (dyadicBSplineTreeAux knots k off m).nodeAt p j x =
      BSpline.basis knots (k - 1) ((off + dyadicInOrderIdx p) * k + j) x := by
  induction p generalizing off with
  | root => rfl
  | left p ih => exact ih off
  | right p ih =>
      simp only [dyadicBSplineTreeAux, DyadicSplinetTree.nodeAt, dyadicInOrderIdx]
      rw [ih (off + 2 ^ _), add_assoc]

/-- Exact B-spline formula for each node of `dyadicBSplineTree`. -/
@[simp] theorem dyadicBSplineTree_nodeAt {knots : ℕ → ℝ} {k n : ℕ} (p : DyadicNodeIdx n)
    (j : Fin k) (x : ℝ) :
    (dyadicBSplineTree knots k n).nodeAt p j x =
      BSpline.basis knots (k - 1) (dyadicInOrderIdx p * k + j) x := by
  simpa [dyadicBSplineTree] using dyadicBSplineTreeAux_nodeAt 0 n p j x

private theorem dyadicSubtreeRange_subset_of_mem {n : ℕ} {p q : DyadicNodeIdx n}
    (hq : q ∈ p.subtreeNodes) :
    (dyadicSubtreeRange n p).1 ≤ (dyadicSubtreeRange n q).1 ∧
      (dyadicSubtreeRange n q).2 ≤ (dyadicSubtreeRange n p).2 := by
  induction p with
  | root => exact ⟨Nat.zero_le _, (dyadicSubtreeRange_bounds q).2⟩
  | left p ih => rcases hq with ⟨q', hq', rfl⟩; exact ih hq'
  | right p ih =>
      rcases hq with ⟨q', hq', rfl⟩
      have h := ih hq'
      rw [dyadicSubtreeRange, dyadicSubtreeRange]
      exact ⟨Nat.add_le_add_left h.1 _, Nat.add_le_add_left h.2 _⟩

/-- On any monotone knot sequence (`1 ≤ k`), every Cox–de Boor B-spline in the subtree of `p`
is supported inside `[knots (a * k), knots (b * k))`. -/
theorem dyadicBSpline_support_subset_subtreeRange {knots : ℕ → ℝ} (hmono : Monotone knots)
    {k n : ℕ} (hk : 1 ≤ k) {p q : DyadicNodeIdx n} (hq : q ∈ p.subtreeNodes) (j : Fin k)
    {x : ℝ} (hne : (dyadicBSplineTree knots k n).nodeAt q j x ≠ 0) :
    x ∈ Set.Ico (knots ((dyadicSubtreeRange n p).1 * k))
      (knots ((dyadicSubtreeRange n p).2 * k)) := by
  rw [dyadicBSplineTree_nodeAt] at hne
  have hmem := BSpline.mem_Ico_of_basis_ne_zero hmono hne
  have hsub := dyadicSubtreeRange_subset_of_mem hq
  have hidx := dyadicInOrderIdx_mem_subtreeRange q
  have hleft_idx : (dyadicSubtreeRange n p).1 * k ≤ dyadicInOrderIdx q * k + j := by
    have := Nat.mul_le_mul_right k (hsub.1.trans hidx.1); omega
  have hright_idx : dyadicInOrderIdx q * k + j + (k - 1) + 1 ≤
      (dyadicSubtreeRange n p).2 * k := by
    have hj : (j : ℕ) + 1 ≤ k := j.isLt
    have hmul := Nat.mul_le_mul_right k (hidx.2.trans hsub.2)
    have hkm : dyadicInOrderIdx q * k + (j : ℕ) + (k - 1) + 1 =
        dyadicInOrderIdx q * k + (j : ℕ) + k := by omega
    rw [hkm]; nlinarith
  exact ⟨(hmono hleft_idx).trans hmem.1, lt_of_lt_of_le hmem.2 (hmono hright_idx)⟩

private theorem sum_subtreeRange_length (knots : ℕ → ℝ) (n k : ℕ) :
    (∑ p : DyadicNodeIdx n,
      (knots ((dyadicSubtreeRange n p).2 * k) - knots ((dyadicSubtreeRange n p).1 * k))) =
      (n : ℝ) * (knots (k * 2 ^ n) - knots 0) := by
  induction n generalizing knots with
  | zero => simp
  | succ n ih =>
      rw [sum_dyadicNodeIdx_succ]
      simp only [dyadicSubtreeRange, zero_mul]
      have hL := ih knots
      let knotsR : ℕ → ℝ := fun m ↦ knots (k * 2 ^ n + m)
      have hR_raw := ih knotsR
      have hR : (∑ p : DyadicNodeIdx n,
          (knots ((2 ^ n + (dyadicSubtreeRange n p).2) * k) -
            knots ((2 ^ n + (dyadicSubtreeRange n p).1) * k))) =
          (n : ℝ) * (knots (k * 2 ^ (n + 1)) - knots (k * 2 ^ n)) := by
        have hstep : k * 2 ^ n + k * 2 ^ n = k * 2 ^ (n + 1) := by rw [pow_succ']; ring
        have hmul (x : ℕ) : (2 ^ n + x) * k = k * 2 ^ n + x * k := by ring
        simpa [knotsR, hmul, hstep] using hR_raw
      rw [hL, hR, show 2 ^ (n + 1) * k = k * 2 ^ (n + 1) from mul_comm _ _]
      push_cast; ring

/-- Exact telescoping support length over all `k * (2^n - 1)` regular dyadic splinets. -/
theorem dyadicRegularSupport_eq_mul (knots : ℕ → ℝ) (n k : ℕ) :
    (∑ _j : Fin k, ∑ p : DyadicNodeIdx n,
      (knots ((dyadicSubtreeRange n p).2 * k) - knots ((dyadicSubtreeRange n p).1 * k))) =
      (dyadicRegularSupportCount n k : ℝ) * (knots (k * 2 ^ n) - knots 0) := by
  simp only [sum_subtreeRange_length, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    dyadicRegularSupportCount, Nat.cast_mul]; ring

/-- Relative total support of the regular dyadic splinet on any monotone knot lattice with
`knots 0 < knots (k * 2 ^ n)` equals `dyadicRegularSupportCount n k = k * n`. -/
theorem dyadicRegularSupportCount_eq (knots : ℕ → ℝ) {n k : ℕ}
    (hdom : knots 0 < knots (k * 2 ^ n)) :
    (∑ _j : Fin k, ∑ p : DyadicNodeIdx n,
        (knots ((dyadicSubtreeRange n p).2 * k) - knots ((dyadicSubtreeRange n p).1 * k))) /
        (knots (k * 2 ^ n) - knots 0) =
      (dyadicRegularSupportCount n k : ℝ) := by
  rw [dyadicRegularSupport_eq_mul]
  have hne : knots (k * 2 ^ n) - knots 0 ≠ 0 := sub_ne_zero.mpr hdom.ne'
  field_simp [hne]

/-- Relative total support of the periodic dyadic splinet on any monotone knot lattice with
`knots 0 < knots (k * 2 ^ n)` equals `dyadicPeriodicSupportCount n k = k * (n + 1)`. -/
theorem dyadicPeriodicSupportCount_eq (knots : ℕ → ℝ) {n k : ℕ}
    (hdom : knots 0 < knots (k * 2 ^ n)) :
    ((∑ _j : Fin k, ∑ p : DyadicNodeIdx n,
        (knots ((dyadicSubtreeRange n p).2 * k) - knots ((dyadicSubtreeRange n p).1 * k))) +
        ∑ _j : Fin k, (knots (k * 2 ^ n) - knots 0)) /
        (knots (k * 2 ^ n) - knots 0) =
      (dyadicPeriodicSupportCount n k : ℝ) := by
  rw [dyadicRegularSupport_eq_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hne : knots (k * 2 ^ n) - knots 0 ≠ 0 := sub_ne_zero.mpr hdom.ne'
  rw [← add_mul, mul_div_cancel_right₀ _ hne]
  simp only [dyadicRegularSupportCount, dyadicPeriodicSupportCount, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]; ring

end ComplexityAndSupport

section Witness

/-- Concrete non-vacuous `n = 2`, `k = 1` regular dyadic tree in `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def dyadicWitnessTree :
    DyadicSplinetTree (Fin 1 → EuclideanSpace ℝ (Fin 5)) 2 :=
  let e := EuclideanSpace.basisFun (Fin 5) ℝ
  .node (.node .leaf (fun _ ↦ e 0) .leaf)
    (fun _ ↦ e 0 + e 1 + e 3) (.node .leaf (fun _ ↦ e 3) .leaf)

/-- Concrete non-vacuous extra periodic `1`-tuplet in `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def dyadicWitnessExtra : Fin 1 → EuclideanSpace ℝ (Fin 5) :=
  let e := EuclideanSpace.basisFun (Fin 5) ℝ
  fun _ ↦ e 0 + e 2 + e 3

private theorem witness_coord_eq (g : DyadicNodeIdx 2 × Fin 1 ⊕ Fin 1 → ℝ) (m : Fin 5) :
    (∑ i, g i • Sum.elim dyadicWitnessTree.flatten dyadicWitnessExtra i) m =
      g (Sum.inl (.root, 0)) * (if m = 0 then 1 else 0) +
      g (Sum.inl (.root, 0)) * (if m = 1 then 1 else 0) +
      g (Sum.inl (.root, 0)) * (if m = 3 then 1 else 0) +
      g (Sum.inl (.left .root, 0)) * (if m = 0 then 1 else 0) +
      g (Sum.inl (.right .root, 0)) * (if m = 3 then 1 else 0) +
      g (Sum.inr 0) * (if m = 0 then 1 else 0) +
      g (Sum.inr 0) * (if m = 2 then 1 else 0) +
      g (Sum.inr 0) * (if m = 3 then 1 else 0) := by
  have hzero0 : ∀ f : DyadicNodeIdx 0 → EuclideanSpace ℝ (Fin 5),
      (∑ p : DyadicNodeIdx 0, f p) = 0 := fun f ↦ Fintype.sum_eq_zero f fun p ↦ nomatch p
  have hsum : (∑ i, g i • Sum.elim dyadicWitnessTree.flatten dyadicWitnessExtra i) =
      g (Sum.inl (.root, 0)) •
        (EuclideanSpace.single (0 : Fin 5) (1 : ℝ) + EuclideanSpace.single 1 1 +
          EuclideanSpace.single 3 1) +
      g (Sum.inl (.left .root, 0)) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
      g (Sum.inl (.right .root, 0)) • EuclideanSpace.single (3 : Fin 5) (1 : ℝ) +
      g (Sum.inr 0) •
        (EuclideanSpace.single (0 : Fin 5) (1 : ℝ) + EuclideanSpace.single 2 1 +
          EuclideanSpace.single 3 1) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [sum_dyadicNodeIdx_succ, Fin.sum_univ_one,
      Sum.elim_inl, Sum.elim_inr, DyadicSplinetTree.flatten, dyadicWitnessTree,
      dyadicWitnessExtra, DyadicSplinetTree.nodeAt, EuclideanSpace.basisFun_apply, hzero0,
      add_zero]
  rw [hsum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  ring

/-- Joint linear independence of `dyadicWitnessTree` and `dyadicWitnessExtra`. -/
theorem linearIndependent_dyadicWitness :
    LinearIndependent ℝ (Sum.elim dyadicWitnessTree.flatten dyadicWitnessExtra) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg idx
  have hc : ∀ m : Fin 5, (∑ i, g i • Sum.elim dyadicWitnessTree.flatten
      dyadicWitnessExtra i) m = 0 := fun m ↦ by rw [hg]; simp
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  simp only [witness_coord_eq] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  rcases idx with ⟨p, j⟩ | j
  · obtain rfl := Fin.eq_zero j
    rcases p with _ | p | p
    · linarith
    · rcases p with _ | p | p
      · linarith
      · exact nomatch p
      · exact nomatch p
    · rcases p with _ | p | p
      · linarith
      · exact nomatch p
      · exact nomatch p
  · obtain rfl := Fin.eq_zero j
    linarith

/-- Tree orthogonality and periodic boundary-functional preservation witness. -/
theorem dyadicWitness_orthonormal_and_boundary_preserved :
    Orthonormal ℝ (periodicDyadicSplinet dyadicWitnessTree dyadicWitnessExtra) ∧
      ∀ x ∈ Submodule.span ℝ (Set.range (periodicDyadicSplinet dyadicWitnessTree
        dyadicWitnessExtra)), (EuclideanSpace.proj (𝕜 := ℝ) 4) x = 0 := by
  have hortho : dyadicWitnessTree.IsTreeOrtho := by
    refine ⟨⟨trivial, trivial, by simp⟩, ⟨trivial, trivial, by simp⟩, ?_⟩
    rw [Submodule.isOrtho_span]
    rintro _ ⟨⟨p₁, i₁⟩, rfl⟩ _ ⟨⟨p₂, i₂⟩, rfl⟩
    have hp₁ : p₁ = .root := by
      rcases p₁ with _ | p | p
      · rfl
      · exact nomatch p
      · exact nomatch p
    have hp₂ : p₂ = .root := by
      rcases p₂ with _ | p | p
      · rfl
      · exact nomatch p
      · exact nomatch p
    subst hp₁ hp₂
    simp [DyadicSplinetTree.flatten, DyadicSplinetTree.nodeAt,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  refine ⟨orthonormal_periodicDyadicSplinet linearIndependent_dyadicWitness hortho,
    fun x hx ↦ ?_⟩
  refine periodicBoundary_preserved_dyadicSplinet
    ((EuclideanSpace.proj (𝕜 := ℝ) 4 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).toLinearMap) ?_ ?_ x hx
  · intro p i
    rcases p with _ | p | p
    · fin_cases i; simp [dyadicWitnessTree, DyadicSplinetTree.nodeAt,
        EuclideanSpace.basisFun_apply]
    · rcases p with _ | p | p
      · fin_cases i; simp [dyadicWitnessTree, DyadicSplinetTree.nodeAt,
          EuclideanSpace.basisFun_apply]
      · exact nomatch p
      · exact nomatch p
    · rcases p with _ | p | p
      · fin_cases i; simp [dyadicWitnessTree, DyadicSplinetTree.nodeAt,
          EuclideanSpace.basisFun_apply]
      · exact nomatch p
      · exact nomatch p
  · intro j; fin_cases j; simp [dyadicWitnessExtra, EuclideanSpace.basisFun_apply]

end Witness

end BSpline
