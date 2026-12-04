module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Axis-Aligned Binary Regression Trees and Tree Structure Ensembles

This module develops finite axis-aligned binary regression trees and tree structure ensembles
(TSEs) over finite discrete product grids $\mathcal{X} = \mathrm{Fin}\, d \to \mathrm{Fin}\, B$.
A regression tree recursively partitions $\mathcal{X}$ by coordinate threshold tests
$x_v \le t$ versus $x_v > t$. A tree is *proper* if every leaf cell is nonempty.

## Main declarations

- `RegressionTree.TreeStructure`: inductive type of axis-aligned binary regression trees on
  `Fin d → Fin B`.
- `RegressionTree.TreeStructure.numLeaves`, `RegressionTree.TreeStructure.numInternal`,
  `RegressionTree.TreeStructure.depth`: leaf count, internal-node count, and depth, with
  `numLeaves_pos`, `numLeaves_eq_numInternal_add_one`, and `depth_lt_numLeaves`.
- `RegressionTree.TreeStructure.ProperOn`, `RegressionTree.TreeStructure.ProperOnFinset`,
  `RegressionTree.TreeStructure.Proper`: nonempty-leaf properness predicates, decidability,
  cardinality bounds (`numLeaves_le_card_of_properOn`, `depth_lt_card_of_properOn`), and
  finiteness of `RegressionTree.ProperTreeStructure` (`instFintypeProperTreeStructure`).
- `RegressionTree.TreeStructure.leafCellOn`, `RegressionTree.TreeStructure.leafCell`,
  `RegressionTree.TreeStructure.leafIndex`, `RegressionTree.TreeStructure.eval`: leaf cell
  partitioning, point routing, pairwise disjointness, full coverage, nonemptiness for proper
  trees, and piecewise-constant evaluation.
- `RegressionTree.TreeStructure.rootSplit`, `RegressionTree.TreeStructure.hasSplit`,
  `RegressionTree.TreeStructure.splitsOnFeature`, `RegressionTree.TreeStructure.splitFeatures`:
  split queries and active split features, together with full-grid singleton-leaf realization
  (`RegressionTree.exists_proper_singleton_leaves`).
- `RegressionTree.TreeStructureEnsemble`, `RegressionTree.TreeStructureEnsemble.LeafIdx`,
  `RegressionTree.TreeStructureEnsemble.totalLeaves`, `RegressionTree.TreeStructureEnsemble.eval`,
  `RegressionTree.TreeStructureEnsemble.designMatrix`: ensembles of proper trees, additive
  evaluation, indicator design matrices, and row-sum identities (`designMatrix_mulVec_eq_eval`,
  `designMatrix_row_sum_tree`, `designMatrix_row_sum`).
- `RegressionTree.exampleTreeTwoTwo`: concrete non-degenerate proper tree on `Fin 2 → Fin 2`
  separating grid points.
-/

public section

namespace RegressionTree

open scoped Matrix

/-! ### Regression tree structures and combinatorial invariants -/

/-- An axis-aligned binary regression tree structure over the finite product grid
`Fin d → Fin B`. Each internal node tests whether coordinate `feature` is at most
`threshold` (routing left) or strictly greater than `threshold` (routing right). -/
inductive TreeStructure (d B : ℕ) : Type
  | leaf : TreeStructure d B
  | node (feature : Fin d) (threshold : Fin B)
      (left right : TreeStructure d B) : TreeStructure d B
  deriving DecidableEq

namespace TreeStructure

/-- Number of leaves (terminal nodes) of a regression tree structure. -/
@[expose] def numLeaves {d B : ℕ} : TreeStructure d B → ℕ
  | .leaf => 1
  | .node _ _ L R => L.numLeaves + R.numLeaves

/-- Unfolding identity for `numLeaves` on a leaf. -/
@[simp] theorem numLeaves_leaf {d B : ℕ} :
    (TreeStructure.leaf : TreeStructure d B).numLeaves = 1 := by rfl

/-- Unfolding identity for `numLeaves` on an internal node. -/
@[simp] theorem numLeaves_node {d B : ℕ} (v : Fin d) (t : Fin B) (L R : TreeStructure d B) :
    (TreeStructure.node v t L R).numLeaves = L.numLeaves + R.numLeaves := by rfl

/-- Number of internal (split) nodes of a regression tree structure. -/
def numInternal {d B : ℕ} : TreeStructure d B → ℕ
  | .leaf => 0
  | .node _ _ L R => 1 + L.numInternal + R.numInternal

/-- Unfolding identity for `numInternal` on a leaf. -/
@[simp] theorem numInternal_leaf {d B : ℕ} :
    (TreeStructure.leaf : TreeStructure d B).numInternal = 0 := by rfl

/-- Unfolding identity for `numInternal` on an internal node. -/
@[simp] theorem numInternal_node {d B : ℕ} (v : Fin d) (t : Fin B) (L R : TreeStructure d B) :
    (TreeStructure.node v t L R).numInternal = 1 + L.numInternal + R.numInternal := by rfl

/-- Depth (maximum root-to-leaf edge count) of a regression tree structure. -/
def depth {d B : ℕ} : TreeStructure d B → ℕ
  | .leaf => 0
  | .node _ _ L R => 1 + max L.depth R.depth

/-- Unfolding identity for `depth` on a leaf. -/
@[simp] theorem depth_leaf {d B : ℕ} :
    (TreeStructure.leaf : TreeStructure d B).depth = 0 := by rfl

/-- Unfolding identity for `depth` on an internal node. -/
@[simp] theorem depth_node {d B : ℕ} (v : Fin d) (t : Fin B) (L R : TreeStructure d B) :
    (TreeStructure.node v t L R).depth = 1 + max L.depth R.depth := by rfl

/-- Every regression tree structure has at least one leaf. -/
theorem numLeaves_pos {d B : ℕ} (T : TreeStructure d B) : 0 < T.numLeaves := by
  induction T with
  | leaf => simp
  | node _ _ L R ihL ihR => simp only [numLeaves_node]; omega

/-- In any full binary tree, the number of leaves equals the number of internal nodes plus one. -/
theorem numLeaves_eq_numInternal_add_one {d B : ℕ} (T : TreeStructure d B) :
    T.numLeaves = T.numInternal + 1 := by
  induction T with
  | leaf => simp
  | node _ _ L R ihL ihR => simp only [numLeaves_node, numInternal_node]; omega

/-- The depth of a regression tree is at most its number of internal nodes. -/
theorem depth_le_numInternal {d B : ℕ} (T : TreeStructure d B) :
    T.depth ≤ T.numInternal := by
  induction T with
  | leaf => simp
  | node _ _ L R ihL ihR => simp only [depth_node, numInternal_node]; omega

/-- The depth of a regression tree is strictly less than its number of leaves. -/
theorem depth_lt_numLeaves {d B : ℕ} (T : TreeStructure d B) :
    T.depth < T.numLeaves := by
  have h1 := T.depth_le_numInternal
  have h2 := T.numLeaves_eq_numInternal_add_one
  omega

/-! ### Properness predicates and finiteness of proper trees -/

/-- A regression tree is proper on a subset `C` of the grid if every leaf cell obtained by
recursively intersecting `C` with the node split half-spaces is nonempty. -/
def ProperOn {d B : ℕ} (C : Set (Fin d → Fin B)) : TreeStructure d B → Prop
  | .leaf => C.Nonempty
  | .node v t L R =>
    L.ProperOn (C ∩ {x | x v ≤ t}) ∧ R.ProperOn (C ∩ {x | t < x v})

/-- Unfolding identity for `ProperOn` on a leaf. -/
@[simp] theorem properOn_leaf {d B : ℕ} (C : Set (Fin d → Fin B)) :
    (TreeStructure.leaf : TreeStructure d B).ProperOn C ↔ C.Nonempty := by rfl

/-- Unfolding identity for `ProperOn` on an internal node. -/
@[simp] theorem properOn_node {d B : ℕ} (C : Set (Fin d → Fin B))
    (v : Fin d) (t : Fin B) (L R : TreeStructure d B) :
    (TreeStructure.node v t L R).ProperOn C ↔
      L.ProperOn (C ∩ {x | x v ≤ t}) ∧ R.ProperOn (C ∩ {x | t < x v}) := by rfl

/-- Finite-set version of `ProperOn` for computable decidability and cardinality induction. -/
def ProperOnFinset {d B : ℕ} (C : Finset (Fin d → Fin B)) : TreeStructure d B → Prop
  | .leaf => C.Nonempty
  | .node v t L R =>
    L.ProperOnFinset (C.filter fun x ↦ x v ≤ t) ∧
      R.ProperOnFinset (C.filter fun x ↦ t < x v)

/-- Unfolding identity for `ProperOnFinset` on a leaf. -/
@[simp] theorem properOnFinset_leaf {d B : ℕ} (C : Finset (Fin d → Fin B)) :
    (TreeStructure.leaf : TreeStructure d B).ProperOnFinset C ↔ C.Nonempty := by rfl

/-- Unfolding identity for `ProperOnFinset` on an internal node. -/
@[simp] theorem properOnFinset_node {d B : ℕ} (C : Finset (Fin d → Fin B))
    (v : Fin d) (t : Fin B) (L R : TreeStructure d B) :
    (TreeStructure.node v t L R).ProperOnFinset C ↔
      L.ProperOnFinset (C.filter fun x ↦ x v ≤ t) ∧
        R.ProperOnFinset (C.filter fun x ↦ t < x v) := by rfl

/-- Equivalence between `ProperOn` on a coerced `Finset` and `ProperOnFinset`. -/
theorem properOn_coe_iff {d B : ℕ} (C : Finset (Fin d → Fin B)) (T : TreeStructure d B) :
    T.ProperOn (C : Set (Fin d → Fin B)) ↔ T.ProperOnFinset C := by
  induction T generalizing C with
  | leaf => simp [Finset.coe_nonempty]
  | node v t L R ihL ihR =>
    have hL : (C : Set (Fin d → Fin B)) ∩ {x | x v ≤ t} =
        ((C.filter fun x ↦ x v ≤ t : Finset (Fin d → Fin B)) : Set (Fin d → Fin B)) := by
      ext x; simp
    have hR : (C : Set (Fin d → Fin B)) ∩ {x | t < x v} =
        ((C.filter fun x ↦ t < x v : Finset (Fin d → Fin B)) : Set (Fin d → Fin B)) := by
      ext x; simp
    simp only [properOn_node, properOnFinset_node, hL, hR, ihL, ihR]

/-- Computable decidability of `ProperOnFinset`. -/
instance instDecidableProperOnFinset {d B : ℕ} :
    ∀ (T : TreeStructure d B) (C : Finset (Fin d → Fin B)), Decidable (T.ProperOnFinset C)
  | .leaf, C => by
    rw [properOnFinset_leaf]
    infer_instance
  | .node v t L R, C => by
    rw [properOnFinset_node]
    let _ := instDecidableProperOnFinset L (C.filter fun x ↦ x v ≤ t)
    let _ := instDecidableProperOnFinset R (C.filter fun x ↦ t < x v)
    infer_instance

/-- A regression tree is proper if it is proper on the entire grid `Set.univ`. -/
def Proper {d B : ℕ} (T : TreeStructure d B) : Prop :=
  T.ProperOn Set.univ

/-- Definitional unfolding lemma for `Proper`. -/
theorem proper_def {d B : ℕ} (T : TreeStructure d B) :
    T.Proper ↔ T.ProperOn Set.univ := by rfl

/-- Characterization of `Proper` via `ProperOnFinset Finset.univ`. -/
theorem proper_iff_properOnFinset_univ {d B : ℕ} (T : TreeStructure d B) :
    T.Proper ↔ T.ProperOnFinset Finset.univ := by
  rw [proper_def, ← Finset.coe_univ, properOn_coe_iff]

/-- Computable decidability of `Proper`. -/
instance instDecidableProper {d B : ℕ} :
    DecidablePred (TreeStructure.Proper (d := d) (B := B)) := fun T ↦
  decidable_of_iff (T.ProperOnFinset Finset.univ) (proper_iff_properOnFinset_univ T).symm

/-- The single-leaf tree is proper whenever the grid has at least one bin per coordinate. -/
theorem proper_leaf {d B : ℕ} [NeZero B] :
    (TreeStructure.leaf : TreeStructure d B).Proper := by
  rw [proper_def, properOn_leaf]
  exact ⟨fun _ ↦ 0, Set.mem_univ _⟩

private theorem nonempty_of_properOnFinset {d B : ℕ} {C : Finset (Fin d → Fin B)}
    {T : TreeStructure d B} (h : T.ProperOnFinset C) : C.Nonempty := by
  induction T generalizing C with
  | leaf => exact h
  | node v t L R ihL _ =>
    obtain ⟨x, hx⟩ := ihL h.1
    exact ⟨x, (Finset.mem_filter.mp hx).1⟩

private theorem filter_le_add_filter_lt_card {d B : ℕ} (C : Finset (Fin d → Fin B))
    (v : Fin d) (t : Fin B) :
    (C.filter fun x ↦ x v ≤ t).card + (C.filter fun x ↦ t < x v).card = C.card := by
  have hnot : (C.filter fun x ↦ t < x v) = C.filter fun x ↦ ¬ (x v ≤ t) := by
    ext x; simp [not_le]
  rw [hnot]
  exact Finset.card_filter_add_card_filter_not (s := C) (fun x ↦ x v ≤ t)

/-- If a tree is proper on a finite set `C`, its number of leaves is at most `C.card`. -/
theorem numLeaves_le_card_of_properOnFinset {d B : ℕ} {C : Finset (Fin d → Fin B)}
    {T : TreeStructure d B} (h : T.ProperOnFinset C) : T.numLeaves ≤ C.card := by
  induction T generalizing C with
  | leaf => simpa [numLeaves_leaf] using Finset.card_pos.mpr h
  | node v t L R ihL ihR =>
    simp only [numLeaves_node]
    have hL := ihL h.1
    have hR := ihR h.2
    have hsum := filter_le_add_filter_lt_card C v t
    omega

/-- If a tree is proper on a coerced finite set `C`, its number of leaves is at most `C.card`. -/
theorem numLeaves_le_card_of_properOn {d B : ℕ} {C : Finset (Fin d → Fin B)}
    {T : TreeStructure d B} (h : T.ProperOn (C : Set (Fin d → Fin B))) :
    T.numLeaves ≤ C.card :=
  numLeaves_le_card_of_properOnFinset ((properOn_coe_iff C T).mp h)

/-- A proper regression tree on `Fin d → Fin B` has at most `B ^ d` leaves. -/
theorem numLeaves_le_pow_of_proper {d B : ℕ} {T : TreeStructure d B} (h : T.Proper) :
    T.numLeaves ≤ B ^ d := by
  have hle := numLeaves_le_card_of_properOnFinset ((proper_iff_properOnFinset_univ T).mp h)
  simpa [Finset.card_univ, Fintype.card_pi, Fintype.card_fin] using hle

/-- If a tree is proper on a coerced finite set `C`, its depth is strictly less than `C.card`. -/
theorem depth_lt_card_of_properOn {d B : ℕ} {C : Finset (Fin d → Fin B)}
    {T : TreeStructure d B} (h : T.ProperOn (C : Set (Fin d → Fin B))) :
    T.depth < C.card :=
  lt_of_lt_of_le T.depth_lt_numLeaves (numLeaves_le_card_of_properOn h)

/-- A proper regression tree on `Fin d → Fin B` has depth strictly less than `B ^ d`. -/
theorem depth_lt_pow_of_proper {d B : ℕ} {T : TreeStructure d B} (h : T.Proper) :
    T.depth < B ^ d :=
  lt_of_lt_of_le T.depth_lt_numLeaves (numLeaves_le_pow_of_proper h)

private theorem finite_properOnFinset {d B : ℕ} :
    ∀ n (C : Finset (Fin d → Fin B)), C.card ≤ n →
      Finite {T : TreeStructure d B // T.ProperOnFinset C}
  | 0, C, hC => by
    have : IsEmpty {T : TreeStructure d B // T.ProperOnFinset C} := ⟨fun ⟨_, hT⟩ ↦ by
      have hpos := Finset.card_pos.mpr (nonempty_of_properOnFinset hT)
      omega⟩
    infer_instance
  | n + 1, C, hC => by
    let ValidSplit :=
      {vt : Fin d × Fin B //
        (C.filter fun x ↦ x vt.1 ≤ vt.2).Nonempty ∧
          (C.filter fun x ↦ vt.2 < x vt.1).Nonempty}
    have hFinV : Finite ValidSplit := Subtype.finite
    have hFinL : ∀ vt : ValidSplit,
        Finite {L : TreeStructure d B //
          L.ProperOnFinset (C.filter fun x ↦ x vt.1.1 ≤ vt.1.2)} := fun vt ↦ by
      apply finite_properOnFinset n
      have hsum := filter_le_add_filter_lt_card C vt.1.1 vt.1.2
      have hposR : 0 < (C.filter fun x ↦ vt.1.2 < x vt.1.1).card :=
        Finset.card_pos.mpr vt.2.2
      omega
    have hFinR : ∀ vt : ValidSplit,
        Finite {R : TreeStructure d B //
          R.ProperOnFinset (C.filter fun x ↦ vt.1.2 < x vt.1.1)} := fun vt ↦ by
      apply finite_properOnFinset n
      have hsum := filter_le_add_filter_lt_card C vt.1.1 vt.1.2
      have hposL : 0 < (C.filter fun x ↦ x vt.1.1 ≤ vt.1.2).card :=
        Finset.card_pos.mpr vt.2.1
      omega
    have hFinFiber : ∀ vt : ValidSplit,
        Finite ({L : TreeStructure d B //
            L.ProperOnFinset (C.filter fun x ↦ x vt.1.1 ≤ vt.1.2)} ×
          {R : TreeStructure d B //
            R.ProperOnFinset (C.filter fun x ↦ vt.1.2 < x vt.1.1)}) := fun vt ↦ by
      have := hFinL vt
      have := hFinR vt
      infer_instance
    let f : {T : TreeStructure d B // T.ProperOnFinset C} →
        Option (Σ vt : ValidSplit,
          {L : TreeStructure d B // L.ProperOnFinset (C.filter fun x ↦ x vt.1.1 ≤ vt.1.2)} ×
          {R : TreeStructure d B // R.ProperOnFinset (C.filter fun x ↦ vt.1.2 < x vt.1.1)})
      | ⟨.leaf, _⟩ => none
      | ⟨.node v t L R, h⟩ =>
        some ⟨⟨(v, t), ⟨nonempty_of_properOnFinset h.1, nonempty_of_properOnFinset h.2⟩⟩,
          (⟨L, h.1⟩, ⟨R, h.2⟩)⟩
    have hf : Function.Injective f := by
      rintro ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ heq
      cases T₁ with
      | leaf =>
        cases T₂ with
        | leaf => rfl
        | node => simp [f] at heq
      | node v₁ t₁ L₁ R₁ =>
        cases T₂ with
        | leaf => simp [f] at heq
        | node v₂ t₂ L₂ R₂ =>
          dsimp only [f] at heq
          have hsig := Option.some.inj heq
          obtain ⟨hvt, hpair⟩ := Sigma.mk.inj_iff.mp hsig
          have hvt' : (v₁, t₁) = (v₂, t₂) := congrArg Subtype.val hvt
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvt'
          have hpair' := eq_of_heq hpair
          obtain ⟨hL, hR⟩ := Prod.mk.inj hpair'
          have hL' : L₁ = L₂ := congrArg Subtype.val hL
          have hR' : R₁ = R₂ := congrArg Subtype.val hR
          subst hL' hR'
          rfl
    have : Finite (Σ vt : ValidSplit,
        {L : TreeStructure d B // L.ProperOnFinset (C.filter fun x ↦ x vt.1.1 ≤ vt.1.2)} ×
        {R : TreeStructure d B // R.ProperOnFinset (C.filter fun x ↦ vt.1.2 < x vt.1.1)}) := by
      let _ : Fintype ValidSplit := Fintype.ofFinite ValidSplit
      let _ : ∀ vt : ValidSplit,
          Fintype ({L : TreeStructure d B //
              L.ProperOnFinset (C.filter fun x ↦ x vt.1.1 ≤ vt.1.2)} ×
            {R : TreeStructure d B //
              R.ProperOnFinset (C.filter fun x ↦ vt.1.2 < x vt.1.1)}) :=
        fun vt ↦ @Fintype.ofFinite _ (hFinFiber vt)
      exact Finite.of_fintype _
    exact Finite.of_injective f hf

/-! ### Leaf cells, point routing, and tree evaluation -/

/-- The subset of `C` routed to leaf index `l` of regression tree `T`. -/
def leafCellOn {d B : ℕ} (C : Set (Fin d → Fin B)) :
    (T : TreeStructure d B) → Fin T.numLeaves → Set (Fin d → Fin B)
  | .leaf, _ => C
  | .node v t L R, l =>
    Fin.addCases (L.leafCellOn (C ∩ {x | x v ≤ t}))
      (R.leafCellOn (C ∩ {x | t < x v})) l

/-- Unfolding identity for `leafCellOn` on a leaf. -/
@[simp] theorem leafCellOn_leaf {d B : ℕ} (C : Set (Fin d → Fin B)) (l : Fin 1) :
    (TreeStructure.leaf : TreeStructure d B).leafCellOn C l = C := by rfl

/-- Unfolding identity for `leafCellOn` on the left branch of an internal node. -/
@[simp] theorem leafCellOn_node_castAdd {d B : ℕ} (C : Set (Fin d → Fin B))
    (v : Fin d) (t : Fin B) (L R : TreeStructure d B) (l : Fin L.numLeaves) :
    (TreeStructure.node v t L R).leafCellOn C (Fin.castAdd R.numLeaves l) =
      L.leafCellOn (C ∩ {x | x v ≤ t}) l := by
  exact Fin.addCases_left (m := L.numLeaves) (n := R.numLeaves) l

/-- Unfolding identity for `leafCellOn` on the right branch of an internal node. -/
@[simp] theorem leafCellOn_node_natAdd {d B : ℕ} (C : Set (Fin d → Fin B))
    (v : Fin d) (t : Fin B) (L R : TreeStructure d B) (r : Fin R.numLeaves) :
    (TreeStructure.node v t L R).leafCellOn C (Fin.natAdd L.numLeaves r) =
      R.leafCellOn (C ∩ {x | t < x v}) r := by
  exact Fin.addCases_right (m := L.numLeaves) (n := R.numLeaves) r

/-- The leaf cell of `T` in the full grid `Set.univ` corresponding to leaf index `l`. -/
def leafCell {d B : ℕ} (T : TreeStructure d B) (l : Fin T.numLeaves) :
    Set (Fin d → Fin B) :=
  T.leafCellOn Set.univ l

/-- Definitional unfolding lemma for `leafCell`. -/
theorem leafCell_def {d B : ℕ} (T : TreeStructure d B) (l : Fin T.numLeaves) :
    T.leafCell l = T.leafCellOn Set.univ l := by rfl

/-- The unique leaf index reached by routing a grid point `x` through tree `T`. -/
def leafIndex {d B : ℕ} : (T : TreeStructure d B) → (Fin d → Fin B) → Fin T.numLeaves
  | .leaf, _ => ⟨0, Nat.zero_lt_one⟩
  | .node v t L R, x =>
    if x v ≤ t then Fin.castAdd R.numLeaves (L.leafIndex x)
    else Fin.natAdd L.numLeaves (R.leafIndex x)

/-- Unfolding identity for `leafIndex` on a leaf. -/
@[simp] theorem leafIndex_leaf {d B : ℕ} (x : Fin d → Fin B) :
    (TreeStructure.leaf : TreeStructure d B).leafIndex x = (0 : Fin 1) := by rfl

/-- Unfolding identity for `leafIndex` on an internal node. -/
@[simp] theorem leafIndex_node {d B : ℕ} (v : Fin d) (t : Fin B)
    (L R : TreeStructure d B) (x : Fin d → Fin B) :
    (TreeStructure.node v t L R).leafIndex x =
      if x v ≤ t then Fin.castAdd R.numLeaves (L.leafIndex x)
      else Fin.natAdd L.numLeaves (R.leafIndex x) := by rfl

/-- Membership in `T.leafCellOn C l` holds if and only if `x ∈ C` and `T` routes `x` to `l`. -/
theorem mem_leafCellOn_iff {d B : ℕ} (C : Set (Fin d → Fin B)) (T : TreeStructure d B)
    (l : Fin T.numLeaves) (x : Fin d → Fin B) :
    x ∈ T.leafCellOn C l ↔ x ∈ C ∧ T.leafIndex x = l := by
  induction T generalizing C with
  | leaf =>
    have hl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) l 0
    subst hl
    exact ⟨fun hx ↦ ⟨hx, rfl⟩, fun h ↦ h.1⟩
  | node v t L R ihL ihR =>
    refine Fin.addCases (m := L.numLeaves) (n := R.numLeaves) ?_ ?_ l
    · intro i
      rw [leafCellOn_node_castAdd, ihL, leafIndex_node]
      constructor
      · rintro ⟨⟨hxC, hle⟩, hidx⟩
        have hle' : x v ≤ t := hle
        exact ⟨hxC, by simp only [hle', ↓reduceIte, hidx]; rfl⟩
      · rintro ⟨hxC, hidx⟩
        by_cases hle : x v ≤ t
        · simp only [hle, ↓reduceIte] at hidx
          exact ⟨⟨hxC, hle⟩, Fin.castAdd_injective _ _ hidx⟩
        · simp only [hle, ↓reduceIte] at hidx
          have hval := congrArg Fin.val hidx
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
          omega
    · intro j
      rw [leafCellOn_node_natAdd, ihR, leafIndex_node]
      constructor
      · rintro ⟨⟨hxC, hlt⟩, hidx⟩
        have hnot : ¬ (x v ≤ t) := not_le.mpr hlt
        exact ⟨hxC, by simp only [hnot, ↓reduceIte, hidx]; rfl⟩
      · rintro ⟨hxC, hidx⟩
        by_cases hle : x v ≤ t
        · simp only [hle, ↓reduceIte] at hidx
          have hval := congrArg Fin.val hidx
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        · simp only [hle, ↓reduceIte] at hidx
          exact ⟨⟨hxC, not_le.mp hle⟩, Fin.natAdd_injective _ _ hidx⟩

/-- A point `x` lies in `T.leafCell l` if and only if `T.leafIndex x = l`. -/
theorem mem_leafCell_iff {d B : ℕ} (T : TreeStructure d B)
    (l : Fin T.numLeaves) (x : Fin d → Fin B) :
    x ∈ T.leafCell l ↔ T.leafIndex x = l := by
  rw [leafCell_def, mem_leafCellOn_iff]
  simp

/-- Every grid point belongs to the leaf cell of its routed leaf index. -/
theorem mem_leafCell_leafIndex {d B : ℕ} (T : TreeStructure d B) (x : Fin d → Fin B) :
    x ∈ T.leafCell (T.leafIndex x) :=
  (mem_leafCell_iff T (T.leafIndex x) x).mpr rfl

/-- Relative leaf cells equal the intersection of the base set `C` with the full leaf cell. -/
theorem leafCellOn_eq_inter_leafCell {d B : ℕ} (C : Set (Fin d → Fin B))
    (T : TreeStructure d B) (l : Fin T.numLeaves) :
    T.leafCellOn C l = C ∩ T.leafCell l := by
  ext x
  rw [mem_leafCellOn_iff, Set.mem_inter_iff, mem_leafCell_iff]

/-- Distinct leaf indices of a regression tree have disjoint leaf cells. -/
theorem disjoint_leafCell {d B : ℕ} (T : TreeStructure d B)
    {l₁ l₂ : Fin T.numLeaves} (h : l₁ ≠ l₂) :
    Disjoint (T.leafCell l₁) (T.leafCell l₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_leafCell_iff] at hx₁ hx₂
  exact h (hx₁.symm.trans hx₂)

/-- The leaf cells of a regression tree cover the entire grid `Set.univ`. -/
theorem iUnion_leafCell {d B : ℕ} (T : TreeStructure d B) :
    ⋃ l : Fin T.numLeaves, T.leafCell l = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨T.leafIndex x, T.mem_leafCell_leafIndex x⟩

/-- Every relative leaf cell of a tree proper on `C` is nonempty. -/
theorem leafCellOn_nonempty_of_properOn {d B : ℕ} {C : Set (Fin d → Fin B)}
    {T : TreeStructure d B} (hT : T.ProperOn C) (l : Fin T.numLeaves) :
    (T.leafCellOn C l).Nonempty := by
  induction T generalizing C with
  | leaf => exact hT
  | node v t L R ihL ihR =>
    refine Fin.addCases (m := L.numLeaves) (n := R.numLeaves) ?_ ?_ l
    · intro i
      rw [leafCellOn_node_castAdd]
      exact ihL hT.1 i
    · intro j
      rw [leafCellOn_node_natAdd]
      exact ihR hT.2 j

/-- Every leaf cell of a proper regression tree is nonempty. -/
theorem leafCell_nonempty_of_proper {d B : ℕ} {T : TreeStructure d B}
    (hT : T.Proper) (l : Fin T.numLeaves) :
    (T.leafCell l).Nonempty :=
  leafCellOn_nonempty_of_properOn hT l

/-- Evaluate a regression tree with leaf parameter vector `μ` at grid point `x`. -/
def eval {d B : ℕ} (T : TreeStructure d B) (μ : Fin T.numLeaves → ℝ)
    (x : Fin d → Fin B) : ℝ :=
  μ (T.leafIndex x)

/-- Unapplied unfolding identity for `eval`. -/
theorem eval_def {d B : ℕ} (T : TreeStructure d B) (μ : Fin T.numLeaves → ℝ) :
    T.eval μ = fun x ↦ μ (T.leafIndex x) := by rfl

/-- Pointwise evaluation formula for `TreeStructure.eval`. -/
@[simp] theorem eval_apply {d B : ℕ} (T : TreeStructure d B) (μ : Fin T.numLeaves → ℝ)
    (x : Fin d → Fin B) : T.eval μ x = μ (T.leafIndex x) := by rfl

/-- Evaluation of a single-leaf tree returns the unique leaf parameter. -/
@[simp] theorem eval_leaf {d B : ℕ} (μ : Fin 1 → ℝ) (x : Fin d → Fin B) :
    (TreeStructure.leaf : TreeStructure d B).eval μ x = μ 0 := by rfl

/-- Evaluation of an internal node delegates to the left or right subtree according to the
coordinate threshold test. -/
theorem eval_node {d B : ℕ} (v : Fin d) (t : Fin B) (L R : TreeStructure d B)
    (μ : Fin (L.numLeaves + R.numLeaves) → ℝ) (x : Fin d → Fin B) :
    (TreeStructure.node v t L R).eval μ x =
      if x v ≤ t then L.eval (fun l ↦ μ (Fin.castAdd R.numLeaves l)) x
      else R.eval (fun r ↦ μ (Fin.natAdd L.numLeaves r)) x := by
  dsimp only [eval, leafIndex]
  split_ifs with h <;> simp [h]

/-- On any point in leaf cell `l`, `T.eval μ` takes the value `μ l`. -/
theorem eval_eq_of_mem_leafCell {d B : ℕ} (T : TreeStructure d B) (μ : Fin T.numLeaves → ℝ)
    {l : Fin T.numLeaves} {x : Fin d → Fin B} (hx : x ∈ T.leafCell l) :
    T.eval μ x = μ l := by
  rw [eval_apply, (mem_leafCell_iff T l x).mp hx]

/-! ### Split queries and active split features -/

/-- The root split `(feature, threshold)` of a regression tree, or `none` if it is a leaf. -/
def rootSplit {d B : ℕ} : TreeStructure d B → Option (Fin d × Fin B)
  | .leaf => none
  | .node v t _ _ => some (v, t)

/-- Unfolding identity for `rootSplit` on a leaf. -/
@[simp] theorem rootSplit_leaf {d B : ℕ} :
    (TreeStructure.leaf : TreeStructure d B).rootSplit = none := by rfl

/-- Unfolding identity for `rootSplit` on an internal node. -/
@[simp] theorem rootSplit_node {d B : ℕ} (v : Fin d) (t : Fin B) (L R : TreeStructure d B) :
    (TreeStructure.node v t L R).rootSplit = some (v, t) := by rfl

/-- Predicate stating that regression tree `T` contains an internal node splitting on feature `v`
at threshold `t`. -/
def hasSplit {d B : ℕ} (v : Fin d) (t : Fin B) : TreeStructure d B → Prop
  | .leaf => False
  | .node v' t' L R => (v = v' ∧ t = t') ∨ L.hasSplit v t ∨ R.hasSplit v t

/-- Unfolding identity for `hasSplit` on a leaf. -/
@[simp] theorem hasSplit_leaf {d B : ℕ} (v : Fin d) (t : Fin B) :
    (TreeStructure.leaf : TreeStructure d B).hasSplit v t ↔ False := by rfl

/-- Unfolding identity for `hasSplit` on an internal node. -/
@[simp] theorem hasSplit_node {d B : ℕ} (v v' : Fin d) (t t' : Fin B)
    (L R : TreeStructure d B) :
    (TreeStructure.node v' t' L R).hasSplit v t ↔
      (v = v' ∧ t = t') ∨ L.hasSplit v t ∨ R.hasSplit v t := by rfl

/-- Computable decidability of `hasSplit`. -/
instance instDecidableHasSplit {d B : ℕ} (v : Fin d) (t : Fin B) :
    ∀ T : TreeStructure d B, Decidable (T.hasSplit v t)
  | .leaf => by
    rw [hasSplit_leaf]
    infer_instance
  | .node v' t' L R => by
    rw [hasSplit_node]
    let _ := instDecidableHasSplit v t L
    let _ := instDecidableHasSplit v t R
    infer_instance

/-- Predicate stating that regression tree `T` has at least one split on coordinate `v`. -/
def splitsOnFeature {d B : ℕ} (v : Fin d) : TreeStructure d B → Prop
  | .leaf => False
  | .node v' _ L R => v = v' ∨ L.splitsOnFeature v ∨ R.splitsOnFeature v

/-- Unfolding identity for `splitsOnFeature` on a leaf. -/
@[simp] theorem splitsOnFeature_leaf {d B : ℕ} (v : Fin d) :
    (TreeStructure.leaf : TreeStructure d B).splitsOnFeature v ↔ False := by rfl

/-- Unfolding identity for `splitsOnFeature` on an internal node. -/
@[simp] theorem splitsOnFeature_node {d B : ℕ} (v v' : Fin d) (t : Fin B)
    (L R : TreeStructure d B) :
    (TreeStructure.node v' t L R).splitsOnFeature v ↔
      v = v' ∨ L.splitsOnFeature v ∨ R.splitsOnFeature v := by rfl

/-- A tree splits on feature `v` if and only if it has a split `(v, t)` for some threshold `t`. -/
theorem splitsOnFeature_iff_exists_hasSplit {d B : ℕ} (v : Fin d) (T : TreeStructure d B) :
    T.splitsOnFeature v ↔ ∃ t : Fin B, T.hasSplit v t := by
  induction T with
  | leaf => simp
  | node v' t' L R ihL ihR =>
    simp only [splitsOnFeature_node, hasSplit_node, ihL, ihR]
    constructor
    · rintro (rfl | ⟨t, ht⟩ | ⟨t, ht⟩)
      · exact ⟨t', Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨t, Or.inr (Or.inl ht)⟩
      · exact ⟨t, Or.inr (Or.inr ht)⟩
    · rintro ⟨t, ⟨rfl, rfl⟩ | ht | ht⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨t, ht⟩)
      · exact Or.inr (Or.inr ⟨t, ht⟩)

/-- The finite set of all feature coordinates used in at least one internal split of `T`. -/
def splitFeatures {d B : ℕ} : TreeStructure d B → Finset (Fin d)
  | .leaf => ∅
  | .node v _ L R => insert v (L.splitFeatures ∪ R.splitFeatures)

/-- Unfolding identity for `splitFeatures` on a leaf. -/
@[simp] theorem splitFeatures_leaf {d B : ℕ} :
    (TreeStructure.leaf : TreeStructure d B).splitFeatures = ∅ := by rfl

/-- Unfolding identity for `splitFeatures` on an internal node. -/
@[simp] theorem splitFeatures_node {d B : ℕ} (v : Fin d) (t : Fin B)
    (L R : TreeStructure d B) :
    (TreeStructure.node v t L R).splitFeatures =
      insert v (L.splitFeatures ∪ R.splitFeatures) := by rfl

/-- Membership in `T.splitFeatures` is equivalent to `T.splitsOnFeature`. -/
theorem mem_splitFeatures_iff {d B : ℕ} (T : TreeStructure d B) (v : Fin d) :
    v ∈ T.splitFeatures ↔ T.splitsOnFeature v := by
  induction T with
  | leaf => simp
  | node v' t' L R ihL ihR => simp [ihL, ihR]

/-- Computable decidability of `splitsOnFeature`. -/
instance instDecidableSplitsOnFeature {d B : ℕ} (v : Fin d) :
    DecidablePred (TreeStructure.splitsOnFeature (d := d) (B := B) v) := fun T ↦
  decidable_of_iff (v ∈ T.splitFeatures) (mem_splitFeatures_iff T v)

end TreeStructure

/-! ### Proper tree structures and full-grid singleton-leaf realization -/

/-- The subtype of proper regression tree structures on `Fin d → Fin B`. -/
abbrev ProperTreeStructure (d B : ℕ) := {T : TreeStructure d B // T.Proper}

namespace ProperTreeStructure

/-- The trivial single-leaf proper regression tree. -/
def trivial {d B : ℕ} [NeZero B] : ProperTreeStructure d B :=
  ⟨.leaf, TreeStructure.proper_leaf⟩

/-- Definitional unfolding lemma for `ProperTreeStructure.trivial`. -/
theorem trivial_def {d B : ℕ} [NeZero B] :
    (ProperTreeStructure.trivial : ProperTreeStructure d B) =
      ⟨.leaf, TreeStructure.proper_leaf⟩ := by rfl

/-- The underlying tree of `ProperTreeStructure.trivial` is `TreeStructure.leaf`. -/
@[simp] theorem trivial_val {d B : ℕ} [NeZero B] :
    (ProperTreeStructure.trivial : ProperTreeStructure d B).val = .leaf := by rfl

/-- Proper regression trees exist whenever `B ≠ 0`. -/
instance instNonempty {d B : ℕ} [NeZero B] : Nonempty (ProperTreeStructure d B) :=
  ⟨ProperTreeStructure.trivial⟩

end ProperTreeStructure

/-- The type of proper regression trees on a finite discrete grid `Fin d → Fin B` is finite. -/
theorem finite_properTreeStructure (d B : ℕ) : Finite (ProperTreeStructure d B) := by
  have : Finite {T : TreeStructure d B // T.ProperOnFinset Finset.univ} :=
    TreeStructure.finite_properOnFinset (Finset.univ : Finset (Fin d → Fin B)).card
      Finset.univ le_rfl
  have e : ProperTreeStructure d B ≃ {T : TreeStructure d B // T.ProperOnFinset Finset.univ} :=
    Equiv.subtypeEquivRight TreeStructure.proper_iff_properOnFinset_univ
  exact Finite.of_equiv _ e.symm

/-- `Fintype` instance on proper regression trees over a finite discrete grid `Fin d → Fin B`. -/
noncomputable instance instFintypeProperTreeStructure (d B : ℕ) :
    Fintype (ProperTreeStructure d B) :=
  @Fintype.ofFinite (ProperTreeStructure d B) (finite_properTreeStructure d B)

private theorem exists_properOnFinset_singleton_leaves {d B : ℕ} :
    ∀ n (C : Finset (Fin d → Fin B)), C.card ≤ n → C.Nonempty →
      ∃ T : TreeStructure d B, T.ProperOn (C : Set (Fin d → Fin B)) ∧
        ∀ x ∈ C, T.leafCellOn (C : Set (Fin d → Fin B)) (T.leafIndex x) = {x}
  | 0, C, hC, hne => by
    have hpos := Finset.card_pos.mpr hne
    omega
  | n + 1, C, hC, hne => by
    by_cases hcard : C.card ≤ 1
    · have h1 : C.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hne)
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨.leaf, by simp, fun x hx ↦ ?_⟩
      have hxa : x = a := Finset.mem_singleton.mp hx
      subst hxa
      simp
    · have hgt : 1 < C.card := not_le.mp hcard
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hab
      have hex : ∃ t : Fin B,
          (C.filter fun x ↦ x v ≤ t).Nonempty ∧ (C.filter fun x ↦ t < x v).Nonempty := by
        rcases lt_or_gt_of_ne hv with hlt | hgt'
        · exact ⟨a v, ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩,
            ⟨b, Finset.mem_filter.mpr ⟨hb, hlt⟩⟩⟩
        · exact ⟨b v, ⟨b, Finset.mem_filter.mpr ⟨hb, le_rfl⟩⟩,
            ⟨a, Finset.mem_filter.mpr ⟨ha, hgt'⟩⟩⟩
      obtain ⟨t, hneL, hneR⟩ := hex
      set CL := C.filter fun x ↦ x v ≤ t
      set CR := C.filter fun x ↦ t < x v
      have hsum : CL.card + CR.card = C.card := by
        have hnot : CR = C.filter fun x ↦ ¬ (x v ≤ t) := by ext x; simp [CR, not_le]
        rw [hnot]
        exact Finset.card_filter_add_card_filter_not (s := C) (fun x ↦ x v ≤ t)
      have hposL : 0 < CL.card := Finset.card_pos.mpr hneL
      have hposR : 0 < CR.card := Finset.card_pos.mpr hneR
      obtain ⟨L, hLprop, hLsing⟩ :=
        exists_properOnFinset_singleton_leaves n CL (by omega) hneL
      obtain ⟨R, hRprop, hRsing⟩ :=
        exists_properOnFinset_singleton_leaves n CR (by omega) hneR
      have hCL_coe : (C : Set (Fin d → Fin B)) ∩ {x | x v ≤ t} = (CL : Set (Fin d → Fin B)) := by
        ext x; simp [CL]
      have hCR_coe : (C : Set (Fin d → Fin B)) ∩ {x | t < x v} = (CR : Set (Fin d → Fin B)) := by
        ext x; simp [CR]
      refine ⟨.node v t L R, ?_, ?_⟩
      · rw [TreeStructure.properOn_node, hCL_coe, hCR_coe]
        exact ⟨hLprop, hRprop⟩
      · intro x hx
        by_cases hle : x v ≤ t
        · have hxL : x ∈ CL := Finset.mem_filter.mpr ⟨hx, hle⟩
          simp only [TreeStructure.leafIndex_node, hle, ↓reduceIte,
            TreeStructure.leafCellOn_node_castAdd, hCL_coe]
          exact hLsing x hxL
        · have hxR : x ∈ CR := Finset.mem_filter.mpr ⟨hx, not_le.mp hle⟩
          simp only [TreeStructure.leafIndex_node, hle, ↓reduceIte,
            TreeStructure.leafCellOn_node_natAdd, hCR_coe]
          exact hRsing x hxR

/-- On any nonempty finite product grid `Fin d → Fin B`, there exists a proper regression tree
whose leaf cells are all singletons, realizing every grid point in its own leaf. -/
theorem exists_proper_singleton_leaves (d B : ℕ) [NeZero B] :
    ∃ T : ProperTreeStructure d B,
      ∀ x : Fin d → Fin B, T.val.leafCell (T.val.leafIndex x) = {x} := by
  have hne : (Finset.univ : Finset (Fin d → Fin B)).Nonempty :=
    ⟨fun _ ↦ 0, Finset.mem_univ _⟩
  obtain ⟨T, hprop, hsing⟩ := exists_properOnFinset_singleton_leaves
    (Finset.univ : Finset (Fin d → Fin B)).card Finset.univ le_rfl hne
  rw [Finset.coe_univ] at hprop
  refine ⟨⟨T, hprop⟩, fun x ↦ ?_⟩
  rw [TreeStructure.leafCell_def]
  simpa [Finset.coe_univ] using hsing x (Finset.mem_univ x)

/-- If every leaf cell of a proper regression tree is a singleton, then `leafIndex` is bijective
and the number of leaves equals `B ^ d`. -/
theorem leafIndex_bijective_of_singleton_leaves {d B : ℕ} {T : ProperTreeStructure d B}
    (hsing : ∀ x : Fin d → Fin B, T.val.leafCell (T.val.leafIndex x) = {x}) :
    Function.Bijective T.val.leafIndex ∧ T.val.numLeaves = B ^ d := by
  have hinj : Function.Injective T.val.leafIndex := by
    intro x y hxy
    have hx : x ∈ T.val.leafCell (T.val.leafIndex y) := by
      rw [← hxy]
      exact T.val.mem_leafCell_leafIndex x
    rw [hsing y] at hx
    exact Set.mem_singleton_iff.mp hx
  have hsurj : Function.Surjective T.val.leafIndex := by
    intro l
    obtain ⟨x, hx⟩ := T.val.leafCell_nonempty_of_proper T.property l
    exact ⟨x, (T.val.mem_leafCell_iff l x).mp hx⟩
  have hbij : Function.Bijective T.val.leafIndex := ⟨hinj, hsurj⟩
  have hcard : Fintype.card (Fin d → Fin B) = Fintype.card (Fin T.val.numLeaves) :=
    Fintype.card_of_bijective hbij
  refine ⟨hbij, ?_⟩
  simpa [Fintype.card_pi, Fintype.card_fin] using hcard.symm

/-! ### Tree structure ensembles and design matrices -/

/-- A tree structure ensemble (TSE) of `m` proper regression trees on `Fin d → Fin B`. -/
abbrev TreeStructureEnsemble (d B m : ℕ) := Fin m → ProperTreeStructure d B

namespace TreeStructureEnsemble

/-- The trivial ensemble in which every constituent tree is a single leaf. -/
def trivial {d B m : ℕ} [NeZero B] : TreeStructureEnsemble d B m :=
  fun _ ↦ ProperTreeStructure.trivial

/-- Unapplied unfolding lemma for `TreeStructureEnsemble.trivial`. -/
theorem trivial_def {d B m : ℕ} [NeZero B] :
    (TreeStructureEnsemble.trivial : TreeStructureEnsemble d B m) =
      fun _ ↦ ProperTreeStructure.trivial := by rfl

/-- Evaluation of `TreeStructureEnsemble.trivial` at tree index `j`. -/
@[simp] theorem trivial_apply {d B m : ℕ} [NeZero B] (j : Fin m) :
    (TreeStructureEnsemble.trivial : TreeStructureEnsemble d B m) j =
      ProperTreeStructure.trivial := by rfl

/-- Joint index type `(j, l)` ranging over all trees `j : Fin m` and their leaves `l`. -/
abbrev LeafIdx {d B m : ℕ} (E : TreeStructureEnsemble d B m) :=
  Σ j : Fin m, Fin (E j).val.numLeaves

/-- Total number of leaves across all trees in the ensemble `E`. -/
def totalLeaves {d B m : ℕ} (E : TreeStructureEnsemble d B m) : ℕ :=
  ∑ j : Fin m, (E j).val.numLeaves

/-- Definitional unfolding lemma for `totalLeaves`. -/
theorem totalLeaves_def {d B m : ℕ} (E : TreeStructureEnsemble d B m) :
    E.totalLeaves = ∑ j : Fin m, (E j).val.numLeaves := by rfl

/-- The cardinality of the ensemble leaf index type equals `totalLeaves`. -/
theorem card_leafIdx {d B m : ℕ} (E : TreeStructureEnsemble d B m) :
    Fintype.card E.LeafIdx = E.totalLeaves := by
  simp [totalLeaves_def, Fintype.card_sigma, Fintype.card_fin]

/-- An ensemble of `m` trees has at least `m` total leaves. -/
theorem m_le_totalLeaves {d B m : ℕ} (E : TreeStructureEnsemble d B m) :
    m ≤ E.totalLeaves := by
  rw [totalLeaves_def]
  calc
    m = ∑ _j : Fin m, (1 : ℕ) := by simp
    _ ≤ ∑ j : Fin m, (E j).val.numLeaves :=
      Finset.sum_le_sum fun j _ ↦ (E j).val.numLeaves_pos

/-- Additive ensemble regression function evaluated at grid point `x`. -/
def eval {d B m : ℕ} (E : TreeStructureEnsemble d B m) (μ : E.LeafIdx → ℝ)
    (x : Fin d → Fin B) : ℝ :=
  ∑ j : Fin m, (E j).val.eval (fun l ↦ μ ⟨j, l⟩) x

/-- Unapplied unfolding lemma for `TreeStructureEnsemble.eval`. -/
theorem eval_def {d B m : ℕ} (E : TreeStructureEnsemble d B m) (μ : E.LeafIdx → ℝ) :
    E.eval μ = fun x ↦ ∑ j : Fin m, (E j).val.eval (fun l ↦ μ ⟨j, l⟩) x := by rfl

/-- Pointwise evaluation formula for `TreeStructureEnsemble.eval`. -/
@[simp] theorem eval_apply {d B m : ℕ} (E : TreeStructureEnsemble d B m)
    (μ : E.LeafIdx → ℝ) (x : Fin d → Fin B) :
    E.eval μ x = ∑ j : Fin m, μ ⟨j, (E j).val.leafIndex x⟩ := by rfl

/-- The binary leaf-indicator design matrix associated with ensemble `E` on sample inputs `X`. -/
def designMatrix {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) : Matrix (Fin n) E.LeafIdx ℝ :=
  Matrix.of fun i p ↦ if (E p.1).val.leafIndex (X i) = p.2 then 1 else 0

/-- Definitional unfolding lemma for `designMatrix`. -/
theorem designMatrix_def {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) :
    E.designMatrix X =
      Matrix.of fun i p ↦ if (E p.1).val.leafIndex (X i) = p.2 then 1 else 0 := by rfl

/-- Entrywise formula for `designMatrix`. -/
@[simp] theorem designMatrix_apply {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (i : Fin n) (p : E.LeafIdx) :
    E.designMatrix X i p = if (E p.1).val.leafIndex (X i) = p.2 then 1 else 0 := by rfl

/-- Every entry of the ensemble design matrix is nonnegative. -/
theorem designMatrix_nonneg {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (i : Fin n) (p : E.LeafIdx) :
    0 ≤ E.designMatrix X i p := by
  simp only [designMatrix_apply]
  split_ifs <;> norm_num

/-- Multiplying the ensemble design matrix by leaf parameters `μ` computes `E.eval μ` on every
sample point `X i`. -/
theorem designMatrix_mulVec_eq_eval {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (μ : E.LeafIdx → ℝ) (i : Fin n) :
    (E.designMatrix X *ᵥ μ) i = E.eval μ (X i) := by
  simp only [Matrix.mulVec, dotProduct, designMatrix_apply, eval_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Within each constituent tree `j`, the design-matrix entries in row `i` sum to `1`. -/
theorem designMatrix_row_sum_tree {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (i : Fin n) (j : Fin m) :
    ∑ l : Fin (E j).val.numLeaves, E.designMatrix X i ⟨j, l⟩ = 1 := by
  simp [designMatrix_apply]

/-- Across all leaves of an `m`-tree ensemble, the entries in row `i` of the design matrix sum
to `m`. -/
theorem designMatrix_row_sum {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (i : Fin n) :
    ∑ p : E.LeafIdx, E.designMatrix X i p = (m : ℝ) := by
  rw [Fintype.sum_sigma]
  simp

end TreeStructureEnsemble

/-! ### Concrete non-degenerate witness on `Fin 2 → Fin 2` -/

/-- A concrete non-degenerate proper regression tree on `Fin 2 → Fin 2` splitting at the root on
feature `0` with threshold `0`, separating points with `x 0 = 0` from those with `x 0 = 1`. -/
def exampleTreeTwoTwo : ProperTreeStructure 2 2 :=
  ⟨.node 0 0 .leaf .leaf, by
    rw [TreeStructure.proper_def, TreeStructure.properOn_node,
      TreeStructure.properOn_leaf, TreeStructure.properOn_leaf]
    exact ⟨⟨fun _ ↦ 0, Set.mem_univ _, show (0 : Fin 2) ≤ 0 from le_rfl⟩,
      ⟨fun _ ↦ 1, Set.mem_univ _, show (0 : Fin 2) < 1 from Nat.zero_lt_one⟩⟩⟩

/-- Definitional unfolding lemma for `exampleTreeTwoTwo`. -/
theorem exampleTreeTwoTwo_val :
    exampleTreeTwoTwo.val = TreeStructure.node 0 0 .leaf .leaf := by rfl

/-- `exampleTreeTwoTwo` has two leaves. -/
theorem exampleTreeTwoTwo_numLeaves :
    exampleTreeTwoTwo.val.numLeaves = 2 := by
  rw [exampleTreeTwoTwo_val]
  simp

/-- `exampleTreeTwoTwo` splits at the root on feature `0` and threshold `0`. -/
theorem exampleTreeTwoTwo_rootSplit :
    exampleTreeTwoTwo.val.rootSplit = some (0, 0) := by
  rw [exampleTreeTwoTwo_val]
  simp

/-- Evaluation of `exampleTreeTwoTwo` with leaf values `l ↦ (l.val : ℝ)` at the all-zero grid
point gives `0`. -/
theorem exampleTreeTwoTwo_eval_zero :
    exampleTreeTwoTwo.val.eval (fun l ↦ (l.val : ℝ)) (fun _ ↦ 0) = 0 := by
  simp [exampleTreeTwoTwo, TreeStructure.leafIndex]

/-- Evaluation of `exampleTreeTwoTwo` with leaf values `l ↦ (l.val : ℝ)` at the all-one grid
point gives `1`. -/
theorem exampleTreeTwoTwo_eval_one :
    exampleTreeTwoTwo.val.eval (fun l ↦ (l.val : ℝ)) (fun _ ↦ 1) = 1 := by
  simp [exampleTreeTwoTwo, TreeStructure.leafIndex]

/-- `exampleTreeTwoTwo` separates the grid points `fun _ ↦ 0` and `fun _ ↦ 1`. -/
theorem exampleTreeTwoTwo_eval_ne :
    exampleTreeTwoTwo.val.eval (fun l ↦ (l.val : ℝ)) (fun _ ↦ 0) ≠
      exampleTreeTwoTwo.val.eval (fun l ↦ (l.val : ℝ)) (fun _ ↦ 1) := by
  rw [exampleTreeTwoTwo_eval_zero, exampleTreeTwoTwo_eval_one]
  norm_num

end RegressionTree
