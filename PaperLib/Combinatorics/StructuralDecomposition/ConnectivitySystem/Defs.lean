module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Connectivity Systems, Weighted Vertex Connectivity, and Connectivity Tangles

This module develops real-valued connectivity systems on finite ground sets, weighted vertex
connectivity on finite simple graphs, and connectivity tangles together with the tangle number
under standard Lean axioms:

1. **Connectivity function predicates**: `Connectivity.IsNormalized`, `Connectivity.IsSymmetric`,
   and `Connectivity.IsSubmodularConnectivity` (reusing `TauCeti.IsSymmSubmodular`), together with
   complement symmetry, universe vanishing (`IsSubmodularConnectivity.map_univ`), and nonnegativity
   (`IsSubmodularConnectivity.nonneg`).
2. **Weighted vertex connectivity on graphs**: the vertex boundary `SimpleGraph.edgeCutBoundary` of
   an edge subset `X : Finset G.edgeSet` (vertices incident to edges in both `X` and `Xᶜ`) and the
   weighted vertex connectivity function `SimpleGraph.weightedVertexConn`, proving
   `SimpleGraph.isSubmodularConnectivity_weightedVertexConn` for nonnegative vertex weights and
   refuting submodularity for negative vertex weights on `pathGraph 3`
   (`SimpleGraph.not_isSubmodular_weightedVertexConn_neg`).
3. **Connectivity tangles and tangle number**: `Connectivity.IsTangle`, core closure and order
   lemmas (`not_compl_mem`, `notMem_empty`, `superset_mem`, `inter_mem`, `univ_mem_of_lt`,
   `two_le_card_of_lt`, `empty_of_order_zero`, `exists_isTangle_zero`, `order_le_max`), the tangle
   number `Connectivity.tangleNumber`, and attainment `Connectivity.isGreatest_tangleNumber`.
4. **Concrete witnesses and sharpness**: positive and negative witnesses for
   `IsSubmodularConnectivity`, `IsTangle`, and `tangleNumber` on `Fin 2`, `Fin 3`, and `Fin 4`
   (`exists_isTangle_and_tangleNumber_eq_two`, `not_isTangle_witnesses`,
   `tangleNumber_zero_and_one_witnesses`).

## Main declarations

- `Connectivity.IsNormalized`, `Connectivity.IsSymmetric`,
  `Connectivity.IsSubmodularConnectivity`, `Connectivity.IsSubmodularConnectivity.map_univ`,
  `Connectivity.IsSubmodularConnectivity.nonneg`.
- `SimpleGraph.edgeCutBoundary`, `SimpleGraph.weightedVertexConn`,
  `SimpleGraph.isSubmodularConnectivity_weightedVertexConn`,
  `SimpleGraph.not_isSubmodular_weightedVertexConn_neg`.
- `Connectivity.IsTangle`, `Connectivity.IsTangle.not_compl_mem`,
  `Connectivity.IsTangle.notMem_empty`, `Connectivity.IsTangle.superset_mem`,
  `Connectivity.IsTangle.inter_mem`, `Connectivity.IsTangle.univ_mem_of_lt`,
  `Connectivity.IsTangle.two_le_card_of_lt`, `Connectivity.IsTangle.empty_of_order_zero`,
  `Connectivity.exists_isTangle_zero`, `Connectivity.IsTangle.order_le_max`,
  `Connectivity.tangleNumber`, `Connectivity.isGreatest_tangleNumber`,
  `Connectivity.tangleNumber_nonneg`, `Connectivity.IsTangle.order_le_tangleNumber`,
  `Connectivity.tangleNumber_le_max`.
- `Connectivity.exists_isTangle_and_tangleNumber_eq_two`,
  `Connectivity.not_isTangle_witnesses`, `Connectivity.tangleNumber_zero_and_one_witnesses`.
-/

public section

open Finset

namespace Connectivity

/-! ### 1. Normalized, Symmetric, and Submodular Connectivity Functions -/

section ConnectivityPredicates

variable {U : Type*}

/-- A set function `κ : Finset U → ℝ` is normalized if `κ ∅ = 0`. -/
def IsNormalized (κ : Finset U → ℝ) : Prop :=
  κ ∅ = 0

/-- Definitional expansion of `Connectivity.IsNormalized`. -/
theorem isNormalized_def (κ : Finset U → ℝ) : IsNormalized κ = (κ ∅ = 0) :=
  propext Iff.rfl

/-- Characterization of `Connectivity.IsNormalized`. -/
@[simp, grind =]
theorem isNormalized_iff {κ : Finset U → ℝ} : IsNormalized κ ↔ κ ∅ = 0 :=
  Iff.rfl

/-- A set function `κ : Finset U → ℝ` is symmetric if `κ Xᶜ = κ X` for every subset `X`. -/
def IsSymmetric [Fintype U] [DecidableEq U] (κ : Finset U → ℝ) : Prop :=
  ∀ X, κ Xᶜ = κ X

/-- Definitional expansion of `Connectivity.IsSymmetric`. -/
theorem isSymmetric_def [Fintype U] [DecidableEq U] (κ : Finset U → ℝ) :
    IsSymmetric κ = ∀ X, κ Xᶜ = κ X :=
  propext Iff.rfl

/-- Characterization of `Connectivity.IsSymmetric`. -/
@[simp, grind =]
theorem isSymmetric_iff [Fintype U] [DecidableEq U] {κ : Finset U → ℝ} :
    IsSymmetric κ ↔ ∀ X, κ Xᶜ = κ X :=
  Iff.rfl

/-- Extract complement symmetry at `X` from `Connectivity.IsSymmetric`. -/
theorem IsSymmetric.map_compl [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    (hκ : IsSymmetric κ) (X : Finset U) : κ Xᶜ = κ X :=
  hκ X

/-- A symmetric set function assigns equal values to `Finset.univ` and `∅`. -/
theorem IsSymmetric.map_univ_eq_map_empty [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    (hκ : IsSymmetric κ) : κ Finset.univ = κ ∅ := by
  simpa only [Finset.compl_empty] using hκ ∅

/-- A set function `κ : Finset U → ℝ` is a submodular connectivity function if it is normalized
(`κ ∅ = 0`) and symmetric submodular (`TauCeti.IsSymmSubmodular κ`). -/
def IsSubmodularConnectivity [Fintype U] [DecidableEq U] (κ : Finset U → ℝ) : Prop :=
  κ ∅ = 0 ∧ TauCeti.IsSymmSubmodular κ

/-- Definitional expansion of `Connectivity.IsSubmodularConnectivity`. -/
theorem isSubmodularConnectivity_def [Fintype U] [DecidableEq U] (κ : Finset U → ℝ) :
    IsSubmodularConnectivity κ = (κ ∅ = 0 ∧ TauCeti.IsSymmSubmodular κ) :=
  propext Iff.rfl

/-- Characterization of `Connectivity.IsSubmodularConnectivity`. -/
@[simp, grind =]
theorem isSubmodularConnectivity_iff [Fintype U] [DecidableEq U] {κ : Finset U → ℝ} :
    IsSubmodularConnectivity κ ↔ κ ∅ = 0 ∧ TauCeti.IsSymmSubmodular κ :=
  Iff.rfl

namespace IsSubmodularConnectivity

variable [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}

/-- Extract `Connectivity.IsNormalized` from `Connectivity.IsSubmodularConnectivity`. -/
theorem isNormalized (hκ : IsSubmodularConnectivity κ) : IsNormalized κ :=
  hκ.1

/-- A submodular connectivity function vanishes at `∅`. -/
theorem map_empty (hκ : IsSubmodularConnectivity κ) : κ ∅ = 0 :=
  hκ.1

/-- Extract the underlying `TauCeti.IsSymmSubmodular` witness. -/
theorem isSymmSubmodular (hκ : IsSubmodularConnectivity κ) : TauCeti.IsSymmSubmodular κ :=
  hκ.2

/-- Extract `Connectivity.IsSymmetric` from `Connectivity.IsSubmodularConnectivity`. -/
theorem isSymmetric (hκ : IsSubmodularConnectivity κ) : IsSymmetric κ :=
  hκ.2.symm

/-- Complement symmetry for a submodular connectivity function. -/
theorem symm (hκ : IsSubmodularConnectivity κ) (X : Finset U) : κ Xᶜ = κ X :=
  hκ.2.symm X

/-- Submodularity for a submodular connectivity function. -/
theorem submodular (hκ : IsSubmodularConnectivity κ) : TauCeti.IsSubmodular κ :=
  hκ.2.submodular

/-- A submodular connectivity function vanishes at `Finset.univ`. -/
theorem map_univ (hκ : IsSubmodularConnectivity κ) : κ Finset.univ = 0 := by
  simpa only [Finset.compl_empty] using (hκ.symm ∅).trans hκ.map_empty

/-- Every submodular connectivity function is everywhere nonnegative. -/
theorem nonneg (hκ : IsSubmodularConnectivity κ) (X : Finset U) : 0 ≤ κ X := by
  have h := hκ.submodular.apply X Xᶜ
  have hsup : X ⊔ Xᶜ = Finset.univ := sup_compl_eq_top
  have hinf : X ⊓ Xᶜ = ∅ := inf_compl_eq_bot
  rw [hsup, hinf, hκ.map_univ, hκ.map_empty, hκ.symm X, zero_add] at h
  linarith

end IsSubmodularConnectivity

end ConnectivityPredicates

end Connectivity

namespace SimpleGraph

/-! ### 2. Edge-Cut Vertex Boundary and Weighted Vertex Connectivity -/

section WeightedVertexConn

variable {V : Type*}

/-- The vertex boundary of an edge subset `X : Finset G.edgeSet`: the set of vertices incident to
at least one edge in `X` and at least one edge in `Xᶜ`. -/
def edgeCutBoundary (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (X : Finset G.edgeSet) : Finset V :=
  Finset.univ.filter fun v ↦ (∃ e ∈ X, v ∈ e.1) ∧ (∃ e ∈ Xᶜ, v ∈ e.1)

/-- Definitional expansion of `SimpleGraph.edgeCutBoundary`. -/
theorem edgeCutBoundary_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (X : Finset G.edgeSet) :
    G.edgeCutBoundary X =
      Finset.univ.filter fun v ↦ (∃ e ∈ X, v ∈ e.1) ∧ (∃ e ∈ Xᶜ, v ∈ e.1) :=
  Eq.symm rfl

/-- Membership characterization for `SimpleGraph.edgeCutBoundary`. -/
@[simp, grind =]
theorem mem_edgeCutBoundary_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset G.edgeSet} {v : V} :
    v ∈ G.edgeCutBoundary X ↔ (∃ e ∈ X, v ∈ e.1) ∧ (∃ e ∈ Xᶜ, v ∈ e.1) := by
  simp only [edgeCutBoundary_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The edge-cut vertex boundary of the empty edge set is empty. -/
@[simp]
theorem edgeCutBoundary_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeCutBoundary (∅ : Finset G.edgeSet) = ∅ := by
  ext v
  simp only [mem_edgeCutBoundary_iff, Finset.notMem_empty, false_and, exists_false, notMem_empty]

/-- The edge-cut vertex boundary of the full edge set is empty. -/
@[simp]
theorem edgeCutBoundary_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeCutBoundary (Finset.univ : Finset G.edgeSet) = ∅ := by
  ext v
  simp only [mem_edgeCutBoundary_iff, Finset.compl_univ, Finset.notMem_empty, false_and,
    exists_false, and_false, notMem_empty]

/-- Complement symmetry of `SimpleGraph.edgeCutBoundary`. -/
@[simp, grind =]
theorem edgeCutBoundary_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset G.edgeSet) :
    G.edgeCutBoundary Xᶜ = G.edgeCutBoundary X := by
  ext v
  rw [mem_edgeCutBoundary_iff, mem_edgeCutBoundary_iff, compl_compl, and_comm]

/-- The weighted vertex connectivity function `G.weightedVertexConn w X` on `Finset G.edgeSet`,
summing vertex weights `w v` over all vertices in `G.edgeCutBoundary X`. -/
def weightedVertexConn (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : V → ℝ) (X : Finset G.edgeSet) : ℝ :=
  ∑ v ∈ G.edgeCutBoundary X, w v

/-- Definitional expansion of `SimpleGraph.weightedVertexConn`. -/
theorem weightedVertexConn_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : V → ℝ) (X : Finset G.edgeSet) :
    G.weightedVertexConn w X = ∑ v ∈ G.edgeCutBoundary X, w v :=
  Eq.symm rfl

/-- Weighted vertex connectivity vanishes at `∅`. -/
@[simp]
theorem weightedVertexConn_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) :
    G.weightedVertexConn w (∅ : Finset G.edgeSet) = 0 := by
  simp only [weightedVertexConn_def, edgeCutBoundary_empty, Finset.sum_empty]

/-- Weighted vertex connectivity vanishes at `Finset.univ`. -/
@[simp]
theorem weightedVertexConn_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) :
    G.weightedVertexConn w (Finset.univ : Finset G.edgeSet) = 0 := by
  simp only [weightedVertexConn_def, edgeCutBoundary_univ, Finset.sum_empty]

/-- Complement symmetry of `SimpleGraph.weightedVertexConn`. -/
@[simp, grind =]
theorem weightedVertexConn_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) (X : Finset G.edgeSet) :
    G.weightedVertexConn w Xᶜ = G.weightedVertexConn w X := by
  simp only [weightedVertexConn_def, edgeCutBoundary_compl]

private lemma edgeCutBoundary_union_subset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset G.edgeSet) :
    G.edgeCutBoundary (X ∪ Y) ⊆ G.edgeCutBoundary X ∪ G.edgeCutBoundary Y := by
  intro v hv
  rw [mem_edgeCutBoundary_iff] at hv
  rcases hv with ⟨⟨e₁, he₁, hv₁⟩, ⟨e₂, he₂, hv₂⟩⟩
  rw [Finset.mem_compl, Finset.mem_union, not_or] at he₂
  rw [Finset.mem_union] at he₁
  rw [Finset.mem_union, mem_edgeCutBoundary_iff, mem_edgeCutBoundary_iff]
  rcases he₁ with he₁X | he₁Y
  · exact Or.inl ⟨⟨e₁, he₁X, hv₁⟩, ⟨e₂, Finset.mem_compl.mpr he₂.1, hv₂⟩⟩
  · exact Or.inr ⟨⟨e₁, he₁Y, hv₁⟩, ⟨e₂, Finset.mem_compl.mpr he₂.2, hv₂⟩⟩

private lemma edgeCutBoundary_inter_subset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset G.edgeSet) :
    G.edgeCutBoundary (X ∩ Y) ⊆ G.edgeCutBoundary X ∪ G.edgeCutBoundary Y := by
  intro v hv
  rw [mem_edgeCutBoundary_iff] at hv
  rcases hv with ⟨⟨e₁, he₁, hv₁⟩, ⟨e₂, he₂, hv₂⟩⟩
  rw [Finset.mem_inter] at he₁
  rw [Finset.mem_compl, Finset.mem_inter, not_and_or] at he₂
  rw [Finset.mem_union, mem_edgeCutBoundary_iff, mem_edgeCutBoundary_iff]
  rcases he₂ with he₂X | he₂Y
  · exact Or.inl ⟨⟨e₁, he₁.1, hv₁⟩, ⟨e₂, Finset.mem_compl.mpr he₂X, hv₂⟩⟩
  · exact Or.inr ⟨⟨e₁, he₁.2, hv₁⟩, ⟨e₂, Finset.mem_compl.mpr he₂Y, hv₂⟩⟩

private lemma edgeCutBoundary_union_inter_edgeCutBoundary_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset G.edgeSet) :
    G.edgeCutBoundary (X ∪ Y) ∩ G.edgeCutBoundary (X ∩ Y) ⊆
      G.edgeCutBoundary X ∩ G.edgeCutBoundary Y := by
  intro v hv
  rw [Finset.mem_inter, mem_edgeCutBoundary_iff, mem_edgeCutBoundary_iff] at hv
  rcases hv with ⟨⟨_, ⟨e₂, he₂, hv₂⟩⟩, ⟨⟨e₃, he₃, hv₃⟩, _⟩⟩
  rw [Finset.mem_compl, Finset.mem_union, not_or] at he₂
  rw [Finset.mem_inter] at he₃
  rw [Finset.mem_inter, mem_edgeCutBoundary_iff, mem_edgeCutBoundary_iff]
  exact ⟨⟨⟨e₃, he₃.1, hv₃⟩, ⟨e₂, Finset.mem_compl.mpr he₂.1, hv₂⟩⟩,
    ⟨⟨e₃, he₃.2, hv₃⟩, ⟨e₂, Finset.mem_compl.mpr he₂.2, hv₂⟩⟩⟩

/-- When vertex weights `w` are everywhere nonnegative, `G.weightedVertexConn w` is a submodular
connectivity function on `Finset G.edgeSet`. -/
theorem isSubmodularConnectivity_weightedVertexConn [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    Connectivity.IsSubmodularConnectivity (G.weightedVertexConn w) := by
  refine (Connectivity.isSubmodularConnectivity_iff).mpr
    ⟨G.weightedVertexConn_empty w, ⟨G.weightedVertexConn_compl w, ?_⟩⟩
  refine (TauCeti.isSubmodular_def _).mpr fun X Y ↦ ?_
  change G.weightedVertexConn w (X ∪ Y) + G.weightedVertexConn w (X ∩ Y) ≤
    G.weightedVertexConn w X + G.weightedVertexConn w Y
  simp only [weightedVertexConn_def]
  conv_lhs => rw [← Finset.sum_union_inter]
  conv_rhs => rw [← Finset.sum_union_inter]
  have h1 : G.edgeCutBoundary (X ∪ Y) ∪ G.edgeCutBoundary (X ∩ Y) ⊆
      G.edgeCutBoundary X ∪ G.edgeCutBoundary Y :=
    Finset.union_subset (edgeCutBoundary_union_subset G X Y) (edgeCutBoundary_inter_subset G X Y)
  have h2 := edgeCutBoundary_union_inter_edgeCutBoundary_subset G X Y
  exact add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg h1 fun v _ _ ↦ hw v)
    (Finset.sum_le_sum_of_subset_of_nonneg h2 fun v _ _ ↦ hw v)

/-- Negative vertex weights on `pathGraph 3` refute submodularity of
`SimpleGraph.weightedVertexConn`, showing that the nonnegativity assumption `∀ v, 0 ≤ w v` is
essential. -/
theorem not_isSubmodular_weightedVertexConn_neg :
    ¬ TauCeti.IsSubmodular ((pathGraph 3).weightedVertexConn (fun _ ↦ (-1 : ℝ))) := by
  intro hsub
  let e₀ : (pathGraph 3).edgeSet := ⟨s(0, 1), by simp [pathGraph_adj]⟩
  let e₁ : (pathGraph 3).edgeSet := ⟨s(1, 2), by simp [pathGraph_adj]⟩
  have he_ne : e₀ ≠ e₁ := by decide
  have he_all : ∀ e : (pathGraph 3).edgeSet, e = e₀ ∨ e = e₁ := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [mem_edgeSet, pathGraph_adj] at he
      fin_cases a <;> fin_cases b <;> simp at he
      · exact Or.inl rfl
      · exact Or.inl (Subtype.ext Sym2.eq_swap)
      · exact Or.inr rfl
      · exact Or.inr (Subtype.ext Sym2.eq_swap)
  have hX : (pathGraph 3).edgeCutBoundary {e₀} = {1} := by
    ext v
    rw [mem_edgeCutBoundary_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
      rw [Finset.mem_singleton] at ha; rw [Finset.mem_compl, Finset.mem_singleton] at hb
      subst ha; rcases he_all b with rfl | rfl
      · exact (hb rfl).elim
      · fin_cases v <;> simp_all [e₀, e₁]
    · rintro rfl
      exact ⟨⟨e₀, Finset.mem_singleton_self _, by simp [e₀]⟩,
        ⟨e₁, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr he_ne.symm), by simp [e₁]⟩⟩
  have hY : (pathGraph 3).edgeCutBoundary {e₁} = {1} := by
    ext v
    rw [mem_edgeCutBoundary_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
      rw [Finset.mem_singleton] at ha; rw [Finset.mem_compl, Finset.mem_singleton] at hb
      subst ha; rcases he_all b with rfl | rfl
      · fin_cases v <;> simp_all [e₀, e₁]
      · exact (hb rfl).elim
    · rintro rfl
      exact ⟨⟨e₁, Finset.mem_singleton_self _, by simp [e₁]⟩,
        ⟨e₀, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr he_ne), by simp [e₀]⟩⟩
  have hinter : ({e₀} : Finset (pathGraph 3).edgeSet) ∩ {e₁} = ∅ := by simp [he_ne]
  have hunion : ({e₀} : Finset (pathGraph 3).edgeSet) ∪ {e₁} = Finset.univ := by
    ext e; simp [he_all e]
  have hineq := hsub.apply ({e₀} : Finset (pathGraph 3).edgeSet) {e₁}
  change (pathGraph 3).weightedVertexConn (fun _ ↦ (-1 : ℝ)) ({e₀} ∪ {e₁}) +
      (pathGraph 3).weightedVertexConn (fun _ ↦ (-1 : ℝ)) ({e₀} ∩ {e₁}) ≤
    (pathGraph 3).weightedVertexConn (fun _ ↦ (-1 : ℝ)) {e₀} +
      (pathGraph 3).weightedVertexConn (fun _ ↦ (-1 : ℝ)) {e₁} at hineq
  rw [hunion, hinter, weightedVertexConn_univ, weightedVertexConn_empty,
    weightedVertexConn_def, hX, weightedVertexConn_def, hY] at hineq
  norm_num at hineq

end WeightedVertexConn

end SimpleGraph

namespace Connectivity

/-! ### 3. Connectivity Tangles and Tangle Number -/

section Tangles

variable {U : Type*}

/-- A `κ`-tangle of order `k ≥ 0` on `U` is a family `𝒯 : Set (Finset U)` of subsets of `κ`-value
strictly less than `k` orienting every `< k`-cut `(X, Xᶜ)` such that no three sets in `𝒯` have
empty intersection and no singleton lies in `𝒯`. -/
def IsTangle [Fintype U] [DecidableEq U] (κ : Finset U → ℝ) (k : ℝ) (𝒯 : Set (Finset U)) : Prop :=
  0 ≤ k ∧
    (∀ X ∈ 𝒯, κ X < k) ∧
    (∀ X, κ X < k → X ∈ 𝒯 ∨ Xᶜ ∈ 𝒯) ∧
    (∀ X₁ ∈ 𝒯, ∀ X₂ ∈ 𝒯, ∀ X₃ ∈ 𝒯, (X₁ ∩ X₂ ∩ X₃).Nonempty) ∧
    (∀ x : U, {x} ∉ 𝒯)

/-- Definitional expansion of `Connectivity.IsTangle`. -/
theorem isTangle_def [Fintype U] [DecidableEq U] (κ : Finset U → ℝ) (k : ℝ)
    (𝒯 : Set (Finset U)) :
    IsTangle κ k 𝒯 =
      (0 ≤ k ∧
        (∀ X ∈ 𝒯, κ X < k) ∧
        (∀ X, κ X < k → X ∈ 𝒯 ∨ Xᶜ ∈ 𝒯) ∧
        (∀ X₁ ∈ 𝒯, ∀ X₂ ∈ 𝒯, ∀ X₃ ∈ 𝒯, (X₁ ∩ X₂ ∩ X₃).Nonempty) ∧
        (∀ x : U, {x} ∉ 𝒯)) :=
  propext Iff.rfl

/-- Characterization of `Connectivity.IsTangle`. -/
@[simp, grind =]
theorem isTangle_iff [Fintype U] [DecidableEq U] {κ : Finset U → ℝ} {k : ℝ}
    {𝒯 : Set (Finset U)} :
    IsTangle κ k 𝒯 ↔
      0 ≤ k ∧
        (∀ X ∈ 𝒯, κ X < k) ∧
        (∀ X, κ X < k → X ∈ 𝒯 ∨ Xᶜ ∈ 𝒯) ∧
        (∀ X₁ ∈ 𝒯, ∀ X₂ ∈ 𝒯, ∀ X₃ ∈ 𝒯, (X₁ ∩ X₂ ∩ X₃).Nonempty) ∧
        (∀ x : U, {x} ∉ 𝒯) :=
  Iff.rfl

namespace IsTangle

variable [Fintype U] [DecidableEq U] {κ : Finset U → ℝ} {k : ℝ} {𝒯 : Set (Finset U)}

/-- The order of any tangle is nonnegative. -/
theorem order_nonneg (h𝒯 : IsTangle κ k 𝒯) : 0 ≤ k :=
  h𝒯.1

/-- Every set in a tangle of order `k` has `κ`-value strictly less than `k`. -/
theorem lt_order (h𝒯 : IsTangle κ k 𝒯) {X : Finset U} (hX : X ∈ 𝒯) : κ X < k :=
  h𝒯.2.1 X hX

/-- Every subset with `κ X < k` has either `X ∈ 𝒯` or `Xᶜ ∈ 𝒯`. -/
theorem mem_or_compl_mem (h𝒯 : IsTangle κ k 𝒯) {X : Finset U} (hX : κ X < k) :
    X ∈ 𝒯 ∨ Xᶜ ∈ 𝒯 :=
  h𝒯.2.2.1 X hX

/-- Any three sets in a tangle have nonempty common intersection. -/
theorem inter_three_nonempty (h𝒯 : IsTangle κ k 𝒯) {X₁ X₂ X₃ : Finset U}
    (h₁ : X₁ ∈ 𝒯) (h₂ : X₂ ∈ 𝒯) (h₃ : X₃ ∈ 𝒯) : (X₁ ∩ X₂ ∩ X₃).Nonempty :=
  h𝒯.2.2.2.1 X₁ h₁ X₂ h₂ X₃ h₃

/-- No singleton lies in a tangle. -/
theorem singleton_notMem (h𝒯 : IsTangle κ k 𝒯) (x : U) : {x} ∉ 𝒯 :=
  h𝒯.2.2.2.2 x

/-- A tangle never contains both a set and its complement. -/
theorem not_compl_mem (h𝒯 : IsTangle κ k 𝒯) {X : Finset U} (hX : X ∈ 𝒯) : Xᶜ ∉ 𝒯 := by
  intro hXc
  have hne := h𝒯.inter_three_nonempty hX hXc hX
  have hbot : X ∩ Xᶜ = ∅ := inf_compl_eq_bot
  rw [hbot, Finset.empty_inter] at hne
  exact Finset.not_nonempty_empty hne

/-- The empty set never belongs to a tangle. -/
theorem notMem_empty (h𝒯 : IsTangle κ k 𝒯) : (∅ : Finset U) ∉ 𝒯 := by
  intro h0
  have hne := h𝒯.inter_three_nonempty h0 h0 h0
  simp only [Finset.inter_self] at hne
  exact Finset.not_nonempty_empty hne

/-- Tangles are closed under taking supersets of `κ`-value strictly below the order. -/
theorem superset_mem (h𝒯 : IsTangle κ k 𝒯) {X Y : Finset U} (hX : X ∈ 𝒯) (hXY : X ⊆ Y)
    (hYk : κ Y < k) : Y ∈ 𝒯 := by
  rcases h𝒯.mem_or_compl_mem hYk with hY | hYc
  · exact hY
  · exfalso
    have hne := h𝒯.inter_three_nonempty hX hYc hX
    have hempty : X ∩ Yᶜ ∩ X = ∅ := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty, iff_false]
      rintro ⟨⟨huX, huY⟩, _⟩
      exact huY (hXY huX)
    rw [hempty] at hne
    exact Finset.not_nonempty_empty hne

/-- Tangles are closed under pairwise intersections of `κ`-value strictly below the order. -/
theorem inter_mem (h𝒯 : IsTangle κ k 𝒯) {X Y : Finset U} (hX : X ∈ 𝒯) (hY : Y ∈ 𝒯)
    (hXYk : κ (X ∩ Y) < k) : X ∩ Y ∈ 𝒯 := by
  rcases h𝒯.mem_or_compl_mem hXYk with hXY | hXYc
  · exact hXY
  · exfalso
    have hne := h𝒯.inter_three_nonempty hX hY hXYc
    have hbot : X ∩ Y ∩ (X ∩ Y)ᶜ = ∅ := inf_compl_eq_bot
    rw [hbot] at hne
    exact Finset.not_nonempty_empty hne

/-- Whenever `κ ∅ < k`, `Finset.univ` belongs to every `κ`-tangle of order `k`. -/
theorem univ_mem_of_lt (h𝒯 : IsTangle κ k 𝒯) (h0 : κ ∅ < k) : Finset.univ ∈ 𝒯 := by
  rcases h𝒯.mem_or_compl_mem h0 with hE | hU
  · exact (h𝒯.notMem_empty hE).elim
  · simpa only [Finset.compl_empty] using hU

/-- Any tangle of order `k` with `κ ∅ < k` forces `2 ≤ Fintype.card U`. -/
theorem two_le_card_of_lt (h𝒯 : IsTangle κ k 𝒯) (h0 : κ ∅ < k) : 2 ≤ Fintype.card U := by
  have huniv : Finset.univ ∈ 𝒯 := h𝒯.univ_mem_of_lt h0
  by_contra hlt
  have hle : Fintype.card U ≤ 1 := Nat.lt_succ_iff.mp (lt_of_not_ge hlt)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hcard0 | hcard1
  · have hE : (Finset.univ : Finset U) = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_univ, hcard0]
    rw [hE] at huniv
    exact h𝒯.notMem_empty huniv
  · obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hcard1
    have hU : (Finset.univ : Finset U) = {x} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact hx y
    rw [hU] at huniv
    exact h𝒯.singleton_notMem x huniv

/-- If `κ` is everywhere nonnegative, the only `κ`-tangle of order `0` is `∅`. -/
theorem empty_of_order_zero (hκ : ∀ X, 0 ≤ κ X) (h𝒯 : IsTangle κ 0 𝒯) : 𝒯 = ∅ := by
  ext X
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hX
  exact (h𝒯.lt_order hX).not_ge (hκ X)

end IsTangle

/-- For any everywhere nonnegative `κ`, the empty family is a `κ`-tangle of order `0`. -/
theorem exists_isTangle_zero [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    (hκ : ∀ X, 0 ≤ κ X) : IsTangle κ 0 ∅ := by
  refine ⟨le_rfl, fun _ h ↦ False.elim h, fun X hX ↦ (not_lt_of_ge (hκ X) hX).elim,
    fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

/-- The order of any `κ`-tangle is bounded above by the maximum value of `κ`. -/
theorem IsTangle.order_le_max [Fintype U] [DecidableEq U] {κ : Finset U → ℝ} {k : ℝ}
    {𝒯 : Set (Finset U)} (h𝒯 : IsTangle κ k 𝒯) :
    k ≤ Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ κ := by
  by_contra hlt
  have hall : ∀ X : Finset U, κ X < k := fun X ↦
    (Finset.le_sup' κ (Finset.mem_univ X)).trans_lt (lt_of_not_ge hlt)
  have huniv : Finset.univ ∈ 𝒯 := h𝒯.univ_mem_of_lt (hall ∅)
  classical
  let 𝒯fin : Finset (Finset U) := Finset.univ.filter (· ∈ 𝒯)
  have h𝒯fin : 𝒯fin.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  have hI : 𝒯fin.inf' h𝒯fin id ∈ 𝒯 := by
    refine Finset.inf'_induction h𝒯fin id (p := (· ∈ 𝒯)) (fun A hA B hB ↦ ?_)
      (fun A hA ↦ (Finset.mem_filter.mp hA).2)
    exact h𝒯.inter_mem hA hB (hall (A ∩ B))
  have hIne : (𝒯fin.inf' h𝒯fin id).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    rw [hE] at hI
    exact h𝒯.notMem_empty hI
  obtain ⟨x, hx⟩ := hIne
  have hxc : ({x} : Finset U)ᶜ ∈ 𝒯 := by
    rcases h𝒯.mem_or_compl_mem (hall {x}) with hs | hsc
    · exact (h𝒯.singleton_notMem x hs).elim
    · exact hsc
  have hsub : 𝒯fin.inf' h𝒯fin id ⊆ ({x} : Finset U)ᶜ :=
    Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩)
  exact (Finset.mem_compl.mp (hsub hx)) (Finset.mem_singleton_self x)

/-- The tangle number of a set function `κ : Finset U → ℝ` is the supremum of all orders `k ≥ 0`
admitting a `κ`-tangle. -/
noncomputable def tangleNumber [Fintype U] [DecidableEq U] (κ : Finset U → ℝ) : ℝ :=
  sSup {k : ℝ | 0 ≤ k ∧ ∃ 𝒯, IsTangle κ k 𝒯}

/-- Definitional expansion of `Connectivity.tangleNumber`. -/
theorem tangleNumber_def [Fintype U] [DecidableEq U] (κ : Finset U → ℝ) :
    tangleNumber κ = sSup {k : ℝ | 0 ≤ k ∧ ∃ 𝒯, IsTangle κ k 𝒯} :=
  Eq.symm rfl

/-- For any everywhere nonnegative set function `κ`, `tangleNumber κ` is the greatest order
admitting a `κ`-tangle. -/
theorem isGreatest_tangleNumber [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    (hκ : ∀ X, 0 ≤ κ X) :
    IsGreatest {k : ℝ | 0 ≤ k ∧ ∃ 𝒯, IsTangle κ k 𝒯} (tangleNumber κ) := by
  let S : Set ℝ := {k : ℝ | 0 ≤ k ∧ ∃ 𝒯, IsTangle κ k 𝒯}
  have hSne : S.Nonempty := ⟨0, le_rfl, ∅, exists_isTangle_zero hκ⟩
  have hSbdd : BddAbove S := ⟨Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ κ, by
    rintro k ⟨_, 𝒯, h𝒯⟩
    exact h𝒯.order_le_max⟩
  have hk_nonneg : 0 ≤ tangleNumber κ := le_csSup hSbdd ⟨le_rfl, ∅, exists_isTangle_zero hκ⟩
  refine ⟨⟨hk_nonneg, ?_⟩, fun k hk ↦ le_csSup hSbdd hk⟩
  classical
  let B : Finset (Finset U) := Finset.univ.filter (fun X ↦ κ X < tangleNumber κ)
  by_cases hB : B.Nonempty
  · let m : ℝ := B.sup' hB κ
    have hm_lt : m < tangleNumber κ :=
      (Finset.sup'_lt_iff hB).mpr fun X hX ↦ (Finset.mem_filter.mp hX).2
    obtain ⟨k, ⟨hk_nonneg', 𝒯, h𝒯⟩, hmk⟩ := (lt_csSup_iff hSbdd hSne).mp hm_lt
    have hkt : k ≤ tangleNumber κ := le_csSup hSbdd ⟨hk_nonneg', 𝒯, h𝒯⟩
    refine ⟨𝒯, hk_nonneg, fun X hX ↦ (h𝒯.lt_order hX).trans_le hkt, fun X hX ↦ ?_,
      fun X₁ h₁ X₂ h₂ X₃ h₃ ↦ h𝒯.inter_three_nonempty h₁ h₂ h₃, h𝒯.singleton_notMem⟩
    have hXB : X ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩
    exact h𝒯.mem_or_compl_mem ((Finset.le_sup' κ hXB).trans_lt hmk)
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    refine ⟨∅, hk_nonneg, fun _ h ↦ False.elim h, fun X hX ↦ ?_,
      fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
    have hXB : X ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩
    rw [hB] at hXB
    exact (Finset.notMem_empty X hXB).elim

/-- The tangle number of an everywhere nonnegative set function is nonnegative. -/
theorem tangleNumber_nonneg [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    (hκ : ∀ X, 0 ≤ κ X) : 0 ≤ tangleNumber κ :=
  (isGreatest_tangleNumber hκ).1.1

/-- The order of any `κ`-tangle is at most `tangleNumber κ` when `κ` is nonnegative. -/
theorem IsTangle.order_le_tangleNumber [Fintype U] [DecidableEq U] {κ : Finset U → ℝ} {k : ℝ}
    {𝒯 : Set (Finset U)} (hκ : ∀ X, 0 ≤ κ X) (h𝒯 : IsTangle κ k 𝒯) :
    k ≤ tangleNumber κ :=
  (isGreatest_tangleNumber hκ).2 ⟨h𝒯.order_nonneg, 𝒯, h𝒯⟩

/-- The tangle number of `κ` is bounded above by the maximum value of `κ`. -/
theorem tangleNumber_le_max [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    (hκ : ∀ X, 0 ≤ κ X) :
    tangleNumber κ ≤ Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ κ := by
  obtain ⟨⟨_, 𝒯, h𝒯⟩, _⟩ := isGreatest_tangleNumber hκ
  exact h𝒯.order_le_max

end Tangles

/-! ### 4. Concrete Submodular and Tangle Witnesses -/

section Witnesses

private noncomputable def starEdgeCut (i : Fin 4) (X : Finset (Fin 4)) : ℝ :=
  if (0 ∈ X ↔ i ∈ X) then 0 else (2 : ℝ) / 3

private noncomputable def starCutConn (X : Finset (Fin 4)) : ℝ :=
  starEdgeCut 1 X + starEdgeCut 2 X + starEdgeCut 3 X

private lemma starEdgeCut_le (i : Fin 4) (X : Finset (Fin 4)) :
    starEdgeCut i X ≤ (2 : ℝ) / 3 := by
  dsimp only [starEdgeCut]; split_ifs <;> norm_num

private lemma starCutConn_le_two (X : Finset (Fin 4)) : starCutConn X ≤ 2 := by
  have h1 := starEdgeCut_le 1 X
  have h2 := starEdgeCut_le 2 X
  have h3 := starEdgeCut_le 3 X
  dsimp only [starCutConn]
  linarith

private lemma starEdgeCut_submodular (i : Fin 4) (X Y : Finset (Fin 4)) :
    starEdgeCut i (X ∪ Y) + starEdgeCut i (X ∩ Y) ≤ starEdgeCut i X + starEdgeCut i Y := by
  dsimp only [starEdgeCut]
  by_cases h0X : (0 : Fin 4) ∈ X <;> by_cases hiX : i ∈ X <;>
    by_cases h0Y : (0 : Fin 4) ∈ Y <;> by_cases hiY : i ∈ Y <;>
    simp [Finset.mem_union, Finset.mem_inter, h0X, hiX, h0Y, hiY] <;> norm_num

private lemma isSubmodularConnectivity_starCutConn :
    IsSubmodularConnectivity starCutConn := by
  refine ⟨by simp [starCutConn, starEdgeCut], ⟨fun X ↦ ?_, (TauCeti.isSubmodular_def _).mpr ?_⟩⟩
  · dsimp only [starCutConn, starEdgeCut]
    simp only [Finset.mem_compl, not_iff_not]
  · intro X Y
    change starCutConn (X ∪ Y) + starCutConn (X ∩ Y) ≤ starCutConn X + starCutConn Y
    have h1 := starEdgeCut_submodular 1 X Y
    have h2 := starEdgeCut_submodular 2 X Y
    have h3 := starEdgeCut_submodular 3 X Y
    dsimp only [starCutConn]
    linarith

private lemma starCutConn_lt_two_of_mem_zero {X : Finset (Fin 4)}
    (h0 : (0 : Fin 4) ∈ X) (hcard : 2 ≤ X.card) : starCutConn X < 2 := by
  obtain ⟨y, hyX, hy0⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le (by omega) hcard) 0
  have h1 := starEdgeCut_le 1 X
  have h2 := starEdgeCut_le 2 X
  have h3 := starEdgeCut_le 3 X
  fin_cases y
  · exact (hy0 rfl).elim
  · have h01 : starEdgeCut 1 X = 0 := by simp_all [starEdgeCut]
    dsimp only [starCutConn]; linarith
  · have h02 : starEdgeCut 2 X = 0 := by simp_all [starEdgeCut]
    dsimp only [starCutConn]; linarith
  · have h03 : starEdgeCut 3 X = 0 := by simp_all [starEdgeCut]
    dsimp only [starCutConn]; linarith

private lemma two_le_card_of_mem_zero_of_starCutConn_lt_two {X : Finset (Fin 4)}
    (h0 : (0 : Fin 4) ∈ X) (hlt : starCutConn X < 2) : 2 ≤ X.card := by
  by_contra hcard
  have hle : X.card ≤ 1 := by omega
  have hX0 : X = {0} := Finset.card_le_one.mp hle |> fun h ↦ by
    ext z; simp only [Finset.mem_singleton]
    exact ⟨fun hz ↦ h z hz 0 h0, fun hzeq ↦ hzeq ▸ h0⟩
  subst hX0
  have heq : starCutConn {0} = 2 := by
    dsimp only [starCutConn, starEdgeCut]; norm_num
  linarith

private lemma isTangle_starCutConn :
    IsTangle starCutConn 2 {X : Finset (Fin 4) | (0 : Fin 4) ∈ X ∧ 2 ≤ X.card} := by
  refine ⟨by norm_num, fun X hX ↦ starCutConn_lt_two_of_mem_zero hX.1 hX.2,
    fun X hX ↦ ?_, fun X₁ h₁ X₂ h₂ X₃ h₃ ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases h0 : (0 : Fin 4) ∈ X
    · exact Or.inl ⟨h0, two_le_card_of_mem_zero_of_starCutConn_lt_two h0 hX⟩
    · have h0c : (0 : Fin 4) ∈ Xᶜ := Finset.mem_compl.mpr h0
      have hXc : starCutConn Xᶜ < 2 := by
        rwa [isSubmodularConnectivity_starCutConn.symm X]
      exact Or.inr ⟨h0c, two_le_card_of_mem_zero_of_starCutConn_lt_two h0c hXc⟩
  · exact ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h₁.1, h₂.1⟩, h₃.1⟩⟩
  · have hcard : ({x} : Finset (Fin 4)).card = 1 := Finset.card_singleton x
    have h2 := hx.2
    omega

/-- Positive witnesses for `Connectivity.IsSubmodularConnectivity`, `Connectivity.IsTangle`, and
`Connectivity.tangleNumber`: the scaled star-cut submodular connectivity function on `Fin 4`
admits a tangle of order `2` and satisfies `tangleNumber κ = 2`. -/
theorem exists_isTangle_and_tangleNumber_eq_two :
    ∃ (κ : Finset (Fin 4) → ℝ) (𝒯 : Set (Finset (Fin 4))),
      IsSubmodularConnectivity κ ∧ IsTangle κ 2 𝒯 ∧ tangleNumber κ = 2 := by
  refine ⟨starCutConn, {X : Finset (Fin 4) | (0 : Fin 4) ∈ X ∧ 2 ≤ X.card},
    isSubmodularConnectivity_starCutConn, isTangle_starCutConn, le_antisymm ?_ ?_⟩
  · exact (tangleNumber_le_max isSubmodularConnectivity_starCutConn.nonneg).trans
      (Finset.sup'_le _ _ fun X _ ↦ starCutConn_le_two X)
  · exact isTangle_starCutConn.order_le_tangleNumber isSubmodularConnectivity_starCutConn.nonneg

/-- Negative witnesses for `Connectivity.IsTangle`: no family can be a tangle of order strictly
exceeding the maximum value of a submodular connectivity function, `∅` cannot be a tangle when
`κ ∅ < 1`, and including a singleton invalidates `IsTangle`. -/
theorem not_isTangle_witnesses :
    (∃ κ : Finset (Fin 4) → ℝ, IsSubmodularConnectivity κ ∧ ∀ 𝒯, ¬ IsTangle κ 3 𝒯) ∧
      (∀ {U : Type*} [Fintype U] [DecidableEq U] (κ : Finset U → ℝ),
        κ ∅ = 0 → ¬ IsTangle κ 1 ∅) ∧
      ¬ IsTangle
        (fun X : Finset (Fin 3) ↦ if X = ∅ ∨ X = Finset.univ then (0 : ℝ) else 1)
        1 {{0}, Finset.univ} := by
  refine ⟨⟨starCutConn, isSubmodularConnectivity_starCutConn, fun 𝒯 h𝒯 ↦ ?_⟩,
    fun κ h0 h𝒯 ↦ Set.notMem_empty _ (h𝒯.univ_mem_of_lt (by rw [h0]; norm_num)),
    fun h𝒯 ↦ h𝒯.singleton_notMem 0 (Set.mem_insert _ _)⟩
  have hle := h𝒯.order_le_max
  have hmax : Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ starCutConn ≤ 2 :=
    Finset.sup'_le _ _ fun X _ ↦ starCutConn_le_two X
  linarith

/-- Witness for `Connectivity.tangleNumber`: the identically zero set function has tangle number
`0`, while the unit cut indicator on `Fin 3` has tangle number `1`. -/
theorem tangleNumber_zero_and_one_witnesses :
    tangleNumber (fun _ : Finset (Fin 3) ↦ (0 : ℝ)) = 0 ∧
      tangleNumber
        (fun X : Finset (Fin 3) ↦ if X = ∅ ∨ X = Finset.univ then (0 : ℝ) else 1) = 1 := by
  constructor
  · exact le_antisymm ((tangleNumber_le_max (fun _ ↦ le_rfl)).trans
      (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)) (tangleNumber_nonneg (fun _ ↦ le_rfl))
  · let κ : Finset (Fin 3) → ℝ := fun X ↦ if X = ∅ ∨ X = Finset.univ then (0 : ℝ) else 1
    have hκ0 : ∀ X, 0 ≤ κ X := fun X ↦ by dsimp only [κ]; split_ifs <;> norm_num
    have hle : tangleNumber κ ≤ 1 := (tangleNumber_le_max hκ0).trans
      (Finset.sup'_le _ _ fun X _ ↦ by dsimp only [κ]; split_ifs <;> norm_num)
    have ht : IsTangle κ 1 {Finset.univ} := by
      refine ⟨by norm_num, fun X hX ↦ ?_, fun X hX ↦ ?_, fun X₁ h₁ X₂ h₂ X₃ h₃ ↦ ?_, fun x hx ↦ ?_⟩
      · rw [Set.mem_singleton_iff.mp hX]; dsimp only [κ]; simp
      · have htriv : X = ∅ ∨ X = Finset.univ := by
          dsimp only [κ] at hX; split_ifs at hX with h
          · exact h
          · norm_num at hX
        rcases htriv with rfl | rfl
        · exact Or.inr (by simp)
        · exact Or.inl rfl
      · rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂, Set.mem_singleton_iff.mp h₃]
        exact ⟨0, by simp⟩
      · exact (by fin_cases x <;> decide : ({x} : Finset (Fin 3)) ≠ Finset.univ)
          (Set.mem_singleton_iff.mp hx)
    exact le_antisymm hle (ht.order_le_tangleNumber hκ0)

end Witnesses

end Connectivity
