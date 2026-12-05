module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations

/-!
# Slater Line Splitting and Binary Incidence Matrices

Slater's $n$-line vertex splitting $G \mapsto H$ on simple graphs (`SimpleGraph V`), neighborhood
and degree identities (guarded `Set.ncard` and `SimpleGraph.degree`), `Fin 7` and infinite-degree
witnesses, and the $\mathrm{GF}(2)$ incidence matrix relation with the binary $es$-splitting matrix.

## Main declarations

- **Splitting graph**: `SimpleGraph.slaterSplitAdj`, `SimpleGraph.slaterSplitGraph`,
  `SimpleGraph.IsSlaterLineSplit`, `SimpleGraph.slaterSplitGraph_neighborSet_none`,
  `IsSlaterLineSplit.neighborSet_u_eq`, `IsSlaterLineSplit.neighborSet_u2_eq`,
  `IsSlaterLineSplit.edgeEquiv`.
- **Degrees & bounds**: `IsSlaterLineSplit.ncard_neighborSet_u`,
  `IsSlaterLineSplit.two_mul_sub_three_le_ncard_neighborSet`,
  `IsSlaterLineSplit.ncard_neighborSet_u1`, `IsSlaterLineSplit.le_ncard_neighborSet_u1`,
  `IsSlaterLineSplit.ncard_neighborSet_u2`, `IsSlaterLineSplit.le_ncard_neighborSet_u2`,
  `IsSlaterLineSplit.degree_u_eq`, `IsSlaterLineSplit.two_mul_sub_three_le_degree`,
  `IsSlaterLineSplit.degree_u1_eq`, `IsSlaterLineSplit.le_degree_u1`,
  `IsSlaterLineSplit.degree_u2_eq`, `IsSlaterLineSplit.le_degree_u2`,
  `IsSlaterLineSplit.card_edgeSet_slaterSplitGraph`.
- **Witnesses**: `SimpleGraph.slaterFigureOneGraph`, `SimpleGraph.slaterFigureOneN1`,
  `SimpleGraph.slaterFigureOneN2`, `SimpleGraph.isSlaterLineSplit_slaterFigureOneGraph`,
  `SimpleGraph.exists_isSlaterLineSplit_nontrivial`,
  `SimpleGraph.not_isSlaterLineSplit_empty_neighbors`.
- **GF(2) matrices**: `SimpleGraph.slaterIndicatorVec`, `SimpleGraph.slaterIncidenceMatrix`,
  `SimpleGraph.slaterSplitMatrix`, `SimpleGraph.slaterSplitMatrix_col_gamma_eq_add`,
  `SimpleGraph.slaterIncidenceMatrix_col_gamma_eq_add`,
  `SimpleGraph.slaterIncidenceMatrix_eq_updateRow_slaterSplitMatrix`,
  `SimpleGraph.slaterIncidenceMatrix_eq_transvection_mul_slaterSplitMatrix`,
  `SimpleGraph.rowEquivalent_slaterSplitMatrix_slaterIncidenceMatrix`,
  `IsSlaterLineSplit.slaterIncidenceMatrix_eq_incMatrix_edgeEquiv`.

## Source correspondence (`SimpleGraph.tex`, `sec:sg_line_splitting`)

- `def:sg_slater_splitting`: `slaterSplitAdj`, `slaterSplitGraph`, `IsSlaterLineSplit`,
  neighborhood characterizations, `edgeEquiv`.
- `prop:sg_slater_degree_bounds`: `ncard_*`/`degree_*` identities, bounds, `+ 2` edge count.
- `def:sg_slater_incidence_matrix`: `slaterIndicatorVec`, `slaterIncidenceMatrix`,
  `slaterSplitMatrix`, `@[simp]` API.
- `thm:sg_slater_incidence_matrix_relation`: column-sum, row-update, transvection,
  `RowEquivalent`, graph-incidence bridge.
- `rem:sg_slater_witnesses`: `slaterFigureOneGraph`, `exists_isSlaterLineSplit_nontrivial`,
  `not_isSlaterLineSplit_empty_neighbors`, `top_nat_isSlaterLineSplit_two_infinite`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Slater $n$-Line Splitting Graph -/

section SlaterSplitGraph
variable {V : Type*}

/-- Adjacency relation for Slater's splitting of `G` at `u` along `u v` (`none` = $u_1$,
`some u` = $u_2$, `some w` (`w ≠ u`) = `w`). -/
def slaterSplitAdj (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V) (x y : Option V) : Prop :=
  x.elim (y.elim False fun w ↦ w = u ∨ w = v ∨ w ∈ N₁) fun w₁ ↦
    y.elim (w₁ = u ∨ w₁ = v ∨ w₁ ∈ N₁) fun w₂ ↦ w₁ ≠ w₂ ∧
      ((w₁ = u ∧ (w₂ = v ∨ w₂ ∈ N₂)) ∨ (w₂ = u ∧ (w₁ = v ∨ w₁ ∈ N₂)) ∨
        (w₁ ≠ u ∧ w₂ ≠ u ∧ G.Adj w₁ w₂))

/-- Unfolded definition of `SimpleGraph.slaterSplitAdj`. -/
lemma slaterSplitAdj_def (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V) (x y : Option V) :
    slaterSplitAdj G u v N₁ N₂ x y ↔
      x.elim (y.elim False fun w ↦ w = u ∨ w = v ∨ w ∈ N₁) fun w₁ ↦
        y.elim (w₁ = u ∨ w₁ = v ∨ w₁ ∈ N₁) fun w₂ ↦ w₁ ≠ w₂ ∧
          ((w₁ = u ∧ (w₂ = v ∨ w₂ ∈ N₂)) ∨ (w₂ = u ∧ (w₁ = v ∨ w₁ ∈ N₂)) ∨
            (w₁ ≠ u ∧ w₂ ≠ u ∧ G.Adj w₁ w₂)) := Iff.rfl

/-- Evaluation of `SimpleGraph.slaterSplitAdj` on `Option V`. -/
@[simp, grind =]
theorem slaterSplitAdj_apply (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V) (x y : Option V) :
    slaterSplitAdj G u v N₁ N₂ x y ↔
      x.elim (y.elim False fun w ↦ w = u ∨ w = v ∨ w ∈ N₁) fun w₁ ↦
        y.elim (w₁ = u ∨ w₁ = v ∨ w₁ ∈ N₁) fun w₂ ↦ w₁ ≠ w₂ ∧
          ((w₁ = u ∧ (w₂ = v ∨ w₂ ∈ N₂)) ∨ (w₂ = u ∧ (w₁ = v ∨ w₁ ∈ N₂)) ∨
            (w₁ ≠ u ∧ w₂ ≠ u ∧ G.Adj w₁ w₂)) := Iff.rfl

/-- `SimpleGraph.slaterSplitAdj` is unconditionally symmetric. -/
theorem slaterSplitAdj_symm (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V) :
    Std.Symm (slaterSplitAdj G u v N₁ N₂) := by
  refine ⟨?_⟩; rintro (_ | w₁) (_ | w₂) h <;> simp only [slaterSplitAdj_apply, Option.elim_none,
    Option.elim_some] at h ⊢
  · exact h
  · exact h
  · exact ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inr (Or.inl h1)) fun h2 ↦
      h2.elim Or.inl fun h3 ↦ Or.inr (Or.inr ⟨h3.2.1, h3.1, G.symm.symm w₁ w₂ h3.2.2⟩)⟩

/-- `SimpleGraph.slaterSplitAdj` is unconditionally irreflexive. -/
theorem slaterSplitAdj_irrefl (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V) :
    Std.Irrefl (slaterSplitAdj G u v N₁ N₂) := ⟨fun x h ↦ by cases x <;> simp at h⟩

/-- Decidability of `SimpleGraph.slaterSplitAdj`. -/
instance instDecidableRelSlaterSplitAdj (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V)
    [DecidableEq V] [DecidableRel G.Adj] [DecidablePred (· ∈ N₁)] [DecidablePred (· ∈ N₂)] :
    DecidableRel (slaterSplitAdj G u v N₁ N₂) := fun x y ↦ match x, y with
  | none, none => isFalse (by simp)
  | none, some w => decidable_of_iff (w = u ∨ w = v ∨ w ∈ N₁) (by simp)
  | some w, none => decidable_of_iff (w = u ∨ w = v ∨ w ∈ N₁) (by simp)
  | some w₁, some w₂ => decidable_of_iff (w₁ ≠ w₂ ∧ ((w₁ = u ∧ (w₂ = v ∨ w₂ ∈ N₂)) ∨
      (w₂ = u ∧ (w₁ = v ∨ w₁ ∈ N₂)) ∨ (w₁ ≠ u ∧ w₂ ≠ u ∧ G.Adj w₁ w₂))) (by simp)

/-- The **Slater line-splitting graph** on `Option V` replacing `u` by adjacent vertices
`none` ($u_1$) and `some u` ($u_2$), with neighbors `insert v N₁` and `insert v N₂`. -/
def slaterSplitGraph (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V) : SimpleGraph (Option V) where
  Adj := slaterSplitAdj G u v N₁ N₂
  symm := slaterSplitAdj_symm G u v N₁ N₂
  loopless := slaterSplitAdj_irrefl G u v N₁ N₂

/-- Unfolded definition of `SimpleGraph.slaterSplitGraph`. -/
lemma slaterSplitGraph_def (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V) :
    slaterSplitGraph G u v N₁ N₂ =
      { Adj := slaterSplitAdj G u v N₁ N₂
        symm := slaterSplitAdj_symm G u v N₁ N₂
        loopless := slaterSplitAdj_irrefl G u v N₁ N₂ } := rfl

/-- Adjacency characterization for `SimpleGraph.slaterSplitGraph`. -/
@[simp, grind =]
theorem slaterSplitGraph_adj (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V) (x y : Option V) :
    (slaterSplitGraph G u v N₁ N₂).Adj x y ↔ slaterSplitAdj G u v N₁ N₂ x y := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.slaterSplitGraph`. -/
instance instDecidableRelSlaterSplitGraphAdj (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V)
    [DecidableEq V] [DecidableRel G.Adj] [DecidablePred (· ∈ N₁)] [DecidablePred (· ∈ N₂)] :
    DecidableRel (slaterSplitGraph G u v N₁ N₂).Adj :=
  inferInstanceAs (DecidableRel (slaterSplitAdj G u v N₁ N₂))

/-- Neighborhood of `none` ($u_1$) in `SimpleGraph.slaterSplitGraph`. -/
theorem slaterSplitGraph_neighborSet_none (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V) :
    (slaterSplitGraph G u v N₁ N₂).neighborSet none =
      insert (some u) (insert (some v) (some '' N₁)) := by
  ext (_ | w) <;> simp [Set.mem_image]

/-- Unconditional neighborhood of `some u` ($u_2$) in `SimpleGraph.slaterSplitGraph`. -/
theorem slaterSplitGraph_neighborSet_some_u (G : SimpleGraph V) (u v : V) (N₁ N₂ : Set V) :
    (slaterSplitGraph G u v N₁ N₂).neighborSet (some u) =
      insert none (some '' (insert v N₂ \ {u})) := by
  ext (_ | w)
  · simp
  · simp only [mem_neighborSet, slaterSplitGraph_adj, slaterSplitAdj_apply, Option.elim_some,
      Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
      Option.some.injEq, false_or]
    refine ⟨?_, fun ⟨w', ⟨hw', hw'u⟩, h⟩ ↦ h ▸ ⟨fun heq ↦ hw'u heq.symm, Or.inl ⟨trivial, hw'⟩⟩⟩
    rintro ⟨huw, h1 | h2 | h3⟩
    · exact ⟨w, ⟨h1.2, fun hwu ↦ huw hwu.symm⟩, rfl⟩
    · exact (huw h2.1.symm).elim
    · exact (h3.1 rfl).elim

end SlaterSplitGraph

/-! ### 2. `IsSlaterLineSplit` Predicate, Helpers, and Degree Bounds -/

section IsSlaterLineSplit
variable {V : Type*}

/-- Valid Slater $n$-line splitting configuration `(u, v, N₁, N₂)` of `G`: `G.Adj u v`,
`N₁` and `N₂` partition `G.neighborSet u \ {v}`, `n ≤ N₁.ncard + 2`, and `n ≤ N₂.ncard + 2`. -/
def IsSlaterLineSplit (G : SimpleGraph V) (n : ℕ) (u v : V) (N₁ N₂ : Set V) : Prop :=
  G.Adj u v ∧ Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = G.neighborSet u \ {v} ∧
    n ≤ N₁.ncard + 2 ∧ n ≤ N₂.ncard + 2

/-- Unfolded definition of `SimpleGraph.IsSlaterLineSplit`. -/
lemma isSlaterLineSplit_def (G : SimpleGraph V) (n : ℕ) (u v : V) (N₁ N₂ : Set V) :
    G.IsSlaterLineSplit n u v N₁ N₂ ↔ G.Adj u v ∧ Disjoint N₁ N₂ ∧
      N₁ ∪ N₂ = G.neighborSet u \ {v} ∧ n ≤ N₁.ncard + 2 ∧ n ≤ N₂.ncard + 2 := Iff.rfl

/-- Componentwise characterization of `SimpleGraph.IsSlaterLineSplit`. -/
@[simp, grind =]
theorem isSlaterLineSplit_iff {G : SimpleGraph V} {n : ℕ} {u v : V} {N₁ N₂ : Set V} :
    G.IsSlaterLineSplit n u v N₁ N₂ ↔ G.Adj u v ∧ Disjoint N₁ N₂ ∧
      N₁ ∪ N₂ = G.neighborSet u \ {v} ∧ n ≤ N₁.ncard + 2 ∧ n ≤ N₂.ncard + 2 := Iff.rfl

namespace IsSlaterLineSplit
variable {G : SimpleGraph V} {n : ℕ} {u v : V} {N₁ N₂ : Set V}

/-- Extracted adjacency `G.Adj u v`. -/
theorem adj (h : G.IsSlaterLineSplit n u v N₁ N₂) : G.Adj u v := h.1

/-- Extracted disjointness `Disjoint N₁ N₂`. -/
theorem disjoint (h : G.IsSlaterLineSplit n u v N₁ N₂) : Disjoint N₁ N₂ := h.2.1

/-- Extracted union partition `N₁ ∪ N₂ = G.neighborSet u \ {v}`. -/
theorem union_eq (h : G.IsSlaterLineSplit n u v N₁ N₂) : N₁ ∪ N₂ = G.neighborSet u \ {v} := h.2.2.1

/-- Left size bound `n ≤ N₁.ncard + 2`. -/
theorem le_ncard_left_add_two (h : G.IsSlaterLineSplit n u v N₁ N₂) : n ≤ N₁.ncard + 2 := h.2.2.2.1

/-- Right size bound `n ≤ N₂.ncard + 2`. -/
theorem le_ncard_right_add_two (h : G.IsSlaterLineSplit n u v N₁ N₂) : n ≤ N₂.ncard + 2 :=
  h.2.2.2.2

/-- Left size bound `n - 2 ≤ N₁.ncard`. -/
theorem sub_two_le_ncard_left (h : G.IsSlaterLineSplit n u v N₁ N₂) : n - 2 ≤ N₁.ncard := by
  have := h.le_ncard_left_add_two; omega

/-- Right size bound `n - 2 ≤ N₂.ncard`. -/
theorem sub_two_le_ncard_right (h : G.IsSlaterLineSplit n u v N₁ N₂) : n - 2 ≤ N₂.ncard := by
  have := h.le_ncard_right_add_two; omega

/-- Distinctness `u ≠ v`. -/
theorem ne (h : G.IsSlaterLineSplit n u v N₁ N₂) : u ≠ v := G.ne_of_adj h.adj

/-- Inclusion `N₁ ⊆ G.neighborSet u \ {v}`. -/
theorem left_subset_neighborSet_diff (h : G.IsSlaterLineSplit n u v N₁ N₂) :
    N₁ ⊆ G.neighborSet u \ {v} := h.union_eq ▸ Set.subset_union_left

/-- Inclusion `N₂ ⊆ G.neighborSet u \ {v}`. -/
theorem right_subset_neighborSet_diff (h : G.IsSlaterLineSplit n u v N₁ N₂) :
    N₂ ⊆ G.neighborSet u \ {v} := h.union_eq ▸ Set.subset_union_right

/-- Non-membership `u ∉ N₁`. -/
theorem notMem_left_u (h : G.IsSlaterLineSplit n u v N₁ N₂) : u ∉ N₁ := fun hu ↦
  G.loopless.irrefl u (h.left_subset_neighborSet_diff hu).1

/-- Non-membership `v ∉ N₁`. -/
theorem notMem_left_v (h : G.IsSlaterLineSplit n u v N₁ N₂) : v ∉ N₁ := fun hv ↦
  (h.left_subset_neighborSet_diff hv).2 rfl

/-- Non-membership `u ∉ N₂`. -/
theorem notMem_right_u (h : G.IsSlaterLineSplit n u v N₁ N₂) : u ∉ N₂ := fun hu ↦
  G.loopless.irrefl u (h.right_subset_neighborSet_diff hu).1

/-- Non-membership `v ∉ N₂`. -/
theorem notMem_right_v (h : G.IsSlaterLineSplit n u v N₁ N₂) : v ∉ N₂ := fun hv ↦
  (h.right_subset_neighborSet_diff hv).2 rfl

/-- When `3 ≤ n`, `N₁` is finite (`1 ≤ N₁.ncard`). -/
theorem finite_left_of_three_le (h : G.IsSlaterLineSplit n u v N₁ N₂) (hn : 3 ≤ n) : N₁.Finite :=
  Set.finite_of_ncard_ne_zero (by have := h.le_ncard_left_add_two; omega)

/-- When `3 ≤ n`, `N₂` is finite (`1 ≤ N₂.ncard`). -/
theorem finite_right_of_three_le (h : G.IsSlaterLineSplit n u v N₁ N₂) (hn : 3 ≤ n) : N₂.Finite :=
  Set.finite_of_ncard_ne_zero (by have := h.le_ncard_right_add_two; omega)

/-- When `3 ≤ n`, `G.neighborSet u` is finite. -/
theorem finite_neighborSet_of_three_le (h : G.IsSlaterLineSplit n u v N₁ N₂) (hn : 3 ≤ n) :
    (G.neighborSet u).Finite := by
  have hunion : (G.neighborSet u \ {v}).Finite := by
    rw [← h.union_eq]; exact (h.finite_left_of_three_le hn).union (h.finite_right_of_three_le hn)
  exact (hunion.insert v).subset fun x hx ↦ by by_cases hxv : x = v <;> simp [hxv, hx]

/-- Decomposition of `G.neighborSet u` into `insert v (N₁ ∪ N₂)`. -/
theorem neighborSet_u_eq (h : G.IsSlaterLineSplit n u v N₁ N₂) :
    G.neighborSet u = insert v (N₁ ∪ N₂) := by
  rw [h.union_eq]; ext x; by_cases hxv : x = v <;> simp [hxv, h.adj]

/-- Neighborhood characterization of `some u` ($u_2$) under `IsSlaterLineSplit`. -/
theorem neighborSet_u2_eq (h : G.IsSlaterLineSplit n u v N₁ N₂) :
    (slaterSplitGraph G u v N₁ N₂).neighborSet (some u) =
      insert none (insert (some v) (some '' N₂)) := by
  rw [slaterSplitGraph_neighborSet_some_u]; congr 1
  rw [Set.sdiff_singleton_eq_self (by simp [h.ne, h.notMem_right_u]), Set.image_insert_eq]

/-- Locally finite cardinality identity `(G.neighborSet u).ncard = 1 + N₁.ncard + N₂.ncard`. -/
theorem ncard_neighborSet_u (h : G.IsSlaterLineSplit n u v N₁ N₂)
    (hfin : (G.neighborSet u).Finite) :
    (G.neighborSet u).ncard = 1 + N₁.ncard + N₂.ncard := by
  have hN₁ := hfin.subset (h.left_subset_neighborSet_diff.trans Set.sdiff_subset)
  have hN₂ := hfin.subset (h.right_subset_neighborSet_diff.trans Set.sdiff_subset)
  have hv_notMem : v ∉ N₁ ∪ N₂ := fun hv ↦ hv.elim h.notMem_left_v h.notMem_right_v
  rw [h.neighborSet_u_eq, Set.ncard_insert_of_notMem hv_notMem (hN₁.union hN₂),
    Set.ncard_union_eq h.disjoint hN₁ hN₂]; omega

/-- Slater degree lower bound `2 * n - 3 ≤ (G.neighborSet u).ncard` under local finiteness. -/
theorem two_mul_sub_three_le_ncard_neighborSet (h : G.IsSlaterLineSplit n u v N₁ N₂)
    (hfin : (G.neighborSet u).Finite) : 2 * n - 3 ≤ (G.neighborSet u).ncard := by
  rw [h.ncard_neighborSet_u hfin]
  have h1 := h.le_ncard_left_add_two; have h2 := h.le_ncard_right_add_two; omega

/-- Locally finite cardinality identity for `none` ($u_1$) in `slaterSplitGraph`. -/
theorem ncard_neighborSet_u1 (h : G.IsSlaterLineSplit n u v N₁ N₂) (hN₁ : N₁.Finite) :
    ((slaterSplitGraph G u v N₁ N₂).neighborSet none).ncard = N₁.ncard + 2 := by
  rw [slaterSplitGraph_neighborSet_none,
    Set.ncard_insert_of_notMem (by simp [h.ne, h.notMem_left_u]) ((hN₁.image some).insert _),
    Set.ncard_insert_of_notMem (by simp [h.notMem_left_v]) (hN₁.image some),
    Set.ncard_image_of_injective _ (Option.some_injective V)]

/-- Slater lower bound `n ≤ ((slaterSplitGraph ...).neighborSet none).ncard` for $u_1$. -/
theorem le_ncard_neighborSet_u1 (h : G.IsSlaterLineSplit n u v N₁ N₂) (hN₁ : N₁.Finite) :
    n ≤ ((slaterSplitGraph G u v N₁ N₂).neighborSet none).ncard := by
  rw [h.ncard_neighborSet_u1 hN₁]; exact h.le_ncard_left_add_two

/-- Locally finite cardinality identity for `some u` ($u_2$) in `slaterSplitGraph`. -/
theorem ncard_neighborSet_u2 (h : G.IsSlaterLineSplit n u v N₁ N₂) (hN₂ : N₂.Finite) :
    ((slaterSplitGraph G u v N₁ N₂).neighborSet (some u)).ncard = N₂.ncard + 2 := by
  rw [h.neighborSet_u2_eq,
    Set.ncard_insert_of_notMem (by simp) ((hN₂.image some).insert _),
    Set.ncard_insert_of_notMem (by simp [h.notMem_right_v]) (hN₂.image some),
    Set.ncard_image_of_injective _ (Option.some_injective V)]

/-- Slater lower bound `n ≤ ((slaterSplitGraph ...).neighborSet (some u)).ncard` for $u_2$. -/
theorem le_ncard_neighborSet_u2 (h : G.IsSlaterLineSplit n u v N₁ N₂) (hN₂ : N₂.Finite) :
    n ≤ ((slaterSplitGraph G u v N₁ N₂).neighborSet (some u)).ncard := by
  rw [h.ncard_neighborSet_u2 hN₂]; exact h.le_ncard_right_add_two

/-- Degree identity `G.degree u = 1 + N₁.ncard + N₂.ncard`. -/
theorem degree_u_eq (h : G.IsSlaterLineSplit n u v N₁ N₂) [Fintype (G.neighborSet u)] :
    G.degree u = 1 + N₁.ncard + N₂.ncard := by
  rw [← SimpleGraph.ncard_neighborSet]; exact h.ncard_neighborSet_u (Set.toFinite _)

/-- Slater degree lower bound `2 * n - 3 ≤ G.degree u`. -/
theorem two_mul_sub_three_le_degree (h : G.IsSlaterLineSplit n u v N₁ N₂)
    [Fintype (G.neighborSet u)] : 2 * n - 3 ≤ G.degree u := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact h.two_mul_sub_three_le_ncard_neighborSet (Set.toFinite _)

/-- Degree identity for $u_1$ (`none`) in `slaterSplitGraph`. -/
theorem degree_u1_eq (h : G.IsSlaterLineSplit n u v N₁ N₂)
    [Fintype ((slaterSplitGraph G u v N₁ N₂).neighborSet none)] :
    (slaterSplitGraph G u v N₁ N₂).degree none = N₁.ncard + 2 := by
  have hfin : (insert (some u) (insert (some v) (some '' N₁))).Finite := by
    rw [← slaterSplitGraph_neighborSet_none G u v N₁ N₂]; exact Set.toFinite _
  rw [← SimpleGraph.ncard_neighborSet]; exact h.ncard_neighborSet_u1
    ((Set.finite_image_iff (Option.some_injective V).injOn).mp
      (hfin.subset ((Set.subset_insert _ _).trans (Set.subset_insert _ _))))

/-- Slater degree lower bound `n ≤ (slaterSplitGraph G u v N₁ N₂).degree none` for $u_1$. -/
theorem le_degree_u1 (h : G.IsSlaterLineSplit n u v N₁ N₂)
    [Fintype ((slaterSplitGraph G u v N₁ N₂).neighborSet none)] :
    n ≤ (slaterSplitGraph G u v N₁ N₂).degree none := by
  rw [h.degree_u1_eq]; exact h.le_ncard_left_add_two

/-- Degree identity for $u_2$ (`some u`) in `slaterSplitGraph`. -/
theorem degree_u2_eq (h : G.IsSlaterLineSplit n u v N₁ N₂)
    [Fintype ((slaterSplitGraph G u v N₁ N₂).neighborSet (some u))] :
    (slaterSplitGraph G u v N₁ N₂).degree (some u) = N₂.ncard + 2 := by
  have hfin : (insert (none : Option V) (insert (some v) (some '' N₂))).Finite := by
    rw [← h.neighborSet_u2_eq]; exact Set.toFinite _
  rw [← SimpleGraph.ncard_neighborSet]; exact h.ncard_neighborSet_u2
    ((Set.finite_image_iff (Option.some_injective V).injOn).mp
      (hfin.subset ((Set.subset_insert _ _).trans (Set.subset_insert _ _))))

/-- Slater degree lower bound `n ≤ (slaterSplitGraph G u v N₁ N₂).degree (some u)` for $u_2$. -/
theorem le_degree_u2 (h : G.IsSlaterLineSplit n u v N₁ N₂)
    [Fintype ((slaterSplitGraph G u v N₁ N₂).neighborSet (some u))] :
    n ≤ (slaterSplitGraph G u v N₁ N₂).degree (some u) := by
  rw [h.degree_u2_eq]; exact h.le_ncard_right_add_two

/-- Explicit edge bijection `G.edgeSet ⊕ Fin 2 ≃ (slaterSplitGraph G u v N₁ N₂).edgeSet`
sending `Sum.inr 0` to $a = \{u_1, u_2\}$ and `Sum.inr 1` to $\gamma = \{u_2, v\}$. -/
noncomputable def edgeEquiv (h : G.IsSlaterLineSplit n u v N₁ N₂) :
    G.edgeSet ⊕ Fin 2 ≃ (slaterSplitGraph G u v N₁ N₂).edgeSet where
  toFun c :=
    ⟨by
      classical
      exact match c with
      | Sum.inl f => if ∃ x ∈ insert v N₁, (f : Sym2 V) = s(u, x) then
          Sym2.map (fun w ↦ if w = u then none else some w) f else Sym2.map some f
      | Sum.inr 0 => s(none, some u)
      | Sum.inr 1 => s(some u, some v), by
      classical
      rcases c with ⟨f, hf⟩ | k
      · induction f using Sym2.ind with | _ a b =>
        rw [mem_edgeSet] at hf; dsimp only; split_ifs with hX
        · rcases hX with ⟨x, hx, heq⟩
          have hxu : x ≠ u := by rintro rfl; exact hx.elim h.ne h.notMem_left_u
          rw [heq, Sym2.map_mk]; simp only [↓reduceIte, hxu, mem_edgeSet, slaterSplitGraph_adj,
            slaterSplitAdj_apply, Option.elim_none, Option.elim_some]
          rcases hx with rfl | hx' <;> simp [*]
        · rw [Sym2.map_mk, mem_edgeSet, slaterSplitGraph_adj, slaterSplitAdj_apply,
            Option.elim_some]
          refine ⟨G.ne_of_adj hf, ?_⟩
          by_cases hau : a = u
          · subst hau
            have hb : b ∈ N₁ ∪ N₂ := h.union_eq ▸ ⟨hf, fun hbv ↦
              hX ⟨v, Set.mem_insert v N₁, by simp [Set.mem_singleton_iff.mp hbv]⟩⟩
            exact Or.inl ⟨rfl, Or.inr (hb.elim
              (fun h1 ↦ (hX ⟨b, Set.mem_insert_of_mem v h1, rfl⟩).elim) id)⟩
          · by_cases hbu : b = u
            · subst hbu
              have ha : a ∈ N₁ ∪ N₂ := h.union_eq ▸ ⟨G.symm.symm _ _ hf, fun hav ↦
                hX ⟨v, Set.mem_insert v N₁, by rw [Set.mem_singleton_iff.mp hav, Sym2.eq_swap]⟩⟩
              exact Or.inr (Or.inl ⟨rfl, Or.inr (ha.elim
                (fun h1 ↦ (hX ⟨a, Set.mem_insert_of_mem v h1, Sym2.eq_swap⟩).elim) id)⟩)
            · exact Or.inr (Or.inr ⟨hau, hbu, hf⟩)
      · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk with rfl | rfl <;> simp [h.ne]⟩
  invFun f := by
    classical
    exact if h1 : (f : Sym2 (Option V)) = s(none, some u) then Sum.inr 0
    else if h2 : (f : Sym2 (Option V)) = s(some u, some v) then Sum.inr 1
    else Sum.inl ⟨Sym2.map (Option.elim · u id) f, by
      obtain ⟨f, hf⟩ := f; induction f using Sym2.ind with | _ x y =>
      rw [mem_edgeSet, slaterSplitGraph_adj] at hf
      rcases x with _ | a <;> rcases y with _ | b
      · simp at hf
      · simp only [slaterSplitAdj_apply, Option.elim_none, Option.elim_some] at hf
        exact hf.elim (fun h' ↦ (h1 (by simp [h'])).elim) fun hb ↦
          hb.elim (· ▸ h.adj) fun hm ↦ (h.left_subset_neighborSet_diff hm).1
      · simp only [slaterSplitAdj_apply, Option.elim_some, Option.elim_none] at hf
        exact hf.elim (fun h' ↦ (h1 (by simp [h'])).elim) fun ha ↦
          G.symm.symm _ _ (ha.elim (· ▸ h.adj) fun hm ↦ (h.left_subset_neighborSet_diff hm).1)
      · simp only [slaterSplitAdj_apply, Option.elim_some] at hf
        rcases hf.2 with ⟨rfl, rfl | hb⟩ | ⟨rfl, rfl | ha⟩ | ⟨_, _, hab⟩
        · exact (h2 rfl).elim
        · exact (h.right_subset_neighborSet_diff hb).1
        · exact (h2 Sym2.eq_swap).elim
        · exact G.symm.symm _ _ (h.right_subset_neighborSet_diff ha).1
        · exact hab⟩
  left_inv c := by
    classical
    rcases c with ⟨f, hf⟩ | k
    · induction f using Sym2.ind with | _ a b =>
      dsimp only
      by_cases hX : ∃ x ∈ insert v N₁, s(a, b) = s(u, x)
      · rcases hX with ⟨x, hx, heq⟩
        have hX : ∃ z ∈ insert v N₁, s(a, b) = s(u, z) := ⟨x, hx, heq⟩
        have hxu : x ≠ u := by rintro rfl; exact hx.elim h.ne h.notMem_left_u
        have h12 :
            (Sym2.map (fun w ↦ if w = u then none else some w) s(a, b)) ≠ s(none, some u) ∧
              (Sym2.map (fun w ↦ if w = u then none else some w) s(a, b)) ≠
                s(some u, some v) := by
          rw [heq, Sym2.map_mk]; constructor <;> simp [hxu]
        have h1' : ¬ (if ∃ z ∈ insert v N₁, s(a, b) = s(u, z) then
            Sym2.map (fun w ↦ if w = u then none else some w) s(a, b) else
            Sym2.map some s(a, b)) = s(none, some u) := by
          simp only [eq_true hX, ↓reduceIte]; exact h12.1
        have h2' : ¬ (if ∃ z ∈ insert v N₁, s(a, b) = s(u, z) then
            Sym2.map (fun w ↦ if w = u then none else some w) s(a, b) else
            Sym2.map some s(a, b)) = s(some u, some v) := by
          simp only [eq_true hX, ↓reduceIte]; exact h12.2
        simp only [eq_false h1', eq_false h2', ↓reduceDIte]
        congr 1; apply Subtype.ext; dsimp only
        simp only [eq_true hX, ↓reduceIte, Sym2.map_map]
        have hcomp : (fun x : Option V ↦ x.elim u id) ∘
            (fun w ↦ if w = u then none else some w) = id := by
          funext w; by_cases hw : w = u <;> simp [hw]
        rw [hcomp, Sym2.map_id]; rfl
      · have h12 : Sym2.map some s(a, b) ≠ s(none, some u) ∧
            Sym2.map some s(a, b) ≠ s(some u, some v) := by
          rw [Sym2.map_mk]; refine ⟨by simp, ?_⟩
          simp only [ne_eq, Sym2.eq_iff, Option.some.injEq]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hX ⟨_, Set.mem_insert _ N₁, rfl⟩
          · exact hX ⟨_, Set.mem_insert _ N₁, Sym2.eq_swap⟩
        have h1' : ¬ (if ∃ z ∈ insert v N₁, s(a, b) = s(u, z) then
            Sym2.map (fun w ↦ if w = u then none else some w) s(a, b) else
            Sym2.map some s(a, b)) = s(none, some u) := by
          simp only [eq_false hX, ↓reduceIte]; exact h12.1
        have h2' : ¬ (if ∃ z ∈ insert v N₁, s(a, b) = s(u, z) then
            Sym2.map (fun w ↦ if w = u then none else some w) s(a, b) else
            Sym2.map some s(a, b)) = s(some u, some v) := by
          simp only [eq_false hX, ↓reduceIte]; exact h12.2
        simp only [eq_false h1', eq_false h2', ↓reduceDIte]
        congr 1; apply Subtype.ext; dsimp only
        simp only [eq_false hX, ↓reduceIte, Sym2.map_map]; rfl
    · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl <;> simp
  right_inv f := by
    classical
    obtain ⟨f, hf⟩ := f; dsimp only
    by_cases h1 : f = s(none, some u)
    · simp only [eq_true h1, ↓reduceDIte]; exact Subtype.ext h1.symm
    · by_cases h2 : f = s(some u, some v)
      · simp only [eq_false h1, eq_true h2, ↓reduceDIte]; exact Subtype.ext h2.symm
      · simp only [eq_false h1, eq_false h2, ↓reduceDIte]; apply Subtype.ext; dsimp only
        induction f using Sym2.ind with | _ x y =>
        rw [mem_edgeSet, slaterSplitGraph_adj] at hf
        rcases x with _ | a <;> rcases y with _ | b
        · simp at hf
        · simp only [slaterSplitAdj_apply, Option.elim_none, Option.elim_some] at hf
          have hbu : b ≠ u := fun hbu ↦ h1 (by simp [hbu])
          have hX : ∃ z ∈ insert v N₁,
              (Sym2.map (Option.elim · u id) s(none, some b) : Sym2 V) = s(u, z) :=
            hf.elim (fun h' ↦ (hbu h').elim) fun hb ↦ ⟨b, hb, by simp⟩
          simp only [eq_true hX, ↓reduceIte, Sym2.map_map]; simp [hbu]
        · simp only [slaterSplitAdj_apply, Option.elim_some, Option.elim_none] at hf
          have hau : a ≠ u := fun hau ↦ h1 (by simp [hau])
          have hX : ∃ z ∈ insert v N₁,
              (Sym2.map (Option.elim · u id) s(some a, none) : Sym2 V) = s(u, z) :=
            hf.elim (fun h' ↦ (hau h').elim) fun ha ↦ ⟨a, ha, by simp [Sym2.eq_swap]⟩
          simp only [eq_true hX, ↓reduceIte, Sym2.map_map]; simp [hau]
        · simp only [slaterSplitAdj_apply, Option.elim_some] at hf
          have hnotX : ¬ ∃ z ∈ insert v N₁,
              (Sym2.map (Option.elim · u id) s(some a, some b) : Sym2 V) = s(u, z) := by
            rintro ⟨z, hz, heq⟩; rw [Sym2.map_mk] at heq
            simp only [Option.elim_some, id_eq, Sym2.eq_iff] at heq
            have hdisj : z ∉ N₂ := fun hz2 ↦ hz.elim (fun hzv ↦ h.notMem_right_v (hzv ▸ hz2))
              fun hz1 ↦ Set.disjoint_left.mp h.disjoint hz1 hz2
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hf.2 with ⟨_, rfl | hz2⟩ | ⟨hzu, _⟩ | ⟨hau, _⟩ <;>
                first | exact h2 rfl | exact hdisj hz2 | exact hf.1 hzu.symm | exact hau rfl
            · rcases hf.2 with ⟨hzu, _⟩ | ⟨_, rfl | hz2⟩ | ⟨_, hbu, _⟩ <;>
                first | exact hf.1 hzu | exact h2 Sym2.eq_swap | exact hdisj hz2 | exact hbu rfl
          simp only [eq_false hnotX, ↓reduceIte, Sym2.map_map]; rfl

/-- Image under `edgeEquiv` of an edge incident to `u` redirected to `u₁` (`none`). -/
theorem edgeEquiv_apply_inl_of_mem (h : G.IsSlaterLineSplit n u v N₁ N₂) {f : G.edgeSet}
    {x : V} (hx : x ∈ insert v N₁) (hf : (f : Sym2 V) = s(u, x)) :
    (h.edgeEquiv (Sum.inl f) : Sym2 (Option V)) = s(none, some x) := by
  classical
  dsimp only [edgeEquiv, Equiv.coe_fn_mk]
  have hxu : x ≠ u := by rintro rfl; exact hx.elim h.ne h.notMem_left_u
  have hX : ∃ z ∈ insert v N₁, (f : Sym2 V) = s(u, z) := ⟨x, hx, hf⟩
  simp only [eq_true hX, ↓reduceIte]; rw [hf, Sym2.map_mk]; simp [hxu]

/-- Image under `edgeEquiv` of an edge of `G` not redirected to `u₁` (`none`). -/
theorem edgeEquiv_apply_inl_of_notMem (h : G.IsSlaterLineSplit n u v N₁ N₂) {f : G.edgeSet}
    (hf : ¬ ∃ x ∈ insert v N₁, (f : Sym2 V) = s(u, x)) :
    (h.edgeEquiv (Sum.inl f) : Sym2 (Option V)) = Sym2.map some f := by
  dsimp only [edgeEquiv, Equiv.coe_fn_mk]; simp only [eq_false hf, ↓reduceIte]

/-- Image under `edgeEquiv` of the new splitting edge `a = s(none, some u)`. -/
@[simp]
theorem edgeEquiv_apply_inr_zero (h : G.IsSlaterLineSplit n u v N₁ N₂) :
    (h.edgeEquiv (Sum.inr 0) : Sym2 (Option V)) = s(none, some u) := rfl

/-- Image under `edgeEquiv` of the new edge `γ = s(some u, some v)`. -/
@[simp]
theorem edgeEquiv_apply_inr_one (h : G.IsSlaterLineSplit n u v N₁ N₂) :
    (h.edgeEquiv (Sum.inr 1) : Sym2 (Option V)) = s(some u, some v) := rfl

/-- Under `IsSlaterLineSplit`, `slaterSplitGraph` has two more edges than `G`. -/
theorem card_edgeSet_slaterSplitGraph (h : G.IsSlaterLineSplit n u v N₁ N₂)
    [Fintype G.edgeSet] [Fintype (slaterSplitGraph G u v N₁ N₂).edgeSet] :
    Fintype.card (slaterSplitGraph G u v N₁ N₂).edgeSet = Fintype.card G.edgeSet + 2 := by
  rw [← Fintype.card_congr h.edgeEquiv, Fintype.card_sum, Fintype.card_fin]

/-- Finset-cardinality form of `card_edgeSet_slaterSplitGraph`. -/
theorem card_edgeFinset_slaterSplitGraph (h : G.IsSlaterLineSplit n u v N₁ N₂)
    [Fintype G.edgeSet] [Fintype (slaterSplitGraph G u v N₁ N₂).edgeSet] :
    (slaterSplitGraph G u v N₁ N₂).edgeFinset.card = G.edgeFinset.card + 2 := by
  rw [edgeFinset_card, edgeFinset_card]; exact h.card_edgeSet_slaterSplitGraph

end IsSlaterLineSplit
end IsSlaterLineSplit

/-! ### 3. Concrete Figure 1, Non-Vacuity, and Sharpness Witnesses -/

section Witnesses

/-- Concrete `7`-vertex graph illustrating Slater's $3$-line splitting (`0 = u`, `1 = v`,
`N₁ = {2, 3}`, `N₂ = {4, 5}`, and `6` outside `N(u)`). -/
def slaterFigureOneGraph : SimpleGraph (Fin 7) :=
  let rel : Fin 7 → Fin 7 → Bool := fun a b ↦
    (a == 0 && (b == 1 || b == 2 || b == 3 || b == 4 || b == 5)) ||
    (a == 1 && b == 6) || (a == 2 && b == 3) || (a == 4 && b == 5) ||
    (a == 3 && b == 6) || (a == 5 && b == 6)
  SimpleGraph.fromRel fun a b ↦ rel a b = true

private instance : DecidableRel slaterFigureOneGraph.Adj := by
  dsimp [slaterFigureOneGraph]; infer_instance

/-- Left split neighbor set `{2, 3}` for `SimpleGraph.slaterFigureOneGraph`. -/
def slaterFigureOneN1 : Set (Fin 7) := (({2, 3} : Finset (Fin 7)) : Set (Fin 7))

/-- Right split neighbor set `{4, 5}` for `SimpleGraph.slaterFigureOneGraph`. -/
def slaterFigureOneN2 : Set (Fin 7) := (({4, 5} : Finset (Fin 7)) : Set (Fin 7))

/-- Positive finite witness: `(0, 1, {2, 3}, {4, 5})` is a Slater $3$-line splitting of
`SimpleGraph.slaterFigureOneGraph`. -/
theorem isSlaterLineSplit_slaterFigureOneGraph :
    slaterFigureOneGraph.IsSlaterLineSplit 3 0 1 slaterFigureOneN1 slaterFigureOneN2 := by
  rw [isSlaterLineSplit_iff]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rw [slaterFigureOneN1, slaterFigureOneN2, Finset.disjoint_coe]; decide
  · rw [slaterFigureOneN1, slaterFigureOneN2, ← Finset.coe_union, ← coe_neighborFinset,
      ← Finset.coe_erase, Finset.coe_inj]; decide
  · rw [slaterFigureOneN1, Set.ncard_coe_finset]; decide
  · rw [slaterFigureOneN2, Set.ncard_coe_finset]; decide

/-- Positive `[Nontrivial]` witness for `SimpleGraph.IsSlaterLineSplit` on `Fin 7`. -/
theorem exists_isSlaterLineSplit_nontrivial :
    ∃ (G : SimpleGraph (Fin 7)) (u v : Fin 7) (N₁ N₂ : Set (Fin 7)),
      Nontrivial (Fin 7) ∧ G.IsSlaterLineSplit 3 u v N₁ N₂ :=
  ⟨slaterFigureOneGraph, 0, 1, slaterFigureOneN1, slaterFigureOneN2, inferInstance,
    isSlaterLineSplit_slaterFigureOneGraph⟩

/-- When `3 ≤ n`, `N₁ = ∅` can never satisfy `IsSlaterLineSplit`. -/
theorem not_isSlaterLineSplit_of_three_le_empty_left {V : Type*} (G : SimpleGraph V)
    {n : ℕ} (hn : 3 ≤ n) (u v : V) (N₂ : Set V) : ¬ G.IsSlaterLineSplit n u v ∅ N₂ := by
  intro h; have hle := h.le_ncard_left_add_two; simp only [Set.ncard_empty, zero_add] at hle; omega

/-- When `3 ≤ n`, `N₂ = ∅` can never satisfy `IsSlaterLineSplit`. -/
theorem not_isSlaterLineSplit_of_three_le_empty_right {V : Type*} (G : SimpleGraph V)
    {n : ℕ} (hn : 3 ≤ n) (u v : V) (N₁ : Set V) : ¬ G.IsSlaterLineSplit n u v N₁ ∅ := by
  intro h; have hle := h.le_ncard_right_add_two; simp only [Set.ncard_empty, zero_add] at hle; omega

/-- Negative `[Nontrivial]` witness on `Fin 7`: setting `N₁ = ∅` violates `3 ≤ N₁.ncard + 2`. -/
theorem not_isSlaterLineSplit_empty_neighbors :
    Nontrivial (Fin 7) ∧ ¬ slaterFigureOneGraph.IsSlaterLineSplit 3 0 1 ∅
        (slaterFigureOneN1 ∪ slaterFigureOneN2) :=
  ⟨inferInstance, not_isSlaterLineSplit_of_three_le_empty_left _ (by decide) _ _ _⟩

/-- Infinite-neighborhood sharpness witness showing why finiteness hypotheses are required for
`ncard` bounds: at `n = 2` on `⊤ : SimpleGraph ℕ`, `IsSlaterLineSplit` holds while `ncard = 0`. -/
theorem top_nat_isSlaterLineSplit_two_infinite :
    let N₁ : Set ℕ := {w | 2 ≤ w ∧ Even w}
    let N₂ : Set ℕ := {w | 2 ≤ w ∧ Odd w}
    (⊤ : SimpleGraph ℕ).IsSlaterLineSplit 2 0 1 N₁ N₂ ∧
      ((⊤ : SimpleGraph ℕ).neighborSet 0).ncard < 2 * 2 - 3 ∧
      ((slaterSplitGraph (⊤ : SimpleGraph ℕ) 0 1 N₁ N₂).neighborSet none).ncard < 2 := by
  intro N₁ N₂
  have hinfN₁ : N₁.Infinite := Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ 2 * (k + 1)) (fun a b h ↦ by dsimp only at h; omega)
    fun k ↦ ⟨by omega, ⟨k + 1, by ring⟩⟩
  have hinfU : ((⊤ : SimpleGraph ℕ).neighborSet 0).Infinite := Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ k + 1) (fun a b h ↦ by dsimp only at h; omega) fun k ↦ by simp
  have hinfU1 : ((slaterSplitGraph (⊤ : SimpleGraph ℕ) 0 1 N₁ N₂).neighborSet none).Infinite := by
    rw [slaterSplitGraph_neighborSet_none]
    exact ((hinfN₁.image (Option.some_injective ℕ).injOn).mono (Set.subset_insert _ _)).mono
      (Set.subset_insert _ _)
  refine ⟨⟨by decide, ?_, ?_, by omega, by omega⟩, by rw [hinfU.ncard]; decide,
    by rw [hinfU1.ncard]; decide⟩
  · rw [Set.disjoint_left]; rintro x ⟨_, hxE⟩ ⟨_, hxO⟩; exact (Nat.not_even_iff_odd.mpr hxO) hxE
  · ext w; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, mem_neighborSet, top_adj,
      Set.mem_singleton_iff, N₁, N₂]
    refine ⟨fun h ↦ h.elim (fun _ ↦ ⟨by omega, by omega⟩) fun _ ↦ ⟨by omega, by omega⟩,
      fun ⟨_, hw1⟩ ↦ (Nat.even_or_odd w).elim (fun hE ↦ Or.inl ⟨by omega, hE⟩)
        fun hO ↦ Or.inr ⟨by omega, hO⟩⟩

end Witnesses

/-! ### 4. Binary $\mathrm{GF}(2)$ Vertex-Edge Incidence Matrix Relation -/

section IncidenceMatrix
variable {V E : Type*}

/-- Characteristic vector `E → ZMod 2` of a subset `X : Set E`. -/
def slaterIndicatorVec (X : Set E) [DecidablePred (· ∈ X)] : E → ZMod 2 :=
  fun j ↦ if j ∈ X then 1 else 0

/-- Unfolded definition of `SimpleGraph.slaterIndicatorVec`. -/
lemma slaterIndicatorVec_def (X : Set E) [DecidablePred (· ∈ X)] :
    slaterIndicatorVec X = fun j ↦ if j ∈ X then 1 else 0 := rfl

/-- Entrywise evaluation of `SimpleGraph.slaterIndicatorVec`. -/
@[simp, grind =] theorem slaterIndicatorVec_apply (X : Set E) [DecidablePred (· ∈ X)] (j : E) :
    slaterIndicatorVec X j = if j ∈ X then 1 else 0 := rfl

/-- Evaluation of `slaterIndicatorVec` on `j ∈ X`. -/
theorem slaterIndicatorVec_of_mem {X : Set E} [DecidablePred (· ∈ X)] {j : E} (hj : j ∈ X) :
    slaterIndicatorVec X j = 1 := by simp [hj]

/-- Evaluation of `slaterIndicatorVec` on `j ∉ X`. -/
theorem slaterIndicatorVec_of_notMem {X : Set E} [DecidablePred (· ∈ X)] {j : E} (hj : j ∉ X) :
    slaterIndicatorVec X j = 0 := by simp [hj]

/-- Binary incidence matrix $A'$ of the Slater line-split graph $H$ over $\mathrm{GF}(2)$. -/
def slaterIncidenceMatrix (A : Matrix V E (ZMod 2)) (u v : V) (X : Set E)
    [DecidableEq V] [DecidablePred (· ∈ X)] : Matrix (Option V) (E ⊕ Fin 2) (ZMod 2) :=
  Matrix.of fun r c ↦ r.elim (c.elim (slaterIndicatorVec X) fun k ↦ if k = 0 then 1 else 0)
    fun w ↦ c.elim (fun j ↦ if w = u then A u j + slaterIndicatorVec X j else A w j)
      fun k ↦ if k = 0 then (if w = u then 1 else 0) else (if w = u ∨ w = v then 1 else 0)

/-- Unfolded definition of `SimpleGraph.slaterIncidenceMatrix`. -/
lemma slaterIncidenceMatrix_def (A : Matrix V E (ZMod 2)) (u v : V) (X : Set E) [DecidableEq V]
    [DecidablePred (· ∈ X)] : slaterIncidenceMatrix A u v X = Matrix.of fun r c ↦
      r.elim (c.elim (slaterIndicatorVec X) fun k ↦ if k = 0 then 1 else 0) fun w ↦ c.elim
        (fun j ↦ if w = u then A u j + slaterIndicatorVec X j else A w j)
        fun k ↦ if k = 0 then (if w = u then 1 else 0) else (if w = u ∨ w = v then 1 else 0) := rfl

/-- Entrywise evaluation of `SimpleGraph.slaterIncidenceMatrix`. -/
theorem slaterIncidenceMatrix_apply (A : Matrix V E (ZMod 2)) (u v : V) (X : Set E)
    [DecidableEq V] [DecidablePred (· ∈ X)] (r : Option V) (c : E ⊕ Fin 2) :
    slaterIncidenceMatrix A u v X r c =
      r.elim (c.elim (slaterIndicatorVec X) fun k ↦ if k = 0 then 1 else 0) fun w ↦ c.elim
        (fun j ↦ if w = u then A u j + slaterIndicatorVec X j else A w j)
        fun k ↦ if k = 0 then (if w = u then 1 else 0) else (if w = u ∨ w = v then 1 else 0) := rfl

section SlaterIncidenceMatrixSimp
variable (A : Matrix V E (ZMod 2)) (u v : V) (X : Set E) [DecidableEq V] [DecidablePred (· ∈ X)]
/-- Top-row entry of `slaterIncidenceMatrix` on an original edge. -/
@[simp, grind =] theorem slaterIncidenceMatrix_none_inl (j : E) :
    slaterIncidenceMatrix A u v X none (Sum.inl j) = slaterIndicatorVec X j := rfl

/-- Top-row entry of `slaterIncidenceMatrix` on column `a`. -/
@[simp, grind =] theorem slaterIncidenceMatrix_none_inr_zero :
    slaterIncidenceMatrix A u v X none (Sum.inr 0) = 1 := rfl

/-- Top-row entry of `slaterIncidenceMatrix` on column `γ`. -/
@[simp, grind =] theorem slaterIncidenceMatrix_none_inr_one :
    slaterIncidenceMatrix A u v X none (Sum.inr 1) = 0 := by simp [slaterIncidenceMatrix_apply]

/-- Row-`some u` entry of `slaterIncidenceMatrix` on an original edge. -/
@[simp, grind =] theorem slaterIncidenceMatrix_some_u_inl (j : E) :
    slaterIncidenceMatrix A u v X (some u) (Sum.inl j) = A u j + slaterIndicatorVec X j := by
  simp [slaterIncidenceMatrix_apply]

/-- Row-`some w` (`w ≠ u`) entry of `slaterIncidenceMatrix` on an original edge. -/
@[simp, grind =] theorem slaterIncidenceMatrix_some_inl_of_ne {w : V} (hwu : w ≠ u) (j : E) :
    slaterIncidenceMatrix A u v X (some w) (Sum.inl j) = A w j := by
  simp [slaterIncidenceMatrix_apply, hwu]

/-- Row-`some u` entry of `slaterIncidenceMatrix` on column `a`. -/
@[simp, grind =] theorem slaterIncidenceMatrix_some_u_inr_zero :
    slaterIncidenceMatrix A u v X (some u) (Sum.inr 0) = 1 := by simp [slaterIncidenceMatrix_apply]

/-- Row-`some w` (`w ≠ u`) entry of `slaterIncidenceMatrix` on column `a`. -/
@[simp, grind =] theorem slaterIncidenceMatrix_some_inr_zero_of_ne {w : V} (hwu : w ≠ u) :
    slaterIncidenceMatrix A u v X (some w) (Sum.inr 0) = 0 := by
  simp [slaterIncidenceMatrix_apply, hwu]

/-- Row-`some u` entry of `slaterIncidenceMatrix` on column `γ`. -/
@[simp, grind =] theorem slaterIncidenceMatrix_some_u_inr_one :
    slaterIncidenceMatrix A u v X (some u) (Sum.inr 1) = 1 := by simp [slaterIncidenceMatrix_apply]

/-- Row-`some v` entry of `slaterIncidenceMatrix` on column `γ`. -/
@[simp, grind =] theorem slaterIncidenceMatrix_some_v_inr_one :
    slaterIncidenceMatrix A u v X (some v) (Sum.inr 1) = 1 := by simp [slaterIncidenceMatrix_apply]

/-- Row-`some w` (`w ≠ u, v`) entry of `slaterIncidenceMatrix` on column `γ`. -/
@[simp, grind =] theorem slaterIncidenceMatrix_some_inr_one_of_ne {w : V} (hwu : w ≠ u)
    (hwv : w ≠ v) : slaterIncidenceMatrix A u v X (some w) (Sum.inr 1) = 0 := by
  simp [slaterIncidenceMatrix_apply, hwu, hwv]
end SlaterIncidenceMatrixSimp

/-- Binary $es$-splitting matrix $A^e_X$ over $\mathrm{GF}(2)$ adjoining indicator row $\delta_X$
(`none`) and columns $a$ (`Sum.inr 0`) and $\gamma$ (`Sum.inr 1`, sum of columns $a$ and $e$). -/
def slaterSplitMatrix (A : Matrix V E (ZMod 2)) (e : E) (X : Set E) [DecidablePred (· ∈ X)] :
    Matrix (Option V) (E ⊕ Fin 2) (ZMod 2) :=
  Matrix.of fun r c ↦ r.elim (c.elim (slaterIndicatorVec X) fun k ↦
    if k = 0 then 1 else 1 + slaterIndicatorVec X e)
    fun w ↦ c.elim (A w) fun k ↦ if k = 0 then 0 else A w e

/-- Unfolded definition of `SimpleGraph.slaterSplitMatrix`. -/
lemma slaterSplitMatrix_def (A : Matrix V E (ZMod 2)) (e : E) (X : Set E)
    [DecidablePred (· ∈ X)] : slaterSplitMatrix A e X = Matrix.of fun r c ↦
      r.elim (c.elim (slaterIndicatorVec X) fun k ↦ if k = 0 then 1 else 1 + slaterIndicatorVec X e)
        fun w ↦ c.elim (A w) fun k ↦ if k = 0 then 0 else A w e := rfl

/-- Entrywise evaluation of `SimpleGraph.slaterSplitMatrix`. -/
theorem slaterSplitMatrix_apply (A : Matrix V E (ZMod 2)) (e : E) (X : Set E)
    [DecidablePred (· ∈ X)] (r : Option V) (c : E ⊕ Fin 2) :
    slaterSplitMatrix A e X r c = r.elim (c.elim (slaterIndicatorVec X) fun k ↦
      if k = 0 then 1 else 1 + slaterIndicatorVec X e)
      fun w ↦ c.elim (A w) fun k ↦ if k = 0 then 0 else A w e := rfl

section SlaterSplitMatrixSimp
variable (A : Matrix V E (ZMod 2)) (e : E) (X : Set E) [DecidablePred (· ∈ X)]
/-- Top-row entry of `slaterSplitMatrix` on an original edge. -/
@[simp, grind =] theorem slaterSplitMatrix_none_inl (j : E) :
    slaterSplitMatrix A e X none (Sum.inl j) = slaterIndicatorVec X j := rfl

/-- Top-row entry of `slaterSplitMatrix` on column `a`. -/
@[simp, grind =] theorem slaterSplitMatrix_none_inr_zero :
    slaterSplitMatrix A e X none (Sum.inr 0) = 1 := rfl

/-- Top-row entry of `slaterSplitMatrix` on column `γ`. -/
@[simp, grind =] theorem slaterSplitMatrix_none_inr_one :
    slaterSplitMatrix A e X none (Sum.inr 1) = 1 + slaterIndicatorVec X e := by
  simp [slaterSplitMatrix_apply]

/-- Lower-block entry of `slaterSplitMatrix` on an original edge. -/
@[simp, grind =] theorem slaterSplitMatrix_some_inl (w : V) (j : E) :
    slaterSplitMatrix A e X (some w) (Sum.inl j) = A w j := rfl

/-- Lower-block entry of `slaterSplitMatrix` on column `a`. -/
@[simp, grind =] theorem slaterSplitMatrix_some_inr_zero (w : V) :
    slaterSplitMatrix A e X (some w) (Sum.inr 0) = 0 := rfl

/-- Lower-block entry of `slaterSplitMatrix` on column `γ`. -/
@[simp, grind =] theorem slaterSplitMatrix_some_inr_one (w : V) :
    slaterSplitMatrix A e X (some w) (Sum.inr 1) = A w e := by simp [slaterSplitMatrix_apply]
end SlaterSplitMatrixSimp

/-- Column $\gamma$ of `slaterSplitMatrix` unconditionally equals column $a$ plus column $e$. -/
theorem slaterSplitMatrix_col_gamma_eq_add (A : Matrix V E (ZMod 2)) (e : E) (X : Set E)
    [DecidablePred (· ∈ X)] (r : Option V) :
    slaterSplitMatrix A e X r (Sum.inr 1) =
      slaterSplitMatrix A e X r (Sum.inr 0) + slaterSplitMatrix A e X r (Sum.inl e) := by
  rcases r with _ | w <;> simp

section SplitMatrixRelations
variable {A : Matrix V E (ZMod 2)} {u v : V} {e : E} {X : Set E}
  [DecidableEq V] [DecidablePred (· ∈ X)]

/-- Cancellation in row `some u` when `A u j = 1` and `j ∈ X`. -/
theorem slaterIncidenceMatrix_some_u_inl_of_mem {j : E} (huj : A u j = 1) (hjX : j ∈ X) :
    slaterIncidenceMatrix A u v X (some u) (Sum.inl j) = 0 := by
  simp only [slaterIncidenceMatrix_some_u_inl, huj, slaterIndicatorVec_of_mem hjX]; decide

/-- Retention in row `some u` when `A u j = 1` and `j ∉ X`. -/
theorem slaterIncidenceMatrix_some_u_inl_of_notMem {j : E} (huj : A u j = 1) (hjX : j ∉ X) :
    slaterIncidenceMatrix A u v X (some u) (Sum.inl j) = 1 := by simp [huj, hjX]

/-- Under edge-incidence for `e`, column $\gamma$ of `slaterIncidenceMatrix` equals
column $a$ plus column $e$. -/
theorem slaterIncidenceMatrix_col_gamma_eq_add (hu : A u e = 1) (hv : A v e = 1)
    (hw : ∀ w, w ≠ u → w ≠ v → A w e = 0) (heX : e ∈ X) (r : Option V) :
    slaterIncidenceMatrix A u v X r (Sum.inr 1) =
      slaterIncidenceMatrix A u v X r (Sum.inr 0) +
        slaterIncidenceMatrix A u v X r (Sum.inl e) := by
  rcases r with _ | w
  · simp only [slaterIncidenceMatrix_none_inr_one, slaterIncidenceMatrix_none_inr_zero,
      slaterIncidenceMatrix_none_inl, slaterIndicatorVec_of_mem heX]; decide
  · by_cases hwu : w = u
    · subst hwu; simp [slaterIncidenceMatrix_some_u_inl_of_mem hu heX]
    · by_cases hwv : w = v
      · subst hwv; simp [hwu, hv]
      · simp [hwu, hwv, hw w hwu]

/-- Row `none` ($u_1$) of `slaterIncidenceMatrix` matches row `none` ($\delta_X$) when `e ∈ X`. -/
theorem slaterIncidenceMatrix_none_eq_slaterSplitMatrix (heX : e ∈ X) (c : E ⊕ Fin 2) :
    slaterIncidenceMatrix A u v X none c = slaterSplitMatrix A e X none c := by
  rcases c with j | k; · simp
  · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl; · simp
    · simp only [slaterIncidenceMatrix_none_inr_one, slaterSplitMatrix_none_inr_one,
        slaterIndicatorVec_of_mem heX]; decide

/-- Row `some u` ($u_2$) of `slaterIncidenceMatrix` is the sum of rows `some u` and `none`. -/
theorem slaterIncidenceMatrix_some_u_eq_add (hu : A u e = 1) (heX : e ∈ X) (c : E ⊕ Fin 2) :
    slaterIncidenceMatrix A u v X (some u) c =
      slaterSplitMatrix A e X (some u) c + slaterSplitMatrix A e X none c := by
  rcases c with j | k; · simp
  · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl; · simp
    · simp only [slaterIncidenceMatrix_some_u_inr_one, slaterSplitMatrix_some_inr_one, hu,
        slaterSplitMatrix_none_inr_one, slaterIndicatorVec_of_mem heX]; decide

/-- Every row `some w` (`w ≠ u`) of `slaterIncidenceMatrix` matches `slaterSplitMatrix`. -/
theorem slaterIncidenceMatrix_some_of_ne_eq_slaterSplitMatrix (hv : A v e = 1)
    (hw : ∀ w, w ≠ u → w ≠ v → A w e = 0) {w : V} (hwu : w ≠ u) (c : E ⊕ Fin 2) :
    slaterIncidenceMatrix A u v X (some w) c = slaterSplitMatrix A e X (some w) c := by
  rcases c with j | k; · simp [hwu]
  · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl; · simp [hwu]
    · by_cases hwv : w = v <;> simp [hwu, hwv, hv, hw w hwu]

/-- Row-update identity: `slaterIncidenceMatrix` equals `slaterSplitMatrix` with row `some u`
replaced by `row (some u) + row none`. -/
theorem slaterIncidenceMatrix_eq_updateRow_slaterSplitMatrix (hu : A u e = 1) (hv : A v e = 1)
    (hw : ∀ w, w ≠ u → w ≠ v → A w e = 0) (heX : e ∈ X) :
    slaterIncidenceMatrix A u v X = (slaterSplitMatrix A e X).updateRow (some u)
      (slaterSplitMatrix A e X (some u) + slaterSplitMatrix A e X none) := by
  ext r c; rcases r with _ | w
  · rw [Matrix.updateRow_ne (Option.some_ne_none u).symm]
    exact slaterIncidenceMatrix_none_eq_slaterSplitMatrix heX c
  · by_cases hwu : w = u
    · subst hwu; rw [Matrix.updateRow_self, Pi.add_apply]
      exact slaterIncidenceMatrix_some_u_eq_add hu heX c
    · rw [Matrix.updateRow_ne ((Option.some_injective V).ne hwu)]
      exact slaterIncidenceMatrix_some_of_ne_eq_slaterSplitMatrix hv hw hwu c

/-- Left-transvection identity: `slaterIncidenceMatrix A u v X` equals
`Matrix.transvection (some u) none 1 * slaterSplitMatrix A e X`. -/
theorem slaterIncidenceMatrix_eq_transvection_mul_slaterSplitMatrix [Fintype V]
    (hu : A u e = 1) (hv : A v e = 1) (hw : ∀ w, w ≠ u → w ≠ v → A w e = 0) (heX : e ∈ X) :
    slaterIncidenceMatrix A u v X =
      Matrix.transvection (some u) none (1 : ZMod 2) * slaterSplitMatrix A e X := by
  ext r c; rcases r with _ | w
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (Option.some_ne_none u).symm]
    exact slaterIncidenceMatrix_none_eq_slaterSplitMatrix heX c
  · by_cases hwu : w = u
    · subst hwu; rw [Matrix.transvection_mul_apply_same, one_mul]
      exact slaterIncidenceMatrix_some_u_eq_add hu heX c
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ ((Option.some_injective V).ne hwu)]
      exact slaterIncidenceMatrix_some_of_ne_eq_slaterSplitMatrix hv hw hwu c

/-- Over $\mathrm{GF}(2)$, `slaterSplitMatrix A e X` and `slaterIncidenceMatrix A u v X` are
row-equivalent. -/
theorem rowEquivalent_slaterSplitMatrix_slaterIncidenceMatrix [Fintype V]
    (hu : A u e = 1) (hv : A v e = 1) (hw : ∀ w, w ≠ u → w ≠ v → A w e = 0) (heX : e ∈ X) :
    Matrix.RowEquivalent (slaterSplitMatrix A e X) (slaterIncidenceMatrix A u v X) := by
  rw [slaterIncidenceMatrix_eq_transvection_mul_slaterSplitMatrix hu hv hw heX]
  exact Matrix.rowEquivalent_transvection (slaterSplitMatrix A e X) (some u) none
    (Option.some_ne_none u) 1

/-- When `u ≠ v` and `e ∈ X` is incident to `{u, v}`, column $e$ sums to `0` over
$\mathrm{GF}(2)$. -/
theorem slaterIncidenceMatrix_col_sum_inl_e [Fintype V] (hu : A u e = 1) (hv : A v e = 1)
    (hw : ∀ w, w ≠ u → w ≠ v → A w e = 0) (heX : e ∈ X) (huv : u ≠ v) :
    ∑ r : Option V, slaterIncidenceMatrix A u v X r (Sum.inl e) = 0 := by
  rw [Fintype.sum_option, slaterIncidenceMatrix_none_inl, slaterIndicatorVec_of_mem heX,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u), slaterIncidenceMatrix_some_u_inl_of_mem hu heX,
    zero_add, Finset.sum_eq_single v (fun w hm hwv ↦ by
      rw [slaterIncidenceMatrix_some_inl_of_ne _ _ _ _ (Finset.ne_of_mem_erase hm)]
      exact hw w (Finset.ne_of_mem_erase hm) hwv)
    (fun hv' ↦ (hv' (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)).elim),
    slaterIncidenceMatrix_some_inl_of_ne _ _ _ _ huv.symm, hv]; decide

end SplitMatrixRelations

/-- Column $a$ (`Sum.inr 0`) of `slaterIncidenceMatrix` sums to `0` over $\mathrm{GF}(2)$. -/
theorem slaterIncidenceMatrix_col_sum_a [Fintype V] (A : Matrix V E (ZMod 2)) (u v : V)
    (X : Set E) [DecidableEq V] [DecidablePred (· ∈ X)] :
    ∑ r : Option V, slaterIncidenceMatrix A u v X r (Sum.inr 0) = 0 := by
  rw [Fintype.sum_option, slaterIncidenceMatrix_none_inr_zero, Finset.sum_eq_single u
    (fun w _ hwu ↦ slaterIncidenceMatrix_some_inr_zero_of_ne A u v X hwu)
    (fun h ↦ (h (Finset.mem_univ u)).elim), slaterIncidenceMatrix_some_u_inr_zero]; decide

/-- When `u ≠ v`, column $\gamma$ (`Sum.inr 1`) of `slaterIncidenceMatrix` sums to `0`. -/
theorem slaterIncidenceMatrix_col_sum_gamma [Fintype V] (A : Matrix V E (ZMod 2)) {u v : V}
    (X : Set E) [DecidableEq V] [DecidablePred (· ∈ X)] (huv : u ≠ v) :
    ∑ r : Option V, slaterIncidenceMatrix A u v X r (Sum.inr 1) = 0 := by
  rw [Fintype.sum_option, slaterIncidenceMatrix_none_inr_one, zero_add,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u), slaterIncidenceMatrix_some_u_inr_one,
    Finset.sum_eq_single v (fun w hw hwv ↦ slaterIncidenceMatrix_some_inr_one_of_ne A u v X
      (Finset.ne_of_mem_erase hw) hwv) (fun hv' ↦ (hv' (Finset.mem_erase.mpr
        ⟨huv.symm, Finset.mem_univ v⟩)).elim), slaterIncidenceMatrix_some_v_inr_one]; decide

/-- Graph-to-matrix bridge: for `IsSlaterLineSplit`, `slaterIncidenceMatrix` agrees with
`(slaterSplitGraph G u v N₁ N₂).incMatrix (ZMod 2)` via `IsSlaterLineSplit.edgeEquiv`. -/
theorem IsSlaterLineSplit.slaterIncidenceMatrix_eq_incMatrix_edgeEquiv {G : SimpleGraph V}
    {n : ℕ} {u v : V} {N₁ N₂ : Set V} (h : G.IsSlaterLineSplit n u v N₁ N₂) [DecidableEq V]
    [DecidableRel G.Adj] [DecidablePred (· ∈ N₁)] [DecidablePred (· ∈ N₂)] (X : Set G.edgeSet)
    [DecidablePred (· ∈ X)]
    (hX : ∀ f : G.edgeSet, f ∈ X ↔ ∃ x ∈ insert v N₁, (f : Sym2 V) = s(u, x))
    (r : Option V) (c : G.edgeSet ⊕ Fin 2) :
    slaterIncidenceMatrix
        (Matrix.of fun w (f : G.edgeSet) ↦ G.incMatrix (ZMod 2) w f) u v X r c =
      (slaterSplitGraph G u v N₁ N₂).incMatrix (ZMod 2) r (h.edgeEquiv c) := by
  have hinc_h : ∀ s : (slaterSplitGraph G u v N₁ N₂).edgeSet,
      (slaterSplitGraph G u v N₁ N₂).incMatrix (ZMod 2) r s =
        if r ∈ (s : Sym2 (Option V)) then 1 else 0 := fun s ↦ by
    rw [incMatrix_apply']; exact if_congr ⟨fun hw ↦ hw.2, fun hw ↦ ⟨s.2, hw⟩⟩ rfl rfl
  have hf_eq : ∀ (w : V) (f : G.edgeSet),
      G.incMatrix (ZMod 2) w f = if w ∈ (f : Sym2 V) then (1 : ZMod 2) else 0 := fun w f ↦ by
    rw [incMatrix_apply']; exact if_congr ⟨fun hw ↦ hw.2, fun hw ↦ ⟨f.2, hw⟩⟩ rfl rfl
  rw [hinc_h]; rcases c with f | k
  · by_cases hfx : f ∈ X
    · rcases (hX f).mp hfx with ⟨x, hx, heq⟩
      have hxu : x ≠ u := by rintro rfl; exact hx.elim h.ne h.notMem_left_u
      rw [h.edgeEquiv_apply_inl_of_mem hx heq]; rcases r with _ | w
      · simp [hfx]
      · by_cases hwu : w = u
        · subst hwu; have hu_in : w ∈ (f : Sym2 V) := by rw [heq]; simp
          simp only [slaterIncidenceMatrix_some_u_inl, Matrix.of_apply, hf_eq, hu_in, ↓reduceIte,
            slaterIndicatorVec_of_mem hfx, Sym2.mem_iff, Option.some_ne_none, Option.some.injEq,
            hxu.symm, or_self]
          decide
        · have hw_iff : w ∈ (f : Sym2 V) ↔ w = x := by rw [heq]; simp [hwu]
          simp [hwu, hf_eq, hw_iff, eq_comm]
    · have hnotX : ¬ ∃ x ∈ insert v N₁, (f : Sym2 V) = s(u, x) := fun hex ↦ hfx ((hX f).mpr hex)
      rw [h.edgeEquiv_apply_inl_of_notMem hnotX]; rcases r with _ | w
      · simp [Sym2.mem_map, hfx]
      · by_cases hwu : w = u <;> simp [hwu, hf_eq, Sym2.mem_map, hfx]
  · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rw [h.edgeEquiv_apply_inr_zero]; rcases r with _ | w
      · simp
      · by_cases hwu : w = u <;> simp [hwu]
    · rw [h.edgeEquiv_apply_inr_one]; rcases r with _ | w
      · simp
      · by_cases hwu : w = u
        · simp [hwu]
        · by_cases hwv : w = v
          · subst hwv; simp [hwu]
          · simp [hwu, hwv]

end IncidenceMatrix
end SimpleGraph
