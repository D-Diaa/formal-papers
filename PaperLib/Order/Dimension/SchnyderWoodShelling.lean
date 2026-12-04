module

public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import PaperLib.Order.Dimension.SchnyderShelling.RotationLift
public import Mathlib.Logic.Relation
public import Mathlib.Order.Extension.Linear

import PaperLib.Order.Dimension.SchnyderShelling.ShellGeometry
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases

/-!
# Schnyder Woods and Near-Triangulation Shelling Orders

Develops the vertex-deletion shelling machinery for Schnyder woods and `3`-element vertex-order
realizers on finite `2`-connected planar near-triangulations in `namespace PaperLib.Order.Dimension`
under standard Lean axioms (building on `permCyclicOrder` and `permIntervalLt` from
`PaperLib.Order.Dimension.SchnyderShelling.RotationLift`):

* `schnyderStep`, `schnyderStep_iff`, `SchnyderWood`: directed parent-tree steps and full
  Schnyder-wood axioms on `(M, d_out)` (root-targeting, pairwise edge-disjointness, edge covering,
  acyclicity, and local `M.rot` cyclic-order conditions around interior and non-root outer
  vertices).
* `linearOrderInsertCut`, `isLinearOrder_linearOrderInsertCut`: cut-insertion combinator extending a
  linear order on `V₁` by a linear order on `V₁ᶜ` at a downward-closed cut `C : V₁ → Prop`, with
  `@[simp]` characterizing lemmas (`linearOrderInsertCut_mem_mem`, `linearOrderInsertCut_mem_nmem`,
  `linearOrderInsertCut_nmem_mem`, and `linearOrderInsertCut_nmem_nmem`), plus strict-comparison
  equivalences (`linearOrderInsertCut_strict_mem_mem`, `linearOrderInsertCut_strict_nmem_nmem`,
  `linearOrderInsertCut_strict_mem_nmem`, `linearOrderInsertCut_strict_nmem_mem`).
* `IsNearTriRealizer`: `3`-element vertex-order family realizing all vertex-vertex and
  edge-vertex pairs while preserving outer-face monotonicity and outer-triangle coverage.
* `schnyderWood_nearTri_card_three`, `nearTriRealizer_card_three`,
  `schnyderWood_nearTri_deleteVertex_step`, `nearTriRealizer_deleteVertex_step`,
  `exists_schnyderWood_completeGraph_fin3`, `exists_nearTriRealizer_completeGraph_fin3`: decoupled
  base cases (`|V| = 3`), chordless outer-vertex deletion steps, and concrete `K_3` witnesses.
-/

public section

namespace PaperLib.Order.Dimension

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Schnyder Woods, Realizers, and Cut Insertion -/

section SchnyderShelling

/-- Single directed edge step `parent k u = some w` in tree `k : Fin 3` of a `SchnyderWood`. -/
@[expose] def schnyderStep {V : Type*} (parent : Fin 3 → V → Option V) (k : Fin 3)
    (u w : V) : Prop :=
  parent k u = some w

@[simp, grind =]
theorem schnyderStep_iff {V : Type*} {parent : Fin 3 → V → Option V} {k : Fin 3} {u w : V} :
    schnyderStep parent k u w ↔ parent k u = some w :=
  Iff.rfl

/-- A **Schnyder wood** on a planar near-triangulation `(M, d_out)`: three acyclic parent maps
`parent : Fin 3 → V → Option V` rooted at `d_out.fst` (`0`), `d_out.snd` (`1`), and the outer
face `onOuter M d_out` (`2`), partitioning all edges other than `s(d_out.fst, d_out.snd)` and
satisfying root-targeting and Schnyder's local cyclic-order conditions with respect to `M.rot`
around every interior vertex and every non-root outer vertex. -/
structure SchnyderWood {V : Type*} {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) where
  /-- Parent pointer in each of the three Schnyder trees `0, 1, 2`. -/
  parent : Fin 3 → V → Option V
  /-- Every parent pointer follows an edge of `G`. -/
  adj_parent : ∀ k v p, parent k v = some p → G.Adj v p
  /-- The first root `d_out.fst` has no outgoing parent in any tree. -/
  parent_zero_none : ∀ k, parent k d_out.fst = none
  /-- The second root `d_out.snd` has no outgoing parent in any tree. -/
  parent_one_none : ∀ k, parent k d_out.snd = none
  /-- Only tree `0` may enter `d_out.fst`. -/
  parent_target_fst : ∀ k v, parent k v = some d_out.fst → k = 0
  /-- Only tree `1` may enter `d_out.snd`. -/
  parent_target_snd : ∀ k v, parent k v = some d_out.snd → k = 1
  /-- Every vertex outside `{d_out.fst, d_out.snd}` has a tree-`0` parent. -/
  parent_zero_some : ∀ v, v ≠ d_out.fst → v ≠ d_out.snd → (parent 0 v).isSome
  /-- Every vertex outside `{d_out.fst, d_out.snd}` has a tree-`1` parent. -/
  parent_one_some : ∀ v, v ≠ d_out.fst → v ≠ d_out.snd → (parent 1 v).isSome
  /-- Precisely the outer-face vertices lack a tree-`2` parent. -/
  parent_two_none_iff : ∀ v, parent 2 v = none ↔ onOuter M d_out v
  /-- The three trees are pairwise edge-disjoint (in either orientation). -/
  edge_disjoint : ∀ {k₁ k₂ : Fin 3} {u₁ w₁ u₂ w₂ : V},
    k₁ ≠ k₂ → parent k₁ u₁ = some w₁ → parent k₂ u₂ = some w₂ → s(u₁, w₁) ≠ s(u₂, w₂)
  /-- Every edge other than `s(d_out.fst, d_out.snd)` is oriented by some tree. -/
  edge_covered : ∀ u w, G.Adj u w → s(u, w) ≠ s(d_out.fst, d_out.snd) →
    ∃ k : Fin 3, parent k u = some w ∨ parent k w = some u
  /-- Each tree relation `schnyderStep parent k` is acyclic. -/
  acyclic : ∀ k : Fin 3, Std.Irrefl (Relation.TransGen (schnyderStep parent k))
  /-- Schnyder's local cyclic-order condition around every interior vertex: outgoing darts appear in
  cyclic order `0 → 1 → 2 → 0` under `M.rot`, with incoming `2`-edges between `0` and `1`,
  incoming `0`-edges between `1` and `2`, and incoming `1`-edges between `2` and `0`. -/
  local_rot_inner : ∀ (v : V) (_ : ¬ onOuter M d_out v)
    (p₀ p₁ p₂ : V) (hp₀ : parent 0 v = some p₀) (hp₁ : parent 1 v = some p₁)
    (hp₂ : parent 2 v = some p₂),
    let d₀ : G.Dart := ⟨(v, p₀), adj_parent 0 v p₀ hp₀⟩
    let d₁ : G.Dart := ⟨(v, p₁), adj_parent 1 v p₁ hp₁⟩
    let d₂ : G.Dart := ⟨(v, p₂), adj_parent 2 v p₂ hp₂⟩
    permCyclicOrder M.rot d₀ d₁ d₂ ∧
    (∀ w (hw : parent 2 w = some v),
      permCyclicOrder M.rot d₀ ⟨(v, w), (adj_parent 2 w v hw).symm⟩ d₁) ∧
    (∀ w (hw : parent 0 w = some v),
      permCyclicOrder M.rot d₁ ⟨(v, w), (adj_parent 0 w v hw).symm⟩ d₂) ∧
    (∀ w (hw : parent 1 w = some v),
      permCyclicOrder M.rot d₂ ⟨(v, w), (adj_parent 1 w v hw).symm⟩ d₀)
  /-- Schnyder's local cyclic-order condition around every non-root outer-face vertex: along the
  `M.rot`-arc starting at an outer-face dart `d_v` leaving `v`, incoming `1`-edges precede
  `(v → p₀)`, which precedes incoming `2`-edges, which precede `(v → p₁)`, which precedes
  incoming `0`-edges. -/
  local_rot_outer : ∀ (v : V) (d_v : G.Dart) (_ : M.SameFace d_out d_v) (_ : d_v.fst = v)
    (_ : v ≠ d_out.fst) (_ : v ≠ d_out.snd)
    (p₀ p₁ : V) (hp₀ : parent 0 v = some p₀) (hp₁ : parent 1 v = some p₁),
    let d₀ : G.Dart := ⟨(v, p₀), adj_parent 0 v p₀ hp₀⟩
    let d₁ : G.Dart := ⟨(v, p₁), adj_parent 1 v p₁ hp₁⟩
    permIntervalLt M.rot d_v d₀ d₁ ∧
    (∀ w (hw : parent 2 w = some v),
      let dw : G.Dart := ⟨(v, w), (adj_parent 2 w v hw).symm⟩
      permIntervalLt M.rot d_v d₀ dw ∧ permIntervalLt M.rot d_v dw d₁) ∧
    (∀ w (hw : parent 0 w = some v),
      permIntervalLt M.rot d_v d₁ ⟨(v, w), (adj_parent 0 w v hw).symm⟩) ∧
    (∀ w (hw : parent 1 w = some v),
      permIntervalLt M.rot d_v ⟨(v, w), (adj_parent 1 w v hw).symm⟩ d₀)

theorem SchnyderWood.parent_zero_ne_snd {V : Type*} {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} (W : SchnyderWood M d_out) (v : V) :
    W.parent 0 v ≠ some d_out.snd := fun h ↦ by
  have := W.parent_target_snd 0 v h; contradiction

theorem SchnyderWood.parent_one_ne_fst {V : Type*} {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} (W : SchnyderWood M d_out) (v : V) :
    W.parent 1 v ≠ some d_out.fst := fun h ↦ by
  have := W.parent_target_fst 1 v h; contradiction

/-- A `3`-element linear-order realizer of the incidence poset on `(M, d_out)` satisfying
Schnyder's outer-edge extremal pinning, outer-cycle monotonicity, and outer-triangle coverage. -/
structure IsNearTriRealizer {V : Type*} {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) (R : Fin 3 → V → V → Prop) : Prop where
  /-- Each coordinate `R k` is a linear order on `V`. -/
  lin : ∀ k : Fin 3, IsLinearOrder V (R k)
  /-- Every ordered pair of distinct vertices is reversed in some coordinate. -/
  vv : ∀ u v : V, u ≠ v → ∃ k : Fin 3, R k v u ∧ ¬ R k u v
  /-- Every edge `{u, w}` lies strictly below every external vertex `v` in some coordinate. -/
  ev : ∀ u w v : V, G.Adj u w → v ≠ u → v ≠ w →
    ∃ k : Fin 3, R k u v ∧ ¬ R k v u ∧ R k w v ∧ ¬ R k v w
  /-- `d_out.snd` is minimum in `R 0`. -/
  min_R0 : ∀ z : V, R 0 d_out.snd z
  /-- `d_out.fst` is maximum in `R 0`. -/
  max_R0 : ∀ z : V, R 0 z d_out.fst
  /-- `d_out.fst` is minimum in `R 1`. -/
  min_R1 : ∀ z : V, R 1 d_out.fst z
  /-- `d_out.snd` is maximum in `R 1`. -/
  max_R1 : ∀ z : V, R 1 z d_out.snd
  /-- `d_out.snd <₂ d_out.fst` and `d_out.fst` lies below every third vertex in `R 2`. -/
  min_R2 : R 2 d_out.snd d_out.fst ∧ ∀ z : V, z ≠ d_out.snd → z ≠ d_out.fst →
    R 2 d_out.fst z
  /-- Outer-face darts other than `d_out` are monotone in `R 0` and anti-monotone in `R 1`. -/
  outer_mono : ∀ d : G.Dart, M.SameFace d_out d → d ≠ d_out → R 0 d.fst d.snd ∧ R 1 d.snd d.fst
  /-- Every non-`d_out` outer-face dart lies strictly below every third vertex in `R 0` or `R 1`. -/
  outer_cov : ∀ d : G.Dart, M.SameFace d_out d → d ≠ d_out → ∀ z : V, z ≠ d.fst → z ≠ d.snd →
    (R 0 d.snd z ∧ ¬ R 0 z d.snd) ∨ (R 1 d.fst z ∧ ¬ R 1 z d.fst)

/-- Inserts a linear order `R₂` on `V₁ᶜ` into a linear order `R₁` on `V₁` at a downward-closed
cut `C : V₁ → Prop`, placing `V₁ᶜ` above `{x ∈ V₁ | C x}` and below `{x ∈ V₁ | ¬ C x}`. -/
@[expose] def linearOrderInsertCut {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    (R₁ : V₁ → V₁ → Prop) (R₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop)
    (C : V₁ → Prop) (x y : V) : Prop :=
  if hx : x ∈ V₁ then if hy : y ∈ V₁ then R₁ ⟨x, hx⟩ ⟨y, hy⟩ else C ⟨x, hx⟩
  else if hy : y ∈ V₁ then ¬ C ⟨y, hy⟩ else R₂ ⟨x, hx⟩ ⟨y, hy⟩

/-- Inserting `R₂` into `R₁` along a `R₁`-downward-closed cut `C` yields a linear order. -/
theorem isLinearOrder_linearOrderInsertCut {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    {R₁ : V₁ → V₁ → Prop} {R₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop}
    (hR₁ : IsLinearOrder V₁ R₁) (hR₂ : IsLinearOrder {x : V // x ∉ V₁} R₂)
    {C : V₁ → Prop} (hC : ∀ x y, R₁ x y → C y → C x) :
    IsLinearOrder V (linearOrderInsertCut V₁ R₁ R₂ C) where
  refl x := by by_cases hx : x ∈ V₁ <;> simp [linearOrderInsertCut, hx, hR₁.refl, hR₂.refl]
  trans x y z hxy hyz := by
    by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁ <;> by_cases hz : z ∈ V₁ <;>
      simp only [linearOrderInsertCut, hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
    · exact hR₁.trans _ _ _ hxy hyz
    · exact hC _ _ hxy hyz
    · by_contra hnx; exact hyz (hC _ _ ((hR₁.total _ _).resolve_left hnx) hxy)
    · exact hxy
    · exact fun hc ↦ hxy (hC _ _ hyz hc)
    · exact absurd hyz hxy
    · exact hyz
    · exact hR₂.trans _ _ _ hxy hyz
  antisymm x y hxy hyx := by
    by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁ <;>
      simp only [linearOrderInsertCut, hx, hy, ↓reduceDIte] at hxy hyx
    exacts [congrArg Subtype.val (hR₁.antisymm _ _ hxy hyx), (hyx hxy).elim,
      (hxy hyx).elim, congrArg Subtype.val (hR₂.antisymm _ _ hxy hyx)]
  total x y := by
    by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁ <;>
      simp only [linearOrderInsertCut, hx, hy, ↓reduceDIte]
    exacts [hR₁.total _ _, Classical.em (C ⟨x, hx⟩),
      (Classical.em (C ⟨y, hy⟩)).symm, hR₂.total _ _]

/-- Evaluation of `linearOrderInsertCut` when both arguments lie in `V₁`. -/
@[simp, grind =]
theorem linearOrderInsertCut_mem_mem {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
  {R₁ : V₁ → V₁ → Prop} {R₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop} {C : V₁ → Prop}
    {x y : V} (hx : x ∈ V₁) (hy : y ∈ V₁) :
    linearOrderInsertCut V₁ R₁ R₂ C x y ↔ R₁ ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp [linearOrderInsertCut, hx, hy]

/-- Evaluation of `linearOrderInsertCut` when `x ∈ V₁` and `y ∉ V₁`. -/
@[simp, grind =]
theorem linearOrderInsertCut_mem_nmem {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    {R₁ : V₁ → V₁ → Prop} {R₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop} {C : V₁ → Prop}
    {x y : V} (hx : x ∈ V₁) (hy : y ∉ V₁) :
    linearOrderInsertCut V₁ R₁ R₂ C x y ↔ C ⟨x, hx⟩ := by simp [linearOrderInsertCut, hx, hy]

/-- Evaluation of `linearOrderInsertCut` when `x ∉ V₁` and `y ∈ V₁`. -/
@[simp, grind =]
theorem linearOrderInsertCut_nmem_mem {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    {R₁ : V₁ → V₁ → Prop} {R₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop} {C : V₁ → Prop}
    {x y : V} (hx : x ∉ V₁) (hy : y ∈ V₁) :
    linearOrderInsertCut V₁ R₁ R₂ C x y ↔ ¬ C ⟨y, hy⟩ := by simp [linearOrderInsertCut, hx, hy]

/-- Evaluation of `linearOrderInsertCut` when both arguments lie outside `V₁`. -/
@[simp, grind =]
theorem linearOrderInsertCut_nmem_nmem {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    {R₁ : V₁ → V₁ → Prop} {R₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop} {C : V₁ → Prop}
    {x y : V} (hx : x ∉ V₁) (hy : y ∉ V₁) :
    linearOrderInsertCut V₁ R₁ R₂ C x y ↔ R₂ ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp [linearOrderInsertCut, hx, hy]

/-- Strict comparison in `linearOrderInsertCut` when both arguments lie in `V₁`. -/
theorem linearOrderInsertCut_strict_mem_mem {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    {R₁ : V₁ → V₁ → Prop} {R₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop} {C : V₁ → Prop}
    {x y : V} (hx : x ∈ V₁) (hy : y ∈ V₁) :
    (linearOrderInsertCut V₁ R₁ R₂ C x y ∧ ¬ linearOrderInsertCut V₁ R₁ R₂ C y x) ↔
      (R₁ ⟨x, hx⟩ ⟨y, hy⟩ ∧ ¬ R₁ ⟨y, hy⟩ ⟨x, hx⟩) := by simp [linearOrderInsertCut, hx, hy]

/-- Strict comparison in `linearOrderInsertCut` when both arguments lie outside `V₁`. -/
theorem linearOrderInsertCut_strict_nmem_nmem {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    {R₁ : V₁ → V₁ → Prop} {R₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop} {C : V₁ → Prop}
    {x y : V} (hx : x ∉ V₁) (hy : y ∉ V₁) :
    (linearOrderInsertCut V₁ R₁ R₂ C x y ∧ ¬ linearOrderInsertCut V₁ R₁ R₂ C y x) ↔
      (R₂ ⟨x, hx⟩ ⟨y, hy⟩ ∧ ¬ R₂ ⟨y, hy⟩ ⟨x, hx⟩) := by simp [linearOrderInsertCut, hx, hy]

/-- Strict comparison in `linearOrderInsertCut` when `x ∈ V₁` and `y ∉ V₁`. -/
theorem linearOrderInsertCut_strict_mem_nmem {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    {R₁ : V₁ → V₁ → Prop} {R₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop} {C : V₁ → Prop}
    {x y : V} (hx : x ∈ V₁) (hy : y ∉ V₁) :
    (linearOrderInsertCut V₁ R₁ R₂ C x y ∧ ¬ linearOrderInsertCut V₁ R₁ R₂ C y x) ↔ C ⟨x, hx⟩ := by
  simp [linearOrderInsertCut, hx, hy]

/-- Strict comparison in `linearOrderInsertCut` when `x ∉ V₁` and `y ∈ V₁`. -/
theorem linearOrderInsertCut_strict_nmem_mem {V : Type*} (V₁ : Set V) [DecidablePred (· ∈ V₁)]
    {R₁ : V₁ → V₁ → Prop} {R₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop} {C : V₁ → Prop}
    {x y : V} (hx : x ∉ V₁) (hy : y ∈ V₁) :
    (linearOrderInsertCut V₁ R₁ R₂ C x y ∧ ¬ linearOrderInsertCut V₁ R₁ R₂ C y x) ↔
      ¬ C ⟨y, hy⟩ := by simp [linearOrderInsertCut, hx, hy]

end SchnyderShelling

/-! ### 2. Base Case (`|V| = 3`) -/

section BaseCaseThree

/-- Base case (`|V| = 3`) for Schnyder woods: every `2`-connected `PlanarMap` with
`Nat.card V = 3` admits a `SchnyderWood`. -/
theorem schnyderWood_nearTri_card_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard : Nat.card V = 3) (M : PlanarMap G) (d_out : G.Dart) :
    Nonempty (SchnyderWood M d_out) := by
  classical
  let _ : Finite G.Dart := M.finite_dart
  obtain ⟨hv₀₁, hv₀₂, hv₁₂, hall3, hadj20, hadj21, houter_all, _, hd2, _⟩ :=
    card_three_geom h2 hcard M d_out
  let v₀ := d_out.fst; let v₁ := d_out.snd
  let d₂ := (M.facePerm ^ 2) d_out; let v₂ := d₂.fst
  let P : Fin 3 → V → Option V := fun k v ↦
    if v = v₂ then match k with | 0 => some v₀ | 1 => some v₁ | 2 => none else none
  have hstep_eq : ∀ {k a b}, P k a = some b →
      a = v₂ ∧ ((k = 0 ∧ b = v₀) ∨ (k = 1 ∧ b = v₁)) := by
    intro k a b hab; dsimp [P] at hab; split_ifs at hab with ha
    fin_cases k
    · simp only [Option.some.injEq] at hab; exact ⟨ha, Or.inl ⟨rfl, hab.symm⟩⟩
    · simp only [Option.some.injEq] at hab; exact ⟨ha, Or.inr ⟨rfl, hab.symm⟩⟩
    · simp only [reduceCtorEq] at hab
  refine ⟨{
    parent := P
    adj_parent := fun k v p hp ↦ by
      obtain ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hstep_eq hp; exacts [hadj20, hadj21]
    parent_zero_none := fun k ↦ by dsimp [P]; split_ifs with h; exacts [(hv₀₂ h).elim, rfl]
    parent_one_none := fun k ↦ by dsimp [P]; split_ifs with h; exacts [(hv₁₂ h).elim, rfl]
    parent_target_fst := fun k v hp ↦ by
      obtain ⟨_, ⟨rfl, _⟩ | ⟨_, h10⟩⟩ := hstep_eq hp; exacts [rfl, (hv₀₁ h10).elim]
    parent_target_snd := fun k v hp ↦ by
      obtain ⟨_, ⟨_, h01⟩ | ⟨rfl, _⟩⟩ := hstep_eq hp; exacts [(hv₀₁ h01.symm).elim, rfl]
    parent_zero_some := fun v h0 h1 ↦ by
      rcases hall3 v with rfl | rfl | rfl
      exacts [(h0 rfl).elim, (h1 rfl).elim, by simp [P]; rfl]
    parent_one_some := fun v h0 h1 ↦ by
      rcases hall3 v with rfl | rfl | rfl
      exacts [(h0 rfl).elim, (h1 rfl).elim, by simp [P]; rfl]
    parent_two_none_iff := fun v ↦
      ⟨fun _ ↦ houter_all v, fun _ ↦ by dsimp [P]; split_ifs <;> rfl⟩
    edge_disjoint := fun hkne hp₁ hp₂ heq ↦ by
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep_eq hp₁ <;>
        obtain ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep_eq hp₂
      · exact hkne rfl
      · rcases Sym2.eq_iff.mp heq with ⟨_, h01⟩ | ⟨h21, _⟩; exacts [hv₀₁ h01, hv₁₂ h21.symm]
      · rcases Sym2.eq_iff.mp heq with ⟨_, h10⟩ | ⟨h20, _⟩; exacts [hv₀₁ h10.symm, hv₀₂ h20.symm]
      · exact hkne rfl
    edge_covered := fun u w huw hne ↦ by
      have hp0 : P 0 v₂ = some v₀ := by
        dsimp only [P]; split_ifs with h <;> [rfl; exact (h rfl).elim]
      have hp1 : P 1 v₂ = some v₁ := by
        dsimp only [P]; split_ifs with h <;> [rfl; exact (h rfl).elim]
      rcases hall3 u with rfl | rfl | rfl <;> rcases hall3 w with rfl | rfl | rfl
      exacts [(huw.ne rfl).elim, (hne rfl).elim, ⟨0, Or.inr hp0⟩,
        (hne Sym2.eq_swap).elim, (huw.ne rfl).elim, ⟨1, Or.inr hp1⟩,
        ⟨0, Or.inl hp0⟩, ⟨1, Or.inl hp1⟩, (huw.ne rfl).elim]
    acyclic := fun k ↦ ⟨fun x h ↦ by
      obtain ⟨y, hxy, hy⟩ := Relation.TransGen.head'_iff.mp h
      obtain ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hstep_eq hxy
      · rcases Relation.ReflTransGen.cases_head hy with hxx | ⟨z, hyz, _⟩
        exacts [hv₀₂ hxx, hv₀₂ (hstep_eq hyz).1]
      · rcases Relation.ReflTransGen.cases_head hy with hxx | ⟨z, hyz, _⟩
        exacts [hv₁₂ hxx, hv₁₂ (hstep_eq hyz).1]⟩
    local_rot_inner := fun v hno ↦ (hno (houter_all v)).elim
    local_rot_outer := fun v d_v hsf hfst hv0 hv1 p₀ p₁ hp₀ hp₁ ↦ by
      rcases hall3 v with rfl | rfl | rfl
      · exact (hv0 rfl).elim
      · exact (hv1 rfl).elim
      · have hd_v : d_v = d₂ :=
          M.eq_of_sameFace_of_fst_eq h2 (hsf.symm.trans ⟨2, rfl⟩) hfst
        subst hd_v
        obtain ⟨_, ⟨_, rfl⟩ | ⟨_, _⟩⟩ := hstep_eq hp₀
        · obtain ⟨_, ⟨_, _⟩ | ⟨_, rfl⟩⟩ := hstep_eq hp₁
          · contradiction
          · have h20 : (⟨(v₂, v₀), hadj20⟩ : G.Dart) = d₂ :=
              SimpleGraph.Dart.ext _ _ (Prod.ext rfl hd2.2.symm)
            let d21 : G.Dart := ⟨(v₂, v₁), hadj21⟩
            have hrot_swap : ∀ a b : G.Dart, a.fst = v₂ → b.fst = v₂ → a.snd ≠ b.snd →
                M.rot a = b := fun a b ha hb hne_ab ↦ by
              have hne_fix : M.rot a ≠ a := fun hfix ↦ by
                obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq a b (ha.trans hb.symm)).exists_nat_pow_eq
                have hfn : ∀ t : ℕ, (M.rot ^ t) a = a := fun t ↦ by
                  induction t with
                  | zero => rfl
                  | succ t ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
                rw [hfn n] at hn; exact hne_ab (congrArg (fun d : G.Dart ↦ d.snd) hn)
              have hfst_r : (M.rot a).fst = v₂ := (M.rot_fst a).trans ha
              have hsnd_r : (M.rot a).snd = b.snd := by
                have hadj_r : G.Adj v₂ (M.rot a).snd := hfst_r ▸ (M.rot a).adj
                rcases hall3 (M.rot a).snd with h | h | h
                · by_cases h0 : a.snd = v₀
                  · exact absurd (SimpleGraph.Dart.ext _ _
                      (Prod.ext (hfst_r.trans ha.symm) (h.trans h0.symm))) hne_fix
                  · rcases hall3 a.snd with ha0 | ha1 | ha2
                    · exact (h0 ha0).elim
                    · rcases hall3 b.snd with hb0 | hb1 | hb2
                      · exact h.trans hb0.symm
                      · exact (hne_ab (ha1.trans hb1.symm)).elim
                      · exact ((hb ▸ b.adj).ne' hb2).elim
                    · exact ((ha ▸ a.adj).ne' ha2).elim
                · by_cases h1 : a.snd = v₁
                  · exact absurd (SimpleGraph.Dart.ext _ _
                      (Prod.ext (hfst_r.trans ha.symm) (h.trans h1.symm))) hne_fix
                  · rcases hall3 a.snd with ha0 | ha1 | ha2
                    · rcases hall3 b.snd with hb0 | hb1 | hb2
                      · exact (hne_ab (ha0.trans hb0.symm)).elim
                      · exact h.trans hb1.symm
                      · exact ((hb ▸ b.adj).ne' hb2).elim
                    · exact (h1 ha1).elim
                    · exact ((ha ▸ a.adj).ne' ha2).elim
                · exact (hadj_r.ne' h).elim
              exact SimpleGraph.Dart.ext _ _ (Prod.ext (hfst_r.trans hb.symm) hsnd_r)
            have hrot_d2 : M.rot d₂ = d21 := hrot_swap d₂ d21 hd2.1 rfl (hd2.2.symm ▸ hv₀₁)
            have hrot_d21 : M.rot d21 = d₂ := hrot_swap d21 d₂ rfl hd2.1 (hd2.2.symm ▸ hv₀₁.symm)
            have hper2 : (M.rot ^ 2) d₂ = d₂ := by rw [pow_two, Perm.mul_apply, hrot_d2, hrot_d21]
            have hmin2 : ∀ t : ℕ, 0 < t → t < 2 → (M.rot ^ t) d₂ ≠ d₂ := fun t ht1 ht2 ↦ by
              obtain rfl : t = 1 := by omega
              rw [pow_one, hrot_d2]
              exact fun hEq ↦ hv₀₁ (hd2.2.symm.trans (congrArg (fun d : G.Dart ↦ d.snd) hEq).symm)
            have hint : permIntervalLt M.rot d₂ ⟨(v₂, v₀), hadj20⟩ d21 :=
              ⟨0, 1, 2, by omega, by omega, by rw [pow_zero, Perm.one_apply, h20],
                by rw [pow_one, hrot_d2], hper2, hmin2⟩
            refine ⟨hint, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
            · obtain ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ := hstep_eq hw
              · contradiction
              · contradiction
            · obtain ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ := hstep_eq hw
              exacts [(hv₀₂ h.symm).elim, (hv₁₂ h.symm).elim]
            · obtain ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ := hstep_eq hw
              exacts [(hv₀₂ h.symm).elim, (hv₁₂ h.symm).elim]
        · contradiction }⟩

/-- Base case (`|V| = 3`) for near-triangulation realizers: every `2`-connected `PlanarMap` with
`Nat.card V = 3` admits an `IsNearTriRealizer`. -/
theorem nearTriRealizer_card_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard : Nat.card V = 3) (M : PlanarMap G) (d_out : G.Dart) :
    ∃ R : Fin 3 → V → V → Prop, IsNearTriRealizer M d_out R := by
  classical
  obtain ⟨hv₀₁, hv₀₂, hv₁₂, hall3, _, _, _, hd1, hd2, hfaces⟩ := card_three_geom h2 hcard M d_out
  let v₀ := d_out.fst; let v₁ := d_out.snd
  let d₁ := M.facePerm d_out; let d₂ := (M.facePerm ^ 2) d_out; let v₂ := d₂.fst
  let idx : V → Fin 3 := fun v ↦ if v = v₀ then 0 else if v = v₁ then 1 else 2
  have hidx0 : idx d_out.fst = 0 := by
    dsimp only [idx]; split_ifs with h <;> first | rfl | exact (h rfl).elim
  have hidx1 : idx d_out.snd = 1 := by
    dsimp only [idx]
    split_ifs with h0 h1 <;> first | exact (hv₀₁ h0.symm).elim | rfl | exact (h1 rfl).elim
  have hidx2 : idx ((M.facePerm ^ 2) d_out).fst = 2 := by
    dsimp only [idx]
    split_ifs with h0 h1 <;> first | exact (hv₀₂ h0.symm).elim | exact (hv₁₂ h1.symm).elim | rfl
  have hidx_inj : Function.Injective idx := fun x y hxy ↦ by
    rcases hall3 x with rfl | rfl | rfl <;> rcases hall3 y with rfl | rfl | rfl <;>
      simp only [hidx0, hidx1, hidx2] at hxy <;> first | rfl | cases hxy
  let r : Fin 3 → Fin 3 → ℕ
    | 0 => ![2, 0, 1] | 1 => ![0, 2, 1] | 2 => ![1, 0, 2]
  let R : Fin 3 → V → V → Prop := fun k x y ↦ r k (idx x) ≤ r k (idx y)
  refine ⟨R,
    { lin := fun k ↦ isLinearOrder_comap
        (isLinearOrder_of_lt_map (r k) (by fin_cases k <;> decide)) idx hidx_inj
      vv := fun u v huv ↦ by
        have hdec : ∀ a b : Fin 3, a ≠ b → ∃ k : Fin 3, r k b < r k a := by decide
        obtain ⟨k, hk⟩ := hdec (idx u) (idx v) (mt (fun h ↦ hidx_inj h) huv)
        exact ⟨k, hk.le, hk.not_ge⟩
      ev := fun u w v hadj hvu hvw ↦ by
        have hdec : ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b →
            ∃ k : Fin 3, r k a < r k c ∧ r k b < r k c := by decide
        obtain ⟨k, h1, h2⟩ := hdec (idx u) (idx w) (idx v)
          (mt (fun h ↦ hidx_inj h) hadj.ne)
          (mt (fun h ↦ hidx_inj h) hvu) (mt (fun h ↦ hidx_inj h) hvw)
        exact ⟨k, h1.le, h1.not_ge, h2.le, h2.not_ge⟩
      min_R0 := fun z ↦ by
        change r 0 (idx v₁) ≤ r 0 (idx z); rw [hidx1]
        rcases hall3 z with rfl | rfl | rfl <;> [rw [hidx0]; rw [hidx1]; rw [hidx2]] <;> decide
      max_R0 := fun z ↦ by
        change r 0 (idx z) ≤ r 0 (idx v₀); rw [hidx0]
        rcases hall3 z with rfl | rfl | rfl <;> [rw [hidx0]; rw [hidx1]; rw [hidx2]] <;> decide
      min_R1 := fun z ↦ by
        change r 1 (idx v₀) ≤ r 1 (idx z); rw [hidx0]
        rcases hall3 z with rfl | rfl | rfl <;> [rw [hidx0]; rw [hidx1]; rw [hidx2]] <;> decide
      max_R1 := fun z ↦ by
        change r 1 (idx z) ≤ r 1 (idx v₁); rw [hidx1]
        rcases hall3 z with rfl | rfl | rfl <;> [rw [hidx0]; rw [hidx1]; rw [hidx2]] <;> decide
      min_R2 := ⟨by change r 2 (idx v₁) ≤ r 2 (idx v₀); rw [hidx1, hidx0]; decide,
        fun z hz1 hz0 ↦ by
          rcases hall3 z with rfl | rfl | rfl
          exacts [(hz0 rfl).elim, (hz1 rfl).elim, by
            change r 2 (idx v₀) ≤ r 2 (idx ((M.facePerm ^ 2) d_out).fst)
            rw [hidx0, hidx2]; decide]⟩
      outer_mono := fun d hd hne ↦ by
        rcases hfaces d hd with rfl | rfl | rfl
        · exact (hne rfl).elim
        · change r 0 (idx d₁.fst) ≤ r 0 (idx d₁.snd) ∧ r 1 (idx d₁.snd) ≤ r 1 (idx d₁.fst)
          rw [hd1.1, hd1.2, hidx1, hidx2]; decide
        · change r 0 (idx d₂.fst) ≤ r 0 (idx d₂.snd) ∧ r 1 (idx d₂.snd) ≤ r 1 (idx d₂.fst)
          rw [hd2.1, hd2.2, hidx2, hidx0]; decide
      outer_cov := fun d hd hne z hz1 hz2 ↦ by
        rcases hfaces d hd with rfl | rfl | rfl
        · exact (hne rfl).elim
        · rcases hall3 z with rfl | rfl | rfl
          exacts [Or.inl (by
            change r 0 (idx d₁.snd) ≤ r 0 (idx v₀) ∧ ¬ r 0 (idx v₀) ≤ r 0 (idx d₁.snd)
            rw [hd1.2, hidx2, hidx0]; decide), (hz1 hd1.1.symm).elim, (hz2 hd1.2.symm).elim]
        · rcases hall3 z with rfl | rfl | rfl
          exacts [(hz2 hd2.2.symm).elim, Or.inr (by
            change r 1 (idx d₂.fst) ≤ r 1 (idx v₁) ∧ ¬ r 1 (idx v₁) ≤ r 1 (idx d₂.fst)
            rw [hd2.1, hidx2, hidx1]; decide), (hz1 hd2.1.symm).elim] }⟩

end BaseCaseThree

/-! ### 3. Outer-Vertex Deletion Shelling Steps -/

section DeleteVertexShelling

/-- Outer-vertex deletion step for Schnyder woods: lifts a `SchnyderWood` from
`M.deleteVertex h2 d_prev.fst` (with `d_prev = M.facePerm⁻¹ d_out`) back to `(M, d_out)` whenever
the outer face is chordless. -/
theorem schnyderWood_nearTri_deleteVertex_step {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard4 : 4 ≤ Nat.card V) (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d)
    (hnochord : ∀ a b : G.Dart, M.SameFace d_out a → M.SameFace d_out b →
      ∀ e : G.Dart, e.fst = a.fst → e.snd = b.fst →
        M.SameFace d_out e ∨ M.SameFace d_out e.symm)
    (ih :
      let d_prev := M.facePerm⁻¹ d_out
      let v₂ := d_prev.fst
      let M' := M.deleteVertex h2 v₂
      let hdisj := M.facePerm_disjoint_of_fst_eq h2 (e := d_prev) rfl
      let d_out' := dartLiftCompl v₂ (M.facePerm d_prev) hdisj.1 hdisj.2
      Nonempty (SchnyderWood M' d_out')) :
    Nonempty (SchnyderWood M d_out) := by
  classical
  let _ := Fintype.ofFinite V; let _ : Finite G.Dart := M.finite_dart
  let d_prev := M.facePerm⁻¹ d_out; let v₂ := d_prev.fst; let M' := M.deleteVertex h2 v₂
  let hdisj := M.facePerm_disjoint_of_fst_eq h2 (e := d_prev) rfl
  let d_out' := dartLiftCompl v₂ (M.facePerm d_prev) hdisj.1 hdisj.2
  have _ := deleteVertex_outer_isVertexConnected_two h2 hcard4 M d_out htri hnochord
  obtain ⟨_, _, houter', _⟩ := deleteVertex_outer_char h2 M d_out htri
  obtain ⟨W'⟩ := ih; obtain ⟨g⟩ := exists_deleteVertexShellGeom h2 M d_out htri hnochord
  let d_prev2 := (M.facePerm ^ (g.m - 2)) d_out
  let v₀ := d_out.fst; let v₁ := d_out.snd; let v₃ := d_prev2.fst
  let w : ℕ → V := fun i ↦ ((M.rot ^ i) d_prev).snd
  have hd_out'_fst : d_out'.fst = ⟨v₀, g.hv₀₂⟩ :=
    Subtype.ext (by change (M.facePerm d_prev).fst = v₀; rw [g.hfp_prev])
  have hd_out'_snd : d_out'.snd = ⟨v₁, g.hv₁₂⟩ :=
    Subtype.ext (by change (M.facePerm d_prev).snd = v₁; rw [g.hfp_prev])
  let v₀' : ({v₂}ᶜ : Set V) := d_out'.fst; let v₁' : ({v₂}ᶜ : Set V) := d_out'.snd
  have hv₀'_val : v₀'.1 = v₀ := congrArg Subtype.val hd_out'_fst
  have hv₁'_val : v₁'.1 = v₁ := congrArg Subtype.val hd_out'_snd
  let P : Fin 3 → V → Option V := fun k v ↦
    if hv : v = v₂ then match k with | 0 => some v₀ | 1 => some v₃ | 2 => none
    else if k = 2 ∧ ¬ onOuter M d_out v ∧ G.Adj v₂ v then some v₂
    else (W'.parent k ⟨v, hv⟩).map Subtype.val
  have hP_inner : ∀ {v : V} (hv : v ≠ v₂),
      ¬ onOuter M d_out v ∧ G.Adj v₂ v → P 2 v = some v₂ := fun hv h2c ↦ by simp [P, hv, h2c]
  have hP_other : ∀ (k : Fin 3) {v : V} (hv : v ≠ v₂),
      ¬ (k = 2 ∧ ¬ onOuter M d_out v ∧ G.Adj v₂ v) →
      P k v = (W'.parent k ⟨v, hv⟩).map Subtype.val := fun k v hv h2c ↦ by simp [P, hv, h2c]
  have hadj_P : ∀ k v p, P k v = some p → G.Adj v p := fun k v p hp ↦ by
    by_cases hv : v = v₂
    · subst hv; simp only [P, ↓reduceDIte] at hp; fin_cases k
      · simp only [Option.some.injEq] at hp; subst hp; exact g.hadj20
      · simp only [Option.some.injEq] at hp; subst hp; exact g.hadj23
      · simp only [reduceCtorEq] at hp
    · by_cases h2c : k = 2 ∧ ¬ onOuter M d_out v ∧ G.Adj v₂ v
      · rcases h2c with ⟨rfl, hno, hadj⟩
        rw [hP_inner hv ⟨hno, hadj⟩, Option.some.injEq] at hp; subst hp; exact hadj.symm
      · rw [hP_other k hv h2c] at hp
        obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hp
        exact W'.adj_parent k ⟨v, hv⟩ p' hp'
  have hP_v0_none : ∀ k, P k v₀ = none := fun k ↦ by
    rw [hP_other k g.hv₀₂ (fun h ↦ h.2.1 (onOuter_fst M d_out)), ← hd_out'_fst,
      W'.parent_zero_none k, Option.map_none]
  have hP_v1_none : ∀ k, P k v₁ = none := fun k ↦ by
    rw [hP_other k g.hv₁₂ (fun h ↦ h.2.1 (onOuter_snd M d_out)), ← hd_out'_snd,
      W'.parent_one_none k, Option.map_none]
  have hP_target_fst : ∀ k v, P k v = some v₀ → k = 0 := fun k v hp ↦ by
    by_cases hv : v = v₂
    · subst hv; simp only [P, ↓reduceDIte] at hp; fin_cases k
      exacts [rfl, (g.hv₃₀ (Option.some.inj hp)).elim, by simp only [reduceCtorEq] at hp]
    · by_cases h2c : k = 2 ∧ ¬ onOuter M d_out v ∧ G.Adj v₂ v
      · rcases h2c with ⟨rfl, hno, hadj⟩
        rw [hP_inner hv ⟨hno, hadj⟩, Option.some.injEq] at hp; exact (g.hv₀₂ hp.symm).elim
      · rw [hP_other k hv h2c] at hp
        obtain ⟨p', hp', hpeq⟩ := Option.map_eq_some_iff.mp hp
        rw [show p' = v₀' from Subtype.ext (hpeq.trans hv₀'_val.symm)] at hp'
        exact W'.parent_target_fst k ⟨v, hv⟩ hp'
  have hP_target_snd : ∀ k v, P k v = some v₁ → k = 1 := fun k v hp ↦ by
    by_cases hv : v = v₂
    · subst hv; simp only [P, ↓reduceDIte] at hp; fin_cases k
      exacts [(g.hv₀₁ (Option.some.inj hp)).elim, rfl, by simp only [reduceCtorEq] at hp]
    · by_cases h2c : k = 2 ∧ ¬ onOuter M d_out v ∧ G.Adj v₂ v
      · rcases h2c with ⟨rfl, hno, hadj⟩
        rw [hP_inner hv ⟨hno, hadj⟩, Option.some.injEq] at hp; exact (g.hv₁₂ hp.symm).elim
      · rw [hP_other k hv h2c] at hp
        obtain ⟨p', hp', hpeq⟩ := Option.map_eq_some_iff.mp hp
        rw [show p' = v₁' from Subtype.ext (hpeq.trans hv₁'_val.symm)] at hp'
        exact W'.parent_target_snd k ⟨v, hv⟩ hp'
  have hP_disjoint : ∀ {k₁ k₂ : Fin 3} {u₁ w₁ u₂ w₂ : V},
      k₁ ≠ k₂ → P k₁ u₁ = some w₁ → P k₂ u₂ = some w₂ → s(u₁, w₁) ≠ s(u₂, w₂) := by
    intro k₁ k₂ u₁ w₁ u₂ w₂ hkne hp₁ hp₂ heq
    have hcase : ∀ {a b : Fin 3} {xa ya xb yb : V}, a ≠ b →
        P a xa = some ya → P b xb = some yb → s(xa, ya) = s(xb, yb) →
        xa = v₂ → xb ≠ v₂ → False := fun {a b xa ya xb yb} hab hpa hpb he hxa hxb ↦ by
      subst hxa; simp only [P, ↓reduceDIte] at hpa
      have hy_eq : ya = v₀ ∨ ya = v₃ := by
        fin_cases a
        · simp only [Option.some.injEq] at hpa; exact Or.inl hpa.symm
        · simp only [Option.some.injEq] at hpa; exact Or.inr hpa.symm
        · simp only [reduceCtorEq] at hpa
      rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hxb h1.symm
      · have hxb_eq : xb = ya := h2.symm
        have hyb_eq : yb = v₂ := h1.symm
        subst hxb_eq; subst hyb_eq
        by_cases h2c : b = 2 ∧ ¬ onOuter M d_out xb ∧ G.Adj v₂ xb
        · rcases h2c with ⟨_, hno, _⟩
          rcases hy_eq with rfl | rfl
          exacts [hno (onOuter_fst M d_out),
            hno ⟨d_prev2, ⟨((g.m - 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩, rfl⟩]
        · rw [hP_other b hxb h2c] at hpb
          obtain ⟨p', _, hp'⟩ := Option.map_eq_some_iff.mp hpb; exact p'.2 hp'
    by_cases hu1 : u₁ = v₂ <;> by_cases hu2 : u₂ = v₂
    · subst hu1; subst hu2; simp only [P, ↓reduceDIte] at hp₁ hp₂
      have h_pair : ∀ {a b : Fin 3} {ya yb : V}, a ≠ b →
          (match a with | 0 => some v₀ | 1 => some v₃ | 2 => none) = some ya →
          (match b with | 0 => some v₀ | 1 => some v₃ | 2 => none) = some yb →
          s(v₂, ya) = s(v₂, yb) → False := fun {a b ya yb} hab ha hb hes ↦ by
        rcases Sym2.eq_iff.mp hes with ⟨_, hy⟩ | ⟨_, h2⟩
        · fin_cases a <;> fin_cases b <;>
            simp only [ne_eq, not_true_eq_false, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
              Option.some.injEq, reduceCtorEq] at hab ha hb
          exacts [g.hv₃₀ (hb.trans (hy.symm.trans ha.symm)),
            g.hv₃₀ (ha.trans (hy.trans hb.symm))]
        · fin_cases a <;> simp only [Option.some.injEq, reduceCtorEq] at ha
          exacts [g.hv₀₂ (ha.trans h2), g.hv₃₂ (ha.trans h2)]
      exact h_pair hkne hp₁ hp₂ heq
    · exact hcase hkne hp₁ hp₂ heq hu1 hu2
    · exact hcase hkne.symm hp₂ hp₁ heq.symm hu2 hu1
    · by_cases h2c1 : k₁ = 2 ∧ ¬ onOuter M d_out u₁ ∧ G.Adj v₂ u₁
      · rcases h2c1 with ⟨rfl, hno1, hadj1⟩
        rw [hP_inner hu1 ⟨hno1, hadj1⟩, Option.some.injEq] at hp₁; subst hp₁
        by_cases h2c2 : k₂ = 2 ∧ ¬ onOuter M d_out u₂ ∧ G.Adj v₂ u₂
        · exact hkne h2c2.1.symm
        · rw [hP_other k₂ hu2 h2c2] at hp₂
          obtain ⟨p', _, hpeq⟩ := Option.map_eq_some_iff.mp hp₂
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
          exacts [p'.2 (hpeq.trans h.symm), hu2 h.symm]
      · by_cases h2c2 : k₂ = 2 ∧ ¬ onOuter M d_out u₂ ∧ G.Adj v₂ u₂
        · rcases h2c2 with ⟨rfl, hno2, hadj2⟩
          rw [hP_inner hu2 ⟨hno2, hadj2⟩, Option.some.injEq] at hp₂; subst hp₂
          rw [hP_other k₁ hu1 h2c1] at hp₁
          obtain ⟨p', _, hpeq⟩ := Option.map_eq_some_iff.mp hp₁
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          exacts [p'.2 (hpeq.trans h), hu1 h]
        · rw [hP_other k₁ hu1 h2c1] at hp₁; rw [hP_other k₂ hu2 h2c2] at hp₂
          obtain ⟨p₁, hp₁', h1eq⟩ := Option.map_eq_some_iff.mp hp₁
          obtain ⟨p₂, hp₂', h2eq⟩ := Option.map_eq_some_iff.mp hp₂
          have heq' : s((⟨u₁, hu1⟩ : ({v₂}ᶜ : Set V)), p₁) = s(⟨u₂, hu2⟩, p₂) := by
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            exacts [Sym2.eq_iff.mpr
                (Or.inl ⟨Subtype.ext h1, Subtype.ext (h1eq.trans (h2.trans h2eq.symm))⟩),
              Sym2.eq_iff.mpr
                (Or.inr ⟨Subtype.ext (h1.trans h2eq.symm), Subtype.ext (h1eq.trans h2)⟩)]
          exact W'.edge_disjoint hkne hp₁' hp₂' heq'
  have hw_dart_eq : ∀ {i : ℕ} {d : G.Dart},
      d.fst = w i → d.snd = v₂ → d = ((M.rot ^ i) d_prev).symm := fun {i d} hf hs ↦
    SimpleGraph.Dart.ext _ _ (Prod.ext hf (hs.trans (g.hrot_fst i).symm))
  have hin_lift : ∀ {k : Fin 3} {u v : V} (hv : v ≠ v₂) (hu : u ≠ v₂)
      (_ : ¬ (k = 2 ∧ ¬ onOuter M d_out u ∧ G.Adj v₂ u)) (huv : P k u = some v),
      ∃ hq : W'.parent k ⟨u, hu⟩ = some ⟨v, hv⟩,
        (⟨(v, u), (hadj_P k u v huv).symm⟩ : G.Dart) =
          dartInclCompl v₂ ⟨(⟨v, hv⟩, ⟨u, hu⟩),
            (W'.adj_parent k ⟨u, hu⟩ ⟨v, hv⟩ hq).symm⟩ := by
    intro k u v hv hu hnot huv
    have huv' := huv; rw [hP_other k hu hnot] at huv'
    obtain ⟨q', hq', hq_eq⟩ := Option.map_eq_some_iff.mp huv'
    obtain rfl : q' = ⟨v, hv⟩ := Subtype.ext hq_eq
    exact ⟨hq', rfl⟩
  have hlocal_rot_inner : ∀ (v : V) (hnout : ¬ onOuter M d_out v)
      (p₀ p₁ p₂ : V) (hp₀ : P 0 v = some p₀) (hp₁ : P 1 v = some p₁) (hp₂ : P 2 v = some p₂),
      let d₀ : G.Dart := ⟨(v, p₀), hadj_P 0 v p₀ hp₀⟩
      let d₁ : G.Dart := ⟨(v, p₁), hadj_P 1 v p₁ hp₁⟩
      let d₂ : G.Dart := ⟨(v, p₂), hadj_P 2 v p₂ hp₂⟩
      permCyclicOrder M.rot d₀ d₁ d₂ ∧
      (∀ u (hu : P 2 u = some v),
        permCyclicOrder M.rot d₀ ⟨(v, u), (hadj_P 2 u v hu).symm⟩ d₁) ∧
      (∀ u (hu : P 0 u = some v),
        permCyclicOrder M.rot d₁ ⟨(v, u), (hadj_P 0 u v hu).symm⟩ d₂) ∧
      (∀ u (hu : P 1 u = some v),
        permCyclicOrder M.rot d₂ ⟨(v, u), (hadj_P 1 u v hu).symm⟩ d₀) := by
    intro v hnout p₀ p₁ p₂ hp₀ hp₁ hp₂ d₀ d₁ d₂
    have hv2 : v ≠ v₂ := fun h ↦
      hnout (h ▸ ⟨d_prev, ⟨((g.m - 1 : ℕ) : ℤ), by rw [zpow_natCast, g.hd_prev_eq]⟩, rfl⟩)
    rw [hP_other 0 hv2 (by simp)] at hp₀; rw [hP_other 1 hv2 (by simp)] at hp₁
    obtain ⟨p₀', hp₀', hp₀_eq⟩ := Option.map_eq_some_iff.mp hp₀
    obtain ⟨p₁', hp₁', hp₁_eq⟩ := Option.map_eq_some_iff.mp hp₁
    let d₀' : (G.induce ({v₂}ᶜ : Set V)).Dart := ⟨(⟨v, hv2⟩, p₀'), W'.adj_parent 0 _ p₀' hp₀'⟩
    let d₁' : (G.induce ({v₂}ᶜ : Set V)).Dart := ⟨(⟨v, hv2⟩, p₁'), W'.adj_parent 1 _ p₁' hp₁'⟩
    have hd₀_eq : d₀ = dartInclCompl v₂ d₀' := SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₀_eq.symm)
    have hd₁_eq : d₁ = dartInclCompl v₂ d₁' := SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₁_eq.symm)
    by_cases hadj2 : G.Adj v₂ v
    · rw [hP_inner hv2 ⟨hnout, hadj2⟩, Option.some.injEq] at hp₂
      obtain ⟨i, hi, hei⟩ := g.hrot_surj ⟨(v₂, v), hadj2⟩ rfl
      have hwi : w i = v := congrArg (fun d : G.Dart ↦ d.snd) hei
      have hi0 : 0 < i := Nat.pos_of_ne_zero fun h ↦ by
        subst h; exact hnout (by rw [← hwi, show w 0 = v₀ from g.hw0]; exact onOuter_fst M d_out)
      have hi1 : i + 1 < g.deg := by
        have hdeg2 := g.hdeg_ge2; by_contra hge; have hil : i = g.deg - 1 := by omega
        subst hil; apply hnout; rw [← hwi, show w (g.deg - 1) = v₃ from g.hw_last]
        exact ⟨d_prev2, ⟨((g.m - 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩, rfl⟩
      have hd₂_eq : d₂ = ((M.rot ^ i) d_prev).symm := hw_dart_eq hwi.symm hp₂.symm
      set g_prev := M.facePerm ((M.rot ^ i) d_prev)
      let d_v' := dartLiftCompl v₂ g_prev
        ((g.hrot_ei_symm_succ i hi0 hi).2.1.symm ▸ g.hw_ne2 i)
        ((g.hrot_ei_symm_succ i hi0 hi).2.2.symm ▸ g.hw_ne2 (i - 1))
      have hgprev_sf : M'.SameFace d_out' d_v' :=
        (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d_v').mpr
          ⟨(M.rot ^ i) d_prev, g.hrot_fst i,
            M.sameFace_symm ⟨1, by rw [zpow_one, dartInclCompl_dartLiftCompl]⟩⟩
      have hd_v'_fst : d_v'.fst = ⟨v, hv2⟩ :=
        Subtype.ext ((g.hrot_ei_symm_succ i hi0 hi).2.1.trans hwi)
      have hv_ne0' : (⟨v, hv2⟩ : ({v₂}ᶜ : Set V)) ≠ v₀' := fun h ↦
        hnout (by
          rw [show v = v₀ from (congrArg Subtype.val h).trans hv₀'_val]; exact onOuter_fst M d_out)
      have hv_ne1' : (⟨v, hv2⟩ : ({v₂}ᶜ : Set V)) ≠ v₁' := fun h ↦
        hnout (by
          rw [show v = v₁ from (congrArg Subtype.val h).trans hv₁'_val]; exact onOuter_snd M d_out)
      obtain ⟨hlot_01, hlot_2, hlot_0, hlot_1⟩ :=
        W'.local_rot_outer ⟨v, hv2⟩ d_v' hgprev_sf hd_v'_fst hv_ne0' hv_ne1' p₀' p₁' hp₀' hp₁'
      obtain ⟨p', p, ι, hp'_pos, _, hper', hmin', hsurj', hper, hmin, hmono, hlt, hpow⟩ :=
        deleteVertex_rot_lift_cycle h2 M v₂ d_v'
      have hrot_d2 : M.rot d₂ = dartInclCompl v₂ d_v' := by
        rw [hd₂_eq, dartInclCompl_dartLiftCompl]; exact (g.hrot_ei_symm_succ i hi0 hi).1
      have hd₂_pow : (M.rot ^ (p - 1)) (dartInclCompl v₂ d_v') = d₂ := by
        apply M.rot.injective
        rw [← Perm.mul_apply, ← pow_succ', show p - 1 + 1 = p by omega, hper, hrot_d2]
      have hι_lt_pm1 : ∀ j, j < p' → ι j < p - 1 := fun j hj ↦ by
        have h1 : ι j < p := hlt j hj; by_contra hge; have hEq : ι j = p - 1 := by omega
        exact ((M'.rot ^ j) d_v').snd.2 (by
          change (dartInclCompl v₂ ((M'.rot ^ j) d_v')).snd = v₂
          have hdart : dartInclCompl v₂ ((M'.rot ^ j) d_v') = d₂ :=
            (hpow j hj).symm.trans (hEq ▸ hd₂_pow)
          rw [hdart, hd₂_eq]; exact g.hrot_fst i)
      have hint_M : ∀ a' b' : (G.induce ({v₂}ᶜ : Set V)).Dart, permIntervalLt M'.rot d_v' a' b' →
          permIntervalLt M.rot (dartInclCompl v₂ d_v')
            (dartInclCompl v₂ a') (dartInclCompl v₂ b') := fun _ _ ↦
        permIntervalLt_of_mono_index ι hp'_pos hper' hmin' hper hmin hmono hlt hpow
      have hilt_to_pm1 : ∀ a' : (G.induce ({v₂}ᶜ : Set V)).Dart, a'.fst = ⟨v, hv2⟩ →
          permIntervalLt M.rot (dartInclCompl v₂ d_v') (dartInclCompl v₂ a') d₂ := fun a' ha' ↦ by
        obtain ⟨j, hj, rfl⟩ := hsurj' a' (ha'.trans hd_v'_fst.symm)
        exact ⟨ι j, p - 1, p, hι_lt_pm1 j hj, by omega, hpow j hj, hd₂_pow, hper, hmin⟩
      have hd₀_M : permIntervalLt M.rot (dartInclCompl v₂ d_v') d₀ d₁ :=
        hd₀_eq ▸ hd₁_eq ▸ hint_M d₀' d₁' hlot_01
      have hd₁_M : permIntervalLt M.rot (dartInclCompl v₂ d_v') d₁ d₂ :=
        hd₁_eq ▸ hilt_to_pm1 d₁' rfl
      refine ⟨hd₀_M.cyclicOrder hd₁_M, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · have hu2 : u ≠ v₂ := fun h ↦ by subst h; simp only [P, ↓reduceDIte] at hu; contradiction
        have hnot2 : ¬ (2 = (2 : Fin 3) ∧ ¬ onOuter M d_out u ∧ G.Adj v₂ u) := by
          rintro ⟨_, hno, ha⟩
          rw [hP_inner hu2 ⟨hno, ha⟩, Option.some.injEq] at hu; exact hv2 hu.symm
        obtain ⟨hq', hdu_eq⟩ := hin_lift hv2 hu2 hnot2 hu; have h2u := hlot_2 ⟨u, hu2⟩ hq'
        rw [hdu_eq]; exact (hd₀_eq ▸ hint_M d₀' _ h2u.1).cyclicOrder (hd₁_eq ▸ hint_M _ d₁' h2u.2)
      · have hu2 : u ≠ v₂ := fun h ↦ by
          subst h; simp only [P, ↓reduceDIte, Option.some.injEq] at hu
          exact absurd (g.hw_inj 0 i g.hdeg_pos hi (g.hw0.trans (hu.trans hwi.symm))) (by omega)
        obtain ⟨hq', hdu_eq⟩ := hin_lift hv2 hu2 (by simp) hu; rw [hdu_eq]
        exact (hd₁_eq ▸ hint_M d₁' _ (hlot_0 ⟨u, hu2⟩ hq')).cyclicOrder (hilt_to_pm1 _ rfl)
      · have hu2 : u ≠ v₂ := fun h ↦ by
          subst h; simp only [P, ↓reduceDIte, Option.some.injEq] at hu; have hdeg2 := g.hdeg_ge2
          exact absurd (g.hw_inj (g.deg - 1) i (by omega) hi
            (g.hw_last.trans (hu.trans hwi.symm))) (by omega)
        obtain ⟨hq', hdu_eq⟩ := hin_lift hv2 hu2 (by simp) hu; rw [hdu_eq]
        exact ((hd₀_eq ▸ hint_M _ d₀' (hlot_1 ⟨u, hu2⟩ hq')).cyclicOrder
          (hd₀_eq ▸ (hint_M d₀' d₁' hlot_01).trans (hilt_to_pm1 d₁' rfl))).rotate.rotate
    · have hnout' : ¬ onOuter M' d_out' ⟨v, hv2⟩ := by
        rw [houter' ⟨v, hv2⟩]; exact fun h ↦ h.elim hnout hadj2
      rw [hP_other 2 hv2 (fun h ↦ hadj2 h.2.2)] at hp₂
      obtain ⟨p₂', hp₂', hp₂_eq⟩ := Option.map_eq_some_iff.mp hp₂
      let d₂' : (G.induce ({v₂}ᶜ : Set V)).Dart := ⟨(⟨v, hv2⟩, p₂'), W'.adj_parent 2 _ p₂' hp₂'⟩
      have hd₂_eq : d₂ = dartInclCompl v₂ d₂' := SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₂_eq.symm)
      obtain ⟨hc_012, hc_2, hc_0, hc_1⟩ :=
        W'.local_rot_inner ⟨v, hv2⟩ hnout' p₀' p₁' p₂' hp₀' hp₁' hp₂'
      refine ⟨hd₀_eq ▸ hd₁_eq ▸ hd₂_eq ▸
          deleteVertex_permCyclicOrder_lift h2 M v₂ v hv2 rfl rfl rfl hc_012,
        fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · have hu2 : u ≠ v₂ := fun h ↦ by subst h; simp only [P, ↓reduceDIte] at hu; contradiction
        have hnot2 : ¬ (2 = (2 : Fin 3) ∧ ¬ onOuter M d_out u ∧ G.Adj v₂ u) := by
          rintro ⟨_, hno, ha⟩
          rw [hP_inner hu2 ⟨hno, ha⟩, Option.some.injEq] at hu; exact hv2 hu.symm
        obtain ⟨hq', hdu_eq⟩ := hin_lift hv2 hu2 hnot2 hu; rw [hdu_eq, hd₀_eq, hd₁_eq]
        exact deleteVertex_permCyclicOrder_lift h2 M v₂ v hv2 rfl rfl rfl (hc_2 ⟨u, hu2⟩ hq')
      · have hu2 : u ≠ v₂ := fun h ↦ by
          subst h; simp only [P, ↓reduceDIte, Option.some.injEq] at hu
          exact hnout (hu ▸ onOuter_fst M d_out)
        obtain ⟨hq', hdu_eq⟩ := hin_lift hv2 hu2 (by simp) hu; rw [hdu_eq, hd₁_eq, hd₂_eq]
        exact deleteVertex_permCyclicOrder_lift h2 M v₂ v hv2 rfl rfl rfl (hc_0 ⟨u, hu2⟩ hq')
      · have hu2 : u ≠ v₂ := fun h ↦ by
          subst h; simp only [P, ↓reduceDIte, Option.some.injEq] at hu; exact hadj2 (hu ▸ g.hadj23)
        obtain ⟨hq', hdu_eq⟩ := hin_lift hv2 hu2 (by simp) hu; rw [hdu_eq, hd₂_eq, hd₀_eq]
        exact deleteVertex_permCyclicOrder_lift h2 M v₂ v hv2 rfl rfl rfl (hc_1 ⟨u, hu2⟩ hq')
  have hlocal_rot_outer : ∀ (v : V) (d_v : G.Dart) (_ : M.SameFace d_out d_v) (_ : d_v.fst = v)
      (_ : v ≠ v₀) (_ : v ≠ v₁)
      (p₀ p₁ : V) (hp₀ : P 0 v = some p₀) (hp₁ : P 1 v = some p₁),
      let d₀ : G.Dart := ⟨(v, p₀), hadj_P 0 v p₀ hp₀⟩
      let d₁ : G.Dart := ⟨(v, p₁), hadj_P 1 v p₁ hp₁⟩
      permIntervalLt M.rot d_v d₀ d₁ ∧
      (∀ u (hu : P 2 u = some v),
        let dw : G.Dart := ⟨(v, u), (hadj_P 2 u v hu).symm⟩
        permIntervalLt M.rot d_v d₀ dw ∧ permIntervalLt M.rot d_v dw d₁) ∧
      (∀ u (hu : P 0 u = some v),
        permIntervalLt M.rot d_v d₁ ⟨(v, u), (hadj_P 0 u v hu).symm⟩) ∧
      (∀ u (hu : P 1 u = some v),
        permIntervalLt M.rot d_v ⟨(v, u), (hadj_P 1 u v hu).symm⟩ d₀) := by
    intro v d_v hsf hfst hv0 hv1 p₀ p₁ hp₀ hp₁ d₀ d₁
    by_cases hv2 : v = v₂
    · subst hv2
      have hd_v : d_v = d_prev := M.eq_of_sameFace_of_fst_eq h2
        (hsf.symm.trans ⟨((g.m - 1 : ℕ) : ℤ), by rw [zpow_natCast, g.hd_prev_eq]⟩) hfst
      subst hd_v; simp only [P, ↓reduceDIte, Option.some.injEq] at hp₀ hp₁
      have hd₀_eq : d₀ = d_prev := SimpleGraph.Dart.ext _ _
        (Prod.ext rfl (hp₀.symm.trans (by rw [← M.facePerm_fst d_prev, g.hfp_prev])))
      have hd₁_eq : d₁ = (M.rot ^ (g.deg - 1)) d_prev := by
        rw [g.hrot_last]
        exact SimpleGraph.Dart.ext _ _ (Prod.ext (by
          change d_prev.fst = d_prev2.snd; rw [← M.facePerm_fst d_prev2, g.hfp_prev2]) hp₁.symm)
      have hdeg2 := g.hdeg_ge2
      refine ⟨⟨0, g.deg - 1, g.deg, by omega, by omega, hd₀_eq.symm, hd₁_eq.symm,
          g.hrot_per, g.hrot_min⟩, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · have hu2 : u ≠ v₂ := fun h ↦ by subst h; simp only [P, ↓reduceDIte] at hu; contradiction
        by_cases h2c : ¬ onOuter M d_out u ∧ G.Adj v₂ u
        · obtain ⟨i, hi, hei⟩ := g.hrot_surj ⟨(v₂, u), h2c.2⟩ rfl
          have hwi : w i = u := congrArg (fun d : G.Dart ↦ d.snd) hei
          have hi0 : 0 < i := Nat.pos_of_ne_zero fun h ↦ by
            subst h; apply h2c.1
            rw [← hwi, show w 0 = v₀ from g.hw0]; exact onOuter_fst M d_out
          have hi_lt : i < g.deg - 1 := by
            by_contra hge; have hil : i = g.deg - 1 := by omega
            subst hil; apply h2c.1
            rw [← hwi, show w (g.deg - 1) = v₃ from g.hw_last]
            exact ⟨d_prev2, ⟨((g.m - 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩, rfl⟩
          have hdw_eq : (M.rot ^ i) d_prev = ⟨(v₂, u), (hadj_P 2 u v₂ hu).symm⟩ :=
            SimpleGraph.Dart.ext _ _ (Prod.ext (g.hrot_fst i) hwi)
          exact ⟨⟨0, i, g.deg, hi0, hi, hd₀_eq.symm, hdw_eq, g.hrot_per, g.hrot_min⟩,
            ⟨i, g.deg - 1, g.deg, hi_lt, by omega, hdw_eq, hd₁_eq.symm, g.hrot_per, g.hrot_min⟩⟩
        · rw [hP_other 2 hu2 (fun h ↦ h2c ⟨h.2.1, h.2.2⟩)] at hu
          obtain ⟨p', _, hp'⟩ := Option.map_eq_some_iff.mp hu; exact (p'.2 hp').elim
      · have hu2 : u ≠ v₂ := fun h ↦ by
          subst h; simp only [P, ↓reduceDIte, Option.some.injEq] at hu
          exact g.hv₀₂ (by change v₀ = v₂; rw [hu])
        rw [hP_other 0 hu2 (by simp)] at hu
        obtain ⟨p', _, hp'⟩ := Option.map_eq_some_iff.mp hu; exact (p'.2 hp').elim
      · have hu2 : u ≠ v₂ := fun h ↦ by
          subst h; simp only [P, ↓reduceDIte, Option.some.injEq] at hu
          exact g.hv₃₂ (by change v₃ = v₂; rw [hu])
        rw [hP_other 1 hu2 (by simp)] at hu
        obtain ⟨p', _, hp'⟩ := Option.map_eq_some_iff.mp hu; exact (p'.2 hp').elim
    · rw [hP_other 0 hv2 (by simp)] at hp₀; rw [hP_other 1 hv2 (by simp)] at hp₁
      obtain ⟨p₀', hp₀', hp₀_eq⟩ := Option.map_eq_some_iff.mp hp₀
      obtain ⟨p₁', hp₁', hp₁_eq⟩ := Option.map_eq_some_iff.mp hp₁
      have hd₀_eq : d₀ = dartInclCompl v₂ ⟨(⟨v, hv2⟩, p₀'), W'.adj_parent 0 _ p₀' hp₀'⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₀_eq.symm)
      have hd₁_eq : d₁ = dartInclCompl v₂ ⟨(⟨v, hv2⟩, p₁'), W'.adj_parent 1 _ p₁' hp₁'⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₁_eq.symm)
      have hv_ne0' : (⟨v, hv2⟩ : ({v₂}ᶜ : Set V)) ≠ v₀' := fun h ↦
        hv0 ((congrArg Subtype.val h).trans hv₀'_val)
      have hv_ne1' : (⟨v, hv2⟩ : ({v₂}ᶜ : Set V)) ≠ v₁' := fun h ↦
        hv1 ((congrArg Subtype.val h).trans hv₁'_val)
      have hout_v : onOuter M d_out v := ⟨d_v, hsf, hfst⟩
      by_cases hv3 : v = v₃
      · subst hv3
        have hd_v : d_v = d_prev2 := M.eq_of_sameFace_of_fst_eq h2
          (hsf.symm.trans ⟨((g.m - 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩) hfst
        subst hd_v; set d_v_next := M.rot d_prev2
        have hdv_next_fst : d_v_next.fst = v₃ := M.rot_fst d_prev2
        have hdv_next_snd : d_v_next.snd ≠ v₂ := by
          have hsnd : d_prev2.snd = v₂ := by rw [← M.facePerm_fst d_prev2, g.hfp_prev2]
          intro hEq
          have hd_eq : d_v_next = d_prev2 :=
            SimpleGraph.Dart.ext _ _ (Prod.ext hdv_next_fst (hEq.trans hsnd.symm))
          have hcard3 : 2 ≤ Fintype.card {d : G.Dart // d.fst = v₃} := by
            rw [Fintype.card_congr (G.dartFstEquivNeighborSet v₃), card_neighborSet_eq_degree]
            exact h2.two_le_degree_of_two v₃
          obtain ⟨⟨e', he'⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card
            (by omega : 1 < Fintype.card {d : G.Dart // d.fst = v₃}) ⟨d_prev2, rfl⟩
          exact hne
            (Subtype.ext ((M.sameCycle_of_fst_eq d_prev2 e' he'.symm).eq_of_left hd_eq).symm)
        let d_v' := dartLiftCompl v₂ d_v_next (hdv_next_fst.symm ▸ g.hv₃₂) hdv_next_snd
        have hdv'_sf : M'.SameFace d_out' d_v' :=
          (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d_v').mpr
            ⟨d_prev2.symm, by
              change d_prev2.snd = d_prev.fst; rw [← M.facePerm_fst d_prev2, g.hfp_prev2], by
              rw [dartInclCompl_dartLiftCompl]
              exact M.sameFace_symm
                ⟨1, by rw [zpow_one, PlanarMap.facePerm_def, Perm.mul_apply]; rfl⟩⟩
        have hdv'_fst : d_v'.fst = ⟨v₃, g.hv₃₂⟩ := Subtype.ext hdv_next_fst
        obtain ⟨hlot_01, hlot_2, hlot_0, hlot_1⟩ :=
          W'.local_rot_outer ⟨v₃, g.hv₃₂⟩ d_v' hdv'_sf hdv'_fst hv_ne0' hv_ne1' p₀' p₁' hp₀' hp₁'
        obtain ⟨p', p, ι, hp'_pos, _, hper', hmin', hsurj', hper_dv, hmin_dv, hmono, hlt, hpow⟩ :=
          deleteVertex_rot_lift_cycle h2 M v₂ d_v'
        have hper_prev2 : (M.rot ^ p) d_prev2 = d_prev2 := by
          apply M.rot.injective
          rw [dartInclCompl_dartLiftCompl] at hper_dv
          change (M.rot * M.rot ^ p) d_prev2 = d_v_next
          rw [← pow_succ', pow_succ, Perm.mul_apply]; exact hper_dv
        have hmin_prev2 : ∀ k : ℕ, 0 < k → k < p → (M.rot ^ k) d_prev2 ≠ d_prev2 :=
          fun k hk1 hk2 hEq ↦ hmin_dv k hk1 hk2 (by
            rw [dartInclCompl_dartLiftCompl]; dsimp only [d_v_next]
            rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hEq])
        have hshift_pow : ∀ j : ℕ, j < p' →
            (M.rot ^ (ι j + 1)) d_prev2 = dartInclCompl v₂ ((M'.rot ^ j) d_v') := fun j hj ↦ by
          rw [pow_succ, Perm.mul_apply]; exact hpow j hj
        have hshift_lt_p : ∀ j : ℕ, j < p' → ι j + 1 < p := fun j hj ↦ by
          have h1 := hlt j hj; by_contra hge; have hEq : ι j + 1 = p := by omega
          exact ((M'.rot ^ j) d_v').snd.2 (by
            change (dartInclCompl v₂ ((M'.rot ^ j) d_v')).snd = v₂
            rw [← hshift_pow j hj, hEq, hper_prev2, ← M.facePerm_fst d_prev2, g.hfp_prev2])
        have hint_shift : ∀ a' b' : (G.induce ({v₂}ᶜ : Set V)).Dart,
            permIntervalLt M'.rot d_v' a' b' →
            permIntervalLt M.rot d_prev2 (dartInclCompl v₂ a') (dartInclCompl v₂ b') :=
          fun _ _ hab ↦ permIntervalLt_of_mono_index (fun i ↦ ι i + 1) hp'_pos
            hper' hmin' hper_prev2 hmin_prev2
            (fun i j hij hj ↦ Nat.add_lt_add_right (hmono i j hij hj) 1)
            hshift_lt_p hshift_pow hab
        have h0_lt_shift : ∀ a' : (G.induce ({v₂}ᶜ : Set V)).Dart, a'.fst = ⟨v₃, g.hv₃₂⟩ →
            permIntervalLt M.rot d_prev2 d_prev2 (dartInclCompl v₂ a') := fun a' ha' ↦ by
          obtain ⟨j, hj, rfl⟩ := hsurj' a' (ha'.trans hdv'_fst.symm)
          exact ⟨0, ι j + 1, p, by omega, hshift_lt_p j hj, rfl, hshift_pow j hj,
            hper_prev2, hmin_prev2⟩
        refine ⟨hd₀_eq ▸ hd₁_eq ▸ hint_shift _ _ hlot_01, fun u hu ↦ ?_, fun u hu ↦ ?_,
          fun u hu ↦ ?_⟩
        · have hu2 : u ≠ v₂ := fun h ↦ by subst h; simp only [P, ↓reduceDIte] at hu; contradiction
          have hnot2 : ¬ (2 = (2 : Fin 3) ∧ ¬ onOuter M d_out u ∧ G.Adj v₂ u) := by
            rintro ⟨_, hno, ha⟩; rw [hP_inner hu2 ⟨hno, ha⟩, Option.some.injEq] at hu
            exact hv2 hu.symm
          obtain ⟨hq', hdu_eq⟩ := hin_lift g.hv₃₂ hu2 hnot2 hu; have h2u := hlot_2 ⟨u, hu2⟩ hq'
          rw [hdu_eq]
          exact ⟨hd₀_eq ▸ hint_shift _ _ h2u.1, hd₁_eq ▸ hint_shift _ _ h2u.2⟩
        · have hu2 : u ≠ v₂ := fun h ↦ by
            subst h; simp only [P, ↓reduceDIte, Option.some.injEq] at hu; exact hv0 hu.symm
          obtain ⟨hq', hdu_eq⟩ := hin_lift g.hv₃₂ hu2 (by simp) hu
          rw [hdu_eq, hd₁_eq]; exact hint_shift _ _ (hlot_0 ⟨u, hu2⟩ hq')
        · by_cases hu2 : u = v₂
          · subst hu2
            have hdu_eq : (⟨(v₃, v₂), (hadj_P 1 v₂ v₃ hu).symm⟩ : G.Dart) = d_prev2 :=
              SimpleGraph.Dart.ext _ _
                (Prod.ext rfl (by rw [← M.facePerm_fst d_prev2, g.hfp_prev2]))
            rw [hdu_eq, hd₀_eq]; exact h0_lt_shift _ rfl
          · obtain ⟨hq', hdu_eq⟩ := hin_lift g.hv₃₂ hu2 (by simp) hu
            rw [hdu_eq, hd₀_eq]; exact hint_shift _ _ (hlot_1 ⟨u, hu2⟩ hq')
      · have hdv_snd : d_v.snd ≠ v₂ := fun hsnd ↦ by
          have hfp_fst : (M.facePerm d_v).fst = d_prev.fst := (M.facePerm_fst d_v).trans hsnd
          have hfp_eq : M.facePerm d_v = d_prev := M.eq_of_sameFace_of_fst_eq h2
            (((M.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hsf.symm).trans
              ⟨((g.m - 1 : ℕ) : ℤ), by rw [zpow_natCast, g.hd_prev_eq]⟩) hfp_fst
          exact hv3 (hfst.symm.trans (congrArg (fun d : G.Dart ↦ d.fst)
            (M.facePerm.injective (hfp_eq.trans g.hfp_prev2.symm))))
        let d_v' := dartLiftCompl v₂ d_v (hfst.symm ▸ hv2) hdv_snd
        have hdv'_sf : M'.SameFace d_out' d_v' :=
          (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d_v').mpr
            ⟨d_prev, rfl, by
              rw [dartInclCompl_dartLiftCompl]
              exact hsf.symm.trans ⟨((g.m - 1 : ℕ) : ℤ), by rw [zpow_natCast, g.hd_prev_eq]⟩⟩
        have hdv'_fst : d_v'.fst = ⟨v, hv2⟩ := Subtype.ext hfst
        obtain ⟨hlot_01, hlot_2, hlot_0, hlot_1⟩ :=
          W'.local_rot_outer ⟨v, hv2⟩ d_v' hdv'_sf hdv'_fst hv_ne0' hv_ne1' p₀' p₁' hp₀' hp₁'
        have hnot_adj2 : ¬ G.Adj v₂ v := fun hadj ↦ by
          rcases g.hstep_adj2 v hv2 hadj with rfl | rfl | hno
          exacts [hv0 rfl, hv3 rfl, hno hout_v]
        refine ⟨hd₀_eq ▸ hd₁_eq ▸ deleteVertex_permIntervalLt_lift h2 M v₂ d_v' hlot_01,
          fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · have hu2 : u ≠ v₂ := fun h ↦ by subst h; simp only [P, ↓reduceDIte] at hu; contradiction
          have hnot2 : ¬ (2 = (2 : Fin 3) ∧ ¬ onOuter M d_out u ∧ G.Adj v₂ u) := by
            rintro ⟨_, hno, ha⟩; rw [hP_inner hu2 ⟨hno, ha⟩, Option.some.injEq] at hu
            exact hv2 hu.symm
          obtain ⟨hq', hdu_eq⟩ := hin_lift hv2 hu2 hnot2 hu; have h2u := hlot_2 ⟨u, hu2⟩ hq'
          rw [hdu_eq]
          exact ⟨hd₀_eq ▸ deleteVertex_permIntervalLt_lift h2 M v₂ d_v' h2u.1,
            hd₁_eq ▸ deleteVertex_permIntervalLt_lift h2 M v₂ d_v' h2u.2⟩
        · have hu2 : u ≠ v₂ := fun h ↦ by
            subst h; simp only [P, ↓reduceDIte, Option.some.injEq] at hu; exact hv0 hu.symm
          obtain ⟨hq', hdu_eq⟩ := hin_lift hv2 hu2 (by simp) hu; rw [hdu_eq, hd₁_eq]
          exact deleteVertex_permIntervalLt_lift h2 M v₂ d_v' (hlot_0 ⟨u, hu2⟩ hq')
        · have hu2 : u ≠ v₂ := fun h ↦ by
            subst h; simp only [P, ↓reduceDIte, Option.some.injEq] at hu; exact hv3 hu.symm
          obtain ⟨hq', hdu_eq⟩ := hin_lift hv2 hu2 (by simp) hu; rw [hdu_eq, hd₀_eq]
          exact deleteVertex_permIntervalLt_lift h2 M v₂ d_v' (hlot_1 ⟨u, hu2⟩ hq')
  have hacyc01 : ∀ (k : Fin 3), (∀ a, P k a ≠ some v₂) →
      (∀ a b (ha : a ≠ v₂) (hb : b ≠ v₂), P k a = some b → W'.parent k ⟨a, ha⟩ = some ⟨b, hb⟩) →
      Std.Irrefl (Relation.TransGen (schnyderStep P k)) := fun k hno_v2 hsub ↦
    irrefl_transGen_no_in (r₀ := schnyderStep W'.parent k) (v₀ := v₂) hno_v2 hsub (W'.acyclic k)
  refine ⟨{
    parent := P, adj_parent := hadj_P
    parent_zero_none := hP_v0_none, parent_one_none := hP_v1_none
    parent_target_fst := hP_target_fst, parent_target_snd := hP_target_snd
    parent_zero_some := fun v hv0 hv1 ↦ by
      by_cases hv : v = v₂
      · subst hv; simp [P]
      · rw [hP_other 0 hv (by simp)]; simpa using W'.parent_zero_some ⟨v, hv⟩
          (fun h ↦ hv0 ((congrArg Subtype.val h).trans hv₀'_val))
          (fun h ↦ hv1 ((congrArg Subtype.val h).trans hv₁'_val))
    parent_one_some := fun v hv0 hv1 ↦ by
      by_cases hv : v = v₂
      · subst hv; simp [P]
      · rw [hP_other 1 hv (by simp)]; simpa using W'.parent_one_some ⟨v, hv⟩
          (fun h ↦ hv0 ((congrArg Subtype.val h).trans hv₀'_val))
          (fun h ↦ hv1 ((congrArg Subtype.val h).trans hv₁'_val))
    parent_two_none_iff := fun v ↦ by
      by_cases hv : v = v₂
      · subst hv; simp only [P, ↓reduceDIte]
        exact ⟨fun _ ↦ ⟨d_prev, ⟨((g.m - 1 : ℕ) : ℤ), by rw [zpow_natCast, g.hd_prev_eq]⟩, rfl⟩,
          fun _ ↦ trivial⟩
      · by_cases h2c : ¬ onOuter M d_out v ∧ G.Adj v₂ v
        · rw [hP_inner hv h2c]; exact ⟨fun h ↦ by simp at h, fun h ↦ (h2c.1 h).elim⟩
        · rw [hP_other 2 hv (fun h ↦ h2c ⟨h.2.1, h.2.2⟩), Option.map_eq_none_iff,
            W'.parent_two_none_iff, houter' ⟨v, hv⟩]
          exact ⟨fun h ↦ h.elim id fun ha ↦ by_contra fun hno ↦ h2c ⟨hno, ha⟩, Or.inl⟩
    edge_disjoint := hP_disjoint
    edge_covered := fun u w' huw hne ↦ by
      by_cases hu2 : u = v₂
      · subst hu2; rcases g.hstep_adj2 w' huw.ne' huw with h0 | h3 | hno
        · exact ⟨0, Or.inl (by subst h0; simp only [P, ↓reduceDIte]; rfl)⟩
        · exact ⟨1, Or.inl (by subst h3; simp only [P, ↓reduceDIte]; rfl)⟩
        · exact ⟨2, Or.inr (hP_inner huw.ne' ⟨hno, huw⟩)⟩
      · by_cases hw2 : w' = v₂
        · subst hw2; rcases g.hstep_adj2 u huw.ne huw.symm with h0 | h3 | hno
          · exact ⟨0, Or.inr (by subst h0; simp only [P, ↓reduceDIte]; rfl)⟩
          · exact ⟨1, Or.inr (by subst h3; simp only [P, ↓reduceDIte]; rfl)⟩
          · exact ⟨2, Or.inl (hP_inner huw.ne ⟨hno, huw.symm⟩)⟩
        · have hne' : s((⟨u, hu2⟩ : ({v₂}ᶜ : Set V)), ⟨w', hw2⟩) ≠ s(d_out'.fst, d_out'.snd) :=
            fun heq ↦ hne (by
              have hmap := congrArg (Sym2.map Subtype.val) heq
              change s(u, w') = s(d_out'.fst.1, d_out'.snd.1) at hmap
              rwa [hv₀'_val, hv₁'_val] at hmap)
          obtain ⟨k, hk | hk⟩ := W'.edge_covered ⟨u, hu2⟩ ⟨w', hw2⟩ huw hne'
          · refine ⟨k, Or.inl ?_⟩
            have hnot2 : ¬ (k = 2 ∧ ¬ onOuter M d_out u ∧ G.Adj v₂ u) := by
              rintro ⟨rfl, _, ha⟩
              have hno_u : ¬ onOuter M' d_out' ⟨u, hu2⟩ := by
                rw [← W'.parent_two_none_iff, hk]; simp
              exact hno_u ((houter' ⟨u, hu2⟩).mpr (Or.inr ha))
            rw [hP_other k hu2 hnot2, hk]; rfl
          · refine ⟨k, Or.inr ?_⟩
            have hnot2 : ¬ (k = 2 ∧ ¬ onOuter M d_out w' ∧ G.Adj v₂ w') := by
              rintro ⟨rfl, _, ha⟩
              have hno_w : ¬ onOuter M' d_out' ⟨w', hw2⟩ := by
                rw [← W'.parent_two_none_iff, hk]; simp
              exact hno_w ((houter' ⟨w', hw2⟩).mpr (Or.inr ha))
            rw [hP_other k hw2 hnot2, hk]; rfl
    acyclic := fun k ↦ by
      fin_cases k
      · refine hacyc01 0 (fun a ha ↦ ?_) (fun a b ha hb hab ↦ ?_)
        · by_cases hav : a = v₂
          · subst hav; simp only [P, ↓reduceDIte, Option.some.injEq] at ha; exact g.hv₀₂ ha
          · rw [hP_other 0 hav (by simp)] at ha
            obtain ⟨p', _, hp'⟩ := Option.map_eq_some_iff.mp ha; exact p'.2 hp'
        · rw [hP_other 0 ha (by simp)] at hab
          obtain ⟨p', hp', hpeq⟩ := Option.map_eq_some_iff.mp hab
          exact (Subtype.ext hpeq : p' = ⟨b, hb⟩) ▸ hp'
      · refine hacyc01 1 (fun a ha ↦ ?_) (fun a b ha hb hab ↦ ?_)
        · by_cases hav : a = v₂
          · subst hav; simp only [P, ↓reduceDIte, Option.some.injEq] at ha; exact g.hv₃₂ ha
          · rw [hP_other 1 hav (by simp)] at ha
            obtain ⟨p', _, hp'⟩ := Option.map_eq_some_iff.mp ha; exact p'.2 hp'
        · rw [hP_other 1 ha (by simp)] at hab
          obtain ⟨p', hp', hpeq⟩ := Option.map_eq_some_iff.mp hab
          exact (Subtype.ext hpeq : p' = ⟨b, hb⟩) ▸ hp'
      · refine irrefl_transGen_no_out (r₀ := schnyderStep W'.parent 2) (v₀ := v₂)
          (fun b hb ↦ by simp [schnyderStep, P] at hb) (fun a b ha hb hab ↦ ?_) (W'.acyclic 2)
        change P 2 a = some b at hab
        by_cases h2c : ¬ onOuter M d_out a ∧ G.Adj v₂ a
        · rw [hP_inner ha h2c, Option.some.injEq] at hab; exact (hb hab.symm).elim
        · rw [hP_other 2 ha (fun h ↦ h2c ⟨h.2.1, h.2.2⟩)] at hab
          obtain ⟨p', hp', hpeq⟩ := Option.map_eq_some_iff.mp hab
          exact (Subtype.ext hpeq : p' = ⟨b, hb⟩) ▸ hp'
    local_rot_inner := hlocal_rot_inner, local_rot_outer := hlocal_rot_outer }⟩

/-- Outer-vertex deletion step for near-triangulation realizers: lifts an `IsNearTriRealizer`
from `M.deleteVertex h2 d_prev.fst` (with `d_prev = M.facePerm⁻¹ d_out`) back to `(M, d_out)`
whenever the outer face is chordless. -/
theorem nearTriRealizer_deleteVertex_step {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard4 : 4 ≤ Nat.card V) (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d)
    (hnochord : ∀ a b : G.Dart, M.SameFace d_out a → M.SameFace d_out b →
      ∀ e : G.Dart, e.fst = a.fst → e.snd = b.fst →
        M.SameFace d_out e ∨ M.SameFace d_out e.symm)
    (ih :
      let d_prev := M.facePerm⁻¹ d_out; let v₂ := d_prev.fst; let M' := M.deleteVertex h2 v₂
      let hdisj := M.facePerm_disjoint_of_fst_eq h2 (e := d_prev) rfl
      let d_out' := dartLiftCompl v₂ (M.facePerm d_prev) hdisj.1 hdisj.2
      ∃ R' : Fin 3 → ({v₂}ᶜ : Set V) → ({v₂}ᶜ : Set V) → Prop,
        IsNearTriRealizer M' d_out' R') :
    ∃ R : Fin 3 → V → V → Prop, IsNearTriRealizer M d_out R := by
  classical
  let _ := hcard4
  let _ := Fintype.ofFinite V; let _ : Finite G.Dart := M.finite_dart
  let d_prev := M.facePerm⁻¹ d_out; let v₂ := d_prev.fst; let M' := M.deleteVertex h2 v₂
  let hdisj := M.facePerm_disjoint_of_fst_eq h2 (e := d_prev) rfl
  let d_out' := dartLiftCompl v₂ (M.facePerm d_prev) hdisj.1 hdisj.2
  obtain ⟨R', hR'⟩ := ih; obtain ⟨g⟩ := exists_deleteVertexShellGeom h2 M d_out htri hnochord
  let d_prev2 := (M.facePerm ^ (g.m - 2)) d_out; let v₀ := d_out.fst; let v₁ := d_out.snd
  let v₃ := d_prev2.fst; let w : ℕ → V := fun i ↦ ((M.rot ^ i) d_prev).snd
  have hd_out'_fst : d_out'.fst = ⟨v₀, g.hv₀₂⟩ :=
    Subtype.ext (by change (M.facePerm d_prev).fst = v₀; rw [g.hfp_prev])
  have hd_out'_snd : d_out'.snd = ⟨v₁, g.hv₁₂⟩ :=
    Subtype.ext (by change (M.facePerm d_prev).snd = v₁; rw [g.hfp_prev])
  let v₀' : ({v₂}ᶜ : Set V) := d_out'.fst; let v₁' : ({v₂}ᶜ : Set V) := d_out'.snd
  have hv₀'_val : v₀'.1 = v₀ := congrArg Subtype.val hd_out'_fst
  have hv₁'_val : v₁'.1 = v₁ := congrArg Subtype.val hd_out'_snd
  let v₃' : ({v₂}ᶜ : Set V) := ⟨v₃, g.hv₃₂⟩
  let S₂ : {x : V // x ∉ ({v₂}ᶜ : Set V)} → {x : V // x ∉ ({v₂}ᶜ : Set V)} → Prop := fun _ _ ↦ True
  have hS₂ : IsLinearOrder {x : V // x ∉ ({v₂}ᶜ : Set V)} S₂ :=
    { refl := fun _ ↦ trivial, trans := fun _ _ _ _ _ ↦ trivial
      antisymm := fun ⟨_, ha⟩ ⟨_, hb⟩ _ _ ↦ Subtype.ext (by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at ha hb
        exact ha.trans hb.symm)
      total := fun _ _ ↦ Or.inl trivial }
  let C : Fin 3 → ({v₂}ᶜ : Set V) → Prop
    | 0 => fun z ↦ R' 0 z v₃' | 1 => fun z ↦ z = v₀' | 2 => fun _ ↦ True
  have hC : ∀ k : Fin 3, ∀ x y, R' k x y → C k y → C k x := fun k x y hxy hy ↦ by
    fin_cases k
    · exact (hR'.lin 0).trans _ _ _ hxy hy
    · dsimp only [C] at hy ⊢; subst hy; exact (hR'.lin 1).antisymm _ _ hxy (hR'.min_R1 x)
    · trivial
  let R : Fin 3 → V → V → Prop := fun k ↦ linearOrderInsertCut ({v₂}ᶜ : Set V) (R' k) S₂ (C k)
  have hlin : ∀ k, IsLinearOrder V (R k) := fun k ↦
    isLinearOrder_linearOrderInsertCut ({v₂}ᶜ : Set V) (hR'.lin k) hS₂ (hC k)
  have hg_sf : ∀ i : ℕ, i + 1 < g.deg →
      R' 0 ⟨w (i + 1), g.hw_ne2 (i + 1)⟩ ⟨w i, g.hw_ne2 i⟩ ∧
      R' 1 ⟨w i, g.hw_ne2 i⟩ ⟨w (i + 1), g.hw_ne2 (i + 1)⟩ ∧
      ∀ z' : ({v₂}ᶜ : Set V), z' ≠ ⟨w (i + 1), g.hw_ne2 (i + 1)⟩ → z' ≠ ⟨w i, g.hw_ne2 i⟩ →
        (R' 0 ⟨w i, g.hw_ne2 i⟩ z' ∧ ¬ R' 0 z' ⟨w i, g.hw_ne2 i⟩) ∨
        (R' 1 ⟨w (i + 1), g.hw_ne2 (i + 1)⟩ z' ∧ ¬ R' 1 z' ⟨w (i + 1), g.hw_ne2 (i + 1)⟩) := by
    intro i hi; set gd := M.facePerm ((M.rot ^ (i + 1)) d_prev)
    obtain ⟨hg1, hg2⟩ := g.hg_dart i hi
    let g' := dartLiftCompl v₂ gd (hg1.symm ▸ g.hw_ne2 (i + 1)) (hg2.symm ▸ g.hw_ne2 i)
    have hsf_g : M'.SameFace d_out' g' :=
      (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl g').mpr
        ⟨(M.rot ^ (i + 1)) d_prev, g.hrot_fst (i + 1),
          M.sameFace_symm ⟨1, by change M.facePerm ((M.rot ^ (i + 1)) d_prev) = dartInclCompl v₂ g'
                                 rw [dartInclCompl_dartLiftCompl]⟩⟩
    have hne_g : g' ≠ d_out' := fun heq ↦ by
      have hfst : w (i + 1) = w 0 := by
        calc w (i + 1) = g'.fst.1 := hg1.symm
          _ = d_out'.fst.1 := congrArg (fun d ↦ d.fst.1) heq
          _ = v₀ := hv₀'_val
          _ = w 0 := g.hw0.symm
      exact absurd (g.hw_inj (i + 1) 0 hi (by omega) hfst) (by omega)
    have hm := hR'.outer_mono g' hsf_g hne_g; have hc := hR'.outer_cov g' hsf_g hne_g
    have hgfst : g'.fst = ⟨w (i + 1), g.hw_ne2 (i + 1)⟩ := Subtype.ext hg1
    have hgsnd : g'.snd = ⟨w i, g.hw_ne2 i⟩ := Subtype.ext hg2
    rw [hgfst, hgsnd] at hm hc; exact ⟨hm.1, hm.2, hc⟩
  have hw_mono0 : ∀ a b : ℕ, a ≤ b → b < g.deg → R' 0 ⟨w b, g.hw_ne2 b⟩ ⟨w a, g.hw_ne2 a⟩ := by
    intro a b hab hb; induction b with
    | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact (hR'.lin 0).refl _
    | succ b ih =>
      by_cases hEq : a = b + 1
      · subst hEq; exact (hR'.lin 0).refl _
      · exact (hR'.lin 0).trans _ _ _ (hg_sf b hb).1 (ih (by omega) (by omega))
  have hw_mono1 : ∀ a b : ℕ, a ≤ b → b < g.deg → R' 1 ⟨w a, g.hw_ne2 a⟩ ⟨w b, g.hw_ne2 b⟩ := by
    intro a b hab hb; induction b with
    | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact (hR'.lin 1).refl _
    | succ b ih =>
      by_cases hEq : a = b + 1
      · subst hEq; exact (hR'.lin 1).refl _
      · exact (hR'.lin 1).trans _ _ _ (ih (by omega) (by omega)) (hg_sf b hb).2.1
  have hlt_R1_imp_R0 : ∀ {z' : ({v₂}ᶜ : Set V)},
      R' 1 z' v₃' → z' ≠ v₃' → R' 0 v₃' z' ∧ ¬ R' 0 z' v₃' := by
    intro z' hz1 hzne; have hdeg2 := g.hdeg_ge2
    have hw_m1 : w (g.deg - 2 + 1) = v₃ := by
      rw [show g.deg - 2 + 1 = g.deg - 1 by omega]; dsimp only [w]; rw [g.hw_last]
    have hv3_eq : v₃' = ⟨w (g.deg - 1), g.hw_ne2 (g.deg - 1)⟩ := Subtype.ext g.hw_last.symm
    have hv3_eq2 : v₃' = ⟨w (g.deg - 2 + 1), g.hw_ne2 (g.deg - 2 + 1)⟩ := Subtype.ext hw_m1.symm
    by_cases h_in : ∃ j : ℕ, j + 1 < g.deg ∧ z' = ⟨w j, g.hw_ne2 j⟩
    · obtain ⟨j, hj, rfl⟩ := h_in
      have h0 : R' 0 v₃' ⟨w j, g.hw_ne2 j⟩ := by
        rw [hv3_eq]; exact hw_mono0 j (g.deg - 1) (by omega) (by omega)
      refine ⟨h0, fun hle ↦ hzne (Subtype.ext ?_)⟩
      have hval : v₃ = w j := congrArg Subtype.val ((hR'.lin 0).antisymm _ _ h0 hle)
      have hj_last := g.hw_inj j (g.deg - 1) (by omega) (by omega) (hval.symm.trans g.hw_last.symm)
      omega
    · have hnot_w : ∀ j < g.deg, z' ≠ ⟨w j, g.hw_ne2 j⟩ := fun j _ heq ↦ by
        by_cases hjl : j + 1 = g.deg
        · apply hzne; rw [heq]; exact Subtype.ext ((congrArg w (by omega)).trans g.hw_last)
        · exact h_in ⟨j, by omega, heq⟩
      rcases (hg_sf (g.deg - 2) (by omega)).2.2 z'
          (hv3_eq2 ▸ hzne) (hnot_w (g.deg - 2) (by omega)) with h0 | h1
      · have hle : R' 0 v₃' ⟨w (g.deg - 2), g.hw_ne2 (g.deg - 2)⟩ := by
          rw [hv3_eq2]; exact (hg_sf (g.deg - 2) (by omega)).1
        exact ⟨(hR'.lin 0).trans _ _ _ hle h0.1,
          fun hle2 ↦ h0.2 ((hR'.lin 0).trans _ _ _ hle2 hle)⟩
      · exfalso; have h1_lt := h1.1; rw [show g.deg - 2 + 1 = g.deg - 1 by omega] at h1_lt
        exact hzne (hv3_eq ▸ (hR'.lin 1).antisymm _ _ (hv3_eq ▸ hz1) h1_lt)
  have hd_arc_ne : ∀ k : ℕ, 1 ≤ k → k ≤ g.m - 2 → ((M.facePerm ^ k) d_out).fst ≠ v₂ :=
    fun k hk1 hk2 h ↦ by
      have hm := g.hm3
      have hEq : (⟨k, by omega⟩ : Fin g.m) = ⟨g.m - 1, by omega⟩ :=
        g.hc_inj (by dsimp only; rw [g.hd_prev_eq]; exact h)
      have : k = g.m - 1 := congrArg Fin.val hEq; omega
  have hd_arc_outer : ∀ j : ℕ, j ≠ 0 → j < g.m - 2 →
      ∃ (hfst2 : ((M.facePerm ^ j) d_out).fst ≠ v₂)
        (hsnd2 : ((M.facePerm ^ j) d_out).snd ≠ v₂),
      let d' := dartLiftCompl v₂ ((M.facePerm ^ j) d_out) hfst2 hsnd2
      M'.SameFace d_out' d' ∧ d' ≠ d_out' := fun j hj0 hjm2 ↦ by
    have hm := g.hm3
    have hfst2 := hd_arc_ne j (by omega) (by omega)
    have hsnd2 : ((M.facePerm ^ j) d_out).snd ≠ v₂ := by
      rw [← M.facePerm_fst]; change ((M.facePerm * M.facePerm ^ j) d_out).fst ≠ v₂
      rw [← pow_succ']; exact hd_arc_ne (j + 1) (by omega) (by omega)
    let d' := dartLiftCompl v₂ ((M.facePerm ^ j) d_out) hfst2 hsnd2
    refine ⟨hfst2, hsnd2, (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d').mpr
        ⟨d_prev, rfl, by
          rw [dartInclCompl_dartLiftCompl]
          exact (M.sameFace_symm ⟨(j : ℤ), by rw [zpow_natCast]⟩).trans
            ⟨((g.m - 1 : ℕ) : ℤ), by rw [zpow_natCast, g.hd_prev_eq]⟩⟩,
      fun heq ↦ by
        have hfst : ((M.facePerm ^ j) d_out).fst = v₀ := by
          calc ((M.facePerm ^ j) d_out).fst = d'.fst.1 := rfl
            _ = d_out'.fst.1 := congrArg (fun d ↦ d.fst.1) heq
            _ = v₀ := hv₀'_val
        have : j = 0 := congrArg Fin.val
          (g.hc_inj (by dsimp only; exact hfst) : (⟨j, by omega⟩ : Fin g.m) = ⟨0, by omega⟩)
        omega⟩
  have hd_arc_mono : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk2 : k ≤ g.m - 2) →
      R' 0 ⟨((M.facePerm ^ k) d_out).fst, hd_arc_ne k hk1 hk2⟩ v₃' := by
    intro k hk1 hk2
    have hm := g.hm3
    have hrec : ∀ t : ℕ, k + t ≤ g.m - 2 →
        ∀ (hk2' : ((M.facePerm ^ k) d_out).fst ≠ v₂)
          (hkt2 : ((M.facePerm ^ (k + t)) d_out).fst ≠ v₂),
        R' 0 ⟨((M.facePerm ^ k) d_out).fst, hk2'⟩ ⟨((M.facePerm ^ (k + t)) d_out).fst, hkt2⟩ := by
      intro t ht hk2' hkt2
      induction t with
      | zero => exact (hR'.lin 0).refl _
      | succ t ih =>
        obtain ⟨hprev2, hsnd2, hsf_dk, hne_dk⟩ := hd_arc_outer (k + t) (by omega) (by omega)
        have hm_dk := (hR'.outer_mono _ hsf_dk hne_dk).1
        have hsnd_eq : ((M.facePerm ^ (k + t)) d_out).snd =
            ((M.facePerm ^ (k + (t + 1))) d_out).fst := by
          rw [← M.facePerm_fst]; change ((M.facePerm * M.facePerm ^ (k + t)) d_out).fst = _
          rw [← pow_succ', add_assoc]
        have hdk_snd : (dartLiftCompl v₂ ((M.facePerm ^ (k + t)) d_out) hprev2 hsnd2).snd =
            ⟨((M.facePerm ^ (k + (t + 1))) d_out).fst, hkt2⟩ := Subtype.ext hsnd_eq
        rw [show (dartLiftCompl v₂ ((M.facePerm ^ (k + t)) d_out) hprev2 hsnd2).fst =
          ⟨((M.facePerm ^ (k + t)) d_out).fst, hprev2⟩ from rfl, hdk_snd] at hm_dk
        exact (hR'.lin 0).trans _ _ _ (ih (by omega) hprev2) hm_dk
    have h_eq : k + (g.m - 2 - k) = g.m - 2 := by omega
    have hv3_arc : ⟨((M.facePerm ^ (k + (g.m - 2 - k))) d_out).fst,
        by rw [h_eq]; exact g.hv₃₂⟩ = v₃' :=
      Subtype.ext (by change ((M.facePerm ^ (k + (g.m - 2 - k))) d_out).fst = v₃; rw [h_eq])
    exact hv3_arc ▸ hrec (g.m - 2 - k) (by omega) (hd_arc_ne k hk1 hk2) (by rw [h_eq]; exact g.hv₃₂)
  have hv2_nmem : v₂ ∉ ({v₂}ᶜ : Set V) := by simp
  have hv₀'_mk : (⟨v₀, g.hv₀₂⟩ : ({v₂}ᶜ : Set V)) = v₀' := hd_out'_fst.symm
  have hv₁'_mk : (⟨v₁, g.hv₁₂⟩ : ({v₂}ᶜ : Set V)) = v₁' := hd_out'_snd.symm
  have hv₃'_mk : (⟨v₃, g.hv₃₂⟩ : ({v₂}ᶜ : Set V)) = v₃' := rfl
  have hmax_R0 : ∀ z : V, R 0 z v₀ := fun z ↦ by
    dsimp only [R]; by_cases hz : z ∈ ({v₂}ᶜ : Set V)
    · rw [linearOrderInsertCut_mem_mem ({v₂}ᶜ) hz g.hv₀₂, hv₀'_mk]; exact hR'.max_R0 ⟨z, hz⟩
    · rw [linearOrderInsertCut_nmem_mem ({v₂}ᶜ) hz g.hv₀₂]; dsimp only [C]; rw [hv₀'_mk]
      exact fun hle ↦ g.hv₃₀ ((congrArg Subtype.val ((hR'.lin 0).antisymm v₀' v₃' hle
        (hR'.max_R0 v₃')).symm).trans hv₀'_val)
  have hmin_R0 : ∀ z : V, R 0 v₁ z := fun z ↦ by
    dsimp only [R]; by_cases hz : z ∈ ({v₂}ᶜ : Set V)
    · rw [linearOrderInsertCut_mem_mem ({v₂}ᶜ) g.hv₁₂ hz, hv₁'_mk]; exact hR'.min_R0 ⟨z, hz⟩
    · rw [linearOrderInsertCut_mem_nmem ({v₂}ᶜ) g.hv₁₂ hz]; dsimp only [C]; rw [hv₁'_mk]
      exact hR'.min_R0 v₃'
  have hmin_R1 : ∀ z : V, R 1 v₀ z := fun z ↦ by
    dsimp only [R]; by_cases hz : z ∈ ({v₂}ᶜ : Set V)
    · rw [linearOrderInsertCut_mem_mem ({v₂}ᶜ) g.hv₀₂ hz, hv₀'_mk]; exact hR'.min_R1 ⟨z, hz⟩
    · rw [linearOrderInsertCut_mem_nmem ({v₂}ᶜ) g.hv₀₂ hz]; exact hv₀'_mk
  have hmax_R1 : ∀ z : V, R 1 z v₁ := fun z ↦ by
    dsimp only [R]; by_cases hz : z ∈ ({v₂}ᶜ : Set V)
    · rw [linearOrderInsertCut_mem_mem ({v₂}ᶜ) hz g.hv₁₂, hv₁'_mk]; exact hR'.max_R1 ⟨z, hz⟩
    · rw [linearOrderInsertCut_nmem_mem ({v₂}ᶜ) hz g.hv₁₂]; dsimp only [C]
      exact fun h ↦ g.hv₀₁.symm ((congrArg Subtype.val h).trans hv₀'_val)
  have hev_v2 : ∀ (u v : V), G.Adj u v₂ → v ∈ ({v₂}ᶜ : Set V) → v ≠ u →
      ∃ k : Fin 3, (R k u v ∧ ¬ R k v u) ∧ (R k v₂ v ∧ ¬ R k v v₂) := by
    intro u v hadj hv hvu
    have hu : u ∈ ({v₂}ᶜ : Set V) := hadj.ne
    obtain ⟨i, hi, hei⟩ := g.hrot_surj ⟨(v₂, u), hadj.symm⟩ rfl
    have hwi : w i = u := congrArg (fun d : G.Dart ↦ d.snd) hei
    subst hwi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hwu0 : (⟨w 0, hu⟩ : ({v₂}ᶜ : Set V)) = v₀' := Subtype.ext (g.hw0.trans hv₀'_val.symm)
      refine ⟨1, ?_, (linearOrderInsertCut_strict_nmem_mem ({v₂}ᶜ) hv2_nmem hv).mpr
        (fun h ↦ hvu (((congrArg Subtype.val h).trans hv₀'_val).trans g.hw0.symm))⟩
      refine (linearOrderInsertCut_strict_mem_mem ({v₂}ᶜ) hu hv).mpr ?_; rw [hwu0]
      exact ⟨hR'.min_R1 ⟨v, hv⟩, fun h ↦ hvu
        ((congrArg Subtype.val ((hR'.lin 1).antisymm v₀' ⟨v, hv⟩
          (hR'.min_R1 ⟨v, hv⟩) h).symm).trans (hv₀'_val.trans g.hw0.symm))⟩
    · by_cases hv0 : v = v₀
      · subst hv0
        have hne0 : (⟨w i, hu⟩ : ({v₂}ᶜ : Set V)) ≠ v₀' := fun h ↦
          hvu ((congrArg Subtype.val h).trans hv₀'_val).symm
        refine ⟨0, (linearOrderInsertCut_strict_mem_mem ({v₂}ᶜ) hu hv).mpr ?_,
          (linearOrderInsertCut_strict_nmem_mem ({v₂}ᶜ) hv2_nmem hv).mpr fun h ↦ ?_⟩
        · rw [hv₀'_mk]
          exact ⟨hR'.max_R0 _, fun h ↦ hne0 ((hR'.lin 0).antisymm _ _ h (hR'.max_R0 _)).symm⟩
        · rw [hv₀'_mk] at h
          exact g.hv₃₀ ((congrArg Subtype.val ((hR'.lin 0).antisymm v₀' v₃' h
            (hR'.max_R0 v₃')).symm).trans hv₀'_val)
      · have h2v1 : R 1 v₂ v ∧ ¬ R 1 v v₂ :=
          (linearOrderInsertCut_strict_nmem_mem ({v₂}ᶜ) hv2_nmem hv).mpr
            (fun h ↦ hv0 ((congrArg Subtype.val h).trans hv₀'_val))
        by_cases hlt1 : R' 1 ⟨w i, hu⟩ ⟨v, hv⟩ ∧ ¬ R' 1 ⟨v, hv⟩ ⟨w i, hu⟩
        · exact ⟨1, (linearOrderInsertCut_strict_mem_mem ({v₂}ᶜ) hu hv).mpr hlt1, h2v1⟩
        · have hne_wi : (⟨v, hv⟩ : ({v₂}ᶜ : Set V)) ≠ ⟨w i, hu⟩ :=
            fun h ↦ hvu (congrArg Subtype.val h)
          have hnot1 : ¬ R' 1 ⟨w i, hu⟩ ⟨v, hv⟩ := fun h ↦
            hlt1 ⟨h, fun h' ↦ hne_wi ((hR'.lin 1).antisymm _ _ h' h)⟩
          have hv_lt_wi : R' 1 ⟨v, hv⟩ ⟨w i, hu⟩ ∧ ¬ R' 1 ⟨w i, hu⟩ ⟨v, hv⟩ :=
            ⟨(hR'.lin 1).total _ _ |>.resolve_left hnot1, hnot1⟩
          have hnot_w_lt : ∀ j : ℕ, j < g.deg → i ≤ j →
              (⟨v, hv⟩ : ({v₂}ᶜ : Set V)) ≠ ⟨w j, g.hw_ne2 j⟩ := fun j hj hij heq ↦ by
            have hle := hw_mono1 i j hij hj; rw [← heq] at hle; exact hv_lt_wi.2 hle
          have hwi_lt_v : R' 0 ⟨w i, hu⟩ ⟨v, hv⟩ ∧ ¬ R' 0 ⟨v, hv⟩ ⟨w i, hu⟩ := by
            by_cases h_pre : ∃ j : ℕ, j < i ∧
                (⟨v, hv⟩ : ({v₂}ᶜ : Set V)) = ⟨w j, g.hw_ne2 j⟩
            · obtain ⟨j, hj, hvj⟩ := h_pre
              have h0 := hw_mono0 j i (by omega) hi; rw [← hvj] at h0
              exact ⟨h0, fun h' ↦ hne_wi ((hR'.lin 0).antisymm _ _ h' h0)⟩
            · have hall_ne : ∀ j < g.deg, (⟨v, hv⟩ : ({v₂}ᶜ : Set V)) ≠ ⟨w j, g.hw_ne2 j⟩ :=
                fun j hj heq ↦ by
                  rcases Nat.lt_or_ge j i with hlt | hge
                  · exact h_pre ⟨j, hlt, heq⟩
                  · exact hnot_w_lt j hj hge heq
              by_cases hil : i + 1 < g.deg
              · rcases (hg_sf i hil).2.2 ⟨v, hv⟩
                    (hall_ne (i + 1) hil) (hall_ne i hi) with h0 | h1
                · exact h0
                · exfalso; exact hv_lt_wi.2 ((hR'.lin 1).trans _ _ _ (hg_sf i hil).2.1 h1.1)
              · have hdeg2 := g.hdeg_ge2
                have hi_eq : i = g.deg - 1 := by omega
                subst hi_eq
                have hdeg_s : g.deg - 2 + 1 = g.deg - 1 := by omega
                rcases (hg_sf (g.deg - 2) (by omega)).2.2 ⟨v, hv⟩
                    (hdeg_s ▸ hall_ne (g.deg - 1) (by omega))
                    (hall_ne (g.deg - 2) (by omega)) with h0 | h1
                · have hle : R' 0 ⟨w (g.deg - 1), hu⟩ ⟨w (g.deg - 2), g.hw_ne2 (g.deg - 2)⟩ := by
                    simpa only [hdeg_s] using (hg_sf (g.deg - 2) (by omega)).1
                  exact ⟨(hR'.lin 0).trans _ _ _ hle h0.1,
                    fun h' ↦ h0.2 ((hR'.lin 0).trans _ _ _ h' hle)⟩
                · exfalso; exact hv_lt_wi.2 (by simpa only [hdeg_s] using h1.1)
          have hv3_lt_wi : R' 0 v₃' ⟨w i, hu⟩ := by
            have hm := hw_mono0 i (g.deg - 1) (by omega) (by omega)
            have hv3_w : (⟨w (g.deg - 1), g.hw_ne2 (g.deg - 1)⟩ : ({v₂}ᶜ : Set V)) = v₃' :=
              Subtype.ext g.hw_last
            rwa [hv3_w] at hm
          exact ⟨0, (linearOrderInsertCut_strict_mem_mem ({v₂}ᶜ) hu hv).mpr hwi_lt_v,
            (linearOrderInsertCut_strict_nmem_mem ({v₂}ᶜ) hv2_nmem hv).mpr
              (fun hc ↦ hwi_lt_v.2 ((hR'.lin 0).trans _ _ _ hc hv3_lt_wi))⟩
  refine ⟨R,
    { lin := hlin
      vv := fun u v huv ↦ by
        by_cases hu : u ∈ ({v₂}ᶜ : Set V) <;> by_cases hv : v ∈ ({v₂}ᶜ : Set V)
        · obtain ⟨k, hk1, hk2⟩ := hR'.vv ⟨u, hu⟩ ⟨v, hv⟩ (fun h ↦ huv (congrArg Subtype.val h))
          exact ⟨k, (linearOrderInsertCut_strict_mem_mem ({v₂}ᶜ) hv hu).mpr ⟨hk1, hk2⟩⟩
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hv; subst hv
          by_cases hu0 : u = v₀
          · subst hu0
            refine ⟨0, (linearOrderInsertCut_strict_nmem_mem ({v₂}ᶜ) hv2_nmem hu).mpr fun h ↦ ?_⟩
            rw [hv₀'_mk] at h
            exact g.hv₃₀ ((congrArg Subtype.val ((hR'.lin 0).antisymm v₀' v₃' h
              (hR'.max_R0 v₃')).symm).trans hv₀'_val)
          · refine ⟨1, (linearOrderInsertCut_strict_nmem_mem ({v₂}ᶜ) hv2_nmem hu).mpr fun h ↦ ?_⟩
            exact hu0 ((congrArg Subtype.val h).trans hv₀'_val)
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hu; subst hu
          exact ⟨2, (linearOrderInsertCut_strict_mem_nmem ({v₂}ᶜ) hv hv2_nmem).mpr trivial⟩
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hu hv
          exact (huv (hu.trans hv.symm)).elim
      ev := fun u w' v hadj hvu hvw ↦ by
        by_cases hv : v ∈ ({v₂}ᶜ : Set V)
        · by_cases hu : u ∈ ({v₂}ᶜ : Set V) <;> by_cases hw : w' ∈ ({v₂}ᶜ : Set V)
          · obtain ⟨k, h1, h2, h3, h4⟩ := hR'.ev ⟨u, hu⟩ ⟨w', hw⟩ ⟨v, hv⟩ hadj
              (fun h ↦ hvu (congrArg Subtype.val h)) (fun h ↦ hvw (congrArg Subtype.val h))
            have h12 := (linearOrderInsertCut_strict_mem_mem ({v₂}ᶜ) (R₁ := R' k) (R₂ := S₂)
              (C := C k) hu hv).mpr ⟨h1, h2⟩
            have h34 := (linearOrderInsertCut_strict_mem_mem ({v₂}ᶜ) (R₁ := R' k) (R₂ := S₂)
              (C := C k) hw hv).mpr ⟨h3, h4⟩
            exact ⟨k, h12.1, h12.2, h34.1, h34.2⟩
          · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hw; subst hw
            obtain ⟨k, h1, h2⟩ := hev_v2 u v hadj hv hvu; exact ⟨k, h1.1, h1.2, h2.1, h2.2⟩
          · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hu; subst hu
            obtain ⟨k, h1, h2⟩ := hev_v2 w' v hadj.symm hv hvw; exact ⟨k, h2.1, h2.2, h1.1, h1.2⟩
          · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hu hw
            exact (hadj.ne (hu.trans hw.symm)).elim
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hv; subst hv
          have hu : u ∈ ({v₂}ᶜ : Set V) := fun h ↦ hvu h.symm
          have hw : w' ∈ ({v₂}ᶜ : Set V) := fun h ↦ hvw h.symm
          have h12 := (linearOrderInsertCut_strict_mem_nmem ({v₂}ᶜ) (R₁ := R' 2) (R₂ := S₂)
            (C := C 2) hu hv2_nmem).mpr trivial
          have h34 := (linearOrderInsertCut_strict_mem_nmem ({v₂}ᶜ) (R₁ := R' 2) (R₂ := S₂)
            (C := C 2) hw hv2_nmem).mpr trivial
          exact ⟨2, h12.1, h12.2, h34.1, h34.2⟩
      min_R0 := hmin_R0, max_R0 := hmax_R0, min_R1 := hmin_R1, max_R1 := hmax_R1
      min_R2 := ⟨by
          dsimp only [R]; rw [linearOrderInsertCut_mem_mem ({v₂}ᶜ) g.hv₁₂ g.hv₀₂, hv₁'_mk, hv₀'_mk]
          exact hR'.min_R2.1,
        fun z hz1 hz0 ↦ by
          by_cases hz : z ∈ ({v₂}ᶜ : Set V)
          · have hres := hR'.min_R2.2 ⟨z, hz⟩
              (fun h ↦ hz1 ((congrArg Subtype.val h).trans hv₁'_val))
              (fun h ↦ hz0 ((congrArg Subtype.val h).trans hv₀'_val))
            dsimp only [R]; rw [linearOrderInsertCut_mem_mem ({v₂}ᶜ) g.hv₀₂ hz, hv₀'_mk]; exact hres
          · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hz; subst hz
            dsimp only [R]; rw [linearOrderInsertCut_mem_nmem ({v₂}ᶜ) g.hv₀₂ hv2_nmem]; trivial⟩
      outer_mono := fun d hd hne ↦ by
        obtain ⟨⟨j, hj⟩, rfl⟩ := (g.hsame d).mp hd
        have hval : (⟨j, hj⟩ : Fin g.m).val = j := rfl; rw [hval] at hne ⊢
        have hj0 : j ≠ 0 := fun h ↦ hne (by simp [h])
        by_cases hjm2 : j < g.m - 2
        · obtain ⟨hfst2, hsnd2, hsf_d', hne_d'⟩ := hd_arc_outer j hj0 hjm2
          have hm := hR'.outer_mono _ hsf_d' hne_d'
          exact ⟨(linearOrderInsertCut_mem_mem ({v₂}ᶜ) hfst2 hsnd2).mpr hm.1,
            (linearOrderInsertCut_mem_mem ({v₂}ᶜ) hsnd2 hfst2).mpr hm.2⟩
        · have hm := g.hm3
          rcases (by omega : j = g.m - 2 ∨ j = g.m - 1) with rfl | rfl
          · have hfst : ((M.facePerm ^ (g.m - 2)) d_out).fst = v₃ := rfl
            have hsnd : ((M.facePerm ^ (g.m - 2)) d_out).snd = v₂ := by
              rw [← M.facePerm_fst]; exact congrArg (fun x : G.Dart ↦ x.fst) g.hfp_prev2
            dsimp only [R]; rw [hfst, hsnd]
            refine ⟨(linearOrderInsertCut_mem_nmem ({v₂}ᶜ) g.hv₃₂ hv2_nmem).mpr ?_,
              (linearOrderInsertCut_nmem_mem ({v₂}ᶜ) hv2_nmem g.hv₃₂).mpr ?_⟩
            · dsimp only [C]; rw [hv₃'_mk]; exact (hR'.lin 0).refl _
            · dsimp only [C]; exact fun h ↦ g.hv₃₀ ((congrArg Subtype.val h).trans hv₀'_val)
          · have hfst : ((M.facePerm ^ (g.m - 1)) d_out).fst = v₂ := by rw [g.hd_prev_eq]
            have hsnd : ((M.facePerm ^ (g.m - 1)) d_out).snd = v₀ := by
              rw [g.hd_prev_eq, ← M.facePerm_fst d_prev, g.hfp_prev]
            dsimp only [R]; rw [hfst, hsnd]
            refine ⟨(linearOrderInsertCut_nmem_mem ({v₂}ᶜ) hv2_nmem g.hv₀₂).mpr ?_,
              (linearOrderInsertCut_mem_nmem ({v₂}ᶜ) g.hv₀₂ hv2_nmem).mpr hv₀'_mk⟩
            dsimp only [C]; rw [hv₀'_mk]
            exact fun h ↦ g.hv₃₀ ((congrArg Subtype.val ((hR'.lin 0).antisymm v₀' v₃' h
              (hR'.max_R0 v₃')).symm).trans hv₀'_val)
      outer_cov := fun d hd hne z hz1 hz2 ↦ by
        obtain ⟨⟨j, hj⟩, rfl⟩ := (g.hsame d).mp hd
        have hval : (⟨j, hj⟩ : Fin g.m).val = j := rfl; rw [hval] at hne hz1 hz2 ⊢
        have hj0 : j ≠ 0 := fun h ↦ hne (by simp [h])
        by_cases hjm2 : j < g.m - 2
        · obtain ⟨hfst2, hsnd2, hsf_d', hne_d'⟩ := hd_arc_outer j hj0 hjm2
          by_cases hz : z ∈ ({v₂}ᶜ : Set V)
          · rcases hR'.outer_cov _ hsf_d' hne_d' ⟨z, hz⟩ (fun h ↦ hz1 (congrArg Subtype.val h))
                (fun h ↦ hz2 (congrArg Subtype.val h)) with h0 | h1
            exacts [Or.inl ((linearOrderInsertCut_strict_mem_mem ({v₂}ᶜ) hsnd2 hz).mpr h0),
              Or.inr ((linearOrderInsertCut_strict_mem_mem ({v₂}ᶜ) hfst2 hz).mpr h1)]
          · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hz; subst hz; left
            refine (linearOrderInsertCut_strict_mem_nmem ({v₂}ᶜ) hsnd2 hv2_nmem).mpr ?_
            have hsnd_eq : ((M.facePerm ^ j) d_out).snd = ((M.facePerm ^ (j + 1)) d_out).fst := by
              rw [← M.facePerm_fst]; change ((M.facePerm * M.facePerm ^ j) d_out).fst = _
              rw [← pow_succ']
            simpa [hsnd_eq] using hd_arc_mono (j + 1) (by omega) (by omega)
        · have hm := g.hm3
          rcases (by omega : j = g.m - 2 ∨ j = g.m - 1) with rfl | rfl
          · have hfst : ((M.facePerm ^ (g.m - 2)) d_out).fst = v₃ := rfl
            have hsnd : ((M.facePerm ^ (g.m - 2)) d_out).snd = v₂ := by
              rw [← M.facePerm_fst]; exact congrArg (fun x : G.Dart ↦ x.fst) g.hfp_prev2
            rw [hfst] at hz1 ⊢; rw [hsnd] at hz2 ⊢
            have hz : z ∈ ({v₂}ᶜ : Set V) := fun h ↦ hz2 h
            by_cases h0 : R' 0 v₃' ⟨z, hz⟩
            · left; refine (linearOrderInsertCut_strict_nmem_mem ({v₂}ᶜ) hv2_nmem hz).mpr
                fun hc ↦ hz1 (congrArg Subtype.val ((hR'.lin 0).antisymm _ _ h0 hc).symm)
            · right; refine (linearOrderInsertCut_strict_mem_mem ({v₂}ᶜ) g.hv₃₂ hz).mpr ?_
              have hne_z : (⟨z, hz⟩ : ({v₂}ᶜ : Set V)) ≠ v₃' :=
                fun h ↦ hz1 (congrArg Subtype.val h)
              have hnot1 : ¬ R' 1 ⟨z, hz⟩ v₃' := fun h1 ↦ h0 (hlt_R1_imp_R0 h1 hne_z).1
              exact ⟨(hR'.lin 1).total v₃' ⟨z, hz⟩ |>.resolve_right hnot1, hnot1⟩
          · have hfst : ((M.facePerm ^ (g.m - 1)) d_out).fst = v₂ := by rw [g.hd_prev_eq]
            have hsnd : ((M.facePerm ^ (g.m - 1)) d_out).snd = v₀ := by
              rw [g.hd_prev_eq, ← M.facePerm_fst d_prev, g.hfp_prev]
            rw [hfst] at hz1 ⊢; rw [hsnd] at hz2 ⊢
            have hz : z ∈ ({v₂}ᶜ : Set V) := fun h ↦ hz1 h; right
            exact (linearOrderInsertCut_strict_nmem_mem ({v₂}ᶜ) hv2_nmem hz).mpr
              (fun h ↦ hz2 ((congrArg Subtype.val h).trans hv₀'_val)) }⟩

end DeleteVertexShelling

/-! ### 4. Concrete `K_3` Witnesses -/

section CompleteGraphFin3Witness

private lemma completeGraph_isVertexConnected_two {n : ℕ} (hn : 3 ≤ n) :
    (completeGraph (Fin n)).IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff_card]; refine ⟨by simpa using hn, fun v ↦ ?_⟩
  let w : Fin n := if hlt : v.1 + 1 < n then ⟨v.1 + 1, hlt⟩ else ⟨0, by omega⟩
  have hw_ne : w ≠ v := by
    have hv := v.isLt; dsimp only [w]
    split_ifs with hlt <;> intro h <;> have hv' := congrArg Fin.val h <;> dsimp at hv' <;> omega
  exact @SimpleGraph.Connected.mk _ _ (fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rfl
    · exact SimpleGraph.Adj.reachable (fun h ↦ hab (Subtype.ext h))) ⟨⟨w, hw_ne⟩⟩

private lemma exists_k3_planarMap :
    ∃ (_ : PlanarMap (completeGraph (Fin 3))) (_ : (completeGraph (Fin 3)).Dart), True := by
  have h2_4 : (completeGraph (Fin 4)).IsVertexConnected 2 :=
    completeGraph_isVertexConnected_two (by decide)
  obtain ⟨M4⟩ := exists_planarMap_completeGraph_fin4
  let e : ((completeGraph (Fin 4)).induce ({(3 : Fin 4)}ᶜ : Set (Fin 4))) ≃g
      completeGraph (Fin 3) :=
    { toFun := fun x ↦ ⟨x.1.1, by
        have hlt := x.1.isLt; have hne : x.1.1 ≠ 3 := fun h ↦ x.2 (Fin.ext h); omega⟩
      invFun := fun i ↦ ⟨i.castSucc, fun h ↦ by
        have hv := congrArg Fin.val h; have hlt := i.isLt; dsimp at hv; omega⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl), right_inv := fun _ ↦ Fin.ext rfl
      map_rel_iff' := ⟨fun h hab ↦ h (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hab)),
        fun h hab ↦ h (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hab))⟩ }
  exact ⟨(M4.deleteVertex h2_4 (3 : Fin 4)).ofIso e, ⟨(0, 1), by decide⟩, trivial⟩

/-- Non-degenerate witness on `K_3` (`completeGraph (Fin 3)`): constructs an explicit
`PlanarMap` on `K_3` together with a `SchnyderWood`. -/
theorem exists_schnyderWood_completeGraph_fin3 :
    ∃ (M : PlanarMap (completeGraph (Fin 3))) (d_out : (completeGraph (Fin 3)).Dart),
      Nonempty (SchnyderWood M d_out) :=
  let ⟨M3, d0, _⟩ := exists_k3_planarMap
  ⟨M3, d0, schnyderWood_nearTri_card_three
    (completeGraph_isVertexConnected_two (by decide)) (by simp) M3 d0⟩

/-- Non-degenerate witness on `K_3` (`completeGraph (Fin 3)`): constructs an explicit
`PlanarMap` on `K_3` together with an `IsNearTriRealizer`. -/
theorem exists_nearTriRealizer_completeGraph_fin3 :
    ∃ (M : PlanarMap (completeGraph (Fin 3))) (d_out : (completeGraph (Fin 3)).Dart),
      ∃ R : Fin 3 → Fin 3 → Fin 3 → Prop, IsNearTriRealizer M d_out R :=
  let ⟨M3, d0, _⟩ := exists_k3_planarMap
  ⟨M3, d0, nearTriRealizer_card_three
    (completeGraph_isVertexConnected_two (by decide)) (by simp) M3 d0⟩

end CompleteGraphFin3Witness

end PaperLib.Order.Dimension
