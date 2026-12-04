/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import TauCeti.Combinatorics.Graph.Incidence.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism

import TauCeti.Combinatorics.Graph.Connectivity.Walk.Isomorphism
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Uniform Subdivisions of Multigraphs

This module defines the multigraph degree `Graph.multigraphDegree` (counting each incident edge once
and each loop twice) and the uniform `t`-subdivision `Graph.subdivide` (`t ≥ 1`) of a multigraph
`K : Graph W E`, obtained by replacing each actual edge `e ∈ E(K)` with an internally
vertex-disjoint path of length `t` between its endpoints.

We establish independence of the `t`-subdivision up to multigraph isomorphism under reversing
ordered edge endpoints (`Graph.subdivideWithIso`), compute the exact vertex cardinality
`|V(K)| + (t - 1) * |E(K)|` (`Graph.card_subdivideVertex`) and strict vertex-count growth for
`t ≥ 2` when `K` is nonempty and every actual vertex has multigraph degree at least `1`
(`Graph.card_lt_card_subdivideVertex`), and prove the simplicity obstructions and cycle-expansion
theorems when `K.subdivide t ht` embeds as a subgraph of a simple host graph `G`
(`Graph.loopless_of_subgraph_iso_subdivide`, `Graph.simple_of_subgraph_iso_subdivide`,
`Graph.exists_cycle_mul_of_subgraph_iso_subdivide`), together with concrete witnesses on the
`3`-cycle graph and a single-loop bouquet.

## Main declarations

* `Graph.multigraphDegree`, `Graph.multigraphDegree_def`,
  `Graph.incidenceCount_le_multigraphDegree`,
  `Graph.multigraphDegree_eq_incidenceCount_of_loopless`: multigraph vertex degree counting loops
  twice and comparison with `Graph.incidenceCount`.
* `Graph.SubdivideVertex`, `Graph.SubdivideEdge`, `Graph.subdivide`, `Graph.vertexSet_subdivide`,
  `Graph.edgeSet_subdivide`, `Graph.subdivide_isLink_iff`: uniform `t`-subdivision of a multigraph.
* `Graph.subdivideWith`, `Graph.subdivideWithIso`: independence of the `t`-subdivision up to
  multigraph isomorphism under changing the ordered endpoint orientation of edges.
* `Graph.card_subdivideVertex`, `Graph.card_lt_card_subdivideVertex`: vertex-count formula and
  strict vertex growth for `t ≥ 2`.
* `Graph.loopless_of_subgraph_iso_subdivide`, `Graph.simple_of_subgraph_iso_subdivide`,
  `Graph.exists_cycle_mul_of_subgraph_iso_subdivide`: absence of loops, absence of parallel edges,
  and `t`-fold cycle expansion when `K.subdivide t ht` is isomorphic to a subgraph of a simple
  graph.
* `Graph.subdivide_cycleGraph_three_two_has_cycle_six`, `Graph.subdivide_bouquet_has_cycle`,
  `Graph.cycleGraph_six_subdivide_witness`: concrete cycle, simplicity, and subgraph-embedding
  witnesses on `cycleGraph 3`, `cycleGraph 6`, and a single-loop bouquet.
-/

public section

open Set
open scoped Graph Sym2

namespace Graph

section Degree

variable {W E : Type*} (K : Graph W E)

/-- The multigraph degree of a vertex `x` in `K`, counting each incident edge once and each loop
at `x` a second time. -/
noncomputable def multigraphDegree (x : W) : ℕ :=
  (K.incidenceSet x).ncard + (K.loopSet x).ncard

/-- Definitional unfolding of `Graph.multigraphDegree`. -/
theorem multigraphDegree_def (x : W) :
    K.multigraphDegree x = (K.incidenceSet x).ncard + (K.loopSet x).ncard := by
  unfold multigraphDegree; rfl

/-- The incidence count at a vertex is bounded above by its multigraph degree. -/
theorem incidenceCount_le_multigraphDegree (x : W) :
    K.incidenceCount x ≤ K.multigraphDegree x := by
  rw [multigraphDegree_def, incidenceCount_def]
  exact Nat.le_add_right _ _

/-- On a loopless multigraph, the multigraph degree equals the incidence count. -/
@[simp]
theorem multigraphDegree_eq_incidenceCount_of_loopless [K.Loopless] (x : W) :
    K.multigraphDegree x = K.incidenceCount x := by
  simp [multigraphDegree_def, incidenceCount_def]

end Degree

section Construction

variable {W E : Type*} (K : Graph W E)

/-- The vertex type of the `t`-subdivision of `K`, consisting of the actual vertices of `K`
together with `t - 1` internal vertices for each actual edge of `K`. -/
abbrev SubdivideVertex (t : ℕ) : Type _ :=
  K.vertexSet ⊕ (K.edgeSet × Fin (t - 1))

/-- The edge type of the `t`-subdivision of `K`, consisting of `t` segment edges for each actual
edge of `K`. -/
abbrev SubdivideEdge (t : ℕ) : Type _ :=
  K.edgeSet × Fin t

/-- The chosen initial actual vertex of an actual edge `e` in `K`. -/
noncomputable def subdivideFst (e : K.edgeSet) : K.vertexSet :=
  ⟨(K.exists_isLink_of_mem_edgeSet e.2).choose,
    (K.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec.left_mem⟩

/-- The chosen terminal actual vertex of an actual edge `e` of `K`. -/
noncomputable def subdivideSnd (e : K.edgeSet) : K.vertexSet :=
  ⟨(K.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose,
    (K.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec.right_mem⟩

/-- Each actual edge `e` of `K` links `K.subdivideFst e` and `K.subdivideSnd e`. -/
theorem isLink_subdivideFst_subdivideSnd (e : K.edgeSet) :
    K.IsLink e.1 (K.subdivideFst e).1 (K.subdivideSnd e).1 :=
  (K.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec

/-- The left endpoint of the `i`-th segment `(e, i)` under a chosen initial-endpoint map `fst`. -/
def subdivideWithEdgeLeft (t : ℕ) (fst : K.edgeSet → K.vertexSet)
    (e : K.edgeSet) (i : Fin t) : K.SubdivideVertex t :=
  if hi : i.1 = 0 then
    Sum.inl (fst e)
  else
    Sum.inr (e, ⟨i.1 - 1, by omega⟩)

/-- The right endpoint of the `i`-th segment `(e, i)` under a chosen terminal-endpoint map `snd`. -/
def subdivideWithEdgeRight (t : ℕ) (snd : K.edgeSet → K.vertexSet)
    (e : K.edgeSet) (i : Fin t) : K.SubdivideVertex t :=
  if hi : i.1 + 1 < t then
    Sum.inr (e, ⟨i.1, by omega⟩)
  else
    Sum.inl (snd e)

/-- The `t`-subdivision of `K` built with respect to a given choice of ordered endpoints
`(fst e, snd e)` for every actual edge `e` of `K`. -/
@[expose] def subdivideWith (t : ℕ) (ht : 1 ≤ t) (fst snd : K.edgeSet → K.vertexSet) :
    Graph (K.SubdivideVertex t) (K.SubdivideEdge t) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink f x y := 1 ≤ t ∧
    ((x = K.subdivideWithEdgeLeft t fst f.1 f.2 ∧
      y = K.subdivideWithEdgeRight t snd f.1 f.2) ∨
    (x = K.subdivideWithEdgeRight t snd f.1 f.2 ∧
      y = K.subdivideWithEdgeLeft t fst f.1 f.2))
  isLink_symm := fun _ _ ↦ ⟨by rintro x y ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨h, by simp⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro f x y v w ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp [h1, h2]
  edge_mem_iff_exists_isLink := fun f ↦
    ⟨fun _ ↦ ⟨K.subdivideWithEdgeLeft t fst f.1 f.2, K.subdivideWithEdgeRight t snd f.1 f.2,
      ht, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ f⟩
  left_mem_of_isLink := by
    intro _ _ _ _
    exact Set.mem_univ _

/-- The actual vertex set of `K.subdivideWith t ht fst snd` is `Set.univ`. -/
@[simp]
theorem vertexSet_subdivideWith (t : ℕ) (ht : 1 ≤ t) (fst snd : K.edgeSet → K.vertexSet) :
    V(K.subdivideWith t ht fst snd) = Set.univ :=
  rfl

/-- The actual edge set of `K.subdivideWith t ht fst snd` is `Set.univ`. -/
@[simp]
theorem edgeSet_subdivideWith (t : ℕ) (ht : 1 ≤ t) (fst snd : K.edgeSet → K.vertexSet) :
    E(K.subdivideWith t ht fst snd) = Set.univ :=
  rfl

/-- Characterization of the link relation in `K.subdivideWith t ht fst snd`. -/
theorem subdivideWith_isLink_iff (t : ℕ) (ht : 1 ≤ t) (fst snd : K.edgeSet → K.vertexSet)
    (f : K.SubdivideEdge t) (x y : K.SubdivideVertex t) :
    (K.subdivideWith t ht fst snd).IsLink f x y ↔
      (x = K.subdivideWithEdgeLeft t fst f.1 f.2 ∧
        y = K.subdivideWithEdgeRight t snd f.1 f.2) ∨
      (x = K.subdivideWithEdgeRight t snd f.1 f.2 ∧
        y = K.subdivideWithEdgeLeft t fst f.1 f.2) :=
  and_iff_right ht

/-- The left endpoint of the `i`-th segment `(e, i)` in `K.subdivide t ht`. -/
noncomputable def subdivideEdgeLeft (t : ℕ) (e : K.edgeSet) (i : Fin t) :
    K.SubdivideVertex t :=
  K.subdivideWithEdgeLeft t K.subdivideFst e i

/-- The right endpoint of the `i`-th segment `(e, i)` in `K.subdivide t ht`. -/
noncomputable def subdivideEdgeRight (t : ℕ) (e : K.edgeSet) (i : Fin t) :
    K.SubdivideVertex t :=
  K.subdivideWithEdgeRight t K.subdivideSnd e i

/-- The uniform `t`-subdivision of a multigraph `K` (for `t ≥ 1`), obtained by replacing each
actual edge `e` of `K` with a path of length `t` between its endpoints. -/
@[expose] noncomputable def subdivide (t : ℕ) (ht : 1 ≤ t) :
    Graph (K.SubdivideVertex t) (K.SubdivideEdge t) :=
  K.subdivideWith t ht K.subdivideFst K.subdivideSnd

/-- The actual vertex set of `K.subdivide t ht` is `Set.univ`. -/
@[simp]
theorem vertexSet_subdivide (t : ℕ) (ht : 1 ≤ t) :
    V(K.subdivide t ht) = Set.univ :=
  rfl

/-- The actual edge set of `K.subdivide t ht` is `Set.univ`. -/
@[simp]
theorem edgeSet_subdivide (t : ℕ) (ht : 1 ≤ t) :
    E(K.subdivide t ht) = Set.univ :=
  rfl

/-- Characterization of the link relation in `K.subdivide t ht`. -/
theorem subdivide_isLink_iff (t : ℕ) (ht : 1 ≤ t) (f : K.SubdivideEdge t)
    (x y : K.SubdivideVertex t) :
    (K.subdivide t ht).IsLink f x y ↔
      (x = K.subdivideEdgeLeft t f.1 f.2 ∧ y = K.subdivideEdgeRight t f.1 f.2) ∨
      (x = K.subdivideEdgeRight t f.1 f.2 ∧ y = K.subdivideEdgeLeft t f.1 f.2) :=
  and_iff_right ht

/-- Characterization of the link relation in `K.subdivide t ht` as an unordered pair equality. -/
theorem subdivide_isLink_iff_sym2_eq (t : ℕ) (ht : 1 ≤ t) (f : K.SubdivideEdge t)
    (x y : K.SubdivideVertex t) :
    (K.subdivide t ht).IsLink f x y ↔
      s(x, y) = s(K.subdivideEdgeLeft t f.1 f.2, K.subdivideEdgeRight t f.1 f.2) := by
  rw [subdivide_isLink_iff, Sym2.eq_iff]

/-- For `t = 1`, the unique segment `(e, 0)` links `K.subdivideFst e` and `K.subdivideSnd e`. -/
theorem subdivide_isLink_of_eq_one (e : K.edgeSet) :
    (K.subdivide 1 le_rfl).IsLink (e, ⟨0, Nat.zero_lt_one⟩)
      (Sum.inl (K.subdivideFst e)) (Sum.inl (K.subdivideSnd e)) := by
  rw [subdivide_isLink_iff]
  left
  simp [subdivideEdgeLeft, subdivideEdgeRight, subdivideWithEdgeLeft, subdivideWithEdgeRight]

/-- For `t ≥ 2`, the initial segment `(e, 0)` links `K.subdivideFst e` to the first internal
vertex `(e, 0)`. -/
theorem subdivide_isLink_zero (t : ℕ) (ht : 2 ≤ t) (e : K.edgeSet) :
    (K.subdivide t (by omega)).IsLink (e, ⟨0, by omega⟩)
      (Sum.inl (K.subdivideFst e)) (Sum.inr (e, ⟨0, by omega⟩)) := by
  rw [subdivide_isLink_iff]
  left
  simp [subdivideEdgeLeft, subdivideEdgeRight, subdivideWithEdgeLeft, subdivideWithEdgeRight,
    show (0 : ℕ) + 1 < t by omega]

/-- For `t ≥ 2` and `0 < i < t - 1`, segment `(e, i)` links internal vertices `(e, i - 1)` and
`(e, i)`. -/
theorem subdivide_isLink_internal (t : ℕ) (ht : 2 ≤ t) (e : K.edgeSet)
    (i : ℕ) (hi0 : 0 < i) (hit : i + 1 < t) :
    (K.subdivide t (by omega)).IsLink (e, ⟨i, by omega⟩)
      (Sum.inr (e, ⟨i - 1, by omega⟩)) (Sum.inr (e, ⟨i, by omega⟩)) := by
  rw [subdivide_isLink_iff]
  left
  simp [subdivideEdgeLeft, subdivideEdgeRight, subdivideWithEdgeLeft, subdivideWithEdgeRight,
    Nat.ne_of_gt hi0, hit]

/-- For `t ≥ 2`, the final segment `(e, t - 1)` links the last internal vertex `(e, t - 2)` to
`K.subdivideSnd e`. -/
theorem subdivide_isLink_last (t : ℕ) (ht : 2 ≤ t) (e : K.edgeSet) :
    (K.subdivide t (by omega)).IsLink (e, ⟨t - 1, by omega⟩)
      (Sum.inr (e, ⟨t - 2, by omega⟩)) (Sum.inl (K.subdivideSnd e)) := by
  rw [subdivide_isLink_iff]
  left
  have hne : t - 1 ≠ 0 := by omega
  have hnot : ¬ ((t - 1) + 1 < t) := by omega
  have hsub : (t - 1) - 1 = t - 2 := by omega
  simp [subdivideEdgeLeft, subdivideEdgeRight, subdivideWithEdgeLeft, subdivideWithEdgeRight,
    hne, hnot, hsub]

/-- Up to multigraph isomorphism, the `t`-subdivision of `K` does not depend on the choice of
ordered endpoints for each edge: reversing the endpoints of an edge reverses its internal vertex
and segment indices. -/
noncomputable def subdivideWithIso (t : ℕ) (ht : 1 ≤ t)
    (fst₁ snd₁ : K.edgeSet → K.vertexSet)
    (hlink₁ : ∀ e : K.edgeSet, K.IsLink e.1 (fst₁ e).1 (snd₁ e).1)
    (fst₂ snd₂ : K.edgeSet → K.vertexSet)
    (hlink₂ : ∀ e : K.edgeSet, K.IsLink e.1 (fst₂ e).1 (snd₂ e).1) :
    Graph.Iso (K.subdivideWith t ht fst₁ snd₁)
      (K.subdivideWith t ht fst₂ snd₂) := by
  classical
  let rev : K.edgeSet → Prop := fun e ↦ ¬ (fst₁ e = fst₂ e ∧ snd₁ e = snd₂ e)
  let vMap : K.SubdivideVertex t → K.SubdivideVertex t
    | Sum.inl v => Sum.inl v
    | Sum.inr (e, i) =>
      if rev e then Sum.inr (e, ⟨(t - 2) - i.1, by omega⟩) else Sum.inr (e, i)
  have hvMap : ∀ x, vMap (vMap x) = x := by
    rintro (v | ⟨e, i⟩)
    · rfl
    · by_cases h : rev e
      · simp only [vMap, h, ↓reduceIte]
        let i' : Fin (t - 1) := ⟨(t - 2) - ((t - 2) - i.1), by omega⟩
        have hi' : i'.val = (t - 2) - ((t - 2) - i.1) := rfl
        have hi : i.val < t - 1 := i.2
        exact congrArg (fun x : Fin (t - 1) ↦ (Sum.inr (e, x) : K.SubdivideVertex t))
          (Fin.ext (by omega : i'.val = i.val))
      · simp only [vMap, h, ↓reduceIte]
  let vEquiv : K.SubdivideVertex t ≃ K.SubdivideVertex t :=
    { toFun := vMap
      invFun := vMap
      left_inv := hvMap
      right_inv := hvMap }
  let eMap : K.SubdivideEdge t → K.SubdivideEdge t
    | (e, j) => if rev e then (e, ⟨(t - 1) - j.1, by omega⟩) else (e, j)
  have heMap : ∀ f, eMap (eMap f) = f := by
    rintro ⟨e, j⟩
    by_cases h : rev e
    · simp only [eMap, h, ↓reduceIte]
      let j' : Fin t := ⟨(t - 1) - ((t - 1) - j.1), by omega⟩
      have hj' : j'.val = (t - 1) - ((t - 1) - j.1) := rfl
      have hj : j.val < t := j.2
      exact congrArg (fun x : Fin t ↦ ((e, x) : K.SubdivideEdge t))
        (Fin.ext (by omega : j'.val = j.val))
    · simp only [eMap, h, ↓reduceIte]
  let eEquiv : K.SubdivideEdge t ≃ K.SubdivideEdge t :=
    { toFun := eMap
      invFun := eMap
      left_inv := heMap
      right_inv := heMap }
  refine
    { vertexEquiv := Equiv.subtypeEquiv vEquiv (fun _ ↦ by simp)
      edgeEquiv := Equiv.subtypeEquiv eEquiv (fun _ ↦ by simp)
      map_isLink_iff := ?_ }
  rintro ⟨⟨e, j⟩, -⟩ ⟨x, -⟩ ⟨y, -⟩
  simp only [subdivideWith_isLink_iff, Equiv.subtypeEquiv_apply, ← Sym2.eq_iff]
  change s(vEquiv x, vEquiv y) =
      s(K.subdivideWithEdgeLeft t fst₂ (eEquiv (e, j)).1 (eEquiv (e, j)).2,
        K.subdivideWithEdgeRight t snd₂ (eEquiv (e, j)).1 (eEquiv (e, j)).2) ↔
    s(x, y) = s(K.subdivideWithEdgeLeft t fst₁ e j, K.subdivideWithEdgeRight t snd₁ e j)
  have hjlt : j.1 < t := j.2
  by_cases hrev : rev e
  · have hswap : fst₁ e = snd₂ e ∧ snd₁ e = fst₂ e := by
      rcases (hlink₁ e).eq_and_eq_or_eq_and_eq (hlink₂ e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ⟨Subtype.ext h1, Subtype.ext h2⟩ hrev
      · exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    let j' : Fin t := ⟨(t - 1) - j.1, by omega⟩
    have hj' : j'.1 = (t - 1) - j.1 := rfl
    have heq_e : eEquiv (e, j) = (e, j') := by
      simp [eEquiv, eMap, hrev, j']
    rw [heq_e]
    have hleft : vEquiv (K.subdivideWithEdgeLeft t fst₁ e j) =
        K.subdivideWithEdgeRight t snd₂ e j' := by
      unfold subdivideWithEdgeLeft subdivideWithEdgeRight
      split_ifs with hj0 hjt
      · exfalso; omega
      · exact congrArg Sum.inl hswap.1
      · simp only [vEquiv, vMap, Equiv.coe_fn_mk, hrev, ↓reduceIte]
        let a : Fin (t - 1) := ⟨(t - 2) - (j.1 - 1), by omega⟩
        let b : Fin (t - 1) := ⟨j'.1, by omega⟩
        have ha : a.val = (t - 2) - (j.1 - 1) := rfl
        have hb : b.val = j'.1 := rfl
        exact congrArg (fun z : Fin (t - 1) ↦ (Sum.inr (e, z) : K.SubdivideVertex t))
          (Fin.ext (by omega : a.val = b.val))
      · exfalso; omega
    have hright : vEquiv (K.subdivideWithEdgeRight t snd₁ e j) =
        K.subdivideWithEdgeLeft t fst₂ e j' := by
      unfold subdivideWithEdgeRight subdivideWithEdgeLeft
      split_ifs with hjt hj0
      · exfalso; omega
      · simp only [vEquiv, vMap, Equiv.coe_fn_mk, hrev, ↓reduceIte]
        let a : Fin (t - 1) := ⟨(t - 2) - j.1, by omega⟩
        let b : Fin (t - 1) := ⟨j'.1 - 1, by omega⟩
        have ha : a.val = (t - 2) - j.1 := rfl
        have hb : b.val = j'.1 - 1 := rfl
        exact congrArg (fun z : Fin (t - 1) ↦ (Sum.inr (e, z) : K.SubdivideVertex t))
          (Fin.ext (by omega : a.val = b.val))
      · exact congrArg Sum.inl hswap.2
      · exfalso; omega
    rw [← hleft, ← hright, Sym2.eq_swap]
    simp only [Sym2.eq_iff, vEquiv.injective.eq_iff]
    tauto
  · have hsame : fst₁ e = fst₂ e ∧ snd₁ e = snd₂ e := not_not.mp hrev
    have heq_e : eEquiv (e, j) = (e, j) := by
      simp [eEquiv, eMap, hrev]
    rw [heq_e]
    have hleft : vEquiv (K.subdivideWithEdgeLeft t fst₁ e j) =
        K.subdivideWithEdgeLeft t fst₂ e j := by
      unfold subdivideWithEdgeLeft
      split_ifs
      · exact congrArg Sum.inl hsame.1
      · simp [vEquiv, vMap, hrev]
    have hright : vEquiv (K.subdivideWithEdgeRight t snd₁ e j) =
        K.subdivideWithEdgeRight t snd₂ e j := by
      unfold subdivideWithEdgeRight
      split_ifs
      · simp [vEquiv, vMap, hrev]
      · exact congrArg Sum.inl hsame.2
    rw [← hleft, ← hright]
    simp only [Sym2.eq_iff, vEquiv.injective.eq_iff]

/-- The number of vertices in the `t`-subdivision of a finite multigraph `K` is
`|V(K)| + (t - 1) * |E(K)|`. -/
theorem card_subdivideVertex (t : ℕ) [Fintype K.vertexSet] [Fintype K.edgeSet] :
    Fintype.card (K.SubdivideVertex t) =
      Fintype.card K.vertexSet + (t - 1) * Fintype.card K.edgeSet := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- For `t ≥ 2`, if `K` is finite, nonempty, and every actual vertex has multigraph degree at
least `1`, then `K.subdivide t ht` has strictly more vertices than `K`. -/
theorem card_lt_card_subdivideVertex (t : ℕ) [Fintype K.vertexSet] [Fintype K.edgeSet]
    (ht : 2 ≤ t) (hne : Nonempty K.vertexSet)
    (hdeg : ∀ x : K.vertexSet, 1 ≤ K.multigraphDegree x.1) :
    Fintype.card K.vertexSet < Fintype.card (K.SubdivideVertex t) := by
  obtain ⟨x⟩ := hne
  have hx := hdeg x
  rw [multigraphDegree_def] at hx
  have hE_nonempty : Nonempty K.edgeSet := by
    by_cases hinc : (K.incidenceSet x.1).ncard ≠ 0
    · obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hinc
      exact ⟨⟨e, K.incidenceSet_subset_edgeSet x.1 he⟩⟩
    · have hloop : (K.loopSet x.1).ncard ≠ 0 := by omega
      obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hloop
      exact ⟨⟨e, K.incidenceSet_subset_edgeSet x.1 (K.loopSet_subset_incidenceSet x.1 he)⟩⟩
  have hE_pos : 0 < Fintype.card K.edgeSet := Fintype.card_pos
  have hmul : 0 < (t - 1) * Fintype.card K.edgeSet :=
    Nat.mul_pos (by omega) hE_pos
  rw [card_subdivideVertex]
  omega

end Construction

section SubdivisionWalks

variable {W E : Type*} (K : Graph W E)

/-- The `k`-th vertex along the subdivided path of edge `e` in `K.subdivide t ht`. -/
noncomputable def subdivideWalkVert (t : ℕ) (e : K.edgeSet) (k : ℕ) :
    K.SubdivideVertex t :=
  if hk0 : k = 0 then
    Sum.inl (K.subdivideFst e)
  else if hkt : k < t then
    Sum.inr (e, ⟨k - 1, by omega⟩)
  else
    Sum.inl (K.subdivideSnd e)

/-- At `k = 0`, `K.subdivideWalkVert` evaluates to `Sum.inl (K.subdivideFst e)`. -/
@[simp]
theorem subdivideWalkVert_zero (t : ℕ) (e : K.edgeSet) :
    K.subdivideWalkVert t e 0 = Sum.inl (K.subdivideFst e) := by
  simp [subdivideWalkVert]

/-- At `k = t` (`1 ≤ t`), `K.subdivideWalkVert` evaluates to `Sum.inl (K.subdivideSnd e)`. -/
@[simp]
theorem subdivideWalkVert_self (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet) :
    K.subdivideWalkVert t e t = Sum.inl (K.subdivideSnd e) := by
  have ht0 : t ≠ 0 := by omega
  simp [subdivideWalkVert, ht0]

/-- When `1 ≤ t` and `¬ (k < t)`, `K.subdivideWalkVert` evaluates to
`Sum.inl (K.subdivideSnd e)`. -/
theorem subdivideWalkVert_of_not_lt (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet)
    {k : ℕ} (hnot : ¬ k < t) :
    K.subdivideWalkVert t e k = Sum.inl (K.subdivideSnd e) := by
  simp [subdivideWalkVert, show k ≠ 0 by omega, hnot]

private theorem subdivideWalkVert_eq_subdivideEdgeLeft (t : ℕ) (e : K.edgeSet)
    (i : ℕ) (hi : i < t) :
    K.subdivideWalkVert t e i = K.subdivideEdgeLeft t e ⟨i, hi⟩ := by
  by_cases hi0 : i = 0
  · simp [subdivideWalkVert, subdivideEdgeLeft, subdivideWithEdgeLeft, hi0]
  · simp [subdivideWalkVert, subdivideEdgeLeft, subdivideWithEdgeLeft, hi0, hi]

private theorem subdivideWalkVert_succ_eq_subdivideEdgeRight (t : ℕ) (e : K.edgeSet)
    (i : ℕ) (hi : i < t) :
    K.subdivideWalkVert t e (i + 1) = K.subdivideEdgeRight t e ⟨i, hi⟩ := by
  by_cases ht' : i + 1 < t
  · simp [subdivideWalkVert, subdivideEdgeRight, subdivideWithEdgeRight, ht']
  · simp [subdivideWalkVert, subdivideEdgeRight, subdivideWithEdgeRight, ht']

/-- Consecutive vertices `i` and `i + 1` along `K.subdivideWalkVert` are linked by segment
`(e, i)`. -/
theorem subdivideWalkVert_isLink (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet)
    (i : ℕ) (hi : i < t) :
    (K.subdivide t ht).IsLink (e, ⟨i, hi⟩)
      (K.subdivideWalkVert t e i) (K.subdivideWalkVert t e (i + 1)) := by
  rw [subdivideWalkVert_eq_subdivideEdgeLeft K t e i hi,
    subdivideWalkVert_succ_eq_subdivideEdgeRight K t e i hi, subdivide_isLink_iff]
  exact Or.inl ⟨rfl, rfl⟩

private theorem eq_of_subdivideWalkVert_eq (t : ℕ) (e : K.edgeSet)
    {r₁ r₂ : ℕ} (h₁ : r₁ ≤ t) (h₂ : r₂ ≤ t)
    (heq : K.subdivideWalkVert t e r₁ = K.subdivideWalkVert t e r₂) :
    r₁ = r₂ ∨ (K.subdivideFst e = K.subdivideSnd e ∧
      ((r₁ = 0 ∧ r₂ = t) ∨ (r₁ = t ∧ r₂ = 0))) := by
  unfold subdivideWalkVert at heq
  split_ifs at heq
  all_goals first
    | exact Or.inl (by omega)
    | cases heq
    | exact Or.inr ⟨Sum.inl.inj heq, Or.inl ⟨by omega, by omega⟩⟩
    | exact Or.inr ⟨(Sum.inl.inj heq).symm, Or.inr ⟨by omega, by omega⟩⟩
    | (have hval : r₁ - 1 = r₂ - 1 := Fin.mk.inj (Prod.mk.inj (Sum.inr.inj heq)).2
       exact Or.inl (by omega))

/-- The suffix walk from step `k` (`k ≤ t`) to the terminal vertex `K.subdivideSnd e` along the
subdivided edge `e`. -/
noncomputable def subdividePathFrom (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet) (k : ℕ) :
    (K.subdivide t ht).Walk (K.subdivideWalkVert t e k) (Sum.inl (K.subdivideSnd e)) :=
  if hkt : k < t then
    Graph.Walk.cons (e, ⟨k, hkt⟩) (K.subdivideWalkVert_isLink t ht e k hkt)
      (subdividePathFrom t ht e (k + 1))
  else
    Graph.Walk.nil.copy (K.subdivideWalkVert_of_not_lt t ht e hkt).symm rfl
termination_by t - k

private theorem length_subdividePathFrom_aux (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet) :
    ∀ (n k : ℕ), t - k = n → (K.subdividePathFrom t ht e k).length = n
  | 0, k, hn => by
    unfold subdividePathFrom
    split_ifs with hkt
    · exfalso; omega
    · rw [Graph.Walk.length_copy, Graph.Walk.length_nil]
  | n + 1, k, hn => by
    unfold subdividePathFrom
    split_ifs with hkt
    · rw [Graph.Walk.length_cons,
        length_subdividePathFrom_aux t ht e n (k + 1) (by omega)]
    · exfalso; omega

private theorem edges_subdividePathFrom_aux (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet) :
    ∀ (n k : ℕ) (hn : t - k = n),
      (K.subdividePathFrom t ht e k).edges =
        (List.finRange n).map (fun r ↦ (e, ⟨k + r.1, by have := r.2; omega⟩))
  | 0, k, hn => by
    unfold subdividePathFrom
    split_ifs with hkt
    · exfalso; omega
    · rw [Graph.Walk.edges_copy, Graph.Walk.edges_nil]
      rfl
  | n + 1, k, hn => by
    unfold subdividePathFrom
    split_ifs with hkt
    · rw [Graph.Walk.edges_cons,
        edges_subdividePathFrom_aux t ht e n (k + 1) (by omega),
        List.finRange_succ, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun r _ ↦ ?_
      have hr : r.1 < n := r.2
      simp only [Function.comp_apply, Fin.val_succ, Prod.mk.injEq, Fin.mk.injEq, true_and]
      omega
    · exfalso; omega

private theorem support_subdividePathFrom_aux (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet) :
    ∀ (n k : ℕ), t - k = n →
      (K.subdividePathFrom t ht e k).support =
        (List.finRange (n + 1)).map (fun r ↦ K.subdivideWalkVert t e (k + r.1))
  | 0, k, _ => by
    unfold subdividePathFrom
    split_ifs with hkt
    · exfalso; omega
    · rw [Graph.Walk.support_copy, Graph.Walk.support_nil, List.finRange_succ,
        List.finRange_zero, List.map_nil, List.map_cons, List.map_nil]
      simp [subdivideWalkVert, show k ≠ 0 by omega, hkt]
  | n + 1, k, _ => by
    unfold subdividePathFrom
    split_ifs with hkt
    · rw [Graph.Walk.support_cons,
        support_subdividePathFrom_aux t ht e n (k + 1) (by omega)]
      conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun r _ ↦ ?_
      simp only [Function.comp_apply, Fin.val_succ]
      congr 1
      omega
    · exfalso; omega

/-- The canonical walk of length `t` in `K.subdivide t ht` replacing an actual edge `e` of `K`
from `K.subdivideFst e` to `K.subdivideSnd e`. -/
noncomputable def subdividePath (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet) :
    (K.subdivide t ht).Walk (Sum.inl (K.subdivideFst e)) (Sum.inl (K.subdivideSnd e)) :=
  (K.subdividePathFrom t ht e 0).copy (K.subdivideWalkVert_zero t e) rfl

/-- The walk `K.subdividePath t ht e` has length `t`. -/
@[simp]
theorem length_subdividePath (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet) :
    (K.subdividePath t ht e).length = t := by
  rw [subdividePath, Graph.Walk.length_copy]
  exact K.length_subdividePathFrom_aux t ht e t 0 (Nat.sub_zero t)

/-- The edges traversed by `K.subdividePath t ht e` are `(e, 0), ..., (e, t - 1)`. -/
theorem edges_subdividePath (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet) :
    (K.subdividePath t ht e).edges = (List.finRange t).map (fun r ↦ (e, r)) := by
  rw [subdividePath, Graph.Walk.edges_copy,
    K.edges_subdividePathFrom_aux t ht e t 0 (Nat.sub_zero t)]
  refine List.map_congr_left fun r _ ↦ ?_
  ext <;> simp

/-- The vertex support of `K.subdividePath t ht e`. -/
theorem support_subdividePath (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet) :
    (K.subdividePath t ht e).support =
      (List.finRange (t + 1)).map (fun r ↦ K.subdivideWalkVert t e r.1) := by
  rw [subdividePath, Graph.Walk.support_copy,
    K.support_subdividePathFrom_aux t ht e t 0 (Nat.sub_zero t)]
  refine List.map_congr_left fun r _ ↦ ?_
  simp

/-- A segment edge `f` belongs to `K.subdividePath t ht e` if and only if `f.1 = e`. -/
@[simp]
theorem mem_edges_subdividePath_iff (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet)
    (f : K.SubdivideEdge t) :
    f ∈ (K.subdividePath t ht e).edges ↔ f.1 = e := by
  rw [edges_subdividePath, List.mem_map]
  constructor
  · rintro ⟨r, -, rfl⟩
    rfl
  · rintro rfl
    exact ⟨f.2, List.mem_finRange f.2, rfl⟩

private theorem edges_nodup_subdividePath (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet) :
    (K.subdividePath t ht e).edges.Nodup := by
  rw [edges_subdividePath]
  exact (List.nodup_finRange t).map (fun _ _ h ↦ (Prod.mk.inj h).2)

private theorem support_tail_nodup_subdividePath (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet) :
    (K.subdividePath t ht e).support.tail.Nodup := by
  rw [support_subdividePath, List.finRange_succ, List.map_cons, List.tail_cons, List.map_map]
  refine (List.nodup_finRange t).map fun r₁ r₂ heq ↦ ?_
  simp only [Function.comp_apply, Fin.val_succ] at heq
  rcases eq_of_subdivideWalkVert_eq K t e (by omega) (by omega) heq with
    h | ⟨_, ⟨h0, _⟩ | ⟨_, h0⟩⟩
  · exact Fin.ext (by omega)
  · omega
  · omega

private theorem isCycle_subdividePath_of_eq (t : ℕ) (ht : 3 ≤ t) (e : K.edgeSet)
    (heq : K.subdivideFst e = K.subdivideSnd e) :
    ((K.subdividePath t (by omega) e).copy rfl (congrArg Sum.inl heq.symm)).IsCycle := by
  rw [Graph.Walk.isCycle_def, Graph.Walk.edges_copy, Graph.Walk.support_copy]
  refine ⟨fun hnil ↦ ?_, K.edges_nodup_subdividePath t (by omega) e,
    K.support_tail_nodup_subdividePath t (by omega) e⟩
  have hlen :
      ((K.subdividePath t (by omega) e).copy rfl (congrArg Sum.inl heq.symm)).length = 0 :=
    hnil ▸ Graph.Walk.length_nil
  rw [Graph.Walk.length_copy, length_subdividePath] at hlen
  omega

private theorem isPath_subdividePath (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet)
    (hne : K.subdivideFst e ≠ K.subdivideSnd e) :
    (K.subdividePath t ht e).IsPath := by
  rw [Graph.Walk.isPath_def, support_subdividePath]
  refine (List.nodup_finRange (t + 1)).map fun r₁ r₂ heq ↦ ?_
  rcases eq_of_subdivideWalkVert_eq K t e (by omega) (by omega) heq with h | ⟨heq', _⟩
  · exact Fin.ext h
  · exact absurd heq' hne

/-- The walk of length `t` in `K.subdivide t ht` between `Sum.inl x` and `Sum.inl y` along an
actual edge `e` linking `x` and `y` in `K`. -/
noncomputable def orientedSubdividePath (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet)
    {x y : K.vertexSet} (h : K.IsLink e.1 x.1 y.1) :
    (K.subdivide t ht).Walk (Sum.inl x) (Sum.inl y) := by
  classical
  exact if hdir : K.subdivideFst e = x ∧ K.subdivideSnd e = y then
    (K.subdividePath t ht e).copy (congrArg Sum.inl hdir.1) (congrArg Sum.inl hdir.2)
  else
    have hrev : K.subdivideFst e = y ∧ K.subdivideSnd e = x := by
      rcases (K.isLink_subdivideFst_subdivideSnd e).eq_and_eq_or_eq_and_eq h with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ⟨Subtype.ext h1, Subtype.ext h2⟩ hdir
      · exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    (K.subdividePath t ht e).reverse.copy
      (congrArg Sum.inl hrev.2) (congrArg Sum.inl hrev.1)

/-- The walk `K.orientedSubdividePath t ht e h` has length `t`. -/
@[simp]
theorem length_orientedSubdividePath (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet)
    {x y : K.vertexSet} (h : K.IsLink e.1 x.1 y.1) :
    (K.orientedSubdividePath t ht e h).length = t := by
  unfold orientedSubdividePath
  split_ifs <;> simp

/-- A segment edge `f` belongs to `K.orientedSubdividePath t ht e h` if and only if `f.1 = e`. -/
@[simp]
theorem mem_edges_orientedSubdividePath_iff (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet)
    {x y : K.vertexSet} (h : K.IsLink e.1 x.1 y.1) (f : K.SubdivideEdge t) :
    f ∈ (K.orientedSubdividePath t ht e h).edges ↔ f.1 = e := by
  unfold orientedSubdividePath
  split_ifs <;> simp

private theorem isPath_orientedSubdividePath (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet)
    {x y : K.vertexSet} (h : K.IsLink e.1 x.1 y.1) (hne : x ≠ y) :
    (K.orientedSubdividePath t ht e h).IsPath := by
  have hne' : K.subdivideFst e ≠ K.subdivideSnd e := by
    intro heq
    rcases (K.isLink_subdivideFst_subdivideSnd e).eq_and_eq_or_eq_and_eq h with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (Subtype.ext (h1.symm.trans ((congrArg Subtype.val heq).trans h2)))
    · exact hne (Subtype.ext (h2.symm.trans ((congrArg Subtype.val heq).symm.trans h1)))
  unfold orientedSubdividePath
  split_ifs
  · exact (Graph.Walk.isPath_copy _ _ _).2 (K.isPath_subdividePath t ht e hne')
  · exact (Graph.Walk.isPath_copy _ _ _).2
      ((Graph.Walk.isPath_reverse _).2 (K.isPath_subdividePath t ht e hne'))

/-- Every vertex visited by `K.orientedSubdividePath t ht e h` is either `Sum.inl x`, `Sum.inl y`,
or an internal vertex `Sum.inr (e, j)`. -/
theorem mem_support_orientedSubdividePath (t : ℕ) (ht : 1 ≤ t) (e : K.edgeSet)
    {x y : K.vertexSet} (h : K.IsLink e.1 x.1 y.1) {v : K.SubdivideVertex t}
    (hv : v ∈ (K.orientedSubdividePath t ht e h).support) :
    v = Sum.inl x ∨ v = Sum.inl y ∨ ∃ j : Fin (t - 1), v = Sum.inr (e, j) := by
  unfold orientedSubdividePath at hv
  split_ifs at hv with hdir
  · rw [Graph.Walk.support_copy, support_subdividePath, List.mem_map] at hv
    obtain ⟨r, _, rfl⟩ := hv
    unfold subdivideWalkVert
    split_ifs with hr0 hrt
    · exact Or.inl (congrArg Sum.inl hdir.1)
    · exact Or.inr (Or.inr ⟨⟨r.1 - 1, by omega⟩, rfl⟩)
    · exact Or.inr (Or.inl (congrArg Sum.inl hdir.2))
  · rw [Graph.Walk.support_copy, Graph.Walk.support_reverse, List.mem_reverse,
      support_subdividePath, List.mem_map] at hv
    obtain ⟨r, _, rfl⟩ := hv
    have hrev : K.subdivideFst e = y ∧ K.subdivideSnd e = x := by
      rcases (K.isLink_subdivideFst_subdivideSnd e).eq_and_eq_or_eq_and_eq h with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ⟨Subtype.ext h1, Subtype.ext h2⟩ hdir
      · exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    unfold subdivideWalkVert
    split_ifs with hr0 hrt
    · exact Or.inr (Or.inl (congrArg Sum.inl hrev.1))
    · exact Or.inr (Or.inr ⟨⟨r.1 - 1, by omega⟩, rfl⟩)
    · exact Or.inl (congrArg Sum.inl hrev.2)

/-- Lift a walk in `K.toSimpleGraph` to a walk in `K.subdivide t ht` between the corresponding
branch vertices, replacing each step by a path of length `t`. -/
noncomputable def subdivideWalk (t : ℕ) (ht : 1 ≤ t) :
    {a b : K.vertexSet} → K.toSimpleGraph.Walk a b →
      (K.subdivide t ht).Walk (Sum.inl a) (Sum.inl b)
  | _, _, .nil => .nil
  | a, _, .cons (v := b) hab w =>
    let e : K.edgeSet := ⟨hab.2.choose, hab.2.choose_spec.edge_mem⟩
    (K.orientedSubdividePath t ht e (x := a) (y := b) hab.2.choose_spec).append
      (subdivideWalk t ht w)

/-- Lifting a walk along `t`-subdivision multiplies its length by `t`. -/
@[simp]
theorem length_subdivideWalk (t : ℕ) (ht : 1 ≤ t) {a b : K.vertexSet}
    (w : K.toSimpleGraph.Walk a b) :
    (K.subdivideWalk t ht w).length = t * w.length := by
  induction w with
  | nil => simp [subdivideWalk]
  | @cons a b c hab w ih =>
    rw [subdivideWalk, Graph.Walk.length_append, length_orientedSubdividePath, ih,
      SimpleGraph.Walk.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem mem_edges_subdivideWalk (t : ℕ) (ht : 1 ≤ t) {a b : K.vertexSet}
    (w : K.toSimpleGraph.Walk a b) {f : K.SubdivideEdge t}
    (hf : f ∈ (K.subdivideWalk t ht w).edges) :
    ∃ u v : K.vertexSet, s(u, v) ∈ w.edges ∧ K.IsLink f.1.1 u.1 v.1 := by
  induction w with
  | nil => simp [subdivideWalk] at hf
  | @cons a b c hab w ih =>
    rw [subdivideWalk, Graph.Walk.edges_append, List.mem_append] at hf
    rcases hf with hf | hf
    · rw [mem_edges_orientedSubdividePath_iff] at hf
      exact ⟨a, b, by simp, hf ▸ hab.2.choose_spec⟩
    · obtain ⟨u, v, huv, hlink⟩ := ih hf
      exact ⟨u, v, by simp [huv], hlink⟩

private theorem mem_support_subdivideWalk (t : ℕ) (ht : 1 ≤ t) {a b : K.vertexSet}
    (w : K.toSimpleGraph.Walk a b) {v : K.SubdivideVertex t}
    (hv : v ∈ (K.subdivideWalk t ht w).support) :
    (∃ z ∈ w.support, v = Sum.inl z) ∨
    (∃ (e : K.edgeSet) (j : Fin (t - 1)), v = Sum.inr (e, j) ∧
      ∃ u' v' : K.vertexSet, s(u', v') ∈ w.edges ∧ K.IsLink e.1 u'.1 v'.1) := by
  induction w with
  | nil =>
    simp only [subdivideWalk, Graph.Walk.support_nil, List.mem_singleton] at hv
    exact Or.inl ⟨_, by simp, hv⟩
  | @cons a b c hab w ih =>
    rw [subdivideWalk, Graph.Walk.support_append, List.mem_append] at hv
    rcases hv with hv | hv
    · rcases K.mem_support_orientedSubdividePath t ht _ hab.2.choose_spec hv with
        rfl | rfl | ⟨j, rfl⟩
      · exact Or.inl ⟨a, by simp, rfl⟩
      · exact Or.inl ⟨b, by simp [w.start_mem_support], rfl⟩
      · exact Or.inr ⟨_, j, rfl, a, b, by simp, hab.2.choose_spec⟩
    · rcases ih (List.mem_of_mem_tail hv) with ⟨z, hz, rfl⟩ | ⟨e, j, rfl, u', v', huv, hl⟩
      · exact Or.inl ⟨z, by simp [hz], rfl⟩
      · exact Or.inr ⟨e, j, rfl, u', v', by simp [huv], hl⟩

private theorem isPath_subdivideWalk (t : ℕ) (ht : 1 ≤ t) {a b : K.vertexSet}
    (w : K.toSimpleGraph.Walk a b) (hw : w.IsPath) :
    (K.subdivideWalk t ht w).IsPath := by
  induction w with
  | nil => simp [subdivideWalk]
  | @cons a b c hab w ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    obtain ⟨hw', ha_notMem⟩ := hw
    rw [subdivideWalk, Graph.Walk.isPath_def,
      Graph.Walk.support_append_eq_support_dropLast_append, List.nodup_append']
    let e : K.edgeSet := ⟨hab.2.choose, hab.2.choose_spec.edge_mem⟩
    let p := K.orientedSubdividePath t ht e (x := a) (y := b) hab.2.choose_spec
    have hp : p.IsPath := K.isPath_orientedSubdividePath t ht e hab.2.choose_spec hab.1
    have hq : (K.subdivideWalk t ht w).IsPath := ih hw'
    refine ⟨hp.support_nodup.sublist (List.dropLast_sublist _), hq.support_nodup,
      fun v hvp hvq ↦ ?_⟩
    have hvp_supp : v ∈ p.support := List.mem_of_mem_dropLast hvp
    have hv_ne_b : v ≠ Sum.inl b := by
      intro hvb
      subst hvb
      have hnodup := hp.support_nodup
      have hgl : p.support.getLast p.support_ne_nil = Sum.inl b := p.getLast_support
      have hlast : p.support.dropLast ++ [Sum.inl b] = p.support := by
        conv_lhs => arg 2; rw [← hgl]
        exact List.dropLast_append_getLast p.support_ne_nil
      rw [← hlast, List.nodup_append] at hnodup
      exact hnodup.2.2 (Sum.inl b) hvp (Sum.inl b) (List.mem_singleton.mpr rfl) rfl
    rcases K.mem_support_orientedSubdividePath t ht e hab.2.choose_spec hvp_supp with
      rfl | rfl | ⟨j, rfl⟩
    · rcases K.mem_support_subdivideWalk t ht w hvq with
        ⟨z, hz, hzinl⟩ | ⟨_, _, hcontr, _⟩
      · obtain rfl : a = z := Sum.inl.inj hzinl
        exact ha_notMem hz
      · cases hcontr
    · exact hv_ne_b rfl
    · rcases K.mem_support_subdivideWalk t ht w hvq with
        ⟨_, _, hcontr⟩ | ⟨e', j', hinr, u', v', huv, hlink⟩
      · cases hcontr
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj hinr)
        have hsym : s(a.1, b.1) = s(u'.1, v'.1) :=
          (hab.2.choose_spec.isLink_iff_sym2_eq).1 hlink
        have hsym' : s(a, b) = s(u', v') := by
          simpa [Sym2.eq_iff, Subtype.ext_iff] using hsym
        exact ha_notMem (w.fst_mem_support_of_mem_edges (hsym' ▸ huv))

/-- Every simple cycle in `K.toSimpleGraph` (for a loopless multigraph `K`) expands to a cycle
of `t`-fold length in `K.subdivide t ht`. -/
theorem exists_cycle_mul_in_subdivide (t : ℕ) (ht : 1 ≤ t) (hK : K.Loopless)
    {u : K.vertexSet} (c : K.toSimpleGraph.Walk u u) (hc : c.IsCycle) :
    ∃ (x : K.SubdivideVertex t) (q : (K.subdivide t ht).Walk x x),
      q.IsCycle ∧ q.length = t * c.length := by
  cases c with
  | nil => simp at hc
  | @cons _ b _ hab w =>
    have hadj : K.Adj u.1 b.1 := (@Graph.toSimpleGraph_adj_iff _ _ K hK u b).1 hab
    have hne : u ≠ b := fun h ↦
      hK.not_isLoopAt hadj.choose u.1 (by simpa [h] using hadj.choose_spec)
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc
    obtain ⟨hw, hab_notMem⟩ := hc
    let e : K.edgeSet := ⟨hadj.choose, hadj.choose_spec.edge_mem⟩
    let p := K.orientedSubdividePath t ht e hadj.choose_spec
    let q := K.subdivideWalk t ht w
    have hp : p.IsPath := K.isPath_orientedSubdividePath t ht e hadj.choose_spec hne
    have hq : q.IsPath := K.isPath_subdivideWalk t ht w hw
    refine ⟨Sum.inl u, p.append q, ?_, ?_⟩
    · refine Graph.Walk.IsPath.isCycle_append hp hq ?_ ?_ (Or.inl (by simp [p]; omega))
      · intro v hvp hvq
        have hvp_supp : v ∈ p.support := List.mem_of_mem_tail hvp
        have hv_ne_u : v ≠ Sum.inl u := by
          intro hvu
          subst hvu
          have hnodup := hp.support_nodup
          rw [← p.cons_tail_support, List.nodup_cons] at hnodup
          exact hnodup.1 hvp
        rcases K.mem_support_orientedSubdividePath t ht e hadj.choose_spec hvp_supp with
          rfl | rfl | ⟨j, rfl⟩
        · exact hv_ne_u rfl
        · have hnodup := hq.support_nodup
          rw [← q.cons_tail_support, List.nodup_cons] at hnodup
          exact hnodup.1 hvq
        · rcases K.mem_support_subdivideWalk t ht w (List.mem_of_mem_tail hvq) with
            ⟨_, _, hcontr⟩ | ⟨e', j', hinr, u', v', huv, hlink⟩
          · cases hcontr
          · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj hinr)
            have hsym : s(u.1, b.1) = s(u'.1, v'.1) :=
              (hadj.choose_spec.isLink_iff_sym2_eq).1 hlink
            have hsym' : s(u, b) = s(u', v') := by
              simpa [Sym2.eq_iff, Subtype.ext_iff] using hsym
            exact hab_notMem (hsym' ▸ huv)
      · intro f hfp hfq
        rw [mem_edges_orientedSubdividePath_iff] at hfp
        obtain ⟨u', v', huv, hlink⟩ := K.mem_edges_subdivideWalk t ht w hfq
        rw [hfp] at hlink
        have hsym : s(u.1, b.1) = s(u'.1, v'.1) :=
          (hadj.choose_spec.isLink_iff_sym2_eq).1 hlink
        have hsym' : s(u, b) = s(u', v') := by
          simpa [Sym2.eq_iff, Subtype.ext_iff] using hsym
        exact hab_notMem (hsym' ▸ huv)
    · rw [Graph.Walk.length_append, length_orientedSubdividePath, length_subdivideWalk,
        SimpleGraph.Walk.length_cons, Nat.mul_succ, Nat.add_comm]

end SubdivisionWalks

section HostSimpleGraph

private theorem simple_ofSimpleGraph {α : Type*} (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).Simple where
  not_isLoopAt e x h := by
    rw [← Graph.isLink_self_iff, Graph.ofSimpleGraph_isLink] at h
    rcases h with ⟨rfl, he⟩
    exact H.loopless.irrefl x he
  eq_of_isLink e f x y he hf := by
    rw [Graph.ofSimpleGraph_isLink] at he hf
    exact he.1.trans hf.1.symm

private theorem loopless_of_iso {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (f : Graph.Iso G H) [G.Loopless] : H.Loopless where
  not_isLoopAt _ _ h := G.not_isLoopAt _ _ (f.symm.map_isLink h)

private theorem simple_of_iso {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (f : Graph.Iso G H) [G.Simple] : H.Simple where
  toLoopless := loopless_of_iso f
  eq_of_isLink e₁ e₂ x y h₁ h₂ := by
    have h₁' := f.symm.map_isLink h₁
    have h₂' := f.symm.map_isLink h₂
    have heq : (f.symm.edgeEquiv ⟨e₁, h₁.edge_mem⟩ : β) =
        f.symm.edgeEquiv ⟨e₂, h₂.edge_mem⟩ :=
      h₁'.eq h₂'
    exact congrArg Subtype.val (f.symm.edgeEquiv.injective (Subtype.ext heq))

private theorem isCycle_map_of_injective {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) {u : V} {p : H.Walk u u} (hp : p.IsCycle) :
    (p.map f).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
    exact hp.isTrail.edges_nodup.map (Sym2.map.injective hf)
  · intro hnil
    exact hp.not_nil ((SimpleGraph.Walk.nil_map_iff f).mp (hnil ▸ SimpleGraph.Walk.Nil.nil))
  · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
    exact hp.support_nodup.map hf

private theorem exists_cycle_in_host_of_cycle_in_subdivide {W E V : Type*}
    {K : Graph W E} {t : ℕ} {ht : 1 ≤ t} {G : SimpleGraph V} {S : G.Subgraph}
    (iso : Graph.Iso (Graph.ofSimpleGraph S.coe) (K.subdivide t ht))
    {x : K.SubdivideVertex t} (q : (K.subdivide t ht).Walk x x) (hq : q.IsCycle) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = q.length := by
  let x' : (K.subdivide t ht).vertexSet := ⟨x, Set.mem_univ x⟩
  let q' : (K.subdivide t ht).Walk x'.1 x'.1 := q
  let q₁ := iso.symm.mapWalk (x := x') (y := x') q'
  have hq₁ : q₁.IsCycle := (iso.symm.isCycle_mapWalk q').2 hq
  let q₂ := q₁.toSimpleGraph
  have hq₂ : q₂.IsCycle := (Graph.Walk.isCycle_toSimpleGraph_iff q₁).2 hq₁
  let q₃ := q₂.map S.hom
  have hq₃ : q₃.IsCycle := isCycle_map_of_injective S.hom S.hom_injective hq₂
  refine ⟨S.hom (iso.symm.vertexEquiv x').1, q₃, hq₃, ?_⟩
  rw [SimpleGraph.Walk.length_map, Graph.Walk.length_toSimpleGraph, iso.symm.length_mapWalk]

/-- If `K.subdivide t (Nat.le_of_succ_le ht)` (`t ≥ 2`) is isomorphic to a subgraph of a simple
graph `G`, and either `t = 2` or `G` has no simple cycle of length `t`, then `K` is loopless. -/
theorem loopless_of_subgraph_iso_subdivide {W E V : Type*} {K : Graph W E} {t : ℕ}
    (ht : 2 ≤ t) {G : SimpleGraph V} {S : G.Subgraph}
    (iso : Graph.Iso (Graph.ofSimpleGraph S.coe) (K.subdivide t (Nat.le_of_succ_le ht)))
    (hcyc : t = 2 ∨ ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = t) :
    K.Loopless := by
  refine ⟨fun e x hex ↦ ?_⟩
  let e' : K.edgeSet := ⟨e, hex.edge_mem⟩
  have hfst_snd : K.subdivideFst e' = K.subdivideSnd e' := by
    rcases (K.isLink_subdivideFst_subdivideSnd e').eq_and_eq_or_eq_and_eq hex with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (h1.trans h2.symm)
    · exact Subtype.ext (h1.trans h2.symm)
  rcases Nat.eq_or_lt_of_le ht with rfl | ht3
  · have hS : (Graph.ofSimpleGraph S.coe).Simple := simple_ofSimpleGraph S.coe
    have hsub : (K.subdivide 2 (Nat.le_of_succ_le ht)).Simple := simple_of_iso iso
    have h0 : (K.subdivide 2 (Nat.le_of_succ_le ht)).IsLink (e', ⟨0, by decide⟩)
        (Sum.inl (K.subdivideFst e')) (Sum.inr (e', ⟨0, by decide⟩)) :=
      K.subdivide_isLink_zero 2 le_rfl e'
    have h1 : (K.subdivide 2 (Nat.le_of_succ_le ht)).IsLink (e', ⟨1, by decide⟩)
        (Sum.inl (K.subdivideFst e')) (Sum.inr (e', ⟨0, by decide⟩)) := by
      have hlast := K.subdivide_isLink_last 2 le_rfl e'
      rw [← hfst_snd] at hlast
      exact hlast.symm
    have heq := hsub.eq_of_isLink h0 h1
    have hfin : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := (Prod.mk.inj heq).2
    exact absurd hfin (by decide)
  · have hno : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = t :=
      hcyc.resolve_left (by omega)
    let q : (K.subdivide t (Nat.le_of_succ_le ht)).Walk
        (Sum.inl (K.subdivideFst e')) (Sum.inl (K.subdivideFst e')) :=
      (K.subdividePath t (Nat.le_of_succ_le ht) e').copy rfl (congrArg Sum.inl hfst_snd.symm)
    have hq : q.IsCycle := K.isCycle_subdividePath_of_eq t ht3 e' hfst_snd
    obtain ⟨v, p, hp, hlen⟩ := exists_cycle_in_host_of_cycle_in_subdivide iso q hq
    refine hno ⟨v, p, hp, ?_⟩
    rw [hlen, Graph.Walk.length_copy, length_subdividePath]

/-- If `K.subdivide t (Nat.le_of_succ_le ht)` (`t ≥ 2`) is isomorphic to a subgraph of a simple
graph `G`, `G` has no simple cycle of length `2 * t`, and either `t = 2` or `G` has no simple cycle
of length `t`, then `K` is simple. -/
theorem simple_of_subgraph_iso_subdivide {W E V : Type*} {K : Graph W E} {t : ℕ}
    (ht : 2 ≤ t) {G : SimpleGraph V} {S : G.Subgraph}
    (iso : Graph.Iso (Graph.ofSimpleGraph S.coe) (K.subdivide t (Nat.le_of_succ_le ht)))
    (hcyc₁ : t = 2 ∨ ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = t)
    (hcyc₂ : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 2 * t) :
    K.Simple := by
  have hLoopless : K.Loopless := loopless_of_subgraph_iso_subdivide ht iso hcyc₁
  refine ⟨fun e₁ e₂ x y he₁ he₂ ↦ ?_⟩
  by_contra hne
  let e₁' : K.edgeSet := ⟨e₁, he₁.edge_mem⟩
  let e₂' : K.edgeSet := ⟨e₂, he₂.edge_mem⟩
  have he' : e₁' ≠ e₂' := fun h ↦ hne (congrArg Subtype.val h)
  let x' : K.vertexSet := ⟨x, he₁.left_mem⟩
  let y' : K.vertexSet := ⟨y, he₁.right_mem⟩
  have hxy : x' ≠ y' := fun h ↦ he₁.ne (congrArg Subtype.val h)
  let ht1 : 1 ≤ t := Nat.le_of_succ_le ht
  let p₁ := K.orientedSubdividePath t ht1 e₁' (x := x') (y := y') he₁
  let p₂ := K.orientedSubdividePath t ht1 e₂' (x := y') (y := x') he₂.symm
  have hp₁ : p₁.IsPath := K.isPath_orientedSubdividePath t ht1 e₁' he₁ hxy
  have hp₂ : p₂.IsPath := K.isPath_orientedSubdividePath t ht1 e₂' he₂.symm hxy.symm
  let q := p₁.append p₂
  have hq : q.IsCycle := by
    refine Graph.Walk.IsPath.isCycle_append hp₁ hp₂ ?_ ?_ (Or.inl (by simp [p₁]; omega))
    · intro v hv₁ hv₂
      have hv₁_supp : v ∈ p₁.support := List.mem_of_mem_tail hv₁
      have hv₂_supp : v ∈ p₂.support := List.mem_of_mem_tail hv₂
      have hv_ne_x : v ≠ Sum.inl x' := by
        intro hvx
        subst hvx
        have hnodup := hp₁.support_nodup
        rw [← p₁.cons_tail_support, List.nodup_cons] at hnodup
        exact hnodup.1 hv₁
      have hv_ne_y : v ≠ Sum.inl y' := by
        intro hvy
        subst hvy
        have hnodup := hp₂.support_nodup
        rw [← p₂.cons_tail_support, List.nodup_cons] at hnodup
        exact hnodup.1 hv₂
      rcases K.mem_support_orientedSubdividePath t ht1 e₁' he₁ hv₁_supp with
        rfl | rfl | ⟨j₁, rfl⟩
      · exact hv_ne_x rfl
      · exact hv_ne_y rfl
      · rcases K.mem_support_orientedSubdividePath t ht1 e₂' he₂.symm hv₂_supp with
          h | h | ⟨j₂, h⟩
        · cases h
        · cases h
        · exact he' (Prod.mk.inj (Sum.inr.inj h)).1
    · intro f hf₁ hf₂
      rw [mem_edges_orientedSubdividePath_iff] at hf₁ hf₂
      exact he' (hf₁.symm.trans hf₂)
  obtain ⟨v, p, hp, hlen⟩ := exists_cycle_in_host_of_cycle_in_subdivide iso q hq
  refine hcyc₂ ⟨v, p, hp, ?_⟩
  rw [hlen, Graph.Walk.length_append, length_orientedSubdividePath,
    length_orientedSubdividePath, two_mul]

/-- If `K` is loopless and `K.subdivide t (Nat.le_of_succ_le ht)` (`t ≥ 2`) is isomorphic to a
subgraph of a simple graph `G`, then every simple cycle in `K.toSimpleGraph` of length `L` yields
a simple cycle of length `t * L` in `G`. -/
theorem exists_cycle_mul_of_subgraph_iso_subdivide {W E V : Type*} {K : Graph W E} {t : ℕ}
    (ht : 2 ≤ t) {G : SimpleGraph V} {S : G.Subgraph}
    (iso : Graph.Iso (Graph.ofSimpleGraph S.coe) (K.subdivide t (Nat.le_of_succ_le ht)))
    (hK : K.Loopless) {u : K.vertexSet} (c : K.toSimpleGraph.Walk u u) (hc : c.IsCycle) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = t * c.length := by
  obtain ⟨x, q, hq, hlen⟩ :=
    K.exists_cycle_mul_in_subdivide t (Nat.le_of_succ_le ht) hK c hc
  obtain ⟨v, p, hp, hlen'⟩ := exists_cycle_in_host_of_cycle_in_subdivide iso q hq
  exact ⟨v, p, hp, hlen'.trans hlen⟩

end HostSimpleGraph

section ConcreteWitnesses

/-- The `2`-subdivision of the `3`-cycle graph contains a cycle of length `6`. -/
theorem subdivide_cycleGraph_three_two_has_cycle_six :
    ∃ (x : (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).SubdivideVertex 2)
      (p : ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).subdivide 2
        (by decide)).Walk x x),
      p.IsCycle ∧ p.length = 6 := by
  let K := Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)
  have hK : K.Loopless := (simple_ofSimpleGraph (SimpleGraph.cycleGraph 3)).toLoopless
  let iso := (Graph.toSimpleGraphOfSimpleGraphIso (SimpleGraph.cycleGraph 3)).symm
  let c : K.toSimpleGraph.Walk (iso 0) (iso 0) :=
    (SimpleGraph.cycleGraph.cycle 0).map iso.toHom
  have hc : c.IsCycle := isCycle_map_of_injective iso.toHom iso.injective
    SimpleGraph.cycleGraph.isCycle_cycle
  obtain ⟨x, p, hp, hlen⟩ := K.exists_cycle_mul_in_subdivide 2 (by decide) hK c hc
  refine ⟨x, p, hp, ?_⟩
  rw [hlen, SimpleGraph.Walk.length_map, SimpleGraph.cycleGraph.length_cycle]

/-- The `3`-subdivision of a one-vertex single-loop bouquet contains a cycle of length `3`,
whereas its `2`-subdivision is not simple. -/
theorem subdivide_bouquet_has_cycle :
    (∃ (x : (Graph.bouquet () ({()} : Set Unit)).SubdivideVertex 3)
      (p : ((Graph.bouquet () ({()} : Set Unit)).subdivide 3 (by decide)).Walk x x),
      p.IsCycle ∧ p.length = 3) ∧
    ¬ ((Graph.bouquet () ({()} : Set Unit)).subdivide 2 (by decide)).Simple := by
  let B : Graph Unit Unit := Graph.bouquet () ({()} : Set Unit)
  let e : B.edgeSet := ⟨(), by simp [B]⟩
  have heq : B.subdivideFst e = B.subdivideSnd e := Subtype.ext (Subsingleton.elim _ _)
  refine ⟨?_, ?_⟩
  · let q := (B.subdividePath 3 (by decide) e).copy rfl (congrArg Sum.inl heq.symm)
    refine ⟨Sum.inl (B.subdivideFst e), q, B.isCycle_subdividePath_of_eq 3 le_rfl e heq, ?_⟩
    rw [Graph.Walk.length_copy, length_subdividePath]
  · intro hsimple
    have h0 : (B.subdivide 2 (by decide)).IsLink (e, ⟨0, by decide⟩)
        (Sum.inl (B.subdivideFst e)) (Sum.inr (e, ⟨0, by decide⟩)) :=
      B.subdivide_isLink_zero 2 le_rfl e
    have h1 : (B.subdivide 2 (by decide)).IsLink (e, ⟨1, by decide⟩)
        (Sum.inl (B.subdivideFst e)) (Sum.inr (e, ⟨0, by decide⟩)) := by
      have hlast := B.subdivide_isLink_last 2 le_rfl e
      rw [← heq] at hlast
      exact hlast.symm
    have hsame := hsimple.eq_of_isLink h0 h1
    have hfin : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := (Prod.mk.inj hsame).2
    exact absurd hfin (by decide)

private def c3FstRaw (e : Sym2 (Fin 3)) : Fin 3 :=
  if (0 : Fin 3) ∈ e ∧ (1 : Fin 3) ∈ e then 0
  else if (1 : Fin 3) ∈ e ∧ (2 : Fin 3) ∈ e then 1
  else 2

private def c3SndRaw (e : Sym2 (Fin 3)) : Fin 3 :=
  if (0 : Fin 3) ∈ e ∧ (1 : Fin 3) ∈ e then 1
  else if (1 : Fin 3) ∈ e ∧ (2 : Fin 3) ∈ e then 2
  else 0

private def c6ToC3SubV : Fin 6 → Fin 3 ⊕ (Sym2 (Fin 3) × Fin 1)
  | ⟨0, _⟩ => Sum.inl 0
  | ⟨1, _⟩ => Sum.inr (s(0, 1), ⟨0, Nat.zero_lt_one⟩)
  | ⟨2, _⟩ => Sum.inl 1
  | ⟨3, _⟩ => Sum.inr (s(1, 2), ⟨0, Nat.zero_lt_one⟩)
  | ⟨4, _⟩ => Sum.inl 2
  | ⟨5, _⟩ => Sum.inr (s(2, 0), ⟨0, Nat.zero_lt_one⟩)

private def c3SubToC6V : Fin 3 ⊕ (Sym2 (Fin 3) × Fin 1) → Fin 6
  | Sum.inl 0 => 0
  | Sum.inl 1 => 2
  | Sum.inl 2 => 4
  | Sum.inr (e, _) =>
    if (0 : Fin 3) ∈ e ∧ (1 : Fin 3) ∈ e then 1
    else if (1 : Fin 3) ∈ e ∧ (2 : Fin 3) ∈ e then 3
    else 5

private def c6ToC3SubE (e : Sym2 (Fin 6)) : Sym2 (Fin 3) × Fin 2 :=
  if (0 : Fin 6) ∈ e ∧ (1 : Fin 6) ∈ e then (s(0, 1), ⟨0, by decide⟩)
  else if (1 : Fin 6) ∈ e ∧ (2 : Fin 6) ∈ e then (s(0, 1), ⟨1, by decide⟩)
  else if (2 : Fin 6) ∈ e ∧ (3 : Fin 6) ∈ e then (s(1, 2), ⟨0, by decide⟩)
  else if (3 : Fin 6) ∈ e ∧ (4 : Fin 6) ∈ e then (s(1, 2), ⟨1, by decide⟩)
  else if (4 : Fin 6) ∈ e ∧ (5 : Fin 6) ∈ e then (s(2, 0), ⟨0, by decide⟩)
  else (s(2, 0), ⟨1, by decide⟩)

private def c3SubToC6E (f : Sym2 (Fin 3) × Fin 2) : Sym2 (Fin 6) :=
  if (0 : Fin 3) ∈ f.1 ∧ (1 : Fin 3) ∈ f.1 then
    if f.2.1 = 0 then s(0, 1) else s(1, 2)
  else if (1 : Fin 3) ∈ f.1 ∧ (2 : Fin 3) ∈ f.1 then
    if f.2.1 = 0 then s(2, 3) else s(3, 4)
  else
    if f.2.1 = 0 then s(4, 5) else s(5, 0)

private def c3SubEdgeLeftRaw (e : Sym2 (Fin 3)) (j : Fin 2) :
    Fin 3 ⊕ (Sym2 (Fin 3) × Fin 1) :=
  if j.1 = 0 then Sum.inl (c3FstRaw e) else Sum.inr (e, ⟨0, Nat.zero_lt_one⟩)

private def c3SubEdgeRightRaw (e : Sym2 (Fin 3)) (j : Fin 2) :
    Fin 3 ⊕ (Sym2 (Fin 3) × Fin 1) :=
  if j.1 + 1 < 2 then Sum.inr (e, ⟨0, Nat.zero_lt_one⟩) else Sum.inl (c3SndRaw e)

/-- The `2`-subdivision of the `3`-cycle graph embeds as a spanning subgraph of the `6`-cycle
graph, witnessing `Graph.loopless_of_subgraph_iso_subdivide`,
`Graph.simple_of_subgraph_iso_subdivide`, and `Graph.exists_cycle_mul_of_subgraph_iso_subdivide`. -/
theorem cycleGraph_six_subdivide_witness :
    (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).Simple ∧
    ∃ (v : Fin 6) (p : (SimpleGraph.cycleGraph 6).Walk v v),
      p.IsCycle ∧ p.length = 6 := by
  let K₃ := Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)
  let G₆ := SimpleGraph.cycleGraph 6
  let S₆ : G₆.Subgraph := ⊤
  have hlinkRaw : ∀ a b : Fin 3, (SimpleGraph.cycleGraph 3).Adj a b →
      s(a, b) = s(c3FstRaw s(a, b), c3SndRaw s(a, b)) ∧
        (SimpleGraph.cycleGraph 3).Adj (c3FstRaw s(a, b)) (c3SndRaw s(a, b)) := by
    decide
  have hvLeftRaw : ∀ x : Fin 6, c3SubToC6V (c6ToC3SubV x) = x := by decide
  have hvRightV : ∀ v : Fin 3, c6ToC3SubV (c3SubToC6V (Sum.inl v)) = Sum.inl v := by decide
  have hvRightE : ∀ a b : Fin 3, (SimpleGraph.cycleGraph 3).Adj a b → ∀ j : Fin 1,
      c6ToC3SubV (c3SubToC6V (Sum.inr (s(a, b), j))) = Sum.inr (s(a, b), j) := by
    have hadj3 : ∀ a b : Fin 3, (SimpleGraph.cycleGraph 3).Adj a b →
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨
        (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) := by
      decide
    intro a b hab ⟨j, hj⟩
    obtain rfl : j = 0 := by omega
    rcases hadj3 a b hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [Sym2.eq_swap]; rfl
    · rfl
    · rw [Sym2.eq_swap]; rfl
    · rfl
    · rw [Sym2.eq_swap]; rfl
  have heMem3 : ∀ u v : Fin 6, G₆.Adj u v →
      ∃ a b : Fin 3, (c6ToC3SubE s(u, v)).1 = s(a, b) ∧
        (SimpleGraph.cycleGraph 3).Adj a b := by
    decide
  have heLeftRaw : ∀ u v : Fin 6, G₆.Adj u v →
      c3SubToC6E (c6ToC3SubE s(u, v)) = s(u, v) := by
    decide
  have heRightRaw : ∀ a b : Fin 3, (SimpleGraph.cycleGraph 3).Adj a b → ∀ j : Fin 2,
      c6ToC3SubE (c3SubToC6E (s(a, b), j)) = (s(a, b), j) := by
    decide
  have hmapRaw : ∀ u v x y : Fin 6, G₆.Adj u v →
      (s(c6ToC3SubV x, c6ToC3SubV y) =
          s(c3SubEdgeLeftRaw (c6ToC3SubE s(u, v)).1 (c6ToC3SubE s(u, v)).2,
            c3SubEdgeRightRaw (c6ToC3SubE s(u, v)).1 (c6ToC3SubE s(u, v)).2) ↔
        s(x, y) = s(u, v) ∧ G₆.Adj x y) := by
    decide
  let fst₃ : K₃.edgeSet → K₃.vertexSet := fun e ↦ ⟨c3FstRaw e.1, Set.mem_univ _⟩
  let snd₃ : K₃.edgeSet → K₃.vertexSet := fun e ↦ ⟨c3SndRaw e.1, Set.mem_univ _⟩
  have hlink₃ : ∀ e : K₃.edgeSet, K₃.IsLink e.1 (fst₃ e).1 (snd₃ e).1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] at he
      rw [Graph.ofSimpleGraph_isLink]
      dsimp only [fst₃, snd₃]
      rw [SimpleGraph.mem_edgeSet]
      exact ⟨(hlinkRaw a b he).1, he⟩
  let toRawV : K₃.SubdivideVertex 2 → Fin 3 ⊕ (Sym2 (Fin 3) × Fin 1)
    | Sum.inl v => Sum.inl v.1
    | Sum.inr (e, j) => Sum.inr (e.1, j)
  let ofRawV : ∀ y : Fin 3 ⊕ (Sym2 (Fin 3) × Fin 1),
      (∀ e j, y = Sum.inr (e, j) → e ∈ E(K₃)) → K₃.SubdivideVertex 2
    | Sum.inl v, _ => Sum.inl ⟨v, Set.mem_univ _⟩
    | Sum.inr (e, j), h => Sum.inr (⟨e, h e j rfl⟩, j)
  have toRawV_ofRawV : ∀ (y) (h), toRawV (ofRawV y h) = y := by
    rintro (v | ⟨e, j⟩) h <;> rfl
  have ofRawV_eq_inl : ∀ (y) (h) (v : Fin 3), y = Sum.inl v →
      ofRawV y h = Sum.inl ⟨v, Set.mem_univ _⟩ := by
    rintro _ h v rfl
    rfl
  have ofRawV_eq_inr : ∀ (y) (h) (e : Sym2 (Fin 3)) (j : Fin 1), y = Sum.inr (e, j) →
      ∀ he, ofRawV y h = Sum.inr (⟨e, he⟩, j) := by
    rintro _ h e j rfl he
    rfl
  have hofRawV_mem : ∀ x : Fin 6, ∀ e j,
      c6ToC3SubV x = Sum.inr (e, j) → e ∈ E(K₃) := by
    intro x e j h
    rcases x with ⟨x, hx⟩
    rcases x with _ | _ | _ | _ | _ | _ | x
    · cases h
    · cases h; rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]; decide
    · cases h
    · cases h; rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]; decide
    · cases h
    · cases h; rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]; decide
    · omega
  let vToSub : (Graph.ofSimpleGraph S₆.coe).vertexSet →
      (K₃.subdivideWith 2 (by decide) fst₃ snd₃).vertexSet := fun x ↦
    ⟨ofRawV (c6ToC3SubV x.1.1) (hofRawV_mem x.1.1), Set.mem_univ _⟩
  let vFromSub : (K₃.subdivideWith 2 (by decide) fst₃ snd₃).vertexSet →
      (Graph.ofSimpleGraph S₆.coe).vertexSet := fun y ↦
    ⟨⟨c3SubToC6V (toRawV y.1), trivial⟩, Set.mem_univ _⟩
  have hvLeft : Function.LeftInverse vFromSub vToSub := by
    rintro ⟨⟨x, -⟩, -⟩
    exact Subtype.ext (Subtype.ext
      ((congrArg c3SubToC6V (toRawV_ofRawV _ _)).trans (hvLeftRaw x)))
  have hvRight : Function.RightInverse vFromSub vToSub := by
    rintro ⟨(v | ⟨⟨e, he⟩, j⟩), -⟩
    · exact Subtype.ext (ofRawV_eq_inl _ _ v.1 (hvRightV v.1))
    · apply Subtype.ext
      induction e using Sym2.ind with
      | _ a b =>
        have he' := he
        rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] at he'
        exact ofRawV_eq_inr _ _ s(a, b) j (hvRightE a b he' j) he
  let eToSub : (Graph.ofSimpleGraph S₆.coe).edgeSet →
      (K₃.subdivideWith 2 (by decide) fst₃ snd₃).edgeSet := fun e ↦
    let raw := c6ToC3SubE (e.1.map Subtype.val)
    have hmem : raw.1 ∈ E(K₃) := by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] at he
        obtain ⟨a, b, hab, hadj⟩ := heMem3 u v he
        change (c6ToC3SubE (s(⟨u, hu⟩, ⟨v, hv⟩).map Subtype.val)).1 ∈ E(K₃)
        rw [Sym2.map_mk, hab, Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]
        exact hadj
    ⟨(⟨raw.1, hmem⟩, raw.2), Set.mem_univ _⟩
  let eFromSub : (K₃.subdivideWith 2 (by decide) fst₃ snd₃).edgeSet →
      (Graph.ofSimpleGraph S₆.coe).edgeSet := fun f ↦
    let raw := c3SubToC6E (f.1.1.1, f.1.2)
    have hmem : raw.map (fun i ↦ (⟨i, trivial⟩ : S₆.verts)) ∈
        E(Graph.ofSimpleGraph S₆.coe) := by
      have hadj : ∀ a b : Fin 3, (SimpleGraph.cycleGraph 3).Adj a b → ∀ j : Fin 2,
          ∃ u v : Fin 6, c3SubToC6E (s(a, b), j) = s(u, v) ∧ G₆.Adj u v := by
        decide
      rcases f with ⟨⟨⟨e, he⟩, j⟩, -⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] at he
        obtain ⟨u, v, huv, hadj'⟩ := hadj a b he j
        change (c3SubToC6E (s(a, b), j)).map (fun i ↦ (⟨i, trivial⟩ : S₆.verts)) ∈
          E(Graph.ofSimpleGraph S₆.coe)
        rw [huv, Sym2.map_mk, Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]
        exact hadj'
    ⟨raw.map (fun i ↦ (⟨i, trivial⟩ : S₆.verts)), hmem⟩
  have heLeft : Function.LeftInverse eFromSub eToSub := by
    rintro ⟨e, he⟩
    apply Subtype.ext
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with ⟨u, hu⟩
      rcases v with ⟨v, hv⟩
      rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] at he
      have hl := heLeftRaw u v he
      change (c3SubToC6E (c6ToC3SubE (s(⟨u, hu⟩, ⟨v, hv⟩).map Subtype.val))).map
          (fun i ↦ (⟨i, trivial⟩ : S₆.verts)) = s(⟨u, hu⟩, ⟨v, hv⟩)
      rw [Sym2.map_mk, hl, Sym2.map_mk]
  have heRight : Function.RightInverse eFromSub eToSub := by
    rintro ⟨⟨⟨e, he⟩, j⟩, -⟩
    apply Subtype.ext
    induction e using Sym2.ind with
    | _ a b =>
      have he' := he
      rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] at he'
      have hr := heRightRaw a b he' j
      have hadj : ∀ a' b' : Fin 3, (SimpleGraph.cycleGraph 3).Adj a' b' → ∀ j' : Fin 2,
          ∃ u v : Fin 6, c3SubToC6E (s(a', b'), j') = s(u, v) := by
        decide
      obtain ⟨u, v, huv⟩ := hadj a b he' j
      have hmap_val :
          ((c3SubToC6E (s(a, b), j)).map (fun i ↦ (⟨i, trivial⟩ : S₆.verts))).map Subtype.val =
            c3SubToC6E (s(a, b), j) := by
        rw [huv, Sym2.map_mk, Sym2.map_mk]
      simp only [eToSub, eFromSub, hmap_val, hr]
  let isoWith : Graph.Iso (Graph.ofSimpleGraph S₆.coe)
      (K₃.subdivideWith 2 (by decide) fst₃ snd₃) :=
    { vertexEquiv := ⟨vToSub, vFromSub, hvLeft, hvRight⟩
      edgeEquiv := ⟨eToSub, eFromSub, heLeft, heRight⟩
      map_isLink_iff := by
        rintro ⟨e, he⟩ ⟨⟨x, -⟩, -⟩ ⟨⟨y, -⟩, -⟩
        induction e using Sym2.ind with
        | _ u v =>
          rcases u with ⟨u, hu⟩
          rcases v with ⟨v, hv⟩
          have he' := he
          rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] at he'
          have hraw := hmapRaw u v x y he'
          have hmapV : ∀ z : Fin 6, toRawV (vToSub ⟨⟨z, trivial⟩, Set.mem_univ _⟩).1 =
              c6ToC3SubV z := by
            intro z
            rcases h : c6ToC3SubV z with v' | ⟨e', j'⟩ <;> simp [toRawV, vToSub, ofRawV, h]
          have htoRaw_inj : Function.Injective toRawV := by
            rintro (v₁ | ⟨e₁, j₁⟩) (v₂ | ⟨e₂, j₂⟩) h
            · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
            · cases h
            · cases h
            · obtain ⟨he'', rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
              obtain rfl := Subtype.ext he''
              rfl
          have hleft_eq :
              toRawV (K₃.subdivideWithEdgeLeft 2 fst₃
                (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.1
                (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.2) =
              c3SubEdgeLeftRaw (c6ToC3SubE s(u, v)).1 (c6ToC3SubE s(u, v)).2 := by
            unfold subdivideWithEdgeLeft c3SubEdgeLeftRaw fst₃
            have hj_def : (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.2.1 =
                (c6ToC3SubE s(u, v)).2.1 :=
              rfl
            have he_def : (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.1.1 =
                (c6ToC3SubE s(u, v)).1 :=
              rfl
            split_ifs with h1 h2 h3
            · dsimp only [toRawV]; rw [he_def]
            · exfalso; exact h2 (hj_def ▸ h1)
            · exfalso; exact h1 (hj_def.symm ▸ h3)
            · dsimp only [toRawV]
              rw [he_def, Subsingleton.elim
                (⟨(eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.2.1 - 1, _⟩ : Fin 1)
                ⟨0, Nat.zero_lt_one⟩]
          have hright_eq :
              toRawV (K₃.subdivideWithEdgeRight 2 snd₃
                (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.1
                (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.2) =
              c3SubEdgeRightRaw (c6ToC3SubE s(u, v)).1 (c6ToC3SubE s(u, v)).2 := by
            unfold subdivideWithEdgeRight c3SubEdgeRightRaw snd₃
            have hj_def : (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.2.1 =
                (c6ToC3SubE s(u, v)).2.1 :=
              rfl
            have he_def : (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.1.1 =
                (c6ToC3SubE s(u, v)).1 :=
              rfl
            split_ifs with h1 h2 h3
            · dsimp only [toRawV]
              rw [he_def, Subsingleton.elim
                (⟨(eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.2.1, _⟩ : Fin 1)
                ⟨0, Nat.zero_lt_one⟩]
            · exfalso; exact h2 (hj_def ▸ h1)
            · exfalso; exact h1 (hj_def.symm ▸ h3)
            · dsimp only [toRawV]; rw [he_def]
          have hsym_inj :
              s((vToSub ⟨⟨x, trivial⟩, Set.mem_univ _⟩).1,
                (vToSub ⟨⟨y, trivial⟩, Set.mem_univ _⟩).1) =
              s(K₃.subdivideWithEdgeLeft 2 fst₃
                  (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.1
                  (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.2,
                K₃.subdivideWithEdgeRight 2 snd₃
                  (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.1
                  (eToSub ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩).1.2) ↔
              s(c6ToC3SubV x, c6ToC3SubV y) =
              s(c3SubEdgeLeftRaw (c6ToC3SubE s(u, v)).1 (c6ToC3SubE s(u, v)).2,
                c3SubEdgeRightRaw (c6ToC3SubE s(u, v)).1 (c6ToC3SubE s(u, v)).2) := by
            rw [← (Sym2.map.injective htoRaw_inj).eq_iff]
            simp only [Sym2.map_mk, hmapV, hleft_eq, hright_eq]
          rw [subdivideWith_isLink_iff, ← Sym2.eq_iff]
          dsimp only [Equiv.coe_fn_mk]
          rw [hsym_inj, hraw, Graph.ofSimpleGraph_isLink, SimpleGraph.mem_edgeSet,
            iff_true_intro he', and_true]
          simp only [Sym2.eq_iff, Subtype.ext_iff]
          constructor
          · rintro ⟨hxy, -⟩
            tauto
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨Or.inl ⟨rfl, rfl⟩, he'⟩
            · exact ⟨Or.inr ⟨rfl, rfl⟩, he'.symm⟩ }
  let iso₆ : Graph.Iso (Graph.ofSimpleGraph S₆.coe) (K₃.subdivide 2 (by decide)) :=
    isoWith.trans (K₃.subdivideWithIso 2 (by decide) fst₃ snd₃ hlink₃
      K₃.subdivideFst K₃.subdivideSnd K₃.isLink_subdivideFst_subdivideSnd)
  have h4 : ∀ v₀ v₁ v₂ v₃ : Fin 6,
      G₆.Adj v₀ v₁ → G₆.Adj v₁ v₂ → G₆.Adj v₂ v₃ → G₆.Adj v₃ v₀ → v₀ = v₂ ∨ v₁ = v₃ := by
    decide
  have hno4 : ¬ ∃ (v : Fin 6) (p : G₆.Walk v v), p.IsCycle ∧ p.length = 2 * 2 := by
    rintro ⟨v₀, p, hp, hlen⟩
    cases p with
    | nil => dsimp at hlen; omega
    | @cons _ v₁ _ h01 p₁ =>
      cases p₁ with
      | nil => dsimp at hlen; omega
      | @cons _ v₂ _ h12 p₂ =>
        cases p₂ with
        | nil => dsimp at hlen; omega
        | @cons _ v₃ _ h23 p₃ =>
          cases p₃ with
          | nil => dsimp at hlen; omega
          | @cons _ v₄ _ h34 p₄ =>
            cases p₄ with
            | cons => dsimp at hlen; omega
            | nil =>
              have hnodup := hp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                not_or] at hnodup
              rcases h4 v₀ v₁ v₂ v₃ h01 h12 h23 h34 with h02 | h13
              · exact hnodup.2.1.2 h02.symm
              · exact hnodup.1.2.1 h13
  have hK₃_loopless : K₃.Loopless :=
    loopless_of_subgraph_iso_subdivide (by decide) iso₆ (Or.inl rfl)
  have hK₃_simple : K₃.Simple :=
    simple_of_subgraph_iso_subdivide (by decide) iso₆ (Or.inl rfl) hno4
  let isoC₃ := (Graph.toSimpleGraphOfSimpleGraphIso (SimpleGraph.cycleGraph 3)).symm
  let c₃ : K₃.toSimpleGraph.Walk (isoC₃ 0) (isoC₃ 0) :=
    (SimpleGraph.cycleGraph.cycle 0).map isoC₃.toHom
  have hc₃ : c₃.IsCycle := isCycle_map_of_injective isoC₃.toHom isoC₃.injective
    SimpleGraph.cycleGraph.isCycle_cycle
  obtain ⟨v, p, hp, hlen⟩ :=
    exists_cycle_mul_of_subgraph_iso_subdivide (by decide) iso₆ hK₃_loopless c₃ hc₃
  refine ⟨hK₃_simple, v, p, hp, ?_⟩
  rw [hlen, SimpleGraph.Walk.length_map, SimpleGraph.cycleGraph.length_cycle]

end ConcreteWitnesses

end Graph
