/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Dynamics.OrbitEquivalence.GeneralizedBratteli
import all PaperLib.Dynamics.OrbitEquivalence.GeneralizedBratteli

/-!
# Ordered Generalized Bratteli Diagrams and Vershik Transformations

This file develops ordered generalized Bratteli diagrams, minimal and maximal incoming edges,
minimal and maximal infinite paths (`minPaths`, `maxPaths`), the partial Vershik successor and
predecessor maps (`vershikPartial`, `vershikPartialInv`), global Borel Vershik automorphisms
(`IsVershikMap`), tower heights (`height`), and cylinder tail invariance (`IsCylinderTailInvariant`)
(Bezuglyi, Dooley, and Kwiatkowski 2006; Bezuglyi, Jorgensen, and Sanadhya 2024).

## Main declarations

- `Dynamics.OrderedGeneralizedBratteli`: generalized Bratteli diagram equipped with linear orders on
  incoming edges into every vertex `w : Vertex (i + 1)`.
- `Dynamics.OrderedGeneralizedBratteli.maxPaths` / `minPaths`: closed Borel sets `Y_max` and `Y_min`
  of maximal and minimal infinite paths.
- `Dynamics.OrderedGeneralizedBratteli.vershikPartial` / `vershikPartialInv`: canonical partial
  Vershik successor `Y_B \ Y_max → Y_B \ Y_min` and its inverse.
- `Dynamics.OrderedGeneralizedBratteli.IsVershikMap` / `exists_isVershikMap_iff`: global Borel
  Vershik automorphisms and their existence iff `Y_max` and `Y_min` are equipotent.
- `Dynamics.OrderedGeneralizedBratteli.height` / `IsCylinderTailInvariant`: recursive tower heights
  and cylinder tail invariance for Borel measures on `PathSpace B.diagram`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace Dynamics

/-- An ordered generalized Bratteli diagram: a generalized Bratteli diagram equipped with a
linear order on the incoming edges `{e : Edge i // range i e = w}` of every vertex
`w : Vertex (i + 1)`. -/
structure OrderedGeneralizedBratteli.{u, v} extends GeneralizedBratteliDiagram.{u, v} where
  /-- Linear order on incoming edges into `w : Vertex (i + 1)`. -/
  edgeOrder : ∀ (i : ℕ) (w : Vertex (i + 1)), LinearOrder {e : Edge i // range i e = w}

namespace OrderedGeneralizedBratteli

universe u v

variable (B : OrderedGeneralizedBratteli.{u, v})

/-- Coercion to the underlying `GeneralizedBratteliDiagram`. -/
abbrev diagram : GeneralizedBratteliDiagram.{u, v} := B.toGeneralizedBratteliDiagram

/-- Strict partial order on `B.Edge i`: `e₁ < e₂` iff `B.range i e₁ = B.range i e₂` and `e₁`
precedes `e₂` in `B.edgeOrder i (B.range i e₁)`. -/
def edgeLt (i : ℕ) (e₁ e₂ : B.Edge i) : Prop :=
  ∃ h : B.range i e₁ = B.range i e₂,
    @LT.lt _ (B.edgeOrder i (B.range i e₁)).toLT
      ⟨e₁, rfl⟩ ⟨e₂, h.symm⟩

/-- `e : B.Edge i` is maximal among incoming edges into `B.range i e`. -/
def IsMaxEdge (i : ℕ) (e : B.Edge i) : Prop :=
  ∀ e' : B.Edge i, B.range i e' = B.range i e → ¬ B.edgeLt i e e'

/-- `e : B.Edge i` is minimal among incoming edges into `B.range i e`. -/
def IsMinEdge (i : ℕ) (e : B.Edge i) : Prop :=
  ∀ e' : B.Edge i, B.range i e' = B.range i e → ¬ B.edgeLt i e' e

private lemma edgeLt_iff_lt_at {i : ℕ} {w : B.Vertex (i + 1)} {e₁ e₂ : B.Edge i}
    (h₁ : B.range i e₁ = w) (h₂ : B.range i e₂ = w) :
    B.edgeLt i e₁ e₂ ↔
      @LT.lt _ (B.edgeOrder i w).toLT ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ := by
  subst h₁
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h₂.symm, h⟩⟩

theorem edgeLt_irrefl (i : ℕ) (e : B.Edge i) : ¬ B.edgeLt i e e := by
  rintro ⟨_, hlt⟩
  let _ : LinearOrder {e' : B.Edge i // B.range i e' = B.range i e} :=
    B.edgeOrder i (B.range i e)
  exact lt_irrefl _ hlt

theorem edgeLt_trans {i : ℕ} {e₁ e₂ e₃ : B.Edge i}
    (h₁₂ : B.edgeLt i e₁ e₂) (h₂₃ : B.edgeLt i e₂ e₃) : B.edgeLt i e₁ e₃ := by
  have hr₁₂ := h₁₂.1
  have hr₂₃ := h₂₃.1
  let _ : LinearOrder {e : B.Edge i // B.range i e = B.range i e₁} :=
    B.edgeOrder i (B.range i e₁)
  exact (edgeLt_iff_lt_at B rfl (hr₁₂.trans hr₂₃).symm).mpr
    (lt_trans
      ((edgeLt_iff_lt_at B rfl hr₁₂.symm).mp h₁₂)
      ((edgeLt_iff_lt_at B hr₁₂.symm (hr₁₂.trans hr₂₃).symm).mp h₂₃))

theorem edgeLt_trichotomy {i : ℕ} {e₁ e₂ : B.Edge i} (hr : B.range i e₁ = B.range i e₂) :
    B.edgeLt i e₁ e₂ ∨ e₁ = e₂ ∨ B.edgeLt i e₂ e₁ := by
  let _ : LinearOrder {e : B.Edge i // B.range i e = B.range i e₁} :=
    B.edgeOrder i (B.range i e₁)
  rcases lt_trichotomy
      (⟨e₁, rfl⟩ : {e : B.Edge i // B.range i e = B.range i e₁})
      ⟨e₂, hr.symm⟩ with hlt | heq | hgt
  · exact Or.inl ((edgeLt_iff_lt_at B rfl hr.symm).mpr hlt)
  · exact Or.inr (Or.inl (congrArg Subtype.val heq))
  · exact Or.inr (Or.inr ((edgeLt_iff_lt_at B hr.symm rfl).mpr hgt))

private noncomputable def incomingSetFinset (i : ℕ) (w : B.Vertex (i + 1)) :
    Finset {e : B.Edge i // B.range i e = w} := by
  classical
  let _ : Fintype {e : B.Edge i // B.range i e = w} := (B.diagram.finite_incoming i w).fintype
  exact Finset.univ

private lemma nonempty_incomingSetFinset (i : ℕ) (w : B.Vertex (i + 1)) :
    (incomingSetFinset B i w).Nonempty := by
  classical
  let _ : Fintype {e : B.Edge i // B.range i e = w} := (B.diagram.finite_incoming i w).fintype
  obtain ⟨e, he⟩ := B.diagram.nonempty_incoming i w
  exact ⟨⟨e, he⟩, Finset.mem_univ _⟩

/-- The unique minimal incoming edge into `w : B.Vertex (i + 1)`. -/
noncomputable def minIncomingEdge (i : ℕ) (w : B.Vertex (i + 1)) : B.Edge i :=
  let _ : LinearOrder {e : B.Edge i // B.range i e = w} := B.edgeOrder i w
  ((incomingSetFinset B i w).min' (nonempty_incomingSetFinset B i w)).1

/-- The unique maximal incoming edge into `w : B.Vertex (i + 1)`. -/
noncomputable def maxIncomingEdge (i : ℕ) (w : B.Vertex (i + 1)) : B.Edge i :=
  let _ : LinearOrder {e : B.Edge i // B.range i e = w} := B.edgeOrder i w
  ((incomingSetFinset B i w).max' (nonempty_incomingSetFinset B i w)).1

theorem range_minIncomingEdge (i : ℕ) (w : B.Vertex (i + 1)) :
    B.range i (B.minIncomingEdge i w) = w := by
  let _ : LinearOrder {e : B.Edge i // B.range i e = w} := B.edgeOrder i w
  exact ((incomingSetFinset B i w).min' (nonempty_incomingSetFinset B i w)).2

theorem range_maxIncomingEdge (i : ℕ) (w : B.Vertex (i + 1)) :
    B.range i (B.maxIncomingEdge i w) = w := by
  let _ : LinearOrder {e : B.Edge i // B.range i e = w} := B.edgeOrder i w
  exact ((incomingSetFinset B i w).max' (nonempty_incomingSetFinset B i w)).2

theorem isMinEdge_minIncomingEdge (i : ℕ) (w : B.Vertex (i + 1)) :
    B.IsMinEdge i (B.minIncomingEdge i w) := by
  classical
  intro e' he' hlt
  have he'w : B.range i e' = w := he'.trans (B.range_minIncomingEdge i w)
  let _ : LinearOrder {e : B.Edge i // B.range i e = w} := B.edgeOrder i w
  let _ : Fintype {e : B.Edge i // B.range i e = w} := (B.diagram.finite_incoming i w).fintype
  have hle : (incomingSetFinset B i w).min' (nonempty_incomingSetFinset B i w) ≤ ⟨e', he'w⟩ :=
    Finset.min'_le _ _ (Finset.mem_univ _)
  exact not_lt_of_ge hle ((edgeLt_iff_lt_at B he'w (B.range_minIncomingEdge i w)).mp hlt)

theorem isMaxEdge_maxIncomingEdge (i : ℕ) (w : B.Vertex (i + 1)) :
    B.IsMaxEdge i (B.maxIncomingEdge i w) := by
  classical
  intro e' he' hlt
  have he'w : B.range i e' = w := he'.trans (B.range_maxIncomingEdge i w)
  let _ : LinearOrder {e : B.Edge i // B.range i e = w} := B.edgeOrder i w
  let _ : Fintype {e : B.Edge i // B.range i e = w} := (B.diagram.finite_incoming i w).fintype
  have hle : ⟨e', he'w⟩ ≤ (incomingSetFinset B i w).max' (nonempty_incomingSetFinset B i w) :=
    Finset.le_max' _ _ (Finset.mem_univ _)
  exact not_lt_of_ge hle ((edgeLt_iff_lt_at B (B.range_maxIncomingEdge i w) he'w).mp hlt)

theorem eq_minIncomingEdge_of_isMinEdge {i : ℕ} {e : B.Edge i} (hmin : B.IsMinEdge i e) :
    e = B.minIncomingEdge i (B.range i e) := by
  have hw := B.range_minIncomingEdge i (B.range i e)
  rcases B.edgeLt_trichotomy hw.symm with hlt | heq | hgt
  · exact (B.isMinEdge_minIncomingEdge i (B.range i e) e hw.symm hlt).elim
  · exact heq
  · exact (hmin _ hw hgt).elim

theorem eq_maxIncomingEdge_of_isMaxEdge {i : ℕ} {e : B.Edge i} (hmax : B.IsMaxEdge i e) :
    e = B.maxIncomingEdge i (B.range i e) := by
  have hw := B.range_maxIncomingEdge i (B.range i e)
  rcases B.edgeLt_trichotomy hw.symm with hlt | heq | hgt
  · exact (hmax _ hw hlt).elim
  · exact heq
  · exact (B.isMaxEdge_maxIncomingEdge i (B.range i e) e hw.symm hgt).elim

/-- The immediate successor of a non-maximal edge `e : B.Edge i` among edges into `B.range i e`
(and `e` itself if `e` is maximal). -/
noncomputable def edgeSucc (i : ℕ) (e : B.Edge i) : B.Edge i := by
  classical
  let _ : LinearOrder {e' : B.Edge i // B.range i e' = B.range i e} :=
    B.edgeOrder i (B.range i e)
  let _ : Fintype {e' : B.Edge i // B.range i e' = B.range i e} :=
    (B.diagram.finite_incoming i (B.range i e)).fintype
  let x : {e' : B.Edge i // B.range i e' = B.range i e} := ⟨e, rfl⟩
  let S : Finset {e' : B.Edge i // B.range i e' = B.range i e} :=
    Finset.univ.filter fun y ↦ x < y
  exact if h : S.Nonempty then (S.min' h).1 else e

/-- The immediate predecessor of a non-minimal edge `e : B.Edge i` among edges into `B.range i e`
(and `e` itself if `e` is minimal). -/
noncomputable def edgePred (i : ℕ) (e : B.Edge i) : B.Edge i := by
  classical
  let _ : LinearOrder {e' : B.Edge i // B.range i e' = B.range i e} :=
    B.edgeOrder i (B.range i e)
  let _ : Fintype {e' : B.Edge i // B.range i e' = B.range i e} :=
    (B.diagram.finite_incoming i (B.range i e)).fintype
  let x : {e' : B.Edge i // B.range i e' = B.range i e} := ⟨e, rfl⟩
  let P : Finset {e' : B.Edge i // B.range i e' = B.range i e} :=
    Finset.univ.filter fun y ↦ y < x
  exact if h : P.Nonempty then (P.max' h).1 else e

theorem range_edgeSucc (i : ℕ) (e : B.Edge i) : B.range i (B.edgeSucc i e) = B.range i e := by
  classical
  let _ : LinearOrder {e' : B.Edge i // B.range i e' = B.range i e} :=
    B.edgeOrder i (B.range i e)
  let _ : Fintype {e' : B.Edge i // B.range i e' = B.range i e} :=
    (B.diagram.finite_incoming i (B.range i e)).fintype
  dsimp only [edgeSucc]
  split_ifs with h
  · exact ((Finset.univ.filter _).min' h).2
  · rfl

theorem range_edgePred (i : ℕ) (e : B.Edge i) : B.range i (B.edgePred i e) = B.range i e := by
  classical
  let _ : LinearOrder {e' : B.Edge i // B.range i e' = B.range i e} :=
    B.edgeOrder i (B.range i e)
  let _ : Fintype {e' : B.Edge i // B.range i e' = B.range i e} :=
    (B.diagram.finite_incoming i (B.range i e)).fintype
  dsimp only [edgePred]
  split_ifs with h
  · exact ((Finset.univ.filter _).max' h).2
  · rfl

private lemma edgeSucc_spec {i : ℕ} {e e' : B.Edge i}
    (hr : B.range i e' = B.range i e) (hlt : B.edgeLt i e e') :
    B.edgeLt i e (B.edgeSucc i e) ∧ ¬ B.edgeLt i e' (B.edgeSucc i e) := by
  classical
  let _ : LinearOrder {e'' : B.Edge i // B.range i e'' = B.range i e} :=
    B.edgeOrder i (B.range i e)
  let _ : Fintype {e'' : B.Edge i // B.range i e'' = B.range i e} :=
    (B.diagram.finite_incoming i (B.range i e)).fintype
  let x : {e'' : B.Edge i // B.range i e'' = B.range i e} := ⟨e, rfl⟩
  let S : Finset {e'' : B.Edge i // B.range i e'' = B.range i e} :=
    Finset.univ.filter fun y ↦ x < y
  have hS : S.Nonempty :=
    ⟨⟨e', hr⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (edgeLt_iff_lt_at B rfl hr).mp hlt⟩⟩
  have hes : B.edgeSucc i e = (S.min' hS).1 := by
    dsimp only [edgeSucc]
    exact dite_eq_left_of_eq_true (eq_true hS)
  have hlt' : x < S.min' hS := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hes' : (⟨B.edgeSucc i e, B.range_edgeSucc i e⟩ :
      {e'' : B.Edge i // B.range i e'' = B.range i e}) = S.min' hS :=
    Subtype.ext hes
  have hmin_le : S.min' hS ≤ ⟨e', hr⟩ := Finset.min'_le S ⟨e', hr⟩
    (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (edgeLt_iff_lt_at B rfl hr).mp hlt⟩)
  rw [← hes'] at hlt' hmin_le
  exact ⟨(edgeLt_iff_lt_at B rfl (B.range_edgeSucc i e)).mpr hlt',
    fun hlt2 ↦ not_lt_of_ge hmin_le ((edgeLt_iff_lt_at B hr (B.range_edgeSucc i e)).mp hlt2)⟩

private lemma edgePred_spec {i : ℕ} {e e' : B.Edge i}
    (hr : B.range i e' = B.range i e) (hlt : B.edgeLt i e' e) :
    B.edgeLt i (B.edgePred i e) e ∧ ¬ B.edgeLt i (B.edgePred i e) e' := by
  classical
  let _ : LinearOrder {e'' : B.Edge i // B.range i e'' = B.range i e} :=
    B.edgeOrder i (B.range i e)
  let _ : Fintype {e'' : B.Edge i // B.range i e'' = B.range i e} :=
    (B.diagram.finite_incoming i (B.range i e)).fintype
  let x : {e'' : B.Edge i // B.range i e'' = B.range i e} := ⟨e, rfl⟩
  let P : Finset {e'' : B.Edge i // B.range i e'' = B.range i e} :=
    Finset.univ.filter fun y ↦ y < x
  have hP : P.Nonempty :=
    ⟨⟨e', hr⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (edgeLt_iff_lt_at B hr rfl).mp hlt⟩⟩
  have hep : B.edgePred i e = (P.max' hP).1 := by
    dsimp only [edgePred]
    exact dite_eq_left_of_eq_true (eq_true hP)
  have hlt' : P.max' hP < x := (Finset.mem_filter.mp (Finset.max'_mem P hP)).2
  have hep' : (⟨B.edgePred i e, B.range_edgePred i e⟩ :
      {e'' : B.Edge i // B.range i e'' = B.range i e}) = P.max' hP :=
    Subtype.ext hep
  have hle_max : ⟨e', hr⟩ ≤ P.max' hP := Finset.le_max' P ⟨e', hr⟩
    (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (edgeLt_iff_lt_at B hr rfl).mp hlt⟩)
  rw [← hep'] at hlt' hle_max
  exact ⟨(edgeLt_iff_lt_at B (B.range_edgePred i e) rfl).mpr hlt',
    fun hlt2 ↦ not_lt_of_ge hle_max ((edgeLt_iff_lt_at B (B.range_edgePred i e) hr).mp hlt2)⟩

theorem edgeLt_edgeSucc {i : ℕ} {e : B.Edge i} (hmax : ¬ B.IsMaxEdge i e) :
    B.edgeLt i e (B.edgeSucc i e) := by
  rw [IsMaxEdge] at hmax
  push Not at hmax
  obtain ⟨e', he', hlt⟩ := hmax
  exact (B.edgeSucc_spec he' hlt).1

theorem not_isMinEdge_edgeSucc {i : ℕ} {e : B.Edge i} (hmax : ¬ B.IsMaxEdge i e) :
    ¬ B.IsMinEdge i (B.edgeSucc i e) := by
  intro hmin
  exact hmin e (B.range_edgeSucc i e).symm (B.edgeLt_edgeSucc hmax)

theorem edgeLt_edgePred {i : ℕ} {e : B.Edge i} (hmin : ¬ B.IsMinEdge i e) :
    B.edgeLt i (B.edgePred i e) e := by
  rw [IsMinEdge] at hmin
  push Not at hmin
  obtain ⟨e', he', hlt⟩ := hmin
  exact (B.edgePred_spec he' hlt).1

theorem not_isMaxEdge_edgePred {i : ℕ} {e : B.Edge i} (hmin : ¬ B.IsMinEdge i e) :
    ¬ B.IsMaxEdge i (B.edgePred i e) := by
  intro hmax
  exact hmax e (B.range_edgePred i e).symm (B.edgeLt_edgePred hmin)

theorem edgePred_edgeSucc {i : ℕ} {e : B.Edge i} (hmax : ¬ B.IsMaxEdge i e) :
    B.edgePred i (B.edgeSucc i e) = e := by
  have hlt_es : B.edgeLt i e (B.edgeSucc i e) := B.edgeLt_edgeSucc hmax
  have hr_ep : B.range i (B.edgePred i (B.edgeSucc i e)) = B.range i e :=
    (B.range_edgePred i (B.edgeSucc i e)).trans (B.range_edgeSucc i e)
  rcases B.edgeLt_trichotomy hr_ep with hlt1 | heq | hgt1
  · exact ((B.edgePred_spec (B.range_edgeSucc i e).symm hlt_es).2 hlt1).elim
  · exact heq
  · exact ((B.edgeSucc_spec hr_ep hgt1).2
      (B.edgeLt_edgePred (B.not_isMinEdge_edgeSucc hmax))).elim

theorem edgeSucc_edgePred {i : ℕ} {e : B.Edge i} (hmin : ¬ B.IsMinEdge i e) :
    B.edgeSucc i (B.edgePred i e) = e := by
  have hlt_ep : B.edgeLt i (B.edgePred i e) e := B.edgeLt_edgePred hmin
  have hr_es : B.range i (B.edgeSucc i (B.edgePred i e)) = B.range i e :=
    (B.range_edgeSucc i (B.edgePred i e)).trans (B.range_edgePred i e)
  rcases B.edgeLt_trichotomy hr_es with hlt1 | heq | hgt1
  · exact ((B.edgePred_spec hr_es hlt1).2
      (B.edgeLt_edgeSucc (B.not_isMaxEdge_edgePred hmin))).elim
  · exact heq
  · exact ((B.edgeSucc_spec (B.range_edgePred i e).symm hlt_ep).2 hgt1).elim

/-! ### 2. Maximal and Minimal Infinite Paths and Minimal/Maximal Prefixes -/

/-- The set `Y_max` of maximal infinite paths in `PathSpace B.diagram`. -/
def maxPaths : Set (PathSpace B.diagram) :=
  {y | ∀ i : ℕ, B.IsMaxEdge i (y i)}

/-- The set `Y_min` of minimal infinite paths in `PathSpace B.diagram`. -/
def minPaths : Set (PathSpace B.diagram) :=
  {y | ∀ i : ℕ, B.IsMinEdge i (y i)}

@[simp, grind =]
theorem mem_maxPaths_iff {y : PathSpace B.diagram} :
    y ∈ B.maxPaths ↔ ∀ i : ℕ, B.IsMaxEdge i (y i) := Iff.rfl

@[simp, grind =]
theorem mem_minPaths_iff {y : PathSpace B.diagram} :
    y ∈ B.minPaths ↔ ∀ i : ℕ, B.IsMinEdge i (y i) := Iff.rfl

theorem isClosed_maxPaths : IsClosed B.maxPaths := by
  have heq :
      B.maxPaths = ⋂ i : ℕ, (fun y : PathSpace B.diagram ↦ y i) ⁻¹' {e | B.IsMaxEdge i e} := by
    ext y
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  let _ : TopologicalSpace (B.Edge i) := ⊥
  let _ : DiscreteTopology (B.Edge i) := ⟨rfl⟩
  exact (isClosed_discrete _).preimage (PathSpace.continuous_edge_eval i)

theorem isClosed_minPaths : IsClosed B.minPaths := by
  have heq :
      B.minPaths = ⋂ i : ℕ, (fun y : PathSpace B.diagram ↦ y i) ⁻¹' {e | B.IsMinEdge i e} := by
    ext y
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  let _ : TopologicalSpace (B.Edge i) := ⊥
  let _ : DiscreteTopology (B.Edge i) := ⟨rfl⟩
  exact (isClosed_discrete _).preimage (PathSpace.continuous_edge_eval i)

theorem measurableSet_maxPaths : MeasurableSet B.maxPaths :=
  B.isClosed_maxPaths.measurableSet

theorem measurableSet_minPaths : MeasurableSet B.minPaths :=
  B.isClosed_minPaths.measurableSet

private lemma snoc_endVertex {n : ℕ} (p : B.diagram.PrefixPath (n + 1)) (e : B.Edge (n + 1))
    (he : B.range n (p.edge ⟨n, Nat.lt_succ_self n⟩) = B.source (n + 1) e) :
    (p.snoc e he).endVertex = B.range (n + 1) e := by
  have h1 : ¬ (n + 1 < n + 1) := Nat.lt_irrefl (n + 1)
  change B.range (n + 1)
    (if h : n + 1 < n + 1 then p.edge ⟨n + 1, h⟩ else cast (congrArg B.Edge (by omega)) e) = _
  rw [dite_eq_right_of_eq_false (eq_false h1), cast_eq]

private lemma snoc_edge_of_lt {n : ℕ} (p : B.diagram.PrefixPath (n + 1)) (e : B.Edge (n + 1))
    (he : p.endVertex = B.source (n + 1) e)
    (j : Fin (n + 2)) (hj : j.1 < n + 1) :
    (p.snoc e he).edge j = p.edge ⟨j.1, hj⟩ := by
  change (if h : j.1 < n + 1 then p.edge ⟨j.1, h⟩ else cast (congrArg B.Edge (by omega)) e) = _
  rw [dite_eq_left_of_eq_true (eq_true hj)]

private lemma snoc_edge_last {n : ℕ} (p : B.diagram.PrefixPath (n + 1)) (e : B.Edge (n + 1))
    (he : p.endVertex = B.source (n + 1) e) :
    (p.snoc e he).edge ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = e := by
  have h1 : ¬ (n + 1 < n + 1) := Nat.lt_irrefl (n + 1)
  change (if h : n + 1 < n + 1 then p.edge ⟨n + 1, h⟩ else
    cast (congrArg B.Edge (show n + 1 = n + 1 from rfl)) e) = _
  rw [dite_eq_right_of_eq_false (eq_false h1), cast_eq]

private noncomputable def minimalPrefixToAux :
    ∀ (n : ℕ) (w : B.Vertex (n + 1)), {p : B.diagram.PrefixPath (n + 1) // p.endVertex = w}
  | 0, w =>
    ⟨GeneralizedBratteliDiagram.PrefixPath.single (B.minIncomingEdge 0 w),
      B.range_minIncomingEdge 0 w⟩
  | n + 1, w =>
    let e := B.minIncomingEdge (n + 1) w
    let ih := minimalPrefixToAux n (B.source (n + 1) e)
    ⟨ih.1.snoc e ih.2, (snoc_endVertex B ih.1 e ih.2).trans (B.range_minIncomingEdge (n + 1) w)⟩

private noncomputable def maximalPrefixToAux :
    ∀ (n : ℕ) (w : B.Vertex (n + 1)), {p : B.diagram.PrefixPath (n + 1) // p.endVertex = w}
  | 0, w =>
    ⟨GeneralizedBratteliDiagram.PrefixPath.single (B.maxIncomingEdge 0 w),
      B.range_maxIncomingEdge 0 w⟩
  | n + 1, w =>
    let e := B.maxIncomingEdge (n + 1) w
    let ih := maximalPrefixToAux n (B.source (n + 1) e)
    ⟨ih.1.snoc e ih.2, (snoc_endVertex B ih.1 e ih.2).trans (B.range_maxIncomingEdge (n + 1) w)⟩

/-- The unique minimal prefix path of length `n + 1` terminating at `w : B.Vertex (n + 1)`. -/
noncomputable def minimalPrefixTo (n : ℕ) (w : B.Vertex (n + 1)) : B.diagram.PrefixPath (n + 1) :=
  (minimalPrefixToAux B n w).1

/-- The unique maximal prefix path of length `n + 1` terminating at `w : B.Vertex (n + 1)`. -/
noncomputable def maximalPrefixTo (n : ℕ) (w : B.Vertex (n + 1)) : B.diagram.PrefixPath (n + 1) :=
  (maximalPrefixToAux B n w).1

theorem minimalPrefixTo_endVertex (n : ℕ) (w : B.Vertex (n + 1)) :
    (B.minimalPrefixTo n w).endVertex = w :=
  (minimalPrefixToAux B n w).2

theorem maximalPrefixTo_endVertex (n : ℕ) (w : B.Vertex (n + 1)) :
    (B.maximalPrefixTo n w).endVertex = w :=
  (maximalPrefixToAux B n w).2

theorem minimalPrefixTo_isMinEdge :
    ∀ (n : ℕ) (w : B.Vertex (n + 1)) (j : Fin (n + 1)),
      B.IsMinEdge j.1 ((B.minimalPrefixTo n w).edge j)
  | 0, w, j => by
    fin_cases j
    exact B.isMinEdge_minIncomingEdge 0 w
  | n + 1, w, j => by
    dsimp only [minimalPrefixTo, minimalPrefixToAux]
    by_cases hj : j.1 < n + 1
    · rw [snoc_edge_of_lt B _ _ _ j hj]
      exact minimalPrefixTo_isMinEdge n _ ⟨j.1, hj⟩
    · rcases j with ⟨jv, hjv⟩
      dsimp only at hj ⊢
      have hjn : jv = n + 1 := by omega
      subst hjn
      rw [snoc_edge_last]
      exact B.isMinEdge_minIncomingEdge (n + 1) w

theorem maximalPrefixTo_isMaxEdge :
    ∀ (n : ℕ) (w : B.Vertex (n + 1)) (j : Fin (n + 1)),
      B.IsMaxEdge j.1 ((B.maximalPrefixTo n w).edge j)
  | 0, w, j => by
    fin_cases j
    exact B.isMaxEdge_maxIncomingEdge 0 w
  | n + 1, w, j => by
    dsimp only [maximalPrefixTo, maximalPrefixToAux]
    by_cases hj : j.1 < n + 1
    · rw [snoc_edge_of_lt B _ _ _ j hj]
      exact maximalPrefixTo_isMaxEdge n _ ⟨j.1, hj⟩
    · rcases j with ⟨jv, hjv⟩
      dsimp only at hj ⊢
      have hjn : jv = n + 1 := by omega
      subst hjn
      rw [snoc_edge_last]
      exact B.isMaxEdge_maxIncomingEdge (n + 1) w

theorem eq_minimalPrefixTo_of_isMinEdge :
    ∀ (n : ℕ) (p : B.diagram.PrefixPath (n + 1)),
      (∀ j : Fin (n + 1), B.IsMinEdge j.1 (p.edge j)) →
      p = B.minimalPrefixTo n p.endVertex
  | 0, p, hmin => by
    ext j
    fin_cases j
    exact B.eq_minIncomingEdge_of_isMinEdge (hmin ⟨0, Nat.zero_lt_one⟩)
  | n + 1, p, hmin => by
    have hlast : p.edge ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = B.minIncomingEdge (n + 1) p.endVertex :=
      B.eq_minIncomingEdge_of_isMinEdge (hmin ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    have hinit : p.init = B.minimalPrefixTo n p.init.endVertex :=
      eq_minimalPrefixTo_of_isMinEdge n p.init fun j ↦ hmin j.castSucc
    have hend_eq : p.init.endVertex = B.source (n + 1) (B.minIncomingEdge (n + 1) p.endVertex) := by
      rw [← hlast]
      exact p.range_eq_source (j := n) (Nat.lt_succ_self (n + 1))
    have hinit' : p.init =
        B.minimalPrefixTo n (B.source (n + 1) (B.minIncomingEdge (n + 1) p.endVertex)) :=
      hinit.trans (congrArg (B.minimalPrefixTo n) hend_eq)
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · change p.edge ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
        (B.minimalPrefixTo (n + 1) p.endVertex).edge ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      dsimp only [minimalPrefixTo, minimalPrefixToAux]
      rw [snoc_edge_last]
      exact hlast
    · dsimp only [minimalPrefixTo, minimalPrefixToAux]
      rw [snoc_edge_of_lt B _ _ _ k.castSucc k.isLt]
      exact congrArg (fun q : B.diagram.PrefixPath (n + 1) ↦ q.edge k) hinit'

theorem eq_maximalPrefixTo_of_isMaxEdge :
    ∀ (n : ℕ) (p : B.diagram.PrefixPath (n + 1)),
      (∀ j : Fin (n + 1), B.IsMaxEdge j.1 (p.edge j)) →
      p = B.maximalPrefixTo n p.endVertex
  | 0, p, hmax => by
    ext j
    fin_cases j
    exact B.eq_maxIncomingEdge_of_isMaxEdge (hmax ⟨0, Nat.zero_lt_one⟩)
  | n + 1, p, hmax => by
    have hlast : p.edge ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = B.maxIncomingEdge (n + 1) p.endVertex :=
      B.eq_maxIncomingEdge_of_isMaxEdge (hmax ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    have hinit : p.init = B.maximalPrefixTo n p.init.endVertex :=
      eq_maximalPrefixTo_of_isMaxEdge n p.init fun j ↦ hmax j.castSucc
    have hend_eq : p.init.endVertex = B.source (n + 1) (B.maxIncomingEdge (n + 1) p.endVertex) := by
      rw [← hlast]
      exact p.range_eq_source (j := n) (Nat.lt_succ_self (n + 1))
    have hinit' : p.init =
        B.maximalPrefixTo n (B.source (n + 1) (B.maxIncomingEdge (n + 1) p.endVertex)) :=
      hinit.trans (congrArg (B.maximalPrefixTo n) hend_eq)
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · change p.edge ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
        (B.maximalPrefixTo (n + 1) p.endVertex).edge ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      dsimp only [maximalPrefixTo, maximalPrefixToAux]
      rw [snoc_edge_last]
      exact hlast
    · dsimp only [maximalPrefixTo, maximalPrefixToAux]
      rw [snoc_edge_of_lt B _ _ _ k.castSucc k.isLt]
      exact congrArg (fun q : B.diagram.PrefixPath (n + 1) ↦ q.edge k) hinit'

/-! ### 3. The Vershik Partial Transformation and Vershik Automorphisms -/

private noncomputable def replaceWithMinimalPrefix (m : ℕ) (g : B.Edge m)
    (y : PathSpace B.diagram) (hg : B.range m g = B.source (m + 1) (y (m + 1))) :
    PathSpace B.diagram where
  edge i :=
    if hi : i < m then
      match m, hi with
      | 0, hi => (Nat.not_lt_zero i hi).elim
      | k + 1, hi => (B.minimalPrefixTo k (B.source (k + 1) g)).edge ⟨i, hi⟩
    else if him : i = m then him ▸ g
    else y i
  range_eq_source' i := by
    cases m with
    | zero =>
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : ¬ (0 < 0) := Nat.lt_irrefl 0
        have h1 : ¬ (1 < 0) := Nat.not_lt_zero 1
        have hne : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
        simp only [h0, h1, hne, ↓reduceDIte]
        exact hg
      · have h0 : ¬ (i < 0) := Nat.not_lt_zero i
        have h1 : ¬ (i + 1 < 0) := Nat.not_lt_zero (i + 1)
        have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
        simp only [h0, h1, hi0, hne, ↓reduceDIte]
        exact y.range_eq_source i
    | succ k =>
      by_cases hi1 : i + 1 < k + 1
      · have hi : i < k + 1 := Nat.lt_of_succ_lt hi1
        simp only [hi, hi1, ↓reduceDIte]
        exact (B.minimalPrefixTo k (B.source (k + 1) g)).range_eq_source (j := i) hi1
      · by_cases hi : i < k + 1
        · have hik : i = k := by omega
          subst hik
          have hnot : ¬ (i + 1 < i + 1) := Nat.lt_irrefl (i + 1)
          simp only [Nat.lt_succ_self, hnot, ↓reduceDIte]
          exact B.minimalPrefixTo_endVertex i (B.source (i + 1) g)
        · by_cases him : i = k + 1
          · subst him
            have hnot1 : ¬ (k + 1 < k + 1) := Nat.lt_irrefl (k + 1)
            have hnot2 : ¬ (k + 2 < k + 1) := by omega
            have hne : k + 2 ≠ k + 1 := by omega
            simp only [hnot1, hnot2, hne, ↓reduceDIte]
            exact hg
          · have hnot2 : ¬ (i + 1 < k + 1) := hi1
            have hne2 : i + 1 ≠ k + 1 := by omega
            simp only [hi, hnot2, him, hne2, ↓reduceDIte]
            exact y.range_eq_source i

private noncomputable def replaceWithMaximalPrefix (m : ℕ) (g : B.Edge m)
    (y : PathSpace B.diagram) (hg : B.range m g = B.source (m + 1) (y (m + 1))) :
    PathSpace B.diagram where
  edge i :=
    if hi : i < m then
      match m, hi with
      | 0, hi => (Nat.not_lt_zero i hi).elim
      | k + 1, hi => (B.maximalPrefixTo k (B.source (k + 1) g)).edge ⟨i, hi⟩
    else if him : i = m then him ▸ g
    else y i
  range_eq_source' i := by
    cases m with
    | zero =>
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : ¬ (0 < 0) := Nat.lt_irrefl 0
        have h1 : ¬ (1 < 0) := Nat.not_lt_zero 1
        have hne : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
        simp only [h0, h1, hne, ↓reduceDIte]
        exact hg
      · have h0 : ¬ (i < 0) := Nat.not_lt_zero i
        have h1 : ¬ (i + 1 < 0) := Nat.not_lt_zero (i + 1)
        have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
        simp only [h0, h1, hi0, hne, ↓reduceDIte]
        exact y.range_eq_source i
    | succ k =>
      by_cases hi1 : i + 1 < k + 1
      · have hi : i < k + 1 := Nat.lt_of_succ_lt hi1
        simp only [hi, hi1, ↓reduceDIte]
        exact (B.maximalPrefixTo k (B.source (k + 1) g)).range_eq_source (j := i) hi1
      · by_cases hi : i < k + 1
        · have hik : i = k := by omega
          subst hik
          have hnot : ¬ (i + 1 < i + 1) := Nat.lt_irrefl (i + 1)
          simp only [Nat.lt_succ_self, hnot, ↓reduceDIte]
          exact B.maximalPrefixTo_endVertex i (B.source (i + 1) g)
        · by_cases him : i = k + 1
          · subst him
            have hnot1 : ¬ (k + 1 < k + 1) := Nat.lt_irrefl (k + 1)
            have hnot2 : ¬ (k + 2 < k + 1) := by omega
            have hne : k + 2 ≠ k + 1 := by omega
            simp only [hnot1, hnot2, hne, ↓reduceDIte]
            exact hg
          · have hnot2 : ¬ (i + 1 < k + 1) := hi1
            have hne2 : i + 1 ≠ k + 1 := by omega
            simp only [hi, hnot2, him, hne2, ↓reduceDIte]
            exact y.range_eq_source i

private noncomputable def vershikStepAt (m i : ℕ) (y : PathSpace B.diagram) : B.Edge i :=
  if hi : i < m then
    match m, hi with
    | 0, hi => (Nat.not_lt_zero i hi).elim
    | k + 1, hi =>
      (B.minimalPrefixTo k (B.source (k + 1) (B.edgeSucc (k + 1) (y (k + 1))))).edge ⟨i, hi⟩
  else if him : i = m then him ▸ B.edgeSucc m (y m)
  else y i

private noncomputable def vershikInvStepAt (m i : ℕ) (y : PathSpace B.diagram) : B.Edge i :=
  if hi : i < m then
    match m, hi with
    | 0, hi => (Nat.not_lt_zero i hi).elim
    | k + 1, hi =>
      (B.maximalPrefixTo k (B.source (k + 1) (B.edgePred (k + 1) (y (k + 1))))).edge ⟨i, hi⟩
  else if him : i = m then him ▸ B.edgePred m (y m)
  else y i

private lemma vershikStepAt_of_lt {k i : ℕ} (hi : i < k + 1) (y : PathSpace B.diagram) :
    vershikStepAt B (k + 1) i y =
      (B.minimalPrefixTo k (B.source (k + 1) (B.edgeSucc (k + 1) (y (k + 1))))).edge ⟨i, hi⟩ := by
  dsimp only [vershikStepAt]
  exact dite_eq_left_of_eq_true (eq_true hi)

private lemma vershikStepAt_self (m : ℕ) (y : PathSpace B.diagram) :
    vershikStepAt B m m y = B.edgeSucc m (y m) := by
  dsimp only [vershikStepAt]
  have hnot : ¬ (m < m) := Nat.lt_irrefl m
  simp only [hnot, ↓reduceDIte]

private lemma vershikStepAt_of_gt {m i : ℕ} (hi : m < i) (y : PathSpace B.diagram) :
    vershikStepAt B m i y = y i := by
  dsimp only [vershikStepAt]
  have hnot : ¬ (i < m) := by omega
  have hne : i ≠ m := by omega
  simp only [hnot, hne, ↓reduceDIte]

private lemma vershikInvStepAt_of_lt {k i : ℕ} (hi : i < k + 1) (y : PathSpace B.diagram) :
    vershikInvStepAt B (k + 1) i y =
      (B.maximalPrefixTo k (B.source (k + 1) (B.edgePred (k + 1) (y (k + 1))))).edge ⟨i, hi⟩ := by
  dsimp only [vershikInvStepAt]
  exact dite_eq_left_of_eq_true (eq_true hi)

private lemma vershikInvStepAt_self (m : ℕ) (y : PathSpace B.diagram) :
    vershikInvStepAt B m m y = B.edgePred m (y m) := by
  dsimp only [vershikInvStepAt]
  have hnot : ¬ (m < m) := Nat.lt_irrefl m
  simp only [hnot, ↓reduceDIte]

private lemma vershikInvStepAt_of_gt {m i : ℕ} (hi : m < i) (y : PathSpace B.diagram) :
    vershikInvStepAt B m i y = y i := by
  dsimp only [vershikInvStepAt]
  have hnot : ¬ (i < m) := by omega
  have hne : i ≠ m := by omega
  simp only [hnot, hne, ↓reduceDIte]

/-- The canonical Vershik successor map `φ : Y_B \ Y_max → Y_B \ Y_min` (extended by identity on
`Y_max`). -/
noncomputable def vershikPartial (y : PathSpace B.diagram) : PathSpace B.diagram := by
  classical
  exact
    if h : y ∈ B.maxPaths then y
    else
      let hex : ∃ m : ℕ, ¬ B.IsMaxEdge m (y m) := not_forall.mp h
      let m := Nat.find hex
      let g := B.edgeSucc m (y m)
      replaceWithMinimalPrefix B m g y ((B.range_edgeSucc m (y m)).trans (y.range_eq_source m))

/-- The canonical Vershik predecessor map `φ⁻¹ : Y_B \ Y_min → Y_B \ Y_max` (extended by identity on
`Y_min`). -/
noncomputable def vershikPartialInv (y : PathSpace B.diagram) : PathSpace B.diagram := by
  classical
  exact
    if h : y ∈ B.minPaths then y
    else
      let hex : ∃ m : ℕ, ¬ B.IsMinEdge m (y m) := not_forall.mp h
      let m := Nat.find hex
      let g := B.edgePred m (y m)
      replaceWithMaximalPrefix B m g y ((B.range_edgePred m (y m)).trans (y.range_eq_source m))

private lemma vershikPartial_edge_eq_vershikStepAt {y : PathSpace B.diagram}
    (hy : y ∉ B.maxPaths) {m : ℕ}
    (hm_min : ∀ k < m, B.IsMaxEdge k (y k)) (hm : ¬ B.IsMaxEdge m (y m)) (i : ℕ) :
    B.vershikPartial y i = vershikStepAt B m i y := by
  classical
  let ex : ∃ n : ℕ, ¬ B.IsMaxEdge n (y n) := not_forall.mp hy
  have hfind : Nat.find ex = m := by
    apply le_antisymm
    · exact Nat.find_min' ex hm
    · by_contra hlt
      exact Nat.find_spec ex (hm_min _ (Nat.lt_of_not_ge hlt))
  dsimp only [vershikPartial]
  rw [dite_eq_right_of_eq_false (eq_false hy)]
  refine (congrFun (congrArg (fun n ↦ (replaceWithMinimalPrefix B n (B.edgeSucc n (y n)) y
    ((B.range_edgeSucc n (y n)).trans (y.range_eq_source n))).edge) hfind) i).trans ?_
  cases m with
  | zero => dsimp only [replaceWithMinimalPrefix, vershikStepAt]
  | succ k => dsimp only [replaceWithMinimalPrefix, vershikStepAt]

private lemma vershikPartialInv_edge_eq_vershikInvStepAt {y : PathSpace B.diagram}
    (hy : y ∉ B.minPaths) {m : ℕ}
    (hm_min : ∀ k < m, B.IsMinEdge k (y k)) (hm : ¬ B.IsMinEdge m (y m)) (i : ℕ) :
    B.vershikPartialInv y i = vershikInvStepAt B m i y := by
  classical
  let ex : ∃ n : ℕ, ¬ B.IsMinEdge n (y n) := not_forall.mp hy
  have hfind : Nat.find ex = m := by
    apply le_antisymm
    · exact Nat.find_min' ex hm
    · by_contra hlt
      exact Nat.find_spec ex (hm_min _ (Nat.lt_of_not_ge hlt))
  dsimp only [vershikPartialInv]
  rw [dite_eq_right_of_eq_false (eq_false hy)]
  refine (congrFun (congrArg (fun n ↦ (replaceWithMaximalPrefix B n (B.edgePred n (y n)) y
    ((B.range_edgePred n (y n)).trans (y.range_eq_source n))).edge) hfind) i).trans ?_
  cases m with
  | zero => dsimp only [replaceWithMaximalPrefix, vershikInvStepAt]
  | succ k => dsimp only [replaceWithMaximalPrefix, vershikInvStepAt]

theorem vershikPartial_of_mem_maxPaths {y : PathSpace B.diagram} (hy : y ∈ B.maxPaths) :
    B.vershikPartial y = y := by
  classical
  dsimp only [vershikPartial]
  exact dite_eq_left_of_eq_true (eq_true hy)

theorem vershikPartialInv_of_mem_minPaths {y : PathSpace B.diagram} (hy : y ∈ B.minPaths) :
    B.vershikPartialInv y = y := by
  classical
  dsimp only [vershikPartialInv]
  exact dite_eq_left_of_eq_true (eq_true hy)

theorem vershikPartial_not_mem_minPaths {y : PathSpace B.diagram} (hy : y ∉ B.maxPaths) :
    B.vershikPartial y ∉ B.minPaths := by
  classical
  set m := Nat.find (not_forall.mp hy)
  have hm_min : ∀ k < m, B.IsMaxEdge k (y k) :=
    fun k hk ↦ not_not.mp (Nat.find_min (not_forall.mp hy) hk)
  have hm : ¬ B.IsMaxEdge m (y m) := Nat.find_spec (not_forall.mp hy)
  intro hmin
  have hmin_m := hmin m
  rw [vershikPartial_edge_eq_vershikStepAt B hy hm_min hm m, vershikStepAt_self] at hmin_m
  exact B.not_isMinEdge_edgeSucc hm hmin_m

theorem vershikPartialInv_not_mem_maxPaths {y : PathSpace B.diagram} (hy : y ∉ B.minPaths) :
    B.vershikPartialInv y ∉ B.maxPaths := by
  classical
  set m := Nat.find (not_forall.mp hy)
  have hm_min : ∀ k < m, B.IsMinEdge k (y k) :=
    fun k hk ↦ not_not.mp (Nat.find_min (not_forall.mp hy) hk)
  have hm : ¬ B.IsMinEdge m (y m) := Nat.find_spec (not_forall.mp hy)
  intro hmax
  have hmax_m := hmax m
  rw [vershikPartialInv_edge_eq_vershikInvStepAt B hy hm_min hm m, vershikInvStepAt_self] at hmax_m
  exact B.not_isMaxEdge_edgePred hm hmax_m

theorem tailEquiv_vershikPartial {y : PathSpace B.diagram} (hy : y ∉ B.maxPaths) :
    GeneralizedBratteliDiagram.tailEquiv B.diagram y (B.vershikPartial y) := by
  classical
  set m := Nat.find (not_forall.mp hy)
  have hm_min : ∀ k < m, B.IsMaxEdge k (y k) :=
    fun k hk ↦ not_not.mp (Nat.find_min (not_forall.mp hy) hk)
  have hm : ¬ B.IsMaxEdge m (y m) := Nat.find_spec (not_forall.mp hy)
  refine ⟨m + 1, fun i hi ↦ ?_⟩
  rw [vershikPartial_edge_eq_vershikStepAt B hy hm_min hm i, vershikStepAt_of_gt B (by omega)]

theorem vershikPartialInv_vershikPartial {y : PathSpace B.diagram} (hy : y ∉ B.maxPaths) :
    B.vershikPartialInv (B.vershikPartial y) = y := by
  classical
  have hy' : B.vershikPartial y ∉ B.minPaths := B.vershikPartial_not_mem_minPaths hy
  set m1 := Nat.find (not_forall.mp hy)
  have hm1_min : ∀ k < m1, B.IsMaxEdge k (y k) :=
    fun k hk ↦ not_not.mp (Nat.find_min (not_forall.mp hy) hk)
  have hm1_spec : ¬ B.IsMaxEdge m1 (y m1) := Nat.find_spec (not_forall.mp hy)
  set m2 := Nat.find (not_forall.mp hy')
  have hm2_min : ∀ k < m2, B.IsMinEdge k ((B.vershikPartial y) k) :=
    fun k hk ↦ not_not.mp (Nat.find_min (not_forall.mp hy') hk)
  have hm2_spec : ¬ B.IsMinEdge m2 ((B.vershikPartial y) m2) := Nat.find_spec (not_forall.mp hy')
  have hm2_eq : m2 = m1 := by
    apply le_antisymm
    · refine Nat.find_min' _ ?_
      rw [vershikPartial_edge_eq_vershikStepAt B hy hm1_min hm1_spec m1, vershikStepAt_self]
      exact B.not_isMinEdge_edgeSucc hm1_spec
    · by_contra hlt
      have hlt' : m2 < m1 := Nat.lt_of_not_ge hlt
      have hspec2 := hm2_spec
      rw [vershikPartial_edge_eq_vershikStepAt B hy hm1_min hm1_spec m2] at hspec2
      cases hm1_cases : m1 with
      | zero => rw [hm1_cases] at hlt'; exact Nat.not_lt_zero _ hlt'
      | succ k =>
        have hlt_k : m2 < k + 1 := hm1_cases ▸ hlt'
        have hrew : vershikStepAt B m1 m2 y = vershikStepAt B (k + 1) m2 y := by
          rw [hm1_cases]
        rw [hrew, vershikStepAt_of_lt B hlt_k] at hspec2
        exact hspec2 (B.minimalPrefixTo_isMinEdge k _ ⟨m2, hlt_k⟩)
  ext i
  rw [vershikPartialInv_edge_eq_vershikInvStepAt B hy' hm2_min hm2_spec i, hm2_eq]
  rcases lt_trichotomy i m1 with hi | rfl | hi
  · cases hm1_cases : m1 with
    | zero => rw [hm1_cases] at hi; exact (Nat.not_lt_zero i hi).elim
    | succ k =>
      have hi_k : i < k + 1 := hm1_cases ▸ hi
      have hpred_eq : B.edgePred (k + 1) ((B.vershikPartial y) (k + 1)) = y (k + 1) := by
        rw [vershikPartial_edge_eq_vershikStepAt B hy hm1_min hm1_spec (k + 1),
          show m1 = k + 1 from hm1_cases, vershikStepAt_self]
        exact B.edgePred_edgeSucc (hm1_cases ▸ hm1_spec)
      have hp_eq : GeneralizedBratteliDiagram.PathSpace.prefixOf y (k + 1) =
          B.maximalPrefixTo k (B.source (k + 1) (y (k + 1))) := by
        have hend : (GeneralizedBratteliDiagram.PathSpace.prefixOf y (k + 1)).endVertex =
            B.source (k + 1) (y (k + 1)) := y.range_eq_source k
        rw [← hend]
        refine eq_maximalPrefixTo_of_isMaxEdge B k
          (GeneralizedBratteliDiagram.PathSpace.prefixOf y (k + 1)) fun j ↦ ?_
        exact hm1_min j.1 (by rw [hm1_cases]; exact j.isLt)
      rw [vershikInvStepAt_of_lt B hi_k, hpred_eq, ← hp_eq]
      rfl
  · rw [vershikInvStepAt_self,
      vershikPartial_edge_eq_vershikStepAt B hy hm1_min hm1_spec m1,
      vershikStepAt_self]
    exact B.edgePred_edgeSucc hm1_spec
  · rw [vershikInvStepAt_of_gt B hi,
      vershikPartial_edge_eq_vershikStepAt B hy hm1_min hm1_spec i,
      vershikStepAt_of_gt B hi]

theorem vershikPartial_vershikPartialInv {y : PathSpace B.diagram} (hy : y ∉ B.minPaths) :
    B.vershikPartial (B.vershikPartialInv y) = y := by
  classical
  have hy' : B.vershikPartialInv y ∉ B.maxPaths := B.vershikPartialInv_not_mem_maxPaths hy
  set m1 := Nat.find (not_forall.mp hy)
  have hm1_min : ∀ k < m1, B.IsMinEdge k (y k) :=
    fun k hk ↦ not_not.mp (Nat.find_min (not_forall.mp hy) hk)
  have hm1_spec : ¬ B.IsMinEdge m1 (y m1) := Nat.find_spec (not_forall.mp hy)
  set m2 := Nat.find (not_forall.mp hy')
  have hm2_min : ∀ k < m2, B.IsMaxEdge k ((B.vershikPartialInv y) k) :=
    fun k hk ↦ not_not.mp (Nat.find_min (not_forall.mp hy') hk)
  have hm2_spec : ¬ B.IsMaxEdge m2 ((B.vershikPartialInv y) m2) :=
    Nat.find_spec (not_forall.mp hy')
  have hm2_eq : m2 = m1 := by
    apply le_antisymm
    · refine Nat.find_min' _ ?_
      rw [vershikPartialInv_edge_eq_vershikInvStepAt B hy hm1_min hm1_spec m1,
        vershikInvStepAt_self]
      exact B.not_isMaxEdge_edgePred hm1_spec
    · by_contra hlt
      have hlt' : m2 < m1 := Nat.lt_of_not_ge hlt
      have hspec2 := hm2_spec
      rw [vershikPartialInv_edge_eq_vershikInvStepAt B hy hm1_min hm1_spec m2] at hspec2
      cases hm1_cases : m1 with
      | zero => rw [hm1_cases] at hlt'; exact Nat.not_lt_zero _ hlt'
      | succ k =>
        have hlt_k : m2 < k + 1 := hm1_cases ▸ hlt'
        have hrew : vershikInvStepAt B m1 m2 y = vershikInvStepAt B (k + 1) m2 y := by
          rw [hm1_cases]
        rw [hrew, vershikInvStepAt_of_lt B hlt_k] at hspec2
        exact hspec2 (B.maximalPrefixTo_isMaxEdge k _ ⟨m2, hlt_k⟩)
  ext i
  rw [vershikPartial_edge_eq_vershikStepAt B hy' hm2_min hm2_spec i, hm2_eq]
  rcases lt_trichotomy i m1 with hi | rfl | hi
  · cases hm1_cases : m1 with
    | zero => rw [hm1_cases] at hi; exact (Nat.not_lt_zero i hi).elim
    | succ k =>
      have hi_k : i < k + 1 := hm1_cases ▸ hi
      have hsucc_eq : B.edgeSucc (k + 1) ((B.vershikPartialInv y) (k + 1)) = y (k + 1) := by
        rw [vershikPartialInv_edge_eq_vershikInvStepAt B hy hm1_min hm1_spec (k + 1),
          show m1 = k + 1 from hm1_cases, vershikInvStepAt_self]
        exact B.edgeSucc_edgePred (hm1_cases ▸ hm1_spec)
      have hp_eq : GeneralizedBratteliDiagram.PathSpace.prefixOf y (k + 1) =
          B.minimalPrefixTo k (B.source (k + 1) (y (k + 1))) := by
        have hend : (GeneralizedBratteliDiagram.PathSpace.prefixOf y (k + 1)).endVertex =
            B.source (k + 1) (y (k + 1)) := y.range_eq_source k
        rw [← hend]
        refine eq_minimalPrefixTo_of_isMinEdge B k
          (GeneralizedBratteliDiagram.PathSpace.prefixOf y (k + 1)) fun j ↦ ?_
        exact hm1_min j.1 (by rw [hm1_cases]; exact j.isLt)
      rw [vershikStepAt_of_lt B hi_k, hsucc_eq, ← hp_eq]
      rfl
  · rw [vershikStepAt_self,
      vershikPartialInv_edge_eq_vershikInvStepAt B hy hm1_min hm1_spec m1,
      vershikInvStepAt_self]
    exact B.edgeSucc_edgePred hm1_spec
  · rw [vershikStepAt_of_gt B hi,
      vershikPartialInv_edge_eq_vershikInvStepAt B hy hm1_min hm1_spec i,
      vershikInvStepAt_of_gt B hi]

theorem bijOn_vershikPartial :
    Set.BijOn B.vershikPartial B.maxPathsᶜ B.minPathsᶜ :=
  ⟨fun _ hy ↦ B.vershikPartial_not_mem_minPaths hy,
   fun _ hx _ hy hxy ↦ by
     have h1 := B.vershikPartialInv_vershikPartial hx
     have h2 := B.vershikPartialInv_vershikPartial hy
     rw [← h1, ← h2, hxy],
   fun z hz ↦ ⟨B.vershikPartialInv z, B.vershikPartialInv_not_mem_maxPaths hz,
     B.vershikPartial_vershikPartialInv hz⟩⟩

theorem measurable_vershikPartial : Measurable B.vershikPartial := by
  classical
  rw [PathSpace.measurable_iff_forall_discrete]
  intro i
  let _ : ∀ k, TopologicalSpace (B.Edge k) := fun _ ↦ ⊥
  let _ : ∀ k, DiscreteTopology (B.Edge k) := fun _ ↦ ⟨rfl⟩
  let _ : ∀ k, MeasurableSpace (B.Edge k) := fun _ ↦ ⊤
  have hmax_k : ∀ k : ℕ, MeasurableSet {y : PathSpace B.diagram | B.IsMaxEdge k (y k)} :=
    fun k ↦ @PathSpace.measurable_edge_eval B.diagram k {e | B.IsMaxEdge k e} trivial
  let E : ℕ → Set (PathSpace B.diagram) := fun m ↦
    {y | (∀ k < m, B.IsMaxEdge k (y k)) ∧ ¬ B.IsMaxEdge m (y m)}
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := by
    intro m
    have heq : E m = (⋂ k ∈ Finset.range m, {y | B.IsMaxEdge k (y k)}) ∩
        ({y | B.IsMaxEdge m (y m)})ᶜ := by
      ext y; simp [E]
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun k _ ↦ hmax_k k).inter (hmax_k m).compl
  intro s _
  have hf_meas : ∀ m : ℕ, Measurable (vershikStepAt B m i) := by
    intro m
    unfold vershikStepAt
    split_ifs with hi him
    · cases m with
      | zero => exact (Nat.not_lt_zero i hi).elim
      | succ k =>
        exact @Measurable.comp _ _ _ _ ⊤ _
          (fun e : B.Edge (k + 1) ↦
            (B.minimalPrefixTo k (B.source (k + 1) (B.edgeSucc (k + 1) e))).edge ⟨i, hi⟩)
          (fun y : PathSpace B.diagram ↦ y.edge (k + 1))
          (@measurable_of_countable _ _ ⊤ ⊤ _ _ _)
          (PathSpace.measurable_edge_eval (k + 1))
    · subst him
      exact @Measurable.comp _ _ _ _ ⊤ _
        (fun e : B.Edge i ↦ B.edgeSucc i e)
        (fun y : PathSpace B.diagram ↦ y.edge i)
        (@measurable_of_countable _ _ ⊤ ⊤ _ _ _)
        (PathSpace.measurable_edge_eval i)
    · exact PathSpace.measurable_edge_eval i
  have hpre : (fun y : PathSpace B.diagram ↦ B.vershikPartial y i) ⁻¹' s =
      (B.maxPaths ∩ (fun y : PathSpace B.diagram ↦ y i) ⁻¹' s) ∪
        ⋃ m : ℕ, (E m ∩ (vershikStepAt B m i) ⁻¹' s) := by
    ext y
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_iUnion]
    constructor
    · intro hy_mem
      by_cases hmax : y ∈ B.maxPaths
      · exact Or.inl ⟨hmax, by rwa [B.vershikPartial_of_mem_maxPaths hmax] at hy_mem⟩
      · right
        let hex := not_forall.mp hmax
        let m := Nat.find hex
        have hm_min : ∀ k < m, B.IsMaxEdge k (y k) :=
          fun k hk ↦ not_not.mp (Nat.find_min hex hk)
        have hm : ¬ B.IsMaxEdge m (y m) := Nat.find_spec hex
        refine ⟨m, ⟨hm_min, hm⟩, ?_⟩
        rwa [← vershikPartial_edge_eq_vershikStepAt B hmax hm_min hm i]
    · rintro (⟨hmax, hy_mem⟩ | ⟨m, hyE, hy_mem⟩)
      · rwa [B.vershikPartial_of_mem_maxPaths hmax]
      · have hnotmax : y ∉ B.maxPaths := fun hmax ↦ hyE.2 (hmax m)
        rw [vershikPartial_edge_eq_vershikStepAt B hnotmax hyE.1 hyE.2 i]
        exact hy_mem
  rw [hpre]
  exact (B.measurableSet_maxPaths.inter ((PathSpace.measurable_edge_eval i) trivial)).union
    (MeasurableSet.iUnion fun m ↦ (hE_meas m).inter ((hf_meas m) trivial))

/-- A global Borel Vershik map on `PathSpace B.diagram`: a measurable bijection extending
`B.vershikPartial` on `Y_B \ Y_max` and mapping `Y_max` bijectively onto `Y_min`. -/
@[expose] def IsVershikMap (φ : PathSpace B.diagram → PathSpace B.diagram) : Prop :=
  Function.Bijective φ ∧ Measurable φ ∧
    (∀ y ∉ B.maxPaths, φ y = B.vershikPartial y) ∧
    Set.BijOn φ B.maxPaths B.minPaths

theorem isVershikMap_def (φ : PathSpace B.diagram → PathSpace B.diagram) :
    B.IsVershikMap φ =
      (Function.Bijective φ ∧ Measurable φ ∧
        (∀ y ∉ B.maxPaths, φ y = B.vershikPartial y) ∧
        Set.BijOn φ B.maxPaths B.minPaths) := rfl

theorem isVershikMap_iff {φ : PathSpace B.diagram → PathSpace B.diagram} :
    B.IsVershikMap φ ↔
      Function.Bijective φ ∧ Measurable φ ∧
        (∀ y ∉ B.maxPaths, φ y = B.vershikPartial y) ∧
        Set.BijOn φ B.maxPaths B.minPaths := Iff.rfl

/-- A global Vershik map exists on `B` if and only if `Y_max` and `Y_min` have the same cardinality
(`Nonempty (B.maxPaths ≃ B.minPaths)`). -/
theorem exists_isVershikMap_iff :
    (∃ φ : PathSpace B.diagram → PathSpace B.diagram, B.IsVershikMap φ) ↔
      Nonempty (B.maxPaths ≃ B.minPaths) := by
  constructor
  · rintro ⟨φ, _, _, _, hbij⟩
    exact ⟨hbij.equiv⟩
  · rintro ⟨e⟩
    classical
    let _ : PolishSpace B.maxPaths := B.isClosed_maxPaths.polishSpace
    let _ : PolishSpace B.minPaths := B.isClosed_minPaths.polishSpace
    let em : B.maxPaths ≃ᵐ B.minPaths := PolishSpace.Equiv.measurableEquiv e
    let φ : PathSpace B.diagram → PathSpace B.diagram := fun y ↦
      if h : y ∈ B.maxPaths then (em ⟨y, h⟩).1 else B.vershikPartial y
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
      · dsimp only [φ] at hxy
        by_cases hx : x ∈ B.maxPaths <;> by_cases hy : y ∈ B.maxPaths
        · simp only [hx, hy, ↓reduceDIte] at hxy
          exact congrArg Subtype.val (em.injective (Subtype.ext hxy))
        · simp only [hx, hy, ↓reduceDIte] at hxy
          exact ((B.vershikPartial_not_mem_minPaths hy) (hxy ▸ (em ⟨x, hx⟩).2)).elim
        · simp only [hx, hy, ↓reduceDIte] at hxy
          exact ((B.vershikPartial_not_mem_minPaths hx) (hxy.symm ▸ (em ⟨y, hy⟩).2)).elim
        · simp only [hx, hy, ↓reduceDIte] at hxy
          exact B.bijOn_vershikPartial.injOn hx hy hxy
      · by_cases hz : z ∈ B.minPaths
        · refine ⟨(em.symm ⟨z, hz⟩).1, ?_⟩
          dsimp only [φ]
          rw [dite_eq_left_of_eq_true (eq_true (em.symm ⟨z, hz⟩).2)]
          exact congrArg Subtype.val (em.apply_symm_apply ⟨z, hz⟩)
        · obtain ⟨x, hx, hxz⟩ := B.bijOn_vershikPartial.surjOn hz
          refine ⟨x, ?_⟩
          dsimp only [φ]
          rw [dite_eq_right_of_eq_false (eq_false hx)]
          exact hxz
    · exact Measurable.dite
        (f := fun z : {y // y ∈ B.maxPaths} ↦ (em z).1)
        (g := fun z : {y // y ∉ B.maxPaths} ↦ B.vershikPartial z.1)
        (measurable_subtype_coe.comp em.measurable)
        (B.measurable_vershikPartial.comp measurable_subtype_coe)
        B.measurableSet_maxPaths
    · intro y hy
      dsimp only [φ]
      rw [dite_eq_right_of_eq_false (eq_false hy)]
    · refine ⟨fun y hy ↦ ?_, fun x hx y hy hxy ↦ ?_, fun z hz ↦ ?_⟩
      · dsimp only [φ]
        rw [dite_eq_left_of_eq_true (eq_true hy)]
        exact (em ⟨y, hy⟩).2
      · dsimp only [φ] at hxy
        rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy)] at hxy
        exact congrArg Subtype.val (em.injective (Subtype.ext hxy))
      · refine ⟨(em.symm ⟨z, hz⟩).1, (em.symm ⟨z, hz⟩).2, ?_⟩
        dsimp only [φ]
        rw [dite_eq_left_of_eq_true (eq_true (em.symm ⟨z, hz⟩).2)]
        exact congrArg Subtype.val (em.apply_symm_apply ⟨z, hz⟩)

/-! ### 4. Tower Heights and Cylinder Tail Invariance -/

/-- Recursive tower height `h(n, v)` at level `n` and vertex `v : B.Vertex n`:
`h(0, v) = 1` and `h(n + 1, w) = ∑ e ∈ B.incomingFinset n w, h(n, B.source n e)`. -/
@[expose] noncomputable def height : ∀ (n : ℕ), B.Vertex n → ℕ
  | 0, _ => 1
  | n + 1, w => ∑ e ∈ B.diagram.incomingFinset n w, height n (B.source n e)

theorem height_zero (v : B.Vertex 0) : B.height 0 v = 1 := rfl

theorem height_succ (n : ℕ) (w : B.Vertex (n + 1)) :
    B.height (n + 1) w = ∑ e ∈ B.diagram.incomingFinset n w, B.height n (B.source n e) := rfl

theorem height_pos : ∀ (n : ℕ) (v : B.Vertex n), 0 < B.height n v
  | 0, _ => Nat.zero_lt_one
  | n + 1, w => by
    obtain ⟨e, he⟩ := B.diagram.incomingFinset_nonempty n w
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨e, he, height_pos n (B.source n e)⟩

theorem height_succ_eq_sum_incidence (n : ℕ) [DecidableEq (B.Vertex n)] (w : B.Vertex (n + 1)) :
    B.height (n + 1) w =
      ∑ v ∈ (B.diagram.incomingFinset n w).image (B.source n),
        B.diagram.incidenceMatrix n w v * B.height n v := by
  rw [Finset.sum_image' (fun e ↦ B.height n (B.source n e)) (fun e he ↦ ?_), height_succ]
  rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
    B.diagram.incidenceMatrix_eq_card, Finset.sum_const, smul_eq_mul]
  congr 2
  ext e'
  simp [B.diagram.mem_edgeFinset, B.diagram.mem_incomingFinset, and_comm]

/-- A measure `μ` on `PathSpace B.diagram` is *tail invariant on cylinders* if any two prefix
cylinders of equal length ending at the same vertex have equal `μ`-measure. -/
@[expose] def IsCylinderTailInvariant (μ : Measure (PathSpace B.diagram)) : Prop :=
  ∀ (n : ℕ) (p q : B.diagram.PrefixPath (n + 1)),
    p.endVertex = q.endVertex →
      μ (B.diagram.prefixCylinder p) = μ (B.diagram.prefixCylinder q)

end OrderedGeneralizedBratteli

end Dynamics
