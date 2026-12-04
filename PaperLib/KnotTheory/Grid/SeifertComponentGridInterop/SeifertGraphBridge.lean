/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.GaussCode.Grid
public import PaperLib.KnotTheory.PDCode.SeifertGraph
public import TauCeti.KnotTheory.BraidWord.PDCode
public import TauCeti.KnotTheory.PDCode.Oriented.Reconnect

import PaperLib.KnotTheory.PDCode.DisjointUnion
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Ring
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.Combinatorics.PermutationTriple.Basic
import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.GroupTheory.SpecificGroups.Braid.Word
import TauCeti.KnotTheory.BraidWord.Components
import TauCeti.KnotTheory.BraidWord.SeifertCircle
import TauCeti.KnotTheory.GaussCode.PDCode.Components
import TauCeti.KnotTheory.Grid.TorusLink.Basic
import TauCeti.KnotTheory.PDCode.Components
import TauCeti.KnotTheory.PDCode.DisjointUnion.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Component
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Basic
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Seifert
import TauCeti.KnotTheory.PDCode.Trefoil

/-!
# Seifert Graph Connected Components, Connected-Sum Contraction, Euler Genus, and Knot Grids

This module bridges half-edge Seifert smoothing graphs, Seifert graph connected components,
the combinatorial Seifert surface Euler characteristic and genus identity
`2 g(Σ) = c - s + 2 - |L|`, disjoint union and connected-sum `+1` contraction laws for planar
diagram codes and closed braids, and base-column and rotation invariance of Seifert graphs and
genera for oriented knot grid diagrams. All results rely only on standard Lean axioms.

## Main declarations

* Smoothing graph & counts: `seifertSmoothingGraph`, `seifertSmoothingGraphComponentEquiv`,
  `seifertCircles_card_connectedComponents`.
* Disjoint union: `seifertGraphDisjointUnionEquiv`, `seifertGraph_sumEquiv_disjointUnion`,
  `posSeifertGraphDisjointUnionEquiv`, `negSeifertGraphDisjointUnionEquiv`,
  `seifertCircleBotDisjointUnionEquiv`, `seifertSmoothingGraphDisjointUnionEquiv`,
  `seifertCircleCount_disjointUnion_add`, `seifertComponentCount_disjointUnion_add`.
* Seifert Euler characteristic & genus: `seifertCircleCount_add_componentCount_le`,
  `seifertSurfaceEulerChar`, `seifertSurfaceGenus`, `seifertGenus_from_crossings_and_circles`,
  `seifertSurfaceGenus_disjointUnion`, `seifertSurfaceGenus_connectedSumPDCode`.
* Connected sum (`+1` contraction): `connectedSumPDCode`, `seifertCircleCount_connectedSumPDCode`,
  `componentCount_connectedSumPDCode`, `seifertComponentCount_connectedSumPDCode`,
  `connected_seifertGraph_connectedSumPDCode`, `seifertCircleCount_braidClosure_connectedSum`.
* Oriented knot grid diagrams & benchmarks: `gridOrientedPDCode`, `gridSeifertGraph`,
  `gridSeifertCircleCount`, `gridSeifertComponentCount`, `gridSeifertGenus`,
  `gridSeifertGenus_from_crossings_and_circles`, `gridSeifertGenus_rotate`, and witnesses on
  `unknot`, `positiveKink`, `rightHandedTrefoilPDCode`, connected sums, disjoint unions, and
  `torusLink 1 2`.
-/

public section

namespace KnotTheory.GridRecutPairingInterop

open Equiv Equiv.Perm TauCeti TauCeti.PDCode TauCeti.OrientedPDCode

/-! ### Half-Edge Seifert Smoothing Graph and Connected-Component Bijections -/

section SeifertSmoothingGraph

variable {n m : ℕ} (D : OrientedPDCode n) (E : OrientedPDCode m)

/-- The half-edge Seifert smoothing graph of an oriented PD-code `D`, whose vertices are the
`4 * n` crossing half-edges together with `D.toPDCode.crossinglessComponentCount` isolated
vertices for crossing-free circles, joining distinct vertices whenever they are linked by an arc
(`D.edgePair.val`) or a Seifert smoothing turn
(`D.smoothingTurn (D.smoothingChoice D.seifertState)`). -/
def seifertSmoothingGraph :
    SimpleGraph (Fin (4 * n) ⊕ Fin D.toPDCode.crossinglessComponentCount) :=
  SimpleGraph.fromRel fun u v ↦
    ∃ x y : Fin (4 * n), u = .inl x ∧ v = .inl y ∧
      (y = D.edgePair.val x ∨ y = D.smoothingTurn (D.smoothingChoice D.seifertState) x)

/-- Definitional unfolding of `seifertSmoothingGraph`. -/
theorem seifertSmoothingGraph_def :
    seifertSmoothingGraph D = SimpleGraph.fromRel fun u v ↦
      ∃ x y : Fin (4 * n), u = .inl x ∧ v = .inl y ∧
        (y = D.edgePair.val x ∨ y = D.smoothingTurn (D.smoothingChoice D.seifertState) x) := (rfl)

/-- Adjacency characterization for `seifertSmoothingGraph`. -/
@[simp, grind =]
theorem seifertSmoothingGraph_adj
    {u v : Fin (4 * n) ⊕ Fin D.toPDCode.crossinglessComponentCount} :
    (seifertSmoothingGraph D).Adj u v ↔
      u ≠ v ∧ ∃ x y : Fin (4 * n), u = .inl x ∧ v = .inl y ∧
        (y = D.edgePair.val x ∨ y = D.smoothingTurn (D.smoothingChoice D.seifertState) x) := by
  rw [seifertSmoothingGraph_def, SimpleGraph.fromRel_adj, and_congr_right_iff]
  intro _
  constructor
  · rintro (⟨x, y, rfl, rfl, hxy⟩ | ⟨y, x, rfl, rfl, hyx⟩)
    · exact ⟨x, y, rfl, rfl, hxy⟩
    · exact ⟨x, y, rfl, rfl, (D.toPDCode.circleStep_comm D.seifertState (x := y) (y := x)).mp hyx⟩
  · rintro ⟨x, y, rfl, rfl, hxy⟩; exact .inl ⟨x, y, rfl, rfl, hxy⟩

private theorem eqvGen_of_seifertSmoothingWalk
    {u v : Fin (4 * n) ⊕ Fin D.toPDCode.crossinglessComponentCount}
    (w : (seifertSmoothingGraph D).Walk u v) :
    ∀ {x y : Fin (4 * n)}, u = .inl x → v = .inl y →
      Relation.EqvGen (D.toPDCode.CircleStep D.seifertState) x y := by
  induction w with
  | nil => intro x y hx hy; cases hx.symm.trans hy; exact Relation.EqvGen.refl _
  | @cons a b c hab _ ih =>
    intro x y ha hc
    obtain ⟨_, x', z', hax', hbz', hxz'⟩ := (seifertSmoothingGraph_adj D).mp hab
    obtain rfl : x' = x := Sum.inl.inj (hax'.symm.trans ha)
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hxz') (ih hbz' hc)

private theorem seifertSmoothingGraph_reachable_inl_iff {x y : Fin (4 * n)} :
    (seifertSmoothingGraph D).Reachable (.inl x) (.inl y) ↔
      Relation.EqvGen (D.toPDCode.CircleStep D.seifertState) x y := by
  refine ⟨fun ⟨w⟩ ↦ eqvGen_of_seifertSmoothingWalk D w rfl rfl, fun h ↦ ?_⟩
  induction h with
  | rel a b hab =>
    by_cases hne : a = b
    · subst hne; rfl
    · exact ((seifertSmoothingGraph_adj D).mpr
        ⟨Sum.inl_injective.ne hne, a, b, rfl, rfl, hab⟩).reachable
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem seifertSmoothingGraph_reachable_inr_iff
    {i j : Fin D.toPDCode.crossinglessComponentCount} :
    (seifertSmoothingGraph D).Reachable (.inr i) (.inr j) ↔ i = j := by
  refine ⟨fun ⟨w⟩ ↦ ?_, fun h ↦ h ▸ .rfl⟩
  cases w with
  | nil => rfl
  | @cons _ _ _ hab _ =>
    obtain ⟨_, _, _, hcontra, _⟩ := (seifertSmoothingGraph_adj D).mp hab
    exact absurd hcontra Sum.inr_ne_inl

private def seifertSmoothingVertexToCircle :
    Fin (4 * n) ⊕ Fin D.toPDCode.crossinglessComponentCount → D.SeifertCircle
  | .inl x => .inl ⟦x⟧
  | .inr j => .inr j

/-- Canonical bijection between connected components of `seifertSmoothingGraph D` and
`D.SeifertCircle`, built via `SimpleGraph.connectedComponentEquivOfLabels`. -/
noncomputable def seifertSmoothingGraphComponentEquiv :
    (seifertSmoothingGraph D).ConnectedComponent ≃ D.SeifertCircle :=
  (seifertSmoothingGraph D).connectedComponentEquivOfLabels (seifertSmoothingVertexToCircle D)
    (show Function.Surjective (seifertSmoothingVertexToCircle D) by
      rintro (c | j)
      · induction c using Quotient.inductionOn with | _ x => exact ⟨.inl x, rfl⟩
      · exact ⟨.inr j, rfl⟩)
    (fun _ _ h ↦ by
      obtain ⟨_, x, y, rfl, rfl, hxy⟩ := (seifertSmoothingGraph_adj D).mp h
      exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel x y hxy)))
    (fun u v h ↦ by
      rcases u with x | i <;> rcases v with y | j
      · simp only [seifertSmoothingVertexToCircle, Sum.inl.injEq, Quotient.eq] at h
        exact (seifertSmoothingGraph_reachable_inl_iff D).mpr h
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · simp only [seifertSmoothingVertexToCircle, Sum.inr.injEq] at h
        exact (seifertSmoothingGraph_reachable_inr_iff D).mpr h)

/-- Evaluating `seifertSmoothingGraphComponentEquiv` on the component of a crossing half-edge. -/
@[simp] theorem seifertSmoothingGraphComponentEquiv_mk_inl (x : Fin (4 * n)) :
    seifertSmoothingGraphComponentEquiv D
      ((seifertSmoothingGraph D).connectedComponentMk (.inl x)) = .inl ⟦x⟧ := by
  rw [seifertSmoothingGraphComponentEquiv, SimpleGraph.connectedComponentEquivOfLabels_mk]; rfl

/-- Evaluating `seifertSmoothingGraphComponentEquiv` on the component of a crossingless circle. -/
@[simp] theorem seifertSmoothingGraphComponentEquiv_mk_inr
    (j : Fin D.toPDCode.crossinglessComponentCount) :
    seifertSmoothingGraphComponentEquiv D
      ((seifertSmoothingGraph D).connectedComponentMk (.inr j)) = .inr j := by
  rw [seifertSmoothingGraphComponentEquiv, SimpleGraph.connectedComponentEquivOfLabels_mk]; rfl

/-- Evaluating the inverse of `seifertSmoothingGraphComponentEquiv` on a crossing-bearing
Seifert circle. -/
@[simp] theorem seifertSmoothingGraphComponentEquiv_symm_inl (x : Fin (4 * n)) :
    (seifertSmoothingGraphComponentEquiv D).symm (.inl ⟦x⟧) =
      (seifertSmoothingGraph D).connectedComponentMk (.inl x) :=
  (seifertSmoothingGraphComponentEquiv D).symm_apply_eq.mpr
    (seifertSmoothingGraphComponentEquiv_mk_inl D x).symm

/-- Evaluating the inverse of `seifertSmoothingGraphComponentEquiv` on a crossingless
Seifert circle. -/
@[simp] theorem seifertSmoothingGraphComponentEquiv_symm_inr
    (j : Fin D.toPDCode.crossinglessComponentCount) :
    (seifertSmoothingGraphComponentEquiv D).symm (.inr j) =
      (seifertSmoothingGraph D).connectedComponentMk (.inr j) :=
  (seifertSmoothingGraphComponentEquiv D).symm_apply_eq.mpr
    (seifertSmoothingGraphComponentEquiv_mk_inr D j).symm

/-- The Seifert circle count of `D` equals both the number of connected components of
`seifertSmoothingGraph D` and the number of connected components of the edgeless graph on
`D.SeifertCircle`. -/
theorem seifertCircles_card_connectedComponents :
    D.seifertCircleCount = Nat.card (seifertSmoothingGraph D).ConnectedComponent ∧
      D.seifertCircleCount = Nat.card (⊥ : SimpleGraph D.SeifertCircle).ConnectedComponent := by
  rw [D.seifertCircleCount_eq_natCard]
  exact ⟨(Nat.card_congr (seifertSmoothingGraphComponentEquiv D)).symm,
    (Nat.card_congr (SimpleGraph.connectedComponentBotEquiv D.SeifertCircle)).symm⟩

/-- Fintype-cardinality version of `seifertCircles_card_connectedComponents`. -/
theorem seifertCircles_card_connectedComponents_eq_fintypeCard
    [Fintype (seifertSmoothingGraph D).ConnectedComponent]
    [Fintype (⊥ : SimpleGraph D.SeifertCircle).ConnectedComponent] :
    D.seifertCircleCount = Fintype.card (seifertSmoothingGraph D).ConnectedComponent ∧
      D.seifertCircleCount = Fintype.card (⊥ : SimpleGraph D.SeifertCircle).ConnectedComponent := by
  simpa only [Nat.card_eq_fintype_card] using seifertCircles_card_connectedComponents D

/-- Orbit-count formula for `D.seifertCircleCount`:
`D.seifertCircleCount = orbitCount D.seifertPermOutgoing +`
`D.toPDCode.crossinglessComponentCount`. -/
theorem seifertCircles_card_connectedComponents_eq_orbitCount :
    D.seifertCircleCount =
      orbitCount D.seifertPermOutgoing + D.toPDCode.crossinglessComponentCount := by
  rw [D.seifertCircleCount_eq_card, Fintype.card_sum, Fintype.card_fin,
    D.orbitCount_seifertPermOutgoing]

end SeifertSmoothingGraph

/-! ### Disjoint Union Equivalences and Additivity -/

section DisjointUnion

variable {n m : ℕ} (D : OrientedPDCode n) (E : OrientedPDCode m)

/-- Connected-component equivalence for the Seifert graph of a disjoint union:
`(D.disjointUnion E).seifertGraph.ConnectedComponent ≃
  D.seifertGraph.ConnectedComponent ⊕ E.seifertGraph.ConnectedComponent`. -/
noncomputable def seifertGraphDisjointUnionEquiv :
    (D.disjointUnion E).seifertGraph.ConnectedComponent ≃
      D.seifertGraph.ConnectedComponent ⊕ E.seifertGraph.ConnectedComponent :=
  (D.disjointUnionSeifertGraphIso E).connectedComponentEquiv.trans
    (SimpleGraph.connectedComponentSumEquiv D.seifertGraph E.seifertGraph)

/-- Evaluation of `seifertGraphDisjointUnionEquiv` on the left summand. -/
@[simp]
theorem seifertGraphDisjointUnionEquiv_inl (u : D.SeifertCircle) :
    seifertGraphDisjointUnionEquiv D E ((D.disjointUnion E).seifertGraph.connectedComponentMk
        ((D.disjointUnionSeifertGraphIso E).symm (.inl u))) =
      .inl (D.seifertGraph.connectedComponentMk u) := by simp [seifertGraphDisjointUnionEquiv]

/-- Evaluation of `seifertGraphDisjointUnionEquiv` on the right summand. -/
@[simp]
theorem seifertGraphDisjointUnionEquiv_inr (v : E.SeifertCircle) :
    seifertGraphDisjointUnionEquiv D E ((D.disjointUnion E).seifertGraph.connectedComponentMk
        ((D.disjointUnionSeifertGraphIso E).symm (.inr v))) =
      .inr (E.seifertGraph.connectedComponentMk v) := by simp [seifertGraphDisjointUnionEquiv]

/-- Disjoint-union connected-component equivalence theorem for Seifert graphs: there exists a
canonical bijection `(D.disjointUnion E).seifertGraph.ConnectedComponent ≃
D.seifertGraph.ConnectedComponent ⊕ E.seifertGraph.ConnectedComponent` preserving left and right
summands. -/
theorem seifertGraph_sumEquiv_disjointUnion :
    ∃ e : (D.disjointUnion E).seifertGraph.ConnectedComponent ≃
        D.seifertGraph.ConnectedComponent ⊕ E.seifertGraph.ConnectedComponent,
      (∀ u : D.SeifertCircle, e ((D.disjointUnion E).seifertGraph.connectedComponentMk
          ((D.disjointUnionSeifertGraphIso E).symm (.inl u))) =
        .inl (D.seifertGraph.connectedComponentMk u)) ∧
      (∀ v : E.SeifertCircle, e ((D.disjointUnion E).seifertGraph.connectedComponentMk
          ((D.disjointUnionSeifertGraphIso E).symm (.inr v))) =
        .inr (E.seifertGraph.connectedComponentMk v)) :=
  ⟨seifertGraphDisjointUnionEquiv D E,
    seifertGraphDisjointUnionEquiv_inl D E,
    seifertGraphDisjointUnionEquiv_inr D E⟩

/-- Connected-component equivalence for the positive Seifert subgraph of a disjoint union. -/
noncomputable def posSeifertGraphDisjointUnionEquiv :
    (D.disjointUnion E).posSeifertGraph.ConnectedComponent ≃
      D.posSeifertGraph.ConnectedComponent ⊕ E.posSeifertGraph.ConnectedComponent :=
  (D.disjointUnionPosSeifertGraphIso E).connectedComponentEquiv.trans
    (SimpleGraph.connectedComponentSumEquiv D.posSeifertGraph E.posSeifertGraph)

/-- Evaluation of `posSeifertGraphDisjointUnionEquiv` on the left summand. -/
@[simp] theorem posSeifertGraphDisjointUnionEquiv_inl (u : D.SeifertCircle) :
    posSeifertGraphDisjointUnionEquiv D E
      ((D.disjointUnion E).posSeifertGraph.connectedComponentMk
        ((D.disjointUnionPosSeifertGraphIso E).symm (.inl u))) =
      .inl (D.posSeifertGraph.connectedComponentMk u) := by
  simp [posSeifertGraphDisjointUnionEquiv]

/-- Evaluation of `posSeifertGraphDisjointUnionEquiv` on the right summand. -/
@[simp] theorem posSeifertGraphDisjointUnionEquiv_inr (v : E.SeifertCircle) :
    posSeifertGraphDisjointUnionEquiv D E
      ((D.disjointUnion E).posSeifertGraph.connectedComponentMk
        ((D.disjointUnionPosSeifertGraphIso E).symm (.inr v))) =
      .inr (E.posSeifertGraph.connectedComponentMk v) := by
  simp [posSeifertGraphDisjointUnionEquiv]

/-- Connected-component equivalence for the negative Seifert subgraph of a disjoint union. -/
noncomputable def negSeifertGraphDisjointUnionEquiv :
    (D.disjointUnion E).negSeifertGraph.ConnectedComponent ≃
      D.negSeifertGraph.ConnectedComponent ⊕ E.negSeifertGraph.ConnectedComponent :=
  (D.disjointUnionNegSeifertGraphIso E).connectedComponentEquiv.trans
    (SimpleGraph.connectedComponentSumEquiv D.negSeifertGraph E.negSeifertGraph)

/-- Evaluation of `negSeifertGraphDisjointUnionEquiv` on the left summand. -/
@[simp] theorem negSeifertGraphDisjointUnionEquiv_inl (u : D.SeifertCircle) :
    negSeifertGraphDisjointUnionEquiv D E
      ((D.disjointUnion E).negSeifertGraph.connectedComponentMk
        ((D.disjointUnionNegSeifertGraphIso E).symm (.inl u))) =
      .inl (D.negSeifertGraph.connectedComponentMk u) := by
  simp [negSeifertGraphDisjointUnionEquiv]

/-- Evaluation of `negSeifertGraphDisjointUnionEquiv` on the right summand. -/
@[simp] theorem negSeifertGraphDisjointUnionEquiv_inr (v : E.SeifertCircle) :
    negSeifertGraphDisjointUnionEquiv D E
      ((D.disjointUnion E).negSeifertGraph.connectedComponentMk
        ((D.disjointUnionNegSeifertGraphIso E).symm (.inr v))) =
      .inr (E.negSeifertGraph.connectedComponentMk v) := by
  simp [negSeifertGraphDisjointUnionEquiv]

/-- Connected-component equivalence for edgeless Seifert-circle graphs under disjoint union. -/
noncomputable def seifertCircleBotDisjointUnionEquiv :
    (⊥ : SimpleGraph (D.disjointUnion E).SeifertCircle).ConnectedComponent ≃
      (⊥ : SimpleGraph D.SeifertCircle).ConnectedComponent ⊕
        (⊥ : SimpleGraph E.SeifertCircle).ConnectedComponent :=
  (SimpleGraph.connectedComponentBotEquiv _).trans ((D.disjointUnionSeifertCircleEquiv E).trans
    ((SimpleGraph.connectedComponentBotEquiv D.SeifertCircle).symm.sumCongr
      (SimpleGraph.connectedComponentBotEquiv E.SeifertCircle).symm))

/-- Evaluation of `seifertCircleBotDisjointUnionEquiv` on the left summand. -/
@[simp] theorem seifertCircleBotDisjointUnionEquiv_inl (u : D.SeifertCircle) :
    seifertCircleBotDisjointUnionEquiv D E
      ((⊥ : SimpleGraph (D.disjointUnion E).SeifertCircle).connectedComponentMk
        ((D.disjointUnionSeifertCircleEquiv E).symm (.inl u))) =
      .inl ((⊥ : SimpleGraph D.SeifertCircle).connectedComponentMk u) := by
  simp only [seifertCircleBotDisjointUnionEquiv, Equiv.trans_apply,
    SimpleGraph.connectedComponentBotEquiv_mk, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
    Sum.map_inl]
  exact congrArg Sum.inl ((SimpleGraph.connectedComponentBotEquiv D.SeifertCircle).symm_apply_eq.mpr
    (SimpleGraph.connectedComponentBotEquiv_mk (V := D.SeifertCircle) u).symm)

/-- Evaluation of `seifertCircleBotDisjointUnionEquiv` on the right summand. -/
@[simp] theorem seifertCircleBotDisjointUnionEquiv_inr (v : E.SeifertCircle) :
    seifertCircleBotDisjointUnionEquiv D E
      ((⊥ : SimpleGraph (D.disjointUnion E).SeifertCircle).connectedComponentMk
        ((D.disjointUnionSeifertCircleEquiv E).symm (.inr v))) =
      .inr ((⊥ : SimpleGraph E.SeifertCircle).connectedComponentMk v) := by
  simp only [seifertCircleBotDisjointUnionEquiv, Equiv.trans_apply,
    SimpleGraph.connectedComponentBotEquiv_mk, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
    Sum.map_inr]
  exact congrArg Sum.inr ((SimpleGraph.connectedComponentBotEquiv E.SeifertCircle).symm_apply_eq.mpr
    (SimpleGraph.connectedComponentBotEquiv_mk (V := E.SeifertCircle) v).symm)

/-- Connected-component equivalence for `seifertSmoothingGraph` under disjoint union. -/
noncomputable def seifertSmoothingGraphDisjointUnionEquiv :
    (seifertSmoothingGraph (D.disjointUnion E)).ConnectedComponent ≃
      (seifertSmoothingGraph D).ConnectedComponent ⊕
        (seifertSmoothingGraph E).ConnectedComponent :=
  (seifertSmoothingGraphComponentEquiv (D.disjointUnion E)).trans
    ((D.disjointUnionSeifertCircleEquiv E).trans
      ((seifertSmoothingGraphComponentEquiv D).symm.sumCongr
        (seifertSmoothingGraphComponentEquiv E).symm))

/-- Evaluation of `seifertSmoothingGraphDisjointUnionEquiv` on a left-summand half-edge. -/
@[simp] theorem seifertSmoothingGraphDisjointUnionEquiv_inl (x : Fin (4 * n)) :
    seifertSmoothingGraphDisjointUnionEquiv D E
      ((seifertSmoothingGraph (D.disjointUnion E)).connectedComponentMk
        (.inl (disjointUnionHalfEdgeEquiv n m (.inl x)))) =
      .inl ((seifertSmoothingGraph D).connectedComponentMk (.inl x)) := by
  simp [seifertSmoothingGraphDisjointUnionEquiv]

/-- Evaluation of `seifertSmoothingGraphDisjointUnionEquiv` on a right-summand half-edge. -/
@[simp] theorem seifertSmoothingGraphDisjointUnionEquiv_inr (y : Fin (4 * m)) :
    seifertSmoothingGraphDisjointUnionEquiv D E
      ((seifertSmoothingGraph (D.disjointUnion E)).connectedComponentMk
        (.inl (disjointUnionHalfEdgeEquiv n m (.inr y)))) =
      .inr ((seifertSmoothingGraph E).connectedComponentMk (.inl y)) := by
  simp [seifertSmoothingGraphDisjointUnionEquiv]

/-- Additivity of Seifert circle count under disjoint union. -/
theorem seifertCircleCount_disjointUnion_add :
    (D.disjointUnion E).seifertCircleCount = D.seifertCircleCount + E.seifertCircleCount :=
  D.seifertCircleCount_disjointUnion E

/-- Additivity of Seifert graph connected-component count under disjoint union. -/
theorem seifertComponentCount_disjointUnion_add :
    (D.disjointUnion E).seifertComponentCount =
      D.seifertComponentCount + E.seifertComponentCount :=
  D.seifertComponentCount_disjointUnion E

end DisjointUnion

/-! ### Seifert Surface Euler Characteristic and Genus -/

section SeifertSurfaceGenus

private theorem seifertGraph_reachable_crossingTurn {n : ℕ} (D : OrientedPDCode n)
    (h : Fin (4 * n)) :
    D.seifertGraph.Reachable (.inl ⟦h⟧) (.inl ⟦D.crossingTurn h⟧) := by
  obtain ⟨⟨i, k⟩, hik⟩ := ((PDCode.crossingSlotEquiv n).trans D.halfEdge).surjective h
  have hh : h = D.crossing i k := by
    simpa [Equiv.trans_apply, PDCode.crossing_apply] using hik.symm
  have ht : D.crossingTurn (D.crossing i k) = D.crossing i (k + 2) := by
    rw [PDCode.crossing_apply, D.toPDCode.crossingTurn_crossing,
      PDCode.oppositeCrossingSlot_apply]
  rw [hh, ht]
  rcases (D.seifertCircle_crossing_pair_iff i k (.inl ⟦D.crossing i k⟧)
      (.inl ⟦D.crossing i (k + 2)⟧)).mp (.inl ⟨rfl, rfl⟩) with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · rw [h0, h2]; exact D.seifertGraph_reachable_crossing i
  · rw [h0, h2]; exact (D.seifertGraph_reachable_crossing i).symm

private noncomputable def outgoingFinEquiv {n : ℕ} (D : OrientedPDCode n) :
    {h : Fin (4 * n) // D.orientation h = true} ≃ Fin (2 * n) :=
  Fintype.equivFinOfCardEq D.card_outgoingHalfEdges

private noncomputable def seifertMonodromyTriple {n : ℕ} (D : OrientedPDCode n) :
    PermutationTriple (2 * n) :=
  PermutationTriple.ofTwo
    ((outgoingFinEquiv D).permCongr D.componentPermOutgoing)
    ((outgoingFinEquiv D).permCongr D.seifertSwitch)

private theorem seifertMonodromyTriple_eulerChar {n : ℕ} (D : OrientedPDCode n) :
    (seifertMonodromyTriple D).eulerChar =
      (Fintype.card (D.CrossingCircle D.seifertState) : ℤ) +
        D.toPDCode.crossingComponentCount - n := by
  have h0 : orbitCount (seifertMonodromyTriple D).σ0 = D.toPDCode.crossingComponentCount := by
    simp only [seifertMonodromyTriple, PermutationTriple.ofTwo_σ0, Equiv.orbitCount_permCongr,
      D.orbitCount_componentPermOutgoing]
  have h1 : orbitCount (seifertMonodromyTriple D).σ1 = n := by
    have h2 := D.isPerfectMatching_seifertSwitch.two_mul_orbitCount
    rw [Nat.card_eq_fintype_card, D.card_outgoingHalfEdges] at h2
    simp only [seifertMonodromyTriple, PermutationTriple.ofTwo_σ1, Equiv.orbitCount_permCongr]
    omega
  have hinf : orbitCount (seifertMonodromyTriple D).σinf =
      Fintype.card (D.CrossingCircle D.seifertState) := by
    rw [seifertMonodromyTriple, PermutationTriple.ofTwo_σinf, Perm.orbitCount_inv,
      ← Equiv.permCongr_mul, D.seifertSwitch_mul_componentPermOutgoing, Equiv.orbitCount_permCongr,
      D.orbitCount_seifertPermOutgoing]
  rw [PermutationTriple.eulerChar_def, h0, h1, hinf]; push_cast; ring

private noncomputable def seifertComponentEquivMonodromyOrbits {n : ℕ} (D : OrientedPDCode n) :
    D.seifertGraph.ConnectedComponent ≃
      MulAction.orbitRel.Quotient (seifertMonodromyTriple D).monodromyGroup (Fin (2 * n)) ⊕
        Fin D.toPDCode.crossinglessComponentCount := by
  let e := outgoingFinEquiv D
  let t := seifertMonodromyTriple D
  let Q := MulAction.orbitRel.Quotient t.monodromyGroup (Fin (2 * n))
  let toOut : Fin (4 * n) → {h : Fin (4 * n) // D.orientation h = true} := fun x ↦
    if hx : D.orientation x = true then ⟨x, hx⟩
    else ⟨D.edgePair.val x, by
      rw [D.orientation_edgePair]; exact congrArg (! ·) (Bool.eq_false_iff.mpr hx)⟩
  have htoOut_circle : ∀ x : Fin (4 * n),
      (⟦(toOut x).val⟧ : D.CrossingCircle D.seifertState) = ⟦x⟧ := fun x ↦ by
    dsimp [toOut]; split_ifs with hx
    · rfl
    · exact PDCode.CrossingCircle.mk_edgePair x
  have htoOut_of_true : ∀ (h : {h : Fin (4 * n) // D.orientation h = true}),
      toOut h.val = h := fun h ↦ by ext; simp [toOut, h.property]
  have hmem_seifert : e.permCongr D.seifertPermOutgoing ∈ t.monodromyGroup := by
    rw [← D.seifertSwitch_mul_componentPermOutgoing, Equiv.permCongr_mul]
    exact t.monodromyGroup.mul_mem t.σ1_mem_monodromyGroup t.σ0_mem_monodromyGroup
  let rawQ : Fin (4 * n) → Q := fun x ↦ ⟦e (toOut x)⟧
  have hrawQ_eq : ∀ x y : Fin (4 * n),
      (⟦x⟧ : D.CrossingCircle D.seifertState) = ⟦y⟧ → rawQ x = rawQ y := by
    intro x y hxy
    have hxy' : (⟦(toOut x).val⟧ : D.CrossingCircle D.seifertState) = ⟦(toOut y).val⟧ := by
      rw [htoOut_circle, htoOut_circle, hxy]
    obtain ⟨k, hk⟩ := (D.sameCycle_seifertPermOutgoing_iff (toOut x) (toOut y)).mpr hxy'
    refine Quotient.sound ⟨⟨(e.permCongr D.seifertPermOutgoing) ^ (-k),
      t.monodromyGroup.zpow_mem hmem_seifert (-k)⟩, ?_⟩
    change ((e.permCongrHom D.seifertPermOutgoing) ^ (-k)) (e (toOut y)) = e (toOut x)
    rw [← hk, ← map_zpow]
    change e ((D.seifertPermOutgoing ^ (-k)) (e.symm (e ((D.seifertPermOutgoing ^ k) (toOut x))))) =
      e (toOut x)
    rw [e.symm_apply_apply, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
  have hrawQ_out_turn : ∀ h : {h : Fin (4 * n) // D.orientation h = true},
      rawQ (D.crossingTurn h.1) = rawQ h.1 := fun h ↦ by
    have hsw : (⟦(D.seifertSwitch h).val⟧ : D.CrossingCircle D.seifertState) =
        ⟦D.crossingTurn h.1⟧ := by
      rw [D.seifertSwitch_apply_val]; exact PDCode.CrossingCircle.mk_smoothingTurn _
    rw [← hrawQ_eq _ _ hsw]
    change (⟦e (toOut (D.seifertSwitch h).val)⟧ : Q) = ⟦e (toOut h.val)⟧
    rw [htoOut_of_true, htoOut_of_true]
    refine Quotient.sound ⟨⟨t.σ1, t.σ1_mem_monodromyGroup⟩, ?_⟩
    change t.σ1 (e h) = e (D.seifertSwitch h)
    simp [t, seifertMonodromyTriple, e, Equiv.permCongr_apply]
  have hrawQ_crossingTurn : ∀ x : Fin (4 * n), rawQ (D.crossingTurn x) = rawQ x := fun x ↦ by
    by_cases hx : D.orientation x = true
    · exact hrawQ_out_turn ⟨x, hx⟩
    · have htx : D.orientation (D.crossingTurn x) = true := by
        rw [D.orientation_crossingTurn]; exact congrArg (! ·) (Bool.eq_false_iff.mpr hx)
      simpa [D.toPDCode.crossingTurn_apply_apply] using
        (hrawQ_out_turn ⟨D.crossingTurn x, htx⟩).symm
  let gCirc : D.CrossingCircle D.seifertState → Q :=
    Quotient.lift rawQ fun _ _ hr ↦ hrawQ_eq _ _ (Quotient.sound hr)
  let ψ : D.SeifertCircle → Q ⊕ Fin D.toPDCode.crossinglessComponentCount := Sum.map gCirc id
  have hψ_adj : ∀ {u v : D.SeifertCircle}, D.seifertGraph.Adj u v → ψ u = ψ v := by
    intro u v hadj
    obtain ⟨_, i, h⟩ := D.seifertGraph_adj.mp hadj
    have ht : D.crossingTurn (D.crossing i 0) = D.crossing i 2 := by
      rw [PDCode.crossing_apply, D.toPDCode.crossingTurn_crossing,
        PDCode.oppositeCrossingSlot_apply]; rfl
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg Sum.inl (ht ▸ (hrawQ_crossingTurn (D.crossing i 0)).symm)
    · exact congrArg Sum.inl (ht ▸ hrawQ_crossingTurn (D.crossing i 0))
  let rawComp : Fin (2 * n) → D.seifertGraph.ConnectedComponent := fun i ↦
    D.seifertGraph.connectedComponentMk (.inl ⟦(e.symm i).val⟧)
  have hrawComp_σ0 : ∀ i, rawComp (t.σ0 i) = rawComp i := fun i ↦ by
    have hval : (e.symm (t.σ0 i)).val = D.crossingTurn (D.edgePair.val (e.symm i).val) := by
      simp [e, t, seifertMonodromyTriple, Equiv.permCongr_apply, D.componentPermOutgoing_apply,
        PDCode.componentPerm_apply]
    refine SimpleGraph.ConnectedComponent.sound ?_
    rw [hval, ← PDCode.CrossingCircle.mk_edgePair (e.symm i).val]
    exact (seifertGraph_reachable_crossingTurn D _).symm
  have hrawComp_σ1 : ∀ i, rawComp (t.σ1 i) = rawComp i := fun i ↦ by
    have hval : (e.symm (t.σ1 i)).val =
        D.smoothingTurn (D.smoothingChoice D.seifertState) (D.crossingTurn (e.symm i).val) := by
      simp [e, t, seifertMonodromyTriple, Equiv.permCongr_apply, D.seifertSwitch_apply_val]
    refine SimpleGraph.ConnectedComponent.sound ?_
    rw [hval, PDCode.CrossingCircle.mk_smoothingTurn]
    exact (seifertGraph_reachable_crossingTurn D _).symm
  refine ⟨SimpleGraph.ConnectedComponent.lift ψ (fun _ _ p hp ↦ by
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hψ_adj h).trans (ih hp.of_cons)),
    Sum.elim
      (Quotient.lift rawComp fun i j ⟨g, hg⟩ ↦ by
        rw [← hg]; exact t.apply_eq_of_mem_monodromyGroup hrawComp_σ0 hrawComp_σ1 g.property j)
      (fun j ↦ D.seifertGraph.connectedComponentMk (.inr j)), ?_, ?_⟩
  · intro c; induction c using SimpleGraph.ConnectedComponent.ind with | _ v =>
    rcases v with c | j
    · induction c using Quotient.inductionOn with | _ x =>
      change D.seifertGraph.connectedComponentMk (.inl ⟦(e.symm (e (toOut x))).val⟧) =
        D.seifertGraph.connectedComponentMk (.inl ⟦x⟧)
      rw [e.symm_apply_apply, htoOut_circle]
    · rfl
  · rintro (q | j)
    · induction q using Quotient.inductionOn with | _ i =>
      change Sum.inl (rawQ (e.symm i).val) = Sum.inl ⟦i⟧; simp [rawQ, htoOut_of_true]
    · rfl

private theorem seifertComponentCount_eq_monodromyOrbits_add_crossingless {n : ℕ}
    (D : OrientedPDCode n) :
    D.seifertComponentCount =
      Nat.card (MulAction.orbitRel.Quotient (seifertMonodromyTriple D).monodromyGroup
        (Fin (2 * n))) + D.toPDCode.crossinglessComponentCount := by
  rw [D.seifertComponentCount_def,
    Nat.card_congr (seifertComponentEquivMonodromyOrbits D), Nat.card_sum, Nat.card_fin]

/-- Universal combinatorial inequality bounding Seifert circles plus link components in terms of
crossings and Seifert graph connected components:
`D.seifertCircleCount + D.toPDCode.componentCount ≤ n + 2 * D.seifertComponentCount`. -/
theorem seifertCircleCount_add_componentCount_le {n : ℕ} (D : OrientedPDCode n) :
    D.seifertCircleCount + D.toPDCode.componentCount ≤ n + 2 * D.seifertComponentCount := by
  have hle := (seifertMonodromyTriple D).eulerChar_le_two_mul_card_monodromyOrbits
  rw [seifertMonodromyTriple_eulerChar] at hle
  have hcomp := seifertComponentCount_eq_monodromyOrbits_add_crossingless D
  have hcirc : D.seifertCircleCount =
      Fintype.card (D.CrossingCircle D.seifertState) + D.toPDCode.crossinglessComponentCount := by
    rw [D.seifertCircleCount_eq_card, Fintype.card_sum, Fintype.card_fin]
  have hlink := D.toPDCode.componentCount_eq
  omega

/-- Parity of the Seifert-surface genus numerator. -/
theorem even_crossingCount_sub_seifertCircleCount_add_two_mul_component {n : ℕ}
    (D : OrientedPDCode n) :
    Even ((n : ℤ) - D.seifertCircleCount + 2 * D.seifertComponentCount -
      D.toPDCode.componentCount) := by
  obtain ⟨k, hk⟩ := D.even_seifertCircleCount_sub_crossingCount_add_componentCount
  rw [← D.seifertCircleCount_def] at hk; exact ⟨(D.seifertComponentCount : ℤ) - k, by omega⟩

/-- The Euler characteristic `χ(Σ) = s(D) - c(D)` of the canonical Seifert surface of `D`. -/
noncomputable def seifertSurfaceEulerChar {n : ℕ} (D : OrientedPDCode n) : ℤ :=
  (D.seifertCircleCount : ℤ) - n

/-- Definitional unfolding of `seifertSurfaceEulerChar`. -/
theorem seifertSurfaceEulerChar_def {n : ℕ} (D : OrientedPDCode n) :
    seifertSurfaceEulerChar D = (D.seifertCircleCount : ℤ) - n := (rfl)

/-- Relabeling invariance of `seifertSurfaceEulerChar`. -/
theorem seifertSurfaceEulerChar_relabel {n m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    seifertSurfaceEulerChar (D.relabel half cross) = seifertSurfaceEulerChar D := by
  have hnm : n = m := by simpa using Fintype.card_congr cross
  rw [seifertSurfaceEulerChar_def, seifertSurfaceEulerChar_def,
    D.seifertCircleCount_relabel half cross]; omega

/-- Additivity of `seifertSurfaceEulerChar` under disjoint union. -/
theorem seifertSurfaceEulerChar_disjointUnion {n m : ℕ} (D : OrientedPDCode n)
    (E : OrientedPDCode m) :
    seifertSurfaceEulerChar (D.disjointUnion E) =
      seifertSurfaceEulerChar D + seifertSurfaceEulerChar E := by
  rw [seifertSurfaceEulerChar_def, seifertSurfaceEulerChar_def, seifertSurfaceEulerChar_def,
    D.seifertCircleCount_disjointUnion E]; push_cast; omega

/-- The total genus `g(Σ)` of the canonical Seifert surface of `D`. -/
noncomputable def seifertSurfaceGenus {n : ℕ} (D : OrientedPDCode n) : ℕ :=
  (((n : ℤ) - D.seifertCircleCount + 2 * D.seifertComponentCount -
    D.toPDCode.componentCount) / 2).toNat

/-- Definitional unfolding of `seifertSurfaceGenus`. -/
theorem seifertSurfaceGenus_def {n : ℕ} (D : OrientedPDCode n) :
    seifertSurfaceGenus D =
      (((n : ℤ) - D.seifertCircleCount + 2 * D.seifertComponentCount -
        D.toPDCode.componentCount) / 2).toNat := (rfl)

/-- **Universal Seifert-surface genus identity**: `2 g(Σ) = c - s + 2 k - |L|`. -/
theorem seifertGenus_from_crossings_and_circles {n : ℕ} (D : OrientedPDCode n) :
    2 * (seifertSurfaceGenus D : ℤ) =
      (n : ℤ) - D.seifertCircleCount + 2 * D.seifertComponentCount -
        D.toPDCode.componentCount := by
  have hle := seifertCircleCount_add_componentCount_le D
  obtain ⟨k, hk⟩ := even_crossingCount_sub_seifertCircleCount_add_two_mul_component D
  rw [seifertSurfaceGenus_def, hk]; omega

/-- **Connected Seifert-surface genus identity**: `2 g(Σ) = c - s + 2 - |L|`. -/
theorem seifertGenus_from_crossings_and_circles_of_connected {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.seifertGraph.Connected) :
    2 * (seifertSurfaceGenus D : ℤ) =
      (n : ℤ) - D.seifertCircleCount + 2 - D.toPDCode.componentCount := by
  have h1 := D.seifertComponentCount_eq_one_iff.mpr hconn
  have hg := seifertGenus_from_crossings_and_circles D; rw [h1] at hg; omega

/-- **Connected knot Seifert-surface genus identity**: `2 g(Σ) = c - s + 1`. -/
theorem seifertGenus_from_crossings_and_circles_of_connected_knot {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.seifertGraph.Connected) (hknot : D.toPDCode.componentCount = 1) :
    2 * (seifertSurfaceGenus D : ℤ) = (n : ℤ) - D.seifertCircleCount + 1 := by
  have hg := seifertGenus_from_crossings_and_circles_of_connected D hconn; rw [hknot] at hg; omega

/-- Relabeling invariance of `seifertSurfaceGenus`. -/
theorem seifertSurfaceGenus_relabel {n m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    seifertSurfaceGenus (D.relabel half cross) = seifertSurfaceGenus D := by
  have hnm : n = m := by simpa using Fintype.card_congr cross
  have hg1 := seifertGenus_from_crossings_and_circles (D.relabel half cross)
  have hg2 := seifertGenus_from_crossings_and_circles D
  rw [D.seifertCircleCount_relabel half cross, D.seifertComponentCount_relabel half cross,
    D.relabel_toPDCode, PDCode.componentCount_relabel] at hg1; omega

/-- Additivity of `seifertSurfaceGenus` under disjoint union. -/
theorem seifertSurfaceGenus_disjointUnion {n m : ℕ} (D : OrientedPDCode n)
    (E : OrientedPDCode m) :
    seifertSurfaceGenus (D.disjointUnion E) =
      seifertSurfaceGenus D + seifertSurfaceGenus E := by
  have hg := seifertGenus_from_crossings_and_circles (D.disjointUnion E)
  have hgD := seifertGenus_from_crossings_and_circles D
  have hgE := seifertGenus_from_crossings_and_circles E
  rw [D.seifertCircleCount_disjointUnion E, D.seifertComponentCount_disjointUnion E,
    toPDCode_disjointUnion, PDCode.componentCount_disjointUnion] at hg; omega

end SeifertSurfaceGenus

/-! ### Planar Diagram and Braid Closure Connected Sum (`+1` Contraction Laws) -/

section ConnectedSum

private theorem castAdd_ne_natAdd_half {n₁ n₂ : ℕ} (p₁ : Fin (4 * n₁)) (p₂ : Fin (4 * n₂)) :
    disjointUnionHalfEdgeEquiv n₁ n₂ (.inl p₁) ≠
      disjointUnionHalfEdgeEquiv n₁ n₂ (.inr p₂) := fun h ↦
  Sum.inl_ne_inr ((disjointUnionHalfEdgeEquiv n₁ n₂).injective h)

private theorem prop_of_sameCycle_perm {α : Type*} {σ : Equiv.Perm α} {P : α → Prop}
    (hσ : ∀ x, P x → P (σ x)) (hσinv : ∀ x, P x → P (σ⁻¹ x))
    {x y : α} (h : σ.SameCycle x y) (hx : P x) : P y := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => simpa using hx
  | succ k ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact hσ _ ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]; exact hσinv _ ih

private theorem closure_apply_eq_of_generators {α β : Type*} {s₀ s₁ : Equiv.Perm α}
    {f : α → β} (h0 : ∀ x, f (s₀ x) = f x) (h1 : ∀ x, f (s₁ x) = f x)
    {g : Equiv.Perm α} (hg : g ∈ Subgroup.closure ({s₀, s₁} : Set (Equiv.Perm α))) :
    ∀ x, f (g x) = f x := by
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact h0
    · exact h1
  | one => intro x; rfl
  | mul a b _ _ iha ihb => intro x; exact (iha (b x)).trans (ihb x)
  | inv a _ iha => intro x; simpa using (iha (a⁻¹ x)).symm

private noncomputable def orbitQuotientPermCongr {α β : Type*} (e : α ≃ β)
    (s₀ s₁ : Equiv.Perm α) :
    MulAction.orbitRel.Quotient (Subgroup.closure ({s₀, s₁} : Set (Equiv.Perm α))) α ≃
      MulAction.orbitRel.Quotient
        (Subgroup.closure ({e.permCongr s₀, e.permCongr s₁} : Set (Equiv.Perm β))) β := by
  let G := Subgroup.closure ({s₀, s₁} : Set (Equiv.Perm α))
  let H := Subgroup.closure ({e.permCongr s₀, e.permCongr s₁} : Set (Equiv.Perm β))
  refine ⟨Quotient.lift (fun x ↦ ⟦e x⟧) fun x y ⟨g, hg⟩ ↦ by
      rw [← hg]
      exact closure_apply_eq_of_generators (f := fun a ↦ (⟦e a⟧ : MulAction.orbitRel.Quotient H β))
        (fun a ↦ Quotient.sound ⟨⟨e.permCongr s₀, Subgroup.subset_closure (.inl rfl)⟩,
          by simp [Equiv.permCongr_apply]⟩)
        (fun a ↦ Quotient.sound ⟨⟨e.permCongr s₁, Subgroup.subset_closure (.inr rfl)⟩,
          by simp [Equiv.permCongr_apply]⟩)
        g.property y,
    Quotient.lift (fun y ↦ ⟦e.symm y⟧) fun x y ⟨h, hh⟩ ↦ by
      rw [← hh]
      exact closure_apply_eq_of_generators
        (f := fun b ↦ (⟦e.symm b⟧ : MulAction.orbitRel.Quotient G α))
        (fun b ↦ Quotient.sound ⟨⟨s₀, Subgroup.subset_closure (.inl rfl)⟩,
          by simp [Equiv.permCongr_apply]⟩)
        (fun b ↦ Quotient.sound ⟨⟨s₁, Subgroup.subset_closure (.inr rfl)⟩,
          by simp [Equiv.permCongr_apply]⟩)
        h.property y,
    fun q ↦ by induction q using Quotient.inductionOn with | _ x => simp,
    fun q ↦ by induction q using Quotient.inductionOn with | _ y => simp⟩

private theorem natCard_orbitQuotient_sumCongr_mul_swap {α β : Type*} [Finite α] [Finite β]
    [DecidableEq α] [DecidableEq β] (c₁ s₁ : Equiv.Perm α) (c₂ s₂ : Equiv.Perm β)
    (a : α) (b : β) :
    Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({Perm.sumCongr c₁ c₂ * Equiv.swap (.inl a) (.inr b),
        Perm.sumCongr s₁ s₂} : Set (Equiv.Perm (α ⊕ β)))) (α ⊕ β)) + 1 =
      Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({c₁, s₁} : Set (Equiv.Perm α))) α) +
      Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({c₂, s₂} : Set (Equiv.Perm β))) β) := by
  classical
  let G₁ := Subgroup.closure ({c₁, s₁} : Set (Equiv.Perm α))
  let G₂ := Subgroup.closure ({c₂, s₂} : Set (Equiv.Perm β))
  let c' : Equiv.Perm (α ⊕ β) := Perm.sumCongr c₁ c₂ * Equiv.swap (Sum.inl a) (Sum.inr b)
  let s' : Equiv.Perm (α ⊕ β) := Perm.sumCongr s₁ s₂
  let G := Subgroup.closure ({c', s'} : Set (Equiv.Perm (α ⊕ β)))
  let Q₁ := MulAction.orbitRel.Quotient G₁ α
  let Q₂ := MulAction.orbitRel.Quotient G₂ β
  let Q := MulAction.orbitRel.Quotient G (α ⊕ β)
  let q₀ : Q₁ ⊕ Q₂ := Sum.inr ⟦b⟧
  have hswap : (Equiv.swap ((Perm.sumCongr c₁ c₂) (Sum.inl a))
      ((Perm.sumCongr c₁ c₂) (Sum.inr b)) * Perm.sumCongr c₁ c₂).SameCycle
      ((Perm.sumCongr c₁ c₂) (Sum.inl a)) ((Perm.sumCongr c₁ c₂) (Sum.inr b)) :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      ((Perm.sumCongr c₁ c₂).injective.mem_periodicPts _)
      (by
        have hnot := Perm.not_sameCycle_sumCongr_inl_inr c₁ c₂ a b
        rwa [sameCycle_apply_left, sameCycle_apply_right])
  have hc'_pres : ∀ {u v : α ⊕ β}, (Perm.sumCongr c₁ c₂).SameCycle u v → c'.SameCycle u v := by
    intro u v huv; change (Perm.sumCongr c₁ c₂ * Equiv.swap (Sum.inl a) (Sum.inr b)).SameCycle u v
    rw [Equiv.mul_swap_eq_swap_mul]; exact hswap.swap_mul_of_sameCycle huv
  have hc'_ab : c'.SameCycle (Sum.inl a) (Sum.inr b) := by
    have h1 : c'.SameCycle ((Perm.sumCongr c₁ c₂) (Sum.inl a))
        ((Perm.sumCongr c₁ c₂) (Sum.inr b)) := by
      simpa only [c', Equiv.mul_swap_eq_swap_mul] using hswap
    have ha : c' (Sum.inr b) = (Perm.sumCongr c₁ c₂) (Sum.inl a) := by simp [c']
    have hb : c' (Sum.inl a) = (Perm.sumCongr c₁ c₂) (Sum.inr b) := by simp [c']
    rw [← ha, ← hb, sameCycle_apply_left, sameCycle_apply_right] at h1; exact h1.symm
  have hQ_of_sameCycle : ∀ {u v : α ⊕ β}, c'.SameCycle u v → (⟦u⟧ : Q) = ⟦v⟧ := by
    rintro u v ⟨k, rfl⟩
    refine Quotient.sound ⟨⟨c' ^ (-k), Subgroup.zpow_mem G (Subgroup.subset_closure (by simp)) _⟩,
      ?_⟩
    change (c' ^ (-k)) ((c' ^ k) u) = u
    rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
  let φ_base : Q₁ ⊕ Q₂ → Q := Sum.elim
    (Quotient.lift (fun x ↦ ⟦.inl x⟧) fun x y ⟨g, hg⟩ ↦ by
      rw [← hg]; exact closure_apply_eq_of_generators (f := fun x ↦ (⟦.inl x⟧ : Q))
        (fun x ↦ (hQ_of_sameCycle (hc'_pres ⟨1, by simp⟩)).symm)
        (fun x ↦ Quotient.sound ⟨⟨s', Subgroup.subset_closure (.inr rfl)⟩, by simp [s']⟩)
        g.property y)
    (Quotient.lift (fun y ↦ ⟦.inr y⟧) fun x y ⟨g, hg⟩ ↦ by
      rw [← hg]; exact closure_apply_eq_of_generators (f := fun y ↦ (⟦.inr y⟧ : Q))
        (fun y ↦ (hQ_of_sameCycle (hc'_pres ⟨1, by simp⟩)).symm)
        (fun y ↦ Quotient.sound ⟨⟨s', Subgroup.subset_closure (.inr rfl)⟩, by simp [s']⟩)
        g.property y)
  let raw0 : α ⊕ β → Q₁ ⊕ Q₂
    | .inl x => .inl ⟦x⟧
    | .inr y => if (⟦y⟧ : Q₂) = ⟦b⟧ then .inl ⟦a⟧ else .inr ⟦y⟧
  have hraw0_ne : ∀ z : α ⊕ β, raw0 z ≠ q₀ := by
    rintro (x | y)
    · exact Sum.inl_ne_inr
    · simp only [raw0, q₀]; split_ifs with h
      · exact Sum.inl_ne_inr
      · exact fun heq ↦ h (Sum.inr.inj heq)
  have hq1_c : ∀ x, (⟦c₁ x⟧ : Q₁) = ⟦x⟧ := fun x ↦
    Quotient.sound ⟨⟨c₁, Subgroup.subset_closure (.inl rfl)⟩, rfl⟩
  have hq2_c : ∀ y, (⟦c₂ y⟧ : Q₂) = ⟦y⟧ := fun y ↦
    Quotient.sound ⟨⟨c₂, Subgroup.subset_closure (.inl rfl)⟩, rfl⟩
  have hraw0_c' : ∀ z, raw0 (c' z) = raw0 z := by
    rintro (x | y)
    · by_cases hx : x = a
      · subst hx; simp [c', raw0, hq2_c]
      · simp [c', Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (Sum.inl.inj h)) Sum.inl_ne_inr,
          raw0, hq1_c]
    · by_cases hy : y = b
      · subst hy; simp [c', raw0, hq1_c]
      · simp [c', Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h ↦ hy (Sum.inr.inj h)),
          raw0, hq2_c]
  have hraw0_s' : ∀ z, raw0 (s' z) = raw0 z := by
    rintro (x | y)
    · exact congrArg Sum.inl (Quotient.sound ⟨⟨s₁, Subgroup.subset_closure (.inr rfl)⟩, rfl⟩)
    · have hs2 : (⟦s₂ y⟧ : Q₂) = ⟦y⟧ :=
        Quotient.sound ⟨⟨s₂, Subgroup.subset_closure (.inr rfl)⟩, rfl⟩
      simp [s', raw0, hs2]
  let equiv : {q : Q₁ ⊕ Q₂ // q ≠ q₀} ≃ Q :=
    { toFun := fun q ↦ φ_base q.1
      invFun := Quotient.lift (fun z ↦ ⟨raw0 z, hraw0_ne z⟩) fun x y ⟨g, hg⟩ ↦ by
        rw [← hg]; exact Subtype.ext (closure_apply_eq_of_generators hraw0_c' hraw0_s' g.property y)
      left_inv := by
        rintro ⟨q₁ | q₂, hq⟩
        · induction q₁ using Quotient.inductionOn with | _ x => rfl
        · induction q₂ using Quotient.inductionOn with | _ y =>
          have hne : (⟦y⟧ : Q₂) ≠ ⟦b⟧ := fun h ↦ hq (congrArg Sum.inr h)
          exact Subtype.ext (by simp [φ_base, raw0, hne])
      right_inv := by
        intro q; induction q using Quotient.inductionOn with | _ z =>
        rcases z with x | y
        · rfl
        · dsimp [raw0]; split_ifs with hy
          · change (⟦.inl a⟧ : Q) = ⟦.inr y⟧
            exact (hQ_of_sameCycle hc'_ab).trans
              (by simpa [φ_base] using congrArg (φ_base ∘ Sum.inr) hy.symm)
          · rfl }
  rw [← Nat.card_congr equiv, ← Finite.card_option,
    Nat.card_congr (Equiv.optionSubtypeNe q₀), Nat.card_sum]

section ConnectedSumCore

variable {n₁ n₂ : ℕ} (D₁ : OrientedPDCode n₁) (D₂ : OrientedPDCode n₂)
  (p₁ : Fin (4 * n₁)) (p₂ : Fin (4 * n₂)) (hp : D₁.orientation p₁ = D₂.orientation p₂)

/-- Connected sum of two oriented PD-codes `D₁` and `D₂` along half-edges `p₁` and `p₂` of
equal orientation (`D₁.orientation p₁ = D₂.orientation p₂`), formed by reconnecting
`D₁.disjointUnion D₂` at `p₁` and the arc-partner of `p₂`. -/
def connectedSumPDCode : OrientedPDCode (n₁ + n₂) :=
  (D₁.disjointUnion D₂).reconnect
    (disjointUnionHalfEdgeEquiv n₁ n₂ (.inl p₁))
    (disjointUnionHalfEdgeEquiv n₁ n₂ (.inr (D₂.edgePair.val p₂)))
    (by simp [hp])

/-- Definitional unfolding of `connectedSumPDCode`. -/
theorem connectedSumPDCode_def :
    connectedSumPDCode D₁ D₂ p₁ p₂ hp =
      (D₁.disjointUnion D₂).reconnect
        (disjointUnionHalfEdgeEquiv n₁ n₂ (.inl p₁))
        (disjointUnionHalfEdgeEquiv n₁ n₂ (.inr (D₂.edgePair.val p₂)))
        (by simp [hp]) := (rfl)

/-- Underlying unoriented PD-code of a connected sum. -/
@[simp] theorem toPDCode_connectedSumPDCode :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).toPDCode =
      (D₁.disjointUnion D₂).toPDCode.reconnect
        (disjointUnionHalfEdgeEquiv n₁ n₂ (.inl p₁))
        (disjointUnionHalfEdgeEquiv n₁ n₂ (.inr (D₂.edgePair.val p₂))) := by
  rw [connectedSumPDCode_def, toPDCode_reconnect, toPDCode_disjointUnion]

/-- Crossing signs on left-summand crossings are preserved by `connectedSumPDCode`. -/
@[simp] theorem crossingSign_connectedSumPDCode_castAdd (i : Fin n₁) :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).crossingSign (Fin.castAdd n₂ i) = D₁.crossingSign i := by
  rw [connectedSumPDCode_def, crossingSign_reconnect, crossingSign_disjointUnion_castAdd]

/-- Crossing signs on right-summand crossings are preserved by `connectedSumPDCode`. -/
@[simp] theorem crossingSign_connectedSumPDCode_natAdd (i : Fin n₂) :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).crossingSign (Fin.natAdd n₁ i) = D₂.crossingSign i := by
  rw [connectedSumPDCode_def, crossingSign_reconnect, crossingSign_disjointUnion_natAdd]

/-- Writhe is additive under `connectedSumPDCode`. -/
@[simp] theorem writhe_connectedSumPDCode :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).writhe = D₁.writhe + D₂.writhe := by
  rw [connectedSumPDCode_def, writhe_reconnect, writhe_disjointUnion]

/-- The Seifert state of `connectedSumPDCode` agrees with that of `disjointUnion`. -/
@[simp] theorem seifertState_connectedSumPDCode :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).seifertState = (D₁.disjointUnion D₂).seifertState := by
  funext i
  rw [Bool.eq_iff_iff, seifertState_eq_true_iff, seifertState_eq_true_iff,
    connectedSumPDCode_def, crossingSign_reconnect]

/-- Crossingless component count is additive under `connectedSumPDCode`. -/
theorem crossinglessComponentCount_connectedSumPDCode :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).toPDCode.crossinglessComponentCount =
      D₁.toPDCode.crossinglessComponentCount + D₂.toPDCode.crossinglessComponentCount := by
  simp [connectedSumPDCode_def]

private theorem connectedSum_edgePair_disjointUnion (w : Fin (4 * n₁) ⊕ Fin (4 * n₂)) :
    (D₁.disjointUnion D₂).toPDCode.edgePair.val (disjointUnionHalfEdgeEquiv n₁ n₂ w) =
      disjointUnionHalfEdgeEquiv n₁ n₂ (Sum.map D₁.edgePair.val D₂.edgePair.val w) := by
  simp [toPDCode_disjointUnion, PDCode.disjointUnion_edgePair_val, Equiv.permCongr_apply]

private theorem connectedSum_statePerm_eq :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).toPDCode.statePerm
        (connectedSumPDCode D₁ D₂ p₁ p₂ hp).seifertState =
      (disjointUnionHalfEdgeEquiv n₁ n₂).permCongr
          (Perm.sumCongr (D₁.toPDCode.statePerm D₁.seifertState)
            (D₂.toPDCode.statePerm D₂.seifertState)) *
        Equiv.swap (disjointUnionHalfEdgeEquiv n₁ n₂ (.inl p₁))
          (disjointUnionHalfEdgeEquiv n₁ n₂ (.inr p₂)) *
        Equiv.swap (disjointUnionHalfEdgeEquiv n₁ n₂ (.inr (D₂.edgePair.val p₂)))
          (disjointUnionHalfEdgeEquiv n₁ n₂ (.inl (D₁.edgePair.val p₁))) := by
  rw [seifertState_connectedSumPDCode, statePerm_def, toPDCode_connectedSumPDCode,
    smoothingChoice_reconnect, smoothingTurn_reconnect, reconnect_edgePair,
    PerfectMatching.reconnect_val_eq_mul_swap_mul_swap, ← mul_assoc, ← mul_assoc, ← statePerm_def,
    toPDCode_disjointUnion, PDCode.statePerm_disjointUnion,
    KnotTheory.OrientedPDCode.seifertState_disjointUnion_comp_castAdd,
    KnotTheory.OrientedPDCode.seifertState_disjointUnion_comp_natAdd,
    ← toPDCode_disjointUnion, connectedSum_edgePair_disjointUnion,
    connectedSum_edgePair_disjointUnion]
  simp only [Sum.map_inr, Sum.map_inl, D₂.edgePair.apply_apply, mul_assoc]

private theorem connectedSum_componentPerm_eq :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).toPDCode.componentPerm =
      (disjointUnionHalfEdgeEquiv n₁ n₂).permCongr
          (Perm.sumCongr D₁.toPDCode.componentPerm D₂.toPDCode.componentPerm) *
        Equiv.swap (disjointUnionHalfEdgeEquiv n₁ n₂ (.inl p₁))
          (disjointUnionHalfEdgeEquiv n₁ n₂ (.inr p₂)) *
        Equiv.swap (disjointUnionHalfEdgeEquiv n₁ n₂ (.inr (D₂.edgePair.val p₂)))
          (disjointUnionHalfEdgeEquiv n₁ n₂ (.inl (D₁.edgePair.val p₁))) := by
  have hc : (connectedSumPDCode D₁ D₂ p₁ p₂ hp).toPDCode.crossingTurn =
      (D₁.disjointUnion D₂).toPDCode.crossingTurn := by
    rw [crossingTurn_def, crossingTurn_def, toPDCode_connectedSumPDCode, reconnect_halfEdge]
  rw [componentPerm_def, hc, toPDCode_connectedSumPDCode, reconnect_edgePair,
    PerfectMatching.reconnect_val_eq_mul_swap_mul_swap, ← mul_assoc, ← mul_assoc,
    ← componentPerm_def, toPDCode_disjointUnion, PDCode.componentPerm_disjointUnion,
    ← toPDCode_disjointUnion, connectedSum_edgePair_disjointUnion,
    connectedSum_edgePair_disjointUnion]
  simp only [Sum.map_inr, Sum.map_inl, D₂.edgePair.apply_apply, mul_assoc]

private theorem connectedSum_not_sameCycle_swaps (hp : D₁.orientation p₁ = D₂.orientation p₂)
    (σ₁ : Equiv.Perm (Fin (4 * n₁))) (σ₂ : Equiv.Perm (Fin (4 * n₂)))
    (hσ₂ : ∀ y, D₂.orientation (σ₂ y) = D₂.orientation y) :
    let e := disjointUnionHalfEdgeEquiv n₁ n₂
    let τ := e.permCongr (Perm.sumCongr σ₁ σ₂)
    ¬ τ.SameCycle (e (.inl p₁)) (e (.inr p₂)) ∧
    ¬ (τ * Equiv.swap (e (.inl p₁)) (e (.inr p₂))).SameCycle
        (e (.inr (D₂.edgePair.val p₂))) (e (.inl (D₁.edgePair.val p₁))) := by
  intro e τ
  refine ⟨by simp only [τ, sameCycle_permCongr]; exact Perm.not_sameCycle_sumCongr_inl_inr _ _ _ _,
    fun hcyc ↦ ?_⟩
  let P : Fin (4 * (n₁ + n₂)) → Prop := fun z ↦
    (D₁.disjointUnion D₂).orientation z = !D₁.orientation p₁ ∧ ∃ x₂, z = e (.inr x₂)
  have hfix : ∀ z, P z → Equiv.swap (e (.inl p₁)) (e (.inr p₂)) z = z := by
    rintro z ⟨hor, _⟩
    refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ ?_) (fun h ↦ ?_)
    · rw [h] at hor; simp only [e, orientation_disjointUnion_inl] at hor
      exact Bool.not_ne_self (D₁.orientation p₁) hor.symm
    · rw [h] at hor; simp only [e, orientation_disjointUnion_inr, ← hp] at hor
      exact Bool.not_ne_self (D₁.orientation p₁) hor.symm
  have hP_fwd : ∀ z, P z → P ((τ * Equiv.swap (e (.inl p₁)) (e (.inr p₂))) z) := fun z hz ↦ by
    rw [Perm.mul_apply, hfix z hz]; rcases hz with ⟨hor, x₂, rfl⟩
    exact ⟨by simpa [τ, e, Equiv.permCongr_apply, hσ₂ x₂] using hor,
      σ₂ x₂, by simp [τ, Equiv.permCongr_apply]⟩
  have hP_bwd : ∀ z, P z → P ((τ * Equiv.swap (e (.inl p₁)) (e (.inr p₂)))⁻¹ z) := fun z hz ↦ by
    rw [mul_inv_rev, Equiv.swap_inv, Perm.mul_apply]; rcases hz with ⟨hor, x₂, rfl⟩
    have hτinv : τ⁻¹ (e (.inr x₂)) = e (.inr (σ₂⁻¹ x₂)) :=
      τ.symm_apply_eq.mpr (by simp [τ, Equiv.permCongr_apply])
    have hPτ : P (τ⁻¹ (e (.inr x₂))) := by
      rw [hτinv]; refine ⟨?_, σ₂⁻¹ x₂, rfl⟩
      rw [orientation_disjointUnion_inr] at hor ⊢
      have hinv2 : D₂.orientation (σ₂⁻¹ x₂) = D₂.orientation x₂ := by
        simpa using (hσ₂ (σ₂⁻¹ x₂)).symm
      rw [hinv2, hor]
    rwa [hfix _ hPτ]
  obtain ⟨_, x₂, hx₂⟩ := prop_of_sameCycle_perm hP_fwd hP_bwd hcyc
    ⟨by simp [e, hp], D₂.edgePair.val p₂, rfl⟩
  exact castAdd_ne_natAdd_half (D₁.edgePair.val p₁) x₂ hx₂

private theorem orbitCount_mul_two_disjoint_orientation_swaps
    (hp : D₁.orientation p₁ = D₂.orientation p₂)
    (σ₁ : Equiv.Perm (Fin (4 * n₁))) (σ₂ : Equiv.Perm (Fin (4 * n₂)))
    (hσ₂ : ∀ y, D₂.orientation (σ₂ y) = D₂.orientation y) :
    orbitCount
        ((disjointUnionHalfEdgeEquiv n₁ n₂).permCongr (Perm.sumCongr σ₁ σ₂) *
          Equiv.swap (disjointUnionHalfEdgeEquiv n₁ n₂ (.inl p₁))
            (disjointUnionHalfEdgeEquiv n₁ n₂ (.inr p₂)) *
          Equiv.swap (disjointUnionHalfEdgeEquiv n₁ n₂ (.inr (D₂.edgePair.val p₂)))
            (disjointUnionHalfEdgeEquiv n₁ n₂ (.inl (D₁.edgePair.val p₁)))) + 2 =
      orbitCount σ₁ + orbitCount σ₂ := by
  obtain ⟨h1, h2⟩ := connectedSum_not_sameCycle_swaps D₁ D₂ p₁ p₂ hp σ₁ σ₂ hσ₂
  have hm1 := orbitCount_mul_swap_add_one_of_not_sameCycle h1
  have hm2 := orbitCount_mul_swap_add_one_of_not_sameCycle h2
  rw [Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr] at hm1; omega

/-- **`+1` contraction of Seifert circles under `connectedSumPDCode`**:
`(connectedSumPDCode D₁ D₂ p₁ p₂ hp).seifertCircleCount + 1 =
  D₁.seifertCircleCount + D₂.seifertCircleCount`. -/
theorem seifertCircleCount_connectedSumPDCode :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).seifertCircleCount + 1 =
      D₁.seifertCircleCount + D₂.seifertCircleCount := by
  have horb := orbitCount_mul_two_disjoint_orientation_swaps D₁ D₂ p₁ p₂ hp
    (D₁.toPDCode.statePerm D₁.seifertState) (D₂.toPDCode.statePerm D₂.seifertState)
    D₂.orientation_statePerm_seifertState
  rw [← connectedSum_statePerm_eq D₁ D₂ p₁ p₂ hp] at horb
  obtain ⟨k₀, hk₀⟩ := (connectedSumPDCode D₁ D₂ p₁ p₂ hp).toPDCode.even_orbitCount_statePerm
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).seifertState
  obtain ⟨k₁, hk₁⟩ := D₁.toPDCode.even_orbitCount_statePerm D₁.seifertState
  obtain ⟨k₂, hk₂⟩ := D₂.toPDCode.even_orbitCount_statePerm D₂.seifertState
  rw [hk₀, hk₁, hk₂] at horb
  rw [seifertCircleCount_def, seifertCircleCount_def, seifertCircleCount_def,
    PDCode.stateLoopCount_def, PDCode.stateLoopCount_def, PDCode.stateLoopCount_def,
    crossinglessComponentCount_connectedSumPDCode, hk₀, hk₁, hk₂]; omega

/-- **`+1` contraction of link components under `connectedSumPDCode`**:
`(connectedSumPDCode D₁ D₂ p₁ p₂ hp).toPDCode.componentCount + 1 =
  D₁.toPDCode.componentCount + D₂.toPDCode.componentCount`. -/
theorem componentCount_connectedSumPDCode :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).toPDCode.componentCount + 1 =
      D₁.toPDCode.componentCount + D₂.toPDCode.componentCount := by
  have horb := orbitCount_mul_two_disjoint_orientation_swaps D₁ D₂ p₁ p₂ hp
    D₁.toPDCode.componentPerm D₂.toPDCode.componentPerm D₂.orientation_componentPerm
  rw [← connectedSum_componentPerm_eq D₁ D₂ p₁ p₂ hp] at horb
  obtain ⟨k₀, hk₀⟩ := (connectedSumPDCode D₁ D₂ p₁ p₂ hp).toPDCode.even_orbitCount_componentPerm
  obtain ⟨k₁, hk₁⟩ := D₁.toPDCode.even_orbitCount_componentPerm
  obtain ⟨k₂, hk₂⟩ := D₂.toPDCode.even_orbitCount_componentPerm
  rw [hk₀, hk₁, hk₂] at horb
  rw [PDCode.componentCount_eq, PDCode.componentCount_eq, PDCode.componentCount_eq,
    PDCode.crossingComponentCount_def, PDCode.crossingComponentCount_def,
    PDCode.crossingComponentCount_def, crossinglessComponentCount_connectedSumPDCode,
    hk₀, hk₁, hk₂]; omega

private theorem connectedSum_smoothingTurn (u : Fin (4 * n₁) ⊕ Fin (4 * n₂)) :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).toPDCode.smoothingTurn
        ((connectedSumPDCode D₁ D₂ p₁ p₂ hp).toPDCode.smoothingChoice
          (connectedSumPDCode D₁ D₂ p₁ p₂ hp).seifertState)
        (disjointUnionHalfEdgeEquiv n₁ n₂ u) =
      disjointUnionHalfEdgeEquiv n₁ n₂
        (Sum.map (D₁.toPDCode.smoothingTurn (D₁.toPDCode.smoothingChoice D₁.seifertState))
          (D₂.toPDCode.smoothingTurn (D₂.toPDCode.smoothingChoice D₂.seifertState)) u) := by
  have hcL : (D₁.toPDCode.disjointUnion D₂.toPDCode).smoothingChoice
      (D₁.disjointUnion D₂).seifertState ∘ Fin.castAdd n₂ =
      D₁.toPDCode.smoothingChoice D₁.seifertState := by
    funext i
    have hsi := KnotTheory.OrientedPDCode.seifertState_disjointUnion_castAdd D₁ D₂ i
    cases hb : D₁.seifertState i
    · rw [Function.comp_apply, PDCode.smoothingChoice_of_false _ (hsi.trans hb),
        PDCode.smoothingChoice_of_false _ hb, PDCode.disjointUnion_overPair_castAdd]
    · rw [Function.comp_apply, PDCode.smoothingChoice_of_true _ (hsi.trans hb),
        PDCode.smoothingChoice_of_true _ hb, PDCode.disjointUnion_overPair_castAdd]
  have hcR : (D₁.toPDCode.disjointUnion D₂.toPDCode).smoothingChoice
      (D₁.disjointUnion D₂).seifertState ∘ Fin.natAdd n₁ =
      D₂.toPDCode.smoothingChoice D₂.seifertState := by
    funext i
    have hsi := KnotTheory.OrientedPDCode.seifertState_disjointUnion_natAdd D₁ D₂ i
    cases hb : D₂.seifertState i
    · rw [Function.comp_apply, PDCode.smoothingChoice_of_false _ (hsi.trans hb),
        PDCode.smoothingChoice_of_false _ hb, PDCode.disjointUnion_overPair_natAdd]
    · rw [Function.comp_apply, PDCode.smoothingChoice_of_true _ (hsi.trans hb),
        PDCode.smoothingChoice_of_true _ hb, PDCode.disjointUnion_overPair_natAdd]
  rw [toPDCode_connectedSumPDCode, PDCode.smoothingTurn_reconnect, PDCode.smoothingChoice_reconnect,
    seifertState_connectedSumPDCode, toPDCode_disjointUnion, PDCode.smoothingTurn_disjointUnion,
    hcL, hcR]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply]

/-- **`+1` contraction of Seifert graph connected components under `connectedSumPDCode`**:
`(connectedSumPDCode D₁ D₂ p₁ p₂ hp).seifertComponentCount + 1 =
  D₁.seifertComponentCount + D₂.seifertComponentCount`. -/
theorem seifertComponentCount_connectedSumPDCode :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).seifertComponentCount + 1 =
      D₁.seifertComponentCount + D₂.seifertComponentCount := by
  let D := connectedSumPDCode D₁ D₂ p₁ p₂ hp
  let e := disjointUnionHalfEdgeEquiv n₁ n₂
  have hor_inl : ∀ x₁, D.orientation (e (.inl x₁)) = D₁.orientation x₁ := fun _ ↦ by
    simp [D, connectedSumPDCode_def, e]
  have hor_inr : ∀ x₂, D.orientation (e (.inr x₂)) = D₂.orientation x₂ := fun _ ↦ by
    simp [D, connectedSumPDCode_def, e]
  let eOut₁ : {h : Fin (4 * n₁) // D₁.orientation h = true} ⊕
      {h : Fin (4 * n₂) // D₂.orientation h = true} ≃
      {w : Fin (4 * n₁) ⊕ Fin (4 * n₂) // Sum.elim D₁.orientation D₂.orientation w = true} :=
    ⟨Sum.elim (fun h ↦ ⟨.inl h.1, h.2⟩) (fun h ↦ ⟨.inr h.1, h.2⟩),
      fun ⟨w, hw⟩ ↦ match w, hw with | .inl x₁, hw => .inl ⟨x₁, hw⟩ | .inr x₂, hw => .inr ⟨x₂, hw⟩,
      by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl, by rintro ⟨_ | _, _⟩ <;> rfl⟩
  let eOut : {h : Fin (4 * n₁) // D₁.orientation h = true} ⊕
      {h : Fin (4 * n₂) // D₂.orientation h = true} ≃
      {h : Fin (4 * (n₁ + n₂)) // D.orientation h = true} :=
    eOut₁.trans (Equiv.subtypeEquiv e fun w ↦ by rcases w with x₁ | x₂ <;> simp [hor_inl, hor_inr])
  let a₁ : {h : Fin (4 * n₁) // D₁.orientation h = true} :=
    if h : D₁.orientation p₁ = true then ⟨p₁, h⟩
    else ⟨D₁.edgePair.val p₁, by
      rw [D₁.orientation_edgePair]; exact congrArg (! ·) (Bool.eq_false_iff.mpr h)⟩
  let a₂ : {h : Fin (4 * n₂) // D₂.orientation h = true} :=
    if h : D₁.orientation p₁ = true then ⟨p₂, hp ▸ h⟩
    else ⟨D₂.edgePair.val p₂, by
      rw [D₂.orientation_edgePair, ← hp]; exact congrArg (! ·) (Bool.eq_false_iff.mpr h)⟩
  have hsw :
      D.seifertSwitch = eOut.permCongr (Perm.sumCongr D₁.seifertSwitch D₂.seifertSwitch) := by
    have hct : D.toPDCode.crossingTurn =
        e.permCongr (Perm.sumCongr D₁.toPDCode.crossingTurn D₂.toPDCode.crossingTurn) := by
      rw [crossingTurn_def, toPDCode_connectedSumPDCode, reconnect_halfEdge, ← crossingTurn_def,
        toPDCode_disjointUnion, PDCode.crossingTurn_disjointUnion]
    apply Equiv.ext; intro h; obtain ⟨h₁ | h₂, rfl⟩ := eOut.surjective h <;> apply Subtype.ext <;>
      rw [D.seifertSwitch_apply_val, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    · change D.toPDCode.smoothingTurn (D.toPDCode.smoothingChoice D.seifertState)
          (D.toPDCode.crossingTurn (e (.inl h₁.1))) = e (.inl (D₁.seifertSwitch h₁).1)
      rw [hct, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl,
        connectedSum_smoothingTurn, Sum.map_inl, D₁.seifertSwitch_apply_val]
    · change D.toPDCode.smoothingTurn (D.toPDCode.smoothingChoice D.seifertState)
          (D.toPDCode.crossingTurn (e (.inr h₂.1))) = e (.inr (D₂.seifertSwitch h₂).1)
      rw [hct, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inr,
        connectedSum_smoothingTurn, Sum.map_inr, D₂.seifertSwitch_apply_val]
  have hcp : D.componentPermOutgoing =
      eOut.permCongr (Perm.sumCongr D₁.componentPermOutgoing D₂.componentPermOutgoing *
        Equiv.swap (Sum.inl a₁) (Sum.inr a₂)) := by
    have heOut_swap : ∀ u, Equiv.swap (e (.inl a₁.1)) (e (.inr a₂.1)) (eOut u).1 =
        (eOut (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) u)).1 := fun u ↦ by
      rcases eq_or_ne u (Sum.inl a₁) with rfl | h1
      · simp [eOut, eOut₁]
      · rcases eq_or_ne u (Sum.inr a₂) with rfl | h2
        · simp [eOut, eOut₁]
        · rw [Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ h1 (eOut.injective (Subtype.ext (by simpa [eOut, eOut₁] using h))))
            (fun h ↦ h2 (eOut.injective (Subtype.ext (by simpa [eOut, eOut₁] using h)))),
            Equiv.swap_apply_of_ne_of_ne h1 h2]
    have heOut_sum : ∀ w,
        (e.permCongr (Perm.sumCongr D₁.toPDCode.componentPerm D₂.toPDCode.componentPerm))
            (eOut w).1 =
          (eOut (Perm.sumCongr D₁.componentPermOutgoing D₂.componentPermOutgoing w)).1 := by
      rintro (h₁ | h₂) <;>
        simp [eOut, eOut₁, Equiv.permCongr_apply, D₁.componentPermOutgoing_apply,
          D₂.componentPermOutgoing_apply]
    apply Equiv.ext; intro h; obtain ⟨u, rfl⟩ := eOut.surjective h; apply Subtype.ext
    rw [D.componentPermOutgoing_apply]; dsimp only
    rw [connectedSum_componentPerm_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
    by_cases hp1 : D₁.orientation p₁ = true
    · have ha1 : a₁.1 = p₁ := by simp [a₁, hp1]
      have ha2 : a₂.1 = p₂ := by simp [a₂, hp1]
      have hne1 : (eOut u).1 ≠ e (.inr (D₂.edgePair.val p₂)) := fun h ↦ by
        have hor := (eOut u).2
        rw [h, hor_inr, D₂.orientation_edgePair, ← hp, hp1] at hor; cases hor
      have hne2 : (eOut u).1 ≠ e (.inl (D₁.edgePair.val p₁)) := fun h ↦ by
        have hor := (eOut u).2; rw [h, hor_inl, D₁.orientation_edgePair, hp1] at hor; cases hor
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ← ha1, ← ha2, heOut_swap, heOut_sum]
    · have hp1f : D₁.orientation p₁ = false := Bool.eq_false_iff.mpr hp1
      have ha1 : a₁.1 = D₁.edgePair.val p₁ := by simp [a₁, hp1]
      have ha2 : a₂.1 = D₂.edgePair.val p₂ := by simp [a₂, hp1]
      rw [Equiv.swap_comm (e (.inr (D₂.edgePair.val p₂))), ← ha1, ← ha2, heOut_swap]
      set v := Equiv.swap (Sum.inl a₁) (Sum.inr a₂) u
      have hne1 : (eOut v).1 ≠ e (.inl p₁) := fun h ↦ by
        have hor := (eOut v).2; rw [h, hor_inl, hp1f] at hor; cases hor
      have hne2 : (eOut v).1 ≠ e (.inr p₂) := fun h ↦ by
        have hor := (eOut v).2; rw [h, hor_inr, ← hp, hp1f] at hor; cases hor
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, heOut_sum]
  have hcard : ∀ {m : ℕ} (X : OrientedPDCode m),
      Nat.card (MulAction.orbitRel.Quotient (seifertMonodromyTriple X).monodromyGroup
        (Fin (2 * m))) =
        Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure ({X.componentPermOutgoing, X.seifertSwitch} :
            Set (Equiv.Perm {h : Fin (4 * m) // X.orientation h = true})))
          {h : Fin (4 * m) // X.orientation h = true}) := fun X ↦ by
    rw [← (seifertMonodromyTriple X).closure_pair_eq_monodromyGroup]
    exact (Nat.card_congr (orbitQuotientPermCongr (outgoingFinEquiv X)
      X.componentPermOutgoing X.seifertSwitch)).symm
  rw [seifertComponentCount_eq_monodromyOrbits_add_crossingless D,
    seifertComponentCount_eq_monodromyOrbits_add_crossingless D₁,
    seifertComponentCount_eq_monodromyOrbits_add_crossingless D₂,
    hcard D, hcard D₁, hcard D₂, crossinglessComponentCount_connectedSumPDCode, hcp, hsw,
    ← Nat.card_congr (orbitQuotientPermCongr eOut
      (Perm.sumCongr D₁.componentPermOutgoing D₂.componentPermOutgoing *
        Equiv.swap (Sum.inl a₁) (Sum.inr a₂))
      (Perm.sumCongr D₁.seifertSwitch D₂.seifertSwitch))]
  have hmerge := natCard_orbitQuotient_sumCongr_mul_swap
    D₁.componentPermOutgoing D₁.seifertSwitch D₂.componentPermOutgoing D₂.seifertSwitch a₁ a₂
  omega

/-- Connectedness of Seifert graphs is preserved by and splits over `connectedSumPDCode`. -/
theorem connected_seifertGraph_connectedSumPDCode :
    (connectedSumPDCode D₁ D₂ p₁ p₂ hp).seifertGraph.Connected ↔
      D₁.seifertGraph.Connected ∧ D₂.seifertGraph.Connected := by
  have h1 : 0 < D₁.seifertComponentCount := D₁.seifertComponentCount_pos_of_nonempty ⟨.inl ⟦p₁⟧⟩
  have h2 : 0 < D₂.seifertComponentCount := D₂.seifertComponentCount_pos_of_nonempty ⟨.inl ⟦p₂⟧⟩
  have hsum := seifertComponentCount_connectedSumPDCode D₁ D₂ p₁ p₂ hp
  simp only [← seifertComponentCount_eq_one_iff]; omega

/-- Contraction law for `seifertSurfaceEulerChar` under `connectedSumPDCode`. -/
theorem seifertSurfaceEulerChar_connectedSumPDCode :
    seifertSurfaceEulerChar (connectedSumPDCode D₁ D₂ p₁ p₂ hp) + 1 =
      seifertSurfaceEulerChar D₁ + seifertSurfaceEulerChar D₂ := by
  have hs := seifertCircleCount_connectedSumPDCode D₁ D₂ p₁ p₂ hp
  rw [seifertSurfaceEulerChar_def, seifertSurfaceEulerChar_def, seifertSurfaceEulerChar_def]; omega

/-- Additivity of `seifertSurfaceGenus` under `connectedSumPDCode`. -/
theorem seifertSurfaceGenus_connectedSumPDCode :
    seifertSurfaceGenus (connectedSumPDCode D₁ D₂ p₁ p₂ hp) =
      seifertSurfaceGenus D₁ + seifertSurfaceGenus D₂ := by
  have hg := seifertGenus_from_crossings_and_circles (connectedSumPDCode D₁ D₂ p₁ p₂ hp)
  have hg1 := seifertGenus_from_crossings_and_circles D₁
  have hg2 := seifertGenus_from_crossings_and_circles D₂
  have hs := seifertCircleCount_connectedSumPDCode D₁ D₂ p₁ p₂ hp
  have hk := seifertComponentCount_connectedSumPDCode D₁ D₂ p₁ p₂ hp
  have hl := componentCount_connectedSumPDCode D₁ D₂ p₁ p₂ hp; omega

end ConnectedSumCore

/-- Closed-braid Seifert circle count: `w.closure.seifertCircleCount = n` for any `w : BraidWord n`.
-/
theorem seifertCircleCount_braidClosure {n : ℕ} (w : BraidWord n) :
    w.closure.seifertCircleCount = n := by
  rw [seifertCircleCount_eq_card, w.card_seifertCircle_closure]

/-- Additivity of Seifert circle count under disjoint union of braid words
`(w₁.strandIncl.connectedSum w₂)`. -/
theorem seifertCircleCount_braidClosure_disjointUnion {n m : ℕ} (w₁ : BraidWord (n + 1))
    (w₂ : BraidWord (m + 1)) :
    (BraidWord.connectedSum w₁.strandIncl w₂).closure.seifertCircleCount =
      w₁.closure.seifertCircleCount + w₂.closure.seifertCircleCount := by
  rw [seifertCircleCount_braidClosure, seifertCircleCount_braidClosure,
    seifertCircleCount_braidClosure]; omega

/-- **`+1` contraction of Seifert circle count under connected sum of braid words**:
`(w₁.connectedSum w₂).closure.seifertCircleCount + 1 =
  w₁.closure.seifertCircleCount + w₂.closure.seifertCircleCount`. -/
theorem seifertCircleCount_braidClosure_connectedSum {n m : ℕ} (w₁ : BraidWord (n + 1))
    (w₂ : BraidWord (m + 1)) :
    (BraidWord.connectedSum w₁ w₂).closure.seifertCircleCount + 1 =
      w₁.closure.seifertCircleCount + w₂.closure.seifertCircleCount := by
  rw [seifertCircleCount_braidClosure, seifertCircleCount_braidClosure,
    seifertCircleCount_braidClosure]; omega

end ConnectedSum

/-! ### Oriented Knot Grid Diagrams Bridge and Concrete Benchmarks -/

section GridDiagramBridge

section GridCore

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)

/-- The oriented PD-code associated to a knot grid diagram `G` at base column `c₀`. -/
noncomputable def gridOrientedPDCode (c₀ : Fin n) : OrientedPDCode G.crossings.card :=
  (hG.gaussCode c₀).toOrientedPDCode

/-- Definitional unfolding of `gridOrientedPDCode`. -/
theorem gridOrientedPDCode_def (c₀ : Fin n) :
    gridOrientedPDCode hG c₀ = (hG.gaussCode c₀).toOrientedPDCode := (rfl)

/-- The Seifert graph of a knot grid diagram `G` at base column `c₀`. -/
noncomputable def gridSeifertGraph (c₀ : Fin n) :
    SimpleGraph (gridOrientedPDCode hG c₀).SeifertCircle :=
  (gridOrientedPDCode hG c₀).seifertGraph

/-- Definitional unfolding of `gridSeifertGraph`. -/
theorem gridSeifertGraph_def (c₀ : Fin n) :
    gridSeifertGraph hG c₀ = (gridOrientedPDCode hG c₀).seifertGraph := (rfl)

/-- The Seifert circle count of a knot grid diagram `G` at base column `c₀`. -/
noncomputable def gridSeifertCircleCount (c₀ : Fin n) : ℕ :=
  (gridOrientedPDCode hG c₀).seifertCircleCount

/-- Definitional unfolding of `gridSeifertCircleCount`. -/
theorem gridSeifertCircleCount_def (c₀ : Fin n) :
    gridSeifertCircleCount hG c₀ = (gridOrientedPDCode hG c₀).seifertCircleCount := (rfl)

/-- The Seifert graph connected-component count of a knot grid diagram `G` at base column `c₀`. -/
noncomputable def gridSeifertComponentCount (c₀ : Fin n) : ℕ :=
  (gridOrientedPDCode hG c₀).seifertComponentCount

/-- Definitional unfolding of `gridSeifertComponentCount`. -/
theorem gridSeifertComponentCount_def (c₀ : Fin n) :
    gridSeifertComponentCount hG c₀ = (gridOrientedPDCode hG c₀).seifertComponentCount := (rfl)

/-- The canonical Seifert-surface genus of a knot grid diagram `G` at base column `c₀`. -/
noncomputable def gridSeifertGenus (c₀ : Fin n) : ℕ :=
  seifertSurfaceGenus (gridOrientedPDCode hG c₀)

/-- Definitional unfolding of `gridSeifertGenus`. -/
theorem gridSeifertGenus_def (c₀ : Fin n) :
    gridSeifertGenus hG c₀ = seifertSurfaceGenus (gridOrientedPDCode hG c₀) := (rfl)

/-- Base-column invariance of `gridSeifertCircleCount`. -/
theorem gridSeifertCircleCount_eq (c₀ c₁ : Fin n) :
    gridSeifertCircleCount hG c₀ = gridSeifertCircleCount hG c₁ := by
  obtain ⟨_, _, h⟩ := hG.exists_toOrientedPDCode_gaussCode_eq_relabel c₀ c₁
  simp only [gridSeifertCircleCount_def, gridOrientedPDCode_def, h, seifertCircleCount_relabel]

/-- Base-column invariance of `gridSeifertComponentCount`. -/
theorem gridSeifertComponentCount_eq (c₀ c₁ : Fin n) :
    gridSeifertComponentCount hG c₀ = gridSeifertComponentCount hG c₁ := by
  obtain ⟨_, _, h⟩ := hG.exists_toOrientedPDCode_gaussCode_eq_relabel c₀ c₁
  simp only [gridSeifertComponentCount_def, gridOrientedPDCode_def, h,
    seifertComponentCount_relabel]

/-- Base-column invariance of `gridSeifertGenus`. -/
theorem gridSeifertGenus_eq (c₀ c₁ : Fin n) :
    gridSeifertGenus hG c₀ = gridSeifertGenus hG c₁ := by
  obtain ⟨_, _, h⟩ := hG.exists_toOrientedPDCode_gaussCode_eq_relabel c₀ c₁
  simp only [gridSeifertGenus_def, gridOrientedPDCode_def, h, seifertSurfaceGenus_relabel]

/-- Seifert-surface genus identity for any oriented knot grid diagram:
`2 g(Σ) = c(G) - s(G) + 2 k(G) - 1`. -/
theorem gridSeifertGenus_from_crossings_and_circles (c₀ : Fin n) :
    2 * (gridSeifertGenus hG c₀ : ℤ) =
      (G.crossings.card : ℤ) - gridSeifertCircleCount hG c₀ +
        2 * gridSeifertComponentCount hG c₀ - 1 := by
  have hg := seifertGenus_from_crossings_and_circles (gridOrientedPDCode hG c₀)
  rw [gridOrientedPDCode_def, BasedOrientedGaussCode.toOrientedPDCode_componentCount] at hg
  simpa [gridSeifertGenus_def, gridSeifertCircleCount_def, gridSeifertComponentCount_def,
    gridOrientedPDCode_def] using hg

/-- Half-turn rotation invariance of `gridSeifertCircleCount`. -/
theorem gridSeifertCircleCount_rotate (c₀ c₁ : Fin n) :
    gridSeifertCircleCount (G.isKnot_rotate.2 hG) c₀ = gridSeifertCircleCount hG c₁ := by
  rw [gridSeifertCircleCount_eq (G.isKnot_rotate.2 hG) c₀ (Fin.rev c₁)]
  exact congrArg (fun p : Σ m, BasedOrientedGaussCode m ↦ p.2.toOrientedPDCode.seifertCircleCount)
    (hG.sigma_mk_gaussCode_rotate c₁)

/-- Half-turn rotation invariance of `gridSeifertComponentCount`. -/
theorem gridSeifertComponentCount_rotate (c₀ c₁ : Fin n) :
    gridSeifertComponentCount (G.isKnot_rotate.2 hG) c₀ = gridSeifertComponentCount hG c₁ := by
  rw [gridSeifertComponentCount_eq (G.isKnot_rotate.2 hG) c₀ (Fin.rev c₁)]
  exact congrArg
    (fun p : Σ m, BasedOrientedGaussCode m ↦ p.2.toOrientedPDCode.seifertComponentCount)
    (hG.sigma_mk_gaussCode_rotate c₁)

/-- Half-turn rotation invariance of `gridSeifertGenus`. -/
theorem gridSeifertGenus_rotate (c₀ c₁ : Fin n) :
    gridSeifertGenus (G.isKnot_rotate.2 hG) c₀ = gridSeifertGenus hG c₁ := by
  rw [gridSeifertGenus_eq (G.isKnot_rotate.2 hG) c₀ (Fin.rev c₁)]
  exact congrArg (fun p : Σ m, BasedOrientedGaussCode m ↦ seifertSurfaceGenus p.2.toOrientedPDCode)
    (hG.sigma_mk_gaussCode_rotate c₁)

end GridCore

/-- Concrete benchmark: the Seifert surface genus of the crossingless unknot is `0`. -/
theorem seifertSurfaceGenus_unknot (o : Bool) : seifertSurfaceGenus (unknot o) = 0 := by
  have hg := seifertGenus_from_crossings_and_circles (unknot o)
  have hl : (unknot o).toPDCode.componentCount = 1 := by
    rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero,
      ← seifertCircleCount_eq_crossinglessComponentCount, seifertCircleCount_unknot]
  rw [seifertCircleCount_unknot, seifertComponentCount_unknot, hl] at hg; omega

/-- Concrete benchmark: the Seifert surface genus of `positiveKink` is `0`. -/
theorem seifertSurfaceGenus_positiveKink : seifertSurfaceGenus positiveKink = 0 := by
  have hg := seifertGenus_from_crossings_and_circles positiveKink
  have hl : positiveKink.toPDCode.componentCount = 1 := by
    rw [PDCode.componentCount_eq, toPDCode_positiveKink, PDCode.crossingComponentCount_kink,
      PDCode.kink_crossinglessComponentCount]
  rw [seifertCircleCount_positiveKink, seifertComponentCount_positiveKink, hl] at hg; omega

/-- Concrete benchmark: the Seifert surface genus of `rightHandedTrefoilPDCode` is `1`. -/
theorem seifertSurfaceGenus_rightHandedTrefoilPDCode :
    seifertSurfaceGenus rightHandedTrefoilPDCode = 1 := by
  have hg := seifertGenus_from_crossings_and_circles rightHandedTrefoilPDCode
  rw [seifertCircleCount_rightHandedTrefoilPDCode,
    seifertComponentCount_rightHandedTrefoilPDCode, rightHandedTrefoilPDCode_componentCount] at hg
  omega

/-- Concrete non-vacuity benchmark for `connectedSumPDCode` on two right-handed trefoils:
`s = 3`, `k = 1`, `|L| = 1`, and `g(Σ) = 2`. -/
theorem seifertCounts_connectedSum_rightHandedTrefoilPDCode :
    let T2 := connectedSumPDCode rightHandedTrefoilPDCode rightHandedTrefoilPDCode 0 0 rfl
    T2.seifertCircleCount = 3 ∧ T2.seifertComponentCount = 1 ∧
      T2.toPDCode.componentCount = 1 ∧ seifertSurfaceGenus T2 = 2 := by
  dsimp only
  have hs := seifertCircleCount_connectedSumPDCode _ _ 0 0 (rfl :
    rightHandedTrefoilPDCode.orientation 0 = rightHandedTrefoilPDCode.orientation 0)
  have hk := seifertComponentCount_connectedSumPDCode _ _ 0 0 (rfl :
    rightHandedTrefoilPDCode.orientation 0 = rightHandedTrefoilPDCode.orientation 0)
  have hl := componentCount_connectedSumPDCode _ _ 0 0 (rfl :
    rightHandedTrefoilPDCode.orientation 0 = rightHandedTrefoilPDCode.orientation 0)
  have hg := seifertSurfaceGenus_connectedSumPDCode _ _ 0 0 (rfl :
    rightHandedTrefoilPDCode.orientation 0 = rightHandedTrefoilPDCode.orientation 0)
  rw [seifertCircleCount_rightHandedTrefoilPDCode] at hs
  rw [seifertComponentCount_rightHandedTrefoilPDCode] at hk
  rw [rightHandedTrefoilPDCode_componentCount] at hl
  rw [seifertSurfaceGenus_rightHandedTrefoilPDCode] at hg
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Concrete non-vacuity benchmark for `disjointUnion` of `rightHandedTrefoilPDCode` and
`unknot true`: `s = 3`, `k = 2`, and `g(Σ) = 1`. -/
theorem seifertCounts_disjointUnion_rightHandedTrefoilPDCode_unknot :
    let D := rightHandedTrefoilPDCode.disjointUnion (unknot true)
    D.seifertCircleCount = 3 ∧ D.seifertComponentCount = 2 ∧ seifertSurfaceGenus D = 1 := by
  dsimp only
  exact ⟨by rw [seifertCircleCount_disjointUnion_add, seifertCircleCount_rightHandedTrefoilPDCode,
      seifertCircleCount_unknot],
    by rw [seifertComponentCount_disjointUnion_add, seifertComponentCount_rightHandedTrefoilPDCode,
      seifertComponentCount_unknot],
    by rw [seifertSurfaceGenus_disjointUnion, seifertSurfaceGenus_rightHandedTrefoilPDCode,
      seifertSurfaceGenus_unknot]⟩

/-- Concrete grid-diagram benchmark on `GridDiagram.torusLink 1 2`: its Seifert-surface genus
is invariant under base-column change and half-turn rotation. -/
theorem gridSeifertGenus_torusLink_one_two_rotate (c₀ c₁ : Fin (1 + 1 + (2 + 1))) :
    gridSeifertGenus ((GridDiagram.torusLink 1 2).isKnot_rotate.2
      GridDiagram.isKnot_torusLink_one_two) c₀ =
      gridSeifertGenus GridDiagram.isKnot_torusLink_one_two c₁ :=
  gridSeifertGenus_rotate GridDiagram.isKnot_torusLink_one_two c₀ c₁

end GridDiagramBridge

end KnotTheory.GridRecutPairingInterop
