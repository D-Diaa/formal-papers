/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Geometry.HyperplaneArrangement.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Combinatorics.Graph.Orientation.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Orientation.Walk
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

/-!
# Acyclic Orientations, Block-Cut Multiplicativity, and Stanley's Region–Zonotope Bridge

Interoperability bridge connecting dart orientations (`DoubledQuiver.Orientation`), multigraph
orientations (`Graph.ofSimpleGraph`), `SimpleGraph.AcyclicOrientation`, topological orderings,
deletion–contraction, block-cut multiplicativity, graphical hyperplane regions, and graphical
zonotope extreme points.
-/

public section

namespace Combinatorics.StallingsBlockCutInterop

open Set Finset Function TauCeti
open scoped LinearAlgebra.Projectivization
open PaperLib.Projectivization (hyperplane hyperplane_mk)

/-! ### Section 1: Acyclicity, SimpleGraph Bridge, and Topological Orderings -/

section DartAcyclicBridge

variable {V : Type*} {H : SimpleGraph V}

/-- An orientation `o` of `Graph.ofSimpleGraph H` is acyclic if closed walks have length `0`. -/
@[expose] def OrientationIsAcyclic (o : (Graph.ofSimpleGraph H).Orientation) : Prop :=
  ∀ (x : (Graph.ofSimpleGraph H).vertexSet) (p : ArrowWalk o.Hom x x), p.length = 0

/-- Definitional unfolding of `OrientationIsAcyclic`. -/
theorem orientationIsAcyclic_def (o : (Graph.ofSimpleGraph H).Orientation) :
    OrientationIsAcyclic o ↔
      ∀ (x : (Graph.ofSimpleGraph H).vertexSet) (p : ArrowWalk o.Hom x x), p.length = 0 := Iff.rfl

/-- An orientation `o` is acyclic iff every closed oriented walk is `ArrowWalk.nil`. -/
theorem orientationIsAcyclic_iff_forall_eq_nil (o : (Graph.ofSimpleGraph H).Orientation) :
    OrientationIsAcyclic o ↔
      ∀ (x : (Graph.ofSimpleGraph H).vertexSet) (p : ArrowWalk o.Hom x x), p = ArrowWalk.nil x := by
  let _ : Quiver (Graph.ofSimpleGraph H).vertexSet := ⟨o.Hom⟩
  refine ⟨fun h x p ↦ ?_, fun h x p ↦ by rw [h x p]; rfl⟩
  cases p with | nil => rfl | cons q e => exact absurd (h x (q.cons e)) (by simp)

/-- A dart orientation `o` is acyclic when `Graph.Orientation.ofDartOrientation o` is acyclic. -/
@[expose] def DartOrientationIsAcyclic (o : DoubledQuiver.Orientation H) : Prop :=
  OrientationIsAcyclic (Graph.Orientation.ofDartOrientation o)

/-- Definitional unfolding of `DartOrientationIsAcyclic`. -/
theorem dartOrientationIsAcyclic_def (o : DoubledQuiver.Orientation H) :
    DartOrientationIsAcyclic o ↔ OrientationIsAcyclic (Graph.Orientation.ofDartOrientation o) :=
  Iff.rfl

/-- Characterization of `DartOrientationIsAcyclic` on `o.toDartOrientation`. -/
@[simp, grind =] theorem dartOrientationIsAcyclic_toDartOrientation
    (o : (Graph.ofSimpleGraph H).Orientation) :
    DartOrientationIsAcyclic o.toDartOrientation ↔ OrientationIsAcyclic o := by
  rw [dartOrientationIsAcyclic_def, Graph.Orientation.ofDartOrientation_toDartOrientation]

/-- Characterization of `OrientationIsAcyclic (Graph.Orientation.ofDartOrientation o)`. -/
@[simp] theorem ofDartOrientation_isAcyclic_iff (o : DoubledQuiver.Orientation H) :
    OrientationIsAcyclic (Graph.Orientation.ofDartOrientation o) ↔ DartOrientationIsAcyclic o :=
  Iff.rfl

/-- A dart orientation is acyclic iff its oriented quiver (`TauCeti.Quiver.IsAcyclic`) is. -/
theorem dartOrientationIsAcyclic_iff_quiverIsAcyclic (o : DoubledQuiver.Orientation H) :
    DartOrientationIsAcyclic o ↔ TauCeti.Quiver.IsAcyclic (DoubledQuiver.OrientedQuiver H o) := by
  let oG := Graph.Orientation.ofDartOrientation o
  have hto : oG.toDartOrientation = o := Graph.Orientation.toDartOrientation_ofDartOrientation o
  change OrientationIsAcyclic oG ↔ TauCeti.Quiver.IsAcyclic (DoubledQuiver.OrientedQuiver H o)
  conv_rhs => rw [← hto]
  rw [orientationIsAcyclic_def, TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero]
  exact ⟨fun ho {a} p ↦ by rw [← oG.length_fromOrientedWalk p]; exact ho _ _,
    fun hq x p ↦ by rw [← oG.length_toOrientedWalk p]; exact hq _⟩

/-- A dart orientation is acyclic iff closed paths in `DoubledQuiver.OrientedQuiver H o` vanish. -/
theorem dartOrientationIsAcyclic_iff_forall_path_length_eq_zero
    (o : DoubledQuiver.Orientation H) :
    DartOrientationIsAcyclic o ↔
      ∀ (x : DoubledQuiver.OrientedQuiver H o) (p : Quiver.Path x x), p.length = 0 := by
  rw [dartOrientationIsAcyclic_iff_quiverIsAcyclic,
    TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero]

/-- A dart orientation is acyclic iff `DoubledQuiver.OrientedQuiver H o` has no positive cycle. -/
theorem dartOrientationIsAcyclic_iff_not_exists_pos_closed_path (o : DoubledQuiver.Orientation H) :
    DartOrientationIsAcyclic o ↔
      ¬ ∃ (x : DoubledQuiver.OrientedQuiver H o) (p : Quiver.Path x x), 0 < p.length := by
  rw [dartOrientationIsAcyclic_iff_forall_path_length_eq_zero]; push Not
  exact ⟨fun h x p ↦ by simp [h x p], fun h x p ↦ Nat.le_zero.mp (h x p)⟩

private theorem orientation_adj_iff_mem_dart (D : {D : Digraph V // D.IsOrientationOf H})
    {o : (Graph.ofSimpleGraph H).Orientation}
    (hEq : Digraph.orientationEquivGraphOrientation H D = o) (u v : V) :
    D.1.Adj u v ↔ ∃ h : H.Adj u v, (⟨(u, v), h⟩ : H.Dart) ∈ o.toDartOrientation := by
  have hDO := Digraph.adj_iff_orientationEquivGraphOrientation_tail_head D u v; rw [hEq] at hDO
  rw [hDO]; exact exists_congr fun huv ↦
    ⟨fun hth ↦ (o.mem_toDartOrientation_iff ⟨(u, v), huv⟩).mpr hth.1,
     fun hd ↦ ⟨(o.mem_toDartOrientation_iff ⟨(u, v), huv⟩).mp hd,
       o.head_eq_of_mem_toDartOrientation hd⟩⟩

private def arrowWalkToDigraphWalk {D : Digraph V} {o : (Graph.ofSimpleGraph H).Orientation}
    (hDO : ∀ u v, D.Adj u v ↔ ∃ h : H.Adj u v, (⟨(u, v), h⟩ : H.Dart) ∈ o.toDartOrientation)
    {x y : (Graph.ofSimpleGraph H).vertexSet} (p : ArrowWalk o.Hom x y) :
    ArrowWalk D.AdjHom x.1 y.1 :=
  let _ : Quiver V := ⟨D.AdjHom⟩
  @Quiver.Path.rec _ ⟨o.Hom⟩ x (fun z _ ↦ ArrowWalk D.AdjHom x.1 z.1) (ArrowWalk.nil x.1)
    (fun {w z} _ a ih ↦ ih.cons (⟨(hDO w.1 z.1).mpr ⟨a.adj, a.dart_mem_toDartOrientation⟩⟩)) y p

private def digraphWalkToArrowWalk {D : Digraph V} {o : (Graph.ofSimpleGraph H).Orientation}
    (hDO : ∀ u v, D.Adj u v ↔ ∃ h : H.Adj u v, (⟨(u, v), h⟩ : H.Dart) ∈ o.toDartOrientation)
    {u v : V} (p : ArrowWalk D.AdjHom u v) : ArrowWalk o.Hom ⟨u, trivial⟩ ⟨v, trivial⟩ :=
  let _ : Quiver (Graph.ofSimpleGraph H).vertexSet := ⟨o.Hom⟩
  @Quiver.Path.rec V ⟨D.AdjHom⟩ u (fun z _ ↦ ArrowWalk o.Hom ⟨u, trivial⟩ ⟨z, trivial⟩)
    (ArrowWalk.nil (Q := o.Hom) (⟨u, trivial⟩ : (Graph.ofSimpleGraph H).vertexSet))
    (fun {w z} _ a ih ↦ let hwz := (hDO w z).mp a.down
      ih.cons ⟨⟨s(w, z), H.mem_edgeSet.mpr hwz.1⟩,
        Subtype.ext ((o.mem_toDartOrientation_iff ⟨(w, z), hwz.1⟩).mp hwz.2),
        Subtype.ext (o.head_eq_of_mem_toDartOrientation hwz.2)⟩) v p

private theorem digraph_isAcyclic_iff_orientationIsAcyclic
    (D : {D : Digraph V // D.IsOrientationOf H}) :
    D.1.IsAcyclic ↔ OrientationIsAcyclic (Digraph.orientationEquivGraphOrientation H D) := by
  let o := Digraph.orientationEquivGraphOrientation H D
  have hDO := orientation_adj_iff_mem_dart D rfl
  have hlen1 : ∀ {x y : (Graph.ofSimpleGraph H).vertexSet} (p : ArrowWalk o.Hom x y),
      (arrowWalkToDigraphWalk hDO p).length = p.length := fun p ↦ by
    let _ : Quiver (Graph.ofSimpleGraph H).vertexSet := ⟨o.Hom⟩
    induction p with | nil => rfl | @cons _ _ _ _ ih => exact congrArg (· + 1) ih
  have hlen2 : ∀ {u v : V} (p : ArrowWalk D.1.AdjHom u v),
      (digraphWalkToArrowWalk hDO p).length = p.length := fun {u v} p ↦ by
    let _ : Quiver V := ⟨D.1.AdjHom⟩
    induction p with
    | nil =>
      exact (@Quiver.Path.length_nil _ ⟨o.Hom⟩ _).trans
        (@Quiver.Path.length_nil V ⟨D.1.AdjHom⟩ u).symm
    | @cons _ _ _ _ ih => exact congrArg (· + 1) ih
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero, orientationIsAcyclic_def]
  exact ⟨fun hD x p ↦ by rw [← hlen1 p]; exact hD x.1 _,
    fun ho u p ↦ by rw [← hlen2 p]; exact ho ⟨u, trivial⟩ _⟩

variable (H) in
/-- Equivalence between acyclic `Graph.ofSimpleGraph H` orientations and `H.AcyclicOrientation`. -/
noncomputable def acyclicOrientationEquivSimple :
    {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} ≃ H.AcyclicOrientation :=
  let eqvSub : {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} ≃
      {D : Digraph V // D.IsOrientationOf H ∧ D.IsAcyclic} :=
    { toFun := fun o ↦ let D := (Digraph.orientationEquivGraphOrientation H).symm o.1
        ⟨D.1, D.2, (digraph_isAcyclic_iff_orientationIsAcyclic D).mpr
          (by rw [(Digraph.orientationEquivGraphOrientation H).apply_symm_apply o.1]; exact o.2)⟩
      invFun := fun D ↦ ⟨Digraph.orientationEquivGraphOrientation H ⟨D.1, D.2.1⟩,
        (digraph_isAcyclic_iff_orientationIsAcyclic ⟨D.1, D.2.1⟩).mp D.2.2⟩
      left_inv := fun o ↦
        Subtype.ext ((Digraph.orientationEquivGraphOrientation H).apply_symm_apply o.1)
      right_inv := fun D ↦ Subtype.ext <| by
        dsimp only; exact congrArg Subtype.val
          ((Digraph.orientationEquivGraphOrientation H).symm_apply_apply ⟨D.1, D.2.1⟩) }
  eqvSub.trans (SimpleGraph.AcyclicOrientation.equivSubtype H).symm

/-- Adjacency characterization of `acyclicOrientationEquivSimple` via dart membership. -/
@[simp, grind =] theorem acyclicOrientationEquivSimple_toDigraph_adj
    (o : {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o}) (u v : V) :
    (acyclicOrientationEquivSimple H o).toDigraph.Adj u v ↔
      ∃ h : H.Adj u v, (⟨(u, v), h⟩ : H.Dart) ∈ o.1.toDartOrientation := by
  let D := (Digraph.orientationEquivGraphOrientation H).symm o.1; change D.1.Adj u v ↔ _
  exact orientation_adj_iff_mem_dart D
    ((Digraph.orientationEquivGraphOrientation H).apply_symm_apply o.1) u v

variable (H) in
/-- Equivalence between acyclic dart orientations of `H` and `H.AcyclicOrientation`. -/
noncomputable def dartAcyclicOrientationEquivSimple :
    {o : DoubledQuiver.Orientation H // DartOrientationIsAcyclic o} ≃ H.AcyclicOrientation where
  toFun o := acyclicOrientationEquivSimple H ⟨Graph.Orientation.ofDartOrientation o.1, o.2⟩
  invFun ρ := let o := (acyclicOrientationEquivSimple H).symm ρ
    ⟨o.1.toDartOrientation, by rw [dartOrientationIsAcyclic_toDartOrientation]; exact o.2⟩
  left_inv o := Subtype.ext <| by ext d; simp
  right_inv ρ := by simp

/-- Adjacency characterization of `dartAcyclicOrientationEquivSimple`. -/
@[simp, grind =] theorem dartAcyclicOrientationEquivSimple_toDigraph_adj
    (o : {o : DoubledQuiver.Orientation H // DartOrientationIsAcyclic o}) (u v : V) :
    (dartAcyclicOrientationEquivSimple H o).toDigraph.Adj u v ↔
      ∃ h : H.Adj u v, (⟨(u, v), h⟩ : H.Dart) ∈ o.1 := by
  change (acyclicOrientationEquivSimple H
    ⟨Graph.Orientation.ofDartOrientation o.1, o.2⟩).toDigraph.Adj u v ↔ _
  simp [acyclicOrientationEquivSimple_toDigraph_adj]

/-- Number of acyclic orientations of `Graph.ofSimpleGraph H` equals `H.acyclicOrientationCount`. -/
theorem ofSimpleGraph_acyclicOrientationCount_eq (H : SimpleGraph V) :
    Nat.card {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} =
      H.acyclicOrientationCount := by
  rw [Nat.card_congr (acyclicOrientationEquivSimple H), SimpleGraph.acyclicOrientationCount_def]

/-- Number of acyclic dart orientations of `H` equals `H.acyclicOrientationCount`. -/
theorem dart_acyclicOrientationCount_eq (H : SimpleGraph V) :
    Nat.card {o : DoubledQuiver.Orientation H // DartOrientationIsAcyclic o} =
      H.acyclicOrientationCount := by
  rw [Nat.card_congr (dartAcyclicOrientationEquivSimple H), SimpleGraph.acyclicOrientationCount_def]

private theorem topoOrder_lt_of_arrowWalk {α : Type*} [Preorder α]
    {o : (Graph.ofSimpleGraph H).Orientation} {f : V → α}
    (hf : ∀ d : H.Dart, d ∈ o.toDartOrientation → f d.fst < f d.snd)
    {x y : (Graph.ofSimpleGraph H).vertexSet} (p : ArrowWalk o.Hom x y) (hp : 0 < p.length) :
    f x.1 < f y.1 := by
  let _ : Quiver (Graph.ofSimpleGraph H).vertexSet := ⟨o.Hom⟩
  induction p with
  | nil => simp at hp
  | @cons w z p a ih =>
    have ha := hf ⟨(w.1, z.1), a.adj⟩ a.dart_mem_toDartOrientation
    rcases Nat.eq_zero_or_pos p.length with h0 | hpos
    · cases Quiver.Path.eq_of_length_zero p h0; exact ha
    · exact (ih hpos).trans ha

private theorem orientationIsAcyclic_of_preorder_topoOrder {α : Type*} [Preorder α]
    {o : (Graph.ofSimpleGraph H).Orientation} {f : V → α}
    (hf : ∀ d : H.Dart, d ∈ o.toDartOrientation → f d.fst < f d.snd) :
    OrientationIsAcyclic o := fun x p ↦ by
  by_contra hne; exact lt_irrefl (f x.1) (topoOrder_lt_of_arrowWalk hf p (Nat.pos_of_ne_zero hne))

/-- Equivalence between acyclicity of a dart orientation and a bijection `V ≃ Fin (Nat.card V)`. -/
theorem dartOrientation_isAcyclic_iff_equiv_fin [Finite V] (o : DoubledQuiver.Orientation H) :
    DartOrientationIsAcyclic o ↔
      ∃ σ : V ≃ Fin (Nat.card V), ∀ d : H.Dart, d ∈ o → σ d.fst < σ d.snd := by
  refine ⟨fun ho ↦ ?_, fun ⟨σ, hσ⟩ ↦ (ofDartOrientation_isAcyclic_iff o).mp <|
    orientationIsAcyclic_of_preorder_topoOrder (f := σ) fun d hd ↦ hσ d (by simpa using hd)⟩
  let _ : Fintype V := Fintype.ofFinite V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let ρ := dartAcyclicOrientationEquivSimple H ⟨o, ho⟩
  refine ⟨((SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ).symm.trans
      ρ.rankLabeling).trans (finCongr Nat.card_eq_fintype_card.symm), fun d hd ↦
    SimpleGraph.AcyclicOrientation.rankLabeling_lt_of_adj ρ ?_⟩
  exact (dartAcyclicOrientationEquivSimple_toDigraph_adj ⟨o, ho⟩ d.fst d.snd).mpr ⟨d.adj, hd⟩

/-- **Topological ordering equivalence for dart orientations (`ℕ`-valued)**. -/
theorem dartOrientation_isAcyclic_iff_topoOrder [Finite V] (o : DoubledQuiver.Orientation H) :
    DartOrientationIsAcyclic o ↔
      ∃ f : V → ℕ, ∀ d : H.Dart, d ∈ o → f d.fst < f d.snd :=
  ⟨fun ho ↦ let ⟨σ, hσ⟩ := (dartOrientation_isAcyclic_iff_equiv_fin o).mp ho
      ⟨fun v ↦ (σ v : ℕ), fun d hd ↦ hσ d hd⟩,
    fun ⟨f, hf⟩ ↦ (ofDartOrientation_isAcyclic_iff o).mp <|
      orientationIsAcyclic_of_preorder_topoOrder (f := f) fun d hd ↦
        hf d (by simpa using hd)⟩

/-- **Topological ordering equivalence for dart orientations (`ℝ`-valued)**. -/
theorem dartOrientation_isAcyclic_iff_real_topoOrder [Finite V] (o : DoubledQuiver.Orientation H) :
    DartOrientationIsAcyclic o ↔
      ∃ x : V → ℝ, ∀ d : H.Dart, d ∈ o → x d.fst < x d.snd :=
  ⟨fun ho ↦ let ⟨f, hf⟩ := (dartOrientation_isAcyclic_iff_topoOrder o).mp ho
      ⟨fun v ↦ (f v : ℝ), fun d hd ↦ Nat.cast_lt.mpr (hf d hd)⟩,
    fun ⟨x, hx⟩ ↦ (ofDartOrientation_isAcyclic_iff o).mp <|
      orientationIsAcyclic_of_preorder_topoOrder (f := x) fun d hd ↦
        hx d (by simpa using hd)⟩

/-- **Topological ordering equivalence for multigraph orientations (`ℕ`-valued)**. -/
theorem graphOrientation_isAcyclic_iff_topoOrder [Finite V]
    (o : (Graph.ofSimpleGraph H).Orientation) : OrientationIsAcyclic o ↔
      ∃ f : V → ℕ, ∀ e : (Graph.ofSimpleGraph H).edgeSet, f (o.tail e).1 < f (o.head e).1 := by
  rw [← dartOrientationIsAcyclic_toDartOrientation o, dartOrientation_isAcyclic_iff_topoOrder]
  refine exists_congr fun f ↦ ⟨fun h e ↦ ?_, fun h d hd ↦ ?_⟩
  · rw [← o.dart_fst e, ← o.dart_snd e]; exact h (o.dart e) (o.dart_mem_toDartOrientation e)
  · rw [← (o.mem_toDartOrientation_iff d).mp hd, ← o.head_eq_of_mem_toDartOrientation hd]
    exact h ⟨d.edge, d.edge_mem⟩

/-- **Topological ordering equivalence for multigraph orientations (`ℝ`-valued)**. -/
theorem graphOrientation_isAcyclic_iff_real_topoOrder [Finite V]
    (o : (Graph.ofSimpleGraph H).Orientation) : OrientationIsAcyclic o ↔
      ∃ x : V → ℝ, ∀ d : H.Dart, d ∈ o.toDartOrientation → x d.fst < x d.snd := by
  rw [← dartOrientationIsAcyclic_toDartOrientation o]
  exact dartOrientation_isAcyclic_iff_real_topoOrder o.toDartOrientation

end DartAcyclicBridge

/-! ### Section 2: Deletion–Contraction and Chromatic Polynomial Interoperability -/

section DeletionContractionBridge

variable {V : Type*}

/-- Bijective deletion–contraction equivalence for acyclic orientations. -/
noncomputable def acyclicOrientationDeletionContractionEquiv (H : SimpleGraph V)
    {u v : V} (huv : H.Adj u v) :
    {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} ≃
      {o : (Graph.ofSimpleGraph (H.deleteEdges {s(u, v)})).Orientation //
          OrientationIsAcyclic o} ⊕
        {o : (Graph.ofSimpleGraph (H.contractEdge s(u, v))).Orientation //
          OrientationIsAcyclic o} :=
  (acyclicOrientationEquivSimple H).trans <|
    huv.acyclicOrientationEquivDeleteEdgesSumContractEdge.trans <|
      Equiv.sumCongr (acyclicOrientationEquivSimple _).symm (acyclicOrientationEquivSimple _).symm

/-- **Deletion–contraction for acyclic orientation counts on `Graph.ofSimpleGraph H`**. -/
theorem acyclicOrientationCount_deletionContraction [Finite V] (H : SimpleGraph V)
    {u v : V} (huv : H.Adj u v) :
    Nat.card {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} =
      Nat.card {o : (Graph.ofSimpleGraph (H.deleteEdges {s(u, v)})).Orientation //
          OrientationIsAcyclic o} +
        Nat.card {o : (Graph.ofSimpleGraph (H.contractEdge s(u, v))).Orientation //
          OrientationIsAcyclic o} := by
  rw [ofSimpleGraph_acyclicOrientationCount_eq, ofSimpleGraph_acyclicOrientationCount_eq,
    ofSimpleGraph_acyclicOrientationCount_eq]
  exact huv.acyclicOrientationCount_eq_deleteEdges_add_contractEdge

/-- Chromatic polynomial evaluation at `-1` (Stanley 1973) for `Graph.ofSimpleGraph H`. -/
theorem ofSimpleGraph_acyclicOrientationCount_eq_chromaticPolynomial_neg_one [Finite V]
    (H : SimpleGraph V) :
    (Nat.card {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} : ℤ) =
      (-1 : ℤ) ^ Nat.card V * H.chromaticPolynomial.eval (-1) := by
  rw [ofSimpleGraph_acyclicOrientationCount_eq]
  exact H.acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one_natCard

end DeletionContractionBridge

/-! ### Section 3: Block-Cut Decomposition and Multiplicativity -/

section BlockCutMultiplicativity

variable {V : Type*} {H : SimpleGraph V}

/-- Every simple cycle in `H` lies completely inside a single block `B : H.BlockVertex`. -/
theorem isCycle_subset_isBlock {v : V} {c : H.Walk v v} (hc : c.IsCycle) :
    ∃ B : H.BlockVertex, {x : V | x ∈ c.support} ⊆ (B : Set V) := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ u _ hadj p =>
    have hp : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; simpa [SimpleGraph.Walk.support_cons] using hc.support_nodup
    have hsupp : ({v, u} : Set V) ∪ {y : V | y ∈ p.support} =
        {x : V | x ∈ (SimpleGraph.Walk.cons hadj p).support} := by
      ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, SimpleGraph.Walk.support_cons, List.mem_cons]
      exact ⟨by rintro ((rfl | rfl) | h); exacts [Or.inl rfl, Or.inr p.start_mem_support, Or.inr h],
        by rintro (rfl | h); exacts [Or.inl (Or.inl rfl), Or.inr h]⟩
    obtain ⟨B, hB, hsub⟩ := SimpleGraph.exists_isBlock_superset
      (SimpleGraph.induce_union_connected (H.induce_pair_connected_of_adj hadj).preconnected
        p.connected_induce_support.preconnected ⟨u, by simp, p.start_mem_support⟩)
      (hp.not_isCutVertex_induce_union_support (H.induce_pair_connected_of_adj hadj)
        (H.not_isCutVertex_induce_pair v u) (by simp) (by simp))
    exact ⟨⟨B, hB⟩, hsupp ▸ hsub⟩

private noncomputable def blockOfDart (d : H.Dart) : H.BlockVertex :=
  ⟨d.adj.existsUnique_isBlock_superset_pair.choose,
    d.adj.existsUnique_isBlock_superset_pair.choose_spec.1.1⟩

private theorem mem_blockOfDart (d : H.Dart) :
    d.fst ∈ (blockOfDart d : Set V) ∧ d.snd ∈ (blockOfDart d : Set V) :=
  ⟨d.adj.existsUnique_isBlock_superset_pair.choose_spec.1.2 (by simp),
    d.adj.existsUnique_isBlock_superset_pair.choose_spec.1.2 (by simp)⟩

private theorem blockOfDart_eq_of_mem {d : H.Dart} {B : H.BlockVertex}
    (hfst : d.fst ∈ (B : Set V)) (hsnd : d.snd ∈ (B : Set V)) : blockOfDart d = B :=
  Subtype.ext <| (B.2.eq_of_adj_mem (blockOfDart d).2 d.adj hfst hsnd
    (mem_blockOfDart d).1 (mem_blockOfDart d).2).symm

private def liftDart {B : H.BlockVertex} (dB : (H.induce (B : Set V)).Dart) : H.Dart :=
  ⟨(dB.fst.1, dB.snd.1), dB.adj⟩

private def restrictDartOrientation (o : DoubledQuiver.Orientation H) (B : H.BlockVertex) :
    DoubledQuiver.Orientation (H.induce (B : Set V)) where
  carrier := {dB | liftDart dB ∈ o}
  symm_mem_iff_notMem dB := o.symm_mem_iff_notMem (liftDart dB)

private theorem cast_block_dart_mem
    (f : ∀ B : H.BlockVertex, DoubledQuiver.Orientation (H.induce (B : Set V)))
    {B₁ B₂ : H.BlockVertex} (h : B₁ = B₂)
    (d₁ : (H.induce (B₁ : Set V)).Dart) (d₂ : (H.induce (B₂ : Set V)).Dart)
    (hf : d₁.fst.1 = d₂.fst.1) (hs : d₁.snd.1 = d₂.snd.1) : d₁ ∈ f B₁ ↔ d₂ ∈ f B₂ := by
  subst h
  obtain rfl : d₁ = d₂ := by rcases d₁ with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩; cases hf; cases hs; rfl
  rfl

private noncomputable def glueDartOrientation
    (f : ∀ B : H.BlockVertex, DoubledQuiver.Orientation (H.induce (B : Set V))) :
    DoubledQuiver.Orientation H where
  carrier := {d | (⟨(⟨d.fst, (mem_blockOfDart d).1⟩, ⟨d.snd, (mem_blockOfDart d).2⟩),
      d.adj⟩ : (H.induce (blockOfDart d : Set V)).Dart) ∈ f (blockOfDart d)}
  symm_mem_iff_notMem d :=
    (cast_block_dart_mem f (blockOfDart_eq_of_mem (d := d.symm)
      (mem_blockOfDart d).2 (mem_blockOfDart d).1) _ _ rfl rfl).trans
      ((f (blockOfDart d)).symm_mem_iff_notMem
        ⟨(⟨d.fst, (mem_blockOfDart d).1⟩, ⟨d.snd, (mem_blockOfDart d).2⟩), d.adj⟩)

private theorem restrict_glueDartOrientation
    (f : ∀ B : H.BlockVertex, DoubledQuiver.Orientation (H.induce (B : Set V)))
    (B : H.BlockVertex) : restrictDartOrientation (glueDartOrientation f) B = f B := by
  ext dB; exact cast_block_dart_mem f (blockOfDart_eq_of_mem dB.fst.2 dB.snd.2) _ dB rfl rfl

private theorem digraph_induce_equiv_restrict {o : DoubledQuiver.Orientation H}
    (D : {D : Digraph V // D.IsOrientationOf H})
    (hEq : Digraph.orientationEquivGraphOrientation H D = Graph.Orientation.ofDartOrientation o)
    (B : H.BlockVertex) :
    Digraph.orientationEquivGraphOrientation (H.induce (B : Set V))
        ⟨D.1.induce (B : Set V), D.2.induce (B : Set V)⟩ =
      Graph.Orientation.ofDartOrientation (restrictDartOrientation o B) := by
  apply Graph.Orientation.toDartOrientation_injective
  rw [Graph.Orientation.toDartOrientation_ofDartOrientation]; ext dB
  have h1 := orientation_adj_iff_mem_dart ⟨D.1.induce (B : Set V), D.2.induce (B : Set V)⟩
    rfl dB.fst dB.snd
  have h2 := orientation_adj_iff_mem_dart D hEq dB.fst.1 dB.snd.1
  rw [Graph.Orientation.toDartOrientation_ofDartOrientation] at h2; rw [Digraph.induce_adj] at h1
  exact ⟨fun hd ↦ (h2.mp (h1.mpr ⟨dB.adj, hd⟩)).2, fun hd ↦ (h1.mp (h2.mpr ⟨dB.adj, hd⟩)).2⟩

private def digraphWalkToSimpleWalk {D : Digraph V} (hD : D.IsOrientationOf H) {u v : V}
    (p : ArrowWalk D.AdjHom u v) : H.Walk u v :=
  @Quiver.Path.rec V ⟨D.AdjHom⟩ u (fun z _ ↦ H.Walk u z) .nil
    (fun _ a ih ↦ ih.concat (hD.adj_of_adj a.down)) v p

private theorem support_digraphWalkToSimpleWalk {D : Digraph V} (hD : D.IsOrientationOf H)
    {u v : V} (p : ArrowWalk D.AdjHom u v) :
    (digraphWalkToSimpleWalk hD p).support = p.vertices := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil => rfl
  | @cons _ _ p _ ih =>
    change (digraphWalkToSimpleWalk hD p |>.concat _).support = _
    rw [SimpleGraph.Walk.support_concat, ih, ArrowWalk.vertices_cons, List.concat_eq_append]

private theorem isCycle_digraphWalkToSimpleWalk {D : Digraph V} (hD : D.IsOrientationOf H)
    {v : V} {c : ArrowWalk D.AdjHom v v} (hc : c.IsCycle) :
    (digraphWalkToSimpleWalk hD c).IsCycle := by
  have hedges : ∀ {a b : V} (p : ArrowWalk D.AdjHom a b),
      (digraphWalkToSimpleWalk hD p).edges =
        (ArrowWalk.arrows p).map (fun e ↦ s(e.1, e.2.1)) := fun {a b} p ↦ by
    let _ : Quiver V := ⟨D.AdjHom⟩; induction p with
    | nil => change ([] : List (Sym2 V)) = _; simp [ArrowWalk.arrows_nil]
    | @cons _ _ p _ ih =>
      change (digraphWalkToSimpleWalk hD p |>.concat _).edges = _
      rw [SimpleGraph.Walk.edges_concat, ih, ArrowWalk.arrows_cons, List.map_append,
        List.map_singleton, List.concat_eq_append]
  have htrail : (digraphWalkToSimpleWalk hD c).IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, hedges]
    refine hc.nodup_arrows.map fun ⟨_, _, e1⟩ ⟨_, _, e2⟩ hab ↦ ?_
    rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2 <;> subst h1 h2
    · congr 2; exact Subsingleton.elim e1 e2
    · exact absurd e2.down (hD.isOriented.not_adj_symm e1.down)
  have hne : digraphWalkToSimpleWalk hD c ≠ .nil := fun h ↦ by
    have hl := congrArg List.length (hedges c); simp [h, ArrowWalk.length_arrows] at hl
    have := (ArrowWalk.isCycle_def c).mp hc |>.1; omega
  have hnodup : (digraphWalkToSimpleWalk hD c).support.tail.Nodup := by
    rw [support_digraphWalkToSimpleWalk]; cases hvs : c.vertices with
    | nil => exact absurd hvs (@Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v v c)
    | cons _ _ => simpa [hvs] using ((ArrowWalk.isCycle_def c).mp hc).2
  exact ⟨⟨htrail, hne⟩, hnodup⟩

private theorem dart_isAcyclic_restrict {o : DoubledQuiver.Orientation H}
    (ho : OrientationIsAcyclic (Graph.Orientation.ofDartOrientation o)) (B : H.BlockVertex) :
    OrientationIsAcyclic (Graph.Orientation.ofDartOrientation (restrictDartOrientation o B)) := by
  let D := (Digraph.orientationEquivGraphOrientation H).symm (Graph.Orientation.ofDartOrientation o)
  have hEq := (Digraph.orientationEquivGraphOrientation H).apply_symm_apply
    (Graph.Orientation.ofDartOrientation o)
  rw [← digraph_induce_equiv_restrict D hEq B]
  exact (digraph_isAcyclic_iff_orientationIsAcyclic
    ⟨D.1.induce (B : Set V), D.2.induce (B : Set V)⟩).mp
      (((digraph_isAcyclic_iff_orientationIsAcyclic D).mpr (by rwa [hEq])).induce (B : Set V))

private theorem exists_digraph_isCycle_of_not_isAcyclic {o : (Graph.ofSimpleGraph H).Orientation}
    (hnot : ¬ OrientationIsAcyclic o) : ∃ (v : V)
      (c : ArrowWalk ((Digraph.orientationEquivGraphOrientation H).symm o).1.AdjHom v v),
      c.IsCycle := by
  let D := (Digraph.orientationEquivGraphOrientation H).symm o
  have hEq := (Digraph.orientationEquivGraphOrientation H).apply_symm_apply o
  have hDA : ¬ D.1.IsAcyclic := fun hA ↦ hnot <| by
    have := (digraph_isAcyclic_iff_orientationIsAcyclic D).mp hA; rwa [hEq] at this
  by_contra hnone; exact hDA (Digraph.isAcyclic_iff_not_exists_isCycle.mpr hnone)

private theorem dart_isAcyclic_of_forall_restrict {o : DoubledQuiver.Orientation H}
    (hB : ∀ B : H.BlockVertex,
      OrientationIsAcyclic (Graph.Orientation.ofDartOrientation (restrictDartOrientation o B))) :
    OrientationIsAcyclic (Graph.Orientation.ofDartOrientation o) := by
  by_contra hnot
  let D := (Digraph.orientationEquivGraphOrientation H).symm (Graph.Orientation.ofDartOrientation o)
  have hEq := (Digraph.orientationEquivGraphOrientation H).apply_symm_apply
    (Graph.Orientation.ofDartOrientation o)
  obtain ⟨v, c, hc⟩ : ∃ (v : V) (c : ArrowWalk D.1.AdjHom v v), c.IsCycle :=
    exists_digraph_isCycle_of_not_isAcyclic hnot
  obtain ⟨B, hBc⟩ := isCycle_subset_isBlock (isCycle_digraphWalkToSimpleWalk D.2 hc)
  have hverts : ∀ u ∈ c.vertices, u ∈ (B : Set V) := fun u hu ↦
    hBc (by rw [Set.mem_ofPred_eq, support_digraphWalkToSimpleWalk]; exact hu)
  let _ : Quiver V := ⟨D.1.AdjHom⟩
  have hlift : ∀ {x y : V} (q : ArrowWalk D.1.AdjHom x y) (hq : ∀ z ∈ q.vertices, z ∈ (B : Set V)),
      ∃ qB : ArrowWalk (D.1.induce (B : Set V)).AdjHom
        ⟨x, hq x (Quiver.Path.start_mem_vertices q)⟩
        ⟨y, hq y (Quiver.Path.end_mem_vertices q)⟩, qB.length = q.length := fun q hq ↦ by
    induction q with
    | nil => exact ⟨ArrowWalk.nil _, rfl⟩
    | @cons _ _ q a ih =>
      obtain ⟨qB, hlen⟩ := ih fun t ht ↦ hq t (by simp [ht])
      exact ⟨qB.cons ⟨Digraph.induce_adj.mpr a.down⟩, congrArg (· + 1) hlen⟩
  obtain ⟨cB, hlen⟩ := hlift c hverts
  have hDB : (D.1.induce (B : Set V)).IsAcyclic := by
    rw [digraph_isAcyclic_iff_orientationIsAcyclic ⟨D.1.induce (B : Set V), D.2.induce (B : Set V)⟩,
      digraph_induce_equiv_restrict D hEq B]; exact hB B
  have h0 := (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hDB)
    ⟨v, hverts v (Quiver.Path.start_mem_vertices c)⟩ cB
  rw [hlen] at h0; have := (ArrowWalk.isCycle_def c).mp hc |>.1; omega

variable (H) in
/-- **Exact block-product equivalence for acyclic orientations** of `Graph.ofSimpleGraph H`. -/
noncomputable def acyclicOrientationBlockEquiv :
    {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} ≃
      ∀ B : H.BlockVertex,
        {oB : (Graph.ofSimpleGraph (H.induce (B : Set V))).Orientation //
          OrientationIsAcyclic oB} where
  toFun o B :=
    ⟨Graph.Orientation.ofDartOrientation (restrictDartOrientation o.1.toDartOrientation B),
      dart_isAcyclic_restrict (by simpa using o.2) B⟩
  invFun f :=
    ⟨Graph.Orientation.ofDartOrientation (glueDartOrientation fun B ↦ (f B).1.toDartOrientation),
      dart_isAcyclic_of_forall_restrict fun B ↦ by
        rw [restrict_glueDartOrientation, Graph.Orientation.ofDartOrientation_toDartOrientation]
        exact (f B).2⟩
  left_inv o := Subtype.ext <| Graph.Orientation.toDartOrientation_injective <| by
    rw [Graph.Orientation.toDartOrientation_ofDartOrientation]; ext d
    dsimp only [glueDartOrientation]
    simp_rw [Graph.Orientation.toDartOrientation_ofDartOrientation]; rfl
  right_inv f := funext fun B ↦ Subtype.ext <| Graph.Orientation.toDartOrientation_injective <| by
    dsimp only; simp_rw [Graph.Orientation.toDartOrientation_ofDartOrientation]; ext dB
    exact cast_block_dart_mem (fun B' ↦ (f B').1.toDartOrientation)
      (blockOfDart_eq_of_mem dB.fst.2 dB.snd.2) _ dB rfl rfl

/-- **Block-cut multiplicativity (`Finset.prod`)** over the blocks of `H`. -/
theorem acyclicOrientation_mul_over_blocks (H : SimpleGraph V)
    [Fintype H.BlockVertex] :
    Nat.card {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} =
      ∏ B : H.BlockVertex,
        Nat.card {oB : (Graph.ofSimpleGraph (H.induce (B : Set V))).Orientation //
          OrientationIsAcyclic oB} := by
  rw [Nat.card_congr (acyclicOrientationBlockEquiv H), Nat.card_pi]

/-- **Block-cut multiplicativity (`finprod`, no `[Fintype H.BlockVertex]` needed)**. -/
theorem acyclicOrientation_finprod_over_blocks [Finite V] (H : SimpleGraph V) :
    Nat.card {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} =
      ∏ᶠ B : H.BlockVertex,
        Nat.card {oB : (Graph.ofSimpleGraph (H.induce (B : Set V))).Orientation //
          OrientationIsAcyclic oB} := by
  classical
  let _ := Fintype.ofFinite H.BlockVertex
  rw [finprod_eq_prod_of_fintype, acyclicOrientation_mul_over_blocks]

/-- Block-cut multiplicativity for `SimpleGraph.acyclicOrientationCount` (`Finset.prod`). -/
theorem simpleGraph_acyclicOrientation_mul_over_blocks (H : SimpleGraph V)
    [Fintype H.BlockVertex] : H.acyclicOrientationCount =
      ∏ B : H.BlockVertex, (H.induce (B : Set V)).acyclicOrientationCount := by
  rw [← ofSimpleGraph_acyclicOrientationCount_eq, acyclicOrientation_mul_over_blocks]
  exact Finset.prod_congr rfl fun B _ ↦ ofSimpleGraph_acyclicOrientationCount_eq _

/-- Block-cut multiplicativity for `SimpleGraph.acyclicOrientationCount` (`finprod`). -/
theorem simpleGraph_acyclicOrientation_finprod_over_blocks [Finite V] (H : SimpleGraph V) :
    H.acyclicOrientationCount =
      ∏ᶠ B : H.BlockVertex, (H.induce (B : Set V)).acyclicOrientationCount := by
  classical
  let _ := Fintype.ofFinite H.BlockVertex
  rw [finprod_eq_prod_of_fintype, simpleGraph_acyclicOrientation_mul_over_blocks]

end BlockCutMultiplicativity

/-! ### Section 4: Stanley's Exact Bijection — Hyperplane Regions and Graphical Zonotope Vertices -/

section GraphicalArrangementRegions

variable {V : Type*}

/-- The edge-difference linear functional `x ↦ x u - x v` on `V → ℝ`. -/
@[expose] def edgeDiffForm (u v : V) : Module.Dual ℝ (V → ℝ) :=
  LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) u -
    LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v

/-- Definitional unfolding of `edgeDiffForm`. -/
theorem edgeDiffForm_def (u v : V) : edgeDiffForm u v =
    LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) u -
      LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v := rfl

/-- Pointwise evaluation of `edgeDiffForm`. -/
@[simp, grind =] theorem edgeDiffForm_apply (u v : V) (x : V → ℝ) :
    edgeDiffForm u v x = x u - x v := rfl

/-- `edgeDiffForm u u` is zero. -/
@[simp] theorem edgeDiffForm_self (u : V) : edgeDiffForm u u = 0 := sub_self _

/-- Swapping endpoints negates `edgeDiffForm`. -/
theorem edgeDiffForm_swap (u v : V) : edgeDiffForm v u = -edgeDiffForm u v := by
  ext x; simp [neg_sub]

/-- `edgeDiffForm u v` is nonzero whenever `u ≠ v`. -/
theorem edgeDiffForm_ne_zero {u v : V} (h : u ≠ v) : edgeDiffForm u v ≠ 0 := by
  classical
  intro hz; have h1 := LinearMap.congr_fun hz (Pi.single u (1 : ℝ))
  simp [Pi.single_eq_same, Pi.single_eq_of_ne h.symm] at h1

/-- The graphical hyperplane arrangement `A(H) = {ker(x_u - x_v) | H.Adj u v}`. -/
noncomputable def graphicalArrangement [Fintype V] (H : SimpleGraph V) :
    Finset (ℙ ℝ (Module.Dual ℝ (V → ℝ))) := by
  classical
  exact ((Set.finite_range fun p : {p : V × V // H.Adj p.1 p.2} ↦
    Projectivization.mk ℝ (edgeDiffForm p.1.1 p.1.2) (edgeDiffForm_ne_zero p.2.ne)).subset
      fun L ⟨u, v, huv, hL⟩ ↦ ⟨⟨(u, v), huv⟩, hL⟩ :
    ({L | ∃ (u v : V) (huv : H.Adj u v),
      Projectivization.mk ℝ (edgeDiffForm u v) (edgeDiffForm_ne_zero huv.ne) = L}).Finite).toFinset

/-- Membership characterization for `graphicalArrangement H`. -/
@[simp, grind =] theorem mem_graphicalArrangement_iff [Fintype V] {H : SimpleGraph V}
    {L : ℙ ℝ (Module.Dual ℝ (V → ℝ))} : L ∈ graphicalArrangement H ↔ ∃ (u v : V) (huv : H.Adj u v),
      Projectivization.mk ℝ (edgeDiffForm u v) (edgeDiffForm_ne_zero huv.ne) = L := by
  simp [graphicalArrangement]

/-- Complement of the union of hyperplanes of `graphicalArrangement H` in `V → ℝ`. -/
@[expose] def graphicalComplement [Fintype V] (H : SimpleGraph V) : Set (V → ℝ) :=
  {x : V → ℝ | ∀ P ∈ graphicalArrangement H, x ∉ hyperplane P}

/-- Definitional unfolding of `graphicalComplement`. -/
theorem graphicalComplement_def [Fintype V] (H : SimpleGraph V) :
    graphicalComplement H = {x : V → ℝ | ∀ P ∈ graphicalArrangement H, x ∉ hyperplane P} := rfl

/-- `x ∈ graphicalComplement H` iff `x u ≠ x v` for every edge `H.Adj u v`. -/
@[simp, grind =]
theorem mem_graphicalComplement_iff [Fintype V] {H : SimpleGraph V} {x : V → ℝ} :
    x ∈ graphicalComplement H ↔ ∀ u v, H.Adj u v → x u ≠ x v := by
  refine ⟨fun hx u v huv heq ↦ hx _ (mem_graphicalArrangement_iff.mpr ⟨u, v, huv, rfl⟩)
      (by simp [edgeDiffForm_apply, heq]),
    fun hx P hP hmem ↦ ?_⟩
  obtain ⟨u, v, huv, rfl⟩ := mem_graphicalArrangement_iff.mp hP
  simp only [hyperplane_mk, LinearMap.mem_ker, edgeDiffForm_apply,
    sub_eq_zero] at hmem
  exact hx u v huv hmem

/-- Open connected-component regions of the complement of `graphicalArrangement H`. -/
@[expose] def GraphicalRegion [Fintype V] (H : SimpleGraph V) : Type _ :=
  {R : Set (V → ℝ) // ∃ x ∈ graphicalComplement H, R =
    connectedComponentIn (graphicalComplement H) x}

instance instSetLikeGraphicalRegion [Fintype V] (H : SimpleGraph V) :
    SetLike (GraphicalRegion H) (V → ℝ) where
  coe R := R.1; coe_injective _ _ h := Subtype.ext h

/-- Extensionality for `GraphicalRegion H`. -/
@[ext] theorem GraphicalRegion.ext [Fintype V] {H : SimpleGraph V}
    {R₁ R₂ : GraphicalRegion H} (h : (R₁ : Set (V → ℝ)) = R₂) : R₁ = R₂ := Subtype.ext h

private def regionCone (H : SimpleGraph V) (x : V → ℝ) : Set (V → ℝ) :=
  {y : V → ℝ | ∀ u v, H.Adj u v → 0 < (x u - x v) * (y u - y v)}

private theorem regionCone_eq_iInter (H : SimpleGraph V) (x : V → ℝ) :
    regionCone H x = ⋂ u : V, ⋂ v : V, ⋂ _ : H.Adj u v,
      {y : V → ℝ | 0 < (x u - x v) * (y u - y v)} := by ext y; simp [regionCone]

private theorem convex_regionCone (H : SimpleGraph V) (x : V → ℝ) : Convex ℝ (regionCone H x) := by
  rw [regionCone_eq_iInter]; refine convex_iInter fun u ↦ convex_iInter fun v ↦
    convex_iInter fun _ y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
  rw [show (x u - x v) * (a * y₁ u + b * y₂ u - (a * y₁ v + b * y₂ v)) =
      a * ((x u - x v) * (y₁ u - y₁ v)) + b * ((x u - x v) * (y₂ u - y₂ v)) by ring]
  rcases eq_or_lt_of_le ha with rfl | h
  · simpa [show b = 1 by linarith] using hy₂
  · linarith [mul_pos h hy₁, mul_nonneg hb hy₂.le]

private theorem isOpen_regionCone [Finite V] (H : SimpleGraph V) (x : V → ℝ) :
    IsOpen (regionCone H x) := by
  rw [regionCone_eq_iInter]; exact isOpen_iInter_of_finite fun u ↦ isOpen_iInter_of_finite fun v ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const
      (continuous_const.mul ((continuous_apply u).sub (continuous_apply v)))

private theorem connectedComponentIn_graphicalComplement_eq_regionCone [Fintype V]
    {H : SimpleGraph V} {x : V → ℝ} (hx : x ∈ graphicalComplement H) :
    connectedComponentIn (graphicalComplement H) x = regionCone H x := by
  have hsub : regionCone H x ⊆ graphicalComplement H := fun y hy ↦
    mem_graphicalComplement_iff.mpr fun u v huv heq ↦ by
      have := hy u v huv; rw [heq, sub_self, mul_zero] at this; exact lt_irrefl 0 this
  refine Set.Subset.antisymm (fun y hy u v huv ↦ ?_) ((convex_regionCone H x).isPreconnected
    |>.subset_connectedComponentIn (fun u v huv ↦ mul_self_pos.mpr (sub_ne_zero.mpr
      ((mem_graphicalComplement_iff.mp hx) u v huv))) hsub)
  have hyc := connectedComponentIn_subset _ _ hy; by_contra hle; push Not at hle
  have hneg : (x u - x v) * (y u - y v) < 0 := lt_of_le_of_ne hle (mul_ne_zero
    (sub_ne_zero.mpr (mem_graphicalComplement_iff.mp hx u v huv))
    (sub_ne_zero.mpr (mem_graphicalComplement_iff.mp hyc u v huv)))
  let φ : (V → ℝ) → ℝ := fun z ↦ z u - z v
  have hpre : IsPreconnected (φ '' connectedComponentIn (graphicalComplement H) x) :=
    isPreconnected_connectedComponentIn.image φ
      ((continuous_apply u).sub (continuous_apply v)).continuousOn
  obtain ⟨z, hz, hz0⟩ : (0 : ℝ) ∈ φ '' connectedComponentIn (graphicalComplement H) x := by
    rcases le_or_gt (φ x) (φ y) with _ | _
    · exact hpre.Icc_subset ⟨x, mem_connectedComponentIn hx, rfl⟩ ⟨y, hy, rfl⟩
        ⟨by nlinarith, by nlinarith⟩
    · exact hpre.Icc_subset ⟨y, hy, rfl⟩ ⟨x, mem_connectedComponentIn hx, rfl⟩
        ⟨by nlinarith, by nlinarith⟩
  exact mem_graphicalComplement_iff.mp (connectedComponentIn_subset _ _ hz) u v huv
    (sub_eq_zero.mp hz0)

/-- Every `R : GraphicalRegion H` is nonempty. -/
theorem graphicalRegion_nonempty [Fintype V] {H : SimpleGraph V} (R : GraphicalRegion H) :
    (R : Set (V → ℝ)).Nonempty :=
  let ⟨x, hx, hR⟩ := R.2; show R.1.Nonempty from hR ▸ ⟨x, mem_connectedComponentIn hx⟩

/-- Every `R : GraphicalRegion H` is contained in `graphicalComplement H`. -/
theorem graphicalRegion_subset_graphicalComplement [Fintype V] {H : SimpleGraph V}
    (R : GraphicalRegion H) : (R : Set (V → ℝ)) ⊆ graphicalComplement H :=
  let ⟨_, _, hR⟩ := R.2; show R.1 ⊆ _ from hR ▸ connectedComponentIn_subset _ _

/-- Every `R : GraphicalRegion H` is convex. -/
theorem graphicalRegion_convex [Fintype V] {H : SimpleGraph V} (R : GraphicalRegion H) :
    Convex ℝ (R : Set (V → ℝ)) := by
  obtain ⟨x, hx, hR⟩ := R.2; change Convex ℝ R.1
  rw [hR, connectedComponentIn_graphicalComplement_eq_regionCone hx]; exact convex_regionCone H x

/-- Every `R : GraphicalRegion H` is open. -/
theorem graphicalRegion_isOpen [Fintype V] {H : SimpleGraph V} (R : GraphicalRegion H) :
    IsOpen (R : Set (V → ℝ)) := by
  obtain ⟨x, hx, hR⟩ := R.2; change IsOpen R.1
  rw [hR, connectedComponentIn_graphicalComplement_eq_regionCone hx]; exact isOpen_regionCone H x

/-- Every `R : GraphicalRegion H` is preconnected (and hence connected). -/
theorem graphicalRegion_isPreconnected [Fintype V] {H : SimpleGraph V} (R : GraphicalRegion H) :
    IsPreconnected (R : Set (V → ℝ)) := (graphicalRegion_convex R).isPreconnected

private theorem real_topoOrder_mem_graphicalComplement [Fintype V] {H : SimpleGraph V}
    {o : (Graph.ofSimpleGraph H).Orientation} {x : V → ℝ}
    (hx : ∀ d : H.Dart, d ∈ o.toDartOrientation → x d.fst < x d.snd) :
    x ∈ graphicalComplement H := mem_graphicalComplement_iff.mpr fun u v huv ↦ by
  by_cases hd : (⟨(u, v), huv⟩ : H.Dart) ∈ o.toDartOrientation
  · exact (hx _ hd).ne
  · exact (hx _ ((o.toDartOrientation.symm_mem_iff_notMem ⟨(u, v), huv⟩).mpr hd)).ne'

private theorem connectedComponentIn_eq_of_real_topoOrders [Fintype V] {H : SimpleGraph V}
    {o : (Graph.ofSimpleGraph H).Orientation} {x₁ x₂ : V → ℝ}
    (hx₁ : ∀ d : H.Dart, d ∈ o.toDartOrientation → x₁ d.fst < x₁ d.snd)
    (hx₂ : ∀ d : H.Dart, d ∈ o.toDartOrientation → x₂ d.fst < x₂ d.snd) :
    connectedComponentIn (graphicalComplement H) x₁ =
      connectedComponentIn (graphicalComplement H) x₂ := by
  rw [connectedComponentIn_graphicalComplement_eq_regionCone
      (real_topoOrder_mem_graphicalComplement hx₁),
    connectedComponentIn_graphicalComplement_eq_regionCone
      (real_topoOrder_mem_graphicalComplement hx₂)]
  ext y; refine forall₃_congr fun u v huv ↦ ?_
  by_cases hd : (⟨(u, v), huv⟩ : H.Dart) ∈ o.toDartOrientation
  · have := hx₁ _ hd; have := hx₂ _ hd; exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  · have hs := (o.toDartOrientation.symm_mem_iff_notMem ⟨(u, v), huv⟩).mpr hd
    have : x₁ v < x₁ u := hx₁ _ hs; have : x₂ v < x₂ u := hx₂ _ hs
    exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

private def dartOrientationOfRegion [Fintype V] {H : SimpleGraph V} (R : GraphicalRegion H) :
    DoubledQuiver.Orientation H where
  carrier := {d : H.Dart | R.2.choose d.fst < R.2.choose d.snd}
  symm_mem_iff_notMem d := by
    change R.2.choose d.snd < R.2.choose d.fst ↔ ¬ R.2.choose d.fst < R.2.choose d.snd
    have hne := mem_graphicalComplement_iff.mp R.2.choose_spec.1 d.fst d.snd d.adj
    exact ⟨fun h h' ↦ lt_asymm h h', fun h ↦ lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

private noncomputable def regionOfAcyclic [Fintype V] {H : SimpleGraph V}
    (o : {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o}) :
    GraphicalRegion H :=
  let hx := (graphOrientation_isAcyclic_iff_real_topoOrder o.1).mp o.2
  ⟨connectedComponentIn (graphicalComplement H) hx.choose,
    hx.choose, real_topoOrder_mem_graphicalComplement hx.choose_spec, rfl⟩

private theorem mem_regionOfAcyclic_iff [Fintype V] {H : SimpleGraph V}
    (o : {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o}) (y : V → ℝ) :
    y ∈ regionOfAcyclic o ↔ ∀ d : H.Dart, d ∈ o.1.toDartOrientation → y d.fst < y d.snd := by
  have hx := ((graphOrientation_isAcyclic_iff_real_topoOrder o.1).mp o.2).choose_spec
  set x := ((graphOrientation_isAcyclic_iff_real_topoOrder o.1).mp o.2).choose
  change y ∈ connectedComponentIn (graphicalComplement H) x ↔ _
  rw [connectedComponentIn_graphicalComplement_eq_regionCone
    (real_topoOrder_mem_graphicalComplement hx)]
  refine ⟨fun hy d hd ↦ ?_, fun hy u v huv ↦ ?_⟩
  · have hpos := hy d.fst d.snd d.adj; have hxd := hx d hd; nlinarith
  · by_cases hd : (⟨(u, v), huv⟩ : H.Dart) ∈ o.1.toDartOrientation
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx _ hd)) (sub_neg.mpr (hy _ hd))
    · have hs := (o.1.toDartOrientation.symm_mem_iff_notMem ⟨(u, v), huv⟩).mpr hd
      exact mul_pos (sub_pos.mpr (hx _ hs)) (sub_pos.mpr (hy _ hs))

/-- **Stanley's explicit region bijection** to open connected-component regions. -/
noncomputable def acyclicOrientationEquivGraphicalRegion [Fintype V] (H : SimpleGraph V) :
    {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} ≃ GraphicalRegion H where
  toFun := regionOfAcyclic
  invFun R := let oD := dartOrientationOfRegion R
    ⟨Graph.Orientation.ofDartOrientation oD,
      (ofDartOrientation_isAcyclic_iff oD).mpr <|
        (dartOrientation_isAcyclic_iff_real_topoOrder oD).mpr ⟨R.2.choose, fun _ hd ↦ hd⟩⟩
  left_inv o := Subtype.ext <| Graph.Orientation.toDartOrientation_injective <| by
    rw [Graph.Orientation.toDartOrientation_ofDartOrientation]; ext d
    have hmem := (mem_regionOfAcyclic_iff o (regionOfAcyclic o).2.choose).mp (by
      have := mem_connectedComponentIn (regionOfAcyclic o).2.choose_spec.1
      rwa [← (regionOfAcyclic o).2.choose_spec.2] at this)
    change (regionOfAcyclic o).2.choose d.fst < (regionOfAcyclic o).2.choose d.snd ↔ _
    refine ⟨fun hlt ↦ by_contra fun hnot ↦ ?_, hmem d⟩
    exact lt_asymm hlt (hmem d.symm ((o.1.toDartOrientation.symm_mem_iff_notMem d).mpr hnot))
  right_inv R := GraphicalRegion.ext <| by
    have h1 := ((graphOrientation_isAcyclic_iff_real_topoOrder
      (Graph.Orientation.ofDartOrientation (dartOrientationOfRegion R))).mp
      ((ofDartOrientation_isAcyclic_iff (dartOrientationOfRegion R)).mpr <|
        (dartOrientation_isAcyclic_iff_real_topoOrder (dartOrientationOfRegion R)).mpr
          ⟨R.2.choose, fun _ hd ↦ hd⟩)).choose_spec
    change connectedComponentIn (graphicalComplement H) _ = (R : Set (V → ℝ))
    rw [connectedComponentIn_eq_of_real_topoOrders h1 fun d hd ↦ by
      rwa [Graph.Orientation.toDartOrientation_ofDartOrientation] at hd,
      ← R.2.choose_spec.2]; rfl

/-- Membership characterization for `acyclicOrientationEquivGraphicalRegion`. -/
@[simp, grind =]
theorem mem_acyclicOrientationEquivGraphicalRegion_iff [Fintype V] {H : SimpleGraph V}
    (o : {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o}) (y : V → ℝ) :
    y ∈ acyclicOrientationEquivGraphicalRegion H o ↔
      ∀ d : H.Dart, d ∈ o.1.toDartOrientation → y d.fst < y d.snd :=
  mem_regionOfAcyclic_iff o y

instance instFiniteGraphicalRegion [Fintype V] (H : SimpleGraph V) :
    Finite (GraphicalRegion H) := by
  let _ : Finite {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} :=
    Finite.of_equiv _ (acyclicOrientationEquivSimple H).symm
  exact Finite.of_equiv _ (acyclicOrientationEquivGraphicalRegion H)

/-- **Stanley's region-counting theorem**: acyclic orientations match `GraphicalRegion H`. -/
theorem acyclicOrientation_eq_graphicalRegions [Fintype V] (H : SimpleGraph V) :
    Nat.card {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} =
      Nat.card (GraphicalRegion H) :=
  Nat.card_congr (acyclicOrientationEquivGraphicalRegion H)

/-- Simple-graph form of Stanley's region-counting theorem. -/
theorem simpleGraph_acyclicOrientation_eq_graphicalRegions [Fintype V] (H : SimpleGraph V) :
    H.acyclicOrientationCount = Nat.card (GraphicalRegion H) := by
  rw [← ofSimpleGraph_acyclicOrientationCount_eq, acyclicOrientation_eq_graphicalRegions]

end GraphicalArrangementRegions

/-! ### Graphical Zonotopes and Extreme Points -/

section GraphicalZonotopeBridge

variable {V : Type*}

/-- The directed edge-incidence vector `e_{d.snd} - e_{d.fst}` in `V → ℝ` associated to `d`. -/
@[expose] def graphicalDartVec [DecidableEq V] {H : SimpleGraph V} (d : H.Dart) : V → ℝ :=
  Pi.single d.snd (1 : ℝ) - Pi.single d.fst (1 : ℝ)

/-- Definitional unfolding of `graphicalDartVec`. -/
theorem graphicalDartVec_def [DecidableEq V] {H : SimpleGraph V} (d : H.Dart) :
    graphicalDartVec d = Pi.single d.snd (1 : ℝ) - Pi.single d.fst (1 : ℝ) := rfl

/-- Coordinatewise evaluation of `graphicalDartVec`. -/
@[simp, grind =] theorem graphicalDartVec_apply [DecidableEq V] {H : SimpleGraph V} (d : H.Dart)
    (v : V) : graphicalDartVec d v =
      (if v = d.snd then (1 : ℝ) else 0) - (if v = d.fst then (1 : ℝ) else 0) := by
  simp [graphicalDartVec, Pi.single_apply]

/-- Reversing a dart negates `graphicalDartVec`. -/
@[simp] theorem graphicalDartVec_symm [DecidableEq V] {H : SimpleGraph V} (d : H.Dart) :
    graphicalDartVec d.symm = -graphicalDartVec d := by ext v; simp [graphicalDartVec_apply]

/-- Every dart vector `graphicalDartVec d` is nonzero. -/
theorem graphicalDartVec_ne_zero [DecidableEq V] {H : SimpleGraph V} (d : H.Dart) :
    graphicalDartVec d ≠ 0 := fun h0 ↦ by
  have hv := congrFun h0 d.snd; simp [graphicalDartVec_apply, d.snd_ne_fst] at hv

private theorem sum_dart_symm {M : Type*} [AddCommMonoid M] [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (f : H.Dart → M) : ∑ d : H.Dart, f d.symm = ∑ d : H.Dart, f d :=
  Finset.sum_bij (fun d _ ↦ d.symm) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ SimpleGraph.Dart.symm_involutive.injective h)
    (fun d _ ↦ ⟨d.symm, Finset.mem_univ _, d.symm_symm⟩) (fun _ _ ↦ rfl)

/-- The sum of `graphicalDartVec d` over all darts of a finite simple graph vanishes. -/
theorem sum_graphicalDartVec [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : ∑ d : H.Dart, graphicalDartVec (H := H) d = 0 := by
  have h2 : (2 : ℝ) • ∑ d : H.Dart, graphicalDartVec (H := H) d = 0 := by
    rw [two_smul]; nth_rw 2 [← sum_dart_symm (graphicalDartVec (H := H))]
    rw [← Finset.sum_add_distrib]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The graphical zonotope `Z(H) = Convex.zonotope Finset.univ graphicalDartVec` in `V → ℝ`. -/
@[expose] def graphicalZonotope [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : Set (V → ℝ) :=
  Convex.zonotope (Finset.univ : Finset H.Dart) (graphicalDartVec (H := H))

/-- Definitional unfolding of `graphicalZonotope`. -/
theorem graphicalZonotope_def [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    graphicalZonotope H =
      Convex.zonotope (Finset.univ : Finset H.Dart) (graphicalDartVec (H := H)) := rfl

/-- Every graphical zonotope is a convex polytope. -/
theorem isPolytope_graphicalZonotope [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : Convex.IsPolytope (graphicalZonotope H) := Convex.isPolytope_zonotope _ _

/-- Every graphical zonotope is convex. -/
theorem convex_graphicalZonotope [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : Convex ℝ (graphicalZonotope H) := Convex.convex_zonotope _ _

/-- Every graphical zonotope is centrally symmetric around `0`. -/
theorem neg_mem_graphicalZonotope_iff [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {x : V → ℝ} : -x ∈ graphicalZonotope H ↔ x ∈ graphicalZonotope H := by
  have hsym := Convex.sub_mem_zonotope_iff (s := Finset.univ)
    (v := graphicalDartVec (H := H)) (x := x)
  rwa [sum_graphicalDartVec, zero_sub] at hsym

/-- The graphical zonotope vertex `(indegree v : ℝ) - (outdegree v : ℝ)` associated to `o`. -/
noncomputable def graphicalZonotopeVertex {H : SimpleGraph V}
    (o : (Graph.ofSimpleGraph H).Orientation) : V → ℝ :=
  fun v ↦ (Nat.card {d : H.Dart // d ∈ o.toDartOrientation ∧ d.snd = v} : ℝ) -
    (Nat.card {d : H.Dart // d ∈ o.toDartOrientation ∧ d.fst = v} : ℝ)

/-- Degree-difference characterization of `graphicalZonotopeVertex`. -/
@[simp, grind =] theorem graphicalZonotopeVertex_apply {H : SimpleGraph V}
    (o : (Graph.ofSimpleGraph H).Orientation) [Fintype (Graph.ofSimpleGraph H).edgeSet] (v : V) :
    graphicalZonotopeVertex o v =
      (o.indegree ⟨v, trivial⟩ : ℝ) - (o.outdegree ⟨v, trivial⟩ : ℝ) := by
  rw [graphicalZonotopeVertex, o.indegree_eq_natCard, o.outdegree_eq_natCard]

/-- `graphicalZonotopeVertex o` equals the sum of `graphicalDartVec d` over darts of `o`. -/
theorem graphicalZonotopeVertex_eq_sum_dartVec [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (o : (Graph.ofSimpleGraph H).Orientation) :
    let _ : DecidablePred (· ∈ o.toDartOrientation) := Classical.decPred _
    graphicalZonotopeVertex o =
      ∑ d ∈ Finset.univ.filter (· ∈ o.toDartOrientation), graphicalDartVec d := by
  classical
  ext v; rw [graphicalZonotopeVertex, Finset.sum_apply]
  simp only [graphicalDartVec_apply, Finset.sum_sub_distrib, Finset.sum_filter]
  have hcard : ∀ (p : H.Dart → V),
      (Nat.card {d : H.Dart // d ∈ o.toDartOrientation ∧ p d = v} : ℝ) =
        ∑ d : H.Dart, if d ∈ o.toDartOrientation then if v = p d then (1 : ℝ) else 0 else 0 :=
    fun p ↦ by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum,
        Nat.cast_one, Finset.sum_filter]
      exact Finset.sum_congr rfl fun d _ ↦ by
        by_cases hd : d ∈ o.toDartOrientation <;> by_cases hv : v = p d <;> simp [hd, hv, eq_comm]
  rw [hcard (fun d ↦ d.snd), hcard (fun d ↦ d.fst)]

/-- Linear functional `y ↦ ∑ v, x v * y v` dual to `x : V → ℝ`. -/
def realInnerDual [Fintype V] (x : V → ℝ) : Module.Dual ℝ (V → ℝ) where
  toFun y := ∑ v : V, x v * y v
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem realInnerDual_graphicalDartVec [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (x : V → ℝ) (d : H.Dart) : realInnerDual x (graphicalDartVec d) = x d.snd - x d.fst := by
  change ∑ v : V, x v * graphicalDartVec d v = _
  simp [graphicalDartVec_apply, mul_sub, mul_ite, Finset.sum_sub_distrib]

private theorem zonotopePosIndices_realInnerDual_eq [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (o : (Graph.ofSimpleGraph H).Orientation)
    [DecidablePred (· ∈ o.toDartOrientation)] {x : V → ℝ}
    (hx : ∀ d : H.Dart, d ∈ o.toDartOrientation → x d.fst < x d.snd) :
    Convex.zonotopePosIndices (Finset.univ : Finset H.Dart) (graphicalDartVec (H := H))
        (realInnerDual x) = Finset.univ.filter (· ∈ o.toDartOrientation) := by
  ext d; rw [Convex.mem_zonotopePosIndices_iff, realInnerDual_graphicalDartVec, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun hpos ↦ by_contra fun hnot ↦ ?_,
    fun hd ↦ sub_pos.mpr (hx d hd)⟩
  have hlt : x d.snd < x d.fst := hx d.symm ((o.toDartOrientation.symm_mem_iff_notMem d).mpr hnot)
  linarith

/-- `realInnerDual x` maximizes over `graphicalZonotope H` at `graphicalZonotopeVertex o`. -/
theorem zonotopeMaxFace_graphicalZonotope_eq_singleton [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (o : (Graph.ofSimpleGraph H).Orientation)
    {x : V → ℝ} (hx : ∀ d : H.Dart, d ∈ o.toDartOrientation → x d.fst < x d.snd) :
    Convex.zonotopeMaxFace (Finset.univ : Finset H.Dart) (graphicalDartVec (H := H))
        (realInnerDual x) = {graphicalZonotopeVertex o} := by
  classical
  have hzero : Convex.zonotopeZeroIndices (Finset.univ : Finset H.Dart)
      (graphicalDartVec (H := H)) (realInnerDual x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun d hd ↦ by
      rw [Convex.mem_zonotopeZeroIndices_iff, realInnerDual_graphicalDartVec] at hd
      by_cases hdo : d ∈ o.toDartOrientation
      · exact absurd (sub_eq_zero.mp hd.2).symm (hx d hdo).ne
      · exact absurd (sub_eq_zero.mp hd.2)
          (hx d.symm ((o.toDartOrientation.symm_mem_iff_notMem d).mpr hdo)).ne
  rw [Convex.zonotopeMaxFace_eq_translate, hzero, Convex.zonotope_empty,
    zonotopePosIndices_realInnerDual_eq o hx, ← graphicalZonotopeVertex_eq_sum_dartVec]
  ext y; simp

/-- Every `graphicalZonotopeVertex o` of an acyclic orientation is an extreme point. -/
theorem graphicalZonotopeVertex_mem_extremePoints_of_isAcyclic [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (o : (Graph.ofSimpleGraph H).Orientation)
    (ho : OrientationIsAcyclic o) :
    graphicalZonotopeVertex o ∈ (graphicalZonotope H).extremePoints ℝ := by
  obtain ⟨x, hx⟩ := (graphOrientation_isAcyclic_iff_real_topoOrder o).mp ho
  exact isExtreme_singleton.mp (by
    rw [← zonotopeMaxFace_graphicalZonotope_eq_singleton o hx, graphicalZonotope_def]
    exact Convex.isExposed_zonotopeMaxFace_of_continuous _ _
      (realInnerDual x).continuous_of_finiteDimensional :
    IsExposed ℝ (graphicalZonotope H) {graphicalZonotopeVertex o}).isExtreme

private theorem sum_filter_abs_sub_eq [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (o : (Graph.ofSimpleGraph H).Orientation) [DecidablePred (· ∈ o.toDartOrientation)]
    (x : V → ℝ) : (1 / 2 : ℝ) * ∑ d : H.Dart, |x d.snd - x d.fst| =
      ∑ d ∈ Finset.univ.filter (· ∈ o.toDartOrientation), |x d.snd - x d.fst| := by
  have hsym : ∑ d ∈ Finset.univ.filter (· ∉ o.toDartOrientation), |x d.snd - x d.fst| =
      ∑ d ∈ Finset.univ.filter (· ∈ o.toDartOrientation), |x d.snd - x d.fst| :=
    Finset.sum_bij (fun d _ ↦ d.symm)
      (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (o.toDartOrientation.symm_mem_iff_notMem d).mpr (Finset.mem_filter.mp hd).2⟩)
      (fun _ _ _ _ h ↦ SimpleGraph.Dart.symm_involutive.injective h)
      (fun d hd ↦ ⟨d.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (o.toDartOrientation.symm_notMem_iff_mem d).mpr (Finset.mem_filter.mp hd).2⟩, d.symm_symm⟩)
      (fun _ _ ↦ abs_sub_comm _ _)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ o.toDartOrientation), hsym]; ring

/-- `graphicalZonotopeVertex` is injective on acyclic orientations of `Graph.ofSimpleGraph H`. -/
theorem graphicalZonotopeVertex_injOn_isAcyclic [Finite V] {H : SimpleGraph V} :
    Set.InjOn (graphicalZonotopeVertex (H := H))
      {o : (Graph.ofSimpleGraph H).Orientation | OrientationIsAcyclic o} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro o₁ ho₁ o₂ ho₂ heq; by_contra hne
  obtain ⟨x, hx⟩ := (graphOrientation_isAcyclic_iff_real_topoOrder o₁).mp ho₁
  have hval := (Convex.mem_zonotopeMaxFace_iff_apply_eq.mp (by rw [
    zonotopeMaxFace_graphicalZonotope_eq_singleton o₁ hx, Set.mem_singleton_iff, heq] :
    graphicalZonotopeVertex o₂ ∈ Convex.zonotopeMaxFace Finset.univ
      (graphicalDartVec (H := H)) (realInnerDual x))).2
  obtain ⟨d₀, hd₀₁, hd₀₂⟩ : ∃ d₀ : H.Dart,
      d₀ ∈ o₁.toDartOrientation ∧ d₀ ∉ o₂.toDartOrientation := by
    by_contra! hall; apply hne; apply Graph.Orientation.toDartOrientation_injective; ext d
    exact ⟨hall d, fun hd₂ ↦ by_contra fun hd₁ ↦ (o₂.toDartOrientation.symm_mem_iff_notMem d).mp
      (hall d.symm ((o₁.toDartOrientation.symm_mem_iff_notMem d).mpr hd₁)) hd₂⟩
  rw [graphicalZonotopeVertex_eq_sum_dartVec, map_sum, zonotopePosIndices_realInnerDual_eq o₁ hx]
    at hval
  simp_rw [realInnerDual_graphicalDartVec] at hval
  have h1 : ∑ d ∈ Finset.univ.filter (· ∈ o₁.toDartOrientation), (x d.snd - x d.fst) =
      (1 / 2 : ℝ) * ∑ d : H.Dart, |x d.snd - x d.fst| := by
    rw [sum_filter_abs_sub_eq o₁ x]; exact (Finset.sum_congr rfl fun d hd ↦
      abs_of_pos (sub_pos.mpr (hx d (Finset.mem_filter.mp hd).2))).symm
  have hlt2 : ∑ d ∈ Finset.univ.filter (· ∈ o₂.toDartOrientation), (x d.snd - x d.fst) <
      (1 / 2 : ℝ) * ∑ d : H.Dart, |x d.snd - x d.fst| := by
    rw [sum_filter_abs_sub_eq o₂ x]
    refine Finset.sum_lt_sum (fun _ _ ↦ le_abs_self _) ⟨d₀.symm, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (o₂.toDartOrientation.symm_mem_iff_notMem d₀).mpr hd₀₂⟩, ?_⟩
    have hxd := hx d₀ hd₀₁; change x d₀.fst - x d₀.snd < |x d₀.fst - x d₀.snd|
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hxd)]; linarith
  linarith

private theorem sum_one_add_div_two_smul_dartVec [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (s : H.Dart → ℝ) :
    ∑ d : H.Dart, ((1 + s d) / 2) • graphicalDartVec (H := H) d =
      (1 / 2 : ℝ) • ∑ d : H.Dart, s d • graphicalDartVec (H := H) d := by
  rw [show ∑ d : H.Dart, ((1 + s d) / 2) • graphicalDartVec (H := H) d =
      (1 / 2 : ℝ) • ∑ d : H.Dart, graphicalDartVec d +
        (1 / 2 : ℝ) • ∑ d : H.Dart, s d • graphicalDartVec d from by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by ext i; simp; ring,
    sum_graphicalDartVec H, smul_zero, zero_add]

private theorem half_sum_mem_graphicalZonotope [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {s : H.Dart → ℝ} (hs : ∀ d, -1 ≤ s d ∧ s d ≤ 1) :
    ((1 / 2 : ℝ) • ∑ d : H.Dart, s d • graphicalDartVec (H := H) d) ∈ graphicalZonotope H := by
  rw [graphicalZonotope_def, Convex.mem_zonotope_iff]
  exact ⟨fun d ↦ (1 + s d) / 2, fun d _ ↦ ⟨by linarith [(hs d).1], by linarith [(hs d).2]⟩,
    sum_one_add_div_two_smul_dartVec s⟩

private theorem signed_coeff_eq_one_or_neg_one_of_extreme [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {z : V → ℝ}
    (hz : z ∈ (graphicalZonotope H).extremePoints ℝ) {t : H.Dart → ℝ}
    (ht_bound : ∀ d, -1 ≤ t d ∧ t d ≤ 1) (ht_symm : ∀ d, t d.symm = -t d)
    (ht_eq : (1 / 2 : ℝ) • ∑ d : H.Dart, t d • graphicalDartVec (H := H) d = z)
    (d₀ : H.Dart) : t d₀ = 1 ∨ t d₀ = -1 := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨ht1, ht2⟩ := ht_bound d₀
  let ε := min (1 - t d₀) (1 + t d₀)
  have hε : 0 < ε := lt_min (sub_pos.mpr (lt_of_le_of_ne ht2 hnot.1))
    (by linarith [lt_of_le_of_ne ht1 hnot.2.symm])
  let upd : ℝ → H.Dart → ℝ := fun δ d ↦
    if d = d₀ then t d₀ + δ else if d = d₀.symm then t d₀.symm - δ else t d
  have hupd : ∀ δ : ℝ, (1 / 2 : ℝ) • ∑ d : H.Dart, upd δ d • graphicalDartVec (H := H) d =
      z + δ • graphicalDartVec d₀ := fun δ ↦ by
    have hdiff : ∑ d : H.Dart, upd δ d • graphicalDartVec (H := H) d -
        ∑ d : H.Dart, t d • graphicalDartVec (H := H) d = (2 * δ) • graphicalDartVec d₀ := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ d : H.Dart, upd δ d • graphicalDartVec (H := H) d - t d • graphicalDartVec d =
          (if d = d₀ then δ • graphicalDartVec d₀ else 0) +
            (if d = d₀.symm then δ • graphicalDartVec d₀ else 0) := fun d ↦ by
        dsimp only [upd]
        by_cases h1 : d = d₀
        · subst h1; simp [d.symm_ne.symm, add_smul]
        · by_cases h2 : d = d₀.symm
          · subst h2; ext v; simp [h1]; ring
          · simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      ext v; simp; ring
    rw [eq_add_of_sub_eq hdiff, smul_add, ht_eq]; ext v; simp; ring
  have hmem : ∀ δ : ℝ, |δ| ≤ ε → z + δ • graphicalDartVec d₀ ∈ graphicalZonotope H := fun δ hδ ↦ by
    rw [← hupd δ]; refine half_sum_mem_graphicalZonotope fun d ↦ ?_
    obtain ⟨_, _⟩ := abs_le.mp hδ
    have := min_le_left (1 - t d₀) (1 + t d₀); have := min_le_right (1 - t d₀) (1 + t d₀)
    dsimp only [upd]; split_ifs
    exacts [⟨by linarith, by linarith⟩, by rw [ht_symm]; exact ⟨by linarith, by linarith⟩,
      ht_bound d]
  have h0 : ε • graphicalDartVec d₀ = 0 := add_right_injective z (by simpa using
    ((mem_extremePoints.mp hz).2 _ (hmem ε (abs_of_pos hε).le) _
      (hmem (-ε) (by rw [abs_neg, abs_of_pos hε]))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext v; simp; ring⟩).1)
  exact graphicalDartVec_ne_zero d₀ ((smul_eq_zero.mp h0).resolve_left hε.ne')

private theorem sum_arrowWalk_digraph_graphicalDartVec [DecidableEq V] {H : SimpleGraph V}
    {D : Digraph V} (hD : D.IsOrientationOf H) {x y : V} (p : ArrowWalk D.AdjHom x y) :
    ((ArrowWalk.arrows p).map fun a ↦
        graphicalDartVec (⟨(a.1, a.2.1), hD.adj_of_adj a.2.2.down⟩ : H.Dart)).sum =
      (Pi.single y (1 : ℝ) : V → ℝ) - (Pi.single x (1 : ℝ) : V → ℝ) := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil => simp [ArrowWalk.arrows_nil]
  | @cons w z q _ ih =>
    rw [ArrowWalk.arrows_cons, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, graphicalDartVec_def]; abel

private theorem isAcyclic_of_extreme_signed_darts [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {z : V → ℝ} (hz : z ∈ (graphicalZonotope H).extremePoints ℝ)
    {s : H.Dart → ℝ} (hs_bd : ∀ d, -1 ≤ s d ∧ s d ≤ 1) (hs_sym : ∀ d, s d.symm = -s d)
    (hs_eq : (1 / 2 : ℝ) • ∑ d : H.Dart, s d • graphicalDartVec (H := H) d = z)
    (oD : DoubledQuiver.Orientation H) (hoD : ∀ d, d ∈ oD → s d = 1) :
    OrientationIsAcyclic (Graph.Orientation.ofDartOrientation oD) := by
  classical
  by_contra hnot
  let D := (Digraph.orientationEquivGraphOrientation H).symm
    (Graph.Orientation.ofDartOrientation oD)
  have hEq := (Digraph.orientationEquivGraphOrientation H).apply_symm_apply
    (Graph.Orientation.ofDartOrientation oD)
  obtain ⟨v, cD, hcD⟩ : ∃ (v : V) (cD : ArrowWalk D.1.AdjHom v v), cD.IsCycle :=
    exists_digraph_isCycle_of_not_isAcyclic hnot
  let dartOf : (Σ x y, D.1.AdjHom x y) → H.Dart :=
    fun a ↦ ⟨(a.1, a.2.1), D.2.adj_of_adj a.2.2.down⟩
  let C_pos : Finset H.Dart := (ArrowWalk.arrows cD).toFinset.image dartOf
  have hnot_symm : ∀ d ∈ C_pos, d.symm ∉ C_pos := fun d hd1 hd2 ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hd1; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hd2
    exact D.2.isOriented.not_adj_symm
      (show D.1.Adj d.fst d.snd from by rw [← ha]; exact a.2.2.down)
      (show D.1.Adj d.snd d.fst from by
        change D.1.Adj d.symm.fst d.symm.snd; rw [← hb]; exact b.2.2.down)
  have hCp_sum : ∑ d ∈ C_pos, graphicalDartVec (H := H) d = 0 := by
    rw [Finset.sum_image fun ⟨x1, y1, e1⟩ _ ⟨x2, y2, e2⟩ _ hab ↦ by
        obtain rfl : x1 = x2 := congrArg (fun x : H.Dart ↦ x.fst) hab
        obtain rfl : y1 = y2 := congrArg (fun x : H.Dart ↦ x.snd) hab
        congr 2; exact Subsingleton.elim e1 e2, List.sum_toFinset _ hcD.nodup_arrows]
    have htel := sum_arrowWalk_digraph_graphicalDartVec D.2 cD; rw [sub_self] at htel
    simpa [List.map_map, Function.comp_def, dartOf] using htel
  let s' : H.Dart → ℝ := fun d ↦ if d ∈ C_pos ∨ d.symm ∈ C_pos then 0 else s d
  have hs'_bd : ∀ d, -1 ≤ s' d ∧ s' d ≤ 1 := fun d ↦ by
    dsimp only [s']; split_ifs; exacts [⟨by norm_num, by norm_num⟩, hs_bd d]
  have hs'_sym : ∀ d, s' d.symm = -s' d := fun d ↦ by
    dsimp only [s']
    by_cases h1 : d ∈ C_pos <;> by_cases h2 : d.symm ∈ C_pos <;> simp [h1, h2, hs_sym]
  have hmem_s1 : ∀ a ∈ ArrowWalk.arrows cD, s (dartOf a) = 1 := fun a _ ↦ hoD _ <| by
    obtain ⟨_, hdmem⟩ := (orientation_adj_iff_mem_dart D hEq a.1 a.2.1).mp a.2.2.down
    rwa [Graph.Orientation.toDartOrientation_ofDartOrientation] at hdmem
  have hs'_eq : (1 / 2 : ℝ) • ∑ d : H.Dart, s' d • graphicalDartVec (H := H) d = z := by
    rw [← hs_eq]; congr 1; apply eq_of_sub_eq_zero; rw [← Finset.sum_sub_distrib]
    have hterm : ∀ d : H.Dart, s' d • graphicalDartVec (H := H) d - s d • graphicalDartVec d =
        (if d ∈ C_pos then -(s d • graphicalDartVec d) else 0) +
          (if d.symm ∈ C_pos then -(s d • graphicalDartVec d) else 0) := fun d ↦ by
      dsimp only [s']; by_cases h1 : d ∈ C_pos <;> by_cases h2 : d.symm ∈ C_pos
      · exact absurd h2 (hnot_symm d h1)
      all_goals simp [h1, h2]
    have hsym2 : ∑ d : H.Dart, (if d.symm ∈ C_pos then -(s d • graphicalDartVec (H := H) d)
          else 0) = ∑ d : H.Dart, (if d ∈ C_pos then -(s d • graphicalDartVec (H := H) d)
            else 0) := by
      rw [← sum_dart_symm (fun d : H.Dart ↦
        if d.symm ∈ C_pos then -(s d • graphicalDartVec (H := H) d) else 0)]
      exact Finset.sum_congr rfl fun d _ ↦ by simp [hs_sym]
    have hp1 : ∑ d ∈ C_pos, s d • graphicalDartVec (H := H) d = 0 := by
      rw [← hCp_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      rw [hmem_s1 a (List.mem_toFinset.mp ha), one_smul]
    simp_rw [hterm, Finset.sum_add_distrib, hsym2, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_neg_distrib, hp1, neg_zero, add_zero]
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil (ArrowWalk.arrows cD) hcD.arrows_ne_nil
  have hmem : dartOf a ∈ C_pos := Finset.mem_image_of_mem dartOf (List.mem_toFinset.mpr ha)
  have hs0 : s' (dartOf a) = 0 := by simp [s', hmem]
  rcases signed_coeff_eq_one_or_neg_one_of_extreme hz hs'_bd hs'_sym hs'_eq (dartOf a) with
    h1 | h1 <;> linarith

/-- Every extreme point of `graphicalZonotope H` equals `graphicalZonotopeVertex o`. -/
theorem exists_isAcyclic_graphicalZonotopeVertex_eq_of_mem_extremePoints [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {z : V → ℝ}
    (hz : z ∈ (graphicalZonotope H).extremePoints ℝ) :
    ∃ o : (Graph.ofSimpleGraph H).Orientation, OrientationIsAcyclic o ∧
      graphicalZonotopeVertex o = z := by
  classical
  obtain ⟨c, hc, hcz⟩ := Convex.mem_zonotope_iff.mp hz.1
  let s : H.Dart → ℝ := fun d ↦ c d - c d.symm
  have hs_bd : ∀ d, -1 ≤ s d ∧ s d ≤ 1 := fun d ↦ ⟨by linarith [(hc d (Finset.mem_univ _)).1,
    (hc d.symm (Finset.mem_univ _)).2], by linarith [(hc d (Finset.mem_univ _)).2,
      (hc d.symm (Finset.mem_univ _)).1]⟩
  have hs_sym : ∀ d, s d.symm = -s d := fun d ↦ by dsimp only [s]; rw [d.symm_symm]; ring
  have hs_eq : (1 / 2 : ℝ) • ∑ d : H.Dart, s d • graphicalDartVec (H := H) d = z := by
    have hreidx : ∑ d : H.Dart, c d.symm • graphicalDartVec (H := H) d =
        -∑ d : H.Dart, c d • graphicalDartVec (H := H) d := by
      rw [← sum_dart_symm (fun d : H.Dart ↦ c d.symm • graphicalDartVec (H := H) d),
        ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun d _ ↦ by simp [smul_neg]
    simp_rw [s, sub_smul, Finset.sum_sub_distrib, hreidx, hcz, sub_neg_eq_add, ← two_smul ℝ,
      smul_smul]; norm_num
  have hs_pm : ∀ d : H.Dart, s d = 1 ∨ s d = -1 :=
    signed_coeff_eq_one_or_neg_one_of_extreme hz hs_bd hs_sym hs_eq
  let oD : DoubledQuiver.Orientation H :=
    { carrier := {d : H.Dart | s d = 1}
      symm_mem_iff_notMem := fun d ↦ by
        change s d.symm = 1 ↔ s d ≠ 1; rw [hs_sym]
        rcases hs_pm d with h1 | h1 <;> (rw [h1]; norm_num) }
  refine ⟨Graph.Orientation.ofDartOrientation oD,
    isAcyclic_of_extreme_signed_darts hz hs_bd hs_sym hs_eq oD fun _ hd ↦ hd, ?_⟩
  rw [graphicalZonotopeVertex_eq_sum_dartVec, ← hs_eq, ← sum_one_add_div_two_smul_dartVec s,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Graph.Orientation.toDartOrientation_ofDartOrientation]
  by_cases hd : d ∈ oD
  · simp [hd, show s d = 1 from hd]
  · simp [hd, (hs_pm d).resolve_left hd]

/-- **Stanley's graphical zonotope vertex bijection**. -/
noncomputable def acyclicOrientationEquivZonotopeVertices [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} ≃
      ↥((graphicalZonotope H).extremePoints ℝ) :=
  Equiv.ofBijective (fun o ↦ ⟨graphicalZonotopeVertex o.1,
      graphicalZonotopeVertex_mem_extremePoints_of_isAcyclic o.1 o.2⟩)
    ⟨fun o₁ o₂ h ↦ Subtype.ext <| graphicalZonotopeVertex_injOn_isAcyclic o₁.2 o₂.2
        (congrArg Subtype.val h), fun ⟨_, hz⟩ ↦ let ⟨o, ho, heq⟩ :=
        exists_isAcyclic_graphicalZonotopeVertex_eq_of_mem_extremePoints hz
        ⟨⟨o, ho⟩, Subtype.ext heq⟩⟩

/-- Canonical bijection between `GraphicalRegion H` and extreme points of `graphicalZonotope H`. -/
noncomputable def graphicalRegionEquivZonotopeVertices [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    GraphicalRegion H ≃ ↥((graphicalZonotope H).extremePoints ℝ) :=
  (acyclicOrientationEquivGraphicalRegion H).symm.trans (acyclicOrientationEquivZonotopeVertices H)

/-- Acyclic orientations are equinumerous with vertices of `graphicalZonotope H`. -/
theorem acyclicOrientation_eq_zonotopeVertices [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    Nat.card {o : (Graph.ofSimpleGraph H).Orientation // OrientationIsAcyclic o} =
      ((graphicalZonotope H).extremePoints ℝ).ncard := by
  rw [Nat.card_congr (acyclicOrientationEquivZonotopeVertices H), Nat.card_coe_set_eq]

/-- Open regions of `graphicalArrangement H` are equinumerous with zonotope vertices. -/
theorem graphicalRegions_eq_zonotopeVertices [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    Nat.card (GraphicalRegion H) = ((graphicalZonotope H).extremePoints ℝ).ncard := by
  rw [← acyclicOrientation_eq_graphicalRegions, acyclicOrientation_eq_zonotopeVertices]

end GraphicalZonotopeBridge

/-! ### Section 5: Concrete Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on `K_3`: `6` acyclic orientations, `6` regions, and `6` zonotope vertices. -/
theorem witness_completeGraph_fin_three :
    Nat.card {o : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).Orientation //
        OrientationIsAcyclic o} = 6 ∧
      Nat.card (GraphicalRegion (⊤ : SimpleGraph (Fin 3))) = 6 ∧
      ((graphicalZonotope (⊤ : SimpleGraph (Fin 3))).extremePoints ℝ).ncard = 6 := by
  have ha : Nat.card {o : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).Orientation //
      OrientationIsAcyclic o} = 6 := by
    rw [ofSimpleGraph_acyclicOrientationCount_eq, SimpleGraph.acyclicOrientationCount_top_fin_three]
  exact ⟨ha, by rw [← acyclicOrientation_eq_graphicalRegions, ha],
    by rw [← acyclicOrientation_eq_zonotopeVertices, ha]⟩

/-- The cyclic `3`-cycle dart orientation `0 → 1 → 2 → 0` on `⊤ : SimpleGraph (Fin 3)`. -/
@[expose] def cyclicOrientationTopFin3 : DoubledQuiver.Orientation (⊤ : SimpleGraph (Fin 3)) where
  carrier := {d : (⊤ : SimpleGraph (Fin 3)).Dart | d.snd = d.fst + 1}
  symm_mem_iff_notMem d := by
    rcases d with ⟨⟨u, v⟩, hadj⟩; change u = v + 1 ↔ ¬ v = u + 1; have huv : u ≠ v := hadj.ne
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide

/-- Membership characterization for `cyclicOrientationTopFin3`. -/
@[simp, grind =] theorem mem_cyclicOrientationTopFin3_iff (d : (⊤ : SimpleGraph (Fin 3)).Dart) :
    d ∈ cyclicOrientationTopFin3 ↔ d.snd = d.fst + 1 := Iff.rfl

/-- Negative witness on `K_3`: `cyclicOrientationTopFin3` is cyclic with no topo-ordering. -/
theorem not_isAcyclic_cyclicOrientationTopFin3 :
    ¬ OrientationIsAcyclic (Graph.Orientation.ofDartOrientation cyclicOrientationTopFin3) ∧
      ¬ ∃ f : Fin 3 → ℕ, ∀ d ∈ cyclicOrientationTopFin3, f d.fst < f d.snd := by
  have hno : ¬ ∃ f : Fin 3 → ℕ, ∀ d ∈ cyclicOrientationTopFin3, f d.fst < f d.snd := by
    rintro ⟨f, hf⟩
    have := hf ⟨(0, 1), by decide⟩ (by simp); have := hf ⟨(1, 2), by decide⟩ (by simp)
    have := hf ⟨(2, 0), by decide⟩ (by simp); dsimp at *; omega
  exact ⟨fun ho ↦ hno ((dartOrientation_isAcyclic_iff_topoOrder _).mp ho), hno⟩

/-- Positive witness on `P_3`: `4` orientations, `4` regions, `4` vertices, `2 + 2 = 4`. -/
theorem witness_pathGraph_three :
    let P := SimpleGraph.pathGraph 3
    Nat.card {o : (Graph.ofSimpleGraph P).Orientation // OrientationIsAcyclic o} = 4 ∧
      Nat.card (GraphicalRegion P) = 4 ∧ ((graphicalZonotope P).extremePoints ℝ).ncard = 4 ∧
      Nat.card {o : (Graph.ofSimpleGraph (P.deleteEdges {s(0, 1)})).Orientation //
          OrientationIsAcyclic o} = 2 ∧
      Nat.card {o : (Graph.ofSimpleGraph (P.contractEdge s(0, 1))).Orientation //
          OrientationIsAcyclic o} = 2 := by
  classical
  intro P
  have ha : Nat.card {o : (Graph.ofSimpleGraph P).Orientation // OrientationIsAcyclic o} = 4 := by
    rw [ofSimpleGraph_acyclicOrientationCount_eq,
      SimpleGraph.acyclicOrientationCount_pathGraph_three]
  have hdel : Nat.card {o : (Graph.ofSimpleGraph (P.deleteEdges {s(0, 1)})).Orientation //
      OrientationIsAcyclic o} = 2 := by
    rw [ofSimpleGraph_acyclicOrientationCount_eq,
      ((SimpleGraph.isTree_pathGraph_add_one 2).isAcyclic.anti
        (SimpleGraph.deleteEdges_le _)).acyclicOrientationCount_eq_two_pow,
      show (P.deleteEdges {s(0, 1)}).edgeFinset = {s((1 : Fin 3), 2)} from by
        ext e; induction e with | h a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj,
          SimpleGraph.pathGraph_adj, Set.mem_singleton_iff, Finset.mem_singleton, P]
        fin_cases a <;> fin_cases b <;> decide, Finset.card_singleton]; norm_num
  have hdc := acyclicOrientationCount_deletionContraction P
    (by simp [P, SimpleGraph.pathGraph_adj] : P.Adj 0 1)
  exact ⟨ha, by rw [← acyclicOrientation_eq_graphicalRegions, ha],
    by rw [← acyclicOrientation_eq_zonotopeVertices, ha], hdel, by omega⟩

/-- Block-cut witness on `P_3`: each block has `2` acyclic orientations and `finprod` is `4`. -/
theorem witness_pathGraph_three_blocks :
    (∀ B : (SimpleGraph.pathGraph 3).BlockVertex,
      Nat.card {oB : (Graph.ofSimpleGraph
          ((SimpleGraph.pathGraph 3).induce (B : Set (Fin 3)))).Orientation //
        OrientationIsAcyclic oB} = 2) ∧
      ∏ᶠ B : (SimpleGraph.pathGraph 3).BlockVertex,
        Nat.card {oB : (Graph.ofSimpleGraph
            ((SimpleGraph.pathGraph 3).induce (B : Set (Fin 3)))).Orientation //
          OrientationIsAcyclic oB} = 4 := by
  classical
  let P := SimpleGraph.pathGraph 3
  have hPacyc : P.IsAcyclic := (SimpleGraph.isTree_pathGraph_add_one 2).isAcyclic
  refine ⟨fun B ↦ ?_, by rw [← acyclicOrientation_finprod_over_blocks P,
    ofSimpleGraph_acyclicOrientationCount_eq, SimpleGraph.acyclicOrientationCount_pathGraph_three]⟩
  have hnot_iso : ∀ v : Fin 3, ¬ P.IsIsolated v := fun v hv ↦ by
    fin_cases v <;> [exact hv 1 (by simp [P, SimpleGraph.pathGraph_adj]);
      exact hv 0 (by simp [P, SimpleGraph.pathGraph_adj]);
      exact hv 1 (by simp [P, SimpleGraph.pathGraph_adj])]
  obtain ⟨v, hvB⟩ := B.2.nonempty
  obtain ⟨u, w, huw, hBuw⟩ := hPacyc.exists_adj_pair_of_isBlock B.2
    (B.2.nontrivial_of_not_isIsolated hvB (hnot_iso v))
  rw [ofSimpleGraph_acyclicOrientationCount_eq,
    (hPacyc.induce (B : Set (Fin 3))).acyclicOrientationCount_eq_two_pow]
  let uB : (B : Set (Fin 3)) := ⟨u, hBuw ▸ Set.mem_insert u {w}⟩
  let wB : (B : Set (Fin 3)) := ⟨w, hBuw ▸ Set.mem_insert_of_mem u rfl⟩
  rw [show (P.induce (B : Set (Fin 3))).edgeFinset = {s(uB, wB)} from by
    ext e; induction e with | h a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
      Finset.mem_singleton]
    refine ⟨fun hab ↦ ?_, fun he ↦ by
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [huw, huw.symm]⟩
    have hm (x : (B : Set (Fin 3))) : x = uB ∨ x = wB :=
      (Set.mem_insert_iff.mp (hBuw ▸ x.2 : x.1 ∈ ({u, w} : Set (Fin 3)))).imp Subtype.ext
        fun h ↦ Subtype.ext (Set.mem_singleton_iff.mp h)
    rcases hm a with rfl | rfl <;> rcases hm b with rfl | rfl
    exacts [absurd rfl hab.ne, rfl, Sym2.eq_swap, absurd rfl hab.ne], Finset.card_singleton]
  norm_num

end Witnesses

end Combinatorics.StallingsBlockCutInterop
