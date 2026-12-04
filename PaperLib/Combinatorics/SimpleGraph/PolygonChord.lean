/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Chords, Inscribed Basis Triangles, and Two-Colored Chord Diagrams on a Cyclic Polygon

This module develops a reusable combinatorial API for chords on a cyclic `n`-gon with vertex set
`Fin n`, inscribed basis triangles and their open cyclic chambers, the induced basis/non-basis
chord decomposition, and two-colored chord diagrams (including quadrilaterals and pentagons with
cross-ratios and signed adjacency matrices), all proved under standard Lean axioms.

## Main declarations

- **Polygon chords**: `SimpleGraph.PolygonChord`, `SimpleGraph.PolygonChord.mk`,
  `SimpleGraph.PolygonChord.coe_mk`, `SimpleGraph.PolygonChord.mk_symm`,
  `SimpleGraph.PolygonChord.mem_mk_iff`, `SimpleGraph.PolygonChord.mk_eq_mk_iff`,
  `SimpleGraph.PolygonChord.evalSym`, `SimpleGraph.card_polygonChord`,
  `SimpleGraph.card_polygonChord_eq_mul`.
- **Inscribed basis triangles and open chambers**: `SimpleGraph.BasisTriangle`,
  `SimpleGraph.BasisTriangle.vertices`, `SimpleGraph.BasisTriangle.edgeIJ`,
  `SimpleGraph.BasisTriangle.edgeJK`, `SimpleGraph.BasisTriangle.edgeKI`,
  `SimpleGraph.BasisTriangle.edges`, `SimpleGraph.BasisTriangle.toSimpleGraph`,
  `SimpleGraph.BasisTriangle.sum_adjMatrix_sq_diag`, `SimpleGraph.BasisTriangle.chamberI`,
  `SimpleGraph.BasisTriangle.chamberJ`, `SimpleGraph.BasisTriangle.chamberK`,
  `SimpleGraph.BasisTriangle.chamberOf`, `SimpleGraph.BasisTriangle.mem_chambers_or_vertices`,
  `SimpleGraph.BasisTriangle.card_chamberI`, `SimpleGraph.BasisTriangle.card_chamberJ`,
  `SimpleGraph.BasisTriangle.card_chamberK`, `SimpleGraph.BasisTriangle.card_chambers_sum`,
  `SimpleGraph.BasisTriangle.oppositeVertex`, `SimpleGraph.BasisTriangle.thirdVertex`.
- **Basis and non-basis chord decomposition**: `SimpleGraph.BasisTriangle.spokeChords`,
  `SimpleGraph.BasisTriangle.basisChords`, `SimpleGraph.BasisTriangle.nonBasisChords`,
  `SimpleGraph.BasisTriangle.card_spokeChords`, `SimpleGraph.BasisTriangle.card_basisChords`,
  `SimpleGraph.BasisTriangle.card_nonBasisChords`, `SimpleGraph.BasisTriangle.basisChordEquiv`.
- **Two-colored chord diagrams and cycle-graph degree**: `SimpleGraph.ColoredChordDiagram`,
  `SimpleGraph.ColoredChordDiagram.edgeWeight`, `SimpleGraph.ColoredChordDiagram.signedAdjMatrix`,
  `SimpleGraph.ColoredChordDiagram.crossRatio`, `SimpleGraph.quadDiagram`,
  `SimpleGraph.pentDiagram`, `SimpleGraph.cycleGraph_adjMatrix_sq_diag`.
-/

public section

namespace SimpleGraph

open scoped Matrix

/-! ### 1. Polygon Chords -/

/-- A chord of a cyclic `n`-gon: an unordered pair of distinct vertices in `Fin n`. -/
abbrev PolygonChord (n : ℕ) := {e : Sym2 (Fin n) // ¬e.IsDiag}

namespace PolygonChord

/-- Construct a polygon chord from two distinct vertices `a, b : Fin n`. -/
def mk {n : ℕ} (a b : Fin n) (hab : a ≠ b) : PolygonChord n :=
  ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩

/-- Unfolding identity for `PolygonChord.mk`. -/
theorem mk_def {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    PolygonChord.mk a b hab = ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ := by rfl

@[simp]
theorem coe_mk {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ((PolygonChord.mk a b hab : PolygonChord n) : Sym2 (Fin n)) = s(a, b) := by rfl

/-- Chords are unordered: swapping endpoints yields the same `PolygonChord`. -/
theorem mk_symm {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    PolygonChord.mk a b hab = PolygonChord.mk b a hab.symm := by
  exact Subtype.ext Sym2.eq_swap

/-- Membership of a vertex in the unordered pair underlying `PolygonChord.mk a b hab`. -/
theorem mem_mk_iff {n : ℕ} {a b x : Fin n} (hab : a ≠ b) :
    x ∈ (PolygonChord.mk a b hab : Sym2 (Fin n)) ↔ x = a ∨ x = b := by
  simp [coe_mk, Sym2.mem_iff]

/-- Equality criterion for two chords constructed with `PolygonChord.mk`. -/
@[simp]
theorem mk_eq_mk_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    PolygonChord.mk a b hab = PolygonChord.mk c d hcd ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [Subtype.ext_iff, coe_mk, coe_mk, Sym2.eq_iff]

/-- Induction principle for polygon chords. -/
theorem ind {n : ℕ} {P : PolygonChord n → Prop}
    (h : ∀ (a b : Fin n) (hab : a ≠ b), P (PolygonChord.mk a b hab)) (e : PolygonChord n) :
    P e := by
  rcases e with ⟨s, hs⟩
  refine Sym2.ind (fun a b hab ↦ ?_) s hs
  exact h a b (Sym2.mk_isDiag_iff.not.mp hab)

/-- Evaluate a symmetric binary function on the endpoints of a `PolygonChord`. -/
def evalSym {n : ℕ} {α : Type*} (f : Fin n → Fin n → α) (hf : ∀ a b, f a b = f b a)
    (e : PolygonChord n) : α :=
  Sym2.lift ⟨f, hf⟩ e.1

/-- Unfolding identity for `PolygonChord.evalSym`. -/
theorem evalSym_def {n : ℕ} {α : Type*} (f : Fin n → Fin n → α) (hf : ∀ a b, f a b = f b a) :
    PolygonChord.evalSym f hf = fun e ↦ Sym2.lift ⟨f, hf⟩ e.1 := by rfl

@[simp]
theorem evalSym_mk {n : ℕ} {α : Type*} (f : Fin n → Fin n → α) (hf : ∀ a b, f a b = f b a)
    (a b : Fin n) (hab : a ≠ b) :
    PolygonChord.evalSym f hf (PolygonChord.mk a b hab) = f a b := by rfl

end PolygonChord

/-- The number of chords of an `n`-gon is `n.choose 2`. -/
theorem card_polygonChord (n : ℕ) : Fintype.card (PolygonChord n) = n.choose 2 := by
  simpa [Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin n)

/-- Closed-form product formula `n * (n - 1) / 2` for the number of chords of an `n`-gon. -/
theorem card_polygonChord_eq_mul (n : ℕ) :
    Fintype.card (PolygonChord n) = n * (n - 1) / 2 := by
  rw [card_polygonChord, Nat.choose_two_right]

/-! ### 2. Inscribed Basis Triangles and Open Chambers -/

/-- An inscribed triangle in a cyclic `n`-gon, given by three strictly ordered vertices
`i < j < k` in `Fin n`. -/
@[ext]
structure BasisTriangle (n : ℕ) where
  /-- First vertex of the inscribed triangle in cyclic order. -/
  i : Fin n
  /-- Second vertex of the inscribed triangle in cyclic order. -/
  j : Fin n
  /-- Third vertex of the inscribed triangle in cyclic order. -/
  k : Fin n
  /-- Strict ordering `i < j`. -/
  hij : i < j
  /-- Strict ordering `j < k`. -/
  hjk : j < k
  deriving DecidableEq

namespace BasisTriangle

variable {n : ℕ}

/-- Strict ordering `t.i < t.k` by transitivity. -/
theorem hik (t : BasisTriangle n) : t.i < t.k := lt_trans t.hij t.hjk

/-- Distinctness `t.i ≠ t.j`. -/
theorem i_ne_j (t : BasisTriangle n) : t.i ≠ t.j := ne_of_lt t.hij

/-- Distinctness `t.j ≠ t.k`. -/
theorem j_ne_k (t : BasisTriangle n) : t.j ≠ t.k := ne_of_lt t.hjk

/-- Distinctness `t.k ≠ t.i`. -/
theorem k_ne_i (t : BasisTriangle n) : t.k ≠ t.i := ne_of_gt t.hik

/-- Distinctness `t.j ≠ t.i`. -/
theorem j_ne_i (t : BasisTriangle n) : t.j ≠ t.i := t.i_ne_j.symm

/-- Distinctness `t.k ≠ t.j`. -/
theorem k_ne_j (t : BasisTriangle n) : t.k ≠ t.j := t.j_ne_k.symm

/-- Distinctness `t.i ≠ t.k`. -/
theorem i_ne_k (t : BasisTriangle n) : t.i ≠ t.k := t.k_ne_i.symm

/-- Any cyclic polygon admitting a `BasisTriangle` has at least `3` vertices. -/
theorem three_le (t : BasisTriangle n) : 3 ≤ n := by
  have hi : t.i.val < t.j.val := t.hij
  have hj : t.j.val < t.k.val := t.hjk
  have hk : t.k.val < n := t.k.isLt
  omega

/-- The three-element vertex finset `{t.i, t.j, t.k}` of an inscribed basis triangle. -/
def vertices (t : BasisTriangle n) : Finset (Fin n) := {t.i, t.j, t.k}

/-- Unfolding identity for `BasisTriangle.vertices`. -/
theorem vertices_def (t : BasisTriangle n) : t.vertices = {t.i, t.j, t.k} := by rfl

@[simp]
theorem mem_vertices_iff (t : BasisTriangle n) (x : Fin n) :
    x ∈ t.vertices ↔ x = t.i ∨ x = t.j ∨ x = t.k := by
  simp [vertices]

@[simp]
theorem card_vertices (t : BasisTriangle n) : t.vertices.card = 3 := by
  rw [vertices_def, Finset.card_insert_of_notMem, Finset.card_pair t.j_ne_k]
  simp [t.i_ne_j, t.i_ne_k]

/-- The chord joining `t.i` and `t.j`. -/
def edgeIJ (t : BasisTriangle n) : PolygonChord n := PolygonChord.mk t.i t.j t.i_ne_j

/-- The chord joining `t.j` and `t.k`. -/
def edgeJK (t : BasisTriangle n) : PolygonChord n := PolygonChord.mk t.j t.k t.j_ne_k

/-- The chord joining `t.k` and `t.i`. -/
def edgeKI (t : BasisTriangle n) : PolygonChord n := PolygonChord.mk t.k t.i t.k_ne_i

/-- Unfolding identity for `BasisTriangle.edgeIJ`. -/
theorem edgeIJ_def (t : BasisTriangle n) : t.edgeIJ = PolygonChord.mk t.i t.j t.i_ne_j := by rfl

/-- Unfolding identity for `BasisTriangle.edgeJK`. -/
theorem edgeJK_def (t : BasisTriangle n) : t.edgeJK = PolygonChord.mk t.j t.k t.j_ne_k := by rfl

/-- Unfolding identity for `BasisTriangle.edgeKI`. -/
theorem edgeKI_def (t : BasisTriangle n) : t.edgeKI = PolygonChord.mk t.k t.i t.k_ne_i := by rfl

/-- Distinctness `t.edgeIJ ≠ t.edgeJK`. -/
theorem edgeIJ_ne_edgeJK (t : BasisTriangle n) : t.edgeIJ ≠ t.edgeJK := by
  simp [edgeIJ_def, edgeJK_def, t.i_ne_j, t.i_ne_k]

/-- Distinctness `t.edgeJK ≠ t.edgeKI`. -/
theorem edgeJK_ne_edgeKI (t : BasisTriangle n) : t.edgeJK ≠ t.edgeKI := by
  simp [edgeJK_def, edgeKI_def, t.j_ne_k, t.j_ne_i]

/-- Distinctness `t.edgeKI ≠ t.edgeIJ`. -/
theorem edgeKI_ne_edgeIJ (t : BasisTriangle n) : t.edgeKI ≠ t.edgeIJ := by
  simp [edgeKI_def, edgeIJ_def, t.k_ne_i, t.k_ne_j]

/-- Distinctness `t.edgeJK ≠ t.edgeIJ`. -/
theorem edgeJK_ne_edgeIJ (t : BasisTriangle n) : t.edgeJK ≠ t.edgeIJ := t.edgeIJ_ne_edgeJK.symm

/-- Distinctness `t.edgeKI ≠ t.edgeJK`. -/
theorem edgeKI_ne_edgeJK (t : BasisTriangle n) : t.edgeKI ≠ t.edgeJK := t.edgeJK_ne_edgeKI.symm

/-- Distinctness `t.edgeIJ ≠ t.edgeKI`. -/
theorem edgeIJ_ne_edgeKI (t : BasisTriangle n) : t.edgeIJ ≠ t.edgeKI := t.edgeKI_ne_edgeIJ.symm

/-- The three-element edge finset `{t.edgeIJ, t.edgeJK, t.edgeKI}` of an inscribed triangle. -/
def edges (t : BasisTriangle n) : Finset (PolygonChord n) := {t.edgeIJ, t.edgeJK, t.edgeKI}

/-- Unfolding identity for `BasisTriangle.edges`. -/
theorem edges_def (t : BasisTriangle n) : t.edges = {t.edgeIJ, t.edgeJK, t.edgeKI} := by rfl

@[simp]
theorem mem_edges_iff (t : BasisTriangle n) (e : PolygonChord n) :
    e ∈ t.edges ↔ e = t.edgeIJ ∨ e = t.edgeJK ∨ e = t.edgeKI := by
  simp [edges]

@[simp]
theorem card_edges (t : BasisTriangle n) : t.edges.card = 3 := by
  rw [edges_def, Finset.card_insert_of_notMem, Finset.card_pair t.edgeJK_ne_edgeKI]
  simp [t.edgeIJ_ne_edgeJK, t.edgeIJ_ne_edgeKI]

/-- The simple graph on `Fin n` whose edges are precisely the three sides of `t`. -/
def toSimpleGraph (t : BasisTriangle n) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, PolygonChord.mk u v h ∈ t.edges
  symm := ⟨by
    rintro u v ⟨h, he⟩
    exact ⟨h.symm, by rwa [← PolygonChord.mk_symm]⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ h rfl⟩

/-- Definitional unfolding for `BasisTriangle.toSimpleGraph`. -/
theorem toSimpleGraph_def (t : BasisTriangle n) :
    t.toSimpleGraph =
      { Adj := fun u v ↦ ∃ h : u ≠ v, PolygonChord.mk u v h ∈ t.edges
        symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, by rwa [← PolygonChord.mk_symm]⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ ↦ h rfl⟩ } := by rfl

/-- Characterization of adjacency in `t.toSimpleGraph`. -/
theorem toSimpleGraph_adj_iff (t : BasisTriangle n) (u v : Fin n) :
    t.toSimpleGraph.Adj u v ↔ ∃ h : u ≠ v, PolygonChord.mk u v h ∈ t.edges := by rfl

/-- Decidability of adjacency in `t.toSimpleGraph`. -/
instance instDecidableRelBasisTriangleAdj (t : BasisTriangle n) :
    DecidableRel t.toSimpleGraph.Adj := fun u v ↦
  decidable_of_iff (∃ h : u ≠ v, PolygonChord.mk u v h ∈ t.edges)
    (t.toSimpleGraph_adj_iff u v).symm

private theorem toSimpleGraph_adj_eq_iff (t : BasisTriangle n) (u v : Fin n) :
    t.toSimpleGraph.Adj u v ↔ u ∈ t.vertices ∧ v ∈ t.vertices ∧ u ≠ v := by
  rw [toSimpleGraph_adj_iff]
  constructor
  · rintro ⟨h, hm⟩
    rw [mem_edges_iff] at hm
    rcases hm with hm | hm | hm <;>
      simp only [edgeIJ_def, edgeJK_def, edgeKI_def, PolygonChord.mk_eq_mk_iff] at hm <;>
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [h]
  · rintro ⟨hu, hv, hne⟩
    refine ⟨hne, ?_⟩
    rw [mem_vertices_iff] at hu hv
    rw [mem_edges_iff]
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl (by rfl)
    · exact Or.inr (Or.inr (PolygonChord.mk_symm _ _ _))
    · exact Or.inl (PolygonChord.mk_symm _ _ _)
    · exact absurd rfl hne
    · exact Or.inr (Or.inl (by rfl))
    · exact Or.inr (Or.inr (by rfl))
    · exact Or.inr (Or.inl (PolygonChord.mk_symm _ _ _))
    · exact absurd rfl hne

private theorem toSimpleGraph_neighborFinset (t : BasisTriangle n) (l : Fin n) :
    t.toSimpleGraph.neighborFinset l = if l ∈ t.vertices then t.vertices.erase l else ∅ := by
  ext v
  by_cases hl : l ∈ t.vertices
  · simp [SimpleGraph.mem_neighborFinset, toSimpleGraph_adj_eq_iff, hl, ne_comm, and_comm]
  · simp [SimpleGraph.mem_neighborFinset, toSimpleGraph_adj_eq_iff, hl]

/-- Diagonal entries of the squared adjacency matrix of `t.toSimpleGraph`: `2` on the three
vertices of `t` and `0` elsewhere. -/
theorem sum_adjMatrix_sq_diag (t : BasisTriangle n) (l : Fin n) :
    ((t.toSimpleGraph.adjMatrix ℤ) ^ 2) l l = if l ∈ t.vertices then 2 else 0 := by
  rw [pow_two, SimpleGraph.adjMatrix_mul_self_apply_self, SimpleGraph.degree,
    toSimpleGraph_neighborFinset]
  split_ifs with hl
  · rw [Finset.card_erase_of_mem hl, t.card_vertices]
    rfl
  · simp

/-- Open cyclic chamber opposite to `t.i`: vertices strictly between `t.j` and `t.k`. -/
def chamberI (t : BasisTriangle n) : Finset (Fin n) :=
  Finset.univ.filter (fun l ↦ t.j < l ∧ l < t.k)

/-- Open cyclic chamber opposite to `t.j`: vertices strictly after `t.k` or strictly before
`t.i`. -/
def chamberJ (t : BasisTriangle n) : Finset (Fin n) :=
  Finset.univ.filter (fun l ↦ t.k < l ∨ l < t.i)

/-- Open cyclic chamber opposite to `t.k`: vertices strictly between `t.i` and `t.j`. -/
def chamberK (t : BasisTriangle n) : Finset (Fin n) :=
  Finset.univ.filter (fun l ↦ t.i < l ∧ l < t.j)

/-- Unfolding identity for `BasisTriangle.chamberI`. -/
theorem chamberI_def (t : BasisTriangle n) :
    t.chamberI = Finset.univ.filter (fun l ↦ t.j < l ∧ l < t.k) := by rfl

/-- Unfolding identity for `BasisTriangle.chamberJ`. -/
theorem chamberJ_def (t : BasisTriangle n) :
    t.chamberJ = Finset.univ.filter (fun l ↦ t.k < l ∨ l < t.i) := by rfl

/-- Unfolding identity for `BasisTriangle.chamberK`. -/
theorem chamberK_def (t : BasisTriangle n) :
    t.chamberK = Finset.univ.filter (fun l ↦ t.i < l ∧ l < t.j) := by rfl

@[simp]
theorem mem_chamberI_iff (t : BasisTriangle n) (l : Fin n) :
    l ∈ t.chamberI ↔ t.j < l ∧ l < t.k := by
  simp [chamberI]

@[simp]
theorem mem_chamberJ_iff (t : BasisTriangle n) (l : Fin n) :
    l ∈ t.chamberJ ↔ t.k < l ∨ l < t.i := by
  simp [chamberJ]

@[simp]
theorem mem_chamberK_iff (t : BasisTriangle n) (l : Fin n) :
    l ∈ t.chamberK ↔ t.i < l ∧ l < t.j := by
  simp [chamberK]

/-- The open chamber opposite to a vertex `a : Fin n` (empty if `a ∉ t.vertices`). -/
def chamberOf (t : BasisTriangle n) (a : Fin n) : Finset (Fin n) :=
  if a = t.i then t.chamberI
  else if a = t.j then t.chamberJ
  else if a = t.k then t.chamberK
  else ∅

/-- Unfolding identity for `BasisTriangle.chamberOf`. -/
theorem chamberOf_def (t : BasisTriangle n) (a : Fin n) :
    t.chamberOf a =
      if a = t.i then t.chamberI
      else if a = t.j then t.chamberJ
      else if a = t.k then t.chamberK
      else ∅ := by rfl

@[simp]
theorem chamberOf_i (t : BasisTriangle n) : t.chamberOf t.i = t.chamberI := by
  simp [chamberOf]

@[simp]
theorem chamberOf_j (t : BasisTriangle n) : t.chamberOf t.j = t.chamberJ := by
  simp [chamberOf, t.j_ne_i]

@[simp]
theorem chamberOf_k (t : BasisTriangle n) : t.chamberOf t.k = t.chamberK := by
  simp [chamberOf, t.k_ne_i, t.k_ne_j]

@[simp]
theorem chamberOf_of_notMem (t : BasisTriangle n) {a : Fin n} (ha : a ∉ t.vertices) :
    t.chamberOf a = ∅ := by
  simp only [mem_vertices_iff, not_or] at ha
  simp [chamberOf, ha.1, ha.2.1, ha.2.2]

/-- The open chambers opposite to `t.i` and `t.j` are disjoint. -/
theorem disjoint_chamberI_chamberJ (t : BasisTriangle n) : Disjoint t.chamberI t.chamberJ := by
  rw [Finset.disjoint_left]
  intro l hI hJ
  simp only [mem_chamberI_iff, mem_chamberJ_iff] at hI hJ
  rcases hJ with hlt | hlt
  · exact lt_asymm hI.2 hlt
  · exact lt_asymm (lt_trans t.hij hI.1) hlt

/-- The open chambers opposite to `t.j` and `t.k` are disjoint. -/
theorem disjoint_chamberJ_chamberK (t : BasisTriangle n) : Disjoint t.chamberJ t.chamberK := by
  rw [Finset.disjoint_left]
  intro l hJ hK
  simp only [mem_chamberJ_iff, mem_chamberK_iff] at hJ hK
  rcases hJ with hlt | hlt
  · exact lt_asymm (lt_trans hK.2 t.hjk) hlt
  · exact lt_asymm hK.1 hlt

/-- The open chambers opposite to `t.k` and `t.i` are disjoint. -/
theorem disjoint_chamberK_chamberI (t : BasisTriangle n) : Disjoint t.chamberK t.chamberI := by
  rw [Finset.disjoint_left]
  intro l hK hI
  simp only [mem_chamberK_iff, mem_chamberI_iff] at hK hI
  exact lt_asymm hK.2 hI.1

/-- The open chambers opposite to `t.i` and `t.k` are disjoint. -/
theorem disjoint_chamberI_chamberK (t : BasisTriangle n) : Disjoint t.chamberI t.chamberK :=
  t.disjoint_chamberK_chamberI.symm

/-- The vertex set `t.vertices` is disjoint from `t.chamberI`. -/
theorem disjoint_vertices_chamberI (t : BasisTriangle n) : Disjoint t.vertices t.chamberI := by
  rw [Finset.disjoint_left]
  intro l hv hI
  simp only [mem_vertices_iff, mem_chamberI_iff] at hv hI
  rcases hv with rfl | rfl | rfl
  · exact lt_asymm t.hij hI.1
  · exact lt_irrefl _ hI.1
  · exact lt_irrefl _ hI.2

/-- The vertex set `t.vertices` is disjoint from `t.chamberJ`. -/
theorem disjoint_vertices_chamberJ (t : BasisTriangle n) : Disjoint t.vertices t.chamberJ := by
  rw [Finset.disjoint_left]
  intro l hv hJ
  simp only [mem_vertices_iff, mem_chamberJ_iff] at hv hJ
  rcases hv with rfl | rfl | rfl <;> rcases hJ with hlt | hlt
  · exact lt_asymm t.hik hlt
  · exact lt_irrefl _ hlt
  · exact lt_asymm t.hjk hlt
  · exact lt_asymm t.hij hlt
  · exact lt_irrefl _ hlt
  · exact lt_asymm t.hik hlt

/-- The vertex set `t.vertices` is disjoint from `t.chamberK`. -/
theorem disjoint_vertices_chamberK (t : BasisTriangle n) : Disjoint t.vertices t.chamberK := by
  rw [Finset.disjoint_left]
  intro l hv hK
  simp only [mem_vertices_iff, mem_chamberK_iff] at hv hK
  rcases hv with rfl | rfl | rfl
  · exact lt_irrefl _ hK.1
  · exact lt_irrefl _ hK.2
  · exact lt_asymm t.hjk hK.2

/-- For every `a : Fin n`, `t.vertices` is disjoint from `t.chamberOf a`. -/
theorem disjoint_vertices_chamberOf (t : BasisTriangle n) (a : Fin n) :
    Disjoint t.vertices (t.chamberOf a) := by
  rw [chamberOf_def]
  split_ifs
  · exact t.disjoint_vertices_chamberI
  · exact t.disjoint_vertices_chamberJ
  · exact t.disjoint_vertices_chamberK
  · exact Finset.disjoint_empty_right _

/-- Distinct vertices have disjoint opposite chambers. -/
theorem disjoint_chamberOf_of_ne (t : BasisTriangle n) {a b : Fin n} (hab : a ≠ b) :
    Disjoint (t.chamberOf a) (t.chamberOf b) := by
  by_cases ha : a ∈ t.vertices
  · by_cases hb : b ∈ t.vertices
    · rw [mem_vertices_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · simp [t.disjoint_chamberI_chamberJ]
      · simp [t.disjoint_chamberI_chamberK]
      · simp [t.disjoint_chamberI_chamberJ.symm]
      · exact absurd rfl hab
      · simp [t.disjoint_chamberJ_chamberK]
      · simp [t.disjoint_chamberK_chamberI]
      · simp [t.disjoint_chamberJ_chamberK.symm]
      · exact absurd rfl hab
    · simp [chamberOf_of_notMem t hb]
  · simp [chamberOf_of_notMem t ha]

/-- Every vertex of the `n`-gon belongs to `t.vertices` or one of the three open chambers. -/
theorem mem_chambers_or_vertices (t : BasisTriangle n) (l : Fin n) :
    l ∈ t.vertices ∨ l ∈ t.chamberI ∨ l ∈ t.chamberJ ∨ l ∈ t.chamberK := by
  simp only [mem_vertices_iff, mem_chamberI_iff, mem_chamberJ_iff, mem_chamberK_iff]
  rcases lt_trichotomy l t.i with hli | rfl | hil
  · exact Or.inr (Or.inr (Or.inl (Or.inr hli)))
  · exact Or.inl (Or.inl rfl)
  · rcases lt_trichotomy l t.j with hlj | rfl | hjl
    · exact Or.inr (Or.inr (Or.inr ⟨hil, hlj⟩))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · rcases lt_trichotomy l t.k with hlk | rfl | hkl
      · exact Or.inr (Or.inl ⟨hjl, hlk⟩)
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (Or.inl hkl)))

/-- The triangle vertices and the three open chambers partition `Fin n`. -/
theorem vertices_union_chambers (t : BasisTriangle n) :
    t.vertices ∪ t.chamberI ∪ t.chamberJ ∪ t.chamberK = Finset.univ := by
  ext l
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  rcases t.mem_chambers_or_vertices l with h | h | h | h <;> tauto

private theorem card_filter_lt_lt (a b : Fin n) :
    (Finset.univ.filter fun l : Fin n ↦ a < l ∧ l < b).card = b.val - a.val - 1 := by
  have heq : (Finset.univ.filter fun l : Fin n ↦ a < l ∧ l < b) = Finset.Ioo a b := by
    ext l; simp [Finset.mem_Ioo]
  rw [heq, Fin.card_Ioo]

/-- Cardinality of the open chamber `t.chamberI`. -/
theorem card_chamberI (t : BasisTriangle n) : t.chamberI.card = t.k.val - t.j.val - 1 :=
  card_filter_lt_lt t.j t.k

/-- Cardinality of the open chamber `t.chamberK`. -/
theorem card_chamberK (t : BasisTriangle n) : t.chamberK.card = t.j.val - t.i.val - 1 :=
  card_filter_lt_lt t.i t.j

/-- Cardinality of the open chamber `t.chamberJ`. -/
theorem card_chamberJ (t : BasisTriangle n) : t.chamberJ.card = t.i.val + n - t.k.val - 1 := by
  have hdisj : Disjoint (Finset.univ.filter fun l : Fin n ↦ t.k < l)
      (Finset.univ.filter fun l : Fin n ↦ l < t.i) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm (lt_trans t.hik h1) h2
  have hunion : t.chamberJ = (Finset.univ.filter fun l : Fin n ↦ t.k < l) ∪
      (Finset.univ.filter fun l : Fin n ↦ l < t.i) := by
    ext l; simp [chamberJ]
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have h1 : (Finset.univ.filter fun l : Fin n ↦ t.k < l).card = n - t.k.val - 1 := by
    have heq : (Finset.univ.filter fun l : Fin n ↦ t.k < l) = Finset.Ioi t.k := by
      ext l; simp [Finset.mem_Ioi]
    rw [heq, Fin.card_Ioi]; omega
  have h2 : (Finset.univ.filter fun l : Fin n ↦ l < t.i).card = t.i.val := by
    have heq : (Finset.univ.filter fun l : Fin n ↦ l < t.i) = Finset.Iio t.i := by
      ext l; simp [Finset.mem_Iio]
    rw [heq, Fin.card_Iio]
  rw [h1, h2]
  have hk : t.k.val < n := t.k.isLt
  omega

/-- The three open chambers contain `n - 3` vertices in total. -/
theorem card_chambers_sum (t : BasisTriangle n) :
    t.chamberI.card + t.chamberJ.card + t.chamberK.card = n - 3 := by
  rw [card_chamberI, card_chamberJ, card_chamberK]
  have hi : t.i.val < t.j.val := t.hij
  have hj : t.j.val < t.k.val := t.hjk
  have hk : t.k.val < n := t.k.isLt
  omega

/-- For any vertex `l ∉ t.vertices`, the unique vertex of `t` whose open chamber contains `l`. -/
def oppositeVertex (t : BasisTriangle n) (l : Fin n) (_hl : l ∉ t.vertices) : Fin n :=
  if l ∈ t.chamberI then t.i else if l ∈ t.chamberJ then t.j else t.k

/-- Unfolding identity for `BasisTriangle.oppositeVertex`. -/
theorem oppositeVertex_def (t : BasisTriangle n) (l : Fin n) (hl : l ∉ t.vertices) :
    t.oppositeVertex l hl =
      if l ∈ t.chamberI then t.i else if l ∈ t.chamberJ then t.j else t.k := by rfl

/-- `t.oppositeVertex l hl` always lies in `t.vertices`. -/
theorem oppositeVertex_mem_vertices (t : BasisTriangle n) (l : Fin n) (hl : l ∉ t.vertices) :
    t.oppositeVertex l hl ∈ t.vertices := by
  rw [oppositeVertex_def]
  split_ifs <;> simp

/-- Every vertex `l ∉ t.vertices` belongs to the open chamber opposite `t.oppositeVertex l hl`. -/
theorem mem_chamberOf_oppositeVertex (t : BasisTriangle n) (l : Fin n) (hl : l ∉ t.vertices) :
    l ∈ t.chamberOf (t.oppositeVertex l hl) := by
  rw [oppositeVertex_def]
  split_ifs with hI hJ
  · simpa using hI
  · simpa using hJ
  · rcases t.mem_chambers_or_vertices l with hv | hI' | hJ' | hK'
    · exact absurd hv hl
    · exact absurd hI' hI
    · exact absurd hJ' hJ
    · simpa using hK'

/-- Characterization of `t.oppositeVertex l hl = a`: `a` is the unique triangle vertex whose
open chamber contains `l`. -/
theorem oppositeVertex_eq_iff (t : BasisTriangle n) (l : Fin n) (hl : l ∉ t.vertices)
    (a : Fin n) :
    t.oppositeVertex l hl = a ↔ a ∈ t.vertices ∧ l ∈ t.chamberOf a := by
  constructor
  · rintro rfl
    exact ⟨t.oppositeVertex_mem_vertices l hl, t.mem_chamberOf_oppositeVertex l hl⟩
  · rintro ⟨_, hmem⟩
    by_contra hne
    exact Finset.disjoint_left.mp (t.disjoint_chamberOf_of_ne hne)
      (t.mem_chamberOf_oppositeVertex l hl) hmem

/-- `t.oppositeVertex l hl` is always distinct from `l`. -/
theorem oppositeVertex_ne_self (t : BasisTriangle n) (l : Fin n) (hl : l ∉ t.vertices) :
    t.oppositeVertex l hl ≠ l := fun heq ↦ hl (heq ▸ t.oppositeVertex_mem_vertices l hl)

/-- Given two distinct vertices of `t`, return the third vertex of `t`. -/
def thirdVertex (t : BasisTriangle n) (a b : Fin n) : Fin n :=
  if (a = t.i ∧ b = t.j) ∨ (a = t.j ∧ b = t.i) then t.k
  else if (a = t.j ∧ b = t.k) ∨ (a = t.k ∧ b = t.j) then t.i
  else t.j

/-- Unfolding identity for `BasisTriangle.thirdVertex`. -/
theorem thirdVertex_def (t : BasisTriangle n) (a b : Fin n) :
    t.thirdVertex a b =
      if (a = t.i ∧ b = t.j) ∨ (a = t.j ∧ b = t.i) then t.k
      else if (a = t.j ∧ b = t.k) ∨ (a = t.k ∧ b = t.j) then t.i
      else t.j := by rfl

@[simp]
theorem thirdVertex_i_j (t : BasisTriangle n) : t.thirdVertex t.i t.j = t.k := by
  simp [thirdVertex]

@[simp]
theorem thirdVertex_j_i (t : BasisTriangle n) : t.thirdVertex t.j t.i = t.k := by
  simp [thirdVertex]

@[simp]
theorem thirdVertex_j_k (t : BasisTriangle n) : t.thirdVertex t.j t.k = t.i := by
  simp [thirdVertex, t.j_ne_i, t.k_ne_i]

@[simp]
theorem thirdVertex_k_j (t : BasisTriangle n) : t.thirdVertex t.k t.j = t.i := by
  simp [thirdVertex, t.j_ne_i, t.k_ne_i]

@[simp]
theorem thirdVertex_k_i (t : BasisTriangle n) : t.thirdVertex t.k t.i = t.j := by
  simp [thirdVertex, t.k_ne_j, t.i_ne_j]

@[simp]
theorem thirdVertex_i_k (t : BasisTriangle n) : t.thirdVertex t.i t.k = t.j := by
  simp [thirdVertex, t.k_ne_j, t.i_ne_j]

/-- `thirdVertex` is symmetric in its two vertex arguments. -/
theorem thirdVertex_comm (t : BasisTriangle n) (a b : Fin n) :
    t.thirdVertex a b = t.thirdVertex b a := by
  simp only [thirdVertex_def]
  have h1 : ((a = t.i ∧ b = t.j) ∨ (a = t.j ∧ b = t.i)) ↔
      ((b = t.i ∧ a = t.j) ∨ (b = t.j ∧ a = t.i)) := by tauto
  have h2 : ((a = t.j ∧ b = t.k) ∨ (a = t.k ∧ b = t.j)) ↔
      ((b = t.j ∧ a = t.k) ∨ (b = t.k ∧ a = t.j)) := by tauto
  simp only [h1, h2]

/-- `t.thirdVertex a b` always belongs to `t.vertices`. -/
theorem thirdVertex_mem_vertices (t : BasisTriangle n) (a b : Fin n) :
    t.thirdVertex a b ∈ t.vertices := by
  rw [thirdVertex_def]
  split_ifs <;> simp

/-- For distinct `a, b ∈ t.vertices`, `t.thirdVertex a b` is distinct from `a`. -/
theorem thirdVertex_ne_left (t : BasisTriangle n) {a b : Fin n}
    (ha : a ∈ t.vertices) (hb : b ∈ t.vertices) (hab : a ≠ b) :
    t.thirdVertex a b ≠ a := by
  rw [mem_vertices_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · simp [t.k_ne_i]
  · simp [t.j_ne_i]
  · simp [t.k_ne_j]
  · exact absurd rfl hab
  · simp [t.i_ne_j]
  · simp [t.j_ne_k]
  · simp [t.i_ne_k]
  · exact absurd rfl hab

/-- For distinct `a, b ∈ t.vertices`, `t.thirdVertex a b` is distinct from `b`. -/
theorem thirdVertex_ne_right (t : BasisTriangle n) {a b : Fin n}
    (ha : a ∈ t.vertices) (hb : b ∈ t.vertices) (hab : a ≠ b) :
    t.thirdVertex a b ≠ b := by
  rw [thirdVertex_comm]
  exact t.thirdVertex_ne_left hb ha hab.symm

/-! ### 3. Basis and Non-Basis Chord Decomposition -/

/-- The spoke chords of `t`: chords joining a vertex `a ∈ t.vertices` to a vertex `l` in its
opposite open chamber `t.chamberOf a`. -/
def spokeChords (t : BasisTriangle n) : Finset (PolygonChord n) :=
  Finset.univ.filter
    (fun e : PolygonChord n ↦ ∃ a ∈ t.vertices, ∃ l ∈ t.chamberOf a, (e : Sym2 (Fin n)) = s(a, l))

/-- Unfolding identity for `BasisTriangle.spokeChords`. -/
theorem spokeChords_def (t : BasisTriangle n) :
    t.spokeChords =
      Finset.univ.filter
        (fun e : PolygonChord n ↦
          ∃ a ∈ t.vertices, ∃ l ∈ t.chamberOf a, (e : Sym2 (Fin n)) = s(a, l)) := by rfl

@[simp]
theorem mem_spokeChords_iff (t : BasisTriangle n) (e : PolygonChord n) :
    e ∈ t.spokeChords ↔ ∃ a ∈ t.vertices, ∃ l ∈ t.chamberOf a, (e : Sym2 (Fin n)) = s(a, l) := by
  simp [spokeChords]

/-- The basis chords associated to `t`: the three triangle sides together with all spoke
chords. -/
def basisChords (t : BasisTriangle n) : Finset (PolygonChord n) :=
  t.edges ∪ t.spokeChords

/-- Unfolding identity for `BasisTriangle.basisChords`. -/
theorem basisChords_def (t : BasisTriangle n) : t.basisChords = t.edges ∪ t.spokeChords := by rfl

@[simp]
theorem mem_basisChords_iff (t : BasisTriangle n) (e : PolygonChord n) :
    e ∈ t.basisChords ↔ e ∈ t.edges ∨ e ∈ t.spokeChords := by
  simp [basisChords]

/-- The non-basis chords associated to `t`: the complement of `t.basisChords`. -/
def nonBasisChords (t : BasisTriangle n) : Finset (PolygonChord n) :=
  Finset.univ \ t.basisChords

/-- Unfolding identity for `BasisTriangle.nonBasisChords`. -/
theorem nonBasisChords_def (t : BasisTriangle n) :
    t.nonBasisChords = Finset.univ \ t.basisChords := by rfl

@[simp]
theorem mem_nonBasisChords_iff (t : BasisTriangle n) (e : PolygonChord n) :
    e ∈ t.nonBasisChords ↔ e ∉ t.basisChords := by
  simp [nonBasisChords]

/-- The triangle sides `t.edges` and the spoke chords `t.spokeChords` are disjoint. -/
theorem disjoint_edges_spokeChords (t : BasisTriangle n) : Disjoint t.edges t.spokeChords := by
  rw [Finset.disjoint_left]
  intro e he hs
  rw [mem_spokeChords_iff] at hs
  rcases hs with ⟨a, _, l, hl, heq⟩
  have hl_mem : l ∈ (e : Sym2 (Fin n)) := by rw [heq]; simp
  have hl_not : l ∉ t.vertices :=
    Finset.disjoint_right.mp (t.disjoint_vertices_chamberOf a) hl
  rw [mem_edges_iff] at he
  rcases he with rfl | rfl | rfl <;>
    simp only [edgeIJ_def, edgeJK_def, edgeKI_def, PolygonChord.coe_mk,
      Sym2.mem_iff] at hl_mem <;>
    rcases hl_mem with rfl | rfl <;>
    exact hl_not (by simp)

/-- The basis and non-basis chords cover all chords of the `n`-gon. -/
theorem basisChords_union_nonBasisChords (t : BasisTriangle n) :
    t.basisChords ∪ t.nonBasisChords = Finset.univ := by
  rw [nonBasisChords_def, Finset.union_sdiff_of_subset (Finset.subset_univ _)]

/-- The basis and non-basis chords are disjoint. -/
theorem disjoint_basisChords_nonBasisChords (t : BasisTriangle n) :
    Disjoint t.basisChords t.nonBasisChords := by
  rw [nonBasisChords_def]
  exact Finset.disjoint_sdiff

private theorem spoke_mk_mem_spokeChords (t : BasisTriangle n) (l : Fin n)
    (hl : l ∉ t.vertices) :
    PolygonChord.mk (t.oppositeVertex l hl) l (t.oppositeVertex_ne_self l hl) ∈
      t.spokeChords := by
  rw [mem_spokeChords_iff]
  exact ⟨t.oppositeVertex l hl, t.oppositeVertex_mem_vertices l hl, l,
    t.mem_chamberOf_oppositeVertex l hl, by rfl⟩

private def basisChordFun (t : BasisTriangle n) (l : Fin n) :
    {e : PolygonChord n // e ∈ t.basisChords} :=
  if h1 : l = t.i then ⟨t.edgeIJ, by simp⟩
  else if h2 : l = t.j then ⟨t.edgeJK, by simp⟩
  else if h3 : l = t.k then ⟨t.edgeKI, by simp⟩
  else
    have hl : l ∉ t.vertices := by simp [h1, h2, h3]
    ⟨PolygonChord.mk (t.oppositeVertex l hl) l (t.oppositeVertex_ne_self l hl),
      (t.mem_basisChords_iff _).mpr (Or.inr (t.spoke_mk_mem_spokeChords l hl))⟩

private theorem basisChordFun_i (t : BasisTriangle n) : (t.basisChordFun t.i).1 = t.edgeIJ := by
  simp [basisChordFun]

private theorem basisChordFun_j (t : BasisTriangle n) : (t.basisChordFun t.j).1 = t.edgeJK := by
  simp [basisChordFun, t.j_ne_i]

private theorem basisChordFun_k (t : BasisTriangle n) : (t.basisChordFun t.k).1 = t.edgeKI := by
  simp [basisChordFun, t.k_ne_i, t.k_ne_j]

private theorem basisChordFun_of_notMem (t : BasisTriangle n) {l : Fin n} (hl : l ∉ t.vertices) :
    (t.basisChordFun l).1 =
      PolygonChord.mk (t.oppositeVertex l hl) l (t.oppositeVertex_ne_self l hl) := by
  have hnot := hl
  simp only [mem_vertices_iff, not_or] at hnot
  simp [basisChordFun, hnot.1, hnot.2.1, hnot.2.2]

private theorem basisChordFun_mem_edges_iff (t : BasisTriangle n) (l : Fin n) :
    (t.basisChordFun l).1 ∈ t.edges ↔ l ∈ t.vertices := by
  by_cases hl : l ∈ t.vertices
  · rw [mem_vertices_iff] at hl
    rcases hl with rfl | rfl | rfl
    · simp [basisChordFun_i]
    · simp [basisChordFun_j]
    · simp [basisChordFun_k]
  · simp only [hl, iff_false]
    rw [basisChordFun_of_notMem t hl]
    exact Finset.disjoint_right.mp t.disjoint_edges_spokeChords (t.spoke_mk_mem_spokeChords l hl)

private theorem basisChordFun_bijective (t : BasisTriangle n) :
    Function.Bijective t.basisChordFun := by
  constructor
  · intro l₁ l₂ heq
    have hval : (t.basisChordFun l₁).1 = (t.basisChordFun l₂).1 := congrArg Subtype.val heq
    by_cases h1 : l₁ ∈ t.vertices
    · have h2 : l₂ ∈ t.vertices := by
        rw [← basisChordFun_mem_edges_iff, ← hval, basisChordFun_mem_edges_iff]
        exact h1
      rw [mem_vertices_iff] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        simp only [basisChordFun_i, basisChordFun_j, basisChordFun_k] at hval
      · rfl
      · exact absurd hval t.edgeIJ_ne_edgeJK
      · exact absurd hval t.edgeIJ_ne_edgeKI
      · exact absurd hval t.edgeJK_ne_edgeIJ
      · rfl
      · exact absurd hval t.edgeJK_ne_edgeKI
      · exact absurd hval t.edgeKI_ne_edgeIJ
      · exact absurd hval t.edgeKI_ne_edgeJK
      · rfl
    · have h2 : l₂ ∉ t.vertices := by
        rw [← basisChordFun_mem_edges_iff, ← hval, basisChordFun_mem_edges_iff]
        exact h1
      rw [basisChordFun_of_notMem t h1, basisChordFun_of_notMem t h2,
        PolygonChord.mk_eq_mk_iff] at hval
      rcases hval with ⟨_, rfl⟩ | ⟨h_opp, _⟩
      · rfl
      · exact absurd (h_opp ▸ t.oppositeVertex_mem_vertices l₁ h1) h2
  · rintro ⟨e, he⟩
    rw [mem_basisChords_iff] at he
    rcases he with hed | hsp
    · rw [mem_edges_iff] at hed
      rcases hed with rfl | rfl | rfl
      · exact ⟨t.i, Subtype.ext t.basisChordFun_i⟩
      · exact ⟨t.j, Subtype.ext t.basisChordFun_j⟩
      · exact ⟨t.k, Subtype.ext t.basisChordFun_k⟩
    · rw [mem_spokeChords_iff] at hsp
      rcases hsp with ⟨a, ha, l, hl, heq⟩
      have hl_not : l ∉ t.vertices :=
        Finset.disjoint_right.mp (t.disjoint_vertices_chamberOf a) hl
      have hopp : t.oppositeVertex l hl_not = a :=
        (t.oppositeVertex_eq_iff l hl_not a).mpr ⟨ha, hl⟩
      refine ⟨l, Subtype.ext ?_⟩
      rw [basisChordFun_of_notMem t hl_not]
      apply Subtype.ext
      rw [PolygonChord.coe_mk, heq, hopp]

/-- Explicit bijection between `Fin n` and the `n` basis chords of `t`: the triangle vertices
`i, j, k` map to `edgeIJ, edgeJK, edgeKI`, and each `l ∉ t.vertices` maps to its spoke chord. -/
noncomputable def basisChordEquiv (t : BasisTriangle n) :
    Fin n ≃ {e : PolygonChord n // e ∈ t.basisChords} :=
  Equiv.ofBijective t.basisChordFun t.basisChordFun_bijective

@[simp]
theorem basisChordEquiv_i (t : BasisTriangle n) :
    (t.basisChordEquiv t.i : PolygonChord n) = t.edgeIJ := by
  exact t.basisChordFun_i

@[simp]
theorem basisChordEquiv_j (t : BasisTriangle n) :
    (t.basisChordEquiv t.j : PolygonChord n) = t.edgeJK := by
  exact t.basisChordFun_j

@[simp]
theorem basisChordEquiv_k (t : BasisTriangle n) :
    (t.basisChordEquiv t.k : PolygonChord n) = t.edgeKI := by
  exact t.basisChordFun_k

@[simp]
theorem basisChordEquiv_of_notMem (t : BasisTriangle n) {l : Fin n} (hl : l ∉ t.vertices) :
    (t.basisChordEquiv l : PolygonChord n) =
      PolygonChord.mk (t.oppositeVertex l hl) l (t.oppositeVertex_ne_self l hl) := by
  exact t.basisChordFun_of_notMem hl

/-- There are exactly `n` basis chords associated to any inscribed basis triangle `t`. -/
theorem card_basisChords (t : BasisTriangle n) : t.basisChords.card = n := by
  have h := Fintype.card_congr t.basisChordEquiv
  rw [Fintype.card_fin, Fintype.card_coe] at h
  exact h.symm

/-- There are exactly `n - 3` spoke chords associated to any inscribed basis triangle `t`. -/
theorem card_spokeChords (t : BasisTriangle n) : t.spokeChords.card = n - 3 := by
  have h := t.card_basisChords
  rw [basisChords_def, Finset.card_union_of_disjoint t.disjoint_edges_spokeChords,
    t.card_edges] at h
  omega

/-- There are exactly `n * (n - 3) / 2` non-basis chords associated to `t`. -/
theorem card_nonBasisChords (t : BasisTriangle n) :
    t.nonBasisChords.card = n * (n - 3) / 2 := by
  have hunion : t.basisChords.card + t.nonBasisChords.card = Fintype.card (PolygonChord n) := by
    rw [← Finset.card_union_of_disjoint t.disjoint_basisChords_nonBasisChords,
      t.basisChords_union_nonBasisChords, Finset.card_univ]
  rw [t.card_basisChords, card_polygonChord_eq_mul] at hunion
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' t.three_le
  have hdiv : (m + 3) * (m + 2) / 2 = (m + 3) + (m + 3) * m / 2 := by
    have hmul : (m + 3) * (m + 2) = 2 * (m + 3) + (m + 3) * m := by ring
    rw [hmul, Nat.mul_add_div (by omega)]
  have hsub : m + 3 - 1 = m + 2 := by omega
  have hsub3 : m + 3 - 3 = m := by omega
  rw [hsub, hdiv] at hunion
  rw [hsub3]
  omega

end BasisTriangle

/-! ### 4. Two-Colored Chord Diagrams, Quadrilaterals, Pentagons, and Cycle-Graph Degree -/

/-- A two-colored chord diagram on a cyclic `n`-gon consisting of a vertex set and two disjoint
sets of green and orange chords whose endpoints all lie in `vertices`. -/
@[ext]
structure ColoredChordDiagram (n : ℕ) where
  /-- Support vertices of the chord diagram. -/
  vertices : Finset (Fin n)
  /-- Green-colored chords (positive weight `+1`). -/
  greenEdges : Finset (PolygonChord n)
  /-- Orange-colored chords (negative weight `-1`). -/
  orangeEdges : Finset (PolygonChord n)
  /-- Green and orange chord sets are disjoint. -/
  disjoint_edges : Disjoint greenEdges orangeEdges
  /-- Every endpoint of a green chord lies in `vertices`. -/
  green_subset : ∀ e ∈ greenEdges, ∀ v ∈ (e : Sym2 (Fin n)), v ∈ vertices
  /-- Every endpoint of an orange chord lies in `vertices`. -/
  orange_subset : ∀ e ∈ orangeEdges, ∀ v ∈ (e : Sym2 (Fin n)), v ∈ vertices

namespace ColoredChordDiagram

variable {n : ℕ}

/-- The signed edge weight of a chord in a two-colored diagram: `+1` for green, `-1` for orange,
and `0` otherwise. -/
def edgeWeight (D : ColoredChordDiagram n) (e : PolygonChord n) : ℤ :=
  if e ∈ D.greenEdges then 1 else if e ∈ D.orangeEdges then -1 else 0

/-- Unfolding identity for `ColoredChordDiagram.edgeWeight`. -/
theorem edgeWeight_def (D : ColoredChordDiagram n) (e : PolygonChord n) :
    D.edgeWeight e =
      if e ∈ D.greenEdges then 1 else if e ∈ D.orangeEdges then -1 else 0 := by rfl

@[simp]
theorem edgeWeight_of_mem_green (D : ColoredChordDiagram n) {e : PolygonChord n}
    (he : e ∈ D.greenEdges) : D.edgeWeight e = 1 := by
  simp [edgeWeight, he]

@[simp]
theorem edgeWeight_of_mem_orange (D : ColoredChordDiagram n) {e : PolygonChord n}
    (he : e ∈ D.orangeEdges) : D.edgeWeight e = -1 := by
  have hng : e ∉ D.greenEdges := Finset.disjoint_right.mp D.disjoint_edges he
  simp [edgeWeight, hng, he]

@[simp]
theorem edgeWeight_of_notMem (D : ColoredChordDiagram n) {e : PolygonChord n}
    (hg : e ∉ D.greenEdges) (ho : e ∉ D.orangeEdges) : D.edgeWeight e = 0 := by
  simp [edgeWeight, hg, ho]

/-- The symmetric `n × n` signed adjacency matrix of a two-colored chord diagram (`0` on the
diagonal, `edgeWeight` off the diagonal). -/
def signedAdjMatrix (D : ColoredChordDiagram n) : Matrix (Fin n) (Fin n) ℤ :=
  fun r s ↦ if h : r = s then 0 else D.edgeWeight (PolygonChord.mk r s h)

/-- Unfolding identity for `ColoredChordDiagram.signedAdjMatrix`. -/
theorem signedAdjMatrix_def (D : ColoredChordDiagram n) :
    D.signedAdjMatrix =
      fun r s ↦ if h : r = s then 0 else D.edgeWeight (PolygonChord.mk r s h) := by rfl

@[simp]
theorem signedAdjMatrix_diag (D : ColoredChordDiagram n) (r : Fin n) :
    D.signedAdjMatrix r r = 0 := by
  simp [signedAdjMatrix]

/-- Off-diagonal entries of `D.signedAdjMatrix` coincide with `D.edgeWeight`. -/
theorem signedAdjMatrix_of_ne (D : ColoredChordDiagram n) {r s : Fin n} (h : r ≠ s) :
    D.signedAdjMatrix r s = D.edgeWeight (PolygonChord.mk r s h) := by
  simp [signedAdjMatrix, h]

/-- The signed adjacency matrix of any two-colored chord diagram is symmetric. -/
theorem signedAdjMatrix_transpose (D : ColoredChordDiagram n) :
    D.signedAdjMatrixᵀ = D.signedAdjMatrix := by
  ext r s
  simp only [Matrix.transpose_apply]
  by_cases h : r = s
  · subst h; simp
  · rw [D.signedAdjMatrix_of_ne (Ne.symm h), D.signedAdjMatrix_of_ne h, PolygonChord.mk_symm]

/-- The cross-ratio of a field-valued chord assignment `X` with respect to a two-colored diagram:
the product over green edges divided by the product over orange edges. -/
def crossRatio {K : Type*} [Field K] (D : ColoredChordDiagram n) (X : PolygonChord n → K) : K :=
  (∏ e ∈ D.greenEdges, X e) / (∏ e ∈ D.orangeEdges, X e)

/-- Unfolding identity for `ColoredChordDiagram.crossRatio`. -/
theorem crossRatio_def {K : Type*} [Field K] (D : ColoredChordDiagram n)
    (X : PolygonChord n → K) :
    D.crossRatio X = (∏ e ∈ D.greenEdges, X e) / (∏ e ∈ D.orangeEdges, X e) := by rfl

/-- For a nowhere-vanishing chord assignment `X`, the cross-ratio equals the product of
`X e ^ D.edgeWeight e` over all chords `e`. -/
theorem crossRatio_eq_prod_zpow {K : Type*} [Field K] (D : ColoredChordDiagram n)
    (X : PolygonChord n → K) (hX : ∀ e, X e ≠ 0) :
    D.crossRatio X = ∏ e : PolygonChord n, X e ^ D.edgeWeight e := by
  have hden : ∏ e ∈ D.orangeEdges, X e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ ↦ hX e
  rw [crossRatio_def, div_eq_iff hden, ← Finset.prod_sdiff (Finset.subset_univ
    (D.greenEdges ∪ D.orangeEdges))]
  have hout : ∏ e ∈ Finset.univ \ (D.greenEdges ∪ D.orangeEdges), X e ^ D.edgeWeight e = 1 :=
    Finset.prod_eq_one fun e he ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at he
      rw [D.edgeWeight_of_notMem he.1 he.2, zpow_zero]
  have hgreen : ∏ e ∈ D.greenEdges, X e ^ D.edgeWeight e = ∏ e ∈ D.greenEdges, X e :=
    Finset.prod_congr rfl fun e he ↦ by rw [D.edgeWeight_of_mem_green he, zpow_one]
  have horange :
      (∏ e ∈ D.orangeEdges, X e ^ D.edgeWeight e) * (∏ e ∈ D.orangeEdges, X e) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun e he ↦ by
      rw [D.edgeWeight_of_mem_orange he, zpow_neg_one, inv_mul_cancel₀ (hX e)]
  rw [hout, one_mul, Finset.prod_union D.disjoint_edges, hgreen, mul_assoc, horange, mul_one]

end ColoredChordDiagram

/-- The quadrilateral two-colored chord diagram on four distinct vertices `i₁, i₂, i₃, i₄`:
green edges `{(i₁, i₂), (i₃, i₄)}` and orange edges `{(i₁, i₃), (i₂, i₄)}`. -/
def quadDiagram {n : ℕ} (i₁ i₂ i₃ i₄ : Fin n) (h : [i₁, i₂, i₃, i₄].Nodup) :
    ColoredChordDiagram n where
  vertices := {i₁, i₂, i₃, i₄}
  greenEdges := {PolygonChord.mk i₁ i₂ (by grind), PolygonChord.mk i₃ i₄ (by grind)}
  orangeEdges := {PolygonChord.mk i₁ i₃ (by grind), PolygonChord.mk i₂ i₄ (by grind)}
  disjoint_edges := by
    rw [Finset.disjoint_left]
    intro e hg ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg ho
    rcases hg with rfl | rfl <;> rcases ho with heq | heq <;>
      rw [PolygonChord.mk_eq_mk_iff] at heq <;>
      grind
  green_subset := by
    intro e he v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      rw [PolygonChord.mem_mk_iff] at hv <;>
      rcases hv with rfl | rfl <;> simp
  orange_subset := by
    intro e he v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      rw [PolygonChord.mem_mk_iff] at hv <;>
      rcases hv with rfl | rfl <;> simp

@[simp]
theorem quadDiagram_vertices {n : ℕ} {i₁ i₂ i₃ i₄ : Fin n} (h : [i₁, i₂, i₃, i₄].Nodup) :
    (quadDiagram i₁ i₂ i₃ i₄ h).vertices = {i₁, i₂, i₃, i₄} := by rfl

@[simp]
theorem quadDiagram_greenEdges {n : ℕ} {i₁ i₂ i₃ i₄ : Fin n} (h : [i₁, i₂, i₃, i₄].Nodup) :
    (quadDiagram i₁ i₂ i₃ i₄ h).greenEdges =
      {PolygonChord.mk i₁ i₂ (by grind), PolygonChord.mk i₃ i₄ (by grind)} := by rfl

@[simp]
theorem quadDiagram_orangeEdges {n : ℕ} {i₁ i₂ i₃ i₄ : Fin n} (h : [i₁, i₂, i₃, i₄].Nodup) :
    (quadDiagram i₁ i₂ i₃ i₄ h).orangeEdges =
      {PolygonChord.mk i₁ i₃ (by grind), PolygonChord.mk i₂ i₄ (by grind)} := by rfl

@[simp]
theorem quadDiagram_crossRatio {n : ℕ} {K : Type*} [Field K] {i₁ i₂ i₃ i₄ : Fin n}
    (h : [i₁, i₂, i₃, i₄].Nodup) (X : PolygonChord n → K) :
    (quadDiagram i₁ i₂ i₃ i₄ h).crossRatio X =
      (X (PolygonChord.mk i₁ i₂ (by grind)) * X (PolygonChord.mk i₃ i₄ (by grind))) /
      (X (PolygonChord.mk i₁ i₃ (by grind)) * X (PolygonChord.mk i₂ i₄ (by grind))) := by
  have hne_g : PolygonChord.mk i₁ i₂ (by grind) ≠ PolygonChord.mk i₃ i₄ (by grind) := by
    rw [ne_eq, PolygonChord.mk_eq_mk_iff]; grind
  have hne_o : PolygonChord.mk i₁ i₃ (by grind) ≠ PolygonChord.mk i₂ i₄ (by grind) := by
    rw [ne_eq, PolygonChord.mk_eq_mk_iff]; grind
  rw [ColoredChordDiagram.crossRatio_def, quadDiagram_greenEdges, quadDiagram_orangeEdges,
    Finset.prod_pair hne_g, Finset.prod_pair hne_o]

/-- The pentagon two-colored chord diagram on five distinct vertices `j₁, j₂, j₃, j₄, j₅`:
green edges `{(j₁, j₂), (j₂, j₃), (j₄, j₅)}` and orange edges `{(j₁, j₃), (j₂, j₄), (j₂, j₅)}`. -/
def pentDiagram {n : ℕ} (j₁ j₂ j₃ j₄ j₅ : Fin n) (h : [j₁, j₂, j₃, j₄, j₅].Nodup) :
    ColoredChordDiagram n where
  vertices := {j₁, j₂, j₃, j₄, j₅}
  greenEdges :=
    {PolygonChord.mk j₁ j₂ (by grind),
     PolygonChord.mk j₂ j₃ (by grind),
     PolygonChord.mk j₄ j₅ (by grind)}
  orangeEdges :=
    {PolygonChord.mk j₁ j₃ (by grind),
     PolygonChord.mk j₂ j₄ (by grind),
     PolygonChord.mk j₂ j₅ (by grind)}
  disjoint_edges := by
    rw [Finset.disjoint_left]
    intro e hg ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg ho
    rcases hg with rfl | rfl | rfl <;> rcases ho with heq | heq | heq <;>
      rw [PolygonChord.mk_eq_mk_iff] at heq <;>
      grind
  green_subset := by
    intro e he v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      rw [PolygonChord.mem_mk_iff] at hv <;>
      rcases hv with rfl | rfl <;> simp
  orange_subset := by
    intro e he v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      rw [PolygonChord.mem_mk_iff] at hv <;>
      rcases hv with rfl | rfl <;> simp

@[simp]
theorem pentDiagram_vertices {n : ℕ} {j₁ j₂ j₃ j₄ j₅ : Fin n}
    (h : [j₁, j₂, j₃, j₄, j₅].Nodup) :
    (pentDiagram j₁ j₂ j₃ j₄ j₅ h).vertices = {j₁, j₂, j₃, j₄, j₅} := by rfl

@[simp]
theorem pentDiagram_greenEdges {n : ℕ} {j₁ j₂ j₃ j₄ j₅ : Fin n}
    (h : [j₁, j₂, j₃, j₄, j₅].Nodup) :
    (pentDiagram j₁ j₂ j₃ j₄ j₅ h).greenEdges =
      {PolygonChord.mk j₁ j₂ (by grind),
       PolygonChord.mk j₂ j₃ (by grind),
       PolygonChord.mk j₄ j₅ (by grind)} := by rfl

@[simp]
theorem pentDiagram_orangeEdges {n : ℕ} {j₁ j₂ j₃ j₄ j₅ : Fin n}
    (h : [j₁, j₂, j₃, j₄, j₅].Nodup) :
    (pentDiagram j₁ j₂ j₃ j₄ j₅ h).orangeEdges =
      {PolygonChord.mk j₁ j₃ (by grind),
       PolygonChord.mk j₂ j₄ (by grind),
       PolygonChord.mk j₂ j₅ (by grind)} := by rfl

@[simp]
theorem pentDiagram_crossRatio {n : ℕ} {K : Type*} [Field K] {j₁ j₂ j₃ j₄ j₅ : Fin n}
    (h : [j₁, j₂, j₃, j₄, j₅].Nodup) (X : PolygonChord n → K) :
    (pentDiagram j₁ j₂ j₃ j₄ j₅ h).crossRatio X =
      (X (PolygonChord.mk j₁ j₂ (by grind)) *
        X (PolygonChord.mk j₂ j₃ (by grind)) *
        X (PolygonChord.mk j₄ j₅ (by grind))) /
      (X (PolygonChord.mk j₁ j₃ (by grind)) *
        X (PolygonChord.mk j₂ j₄ (by grind)) *
        X (PolygonChord.mk j₂ j₅ (by grind))) := by
  have hg12 : PolygonChord.mk j₁ j₂ (by grind) ≠ PolygonChord.mk j₂ j₃ (by grind) := by
    rw [ne_eq, PolygonChord.mk_eq_mk_iff]; grind
  have hg13 : PolygonChord.mk j₁ j₂ (by grind) ≠ PolygonChord.mk j₄ j₅ (by grind) := by
    rw [ne_eq, PolygonChord.mk_eq_mk_iff]; grind
  have hg23 : PolygonChord.mk j₂ j₃ (by grind) ≠ PolygonChord.mk j₄ j₅ (by grind) := by
    rw [ne_eq, PolygonChord.mk_eq_mk_iff]; grind
  have ho12 : PolygonChord.mk j₁ j₃ (by grind) ≠ PolygonChord.mk j₂ j₄ (by grind) := by
    rw [ne_eq, PolygonChord.mk_eq_mk_iff]; grind
  have ho13 : PolygonChord.mk j₁ j₃ (by grind) ≠ PolygonChord.mk j₂ j₅ (by grind) := by
    rw [ne_eq, PolygonChord.mk_eq_mk_iff]; grind
  have ho23 : PolygonChord.mk j₂ j₄ (by grind) ≠ PolygonChord.mk j₂ j₅ (by grind) := by
    rw [ne_eq, PolygonChord.mk_eq_mk_iff]; grind
  rw [ColoredChordDiagram.crossRatio_def, pentDiagram_greenEdges, pentDiagram_orangeEdges]
  rw [Finset.prod_insert (by simp [hg12, hg13]), Finset.prod_pair hg23]
  rw [Finset.prod_insert (by simp [ho12, ho13]), Finset.prod_pair ho23]
  ring

/-- For `n ≥ 3`, every diagonal entry of the squared adjacency matrix of `cycleGraph n`
equals `2`. -/
theorem cycleGraph_adjMatrix_sq_diag {n : ℕ} (hn : 3 ≤ n) (l : Fin n) :
    (((cycleGraph n).adjMatrix ℤ) ^ 2) l l = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_two, SimpleGraph.adjMatrix_mul_self_apply_self, cycleGraph_degree_three_le]
  norm_cast

/-! ### 5. Non-Degenerate Witnesses -/

/-- Non-degenerate pentagon (`n = 5`) witness for an inscribed basis triangle with
`5` basis chords, `2` spoke chords, and `5` non-basis chords. -/
theorem exists_nondegenerate_basisTriangle_five :
    ∃ t : BasisTriangle 5,
      t.vertices.card = 3 ∧ t.spokeChords.card = 2 ∧
      t.basisChords.card = 5 ∧ t.nonBasisChords.card = 5 := by
  refine ⟨⟨0, 1, 2, by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · exact BasisTriangle.card_vertices _
  · exact BasisTriangle.card_spokeChords _
  · exact BasisTriangle.card_basisChords _
  · exact BasisTriangle.card_nonBasisChords _

/-- Non-degenerate pentagon (`n = 5`) witness for quadrilateral and pentagon two-colored chord
diagrams with symmetric signed adjacency matrices. -/
theorem exists_nondegenerate_coloredDiagrams_five :
    ∃ (Q P : ColoredChordDiagram 5),
      Q.greenEdges.card = 2 ∧ Q.orangeEdges.card = 2 ∧
      P.greenEdges.card = 3 ∧ P.orangeEdges.card = 3 ∧
      Q.signedAdjMatrixᵀ = Q.signedAdjMatrix ∧
      P.signedAdjMatrixᵀ = P.signedAdjMatrix := by
  let Q := quadDiagram (0 : Fin 5) 1 2 3 (by decide)
  let P := pentDiagram (0 : Fin 5) 1 2 3 4 (by decide)
  refine ⟨Q, P, ?_, ?_, ?_, ?_, Q.signedAdjMatrix_transpose, P.signedAdjMatrix_transpose⟩
  · simp [Q]
  · simp [Q]
  · simp [P]
  · simp [P]

end SimpleGraph
