module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Constructive Euclidean Polygon Gluings

Constructive polygonal presentation of translation and half-translation surfaces (of finite or
infinite topological type) obtained by gluing an at most countable collection of compact simply
connected planar polygons in `ℂ` along paired boundary segments via translations or point
reflections.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.EuclideanPolygonGluing`: countable system of compact simply connected planar
  polygons in `ℂ` with a fixed-point-free involutive boundary-segment pairing by translations
  (`sideFlip = false`) or point reflections (`sideFlip = true`).
* `PaperLib.Dynamics.EuclideanPolygonGluing.IsPureTranslation`: pure translation gluing predicate
  (`∀ e, G.sideFlip e = false`).
* `PaperLib.Dynamics.EuclideanPolygonGluing.HasSimplePolygonalPieces`: simple closed `n + 3`-gon
  boundary cycle predicate on every polygonal piece.
* `PaperLib.Dynamics.EuclideanPolygonGluing.DisjointPieces`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.SideRel`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.gluingSetoid`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.FullQuotient`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.quotMk`: disjoint union of polygonal pieces, boundary
  identification relation, induced setoid, quotient space, and canonical quotient projection.
* `PaperLib.Dynamics.EuclideanPolygonGluing.vertexPieceSet`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.vertexQuotientSet`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.infiniteDegreeVertexSet`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.ConstructiveCarrier`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.VertexFreeCarrier`: vertex loci and surface carriers
  obtained by removing infinite-degree vertices or all vertex orbits.
* `PaperLib.Dynamics.EuclideanPolygonGluing.EdgeAdj`: combinatorial edge-pairing adjacency on
  polygon indices.

## Main results

* `PaperLib.Dynamics.EuclideanPolygonGluing.isPureTranslation_iff`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.hasSimplePolygonalPieces_iff`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.sideRel_iff`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.quotMk_eq_iff`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.mem_vertexPieceSet_iff`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.mem_vertexQuotientSet_iff`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.mem_infiniteDegreeVertexSet_iff`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.edgeAdj_iff`: characterization equivalences.
* `PaperLib.Dynamics.EuclideanPolygonGluing.sideRel_symm`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.edgeAdj_symm`: symmetry of `SideRel` and `EdgeAdj`.
* `PaperLib.Dynamics.EuclideanPolygonGluing.pairedSide_sub_eq`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.pairedSide_add_eq`: translation and point-reflection
  identities along paired boundary segments.
* `PaperLib.Dynamics.EuclideanPolygonGluing.continuous_quotMk`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.quotMk_eq_of_sideRel`,
  `PaperLib.Dynamics.EuclideanPolygonGluing.quotMk_interior_not_mem_vertexQuotientSet`:
  quotient continuity, boundary identification, and exclusion of polygon interiors from the vertex
  locus.
* `PaperLib.Dynamics.EuclideanPolygonGluing.preconnected_of_edgeChain_and_converse`: combinatorial
  edge-chain connectivity implies preconnectedness of the full glued quotient, and preconnectedness
  of the vertex-free carrier implies combinatorial edge-chain connectivity.

## References

* A. Zorich, "Flat Surfaces", in *Frontiers in Number Theory, Physics, and Geometry I*,
  Springer, 2006, 437–583, DOI `10.1007/978-3-540-31347-2_13`.
-/

public section

open Set

universe u v

namespace PaperLib.Dynamics

/-- Countable system of compact simply connected planar polygons in `ℂ` with a fixed-point-free
involutive pairing of boundary segments by translations (`false`) or point reflections (`true`). -/
structure EuclideanPolygonGluing where
  /-- Index type of polygonal pieces. -/
  Idx : Type u
  /-- Countability instance on the polygonal piece index type `Idx`. -/
  countable_idx : Countable Idx
  /-- Boundary side index type of piece `i`. -/
  Side : Idx → Type v
  /-- Finite side index instance on each piece `i`. -/
  fintypeSide : ∀ i, Fintype (Side i)
  /-- Underlying compact planar polygon `P_i ⊆ ℂ`. -/
  polygon : Idx → Set ℂ
  /-- Compactness of every polygonal piece `polygon i`. -/
  isCompact_polygon : ∀ i, IsCompact (polygon i)
  /-- Simple connectedness of every polygonal piece `polygon i`. -/
  simplyConnected_polygon : ∀ i, SimplyConnectedSpace (polygon i)
  /-- Nonemptiness of the topological interior of every polygonal piece `polygon i`. -/
  interior_nonempty : ∀ i, (interior (polygon i)).Nonempty
  /-- Initial endpoint in `ℂ` of side `s` of piece `i`. -/
  sideStart : ∀ i, Side i → ℂ
  /-- Terminal endpoint in `ℂ` of side `s` of piece `i`. -/
  sideEnd : ∀ i, Side i → ℂ
  /-- Non-degeneracy of boundary segments: distinct initial and terminal endpoints. -/
  side_ne : ∀ i s, sideStart i s ≠ sideEnd i s
  /-- The topological frontier of `polygon i` equals the union of its boundary segments. -/
  frontier_eq_sides :
    ∀ i, frontier (polygon i) = ⋃ s : Side i, segment ℝ (sideStart i s) (sideEnd i s)
  /-- Containment of every boundary segment `[sideStart i s, sideEnd i s]` in `polygon i`. -/
  segment_subset_polygon : ∀ i s, segment ℝ (sideStart i s) (sideEnd i s) ⊆ polygon i
  /-- Fixed-point-free boundary-side pairing involution. -/
  pair : (Σ i, Side i) ≃ (Σ i, Side i)
  /-- Involutivity of the boundary-side pairing `pair`. -/
  pair_involutive : Function.Involutive pair
  /-- Fixed-point-freeness of the boundary-side pairing: `pair e ≠ e`. -/
  pair_ne : ∀ e, pair e ≠ e
  /-- Gluing orientation flag (`false` for translation, `true` for point reflection). -/
  sideFlip : (Σ i, Side i) → Bool
  /-- Invariance of the gluing orientation flag `sideFlip` under `pair`. -/
  sideFlip_pair : ∀ e, sideFlip (pair e) = sideFlip e
  /-- Side-vector compatibility: paired sides have opposite vectors for translations (`false`) and
  equal vectors for point reflections (`true`). -/
  side_vec_compat :
    ∀ e : Σ i, Side i,
      sideEnd (pair e).1 (pair e).2 - sideStart (pair e).1 (pair e).2 =
        (if sideFlip e then (1 : ℂ) else -1) * (sideEnd e.1 e.2 - sideStart e.1 e.2)

attribute [instance] EuclideanPolygonGluing.countable_idx EuclideanPolygonGluing.fintypeSide
  EuclideanPolygonGluing.simplyConnected_polygon

namespace EuclideanPolygonGluing

/-- Pure translation polygon gluing: every paired edge uses a translation (`sideFlip e = false`). -/
def IsPureTranslation (G : EuclideanPolygonGluing.{u, v}) : Prop := ∀ e, G.sideFlip e = false

/-- Characterization of pure translation polygon gluings: `G.IsPureTranslation` holds if and only
if `G.sideFlip e = false` for every boundary side `e`. -/
theorem isPureTranslation_iff (G : EuclideanPolygonGluing.{u, v}) :
    G.IsPureTranslation ↔ ∀ e, G.sideFlip e = false := Iff.rfl

/-- Every piece `G.polygon i` is a simple Euclidean polygon in `ℂ` whose boundary sides form a
simple closed polygonal cycle of `n + 3` distinct vertices. -/
def HasSimplePolygonalPieces (G : EuclideanPolygonGluing.{u, v}) : Prop :=
  ∀ i : G.Idx, ∃ (n : ℕ) (e : Fin (n + 3) ≃ G.Side i) (v : Fin (n + 3) → ℂ),
    Function.Injective v ∧
    (∀ k : Fin (n + 3), G.sideStart i (e k) = v k ∧ G.sideEnd i (e k) = v (k + 1)) ∧
    ∀ k l : Fin (n + 3), k ≠ l →
      if l = k + 1 then
        segment ℝ (v k) (v (k + 1)) ∩ segment ℝ (v l) (v (l + 1)) = {v (k + 1)}
      else if k = l + 1 then
        segment ℝ (v k) (v (k + 1)) ∩ segment ℝ (v l) (v (l + 1)) = {v k}
      else Disjoint (segment ℝ (v k) (v (k + 1))) (segment ℝ (v l) (v (l + 1)))

/-- Characterization of `HasSimplePolygonalPieces` in terms of an injective boundary vertex cycle
of `n + 3` vertices on each polygonal piece. -/
theorem hasSimplePolygonalPieces_iff (G : EuclideanPolygonGluing.{u, v}) :
    G.HasSimplePolygonalPieces ↔
      ∀ i : G.Idx, ∃ (n : ℕ) (e : Fin (n + 3) ≃ G.Side i) (v : Fin (n + 3) → ℂ),
        Function.Injective v ∧
        (∀ k : Fin (n + 3), G.sideStart i (e k) = v k ∧ G.sideEnd i (e k) = v (k + 1)) ∧
        ∀ k l : Fin (n + 3), k ≠ l →
          if l = k + 1 then
            segment ℝ (v k) (v (k + 1)) ∩ segment ℝ (v l) (v (l + 1)) = {v (k + 1)}
          else if k = l + 1 then
            segment ℝ (v k) (v (k + 1)) ∩ segment ℝ (v l) (v (l + 1)) = {v k}
          else Disjoint (segment ℝ (v k) (v (k + 1))) (segment ℝ (v l) (v (l + 1))) :=
  Iff.rfl

/-- Disjoint union of the polygonal pieces of `G`. -/
abbrev DisjointPieces (G : EuclideanPolygonGluing.{u, v}) : Type u := Σ i : G.Idx, G.polygon i

/-- Elementary boundary-identification relation between points along paired sides `e` and
`G.pair e`: identifies `(1 - t) • a_e + t • b_e` with `(1 - t) • b_{σ(e)} + t • a_{σ(e)}` for
`t ∈ [0, 1]`, giving a translation when `G.sideFlip e = false` and a point reflection when
`G.sideFlip e = true`. -/
def SideRel (G : EuclideanPolygonGluing.{u, v}) (p q : G.DisjointPieces) : Prop :=
  ∃ (e : Σ i, G.Side i) (t : ℝ),
    0 ≤ t ∧ t ≤ 1 ∧ p.1 = e.1 ∧
      (p.2 : ℂ) = (1 - t) • G.sideStart e.1 e.2 + t • G.sideEnd e.1 e.2 ∧
      q.1 = (G.pair e).1 ∧
      (q.2 : ℂ) =
        (1 - t) • G.sideEnd (G.pair e).1 (G.pair e).2 +
          t • G.sideStart (G.pair e).1 (G.pair e).2

/-- Characterization of the elementary boundary-identification relation `G.SideRel`. -/
theorem sideRel_iff (G : EuclideanPolygonGluing.{u, v}) (p q : G.DisjointPieces) :
    G.SideRel p q ↔
      ∃ (e : Σ i, G.Side i) (t : ℝ),
        0 ≤ t ∧ t ≤ 1 ∧ p.1 = e.1 ∧
          (p.2 : ℂ) = (1 - t) • G.sideStart e.1 e.2 + t • G.sideEnd e.1 e.2 ∧
          q.1 = (G.pair e).1 ∧
          (q.2 : ℂ) =
            (1 - t) • G.sideEnd (G.pair e).1 (G.pair e).2 +
              t • G.sideStart (G.pair e).1 (G.pair e).2 :=
  Iff.rfl

/-- Symmetry of the elementary boundary-identification relation `G.SideRel`. -/
theorem sideRel_symm (G : EuclideanPolygonGluing.{u, v}) {p q : G.DisjointPieces}
    (h : G.SideRel p q) : G.SideRel q p := by
  obtain ⟨e, t, ht0, ht1, hp1, hp2, hq1, hq2⟩ := h
  refine ⟨G.pair e, 1 - t, sub_nonneg.mpr ht1, sub_le_self 1 ht0, hq1, ?_, ?_, ?_⟩
  · rw [hq2, sub_sub_cancel, add_comm]
  · exact hp1.trans (congrArg Sigma.fst (G.pair_involutive e)).symm
  · rw [G.pair_involutive e, sub_sub_cancel, hp2, add_comm]

/-- Translation identity on paired boundary segments: when `G.sideFlip e = false`, identifying
`p(t) = (1 - t) • a_e + t • b_e` with `q(t) = (1 - t) • b_{σ(e)} + t • a_{σ(e)}` gives the
constant translation `q(t) - p(t) = b_{σ(e)} - a_e`. -/
theorem pairedSide_sub_eq (G : EuclideanPolygonGluing.{u, v}) {e : Σ i, G.Side i}
    (hf : G.sideFlip e = false) (t : ℝ) :
    ((1 - t) • G.sideEnd (G.pair e).1 (G.pair e).2 +
      t • G.sideStart (G.pair e).1 (G.pair e).2) -
      ((1 - t) • G.sideStart e.1 e.2 + t • G.sideEnd e.1 e.2) =
    G.sideEnd (G.pair e).1 (G.pair e).2 - G.sideStart e.1 e.2 := by
  have hcompat := G.side_vec_compat e
  simp only [hf, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hcompat
  have hswap :
      G.sideStart (G.pair e).1 (G.pair e).2 - G.sideEnd e.1 e.2 =
        G.sideEnd (G.pair e).1 (G.pair e).2 - G.sideStart e.1 e.2 := by
    rw [sub_eq_sub_iff_add_eq_add]
    rw [neg_sub, sub_eq_sub_iff_add_eq_add] at hcompat
    simpa [add_comm] using hcompat.symm
  calc
    ((1 - t) • G.sideEnd (G.pair e).1 (G.pair e).2 +
        t • G.sideStart (G.pair e).1 (G.pair e).2) -
        ((1 - t) • G.sideStart e.1 e.2 + t • G.sideEnd e.1 e.2)
      = (1 - t) • (G.sideEnd (G.pair e).1 (G.pair e).2 - G.sideStart e.1 e.2) +
          t • (G.sideStart (G.pair e).1 (G.pair e).2 - G.sideEnd e.1 e.2) := by
        simp only [smul_sub]; abel
    _ = ((1 - t) + t) • (G.sideEnd (G.pair e).1 (G.pair e).2 - G.sideStart e.1 e.2) := by
        rw [hswap, ← add_smul]
    _ = G.sideEnd (G.pair e).1 (G.pair e).2 - G.sideStart e.1 e.2 := by
        rw [sub_add_cancel, one_smul]

/-- Point-reflection identity on paired boundary segments: when `G.sideFlip e = true`, identifying
`p(t) = (1 - t) • a_e + t • b_e` with `q(t) = (1 - t) • b_{σ(e)} + t • a_{σ(e)}` satisfies
`p(t) + q(t) = a_e + b_{σ(e)}`, i.e., `q(t) = (a_e + b_{σ(e)}) - p(t)`. -/
theorem pairedSide_add_eq (G : EuclideanPolygonGluing.{u, v}) {e : Σ i, G.Side i}
    (hf : G.sideFlip e = true) (t : ℝ) :
    ((1 - t) • G.sideStart e.1 e.2 + t • G.sideEnd e.1 e.2) +
      ((1 - t) • G.sideEnd (G.pair e).1 (G.pair e).2 +
        t • G.sideStart (G.pair e).1 (G.pair e).2) =
    G.sideStart e.1 e.2 + G.sideEnd (G.pair e).1 (G.pair e).2 := by
  have hcompat := G.side_vec_compat e
  simp only [hf, ↓reduceIte, one_mul, sub_eq_sub_iff_add_eq_add] at hcompat
  have hswap :
      G.sideEnd e.1 e.2 + G.sideStart (G.pair e).1 (G.pair e).2 =
        G.sideStart e.1 e.2 + G.sideEnd (G.pair e).1 (G.pair e).2 := by
    simpa [add_comm] using hcompat.symm
  calc
    ((1 - t) • G.sideStart e.1 e.2 + t • G.sideEnd e.1 e.2) +
        ((1 - t) • G.sideEnd (G.pair e).1 (G.pair e).2 +
          t • G.sideStart (G.pair e).1 (G.pair e).2)
      = (1 - t) • (G.sideStart e.1 e.2 + G.sideEnd (G.pair e).1 (G.pair e).2) +
          t • (G.sideEnd e.1 e.2 + G.sideStart (G.pair e).1 (G.pair e).2) := by
        simp only [smul_add]; abel
    _ = ((1 - t) + t) • (G.sideStart e.1 e.2 + G.sideEnd (G.pair e).1 (G.pair e).2) := by
        rw [hswap, ← add_smul]
    _ = G.sideStart e.1 e.2 + G.sideEnd (G.pair e).1 (G.pair e).2 := by
        rw [sub_add_cancel, one_smul]

/-- Equivalence relation generated by `G.SideRel` on the disjoint union of polygons. -/
@[expose] def gluingSetoid (G : EuclideanPolygonGluing.{u, v}) : Setoid G.DisjointPieces :=
  Relation.EqvGen.setoid G.SideRel

/-- Full topological quotient `⊔_{P ∈ P} P / ~` before removing infinite-degree vertices. -/
abbrev FullQuotient (G : EuclideanPolygonGluing.{u, v}) : Type u := Quotient G.gluingSetoid

/-- Canonical quotient map `π : ⊔ P → (⊔ P) / ~`. -/
@[expose] def quotMk (G : EuclideanPolygonGluing.{u, v}) : G.DisjointPieces → G.FullQuotient :=
  Quotient.mk G.gluingSetoid

/-- Continuity of the canonical quotient projection `G.quotMk`. -/
@[fun_prop]
theorem continuous_quotMk (G : EuclideanPolygonGluing.{u, v}) : Continuous G.quotMk :=
  continuous_quotient_mk'

/-- Points related by `G.SideRel` have the same image under `G.quotMk`. -/
theorem quotMk_eq_of_sideRel (G : EuclideanPolygonGluing.{u, v}) {p q : G.DisjointPieces}
    (h : G.SideRel p q) : G.quotMk p = G.quotMk q :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

/-- Two points in `G.DisjointPieces` have the same image in `G.FullQuotient` if and only if they
are related by the equivalence relation generated by `G.SideRel`. -/
theorem quotMk_eq_iff (G : EuclideanPolygonGluing.{u, v}) (p q : G.DisjointPieces) :
    G.quotMk p = G.quotMk q ↔ Relation.EqvGen G.SideRel p q :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- Set of vertex points in `G.DisjointPieces` (endpoints of boundary segments). -/
def vertexPieceSet (G : EuclideanPolygonGluing.{u, v}) : Set G.DisjointPieces :=
  {p | ∃ s : G.Side p.1, (p.2 : ℂ) = G.sideStart p.1 s ∨ (p.2 : ℂ) = G.sideEnd p.1 s}

/-- Membership characterization for `G.vertexPieceSet`. -/
theorem mem_vertexPieceSet_iff (G : EuclideanPolygonGluing.{u, v}) (p : G.DisjointPieces) :
    p ∈ G.vertexPieceSet ↔
      ∃ s : G.Side p.1, (p.2 : ℂ) = G.sideStart p.1 s ∨ (p.2 : ℂ) = G.sideEnd p.1 s :=
  Iff.rfl

/-- Quotient image of all polygon vertices in `G.FullQuotient`. -/
def vertexQuotientSet (G : EuclideanPolygonGluing.{u, v}) : Set G.FullQuotient :=
  G.quotMk '' G.vertexPieceSet

/-- Membership characterization for `G.vertexQuotientSet`. -/
theorem mem_vertexQuotientSet_iff (G : EuclideanPolygonGluing.{u, v}) (q : G.FullQuotient) :
    q ∈ G.vertexQuotientSet ↔ ∃ p ∈ G.vertexPieceSet, G.quotMk p = q :=
  Iff.rfl

/-- Infinite-degree vertex locus in `G.FullQuotient`: vertex classes with infinite `π`-fiber. -/
def infiniteDegreeVertexSet (G : EuclideanPolygonGluing.{u, v}) : Set G.FullQuotient :=
  {q ∈ G.vertexQuotientSet | Infinite (G.quotMk ⁻¹' {q})}

/-- Membership characterization for `G.infiniteDegreeVertexSet`. -/
theorem mem_infiniteDegreeVertexSet_iff (G : EuclideanPolygonGluing.{u, v}) (q : G.FullQuotient) :
    q ∈ G.infiniteDegreeVertexSet ↔ q ∈ G.vertexQuotientSet ∧ Infinite (G.quotMk ⁻¹' {q}) :=
  Iff.rfl

/-- Constructive surface carrier `(⊔ P / ~) \ V_∞` with infinite-degree vertices removed. -/
abbrev ConstructiveCarrier (G : EuclideanPolygonGluing.{u, v}) : Type u :=
  ↑(Set.univ \ G.infiniteDegreeVertexSet)

/-- Vertex-complement carrier `(⊔ P / ~) \ V` consisting of polygon interiors and open paired
edges. -/
abbrev VertexFreeCarrier (G : EuclideanPolygonGluing.{u, v}) : Type u :=
  ↑(Set.univ \ G.vertexQuotientSet)

/-- Combinatorial edge-pairing adjacency relation on polygon indices `G.Idx`. -/
def EdgeAdj (G : EuclideanPolygonGluing.{u, v}) (i j : G.Idx) : Prop :=
  ∃ s : G.Side i, (G.pair ⟨i, s⟩).1 = j

/-- Characterization of combinatorial edge-pairing adjacency `G.EdgeAdj i j`. -/
theorem edgeAdj_iff (G : EuclideanPolygonGluing.{u, v}) (i j : G.Idx) :
    G.EdgeAdj i j ↔ ∃ s : G.Side i, (G.pair ⟨i, s⟩).1 = j := Iff.rfl

/-- Symmetry of combinatorial edge-pairing adjacency `G.EdgeAdj`. -/
theorem edgeAdj_symm (G : EuclideanPolygonGluing.{u, v}) {i j : G.Idx} (h : G.EdgeAdj i j) :
    G.EdgeAdj j i := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨(G.pair ⟨i, s⟩).2, congrArg Sigma.fst (G.pair_involutive ⟨i, s⟩)⟩

/-- Any interior point `z ∈ interior (G.polygon k)` has quotient image outside
`G.vertexQuotientSet`. -/
theorem quotMk_interior_not_mem_vertexQuotientSet (G : EuclideanPolygonGluing.{u, v})
    (k : G.Idx) {z : ℂ} (hz : z ∈ interior (G.polygon k)) :
    G.quotMk ⟨k, ⟨z, interior_subset hz⟩⟩ ∉ G.vertexQuotientSet := by
  rintro ⟨p_vtx, hp_vtx, hq_eq⟩
  have hnot_fr : z ∉ frontier (G.polygon k) := fun h ↦ h.2 hz
  let p₀ : G.DisjointPieces := ⟨k, ⟨z, interior_subset hz⟩⟩
  have hnot_side : ∀ q, ¬ G.SideRel p₀ q := by
    rintro q ⟨e, t, ht0, ht1, hk, hz_eq, -, -⟩
    cases hk
    exact hnot_fr (G.frontier_eq_sides e.1 ▸ mem_iUnion.mpr
      ⟨e.2, ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, hz_eq.symm⟩⟩)
  have hiso {u v'} (huv : Relation.EqvGen G.SideRel u v') : u = p₀ ↔ v' = p₀ := huv.rec
    (fun _ _ hr ↦ ⟨fun h ↦ (hnot_side _ (h ▸ hr)).elim,
      fun h ↦ (hnot_side _ (G.sideRel_symm (h ▸ hr))).elim⟩)
    (fun _ ↦ .rfl) (fun _ _ _ h ↦ h.symm) (fun _ _ _ _ _ a b ↦ a.trans b)
  obtain rfl : p_vtx = p₀ := (hiso ((G.quotMk_eq_iff _ _).mp hq_eq)).mpr rfl
  obtain ⟨s, hs⟩ := (G.mem_vertexPieceSet_iff _).mp hp_vtx
  exact hnot_fr (G.frontier_eq_sides k ▸ mem_iUnion.mpr ⟨s,
    hs.elim (·.symm ▸ left_mem_segment ℝ _ _) (·.symm ▸ right_mem_segment ℝ _ _)⟩)

/-- Combinatorial edge-chain connectivity across polygon indices implies preconnectedness of the
glued quotient `G.FullQuotient`, and conversely preconnectedness of `G.VertexFreeCarrier` implies
edge-chain connectivity across `G.Idx`. -/
theorem preconnected_of_edgeChain_and_converse (G : EuclideanPolygonGluing.{u, v}) :
    ((∀ i j : G.Idx, Relation.ReflTransGen G.EdgeAdj i j) → PreconnectedSpace G.FullQuotient) ∧
      (PreconnectedSpace G.VertexFreeCarrier →
        ∀ i j : G.Idx, Relation.ReflTransGen G.EdgeAdj i j) := by
  refine ⟨fun hchain ↦ ⟨?_⟩, fun hpre i j ↦ Classical.byContradiction fun hnot ↦ ?_⟩
  · by_cases hne : Nonempty G.Idx
    · obtain ⟨i₀⟩ := hne
      let pieceImg (i : G.Idx) := Set.range fun x : G.polygon i ↦ G.quotMk ⟨i, x⟩
      have hpiece_pre : ∀ i, IsPreconnected (pieceImg i) := fun i ↦
        isPreconnected_range (G.continuous_quotMk.comp continuous_sigmaMk)
      have hadj_inter : ∀ {i j : G.Idx}, G.EdgeAdj i j → (pieceImg i ∩ pieceImg j).Nonempty := by
        rintro i j ⟨s, rfl⟩
        let e : Σ k, G.Side k := ⟨i, s⟩
        let m {k} (t : G.Side k) : ℂ :=
          (1 / 2 : ℝ) • G.sideStart k t + (1 / 2 : ℝ) • G.sideEnd k t
        have hm {k} (t : G.Side k) : m t ∈ G.polygon k :=
          G.segment_subset_polygon k t ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
        exact ⟨G.quotMk ⟨i, ⟨m s, hm s⟩⟩, ⟨⟨m s, hm s⟩, rfl⟩, ⟨⟨m (G.pair e).2, hm _⟩,
          (G.quotMk_eq_of_sideRel ⟨e, 1 / 2, by norm_num, by norm_num, rfl,
            by dsimp [m, e]; rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num], rfl,
            by dsimp [m]; rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, add_comm]⟩).symm⟩⟩
      have hconn_comp : ∀ j : G.Idx, ∃ C : Set G.FullQuotient,
          IsPreconnected C ∧ pieceImg i₀ ⊆ C ∧ pieceImg j ⊆ C := fun j ↦ by
        induction hchain i₀ j with
        | refl => exact ⟨pieceImg i₀, hpiece_pre i₀, Subset.rfl, Subset.rfl⟩
        | @tail b c _ hbc ih =>
          obtain ⟨C, hC_pre, hi₀C, hbC⟩ := ih
          exact ⟨C ∪ pieceImg c,
            hC_pre.union' ((hadj_inter hbc).mono (inter_subset_inter_left _ hbC)) (hpiece_pre c),
            hi₀C.trans subset_union_left, subset_union_right⟩
      choose C hC_pre hi₀C hjC using hconn_comp
      obtain ⟨z₀, hz₀⟩ := G.interior_nonempty i₀
      let q₀ : G.FullQuotient := G.quotMk ⟨i₀, ⟨z₀, interior_subset hz₀⟩⟩
      intro u v hu hv huv ⟨x, _, hxu⟩ ⟨y, _, hyv⟩
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hall : ∀ j : G.Idx, ¬ ((C j ∩ u).Nonempty ∧ (C j ∩ v).Nonempty) := fun j ⟨hCu, hCv⟩ ↦
        (hC_pre j u v hu hv ((subset_univ _).trans huv) hCu hCv).elim fun w hw ↦
          Set.eq_empty_iff_forall_notMem.mp hdisj w ⟨mem_univ w, hw.2⟩
      obtain ⟨⟨jx, x'⟩, rfl⟩ := Quotient.exists_rep x
      obtain ⟨⟨jy, y'⟩, rfl⟩ := Quotient.exists_rep y
      rcases huv (mem_univ q₀) with hq₀u | hq₀v
      · exact hall jy
          ⟨⟨q₀, hi₀C jy ⟨⟨z₀, interior_subset hz₀⟩, rfl⟩, hq₀u⟩, ⟨_, hjC jy ⟨y', rfl⟩, hyv⟩⟩
      · exact hall jx
          ⟨⟨_, hjC jx ⟨x', rfl⟩, hxu⟩, ⟨q₀, hi₀C jx ⟨⟨z₀, interior_subset hz₀⟩, rfl⟩, hq₀v⟩⟩
    · exact Set.Subsingleton.isPreconnected (fun x _ _ _ ↦ by
        obtain ⟨⟨i, _⟩, _⟩ := Quotient.exists_rep x
        exact False.elim (hne ⟨i⟩))
  · let S_idx : Set G.Idx := {k | Relation.ReflTransGen G.EdgeAdj i k}
    have hEqv_pres {p q : G.DisjointPieces} (heqv : Relation.EqvGen G.SideRel p q) :
        p.1 ∈ S_idx ↔ q.1 ∈ S_idx := heqv.rec (fun _ _ ⟨e, _, _, _, hp1, _, hq1, _⟩ ↦ by
      rw [hp1, hq1]; exact ⟨fun h ↦ h.tail ⟨e.2, rfl⟩, fun h ↦ h.tail (G.edgeAdj_symm ⟨e.2, rfl⟩)⟩)
      (fun _ ↦ .rfl) (fun _ _ _ h ↦ h.symm) (fun _ _ _ _ _ a b ↦ a.trans b)
    let f_full : G.FullQuotient → Prop :=
      Quotient.lift (fun p : G.DisjointPieces ↦ p.1 ∈ S_idx) (fun _ _ h ↦ propext (hEqv_pres h))
    let U : Set G.FullQuotient := {q | f_full q}
    let V : Set G.FullQuotient := {q | ¬ f_full q}
    have hopen (W : Set G.FullQuotient) (T : Set G.Idx)
        (hW : G.quotMk ⁻¹' W = ⋃ k ∈ T, Sigma.mk k '' Set.univ) : IsOpen W := by
      rw [isOpen_coinduced]; change IsOpen (G.quotMk ⁻¹' W); rw [hW]
      exact isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ isOpenMap_sigmaMk _ isOpen_univ
    obtain ⟨zi, hzi⟩ := G.interior_nonempty i
    obtain ⟨zj, hzj⟩ := G.interior_nonempty j
    exact (hpre.1 (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' V)
      ((hopen U S_idx (by ext ⟨k, x⟩; simp [U, f_full, quotMk])).preimage continuous_subtype_val)
      ((hopen V S_idxᶜ (by ext ⟨k, x⟩; simp [V, f_full, quotMk])).preimage continuous_subtype_val)
      (fun x _ ↦ em (f_full x.1))
      ⟨⟨G.quotMk ⟨i, ⟨zi, interior_subset hzi⟩⟩,
        ⟨trivial, G.quotMk_interior_not_mem_vertexQuotientSet i hzi⟩⟩, trivial, .refl⟩
      ⟨⟨G.quotMk ⟨j, ⟨zj, interior_subset hzj⟩⟩,
        ⟨trivial, G.quotMk_interior_not_mem_vertexQuotientSet j hzj⟩⟩, trivial, hnot⟩).elim
      fun _ ⟨_, hwU, hwV⟩ ↦ hwV hwU

end EuclideanPolygonGluing

private def unitSquareSet : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) 1 ∧ z.im ∈ Set.Icc (0 : ℝ) 1}

private def unitSquareVert : Fin 4 → ℂ := ![0, 1, 1 + Complex.I, Complex.I]

private lemma unitSquare_convex : Convex ℝ unitSquareSet := by
  intro x hx y hy a b ha hb _
  simp only [unitSquareSet, Set.mem_ofPred_eq, Set.mem_Icc, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im,
    Complex.mul_im, add_zero]
  exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
    ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩

private lemma unitSquare_eq_image :
    Complex.equivRealProdCLM.toHomeomorph.symm ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = unitSquareSet := by
  let eHomeo : (ℝ × ℝ) ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.symm
  ext z
  rw [eHomeo.image_eq_preimage_symm]
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, unitSquareSet, Set.mem_ofPred_eq,
    eHomeo, Homeomorph.symm_symm, ContinuousLinearEquiv.coe_toHomeomorph,
    Complex.equivRealProdCLM_apply]

private lemma unitSquare_isCompact : IsCompact unitSquareSet :=
  unitSquare_eq_image ▸
    Complex.equivRealProdCLM.toHomeomorph.symm.isCompact_image.mpr
      (isCompact_Icc.prod isCompact_Icc)

private lemma unitSquare_simplyConnected : SimplyConnectedSpace unitSquareSet :=
  @SimplyConnectedSpace.ofContractible _ _
    (unitSquare_convex.contractibleSpace ⟨0, by simp [unitSquareSet]⟩)

private lemma unitSquare_interior_eq :
    interior unitSquareSet =
      {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1} := by
  let eHomeo : (ℝ × ℝ) ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.symm
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  rw [← unitSquare_eq_image]
  change interior (eHomeo '' Q) = _
  rw [← eHomeo.image_interior Q, interior_prod_eq, interior_Icc, eHomeo.image_eq_preimage_symm]
  ext z
  simp [eHomeo]

private lemma unitSquare_interior_nonempty : (interior unitSquareSet).Nonempty := by
  refine ⟨1 / 2 + 1 / 2 * Complex.I, ?_⟩
  rw [unitSquare_interior_eq]
  norm_num

private lemma unitSquareVert_mem (k : Fin 4) : unitSquareVert k ∈ unitSquareSet := by
  fin_cases k <;> simp [unitSquareVert, unitSquareSet]

private lemma unitSquareVert_inj : Function.Injective unitSquareVert := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | exact absurd hab (by dsimp; simp [unitSquareVert, Complex.ext_iff])

private lemma unitSquare_segment_eq (k : Fin 4) :
    segment ℝ (unitSquareVert k) (unitSquareVert (k + 1)) =
      match k with
      | 0 => {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) 1 ∧ z.im = 0}
      | 1 => {z : ℂ | z.re = 1 ∧ z.im ∈ Set.Icc (0 : ℝ) 1}
      | 2 => {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) 1 ∧ z.im = 1}
      | 3 => {z : ℂ | z.re = 0 ∧ z.im ∈ Set.Icc (0 : ℝ) 1} := by
  ext z
  fin_cases k
  · constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨⟨by simp [unitSquareVert, Complex.real_smul, hb],
        by simp [unitSquareVert, Complex.real_smul]; linarith⟩,
        by simp [unitSquareVert, Complex.real_smul]⟩
    · rintro ⟨⟨hz0, hz1⟩, hzim⟩
      refine ⟨1 - z.re, z.re, by linarith, hz0, by linarith, ?_⟩
      apply Complex.ext <;> simp [unitSquareVert, hzim]
  · constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨by simp [unitSquareVert, Complex.real_smul]; linarith,
        by simp [unitSquareVert, Complex.real_smul, hb],
        by simp [unitSquareVert, Complex.real_smul]; linarith⟩
    · rintro ⟨hzre, hz0, hz1⟩
      refine ⟨1 - z.im, z.im, by linarith, hz0, by linarith, ?_⟩
      apply Complex.ext <;> simp [unitSquareVert, hzre]
  · constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨⟨by simp [unitSquareVert, Complex.real_smul, ha],
        by simp [unitSquareVert, Complex.real_smul]; linarith⟩,
        by simp [unitSquareVert, Complex.real_smul]; linarith⟩
    · rintro ⟨⟨hz0, hz1⟩, hzim⟩
      refine ⟨z.re, 1 - z.re, hz0, by linarith, by linarith, ?_⟩
      apply Complex.ext <;> simp [unitSquareVert, hzim]
  · constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨by simp [unitSquareVert, Complex.real_smul],
        by simp [unitSquareVert, Complex.real_smul, ha],
        by simp [unitSquareVert, Complex.real_smul]; linarith⟩
    · rintro ⟨hzre, hz0, hz1⟩
      refine ⟨z.im, 1 - z.im, hz0, by linarith, by linarith, ?_⟩
      apply Complex.ext <;> simp [unitSquareVert, hzre]

private lemma unitSquare_frontier_eq :
    frontier unitSquareSet =
      ⋃ s : Fin 4, segment ℝ (unitSquareVert s) (unitSquareVert (s + 1)) := by
  let eHomeo : (ℝ × ℝ) ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.symm
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  rw [← unitSquare_eq_image]
  change frontier (eHomeo '' Q) = _
  rw [← eHomeo.image_frontier Q, frontier_prod_eq,
    frontier_Icc (by norm_num : (0 : ℝ) ≤ 1), isClosed_Icc.closure_eq,
    eHomeo.image_eq_preimage_symm]
  ext z
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_iUnion, unitSquare_segment_eq, eHomeo,
    Complex.equivRealProdCLM.toHomeomorph.symm_symm]
  constructor
  · rintro (⟨hzre, hzim | hzim⟩ | ⟨hzre | hzre, hzim⟩)
    · exact ⟨0, hzre, hzim⟩
    · exact ⟨2, hzre, hzim⟩
    · exact ⟨3, hzre, hzim⟩
    · exact ⟨1, hzre, hzim⟩
  · rintro ⟨s, hs⟩
    fin_cases s
    · exact Or.inl ⟨hs.1, Or.inl hs.2⟩
    · exact Or.inr ⟨Or.inr hs.1, hs.2⟩
    · exact Or.inl ⟨hs.1, Or.inr hs.2⟩
    · exact Or.inr ⟨Or.inl hs.1, hs.2⟩

private lemma unitSquare_simpleCycle :
    ∃ (n : ℕ) (e : Fin (n + 3) ≃ Fin 4) (v : Fin (n + 3) → ℂ),
      Function.Injective v ∧
      (∀ k : Fin (n + 3), unitSquareVert (e k) = v k ∧ unitSquareVert (e k + 1) = v (k + 1)) ∧
      ∀ k l : Fin (n + 3), k ≠ l →
        if l = k + 1 then
          segment ℝ (v k) (v (k + 1)) ∩ segment ℝ (v l) (v (l + 1)) = {v (k + 1)}
        else if k = l + 1 then
          segment ℝ (v k) (v (k + 1)) ∩ segment ℝ (v l) (v (l + 1)) = {v k}
        else Disjoint (segment ℝ (v k) (v (k + 1))) (segment ℝ (v l) (v (l + 1))) := by
  refine ⟨1, Equiv.refl (Fin 4), unitSquareVert, unitSquareVert_inj, fun _ ↦ ⟨rfl, rfl⟩, ?_⟩
  change ∀ k l : Fin 4, k ≠ l →
    if l = k + 1 then
      segment ℝ (unitSquareVert k) (unitSquareVert (k + 1)) ∩
        segment ℝ (unitSquareVert l) (unitSquareVert (l + 1)) = {unitSquareVert (k + 1)}
    else if k = l + 1 then
      segment ℝ (unitSquareVert k) (unitSquareVert (k + 1)) ∩
        segment ℝ (unitSquareVert l) (unitSquareVert (l + 1)) = {unitSquareVert k}
    else Disjoint (segment ℝ (unitSquareVert k) (unitSquareVert (k + 1)))
      (segment ℝ (unitSquareVert l) (unitSquareVert (l + 1)))
  intro k l hkl
  fin_cases k <;> fin_cases l <;>
    first | exact (hkl rfl).elim | dsimp only [Fin.reduceAdd, Fin.reduceEq]
  all_goals split_ifs with h1 h2
  all_goals try exact absurd h1 (by decide)
  all_goals try exact absurd h2 (by decide)
  all_goals simp only [unitSquare_segment_eq]
  · ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨_, h0⟩, ⟨h1', _⟩⟩ ↦ Complex.ext (by simp [unitSquareVert, h1'])
      (by simp [unitSquareVert, h0]), fun h ↦ by subst h; simp [unitSquareVert]⟩
  · rw [Set.disjoint_left]; rintro z ⟨_, h0⟩ ⟨_, h1'⟩; linarith
  · ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨_, h0⟩, ⟨h1', _⟩⟩ ↦ Complex.ext (by simp [unitSquareVert, h1'])
      (by simp [unitSquareVert, h0]), fun h ↦ by subst h; simp [unitSquareVert]⟩
  · ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨h1', _⟩, ⟨_, h0⟩⟩ ↦ Complex.ext (by simp [unitSquareVert, h1'])
      (by simp [unitSquareVert, h0]), fun h ↦ by subst h; simp [unitSquareVert]⟩
  · ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨h1', _⟩, ⟨_, h0⟩⟩ ↦ Complex.ext (by simp [unitSquareVert, h1'])
      (by simp [unitSquareVert, h0]), fun h ↦ by subst h; simp [unitSquareVert]⟩
  · rw [Set.disjoint_left]; rintro z ⟨h1', _⟩ ⟨h0, _⟩; linarith
  · rw [Set.disjoint_left]; rintro z ⟨_, h1'⟩ ⟨_, h0⟩; linarith
  · ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨_, h1'⟩, ⟨h0, _⟩⟩ ↦ Complex.ext (by simp [unitSquareVert, h0])
      (by simp [unitSquareVert, h1']), fun h ↦ by subst h; simp [unitSquareVert]⟩
  · ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨_, h1'⟩, ⟨h0, _⟩⟩ ↦ Complex.ext (by simp [unitSquareVert, h0])
      (by simp [unitSquareVert, h1']), fun h ↦ by subst h; simp [unitSquareVert]⟩
  · ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨h0, _⟩, ⟨_, h1'⟩⟩ ↦ Complex.ext (by simp [unitSquareVert, h0])
      (by simp [unitSquareVert, h1']), fun h ↦ by subst h; simp [unitSquareVert]⟩
  · rw [Set.disjoint_left]; rintro z ⟨h0, _⟩ ⟨h1', _⟩; linarith
  · ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨h0, _⟩, ⟨_, h1'⟩⟩ ↦ Complex.ext (by simp [unitSquareVert, h0])
      (by simp [unitSquareVert, h1']), fun h ↦ by subst h; simp [unitSquareVert]⟩

example :
    ∃ G : EuclideanPolygonGluing.{0, 0},
      G.IsPureTranslation ∧
      G.HasSimplePolygonalPieces ∧
      PreconnectedSpace G.FullQuotient ∧
      Nonempty G.VertexFreeCarrier ∧
      Nonempty G.ConstructiveCarrier := by
  let G : EuclideanPolygonGluing.{0, 0} :=
    { Idx := Unit
      countable_idx := inferInstance
      Side := fun _ ↦ Fin 4
      fintypeSide := fun _ ↦ inferInstance
      polygon := fun _ ↦ unitSquareSet
      isCompact_polygon := fun _ ↦ unitSquare_isCompact
      simplyConnected_polygon := fun _ ↦ unitSquare_simplyConnected
      interior_nonempty := fun _ ↦ unitSquare_interior_nonempty
      sideStart := fun _ s ↦ unitSquareVert s
      sideEnd := fun _ s ↦ unitSquareVert (s + 1)
      side_ne := fun _ s h ↦ absurd (unitSquareVert_inj h) (by fin_cases s <;> decide)
      frontier_eq_sides := fun _ ↦ unitSquare_frontier_eq
      segment_subset_polygon := fun _ s ↦
        unitSquare_convex.segment_subset (unitSquareVert_mem s) (unitSquareVert_mem (s + 1))
      pair :=
        { toFun := fun ⟨_, s⟩ ↦ ⟨(), s + 2⟩
          invFun := fun ⟨_, s⟩ ↦ ⟨(), s + 2⟩
          left_inv := fun ⟨_, s⟩ ↦ by fin_cases s <;> rfl
          right_inv := fun ⟨_, s⟩ ↦ by fin_cases s <;> rfl }
      pair_involutive := fun ⟨_, s⟩ ↦ by fin_cases s <;> rfl
      pair_ne := fun ⟨_, s⟩ h ↦ by
        have hs : s + 2 = s := congrArg Sigma.snd h
        fin_cases s <;> cases hs
      sideFlip := fun _ ↦ false
      sideFlip_pair := fun _ ↦ rfl
      side_vec_compat := fun ⟨_, s⟩ ↦ by fin_cases s <;> simp [unitSquareVert] }
  have hsimple : G.HasSimplePolygonalPieces := (G.hasSimplePolygonalPieces_iff).mpr fun _ ↦
    unitSquare_simpleCycle
  have hpre : PreconnectedSpace G.FullQuotient :=
    G.preconnected_of_edgeChain_and_converse.1 fun _ _ ↦ .refl
  let z₀ : ℂ := 1 / 2 + 1 / 2 * Complex.I
  have hz₀_int : z₀ ∈ interior unitSquareSet := by rw [unitSquare_interior_eq]; norm_num [z₀]
  have hz₀_not_vtx : G.quotMk ⟨(), ⟨z₀, interior_subset hz₀_int⟩⟩ ∉ G.vertexQuotientSet :=
    G.quotMk_interior_not_mem_vertexQuotientSet () hz₀_int
  exact ⟨G, (G.isPureTranslation_iff).mpr fun _ ↦ rfl, hsimple, hpre,
    ⟨⟨G.quotMk ⟨(), ⟨z₀, interior_subset hz₀_int⟩⟩, ⟨trivial, hz₀_not_vtx⟩⟩⟩,
    ⟨⟨G.quotMk ⟨(), ⟨z₀, interior_subset hz₀_int⟩⟩, ⟨trivial, fun hmem ↦ hz₀_not_vtx hmem.1⟩⟩⟩⟩

example :
    ∃ G : EuclideanPolygonGluing.{0, 0},
      (∀ e, G.sideFlip e = true) ∧
      G.HasSimplePolygonalPieces ∧
      (∀ (e : Σ i, G.Side i) (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∃ (p q : G.DisjointPieces),
          p.1 = e.1 ∧ q.1 = (G.pair e).1 ∧
          (p.2 : ℂ) = (1 - t) • G.sideStart e.1 e.2 + t • G.sideEnd e.1 e.2 ∧
          G.SideRel p q ∧
          (p.2 : ℂ) + (q.2 : ℂ) = G.sideStart e.1 e.2 + G.sideEnd (G.pair e).1 (G.pair e).2) ∧
      PreconnectedSpace G.FullQuotient ∧
      Nonempty G.VertexFreeCarrier ∧
      Nonempty G.ConstructiveCarrier := by
  let G : EuclideanPolygonGluing.{0, 0} :=
    { Idx := Bool
      countable_idx := inferInstance
      Side := fun _ ↦ Fin 4
      fintypeSide := fun _ ↦ inferInstance
      polygon := fun _ ↦ unitSquareSet
      isCompact_polygon := fun _ ↦ unitSquare_isCompact
      simplyConnected_polygon := fun _ ↦ unitSquare_simplyConnected
      interior_nonempty := fun _ ↦ unitSquare_interior_nonempty
      sideStart := fun _ s ↦ unitSquareVert s
      sideEnd := fun _ s ↦ unitSquareVert (s + 1)
      side_ne := fun _ s h ↦ absurd (unitSquareVert_inj h) (by fin_cases s <;> decide)
      frontier_eq_sides := fun _ ↦ unitSquare_frontier_eq
      segment_subset_polygon := fun _ s ↦
        unitSquare_convex.segment_subset (unitSquareVert_mem s) (unitSquareVert_mem (s + 1))
      pair :=
        { toFun := fun ⟨b, s⟩ ↦ ⟨!b, s⟩
          invFun := fun ⟨b, s⟩ ↦ ⟨!b, s⟩
          left_inv := fun ⟨b, s⟩ ↦ by cases b <;> rfl
          right_inv := fun ⟨b, s⟩ ↦ by cases b <;> rfl }
      pair_involutive := fun ⟨b, s⟩ ↦ by cases b <;> rfl
      pair_ne := fun ⟨b, s⟩ h ↦ by
        have hb := congrArg Sigma.fst h
        cases b <;> cases hb
      sideFlip := fun _ ↦ true
      sideFlip_pair := fun _ ↦ rfl
      side_vec_compat := fun ⟨_, _⟩ ↦ by simp }
  have hsimple : G.HasSimplePolygonalPieces := (G.hasSimplePolygonalPieces_iff).mpr fun _ ↦
    unitSquare_simpleCycle
  have hrefl : ∀ (e : Σ i, G.Side i) (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∃ (p q : G.DisjointPieces),
        p.1 = e.1 ∧ q.1 = (G.pair e).1 ∧
        (p.2 : ℂ) = (1 - t) • G.sideStart e.1 e.2 + t • G.sideEnd e.1 e.2 ∧
        G.SideRel p q ∧
        (p.2 : ℂ) + (q.2 : ℂ) = G.sideStart e.1 e.2 + G.sideEnd (G.pair e).1 (G.pair e).2 := by
    intro e t ht0 ht1
    have hp_mem : (1 - t) • G.sideStart e.1 e.2 + t • G.sideEnd e.1 e.2 ∈ G.polygon e.1 :=
      G.segment_subset_polygon e.1 e.2 ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
    have hq_mem :
        (1 - t) • G.sideEnd (G.pair e).1 (G.pair e).2 +
          t • G.sideStart (G.pair e).1 (G.pair e).2 ∈ G.polygon (G.pair e).1 := by
      refine G.segment_subset_polygon (G.pair e).1 (G.pair e).2 ?_
      rw [segment_symm]
      exact ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
    refine ⟨⟨e.1, ⟨_, hp_mem⟩⟩, ⟨(G.pair e).1, ⟨_, hq_mem⟩⟩, rfl, rfl, rfl,
      (G.sideRel_iff _ _).mpr ⟨e, t, ht0, ht1, rfl, rfl, rfl, rfl⟩,
      G.pairedSide_add_eq rfl t⟩
  have hpre : PreconnectedSpace G.FullQuotient :=
    G.preconnected_of_edgeChain_and_converse.1 fun i j ↦ by
      cases i <;> cases j
      · exact .refl
      · exact .single ⟨0, rfl⟩
      · exact .single ⟨0, rfl⟩
      · exact .refl
  let z₀ : ℂ := 1 / 2 + 1 / 2 * Complex.I
  have hz₀_int : z₀ ∈ interior unitSquareSet := by rw [unitSquare_interior_eq]; norm_num [z₀]
  have hz₀_not_vtx : G.quotMk ⟨false, ⟨z₀, interior_subset hz₀_int⟩⟩ ∉ G.vertexQuotientSet :=
    G.quotMk_interior_not_mem_vertexQuotientSet false hz₀_int
  exact ⟨G, fun _ ↦ rfl, hsimple, hrefl, hpre,
    ⟨⟨G.quotMk ⟨false, ⟨z₀, interior_subset hz₀_int⟩⟩, ⟨trivial, hz₀_not_vtx⟩⟩⟩,
    ⟨⟨G.quotMk ⟨false, ⟨z₀, interior_subset hz₀_int⟩⟩, ⟨trivial, fun hmem ↦ hz₀_not_vtx hmem.1⟩⟩⟩⟩

end PaperLib.Dynamics
