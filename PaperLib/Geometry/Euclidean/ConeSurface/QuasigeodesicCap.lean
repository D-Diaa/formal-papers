/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral
public import PaperLib.Geometry.Euclidean.ConeSurface.PolyhedralJordanCurve

import PaperLib.Geometry.Euclidean.ConeSurface.ExtrinsicRealization

/-!
# Cylindrical Cap Extensions of Simple Closed Quasigeodesics

This module defines the intrinsic cap cone angle, cap exterior sector angle, and cap-vertex
enclosure predicate on the cylindrical cap extension $P^\#(Q)$ obtained by capping the half-surface
`Q.posHalf` of a `SimpleClosedQuasigeodesic` along a closed flat cylinder, and establishes basic
positivity, `2π` upper bounds, boundary exterior-angle lower bounds, and self-enclosure under
standard Lean axioms.

## Main definitions

- `PaperLib.PolyhedralSurface.SimpleClosedQuasigeodesic.capConeAngle`: intrinsic cone angle at
  `p ∈ Q.posHalf` on $P^\#(Q)$ (`Q.leftAngle p + π` on `Q.carrier` and `P.coneAngle p` off
  `Q.carrier`).
- `PaperLib.PolyhedralSurface.PolyhedralJordanCurve.capRightAngle`: complementary cap-side exterior
  sector angle `SimpleClosedQuasigeodesic.capConeAngle Q p - C.leftAngle p` for a curve `C` in
  `Q.posHalf`.
- `PaperLib.PolyhedralSurface.EnclosesCapVertices`: predicate asserting that a finite vertex set
  `V` lies in `G.leftRegion ⊆ Q.posHalf` with no polyhedron vertices in
  `interior (Q.posHalf \ G.leftRegion)`.

## Main results

- `PaperLib.PolyhedralSurface.SimpleClosedQuasigeodesic.capConeAngle_of_mem_carrier`,
  `PaperLib.PolyhedralSurface.SimpleClosedQuasigeodesic.capConeAngle_of_notMem_carrier`: evaluation
  lemmas on and off `Q.carrier`.
- `PaperLib.PolyhedralSurface.SimpleClosedQuasigeodesic.capConeAngle_le_two_pi` and
  `PaperLib.PolyhedralSurface.SimpleClosedQuasigeodesic.capConeAngle_pos`: universal
  $0 < \theta^\#(p) \le 2\pi$ cone-angle bounds on $P^\#(Q)$.
- `PaperLib.PolyhedralSurface.PolyhedralJordanCurve.pi_le_capRightAngle_of_mem_carrier`: boundary
  rim exterior-angle bound $\pi \le \beta^\#(C, p)$ at any contact point `p ∈ C.polygon.trace ∩
  Q.carrier` when `C.leftRegion ⊆ Q.posHalf`.
- `PaperLib.PolyhedralSurface.SimpleClosedQuasigeodesic.enclosesCapVertices_self`: self-enclosure
  of any finite `V ⊆ Q.posHalf` by `SimpleClosedQuasigeodesic.toPolyhedralJordanCurve Q`.

## References

- A. D. Alexandrov and V. A. Zalgaller, *Intrinsic Geometry of Surfaces*, Translations of
  Mathematical Monographs, vol. 15, American Mathematical Society, Providence, RI, 1967/2002,
  Chapters II and V.
- D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, Providence, RI, 2001, Chapters 2, 3, and 10.
-/

public section

universe u

open Set Metric Topology

namespace PaperLib.PolyhedralSurface

open _root_.PolyhedralSurface

/-! ### 1. Cap Cone Angle on the Cylinder-Extended Half-Surface -/

/-- Intrinsic cone angle at `p ∈ Q.posHalf` on the cylinder-extended cap $P^\#(Q)$: equal to
`Q.leftAngle p + π` along `Q.carrier` and `P.coneAngle p` in `Q.posHalf \ Q.carrier`. -/
@[expose] noncomputable def SimpleClosedQuasigeodesic.capConeAngle
    {P : ConvexPolyhedralSphere.{u}} (Q : SimpleClosedQuasigeodesic P) (p : P) : ℝ :=
  by classical exact if p ∈ Q.carrier then Q.leftAngle p + Real.pi else P.coneAngle p

/-- Evaluation of `SimpleClosedQuasigeodesic.capConeAngle` at a point `p ∈ Q.carrier`. -/
@[simp]
theorem SimpleClosedQuasigeodesic.capConeAngle_of_mem_carrier {P : ConvexPolyhedralSphere.{u}}
    (Q : SimpleClosedQuasigeodesic P) {p : P} (hp : p ∈ Q.carrier) :
    SimpleClosedQuasigeodesic.capConeAngle Q p = Q.leftAngle p + Real.pi := by
  classical simp [SimpleClosedQuasigeodesic.capConeAngle, hp]

/-- Evaluation of `SimpleClosedQuasigeodesic.capConeAngle` at a point `p ∉ Q.carrier`. -/
@[simp]
theorem SimpleClosedQuasigeodesic.capConeAngle_of_notMem_carrier {P : ConvexPolyhedralSphere.{u}}
    (Q : SimpleClosedQuasigeodesic P) {p : P} (hp : p ∉ Q.carrier) :
    SimpleClosedQuasigeodesic.capConeAngle Q p = P.coneAngle p := by
  classical simp [SimpleClosedQuasigeodesic.capConeAngle, hp]

/-- On $P^\#(Q)$, the intrinsic cap cone angle satisfies $\theta^\#(p) \le 2\pi$ everywhere. -/
theorem SimpleClosedQuasigeodesic.capConeAngle_le_two_pi {P : ConvexPolyhedralSphere.{u}}
    (Q : SimpleClosedQuasigeodesic P) (p : P) :
    SimpleClosedQuasigeodesic.capConeAngle Q p ≤ 2 * Real.pi := by
  classical
  dsimp [SimpleClosedQuasigeodesic.capConeAngle]
  split_ifs with hp
  · rw [Q.carrier_def] at hp
    linarith [Q.leftAngle_le_pi p hp]
  · exact P.coneAngle_le_two_pi p

/-- On $P^\#(Q)$, the intrinsic cap cone angle is strictly positive everywhere. -/
theorem SimpleClosedQuasigeodesic.capConeAngle_pos {P : ConvexPolyhedralSphere.{u}}
    (Q : SimpleClosedQuasigeodesic P) (p : P) :
    0 < SimpleClosedQuasigeodesic.capConeAngle Q p := by
  classical
  dsimp [SimpleClosedQuasigeodesic.capConeAngle]
  split_ifs with hp
  · rw [Q.carrier_def] at hp
    linarith [Q.leftAngle_pos p hp, Real.pi_pos]
  · exact P.coneAngle_pos p

/-! ### 2. Cap Exterior Angle and Vertex Enclosure -/

/-- Right (exterior) sector angle of `C` (`C.leftRegion ⊆ Q.posHalf`) at `p` inside the
cylinder-extended cap $P^\#(Q)$, defined by `capConeAngle Q p - C.leftAngle p`. -/
@[expose] noncomputable def PolyhedralJordanCurve.capRightAngle
    {P : ConvexPolyhedralSphere.{u}} (Q : SimpleClosedQuasigeodesic P)
    (C : PolyhedralJordanCurve P) (p : P) : ℝ :=
  SimpleClosedQuasigeodesic.capConeAngle Q p - C.leftAngle p

/-- Rim exterior-angle lower bound: for any oriented polygonal Jordan curve `C` enclosed in
`Q.posHalf`, at every point `p ∈ C.polygon.trace ∩ Q.carrier` we have
`π ≤ PolyhedralJordanCurve.capRightAngle Q C p`. -/
theorem PolyhedralJordanCurve.pi_le_capRightAngle_of_mem_carrier
    {P : ConvexPolyhedralSphere.{u}} {Q : SimpleClosedQuasigeodesic P}
    {C : PolyhedralJordanCurve P} (hsub : C.leftRegion ⊆ Q.posHalf) {p : P}
    (hpC : p ∈ C.polygon.trace) (hpQ : p ∈ Q.carrier) :
    Real.pi ≤ PolyhedralJordanCurve.capRightAngle Q C p := by
  have hpQ' : p ∈ (SimpleClosedQuasigeodesic.toPolyhedralJordanCurve Q).polygon.trace := by
    change p ∈ Q.polygon.trace
    rwa [← Q.carrier_def]
  have hle : C.leftAngle p ≤ Q.leftAngle p := by
    have hsub' :
        C.leftRegion ⊆ (SimpleClosedQuasigeodesic.toPolyhedralJordanCurve Q).leftRegion := by
      simpa [SimpleClosedQuasigeodesic.toPolyhedralJordanCurve_leftRegion] using hsub
    simpa [SimpleClosedQuasigeodesic.toPolyhedralJordanCurve_leftAngle] using
      PolyhedralJordanCurve.leftAngle_le_of_leftRegion_subset hsub' hpC hpQ'
  rw [PolyhedralJordanCurve.capRightAngle,
    SimpleClosedQuasigeodesic.capConeAngle_of_mem_carrier Q hpQ]
  linarith

/-- Predicate asserting that `G : PolyhedralJordanCurve P` encloses `V` inside `Q.posHalf` with no
polyhedron vertices in `interior (Q.posHalf \ G.leftRegion)`. -/
@[expose] def EnclosesCapVertices {P : ConvexPolyhedralSphere.{u}}
    (Q : SimpleClosedQuasigeodesic P) (V : Finset P) (G : PolyhedralJordanCurve P) : Prop :=
  (V : Set P) ⊆ G.leftRegion ∧
    G.leftRegion ⊆ Q.posHalf ∧
    Disjoint (P.vertices : Set P) (interior (Q.posHalf \ G.leftRegion))

/-- Self-enclosure witness: any finite subset `V ⊆ Q.posHalf` is enclosed by
`SimpleClosedQuasigeodesic.toPolyhedralJordanCurve Q` inside `Q.posHalf`. -/
theorem SimpleClosedQuasigeodesic.enclosesCapVertices_self
    {P : ConvexPolyhedralSphere.{u}} (Q : SimpleClosedQuasigeodesic P)
    {V : Finset P} (hV : (V : Set P) ⊆ Q.posHalf) :
    EnclosesCapVertices Q V (SimpleClosedQuasigeodesic.toPolyhedralJordanCurve Q) := by
  refine ⟨hV, Set.Subset.rfl, ?_⟩
  simp [SimpleClosedQuasigeodesic.toPolyhedralJordanCurve_leftRegion]

-- Non-vacuity joint witness under standard Lean axioms.
example :
    ∃ (P : ConvexPolyhedralSphere.{0}) (Q : SimpleClosedQuasigeodesic P) (V : Finset P) (p : P),
      p ∈ Q.carrier ∧
      0 < SimpleClosedQuasigeodesic.capConeAngle Q p ∧
      SimpleClosedQuasigeodesic.capConeAngle Q p < 2 * Real.pi ∧
      Real.pi ≤ PolyhedralJordanCurve.capRightAngle Q
        (SimpleClosedQuasigeodesic.toPolyhedralJordanCurve Q) p ∧
      EnclosesCapVertices Q V (SimpleClosedQuasigeodesic.toPolyhedralJordanCurve Q) := by
  obtain ⟨P, Q, _, hcard, hstrict⟩ :=
    PaperLib.PolyhedralSurface.exists_cospherical_subgon_quasigeodesic (n := 3) (k := 3)
      le_rfl le_rfl
  obtain ⟨p, hp_on⟩ := Finset.card_pos.mp (by omega : 0 < Q.verticesOn.card)
  have hpQ : p ∈ Q.carrier := (Q.mem_verticesOn_iff.mp hp_on).2
  have hp_tr : p ∈ (SimpleClosedQuasigeodesic.toPolyhedralJordanCurve Q).polygon.trace := by
    change p ∈ Q.polygon.trace
    rwa [← Q.carrier_def]
  have hp_lt : Q.leftAngle p < Real.pi := (hstrict p hp_on).1
  have hV_sub : (Q.verticesOn : Set P) ⊆ Q.posHalf := fun q hq ↦ by
    have hq_tr : q ∈ Q.polygon.trace := Q.carrier_def ▸ (Q.mem_verticesOn_iff.mp hq).2
    rw [← Q.inter_eq_trace] at hq_tr
    exact hq_tr.1
  refine ⟨P, Q, Q.verticesOn, p, hpQ, SimpleClosedQuasigeodesic.capConeAngle_pos Q p, ?_,
    PolyhedralJordanCurve.pi_le_capRightAngle_of_mem_carrier
      (C := SimpleClosedQuasigeodesic.toPolyhedralJordanCurve Q) Set.Subset.rfl hp_tr hpQ,
    SimpleClosedQuasigeodesic.enclosesCapVertices_self Q hV_sub⟩
  rw [SimpleClosedQuasigeodesic.capConeAngle_of_mem_carrier Q hpQ]
  linarith

end PaperLib.PolyhedralSurface
